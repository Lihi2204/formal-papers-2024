module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chu Xin Cheng, Raul Astudillo, Thomas
   Desautels, Yisong Yue, "Practical Bayesian Algorithm Execution via Posterior Sampling",
   arXiv:2410.20596 (v1), https://arxiv.org/abs/2410.20596v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.Topology.MetricSpace.JaccardMetric
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# PS-BAX Definitions, Target Sets, and Probabilistic Model

This module formalizes the foundational definitions, problem classes, entropy-uncertainty
equivalences, and sequential/batch PS-BAX execution specifications from *Practical Bayesian
Algorithm Execution via Posterior Sampling* (`arXiv:2410.20596v1`).

## Main declarations

* `Papers.arxiv_2410_20596.IsComplementIndependent`: target-set complement-independence
  (`Definition 1`), with characterizations (`isComplementIndependent_iff`) and projection lemmas.
* `Papers.arxiv_2410_20596.superlevelSet`, `Papers.arxiv_2410_20596.argmaxSet`,
  `Papers.arxiv_2410_20596.topRankSet`, `Papers.arxiv_2410_20596.f1Score`,
  `Papers.arxiv_2410_20596.discobaxObjective`: canonical BAX target sets and performance metrics,
  with complement-independence proofs and submodularity of the DiscoBAX objective.
* `Papers.arxiv_2410_20596.diffEntropy_gaussianReal_le_iff`: monotonicity of univariate Gaussian
  differential entropy with respect to variance/standard deviation.
* `Papers.arxiv_2410_20596.dataFiltration`, `Papers.arxiv_2410_20596.histFiltration`,
  `Papers.arxiv_2410_20596.oracleFiltration`,
  `Papers.arxiv_2410_20596.batchDataFiltration`, `Papers.arxiv_2410_20596.batchHistFiltration`,
  `Papers.arxiv_2410_20596.batchOracleFiltration`,
  `Papers.arxiv_2410_20596.condProb`, `Papers.arxiv_2410_20596.postMean`,
  `Papers.arxiv_2410_20596.postVar`, `Papers.arxiv_2410_20596.postStd`,
  `Papers.arxiv_2410_20596.IsPSBAXExecution`, `Papers.arxiv_2410_20596.IsBatchPSBAXExecution`,
  `Papers.arxiv_2410_20596.eigApprox`, `Papers.arxiv_2410_20596.psBaxComplexity`,
  `Papers.arxiv_2410_20596.infoBaxComplexity`.

## Source correspondence

* `body.tex`: `IsComplementIndependent`.
* `body.tex`:
  `dataFiltration`, `histFiltration`, `oracleFiltration`, `IsPSBAXExecution`,
  `diffEntropy_gaussianReal_le_iff`.
* `body.tex`: `superlevelSet`, `argmaxSet`, `topRankSet`, `f1Score`, `jaccardDist`,
  `discobaxObjective`.
* `appendix.tex`: `eigApprox`, `psBaxComplexity`,
  `infoBaxComplexity`, `batchDataFiltration`, `batchHistFiltration`, `batchOracleFiltration`,
  `IsBatchPSBAXExecution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_20596

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### 1. Complement-independence and canonical target sets -/

section ComplementIndependence

/-- A target set operator `O : (X → ℝ) → Set X` is **complement-independent** if for any pair of
functions `f f' : X → ℝ`, `O f = O f'` whenever there exists a set `S : Set X` containing
`O f ∪ O f'` on which `f` and `f'` agree pointwise. -/
def IsComplementIndependent {X : Type*} (O : (X → ℝ) → Set X) : Prop :=
  ∀ f f' : X → ℝ, (∃ S : Set X, O f ∪ O f' ⊆ S ∧ ∀ x ∈ S, f x = f' x) → O f = O f'

/-- Unfolding identity for `IsComplementIndependent`. -/
theorem isComplementIndependent_def {X : Type*} (O : (X → ℝ) → Set X) :
    IsComplementIndependent O =
      ∀ f f' : X → ℝ, (∃ S : Set X, O f ∪ O f' ⊆ S ∧ ∀ x ∈ S, f x = f' x) → O f = O f' := by
  rfl

/-- Characterization of complement-independence using the minimal separating set `O f ∪ O f'`. -/
theorem isComplementIndependent_iff {X : Type*} {O : (X → ℝ) → Set X} :
    IsComplementIndependent O ↔
      ∀ f f' : X → ℝ, (∀ x ∈ O f ∪ O f', f x = f' x) → O f = O f' := by
  constructor
  · intro h f f' hEq
    exact h f f' ⟨O f ∪ O f', Subset.rfl, hEq⟩
  · intro h f f' ⟨S, hSub, hEq⟩
    exact h f f' fun x hx ↦ hEq x (hSub hx)

/-- Extract target-set equality from `IsComplementIndependent` on an enclosing set `S`. -/
theorem IsComplementIndependent.eq_of_eqOn {X : Type*} {O : (X → ℝ) → Set X}
    (hO : IsComplementIndependent O) {f f' : X → ℝ} {S : Set X}
    (hSub : O f ∪ O f' ⊆ S) (hEq : ∀ x ∈ S, f x = f' x) :
    O f = O f' :=
  hO f f' ⟨S, hSub, hEq⟩

/-- Extract target-set equality from `IsComplementIndependent` when `f` and `f'` agree on
`O f ∪ O f'`. -/
theorem IsComplementIndependent.eq_of_eqOn_union {X : Type*} {O : (X → ℝ) → Set X}
    (hO : IsComplementIndependent O) {f f' : X → ℝ}
    (hEq : ∀ x ∈ O f ∪ O f', f x = f' x) :
    O f = O f' :=
  hO f f' ⟨O f ∪ O f', Subset.rfl, hEq⟩

/-- Strict superlevel target set `{x | τ < f x}` for threshold `τ`. -/
def superlevelSet {X : Type*} (τ : ℝ) (f : X → ℝ) : Set X :=
  {x | τ < f x}

/-- Unfolding identity for `superlevelSet`. -/
theorem superlevelSet_def {X : Type*} (τ : ℝ) (f : X → ℝ) :
    superlevelSet τ f = {x | τ < f x} := by
  rfl

/-- Membership characterization for `superlevelSet`. -/
@[simp]
theorem mem_superlevelSet {X : Type*} {τ : ℝ} {f : X → ℝ} {x : X} :
    x ∈ superlevelSet τ f ↔ τ < f x := by
  rfl

/-- Every superlevel target set `{x | τ < f x}` is complement-independent on any domain `X`. -/
theorem isComplementIndependent_superlevelSet {X : Type*} (τ : ℝ) :
    IsComplementIndependent (superlevelSet (X := X) τ) := by
  intro f f' ⟨S, hSub, hEq⟩
  ext x
  constructor
  · intro hx
    have hxS : x ∈ S := hSub (Or.inl hx)
    simpa only [mem_superlevelSet, ← hEq x hxS] using hx
  · intro hx
    have hxS : x ∈ S := hSub (Or.inr hx)
    simpa only [mem_superlevelSet, hEq x hxS] using hx

/-- Global maximizer target set `{x | ∀ y, f y ≤ f x}`. -/
def argmaxSet {X : Type*} (f : X → ℝ) : Set X :=
  {x | ∀ y, f y ≤ f x}

/-- Unfolding identity for `argmaxSet`. -/
theorem argmaxSet_def {X : Type*} (f : X → ℝ) :
    argmaxSet f = {x | ∀ y, f y ≤ f x} := by
  rfl

/-- Membership characterization for `argmaxSet`. -/
@[simp]
theorem mem_argmaxSet {X : Type*} {f : X → ℝ} {x : X} :
    x ∈ argmaxSet f ↔ ∀ y, f y ≤ f x := by
  rfl

/-- On any finite domain `X`, the global maximizer set `argmaxSet` is complement-independent. -/
theorem isComplementIndependent_argmaxSet_of_finite {X : Type*} [Finite X] :
    IsComplementIndependent (argmaxSet (X := X)) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl hEmpty =>
    intro f f' _
    exact Set.eq_empty_of_isEmpty (argmaxSet f) ▸ (Set.eq_empty_of_isEmpty (argmaxSet f')).symm
  | inr hNonempty =>
    intro f f' ⟨S, hSub, hEq⟩
    obtain ⟨x₀, hx₀⟩ := Finite.exists_max f
    obtain ⟨x₁, hx₁⟩ := Finite.exists_max f'
    have hx₀S : x₀ ∈ S := hSub (Or.inl hx₀)
    have hx₁S : x₁ ∈ S := hSub (Or.inr hx₁)
    have hmax_eq : f x₀ = f' x₁ := by
      have h1 : f x₀ ≤ f' x₁ := by
        rw [hEq x₀ hx₀S]
        exact hx₁ x₀
      have h2 : f' x₁ ≤ f x₀ := by
        rw [← hEq x₁ hx₁S]
        exact hx₀ x₁
      exact le_antisymm h1 h2
    ext x
    constructor
    · intro hx y
      have hxS : x ∈ S := hSub (Or.inl hx)
      calc
        f' y ≤ f' x₁ := hx₁ y
        _ = f x₀ := hmax_eq.symm
        _ = f x := le_antisymm (hx x₀) (hx₀ x)
        _ = f' x := hEq x hxS
    · intro hx y
      have hxS : x ∈ S := hSub (Or.inr hx)
      calc
        f y ≤ f x₀ := hx₀ y
        _ = f' x₁ := hmax_eq
        _ = f' x := le_antisymm (hx x₁) (hx₁ x)
        _ = f x := (hEq x hxS).symm

/-- On the infinite domain `ℕ`, `argmaxSet` fails to be complement-independent when one function
attains its maximum and the other has no maximizer. -/
theorem not_isComplementIndependent_argmaxSet_nat :
    ¬ IsComplementIndependent (argmaxSet (X := ℕ)) := by
  intro h
  let f : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  let f' : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 2 - ((n : ℝ))⁻¹
  have hf_arg : argmaxSet f = {0} := by
    ext n
    simp only [mem_argmaxSet, mem_singleton_iff]
    constructor
    · intro hn
      by_contra h0
      have hle := hn 0
      dsimp only [f] at hle
      simp [h0] at hle
      norm_num at hle
    · rintro rfl y
      dsimp only [f]
      simp only [↓reduceIte]
      split_ifs <;> norm_num
  have hf'_arg : argmaxSet f' = ∅ := by
    ext n
    simp only [mem_argmaxSet, mem_empty_iff_false, iff_false, not_forall, not_le]
    by_cases hn : n = 0
    · subst hn
      refine ⟨2, ?_⟩
      dsimp only [f']
      norm_num
    · refine ⟨n + 1, ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hsucc : (n + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero n
      dsimp only [f']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn,
        ite_eq_right_iff.mpr fun h ↦ absurd h hsucc]
      push_cast
      have hinv : ((n : ℝ) + 1)⁻¹ < (n : ℝ)⁻¹ :=
        inv_strictAnti₀ hn_pos (lt_add_one (n : ℝ))
      linarith
  have hres := h.eq_of_eqOn (f := f) (f' := f') (S := {0})
    (by simp [hf_arg, hf'_arg]) (fun x hx ↦ by
      simp only [mem_singleton_iff] at hx
      subst hx
      simp [f, f'])
  rw [hf_arg, hf'_arg] at hres
  exact Set.singleton_ne_empty 0 hres

/-- Rank-threshold top-`k` target set `{x | #{y | f x < f y} < k}` on a finite domain `X`. -/
noncomputable def topRankSet {X : Type*} [Fintype X] (k : ℕ) (f : X → ℝ) : Set X :=
  {x | (Finset.univ.filter fun y ↦ f x < f y).card < k}

/-- Unfolding identity for `topRankSet`. -/
theorem topRankSet_def {X : Type*} [Fintype X] (k : ℕ) (f : X → ℝ) :
    topRankSet k f = {x | (Finset.univ.filter fun y ↦ f x < f y).card < k} := by
  rfl

/-- Membership characterization for `topRankSet`. -/
@[simp]
theorem mem_topRankSet {X : Type*} [Fintype X] {k : ℕ} {f : X → ℝ} {x : X} :
    x ∈ topRankSet k f ↔ (Finset.univ.filter fun y ↦ f x < f y).card < k := by
  rfl

private lemma subset_topRankSet_of_sub {X : Type*} [Fintype X] {k : ℕ}
    {f f' : X → ℝ} {S : Set X} (hSub : topRankSet k f ∪ topRankSet k f' ⊆ S)
    (hEq : ∀ x ∈ S, f x = f' x) :
    topRankSet k f ⊆ topRankSet k f' := by
  classical
  intro x hx
  by_contra hx'
  have hxS : x ∈ S := hSub (Or.inl hx)
  let complFin : Finset X := Finset.univ.filter fun z ↦ z ∉ topRankSet k f'
  have hx_mem : x ∈ complFin := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx'⟩
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ := complFin.exists_max_image f' ⟨x, hx_mem⟩
  have hzStar_not : zStar ∉ topRankSet k f' := (Finset.mem_filter.mp hzStar_mem).2
  have hcard_ge : k ≤ (Finset.univ.filter fun w ↦ f' zStar < f' w).card := by
    simpa [mem_topRankSet, not_lt] using hzStar_not
  have hsub_filter :
      (Finset.univ.filter fun w ↦ f' zStar < f' w) ⊆
        (Finset.univ.filter fun w ↦ f x < f w) := by
    intro w hw
    have hlt_zStar : f' zStar < f' w := (Finset.mem_filter.mp hw).2
    have hw_mem : w ∈ topRankSet k f' := by
      by_contra hw_not
      have hw_le := hzStar_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_not⟩)
      linarith
    have hwS : w ∈ S := hSub (Or.inr hw_mem)
    have hxz : f' x ≤ f' zStar := hzStar_max x hx_mem
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    rw [hEq w hwS, hEq x hxS]
    exact lt_of_le_of_lt hxz hlt_zStar
  have hx_ge : k ≤ (Finset.univ.filter fun w ↦ f x < f w).card :=
    hcard_ge.trans (Finset.card_le_card hsub_filter)
  exact (not_le_of_gt (mem_topRankSet.mp hx)) hx_ge

/-- On any finite domain `X`, `topRankSet k` is complement-independent for every `k : ℕ`. -/
theorem isComplementIndependent_topRankSet {X : Type*} [Fintype X] (k : ℕ) :
    IsComplementIndependent (topRankSet (X := X) k) := by
  intro f f' ⟨S, hSub, hEq⟩
  refine Subset.antisymm (subset_topRankSet_of_sub hSub hEq) ?_
  refine subset_topRankSet_of_sub (f := f') (f' := f) (S := S) ?_ ?_
  · simpa only [Set.union_comm] using hSub
  · exact fun x hx ↦ (hEq x hx).symm

end ComplementIndependence

/-! ### 2. Experimental metrics and DiscoBAX objective -/

section MetricsAndDiscoBAX

/-- F1 score between predicted set `A` and ground-truth set `B` (`1` when both are empty,
matching perfect agreement). -/
noncomputable def f1Score {X : Type*} [DecidableEq X] (A B : Finset X) : ℝ :=
  if A ∪ B = ∅ then 1 else 2 * ((A ∩ B).card : ℝ) / ((A.card : ℝ) + (B.card : ℝ))

/-- Unfolding identity for `f1Score`. -/
theorem f1Score_def {X : Type*} [DecidableEq X] (A B : Finset X) :
    f1Score A B =
      if A ∪ B = ∅ then 1 else 2 * ((A ∩ B).card : ℝ) / ((A.card : ℝ) + (B.card : ℝ)) := by
  rfl

/-- Equivalent true-positive / false-positive / false-negative formulation
`2 TP / (2 TP + FP + FN)`. -/
theorem f1Score_eq_tp_fp_fn {X : Type*} [DecidableEq X] {A B : Finset X}
    (hne : (A ∪ B).Nonempty) :
    f1Score A B =
      2 * ((A ∩ B).card : ℝ) /
        (2 * ((A ∩ B).card : ℝ) + ((A \ B).card : ℝ) + ((B \ A).card : ℝ)) := by
  have hA : (A ∩ B).card + (A \ B).card = A.card := Finset.card_inter_add_card_sdiff A B
  have hB : (B ∩ A).card + (B \ A).card = B.card := Finset.card_inter_add_card_sdiff B A
  have hcard :
      (A.card : ℝ) + (B.card : ℝ) =
        2 * ((A ∩ B).card : ℝ) + ((A \ B).card : ℝ) + ((B \ A).card : ℝ) := by
    have hAB : (B ∩ A).card = (A ∩ B).card := by rw [Finset.inter_comm]
    have hNat : A.card + B.card = 2 * (A ∩ B).card + (A \ B).card + (B \ A).card := by omega
    exact_mod_cast hNat
  rw [f1Score_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne.ne_empty, hcard]

/-- `f1Score` takes values in `[0, 1]`. -/
theorem f1Score_mem_Icc {X : Type*} [DecidableEq X] (A B : Finset X) :
    f1Score A B ∈ Icc (0 : ℝ) 1 := by
  rw [f1Score_def]
  split_ifs with hEmpty
  · norm_num
  · have hsum_pos : (0 : ℝ) < (A.card : ℝ) + (B.card : ℝ) := by
      rcases Finset.nonempty_iff_ne_empty.mpr hEmpty with ⟨x, hx⟩
      rcases Finset.mem_union.mp hx with hxA | hxB
      · have : 0 < A.card := Finset.card_pos.mpr ⟨x, hxA⟩
        positivity
      · have : 0 < B.card := Finset.card_pos.mpr ⟨x, hxB⟩
        positivity
    have hcard_le : 2 * ((A ∩ B).card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
      have h1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      have h2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      exact_mod_cast (by omega : 2 * (A ∩ B).card ≤ A.card + B.card)
    refine ⟨by positivity, (div_le_one hsum_pos).mpr hcard_le⟩

/-- `f1Score A B = 1` if and only if `A = B`. -/
theorem f1Score_eq_one_iff {X : Type*} [DecidableEq X] {A B : Finset X} :
    f1Score A B = 1 ↔ A = B := by
  rw [f1Score_def]
  split_ifs with hEmpty
  · have hA : A = ∅ := (Finset.union_eq_empty.mp hEmpty).1
    have hB : B = ∅ := (Finset.union_eq_empty.mp hEmpty).2
    simp [hA, hB]
  · have hsum_pos : (0 : ℝ) < (A.card : ℝ) + (B.card : ℝ) := by
      rcases Finset.nonempty_iff_ne_empty.mpr hEmpty with ⟨x, hx⟩
      rcases Finset.mem_union.mp hx with hxA | hxB
      · have : 0 < A.card := Finset.card_pos.mpr ⟨x, hxA⟩
        positivity
      · have : 0 < B.card := Finset.card_pos.mpr ⟨x, hxB⟩
        positivity
    rw [div_eq_one_iff_eq hsum_pos.ne']
    constructor
    · intro hEq
      have hNat : 2 * (A ∩ B).card = A.card + B.card := by exact_mod_cast hEq
      have h1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      have h2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      have hsubA : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
      have hsubB : A ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact hsubA.symm.trans hsubB
    · rintro rfl
      simp only [Finset.inter_self]
      ring

/-- Jaccard distance bridge to `PaperLib`'s `Finset.jaccardDist`. -/
theorem jaccardDist_eq_one_sub_inter_div_union {X : Type*} [DecidableEq X]
    {A B : Finset X} (hne : (A ∪ B).Nonempty) :
    Finset.jaccardDist A B = 1 - ((A ∩ B).card : ℝ) / ((A ∪ B).card : ℝ) := by
  rw [Finset.jaccardDist_eq_one_sub, Finset.jaccardSimilarity_eq_div_union hne]

/-- The DiscoBAX objective `F(S) = ∫ ω', max_{x ∈ S} (f(x) + η(ω', x)) ∂P'` (taking `0` on the
empty set so it extends naturally to all `S : Finset X`). -/
noncomputable def discobaxObjective {Ω' X : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (f : X → ℝ) (η : Ω' → X → ℝ) (S : Finset X) : ℝ :=
  ∫ ω', (if hS : S.Nonempty then S.sup' hS (fun x ↦ f x + η ω' x) else 0) ∂P'

/-- Unfolding identity for `discobaxObjective`. -/
theorem discobaxObjective_def {Ω' X : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (f : X → ℝ) (η : Ω' → X → ℝ) (S : Finset X) :
    discobaxObjective P' f η S =
      ∫ ω', (if hS : S.Nonempty then S.sup' hS (fun x ↦ f x + η ω' x) else 0) ∂P' := by
  rfl

/-- Unfolding identity for `discobaxObjective` on nonempty sets. -/
theorem discobaxObjective_of_nonempty {Ω' X : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (f : X → ℝ) (η : Ω' → X → ℝ) {S : Finset X} (hS : S.Nonempty) :
    discobaxObjective P' f η S = ∫ ω', S.sup' hS (fun x ↦ f x + η ω' x) ∂P' := by
  simp [discobaxObjective, hS]

private lemma integrable_sup'_add_noise {Ω' X : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsFiniteMeasure P'] (f : X → ℝ) {η : Ω' → X → ℝ}
    (hInt : ∀ x, Integrable (fun ω' ↦ η ω' x) P') (S : Finset X) (hS : S.Nonempty) :
    Integrable (fun ω' ↦ S.sup' hS (fun x ↦ f x + η ω' x)) P' := by
  classical
  revert hS
  induction S using Finset.cons_induction with
  | empty => intro hS; exact absurd hS Finset.not_nonempty_empty
  | cons a s ha ih =>
    intro hS
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using (integrable_const (f a)).add (hInt a)
    · have heq :
          (fun ω' ↦ (Finset.cons a s ha).sup' hS (fun x ↦ f x + η ω' x)) =
          (fun ω' ↦ (f a + η ω' a) ⊔ s.sup' hs (fun x ↦ f x + η ω' x)) := by
        ext ω'
        exact Finset.sup'_cons hs (fun x ↦ f x + η ω' x)
      rw [heq]
      exact ((integrable_const (f a)).add (hInt a)).sup (ih hs)

/-- Monotonicity of `discobaxObjective` on nonempty subsets under integrability of each
coordinate noise process. -/
theorem discobaxObjective_mono {Ω' X : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsFiniteMeasure P'] {f : X → ℝ} {η : Ω' → X → ℝ}
    (hInt : ∀ x, Integrable (fun ω' ↦ η ω' x) P')
    {A B : Finset X} (hA : A.Nonempty) (hAB : A ⊆ B) :
    discobaxObjective P' f η A ≤ discobaxObjective P' f η B := by
  have hB : B.Nonempty := hA.mono hAB
  rw [discobaxObjective_of_nonempty P' f η hA, discobaxObjective_of_nonempty P' f η hB]
  refine integral_mono (integrable_sup'_add_noise f hInt A hA)
    (integrable_sup'_add_noise f hInt B hB) fun ω' ↦ ?_
  exact Finset.sup'_le hA _ fun x hx ↦ Finset.le_sup' (fun y ↦ f y + η ω' y) (hAB hx)

/-- Submodularity of `discobaxObjective` over intersecting finite subsets `(A ∩ B).Nonempty`. -/
theorem discobaxObjective_submodular_of_nonempty {Ω' X : Type*} [MeasurableSpace Ω']
    [DecidableEq X] {P' : Measure Ω'} [IsFiniteMeasure P'] {f : X → ℝ} {η : Ω' → X → ℝ}
    (hInt : ∀ x, Integrable (fun ω' ↦ η ω' x) P')
    {A B : Finset X} (hInter : (A ∩ B).Nonempty) :
    discobaxObjective P' f η (A ∪ B) + discobaxObjective P' f η (A ∩ B) ≤
      discobaxObjective P' f η A + discobaxObjective P' f η B := by
  have hA : A.Nonempty := hInter.mono Finset.inter_subset_left
  have hB : B.Nonempty := hInter.mono Finset.inter_subset_right
  have hUnion : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  have hU_int := integrable_sup'_add_noise f hInt (A ∪ B) hUnion
  have hI_int := integrable_sup'_add_noise f hInt (A ∩ B) hInter
  have hA_int := integrable_sup'_add_noise f hInt A hA
  have hB_int := integrable_sup'_add_noise f hInt B hB
  rw [discobaxObjective_of_nonempty P' f η hUnion, discobaxObjective_of_nonempty P' f η hInter,
    discobaxObjective_of_nonempty P' f η hA, discobaxObjective_of_nonempty P' f η hB,
    ← integral_add hU_int hI_int, ← integral_add hA_int hB_int]
  refine integral_mono (hU_int.add hI_int) (hA_int.add hB_int) fun ω' ↦ ?_
  dsimp only [Pi.add_apply]
  obtain ⟨x, hxU, hxSup⟩ := Finset.exists_mem_eq_sup' hUnion (fun z ↦ f z + η ω' z)
  obtain ⟨y, hyI, hySup⟩ := Finset.exists_mem_eq_sup' hInter (fun z ↦ f z + η ω' z)
  rw [hxSup, hySup]
  rcases Finset.mem_union.mp hxU with hxA | hxB
  · exact add_le_add
      (Finset.le_sup' (fun z ↦ f z + η ω' z) hxA)
      (Finset.le_sup' (fun z ↦ f z + η ω' z) (Finset.mem_inter.mp hyI).2)
  · rw [add_comm (f x + η ω' x)]
    exact add_le_add
      (Finset.le_sup' (fun z ↦ f z + η ω' z) (Finset.mem_inter.mp hyI).1)
      (Finset.le_sup' (fun z ↦ f z + η ω' z) hxB)

/-- When all effective values `f x + η ω' x` are nonnegative, `discobaxObjective` satisfies
`TauCeti.IsSubmodular` across the entire `Finset X` lattice (including `∅`). -/
theorem isSubmodular_discobaxObjective_of_nonneg {Ω' X : Type*} [MeasurableSpace Ω']
    [DecidableEq X] {P' : Measure Ω'} [IsFiniteMeasure P'] {f : X → ℝ} {η : Ω' → X → ℝ}
    (hInt : ∀ x, Integrable (fun ω' ↦ η ω' x) P')
    (hnn : ∀ ω' x, 0 ≤ f x + η ω' x) :
    TauCeti.IsSubmodular (discobaxObjective P' f η) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  change discobaxObjective P' f η (A ∪ B) + discobaxObjective P' f η (A ∩ B) ≤
    discobaxObjective P' f η A + discobaxObjective P' f η B
  by_cases hInter : (A ∩ B).Nonempty
  · exact discobaxObjective_submodular_of_nonempty hInt hInter
  · have hEmpty : A ∩ B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hInter
    have hzero : discobaxObjective P' f η (A ∩ B) = 0 := by
      simp [discobaxObjective, hEmpty]
    rw [hzero, add_zero]
    have hint (S : Finset X) : Integrable
        (fun ω' ↦ if hS : S.Nonempty then S.sup' hS (fun x ↦ f x + η ω' x) else 0) P' := by
      by_cases hS : S.Nonempty
      · refine (integrable_sup'_add_noise f hInt S hS).congr ?_
        filter_upwards with ω'
        simp [hS]
      · simp [hS]
    simp only [discobaxObjective]
    rw [← integral_add (hint A) (hint B)]
    refine integral_mono (hint (A ∪ B)) ((hint A).add (hint B)) fun ω' ↦ ?_
    dsimp only [Pi.add_apply]
    by_cases hU : (A ∪ B).Nonempty
    · obtain ⟨x, hxU, hxSup⟩ := Finset.exists_mem_eq_sup' hU (fun z ↦ f z + η ω' z)
      have hU_eq :
          (if h : (A ∪ B).Nonempty then (A ∪ B).sup' h (fun z ↦ f z + η ω' z) else 0) =
            (A ∪ B).sup' hU (fun z ↦ f z + η ω' z) := by simp [hU]
      rw [hU_eq, hxSup]
      rcases Finset.mem_union.mp hxU with hxA | hxB
      · have hA : A.Nonempty := ⟨x, hxA⟩
        have hB_nn :
            0 ≤ if hB : B.Nonempty then B.sup' hB (fun z ↦ f z + η ω' z) else 0 := by
          split_ifs with hB
          · obtain ⟨b, hb⟩ := hB
            exact (hnn ω' b).trans (Finset.le_sup' (fun z ↦ f z + η ω' z) hb)
          · exact le_rfl
        have hA_eq :
            (if h : A.Nonempty then A.sup' h (fun z ↦ f z + η ω' z) else 0) =
              A.sup' hA (fun z ↦ f z + η ω' z) := by simp [hA]
        rw [hA_eq]
        linarith [Finset.le_sup' (fun z ↦ f z + η ω' z) hxA]
      · have hB : B.Nonempty := ⟨x, hxB⟩
        have hA_nn :
            0 ≤ if hA : A.Nonempty then A.sup' hA (fun z ↦ f z + η ω' z) else 0 := by
          split_ifs with hA
          · obtain ⟨a, ha⟩ := hA
            exact (hnn ω' a).trans (Finset.le_sup' (fun z ↦ f z + η ω' z) ha)
          · exact le_rfl
        have hB_eq :
            (if h : B.Nonempty then B.sup' h (fun z ↦ f z + η ω' z) else 0) =
              B.sup' hB (fun z ↦ f z + η ω' z) := by simp [hB]
        rw [hB_eq]
        linarith [Finset.le_sup' (fun z ↦ f z + η ω' z) hxB]
    · have hAn : ¬ A.Nonempty := fun h ↦ hU (h.mono Finset.subset_union_left)
      have hBn : ¬ B.Nonempty := fun h ↦ hU (h.mono Finset.subset_union_right)
      simp [hU, hAn, hBn]

end MetricsAndDiscoBAX

/-! ### 3. Gaussian differential entropy and posterior uncertainty equivalence -/

section GaussianEntropy

/-- For univariate Gaussian distributions `gaussianReal μ₁ v₁` and `gaussianReal μ₂ v₂`,
differential entropy is monotone in variance (`v₁ ≤ v₂`), including degenerate `v = 0`. -/
theorem diffEntropy_gaussianReal_le_iff {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0} :
    InformationTheory.diffEntropy (gaussianReal μ₁ v₁) ≤
      InformationTheory.diffEntropy (gaussianReal μ₂ v₂) ↔ v₁ ≤ v₂ := by
  by_cases hv₁ : v₁ = 0
  · subst hv₁
    rw [InformationTheory.diffEntropy_gaussianReal_zero]
    simp
  · by_cases hv₂ : v₂ = 0
    · subst hv₂
      rw [InformationTheory.diffEntropy_gaussianReal μ₁ hv₁,
        InformationTheory.diffEntropy_gaussianReal_zero, le_bot_iff]
      exact iff_of_false (EReal.coe_ne_bot _) (not_le.mpr (pos_iff_ne_zero.mpr hv₁))
    · rw [InformationTheory.diffEntropy_gaussianReal μ₁ hv₁,
        InformationTheory.diffEntropy_gaussianReal μ₂ hv₂, EReal.coe_le_coe_iff]
      have hv₁_pos : (0 : ℝ) < v₁ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
      have hv₂_pos : (0 : ℝ) < v₂ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
      have hpi : 0 < 2 * Real.pi * Real.exp 1 := by positivity
      constructor
      · intro h
        have hlog : Real.log (2 * Real.pi * Real.exp 1 * v₁) ≤
            Real.log (2 * Real.pi * Real.exp 1 * v₂) := by linarith
        have hmul : 2 * Real.pi * Real.exp 1 * (v₁ : ℝ) ≤ 2 * Real.pi * Real.exp 1 * (v₂ : ℝ) :=
          (Real.log_le_log_iff (mul_pos hpi hv₁_pos) (mul_pos hpi hv₂_pos)).mp hlog
        exact NNReal.coe_le_coe.mp ((mul_le_mul_iff_right₀ hpi).mp hmul)
      · intro hle
        have hmul : 2 * Real.pi * Real.exp 1 * (v₁ : ℝ) ≤ 2 * Real.pi * Real.exp 1 * (v₂ : ℝ) :=
          mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hle) hpi.le
        have hlog : Real.log (2 * Real.pi * Real.exp 1 * v₁) ≤
            Real.log (2 * Real.pi * Real.exp 1 * v₂) :=
          Real.log_le_log (mul_pos hpi hv₁_pos) hmul
        linarith

/-- For univariate Gaussian distributions, differential entropy ordering coincides with
standard-deviation ordering. -/
theorem diffEntropy_gaussianReal_le_iff_sqrt {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0} :
    InformationTheory.diffEntropy (gaussianReal μ₁ v₁) ≤
      InformationTheory.diffEntropy (gaussianReal μ₂ v₂) ↔
        Real.sqrt (v₁ : ℝ) ≤ Real.sqrt (v₂ : ℝ) := by
  rw [diffEntropy_gaussianReal_le_iff, Real.sqrt_le_sqrt_iff v₂.coe_nonneg,
    NNReal.coe_le_coe]

end GaussianEntropy

/-! ### 4. Filtrations, posterior statistics, and PS-BAX execution specification -/

section PSBAXModel

/-- Data filtration `ℱ n = σ(𝒟₀, (x₀, y₀), ..., (x_{n-1}, y_{n-1}))` (0-indexed: `ℱ 0 = σ(𝒟₀)`
corresponds to `ℱ₁` in 1-based indexing). -/
noncomputable def dataFiltration {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) : Filtration ℕ mΩ where
  seq := Nat.rec D0.1 fun n m ↦ m ⊔ MeasurableSpace.comap (fun ω ↦ (x n ω, y n ω)) inferInstance
  mono' := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  le' n := by
    induction n with
    | zero => exact D0.2
    | succ n ih => exact sup_le ih (Measurable.comap_le ((hx n).prodMk (hy n)))

/-- Base-step evaluation of `dataFiltration`. -/
@[simp]
theorem dataFiltration_zero {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    (D0 : { m : MeasurableSpace Ω // m ≤ mΩ }) (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) :
    dataFiltration D0 x hx y hy 0 = D0.1 := by
  rfl

/-- Step-successor evaluation of `dataFiltration`. -/
@[simp]
theorem dataFiltration_succ {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    (D0 : { m : MeasurableSpace Ω // m ≤ mΩ }) (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) (n : ℕ) :
    dataFiltration D0 x hx y hy (n + 1) =
      dataFiltration D0 x hx y hy n ⊔
        MeasurableSpace.comap (fun ω ↦ (x n ω, y n ω)) inferInstance := by
  rfl

/-- Algorithm history filtration `𝒢 n = σ(𝒟₀, (f̃₀, x₀, y₀), ..., (f̃_{n-1}, x_{n-1}, y_{n-1}))`
augmenting `dataFiltration` with previously drawn posterior samples. -/
noncomputable def histFiltration {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (fSample : ℕ → Ω → X → ℝ) (hfS : ∀ k, Measurable (fSample k))
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) : Filtration ℕ mΩ where
  seq := Nat.rec D0.1 fun n m ↦
    m ⊔ MeasurableSpace.comap (fun ω ↦ (fSample n ω, x n ω, y n ω)) inferInstance
  mono' := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  le' n := by
    induction n with
    | zero => exact D0.2
    | succ n ih =>
      exact sup_le ih (Measurable.comap_le ((hfS n).prodMk ((hx n).prodMk (hy n))))

/-- Base-step evaluation of `histFiltration`. -/
@[simp]
theorem histFiltration_zero {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    (D0 : { m : MeasurableSpace Ω // m ≤ mΩ }) (fSample : ℕ → Ω → X → ℝ)
    (hfS : ∀ k, Measurable (fSample k)) (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) :
    histFiltration D0 fSample hfS x hx y hy 0 = D0.1 := by
  rfl

/-- Step-successor evaluation of `histFiltration`. -/
@[simp]
theorem histFiltration_succ {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    (D0 : { m : MeasurableSpace Ω // m ≤ mΩ }) (fSample : ℕ → Ω → X → ℝ)
    (hfS : ∀ k, Measurable (fSample k)) (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) (n : ℕ) :
    histFiltration D0 fSample hfS x hx y hy (n + 1) =
      histFiltration D0 fSample hfS x hx y hy n ⊔
        MeasurableSpace.comap (fun ω ↦ (fSample n ω, x n ω, y n ω)) inferInstance := by
  rfl

/-- Pre-noise oracle filtration generated by `D0`, the true function `f`, posterior samples
`fSample 0..n`, selected inputs `x 0..n`, and prior noises `ε 0..(n-1)`. -/
noncomputable def oracleFiltration {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (f : Ω → X → ℝ) (hf : Measurable f)
    (fSample : ℕ → Ω → X → ℝ) (hfS : ∀ k, Measurable (fSample k))
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (ε : ℕ → Ω → ℝ) (hε : ∀ k, Measurable (ε k)) : Filtration ℕ mΩ where
  seq := Nat.rec
    (D0.1 ⊔ MeasurableSpace.comap f inferInstance ⊔
      MeasurableSpace.comap (fSample 0) inferInstance ⊔
      MeasurableSpace.comap (x 0) inferInstance)
    fun n m ↦
      m ⊔ MeasurableSpace.comap (ε n) inferInstance ⊔
        MeasurableSpace.comap (fSample (n + 1)) inferInstance ⊔
        MeasurableSpace.comap (x (n + 1)) inferInstance
  mono' := monotone_nat_of_le_succ fun _ ↦ le_sup_left.trans (le_sup_left.trans le_sup_left)
  le' n := by
    induction n with
    | zero =>
      exact sup_le (sup_le (sup_le D0.2 (Measurable.comap_le hf))
        (Measurable.comap_le (hfS 0))) (Measurable.comap_le (hx 0))
    | succ n ih =>
      exact sup_le (sup_le (sup_le ih (Measurable.comap_le (hε n)))
        (Measurable.comap_le (hfS (n + 1)))) (Measurable.comap_le (hx (n + 1)))

/-- Base-step evaluation of `oracleFiltration`. -/
@[simp]
theorem oracleFiltration_zero {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    (D0 : { m : MeasurableSpace Ω // m ≤ mΩ }) (f : Ω → X → ℝ) (hf : Measurable f)
    (fSample : ℕ → Ω → X → ℝ) (hfS : ∀ k, Measurable (fSample k))
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (ε : ℕ → Ω → ℝ) (hε : ∀ k, Measurable (ε k)) :
    oracleFiltration D0 f hf fSample hfS x hx ε hε 0 =
      D0.1 ⊔ MeasurableSpace.comap f inferInstance ⊔
        MeasurableSpace.comap (fSample 0) inferInstance ⊔
        MeasurableSpace.comap (x 0) inferInstance := by
  rfl

/-- Step-successor evaluation of `oracleFiltration`. -/
@[simp]
theorem oracleFiltration_succ {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    (D0 : { m : MeasurableSpace Ω // m ≤ mΩ }) (f : Ω → X → ℝ) (hf : Measurable f)
    (fSample : ℕ → Ω → X → ℝ) (hfS : ∀ k, Measurable (fSample k))
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (ε : ℕ → Ω → ℝ) (hε : ∀ k, Measurable (ε k)) (n : ℕ) :
    oracleFiltration D0 f hf fSample hfS x hx ε hε (n + 1) =
      oracleFiltration D0 f hf fSample hfS x hx ε hε n ⊔
        MeasurableSpace.comap (ε n) inferInstance ⊔
        MeasurableSpace.comap (fSample (n + 1)) inferInstance ⊔
        MeasurableSpace.comap (x (n + 1)) inferInstance := by
  rfl

/-- `dataFiltration` is everywhere coarser than `histFiltration`. -/
theorem dataFiltration_le_histFiltration {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (fSample : ℕ → Ω → X → ℝ) (hfS : ∀ k, Measurable (fSample k))
    (x : ℕ → Ω → X) (hx : ∀ k, Measurable (x k))
    (y : ℕ → Ω → ℝ) (hy : ∀ k, Measurable (y k)) (n : ℕ) :
    dataFiltration D0 x hx y hy n ≤ histFiltration D0 fSample hfS x hx y hy n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    refine sup_le (ih.trans le_sup_left) ?_
    have hsub : MeasurableSpace.comap (fun ω ↦ (x n ω, y n ω)) inferInstance ≤
        MeasurableSpace.comap (fun ω ↦ (fSample n ω, x n ω, y n ω)) inferInstance := by
      rw [show (fun ω ↦ (x n ω, y n ω)) = Prod.snd ∘ fun ω ↦ (fSample n ω, x n ω, y n ω)
        from rfl, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le
    exact hsub.trans le_sup_right

/-- `x n` is measurable with respect to `oracleFiltration ... n`. -/
theorem measurable_oracleFiltration_x {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] {D0 : { m : MeasurableSpace Ω // m ≤ mΩ }}
    {f : Ω → X → ℝ} (hf : Measurable f)
    {fSample : ℕ → Ω → X → ℝ} (hfS : ∀ k, Measurable (fSample k))
    {x : ℕ → Ω → X} (hx : ∀ k, Measurable (x k))
    {ε : ℕ → Ω → ℝ} (hε : ∀ k, Measurable (ε k)) (n : ℕ) :
    Measurable[oracleFiltration D0 f hf fSample hfS x hx ε hε n] (x n) := by
  cases n with
  | zero => exact measurable_iff_comap_le.mpr le_sup_right
  | succ n => exact measurable_iff_comap_le.mpr le_sup_right

/-- `ε n` is measurable with respect to `oracleFiltration ... (n + 1)`. -/
theorem measurable_oracleFiltration_noise {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] {D0 : { m : MeasurableSpace Ω // m ≤ mΩ }}
    {f : Ω → X → ℝ} (hf : Measurable f)
    {fSample : ℕ → Ω → X → ℝ} (hfS : ∀ k, Measurable (fSample k))
    {x : ℕ → Ω → X} (hx : ∀ k, Measurable (x k))
    {ε : ℕ → Ω → ℝ} (hε : ∀ k, Measurable (ε k)) (n : ℕ) :
    Measurable[oracleFiltration D0 f hf fSample hfS x hx ε hε (n + 1)] (ε n) :=
  measurable_iff_comap_le.mpr (le_sup_right.trans (le_sup_left.trans le_sup_left))

/-- Conditional probability `P[1_E | m]` of an event `E : Set Ω` given a sub-`σ`-algebra `m`. -/
noncomputable def condProb {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) (m : MeasurableSpace Ω) (E : Set Ω) : Ω → ℝ :=
  MeasureTheory.condExp (m₀ := mΩ) m P (E.indicator (1 : Ω → ℝ))

/-- Unfolding identity for `condProb`. -/
theorem condProb_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) (m : MeasurableSpace Ω) (E : Set Ω) :
    condProb P m E = MeasureTheory.condExp (m₀ := mΩ) m P (E.indicator (1 : Ω → ℝ)) := by
  rfl

/-- Posterior mean `μ(pt) = E[f(pt) | m]` given sub-`σ`-algebra `m`. -/
noncomputable def postMean {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) (m : MeasurableSpace Ω) (f : Ω → X → ℝ) (pt : X) : Ω → ℝ :=
  MeasureTheory.condExp (m₀ := mΩ) m P (fun ω ↦ f ω pt)

/-- Unfolding identity for `postMean`. -/
theorem postMean_def {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) (m : MeasurableSpace Ω) (f : Ω → X → ℝ) (pt : X) :
    postMean P m f pt = MeasureTheory.condExp (m₀ := mΩ) m P (fun ω ↦ f ω pt) := by
  rfl

/-- Posterior conditional variance `Var[f(pt) | m]` given sub-`σ`-algebra `m`. -/
noncomputable def postVar {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) (m : MeasurableSpace Ω) (f : Ω → X → ℝ) (pt : X) : Ω → ℝ :=
  ProbabilityTheory.condVar (m₀ := mΩ) m (fun ω ↦ f ω pt) P

/-- Unfolding identity for `postVar`. -/
theorem postVar_def {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) (m : MeasurableSpace Ω) (f : Ω → X → ℝ) (pt : X) :
    postVar P m f pt = ProbabilityTheory.condVar (m₀ := mΩ) m (fun ω ↦ f ω pt) P := by
  rfl

/-- Posterior standard deviation `σ(pt) = √Var[f(pt) | m]` given sub-`σ`-algebra `m`. -/
noncomputable def postStd {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) (m : MeasurableSpace Ω) (f : Ω → X → ℝ) (pt : X) (ω : Ω) : ℝ :=
  Real.sqrt (postVar P m f pt ω)

/-- Unfolding identity for `postStd`. -/
theorem postStd_def {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) (m : MeasurableSpace Ω) (f : Ω → X → ℝ) (pt : X) (ω : Ω) :
    postStd P m f pt ω = Real.sqrt (postVar P m f pt ω) := by
  rfl

/-- `postStd` is everywhere nonnegative. -/
theorem postStd_nonneg {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) (m : MeasurableSpace Ω) (f : Ω → X → ℝ) (pt : X) (ω : Ω) :
    0 ≤ postStd P m f pt ω :=
  Real.sqrt_nonneg _

/-- At any `ω` where the posterior variances `postVar P m f x₁ ω` and `postVar P m f x₂ ω` are
nonnegative, comparing the univariate Gaussian differential entropies of the posterior marginals is
equivalent to comparing `postStd P m f x₁ ω` and `postStd P m f x₂ ω`. -/
theorem diffEntropy_gaussianReal_postStd_le_iff {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure[mΩ] Ω) (m : MeasurableSpace Ω) (f : Ω → X → ℝ) {x₁ x₂ : X} {ω : Ω}
    (h₁ : 0 ≤ postVar P m f x₁ ω) (h₂ : 0 ≤ postVar P m f x₂ ω) :
    InformationTheory.diffEntropy
        (gaussianReal (postMean P m f x₁ ω) (postVar P m f x₁ ω).toNNReal) ≤
      InformationTheory.diffEntropy
        (gaussianReal (postMean P m f x₂ ω) (postVar P m f x₂ ω).toNNReal) ↔
      postStd P m f x₁ ω ≤ postStd P m f x₂ ω := by
  rw [diffEntropy_gaussianReal_le_iff_sqrt, Real.coe_toNNReal _ h₁,
    Real.coe_toNNReal _ h₂, postStd_def, postStd_def]

/-- Specification of sequential posterior-sampling Bayesian algorithm execution (PS-BAX) under a
Gaussian process prior and i.i.d. `N(0, v)` observation noise. -/
structure IsPSBAXExecution {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → X → ℝ) (O : (X → ℝ) → Set X) (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (fSample : ℕ → Ω → X → ℝ) (x : ℕ → Ω → X) (ε : ℕ → Ω → ℝ)
    (v : ℝ≥0) (y : ℕ → Ω → ℝ) : Prop where
  /-- The true objective `f` follows a Gaussian process prior under `P`. -/
  prior_gp : IsGaussianProcess (fun pt ω ↦ f ω pt) P
  /-- `f` is measurable as a function-valued random variable. -/
  f_meas : Measurable f
  /-- For every subset `S : Set X`, the level event `{g | O g = S}` is measurable. -/
  O_meas : ∀ S : Set X, MeasurableSet {g : X → ℝ | O g = S}
  /-- Each posterior sample `fSample k` is measurable. -/
  fSample_meas : ∀ k, Measurable (fSample k)
  /-- Each selected query point `x k` is measurable. -/
  x_meas : ∀ k, Measurable (x k)
  /-- Each observation noise `ε k` is measurable. -/
  ε_meas : ∀ k, Measurable (ε k)
  /-- Each observation `y k` is measurable. -/
  y_meas : ∀ k, Measurable (y k)
  /-- Noisy observation equation `y n = f(x n) + ε n`. -/
  obs_eq : ∀ n ω, y n ω = f ω (x n ω) + ε n ω
  /-- Observation noises are identically distributed as `gaussianReal 0 v`. -/
  noise_law : ∀ n, HasLaw (ε n) (gaussianReal 0 v) P
  /-- At step `n`, `ε n` is independent of the prior, initial data, past noises, and queries up
  to step `n`. -/
  noise_indep : ∀ n,
    Indep (MeasurableSpace.comap (ε n) inferInstance)
      (oracleFiltration D0 f f_meas fSample fSample_meas x x_meas ε ε_meas n) P
  /-- Conditional posterior sampling law: conditionally on the past algorithm history `𝒢 n`
  together with the latent objective `f`, `fSample n` is conditionally independent of `(f, 𝒢 n)`
  given `𝒟 n` and matches the posterior distribution of `f` given `𝒟 n`. -/
  posterior_sample : ∀ n (B : Set (X → ℝ)), MeasurableSet B →
    condProb P
      (histFiltration D0 fSample fSample_meas x x_meas y y_meas n ⊔
        MeasurableSpace.comap f inferInstance)
      (fSample n ⁻¹' B) =ᵐ[P]
    condProb P (dataFiltration D0 x x_meas y y_meas n) (f ⁻¹' B)
  /-- Adaptedness of query selection: `x n` depends measurably only on the current data `𝒟 n`
  and the step-`n` posterior draw `fSample n`. -/
  x_adapted : ∀ n,
    Measurable[dataFiltration D0 x x_meas y y_meas n ⊔
      MeasurableSpace.comap (fSample n) inferInstance] (x n)
  /-- When the sampled target set `O (fSample n ω)` is nonempty, `x n ω` lies in it. -/
  x_mem_of_nonempty : ∀ n ω, (O (fSample n ω)).Nonempty → x n ω ∈ O (fSample n ω)
  /-- `x n ω` maximizes posterior standard deviation `postStd` over `O (fSample n ω)` given
  `𝒟 n`. -/
  x_max_std : ∀ n ω, ∀ x' ∈ O (fSample n ω),
    postStd P (dataFiltration D0 x x_meas y y_meas n) f x' ω ≤
      postStd P (dataFiltration D0 x x_meas y y_meas n) f (x n ω) ω

/-- Tower-projected posterior sampling law conditioned on the algorithm history `𝒢 n`. -/
theorem IsPSBAXExecution.posterior_sample_hist {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X → ℝ} {O : (X → ℝ) → Set X} {D0 : { m : MeasurableSpace Ω // m ≤ mΩ }}
    {fSample : ℕ → Ω → X → ℝ} {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    {v : ℝ≥0} {y : ℕ → Ω → ℝ}
    (h : IsPSBAXExecution P f O D0 fSample x ε v y) (n : ℕ)
    {B : Set (X → ℝ)} (hB : MeasurableSet B) :
    condProb P (histFiltration D0 fSample h.fSample_meas x h.x_meas y h.y_meas n)
        (fSample n ⁻¹' B) =ᵐ[P]
      condProb P (dataFiltration D0 x h.x_meas y h.y_meas n) (f ⁻¹' B) := by
  let 𝒢 := histFiltration D0 fSample h.fSample_meas x h.x_meas y h.y_meas
  let 𝒟 := dataFiltration D0 x h.x_meas y h.y_meas
  have hLHS : P[P[(fSample n ⁻¹' B).indicator (1 : Ω → ℝ) |
      𝒢 n ⊔ MeasurableSpace.comap f inferInstance] | 𝒢 n] =ᵐ[P]
      P[(fSample n ⁻¹' B).indicator (1 : Ω → ℝ) | 𝒢 n] :=
    condExp_condExp_of_le le_sup_left (sup_le (𝒢.le n) h.f_meas.comap_le)
  have hSM : StronglyMeasurable[𝒢 n]
      (P[(f ⁻¹' B).indicator (1 : Ω → ℝ) | 𝒟 n]) :=
    stronglyMeasurable_condExp.mono
      (dataFiltration_le_histFiltration D0 fSample h.fSample_meas x h.x_meas y h.y_meas n)
  have hRHS : P[P[(f ⁻¹' B).indicator (1 : Ω → ℝ) | 𝒟 n] | 𝒢 n] =ᵐ[P]
      P[(f ⁻¹' B).indicator (1 : Ω → ℝ) | 𝒟 n] :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝒢.le n) hSM integrable_condExp)
  have hMid : P[P[(fSample n ⁻¹' B).indicator (1 : Ω → ℝ) |
      𝒢 n ⊔ MeasurableSpace.comap f inferInstance] | 𝒢 n] =ᵐ[P]
      P[P[(f ⁻¹' B).indicator (1 : Ω → ℝ) | 𝒟 n] | 𝒢 n] := by
    refine condExp_congr_ae ?_
    simpa only [condProb_def] using h.posterior_sample n B hB
  rw [condProb_def, condProb_def]
  exact hLHS.symm.trans (hMid.trans hRHS)

/-- Specialization of `posterior_sample_hist` to target-set events `{O (fSample n) = S}` vs
`{O f = S}`. -/
theorem IsPSBAXExecution.posterior_target_eq {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → X → ℝ} {O : (X → ℝ) → Set X} {D0 : { m : MeasurableSpace Ω // m ≤ mΩ }}
    {fSample : ℕ → Ω → X → ℝ} {x : ℕ → Ω → X} {ε : ℕ → Ω → ℝ}
    {v : ℝ≥0} {y : ℕ → Ω → ℝ}
    (h : IsPSBAXExecution P f O D0 fSample x ε v y) (n : ℕ) (S : Set X) :
    condProb P (histFiltration D0 fSample h.fSample_meas x h.x_meas y h.y_meas n)
        {ω | O (fSample n ω) = S} =ᵐ[P]
      condProb P (dataFiltration D0 x h.x_meas y h.y_meas n)
        {ω | O (f ω) = S} := by
  simpa only [Set.preimage_ofPred_eq] using
    h.posterior_sample_hist n (h.O_meas S)

/-- Batch data filtration `𝒟_n^batch` generated by `D0` and the pairs `(xBatch k r, yBatch k r)`
for rounds `k < n` and batch coordinates `r : Fin q`. -/
noncomputable def batchDataFiltration {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] {q : ℕ} (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (xBatch : ℕ → Fin q → Ω → X) (hx : ∀ n j, Measurable (xBatch n j))
    (yBatch : ℕ → Fin q → Ω → ℝ) (hy : ∀ n j, Measurable (yBatch n j)) :
    Filtration ℕ mΩ where
  seq := Nat.rec D0.1 fun n m ↦
    m ⊔ ⨆ r : Fin q, MeasurableSpace.comap (fun ω ↦ (xBatch n r ω, yBatch n r ω)) inferInstance
  mono' := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  le' n := by
    induction n with
    | zero => exact D0.2
    | succ n ih =>
      exact sup_le ih (iSup_le fun r ↦ Measurable.comap_le ((hx n r).prodMk (hy n r)))

/-- Base-step evaluation of `batchDataFiltration`. -/
@[simp]
theorem batchDataFiltration_zero {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {q : ℕ} (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (xBatch : ℕ → Fin q → Ω → X) (hx : ∀ n j, Measurable (xBatch n j))
    (yBatch : ℕ → Fin q → Ω → ℝ) (hy : ∀ n j, Measurable (yBatch n j)) :
    batchDataFiltration D0 xBatch hx yBatch hy 0 = D0.1 := by
  rfl

/-- Step-successor evaluation of `batchDataFiltration`. -/
@[simp]
theorem batchDataFiltration_succ {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {q : ℕ} (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (xBatch : ℕ → Fin q → Ω → X) (hx : ∀ n j, Measurable (xBatch n j))
    (yBatch : ℕ → Fin q → Ω → ℝ) (hy : ∀ n j, Measurable (yBatch n j)) (n : ℕ) :
    batchDataFiltration D0 xBatch hx yBatch hy (n + 1) =
      batchDataFiltration D0 xBatch hx yBatch hy n ⊔
        ⨆ r : Fin q,
          MeasurableSpace.comap (fun ω ↦ (xBatch n r ω, yBatch n r ω)) inferInstance := by
  rfl

/-- Batch history filtration `𝒢_n^batch` augmenting `batchDataFiltration` with all prior-round
posterior sample families `fSampleBatch k i` (`k < n`, `i : Fin q`). -/
noncomputable def batchHistFiltration {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] {q : ℕ} (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (fSampleBatch : ℕ → Fin q → Ω → X → ℝ) (hfS : ∀ n i, Measurable (fSampleBatch n i))
    (xBatch : ℕ → Fin q → Ω → X) (hx : ∀ n j, Measurable (xBatch n j))
    (yBatch : ℕ → Fin q → Ω → ℝ) (hy : ∀ n j, Measurable (yBatch n j)) :
    Filtration ℕ mΩ where
  seq := Nat.rec D0.1 fun n m ↦
    m ⊔ (⨆ i : Fin q, MeasurableSpace.comap (fSampleBatch n i) inferInstance) ⊔
      (⨆ r : Fin q, MeasurableSpace.comap (fun ω ↦ (xBatch n r ω, yBatch n r ω)) inferInstance)
  mono' := monotone_nat_of_le_succ fun _ ↦ le_sup_left.trans le_sup_left
  le' n := by
    induction n with
    | zero => exact D0.2
    | succ n ih =>
      exact sup_le (sup_le ih (iSup_le fun i ↦ (hfS n i).comap_le))
        (iSup_le fun r ↦ ((hx n r).prodMk (hy n r)).comap_le)

/-- Base-step evaluation of `batchHistFiltration`. -/
@[simp]
theorem batchHistFiltration_zero {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {q : ℕ} (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (fSampleBatch : ℕ → Fin q → Ω → X → ℝ) (hfS : ∀ n i, Measurable (fSampleBatch n i))
    (xBatch : ℕ → Fin q → Ω → X) (hx : ∀ n j, Measurable (xBatch n j))
    (yBatch : ℕ → Fin q → Ω → ℝ) (hy : ∀ n j, Measurable (yBatch n j)) :
    batchHistFiltration D0 fSampleBatch hfS xBatch hx yBatch hy 0 = D0.1 := by
  rfl

/-- Step-successor evaluation of `batchHistFiltration`. -/
@[simp]
theorem batchHistFiltration_succ {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {q : ℕ} (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (fSampleBatch : ℕ → Fin q → Ω → X → ℝ) (hfS : ∀ n i, Measurable (fSampleBatch n i))
    (xBatch : ℕ → Fin q → Ω → X) (hx : ∀ n j, Measurable (xBatch n j))
    (yBatch : ℕ → Fin q → Ω → ℝ) (hy : ∀ n j, Measurable (yBatch n j)) (n : ℕ) :
    batchHistFiltration D0 fSampleBatch hfS xBatch hx yBatch hy (n + 1) =
      batchHistFiltration D0 fSampleBatch hfS xBatch hx yBatch hy n ⊔
        (⨆ i : Fin q, MeasurableSpace.comap (fSampleBatch n i) inferInstance) ⊔
        (⨆ r : Fin q,
          MeasurableSpace.comap (fun ω ↦ (xBatch n r ω, yBatch n r ω)) inferInstance) := by
  rfl

/-- `batchDataFiltration` is everywhere coarser than `batchHistFiltration`. -/
theorem batchDataFiltration_le_batchHistFiltration {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] {q : ℕ} (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (fSampleBatch : ℕ → Fin q → Ω → X → ℝ) (hfS : ∀ n i, Measurable (fSampleBatch n i))
    (xBatch : ℕ → Fin q → Ω → X) (hx : ∀ n j, Measurable (xBatch n j))
    (yBatch : ℕ → Fin q → Ω → ℝ) (hy : ∀ n j, Measurable (yBatch n j)) (n : ℕ) :
    batchDataFiltration D0 xBatch hx yBatch hy n ≤
      batchHistFiltration D0 fSampleBatch hfS xBatch hx yBatch hy n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact sup_le (ih.trans (le_sup_left.trans le_sup_left)) le_sup_right

/-- Pre-noise batch oracle filtration generated by `D0`, the latent function `f`, batch posterior
draws `fSampleBatch 0..n`, batch queries `xBatch 0..n`, and past noises `εBatch 0..(n-1)`. -/
noncomputable def batchOracleFiltration {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] {q : ℕ} (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (f : Ω → X → ℝ) (hf : Measurable f)
    (fSampleBatch : ℕ → Fin q → Ω → X → ℝ) (hfS : ∀ n i, Measurable (fSampleBatch n i))
    (xBatch : ℕ → Fin q → Ω → X) (hx : ∀ n j, Measurable (xBatch n j))
    (εBatch : ℕ → Fin q → Ω → ℝ) (hε : ∀ n j, Measurable (εBatch n j)) :
    Filtration ℕ mΩ where
  seq := Nat.rec
    (D0.1 ⊔ MeasurableSpace.comap f inferInstance ⊔
      (⨆ i : Fin q, MeasurableSpace.comap (fSampleBatch 0 i) inferInstance) ⊔
      (⨆ j : Fin q, MeasurableSpace.comap (xBatch 0 j) inferInstance))
    fun n m ↦
      m ⊔ (⨆ j : Fin q, MeasurableSpace.comap (εBatch n j) inferInstance) ⊔
        (⨆ i : Fin q, MeasurableSpace.comap (fSampleBatch (n + 1) i) inferInstance) ⊔
        (⨆ j : Fin q, MeasurableSpace.comap (xBatch (n + 1) j) inferInstance)
  mono' := monotone_nat_of_le_succ fun _ ↦ le_sup_left.trans (le_sup_left.trans le_sup_left)
  le' n := by
    induction n with
    | zero =>
      exact sup_le (sup_le (sup_le D0.2 hf.comap_le)
        (iSup_le fun i ↦ (hfS 0 i).comap_le)) (iSup_le fun j ↦ (hx 0 j).comap_le)
    | succ n ih =>
      exact sup_le (sup_le (sup_le ih (iSup_le fun j ↦ (hε n j).comap_le))
        (iSup_le fun i ↦ (hfS (n + 1) i).comap_le)) (iSup_le fun j ↦ (hx (n + 1) j).comap_le)

/-- Base-step evaluation of `batchOracleFiltration`. -/
@[simp]
theorem batchOracleFiltration_zero {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {q : ℕ} (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (f : Ω → X → ℝ) (hf : Measurable f)
    (fSampleBatch : ℕ → Fin q → Ω → X → ℝ) (hfS : ∀ n i, Measurable (fSampleBatch n i))
    (xBatch : ℕ → Fin q → Ω → X) (hx : ∀ n j, Measurable (xBatch n j))
    (εBatch : ℕ → Fin q → Ω → ℝ) (hε : ∀ n j, Measurable (εBatch n j)) :
    batchOracleFiltration D0 f hf fSampleBatch hfS xBatch hx εBatch hε 0 =
      D0.1 ⊔ MeasurableSpace.comap f inferInstance ⊔
        (⨆ i : Fin q, MeasurableSpace.comap (fSampleBatch 0 i) inferInstance) ⊔
        (⨆ j : Fin q, MeasurableSpace.comap (xBatch 0 j) inferInstance) := by
  rfl

/-- Step-successor evaluation of `batchOracleFiltration`. -/
@[simp]
theorem batchOracleFiltration_succ {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]
    {q : ℕ} (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (f : Ω → X → ℝ) (hf : Measurable f)
    (fSampleBatch : ℕ → Fin q → Ω → X → ℝ) (hfS : ∀ n i, Measurable (fSampleBatch n i))
    (xBatch : ℕ → Fin q → Ω → X) (hx : ∀ n j, Measurable (xBatch n j))
    (εBatch : ℕ → Fin q → Ω → ℝ) (hε : ∀ n j, Measurable (εBatch n j)) (n : ℕ) :
    batchOracleFiltration D0 f hf fSampleBatch hfS xBatch hx εBatch hε (n + 1) =
      batchOracleFiltration D0 f hf fSampleBatch hfS xBatch hx εBatch hε n ⊔
        (⨆ j : Fin q, MeasurableSpace.comap (εBatch n j) inferInstance) ⊔
        (⨆ i : Fin q, MeasurableSpace.comap (fSampleBatch (n + 1) i) inferInstance) ⊔
        (⨆ j : Fin q, MeasurableSpace.comap (xBatch (n + 1) j) inferInstance) := by
  rfl

/-- Specification of batch posterior-sampling Bayesian algorithm execution (batch PS-BAX) with
batch size `q`: under a Gaussian process prior and i.i.d. `N(0, v)` observation noise, each
iteration draws `q` conditionally i.i.d. posterior function samples `fSampleBatch n i` given the
batch data filtration and greedily selects `xBatch n j` in `⋃ i, O (fSampleBatch n i)` maximizing
conditional posterior standard deviation given prior data and earlier batch selections `r < j`. -/
structure IsBatchPSBAXExecution {Ω X : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℕ) (f : Ω → X → ℝ) (O : (X → ℝ) → Set X) (D0 : { m : MeasurableSpace Ω // m ≤ mΩ })
    (fSampleBatch : ℕ → Fin q → Ω → X → ℝ) (xBatch : ℕ → Fin q → Ω → X)
    (εBatch : ℕ → Fin q → Ω → ℝ) (v : ℝ≥0) (yBatch : ℕ → Fin q → Ω → ℝ) : Prop where
  /-- The true objective `f` follows a Gaussian process prior under `P`. -/
  prior_gp : IsGaussianProcess (fun pt ω ↦ f ω pt) P
  /-- `f` is measurable as a function-valued random variable. -/
  f_meas : Measurable f
  /-- For every subset `S : Set X`, the level event `{g | O g = S}` is measurable. -/
  O_meas : ∀ S : Set X, MeasurableSet {g : X → ℝ | O g = S}
  /-- Each batch posterior sample `fSampleBatch n i` is measurable. -/
  fSampleBatch_meas : ∀ n i, Measurable (fSampleBatch n i)
  /-- Each batch query point `xBatch n j` is measurable. -/
  x_meas : ∀ n j, Measurable (xBatch n j)
  /-- Each batch observation noise `εBatch n j` is measurable. -/
  ε_meas : ∀ n j, Measurable (εBatch n j)
  /-- Each batch observation `yBatch n j` is measurable. -/
  y_meas : ∀ n j, Measurable (yBatch n j)
  /-- Noisy observation equation `yBatch n j = f (xBatch n j) + εBatch n j`. -/
  obs_eq : ∀ n j ω, yBatch n j ω = f ω (xBatch n j ω) + εBatch n j ω
  /-- Observation noises across all iterations and batch slots follow `gaussianReal 0 v`. -/
  noise_law : ∀ n j, HasLaw (εBatch n j) (gaussianReal 0 v) P
  /-- At round `n`, the batch noise vector `εBatch n` is independent of the batch oracle
  filtration (prior `f`, initial data, past noises, past/current samples, and queries). -/
  noise_indep_past : ∀ n,
    Indep (⨆ j : Fin q, MeasurableSpace.comap (εBatch n j) inferInstance)
      (batchOracleFiltration D0 f f_meas fSampleBatch fSampleBatch_meas
        xBatch x_meas εBatch ε_meas n) P
  /-- Within each round `n`, the batch observation noises `εBatch n 0, ..., εBatch n (q - 1)` are
  mutually independent. -/
  noise_indep_coords : ∀ n, iIndepFun (fun j ω ↦ εBatch n j ω) P
  /-- Conditionally i.i.d. batch posterior sampling: conditionally on past batch history, the
  latent objective `f`, and all sibling batch samples `fSampleBatch n i'` (`i' ≠ i`), each draw
  `fSampleBatch n i` is conditionally independent of them given `batchDataFiltration ... n` and
  matches the posterior law of `f` given `batchDataFiltration ... n`. -/
  posterior_sample : ∀ n (i : Fin q) (B : Set (X → ℝ)), MeasurableSet B →
    condProb P
      (batchHistFiltration D0 fSampleBatch fSampleBatch_meas xBatch x_meas yBatch y_meas n ⊔
        MeasurableSpace.comap f inferInstance ⊔
        ⨆ (i' : Fin q) (_ : i' ≠ i), MeasurableSpace.comap (fSampleBatch n i') inferInstance)
      (fSampleBatch n i ⁻¹' B) =ᵐ[P]
    condProb P (batchDataFiltration D0 xBatch x_meas yBatch y_meas n) (f ⁻¹' B)
  /-- Adaptedness of batch query selection: `xBatch n j` depends measurably only on prior rounds,
  round-`n` posterior samples, and earlier batch points/observations `(xBatch n r, yBatch n r)`
  for `r < j`. -/
  x_adapted : ∀ n (j : Fin q),
    Measurable[batchDataFiltration D0 xBatch x_meas yBatch y_meas n ⊔
      (⨆ i : Fin q, MeasurableSpace.comap (fSampleBatch n i) inferInstance) ⊔
      ⨆ (r : Fin q) (_ : r < j),
        MeasurableSpace.comap (fun ω ↦ (xBatch n r ω, yBatch n r ω)) inferInstance]
      (xBatch n j)
  /-- When the candidate union `⋃ i, O (fSampleBatch n i ω)` is nonempty, every batch point
  `xBatch n j ω` belongs to it. -/
  x_mem_of_nonempty : ∀ n ω, (⋃ i : Fin q, O (fSampleBatch n i ω)).Nonempty →
    ∀ j : Fin q, xBatch n j ω ∈ ⋃ i : Fin q, O (fSampleBatch n i ω)
  /-- Each batch point `xBatch n j ω` greedily maximizes conditional posterior standard deviation
  over the candidate union given prior data and earlier batch selections `r < j`. -/
  greedy_max_std : ∀ n (j : Fin q) ω,
    let mBatch := batchDataFiltration D0 xBatch x_meas yBatch y_meas n ⊔
      ⨆ (r : Fin q) (_ : r < j),
        MeasurableSpace.comap (fun ω' ↦ (xBatch n r ω', yBatch n r ω')) inferInstance
    ∀ x' ∈ ⋃ i : Fin q, O (fSampleBatch n i ω),
      postStd P mBatch f x' ω ≤ postStd P mBatch f (xBatch n j ω) ω

/-- Monte Carlo approximation `H0 - L⁻¹ * ∑ l, Hcond l` of conditional differential entropy given
baseline entropy `H0` and `L` conditional entropy evaluations `Hcond`. -/
noncomputable def eigApprox (H0 : ℝ) (L : ℕ) (Hcond : Fin L → ℝ) : ℝ :=
  H0 - (L : ℝ)⁻¹ * ∑ l : Fin L, Hcond l

/-- Unfolding identity for `eigApprox`. -/
theorem eigApprox_def (H0 : ℝ) (L : ℕ) (Hcond : Fin L → ℝ) :
    eigApprox H0 L Hcond = H0 - (L : ℝ)⁻¹ * ∑ l : Fin L, Hcond l := by
  rfl

/-- Per-iteration PS-BAX operation count `P + M` for execution cost `P` and target-set size
`M`. -/
def psBaxComplexity (P M : ℕ) : ℕ :=
  P + M

/-- Unfolding identity for `psBaxComplexity`. -/
theorem psBaxComplexity_def (P M : ℕ) : psBaxComplexity P M = P + M := by
  rfl

/-- Per-iteration INFO-BAX operation count `(P + M^3 + N * M^2) * L` for execution cost `P`,
target-set size `M`, domain size `N`, and sample count `L`. -/
def infoBaxComplexity (P M N L : ℕ) : ℕ :=
  (P + M ^ 3 + N * M ^ 2) * L

/-- Unfolding identity for `infoBaxComplexity`. -/
theorem infoBaxComplexity_def (P M N L : ℕ) :
    infoBaxComplexity P M N L = (P + M ^ 3 + N * M ^ 2) * L := by
  rfl

/-- PS-BAX per-iteration operation count is bounded by INFO-BAX whenever `1 ≤ L`. -/
theorem psBaxComplexity_le_infoBaxComplexity {P M N L : ℕ} (hL : 1 ≤ L) :
    psBaxComplexity P M ≤ infoBaxComplexity P M N L := by
  have hM : M ≤ M ^ 3 := by
    rcases Nat.eq_zero_or_pos M with rfl | hMpos
    · norm_num
    · have hM2 : 1 ≤ M * M := Nat.mul_pos hMpos hMpos
      calc M = M * 1 := (Nat.mul_one M).symm
        _ ≤ M * (M * M) := Nat.mul_le_mul_left M hM2
        _ = M ^ 3 := by ring
  calc psBaxComplexity P M = P + M := rfl
    _ ≤ P + M ^ 3 := Nat.add_le_add_left hM P
    _ ≤ P + M ^ 3 + N * M ^ 2 := Nat.le_add_right _ _
    _ = (P + M ^ 3 + N * M ^ 2) * 1 := (Nat.mul_one _).symm
    _ ≤ (P + M ^ 3 + N * M ^ 2) * L := Nat.mul_le_mul_left _ hL

end PSBAXModel

end Papers.arxiv_2410_20596
