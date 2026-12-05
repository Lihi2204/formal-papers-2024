module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Kumar Karn and Arindam Mandal,
   "A generalization of Lipschitz mappings", arXiv:2410.10677 (v1),
   https://arxiv.org/abs/2410.10677v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2410_10677.OperatorIdeals
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexamples for Statement Discrepancies (`arXiv:2410.10677v1`)

This module provides compiling Lean counterexamples on genuine normed and Banach spaces for the
two boundary hypotheses made explicit in our formalization of Anil Kumar Karn and Arindam Mandal,
*A generalization of Lipschitz mappings*, `arXiv:2410.10677v1` (`merge.tex`):

1. **Completeness in Lemma 4.6, Proposition 4.7,
   and Corollary 4.8 (`merge.tex`, lines 443–474)**: Lemma 4.6 is stated for an arbitrary normed
   linear space $X$, but extending the barycenter contraction $\beta_X^e : F_e(X) \to X$ from the
   dense span $\mathrm{span}\{\delta_x^e : x \in X\}$ to $F_e(X)$ with
   $\beta_X^e \circ \delta_X^e = \mathrm{Id}_X$ requires $X$ to be complete. On the incomplete
   normed space `FinitelySupportedL1` of finitely supported real sequences under the $\ell^1$ norm,
   no bounded linear map $\beta : F_e(X) \to X$ satisfies $\beta(\delta_x^e) = x$ for all $x \in X$
   (`not_exists_barycenter_of_incomplete`).
2. **Nontriviality in Lemma 5.6 (`\label{lem coh}`, `merge.tex`, lines 600–622)**: Lemma 5.6
   identifies the closed unit ball $B_{F_e(X)}$ with the closed absolutely convex hull of
   $\{\|x\|^{-1} \delta_x^e : x \in X \setminus \{0\}\}$ for every Banach space $X$. On the
   zero Banach space `ZeroBanachSpace`, the generator set is empty so its closed absolutely convex
   hull is empty, whereas $B_{F_e(\{0\})} = \{0\}$ (`zeroBanachSpace_counterexample_lem_coh`).

## Main declarations

* `Papers.arxiv_2410_10677.FinitelySupportedL1`: incomplete real normed space of finitely
  supported sequences inside $\ell^1(\mathbb{N})$.
* `Papers.arxiv_2410_10677.not_exists_barycenter_of_incomplete`: disproof of Lemma 4.6 without
  completeness of $X$.
* `Papers.arxiv_2410_10677.ZeroBanachSpace`: genuine zero real Banach space
  `↥(⊥ : Submodule ℝ ℝ)`.
* `Papers.arxiv_2410_10677.zeroBanachSpace_counterexample_lem_coh`: disproof of Lemma 5.6 when
  $X = \{0\}$.

## Source correspondence

* Lemma 4.6 (`\label{lem beta}`, `merge.tex`, lines 443–456) —
  `not_exists_barycenter_of_incomplete`.
* Lemma 5.6 (`\label{lem coh}`, `merge.tex`, lines 600–622) —
  `zeroBanachSpace_counterexample_lem_coh`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2410_10677

open Filter Metric Set
open scoped BigOperators NNReal Topology

section IncompleteBarycenterCounterexample

/-- The linear subspace of finitely supported real sequences inside $\ell^1(\mathbb{N})$,
forming a genuine incomplete real normed linear space. -/
noncomputable def finitelySupportedL1Submodule : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 1) :=
  Submodule.span ℝ
    (Set.range (fun k : ℕ ↦
      lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ENNReal) k (1 : ℝ)))

/-- Carrier type of finitely supported real sequences equipped with the $\ell^1(\mathbb{N})$ norm.
-/
abbrev FinitelySupportedL1 : Type := ↥finitelySupportedL1Submodule

/-- The $k$-th standard basis vector $e_k \in \mathrm{FinitelySupportedL1}$. -/
noncomputable def basisVecL1 (k : ℕ) : FinitelySupportedL1 :=
  ⟨lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ENNReal) k (1 : ℝ),
    Submodule.subset_span (Set.mem_range_self k)⟩

@[simp] private lemma basisVecL1_apply_self (k : ℕ) :
    ((basisVecL1 k).1 : ℕ → ℝ) k = 1 :=
  lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 1 k (1 : ℝ)

private lemma basisVecL1_apply_ne {j k : ℕ} (hjk : j ≠ k) :
    ((basisVecL1 k).1 : ℕ → ℝ) j = 0 :=
  lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 1 k (1 : ℝ) hjk

private lemma norm_basisVecL1 (k : ℕ) : ‖basisVecL1 k‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ENNReal) k (1 : ℝ)‖ = 1
  rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num)]
  norm_num

private lemma abs_coord_le_norm_l1 (v : FinitelySupportedL1) (k : ℕ) :
    |(v.1 : ℕ → ℝ) k| ≤ ‖v‖ := by
  change |(v.1 : ℕ → ℝ) k| ≤ ‖(v.1 : lp (fun _ : ℕ ↦ ℝ) 1)‖
  simpa only [Real.norm_eq_abs] using
    lp.norm_apply_le_norm (E := fun _ : ℕ ↦ ℝ) (p := (1 : ENNReal)) (by norm_num) v.1 k

private noncomputable def coordEvalL1 (k : ℕ) : FinitelySupportedL1 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (v.1 : ℕ → ℝ) k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun v ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact abs_coord_le_norm_l1 v k)

@[simp] private lemma coordEvalL1_apply (k : ℕ) (v : FinitelySupportedL1) :
    coordEvalL1 k v = (v.1 : ℕ → ℝ) k := rfl

private lemma partialSum_coordEvalL1 {k n : ℕ} (hkn : k < n) :
    coordEvalL1 k (∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ (j + 1)) • basisVecL1 j) =
      (1 / 2 : ℝ) ^ (k + 1) := by
  rw [map_sum, Finset.sum_eq_single k]
  · simp [smul_eq_mul]
  · intro j _ hjk
    simp [basisVecL1_apply_ne hjk.symm]
  · intro hk
    exact absurd (Finset.mem_range.mpr hkn) hk

private lemma exists_zero_coord_of_mem_finitelySupportedL1 (v : FinitelySupportedL1) :
    ∃ k : ℕ, (v.1 : ℕ → ℝ) k = 0 := by
  rcases Finsupp.mem_span_range_iff_exists_finsupp.mp v.2 with ⟨c, hc⟩
  let N : ℕ := c.support.sup id + 1
  refine ⟨N, ?_⟩
  let s : lp (fun _ : ℕ ↦ ℝ) 1 :=
    c.sum fun k a ↦ a • lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ENNReal) k (1 : ℝ)
  have hval : ((v.1 : lp (fun _ : ℕ ↦ ℝ) 1) : ℕ → ℝ) N = (s : ℕ → ℝ) N :=
    congrArg (fun u : lp (fun _ : ℕ ↦ ℝ) 1 ↦ (u : ℕ → ℝ) N) hc.symm
  rw [hval]
  have hcoe : (s : ℕ → ℝ) =
      ∑ k ∈ c.support, ((c k • lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ENNReal) k (1 : ℝ) :
        lp (fun _ : ℕ ↦ ℝ) 1) : ℕ → ℝ) := by
    dsimp only [s, Finsupp.sum]
    induction c.support using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, lp.coeFn_zero]
    | insert a t ha ih => simp only [Finset.sum_insert ha, lp.coeFn_add, ih]
  rw [hcoe, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk_lt : k < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  have hk_ne : N ≠ k := Nat.ne_of_gt hk_lt
  simp [Pi.single_eq_of_ne hk_ne]

private lemma cauchySeq_partial_sum_of_norm_geometric
    {E : Type*} [SeminormedAddCommGroup E] (f : ℕ → E)
    (hf : ∀ k : ℕ, ‖f k‖ ≤ (1 / 2 : ℝ) ^ (k + 1)) :
    CauchySeq (fun n : ℕ ↦ ∑ k ∈ Finset.range n, f k) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hbound : ∀ m n : ℕ, N ≤ m → m ≤ n →
      dist (∑ k ∈ Finset.range m, f k) (∑ k ∈ Finset.range n, f k) < ε := by
    intro m n hm hmn
    rw [dist_eq_norm, ← neg_sub, norm_neg, ← Finset.sum_Ico_eq_sub _ hmn]
    have hsum_le : ‖∑ k ∈ Finset.Ico m n, f k‖ ≤
        ∑ k ∈ Finset.Ico m n, ((1 / 2 : ℝ) ^ (k + 1)) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hf k)
    have hgeom : ∑ k ∈ Finset.Ico m n, ((1 / 2 : ℝ) ^ (k + 1)) ≤ (1 / 2 : ℝ) ^ m := by
      have hid : ∀ a b : ℕ, a ≤ b →
          ∑ k ∈ Finset.Ico a b, ((1 / 2 : ℝ) ^ (k + 1)) =
            (1 / 2 : ℝ) ^ a - (1 / 2 : ℝ) ^ b := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ b hab ih =>
          rw [Finset.sum_Ico_succ_top hab, ih]
          ring
      rw [hid m n hmn]
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    have hpow_le : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    linarith
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total m n with hmn | hnm
  · exact hbound m n hm hmn
  · rw [dist_comm]
    exact hbound n m hn hnm

/-- Counterexample to Lemma 4.6 (`\label{lem beta}`, `merge.tex`, lines 443–456) on incomplete
normed spaces: on `FinitelySupportedL1`, there is no bounded linear map
$\beta : F_e(X) \to X$ satisfying $\beta(\delta_x^e) = x$ for all $x \in X$. -/
theorem not_exists_barycenter_of_incomplete :
    ¬ ∃ β : FreeExtSpace FinitelySupportedL1 (0 : FinitelySupportedL1) →L[ℝ] FinitelySupportedL1,
      ∀ x : FinitelySupportedL1,
        β (diracFreeMap FinitelySupportedL1 (0 : FinitelySupportedL1) x) = x := by
  rintro ⟨β, hβ⟩
  let term : ℕ → FreeExtSpace FinitelySupportedL1 (0 : FinitelySupportedL1) :=
    fun k ↦ ((1 / 2 : ℝ) ^ (k + 1)) • diracFreeMap FinitelySupportedL1 (0 : FinitelySupportedL1)
      (basisVecL1 k)
  have hnorm_term : ∀ k : ℕ, ‖term k‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
    simp only [term, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg,
      norm_diracFreeMap_apply, dist_zero_right, norm_basisVecL1, mul_one, le_rfl]
  have hcauchy : CauchySeq (fun n : ℕ ↦ ∑ k ∈ Finset.range n, term k) :=
    cauchySeq_partial_sum_of_norm_geometric term hnorm_term
  obtain ⟨μ, hμ⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hβ_tendsto :
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ (k + 1)) • basisVecL1 k)
        atTop (𝓝 (β μ)) := by
    have h1 := (β.continuous.tendsto μ).comp hμ
    refine h1.congr fun n ↦ ?_
    simp [term, map_sum, map_smul, hβ]
  obtain ⟨k, hk_zero⟩ := exists_zero_coord_of_mem_finitelySupportedL1 (β μ)
  have hcoord_tendsto :
      Tendsto (fun n : ℕ ↦
          coordEvalL1 k (∑ j ∈ Finset.range n, ((1 / 2 : ℝ) ^ (j + 1)) • basisVecL1 j))
        atTop (𝓝 (coordEvalL1 k (β μ))) :=
    ((coordEvalL1 k).continuous.tendsto (β μ)).comp hβ_tendsto
  have hconst_tendsto :
      Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 (coordEvalL1 k (β μ))) :=
    hcoord_tendsto.congr' (eventually_atTop.mpr ⟨k + 1, fun n hn ↦ partialSum_coordEvalL1 hn⟩)
  have heq : (1 / 2 : ℝ) ^ (k + 1) = (0 : ℝ) := by
    have huniq := tendsto_nhds_unique tendsto_const_nhds hconst_tendsto
    simpa only [coordEvalL1_apply, hk_zero] using huniq
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  linarith

end IncompleteBarycenterCounterexample

section TrivialBanachCounterexample

/-- Genuine zero real Banach space `↥(⊥ : Submodule ℝ ℝ)`. -/
abbrev ZeroBanachSpace : Type := ↥(⊥ : Submodule ℝ ℝ)

/-- Counterexample to Lemma 5.6 (`\label{lem coh}`, `merge.tex`, lines 600–622) when $X = \{0\}$:
for `X = ZeroBanachSpace`, `Metric.closedBall (0 : FreeExtSpace X 0) 1` contains `0`, whereas
`closure (convexHull ℝ (balancedHull ℝ (diracUnitRaySet X)))` is empty. -/
theorem zeroBanachSpace_counterexample_lem_coh :
    Metric.closedBall (0 : FreeExtSpace ZeroBanachSpace (0 : ZeroBanachSpace)) 1 ≠
      closure (convexHull ℝ (balancedHull ℝ (diracUnitRaySet ZeroBanachSpace))) := by
  intro heq
  have h0_mem : (0 : FreeExtSpace ZeroBanachSpace (0 : ZeroBanachSpace)) ∈
      Metric.closedBall (0 : FreeExtSpace ZeroBanachSpace (0 : ZeroBanachSpace)) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hempty : diracUnitRaySet ZeroBanachSpace = ∅ := by
    ext γ
    simp only [mem_diracUnitRaySet_iff, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x hx
    exact absurd (Subsingleton.elim x 0) hx
  rw [heq, hempty] at h0_mem
  have hbal :
      balancedHull ℝ (∅ : Set (FreeExtSpace ZeroBanachSpace (0 : ZeroBanachSpace))) = ∅ := by
    ext z
    simp [mem_balancedHull_iff]
  rw [hbal, convexHull_empty, closure_empty] at h0_mem
  exact h0_mem

end TrivialBanachCounterexample

end Papers.arxiv_2410_10677
