module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, "Bounding the Optimal Number
   of Policies for Robust K-Adaptability", arXiv:2409.12630, https://arxiv.org/abs/2409.12630v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12630.Defs

import PaperLib.Optimization.Convex.HoffmanConstant
import PaperLib.Optimization.GameTheory.ZeroSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.Compact

/-!
# Objective Uncertainty for Robust $K$-Adaptability

Formalization of Section 3 (`\label{sec:objective_uncertainty}`, `main.tex:165-303`) of
Jannis Kurtz, "Bounding the Optimal Number of Policies for Robust $K$-Adaptability",
`arXiv:2409.12630v2`.

## Main declarations

- **Helper bounds**: `twoStageInnerVal_le_kAdaptInnerVal`, `kAdaptInnerVal_antitone`,
  `twoStageOptVal_le_kAdaptOptVal`, `kAdaptOptVal_antitone`, `isBounded_intToEuclid_binary`.
- **Exact $n_\xi + 1$ policy bound**:
  `twoStageInnerVal_eq_kAdaptInnerVal_of_ge_succ_of_finite`,
  `twoStageInnerVal_eq_kAdaptInnerVal_of_ge_succ`, `twoStageOptVal_eq_kAdaptOptVal_of_ge_succ`,
  `isTwoStageOptimal_iff_isKAdaptOptimal_of_ge_succ`.
- **Linear-transform remark**: `isCompact_preimage_of_injective_linearMap`,
  `isTwoStageOptimal_iff_isKAdaptOptimal_of_linear_transform_preimage`,
  `isTwoStageOptimal_iff_isKAdaptOptimal_of_linear_transform`,
  `isTwoStageOptimal_iff_isKAdaptOptimal_of_matrix_rank`.
- **Tightness example**: `unboundedHyperplaneU`,
  `stdSimplexU`, `unitBasisInt`, `unitBasisInt_eq_binary_sum_one`,
  `ex_tight_unbounded_counterexample`, `ex_tight_simplex_opt_eq`,
  `ex_tight_simplex_opt_sub_one_eq`, `ex_tight_simplex_strict_gap`.
- **DDID & CB examples**: `ddid_uncertaintySet_convex`, `ddid_revealedSet_nonempty_compact`,
  `ddid_obj_concaveOn`, `ddid_obj_lipschitzOn`, `ddid_obj_continuousOn`,
  `ddid_isTwoStageOptimal_iff_isKAdaptOptimal`, `cbBoxUncertainty`,
  `cb_objective_continuousOn_neg`, `cb_objective_concaveOn_neg`, `cb_objective_kAdapt_exact`,
  `cb_general_kAdapt_exact`.
- **Approximation bound & Corollary**:
  `minimax_simplex_swap`, `kAdaptInnerVal_sub_le_log`, `kAdaptOptVal_sub_le_log`,
  `kAdaptOptVal_le_twoStageOptVal_add_of_ge`.

## Formalization Notes

- **`\label{ex:bound_k_tight_objective}` (`main.tex:197`, Case 1)**: the literal set
  $\mathcal{U} = \{\xi \in \mathbb{R}^{n_\xi} : \sum_i \xi_i = 1\}$ omits $\xi \ge 0$, making
  the inner worst-case value unbounded above for $1 \le k \le n_\xi - 1$
  (`ex_tight_unbounded_counterexample`); adding $\xi \ge 0$ (`stdSimplexU`) yields the repaired
  tightness result (`ex_tight_simplex_opt_eq`, `ex_tight_simplex_opt_sub_one_eq`).
-/

public section

namespace Papers.arxiv_2409_12630

open scoped BigOperators Finset Matrix RealInnerProductSpace

/-! ### 1. Helper API for `(2RO)` and `(k-ARO)` -/

section Helpers

private lemma continuousOn_finset_sum' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} {A : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_inf' {n_ξ : ℕ} {α : Type*}
    {U : Set (EuclidVec n_ξ)} (W : Finset α) (hW : W.Nonempty)
    {φ : α → EuclidVec n_ξ → ℝ} (hφ : ∀ y ∈ W, ContinuousOn (φ y) U) :
    ContinuousOn (fun ξ ↦ W.inf' hW (fun y ↦ φ y ξ)) U := by
  classical
  induction hW using Finset.Nonempty.cons_induction with
  | singleton y => simpa using hφ y (Finset.mem_singleton_self y)
  | cons y W' hy hW' ih =>
    simp_rw [Finset.inf'_cons hW']
    exact (hφ y (Finset.mem_cons_self y W')).inf
      (ih fun z hz ↦ hφ z (Finset.mem_cons_of_mem hz))

private lemma sInf_image_eq_finset_inf' {Y : Type*} {Yx : Set Y}
    (hYx_ne : Yx.Nonempty) (hYx_fin : Yx.Finite) (g : Y → ℝ) :
    sInf (g '' Yx) = hYx_fin.toFinset.inf' (hYx_fin.toFinset_nonempty.mpr hYx_ne) g := by
  refine le_antisymm ?_ (le_csInf (hYx_ne.image g)
    (by rintro _ ⟨y, hy, rfl⟩; exact Finset.inf'_le g (hYx_fin.mem_toFinset.mpr hy)))
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := Finset.exists_mem_eq_inf' (hYx_fin.toFinset_nonempty.mpr hYx_ne) g
  rw [hy₀_eq]
  exact csInf_le (hYx_fin.image g).bddBelow ⟨y₀, hYx_fin.mem_toFinset.mp hy₀, rfl⟩

private lemma sInf_range_fin_eq_inf' {k : ℕ} (hk : 1 ≤ k) (g : Fin k → ℝ) :
    sInf (Set.range g) = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) g := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty g)
    (by rintro _ ⟨i, rfl⟩; exact Finset.inf'_le g (Finset.mem_univ i)))
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) g
  rw [hi₀]; exact csInf_le (Set.finite_range g).bddBelow ⟨i₀, rfl⟩

private lemma bddAbove_kAdapt_slice {Y : Type*} {n_ξ : ℕ}
    {U : Set (EuclidVec n_ξ)} {Yx : Set Y} {f : Y → EuclidVec n_ξ → ℝ}
    (hbddAbove : ∀ y ∈ Yx, BddAbove ((fun ξ ↦ f y ξ) '' U))
    {k : ℕ} (hk : 1 ≤ k) {y : Fin k → Y} (hy : ∀ i, y i ∈ Yx) :
    BddAbove ((fun ξ ↦ sInf (Set.range fun i : Fin k ↦ f (y i) ξ)) '' U) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨M, hM⟩ := hbddAbove (y ⟨0, hk⟩) (hy ⟨0, hk⟩)
  exact ⟨M, by rintro _ ⟨ξ, hξ, rfl⟩; exact (csInf_le (Set.finite_range _).bddBelow
    ⟨⟨0, hk⟩, rfl⟩).trans (hM ⟨ξ, hξ, rfl⟩)⟩

private lemma bddBelow_kAdapt_outer {Y : Type*} {n_ξ : ℕ}
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    {Yx : Set Y} {f : Y → EuclidVec n_ξ → ℝ}
    (hbddBelow : ∀ ξ ∈ U, BddBelow ((fun y ↦ f y ξ) '' Yx))
    (hbddAbove : ∀ y ∈ Yx, BddAbove ((fun ξ ↦ f y ξ) '' U))
    {k : ℕ} (hk : 1 ≤ k) :
    BddBelow ((fun y : Fin k → Y ↦
      sSup ((fun ξ ↦ sInf (Set.range fun i : Fin k ↦ f (y i) ξ)) '' U)) ''
        {y : Fin k → Y | ∀ i, y i ∈ Yx}) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨ξ₀, hξ₀⟩ := hU_ne
  refine ⟨sInf ((fun y ↦ f y ξ₀) '' Yx), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (le_csInf (Set.range_nonempty _)
    (by rintro _ ⟨i, rfl⟩; exact csInf_le (hbddBelow ξ₀ hξ₀) ⟨y i, hy i, rfl⟩)).trans
    (le_csSup (bddAbove_kAdapt_slice hbddAbove hk hy) ⟨ξ₀, hξ₀, rfl⟩)

/-- For `1 ≤ k`, the two-stage robust value `(2RO)` is at most the `k`-adaptability value
`(k-ARO)` for any fixed first-stage decision. -/
theorem twoStageInnerVal_le_kAdaptInnerVal {Y : Type*} {n_ξ : ℕ}
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    {Yx : Set Y} (hYx_ne : Yx.Nonempty) {f : Y → EuclidVec n_ξ → ℝ}
    (hbddBelow : ∀ ξ ∈ U, BddBelow ((fun y ↦ f y ξ) '' Yx))
    (hbddAbove : ∀ y ∈ Yx, BddAbove ((fun ξ ↦ f y ξ) '' U))
    {k : ℕ} (hk : 1 ≤ k) :
    twoStageInnerVal U Yx f ≤ kAdaptInnerVal U Yx f k := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [twoStageInnerVal_def, kAdaptInnerVal_def]
  obtain ⟨y₀, hy₀⟩ := hYx_ne
  refine le_csInf (Set.Nonempty.image _ ⟨fun _ ↦ y₀, fun _ ↦ hy₀⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  refine csSup_le (hU_ne.image _) ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  exact (le_csInf (Set.range_nonempty _)
    (by rintro _ ⟨i, rfl⟩; exact csInf_le (hbddBelow ξ hξ) ⟨y i, hy i, rfl⟩)).trans
    (le_csSup (bddAbove_kAdapt_slice hbddAbove hk hy) ⟨ξ, hξ, rfl⟩)

/-- For `1 ≤ s ≤ k`, the `k`-adaptability inner value is antitone in `k`. -/
theorem kAdaptInnerVal_antitone {Y : Type*} {n_ξ : ℕ}
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    {Yx : Set Y} (hYx_ne : Yx.Nonempty) {f : Y → EuclidVec n_ξ → ℝ}
    (hbddBelow : ∀ ξ ∈ U, BddBelow ((fun y ↦ f y ξ) '' Yx))
    (hbddAbove : ∀ y ∈ Yx, BddAbove ((fun ξ ↦ f y ξ) '' U))
    {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    kAdaptInnerVal U Yx f k ≤ kAdaptInnerVal U Yx f s := by
  rw [kAdaptInnerVal_def, kAdaptInnerVal_def]
  obtain ⟨y₀, hy₀⟩ := hYx_ne
  refine le_csInf (Set.Nonempty.image _ ⟨fun _ ↦ y₀, fun _ ↦ hy₀⟩) ?_
  rintro _ ⟨y, hy, rfl⟩
  let y' : Fin k → Y := fun i ↦ if h : i.1 < s then y ⟨i.1, h⟩ else y ⟨0, hs⟩
  have hy' : ∀ i, y' i ∈ Yx := fun i ↦ by dsimp [y']; split_ifs <;> exact hy _
  have hrange : ∀ ξ, (Set.range fun i : Fin k ↦ f (y' i) ξ) =
      (Set.range fun i : Fin s ↦ f (y i) ξ) := fun ξ ↦ by
    ext r; constructor
    · rintro ⟨i, rfl⟩; dsimp [y']; split_ifs with hi
      exacts [⟨⟨i.1, hi⟩, rfl⟩, ⟨⟨0, hs⟩, rfl⟩]
    · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, i.2.trans_le hsk⟩, by simp [y', i.2]⟩
  have hsup_eq : sSup ((fun ξ ↦ sInf (Set.range fun i : Fin k ↦ f (y' i) ξ)) '' U) =
      sSup ((fun ξ ↦ sInf (Set.range fun i : Fin s ↦ f (y i) ξ)) '' U) := by
    congr 1; exact Set.image_congr fun ξ _ ↦ by rw [hrange ξ]
  dsimp only; rw [← hsup_eq]
  exact csInf_le (bddBelow_kAdapt_outer hU_ne hbddBelow hbddAbove (hs.trans hsk)) ⟨y', hy', rfl⟩

/-- Global `(2RO)` optimal value is at most `(k-ARO)` optimal value for `1 ≤ k`. -/
theorem twoStageOptVal_le_kAdaptOptVal {X₀ Y : Type*} {n_ξ : ℕ}
    {X : Set X₀} (hX_ne : X.Nonempty) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    {Yset : X₀ → Set Y} (hY_ne : ∀ x ∈ X, (Yset x).Nonempty)
    {f : X₀ → Y → EuclidVec n_ξ → ℝ}
    (hbddBelow : ∀ x ∈ X, ∀ ξ ∈ U, BddBelow ((fun y ↦ f x y ξ) '' Yset x))
    (hbddAbove : ∀ x ∈ X, ∀ y ∈ Yset x, BddAbove ((fun ξ ↦ f x y ξ) '' U))
    (hbddOpt : BddBelow ((fun x ↦ twoStageInnerVal U (Yset x) (f x)) '' X))
    {k : ℕ} (hk : 1 ≤ k) :
    twoStageOptVal X U Yset f ≤ kAdaptOptVal X U Yset f k := by
  rw [twoStageOptVal_def, kAdaptOptVal_def]
  refine le_csInf (hX_ne.image _) (by
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le hbddOpt ⟨x, hx, rfl⟩).trans
      (twoStageInnerVal_le_kAdaptInnerVal hU_ne (hY_ne x hx) (hbddBelow x hx)
        (hbddAbove x hx) hk))

/-- The optimal value `kAdaptOptVal X U Yset f k` is antitone in `k ≥ 1`. -/
theorem kAdaptOptVal_antitone {X₀ Y : Type*} {n_ξ : ℕ}
    {X : Set X₀} (hX_ne : X.Nonempty) {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty)
    {Yset : X₀ → Set Y} (hY_ne : ∀ x ∈ X, (Yset x).Nonempty)
    {f : X₀ → Y → EuclidVec n_ξ → ℝ}
    (hbddBelow : ∀ x ∈ X, ∀ ξ ∈ U, BddBelow ((fun y ↦ f x y ξ) '' Yset x))
    (hbddAbove : ∀ x ∈ X, ∀ y ∈ Yset x, BddAbove ((fun ξ ↦ f x y ξ) '' U))
    {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k)
    (hbddOpt : BddBelow ((fun x ↦ kAdaptInnerVal U (Yset x) (f x) k) '' X)) :
    kAdaptOptVal X U Yset f k ≤ kAdaptOptVal X U Yset f s := by
  rw [kAdaptOptVal_def, kAdaptOptVal_def]
  refine le_csInf (hX_ne.image _) (by
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le hbddOpt ⟨x, hx, rfl⟩).trans
      (kAdaptInnerVal_antitone hU_ne (hY_ne x hx) (hbddBelow x hx) (hbddAbove x hx) hs hsk))

/-- Any set of binary integer vectors `{0, 1}^n` has a bounded Euclidean image. -/
theorem isBounded_intToEuclid_binary (n : ℕ) :
    Bornology.IsBounded (intToEuclid '' {y : Fin n → ℤ | ∀ i, y i = 0 ∨ y i = 1}) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclidVec n)]
  refine ⟨Real.sqrt (n : ℝ), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, ‖intToEuclid y i‖ ^ 2
      = ∑ i : Fin n, (y i : ℝ) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
        rw [intToEuclid_apply, Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        rcases hy i with h | h <;> simp [h]
    _ = (n : ℝ) := by simp

end Helpers

/-! ### 2. Exact `n_ξ + 1` Policy Bound -/

section ExactBound

/-- Inner equivalence for any nonempty finite second-stage set `Yx`
when `n_ξ + 1 ≤ k` and `f y` is continuous and concave on a nonempty compact convex `U`. -/
theorem twoStageInnerVal_eq_kAdaptInnerVal_of_ge_succ_of_finite {Y : Type*} {n_ξ : ℕ}
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) {Yx : Set Y} (hYx_ne : Yx.Nonempty) (hYx_fin : Yx.Finite)
    {f : Y → EuclidVec n_ξ → ℝ}
    (hf_cont : ∀ y ∈ Yx, ContinuousOn (f y) U) (hf_conc : ∀ y ∈ Yx, ConcaveOn ℝ U (f y))
    {k : ℕ} (hk : n_ξ + 1 ≤ k) :
    twoStageInnerVal U Yx f = kAdaptInnerVal U Yx f k := by
  have hk1 : 1 ≤ k := Nat.le_trans (Nat.le_add_left 1 n_ξ) hk
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  let W := hYx_fin.toFinset
  have hW : W.Nonempty := hYx_fin.toFinset_nonempty.mpr hYx_ne
  let g : EuclidVec n_ξ → ℝ := fun ξ ↦ W.inf' hW fun y ↦ f y ξ
  have hg_eq : ∀ ξ, sInf ((fun y ↦ f y ξ) '' Yx) = g ξ := fun ξ ↦
    sInf_image_eq_finset_inf' hYx_ne hYx_fin (fun y ↦ f y ξ)
  obtain ⟨ξStar, hξStar_mem, hξStar_max⟩ := hU_comp.exists_isMaxOn hU_ne
    (continuousOn_finset_inf' W hW fun y hy ↦ hf_cont y (hYx_fin.mem_toFinset.mp hy))
  have htwo_eq : twoStageInnerVal U Yx f = g ξStar := by
    rw [twoStageInnerVal_def]
    refine le_antisymm (csSup_le (hU_ne.image _) ?_)
      (le_csSup ⟨g ξStar, ?_⟩ ⟨ξStar, hξStar_mem, hg_eq ξStar⟩)
    · rintro _ ⟨ξ, hξ, rfl⟩; dsimp only; rw [hg_eq ξ]; exact hξStar_max hξ
    · rintro _ ⟨ξ, hξ, rfl⟩; dsimp only; rw [hg_eq ξ]; exact hξStar_max hξ
  obtain ⟨I₀, hI₀W, hI₀_ne, hI₀_card, hI₀_max⟩ :=
    exists_subset_isMinOn_concave_epigraph hU_conv W f
      (fun y hy ↦ hf_conc y (hYx_fin.mem_toFinset.mp hy)) hξStar_mem
      (fun y hy ↦ Finset.inf'_le _ hy)
      (fun ξ hξ z hz ↦ (Finset.le_inf' hW _ hz).trans (hξStar_max hξ))
  obtain ⟨y₀, hy₀⟩ := hI₀_ne
  let e : Fin I₀.card ≃ I₀ := I₀.equivFin.symm
  let yBar : Fin k → Y := fun i ↦ if h : i.1 < I₀.card then (e ⟨i.1, h⟩).1 else y₀
  have hyBar_Yx : ∀ i, yBar i ∈ Yx := fun i ↦ hYx_fin.mem_toFinset.mp (hI₀W (by
    dsimp [yBar]; split_ifs with hi
    · exact (e ⟨i.1, hi⟩).2
    · exact hy₀))
  have hbddBelow : ∀ ξ ∈ U, BddBelow ((fun y ↦ f y ξ) '' Yx) := fun ξ _ ↦
    (hYx_fin.image fun y ↦ f y ξ).bddBelow
  have hbddAbove : ∀ y ∈ Yx, BddAbove ((fun ξ ↦ f y ξ) '' U) := fun y hy ↦
    (hU_comp.image_of_continuousOn (hf_cont y hy)).bddAbove
  have hk_le : kAdaptInnerVal U Yx f k ≤ twoStageInnerVal U Yx f := by
    rw [htwo_eq, kAdaptInnerVal_def]
    refine (csInf_le (bddBelow_kAdapt_outer hU_ne hbddBelow hbddAbove hk1)
      ⟨yBar, hyBar_Yx, rfl⟩).trans (csSup_le (hU_ne.image _) ?_)
    rintro _ ⟨ξ, hξ, rfl⟩
    refine hI₀_max ξ hξ _ fun y hy ↦ ?_
    let j : Fin I₀.card := e.symm ⟨y, hy⟩
    have hi : yBar ⟨j.1, j.2.trans_le (hI₀_card.trans hk)⟩ = y := by simp [yBar, j]
    exact hi ▸ csInf_le (Set.finite_range _).bddBelow
      ⟨⟨j.1, j.2.trans_le (hI₀_card.trans hk)⟩, rfl⟩
  exact le_antisymm
    (twoStageInnerVal_le_kAdaptInnerVal hU_ne hYx_ne hbddBelow hbddAbove hk1) hk_le

/-- Inner equivalence for integer second-stage decisions
`Yx ⊆ Y₀` with bounded Euclidean image `intToEuclid '' Y₀`. -/
theorem twoStageInnerVal_eq_kAdaptInnerVal_of_ge_succ {n_y n_ξ : ℕ}
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) {Yx Y₀ : Set (Fin n_y → ℤ)}
    (hYx_ne : Yx.Nonempty) (hYx_sub : Yx ⊆ Y₀)
    (hY₀_bdd : Bornology.IsBounded (intToEuclid '' Y₀))
    {f : (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ}
    (hf_cont : ∀ y ∈ Yx, ContinuousOn (f y) U) (hf_conc : ∀ y ∈ Yx, ConcaveOn ℝ U (f y))
    {k : ℕ} (hk : n_ξ + 1 ≤ k) :
    twoStageInnerVal U Yx f = kAdaptInnerVal U Yx f k :=
  twoStageInnerVal_eq_kAdaptInnerVal_of_ge_succ_of_finite hU_ne hU_comp hU_conv
    hYx_ne ((finite_of_isBounded_intToEuclid hY₀_bdd).subset hYx_sub) hf_cont hf_conc hk

/-- Optimal value equality `opt(2RO) = opt(k)` for `k ≥ n_ξ + 1`. -/
theorem twoStageOptVal_eq_kAdaptOptVal_of_ge_succ {X₀ : Type*} {n_y n_ξ : ℕ}
    {X : Set X₀} {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) {Yset : X₀ → Set (Fin n_y → ℤ)} {Y₀ : Set (Fin n_y → ℤ)}
    (hY_ne : ∀ x ∈ X, (Yset x).Nonempty) (hY_sub : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hY₀_bdd : Bornology.IsBounded (intToEuclid '' Y₀))
    {f : X₀ → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ}
    (hf_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (f x y) U)
    (hf_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (f x y))
    {k : ℕ} (hk : n_ξ + 1 ≤ k) :
    twoStageOptVal X U Yset f = kAdaptOptVal X U Yset f k := by
  rw [twoStageOptVal_def, kAdaptOptVal_def]
  exact congrArg sInf (Set.image_congr fun x hx ↦
    twoStageInnerVal_eq_kAdaptInnerVal_of_ge_succ hU_ne hU_comp hU_conv
      (hY_ne x hx) (hY_sub x hx) hY₀_bdd (hf_cont x hx) (hf_conc x hx) hk)

/-- **Theorem**: when `k ≥ n_ξ + 1`, a first-stage decision `x`
is optimal for `(k-ARO)` if and only if it is optimal for `(2RO)`. -/
theorem isTwoStageOptimal_iff_isKAdaptOptimal_of_ge_succ {X₀ : Type*} {n_y n_ξ : ℕ}
    {X : Set X₀} {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) {Yset : X₀ → Set (Fin n_y → ℤ)} {Y₀ : Set (Fin n_y → ℤ)}
    (hY_ne : ∀ x ∈ X, (Yset x).Nonempty) (hY_sub : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hY₀_bdd : Bornology.IsBounded (intToEuclid '' Y₀))
    {f : X₀ → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ}
    (hf_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (f x y) U)
    (hf_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (f x y))
    {k : ℕ} (hk : n_ξ + 1 ≤ k) (x : X₀) :
    IsTwoStageOptimal X U Yset f x ↔ IsKAdaptOptimal X U Yset f k x := by
  have hopt := twoStageOptVal_eq_kAdaptOptVal_of_ge_succ hU_ne hU_comp hU_conv
    hY_ne hY_sub hY₀_bdd hf_cont hf_conc hk
  simp only [isTwoStageOptimal_iff, isKAdaptOptimal_iff]
  exact and_congr_right fun hx ↦ by
    rw [twoStageInnerVal_eq_kAdaptInnerVal_of_ge_succ hU_ne hU_comp hU_conv
      (hY_ne x hx) (hY_sub x hx) hY₀_bdd (hf_cont x hx) (hf_conc x hx) hk, hopt]

end ExactBound

/-! ### 3. Linear-Transform Dimension Reduction Remark (`main.tex:186-188`) -/

section LinearTransform

private lemma concaveOn_comp_linearMap {r d : ℕ} {U : Set (EuclidVec d)}
    {g : EuclidVec d → ℝ} (hg : ConcaveOn ℝ U g) (L : EuclidVec r →ₗ[ℝ] EuclidVec d) :
    ConcaveOn ℝ (L ⁻¹' U) (fun η ↦ g (L η)) :=
  ⟨hg.1.linear_preimage L, fun _ h₁ _ h₂ _ _ ha hb hab ↦ by
    simpa only [map_add, map_smul, smul_eq_mul] using hg.2 h₁ h₂ ha hb hab⟩

/-- The preimage of a compact set under an injective linear map `EuclidVec r →ₗ[ℝ] EuclidVec d`
is compact. -/
theorem isCompact_preimage_of_injective_linearMap {r d : ℕ}
    {L : EuclidVec r →ₗ[ℝ] EuclidVec d} (hL : Function.Injective L)
    {U : Set (EuclidVec d)} (hU : IsCompact U) :
    IsCompact (L ⁻¹' U) := by
  obtain ⟨M, hML⟩ := LinearMap.exists_leftInverse_of_injective L (LinearMap.ker_eq_bot.mpr hL)
  exact Metric.isCompact_of_isClosed_isBounded
    (hU.isClosed.preimage L.continuous_of_finiteDimensional)
    ((hU.image M.continuous_of_finiteDimensional).isBounded.subset
      fun η hη ↦ ⟨L η, hη, LinearMap.ext_iff.mp hML η⟩)

/-- Linear-transform dimension reduction (`main.tex:186-188`) on `L ⁻¹' U`: only `r + 1`
second-stage policies are needed for optimality. -/
theorem isTwoStageOptimal_iff_isKAdaptOptimal_of_linear_transform_preimage
    {X₀ : Type*} {n_y r d : ℕ} {X : Set X₀} {U : Set (EuclidVec d)}
    (L : EuclidVec r →ₗ[ℝ] EuclidVec d)
    (hU_tilde_ne : (L ⁻¹' U).Nonempty) (hU_tilde_comp : IsCompact (L ⁻¹' U))
    (hU_conv : Convex ℝ U) {Yset : X₀ → Set (Fin n_y → ℤ)} {Y₀ : Set (Fin n_y → ℤ)}
    (hY_ne : ∀ x ∈ X, (Yset x).Nonempty) (hY_sub : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hY₀_bdd : Bornology.IsBounded (intToEuclid '' Y₀))
    {f : X₀ → (Fin n_y → ℤ) → EuclidVec d → ℝ}
    (hf_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (f x y) U)
    (hf_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (f x y))
    {k : ℕ} (hk : r + 1 ≤ k) (x : X₀) :
    IsTwoStageOptimal X (L ⁻¹' U) Yset (fun x y η ↦ f x y (L η)) x ↔
      IsKAdaptOptimal X (L ⁻¹' U) Yset (fun x y η ↦ f x y (L η)) k x :=
  isTwoStageOptimal_iff_isKAdaptOptimal_of_ge_succ hU_tilde_ne hU_tilde_comp
    (hU_conv.linear_preimage L) hY_ne hY_sub hY₀_bdd
    (fun x hx y hy ↦ (hf_cont x hx y hy).comp L.continuous_of_finiteDimensional.continuousOn
      fun _ hη ↦ hη)
    (fun x hx y hy ↦ concaveOn_comp_linearMap (hf_conc x hx y hy) L) hk x

/-- When `L '' (L ⁻¹' U) = U`, the original problem on `U` achieves exactness at `r + 1 ≤ k`
(`main.tex:186-188`). -/
theorem isTwoStageOptimal_iff_isKAdaptOptimal_of_linear_transform
    {X₀ : Type*} {n_y r d : ℕ} {X : Set X₀} {U : Set (EuclidVec d)}
    (L : EuclidVec r →ₗ[ℝ] EuclidVec d)
    (hU_tilde_ne : (L ⁻¹' U).Nonempty) (hU_tilde_comp : IsCompact (L ⁻¹' U))
    (hU_surj : L '' (L ⁻¹' U) = U) (hU_conv : Convex ℝ U)
    {Yset : X₀ → Set (Fin n_y → ℤ)} {Y₀ : Set (Fin n_y → ℤ)}
    (hY_ne : ∀ x ∈ X, (Yset x).Nonempty) (hY_sub : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hY₀_bdd : Bornology.IsBounded (intToEuclid '' Y₀))
    {f : X₀ → (Fin n_y → ℤ) → EuclidVec d → ℝ}
    (hf_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (f x y) U)
    (hf_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (f x y))
    {k : ℕ} (hk : r + 1 ≤ k) (x : X₀) :
    IsTwoStageOptimal X U Yset f x ↔ IsKAdaptOptimal X U Yset f k x := by
  have htwo_eq : ∀ x', twoStageInnerVal U (Yset x') (f x') =
      twoStageInnerVal (L ⁻¹' U) (Yset x') (fun y η ↦ f x' y (L η)) := fun x' ↦ by
    rw [twoStageInnerVal_def, twoStageInnerVal_def]
    conv_lhs => rw [← hU_surj, Set.image_image]
  have hk_eq : ∀ x', kAdaptInnerVal U (Yset x') (f x') k =
      kAdaptInnerVal (L ⁻¹' U) (Yset x') (fun y η ↦ f x' y (L η)) k := fun x' ↦ by
    rw [kAdaptInnerVal_def, kAdaptInnerVal_def]
    congr 1; exact Set.image_congr fun y _ ↦ by conv_lhs => rw [← hU_surj, Set.image_image]
  have hred := isTwoStageOptimal_iff_isKAdaptOptimal_of_linear_transform_preimage
    L hU_tilde_ne hU_tilde_comp hU_conv hY_ne hY_sub hY₀_bdd hf_cont hf_conc hk x
  simpa only [isTwoStageOptimal_iff, isKAdaptOptimal_iff, twoStageOptVal_def,
    kAdaptOptVal_def, htwo_eq, hk_eq] using hred

/-- Matrix-rank specialization (`main.tex:187`): for `r` linearly independent columns `cols` of
`Q : Matrix (Fin d) (Fin n_ξ) ℝ`, `r + 1` policies suffice on the reduced uncertainty set. -/
theorem isTwoStageOptimal_iff_isKAdaptOptimal_of_matrix_rank
    {X₀ : Type*} {n_y r d n_ξ : ℕ} {X : Set X₀} {U : Set (EuclidVec d)}
    (Q : Matrix (Fin d) (Fin n_ξ) ℝ) (cols : Fin r → Fin n_ξ)
    (hcols : LinearIndependent ℝ (fun i : Fin r ↦ fun row : Fin d ↦ Q row (cols i)))
    (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    (hU_tilde_ne :
      ({η : EuclidVec r |
        WithLp.toLp 2 (fun row : Fin d ↦ ∑ i : Fin r, Q row (cols i) * η i) ∈ U}).Nonempty)
    {Yset : X₀ → Set (Fin n_y → ℤ)} {Y₀ : Set (Fin n_y → ℤ)}
    (hY_ne : ∀ x ∈ X, (Yset x).Nonempty) (hY_sub : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hY₀_bdd : Bornology.IsBounded (intToEuclid '' Y₀))
    {f : X₀ → (Fin n_y → ℤ) → EuclidVec d → ℝ}
    (hf_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (f x y) U)
    (hf_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (f x y))
    {k : ℕ} (hk : r + 1 ≤ k) (x : X₀) :
    let L : EuclidVec r →ₗ[ℝ] EuclidVec d :=
      { toFun := fun η ↦ WithLp.toLp 2 fun row ↦ ∑ i, Q row (cols i) * η i
        map_add' := fun η₁ η₂ ↦ by ext row; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c η ↦ by
          ext row; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring }
    IsTwoStageOptimal X (L ⁻¹' U) Yset (fun x y η ↦ f x y (L η)) x ↔
      IsKAdaptOptimal X (L ⁻¹' U) Yset (fun x y η ↦ f x y (L η)) k x := by
  intro L
  have hL_inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro η hη
    have hsum : ∑ i : Fin r, η i • (fun row : Fin d ↦ Q row (cols i)) = 0 := by
      ext row; have h0 : (L η) row = 0 := by rw [hη]; rfl
      simpa [L, mul_comm] using h0
    have hzero := (linearIndependent_iff.mp hcols) (Finsupp.onFinset Finset.univ η fun _ _ ↦
      Finset.mem_univ _) (by simpa [Finsupp.linearCombination_apply] using hsum)
    ext i; simpa using DFunLike.congr_fun hzero i
  exact isTwoStageOptimal_iff_isKAdaptOptimal_of_linear_transform_preimage L
    hU_tilde_ne (isCompact_preimage_of_injective_linearMap hL_inj hU_comp)
    hU_conv hY_ne hY_sub hY₀_bdd hf_cont hf_conc hk x

end LinearTransform

/-! ### 4. Tightness Example (`\label{ex:bound_k_tight_objective}`, Case 1 Erratum) -/

section TightnessExample

/-- The literal hyperplane uncertainty set `{ξ : EuclidVec n | ∑ i, ξ i = 1}` (`main.tex:197`). -/
def unboundedHyperplaneU (n : ℕ) : Set (EuclidVec n) :=
  {ξ : EuclidVec n | ∑ i : Fin n, ξ i = 1}

lemma unboundedHyperplaneU_def (n : ℕ) :
    unboundedHyperplaneU n = {ξ : EuclidVec n | ∑ i : Fin n, ξ i = 1} := by
  simp only [unboundedHyperplaneU]

@[simp]
lemma mem_unboundedHyperplaneU_iff {n : ℕ} {ξ : EuclidVec n} :
    ξ ∈ unboundedHyperplaneU n ↔ ∑ i : Fin n, ξ i = 1 :=
  unboundedHyperplaneU_def n ▸ Iff.rfl

/-- The standard probability simplex `{ξ : EuclidVec n | (∀ i, 0 ≤ ξ i) ∧ ∑ i, ξ i = 1}`. -/
def stdSimplexU (n : ℕ) : Set (EuclidVec n) :=
  {ξ : EuclidVec n | (∀ i : Fin n, 0 ≤ ξ i) ∧ ∑ i : Fin n, ξ i = 1}

lemma stdSimplexU_def (n : ℕ) :
    stdSimplexU n = {ξ : EuclidVec n | (∀ i : Fin n, 0 ≤ ξ i) ∧ ∑ i : Fin n, ξ i = 1} := by
  simp only [stdSimplexU]

@[simp]
lemma mem_stdSimplexU_iff {n : ℕ} {ξ : EuclidVec n} :
    ξ ∈ stdSimplexU n ↔ (∀ i : Fin n, 0 ≤ ξ i) ∧ ∑ i : Fin n, ξ i = 1 :=
  stdSimplexU_def n ▸ Iff.rfl

/-- The integer unit basis vectors `{e_1, ..., e_n}` inside `Fin n → ℤ`. -/
def unitBasisInt (n : ℕ) : Set (Fin n → ℤ) :=
  {y : Fin n → ℤ | ∃ i : Fin n, y = fun j ↦ if j = i then 1 else 0}

lemma unitBasisInt_def (n : ℕ) :
    unitBasisInt n = {y : Fin n → ℤ | ∃ i : Fin n, y = fun j ↦ if j = i then 1 else 0} := by
  simp only [unitBasisInt]

@[simp]
lemma mem_unitBasisInt_iff {n : ℕ} {y : Fin n → ℤ} :
    y ∈ unitBasisInt n ↔ ∃ i : Fin n, y = fun j ↦ if j = i then 1 else 0 :=
  unitBasisInt_def n ▸ Iff.rfl

/-- `unitBasisInt n` equals `{y ∈ {0, 1}^n | ∑ i, y i = 1}` (`main.tex:197`). -/
theorem unitBasisInt_eq_binary_sum_one (n : ℕ) :
    unitBasisInt n = {y : Fin n → ℤ | (∀ i, y i = 0 ∨ y i = 1) ∧ ∑ i : Fin n, y i = 1} := by
  ext y; constructor
  · rintro ⟨i, rfl⟩; exact ⟨fun j ↦ by dsimp only; split_ifs <;> simp, by simp⟩
  · rintro ⟨hbin, hsum⟩
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ y j := fun j _ ↦ by rcases hbin j with h | h <;> omega
    have hpos : ∃ i, y i = 1 := by
      by_contra h; push Not at h
      have h0 : ∀ i, y i = 0 := fun i ↦ (hbin i).resolve_right (h i)
      simp [h0] at hsum
    obtain ⟨i, hi⟩ := hpos
    refine ⟨i, funext fun j ↦ ?_⟩
    by_cases hij : j = i
    · simp [hij, hi]
    · simp only [hij, ↓reduceIte]
      have hle := Finset.single_le_sum (fun k hk ↦ hnonneg k (Finset.erase_subset _ _ hk))
        (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
      have heq := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)
      rcases hbin j with hj | hj <;> omega

private lemma inner_intToEuclid_unitBasis {n : ℕ} (ξ : EuclidVec n) (t : Fin n) :
    ⟪ξ, intToEuclid (fun j ↦ if j = t then 1 else 0)⟫ = ξ t := by
  rw [PiLp.inner_apply]; simp only [intToEuclid_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_eq_single t (fun j _ hj ↦ by simp [hj]) (fun ht ↦ absurd (Finset.mem_univ t) ht)]
  simp

private lemma stdSimplexU_nonempty {n : ℕ} (hn : 1 ≤ n) : (stdSimplexU n).Nonempty :=
  ⟨WithLp.toLp 2 (fun i : Fin n ↦ if i = ⟨0, hn⟩ then 1 else 0),
    fun i ↦ by dsimp; split_ifs <;> norm_num, by simp⟩

private lemma stdSimplexU_convex (n : ℕ) : Convex ℝ (stdSimplexU n) := by
  rintro ξ₁ ⟨h1_nonneg, h1_sum⟩ ξ₂ ⟨h2_nonneg, h2_sum⟩ a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (h1_nonneg i)) (mul_nonneg hb (h2_nonneg i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, h1_sum, h2_sum, mul_one, hab]

private lemma stdSimplexU_isCompact (n : ℕ) : IsCompact (stdSimplexU n) := by
  have hclosed : IsClosed (stdSimplexU n) := by
    rw [show stdSimplexU n = (⋂ i : Fin n, {ξ : EuclidVec n | 0 ≤ ξ i}) ∩
        {ξ : EuclidVec n | ∑ i : Fin n, ξ i = 1} by ext ξ; simp]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)).inter
      (isClosed_eq (continuous_finset_sum' Finset.univ fun i _ ↦
        PiLp.continuous_apply 2 (fun _ ↦ ℝ) i) continuous_const)
  have hbdd : Bornology.IsBounded (stdSimplexU n) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclidVec n)]
    refine ⟨1, fun ξ ⟨hnonneg, hsum⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_one.mpr ?_
    calc ∑ i : Fin n, ‖ξ i‖ ^ 2
        = ∑ i : Fin n, ξ i * ξ i := Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.norm_eq_abs, sq_abs, sq]
      _ ≤ ∑ i : Fin n, ξ i * 1 := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            ((Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)).trans_eq hsum)
            (hnonneg i)
      _ = 1 := by simpa using hsum
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma unitBasis_bddBelow_simplex {n_ξ : ℕ} {ξ : EuclidVec n_ξ}
    (hξ : ξ ∈ stdSimplexU n_ξ) : BddBelow ((fun y ↦ ⟪ξ, intToEuclid y⟫) '' unitBasisInt n_ξ) :=
  ⟨0, by rintro _ ⟨y, hy, rfl⟩; obtain ⟨t, rfl⟩ := mem_unitBasisInt_iff.mp hy
         dsimp only; rw [inner_intToEuclid_unitBasis]; exact hξ.1 t⟩

private lemma unitBasis_bddAbove_simplex {n_ξ : ℕ} {y : Fin n_ξ → ℤ}
    (hy : y ∈ unitBasisInt n_ξ) : BddAbove ((fun ξ ↦ ⟪ξ, intToEuclid y⟫) '' stdSimplexU n_ξ) := by
  obtain ⟨t, rfl⟩ := mem_unitBasisInt_iff.mp hy
  refine ⟨1, ?_⟩
  rintro _ ⟨ξ, ⟨hnonneg, hsum⟩, rfl⟩
  dsimp only; rw [inner_intToEuclid_unitBasis]
  exact (Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ t)).trans_eq hsum

private lemma ex_tight_simplex_bddAbove {n_ξ k : ℕ}
    (y : Fin k → (Fin n_ξ → ℤ)) (hy : ∀ i, y i ∈ unitBasisInt n_ξ) (hk : 1 ≤ k) :
    BddAbove ((fun ξ ↦ sInf (Set.range fun i : Fin k ↦ ⟪ξ, intToEuclid (y i)⟫)) ''
      stdSimplexU n_ξ) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨ξ, ⟨hnonneg, hsum⟩, rfl⟩
  have hle : sInf (Set.range fun i : Fin k ↦ ⟪ξ, intToEuclid (y i)⟫) ≤
      ⟪ξ, intToEuclid (y ⟨0, hk⟩)⟫ := csInf_le (Set.finite_range _).bddBelow ⟨⟨0, hk⟩, rfl⟩
  obtain ⟨t, ht⟩ := mem_unitBasisInt_iff.mp (hy ⟨0, hk⟩)
  rw [ht, inner_intToEuclid_unitBasis] at hle
  exact hle.trans ((Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ t)).trans_eq hsum)

private lemma exists_le_one_div_of_sum_le_one {m : ℕ} (hm : 1 ≤ m) {v : Fin m → ℝ}
    (hv : ∑ i : Fin m, v i ≤ 1) : ∃ i₀ : Fin m, v i₀ ≤ 1 / (m : ℝ) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  by_contra h; push Not at h
  have hgt : 1 < ∑ i : Fin m, v i := calc
    1 = ∑ _i : Fin m, (1 / (m : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_inv_cancel₀ hm_pos.ne']
    _ < ∑ i : Fin m, v i := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ h i
  linarith

/-- **Case 1 Erratum Disproof (`\label{ex:bound_k_tight_objective}`, `main.tex:197`)**:
for `n_ξ ≥ 2`, `1 ≤ k ≤ n_ξ - 1`, and any `y` in `unitBasisInt n_ξ`, the inner worst-case
over `unboundedHyperplaneU n_ξ` (without `ξ ≥ 0`) is unbounded above. -/
theorem ex_tight_unbounded_counterexample {n_ξ k : ℕ} (hn : 2 ≤ n_ξ)
    (hk1 : 1 ≤ k) (hkn : k ≤ n_ξ - 1)
    (y : Fin k → (Fin n_ξ → ℤ)) (hy : ∀ i, y i ∈ unitBasisInt n_ξ) :
    ∀ B : ℝ, ∃ ξ ∈ unboundedHyperplaneU n_ξ,
      B ≤ sInf (Set.range fun i : Fin k ↦ ⟪ξ, intToEuclid (y i)⟫) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  choose idx hidx using fun i ↦ mem_unitBasisInt_iff.mp (hy i)
  have hS_card : (Finset.univ.image idx).card < (Finset.univ : Finset (Fin n_ξ)).card :=
    Finset.card_image_le.trans_lt (by rw [Finset.card_fin, Finset.card_fin]; omega)
  obtain ⟨t, ht⟩ : ∃ t : Fin n_ξ, t ∉ Finset.univ.image idx := by
    by_contra h; push Not at h
    rw [Finset.eq_univ_iff_forall.mpr h] at hS_card; exact lt_irrefl _ hS_card
  have ht_ne : ∀ i : Fin k, idx i ≠ t := fun i heq ↦
    ht (heq ▸ Finset.mem_image_of_mem idx (Finset.mem_univ i))
  intro B
  let ξ : EuclidVec n_ξ :=
    WithLp.toLp 2 fun j ↦ if j = t then 1 - ((n_ξ - 1 : ℕ) : ℝ) * B else B
  refine ⟨ξ, ?_, le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨i, rfl⟩; dsimp only; rw [hidx i, inner_intToEuclid_unitBasis]; simp [ξ, ht_ne i])⟩
  rw [mem_unboundedHyperplaneU_iff, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)]
  have hcongr : ∑ j ∈ Finset.univ.erase t, ξ j = ∑ _j ∈ Finset.univ.erase t, B :=
    Finset.sum_congr rfl fun j hj ↦ by simp [ξ, (Finset.mem_erase.mp hj).1]
  have hrest : ∑ j ∈ Finset.univ.erase t, ξ j = ((n_ξ - 1 : ℕ) : ℝ) * B := by
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ t),
      Finset.card_fin, nsmul_eq_mul]
  have hξt : ξ t = 1 - ((n_ξ - 1 : ℕ) : ℝ) * B := by simp [ξ]
  rw [hξt, hrest]; ring

/-- **Repaired Tightness Example (`\label{ex:bound_k_tight_objective}`, part 1)**:
on `stdSimplexU n_ξ` (`n_ξ ≥ 1`), `k = n_ξ` achieves `opt(n_ξ) = 1 / n_ξ`. -/
theorem ex_tight_simplex_opt_eq {n_ξ : ℕ} (hn : 1 ≤ n_ξ) :
    kAdaptInnerVal (stdSimplexU n_ξ) (unitBasisInt n_ξ)
      (fun y ξ ↦ ⟪ξ, intToEuclid y⟫) n_ξ = 1 / (n_ξ : ℝ) := by
  have : Nonempty (Fin n_ξ) := ⟨⟨0, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n_ξ : ℝ) := by positivity
  let yBar : Fin n_ξ → (Fin n_ξ → ℤ) := fun i j ↦ if j = i then 1 else 0
  have hyBar : ∀ i, yBar i ∈ unitBasisInt n_ξ := fun i ↦ ⟨i, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [kAdaptInnerVal_def]
    refine (csInf_le (bddBelow_kAdapt_outer (stdSimplexU_nonempty hn)
      (fun _ hξ ↦ unitBasis_bddBelow_simplex hξ)
      (fun _ hy ↦ unitBasis_bddAbove_simplex hy) hn) ⟨yBar, hyBar, rfl⟩).trans
      (csSup_le ((stdSimplexU_nonempty hn).image _) ?_)
    rintro _ ⟨ξ, ⟨_, hsum⟩, rfl⟩
    obtain ⟨i₀, hi₀⟩ := exists_le_one_div_of_sum_le_one hn hsum.le
    have hinf := csInf_le (Set.finite_range (fun i : Fin n_ξ ↦ ⟪ξ, intToEuclid (yBar i)⟫)).bddBelow
      ⟨i₀, rfl⟩
    dsimp only at hinf; rw [inner_intToEuclid_unitBasis] at hinf; exact hinf.trans hi₀
  · rw [kAdaptInnerVal_def]
    refine le_csInf ⟨_, ⟨yBar, hyBar, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    let ξ₀ : EuclidVec n_ξ := WithLp.toLp 2 fun _ ↦ 1 / (n_ξ : ℝ)
    have hξ₀ : ξ₀ ∈ stdSimplexU n_ξ := ⟨fun _ ↦ by positivity, by
      simp [ξ₀, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']⟩
    have hinf_eq : 1 / (n_ξ : ℝ) ≤
        sInf (Set.range fun i : Fin n_ξ ↦ ⟪ξ₀, intToEuclid (y i)⟫) :=
      le_csInf (Set.range_nonempty _) (by
        rintro _ ⟨i, rfl⟩; obtain ⟨t, ht⟩ := mem_unitBasisInt_iff.mp (hy i)
        dsimp only; rw [ht, inner_intToEuclid_unitBasis])
    exact hinf_eq.trans (le_csSup (ex_tight_simplex_bddAbove y hy hn) ⟨ξ₀, hξ₀, rfl⟩)

/-- **Repaired Tightness Example (`\label{ex:bound_k_tight_objective}`, part 2)**:
on `stdSimplexU n_ξ` (`n_ξ ≥ 2`), `k = n_ξ - 1` achieves `opt(n_ξ - 1) = 1 / (n_ξ - 1)`. -/
theorem ex_tight_simplex_opt_sub_one_eq {n_ξ : ℕ} (hn : 2 ≤ n_ξ) :
    kAdaptInnerVal (stdSimplexU n_ξ) (unitBasisInt n_ξ)
      (fun y ξ ↦ ⟪ξ, intToEuclid y⟫) (n_ξ - 1) = 1 / ((n_ξ - 1 : ℕ) : ℝ) := by
  have hk1 : 1 ≤ n_ξ - 1 := by omega
  have hk_le : n_ξ - 1 ≤ n_ξ := Nat.sub_le n_ξ 1
  have : Nonempty (Fin (n_ξ - 1)) := ⟨⟨0, hk1⟩⟩
  let yBar : Fin (n_ξ - 1) → (Fin n_ξ → ℤ) := fun i j ↦ if j = i.castLE hk_le then 1 else 0
  have hyBar : ∀ i, yBar i ∈ unitBasisInt n_ξ := fun i ↦ ⟨i.castLE hk_le, rfl⟩
  refine le_antisymm ?_ ?_
  · rw [kAdaptInnerVal_def]
    refine (csInf_le (bddBelow_kAdapt_outer (stdSimplexU_nonempty (by omega))
      (fun _ hξ ↦ unitBasis_bddBelow_simplex hξ)
      (fun _ hy ↦ unitBasis_bddAbove_simplex hy) hk1) ⟨yBar, hyBar, rfl⟩).trans
      (csSup_le ((stdSimplexU_nonempty (by omega)).image _) ?_)
    rintro _ ⟨ξ, ⟨hnonneg, hsum⟩, rfl⟩
    have hsum_sub : ∑ i : Fin (n_ξ - 1), ξ (i.castLE hk_le) ≤ 1 := calc
      ∑ i : Fin (n_ξ - 1), ξ (i.castLE hk_le)
          = ∑ j ∈ Finset.univ.image (Fin.castLE hk_le), ξ j :=
            (Finset.sum_image fun a _ b _ h ↦ Fin.castLE_injective hk_le h).symm
      _ ≤ ∑ j : Fin n_ξ, ξ j := Finset.sum_le_univ_sum_of_nonneg hnonneg
      _ = 1 := hsum
    obtain ⟨i₀, hi₀⟩ := exists_le_one_div_of_sum_le_one hk1 hsum_sub
    have hinf := csInf_le
      (Set.finite_range (fun i : Fin (n_ξ - 1) ↦ ⟪ξ, intToEuclid (yBar i)⟫)).bddBelow ⟨i₀, rfl⟩
    dsimp only at hinf; rw [inner_intToEuclid_unitBasis] at hinf; exact hinf.trans hi₀
  · rw [kAdaptInnerVal_def]
    refine le_csInf ⟨_, ⟨yBar, hyBar, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    choose idx hidx using fun i ↦ mem_unitBasisInt_iff.mp (hy i)
    let S : Finset (Fin n_ξ) := Finset.univ.image idx
    have hS_ne : S.Nonempty := ⟨idx ⟨0, hk1⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_ne.card_pos
    have hS_le : (S.card : ℝ) ≤ ((n_ξ - 1 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_image_le.trans (by simp))
    let ξy : EuclidVec n_ξ := WithLp.toLp 2 fun j ↦ if j ∈ S then 1 / (S.card : ℝ) else 0
    have hξy : ξy ∈ stdSimplexU n_ξ := by
      refine ⟨fun j ↦ by dsimp [ξy]; split_ifs <;> positivity, ?_⟩
      change (∑ j : Fin n_ξ, if j ∈ S then 1 / (S.card : ℝ) else 0) = 1
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ hS_pos.ne']
    have hinf_ge : 1 / ((n_ξ - 1 : ℕ) : ℝ) ≤
        sInf (Set.range fun i : Fin (n_ξ - 1) ↦ ⟪ξy, intToEuclid (y i)⟫) := by
      refine le_csInf (Set.range_nonempty _) (by
        rintro _ ⟨i, rfl⟩; dsimp only; rw [hidx i, inner_intToEuclid_unitBasis]
        have hiS : idx i ∈ S := Finset.mem_image_of_mem idx (Finset.mem_univ i)
        simp only [ξy, hiS, ↓reduceIte]; exact one_div_le_one_div_of_le hS_pos hS_le)
    exact hinf_ge.trans (le_csSup (ex_tight_simplex_bddAbove y hy hk1) ⟨ξy, hξy, rfl⟩)

/-- Strict optimality gap `opt(n_ξ) < opt(n_ξ - 1)` on the repaired simplex (`n_ξ ≥ 2`). -/
theorem ex_tight_simplex_strict_gap {n_ξ : ℕ} (hn : 2 ≤ n_ξ) :
    kAdaptInnerVal (stdSimplexU n_ξ) (unitBasisInt n_ξ)
      (fun y ξ ↦ ⟪ξ, intToEuclid y⟫) n_ξ <
      kAdaptInnerVal (stdSimplexU n_ξ) (unitBasisInt n_ξ)
        (fun y ξ ↦ ⟪ξ, intToEuclid y⟫) (n_ξ - 1) := by
  rw [ex_tight_simplex_opt_eq (by omega), ex_tight_simplex_opt_sub_one_eq hn]
  exact one_div_lt_one_div_of_lt (by exact_mod_cast (by omega : 0 < n_ξ - 1))
    (by exact_mod_cast (by omega : n_ξ - 1 < n_ξ))

end TightnessExample

/-! ### 5. DDID Example (`main.tex:211-223`) -/

section DDIDExample

private noncomputable def ddidLinearVec {n_ξ n_y m_U : ℕ}
    (inst : DDIDInstance n_ξ n_y m_U) (w : Fin n_ξ → ℤ) (y : Fin n_y → ℤ) :
    EuclidVec n_ξ :=
  WithLp.toLp 2 ((inst.C *ᵥ fun i ↦ (w i : ℝ)) + (inst.P *ᵥ fun j ↦ (y j : ℝ)))

private lemma ddid_inner_eq {n_ξ n_y m_U : ℕ} (inst : DDIDInstance n_ξ n_y m_U)
    (w : Fin n_ξ → ℤ) (y : Fin n_y → ℤ) (ξ : EuclidVec n_ξ) :
    ξ.ofLp ⬝ᵥ (inst.C *ᵥ fun i ↦ (w i : ℝ)) +
      ξ.ofLp ⬝ᵥ (inst.P *ᵥ fun j ↦ (y j : ℝ)) = ⟪ddidLinearVec inst w y, ξ⟫ := by
  rw [PiLp.inner_apply, ddidLinearVec]
  simp only [dotProduct, Pi.add_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private noncomputable def ddidAugMat {n_ξ n_y m_U : ℕ}
    (inst : DDIDInstance n_ξ n_y m_U) (w : Fin n_ξ → ℤ) :
    Matrix (Fin m_U ⊕ (Fin n_ξ ⊕ Fin n_ξ)) (Fin n_ξ) ℝ :=
  Matrix.of fun r j ↦ match r with
    | Sum.inl l => inst.polyMat l j
    | Sum.inr (Sum.inl i) => if j = i then (w i : ℝ) else 0
    | Sum.inr (Sum.inr i) => if j = i then -(w i : ℝ) else 0

private noncomputable def ddidAugRhs {n_ξ n_y m_U : ℕ}
    (inst : DDIDInstance n_ξ n_y m_U) (w : Fin n_ξ → ℤ) (ξBar : EuclidVec n_ξ) :
    (Fin m_U ⊕ (Fin n_ξ ⊕ Fin n_ξ)) → ℝ
  | Sum.inl l => inst.polyRhs l
  | Sum.inr (Sum.inl i) => (w i : ℝ) * ξBar i
  | Sum.inr (Sum.inr i) => -((w i : ℝ) * ξBar i)

private lemma mem_halfspacePolyhedron_ddidAug_iff {n_ξ n_y m_U : ℕ}
    (inst : DDIDInstance n_ξ n_y m_U) (w : Fin n_ξ → ℤ) (ξBar ξ : EuclidVec n_ξ) :
    ξ.ofLp ∈ (ddidAugMat inst w).halfspacePolyhedron (ddidAugRhs inst w ξBar) ↔
      ξ ∈ inst.revealedSet w ξBar := by
  rw [Matrix.mem_halfspacePolyhedron_iff, DDIDInstance.mem_revealedSet_iff, Pi.le_def]
  have h1 : ∀ i, (ddidAugMat inst w *ᵥ ξ.ofLp) (Sum.inr (Sum.inl i)) = (w i : ℝ) * ξ i :=
    fun i ↦ by simp [ddidAugMat, Matrix.mulVec, dotProduct]
  have h2 : ∀ i, (ddidAugMat inst w *ᵥ ξ.ofLp) (Sum.inr (Sum.inr i)) = -((w i : ℝ) * ξ i) :=
    fun i ↦ by simp [ddidAugMat, Matrix.mulVec, dotProduct]
  constructor
  · intro h; refine ⟨fun l ↦ h (Sum.inl l), fun i ↦ ?_⟩
    have ha := h (Sum.inr (Sum.inl i)); have hb := h (Sum.inr (Sum.inr i))
    rw [h1 i] at ha; rw [h2 i] at hb; dsimp [ddidAugRhs] at ha hb; linarith
  · rintro ⟨hpoly, heq⟩ (l | (i | i))
    · exact hpoly l
    · rw [h1 i]; dsimp [ddidAugRhs]; exact le_of_eq (heq i)
    · rw [h2 i]; dsimp [ddidAugRhs]; exact le_of_eq (congrArg Neg.neg (heq i))

/-- Polyhedral DDID uncertainty set `{ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs}` is convex. -/
theorem ddid_uncertaintySet_convex {n_ξ n_y m_U : ℕ} (inst : DDIDInstance n_ξ n_y m_U) :
    Convex ℝ {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs} := by
  intro ξ₁ h₁ ξ₂ h₂ a b ha hb hab l
  have hmul : (inst.polyMat *ᵥ (a • ξ₁ + b • ξ₂).ofLp) l =
      a * (inst.polyMat *ᵥ ξ₁.ofLp) l + b * (inst.polyMat *ᵥ ξ₂.ofLp) l := by
    simp only [Matrix.mulVec, dotProduct, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib]
    congr 1 <;> (rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [hmul]
  have hle := add_le_add (mul_le_mul_of_nonneg_left (h₁ l) ha)
    (mul_le_mul_of_nonneg_left (h₂ l) hb)
  linarith [show a * inst.polyRhs l + b * inst.polyRhs l = inst.polyRhs l by
    linear_combination inst.polyRhs l * hab]

/-- For `ξBar ∈ U` with compact polyhedral `U`, `inst.revealedSet w ξBar` is nonempty,
compact, and convex. -/
theorem ddid_revealedSet_nonempty_compact {n_ξ n_y m_U : ℕ}
    (inst : DDIDInstance n_ξ n_y m_U)
    (hU_comp : IsCompact {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs})
    (w : Fin n_ξ → ℤ) {ξBar : EuclidVec n_ξ}
    (hξBar : inst.polyMat *ᵥ ξBar.ofLp ≤ inst.polyRhs) :
    ξBar ∈ inst.revealedSet w ξBar ∧ (inst.revealedSet w ξBar).Nonempty ∧
      IsCompact (inst.revealedSet w ξBar) ∧ Convex ℝ (inst.revealedSet w ξBar) := by
  have hmem : ξBar ∈ inst.revealedSet w ξBar :=
    DDIDInstance.mem_revealedSet_iff.mpr ⟨hξBar, fun _ ↦ rfl⟩
  have hclosed_eq : IsClosed {ξ : EuclidVec n_ξ |
      ∀ i : Fin n_ξ, (w i : ℝ) * ξ i = (w i : ℝ) * ξBar i} := by
    rw [show {ξ : EuclidVec n_ξ | ∀ i, (w i : ℝ) * ξ i = (w i : ℝ) * ξBar i} =
      ⋂ i : Fin n_ξ, {ξ : EuclidVec n_ξ | (w i : ℝ) * ξ i = (w i : ℝ) * ξBar i} by ext ξ; simp]
    exact isClosed_iInter fun i ↦ isClosed_eq
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)) continuous_const
  have hset_eq : inst.revealedSet w ξBar =
      {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs} ∩
        {ξ : EuclidVec n_ξ | ∀ i : Fin n_ξ, (w i : ℝ) * ξ i = (w i : ℝ) * ξBar i} := by
    ext ξ; simp
  have hcomp : IsCompact (inst.revealedSet w ξBar) := hU_comp.of_isClosed_subset
    (by rw [hset_eq]; exact hU_comp.isClosed.inter hclosed_eq)
    (fun _ h ↦ (DDIDInstance.mem_revealedSet_iff.mp h).1)
  have hconv : Convex ℝ (inst.revealedSet w ξBar) := by
    intro ξ₁ h₁ ξ₂ h₂ a b ha hb hab
    rw [DDIDInstance.mem_revealedSet_iff] at h₁ h₂ ⊢
    refine ⟨ddid_uncertaintySet_convex inst h₁.1 h₂.1 ha hb hab, fun i ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination a * h₁.2 i + b * h₂.2 i + ((w i : ℝ) * ξBar i) * hab
  exact ⟨hmem, ⟨ξBar, hmem⟩, hcomp, hconv⟩

private lemma ddid_obj_attained {n_ξ n_y m_U : ℕ} (inst : DDIDInstance n_ξ n_y m_U)
    (hU_comp : IsCompact {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs})
    (w : Fin n_ξ → ℤ) (y : Fin n_y → ℤ) {ξBar : EuclidVec n_ξ}
    (hξBar : inst.polyMat *ᵥ ξBar.ofLp ≤ inst.polyRhs) :
    ∃ ξ ∈ inst.revealedSet w ξBar, inst.obj w y ξBar = ⟪ddidLinearVec inst w y, ξ⟫ := by
  obtain ⟨_, hne, hcomp, _⟩ := ddid_revealedSet_nonempty_compact inst hU_comp w hξBar
  have hcont : Continuous (fun ξ : EuclidVec n_ξ ↦ ⟪ddidLinearVec inst w y, ξ⟫) :=
    continuous_const.inner continuous_id
  obtain ⟨ξ, hξ_mem, hξ_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨ξ, hξ_mem, ?_⟩
  rw [DDIDInstance.obj_def]; simp_rw [ddid_inner_eq inst w y]
  exact le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨ξ', hξ', rfl⟩; exact hξ_max hξ'))
    (le_csSup (hcomp.image hcont).bddAbove ⟨ξ, hξ_mem, rfl⟩)

/-- Concavity of `inst.obj w y` on `U` via convex combinations on `revealedSet`. -/
theorem ddid_obj_concaveOn {n_ξ n_y m_U : ℕ} (inst : DDIDInstance n_ξ n_y m_U)
    (hU_comp : IsCompact {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs})
    (w : Fin n_ξ → ℤ) (y : Fin n_y → ℤ) :
    ConcaveOn ℝ {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs} (inst.obj w y) := by
  refine ⟨ddid_uncertaintySet_convex inst, fun ξBar₁ h₁ ξBar₂ h₂ a b ha hb hab ↦ ?_⟩
  obtain ⟨ξ₁, hξ₁_mem, hval₁⟩ := ddid_obj_attained inst hU_comp w y h₁
  obtain ⟨ξ₂, hξ₂_mem, hval₂⟩ := ddid_obj_attained inst hU_comp w y h₂
  rw [DDIDInstance.mem_revealedSet_iff] at hξ₁_mem hξ₂_mem
  let ξ : EuclidVec n_ξ := a • ξ₁ + b • ξ₂
  have hξ_mem : ξ ∈ inst.revealedSet w (a • ξBar₁ + b • ξBar₂) := by
    rw [DDIDInstance.mem_revealedSet_iff]
    refine ⟨ddid_uncertaintySet_convex inst hξ₁_mem.1 hξ₂_mem.1 ha hb hab, fun i ↦ ?_⟩
    simp only [ξ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination a * hξ₁_mem.2 i + b * hξ₂_mem.2 i
  obtain ⟨_, _, hcomp_comb, _⟩ := ddid_revealedSet_nonempty_compact inst hU_comp w
    (ddid_uncertaintySet_convex inst h₁ h₂ ha hb hab)
  have hobj_ge : ⟪ddidLinearVec inst w y, ξ⟫ ≤ inst.obj w y (a • ξBar₁ + b • ξBar₂) := by
    rw [DDIDInstance.obj_def]; simp_rw [ddid_inner_eq inst w y]
    exact le_csSup (hcomp_comb.image (continuous_const.inner continuous_id)).bddAbove
      ⟨ξ, hξ_mem, rfl⟩
  have hlin : a * ⟪ddidLinearVec inst w y, ξ₁⟫ + b * ⟪ddidLinearVec inst w y, ξ₂⟫ =
      ⟪ddidLinearVec inst w y, ξ⟫ := by simp only [ξ, inner_add_right, inner_smul_right]
  rw [hval₁, hval₂]; simpa only [smul_eq_mul] using hlin.le.trans hobj_ge

/-- Lipschitz bound for `inst.obj w y` on `U` derived from Hoffman's perturbation bound
(`LinearProgramming.hoffman_perturbation_bound_same_matrix`). -/
theorem ddid_obj_lipschitzOn {n_ξ n_y m_U : ℕ} (inst : DDIDInstance n_ξ n_y m_U)
    (hU_comp : IsCompact {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs})
    (w : Fin n_ξ → ℤ) (y : Fin n_y → ℤ) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ ξBar₁ ∈ {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs},
      ∀ ξBar₂ ∈ {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs},
        |inst.obj w y ξBar₁ - inst.obj w y ξBar₂| ≤ L * ‖ξBar₁ - ξBar₂‖ := by
  let L : ℝ := ‖ddidLinearVec inst w y‖ *
    LinearProgramming.hoffmanConstant (ddidAugMat inst w) * ‖intToEuclid w‖
  refine ⟨L, mul_nonneg (mul_nonneg (norm_nonneg _)
    (LinearProgramming.hoffmanConstant_nonneg _)) (norm_nonneg _), ?_⟩
  have hside : ∀ ξBar₁ ∈ {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs},
      ∀ ξBar₂ ∈ {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs},
        inst.obj w y ξBar₁ - inst.obj w y ξBar₂ ≤ L * ‖ξBar₁ - ξBar₂‖ := by
    intro ξBar₁ h₁ ξBar₂ h₂
    obtain ⟨ξ₁, hξ₁_mem, hval₁⟩ := ddid_obj_attained inst hU_comp w y h₁
    have hne₂ : ((ddidAugMat inst w).halfspacePolyhedron (ddidAugRhs inst w ξBar₂)).Nonempty :=
      ⟨ξBar₂.ofLp, (mem_halfspacePolyhedron_ddidAug_iff inst w ξBar₂ ξBar₂).mpr
        (DDIDInstance.mem_revealedSet_iff.mpr ⟨h₂, fun _ ↦ rfl⟩)⟩
    have hxHat₁ : ddidAugMat inst w *ᵥ ξ₁.ofLp ≤ ddidAugRhs inst w ξBar₁ :=
      Matrix.mem_halfspacePolyhedron_iff.mp
        ((mem_halfspacePolyhedron_ddidAug_iff inst w ξBar₁ ξ₁).mpr hξ₁_mem)
    obtain ⟨ξ₂_lp, hξ₂_lp, hhoff⟩ :=
      LinearProgramming.hoffman_perturbation_bound_same_matrix
        (ddidAugMat inst w) (ddidAugRhs inst w ξBar₂) (ddidAugRhs inst w ξBar₁) hne₂ hxHat₁
    let ξ₂ : EuclidVec n_ξ := WithLp.toLp 2 ξ₂_lp
    have hnorm_dist : ‖ξ₁ - ξ₂‖ = Real.sqrt (∑ j : Fin n_ξ, (ξ₂_lp j - ξ₁.ofLp j) ^ 2) := by
      rw [norm_sub_rev ξ₁ ξ₂, EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt
        (Finset.sum_congr rfl fun j _ ↦ by simp [ξ₂, Real.norm_eq_abs, sq_abs])
    have hrhs_sum : ∑ r : Fin m_U ⊕ (Fin n_ξ ⊕ Fin n_ξ),
        (max 0 (ddidAugRhs inst w ξBar₁ r - ddidAugRhs inst w ξBar₂ r)) ^ 2 ≤
        ‖intToEuclid w‖ ^ 2 * ‖ξBar₁ - ξBar₂‖ ^ 2 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hpos_neg (u : ℝ) : (max 0 u) ^ 2 + (max 0 (-u)) ^ 2 = u ^ 2 := by
        rcases le_total u 0 with hu | hu <;> simp [hu, neg_nonneg.mpr, sq]
      have hw_norm : ‖intToEuclid w‖ ^ 2 = ∑ i : Fin n_ξ, (w i : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [intToEuclid_apply, Real.norm_eq_abs, sq_abs]
      have hξ_norm : ‖ξBar₁ - ξBar₂‖ ^ 2 = ∑ i : Fin n_ξ, (ξBar₁ i - ξBar₂ i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      simp only [ddidAugRhs, sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero, zero_add]
      rw [← Finset.sum_add_distrib, hξ_norm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hs := hpos_neg ((w i : ℝ) * (ξBar₁ i - ξBar₂ i))
      rw [show (w i : ℝ) * ξBar₁ i - (w i : ℝ) * ξBar₂ i = (w i : ℝ) * (ξBar₁ i - ξBar₂ i) by ring,
        show -((w i : ℝ) * ξBar₁ i) - -((w i : ℝ) * ξBar₂ i) =
          -((w i : ℝ) * (ξBar₁ i - ξBar₂ i)) by ring, hs, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [hw_norm]; exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j : ℝ)) (Finset.mem_univ i)
    have hsqrt_le : Real.sqrt (∑ r : Fin m_U ⊕ (Fin n_ξ ⊕ Fin n_ξ),
        (max 0 (ddidAugRhs inst w ξBar₁ r - ddidAugRhs inst w ξBar₂ r)) ^ 2) ≤
        ‖intToEuclid w‖ * ‖ξBar₁ - ξBar₂‖ :=
      (Real.sqrt_le_sqrt (hrhs_sum.trans_eq (by ring))).trans_eq
        (Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    have hξ_dist : ‖ξ₁ - ξ₂‖ ≤ LinearProgramming.hoffmanConstant (ddidAugMat inst w) *
        (‖intToEuclid w‖ * ‖ξBar₁ - ξBar₂‖) := by
      rw [hnorm_dist]; exact hhoff.trans (mul_le_mul_of_nonneg_left hsqrt_le
        (LinearProgramming.hoffmanConstant_nonneg _))
    obtain ⟨_, _, hcomp₂, _⟩ := ddid_revealedSet_nonempty_compact inst hU_comp w h₂
    have hval₂_ge : ⟪ddidLinearVec inst w y, ξ₂⟫ ≤ inst.obj w y ξBar₂ := by
      rw [DDIDInstance.obj_def]; simp_rw [ddid_inner_eq inst w y]
      exact le_csSup (hcomp₂.image (continuous_const.inner continuous_id)).bddAbove
        ⟨ξ₂, (mem_halfspacePolyhedron_ddidAug_iff inst w ξBar₂ ξ₂).mp hξ₂_lp, rfl⟩
    calc inst.obj w y ξBar₁ - inst.obj w y ξBar₂
          ≤ ⟪ddidLinearVec inst w y, ξ₁⟫ - ⟪ddidLinearVec inst w y, ξ₂⟫ := by
              linarith [hval₁, hval₂_ge]
      _ = ⟪ddidLinearVec inst w y, ξ₁ - ξ₂⟫ := (inner_sub_right _ _ _).symm
      _ ≤ ‖ddidLinearVec inst w y‖ * ‖ξ₁ - ξ₂‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ L * ‖ξBar₁ - ξBar₂‖ :=
            (mul_le_mul_of_nonneg_left hξ_dist (norm_nonneg _)).trans_eq (by ring)
  intro ξBar₁ h₁ ξBar₂ h₂
  exact abs_sub_le_iff.mpr ⟨hside ξBar₁ h₁ ξBar₂ h₂,
    by rw [norm_sub_rev]; exact hside ξBar₂ h₂ ξBar₁ h₁⟩

/-- Continuity of `inst.obj w y` on compact polyhedral `U`. -/
theorem ddid_obj_continuousOn {n_ξ n_y m_U : ℕ} (inst : DDIDInstance n_ξ n_y m_U)
    (hU_comp : IsCompact {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs})
    (w : Fin n_ξ → ℤ) (y : Fin n_y → ℤ) :
    ContinuousOn (inst.obj w y) {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs} := by
  obtain ⟨L, hL_nonneg, hLip⟩ := ddid_obj_lipschitzOn inst hU_comp w y
  rw [Metric.continuousOn_iff]
  intro ξ₀ hξ₀ ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun ξ hξ hdist ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hdist
  have h3 : L * (ε / (L + 1)) < ε := by rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]; nlinarith
  exact (hLip ξ hξ ξ₀ hξ₀).trans_lt ((mul_le_mul_of_nonneg_left hdist.le hL_nonneg).trans_lt h3)

/-- **DDID Example (`main.tex:211-223`)**: for a DDID instance with nonempty compact polyhedral
`U`, nonempty `inst.Y ⊆ {0, 1}^{n_y}`, and `k ≥ n_ξ + 1`, `k`-adaptability is exact. -/
theorem ddid_isTwoStageOptimal_iff_isKAdaptOptimal {n_ξ n_y m_U : ℕ}
    (inst : DDIDInstance n_ξ n_y m_U)
    (hU_ne : {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs}.Nonempty)
    (hU_comp : IsCompact {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs})
    (hY_ne : inst.Y.Nonempty) (hY_bin : ∀ y ∈ inst.Y, ∀ j : Fin n_y, y j = 0 ∨ y j = 1)
    {k : ℕ} (hk : n_ξ + 1 ≤ k) (w : Fin n_ξ → ℤ) :
    IsTwoStageOptimal inst.W
        {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs} (fun _ ↦ inst.Y) inst.obj w ↔
      IsKAdaptOptimal inst.W
        {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs}
        (fun _ ↦ inst.Y) inst.obj k w :=
  isTwoStageOptimal_iff_isKAdaptOptimal_of_ge_succ hU_ne hU_comp
    (ddid_uncertaintySet_convex inst) (fun _ _ ↦ hY_ne) (fun _ _ y hy ↦ hY_bin y hy)
    (isBounded_intToEuclid_binary n_y)
    (fun w' _ y _ ↦ ddid_obj_continuousOn inst hU_comp w' y)
    (fun w' _ y _ ↦ ddid_obj_concaveOn inst hU_comp w' y) hk w

end DDIDExample

/-! ### 6. Capital Budgeting Example -/

section CapBudgetExample

/-- Euclidean `[-1, 1]^ρ` box uncertainty set via `Optimization.boxUncertaintySet`. -/
def cbBoxUncertainty (ρ : ℕ) : Set (EuclidVec ρ) :=
  {ξ : EuclidVec ρ |
    ξ.ofLp ∈ Optimization.boxUncertaintySet (fun _ : Fin ρ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))}

lemma cbBoxUncertainty_def (ρ : ℕ) :
    cbBoxUncertainty ρ = {ξ : EuclidVec ρ |
      ξ.ofLp ∈ Optimization.boxUncertaintySet (fun _ : Fin ρ ↦ (-1 : ℝ)) (fun _ ↦ (1 : ℝ))} := by
  simp only [cbBoxUncertainty]

@[simp]
lemma mem_cbBoxUncertainty_iff {ρ : ℕ} {ξ : EuclidVec ρ} :
    ξ ∈ cbBoxUncertainty ρ ↔ ∀ j : Fin ρ, (-1 : ℝ) ≤ ξ j ∧ ξ j ≤ 1 := by
  simp only [cbBoxUncertainty_def, Set.mem_ofPred_eq, Optimization.mem_boxUncertaintySet_iff]

private lemma cbBoxUncertainty_nonempty (ρ : ℕ) : (cbBoxUncertainty ρ).Nonempty :=
  ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

private lemma cbBoxUncertainty_convex (ρ : ℕ) : Convex ℝ (cbBoxUncertainty ρ) :=
  (Optimization.convex_boxUncertaintySet _ _).linear_preimage
    (WithLp.linearEquiv 2 ℝ (Fin ρ → ℝ)).toLinearMap

private lemma cbBoxUncertainty_isCompact (ρ : ℕ) : IsCompact (cbBoxUncertainty ρ) := by
  have hclosed : IsClosed (cbBoxUncertainty ρ) := by
    rw [show cbBoxUncertainty ρ = ⋂ j : Fin ρ, {ξ : EuclidVec ρ | (-1 : ℝ) ≤ ξ j ∧ ξ j ≤ 1}
      by ext ξ; simp]
    exact isClosed_iInter fun j ↦
      (isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)).inter
        (isClosed_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j) continuous_const)
  have hbdd : Bornology.IsBounded (cbBoxUncertainty ρ) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclidVec ρ)]
    refine ⟨Real.sqrt (ρ : ℝ), fun ξ hξ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ j : Fin ρ, ‖ξ j‖ ^ 2
        ≤ ∑ _j : Fin ρ, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have habs : |ξ j| ≤ 1 := abs_le.mpr ((mem_cbBoxUncertainty_iff.mp hξ) j)
          rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|ξ j| - 1), abs_nonneg (ξ j)]
      _ = (ρ : ℝ) := by simp
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Continuity of `-cb.obj x y ·` on `cbBoxUncertainty ρ`. -/
theorem cb_objective_continuousOn_neg {n ρ : ℕ} (cb : CapBudgetInstance n ρ)
    (x y : Fin n → ℤ) : ContinuousOn (fun ξ ↦ -cb.obj x y ξ) (cbBoxUncertainty ρ) := by
  have hcont : Continuous (fun ξ : EuclidVec ρ ↦ -cb.obj x y ξ) := by
    simp only [CapBudgetInstance.obj_def, CapBudgetInstance.reward_def]
    exact continuous_neg.comp (continuous_finset_sum' Finset.univ fun i _ ↦
      ((continuous_const.add (continuous_const.mul (continuous_finset_sum' Finset.univ
        fun j _ ↦ continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)))).mul
        continuous_const).mul continuous_const)
  exact hcont.continuousOn

/-- Concavity of `-cb.obj x y ·` on `cbBoxUncertainty ρ`. -/
theorem cb_objective_concaveOn_neg {n ρ : ℕ} (cb : CapBudgetInstance n ρ)
    (x y : Fin n → ℤ) : ConcaveOn ℝ (cbBoxUncertainty ρ) (fun ξ ↦ -cb.obj x y ξ) := by
  refine ⟨cbBoxUncertainty_convex ρ, fun ξ₁ _ ξ₂ _ a b _ _ hab ↦ ?_⟩
  have haff : cb.obj x y (a • ξ₁ + b • ξ₂) = a * cb.obj x y ξ₁ + b * cb.obj x y ξ₂ := by
    simp only [CapBudgetInstance.obj_def, CapBudgetInstance.reward_def,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hterm : ∀ i : Fin n,
        (1 + (1 / 2 : ℝ) * ∑ j : Fin ρ, cb.Psi i j * (a * ξ₁ j + b * ξ₂ j)) *
          cb.r0 i * ((x i : ℝ) + cb.kappa * (y i : ℝ)) =
        a * ((1 + (1 / 2 : ℝ) * ∑ j : Fin ρ, cb.Psi i j * ξ₁ j) * cb.r0 i *
          ((x i : ℝ) + cb.kappa * (y i : ℝ))) +
        b * ((1 + (1 / 2 : ℝ) * ∑ j : Fin ρ, cb.Psi i j * ξ₂ j) * cb.r0 i *
          ((x i : ℝ) + cb.kappa * (y i : ℝ))) := fun i ↦ by
      have hsum : ∑ j : Fin ρ, cb.Psi i j * (a * ξ₁ j + b * ξ₂ j) =
          a * (∑ j : Fin ρ, cb.Psi i j * ξ₁ j) + b * (∑ j : Fin ρ, cb.Psi i j * ξ₂ j) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      linear_combination ((1 : ℝ) * cb.r0 i * ((x i : ℝ) + cb.kappa * (y i : ℝ))) * hab.symm
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [smul_eq_mul]; linarith

/-- **Capital Budgeting Example**: when costs are certain, `ρ + 1`
second-stage policies suffice for exact optimality of `-cb.obj x y ξ` on `cbBoxUncertainty ρ`. -/
theorem cb_objective_kAdapt_exact {n ρ : ℕ} (cb : CapBudgetInstance n ρ)
    (X : Set (Fin n → ℤ)) (Yset : (Fin n → ℤ) → Set (Fin n → ℤ))
    (hY_ne : ∀ x ∈ X, (Yset x).Nonempty)
    (hY_bin : ∀ x ∈ X, ∀ y ∈ Yset x, ∀ i : Fin n, y i = 0 ∨ y i = 1)
    {k : ℕ} (hk : ρ + 1 ≤ k) (x : Fin n → ℤ) :
    IsTwoStageOptimal X (cbBoxUncertainty ρ) Yset (fun x y ξ ↦ -cb.obj x y ξ) x ↔
      IsKAdaptOptimal X (cbBoxUncertainty ρ) Yset (fun x y ξ ↦ -cb.obj x y ξ) k x :=
  isTwoStageOptimal_iff_isKAdaptOptimal_of_ge_succ (Y₀ := {y : Fin n → ℤ | ∀ i, y i = 0 ∨ y i = 1})
    (cbBoxUncertainty_nonempty ρ) (cbBoxUncertainty_isCompact ρ) (cbBoxUncertainty_convex ρ)
    hY_ne hY_bin (isBounded_intToEuclid_binary n)
    (fun x' _ y' _ ↦ cb_objective_continuousOn_neg cb x' y')
    (fun x' _ y' _ ↦ cb_objective_concaveOn_neg cb x' y') hk x

/-- General concave-in-`ξ` variant of `\label{ex:cb_objective}` (`main.tex:228`). -/
theorem cb_general_kAdapt_exact {n ρ : ℕ}
    (X : Set (Fin n → ℤ)) (Yset : (Fin n → ℤ) → Set (Fin n → ℤ))
    (hY_ne : ∀ x ∈ X, (Yset x).Nonempty)
    (hY_bin : ∀ x ∈ X, ∀ y ∈ Yset x, ∀ i : Fin n, y i = 0 ∨ y i = 1)
    {g : (Fin n → ℤ) → (Fin n → ℤ) → EuclidVec ρ → ℝ}
    (hg_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (g x y) (cbBoxUncertainty ρ))
    (hg_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ (cbBoxUncertainty ρ) (g x y))
    {k : ℕ} (hk : ρ + 1 ≤ k) (x : Fin n → ℤ) :
    IsTwoStageOptimal X (cbBoxUncertainty ρ) Yset g x ↔
      IsKAdaptOptimal X (cbBoxUncertainty ρ) Yset g k x :=
  isTwoStageOptimal_iff_isKAdaptOptimal_of_ge_succ (Y₀ := {y : Fin n → ℤ | ∀ i, y i = 0 ∨ y i = 1})
    (cbBoxUncertainty_nonempty ρ) (cbBoxUncertainty_isCompact ρ) (cbBoxUncertainty_convex ρ)
    hY_ne hY_bin (isBounded_intToEuclid_binary n) hg_cont hg_conc hk x

end CapBudgetExample

/-! ### 7. Approximation Bound & Corollary -/

section ApproximationBound

/-- Minimax swap over the probability simplex `stdSimplexU k` and nonempty compact convex `U`
via `GameTheory.maximinValue_eq_minimaxValue_of_quasiconvexOn_quasiconcaveOn`. -/
theorem minimax_simplex_swap {k n_ξ : ℕ} (hk : 1 ≤ k)
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) {f : Fin k → EuclidVec n_ξ → ℝ}
    (hf_cont : ∀ i, ContinuousOn (f i) U) (hf_conc : ∀ i, ConcaveOn ℝ U (f i)) :
    sSup ((fun ξ ↦
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) fun i ↦ f i ξ) '' U) =
      sInf ((fun μ : EuclidVec k ↦ sSup ((fun ξ ↦ ∑ i : Fin k, μ i * f i ξ) '' U)) ''
        stdSimplexU k) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  let K : EuclidVec k → EuclidVec n_ξ → ℝ := fun μ ξ ↦ ∑ i : Fin k, μ i * f i ξ
  have hcont : ContinuousOn (Function.uncurry K) (stdSimplexU k ×ˢ U) := by
    change ContinuousOn (fun p : EuclidVec k × EuclidVec n_ξ ↦
      ∑ i : Fin k, p.1 i * f i p.2) (stdSimplexU k ×ˢ U)
    exact continuousOn_finset_sum' Finset.univ fun i _ ↦ ContinuousOn.mul
      ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_fst).continuousOn
      ((hf_cont i).comp continuousOn_snd fun _ hp ↦ hp.2)
  have hqconv : ∀ ξ ∈ U, QuasiconvexOn ℝ (stdSimplexU k) (fun μ ↦ K μ ξ) := fun ξ _ ↦ by
    let Lξ : EuclidVec k →ₗ[ℝ] ℝ :=
      { toFun := fun μ ↦ ∑ i : Fin k, μ i * f i ξ
        map_add' := fun μ₁ μ₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c μ ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring }
    exact (Lξ.convexOn (stdSimplexU_convex k)).quasiconvexOn
  have hqconc : ∀ μ ∈ stdSimplexU k, QuasiconcaveOn ℝ U (fun ξ ↦ K μ ξ) := fun μ hμ ↦ by
    refine ConcaveOn.quasiconcaveOn ⟨hU_conv, fun ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab ↦ ?_⟩
    simp only [K, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (hf_conc i).2 hξ₁ hξ₂ ha hb hab; simp only [smul_eq_mul] at hi
    calc a * (μ i * f i ξ₁) + b * (μ i * f i ξ₂)
        = μ i * (a * f i ξ₁ + b * f i ξ₂) := by ring
      _ ≤ μ i * f i (a • ξ₁ + b • ξ₂) :=
          mul_le_mul_of_nonneg_left hi ((mem_stdSimplexU_iff.mp hμ).1 i)
  have hswap := GameTheory.maximinValue_eq_minimaxValue_of_quasiconvexOn_quasiconcaveOn
    (stdSimplexU_nonempty hk) (stdSimplexU_isCompact k) hU_ne hU_comp hcont hqconv hqconc
  rw [GameTheory.maximinValue_def, GameTheory.minimaxValue_def] at hswap
  have hinner : ∀ ξ : EuclidVec n_ξ,
      sInf ((fun μ : EuclidVec k ↦ K μ ξ) '' stdSimplexU k) =
        Finset.univ.inf' hne fun i ↦ f i ξ := fun ξ ↦ by
    let m : ℝ := Finset.univ.inf' hne fun i ↦ f i ξ
    have hlow : ∀ μ ∈ stdSimplexU k, m ≤ K μ ξ := fun μ hμ ↦ by
      have h1 : m = ∑ i : Fin k, μ i * m := by
        rw [← Finset.sum_mul, (mem_stdSimplexU_iff.mp hμ).2, one_mul]
      exact h1 ▸ Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (Finset.inf'_le _ (Finset.mem_univ i)) ((mem_stdSimplexU_iff.mp hμ).1 i)
    refine le_antisymm ?_ (le_csInf ((stdSimplexU_nonempty hk).image _)
      (by rintro _ ⟨μ, hμ, rfl⟩; exact hlow μ hμ))
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hne fun i ↦ f i ξ
    let μ₀ : EuclidVec k := WithLp.toLp 2 fun i ↦ if i = i₀ then 1 else 0
    have hμ₀ : μ₀ ∈ stdSimplexU k := ⟨fun i ↦ by dsimp [μ₀]; split_ifs <;> norm_num, by simp [μ₀]⟩
    have hbdd : BddBelow ((fun μ : EuclidVec k ↦ K μ ξ) '' stdSimplexU k) :=
      ⟨m, by rintro _ ⟨μ, hμ, rfl⟩; exact hlow μ hμ⟩
    exact (csInf_le hbdd ⟨μ₀, hμ₀, rfl⟩).trans_eq (by simp [K, μ₀, hi₀])
  exact (congrArg sSup (Set.image_congr fun ξ _ ↦ (hinner ξ).symm)).trans hswap

private lemma simplex_tail_merge_sub {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k)
    (lam φ : Fin k → ℝ) :
    let lastIdx : Fin s := ⟨s - 1, by omega⟩
    let lastIdxK : Fin k := lastIdx.castLE hsk
    let tailSum : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ s - 1 ≤ j.1), lam j
    let lams : Fin s → ℝ := fun i ↦ if i.1 < s - 1 then lam (i.castLE hsk) else tailSum
    (∑ i : Fin s, lams i * φ (i.castLE hsk)) - ∑ j : Fin k, lam j * φ j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ s ≤ j.1), lam j * (φ lastIdxK - φ j) := by
  intro lastIdx lastIdxK tailSum lams
  have hsing : Finset.univ.filter (fun i : Fin s ↦ ¬ i.1 < s - 1) = {lastIdx} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff, lastIdx]; omega
  have hsplit_s : ∑ i : Fin s, lams i * φ (i.castLE hsk) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < s - 1),
        lam (i.castLE hsk) * φ (i.castLE hsk)) + tailSum * φ lastIdxK := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin s ↦ i.1 < s - 1)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [lams, (Finset.mem_filter.mp hi).2]
    · rw [hsing, Finset.sum_singleton]; simp [lams, lastIdx, lastIdxK]
  have hmap : ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.1 < s - 1),
        lam (i.castLE hsk) * φ (i.castLE hsk) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < s - 1), lam j * φ j := by
    refine Finset.sum_nbij' (fun i ↦ i.castLE hsk)
      (fun j ↦ if h : j.1 < s then ⟨j.1, h⟩ else lastIdx) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] using hi
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hjs : j.1 < s := by omega
      simp [hjs, hj]
    · intro i _; ext; simp [(i.2 : i.1 < s)]
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjs : j.1 < s := by omega
      ext; simp [hjs]
  have hnot_k : Finset.univ.filter (fun j : Fin k ↦ ¬ j.1 < s - 1) =
      Finset.univ.filter (fun j : Fin k ↦ s - 1 ≤ j.1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hsplit_k : ∑ j : Fin k, lam j * φ j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < s - 1), lam j * φ j) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ s - 1 ≤ j.1), lam j * φ j := by
    rw [← hnot_k]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsplit_tail : Finset.univ.filter (fun j : Fin k ↦ s - 1 ≤ j.1) =
      insert lastIdxK (Finset.univ.filter (fun j : Fin k ↦ s ≤ j.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, lastIdxK, lastIdx, Fin.val_castLE]; omega
  have hnot_mem : lastIdxK ∉ Finset.univ.filter (fun j : Fin k ↦ s ≤ j.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lastIdxK, lastIdx,
      Fin.val_castLE]; omega
  rw [hsplit_s, hmap, hsplit_k]; dsimp [tailSum]
  rw [hsplit_tail, Finset.sum_insert hnot_mem, Finset.sum_insert hnot_mem, add_mul, Finset.sum_mul]
  rw [show ∀ a b c d : ℝ, (a + (b + c)) - (a + (b + d)) = c - d by intros; ring,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Inner per-`x` logarithmic approximation bound. -/
theorem kAdaptInnerVal_sub_le_log {n_y n_ξ : ℕ}
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) {Yx Y₀ : Set (Fin n_y → ℤ)}
    (hYx_ne : Yx.Nonempty) (hYx_sub : Yx ⊆ Y₀)
    (hY₀_bdd : Bornology.IsBounded (intToEuclid '' Y₀))
    {f : (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ}
    (hf_cont : ∀ y ∈ Yx, ContinuousOn (f y) U) (hf_conc : ∀ y ∈ Yx, ConcaveOn ℝ U (f y))
    {L : ℝ} (hL : 0 < L)
    (hLip : ∀ y ∈ Yx, ∀ y' ∈ Yx, ∀ ξ ∈ U,
      |f y ξ - f y' ξ| ≤ L * ‖intToEuclid y - intToEuclid y'‖)
    {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    kAdaptInnerVal U Yx f s - kAdaptInnerVal U Yx f k ≤
      L * setDiam (intToEuclid '' Y₀) * Real.log ((k : ℝ) / (s : ℝ)) := by
  have hk : 1 ≤ k := hs.trans hsk
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hYx_fin : Yx.Finite := (finite_of_isBounded_intToEuclid hY₀_bdd).subset hYx_sub
  have hbddBelow : ∀ ξ ∈ U, BddBelow ((fun y ↦ f y ξ) '' Yx) := fun ξ _ ↦
    (hYx_fin.image fun y ↦ f y ξ).bddBelow
  have hbddAbove : ∀ y ∈ Yx, BddAbove ((fun ξ ↦ f y ξ) '' U) := fun y hy ↦
    (hU_comp.image_of_continuousOn (hf_cont y hy)).bddAbove
  let diam : ℝ := setDiam (intToEuclid '' Y₀)
  let C : ℝ := L * diam * Real.log ((k : ℝ) / (s : ℝ))
  have hC_step : ∀ ε > 0, kAdaptInnerVal U Yx f s ≤ kAdaptInnerVal U Yx f k + C + ε := by
    intro ε hε
    obtain ⟨y₀, hy₀⟩ := hYx_ne
    have hlt_y : kAdaptInnerVal U Yx f k < kAdaptInnerVal U Yx f k + ε / 2 := by linarith
    rw [kAdaptInnerVal_def] at hlt_y
    obtain ⟨_, ⟨yBar, hyBar, rfl⟩, hyBar_lt⟩ :=
      exists_lt_of_csInf_lt (Set.Nonempty.image _ ⟨fun _ ↦ y₀, fun _ ↦ hy₀⟩) hlt_y
    dsimp only at hyBar_lt; rw [← kAdaptInnerVal_def] at hyBar_lt
    have hswap := minimax_simplex_swap hk hU_ne hU_comp hU_conv
      (fun i ↦ hf_cont (yBar i) (hyBar i)) (fun i ↦ hf_conc (yBar i) (hyBar i))
    have himg : (fun ξ ↦ sInf (Set.range fun i : Fin k ↦ f (yBar i) ξ)) '' U =
        (fun ξ ↦ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          fun i ↦ f (yBar i) ξ) '' U :=
      Set.image_congr fun ξ _ ↦ sInf_range_fin_eq_inf' hk _
    have hlt_μ : sInf ((fun μ : EuclidVec k ↦
          sSup ((fun ξ ↦ ∑ i : Fin k, μ i * f (yBar i) ξ) '' U)) '' stdSimplexU k) <
        kAdaptInnerVal U Yx f k + ε := by rw [← hswap, ← himg]; linarith
    obtain ⟨_, ⟨μBar, hμBar, rfl⟩, hμBar_lt⟩ :=
      exists_lt_of_csInf_lt ((stdSimplexU_nonempty hk).image _) hlt_μ
    dsimp only at hμBar_lt
    let σ : Equiv.Perm (Fin k) := Tuple.sort fun i : Fin k ↦ -μBar i
    have hσ_anti : ∀ i j : Fin k, i ≤ j → μBar (σ j) ≤ μBar (σ i) := fun i j hij ↦
      neg_le_neg_iff.mp (Tuple.monotone_sort (fun i : Fin k ↦ -μBar i) hij)
    let ySort : Fin k → (Fin n_y → ℤ) := fun i ↦ yBar (σ i)
    let lamSort : Fin k → ℝ := fun i ↦ μBar (σ i)
    have hySort : ∀ i, ySort i ∈ Yx := fun i ↦ hyBar (σ i)
    have hlamSort_nonneg : ∀ i, 0 ≤ lamSort i := fun i ↦ (mem_stdSimplexU_iff.mp hμBar).1 (σ i)
    have hlamSort_sum : ∑ i : Fin k, lamSort i = 1 :=
      (Equiv.sum_comp σ (fun i ↦ μBar i)).trans (mem_stdSimplexU_iff.mp hμBar).2
    have hlamSort_le : ∀ i : Fin k, lamSort i ≤ (1 : ℝ) / ((i.1 + 1 : ℕ) : ℝ) := fun i ↦ by
      let I : Finset (Fin k) := Finset.univ.filter (· ≤ i)
      have hI_card : I.card = i.1 + 1 := by
        rw [show I = Finset.Iic i by ext j; simp [I], Fin.card_Iic]
      have hle_sum : ((i.1 + 1 : ℕ) : ℝ) * lamSort i ≤ ∑ j ∈ I, lamSort j := calc
        ((i.1 + 1 : ℕ) : ℝ) * lamSort i = ∑ _j ∈ I, lamSort i := by
            rw [Finset.sum_const, hI_card, nsmul_eq_mul]
        _ ≤ ∑ j ∈ I, lamSort j :=
            Finset.sum_le_sum fun j hj ↦ hσ_anti j i (Finset.mem_filter.mp hj).2
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hle_sum.trans ((Finset.sum_le_univ_sum_of_nonneg hlamSort_nonneg).trans_eq hlamSort_sum)
    let ys : Fin s → (Fin n_y → ℤ) := fun i ↦ ySort (i.castLE hsk)
    have hys : ∀ i, ys i ∈ Yx := fun i ↦ hySort _
    let lastIdx : Fin s := ⟨s - 1, by omega⟩
    let lastIdxK : Fin k := lastIdx.castLE hsk
    let tailSum : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ s - 1 ≤ j.1), lamSort j
    let lams : Fin s → ℝ := fun i ↦ if i.1 < s - 1 then lamSort (i.castLE hsk) else tailSum
    have hlams_nonneg : ∀ i, 0 ≤ lams i := fun i ↦ by
      dsimp [lams]; split_ifs
      exacts [hlamSort_nonneg _, Finset.sum_nonneg fun j _ ↦ hlamSort_nonneg j]
    have hlams_sum : ∑ i : Fin s, lams i = 1 := by
      have h0 := simplex_tail_merge_sub hs hsk lamSort (fun _ ↦ 1)
      simp only [mul_one, sub_self, mul_zero, Finset.sum_const_zero] at h0
      linarith [h0, hlamSort_sum]
    have hdiff_bound : ∀ ξ ∈ U,
        (∑ i : Fin s, lams i * f (ys i) ξ) - (∑ j : Fin k, lamSort j * f (ySort j) ξ) ≤ C := by
      intro ξ hξ
      have hsub := simplex_tail_merge_sub hs hsk lamSort (fun j ↦ f (ySort j) ξ)
      change (∑ i : Fin s, lams i * f (ys i) ξ) - (∑ j : Fin k, lamSort j * f (ySort j) ξ) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ s ≤ j.1),
          lamSort j * (f (ySort lastIdxK) ξ - f (ySort j) ξ) at hsub
      rw [hsub]
      have hterm_le : ∀ j ∈ Finset.univ.filter (fun j : Fin k ↦ s ≤ j.1),
          lamSort j * (f (ySort lastIdxK) ξ - f (ySort j) ξ) ≤ (L * diam) * lamSort j := fun j _ ↦
        (mul_le_mul_of_nonneg_left
          ((abs_le.mp (hLip (ySort lastIdxK) (hySort _) (ySort j) (hySort _) ξ hξ)).2.trans
            (mul_le_mul_of_nonneg_left (norm_sub_le_setDiam hY₀_bdd
              ⟨ySort lastIdxK, hYx_sub (hySort _), rfl⟩ ⟨ySort j, hYx_sub (hySort _), rfl⟩)
              hL.le)) (hlamSort_nonneg j)).trans_eq (mul_comm _ _)
      have hsum_tail_le : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ s ≤ j.1), lamSort j ≤
          ∑ m ∈ Finset.Ico (s + 1) (k + 1), (1 : ℝ) / (m : ℝ) := by
        refine (Finset.sum_le_sum fun j _ ↦ hlamSort_le j).trans_eq ?_
        refine Finset.sum_nbij' (fun j ↦ j.1 + 1)
          (fun m ↦ if h : m - 1 < k then ⟨m - 1, h⟩ else lastIdxK) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_Ico]; omega
        · intro m hm; simp only [Finset.mem_Ico] at hm
          have hmk : m - 1 < k := by omega
          simp only [hmk, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro j _; ext; simp
        · intro m hm; simp only [Finset.mem_Ico] at hm
          have hmk : m - 1 < k := by omega
          simp [hmk]; omega
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ s ≤ j.1),
            lamSort j * (f (ySort lastIdxK) ξ - f (ySort j) ξ)
          ≤ (L * diam) * ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ s ≤ j.1), lamSort j :=
            (Finset.sum_le_sum hterm_le).trans_eq (Finset.mul_sum _ _ _).symm
        _ ≤ (L * diam) * Real.log ((k : ℝ) / (s : ℝ)) :=
            mul_le_mul_of_nonneg_left (hsum_tail_le.trans (sum_Ico_one_div_le_log_div hs hsk))
              (mul_nonneg hL.le (setDiam_nonneg _))
        _ = C := by ring
    have hbdd_μBar : BddAbove ((fun ξ ↦ ∑ i : Fin k, μBar i * f (yBar i) ξ) '' U) :=
      (hU_comp.image_of_continuousOn (continuousOn_finset_sum' Finset.univ fun i _ ↦
        continuousOn_const.mul (hf_cont (yBar i) (hyBar i)))).bddAbove
    have hs_le : kAdaptInnerVal U Yx f s ≤
        sSup ((fun ξ ↦ sInf (Set.range fun i : Fin s ↦ f (ys i) ξ)) '' U) := by
      rw [kAdaptInnerVal_def]
      exact csInf_le (bddBelow_kAdapt_outer hU_ne hbddBelow hbddAbove hs) ⟨ys, hys, rfl⟩
    refine hs_le.trans (csSup_le (hU_ne.image _) ?_)
    rintro _ ⟨ξ, hξ, rfl⟩
    have hinf_le_sum : sInf (Set.range fun i : Fin s ↦ f (ys i) ξ) ≤
        ∑ i : Fin s, lams i * f (ys i) ξ := by
      have h1 : sInf (Set.range fun i : Fin s ↦ f (ys i) ξ) =
          ∑ i : Fin s, lams i * sInf (Set.range fun i : Fin s ↦ f (ys i) ξ) := by
        rw [← Finset.sum_mul, hlams_sum, one_mul]
      exact h1 ▸ Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩)
          (hlams_nonneg i)
    have hsum_le_sup : ∑ j : Fin k, lamSort j * f (ySort j) ξ ≤
        sSup ((fun ξ' ↦ ∑ i : Fin k, μBar i * f (yBar i) ξ') '' U) := by
      rw [Equiv.sum_comp σ (fun i ↦ μBar i * f (yBar i) ξ)]; exact le_csSup hbdd_μBar ⟨ξ, hξ, rfl⟩
    linarith [hdiff_bound ξ hξ]
  have hle : kAdaptInnerVal U Yx f s ≤ kAdaptInnerVal U Yx f k + C := by
    by_contra hlt; push Not at hlt
    linarith [hC_step ((kAdaptInnerVal U Yx f s - (kAdaptInnerVal U Yx f k + C)) / 2)
      (by linarith)]
  linarith

/-- **Theorem**: for `1 ≤ s ≤ k` and `f` Lipschitz in `y`
with constant `L > 0` and concave continuous in `ξ` on compact convex `U`,
`opt(s) - opt(k) ≤ L * diam(Y₀) * ln(k / s)`. -/
theorem kAdaptOptVal_sub_le_log {X₀ : Type*} {n_y n_ξ : ℕ}
    {X : Set X₀} (hX_ne : X.Nonempty)
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) {Yset : X₀ → Set (Fin n_y → ℤ)} {Y₀ : Set (Fin n_y → ℤ)}
    (hY_ne : ∀ x ∈ X, (Yset x).Nonempty) (hY_sub : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hY₀_bdd : Bornology.IsBounded (intToEuclid '' Y₀))
    {f : X₀ → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ}
    (hf_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (f x y) U)
    (hf_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (f x y))
    {L : ℝ} (hL : 0 < L)
    (hLip : ∀ x ∈ X, ∀ y ∈ Yset x, ∀ y' ∈ Yset x, ∀ ξ ∈ U,
      |f x y ξ - f x y' ξ| ≤ L * ‖intToEuclid y - intToEuclid y'‖)
    {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    kAdaptOptVal X U Yset f s - kAdaptOptVal X U Yset f k ≤
      L * setDiam (intToEuclid '' Y₀) * Real.log ((k : ℝ) / (s : ℝ)) := by
  let C : ℝ := L * setDiam (intToEuclid '' Y₀) * Real.log ((k : ℝ) / (s : ℝ))
  have hC_nonneg : 0 ≤ C := mul_nonneg (mul_nonneg hL.le (setDiam_nonneg _))
    (Real.log_nonneg ((one_le_div (by positivity : (0 : ℝ) < (s : ℝ))).mpr (by exact_mod_cast hsk)))
  have hinner_diff : ∀ x ∈ X,
      kAdaptInnerVal U (Yset x) (f x) s ≤ kAdaptInnerVal U (Yset x) (f x) k + C := fun x hx ↦ by
    linarith [kAdaptInnerVal_sub_le_log hU_ne hU_comp hU_conv
      (hY_ne x hx) (hY_sub x hx) hY₀_bdd (hf_cont x hx) (hf_conc x hx) hL (hLip x hx) hs hsk]
  have hinner_mono : ∀ x ∈ X,
      kAdaptInnerVal U (Yset x) (f x) k ≤ kAdaptInnerVal U (Yset x) (f x) s := fun x hx ↦
    kAdaptInnerVal_antitone hU_ne (hY_ne x hx)
      (fun ξ _ ↦ (((finite_of_isBounded_intToEuclid hY₀_bdd).subset
        (hY_sub x hx)).image fun y ↦ f x y ξ).bddBelow)
      (fun y hy ↦ (hU_comp.image_of_continuousOn (hf_cont x hx y hy)).bddAbove) hs hsk
  by_cases hbdd : BddBelow ((fun x ↦ kAdaptInnerVal U (Yset x) (f x) k) '' X)
  · obtain ⟨M, hM⟩ := hbdd
    have hbdd_s : BddBelow ((fun x ↦ kAdaptInnerVal U (Yset x) (f x) s) '' X) :=
      ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (hM ⟨x, hx, rfl⟩).trans (hinner_mono x hx)⟩
    have hle : kAdaptOptVal X U Yset f s ≤ kAdaptOptVal X U Yset f k + C := by
      by_contra hlt; push Not at hlt
      let ε : ℝ := kAdaptOptVal X U Yset f s - (kAdaptOptVal X U Yset f k + C)
      have hlt_k : kAdaptOptVal X U Yset f k < kAdaptOptVal X U Yset f k + ε := by linarith
      rw [kAdaptOptVal_def] at hlt_k
      obtain ⟨_, ⟨x, hx, rfl⟩, hx_lt⟩ := exists_lt_of_csInf_lt (hX_ne.image _) hlt_k
      dsimp only at hx_lt; rw [← kAdaptOptVal_def] at hx_lt
      have hs_le : kAdaptOptVal X U Yset f s ≤ kAdaptInnerVal U (Yset x) (f x) s := by
        rw [kAdaptOptVal_def]; exact csInf_le hbdd_s ⟨x, hx, rfl⟩
      linarith [hinner_diff x hx]
    linarith
  · have hnot_s : ¬ BddBelow ((fun x ↦ kAdaptInnerVal U (Yset x) (f x) s) '' X) := fun ⟨M, hM⟩ ↦
      hbdd ⟨M - C, by rintro _ ⟨x, hx, rfl⟩; linarith [hM ⟨x, hx, rfl⟩, hinner_diff x hx]⟩
    rw [kAdaptOptVal_def, kAdaptOptVal_def, Real.sInf_of_not_bddBelow hnot_s,
      Real.sInf_of_not_bddBelow hbdd, sub_zero]
    exact hC_nonneg

/-- **Additive Approximation Corollary (`main.tex:287-303`)**: if `α ≥ 0`, `1 ≤ k`, and
`k ≥ (n_ξ + 1) - (n_ξ + 1) * (exp(α / (L * diam)) - 1) / exp(α / (L * diam))`, then
`opt(k) ≤ opt(2RO) + α`. -/
theorem kAdaptOptVal_le_twoStageOptVal_add_of_ge {X₀ : Type*} {n_y n_ξ : ℕ}
    {X : Set X₀} (hX_ne : X.Nonempty)
    {U : Set (EuclidVec n_ξ)} (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_conv : Convex ℝ U) {Yset : X₀ → Set (Fin n_y → ℤ)} {Y₀ : Set (Fin n_y → ℤ)}
    (hY_ne : ∀ x ∈ X, (Yset x).Nonempty) (hY_sub : ∀ x ∈ X, Yset x ⊆ Y₀)
    (hY₀_bdd : Bornology.IsBounded (intToEuclid '' Y₀))
    {f : X₀ → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ}
    (hf_cont : ∀ x ∈ X, ∀ y ∈ Yset x, ContinuousOn (f x y) U)
    (hf_conc : ∀ x ∈ X, ∀ y ∈ Yset x, ConcaveOn ℝ U (f x y))
    {L : ℝ} (hL : 0 < L)
    (hLip : ∀ x ∈ X, ∀ y ∈ Yset x, ∀ y' ∈ Yset x, ∀ ξ ∈ U,
      |f x y ξ - f x y' ξ| ≤ L * ‖intToEuclid y - intToEuclid y'‖)
    {α : ℝ} (hα : 0 ≤ α) (hdiam : 0 < setDiam (intToEuclid '' Y₀))
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_ge : (n_ξ + 1 : ℝ) -
      ((n_ξ + 1 : ℝ) * (Real.exp (α / (L * setDiam (intToEuclid '' Y₀))) - 1)) /
        Real.exp (α / (L * setDiam (intToEuclid '' Y₀))) ≤ (k : ℝ)) :
    kAdaptOptVal X U Yset f k ≤ twoStageOptVal X U Yset f + α := by
  by_cases hbig : n_ξ + 1 ≤ k
  · rw [← twoStageOptVal_eq_kAdaptOptVal_of_ge_succ hU_ne hU_comp hU_conv
      hY_ne hY_sub hY₀_bdd hf_cont hf_conc hbig]; linarith
  · have hlog := kAdaptOptVal_sub_le_log hX_ne hU_ne hU_comp hU_conv
      hY_ne hY_sub hY₀_bdd hf_cont hf_conc hL hLip hk1 (Nat.le_of_not_le hbig)
    have htwo := twoStageOptVal_eq_kAdaptOptVal_of_ge_succ hU_ne hU_comp hU_conv
      hY_ne hY_sub hY₀_bdd hf_cont hf_conc (le_refl (n_ξ + 1))
    let diam : ℝ := setDiam (intToEuclid '' Y₀)
    let E : ℝ := Real.exp (α / (L * diam))
    have hE_pos : 0 < E := Real.exp_pos _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hLd_pos : 0 < L * diam := mul_pos hL hdiam
    have hsimp : (n_ξ + 1 : ℝ) - ((n_ξ + 1 : ℝ) * (E - 1)) / E = (n_ξ + 1 : ℝ) / E := by
      field_simp [hE_pos.ne']; ring
    have hdiv_le : (n_ξ + 1 : ℝ) / E ≤ (k : ℝ) := by
      change (n_ξ + 1 : ℝ) - ((n_ξ + 1 : ℝ) * (E - 1)) / E ≤ (k : ℝ) at hk_ge; linarith [hsimp]
    have hratio_le : ((n_ξ + 1 : ℕ) : ℝ) / (k : ℝ) ≤ E := by
      rw [div_le_iff₀ hk_pos]; simpa [mul_comm] using (div_le_iff₀ hE_pos).mp hdiv_le
    have hlog_le : Real.log (((n_ξ + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ α / (L * diam) := by
      simpa [E, Real.log_exp] using Real.log_le_log (by positivity) hratio_le
    have hmul_le : L * diam * Real.log (((n_ξ + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ α := by
      linarith [mul_le_mul_of_nonneg_left hlog_le hLd_pos.le, mul_div_cancel₀ α hLd_pos.ne']
    rw [htwo]; linarith

end ApproximationBound

end Papers.arxiv_2409_12630
