module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v1),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.PSeries
public import Papers.arxiv_2405_15992.Defs
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Topology.Separation.InvFunOn

/-!
# Continuity over Pre-Compact Sets and Finite-Dimensional vs. Infinite-Dimensional Lemmas

This module formalizes Appendix B (`sec:cont_lin_func`, `paper.tex` lines 910–949), containing
`lemma:compact_embedding` and `lemma:cont_linear_map`, together with their infinite-dimensional
counterexamples and repaired finite-dimensional and compact-factorization versions:

* Abstract normed-space refutation `not_exists_norm_le_mul_of_isCompactOperator` of Lemma B.1: on
  any infinite-dimensional real normed space `Y` and any compact linear map `ι : Y →L[ℝ] X`, the
  closed unit ball `K = Metric.closedBall 0 1` satisfies `IsCompact (closure (ι '' K))` yet fails
  `∃ C : ℝ, ∀ f ∈ K, ‖f‖ ≤ C * ‖ι f‖`.
* Concrete non-reflexive counterexample `ℓ¹(ℕ) ↪ ℓ²(ℕ)` (`ell1ToEll2Diagonal`,
  `ell1SumFunctional`, `not_continuousOn_ell1SumFunctional_image`) refuting both the Lipschitz
  bound and the qualitative $X$-continuity conclusion of Lemma B.2 on infinite-dimensional spaces.
* Repaired finite-dimensional Lemmas B.1 and B.2 (`lemma_compact_embedding_finiteDim` and
  `lemma_cont_linear_map_finiteDim`) via unit-sphere compactness (`paper.tex`, lines 921–948).
* Infinite-dimensional width-comparison bridge (`continuousOn_image_of_isCompact_closure` and
  `contNonlinearWidth_le_samplingNonlinearWidth_of_compact_factorization`), showing that when
  `j : Z →L[ℝ] X` is injective and `K_Z ⊆ Z` has compact closure in `Z`, continuous point
  evaluation on `Z` transfers to $X$-continuous point evaluation on `j '' K_Z`, yielding
  `d_n(j '' K_Z)_X ≤ s_n(j '' K_Z)_X`.

## Main declarations

* `Papers.«arxiv-2405.15992».not_exists_norm_le_mul_of_isCompactOperator`
* `Papers.«arxiv-2405.15992».ell1ToEll2Diagonal`, `Papers.«arxiv-2405.15992».ell1SumFunctional`
* `Papers.«arxiv-2405.15992».not_continuousOn_ell1SumFunctional_image`
* `Papers.«arxiv-2405.15992».lemma_compact_embedding_finiteDim`,
  `Papers.«arxiv-2405.15992».lemma_cont_linear_map_finiteDim`
* `Papers.«arxiv-2405.15992».continuousOn_image_of_isCompact_closure`,
  `Papers.«arxiv-2405.15992».contNonlinearWidth_le_samplingNonlinearWidth_of_compact_factorization`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v1`):
  - Appendix B (`sec:cont_lin_func`), lines 910–949 (`lemma:compact_embedding`,
    `lemma:cont_linear_map`).
  - Section 2.1, lines 146–150 (`s_n(K)_X ≥ d_n(K)_X`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_15992

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology lp

/-! ### Abstract Refutation of Lemma B.1 -/

/-- On any infinite-dimensional real normed space `Y` and any compact continuous linear map
`ι : Y →L[ℝ] X`, the bounded closed unit ball `K = Metric.closedBall (0 : Y) 1` has compact
image closure `IsCompact (closure (ι '' K))`, yet no constant `C : ℝ` satisfies
`‖f‖ ≤ C * ‖ι f‖` for all `f ∈ K`. -/
theorem not_exists_norm_le_mul_of_isCompactOperator
    {Y X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hY : ¬ FiniteDimensional ℝ Y) (ι : Y →L[ℝ] X) (hι : IsCompactOperator ι) :
    IsCompact (closure (ι '' Metric.closedBall (0 : Y) 1)) ∧
      ¬ ∃ C : ℝ, ∀ f ∈ Metric.closedBall (0 : Y) 1, ‖f‖ ≤ C * ‖ι f‖ := by
  classical
  refine ⟨hι.isCompact_closure_image_closedBall 1, ?_⟩
  rintro ⟨C, hC⟩
  have hall : ∀ f : Y, ‖f‖ ≤ max C 0 * ‖ι f‖ := by
    intro f
    by_cases hf0 : f = 0
    · simp [hf0]
    · have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      set u : Y := (‖f‖)⁻¹ • f
      have hu : u ∈ Metric.closedBall (0 : Y) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hfpos.ne']
      have hu_ineq := hC u hu
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hfpos.ne',
        map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at hu_ineq
      have hmul : 1 * ‖f‖ ≤ (C * ((‖f‖)⁻¹ * ‖ι f‖)) * ‖f‖ :=
        mul_le_mul_of_nonneg_right hu_ineq hfpos.le
      have hC_step : ‖f‖ ≤ C * ‖ι f‖ := by
        calc
          ‖f‖ = 1 * ‖f‖ := (one_mul _).symm
          _ ≤ (C * ((‖f‖)⁻¹ * ‖ι f‖)) * ‖f‖ := hmul
          _ = C * ‖ι f‖ := by
              field_simp [hfpos.ne']
      exact hC_step.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  set B : Set Y := Metric.closedBall (0 : Y) 1
  have hcomp_cl : IsCompact (closure (ι '' B)) := hι.isCompact_closure_image_closedBall 1
  have htb_img : TotallyBounded (ι '' B) := hcomp_cl.totallyBounded.subset subset_closure
  have htb_B : TotallyBounded B := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    set M : ℝ := 2 * max C 0 + 1
    have hM : 0 < M := by positivity
    rw [Metric.totallyBounded_iff] at htb_img
    obtain ⟨t, htfin, htcov⟩ := htb_img (ε / M) (div_pos hε hM)
    let g : X → Y := fun y ↦
      if hy : ∃ u ∈ B, ι u ∈ Metric.ball y (ε / M) then hy.choose else 0
    refine ⟨g '' t, htfin.image g, ?_⟩
    intro u hu
    have himg : ι u ∈ ⋃ y ∈ t, Metric.ball y (ε / M) := htcov ⟨u, hu, rfl⟩
    rw [Set.mem_iUnion₂] at himg
    obtain ⟨y, hy, hyball⟩ := himg
    have hex : ∃ v ∈ B, ι v ∈ Metric.ball y (ε / M) := ⟨u, hu, hyball⟩
    have hv_ball : ι (g y) ∈ Metric.ball y (ε / M) := by
      have hgy : g y = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
      rw [hgy]
      exact hex.choose_spec.2
    have hdist_ι : ‖ι (u - g y)‖ < 2 * (ε / M) := by
      have hd : dist (ι u) (ι (g y)) < 2 * (ε / M) := by
        calc
          dist (ι u) (ι (g y)) ≤ dist (ι u) y + dist y (ι (g y)) := dist_triangle _ _ _
          _ = dist (ι u) y + dist (ι (g y)) y := by rw [dist_comm y (ι (g y))]
          _ < ε / M + ε / M := add_lt_add hyball hv_ball
          _ = 2 * (ε / M) := by ring
      rwa [map_sub, ← dist_eq_norm]
    have hdist_u : u ∈ Metric.ball (g y) ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc
        ‖u - g y‖ ≤ max C 0 * ‖ι (u - g y)‖ := hall (u - g y)
        _ ≤ max C 0 * (2 * (ε / M)) :=
            mul_le_mul_of_nonneg_left hdist_ι.le (le_max_right C 0)
        _ = (2 * max C 0 / M) * ε := by ring
        _ < 1 * ε := by
            refine mul_lt_mul_of_pos_right ?_ hε
            rw [div_lt_one hM]
            linarith
        _ = ε := one_mul ε
    exact Set.mem_iUnion₂.mpr ⟨g y, ⟨y, hy, rfl⟩, hdist_u⟩
  exact hY (FiniteDimensional.of_totallyBounded_nhds_zero ℝ (Metric.closedBall_mem_nhds 0 one_pos)
    htb_B)

/-! ### Concrete Non-Reflexive Counterexample `ℓ¹(ℕ) ↪ ℓ²(ℕ)` to Lemma B.2 -/

/-- Canonical continuous linear inclusion `ℓ¹(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ)`. -/
def ell1ToEll2Inclusion : ℓ¹(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) :=
  LinearMap.mkContinuous
    (lp.linearMapOfLE ℝ (fun _ : ℕ ↦ ℝ) (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    1
    fun f ↦ by
      rw [one_mul]
      exact lp.norm_le_norm_of_exponent_le one_ne_zero (by norm_num : (1 : ℝ≥0∞) ≤ 2) fun _ ↦ rfl

@[simp]
theorem ell1ToEll2Inclusion_apply (f : ℓ¹(ℕ, ℝ)) (k : ℕ) :
    ell1ToEll2Inclusion f k = f k := rfl

/-- Bounded harmonic weight sequence `(k + 1)⁻¹` in `ℓ^∞(ℕ, ℝ)`. -/
def harmonicInvWeights : ℓ^∞(ℕ, ℝ) :=
  ⟨fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹,
    memℓp_infty ⟨1, by
      rintro _ ⟨k, rfl⟩
      change ‖((k : ℝ) + 1)⁻¹‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])⟩⟩

@[simp]
theorem harmonicInvWeights_apply (k : ℕ) :
    harmonicInvWeights k = ((k : ℝ) + 1)⁻¹ := rfl

/-- Compact injective continuous linear embedding `ι : ℓ¹(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ)` defined by
`ι(u)_k = (k + 1)⁻¹ u_k`. -/
def ell1ToEll2Diagonal : ℓ¹(ℕ, ℝ) →L[ℝ] ℓ²(ℕ, ℝ) :=
  (lp.diagonalCLM harmonicInvWeights).comp ell1ToEll2Inclusion

@[simp]
theorem ell1ToEll2Diagonal_apply (u : ℓ¹(ℕ, ℝ)) (k : ℕ) :
    ell1ToEll2Diagonal u k = ((k : ℝ) + 1)⁻¹ * u k := by
  simp [ell1ToEll2Diagonal]

theorem isCompactOperator_ell1ToEll2Diagonal : IsCompactOperator ell1ToEll2Diagonal := by
  have hdiag :
      IsCompactOperator (lp.diagonalCLM (p := 2) (ι := ℕ) (𝕜 := ℝ) harmonicInvWeights) := by
    refine lp.isCompactOperator_diagonalCLM harmonicInvWeights ?_
    rw [Nat.cofinite_eq_atTop]
    have hnorm : (fun i : ℕ ↦ ‖harmonicInvWeights i‖) = fun i : ℕ ↦ 1 / ((i : ℝ) + 1) := by
      ext i
      rw [harmonicInvWeights_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
    rw [hnorm]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact hdiag.comp_clm ell1ToEll2Inclusion

theorem injective_ell1ToEll2Diagonal : Function.Injective ell1ToEll2Diagonal := by
  intro u v huv
  ext k
  have hk := congrArg (fun w : ℓ²(ℕ, ℝ) ↦ w k) huv
  simp only [ell1ToEll2Diagonal_apply] at hk
  have hne : ((k : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  exact mul_left_cancel₀ hne hk

/-- Bounded summation functional `E : ℓ¹(ℕ, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1)` sending `u` to
`fun _ ↦ ∑' k, u k` (`‖E‖ ≤ 1`). -/
def ell1SumFunctional : ℓ¹(ℕ, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  let toEuc : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  toEuc.comp (lp.tsumCLM ℝ ℕ ℝ)

@[simp]
theorem ell1SumFunctional_apply (u : ℓ¹(ℕ, ℝ)) (i : Fin 1) :
    ell1SumFunctional u i = ∑' k : ℕ, u k := rfl

/-- On the infinite-dimensional Banach space `Y = ℓ¹(ℕ, ℝ)` compactly and injectively embedded
into `X = ℓ²(ℕ, ℝ)` via `ell1ToEll2Diagonal`, on the bounded unit ball
`K = Metric.closedBall 0 1`, the transferred functional `E ∘ ι⁻¹` is neither Lipschitz nor even
continuous in `X` at `0`, and `¬ ∃ C : ℝ, ∀ f g ∈ K, ‖E f - E g‖ ≤ C * ‖ι f - ι g‖`. -/
theorem not_continuousOn_ell1SumFunctional_image :
    let K : Set ℓ¹(ℕ, ℝ) := Metric.closedBall 0 1
    let ι := ell1ToEll2Diagonal
    let E := ell1SumFunctional
    Bornology.IsBounded K ∧
      IsCompactOperator ι ∧
      Function.Injective ι ∧
      (¬ ∃ C : ℝ, ∀ f ∈ K, ∀ g ∈ K, ‖E f - E g‖ ≤ C * ‖ι f - ι g‖) ∧
      ¬ ContinuousOn (fun x ↦ E (Function.invFunOn ι K x)) (ι '' K) := by
  dsimp only
  set K : Set ℓ¹(ℕ, ℝ) := Metric.closedBall (0 : ℓ¹(ℕ, ℝ)) 1
  refine ⟨Metric.isBounded_closedBall, isCompactOperator_ell1ToEll2Diagonal,
    injective_ell1ToEll2Diagonal, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    have hm_mem : ∀ m : ℕ, lp.single (1 : ℝ≥0∞) m (1 : ℝ) ∈ K := by
      intro m
      rw [Metric.mem_closedBall, dist_zero_right,
        lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := (1 : ℝ≥0∞)) (by norm_num) m (1 : ℝ), norm_one]
    have h0_mem : (0 : ℓ¹(ℕ, ℝ)) ∈ K := Metric.mem_closedBall_self zero_le_one
    have htsum_single : ∀ m : ℕ,
        (∑' k : ℕ, (lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞) m (1 : ℝ)) k) = 1 := by
      intro m
      have hsingle : ⇑(lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞) m (1 : ℝ)) =
          Pi.single m (1 : ℝ) :=
        lp.coeFn_single (E := fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞) m (1 : ℝ)
      rw [hsingle, tsum_pi_single]
    have hE_single : ∀ m : ℕ, ‖ell1SumFunctional (lp.single (1 : ℝ≥0∞) m (1 : ℝ)) -
        ell1SumFunctional 0‖ = 1 := by
      intro m
      rw [map_zero, sub_zero, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        ell1SumFunctional_apply, htsum_single m, Real.norm_eq_abs, abs_one, one_pow,
        Real.sqrt_one]
    have hι_single : ∀ m : ℕ,
        ‖ell1ToEll2Diagonal (lp.single (1 : ℝ≥0∞) m (1 : ℝ)) - ell1ToEll2Diagonal 0‖ =
          ((m : ℝ) + 1)⁻¹ := by
      intro m
      rw [map_zero, sub_zero]
      have heq : ell1ToEll2Diagonal (lp.single (1 : ℝ≥0∞) m (1 : ℝ)) =
          lp.single (2 : ℝ≥0∞) m ((m : ℝ) + 1)⁻¹ := by
        ext k
        by_cases hk : k = m
        · subst hk; simp [lp.single_apply]
        · simp [lp.single_apply, hk]
      rw [heq, lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := (2 : ℝ≥0∞)) (by norm_num),
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    obtain ⟨m, hm⟩ := exists_nat_gt C
    have hm1 : C < (m : ℝ) + 1 := by linarith
    have hineq := hC (lp.single (1 : ℝ≥0∞) m (1 : ℝ)) (hm_mem m) 0 h0_mem
    rw [hE_single m, hι_single m] at hineq
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ C := by
      calc
        (m : ℝ) + 1 = 1 * ((m : ℝ) + 1) := (one_mul _).symm
        _ ≤ (C * ((m : ℝ) + 1)⁻¹) * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_right hineq hpos.le
        _ = C := by field_simp [hpos.ne']
    linarith
  · intro hcont
    have hm_mem : ∀ m : ℕ, lp.single (1 : ℝ≥0∞) m (1 : ℝ) ∈ K := fun m ↦ by
      rw [Metric.mem_closedBall, dist_zero_right,
        lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := (1 : ℝ≥0∞)) (by norm_num) m (1 : ℝ), norm_one]
    have h0_mem : (0 : ℓ¹(ℕ, ℝ)) ∈ K := Metric.mem_closedBall_self zero_le_one
    have h0_img : (0 : ℓ²(ℕ, ℝ)) ∈ ell1ToEll2Diagonal '' K := ⟨0, h0_mem, map_zero _⟩
    have hcont_at : ContinuousWithinAt
        (fun x ↦ ell1SumFunctional (Function.invFunOn ell1ToEll2Diagonal K x))
        (ell1ToEll2Diagonal '' K) 0 := hcont 0 h0_img
    have htend_x : Tendsto
        (fun m : ℕ ↦ ell1ToEll2Diagonal (lp.single (1 : ℝ≥0∞) m (1 : ℝ))) atTop
        (𝓝[ell1ToEll2Diagonal '' K] (0 : ℓ²(ℕ, ℝ))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun m ↦ ⟨lp.single (1 : ℝ≥0∞) m (1 : ℝ), hm_mem m, rfl⟩)
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      rw [eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [dist_zero_right]
      have heq : ell1ToEll2Diagonal (lp.single (1 : ℝ≥0∞) m (1 : ℝ)) =
          lp.single (2 : ℝ≥0∞) m ((m : ℝ) + 1)⁻¹ := by
        ext k
        by_cases hk : k = m
        · subst hk; simp [lp.single_apply]
        · simp [lp.single_apply, hk]
      rw [heq, lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := (2 : ℝ≥0∞)) (by norm_num),
        Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hcast : ((N : ℝ) + 1) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
      calc
        ((m : ℝ) + 1)⁻¹ = 1 / ((m : ℝ) + 1) := (one_div _).symm
        _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hcast
        _ < ε := hN
    have htend_val : Tendsto
        (fun m : ℕ ↦ ell1SumFunctional
          (Function.invFunOn ell1ToEll2Diagonal K
            (ell1ToEll2Diagonal (lp.single (1 : ℝ≥0∞) m (1 : ℝ)))))
        atTop (𝓝 (ell1SumFunctional (Function.invFunOn ell1ToEll2Diagonal K 0))) :=
      hcont_at.tendsto.comp htend_x
    have hconst1 : (fun m : ℕ ↦ (ell1SumFunctional
        (Function.invFunOn ell1ToEll2Diagonal K
          (ell1ToEll2Diagonal (lp.single (1 : ℝ≥0∞) m (1 : ℝ))))) 0) = fun _ ↦ (1 : ℝ) := by
      ext m
      rw [injective_ell1ToEll2Diagonal.injOn.leftInvOn_invFunOn (hm_mem m),
        ell1SumFunctional_apply]
      have hsingle : ⇑(lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞) m (1 : ℝ)) =
          Pi.single m (1 : ℝ) :=
        lp.coeFn_single (E := fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞) m (1 : ℝ)
      rw [hsingle, tsum_pi_single]
    have hzero0 : (ell1SumFunctional (Function.invFunOn ell1ToEll2Diagonal K 0)) 0 = 0 := by
      have heq0 : (0 : ℓ²(ℕ, ℝ)) = ell1ToEll2Diagonal 0 := (map_zero _).symm
      rw [heq0, injective_ell1ToEll2Diagonal.injOn.leftInvOn_invFunOn h0_mem, map_zero]
      rfl
    have hcoord :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousAt.tendsto.comp htend_val
    simp only [Function.comp_def, hconst1, hzero0] at hcoord
    exact one_ne_zero (tendsto_const_nhds_iff.mp hcoord)

/-! ### Repaired Finite-Dimensional Lemmas B.1 and B.2 (`paper.tex`, lines 915–948) -/

/-- Finite-dimensional reverse norm bound: if `Y` is finite-dimensional and `ι : Y →L[ℝ] X` is
injective, then `ι` maps bounded sets to pre-compact sets and admits a reverse norm bound
`‖f‖ ≤ C * ‖ι f‖` on all of `Y` (and hence on every bounded `K`). -/
theorem lemma_compact_embedding_finiteDim
    {Y X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : Y →L[ℝ] X) (hι : Function.Injective ι) {K : Set Y} (hK : Bornology.IsBounded K) :
    IsCompact (closure (ι '' K)) ∧ ∃ C > 0, ∀ f : Y, ‖f‖ ≤ C * ‖ι f‖ := by
  refine ⟨(isCompactOperator_of_locallyCompactSpace_rng ι).isCompact_closure_image_of_bounded hK,
    ?_⟩
  by_cases hY0 : Subsingleton Y
  · refine ⟨1, zero_lt_one, fun f ↦ ?_⟩
    rw [Subsingleton.elim f 0, norm_zero, map_zero, norm_zero, mul_zero]
  · rw [not_subsingleton_iff_nontrivial] at hY0
    have hs_comp : IsCompact (Metric.sphere (0 : Y) 1) := isCompact_sphere (0 : Y) 1
    have hs_ne : (Metric.sphere (0 : Y) 1).Nonempty := by
      obtain ⟨y, hy⟩ := exists_ne (0 : Y)
      refine ⟨(‖y‖)⁻¹ • y, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    obtain ⟨u₀, hu₀, hmin⟩ :=
      hs_comp.exists_isMinOn hs_ne (continuous_norm.comp ι.continuous).continuousOn
    have hpos : 0 < ‖ι u₀‖ := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hu0_zero : u₀ = 0 := hι (h0.trans (map_zero ι).symm)
      rw [Metric.mem_sphere, dist_zero_right, hu0_zero, norm_zero] at hu₀
      norm_num at hu₀
    refine ⟨(‖ι u₀‖)⁻¹, inv_pos.mpr hpos, fun f ↦ ?_⟩
    by_cases hf0 : f = 0
    · simp [hf0]
    · have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      set g : Y := (‖f‖)⁻¹ • f
      have hg : g ∈ Metric.sphere (0 : Y) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hfpos.ne']
      have hle : ‖ι u₀‖ ≤ ‖ι g‖ := hmin hg
      have hscaled : ‖ι u₀‖ ≤ (‖f‖)⁻¹ * ‖ι f‖ := by
        rwa [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at hle
      have h1 : ‖ι u₀‖ * ‖f‖ ≤ ‖ι f‖ := by
        calc
          ‖ι u₀‖ * ‖f‖ ≤ ((‖f‖)⁻¹ * ‖ι f‖) * ‖f‖ :=
              mul_le_mul_of_nonneg_right hscaled hfpos.le
          _ = ‖ι f‖ := by
              rw [mul_comm ((‖f‖)⁻¹) ‖ι f‖, mul_assoc, inv_mul_cancel₀ hfpos.ne', mul_one]
      calc
        ‖f‖ = (‖ι u₀‖)⁻¹ * (‖ι u₀‖ * ‖f‖) := by
              rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
        _ ≤ (‖ι u₀‖)⁻¹ * ‖ι f‖ := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hpos).le

/-- Finite-dimensional Lipschitz evaluation bound: if `Y` is finite-dimensional, `ι : Y →L[ℝ] X`
is injective, and `E : Y →L[ℝ] EuclideanSpace ℝ (Fin n)`, then `‖E f - E g‖ ≤ C * ‖ι f - ι g‖`
for all `f, g : Y`. -/
theorem lemma_cont_linear_map_finiteDim
    {Y X : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ι : Y →L[ℝ] X) (hι : Function.Injective ι) {n : ℕ}
    (E : Y →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ C > 0, ∀ f g : Y, ‖E f - E g‖ ≤ C * ‖ι f - ι g‖ := by
  obtain ⟨_, C₂, hC₂pos, hC₂⟩ :=
    lemma_compact_embedding_finiteDim ι hι
      (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0 : Y) 1))
  set C₁ : ℝ := ‖E‖ + 1
  have hC₁pos : 0 < C₁ := by positivity
  refine ⟨C₁ * C₂, mul_pos hC₁pos hC₂pos, fun f g ↦ ?_⟩
  calc
    ‖E f - E g‖ = ‖E (f - g)‖ := by rw [map_sub]
    _ ≤ ‖E‖ * ‖f - g‖ := E.le_opNorm (f - g)
    _ ≤ C₁ * ‖f - g‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ C₁ * (C₂ * ‖ι (f - g)‖) := mul_le_mul_of_nonneg_left (hC₂ (f - g)) hC₁pos.le
    _ = C₁ * C₂ * ‖ι f - ι g‖ := by rw [map_sub, mul_assoc]

/-! ### Infinite-Dimensional Width-Comparison Bridge via Compact Factorization -/

/-- If `j : Z →L[ℝ] X` is continuous and injective on a set `K_Z` whose closure `closure K_Z` is
compact in `Z`, and `Φ : Z → β` is continuous on `closure K_Z`, then transferring `Φ` to
`j '' K_Z ⊆ X` via `Function.invFunOn j (closure K_Z)` is continuous on `j '' K_Z` in the `X`
topology. -/
theorem continuousOn_image_of_isCompact_closure
    {Z X β : Type*} [TopologicalSpace Z] [TopologicalSpace X] [T2Space X]
    [TopologicalSpace β] [Nonempty Z]
    {j : Z → X} (hj_cont : Continuous j) (hj_inj : Function.Injective j)
    {K_Z : Set Z} (hK_comp : IsCompact (closure K_Z))
    {Φ : Z → β} (hΦ_cont : ContinuousOn Φ (closure K_Z)) :
    ContinuousOn (fun x : X ↦ Φ (Function.invFunOn j (closure K_Z) x)) (j '' K_Z) := by
  have hinv_cont : ContinuousOn (Function.invFunOn j (closure K_Z)) (j '' closure K_Z) :=
    hj_cont.continuousOn.continuousOn_invFunOn_image_of_isCompact hK_comp subset_rfl
      hj_inj.injOn (by simp)
  have hmaps : MapsTo (Function.invFunOn j (closure K_Z)) (j '' closure K_Z) (closure K_Z) := by
    intro x hx
    exact Function.invFunOn_mem hx
  exact (hΦ_cont.comp hinv_cont hmaps).mono (Set.image_mono subset_closure)

/-- Infinite-dimensional width-comparison bridge (`d_n(K)_X ≤ s_n(K)_X`): whenever `K_Z ⊆ Z` has
compact closure in a normed space `Z`, `j : Z →L[ℝ] X` is injective, and `evalZ : Z → Ω → ℝ`
has continuous evaluations on `closure K_Z`, the induced point evaluation
`evalX x ω := evalZ (Function.invFunOn j (closure K_Z) x) ω` is continuous on `j '' K_Z` in `X`
and satisfies `evalX (j u) ω = evalZ u ω` for all `u ∈ K_Z`, giving
`contNonlinearWidth (j '' K_Z) n ≤ samplingNonlinearWidth (j '' K_Z) evalX n`. -/
theorem contNonlinearWidth_le_samplingNonlinearWidth_of_compact_factorization
    {Z X Ω : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Nonempty Ω]
    (j : Z →L[ℝ] X) (hj_inj : Function.Injective j)
    {K_Z : Set Z} (hK_comp : IsCompact (closure K_Z))
    (evalZ : Z → Ω → ℝ) (hevalZ : ∀ ω : Ω, ContinuousOn (fun u : Z ↦ evalZ u ω) (closure K_Z))
    (n : ℕ) :
    let evalX : X → Ω → ℝ := fun x ω ↦ evalZ (Function.invFunOn j (closure K_Z) x) ω
    (∀ u ∈ closure K_Z, ∀ ω : Ω, evalX (j u) ω = evalZ u ω) ∧
      contNonlinearWidth (j '' K_Z) n ≤ samplingNonlinearWidth (j '' K_Z) evalX n := by
  dsimp only
  refine ⟨fun u hu ω ↦ ?_, ?_⟩
  · rw [hj_inj.injOn.leftInvOn_invFunOn hu]
  · have hK_bdd : Bornology.IsBounded (j '' K_Z) :=
      j.lipschitzWith.isBounded_image (hK_comp.isBounded.subset subset_closure)
    refine contNonlinearWidth_le_samplingNonlinearWidth_of_continuousOn hK_bdd (fun ω ↦ ?_) n
    exact continuousOn_image_of_isCompact_closure j.continuous hj_inj hK_comp (hevalZ ω)

end Papers.arxiv_2405_15992

end
