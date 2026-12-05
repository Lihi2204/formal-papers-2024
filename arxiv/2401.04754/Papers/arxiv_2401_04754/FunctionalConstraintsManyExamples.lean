module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alkousa, Fedor Stonyakin, Asmaa
   Abdo, Mohammad Alcheikh, "Optimal Convergence Rate for Mirror Descent Methods with special
   Time-Varying Step Sizes Rules", arXiv:2401.04754, https://arxiv.org/abs/2401.04754. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04754.FunctionalConstraintsMany

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Convex.Strong

/-!
# Adaptive Many-Constraint Mirror Descent: Counterexamples and R² Witness

This module formalizes compiling counterexamples to the unamended adaptive many-constraint
convergence theorem and `m ≥ 1` complexity remark, together with a concrete non-degenerate
Euclidean `ℝ²` non-vacuity witness under standard Lean axioms for `arXiv:2401.04754` ("Optimal
Convergence Rate for Mirror Descent Methods with special Time-Varying Step Sizes Rules").

## Main declarations

- Compiling counterexamples to the unamended adaptive many-constraint theorem and `m ≥ 1`
  complexity remark:
  `theorem_alg4_unamended_counterexample`, `theorem_alg4_unamended_counterexample_strict_lt`,
  `remark_alg4_m_ge_one_unamended_counterexample_horizon`,
  `remark_alg4_m_ge_one_unamended_counterexample_var_norm`.
- Affine functional constraint family and non-degenerate `ℝ²` non-vacuity witness:
  `affineConstraintFamily`, `affineConstraintFamily_def`, `affineConstraintFamily_apply`,
  `convexOn_affineConstraintFamily`, `abs_affineConstraintFamily_sub_le`,
  `mem_subdiffOn_affineConstraintFamily`, `functional_constraints_euclidean_R2_witness`.

## Source correspondence

- `mainFullpaper.tex`:
  - `\label{theorem_alg4}`:
    `theorem_alg4_unamended_counterexample`, `theorem_alg4_unamended_counterexample_strict_lt`.
  - Complexity remark following `\label{theorem_alg4}` (`m ≥ 1` iteration complexity):
    `remark_alg4_m_ge_one_unamended_counterexample_horizon`,
    `remark_alg4_m_ge_one_unamended_counterexample_var_norm`.
  - `\label{functional_const}`, `\label{functional_const_alg4}`:
    `affineConstraintFamily`, `convexOn_affineConstraintFamily`,
    `abs_affineConstraintFamily_sub_le`, `mem_subdiffOn_affineConstraintFamily`,
    `functional_constraints_euclidean_R2_witness`.

## Formalization Notes

See `README.md#formalization-notes` for full details on the points documented by the
counterexamples in this module:
- When `m > -1`, adaptive step sizes `γ_i = √(2σ) / (L_i √i)` need not be non-increasing even along
  a single convex Lipschitz objective with constant `M = 1`, and the unamended stopping rule can
  terminate at `k = 3` (`m = 0`) with `f xHat - f xStar > ε`
  (`theorem_alg4_unamended_counterexample`);
- When the non-productive step set is empty (`J = ∅`), equality `f xHat - f xStar = ε` can occur
  (`theorem_alg4_unamended_counterexample_strict_lt`);
- For `m ≥ 1`, even when `adaptiveGradNorm = M` holds on every iteration so `adaptiveStepSize` is
  strictly decreasing, omitting the factor `((m + 2) ^ 2 / 4)` from the complexity ceiling
  `N = ⌈M ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)⌉` allows `f xHat - f xStar > ε`
  (`remark_alg4_m_ge_one_unamended_counterexample_horizon`);
- For `m ≥ 1`, even under the `((m + 2) ^ 2 / 4)`-scaled horizon ceiling, varying subgradient norms
  `0 < ‖df i‖ ≤ M` can down-weight productive steps with small `‖df i‖` in the averaging weights
  and break step-size monotonicity, allowing `f xHat - f xStar > ε`
  (`remark_alg4_m_ge_one_unamended_counterexample_var_norm`).
-/

@[expose] public section

open Filter Finset Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2401_04754

/-! ### Compiling Counterexamples to Unamended Adaptive Many-Constraint Theorem and Remark -/

section CounterexamplesAlg4

private lemma sqrt_half_eq_half : Real.sqrt (2 * (1 / 8 : ℝ)) = 1 / 2 := by
  rw [show (2 : ℝ) * (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private noncomputable def alg4KinkDf (i : ℕ) : StrongDual ℝ ℝ :=
  if i = 2 then innerSL ℝ (-1 / 1000 : ℝ) else innerSL ℝ (1 : ℝ)

private noncomputable def alg4KinkDg (_ : ℕ) : StrongDual ℝ ℝ := innerSL ℝ (1 : ℝ)

private noncomputable def alg4KinkX (i : ℕ) : ℝ :=
  if i = 2 then -1 / 100 else if i = 4 then 14 / 5 - 4 / Real.sqrt 3 else 14 / 5

private lemma alg4Kink_subdiff :
    let Q : Set ℝ := Set.Icc (-1 / 100 : ℝ) (14 / 5)
    let f : ℝ → ℝ := fun z ↦ max (-(1 / 1000 : ℝ) * z) z
    innerSL ℝ (1 : ℝ) ∈ subdiffOn f Q (14 / 5) ∧
      innerSL ℝ (-1 / 1000 : ℝ) ∈ subdiffOn f Q (-1 / 100) := by
  refine ⟨?_, ?_⟩
  · rw [mem_subdiffOn_iff]; intro y _
    rw [innerSL_apply_apply]
    have hmax : max (-(1 / 1000 : ℝ) * (14 / 5)) (14 / 5) = 14 / 5 := max_eq_right (by norm_num)
    have hinner : ⟪(1 : ℝ), y - 14 / 5⟫_ℝ = y - 14 / 5 := by simp
    rw [hmax, hinner]; linarith [le_max_right (-(1 / 1000 : ℝ) * y) y]
  · rw [mem_subdiffOn_iff]; intro y _
    rw [innerSL_apply_apply]
    have hmax : max (-(1 / 1000 : ℝ) * (-1 / 100)) (-1 / 100) = -(1 / 1000) * (-1 / 100) :=
      max_eq_left (by norm_num)
    have hinner : ⟪(-1 / 1000 : ℝ), y - (-1 / 100)⟫_ℝ = -(1 / 1000 : ℝ) * (y - (-1 / 100)) := by
      simp [RCLike.inner_apply]; ring
    rw [hmax, hinner]; linarith [le_max_left (-(1 / 1000 : ℝ) * y) y]

private lemma alg4Kink_problem_props :
    let Q : Set ℝ := Set.Icc (-1 / 100 : ℝ) (14 / 5)
    let ψ : ℝ → ℝ := fun z ↦ z ^ 2 / 16
    let f : ℝ → ℝ := fun z ↦ max (-(1 / 1000 : ℝ) * z) z
    let g : Fin 1 → ℝ → ℝ := fun _ z ↦ z - 14 / 5
    StrongConvexOn Q (1 / 8) ψ ∧ Differentiable ℝ ψ ∧
      ConvexOn ℝ Q f ∧ (∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ 1 * ‖u - v‖) ∧
      (∀ s : Fin 1, ConvexOn ℝ Q (g s)) ∧
      (∀ s : Fin 1, ∀ u ∈ Q, ∀ v ∈ Q, |g s u - g s v| ≤ 1 * ‖u - v‖) ∧
      (0 : ℝ) ∈ feasibleSet Q g ∧ IsMinOn f (feasibleSet Q g) 0 ∧
      (∀ z ∈ Q, bregmanDivergence ψ 0 z ≤ bregmanDivergence ψ 0 (alg4KinkX 1)) ∧
      bregmanDivergence ψ 0 (alg4KinkX 1) = 49 / 100 := by
  intro Q ψ f g
  have hψ_half : ψ = fun z : ℝ ↦ (1 / 8 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; dsimp only [ψ]; rw [Real.norm_eq_abs, sq_abs]; ring
  have hf_conv : ConvexOn ℝ Q f :=
    (convexOn_affine_Icc (-1 / 100) (14 / 5) (-1 / 1000) 0).congr
      (fun z _ ↦ by ring) |>.sup (convexOn_affine_Icc (-1 / 100) (14 / 5) 1 0 |>.congr
      (fun z _ ↦ by ring))
  have hf_lip : ∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ 1 * ‖u - v‖ := fun u _ v _ ↦ by
    dsimp only [f]
    rw [one_mul, Real.norm_eq_abs]
    have hbound : ∀ a b : ℝ, -(1 / 1000 : ℝ) * a ≤ -(1 / 1000 : ℝ) * b + |a - b| := fun a b ↦ by
      have hsub := abs_le.mp (show |-(1 / 1000 : ℝ) * (a - b)| ≤ |a - b| by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num)]; nlinarith [abs_nonneg (a - b)])
      linarith [hsub.2]
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · simp only [sub_le_iff_le_add, max_le_iff]
      exact ⟨(hbound u v).trans (by linarith [le_max_left (-(1 / 1000 : ℝ) * v) v]),
        by linarith [le_abs_self (u - v), le_max_right (-(1 / 1000 : ℝ) * v) v]⟩
    · simp only [sub_le_iff_le_add, max_le_iff]
      have hsymm : |v - u| = |u - v| := abs_sub_comm v u
      exact ⟨(hsymm ▸ hbound v u).trans (by linarith [le_max_left (-(1 / 1000 : ℝ) * u) u]),
        by linarith [neg_le_abs (u - v), le_max_right (-(1 / 1000 : ℝ) * u) u]⟩
  refine ⟨strongConvexOn_quad_Icc (fun z ↦ by dsimp only [ψ]; ring),
    (differentiable_id.pow 2).div_const 16, hf_conv, hf_lip,
    fun _ ↦ (convexOn_affine_Icc (-1 / 100) (14 / 5) 1 (-14 / 5)).congr
      (fun z _ ↦ by dsimp only [g]; ring),
    fun _ u _ v _ ↦ by
      dsimp only [g]
      simpa only [one_mul, ← sub_eq_add_neg] using
        abs_affine_sub_le (c := 1) (d := -(14 / 5)) (M := 1) (by norm_num) u v,
    ⟨by dsimp only [Q]; norm_num, fun _ ↦ by dsimp only [g]; norm_num⟩,
    fun z _ ↦ by
      change f 0 ≤ f z; dsimp only [f]
      rcases le_or_gt 0 z with hz | hz
      · simp [hz]
      · have h0 : (0 : ℝ) ≤ -(1 / 1000 : ℝ) * z := by nlinarith
        have h00 : max (-(1 / 1000 : ℝ) * 0) (0 : ℝ) = 0 := by norm_num
        rw [h00]; exact h0.trans (le_max_left _ _),
    fun z hz ↦ ?_, ?_⟩
  · rw [bregmanDivergence_quad_eq hψ_half, bregmanDivergence_quad_eq hψ_half]
    dsimp only [Q] at hz; dsimp only [alg4KinkX]; norm_num; nlinarith [hz.1, hz.2]
  · rw [bregmanDivergence_quad_eq hψ_half]; dsimp only [alg4KinkX]; norm_num

private lemma alg4Kink_run_three {ε : ℝ} (hε : 0 ≤ ε) :
    let Q : Set ℝ := Set.Icc (-1 / 100 : ℝ) (14 / 5)
    let ψ : ℝ → ℝ := fun z ↦ z ^ 2 / 16
    let f : ℝ → ℝ := fun z ↦ max (-(1 / 1000 : ℝ) * z) z
    let g : Fin 1 → ℝ → ℝ := fun _ z ↦ z - 14 / 5
    manyProductiveSteps g ε alg4KinkX 3 = Finset.Icc 1 3 ∧
      manyNonproductiveSteps g ε alg4KinkX 3 = ∅ ∧
      ‖alg4KinkDf 1‖ = 1 ∧ ‖alg4KinkDf 2‖ = 1 / 1000 ∧ ‖alg4KinkDf 3‖ = 1 ∧
      IsAdaptiveManyConstrRun Q ψ f g (1 / 8) ε (fun _ ↦ 0) alg4KinkDf alg4KinkDg alg4KinkX 3 ∧
      (∀ i ∈ manyProductiveSteps g ε alg4KinkX 3, ‖alg4KinkDf i‖ ≤ 1) ∧
      (∀ j ∈ manyNonproductiveSteps g ε alg4KinkX 3, ‖alg4KinkDg j‖ ≤ 1) := by
  intro Q ψ f g
  have hψ_half : ψ = fun z : ℝ ↦ (1 / 8 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; dsimp only [ψ]; rw [Real.norm_eq_abs, sq_abs]; ring
  have hdf1_norm : ‖alg4KinkDf 1‖ = 1 := by
    dsimp only [alg4KinkDf]; rw [ite_eq_right (by omega), norm_innerSL_real]; norm_num
  have hdf2_norm : ‖alg4KinkDf 2‖ = 1 / 1000 := by
    dsimp only [alg4KinkDf]; rw [ite_eq_left rfl, norm_innerSL_real]; norm_num
  have hdf3_norm : ‖alg4KinkDf 3‖ = 1 := by
    dsimp only [alg4KinkDf]; rw [ite_eq_right (by omega), norm_innerSL_real]; norm_num
  have hs3_lo : (5 / 3 : ℝ) < Real.sqrt 3 := by
    rw [show (5 / 3 : ℝ) = Real.sqrt ((5 / 3 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_lt : Real.sqrt 2 < (71 / 50 : ℝ) := by
    rw [show (71 / 50 : ℝ) = Real.sqrt ((71 / 50 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx4_mem : alg4KinkX 4 ∈ Q := by
    dsimp only [alg4KinkX, Q]
    rw [ite_eq_right (by omega), ite_eq_left rfl, Set.mem_Icc]
    have h4_le : 4 / Real.sqrt 3 ≤ 12 / 5 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith
    have h4_pos : 0 < 4 / Real.sqrt 3 := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    exact ⟨by linarith, by linarith⟩
  have hI_eq : manyProductiveSteps g ε alg4KinkX 3 = Finset.Icc 1 3 := by
    ext i; rw [mem_manyProductiveSteps_iff]
    refine ⟨And.left, fun hi ↦ ⟨hi, fun _ ↦ ?_⟩⟩
    rw [Finset.mem_Icc] at hi
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;>
      (dsimp only [g, alg4KinkX]; norm_num; linarith)
  have hJ_eq : manyNonproductiveSteps g ε alg4KinkX 3 = ∅ := by
    ext j; rw [mem_manyNonproductiveSteps_iff]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro hj ⟨s, hs⟩
    linarith [(mem_manyProductiveSteps_iff.mp (hI_eq ▸ hj)).2 s]
  obtain ⟨hf_sub1, hf_sub2⟩ := alg4Kink_subdiff
  have hrun : IsAdaptiveManyConstrRun Q ψ f g (1 / 8) ε (fun _ ↦ 0)
      alg4KinkDf alg4KinkDg alg4KinkX 3 := by
    rw [isAdaptiveManyConstrRun_def]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · rw [Finset.mem_Icc] at hi
      rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
      · dsimp only [Q, alg4KinkX]; norm_num
      · dsimp only [Q, alg4KinkX]; norm_num
      · dsimp only [Q, alg4KinkX]; norm_num
      · exact hx4_mem
    · have hiIcc : i ∈ Finset.Icc 1 3 := hI_eq ▸ hi
      rw [Finset.mem_Icc] at hiIcc
      rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
      · have hγ1 : adaptiveStepSize (1 / 8) g ε alg4KinkX alg4KinkDf alg4KinkDg 1 = 1 / 2 := by
          rw [adaptiveStepSize_of_mem_manyProductiveSteps _ alg4KinkDf alg4KinkDg hi, hdf1_norm,
            sqrt_half_eq_half]; norm_num
        refine ⟨hf_sub1, by rw [hdf1_norm]; norm_num, ?_⟩
        rw [hγ1]; change IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ 1) _ _) Q _
        exact isMinOn_bregmanProxObj_quad_Icc (by norm_num) (by norm_num) hψ_half
          (Or.inr (Or.inl ⟨by dsimp only [alg4KinkX]; norm_num,
            by dsimp only [alg4KinkX]; norm_num⟩))
      · have hγ2 : adaptiveStepSize (1 / 8) g ε alg4KinkX alg4KinkDf alg4KinkDg 2 =
            500 / Real.sqrt 2 := by
          rw [adaptiveStepSize_of_mem_manyProductiveSteps _ alg4KinkDf alg4KinkDg hi, hdf2_norm,
            sqrt_half_eq_half]; norm_num; ring
        have hγ2_pos : 0 < (500 / Real.sqrt 2 : ℝ) :=
          div_pos (by norm_num) (Real.sqrt_pos.mpr zero_lt_two)
        have hclamp2 : (14 / 5 : ℝ) ≤
            alg4KinkX 2 - (-1 / 1000 : ℝ) / ((500 / Real.sqrt 2)⁻¹ * (1 / 8)) := by
          have hid : alg4KinkX 2 - (-1 / 1000 : ℝ) / ((500 / Real.sqrt 2)⁻¹ * (1 / 8)) =
              -1 / 100 + 4 / Real.sqrt 2 := by
            dsimp only [alg4KinkX]; rw [ite_eq_left rfl]; field_simp; ring
          have h2_le : (281 / 100 : ℝ) ≤ 4 / Real.sqrt 2 := by
            rw [le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]; nlinarith
          linarith
        refine ⟨hf_sub2, by rw [hdf2_norm]; norm_num, ?_⟩
        rw [hγ2]; change IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ (-1 / 1000)) _ _) Q _
        exact isMinOn_bregmanProxObj_quad_Icc (by norm_num) (inv_pos.mpr hγ2_pos) hψ_half
          (Or.inr (Or.inr ⟨by dsimp only [alg4KinkX]; norm_num, hclamp2⟩))
      · have hγ3 : adaptiveStepSize (1 / 8) g ε alg4KinkX alg4KinkDf alg4KinkDg 3 =
            1 / (2 * Real.sqrt 3) := by
          rw [adaptiveStepSize_of_mem_manyProductiveSteps _ alg4KinkDf alg4KinkDg hi, hdf3_norm,
            sqrt_half_eq_half]
          have hs3_ne : Real.sqrt ((3 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          push_cast; field_simp
        have hγ3_pos : 0 < (1 / (2 * Real.sqrt 3) : ℝ) :=
          div_pos one_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by norm_num)))
        have hu3 : alg4KinkX 4 =
            alg4KinkX 3 - (1 : ℝ) / ((1 / (2 * Real.sqrt 3))⁻¹ * (1 / 8)) := by
          dsimp only [alg4KinkX]
          rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
            ite_eq_right (by omega)]
          field_simp; ring
        refine ⟨hf_sub1, by rw [hdf3_norm]; norm_num, ?_⟩
        rw [hγ3]; change IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ 1) _ _) Q _
        exact isMinOn_bregmanProxObj_quad_Icc (by norm_num) (inv_pos.mpr hγ3_pos) hψ_half
          (Or.inl ⟨hx4_mem, hu3⟩)
    · rw [hJ_eq] at hj; exact False.elim (Finset.notMem_empty j hj)
  refine ⟨hI_eq, hJ_eq, hdf1_norm, hdf2_norm, hdf3_norm, hrun, fun i hi ↦ ?_,
    fun j hj ↦ by rw [hJ_eq] at hj; exact False.elim (Finset.notMem_empty j hj)⟩
  have hiIcc : i ∈ Finset.Icc 1 3 := hI_eq ▸ hi
  rw [Finset.mem_Icc] at hiIcc
  rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;>
    simp [hdf1_norm, hdf2_norm, hdf3_norm]; norm_num

private lemma alg4_ce_k1_not_stop {g : Fin 1 → ℝ → ℝ} {x : ℕ → ℝ} {df dg : ℕ → StrongDual ℝ ℝ}
    (hdf1 : ‖df 1‖ = 1) (h1I : 1 ∈ manyProductiveSteps g (33 / 20) x 1) :
    ¬ adaptiveStoppingCriterion (1 / 8) (49 / 100) 1 (33 / 20) 0 g x df dg 1 := by
  rw [adaptiveStoppingCriterion_def]
  intro hstop
  have hterm1 : (1 : ℝ) ≤ ∑ i ∈ manyProductiveSteps g (33 / 20) x 1,
      (Real.sqrt (i : ℝ)) ^ ((0 : ℝ) - 1) * ‖df i‖ ^ ((0 : ℝ) + 1) := by
    have hnonneg : ∀ i ∈ manyProductiveSteps g (33 / 20) x 1,
        0 ≤ (Real.sqrt (i : ℝ)) ^ ((0 : ℝ) - 1) * ‖df i‖ ^ ((0 : ℝ) + 1) := fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
    simpa [hdf1] using Finset.single_le_sum hnonneg h1I
  have hJ_nn : 0 ≤ ∑ j ∈ manyNonproductiveSteps g (33 / 20) x 1,
      (Real.sqrt (j : ℝ)) ^ ((0 : ℝ) - 1) * ‖dg j‖ ^ ((0 : ℝ) + 1) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hIcc1 : Finset.Icc (1 : ℕ) 1 = ({1} : Finset ℕ) := rfl
  rw [hIcc1, Finset.sum_singleton, Real.rpow_zero, mul_one, sqrt_half_eq_half,
    Nat.cast_one, Real.sqrt_one, mul_one,
    show (0 : ℝ) + 1 = 1 by ring, Real.rpow_one, Real.rpow_neg_one] at hstop
  simp only [zero_sub, zero_add, Real.rpow_one] at hterm1 hJ_nn
  norm_num at hstop; linarith

private lemma alg4_ce_k2_not_stop {g : Fin 1 → ℝ → ℝ} {x : ℕ → ℝ} {df dg : ℕ → StrongDual ℝ ℝ}
    (hdf1 : ‖df 1‖ = 1) (h1I : 1 ∈ manyProductiveSteps g (33 / 20) x 2) :
    ¬ adaptiveStoppingCriterion (1 / 8) (49 / 100) 1 (33 / 20) 0 g x df dg 2 := by
  rw [adaptiveStoppingCriterion_def]
  intro hstop
  have hIcc2 : Finset.Icc (1 : ℕ) 2 = ({1, 2} : Finset ℕ) := by decide
  have hrhs_eq : (33 / 20 : ℝ) * ∑ i ∈ Finset.Icc 1 2,
      (adaptiveGradNorm g (33 / 20) x df dg i * Real.sqrt (i : ℝ) /
        Real.sqrt (2 * (1 / 8 : ℝ))) ^ (0 : ℝ) = 33 / 10 := by
    rw [hIcc2]; norm_num
  have hterm1 : (1 : ℝ) ≤ ∑ i ∈ manyProductiveSteps g (33 / 20) x 2,
      (Real.sqrt (i : ℝ)) ^ ((0 : ℝ) - 1) * ‖df i‖ ^ ((0 : ℝ) + 1) := by
    have hnonneg : ∀ i ∈ manyProductiveSteps g (33 / 20) x 2,
        0 ≤ (Real.sqrt (i : ℝ)) ^ ((0 : ℝ) - 1) * ‖df i‖ ^ ((0 : ℝ) + 1) := fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
    simpa [hdf1] using Finset.single_le_sum hnonneg h1I
  have hJ_nn : 0 ≤ ∑ j ∈ manyNonproductiveSteps g (33 / 20) x 2,
      (Real.sqrt (j : ℝ)) ^ ((0 : ℝ) - 1) * ‖dg j‖ ^ ((0 : ℝ) + 1) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hs2_gt : (130 / 98 : ℝ) < Real.sqrt 2 := by
    rw [show (130 / 98 : ℝ) = Real.sqrt ((130 / 98 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [hrhs_eq, sqrt_half_eq_half, zero_add, Real.rpow_one, one_mul,
    show (Real.sqrt ((2 : ℕ) : ℝ)) / (1 / 2 : ℝ) = 2 * Real.sqrt 2 by push_cast; ring,
    show (1 / 2 : ℝ) ^ (-1 : ℝ) = 2 by norm_num] at hstop
  have hlhs_ge : (49 / 100 : ℝ) * (2 * Real.sqrt 2) + 2 * 1 ≤ 33 / 10 := by nlinarith
  linarith

/-- **Counterexample to unamended adaptive many-constraint theorem (`k = 3`, `m = 0 > -1`)**:
on `Q = Set.Icc (-1 / 100) (14 / 5)` with `ψ(x) = x ^ 2 / 16` (`σ = 1 / 8`),
`f(x) = max (-(1 / 1000) * x) x` (`Mf = 1`), `g 0 x = x - 14 / 5` (`Mg = 1`, `M = 1`), unique
minimizer `xStar = 0`, `x 1 = 14 / 5`, `θ1 = 49 / 100 = V_ψ(0, x 1)`, `ε = 33 / 20`, and `m = 0`:
1. `adaptiveStoppingCriterion` fails at both `k = 1` and `k = 2`;
2. `adaptiveStoppingCriterion` holds at `k = 3` (the exact first stopping iteration); and
3. `adaptiveStepSize` increases from `1 / 2` to `500 / √2` at `i = 2`, causing
   `f (adaptiveManyConstrAvg (1 / 8) g (33 / 20) 0 x df 3) - f 0 = 559 / 300 > 33 / 20 = ε`. -/
theorem theorem_alg4_unamended_counterexample :
    let Q : Set ℝ := Set.Icc (-1 / 100 : ℝ) (14 / 5)
    let ψ : ℝ → ℝ := fun z ↦ z ^ 2 / 16
    let f : ℝ → ℝ := fun z ↦ max (-(1 / 1000 : ℝ) * z) z
    let g : Fin 1 → ℝ → ℝ := fun _ z ↦ z - 14 / 5
    let σ : ℝ := 1 / 8
    let Mf : ℝ := 1
    let Mg : ℝ := 1
    let M : ℝ := max Mf Mg
    let θ1 : ℝ := 49 / 100
    let ε : ℝ := 33 / 20
    let m : ℝ := 0
    let xStar : ℝ := 0
    let k : ℕ := 3
    ∃ (qIdx : ℕ → Fin 1) (df dg : ℕ → StrongDual ℝ ℝ) (x : ℕ → ℝ),
      IsCompact Q ∧ Convex ℝ Q ∧ StrongConvexOn Q σ ψ ∧ Differentiable ℝ ψ ∧
      ConvexOn ℝ Q f ∧ (∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ Mf * ‖u - v‖) ∧
      (∀ s : Fin 1, ConvexOn ℝ Q (g s)) ∧
      (∀ s : Fin 1, ∀ u ∈ Q, ∀ v ∈ Q, |g s u - g s v| ≤ Mg * ‖u - v‖) ∧
      xStar ∈ feasibleSet Q g ∧ IsMinOn f (feasibleSet Q g) xStar ∧
      IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x k ∧
      (∀ i ∈ manyProductiveSteps g ε x k, ‖df i‖ ≤ Mf) ∧
      (∀ j ∈ manyNonproductiveSteps g ε x k, ‖dg j‖ ≤ Mg) ∧
      (∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1)) ∧
      bregmanDivergence ψ xStar (x 1) ≤ θ1 ∧
      ¬ adaptiveStoppingCriterion σ θ1 M ε m g x df dg 1 ∧
      ¬ adaptiveStoppingCriterion σ θ1 M ε m g x df dg 2 ∧
      adaptiveStoppingCriterion σ θ1 M ε m g x df dg k ∧
      f (adaptiveManyConstrAvg σ g ε m x df k) - f xStar = 559 / 300 ∧
      ε < f (adaptiveManyConstrAvg σ g ε m x df k) - f xStar := by
  intro Q ψ f g σ Mf Mg M θ1 ε m xStar k
  obtain ⟨hψ_sc, hψ_diff, hf_conv, hf_lip, hg_conv, hg_lip, hxStar_feas, hxStar_min,
    hbreg_dom, hbreg_eq⟩ := alg4Kink_problem_props
  obtain ⟨hI_eq, hJ_eq, hdf1_norm, hdf2_norm, hdf3_norm, hrun, hdf_le, hdg_le⟩ :=
    alg4Kink_run_three (ε := ε) (by norm_num)
  have hM_eq : M = 1 := by dsimp only [M, Mf, Mg]; norm_num
  have havg_eq : adaptiveManyConstrAvg σ g ε m alg4KinkX alg4KinkDf k = 559 / 300 := by
    dsimp only [m]
    rw [adaptiveManyConstrAvg_zero, hI_eq]
    have hIcc3 : Finset.Icc (1 : ℕ) 3 = ({1, 2, 3} : Finset ℕ) := by decide
    rw [hIcc3]
    simp only [Finset.card_insert_of_notMem (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.card_insert_of_notMem (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
      Finset.card_singleton, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
      smul_eq_mul]
    dsimp only [alg4KinkX]; norm_num
  have hgap_eq : f (adaptiveManyConstrAvg σ g ε m alg4KinkX alg4KinkDf k) - f xStar = 559 / 300 :=
    by rw [havg_eq]; dsimp only [f, xStar]; norm_num
  have h1I_1 : 1 ∈ manyProductiveSteps g (33 / 20) alg4KinkX 1 :=
    mem_manyProductiveSteps_iff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩,
      fun _ ↦ by dsimp only [g, alg4KinkX]; norm_num⟩
  have h1I_2 : 1 ∈ manyProductiveSteps g (33 / 20) alg4KinkX 2 :=
    mem_manyProductiveSteps_iff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩,
      fun _ ↦ by dsimp only [g, alg4KinkX]; norm_num⟩
  refine ⟨fun _ ↦ 0, alg4KinkDf, alg4KinkDg, alg4KinkX, isCompact_Icc, convex_Icc _ _,
    hψ_sc, hψ_diff, hf_conv, hf_lip, hg_conv, hg_lip, hxStar_feas, hxStar_min, hrun,
    hdf_le, hdg_le, hbreg_dom, hbreg_eq.le,
    by simpa only [σ, θ1, M, ε, m, hM_eq] using alg4_ce_k1_not_stop hdf1_norm h1I_1,
    by simpa only [σ, θ1, M, ε, m, hM_eq] using alg4_ce_k2_not_stop hdf1_norm h1I_2,
    ?_, hgap_eq, by rw [hgap_eq]; dsimp only [ε]; norm_num⟩
  rw [adaptiveStoppingCriterion_def, hI_eq, hJ_eq]
  have hIcc3 : Finset.Icc (1 : ℕ) 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc3]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
    Finset.sum_empty, add_zero, hdf1_norm, hdf2_norm, hdf3_norm, hM_eq]
  dsimp only [m, k, σ, θ1, ε]
  rw [sqrt_half_eq_half]
  simp only [zero_add, Real.rpow_one, Real.rpow_zero, mul_one, one_mul, zero_sub,
    Real.rpow_neg_one, Nat.cast_one, Real.sqrt_one, inv_one]
  rw [show (1 / 2 : ℝ)⁻¹ = (2 : ℝ) by norm_num,
    show (Real.sqrt ((3 : ℕ) : ℝ)) / (1 / 2 : ℝ) = 2 * Real.sqrt 3 by push_cast; ring]
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hs3_lo : (5 / 3 : ℝ) < Real.sqrt 3 := by
    rw [show (5 / 3 : ℝ) = Real.sqrt ((5 / 3 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3_hi : Real.sqrt 3 < (7 / 4 : ℝ) := by
    rw [show (7 / 4 : ℝ) = Real.sqrt ((7 / 4 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hinv_s2 : (Real.sqrt 2)⁻¹ * (1 / 1000 : ℝ) ≤ 1 / 1000 := by
    nlinarith [inv_le_one_of_one_le₀ hs2_gt1.le]
  have hinv_s3 : (Real.sqrt 3)⁻¹ ≤ 3 / 5 := by
    rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith
  push_cast
  nlinarith

/-- **Counterexample to strict `< ε` at `m = -1`, `k = 1` when `J = ∅`**:
on `Q = Set.Icc 0 1` with `ψ(x) = x ^ 2` (`σ = 2`), `f(x) = x` (`Mf = 1`), `g 0 x = x - 1`
(`Mg = 1`, `M = 1`), `xStar = 0`, `x 1 = 1`, `θ1 = 1`, `ε = 1`, `m = -1`, and `k = 1`,
`adaptiveStoppingCriterion` holds with exact equality `2 = 2`, yet `f xHat - f xStar = 1 = ε`. -/
theorem theorem_alg4_unamended_counterexample_strict_lt :
    let Q : Set ℝ := Set.Icc (0 : ℝ) 1
    let ψ : ℝ → ℝ := fun z ↦ z ^ 2
    let f : ℝ → ℝ := fun z ↦ z
    let g : Fin 1 → ℝ → ℝ := fun _ z ↦ z - 1
    let σ : ℝ := 2
    let Mf : ℝ := 1
    let Mg : ℝ := 1
    let M : ℝ := max Mf Mg
    let θ1 : ℝ := 1
    let ε : ℝ := 1
    let m : ℝ := -1
    let xStar : ℝ := 0
    let k : ℕ := 1
    ∃ (qIdx : ℕ → Fin 1) (df dg : ℕ → StrongDual ℝ ℝ) (x : ℕ → ℝ),
      IsCompact Q ∧ Convex ℝ Q ∧ StrongConvexOn Q σ ψ ∧ Differentiable ℝ ψ ∧
      ConvexOn ℝ Q f ∧ (∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ Mf * ‖u - v‖) ∧
      (∀ s : Fin 1, ConvexOn ℝ Q (g s)) ∧
      (∀ s : Fin 1, ∀ u ∈ Q, ∀ v ∈ Q, |g s u - g s v| ≤ Mg * ‖u - v‖) ∧
      xStar ∈ feasibleSet Q g ∧ IsMinOn f (feasibleSet Q g) xStar ∧
      IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x k ∧
      (∀ i ∈ manyProductiveSteps g ε x k, ‖df i‖ ≤ Mf) ∧
      (∀ j ∈ manyNonproductiveSteps g ε x k, ‖dg j‖ ≤ Mg) ∧
      (∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar (x 1)) ∧
      bregmanDivergence ψ xStar (x 1) ≤ θ1 ∧
      manyNonproductiveSteps g ε x k = ∅ ∧
      adaptiveStoppingCriterion σ θ1 M ε m g x df dg k ∧
      f (adaptiveManyConstrAvg σ g ε m x df k) - f xStar = ε := by
  intro Q ψ f g σ Mf Mg M θ1 ε m xStar k
  let qIdx : ℕ → Fin 1 := fun _ ↦ 0
  let df : ℕ → StrongDual ℝ ℝ := fun _ ↦ innerSL ℝ (1 : ℝ)
  let dg : ℕ → StrongDual ℝ ℝ := fun _ ↦ innerSL ℝ (1 : ℝ)
  let x : ℕ → ℝ := fun i ↦ if i = 2 then 0 else 1
  have hM_eq : M = 1 := by dsimp only [M, Mf, Mg]; norm_num
  have hψ_half : ψ = fun z : ℝ ↦ σ * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; dsimp only [ψ, σ]; rw [Real.norm_eq_abs, sq_abs]; ring
  have hd_norm : ∀ i, ‖df i‖ = 1 := fun _ ↦ by
    dsimp only [df]; rw [norm_innerSL_real]; norm_num
  have hI_eq : manyProductiveSteps g ε x k = ({1} : Finset ℕ) := by
    ext i; rw [mem_manyProductiveSteps_iff]
    constructor
    · rintro ⟨hi, -⟩; rw [Finset.mem_Icc] at hi; dsimp only [k] at hi; simp [show i = 1 by omega]
    · intro hi; rw [Finset.mem_singleton.mp hi]
      exact ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, fun _ ↦ by dsimp only [g, ε, x]; norm_num⟩
  have hJ_eq : manyNonproductiveSteps g ε x k = ∅ := by
    ext j; rw [mem_manyNonproductiveSteps_iff]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro hj ⟨_, hs⟩
    have hj1 : j = 1 := by rw [Finset.mem_Icc] at hj; dsimp only [k] at hj; omega
    subst hj1; dsimp only [g, ε, x] at hs; norm_num at hs
  have h2σ_sqrt : Real.sqrt (2 * σ) = 2 := by
    dsimp only [σ]; rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrun : IsAdaptiveManyConstrRun Q ψ f g σ ε qIdx df dg x k := by
    rw [isAdaptiveManyConstrRun_def]
    refine ⟨fun i _ ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only [Q, x]; split_ifs <;> constructor <;> norm_num
    · have hi1 : i = 1 := Finset.mem_singleton.mp (hI_eq ▸ hi)
      have h1_mem : 1 ∈ manyProductiveSteps g ε x k := hi1 ▸ hi
      have hγ1 : adaptiveStepSize σ g ε x df dg 1 = 2 := by
        rw [adaptiveStepSize_of_mem_manyProductiveSteps σ df dg h1_mem, hd_norm 1, h2σ_sqrt]
        norm_num
      rw [hi1]
      refine ⟨?_, by rw [hd_norm 1]; norm_num, ?_⟩
      · simpa only [one_mul, add_zero] using innerSL_mem_subdiffOn_affine Q 1 0 (x 1)
      · rw [hγ1]
        exact isMinOn_bregmanProxObj_quad_Icc (by dsimp only [σ]; norm_num) (by norm_num)
          hψ_half (Or.inl ⟨by dsimp only [x]; norm_num, by dsimp only [x, σ]; norm_num⟩)
    · rw [hJ_eq] at hj; exact False.elim (Finset.notMem_empty j hj)
  refine ⟨qIdx, df, dg, x, isCompact_Icc, convex_Icc 0 1,
    strongConvexOn_quad_Icc (fun z ↦ by dsimp only [ψ, σ]; ring),
    differentiable_id.pow 2,
    by simpa [f] using convexOn_affine_Icc 0 1 1 0,
    fun u _ v _ ↦ by
      dsimp only [f, Mf]
      simpa only [one_mul, add_zero] using
        abs_affine_sub_le (c := 1) (d := 0) (M := 1) (by norm_num) u v,
    fun _ ↦ (convexOn_affine_Icc 0 1 1 (-1)).congr (fun z _ ↦ by dsimp only [g]; ring),
    fun _ u _ v _ ↦ by
      dsimp only [g, Mg]
      simpa only [one_mul, ← sub_eq_add_neg] using
        abs_affine_sub_le (c := 1) (d := -1) (M := 1) (by norm_num) u v,
    ⟨by dsimp only [Q, xStar]; norm_num, fun _ ↦ by dsimp only [g, xStar]; norm_num⟩,
    fun z ⟨hz, _⟩ ↦ by change f 0 ≤ f z; dsimp only [f]; exact hz.1,
    hrun, fun i _ ↦ (hd_norm i).le,
    fun j hj ↦ by rw [hJ_eq] at hj; exact False.elim (Finset.notMem_empty j hj),
    fun z hz ↦ ?_, ?_, hJ_eq, ?_, ?_⟩
  · rw [bregmanDivergence_quad_eq hψ_half, bregmanDivergence_quad_eq hψ_half]
    dsimp only [Q, σ, xStar] at hz ⊢; rw [show x 1 = 1 from rfl]; nlinarith [hz.1, hz.2]
  · rw [bregmanDivergence_quad_eq hψ_half]; dsimp only [σ, xStar, x, θ1]; norm_num
  · rw [adaptiveStoppingCriterion_def, hI_eq, hJ_eq]
    have hIcc1 : Finset.Icc (1 : ℕ) 1 = ({1} : Finset ℕ) := rfl
    rw [hIcc1]
    simp only [Finset.sum_singleton, Finset.sum_empty, add_zero, hd_norm 1]
    have h1I : 1 ∈ manyProductiveSteps g ε x k := by rw [hI_eq]; simp
    rw [adaptiveGradNorm_of_mem_manyProductiveSteps df dg h1I, hd_norm 1, h2σ_sqrt]
    dsimp only [m, k, θ1, ε, σ, M, hM_eq]; norm_num
  · have havg_eq : adaptiveManyConstrAvg σ g ε m x df k = 1 := by
      rw [adaptiveManyConstrAvg_def, hI_eq, weightedAvg_def]
      dsimp only [m]
      simp only [Finset.sum_singleton, hd_norm, Nat.cast_one, Real.sqrt_one, mul_one,
        h2σ_sqrt, neg_neg, Real.rpow_one, smul_eq_mul]
      dsimp only [x]; norm_num
    rw [havg_eq]; dsimp only [f, xStar, ε]; norm_num

private noncomputable def alg4AbsDf (i : ℕ) : StrongDual ℝ ℝ :=
  if i = 2 then innerSL ℝ (-1 : ℝ) else innerSL ℝ (1 : ℝ)

private noncomputable def alg4AbsDg (_ : ℕ) : StrongDual ℝ ℝ := innerSL ℝ (1 : ℝ)

private noncomputable def alg4AbsX (i : ℕ) : ℝ :=
  if i = 2 then -1 else if i = 4 then 1 - 4 / Real.sqrt 6 else 1

private lemma alg4Abs_subdiff (Q : Set ℝ) :
    innerSL ℝ (1 : ℝ) ∈ subdiffOn (fun z : ℝ ↦ |z|) Q 1 ∧
      innerSL ℝ (-1 : ℝ) ∈ subdiffOn (fun z : ℝ ↦ |z|) Q (-1) := by
  refine ⟨?_, ?_⟩ <;> rw [mem_subdiffOn_iff] <;> intro y _ <;> rw [innerSL_apply_apply]
  · have hinner : ⟪(1 : ℝ), y - 1⟫_ℝ = y - 1 := by simp
    rw [hinner, abs_one]; linarith [le_abs_self y]
  · have hinner : ⟪(-1 : ℝ), y - (-1)⟫_ℝ = -y - 1 := by simp [RCLike.inner_apply]; ring
    rw [hinner, abs_neg, abs_one]; linarith [neg_le_abs y]

private lemma alg4Abs_run_three :
    let Q : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ψ : ℝ → ℝ := fun z ↦ (1 / 8 : ℝ) * z ^ 2
    let f : ℝ → ℝ := fun z ↦ |z|
    let g : Fin 1 → ℝ → ℝ := fun _ z ↦ |z| - 1
    let σ : ℝ := 1 / 4
    let ε : ℝ := 19 / 20
    manyProductiveSteps g ε alg4AbsX 3 = Finset.Icc 1 3 ∧
      manyNonproductiveSteps g ε alg4AbsX 3 = ∅ ∧
      (∀ i : ℕ, ‖alg4AbsDf i‖ = 1) ∧
      (∀ i ∈ Finset.Icc 1 3, adaptiveGradNorm g ε alg4AbsX alg4AbsDf alg4AbsDg i = 1) ∧
      (∀ i₁ ∈ Finset.Icc 1 3, ∀ i₂ ∈ Finset.Icc 1 3, i₁ < i₂ →
        adaptiveStepSize σ g ε alg4AbsX alg4AbsDf alg4AbsDg i₂ <
          adaptiveStepSize σ g ε alg4AbsX alg4AbsDf alg4AbsDg i₁) ∧
      IsAdaptiveManyConstrRun Q ψ f g σ ε (fun _ ↦ 0) alg4AbsDf alg4AbsDg alg4AbsX 3 := by
  intro Q ψ f g σ ε
  have hψ_half : ψ = fun z : ℝ ↦ σ * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; dsimp only [ψ, σ]; rw [Real.norm_eq_abs, sq_abs]; ring
  have hd_norm : ∀ i : ℕ, ‖alg4AbsDf i‖ = 1 := fun i ↦ by
    dsimp only [alg4AbsDf]; split_ifs <;> rw [norm_innerSL_real] <;> norm_num
  have hs6_gt2 : (2 : ℝ) < Real.sqrt 6 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx4_mem : alg4AbsX 4 ∈ Q := by
    dsimp only [alg4AbsX, Q]
    rw [ite_eq_right (by omega), ite_eq_left rfl, Set.mem_Icc]
    have h4_le : 4 / Real.sqrt 6 ≤ 2 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith
    have h4_pos : 0 < 4 / Real.sqrt 6 := div_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    exact ⟨by linarith, by linarith⟩
  have hI_eq : manyProductiveSteps g ε alg4AbsX 3 = Finset.Icc 1 3 := by
    ext i; rw [mem_manyProductiveSteps_iff]
    refine ⟨And.left, fun hi ↦ ⟨hi, fun _ ↦ ?_⟩⟩
    rw [Finset.mem_Icc] at hi
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl <;>
      (dsimp only [g, ε, alg4AbsX]; norm_num)
  have hJ_eq : manyNonproductiveSteps g ε alg4AbsX 3 = ∅ := by
    ext j; rw [mem_manyNonproductiveSteps_iff]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro hj ⟨s, hs⟩
    linarith [(mem_manyProductiveSteps_iff.mp (hI_eq ▸ hj)).2 s]
  have hL_eq : ∀ i ∈ Finset.Icc 1 3,
      adaptiveGradNorm g ε alg4AbsX alg4AbsDf alg4AbsDg i = 1 := fun i hi ↦ by
    rw [adaptiveGradNorm_of_mem_manyProductiveSteps alg4AbsDf alg4AbsDg (hI_eq ▸ hi), hd_norm i]
  have hγ_strict : ∀ i₁ ∈ Finset.Icc 1 3, ∀ i₂ ∈ Finset.Icc 1 3, i₁ < i₂ →
      adaptiveStepSize σ g ε alg4AbsX alg4AbsDf alg4AbsDg i₂ <
        adaptiveStepSize σ g ε alg4AbsX alg4AbsDf alg4AbsDg i₁ := fun i₁ hi₁ i₂ hi₂ hlt ↦ by
    rw [adaptiveStepSize_def, adaptiveStepSize_def, hL_eq i₁ hi₁, hL_eq i₂ hi₂, one_mul, one_mul]
    have hi₁_pos : (0 : ℝ) < (i₁ : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hi₁).1
    exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr (by dsimp only [σ]; norm_num))
      (Real.sqrt_pos.mpr hi₁_pos) (Real.sqrt_lt_sqrt hi₁_pos.le (Nat.cast_lt.mpr hlt))
  obtain ⟨hf_sub1, hf_sub2⟩ := alg4Abs_subdiff Q
  refine ⟨hI_eq, hJ_eq, hd_norm, hL_eq, hγ_strict, ?_⟩
  rw [isAdaptiveManyConstrRun_def]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [Finset.mem_Icc] at hi
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl
    · dsimp only [Q, alg4AbsX]; norm_num
    · dsimp only [Q, alg4AbsX]; norm_num
    · dsimp only [Q, alg4AbsX]; norm_num
    · exact hx4_mem
  · have hiIcc : i ∈ Finset.Icc 1 3 := hI_eq ▸ hi
    rw [Finset.mem_Icc] at hiIcc
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
    · have hγ1 : adaptiveStepSize σ g ε alg4AbsX alg4AbsDf alg4AbsDg 1 = (Real.sqrt 2)⁻¹ := by
        rw [adaptiveStepSize_of_mem_manyProductiveSteps σ alg4AbsDf alg4AbsDg hi, hd_norm 1,
          Nat.cast_one, Real.sqrt_one, mul_one, div_one]
        dsimp only [σ]; rw [show (2 : ℝ) * (1 / 4 : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv]
      have hclamp1 : alg4AbsX 1 - (1 : ℝ) / (Real.sqrt 2 * σ) ≤ -1 := by
        have hs2_le : Real.sqrt 2 ≤ 2 := by
          rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        have h1 : alg4AbsX 1 - (1 : ℝ) / (Real.sqrt 2 * σ) = 1 - 4 / Real.sqrt 2 := by
          rw [show alg4AbsX 1 = 1 from rfl]; dsimp only [σ]; field_simp
        have h2 : (2 : ℝ) ≤ 4 / Real.sqrt 2 := by
          rw [le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]; linarith
        linarith
      refine ⟨hf_sub1, by rw [hd_norm 1]; norm_num, ?_⟩
      rw [hγ1, inv_inv]
      exact isMinOn_bregmanProxObj_quad_Icc (by dsimp only [σ]; norm_num)
        (Real.sqrt_pos.mpr zero_lt_two) hψ_half
        (Or.inr (Or.inl ⟨by dsimp only [alg4AbsX]; norm_num, hclamp1⟩))
    · have hγ2 : adaptiveStepSize σ g ε alg4AbsX alg4AbsDf alg4AbsDg 2 = 1 / 2 := by
        rw [adaptiveStepSize_of_mem_manyProductiveSteps σ alg4AbsDf alg4AbsDg hi, hd_norm 2,
          one_mul, Nat.cast_ofNat]
        dsimp only [σ]
        rw [show (2 : ℝ) * (1 / 4 : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv, div_eq_mul_inv,
          ← mul_inv, Real.mul_self_sqrt zero_le_two]
        norm_num
      refine ⟨hf_sub2, by rw [hd_norm 2]; norm_num, ?_⟩
      rw [hγ2]; change IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ (-1)) _ _) Q _
      exact isMinOn_bregmanProxObj_quad_Icc (by dsimp only [σ]; norm_num) (by norm_num) hψ_half
        (Or.inl ⟨by dsimp only [alg4AbsX]; norm_num, by dsimp only [alg4AbsX, σ]; norm_num⟩)
    · have hγ3 : adaptiveStepSize σ g ε alg4AbsX alg4AbsDf alg4AbsDg 3 = (Real.sqrt 6)⁻¹ := by
        rw [adaptiveStepSize_of_mem_manyProductiveSteps σ alg4AbsDf alg4AbsDg hi, hd_norm 3,
          one_mul, Nat.cast_ofNat]
        dsimp only [σ]
        rw [show (2 : ℝ) * (1 / 4 : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv, div_eq_mul_inv,
          ← mul_inv, ← Real.sqrt_mul zero_le_two 3, show (2 : ℝ) * 3 = 6 by norm_num]
      have hu3 : alg4AbsX 4 = alg4AbsX 3 - (1 : ℝ) / (Real.sqrt 6 * σ) := by
        dsimp only [alg4AbsX, σ]
        rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega),
          ite_eq_right (by omega)]
        have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp
      refine ⟨hf_sub1, by rw [hd_norm 3]; norm_num, ?_⟩
      rw [hγ3, inv_inv]; change IsMinOn (Optimization.bregmanProxObj ψ (innerSL ℝ 1) _ _) Q _
      exact isMinOn_bregmanProxObj_quad_Icc (by dsimp only [σ]; norm_num)
        (Real.sqrt_pos.mpr (by norm_num)) hψ_half (Or.inl ⟨hx4_mem, hu3⟩)
  · rw [hJ_eq] at hj; exact False.elim (Finset.notMem_empty j hj)

/-- **Counterexample to unamended `m ≥ 1` adaptive many-constraint ceiling without `((m+2)^2/4)`**:
on `Q = Set.Icc (-1) 1` with `ψ(z) = (1 / 8) * z ^ 2` (`σ = 1 / 4`), `f(z) = |z|` (`Mf = 1`),
`g 0 z = |z| - 1` (`Mg = 1`, `M = 1`), constrained minimizer `xStar = 0`, `x 1 = 1`
(`θ1 = 1 / 8 = V_ψ(0, x 1)`), `ε = 19 / 20`, and `m = 20`, even when
`adaptiveGradNorm g ε x df dg i = M` holds on every iteration so `adaptiveStepSize` is strictly
decreasing, the unamended ceiling equals `N = ⌈M ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)⌉ = 3`, yet
`f (adaptiveManyConstrAvg (1 / 4) g (19 / 20) 20 x df 3) - f 0 = 29013 / 30037 > 19 / 20 = ε`. -/
theorem remark_alg4_m_ge_one_unamended_counterexample_horizon :
    let Q : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ψ : ℝ → ℝ := fun z ↦ (1 / 8 : ℝ) * z ^ 2
    let f : ℝ → ℝ := fun z ↦ |z|
    let g : Fin 1 → ℝ → ℝ := fun _ z ↦ |z| - 1
    let M : ℝ := max (1 : ℝ) 1
    let N : ℕ := Nat.ceil (M ^ 2 * (1 + (1 / 8 : ℝ)) ^ 2 / (2 * (1 / 4 : ℝ) * (19 / 20 : ℝ) ^ 2))
    ∃ (qIdx : ℕ → Fin 1) (df dg : ℕ → StrongDual ℝ ℝ) (x : ℕ → ℝ),
      (1 : ℝ) ≤ 20 ∧ N = 3 ∧
      IsCompact Q ∧ Convex ℝ Q ∧ StrongConvexOn Q (1 / 4) ψ ∧ Differentiable ℝ ψ ∧
      ConvexOn ℝ Q f ∧ (∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ 1 * ‖u - v‖) ∧
      (∀ s : Fin 1, ConvexOn ℝ Q (g s)) ∧
      (∀ s : Fin 1, ∀ u ∈ Q, ∀ v ∈ Q, |g s u - g s v| ≤ 1 * ‖u - v‖) ∧
      (0 : ℝ) ∈ feasibleSet Q g ∧ IsMinOn f (feasibleSet Q g) 0 ∧
      IsAdaptiveManyConstrRun Q ψ f g (1 / 4) (19 / 20) qIdx df dg x N ∧
      (∀ i ∈ manyProductiveSteps g (19 / 20) x N, ‖df i‖ ≤ 1) ∧
      (∀ j ∈ manyNonproductiveSteps g (19 / 20) x N, ‖dg j‖ ≤ 1) ∧
      (∀ i ∈ Finset.Icc 1 N, adaptiveGradNorm g (19 / 20) x df dg i = M) ∧
      (∀ i₁ ∈ Finset.Icc 1 N, ∀ i₂ ∈ Finset.Icc 1 N, i₁ < i₂ →
        adaptiveStepSize (1 / 4) g (19 / 20) x df dg i₂ <
          adaptiveStepSize (1 / 4) g (19 / 20) x df dg i₁) ∧
      (∀ z ∈ Q, bregmanDivergence ψ 0 z ≤ bregmanDivergence ψ 0 (x 1)) ∧
      bregmanDivergence ψ 0 (x 1) ≤ 1 / 8 ∧
      manyProductiveSteps g (19 / 20) x N = Finset.Icc 1 N ∧
      f (adaptiveManyConstrAvg (1 / 4) g (19 / 20) 20 x df N) - f 0 = 29013 / 30037 ∧
      (19 / 20 : ℝ) < f (adaptiveManyConstrAvg (1 / 4) g (19 / 20) 20 x df N) - f 0 := by
  intro Q ψ f g M N
  let σ : ℝ := 1 / 4
  let ε : ℝ := 19 / 20
  let m : ℝ := 20
  have hM_eq : M = 1 := by dsimp only [M]; norm_num
  have hN_eq : N = 3 := by
    dsimp only [N]; rw [hM_eq]
    rw [show (1 : ℝ) ^ 2 * (1 + 1 / 8) ^ 2 / (2 * (1 / 4) * (19 / 20) ^ 2) = 2025 / 722 by
      norm_num]
    exact (Nat.ceil_eq_iff (by omega)).mpr ⟨by norm_num, by norm_num⟩
  have hψ_half : ψ = fun z : ℝ ↦ σ * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; dsimp only [ψ, σ]; rw [Real.norm_eq_abs, sq_abs]; ring
  obtain ⟨hI_eq, hJ_eq, hd_norm, hL_eq, hγ_strict, hrun⟩ := alg4Abs_run_three
  have hsqrt_pow20 : ∀ k : ℕ, (Real.sqrt (k : ℝ)) ^ (20 : ℝ) = (k : ℝ) ^ 10 := fun k ↦ by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show 20 = 2 * 10 by omega, pow_mul, Real.sq_sqrt (Nat.cast_nonneg k)]
  have havg_eq : adaptiveManyConstrAvg σ g ε m alg4AbsX alg4AbsDf 3 = 29013 / 30037 := by
    rw [adaptiveManyConstrAvg_def, hI_eq]
    have hcan : (fun i : ℕ ↦ (Real.sqrt (2 * σ) / (‖alg4AbsDf i‖ * Real.sqrt (i : ℝ))) ^ (-m)) =
        fun i : ℕ ↦ (canonicalStepSize σ 1 i) ^ (-m) := by
      ext i; rw [hd_norm i, canonicalStepSize_def]
    rw [hcan, weightedAvg_canonicalStepSize_rpow (by dsimp only [σ]; norm_num) zero_lt_one
      (fun i hi ↦ (Finset.mem_Icc.mp hi).1), weightedAvg_def]
    have hIcc3 : Finset.Icc (1 : ℕ) 3 = ({1, 2, 3} : Finset ℕ) := by decide
    rw [hIcc3]; dsimp only [m]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
      hsqrt_pow20, smul_eq_mul]
    dsimp only [alg4AbsX]; norm_num
  have hgap_eq : f (adaptiveManyConstrAvg σ g ε m alg4AbsX alg4AbsDf N) - f 0 = 29013 / 30037 := by
    rw [hN_eq, havg_eq]; dsimp only [f]; norm_num
  refine ⟨fun _ ↦ 0, alg4AbsDf, alg4AbsDg, alg4AbsX, by norm_num, hN_eq,
    isCompact_Icc, convex_Icc (-1) 1,
    strongConvexOn_quad_Icc (fun z ↦ by dsimp only [ψ]; ring),
    (differentiable_id.pow 2).const_mul (1 / 8),
    by simpa only [add_zero] using convexOn_abs_add_const_Icc (-1) 1 0,
    fun u _ v _ ↦ by simpa only [add_zero] using abs_abs_add_const_sub_le 0 u v,
    fun _ ↦ by simpa only [← sub_eq_add_neg] using convexOn_abs_add_const_Icc (-1) 1 (-1),
    fun _ u _ v _ ↦ by simpa only [← sub_eq_add_neg] using abs_abs_add_const_sub_le (-1) u v,
    ⟨by dsimp only [Q]; norm_num, fun _ ↦ by dsimp only [g]; norm_num⟩,
    fun z _ ↦ by change f 0 ≤ f z; dsimp only [f]; simp,
    by rwa [hN_eq],
    fun i _ ↦ (hd_norm i).le,
    fun j hj ↦ by rw [hN_eq, hJ_eq] at hj; exact False.elim (Finset.notMem_empty j hj),
    fun i hi ↦ by rw [hM_eq]; exact hL_eq i (by rwa [← hN_eq]),
    fun i₁ hi₁ i₂ hi₂ hlt ↦ hγ_strict i₁ (by rwa [← hN_eq]) i₂ (by rwa [← hN_eq]) hlt,
    fun z hz ↦ ?_, ?_, by rw [hN_eq, hI_eq], hgap_eq, by rw [hgap_eq]; norm_num⟩
  · rw [bregmanDivergence_quad_eq hψ_half, bregmanDivergence_quad_eq hψ_half]
    dsimp only [Q, σ] at hz ⊢; rw [show alg4AbsX 1 = 1 from rfl]; nlinarith [hz.1, hz.2]
  · rw [bregmanDivergence_quad_eq hψ_half]; dsimp only [σ, alg4AbsX]; norm_num

/-- **Counterexample to unamended `m ≥ 1` adaptive many-constraint complexity under varying
subgradient norms (even with the `((m + 2) ^ 2 / 4)` horizon factor)**:
on `Q = Set.Icc (-1 / 100) (14 / 5)` with `ψ(z) = z ^ 2 / 16` (`σ = 1 / 8`),
`f(z) = max (-(1 / 1000) * z) z` (`Mf = 1`), `g 0 z = z - 14 / 5` (`Mg = 1`, `M = 1`), `xStar = 0`,
`x 1 = 14 / 5`, `θ1 = 49 / 100 = V_ψ(0, x 1)`, `m = 1`, and `ε = 27 / 10`, the `((m + 2) ^ 2 / 4)`
ceiling equals `N = ⌈((1 + 2) ^ 2 / 4) * (M ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2))⌉ = 3`
(`22201 / 8100 ∈ (2, 3]`), yet varying subgradient norms `‖df 1‖ = 1`, `‖df 2‖ = 1 / 1000`,
`‖df 3‖ = 1` yield `f (adaptiveManyConstrAvg (1 / 8) g (27 / 10) 1 x df 3) - f 0 > 27 / 10 = ε`. -/
theorem remark_alg4_m_ge_one_unamended_counterexample_var_norm :
    let Q : Set ℝ := Set.Icc (-1 / 100 : ℝ) (14 / 5)
    let ψ : ℝ → ℝ := fun z ↦ z ^ 2 / 16
    let f : ℝ → ℝ := fun z ↦ max (-(1 / 1000 : ℝ) * z) z
    let g : Fin 1 → ℝ → ℝ := fun _ z ↦ z - 14 / 5
    let M : ℝ := max (1 : ℝ) 1
    let N : ℕ := Nat.ceil ((((1 : ℝ) + 2) ^ 2 / 4) *
      (M ^ 2 * (1 + (49 / 100 : ℝ)) ^ 2 / (2 * (1 / 8 : ℝ) * (27 / 10 : ℝ) ^ 2)))
    ∃ (qIdx : ℕ → Fin 1) (df dg : ℕ → StrongDual ℝ ℝ) (x : ℕ → ℝ),
      (1 : ℝ) ≤ 1 ∧ N = 3 ∧
      M ^ 2 * (1 + (49 / 100 : ℝ)) ^ 2 / (2 * (1 / 8 : ℝ) * (27 / 10 : ℝ) ^ 2) ≤ (N : ℝ) ∧
      (((1 : ℝ) + 2) ^ 2 / 4) *
        (M ^ 2 * (1 + (49 / 100 : ℝ)) ^ 2 / (2 * (1 / 8 : ℝ) * (27 / 10 : ℝ) ^ 2)) ≤ (N : ℝ) ∧
      IsCompact Q ∧ Convex ℝ Q ∧ StrongConvexOn Q (1 / 8) ψ ∧ Differentiable ℝ ψ ∧
      ConvexOn ℝ Q f ∧ (∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ 1 * ‖u - v‖) ∧
      (∀ s : Fin 1, ConvexOn ℝ Q (g s)) ∧
      (∀ s : Fin 1, ∀ u ∈ Q, ∀ v ∈ Q, |g s u - g s v| ≤ 1 * ‖u - v‖) ∧
      (0 : ℝ) ∈ feasibleSet Q g ∧ IsMinOn f (feasibleSet Q g) 0 ∧
      IsAdaptiveManyConstrRun Q ψ f g (1 / 8) (27 / 10) qIdx df dg x N ∧
      (∀ i ∈ manyProductiveSteps g (27 / 10) x N, ‖df i‖ ≤ 1) ∧
      (∀ j ∈ manyNonproductiveSteps g (27 / 10) x N, ‖dg j‖ ≤ 1) ∧
      (∀ z ∈ Q, bregmanDivergence ψ 0 z ≤ bregmanDivergence ψ 0 (x 1)) ∧
      bregmanDivergence ψ 0 (x 1) ≤ 49 / 100 ∧
      manyProductiveSteps g (27 / 10) x N = Finset.Icc 1 N ∧
      (27 / 10 : ℝ) < f (adaptiveManyConstrAvg (1 / 8) g (27 / 10) 1 x df N) - f 0 := by
  intro Q ψ f g M N
  let σ : ℝ := 1 / 8
  let ε : ℝ := 27 / 10
  let m : ℝ := 1
  have hM_eq : M = 1 := by dsimp only [M]; norm_num
  have hval : (((1 : ℝ) + 2) ^ 2 / 4) *
      (M ^ 2 * (1 + (49 / 100 : ℝ)) ^ 2 / (2 * (1 / 8 : ℝ) * (27 / 10 : ℝ) ^ 2)) =
      22201 / 8100 := by rw [hM_eq]; norm_num
  have hN_eq : N = 3 := by
    dsimp only [N]; rw [hval]
    exact (Nat.ceil_eq_iff (by omega)).mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨hψ_sc, hψ_diff, hf_conv, hf_lip, hg_conv, hg_lip, hxStar_feas, hxStar_min,
    hbreg_dom, hbreg_eq⟩ := alg4Kink_problem_props
  obtain ⟨hI_eq, _, hdf1_norm, hdf2_norm, hdf3_norm, hrun, hdf_le, hdg_le⟩ :=
    alg4Kink_run_three (ε := ε) (by norm_num)
  refine ⟨fun _ ↦ 0, alg4KinkDf, alg4KinkDg, alg4KinkX, le_rfl, hN_eq,
    by rw [hM_eq, hN_eq]; norm_num,
    by rw [hval, hN_eq]; norm_num,
    isCompact_Icc, convex_Icc _ _, hψ_sc, hψ_diff, hf_conv, hf_lip, hg_conv, hg_lip,
    hxStar_feas, hxStar_min, by rwa [hN_eq], by rwa [hN_eq], by rwa [hN_eq],
    hbreg_dom, hbreg_eq.le, by rw [hN_eq, hI_eq], ?_⟩
  change ε < f (adaptiveManyConstrAvg σ g ε m alg4KinkX alg4KinkDf N) - f 0
  rw [hN_eq, adaptiveManyConstrAvg_def, hI_eq, weightedAvg_def]
  have hIcc3 : Finset.Icc (1 : ℕ) 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [hIcc3]
  dsimp only [m]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
    Real.rpow_neg_one, inv_div, hdf1_norm, hdf2_norm, hdf3_norm, smul_eq_mul,
    Nat.cast_one, Real.sqrt_one, mul_one, one_mul]
  dsimp only [σ]
  rw [sqrt_half_eq_half]
  dsimp only [alg4KinkX]
  simp only [ite_eq_right (by omega : (1 : ℕ) ≠ 2), ite_eq_right (by omega : (1 : ℕ) ≠ 4),
    ite_eq_right (by omega : (3 : ℕ) ≠ 2), ite_eq_right (by omega : (3 : ℕ) ≠ 4)]
  push_cast
  have hs2_lt2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs3_gt : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set W : ℝ := 1 / (1 / 2) + (1 / 1000 * Real.sqrt 2 / (1 / 2) + Real.sqrt 3 / (1 / 2))
  set S : ℝ := 1 / (1 / 2) * (14 / 5) +
      (1 / 1000 * Real.sqrt 2 / (1 / 2) * (-1 / 100) + Real.sqrt 3 / (1 / 2) * (14 / 5))
  have hW_pos : 0 < W := by dsimp only [W]; positivity
  have hxHat_gt : (27 / 10 : ℝ) < W⁻¹ * S := by
    rw [lt_inv_mul_iff₀ hW_pos]; dsimp only [W, S]; nlinarith
  have hxHat_pos : 0 < W⁻¹ * S := by linarith
  dsimp only [f, ε]
  rw [max_eq_right (by linarith : -(1 / 1000 : ℝ) * (W⁻¹ * S) ≤ W⁻¹ * S)]
  norm_num; exact hxHat_gt

end CounterexamplesAlg4

/-! ### Affine Functional Constraints Benchmark and Euclidean `ℝ²` Non-Vacuity Witness -/

section AffineConstraintsAndWitness

/-- Finite family of affine functional inequality constraints
`g i x = ⟪α i, x⟫_ℝ - β i` on a real inner product space `H`. -/
def affineConstraintFamily {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : ℕ} (α : Fin p → H) (β : Fin p → ℝ) (i : Fin p) (x : H) : ℝ :=
  ⟪α i, x⟫_ℝ - β i

theorem affineConstraintFamily_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : ℕ} (α : Fin p → H) (β : Fin p → ℝ) (i : Fin p) (x : H) :
    affineConstraintFamily α β i x = ⟪α i, x⟫_ℝ - β i := rfl

@[simp, grind =]
theorem affineConstraintFamily_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {p : ℕ} (α : Fin p → H) (β : Fin p → ℝ) (i : Fin p) (x : H) :
    affineConstraintFamily α β i x = ⟪α i, x⟫_ℝ - β i := rfl

/-- Each component `affineConstraintFamily α β i` is convex on any convex set `Q`. -/
theorem convexOn_affineConstraintFamily {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {Q : Set H} (hQ : Convex ℝ Q) {p : ℕ} (α : Fin p → H)
    (β : Fin p → ℝ) (i : Fin p) :
    ConvexOn ℝ Q (affineConstraintFamily α β i) := by
  refine ⟨hQ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [affineConstraintFamily_def, smul_eq_mul, inner_add_right, inner_smul_right]
  have hid : a * ⟪α i, x⟫_ℝ + b * ⟪α i, y⟫_ℝ - β i =
      a * (⟪α i, x⟫_ℝ - β i) + b * (⟪α i, y⟫_ℝ - β i) := by
    calc
      a * ⟪α i, x⟫_ℝ + b * ⟪α i, y⟫_ℝ - β i
          = a * ⟪α i, x⟫_ℝ + b * ⟪α i, y⟫_ℝ - (a + b) * β i := by rw [hab, one_mul]
      _ = a * (⟪α i, x⟫_ℝ - β i) + b * (⟪α i, y⟫_ℝ - β i) := by ring
  exact hid.le

/-- Global `‖α i‖`-Lipschitz continuity of `affineConstraintFamily α β i`. -/
theorem abs_affineConstraintFamily_sub_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p : ℕ} (α : Fin p → H) (β : Fin p → ℝ) (i : Fin p) (x y : H) :
    |affineConstraintFamily α β i x - affineConstraintFamily α β i y| ≤ ‖α i‖ * ‖x - y‖ := by
  rw [affineConstraintFamily_def, affineConstraintFamily_def,
    show (⟪α i, x⟫_ℝ - β i) - (⟪α i, y⟫_ℝ - β i) = ⟪α i, x - y⟫_ℝ by rw [inner_sub_right]; ring]
  exact abs_real_inner_le_norm (α i) (x - y)

/-- Explicit constrained subgradient
`innerSL ℝ (α i) ∈ subdiffOn (affineConstraintFamily α β i) Q x`. -/
theorem mem_subdiffOn_affineConstraintFamily {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p : ℕ} (α : Fin p → H) (β : Fin p → ℝ) (i : Fin p)
    (Q : Set H) (x : H) :
    innerSL ℝ (α i) ∈ subdiffOn (affineConstraintFamily α β i) Q x := by
  rw [mem_subdiffOn_iff]
  intro y _
  rw [affineConstraintFamily_def, affineConstraintFamily_def, innerSL_apply_apply, inner_sub_right]
  linarith

private lemma euclidean_R2_orthant_geometry :
    let Q := euclideanUnitBall 2
    let α : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    let β : Fin 2 → ℝ := fun _ ↦ 0
    let g := affineConstraintFamily α β
    let A : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • α 0 + (2 : ℝ) • α 1
    let f := bestApproxObj A
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x1 := antipodalBoundaryPoint xStar
    LinearIndependent ℝ α ∧
      (∀ s : Fin 2, ‖α s‖ = 1) ∧
      xStar ∈ feasibleSet Q g ∧
      (-(1 / 2 : ℝ) • α 0) ∈ feasibleSet Q g ∧
      (-(1 / 2 : ℝ) • α 1) ∈ feasibleSet Q g ∧
      IsMinOn f (feasibleSet Q g) xStar ∧
      ∀ s : Fin 2, 0 < g s x1 := by
  intro Q α β g A f xStar x1
  have hα0_norm : ‖α 0‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have hα1_norm : ‖α 1‖ = 1 := EuclideanSpace.orthonormal_single.1 1
  have hα_ortho : ⟪α 0, α 1⟫_ℝ = 0 := by
    simpa [α] using EuclideanSpace.orthonormal_single.2 (by decide : (0 : Fin 2) ≠ 1)
  have hα_li : LinearIndependent ℝ α := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hdot := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪α i, v⟫_ℝ) hc
    simp only [Fin.sum_univ_two, inner_add_right, inner_smul_right, inner_zero_right] at hdot
    fin_cases i
    · change c 0 * ⟪α 0, α 0⟫_ℝ + c 1 * ⟪α 0, α 1⟫_ℝ = 0 at hdot
      rw [real_inner_self_eq_norm_sq, hα0_norm, hα_ortho] at hdot; dsimp; linarith
    · change c 0 * ⟪α 1, α 0⟫_ℝ + c 1 * ⟪α 1, α 1⟫_ℝ = 0 at hdot
      rw [real_inner_self_eq_norm_sq, hα1_norm, real_inner_comm, hα_ortho] at hdot; dsimp; linarith
  have hα0_0 : (α 0) 0 = 1 := by simp [α]
  have hα0_1 : (α 0) 1 = 0 := by simp [α]
  have hα1_0 : (α 1) 0 = 0 := by simp [α]
  have hα1_1 : (α 1) 1 = 1 := by simp [α]
  have hg0_eq : ∀ z : EuclideanSpace ℝ (Fin 2), g 0 z = z 0 := fun z ↦ by
    dsimp only [g, β]
    rw [affineConstraintFamily_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp [hα0_0, hα0_1]
  have hg1_eq : ∀ z : EuclideanSpace ℝ (Fin 2), g 1 z = z 1 := fun z ↦ by
    dsimp only [g, β]
    rw [affineConstraintFamily_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp [hα1_0, hα1_1]
  have hA0 : A 0 = 2 := by dsimp only [A]; simp [hα0_0, hα1_0]
  have hA1 : A 1 = 2 := by dsimp only [A]; simp [hα0_1, hα1_1]
  have hmin : IsMinOn f (feasibleSet Q g) xStar := fun z hz ↦ by
    change bestApproxObj A 0 ≤ bestApproxObj A z
    rw [bestApproxObj_def, bestApproxObj_def, zero_sub, norm_neg]
    have hle : ∀ s : Fin 2, g s z ≤ 0 := (mem_feasibleSet_iff.mp hz).2
    have hz0 : z 0 ≤ 0 := by simpa [hg0_eq] using hle 0
    have hz1 : z 1 ≤ 0 := by simpa [hg1_eq] using hle 1
    have hsq : ‖A‖ ^ 2 ≤ ‖z - A‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hA0, hA1]; nlinarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hx1_eq : x1 = uniformUnitVec 2 := by
    dsimp only [x1]; rw [antipodalBoundaryPoint_def, ite_eq_left rfl]
  refine ⟨hα_li, fun s ↦ by fin_cases s <;> assumption,
    ⟨zero_mem_euclideanUnitBall 2, fun s ↦ by fin_cases s <;> simp [hg0_eq, hg1_eq, xStar]⟩,
    ⟨?_, fun s ↦ by fin_cases s <;> simp [hg0_eq, hg1_eq, hα0_0, hα0_1]⟩,
    ⟨?_, fun s ↦ by fin_cases s <;> simp [hg0_eq, hg1_eq, hα1_0, hα1_1]⟩,
    hmin, fun s ↦ by rw [hx1_eq]; fin_cases s <;> simp [hg0_eq, hg1_eq, uniformUnitVec_def]⟩
  · rw [mem_euclideanUnitBall_iff, norm_smul, Real.norm_of_nonpos (by norm_num), hα0_norm]; norm_num
  · rw [mem_euclideanUnitBall_iff, norm_smul, Real.norm_of_nonpos (by norm_num), hα1_norm]; norm_num

/-- **Non-degenerate intended-domain witness in `EuclideanSpace ℝ (Fin 2)`**:
taking `Q = euclideanUnitBall 2`, `ψ = euclideanProx 2` (`σ = 1`), two linearly independent
orthogonal affine constraints `α 0 = EuclideanSpace.single 0 1`, `α 1 = EuclideanSpace.single 1 1`,
`β = 0` (`feasibleSet Q g` is the third quadrant of the unit disk), and distance objective
`f = bestApproxObj ((2 : ℝ) • α 0 + (2 : ℝ) • α 1)`:
1. `α` is linearly independent and `feasibleSet Q g` contains a non-degenerate triangle of points
   (`0`, `-(1 / 2) • α 0`, `-(1 / 2) • α 1`);
2. `xStar = 0` uniquely minimizes `f` on `feasibleSet Q g` (with active constraints and value
   `2 * √2`, strictly above the unconstrained unit-ball minimum `2 * √2 - 1`);
3. `x1 = antipodalBoundaryPoint xStar` (`= uniformUnitVec 2`) belongs to `Q`, strictly violates
   both constraints (`0 < g 0 x1` and `0 < g 1 x1`), satisfies initial Bregman domination on `Q` and
   `bregmanDivergence ψ xStar x1 ≤ 2`;
4. for any `0 < ε` and canonical `γ = canonicalStepSize 1 1`, sufficiently large `N` jointly
   satisfies `IsFuncConstrMirrorRun`, `(productiveSteps (maxConstraint g) ε x N).Nonempty`,
   and the full `theorem_alg3_le` bound for `funcConstrMirrorRun`; and
5. for any `0 ≤ ε` and `k : ℕ`, `adaptiveManyConstrRun_isEpsSolution_or_run` applies to
   `adaptiveManyConstrRun Q ψ f g 1 1 1 ε x1`. -/
theorem functional_constraints_euclidean_R2_witness :
    let Q := euclideanUnitBall 2
    let ψ := euclideanProx 2
    let α : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
    let β : Fin 2 → ℝ := fun _ ↦ 0
    let g := affineConstraintFamily α β
    let A : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • α 0 + (2 : ℝ) • α 1
    let f := bestApproxObj A
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x1 := antipodalBoundaryPoint xStar
    LinearIndependent ℝ α ∧
      xStar ∈ feasibleSet Q g ∧
      (-(1 / 2 : ℝ) • α 0) ∈ feasibleSet Q g ∧
      (-(1 / 2 : ℝ) • α 1) ∈ feasibleSet Q g ∧
      IsMinOn f (feasibleSet Q g) xStar ∧
      x1 ∈ Q ∧ (∀ s : Fin 2, 0 < g s x1) ∧
      (∀ z ∈ Q, bregmanDivergence ψ xStar z ≤ bregmanDivergence ψ xStar x1) ∧
      bregmanDivergence ψ xStar x1 ≤ 2 ∧
      (∀ ε : ℝ, 0 < ε → ∀ m : ℝ, -1 ≤ m →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
          let γ := canonicalStepSize 1 1
          let x := funcConstrMirrorRun Q ψ f (maxConstraint g) 1 1 ε γ γ x1
          let df := fun i ↦ chooseSubgrad f Q 1 (x i)
          let dg := fun i ↦ chooseSubgrad (maxConstraint g) Q 1 (x i)
          IsFuncConstrMirrorRun Q ψ f (maxConstraint g) ε γ γ df dg x N ∧
          (productiveSteps (maxConstraint g) ε x N).Nonempty ∧
          funcConstrAvg (maxConstraint g) ε γ m x N ∈ Q ∧
          maxConstraint g (funcConstrAvg (maxConstraint g) ε γ m x N) ≤ ε ∧
          f (funcConstrAvg (maxConstraint g) ε γ m x N) - f xStar ≤
            (∑ i ∈ productiveSteps (maxConstraint g) ε x N, (γ i) ^ (-m))⁻¹ *
              ((combinedStepSize (maxConstraint g) ε x γ γ N) ^ (-(m + 1)) *
                  bregmanDivergence ψ xStar (x 1) +
                (2 * 1)⁻¹ * (∑ i ∈ productiveSteps (maxConstraint g) ε x N,
                  (γ i) ^ (-(m - 1)) * ‖df i‖ ^ 2) +
                (2 * 1)⁻¹ * (∑ j ∈ nonproductiveSteps (maxConstraint g) ε x N,
                  (γ j) ^ (-(m - 1)) * ‖dg j‖ ^ 2) -
                ε * (∑ j ∈ nonproductiveSteps (maxConstraint g) ε x N, (γ j) ^ (-m)))) ∧
      (∀ ε : ℝ, 0 ≤ ε → ∀ k : ℕ,
        let xA := adaptiveManyConstrRun Q ψ f g 1 1 1 ε x1
        let qIdx := fun i ↦ adaptiveManyConstrQIdx g ε (xA i)
        let dfA := fun i ↦ chooseSubgrad f Q 1 (xA i)
        let dgA := fun j ↦ chooseSubgrad (g (qIdx j)) Q 1 (xA j)
        (∃ i ∈ manyProductiveSteps g ε xA k,
            f (xA i) ≤ f xStar ∧ ∀ s : Fin 2, g s (xA i) ≤ ε) ∨
          (IsAdaptiveManyConstrRun Q ψ f g 1 ε qIdx dfA dgA xA k ∧
            (∀ i : ℕ, ‖dfA i‖ ≤ 1) ∧ (∀ j : ℕ, ‖dgA j‖ ≤ 1))) := by
  intro Q ψ α β g A f xStar x1
  obtain ⟨hα_li, hα_norm, hxStar_feas, hp0_feas, hp1_feas, hmin, hx1_viol⟩ :=
    euclidean_R2_orthant_geometry
  have hx1_mem : x1 ∈ Q := antipodalBoundaryPoint_mem_euclideanUnitBall (by norm_num) xStar
  obtain ⟨hbreg_dom, hbreg_two⟩ :=
    bregmanDivergence_le_antipodalBoundaryPoint (by norm_num : 1 ≤ 2) (zero_mem_euclideanUnitBall 2)
  have hg_conv : ∀ s : Fin 2, ConvexOn ℝ Q (g s) := fun s ↦
    convexOn_affineConstraintFamily (convex_euclideanUnitBall 2) α β s
  have hg_lip : ∀ s : Fin 2, ∀ u ∈ Q, ∀ v ∈ Q, |g s u - g s v| ≤ 1 * ‖u - v‖ := fun s u _ v _ ↦
    (abs_affineConstraintFamily_sub_le α β s u v).trans_eq (by rw [hα_norm s])
  have hgmax_conv : ConvexOn ℝ Q (maxConstraint g) := maxConstraint_convexOn hg_conv
  have hgmax_lip : ∀ u ∈ Q, ∀ v ∈ Q, |maxConstraint g u - maxConstraint g v| ≤ 1 * ‖u - v‖ := by
    have hmax1 : Finset.univ.sup' Finset.univ_nonempty (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 := by simp
    simpa only [hmax1] using maxConstraint_lipschitz (Mg := fun _ ↦ 1) hg_lip
  have hf_conv : ConvexOn ℝ Q f := convexOn_bestApproxObj (convex_euclideanUnitBall 2) A
  have hf_lip : ∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ 1 * ‖u - v‖ := fun u _ v _ ↦
    abs_bestApproxObj_sub_le A u v
  have hQ_comp : IsCompact Q := isCompact_euclideanUnitBall 2
  have hψ_sc : StrongConvexOn Q 1 ψ := strongConvexOn_euclideanProx (convex_euclideanUnitBall 2)
  have hψ_cont : ContinuousOn ψ Q := (continuous_euclideanProx 2).continuousOn
  have hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z := fun z _ ↦ differentiable_euclideanProx 2 z
  have hxStar_maxg : maxConstraint g xStar ≤ 0 :=
    (feasibleSet_eq_maxConstraint_le_zero Q g xStar).mp hxStar_feas |>.2
  refine ⟨hα_li, hxStar_feas, hp0_feas, hp1_feas, hmin, hx1_mem, hx1_viol, hbreg_dom, hbreg_two,
    fun ε hε m hm ↦ ?_, fun ε hε k ↦ ?_⟩
  · obtain ⟨N₀, hN₀, hthresh⟩ :=
      exists_N_threshold_productive zero_lt_one zero_lt_one zero_lt_two hε hm
    refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
    set γ := canonicalStepSize 1 1
    set x := funcConstrMirrorRun Q ψ f (maxConstraint g) 1 1 ε γ γ x1
    have hrun := funcConstrMirrorRun_isFuncConstrMirrorRun (g := maxConstraint g) (Mf := 1)
      (Mg := 1) (ε := ε) (γf := γ) (γg := γ) hQ_comp hψ_cont hf_conv zero_le_one hf_lip
      hgmax_conv zero_le_one hgmax_lip hx1_mem N
    have hI_ne := productiveSteps_nonempty_of_threshold (M := 1) (θ := 2) (m := m)
      (hN₀.trans hN) hψ_sc zero_lt_one hψ_diff (zero_mem_euclideanUnitBall 2) hxStar_maxg
      zero_lt_one le_rfl hrun (fun k _ ↦ norm_chooseSubgrad_le _ Q zero_le_one _) hm
      (fun z hz ↦ (hbreg_dom z hz).trans hbreg_two) (hthresh N hN)
    have hγ_pos : ∀ i ∈ Finset.Icc 1 N, 0 < combinedStepSize (maxConstraint g) ε x γ γ i :=
      fun i hi ↦ by
        rw [combinedStepSize_def]; split_ifs <;>
          exact canonicalStepSize_pos zero_lt_one zero_lt_one (Finset.mem_Icc.mp hi).1
    have hγ_anti : ∀ i₁ ∈ Finset.Icc 1 N, ∀ i₂ ∈ Finset.Icc 1 N, i₁ ≤ i₂ →
        combinedStepSize (maxConstraint g) ε x γ γ i₂ ≤
          combinedStepSize (maxConstraint g) ε x γ γ i₁ := fun i₁ hi₁ _ _ hle ↦ by
      rw [combinedStepSize_def, combinedStepSize_def]
      split_ifs <;> exact canonicalStepSize_anti 1 zero_lt_one (Finset.mem_Icc.mp hi₁).1 hle
    obtain ⟨hxHat_Q, hg_xHat, hf_bound⟩ := theorem_alg3_le (hN₀.trans hN) hψ_sc zero_lt_one
      hψ_diff hf_conv hgmax_conv (zero_mem_euclideanUnitBall 2) hxStar_maxg hrun hm hγ_pos
      hγ_anti (fun z hz ↦ by dsimp only [ψ, xStar, x]; exact hbreg_dom z hz) hI_ne
    exact ⟨hrun, hI_ne, hxHat_Q, hg_xHat, hf_bound⟩
  · exact adaptiveManyConstrRun_isEpsSolution_or_run hQ_comp hψ_cont hf_conv zero_le_one hf_lip
      hg_conv zero_le_one hg_lip hε hx1_mem hxStar_feas k

end AffineConstraintsAndWitness

end Papers.arxiv_2401_04754
