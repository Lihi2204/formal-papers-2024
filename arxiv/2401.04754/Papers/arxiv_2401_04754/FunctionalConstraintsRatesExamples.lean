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

public import Papers.arxiv_2401_04754.FunctionalConstraintsCore

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Convex.Strong

/-!
# Functionally Constrained Mirror Descent: Genuine-Carrier Counterexamples

This module formalizes compiling counterexamples on genuine compact convex intervals with strongly
convex quadratic Bregman potentials for functionally constrained mirror descent in Lean with
standard axioms for `arXiv:2401.04754` ("Optimal Convergence Rate for Mirror Descent Methods with
special Time-Varying Step Sizes Rules"), complementing the repaired theorems and convergence-rate
guarantees in `Papers.arxiv_2401_04754.FunctionalConstraintsCore` and
`Papers.arxiv_2401_04754.FunctionalConstraintsRates`.

## Main declarations

- Genuine-carrier counterexamples on compact convex intervals with strongly convex quadratic
  potentials:
  `theorem_alg3_unamended_counterexample_m_pos`,
  `theorem_alg3_unamended_counterexample_strict_lt`,
  `theorem_alg3_unamended_counterexample_I_empty`,
  `corollary_alg3_m_ge_one_unamended_counterexample`,
  `remark_alg3_m_neg_one_unamended_counterexample`.

## Source correspondence

- `mainFullpaper.tex`:
  - `\label{theorem_alg3}`, `\label{eq_nnnn}`:
    `theorem_alg3_unamended_counterexample_m_pos`,
    `theorem_alg3_unamended_counterexample_strict_lt`,
    `theorem_alg3_unamended_counterexample_I_empty`.
  - `\label{steps_rulse_alg3}`, `\label{iter_bound_alg3}` (`m ≥ 1` complexity corollary):
    `corollary_alg3_m_ge_one_unamended_counterexample`.
  - `\label{steps_rulse_alg3}` (`m = -1` sub-optimal convergence rate remark):
    `remark_alg3_m_neg_one_unamended_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for full details on the five subtleties documented by the
counterexamples in this module:
- In `\label{theorem_alg3}`, when `m > -1` and `γ_k^f ≠ γ_k^g`, the
  realized combined step-size sequence `γ_k` need not be non-increasing even if `γ_k^f` and `γ_k^g`
  are individually non-increasing (`theorem_alg3_unamended_counterexample_m_pos`);
- When `J = ∅` (all iterations are productive), equality can occur in `\label{main_ineq_alg3}`
  (`theorem_alg3_unamended_counterexample_strict_lt`);
- At `N = 1`, `ε ≤ M / √(2 * σ)` and the reverse of `\label{eq_nnnn}` do not by themselves force
  `I ≠ ∅` (`theorem_alg3_unamended_counterexample_I_empty`);
- In `\label{iter_bound_alg3}` (`m ≥ 1`), omitting the integral factor `(m + 2)^2 / 4` allows
  `f xHat - f xStar > ε` at the unamended ceiling horizon
  (`corollary_alg3_m_ge_one_unamended_counterexample`);
- In the `m = -1` convergence-rate remark following `\label{steps_rulse_alg3}`, when the productive
  index set `I` occurs near the end of the horizon `N` rather than as an initial prefix, the
  closed-form `M * (θ_1 + 1 + log N) / (√σ * √|I|)` bound can fail strictly
  (`remark_alg3_m_neg_one_unamended_counterexample`).
-/

@[expose] public section

open Filter Finset Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2401_04754

/-! ### Genuine-Carrier Counterexamples on Compact Convex Intervals -/

section Counterexamples

private lemma innerSL_one_mem_subdiffOn_abs_add_const {Q : Set ℝ} {d x : ℝ} (hx : 0 ≤ x) :
    innerSL ℝ (1 : ℝ) ∈ subdiffOn (fun z : ℝ ↦ |z| + d) Q x := by
  rw [mem_subdiffOn_iff]
  intro y _
  rw [abs_of_nonneg hx, innerSL_apply_apply]
  have hinner : ⟪(1 : ℝ), y - x⟫_ℝ = y - x := by simp
  rw [hinner]; linarith [le_abs_self y]

private lemma innerSL_neg_one_mem_subdiffOn_abs_add_const {Q : Set ℝ} {d x : ℝ} (hx : x ≤ 0) :
    innerSL ℝ (-1 : ℝ) ∈ subdiffOn (fun z : ℝ ↦ |z| + d) Q x := by
  rw [mem_subdiffOn_iff]
  intro y _
  rw [abs_of_nonpos hx, innerSL_apply_apply]
  have hinner : ⟪(-1 : ℝ), y - x⟫_ℝ = -(y - x) := by simp
  rw [hinner]; linarith [neg_le_abs y]

private lemma convexOn_max {Q : Set ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ConvexOn ℝ Q f₁) (hf₂ : ConvexOn ℝ Q f₂) :
    ConvexOn ℝ Q (fun z : ℝ ↦ max (f₁ z) (f₂ z)) := by
  refine ⟨hf₁.1, fun x hx y hy a b ha hb hab ↦ max_le ?_ ?_⟩
  · exact (hf₁.2 hx hy ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
  · exact (hf₂.2 hx hy ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))

private lemma abs_max_sub_max_le {a₁ a₂ b₁ b₂ C : ℝ}
    (h₁ : |a₁ - b₁| ≤ C) (h₂ : |a₂ - b₂| ≤ C) :
    |max a₁ a₂ - max b₁ b₂| ≤ C := by
  rw [abs_sub_le_iff]
  obtain ⟨h₁a, h₁b⟩ := abs_sub_le_iff.mp h₁
  obtain ⟨h₂a, h₂b⟩ := abs_sub_le_iff.mp h₂
  refine ⟨sub_le_iff_le_add.mpr (max_le ?_ ?_), sub_le_iff_le_add.mpr (max_le ?_ ?_)⟩
  · linarith [le_max_left b₁ b₂]
  · linarith [le_max_right b₁ b₂]
  · linarith [le_max_left a₁ a₂]
  · linarith [le_max_right a₁ a₂]

private lemma mem_subdiffOn_max_left {Q : Set ℝ} {f₁ f₂ : ℝ → ℝ} {x : ℝ} {d : StrongDual ℝ ℝ}
    (hdom : f₂ x ≤ f₁ x) (hd : d ∈ subdiffOn f₁ Q x) :
    d ∈ subdiffOn (fun z : ℝ ↦ max (f₁ z) (f₂ z)) Q x := by
  rw [mem_subdiffOn_iff] at hd ⊢
  intro y hy
  rw [max_eq_left hdom]
  linarith [hd y hy, le_max_left (f₁ y) (f₂ y)]

private lemma mem_subdiffOn_max_right {Q : Set ℝ} {f₁ f₂ : ℝ → ℝ} {x : ℝ} {d : StrongDual ℝ ℝ}
    (hdom : f₁ x ≤ f₂ x) (hd : d ∈ subdiffOn f₂ Q x) :
    d ∈ subdiffOn (fun z : ℝ ↦ max (f₁ z) (f₂ z)) Q x := by
  rw [mem_subdiffOn_iff] at hd ⊢
  intro y hy
  rw [max_eq_right hdom]
  linarith [hd y hy, le_max_right (f₁ y) (f₂ y)]

/-- **Counterexample to unamended functionally constrained bound when `γf ≠ γg` and `m > -1`**:
on `Q = Set.Icc (-1) 1` with `ψ(z) = z ^ 2` (`σ = 2`), `f(z) = 2 * z` (`Mf = 2`), `g(z) = -z`
(`Mg = 1`), constrained minimizer `xStar = 0`, `ε = 1 / 10`, `m = 2`, `N = 3`, and individually
positive non-increasing step sizes `γf = 5 / 4` and `γg = 10`, the realized combined step-size
sequence `5 / 4, 10, 5 / 4` is non-monotone and the main bound fails strictly (`RHS < f xHat -
f xStar`, even though both `I` and `J` are nonempty). -/
theorem theorem_alg3_unamended_counterexample_m_pos :
    let Q : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ψ : ℝ → ℝ := fun z ↦ z ^ 2
    let f : ℝ → ℝ := fun z ↦ 2 * z
    let g : ℝ → ℝ := fun z ↦ -z
    let γf : ℕ → ℝ := fun _ ↦ 5 / 4
    let γg : ℕ → ℝ := fun _ ↦ 10
    ∃ (df dg : ℕ → StrongDual ℝ ℝ) (x : ℕ → ℝ),
      IsCompact Q ∧ Convex ℝ Q ∧ StrongConvexOn Q 2 ψ ∧ Differentiable ℝ ψ ∧
      ConvexOn ℝ Q f ∧ (∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ 2 * ‖u - v‖) ∧
      ConvexOn ℝ Q g ∧ (∀ u ∈ Q, ∀ v ∈ Q, |g u - g v| ≤ 1 * ‖u - v‖) ∧
      (0 : ℝ) ∈ Q ∧ g 0 ≤ 0 ∧ IsMinOn f {z ∈ Q | g z ≤ 0} 0 ∧
      (∀ k, 0 < γf k) ∧ Antitone γf ∧ (∀ k, 0 < γg k) ∧ Antitone γg ∧
      IsFuncConstrMirrorRun Q ψ f g (1 / 10) γf γg df dg x 3 ∧
      (∀ k ∈ productiveSteps g (1 / 10) x 3, ‖df k‖ ≤ 2) ∧
      (∀ k ∈ nonproductiveSteps g (1 / 10) x 3, ‖dg k‖ ≤ 1) ∧
      (∀ z ∈ Q, bregmanDivergence ψ 0 z ≤ bregmanDivergence ψ 0 (x 1)) ∧
      (productiveSteps g (1 / 10) x 3).Nonempty ∧ (nonproductiveSteps g (1 / 10) x 3).Nonempty ∧
      (let I := productiveSteps g (1 / 10) x 3
       let J := nonproductiveSteps g (1 / 10) x 3
       let γ := combinedStepSize g (1 / 10) x γf γg
       let xHat := funcConstrAvg g (1 / 10) γf 2 x 3
       (∑ k ∈ I, (γf k) ^ (-(2 : ℝ)))⁻¹ *
         ((γ 3) ^ (-((2 : ℝ) + 1)) * bregmanDivergence ψ 0 (x 1) +
           (2 * (2 : ℝ))⁻¹ * (∑ k ∈ I, (γf k) ^ (-((2 : ℝ) - 1)) * ‖df k‖ ^ 2) +
           (2 * (2 : ℝ))⁻¹ * (∑ k ∈ J, (γg k) ^ (-((2 : ℝ) - 1)) * ‖dg k‖ ^ 2) -
           (1 / 10 : ℝ) * (∑ k ∈ J, (γg k) ^ (-(2 : ℝ)))) <
         f xHat - f 0) := by
  intro Q ψ f g γf γg
  let σ : ℝ := 2
  let ε : ℝ := 1 / 10
  let df : ℕ → StrongDual ℝ ℝ := fun _ ↦ innerSL ℝ 2
  let dg : ℕ → StrongDual ℝ ℝ := fun _ ↦ innerSL ℝ (-1)
  let x : ℕ → ℝ := fun k ↦ if k = 2 ∨ k = 4 then -1 / 4 else 1
  have hx1 : x 1 = 1 := rfl
  have hψ_half : ψ = fun z : ℝ ↦ σ * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; dsimp only [ψ, σ]; rw [Real.norm_eq_abs, sq_abs]; ring
  have hdf_norm : ∀ k, ‖df k‖ = 2 := fun _ ↦ by
    dsimp only [df]; rw [norm_innerSL_real]; norm_num
  have hdg_norm : ∀ k, ‖dg k‖ = 1 := fun _ ↦ by
    dsimp only [dg]; rw [norm_innerSL_real]; norm_num
  have hI_eq : productiveSteps g ε x 3 = ({1, 3} : Finset ℕ) := by
    ext k; rw [mem_productiveSteps_iff]
    constructor
    · rintro ⟨hk, hgk⟩
      rw [Finset.mem_Icc] at hk
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · simp
      · exfalso; dsimp only [g, ε, x] at hgk; norm_num at hgk
      · simp
    · intro hk
      rcases Finset.mem_insert.mp hk with rfl | hk3
      · exact ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by dsimp only [g, ε, x]; norm_num⟩
      · rw [Finset.mem_singleton.mp hk3]
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by dsimp only [g, ε, x]; norm_num⟩
  have hJ_eq : nonproductiveSteps g ε x 3 = ({2} : Finset ℕ) := by
    ext k; rw [mem_nonproductiveSteps_iff]
    constructor
    · rintro ⟨hk, hgk⟩
      rw [Finset.mem_Icc] at hk
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
      · exfalso; dsimp only [g, ε, x] at hgk; norm_num at hgk
      · simp
      · exfalso; dsimp only [g, ε, x] at hgk; norm_num at hgk
    · intro hk; rw [Finset.mem_singleton.mp hk]
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only [g, ε, x]; norm_num⟩
  have hrun : IsFuncConstrMirrorRun Q ψ f g ε γf γg df dg x 3 := by
    rw [isFuncConstrMirrorRun_def]
    refine ⟨fun k _ ↦ by dsimp only [Q, x]; split_ifs <;> constructor <;> norm_num, fun k hk ↦ ?_⟩
    refine ⟨by simpa only [add_zero] using innerSL_mem_subdiffOn_affine Q 2 0 (x k),
      by simpa only [neg_mul, one_mul, add_zero] using innerSL_mem_subdiffOn_affine Q (-1) 0 (x k),
      ?_⟩
    rw [Finset.mem_Icc] at hk
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · have hg1 : g (x 1) ≤ ε := by dsimp only [g, ε, x]; norm_num
      rw [ite_eq_left hg1, combinedStepSize_of_mem_productiveSteps γf γg (by rw [hI_eq]; simp)]
      exact isMinOn_bregmanProxObj_quad_Icc (by dsimp only [σ]; norm_num)
        (by dsimp only [γf]; norm_num) hψ_half
        (Or.inl ⟨by dsimp only [x]; norm_num, by dsimp only [x, γf, σ]; norm_num⟩)
    · have hg2 : ¬ g (x 2) ≤ ε := by dsimp only [g, ε, x]; norm_num
      rw [ite_eq_right hg2, combinedStepSize_of_mem_nonproductiveSteps γf γg (by rw [hJ_eq]; simp)]
      exact isMinOn_bregmanProxObj_quad_Icc (by dsimp only [σ]; norm_num)
        (by dsimp only [γg]; norm_num) hψ_half
        (Or.inr (Or.inr ⟨by dsimp only [x]; norm_num, by dsimp only [x, γg, σ]; norm_num⟩))
    · have hg3 : g (x 3) ≤ ε := by dsimp only [g, ε, x]; norm_num
      rw [ite_eq_left hg3, combinedStepSize_of_mem_productiveSteps γf γg (by rw [hI_eq]; simp)]
      exact isMinOn_bregmanProxObj_quad_Icc (by dsimp only [σ]; norm_num)
        (by dsimp only [γf]; norm_num) hψ_half
        (Or.inl ⟨by dsimp only [x]; norm_num, by dsimp only [x, γf, σ]; norm_num⟩)
  refine ⟨df, dg, x, isCompact_Icc, convex_Icc (-1) 1,
    strongConvexOn_quad_Icc (fun z ↦ by dsimp only [ψ, σ]; ring), differentiable_id.pow 2,
    by simpa only [add_zero] using convexOn_affine_Icc (-1) 1 2 0,
    fun u _ v _ ↦ by
      simpa only [add_zero] using abs_affine_sub_le (c := 2) (d := 0) (M := 2) (by norm_num) u v,
    by simpa only [neg_mul, one_mul, add_zero] using convexOn_affine_Icc (-1) 1 (-1) 0,
    fun u _ v _ ↦ by
      simpa only [neg_mul, one_mul, add_zero] using
        abs_affine_sub_le (c := -1) (d := 0) (M := 1) (by norm_num) u v,
    by dsimp only [Q]; norm_num, by dsimp only [g]; norm_num,
    fun z ⟨_, hgz⟩ ↦ by change f 0 ≤ f z; dsimp only [f, g] at hgz ⊢; linarith,
    fun _ ↦ by dsimp only [γf]; norm_num, antitone_const,
    fun _ ↦ by dsimp only [γg]; norm_num, antitone_const,
    hrun, fun k _ ↦ by rw [hdf_norm k], fun k _ ↦ by rw [hdg_norm k],
    fun z hz ↦ ?_, by rw [hI_eq]; simp, by rw [hJ_eq]; simp, ?_⟩
  · rw [bregmanDivergence_quad_eq hψ_half, bregmanDivergence_quad_eq hψ_half, hx1]
    dsimp only [Q, σ] at hz ⊢; nlinarith [hz.1, hz.2]
  · dsimp only
    have hγ3 : combinedStepSize g ε x γf γg 3 = γf 3 :=
      combinedStepSize_of_mem_productiveSteps γf γg (by rw [hI_eq]; simp)
    have hxHat_eq : funcConstrAvg g ε γf 2 x 3 = 1 := by
      rw [funcConstrAvg_def, weightedAvg_def, hI_eq]; dsimp only [γf, x]; norm_num
    rw [hγ3, hxHat_eq, hI_eq, hJ_eq, bregmanDivergence_quad_eq hψ_half, hx1]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
      hdf_norm, hdg_norm]
    dsimp only [f, γf, γg, σ, ε]; norm_num

/-- **Counterexample to strict `<` in the functionally constrained bound when `J = ∅`**:
on `Q = Set.Icc 0 1` with `ψ(z) = z ^ 2` (`σ = 2`), `f(z) = z` (`Mf = 1`), `g(z) = z - 1`
(`Mg = 1`), constrained minimizer `xStar = 0`, `ε = 1`, `N = 1`, and common positive non-increasing
step size `γf = γg = 2`, every iteration is productive (`J = ∅`) and for every `m : ℝ` exact
equality `f xHat - f xStar = 1 = RHS` holds, refuting strict `<`. -/
theorem theorem_alg3_unamended_counterexample_strict_lt :
    let Q : Set ℝ := Set.Icc (0 : ℝ) 1
    let ψ : ℝ → ℝ := fun z ↦ z ^ 2
    let f : ℝ → ℝ := fun z ↦ z
    let g : ℝ → ℝ := fun z ↦ z - 1
    let γf : ℕ → ℝ := fun _ ↦ 2
    let γg : ℕ → ℝ := fun _ ↦ 2
    ∃ (df dg : ℕ → StrongDual ℝ ℝ) (x : ℕ → ℝ),
      IsCompact Q ∧ Convex ℝ Q ∧ StrongConvexOn Q 2 ψ ∧ Differentiable ℝ ψ ∧
      ConvexOn ℝ Q f ∧ (∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ 1 * ‖u - v‖) ∧
      ConvexOn ℝ Q g ∧ (∀ u ∈ Q, ∀ v ∈ Q, |g u - g v| ≤ 1 * ‖u - v‖) ∧
      (0 : ℝ) ∈ Q ∧ g 0 ≤ 0 ∧ IsMinOn f {z ∈ Q | g z ≤ 0} 0 ∧
      IsFuncConstrMirrorRun Q ψ f g 1 γf γg df dg x 1 ∧
      (∀ k ∈ productiveSteps g 1 x 1, ‖df k‖ ≤ 1) ∧
      (∀ k ∈ nonproductiveSteps g 1 x 1, ‖dg k‖ ≤ 1) ∧
      (∀ z ∈ Q, bregmanDivergence ψ 0 z ≤ bregmanDivergence ψ 0 (x 1)) ∧
      (productiveSteps g 1 x 1).Nonempty ∧ nonproductiveSteps g 1 x 1 = ∅ ∧
      ∀ m : ℝ,
        let I := productiveSteps g 1 x 1
        let J := nonproductiveSteps g 1 x 1
        let γ := combinedStepSize g 1 x γf γg
        let xHat := funcConstrAvg g 1 γf m x 1
        f xHat - f 0 =
          (∑ k ∈ I, (γf k) ^ (-m))⁻¹ *
            ((γ 1) ^ (-(m + 1)) * bregmanDivergence ψ 0 (x 1) +
              (2 * (2 : ℝ))⁻¹ * (∑ k ∈ I, (γf k) ^ (-(m - 1)) * ‖df k‖ ^ 2) +
              (2 * (2 : ℝ))⁻¹ * (∑ k ∈ J, (γg k) ^ (-(m - 1)) * ‖dg k‖ ^ 2) -
              (1 : ℝ) * (∑ k ∈ J, (γg k) ^ (-m))) := by
  intro Q ψ f g γf γg
  let σ : ℝ := 2
  let df : ℕ → StrongDual ℝ ℝ := fun _ ↦ innerSL ℝ 1
  let dg : ℕ → StrongDual ℝ ℝ := fun _ ↦ innerSL ℝ 1
  let x : ℕ → ℝ := fun k ↦ if k = 2 then 0 else 1
  have hx1 : x 1 = 1 := rfl
  have hψ_half : ψ = fun z : ℝ ↦ σ * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; dsimp only [ψ, σ]; rw [Real.norm_eq_abs, sq_abs]; ring
  have hd_norm : ∀ k, ‖df k‖ = 1 := fun _ ↦ by
    dsimp only [df]; rw [norm_innerSL_real]; norm_num
  have hI_eq : productiveSteps g 1 x 1 = ({1} : Finset ℕ) := by
    ext k; rw [mem_productiveSteps_iff]
    refine ⟨fun ⟨hk, _⟩ ↦ ?_, fun hk ↦ ?_⟩
    · have hk1 : k = 1 := by rw [Finset.mem_Icc] at hk; omega
      simp [hk1]
    · rw [Finset.mem_singleton.mp hk]
      exact ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by dsimp only [g, x]; norm_num⟩
  have hJ_eq : nonproductiveSteps g 1 x 1 = ∅ := by
    ext k; rw [mem_nonproductiveSteps_iff]; simp only [Finset.notMem_empty, iff_false, not_and]
    intro hk
    have hk1 : k = 1 := by rw [Finset.mem_Icc] at hk; omega
    subst hk1; dsimp only [g, x]; norm_num
  have hrun : IsFuncConstrMirrorRun Q ψ f g 1 γf γg df dg x 1 := by
    rw [isFuncConstrMirrorRun_def]
    refine ⟨fun k _ ↦ by dsimp only [Q, x]; split_ifs <;> constructor <;> norm_num, fun k hk ↦ ?_⟩
    have hk1 : k = 1 := by rw [Finset.mem_Icc] at hk; omega
    subst hk1
    refine ⟨by simpa only [one_mul, add_zero] using innerSL_mem_subdiffOn_affine Q 1 0 (x 1),
      by simpa only [one_mul, ← sub_eq_add_neg] using innerSL_mem_subdiffOn_affine Q 1 (-1) (x 1),
      ?_⟩
    have hg1 : g (x 1) ≤ 1 := by dsimp only [g, x]; norm_num
    rw [ite_eq_left hg1, combinedStepSize_of_mem_productiveSteps γf γg (by rw [hI_eq]; simp)]
    exact isMinOn_bregmanProxObj_quad_Icc (by dsimp only [σ]; norm_num)
      (by dsimp only [γf]; norm_num) hψ_half
      (Or.inl ⟨by dsimp only [x]; norm_num, by dsimp only [x, γf, σ]; norm_num⟩)
  refine ⟨df, dg, x, isCompact_Icc, convex_Icc 0 1,
    strongConvexOn_quad_Icc (fun z ↦ by dsimp only [ψ, σ]; ring), differentiable_id.pow 2,
    by simpa only [one_mul, add_zero] using convexOn_affine_Icc 0 1 1 0,
    fun u _ v _ ↦ by
      simpa only [one_mul, add_zero] using
        abs_affine_sub_le (c := 1) (d := 0) (M := 1) (by norm_num) u v,
    by simpa only [one_mul, ← sub_eq_add_neg] using convexOn_affine_Icc 0 1 1 (-1),
    fun u _ v _ ↦ by
      simpa only [one_mul, ← sub_eq_add_neg] using
        abs_affine_sub_le (c := 1) (d := -1) (M := 1) (by norm_num) u v,
    by dsimp only [Q]; norm_num, by dsimp only [g]; norm_num,
    fun z ⟨hz, _⟩ ↦ by change f 0 ≤ f z; dsimp only [f]; exact hz.1,
    hrun, fun k _ ↦ by rw [hd_norm k], fun k _ ↦ by change ‖df k‖ ≤ 1; rw [hd_norm k],
    fun z hz ↦ ?_, by rw [hI_eq]; simp, hJ_eq, fun m ↦ ?_⟩
  · rw [bregmanDivergence_quad_eq hψ_half, bregmanDivergence_quad_eq hψ_half, hx1]
    dsimp only [Q, σ] at hz ⊢; nlinarith [hz.1, hz.2]
  · dsimp only
    have hγ1 : combinedStepSize g 1 x γf γg 1 = 2 :=
      combinedStepSize_of_mem_productiveSteps γf γg (by rw [hI_eq]; simp)
    have h2pos : 0 < (2 : ℝ) ^ (-m) := Real.rpow_pos_of_pos zero_lt_two (-m)
    have hxHat_eq : funcConstrAvg g 1 γf m x 1 = 1 := by
      rw [funcConstrAvg_def, weightedAvg_def, hI_eq]
      simp only [Finset.sum_singleton, smul_eq_mul, hx1]
      dsimp only [γf]; simp [inv_mul_cancel₀ h2pos.ne']
    rw [hγ1, hxHat_eq, hI_eq, hJ_eq, bregmanDivergence_quad_eq hψ_half, hx1]
    simp only [Finset.sum_singleton, Finset.sum_empty, mul_zero, add_zero, sub_zero, hd_norm]
    dsimp only [f, γf, σ]
    have hp1 : (2 : ℝ) ^ (-(m + 1)) = (2 : ℝ) ^ (-m) * (1 / 2 : ℝ) := by
      rw [show -(m + 1) = -m + (-1 : ℝ) by ring, Real.rpow_add zero_lt_two, Real.rpow_neg_one]
      ring
    have hm1 : (2 : ℝ) ^ (-(m - 1)) = (2 : ℝ) ^ (-m) * 2 := by
      rw [show -(m - 1) = -m + (1 : ℝ) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
    rw [hp1, hm1]
    have hne : (2 : ℝ) ^ (-m) ≠ 0 := h2pos.ne'
    field_simp; ring

/-- **Counterexample to productive-step nonemptiness at `N = 1` under `ε ≤ M / √(2 * σ)`**:
on `Q = Set.Icc 0 1` with `ψ(z) = z ^ 2` (`σ = 2`), `f(z) = z` (`Mf = 1`), `g(z) = z` (`Mg = 1`,
`M = 1`), constrained minimizer `xStar = 0`, `x 1 = 1`, `θ = 1`, `ε = 1 / 2 ≤ M / √(2 * σ)`, and
`γf = γg = canonicalStepSize 2 1`, the reverse threshold inequality holds at `N = 1` for every `m`,
yet `productiveSteps g ε x 1 = ∅`. -/
theorem theorem_alg3_unamended_counterexample_I_empty :
    let Q : Set ℝ := Set.Icc (0 : ℝ) 1
    let ψ : ℝ → ℝ := fun z ↦ z ^ 2
    let f : ℝ → ℝ := fun z ↦ z
    let M : ℝ := max (1 : ℝ) 1
    let γ := canonicalStepSize 2 M
    ∃ (df dg : ℕ → StrongDual ℝ ℝ) (x : ℕ → ℝ),
      IsCompact (Set.Icc (0 : ℝ) 1) ∧ Convex ℝ Q ∧
      StrongConvexOn Q 2 (fun z : ℝ ↦ z ^ 2) ∧ Differentiable ℝ ψ ∧
      ConvexOn ℝ Q f ∧ (∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ 1 * ‖u - v‖) ∧
      (0 : ℝ) ∈ Q ∧ f 0 ≤ 0 ∧ IsMinOn f {z ∈ Q | f z ≤ 0} 0 ∧
      (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ M / Real.sqrt (2 * 2) ∧
      IsFuncConstrMirrorRun Q ψ f f (1 / 2) γ γ df dg x 1 ∧
      (∀ k ∈ productiveSteps f (1 / 2) x 1, ‖df k‖ ≤ 1) ∧
      (∀ k ∈ nonproductiveSteps f (1 / 2) x 1, ‖dg k‖ ≤ 1) ∧
      (∀ z ∈ Q, bregmanDivergence ψ 0 z ≤ bregmanDivergence ψ 0 (x 1)) ∧
      bregmanDivergence ψ 0 (x 1) ≤ 1 ∧
      (∀ m : ℝ, ∑ k ∈ Finset.Icc (1 : ℕ) 1, (Real.sqrt (k : ℝ)) ^ m ≤
        (M / ((1 / 2 : ℝ) * Real.sqrt (2 * 2))) *
          ((1 : ℝ) * (Real.sqrt (1 : ℝ)) ^ (m + 1) +
            ∑ k ∈ Finset.Icc (1 : ℕ) 1, (Real.sqrt (k : ℝ)) ^ (m - 1))) ∧
      productiveSteps f (1 / 2) x 1 = ∅ := by
  intro Q ψ f M γ
  let σ : ℝ := 2
  let df : ℕ → StrongDual ℝ ℝ := fun _ ↦ innerSL ℝ 1
  let dg : ℕ → StrongDual ℝ ℝ := fun _ ↦ innerSL ℝ 1
  let x : ℕ → ℝ := fun k ↦ if k = 2 then 0 else 1
  have hx1 : x 1 = 1 := rfl
  have hψ_half : ψ = fun z : ℝ ↦ σ * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; dsimp only [ψ, σ]; rw [Real.norm_eq_abs, sq_abs]; ring
  have hd_norm : ∀ k, ‖df k‖ = 1 := fun _ ↦ by
    dsimp only [df]; rw [norm_innerSL_real]; norm_num
  have hM_eq : M = 1 := by dsimp only [M]; norm_num
  have h2σ_sqrt : Real.sqrt (2 * σ) = 2 := by
    dsimp only [σ]; rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hγ1_eq : γ 1 = 2 := by
    dsimp only [γ]; rw [canonicalStepSize_def, hM_eq]; dsimp only [σ] at h2σ_sqrt
    rw [h2σ_sqrt]; norm_num
  have hε_le : (1 / 2 : ℝ) ≤ M / Real.sqrt (2 * σ) := by rw [hM_eq, h2σ_sqrt]
  have hI_emp : productiveSteps f (1 / 2) x 1 = ∅ := by
    ext k; rw [mem_productiveSteps_iff]; simp only [Finset.notMem_empty, iff_false, not_and]
    intro hk
    have hk1 : k = 1 := by rw [Finset.mem_Icc] at hk; omega
    subst hk1; dsimp only [f, x]; norm_num
  have hrun : IsFuncConstrMirrorRun Q ψ f f (1 / 2) γ γ df dg x 1 := by
    rw [isFuncConstrMirrorRun_def]
    refine ⟨fun k _ ↦ by dsimp only [Q, x]; split_ifs <;> constructor <;> norm_num, fun k hk ↦ ?_⟩
    have hk1 : k = 1 := by rw [Finset.mem_Icc] at hk; omega
    subst hk1
    refine ⟨by simpa only [one_mul, add_zero] using innerSL_mem_subdiffOn_affine Q 1 0 (x 1),
      by simpa only [one_mul, add_zero] using innerSL_mem_subdiffOn_affine Q 1 0 (x 1), ?_⟩
    have hg1 : ¬ f (x 1) ≤ 1 / 2 := by dsimp only [f, x]; norm_num
    have hcomb1 : combinedStepSize f (1 / 2) x γ γ 1 = 2 := by
      rw [combinedStepSize_def, ite_eq_right hg1, hγ1_eq]
    rw [ite_eq_right hg1, hcomb1]
    exact isMinOn_bregmanProxObj_quad_Icc (by dsimp only [σ]; norm_num) (by norm_num) hψ_half
      (Or.inl ⟨by dsimp only [x]; norm_num, by dsimp only [x, σ]; norm_num⟩)
  refine ⟨df, dg, x, isCompact_Icc, convex_Icc 0 1,
    strongConvexOn_quad_Icc (fun z ↦ by ring), differentiable_id.pow 2,
    by simpa only [one_mul, add_zero] using convexOn_affine_Icc 0 1 1 0,
    fun u _ v _ ↦ by
      simpa only [one_mul, add_zero] using
        abs_affine_sub_le (c := 1) (d := 0) (M := 1) (by norm_num) u v,
    by dsimp only [Q]; norm_num, by dsimp only [f]; norm_num,
    fun z ⟨hz, _⟩ ↦ by change f 0 ≤ f z; dsimp only [f]; exact hz.1,
    by norm_num, hε_le, hrun,
    fun k _ ↦ by rw [hd_norm k], fun k _ ↦ by change ‖df k‖ ≤ 1; rw [hd_norm k],
    fun z hz ↦ ?_, ?_,
    fun m ↦ reverse_threshold_at_one m (σ := σ) (M := M) (θ := 1) (ε := 1 / 2)
      (by dsimp only [σ]; norm_num) (by norm_num) (by norm_num) hε_le,
    hI_emp⟩
  · rw [bregmanDivergence_quad_eq hψ_half, bregmanDivergence_quad_eq hψ_half, hx1]
    dsimp only [Q, σ] at hz ⊢; nlinarith [hz.1, hz.2]
  · rw [bregmanDivergence_quad_eq hψ_half, hx1]; dsimp only [σ]; norm_num

private lemma cexMGeOne_step_bounds :
    2 ≤ 4 * canonicalStepSize (1 / 4) 1 1 ∧
      canonicalStepSize (1 / 4) 1 2 = 1 / 2 ∧
      4 * canonicalStepSize (1 / 4) 1 3 ≤ 2 := by
  have hsqrt_half : Real.sqrt (2 * (1 / 4 : ℝ)) = (Real.sqrt 2)⁻¹ := by
    rw [show (2 : ℝ) * (1 / 4) = 2⁻¹ by norm_num, Real.sqrt_inv]
  refine ⟨?_, ?_, ?_⟩
  · rw [canonicalStepSize_def, hsqrt_half, Nat.cast_one, Real.sqrt_one, mul_one]
    have hs2_le : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [div_one, ← one_div, mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    linarith
  · rw [canonicalStepSize_def, hsqrt_half, Nat.cast_ofNat, one_mul,
      div_eq_mul_inv, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    norm_num
  · rw [canonicalStepSize_def, hsqrt_half, Nat.cast_ofNat, one_mul]
    have hprod_pos : 0 < Real.sqrt 2 * Real.sqrt 3 :=
      mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_pos.mpr (by norm_num))
    have h2_le_prod : (2 : ℝ) ≤ Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul zero_le_two 3, show (2 : ℝ) * 3 = 6 by norm_num,
        show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [show 4 * ((Real.sqrt 2)⁻¹ / Real.sqrt 3) = 4 / (Real.sqrt 2 * Real.sqrt 3) by ring,
      div_le_iff₀ hprod_pos]
    linarith

private lemma cexMGeOne_run_and_I :
    let Q : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ψ : ℝ → ℝ := fun z ↦ z ^ 2 / 8
    let f : ℝ → ℝ := fun z ↦ |z|
    let g : ℝ → ℝ := fun z ↦ |z| - 1
    let γ := canonicalStepSize (1 / 4) 1
    let d : ℕ → StrongDual ℝ ℝ := fun k ↦ if k = 2 then innerSL ℝ (-1) else innerSL ℝ 1
    let x : ℕ → ℝ := fun k ↦ if k = 2 then -1 else if k = 4 then 1 - 4 * γ 3 else 1
    productiveSteps g (19 / 20) x 3 = Finset.Icc 1 3 ∧
      IsFuncConstrMirrorRun Q ψ f g (19 / 20) γ γ d d x 3 := by
  intro Q ψ f g γ d x
  let σ : ℝ := 1 / 4
  have hd1 : d 1 = innerSL ℝ 1 := rfl
  have hd2 : d 2 = innerSL ℝ (-1) := rfl
  have hd3 : d 3 = innerSL ℝ 1 := rfl
  have hx1 : x 1 = 1 := rfl
  have hx2 : x 2 = -1 := rfl
  have hx3 : x 3 = 1 := rfl
  have hx4 : x 4 = 1 - 4 * γ 3 := rfl
  have hψ_half : ψ = fun z : ℝ ↦ σ * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; dsimp only [ψ, σ]; rw [Real.norm_eq_abs, sq_abs]; ring
  have hγ_comb : ∀ k, combinedStepSize g (19 / 20) x γ γ k = γ k := fun k ↦ by
    rw [combinedStepSize_def]; split_ifs <;> rfl
  have hγ_pos : ∀ k : ℕ, 1 ≤ k → 0 < γ k := fun k hk ↦
    canonicalStepSize_pos (by norm_num) zero_lt_one hk
  obtain ⟨hγ1_bound, hγ2_eq, hγ3_le⟩ := cexMGeOne_step_bounds
  have hx4_mem : x 4 ∈ Q := by
    have hpos3 : 0 < γ 3 := hγ_pos 3 (by omega)
    rw [hx4]; exact ⟨by linarith, by linarith⟩
  have hI_eq : productiveSteps g (19 / 20) x 3 = Finset.Icc 1 3 := by
    ext k; rw [mem_productiveSteps_iff]
    refine ⟨And.left, fun hk ↦ ⟨hk, ?_⟩⟩
    rw [Finset.mem_Icc] at hk
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl <;>
      (dsimp only [g, x]; norm_num)
  refine ⟨hI_eq, (isFuncConstrMirrorRun_def Q ψ f g (19 / 20) γ γ d d x 3).mpr ⟨fun k hk ↦ ?_,
    fun k hk ↦ ?_⟩⟩
  · rw [Finset.mem_Icc] at hk
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl
    · rw [hx1]; dsimp only [Q]; norm_num
    · rw [hx2]; dsimp only [Q]; norm_num
    · rw [hx3]; dsimp only [Q]; norm_num
    · exact hx4_mem
  · rw [Finset.mem_Icc] at hk
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · have hdf1 : d 1 ∈ subdiffOn f Q (x 1) := by
        rw [hx1, hd1]; dsimp only [f]
        simpa only [add_zero] using
          innerSL_one_mem_subdiffOn_abs_add_const (Q := Q) (d := 0) (x := 1) (by norm_num)
      have hdg1 : d 1 ∈ subdiffOn g Q (x 1) := by
        rw [hx1, hd1]; dsimp only [g]
        simpa only [← sub_eq_add_neg] using
          innerSL_one_mem_subdiffOn_abs_add_const (Q := Q) (d := -1) (x := 1) (by norm_num)
      refine ⟨hdf1, hdg1, ?_⟩
      have hg1 : g (x 1) ≤ 19 / 20 := by rw [hx1]; dsimp only [g]; norm_num
      rw [ite_eq_left hg1, hγ_comb 1, hd1]
      have hγ1_pos : 0 < γ 1 := hγ_pos 1 le_rfl
      have hγ1_ne : γ 1 ≠ 0 := hγ1_pos.ne'
      have hu1 : x 1 - (1 : ℝ) / ((γ 1)⁻¹ * σ) ≤ -1 := by
        have hid : x 1 - (1 : ℝ) / ((γ 1)⁻¹ * σ) = 1 - 4 * γ 1 := by
          rw [hx1]; dsimp only [σ]; field_simp
        linarith
      exact isMinOn_bregmanProxObj_quad_Icc (by dsimp only [σ]; norm_num)
        (inv_pos.mpr hγ1_pos) hψ_half (Or.inr (Or.inl ⟨hx2, hu1⟩))
    · have hdf2 : d 2 ∈ subdiffOn f Q (x 2) := by
        rw [hx2, hd2]; dsimp only [f]
        simpa only [add_zero] using
          innerSL_neg_one_mem_subdiffOn_abs_add_const (Q := Q) (d := 0) (x := -1) (by norm_num)
      have hdg2 : d 2 ∈ subdiffOn g Q (x 2) := by
        rw [hx2, hd2]; dsimp only [g]
        simpa only [← sub_eq_add_neg] using
          innerSL_neg_one_mem_subdiffOn_abs_add_const (Q := Q) (d := -1) (x := -1) (by norm_num)
      refine ⟨hdf2, hdg2, ?_⟩
      have hg2 : g (x 2) ≤ 19 / 20 := by rw [hx2]; dsimp only [g]; norm_num
      rw [ite_eq_left hg2, hγ_comb 2, hd2]
      have hu2 : x 3 = x 2 - (-1 : ℝ) / ((γ 2)⁻¹ * σ) := by
        rw [hx3, hx2]; dsimp only [γ, σ]; rw [hγ2_eq]; norm_num
      exact isMinOn_bregmanProxObj_quad_Icc (by dsimp only [σ]; norm_num)
        (inv_pos.mpr (hγ_pos 2 (by omega))) hψ_half (Or.inl ⟨by rw [hx3]; norm_num, hu2⟩)
    · have hdf3 : d 3 ∈ subdiffOn f Q (x 3) := by
        rw [hx3, hd3]; dsimp only [f]
        simpa only [add_zero] using
          innerSL_one_mem_subdiffOn_abs_add_const (Q := Q) (d := 0) (x := 1) (by norm_num)
      have hdg3 : d 3 ∈ subdiffOn g Q (x 3) := by
        rw [hx3, hd3]; dsimp only [g]
        simpa only [← sub_eq_add_neg] using
          innerSL_one_mem_subdiffOn_abs_add_const (Q := Q) (d := -1) (x := 1) (by norm_num)
      refine ⟨hdf3, hdg3, ?_⟩
      have hg3 : g (x 3) ≤ 19 / 20 := by rw [hx3]; dsimp only [g]; norm_num
      rw [ite_eq_left hg3, hγ_comb 3, hd3]
      have hγ3_pos : 0 < γ 3 := hγ_pos 3 (by omega)
      have hγ3_ne : γ 3 ≠ 0 := hγ3_pos.ne'
      have hu3 : x 4 = x 3 - (1 : ℝ) / ((γ 3)⁻¹ * σ) := by
        rw [hx4, hx3]; dsimp only [σ]; field_simp
      exact isMinOn_bregmanProxObj_quad_Icc (by dsimp only [σ]; norm_num)
        (inv_pos.mpr hγ3_pos) hψ_half (Or.inl ⟨hx4_mem, hu3⟩)

/-- **Counterexample to unamended `m ≥ 1` complexity without the `(m + 2) ^ 2 / 4` factor**:
on `Q = Set.Icc (-1) 1` with `ψ(z) = z ^ 2 / 8` (`σ = 1 / 4`), `f(z) = |z|` (`Mf = 1`),
`g(z) = |z| - 1` (`Mg = 1`, `M = 1`), constrained minimizer `xStar = 0`, `x 1 = 1`
(`V_ψ(0, x 1) = 1 / 8 = θ1`), `ε = 19 / 20`, `m = 20`, and common canonical step size
`γf = γg = canonicalStepSize (1 / 4) 1` (so `combinedStepSize` is strictly decreasing), the
unamended ceiling horizon equals `N = Nat.ceil (M ^ 2 * (1 + θ1) ^ 2 / (2 * σ * ε ^ 2)) = 3`, yet
`f xHat - f xStar = 29013 / 30037 > 19 / 20 = ε`. -/
theorem corollary_alg3_m_ge_one_unamended_counterexample :
    let Q : Set ℝ := Set.Icc (-1 : ℝ) 1
    let ψ : ℝ → ℝ := fun z ↦ z ^ 2 / 8
    let f : ℝ → ℝ := fun z ↦ |z|
    let g : ℝ → ℝ := fun z ↦ |z| - 1
    let M : ℝ := max (1 : ℝ) 1
    let N : ℕ := Nat.ceil (M ^ 2 * (1 + (1 / 8 : ℝ)) ^ 2 / (2 * (1 / 4 : ℝ) * (19 / 20 : ℝ) ^ 2))
    let γ := canonicalStepSize (1 / 4) M
    ∃ (df dg : ℕ → StrongDual ℝ ℝ) (x : ℕ → ℝ),
      IsCompact Q ∧ Convex ℝ Q ∧ StrongConvexOn Q (1 / 4) ψ ∧ Differentiable ℝ ψ ∧
      ConvexOn ℝ Q f ∧ (∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ 1 * ‖u - v‖) ∧
      ConvexOn ℝ Q g ∧ (∀ u ∈ Q, ∀ v ∈ Q, |g u - g v| ≤ 1 * ‖u - v‖) ∧
      (0 : ℝ) ∈ Q ∧ g 0 ≤ 0 ∧ IsMinOn f {z ∈ Q | g z ≤ 0} 0 ∧
      N = 3 ∧
      IsFuncConstrMirrorRun Q ψ f g (19 / 20) γ γ df dg x N ∧
      (∀ k ∈ productiveSteps g (19 / 20) x N, ‖df k‖ ≤ 1) ∧
      (∀ k ∈ nonproductiveSteps g (19 / 20) x N, ‖dg k‖ ≤ 1) ∧
      (∀ z ∈ Q, bregmanDivergence ψ 0 z ≤ bregmanDivergence ψ 0 (x 1)) ∧
      bregmanDivergence ψ 0 (x 1) ≤ 1 / 8 ∧
      (19 / 20 : ℝ) < f (funcConstrAvg g (19 / 20) γ 20 x N) - f 0 := by
  intro Q ψ f g M N γ
  let σ : ℝ := 1 / 4
  have hM_eq : M = 1 := by dsimp only [M]; norm_num
  have hγ_eq : γ = canonicalStepSize (1 / 4) 1 := by dsimp only [γ]; rw [hM_eq]
  have hN_eq : N = 3 := by
    dsimp only [N]; rw [hM_eq]
    have hv : (1 : ℝ) ^ 2 * (1 + 1 / 8) ^ 2 / (2 * (1 / 4) * (19 / 20) ^ 2) = 2025 / 722 := by
      norm_num
    rw [hv]
    exact Nat.ceil_eq_iff (by omega) |>.mpr ⟨by norm_num, by norm_num⟩
  let d : ℕ → StrongDual ℝ ℝ := fun k ↦ if k = 2 then innerSL ℝ (-1) else innerSL ℝ 1
  let x : ℕ → ℝ := fun k ↦
    if k = 2 then -1 else if k = 4 then 1 - 4 * canonicalStepSize (1 / 4) 1 3 else 1
  have hx1 : x 1 = 1 := rfl
  have hx2 : x 2 = -1 := rfl
  have hx3 : x 3 = 1 := rfl
  have hψ_half : ψ = fun z : ℝ ↦ σ * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; dsimp only [ψ, σ]; rw [Real.norm_eq_abs, sq_abs]; ring
  have hd_norm : ∀ k, ‖d k‖ = 1 := fun k ↦ by
    dsimp only [d]; split_ifs <;> rw [norm_innerSL_real] <;> norm_num
  obtain ⟨hI_eq, hrun⟩ := cexMGeOne_run_and_I
  refine ⟨d, d, x, isCompact_Icc, convex_Icc (-1) 1,
    strongConvexOn_quad_Icc (fun z ↦ by dsimp only [ψ, σ]; ring),
    (differentiable_id.pow 2).div_const 8,
    by simpa only [add_zero] using convexOn_abs_add_const_Icc (-1) 1 0,
    fun u _ v _ ↦ by simpa only [add_zero] using abs_abs_add_const_sub_le 0 u v,
    by simpa only [← sub_eq_add_neg] using convexOn_abs_add_const_Icc (-1) 1 (-1),
    fun u _ v _ ↦ by simpa only [← sub_eq_add_neg] using abs_abs_add_const_sub_le (-1) u v,
    by dsimp only [Q]; norm_num, by dsimp only [g]; norm_num,
    fun z _ ↦ by change f 0 ≤ f z; dsimp only [f]; simp,
    hN_eq, by rwa [hN_eq, hγ_eq],
    fun k _ ↦ by rw [hd_norm k], fun k _ ↦ by rw [hd_norm k],
    fun z hz ↦ ?_, ?_, ?_⟩
  · rw [bregmanDivergence_quad_eq hψ_half, bregmanDivergence_quad_eq hψ_half, hx1]
    dsimp only [Q, σ] at hz ⊢; nlinarith [hz.1, hz.2]
  · rw [bregmanDivergence_quad_eq hψ_half, hx1]; dsimp only [σ]; norm_num
  · have hsqrt_pow20 : ∀ k : ℕ, (Real.sqrt (k : ℝ)) ^ (20 : ℝ) = (k : ℝ) ^ 10 := fun k ↦ by
      rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show 20 = 2 * 10 by omega, pow_mul, Real.sq_sqrt (Nat.cast_nonneg k)]
    have havg_eq : funcConstrAvg g (19 / 20) γ 20 x N = 29013 / 30037 := by
      rw [hN_eq, hγ_eq, funcConstrAvg_def]
      change weightedAvg (productiveSteps g (19 / 20) x 3)
        (fun k ↦ (canonicalStepSize (1 / 4) 1 k) ^ (-(20 : ℝ))) x = 29013 / 30037
      rw [hI_eq, weightedAvg_canonicalStepSize_rpow (E := ℝ) (σ := 1 / 4) (M := 1)
        (by norm_num) zero_lt_one (s := Finset.Icc 1 3) (fun k hk ↦ (Finset.mem_Icc.mp hk).1) 20 x,
        weightedAvg_def, show Finset.Icc (1 : ℕ) 3 = ({1, 2, 3} : Finset ℕ) by decide]
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
        hsqrt_pow20, smul_eq_mul, hx1, hx2, hx3]
      norm_num
    rw [havg_eq]; dsimp only [f]; norm_num

private noncomputable def cexNegOneTraj : ℕ → ℝ
  | 0 => 6
  | 1 => 6
  | k + 2 =>
      let γk := canonicalStepSize 1 1 (k + 1)
      if k + 1 ≤ 4060 then cexNegOneTraj (k + 1) - γk * (1 / 1000000 : ℝ)
      else cexNegOneTraj (k + 1) - γk

private lemma cexNegOneTraj_one : cexNegOneTraj 1 = 6 := rfl

private lemma cexNegOneTraj_succ {k : ℕ} (hk : 1 ≤ k) :
    cexNegOneTraj (k + 1) =
      if k ≤ 4060 then cexNegOneTraj k - canonicalStepSize 1 1 k * (1 / 1000000 : ℝ)
      else cexNegOneTraj k - canonicalStepSize 1 1 k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m]
  rfl

private lemma cexNegOneTraj_lt_succ {k : ℕ} (hk : 1 ≤ k) :
    cexNegOneTraj (k + 1) < cexNegOneTraj k := by
  have hγ : 0 < canonicalStepSize 1 1 k := canonicalStepSize_pos zero_lt_one zero_lt_one hk
  rw [cexNegOneTraj_succ hk]
  split_ifs
  · linarith [mul_pos hγ (by norm_num : (0 : ℝ) < 1 / 1000000)]
  · linarith

private lemma cexNegOneTraj_strict_anti {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    cexNegOneTraj k < cexNegOneTraj j := by
  have hle : j + 1 ≤ k := Nat.succ_le_of_lt hjk
  clear hjk
  induction k, hle using Nat.le_induction with
  | base => exact cexNegOneTraj_lt_succ hj
  | succ n _ ih => exact (cexNegOneTraj_lt_succ (by omega)).trans ih

private lemma cexNegOneTraj_anti {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    cexNegOneTraj k ≤ cexNegOneTraj j := by
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact le_rfl
  · exact (cexNegOneTraj_strict_anti hj hlt).le

private lemma cexNegOneTraj_bounds :
    (599 : ℝ) / 100 ≤ cexNegOneTraj 4061 ∧
      ∀ k ∈ Finset.Icc 1 4097, (479 : ℝ) / 100 ≤ cexNegOneTraj k ∧ cexNegOneTraj k ≤ 6 := by
  have hγ_le_two : ∀ {k : ℕ}, 1 ≤ k → canonicalStepSize 1 1 k ≤ 2 := by
    intro k hk
    calc
      canonicalStepSize 1 1 k ≤ canonicalStepSize 1 1 1 :=
        canonicalStepSize_anti 1 zero_lt_one le_rfl hk
      _ = Real.sqrt 2 := by rw [canonicalStepSize_def, Nat.cast_one, Real.sqrt_one]; norm_num
      _ ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hγ_le_inv30 : ∀ {k : ℕ}, 4061 ≤ k → canonicalStepSize 1 1 k ≤ 1 / 30 := by
    intro k hk
    rw [canonicalStepSize_def, mul_one, one_mul]
    have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hs60 : (60 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      have hk_real : (3600 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3600 ≤ k)
      rw [show (60 : ℝ) = Real.sqrt (60 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    rw [div_le_iff₀ (by linarith : 0 < Real.sqrt (k : ℝ))]
    calc
      Real.sqrt 2 ≤ 2 := hs2
      _ = (1 / 30 : ℝ) * 60 := by norm_num
      _ ≤ (1 / 30 : ℝ) * Real.sqrt (k : ℝ) := by linarith
  have hfirst : ∀ m : ℕ, m ≤ 4060 →
      6 - (m : ℝ) * (2 / 1000000 : ℝ) ≤ cexNegOneTraj (1 + m) := by
    intro m hm
    induction m with
    | zero => simp [cexNegOneTraj_one]
    | succ n ih =>
      have h1n_le : 1 + n ≤ 4060 := by omega
      have hstep : cexNegOneTraj (1 + (n + 1)) =
          cexNegOneTraj (1 + n) - canonicalStepSize 1 1 (1 + n) * (1 / 1000000 : ℝ) := by
        rw [show 1 + (n + 1) = (1 + n) + 1 by omega, cexNegOneTraj_succ (by omega),
          ite_eq_left h1n_le]
      have hγ_ub : canonicalStepSize 1 1 (1 + n) ≤ 2 := hγ_le_two (by omega)
      rw [hstep, Nat.cast_succ]
      linarith [ih (by omega)]
  have h4061 : (599 : ℝ) / 100 ≤ cexNegOneTraj 4061 := by
    have h := hfirst 4060 le_rfl
    norm_num at h
    linarith
  have hsecond : ∀ m : ℕ,
      cexNegOneTraj 4061 - (m : ℝ) * (1 / 30 : ℝ) ≤ cexNegOneTraj (4061 + m) := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      have hnot : ¬ 4061 + n ≤ 4060 := by omega
      have hstep : cexNegOneTraj (4061 + (n + 1)) =
          cexNegOneTraj (4061 + n) - canonicalStepSize 1 1 (4061 + n) := by
        rw [show 4061 + (n + 1) = (4061 + n) + 1 by omega, cexNegOneTraj_succ (by omega),
          ite_eq_right hnot]
      have hγ_ub : canonicalStepSize 1 1 (4061 + n) ≤ 1 / 30 := hγ_le_inv30 (by omega)
      rw [hstep, Nat.cast_succ]
      linarith
  refine ⟨h4061, fun k hk ↦ ?_⟩
  obtain ⟨hk1, hk_top⟩ := Finset.mem_Icc.mp hk
  refine ⟨?_, cexNegOneTraj_anti le_rfl hk1⟩
  rcases le_or_gt k 4061 with hkle | hkgt
  · linarith [cexNegOneTraj_anti hk1 hkle]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkgt.le
    have hm_le : (m : ℝ) ≤ 36 := by exact_mod_cast (by omega : m ≤ 36)
    linarith [hsecond m]

private lemma cexNegOneTraj_run_and_I :
    let Q : Set ℝ := Set.Icc (-1 / 10 : ℝ) 6
    let ψ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
    let f : ℝ → ℝ := fun z ↦ max 0 z
    let δ : ℝ := 1 / 1000000
    let g : ℝ → ℝ := fun z ↦ max (δ * (z - 59 / 10)) (-z - 1 / 20)
    let ε : ℝ := δ * (cexNegOneTraj 4061 - 59 / 10)
    let γ := canonicalStepSize 1 1
    productiveSteps g ε cexNegOneTraj 4096 = Finset.Icc 4061 4096 ∧
      IsFuncConstrMirrorRun Q ψ f g ε γ γ
        (fun _ ↦ innerSL ℝ 1) (fun _ ↦ innerSL ℝ δ) cexNegOneTraj 4096 := by
  intro Q ψ f δ g ε γ
  obtain ⟨_, hy_bounds⟩ := cexNegOneTraj_bounds
  have hψ_half : ψ = fun z : ℝ ↦ (1 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; dsimp only [ψ]; rw [Real.norm_eq_abs, sq_abs]; ring
  have hγ_comb : ∀ k, combinedStepSize g ε cexNegOneTraj γ γ k = γ k := fun k ↦ by
    rw [combinedStepSize_def]; split_ifs <;> rfl
  have hg_eval : ∀ k ∈ Finset.Icc 1 4096,
      g (cexNegOneTraj k) = δ * (cexNegOneTraj k - 59 / 10) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hyk_lb : (479 : ℝ) / 100 ≤ cexNegOneTraj k :=
      (hy_bounds k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)).1
    exact max_eq_left (by dsimp only [δ]; linarith)
  have hg_le_iff : ∀ k ∈ Finset.Icc 1 4096, g (cexNegOneTraj k) ≤ ε ↔ 4061 ≤ k := by
    intro k hk
    rw [hg_eval k hk]
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    constructor
    · intro hle
      by_contra hlt
      have hgt : cexNegOneTraj 4061 < cexNegOneTraj k :=
        cexNegOneTraj_strict_anti hk1 (by omega)
      dsimp only [ε, δ] at hle
      linarith
    · intro hge
      have hle_y : cexNegOneTraj k ≤ cexNegOneTraj 4061 := cexNegOneTraj_anti (by omega) hge
      dsimp only [ε, δ]
      linarith
  have hI_eq : productiveSteps g ε cexNegOneTraj 4096 = Finset.Icc 4061 4096 := by
    ext k
    rw [mem_productiveSteps_iff]
    refine ⟨fun ⟨hk, hgk⟩ ↦ ?_, fun hk ↦ ?_⟩
    · have h4061 : 4061 ≤ k := (hg_le_iff k hk).mp hgk
      exact Finset.mem_Icc.mpr ⟨h4061, (Finset.mem_Icc.mp hk).2⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      have hk_full : k ∈ Finset.Icc 1 4096 := Finset.mem_Icc.mpr ⟨by omega, h2⟩
      exact ⟨hk_full, (hg_le_iff k hk_full).mpr h1⟩
  refine ⟨hI_eq, (isFuncConstrMirrorRun_def Q ψ f g ε γ γ
    (fun _ ↦ innerSL ℝ 1) (fun _ ↦ innerSL ℝ δ) cexNegOneTraj 4096).mpr ⟨fun k hk ↦ ?_,
    fun k hk ↦ ?_⟩⟩
  · obtain ⟨hlb, hub⟩ := hy_bounds k hk
    exact ⟨by linarith, hub⟩
  · obtain ⟨hk1, hk_top⟩ := Finset.mem_Icc.mp hk
    have hyk_lb : (479 : ℝ) / 100 ≤ cexNegOneTraj k :=
      (hy_bounds k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)).1
    have hy_next_Q : cexNegOneTraj (k + 1) ∈ Q := by
      obtain ⟨hlb, hub⟩ := hy_bounds (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      exact ⟨by linarith, hub⟩
    have hdf_sub : innerSL ℝ 1 ∈ subdiffOn f Q (cexNegOneTraj k) :=
      mem_subdiffOn_max_right (by linarith)
        (by simpa only [one_mul, add_zero] using
          innerSL_mem_subdiffOn_affine Q 1 0 (cexNegOneTraj k))
    have hdg_sub : innerSL ℝ δ ∈ subdiffOn g Q (cexNegOneTraj k) := by
      refine mem_subdiffOn_max_left (by dsimp only [δ]; linarith) ?_
      have haff := innerSL_mem_subdiffOn_affine Q δ (-δ * (59 / 10)) (cexNegOneTraj k)
      convert haff using 2
      ext z; ring
    refine ⟨hdf_sub, hdg_sub, ?_⟩
    have hγk_pos : 0 < γ k := canonicalStepSize_pos zero_lt_one zero_lt_one hk1
    have hγk_ne : γ k ≠ 0 := hγk_pos.ne'
    rw [hγ_comb k]
    rcases le_or_gt 4061 k with hge | hlt
    · have hgk : g (cexNegOneTraj k) ≤ ε := (hg_le_iff k hk).mpr hge
      rw [ite_eq_left hgk]
      have hu : cexNegOneTraj (k + 1) = cexNegOneTraj k - (1 : ℝ) / ((γ k)⁻¹ * 1) := by
        rw [cexNegOneTraj_succ hk1, ite_eq_right (by omega : ¬ k ≤ 4060)]
        dsimp only [γ]; field_simp
      exact isMinOn_bregmanProxObj_quad_Icc zero_lt_one (inv_pos.mpr hγk_pos) hψ_half
        (Or.inl ⟨hy_next_Q, hu⟩)
    · have hgk : ¬ g (cexNegOneTraj k) ≤ ε := fun h ↦ by
        have hge := (hg_le_iff k hk).mp h
        omega
      rw [ite_eq_right hgk]
      have hu : cexNegOneTraj (k + 1) = cexNegOneTraj k - δ / ((γ k)⁻¹ * 1) := by
        rw [cexNegOneTraj_succ hk1, ite_eq_left (by omega : k ≤ 4060)]
        dsimp only [γ, δ]; field_simp
      exact isMinOn_bregmanProxObj_quad_Icc zero_lt_one (inv_pos.mpr hγk_pos) hψ_half
        (Or.inl ⟨hy_next_Q, hu⟩)

/-- **Counterexample to the unamended closed-form `m = -1` bound without the prefix hypothesis**:
on `Q = Set.Icc (-1 / 10) 6` with `ψ(z) = (1 / 2) * z ^ 2` (`σ = 1`), `f(z) = max 0 z` (`Mf = 1`),
`g(z) = max ((1 / 1000000) * (z - 59 / 10)) (-z - 1 / 20)` (`Mg = 1`, `M = 1`), strict Slater
minimizer `xStar = 0` (`g 0 < 0`), `x 1 = 6` (`V_ψ(0, x 1) = 18 = θ1`), `N = 4096`, and common
canonical step size `γf = γg = canonicalStepSize 1 1`, the productive index set is the late block
`I = Finset.Icc 4061 4096` (`|I| = 36`), so `M * (θ1 + 1 + log N) / (√σ * √|I|) < 14 / 3 <
479 / 100 ≤ f xTilde - f 0`. -/
theorem remark_alg3_m_neg_one_unamended_counterexample :
    let Q : Set ℝ := Set.Icc (-1 / 10 : ℝ) 6
    let ψ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * z ^ 2
    let f : ℝ → ℝ := fun z ↦ max 0 z
    let δ : ℝ := 1 / 1000000
    let g : ℝ → ℝ := fun z ↦ max (δ * (z - 59 / 10)) (-z - 1 / 20)
    let M : ℝ := max (1 : ℝ) 1
    let γ := canonicalStepSize 1 1
    let N : ℕ := 4096
    ∃ (ε : ℝ) (df dg : ℕ → StrongDual ℝ ℝ) (x : ℕ → ℝ),
      IsCompact Q ∧ Convex ℝ Q ∧ StrongConvexOn Q 1 ψ ∧ Differentiable ℝ ψ ∧
      ConvexOn ℝ Q f ∧ (∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ 1 * ‖u - v‖) ∧
      ConvexOn ℝ Q g ∧ (∀ u ∈ Q, ∀ v ∈ Q, |g u - g v| ≤ 1 * ‖u - v‖) ∧
      (0 : ℝ) ∈ Q ∧ g 0 < 0 ∧ IsMinOn f {z ∈ Q | g z ≤ 0} 0 ∧
      0 < ε ∧
      IsFuncConstrMirrorRun Q ψ f g ε γ γ df dg x N ∧
      (∀ k ∈ productiveSteps g ε x N, ‖df k‖ ≤ 1) ∧
      (∀ k ∈ nonproductiveSteps g ε x N, ‖dg k‖ ≤ 1) ∧
      (∀ z ∈ Q, bregmanDivergence ψ 0 z ≤ bregmanDivergence ψ 0 (x 1)) ∧
      bregmanDivergence ψ 0 (x 1) = 18 ∧
      (productiveSteps g ε x N).Nonempty ∧
      (let I := productiveSteps g ε x N
       let xTilde := funcConstrAvg g ε γ (-1) x N
       M * ((18 : ℝ) + 1 + Real.log (N : ℝ)) /
         (Real.sqrt 1 * Real.sqrt (I.card : ℝ)) < f xTilde - f 0) := by
  intro Q ψ f δ g M γ N
  obtain ⟨hy4061, hy_bounds⟩ := cexNegOneTraj_bounds
  obtain ⟨hI_eq, hrun⟩ := cexNegOneTraj_run_and_I
  let ε : ℝ := δ * (cexNegOneTraj 4061 - 59 / 10)
  have hψ_half : ψ = fun z : ℝ ↦ (1 : ℝ) * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; dsimp only [ψ]; rw [Real.norm_eq_abs, sq_abs]; ring
  have hf_conv : ConvexOn ℝ Q f :=
    convexOn_max (convexOn_const 0 (convex_Icc (-1 / 10) 6))
      (by simpa only [one_mul, add_zero] using convexOn_affine_Icc (-1 / 10) 6 1 0)
  have hf_lip : ∀ u ∈ Q, ∀ v ∈ Q, |f u - f v| ≤ 1 * ‖u - v‖ := fun u _ v _ ↦ by
    dsimp only [f]
    exact abs_max_sub_max_le (by simp) (by simp [Real.norm_eq_abs])
  have hg1_conv : ConvexOn ℝ Q (fun z : ℝ ↦ δ * (z - 59 / 10)) := by
    have heq : (fun z : ℝ ↦ δ * (z - 59 / 10)) = fun z : ℝ ↦ δ * z + (-δ * (59 / 10)) := by
      ext z; ring
    rw [heq]
    exact convexOn_affine_Icc (-1 / 10) 6 δ (-δ * (59 / 10))
  have hg2_conv : ConvexOn ℝ Q (fun z : ℝ ↦ -z - 1 / 20) := by
    have heq : (fun z : ℝ ↦ -z - 1 / 20) = fun z : ℝ ↦ (-1 : ℝ) * z + (-1 / 20) := by
      ext z; ring
    rw [heq]
    exact convexOn_affine_Icc (-1 / 10) 6 (-1) (-1 / 20)
  have hg_conv : ConvexOn ℝ Q g := convexOn_max hg1_conv hg2_conv
  have hg_lip : ∀ u ∈ Q, ∀ v ∈ Q, |g u - g v| ≤ 1 * ‖u - v‖ := fun u _ v _ ↦ by
    dsimp only [g]
    refine abs_max_sub_max_le ?_ ?_
    · rw [show δ * (u - 59 / 10) - δ * (v - 59 / 10) =
        (δ * u + (-δ * (59 / 10))) - (δ * v + (-δ * (59 / 10))) by ring]
      exact abs_affine_sub_le (c := δ) (d := -δ * (59 / 10)) (M := 1)
        (by dsimp only [δ]; norm_num) u v
    · rw [show (-u - 1 / 20) - (-v - 1 / 20) =
        ((-1 : ℝ) * u + (-1 / 20)) - ((-1 : ℝ) * v + (-1 / 20)) by ring]
      exact abs_affine_sub_le (c := -1) (d := -1 / 20) (M := 1) (by norm_num) u v
  have hI_ne : (productiveSteps g ε cexNegOneTraj N).Nonempty := by
    change (productiveSteps g ε cexNegOneTraj 4096).Nonempty
    rw [hI_eq]
    exact Finset.nonempty_Icc.mpr (by omega)
  refine ⟨ε, fun _ ↦ innerSL ℝ 1, fun _ ↦ innerSL ℝ δ, cexNegOneTraj,
    isCompact_Icc, convex_Icc (-1 / 10) 6,
    strongConvexOn_quad_Icc (fun _ ↦ rfl),
    (differentiable_id.pow 2).const_mul (1 / 2),
    hf_conv, hf_lip, hg_conv, hg_lip,
    by dsimp only [Q]; norm_num,
    by dsimp only [g, δ]; norm_num,
    fun z _ ↦ by change f 0 ≤ f z; dsimp only [f]; simp,
    by dsimp only [ε, δ]; linarith,
    hrun,
    fun _ _ ↦ by rw [norm_innerSL_real]; norm_num,
    fun _ _ ↦ by rw [norm_innerSL_real]; dsimp only [δ]; norm_num,
    fun z hz ↦ ?_,
    by rw [bregmanDivergence_quad_eq hψ_half, cexNegOneTraj_one]; norm_num,
    hI_ne, ?_⟩
  · rw [bregmanDivergence_quad_eq hψ_half, bregmanDivergence_quad_eq hψ_half, cexNegOneTraj_one]
    dsimp only [Q] at hz; nlinarith [hz.1, hz.2]
  · dsimp only
    have hI_card : (productiveSteps g ε cexNegOneTraj N).card = 36 := by
      change (productiveSteps g ε cexNegOneTraj 4096).card = 36
      rw [hI_eq, Nat.card_Icc]
    have hsqrt_card : Real.sqrt ((productiveSteps g ε cexNegOneTraj N).card : ℝ) = 6 := by
      rw [hI_card, Nat.cast_ofNat, show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hw_pos : ∀ k ∈ productiveSteps g ε cexNegOneTraj N, 0 < (γ k) ^ (-(-1 : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1).1
      exact Real.rpow_pos_of_pos (canonicalStepSize_pos zero_lt_one zero_lt_one hk1) _
    have hxTilde_mem : funcConstrAvg g ε γ (-1) cexNegOneTraj N ∈ Set.Icc ((479 : ℝ) / 100) 6 := by
      rw [funcConstrAvg_def]
      refine weightedAvg_mem_of_pos (convex_Icc _ _) hI_ne hw_pos fun k hk ↦ ?_
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp (mem_productiveSteps_iff.mp hk).1
      exact hy_bounds k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
    have hf_gap : (479 : ℝ) / 100 ≤ f (funcConstrAvg g ε γ (-1) cexNegOneTraj N) - f 0 := by
      have hxT_lb : (479 : ℝ) / 100 ≤ funcConstrAvg g ε γ (-1) cexNegOneTraj N := hxTilde_mem.1
      dsimp only [f]
      rw [max_eq_right (by linarith), max_self, sub_zero]
      exact hxT_lb
    have hlog2 : Real.log 2 < 3 / 4 :=
      (Real.log_lt_iff_lt_exp zero_lt_two).mpr
        (by linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)])
    have hlogN : Real.log (N : ℝ) < 9 := by
      dsimp only [N]
      rw [Nat.cast_ofNat, show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num, Real.log_pow]
      norm_num
      linarith
    have hM_eq : M = 1 := by dsimp only [M]; norm_num
    rw [hM_eq, Real.sqrt_one, one_mul, hsqrt_card, one_mul]
    have hlhs : ((18 : ℝ) + 1 + Real.log (N : ℝ)) / 6 < (479 : ℝ) / 100 := by
      calc
        ((18 : ℝ) + 1 + Real.log (N : ℝ)) / 6 < ((18 : ℝ) + 1 + 9) / 6 :=
          div_lt_div_of_pos_right (add_lt_add_right hlogN _) (by norm_num)
        _ < (479 : ℝ) / 100 := by norm_num
    exact hlhs.trans_le hf_gap

end Counterexamples

end Papers.arxiv_2401_04754
