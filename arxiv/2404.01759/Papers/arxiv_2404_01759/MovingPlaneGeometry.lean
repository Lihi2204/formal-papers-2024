module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Anouar Bahrouni, Abdelhakim Sahbani, Ariel Salort,
"Maximum principles and moving planes method for the fractional p(x,·)-Laplacian",
arXiv:2404.01759 (v1), https://arxiv.org/abs/2404.01759.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2404.01759/README.md.
-/

public import Papers.arxiv_2404_01759.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Moving-Plane Kernel Estimates, Nonlinearity Inequalities, and Radial Symmetry

Geometric and analytic estimates needed for the maximum principles and moving-planes symmetry
arguments in Bahrouni–Sahbani–Salort, *Maximum principles and moving planes method for the
fractional `p(x, ·)`-Laplacian* (`arXiv:2404.01759v1`).

1. **Reflected kernel comparison and boundary counterexample**:
   the kernel difference `reflectedKernelDiff` (and coordinate-`0` specialization
   `reflectedKernelDiffCoord`), strict positivity for distinct points in the same open half-space,
   nonnegativity on the closure, and a counterexample showing that strict inequality fails at
   boundary points on the splitting hyperplane.
2. **Hopf-type rescaled kernel lower bound and limit**:
   quantitative lower bound for `reflectedKernelDiff s p ν λ x y / (λ - ⟪x, ν⟫)` and its
   strictly positive convergence along sequences approaching the splitting hyperplane.
3. **Variable-exponent four-term integrand inequalities**:
   monotonicity of `signedPowDiff p₁ p₂` on `[-m, m]` under `1 - 1 / log m ≤ p₁ ≤ p₂` and the
   resulting four-term difference estimates used in the maximum principle.
4. **Hyperplane-symmetry to radial-symmetry criteria**:
   deducing `IsRadiallyDecreasingOrigin` and `IsRadiallySymmetricOrigin` from moving-plane
   inequalities in all unit directions, and deducing `IsRadiallySymmetricAround c` for positive
   decaying functions symmetric across some hyperplane in every unit direction.

## Main declarations

* `Papers.«arxiv-2404.01759».reflectedKernelDiff`,
  `Papers.«arxiv-2404.01759».reflectedKernelDiffCoord`.
* `Papers.«arxiv-2404.01759».not_lemma_3_1_literal_on_closure`,
  `Papers.«arxiv-2404.01759».not_lemma_3_1_literal_witness`,
  `Papers.«arxiv-2404.01759».kernel_gt_reflected_of_mem_leftHalfSpaceDir`,
  `Papers.«arxiv-2404.01759».reflectedKernelDiff_pos`,
  `Papers.«arxiv-2404.01759».reflectedKernelDiff_nonneg_of_mem_closure`,
  `Papers.«arxiv-2404.01759».kernel_gt_reflected_of_mem_leftHalfSpace`,
  `Papers.«arxiv-2404.01759».reflectedKernelDiffCoord_pos`,
  `Papers.«arxiv-2404.01759».reflectedKernelDiffCoord_nonneg_of_mem_closure`.
* `Papers.«arxiv-2404.01759».reflectedKernelDiff_div_dist_ge`,
  `Papers.«arxiv-2404.01759».tendsto_rescaled_kernel_lowerBound`,
  `Papers.«arxiv-2404.01759».eventually_rescaled_kernel_div_dist_ge`.
* `Papers.«arxiv-2404.01759».signedPowDiff`,
  `Papers.«arxiv-2404.01759».monotoneOn_signedPowDiff_Icc`,
  `Papers.«arxiv-2404.01759».signedPow_sub_sub_nonpos`,
  `Papers.«arxiv-2404.01759».fourTerm_signedPow_le_sub`,
  `Papers.«arxiv-2404.01759».fourTerm_signedPow_nonpos`.
* `Papers.«arxiv-2404.01759».isRadiallyDecreasingOrigin_of_movingPlanes`,
  `Papers.«arxiv-2404.01759».isRadiallySymmetricOrigin_of_movingPlanes`,
  `Papers.«arxiv-2404.01759».exists_isRadiallySymmetricAround_of_all_directions`.

## Source correspondence

* `main.tex` (`arXiv:2404.01759v1`):
  * Section 3, Lemma `\ref{le0}` (lines 450–469): `not_lemma_3_1_literal_on_closure`,
    `not_lemma_3_1_literal_witness`, `kernel_gt_reflected_of_mem_leftHalfSpaceDir`,
    `reflectedKernelDiff_pos`, `reflectedKernelDiff_nonneg_of_mem_closure`,
    `kernel_gt_reflected_of_mem_leftHalfSpace`, `reflectedKernelDiffCoord_pos`,
    `reflectedKernelDiffCoord_nonneg_of_mem_closure`.
  * Section 3, Theorem `\ref{le1}` (lines 588–650): `reflectedKernelDiff_div_dist_ge`,
    `tendsto_rescaled_kernel_lowerBound`, `eventually_rescaled_kernel_div_dist_ge`.
  * Section 3, `(3.13)–(3.15)` and `\eqref{s}`–`\eqref{eq103b}` (lines 519–556, 718–739):
    `signedPowDiff`, `monotoneOn_signedPowDiff_Icc`, `signedPow_sub_sub_nonpos`,
    `fourTerm_signedPow_le_sub`, `fourTerm_signedPow_nonpos`.
  * Section 4, Theorems `\ref{th3}` and `\ref{th4}` (lines 818–885):
    `isRadiallyDecreasingOrigin_of_movingPlanes`,
    `isRadiallySymmetricOrigin_of_movingPlanes`,
    `exists_isRadiallySymmetricAround_of_all_directions`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_01759

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

/-! ### Reflected Kernel Comparison and Boundary Counterexample -/

section KernelComparison

variable {N : ℕ}

/-- Difference between the direct kernel `‖x - y‖ ^ (-(N + s p(x, y)))` and the reflected kernel
`‖x - reflectDir ν lam y‖ ^ (-(N + s p(x, reflectDir ν lam y)))`. -/
def reflectedKernelDiff (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ) (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  1 / ‖x - y‖ ^ ((N : ℝ) + s * p (x, y)) -
    1 / ‖x - reflectDir ν lam y‖ ^ ((N : ℝ) + s * p (x, reflectDir ν lam y))

/-- Definitional formula for `reflectedKernelDiff`. -/
theorem reflectedKernelDiff_def (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    reflectedKernelDiff s p ν lam x y =
      1 / ‖x - y‖ ^ ((N : ℝ) + s * p (x, y)) -
        1 / ‖x - reflectDir ν lam y‖ ^ ((N : ℝ) + s * p (x, reflectDir ν lam y)) := rfl

/-- First-coordinate specialization of `reflectedKernelDiff` across `T_λ = {x | x₀ = λ}`. -/
def reflectedKernelDiffCoord [NeZero N] (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (lam : ℝ) (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  reflectedKernelDiff s p (EuclideanSpace.single (0 : Fin N) (1 : ℝ)) lam x y

/-- Definitional formula for `reflectedKernelDiffCoord`. -/
theorem reflectedKernelDiffCoord_def [NeZero N] (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (lam : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    reflectedKernelDiffCoord s p lam x y =
      reflectedKernelDiff s p (EuclideanSpace.single (0 : Fin N) (1 : ℝ)) lam x y := rfl

/-- Expanded formula for `reflectedKernelDiffCoord` in terms of `reflectCoord`. -/
theorem reflectedKernelDiffCoord_eq [NeZero N] (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (lam : ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    reflectedKernelDiffCoord s p lam x y =
      1 / ‖x - y‖ ^ ((N : ℝ) + s * p (x, y)) -
        1 / ‖x - reflectCoord lam y‖ ^ ((N : ℝ) + s * p (x, reflectCoord lam y)) := by
  rw [reflectedKernelDiffCoord_def, reflectedKernelDiff_def, reflectCoord_def]

private theorem norm_single_zero_eq_one [NeZero N] :
    ‖EuclideanSpace.single (0 : Fin N) (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).norm_eq_one 0

/-- Counterexample to the strict kernel comparison on the closure of a bounded domain `Ω` in
`leftHalfSpace 0`: for `Ω = leftHalfSpace 0 ∩ ball 0 1 ⊆ leftHalfSpace 0`, the boundary point `0`
lies in `closure Ω`, and for `y = (-1 / 2) • e₀ ∈ leftHalfSpace 0` (`y ≠ 0`) equality holds
between the direct and reflected kernels rather than strict inequality. -/
theorem not_lemma_3_1_literal_on_closure [NeZero N] {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p) :
    let Ω : Set (EuclideanSpace ℝ (Fin N)) := leftHalfSpace 0 ∩ Metric.ball 0 1
    let y : EuclideanSpace ℝ (Fin N) := (-1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin N) (1 : ℝ)
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ Convex ℝ Ω ∧ Ω ⊆ leftHalfSpace 0 ∧
      (0 : EuclideanSpace ℝ (Fin N)) ∈ closure Ω ∧
      y ∈ leftHalfSpace 0 ∧ (0 : EuclideanSpace ℝ (Fin N)) ≠ y ∧
      1 < 1 / ‖(0 : EuclideanSpace ℝ (Fin N)) - y‖ ^ ((N : ℝ) + s * p (0, y)) ∧
      ¬ (1 / ‖(0 : EuclideanSpace ℝ (Fin N)) - y‖ ^ ((N : ℝ) + s * p (0, y)) >
        1 / ‖(0 : EuclideanSpace ℝ (Fin N)) - reflectCoord 0 y‖ ^
          ((N : ℝ) + s * p (0, reflectCoord 0 y))) := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single (0 : Fin N) (1 : ℝ)
  set Ω : Set (EuclideanSpace ℝ (Fin N)) := leftHalfSpace 0 ∩ Metric.ball 0 1
  let y : EuclideanSpace ℝ (Fin N) := (-1 / 2 : ℝ) • e₀
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_eq_one
  have hH_eq : leftHalfSpace (N := N) 0 = (fun x : EuclideanSpace ℝ (Fin N) ↦ x 0) ⁻¹' Iio 0 := by
    ext x
    simp [mem_leftHalfSpace_iff]
  have hH_open : IsOpen (leftHalfSpace (N := N) 0) := by
    rw [hH_eq]
    exact isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) 0)
  have hΩ_open : IsOpen Ω := hH_open.inter Metric.isOpen_ball
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball.subset Set.inter_subset_right
  have hy_mem_H : y ∈ leftHalfSpace 0 := by
    rw [mem_leftHalfSpace_iff]
    simp only [y, e₀, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one]
    norm_num
  have hy_norm : ‖y‖ = 1 / 2 := by
    simp only [y, norm_smul, Real.norm_eq_abs, he₀, mul_one]
    norm_num
  have hy_mem_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hy_norm]
    norm_num
  have hΩ_ne : Ω.Nonempty := ⟨y, hy_mem_H, hy_mem_ball⟩
  have hH_convex : Convex ℝ (leftHalfSpace (N := N) 0) := by
    intro a ha b hb u v hu hv huv
    rw [mem_leftHalfSpace_iff] at ha hb ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rcases lt_or_eq_of_le hu with hu_pos | rfl
    · have h1 : u * a 0 < 0 := mul_neg_of_pos_of_neg hu_pos ha
      have h2 : v * b 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv hb.le
      linarith
    · have hv1 : v = 1 := by linarith
      simpa [hv1] using hb
  have hΩ_convex : Convex ℝ Ω := hH_convex.inter (convex_ball 0 1)
  have hΩ_sub : Ω ⊆ leftHalfSpace 0 := Set.inter_subset_left
  have hzero_cl : (0 : EuclideanSpace ℝ (Fin N)) ∈ closure Ω := by
    let seq : ℕ → EuclideanSpace ℝ (Fin N) := fun k ↦ (-(1 / ((k : ℝ) + 2))) • e₀
    have hseq_mem : ∀ k, seq k ∈ Ω := by
      intro k
      refine ⟨?_, ?_⟩
      · rw [mem_leftHalfSpace_iff]
        simp only [seq, e₀, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one]
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        linarith [one_div_pos.mpr hk]
      · rw [Metric.mem_ball, dist_zero_right]
        simp only [seq, norm_smul, Real.norm_eq_abs, he₀, mul_one, abs_neg]
        have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        rw [abs_of_pos (one_div_pos.mpr hk), div_lt_one hk]
        linarith
    have hseq_tend : Tendsto seq atTop (𝓝 (0 : EuclideanSpace ℝ (Fin N))) := by
      have hcoef : Tendsto (fun k : ℕ ↦ -(1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
        have ht := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).neg
        have heq : (fun k : ℕ ↦ -(1 / ((k : ℝ) + 2))) =
            fun k : ℕ ↦ -(((fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) ∘ fun a : ℕ ↦ a + 1) k) := by
          ext k
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring
        rw [heq]
        simpa using ht
      simpa [seq] using hcoef.smul_const e₀
    exact mem_closure_of_tendsto hseq_tend (Eventually.of_forall hseq_mem)
  have h0_ne_y : (0 : EuclideanSpace ℝ (Fin N)) ≠ y := by
    intro h
    have hn : ‖(0 : EuclideanSpace ℝ (Fin N))‖ = ‖y‖ := congrArg norm h
    rw [norm_zero, hy_norm] at hn
    norm_num at hn
  have href0 : reflectCoord (N := N) 0 0 = 0 := by
    rw [reflectCoord_eq_self_iff, mem_splittingPlane_iff]
    rfl
  have hnorm_eq : ‖(0 : EuclideanSpace ℝ (Fin N)) - y‖ =
      ‖(0 : EuclideanSpace ℝ (Fin N)) - reflectCoord 0 y‖ := by
    conv_rhs => rw [← href0]
    exact (norm_reflectCoord_sub_reflectCoord 0 0 y).symm
  have hp_eq : p (0, y) = p (0, reflectCoord 0 y) :=
    hp2.eq_of_norm_sub_eq hnorm_eq
  have hgt_one : 1 < 1 / ‖(0 : EuclideanSpace ℝ (Fin N)) - y‖ ^ ((N : ℝ) + s * p (0, y)) := by
    have hnorm0y : ‖(0 : EuclideanSpace ℝ (Fin N)) - y‖ = 1 / 2 := by
      rw [zero_sub, norm_neg, hy_norm]
    have hexp_pos : 0 < (N : ℝ) + s * p (0, y) := by
      have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hp1.dim_pos
      have hs : 0 < s := hp1.s_pos
      have hp0y : 0 < p (0, y) := lt_trans zero_lt_two (hp1.two_lt (0, y))
      positivity
    rw [hnorm0y]
    have hrpow_pos : 0 < (1 / 2 : ℝ) ^ ((N : ℝ) + s * p (0, y)) := by positivity
    have hrpow_lt : (1 / 2 : ℝ) ^ ((N : ℝ) + s * p (0, y)) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) hexp_pos
    exact one_lt_one_div hrpow_pos hrpow_lt
  have hnot : ¬ (1 / ‖(0 : EuclideanSpace ℝ (Fin N)) - y‖ ^ ((N : ℝ) + s * p (0, y)) >
      1 / ‖(0 : EuclideanSpace ℝ (Fin N)) - reflectCoord 0 y‖ ^
        ((N : ℝ) + s * p (0, reflectCoord 0 y))) := by
    rw [hnorm_eq, hp_eq]
    exact lt_irrefl _
  exact ⟨hΩ_open, hΩ_bdd, hΩ_ne, hΩ_convex, hΩ_sub, hzero_cl, hy_mem_H, h0_ne_y, hgt_one, hnot⟩

/-- Non-vacuous concrete `N = 2` witness satisfying both `(P₁)` and `(P₂)` for which
`not_lemma_3_1_literal_on_closure` holds. -/
theorem not_lemma_3_1_literal_witness :
    let s : ℝ := 1 / 2
    let m : ℝ := Real.exp (-2)
    let Q : ℝ → ℝ := fun _ ↦ 3
    let p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 3
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := leftHalfSpace 0 ∩ Metric.ball 0 1
    let y : EuclideanSpace ℝ (Fin 2) := (-1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    IsVarExponentP1Literal s m p ∧ IsVarExponentP1 s m p ∧ IsRadialExponentP2 Q p ∧
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ Convex ℝ Ω ∧ Ω ⊆ leftHalfSpace 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure Ω ∧
      y ∈ leftHalfSpace 0 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ≠ y ∧
      ¬ (1 / ‖(0 : EuclideanSpace ℝ (Fin 2)) - y‖ ^ ((2 : ℝ) + s * p (0, y)) >
        1 / ‖(0 : EuclideanSpace ℝ (Fin 2)) - reflectCoord 0 y‖ ^
          ((2 : ℝ) + s * p (0, reflectCoord 0 y))) := by
  dsimp only
  let s : ℝ := 1 / 2
  let m : ℝ := Real.exp (-2)
  let Q : ℝ → ℝ := fun _ ↦ 3
  let p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 3
  have hrange : Set.range p = ({3} : Set ℝ) := Set.range_const
  have hinf : expLowerBound p = 3 := by
    rw [expLowerBound_def, hrange, csInf_singleton]
  have hsup : expUpperBound p = 3 := by
    rw [expUpperBound_def, hrange, csSup_singleton]
  have hp1_lit : IsVarExponentP1Literal s m p := by
    rw [isVarExponentP1Literal_iff]
    refine ⟨by norm_num, by norm_num, Real.exp_pos (-2), Real.exp_lt_one_iff.mpr (by norm_num),
      continuous_const, fun _ ↦ by norm_num, ⟨0, ?_⟩, ⟨0, ?_⟩, ?_, ?_⟩
    · refine ⟨⟨0, rfl⟩, fun _ hz ↦ ?_⟩
      rcases hz with ⟨w, rfl⟩
      exact le_rfl
    · refine ⟨⟨0, rfl⟩, fun _ hz ↦ ?_⟩
      rcases hz with ⟨w, rfl⟩
      exact le_rfl
    · rw [hinf]
      simp only [m, Real.log_exp]
      norm_num
    · rw [hsup]
      norm_num [s]
  have hp1 : IsVarExponentP1 s m p := hp1_lit.toIsVarExponentP1
  have hp2 : IsRadialExponentP2 Q p := by
    rw [isRadialExponentP2_iff]
    refine ⟨continuousOn_const, fun _ _ ↦ by norm_num, fun _ ↦ rfl, monotoneOn_const, ?_⟩
    intro a ha b _ hab
    exact Real.rpow_lt_rpow ha hab (by norm_num)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, h10⟩ := not_lemma_3_1_literal_on_closure hp1 hp2
  exact ⟨hp1_lit, hp1, hp2, h1, h2, h3, h4, h5, h6, h7, h8, h10⟩

private theorem rpow_kernel_lt_of_lt {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    r₁ ^ ((N : ℝ) + s * Q r₁) < r₂ ^ ((N : ℝ) + s * Q r₂) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  rw [Real.rpow_add hr₁, Real.rpow_add hr₂]
  have hN_lt : r₁ ^ (N : ℝ) < r₂ ^ (N : ℝ) :=
    Real.rpow_lt_rpow hr₁.le hr₁₂ (Nat.cast_pos.mpr hp1.dim_pos)
  have hQ_lt : r₁ ^ Q r₁ < r₂ ^ Q r₂ :=
    hp2.strictMonoOn_rpow hr₁.le hr₂.le hr₁₂
  have hsQ_lt : r₁ ^ (s * Q r₁) < r₂ ^ (s * Q r₂) := by
    rw [mul_comm s (Q r₁), mul_comm s (Q r₂),
      Real.rpow_mul hr₁.le, Real.rpow_mul hr₂.le]
    exact Real.rpow_lt_rpow (Real.rpow_nonneg hr₁.le _) hQ_lt hp1.s_pos
  exact mul_lt_mul'' hN_lt hsQ_lt (Real.rpow_pos_of_pos hr₁ _).le
    (Real.rpow_pos_of_pos hr₁ _).le

private theorem rpow_kernel_le_of_le {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    r₁ ^ ((N : ℝ) + s * Q r₁) ≤ r₂ ^ ((N : ℝ) + s * Q r₂) := by
  rcases eq_or_lt_of_le hr₁₂ with rfl | hlt
  · exact le_rfl
  · exact (rpow_kernel_lt_of_lt hp1 hp2 hr₁ hlt).le

/-- Strict kernel comparison for distinct points in the same open half-space `leftHalfSpaceDir`. -/
theorem kernel_gt_reflected_of_mem_leftHalfSpaceDir {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {x₀ y : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ leftHalfSpaceDir ν lam) (hy : y ∈ leftHalfSpaceDir ν lam) (hne : x₀ ≠ y) :
    1 / ‖x₀ - reflectDir ν lam y‖ ^ ((N : ℝ) + s * p (x₀, reflectDir ν lam y)) <
      1 / ‖x₀ - y‖ ^ ((N : ℝ) + s * p (x₀, y)) := by
  have hr₁ : 0 < ‖x₀ - y‖ := norm_sub_pos_iff.mpr hne
  have hr₁₂ : ‖x₀ - y‖ < ‖x₀ - reflectDir ν lam y‖ :=
    norm_sub_lt_norm_sub_reflectDir hν lam hx₀ hy
  have hpow : ‖x₀ - y‖ ^ ((N : ℝ) + s * Q ‖x₀ - y‖) <
      ‖x₀ - reflectDir ν lam y‖ ^ ((N : ℝ) + s * Q ‖x₀ - reflectDir ν lam y‖) :=
    rpow_kernel_lt_of_lt hp1 hp2 hr₁ hr₁₂
  rw [hp2.eq_apply (x₀, y), hp2.eq_apply (x₀, reflectDir ν lam y)]
  exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hr₁ _) hpow

/-- Strict positivity of `reflectedKernelDiff` for distinct points in `leftHalfSpaceDir`. -/
theorem reflectedKernelDiff_pos {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {x₀ y : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ leftHalfSpaceDir ν lam) (hy : y ∈ leftHalfSpaceDir ν lam) (hne : x₀ ≠ y) :
    0 < reflectedKernelDiff s p ν lam x₀ y := by
  rw [reflectedKernelDiff_def]
  exact sub_pos.mpr (kernel_gt_reflected_of_mem_leftHalfSpaceDir hp1 hp2 hν lam hx₀ hy hne)

/-- Nonnegativity of `reflectedKernelDiff` when `x₀ ∈ closure (leftHalfSpaceDir ν lam)` and
`y ∈ leftHalfSpaceDir ν lam` with `x₀ ≠ y`. -/
theorem reflectedKernelDiff_nonneg_of_mem_closure {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {x₀ y : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ closure (leftHalfSpaceDir ν lam)) (hy : y ∈ leftHalfSpaceDir ν lam)
    (hne : x₀ ≠ y) :
    0 ≤ reflectedKernelDiff s p ν lam x₀ y := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin N) | inner ℝ x ν ≤ lam} :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hsub : leftHalfSpaceDir ν lam ⊆ {x : EuclideanSpace ℝ (Fin N) | inner ℝ x ν ≤ lam} :=
    fun x hx ↦ (mem_leftHalfSpaceDir_iff _ _ _ |>.mp hx).le
  have hx₀_le : inner ℝ x₀ ν ≤ lam := (closure_minimal hsub hclosed) hx₀
  have hsq_nonneg : 0 ≤ 4 * (lam - inner ℝ x₀ ν) * (lam - inner ℝ y ν) := by
    have hx' : 0 ≤ lam - inner ℝ x₀ ν := sub_nonneg.mpr hx₀_le
    have hy' : 0 ≤ lam - inner ℝ y ν := (sub_pos.mpr (mem_leftHalfSpaceDir_iff _ _ _ |>.mp hy)).le
    positivity
  have hsq : ‖x₀ - y‖ ^ 2 ≤ ‖x₀ - reflectDir ν lam y‖ ^ 2 := by
    linarith [norm_sub_reflectDir_sq_sub hν lam x₀ y]
  have hr₁₂ : ‖x₀ - y‖ ≤ ‖x₀ - reflectDir ν lam y‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hr₁ : 0 < ‖x₀ - y‖ := norm_sub_pos_iff.mpr hne
  have hpow : ‖x₀ - y‖ ^ ((N : ℝ) + s * Q ‖x₀ - y‖) ≤
      ‖x₀ - reflectDir ν lam y‖ ^ ((N : ℝ) + s * Q ‖x₀ - reflectDir ν lam y‖) :=
    rpow_kernel_le_of_le hp1 hp2 hr₁ hr₁₂
  rw [reflectedKernelDiff_def, hp2.eq_apply (x₀, y), hp2.eq_apply (x₀, reflectDir ν lam y)]
  exact sub_nonneg.mpr (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hr₁ _) hpow)

/-- Coordinate-`0` strict kernel comparison for distinct points in `leftHalfSpace lam`. -/
theorem kernel_gt_reflected_of_mem_leftHalfSpace [NeZero N] {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p) (lam : ℝ)
    {x₀ y : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ leftHalfSpace lam) (hy : y ∈ leftHalfSpace lam) (hne : x₀ ≠ y) :
    1 / ‖x₀ - reflectCoord lam y‖ ^ ((N : ℝ) + s * p (x₀, reflectCoord lam y)) <
      1 / ‖x₀ - y‖ ^ ((N : ℝ) + s * p (x₀, y)) := by
  rw [reflectCoord_def]
  exact kernel_gt_reflected_of_mem_leftHalfSpaceDir hp1 hp2 norm_single_zero_eq_one lam
    (by simpa [leftHalfSpace_def] using hx₀) (by simpa [leftHalfSpace_def] using hy) hne

/-- Coordinate-`0` strict positivity of `reflectedKernelDiffCoord` for distinct points in
`leftHalfSpace lam`. -/
theorem reflectedKernelDiffCoord_pos [NeZero N] {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p) (lam : ℝ)
    {x₀ y : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ leftHalfSpace lam) (hy : y ∈ leftHalfSpace lam) (hne : x₀ ≠ y) :
    0 < reflectedKernelDiffCoord s p lam x₀ y := by
  rw [reflectedKernelDiffCoord_def]
  exact reflectedKernelDiff_pos hp1 hp2 norm_single_zero_eq_one lam
    (by simpa [leftHalfSpace_def] using hx₀) (by simpa [leftHalfSpace_def] using hy) hne

/-- Coordinate-`0` nonnegativity of `reflectedKernelDiffCoord` for
`x₀ ∈ closure (leftHalfSpace lam)` and `y ∈ leftHalfSpace lam` with `x₀ ≠ y`. -/
theorem reflectedKernelDiffCoord_nonneg_of_mem_closure [NeZero N] {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p) (lam : ℝ)
    {x₀ y : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ closure (leftHalfSpace lam)) (hy : y ∈ leftHalfSpace lam) (hne : x₀ ≠ y) :
    0 ≤ reflectedKernelDiffCoord s p lam x₀ y := by
  rw [reflectedKernelDiffCoord_def]
  exact reflectedKernelDiff_nonneg_of_mem_closure hp1 hp2 norm_single_zero_eq_one lam
    (by simpa [leftHalfSpace_def] using hx₀) (by simpa [leftHalfSpace_def] using hy) hne

end KernelComparison

/-! ### Hopf-Type Rescaled Kernel Lower Bound and Limit -/

section HopfKernelLowerBound

variable {N : ℕ}

/-- Quantitative Hopf-type lower bound on `reflectedKernelDiff s p ν lam x y / (lam - ⟪x, ν⟫)`
for distinct points `x, y ∈ leftHalfSpaceDir ν lam`. -/
theorem reflectedKernelDiff_div_dist_ge {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ leftHalfSpaceDir ν lam) (hy : y ∈ leftHalfSpaceDir ν lam) (hne : x ≠ y) :
    4 * (N : ℝ) * (lam - inner ℝ y ν) /
        (‖x - y‖ ^ (s * Q ‖x - y‖) * ‖x - reflectDir ν lam y‖ ^ (N + 1) *
          (‖x - y‖ + ‖x - reflectDir ν lam y‖)) ≤
      reflectedKernelDiff s p ν lam x y / (lam - inner ℝ x ν) := by
  set r₁ : ℝ := ‖x - y‖
  set r₂ : ℝ := ‖x - reflectDir ν lam y‖
  set dx : ℝ := lam - inner ℝ x ν
  set dy : ℝ := lam - inner ℝ y ν
  have hdx : 0 < dx := sub_pos.mpr (mem_leftHalfSpaceDir_iff _ _ _ |>.mp hx)
  have hdy : 0 < dy := sub_pos.mpr (mem_leftHalfSpaceDir_iff _ _ _ |>.mp hy)
  have hr₁ : 0 < r₁ := norm_sub_pos_iff.mpr hne
  have hr₁₂ : r₁ < r₂ := norm_sub_lt_norm_sub_reflectDir hν lam hx hy
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hrN_pos : 0 < r₁ ^ N := pow_pos hr₁ N
  have hr2N_pos : 0 < r₂ ^ N := pow_pos hr₂ N
  have hq₁_pos : 0 < r₁ ^ (s * Q r₁) := Real.rpow_pos_of_pos hr₁ _
  have hq₂_pos : 0 < r₂ ^ (s * Q r₂) := Real.rpow_pos_of_pos hr₂ _
  have hsplit : reflectedKernelDiff s p ν lam x y =
      (1 / r₁ ^ (s * Q r₁)) * (1 / r₁ ^ N - 1 / r₂ ^ N) +
        (1 / r₂ ^ N) * (1 / r₁ ^ (s * Q r₁) - 1 / r₂ ^ (s * Q r₂)) := by
    rw [reflectedKernelDiff_def, hp2.eq_apply (x, y), hp2.eq_apply (x, reflectDir ν lam y),
      Real.rpow_add hr₁, Real.rpow_add hr₂, Real.rpow_natCast, Real.rpow_natCast]
    field_simp
    ring
  have hsecond : 0 ≤ (1 / r₂ ^ N) * (1 / r₁ ^ (s * Q r₁) - 1 / r₂ ^ (s * Q r₂)) := by
    have hQ_lt : r₁ ^ Q r₁ < r₂ ^ Q r₂ := hp2.strictMonoOn_rpow hr₁.le hr₂.le hr₁₂
    have hsQ_lt : r₁ ^ (s * Q r₁) < r₂ ^ (s * Q r₂) := by
      rw [mul_comm s (Q r₁), mul_comm s (Q r₂),
        Real.rpow_mul hr₁.le, Real.rpow_mul hr₂.le]
      exact Real.rpow_lt_rpow (Real.rpow_nonneg hr₁.le _) hQ_lt hp1.s_pos
    exact mul_nonneg (one_div_nonneg.mpr hr2N_pos.le)
      (sub_nonneg.mpr (one_div_le_one_div_of_le hq₁_pos hsQ_lt.le))
  have hpow_diff : (r₂ - r₁) * (N : ℝ) * r₁ ^ (N - 1) ≤ r₂ ^ N - r₁ ^ N := by
    have hgeom : (r₂ - r₁) * ∑ k ∈ Finset.range N, r₂ ^ k * r₁ ^ (N - 1 - k) = r₂ ^ N - r₁ ^ N := by
      rw [mul_comm]
      exact geom_sum₂_mul r₂ r₁ N
    have hsum : (N : ℝ) * r₁ ^ (N - 1) ≤ ∑ k ∈ Finset.range N, r₂ ^ k * r₁ ^ (N - 1 - k) := by
      have hconst : ∑ _k ∈ Finset.range N, r₁ ^ (N - 1) = (N : ℝ) * r₁ ^ (N - 1) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [← hconst]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_le : k ≤ N - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
      calc
        r₁ ^ (N - 1) = r₁ ^ k * r₁ ^ (N - 1 - k) := by
          rw [← pow_add, Nat.add_sub_cancel' hk_le]
        _ ≤ r₂ ^ k * r₁ ^ (N - 1 - k) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₁.le hr₁₂.le k) (pow_nonneg hr₁.le _)
    rw [← hgeom, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hr₁₂.le)
  have hfirst_pow : (N : ℝ) * (r₂ - r₁) / r₂ ^ (N + 1) ≤ 1 / r₁ ^ N - 1 / r₂ ^ N := by
    have hN1 : 1 ≤ N := hp1.one_le_dim
    have hr1_split : r₁ ^ N = r₁ * r₁ ^ (N - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ']
    have hsub_eq : 1 / r₁ ^ N - 1 / r₂ ^ N = (r₂ ^ N - r₁ ^ N) / (r₁ ^ N * r₂ ^ N) := by
      field_simp
    have hstep1 : (N : ℝ) * (r₂ - r₁) / (r₁ * r₂ ^ N) ≤ (r₂ ^ N - r₁ ^ N) / (r₁ ^ N * r₂ ^ N) := by
      nth_rw 2 [hr1_split]
      have hnum : (N : ℝ) * (r₂ - r₁) / (r₁ * r₂ ^ N) =
          ((r₂ - r₁) * (N : ℝ) * r₁ ^ (N - 1)) / (r₁ * r₁ ^ (N - 1) * r₂ ^ N) := by
        have hpow_ne : r₁ ^ (N - 1) ≠ 0 := (pow_pos hr₁ _).ne'
        field_simp
      rw [hnum]
      exact div_le_div_of_nonneg_right hpow_diff (by positivity)
    have hstep2 : (N : ℝ) * (r₂ - r₁) / r₂ ^ (N + 1) ≤ (N : ℝ) * (r₂ - r₁) / (r₁ * r₂ ^ N) := by
      have hden : r₁ * r₂ ^ N ≤ r₂ ^ (N + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hr₁₂.le hr2N_pos.le
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    exact hstep2.trans (hstep1.trans_eq hsub_eq.symm)
  have hsq_diff : (r₂ - r₁) * (r₁ + r₂) = 4 * dx * dy := by
    have hsq := norm_sub_reflectDir_sq_sub hν lam x y
    change r₂ ^ 2 - r₁ ^ 2 = 4 * dx * dy at hsq
    linarith
  have hsub_r : r₂ - r₁ = 4 * dx * dy / (r₁ + r₂) := by
    have hsum_pos : 0 < r₁ + r₂ := add_pos hr₁ hr₂
    field_simp [hsum_pos.ne']
    linarith
  have hker_ge : (1 / r₁ ^ (s * Q r₁)) * ((N : ℝ) * (r₂ - r₁) / r₂ ^ (N + 1)) ≤
      reflectedKernelDiff s p ν lam x y := by
    rw [hsplit]
    linarith [mul_le_mul_of_nonneg_left hfirst_pow (one_div_nonneg.mpr hq₁_pos.le)]
  have hdiv : (1 / r₁ ^ (s * Q r₁)) * ((N : ℝ) * (r₂ - r₁) / r₂ ^ (N + 1)) / dx ≤
      reflectedKernelDiff s p ν lam x y / dx :=
    div_le_div_of_nonneg_right hker_ge hdx.le
  refine le_trans (le_of_eq ?_) hdiv
  rw [hsub_r]
  have hsum_ne : r₁ + r₂ ≠ 0 := (add_pos hr₁ hr₂).ne'
  have hr2p_ne : r₂ ^ (N + 1) ≠ 0 := (pow_pos hr₂ (N + 1)).ne'
  field_simp [hdx.ne', hq₁_pos.ne', hr2p_ne, hsum_ne]

/-- Convergence and positivity of the Hopf-type rescaled kernel lower bound as `λ_k → λ₀` and
`x_k → x₀ ∈ T_{λ₀}` for `y ∈ H_{λ₀}`. -/
theorem tendsto_rescaled_kernel_lowerBound {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) {lam₀ : ℝ}
    {lk : ℕ → ℝ} (hlk : Tendsto lk atTop (𝓝 lam₀))
    {xk : ℕ → EuclideanSpace ℝ (Fin N)}
    {x₀ y : EuclideanSpace ℝ (Fin N)}
    (hxk : Tendsto xk atTop (𝓝 x₀))
    (hx₀ : x₀ ∈ splittingPlaneDir ν lam₀) (hy : y ∈ leftHalfSpaceDir ν lam₀) :
    Tendsto
        (fun k ↦ 4 * (N : ℝ) * (lk k - inner ℝ y ν) /
          (‖xk k - y‖ ^ (s * Q ‖xk k - y‖) *
            ‖xk k - reflectDir ν (lk k) y‖ ^ (N + 1) *
            (‖xk k - y‖ + ‖xk k - reflectDir ν (lk k) y‖)))
        atTop
        (𝓝 (2 * (N : ℝ) * (lam₀ - inner ℝ y ν) /
          ‖x₀ - y‖ ^ ((N : ℝ) + 2 + s * Q ‖x₀ - y‖))) ∧
      0 < 2 * (N : ℝ) * (lam₀ - inner ℝ y ν) /
        ‖x₀ - y‖ ^ ((N : ℝ) + 2 + s * Q ‖x₀ - y‖) := by
  have hx₀_in : inner ℝ x₀ ν = lam₀ := (mem_splittingPlaneDir_iff _ _ _).mp hx₀
  have hy_in : inner ℝ y ν < lam₀ := (mem_leftHalfSpaceDir_iff _ _ _).mp hy
  have hne : x₀ ≠ y := by
    intro h
    rw [h] at hx₀_in
    linarith
  have hd_pos : 0 < ‖x₀ - y‖ := norm_sub_pos_iff.mpr hne
  have hnorm_ref : ‖x₀ - reflectDir ν lam₀ y‖ = ‖x₀ - y‖ := by
    have hsq := norm_sub_reflectDir_sq_sub hν lam₀ x₀ y
    rw [hx₀_in, sub_self, mul_zero, zero_mul, sub_eq_zero] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have htend_r1 : Tendsto (fun k ↦ ‖xk k - y‖) atTop (𝓝 ‖x₀ - y‖) :=
    (hxk.sub_const y).norm
  have htend_ref : Tendsto (fun k ↦ reflectDir ν (lk k) y) atTop (𝓝 (reflectDir ν lam₀ y)) := by
    have hcont : Continuous (fun lam : ℝ ↦ reflectDir ν lam y) := by
      simp only [reflectDir_def]
      exact continuous_const.add
        ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const)
    exact (hcont.tendsto lam₀).comp hlk
  have htend_r2 : Tendsto (fun k ↦ ‖xk k - reflectDir ν (lk k) y‖) atTop (𝓝 ‖x₀ - y‖) := by
    rw [← hnorm_ref]
    exact (hxk.sub htend_ref).norm
  have hQ_cont : ContinuousAt Q ‖x₀ - y‖ :=
    hp2.continuousOn.continuousAt (Ici_mem_nhds hd_pos)
  have htend_Q : Tendsto (fun k ↦ s * Q ‖xk k - y‖) atTop (𝓝 (s * Q ‖x₀ - y‖)) :=
    (hQ_cont.tendsto.comp htend_r1).const_mul s
  have htend_rpow : Tendsto (fun k ↦ ‖xk k - y‖ ^ (s * Q ‖xk k - y‖)) atTop
      (𝓝 (‖x₀ - y‖ ^ (s * Q ‖x₀ - y‖))) :=
    htend_r1.rpow htend_Q (Or.inl hd_pos.ne')
  have htend_pow : Tendsto (fun k ↦ ‖xk k - reflectDir ν (lk k) y‖ ^ (N + 1)) atTop
      (𝓝 (‖x₀ - y‖ ^ (N + 1))) :=
    htend_r2.pow (N + 1)
  have htend_sum : Tendsto (fun k ↦ ‖xk k - y‖ + ‖xk k - reflectDir ν (lk k) y‖) atTop
      (𝓝 (‖x₀ - y‖ + ‖x₀ - y‖)) :=
    htend_r1.add htend_r2
  have htend_num : Tendsto (fun k ↦ 4 * (N : ℝ) * (lk k - inner ℝ y ν)) atTop
      (𝓝 (4 * (N : ℝ) * (lam₀ - inner ℝ y ν))) :=
    (hlk.sub_const (inner ℝ y ν)).const_mul (4 * (N : ℝ))
  have htend_den : Tendsto
      (fun k ↦ ‖xk k - y‖ ^ (s * Q ‖xk k - y‖) *
        ‖xk k - reflectDir ν (lk k) y‖ ^ (N + 1) *
        (‖xk k - y‖ + ‖xk k - reflectDir ν (lk k) y‖))
      atTop
      (𝓝 (‖x₀ - y‖ ^ (s * Q ‖x₀ - y‖) * ‖x₀ - y‖ ^ (N + 1) * (‖x₀ - y‖ + ‖x₀ - y‖))) :=
    (htend_rpow.mul htend_pow).mul htend_sum
  have hden_eq : ‖x₀ - y‖ ^ (s * Q ‖x₀ - y‖) * ‖x₀ - y‖ ^ (N + 1) * (‖x₀ - y‖ + ‖x₀ - y‖) =
      2 * ‖x₀ - y‖ ^ ((N : ℝ) + 2 + s * Q ‖x₀ - y‖) := by
    rw [Real.rpow_add hd_pos, Real.rpow_add hd_pos, Real.rpow_natCast,
      show (‖x₀ - y‖ : ℝ) ^ (2 : ℝ) = ‖x₀ - y‖ ^ (2 : ℕ) by norm_cast]
    rw [pow_succ']
    ring
  have hden_pos : 0 < 2 * ‖x₀ - y‖ ^ ((N : ℝ) + 2 + s * Q ‖x₀ - y‖) :=
    mul_pos zero_lt_two (Real.rpow_pos_of_pos hd_pos _)
  have htend_div : Tendsto
      (fun k ↦ 4 * (N : ℝ) * (lk k - inner ℝ y ν) /
        (‖xk k - y‖ ^ (s * Q ‖xk k - y‖) *
          ‖xk k - reflectDir ν (lk k) y‖ ^ (N + 1) *
          (‖xk k - y‖ + ‖xk k - reflectDir ν (lk k) y‖)))
      atTop
      (𝓝 (4 * (N : ℝ) * (lam₀ - inner ℝ y ν) /
        (2 * ‖x₀ - y‖ ^ ((N : ℝ) + 2 + s * Q ‖x₀ - y‖)))) :=
    htend_num.div (hden_eq ▸ htend_den) hden_pos.ne'
  have hlim_eq : 4 * (N : ℝ) * (lam₀ - inner ℝ y ν) /
      (2 * ‖x₀ - y‖ ^ ((N : ℝ) + 2 + s * Q ‖x₀ - y‖)) =
      2 * (N : ℝ) * (lam₀ - inner ℝ y ν) /
        ‖x₀ - y‖ ^ ((N : ℝ) + 2 + s * Q ‖x₀ - y‖) := by
    ring
  have hpos : 0 < 2 * (N : ℝ) * (lam₀ - inner ℝ y ν) /
      ‖x₀ - y‖ ^ ((N : ℝ) + 2 + s * Q ‖x₀ - y‖) := by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hp1.dim_pos
    have hdiff_pos : 0 < lam₀ - inner ℝ y ν := sub_pos.mpr hy_in
    exact div_pos (by positivity) (Real.rpow_pos_of_pos hd_pos _)
  exact ⟨hlim_eq ▸ htend_div, hpos⟩

/-- Eventual positive uniform lower bound on `reflectedKernelDiff s p ν (lk k) (xk k) y /
(lk k - ⟪xk k, ν⟫)` when `xk k ∈ leftHalfSpaceDir ν (lk k)` converges to `x₀ ∈ T_{λ₀}`. -/
theorem eventually_rescaled_kernel_div_dist_ge {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) {lam₀ : ℝ}
    {lk : ℕ → ℝ} (hlk : Tendsto lk atTop (𝓝 lam₀))
    {xk : ℕ → EuclideanSpace ℝ (Fin N)}
    (hxk_mem : ∀ k, xk k ∈ leftHalfSpaceDir ν (lk k))
    {x₀ y : EuclideanSpace ℝ (Fin N)}
    (hxk : Tendsto xk atTop (𝓝 x₀))
    (hx₀ : x₀ ∈ splittingPlaneDir ν lam₀) (hy : y ∈ leftHalfSpaceDir ν lam₀) :
    ∀ᶠ k in atTop,
      (N : ℝ) * (lam₀ - inner ℝ y ν) / ‖x₀ - y‖ ^ ((N : ℝ) + 2 + s * Q ‖x₀ - y‖) ≤
        reflectedKernelDiff s p ν (lk k) (xk k) y / (lk k - inner ℝ (xk k) ν) := by
  obtain ⟨htend, hL_pos⟩ :=
    tendsto_rescaled_kernel_lowerBound hp1 hp2 hν hlk hxk hx₀ hy
  set L : ℝ := 2 * (N : ℝ) * (lam₀ - inner ℝ y ν) / ‖x₀ - y‖ ^ ((N : ℝ) + 2 + s * Q ‖x₀ - y‖)
  have hev_lb : ∀ᶠ k in atTop,
      L / 2 ≤ 4 * (N : ℝ) * (lk k - inner ℝ y ν) /
        (‖xk k - y‖ ^ (s * Q ‖xk k - y‖) *
          ‖xk k - reflectDir ν (lk k) y‖ ^ (N + 1) *
          (‖xk k - y‖ + ‖xk k - reflectDir ν (lk k) y‖)) :=
    htend.eventually (Ici_mem_nhds (half_lt_self hL_pos))
  have hy_in : inner ℝ y ν < lam₀ := (mem_leftHalfSpaceDir_iff _ _ _).mp hy
  have hev_hy : ∀ᶠ k in atTop, y ∈ leftHalfSpaceDir ν (lk k) := by
    have h1 : ∀ᶠ k in atTop, inner ℝ y ν < lk k := hlk.eventually (Ioi_mem_nhds hy_in)
    filter_upwards [h1] with k hk
    exact (mem_leftHalfSpaceDir_iff _ _ _).mpr hk
  have hx₀_in : inner ℝ x₀ ν = lam₀ := (mem_splittingPlaneDir_iff _ _ _).mp hx₀
  have hne₀ : x₀ ≠ y := by
    intro h
    rw [h] at hx₀_in
    linarith
  have hev_ne : ∀ᶠ k in atTop, xk k ≠ y :=
    hxk.eventually (isOpen_ne.mem_nhds hne₀)
  have hL_half : L / 2 =
      (N : ℝ) * (lam₀ - inner ℝ y ν) / ‖x₀ - y‖ ^ ((N : ℝ) + 2 + s * Q ‖x₀ - y‖) := by
    dsimp [L]
    ring
  rw [← hL_half]
  filter_upwards [hev_lb, hev_hy, hev_ne] with k hlb hyk hnek
  exact hlb.trans (reflectedKernelDiff_div_dist_ge hp1 hp2 hν (lk k) (hxk_mem k) hyk hnek)

end HopfKernelLowerBound

/-! ### Variable-Exponent Four-Term Integrand Inequalities -/

section FourTermSignedPow

/-- Difference `|t| ^ (p₁ - 2) * t - |t| ^ (p₂ - 2) * t` of two signed power nonlinearities. -/
def signedPowDiff (p₁ p₂ t : ℝ) : ℝ :=
  signedPow p₁ t - signedPow p₂ t

/-- Definitional formula for `signedPowDiff`. -/
theorem signedPowDiff_def (p₁ p₂ t : ℝ) :
    signedPowDiff p₁ p₂ t = signedPow p₁ t - signedPow p₂ t := rfl

@[simp, grind =]
theorem signedPowDiff_zero (p₁ p₂ : ℝ) : signedPowDiff p₁ p₂ 0 = 0 := by
  simp [signedPowDiff_def]

@[simp, grind =]
theorem signedPowDiff_neg (p₁ p₂ t : ℝ) :
    signedPowDiff p₁ p₂ (-t) = -signedPowDiff p₁ p₂ t := by
  simp [signedPowDiff_def]
  ring

@[simp, grind =]
theorem signedPowDiff_self (p₁ t : ℝ) : signedPowDiff p₁ p₁ t = 0 := by
  simp [signedPowDiff_def]

private theorem deriv_signedPowDiff_nonneg {m p₁ p₂ x : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (hp1_2 : 2 < p₁)
    (hlog : 1 - 1 / Real.log m ≤ p₁) (hp12 : p₁ ≤ p₂)
    (hx : x ∈ Set.Icc (-m) m) :
    0 ≤ (p₁ - 1) * |x| ^ (p₁ - 2) - (p₂ - 1) * |x| ^ (p₂ - 2) := by
  have hp2_2 : 2 < p₂ := hp1_2.trans_le hp12
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [Real.zero_rpow (by linarith : p₁ - 2 ≠ 0), Real.zero_rpow (by linarith : p₂ - 2 ≠ 0)]
  · set a : ℝ := |x|
    have ha0 : 0 < a := abs_pos.mpr hx0
    have ham : a ≤ m := abs_le.mpr hx
    let h : ℝ → ℝ := fun t ↦ (t - 1) * a ^ (t - 2)
    have hh_deriv : ∀ t : ℝ,
        HasDerivAt h (a ^ (t - 2) * (1 + (t - 1) * Real.log a)) t := by
      intro t
      have h1 : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have h2 : HasDerivAt (fun u : ℝ ↦ a ^ (u - 2)) (a ^ (t - 2) * Real.log a) t := by
        have heq : (fun u : ℝ ↦ a ^ (u - 2)) = fun u : ℝ ↦ Real.exp (Real.log a * (u - 2)) := by
          ext u
          rw [Real.rpow_def_of_pos ha0]
        rw [heq]
        have hexp := ((hasDerivAt_id t).sub_const 2 |>.const_mul (Real.log a)).exp
        refine hexp.congr_deriv ?_
        dsimp only [id_eq]
        rw [← Real.rpow_def_of_pos ha0]
        ring
      refine (h1.mul h2).congr_deriv ?_
      ring
    have hanti : AntitoneOn h (Set.Ici (1 - 1 / Real.log m)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _)
        (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have ht_ge : 1 - 1 / Real.log m ≤ t := interior_subset ht
      rw [(hh_deriv t).deriv]
      have hlogm_neg : Real.log m < 0 := Real.log_neg hm0 hm1
      have hloga_le : Real.log a ≤ Real.log m := Real.log_le_log ha0 ham
      have ht1_pos : 0 < t - 1 := by
        have hinv_neg : 1 / Real.log m < 0 := div_neg_of_pos_of_neg zero_lt_one hlogm_neg
        linarith
      have hmul1 : (t - 1) * Real.log a ≤ (t - 1) * Real.log m :=
        mul_le_mul_of_nonneg_left hloga_le ht1_pos.le
      have hmul2 : (t - 1) * Real.log m ≤ (-1 / Real.log m) * Real.log m := by
        have hle : -1 / Real.log m ≤ t - 1 := by
          rw [neg_div]
          linarith
        exact mul_le_mul_of_nonpos_right hle hlogm_neg.le
      have hmul_eq : (-1 / Real.log m) * Real.log m = -1 := by
        field_simp [hlogm_neg.ne]
      have hnonpos : 1 + (t - 1) * Real.log a ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos ha0 _).le hnonpos
    have hle : h p₂ ≤ h p₁ := hanti hlog (hlog.trans hp12) hp12
    exact sub_nonneg.mpr hle

/-- On `Set.Icc (-m) m`, `signedPowDiff p₁ p₂` is monotone whenever `0 < m < 1` and
`1 - 1 / Real.log m ≤ p₁ ≤ p₂` with `2 < p₁`. -/
theorem monotoneOn_signedPowDiff_Icc {m p₁ p₂ : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (hp1_2 : 2 < p₁)
    (hlog : 1 - 1 / Real.log m ≤ p₁) (hp12 : p₁ ≤ p₂) :
    MonotoneOn (signedPowDiff p₁ p₂) (Set.Icc (-m) m) := by
  have hp2_2 : 2 < p₂ := hp1_2.trans_le hp12
  have hderiv : ∀ x : ℝ,
      HasDerivAt (signedPowDiff p₁ p₂)
        ((p₁ - 1) * |x| ^ (p₁ - 2) - (p₂ - 1) * |x| ^ (p₂ - 2)) x := by
    intro x
    exact (hasDerivAt_signedPow hp1_2 x).sub (hasDerivAt_signedPow hp2_2 x)
  refine monotoneOn_of_deriv_nonneg (convex_Icc (-m) m)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(hderiv x).deriv]
  exact deriv_signedPowDiff_nonneg hm0 hm1 hp1_2 hlog hp12 (interior_subset hx)

/-- Monotonicity bound `signedPow r (a - c) - signedPow r (b - c) ≤ 0` for `1 < r` and `a ≤ b`. -/
theorem signedPow_sub_sub_nonpos {r a b c : ℝ} (hr : 1 < r) (hab : a ≤ b) :
    signedPow r (a - c) - signedPow r (b - c) ≤ 0 :=
  sub_nonpos.mpr (monotone_signedPow hr (sub_le_sub_right hab c))

/-- Variable-exponent four-term integrand comparison: under `ux, uxl, uy, uyl ∈ [0, m]`,
`uxl ≤ ux`, and `uxl - ux ≤ uyl - uy`, the four-term signed-power difference is bounded above by
`signedPow p₂ (uxl - uy) - signedPow p₂ (ux - uy)`. -/
theorem fourTerm_signedPow_le_sub {m p₁ p₂ ux uxl uy uyl : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (hp1_2 : 2 < p₁)
    (hlog : 1 - 1 / Real.log m ≤ p₁) (hp12 : p₁ ≤ p₂)
    (hux : ux ∈ Set.Icc 0 m) (huxl : uxl ∈ Set.Icc 0 m)
    (huy : uy ∈ Set.Icc 0 m) (huyl : uyl ∈ Set.Icc 0 m)
    (hmin_nonpos : uxl ≤ ux) (hmin_le : uxl - ux ≤ uyl - uy) :
    signedPow p₁ (uxl - uyl) - signedPow p₁ (ux - uy) +
        signedPow p₂ (uxl - uy) - signedPow p₂ (ux - uyl) ≤
      signedPow p₂ (uxl - uy) - signedPow p₂ (ux - uy) := by
  have hmem1 : uxl - uyl ∈ Set.Icc (-m) m :=
    ⟨by linarith [huxl.1, huyl.2], by linarith [huxl.2, huyl.1]⟩
  have hmem2 : ux - uy ∈ Set.Icc (-m) m :=
    ⟨by linarith [hux.1, huy.2], by linarith [hux.2, huy.1]⟩
  have hle : uxl - uyl ≤ ux - uy := by linarith
  have hg : signedPowDiff p₁ p₂ (uxl - uyl) ≤ signedPowDiff p₁ p₂ (ux - uy) :=
    monotoneOn_signedPowDiff_Icc hm0 hm1 hp1_2 hlog hp12 hmem1 hmem2 hle
  have hp2_1 : 1 < p₂ := one_lt_two.trans (hp1_2.trans_le hp12)
  have hf : signedPow p₂ (uxl - uyl) - signedPow p₂ (ux - uyl) ≤ 0 :=
    signedPow_sub_sub_nonpos hp2_1 hmin_nonpos
  have hid : signedPow p₁ (uxl - uyl) - signedPow p₁ (ux - uy) +
        signedPow p₂ (uxl - uy) - signedPow p₂ (ux - uyl) =
      (signedPowDiff p₁ p₂ (uxl - uyl) - signedPowDiff p₁ p₂ (ux - uy)) +
        (signedPow p₂ (uxl - uyl) - signedPow p₂ (ux - uyl)) +
        (signedPow p₂ (uxl - uy) - signedPow p₂ (ux - uy)) := by
    simp only [signedPowDiff_def]
    ring
  rw [hid]
  linarith

/-- Nonpositivity of the four-term signed-power integrand difference under the hypotheses of
`fourTerm_signedPow_le_sub`. -/
theorem fourTerm_signedPow_nonpos {m p₁ p₂ ux uxl uy uyl : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (hp1_2 : 2 < p₁)
    (hlog : 1 - 1 / Real.log m ≤ p₁) (hp12 : p₁ ≤ p₂)
    (hux : ux ∈ Set.Icc 0 m) (huxl : uxl ∈ Set.Icc 0 m)
    (huy : uy ∈ Set.Icc 0 m) (huyl : uyl ∈ Set.Icc 0 m)
    (hmin_nonpos : uxl ≤ ux) (hmin_le : uxl - ux ≤ uyl - uy) :
    signedPow p₁ (uxl - uyl) - signedPow p₁ (ux - uy) +
        signedPow p₂ (uxl - uy) - signedPow p₂ (ux - uyl) ≤ 0 := by
  have h1 := fourTerm_signedPow_le_sub hm0 hm1 hp1_2 hlog hp12 hux huxl huy huyl hmin_nonpos hmin_le
  have hp2_1 : 1 < p₂ := one_lt_two.trans (hp1_2.trans_le hp12)
  have h2 := signedPow_sub_sub_nonpos hp2_1 (c := uy) hmin_nonpos
  exact h1.trans h2

end FourTermSignedPow

/-! ### Hyperplane-Symmetry to Radial-Symmetry Criteria -/

section RadialSymmetryCriteria

variable {N : ℕ}

private theorem reflectDir_midpoint_eq {x y : EuclideanSpace ℝ (Fin N)} (hxy : x ≠ y) :
    let ν : EuclideanSpace ℝ (Fin N) := ‖x - y‖⁻¹ • (x - y)
    let lam : ℝ := (inner ℝ x ν + inner ℝ y ν) / 2
    ‖ν‖ = 1 ∧
      reflectDir ν lam y = x ∧
      lam - inner ℝ y ν = ‖x - y‖ / 2 ∧
      lam = (‖x‖ ^ 2 - ‖y‖ ^ 2) / (2 * ‖x - y‖) := by
  intro ν lam
  have hnorm_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hν : ‖ν‖ = 1 := by
    simp [ν, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  have hinner_diff : inner ℝ (x - y) ν = ‖x - y‖ := by
    simp only [ν, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnorm_pos.ne']
  have hlam_sub : lam - inner ℝ y ν = ‖x - y‖ / 2 := by
    have hsub : inner ℝ x ν - inner ℝ y ν = ‖x - y‖ := by
      rw [← inner_sub_left]
      exact hinner_diff
    dsimp only [lam]
    linarith
  have href : reflectDir ν lam y = x := by
    rw [reflectDir_def, hlam_sub]
    have hcoeff : 2 * (‖x - y‖ / 2) = ‖x - y‖ := by ring
    rw [hcoeff]
    simp only [ν, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    abel
  have hlam_eq : lam = (‖x‖ ^ 2 - ‖y‖ ^ 2) / (2 * ‖x - y‖) := by
    have hsum : inner ℝ x ν + inner ℝ y ν = (‖x‖ ^ 2 - ‖y‖ ^ 2) / ‖x - y‖ := by
      have h1 : inner ℝ x ν + inner ℝ y ν = inner ℝ (x + y) ν := (inner_add_left x y ν).symm
      rw [h1]
      simp only [ν, inner_smul_right]
      have hid : inner ℝ (x + y) (x - y) = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
        rw [inner_add_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm y x]
        ring
      rw [hid]
      ring
    rw [show lam = (inner ℝ x ν + inner ℝ y ν) / 2 from rfl, hsum]
    ring
  exact ⟨hν, href, hlam_sub, hlam_eq⟩

/-- Moving-plane monotonicity in all unit directions up to `λ < 0` implies radial decreasing
monotonicity around the origin. -/
theorem isRadiallyDecreasingOrigin_of_movingPlanes {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : Continuous u)
    (hu_mp : ∀ ν : EuclideanSpace ℝ (Fin N), ‖ν‖ = 1 →
      ∀ lam < 0, ∀ x ∈ leftHalfSpaceDir ν lam, 0 ≤ antiSymmDiffDir ν lam u x) :
    IsRadiallyDecreasingOrigin u := by
  intro x y hxy
  rcases eq_or_ne x y with rfl | hne
  · exact le_rfl
  obtain ⟨hν, href, hlam_sub, hlam_eq⟩ := reflectDir_midpoint_eq hne
  let ν : EuclideanSpace ℝ (Fin N) := ‖x - y‖⁻¹ • (x - y)
  let lam : ℝ := (inner ℝ x ν + inner ℝ y ν) / 2
  change ‖ν‖ = 1 at hν
  change reflectDir ν lam y = x at href
  change lam - inner ℝ y ν = ‖x - y‖ / 2 at hlam_sub
  change lam = (‖x‖ ^ 2 - ‖y‖ ^ 2) / (2 * ‖x - y‖) at hlam_eq
  have hnorm_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hne
  have hy_mem : y ∈ leftHalfSpaceDir ν lam := by
    rw [mem_leftHalfSpaceDir_iff]
    linarith
  rcases lt_or_eq_of_le hxy with hlt | heq
  · have hlam_neg : lam < 0 := by
      rw [hlam_eq]
      have hsq : ‖x‖ ^ 2 < ‖y‖ ^ 2 := by
        nlinarith [norm_nonneg x, norm_nonneg y]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hsq) (mul_pos zero_lt_two hnorm_pos)
    have hdiff := hu_mp ν hν lam hlam_neg y hy_mem
    rw [antiSymmDiffDir_apply, reflectedFunDir_apply, href] at hdiff
    linarith
  · have hlam_zero : lam = 0 := by
      rw [hlam_eq, heq, sub_self, zero_div]
    have hy_in_neg : inner ℝ y ν < 0 := by linarith
    have hcont_ref : Continuous (fun r : ℝ ↦ u (reflectDir ν r y)) := by
      refine hu_cont.comp ?_
      simp only [reflectDir_def]
      exact continuous_const.add
        ((continuous_const.mul (continuous_id.sub continuous_const)).smul continuous_const)
    have htend : Tendsto (fun r : ℝ ↦ u (reflectDir ν r y)) (𝓝[<] 0) (𝓝 (u x)) := by
      have hx_eq : reflectDir ν 0 y = x := by
        rw [← hlam_zero]
        exact href
      rw [← hx_eq]
      exact (hcont_ref.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ r in 𝓝[<] 0, u y ≤ u (reflectDir ν r y) := by
      have hmem : Ioo (inner ℝ y ν) 0 ∈ 𝓝[<] (0 : ℝ) :=
        Ioo_mem_nhdsLT hy_in_neg
      filter_upwards [hmem] with r hr
      have hdiff := hu_mp ν hν r hr.2 y ((mem_leftHalfSpaceDir_iff _ _ _).mpr hr.1)
      rw [antiSymmDiffDir_apply, reflectedFunDir_apply] at hdiff
      linarith
    exact ge_of_tendsto htend hev

/-- Moving-plane monotonicity in all unit directions up to `λ < 0` implies radial symmetry
around the origin. -/
theorem isRadiallySymmetricOrigin_of_movingPlanes {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cont : Continuous u)
    (hu_mp : ∀ ν : EuclideanSpace ℝ (Fin N), ‖ν‖ = 1 →
      ∀ lam < 0, ∀ x ∈ leftHalfSpaceDir ν lam, 0 ≤ antiSymmDiffDir ν lam u x) :
    IsRadiallySymmetricOrigin u :=
  (isRadiallyDecreasingOrigin_of_movingPlanes hu_cont hu_mp).isRadiallySymmetricOrigin

private theorem eq_of_reflectedFunDir_eq {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_pos : ∀ x, 0 < u x) (hu_dec : Tendsto u (Bornology.cobounded _) (𝓝 0))
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) {lam₁ lam₂ : ℝ}
    (h1 : ∀ x, reflectedFunDir ν lam₁ u x = u x)
    (h2 : ∀ x, reflectedFunDir ν lam₂ u x = u x) :
    lam₁ = lam₂ := by
  by_contra hne
  let v : EuclideanSpace ℝ (Fin N) := (2 * (lam₂ - lam₁)) • ν
  have hv_norm : 0 < ‖v‖ := by
    simp only [v, norm_smul, Real.norm_eq_abs, hν, mul_one]
    exact abs_pos.mpr (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))
  have hshift : ∀ x, u (x + v) = u x := by
    intro x
    have href_comp : reflectDir ν lam₂ (reflectDir ν lam₁ x) = x + v := by
      rw [reflectDir_def, inner_reflectDir_left hν lam₁ x, reflectDir_def, add_assoc, ← add_smul]
      have hc : 2 * (lam₁ - inner ℝ x ν) + 2 * (lam₂ - (2 * lam₁ - inner ℝ x ν)) =
          2 * (lam₂ - lam₁) := by ring
      rw [hc]
    rw [← href_comp]
    calc
      u (reflectDir ν lam₂ (reflectDir ν lam₁ x))
          = reflectedFunDir ν lam₂ u (reflectDir ν lam₁ x) := rfl
      _ = u (reflectDir ν lam₁ x) := h2 _
      _ = reflectedFunDir ν lam₁ u x := rfl
      _ = u x := h1 x
  have hiter : ∀ n : ℕ, u ((n : ℝ) • v) = u 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul]
      exact (hshift ((n : ℝ) • v)).trans ih
  have htend_cob : Tendsto (fun n : ℕ ↦ (n : ℝ) • v) atTop (Bornology.cobounded _) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    have hnorm : (fun n : ℕ ↦ ‖(n : ℝ) • v‖) = fun n : ℕ ↦ (n : ℝ) * ‖v‖ := by
      ext n
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
    rw [hnorm]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const hv_norm
  have hlim_zero : Tendsto (fun n : ℕ ↦ u ((n : ℝ) • v)) atTop (𝓝 0) :=
    hu_dec.comp htend_cob
  have hlim_const : Tendsto (fun _n : ℕ ↦ u 0) atTop (𝓝 (u 0)) := tendsto_const_nhds
  have hu0_eq : u 0 = 0 :=
    tendsto_nhds_unique hlim_const (by simpa [hiter] using hlim_zero)
  exact (hu_pos 0).ne' hu0_eq

private theorem sum_smul_single_apply (a : Fin N → ℝ) (j : Fin N) :
    (∑ i : Fin N, a i • EuclideanSpace.single i (1 : ℝ)) j = a j := by
  classical
  simp [Pi.single_apply]

private theorem point_inversion_invariant {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (c : Fin N → ℝ)
    (hcoord : ∀ i : Fin N, ∀ x,
      reflectedFunDir (EuclideanSpace.single i (1 : ℝ)) (c i) u x = u x) :
    let center : EuclideanSpace ℝ (Fin N) := ∑ i : Fin N, c i • EuclideanSpace.single i (1 : ℝ)
    ∀ x, u ((2 : ℝ) • center - x) = u x := by
  intro center x
  let flipUpTo : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun k z ↦
    ∑ i : Fin N, (if i.1 < k then 2 * c i - z i else z i) • EuclideanSpace.single i (1 : ℝ)
  have hflipN : flipUpTo N x = (2 : ℝ) • center - x := by
    ext j
    simp only [flipUpTo, center, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [sum_smul_single_apply, sum_smul_single_apply, ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h]
  have hstep : ∀ k (hk : k < N), ∀ z,
      flipUpTo (k + 1) z =
        reflectDir (EuclideanSpace.single ⟨k, hk⟩ (1 : ℝ)) (c ⟨k, hk⟩) (flipUpTo k z) := by
    intro k hk z
    let ek : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨k, hk⟩ (1 : ℝ)
    have hinner : inner ℝ (flipUpTo k z) ek = z ⟨k, hk⟩ := by
      have hcomp : (flipUpTo k z) ⟨k, hk⟩ = z ⟨k, hk⟩ := by
        dsimp only [flipUpTo]
        rw [sum_smul_single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.lt_irrefl k)]
      simpa [ek] using (EuclideanSpace.inner_single_right ⟨k, hk⟩ (1 : ℝ) (flipUpTo k z)).trans
        (by simpa using hcomp)
    ext j
    rw [reflectDir_def, hinner]
    simp only [flipUpTo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    rw [sum_smul_single_apply, sum_smul_single_apply]
    by_cases hj : j = ⟨k, hk⟩
    · subst hj
      simp only [↓reduceIte, mul_one, Nat.lt_succ_self, Nat.lt_irrefl]
      ring
    · have hiff : j.1 < k + 1 ↔ j.1 < k := by
        have hj_ne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
        omega
      simp only [hiff, hj, ↓reduceIte, mul_zero, add_zero]
  have hinv : ∀ k ≤ N, ∀ z, u (flipUpTo k z) = u z := by
    intro k hk z
    induction k with
    | zero =>
      have h0 : flipUpTo 0 z = z := by
        ext j
        dsimp only [flipUpTo]
        rw [sum_smul_single_apply]
        simp
      rw [h0]
    | succ k ih =>
      have hk' : k < N := hk
      rw [hstep k hk' z]
      have hrec := hcoord ⟨k, hk'⟩ (flipUpTo k z)
      rw [reflectedFunDir_apply] at hrec
      rw [hrec]
      exact ih hk'.le
  rw [← hflipN]
  exact hinv N le_rfl x

/-- Any positive function on `ℝ^N` decaying to `0` at infinity that is symmetric across some
hyperplane in every unit direction is radially symmetric around some center `c ∈ ℝ^N`. -/
theorem exists_isRadiallySymmetricAround_of_all_directions
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_pos : ∀ x, 0 < u x) (hu_dec : Tendsto u (Bornology.cobounded _) (𝓝 0))
    (hu_sym : ∀ ν : EuclideanSpace ℝ (Fin N), ‖ν‖ = 1 →
      ∃ lam₀ : ℝ, ∀ x, reflectedFunDir ν lam₀ u x = u x) :
    ∃ c : EuclideanSpace ℝ (Fin N), IsRadiallySymmetricAround c u := by
  have hsingle_norm : ∀ i : Fin N, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
    fun i ↦ (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).norm_eq_one i
  choose coord hcoord using
    fun i : Fin N ↦ hu_sym (EuclideanSpace.single i (1 : ℝ)) (hsingle_norm i)
  let c : EuclideanSpace ℝ (Fin N) := ∑ i : Fin N, coord i • EuclideanSpace.single i (1 : ℝ)
  have hinv : ∀ x, u ((2 : ℝ) • c - x) = u x := point_inversion_invariant coord hcoord
  have hcenter_sym : ∀ ν : EuclideanSpace ℝ (Fin N), ‖ν‖ = 1 →
      ∀ x, reflectedFunDir ν (inner ℝ c ν) u x = u x := by
    intro ν hν
    obtain ⟨lam₀, hlam₀⟩ := hu_sym ν hν
    let lam₁ : ℝ := 2 * inner ℝ c ν - lam₀
    have hlam₁ : ∀ x, reflectedFunDir ν lam₁ u x = u x := by
      intro x
      have href_inv : (2 : ℝ) • c - reflectDir ν lam₀ ((2 : ℝ) • c - x) = reflectDir ν lam₁ x := by
        rw [reflectDir_def, reflectDir_def, inner_sub_left, inner_smul_left]
        simp only [starRingEnd_apply, star_trivial, lam₁]
        rw [show (2 * (lam₀ - (2 * inner ℝ c ν - inner ℝ x ν))) • ν =
            (- (2 * (2 * inner ℝ c ν - lam₀ - inner ℝ x ν))) • ν by
          congr 1; ring]
        rw [neg_smul]
        abel
      rw [reflectedFunDir_apply, ← href_inv, hinv]
      have h0 := hlam₀ ((2 : ℝ) • c - x)
      rw [reflectedFunDir_apply] at h0
      rw [h0, hinv]
    have hlam_eq : lam₀ = lam₁ := eq_of_reflectedFunDir_eq hu_pos hu_dec hν hlam₀ hlam₁
    have hlam₀_eq : lam₀ = inner ℝ c ν := by
      dsimp [lam₁] at hlam_eq
      linarith
    simpa [hlam₀_eq] using hlam₀
  refine ⟨c, fun x y hxy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · rfl
  obtain ⟨hν, href, _, _⟩ := reflectDir_midpoint_eq hne
  let ν : EuclideanSpace ℝ (Fin N) := ‖x - y‖⁻¹ • (x - y)
  let lam : ℝ := (inner ℝ x ν + inner ℝ y ν) / 2
  change ‖ν‖ = 1 at hν
  change reflectDir ν lam y = x at href
  have hlam_center : lam = inner ℝ c ν := by
    have hdiff : inner ℝ (x - c) ν + inner ℝ (y - c) ν = 0 := by
      rw [← inner_add_left]
      simp only [ν, inner_smul_right]
      have hid : inner ℝ ((x - c) + (y - c)) (x - y) = ‖x - c‖ ^ 2 - ‖y - c‖ ^ 2 := by
        have hid0 : ∀ a b : EuclideanSpace ℝ (Fin N),
            inner ℝ (a + b) (a - b) = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
          intro a b
          rw [inner_add_left, inner_sub_right, inner_sub_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm b a]
          ring
        have hxy_sub : x - y = (x - c) - (y - c) := by abel
        rw [hxy_sub]
        exact hid0 (x - c) (y - c)
      rw [hid, hxy, sub_self, mul_zero]
    rw [inner_sub_left, inner_sub_left] at hdiff
    dsimp [lam]
    linarith
  have hsym := hcenter_sym ν hν y
  rw [reflectedFunDir_apply, ← hlam_center, href] at hsym
  exact hsym

end RadialSymmetryCriteria

end Papers.arxiv_2404_01759
