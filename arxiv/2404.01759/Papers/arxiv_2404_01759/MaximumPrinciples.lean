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
public import Papers.arxiv_2404_01759.OperatorRegularity
public import Papers.arxiv_2404_01759.MovingPlaneGeometry

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Strong Maximum Principle and Hyperplane-Splitting Estimates

This module formalizes Section 3, `Theorem 3.1` (`\label{th1b}`) and the hyperplane-splitting
comparison tools of Bahrouni–Sahbani–Salort, *Maximum principles and moving planes method for the
fractional `p(x, ·)`-Laplacian* (`arXiv:2404.01759v1`):

1. **Hyperplane-splitting pair integrand and ball comparison** (`reflectedPairIntegrand`,
   `reflectedPairIntegrand_eq`, `reflectedPairIntegrand_nonpos`,
   `fracVarPLaplacian_sub_le_neg_of_ball`): splits
   `(-Δ)^s_{p(x,·)} u_λ(x) - (-Δ)^s_{p(x,·)} u(x)` over `H_{ν,λ}` and proves a quantitative
   negative upper bound at a nonpositive minimizer `x ∈ H_{ν,λ}` whenever `reflectedPairIntegrand`
   is strictly negative on a disjoint ball `Metric.ball y₀ r ⊆ H_{ν,λ}`.
2. **Strong Maximum Principle for supersolutions (`Theorem 3.1`, `\label{th1b}`)**:
   if `u ∈ C^{1,1}_{loc}(ℝ^N) ∩ L_{s p(x,·)}` satisfies `(-Δ)^s_{p(x,·)} u ≥ 0` on a bounded open
   set `Ω` and `u ≥ 0` on `Ωᶜ`, then `u ≥ 0` on `Ω` (`strongMaxPrinciple_nonneg_of_subsolution`),
   and if `u(x⁰) = 0` at some `x⁰ ∈ Ω`, then `u ≡ 0` on `ℝ^N`
   (`strongMaxPrinciple_eq_zero_of_exists_zero`, `strongMaxPrinciple_varPLaplacian`).

## Main declarations

* `Papers.«arxiv-2404.01759».reflectedPairIntegrand`,
  `Papers.«arxiv-2404.01759».reflectedPairIntegrand_eq`,
  `Papers.«arxiv-2404.01759».reflectedPairIntegrand_nonpos`,
  `Papers.«arxiv-2404.01759».fracVarPLaplacian_sub_le_neg_of_ball`.
* `Papers.«arxiv-2404.01759».strongMaxPrinciple_nonneg_of_subsolution`,
  `Papers.«arxiv-2404.01759».strongMaxPrinciple_eq_zero_of_exists_zero`,
  `Papers.«arxiv-2404.01759».strongMaxPrinciple_varPLaplacian`.

## Source correspondence

* `main.tex` (`arXiv:2404.01759v1`):
  * Section 3, Theorem `\ref{th1b}` (lines 347–397):
    `strongMaxPrinciple_nonneg_of_subsolution`, `strongMaxPrinciple_eq_zero_of_exists_zero`,
    `strongMaxPrinciple_varPLaplacian`.
  * Section 3, hyperplane-splitting decomposition (lines 480–507):
    `reflectedPairIntegrand`, `reflectedPairIntegrand_eq`, `reflectedPairIntegrand_nonpos`,
    `fracVarPLaplacian_sub_le_neg_of_ball`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_01759

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

/-! ### Auxiliary Integral Comparison and Hyperplane-Splitting Lemmas -/

section Helpers

variable {N : ℕ}

private theorem setIntegral_le_neg_of_nonpos_and_ball_le {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin N))} {y₀ : EuclideanSpace ℝ (Fin N)} {r c : ℝ}
    (hS_meas : MeasurableSet S) (hf_int : IntegrableOn f S volume)
    (hf_nonpos : ∀ y ∈ S, f y ≤ 0) (_hr : 0 < r) (_hc : 0 < c)
    (hball_sub : Metric.ball y₀ r ⊆ S) (hball_le : ∀ y ∈ Metric.ball y₀ r, f y ≤ -c) :
    ∫ y in S, f y ≤ -c * volume.real (Metric.ball y₀ r) := by
  have hball_meas : MeasurableSet (Metric.ball y₀ r) := Metric.isOpen_ball.measurableSet
  have h1 : ∫ y in S, f y ≤ ∫ y in Metric.ball y₀ r, f y := by
    have hsplit : S = Metric.ball y₀ r ∪ (S \ Metric.ball y₀ r) :=
      (Set.union_sdiff_cancel hball_sub).symm
    have hdisj : Disjoint (Metric.ball y₀ r) (S \ Metric.ball y₀ r) := disjoint_sdiff_self_right
    have hint1 : IntegrableOn f (Metric.ball y₀ r) volume := hf_int.mono_set hball_sub
    have hint2 : IntegrableOn f (S \ Metric.ball y₀ r) volume := hf_int.mono_set Set.sdiff_subset
    rw [hsplit, MeasureTheory.setIntegral_union hdisj (hS_meas.diff hball_meas) hint1 hint2]
    have hrest_nonpos : ∫ y in S \ Metric.ball y₀ r, f y ≤ 0 :=
      MeasureTheory.setIntegral_nonpos (hS_meas.diff hball_meas) fun y hy ↦ hf_nonpos y hy.1
    linarith
  have h2 : ∫ y in Metric.ball y₀ r, f y ≤ ∫ _ in Metric.ball y₀ r, (-c : ℝ) := by
    refine MeasureTheory.setIntegral_mono_on (hf_int.mono_set hball_sub)
      (integrableOn_const (hs := measure_ball_lt_top.ne)) hball_meas hball_le
  rw [MeasureTheory.setIntegral_const, smul_eq_mul] at h2
  have hmul : volume.real (Metric.ball y₀ r) * (-c) = -c * volume.real (Metric.ball y₀ r) := by
    ring
  linarith

private theorem signedPow_neg_le_neg_min_rpow {pMin pMax r a : ℝ}
    (hpMin : 2 < pMin) (hp1 : pMin ≤ r) (hp2 : r ≤ pMax) (ha : 0 < a) :
    signedPow r (-a) ≤ -min (a ^ (pMin - 1)) (a ^ (pMax - 1)) := by
  have hr1 : 1 < r := by linarith
  have hpos_sp : signedPow r a = a ^ (r - 1) := by
    rw [signedPow_def, abs_of_pos ha, ← Real.rpow_add_one ha.ne']
    congr 1; ring
  rw [signedPow_neg, hpos_sp]
  have hpow : min (a ^ (pMin - 1)) (a ^ (pMax - 1)) ≤ a ^ (r - 1) := by
    rcases le_total 1 a with ha1 | ha1
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith))
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith))
  linarith

private theorem volume_annulus_shell_pos [NeZero N] (x₀ : EuclideanSpace ℝ (Fin N))
    {R : ℝ} (hR : 0 < R) :
    0 < volume.real (Metric.ball x₀ (R + 1) \ Metric.ball x₀ R) := by
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single (0 : Fin N) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).norm_eq_one 0
  let c₀ : EuclideanSpace ℝ (Fin N) := x₀ + (R + 1 / 2) • e₀
  have hsub : Metric.ball c₀ (1 / 4) ⊆ Metric.ball x₀ (R + 1) \ Metric.ball x₀ R := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hv_norm : ‖(R + 1 / 2) • e₀‖ = R + 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), he₀, mul_one]
    have htri1 : ‖(R + 1 / 2) • e₀‖ ≤ ‖y - x₀‖ + ‖y - c₀‖ := by
      have : (R + 1 / 2) • e₀ = (y - x₀) - (y - c₀) := by dsimp [c₀]; abel
      rw [this]
      exact norm_sub_le _ _
    have htri2 : ‖y - x₀‖ ≤ ‖y - c₀‖ + ‖(R + 1 / 2) • e₀‖ := by
      have : y - x₀ = (y - c₀) + (R + 1 / 2) • e₀ := by dsimp [c₀]; abel
      rw [this]
      exact norm_add_le _ _
    simp only [Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, not_lt]
    exact ⟨by linarith, by linarith⟩
  have hball_pos : 0 < volume.real (Metric.ball c₀ (1 / 4)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume c₀ (by norm_num)).ne'
      measure_ball_lt_top.ne
  exact hball_pos.trans_le (MeasureTheory.measureReal_mono hsub
    ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne)

private theorem volume_splittingPlaneDir_eq_zero {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    (lam : ℝ) :
    volume (splittingPlaneDir ν lam) = 0 := by
  have hsub : splittingPlaneDir ν lam =
      ⋃ k : ℕ, splittingPlaneDir ν lam ∩ Metric.ball (lam • ν) ((k : ℝ) + 1) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball]
    refine ⟨fun hy ↦ ?_, fun ⟨_, hy, _⟩ ↦ hy⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (dist y (lam • ν))
    exact ⟨k, hy, hk.trans (by linarith)⟩
  rw [hsub, MeasureTheory.measure_iUnion_null_iff]
  intro k
  let B₀ : Set (EuclideanSpace ℝ (Fin N)) :=
    splittingPlaneDir ν lam ∩ Metric.ball (lam • ν) ((k : ℝ) + 1)
  have hB₀_meas : MeasurableSet B₀ := by
    have hplane : MeasurableSet (splittingPlaneDir ν lam) := by
      have heq : splittingPlaneDir ν lam = (fun y ↦ inner ℝ y ν) ⁻¹' {lam} := by
        ext y; simp [mem_splittingPlaneDir_iff]
      rw [heq]
      exact (continuous_id.inner continuous_const).measurable (measurableSet_singleton lam)
    exact hplane.inter Metric.isOpen_ball.measurableSet
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp [t]; positivity
  have ht_lt_one : ∀ n : ℕ, t n < 1 := fun n ↦ by
    dsimp [t]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let B : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun n ↦ (fun y ↦ y + t n • ν) '' B₀
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := by
    intro n
    have himg : B n = (fun z ↦ z - t n • ν) ⁻¹' B₀ := by
      ext z
      simp only [B, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ by simpa [← hyz] using hy,
        fun hz ↦ ⟨z - t n • ν, hz, sub_add_cancel z _⟩⟩
    rw [himg]
    exact (continuous_id.sub continuous_const).measurable hB₀_meas
  have hB_vol : ∀ n : ℕ, volume (B n) = volume B₀ := by
    intro n
    have himg : B n = (fun z ↦ z + (-(t n • ν))) ⁻¹' B₀ := by
      ext z
      simp only [B, Set.mem_image, Set.mem_preimage]
      refine ⟨fun ⟨y, hy, hyz⟩ ↦ ?_, fun hz ↦ ⟨z + -(t n • ν), hz, ?_⟩⟩
      · have : z + -(t n • ν) = y := by rw [← hyz]; abel
        rwa [this]
      · abel
    rw [himg]
    exact MeasureTheory.measure_preimage_add_right volume (-(t n • ν)) B₀
  have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨yi, hyi, rfl⟩ ⟨yj, hyj, heq⟩
    have hin1 : inner ℝ (yi + t i • ν) ν = lam + t i := by
      rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
        (mem_splittingPlaneDir_iff ν lam yi).mp hyi.1]
    have hin2 : inner ℝ (yj + t j • ν) ν = lam + t j := by
      rw [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
        (mem_splittingPlaneDir_iff ν lam yj).mp hyj.1]
    have ht_eq : t i = t j := by linarith [congrArg (fun w ↦ inner ℝ w ν) heq]
    have hij_cast : (i : ℝ) = (j : ℝ) := by
      dsimp [t] at ht_eq
      have hi0 : (i : ℝ) + 2 ≠ 0 := by positivity
      have hj0 : (j : ℝ) + 2 ≠ 0 := by positivity
      rw [div_eq_div_iff hi0 hj0] at ht_eq
      linarith
    exact hij (Nat.cast_injective hij_cast)
  have hB_sub : (⋃ n : ℕ, B n) ⊆ Metric.ball (lam • ν) ((k : ℝ) + 2) := by
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨n, y, hy, rfl⟩
    have hy_ball := hy.2
    rw [Metric.mem_ball, dist_eq_norm] at hy_ball ⊢
    have htri : ‖y + t n • ν - lam • ν‖ ≤ ‖y - lam • ν‖ + ‖t n • ν‖ := by
      have : y + t n • ν - lam • ν = (y - lam • ν) + t n • ν := by abel
      rw [this]
      exact norm_add_le _ _
    have htn : ‖t n • ν‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos n), hν, mul_one]
      exact ht_lt_one n
    linarith
  have hsum_le : (∑' n : ℕ, volume (B n)) ≤ volume (Metric.ball (lam • ν) ((k : ℝ) + 2)) := by
    rw [← MeasureTheory.measure_iUnion hB_disj hB_meas]
    exact MeasureTheory.measure_mono hB_sub
  simp_rw [hB_vol] at hsum_le
  by_contra hne
  have hinf : (∑' _ : ℕ, volume B₀) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hne
  rw [hinf] at hsum_le
  exact not_lt_of_ge hsum_le measure_ball_lt_top

/-- Sum of the direct and reflected difference integrands `(I_{u_λ}(x, y) - I_u(x, y)) +
(I_{u_λ}(x, y_λ) - I_u(x, y_λ))` over `H_{ν,λ}`. -/
def reflectedPairIntegrand (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (varPLaplacianIntegrand s p (reflectedFunDir ν lam u) x y -
      varPLaplacianIntegrand s p u x y) +
    (varPLaplacianIntegrand s p (reflectedFunDir ν lam u) x (reflectDir ν lam y) -
      varPLaplacianIntegrand s p u x (reflectDir ν lam y))

/-- Definitional formula for `reflectedPairIntegrand`. -/
theorem reflectedPairIntegrand_def (s : ℝ)
    (p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (ν : EuclideanSpace ℝ (Fin N)) (lam : ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    reflectedPairIntegrand s p u ν lam x y =
      (varPLaplacianIntegrand s p (reflectedFunDir ν lam u) x y -
          varPLaplacianIntegrand s p u x y) +
        (varPLaplacianIntegrand s p (reflectedFunDir ν lam u) x (reflectDir ν lam y) -
          varPLaplacianIntegrand s p u x (reflectDir ν lam y)) := rfl

/-- Decomposition of `reflectedPairIntegrand` into kernel difference (`J₁`) and four-term
signed-power difference (`J₂`). -/
theorem reflectedPairIntegrand_eq {s : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp2 : IsRadialExponentP2 Q p) {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x y : EuclideanSpace ℝ (Fin N)) :
    reflectedPairIntegrand s p u ν lam x y =
      reflectedKernelDiff s p ν lam x y *
        (signedPow (p (x, y)) (reflectedFunDir ν lam u x - reflectedFunDir ν lam u y) -
          signedPow (p (x, y)) (u x - u y)) +
      (signedPow (p (x, y)) (reflectedFunDir ν lam u x - reflectedFunDir ν lam u y) -
          signedPow (p (x, y)) (u x - u y) +
          signedPow (p (x, reflectDir ν lam y)) (reflectedFunDir ν lam u x - u y) -
          signedPow (p (x, reflectDir ν lam y)) (u x - reflectedFunDir ν lam u y)) /
        ‖x - reflectDir ν lam y‖ ^ ((N : ℝ) + s * p (x, reflectDir ν lam y)) := by
  have _ := hp2
  simp only [reflectedPairIntegrand_def, varPLaplacianIntegrand_def, reflectedKernelDiff_def,
    reflectedFunDir_apply, reflectDir_reflectDir hν lam, one_div]
  ring

/-- Nonpositivity of `reflectedPairIntegrand` when `x, y ∈ H_{ν,λ}` and `x` minimizes
`w_{ν,λ}` with `w_{ν,λ}(x) ≤ 0`. -/
theorem reflectedPairIntegrand_nonpos {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu_bounds : ∀ z, u z ∈ Set.Icc 0 m)
    {x y : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ leftHalfSpaceDir ν lam) (hy : y ∈ leftHalfSpaceDir ν lam)
    (hmin_nonpos : antiSymmDiffDir ν lam u x ≤ 0)
    (hmin_le : antiSymmDiffDir ν lam u x ≤ antiSymmDiffDir ν lam u y) :
    reflectedPairIntegrand s p u ν lam x y ≤ 0 := by
  by_cases hxy : x = y
  · subst hxy
    have href : reflectedFunDir ν lam u (reflectDir ν lam x) = u x := by
      rw [reflectedFunDir_apply, reflectDir_reflectDir hν lam x]
    simp only [reflectedPairIntegrand_def, varPLaplacianIntegrand_def, sub_self, signedPow_zero,
      zero_div, href, zero_add]
    have hsp_nonpos :
        signedPow (p (x, reflectDir ν lam x)) (reflectedFunDir ν lam u x - u x) ≤ 0 :=
      signedPow_nonpos_iff.mpr (by simpa [antiSymmDiffDir_apply] using hmin_nonpos)
    have hsp_neg : signedPow (p (x, reflectDir ν lam x)) (u x - reflectedFunDir ν lam u x) =
        -signedPow (p (x, reflectDir ν lam x)) (reflectedFunDir ν lam u x - u x) := by
      rw [← neg_sub (reflectedFunDir ν lam u x) (u x), signedPow_neg]
    rw [reflectedFunDir_apply] at hsp_nonpos hsp_neg ⊢
    rw [hsp_neg, neg_div, sub_neg_eq_add]
    have hdiv_nonpos : signedPow (p (x, reflectDir ν lam x)) (u (reflectDir ν lam x) - u x) /
        ‖x - reflectDir ν lam x‖ ^ ((N : ℝ) + s * p (x, reflectDir ν lam x)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hsp_nonpos (Real.rpow_nonneg (norm_nonneg _) _)
    linarith
  rw [reflectedPairIntegrand_eq hp2 hν lam u x y]
  have hker : 0 ≤ reflectedKernelDiff s p ν lam x y :=
    reflectedKernelDiff_nonneg_of_mem_closure hp1 hp2 hν lam (subset_closure hx) hy hxy
  have hdiff_le : reflectedFunDir ν lam u x - reflectedFunDir ν lam u y ≤ u x - u y := by
    simp only [antiSymmDiffDir_apply] at hmin_le
    linarith
  have hpow_le : signedPow (p (x, y)) (reflectedFunDir ν lam u x - reflectedFunDir ν lam u y) -
      signedPow (p (x, y)) (u x - u y) ≤ 0 :=
    sub_nonpos.mpr
      ((strictMono_signedPow (one_lt_two.trans (hp1.two_lt (x, y)))).monotone hdiff_le)
  have hterm1 : reflectedKernelDiff s p ν lam x y *
      (signedPow (p (x, y)) (reflectedFunDir ν lam u x - reflectedFunDir ν lam u y) -
        signedPow (p (x, y)) (u x - u y)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hker hpow_le
  have hp12 : p (x, y) ≤ p (x, reflectDir ν lam y) := by
    have hnorm_lt : ‖x - y‖ < ‖x - reflectDir ν lam y‖ :=
      norm_sub_lt_norm_sub_reflectDir hν lam hx hy
    rw [hp2.eq_apply (x, y), hp2.eq_apply (x, reflectDir ν lam y)]
    exact hp2.monotoneOn (norm_nonneg _) (norm_nonneg _) hnorm_lt.le
  have huxl_le : reflectedFunDir ν lam u x ≤ u x := by
    simp only [antiSymmDiffDir_apply] at hmin_nonpos
    linarith
  have hsub_le : reflectedFunDir ν lam u x - u x ≤ reflectedFunDir ν lam u y - u y := by
    simpa only [antiSymmDiffDir_apply] using hmin_le
  have hfour : signedPow (p (x, y)) (reflectedFunDir ν lam u x - reflectedFunDir ν lam u y) -
      signedPow (p (x, y)) (u x - u y) +
      signedPow (p (x, reflectDir ν lam y)) (reflectedFunDir ν lam u x - u y) -
      signedPow (p (x, reflectDir ν lam y)) (u x - reflectedFunDir ν lam u y) ≤ 0 :=
    fourTerm_signedPow_nonpos hp1.m_pos hp1.m_lt_one (hp1.two_lt (x, y))
      ((hp1.one_sub_inv_log_le).trans (hp1.expLowerBound_le (x, y))) hp12
      (hu_bounds x) (hu_bounds (reflectDir ν lam x))
      (hu_bounds y) (hu_bounds (reflectDir ν lam y)) huxl_le hsub_le
  have hterm2 : (signedPow (p (x, y)) (reflectedFunDir ν lam u x - reflectedFunDir ν lam u y) -
      signedPow (p (x, y)) (u x - u y) +
      signedPow (p (x, reflectDir ν lam y)) (reflectedFunDir ν lam u x - u y) -
      signedPow (p (x, reflectDir ν lam y)) (u x - reflectedFunDir ν lam u y)) /
      ‖x - reflectDir ν lam y‖ ^ ((N : ℝ) + s * p (x, reflectDir ν lam y)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hfour (Real.rpow_nonneg (norm_nonneg _) _)
  linarith

private theorem measurableEmbedding_reflectDir {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    (lam : ℝ) : MeasurableEmbedding (reflectDir ν lam) :=
  let href : EuclideanSpace ℝ (Fin N) ≃ₜ EuclideanSpace ℝ (Fin N) :=
    { toFun := reflectDir ν lam
      invFun := reflectDir ν lam
      left_inv := reflectDir_involutive hν lam
      right_inv := reflectDir_involutive hν lam
      continuous_toFun := (isometry_reflectDir hν lam).continuous
      continuous_invFun := (isometry_reflectDir hν lam).continuous }
  href.measurableEmbedding

private theorem truncVarPLaplacian_sub_eq_halfSpace {s : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin N)}
    (hu_pv : HasVarPLaplacianPV s p u x)
    (hul_pv : HasVarPLaplacianPV s p (reflectedFunDir ν lam u) x)
    (hx : x ∈ leftHalfSpaceDir ν lam)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < lam - inner ℝ x ν) :
    truncVarPLaplacian s p (reflectedFunDir ν lam u) x ε - truncVarPLaplacian s p u x ε =
      (∫ y in leftHalfSpaceDir ν lam \ Metric.ball x ε,
          reflectedPairIntegrand s p u ν lam x y) +
        ∫ y in leftHalfSpaceDir ν lam ∩ Metric.ball x ε,
          (varPLaplacianIntegrand s p (reflectedFunDir ν lam u) x (reflectDir ν lam y) -
            varPLaplacianIntegrand s p u x (reflectDir ν lam y)) := by
  let G : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
    varPLaplacianIntegrand s p (reflectedFunDir ν lam u) x y - varPLaplacianIntegrand s p u x y
  have hG_int : IntegrableOn G (Metric.ball x ε)ᶜ volume :=
    (hul_pv.integrableOn hε_pos).sub (hu_pv.integrableOn hε_pos)
  let H : Set (EuclideanSpace ℝ (Fin N)) := leftHalfSpaceDir ν lam
  let H_opp : Set (EuclideanSpace ℝ (Fin N)) := {y | lam < inner ℝ y ν}
  have hH_meas : MeasurableSet H := by
    have heq : H = (fun y ↦ inner ℝ y ν) ⁻¹' Iio lam := by
      ext y; simp [H, mem_leftHalfSpaceDir_iff]
    rw [heq]; exact (continuous_id.inner continuous_const).measurable measurableSet_Iio
  have hHopp_meas : MeasurableSet H_opp := by
    have heq : H_opp = (fun y ↦ inner ℝ y ν) ⁻¹' Ioi lam := by ext y; simp [H_opp]
    rw [heq]; exact (continuous_id.inner continuous_const).measurable measurableSet_Ioi
  have hcompl_null : volume ((H ∪ H_opp)ᶜ) = 0 := by
    have heq : (H ∪ H_opp)ᶜ = splittingPlaneDir ν lam := by
      ext y
      simp only [H, H_opp, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq,
        mem_leftHalfSpaceDir_iff, mem_splittingPlaneDir_iff]
      constructor
      · intro h; push Not at h; linarith [h.1, h.2]
      · intro h; push Not; exact ⟨by linarith, by linarith⟩
    rw [heq]
    exact volume_splittingPlaneDir_eq_zero hν lam
  have hae_eq : (Metric.ball x ε)ᶜ =ᵐ[volume]
      (H \ Metric.ball x ε) ∪ (H_opp \ Metric.ball x ε) := by
    have hae : ∀ᵐ y ∂volume, y ∈ H ∪ H_opp := by
      rw [ae_iff]
      exact hcompl_null
    filter_upwards [hae] with y hy
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
    constructor
    · intro hyb
      rcases hy with hyH | hyOpp
      · exact Or.inl ⟨hyH, hyb⟩
      · exact Or.inr ⟨hyOpp, hyb⟩
    · rintro (⟨_, hyb⟩ | ⟨_, hyb⟩) <;> exact hyb
  have hdisj : Disjoint (H \ Metric.ball x ε) (H_opp \ Metric.ball x ε) := by
    rw [Set.disjoint_left]
    rintro y ⟨hy1, _⟩ ⟨hy2, _⟩
    simp only [H, H_opp, mem_leftHalfSpaceDir_iff, Set.mem_ofPred_eq] at hy1 hy2
    linarith
  have hsub1 : H \ Metric.ball x ε ⊆ (Metric.ball x ε)ᶜ := fun _ hy ↦ hy.2
  have hsub2 : H_opp \ Metric.ball x ε ⊆ (Metric.ball x ε)ᶜ := fun _ hy ↦ hy.2
  have hsplit1 :
      truncVarPLaplacian s p (reflectedFunDir ν lam u) x ε - truncVarPLaplacian s p u x ε =
        (∫ y in H \ Metric.ball x ε, G y) + ∫ y in H_opp \ Metric.ball x ε, G y := by
    rw [truncVarPLaplacian_def, truncVarPLaplacian_def,
      ← MeasureTheory.integral_sub (hul_pv.integrableOn hε_pos) (hu_pv.integrableOn hε_pos),
      MeasureTheory.setIntegral_congr_set hae_eq,
      MeasureTheory.setIntegral_union hdisj (hHopp_meas.diff Metric.isOpen_ball.measurableSet)
        (hG_int.mono_set hsub1) (hG_int.mono_set hsub2)]
  have hmp := measurePreserving_reflectDir hν lam
  have hemb := measurableEmbedding_reflectDir hν lam
  have hpre_opp : reflectDir ν lam ⁻¹' (H_opp \ Metric.ball x ε) = H := by
    ext y
    simp only [Set.mem_preimage, Set.mem_sdiff, H_opp, H, Set.mem_ofPred_eq,
      mem_leftHalfSpaceDir_iff, inner_reflectDir_left hν lam]
    refine ⟨fun ⟨hy1, _⟩ ↦ by linarith, fun hy ↦ ⟨by linarith, ?_⟩⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt]
    have hproj : ε < ‖x - reflectDir ν lam y‖ := by
      have habs : |inner ℝ (x - reflectDir ν lam y) ν| ≤ ‖x - reflectDir ν lam y‖ := by
        simpa [hν, mul_one] using abs_real_inner_le_norm (x - reflectDir ν lam y) ν
      rw [inner_sub_left, inner_reflectDir_left hν lam] at habs
      have hx_in : inner ℝ x ν < lam := (mem_leftHalfSpaceDir_iff ν lam x).mp hx
      have habs_eq : |inner ℝ x ν - (2 * lam - inner ℝ y ν)| =
          (lam - inner ℝ x ν) + (lam - inner ℝ y ν) := by
        rw [abs_of_neg (by linarith)]
        ring
      linarith
    exact hproj.le
  have href_int : ∫ y in H_opp \ Metric.ball x ε, G y = ∫ y in H, G (reflectDir ν lam y) := by
    rw [← hpre_opp, ← hmp.setIntegral_preimage_emb hemb G (H_opp \ Metric.ball x ε)]
  have hGref_int : IntegrableOn (fun y ↦ G (reflectDir ν lam y)) H volume := by
    rw [← hpre_opp]
    exact (hmp.integrableOn_comp_preimage (s := H_opp \ Metric.ball x ε) (f := G) hemb).mpr
      (hG_int.mono_set hsub2)
  have hH_split : H = (H \ Metric.ball x ε) ∪ (H ∩ Metric.ball x ε) :=
    (Set.sdiff_union_inter H (Metric.ball x ε)).symm
  have hH_disj : Disjoint (H \ Metric.ball x ε) (H ∩ Metric.ball x ε) := disjoint_sdiff_inter
  have href_split : ∫ y in H, G (reflectDir ν lam y) =
      (∫ y in H \ Metric.ball x ε, G (reflectDir ν lam y)) +
        ∫ y in H ∩ Metric.ball x ε, G (reflectDir ν lam y) := by
    nth_rw 1 [hH_split]
    exact MeasureTheory.setIntegral_union hH_disj (hH_meas.inter Metric.isOpen_ball.measurableSet)
      (hGref_int.mono_set Set.sdiff_subset) (hGref_int.mono_set Set.inter_subset_left)
  have hpair_int : ∫ y in H \ Metric.ball x ε, reflectedPairIntegrand s p u ν lam x y =
      (∫ y in H \ Metric.ball x ε, G y) +
        ∫ y in H \ Metric.ball x ε, G (reflectDir ν lam y) :=
    MeasureTheory.integral_add (hG_int.mono_set hsub1) (hGref_int.mono_set Set.sdiff_subset)
  rw [hsplit1, href_int, href_split, hpair_int]
  ring

private theorem integrableOn_reflectedPairIntegrand {s : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin N)}
    (hu_pv : HasVarPLaplacianPV s p u x)
    (hul_pv : HasVarPLaplacianPV s p (reflectedFunDir ν lam u) x)
    (hx : x ∈ leftHalfSpaceDir ν lam)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < lam - inner ℝ x ν) :
    IntegrableOn (reflectedPairIntegrand s p u ν lam x)
      (leftHalfSpaceDir ν lam \ Metric.ball x ε) volume := by
  let G : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
    varPLaplacianIntegrand s p (reflectedFunDir ν lam u) x y - varPLaplacianIntegrand s p u x y
  have hG_int : IntegrableOn G (Metric.ball x ε)ᶜ volume :=
    (hul_pv.integrableOn hε_pos).sub (hu_pv.integrableOn hε_pos)
  let H : Set (EuclideanSpace ℝ (Fin N)) := leftHalfSpaceDir ν lam
  let H_opp : Set (EuclideanSpace ℝ (Fin N)) := {y | lam < inner ℝ y ν}
  have hmp := measurePreserving_reflectDir hν lam
  have hemb := measurableEmbedding_reflectDir hν lam
  have hpre_opp : reflectDir ν lam ⁻¹' (H_opp \ Metric.ball x ε) = H := by
    ext y
    simp only [Set.mem_preimage, Set.mem_sdiff, H_opp, H, Set.mem_ofPred_eq,
      mem_leftHalfSpaceDir_iff, inner_reflectDir_left hν lam]
    refine ⟨fun ⟨hy1, _⟩ ↦ by linarith, fun hy ↦ ⟨by linarith, ?_⟩⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt]
    have habs : |inner ℝ (x - reflectDir ν lam y) ν| ≤ ‖x - reflectDir ν lam y‖ := by
      simpa [hν, mul_one] using abs_real_inner_le_norm (x - reflectDir ν lam y) ν
    rw [inner_sub_left, inner_reflectDir_left hν lam] at habs
    have hx_in : inner ℝ x ν < lam := (mem_leftHalfSpaceDir_iff ν lam x).mp hx
    have habs_eq : |inner ℝ x ν - (2 * lam - inner ℝ y ν)| =
        (lam - inner ℝ x ν) + (lam - inner ℝ y ν) := by
      rw [abs_of_neg (by linarith)]
      ring
    linarith
  have hsub1 : H \ Metric.ball x ε ⊆ (Metric.ball x ε)ᶜ := fun _ hy ↦ hy.2
  have hsub2 : H_opp \ Metric.ball x ε ⊆ (Metric.ball x ε)ᶜ := fun _ hy ↦ hy.2
  have hGref_int : IntegrableOn (fun y ↦ G (reflectDir ν lam y)) H volume := by
    rw [← hpre_opp]
    exact (hmp.integrableOn_comp_preimage (s := H_opp \ Metric.ball x ε) (f := G) hemb).mpr
      (hG_int.mono_set hsub2)
  exact (hG_int.mono_set hsub1).add (hGref_int.mono_set Set.sdiff_subset)

private theorem tendsto_reflected_inner_ball_zero {s : ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin N)}
    (hu_pv : HasVarPLaplacianPV s p u x)
    (hul_pv : HasVarPLaplacianPV s p (reflectedFunDir ν lam u) x)
    (hx : x ∈ leftHalfSpaceDir ν lam) :
    Tendsto (fun ε : ℝ ↦ ∫ y in leftHalfSpaceDir ν lam ∩ Metric.ball x ε,
      (varPLaplacianIntegrand s p (reflectedFunDir ν lam u) x (reflectDir ν lam y) -
        varPLaplacianIntegrand s p u x (reflectDir ν lam y))) (𝓝[>] 0) (𝓝 0) := by
  let δ : ℝ := lam - inner ℝ x ν
  have hδ : 0 < δ := sub_pos.mpr ((mem_leftHalfSpaceDir_iff ν lam x).mp hx)
  let G : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦
    varPLaplacianIntegrand s p (reflectedFunDir ν lam u) x y - varPLaplacianIntegrand s p u x y
  let H : Set (EuclideanSpace ℝ (Fin N)) := leftHalfSpaceDir ν lam
  let H_opp : Set (EuclideanSpace ℝ (Fin N)) := {y | lam < inner ℝ y ν}
  have hmp := measurePreserving_reflectDir hν lam
  have hemb := measurableEmbedding_reflectDir hν lam
  have hpre_opp : reflectDir ν lam ⁻¹' (H_opp \ Metric.ball x (δ / 2)) = H := by
    ext y
    simp only [Set.mem_preimage, Set.mem_sdiff, H_opp, H, Set.mem_ofPred_eq,
      mem_leftHalfSpaceDir_iff, inner_reflectDir_left hν lam]
    refine ⟨fun ⟨hy1, _⟩ ↦ by linarith, fun hy ↦ ⟨by linarith, ?_⟩⟩
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, not_lt]
    have habs : |inner ℝ (x - reflectDir ν lam y) ν| ≤ ‖x - reflectDir ν lam y‖ := by
      simpa [hν, mul_one] using abs_real_inner_le_norm (x - reflectDir ν lam y) ν
    rw [inner_sub_left, inner_reflectDir_left hν lam] at habs
    have habs_eq : |inner ℝ x ν - (2 * lam - inner ℝ y ν)| =
        (lam - inner ℝ x ν) + (lam - inner ℝ y ν) := by
      rw [abs_of_neg (by linarith)]
      ring
    linarith
  have hG_int : IntegrableOn G (Metric.ball x (δ / 2))ᶜ volume :=
    (hul_pv.integrableOn (half_pos hδ)).sub (hu_pv.integrableOn (half_pos hδ))
  have hsub2 : H_opp \ Metric.ball x (δ / 2) ⊆ (Metric.ball x (δ / 2))ᶜ := fun _ hy ↦ hy.2
  have hGref_int : IntegrableOn (fun y ↦ G (reflectDir ν lam y)) H volume := by
    rw [← hpre_opp]
    exact (hmp.integrableOn_comp_preimage (s := H_opp \ Metric.ball x (δ / 2)) (f := G) hemb).mpr
      (hG_int.mono_set hsub2)
  have hH_meas : MeasurableSet H := by
    have heq : H = (fun y ↦ inner ℝ y ν) ⁻¹' Iio lam := by
      ext y; simp [H, mem_leftHalfSpaceDir_iff]
    rw [heq]; exact (continuous_id.inner continuous_const).measurable measurableSet_Iio
  have heq_ind : ∀ ε : ℝ, (∫ y in H ∩ Metric.ball x ε, G (reflectDir ν lam y)) =
      ∫ y in H, (Metric.ball x ε).indicator (fun z ↦ G (reflectDir ν lam z)) y := fun ε ↦
    (MeasureTheory.setIntegral_indicator Metric.isOpen_ball.measurableSet).symm
  rw [funext heq_ind]
  have hzero : (0 : ℝ) = ∫ _ in H, (0 : ℝ) := by simp
  conv_rhs => rw [hzero]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun y ↦ |G (reflectDir ν lam y)|) ?_ ?_ hGref_int.abs ?_
  · refine Eventually.of_forall fun ε ↦ ?_
    exact hGref_int.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet
  · classical
    refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs, Set.indicator_apply]
    split_ifs <;> simp
  · rw [ae_restrict_iff' hH_meas]
    have : Nontrivial (EuclideanSpace ℝ (Fin N)) :=
      ⟨⟨ν, 0, fun h ↦ by simp [h] at hν⟩⟩
    have hne_ae : ∀ᵐ y ∂volume, y ≠ x := by
      rw [ae_iff]; simp
    filter_upwards [hne_ae] with y hy _
    have hd_pos : 0 < dist y x := dist_pos.mpr hy
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsGT hd_pos] with ε hε
    have hnot : y ∉ Metric.ball x ε := by
      simpa [Metric.mem_ball] using not_lt.mpr hε.2.le
    exact (Set.indicator_of_notMem hnot _).symm

/-- Negative upper bound on `(-Δ)^s_{p(x,·)} u_λ(x) - (-Δ)^s_{p(x,·)} u(x)` at a nonpositive
minimizer `x ∈ H_{ν,λ}` whenever `reflectedPairIntegrand ≤ -c` on a disjoint ball
`Metric.ball y₀ r ⊆ H_{ν,λ}`. -/
theorem fracVarPLaplacian_sub_le_neg_of_ball {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (lam : ℝ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hu_bounds : ∀ z, u z ∈ Set.Icc 0 m)
    {x y₀ : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ leftHalfSpaceDir ν lam)
    (hmin_nonpos : antiSymmDiffDir ν lam u x ≤ 0)
    (hmin_le : ∀ y ∈ leftHalfSpaceDir ν lam,
      antiSymmDiffDir ν lam u x ≤ antiSymmDiffDir ν lam u y)
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hball_sub : Metric.ball y₀ r ⊆ leftHalfSpaceDir ν lam)
    (hball_sep : Disjoint (Metric.ball y₀ r) (Metric.ball x r))
    (hball_le : ∀ y ∈ Metric.ball y₀ r, reflectedPairIntegrand s p u ν lam x y ≤ -c) :
    fracVarPLaplacian s p (reflectedFunDir ν lam u) x - fracVarPLaplacian s p u x ≤
      -c * volume.real (Metric.ball y₀ r) := by
  have hu_pv := hasVarPLaplacianPV_of_isLocC11_memGlobalTailSpace hp1 hp2 hu_reg hu_tail x
  have hul_pv := hasVarPLaplacianPV_of_isLocC11_memGlobalTailSpace hp1 hp2
    (hu_reg.comp_reflectDir hν lam) (memGlobalTailSpace_reflectedFunDir hp1 hp2 hu_tail hν lam) x
  have hδ : 0 < lam - inner ℝ x ν := sub_pos.mpr ((mem_leftHalfSpaceDir_iff ν lam x).mp hx)
  have hH_meas : MeasurableSet (leftHalfSpaceDir ν lam) := by
    have heq : leftHalfSpaceDir ν lam = (fun y ↦ inner ℝ y ν) ⁻¹' Iio lam := by
      ext y; simp [mem_leftHalfSpaceDir_iff]
    rw [heq]; exact (continuous_id.inner continuous_const).measurable measurableSet_Iio
  have htend_lhs : Tendsto (fun ε : ℝ ↦
      truncVarPLaplacian s p (reflectedFunDir ν lam u) x ε - truncVarPLaplacian s p u x ε)
      (𝓝[>] 0)
      (𝓝 (fracVarPLaplacian s p (reflectedFunDir ν lam u) x - fracVarPLaplacian s p u x)) :=
    hul_pv.tendsto_fracVarPLaplacian.sub hu_pv.tendsto_fracVarPLaplacian
  have htend_rhs : Tendsto (fun ε : ℝ ↦
      -c * volume.real (Metric.ball y₀ r) +
        ∫ y in leftHalfSpaceDir ν lam ∩ Metric.ball x ε,
          (varPLaplacianIntegrand s p (reflectedFunDir ν lam u) x (reflectDir ν lam y) -
            varPLaplacianIntegrand s p u x (reflectDir ν lam y)))
      (𝓝[>] 0) (𝓝 (-c * volume.real (Metric.ball y₀ r))) := by
    simpa using tendsto_const_nhds.add
      (tendsto_reflected_inner_ball_zero hν lam hu_pv hul_pv hx)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      truncVarPLaplacian s p (reflectedFunDir ν lam u) x ε - truncVarPLaplacian s p u x ε ≤
        -c * volume.real (Metric.ball y₀ r) +
          ∫ y in leftHalfSpaceDir ν lam ∩ Metric.ball x ε,
            (varPLaplacianIntegrand s p (reflectedFunDir ν lam u) x (reflectDir ν lam y) -
              varPLaplacianIntegrand s p u x (reflectDir ν lam y)) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hr)] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_lt_δ : ε < lam - inner ℝ x ν := hε.2.trans_le (min_le_left _ _)
    have hε_lt_r : ε < r := hε.2.trans_le (min_le_right _ _)
    rw [truncVarPLaplacian_sub_eq_halfSpace hν lam hu_pv hul_pv hx hε_pos hε_lt_δ]
    have hball_sub' : Metric.ball y₀ r ⊆ leftHalfSpaceDir ν lam \ Metric.ball x ε := by
      intro y hy
      refine ⟨hball_sub hy, fun hyx ↦ Set.disjoint_left.mp hball_sep hy ?_⟩
      exact Metric.ball_subset_ball hε_lt_r.le hyx
    have hint_le := setIntegral_le_neg_of_nonpos_and_ball_le
      (hH_meas.diff Metric.isOpen_ball.measurableSet)
      (integrableOn_reflectedPairIntegrand hν lam hu_pv hul_pv hx hε_pos hε_lt_δ)
      (fun y hy ↦ reflectedPairIntegrand_nonpos hp1 hp2 hν lam hu_bounds hx hy.1
        hmin_nonpos (hmin_le y hy.1))
      hr hc hball_sub' hball_le
    linarith
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs hev

end Helpers

/-! ### Section 3, Theorem 3.1 (`\label{th1b}`): Strong Maximum Principle for Supersolutions -/

section StrongMaxPrinciple

variable {N : ℕ}

/-- **Theorem 3.1 (`\label{th1b}`), Part 1 (Nonnegativity Maximum Principle)**:
if `Ω` is a bounded open set in `ℝ^N`, `(P₁)`–`(P₂)` hold, `u ∈ C^{1,1}_{loc}(ℝ^N) ∩ L_{s p(x,·)}`
satisfies `(-Δ)^s_{p(x,·)} u(x) ≥ 0` for all `x ∈ Ω` and `u(x) ≥ 0` for all `x ∉ Ω`, then
`u(x) ≥ 0` for all `x ∈ Ω`. -/
theorem strongMaxPrinciple_nonneg_of_subsolution {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hsub : ∀ x ∈ Ω, 0 ≤ fracVarPLaplacian s p u x)
    (hout : ∀ x ∉ Ω, 0 ≤ u x) :
    ∀ x ∈ Ω, 0 ≤ u x := by
  have _ := hΩ_open
  have : NeZero N := hp1.neZero
  by_contra hnot
  push Not at hnot
  obtain ⟨x₁, hx₁_mem, hx₁_neg⟩ := hnot
  have hcomp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨x₀, hx₀_cl, hx₀_min⟩ :=
    hcomp.exists_isMinOn ⟨x₁, subset_closure hx₁_mem⟩ hu_reg.continuous.continuousOn
  have hx₀_lt : u x₀ < 0 := (hx₀_min (subset_closure hx₁_mem)).trans_lt hx₁_neg
  have hx₀_mem : x₀ ∈ Ω := by
    by_contra hx₀_not
    linarith [hout x₀ hx₀_not]
  obtain ⟨R, hR_pos, hcl_sub⟩ := hΩ_bdd.closure.subset_ball_lt 0 x₀
  let A : Set (EuclideanSpace ℝ (Fin N)) := Metric.ball x₀ (R + 1) \ Metric.ball x₀ R
  have hA_meas : MeasurableSet A :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hA_pos : 0 < volume.real A := volume_annulus_shell_pos x₀ hR_pos
  let αMax : ℝ := (N : ℝ) + s * expUpperBound p
  let pMin : ℝ := expLowerBound p
  let pMax : ℝ := expUpperBound p
  let a : ℝ := -u x₀
  have ha_pos : 0 < a := neg_pos.mpr hx₀_lt
  let c₀ : ℝ := min (a ^ (pMin - 1)) (a ^ (pMax - 1)) / (R + 1) ^ αMax
  have hc₀_pos : 0 < c₀ := by
    have hnum_pos : 0 < min (a ^ (pMin - 1)) (a ^ (pMax - 1)) :=
      lt_min (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos ha_pos _)
    have hden_pos : 0 < (R + 1) ^ αMax := Real.rpow_pos_of_pos (by linarith) _
    exact div_pos hnum_pos hden_pos
  have hu_pv := hasVarPLaplacianPV_of_isLocC11_memGlobalTailSpace hp1 hp2 hu_reg hu_tail x₀
  have hev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      truncVarPLaplacian s p u x₀ ε ≤ -c₀ * volume.real A := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hR_pos)] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_lt_R : ε < R := hε.2.trans_le (min_le_right _ _)
    rw [truncVarPLaplacian_def]
    have hnonpos : ∀ y ∈ (Metric.ball x₀ ε)ᶜ, varPLaplacianIntegrand s p u x₀ y ≤ 0 := by
      intro y _
      rw [varPLaplacianIntegrand_def]
      have hdiff_le : u x₀ - u y ≤ 0 := by
        by_cases hy : y ∈ closure Ω
        · have hmin : u x₀ ≤ u y := hx₀_min hy
          linarith
        · have hy_out : y ∉ Ω := fun h ↦ hy (subset_closure h)
          linarith [hout y hy_out]
      have hsp_le : signedPow (p (x₀, y)) (u x₀ - u y) ≤ 0 := by
        simpa using (strictMono_signedPow (one_lt_two.trans (hp1.two_lt (x₀, y)))).monotone hdiff_le
      exact div_nonpos_of_nonpos_of_nonneg hsp_le (Real.rpow_nonneg (norm_nonneg _) _)
    have hA_sub : A ⊆ (Metric.ball x₀ ε)ᶜ := by
      intro y hy
      simp only [A, Set.mem_sdiff, Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
        at hy ⊢
      linarith [hy.2, hε_lt_R]
    have hA_le : ∀ y ∈ A, varPLaplacianIntegrand s p u x₀ y ≤ -c₀ := by
      intro y hy
      simp only [A, Set.mem_sdiff, Metric.mem_ball, dist_eq_norm, not_lt] at hy
      have hy_not_cl : y ∉ closure Ω := by
        intro hcl
        have hlt := hcl_sub hcl
        rw [Metric.mem_ball, dist_eq_norm] at hlt
        linarith
      have hy_out : y ∉ Ω := fun h ↦ hy_not_cl (subset_closure h)
      have hdiff_le : u x₀ - u y ≤ -a := by dsimp [a]; linarith [hout y hy_out]
      have hsp1 : signedPow (p (x₀, y)) (u x₀ - u y) ≤ signedPow (p (x₀, y)) (-a) :=
        (strictMono_signedPow (one_lt_two.trans (hp1.two_lt (x₀, y)))).monotone hdiff_le
      have hsp2 : signedPow (p (x₀, y)) (-a) ≤ -min (a ^ (pMin - 1)) (a ^ (pMax - 1)) :=
        signedPow_neg_le_neg_min_rpow hp1.two_lt_expLowerBound
          (hp1.expLowerBound_le (x₀, y)) (hp1.le_expUpperBound (x₀, y)) ha_pos
      have hnum : signedPow (p (x₀, y)) (u x₀ - u y) ≤
          -min (a ^ (pMin - 1)) (a ^ (pMax - 1)) :=
        hsp1.trans hsp2
      have hα_pos : 0 < (N : ℝ) + s * p (x₀, y) := by
        have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hp1.dim_pos
        have hs : 0 < s := hp1.s_pos
        have hp : 0 < p (x₀, y) := lt_trans zero_lt_two (hp1.two_lt (x₀, y))
        positivity
      have hα_le : (N : ℝ) + s * p (x₀, y) ≤ αMax := by
        dsimp [αMax]
        linarith [mul_le_mul_of_nonneg_left (hp1.le_expUpperBound (x₀, y)) hp1.s_pos.le]
      have hden_pos : 0 < ‖x₀ - y‖ ^ ((N : ℝ) + s * p (x₀, y)) :=
        Real.rpow_pos_of_pos (by rw [norm_sub_rev]; linarith) _
      have hden_le : ‖x₀ - y‖ ^ ((N : ℝ) + s * p (x₀, y)) ≤ (R + 1) ^ αMax := by
        have h1 : ‖x₀ - y‖ ^ ((N : ℝ) + s * p (x₀, y)) ≤
            (R + 1) ^ ((N : ℝ) + s * p (x₀, y)) := by
          refine Real.rpow_le_rpow (norm_nonneg _) ?_ hα_pos.le
          rw [norm_sub_rev]
          exact hy.1.le
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hα_le)
      rw [varPLaplacianIntegrand_def]
      calc
        signedPow (p (x₀, y)) (u x₀ - u y) / ‖x₀ - y‖ ^ ((N : ℝ) + s * p (x₀, y))
            ≤ (-min (a ^ (pMin - 1)) (a ^ (pMax - 1))) /
                ‖x₀ - y‖ ^ ((N : ℝ) + s * p (x₀, y)) :=
              div_le_div_of_nonneg_right hnum hden_pos.le
        _ ≤ (-min (a ^ (pMin - 1)) (a ^ (pMax - 1))) / (R + 1) ^ αMax := by
              rw [neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left
                (le_min (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg ha_pos.le _))
                hden_pos hden_le
        _ = -c₀ := by dsimp [c₀]; ring
    have hsplit : (Metric.ball x₀ ε)ᶜ = A ∪ ((Metric.ball x₀ ε)ᶜ \ A) :=
      (Set.union_sdiff_cancel hA_sub).symm
    have hdisj : Disjoint A ((Metric.ball x₀ ε)ᶜ \ A) := disjoint_sdiff_self_right
    have hint_compl := hu_pv.integrableOn hε_pos
    rw [hsplit, MeasureTheory.setIntegral_union hdisj
      (Metric.isOpen_ball.isClosed_compl.measurableSet.diff hA_meas)
      (hint_compl.mono_set hA_sub) (hint_compl.mono_set Set.sdiff_subset)]
    have hrest : ∫ y in (Metric.ball x₀ ε)ᶜ \ A, varPLaplacianIntegrand s p u x₀ y ≤ 0 :=
      MeasureTheory.setIntegral_nonpos
        (Metric.isOpen_ball.isClosed_compl.measurableSet.diff hA_meas)
        fun y hy ↦ hnonpos y hy.1
    have hA_int : ∫ y in A, varPLaplacianIntegrand s p u x₀ y ≤ ∫ _ in A, (-c₀ : ℝ) :=
      MeasureTheory.setIntegral_mono_on (hint_compl.mono_set hA_sub)
        (integrableOn_const
          (hs := ((measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top).ne))
        hA_meas hA_le
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hA_int
    have hmul : volume.real A * (-c₀) = -c₀ * volume.real A := by ring
    linarith
  have hlim_le : fracVarPLaplacian s p u x₀ ≤ -c₀ * volume.real A :=
    le_of_tendsto hu_pv.tendsto_fracVarPLaplacian hev_le
  have hneg : -c₀ * volume.real A < 0 := by nlinarith
  linarith [hsub x₀ hx₀_mem]

/-- **Theorem 3.1 (`\label{th1b}`), Part 2 (Strong Maximum Principle)**:
under the hypotheses of `strongMaxPrinciple_nonneg_of_subsolution`, if `u(x⁰) = 0` at some interior
point `x⁰ ∈ Ω`, then `u(y) = 0` for all `y ∈ ℝ^N` (and in particular `u = 0` a.e. in `ℝ^N`). -/
theorem strongMaxPrinciple_eq_zero_of_exists_zero {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hsub : ∀ x ∈ Ω, 0 ≤ fracVarPLaplacian s p u x)
    (hout : ∀ x ∉ Ω, 0 ≤ u x)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀_mem : x₀ ∈ Ω) (hx₀_zero : u x₀ = 0) :
    ∀ y : EuclideanSpace ℝ (Fin N), u y = 0 := by
  have hu_nonneg : ∀ y : EuclideanSpace ℝ (Fin N), 0 ≤ u y := by
    intro y
    by_cases hy : y ∈ Ω
    · exact strongMaxPrinciple_nonneg_of_subsolution hp1 hp2 hu_reg hu_tail
        hΩ_open hΩ_bdd hsub hout y hy
    · exact hout y hy
  by_contra hnot
  push Not at hnot
  obtain ⟨y₁, hy₁_ne⟩ := hnot
  have hy₁_pos : 0 < u y₁ := lt_of_le_of_ne (hu_nonneg y₁) (Ne.symm hy₁_ne)
  have hy₁_ne_x₀ : y₁ ≠ x₀ := fun h ↦ by subst h; linarith
  have hd_pos : 0 < ‖x₀ - y₁‖ := norm_sub_pos_iff.mpr hy₁_ne_x₀.symm
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp
    ((hu_reg.continuous.continuousAt (x := y₁)).eventually (Ici_mem_nhds (half_lt_self hy₁_pos)))
  let r : ℝ := min (δ₀ / 2) (‖x₀ - y₁‖ / 4)
  have hr_pos : 0 < r := lt_min (half_pos hδ₀_pos) (by linarith)
  have hr_lt_δ₀ : r < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  have hr_le_quarter : r ≤ ‖x₀ - y₁‖ / 4 := min_le_right _ _
  let αMax : ℝ := (N : ℝ) + s * expUpperBound p
  let pMin : ℝ := expLowerBound p
  let pMax : ℝ := expUpperBound p
  let a : ℝ := u y₁ / 2
  have ha_pos : 0 < a := half_pos hy₁_pos
  let R₀ : ℝ := ‖x₀ - y₁‖ + r + 1
  let c₀ : ℝ := min (a ^ (pMin - 1)) (a ^ (pMax - 1)) / R₀ ^ αMax
  have hc₀_pos : 0 < c₀ := by
    have hnum_pos : 0 < min (a ^ (pMin - 1)) (a ^ (pMax - 1)) :=
      lt_min (Real.rpow_pos_of_pos ha_pos _) (Real.rpow_pos_of_pos ha_pos _)
    have hden_pos : 0 < R₀ ^ αMax := Real.rpow_pos_of_pos (by dsimp [R₀]; linarith) _
    exact div_pos hnum_pos hden_pos
  have hu_pv := hasVarPLaplacianPV_of_isLocC11_memGlobalTailSpace hp1 hp2 hu_reg hu_tail x₀
  have hev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      truncVarPLaplacian s p u x₀ ε ≤ -c₀ * volume.real (Metric.ball y₁ r) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hd_pos)] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_lt : ε < ‖x₀ - y₁‖ / 2 := hε.2
    rw [truncVarPLaplacian_def]
    have hnonpos : ∀ y ∈ (Metric.ball x₀ ε)ᶜ, varPLaplacianIntegrand s p u x₀ y ≤ 0 := by
      intro y _
      rw [varPLaplacianIntegrand_def, hx₀_zero, zero_sub]
      have hsp_le : signedPow (p (x₀, y)) (-u y) ≤ 0 := by
        simpa using (strictMono_signedPow
          (one_lt_two.trans (hp1.two_lt (x₀, y)))).monotone (neg_nonpos.mpr (hu_nonneg y))
      exact div_nonpos_of_nonpos_of_nonneg hsp_le (Real.rpow_nonneg (norm_nonneg _) _)
    have hball_sub : Metric.ball y₁ r ⊆ (Metric.ball x₀ ε)ᶜ := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      rw [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt]
      have htri : ‖x₀ - y₁‖ ≤ ‖y - x₀‖ + ‖y - y₁‖ := by
        have : x₀ - y₁ = (y - y₁) - (y - x₀) := by abel
        rw [this]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      linarith
    have hball_le : ∀ y ∈ Metric.ball y₁ r, varPLaplacianIntegrand s p u x₀ y ≤ -c₀ := by
      intro y hy
      have hy_δ : y ∈ Metric.ball y₁ δ₀ := Metric.ball_subset_ball hr_lt_δ₀.le hy
      have huy_ge : a ≤ u y := hδ₀_ball hy_δ
      rw [Metric.mem_ball, dist_eq_norm] at hy
      rw [varPLaplacianIntegrand_def, hx₀_zero, zero_sub]
      have hsp1 : signedPow (p (x₀, y)) (-u y) ≤ signedPow (p (x₀, y)) (-a) :=
        (strictMono_signedPow (one_lt_two.trans (hp1.two_lt (x₀, y)))).monotone
          (neg_le_neg huy_ge)
      have hsp2 : signedPow (p (x₀, y)) (-a) ≤ -min (a ^ (pMin - 1)) (a ^ (pMax - 1)) :=
        signedPow_neg_le_neg_min_rpow hp1.two_lt_expLowerBound
          (hp1.expLowerBound_le (x₀, y)) (hp1.le_expUpperBound (x₀, y)) ha_pos
      have hnum : signedPow (p (x₀, y)) (-u y) ≤ -min (a ^ (pMin - 1)) (a ^ (pMax - 1)) :=
        hsp1.trans hsp2
      have hα_pos : 0 < (N : ℝ) + s * p (x₀, y) := by
        have hN : (0 : ℝ) < N := Nat.cast_pos.mpr hp1.dim_pos
        have hs : 0 < s := hp1.s_pos
        have hp : 0 < p (x₀, y) := lt_trans zero_lt_two (hp1.two_lt (x₀, y))
        positivity
      have hα_le : (N : ℝ) + s * p (x₀, y) ≤ αMax := by
        dsimp [αMax]
        linarith [mul_le_mul_of_nonneg_left (hp1.le_expUpperBound (x₀, y)) hp1.s_pos.le]
      have hnorm_le_R₀ : ‖x₀ - y‖ ≤ R₀ := by
        have htri : ‖x₀ - y‖ ≤ ‖x₀ - y₁‖ + ‖y - y₁‖ := by
          have : x₀ - y = (x₀ - y₁) - (y - y₁) := by abel
          rw [this]
          exact norm_sub_le _ _
        dsimp [R₀]
        linarith
      have hden_pos : 0 < ‖x₀ - y‖ ^ ((N : ℝ) + s * p (x₀, y)) := by
        have hpos : 0 < ‖x₀ - y‖ := by
          have htri : ‖x₀ - y₁‖ ≤ ‖x₀ - y‖ + ‖y - y₁‖ := by
            have : x₀ - y₁ = (x₀ - y) + (y - y₁) := by abel
            rw [this]
            exact norm_add_le _ _
          linarith
        exact Real.rpow_pos_of_pos hpos _
      have hden_le : ‖x₀ - y‖ ^ ((N : ℝ) + s * p (x₀, y)) ≤ R₀ ^ αMax := by
        have h1 : ‖x₀ - y‖ ^ ((N : ℝ) + s * p (x₀, y)) ≤ R₀ ^ ((N : ℝ) + s * p (x₀, y)) :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm_le_R₀ hα_pos.le
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by dsimp [R₀]; linarith) hα_le)
      calc
        signedPow (p (x₀, y)) (-u y) / ‖x₀ - y‖ ^ ((N : ℝ) + s * p (x₀, y))
            ≤ (-min (a ^ (pMin - 1)) (a ^ (pMax - 1))) /
                ‖x₀ - y‖ ^ ((N : ℝ) + s * p (x₀, y)) :=
              div_le_div_of_nonneg_right hnum hden_pos.le
        _ ≤ (-min (a ^ (pMin - 1)) (a ^ (pMax - 1))) / R₀ ^ αMax := by
              rw [neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left
                (le_min (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg ha_pos.le _))
                hden_pos hden_le
        _ = -c₀ := by dsimp [c₀]; ring
    exact setIntegral_le_neg_of_nonpos_and_ball_le
      Metric.isOpen_ball.isClosed_compl.measurableSet
      (hu_pv.integrableOn hε_pos) hnonpos hr_pos hc₀_pos hball_sub hball_le
  have hlim_le : fracVarPLaplacian s p u x₀ ≤ -c₀ * volume.real (Metric.ball y₁ r) :=
    le_of_tendsto hu_pv.tendsto_fracVarPLaplacian hev_le
  have hb_pos : 0 < volume.real (Metric.ball y₁ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume y₁ hr_pos).ne' measure_ball_lt_top.ne
  have hneg : -c₀ * volume.real (Metric.ball y₁ r) < 0 := by nlinarith
  linarith [hsub x₀ hx₀_mem]

/-- **Theorem 3.1 (`\label{th1b}`)** (combined statement):
for a bounded open set `Ω ⊆ ℝ^N` and `u ∈ C^{1,1}_{loc}(ℝ^N) ∩ L_{s p(x,·)}` satisfying
`(-Δ)^s_{p(x,·)} u ≥ 0` in `Ω` and `u ≥ 0` outside `Ω`, we have `u ≥ 0` on `Ω`, and if `u(x) = 0`
at some `x ∈ Ω`, then `u = 0` everywhere (hence a.e.) in `ℝ^N`. -/
theorem strongMaxPrinciple_varPLaplacian {s m : ℝ} {Q : ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hp1 : IsVarExponentP1 s m p) (hp2 : IsRadialExponentP2 Q p)
    (hu_reg : IsLocC11 u) (hu_tail : MemGlobalTailSpace s p u)
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hsub : ∀ x ∈ Ω, 0 ≤ fracVarPLaplacian s p u x)
    (hout : ∀ x ∉ Ω, 0 ≤ u x) :
    (∀ x ∈ Ω, 0 ≤ u x) ∧ ((∃ x ∈ Ω, u x = 0) → u =ᵐ[volume] 0) := by
  refine ⟨strongMaxPrinciple_nonneg_of_subsolution hp1 hp2 hu_reg hu_tail
    hΩ_open hΩ_bdd hsub hout, ?_⟩
  rintro ⟨x₀, hx₀_mem, hx₀_zero⟩
  exact Eventually.of_forall
    (strongMaxPrinciple_eq_zero_of_exists_zero hp1 hp2 hu_reg hu_tail
      hΩ_open hΩ_bdd hsub hout hx₀_mem hx₀_zero)

end StrongMaxPrinciple

end Papers.arxiv_2404_01759
