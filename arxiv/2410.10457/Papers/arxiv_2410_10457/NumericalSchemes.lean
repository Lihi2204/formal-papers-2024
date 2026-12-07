module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi,
   "Strong solution and approximation of time-dependent radial Dunkl processes with
   multiplicative noise", arXiv:2410.10457 (v1), https://arxiv.org/abs/2410.10457. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10457.StrongSolution
public import Papers.arxiv_2410_10457.ThetaSchemeGeneral

import Mathlib.Topology.MetricSpace.Contracting

/-!
# Numerical Schemes for Radial Dunkl SDEs (`arXiv:2410.10457`, Section 4)

This module formalizes the $\theta$-Euler--Maruyama scheme convergence analysis and the core
approximation estimates for the truncated $\theta$-scheme from Section 4 (`Sec_4`, lines 1937–2357)
of Do, Ngo, and Taguchi, *Strong solution and approximation of time-dependent radial Dunkl processes
with multiplicative noise* (`arXiv:2410.10457`).

## Main Definitions

- `truncatedImplicitStep`: the fixed-point map
  $F_{k,\varepsilon}(t, y) = x + h f_{k,\varepsilon}(t, y)$.
- `truncatedImplicitIterate`: the Picard iteration $y_0 = x$,
  $y_{m+1} = x + h f_{k,\varepsilon}(t, y_m)$ solving Eq. (42).

## Main Results

- `existsUnique_truncatedImplicit_eq` and `norm_truncatedImplicit_sub_iterate_le`: Banach
  fixed-point existence, uniqueness, and geometric convergence rate for Eq. (42).
- `assump2_radialDunkl`, `integral_norm_rg_fK_sq_le_of_bounds`, and `theorem_main_1_of_bounds`:
  instantiation of `Assump2` on $\mathbb{W} = \mathrm{openWeylChamber}(R_+)$, the $O(\Delta t^3)$
  local truncation error estimate for `fK`, and Theorem 4.1 (`main_1`).
- `lemma_Lem_app_X_of_bounds`: $L^p(P)$ running-supremum error bound
  $\|X - X_\varepsilon\|_{L^p} \le C_p \varepsilon$ (Lemma 4.3).
- `lemma_Lem_theta_0_of_bounds`: chamber-boundary hitting probability bound
  $\mathbb{P}(\tau_\varepsilon \le t_\ell) \le C_p \varepsilon^p$ (Lemma 4.4).
-/

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set Finset EuclideanRootSystem
  TauCeti TauCeti.Probability

namespace Papers.arxiv_2410_10457

public section

variable {d r : ℕ}

/-! ### Section 1: Banach Fixed-Point Iteration for the Truncated Implicit Step Eq. (42) -/

/-- The contraction map $F_{k,\varepsilon}(t, u) = x + h f_{k,\varepsilon}(t, u)$ for the
truncated implicit equation Eq. (42). -/
noncomputable def truncatedImplicitStep
    (Rpos : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (t : ℝ≥0) (h : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + h • fKEps Rpos k ε t u

/-- Definitional unfolding of `truncatedImplicitStep`. -/
lemma truncatedImplicitStep_def
    (Rpos : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (t : ℝ≥0) (h : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) :
    truncatedImplicitStep Rpos k ε t h x u = x + h • fKEps Rpos k ε t u := by rfl

/-- The Picard iteration $y_0 = x$, $y_{m+1} = x + h f_{k,\varepsilon}(t, y_m)$ approximating the
unique solution of Eq. (42). -/
noncomputable def truncatedImplicitIterate
    (Rpos : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (t : ℝ≥0) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x
  | m + 1 => truncatedImplicitStep Rpos k ε t h x (truncatedImplicitIterate Rpos k ε t h x m)

/-- Base case `truncatedImplicitIterate ... 0 = x`. -/
@[simp]
lemma truncatedImplicitIterate_zero
    (Rpos : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (t : ℝ≥0) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    truncatedImplicitIterate Rpos k ε t h x 0 = x := by rfl

/-- Step recurrence `truncatedImplicitIterate ... (m + 1) = x + h • fKEps ...`. -/
@[simp]
lemma truncatedImplicitIterate_succ
    (Rpos : Finset (EuclideanSpace ℝ (Fin d)))
    (k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (t : ℝ≥0) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    truncatedImplicitIterate Rpos k ε t h x (m + 1) =
      x + h • fKEps Rpos k ε t (truncatedImplicitIterate Rpos k ε t h x m) := by rfl

private lemma contractingWith_truncatedImplicitStep
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ≥0} (ht : t ≤ T) {h : ℝ} (hh0 : 0 < h) (hh1 : h < ε ^ 2 / LK Rpos T k)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < LK Rpos T k ∧
      LK Rpos T k * ε ^ (-2 : ℤ) * h < 1 ∧
      ContractingWith
        (⟨LK Rpos T k * ε ^ (-2 : ℤ) * h,
          mul_nonneg (mul_nonneg (LK_nonneg Rpos T k) (by positivity)) hh0.le⟩ : ℝ≥0)
        (truncatedImplicitStep Rpos k ε t h x) := by
  have hLK_nn : 0 ≤ LK Rpos T k := LK_nonneg Rpos T k
  have hLK_pos : 0 < LK Rpos T k := by
    by_contra hle
    have h0 : LK Rpos T k = 0 := le_antisymm (not_lt.mp hle) hLK_nn
    rw [h0, div_zero] at hh1
    linarith
  have hq_lt : LK Rpos T k * ε ^ (-2 : ℤ) * h < 1 := by
    have hmul : LK Rpos T k * h < ε ^ 2 := by
      rwa [lt_div_iff₀' hLK_pos] at hh1
    rw [zpow_neg, zpow_two, ← sq, mul_comm _ h, ← mul_assoc, mul_comm h, ← div_eq_mul_inv,
      div_lt_one (sq_pos_of_pos hε)]
    exact hmul
  refine ⟨hLK_pos, hq_lt, ⟨by exact_mod_cast hq_lt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩⟩
  rw [dist_eq_norm, dist_eq_norm, truncatedImplicitStep_def, truncatedImplicitStep_def,
    add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hh0.le]
  calc h * ‖fKEps Rpos k ε t u - fKEps Rpos k ε t v‖
      ≤ h * (LK Rpos T k * ε ^ (-2 : ℤ) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left (norm_fKEps_sub_le hA hε ht u v) hh0.le
    _ = (LK Rpos T k * ε ^ (-2 : ℤ) * h) * ‖u - v‖ := by ring

/-- Banach fixed-point existence and uniqueness for the truncated implicit equation Eq. (42)
($y = x + h f_{k,\varepsilon}(t, y)$) for $h \in (0, \varepsilon^2 / L_k)$. -/
theorem existsUnique_truncatedImplicit_eq
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ≥0} (ht : t ≤ T) {h : ℝ} (hh0 : 0 < h) (hh1 : h < ε ^ 2 / LK Rpos T k)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃! y, y = x + h • fKEps Rpos k ε t y := by
  obtain ⟨_, _, hcw⟩ := contractingWith_truncatedImplicitStep hA hε ht hh0 hh1 x
  refine ⟨hcw.fixedPoint _, (hcw.fixedPoint_isFixedPt).symm, fun y hy ↦ ?_⟩
  exact hcw.fixedPoint_unique hy.symm

/-- Geometric convergence bound for the Picard iterates $y_m$ of Eq. (42) (lines 2138–2140
of `main.tex`):
$|y - y_m| \le \frac{\sum_{\alpha \in R_+} k(t, \alpha) |\alpha|}{L_k (1 - L_k \varepsilon^{-2} h)}
  \varepsilon (L_k \varepsilon^{-2} h)^m$. -/
theorem norm_truncatedImplicit_sub_iterate_le
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ≥0} (ht : t ≤ T) {h : ℝ} (hh0 : 0 < h) (hh1 : h < ε ^ 2 / LK Rpos T k)
    (x y : EuclideanSpace ℝ (Fin d)) (hy : y = x + h • fKEps Rpos k ε t y) (m : ℕ) :
    ‖y - truncatedImplicitIterate Rpos k ε t h x m‖ ≤
      ((∑ α ∈ Rpos, k t α * ‖α‖) /
        (LK Rpos T k * (1 - LK Rpos T k * ε ^ (-2 : ℤ) * h))) *
        ε * (LK Rpos T k * ε ^ (-2 : ℤ) * h) ^ m := by
  obtain ⟨hLK_pos, hq_lt, hcw⟩ := contractingWith_truncatedImplicitStep hA hε ht hh0 hh1 x
  set q : ℝ := LK Rpos T k * ε ^ (-2 : ℤ) * h
  have hq_nn : 0 ≤ q := mul_nonneg (mul_nonneg hLK_pos.le (by positivity)) hh0.le
  have hy_fp : y = hcw.fixedPoint _ := hcw.fixedPoint_unique hy.symm
  have hit_eq : ∀ n : ℕ,
      truncatedImplicitIterate Rpos k ε t h x n = (truncatedImplicitStep Rpos k ε t h x)^[n] x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← ih]
      rfl
  have hdist : ‖y - truncatedImplicitIterate Rpos k ε t h x m‖ ≤
      ‖truncatedImplicitStep Rpos k ε t h x x - x‖ * q ^ m / (1 - q) := by
    rw [hy_fp, hit_eq m, ← dist_eq_norm, dist_comm]
    exact (hcw.apriori_dist_iterate_fixedPoint_le x m).trans_eq
      (by rw [dist_eq_norm x, norm_sub_rev x]; rfl)
  have hstep0 : ‖truncatedImplicitStep Rpos k ε t h x x - x‖ ≤
      h * ε⁻¹ * ∑ α ∈ Rpos, k t α * ‖α‖ := by
    rw [truncatedImplicitStep_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh0.le,
      fKEps_def, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hh0.le
    rw [Finset.mul_sum]
    refine (norm_sum_le Rpos _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg
      (mul_nonneg (hA.k_pos t ht α hα).le (gEps_pos hε _).le)]
    calc k t α * gEps ε ⟪α, x⟫_ℝ * ‖α‖
        ≤ k t α * ε⁻¹ * ‖α‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (gEps_le_inv hε _) (hA.k_pos t ht α hα).le) (norm_nonneg α)
      _ = ε⁻¹ * (k t α * ‖α‖) := by ring
  have hsum_nn : 0 ≤ ∑ α ∈ Rpos, k t α * ‖α‖ :=
    Finset.sum_nonneg fun α hα ↦ mul_nonneg (hA.k_pos t ht α hα).le (norm_nonneg α)
  have h1mq : 0 < 1 - q := sub_pos.mpr hq_lt
  have hcoef : h * ε⁻¹ ≤ ε / LK Rpos T k := by
    have hq_le : q ≤ 1 := hq_lt.le
    have heq : h * ε⁻¹ = q * (ε / LK Rpos T k) := by
      dsimp only [q]
      rw [zpow_neg, zpow_two]
      field_simp [hε.ne', hLK_pos.ne']
    rw [heq]
    exact mul_le_of_le_one_left (div_nonneg hε.le hLK_pos.le) hq_le
  calc ‖y - truncatedImplicitIterate Rpos k ε t h x m‖
      ≤ ‖truncatedImplicitStep Rpos k ε t h x x - x‖ * q ^ m / (1 - q) := hdist
    _ ≤ (h * ε⁻¹ * ∑ α ∈ Rpos, k t α * ‖α‖) * q ^ m / (1 - q) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hstep0 (pow_nonneg hq_nn m)) h1mq.le
    _ ≤ ((ε / LK Rpos T k) * ∑ α ∈ Rpos, k t α * ‖α‖) * q ^ m / (1 - q) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoef hsum_nn) (pow_nonneg hq_nn m)) h1mq.le
    _ = ((∑ α ∈ Rpos, k t α * ‖α‖) / (LK Rpos T k * (1 - q))) * ε * q ^ m := by
        field_simp [hLK_pos.ne', h1mq.ne']

/-- Combined Banach fixed-point existence, uniqueness, and geometric convergence theorem for
Eq. (42). -/
theorem existsUnique_and_geometric_truncatedImplicit_eq
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ≥0} (ht : t ≤ T) {h : ℝ} (hh0 : 0 < h) (hh1 : h < ε ^ 2 / LK Rpos T k)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∃! y, y = x + h • fKEps Rpos k ε t y) ∧
      ∀ y, y = x + h • fKEps Rpos k ε t y → ∀ m : ℕ,
        ‖y - truncatedImplicitIterate Rpos k ε t h x m‖ ≤
          ((∑ α ∈ Rpos, k t α * ‖α‖) /
            (LK Rpos T k * (1 - LK Rpos T k * ε ^ (-2 : ℤ) * h))) *
            ε * (LK Rpos T k * ε ^ (-2 : ℤ) * h) ^ m :=
  ⟨existsUnique_truncatedImplicit_eq hA hε ht hh0 hh1 x,
   fun y hy m ↦ norm_truncatedImplicit_sub_iterate_le hA hε ht hh0 hh1 x y hy m⟩

/-! ### Section 2: `Assump2` Instantiation and Local Truncation Error for `fK` -/

/-- Instantiation of `Assump2` for the radial Dunkl SDE Eq. (1) on
$D = \mathrm{openWeylChamber}(R_+)$ with $g = f_k$ and $h_0 = T + 1$, under global $1/2$-Hölder
time-regularity of `(b, σ)`. -/
theorem assump2_radialDunkl
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hne : Rpos.Nonempty) (hA : Assump1 Rpos T b σ k)
    (hb_all : ∃ Cb ≥ 0, ∀ s ≤ T, ∀ t ≤ T, ∀ x,
      ‖b t x - b s x‖ ≤ Cb * Real.sqrt |(t : ℝ) - (s : ℝ)|)
    (hσ_all : ∃ Cσ ≥ 0, ∀ s ≤ T, ∀ t ≤ T, ∀ x,
      frobNorm (σ t x - σ s x) ≤ Cσ * Real.sqrt |(t : ℝ) - (s : ℝ)|)
    (hξ : ξ ∈ openWeylChamber Rpos) (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X) :
    ∃ Lbs > 0, Assump2 hB T (openWeylChamber Rpos) b σ (fK Rpos k) ξ X Lbs ((T : ℝ) + 1) := by
  rcases hA.b_lip with ⟨Lb, _, hLb⟩
  rcases hA.sigma_lip with ⟨Lσ, _, hLσ⟩
  rcases hA.frobNorm_sigma_bdd hne with ⟨Mσ, _, hMσ⟩
  rcases hb_all with ⟨Cb, _, hCb⟩
  rcases hσ_all with ⟨Cσ, hCσ_nn, hCσ⟩
  let Lbs : ℝ := max (max (max Lb Lσ) (max Mσ Cb)) Cσ + 1
  have hLbs_pos : 0 < Lbs := by
    have : 0 ≤ Cσ := hCσ_nn
    linarith [le_max_right (max (max Lb Lσ) (max Mσ Cb)) Cσ]
  have hg_meas : Measurable (Function.uncurry (fK Rpos k)) := by
    simp_rw [Function.uncurry_def, fK_def]
    refine Finset.measurable_sum Rpos fun α hα ↦ ?_
    have hk_m : Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ k p.1 α) :=
      (hA.k_meas α hα).comp measurable_fst
    have hin_m : Measurable (fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) ↦ ⟪α, p.2⟫_ℝ) :=
      ((continuous_const.inner continuous_id).measurable).comp measurable_snd
    exact (hk_m.div hin_m).smul measurable_const
  refine ⟨Lbs, hLbs_pos, {
    isOpen_D := isOpen_openWeylChamber Rpos
    xi_mem := hξ
    b_meas := hA.b_meas
    sigma_meas := hA.sigma_meas
    g_meas := hg_meas
    isSol := (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX |>.2
    ae_mem_D := (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX |>.1
    g_growth := ⟨(∑ α ∈ Rpos, kSup T k α) + 1, by
      linarith [Finset.sum_nonneg (s := Rpos) fun α _ ↦ kSup_nonneg T k α],
      fun t ht x hx ↦ by
        rw [inner_self_fK hx]
        linarith [Finset.sum_le_sum (s := Rpos) fun α hα ↦ hA.k_le_kSup ht hα]⟩
    g_dissipative := fun t ht x hx y hy ↦
      inner_sub_fK_nonpos (fun α hα ↦ (hA.k_pos t ht α hα).le) hx hy
    hLbs_pos := hLbs_pos
    coeff_reg := fun s hs t ht x y ↦ by
      have h1 : Cb ≤ Lbs := by
        have := le_max_right Mσ Cb
        have := le_max_right (max Lb Lσ) (max Mσ Cb)
        have := le_max_left (max (max Lb Lσ) (max Mσ Cb)) Cσ
        linarith
      have h2 : Lb ≤ Lbs := by
        have := le_max_left Lb Lσ
        have := le_max_left (max Lb Lσ) (max Mσ Cb)
        have := le_max_left (max (max Lb Lσ) (max Mσ Cb)) Cσ
        linarith
      have h3 : Cσ ≤ Lbs := by
        have := le_max_right (max (max Lb Lσ) (max Mσ Cb)) Cσ
        linarith
      have h4 : Lσ ≤ Lbs := by
        have := le_max_right Lb Lσ
        have := le_max_left (max Lb Lσ) (max Mσ Cb)
        have := le_max_left (max (max Lb Lσ) (max Mσ Cb)) Cσ
        linarith
      have h5 : Mσ ≤ Lbs := by
        have := le_max_left Mσ Cb
        have := le_max_right (max Lb Lσ) (max Mσ Cb)
        have := le_max_left (max (max Lb Lσ) (max Mσ Cb)) Cσ
        linarith
      exact ⟨(hCb s hs t ht x).trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)),
        (hLb t ht x y).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)),
        (hCσ s hs t ht x).trans (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)),
        (hLσ t ht x y).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)),
        (hMσ t ht x).trans h5⟩
    hh₀_pos := by positivity
    implicit_unique := fun t ht x h hh0 _ ↦ by
      have hex := existsUnique_weylChamber_implicit_eq (c := fun α ↦ h * k t α) ⟨ξ, hξ⟩
        (fun α hα ↦ mul_pos hh0 (hA.k_pos t ht α hα)) x
      convert hex using 4 with y
      congr 1
      rw [fK_def, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [smul_smul, mul_div_assoc']
  }⟩

/-- Deterministic Cauchy--Schwarz bound on $|f_k(s, x) - f_k(t, y)|^2$ on $\mathbb{W}$
(lines 2065–2094 of `main.tex`). -/
private lemma norm_fK_sub_sq_le
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {Ck : ℝ}
    (hCk : ∀ s ≤ T, ∀ t ≤ T, ∀ α ∈ Rpos, |k t α - k s α| ≤ Ck * Real.sqrt |(t : ℝ) - (s : ℝ)|)
    {s t : ℝ≥0} (hs : s ≤ T) (ht : t ≤ T)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openWeylChamber Rpos) (hy : y ∈ openWeylChamber Rpos)
      :
    ‖fK Rpos k s x - fK Rpos k t y‖ ^ 2 ≤
      2 * (Rpos.card : ℝ) * Ck ^ 2 * |(t : ℝ) - (s : ℝ)| *
        ∑ α ∈ Rpos, ‖α‖ ^ 2 * ⟪α, x⟫_ℝ ^ (-2 : ℝ) +
      2 * (Rpos.card : ℝ) * ‖x - y‖ ^ 2 *
        ∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 4 * (⟪α, x⟫_ℝ ^ (-2 : ℝ) * ⟪α, y⟫_ℝ ^ (-2 : ℝ)) := by
  have hsplit : fK Rpos k s x - fK Rpos k t y =
      (fK Rpos k s x - fK Rpos k t x) + (fK Rpos k t x - fK Rpos k t y) := by abel
  have htri : ‖fK Rpos k s x - fK Rpos k t y‖ ^ 2 ≤
      2 * ‖fK Rpos k s x - fK Rpos k t x‖ ^ 2 + 2 * ‖fK Rpos k t x - fK Rpos k t y‖ ^ 2 := by
    rw [hsplit]
    have hn := norm_add_le (fK Rpos k s x - fK Rpos k t x) (fK Rpos k t x - fK Rpos k t y)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖fK Rpos k s x - fK Rpos k t x‖ - ‖fK Rpos k t x - fK Rpos k t y‖)]
  have htime : ‖fK Rpos k s x - fK Rpos k t x‖ ^ 2 ≤
      (Rpos.card : ℝ) * Ck ^ 2 * |(t : ℝ) - (s : ℝ)| *
        ∑ α ∈ Rpos, ‖α‖ ^ 2 * ⟪α, x⟫_ℝ ^ (-2 : ℝ) := by
    rw [fK_def, fK_def, ← Finset.sum_sub_distrib]
    have h1 : ‖∑ α ∈ Rpos, ((k s α / ⟪α, x⟫_ℝ) • α - (k t α / ⟪α, x⟫_ℝ) • α)‖ ≤
        ∑ α ∈ Rpos, |k s α - k t α| * ‖α‖ * ⟪α, x⟫_ℝ ^ (-1 : ℝ) := by
      refine (norm_sum_le Rpos _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
      have hax : 0 < ⟪α, x⟫_ℝ := (mem_openWeylChamber_iff.mp hx) α hα
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hax,
        Real.rpow_neg_one, div_eq_mul_inv]
      ring_nf; exact le_rfl
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Rpos
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      (fun α ↦ |k s α - k t α| * ‖α‖ * ⟪α, x⟫_ℝ ^ (-1 : ℝ))
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
    have hsq1 : ‖∑ α ∈ Rpos, ((k s α / ⟪α, x⟫_ℝ) • α - (k t α / ⟪α, x⟫_ℝ) • α)‖ ^ 2 ≤
        (Rpos.card : ℝ) * ∑ α ∈ Rpos, (|k s α - k t α| * ‖α‖ * ⟪α, x⟫_ℝ ^ (-1 : ℝ)) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
    refine hsq1.trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    have hax : 0 < ⟪α, x⟫_ℝ := (mem_openWeylChamber_iff.mp hx) α hα
    have hk_st : |k s α - k t α| ^ 2 ≤ Ck ^ 2 * |(t : ℝ) - (s : ℝ)| := by
      rw [abs_sub_comm]
      have h_le := pow_le_pow_left₀ (abs_nonneg _) (hCk s hs t ht α hα) 2
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)] at h_le
      exact h_le
    have hrpow : (⟪α, x⟫_ℝ ^ (-1 : ℝ)) ^ 2 = ⟪α, x⟫_ℝ ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast (⟪α, x⟫_ℝ ^ (-1 : ℝ)) 2, ← Real.rpow_mul hax.le]; norm_num
    have h_eq1 : (|k s α - k t α| * ‖α‖ * ⟪α, x⟫_ℝ ^ (-1 : ℝ)) ^ 2 =
        |k s α - k t α| ^ 2 * (‖α‖ ^ 2 * ⟪α, x⟫_ℝ ^ (-2 : ℝ)) := by
      rw [← hrpow]; ring
    have h_eq2 : (Ck ^ 2 * |(t : ℝ) - (s : ℝ)|) * (‖α‖ ^ 2 * ⟪α, x⟫_ℝ ^ (-2 : ℝ)) =
        Ck ^ 2 * (|(t : ℝ) - (s : ℝ)| * (‖α‖ ^ 2 * ⟪α, x⟫_ℝ ^ (-2 : ℝ))) := by ring
    rw [h_eq1, ← h_eq2]
    exact mul_le_mul_of_nonneg_right hk_st (by positivity)
  have hspace : ‖fK Rpos k t x - fK Rpos k t y‖ ^ 2 ≤
      (Rpos.card : ℝ) * ‖x - y‖ ^ 2 *
        ∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 4 * (⟪α, x⟫_ℝ ^ (-2 : ℝ) * ⟪α, y⟫_ℝ ^ (-2 : ℝ)) := by
    rw [fK_def, fK_def, ← Finset.sum_sub_distrib]
    have h1 : ‖∑ α ∈ Rpos, ((k t α / ⟪α, x⟫_ℝ) • α - (k t α / ⟪α, y⟫_ℝ) • α)‖ ≤
        ∑ α ∈ Rpos, kSup T k α * ‖α‖ ^ 2 * ‖x -
          y‖ * (⟪α, x⟫_ℝ ^ (-1 : ℝ) * ⟪α, y⟫_ℝ ^ (-1 : ℝ)) := by
      refine (norm_sum_le Rpos _).trans (Finset.sum_le_sum fun α hα ↦ ?_)
      have hax : 0 < ⟪α, x⟫_ℝ := (mem_openWeylChamber_iff.mp hx) α hα
      have hay : 0 < ⟪α, y⟫_ℝ := (mem_openWeylChamber_iff.mp hy) α hα
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hfrac : |k t α / ⟪α, x⟫_ℝ - k t α / ⟪α, y⟫_ℝ| ≤
          kSup T k α * ‖α‖ * ‖x - y‖ * (⟪α, x⟫_ℝ ^ (-1 : ℝ) * ⟪α, y⟫_ℝ ^ (-1 : ℝ)) := by
        have heq : k t α / ⟪α, x⟫_ℝ - k t α / ⟪α, y⟫_ℝ =
            k t α * ⟪α, y - x⟫_ℝ / (⟪α, x⟫_ℝ * ⟪α, y⟫_ℝ) := by
          rw [inner_sub_right]; field_simp [hax.ne', hay.ne']
        rw [heq, abs_div, abs_mul, abs_of_pos (hA.k_pos t ht α hα),
          abs_of_pos (mul_pos hax hay), Real.rpow_neg_one, Real.rpow_neg_one, div_eq_mul_inv,
          mul_inv]
        have hin : |⟪α, y - x⟫_ℝ| ≤ ‖α‖ * ‖x - y‖ := by
          rw [norm_sub_rev]; exact abs_real_inner_le_norm α (y - x)
        calc k t α * |⟪α, y - x⟫_ℝ| * ((⟪α, x⟫_ℝ)⁻¹ * (⟪α, y⟫_ℝ)⁻¹)
            ≤ kSup T k α * (‖α‖ * ‖x - y‖) * ((⟪α, x⟫_ℝ)⁻¹ * (⟪α, y⟫_ℝ)⁻¹) := by
              refine mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (inv_nonneg.mpr hax.le) (inv_nonneg.mpr hay.le))
              exact mul_le_mul (hA.k_le_kSup ht hα) hin (abs_nonneg _) (kSup_nonneg T k α)
          _ = kSup T k α * ‖α‖ * ‖x - y‖ * ((⟪α, x⟫_ℝ)⁻¹ * (⟪α, y⟫_ℝ)⁻¹) := by ring
      calc |k t α / ⟪α, x⟫_ℝ - k t α / ⟪α, y⟫_ℝ| * ‖α‖
          ≤ (kSup T k α * ‖α‖ * ‖x - y‖ * (⟪α, x⟫_ℝ ^ (-1 : ℝ) * ⟪α, y⟫_ℝ ^ (-1 : ℝ))) * ‖α‖ :=
            mul_le_mul_of_nonneg_right hfrac (norm_nonneg α)
        _ = kSup T k α * ‖α‖ ^ 2 * ‖x - y‖ * (⟪α, x⟫_ℝ ^ (-1 : ℝ) * ⟪α, y⟫_ℝ ^ (-1 : ℝ)) := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Rpos
      (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      (fun α ↦ kSup T k α * ‖α‖ ^ 2 * ‖x - y‖ * (⟪α, x⟫_ℝ ^ (-1 : ℝ) * ⟪α, y⟫_ℝ ^ (-1 : ℝ)))
    simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
    have hsq1 : ‖∑ α ∈ Rpos, ((k t α / ⟪α, x⟫_ℝ) • α - (k t α / ⟪α, y⟫_ℝ) • α)‖ ^ 2 ≤
        (Rpos.card : ℝ) * ∑ α ∈ Rpos,
          (kSup T k α * ‖α‖ ^ 2 * ‖x - y‖ * (⟪α, x⟫_ℝ ^ (-1 : ℝ) * ⟪α, y⟫_ℝ ^ (-1 : ℝ))) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
    refine hsq1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    have hax : 0 < ⟪α, x⟫_ℝ := (mem_openWeylChamber_iff.mp hx) α hα
    have hay : 0 < ⟪α, y⟫_ℝ := (mem_openWeylChamber_iff.mp hy) α hα
    have hr1 : (⟪α, x⟫_ℝ ^ (-1 : ℝ)) ^ 2 = ⟪α, x⟫_ℝ ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast (⟪α, x⟫_ℝ ^ (-1 : ℝ)) 2, ← Real.rpow_mul hax.le]; norm_num
    have hr2 : (⟪α, y⟫_ℝ ^ (-1 : ℝ)) ^ 2 = ⟪α, y⟫_ℝ ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast (⟪α, y⟫_ℝ ^ (-1 : ℝ)) 2, ← Real.rpow_mul hay.le]; norm_num
    exact le_of_eq (by rw [← hr1, ← hr2]; ring)
  refine htri.trans ?_
  have hsum_bd := add_le_add (mul_le_mul_of_nonneg_left htime (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hspace (by norm_num : (0 : ℝ) ≤ 2))
  refine hsum_bd.trans_eq ?_
  ring

-- Elementary Cauchy-Schwarz bound on `Set.Ioc a b`:
-- `‖∫ s in Set.Ioc a b, F s ∂nnvolume‖ ^ 2 ≤ ((b : ℝ) - (a : ℝ)) * ∫ s in Set.Ioc a b, ‖F s‖ ^ 2
-- ∂nnvolume`.
private lemma norm_setIntegral_Ioc_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ≥0} (hab : a ≤ b) {F : ℝ≥0 → E}
    (hF : IntegrableOn F (Set.Ioc a b) nnvolume)
    (hF2 : IntegrableOn (fun s ↦ ‖F s‖ ^ 2) (Set.Ioc a b) nnvolume) :
    ‖∫ s in Set.Ioc a b, F s ∂nnvolume‖ ^ 2 ≤
      ((b : ℝ) - (a : ℝ)) * ∫ s in Set.Ioc a b, ‖F s‖ ^ 2 ∂nnvolume := by
  have hlen : nnvolume.real (Set.Ioc a b) = (b : ℝ) - (a : ℝ) := by
    rw [Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub hab]
  set I1 : ℝ := ∫ s in Set.Ioc a b, ‖F s‖ ∂nnvolume
  set I2 : ℝ := ∫ s in Set.Ioc a b, ‖F s‖ ^ 2 ∂nnvolume
  set L : ℝ := (b : ℝ) - (a : ℝ)
  have hI1_nn : 0 ≤ I1 := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _
  have hI2_nn : 0 ≤ I2 := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hL_nn : 0 ≤ L := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hnorm_le : ‖∫ s in Set.Ioc a b, F s ∂nnvolume‖ ≤ I1 := norm_integral_le_integral_norm _
  have hcs : I1 ^ 2 ≤ L * I2 := by
    rcases eq_or_lt_of_le hL_nn with hL0 | hLpos
    · have hlen0 : nnvolume (Set.Ioc a b) = 0 := by
        rw [nnvolume_Ioc]
        have hab_eq : b - a = 0 := by
          ext; rw [NNReal.coe_sub hab]; exact hL0.symm
        simp [hab_eq]
      have hI1_0 : I1 = 0 := setIntegral_measure_zero (fun s ↦ ‖F s‖) hlen0
      rw [hI1_0, ← hL0]; norm_num
    · set c : ℝ := I1 / L
      have h0 : 0 ≤ ∫ s in Set.Ioc a b, (‖F s‖ - c) ^ 2 ∂nnvolume :=
        setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
      have hexp : ∫ s in Set.Ioc a b, (‖F s‖ - c) ^ 2 ∂nnvolume =
          I2 - 2 * c * I1 + c ^ 2 * L := by
        have heq : (fun s ↦ (‖F s‖ - c) ^ 2) = fun s ↦ (‖F s‖ ^ 2 - 2 * c * ‖F s‖) + c ^ 2 := by
          ext s; ring
        have hsub : IntegrableOn (fun s ↦ ‖F s‖ ^ 2 - 2 * c * ‖F s‖) (Set.Ioc a b) nnvolume :=
          hF2.sub (hF.norm.const_mul (2 * c))
        have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ c ^ 2) (Set.Ioc a b) nnvolume :=
          integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)
        rw [heq, integral_add hsub hconst, integral_sub hF2 (hF.norm.const_mul (2 * c)),
          integral_const_mul, setIntegral_const, smul_eq_mul, hlen, mul_comm L (c ^ 2)]
      have hquad : 0 ≤ I2 - I1 ^ 2 / L := by
        have hc_eq : 2 * c * I1 - c ^ 2 * L = I1 ^ 2 / L := by
          dsimp only [c]; field_simp [hLpos.ne']; ring
        linarith
      rwa [sub_nonneg, div_le_iff₀ hLpos, mul_comm] at hquad
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

/-- Three-factor AM--GM bound with step-size rescaling:
for `0 < Δ` and `u, v, w ≥ 0`,
`u * v * w ≤ (1 / 3) * (u ^ 3 / Δ ^ 2 + Δ * v ^ 3 + Δ * w ^ 3)`. -/
private lemma mul3_le_amgm_rescaled {Δ u v w : ℝ} (hΔ : 0 < Δ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    u * v * w ≤ (1 / 3) * (u ^ 3 / Δ ^ 2 + Δ * v ^ 3 + Δ * w ^ 3) := by
  have h1 : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
    intro a b c ha hb hc
    have hid : a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
        (1 / 2) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by ring
    have hnn : 0 ≤ (1 / 2) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    linarith
  have h := h1 (u / Δ) v w (div_nonneg hu hΔ.le) hv hw
  have hpow : (u / Δ) ^ 3 = u ^ 3 / Δ ^ 3 := div_pow u Δ 3
  rw [hpow] at h
  have hmul := mul_le_mul_of_nonneg_left h hΔ.le
  have h_lhs : Δ * (3 * (u / Δ * v * w)) = 3 * (u * v * w) := by
    field_simp [hΔ.ne']
  have h_rhs : Δ * (u ^ 3 / Δ ^ 3 + v ^ 3 + w ^ 3) = u ^ 3 / Δ ^ 2 + Δ * v ^ 3 + Δ * w ^ 3 := by
    field_simp [hΔ.ne']
  linarith

/-- Local truncation error bound $\sup_{\ell < n} \mathbb{E}[|r^{(n)}(f_k, \ell)|^2] \le
C (\Delta t)^3$ for the radial Dunkl $\theta$-scheme (`main.tex`, lines 2021–2119). -/
theorem integral_norm_rg_fK_sq_le_of_bounds
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hA : Assump1 Rpos T b σ k) (hH : HolderHalf Rpos T b σ k)
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    (hneg2_ex : ∃ C ≥ 0, ∀ α ∈ Rpos, ∀ t ≤ T,
      Integrable (fun ω ↦ ⟪α, X t ω⟫_ℝ ^ (-2 : ℝ)) P ∧
        ∫ ω, ⟪α, X t ω⟫_ℝ ^ (-2 : ℝ) ∂P ≤ C)
    (hneg6_ex : ∃ C ≥ 0, ∀ α ∈ Rpos, ∀ t ≤ T,
      Integrable (fun ω ↦ ⟪α, X t ω⟫_ℝ ^ (-6 : ℝ)) P ∧
        ∫ ω, ⟪α, X t ω⟫_ℝ ^ (-6 : ℝ) ∂P ≤ C)
    (hkol6_ex : ∃ C > 0, ∀ s ≤ T, ∀ t ≤ T,
      Integrable (fun ω ↦ ‖X t ω - X s ω‖ ^ (6 : ℝ)) P ∧
        ∫ ω, ‖X t ω - X s ω‖ ^ (6 : ℝ) ∂P ≤ C * |(t : ℝ) - (s : ℝ)| ^ ((6 : ℝ) / 2))
    {θ₀ : ℝ} (hθ₀1 : θ₀ < 1 / 2) :
    ∃ C > 0, ∀ n ≥ 1, ∀ θ ∈ Set.Icc 0 θ₀, ∀ ℓ < n,
      Integrable (fun ω ↦ ‖rg T (fK Rpos k) X n θ ℓ ω‖ ^ 2) P ∧
        ∫ ω, ‖rg T (fK Rpos k) X n θ ℓ ω‖ ^ 2 ∂P ≤ C * gridStep T n ^ 3 := by
  classical
  have := hB.isProbabilityMeasure
  rcases hH.k_holder with ⟨Ck, _, hCk⟩
  obtain ⟨C_neg2, hCneg2_nn, hneg2⟩ := hneg2_ex
  obtain ⟨C_neg6, hCneg6_nn, hneg6⟩ := hneg6_ex
  obtain ⟨C_kol6, hCkol6_pos, hkol6⟩ := hkol6_ex
  obtain ⟨Cb_lin, hCb_lin_nn, hCb_lin⟩ := hA.b_linear_growth
  let K_t : ℝ := 2 * (Rpos.card : ℝ) * Ck ^ 2 * ∑ α ∈ Rpos, ‖α‖ ^ 2
  let K_s : ℝ := 2 * (Rpos.card : ℝ) * ∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 4
  have hKt_nn : 0 ≤ K_t := by positivity
  have hKs_nn : 0 ≤ K_s := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun α _ ↦ by have := kSup_nonneg T k α; positivity)
  let C_slice : ℝ := K_t * ((Rpos.card : ℝ) * C_neg2) +
    K_s * ((1 / 3) * (2 * C_kol6 + 4 * ((Rpos.card : ℝ) * C_neg6)))
  have hC_slice_nn : 0 ≤ C_slice := by positivity
  let C : ℝ := 4 * C_slice + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn θ hθ ℓ hℓ ↦ ?_⟩
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hTpos
  · subst hT0
    have hrg0 : ∀ ω, rg 0 (fK Rpos k) X n θ ℓ ω = 0 := fun ω ↦ by
      rw [rg_def]
      have hemp : Set.Ioc (gridTime 0 n ℓ) (gridTime 0 n (ℓ + 1)) = ∅ := by
        have h0 : gridTime 0 n ℓ = 0 := by ext; simp [gridTime_coe, gridStep_def]
        have h1 : gridTime 0 n (ℓ + 1) = 0 := by ext; simp [gridTime_coe, gridStep_def]
        rw [h0, h1, Set.Ioc_self]
      rw [hemp, setIntegral_empty]
    refine ⟨(integrable_const (0 : ℝ)).congr (.of_forall fun ω ↦ by
      dsimp only; rw [hrg0 ω, norm_zero, zero_pow (by norm_num)]), ?_⟩
    simp only [hrg0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero]
    exact mul_nonneg hC_pos.le (pow_nonneg (gridStep_nonneg 0 n) 3)
  · set tℓ := gridTime T n ℓ
    set tℓ1 := gridTime T n (ℓ + 1)
    set Δt := gridStep T n
    have hΔt_pos : 0 < Δt := gridStep_pos hTpos hn
    have htℓ_le : tℓ ≤ tℓ1 := gridTime_mono T n (Nat.le_succ ℓ)
    have htℓ1_T : tℓ1 ≤ T := gridTime_le_T hℓ
    have htℓ_T : tℓ ≤ T := htℓ_le.trans htℓ1_T
    have hlen : (tℓ1 : ℝ) - (tℓ : ℝ) = Δt := gridTime_succ_sub T n ℓ
    have hθ0 : 0 ≤ θ := hθ.1
    have hθ1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    have hθ_le1 : θ ≤ 1 := by linarith [hθ.2]
    let D_dom (s : ℝ≥0) (ω : Ω) : ℝ :=
      K_t * Δt * (∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ)) +
      K_s * ((1 / 3) * ((‖X s ω - X tℓ ω‖ ^ 6 + ‖X s ω - X tℓ1 ω‖ ^ 6) / Δt ^ 2 +
        2 * Δt * (∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-6 : ℝ)) +
        Δt * (∑ α ∈ Rpos, |⟪α, X tℓ ω⟫_ℝ| ^ (-6 : ℝ)) +
        Δt * (∑ α ∈ Rpos, |⟪α, X tℓ1 ω⟫_ℝ| ^ (-6 : ℝ))))
    have hD_nn (s : ℝ≥0) (ω : Ω) : 0 ≤ D_dom s ω := by
      dsimp only [D_dom]
      have h1 : 0 ≤ ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have h2 : 0 ≤ ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-6 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have h3 : 0 ≤ ∑ α ∈ Rpos, |⟪α, X tℓ ω⟫_ℝ| ^ (-6 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have h4 : 0 ≤ ∑ α ∈ Rpos, |⟪α, X tℓ1 ω⟫_ℝ| ^ (-6 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      positivity
    have hX_sde := ((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).2
    have hX_meas : Measurable (Function.uncurry X) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact hX_sde.isStronglyPredictable.measurable.mono (ℱ.predictable_le_prod) le_rfl
    have hX_slice_meas (u : ℝ≥0) : Measurable (X u) :=
      ((hX_sde.isStronglyPredictable.stronglyAdapted u).mono (ℱ.le u)).measurable
    have hfin : IsFiniteMeasure (nnvolume.restrict (Set.Ioc tℓ tℓ1)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    have hneg_prod_int {q : ℝ} (Cq : ℝ)
        (hq_bd : ∀ α ∈ Rpos, ∀ u ≤ T,
          Integrable (fun ω ↦ ⟪α, X u ω⟫_ℝ ^ (-q)) P ∧ ∫ ω, ⟪α, X u ω⟫_ℝ ^ (-q) ∂P ≤ Cq)
        (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) :
        Integrable (fun p : ℝ≥0 × Ω ↦ |⟪α, X p.1 p.2⟫_ℝ| ^ (-q))
          ((nnvolume.restrict (Set.Ioc tℓ tℓ1)).prod P) := by
      have hm : Measurable (fun p : ℝ≥0 × Ω ↦ |⟪α, X p.1 p.2⟫_ℝ| ^ (-q)) :=
        ((continuous_abs.measurable.comp
          ((continuous_const.inner continuous_id).measurable.comp hX_meas))).pow_const (-q)
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
      have hslice : ∀ s ∈ Set.Ioc tℓ tℓ1,
          ∫⁻ ω, ‖|⟪α, X s ω⟫_ℝ| ^ (-q)‖ₑ ∂P ≤ ENNReal.ofReal Cq := by
        intro s hs
        have hsT : s ≤ T := hs.2.trans htℓ1_T
        obtain ⟨hint, hbd⟩ := hq_bd α hα s hsT
        have hae : (fun ω ↦ ‖|⟪α, X s ω⟫_ℝ| ^ (-q)‖ₑ) =ᵐ[P]
            fun ω ↦ ENNReal.ofReal (⟪α, X s ω⟫_ℝ ^ (-q)) := by
          filter_upwards [((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).1] with ω hW
          have hpos_in : 0 < ⟪α, X s ω⟫_ℝ := (mem_openWeylChamber_iff.mp (hW s hsT)) α hα
          rw [abs_of_pos hpos_in, Real.eNorm_eq_ofReal (Real.rpow_nonneg hpos_in.le (-q))]
        rw [lintegral_congr_ae hae,
          ← ofReal_integral_eq_lintegral_ofReal hint
            (((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).1.mono fun ω hW ↦
              Real.rpow_nonneg ((mem_openWeylChamber_iff.mp (hW s hsT)) α hα).le (-q))]
        exact ENNReal.ofReal_le_ofReal hbd
      calc ∫⁻ s, ∫⁻ ω, ‖|⟪α, X s ω⟫_ℝ| ^ (-q)‖ₑ ∂P ∂(nnvolume.restrict (Set.Ioc tℓ tℓ1))
          ≤ ∫⁻ _s, ENNReal.ofReal Cq ∂(nnvolume.restrict (Set.Ioc tℓ tℓ1)) :=
            setLIntegral_mono' measurableSet_Ioc hslice
        _ = ENNReal.ofReal Cq * (nnvolume.restrict (Set.Ioc tℓ tℓ1)) Set.univ :=
            lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have hkol_prod_int (u : ℝ≥0) (hu : u ≤ T) :
        Integrable (fun p : ℝ≥0 × Ω ↦ ‖X p.1 p.2 - X u p.2‖ ^ (6 : ℝ))
          ((nnvolume.restrict (Set.Ioc tℓ tℓ1)).prod P) := by
      have hm : Measurable (fun p : ℝ≥0 × Ω ↦ ‖X p.1 p.2 - X u p.2‖ ^ (6 : ℝ)) :=
        (((hX_meas.sub ((hX_slice_meas u).comp measurable_snd)).norm).pow_const 6)
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
      have hslice : ∀ s ∈ Set.Ioc tℓ tℓ1,
          ∫⁻ ω, ‖‖X s ω - X u ω‖ ^ (6 : ℝ)‖ₑ ∂P ≤ ENNReal.ofReal (C_kol6 * (T : ℝ) ^ (3 : ℝ)) := by
        intro s hs
        have hsT : s ≤ T := hs.2.trans htℓ1_T
        obtain ⟨hint, hbd⟩ := hkol6 s hsT u hu
        have hae : (fun ω ↦ ‖‖X s ω - X u ω‖ ^ (6 : ℝ)‖ₑ) =
            fun ω ↦ ENNReal.ofReal (‖X s ω - X u ω‖ ^ (6 : ℝ)) :=
          funext fun ω ↦ Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
        have hbd' : ∫ ω, ‖X s ω - X u ω‖ ^ (6 : ℝ) ∂P ≤
            C_kol6 * |(u : ℝ) - (s : ℝ)| ^ ((6 : ℝ) / 2) := by
          simpa only [norm_sub_rev (X s _) (X u _)] using hbd
        have hint' : Integrable (fun ω ↦ ‖X s ω - X u ω‖ ^ (6 : ℝ)) P := by
          simpa only [norm_sub_rev (X s _) (X u _)] using hint
        rw [hae, ← ofReal_integral_eq_lintegral_ofReal hint'
          (.of_forall fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        refine ENNReal.ofReal_le_ofReal (hbd'.trans ?_)
        have habs : |(u : ℝ) - (s : ℝ)| ≤ (T : ℝ) := by
          rw [abs_le]
          constructor
          · linarith [NNReal.coe_nonneg u, (show (s : ℝ) ≤ (T : ℝ) from hsT)]
          · linarith [NNReal.coe_nonneg s, (show (u : ℝ) ≤ (T : ℝ) from hu)]
        have hrpow : |(u : ℝ) - (s : ℝ)| ^ ((6 : ℝ) / 2) ≤ (T : ℝ) ^ (3 : ℝ) := by
          rw [show (6 : ℝ) / 2 = 3 by norm_num]
          exact Real.rpow_le_rpow (abs_nonneg _) habs (by norm_num)
        exact mul_le_mul_of_nonneg_left hrpow hCkol6_pos.le
      calc ∫⁻ s, ∫⁻ ω, ‖‖X s ω - X u ω‖ ^ (6 : ℝ)‖ₑ ∂P ∂(nnvolume.restrict (Set.Ioc tℓ tℓ1))
          ≤ ∫⁻ _s, ENNReal.ofReal (C_kol6 * (T : ℝ) ^ (3 : ℝ))
              ∂(nnvolume.restrict (Set.Ioc tℓ tℓ1)) :=
            setLIntegral_mono' measurableSet_Ioc hslice
        _ = ENNReal.ofReal (C_kol6 * (T : ℝ) ^ (3 : ℝ)) *
              (nnvolume.restrict (Set.Ioc tℓ tℓ1)) Set.univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
    have hneg_slice_int (u : ℝ≥0) (hu : u ≤ T) (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) :
        Integrable (fun p : ℝ≥0 × Ω ↦ |⟪α, X u p.2⟫_ℝ| ^ (-6 : ℝ))
          ((nnvolume.restrict (Set.Ioc tℓ tℓ1)).prod P) := by
      obtain ⟨hint, _⟩ := hneg6 α hα u hu
      have hint' : Integrable (fun ω ↦ |⟪α, X u ω⟫_ℝ| ^ (-6 : ℝ)) P := by
        refine hint.congr ?_
        filter_upwards [((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).1] with ω hW
        rw [abs_of_pos ((mem_openWeylChamber_iff.mp (hW u hu)) α hα)]
      exact (integrable_const (1 : ℝ)).mul_prod hint' |>.congr (.of_forall fun p ↦ by simp)
    have hD_prod_int : Integrable (Function.uncurry D_dom)
        ((nnvolume.restrict (Set.Ioc tℓ tℓ1)).prod P) := by
      have h1 : Integrable (fun p : ℝ≥0 × Ω ↦ K_t * Δt * ∑ α ∈ Rpos, |⟪α, X p.1 p.2⟫_ℝ| ^ (-2 : ℝ))
          ((nnvolume.restrict (Set.Ioc tℓ tℓ1)).prod P) :=
        (integrable_finsetSum Rpos fun α hα ↦ hneg_prod_int C_neg2 hneg2 α hα).const_mul (K_t * Δt)
      have h2 : Integrable
          (fun p : ℝ≥0 × Ω ↦ (‖X p.1 p.2 - X tℓ p.2‖ ^ 6 + ‖X p.1 p.2 - X tℓ1 p.2‖ ^ 6) / Δt ^ 2)
          ((nnvolume.restrict (Set.Ioc tℓ tℓ1)).prod P) :=
        ((hkol_prod_int tℓ htℓ_T).add (hkol_prod_int tℓ1 htℓ1_T)).div_const (Δt ^ 2) |>.congr
          (.of_forall fun p ↦ by simp)
      have h3 : Integrable
          (fun p : ℝ≥0 × Ω ↦ 2 * Δt * ∑ α ∈ Rpos, |⟪α, X p.1 p.2⟫_ℝ| ^ (-6 : ℝ))
          ((nnvolume.restrict (Set.Ioc tℓ tℓ1)).prod P) :=
        (integrable_finsetSum Rpos fun α hα ↦ hneg_prod_int C_neg6 hneg6 α hα).const_mul (2 * Δt)
      have h4 : Integrable
          (fun p : ℝ≥0 × Ω ↦ Δt * ∑ α ∈ Rpos, |⟪α, X tℓ p.2⟫_ℝ| ^ (-6 : ℝ))
          ((nnvolume.restrict (Set.Ioc tℓ tℓ1)).prod P) :=
        (integrable_finsetSum Rpos fun α hα ↦ hneg_slice_int tℓ htℓ_T α hα).const_mul Δt
      have h5 : Integrable
          (fun p : ℝ≥0 × Ω ↦ Δt * ∑ α ∈ Rpos, |⟪α, X tℓ1 p.2⟫_ℝ| ^ (-6 : ℝ))
          ((nnvolume.restrict (Set.Ioc tℓ tℓ1)).prod P) :=
        (integrable_finsetSum Rpos fun α hα ↦ hneg_slice_int tℓ1 htℓ1_T α hα).const_mul Δt
      exact h1.add ((((h2.add h3).add h4).add h5).const_mul (1 / 3) |>.const_mul K_s)
    have hID_int : Integrable (fun ω ↦ ∫ s in Set.Ioc tℓ tℓ1, D_dom s ω ∂nnvolume) P :=
      hD_prod_int.integral_prod_right
    have hrg_pw : ∀ᵐ ω ∂P, ‖rg T (fK Rpos k) X n θ ℓ ω‖ ^ 2 ≤
        4 * Δt * ∫ s in Set.Ioc tℓ tℓ1, D_dom s ω ∂nnvolume := by
      filter_upwards [((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).1,
        hX_sde.ae_continuous,
        ae_all_iff.mpr fun i : Fin d ↦ hX_sde.ae_integrableOn_drift i,
        hD_prod_int.prod_left_ae] with ω hW hcX hdr hD_s_int
      have hD_on : IntegrableOn (fun s ↦ D_dom s ω) (Set.Ioc tℓ tℓ1) nnvolume := hD_s_int
      have hfinT : nnvolume (Set.Iic T) < ⊤ := by rw [nnvolume_Iic]; exact ENNReal.coe_lt_top
      have hfK_on : IntegrableOn (fun s ↦ fK Rpos k s (X s ω)) (Set.Ioc tℓ tℓ1) nnvolume := by
        have hbg_int : IntegrableOn (fun s ↦ b s (X s ω) + fK Rpos k s (X s ω))
            (Set.Iic T) nnvolume := by
          rw [show (fun s ↦ b s (X s ω) + fK Rpos k s (X s ω)) = fun s ↦ ∑ i : Fin d,
              ((b s (X s ω) + fK Rpos k s (X s ω)).ofLp i) • EuclideanSpace.single i (1 : ℝ) from
            funext fun s ↦ by ext j; simp [PiLp.add_apply, EuclideanSpace.single, Pi.single_apply]]
          exact integrable_finsetSum Finset.univ fun i _ ↦ (hdr i).smul_const _
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
          hcX.continuousOn
        have hb_int : IntegrableOn (fun s ↦ b s (X s ω)) (Set.Iic T) nnvolume := by
          refine IntegrableOn.of_bound hfinT
            (hA.b_meas.comp (measurable_id.prodMk hcX.measurable)).aestronglyMeasurable
            (Cb_lin * (1 + max M 0)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
          have hXs : ‖X s ω‖ ≤ max M 0 := (hM s ⟨zero_le, hs⟩).trans (le_max_left M 0)
          exact (hCb_lin s hs (X s ω)).trans (by gcongr)
        have hfK_Iic : IntegrableOn (fun s ↦ fK Rpos k s (X s ω)) (Set.Iic T) nnvolume := by
          rw [show (fun s ↦ fK Rpos k s (X s ω)) =
              fun s ↦ (b s (X s ω) + fK Rpos k s (X s ω)) - b s (X s ω) by ext s; simp]
          exact hbg_int.sub hb_int
        exact hfK_Iic.mono_set (Set.Ioc_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr htℓ1_T))
      let H (s : ℝ≥0) : EuclideanSpace ℝ (Fin d) :=
        fK Rpos k s (X s ω) - θ • fK Rpos k tℓ (X tℓ ω) -
          (1 - θ) • fK Rpos k tℓ1 (X tℓ1 ω)
      have hH_on : IntegrableOn H (Set.Ioc tℓ tℓ1) nnvolume :=
        (hfK_on.sub (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))).sub
          (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
      have hH_pt : ∀ s ∈ Set.Ioc tℓ tℓ1, ‖H s‖ ^ 2 ≤ 4 * D_dom s ω := by
        intro s hs
        have hsT : s ≤ T := hs.2.trans htℓ1_T
        have hH_eq : H s =
            θ • (fK Rpos k s (X s ω) - fK Rpos k tℓ (X tℓ ω)) +
              (1 - θ) • (fK Rpos k s (X s ω) - fK Rpos k tℓ1 (X tℓ1 ω)) := by
          dsimp only [H]
          rw [smul_sub, smul_sub, sub_smul, one_smul]
          module
        have hnorm_H : ‖H s‖ ≤
            ‖fK Rpos k s (X s ω) - fK Rpos k tℓ (X tℓ ω)‖ +
              ‖fK Rpos k s (X s ω) - fK Rpos k tℓ1 (X tℓ1 ω)‖ := by
          rw [hH_eq]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg hθ0]
            exact mul_le_of_le_one_left (norm_nonneg _) hθ_le1
          · rw [norm_smul, Real.norm_of_nonneg hθ1]
            exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
        have hsq_H : ‖H s‖ ^ 2 ≤
            2 * ‖fK Rpos k s (X s ω) - fK Rpos k tℓ (X tℓ ω)‖ ^ 2 +
              2 * ‖fK Rpos k s (X s ω) - fK Rpos k tℓ1 (X tℓ1 ω)‖ ^ 2 := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_H 2
          nlinarith [sq_nonneg
            (‖fK Rpos k s (X s ω) - fK Rpos k tℓ (X tℓ ω)‖ -
              ‖fK Rpos k s (X s ω) - fK Rpos k tℓ1 (X tℓ1 ω)‖)]
        have hb1 := norm_fK_sub_sq_le hA hCk hsT htℓ_T (hW s hsT) (hW tℓ htℓ_T)
        have hb2 := norm_fK_sub_sq_le hA hCk hsT htℓ1_T (hW s hsT) (hW tℓ1 htℓ1_T)
        have hdt1 : |(tℓ : ℝ) - (s : ℝ)| ≤ Δt := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le))]
          linarith [(show (s : ℝ) ≤ (tℓ1 : ℝ) from hs.2)]
        have hdt2 : |(tℓ1 : ℝ) - (s : ℝ)| ≤ Δt := by
          rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))]
          linarith [(show (tℓ : ℝ) ≤ (s : ℝ) from hs.1.le)]
        have hsum2_eq : ∑ α ∈ Rpos, ‖α‖ ^ 2 * ⟪α, X s ω⟫_ℝ ^ (-2 : ℝ) ≤
            (∑ α ∈ Rpos, ‖α‖ ^ 2) * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun α hα ↦ ?_
          have hax : 0 < ⟪α, X s ω⟫_ℝ := (mem_openWeylChamber_iff.mp (hW s hsT)) α hα
          have hterm_eq : ‖α‖ ^ 2 * ⟪α, X s ω⟫_ℝ ^ (-2 : ℝ) =
              ‖α‖ ^ 2 * |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ) := by rw [abs_of_pos hax]
          rw [hterm_eq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun β ↦ |⟪β, X s ω⟫_ℝ| ^ (-2 : ℝ))
              (fun β _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hα) (sq_nonneg _)
        have hsp_u (u : ℝ≥0) (huT : u ≤ T) :
            ‖X s ω - X u ω‖ ^ 2 *
              ∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 4 *
                (⟪α, X s ω⟫_ℝ ^ (-2 : ℝ) * ⟪α, X u ω⟫_ℝ ^ (-2 : ℝ)) ≤
            (∑ α ∈ Rpos, kSup T k α ^ 2 * ‖α‖ ^ 4) *
              ((1 / 3) * (‖X s ω - X u ω‖ ^ 6 / Δt ^ 2 +
                Δt * (∑ β ∈ Rpos, |⟪β, X s ω⟫_ℝ| ^ (-6 : ℝ)) +
                Δt * (∑ β ∈ Rpos, |⟪β, X u ω⟫_ℝ| ^ (-6 : ℝ)))) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_le_sum fun α hα ↦ ?_
          have hax : 0 < ⟪α, X s ω⟫_ℝ := (mem_openWeylChamber_iff.mp (hW s hsT)) α hα
          have hau : 0 < ⟪α, X u ω⟫_ℝ := (mem_openWeylChamber_iff.mp (hW u huT)) α hα
          have ham := mul3_le_amgm_rescaled hΔt_pos (sq_nonneg ‖X s ω - X u ω‖)
            (Real.rpow_nonneg hax.le (-2 : ℝ)) (Real.rpow_nonneg hau.le (-2 : ℝ))
          have hp1 : (‖X s ω - X u ω‖ ^ 2) ^ 3 = ‖X s ω - X u ω‖ ^ (6 : ℝ) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 2,
              ← Real.rpow_mul (norm_nonneg _)]; norm_num
          have hp2 : (⟪α, X s ω⟫_ℝ ^ (-2 : ℝ)) ^ 3 = |⟪α, X s ω⟫_ℝ| ^ (-6 : ℝ) := by
            rw [abs_of_pos hax, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hax.le]; norm_num
          have hp3 : (⟪α, X u ω⟫_ℝ ^ (-2 : ℝ)) ^ 3 = |⟪α, X u ω⟫_ℝ| ^ (-6 : ℝ) := by
            rw [abs_of_pos hau, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hau.le]; norm_num
          have hs_le : |⟪α, X s ω⟫_ℝ| ^ (-6 : ℝ) ≤ ∑ β ∈ Rpos, |⟪β, X s ω⟫_ℝ| ^ (-6 : ℝ) :=
            Finset.single_le_sum (f := fun β ↦ |⟪β, X s ω⟫_ℝ| ^ (-6 : ℝ))
              (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hα
          have hu_le : |⟪α, X u ω⟫_ℝ| ^ (-6 : ℝ) ≤ ∑ β ∈ Rpos, |⟪β, X u ω⟫_ℝ| ^ (-6 : ℝ) :=
            Finset.single_le_sum (f := fun β ↦ |⟪β, X u ω⟫_ℝ| ^ (-6 : ℝ))
              (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hα
          have hc_nn : 0 ≤ kSup T k α ^ 2 * ‖α‖ ^ 4 :=
            mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) 4)
          calc ‖X s ω - X u ω‖ ^ 2 *
                (kSup T k α ^ 2 * ‖α‖ ^ 4 * (⟪α, X s ω⟫_ℝ ^ (-2 : ℝ) * ⟪α, X u ω⟫_ℝ ^ (-2 : ℝ)))
              = (kSup T k α ^ 2 * ‖α‖ ^ 4) *
                  (‖X s ω - X u ω‖ ^ 2 * ⟪α, X s ω⟫_ℝ ^ (-2 : ℝ) * ⟪α, X u ω⟫_ℝ ^ (-2 : ℝ)) := by
                    ring
            _ ≤ (kSup T k α ^ 2 * ‖α‖ ^ 4) *
                  ((1 / 3) * (‖X s ω - X u ω‖ ^ (6 : ℝ) / Δt ^ 2 +
                    Δt * |⟪α, X s ω⟫_ℝ| ^ (-6 : ℝ) + Δt * |⟪α, X u ω⟫_ℝ| ^ (-6 : ℝ))) := by
                  rw [← hp1, ← hp2, ← hp3]
                  exact mul_le_mul_of_nonneg_left ham hc_nn
            _ ≤ (kSup T k α ^ 2 * ‖α‖ ^ 4) *
                  ((1 / 3) * (‖X s ω - X u ω‖ ^ 6 / Δt ^ 2 +
                    Δt * (∑ β ∈ Rpos, |⟪β, X s ω⟫_ℝ| ^ (-6 : ℝ)) +
                    Δt * (∑ β ∈ Rpos, |⟪β, X u ω⟫_ℝ| ^ (-6 : ℝ)))) := by
                  rw [show (‖X s ω - X u ω‖ ^ (6 : ℝ)) = ‖X s ω - X u ω‖ ^ 6 from by
                    rw [← Real.rpow_natCast _ 6]; norm_num]
                  gcongr
        have hb1' : ‖fK Rpos k s (X s ω) - fK Rpos k tℓ (X tℓ ω)‖ ^ 2 ≤
            K_t * Δt * (∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ)) +
            K_s * ((1 / 3) * (‖X s ω - X tℓ ω‖ ^ 6 / Δt ^ 2 +
              Δt * (∑ β ∈ Rpos, |⟪β, X s ω⟫_ℝ| ^ (-6 : ℝ)) +
              Δt * (∑ β ∈ Rpos, |⟪β, X tℓ ω⟫_ℝ| ^ (-6 : ℝ)))) := by
          have ht1 : 2 * (Rpos.card : ℝ) * Ck ^ 2 * |(tℓ : ℝ) - (s : ℝ)| *
              ∑ α ∈ Rpos, ‖α‖ ^ 2 * ⟪α, X s ω⟫_ℝ ^ (-2 : ℝ) ≤
              K_t * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ) := by
            have hsum_nn : 0 ≤ ∑ α ∈ Rpos, ‖α‖ ^ 2 * ⟪α, X s ω⟫_ℝ ^ (-2 : ℝ) :=
              Finset.sum_nonneg fun α hα ↦ mul_nonneg (sq_nonneg _)
                (Real.rpow_nonneg ((mem_openWeylChamber_iff.mp (hW s hsT)) α hα).le _)
            calc 2 * (Rpos.card : ℝ) * Ck ^ 2 * |(tℓ : ℝ) - (s : ℝ)| *
                  ∑ α ∈ Rpos, ‖α‖ ^ 2 * ⟪α, X s ω⟫_ℝ ^ (-2 : ℝ)
                ≤ 2 * (Rpos.card : ℝ) * Ck ^ 2 * Δt *
                    ((∑ α ∈ Rpos, ‖α‖ ^ 2) * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hdt1 (by positivity)) hsum2_eq
                    hsum_nn (by positivity)
              _ = K_t * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ) := by dsimp only [K_t]; ring
          have hs1 := mul_le_mul_of_nonneg_left (hsp_u tℓ htℓ_T)
            (show 0 ≤ 2 * (Rpos.card : ℝ) by positivity)
          dsimp only [K_s] at *; linarith
        have hb2' : ‖fK Rpos k s (X s ω) - fK Rpos k tℓ1 (X tℓ1 ω)‖ ^ 2 ≤
            K_t * Δt * (∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ)) +
            K_s * ((1 / 3) * (‖X s ω - X tℓ1 ω‖ ^ 6 / Δt ^ 2 +
              Δt * (∑ β ∈ Rpos, |⟪β, X s ω⟫_ℝ| ^ (-6 : ℝ)) +
              Δt * (∑ β ∈ Rpos, |⟪β, X tℓ1 ω⟫_ℝ| ^ (-6 : ℝ)))) := by
          have ht2 : 2 * (Rpos.card : ℝ) * Ck ^ 2 * |(tℓ1 : ℝ) - (s : ℝ)| *
              ∑ α ∈ Rpos, ‖α‖ ^ 2 * ⟪α, X s ω⟫_ℝ ^ (-2 : ℝ) ≤
              K_t * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ) := by
            have hsum_nn : 0 ≤ ∑ α ∈ Rpos, ‖α‖ ^ 2 * ⟪α, X s ω⟫_ℝ ^ (-2 : ℝ) :=
              Finset.sum_nonneg fun α hα ↦ mul_nonneg (sq_nonneg _)
                (Real.rpow_nonneg ((mem_openWeylChamber_iff.mp (hW s hsT)) α hα).le _)
            calc 2 * (Rpos.card : ℝ) * Ck ^ 2 * |(tℓ1 : ℝ) - (s : ℝ)| *
                  ∑ α ∈ Rpos, ‖α‖ ^ 2 * ⟪α, X s ω⟫_ℝ ^ (-2 : ℝ)
                ≤ 2 * (Rpos.card : ℝ) * Ck ^ 2 * Δt *
                    ((∑ α ∈ Rpos, ‖α‖ ^ 2) * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hdt2 (by positivity)) hsum2_eq
                    hsum_nn (by positivity)
              _ = K_t * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ) := by dsimp only [K_t]; ring
          have hs2 := mul_le_mul_of_nonneg_left (hsp_u tℓ1 htℓ1_T)
            (show 0 ≤ 2 * (Rpos.card : ℝ) by positivity)
          dsimp only [K_s] at *; linarith
        have hcomb : 2 * (K_t * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ) +
              K_s * (1 / 3 * (‖X s ω - X tℓ ω‖ ^ 6 / Δt ^ 2 +
                Δt * ∑ β ∈ Rpos, |⟪β, X s ω⟫_ℝ| ^ (-6 : ℝ) +
                Δt * ∑ β ∈ Rpos, |⟪β, X tℓ ω⟫_ℝ| ^ (-6 : ℝ)))) +
            2 * (K_t * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ) +
              K_s * (1 / 3 * (‖X s ω - X tℓ1 ω‖ ^ 6 / Δt ^ 2 +
                Δt * ∑ β ∈ Rpos, |⟪β, X s ω⟫_ℝ| ^ (-6 : ℝ) +
                Δt * ∑ β ∈ Rpos, |⟪β, X tℓ1 ω⟫_ℝ| ^ (-6 : ℝ)))) ≤ 4 * D_dom s ω := by
          have hKs_term_nn : 0 ≤ K_s * (1 / 3 *
              ((‖X s ω - X tℓ ω‖ ^ 6 + ‖X s ω - X tℓ1 ω‖ ^ 6) / Δt ^ 2 +
                2 * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-6 : ℝ) +
                Δt * ∑ α ∈ Rpos, |⟪α, X tℓ ω⟫_ℝ| ^ (-6 : ℝ) +
                Δt * ∑ α ∈ Rpos, |⟪α, X tℓ1 ω⟫_ℝ| ^ (-6 : ℝ))) :=
            mul_nonneg hKs_nn (mul_nonneg (by positivity) (add_nonneg (add_nonneg (add_nonneg
              (by positivity) (mul_nonneg (by positivity)
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)))
              (mul_nonneg hΔt_pos.le
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)))
              (mul_nonneg hΔt_pos.le
                (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))))
          have heq2 : 2 * (K_t * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ) +
                K_s * (1 / 3 * (‖X s ω - X tℓ ω‖ ^ 6 / Δt ^ 2 +
                  Δt * ∑ β ∈ Rpos, |⟪β, X s ω⟫_ℝ| ^ (-6 : ℝ) +
                  Δt * ∑ β ∈ Rpos, |⟪β, X tℓ ω⟫_ℝ| ^ (-6 : ℝ)))) +
              2 * (K_t * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ) +
                K_s * (1 / 3 * (‖X s ω - X tℓ1 ω‖ ^ 6 / Δt ^ 2 +
                  Δt * ∑ β ∈ Rpos, |⟪β, X s ω⟫_ℝ| ^ (-6 : ℝ) +
                  Δt * ∑ β ∈ Rpos, |⟪β, X tℓ1 ω⟫_ℝ| ^ (-6 : ℝ)))) =
              4 * (K_t * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ)) +
              2 * (K_s * (1 / 3 * ((‖X s ω - X tℓ ω‖ ^ 6 + ‖X s ω - X tℓ1 ω‖ ^ 6) / Δt ^ 2 +
                2 * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-6 : ℝ) +
                Δt * ∑ α ∈ Rpos, |⟪α, X tℓ ω⟫_ℝ| ^ (-6 : ℝ) +
                Δt * ∑ α ∈ Rpos, |⟪α, X tℓ1 ω⟫_ℝ| ^ (-6 : ℝ)))) := by ring
          dsimp only [D_dom]
          linarith
        exact hsq_H.trans ((add_le_add (mul_le_mul_of_nonneg_left hb1' (by norm_num))
          (mul_le_mul_of_nonneg_left hb2' (by norm_num))).trans hcomb)
      have hH2_on : IntegrableOn (fun s ↦ ‖H s‖ ^ 2) (Set.Ioc tℓ tℓ1) nnvolume :=
        (hD_on.const_mul 4).mono' (hH_on.aestronglyMeasurable.norm.pow 2)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hH_pt s hs)
      have hcs := norm_setIntegral_Ioc_sq_le htℓ_le hH_on hH2_on
      rw [hlen] at hcs
      have hint_mono := setIntegral_mono_on hH2_on (hD_on.const_mul 4) measurableSet_Ioc hH_pt
      rw [integral_const_mul] at hint_mono
      rw [rg_def]
      calc ‖∫ s in Set.Ioc tℓ tℓ1, H s ∂nnvolume‖ ^ 2
          ≤ Δt * ∫ s in Set.Ioc tℓ tℓ1, ‖H s‖ ^ 2 ∂nnvolume := hcs
        _ ≤ Δt * (4 * ∫ s in Set.Ioc tℓ tℓ1, D_dom s ω ∂nnvolume) :=
            mul_le_mul_of_nonneg_left hint_mono hΔt_pos.le
        _ = 4 * Δt * ∫ s in Set.Ioc tℓ tℓ1, D_dom s ω ∂nnvolume := by ring
    have hrg_meas : AEStronglyMeasurable (fun ω ↦ ‖rg T (fK Rpos k) X n θ ℓ ω‖ ^ 2) P := by
      have hf_prod : StronglyMeasurable
          (fun p : ℝ≥0 × Ω ↦ fK Rpos k p.1 (X p.1 p.2) -
            θ • fK Rpos k tℓ (X tℓ p.2) - (1 - θ) • fK Rpos k tℓ1 (X tℓ1 p.2)) := by
        have hm1 : Measurable (fun p : ℝ≥0 × Ω ↦ fK Rpos k p.1 (X p.1 p.2)) := by
          simp_rw [fK_def]
          refine Finset.measurable_sum Rpos fun α hα ↦ ?_
          have hk_m : Measurable (fun p : ℝ≥0 × Ω ↦ k p.1 α) :=
            (hA.k_meas α hα).comp measurable_fst
          have hin_m : Measurable (fun p : ℝ≥0 × Ω ↦ ⟪α, X p.1 p.2⟫_ℝ) :=
            (continuous_const.inner continuous_id).measurable.comp hX_meas
          exact (hk_m.div hin_m).smul measurable_const
        have hm2 : Measurable (fun p : ℝ≥0 × Ω ↦ θ • fK Rpos k tℓ (X tℓ p.2)) := by
          simp_rw [fK_def]
          refine (Finset.measurable_sum Rpos fun α _ ↦ ?_).const_smul θ
          have hin_m : Measurable (fun p : ℝ≥0 × Ω ↦ ⟪α, X tℓ p.2⟫_ℝ) :=
            (continuous_const.inner continuous_id).measurable.comp
              ((hX_slice_meas tℓ).comp measurable_snd)
          exact (measurable_const.div hin_m).smul measurable_const
        have hm3 : Measurable (fun p : ℝ≥0 × Ω ↦ (1 - θ) • fK Rpos k tℓ1 (X tℓ1 p.2)) := by
          simp_rw [fK_def]
          refine (Finset.measurable_sum Rpos fun α _ ↦ ?_).const_smul (1 - θ)
          have hin_m : Measurable (fun p : ℝ≥0 × Ω ↦ ⟪α, X tℓ1 p.2⟫_ℝ) :=
            (continuous_const.inner continuous_id).measurable.comp
              ((hX_slice_meas tℓ1).comp measurable_snd)
          exact (measurable_const.div hin_m).smul measurable_const
        exact ((hm1.sub hm2).sub hm3).stronglyMeasurable
      have hint_sm : StronglyMeasurable
          (fun ω ↦ ∫ s in Set.Ioc tℓ tℓ1, (fK Rpos k s (X s ω) -
            θ • fK Rpos k tℓ (X tℓ ω) - (1 - θ) • fK Rpos k tℓ1 (X tℓ1 ω)) ∂nnvolume) :=
        hf_prod.integral_prod_left'
      have hint_eq : (fun ω ↦ ‖rg T (fK Rpos k) X n θ ℓ ω‖ ^ 2) =
          (fun ω ↦ ‖∫ s in Set.Ioc tℓ tℓ1, (fK Rpos k s (X s ω) -
            θ • fK Rpos k tℓ (X tℓ ω) - (1 - θ) • fK Rpos k tℓ1 (X tℓ1 ω)) ∂nnvolume‖ ^ 2) := by
        funext ω; rw [rg_def]
      rw [hint_eq]
      exact (hint_sm.norm.pow 2).aestronglyMeasurable
    have hrg_int : Integrable (fun ω ↦ ‖rg T (fK Rpos k) X n θ ℓ ω‖ ^ 2) P :=
      (hID_int.const_mul (4 * Δt)).mono' hrg_meas (hrg_pw.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
    refine ⟨hrg_int, ?_⟩
    have hmono1 := integral_mono_ae hrg_int (hID_int.const_mul (4 * Δt)) hrg_pw
    have hswap : ∫ ω, (∫ s in Set.Ioc tℓ tℓ1, D_dom s ω ∂nnvolume) ∂P =
        ∫ s in Set.Ioc tℓ tℓ1, (∫ ω, D_dom s ω ∂P) ∂nnvolume :=
      (integral_integral_swap hD_prod_int).symm
    rw [integral_const_mul, hswap] at hmono1
    have hslice_bd : ∀ s ∈ Set.Ioc tℓ tℓ1, ∫ ω, D_dom s ω ∂P ≤ C_slice * Δt := by
      intro s hs
      have hsT : s ≤ T := hs.2.trans htℓ1_T
      have hneg2_s (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) :
          Integrable (fun ω ↦ |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ)) P ∧
            ∫ ω, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ) ∂P ≤ C_neg2 := by
        obtain ⟨hi, hb⟩ := hneg2 α hα s hsT
        have hae : (fun ω ↦ |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ)) =ᵐ[P] fun ω ↦ ⟪α, X s ω⟫_ℝ ^ (-2 : ℝ) :=
          ((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).1.mono fun ω hW ↦ by
            dsimp only
            rw [abs_of_pos ((mem_openWeylChamber_iff.mp (hW s hsT)) α hα)]
        exact ⟨hi.congr hae.symm, (integral_congr_ae hae).trans_le hb⟩
      have hneg6_u (u : ℝ≥0) (huT : u ≤ T) (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) :
          Integrable (fun ω ↦ |⟪α, X u ω⟫_ℝ| ^ (-6 : ℝ)) P ∧
            ∫ ω, |⟪α, X u ω⟫_ℝ| ^ (-6 : ℝ) ∂P ≤ C_neg6 := by
        obtain ⟨hi, hb⟩ := hneg6 α hα u huT
        have hae : (fun ω ↦ |⟪α, X u ω⟫_ℝ| ^ (-6 : ℝ)) =ᵐ[P] fun ω ↦ ⟪α, X u ω⟫_ℝ ^ (-6 : ℝ) :=
          ((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).1.mono fun ω hW ↦ by
            dsimp only
            rw [abs_of_pos ((mem_openWeylChamber_iff.mp (hW u huT)) α hα)]
        exact ⟨hi.congr hae.symm, (integral_congr_ae hae).trans_le hb⟩
      have hkol6_u (u : ℝ≥0) (huT : u ≤ T) (hdu : |(u : ℝ) - (s : ℝ)| ≤ Δt) :
          Integrable (fun ω ↦ ‖X s ω - X u ω‖ ^ (6 : ℝ)) P ∧
            ∫ ω, ‖X s ω - X u ω‖ ^ (6 : ℝ) ∂P ≤ C_kol6 * Δt ^ 3 := by
        obtain ⟨hi, hb⟩ := hkol6 s hsT u huT
        have hi' : Integrable (fun ω ↦ ‖X s ω - X u ω‖ ^ (6 : ℝ)) P := by
          simpa only [norm_sub_rev (X s _) (X u _)] using hi
        have hb' : ∫ ω, ‖X s ω - X u ω‖ ^ (6 : ℝ) ∂P ≤
          C_kol6 * |(u : ℝ) - (s : ℝ)| ^ ((6 : ℝ) / 2) := by
          simpa only [norm_sub_rev (X s _) (X u _)] using hb
        refine ⟨hi', hb'.trans ?_⟩
        have hrpow : |(u : ℝ) - (s : ℝ)| ^ ((6 : ℝ) / 2) ≤ Δt ^ 3 := by
          rw [show (6 : ℝ) / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]
          exact pow_le_pow_left₀ (abs_nonneg _) hdu 3
        exact mul_le_mul_of_nonneg_left hrpow hCkol6_pos.le
      have hdt1 : |(tℓ : ℝ) - (s : ℝ)| ≤ Δt := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.1.le))]
        linarith [(show (s : ℝ) ≤ (tℓ1 : ℝ) from hs.2)]
      have hdt2 : |(tℓ1 : ℝ) - (s : ℝ)| ≤ Δt := by
        rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs.2))]
        linarith [(show (tℓ : ℝ) ≤ (s : ℝ) from hs.1.le)]
      have hsum_neg2 : ∫ ω, ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ) ∂P ≤
        (Rpos.card : ℝ) * C_neg2 := by
        rw [integral_finsetSum Rpos fun α hα ↦ (hneg2_s α hα).1]
        exact (Finset.sum_le_sum fun α hα ↦ (hneg2_s α hα).2).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      have hsum_neg6_s : ∫ ω, ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-6 : ℝ) ∂P ≤
        (Rpos.card : ℝ) * C_neg6 := by
        rw [integral_finsetSum Rpos fun α hα ↦ (hneg6_u s hsT α hα).1]
        exact (Finset.sum_le_sum fun α hα ↦ (hneg6_u s hsT α hα).2).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      have hsum_neg6_tℓ : ∫ ω, ∑ α ∈ Rpos, |⟪α, X tℓ ω⟫_ℝ| ^ (-6 : ℝ) ∂P ≤
          (Rpos.card : ℝ) * C_neg6 := by
        rw [integral_finsetSum Rpos fun α hα ↦ (hneg6_u tℓ htℓ_T α hα).1]
        exact (Finset.sum_le_sum fun α hα ↦ (hneg6_u tℓ htℓ_T α hα).2).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      have hsum_neg6_tℓ1 : ∫ ω, ∑ α ∈ Rpos, |⟪α, X tℓ1 ω⟫_ℝ| ^ (-6 : ℝ) ∂P ≤
          (Rpos.card : ℝ) * C_neg6 := by
        rw [integral_finsetSum Rpos fun α hα ↦ (hneg6_u tℓ1 htℓ1_T α hα).1]
        exact (Finset.sum_le_sum fun α hα ↦ (hneg6_u tℓ1 htℓ1_T α hα).2).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul])
      have hi_neg2 : Integrable (fun ω ↦ ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ)) P :=
        integrable_finsetSum Rpos fun α hα ↦ (hneg2_s α hα).1
      have hi_k1 : Integrable (fun ω ↦ ‖X s ω - X tℓ ω‖ ^ 6) P :=
        (hkol6_u tℓ htℓ_T hdt1).1.congr (.of_forall fun ω ↦ by simp)
      have hi_k2 : Integrable (fun ω ↦ ‖X s ω - X tℓ1 ω‖ ^ 6) P :=
        (hkol6_u tℓ1 htℓ1_T hdt2).1.congr (.of_forall fun ω ↦ by simp)
      have hi_kol : Integrable (fun ω ↦ ‖X s ω - X tℓ ω‖ ^ 6 + ‖X s ω - X tℓ1 ω‖ ^ 6) P :=
        hi_k1.add hi_k2
      have hi_neg6_s : Integrable (fun ω ↦ ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-6 : ℝ)) P :=
        integrable_finsetSum Rpos fun α hα ↦ (hneg6_u s hsT α hα).1
      have hi_neg6_tℓ : Integrable (fun ω ↦ ∑ α ∈ Rpos, |⟪α, X tℓ ω⟫_ℝ| ^ (-6 : ℝ)) P :=
        integrable_finsetSum Rpos fun α hα ↦ (hneg6_u tℓ htℓ_T α hα).1
      have hi_neg6_tℓ1 : Integrable (fun ω ↦ ∑ α ∈ Rpos, |⟪α, X tℓ1 ω⟫_ℝ| ^ (-6 : ℝ)) P :=
        integrable_finsetSum Rpos fun α hα ↦ (hneg6_u tℓ1 htℓ1_T α hα).1
      have hi_kd : Integrable (fun ω ↦ (‖X s ω - X tℓ ω‖ ^ 6 + ‖X s ω - X tℓ1 ω‖ ^ 6) / Δt ^ 2)
          P := hi_kol.div_const _
      have hi_1 : Integrable (fun ω ↦
          (‖X s ω - X tℓ ω‖ ^ 6 + ‖X s ω - X tℓ1 ω‖ ^ 6) / Δt ^ 2 +
            2 * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-6 : ℝ)) P :=
        hi_kd.add (hi_neg6_s.const_mul _)
      have hi_2 : Integrable (fun ω ↦
          ((‖X s ω - X tℓ ω‖ ^ 6 + ‖X s ω - X tℓ1 ω‖ ^ 6) / Δt ^ 2 +
            2 * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-6 : ℝ)) +
            Δt * ∑ α ∈ Rpos, |⟪α, X tℓ ω⟫_ℝ| ^ (-6 : ℝ)) P :=
        hi_1.add (hi_neg6_tℓ.const_mul _)
      have hi_3 : Integrable (fun ω ↦
          (((‖X s ω - X tℓ ω‖ ^ 6 + ‖X s ω - X tℓ1 ω‖ ^ 6) / Δt ^ 2 +
            2 * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-6 : ℝ)) +
            Δt * ∑ α ∈ Rpos, |⟪α, X tℓ ω⟫_ℝ| ^ (-6 : ℝ)) +
            Δt * ∑ α ∈ Rpos, |⟪α, X tℓ1 ω⟫_ℝ| ^ (-6 : ℝ)) P :=
        hi_2.add (hi_neg6_tℓ1.const_mul _)
      have h_eq : (fun ω ↦ D_dom s ω) = fun ω ↦
          (K_t * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-2 : ℝ)) +
          (K_s * ((1 / 3) *
            (((‖X s ω - X tℓ ω‖ ^ 6 + ‖X s ω - X tℓ1 ω‖ ^ 6) / Δt ^ 2 +
              2 * Δt * ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-6 : ℝ)) +
              Δt * ∑ α ∈ Rpos, |⟪α, X tℓ ω⟫_ℝ| ^ (-6 : ℝ) +
              Δt * ∑ α ∈ Rpos, |⟪α, X tℓ1 ω⟫_ℝ| ^ (-6 : ℝ)))) := rfl
      have hkol_div : ((∫ ω, ‖X s ω - X tℓ ω‖ ^ 6 ∂P) +
          ∫ ω, ‖X s ω - X tℓ1 ω‖ ^ 6 ∂P) / Δt ^ 2 ≤ 2 * C_kol6 * Δt := by
        have h1 : ∫ ω, ‖X s ω - X tℓ ω‖ ^ 6 ∂P ≤ C_kol6 * Δt ^ 3 := by
          simpa only [← Real.rpow_ofNat] using (hkol6_u tℓ htℓ_T hdt1).2
        have h2 : ∫ ω, ‖X s ω - X tℓ1 ω‖ ^ 6 ∂P ≤ C_kol6 * Δt ^ 3 := by
          simpa only [← Real.rpow_ofNat] using (hkol6_u tℓ1 htℓ1_T hdt2).2
        have hsum_k : (∫ ω, ‖X s ω - X tℓ ω‖ ^ 6 ∂P) +
            ∫ ω, ‖X s ω - X tℓ1 ω‖ ^ 6 ∂P ≤ 2 * C_kol6 * Δt ^ 3 := by linarith
        calc ((∫ ω, ‖X s ω - X tℓ ω‖ ^ 6 ∂P) +
              ∫ ω, ‖X s ω - X tℓ1 ω‖ ^ 6 ∂P) / Δt ^ 2
            ≤ (2 * C_kol6 * Δt ^ 3) / Δt ^ 2 :=
              div_le_div_of_nonneg_right hsum_k (sq_nonneg Δt)
          _ = 2 * C_kol6 * Δt := by field_simp [hΔt_pos.ne']
      rw [h_eq, integral_add (hi_neg2.const_mul _) ((hi_3.const_mul _).const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_add hi_2 (hi_neg6_tℓ1.const_mul _),
        integral_add hi_1 (hi_neg6_tℓ.const_mul _),
        integral_add hi_kd (hi_neg6_s.const_mul _),
        integral_div, integral_add hi_k1 hi_k2,
        integral_const_mul, integral_const_mul, integral_const_mul]
      have h1_le := mul_le_mul_of_nonneg_left hsum_neg2 (mul_nonneg hKt_nn hΔt_pos.le)
      have h2_le := mul_le_mul_of_nonneg_left hsum_neg6_s (mul_nonneg two_pos.le hΔt_pos.le)
      have h3_le := mul_le_mul_of_nonneg_left hsum_neg6_tℓ hΔt_pos.le
      have h4_le := mul_le_mul_of_nonneg_left hsum_neg6_tℓ1 hΔt_pos.le
      have hinner : ((∫ ω, ‖X s ω - X tℓ ω‖ ^ 6 ∂P) +
            ∫ ω, ‖X s ω - X tℓ1 ω‖ ^ 6 ∂P) / Δt ^ 2 +
          2 * Δt * ∫ ω, ∑ α ∈ Rpos, |⟪α, X s ω⟫_ℝ| ^ (-6 : ℝ) ∂P +
          Δt * ∫ ω, ∑ α ∈ Rpos, |⟪α, X tℓ ω⟫_ℝ| ^ (-6 : ℝ) ∂P +
          Δt * ∫ ω, ∑ α ∈ Rpos, |⟪α, X tℓ1 ω⟫_ℝ| ^ (-6 : ℝ) ∂P ≤
          (2 * C_kol6 + 4 * ((Rpos.card : ℝ) * C_neg6)) * Δt := by linarith
      have hks_le := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ 1 / 3)) hKs_nn
      dsimp only [C_slice]; linarith
    have hint_s : ∫ s in Set.Ioc tℓ tℓ1, (∫ ω, D_dom s ω ∂P) ∂nnvolume ≤ C_slice * Δt ^ 2 := by
      refine (setIntegral_mono_on hD_prod_int.integral_prod_left
        (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
        measurableSet_Ioc hslice_bd).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
        NNReal.coe_sub htℓ_le, hlen]
      ring
    have h4_le := mul_le_mul_of_nonneg_left hint_s
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hΔt_pos.le)
    have hpow3 : 4 * Δt * (C_slice * Δt ^ 2) ≤ C * Δt ^ 3 := by
      have hC_ge : 4 * C_slice ≤ C := by dsimp only [C]; linarith only []
      calc 4 * Δt * (C_slice * Δt ^ 2)
          = (4 * C_slice) * Δt ^ 3 := by ring
        _ ≤ C * Δt ^ 3 := mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hΔt_pos.le 3)
    exact hmono1.trans (h4_le.trans hpow3)

/-! ### Section 3: Lemma 4.3 (`Lem_app_X`, Eq. (16) $L^p$ Approximation Error) -/

/-- Lemma 4.3 (`Lem_app_X`, lines 2195–2212 of `main.tex`), parameterized by the
$L^{2p}$ negative-moment bound of Theorem `Thm_negative`: for any $p \in [2, p_*/2)$, there exists
$C_p > 0$ such that for all $\varepsilon > 0$,
$\mathbb{E}[\sup_{0 \le t \le T} |X(t) - X_\varepsilon(t)|^p]^{1/p} \le C_p \varepsilon$. -/
theorem lemma_Lem_app_X_of_bounds
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hA : Assump1 Rpos T b σ k)
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    {p : ℝ} (hp2 : 2 ≤ p)
    (hneg2p_ex : ∃ C ≥ 0, ∀ α ∈ Rpos, ∀ t ≤ T,
      Integrable (fun ω ↦ ⟪α, X t ω⟫_ℝ ^ (-(2 * p))) P ∧
        ∫ ω, ⟪α, X t ω⟫_ℝ ^ (-(2 * p)) ∂P ≤ C) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {Xε : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)},
      IsTruncatedRadialDunklSolution hB Rpos T b σ k ε ξ Xε →
        Integrable (fun ω ↦ sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) ^ p) P ∧
          (∫ ω, sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) ^ p ∂P) ^ (1 / p) ≤ C * ε := by
  classical
  have := hB.isProbabilityMeasure
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_two hp2
  rcases hA.b_lip with ⟨Lb, hLb_nn, hLb⟩
  rcases hA.sigma_lip with ⟨Lσ, hLσ_nn, hLσ⟩
  obtain ⟨C_neg, hCneg_nn, hneg⟩ := hneg2p_ex
  let L : ℝ := max Lb Lσ
  have hL_nn : 0 ≤ L := le_max_of_le_left hLb_nn
  obtain ⟨C_pert, hCpert_nn, hpert⟩ :=
    integral_sSup_norm_sub_rpow_le_of_oneSidedLipschitz T hp2 hL_nn
  let K_sum : ℝ := (Rpos.card : ℝ) ^ p * ∑ α ∈ Rpos, (kSup T k α * ‖α‖) ^ p
  have hKsum_nn : 0 ≤ K_sum := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun α _ ↦ Real.rpow_nonneg
      (mul_nonneg (kSup_nonneg T k α) (norm_nonneg α)) p)
  let C : ℝ := (C_pert * (K_sum * ((T : ℝ) * C_neg)) + 1) ^ (1 / p)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C, hC_pos, fun {ε} hε {Xε} hXε ↦ ?_⟩
  have hX_sde := ((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).2
  have hXε_sde := (isTruncatedRadialDunklSolution_iff hB Rpos T b σ k ε ξ Xε).mp hXε
  have hX_meas : Measurable (Function.uncurry X) := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact hX_sde.isStronglyPredictable.measurable.mono (ℱ.predictable_le_prod) le_rfl
  have hfinT : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  let D_app (s : ℝ≥0) (ω : Ω) : ℝ :=
    ∑ α ∈ Rpos, (kSup T k α * ‖α‖) ^ p * |⟪α, X s ω⟫_ℝ| ^ (-(2 * p))
  have hD_prod_int : Integrable (Function.uncurry D_app)
      ((nnvolume.restrict (Set.Ioc 0 T)).prod P) := by
    refine integrable_finsetSum Rpos fun α hα ↦ ?_
    have hm : Measurable (fun p' : ℝ≥0 × Ω ↦ |⟪α, X p'.1 p'.2⟫_ℝ| ^ (-(2 * p))) :=
      ((continuous_abs.measurable.comp
        ((continuous_const.inner continuous_id).measurable.comp hX_meas))).pow_const (-(2 * p))
    refine (Integrable.const_mul ⟨hm.aestronglyMeasurable, ?_⟩ ((kSup T k α * ‖α‖) ^ p))
    rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
    have hslice : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T,
        ∫⁻ ω, ‖|⟪α, X s ω⟫_ℝ| ^ (-(2 * p))‖ₑ ∂P ≤ ENNReal.ofReal C_neg := by
      intro s hs
      obtain ⟨hint, hbd⟩ := hneg α hα s hs.2
      have hae : (fun ω ↦ ‖|⟪α, X s ω⟫_ℝ| ^ (-(2 * p))‖ₑ) =ᵐ[P]
          fun ω ↦ ENNReal.ofReal (⟪α, X s ω⟫_ℝ ^ (-(2 * p))) := by
        filter_upwards [((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).1] with ω hW
        have hpos_in : 0 < ⟪α, X s ω⟫_ℝ := (mem_openWeylChamber_iff.mp (hW s hs.2)) α hα
        rw [abs_of_pos hpos_in, Real.eNorm_eq_ofReal (Real.rpow_nonneg hpos_in.le _)]
      rw [lintegral_congr_ae hae,
        ← ofReal_integral_eq_lintegral_ofReal hint
          (((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).1.mono fun ω hW ↦
            Real.rpow_nonneg ((mem_openWeylChamber_iff.mp (hW s hs.2)) α hα).le _)]
      exact ENNReal.ofReal_le_ofReal hbd
    calc ∫⁻ s, ∫⁻ ω, ‖|⟪α, X s ω⟫_ℝ| ^ (-(2 * p))‖ₑ ∂P ∂(nnvolume.restrict (Set.Ioc 0 T))
        ≤ ∫⁻ _s, ENNReal.ofReal C_neg ∂(nnvolume.restrict (Set.Ioc 0 T)) :=
          setLIntegral_mono' measurableSet_Ioc hslice
      _ = ENNReal.ofReal C_neg * (nnvolume.restrict (Set.Ioc 0 T)) Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hID_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, D_app s ω ∂nnvolume) P :=
    hD_prod_int.integral_prod_right
  have hdiff_pt : ∀ᵐ ω ∂P, ∀ s ∈ Set.Ioc (0 : ℝ≥0) T,
      ‖(b s (X s ω) + fK Rpos k s (X s ω)) - (b s (X s ω) + fKEps Rpos k ε s (X s ω))‖ ^ p ≤
        ε ^ p * (Rpos.card : ℝ) ^ p * D_app s ω := by
    filter_upwards [((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).1] with ω hW s hs
    have hsub : (b s (X s ω) + fK Rpos k s (X s ω)) - (b s (X s ω) + fKEps Rpos k ε s (X s ω)) =
        fK Rpos k s (X s ω) - fKEps Rpos k ε s (X s ω) := by abel
    rw [hsub]
    have h1 := norm_fK_sub_fKEps_le hA hε hs.2 (hW s hs.2)
    have hsum_nn : 0 ≤ ∑ α ∈ Rpos, kSup T k α * ‖α‖ / ⟪α, X s ω⟫_ℝ ^ 2 :=
      Finset.sum_nonneg fun α _ ↦ div_nonneg
        (mul_nonneg (kSup_nonneg T k α) (norm_nonneg α)) (sq_nonneg _)
    have hpow1 : ‖fK Rpos k s (X s ω) - fKEps Rpos k ε s (X s ω)‖ ^ p ≤
        ε ^ p * (∑ α ∈ Rpos, kSup T k α * ‖α‖ / ⟪α, X s ω⟫_ℝ ^ 2) ^ p := by
      rw [← Real.mul_rpow hε.le hsum_nn]
      exact Real.rpow_le_rpow (norm_nonneg _) h1 hp_pos.le
    rcases Rpos.eq_empty_or_nonempty with rfl | hne
    · simp only [Finset.sum_empty, Real.zero_rpow hp_pos.ne', mul_zero] at hpow1
      simp only [Finset.card_empty, CharP.cast_eq_zero, Real.zero_rpow hp_pos.ne', D_app,
        Finset.sum_empty, mul_zero]
      exact hpow1
    · obtain ⟨α₀, hα₀, hmax⟩ := Finset.exists_max_image Rpos
        (fun α ↦ kSup T k α * ‖α‖ / ⟪α, X s ω⟫_ℝ ^ 2) hne
      have hsum_le : (∑ α ∈ Rpos, kSup T k α * ‖α‖ / ⟪α, X s ω⟫_ℝ ^ 2) ^ p ≤
          (Rpos.card : ℝ) ^ p * D_app s ω := by
        have hterm (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) :
            (kSup T k α * ‖α‖ / ⟪α, X s ω⟫_ℝ ^ 2) ^ p =
              (kSup T k α * ‖α‖) ^ p * |⟪α, X s ω⟫_ℝ| ^ (-(2 * p)) := by
          have hax : 0 < ⟪α, X s ω⟫_ℝ := (mem_openWeylChamber_iff.mp (hW s hs.2)) α hα
          rw [abs_of_pos hax, div_eq_mul_inv,
            Real.mul_rpow (mul_nonneg (kSup_nonneg T k α) (norm_nonneg α)) (by positivity)]
          congr 1
          have hinv : (⟪α, X s ω⟫_ℝ ^ 2)⁻¹ = ⟪α, X s ω⟫_ℝ ^ (-2 : ℝ) := by
            rw [← Real.rpow_natCast ⟪α, X s ω⟫_ℝ 2, ← Real.rpow_neg hax.le]; norm_num
          rw [hinv, ← Real.rpow_mul hax.le]
          congr 1; ring
        have h0_nn : 0 ≤ kSup T k α₀ * ‖α₀‖ / ⟪α₀, X s ω⟫_ℝ ^ 2 :=
          div_nonneg (mul_nonneg (kSup_nonneg T k α₀) (norm_nonneg α₀)) (sq_nonneg _)
        calc (∑ α ∈ Rpos, kSup T k α * ‖α‖ / ⟪α, X s ω⟫_ℝ ^ 2) ^ p
            ≤ ((Rpos.card : ℝ) * (kSup T k α₀ * ‖α₀‖ / ⟪α₀, X s ω⟫_ℝ ^ 2)) ^ p :=
              Real.rpow_le_rpow hsum_nn
                ((Finset.sum_le_sum fun α hα ↦ hmax α hα).trans_eq
                  (by simp [Finset.sum_const, nsmul_eq_mul])) hp_pos.le
          _ = (Rpos.card : ℝ) ^ p * (kSup T k α₀ * ‖α₀‖ / ⟪α₀, X s ω⟫_ℝ ^ 2) ^ p :=
              Real.mul_rpow (Nat.cast_nonneg _) h0_nn
          _ ≤ (Rpos.card : ℝ) ^ p * D_app s ω := by
              rw [hterm α₀ hα₀]
              exact mul_le_mul_of_nonneg_left
                (Finset.single_le_sum
                  (f := fun α ↦ (kSup T k α * ‖α‖) ^ p * |⟪α, X s ω⟫_ℝ| ^ (-(2 * p)))
                  (fun α _ ↦ mul_nonneg
                    (Real.rpow_nonneg (mul_nonneg (kSup_nonneg T k α) (norm_nonneg α)) p)
                    (Real.rpow_nonneg (abs_nonneg _) _)) hα₀) (by positivity)
      calc ‖fK Rpos k s (X s ω) - fKEps Rpos k ε s (X s ω)‖ ^ p
          ≤ ε ^ p * (∑ α ∈ Rpos, kSup T k α * ‖α‖ / ⟪α, X s ω⟫_ℝ ^ 2) ^ p := hpow1
        _ ≤ ε ^ p * ((Rpos.card : ℝ) ^ p * D_app s ω) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ε ^ p * (Rpos.card : ℝ) ^ p * D_app s ω := by ring
  have hdiff_meas : Measurable (fun p' : ℝ≥0 × Ω ↦
      ‖(b p'.1 (X p'.1 p'.2) + fK Rpos k p'.1 (X p'.1 p'.2)) -
        (b p'.1 (X p'.1 p'.2) + fKEps Rpos k ε p'.1 (X p'.1 p'.2))‖ ^ p) := by
    have hfK_m : Measurable (fun p' : ℝ≥0 × Ω ↦ fK Rpos k p'.1 (X p'.1 p'.2)) := by
      simp_rw [fK_def]
      refine Finset.measurable_sum Rpos fun α hα ↦ ?_
      have hk_m : Measurable (fun p' : ℝ≥0 × Ω ↦ k p'.1 α) :=
        (hA.k_meas α hα).comp measurable_fst
      have hin_m : Measurable (fun p' : ℝ≥0 × Ω ↦ ⟪α, X p'.1 p'.2⟫_ℝ) :=
        (continuous_const.inner continuous_id).measurable.comp hX_meas
      exact (hk_m.div hin_m).smul measurable_const
    have hfKEps_m : Measurable (fun p' : ℝ≥0 × Ω ↦ fKEps Rpos k ε p'.1 (X p'.1 p'.2)) :=
      (measurable_fKEps hA.k_meas ε).comp (measurable_fst.prodMk hX_meas)
    have hb_m : Measurable (fun p' : ℝ≥0 × Ω ↦ b p'.1 (X p'.1 p'.2)) :=
      hA.b_meas.comp (measurable_fst.prodMk hX_meas)
    exact ((((hb_m.add hfK_m).sub (hb_m.add hfKEps_m)).norm).pow_const p)
  have hdiff_ae_int : ∀ᵐ ω ∂P, IntegrableOn
      (fun s ↦ ‖(b s (X s ω) + fK Rpos k s (X s ω)) -
        (b s (X s ω) + fKEps Rpos k ε s (X s ω))‖ ^ p)
      (Set.Ioc 0 T) nnvolume := by
    filter_upwards [hdiff_pt, hD_prod_int.prod_left_ae] with ω hpt hD_s
    refine (hD_s.const_mul (ε ^ p * (Rpos.card : ℝ) ^ p)).mono'
      ((hdiff_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hpt s hs
  have hdiff_outer_int : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T,
      ‖(b s (X s ω) + fK Rpos k s (X s ω)) -
        (b s (X s ω) + fKEps Rpos k ε s (X s ω))‖ ^ p ∂nnvolume) P := by
    refine (hID_int.const_mul (ε ^ p * (Rpos.card : ℝ) ^ p)).mono'
      (hdiff_meas.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable) ?_
    filter_upwards [hdiff_pt, hD_prod_int.prod_left_ae] with ω hpt hD_s
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _), ← integral_const_mul]
    exact setIntegral_mono_on
      ((hD_s.const_mul (ε ^ p * (Rpos.card : ℝ) ^ p)).mono'
        ((hdiff_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt s hs))
      (hD_s.const_mul _) measurableSet_Ioc hpt
  obtain ⟨hsup_int, hsup_bd⟩ := hpert hB hc hX_sde hXε_sde
    (fun s hs x y ↦ by
      rw [show (b s x + fKEps Rpos k ε s x) - (b s y + fKEps Rpos k ε s y) =
          (b s x - b s y) + (fKEps Rpos k ε s x - fKEps Rpos k ε s y) by abel, inner_add_right]
      have h1 : ⟪x - y, b s x - b s y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 := by
        calc ⟪x - y, b s x - b s y⟫_ℝ
            ≤ ‖x - y‖ * ‖b s x - b s y‖ := real_inner_le_norm _ _
          _ ≤ ‖x - y‖ * (Lb * ‖x - y‖) := mul_le_mul_of_nonneg_left (hLb s hs x y) (norm_nonneg _)
          _ ≤ ‖x - y‖ * (L * ‖x - y‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
                (norm_nonneg _)
          _ = L * ‖x - y‖ ^ 2 := by ring
      linarith [inner_sub_fKEps_nonpos hA hε hs x y])
    (fun s hs x y ↦ by
      rw [clipTime_of_le hs, clipTime_of_le hs]
      exact (hLσ s hs x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
    hdiff_ae_int hdiff_outer_int
  have hID_bd : ∫ ω, (∫ s in Set.Ioc 0 T, D_app s ω ∂nnvolume) ∂P ≤
      (T : ℝ) * (C_neg * ∑ α ∈ Rpos, (kSup T k α * ‖α‖) ^ p) := by
    have hswap : ∫ ω, (∫ s in Set.Ioc 0 T, D_app s ω ∂nnvolume) ∂P =
        ∫ s in Set.Ioc 0 T, (∫ ω, D_app s ω ∂P) ∂nnvolume :=
      (integral_integral_swap hD_prod_int).symm
    rw [hswap]
    have hs_bd : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T,
        ∫ ω, D_app s ω ∂P ≤ C_neg * ∑ α ∈ Rpos, (kSup T k α * ‖α‖) ^ p := by
      intro s hs
      have hint_α (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) :
          Integrable (fun ω ↦ (kSup T k α * ‖α‖) ^ p * |⟪α, X s ω⟫_ℝ| ^ (-(2 * p))) P ∧
            ∫ ω, (kSup T k α * ‖α‖) ^ p * |⟪α, X s ω⟫_ℝ| ^ (-(2 * p)) ∂P ≤
              C_neg * (kSup T k α * ‖α‖) ^ p := by
        obtain ⟨hi, hb⟩ := hneg α hα s hs.2
        have hae : (fun ω ↦ |⟪α, X s ω⟫_ℝ| ^ (-(2 * p))) =ᵐ[P]
            fun ω ↦ ⟪α, X s ω⟫_ℝ ^ (-(2 * p)) :=
          ((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).1.mono fun ω hW ↦ by
            dsimp only
            rw [abs_of_pos ((mem_openWeylChamber_iff.mp (hW s hs.2)) α hα)]
        refine ⟨(hi.congr hae.symm).const_mul _, ?_⟩
        rw [integral_const_mul, integral_congr_ae hae, mul_comm C_neg]
        exact mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg
          (mul_nonneg (kSup_nonneg T k α) (norm_nonneg α)) p)
      rw [integral_finsetSum Rpos fun α hα ↦ (hint_α α hα).1, Finset.mul_sum]
      exact Finset.sum_le_sum fun α hα ↦ (hint_α α hα).2
    refine (setIntegral_mono_on hD_prod_int.integral_prod_left
      (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
      measurableSet_Ioc hs_bd).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal,
      tsub_zero]
  have houter_bd : ∫ ω, (∫ s in Set.Ioc 0 T,
      ‖(b s (X s ω) + fK Rpos k s (X s ω)) -
        (b s (X s ω) + fKEps Rpos k ε s (X s ω))‖ ^ p ∂nnvolume) ∂P ≤
      (K_sum * ((T : ℝ) * C_neg)) * ε ^ p := by
    have hmono := integral_mono_ae hdiff_outer_int
      (hID_int.const_mul (ε ^ p * (Rpos.card : ℝ) ^ p))
      (by filter_upwards [hdiff_pt, hD_prod_int.prod_left_ae] with ω hpt hD_s
          rw [← integral_const_mul]
          exact setIntegral_mono_on
            ((hD_s.const_mul (ε ^ p * (Rpos.card : ℝ) ^ p)).mono'
              ((hdiff_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
              ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
                rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hpt s hs))
            (hD_s.const_mul _) measurableSet_Ioc hpt)
    rw [integral_const_mul] at hmono
    calc ∫ ω, (∫ s in Set.Ioc 0 T,
          ‖(b s (X s ω) + fK Rpos k s (X s ω)) -
            (b s (X s ω) + fKEps Rpos k ε s (X s ω))‖ ^ p ∂nnvolume) ∂P
        ≤ ε ^ p * (Rpos.card : ℝ) ^ p * ∫ ω, (∫ s in Set.Ioc 0 T, D_app s ω ∂nnvolume) ∂P := hmono
      _ ≤ ε ^ p * (Rpos.card : ℝ) ^ p *
            ((T : ℝ) * (C_neg * ∑ α ∈ Rpos, (kSup T k α * ‖α‖) ^ p)) :=
          mul_le_mul_of_nonneg_left hID_bd (by positivity)
      _ = (K_sum * ((T : ℝ) * C_neg)) * ε ^ p := by dsimp only [K_sum]; ring
  refine ⟨hsup_int, ?_⟩
  have htot : ∫ ω, sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) ^ p ∂P ≤
      (C_pert * (K_sum * ((T : ℝ) * C_neg)) + 1) * ε ^ p := by
    have h1 := hsup_bd.trans (mul_le_mul_of_nonneg_left houter_bd hCpert_nn)
    linarith [show (0 : ℝ) ≤ ε ^ p by positivity]
  have h_nonneg : 0 ≤ ∫ ω, sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) ^ p ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg
      (Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _)) p
  calc (∫ ω, sSup ((fun t ↦ ‖X t ω - Xε t ω‖) '' Set.Icc 0 T) ^ p ∂P) ^ (1 / p)
      ≤ ((C_pert * (K_sum * ((T : ℝ) * C_neg)) + 1) * ε ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow h_nonneg htot (by positivity)
    _ = C * (ε ^ p) ^ (1 / p) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = C * ε := by
        rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-! ### Section 4: Lemma `Lem_theta_0` (Chamber-Boundary Hitting Probability Estimate) -/

/-- Lemma 4.4 (`Lem_theta_0`, lines 2308–2324 of `main.tex`), parameterized by
the running-supremum negative-moment bound of Theorem `Thm_negative`: for any $p \in (0, p_* - 2)$,
there exists $C_p > 0$ such that for all $\varepsilon > 0$, $n \ge 1$, and $\ell \in \{1, \ldots,
n\}$,
$\mathbb{P}(\exists \alpha \in R_+,\, \exists s \le t_\ell,\, \langle \alpha, X(s) \rangle \le
\varepsilon)
  \le C_p \varepsilon^p$. -/
theorem lemma_Lem_theta_0_of_bounds
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    {p : ℝ} (hp0 : 0 < p)
    (hneg_sup_ex : ∃ C ≥ 0, ∀ α ∈ Rpos,
      Integrable (fun ω ↦ sSup ((fun t ↦ ⟪α, X t ω⟫_ℝ ^ (-p)) '' Set.Icc 0 T)) P ∧
        ∫ ω, sSup ((fun t ↦ ⟪α, X t ω⟫_ℝ ^ (-p)) '' Set.Icc 0 T) ∂P ≤ C) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {n : ℕ}, 1 ≤ n → ∀ ℓ ∈ Finset.Icc 1 n,
      P {ω | ∃ α ∈ Rpos, ∃ s ≤ gridTime T n ℓ, ⟪α, X s ω⟫_ℝ ≤ ε} ≤
        ENNReal.ofReal (C * ε ^ p) := by
  classical
  have := hB.isProbabilityMeasure
  obtain ⟨C_sup, hCsup_nn, hsup⟩ := hneg_sup_ex
  let C : ℝ := (Rpos.card : ℝ) * C_sup + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {ε} hε {n} _ ℓ hℓ ↦ ?_⟩
  have htℓ_T : gridTime T n ℓ ≤ T := gridTime_le_T (Finset.mem_Icc.mp hℓ).2
  have hsub : {ω | ∃ α ∈ Rpos, ∃ s ≤ gridTime T n ℓ, ⟪α, X s ω⟫_ℝ ≤ ε} ⊆
      ⋃ α ∈ Rpos, {ω | ∃ s ≤ gridTime T n ℓ, ⟪α, X s ω⟫_ℝ ≤ ε} := by
    intro ω ⟨α, hα, s, hs, hle⟩
    exact Set.mem_biUnion hα ⟨s, hs, hle⟩
  have hper (α : EuclideanSpace ℝ (Fin d)) (hα : α ∈ Rpos) :
      P {ω | ∃ s ≤ gridTime T n ℓ, ⟪α, X s ω⟫_ℝ ≤ ε} ≤ ENNReal.ofReal (C_sup * ε ^ p) := by
    obtain ⟨hint, hbd⟩ := hsup α hα
    let Sα (ω : Ω) : ℝ := sSup ((fun t ↦ ⟪α, X t ω⟫_ℝ ^ (-p)) '' Set.Icc 0 T)
    have hS_nn : ∀ᵐ ω ∂P, 0 ≤ Sα ω :=
      ((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).1.mono fun ω hW ↦
        Real.sSup_nonneg fun _ ⟨t, ht, hr⟩ ↦
          hr ▸ Real.rpow_nonneg ((mem_openWeylChamber_iff.mp (hW t ht.2)) α hα).le (-p)
    have hmarkov := mul_meas_ge_le_lintegral₀ (hint.aemeasurable.ennreal_ofReal)
      (ENNReal.ofReal (ε ^ (-p)))
    have hlint_le : ∫⁻ ω, ENNReal.ofReal (Sα ω) ∂P ≤ ENNReal.ofReal C_sup := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint hS_nn]
      exact ENNReal.ofReal_le_ofReal hbd
    have hmeas_sub : P {ω | ∃ s ≤ gridTime T n ℓ, ⟪α, X s ω⟫_ℝ ≤ ε} ≤
        P {ω | ENNReal.ofReal (ε ^ (-p)) ≤ ENNReal.ofReal (Sα ω)} := by
      refine measure_mono_ae ?_
      filter_upwards [((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).1,
        ((isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX).2.ae_continuous]
        with ω hW hcX ⟨s, hs, hle⟩
      have hsT : s ≤ T := hs.trans htℓ_T
      have hpos_s : 0 < ⟪α, X s ω⟫_ℝ := (mem_openWeylChamber_iff.mp (hW s hsT)) α hα
      have hrpow_le : ε ^ (-p) ≤ ⟪α, X s ω⟫_ℝ ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hpos_s hle (by linarith)
      have hbdd : BddAbove ((fun t ↦ ⟪α, X t ω⟫_ℝ ^ (-p)) '' Set.Icc 0 T) := by
        have hcont_on : ContinuousOn (fun t ↦ ⟪α, X t ω⟫_ℝ ^ (-p)) (Set.Icc 0 T) :=
          ((continuous_const.inner continuous_id).continuousOn.comp hcX.continuousOn
            (Set.mapsTo_univ _ _)).rpow_const fun t ht ↦
              Or.inl ((mem_openWeylChamber_iff.mp (hW t ht.2)) α hα).ne'
        exact (isCompact_Icc.image_of_continuousOn hcont_on).bddAbove
      exact ENNReal.ofReal_le_ofReal (hrpow_le.trans (le_csSup hbdd ⟨s, ⟨zero_le, hsT⟩, rfl⟩))
    have hmul_le : ENNReal.ofReal (ε ^ (-p)) *
        P {ω | ∃ s ≤ gridTime T n ℓ, ⟪α, X s ω⟫_ℝ ≤ ε} ≤ ENNReal.ofReal C_sup :=
      (mul_le_mul_of_nonneg_left hmeas_sub zero_le).trans (hmarkov.trans hlint_le)
    calc P {ω | ∃ s ≤ gridTime T n ℓ, ⟪α, X s ω⟫_ℝ ≤ ε}
        = ENNReal.ofReal (ε ^ p) * (ENNReal.ofReal (ε ^ (-p)) *
            P {ω | ∃ s ≤ gridTime T n ℓ, ⟪α, X s ω⟫_ℝ ≤ ε}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le p),
            ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (ε ^ p) * ENNReal.ofReal C_sup :=
          mul_le_mul_of_nonneg_left hmul_le zero_le
      _ = ENNReal.ofReal (C_sup * ε ^ p) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le p), mul_comm]
  calc P {ω | ∃ α ∈ Rpos, ∃ s ≤ gridTime T n ℓ, ⟪α, X s ω⟫_ℝ ≤ ε}
      ≤ P (⋃ α ∈ Rpos, {ω | ∃ s ≤ gridTime T n ℓ, ⟪α, X s ω⟫_ℝ ≤ ε}) := measure_mono hsub
    _ ≤ ∑ α ∈ Rpos, P {ω | ∃ s ≤ gridTime T n ℓ, ⟪α, X s ω⟫_ℝ ≤ ε} :=
        measure_biUnion_finset_le Rpos _
    _ ≤ ∑ _α ∈ Rpos, ENNReal.ofReal (C_sup * ε ^ p) := Finset.sum_le_sum hper
    _ = ENNReal.ofReal (((Rpos.card : ℝ) * C_sup) * ε ^ p) := by
        rw [Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
    _ ≤ ENNReal.ofReal (C * ε ^ p) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε.le p))
        dsimp only [C]; linarith

end

end Papers.arxiv_2410_10457
