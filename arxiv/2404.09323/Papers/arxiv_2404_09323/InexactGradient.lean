module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejian Li, John R. Singler, Xiaoming He,
   "Incremental data compression for PDE-constrained optimization with a data assimilation
   application", arXiv:2404.09323, https://arxiv.org/abs/2404.09323. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09323.InexactGradientSmooth

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Linear Convergence of the Inexact Gradient Method (PL and Strongly Convex Regimes)

Formalization of the Polyak-Lojasiewicz and strongly convex convergence rates (`\label{pl}`,
`\label{sc}`, Appendices B–C, `\label{AP1}`, `\label{AP2}`) from Section 4.3 (`\label{gradientcon}`)
of Xuejian Li, John R. Singler, and Xiaoming He, "Incremental data compression for PDE-constrained
optimization with a data assimilation application" (`arXiv:2404.09323`), building on
`Papers.arxiv_2404_09323.InexactGradientSmooth`.

## Main declarations

* `Papers.arxiv_2404_09323.InexactGradient` PL rates:
  `mu_le_L_of_isPolyakLojasiewicz_of_isLDescent_of_not_const`,
  `inexactGrad_pl_rate_inv_L`, `inexactGrad_pl_rate_inv_L_of_nonconst`,
  `inexactGrad_pl_rate_small_step`:
  Polyak-Lojasiewicz linear convergence rates for `κ = 1 / L` and `0 < κ < 1 / L` on
  `TauCeti.IsPolyakLojasiewicz`.
* `Papers.arxiv_2404_09323.InexactGradient.inexactGrad_stronglyConvex_rate`:
  strongly convex linear iterate contraction up to non-termination tolerance `δ`.
* `Papers.arxiv_2404_09323.InexactGradient.counterexample_thm_pl_const_mu_gt_L`,
  `Papers.arxiv_2404_09323.InexactGradient.counterexample_thm_sc_without_nontermination`,
  `Papers.arxiv_2404_09323.InexactGradient.anisotropic_quadratic_inexactGrad_witness`:
  sharpness counterexamples for `\label{pl}` and `\label{sc}`, plus the joint non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

From `sn-article.tex`: `\label{pl}` (`\label{pl1}`, `\label{pl2}`),
`\label{sc}` (`\label{sc1}`), and Appendices B–C (`\label{AP1}`, `\label{AP2}`).

## Formalization notes

* `\label{pl}` (`\label{pl1}`): constant `J` allows `μ > L`, violating `\label{pl1}` at `k = 2`
  (`counterexample_thm_pl_const_mu_gt_L`).
* `\label{sc}` (`\label{sc1}`): missing termination disjunction `∃ i ≤ k, ‖x_i - xStar‖ < δ`
  and mismatched `‖ξ^{(i)}‖_X^2` coefficient (`8 κ^2 L / η` vs `κ^2 / (2 L η)`) in Appendix C
  (`\label{AP2}`) (`counterexample_thm_sc_without_nontermination`; repaired and proved in
  `inexactGrad_stronglyConvex_rate` via Baillon-Haddad and Nesterov contraction).
-/

@[expose] public section

noncomputable section

open Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2404_09323.InexactGradient

/-! ### Private recurrence and quadratic gradient helpers -/

private lemma hasGradientAt_mul_sq_real (c x : ℝ) :
    HasGradientAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * x) x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro r hr
  have hc : 0 < |c| + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hr hc)] with w hw
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hw
  have hexp : c * (x + w) ^ 2 - c * x ^ 2 - ⟪2 * c * x, w⟫_ℝ = c * w ^ 2 := by
    simp [RCLike.inner_apply]; ring
  rw [hexp, Real.norm_eq_abs, abs_mul, abs_pow, Real.norm_eq_abs]
  have h1 : |c| * |w| ≤ (|c| + 1) * |w| := by nlinarith [abs_nonneg w]
  have h2 : (|c| + 1) * |w| < r := (lt_div_iff₀' hc).1 hw
  calc |c| * |w| ^ 2 = (|c| * |w|) * |w| := by ring
    _ ≤ r * |w| := mul_le_mul_of_nonneg_right (h1.trans h2.le) (abs_nonneg w)

private lemma linear_recurrence_le {a : ℕ → ℝ} {θ c : ℝ} {k : ℕ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≠ 1) (hstep : ∀ i < k, a (i + 1) ≤ θ * a i + c) :
    ∀ n ≤ k, a n ≤ θ ^ n * a 0 + ((1 - θ ^ n) / (1 - θ)) * c := by
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have h1θ : 1 - θ ≠ 0 := sub_ne_zero.2 hθ1.symm
    have hmul : θ * a n + c ≤ θ * (θ ^ n * a 0 + ((1 - θ ^ n) / (1 - θ)) * c) + c := by
      linarith [mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hn)) hθ0]
    refine (hstep n hn).trans (hmul.trans_eq ?_)
    field_simp; ring

private lemma antitone_of_succ_le {f : ℕ → ℝ} {k : ℕ}
    (hstep : ∀ i < k, f (i + 1) ≤ f i) : ∀ i ≤ k, f i ≤ f 0 := by
  intro i hi; induction i with
  | zero => exact le_rfl
  | succ i ih => exact (hstep i hi).trans (ih (Nat.le_of_lt hi))

/-! ### Polyak-Lojasiewicz convergence rates (`pl`, Appendix B) -/

section PolyakLojasiewiczConvergence

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- If `J` is `L`-descent (`0 < L`), `μ`-Polyak-Lojasiewicz, and non-constant, then `μ ≤ L`. -/
theorem mu_le_L_of_isPolyakLojasiewicz_of_isLDescent_of_not_const {μ L : ℝ} {J : X → ℝ}
    {g : X → X} (hL : 0 < L) (hdesc : IsLDescent L J g)
    (hpl : TauCeti.IsPolyakLojasiewicz μ (sInf (range J)) J g)
    (hnc : ∃ x : X, J x ≠ sInf (range J)) : μ ≤ L := by
  obtain ⟨x, hx⟩ := hnc
  have hpl_raw := TauCeti.isPolyakLojasiewicz_iff.1 hpl
  have hbdd : BddBelow (range J) := ⟨sInf (range J), by rintro _ ⟨y, rfl⟩; exact (hpl_raw.2 y).1⟩
  obtain ⟨hμ, hpl_ineq⟩ := (tauCeti_isPolyakLojasiewicz_sInf_iff hbdd).1 hpl
  have hgap : 0 < J x - sInf (range J) :=
    sub_pos.2 (lt_of_le_of_ne (csInf_le hbdd (mem_range_self x)) hx.symm)
  have hlow := sq_norm_grad_div_two_mul_le_sub_sInf hL hdesc hbdd x
  have hupp := hpl_ineq x
  have hg_pos : 0 < ‖g x‖ ^ 2 := pos_of_mul_pos_right (hgap.trans_le hupp) (by positivity)
  have hdiv_le : 1 / (2 * L) ≤ 1 / (2 * μ) := le_of_mul_le_mul_right (hlow.trans hupp) hg_pos
  rw [one_div_le_one_div (mul_pos two_pos hL) (mul_pos two_pos hμ)] at hdiv_le; linarith

/-- Counterexample showing the `κ = 1 / L` Polyak-Lojasiewicz bound fails on constant `J = 0`
when `μ = 3 > L = 1` at `k = 2` with nonzero step perturbation `ξ i = 1`. -/
theorem counterexample_thm_pl_const_mu_gt_L :
    let J : ℝ → ℝ := fun _ ↦ 0; let g : ℝ → ℝ := fun _ ↦ 0
    let L : ℝ := 1; let μ : ℝ := 3; let κ : ℝ := 1; let k : ℕ := 2
    let ξ : ℕ → ℝ := fun _ ↦ 1; let ε : ℝ := 1; let x₀ : ℝ := 0; let xStar : ℝ := 0
    let x := inexactGradIter g κ ξ x₀
    (∀ z : ℝ, HasGradientAt J (g z) z) ∧ TauCeti.IsPolyakLojasiewicz μ (sInf (range J)) J g ∧
      IsLDescent L J g ∧ IsMinOn J univ xStar ∧ κ = 1 / L ∧
      (∀ i : ℕ, g (x i) + ξ i ≠ 0 ∧ x (i + 1) ≠ x i) ∧ (∀ i < k, ‖ξ i‖ ≤ ε) ∧
      ¬ (J (x k) - J xStar ≤
        (1 - μ / L) ^ k * (J x₀ - J xStar) + (1 / (2 * μ)) * (1 - (1 - μ / L) ^ k) * ε ^ 2) := by
  intro J g L μ κ k ξ ε x₀ xStar x
  have hmin : IsMinOn J univ xStar := fun _ _ ↦ le_rfl
  obtain ⟨hbdd, hinf⟩ := sInf_range_eq_of_isMinOn hmin
  refine ⟨fun z ↦ hasGradientAt_const z (0 : ℝ),
    (tauCeti_isPolyakLojasiewicz_sInf_iff hbdd).2 ⟨by norm_num, fun y ↦ ?_⟩,
    fun x y ↦ ?_, hmin, by norm_num, fun i ↦ ?_, fun _ _ ↦ by norm_num [ξ, ε], ?_⟩
  · rw [hinf]; simp [J, g]
  · simp only [J, g, inner_zero_left, add_zero]; positivity
  · simp only [g, ξ, zero_add, ne_eq, one_ne_zero, not_false_eq_true, true_and]
    change ¬ inexactGradIter g κ ξ x₀ (i + 1) = inexactGradIter g κ ξ x₀ i
    rw [inexactGradIter_succ]; simp [g, ξ, κ]
  · norm_num [J, L, μ, ε]

/-- Global linear convergence rate of the inexact gradient method under the Polyak-Lojasiewicz
condition and `L`-descent at step size `κ = 1 / L`, assuming `μ ≤ L`. -/
theorem inexactGrad_pl_rate_inv_L {L μ ε : ℝ} {J : X → ℝ} {g : X → X} {ξ : ℕ → X}
    {x₀ xStar : X} {k : ℕ} (hL : 0 < L) (hμL : μ ≤ L)
    (hpl : TauCeti.IsPolyakLojasiewicz μ (sInf (range J)) J g)
    (hdesc : IsLDescent L J g) (hmin : IsMinOn J univ xStar)
    (hε : 0 ≤ ε) (hξ : ∀ i < k, ‖ξ i‖ ≤ ε) :
    J (inexactGradIter g (1 / L) ξ x₀ k) - J xStar ≤
      (1 - μ / L) ^ k * (J x₀ - J xStar) +
        (1 / (2 * μ)) * (1 - (1 - μ / L) ^ k) * ε ^ 2 := by
  set x := inexactGradIter g (1 / L) ξ x₀
  obtain ⟨hbdd, hinf⟩ := sInf_range_eq_of_isMinOn hmin
  obtain ⟨hμ, hpl_ineq⟩ := (tauCeti_isPolyakLojasiewicz_sInf_iff hbdd).1 hpl
  have hθ0 : 0 ≤ 1 - μ / L := sub_nonneg.2 ((div_le_one hL).2 hμL)
  have hθ1 : 1 - μ / L ≠ 1 := by have hpos : 0 < μ / L := div_pos hμ hL; linarith
  have hstep : ∀ i < k,
      J (x (i + 1)) - J xStar ≤ (1 - μ / L) * (J (x i) - J xStar) + (1 / (2 * L)) * ε ^ 2 := by
    intro i hik; have hL0 : L ≠ 0 := hL.ne'
    have hqd := isLDescent_inexact_step (one_div_nonneg.2 hL.le) hdesc (x i) (ξ i)
    rw [show 1 / L - L * (1 / L) ^ 2 / 2 = 1 / (2 * L) by field_simp; ring,
      show L * (1 / L) ^ 2 - 1 / L = 0 by field_simp; ring,
      show L * (1 / L) ^ 2 / 2 = 1 / (2 * L) by field_simp, zero_mul, add_zero] at hqd
    have hpl_i : 2 * μ * (J (x i) - J xStar) ≤ ‖g (x i)‖ ^ 2 := by
      have hraw := hpl_ineq (x i); rw [hinf] at hraw
      have hmul := mul_le_mul_of_nonneg_left hraw (mul_pos two_pos hμ).le
      rwa [← mul_assoc, mul_one_div_cancel (mul_pos two_pos hμ).ne', one_mul] at hmul
    have hpl_div : (μ / L) * (J (x i) - J xStar) ≤ (1 / (2 * L)) * ‖g (x i)‖ ^ 2 :=
      (by field_simp; rfl : (μ / L) * (J (x i) - J xStar) ≤ _).trans
        (mul_le_mul_of_nonneg_left hpl_i (one_div_nonneg.2 (mul_pos two_pos hL).le))
    have hε_bd : (1 / (2 * L)) * ‖ξ i‖ ^ 2 ≤ (1 / (2 * L)) * ε ^ 2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hε).2 (hξ i hik)) (by positivity)
    change J (x i - (1 / L) • (g (x i) + ξ i)) ≤ _ at hqd; rw [← inexactGradIter_succ] at hqd
    linarith
  have htel := linear_recurrence_le (a := fun i ↦ J (x i) - J xStar) hθ0 hθ1 hstep k le_rfl
  simp only [x, inexactGradIter_zero] at htel
  refine htel.trans_eq ?_
  have hL0 : L ≠ 0 := hL.ne'; have hμ0 : μ ≠ 0 := hμ.ne'
  rw [show 1 - (1 - μ / L) = μ / L by ring]; field_simp

/-- Non-constant corollary of `inexactGrad_pl_rate_inv_L` deriving `μ ≤ L` from
`∃ x, J x ≠ J xStar`. -/
theorem inexactGrad_pl_rate_inv_L_of_nonconst {L μ ε : ℝ} {J : X → ℝ} {g : X → X}
    {ξ : ℕ → X} {x₀ xStar : X} {k : ℕ} (hL : 0 < L)
    (hpl : TauCeti.IsPolyakLojasiewicz μ (sInf (range J)) J g)
    (hdesc : IsLDescent L J g) (hmin : IsMinOn J univ xStar)
    (hnc : ∃ x : X, J x ≠ J xStar) (hε : 0 ≤ ε) (hξ : ∀ i < k, ‖ξ i‖ ≤ ε) :
    J (inexactGradIter g (1 / L) ξ x₀ k) - J xStar ≤
      (1 - μ / L) ^ k * (J x₀ - J xStar) +
        (1 / (2 * μ)) * (1 - (1 - μ / L) ^ k) * ε ^ 2 := by
  obtain ⟨_, hinf⟩ := sInf_range_eq_of_isMinOn hmin
  have hnc' : ∃ x : X, J x ≠ sInf (range J) := by obtain ⟨x, hx⟩ := hnc; exact ⟨x, hinf.symm ▸ hx⟩
  exact inexactGrad_pl_rate_inv_L hL
    (mu_le_L_of_isPolyakLojasiewicz_of_isLDescent_of_not_const hL hdesc hpl hnc')
    hpl hdesc hmin hε hξ

/-- Global linear convergence rate of the inexact gradient method under the Polyak-Lojasiewicz
condition and `L`-descent for small step sizes `0 < κ < 1 / L`. -/
theorem inexactGrad_pl_rate_small_step {L μ κ ε : ℝ} {J : X → ℝ} {g : X → X}
    {ξ : ℕ → X} {x₀ xStar : X} {k : ℕ} (hL : 0 < L) (hκ0 : 0 < κ) (hκL : κ < 1 / L)
    (hθ0 : 0 < 1 - μ * (2 * κ - L * κ ^ 2)) (hθ1 : 1 - μ * (2 * κ - L * κ ^ 2) < 1)
    (hpl : TauCeti.IsPolyakLojasiewicz μ (sInf (range J)) J g) (hdesc : IsLDescent L J g)
    (hmin : IsMinOn J univ xStar) (hε : 0 ≤ ε) (hξ_le : ∀ i < k, ‖ξ i‖ ≤ ε)
    (hξ_lt : ∀ i < k,
      ‖ξ i‖ < (2 - κ * L) / (4 - κ * L) * ‖g (inexactGradIter g κ ξ x₀ i)‖) :
    let θ := 1 - μ * (2 * κ - L * κ ^ 2)
    J (inexactGradIter g κ ξ x₀ k) - J xStar ≤
      θ ^ k * (J x₀ - J xStar) + ((1 - θ ^ k) / (1 - θ)) *
        (Real.sqrt (2 * L) * |L * κ ^ 2 - κ| * Real.sqrt (J x₀ - J xStar) * ε +
          (L * κ ^ 2 / 2) * ε ^ 2) := by
  set x := inexactGradIter g κ ξ x₀; set θ : ℝ := 1 - μ * (2 * κ - L * κ ^ 2)
  obtain ⟨hbdd, hinf⟩ := sInf_range_eq_of_isMinOn hmin
  obtain ⟨hμ, hpl_ineq⟩ := (tauCeti_isPolyakLojasiewicz_sInf_iff hbdd).1 hpl
  have hJ_le0 : ∀ i ≤ k, J (x i) ≤ J x₀ :=
    antitone_of_succ_le fun i hik ↦ (inexactGrad_strict_descent hL hκ0 hκL hdesc (hξ_lt i hik)).le
  have hstep : ∀ i < k, J (x (i + 1)) - J xStar ≤
      θ * (J (x i) - J xStar) +
        (Real.sqrt (2 * L) * |L * κ ^ 2 - κ| * Real.sqrt (J x₀ - J xStar) * ε +
          (L * κ ^ 2 / 2) * ε ^ 2) := by
    intro i hik
    have hqd := isLDescent_inexact_step hκ0.le hdesc (x i) (ξ i)
    change J (inexactGradIter g κ ξ x₀ (i + 1)) ≤ _ at hqd
    have hκL1 : κ * L < 1 := (lt_div_iff₀ hL).1 hκL
    have hc_pos : 0 ≤ κ - L * κ ^ 2 / 2 := by nlinarith
    have hpl_i : μ * (2 * κ - L * κ ^ 2) * (J (x i) - J xStar) ≤
        (κ - L * κ ^ 2 / 2) * ‖g (x i)‖ ^ 2 := by
      have hraw := hpl_ineq (x i); rw [hinf] at hraw
      have hpl' : 2 * μ * (J (x i) - J xStar) ≤ ‖g (x i)‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hraw (mul_pos two_pos hμ).le
        rwa [← mul_assoc, mul_one_div_cancel (mul_pos two_pos hμ).ne', one_mul] at hmul
      exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hpl' hc_pos)
    have hmid : (L * κ ^ 2 - κ) * ⟪g (x i), ξ i⟫_ℝ ≤ |L * κ ^ 2 - κ| * (‖g (x i)‖ * ‖ξ i‖) :=
      (le_abs_self _).trans ((abs_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)))
    have hcovv : ‖g (x i)‖ ≤ Real.sqrt (2 * L) * Real.sqrt (J (x i) - J xStar) := by
      have hraw := (sq_norm_grad_div_two_mul_le_sub_min hL hdesc hmin (x i)).2
      have hsq : ‖g (x i)‖ ^ 2 ≤ 2 * L * (J (x i) - J xStar) := by
        have hmul := mul_le_mul_of_nonneg_left hraw (mul_pos two_pos hL).le
        rwa [← mul_assoc, mul_one_div_cancel (mul_pos two_pos hL).ne', one_mul] at hmul
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (mul_pos two_pos hL).le] at hrt
    have hJ0 : Real.sqrt (J (x i) - J xStar) ≤ Real.sqrt (J x₀ - J xStar) :=
      Real.sqrt_le_sqrt (sub_le_sub_right (hJ_le0 i (Nat.le_of_lt hik)) (J xStar))
    have hmid_bd : |L * κ ^ 2 - κ| * (‖g (x i)‖ * ‖ξ i‖) ≤
        Real.sqrt (2 * L) * |L * κ ^ 2 - κ| * Real.sqrt (J x₀ - J xStar) * ε := by
      have hgn : ‖g (x i)‖ * ‖ξ i‖ ≤ Real.sqrt (2 * L) * Real.sqrt (J x₀ - J xStar) * ε :=
        (mul_le_mul hcovv (hξ_le i hik) (norm_nonneg _) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ0 (Real.sqrt_nonneg _)) hε)
      exact (mul_le_mul_of_nonneg_left hgn (abs_nonneg _)).trans_eq (by ring)
    have hξsq : (L * κ ^ 2 / 2) * ‖ξ i‖ ^ 2 ≤ (L * κ ^ 2 / 2) * ε ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hξ_le i hik) 2) (by positivity)
    have hθ_eq : θ * (J (x i) - J xStar) =
        (J (x i) - J xStar) - μ * (2 * κ - L * κ ^ 2) * (J (x i) - J xStar) := by
      dsimp only [θ]; ring
    linarith
  exact linear_recurrence_le (a := fun i ↦ J (x i) - J xStar) hθ0.le hθ1.ne hstep k le_rfl

end PolyakLojasiewiczConvergence

/-! ### Strongly convex convergence rate (`sc`, Appendix C) -/

/-- Counterexample showing the unconditional strongly convex bound fails when the non-termination
hypothesis `δ ≤ ‖x_i - xStar‖` is omitted, even when `g (x_i) + ξ_i ≠ 0` for all `i`. -/
theorem counterexample_thm_sc_without_nontermination :
    let J : ℝ → ℝ := fun x ↦ (1 / 4) * x ^ 2; let g : ℝ → ℝ := fun x ↦ (1 / 2) * x
    let μ : ℝ := 1 / 2; let L : ℝ := 1; let κ : ℝ := 1 / 2; let k : ℕ := 10
    let x₀ : ℝ := 0; let xStar : ℝ := 0; let ξ : ℕ → ℝ := fun _ ↦ -1; let ε : ℝ := 1
    let θ : ℝ := 1 - μ * κ; let η : ℝ := 2 * κ - 2 * κ ^ 2 * L
    let δ : ℝ := (Real.sqrt (2 * L * η) + Real.sqrt (2 * L * η + 2 * L * η * κ * μ + κ * μ)) /
        (μ * Real.sqrt (2 * L * η)) * ε
    let x := inexactGradIter g κ ξ x₀
    (∀ z : ℝ, HasGradientAt J (g z) z) ∧ IsStronglyConvex μ J g ∧ IsLDescent L J g ∧
      IsMinOn J univ xStar ∧ 0 < κ ∧ κ < 1 / L ∧ 0 < δ ∧
      (∀ i : ℕ, g (x i) + ξ i ≠ 0 ∧ x (i + 1) ≠ x i) ∧ (∀ i < k, ‖ξ i‖ ≤ ε) ∧
      θ ^ k * ‖x₀ - xStar‖ ^ 2 + ((1 - θ ^ k) / (1 - θ)) *
        (2 * κ * ‖x₀ - xStar‖ * ε + κ ^ 2 / (2 * L * η) * ε ^ 2 + κ ^ 2 * ε ^ 2) <
        ‖x k - xStar‖ ^ 2 := by
  intro J g μ L κ k x₀ xStar ξ ε θ η δ x
  have hformula : ∀ i : ℕ, x i = 2 * (1 - (3 / 4 : ℝ) ^ i) := by
    intro i; induction i with
    | zero => simp [x, x₀]
    | succ i ih =>
      change inexactGradIter g κ ξ x₀ (i + 1) = _; rw [inexactGradIter_succ]
      change x i - κ * (g (x i) + ξ i) = _; rw [ih]; simp only [g, ξ, κ]; ring
  have h2Lη : 2 * L * η = 1 := by norm_num [η, κ, L]
  refine ⟨fun z ↦ ?_, ⟨by norm_num [μ], fun u v ↦ ?_⟩, fun u v ↦ ?_, fun u _ ↦ ?_,
    by norm_num [κ], by norm_num [κ, L], ?_, fun i ↦ ?_, fun _ _ ↦ by norm_num [ξ, ε], ?_⟩
  · have hq := hasGradientAt_mul_sq_real (1 / 4) z
    rwa [show 2 * (1 / 4 : ℝ) * z = g z by dsimp only [g]; ring] at hq
  · simp only [J, g, μ, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v - u)]
  · simp only [J, g, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v - u)]
  · simp only [J, xStar]; norm_num; positivity
  · dsimp only [δ]; rw [h2Lη, Real.sqrt_one]
    have hsqpos : 0 < Real.sqrt (1 + 1 * κ * μ + κ * μ) := Real.sqrt_pos.2 (by norm_num [κ, μ])
    exact mul_pos (div_pos (by linarith) (by norm_num [μ])) (by norm_num [ε])
  · have hgx : g (x i) + ξ i = -(3 / 4 : ℝ) ^ i := by rw [hformula i]; simp only [g, ξ]; ring
    have hpow_ne : -(3 / 4 : ℝ) ^ i ≠ 0 := neg_ne_zero.2 (pow_ne_zero i (by norm_num))
    refine ⟨hgx ▸ hpow_ne, fun heq ↦ hpow_ne ?_⟩
    have hsucc : x (i + 1) - x i = -(κ * (g (x i) + ξ i)) := by
      change inexactGradIter g κ ξ x₀ (i + 1) - x i = _
      rw [inexactGradIter_succ]; simp [x, smul_eq_mul]
    rw [heq, sub_self, eq_comm, neg_eq_zero, mul_eq_zero] at hsucc
    exact hgx ▸ hsucc.resolve_left (by norm_num [κ])
  · rw [hformula k]
    simp only [x₀, xStar, sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul, zero_add]
    norm_num [θ, h2Lη, L, μ, κ, ε, k]

section StronglyConvexConvergence

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Linear iterate contraction for the inexact gradient method on `μ`-strongly convex `L`-descent
objectives up to the iterate termination condition `‖x i - xStar‖ < δ`. -/
theorem inexactGrad_stronglyConvex_rate {k : ℕ} {L μ κ ε δ : ℝ} {J : X → ℝ} {g : X → X}
    {ξ : ℕ → X} {x₀ xStar : X} (hL : 0 < L) (hκ0 : 0 < κ) (hκL : κ < 1 / L)
    (hgrad : ∀ z : X, HasGradientAt J (g z) z) (hstrong : IsStronglyConvex μ J g)
    (hdesc : IsLDescent L J g) (hmin : IsMinOn J univ xStar)
    (hε : 0 ≤ ε) (hξ : ∀ i < k, ‖ξ i‖ ≤ ε) (hδ0 : 0 < δ)
    (hδ : let η := 2 * κ - 2 * κ ^ 2 * L
      (Real.sqrt (2 * L * η) + Real.sqrt (2 * L * η + 2 * L * η * κ * μ + κ * μ)) /
        (μ * Real.sqrt (2 * L * η)) * ε ≤ δ) :
    let θ := 1 - μ * κ
    let η := 2 * κ - 2 * κ ^ 2 * L
    (∃ i ≤ k, ‖inexactGradIter g κ ξ x₀ i - xStar‖ < δ) ∨
      ‖inexactGradIter g κ ξ x₀ k - xStar‖ ^ 2 ≤
        θ ^ k * ‖x₀ - xStar‖ ^ 2 + ((1 - θ ^ k) / (1 - θ)) *
          (2 * κ * ‖x₀ - xStar‖ * ε + κ ^ 2 / (2 * L * η) * ε ^ 2 + κ ^ 2 * ε ^ 2) := by
  by_cases hsub : Subsingleton X
  · refine Or.inl ⟨0, Nat.zero_le k, ?_⟩
    rw [Subsingleton.elim (inexactGradIter g κ ξ x₀ 0) xStar, sub_self, norm_zero]; exact hδ0
  · have hnt : Nontrivial X := not_subsingleton_iff_nontrivial.1 hsub
    rw [or_iff_not_imp_left]; intro hnot; push Not at hnot
    set x := inexactGradIter g κ ξ x₀; set θ : ℝ := 1 - μ * κ; set η : ℝ := 2 * κ - 2 * κ ^ 2 * L
    have hκL1 : κ * L < 1 := (lt_div_iff₀ hL).1 hκL
    have hη_pos : 0 < η := by
      have h1κL : 0 < 1 - κ * L := by linarith
      dsimp only [η]; nlinarith
    have hμ_pos : 0 < μ := hstrong.1
    have hμL : μ ≤ L := by
      obtain ⟨v, hv⟩ := exists_ne (0 : X); have h1 := hstrong.2 0 v; have h2 := hdesc 0 v
      have hv_pos : 0 < ‖v - 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (by simpa using hv))
      nlinarith
    have hθ_pos : 0 < θ := by
      have hμκ : μ * κ < 1 := by nlinarith
      dsimp only [θ]; linarith
    have hθ_lt1 : θ < 1 := by
      have hμκ : 0 < μ * κ := mul_pos hμ_pos hκ0
      dsimp only [θ]; linarith
    have hsc : StrongConvexOn univ μ J := ((isStronglyConvex_iff_strongConvexOn hgrad).1 hstrong).2
    have hconv : ConvexOn ℝ univ J := hsc.convexOn (fun _ ↦ by positivity)
    have hfderiv : ∀ z : X, HasFDerivAt J (innerSL ℝ (g z)) z := fun z ↦
      hasFDerivAt_innerSL_of_hasGradientAt (hgrad z)
    have hsmooth : TauCeti.HasLipschitzGrad L J g := by
      refine ⟨hL.le, hfderiv, fun u v ↦ ?_⟩
      have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hL hconv hfderiv
        (fun a b ↦ hdesc a b) u v
      by_cases huv : g u - g v = 0
      · rw [huv, norm_zero]; exact mul_nonneg hL.le (norm_nonneg _)
      · have hgn : 0 < ‖g u - g v‖ := norm_pos_iff.2 huv
        have hcs : ‖g u - g v‖ ^ 2 ≤ ‖g u - g v‖ * (L * ‖u - v‖) :=
          hbh.trans ((mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hL.le).trans_eq (by ring))
        exact le_of_mul_le_mul_left (by simpa [sq] using hcs) hgn
    have hg_star : g xStar = 0 := hsmooth.grad_eq_zero_of_isMin hmin
    have hcontr : ∀ z : X, ‖(z - κ • g z) - xStar‖ ≤ θ * ‖z - xStar‖ := fun z ↦ by
      have hκ_bound : κ ≤ 2 / (μ + L) := by rw [le_div_iff₀ (add_pos hμ_pos hL)]; nlinarith
      have hstep := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad hμ_pos hL
        hsc hsmooth hκ0.le hκ_bound (by dsimp only [θ] at hθ_pos; linarith) z xStar
      rwa [hg_star, smul_zero, sub_zero] at hstep
    have hone_norm : ∀ i : ℕ, ‖x (i + 1) - xStar‖ ≤ θ * ‖x i - xStar‖ + κ * ‖ξ i‖ := fun i ↦ by
      have hrew : x (i + 1) - xStar = (x i - κ • g (x i) - xStar) - κ • ξ i := by
        change inexactGradIter g κ ξ x₀ (i + 1) - xStar = _
        rw [inexactGradIter_succ, smul_add]; dsimp only [x]; abel
      calc ‖x (i + 1) - xStar‖
          ≤ ‖x i - κ • g (x i) - xStar‖ + ‖κ • ξ i‖ := by rw [hrew]; exact norm_sub_le _ _
        _ ≤ θ * ‖x i - xStar‖ + κ * ‖ξ i‖ := by
            rw [norm_smul, Real.norm_of_nonneg hκ0.le]; gcongr; exact hcontr (x i)
    have hε_le_μδ : ε ≤ μ * δ := by
      have hA : 0 < Real.sqrt (2 * L * η) := Real.sqrt_pos.2 (mul_pos (mul_pos two_pos hL) hη_pos)
      have hle_rt : Real.sqrt (2 * L * η) ≤ Real.sqrt (2 * L * η + 2 * L * η * κ * μ + κ * μ) :=
        Real.sqrt_le_sqrt (by linarith [show 0 ≤ 2 * L * η * κ * μ + κ * μ by positivity])
      have h2_le : 2 / μ * ε ≤ δ := by
        have hdiv_le : 2 / μ ≤
            (Real.sqrt (2 * L * η) + Real.sqrt (2 * L * η + 2 * L * η * κ * μ + κ * μ)) /
              (μ * Real.sqrt (2 * L * η)) := by
          rw [div_le_div_iff₀ hμ_pos (mul_pos hμ_pos hA)]; nlinarith
        exact (mul_le_mul_of_nonneg_right hdiv_le hε).trans hδ
      have hmul := mul_le_mul_of_nonneg_left h2_le hμ_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hμ_pos.ne'] at hmul; linarith
    have hnorm_le : ∀ i ≤ k, ‖x i - xStar‖ ≤ ‖x₀ - xStar‖ :=
      antitone_of_succ_le fun i hik ↦ by
        have h1 := hone_norm i
        have hξi : ‖ξ i‖ ≤ μ * ‖x i - xStar‖ := (hξ i hik).trans
          (hε_le_μδ.trans (mul_le_mul_of_nonneg_left (hnot i (Nat.le_of_lt hik)) hμ_pos.le))
        calc ‖x (i + 1) - xStar‖ ≤ θ * ‖x i - xStar‖ + κ * ‖ξ i‖ := h1
          _ ≤ θ * ‖x i - xStar‖ + κ * (μ * ‖x i - xStar‖) := by gcongr
          _ = ‖x i - xStar‖ := by dsimp only [θ]; ring
    have hstep_sq : ∀ i < k, ‖x (i + 1) - xStar‖ ^ 2 ≤ θ * ‖x i - xStar‖ ^ 2 +
        (2 * κ * ‖x₀ - xStar‖ * ε + κ ^ 2 / (2 * L * η) * ε ^ 2 + κ ^ 2 * ε ^ 2) := by
      intro i hik
      have hsq : ‖x (i + 1) - xStar‖ ^ 2 ≤ (θ * ‖x i - xStar‖ + κ * ‖ξ i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hone_norm i) 2
      have hθsq : θ ^ 2 * ‖x i - xStar‖ ^ 2 ≤ θ * ‖x i - xStar‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have hcross : 2 * θ * κ * ‖x i - xStar‖ * ‖ξ i‖ ≤ 2 * κ * ‖x₀ - xStar‖ * ε := by
        have h1 : ‖x i - xStar‖ * ‖ξ i‖ ≤ ‖x₀ - xStar‖ * ε :=
          mul_le_mul (hnorm_le i (Nat.le_of_lt hik)) (hξ i hik) (norm_nonneg _) (norm_nonneg _)
        have h2 : θ * (‖x i - xStar‖ * ‖ξ i‖) ≤ 1 * (‖x₀ - xStar‖ * ε) :=
          mul_le_mul hθ_lt1.le h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        nlinarith
      have hξsq : κ ^ 2 * ‖ξ i‖ ^ 2 ≤ κ ^ 2 * ε ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hξ i hik) 2) (sq_nonneg κ)
      have hextra : 0 ≤ κ ^ 2 / (2 * L * η) * ε ^ 2 := by positivity
      calc ‖x (i + 1) - xStar‖ ^ 2
          ≤ θ ^ 2 * ‖x i - xStar‖ ^ 2 + 2 * θ * κ * ‖x i - xStar‖ * ‖ξ i‖ + κ ^ 2 * ‖ξ i‖ ^ 2 :=
            hsq.trans_eq (by ring)
        _ ≤ θ * ‖x i - xStar‖ ^ 2 +
              (2 * κ * ‖x₀ - xStar‖ * ε + κ ^ 2 / (2 * L * η) * ε ^ 2 + κ ^ 2 * ε ^ 2) := by
            linarith
    exact linear_recurrence_le (a := fun i ↦ ‖x i - xStar‖ ^ 2) hθ_pos.le hθ_lt1.ne hstep_sq
      k le_rfl

end StronglyConvexConvergence

/-! ### Joint intended-domain non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` -/

/-- Joint intended-domain non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with the anisotropic
quadratic `J v = (1 / 2) * (v 0) ^ 2 + 2 * (v 1) ^ 2` (`μ = 1 < L = 4`, `κ = 1 / 8`, `k = 2`),
satisfying all hypotheses of `inexactGrad_convex_rate`, `inexactGrad_pl_rate_inv_L`,
`inexactGrad_pl_rate_small_step`, and `inexactGrad_stronglyConvex_rate` in the non-terminated
regime `¬ (∃ i ≤ k, ... < δ)`. -/
theorem anisotropic_quadratic_inexactGrad_witness :
    let J : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ (1 / 2) * (v 0) ^ 2 + 2 * (v 1) ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun v ↦ WithLp.toLp 2 ![v 0, 4 * v 1]
    let xStar : EuclideanSpace ℝ (Fin 2) := 0; let μ : ℝ := 1; let L : ℝ := 4; let κ : ℝ := 1 / 8
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![8, 6]
    let ξ : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![3 / 20, 1 / 5]
    let ε : ℝ := 1 / 4; let δ : ℝ := 4; let k : ℕ := 2
    ConvexOn ℝ univ J ∧ (∀ z : EuclideanSpace ℝ (Fin 2), HasGradientAt J (g z) z) ∧
      IsStronglyConvex μ J g ∧ TauCeti.IsPolyakLojasiewicz μ (sInf (range J)) J g ∧
      IsLDescent L J g ∧ IsMinOn J univ xStar ∧
      ¬ (∃ i ≤ k, J (inexactGradIter g κ ξ x₀ i) - J xStar < δ) ∧
      ¬ (∃ i ≤ k, ‖inexactGradIter g κ ξ x₀ i - xStar‖ < δ) ∧
      (J (inexactGradIter g κ ξ x₀ k) - J xStar ≤
        ‖x₀ - xStar‖ ^ 2 / (2 * (k : ℝ) * κ) + ‖x₀ - xStar‖ * ε +
          κ * ε ^ 2 / (2 * (1 - κ * L))) ∧
      (J (inexactGradIter g (1 / L) ξ x₀ k) - J xStar ≤
        (1 - μ / L) ^ k * (J x₀ - J xStar) + (1 / (2 * μ)) * (1 - (1 - μ / L) ^ k) * ε ^ 2) ∧
      (let θ := 1 - μ * (2 * κ - L * κ ^ 2)
      J (inexactGradIter g κ ξ x₀ k) - J xStar ≤ θ ^ k * (J x₀ - J xStar) +
        ((1 - θ ^ k) / (1 - θ)) * (Real.sqrt (2 * L) * |L * κ ^ 2 - κ| *
          Real.sqrt (J x₀ - J xStar) * ε + (L * κ ^ 2 / 2) * ε ^ 2)) ∧
      (let θ := 1 - μ * κ; let η := 2 * κ - 2 * κ ^ 2 * L
      ‖inexactGradIter g κ ξ x₀ k - xStar‖ ^ 2 ≤ θ ^ k * ‖x₀ - xStar‖ ^ 2 +
        ((1 - θ ^ k) / (1 - θ)) * (2 * κ * ‖x₀ - xStar‖ * ε + κ ^ 2 / (2 * L * η) * ε ^ 2 +
          κ ^ 2 * ε ^ 2)) := by
  intro J g xStar μ L κ x₀ ξ ε δ k
  have hinner : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]
  have hnorm_sq : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := fun u ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 2), HasGradientAt J (g z) z := fun z ↦ by
    rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (half_pos hc)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hexp : J (z + w) - J z - ⟪g z, w⟫_ℝ = (1 / 2) * (w 0) ^ 2 + 2 * (w 1) ^ 2 := by
      rw [hinner]; simp [J, g]; ring
    rw [hexp, Real.norm_of_nonneg (by positivity)]
    have h2 : (1 / 2) * (w 0) ^ 2 + 2 * (w 1) ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
      rw [hnorm_sq]; linarith [sq_nonneg (w 0)]
    calc (1 / 2) * (w 0) ^ 2 + 2 * (w 1) ^ 2 ≤ (2 * ‖w‖) * ‖w‖ := h2.trans_eq (by ring)
      _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w)
  have hstrong : IsStronglyConvex μ J g := by
    refine ⟨by norm_num [μ], fun u v ↦ ?_⟩
    rw [hinner, hnorm_sq]; simp only [J, g, μ, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [sq_nonneg (v 1 - u 1)]
  have hconv : ConvexOn ℝ univ J :=
    (((isStronglyConvex_iff_strongConvexOn hgrad).1 hstrong).2).convexOn (fun _ ↦ by positivity)
  have hdesc : IsLDescent L J g := fun u v ↦ by
    rw [hinner, hnorm_sq]; simp only [J, g, L, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [sq_nonneg (v 0 - u 0)]
  have hmin : IsMinOn J univ xStar := fun v _ ↦ by
    simp only [J, xStar, PiLp.zero_apply]; norm_num; positivity
  obtain ⟨hbdd, hinf⟩ := sInf_range_eq_of_isMinOn hmin
  have hpl : TauCeti.IsPolyakLojasiewicz μ (sInf (range J)) J g := by
    refine (tauCeti_isPolyakLojasiewicz_sInf_iff hbdd).2 ⟨by norm_num [μ], fun v ↦ ?_⟩
    rw [hinf, hnorm_sq]; simp only [J, g, xStar, μ, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith [sq_nonneg (v 1)]
  have hξ_norm : ∀ i : ℕ, ‖ξ i‖ = ε := fun i ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num [ε]), hnorm_sq]
    simp only [ξ, ε, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hξ_le : ∀ i < k, ‖ξ i‖ ≤ ε := fun i _ ↦ (hξ_norm i).le
  set x := inexactGradIter g κ ξ x₀
  have hx_rec : ∀ i : ℕ, x (i + 1) 0 = x i 0 - 1 / 8 * (x i 0 + 3 / 20) := fun i ↦ by
    change inexactGradIter g κ ξ x₀ (i + 1) 0 = _; rw [inexactGradIter_succ]
    simp [x, g, ξ, κ]; ring
  have hcoord0 : ∀ i ≤ k, (4 : ℝ) ≤ x i 0 := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp [x, x₀]; norm_num
    · rw [hx_rec 0]; simp only [x, inexactGradIter_zero, x₀, Matrix.cons_val_zero]; norm_num
    · rw [hx_rec 1, hx_rec 0]
      simp only [x, inexactGradIter_zero, x₀, Matrix.cons_val_zero]; norm_num
  have hnot_J : ¬ (∃ i ≤ k, J (x i) - J xStar < δ) := by
    rintro ⟨i, hik, hlt⟩; have h4 := hcoord0 i hik
    have hJi : δ ≤ J (x i) - J xStar := by
      simp only [J, xStar, δ, PiLp.zero_apply]; nlinarith [sq_nonneg (x i 1)]
    linarith
  have hnot_norm : ¬ (∃ i ≤ k, ‖x i - xStar‖ < δ) := by
    rintro ⟨i, hik, hlt⟩; have h4 := hcoord0 i hik
    have hsq : δ ^ 2 ≤ ‖x i - xStar‖ ^ 2 := by
      rw [hnorm_sq]; simp only [xStar, δ, sub_zero]; nlinarith [sq_nonneg (x i 1)]
    linarith [(sq_le_sq₀ (by norm_num [δ]) (norm_nonneg _)).1 hsq]
  have hξ_lt : ∀ i < k, ‖ξ i‖ < (2 - κ * L) / (4 - κ * L) * ‖g (x i)‖ := fun i hik ↦ by
    have h4 := hcoord0 i (Nat.le_of_lt hik)
    have hsq : (4 : ℝ) ^ 2 ≤ ‖g (x i)‖ ^ 2 := by
      rw [hnorm_sq]; simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x i 1)]
    have hge : 4 ≤ ‖g (x i)‖ := (sq_le_sq₀ (by norm_num) (norm_nonneg _)).1 hsq
    rw [hξ_norm i]; norm_num [ε, κ, L] at *; linarith
  have hx0_norm : ‖x₀ - xStar‖ = 10 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), hnorm_sq]
    simp only [x₀, xStar, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hδ_thm4 : ‖x₀ - xStar‖ * ε + κ * ε ^ 2 / (2 * (1 - κ * L)) ≤ δ := by
    rw [hx0_norm]; norm_num [ε, κ, L, δ]
  have hδ_sc : let η := 2 * κ - 2 * κ ^ 2 * L
      (Real.sqrt (2 * L * η) + Real.sqrt (2 * L * η + 2 * L * η * κ * μ + κ * μ)) /
        (μ * Real.sqrt (2 * L * η)) * ε ≤ δ := by
    have h2Lη : 2 * L * (2 * κ - 2 * κ ^ 2 * L) = 1 := by norm_num [L, κ]
    have hrt : Real.sqrt (1 + 1 * κ * μ + κ * μ) ≤ 2 := Real.sqrt_le_iff.2 (by norm_num [κ, μ])
    dsimp only; rw [h2Lη, Real.sqrt_one]
    have h1 : (1 + Real.sqrt (1 + 1 * κ * μ + κ * μ)) / (μ * 1) ≤ 3 := by
      have : μ * 1 = 1 := by norm_num [μ]
      rw [this, div_one]; linarith
    exact (mul_le_mul_of_nonneg_right h1 (by norm_num [ε])).trans (by norm_num [ε, δ])
  exact ⟨hconv, hgrad, hstrong, hpl, hdesc, hmin, hnot_J, hnot_norm,
    (inexactGrad_convex_rate (by norm_num [k]) (by norm_num [L]) (by norm_num [κ])
      (by norm_num [κ, L]) hconv hgrad hdesc (by norm_num [ε]) hξ_le hξ_lt
      hδ_thm4).resolve_left hnot_J,
    inexactGrad_pl_rate_inv_L (by norm_num [L]) (by norm_num [μ, L]) hpl hdesc hmin
      (by norm_num [ε]) hξ_le,
    inexactGrad_pl_rate_small_step (by norm_num [L]) (by norm_num [κ]) (by norm_num [κ, L])
      (by norm_num [μ, κ, L]) (by norm_num [μ, κ, L]) hpl hdesc hmin (by norm_num [ε]) hξ_le
      hξ_lt,
    (inexactGrad_stronglyConvex_rate (by norm_num [L]) (by norm_num [κ]) (by norm_num [κ, L])
      hgrad hstrong hdesc hmin (by norm_num [ε]) hξ_le (by norm_num [δ]) hδ_sc).resolve_left
      hnot_norm⟩

end Papers.arxiv_2404_09323.InexactGradient

end
