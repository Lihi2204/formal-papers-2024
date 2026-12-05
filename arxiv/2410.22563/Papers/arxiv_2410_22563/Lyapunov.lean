module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, David J. W. Simpson,
   "Robust chaos in $\mathbb{R}^n$", arXiv:2410.22563 (v1), https://arxiv.org/abs/2410.22563.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22563.Cone
public import Papers.arxiv_2410_22563.ObservableForm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Lyapunov Exponents, Trapping Region Persistence, Conjugacy Transfer, and Fixed Points

This module develops the dynamical-systems tools shared by the main robust-chaos result for the
`n`-dimensional border-collision normal form (BCNF) and the local border-collision bifurcation
theorem of Ghosh and Simpson (`arXiv:2410.22563v1`): directional upper Lyapunov exponents,
exponential growth bounds along invariant expanding cones, Fréchet differentiability of BCNF
iterates off the switching manifold `Σ`, persistence of trapping regions under uniform
perturbations, transfer of trapping regions and positive Lyapunov exponents under local `C¹`
conjugacies, and existence of nearby perturbed fixed points via the Banach fixed-point theorem.
All results are proved under standard Lean axioms.

## Main declarations

* `upperLyapunovExp`, `upperLyapunovExp_def`, `upperLyapunovExp_ge_of_growth`,
  `upperLyapunovExp_pos_of_growth`: directional upper Lyapunov exponent and guarded lower bounds
  under two-sided exponential derivative growth.
* `hasFDerivAt_iterate_of_orbit`, `fderiv_iterate_cone_bounds_of_orbit`,
  `positive_lyapunov_of_cone_orbit`: chain rule for iterates along an orbit and positive Lyapunov
  exponents from an invariant expanding cone.
* `hasFDerivAt_bcnfLeft`, `hasFDerivAt_bcnfRight`, `bcnfMap_hasFDerivAt_of_neg`,
  `bcnfMap_hasFDerivAt_of_pos`, `bcnfMap_hasFDerivAt_of_ne_zero`,
  `bcnfMap_positive_lyapunov_of_orbit_avoids_Sigma_with_factor`,
  `bcnfMap_positive_lyapunov_of_orbit_avoids_Sigma`: Fréchet derivatives and positive Lyapunov
  exponents for BCNF orbits avoiding the switching manifold `Σ`.
* `isTrappingRegion_of_uniform_close`: persistence of a trapping region under uniform
  perturbations.
* `isTrappingRegion_conj_openPartialHomeomorph`,
  `fderiv_symm_comp_fderiv_openPartialHomeomorph`,
  `exists_fderiv_bounds_of_contDiffOn_openPartialHomeomorph`, `positive_lyapunov_conj`:
  transfer of trapping regions, attractors, and positive Lyapunov exponents under local `C¹`
  conjugacies.
* `exists_fixedPoint_near_of_c1_small`: existence of a fixed point near a hyperbolic linear fixed
  point under small `C¹` perturbations.

## Source correspondence

* `\label{eq:mainProof1}`, `\label{eq:mainProof2}`: `upperLyapunovExp`,
  `upperLyapunovExp_ge_of_growth`, `hasFDerivAt_iterate_of_orbit`,
  `positive_lyapunov_of_cone_orbit`, `bcnfMap_positive_lyapunov_of_orbit_avoids_Sigma`.
* `\label{df:trappingRegion}`: `isTrappingRegion_of_uniform_close`,
  `isTrappingRegion_conj_openPartialHomeomorph`.
* `\label{th:hots}`: `positive_lyapunov_conj`, `exists_fixedPoint_near_of_c1_small`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2410_22563

/-! ### Directional Upper Lyapunov Exponent and Cone-Expansion Criterion -/

/-- Directional upper Lyapunov exponent `limsup_{k → ∞} (1 / k) log ‖D(F^k)(x) v‖`
(`\label{eq:mainProof1}`). -/
noncomputable def upperLyapunovExp {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Filter.limsup (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log ‖fderiv ℝ (F^[k]) x v‖) Filter.atTop

lemma upperLyapunovExp_def {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x v : EuclideanSpace ℝ (Fin n)) :
    upperLyapunovExp F x v =
      Filter.limsup (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log ‖fderiv ℝ (F^[k]) x v‖)
        Filter.atTop := by
  rfl

/-- Guarded lower bound on `upperLyapunovExp` under two-sided exponential growth bounds on
`‖D(F^k)(x) v‖` (`\label{eq:mainProof1}`). -/
lemma upperLyapunovExp_ge_of_growth {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x v : EuclideanSpace ℝ (Fin n)} {c M C₁ C₂ : ℝ}
    (hc : 1 < c) (hM : 1 ≤ M) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hlow : ∀ k : ℕ, 1 ≤ k → C₁ * c ^ k ≤ ‖fderiv ℝ (F^[k]) x v‖)
    (hhigh : ∀ k : ℕ, 1 ≤ k → ‖fderiv ℝ (F^[k]) x v‖ ≤ C₂ * M ^ k) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log ‖fderiv ℝ (F^[k]) x v‖) ∧
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log ‖fderiv ℝ (F^[k]) x v‖) ∧
    Real.log c ≤ upperLyapunovExp F x v := by
  let u : ℕ → ℝ := fun k ↦ (1 / (k : ℝ)) * Real.log ‖fderiv ℝ (F^[k]) x v‖
  have hc0 : 0 < c := by linarith
  have hM0 : 0 < M := by linarith
  have hbounds : ∀ k : ℕ, 1 ≤ k →
      Real.log c + Real.log C₁ / (k : ℝ) ≤ u k ∧
        u k ≤ Real.log M + Real.log C₂ / (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlow_pos : 0 < C₁ * c ^ k := mul_pos hC₁ (pow_pos hc0 k)
    have hnorm_pos : 0 < ‖fderiv ℝ (F^[k]) x v‖ := lt_of_lt_of_le hlow_pos (hlow k hk)
    have hlog_low : Real.log (C₁ * c ^ k) ≤ Real.log ‖fderiv ℝ (F^[k]) x v‖ :=
      Real.log_le_log hlow_pos (hlow k hk)
    have hlog_high : Real.log ‖fderiv ℝ (F^[k]) x v‖ ≤ Real.log (C₂ * M ^ k) :=
      Real.log_le_log hnorm_pos (hhigh k hk)
    rw [Real.log_mul hC₁.ne' (pow_pos hc0 k).ne', Real.log_pow] at hlog_low
    rw [Real.log_mul hC₂.ne' (pow_pos hM0 k).ne', Real.log_pow] at hlog_high
    have h1k_pos : 0 < 1 / (k : ℝ) := one_div_pos.mpr hk_pos
    have hmul_low := mul_le_mul_of_nonneg_left hlog_low h1k_pos.le
    have hmul_high := mul_le_mul_of_nonneg_left hlog_high h1k_pos.le
    have hrew1 : (1 / (k : ℝ)) * (Real.log C₁ + (k : ℝ) * Real.log c) =
        Real.log c + Real.log C₁ / (k : ℝ) := by
      field_simp [hk_pos.ne']
      ring
    have hrew2 : (1 / (k : ℝ)) * (Real.log C₂ + (k : ℝ) * Real.log M) =
        Real.log M + Real.log C₂ / (k : ℝ) := by
      field_simp [hk_pos.ne']
      ring
    rw [hrew1] at hmul_low
    rw [hrew2] at hmul_high
    exact ⟨hmul_low, hmul_high⟩
  have hub : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u := by
    refine ⟨Real.log M + |Real.log C₂|, Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hdiv : Real.log C₂ / (k : ℝ) ≤ |Real.log C₂| := by
      calc
        Real.log C₂ / (k : ℝ) ≤ |Real.log C₂| / (k : ℝ) :=
          div_le_div_of_nonneg_right (le_abs_self _) hk_pos.le
        _ ≤ |Real.log C₂| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hk_ge1
        _ = |Real.log C₂| := div_one _
    change u k ≤ Real.log M + |Real.log C₂|
    linarith [(hbounds k hk).2]
  have hge_ev : ∀ᶠ k : ℕ in Filter.atTop, Real.log c - |Real.log C₁| ≤ u k := by
    refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hdiv : -|Real.log C₁| ≤ Real.log C₁ / (k : ℝ) := by
      have h1 : |Real.log C₁| / (k : ℝ) ≤ |Real.log C₁| := by
        calc
          |Real.log C₁| / (k : ℝ) ≤ |Real.log C₁| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hk_ge1
          _ = |Real.log C₁| := div_one _
      have h2 : -|Real.log C₁| / (k : ℝ) ≤ Real.log C₁ / (k : ℝ) :=
        div_le_div_of_nonneg_right (neg_abs_le _) hk_pos.le
      rw [neg_div] at h2
      linarith
    linarith [(hbounds k hk).1]
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u := by
    refine ⟨Real.log c - |Real.log C₁|, fun a ha ↦ ?_⟩
    rcases (hge_ev.and ha).exists with ⟨k, hk1, hk2⟩
    exact hk1.trans hk2
  have hle : Real.log c ≤ upperLyapunovExp F x v := by
    rw [upperLyapunovExp_def]
    refine Filter.le_limsup_of_le hub fun b hb ↦ ?_
    by_contra hlt
    push Not at hlt
    set ε : ℝ := Real.log c - b
    have hε : 0 < ε := sub_pos.mpr hlt
    rcases Filter.eventually_atTop.mp hb with ⟨N, hN⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (|Real.log C₁| / ε)
    let k : ℕ := max (max N 1) (K + 1)
    have hkN : N ≤ k := le_trans (le_max_left N 1) (le_max_left _ _)
    have hk1 : 1 ≤ k := le_trans (le_max_right N 1) (le_max_left _ _)
    have hkK : K < k := lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_right _ _)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hK_lt_k : |Real.log C₁| / ε < (k : ℝ) :=
      lt_trans hK (by exact_mod_cast hkK)
    have hdiv_lt : |Real.log C₁| / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hk_pos]
      have hmul := (div_lt_iff₀ hε).mp hK_lt_k
      linarith
    have hneg_le : -(|Real.log C₁| / (k : ℝ)) ≤ Real.log C₁ / (k : ℝ) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (neg_abs_le _) hk_pos.le
    have huk_lb := (hbounds k hk1).1
    have huk_ub := hN k hkN
    linarith
  exact ⟨hub, hcob, hle⟩

/-- Positive lower bound on `upperLyapunovExp` under two-sided exponential growth bounds with
expansion factor `c > 1` (`\label{eq:mainProof1}`). -/
lemma upperLyapunovExp_pos_of_growth {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x v : EuclideanSpace ℝ (Fin n)} {c M C₁ C₂ : ℝ}
    (hc : 1 < c) (hM : 1 ≤ M) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hlow : ∀ k : ℕ, 1 ≤ k → C₁ * c ^ k ≤ ‖fderiv ℝ (F^[k]) x v‖)
    (hhigh : ∀ k : ℕ, 1 ≤ k → ‖fderiv ℝ (F^[k]) x v‖ ≤ C₂ * M ^ k) :
    0 < upperLyapunovExp F x v :=
  lt_of_lt_of_le (Real.log_pos hc)
    (upperLyapunovExp_ge_of_growth hc hM hC₁ hC₂ hlow hhigh).2.2

/-- Chain rule for iterates `F^[k]` along an orbit `j ↦ F^[j] x` (`\label{eq:mainProof2}`). -/
lemma hasFDerivAt_iterate_of_orbit {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    {D : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hD : ∀ j : ℕ, HasFDerivAt F (D j) (F^[j] x)) :
    ∀ k : ℕ,
      HasFDerivAt (F^[k])
        (Nat.rec (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
          (fun j acc ↦ (D j).comp acc) k) x
  | 0 => hasFDerivAt_id x
  | k + 1 => by
      rw [Function.iterate_succ']
      exact (hD k).comp x (hasFDerivAt_iterate_of_orbit hD k)

/-- Cone invariance and two-sided exponential bounds on `fderiv ℝ (F^[k]) x v` along an orbit
whose differentials preserve and expand a cone `Ψ` (`\label{eq:mainProof2}`). -/
lemma fderiv_iterate_cone_bounds_of_orbit {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    {Ψ : Set (EuclideanSpace ℝ (Fin n))}
    {c M : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hD : ∀ j : ℕ, ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt F L (F^[j] x) ∧
      ‖L‖ ≤ M ∧
      (∀ v ∈ Ψ, L v ∈ Ψ ∧ c * ‖v‖ ≤ ‖L v‖)) :
    (∀ k : ℕ, DifferentiableAt ℝ (F^[k]) x) ∧
    ∀ v ∈ Ψ, ∀ k : ℕ,
      fderiv ℝ (F^[k]) x v ∈ Ψ ∧
      c ^ k * ‖v‖ ≤ ‖fderiv ℝ (F^[k]) x v‖ ∧
      ‖fderiv ℝ (F^[k]) x v‖ ≤ M ^ k * ‖v‖ := by
  let D : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (hD j).choose
  have hD_deriv : ∀ j : ℕ, HasFDerivAt F (D j) (F^[j] x) := fun j ↦ (hD j).choose_spec.1
  have hD_norm : ∀ j : ℕ, ‖D j‖ ≤ M := fun j ↦ (hD j).choose_spec.2.1
  have hD_cone : ∀ j : ℕ, ∀ v ∈ Ψ, D j v ∈ Ψ ∧ c * ‖v‖ ≤ ‖D j v‖ :=
    fun j ↦ (hD j).choose_spec.2.2
  let P : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun k ↦ Nat.rec (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      (fun j acc ↦ (D j).comp acc) k
  have hP_deriv : ∀ k : ℕ, HasFDerivAt (F^[k]) (P k) x :=
    hasFDerivAt_iterate_of_orbit hD_deriv
  have hP_eq : ∀ k : ℕ, fderiv ℝ (F^[k]) x = P k := fun k ↦ (hP_deriv k).fderiv
  refine ⟨fun k ↦ (hP_deriv k).differentiableAt, fun v hv k ↦ ?_⟩
  rw [hP_eq k]
  induction k with
  | zero =>
      simp [P, hv]
  | succ k ih =>
      rcases ih with ⟨hmem, hlow, hhigh⟩
      have hstep : P (k + 1) v = D k (P k v) := rfl
      rw [hstep]
      rcases hD_cone k (P k v) hmem with ⟨hmem', hlow'⟩
      refine ⟨hmem', ?_, ?_⟩
      · calc
          c ^ (k + 1) * ‖v‖ = c * (c ^ k * ‖v‖) := by rw [pow_succ']; ring
          _ ≤ c * ‖P k v‖ := mul_le_mul_of_nonneg_left hlow hc
          _ ≤ ‖D k (P k v)‖ := hlow'
      · calc
          ‖D k (P k v)‖ ≤ ‖D k‖ * ‖P k v‖ := (D k).le_opNorm (P k v)
          _ ≤ M * (M ^ k * ‖v‖) := mul_le_mul (hD_norm k) hhigh (norm_nonneg _) hM
          _ = M ^ (k + 1) * ‖v‖ := by rw [pow_succ']; ring

/-- General cone-expansion criterion for positivity of the upper Lyapunov exponent along an orbit
(`\label{eq:mainProof1}`, `\label{eq:mainProof2}`). -/
theorem positive_lyapunov_of_cone_orbit {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    {Ψ : Set (EuclideanSpace ℝ (Fin n))}
    {c M : ℝ} (hc : 1 < c) (hM : 1 ≤ M)
    (hD : ∀ j : ℕ, ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt F L (F^[j] x) ∧
      ‖L‖ ≤ M ∧
      (∀ v ∈ Ψ, L v ∈ Ψ ∧ c * ‖v‖ ≤ ‖L v‖)) :
    (∀ k : ℕ, DifferentiableAt ℝ (F^[k]) x) ∧
    ∀ v ∈ Ψ, v ≠ 0 →
      (∀ k : ℕ, 1 ≤ k → c ^ k * ‖v‖ ≤ ‖fderiv ℝ (F^[k]) x v‖) ∧
      Real.log c ≤ upperLyapunovExp F x v ∧
      0 < upperLyapunovExp F x v := by
  have hc0 : 0 ≤ c := by linarith
  have hM0 : 0 ≤ M := by linarith
  rcases fderiv_iterate_cone_bounds_of_orbit hc0 hM0 hD with ⟨hdiff, hbounds⟩
  refine ⟨hdiff, fun v hv hv0 ↦ ?_⟩
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hlow : ∀ k : ℕ, 1 ≤ k → ‖v‖ * c ^ k ≤ ‖fderiv ℝ (F^[k]) x v‖ := by
    intro k _
    rw [mul_comm]
    exact (hbounds v hv k).2.1
  have hhigh : ∀ k : ℕ, 1 ≤ k → ‖fderiv ℝ (F^[k]) x v‖ ≤ ‖v‖ * M ^ k := by
    intro k _
    rw [mul_comm]
    exact (hbounds v hv k).2.2
  have hlyap := upperLyapunovExp_ge_of_growth hc hM hnorm_pos hnorm_pos hlow hhigh
  exact ⟨fun k _ ↦ (hbounds v hv k).2.1, hlyap.2.2,
    lt_of_lt_of_le (Real.log_pos hc) hlyap.2.2⟩

/-- Fréchet derivative of the left BCNF affine piece `f_L`. -/
lemma hasFDerivAt_bcnfLeft {n : ℕ} (aL : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (bcnfLeft aL) (matVecCLM (bcnfMatrix aL)) x := by
  have hfun : bcnfLeft aL = fun y ↦ matVecCLM (bcnfMatrix aL) y + bcnfVec n := by
    funext y
    rw [bcnfLeft_def, matVecCLM_apply]
  rw [hfun]
  have hadd := (matVecCLM (bcnfMatrix aL)).hasFDerivAt.fun_add (hasFDerivAt_const (bcnfVec n) x)
  rwa [add_zero] at hadd

/-- Fréchet derivative of the right BCNF affine piece `f_R`. -/
lemma hasFDerivAt_bcnfRight {n : ℕ} (aR : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (bcnfRight aR) (matVecCLM (bcnfMatrix aR)) x := by
  have hfun : bcnfRight aR = fun y ↦ matVecCLM (bcnfMatrix aR) y + bcnfVec n := by
    funext y
    rw [bcnfRight_def, matVecCLM_apply]
  rw [hfun]
  have hadd := (matVecCLM (bcnfMatrix aR)).hasFDerivAt.fun_add (hasFDerivAt_const (bcnfVec n) x)
  rwa [add_zero] at hadd

/-- In the open left half-space `x₁ < 0`, the BCNF map has Fréchet derivative `A_L`. -/
lemma bcnfMap_hasFDerivAt_of_neg {n : ℕ} (aL aR : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : firstCoord x < 0) :
    HasFDerivAt (bcnfMap aL aR) (matVecCLM (bcnfMatrix aL)) x := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | firstCoord y < 0} :=
    isOpen_lt (continuous_firstCoord n) continuous_const
  have hev : bcnfMap aL aR =ᶠ[𝓝 x] bcnfLeft aL := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact bcnfMap_of_firstCoord_le_zero aL aR hy.le
  exact (hasFDerivAt_bcnfLeft aL x).congr_of_eventuallyEq hev

/-- In the open right half-space `0 < x₁`, the BCNF map has Fréchet derivative `A_R`. -/
lemma bcnfMap_hasFDerivAt_of_pos {n : ℕ} (aL aR : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 < firstCoord x) :
    HasFDerivAt (bcnfMap aL aR) (matVecCLM (bcnfMatrix aR)) x := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | 0 < firstCoord y} :=
    isOpen_lt continuous_const (continuous_firstCoord n)
  have hev : bcnfMap aL aR =ᶠ[𝓝 x] bcnfRight aR := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact bcnfMap_of_firstCoord_nonneg aL aR hy.le
  exact (hasFDerivAt_bcnfRight aR x).congr_of_eventuallyEq hev

/-- Off the switching manifold `Σ`, the BCNF map is Fréchet differentiable with derivative `A_L`
when `x₁ < 0` and `A_R` when `0 < x₁`. -/
lemma bcnfMap_hasFDerivAt_of_ne_zero {n : ℕ} (aL aR : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ switchingManifold n) :
    HasFDerivAt (bcnfMap aL aR)
      (matVecCLM (if firstCoord x < 0 then bcnfMatrix aL else bcnfMatrix aR)) x := by
  have hne : firstCoord x ≠ 0 := by
    rwa [mem_switchingManifold_iff] at hx
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · simp only [hneg, ↓reduceIte]
    exact bcnfMap_hasFDerivAt_of_neg aL aR hneg
  · have hnot : ¬ firstCoord x < 0 := not_lt.mpr hpos.le
    simp only [hnot, ↓reduceIte]
    exact bcnfMap_hasFDerivAt_of_pos aL aR hpos

/-- Explicit-factor positive Lyapunov exponent for any BCNF orbit avoiding the switching manifold
`Σ` when `Ψ` is invariant and expanding with factor `c > 1` for `{A_L, A_R}`
(`\label{eq:mainProof1}`, `\label{eq:mainProof2}`). -/
theorem bcnfMap_positive_lyapunov_of_orbit_avoids_Sigma_with_factor {n : ℕ}
    {aL aR : Fin n → ℝ} {Ψ : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hc : 1 < c)
    (hinv : IsInvariantCone {bcnfMatrix aL, bcnfMatrix aR} Ψ)
    (hexp : ∀ A ∈ ({bcnfMatrix aL, bcnfMatrix aR} : Set (Matrix (Fin n) (Fin n) ℝ)),
      ∀ v ∈ Ψ, c * ‖v‖ ≤ ‖matVec A v‖)
    (horbit : ∀ j : ℕ, (bcnfMap aL aR)^[j] x ∉ switchingManifold n) :
    (∀ k : ℕ, DifferentiableAt ℝ ((bcnfMap aL aR)^[k]) x) ∧
    ∀ v ∈ Ψ, v ≠ 0 →
      (∀ k : ℕ, 1 ≤ k → c ^ k * ‖v‖ ≤ ‖fderiv ℝ ((bcnfMap aL aR)^[k]) x v‖) ∧
      Real.log c ≤ upperLyapunovExp (bcnfMap aL aR) x v ∧
      0 < upperLyapunovExp (bcnfMap aL aR) x v := by
  let M : ℝ := max 1 (max ‖matVecCLM (bcnfMatrix aL)‖ ‖matVecCLM (bcnfMatrix aR)‖)
  have hM : 1 ≤ M := le_max_left _ _
  have hinv_map := ((isInvariantCone_def ..).mp hinv).2
  refine positive_lyapunov_of_cone_orbit hc hM fun j ↦ ?_
  have hj := horbit j
  let A : Matrix (Fin n) (Fin n) ℝ :=
    if firstCoord ((bcnfMap aL aR)^[j] x) < 0 then bcnfMatrix aL else bcnfMatrix aR
  have hA_mem : A ∈ ({bcnfMatrix aL, bcnfMatrix aR} : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    dsimp only [A]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hA_norm : ‖matVecCLM A‖ ≤ M := by
    dsimp only [A, M]
    split_ifs
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨matVecCLM A, bcnfMap_hasFDerivAt_of_ne_zero aL aR hj, hA_norm, fun v hv ↦ ?_⟩
  rw [matVecCLM_apply]
  exact ⟨hinv_map A hA_mem v hv, hexp A hA_mem v hv⟩

/-- Positive Lyapunov exponent for any BCNF orbit avoiding the switching manifold `Σ` when `Ψ` is
an invariant expanding cone for `{A_L, A_R}`
(`\label{eq:mainProof1}`, `\label{eq:mainProof2}`). -/
theorem bcnfMap_positive_lyapunov_of_orbit_avoids_Sigma {n : ℕ}
    {aL aR : Fin n → ℝ} {Ψ : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)}
    (hinv : IsInvariantCone {bcnfMatrix aL, bcnfMatrix aR} Ψ)
    (hexp : IsExpandingCone {bcnfMatrix aL, bcnfMatrix aR} Ψ)
    (horbit : ∀ j : ℕ, (bcnfMap aL aR)^[j] x ∉ switchingManifold n) :
    ∃ c > 1,
      (∀ k : ℕ, DifferentiableAt ℝ ((bcnfMap aL aR)^[k]) x) ∧
      ∀ v ∈ Ψ, v ≠ 0 →
        (∀ k : ℕ, 1 ≤ k → c ^ k * ‖v‖ ≤ ‖fderiv ℝ ((bcnfMap aL aR)^[k]) x v‖) ∧
        Real.log c ≤ upperLyapunovExp (bcnfMap aL aR) x v ∧
        0 < upperLyapunovExp (bcnfMap aL aR) x v := by
  rcases ((isExpandingCone_def ..).mp hexp).2 with ⟨c, hc, hcexp⟩
  exact ⟨c, hc,
    bcnfMap_positive_lyapunov_of_orbit_avoids_Sigma_with_factor hc hinv hcexp horbit⟩

/-! ### Trapping Region Persistence Under Uniform Perturbations -/

/-- A trapping region `S` of a continuous map `f` persists as a trapping region for every map `q`
sufficiently uniformly close to `f` on `S` (`\label{df:trappingRegion}`). -/
theorem isTrappingRegion_of_uniform_close {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hf : Continuous f) (hS : IsTrappingRegion f S) :
    ∃ ε > 0, ∀ q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∀ x ∈ S, ‖q x - f x‖ < ε) → IsTrappingRegion q S := by
  rcases (isTrappingRegion_def f S).mp hS with ⟨hS_ne, hS_comp, hS_map⟩
  have hfS_comp : IsCompact (f '' S) := hS_comp.image hf
  rcases hfS_comp.exists_thickening_subset_open isOpen_interior hS_map with ⟨ε, hε, hthick⟩
  refine ⟨ε, hε, fun q hq ↦ (isTrappingRegion_def q S).mpr ⟨hS_ne, hS_comp, ?_⟩⟩
  rintro y ⟨x, hx, rfl⟩
  apply hthick
  rw [Metric.mem_thickening_iff]
  refine ⟨f x, Set.mem_image_of_mem f hx, ?_⟩
  rw [dist_eq_norm]
  exact hq x hx

/-! ### Trapping Region and Positive Lyapunov Exponent Transfer Under Local `C¹` Conjugacy -/

/-- A trapping region and its attractor transfer under a local homeomorphism conjugacy defined on
a neighborhood of the trapping region (`\label{df:trappingRegion}`). -/
theorem isTrappingRegion_conj_openPartialHomeomorph {n : ℕ}
    {q g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hS : IsTrappingRegion q S)
    (hS_sub : S ⊆ ψ.source)
    (hconj : ∀ u ∈ S, g (ψ u) = ψ (q u)) :
    IsTrappingRegion g (ψ '' S) ∧
      trappingAttractor g (ψ '' S) = ψ '' trappingAttractor q S := by
  rcases (isTrappingRegion_def q S).mp hS with ⟨hS_ne, hS_comp, hS_map⟩
  have hS_inv : q '' S ⊆ S := hS_map.trans interior_subset
  have himg_of_sub : ∀ {A : Set (EuclideanSpace ℝ (Fin n))}, A ⊆ S →
      g '' (ψ '' A) = ψ '' (q '' A) := by
    intro A hA
    ext y
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, (hconj u (hA hu)).symm⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, hconj u (hA hu)⟩
  have htrap : IsTrappingRegion g (ψ '' S) := by
    rw [isTrappingRegion_def]
    refine ⟨hS_ne.image ψ, hS_comp.image_of_continuousOn (ψ.continuousOn.mono hS_sub), ?_⟩
    rw [himg_of_sub Set.Subset.rfl]
    have hopen : IsOpen (ψ '' interior S) :=
      (ψ.isOpen_image_iff_of_subset_source (interior_subset.trans hS_sub)).mpr isOpen_interior
    have hint : ψ '' interior S ⊆ interior (ψ '' S) :=
      interior_maximal (Set.image_mono interior_subset) hopen
    exact (Set.image_mono hS_map).trans hint
  have hiter_sub : ∀ k : ℕ, (q^[k]) '' S ⊆ S := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        rw [Function.iterate_succ', Set.image_comp]
        exact (Set.image_mono ih).trans hS_inv
  have hiter_img : ∀ k : ℕ, (g^[k]) '' (ψ '' S) = ψ '' ((q^[k]) '' S) := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k ih =>
        rw [Function.iterate_succ', Set.image_comp, ih, himg_of_sub (hiter_sub k),
          Function.iterate_succ', Set.image_comp]
  have hattr : trappingAttractor g (ψ '' S) = ψ '' trappingAttractor q S := by
    rw [trappingAttractor_def, trappingAttractor_def]
    refine Set.Subset.antisymm ?_ ?_
    · intro y hy
      rw [Set.mem_iInter] at hy
      have hy0 : y ∈ ψ '' S := by
        simpa [hiter_img 0] using hy 0
      rcases hy0 with ⟨u, huS, rfl⟩
      refine ⟨u, Set.mem_iInter.mpr fun k ↦ ?_, rfl⟩
      have hyk := hy k
      rw [hiter_img k] at hyk
      rcases hyk with ⟨u', hu'k, hu'eq⟩
      have heq : u' = u := ψ.injOn (hS_sub (hiter_sub k hu'k)) (hS_sub huS) hu'eq
      rwa [← heq]
    · rintro y ⟨u, hu, rfl⟩
      rw [Set.mem_iInter] at hu ⊢
      intro k
      rw [hiter_img k]
      exact Set.mem_image_of_mem ψ (hu k)
  exact ⟨htrap, hattr⟩

/-- Chain-rule inverse derivative identity `D(ψ⁻¹)(ψ(u)) ∘ Dψ(u) = id` for an
`OpenPartialHomeomorph` differentiable at `u` with inverse differentiable at `ψ(u)`. -/
lemma fderiv_symm_comp_fderiv_openPartialHomeomorph {n : ℕ}
    (ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_src : U ⊆ ψ.source)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ U)
    (hψ_diff : DifferentiableAt ℝ ψ u)
    (hψ_inv_diff : DifferentiableAt ℝ ψ.symm (ψ u)) :
    (fderiv ℝ ψ.symm (ψ u)).comp (fderiv ℝ ψ u) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  have hcomp : HasFDerivAt (ψ.symm ∘ ψ) ((fderiv ℝ ψ.symm (ψ u)).comp (fderiv ℝ ψ u)) u :=
    hψ_inv_diff.hasFDerivAt.comp u hψ_diff.hasFDerivAt
  have hev : id =ᶠ[𝓝 u] (ψ.symm ∘ ψ) := by
    filter_upwards [hU_open.mem_nhds hu] with z hz
    exact (ψ.left_inv (hU_src hz)).symm
  exact (hcomp.congr_of_eventuallyEq hev).unique (hasFDerivAt_id u)

/-- Uniform two-sided linear-derivative bounds on a compact subset `S ⊆ U ⊆ ψ.source` for a `C¹`
`OpenPartialHomeomorph` `ψ` with `C¹` inverse on `ψ '' U`. -/
lemma exists_fderiv_bounds_of_contDiffOn_openPartialHomeomorph {n : ℕ}
    (ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {S U : Set (EuclideanSpace ℝ (Fin n))}
    (hU_open : IsOpen U) (hSU : S ⊆ U) (hU_src : U ⊆ ψ.source)
    (hS_comp : IsCompact S)
    (hψ_cd : ContDiffOn ℝ 1 ψ U)
    (hψ_inv_cd : ContDiffOn ℝ 1 ψ.symm (ψ '' U)) :
    ∃ m_low > 0, ∃ M_high > 0,
      (∀ z ∈ S, ∀ w, m_low * ‖w‖ ≤ ‖fderiv ℝ ψ z w‖) ∧
      (∀ z ∈ S, ∀ w, ‖fderiv ℝ ψ z w‖ ≤ M_high * ‖w‖) := by
  have hψU_open : IsOpen (ψ '' U) :=
    (ψ.isOpen_image_iff_of_subset_source hU_src).mpr hU_open
  have hcont_fderiv : ContinuousOn (fderiv ℝ ψ) S :=
    (hψ_cd.continuousOn_fderiv_of_isOpen hU_open le_rfl).mono hSU
  have hcont_inv : ContinuousOn (fderiv ℝ ψ.symm) (ψ '' S) :=
    (hψ_inv_cd.continuousOn_fderiv_of_isOpen hψU_open le_rfl).mono (Set.image_mono hSU)
  have hbd_fwd : Bornology.IsBounded ((fderiv ℝ ψ) '' S) :=
    (hS_comp.image_of_continuousOn hcont_fderiv).isBounded
  rcases (Metric.isBounded_iff_subset_closedBall 0).mp hbd_fwd with ⟨C_fwd, hC_fwd⟩
  have hψS_comp : IsCompact (ψ '' S) :=
    hS_comp.image_of_continuousOn (ψ.continuousOn.mono (hSU.trans hU_src))
  have hbd_inv : Bornology.IsBounded ((fderiv ℝ ψ.symm) '' (ψ '' S)) :=
    (hψS_comp.image_of_continuousOn hcont_inv).isBounded
  rcases (Metric.isBounded_iff_subset_closedBall 0).mp hbd_inv with ⟨C_inv, hC_inv⟩
  let M_high : ℝ := max C_fwd 1
  let M_inv : ℝ := max C_inv 1
  have hM_high : 0 < M_high := lt_of_lt_of_le zero_lt_one (le_max_right C_fwd 1)
  have hM_inv : 0 < M_inv := lt_of_lt_of_le zero_lt_one (le_max_right C_inv 1)
  refine ⟨M_inv⁻¹, inv_pos.mpr hM_inv, M_high, hM_high, fun z hz w ↦ ?_, fun z hz w ↦ ?_⟩
  · have hψ_diff : DifferentiableAt ℝ ψ z :=
      (hψ_cd.differentiableOn one_ne_zero z (hSU hz)).differentiableAt (hU_open.mem_nhds (hSU hz))
    have hψ_inv_diff : DifferentiableAt ℝ ψ.symm (ψ z) :=
      (hψ_inv_cd.differentiableOn one_ne_zero (ψ z)
        (Set.mem_image_of_mem ψ (hSU hz))).differentiableAt
        (hψU_open.mem_nhds (Set.mem_image_of_mem ψ (hSU hz)))
    have hcomp :=
      fderiv_symm_comp_fderiv_openPartialHomeomorph ψ hU_open hU_src (hSU hz) hψ_diff hψ_inv_diff
    have hw_eq : fderiv ℝ ψ.symm (ψ z) (fderiv ℝ ψ z w) = w := by
      simpa using congrArg (fun L ↦ L w) hcomp
    have hnorm_inv : ‖fderiv ℝ ψ.symm (ψ z)‖ ≤ M_inv := by
      have hmem := hC_inv (Set.mem_image_of_mem (fderiv ℝ ψ.symm) (Set.mem_image_of_mem ψ hz))
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left C_inv 1)
    have hw_le : ‖w‖ ≤ M_inv * ‖fderiv ℝ ψ z w‖ := by
      calc
        ‖w‖ = ‖fderiv ℝ ψ.symm (ψ z) (fderiv ℝ ψ z w)‖ := by rw [hw_eq]
        _ ≤ ‖fderiv ℝ ψ.symm (ψ z)‖ * ‖fderiv ℝ ψ z w‖ :=
            (fderiv ℝ ψ.symm (ψ z)).le_opNorm _
        _ ≤ M_inv * ‖fderiv ℝ ψ z w‖ :=
            mul_le_mul_of_nonneg_right hnorm_inv (norm_nonneg _)
    calc
      M_inv⁻¹ * ‖w‖ ≤ M_inv⁻¹ * (M_inv * ‖fderiv ℝ ψ z w‖) :=
        mul_le_mul_of_nonneg_left hw_le (inv_nonneg.mpr hM_inv.le)
      _ = ‖fderiv ℝ ψ z w‖ := by
        rw [← mul_assoc, inv_mul_cancel₀ hM_inv.ne', one_mul]
  · have hnorm_fwd : ‖fderiv ℝ ψ z‖ ≤ M_high := by
      have hmem := hC_fwd (Set.mem_image_of_mem (fderiv ℝ ψ) hz)
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left C_fwd 1)
    calc
      ‖fderiv ℝ ψ z w‖ ≤ ‖fderiv ℝ ψ z‖ * ‖w‖ := (fderiv ℝ ψ z).le_opNorm w
      _ ≤ M_high * ‖w‖ := mul_le_mul_of_nonneg_right hnorm_fwd (norm_nonneg w)

/-- Transfer of differentiability and positive upper Lyapunov exponent under a local `C¹`
conjugacy `g ∘ ψ = ψ ∘ q` on an open neighborhood `U` of a forward-invariant set `S`
(`\label{th:hots}`). -/
theorem positive_lyapunov_conj {n : ℕ}
    {q g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S U : Set (EuclideanSpace ℝ (Fin n))}
    (ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (hU_open : IsOpen U) (hSU : S ⊆ U) (hU_src : U ⊆ ψ.source)
    (hq_cont : Continuous q) (hS_inv : q '' S ⊆ S)
    (hconj : ∀ z ∈ U, g (ψ z) = ψ (q z))
    (hψ_diff : ∀ z ∈ U, DifferentiableAt ℝ ψ z)
    (hψ_inv_diff : ∀ w ∈ ψ '' U, DifferentiableAt ℝ ψ.symm w)
    {m_low M_high : ℝ} (hm_low : 0 < m_low) (hM_high : 0 < M_high)
    (hDψ_low : ∀ z ∈ S, ∀ w, m_low * ‖w‖ ≤ ‖fderiv ℝ ψ z w‖)
    (hDψ_high : ∀ z ∈ S, ∀ w, ‖fderiv ℝ ψ z w‖ ≤ M_high * ‖w‖)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ S) (hv : v ≠ 0)
    {c M : ℝ} (hc : 1 < c) (hM : 1 ≤ M)
    (hq_diff : ∀ k : ℕ, DifferentiableAt ℝ (q^[k]) u)
    (hq_low : ∀ k : ℕ, 1 ≤ k → c ^ k * ‖v‖ ≤ ‖fderiv ℝ (q^[k]) u v‖)
    (hq_high : ∀ k : ℕ, 1 ≤ k → ‖fderiv ℝ (q^[k]) u v‖ ≤ M ^ k * ‖v‖) :
    let y := ψ u
    let w := fderiv ℝ ψ u v
    w ≠ 0 ∧
    (∀ k : ℕ, DifferentiableAt ℝ (g^[k]) y) ∧
    Real.log c ≤ upperLyapunovExp g y w ∧
    0 < upperLyapunovExp g y w := by
  intro y w
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw_ne : w ≠ 0 := by
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (mul_pos hm_low hv_pos) (hDψ_low u hu v)
    exact norm_pos_iff.mp hw_pos
  have hu_orb : ∀ k : ℕ, q^[k] u ∈ S := by
    intro k
    induction k with
    | zero => exact hu
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hS_inv (Set.mem_image_of_mem q ih)
  let V : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ ⋂ j ∈ Finset.range (k + 1), (q^[j]) ⁻¹' U
  have hV_open : ∀ k : ℕ, IsOpen (V k) := fun k ↦
    Set.Finite.isOpen_biInter (Finset.finite_toSet _) fun j _ ↦
      hU_open.preimage (hq_cont.iterate j)
  have hu_V : ∀ k : ℕ, u ∈ V k := fun k ↦
    Set.mem_iInter₂.mpr fun j _ ↦ hSU (hu_orb j)
  have hV_sub_U : ∀ k : ℕ, V k ⊆ U := by
    intro k z hz
    have h0 := Set.mem_iInter₂.mp hz 0 (Finset.mem_range.mpr (Nat.succ_pos k))
    simpa using h0
  have hV_conj : ∀ k : ℕ, ∀ z ∈ V k, g^[k] (ψ z) = ψ (q^[k] z) := by
    intro k
    induction k with
    | zero =>
        intro z _
        rfl
    | succ k ih =>
        intro z hz
        have hz_prev : z ∈ V k := Set.mem_iInter₂.mpr fun j hj ↦
          Set.mem_iInter₂.mp hz j
            (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
        have hzk : q^[k] z ∈ U :=
          Set.mem_iInter₂.mp hz k (Finset.mem_range.mpr (by omega))
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih z hz_prev,
          hconj (q^[k] z) hzk]
  have hy_mem : y ∈ ψ '' U := Set.mem_image_of_mem ψ (hSU hu)
  have hψinv_y : ψ.symm y = u := ψ.left_inv (hU_src (hSU hu))
  have hinv_id : fderiv ℝ ψ.symm y w = v := by
    have hcomp := fderiv_symm_comp_fderiv_openPartialHomeomorph ψ hU_open hU_src (hSU hu)
      (hψ_diff u (hSU hu)) (hψ_inv_diff y hy_mem)
    simpa [y, w] using congrArg (fun L ↦ L v) hcomp
  have hg_fderiv : ∀ k : ℕ,
      HasFDerivAt (g^[k])
        ((fderiv ℝ ψ (q^[k] u)).comp ((fderiv ℝ (q^[k]) u).comp (fderiv ℝ ψ.symm y))) y := by
    intro k
    have hWk_open : IsOpen (ψ '' V k) :=
      (ψ.isOpen_image_iff_of_subset_source ((hV_sub_U k).trans hU_src)).mpr (hV_open k)
    have hy_Wk : y ∈ ψ '' V k := Set.mem_image_of_mem ψ (hu_V k)
    have hev : g^[k] =ᶠ[𝓝 y] fun y' ↦ ψ (q^[k] (ψ.symm y')) := by
      filter_upwards [hWk_open.mem_nhds hy_Wk] with y' hy'
      rcases hy' with ⟨z, hz, rfl⟩
      have hleft : ψ.symm (ψ z) = z := ψ.left_inv (hU_src (hV_sub_U k hz))
      rw [hleft]
      exact hV_conj k z hz
    have h1 : HasFDerivAt (fun y' ↦ q^[k] (ψ.symm y'))
        ((fderiv ℝ (q^[k]) u).comp (fderiv ℝ ψ.symm y)) y := by
      have hq_at : HasFDerivAt (q^[k]) (fderiv ℝ (q^[k]) u) (ψ.symm y) := by
        rw [hψinv_y]
        exact (hq_diff k).hasFDerivAt
      exact hq_at.comp y (hψ_inv_diff y hy_mem).hasFDerivAt
    have h2 : HasFDerivAt (fun y' ↦ ψ (q^[k] (ψ.symm y')))
        ((fderiv ℝ ψ (q^[k] u)).comp ((fderiv ℝ (q^[k]) u).comp (fderiv ℝ ψ.symm y))) y := by
      have hψ_at : HasFDerivAt ψ (fderiv ℝ ψ (q^[k] u)) (q^[k] (ψ.symm y)) := by
        rw [hψinv_y]
        exact (hψ_diff (q^[k] u) (hSU (hu_orb k))).hasFDerivAt
      exact hψ_at.comp y h1
    exact h2.congr_of_eventuallyEq hev
  have hderiv_apply : ∀ k : ℕ,
      fderiv ℝ (g^[k]) y w = fderiv ℝ ψ (q^[k] u) (fderiv ℝ (q^[k]) u v) := by
    intro k
    rw [(hg_fderiv k).fderiv]
    simp [hinv_id]
  have hg_low : ∀ k : ℕ, 1 ≤ k → (m_low * ‖v‖) * c ^ k ≤ ‖fderiv ℝ (g^[k]) y w‖ := by
    intro k hk
    rw [hderiv_apply k]
    calc
      (m_low * ‖v‖) * c ^ k = m_low * (c ^ k * ‖v‖) := by ring
      _ ≤ m_low * ‖fderiv ℝ (q^[k]) u v‖ := mul_le_mul_of_nonneg_left (hq_low k hk) hm_low.le
      _ ≤ ‖fderiv ℝ ψ (q^[k] u) (fderiv ℝ (q^[k]) u v)‖ :=
        hDψ_low (q^[k] u) (hu_orb k) (fderiv ℝ (q^[k]) u v)
  have hg_high : ∀ k : ℕ, 1 ≤ k → ‖fderiv ℝ (g^[k]) y w‖ ≤ (M_high * ‖v‖) * M ^ k := by
    intro k hk
    rw [hderiv_apply k]
    calc
      ‖fderiv ℝ ψ (q^[k] u) (fderiv ℝ (q^[k]) u v)‖
        ≤ M_high * ‖fderiv ℝ (q^[k]) u v‖ :=
          hDψ_high (q^[k] u) (hu_orb k) (fderiv ℝ (q^[k]) u v)
      _ ≤ M_high * (M ^ k * ‖v‖) := mul_le_mul_of_nonneg_left (hq_high k hk) hM_high.le
      _ = (M_high * ‖v‖) * M ^ k := by ring
  have hlyap := upperLyapunovExp_ge_of_growth hc hM (mul_pos hm_low hv_pos)
    (mul_pos hM_high hv_pos) hg_low hg_high
  exact ⟨hw_ne, fun k ↦ (hg_fderiv k).differentiableAt, hlyap.2.2,
    lt_of_lt_of_le (Real.log_pos hc) hlyap.2.2⟩

/-! ### Perturbed Fixed Point Existence via Banach Fixed Point Theorem -/

/-- Existence of a fixed point of a `C¹`-small perturbation `q` inside `closedBall X rX` near a
fixed point `X` of the affine map `u ↦ A u + b` when `1 - A` is invertible (`\label{th:hots}`). -/
theorem exists_fixedPoint_near_of_c1_small {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {b X : EuclideanSpace ℝ (Fin n)}
    (hinv : IsUnit (1 - A).det)
    (hX : matVec A X + b = X)
    {rX : ℝ} (hrX : 0 < rX)
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hq_diff : ∀ u ∈ Metric.closedBall X rX, DifferentiableAt ℝ q u)
    (hderiv_close : ∀ u ∈ Metric.closedBall X rX,
      ‖fderiv ℝ q u - matVecCLM A‖ ≤ (2 * (‖matVecCLM (1 - A)⁻¹‖ + 1))⁻¹)
    (hval_close : ‖q X - (matVec A X + b)‖ ≤ rX / (2 * (‖matVecCLM (1 - A)⁻¹‖ + 1))) :
    ∃ X' ∈ Metric.closedBall X rX, q X' = X' := by
  let B : Matrix (Fin n) (Fin n) ℝ := (1 - A)⁻¹
  let D : ℝ := ‖matVecCLM B‖ + 1
  have hD_pos : 0 < D := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hB_le_D : ‖matVecCLM B‖ ≤ D := by
    dsimp only [D]
    linarith
  let T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ u + matVec B (q u - u)
  have hT_eq : ∀ u : EuclideanSpace ℝ (Fin n), T u = matVecCLM B (q u - matVecCLM A u) := by
    intro u
    have hu_id : u = matVec B (u - matVec A u) := by
      have h1 : matVec (1 - A) u = u - matVec A u := by
        have hsub := congrArg (fun L ↦ L u) (matVecCLM_sub (1 : Matrix (Fin n) (Fin n) ℝ) A)
        simpa [matVecCLM_apply, matVec_one] using hsub
      calc
        u = matVec 1 u := (matVec_one u).symm
        _ = matVec (B * (1 - A)) u := by rw [Matrix.nonsing_inv_mul (1 - A) hinv]
        _ = matVec B (matVec (1 - A) u) := matVec_mul B (1 - A) u
        _ = matVec B (u - matVec A u) := by rw [h1]
    calc
      T u = u + matVec B (q u - u) := rfl
      _ = matVec B (u - matVec A u) + matVec B (q u - u) :=
          congrArg (· + matVec B (q u - u)) hu_id
      _ = matVec B ((u - matVec A u) + (q u - u)) := (matVec_add B _ _).symm
      _ = matVec B (q u - matVec A u) := by
          congr 1
          abel
      _ = matVecCLM B (q u - matVecCLM A u) := by
          simp [matVecCLM_apply]
  have hT_fix : ∀ u : EuclideanSpace ℝ (Fin n), T u = u → q u = u := by
    intro u hu
    have hB0 : matVec B (q u - u) = 0 := by
      have hsub := congrArg (· - u) hu
      simpa [T] using hsub
    have hmul := congrArg (matVec (1 - A)) hB0
    rw [← matVec_mul, Matrix.mul_nonsing_inv (1 - A) hinv, matVec_one, matVec_zero] at hmul
    exact sub_eq_zero.mp hmul
  have hT_hasFDeriv : ∀ u ∈ Metric.closedBall X rX,
      HasFDerivAt T ((matVecCLM B).comp (fderiv ℝ q u - matVecCLM A)) u := by
    intro u hu
    have hfun : T = fun v ↦ matVecCLM B (q v - matVecCLM A v) := funext hT_eq
    rw [hfun]
    have hsub : HasFDerivAt (fun v ↦ q v - matVecCLM A v) (fderiv ℝ q u - matVecCLM A) u :=
      (hq_diff u hu).hasFDerivAt.sub (matVecCLM A).hasFDerivAt
    exact (matVecCLM B).hasFDerivAt.comp u hsub
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hK_lt : K < 1 := by
    change ((1 / 2 : ℝ) < 1)
    norm_num
  have hT_lip : LipschitzOnWith K T (Metric.closedBall X rX) := by
    refine (convex_closedBall X rX).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun u hu ↦ (hT_hasFDeriv u hu).differentiableAt) (fun u hu ↦ ?_)
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hT_hasFDeriv u hu).fderiv]
    change ‖(matVecCLM B).comp (fderiv ℝ q u - matVecCLM A)‖ ≤ 1 / 2
    calc
      ‖(matVecCLM B).comp (fderiv ℝ q u - matVecCLM A)‖
        ≤ ‖matVecCLM B‖ * ‖fderiv ℝ q u - matVecCLM A‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ D * (2 * D)⁻¹ :=
          mul_le_mul hB_le_D (hderiv_close u hu) (norm_nonneg _) hD_pos.le
      _ = 1 / 2 := by
          field_simp [hD_pos.ne']
  have hTX_sub : ‖T X - X‖ ≤ rX / 2 := by
    have heq : T X - X = matVecCLM B (q X - (matVec A X + b)) := by
      dsimp only [T]
      rw [add_sub_cancel_left, matVecCLM_apply, hX]
    rw [heq]
    calc
      ‖matVecCLM B (q X - (matVec A X + b))‖
        ≤ ‖matVecCLM B‖ * ‖q X - (matVec A X + b)‖ := (matVecCLM B).le_opNorm _
      _ ≤ D * (rX / (2 * D)) :=
          mul_le_mul hB_le_D hval_close (norm_nonneg _) hD_pos.le
      _ = rX / 2 := by
          field_simp [hD_pos.ne']
  have hX_mem : X ∈ Metric.closedBall X rX := Metric.mem_closedBall_self hrX.le
  have hMaps : Set.MapsTo T (Metric.closedBall X rX) (Metric.closedBall X rX) := by
    intro u hu
    rw [Metric.mem_closedBall]
    have hu_dist : dist u X ≤ rX := Metric.mem_closedBall.mp hu
    have h1 : dist (T u) (T X) ≤ (1 / 2 : ℝ) * dist u X :=
      hT_lip.dist_le_mul u hu X hX_mem
    have h2 : dist (T X) X ≤ rX / 2 := by
      rwa [dist_eq_norm]
    calc
      dist (T u) X ≤ dist (T u) (T X) + dist (T X) X := dist_triangle _ _ _
      _ ≤ (1 / 2 : ℝ) * dist u X + rX / 2 := add_le_add h1 h2
      _ ≤ (1 / 2 : ℝ) * rX + rX / 2 := by linarith
      _ = rX := by ring
  have hcontract :
      ContractingWith K (hMaps.restrict T (Metric.closedBall X rX) (Metric.closedBall X rX)) := by
    refine ⟨hK_lt, fun u v ↦ ?_⟩
    exact hT_lip u.property v.property
  have hcomp : IsComplete (Metric.closedBall X rX) := Metric.isClosed_closedBall.isComplete
  rcases hcontract.exists_fixedPoint' hcomp hMaps hX_mem (edist_ne_top X (T X)) with
    ⟨X', hX'_mem, hX'_fix, _, _⟩
  exact ⟨X', hX'_mem, hT_fix X' hX'_fix⟩

end Papers.arxiv_2410_22563
