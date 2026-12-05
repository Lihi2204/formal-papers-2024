module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Dachao Lin, Xiangyu Chang,
   Zhihua Zhang, "Anderson Acceleration Without Restart: A Novel Method with $n$-Step Super
   Quadratic Convergence Rate", arXiv:2403.16734v1, https://arxiv.org/abs/2403.16734.
   Copyright (c) 2024 Haishan Ye, Dachao Lin, Xiangyu Chang, Zhihua Zhang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16734.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Nonlinear Secant, Radius Halving, and Contraction Bounds (`arXiv:2403.16734v1`, Section 4.3)

Formalization of `Proposition 4.5` (`\label{eq:null}`), `Lemma 4.7` (`\label{eq:rr}`),
`Lemma 4.8` (`\label{eq:init}`, `\label{eq:rr_dec}`), `Lemma 4.9` (`\label{eq:ssig}`),
`Lemma 4.10` Part 1 (`\label{lem:rr}`, `\label{eq:rr_a}`), and `Lemma 4.11` single-step bound
(`\label{eq:ss_dec}`) from Ye, Lin, Chang, and Zhang (`arXiv:2403.16734v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16734.aaa_nonlinear_secant`: `Proposition 4.5` (`\label{eq:null}`).
* `Papers.arxiv_2403_16734.one_step_radius_bound`: `Lemma 4.7` (`\label{eq:rr}`).
* `Papers.arxiv_2403_16734.jacErr_step_le`: `Lemma 4.11` single-step bound (`\label{eq:ss_dec}`).
* `Papers.arxiv_2403_16734.radius_halving_of_init`: `Lemma 4.8` (`\label{eq:init}`,
  `\label{eq:rr_dec}`).
* `Papers.arxiv_2403_16734.greedy_jacErr_step_bound`,
  `Papers.arxiv_2403_16734.random_jacErr_cond_exp_bound`: `Lemma 4.9` (`\label{eq:ssig}`).
* `Papers.arxiv_2403_16734.greedy_radius_contraction`: `Lemma 4.10` Part 1 (`\label{lem:rr}`,
  `\label{eq:rr_a}`).

## Source correspondence

* `main.tex`:
  * `\label{eq:null}`: `aaa_nonlinear_secant`.
  * `\label{eq:rr}`: `one_step_radius_bound`.
  * `\label{eq:init}`, `\label{eq:rr_dec}`: `radius_halving_of_init`.
  * `\label{eq:ssig}`: `greedy_jacErr_step_bound`, `random_jacErr_cond_exp_bound`.
  * `\label{lem:rr}`, `\label{eq:rr_a}`: `greedy_radius_contraction`.
  * `\label{eq:ss_dec}`: `jacErr_step_le`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_16734

section SecantAndProjection

variable {n : ℕ}

private def rankOneProj (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((u ⬝ᵥ u)⁻¹) • vecMulVec u u

private lemma dot_pos_of_ne {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  rw [dotProduct]; refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (u i)) ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu; exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma rankOneProj_symm (u : Fin n → ℝ) : (rankOneProj u)ᵀ = rankOneProj u := by
  simp [rankOneProj, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

private lemma rankOneProj_idem (u : Fin n → ℝ) :
    rankOneProj u * rankOneProj u = rankOneProj u := by
  by_cases hu : u = 0
  · subst hu; simp [rankOneProj]
  · have hdot := dot_pos_of_ne hu; ext i j
    simp only [rankOneProj, Matrix.smul_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    have hsum : (∑ k : Fin n, (u ⬝ᵥ u)⁻¹ * (u i * u k) * ((u ⬝ᵥ u)⁻¹ * (u k * u j))) =
        (u ⬝ᵥ u)⁻¹ * ((u ⬝ᵥ u)⁻¹ * ((u ⬝ᵥ u) * (u i * u j))) := by
      simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum]; field_simp [hdot.ne']

private lemma aaaUpdate_eq_add_proj (B J : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    aaaUpdate B J s = B + rankOneProj ((J - B) *ᵥ s.ofLp) * (J - B) := by
  rw [aaaUpdate_def]; set u := (J - B) *ᵥ s.ofLp
  by_cases hu : u = 0
  · simp [hu, rankOneProj]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h)]; congr 1
    have hdot : s.ofLp ⬝ᵥ (((J - B)ᵀ * (J - B)) *ᵥ s.ofLp) = u ⬝ᵥ u := by
      simp only [u, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hmat : (J - B) * vecMulVec s.ofLp s.ofLp * (J - B)ᵀ = vecMulVec u u := by
      ext i j; simp only [u, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
        Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hdot, rankOneProj, Matrix.smul_mul, hmat]

private lemma aaaUpdate_sub_self_eq (B J : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    aaaUpdate B J s - J = (1 - rankOneProj ((J - B) *ᵥ s.ofLp)) * (B - J) := by
  rw [aaaUpdate_eq_add_proj, show J - B = -(B - J) by abel, Matrix.mul_neg, sub_mul, one_mul]; abel

private lemma aaaUpdate_sub_target_eq (B J JStar : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    aaaUpdate B J s - JStar = (1 - rankOneProj ((J - B) *ᵥ s.ofLp)) * (B - JStar) +
      rankOneProj ((J - B) *ᵥ s.ofLp) * (J - JStar) := by
  rw [aaaUpdate_eq_add_proj, show J - B = (J - JStar) - (B - JStar) by abel, mul_sub, sub_mul,
    one_mul]; abel

private lemma aaaUpdate_sub_mulVec_zero (B J : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) : (aaaUpdate B J s - J) *ᵥ s.ofLp = 0 := by
  rw [aaaUpdate_sub_self_eq]; set u := (J - B) *ᵥ s.ofLp
  rw [← Matrix.mulVec_mulVec, show (B - J) *ᵥ s.ofLp = -u by simp [u, ← Matrix.neg_mulVec],
    Matrix.sub_mulVec, Matrix.one_mulVec]
  by_cases hu : u = 0
  · simp [hu]
  · have hdot := dot_pos_of_ne hu
    have hPu : rankOneProj u *ᵥ u = u := by
      have hvec : vecMulVec u u *ᵥ u = (u ⬝ᵥ u) • u := by
        ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply,
          smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [rankOneProj, Matrix.smul_mulVec, hvec, smul_smul, inv_mul_cancel₀ hdot.ne', one_smul]
    simp [Matrix.mulVec_neg, hPu]

/-- **Proposition 4.5 (`\label{eq:null}`)**: `(AAA(B, J(x), s) - J*) s = (J(x) - J*) s`. -/
theorem aaa_nonlinear_secant (B : Matrix (Fin n) (Fin n) ℝ)
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (JStar : Matrix (Fin n) (Fin n) ℝ) (x s : EuclideanSpace ℝ (Fin n)) :
    (aaaUpdate B (J x) s - JStar) *ᵥ s.ofLp = (J x - JStar) *ᵥ s.ofLp := by
  rw [show aaaUpdate B (J x) s - JStar = (aaaUpdate B (J x) s - J x) + (J x - JStar) by abel,
    Matrix.add_mulVec, aaaUpdate_sub_mulVec_zero, zero_add]

end SecantAndProjection

section RadiusBounds

variable {n : ℕ}

private lemma one_le_cast_of_nonempty [Nonempty (Fin n)] : (1 : ℝ) ≤ n := by
  have h := Fintype.card_pos (α := Fin n); rw [Fintype.card_fin] at h; exact Nat.one_le_cast.mpr h

private lemma geom_sum_half_le (k : ℕ) : ∑ t ∈ Finset.range k, (1 / 2 : ℝ) ^ t ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  norm_num; linarith

private lemma neumann_perturbation_bound {JStar B : Matrix (Fin n) (Fin n) ℝ}
    (hJStar : IsUnit JStar) {c σ : ℝ} (hc : invJacNorm JStar = c)
    (hσ : jacErrNorm B JStar = σ) (hSmall : c * σ < 1) :
    IsUnit B ∧ opNorm B⁻¹ ≤ c / (1 - c * σ) := by
  have hc_nn : 0 ≤ c := by rw [← hc, invJacNorm_def]; exact opNorm_nonneg _
  have hdet : IsUnit JStar.det := (Matrix.isUnit_iff_isUnit_det JStar).mp hJStar
  set E : Matrix (Fin n) (Fin n) ℝ := -(JStar⁻¹ * (B - JStar))
  have hE_le : opNorm E ≤ c * σ := by
    calc opNorm E = opNorm (JStar⁻¹ * (B - JStar)) := opNorm_neg _
      _ ≤ opNorm JStar⁻¹ * opNorm (B - JStar) := opNorm_mul_le _ _
      _ ≤ opNorm JStar⁻¹ * frobeniusNorm (B - JStar) :=
            mul_le_mul_of_nonneg_left (opNorm_le_frobeniusNorm _) (opNorm_nonneg _)
      _ = c * σ := by rw [← invJacNorm_def, ← jacErrNorm_def, hc, hσ]
  open scoped Matrix.Norms.L2Operator in
  have hE_norm : ‖E‖ < 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ← opNorm_def]; exact lt_of_le_of_lt hE_le hSmall
  open scoped Matrix.Norms.L2Operator in
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ := Units.oneSub E hE_norm
  have hB_eq : B = JStar * (u : Matrix (Fin n) (Fin n) ℝ) := by
    have hu : (u : Matrix (Fin n) (Fin n) ℝ) = JStar⁻¹ * B := by
      change 1 - E = JStar⁻¹ * B
      simp only [E, sub_neg_eq_add, mul_sub, Matrix.nonsing_inv_mul JStar hdet, add_sub_cancel]
    rw [hu, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv JStar hdet, one_mul]
  have hB_inv : B⁻¹ = (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) * JStar⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [hB_eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (u : Matrix (Fin n) (Fin n) ℝ), Units.mul_inv, one_mul,
      Matrix.mul_nonsing_inv JStar hdet])
  have hu_inv_eq : (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) =
      1 + E * (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
    have hmul : (1 - E) * (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) = 1 := Units.mul_inv u
    rwa [sub_mul, one_mul, sub_eq_iff_eq_add] at hmul
  have hu_inv_norm : opNorm (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) ≤ (1 - c * σ)⁻¹ := by
    have := mul_le_mul_of_nonneg_right hE_le (opNorm_nonneg (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ))
    have h1 : opNorm (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) ≤
        1 + (c * σ) * opNorm (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) := by
      conv_lhs => rw [hu_inv_eq]
      linarith [(opNorm_add_le 1 (E * (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ))).trans
        (add_le_add (opNorm_one_le (n := n))
          (opNorm_mul_le E (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ)))]
    rw [inv_eq_one_div (1 - c * σ), le_div_iff₀ (sub_pos.mpr hSmall)]; nlinarith
  refine ⟨hB_eq ▸ hJStar.mul u.isUnit, ?_⟩
  rw [hB_inv]
  calc opNorm ((↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) * JStar⁻¹)
      ≤ opNorm (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ) * opNorm JStar⁻¹ := opNorm_mul_le _ _
    _ ≤ (1 - c * σ)⁻¹ * c := by
        rw [← invJacNorm_def JStar, hc]
        exact mul_le_mul_of_nonneg_right hu_inv_norm hc_nn
    _ = c / (1 - c * σ) := by ring

private lemma taylor_remainder_bound {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ} (hF : HasDifferentiableJacobian F J)
    (hLip : HasJacobianLipschitzAt J xStar M) (hRoot : IsNondegenerateRoot F J xStar)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖F x - WithLp.toLp 2 ((J xStar) *ᵥ (x - xStar).ofLp)‖ ≤ (M / 2) * errRadius x xStar ^ 2 := by
  have hF' := (hasDifferentiableJacobian_iff F J).mp hF
  have hLip' := (hasJacobianLipschitzAt_iff J xStar M).mp hLip
  have hRoot' := (isNondegenerateRoot_iff F J xStar).mp hRoot
  set d := x - xStar; set r := errRadius x xStar
  set rem := F x - WithLp.toLp 2 ((J xStar) *ᵥ d.ofLp)
  have hr_eq : r = ‖d‖ := errRadius_def x xStar; have hr_nn : 0 ≤ r := hr_eq ▸ norm_nonneg _
  by_cases hrem : rem = 0
  · rw [hrem, norm_zero]; exact mul_nonneg (div_nonneg hLip'.1 zero_le_two) (sq_nonneg r)
  · set g : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ F (xStar + t • d) - t • WithLp.toLp 2 ((J xStar) *ᵥ d.ofLp)
    set g' : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun t ↦ WithLp.toLp 2 ((J (xStar + t • d) - J xStar) *ᵥ d.ofLp)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ xStar + s • d) d t := by
        simpa using ((hasDerivAt_id t).smul_const d).const_add xStar
      have h1 : HasDerivAt (fun s : ℝ ↦ F (xStar + s • d))
          (WithLp.toLp 2 ((J (xStar + t • d)) *ᵥ d.ofLp)) t := by
        convert (hF' (xStar + t • d)).comp_hasDerivAt t hline using 1
        · rfl
        · ext i; exact congrFun (Matrix.ofLp_toEuclideanCLM (J (xStar + t • d)) d).symm i
      have h2 : HasDerivAt (fun s : ℝ ↦ s • WithLp.toLp 2 ((J xStar) *ᵥ d.ofLp))
          ((1 : ℝ) • WithLp.toLp 2 ((J xStar) *ᵥ d.ofLp)) t :=
        (hasDerivAt_id t).smul_const (WithLp.toLp 2 ((J xStar) *ᵥ d.ofLp))
      convert h1.sub h2 using 1
      ext i; simp [g', Matrix.sub_mulVec]
    set u : EuclideanSpace ℝ (Fin n) := (‖rem‖)⁻¹ • rem
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hrem)]
    set φ : ℝ → ℝ := fun t ↦ inner ℝ u (g t) - (M * r ^ 2 / 2) * t ^ 2
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (inner ℝ u (g' t) - (M * r ^ 2) * t) t := fun t ↦
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) u).hasFDerivAt).comp_hasDerivAt
        t (hg_deriv t)).sub
        (by convert ((hasDerivAt_pow 2 t).const_mul (M * r ^ 2 / 2)) using 1; ring)
    have hφ_anti : AntitoneOn φ (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(hφ_deriv t).deriv, sub_nonpos]
      have h3 : ‖(xStar + t • d) - xStar‖ = t * r := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (interior_subset ht).1, hr_eq]
      have hJ_le : opNorm (J (xStar + t • d) - J xStar) ≤ M * (t * r) :=
        ((opNorm_le_frobeniusNorm _).trans (hLip'.2 (xStar + t • d))).trans_eq (by rw [h3])
      calc inner ℝ u (g' t) ≤ ‖u‖ * ‖g' t‖ := real_inner_le_norm _ _
        _ ≤ opNorm (J (xStar + t • d) - J xStar) * ‖d‖ := by
            rw [hu_norm, one_mul]; exact opNorm_mulVec_le _ _
        _ ≤ (M * r ^ 2) * t := by
            rw [← hr_eq]; exact (mul_le_mul_of_nonneg_right hJ_le hr_nn).trans_eq (by ring)
    have hφ_le := hφ_anti (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
    have hu_rem : inner ℝ u rem = ‖rem‖ := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp [norm_ne_zero_iff.mpr hrem]
    have hxd : xStar + d = x := add_sub_cancel xStar x
    simp only [φ, g, zero_smul, add_zero, hRoot'.1, hxd, sub_self, inner_zero_right, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, one_smul, one_pow, mul_one,
      sub_nonpos] at hφ_le
    linarith [hu_rem]

/-- **Lemma 4.7 (`\label{eq:rr}`, Lemma 5.3 of Ye--Lin--Zhang 2021)**: If `c (σ + M r) < 1`, then
`B` is nonsingular and `r(x - B⁻¹ F(x), x*) ≤ ((3 c M r / 2 + c σ) / (1 - c (σ + M r))) r`. -/
theorem one_step_radius_bound
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ)
    (hSmall : invJacNorm (J xStar) * (jacErrNorm B (J xStar) + M * errRadius x xStar) < 1) :
    IsUnit B ∧
      errRadius (x - WithLp.toLp 2 (B⁻¹ *ᵥ (F x).ofLp)) xStar ≤
        ((3 * invJacNorm (J xStar) * M * errRadius x xStar / 2 +
          invJacNorm (J xStar) * jacErrNorm B (J xStar)) /
          (1 - invJacNorm (J xStar) *
            (jacErrNorm B (J xStar) + M * errRadius x xStar))) * errRadius x xStar := by
  have hLip' := (hasJacobianLipschitzAt_iff J xStar M).mp hLip
  have hRoot' := (isNondegenerateRoot_iff F J xStar).mp hRoot
  set c := invJacNorm (J xStar); set r := errRadius x xStar; set σ := jacErrNorm B (J xStar)
  have hc : 0 ≤ c := by dsimp only [c]; rw [invJacNorm_def]; exact opNorm_nonneg _
  have hr : 0 ≤ r := by dsimp only [r]; rw [errRadius_def]; exact norm_nonneg _
  have hcσ_le : c * σ ≤ c * (σ + M * r) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hLip'.1 hr)) hc
  obtain ⟨hB_unit, hB_inv_bound⟩ :=
    neumann_perturbation_bound hRoot'.2 rfl rfl (lt_of_le_of_lt hcσ_le hSmall)
  refine ⟨hB_unit, ?_⟩
  have hBinvB : B⁻¹ * B = 1 :=
    Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB_unit)
  set d := x - xStar
  have hstep_eq : (x - WithLp.toLp 2 (B⁻¹ *ᵥ (F x).ofLp)) - xStar =
      WithLp.toLp 2 (B⁻¹ *ᵥ ((B - J xStar) *ᵥ d.ofLp -
        (F x - WithLp.toLp 2 ((J xStar) *ᵥ d.ofLp)).ofLp)) := by
    ext i; have hid : (B⁻¹ *ᵥ (B *ᵥ d.ofLp)) i = d.ofLp i := by
      rw [Matrix.mulVec_mulVec, hBinvB, Matrix.one_mulVec]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Matrix.mulVec_sub, Matrix.sub_mulVec, d] at hid ⊢
    linarith
  have hvec_bound : ‖WithLp.toLp 2 ((B - J xStar) *ᵥ d.ofLp -
      (F x - WithLp.toLp 2 ((J xStar) *ᵥ d.ofLp)).ofLp)‖ ≤ σ * r + (M / 2) * r ^ 2 := by
    have hsplit : WithLp.toLp 2 ((B - J xStar) *ᵥ d.ofLp -
        (F x - WithLp.toLp 2 ((J xStar) *ᵥ d.ofLp)).ofLp) =
        WithLp.toLp 2 ((B - J xStar) *ᵥ d.ofLp) - (F x - WithLp.toLp 2 ((J xStar) *ᵥ d.ofLp)) := by
      ext i; simp
    have h1 : opNorm (B - J xStar) ≤ σ :=
      (opNorm_le_frobeniusNorm _).trans_eq (jacErrNorm_def B (J xStar)).symm
    have h2 : ‖d‖ = r := (errRadius_def x xStar).symm
    have hmv : ‖WithLp.toLp 2 ((B - J xStar) *ᵥ d.ofLp)‖ ≤ σ * r :=
      (opNorm_mulVec_le (B - J xStar) d).trans
        ((mul_le_mul_of_nonneg_right h1 (norm_nonneg d)).trans_eq (by rw [h2]))
    rw [hsplit]
    linarith [(norm_sub_le _ _).trans (add_le_add hmv (taylor_remainder_bound hF hLip hRoot x))]
  have hdenom_pos : 0 < 1 - c * (σ + M * r) := sub_pos.mpr hSmall
  have hBinv_le : opNorm B⁻¹ ≤ c / (1 - c * (σ + M * r)) :=
    hB_inv_bound.trans (div_le_div_of_nonneg_left hc hdenom_pos (sub_le_sub_left hcσ_le 1))
  have hnum : c * (σ * r + (M / 2) * r ^ 2) ≤ (3 * c * M * r / 2 + c * σ) * r := by
    have hcmr : 0 ≤ c * M * r ^ 2 := mul_nonneg (mul_nonneg hc hLip'.1) (sq_nonneg r)
    linarith
  rw [errRadius_def, hstep_eq]
  calc ‖WithLp.toLp 2 (B⁻¹ *ᵥ ((B - J xStar) *ᵥ d.ofLp -
          (F x - WithLp.toLp 2 ((J xStar) *ᵥ d.ofLp)).ofLp))‖
      ≤ (c / (1 - c * (σ + M * r))) * (σ * r + (M / 2) * r ^ 2) :=
          (opNorm_mulVec_le _ _).trans (mul_le_mul hBinv_le hvec_bound (norm_nonneg _)
            (div_nonneg hc hdenom_pos.le))
    _ = (c * (σ * r + (M / 2) * r ^ 2)) / (1 - c * (σ + M * r)) := div_mul_eq_mul_div _ _ _
    _ ≤ ((3 * c * M * r / 2 + c * σ) * r) / (1 - c * (σ + M * r)) :=
          div_le_div_of_nonneg_right hnum hdenom_pos.le
    _ = ((3 * c * M * r / 2 + c * σ) / (1 - c * (σ + M * r))) * r := mul_div_right_comm _ _ _

/-- **Lemma 4.11 (`\label{eq:ss_dec}`, single-step bound)**:
`σ(AAA(B, J(x), s), J*) ≤ σ(B, J*) + M r(x, x*)`. -/
theorem jacErr_step_le
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hLip : HasJacobianLipschitzAt J xStar M)
    (x : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    jacErrNorm (aaaUpdate B (J x) s) (J xStar) ≤
      jacErrNorm B (J xStar) + M * errRadius x xStar := by
  have hLip' := (hasJacobianLipschitzAt_iff J xStar M).mp hLip
  set u := (J x - B) *ᵥ s.ofLp; have hproj := opNorm_orthProj_rankOne_le u
  change opNorm (rankOneProj u) ≤ 1 ∧ opNorm (1 - rankOneProj u) ≤ 1 at hproj
  rw [jacErrNorm_def, aaaUpdate_sub_target_eq]
  calc frobeniusNorm ((1 - rankOneProj u) * (B - J xStar) + rankOneProj u * (J x - J xStar))
      ≤ opNorm (1 - rankOneProj u) * frobeniusNorm (B - J xStar) +
          opNorm (rankOneProj u) * frobeniusNorm (J x - J xStar) :=
          (frobeniusNorm_add_le _ _).trans (add_le_add
            (frobeniusNorm_mul_le_opNorm_mul _ _) (frobeniusNorm_mul_le_opNorm_mul _ _))
    _ ≤ 1 * frobeniusNorm (B - J xStar) + 1 * (M * ‖x - xStar‖) :=
          add_le_add (mul_le_mul_of_nonneg_right hproj.2 (frobeniusNorm_nonneg _))
            (mul_le_mul hproj.1 (hLip'.2 x) (frobeniusNorm_nonneg _) zero_le_one)
    _ = jacErrNorm B (J xStar) + M * errRadius x xStar := by
          rw [one_mul, one_mul, jacErrNorm_def, errRadius_def]

/-- **Lemma 4.8 (`\label{eq:init}`, `\label{eq:rr_dec}`)**: Under `c (σ_0 + 4 M r_0) ≤ 1 / 3`,
the error radius halves at every iteration (`r_{k+1} ≤ r_k / 2`), `σ_k ≤ σ_0 + M ∑_{t < k} r_t`,
and `c (σ_k + M r_k) ≤ 1 / 3`. -/
theorem radius_halving_of_init
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (ω : ℕ → EuclideanSpace ℝ (Fin n))
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3) (k : ℕ) :
    let iter := randomAAAIter F J x₀ B₀ ω
    let r := fun t ↦ errRadius (iter t).1 xStar
    let σ := fun t ↦ jacErrNorm (iter t).2 (J xStar)
    r (k + 1) ≤ r k / 2 ∧
      σ k ≤ σ 0 + M * ∑ t ∈ Finset.range k, r t ∧
      invJacNorm (J xStar) * (σ k + M * r k) ≤ 1 / 3 := by
  intro iter r σ; set c := invJacNorm (J xStar)
  have hc : 0 ≤ c := by dsimp only [c]; rw [invJacNorm_def]; exact opNorm_nonneg _
  have hM : 0 ≤ M := ((hasJacobianLipschitzAt_iff J xStar M).mp hLip).1
  have hr_nn : ∀ t, 0 ≤ r t := fun t ↦ by dsimp only [r]; rw [errRadius_def]; exact norm_nonneg _
  have hInit' : c * (σ 0 + 4 * M * r 0) ≤ 1 / 3 := by
    dsimp only [σ, r, iter]; simpa only [randomAAAIter_zero] using hInit
  have hσ_sum : ∀ m, σ m ≤ σ 0 + M * ∑ t ∈ Finset.range m, r t := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : σ (m + 1) ≤ σ m + M * r m := by
        simpa only [σ, r, iter, randomAAAIter_succ, randomAAAStep_def] using
          jacErr_step_le hLip (iter m).1 (iter m).2 (ω m)
      rw [Finset.sum_range_succ, mul_add]; linarith
  have hstep_half : ∀ m, σ m + 3 * M * r m / 2 ≤ σ 0 + 4 * M * r 0 →
      c * (σ m + M * r m) ≤ 1 / 3 → r (m + 1) ≤ r m / 2 := fun m h72 hcm ↦ by
    have hsm := (one_step_radius_bound hF hLip hRoot (iter m).1 (iter m).2
      (lt_of_le_of_lt hcm (by norm_num))).2
    have hnum : 3 * c * M * r m / 2 + c * σ m ≤ 1 / 3 := by
      have := mul_le_mul_of_nonneg_left h72 hc
      linarith [show 3 * c * M * r m / 2 + c * σ m = c * (σ m + 3 * M * r m / 2) by ring]
    calc r (m + 1) ≤ ((3 * c * M * r m / 2 + c * σ m) / (1 - c * (σ m + M * r m))) * r m := by
          simpa only [r, σ, iter, randomAAAIter_succ, randomAAAStep_def] using hsm
      _ ≤ ((1 / 3) / (2 / 3)) * r m := mul_le_mul_of_nonneg_right
          (div_le_div₀ (by norm_num) hnum (by norm_num) (by linarith)) (hr_nn m)
      _ = r m / 2 := by ring
  have hind : ∀ m, (∀ i ≤ m, r i ≤ (1 / 2 : ℝ) ^ i * r 0) ∧
      r (m + 1) ≤ r m / 2 ∧ c * (σ m + M * r m) ≤ 1 / 3 := fun m ↦ by
    induction m with
    | zero =>
      have hMr0 : 0 ≤ M * r 0 := mul_nonneg hM (hr_nn 0)
      have hc0 : c * (σ 0 + M * r 0) ≤ 1 / 3 :=
        (mul_le_mul_of_nonneg_left (by linarith) hc).trans hInit'
      exact ⟨fun i hi ↦ by obtain rfl := Nat.le_zero.mp hi; simp,
        hstep_half 0 (by linarith) hc0, hc0⟩
    | succ m ih =>
      obtain ⟨hpow, hr_succ, _⟩ := ih
      have hpow' : ∀ i ≤ m + 1, r i ≤ (1 / 2 : ℝ) ^ i * r 0 := fun i hi ↦ by
        rcases Nat.of_le_succ hi with him | rfl
        · exact hpow i him
        · exact hr_succ.trans ((div_le_div_of_nonneg_right (hpow m le_rfl) zero_le_two).trans_eq
            (by rw [pow_succ]; ring))
      have hsum_le : ∑ t ∈ Finset.range (m + 1), r t ≤ 2 * r 0 :=
        (Finset.sum_le_sum fun t ht ↦ hpow' t (Nat.le_of_lt (Finset.mem_range.mp ht))).trans
          ((Finset.sum_mul _ _ _).symm.trans_le
            (mul_le_mul_of_nonneg_right (geom_sum_half_le (m + 1)) (hr_nn 0)))
      have hrm_le : r (m + 1) ≤ r 0 :=
        (hpow' (m + 1) le_rfl).trans ((mul_le_mul_of_nonneg_right
          (pow_le_one₀ (by norm_num) (by norm_num)) (hr_nn 0)).trans_eq (one_mul _))
      have hσ_le : σ (m + 1) ≤ σ 0 + 2 * M * r 0 := by
        have := mul_le_mul_of_nonneg_left hsum_le hM; linarith [hσ_sum (m + 1)]
      have hMr_le : M * r (m + 1) ≤ M * r 0 := mul_le_mul_of_nonneg_left hrm_le hM
      have hMr1 : 0 ≤ M * r (m + 1) := mul_nonneg hM (hr_nn (m + 1))
      have hc_succ : c * (σ (m + 1) + M * r (m + 1)) ≤ 1 / 3 :=
        (mul_le_mul_of_nonneg_left (by linarith) hc).trans hInit'
      exact ⟨hpow', hstep_half (m + 1) (by linarith) hc_succ, hc_succ⟩
  exact ⟨(hind k).2.1, hσ_sum k, (hind k).2.2⟩

/-- Equality of greedy `AAA` trajectory with the adapted random `AAA` trajectory. -/
theorem greedyAAAIter_eq_randomAAAIter [Nonempty (Fin n)]
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    greedyAAAIter F J x₀ B₀ k =
      randomAAAIter F J x₀ B₀ (fun t ↦
        greedyDirection (greedyAAAIter F J x₀ B₀ t).2 (J (greedyAAAIter F J x₀ B₀ t).1)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [greedyAAAIter_succ, randomAAAIter_succ, greedyAAAStep_def, randomAAAStep_def, ← ih]

end RadiusBounds

section FrobeniusContraction

variable {n : ℕ}

private lemma frobeniusNorm_aaaUpdate_sub_sq_le (B J : Matrix (Fin n) (Fin n) ℝ)
    (s : EuclideanSpace ℝ (Fin n)) :
    frobeniusNorm (aaaUpdate B J s - J) ^ 2 ≤
      frobeniusNorm (B - J) ^ 2 - (‖s‖ ^ 2)⁻¹ * ‖WithLp.toLp 2 ((J - B) *ᵥ s.ofLp)‖ ^ 2 := by
  set u := (J - B) *ᵥ s.ofLp
  by_cases hu : u = 0
  · have hupd : aaaUpdate B J s = B := by
      rw [aaaUpdate_def, ite_eq_right_iff.mpr (fun h ↦ absurd hu h)]
    simp [hupd, hu]
  · have hs : s ≠ 0 := fun hs0 ↦ hu (by simp [u, hs0])
    have hdot_u := dot_pos_of_ne hu
    have hnorm_s_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs)
    have hnormu_sq : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
      rw [EuclideanSpace.norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq]
    set P := rankOneProj u; set R := J - B
    have h1P_idem : (1 - P)ᵀ * (1 - P) = 1 - P := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, rankOneProj_symm u, sub_mul, mul_sub,
        mul_sub, one_mul, mul_one, rankOneProj_idem u]
      ext i j; simp
    have htr : (vecMulVec u u * (R * Rᵀ)).trace = u ⬝ᵥ ((R * Rᵀ) *ᵥ u) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
        dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hsq_eq : frobeniusNorm (aaaUpdate B J s - J) ^ 2 =
        frobeniusNorm (B - J) ^ 2 - (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ ((R * Rᵀ) *ᵥ u)) := by
      rw [frobeniusNorm_sq_eq_trace_transpose_mul, frobeniusNorm_sq_eq_trace_transpose_mul,
        aaaUpdate_sub_self_eq]
      have h1 : ((1 - P) * (B - J))ᵀ * ((1 - P) * (B - J)) = (B - J)ᵀ * (1 - P) * (B - J) := by
        rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (B - J)ᵀ, h1P_idem]
      have h2 : (B - J)ᵀ * (1 - P) * (B - J) = (B - J)ᵀ * (B - J) - (B - J)ᵀ * P * (B - J) := by
        ext i j; simp [Matrix.sub_mul, Matrix.mul_sub]; ring
      rw [h1, h2, Matrix.trace_sub]; congr 1
      have hR_neg : B - J = -R := (neg_sub J B).symm
      rw [hR_neg, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
        Matrix.trace_mul_cycle]
      dsimp only [P]
      rw [rankOneProj, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm, htr, smul_eq_mul]
    have hcs : (u ⬝ᵥ u) ^ 2 ≤ (‖s‖ ^ 2) * (u ⬝ᵥ ((R * Rᵀ) *ᵥ u)) := by
      have hinner : u ⬝ᵥ u = inner ℝ s (WithLp.toLp 2 (Rᵀ *ᵥ u)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp]
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have huj : u j = ∑ i, R j i * s.ofLp i := by dsimp only [u, R]; rfl
        calc u j * u j = (∑ i, R j i * s.ofLp i) * u j := by rw [huj]
          _ = ∑ i, R j i * u j * s.ofLp i := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hRtu : ‖WithLp.toLp 2 (Rᵀ *ᵥ u)‖ ^ 2 = u ⬝ᵥ ((R * Rᵀ) *ᵥ u) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq, abs_mul_abs_self, dotProduct, Matrix.mulVec,
          Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hinner, ← hRtu]; have hle := real_inner_le_norm s (WithLp.toLp 2 (Rᵀ *ᵥ u))
      nlinarith [norm_nonneg s, norm_nonneg (WithLp.toLp 2 (Rᵀ *ᵥ u))]
    have hterm : (‖s‖ ^ 2)⁻¹ * (u ⬝ᵥ u) ≤ (u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ ((R * Rᵀ) *ᵥ u)) := by
      rw [inv_mul_le_iff₀ hnorm_s_pos, ← mul_assoc, mul_comm (‖s‖ ^ 2), mul_assoc,
        le_inv_mul_iff₀ hdot_u]; nlinarith
    rw [hsq_eq, hnormu_sq]; linarith

private lemma sqrt_one_sub_inv_le (hn : (1 : ℝ) ≤ n) :
    1 - 1 / (n : ℝ) ≤ (1 - 1 / (2 * (n : ℝ))) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by linarith
  have : 0 ≤ 1 / (4 * (n : ℝ) ^ 2) := by positivity
  linarith [show (1 - 1 / (2 * (n : ℝ))) ^ 2 =
    1 - 1 / (n : ℝ) + 1 / (4 * (n : ℝ) ^ 2) by field_simp; ring]

/-- **Lemma 4.9 (`\label{eq:ssig}`, greedy version)**: Along the greedy `AAA` trajectory,
`σ_{k+1} ≤ (1 - 1 / (2 n)) σ_k + (2 - 1 / (2 n)) M r_k`. -/
theorem greedy_jacErr_step_bound [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hLip : HasJacobianLipschitzAt J xStar M)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    let iter := greedyAAAIter F J x₀ B₀
    let r := fun t ↦ errRadius (iter t).1 xStar
    let σ := fun t ↦ jacErrNorm (iter t).2 (J xStar)
    σ (k + 1) ≤ (1 - 1 / (2 * (n : ℝ))) * σ k + (2 - 1 / (2 * (n : ℝ))) * M * r k := by
  intro iter r σ; set x := (iter k).1; set B := (iter k).2; set s := greedyDirection B (J x)
  have hLip' := (hasJacobianLipschitzAt_iff J xStar M).mp hLip
  have hn_ge_one : (1 : ℝ) ≤ n := one_le_cast_of_nonempty; have hn_pos : (0 : ℝ) < n := by linarith
  have hcol_sum : frobeniusNorm (J x - B) ^ 2 ≤
      (n : ℝ) * ‖WithLp.toLp 2 ((J x - B) *ᵥ s.ofLp)‖ ^ 2 := by
    rw [frobeniusNorm_sq_eq_sum_col_sq]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hle := norm_mulVec_le_greedyDirection B (J x) i
    rw [stdBasisVec_def] at hle
    exact sq_le_sq.mpr (by
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)])
  have hstep_sq : frobeniusNorm (aaaUpdate B (J x) s - J x) ^ 2 ≤
      (1 - 1 / (n : ℝ)) * frobeniusNorm (B - J x) ^ 2 := by
    have h1 := frobeniusNorm_aaaUpdate_sub_sq_le B (J x) s
    rw [norm_greedyDirection, one_pow, inv_one, one_mul, frobeniusNorm_sub_comm B (J x)] at h1
    rw [frobeniusNorm_sub_comm B (J x)]; have hdiv := (div_le_iff₀' hn_pos).mpr hcol_sum
    linarith [show (1 - 1 / (n : ℝ)) * frobeniusNorm (J x - B) ^ 2 =
      frobeniusNorm (J x - B) ^ 2 - frobeniusNorm (J x - B) ^ 2 / (n : ℝ) by ring]
  have hcoeff_nn : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
    linarith
  have hstep_norm : frobeniusNorm (aaaUpdate B (J x) s - J x) ≤
      (1 - 1 / (2 * (n : ℝ))) * frobeniusNorm (B - J x) := by
    have hsq_le : frobeniusNorm (aaaUpdate B (J x) s - J x) ^ 2 ≤
        ((1 - 1 / (2 * (n : ℝ))) * frobeniusNorm (B - J x)) ^ 2 := by
      rw [mul_pow]; exact hstep_sq.trans (mul_le_mul_of_nonneg_right
        (sqrt_one_sub_inv_le hn_ge_one) (sq_nonneg _))
    nlinarith [frobeniusNorm_nonneg (aaaUpdate B (J x) s - J x),
      mul_nonneg hcoeff_nn (frobeniusNorm_nonneg (B - J x))]
  have hB_next : (iter (k + 1)).2 = aaaUpdate B (J x) s := by
    simp only [iter, greedyAAAIter_succ, greedyAAAStep_def, x, B, s]
  dsimp only [σ, r]; rw [hB_next, jacErrNorm_def, jacErrNorm_def, errRadius_def]
  have hsub_le : frobeniusNorm (B - J x) ≤
      frobeniusNorm (B - J xStar) + frobeniusNorm (J x - J xStar) := by
    rw [show B - J x = (B - J xStar) - (J x - J xStar) by abel]; exact frobeniusNorm_sub_le _ _
  have hmul1 := mul_le_mul_of_nonneg_left hsub_le hcoeff_nn
  have hmul2 := mul_le_mul_of_nonneg_left (hLip'.2 x) (show 0 ≤ 2 - 1 / (2 * (n : ℝ)) by linarith)
  have htri : frobeniusNorm (aaaUpdate B (J x) s - J xStar) ≤
      frobeniusNorm (aaaUpdate B (J x) s - J x) + frobeniusNorm (J x - J xStar) := by
    rw [show aaaUpdate B (J x) s - J xStar = (aaaUpdate B (J x) s - J x) + (J x - J xStar) by abel]
    exact frobeniusNorm_add_le _ _
  linarith

private def coordNegIsometry (j : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun s := WithLp.toLp 2 (Function.update s.ofLp j (-s.ofLp j))
  invFun s := WithLp.toLp 2 (Function.update s.ofLp j (-s.ofLp j))
  left_inv s := by ext i; by_cases hi : i = j <;> simp [hi]
  right_inv s := by ext i; by_cases hi : i = j <;> simp [hi]
  map_add' s t := by ext i; by_cases hi : i = j <;> simp [hi, add_comm]
  map_smul' c s := by ext i; by_cases hi : i = j <;> simp [hi]
  norm_map' s := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i = j <;> simp [hi, Real.norm_eq_abs, sq_abs]

private def coordSwapIsometry (i₀ j : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun s := WithLp.toLp 2 (s.ofLp ∘ Equiv.swap i₀ j)
  invFun s := WithLp.toLp 2 (s.ofLp ∘ Equiv.swap i₀ j)
  left_inv s := by ext i; simp
  right_inv s := by ext i; simp
  map_add' s t := by ext i; simp
  map_smul' c s := by ext i; simp
  norm_map' s := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Equiv.sum_comp (Equiv.swap i₀ j) (fun k ↦ ‖s.ofLp k‖ ^ 2)

private lemma integrable_finset_sum_mem {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_mem μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_stdGaussian_norm_sq_inv_coord_mul {j l : Fin n} (hjl : j ≠ l) :
    ∫ s, (‖s‖ ^ 2)⁻¹ * (s.ofLp j * s.ofLp l) ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 0 := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun s ↦ (‖s‖ ^ 2)⁻¹ * (s.ofLp j * s.ofLp l)
  have hcomp : ∀ s, f (coordNegIsometry j s) = -f s := fun s ↦ by
    have hnorm := (coordNegIsometry j).norm_map s
    change (‖coordNegIsometry j s‖ ^ 2)⁻¹ *
      ((coordNegIsometry j s).ofLp j * (coordNegIsometry j s).ofLp l) =
      -((‖s‖ ^ 2)⁻¹ * (s.ofLp j * s.ofLp l))
    rw [hnorm]; simp only [coordNegIsometry, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Function.update_self, Function.update_of_ne hjl.symm]
    ring
  have heq : ∫ s, f s ∂μ = -∫ s, f s ∂μ := by
    calc ∫ s, f s ∂μ = ∫ s, f s ∂(μ.map (coordNegIsometry j)) := by rw [stdGaussian_map]
      _ = ∫ s, f (coordNegIsometry j s) ∂μ :=
          integral_map (coordNegIsometry j).continuous.aemeasurable (by fun_prop)
      _ = -∫ s, f s ∂μ := by simp_rw [hcomp]; exact integral_neg f
  linarith

private lemma integral_stdGaussian_norm_sq_inv_coord_sq [Nonempty (Fin n)] (j : Fin n) :
    ∫ s, (‖s‖ ^ 2)⁻¹ * s.ofLp j ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = 1 / (n : ℝ) := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin n)); set i₀ : Fin n := Classical.arbitrary (Fin n)
  have hn_pos : (0 : ℝ) < n := by have := one_le_cast_of_nonempty (n := n); linarith
  have h_same : ∀ i : Fin n,
      ∫ s, (‖s‖ ^ 2)⁻¹ * s.ofLp i ^ 2 ∂μ = ∫ s, (‖s‖ ^ 2)⁻¹ * s.ofLp i₀ ^ 2 ∂μ := fun i ↦ by
    calc ∫ s, (‖s‖ ^ 2)⁻¹ * s.ofLp i ^ 2 ∂μ
        = ∫ s, (‖s‖ ^ 2)⁻¹ * s.ofLp i ^ 2 ∂(μ.map (coordSwapIsometry i₀ i)) := by
            rw [stdGaussian_map]
      _ = ∫ s, (‖coordSwapIsometry i₀ i s‖ ^ 2)⁻¹ * (coordSwapIsometry i₀ i s).ofLp i ^ 2 ∂μ :=
          integral_map (coordSwapIsometry i₀ i).continuous.aemeasurable (by fun_prop)
      _ = ∫ s, (‖s‖ ^ 2)⁻¹ * s.ofLp i₀ ^ 2 ∂μ := integral_congr_ae (ae_of_all _ fun s ↦ by
          have hnorm := (coordSwapIsometry i₀ i).norm_map s
          change (‖coordSwapIsometry i₀ i s‖ ^ 2)⁻¹ * (coordSwapIsometry i₀ i s).ofLp i ^ 2 =
            (‖s‖ ^ 2)⁻¹ * s.ofLp i₀ ^ 2
          rw [hnorm]; simp [coordSwapIsometry])
  have hint_bound : ∀ i : Fin n,
      Integrable (fun s : EuclideanSpace ℝ (Fin n) ↦ (‖s‖ ^ 2)⁻¹ * s.ofLp i ^ 2) μ := fun i ↦
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hs : s = 0
      · simp [hs]
      · rw [inv_mul_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hs)), mul_one,
          EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (f := fun k : Fin n ↦ ‖s.ofLp k‖ ^ 2)
            (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hzero_null : μ {0} = 0 := by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin n))) (S := (1 : Matrix (Fin n) (Fin n) ℝ))
      Matrix.PosSemidef.one (i := i₀)
    simp only [multivariateGaussian_zero_one, Matrix.one_apply_eq, Real.toNNReal_one,
      WithLp.ofLp_zero, Pi.zero_apply] at hmp
    have hns := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have h1 : μ ((fun s : EuclideanSpace ℝ (Fin n) ↦ s.ofLp i₀) ⁻¹' {0}) = 0 := by
      dsimp only [μ]; rw [hmp.measure_preimage (MeasurableSet.singleton (0 : ℝ)).nullMeasurableSet]
      exact @measure_singleton ℝ _ (gaussianReal 0 1) hns 0
    exact measure_mono_null (fun s hs ↦ by simp [Set.mem_singleton_iff.mp hs]) h1
  have hae_one : (fun s : EuclideanSpace ℝ (Fin n) ↦
      ∑ i : Fin n, (‖s‖ ^ 2)⁻¹ * s.ofLp i ^ 2) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    have hne : ∀ᵐ s ∂μ, s ≠ 0 := by
      rw [ae_iff]; have hset : {s : EuclideanSpace ℝ (Fin n) | ¬ s ≠ 0} = {0} := by ext s; simp
      rwa [hset]
    filter_upwards [hne] with s hs; rw [← Finset.mul_sum]
    have hsum : ∑ i : Fin n, s.ofLp i ^ 2 = ‖s‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    rw [hsum, inv_mul_cancel₀ (sq_pos_of_pos (norm_pos_iff.mpr hs)).ne']
  have hsum_int : (n : ℝ) * (∫ s, (‖s‖ ^ 2)⁻¹ * s.ofLp j ^ 2 ∂μ) = 1 := by
    calc (n : ℝ) * (∫ s, (‖s‖ ^ 2)⁻¹ * s.ofLp j ^ 2 ∂μ)
        = ∑ i : Fin n, ∫ s, (‖s‖ ^ 2)⁻¹ * s.ofLp i ^ 2 ∂μ := by simp [h_same]
      _ = ∫ s, ∑ i : Fin n, (‖s‖ ^ 2)⁻¹ * s.ofLp i ^ 2 ∂μ :=
          (integral_finset_sum_eq μ Finset.univ _ fun i _ ↦ hint_bound i).symm
      _ = 1 := (integral_congr_ae hae_one).trans (by simp)
  exact (eq_div_iff hn_pos.ne').mpr (by linarith)

private lemma integral_stdGaussian_rayleigh [Nonempty (Fin n)] (R : Matrix (Fin n) (Fin n) ℝ) :
    ∫ s, (‖s‖ ^ 2)⁻¹ * ‖WithLp.toLp 2 (R *ᵥ s.ofLp)‖ ^ 2
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = frobeniusNorm R ^ 2 / (n : ℝ) := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hint_pair : ∀ j l : Fin n,
      Integrable (fun s : EuclideanSpace ℝ (Fin n) ↦ (‖s‖ ^ 2)⁻¹ * (s.ofLp j * s.ofLp l)) μ :=
    fun j l ↦ Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_mul]
      by_cases hs : s = 0
      · simp [hs]
      · rw [inv_mul_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hs)), mul_one]
        have hab : |s.ofLp j| * |s.ofLp l| ≤ s.ofLp j ^ 2 + s.ofLp l ^ 2 := by
          nlinarith [sq_nonneg (|s.ofLp j| - |s.ofLp l|), sq_abs (s.ofLp j), sq_abs (s.ofLp l)]
        by_cases hjl : j = l
        · subst hjl; rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
          have hjj : |s.ofLp j| * |s.ofLp j| = s.ofLp j ^ 2 := by rw [← sq, sq_abs]
          have h1 := Finset.single_le_sum (f := fun k : Fin n ↦ s.ofLp k ^ 2)
            (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
          rw [hjj] at hab ⊢; exact h1
        · have hpair_le : s.ofLp j ^ 2 + s.ofLp l ^ 2 ≤ ‖s‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
            have hsub := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun k : Fin n ↦ s.ofLp k ^ 2)
              (Finset.subset_univ ({j, l} : Finset (Fin n))) (fun _ _ _ ↦ sq_nonneg _)
            rwa [Finset.sum_pair hjl] at hsub
          exact hab.trans hpair_le)
  have hexpand : ∀ s : EuclideanSpace ℝ (Fin n),
      (‖s‖ ^ 2)⁻¹ * ‖WithLp.toLp 2 (R *ᵥ s.ofLp)‖ ^ 2 =
        ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n,
          (R k j * R k l) * ((‖s‖ ^ 2)⁻¹ * (s.ofLp j * s.ofLp l)) := fun s ↦ by
    rw [EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (R *ᵥ s.ofLp)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
    calc (‖s‖ ^ 2)⁻¹ * (∑ i, R k i * s.ofLp i) ^ 2
        = (‖s‖ ^ 2)⁻¹ * ∑ j : Fin n, ∑ l : Fin n,
            (R k j * s.ofLp j) * (R k l * s.ofLp l) := by
          congr 1; rw [pow_two, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
      _ = ∑ j : Fin n, ∑ l : Fin n,
            (R k j * R k l) * ((‖s‖ ^ 2)⁻¹ * (s.ofLp j * s.ofLp l)) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexpand]
  rw [integral_finset_sum_eq μ Finset.univ _ fun k _ ↦
    integrable_finset_sum_mem μ Finset.univ _ fun j _ ↦
      integrable_finset_sum_mem μ Finset.univ _ fun l _ ↦ (hint_pair j l).const_mul _]
  have hrow : ∀ k : Fin n,
      (∫ s, ∑ j : Fin n, ∑ l : Fin n,
        (R k j * R k l) * ((‖s‖ ^ 2)⁻¹ * (s.ofLp j * s.ofLp l)) ∂μ) =
        (∑ j : Fin n, R k j ^ 2) / (n : ℝ) := fun k ↦ by
    rw [integral_finset_sum_eq μ Finset.univ _ fun j _ ↦
      integrable_finset_sum_mem μ Finset.univ _ fun l _ ↦
        (hint_pair j l).const_mul _, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finset_sum_eq μ Finset.univ _ fun l _ ↦ (hint_pair j l).const_mul _]
    simp_rw [integral_const_mul]; rw [Finset.sum_eq_single j]
    · have hsq : (fun s : EuclideanSpace ℝ (Fin n) ↦ (‖s‖ ^ 2)⁻¹ * (s.ofLp j * s.ofLp j)) =
          fun s ↦ (‖s‖ ^ 2)⁻¹ * s.ofLp j ^ 2 := by ext s; ring
      rw [hsq, integral_stdGaussian_norm_sq_inv_coord_sq j]; ring
    · intro l _ hlj; rw [integral_stdGaussian_norm_sq_inv_coord_mul hlj.symm, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hrow, ← Finset.sum_div, frobeniusNorm_sq]

private lemma measurable_aaaUpdate_const (B J : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (fun s : EuclideanSpace ℝ (Fin n) ↦ aaaUpdate B J s) := by
  simp only [aaaUpdate_def]
  exact Measurable.ite (isClosed_singleton.measurableSet.compl.preimage (by fun_prop))
    (by fun_prop) measurable_const

/-- **Lemma 4.9 (`\label{eq:ssig}`, random Gaussian version)**: For `s ~ N(0, I_n)`,
`𝔼_s[σ(AAA(B, J(x), s), J*)] ≤ (1 - 1 / (2 n)) σ(B, J*) + (2 - 1 / (2 n)) M r(x, x*)`. -/
theorem random_jacErr_cond_exp_bound [Nonempty (Fin n)]
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hLip : HasJacobianLipschitzAt J xStar M)
    (x : EuclideanSpace ℝ (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ) :
    ∫ s, jacErrNorm (aaaUpdate B (J x) s) (J xStar)
        ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤
      (1 - 1 / (2 * (n : ℝ))) * jacErrNorm B (J xStar) +
        (2 - 1 / (2 * (n : ℝ))) * M * errRadius x xStar := by
  have hLip' := (hasJacobianLipschitzAt_iff J xStar M).mp hLip
  set μ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hn_ge_one : (1 : ℝ) ≤ n := one_le_cast_of_nonempty
  have hcoeff_nn : 0 ≤ 1 - 1 / (2 * (n : ℝ)) := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
    linarith
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun s ↦ frobeniusNorm (aaaUpdate B (J x) s - J x)
  have hg_meas : Measurable g := by
    have h1 := measurable_aaaUpdate_const B (J x); simp_rw [g, frobeniusNorm_def]; fun_prop
  have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ by dsimp only [g]; exact frobeniusNorm_nonneg _
  have hg_bound : ∀ s, g s ≤ frobeniusNorm (B - J x) := fun s ↦ by
    have h := frobeniusNorm_aaaUpdate_sub_sq_le B (J x) s
    have hnonneg : 0 ≤ (‖s‖ ^ 2)⁻¹ * ‖WithLp.toLp 2 ((J x - B) *ᵥ s.ofLp)‖ ^ 2 := by positivity
    nlinarith [hg_nn s, frobeniusNorm_nonneg (B - J x)]
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (frobeniusNorm (B - J x))
      (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn s)]; exact hg_bound s)
  have hg_sq_int : Integrable (fun s ↦ g s ^ 2) μ :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (frobeniusNorm (B - J x) ^ 2)
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (by rw [abs_of_nonneg (hg_nn s),
          abs_of_nonneg (frobeniusNorm_nonneg _)]; exact hg_bound s))
  have hjensen : (∫ s, g s ∂μ) ^ 2 ≤ ∫ s, g s ^ 2 ∂μ := by
    simpa using ConvexOn.map_integral_le (convexOn_pow 2) (Continuous.continuousOn (by fun_prop))
      isClosed_Ici (ae_of_all _ fun s ↦ Set.mem_Ici.mpr (hg_nn s)) hg_int hg_sq_int
  have hray_int : Integrable (fun s : EuclideanSpace ℝ (Fin n) ↦
      (‖s‖ ^ 2)⁻¹ * ‖WithLp.toLp 2 ((J x - B) *ᵥ s.ofLp)‖ ^ 2) μ :=
    Integrable.of_bound (by fun_prop) (opNorm (J x - B) ^ 2) (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hs : s = 0
      · have : 0 ≤ opNorm (J x - B) ^ 2 := sq_nonneg _; simp [hs, this]
      · rw [inv_mul_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hs)), mul_comm]
        have hmv := opNorm_mulVec_le (J x - B) s
        nlinarith [norm_nonneg (WithLp.toLp 2 ((J x - B) *ᵥ s.ofLp)),
          mul_nonneg (opNorm_nonneg (J x - B)) (norm_nonneg s)])
  have hsq_exp : ∫ s, g s ^ 2 ∂μ ≤ (1 - 1 / (n : ℝ)) * frobeniusNorm (B - J x) ^ 2 := by
    calc ∫ s, g s ^ 2 ∂μ
        ≤ ∫ s, (frobeniusNorm (B - J x) ^ 2 -
            (‖s‖ ^ 2)⁻¹ * ‖WithLp.toLp 2 ((J x - B) *ᵥ s.ofLp)‖ ^ 2) ∂μ :=
          integral_mono hg_sq_int ((integrable_const _).sub hray_int)
            (frobeniusNorm_aaaUpdate_sub_sq_le B (J x))
      _ = (1 - 1 / (n : ℝ)) * frobeniusNorm (B - J x) ^ 2 := by
          rw [integral_sub (integrable_const _) hray_int, integral_const,
            integral_stdGaussian_rayleigh, frobeniusNorm_sub_comm (J x) B]; simp; ring
  have hg_exp : ∫ s, g s ∂μ ≤ (1 - 1 / (2 * (n : ℝ))) * frobeniusNorm (B - J x) := by
    have hsq_le : (∫ s, g s ∂μ) ^ 2 ≤ ((1 - 1 / (2 * (n : ℝ))) * frobeniusNorm (B - J x)) ^ 2 := by
      rw [mul_pow]; exact hjensen.trans (hsq_exp.trans (mul_le_mul_of_nonneg_right
        (sqrt_one_sub_inv_le hn_ge_one) (sq_nonneg _)))
    nlinarith [integral_nonneg (f := g) (μ := μ) hg_nn,
      mul_nonneg hcoeff_nn (frobeniusNorm_nonneg (B - J x))]
  have htarget_int : Integrable (fun s ↦ jacErrNorm (aaaUpdate B (J x) s) (J xStar)) μ :=
    Integrable.of_bound ((by
      have h1 := measurable_aaaUpdate_const B (J x)
      simp_rw [jacErrNorm_def, frobeniusNorm_def]; fun_prop : Measurable _)).aestronglyMeasurable
      (jacErrNorm B (J xStar) + M * errRadius x xStar) (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by rw [jacErrNorm_def]; exact frobeniusNorm_nonneg _)]
        exact jacErr_step_le hLip x B s)
  have hsub_le : frobeniusNorm (B - J x) ≤
      frobeniusNorm (B - J xStar) + frobeniusNorm (J x - J xStar) := by
    rw [show B - J x = (B - J xStar) - (J x - J xStar) by abel]; exact frobeniusNorm_sub_le _ _
  have hmul1 := mul_le_mul_of_nonneg_left hsub_le hcoeff_nn
  have hmul2 := mul_le_mul_of_nonneg_left (hLip'.2 x) (show 0 ≤ 2 - 1 / (2 * (n : ℝ)) by linarith)
  have hint_le : ∫ s, jacErrNorm (aaaUpdate B (J x) s) (J xStar) ∂μ ≤
      (∫ s, g s ∂μ) + frobeniusNorm (J x - J xStar) := by
    calc ∫ s, jacErrNorm (aaaUpdate B (J x) s) (J xStar) ∂μ
        ≤ ∫ s, (g s + frobeniusNorm (J x - J xStar)) ∂μ :=
          integral_mono htarget_int (hg_int.add (integrable_const _)) fun s ↦ by
            rw [jacErrNorm_def, show aaaUpdate B (J x) s - J xStar =
              (aaaUpdate B (J x) s - J x) + (J x - J xStar) by abel]
            exact frobeniusNorm_add_le _ _
      _ = (∫ s, g s ∂μ) + frobeniusNorm (J x - J xStar) := by
          rw [integral_add hg_int (integrable_const _), integral_const]; simp
  rw [jacErrNorm_def, errRadius_def]; linarith

end FrobeniusContraction

section ContractionRates

variable {n : ℕ}

/-- Combined one-step algebraic bound on `r_{k+1}` and `σ_{k+1} + 3 M r_{k+1}`. -/
theorem combined_step_algebra [Nonempty (Fin n)]
    {c M σ r σNext rNext : ℝ}
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hσ : 0 ≤ σ) (hr : 0 ≤ r)
    (hSmall : (n : ℝ) * c * M * r ≤ 1 / 24)
    (hc_step : c * (σ + M * r) ≤ 1 / 3)
    (hr_step : rNext ≤ ((3 * c * M * r / 2 + c * σ) / (1 - c * (σ + M * r))) * r)
    (hσ_step : σNext ≤ (1 - 1 / (2 * (n : ℝ))) * σ + (2 - 1 / (2 * (n : ℝ))) * M * r) :
    rNext ≤ (3 / 2 : ℝ) * c * (σ + 3 * M * r) * r ∧
      σNext + 3 * M * rNext ≤ (1 - 1 / (4 * (n : ℝ))) * (σ + 3 * M * r) := by
  have hn_ge_one : (1 : ℝ) ≤ n := one_le_cast_of_nonempty; have hn_pos : (0 : ℝ) < n := by linarith
  have hnum_nn : 0 ≤ 3 * c * M * r / 2 + c * σ := by positivity
  have h23 : (0 : ℝ) < 2 / 3 := by norm_num
  have hr_simp : rNext ≤ (3 / 2 : ℝ) * (3 * c * M * r / 2 + c * σ) * r :=
    hr_step.trans ((mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hnum_nn h23 (by linarith)) hr).trans_eq (by ring))
  have hr_bound : rNext ≤ (3 / 2 : ℝ) * c * (σ + 3 * M * r) * r := by
    have hle : 3 * c * M * r / 2 + c * σ ≤ c * (σ + 3 * M * r) := by
      have : 0 ≤ c * M * r := by positivity
      linarith
    have h32 : (0 : ℝ) ≤ 3 / 2 := by norm_num
    exact hr_simp.trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle h32) hr).trans_eq (by ring))
  have hcMr : c * M * r ≤ 1 / (24 * (n : ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h16_nn : 0 ≤ 1 / (16 * (n : ℝ)) := by positivity
  have h1 : 1 - 1 / (2 * (n : ℝ)) + 9 * c * M * r / 2 ≤ 1 - 1 / (4 * (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hcMr (show (0 : ℝ) ≤ 9 / 2 by norm_num)
    linarith [show 9 * (1 / (24 * (n : ℝ))) / 2 = 3 * (1 / (16 * (n : ℝ))) by ring,
      show 1 / (4 * (n : ℝ)) = 4 * (1 / (16 * (n : ℝ))) by ring,
      show 1 - 1 / (2 * (n : ℝ)) = 1 - 1 / (4 * (n : ℝ)) - 1 / (4 * (n : ℝ)) by field_simp; ring]
  have h2 : 2 / 3 - 1 / (6 * (n : ℝ)) + 9 * c * M * r / 4 ≤ 1 - 1 / (4 * (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hcMr (show (0 : ℝ) ≤ 9 / 4 by norm_num)
    have h17 : 17 / (96 * (n : ℝ)) ≤ 17 / 96 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith [show 9 * (1 / (24 * (n : ℝ))) / 4 = 9 / (96 * (n : ℝ)) by ring,
      show 1 / (4 * (n : ℝ)) = 1 / (6 * (n : ℝ)) + 1 / (12 * (n : ℝ)) by field_simp; ring,
      show 1 / (12 * (n : ℝ)) + 9 / (96 * (n : ℝ)) = 17 / (96 * (n : ℝ)) by field_simp; ring]
  have hcomb : σNext + 3 * M * rNext ≤ (1 - 1 / (4 * (n : ℝ))) * (σ + 3 * M * r) := by
    calc σNext + 3 * M * rNext
        ≤ ((1 - 1 / (2 * (n : ℝ))) * σ + (2 - 1 / (2 * (n : ℝ))) * M * r) +
            3 * M * ((3 / 2 : ℝ) * (3 * c * M * r / 2 + c * σ) * r) :=
          add_le_add hσ_step (mul_le_mul_of_nonneg_left hr_simp (by positivity))
      _ = (1 - 1 / (2 * (n : ℝ)) + 9 * c * M * r / 2) * σ +
            (2 / 3 - 1 / (6 * (n : ℝ)) + 9 * c * M * r / 4) * (3 * M * r) := by ring
      _ ≤ (1 - 1 / (4 * (n : ℝ))) * (σ + 3 * M * r) := by
          linarith [mul_le_mul_of_nonneg_right h1 hσ,
            mul_le_mul_of_nonneg_right h2 (show 0 ≤ 3 * M * r by positivity)]
  exact ⟨hr_bound, hcomb⟩

/-- **Lemma 4.10, Part 1 (`\label{lem:rr}`, `\label{eq:rr_a}`)**: Under `n c M r_0 ≤ 1 / 24` and
`c (σ_0 + 4 M r_0) ≤ 1 / 3`, greedy `AAA` satisfies `r_{k+1} ≤ ρ_k r_k`. -/
theorem greedy_radius_contraction [Nonempty (Fin n)]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {M : ℝ}
    (hF : HasDifferentiableJacobian F J) (hLip : HasJacobianLipschitzAt J xStar M)
    (hRoot : IsNondegenerateRoot F J xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) (B₀ : Matrix (Fin n) (Fin n) ℝ)
    (hSmall : (n : ℝ) * invJacNorm (J xStar) * M * errRadius x₀ xStar ≤ 1 / 24)
    (hInit : invJacNorm (J xStar) *
      (jacErrNorm B₀ (J xStar) + 4 * M * errRadius x₀ xStar) ≤ 1 / 3) (k : ℕ) :
    let iter := greedyAAAIter F J x₀ B₀
    let r := fun t ↦ errRadius (iter t).1 xStar
    r (k + 1) ≤ greedyRateFactor n (invJacNorm (J xStar)) M
      (jacErrNorm B₀ (J xStar)) (errRadius x₀ xStar) k * r k := by
  intro iter r; set σ := fun t ↦ jacErrNorm (iter t).2 (J xStar); set c := invJacNorm (J xStar)
  have hc : 0 ≤ c := by dsimp only [c]; rw [invJacNorm_def]; exact opNorm_nonneg _
  have hM : 0 ≤ M := ((hasJacobianLipschitzAt_iff J xStar M).mp hLip).1
  have hn_ge_one : (1 : ℝ) ≤ n := one_le_cast_of_nonempty
  have hr_nn : ∀ t, 0 ≤ r t := fun t ↦ by dsimp only [r]; rw [errRadius_def]; exact norm_nonneg _
  have hSmall0 : (n : ℝ) * c * M * r 0 ≤ 1 / 24 := by
    dsimp only [r, iter]; simpa only [greedyAAAIter_zero] using hSmall
  set ω_g : ℕ → EuclideanSpace ℝ (Fin n) := fun t ↦ greedyDirection (iter t).2 (J (iter t).1)
  have hhalf : ∀ t, r (t + 1) ≤ r t / 2 ∧ c * (σ t + M * r t) ≤ 1 / 3 := fun t ↦ by
    have h := radius_halving_of_init hF hLip hRoot x₀ B₀ ω_g hInit t
    have heq : ∀ m, randomAAAIter F J x₀ B₀ ω_g m = iter m :=
      fun m ↦ (greedyAAAIter_eq_randomAAAIter F J x₀ B₀ m).symm
    dsimp only at h; rw [heq (t + 1), heq t] at h; exact ⟨h.1, h.2.2⟩
  have hr_le_r0 : ∀ t, r t ≤ r 0 := fun t ↦ by
    induction t with
    | zero => exact le_rfl
    | succ t ih => linarith [(hhalf t).1, hr_nn t]
  have hstep : ∀ t, r (t + 1) ≤ (3 / 2 : ℝ) * c * (σ t + 3 * M * r t) * r t ∧
      σ (t + 1) + 3 * M * r (t + 1) ≤ (1 - 1 / (4 * (n : ℝ))) * (σ t + 3 * M * r t) := fun t ↦ by
    have hr_bound := (one_step_radius_bound hF hLip hRoot (iter t).1 (iter t).2
      (lt_of_le_of_lt (hhalf t).2 (by norm_num))).2
    exact combined_step_algebra hc hM
      (by dsimp only [σ]; rw [jacErrNorm_def]; exact frobeniusNorm_nonneg _)
      (hr_nn t) ((mul_le_mul_of_nonneg_left (hr_le_r0 t) (by positivity)).trans hSmall0) (hhalf t).2
      (by simpa only [r, σ, iter, greedyAAAIter_succ, greedyAAAStep_def] using hr_bound)
      (greedy_jacErr_step_bound hLip x₀ B₀ t)
  have hnn : 0 ≤ 1 - 1 / (4 * (n : ℝ)) := by
    have : 1 / (4 * (n : ℝ)) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hdecay : ∀ t, σ t + 3 * M * r t ≤ (1 - 1 / (4 * (n : ℝ))) ^ t * (σ 0 + 3 * M * r 0) :=
    fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih => exact (hstep t).2.trans ((mul_le_mul_of_nonneg_left ih hnn).trans_eq (by ring))
  rw [greedyRateFactor_def]
  have hpref : 0 ≤ (3 / 2 : ℝ) * c := by positivity
  calc r (k + 1) ≤ (3 / 2 : ℝ) * c * (σ k + 3 * M * r k) * r k := (hstep k).1
    _ ≤ (3 / 2 : ℝ) * (1 - 1 / (4 * (n : ℝ))) ^ k * c *
          (jacErrNorm B₀ (J xStar) + 3 * M * errRadius x₀ xStar) * r k := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hdecay k) hpref) (hr_nn k)
        simp only [σ, r, iter, greedyAAAIter_zero] at this; linarith

end ContractionRates

end Papers.arxiv_2403_16734
