module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yurii Nesterov, "Local and Global Convergence of Greedy Parabolic Target-Following Methods for
Linear Programming", arXiv:2412.14934 (v1), https://arxiv.org/abs/2412.14934. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2412_14934.CorrectorStep
public import Papers.arxiv_2412_14934.LocalBounds

/-!
# Tangential Parabolic Target-Following Method (TPTFM)

Formalizes the analytic-center identities, TPTFM predictor step, local convergence rate, global
$O(\sqrt{n} \ln(\dots))$ target potential decay, and step existence for the Tangential Parabolic
Target-Following Method (`arXiv:2412.14934v1`, Sections 2 and 4):

1. **Analytic center relations**: `analyticCenter_xs_eq`, `analyticCenter_dotProduct_eq`, and
   `analyticCenter_v0_sub_dotProduct_eq`.
2. **TPTFM predictor formulas & bounds**: `tptfmPredRhs`, `tptfmG`, `tptfmPerturb`,
   `tptfm_residualVec_eq`, `tptfm_funcProxPsi_eq`, `tptfm_r_le_vecNorm_perturb_div`,
   `tptfmPredRhs_vecNorm_sq_le`, `targetCenterShift_vecNorm_sq_le`, `targetCenterShift_vecNorm_le`,
   and `targetCenterShift_trunc_vecNorm_le`.
3. **Local convergence**: `tptfm_r_le_local`, `tptfm_one_sub_alpha_r_le`,
   `tptfm_local_quad_decay_of_tau`, `tptfm_local_quad_decay`, and `tptfm_local_quad_decay_central`.
4. **Global potential decay & TPTFM transitions**: `tptfmGamma`, `sqrt_div_le_tptfmGamma`,
   `tptfm_global_decay`, `IsTPTFMStep`, `IsTPTFMSeq`, `IsTPTFMStep.potential_invariant`,
   `exists_ray_decay_step`, and `exists_tptfmStep`.

## Main declarations

- `analyticCenter_xs_eq`, `analyticCenter_dotProduct_eq`, `analyticCenter_v0_sub_dotProduct_eq`.
- `tptfmPredRhs`, `tptfmPredRhs_eq_neg_add`, `tptfmG`, `sum_tptfmG`, `tptfmPerturb`,
  `sum_tptfmPerturb`, `tptfm_residualVec_eq`, `tptfm_funcProxPsi_eq`,
  `tptfm_r_le_vecNorm_perturb_div`, `targetCenterShift_vecNorm_sq_le`,
  `targetCenterShift_vecNorm_le`, `targetCenterShift_trunc_vecNorm_le`,
  `tptfmPredRhs_vecNorm_sq_le`.
- `tptfm_r_le_local`, `tptfm_one_sub_alpha_r_le`, `tptfm_local_quad_decay_of_tau`,
  `tptfm_local_quad_decay`, `tptfm_local_quad_decay_central`.
- `tptfmGamma`, `tptfmGamma_pos`, `tptfmGamma_le_third`, `sqrt_div_le_tptfmGamma`,
  `tptfm_global_decay`, `IsTPTFMStep`, `IsTPTFMSeq`, `IsTPTFMStep.potential_invariant`,
  `exists_ray_decay_step`, `exists_tptfmStep`.

## Source correspondence

Compiled source `arXiv:2412.14934v1` (`main.tex`):
- `\label{def-UW}`, `\label{eq-W0}`: `analyticCenter_xs_eq`,
  `analyticCenter_dotProduct_eq`, `analyticCenter_v0_sub_dotProduct_eq`.
- `\label{eq-PGrow}`, `\label{eq-Size}`: `tptfmG`, `tptfmPerturb`,
  `tptfm_residualVec_eq`, `tptfm_funcProxPsi_eq`, `tptfm_r_le_vecNorm_perturb_div`.
- `\label{eq-DA}`, `\label{eq-BB1}`:
  `tptfmPredRhs_vecNorm_sq_le`, `targetCenterShift_vecNorm_sq_le`, `tptfm_r_le_local`,
  `tptfm_one_sub_alpha_r_le`.
- `\label{th-Quad}`: `tptfm_local_quad_decay_of_tau`,
  `tptfm_local_quad_decay`, `tptfm_local_quad_decay_central`.
- `\label{met-AffinePT}`, `\label{eq-Rate}`: `tptfmGamma`, `tptfm_global_decay`, `IsTPTFMStep`,
  `IsTPTFMSeq`, `exists_tptfmStep`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_14934

open scoped Matrix
open Optimization.InteriorPoint

section PrivateHelpers

private lemma dotProduct_nonneg_self {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma vecNorm_option_split {n : Type*} [Fintype n] (v : Option n → ℝ) :
    vecNorm v ^ 2 = v none ^ 2 + vecNorm (fun j ↦ v (some j)) ^ 2 := by
  rw [vecNorm_sq_eq_sum_sq, vecNorm_sq_eq_sum_sq, Fintype.sum_option]

private lemma vecNorm_trunc_le_option {n : Type*} [Fintype n] (v : Option n → ℝ) :
    vecNorm (fun j ↦ v (some j)) ≤ vecNorm v := by
  refine le_of_sq_le_sq ?_ (vecNorm_nonneg _)
  rw [vecNorm_option_split]; linarith [sq_nonneg (v none)]

private lemma vecNorm_zero_head_option {n : Type*} [Fintype n] (u : n → ℝ) :
    vecNorm (fun i : Option n ↦ match i with | none => 0 | some j => u j) = vecNorm u := by
  refine le_antisymm ?_
    (vecNorm_trunc_le_option (fun i : Option n ↦ match i with | none => 0 | some j => u j))
  refine le_of_sq_le_sq ?_ (vecNorm_nonneg _)
  rw [vecNorm_option_split]; simp

private lemma eleven_sqrt_two_lt_sixteen : 11 * Real.sqrt 2 < 16 := by
  have hsq : (11 * Real.sqrt 2) ^ 2 < 16 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq

private lemma local_nbhd_of_feasible_tau {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    [DecidableEq k] [Nonempty m] [Nonempty k] {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ}
    {c xStar sStar x s : m ⊕ k → ℝ} {y : m → ℝ} {v0_0 v0 τ : ℝ} {v : m ⊕ k → ℝ}
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hv0 : v0 = τ * v0_0) (hnbhd : 4 * basisKappaOp A * v0_0 ≤ piStar xStar sStar) :
    4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar := by
  have hv0_nn : 0 ≤ v0 := (pos_of_isParabolicTarget hfeas.isParabolicTarget).le
  have hv0_le : v0 ≤ v0_0 := by
    have hv0_0_nn : 0 ≤ v0_0 := by
      rcases eq_or_lt_of_le hτ0 with h0 | hpos
      · have : 0 < v0 := pos_of_isParabolicTarget hfeas.isParabolicTarget
        rw [← h0, zero_mul] at hv0
        linarith
      · exact nonneg_of_mul_nonneg_right (hv0 ▸ hv0_nn) hpos
    rw [hv0]; nlinarith
  have hgap_le : s ⬝ᵥ x ≤ v0_0 := hfeas.dotProduct_lt.le.trans hv0_le
  exact (mul_le_mul_of_nonneg_left hgap_le
    (mul_nonneg (by norm_num) (basisKappaOp_nonneg A))).trans hnbhd

private lemma ratio_factor_ge_one {n : Type*} [Fintype n] {v0 : ℝ} {v : n → ℝ}
    (ht : IsParabolicTarget v0 v) : 1 ≤ v0 / (v0 - v ⬝ᵥ v) :=
  (one_le_div (sub_pos.mpr ht)).mpr (by linarith [dotProduct_nonneg_self v])

private lemma beta_div_one_sub_le {r βk : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hβk : βk ≤ r / (2 + r)) :
    βk / (1 - βk) ≤ r / 2 ∧ βk < 1 / 3 ∧ 1 - βk > 2 / 3 := by
  have hβ_lt : r / (2 + r) < 1 / 3 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h1 : βk < 1 / 3 := lt_of_le_of_lt hβk hβ_lt
  have h2 : 1 - βk > 2 / 3 := by linarith
  have h1β : 0 < 1 - βk := by linarith
  refine ⟨?_, h1, h2⟩
  rw [div_le_div_iff₀ h1β (by norm_num)]
  have hmul := mul_le_mul_of_nonneg_right hβk (by linarith : (0 : ℝ) ≤ 2 + r)
  rw [div_mul_cancel₀ _ (by linarith)] at hmul
  linarith

private lemma two_mul_norm_quad_coeff_le {n : Type*} [Fintype n] [Nonempty n] {v0 τ : ℝ}
    {v_0 : n → ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hv0 : 0 < v0) (hv_dot : v_0 ⬝ᵥ v_0 ≤ v0) :
    (v0 ^ 2 / ((Fintype.card n : ℝ) + 1) +
        4 * v0 * (v_0 ⬝ᵥ v_0) * τ / ((Fintype.card n : ℝ) + 1) ^ 2 +
        4 * τ ^ 2 * (v_0 ⬝ᵥ v_0) ^ 2) ≤
      (11 / 2 : ℝ) * v0 ^ 2 := by
  have hcard : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr Fintype.card_pos
  have hn1 : (2 : ℝ) ≤ (Fintype.card n : ℝ) + 1 := by linarith
  have h1 : v0 ^ 2 / ((Fintype.card n : ℝ) + 1) ≤ v0 ^ 2 / 2 :=
    div_le_div_of_nonneg_left (sq_nonneg v0) (by norm_num) hn1
  have h2_num : 4 * v0 * (v_0 ⬝ᵥ v_0) * τ ≤ 4 * v0 ^ 2 := by
    have hvv0 : 0 ≤ v_0 ⬝ᵥ v_0 := dotProduct_nonneg_self v_0
    nlinarith [mul_le_mul_of_nonneg_right hv_dot hτ0]
  have h2 : 4 * v0 * (v_0 ⬝ᵥ v_0) * τ / ((Fintype.card n : ℝ) + 1) ^ 2 ≤ v0 ^ 2 := by
    calc 4 * v0 * (v_0 ⬝ᵥ v_0) * τ / ((Fintype.card n : ℝ) + 1) ^ 2
        ≤ (4 * v0 ^ 2) / (2 ^ 2) := div_le_div₀ (by positivity) h2_num (by norm_num) (by nlinarith)
      _ = v0 ^ 2 := by ring
  have h3 : 4 * τ ^ 2 * (v_0 ⬝ᵥ v_0) ^ 2 ≤ 4 * v0 ^ 2 := by
    have hvv0 : 0 ≤ v_0 ⬝ᵥ v_0 := dotProduct_nonneg_self v_0
    have hτ_sq : τ ^ 2 ≤ 1 := by nlinarith
    have hv_sq : (v_0 ⬝ᵥ v_0) ^ 2 ≤ v0 ^ 2 := by nlinarith
    nlinarith
  linarith

end PrivateHelpers

/-! ### 1. Analytic Center Relations -/

section AnalyticCenter

variable {n : Type*} [Fintype n]

/-- At the analytic center (`funcProxPsi x s v0 v = 0`), every complementarity product equals
`v i ^ 2 + targetRho v0 v`. -/
theorem analyticCenter_xs_eq {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i) (hpsi : funcProxPsi x s v0 v = 0)
    (i : n) : x i * s i = v i ^ 2 + targetRho v0 v := by
  have heq := (funcProxPsi_eq_zero_iff hr).mp hpsi (some i)
  rw [residualVec_some] at heq; linarith

/-- At the analytic center (`funcProxPsi x s v0 v = 0`), the duality gap satisfies
`s ⬝ᵥ x = v ⬝ᵥ v + n * ρ(w) = (n * v0 + v ⬝ᵥ v) / (n + 1)`. -/
theorem analyticCenter_dotProduct_eq {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i) (hpsi : funcProxPsi x s v0 v = 0) :
    s ⬝ᵥ x = v ⬝ᵥ v + (Fintype.card n : ℝ) * targetRho v0 v ∧
      s ⬝ᵥ x = ((Fintype.card n : ℝ) * v0 + v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) := by
  have h1 : s ⬝ᵥ x = v ⬝ᵥ v + (Fintype.card n : ℝ) * targetRho v0 v := by
    calc s ⬝ᵥ x = ∑ i : n, x i * s i := Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      _ = ∑ i : n, (v i ^ 2 + targetRho v0 v) :=
          Finset.sum_congr rfl fun i _ ↦ analyticCenter_xs_eq hr hpsi i
      _ = v ⬝ᵥ v + (Fintype.card n : ℝ) * targetRho v0 v := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ sq (v i)
  refine ⟨h1, ?_⟩
  rw [h1, targetRho_def]
  have hden : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- At the analytic center (`funcProxPsi x s v0 v = 0`), `v0 - s ⬝ᵥ x = targetRho v0 v`. -/
theorem analyticCenter_v0_sub_dotProduct_eq {x s : n → ℝ} {v0 : ℝ} {v : n → ℝ}
    (hr : ∀ i : Option n, 0 < residualVec x s v0 v i) (hpsi : funcProxPsi x s v0 v = 0) :
    v0 - s ⬝ᵥ x = targetRho v0 v := by
  have heq := (funcProxPsi_eq_zero_iff hr).mp hpsi none
  rwa [residualVec_none] at heq

end AnalyticCenter

/-! ### 2. Tangential Parabolic Target-Following Method -/

section TPTFM

section TPTFMDefs

variable {n : Type*} [Fintype n]

/-- Predictor right-hand side in `TPTFM`:
`d_a i = (v ⬝ᵥ v) / (n + 1) - targetRho v0 v - 2 * v i ^ 2`. -/
noncomputable def tptfmPredRhs (v0 : ℝ) (v : n → ℝ) : n → ℝ :=
  fun i ↦ (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) - targetRho v0 v - 2 * v i ^ 2

lemma tptfmPredRhs_def (v0 : ℝ) (v : n → ℝ) :
    tptfmPredRhs v0 v = fun i ↦ (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) - targetRho v0 v -
      2 * v i ^ 2 := rfl

@[simp, grind =] lemma tptfmPredRhs_apply (v0 : ℝ) (v : n → ℝ) (i : n) :
    tptfmPredRhs v0 v i = (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) - targetRho v0 v -
      2 * v i ^ 2 := rfl

/-- Equivalent form of `tptfmPredRhs` via `v0 / (n + 1) = targetRho v0 v + (v ⬝ᵥ v) / (n + 1)`. -/
theorem tptfmPredRhs_eq_neg_add (v0 : ℝ) (v : n → ℝ) (i : n) :
    tptfmPredRhs v0 v i = v0 / ((Fintype.card n : ℝ) + 1) - 2 * (v i ^ 2 + targetRho v0 v) := by
  rw [tptfmPredRhs_apply, targetRho_def]
  have hden : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Quadratic perturbation vector `g` in `TPTFM`. -/
noncomputable def tptfmG (v dx ds : n → ℝ) : Option n → ℝ
  | none => (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1)
  | some i => dx i * ds i - v i ^ 2 + (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1)

lemma tptfmG_def (v dx ds : n → ℝ) :
    tptfmG v dx ds = fun
      | none => (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1)
      | some i => dx i * ds i - v i ^ 2 + (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) := rfl

@[simp, grind =] lemma tptfmG_none (v dx ds : n → ℝ) :
    tptfmG v dx ds none = (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) := rfl

@[simp, grind =] lemma tptfmG_some (v dx ds : n → ℝ) (i : n) :
    tptfmG v dx ds (some i) = dx i * ds i - v i ^ 2 + (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) := rfl

/-- Zero-sum property of `tptfmG` whenever `ds ⬝ᵥ dx = 0`. -/
theorem sum_tptfmG {m : Type*} [Fintype m] {A : Matrix m n ℝ} {x s d dx ds : n → ℝ} {dy : m → ℝ}
    (hutd : IsUTD A x s d dx ds dy) (v : n → ℝ) : ∑ i : Option n, tptfmG v dx ds i = 0 := by
  rw [Fintype.sum_option, tptfmG_none]
  simp_rw [tptfmG_some]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hdsx : ∑ i : n, dx i * ds i = 0 := by
    have h := hutd.dotProduct_eq_zero
    simpa [dotProduct, mul_comm] using h
  have hv2 : ∑ i : n, v i ^ 2 = v ⬝ᵥ v :=
    Finset.sum_congr rfl fun i _ ↦ sq (v i)
  rw [hdsx, hv2]
  have hden : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Perturbation vector `A(α) = r(z) - ρ(w) e + α ^ 2 * g` along the `TPTFM` predictor ray. -/
noncomputable def tptfmPerturb (x s : n → ℝ) (v0 : ℝ) (v dx ds : n → ℝ) (α : ℝ) : Option n → ℝ :=
  fun i ↦ (residualVec x s v0 v i - targetRho v0 v) + α ^ 2 * tptfmG v dx ds i

lemma tptfmPerturb_def (x s : n → ℝ) (v0 : ℝ) (v dx ds : n → ℝ) (α : ℝ) :
    tptfmPerturb x s v0 v dx ds α =
      fun i ↦ (residualVec x s v0 v i - targetRho v0 v) + α ^ 2 * tptfmG v dx ds i := rfl

@[simp, grind =] lemma tptfmPerturb_apply (x s : n → ℝ) (v0 : ℝ) (v dx ds : n → ℝ) (α : ℝ)
    (i : Option n) :
    tptfmPerturb x s v0 v dx ds α i =
      (residualVec x s v0 v i - targetRho v0 v) + α ^ 2 * tptfmG v dx ds i := rfl

/-- Zero-sum property of `tptfmPerturb` under any UTD vector `(dx, ds, dy)`. -/
theorem sum_tptfmPerturb {m : Type*} [Fintype m] {A : Matrix m n ℝ} {x s d dx ds : n → ℝ}
    {dy : m → ℝ} (hutd : IsUTD A x s d dx ds dy) (v0 : ℝ) (v : n → ℝ) (α : ℝ) :
    ∑ i : Option n, tptfmPerturb x s v0 v dx ds α i = 0 := by
  simp only [tptfmPerturb_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_residualVec,
    Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, ← Finset.mul_sum, sum_tptfmG hutd v]
  ring

/-- Closed-form residual identity along the `TPTFM` predictor ray. -/
theorem tptfm_residualVec_eq {m : Type*} [Fintype m] {A : Matrix m n ℝ} {x s dx ds : n → ℝ}
    {dy : m → ℝ} {v0 : ℝ} {v : n → ℝ} (hutd : IsUTD A x s (tptfmPredRhs v0 v) dx ds dy)
    (α : ℝ) (i : Option n) :
    residualVec (x + α • dx) (s + α • ds) ((1 - α) * v0) ((1 - α) • v) i =
      targetRho ((1 - α) * v0) ((1 - α) • v) + tptfmPerturb x s v0 v dx ds α i := by
  rw [targetRho_greedy_eq, tptfmPerturb_apply]
  cases i with
  | none =>
    have hsum_d : s ⬝ᵥ dx + ds ⬝ᵥ x =
        (Fintype.card n : ℝ) * ((v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) - targetRho v0 v) -
          2 * (v ⬝ᵥ v) := by
      have hv2 : ∑ j : n, v j ^ 2 = v ⬝ᵥ v :=
        Finset.sum_congr rfl fun j _ ↦ sq (v j)
      calc s ⬝ᵥ dx + ds ⬝ᵥ x = ∑ j : n, (x j * ds j + s j * dx j) := by
            simp only [dotProduct, Finset.sum_add_distrib]
            rw [Finset.sum_congr rfl fun j _ ↦ mul_comm (s j) (dx j),
              Finset.sum_congr rfl fun j _ ↦ mul_comm (ds j) (x j), add_comm]
        _ = ∑ j : n, tptfmPredRhs v0 v j := Finset.sum_congr rfl fun j _ ↦ hutd.comp_eq j
        _ = (Fintype.card n : ℝ) * ((v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) - targetRho v0 v) -
              2 * (v ⬝ᵥ v) := by
            simp only [tptfmPredRhs_apply, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, hv2]
            ring
    have hdot : (s + α • ds) ⬝ᵥ (x + α • dx) =
        s ⬝ᵥ x + α * (s ⬝ᵥ dx + ds ⬝ᵥ x) + α ^ 2 * (ds ⬝ᵥ dx) := by
      rw [add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [residualVec_none, residualVec_none, tptfmG_none, hdot, hutd.dotProduct_eq_zero, mul_zero,
      add_zero, hsum_d, targetRho_def]
    have hden : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]; ring
  | some j =>
    have hc := hutd.comp_eq j
    rw [tptfmPredRhs_apply] at hc
    simp only [residualVec_some, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tptfmG_some]
    have hxj : (x j + α * dx j) * (s j + α * ds j) =
        x j * s j + α * (x j * ds j + s j * dx j) + α ^ 2 * (dx j * ds j) := by ring
    rw [hxj, hc]; ring

/-- Closed-form functional proximity identity along `TPTFM` predictor ray. -/
theorem tptfm_funcProxPsi_eq {m : Type*} [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ}
    {c x s dx ds : n → ℝ} {y dy : m → ℝ} {v0 : ℝ} {v : n → ℝ} {α : ℝ}
    (hutd : IsUTD A x s (tptfmPredRhs v0 v) dx ds dy)
    (hfeas : IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy)
      ((1 - α) * v0) ((1 - α) • v)) :
    funcProxPsi (x + α • dx) (s + α • ds) ((1 - α) * v0) ((1 - α) • v) =
      -∑ i : Option n, Real.log (1 + tptfmPerturb x s v0 v dx ds α i /
        targetRho ((1 - α) * v0) ((1 - α) • v)) := by
  have hρ : 0 < targetRho ((1 - α) * v0) ((1 - α) • v) :=
    targetRho_pos hfeas.isParabolicTarget
  rw [funcProxPsi_eq_neg_sum_log hfeas.residualVec_pos]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ congrArg Real.log ?_
  rw [tptfm_residualVec_eq hutd α i]; field_simp [hρ.ne']

/-- Step-size norm lower bound `\label{eq-Size}` along the `TPTFM` predictor ray. -/
theorem tptfm_r_le_vecNorm_perturb_div {m : Type*} [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ}
    {c x s dx ds : n → ℝ} {y dy : m → ℝ} {v0 : ℝ} {v : n → ℝ} {α r : ℝ}
    (hutd : IsUTD A x s (tptfmPredRhs v0 v) dx ds dy)
    (hfeas : IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy)
      ((1 - α) * v0) ((1 - α) • v)) (hr1 : r < 1)
    (hpsi : funcProxPsi (x + α • dx) (s + α • ds) ((1 - α) * v0) ((1 - α) • v) =
      Conic.nesterovOmegaStar r) :
    r ≤ vecNorm (tptfmPerturb x s v0 v dx ds α) / targetRho ((1 - α) * v0) ((1 - α) • v) := by
  have hρ : 0 < targetRho ((1 - α) * v0) ((1 - α) • v) :=
    targetRho_pos hfeas.isParabolicTarget
  rw [tptfm_funcProxPsi_eq hutd hfeas] at hpsi
  exact r_le_vecNorm_div_of_neg_sum_log_eq hρ hr1 (sum_tptfmPerturb hutd v0 v α) hpsi

/-- Norm-squared bound `\label{eq-DV4}` on the target-center shift vector
`((v ⬝ᵥ v) / (n + 1)) e - v_+^2` over `Option n`. -/
theorem targetCenterShift_vecNorm_sq_le (v : n → ℝ) :
    vecNorm (fun i : Option n ↦
        (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) - match i with | none => 0 | some j => v j ^ 2) ^ 2 ≤
      (v ⬝ᵥ v) ^ 2 := by
  have hden : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
  let t : ℝ := (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1)
  have hsq_eq : vecNorm (fun i : Option n ↦
      t - match i with | none => 0 | some j => v j ^ 2) ^ 2 =
      ∑ j : n, v j ^ 4 - (v ⬝ᵥ v) ^ 2 / ((Fintype.card n : ℝ) + 1) := by
    rw [vecNorm_sq_eq_sum_sq, Fintype.sum_option]
    have hsplit : ∑ j : n, (t - v j ^ 2) ^ 2 =
        (Fintype.card n : ℝ) * t ^ 2 - 2 * t * (v ⬝ᵥ v) + ∑ j : n, v j ^ 4 := by
      have hsub : ∀ j : n, (t - v j ^ 2) ^ 2 = t ^ 2 - 2 * t * v j ^ 2 + v j ^ 4 :=
        fun j ↦ by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      have hv_sum : ∑ j : n, v j ^ 2 = v ⬝ᵥ v :=
        Finset.sum_congr rfl fun j _ ↦ sq (v j)
      rw [hv_sum]
    rw [sub_zero, hsplit]
    have ht_sq : ((Fintype.card n : ℝ) + 1) * t ^ 2 =
        (v ⬝ᵥ v) ^ 2 / ((Fintype.card n : ℝ) + 1) := by
      dsimp [t]; field_simp [hden]
    have h2t : 2 * t * (v ⬝ᵥ v) = 2 * ((v ⬝ᵥ v) ^ 2 / ((Fintype.card n : ℝ) + 1)) := by
      dsimp [t]; ring
    linarith [show t ^ 2 + ((Fintype.card n : ℝ) * t ^ 2 - 2 * t * (v ⬝ᵥ v) +
        ∑ j : n, v j ^ 4) = ((Fintype.card n : ℝ) + 1) * t ^ 2 - 2 * t * (v ⬝ᵥ v) +
        ∑ j : n, v j ^ 4 by ring]
  have h4 : ∑ j : n, v j ^ 4 ≤ (v ⬝ᵥ v) ^ 2 := by
    have h := pow_le_pow_left₀ (l4Norm_nonneg v) (l4Norm_le_vecNorm v) 4
    rw [l4Norm_pow_four, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, vecNorm_sq] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)) h
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  change vecNorm (fun i : Option n ↦ t - match i with | none => 0 | some j => v j ^ 2) ^ 2 ≤
    (v ⬝ᵥ v) ^ 2
  rw [hsq_eq]
  linarith [div_nonneg (sq_nonneg (v ⬝ᵥ v)) (by positivity : (0 : ℝ) ≤ (Fintype.card n : ℝ) + 1)]

/-- Euclidean norm bound `\label{eq-DV4}` on `((v ⬝ᵥ v) / (n + 1)) e - v_+^2` over `Option n`. -/
theorem targetCenterShift_vecNorm_le (v : n → ℝ) :
    vecNorm (fun i : Option n ↦
        (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) - match i with | none => 0 | some j => v j ^ 2) ≤
      v ⬝ᵥ v :=
  le_of_sq_le_sq (targetCenterShift_vecNorm_sq_le v) (dotProduct_nonneg_self v)

/-- Truncated `n`-coordinate norm bound `‖((v ⬝ᵥ v) / (n + 1)) ě - v^2‖ ≤ v ⬝ᵥ v`. -/
theorem targetCenterShift_trunc_vecNorm_le (v : n → ℝ) :
    vecNorm (fun j : n ↦ (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) - v j ^ 2) ≤ v ⬝ᵥ v :=
  (vecNorm_trunc_le_option _).trans (targetCenterShift_vecNorm_le v)

/-- Norm-squared bound `\label{eq-DA}` on the `TPTFM` predictor right-hand side `tptfmPredRhs`. -/
theorem tptfmPredRhs_vecNorm_sq_le (v0 : ℝ) (v : n → ℝ) :
    vecNorm (tptfmPredRhs v0 v) ^ 2 ≤
      v0 ^ 2 / ((Fintype.card n : ℝ) + 1) +
        4 * v0 * (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) ^ 2 + 4 * (v ⬝ᵥ v) ^ 2 := by
  let N : ℝ := Fintype.card n
  let V : ℝ := v ⬝ᵥ v
  have hden : N + 1 ≠ 0 := by positivity
  have h4 : ∑ j : n, v j ^ 4 ≤ V ^ 2 := by
    have h := pow_le_pow_left₀ (l4Norm_nonneg v) (l4Norm_le_vecNorm v) 4
    rw [l4Norm_pow_four, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, vecNorm_sq] at h
    exact le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs])) h
  have hsq_eq : vecNorm (tptfmPredRhs v0 v) ^ 2 =
      4 * ∑ j : n, v j ^ 4 + (N * v0 ^ 2 + 4 * (v0 - V) * V - 4 * (N + 1) * V ^ 2) /
        (N + 1) ^ 2 := by
    rw [vecNorm_sq_eq_sum_sq]
    have hterm : ∀ j : n, tptfmPredRhs v0 v j ^ 2 =
        4 * v j ^ 4 - 4 * ((2 * V - v0) / (N + 1)) * v j ^ 2 + ((2 * V - v0) / (N + 1)) ^ 2 := by
      intro j; rw [tptfmPredRhs_apply, targetRho_def]; dsimp only [N, V]; field_simp [hden]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hv_sum : ∑ j : n, v j ^ 2 = V := Finset.sum_congr rfl fun j _ ↦ sq (v j)
    change 4 * ∑ j : n, v j ^ 4 - 4 * ((2 * V - v0) / (N + 1)) * ∑ j : n, v j ^ 2 +
        N * ((2 * V - v0) / (N + 1)) ^ 2 =
      4 * ∑ j : n, v j ^ 4 + (N * v0 ^ 2 + 4 * (v0 - V) * V - 4 * (N + 1) * V ^ 2) /
        (N + 1) ^ 2
    rw [hv_sum]; field_simp [hden]; ring
  have hstep1 : vecNorm (tptfmPredRhs v0 v) ^ 2 ≤
      N * v0 ^ 2 / (N + 1) ^ 2 + 4 * (v0 - V) * V / (N + 1) ^ 2 +
        4 * N * V ^ 2 / (N + 1) := by
    rw [hsq_eq]
    have hrew : 4 * V ^ 2 + (N * v0 ^ 2 + 4 * (v0 - V) * V - 4 * (N + 1) * V ^ 2) /
        (N + 1) ^ 2 =
        N * v0 ^ 2 / (N + 1) ^ 2 + 4 * (v0 - V) * V / (N + 1) ^ 2 + 4 * N * V ^ 2 / (N + 1) := by
      field_simp [hden]; ring
    linarith
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  have hV_nn : 0 ≤ V := dotProduct_nonneg_self v
  have h1 : N * v0 ^ 2 / (N + 1) ^ 2 ≤ v0 ^ 2 / (N + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg v0]
  have h2 : 4 * (v0 - V) * V / (N + 1) ^ 2 ≤ 4 * v0 * V / (N + 1) ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg V]) (by positivity)
  have h3 : 4 * N * V ^ 2 / (N + 1) ≤ 4 * V ^ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg V]
  linarith

end TPTFMDefs

section TPTFMLocal

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- Local step-size lower bound `\label{eq-BB}` for `TPTFM`. -/
theorem tptfm_r_le_local [Nonempty m] [Nonempty k] {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ}
    {c xStar sStar x s dx ds : m ⊕ k → ℝ} {yStar y dy : m → ℝ} {v0 v0_0 τ βk α r : ℝ}
    {v : m ⊕ k → ℝ} (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hutd : IsUTD A x s (tptfmPredRhs v0 v) dx ds dy)
    (hnbhd : 4 * basisKappaOp A * v0_0 ≤ piStar xStar sStar)
    (hv0 : v0 = τ * v0_0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hβ0 : 0 ≤ βk) (hβk : βk ≤ r / (2 + r)) (hδ : proxDelta x s v0 v ≤ βk)
    (hr0 : 0 < r) (hr1 : r < 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfeas' : IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy)
      ((1 - α) * v0) ((1 - α) • v))
    (hpsi : funcProxPsi (x + α • dx) (s + α • ds) ((1 - α) * v0) ((1 - α) • v) =
      Conic.nesterovOmegaStar r) :
    r ≤ βk / ((1 - α) * (1 - βk)) +
      (((Fintype.card (m ⊕ k) : ℝ) + 1) / ((1 - α) * (v0 - v ⬝ᵥ v))) *
        (v ⬝ᵥ v + (2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar) *
          (v0 ^ 2 / ((Fintype.card (m ⊕ k) : ℝ) + 1) +
            4 * v0 * (v ⬝ᵥ v) / ((Fintype.card (m ⊕ k) : ℝ) + 1) ^ 2 +
            4 * (v ⬝ᵥ v) ^ 2)) := by
  have hβ_props := beta_div_one_sub_le hr0 hr1 hβk
  have hβ1 : βk < 1 := lt_trans hβ_props.2.1 (by norm_num)
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hρ : 0 < targetRho v0 v := targetRho_pos hfeas.isParabolicTarget
  have hr_eq := tptfm_r_le_vecNorm_perturb_div hutd hfeas' hr1 hpsi
  have hsplit : vecNorm (tptfmPerturb x s v0 v dx ds α) ≤
      vecNorm (fun i ↦ residualVec x s v0 v i - targetRho v0 v) +
        (vecNorm (dx * ds) + v ⬝ᵥ v) := by
    let p₁ : Option (m ⊕ k) → ℝ := fun i ↦ residualVec x s v0 v i - targetRho v0 v
    let p₂ : Option (m ⊕ k) → ℝ := fun i ↦ match i with | none => 0 | some j => dx j * ds j
    let p₃ : Option (m ⊕ k) → ℝ := fun i ↦
      (v ⬝ᵥ v) / ((Fintype.card (m ⊕ k) : ℝ) + 1) - match i with | none => 0 | some j => v j ^ 2
    have hfun : tptfmPerturb x s v0 v dx ds α = p₁ + (α ^ 2) • (p₂ + p₃) := by
      ext i; cases i with
      | none => simp [p₁, p₂, p₃, tptfmPerturb_apply, tptfmG_none]
      | some j => simp [p₁, p₂, p₃, tptfmPerturb_apply, tptfmG_some]; ring
    have hα_sq : α ^ 2 ≤ 1 := by nlinarith [hα.1, hα.2]
    have h23 : vecNorm ((α ^ 2) • (p₂ + p₃)) ≤ vecNorm p₂ + vecNorm p₃ := by
      rw [vecNorm_smul, abs_of_nonneg (sq_nonneg α)]
      exact (mul_le_of_le_one_left (vecNorm_nonneg _) hα_sq).trans (vecNorm_add_le p₂ p₃)
    have hp₂ : vecNorm p₂ = vecNorm (dx * ds) := by
      rw [← vecNorm_zero_head_option (dx * ds)]; congr 1; ext i; cases i <;> rfl
    have hp₃ : vecNorm p₃ ≤ v ⬝ᵥ v := by
      refine le_trans (le_of_eq ?_) (targetCenterShift_vecNorm_le v)
      congr 1; ext i; cases i <;> rfl
    rw [hfun]
    have hadd := (vecNorm_add_le p₁ ((α ^ 2) • (p₂ + p₃))).trans
      (add_le_add le_rfl (h23.trans (add_le_add hp₂.le hp₃)))
    exact hadd
  have hchi0 : vecNorm (fun i ↦ residualVec x s v0 v i - targetRho v0 v) ≤
      targetRho v0 v * (βk / (1 - βk)) := by
    rw [mul_comm (targetRho v0 v), ← div_le_iff₀ hρ, ← chiZero_eq_vecNorm_div hρ]
    exact chiZero_le_of_proxDelta_le hfeas.residualVec_pos hβ0 hβ1 hδ
  have h_loc := local_nbhd_of_feasible_tau hfeas hτ0.le hτ1 hv0 hnbhd
  have hhad := utd_hadamard_le (d := tptfmPredRhs v0 v) hopt
    hfeas.isStrictPrimalDualFeasible.primal_eq
    (fun j ↦ (hfeas.isStrictPrimalDualFeasible.x_pos j).le)
    hfeas.isStrictPrimalDualFeasible.dual_eq
    (fun j ↦ (hfeas.isStrictPrimalDualFeasible.s_pos j).le)
    (fun j ↦ by rw [← hutd.comp_eq j]; ring) hutd.primal_eq hutd.dual_eq h_loc
  have hda := tptfmPredRhs_vecNorm_sq_le v0 v
  have hhad_bound : vecNorm (dx * ds) ≤
      (2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar) *
        (v0 ^ 2 / ((Fintype.card (m ⊕ k) : ℝ) + 1) +
          4 * v0 * (v ⬝ᵥ v) / ((Fintype.card (m ⊕ k) : ℝ) + 1) ^ 2 + 4 * (v ⬝ᵥ v) ^ 2) := by
    have hcoef : 0 ≤ 2 * Real.sqrt 2 * (basisKappaOp A / piStar xStar sStar) :=
      mul_nonneg (by positivity) (div_nonneg (basisKappaOp_nonneg A) hopt.piStar_pos.le)
    exact (hhad.trans (mul_le_mul_of_nonneg_left hda hcoef)).trans_eq (by ring)
  have hnum_le : vecNorm (tptfmPerturb x s v0 v dx ds α) ≤
      targetRho v0 v * (βk / (1 - βk)) +
        (v ⬝ᵥ v + (2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar) *
          (v0 ^ 2 / ((Fintype.card (m ⊕ k) : ℝ) + 1) +
            4 * v0 * (v ⬝ᵥ v) / ((Fintype.card (m ⊕ k) : ℝ) + 1) ^ 2 + 4 * (v ⬝ᵥ v) ^ 2)) := by
    linarith
  have hden_ge : (1 - α) * targetRho v0 v ≤ targetRho ((1 - α) * v0) ((1 - α) • v) :=
    targetRho_greedy_ge v0 v hα.1.le hα.2.le
  have hdiv : vecNorm (tptfmPerturb x s v0 v dx ds α) / targetRho ((1 - α) * v0) ((1 - α) • v) ≤
      (targetRho v0 v * (βk / (1 - βk)) +
        (v ⬝ᵥ v + (2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar) *
          (v0 ^ 2 / ((Fintype.card (m ⊕ k) : ℝ) + 1) +
            4 * v0 * (v ⬝ᵥ v) / ((Fintype.card (m ⊕ k) : ℝ) + 1) ^ 2 +
            4 * (v ⬝ᵥ v) ^ 2))) / ((1 - α) * targetRho v0 v) :=
    div_le_div₀ ((vecNorm_nonneg _).trans hnum_le) hnum_le (mul_pos h1α hρ) hden_ge
  have hrhs_eq :
      (targetRho v0 v * (βk / (1 - βk)) +
        (v ⬝ᵥ v + (2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar) *
          (v0 ^ 2 / ((Fintype.card (m ⊕ k) : ℝ) + 1) +
            4 * v0 * (v ⬝ᵥ v) / ((Fintype.card (m ⊕ k) : ℝ) + 1) ^ 2 +
            4 * (v ⬝ᵥ v) ^ 2))) / ((1 - α) * targetRho v0 v) =
      βk / ((1 - α) * (1 - βk)) +
        (((Fintype.card (m ⊕ k) : ℝ) + 1) / ((1 - α) * (v0 - v ⬝ᵥ v))) *
          (v ⬝ᵥ v + (2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar) *
            (v0 ^ 2 / ((Fintype.card (m ⊕ k) : ℝ) + 1) +
              4 * v0 * (v ⬝ᵥ v) / ((Fintype.card (m ⊕ k) : ℝ) + 1) ^ 2 +
              4 * (v ⬝ᵥ v) ^ 2)) := by
    have hsub : v0 - v ⬝ᵥ v ≠ 0 := (sub_pos.mpr hfeas.isParabolicTarget).ne'
    have h1β_ne : 1 - βk ≠ 0 := (sub_pos.mpr hβ1).ne'
    rw [targetRho_def]
    field_simp [h1α.ne', h1β_ne, hsub]
  exact hr_eq.trans (hdiv.trans_eq hrhs_eq)

/-- Local step bound `\label{eq-BB1}` in terms of scaling `τ` and initial target `(v0_0, v_0)`. -/
theorem tptfm_one_sub_alpha_r_le [Nonempty m] [Nonempty k] {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ}
    {c xStar sStar x s dx ds : m ⊕ k → ℝ} {yStar y dy : m → ℝ} {v0 v0_0 τ βk α r : ℝ}
    {v v_0 : m ⊕ k → ℝ} (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hutd : IsUTD A x s (tptfmPredRhs v0 v) dx ds dy)
    (hnbhd : 4 * basisKappaOp A * v0_0 ≤ piStar xStar sStar)
    (hv0 : v0 = τ * v0_0) (hv : v = τ • v_0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hβ0 : 0 ≤ βk) (hβk : βk ≤ r / (2 + r)) (hδ : proxDelta x s v0 v ≤ βk)
    (hr0 : 0 < r) (hr1 : r < 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfeas' : IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy)
      ((1 - α) * v0) ((1 - α) • v))
    (hpsi : funcProxPsi (x + α • dx) (s + α • ds) ((1 - α) * v0) ((1 - α) • v) =
      Conic.nesterovOmegaStar r) :
    (1 - α) * r ≤ βk / (1 - βk) +
      (((Fintype.card (m ⊕ k) : ℝ) + 1) * τ / (v0_0 - τ * (v_0 ⬝ᵥ v_0))) *
        (v_0 ⬝ᵥ v_0 + (2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar) *
          (v0_0 ^ 2 / ((Fintype.card (m ⊕ k) : ℝ) + 1) +
            4 * v0_0 * (v_0 ⬝ᵥ v_0) * τ / ((Fintype.card (m ⊕ k) : ℝ) + 1) ^ 2 +
            4 * τ ^ 2 * (v_0 ⬝ᵥ v_0) ^ 2)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hbb := tptfm_r_le_local hopt hfeas hutd hnbhd hv0 hτ0 hτ1 hβ0 hβk hδ hr0 hr1 hα
    hfeas' hpsi
  have hmul := mul_le_mul_of_nonneg_left hbb h1α.le
  have hdot_v : v ⬝ᵥ v = τ ^ 2 * (v_0 ⬝ᵥ v_0) := by
    rw [hv]; simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsub_ne : v0 - v ⬝ᵥ v ≠ 0 := (sub_pos.mpr hfeas.isParabolicTarget).ne'
  have hden_ne : v0_0 - τ * (v_0 ⬝ᵥ v_0) ≠ 0 := by
    intro h0; apply hsub_ne; rw [hv0, hdot_v]; linear_combination τ * h0
  refine hmul.trans_eq ?_
  rw [hv0, hdot_v]
  field_simp [h1α.ne', hden_ne]

/-- Local convergence inequality for `TPTFM` valid for all iterations `k ≥ 0` (`0 < τ ≤ 1`)
with denominator `v0_0 - τ * (v_0 ⬝ᵥ v_0) > 0`. -/
theorem tptfm_local_quad_decay_of_tau [Nonempty m] [Nonempty k] {A : Matrix m (m ⊕ k) ℝ}
    {b : m → ℝ} {c xStar sStar x s dx ds : m ⊕ k → ℝ} {yStar y dy : m → ℝ}
    {v0 v0_0 τ βk α r : ℝ} {v v_0 : m ⊕ k → ℝ}
    (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hw0 : IsParabolicTarget v0_0 v_0)
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hutd : IsUTD A x s (tptfmPredRhs v0 v) dx ds dy)
    (hnbhd : 4 * basisKappaOp A * v0_0 ≤ piStar xStar sStar)
    (hv0 : v0 = τ * v0_0) (hv : v = τ • v_0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hβ0 : 0 ≤ βk) (hβk : βk ≤ r / (2 + r)) (hδ : proxDelta x s v0 v ≤ βk)
    (hr0 : 0 < r) (hr1 : r < 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfeas' : IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy)
      ((1 - α) * v0) ((1 - α) • v))
    (hpsi : funcProxPsi (x + α • dx) (s + α • ds) ((1 - α) * v0) ((1 - α) • v) =
      Conic.nesterovOmegaStar r) :
    (1 - α) * v0 ≤ (1 / r) * (βk / (1 - βk) +
      5 * ((Fintype.card (m ⊕ k) : ℝ) + 1) * v0 / (v0_0 - τ * (v_0 ⬝ᵥ v_0))) * v0 := by
  have hv0_pos : 0 < v0 := pos_of_isParabolicTarget hfeas.isParabolicTarget
  have hv0_0_pos : 0 < v0_0 := pos_of_isParabolicTarget hw0
  have hvv_le : v_0 ⬝ᵥ v_0 ≤ v0_0 := hw0.le
  have hdot_v : v ⬝ᵥ v = τ ^ 2 * (v_0 ⬝ᵥ v_0) := by
    rw [hv]; simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsub_pos : 0 < v0_0 - τ * (v_0 ⬝ᵥ v_0) := by
    have h := sub_pos.mpr hfeas.isParabolicTarget
    rw [hv0, hdot_v] at h
    have heq : τ * v0_0 - τ ^ 2 * (v_0 ⬝ᵥ v_0) = τ * (v0_0 - τ * (v_0 ⬝ᵥ v_0)) := by ring
    exact pos_of_mul_pos_right (heq ▸ h) hτ0.le
  have hquad := two_mul_norm_quad_coeff_le hτ0.le hτ1 hv0_0_pos hvv_le
  have hκ := basisKappaOp_nonneg A
  have hπ := hopt.piStar_pos
  have hbrac : v_0 ⬝ᵥ v_0 + (2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar) *
      (v0_0 ^ 2 / ((Fintype.card (m ⊕ k) : ℝ) + 1) +
        4 * v0_0 * (v_0 ⬝ᵥ v_0) * τ / ((Fintype.card (m ⊕ k) : ℝ) + 1) ^ 2 +
        4 * τ ^ 2 * (v_0 ⬝ᵥ v_0) ^ 2) ≤ 5 * v0_0 := by
    have hcoef_nn : 0 ≤ 2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar := by positivity
    have hmul := mul_le_mul_of_nonneg_left hquad hcoef_nn
    have h_kap : (2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar) *
        ((11 / 2 : ℝ) * v0_0 ^ 2) ≤ 4 * v0_0 := by
      have h1 : basisKappaOp A * v0_0 / piStar xStar sStar ≤ 1 / 4 := by
        rw [div_le_iff₀ hπ]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 11 * Real.sqrt 2)
      have hlt : 11 * Real.sqrt 2 * (1 / 4 : ℝ) ≤ 4 := by linarith [eleven_sqrt_two_lt_sixteen]
      calc (2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar) * ((11 / 2 : ℝ) * v0_0 ^ 2)
          = (11 * Real.sqrt 2 * (basisKappaOp A * v0_0 / piStar xStar sStar)) * v0_0 := by ring
        _ ≤ (11 * Real.sqrt 2 * (1 / 4 : ℝ)) * v0_0 := mul_le_mul_of_nonneg_right h2 hv0_0_pos.le
        _ ≤ 4 * v0_0 := mul_le_mul_of_nonneg_right hlt hv0_0_pos.le
    linarith
  have hbb := tptfm_one_sub_alpha_r_le hopt hfeas hutd hnbhd hv0 hv hτ0 hτ1 hβ0 hβk hδ hr0 hr1
    hα hfeas' hpsi
  have hpref : (((Fintype.card (m ⊕ k) : ℝ) + 1) * τ / (v0_0 - τ * (v_0 ⬝ᵥ v_0))) *
      (v_0 ⬝ᵥ v_0 + (2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar) *
        (v0_0 ^ 2 / ((Fintype.card (m ⊕ k) : ℝ) + 1) +
          4 * v0_0 * (v_0 ⬝ᵥ v_0) * τ / ((Fintype.card (m ⊕ k) : ℝ) + 1) ^ 2 +
          4 * τ ^ 2 * (v_0 ⬝ᵥ v_0) ^ 2)) ≤
      5 * ((Fintype.card (m ⊕ k) : ℝ) + 1) * v0 / (v0_0 - τ * (v_0 ⬝ᵥ v_0)) := by
    have hpos_pref :
        0 ≤ ((Fintype.card (m ⊕ k) : ℝ) + 1) * τ / (v0_0 - τ * (v_0 ⬝ᵥ v_0)) :=
      div_nonneg (mul_nonneg (by positivity) hτ0.le) hsub_pos.le
    have hmul := mul_le_mul_of_nonneg_left hbrac hpos_pref
    refine hmul.trans_eq ?_; rw [hv0]; ring
  have hdiv := div_le_div_of_nonneg_right (hbb.trans (add_le_add le_rfl hpref)) hr0.le
  rw [mul_div_cancel_right₀ _ hr0.ne'] at hdiv
  have hmul_v0 := mul_le_mul_of_nonneg_right hdiv hv0_pos.le
  refine hmul_v0.trans_eq ?_; rw [one_div, inv_mul_eq_div]

/-- Theorem `\label{th-Quad}`: local convergence inequality for `TPTFM`
whenever `v0 < v0_0` (`f_k < f_0`). -/
theorem tptfm_local_quad_decay [Nonempty m] [Nonempty k] {A : Matrix m (m ⊕ k) ℝ}
    {b : m → ℝ} {c xStar sStar x s dx ds : m ⊕ k → ℝ} {yStar y dy : m → ℝ}
    {v0 v0_0 τ βk α r : ℝ} {v v_0 : m ⊕ k → ℝ}
    (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hw0 : IsParabolicTarget v0_0 v_0)
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hutd : IsUTD A x s (tptfmPredRhs v0 v) dx ds dy)
    (hnbhd : 4 * basisKappaOp A * v0_0 ≤ piStar xStar sStar)
    (hv0 : v0 = τ * v0_0) (hv : v = τ • v_0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hβ0 : 0 ≤ βk) (hβk : βk ≤ r / (2 + r)) (hδ : proxDelta x s v0 v ≤ βk)
    (hr0 : 0 < r) (hr1 : r < 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfeas' : IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy)
      ((1 - α) * v0) ((1 - α) • v))
    (hpsi : funcProxPsi (x + α • dx) (s + α • ds) ((1 - α) * v0) ((1 - α) • v) =
      Conic.nesterovOmegaStar r)
    (hlt : v0 < v0_0) :
    (1 - α) * v0 ≤ (1 / r) * (βk / (1 - βk) +
      5 * ((Fintype.card (m ⊕ k) : ℝ) + 1) * v0 / (v0_0 - v0)) * v0 := by
  have hv0_pos : 0 < v0 := pos_of_isParabolicTarget hfeas.isParabolicTarget
  have hvv_le : v_0 ⬝ᵥ v_0 ≤ v0_0 := hw0.le
  have hden_ge : v0_0 - v0 ≤ v0_0 - τ * (v_0 ⬝ᵥ v_0) := by
    rw [hv0]; nlinarith [hτ0.le]
  have hdiv : 5 * ((Fintype.card (m ⊕ k) : ℝ) + 1) * v0 / (v0_0 - τ * (v_0 ⬝ᵥ v_0)) ≤
      5 * ((Fintype.card (m ⊕ k) : ℝ) + 1) * v0 / (v0_0 - v0) :=
    div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hlt) hden_ge
  have hmain := tptfm_local_quad_decay_of_tau hopt hw0 hfeas hutd hnbhd hv0 hv hτ0 hτ1 hβ0 hβk hδ
    hr0 hr1 hα hfeas' hpsi
  exact hmain.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hdiv) (by positivity)) hv0_pos.le

/-- Classical central-path (`v = 0`) specialization of `TPTFM` local convergence (lines 887–899),
valid for all `k ≥ 0` in terms of `f_0 = v0_0`. -/
theorem tptfm_local_quad_decay_central [Nonempty m] [Nonempty k] {A : Matrix m (m ⊕ k) ℝ}
    {b : m → ℝ} {c xStar sStar x s dx ds : m ⊕ k → ℝ} {yStar y dy : m → ℝ}
    {v0 βk α r : ℝ} (v0_0 : ℝ) (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hfeas : IsFeasibleTargetPair A b c x s y v0 0)
    (hutd : IsUTD A x s (tptfmPredRhs v0 0) dx ds dy)
    (hnbhd : 4 * basisKappaOp A * v0_0 ≤ piStar xStar sStar)
    (hv0_le : v0 ≤ v0_0) (hβ0 : 0 ≤ βk) (hβk : βk ≤ r / (2 + r))
    (hδ : proxDelta x s v0 0 ≤ βk) (hr0 : 0 < r) (hr1 : r < 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfeas' : IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy)
      ((1 - α) * v0) 0)
    (hpsi : funcProxPsi (x + α • dx) (s + α • ds) ((1 - α) * v0) 0 =
      Conic.nesterovOmegaStar r) :
    (1 - α) * v0 ≤ (1 / r) * (βk / (1 - βk) +
        2 * Real.sqrt 2 * (basisKappaOp A / piStar xStar sStar) * v0) * v0 ∧
      (1 - α) * v0 ≤ (1 / r) * (βk / (1 - βk) + v0 / (Real.sqrt 2 * v0_0)) * v0 := by
  have hv0_pos : 0 < v0 := pos_of_isParabolicTarget hfeas.isParabolicTarget
  have hv0_0_pos : 0 < v0_0 := lt_of_lt_of_le hv0_pos hv0_le
  have hfeas'' : IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy)
      ((1 - α) * v0) ((1 - α) • (0 : m ⊕ k → ℝ)) := by simpa using hfeas'
  have hpsi'' : funcProxPsi (x + α • dx) (s + α • ds) ((1 - α) * v0)
      ((1 - α) • (0 : m ⊕ k → ℝ)) = Conic.nesterovOmegaStar r := by simpa using hpsi
  have hbb := tptfm_r_le_local hopt hfeas hutd hnbhd
    (hv0 := show v0 = (v0 / v0_0) * v0_0 by field_simp [hv0_0_pos.ne'])
    (div_pos hv0_pos hv0_0_pos) ((div_le_one hv0_0_pos).mpr hv0_le)
    hβ0 hβk hδ hr0 hr1 hα hfeas'' hpsi''
  simp only [dotProduct_zero, mul_zero, zero_add, add_zero, zero_pow (by norm_num : 2 ≠ 0),
    sub_zero, zero_div] at hbb
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hden : (Fintype.card (m ⊕ k) : ℝ) + 1 ≠ 0 := by positivity
  have hrew : ((Fintype.card (m ⊕ k) : ℝ) + 1) / ((1 - α) * v0) *
      (2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar *
        (v0 ^ 2 / ((Fintype.card (m ⊕ k) : ℝ) + 1))) =
      (2 * Real.sqrt 2 * (basisKappaOp A / piStar xStar sStar) * v0) / (1 - α) := by
    field_simp [h1α.ne', hv0_pos.ne', hden]
  rw [hrew] at hbb
  have hstep1 : (1 - α) * r ≤ βk / (1 - βk) +
      2 * Real.sqrt 2 * (basisKappaOp A / piStar xStar sStar) * v0 := by
    have hmul := mul_le_mul_of_nonneg_left hbb h1α.le
    refine hmul.trans_eq ?_; field_simp [h1α.ne']
  have hbound1 : (1 - α) * v0 ≤ (1 / r) * (βk / (1 - βk) +
      2 * Real.sqrt 2 * (basisKappaOp A / piStar xStar sStar) * v0) * v0 := by
    have hdiv := div_le_div_of_nonneg_right hstep1 hr0.le
    rw [mul_div_cancel_right₀ _ hr0.ne'] at hdiv
    exact (mul_le_mul_of_nonneg_right hdiv hv0_pos.le).trans_eq (by rw [one_div, inv_mul_eq_div])
  have hkap : 2 * Real.sqrt 2 * (basisKappaOp A / piStar xStar sStar) ≤
      1 / (Real.sqrt 2 * v0_0) := by
    have hπ := hopt.piStar_pos
    have h1 : basisKappaOp A / piStar xStar sStar ≤ 1 / (4 * v0_0) := by
      rw [div_le_div_iff₀ hπ (by positivity)]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
    refine h2.trans_eq ?_
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hv0_0_pos.ne']; linarith
  have hbound2 : (1 - α) * v0 ≤
      (1 / r) * (βk / (1 - βk) + v0 / (Real.sqrt 2 * v0_0)) * v0 := by
    refine hbound1.trans ?_
    have hmul := mul_le_mul_of_nonneg_right hkap hv0_pos.le
    rw [one_div_mul_eq_div] at hmul
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmul) (by positivity)) hv0_pos.le
  exact ⟨hbound1, hbound2⟩

/-- For constant acceptance level `β = r / (2 + r)`, the linear contraction coefficient in
`\label{eq-QRate}` is exactly `1 / 2`: `β / (r * (1 - β)) = 1 / 2` (lines 901–902). -/
theorem beta_div_r_one_sub_beta {r : ℝ} (hr0 : r ≠ 0) (hr2 : 2 + r ≠ 0) :
    (r / (2 + r)) / (r * (1 - r / (2 + r))) = 1 / 2 := by
  field_simp [hr0, hr2]; ring

end TPTFMLocal

/-- Global target decay rate parameter `γ₀(n, r) = min(1/3, √(r / (6 * (2n + 4))))` for `TPTFM`.
-/
noncomputable def tptfmGamma (n : ℕ) (r : ℝ) : ℝ :=
  min (1 / 3) (Real.sqrt (r / (6 * (2 * (n : ℝ) + 4))))

lemma tptfmGamma_def (n : ℕ) (r : ℝ) :
    tptfmGamma n r = min (1 / 3) (Real.sqrt (r / (6 * (2 * (n : ℝ) + 4)))) := rfl

/-- `tptfmGamma n r` is strictly positive whenever `0 < r`. -/
theorem tptfmGamma_pos (n : ℕ) {r : ℝ} (hr0 : 0 < r) : 0 < tptfmGamma n r := by
  rw [tptfmGamma_def, lt_min_iff]
  exact ⟨by norm_num, Real.sqrt_pos.mpr (div_pos hr0 (by positivity))⟩

/-- `tptfmGamma n r ≤ 1 / 3`. -/
theorem tptfmGamma_le_third (n : ℕ) (r : ℝ) : tptfmGamma n r ≤ 1 / 3 :=
  min_le_left _ _

/-- `tptfmGamma` is `Ω(n⁻¹/²)`: `Real.sqrt r / (4 * Real.sqrt ((n : ℝ) + 2)) ≤ tptfmGamma n r`
whenever `0 < r < 1`. -/
theorem sqrt_div_le_tptfmGamma (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.sqrt r / (4 * Real.sqrt ((n : ℝ) + 2)) ≤ tptfmGamma n r := by
  rw [tptfmGamma_def, le_min_iff]
  constructor
  · have h1 : Real.sqrt r ≤ 1 := by
      calc Real.sqrt r ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hr1.le
        _ = 1 := Real.sqrt_one
    have h2 : 4 * Real.sqrt ((n : ℝ) + 2) ≥ 4 := by
      have : 1 ≤ Real.sqrt ((n : ℝ) + 2) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt ((n : ℝ) + 2) := Real.sqrt_le_sqrt (by
              linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    exact (div_le_div₀ zero_le_one h1 (by positivity) h2).trans (by norm_num)
  · rw [Real.sqrt_div hr0.le, Real.sqrt_mul (by norm_num)]
    have hden : Real.sqrt (6 : ℝ) * Real.sqrt (2 * ((n : ℝ) + 2)) ≤
        4 * Real.sqrt ((n : ℝ) + 2) := by
      rw [Real.sqrt_mul (by norm_num), ← mul_assoc, ← Real.sqrt_mul (by norm_num),
        show (6 : ℝ) * 2 = 12 by norm_num]
      have h12 : Real.sqrt 12 ≤ 4 := by
        calc Real.sqrt (12 : ℝ) ≤ Real.sqrt 16 := Real.sqrt_le_sqrt (by norm_num)
          _ = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg _)
    refine div_le_div_of_nonneg_left (Real.sqrt_nonneg r) (by positivity) ?_
    simpa only [show (2 : ℝ) * ((n : ℝ) + 2) = 2 * (n : ℝ) + 4 by ring] using hden

private lemma tptfm_scaled_energy_le {n : Type*} [Fintype n] {x s dx ds : n → ℝ}
    {v0 βk : ℝ} {v : n → ℝ}
    (hfeas_xs : ∀ j, (1 - βk) * (v j ^ 2 + targetRho v0 v) ≤ x j * s j)
    (ht : IsParabolicTarget v0 v) (hβ1 : βk < 1 / 3)
    (heq : ∀ j, x j * ds j + s j * dx j = tptfmPredRhs v0 v j) (horth : ds ⬝ᵥ dx = 0) :
    2 * vecNorm (dx * ds) ≤
      (3 / 2 : ℝ) * ((Fintype.card n : ℝ) + 4) *
        (v0 / (v0 - v ⬝ᵥ v)) ^ 2 * targetRho v0 v := by
  let ρ : ℝ := targetRho v0 v
  let u : ℝ := v0 / (v0 - v ⬝ᵥ v)
  have hρ : 0 < ρ := targetRho_pos ht
  have hsub : 0 < v0 - v ⬝ᵥ v := sub_pos.mpr ht
  have hu_ge : 1 ≤ u := ratio_factor_ge_one ht
  have h1β : 2 / 3 < 1 - βk := by linarith
  have h1β_pos : 0 < 1 - βk := by linarith
  have hxs_pos : ∀ j, 0 < x j * s j := fun j ↦
    lt_of_lt_of_le (mul_pos h1β_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hρ)) (hfeas_xs j)
  have hxs_ne : ∀ j, x j ≠ 0 ∧ s j ≠ 0 := fun j ↦ mul_ne_zero_iff.mp (hxs_pos j).ne'
  have h2am : 2 * vecNorm (dx * ds) ≤
      ∑ j : n, tptfmPredRhs v0 v j ^ 2 / (x j * s j) := by
    have henergy : ∑ j : n, (s j / x j) * dx j ^ 2 + ∑ j : n, (x j / s j) * ds j ^ 2 =
        ∑ j : n, tptfmPredRhs v0 v j ^ 2 / (x j * s j) := by
      have hterm : ∀ j, tptfmPredRhs v0 v j ^ 2 / (x j * s j) =
          (s j / x j) * dx j ^ 2 + (x j / s j) * ds j ^ 2 + 2 * (ds j * dx j) := fun j ↦ by
        have ⟨hx, hs⟩ := hxs_ne j; rw [← heq j]; field_simp [hx, hs]; ring
      calc ∑ j, (s j / x j) * dx j ^ 2 + ∑ j, (x j / s j) * ds j ^ 2
          = ∑ j, (s j / x j) * dx j ^ 2 + ∑ j, (x j / s j) * ds j ^ 2 + 2 * (ds ⬝ᵥ dx) := by
            rw [horth, mul_zero, add_zero]
        _ = ∑ j, ((s j / x j) * dx j ^ 2 + (x j / s j) * ds j ^ 2 + 2 * (ds j * dx j)) := by
            rw [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        _ = ∑ j, tptfmPredRhs v0 v j ^ 2 / (x j * s j) :=
            Finset.sum_congr rfl fun j _ ↦ (hterm j).symm
    calc 2 * vecNorm (dx * ds) ≤ 2 * ∑ j : n, |dx j * ds j| :=
          mul_le_mul_of_nonneg_left (vecNorm_le_l1Norm (fun j ↦ dx j * ds j)) (by norm_num)
      _ = ∑ j : n, 2 * |dx j * ds j| := Finset.mul_sum _ _ _
      _ ≤ ∑ j : n, ((s j / x j) * dx j ^ 2 + (x j / s j) * ds j ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hsq := sq_nonneg (Real.sqrt (|s j| / |x j|) * |dx j| -
            Real.sqrt (|x j| / |s j|) * |ds j|)
          have ⟨hxne, hsne⟩ := hxs_ne j
          have hax : 0 < |x j| := abs_pos.mpr hxne
          have has : 0 < |s j| := abs_pos.mpr hsne
          have hprod : Real.sqrt (|s j| / |x j|) * Real.sqrt (|x j| / |s j|) = 1 := by
            rw [← Real.sqrt_mul (div_pos has hax).le,
              show (|s j| / |x j|) * (|x j| / |s j|) = 1 by field_simp [hax.ne', has.ne'],
              Real.sqrt_one]
          have hsx_pos : 0 ≤ s j / x j := by
            rw [← mul_div_mul_right _ _ hxne, show x j * x j = x j ^ 2 by ring, mul_comm]
            exact div_nonneg (hxs_pos j).le (sq_nonneg _)
          have hxs_div_pos : 0 ≤ x j / s j := by
            rw [← mul_div_mul_right _ _ hsne, show s j * s j = s j ^ 2 by ring, mul_comm]
            exact div_nonneg (mul_comm (s j) (x j) ▸ (hxs_pos j).le) (sq_nonneg _)
          have habs_sx : |s j| / |x j| = s j / x j := by rw [← abs_div, abs_of_nonneg hsx_pos]
          have habs_xs : |x j| / |s j| = x j / s j := by rw [← abs_div, abs_of_nonneg hxs_div_pos]
          rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg has.le hax.le),
            Real.sq_sqrt (div_nonneg hax.le has.le), habs_sx, habs_xs, sq_abs, sq_abs] at hsq
          have hcross : 2 * (Real.sqrt (s j / x j) * |dx j|) *
              (Real.sqrt (x j / s j) * |ds j|) = 2 * |dx j * ds j| := by
            rw [← habs_sx, ← habs_xs]
            calc 2 * (Real.sqrt (|s j| / |x j|) * |dx j|) *
                  (Real.sqrt (|x j| / |s j|) * |ds j|)
                = 2 * (Real.sqrt (|s j| / |x j|) * Real.sqrt (|x j| / |s j|)) *
                    (|dx j| * |ds j|) := by ring
              _ = 2 * |dx j * ds j| := by rw [hprod, mul_one, abs_mul]
          linarith
      _ = ∑ j : n, tptfmPredRhs v0 v j ^ 2 / (x j * s j) := by
          rw [Finset.sum_add_distrib, henergy]
  let t : n → ℝ := fun j ↦ v j ^ 2 + ρ
  have ht_ge : ∀ j, ρ ≤ t j := fun j ↦ by dsimp [t]; linarith [sq_nonneg (v j)]
  have hsum_t : ∑ j : n, tptfmPredRhs v0 v j ^ 2 / (x j * s j) ≤
      (3 / 2 : ℝ) * ∑ j : n, tptfmPredRhs v0 v j ^ 2 / t j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have htj_pos : 0 < t j := lt_of_lt_of_le hρ (ht_ge j)
    have h1 : tptfmPredRhs v0 v j ^ 2 / (x j * s j) ≤
        tptfmPredRhs v0 v j ^ 2 / ((1 - βk) * t j) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos h1β_pos htj_pos) (hfeas_xs j)
    have h2 : tptfmPredRhs v0 v j ^ 2 / ((1 - βk) * t j) ≤
        (3 / 2 : ℝ) * (tptfmPredRhs v0 v j ^ 2 / t j) := by
      have hdiv : (1 - βk)⁻¹ ≤ 3 / 2 := by rw [inv_eq_one_div, div_le_iff₀ h1β_pos]; linarith
      calc tptfmPredRhs v0 v j ^ 2 / ((1 - βk) * t j)
          = (1 - βk)⁻¹ * (tptfmPredRhs v0 v j ^ 2 / t j) := by
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        _ ≤ (3 / 2 : ℝ) * (tptfmPredRhs v0 v j ^ 2 / t j) :=
            mul_le_mul_of_nonneg_right hdiv (div_nonneg (sq_nonneg _) htj_pos.le)
    exact h1.trans h2
  have hsum_exact : ∑ j : n, tptfmPredRhs v0 v j ^ 2 / t j ≤
      ((Fintype.card n : ℝ) + 4) * u ^ 2 * ρ := by
    let N : ℝ := Fintype.card n
    have hN1 : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
    have hterm_eq : ∀ j : n, tptfmPredRhs v0 v j ^ 2 / t j =
        (v0 / (N + 1)) ^ 2 / t j - 4 * v0 / (N + 1) + 4 * t j := fun j ↦ by
      have htj_ne : t j ≠ 0 := (lt_of_lt_of_le hρ (ht_ge j)).ne'
      rw [tptfmPredRhs_eq_neg_add]; dsimp [t, N]; field_simp [htj_ne]; ring
    have hinv_le : ∑ j : n, (v0 / (N + 1)) ^ 2 / t j ≤ N * u ^ 2 * ρ := by
      have h1 : ∑ j : n, (v0 / (N + 1)) ^ 2 / t j ≤ ∑ _j : n, (v0 / (N + 1)) ^ 2 / ρ :=
        Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_left (sq_nonneg _) hρ (ht_ge j)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
      have heq : (Fintype.card n : ℝ) * ((v0 / (N + 1)) ^ 2 / ρ) = N * u ^ 2 * ρ := by
        dsimp [N, u, ρ]; rw [targetRho_def]; field_simp [hN1, hsub.ne']
      exact h1.trans_eq heq
    have hrem : ∑ j : n, (-4 * v0 / (N + 1) + 4 * t j) = 4 * (u - 1) * ρ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hst : ∑ j : n, t j = v ⬝ᵥ v + N * ρ := by
        simp only [t, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ sq (v j)
      rw [← Finset.mul_sum, hst]
      dsimp [N, u, ρ]; rw [targetRho_def]; field_simp [hN1, hsub.ne']; ring
    have h4_le : 4 * (u - 1) * ρ ≤ 4 * u ^ 2 * ρ := by
      have : u - 1 ≤ u ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right (by linarith) hρ.le
    calc ∑ j : n, tptfmPredRhs v0 v j ^ 2 / t j
        = ∑ j : n, ((v0 / (N + 1)) ^ 2 / t j + (-4 * v0 / (N + 1) + 4 * t j)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hterm_eq j]; ring
      _ = (∑ j : n, (v0 / (N + 1)) ^ 2 / t j) + ∑ j : n, (-4 * v0 / (N + 1) + 4 * t j) :=
          Finset.sum_add_distrib
      _ ≤ N * u ^ 2 * ρ + 4 * u ^ 2 * ρ := add_le_add hinv_le (hrem ▸ h4_le)
      _ = ((Fintype.card n : ℝ) + 4) * u ^ 2 * ρ := by dsimp [N]; ring
  calc 2 * vecNorm (dx * ds) ≤ ∑ j : n, tptfmPredRhs v0 v j ^ 2 / (x j * s j) := h2am
    _ ≤ (3 / 2 : ℝ) * ∑ j : n, tptfmPredRhs v0 v j ^ 2 / t j := hsum_t
    _ ≤ (3 / 2 : ℝ) * (((Fintype.card n : ℝ) + 4) * u ^ 2 * ρ) :=
        mul_le_mul_of_nonneg_left hsum_exact (by norm_num)
    _ = (3 / 2 : ℝ) * ((Fintype.card n : ℝ) + 4) * u ^ 2 * ρ := by ring

section TPTFMGlobal

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Global target potential decay for `TPTFM` with `γ₀ = tptfmGamma (card n) r`,
proved under standard Lean axioms by splitting at `α < 1 / 3` vs `1 / 3 ≤ α`. -/
theorem tptfm_global_decay {A : Matrix m n ℝ} {b : m → ℝ}
    {c x s dx ds : n → ℝ} {y dy : m → ℝ} {v0 βk α r : ℝ} {v : n → ℝ}
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hutd : IsUTD A x s (tptfmPredRhs v0 v) dx ds dy)
    (hβ0 : 0 ≤ βk) (hβk : βk ≤ r / (2 + r)) (hδ : proxDelta x s v0 v ≤ βk)
    (hr0 : 0 < r) (hr1 : r < 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hfeas' : IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy)
      ((1 - α) * v0) ((1 - α) • v))
    (hpsi : funcProxPsi (x + α • dx) (s + α • ds) ((1 - α) * v0) ((1 - α) • v) =
      Conic.nesterovOmegaStar r) :
    targetMuStar ((1 - α) * v0) ((1 - α) • v) ≤
      targetMuStar v0 v / (1 + tptfmGamma (Fintype.card n) r) := by
  let γ₀ := tptfmGamma (Fintype.card n) r
  have hγ₀_pos : 0 < γ₀ := tptfmGamma_pos (Fintype.card n) hr0
  have hstep : γ₀ * (v0 - v ⬝ᵥ v) ≤ α * v0 := by
    rcases le_or_gt (1 / 3 : ℝ) α with hge | _
    · have hv0_pos : 0 < v0 := pos_of_isParabolicTarget hfeas.isParabolicTarget
      have hvv_nn : 0 ≤ v ⬝ᵥ v := dotProduct_nonneg_self v
      have hsub_le : v0 - v ⬝ᵥ v ≤ v0 := by linarith
      have hγ_le : γ₀ ≤ 1 / 3 := tptfmGamma_le_third (Fintype.card n) r
      calc γ₀ * (v0 - v ⬝ᵥ v) ≤ (1 / 3 : ℝ) * v0 :=
            mul_le_mul hγ_le hsub_le (sub_pos.mpr hfeas.isParabolicTarget).le (by norm_num)
        _ ≤ α * v0 := mul_le_mul_of_nonneg_right hge hv0_pos.le
    · have hβ_props := beta_div_one_sub_le hr0 hr1 hβk
      have hβ1 : βk < 1 := lt_trans hβ_props.2.1 (by norm_num)
      have hρ : 0 < targetRho v0 v := targetRho_pos hfeas.isParabolicTarget
      have hu : 1 ≤ v0 / (v0 - v ⬝ᵥ v) := ratio_factor_ge_one hfeas.isParabolicTarget
      have hxs : ∀ j, (1 - βk) * (v j ^ 2 + targetRho v0 v) ≤ x j * s j := fun j ↦
        xs_ge_of_proxDelta_le hfeas.residualVec_pos hβ0 hβ1 hδ j
      have hen := tptfm_scaled_energy_le hxs hfeas.isParabolicTarget hβ_props.2.1
        hutd.comp_eq hutd.dotProduct_eq_zero
      have hdxds : vecNorm (dx * ds) ≤
          (3 / 4 : ℝ) * ((Fintype.card n : ℝ) + 4) *
            (v0 / (v0 - v ⬝ᵥ v)) ^ 2 * targetRho v0 v := by linarith
      have hgv : vecNorm (tptfmG v dx ds) ≤
          (2 * (Fintype.card n : ℝ) + 4) * (v0 / (v0 - v ⬝ᵥ v)) ^ 2 * targetRho v0 v := by
        let g₁ : Option n → ℝ := fun i ↦ match i with | none => 0 | some j => dx j * ds j
        let g₂ : Option n → ℝ := fun i ↦
          (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) - match i with | none => 0 | some j => v j ^ 2
        have hfun : tptfmG v dx ds = g₁ + g₂ := by
          ext i; cases i with
          | none => simp [g₁, g₂, tptfmG_none]
          | some j => simp [g₁, g₂, tptfmG_some]; ring
        have hg1 : vecNorm g₁ = vecNorm (dx * ds) := vecNorm_zero_head_option (dx * ds)
        have hg2 : vecNorm g₂ ≤ v ⬝ᵥ v := targetCenterShift_vecNorm_le v
        have hvv_eq : v ⬝ᵥ v =
            ((Fintype.card n : ℝ) + 1) * (v0 / (v0 - v ⬝ᵥ v) - 1) * targetRho v0 v := by
          have hsub : v0 - v ⬝ᵥ v ≠ 0 := (sub_pos.mpr hfeas.isParabolicTarget).ne'
          have hden : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
          rw [targetRho_def]; field_simp [hsub, hden]; ring
        have hvv_le : v ⬝ᵥ v ≤
            ((Fintype.card n : ℝ) + 1) * (v0 / (v0 - v ⬝ᵥ v)) ^ 2 * targetRho v0 v := by
          nth_rw 1 [hvv_eq]
          have : v0 / (v0 - v ⬝ᵥ v) - 1 ≤ (v0 / (v0 - v ⬝ᵥ v)) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left this (by positivity)) hρ.le
        rw [hfun]
        have hadd := (vecNorm_add_le g₁ g₂).trans (add_le_add (hg1 ▸ hdxds) (hg2.trans hvv_le))
        refine hadd.trans ?_
        have hcoeff : (3 / 4 : ℝ) * ((Fintype.card n : ℝ) + 4) + ((Fintype.card n : ℝ) + 1) ≤
            2 * (Fintype.card n : ℝ) + 4 := by
          linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]
        have hsq_rho : 0 ≤ (v0 / (v0 - v ⬝ᵥ v)) ^ 2 * targetRho v0 v :=
          mul_nonneg (sq_nonneg _) hρ.le
        linarith [mul_le_mul_of_nonneg_right hcoeff hsq_rho]
      have hsize := tptfm_r_le_vecNorm_perturb_div hutd hfeas' hr1 hpsi
      have hchi0 : vecNorm (fun i ↦ residualVec x s v0 v i - targetRho v0 v) ≤
          targetRho v0 v * (r / 2) := by
        rw [mul_comm (targetRho v0 v), ← div_le_iff₀ hρ, ← chiZero_eq_vecNorm_div hρ]
        exact (chiZero_le_of_proxDelta_le hfeas.residualVec_pos hβ0 hβ1 hδ).trans hβ_props.1
      have hnorm_p : vecNorm (tptfmPerturb x s v0 v dx ds α) ≤
          targetRho v0 v * (r / 2) + α ^ 2 * vecNorm (tptfmG v dx ds) := by
        have hfun : tptfmPerturb x s v0 v dx ds α =
            (fun i ↦ residualVec x s v0 v i - targetRho v0 v) + (α ^ 2) • tptfmG v dx ds := by
          ext i; simp [tptfmPerturb_apply]
        rw [hfun]
        have h2 := vecNorm_add_le (fun i ↦ residualVec x s v0 v i - targetRho v0 v)
          ((α ^ 2) • tptfmG v dx ds)
        rw [vecNorm_smul, abs_of_nonneg (sq_nonneg α)] at h2
        linarith
      have hden_ge : (1 - α) * targetRho v0 v ≤ targetRho ((1 - α) * v0) ((1 - α) • v) :=
        targetRho_greedy_ge v0 v hα.1.le hα.2.le
      have h_clear : (1 - α) * r ≤ r / 2 +
          α ^ 2 * ((2 * (Fintype.card n : ℝ) + 4) * (v0 / (v0 - v ⬝ᵥ v)) ^ 2) := by
        have hρ_a : 0 < targetRho ((1 - α) * v0) ((1 - α) • v) :=
          targetRho_pos hfeas'.isParabolicTarget
        have hmul1 : r * ((1 - α) * targetRho v0 v) ≤ vecNorm (tptfmPerturb x s v0 v dx ds α) :=
          (mul_le_mul_of_nonneg_left hden_ge hr0.le).trans ((le_div_iff₀ hρ_a).mp hsize)
        have hmul2 : α ^ 2 * vecNorm (tptfmG v dx ds) ≤
            α ^ 2 * ((2 * (Fintype.card n : ℝ) + 4) * (v0 / (v0 - v ⬝ᵥ v)) ^ 2) *
              targetRho v0 v := by
          calc α ^ 2 * vecNorm (tptfmG v dx ds)
              ≤ α ^ 2 * ((2 * (Fintype.card n : ℝ) + 4) *
                  (v0 / (v0 - v ⬝ᵥ v)) ^ 2 * targetRho v0 v) :=
                mul_le_mul_of_nonneg_left hgv (sq_nonneg α)
            _ = α ^ 2 * ((2 * (Fintype.card n : ℝ) + 4) *
                  (v0 / (v0 - v ⬝ᵥ v)) ^ 2) * targetRho v0 v := by ring
        have hcomb : r * ((1 - α) * targetRho v0 v) ≤
            (r / 2 + α ^ 2 * ((2 * (Fintype.card n : ℝ) + 4) *
              (v0 / (v0 - v ⬝ᵥ v)) ^ 2)) * targetRho v0 v := by linarith
        exact le_of_mul_le_mul_right (by linarith) hρ
      have hsq_ge : r / (6 * (2 * (Fintype.card n : ℝ) + 4)) ≤
          (α * (v0 / (v0 - v ⬝ᵥ v))) ^ 2 := by
        have hr_diff : r / 6 < (1 - α) * r - r / 2 := by nlinarith [hr0]
        rw [div_le_iff₀ (by positivity : 0 < 6 * (2 * (Fintype.card n : ℝ) + 4))]
        have h1 : r / 6 ≤ α ^ 2 * ((2 * (Fintype.card n : ℝ) + 4) *
            (v0 / (v0 - v ⬝ᵥ v)) ^ 2) := by linarith
        linarith [show (α * (v0 / (v0 - v ⬝ᵥ v))) ^ 2 *
            (6 * (2 * (Fintype.card n : ℝ) + 4)) =
            6 * (α ^ 2 * ((2 * (Fintype.card n : ℝ) + 4) *
              (v0 / (v0 - v ⬝ᵥ v)) ^ 2)) by ring]
      have hsqrt_le := Real.sqrt_le_sqrt hsq_ge
      rw [Real.sqrt_sq (mul_nonneg hα.1.le (le_trans zero_le_one hu))] at hsqrt_le
      have hγ_le : γ₀ ≤ Real.sqrt (r / (6 * (2 * (Fintype.card n : ℝ) + 4))) :=
        min_le_right _ _
      have hfin : γ₀ ≤ α * (v0 / (v0 - v ⬝ᵥ v)) := hγ_le.trans hsqrt_le
      have hsub : 0 < v0 - v ⬝ᵥ v := sub_pos.mpr hfeas.isParabolicTarget
      rwa [show α * (v0 / (v0 - v ⬝ᵥ v)) = (α * v0) / (v0 - v ⬝ᵥ v) by ring,
        le_div_iff₀ hsub] at hfin
  exact targetMuStar_greedy_decay hγ₀_pos.le hα.1.le hα.2 hfeas.isParabolicTarget hstep

end TPTFMGlobal

section TPTFMSteps

variable {m n : Type*} [Fintype m] [Fintype n]

/-- One iteration of `TPTFM` with acceptance parameter `βk ∈ [0, r/(2+r)]`
and target level `r ∈ (0, 1)`. -/
def IsTPTFMStep (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r : ℝ)
    (x s : n → ℝ) (y : m → ℝ) (v0 : ℝ) (v : n → ℝ) (βk : ℝ)
    (x' s' : n → ℝ) (y' : m → ℝ) (v0' : ℝ) (v' : n → ℝ) : Prop :=
  IsFeasibleTargetPair A b c x s y v0 v ∧
  0 ≤ βk ∧ βk ≤ r / (2 + r) ∧
  ((proxDelta x s v0 v ≤ βk ∧
      ∃ (α : ℝ) (dx ds : n → ℝ) (dy : m → ℝ),
        α ∈ Set.Ioo (0 : ℝ) 1 ∧ IsUTD A x s (tptfmPredRhs v0 v) dx ds dy ∧
        x' = x + α • dx ∧ s' = s + α • ds ∧ y' = y + α • dy ∧
        v0' = (1 - α) * v0 ∧ v' = (1 - α) • v ∧
        IsFeasibleTargetPair A b c x' s' y' v0' v' ∧
        (funcProxPsi x' s' v0' v' = Conic.nesterovOmegaStar r ∨
          ((∀ t ∈ Set.Ico (0 : ℝ) 1,
              IsFeasibleTargetPair A b c (x + t • dx) (s + t • ds) (y + t • dy)
                ((1 - t) * v0) ((1 - t) • v) ∧
              funcProxPsi (x + t • dx) (s + t • ds) ((1 - t) * v0) ((1 - t) • v) <
                Conic.nesterovOmegaStar r) ∧
            targetMuStar v0' v' ≤ targetMuStar v0 v / (1 + tptfmGamma (Fintype.card n) r)))) ∨
    (βk < proxDelta x s v0 v ∧
      v0' = v0 ∧ v' = v ∧
      ∃ (α : ℝ) (dx ds : n → ℝ) (dy : m → ℝ),
        0 < α ∧ IsUTD A x s (correctorRhs x s v0 v) dx ds dy ∧
        x' = x + α • dx ∧ s' = s + α • ds ∧ y' = y + α • dy ∧
        IsFeasibleTargetPair A b c x' s' y' v0 v ∧
        funcProxPsi x' s' v0 v < funcProxPsi x s v0 v ∧
        (0 < βk → funcProxPsi x' s' v0 v ≤
          funcProxPsi x s v0 v - Conic.nesterovOmega (βk / Real.sqrt (1 + cPlus r / cMinus r)))))

lemma isTPTFMStep_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r : ℝ)
    (x s : n → ℝ) (y : m → ℝ) (v0 : ℝ) (v : n → ℝ) (βk : ℝ)
    (x' s' : n → ℝ) (y' : m → ℝ) (v0' : ℝ) (v' : n → ℝ) :
    IsTPTFMStep A b c r x s y v0 v βk x' s' y' v0' v' =
      (IsFeasibleTargetPair A b c x s y v0 v ∧
      0 ≤ βk ∧ βk ≤ r / (2 + r) ∧
      ((proxDelta x s v0 v ≤ βk ∧
          ∃ (α : ℝ) (dx ds : n → ℝ) (dy : m → ℝ),
            α ∈ Set.Ioo (0 : ℝ) 1 ∧ IsUTD A x s (tptfmPredRhs v0 v) dx ds dy ∧
            x' = x + α • dx ∧ s' = s + α • ds ∧ y' = y + α • dy ∧
            v0' = (1 - α) * v0 ∧ v' = (1 - α) • v ∧
            IsFeasibleTargetPair A b c x' s' y' v0' v' ∧
            (funcProxPsi x' s' v0' v' = Conic.nesterovOmegaStar r ∨
              ((∀ t ∈ Set.Ico (0 : ℝ) 1,
                  IsFeasibleTargetPair A b c (x + t • dx) (s + t • ds) (y + t • dy)
                    ((1 - t) * v0) ((1 - t) • v) ∧
                  funcProxPsi (x + t • dx) (s + t • ds) ((1 - t) * v0) ((1 - t) • v) <
                    Conic.nesterovOmegaStar r) ∧
                targetMuStar v0' v' ≤
                  targetMuStar v0 v / (1 + tptfmGamma (Fintype.card n) r)))) ∨
        (βk < proxDelta x s v0 v ∧
          v0' = v0 ∧ v' = v ∧
          ∃ (α : ℝ) (dx ds : n → ℝ) (dy : m → ℝ),
            0 < α ∧ IsUTD A x s (correctorRhs x s v0 v) dx ds dy ∧
            x' = x + α • dx ∧ s' = s + α • ds ∧ y' = y + α • dy ∧
            IsFeasibleTargetPair A b c x' s' y' v0 v ∧
            funcProxPsi x' s' v0 v < funcProxPsi x s v0 v ∧
            (0 < βk → funcProxPsi x' s' v0 v ≤
              funcProxPsi x s v0 v -
                Conic.nesterovOmega (βk / Real.sqrt (1 + cPlus r / cMinus r)))))) := rfl

/-- Sequence predicate for a `TPTFM` execution initialized via `(initV0, initV)`. -/
def IsTPTFMSeq [Nonempty n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r : ℝ)
    (xSeq sSeq : ℕ → n → ℝ) (ySeq : ℕ → m → ℝ) (v0Seq : ℕ → ℝ) (vSeq : ℕ → n → ℝ)
    (βSeq : ℕ → ℝ) : Prop :=
  IsStrictPrimalDualFeasible A b c (xSeq 0) (sSeq 0) (ySeq 0) ∧
  v0Seq 0 = initV0 (xSeq 0) (sSeq 0) ∧ vSeq 0 = initV (xSeq 0) (sSeq 0) ∧
  ∀ k, IsTPTFMStep A b c r (xSeq k) (sSeq k) (ySeq k) (v0Seq k) (vSeq k) (βSeq k)
    (xSeq (k + 1)) (sSeq (k + 1)) (ySeq (k + 1)) (v0Seq (k + 1)) (vSeq (k + 1))

lemma isTPTFMSeq_def [Nonempty n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r : ℝ)
    (xSeq sSeq : ℕ → n → ℝ) (ySeq : ℕ → m → ℝ) (v0Seq : ℕ → ℝ) (vSeq : ℕ → n → ℝ)
    (βSeq : ℕ → ℝ) :
    IsTPTFMSeq A b c r xSeq sSeq ySeq v0Seq vSeq βSeq =
      (IsStrictPrimalDualFeasible A b c (xSeq 0) (sSeq 0) (ySeq 0) ∧
      v0Seq 0 = initV0 (xSeq 0) (sSeq 0) ∧ vSeq 0 = initV (xSeq 0) (sSeq 0) ∧
      ∀ k, IsTPTFMStep A b c r (xSeq k) (sSeq k) (ySeq k) (v0Seq k) (vSeq k) (βSeq k)
        (xSeq (k + 1)) (sSeq (k + 1)) (ySeq (k + 1)) (v0Seq (k + 1)) (vSeq (k + 1))) := rfl

/-- Every `IsTPTFMStep` preserves `funcProxPsi ≤ nesterovOmegaStar r` and monotonicity of
`targetMuStar`. -/
theorem IsTPTFMStep.potential_invariant {A : Matrix m n ℝ} {b : m → ℝ} {c x s x' s' : n → ℝ}
    {y y' : m → ℝ} {v0 v0' βk r : ℝ} {v v' : n → ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hstep : IsTPTFMStep A b c r x s y v0 v βk x' s' y' v0' v')
    (hpsi : funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar r) :
    IsFeasibleTargetPair A b c x' s' y' v0' v' ∧
      funcProxPsi x' s' v0' v' ≤ Conic.nesterovOmegaStar r ∧
      targetMuStar v0' v' ≤ targetMuStar v0 v := by
  rcases hstep with ⟨hfeas, hβ0, hβk, hpred | hcorr⟩
  · rcases hpred with ⟨hδ, α, dx, ds, dy, hα, hutd, rfl, rfl, rfl, rfl, rfl, hfeas', hbr⟩
    rcases hbr with hhit | ⟨hall, hdec⟩
    · have hmu := tptfm_global_decay hfeas hutd hβ0 hβk hδ hr0 hr1 hα hfeas' hhit
      have hγ : 1 < 1 + tptfmGamma (Fintype.card n) r := by
        linarith [tptfmGamma_pos (Fintype.card n) hr0]
      exact ⟨hfeas', hhit.le, hmu.trans (div_le_self (targetMuStar_pos hfeas.isParabolicTarget).le
        hγ.le)⟩
    · have hlt := (hall α ⟨hα.1.le, hα.2⟩).2
      have hγ : 1 < 1 + tptfmGamma (Fintype.card n) r := by
        linarith [tptfmGamma_pos (Fintype.card n) hr0]
      exact ⟨hfeas', hlt.le, hdec.trans (div_le_self (targetMuStar_pos hfeas.isParabolicTarget).le
        hγ.le)⟩
  · rcases hcorr with ⟨_, rfl, rfl, _, _, _, _, _, _, rfl, rfl, rfl, hfeas', hdec, _⟩
    exact ⟨hfeas', hdec.le.trans hpsi, le_rfl⟩

/-- Shared predictor-ray step construction returning either an exact boundary hit
`funcProxPsi = nesterovOmegaStar r` or a feasible full-ray step achieving `1 / (1 + γ)` decay. -/
theorem exists_ray_decay_step {A : Matrix m n ℝ} {b : m → ℝ} {c x s dx ds : n → ℝ}
    {y dy : m → ℝ} {v0 r γ : ℝ} {v : n → ℝ}
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (haff : ∀ α ∈ Set.Ico (0 : ℝ) 1,
      A *ᵥ (x + α • dx) = b ∧ (s + α • ds) + Aᵀ *ᵥ (y + α • dy) = c)
    (hr0 : 0 < r) (hr1 : r < 1) (hγ : 0 < γ)
    (hpsi : funcProxPsi x s v0 v < Conic.nesterovOmegaStar r) :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy)
        ((1 - α) * v0) ((1 - α) • v) ∧
      (funcProxPsi (x + α • dx) (s + α • ds) ((1 - α) * v0) ((1 - α) • v) =
          Conic.nesterovOmegaStar r ∨
        ((∀ t ∈ Set.Ico (0 : ℝ) 1,
            IsFeasibleTargetPair A b c (x + t • dx) (s + t • ds) (y + t • dy)
              ((1 - t) * v0) ((1 - t) • v) ∧
            funcProxPsi (x + t • dx) (s + t • ds) ((1 - t) * v0) ((1 - t) • v) <
              Conic.nesterovOmegaStar r) ∧
          targetMuStar ((1 - α) * v0) ((1 - α) • v) ≤ targetMuStar v0 v / (1 + γ))) := by
  have hfeas0 : IsFeasibleTargetPair A b c (x + (0 : ℝ) • dx) (s + (0 : ℝ) • ds)
      (y + (0 : ℝ) • dy) v0 v := by simpa using hfeas
  have hpsi0 : funcProxPsi (x + (0 : ℝ) • dx) (s + (0 : ℝ) • ds) v0 v <
      Conic.nesterovOmegaStar r := by simpa using hpsi
  obtain ⟨α, hα, hfeas', hhit⟩ | hall := exists_predictorStep_on_ray (by fun_prop) (by fun_prop)
    haff hfeas0 hr0 hr1 hpsi0
  · exact ⟨α, hα, hfeas', Or.inl hhit⟩
  · let α : ℝ := 1 - 1 / (2 * (1 + γ))
    have hα_pos : 0 < α := by
      have : 1 < 2 * (1 + γ) := by linarith
      dsimp only [α]; rw [sub_pos, div_lt_one (by linarith)]; exact this
    have hα_lt : α < 1 := by
      dsimp only [α]; linarith [show (0 : ℝ) < 1 / (2 * (1 + γ)) by positivity]
    have h1α_le : 1 - α ≤ 1 / (1 + γ) := by
      dsimp only [α]
      have h1 : 1 - (1 - 1 / (2 * (1 + γ))) = 1 / (2 * (1 + γ)) := by ring
      rw [h1]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    exact ⟨α, ⟨hα_pos, hα_lt⟩, (hall α ⟨hα_pos.le, hα_lt⟩).1,
      Or.inr ⟨hall, targetMuStar_greedy_decay_of_one_sub_le hγ.le hα_pos.le hα_lt
        hfeas.isParabolicTarget h1α_le⟩⟩

/-- Every UTD direction preserves the affine primal and dual LP equalities along the ray. -/
theorem utd_affine_feasible {A : Matrix m n ℝ} {b : m → ℝ} {c x s d dx ds : n → ℝ}
    {y dy : m → ℝ} (hfeas : IsStrictPrimalDualFeasible A b c x s y)
    (hutd : IsUTD A x s d dx ds dy) (α : ℝ) :
    A *ᵥ (x + α • dx) = b ∧ (s + α • ds) + Aᵀ *ᵥ (y + α • dy) = c := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, hutd.primal_eq, smul_zero, add_zero]
    exact hfeas.primal_eq
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    calc s + α • ds + (Aᵀ *ᵥ y + α • (Aᵀ *ᵥ dy))
        = (s + Aᵀ *ᵥ y) + α • (ds + Aᵀ *ᵥ dy) := by ext j; simp; ring
      _ = c := by rw [hfeas.dual_eq, hutd.dual_eq, smul_zero, add_zero]

/-- Existence of a valid `TPTFM` step from any `IsFeasibleTargetPair` with
`funcProxPsi ≤ Conic.nesterovOmegaStar r` whenever `A` has full row rank and
`βk ∈ [0, r / (2 + r)]`. -/
theorem exists_tptfmStep {A : Matrix m n ℝ} {b : m → ℝ} {c x s : n → ℝ} {y : m → ℝ}
    {v0 r βk : ℝ} {v : n → ℝ} (hA : A.HasFullRowRank)
    (hfeas : IsFeasibleTargetPair A b c x s y v0 v) (hr0 : 0 < r) (hr1 : r < 1)
    (hψ : funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar r)
    (hβ0 : 0 ≤ βk) (hβk : βk ≤ r / (2 + r)) :
    ∃ x' s' y' v0' v', IsTPTFMStep A b c r x s y v0 v βk x' s' y' v0' v' := by
  by_cases hδ : proxDelta x s v0 v ≤ βk
  · obtain ⟨⟨dx, ds, dy⟩, hutd, _⟩ := existsUnique_isUTD hA
      (fun j ↦ ⟨hfeas.isStrictPrimalDualFeasible.x_pos j,
        hfeas.isStrictPrimalDualFeasible.s_pos j⟩) (tptfmPredRhs v0 v)
    have hpsi_lt := funcProxPsi_lt_of_proxDelta_le hfeas.residualVec_pos hr0 hr1 (hδ.trans hβk)
    obtain ⟨α, hα, hfeas', hbr⟩ := exists_ray_decay_step hfeas
      (fun t _ ↦ utd_affine_feasible hfeas.isStrictPrimalDualFeasible hutd t)
      hr0 hr1 (tptfmGamma_pos (Fintype.card n) hr0) hpsi_lt
    exact ⟨x + α • dx, s + α • ds, y + α • dy, (1 - α) * v0, (1 - α) • v,
      hfeas, hβ0, hβk, Or.inl ⟨hδ, α, dx, ds, dy, hα, hutd, rfl, rfl, rfl, rfl, rfl, hfeas', hbr⟩⟩
  · push Not at hδ
    rcases eq_or_lt_of_le hβ0 with hβ_zero | hβ_pos
    · let β' : ℝ := min (r / (2 + r)) (proxDelta x s v0 v / 2)
      have hβ'_pos : 0 < β' := lt_min (div_pos hr0 (by linarith)) (by linarith)
      have hβ'_lt : β' < proxDelta x s v0 v :=
        lt_of_le_of_lt (min_le_right _ _) (by linarith [hβ_zero ▸ hδ])
      obtain ⟨α, dx, ds, dy, hα, hutd, hfeas', hdec⟩ :=
        exists_correctorStep hA hfeas hr1 hψ hβ'_pos hβ'_lt
      have hω_pos : 0 < Conic.nesterovOmega (β' / Real.sqrt (1 + cPlus r / cMinus r)) :=
        Conic.nesterovOmega_pos (div_pos hβ'_pos (Real.sqrt_pos.mpr
          (by positivity [cPlus_pos hr1, cMinus_pos r])))
      exact ⟨x + α • dx, s + α • ds, y + α • dy, v0, v,
        hfeas, hβ0, hβk, Or.inr ⟨hδ, rfl, rfl, α, dx, ds, dy, hα, hutd, rfl, rfl, rfl,
          hfeas', by linarith, fun hpos ↦ False.elim (lt_irrefl βk (hβ_zero ▸ hpos))⟩⟩
    · obtain ⟨α, dx, ds, dy, hα, hutd, hfeas', hdec⟩ :=
        exists_correctorStep hA hfeas hr1 hψ hβ_pos hδ
      have hω_pos : 0 < Conic.nesterovOmega (βk / Real.sqrt (1 + cPlus r / cMinus r)) :=
        Conic.nesterovOmega_pos (div_pos hβ_pos (Real.sqrt_pos.mpr
          (by positivity [cPlus_pos hr1, cMinus_pos r])))
      exact ⟨x + α • dx, s + α • ds, y + α • dy, v0, v,
        hfeas, hβ0, hβk, Or.inr ⟨hδ, rfl, rfl, α, dx, ds, dy, hα, hutd, rfl, rfl, rfl,
          hfeas', by linarith, fun _ ↦ hdec⟩⟩

end TPTFMSteps

end TPTFM

end Papers.arxiv_2412_14934
