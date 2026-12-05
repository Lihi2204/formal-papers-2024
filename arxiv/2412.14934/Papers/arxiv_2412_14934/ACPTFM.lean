module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yurii Nesterov, "Local and Global Convergence of Greedy Parabolic Target-Following Methods for
Linear Programming", arXiv:2412.14934 (v1), https://arxiv.org/abs/2412.14934. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2412_14934.TPTFM

/-!
# Auto-Correcting Parabolic Target-Following Method (ACPTFM)

Formalizes the auto-correcting predictor step, step-size lower bounds, local quadratic convergence
at a constant acceptance level, global $O(\sqrt{n} \ln(\dots))$ potential decay, and trajectory
properties for `ACPTFM` (`arXiv:2412.14934v1`, Section 5).

## Main declarations
`acptfmPredRhs`, `acptfmPerturb`, `acptfm_residualVec_eq`, `acptfm_funcProxPsi_eq`,
`acptfm_half_r_le`, `acptfm_one_sub_alpha_le`, `acptfmPredRhs_half_vecNorm_sq_le`,
`acptfmPredRhs_half_vecNorm_sq_le_const`, `acptfm_local_quad_decay`, `acptfmNr`,
`acptfm_scaled_energy_le`, `acptfmTildeNr`, `acptfm_vecNorm_g_div_rho_le`, `acptfmGamma`,
`sqrt_div_le_acptfmGamma`, `acptfm_alpha_ge_of_ag`, `acptfm_global_decay`, `IsACPTFMStep`,
`IsACPTFMSeq`, `exists_acptfmStep`, `IsACPTFMSeq.exists_tau_and_lt`,
`IsACPTFMSeq.local_quad_decay`.

## Source correspondence
Compiled source `arXiv:2412.14934v1` (`main.tex`): `\label{met-AutoPT}`, `\label{eq-Rate}`.

## Formalization Notes
Theorem `\label{th-Quad2}` (`acptfm_local_quad_decay`) uses `basisKappaOp` per the Euclidean
operator-norm repair of Section 3 (`LocalBounds.lean`). Verified under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2412_14934
open scoped Matrix
open Optimization.InteriorPoint
section PrivateHelpers
private lemma dotProduct_nonneg_self {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
private lemma vecNorm_trunc_le_option {n : Type*} [Fintype n] (v : Option n → ℝ) :
    vecNorm (fun j ↦ v (some j)) ≤ vecNorm v := le_of_sq_le_sq
  (by rw [vecNorm_sq_eq_sum_sq, vecNorm_sq_eq_sum_sq, Fintype.sum_option]
      linarith [sq_nonneg (v none)]) (vecNorm_nonneg _)
private lemma vecNorm_zero_head_option {n : Type*} [Fintype n] (u : n → ℝ) :
    vecNorm (fun i : Option n ↦ match i with | none => 0 | some j => u j) = vecNorm u :=
  le_antisymm (le_of_sq_le_sq
    (by rw [vecNorm_sq_eq_sum_sq, vecNorm_sq_eq_sum_sq, Fintype.sum_option]; simp)
    (vecNorm_nonneg _))
    (vecNorm_trunc_le_option (fun i : Option n ↦ match i with | none => 0 | some j => u j))
private lemma eleven_sqrt_two_lt_sixteen : 11 * Real.sqrt 2 < 16 := lt_of_pow_lt_pow_left₀ 2 (by
    norm_num) (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
private lemma isParabolicTarget_of_residualVec_pos {n : Type*} [Fintype n] {x s : n → ℝ} {v0 : ℝ}
    {v : n → ℝ} (hr : ∀ i : Option n, 0 < residualVec x s v0 v i) : IsParabolicTarget v0 v := by
  have hρ := targetRho_pos_of_residualVec_pos hr
  rw [targetRho_def, div_pos_iff_of_pos_right (by positivity)] at hρ; exact sub_pos.mp hρ
private lemma ratio_factor_ge_one {n : Type*} [Fintype n] {v0 : ℝ} {v : n → ℝ} (ht :
    IsParabolicTarget v0 v) : 1 ≤ v0 / (v0 - v ⬝ᵥ v) := (one_le_div (sub_pos.mpr ht)).mpr (by
    linarith [dotProduct_nonneg_self v])
private lemma beta_ratio_eq_half_r {r : ℝ} (hr0 : 0 < r) : (r / (2 + r)) / (1 - r / (2 + r)) = r /
    2 := by have h2r : (2 + r : ℝ) ≠ 0 := by linarith
            field_simp [h2r]; ring
private lemma vecNorm_tptfmG_le {n : Type*} [Fintype n] (v dx ds : n → ℝ) : vecNorm (tptfmG v dx
    ds) ≤ v ⬝ᵥ v + vecNorm (dx * ds) := by
  let g₁ : Option n → ℝ := fun i ↦ match i with | none => 0 | some j => dx j * ds j
  let g₂ : Option n → ℝ := fun i ↦
    (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) - match i with | none => 0 | some j => v j ^ 2
  rw [show tptfmG v dx ds = g₁ + g₂ by
    ext i; cases i <;> simp [g₁, g₂, tptfmG_none, tptfmG_some]; ring, add_comm (v ⬝ᵥ v)]
  exact (vecNorm_add_le g₁ g₂).trans (add_le_add (vecNorm_zero_head_option (dx * ds)).le
    (targetCenterShift_vecNorm_le v))
private lemma two_mul_norm_quad_coeff_le {n : Type*} [Fintype n] [Nonempty n] {v0 τ : ℝ} {v_0 : n
    → ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hv0 : 0 < v0) (hv_dot : v_0 ⬝ᵥ v_0 ≤ v0) : v0 ^ 2 /
    ((Fintype.card n : ℝ) + 1) + 4 * v0 * (v_0 ⬝ᵥ v_0) * τ / ((Fintype.card n : ℝ) + 1) ^ 2 + 4 *
    τ ^ 2 * (v_0 ⬝ᵥ v_0) ^ 2 ≤ (11 / 2 : ℝ) * v0 ^ 2 := by
  have hn1 : (2 : ℝ) ≤ (Fintype.card n : ℝ) + 1 := by
    linarith [show (1 : ℝ) ≤ Fintype.card n from Nat.one_le_cast.mpr Fintype.card_pos]
  have hvv0 := dotProduct_nonneg_self v_0; have h1 := div_le_div_of_nonneg_left (sq_nonneg v0)
    (by norm_num) hn1
  have h2 : 4 * v0 * (v_0 ⬝ᵥ v_0) * τ / ((Fintype.card n : ℝ) + 1) ^ 2 ≤ v0 ^ 2 := (div_le_div₀
    (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hv_dot hτ0] :
      4 * v0 * (v_0 ⬝ᵥ v_0) * τ ≤ 4 * v0 ^ 2) (by norm_num) (by nlinarith :
      (2 : ℝ) ^ 2 ≤ ((Fintype.card n : ℝ) + 1) ^ 2)).trans_eq (by ring)
  nlinarith [show τ ^ 2 ≤ 1 by nlinarith, show (v_0 ⬝ᵥ v_0) ^ 2 ≤ v0 ^ 2 by nlinarith]
end PrivateHelpers
/-! ### 1. Auto-Correcting Predictor RHS & Perturbation -/
section ACPTFMDefs
variable {n : Type*} [Fintype n]
/-- Auto-correcting predictor right-hand side `(v ⬝ᵥ v) / (n + 1) - v i ^ 2 - x i * s i`. -/
noncomputable def acptfmPredRhs (x s v : n → ℝ) : n → ℝ := fun i ↦ (v ⬝ᵥ v) / ((Fintype.card n :
    ℝ) + 1) - v i ^ 2 - x i * s i
theorem acptfmPredRhs_def (x s v : n → ℝ) : acptfmPredRhs x s v = fun i ↦ (v ⬝ᵥ v) /
    ((Fintype.card n : ℝ) + 1) - v i ^ 2 - x i * s i := rfl
@[simp, grind =] theorem acptfmPredRhs_apply (x s v : n → ℝ) (i : n) : acptfmPredRhs x s v i = (v
    ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) - v i ^ 2 - x i * s i := rfl
/-- Decomposition of `acptfmPredRhs` into `tptfmPredRhs + correctorRhs`. -/
theorem acptfmPredRhs_eq_add (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) : acptfmPredRhs x s v =
    tptfmPredRhs v0 v + correctorRhs x s v0 v := by
  ext i; simp only [acptfmPredRhs_apply, Pi.add_apply, tptfmPredRhs_apply, correctorRhs_apply,
    residualVec_some]; ring
/-- Analytic-center form `acptfmPredRhs x s v i = v0 / (n + 1) - (v i ^ 2 + ρ(w)) - x i * s i`. -/
theorem acptfmPredRhs_eq_v0 (x s : n → ℝ) (v0 : ℝ) (v : n → ℝ) (i : n) : acptfmPredRhs x s v i =
    v0 / ((Fintype.card n : ℝ) + 1) - (v i ^ 2 + targetRho v0 v) - x i * s i := by
  have hden : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
  rw [acptfmPredRhs_apply, targetRho_def]; field_simp [hden]; ring
/-- Perturbation vector `B(α) = (1 - α) * (r(z) - ρ(w) e) + α ^ 2 * g̃` along the `ACPTFM` ray. -/
noncomputable def acptfmPerturb (x s : n → ℝ) (v0 : ℝ) (v dx ds : n → ℝ) (α : ℝ) : Option n → ℝ :=
    fun i ↦ (1 - α) * (residualVec x s v0 v i - targetRho v0 v) + α ^ 2 * tptfmG v dx ds i
theorem acptfmPerturb_def (x s : n → ℝ) (v0 : ℝ) (v dx ds : n → ℝ) (α : ℝ) : acptfmPerturb x s v0
    v dx ds α = fun i ↦ (1 - α) * (residualVec x s v0 v i - targetRho v0 v) + α ^ 2 * tptfmG v dx
    ds i := rfl
@[simp, grind =] theorem acptfmPerturb_apply (x s : n → ℝ) (v0 : ℝ) (v dx ds : n → ℝ) (α : ℝ) (i :
    Option n) : acptfmPerturb x s v0 v dx ds α i = (1 - α) * (residualVec x s v0 v i - targetRho
    v0 v) + α ^ 2 * tptfmG v dx ds i := rfl
/-- Zero-sum property of `acptfmPerturb` under any UTD vector `(dx, ds, dy)`. -/
theorem sum_acptfmPerturb {m : Type*} [Fintype m] {A : Matrix m n ℝ} {x s d dx ds : n → ℝ} {dy : m
    → ℝ} (hutd : IsUTD A x s d dx ds dy) (v0 : ℝ) (v : n → ℝ) (α : ℝ) : ∑ i : Option n,
    acptfmPerturb x s v0 v dx ds α i = 0 := by
  simp only [acptfmPerturb_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, sum_residualVec, Finset.sum_const, Finset.card_univ,
    Fintype.card_option, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, sum_tptfmG hutd v]; ring
/-- Closed-form residual identity along the `ACPTFM` predictor ray. -/
theorem acptfm_residualVec_eq {m : Type*} [Fintype m] {A : Matrix m n ℝ} {x s dx ds : n → ℝ} {dy :
    m → ℝ} {v0 : ℝ} {v : n → ℝ} (hutd : IsUTD A x s (acptfmPredRhs x s v) dx ds dy) (α : ℝ) (i :
    Option n) : residualVec (x + α • dx) (s + α • ds) ((1 - α) * v0) ((1 - α) • v) i = targetRho
    ((1 - α) * v0) ((1 - α) • v) + acptfmPerturb x s v0 v dx ds α i := by
  have hden : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
  rw [targetRho_greedy_eq, acptfmPerturb_apply]; cases i with
  | none =>
    have hsum_d : s ⬝ᵥ dx + ds ⬝ᵥ x = -((v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1)) - s ⬝ᵥ x := by
      have hv2 : ∑ j : n, v j ^ 2 = v ⬝ᵥ v := Finset.sum_congr rfl fun j _ ↦ sq (v j)
      have hxs : ∑ j : n, x j * s j = s ⬝ᵥ x := Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [show s ⬝ᵥ dx + ds ⬝ᵥ x = ∑ j : n, acptfmPredRhs x s v j by
        simp only [dotProduct, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by linarith [hutd.comp_eq j]]
      simp only [acptfmPredRhs_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hv2, hxs]; field_simp [hden]; ring
    have hdot : (s + α • ds) ⬝ᵥ (x + α • dx) =
        s ⬝ᵥ x + α * (s ⬝ᵥ dx + ds ⬝ᵥ x) + α ^ 2 * (ds ⬝ᵥ dx) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [residualVec_none, residualVec_none, tptfmG_none, hdot, hutd.dotProduct_eq_zero, mul_zero,
      add_zero, hsum_d]; field_simp [hden]; ring
  | some j =>
    have hc := hutd.comp_eq j; rw [acptfmPredRhs_apply] at hc
    simp only [residualVec_some, Pi.add_apply, Pi.smul_apply, smul_eq_mul, tptfmG_some]
    rw [show (x j + α * dx j) * (s j + α * ds j) =
      x j * s j + α * (x j * ds j + s j * dx j) + α ^ 2 * (dx j * ds j) by ring, hc]
    field_simp [hden]; ring
/-- Closed-form functional proximity identity along the `ACPTFM` predictor ray. -/
theorem acptfm_funcProxPsi_eq {m : Type*} [Fintype m] {A : Matrix m n ℝ} {b : m → ℝ} {c x s dx ds
    : n → ℝ} {y dy : m → ℝ} {v0 : ℝ} {v : n → ℝ} {α : ℝ} (hutd : IsUTD A x s (acptfmPredRhs x s v)
    dx ds dy) (hfeas : IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy) ((1 - α)
    * v0) ((1 - α) • v)) : funcProxPsi (x + α • dx) (s + α • ds) ((1 - α) * v0) ((1 - α) • v) = -∑
    i : Option n, Real.log (1 + acptfmPerturb x s v0 v dx ds α i / targetRho ((1 - α) * v0) ((1 -
    α) • v)) := by
  have hρ := targetRho_pos hfeas.isParabolicTarget
  rw [funcProxPsi_eq_neg_sum_log hfeas.residualVec_pos]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ congrArg Real.log ?_
  rw [acptfm_residualVec_eq hutd α i]; field_simp [hρ.ne']
end ACPTFMDefs
/-! ### 2. Step-Size Lower Bounds -/
section ACPTFMStepBounds
variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {c x s dx ds : n →
  ℝ} {y dy : m → ℝ} {v0 α r : ℝ} {v : n → ℝ}
/-- Normalized perturbation norm lower bound `r ≤ ‖B(α)‖ / ρ((1 - α) w)` at an exact hit. -/
theorem acptfm_r_le_vecNorm_perturb_div (hutd : IsUTD A x s (acptfmPredRhs x s v) dx ds dy) (hfeas
    : IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy) ((1 - α) * v0) ((1 - α) •
    v)) (hr1 : r < 1) (hpsi : funcProxPsi (x + α • dx) (s + α • ds) ((1 - α) * v0) ((1 - α) • v) =
    Conic.nesterovOmegaStar r) : r ≤ vecNorm (acptfmPerturb x s v0 v dx ds α) / targetRho ((1 - α)
    * v0) ((1 - α) • v) := by
  rw [acptfm_funcProxPsi_eq hutd hfeas] at hpsi
  exact r_le_vecNorm_div_of_neg_sum_log_eq (targetRho_pos hfeas.isParabolicTarget) hr1
    (sum_acptfmPerturb hutd v0 v α) hpsi
section ExactHitBounds
variable (hfeas : IsFeasibleTargetPair A b c x s y v0 v) (hutd : IsUTD A x s (acptfmPredRhs x s v)
  dx ds dy) (hr0 : 0 < r) (hr1 : r < 1) (hδ : proxDelta x s v0 v ≤ r / (2 + r)) (hα : α ∈ Set.Ioo
  (0 : ℝ) 1) (hfeas' : IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds) (y + α • dy) ((1 - α)
  * v0) ((1 - α) • v)) (hpsi : funcProxPsi (x + α • dx) (s + α • ds) ((1 - α) * v0) ((1 - α) • v)
  = Conic.nesterovOmegaStar r)
include hfeas hutd hr0 hr1 hδ hα hfeas' hpsi
/-- Quadratic step-size lower bound `r / 2 ≤ α ^ 2 / ((1 - α) * ρ(w)) * ‖g̃‖`. -/
theorem acptfm_half_r_le : r / 2 ≤ α ^ 2 / ((1 - α) * targetRho v0 v) * vecNorm (tptfmG v dx ds)
    := by
  have h1α := sub_pos.mpr hα.2; have hρ := targetRho_pos hfeas.isParabolicTarget
  have hchi0 : vecNorm (fun i ↦ residualVec x s v0 v i - targetRho v0 v) ≤ targetRho v0 v * (r /
    2) := by
    rw [mul_comm (targetRho v0 v), ← div_le_iff₀ hρ, ← chiZero_eq_vecNorm_div hρ]
    exact (chiZero_le_of_proxDelta_le hfeas.residualVec_pos (div_nonneg hr0.le (by linarith))
      ((div_lt_one (by linarith)).mpr (by linarith)) hδ).trans_eq (beta_ratio_eq_half_r hr0)
  have hnorm_b : vecNorm (acptfmPerturb x s v0 v dx ds α) ≤ (1 - α) * (targetRho v0 v * (r / 2)) +
    α ^ 2 * vecNorm (tptfmG v dx ds) := by
    rw [show acptfmPerturb x s v0 v dx ds α =
      (1 - α) • (fun i ↦ residualVec x s v0 v i - targetRho v0 v) + (α ^ 2) • tptfmG v dx ds by
      ext i; simp [acptfmPerturb_apply]]
    have htri := vecNorm_add_le ((1 - α) • fun i ↦ residualVec x s v0 v i - targetRho v0 v) ((α ^
      2) • tptfmG v dx ds)
    rw [vecNorm_smul, vecNorm_smul, abs_of_nonneg h1α.le, abs_of_nonneg (sq_nonneg α)] at htri
    exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left hchi0 h1α.le) le_rfl)
  have hdiv := (div_le_div₀ ((vecNorm_nonneg _).trans hnorm_b) hnorm_b (mul_pos h1α hρ)
    (targetRho_greedy_ge v0 v hα.1.le hα.2.le)).trans_eq (by field_simp [h1α.ne', hρ.ne'] : ((1 -
    α) * (targetRho v0 v * (r / 2)) + α ^ 2 * vecNorm (tptfmG v dx ds)) / ((1 - α) * targetRho v0
    v) = r / 2 + α ^ 2 / ((1 - α) * targetRho v0 v) * vecNorm (tptfmG v dx ds))
  linarith [(acptfm_r_le_vecNorm_perturb_div hutd hfeas' hr1 hpsi).trans hdiv]
/-- Simplified step-complement bound `1 - α ≤ 2 / (ρ(w) * r) * ‖g̃‖` for local convergence. -/
theorem acptfm_one_sub_alpha_le : 1 - α ≤ 2 / (targetRho v0 v * r) * vecNorm (tptfmG v dx ds) :=
    by
  have h1α := sub_pos.mpr hα.2; have hρ := targetRho_pos hfeas.isParabolicTarget
  have hstep := (acptfm_half_r_le hfeas hutd hr0 hr1 hδ hα hfeas' hpsi).trans <|
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by nlinarith [hα.1, hα.2] : α ^ 2 ≤ 1)
    (mul_pos h1α hρ).le) (vecNorm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hstep (mul_pos h1α (div_pos (by norm_num : (0 : ℝ) < 2)
    hr0)).le
  exact ((le_of_eq (by field_simp [hr0.ne'])).trans hmul).trans_eq (by field_simp [h1α.ne',
    hρ.ne', hr0.ne'])
end ExactHitBounds
end ACPTFMStepBounds

/-! ### 3. Local Quadratic Convergence -/

section ACPTFMLocal
/-- Squared Euclidean norm bounds on `acptfmPredRhs` under `proxDelta ≤ β < 1`. -/
theorem acptfmPredRhs_half_vecNorm_sq_le {n : Type*} [Fintype n] {x s : n → ℝ} {v0 β : ℝ} {v : n →
    ℝ} (hr : ∀ i : Option n, 0 < residualVec x s v0 v i) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hδ :
    proxDelta x s v0 v ≤ β) : (1 / 2 : ℝ) * vecNorm (acptfmPredRhs x s v) ^ 2 ≤ v0 ^ 2 /
    ((Fintype.card n : ℝ) + 1) + 4 * v0 * (v ⬝ᵥ v) / ((Fintype.card n : ℝ) + 1) ^ 2 + 4 * (v ⬝ᵥ v)
    ^ 2 + targetRho v0 v ^ 2 * (β / (1 - β)) ^ 2 ∧ (1 / 2 : ℝ) * vecNorm (acptfmPredRhs x s v) ^ 2
    ≤ (1 / ((Fintype.card n : ℝ) + 1) + 4 / ((Fintype.card n : ℝ) + 1) ^ 2 + 4 + β ^ 2 /
    (((Fintype.card n : ℝ) + 1) ^ 2 * (1 - β) ^ 2)) * v0 ^ 2 := by
  have ht := isParabolicTarget_of_residualVec_pos hr
  have hv0_pos := pos_of_isParabolicTarget ht; have hvv_nn := dotProduct_nonneg_self v
  have hρ := targetRho_pos ht; have h1β := sub_pos.mpr hβ1
  have hhalf_le : (1 / 2 : ℝ) * vecNorm (acptfmPredRhs x s v) ^ 2 ≤ vecNorm (tptfmPredRhs v0 v) ^
    2 + vecNorm (correctorRhs x s v0 v) ^ 2 := by
    rw [acptfmPredRhs_eq_add x s v0 v, vecNorm_sq_eq_sum_sq, vecNorm_sq_eq_sum_sq,
      vecNorm_sq_eq_sum_sq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      simp only [Pi.add_apply]
      linarith [sq_nonneg (tptfmPredRhs v0 v j - correctorRhs x s v0 v j)]
  have hcorr_le :
      vecNorm (correctorRhs x s v0 v) ^ 2 ≤ targetRho v0 v ^ 2 * (β / (1 - β)) ^ 2 := by
    have htr : vecNorm (correctorRhs x s v0 v) ≤
        vecNorm (fun i : Option n ↦ residualVec x s v0 v i - targetRho v0 v) :=
      (le_of_eq (by rw [← vecNorm_neg]; congr 1; ext j; simp [correctorRhs_apply])).trans
        (vecNorm_trunc_le_option _)
    have hc0 : vecNorm (fun i : Option n ↦ residualVec x s v0 v i - targetRho v0 v) ≤
        targetRho v0 v * (β / (1 - β)) := by
      rw [mul_comm (targetRho v0 v), ← div_le_iff₀ hρ, ← chiZero_eq_vecNorm_div hρ]
      exact chiZero_le_of_proxDelta_le hr hβ0 hβ1 hδ
    simpa only [mul_pow] using pow_le_pow_left₀ (vecNorm_nonneg _) (htr.trans hc0) 2
  have hb1 := hhalf_le.trans (add_le_add (tptfmPredRhs_vecNorm_sq_le v0 v) hcorr_le)
  refine ⟨hb1, hb1.trans ?_⟩; let N : ℝ := Fintype.card n; have hN1 : N + 1 ≠ 0 := by positivity
  have hρ_le : targetRho v0 v ≤ v0 / (N + 1) := by
    dsimp only [N]; rw [targetRho_def]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hρ_sq : targetRho v0 v ^ 2 ≤ v0 ^ 2 / (N + 1) ^ 2 := by
    simpa only [div_pow] using pow_le_pow_left₀ hρ.le hρ_le 2
  have ht2 := (div_le_div_of_nonneg_right (by nlinarith [ht.le] : 4 * v0 * (v ⬝ᵥ v) ≤ 4 * v0 ^ 2)
    (by positivity : 0 ≤ (N + 1) ^ 2)).trans_eq (by ring : 4 * v0 ^ 2 / (N + 1) ^ 2 = (4 / (N + 1)
    ^ 2) * v0 ^ 2)
  have ht4 := (mul_le_mul_of_nonneg_right hρ_sq (sq_nonneg (β / (1 - β)))).trans_eq (by field_simp
    [hN1, h1β.ne'] : v0 ^ 2 / (N + 1) ^ 2 * (β / (1 - β)) ^ 2 = (β ^ 2 / ((N + 1) ^ 2 * (1 - β) ^
    2)) * v0 ^ 2)
  have ht1 : v0 ^ 2 / (N + 1) = (1 / (N + 1)) * v0 ^ 2 := by ring
  dsimp only [N] at ht1 ht2 ht4; nlinarith [ht.le]
/-- Explicit dimension-independent Euclidean norm bounds on `acptfmPredRhs` for `[Nonempty n]`. -/
theorem acptfmPredRhs_half_vecNorm_sq_le_const {n : Type*} [Fintype n] [Nonempty n] {x s : n → ℝ}
    {v0 r : ℝ} {v : n → ℝ} (hr : ∀ i : Option n, 0 < residualVec x s v0 v i) (hr0 : 0 < r) (hr1 :
    r < 1) (hδ : proxDelta x s v0 v ≤ r / (2 + r)) : (1 / 2 : ℝ) * vecNorm (acptfmPredRhs x s v) ^
    2 ≤ (11 / 2 + r ^ 2 / 16) * v0 ^ 2 ∧ vecNorm (acptfmPredRhs x s v) ≤ Real.sqrt (11 + r ^ 2 /
    8) * v0 := by
  have hv0_pos := pos_of_isParabolicTarget (isParabolicTarget_of_residualVec_pos hr)
  set β : ℝ := r / (2 + r); have h2 := (acptfmPredRhs_half_vecNorm_sq_le hr
    (div_nonneg hr0.le (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)) hδ).2
  have hn1 : (2 : ℝ) ≤ (Fintype.card n : ℝ) + 1 := by
    linarith [show (1 : ℝ) ≤ Fintype.card n from Nat.one_le_cast.mpr Fintype.card_pos]
  have hn1_sq : (4 : ℝ) ≤ ((Fintype.card n : ℝ) + 1) ^ 2 := by nlinarith
  have hc1 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hn1
  have hc2 : 4 / ((Fintype.card n : ℝ) + 1) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hn1_sq
  have hβ_sq : β ^ 2 / (1 - β) ^ 2 = r ^ 2 / 4 := by
    rw [← div_pow, beta_ratio_eq_half_r hr0]; ring
  have hc4 : β ^ 2 / (((Fintype.card n : ℝ) + 1) ^ 2 * (1 - β) ^ 2) ≤ r ^ 2 / 16 := by
    rw [show β ^ 2 / (((Fintype.card n : ℝ) + 1) ^ 2 * (1 - β) ^ 2) =
      (1 / ((Fintype.card n : ℝ) + 1) ^ 2) * (β ^ 2 / (1 - β) ^ 2) by
      rw [div_mul_div_comm, one_mul], hβ_sq]
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one (by norm_num) hn1_sq)
      (by positivity)).trans_eq (by ring)
  have hhalf := h2.trans (mul_le_mul_of_nonneg_right (by linarith : _ ≤ 11 / 2 + r ^ 2 / 16)
    (sq_nonneg v0))
  refine ⟨hhalf, le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hv0_pos.le)⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
section LocalPartition
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k] [Nonempty m]
  [Nonempty k] {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ} {c xStar sStar x s dx ds : m ⊕ k → ℝ} {yStar y
  dy : m → ℝ} {v0 v0_0 τ α r : ℝ} {v v_0 : m ⊕ k → ℝ}
/-- Single-step local upper bound on `1 - α` for `ACPTFM` in the local neighborhood. -/
theorem acptfm_local_one_sub_alpha_le (hopt : IsNonDegenerateOpt A b c xStar sStar yStar) (hfeas :
    IsFeasibleTargetPair A b c x s y v0 v) (hutd : IsUTD A x s (acptfmPredRhs x s v) dx ds dy)
    (hnbhd : 4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar) (hr0 : 0 < r) (hr1 : r < 1) (hδ :
    proxDelta x s v0 v ≤ r / (2 + r)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hfeas' : IsFeasibleTargetPair
    A b c (x + α • dx) (s + α • ds) (y + α • dy) ((1 - α) * v0) ((1 - α) • v)) (hpsi : funcProxPsi
    (x + α • dx) (s + α • ds) ((1 - α) * v0) ((1 - α) • v) = Conic.nesterovOmegaStar r) : 1 - α ≤
    (2 / (targetRho v0 v * r)) * (v ⬝ᵥ v + (4 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar)
    * (v0 ^ 2 / ((Fintype.card (m ⊕ k) : ℝ) + 1) + 4 * v0 * (v ⬝ᵥ v) / ((Fintype.card (m ⊕ k) : ℝ)
    + 1) ^ 2 + 4 * (v ⬝ᵥ v) ^ 2)) + (2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar) * r *
    targetRho v0 v := by
  have hρ := targetRho_pos hfeas.isParabolicTarget; have hsx := hfeas.isStrictPrimalDualFeasible
  have haloc := acptfm_one_sub_alpha_le hfeas hutd hr0 hr1 hδ hα hfeas' hpsi
  have hhad := utd_hadamard_le (d := acptfmPredRhs x s v) hopt hsx.primal_eq (fun j ↦ (hsx.x_pos
    j).le) hsx.dual_eq (fun j ↦ (hsx.s_pos j).le) (fun j ↦ by rw [← hutd.comp_eq j]; ring)
    hutd.primal_eq hutd.dual_eq hnbhd
  have htld := (acptfmPredRhs_half_vecNorm_sq_le hfeas.residualVec_pos (div_nonneg hr0.le (by
    linarith)) ((div_lt_one (by linarith)).mpr (by linarith)) hδ).1
  rw [beta_ratio_eq_half_r hr0] at htld
  have hκ := basisKappaOp_nonneg A; have hπ := hopt.piStar_pos
  rw [show 2 * Real.sqrt 2 * (basisKappaOp A / piStar xStar sStar) *
      vecNorm (acptfmPredRhs x s v) ^ 2 = (4 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar)
      * ((1 / 2 : ℝ) * vecNorm (acptfmPredRhs x s v) ^ 2) by ring] at hhad
  have hg_le := (vecNorm_tptfmG_le v dx ds).trans (add_le_add le_rfl (hhad.trans
    (mul_le_mul_of_nonneg_left htld (by positivity))))
  refine (haloc.trans (mul_le_mul_of_nonneg_left hg_le (by positivity))).trans_eq ?_
  field_simp [hρ.ne', hr0.ne']; ring
section LocalTau
variable (hopt : IsNonDegenerateOpt A b c xStar sStar yStar) (hw0 : IsParabolicTarget v0_0 v_0)
  (hfeas : IsFeasibleTargetPair A b c x s y v0 v) (hutd : IsUTD A x s (acptfmPredRhs x s v) dx ds
  dy) (hnbhd : 4 * basisKappaOp A * v0_0 ≤ piStar xStar sStar) (hv0 : v0 = τ * v0_0) (hv : v = τ •
  v_0) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hδ : proxDelta x s v0 v ≤ r / (2 + r)) (hr0 : 0 < r) (hr1 : r
  < 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hfeas' : IsFeasibleTargetPair A b c (x + α • dx) (s + α • ds)
  (y + α • dy) ((1 - α) * v0) ((1 - α) • v)) (hpsi : funcProxPsi (x + α • dx) (s + α • ds) ((1 -
  α) * v0) ((1 - α) • v) = Conic.nesterovOmegaStar r)
include hopt hw0 hfeas hutd hnbhd hv0 hv hτ0 hτ1 hδ hr0 hr1 hα hfeas' hpsi
/-- Local quadratic convergence inequality for `ACPTFM` valid for all `τ ∈ (0, 1]`. -/
theorem acptfm_local_quad_decay_of_tau : (1 - α) * v0 ≤ (18 * ((Fintype.card (m ⊕ k) : ℝ) + 1) /
    ((v0_0 - τ * (v_0 ⬝ᵥ v_0)) * r) + r * Real.sqrt 2 / (2 * ((Fintype.card (m ⊕ k) : ℝ) + 1) *
    v0_0)) * v0 ^ 2 := by
  have hv0_pos := pos_of_isParabolicTarget hfeas.isParabolicTarget
  have hv0_0_pos := pos_of_isParabolicTarget hw0
  have hnbhd_sx : 4 * basisKappaOp A * (s ⬝ᵥ x) ≤ piStar xStar sStar :=
    (mul_le_mul_of_nonneg_left (hfeas.dotProduct_lt.le.trans (by rw [hv0]; nlinarith))
      (mul_nonneg (by norm_num) (basisKappaOp_nonneg A))).trans hnbhd
  have hloc := acptfm_local_one_sub_alpha_le hopt hfeas hutd hnbhd_sx hr0 hr1 hδ hα hfeas' hpsi
  have hdot_v : v ⬝ᵥ v = τ ^ 2 * (v_0 ⬝ᵥ v_0) := by
    rw [hv]; simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsub_pos : 0 < v0_0 - τ * (v_0 ⬝ᵥ v_0) := by
    have h := sub_pos.mpr hfeas.isParabolicTarget; rw [hv0, hdot_v] at h
    exact pos_of_mul_pos_right ((show τ * v0_0 - τ ^ 2 * (v_0 ⬝ᵥ v_0) = τ * (v0_0 - τ * (v_0 ⬝ᵥ
      v_0)) by ring) ▸ h) hτ0.le
  let N : ℝ := Fintype.card (m ⊕ k); have hN1_pos : 0 < N + 1 := by positivity
  let K : ℝ := 4 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar
  have hρ_eq : targetRho v0 v = τ * (v0_0 - τ * (v_0 ⬝ᵥ v_0)) / (N + 1) := by
    dsimp only [N]; rw [targetRho_def, hv0, hdot_v]; ring
  have hκ := basisKappaOp_nonneg A; have hπ := hopt.piStar_pos
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hkap_div : basisKappaOp A * v0_0 / piStar xStar sStar ≤ 1 / 4 := by
    rw [div_le_iff₀ hπ]; linarith
  let Q : ℝ := v0_0 ^ 2 / (N + 1) + 4 * v0_0 * (v_0 ⬝ᵥ v_0) * τ / (N + 1) ^ 2 + 4 * τ ^ 2 * (v_0
    ⬝ᵥ v_0) ^ 2
  have hterm1 : (2 / (targetRho v0 v * r)) * (v ⬝ᵥ v + K * (v0 ^ 2 / (N + 1) + 4 * v0 * (v ⬝ᵥ v) /
      (N + 1) ^ 2 + 4 * (v ⬝ᵥ v) ^ 2)) ≤ (18 * (N + 1) / ((v0_0 - τ * (v_0 ⬝ᵥ v_0)) * r)) * v0 :=
    by
    have hm1 := mul_le_mul_of_nonneg_left
      (two_mul_norm_quad_coeff_le hτ0.le hτ1 hv0_0_pos hw0.le) hK_nn
    have hm2 : K * ((11 / 2 : ℝ) * v0_0 ^ 2) ≤ 8 * v0_0 := by
      have h22 : 22 * Real.sqrt 2 * (basisKappaOp A * v0_0 / piStar xStar sStar) ≤ 8 :=
        (mul_le_mul_of_nonneg_left hkap_div (by positivity)).trans
          (by linarith [eleven_sqrt_two_lt_sixteen])
      exact (le_of_eq (by dsimp only [K]; ring)).trans
        (mul_le_mul_of_nonneg_right h22 hv0_0_pos.le)
    rw [show (2 / (targetRho v0 v * r)) *
        (v ⬝ᵥ v + K * (v0 ^ 2 / (N + 1) + 4 * v0 * (v ⬝ᵥ v) / (N + 1) ^ 2 + 4 * (v ⬝ᵥ v) ^ 2)) =
      (2 * (N + 1) * τ / ((v0_0 - τ * (v_0 ⬝ᵥ v_0)) * r)) * (v_0 ⬝ᵥ v_0 + K * Q) by
      dsimp only [Q]; rw [hρ_eq, hv0, hdot_v]
      field_simp [hτ0.ne', hsub_pos.ne', hN1_pos.ne', hr0.ne']]
    exact (mul_le_mul_of_nonneg_left (by linarith [hw0.le] : v_0 ⬝ᵥ v_0 + K * Q ≤ 9 * v0_0) (by
      positivity)).trans_eq (by rw [hv0]; ring)
  have hterm2 : (2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar) * r * targetRho v0 v ≤
      (r * Real.sqrt 2 / (2 * (N + 1) * v0_0)) * v0 := by
    have hρ_le : targetRho v0 v ≤ v0 / (N + 1) := by
      dsimp only [N]; rw [targetRho_def]
      exact div_le_div_of_nonneg_right (by linarith [dotProduct_nonneg_self v]) hN1_pos.le
    have hkap2 : 2 * Real.sqrt 2 * basisKappaOp A / piStar xStar sStar ≤
        Real.sqrt 2 / (2 * v0_0) := by
      rw [div_le_div_iff₀ hπ (by positivity)]; nlinarith [Real.sqrt_nonneg 2]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hkap2 hr0.le) hρ_le (targetRho_pos
      hfeas.isParabolicTarget).le (by positivity)).trans_eq (by field_simp [hv0_0_pos.ne',
      hN1_pos.ne'])
  have h1α_le : 1 - α ≤ (18 * (N + 1) / ((v0_0 - τ * (v_0 ⬝ᵥ v_0)) * r) + r * Real.sqrt 2 / (2 *
      (N + 1) * v0_0)) * v0 := by dsimp only [N, K] at hterm1 hterm2 ⊢; linarith
  exact (mul_le_mul_of_nonneg_right h1α_le hv0_pos.le).trans_eq (by dsimp only [N]; ring)
/-- Quadratic local convergence inequality for `ACPTFM` whenever `v0 < v0_0`. -/
theorem acptfm_local_quad_decay (hlt : v0 < v0_0) : (1 - α) * v0 ≤ (18 * ((Fintype.card (m ⊕ k) :
    ℝ) + 1) / ((v0_0 - v0) * r) + r * Real.sqrt 2 / (2 * ((Fintype.card (m ⊕ k) : ℝ) + 1) * v0_0))
    * v0 ^ 2 := by
  have hdiv : 18 * ((Fintype.card (m ⊕ k) : ℝ) + 1) / ((v0_0 - τ * (v_0 ⬝ᵥ v_0)) * r) ≤ 18 *
      ((Fintype.card (m ⊕ k) : ℝ) + 1) / ((v0_0 - v0) * r) :=
    div_le_div_of_nonneg_left (by positivity) (mul_pos (sub_pos.mpr hlt) hr0)
      (mul_le_mul_of_nonneg_right (by rw [hv0]; nlinarith [hw0.le, hτ0.le]) hr0.le)
  exact (acptfm_local_quad_decay_of_tau hopt hw0 hfeas hutd hnbhd hv0 hv hτ0 hτ1 hδ hr0 hr1 hα
    hfeas' hpsi).trans (mul_le_mul_of_nonneg_right (add_le_add hdiv le_rfl) (sq_nonneg v0))
end LocalTau
end LocalPartition
end ACPTFMLocal

/-! ### 4. Global Polynomial-Time Complexity -/

section ACPTFMGlobal
/-- Dimension-dependent energy factor `n_r = 25 / 6 + n / (1 - β)` for `ACPTFM`. -/
noncomputable def acptfmNr (n : ℕ) (β : ℝ) : ℝ := 25 / 6 + (n : ℝ) / (1 - β)
theorem acptfmNr_def (n : ℕ) (β : ℝ) : acptfmNr n β = 25 / 6 + (n : ℝ) / (1 - β) := rfl
/-- `acptfmNr n β` is strictly positive whenever `β < 1`. -/
theorem acptfmNr_pos (n : ℕ) {β : ℝ} (hβ1 : β < 1) : 0 < acptfmNr n β := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1; rw [acptfmNr_def]; positivity
/-- Closed-form identity `acptfmNr n (r / (2 + r)) = 25 / 6 + (1 + r / 2) * n` for `2 + r ≠ 0`. -/
theorem acptfmNr_eq_r (n : ℕ) {r : ℝ} (hr2 : 2 + r ≠ 0) : acptfmNr n (r / (2 + r)) = 25 / 6 + (1 +
    r / 2) * (n : ℝ) := by
  rw [acptfmNr_def]
  have hden : 1 - r / (2 + r) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (· * (2 + r)) h0
    simp only [sub_mul, one_mul, div_mul_cancel₀ _ hr2, zero_mul] at h1; linarith
  field_simp [hr2, hden]; ring
/-- Aspect-ratio identity `targetAlphaBar / (targetAlphaBar - 1) = v0 / (v0 - v ⬝ᵥ v)`. -/
theorem targetAlphaBar_div_sub_one {n : Type*} [Fintype n] {v0 : ℝ} {v : n → ℝ} (ht :
    IsParabolicTarget v0 v) (hv : v ≠ 0) : targetAlphaBar v0 v / (targetAlphaBar v0 v - 1) = v0 /
    (v0 - v ⬝ᵥ v) := by
  have hvv : 0 < v ⬝ᵥ v := by rw [← vecNorm_sq]; exact sq_pos_of_pos (vecNorm_pos_iff.mpr hv)
  have hsub : v0 - v ⬝ᵥ v ≠ 0 := (sub_pos.mpr ht).ne'
  have hαsub : targetAlphaBar v0 v - 1 ≠ 0 := (sub_pos.mpr (one_lt_targetAlphaBar ht hv)).ne'
  rw [targetAlphaBar_def]; field_simp [hvv.ne', hsub, hαsub]
/-- Augmented complexity factor `ñ_r = (n + 1) / 2 + acptfmNr n β` for `ACPTFM`. -/
noncomputable def acptfmTildeNr (n : ℕ) (β : ℝ) : ℝ := ((n : ℝ) + 1) / 2 + acptfmNr n β
theorem acptfmTildeNr_def (n : ℕ) (β : ℝ) : acptfmTildeNr n β = ((n : ℝ) + 1) / 2 + acptfmNr n β
    := rfl
/-- `acptfmTildeNr n β` is strictly positive whenever `β < 1`. -/
theorem acptfmTildeNr_pos (n : ℕ) {β : ℝ} (hβ1 : β < 1) : 0 < acptfmTildeNr n β := by
  have hn := acptfmNr_pos n hβ1; rw [acptfmTildeNr_def]; positivity
/-- Global potential decay parameter `γ(n, r) = 1 / (1 + √(ñ_r / r))` for `ACPTFM`. -/
noncomputable def acptfmGamma (n : ℕ) (r : ℝ) : ℝ := 1 / (1 + Real.sqrt (acptfmTildeNr n (r / (2 +
    r)) / r))
theorem acptfmGamma_def (n : ℕ) (r : ℝ) : acptfmGamma n r = 1 / (1 + Real.sqrt (acptfmTildeNr n (r
    / (2 + r)) / r)) := rfl
/-- `acptfmGamma n r` is always strictly positive. -/
theorem acptfmGamma_pos (n : ℕ) (r : ℝ) : 0 < acptfmGamma n r := by
  rw [acptfmGamma_def]; exact div_pos zero_lt_one (by positivity)
/-- Lower bound `√r / (4 * √(n + 1)) ≤ acptfmGamma n r` of order `Ω(1 / √(n + 1))` on `(0, 1)`. -/
theorem sqrt_div_le_acptfmGamma (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : Real.sqrt r / (4 *
    Real.sqrt ((n : ℝ) + 1)) ≤ acptfmGamma n r := by
  set β : ℝ := r / (2 + r)
  have hβ_lt : β < 1 / 3 := by
    dsimp only [β]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h1β_pos : 0 < 1 - β := by linarith
  have hnt_le : acptfmTildeNr n β ≤ 5 * ((n : ℝ) + 1) := by
    rw [acptfmTildeNr_def, acptfmNr_def]
    have hinv : (1 - β)⁻¹ ≤ 3 / 2 := by rw [inv_eq_one_div, div_le_iff₀ h1β_pos]; linarith
    have hn_div : (n : ℝ) / (1 - β) ≤ (3 / 2 : ℝ) * (n : ℝ) := by
      simpa only [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg
        n)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsqrt_le : Real.sqrt (acptfmTildeNr n β / r) ≤ 3 * (Real.sqrt ((n : ℝ) + 1) / Real.sqrt r)
    := by
    rw [← Real.sqrt_div (by positivity), Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (div_le_div_of_nonneg_right hnt_le hr0.le).trans ((div_le_div_of_nonneg_right (by
      linarith [Nat.cast_nonneg (α := ℝ) n] : 5 * ((n : ℝ) + 1) ≤ 9 * ((n : ℝ) + 1))
      hr0.le).trans_eq (by ring))
  have h1_le : 1 ≤ Real.sqrt ((n : ℝ) + 1) / Real.sqrt r := (one_le_div (Real.sqrt_pos.mpr
    hr0)).mpr <| ((Real.sqrt_le_sqrt hr1.le).trans_eq Real.sqrt_one).trans (Real.le_sqrt_of_sq_le
    (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hden_le : 1 + Real.sqrt (acptfmTildeNr n β / r) ≤
      4 * Real.sqrt ((n : ℝ) + 1) / Real.sqrt r := by rw [mul_div_assoc]; linarith
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0; rw [acptfmGamma_def]
  exact (le_of_eq (by field_simp [hsr_pos.ne'])).trans (one_div_le_one_div_of_le (by positivity)
    hden_le)
/-- Algebraic step lower bound for `r * nTilde⁻¹ ≤ (α ^ 2 / (1 - α)) * u ^ 2` with `1 ≤ u`. -/
theorem acptfm_alpha_ge_of_ag_ratio {α r nTilde u : ℝ} (hα0 : 0 < α) (hr : 0 < r) (hn : 0 <
    nTilde) (hu : 1 ≤ u) (hag : r * nTilde⁻¹ ≤ (α ^ 2 / (1 - α)) * u ^ 2) : α < 1 ∧ (1 / (1 +
    Real.sqrt (nTilde / r))) / u ≤ α := by
  have hpos_lhs := mul_pos hr (inv_pos.mpr hn)
  have h1α : 0 < 1 - α := by
    by_contra hle; push Not at hle; linarith [mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos (sq_nonneg α) hle) (sq_nonneg u)]
  refine ⟨sub_pos.mp h1α, ?_⟩
  have hsq_le : r / nTilde ≤ (u * α / (1 - α)) ^ 2 := by
    rw [div_eq_mul_inv, div_pow, mul_pow, show u ^ 2 * α ^ 2 / (1 - α) ^ 2 =
      (α ^ 2 / (1 - α) ^ 2) * u ^ 2 by ring]
    exact hag.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg α)
      (sq_pos_of_pos h1α) (by nlinarith)) (sq_nonneg u))
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu; have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (div_nonneg (mul_pos hu_pos hα0).le h1α.le)] at hsqrt
  set s : ℝ := Real.sqrt (nTilde / r); have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hn hr)
  have hs_prod : Real.sqrt (r / nTilde) * s = 1 := by
    dsimp only [s]; rw [← Real.sqrt_mul (div_pos hr hn).le,
      show (r / nTilde) * (nTilde / r) = 1 by field_simp [hr.ne', hn.ne'], Real.sqrt_one]
  have hm := mul_le_mul_of_nonneg_right hsqrt (mul_pos hs_pos h1α).le
  rw [show Real.sqrt (r / nTilde) * (s * (1 - α)) = (Real.sqrt (r / nTilde) * s) * (1 - α) by
    ring, hs_prod, one_mul,
    show u * α / (1 - α) * (s * (1 - α)) = s * u * α by field_simp [h1α.ne']] at hm
  have h1_le : 1 ≤ (1 + s) * u * α := (show (1 : ℝ) ≤ (1 + s * u) * α by linarith).trans
    ((mul_le_mul_of_nonneg_right (by linarith : 1 + s * u ≤ (1 + s) * u) hα0.le).trans_eq (by
    ring))
  rw [div_div, div_le_iff₀ (mul_pos (by positivity) hu_pos)]; linarith
/-- Aspect-ratio form of the algebraic step lower bound for `1 < αBar`. -/
theorem acptfm_alpha_ge_of_ag {α r nTilde αBar : ℝ} (hα0 : 0 < α) (hr : 0 < r) (hn : 0 < nTilde)
    (hαBar : 1 < αBar) (hag : r * nTilde⁻¹ ≤ (α ^ 2 / (1 - α)) * (αBar / (αBar - 1)) ^ 2) : α < 1
    ∧ (1 / (1 + Real.sqrt (nTilde / r))) * ((αBar - 1) / αBar) ≤ α := by
  have hsub : 0 < αBar - 1 := sub_pos.mpr hαBar; have hαBar_pos : 0 < αBar := by linarith
  obtain ⟨hα1, hge⟩ := acptfm_alpha_ge_of_ag_ratio hα0 hr hn ((one_le_div hsub).mpr (by linarith))
    hag
  exact ⟨hα1, (le_of_eq (by field_simp [hsub.ne', hαBar_pos.ne'])).trans hge⟩
section GlobalEnergy
variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {c x s dx ds : n →
  ℝ} {y dy : m → ℝ} {v0 β : ℝ} {v : n → ℝ} (hfeas : IsFeasibleTargetPair A b c x s y v0 v) (hutd :
  IsUTD A x s (acptfmPredRhs x s v) dx ds dy) (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 3) (hδ : proxDelta x s
  v0 v ≤ β)
include hfeas hutd hβ0 hβ1 hδ
/-- Scaled energy bound for the auto-correcting predictor UTD valid for all targets `v`. -/
theorem acptfm_scaled_energy_le : ∑ j : n, (s j / x j) * dx j ^ 2 + ∑ j : n, (x j / s j) * ds j ^
    2 ≤ acptfmNr (Fintype.card n) β * (v0 / (v0 - v ⬝ᵥ v)) ^ 2 * targetRho v0 v := by
  let N : ℝ := Fintype.card n; let ρ : ℝ := targetRho v0 v; let u : ℝ := v0 / (v0 - v ⬝ᵥ v)
  let r : Option n → ℝ := fun i ↦ residualVec x s v0 v i / ρ; let t : n → ℝ := fun j ↦ v j ^ 2 / ρ
  have hsub := sub_pos.mpr hfeas.isParabolicTarget
  have hρ : 0 < ρ := targetRho_pos hfeas.isParabolicTarget
  have hu := ratio_factor_ge_one hfeas.isParabolicTarget
  have hβ_lt1 : β < 1 := lt_trans hβ1 (by norm_num); have h1β := sub_pos.mpr hβ_lt1
  have hr_pos : ∀ i : Option n, 0 < r i := fun i ↦ div_pos (hfeas.residualVec_pos i) hρ
  have ht_nn : ∀ j : n, 0 ≤ t j := fun j ↦ div_nonneg (sq_nonneg _) hρ.le
  rw [hutd.energy_eq fun j ↦ ⟨(hfeas.isStrictPrimalDualFeasible.x_pos j).ne',
    (hfeas.isStrictPrimalDualFeasible.s_pos j).ne'⟩]
  have hN1 : N + 1 ≠ 0 := by positivity
  have hvv_div : (v ⬝ᵥ v) / (N + 1) = ρ * (u - 1) := by
    dsimp only [N, ρ, u]; rw [targetRho_def]; field_simp [hN1, hsub.ne']; ring
  have hxs_eq : ∀ j : n, x j * s j = ρ * (t j + r (some j)) := fun j ↦ by
    dsimp only [t, r]; rw [residualVec_some]; field_simp [hρ.ne']; ring
  have hrhs_eq : ∀ j : n, acptfmPredRhs x s v j =
      ρ * ((u + r (some j) - 1) - 2 * (t j + r (some j))) := fun j ↦ by
    rw [acptfmPredRhs_apply]; change (v ⬝ᵥ v) / (N + 1) - v j ^ 2 - x j * s j = _
    rw [hvv_div, hxs_eq j, show v j ^ 2 = ρ * t j by dsimp only [t]; field_simp [hρ.ne']]; ring
  have hcoord : ∀ j : n, acptfmPredRhs x s v j ^ 2 / (x j * s j) ≤ ρ * (u ^ 2 + (u ^ 2 - 2 * u) *
      (1 - r (some j)) + (u - 1) ^ 2 * ((r (some j) - 1) ^ 2 / r (some j)) +
      (-4 * (u - 1) + 4 * t j)) := fun j ↦ by
    have htr_pos := add_pos_of_nonneg_of_pos (ht_nn j) (hr_pos (some j)); have hrs_pos := hr_pos
      (some j)
    have hid1 : acptfmPredRhs x s v j ^ 2 / (x j * s j) =
        ρ * ((u + r (some j) - 1) ^ 2 / (t j + r (some j)) + (-4 * (u - 1) + 4 * t j)) := by
      rw [hrhs_eq j, hxs_eq j]; field_simp [hρ.ne', htr_pos.ne']; ring
    have hle_r := div_le_div_of_nonneg_left (sq_nonneg (u + r (some j) - 1)) hrs_pos
      (by linarith [ht_nn j] : r (some j) ≤ t j + r (some j))
    have hid2 : (u + r (some j) - 1) ^ 2 / r (some j) = u ^ 2 + (u ^ 2 - 2 * u) *
        (1 - r (some j)) + (u - 1) ^ 2 * ((r (some j) - 1) ^ 2 / r (some j)) := by
      field_simp [hrs_pos.ne']; ring
    rw [hid1]; exact mul_le_mul_of_nonneg_left (by linarith [hle_r, hid2]) hρ.le
  have hsum_t : ∑ j : n, t j = (N + 1) * (u - 1) := by
    dsimp only [t, N, ρ, u]; rw [← Finset.sum_div, show ∑ j : n, v j ^ 2 = v ⬝ᵥ v from
      Finset.sum_congr rfl fun j _ ↦ sq (v j), targetRho_def]; field_simp [hN1, hsub.ne']; ring
  have hA : ∑ j : n, (-4 * (u - 1) + 4 * t j) ≤ u ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hsum_t]
    change (Fintype.card n : ℝ) * (-4 * (u - 1)) + 4 * ((N + 1) * (u - 1)) ≤ u ^ 2
    dsimp only [N]; nlinarith [sq_nonneg (u - 2)]
  have hB : ∑ _j : n, u ^ 2 ≤ (N / (1 - β)) * u ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
      ((le_div_iff₀ h1β).mpr (by nlinarith [show 0 ≤ N from Nat.cast_nonneg _])) (sq_nonneg u)
  have hC : ∑ j : n, (u ^ 2 - 2 * u) * (1 - r (some j)) ≤ (1 / 2 : ℝ) * u ^ 2 := by
    rw [← Finset.mul_sum]
    have htot : r none + ∑ j : n, r (some j) = N + 1 := by
      rw [← Fintype.sum_option]; dsimp only [r, N]
      rw [← Finset.sum_div, sum_residualVec, mul_div_cancel_right₀ _ hρ.ne']
    rw [show ∑ j : n, (1 - r (some j)) = r none - 1 by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      dsimp only [N] at htot; linarith]
    have hr0_low : 1 - β ≤ r none := (le_div_iff₀ hρ).mpr (residualVec_ge_of_proxDelta_le
      hfeas.residualVec_pos hβ0 hβ_lt1 hδ none)
    have hhigh2 : r none - 1 ≤ 1 / 2 := by
      have hr0_high : r none ≤ 1 / (1 - β) := (div_le_div_iff₀ hρ h1β).mpr (by
        linarith [(le_div_iff₀ h1β).mp (residualVec_le_of_proxDelta_le hfeas.residualVec_pos hβ0
          hβ_lt1 hδ none)])
      linarith [(div_le_div_iff₀ h1β (by norm_num : (0 : ℝ) < 2)).mpr (by linarith :
        1 * 2 ≤ 3 * (1 - β))]
    rcases lt_or_ge u 2 with hu2 | hu2
    · nlinarith [sq_nonneg (u - 1), mul_le_mul_of_nonneg_left
        (show 1 - r none ≤ 1 / 3 by linarith) (by nlinarith : 0 ≤ 2 * u - u ^ 2)]
    · exact (mul_le_mul_of_nonneg_left hhigh2 (by nlinarith)).trans (by nlinarith)
  have hD : ∑ j : n, (u - 1) ^ 2 * ((r (some j) - 1) ^ 2 / r (some j)) ≤ (1 / 6 : ℝ) * u ^ 2 := by
    rw [← Finset.mul_sum]
    have hsum_chi1 : ∑ j : n, (r (some j) - 1) ^ 2 / r (some j) ≤ chiOne x s v0 v ^ 2 := by
      rw [chiOne_def, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (mul_pos
        (hfeas.residualVec_pos i) hρ).le), Fintype.sum_option]
      refine le_add_of_nonneg_of_le (div_nonneg (sq_nonneg _) (mul_pos (hfeas.residualVec_pos
        none) hρ).le) (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
      dsimp only [r, ρ]; field_simp [(targetRho_pos hfeas.isParabolicTarget).ne',
        (hfeas.residualVec_pos (some j)).ne']
    have hc1_sq : chiOne x s v0 v ^ 2 ≤ 1 / 6 := by
      have h1 := pow_le_pow_left₀ (chiOne_nonneg x s v0 v) (chiOne_le_of_proxDelta_le
        hfeas.residualVec_pos hβ0 hβ_lt1 hδ) 2
      rw [div_pow, Real.sq_sqrt h1β.le] at h1
      exact h1.trans (by rw [div_le_div_iff₀ h1β (by norm_num)]; nlinarith)
    exact (mul_le_mul (by nlinarith : (u - 1) ^ 2 ≤ u ^ 2) (hsum_chi1.trans hc1_sq)
      (Finset.sum_nonneg fun j _ ↦ div_nonneg (sq_nonneg _) (hr_pos (some j)).le)
      (sq_nonneg u)).trans_eq (by ring)
  have hsum4 : ∑ j : n, acptfmPredRhs x s v j ^ 2 / (x j * s j) ≤ ρ * ((N / (1 - β)) * u ^ 2 +
      (1 / 2 : ℝ) * u ^ 2 + (1 / 6 : ℝ) * u ^ 2 + u ^ 2) := by
    refine (Finset.sum_le_sum fun j _ ↦ hcoord j).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (by linarith) hρ.le
  exact hsum4.trans (by
    rw [acptfmNr_def]; dsimp only [N]; nlinarith [mul_nonneg (sq_nonneg u) hρ.le])
/-- Scaled energy bound for `ACPTFM` in terms of `targetAlphaBar v0 v` when `v ≠ 0`. -/
theorem acptfm_scaled_energy_le_alphaBar (hv : v ≠ 0) : ∑ j : n, (s j / x j) * dx j ^ 2 + ∑ j : n,
    (x j / s j) * ds j ^ 2 ≤ acptfmNr (Fintype.card n) β * (targetAlphaBar v0 v / (targetAlphaBar
    v0 v - 1)) ^ 2 * targetRho v0 v :=
  targetAlphaBar_div_sub_one hfeas.isParabolicTarget hv ▸
    acptfm_scaled_energy_le hfeas hutd hβ0 hβ1 hδ
/-- Global normalized perturbation bound `‖g̃‖ / ρ(w) ≤ (ñ_r / 2) * (v0 / (v0 - v ⬝ᵥ v)) ^ 2`. -/
theorem acptfm_vecNorm_g_div_rho_le : vecNorm (tptfmG v dx ds) / targetRho v0 v ≤ (acptfmTildeNr
    (Fintype.card n) β / 2) * (v0 / (v0 - v ⬝ᵥ v)) ^ 2 := by
  let u : ℝ := v0 / (v0 - v ⬝ᵥ v); have hρ := targetRho_pos hfeas.isParabolicTarget
  have hsub := sub_pos.mpr hfeas.isParabolicTarget; have hsx := hfeas.isStrictPrimalDualFeasible
  have h2had := two_mul_vecNorm_mul_le_energy (dx := dx) (ds := ds) fun j ↦ ⟨hsx.x_pos j,
    hsx.s_pos j⟩
  have hhad : vecNorm (dx * ds) ≤ (acptfmNr (Fintype.card n) β / 2) * u ^ 2 * targetRho v0 v := by
    change 2 * vecNorm (dx * ds) ≤ _ at h2had
    linarith [h2had.trans (acptfm_scaled_energy_le hfeas hutd hβ0 hβ1 hδ)]
  have hvv_le : (v ⬝ᵥ v) / targetRho v0 v ≤ (((Fintype.card n : ℝ) + 1) / 4) * u ^ 2 := by
    have hN1 : (Fintype.card n : ℝ) + 1 ≠ 0 := by positivity
    rw [show (v ⬝ᵥ v) / targetRho v0 v = ((Fintype.card n : ℝ) + 1) * (u - 1) by
      dsimp only [u]; rw [targetRho_def]; field_simp [hN1, hsub.ne']; ring]
    exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u - 2)] : u - 1 ≤ u ^ 2 / 4) (by
      positivity)).trans_eq (by ring)
  exact ((div_le_div_of_nonneg_right (vecNorm_tptfmG_le v dx ds) hρ.le).trans_eq (add_div _ _
    _)).trans ((add_le_add hvv_le ((div_le_iff₀ hρ).mpr hhad)).trans_eq
    (by rw [acptfmTildeNr_def]; dsimp only [u]; ring))
end GlobalEnergy
section GlobalDecay
variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {c x s dx ds : n →
  ℝ} {y dy : m → ℝ} {v0 α r : ℝ} {v : n → ℝ} (hfeas : IsFeasibleTargetPair A b c x s y v0 v) (hutd
  : IsUTD A x s (acptfmPredRhs x s v) dx ds dy) (hr0 : 0 < r) (hr1 : r < 1) (hδ : proxDelta x s v0
  v ≤ r / (2 + r)) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hfeas' : IsFeasibleTargetPair A b c (x + α • dx)
  (s + α • ds) (y + α • dy) ((1 - α) * v0) ((1 - α) • v)) (hpsi : funcProxPsi (x + α • dx) (s + α
  • ds) ((1 - α) * v0) ((1 - α) • v) = Conic.nesterovOmegaStar r)
include hfeas hutd hr0 hr1 hδ hα hfeas' hpsi
/-- Step-size quadratic ratio inequality for `ACPTFM`. -/
theorem acptfm_step_ag_ineq : r * (acptfmTildeNr (Fintype.card n) (r / (2 + r)))⁻¹ ≤ (α ^ 2 / (1 -
    α)) * (v0 / (v0 - v ⬝ᵥ v)) ^ 2 := by
  have hβ1 : r / (2 + r) < 1 / 3 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hn_pos := acptfmTildeNr_pos (Fintype.card n) (lt_trans hβ1 (by norm_num))
  have hhalf := acptfm_half_r_le hfeas hutd hr0 hr1 hδ hα hfeas' hpsi
  have h1α := sub_pos.mpr hα.2; have hρ := targetRho_pos hfeas.isParabolicTarget
  rw [show α ^ 2 / ((1 - α) * targetRho v0 v) * vecNorm (tptfmG v dx ds) =
    (α ^ 2 / (1 - α)) * (vecNorm (tptfmG v dx ds) / targetRho v0 v) by
    field_simp [h1α.ne', hρ.ne']] at hhalf
  have hgv := acptfm_vecNorm_g_div_rho_le hfeas hutd (div_nonneg hr0.le (by linarith)) hβ1 hδ
  have hmul := mul_le_mul_of_nonneg_left (hhalf.trans (mul_le_mul_of_nonneg_left hgv (by
    positivity))) (mul_pos (by norm_num : (0 : ℝ) < 2) (inv_pos.mpr hn_pos)).le
  exact ((le_of_eq (by ring)).trans hmul).trans_eq (by field_simp [hn_pos.ne'])
/-- Aspect-ratio form of `acptfm_step_ag_ineq` in terms of `targetAlphaBar v0 v` when `v ≠ 0`. -/
theorem acptfm_step_ag_ineq_alphaBar (hv : v ≠ 0) : r * (acptfmTildeNr (Fintype.card n) (r / (2 +
    r)))⁻¹ ≤ (α ^ 2 / (1 - α)) * (targetAlphaBar v0 v / (targetAlphaBar v0 v - 1)) ^ 2 :=
  targetAlphaBar_div_sub_one hfeas.isParabolicTarget hv ▸
    acptfm_step_ag_ineq hfeas hutd hr0 hr1 hδ hα hfeas' hpsi
/-- Global target potential decay for `ACPTFM` with `γ = acptfmGamma (card n) r`. -/
theorem acptfm_global_decay : targetMuStar ((1 - α) * v0) ((1 - α) • v) ≤ targetMuStar v0 v / (1 +
    acptfmGamma (Fintype.card n) r) := by
  have hag := acptfm_step_ag_ineq hfeas hutd hr0 hr1 hδ hα hfeas' hpsi
  have hn_pos : 0 < acptfmTildeNr (Fintype.card n) (r / (2 + r)) :=
    acptfmTildeNr_pos (Fintype.card n) ((div_lt_one (by linarith)).mpr (by linarith))
  have hge := (acptfm_alpha_ge_of_ag_ratio hα.1 hr0 hn_pos (ratio_factor_ge_one
    hfeas.isParabolicTarget) hag).2
  rw [← acptfmGamma_def] at hge; have hsub := sub_pos.mpr hfeas.isParabolicTarget
  have hv0_pos := pos_of_isParabolicTarget hfeas.isParabolicTarget
  rw [show acptfmGamma (Fintype.card n) r / (v0 / (v0 - v ⬝ᵥ v)) =
    acptfmGamma (Fintype.card n) r * (v0 - v ⬝ᵥ v) / v0 by field_simp [hv0_pos.ne', hsub.ne'],
    div_le_iff₀ hv0_pos] at hge
  exact targetMuStar_greedy_decay (acptfmGamma_pos (Fintype.card n) r).le hα.1.le hα.2
    hfeas.isParabolicTarget hge
end GlobalDecay
end ACPTFMGlobal

/-! ### 5. ACPTFM Step, Sequence Trajectory, and Local-Convergence Wiring -/

section ACPTFMSteps
variable {m n : Type*} [Fintype m] [Fintype n]
/-- Single iteration of `ACPTFM` at constant acceptance level `β = r / (2 + r)`. -/
def IsACPTFMStep (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r : ℝ) (x s : n → ℝ) (y : m → ℝ) (v0
    : ℝ) (v x' s' : n → ℝ) (y' : m → ℝ) (v0' : ℝ) (v' : n → ℝ) : Prop := IsFeasibleTargetPair A b
    c x s y v0 v ∧ ((proxDelta x s v0 v ≤ r / (2 + r) ∧ ∃ (α : ℝ) (dx ds : n → ℝ) (dy : m → ℝ), α
    ∈ Set.Ioo (0 : ℝ) 1 ∧ IsUTD A x s (acptfmPredRhs x s v) dx ds dy ∧ x' = x + α • dx ∧ s' = s +
    α • ds ∧ y' = y + α • dy ∧ v0' = (1 - α) * v0 ∧ v' = (1 - α) • v ∧ IsFeasibleTargetPair A b c
    x' s' y' v0' v' ∧ (funcProxPsi x' s' v0' v' = Conic.nesterovOmegaStar r ∨ ((∀ t ∈ Set.Ico (0 :
    ℝ) 1, IsFeasibleTargetPair A b c (x + t • dx) (s + t • ds) (y + t • dy) ((1 - t) * v0) ((1 -
    t) • v) ∧ funcProxPsi (x + t • dx) (s + t • ds) ((1 - t) * v0) ((1 - t) • v) <
    Conic.nesterovOmegaStar r) ∧ targetMuStar v0' v' ≤ targetMuStar v0 v / (1 + acptfmGamma
    (Fintype.card n) r)))) ∨ (r / (2 + r) < proxDelta x s v0 v ∧ v0' = v0 ∧ v' = v ∧ ∃ (α : ℝ) (dx
    ds : n → ℝ) (dy : m → ℝ), 0 < α ∧ IsUTD A x s (correctorRhs x s v0 v) dx ds dy ∧ x' = x + α •
    dx ∧ s' = s + α • ds ∧ y' = y + α • dy ∧ IsFeasibleTargetPair A b c x' s' y' v0 v ∧
    funcProxPsi x' s' v0 v ≤ funcProxPsi x s v0 v - Conic.nesterovOmega ((r / (2 + r)) / Real.sqrt
    (1 + cPlus r / cMinus r))))
theorem isACPTFMStep_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r : ℝ) (x s : n → ℝ) (y : m →
    ℝ) (v0 : ℝ) (v x' s' : n → ℝ) (y' : m → ℝ) (v0' : ℝ) (v' : n → ℝ) : IsACPTFMStep A b c r x s y
    v0 v x' s' y' v0' v' = (IsFeasibleTargetPair A b c x s y v0 v ∧ ((proxDelta x s v0 v ≤ r / (2
    + r) ∧ ∃ (α : ℝ) (dx ds : n → ℝ) (dy : m → ℝ), α ∈ Set.Ioo (0 : ℝ) 1 ∧ IsUTD A x s
    (acptfmPredRhs x s v) dx ds dy ∧ x' = x + α • dx ∧ s' = s + α • ds ∧ y' = y + α • dy ∧ v0' =
    (1 - α) * v0 ∧ v' = (1 - α) • v ∧ IsFeasibleTargetPair A b c x' s' y' v0' v' ∧ (funcProxPsi x'
    s' v0' v' = Conic.nesterovOmegaStar r ∨ ((∀ t ∈ Set.Ico (0 : ℝ) 1, IsFeasibleTargetPair A b c
    (x + t • dx) (s + t • ds) (y + t • dy) ((1 - t) * v0) ((1 - t) • v) ∧ funcProxPsi (x + t • dx)
    (s + t • ds) ((1 - t) * v0) ((1 - t) • v) < Conic.nesterovOmegaStar r) ∧ targetMuStar v0' v' ≤
    targetMuStar v0 v / (1 + acptfmGamma (Fintype.card n) r)))) ∨ (r / (2 + r) < proxDelta x s v0
    v ∧ v0' = v0 ∧ v' = v ∧ ∃ (α : ℝ) (dx ds : n → ℝ) (dy : m → ℝ), 0 < α ∧ IsUTD A x s
    (correctorRhs x s v0 v) dx ds dy ∧ x' = x + α • dx ∧ s' = s + α • ds ∧ y' = y + α • dy ∧
    IsFeasibleTargetPair A b c x' s' y' v0 v ∧ funcProxPsi x' s' v0 v ≤ funcProxPsi x s v0 v -
    Conic.nesterovOmega ((r / (2 + r)) / Real.sqrt (1 + cPlus r / cMinus r))))) := rfl
/-- Sequence predicate for an `ACPTFM` execution initialized via `(initV0, initV)`. -/
def IsACPTFMSeq [Nonempty n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r : ℝ) (xSeq sSeq : ℕ → n
    → ℝ) (ySeq : ℕ → m → ℝ) (v0Seq : ℕ → ℝ) (vSeq : ℕ → n → ℝ) : Prop :=
    IsStrictPrimalDualFeasible A b c (xSeq 0) (sSeq 0) (ySeq 0) ∧ v0Seq 0 = initV0 (xSeq 0) (sSeq
    0) ∧ vSeq 0 = initV (xSeq 0) (sSeq 0) ∧ ∀ k, IsACPTFMStep A b c r (xSeq k) (sSeq k) (ySeq k)
    (v0Seq k) (vSeq k) (xSeq (k + 1)) (sSeq (k + 1)) (ySeq (k + 1)) (v0Seq (k + 1)) (vSeq (k + 1))
theorem isACPTFMSeq_def [Nonempty n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r : ℝ) (xSeq sSeq
    : ℕ → n → ℝ) (ySeq : ℕ → m → ℝ) (v0Seq : ℕ → ℝ) (vSeq : ℕ → n → ℝ) : IsACPTFMSeq A b c r xSeq
    sSeq ySeq v0Seq vSeq = (IsStrictPrimalDualFeasible A b c (xSeq 0) (sSeq 0) (ySeq 0) ∧ v0Seq 0
    = initV0 (xSeq 0) (sSeq 0) ∧ vSeq 0 = initV (xSeq 0) (sSeq 0) ∧ ∀ k, IsACPTFMStep A b c r
    (xSeq k) (sSeq k) (ySeq k) (v0Seq k) (vSeq k) (xSeq (k + 1)) (sSeq (k + 1)) (ySeq (k + 1))
    (v0Seq (k + 1)) (vSeq (k + 1))) := rfl
/-- Every `IsACPTFMStep` preserves `funcProxPsi ≤ Conic.nesterovOmegaStar r` and `targetMuStar`
monotonicity. -/
theorem IsACPTFMStep.potential_invariant {A : Matrix m n ℝ} {b : m → ℝ} {c x s x' s' : n → ℝ} {y
    y' : m → ℝ} {v0 v0' r : ℝ} {v v' : n → ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hstep : IsACPTFMStep A
    b c r x s y v0 v x' s' y' v0' v') (hpsi : funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar r) :
    IsFeasibleTargetPair A b c x' s' y' v0' v' ∧ funcProxPsi x' s' v0' v' ≤
    Conic.nesterovOmegaStar r ∧ targetMuStar v0' v' ≤ targetMuStar v0 v := by
  rcases hstep with ⟨hfeas, hpred | hcorr⟩
  · rcases hpred with ⟨hδ, α, dx, ds, dy, hα, hutd, rfl, rfl, rfl, rfl, rfl, hfeas', hbr⟩
    have hγ : 1 ≤ 1 + acptfmGamma (Fintype.card n) r :=
      by linarith [acptfmGamma_pos (Fintype.card n) r]
    rcases hbr with hhit | ⟨hall, hdec⟩
    · exact ⟨hfeas', hhit.le, (acptfm_global_decay hfeas hutd hr0 hr1 hδ hα hfeas' hhit).trans
        (div_le_self (targetMuStar_pos hfeas.isParabolicTarget).le hγ)⟩
    · exact ⟨hfeas', (hall α ⟨hα.1.le, hα.2⟩).2.le,
        hdec.trans (div_le_self (targetMuStar_pos hfeas.isParabolicTarget).le hγ)⟩
  · rcases hcorr with ⟨_, rfl, rfl, _, _, _, _, _, _, rfl, rfl, rfl, hfeas', hdec⟩
    have hω := Conic.nesterovOmega_pos (div_pos (div_pos hr0 (by linarith : 0 < 2 + r))
      (Real.sqrt_pos.mpr (by positivity [cPlus_pos hr1, cMinus_pos r] :
        0 < 1 + cPlus r / cMinus r)))
    exact ⟨hfeas', by linarith, le_rfl⟩
/-- Existence of a valid `ACPTFM` step whenever `A` has full row rank and `r ∈ (0, 1)`. -/
theorem exists_acptfmStep {A : Matrix m n ℝ} {b : m → ℝ} {c x s : n → ℝ} {y : m → ℝ} {v0 r : ℝ} {v
    : n → ℝ} (hA : A.HasFullRowRank) (hfeas : IsFeasibleTargetPair A b c x s y v0 v) (hr0 : 0 < r)
    (hr1 : r < 1) (hψ : funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar r) : ∃ x' s' y' v0' v',
    IsACPTFMStep A b c r x s y v0 v x' s' y' v0' v' := by
  let hsx := hfeas.isStrictPrimalDualFeasible
  by_cases hδ : proxDelta x s v0 v ≤ r / (2 + r)
  · obtain ⟨⟨dx, ds, dy⟩, hutd, _⟩ := existsUnique_isUTD hA
      (fun j ↦ ⟨hsx.x_pos j, hsx.s_pos j⟩) (acptfmPredRhs x s v)
    obtain ⟨α, hα, hfeas', hbr⟩ := exists_ray_decay_step hfeas
      (fun t _ ↦ utd_affine_feasible hsx hutd t) hr0 hr1 (acptfmGamma_pos (Fintype.card n) r)
      (funcProxPsi_lt_of_proxDelta_le hfeas.residualVec_pos hr0 hr1 hδ)
    exact ⟨x + α • dx, s + α • ds, y + α • dy, (1 - α) * v0, (1 - α) • v, hfeas, Or.inl ⟨hδ, α,
      dx, ds, dy, hα, hutd, rfl, rfl, rfl, rfl, rfl, hfeas', hbr⟩⟩
  · push Not at hδ; obtain ⟨α, dx, ds, dy, hα, hutd, hfeas', hdec⟩ :=
      exists_correctorStep hA hfeas hr1 hψ (div_pos hr0 (by linarith)) hδ
    exact ⟨x + α • dx, s + α • ds, y + α • dy, v0, v, hfeas, Or.inr ⟨hδ, rfl, rfl, α, dx, ds, dy,
      hα, hutd, rfl, rfl, rfl, hfeas', hdec⟩⟩
/-- Inductive invariants along any `IsACPTFMSeq` trajectory for `r ∈ (0, 1)`. -/
theorem IsACPTFMSeq.invariants [Nonempty n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {r : ℝ}
    {xSeq sSeq : ℕ → n → ℝ} {ySeq : ℕ → m → ℝ} {v0Seq : ℕ → ℝ} {vSeq : ℕ → n → ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hseq : IsACPTFMSeq A b c r xSeq sSeq ySeq v0Seq vSeq) (k : ℕ) :
    IsFeasibleTargetPair A b c (xSeq k) (sSeq k) (ySeq k) (v0Seq k) (vSeq k) ∧ funcProxPsi (xSeq
    k) (sSeq k) (v0Seq k) (vSeq k) ≤ Conic.nesterovOmegaStar r ∧ targetMuStar (v0Seq k) (vSeq k) ≤
    targetMuStar (v0Seq 0) (vSeq 0) := by
  induction k with
  | zero =>
    rcases hseq with ⟨h0, hv0_0, hv_0, _⟩; rw [hv0_0, hv_0]
    exact ⟨isFeasibleTargetPair_init h0, (funcProxPsi_init h0.x_pos h0.s_pos).trans_le
      (Conic.nesterovOmegaStar_nonneg hr1), le_rfl⟩
  | succ k ih =>
    exact let ⟨hf, hp, hm⟩ := (hseq.2.2.2 k).potential_invariant hr0 hr1 ih.2.1
      ⟨hf, hp, hm.trans ih.2.2⟩
/-- Ray-scaling representation `(v0Seq k, vSeq k) = τ_k • (v0Seq 0, vSeq 0)` with `0 < τ_k ≤ 1`
and strict target decrease `v0Seq k < v0Seq 0` for all `k ≥ 1`. -/
theorem IsACPTFMSeq.exists_tau_and_lt [Nonempty n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {r :
    ℝ} {xSeq sSeq : ℕ → n → ℝ} {ySeq : ℕ → m → ℝ} {v0Seq : ℕ → ℝ} {vSeq : ℕ → n → ℝ} (hr0 : 0 < r)
    (hseq : IsACPTFMSeq A b c r xSeq sSeq ySeq v0Seq vSeq) : (∀ k, ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ v0Seq
    k = τ * v0Seq 0 ∧ vSeq k = τ • vSeq 0) ∧ (∀ k, 1 ≤ k → v0Seq k < v0Seq 0) := by
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
  · induction k with
    | zero => exact ⟨1, zero_lt_one, le_rfl, (one_mul _).symm, (one_smul _ _).symm⟩
    | succ k ih =>
      obtain ⟨τ, hτ0, hτ1, hv0k, hvk⟩ := ih; rcases hseq.2.2.2 k with ⟨_, hpred | hcorr⟩
      · rcases hpred with ⟨_, α, _, _, _, hα, _, _, _, _, hv0', hv', _, _⟩
        exact ⟨(1 - α) * τ, mul_pos (sub_pos.mpr hα.2) hτ0, by nlinarith [hα.1],
          by rw [hv0', hv0k, mul_assoc], by rw [hv', hvk, smul_smul]⟩
      · exact ⟨τ, hτ0, hτ1, hcorr.2.1.trans hv0k, hcorr.2.2.1.trans hvk⟩
  · induction k with
    | zero => omega
    | succ k ih =>
      rcases hseq.2.2.2 k with ⟨hfk, hpred | hcorr⟩
      · rcases hpred with ⟨_, α, _, _, _, hα, _, _, _, _, hv0', _, _, _⟩
        have hpos := pos_of_isParabolicTarget hfk.isParabolicTarget
        have hlt : v0Seq (k + 1) < v0Seq k := by rw [hv0']; nlinarith [hα.1]
        exact match k with | 0 => hlt | _ + 1 => hlt.trans (ih (by omega))
      · rcases k with _ | k
        · have hβ := hcorr.1; rw [hseq.2.1, hseq.2.2.1, proxDelta_init] at hβ
          linarith [div_pos hr0 (by linarith : (0 : ℝ) < 2 + r)]
        · exact hcorr.2.1.trans_lt (ih (by omega))
end ACPTFMSteps
/-- Trajectory-level local quadratic convergence of `IsACPTFMSeq` at any boundary-hit predictor
step `nStep ≥ 1` inside `4 * basisKappaOp A * v0Seq 0 ≤ piStar xStar sStar`. -/
theorem IsACPTFMSeq.local_quad_decay {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    [DecidableEq k] [Nonempty m] [Nonempty k] {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ} {c xStar sStar
    : m ⊕ k → ℝ} {yStar : m → ℝ} {r : ℝ} {xSeq sSeq : ℕ → m ⊕ k → ℝ} {ySeq : ℕ → m → ℝ} {v0Seq : ℕ
    → ℝ} {vSeq : ℕ → m ⊕ k → ℝ} {nStep : ℕ} (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hseq : IsACPTFMSeq A b c r xSeq sSeq ySeq v0Seq vSeq) (hnbhd : 4 * basisKappaOp A * v0Seq 0 ≤
    piStar xStar sStar) (hr0 : 0 < r) (hr1 : r < 1) (hn : 1 ≤ nStep) (hδ : proxDelta (xSeq nStep)
    (sSeq nStep) (v0Seq nStep) (vSeq nStep) ≤ r / (2 + r)) (hpsi : funcProxPsi (xSeq (nStep + 1))
    (sSeq (nStep + 1)) (v0Seq (nStep + 1)) (vSeq (nStep + 1)) = Conic.nesterovOmegaStar r) : v0Seq
    (nStep + 1) ≤ (18 * ((Fintype.card (m ⊕ k) : ℝ) + 1) / ((v0Seq 0 - v0Seq nStep) * r) + r *
    Real.sqrt 2 / (2 * ((Fintype.card (m ⊕ k) : ℝ) + 1) * v0Seq 0)) * v0Seq nStep ^ 2 := by
  obtain ⟨htau, hlt_all⟩ := hseq.exists_tau_and_lt hr0
  obtain ⟨τ, hτ0, hτ1, hv0_eq, hv_eq⟩ := htau nStep
  have hw0 : IsParabolicTarget (v0Seq 0) (vSeq 0) :=
    hseq.2.1 ▸ hseq.2.2.1 ▸ (isFeasibleTargetPair_init hseq.1).isParabolicTarget
  rcases hseq.2.2.2 nStep with ⟨hfeas, hpred | hcorr⟩
  · rcases hpred with ⟨_, α, dx, ds, dy, hα, hutd, hx', hs', hy', hv0', hv', hfeas', _⟩
    rw [hx', hs', hy', hv0', hv'] at hfeas'; rw [hx', hs', hv0', hv'] at hpsi; rw [hv0']
    exact acptfm_local_quad_decay hopt hw0 hfeas hutd hnbhd hv0_eq hv_eq hτ0 hτ1 hδ hr0 hr1 hα
      hfeas' hpsi (hlt_all nStep hn)
  · linarith [hcorr.1]

end Papers.arxiv_2412_14934
