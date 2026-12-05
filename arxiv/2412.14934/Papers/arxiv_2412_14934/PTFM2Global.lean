module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yurii Nesterov, "Local and Global Convergence of Greedy Parabolic Target-Following Methods for
Linear Programming", arXiv:2412.14934 (v1), https://arxiv.org/abs/2412.14934. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2412_14934.PTFM2

/-!
# Second-Order Prediction PTFM (PTFM2): Global Complexity and Trajectory Invariants

Formalizes global polynomial-time potential decay, step/trajectory predicates, and trajectory-level
cubic local-convergence wiring for `PTFM2` (`arXiv:2412.14934v1`, Section 6).

## Main declarations
`ptfm2HatNrSq`, `ptfm2HatNr`, `ptfm2BarNr`, `ptfm2HatNr_lt_acptfmNr`, `ptfm2BarNr_eq_acptfmNr`,
`ptfm2_hat_scaled_energy_le_two_term`, `ptfm2_hat_scaled_energy_le`,
`ptfm2_hat_scaled_energy_le_alphaBar`, `ptfm2_vecNorm_g2_le`, `ptfm2_vecNorm_g1_le`,
`rpow_third_div_le_of_add_pow`, `ptfm2Kappa1`, `ptfm2Kappa2`, `ptfm2Gamma`, `ptfm2Gamma_pos`,
`rpow_div_le_ptfm2Gamma`, `ptfm2_step2_ineq`, `ptfm2_global_decay`, `IsPTFM2Step`, `IsPTFM2Seq`,
`IsPTFM2Step.potential_invariant`, `exists_ptfm2Step`, `IsPTFM2Seq.invariants`,
`IsPTFM2Seq.exists_tau_and_lt`, `IsPTFM2Seq.local_cubic_decay`.

## Source correspondence
Compiled source `arXiv:2412.14934v1` (`main.tex`): `\label{lm-Hat}`, `\label{eq-Rate3}`.

## Formalization Notes
Theorem `\label{eq-Rate3}` (`IsPTFM2Seq.local_cubic_decay`) delegates to `ptfm2_local_cubic_decay`
in `PTFM2.lean` using `basisKappaOp A`. Verified under standard Lean axioms.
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
private lemma vecNorm_zero_head_option {n : Type*} [Fintype n] (u : n → ℝ) :
    vecNorm (fun i : Option n ↦ Option.elim i 0 u) = vecNorm u :=
  le_antisymm (le_of_sq_le_sq (by rw [vecNorm_option_split]; simp) (vecNorm_nonneg _))
    (le_of_sq_le_sq (by rw [vecNorm_option_split]; simp) (vecNorm_nonneg _))
private lemma ratio_factor_ge_one {n : Type*} [Fintype n] {v0 : ℝ} {v : n → ℝ}
    (ht : IsParabolicTarget v0 v) : 1 ≤ v0 / (v0 - v ⬝ᵥ v) :=
  (one_le_div (sub_pos.mpr ht)).mpr (by linarith [dotProduct_nonneg_self v])
private lemma cube_rpow_third {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
end PrivateHelpers
/-! ### 4. Global Polynomial-Time Complexity -/

section PTFM2Global

/-- Second-order squared complexity factor
`n̂_r² = (16 / 27) * (n + 1) + (1 / 2) * acptfmNr n β ^ 2`. -/
noncomputable def ptfm2HatNrSq (n : ℕ) (β : ℝ) : ℝ :=
  (16 / 27 : ℝ) * ((n : ℝ) + 1) + (1 / 2 : ℝ) * acptfmNr n β ^ 2

theorem ptfm2HatNrSq_def (n : ℕ) (β : ℝ) :
    ptfm2HatNrSq n β = (16 / 27 : ℝ) * ((n : ℝ) + 1) + (1 / 2 : ℝ) * acptfmNr n β ^ 2 := rfl

/-- `ptfm2HatNrSq n β` is strictly positive for all `n : ℕ` and `β : ℝ`. -/
theorem ptfm2HatNrSq_pos (n : ℕ) (β : ℝ) : 0 < ptfm2HatNrSq n β := by
  rw [ptfm2HatNrSq_def]; positivity

/-- Second-order complexity factor `n̂_r = √(ptfm2HatNrSq n β)`. -/
noncomputable def ptfm2HatNr (n : ℕ) (β : ℝ) : ℝ := Real.sqrt (ptfm2HatNrSq n β)

theorem ptfm2HatNr_def (n : ℕ) (β : ℝ) : ptfm2HatNr n β = Real.sqrt (ptfm2HatNrSq n β) := rfl

/-- `ptfm2HatNr n β` is strictly positive for all `n : ℕ` and `β : ℝ`. -/
theorem ptfm2HatNr_pos (n : ℕ) (β : ℝ) : 0 < ptfm2HatNr n β :=
  Real.sqrt_pos.mpr (ptfm2HatNrSq_pos n β)

/-- Combined complexity factor `n̄_r = max (ptfm2HatNr n β) (acptfmNr n β)`. -/
noncomputable def ptfm2BarNr (n : ℕ) (β : ℝ) : ℝ := max (ptfm2HatNr n β) (acptfmNr n β)

theorem ptfm2BarNr_def (n : ℕ) (β : ℝ) :
    ptfm2BarNr n β = max (ptfm2HatNr n β) (acptfmNr n β) := rfl

/-- For `0 ≤ β < 1`, `ptfm2HatNr n β < acptfmNr n β`. -/
theorem ptfm2HatNr_lt_acptfmNr (n : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ptfm2HatNr n β < acptfmNr n β := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hn_le : (n : ℝ) ≤ (n : ℝ) / (1 - β) :=
    (le_div_iff₀ h1β).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hnr_ge : 25 / 6 + (n : ℝ) ≤ acptfmNr n β := by rw [acptfmNr_def]; linarith
  have hsq_gt : (32 / 27 : ℝ) * ((n : ℝ) + 1) < acptfmNr n β ^ 2 :=
    lt_of_lt_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) n] :
      (32 / 27 : ℝ) * ((n : ℝ) + 1) < (25 / 6 + (n : ℝ)) ^ 2)
      (pow_le_pow_left₀ (by positivity) hnr_ge 2)
  rw [ptfm2HatNr_def, Real.sqrt_lt' (acptfmNr_pos n hβ1), ptfm2HatNrSq_def]; linarith

/-- For `0 ≤ β < 1`, `ptfm2BarNr n β = acptfmNr n β`. -/
theorem ptfm2BarNr_eq_acptfmNr (n : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ptfm2BarNr n β = acptfmNr n β := by
  rw [ptfm2BarNr_def]; exact max_eq_right (ptfm2HatNr_lt_acptfmNr n hβ0 hβ1).le

private lemma two_mul_u_sub_one_le {u : ℝ} (hu : 0 ≤ u) :
    2 * u * (u - 1) ≤ (16 / 27 : ℝ) * u ^ 4 := by
  nlinarith [mul_nonneg (mul_nonneg hu (sq_nonneg (2 * u - 3))) (by linarith : 0 ≤ u + 3),
    sq_nonneg (u ^ 2)]

section HatEnergy
variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
  {c x s dx1 ds1 dx2 ds2 : n → ℝ} {y dy1 dy2 : m → ℝ} {v0 β : ℝ} {v : n → ℝ}
  (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
  (hutd1 : IsUTD A x s (acptfmPredRhs x s v) dx1 ds1 dy1)
  (hutd2 : IsUTD A x s (ptfm2SecondRhs v dx1 ds1) dx2 ds2 dy2)
  (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 3) (hδ : proxDelta x s v0 v ≤ β)
include hfeas hutd1 hutd2 hβ0 hβ1 hδ

/-- Two-term scaled energy bound for the second-order UTD `(dx2, ds2, dy2)` valid for all `v`. -/
theorem ptfm2_hat_scaled_energy_le_two_term :
    ∑ j : n, (s j / x j) * dx2 j ^ 2 + ∑ j : n, (x j / s j) * ds2 j ^ 2 ≤
      (2 * ((Fintype.card n : ℝ) + 1) * (v0 / (v0 - v ⬝ᵥ v)) * (v0 / (v0 - v ⬝ᵥ v) - 1) +
        (acptfmNr (Fintype.card n) β ^ 2 / 2) * (v0 / (v0 - v ⬝ᵥ v)) ^ 4) *
        (targetRho v0 v / (1 - β)) := by
  let N : ℝ := Fintype.card n; let ρ : ℝ := targetRho v0 v; let u : ℝ := v0 / (v0 - v ⬝ᵥ v)
  let t : n → ℝ := fun j ↦ v j ^ 2 + ρ
  have hsx := hfeas.isStrictPrimalDualFeasible
  have hsub := sub_pos.mpr hfeas.isParabolicTarget
  have hρ : 0 < ρ := targetRho_pos hfeas.isParabolicTarget
  have hu := ratio_factor_ge_one hfeas.isParabolicTarget
  have hβ_lt1 : β < 1 := lt_trans hβ1 (by norm_num); have h1β := sub_pos.mpr hβ_lt1
  have hN1 : N + 1 ≠ 0 := by positivity
  have hxs_ge : ∀ j : n, (1 - β) * t j ≤ x j * s j := fun j ↦
    xs_ge_of_proxDelta_le hfeas.residualVec_pos hβ0 hβ_lt1 hδ j
  rw [hutd2.energy_eq fun j ↦ ⟨(hsx.x_pos j).ne', (hsx.s_pos j).ne'⟩]
  have hsplit : ∑ j : n, ptfm2SecondRhs v dx1 ds1 j ^ 2 / (x j * s j) ≤
      2 * (∑ j : n, (t j - u * ρ) ^ 2 / (x j * s j)) +
        2 * (∑ j : n, (dx1 j * ds1 j) ^ 2 / (x j * s j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hrhs_j : ptfm2SecondRhs v dx1 ds1 j = (t j - u * ρ) - dx1 j * ds1 j := by
      rw [ptfm2SecondRhs_apply]; dsimp only [t, u, ρ, N]; rw [targetRho_def]
      field_simp [hN1, hsub.ne']; ring
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, ← mul_add]
    exact div_le_div_of_nonneg_right (by rw [hrhs_j]; linarith [sq_nonneg ((t j - u * ρ) +
      dx1 j * ds1 j)]) (mul_pos (hsx.x_pos j) (hsx.s_pos j)).le
  have hterm1 : ∑ j : n, (t j - u * ρ) ^ 2 / (x j * s j) ≤
      (N + 1) * u * (u - 1) * (ρ / (1 - β)) := by
    have hle1 : ∑ j : n, (t j - u * ρ) ^ 2 / (x j * s j) ≤
        (1 / (1 - β)) * ∑ j : n, (t j - 2 * u * ρ + u ^ 2 * ρ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have htj : ρ ≤ t j := by dsimp [t]; linarith [sq_nonneg (v j)]
      have htj_pos : 0 < t j := lt_of_lt_of_le hρ htj
      have hdiv1 := div_le_div_of_nonneg_left (sq_nonneg (t j - u * ρ)) (mul_pos h1β htj_pos)
        (hxs_ge j)
      have hid : (t j - u * ρ) ^ 2 / ((1 - β) * t j) =
          (1 / (1 - β)) * (t j - 2 * u * ρ + (u * ρ) ^ 2 / t j) := by
        field_simp [h1β.ne', htj_pos.ne']; ring
      have hdiv2 : (u * ρ) ^ 2 / t j ≤ u ^ 2 * ρ :=
        (div_le_div_of_nonneg_left (sq_nonneg _) hρ htj).trans_eq (by field_simp [hρ.ne'])
      exact (hdiv1.trans_eq hid).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hsum_t : ∑ j : n, t j = (N + 1) * (u - 1) * ρ + N * ρ := by
      have hv2 : ∑ j : n, v j ^ 2 = v ⬝ᵥ v := Finset.sum_congr rfl fun j _ ↦ sq (v j)
      have hvv : v ⬝ᵥ v = (N + 1) * (u - 1) * ρ := by
        dsimp only [N, u, ρ]; rw [targetRho_def]; field_simp [hN1, hsub.ne']; ring
      simp only [t, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hv2,
        hvv]; rfl
    have hsum_eval : ∑ j : n, (t j - 2 * u * ρ + u ^ 2 * ρ) =
        ((u - 1) + N * u * (u - 1)) * ρ := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hsum_t]; dsimp only [N]; ring
    have hu_le : (u - 1) + N * u * (u - 1) ≤ (N + 1) * u * (u - 1) := by nlinarith
    exact hle1.trans (((le_of_eq (by rw [hsum_eval])).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu_le hρ.le) (by positivity))).trans_eq
      (by ring))
  have hterm2 : 2 * ∑ j : n, (dx1 j * ds1 j) ^ 2 / (x j * s j) ≤
      (acptfmNr (Fintype.card n) β ^ 2 / 2) * u ^ 4 * (ρ / (1 - β)) := by
    have hle_sum : ∑ j : n, (dx1 j * ds1 j) ^ 2 / (x j * s j) ≤
        vecNorm (dx1 * ds1) ^ 2 / ((1 - β) * ρ) := by
      rw [vecNorm_sq_eq_sum_sq, Finset.sum_div]
      refine Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_left (sq_nonneg _)
        (mul_pos h1β hρ) ((mul_le_mul_of_nonneg_left (by dsimp [t]; linarith [sq_nonneg (v j)])
          h1β.le).trans (hxs_ge j))
    have hdxds : 2 * vecNorm (dx1 * ds1) ≤ acptfmNr (Fintype.card n) β * u ^ 2 * ρ :=
      (two_mul_vecNorm_mul_le_energy fun j ↦ ⟨hsx.x_pos j, hsx.s_pos j⟩).trans
        (acptfm_scaled_energy_le hfeas hutd1 hβ0 hβ1 hδ)
    have hsq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (vecNorm_nonneg _)) hdxds 2
    refine (mul_le_mul_of_nonneg_left hle_sum (by norm_num)).trans ?_
    rw [show 2 * (vecNorm (dx1 * ds1) ^ 2 / ((1 - β) * ρ)) =
      (2 * vecNorm (dx1 * ds1)) ^ 2 / (2 * (1 - β) * ρ) by field_simp [h1β.ne', hρ.ne']]
    exact (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq
      (by field_simp [h1β.ne', hρ.ne'])
  dsimp only [N, u, ρ] at hsplit hterm1 hterm2; linarith

/-- Lemma 7: universal scaled energy bound via
`ptfm2HatNrSq` valid for all targets `v`. -/
theorem ptfm2_hat_scaled_energy_le :
    ∑ j : n, (s j / x j) * dx2 j ^ 2 + ∑ j : n, (x j / s j) * ds2 j ^ 2 ≤
      ptfm2HatNrSq (Fintype.card n) β * (v0 / (v0 - v ⬝ᵥ v)) ^ 4 *
        (targetRho v0 v / (1 - β)) := by
  let u : ℝ := v0 / (v0 - v ⬝ᵥ v)
  have hu : 0 ≤ u := le_trans zero_le_one (ratio_factor_ge_one hfeas.isParabolicTarget)
  have h1β : 0 < 1 - β := by linarith
  have hρ := targetRho_pos hfeas.isParabolicTarget
  have h2u := mul_le_mul_of_nonneg_left (two_mul_u_sub_one_le hu)
    (by positivity : (0 : ℝ) ≤ (Fintype.card n : ℝ) + 1)
  have hcoef : 2 * ((Fintype.card n : ℝ) + 1) * u * (u - 1) +
      (acptfmNr (Fintype.card n) β ^ 2 / 2) * u ^ 4 ≤
      ptfm2HatNrSq (Fintype.card n) β * u ^ 4 := by
    rw [ptfm2HatNrSq_def]; linarith
  exact (ptfm2_hat_scaled_energy_le_two_term hfeas hutd1 hutd2 hβ0 hβ1 hδ).trans
    (mul_le_mul_of_nonneg_right hcoef (div_nonneg hρ.le h1β.le))

/-- Aspect-ratio form of Lemma 7 in terms of `targetAlphaBar v0 v` when
`v ≠ 0`. -/
theorem ptfm2_hat_scaled_energy_le_alphaBar (hv : v ≠ 0) :
    let αBar := targetAlphaBar v0 v
    ∑ j : n, (s j / x j) * dx2 j ^ 2 + ∑ j : n, (x j / s j) * ds2 j ^ 2 ≤
      (2 * ((Fintype.card n : ℝ) + 1) * αBar / (αBar - 1) ^ 2 +
        (acptfmNr (Fintype.card n) β ^ 2 / 2) * (αBar / (αBar - 1)) ^ 4) *
        (targetRho v0 v / (1 - β)) ∧
    ∑ j : n, (s j / x j) * dx2 j ^ 2 + ∑ j : n, (x j / s j) * ds2 j ^ 2 ≤
      ptfm2HatNrSq (Fintype.card n) β * (αBar / (αBar - 1)) ^ 4 * (targetRho v0 v / (1 - β)) := by
  intro αBar
  have hu_eq : αBar / (αBar - 1) = v0 / (v0 - v ⬝ᵥ v) :=
    targetAlphaBar_div_sub_one hfeas.isParabolicTarget hv
  have hαsub : αBar - 1 ≠ 0 := (sub_pos.mpr (one_lt_targetAlphaBar hfeas.isParabolicTarget hv)).ne'
  have hu_mul : 2 * ((Fintype.card n : ℝ) + 1) * (v0 / (v0 - v ⬝ᵥ v)) *
      (v0 / (v0 - v ⬝ᵥ v) - 1) = 2 * ((Fintype.card n : ℝ) + 1) * αBar / (αBar - 1) ^ 2 := by
    rw [← hu_eq]; field_simp [hαsub]; ring
  exact ⟨hu_mul ▸ hu_eq ▸ ptfm2_hat_scaled_energy_le_two_term hfeas hutd1 hutd2 hβ0 hβ1 hδ,
    hu_eq ▸ ptfm2_hat_scaled_energy_le hfeas hutd1 hutd2 hβ0 hβ1 hδ⟩

/-- Euclidean norm bound on the quartic perturbation `ptfm2G2 dx2 ds2`. -/
theorem ptfm2_vecNorm_g2_le :
    vecNorm (ptfm2G2 dx2 ds2) ≤
      (ptfm2HatNrSq (Fintype.card n) β / (2 * (1 - β))) * (v0 / (v0 - v ⬝ᵥ v)) ^ 4 *
        targetRho v0 v := by
  have hsx := hfeas.isStrictPrimalDualFeasible
  have h1β : 0 < 1 - β := by linarith
  have hg2_eq : vecNorm (ptfm2G2 dx2 ds2) = vecNorm (dx2 * ds2) := by
    rw [show ptfm2G2 dx2 ds2 = fun i ↦ Option.elim i 0 (dx2 * ds2) by ext i; cases i <;> rfl]
    exact vecNorm_zero_head_option (dx2 * ds2)
  have h2am : 2 * vecNorm (dx2 * ds2) ≤
      ptfm2HatNrSq (Fintype.card n) β * (v0 / (v0 - v ⬝ᵥ v)) ^ 4 *
        (targetRho v0 v / (1 - β)) :=
    (two_mul_vecNorm_mul_le_energy fun j ↦ ⟨hsx.x_pos j, hsx.s_pos j⟩).trans
      (ptfm2_hat_scaled_energy_le hfeas hutd1 hutd2 hβ0 hβ1 hδ)
  rw [hg2_eq]; linarith [show (ptfm2HatNrSq (Fintype.card n) β / (2 * (1 - β))) *
      (v0 / (v0 - v ⬝ᵥ v)) ^ 4 * targetRho v0 v =
    (1 / 2 : ℝ) * (ptfm2HatNrSq (Fintype.card n) β * (v0 / (v0 - v ⬝ᵥ v)) ^ 4 *
      (targetRho v0 v / (1 - β))) by field_simp [h1β.ne']]

/-- Euclidean norm bound on the cubic cross-perturbation `ptfm2G1 dx1 ds1 dx2 ds2`. -/
theorem ptfm2_vecNorm_g1_le :
    vecNorm (ptfm2G1 dx1 ds1 dx2 ds2) ≤
      (ptfm2HatNr (Fintype.card n) β * Real.sqrt (acptfmNr (Fintype.card n) β) /
        Real.sqrt (1 - β)) * (v0 / (v0 - v ⬝ᵥ v)) ^ 3 * targetRho v0 v := by
  let u : ℝ := v0 / (v0 - v ⬝ᵥ v); let ρ : ℝ := targetRho v0 v
  let n1 : ℝ := acptfmNr (Fintype.card n) β; let n2 : ℝ := ptfm2HatNr (Fintype.card n) β
  have hsx := hfeas.isStrictPrimalDualFeasible
  have h1β : 0 < 1 - β := by linarith
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one (ratio_factor_ge_one hfeas.isParabolicTarget)
  have hn1_pos : 0 < n1 := acptfmNr_pos (Fintype.card n) (by linarith)
  have hn2_pos : 0 < n2 := ptfm2HatNr_pos (Fintype.card n) β
  let τ : ℝ := Real.sqrt (n1 * (1 - β)) / (n2 * u)
  have hτ_pos : 0 < τ := by positivity
  have hg1_l1 : vecNorm (ptfm2G1 dx1 ds1 dx2 ds2) ≤
      ∑ j : n, (|dx2 j * ds1 j| + |ds2 j * dx1 j|) := by
    rw [show ptfm2G1 dx1 ds1 dx2 ds2 = fun i ↦ Option.elim i 0 (dx2 * ds1 + ds2 * dx1) by
      ext i; cases i <;> rfl, vecNorm_zero_head_option]
    exact (vecNorm_le_l1Norm _).trans (by
      rw [l1Norm_def]; exact Finset.sum_le_sum fun j _ ↦ abs_add_le _ _)
  have ham : ∀ {x0 s0 a b : ℝ}, 0 < x0 → 0 < s0 →
      2 * |a * b| ≤ τ * (s0 / x0) * a ^ 2 + τ⁻¹ * (x0 / s0) * b ^ 2 := by
    intro x0 s0 a b hx0 hs0
    have hdiff : τ * (s0 / x0) * a ^ 2 + τ⁻¹ * (x0 / s0) * b ^ 2 - 2 * |a * b| =
        (τ * s0 * |a| - x0 * |b|) ^ 2 / (τ * x0 * s0) := by
      rw [abs_mul, ← sq_abs a, ← sq_abs b]
      field_simp [hτ_pos.ne', hx0.ne', hs0.ne']; ring
    linarith [div_nonneg (sq_nonneg (τ * s0 * |a| - x0 * |b|)) (by positivity : 0 ≤ τ * x0 * s0)]
  have hsum_le : 2 * ∑ j : n, (|dx2 j * ds1 j| + |ds2 j * dx1 j|) ≤
      τ * (∑ j : n, (s j / x j) * dx2 j ^ 2 + ∑ j : n, (x j / s j) * ds2 j ^ 2) +
        τ⁻¹ * (∑ j : n, (s j / x j) * dx1 j ^ 2 + ∑ j : n, (x j / s j) * ds1 j ^ 2) := by
    rw [Finset.mul_sum, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      linarith [ham (a := dx2 j) (b := ds1 j) (hsx.x_pos j) (hsx.s_pos j),
        ham (a := ds2 j) (b := dx1 j) (hsx.s_pos j) (hsx.x_pos j)]
  have hE2 := ptfm2_hat_scaled_energy_le hfeas hutd1 hutd2 hβ0 hβ1 hδ
  have hE1 := acptfm_scaled_energy_le hfeas hutd1 hβ0 hβ1 hδ
  have hcomb := (mul_le_mul_of_nonneg_left hg1_l1 (by norm_num : (0 : ℝ) ≤ 2)).trans
    (hsum_le.trans (add_le_add (mul_le_mul_of_nonneg_left hE2 hτ_pos.le)
      (mul_le_mul_of_nonneg_left hE1 (inv_pos.mpr hτ_pos).le)))
  have hn2_sq : ptfm2HatNrSq (Fintype.card n) β = n2 ^ 2 :=
    (Real.sq_sqrt (ptfm2HatNrSq_pos (Fintype.card n) β).le).symm
  have hsqrt_mul : Real.sqrt (n1 * (1 - β)) = Real.sqrt n1 * Real.sqrt (1 - β) :=
    Real.sqrt_mul hn1_pos.le _
  have hsq1β : Real.sqrt (1 - β) ^ 2 = 1 - β := Real.sq_sqrt h1β.le
  have hsqn1 : Real.sqrt n1 ^ 2 = n1 := Real.sq_sqrt hn1_pos.le
  have hrhs_eq : τ * (ptfm2HatNrSq (Fintype.card n) β * u ^ 4 * (ρ / (1 - β))) +
      τ⁻¹ * (n1 * u ^ 2 * ρ) =
      2 * ((n2 * Real.sqrt n1 / Real.sqrt (1 - β)) * u ^ 3 * ρ) := by
    dsimp only [τ]; rw [hn2_sq, hsqrt_mul]
    have hsn1 : Real.sqrt n1 ≠ 0 := (Real.sqrt_pos.mpr hn1_pos).ne'
    have hs1β : Real.sqrt (1 - β) ≠ 0 := (Real.sqrt_pos.mpr h1β).ne'
    field_simp [hn2_pos.ne', hu_pos.ne', h1β.ne', hsn1, hs1β]
    rw [hsq1β, hsqn1]; ring
  dsimp only [u, ρ, n1, n2] at hcomb hrhs_eq; linarith

end HatEnergy

/-- Algebraic root lower bound for `rHat ≤ τ ^ 3 + τ ^ 4` (`rHat > 0`, `τ > 0`). -/
theorem rpow_third_div_le_of_add_pow {rHat τ : ℝ} (hr : 0 < rHat) (hτ : 0 < τ)
    (h : rHat ≤ τ ^ 3 + τ ^ 4) :
    rHat ^ (1 / 3 : ℝ) / (1 + (1 / 3 : ℝ) * rHat ^ (1 / 3 : ℝ)) ≤ τ := by
  let a : ℝ := rHat ^ (1 / 3 : ℝ)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hr _
  have ha3 : a ^ 3 = rHat := cube_rpow_third hr.le
  by_contra hlt; push Not at hlt
  have hden_pos : 0 < 1 + (1 / 3 : ℝ) * a := by positivity
  have hτ_lt_a : τ < a := hlt.trans (div_lt_self ha_pos (by linarith))
  have h1τ_lt : 1 + τ < (1 + (1 / 3 : ℝ) * a) ^ 3 := by nlinarith [sq_nonneg a]
  have hpow3 : τ ^ 3 < (a / (1 + (1 / 3 : ℝ) * a)) ^ 3 := pow_lt_pow_left₀ hlt hτ.le (by norm_num)
  have hprod : τ ^ 3 * (1 + τ) < (a / (1 + (1 / 3 : ℝ) * a)) ^ 3 * (1 + (1 / 3 : ℝ) * a) ^ 3 :=
    mul_lt_mul'' hpow3 h1τ_lt (by positivity) (by positivity)
  rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hden_pos.ne'), ha3] at hprod
  linarith [show τ ^ 3 + τ ^ 4 = τ ^ 3 * (1 + τ) by ring]

/-- Numerator coefficient `κ₁(r, β) = ((r / 2) * √(1 - β)) ^ (1 / 3)` in `\label{eq-Rate2}`. -/
noncomputable def ptfm2Kappa1 (r β : ℝ) : ℝ := ((r / 2) * Real.sqrt (1 - β)) ^ (1 / 3 : ℝ)

theorem ptfm2Kappa1_def (r β : ℝ) :
    ptfm2Kappa1 r β = ((r / 2) * Real.sqrt (1 - β)) ^ (1 / 3 : ℝ) := rfl

/-- Denominator coefficient `κ₂(r, β) = 1 + (1 / 6) * (r / (2 * (1 - β))) ^ (1 / 3)` in
`\label{eq-Rate2}`. -/
noncomputable def ptfm2Kappa2 (r β : ℝ) : ℝ :=
  1 + (1 / 6 : ℝ) * (r / (2 * (1 - β))) ^ (1 / 3 : ℝ)

theorem ptfm2Kappa2_def (r β : ℝ) :
    ptfm2Kappa2 r β = 1 + (1 / 6 : ℝ) * (r / (2 * (1 - β))) ^ (1 / 3 : ℝ) := rfl

/-- Global potential decay parameter `γ₂(n, r)` of `\label{eq-Rate2}` for `PTFM2` at
`β = r / (2 + r)`. -/
noncomputable def ptfm2Gamma (n : ℕ) (r : ℝ) : ℝ :=
  let β := r / (2 + r)
  ptfm2Kappa1 r β / (Real.sqrt (ptfm2BarNr n β) * ptfm2Kappa2 r β + ptfm2Kappa1 r β)

theorem ptfm2Gamma_def (n : ℕ) (r : ℝ) :
    ptfm2Gamma n r =
      ptfm2Kappa1 r (r / (2 + r)) /
        (Real.sqrt (ptfm2BarNr n (r / (2 + r))) * ptfm2Kappa2 r (r / (2 + r)) +
          ptfm2Kappa1 r (r / (2 + r))) := rfl

/-- `ptfm2Gamma n r` is strictly positive whenever `0 < r < 1`. -/
theorem ptfm2Gamma_pos (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < ptfm2Gamma n r := by
  set β : ℝ := r / (2 + r)
  have h1β : 0 < 1 - β := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hκ1 : 0 < ptfm2Kappa1 r β :=
    Real.rpow_pos_of_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr h1β)) _
  have hκ2 : 0 < ptfm2Kappa2 r β := by
    rw [ptfm2Kappa2_def]
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))
  have hbar : 0 < Real.sqrt (ptfm2BarNr n β) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le (ptfm2HatNr_pos n β) (le_max_left _ _))
  rw [ptfm2Gamma_def]; positivity

/-- Explicit `Ω(1 / √(n + 1))` lower bound `(r ^ (1 / 3)) / (8 * √(n + 1)) ≤ ptfm2Gamma n r`
for `0 < r < 1`. -/
theorem rpow_div_le_ptfm2Gamma (n : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ (1 / 3 : ℝ) / (8 * Real.sqrt ((n : ℝ) + 1)) ≤ ptfm2Gamma n r := by
  set β : ℝ := r / (2 + r)
  have hβ0 : 0 ≤ β := div_nonneg hr0.le (by linarith)
  have hβ_lt : β < 1 / 3 := by dsimp [β]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h1β : 2 / 3 < 1 - β := by linarith
  have h1β_pos : 0 < 1 - β := by linarith
  have hκ1_ge : (5 / 8 : ℝ) * r ^ (1 / 3 : ℝ) ≤ ptfm2Kappa1 r β := by
    have hpow : ((5 / 8 : ℝ) * r ^ (1 / 3 : ℝ)) ^ 3 ≤ ptfm2Kappa1 r β ^ 3 := by
      have hs_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - β) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by linarith)
      rw [mul_pow, ptfm2Kappa1_def, cube_rpow_third hr0.le,
        cube_rpow_third (mul_nonneg (by positivity) (Real.sqrt_nonneg _))]; nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg (by positivity) _) hpow
  have hκ1_le : ptfm2Kappa1 r β ≤ 1 := by
    rw [ptfm2Kappa1_def]
    have hle1 : (r / 2) * Real.sqrt (1 - β) ≤ 1 := by
      have hs_le : Real.sqrt (1 - β) ≤ 1 :=
        (Real.sqrt_le_sqrt (by linarith)).trans_eq Real.sqrt_one
      nlinarith [Real.sqrt_nonneg (1 - β)]
    exact (Real.rpow_le_rpow (by positivity) hle1 (by norm_num)).trans_eq (Real.one_rpow _)
  have hκ2_le : ptfm2Kappa2 r β ≤ 7 / 6 := by
    rw [ptfm2Kappa2_def]
    have hle1 : r / (2 * (1 - β)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hrp : (r / (2 * (1 - β))) ^ (1 / 3 : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow (by positivity) hle1 (by norm_num)).trans_eq (Real.one_rpow _)
    linarith
  have hbar_le : Real.sqrt (ptfm2BarNr n β) ≤ 3 * Real.sqrt ((n : ℝ) + 1) := by
    rw [ptfm2BarNr_eq_acptfmNr n hβ0 (by linarith), acptfmNr_def]
    have hinv : (1 - β)⁻¹ ≤ 3 / 2 := by rw [inv_eq_one_div, div_le_iff₀ h1β_pos]; linarith
    have hn_div : (n : ℝ) / (1 - β) ≤ (3 / 2 : ℝ) * (n : ℝ) := by
      simpa only [div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg n)
    rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1_le_sqrt : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
    Real.le_sqrt_of_sq_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hden_le : Real.sqrt (ptfm2BarNr n β) * ptfm2Kappa2 r β + ptfm2Kappa1 r β ≤
      5 * Real.sqrt ((n : ℝ) + 1) := by
    have hm := mul_le_mul hbar_le hκ2_le
      (by rw [ptfm2Kappa2_def]; positivity) (by positivity)
    linarith
  have hden_pos : 0 < Real.sqrt (ptfm2BarNr n β) * ptfm2Kappa2 r β + ptfm2Kappa1 r β := by
    have : 0 < ptfm2Kappa1 r β :=
      lt_of_lt_of_le (by positivity [Real.rpow_pos_of_pos hr0 (1 / 3 : ℝ)]) hκ1_ge
    have : 0 ≤ Real.sqrt (ptfm2BarNr n β) * ptfm2Kappa2 r β :=
      mul_nonneg (Real.sqrt_nonneg _) (by rw [ptfm2Kappa2_def]; positivity)
    linarith
  rw [ptfm2Gamma_def]
  exact ((le_of_eq (by field_simp : r ^ (1 / 3 : ℝ) / (8 * Real.sqrt ((n : ℝ) + 1)) =
    ((5 / 8 : ℝ) * r ^ (1 / 3 : ℝ)) / (5 * Real.sqrt ((n : ℝ) + 1)))).trans
    (div_le_div_of_nonneg_left (by positivity [Real.rpow_pos_of_pos hr0 (1 / 3 : ℝ)])
      hden_pos hden_le)).trans (div_le_div_of_nonneg_right hκ1_ge hden_pos.le)

section GlobalDecay
variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ}
  {c x s dx1 ds1 dx2 ds2 : n → ℝ} {y dy1 dy2 : m → ℝ} {v0 α r : ℝ} {v : n → ℝ}
  (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
  (hutd1 : IsUTD A x s (acptfmPredRhs x s v) dx1 ds1 dy1)
  (hutd2 : IsUTD A x s (ptfm2SecondRhs v dx1 ds1) dx2 ds2 dy2)
  (hr0 : 0 < r) (hr1 : r < 1) (hδ : proxDelta x s v0 v ≤ r / (2 + r))
  (hα : α ∈ Set.Ioo (0 : ℝ) 1)
  (hfeas' : IsFeasibleTargetPair A b c (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
    (y + α • dy1 + α ^ 2 • dy2) ((1 - α) * v0) ((1 - α) • v))
  (hpsi : funcProxPsi (x + α • dx1 + α ^ 2 • dx2) (s + α • ds1 + α ^ 2 • ds2)
    ((1 - α) * v0) ((1 - α) • v) = Conic.nesterovOmegaStar r)
include hfeas hutd1 hutd2 hr0 hr1 hδ hα hfeas' hpsi

/-- Quartic step-size inequality `\label{eq-Step2}` for `PTFM2` in universal ratio form. -/
theorem ptfm2_step2_ineq :
    let β := r / (2 + r)
    let X := Real.sqrt (ptfm2BarNr (Fintype.card n) β) * α * (v0 / (v0 - v ⬝ᵥ v)) / (1 - α)
    r / 2 ≤ (1 / Real.sqrt (1 - β)) * X ^ 3 + (1 / (2 * (1 - β))) * X ^ 4 := by
  intro β X
  have hβ0 : 0 ≤ β := div_nonneg hr0.le (by linarith)
  have hβ1 : β < 1 / 3 := by dsimp [β]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h1β : 0 < 1 - β := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have h1α_le1 : 1 - α ≤ 1 := by linarith [hα.1]
  have hρ := targetRho_pos hfeas.isParabolicTarget
  have hu_pos : 0 < v0 / (v0 - v ⬝ᵥ v) :=
    lt_of_lt_of_le zero_lt_one (ratio_factor_ge_one hfeas.isParabolicTarget)
  have hhalf := ptfm2_half_r_le hfeas hutd1 hutd2 hr0 hr1 hδ hα hfeas' hpsi
  have hg1 := ptfm2_vecNorm_g1_le hfeas hutd1 hutd2 hβ0 hβ1 hδ
  have hg2 := ptfm2_vecNorm_g2_le hfeas hutd1 hutd2 hβ0 hβ1 hδ
  let B := Real.sqrt (ptfm2BarNr (Fintype.card n) β)
  have hhat_le : ptfm2HatNr (Fintype.card n) β ≤ B ^ 2 := by
    dsimp only [B]
    rw [ptfm2BarNr_def, Real.sq_sqrt (le_trans (ptfm2HatNr_pos _ β).le (le_max_left _ _))]
    exact le_max_left _ _
  have hac_le : Real.sqrt (acptfmNr (Fintype.card n) β) ≤ B := by
    dsimp only [B]; rw [ptfm2BarNr_def]; exact Real.sqrt_le_sqrt (le_max_right _ _)
  have hc1_le :
      ptfm2HatNr (Fintype.card n) β * Real.sqrt (acptfmNr (Fintype.card n) β) ≤ B ^ 3 := by
    calc ptfm2HatNr (Fintype.card n) β * Real.sqrt (acptfmNr (Fintype.card n) β)
        ≤ B ^ 2 * B := mul_le_mul hhat_le hac_le (Real.sqrt_nonneg _) (sq_nonneg B)
      _ = B ^ 3 := by ring
  have hc2_le : ptfm2HatNrSq (Fintype.card n) β ≤ B ^ 4 := by
    have hsq : ptfm2HatNrSq (Fintype.card n) β = ptfm2HatNr (Fintype.card n) β ^ 2 :=
      (Real.sq_sqrt (ptfm2HatNrSq_pos _ β).le).symm
    rw [hsq, show B ^ 4 = (B ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (ptfm2HatNr_pos _ β).le hhat_le 2
  have hfac_nn : 0 ≤ α ^ 3 / ((1 - α) * targetRho v0 v) :=
    div_nonneg (pow_nonneg hα.1.le 3) (mul_pos h1α hρ).le
  have ht1 : α ^ 3 / ((1 - α) * targetRho v0 v) * vecNorm (ptfm2G1 dx1 ds1 dx2 ds2) ≤
      (1 / Real.sqrt (1 - β)) * X ^ 3 := by
    have hg1' : vecNorm (ptfm2G1 dx1 ds1 dx2 ds2) ≤
        (B ^ 3 / Real.sqrt (1 - β)) * (v0 / (v0 - v ⬝ᵥ v)) ^ 3 * targetRho v0 v :=
      hg1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hc1_le (Real.sqrt_nonneg _)) (pow_nonneg hu_pos.le 3)) hρ.le)
    have hm := mul_le_mul_of_nonneg_left hg1' hfac_nn
    have hpow_1α : (1 - α) ^ 3 ≤ 1 - α := pow_le_of_le_one h1α.le h1α_le1 (by norm_num)
    refine hm.trans ?_; dsimp only [X, B]
    have hs1β : Real.sqrt (1 - β) ≠ 0 := (Real.sqrt_pos.mpr h1β).ne'
    have hrew1 : α ^ 3 / ((1 - α) * targetRho v0 v) *
        (B ^ 3 / Real.sqrt (1 - β) * (v0 / (v0 - v ⬝ᵥ v)) ^ 3 * targetRho v0 v) =
        ((B * α * (v0 / (v0 - v ⬝ᵥ v))) ^ 3 / Real.sqrt (1 - β)) / (1 - α) := by
      field_simp [h1α.ne', hρ.ne', hs1β]
    have hrew2 : 1 / Real.sqrt (1 - β) * (B * α * (v0 / (v0 - v ⬝ᵥ v)) / (1 - α)) ^ 3 =
        ((B * α * (v0 / (v0 - v ⬝ᵥ v))) ^ 3 / Real.sqrt (1 - β)) / (1 - α) ^ 3 := by
      field_simp [h1α.ne', hs1β]
    have hα0 : 0 < α := hα.1
    rw [hrew1, hrew2]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos h1α 3) hpow_1α
  have ht2 : α ^ 3 / ((1 - α) * targetRho v0 v) * (α * vecNorm (ptfm2G2 dx2 ds2)) ≤
      (1 / (2 * (1 - β))) * X ^ 4 := by
    have hg2' : vecNorm (ptfm2G2 dx2 ds2) ≤
        (B ^ 4 / (2 * (1 - β))) * (v0 / (v0 - v ⬝ᵥ v)) ^ 4 * targetRho v0 v :=
      hg2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hc2_le (by positivity)) (pow_nonneg hu_pos.le 4)) hρ.le)
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg2' hα.1.le) hfac_nn
    have hpow_1α : (1 - α) ^ 4 ≤ 1 - α := pow_le_of_le_one h1α.le h1α_le1 (by norm_num)
    refine hm.trans ?_; dsimp only [X, B]
    have hrew1 : α ^ 3 / ((1 - α) * targetRho v0 v) *
        (α * (B ^ 4 / (2 * (1 - β)) * (v0 / (v0 - v ⬝ᵥ v)) ^ 4 * targetRho v0 v)) =
        ((B * α * (v0 / (v0 - v ⬝ᵥ v))) ^ 4 / (2 * (1 - β))) / (1 - α) := by
      field_simp [h1α.ne', hρ.ne', h1β.ne']
    have hrew2 : 1 / (2 * (1 - β)) * (B * α * (v0 / (v0 - v ⬝ᵥ v)) / (1 - α)) ^ 4 =
        ((B * α * (v0 / (v0 - v ⬝ᵥ v))) ^ 4 / (2 * (1 - β))) / (1 - α) ^ 4 := by
      field_simp [h1α.ne', h1β.ne']
    rw [hrew1, hrew2]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos h1α 4) hpow_1α
  linarith

/-- Global target potential decay for `PTFM2` with
`γ₂ = ptfm2Gamma (card n) r`. -/
theorem ptfm2_global_decay :
    targetMuStar ((1 - α) * v0) ((1 - α) • v) ≤
      targetMuStar v0 v / (1 + ptfm2Gamma (Fintype.card n) r) := by
  let β := r / (2 + r); let u := v0 / (v0 - v ⬝ᵥ v)
  let B := Real.sqrt (ptfm2BarNr (Fintype.card n) β)
  let X := B * α * u / (1 - α)
  let s := Real.sqrt (1 - β); let rHat := r / (16 * (1 - β)); let τ := X / (2 * s)
  have h1β : 0 < 1 - β := sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1β
  have hs_sq : s ^ 2 = 1 - β := Real.sq_sqrt h1β.le
  have hrHat_pos : 0 < rHat := by positivity
  have hu_ge1 : 1 ≤ u := ratio_factor_ge_one hfeas.isParabolicTarget
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
  have hB_pos : 0 < B := by
    dsimp only [B]; rw [ptfm2BarNr_def]
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le (ptfm2HatNr_pos _ β) (le_max_left _ _))
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hX_pos : 0 < X := div_pos (mul_pos (mul_pos hB_pos hα.1) hu_pos) h1α
  have hτ_pos : 0 < τ := div_pos hX_pos (mul_pos (by norm_num) hs_pos)
  have hstep2 := ptfm2_step2_ineq hfeas hutd1 hutd2 hr0 hr1 hδ hα hfeas' hpsi
  change r / 2 ≤ (1 / s) * X ^ 3 + (1 / (2 * (1 - β))) * X ^ 4 at hstep2
  have hquartic : rHat ≤ τ ^ 3 + τ ^ 4 := by
    have hm := mul_le_mul_of_nonneg_left hstep2 (by positivity : 0 ≤ 1 / (8 * (1 - β)))
    refine ((le_of_eq (by dsimp [rHat]; field_simp [h1β.ne']; ring)).trans hm).trans_eq ?_
    have h1 : 1 / (8 * (1 - β)) * (1 / s * X ^ 3) = τ ^ 3 := by
      dsimp only [τ]; field_simp [h1β.ne', hs_pos.ne']; rw [hs_sq]; ring
    have h2 : 1 / (8 * (1 - β)) * (1 / (2 * (1 - β)) * X ^ 4) = τ ^ 4 := by
      dsimp only [τ]; field_simp [h1β.ne', hs_pos.ne']
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]; ring
    rw [mul_add, h1, h2]
  have hroot := rpow_third_div_le_of_add_pow hrHat_pos hτ_pos hquartic
  have hk1_eq : 2 * s * rHat ^ (1 / 3 : ℝ) = ptfm2Kappa1 r β := by
    have hpow : (2 * s * rHat ^ (1 / 3 : ℝ)) ^ 3 = ptfm2Kappa1 r β ^ 3 := by
      rw [mul_pow, mul_pow, ptfm2Kappa1_def, cube_rpow_third hrHat_pos.le,
        cube_rpow_third (mul_nonneg (by positivity) (Real.sqrt_nonneg _)),
        show s ^ 3 = s ^ 2 * s by ring, hs_sq]; dsimp [rHat]; change _ = (r / 2) * s
      field_simp [h1β.ne']; ring
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg (by positivity) _) hpow.le)
      (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow.ge)
  have hk2_eq : 1 + (1 / 3 : ℝ) * rHat ^ (1 / 3 : ℝ) = ptfm2Kappa2 r β := by
    rw [ptfm2Kappa2_def]; congr 1
    have hpow : ((1 / 3 : ℝ) * rHat ^ (1 / 3 : ℝ)) ^ 3 =
        ((1 / 6 : ℝ) * (r / (2 * (1 - β))) ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [mul_pow, mul_pow, cube_rpow_third hrHat_pos.le, cube_rpow_third (by positivity)]
      dsimp [rHat]; field_simp [h1β.ne']; ring
    exact le_antisymm (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow.le)
      (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow.ge)
  have hκ2_pos : 0 < ptfm2Kappa2 r β := by rw [← hk2_eq]; positivity
  have hκ1_pos : 0 < ptfm2Kappa1 r β := by rw [← hk1_eq]; positivity
  have hratio_ge : ptfm2Kappa1 r β / (B * ptfm2Kappa2 r β * u) ≤ α / (1 - α) := by
    have hm := mul_le_mul_of_nonneg_left hroot (mul_pos (by norm_num : (0 : ℝ) < 2) hs_pos).le
    rw [show (2 * s) * (rHat ^ (1 / 3 : ℝ) / (1 + (1 / 3 : ℝ) * rHat ^ (1 / 3 : ℝ))) =
        (2 * s * rHat ^ (1 / 3 : ℝ)) / (1 + (1 / 3 : ℝ) * rHat ^ (1 / 3 : ℝ)) by ring,
      hk1_eq, hk2_eq, show (2 * s) * τ = B * u * (α / (1 - α)) by
        dsimp [τ, X]; field_simp [hs_pos.ne', h1α.ne']] at hm
    rw [div_le_iff₀ (mul_pos (mul_pos hB_pos hκ2_pos) hu_pos),
      show α / (1 - α) * (B * ptfm2Kappa2 r β * u) = (B * u * (α / (1 - α))) * ptfm2Kappa2 r β by
        ring]
    exact (div_le_iff₀ hκ2_pos).mp hm
  have hα_ge : ptfm2Gamma (Fintype.card n) r / u ≤ α := by
    have hclear := (div_le_div_iff₀ (mul_pos (mul_pos hB_pos hκ2_pos) hu_pos) h1α).mp hratio_ge
    have hden_le : B * ptfm2Kappa2 r β * u + ptfm2Kappa1 r β ≤
        (B * ptfm2Kappa2 r β + ptfm2Kappa1 r β) * u := by nlinarith
    rw [ptfm2Gamma_def, div_div]; dsimp only [β, B] at hclear hden_le ⊢
    rw [div_le_iff₀ (mul_pos (by positivity) hu_pos)]
    linarith [mul_le_mul_of_nonneg_left hden_le hα.1.le]
  have hv0_pos := pos_of_isParabolicTarget hfeas.isParabolicTarget
  have hsub := sub_pos.mpr hfeas.isParabolicTarget
  rw [show ptfm2Gamma (Fintype.card n) r / u =
    ptfm2Gamma (Fintype.card n) r * (v0 - v ⬝ᵥ v) / v0 by
      dsimp [u]; field_simp [hv0_pos.ne', hsub.ne'], div_le_iff₀ hv0_pos] at hα_ge
  exact targetMuStar_greedy_decay (ptfm2Gamma_pos (Fintype.card n) hr0 hr1).le hα.1.le hα.2
    hfeas.isParabolicTarget hα_ge

end GlobalDecay

end PTFM2Global

/-! ### 5. PTFM2 Step, Sequence Trajectory, and Cubic Local-Convergence Wiring -/

section PTFM2Steps
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Single iteration of `PTFM2` at constant acceptance level
`β = r / (2 + r)`. -/
def IsPTFM2Step (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r : ℝ)
    (x s : n → ℝ) (y : m → ℝ) (v0 : ℝ) (v x' s' : n → ℝ) (y' : m → ℝ) (v0' : ℝ) (v' : n → ℝ) :
    Prop :=
  IsFeasibleTargetPair A b c x s y v0 v ∧
  ((proxDelta x s v0 v ≤ r / (2 + r) ∧
      ∃ (α : ℝ) (dx1 ds1 dx2 ds2 : n → ℝ) (dy1 dy2 : m → ℝ),
        α ∈ Set.Ioo (0 : ℝ) 1 ∧
        IsUTD A x s (acptfmPredRhs x s v) dx1 ds1 dy1 ∧
        IsUTD A x s (ptfm2SecondRhs v dx1 ds1) dx2 ds2 dy2 ∧
        x' = x + α • dx1 + α ^ 2 • dx2 ∧ s' = s + α • ds1 + α ^ 2 • ds2 ∧
        y' = y + α • dy1 + α ^ 2 • dy2 ∧ v0' = (1 - α) * v0 ∧ v' = (1 - α) • v ∧
        IsFeasibleTargetPair A b c x' s' y' v0' v' ∧
        (funcProxPsi x' s' v0' v' = Conic.nesterovOmegaStar r ∨
          ((∀ t ∈ Set.Ico (0 : ℝ) 1,
              IsFeasibleTargetPair A b c (x + t • dx1 + t ^ 2 • dx2)
                (s + t • ds1 + t ^ 2 • ds2) (y + t • dy1 + t ^ 2 • dy2)
                ((1 - t) * v0) ((1 - t) • v) ∧
              funcProxPsi (x + t • dx1 + t ^ 2 • dx2) (s + t • ds1 + t ^ 2 • ds2)
                ((1 - t) * v0) ((1 - t) • v) < Conic.nesterovOmegaStar r) ∧
            targetMuStar v0' v' ≤ targetMuStar v0 v / (1 + ptfm2Gamma (Fintype.card n) r)))) ∨
    (r / (2 + r) < proxDelta x s v0 v ∧ v0' = v0 ∧ v' = v ∧
      ∃ (α : ℝ) (dx ds : n → ℝ) (dy : m → ℝ),
        0 < α ∧ IsUTD A x s (correctorRhs x s v0 v) dx ds dy ∧
        x' = x + α • dx ∧ s' = s + α • ds ∧ y' = y + α • dy ∧
        IsFeasibleTargetPair A b c x' s' y' v0 v ∧
        funcProxPsi x' s' v0 v ≤ funcProxPsi x s v0 v -
          Conic.nesterovOmega ((r / (2 + r)) / Real.sqrt (1 + cPlus r / cMinus r))))

theorem isPTFM2Step_def (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r : ℝ)
    (x s : n → ℝ) (y : m → ℝ) (v0 : ℝ) (v x' s' : n → ℝ) (y' : m → ℝ) (v0' : ℝ) (v' : n → ℝ) :
    IsPTFM2Step A b c r x s y v0 v x' s' y' v0' v' =
      (IsFeasibleTargetPair A b c x s y v0 v ∧
      ((proxDelta x s v0 v ≤ r / (2 + r) ∧
          ∃ (α : ℝ) (dx1 ds1 dx2 ds2 : n → ℝ) (dy1 dy2 : m → ℝ),
            α ∈ Set.Ioo (0 : ℝ) 1 ∧
            IsUTD A x s (acptfmPredRhs x s v) dx1 ds1 dy1 ∧
            IsUTD A x s (ptfm2SecondRhs v dx1 ds1) dx2 ds2 dy2 ∧
            x' = x + α • dx1 + α ^ 2 • dx2 ∧ s' = s + α • ds1 + α ^ 2 • ds2 ∧
            y' = y + α • dy1 + α ^ 2 • dy2 ∧ v0' = (1 - α) * v0 ∧ v' = (1 - α) • v ∧
            IsFeasibleTargetPair A b c x' s' y' v0' v' ∧
            (funcProxPsi x' s' v0' v' = Conic.nesterovOmegaStar r ∨
              ((∀ t ∈ Set.Ico (0 : ℝ) 1,
                  IsFeasibleTargetPair A b c (x + t • dx1 + t ^ 2 • dx2)
                    (s + t • ds1 + t ^ 2 • ds2) (y + t • dy1 + t ^ 2 • dy2)
                    ((1 - t) * v0) ((1 - t) • v) ∧
                  funcProxPsi (x + t • dx1 + t ^ 2 • dx2) (s + t • ds1 + t ^ 2 • ds2)
                    ((1 - t) * v0) ((1 - t) • v) < Conic.nesterovOmegaStar r) ∧
                targetMuStar v0' v' ≤ targetMuStar v0 v / (1 + ptfm2Gamma (Fintype.card n) r)))) ∨
        (r / (2 + r) < proxDelta x s v0 v ∧ v0' = v0 ∧ v' = v ∧
          ∃ (α : ℝ) (dx ds : n → ℝ) (dy : m → ℝ),
            0 < α ∧ IsUTD A x s (correctorRhs x s v0 v) dx ds dy ∧
            x' = x + α • dx ∧ s' = s + α • ds ∧ y' = y + α • dy ∧
            IsFeasibleTargetPair A b c x' s' y' v0 v ∧
            funcProxPsi x' s' v0 v ≤ funcProxPsi x s v0 v -
              Conic.nesterovOmega ((r / (2 + r)) / Real.sqrt (1 + cPlus r / cMinus r))))) := rfl

/-- Sequence predicate for a `PTFM2` execution initialized via `(initV0, initV)`. -/
def IsPTFM2Seq [Nonempty n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r : ℝ)
    (xSeq sSeq : ℕ → n → ℝ) (ySeq : ℕ → m → ℝ) (v0Seq : ℕ → ℝ) (vSeq : ℕ → n → ℝ) : Prop :=
  IsStrictPrimalDualFeasible A b c (xSeq 0) (sSeq 0) (ySeq 0) ∧
  v0Seq 0 = initV0 (xSeq 0) (sSeq 0) ∧ vSeq 0 = initV (xSeq 0) (sSeq 0) ∧
  ∀ k, IsPTFM2Step A b c r (xSeq k) (sSeq k) (ySeq k) (v0Seq k) (vSeq k)
    (xSeq (k + 1)) (sSeq (k + 1)) (ySeq (k + 1)) (v0Seq (k + 1)) (vSeq (k + 1))

theorem isPTFM2Seq_def [Nonempty n] (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ) (r : ℝ)
    (xSeq sSeq : ℕ → n → ℝ) (ySeq : ℕ → m → ℝ) (v0Seq : ℕ → ℝ) (vSeq : ℕ → n → ℝ) :
    IsPTFM2Seq A b c r xSeq sSeq ySeq v0Seq vSeq =
      (IsStrictPrimalDualFeasible A b c (xSeq 0) (sSeq 0) (ySeq 0) ∧
      v0Seq 0 = initV0 (xSeq 0) (sSeq 0) ∧ vSeq 0 = initV (xSeq 0) (sSeq 0) ∧
      ∀ k, IsPTFM2Step A b c r (xSeq k) (sSeq k) (ySeq k) (v0Seq k) (vSeq k)
        (xSeq (k + 1)) (sSeq (k + 1)) (ySeq (k + 1)) (v0Seq (k + 1)) (vSeq (k + 1))) := rfl

/-- Every `IsPTFM2Step` preserves `funcProxPsi ≤ Conic.nesterovOmegaStar r` and `targetMuStar`
monotonicity. -/
theorem IsPTFM2Step.potential_invariant {A : Matrix m n ℝ} {b : m → ℝ} {c x s x' s' : n → ℝ}
    {y y' : m → ℝ} {v0 v0' r : ℝ} {v v' : n → ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hstep : IsPTFM2Step A b c r x s y v0 v x' s' y' v0' v')
    (hpsi : funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar r) :
    IsFeasibleTargetPair A b c x' s' y' v0' v' ∧
      funcProxPsi x' s' v0' v' ≤ Conic.nesterovOmegaStar r ∧
      targetMuStar v0' v' ≤ targetMuStar v0 v := by
  rcases hstep with ⟨hfeas, hpred | hcorr⟩
  · rcases hpred with ⟨hδ, α, dx1, ds1, dx2, ds2, dy1, dy2, hα, hutd1, hutd2, rfl, rfl, rfl,
      rfl, rfl, hfeas', hbr⟩
    have hγ : 1 ≤ 1 + ptfm2Gamma (Fintype.card n) r :=
      by linarith [ptfm2Gamma_pos (Fintype.card n) hr0 hr1]
    rcases hbr with hhit | ⟨hall, hdec⟩
    · exact ⟨hfeas', hhit.le,
        (ptfm2_global_decay hfeas hutd1 hutd2 hr0 hr1 hδ hα hfeas' hhit).trans
          (div_le_self (targetMuStar_pos hfeas.isParabolicTarget).le hγ)⟩
    · exact ⟨hfeas', (hall α ⟨hα.1.le, hα.2⟩).2.le,
        hdec.trans (div_le_self (targetMuStar_pos hfeas.isParabolicTarget).le hγ)⟩
  · rcases hcorr with ⟨_, rfl, rfl, _, _, _, _, _, _, rfl, rfl, rfl, hfeas', hdec⟩
    have hω := Conic.nesterovOmega_pos (div_pos (div_pos hr0 (by linarith : 0 < 2 + r))
      (Real.sqrt_pos.mpr (by positivity [cPlus_pos hr1, cMinus_pos r] :
        0 < 1 + cPlus r / cMinus r)))
    exact ⟨hfeas', by linarith, le_rfl⟩

/-- Existence of a valid `PTFM2` step whenever `A` has full row rank and `r ∈ (0, 1)`. -/
theorem exists_ptfm2Step {A : Matrix m n ℝ} {b : m → ℝ} {c x s : n → ℝ} {y : m → ℝ} {v0 r : ℝ}
    {v : n → ℝ} (hA : A.HasFullRowRank) (hfeas : IsFeasibleTargetPair A b c x s y v0 v)
    (hr0 : 0 < r) (hr1 : r < 1) (hψ : funcProxPsi x s v0 v ≤ Conic.nesterovOmegaStar r) :
    ∃ x' s' y' v0' v', IsPTFM2Step A b c r x s y v0 v x' s' y' v0' v' := by
  let hsx := hfeas.isStrictPrimalDualFeasible
  by_cases hδ : proxDelta x s v0 v ≤ r / (2 + r)
  · obtain ⟨⟨dx1, ds1, dy1⟩, hutd1, _⟩ := existsUnique_isUTD hA
      (fun j ↦ ⟨hsx.x_pos j, hsx.s_pos j⟩) (acptfmPredRhs x s v)
    obtain ⟨⟨dx2, ds2, dy2⟩, hutd2, _⟩ := existsUnique_isUTD hA
      (fun j ↦ ⟨hsx.x_pos j, hsx.s_pos j⟩) (ptfm2SecondRhs v dx1 ds1)
    let xC : ℝ → n → ℝ := fun t ↦ x + t • dx1 + t ^ 2 • dx2
    let sC : ℝ → n → ℝ := fun t ↦ s + t • ds1 + t ^ 2 • ds2
    let yC : ℝ → m → ℝ := fun t ↦ y + t • dy1 + t ^ 2 • dy2
    have haff : ∀ t ∈ Set.Ico (0 : ℝ) 1, A *ᵥ xC t = b ∧ sC t + Aᵀ *ᵥ yC t = c := fun t _ ↦
      utd2_affine_eq hsx hutd1 hutd2 t
    have hfeas0 : IsFeasibleTargetPair A b c (xC 0) (sC 0) (yC 0) v0 v := by
      simpa [xC, sC, yC] using hfeas
    have hpsi0 : funcProxPsi (xC 0) (sC 0) v0 v < Conic.nesterovOmegaStar r := by
      simpa [xC, sC] using funcProxPsi_lt_of_proxDelta_le hfeas.residualVec_pos hr0 hr1 hδ
    obtain ⟨α, hα, hfeas', hhit⟩ | hall := exists_predictorStep_on_ray (by fun_prop) (by fun_prop)
      haff hfeas0 hr0 hr1 hpsi0
    · exact ⟨xC α, sC α, yC α, (1 - α) * v0, (1 - α) • v, hfeas, Or.inl ⟨hδ, α, dx1, ds1, dx2,
        ds2, dy1, dy2, hα, hutd1, hutd2, rfl, rfl, rfl, rfl, rfl, hfeas', Or.inl hhit⟩⟩
    · let γ := ptfm2Gamma (Fintype.card n) r
      have hγ : 0 < γ := ptfm2Gamma_pos (Fintype.card n) hr0 hr1
      let α : ℝ := 1 - 1 / (2 * (1 + γ))
      have hα_pos : 0 < α := by dsimp [α]; rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hα_lt : α < 1 := by dsimp [α]; linarith [show (0 : ℝ) < 1 / (2 * (1 + γ)) by positivity]
      have h1α_le : 1 - α ≤ 1 / (1 + γ) := by
        dsimp [α]; rw [show 1 - (1 - 1 / (2 * (1 + γ))) = 1 / (2 * (1 + γ)) by ring]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      exact ⟨xC α, sC α, yC α, (1 - α) * v0, (1 - α) • v, hfeas, Or.inl ⟨hδ, α, dx1, ds1, dx2,
        ds2, dy1, dy2, ⟨hα_pos, hα_lt⟩, hutd1, hutd2, rfl, rfl, rfl, rfl, rfl,
        (hall α ⟨hα_pos.le, hα_lt⟩).1, Or.inr ⟨hall, targetMuStar_greedy_decay_of_one_sub_le hγ.le
          hα_pos.le hα_lt hfeas.isParabolicTarget h1α_le⟩⟩⟩
  · push Not at hδ; obtain ⟨α, dx, ds, dy, hα, hutd, hfeas', hdec⟩ :=
      exists_correctorStep hA hfeas hr1 hψ (div_pos hr0 (by linarith)) hδ
    exact ⟨x + α • dx, s + α • ds, y + α • dy, v0, v, hfeas, Or.inr ⟨hδ, rfl, rfl, α, dx, ds, dy,
      hα, hutd, rfl, rfl, rfl, hfeas', hdec⟩⟩

/-- Inductive invariants along any `IsPTFM2Seq` trajectory for `r ∈ (0, 1)`. -/
theorem IsPTFM2Seq.invariants [Nonempty n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ} {r : ℝ}
    {xSeq sSeq : ℕ → n → ℝ} {ySeq : ℕ → m → ℝ} {v0Seq : ℕ → ℝ} {vSeq : ℕ → n → ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hseq : IsPTFM2Seq A b c r xSeq sSeq ySeq v0Seq vSeq) (k : ℕ) :
    IsFeasibleTargetPair A b c (xSeq k) (sSeq k) (ySeq k) (v0Seq k) (vSeq k) ∧
      funcProxPsi (xSeq k) (sSeq k) (v0Seq k) (vSeq k) ≤ Conic.nesterovOmegaStar r ∧
      targetMuStar (v0Seq k) (vSeq k) ≤ targetMuStar (v0Seq 0) (vSeq 0) := by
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
theorem IsPTFM2Seq.exists_tau_and_lt [Nonempty n] {A : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    {r : ℝ} {xSeq sSeq : ℕ → n → ℝ} {ySeq : ℕ → m → ℝ} {v0Seq : ℕ → ℝ} {vSeq : ℕ → n → ℝ}
    (hr0 : 0 < r) (hseq : IsPTFM2Seq A b c r xSeq sSeq ySeq v0Seq vSeq) :
    (∀ k, ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ v0Seq k = τ * v0Seq 0 ∧ vSeq k = τ • vSeq 0) ∧
      (∀ k, 1 ≤ k → v0Seq k < v0Seq 0) := by
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
  · induction k with
    | zero => exact ⟨1, zero_lt_one, le_rfl, (one_mul _).symm, (one_smul _ _).symm⟩
    | succ k ih =>
      obtain ⟨τ, hτ0, hτ1, hv0k, hvk⟩ := ih; rcases hseq.2.2.2 k with ⟨_, hpred | hcorr⟩
      · rcases hpred with ⟨_, α, _, _, _, _, _, _, hα, _, _, _, _, _, hv0', hv', _, _⟩
        exact ⟨(1 - α) * τ, mul_pos (sub_pos.mpr hα.2) hτ0, by nlinarith [hα.1],
          by rw [hv0', hv0k, mul_assoc], by rw [hv', hvk, smul_smul]⟩
      · exact ⟨τ, hτ0, hτ1, hcorr.2.1.trans hv0k, hcorr.2.2.1.trans hvk⟩
  · induction k with
    | zero => omega
    | succ k ih =>
      rcases hseq.2.2.2 k with ⟨hfk, hpred | hcorr⟩
      · rcases hpred with ⟨_, α, _, _, _, _, _, _, hα, _, _, _, _, _, hv0', _, _, _⟩
        have hpos := pos_of_isParabolicTarget hfk.isParabolicTarget
        have hlt : v0Seq (k + 1) < v0Seq k := by rw [hv0']; nlinarith [hα.1]
        exact match k with | 0 => hlt | _ + 1 => hlt.trans (ih (by omega))
      · rcases k with _ | k
        · have hβ := hcorr.1; rw [hseq.2.1, hseq.2.2.1, proxDelta_init] at hβ
          linarith [div_pos hr0 (by linarith : (0 : ℝ) < 2 + r)]
        · exact hcorr.2.1.trans_lt (ih (by omega))

end PTFM2Steps

/-- Trajectory-level local cubic convergence of `IsPTFM2Seq` at any boundary-hit predictor step
`nStep ≥ 1` inside `4 * basisKappaOp A * v0Seq 0 ≤ piStar xStar sStar`. -/
theorem IsPTFM2Seq.local_cubic_decay {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m]
    [DecidableEq k] [Nonempty m] [Nonempty k] {A : Matrix m (m ⊕ k) ℝ} {b : m → ℝ}
    {c xStar sStar : m ⊕ k → ℝ} {yStar : m → ℝ} {r : ℝ} {xSeq sSeq : ℕ → m ⊕ k → ℝ}
    {ySeq : ℕ → m → ℝ} {v0Seq : ℕ → ℝ} {vSeq : ℕ → m ⊕ k → ℝ} {nStep : ℕ}
    (hopt : IsNonDegenerateOpt A b c xStar sStar yStar)
    (hseq : IsPTFM2Seq A b c r xSeq sSeq ySeq v0Seq vSeq)
    (hnbhd : 4 * basisKappaOp A * v0Seq 0 ≤ piStar xStar sStar)
    (hr0 : 0 < r) (hr1 : r < 1) (hn : 1 ≤ nStep)
    (hδ : proxDelta (xSeq nStep) (sSeq nStep) (v0Seq nStep) (vSeq nStep) ≤ r / (2 + r))
    (hpsi : funcProxPsi (xSeq (nStep + 1)) (sSeq (nStep + 1)) (v0Seq (nStep + 1))
      (vSeq (nStep + 1)) = Conic.nesterovOmegaStar r) :
    v0Seq (nStep + 1) ≤
      5 * ((Fintype.card (m ⊕ k) : ℝ) + 1) * (1 + basisKappaOp A ^ 2) * ptfm2C3 r /
        (piStar xStar sStar * r * (v0Seq 0 - v0Seq nStep)) * v0Seq nStep ^ 3 := by
  obtain ⟨htau, hlt_all⟩ := hseq.exists_tau_and_lt hr0
  obtain ⟨τ, hτ0, hτ1, hv0_eq, hv_eq⟩ := htau nStep
  have hw0 : IsParabolicTarget (v0Seq 0) (vSeq 0) :=
    hseq.2.1 ▸ hseq.2.2.1 ▸ (isFeasibleTargetPair_init hseq.1).isParabolicTarget
  rcases hseq.2.2.2 nStep with ⟨hfeas, hpred | hcorr⟩
  · rcases hpred with ⟨_, α, dx1, ds1, dx2, ds2, dy1, dy2, hα, hutd1, hutd2, hx', hs', hy',
      hv0', hv', hfeas', _⟩
    rw [hx', hs', hy', hv0', hv'] at hfeas'; rw [hx', hs', hv0', hv'] at hpsi; rw [hv0']
    exact ptfm2_local_cubic_decay hopt hw0 hfeas hutd1 hutd2 hnbhd hv0_eq hv_eq hτ0 hτ1 hδ hr0
      hr1 hα hfeas' hpsi (hlt_all nStep hn)
  · linarith [hcorr.1]


end Papers.arxiv_2412_14934
