module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v2), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.RelativeSizeLinear

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Exact Relative-Size Counterexamples for Theorem 10

Genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin 1)` for the Theorem 10 discrepancies
in `UN.tex`
(`arXiv:2405.18926v2`), enforcing exact `D = levelSetDiam f x₀`, `V = bregmanMax f x₀`, and
`D_s = relativeSize f x₀ s` (resp. `D_q = relativeSize f x₀ q`) on a single smooth strictly convex
1D objective with `linrateThreshold 2 V D D_2 < f x₀ - f x_star`:

- `exists_counterexample_theorem_eight_eps_gt_fm_star`: refutes omitting `ε ≤ f_m^*` in
  Theorem 10 (`UN.tex`, lines 1351–1358).
- `exists_counterexample_theorem_eight_inverted_bracket`: isolates the inverted
  `(s / (s - 1)) ^ (s - 1)` bracket factor in Theorem 10 (`UN.tex`, lines 1355–1358) under
  repaired `γ⁻¹` and `ε ≤ linrateThreshold s V D D_s`.
- `exists_counterexample_theorem_eight_limit_missing_stage_one`: refutes dropping Stage 1's
  `+ (q - 1)` term in the `s = q` limit of Theorem 10 (`UN.tex`, line 1363).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Smooth strictly convex 1D witness for Theorem 10 counterexamples -/

section TheoremEightWitness

private noncomputable def t8E0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private lemma t8E0_norm : ‖t8E0‖ = 1 := by simp [t8E0]

private lemma t8E0_apply : t8E0 0 = 1 := by simp [t8E0]

private lemma fin1_eq_smul_t8E0 (v : EuclideanSpace ℝ (Fin 1)) : v = (v 0) • t8E0 := by
  ext i; rw [Fin.fin_one_eq_zero i]; simp [t8E0]

private lemma inner_t8E0_right (v : EuclideanSpace ℝ (Fin 1)) : ⟪v, t8E0⟫_ℝ = v 0 := by
  conv_lhs => rw [fin1_eq_smul_t8E0 v]
  rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, t8E0_norm]; ring

private lemma inner_t8E0_left (v : EuclideanSpace ℝ (Fin 1)) : ⟪t8E0, v⟫_ℝ = v 0 := by
  rw [real_inner_comm, inner_t8E0_right]

private noncomputable def t8Alpha : ℝ := (2 : ℝ) ^ (-14 : ℤ)
private noncomputable def t8A : ℝ := (2 : ℝ) ^ (-18 : ℤ)
private noncomputable def t8Eta : ℝ := (2 : ℝ) ^ (-38 : ℤ)
private noncomputable def t8HMax : ℝ := ((2 : ℝ) ^ 10 + 1) ^ 2
private noncomputable def t8Gamma : ℝ := t8Alpha / t8HMax

private noncomputable def t8R1 (t : ℝ) : ℝ := Real.sqrt (1 + t ^ 2)
private noncomputable def t8REta (t : ℝ) : ℝ := Real.sqrt (t8Eta ^ 2 + t ^ 2)

private noncomputable def t8Phi (t : ℝ) : ℝ :=
  ((1 + t8Alpha) / 2) * t ^ 2 - (t8R1 t - 1) + t8A * (t8REta t - t8Eta)

private noncomputable def t8Phi' (t : ℝ) : ℝ :=
  (1 + t8Alpha) * t - t / t8R1 t + t8A * t / t8REta t

private noncomputable def t8Phi'' (t : ℝ) : ℝ :=
  t8Alpha + (1 - 1 / t8R1 t ^ 3) + t8A * t8Eta ^ 2 / t8REta t ^ 3

private noncomputable def t8Phi''' (t : ℝ) : ℝ :=
  3 * t / t8R1 t ^ 5 - 3 * t8A * t8Eta ^ 2 * t / t8REta t ^ 5

private noncomputable def t8F (z : EuclideanSpace ℝ (Fin 1)) : ℝ := t8Phi (z 0)

private noncomputable def t8X0 : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • t8E0

private lemma t8Alpha_pos : 0 < t8Alpha := by unfold t8Alpha; positivity
private lemma t8A_pos : 0 < t8A := by unfold t8A; positivity
private lemma t8Eta_pos : 0 < t8Eta := by unfold t8Eta; positivity
private lemma t8HMax_pos : 0 < t8HMax := by unfold t8HMax; positivity
private lemma t8Gamma_pos : 0 < t8Gamma := div_pos t8Alpha_pos t8HMax_pos

private lemma t8X0_apply : t8X0 0 = 2 := by simp [t8X0, t8E0]

private lemma t8A_div_t8Eta : t8A / t8Eta = (2 : ℝ) ^ 20 := by
  unfold t8A t8Eta
  rw [← zpow_sub₀ two_ne_zero, show (-18 : ℤ) - (-38 : ℤ) = (20 : ℕ) by norm_num, zpow_natCast]

private lemma t8A_div_t8Eta_sq : t8A / t8Eta ^ 2 = (2 : ℝ) ^ 58 := by
  unfold t8A t8Eta
  rw [← zpow_natCast ((2 : ℝ) ^ (-38 : ℤ)) 2, ← zpow_mul, ← zpow_sub₀ two_ne_zero,
    show (-18 : ℤ) - (-38 : ℤ) * (2 : ℕ) = (58 : ℕ) by norm_num, zpow_natCast]

private lemma t8HMax_val : t8HMax = 1050625 := by unfold t8HMax; norm_num

private lemma t8Gamma_inv_ge : (2 : ℝ) ^ 34 ≤ t8Gamma⁻¹ := by
  have h1 : t8Gamma⁻¹ = t8HMax * (2 : ℝ) ^ 14 := by
    unfold t8Gamma t8Alpha
    rw [inv_div, div_eq_mul_inv, ← zpow_neg, show -(-14 : ℤ) = (14 : ℕ) by norm_num, zpow_natCast]
  rw [h1, t8HMax_val]
  norm_num

private lemma t8R1_pos (t : ℝ) : 0 < t8R1 t :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t))

private lemma t8REta_pos (t : ℝ) : 0 < t8REta t :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos t8Eta_pos) (sq_nonneg t))

private lemma one_le_t8R1 (t : ℝ) : 1 ≤ t8R1 t :=
  Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg t)))

private lemma t8Eta_le_t8REta (t : ℝ) : t8Eta ≤ t8REta t :=
  (Real.sqrt_sq t8Eta_pos.le).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg t)))

private lemma abs_le_t8R1 (t : ℝ) : |t| ≤ t8R1 t := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)

private lemma abs_le_t8REta (t : ℝ) : |t| ≤ t8REta t := by
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg t8Eta))

private lemma t8R1_sq (t : ℝ) : t8R1 t ^ 2 = 1 + t ^ 2 :=
  Real.sq_sqrt (add_nonneg zero_le_one (sq_nonneg t))

private lemma t8REta_sq (t : ℝ) : t8REta t ^ 2 = t8Eta ^ 2 + t ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg t8Eta) (sq_nonneg t))

private lemma hasDerivAt_t8R1 (t : ℝ) : HasDerivAt t8R1 (t / t8R1 t) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ 1 + τ ^ 2) (2 * t) t :=
    (((hasDerivAt_id t).pow 2).const_add (1 : ℝ)).congr_deriv (by simp)
  have hsq := h1.sqrt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)).ne'
  refine hsq.congr_deriv ?_
  have hne : t8R1 t ≠ 0 := (t8R1_pos t).ne'
  change (2 * t) / (2 * t8R1 t) = t / t8R1 t
  field_simp [hne]

private lemma hasDerivAt_t8REta (t : ℝ) : HasDerivAt t8REta (t / t8REta t) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ t8Eta ^ 2 + τ ^ 2) (2 * t) t :=
    (((hasDerivAt_id t).pow 2).const_add (t8Eta ^ 2)).congr_deriv (by simp)
  have hsq := h1.sqrt (add_pos_of_pos_of_nonneg (sq_pos_of_pos t8Eta_pos) (sq_nonneg t)).ne'
  refine hsq.congr_deriv ?_
  have hne : t8REta t ≠ 0 := (t8REta_pos t).ne'
  change (2 * t) / (2 * t8REta t) = t / t8REta t
  field_simp [hne]

private lemma hasDerivAt_t8Phi (t : ℝ) : HasDerivAt t8Phi (t8Phi' t) t := by
  have hq : HasDerivAt (fun τ : ℝ ↦ ((1 + t8Alpha) / 2) * τ ^ 2) ((1 + t8Alpha) * t) t :=
    (((hasDerivAt_id t).pow 2).const_mul ((1 + t8Alpha) / 2)).congr_deriv (by simp; ring)
  have h1 := (hasDerivAt_t8R1 t).sub_const (1 : ℝ)
  have h2 := ((hasDerivAt_t8REta t).sub_const t8Eta).const_mul t8A
  exact ((hq.sub h1).add h2).congr_deriv (by unfold t8Phi'; ring)

private lemma hasDerivAt_t8Phi' (t : ℝ) : HasDerivAt t8Phi' (t8Phi'' t) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ / t8R1 τ) (1 / t8R1 t ^ 3) t := by
    have hq := (hasDerivAt_id t).div (hasDerivAt_t8R1 t) (t8R1_pos t).ne'
    refine hq.congr_deriv ?_
    have hne : t8R1 t ≠ 0 := (t8R1_pos t).ne'
    have hsq := t8R1_sq t
    simp only [id_eq]; field_simp [hne]; nlinarith [hsq]
  have h2 : HasDerivAt (fun τ : ℝ ↦ t8A * τ / t8REta τ) (t8A * t8Eta ^ 2 / t8REta t ^ 3) t := by
    have hq := ((hasDerivAt_id t).const_mul t8A).div (hasDerivAt_t8REta t) (t8REta_pos t).ne'
    refine hq.congr_deriv ?_
    have hne : t8REta t ≠ 0 := (t8REta_pos t).ne'
    have hsq := t8REta_sq t
    simp only [id_eq]; field_simp [hne]; rw [hsq]; ring
  have hlin : HasDerivAt (fun τ : ℝ ↦ (1 + t8Alpha) * τ) (1 + t8Alpha) t :=
    ((hasDerivAt_id t).const_mul (1 + t8Alpha)).congr_deriv (by simp)
  exact ((hlin.sub h1).add h2).congr_deriv (by unfold t8Phi''; ring)

private lemma hasDerivAt_t8Phi'' (t : ℝ) : HasDerivAt t8Phi'' (t8Phi''' t) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ 1 / t8R1 τ ^ 3) (-(3 * t / t8R1 t ^ 5)) t := by
    have hp := (hasDerivAt_t8R1 t).pow 3
    have hq := (hasDerivAt_const t (1 : ℝ)).div hp (pow_pos (t8R1_pos t) 3).ne'
    refine hq.congr_deriv ?_
    have hne : t8R1 t ≠ 0 := (t8R1_pos t).ne'
    simp only [Pi.pow_apply]; field_simp [hne]; ring
  have h2 : HasDerivAt (fun τ : ℝ ↦ t8A * t8Eta ^ 2 / t8REta τ ^ 3)
      (-(3 * t8A * t8Eta ^ 2 * t / t8REta t ^ 5)) t := by
    have hp := (hasDerivAt_t8REta t).pow 3
    have hq := (hasDerivAt_const t (t8A * t8Eta ^ 2)).div hp (pow_pos (t8REta_pos t) 3).ne'
    refine hq.congr_deriv ?_
    have hne : t8REta t ≠ 0 := (t8REta_pos t).ne'
    simp only [Pi.pow_apply]; field_simp [hne]; ring
  have hc := (hasDerivAt_const t t8Alpha).add ((hasDerivAt_const t (1 : ℝ)).sub h1)
  exact (hc.add h2).congr_deriv (by unfold t8Phi'''; ring)

private lemma contDiff_t8Phi : ContDiff ℝ 2 t8Phi := by
  have hR1 : ContDiff ℝ 2 t8R1 :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt
      (fun t ↦ (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)).ne')
  have hREta : ContDiff ℝ 2 t8REta :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt
      (fun t ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_pos t8Eta_pos) (sq_nonneg t)).ne')
  exact ((contDiff_const.mul (contDiff_id.pow 2)).sub (hR1.sub contDiff_const)).add
    (contDiff_const.mul (hREta.sub contDiff_const))

private lemma t8Phi''_ge_alpha (t : ℝ) : t8Alpha ≤ t8Phi'' t := by
  unfold t8Phi''
  have h1 : 1 / t8R1 t ^ 3 ≤ 1 := (div_le_one (pow_pos (t8R1_pos t) 3)).mpr
    (one_le_pow₀ (one_le_t8R1 t))
  have h2 : 0 ≤ t8A * t8Eta ^ 2 / t8REta t ^ 3 :=
    div_nonneg (mul_nonneg t8A_pos.le (sq_nonneg _)) (pow_nonneg (t8REta_pos t).le 3)
  linarith

private lemma t8Phi''_pos (t : ℝ) : 0 < t8Phi'' t := lt_of_lt_of_le t8Alpha_pos (t8Phi''_ge_alpha t)

private lemma t8Phi''_le_hMax (t : ℝ) : t8Phi'' t ≤ t8HMax := by
  unfold t8Phi''
  have h1 : 0 ≤ 1 / t8R1 t ^ 3 := by positivity [t8R1_pos t]
  have hpow : t8Eta ^ 3 ≤ t8REta t ^ 3 := pow_le_pow_left₀ t8Eta_pos.le (t8Eta_le_t8REta t) 3
  have h2 : t8A * t8Eta ^ 2 / t8REta t ^ 3 ≤ (2 : ℝ) ^ 20 := by
    have hdiv := div_le_div_of_nonneg_left (mul_nonneg t8A_pos.le (sq_nonneg t8Eta))
      (pow_pos t8Eta_pos 3) hpow
    have heq : t8A * t8Eta ^ 2 / t8Eta ^ 3 = t8A / t8Eta := by field_simp [t8Eta_pos.ne']
    linarith [hdiv, heq, t8A_div_t8Eta]
  have hnum : t8Alpha + 1 + (2 : ℝ) ^ 20 ≤ t8HMax := by
    rw [t8HMax_val]; unfold t8Alpha; norm_num
  linarith

private lemma t8Phi''_zero_ge : (2 : ℝ) ^ 20 ≤ t8Phi'' 0 := by
  unfold t8Phi'' t8R1 t8REta
  rw [zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_one, Real.sqrt_sq t8Eta_pos.le,
    one_pow, div_one, sub_self, add_zero]
  have heq : t8A * t8Eta ^ 2 / t8Eta ^ 3 = (2 : ℝ) ^ 20 := by
    rw [show t8A * t8Eta ^ 2 / t8Eta ^ 3 = t8A / t8Eta by field_simp [t8Eta_pos.ne'], t8A_div_t8Eta]
  linarith [t8Alpha_pos]

private lemma t8Phi'''_abs_le (t : ℝ) : |t8Phi''' t| ≤ (2 : ℝ) ^ 60 := by
  unfold t8Phi'''
  have h1 : |3 * t / t8R1 t ^ 5| ≤ 3 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (pow_pos (t8R1_pos t) 5), div_le_iff₀ (pow_pos (t8R1_pos t) 5)]
    have h5 : t8R1 t ≤ t8R1 t ^ 5 := le_self_pow₀ (one_le_t8R1 t) (by norm_num)
    nlinarith [abs_le_t8R1 t]
  have h2 : |3 * t8A * t8Eta ^ 2 * t / t8REta t ^ 5| ≤ 3 * (2 : ℝ) ^ 58 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity [t8A_pos, t8Eta_pos]),
      abs_of_pos (pow_pos (t8REta_pos t) 5)]
    have h4 : t8Eta ^ 4 ≤ t8REta t ^ 4 := pow_le_pow_left₀ t8Eta_pos.le (t8Eta_le_t8REta t) 4
    have h5 : t8Eta ^ 4 * |t| ≤ t8REta t ^ 5 := by
      have : t8REta t ^ 5 = t8REta t ^ 4 * t8REta t := by ring
      rw [this]
      exact mul_le_mul h4 (abs_le_t8REta t) (abs_nonneg t) (pow_nonneg (t8REta_pos t).le 4)
    rw [div_le_iff₀ (pow_pos (t8REta_pos t) 5)]
    have hnum : 3 * t8A * t8Eta ^ 2 * |t| = 3 * (t8A / t8Eta ^ 2) * (t8Eta ^ 4 * |t|) := by
      field_simp [t8Eta_pos.ne']
    rw [hnum, t8A_div_t8Eta_sq]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  calc |3 * t / t8R1 t ^ 5 - 3 * t8A * t8Eta ^ 2 * t / t8REta t ^ 5|
      ≤ |3 * t / t8R1 t ^ 5| + |3 * t8A * t8Eta ^ 2 * t / t8REta t ^ 5| := abs_sub _ _
    _ ≤ 3 + 3 * (2 : ℝ) ^ 58 := add_le_add h1 h2
    _ ≤ (2 : ℝ) ^ 60 := by norm_num

private lemma t8Phi_zero : t8Phi 0 = 0 := by
  unfold t8Phi t8R1 t8REta
  rw [zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_one, Real.sqrt_sq t8Eta_pos.le]
  ring

private lemma t8Phi'_zero : t8Phi' 0 = 0 := by unfold t8Phi'; simp

private lemma t8Phi_neg (t : ℝ) : t8Phi (-t) = t8Phi t := by
  unfold t8Phi t8R1 t8REta; simp

private lemma t8Phi'_neg (t : ℝ) : t8Phi' (-t) = -t8Phi' t := by
  unfold t8Phi' t8R1 t8REta; simp; ring

private lemma t8Phi'_strictMono : StrictMono t8Phi' :=
  strictMono_of_deriv_pos fun t ↦ by rw [(hasDerivAt_t8Phi' t).deriv]; exact t8Phi''_pos t

private lemma t8Phi_strictMonoOn_Ici : StrictMonoOn t8Phi (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_t8Phi.continuous.continuousOn fun t ht ↦ by
    rw [interior_Ici] at ht
    rw [(hasDerivAt_t8Phi t).deriv, ← t8Phi'_zero]
    exact t8Phi'_strictMono ht

private lemma t8Phi_nonneg (t : ℝ) : 0 ≤ t8Phi t := by
  have habs : t8Phi t = t8Phi |t| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, t8Phi_neg]
  rw [habs, ← t8Phi_zero]
  exact t8Phi_strictMonoOn_Ici.monotoneOn (by simp) (abs_nonneg t) (abs_nonneg t)

private lemma t8F_contDiff : ContDiff ℝ 2 t8F := by
  have heq : t8F = t8Phi ∘ (innerSL ℝ t8E0) := by ext z; simp [t8F, inner_t8E0_left]
  rw [heq]; exact contDiff_t8Phi.comp (innerSL ℝ t8E0).contDiff

private lemma t8F_grad (z : EuclideanSpace ℝ (Fin 1)) :
    gradient t8F z = t8Phi' (z 0) • t8E0 := by
  have heq : t8F = t8Phi ∘ (innerSL ℝ t8E0) := by ext w; simp [t8F, inner_t8E0_left]
  have hfd : HasFDerivAt t8F (t8Phi' (z 0) • innerSL ℝ t8E0) z := by
    rw [heq]
    simpa [inner_t8E0_left] using
      (hasDerivAt_t8Phi ((innerSL ℝ t8E0) z)).comp_hasFDerivAt z (innerSL ℝ t8E0).hasFDerivAt
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (t8Phi' (z 0) • t8E0) =
      t8Phi' (z 0) • innerSL ℝ t8E0 := by
    rw [map_smul]; rfl
  rw [← hdual] at hfd
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient

private lemma t8F_gradHessian (z h : EuclideanSpace ℝ (Fin 1)) :
    gradHessian t8F z h = t8Phi'' (z 0) • h := by
  have heq : gradient t8F = (fun t : ℝ ↦ t8Phi' t • t8E0) ∘ (innerSL ℝ t8E0) := by
    ext w; simp [t8F_grad, inner_t8E0_left]
  have hfd := (((hasDerivAt_t8Phi' ((innerSL ℝ t8E0) z)).smul_const t8E0).hasFDerivAt).comp z
    (innerSL ℝ t8E0).hasFDerivAt
  rw [← heq] at hfd
  rw [gradHessian_eq_of_hasFDerivAt hfd]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_t8E0_left,
    ContinuousLinearMap.toSpanSingleton_apply]
  rw [smul_smul, mul_comm (h 0) (t8Phi'' (z 0)), ← smul_smul, ← fin1_eq_smul_t8E0 h]

private lemma t8F_hasPosDefHessian : HasPosDefHessian t8F := by
  refine hasPosDefHessian_iff.mpr
    ⟨t8F_contDiff, ?_, fun x ↦ isPosDefCLM_iff.mpr ⟨?_, fun v hv ↦ ?_⟩⟩
  · have hstrict : StrictConvexOn ℝ Set.univ t8Phi := by
      refine strictConvexOn_univ_of_deriv2_pos contDiff_t8Phi.continuous fun t ↦ ?_
      have hd1 : deriv t8Phi = t8Phi' := funext fun τ ↦ (hasDerivAt_t8Phi τ).deriv
      rw [Function.iterate_succ_apply', Function.iterate_one, hd1, (hasDerivAt_t8Phi' t).deriv]
      exact t8Phi''_pos t
    have hconv := hstrict.convexOn
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    change t8Phi ((a • x + b • y) 0) ≤ a * t8Phi (x 0) + b * t8Phi (y 0)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact hconv.2 (mem_univ (x 0)) (mem_univ (y 0)) ha hb hab
  · intro u v
    change ⟪gradHessian t8F x u, v⟫_ℝ = ⟪u, gradHessian t8F x v⟫_ℝ
    rw [t8F_gradHessian, t8F_gradHessian, inner_smul_left, inner_smul_right, conj_trivial]
  · rw [t8F_gradHessian, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial]
    exact mul_pos (t8Phi''_pos (x 0)) (sq_pos_of_pos (norm_pos_iff.mpr hv))

private lemma t8F_min : IsMinOn t8F Set.univ 0 := fun y _ ↦ by
  change t8Phi ((0 : EuclideanSpace ℝ (Fin 1)) 0) ≤ t8Phi (y 0)
  simp only [PiLp.zero_apply, t8Phi_zero]
  exact t8Phi_nonneg (y 0)

private lemma t8F_localNorm_sq (x h : EuclideanSpace ℝ (Fin 1)) :
    localNorm t8F x h ^ 2 = t8Phi'' (x 0) * (h 0) ^ 2 := by
  rw [t8F_hasPosDefHessian.localNorm_sq, t8F_gradHessian, inner_smul_left, conj_trivial,
    real_inner_self_eq_norm_sq]
  conv_lhs => rhs; rw [fin1_eq_smul_t8E0 h, norm_smul, t8E0_norm, mul_one, Real.norm_eq_abs,
    sq_abs]

private lemma t8F_localDualNorm_sq (x g : EuclideanSpace ℝ (Fin 1)) :
    localDualNorm t8F x g ^ 2 = (g 0) ^ 2 / t8Phi'' (x 0) := by
  have hpos : 0 < t8Phi'' (x 0) := t8Phi''_pos (x 0)
  have hinv : invCLM (gradHessian t8F x) g = (t8Phi'' (x 0))⁻¹ • g := by
    have h := (t8F_hasPosDefHessian.isPosDefCLM x).apply_invCLM g
    rw [t8F_gradHessian] at h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ (t8Phi'' (x 0))⁻¹ • v) h
    simpa [smul_smul, inv_mul_cancel₀ hpos.ne'] using h1
  rw [t8F_hasPosDefHessian.localDualNorm_sq, hinv, inner_smul_right, real_inner_self_eq_norm_sq]
  conv_lhs => rhs; rw [fin1_eq_smul_t8E0 g, norm_smul, t8E0_norm, mul_one, Real.norm_eq_abs,
    sq_abs]
  ring

private lemma t8F_localNorm (x h : EuclideanSpace ℝ (Fin 1)) :
    localNorm t8F x h = Real.sqrt (t8Phi'' (x 0)) * |h 0| := by
  rw [← Real.sqrt_sq (localNorm_nonneg t8F x h), t8F_localNorm_sq,
    Real.sqrt_mul (t8Phi''_pos (x 0)).le, Real.sqrt_sq_eq_abs]

private lemma t8F_localDualNorm (x g : EuclideanSpace ℝ (Fin 1)) :
    localDualNorm t8F x g = |g 0| / Real.sqrt (t8Phi'' (x 0)) := by
  rw [← Real.sqrt_sq (localDualNorm_nonneg t8F x g), t8F_localDualNorm_sq,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]

private lemma t8F_bregmanSymm (x y : EuclideanSpace ℝ (Fin 1)) :
    bregmanSymm t8F x y = (t8Phi' (x 0) - t8Phi' (y 0)) * (x 0 - y 0) := by
  rw [bregmanSymm_def, t8F_grad, t8F_grad, ← sub_smul, inner_smul_left, conj_trivial,
    inner_t8E0_left]
  simp

private lemma t8F_newtonDir_apply (x : EuclideanSpace ℝ (Fin 1)) :
    newtonDir t8F x 0 = t8Phi' (x 0) / t8Phi'' (x 0) := by
  have hpos : 0 < t8Phi'' (x 0) := t8Phi''_pos (x 0)
  have h := (t8F_hasPosDefHessian.isPosDefCLM x).apply_invCLM (gradient t8F x)
  rw [← newtonDir_def, t8F_gradHessian, t8F_grad] at h
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
  simp only [PiLp.smul_apply, smul_eq_mul, t8E0_apply, mul_one] at h0
  field_simp [hpos.ne']; linarith

private lemma t8F_isLocalHessianHolder_zero : IsLocalHessianHolder t8F 0 ((2 : ℝ) ^ 35) := by
  refine isLocalHessianHolder_iff.mpr ⟨t8F_hasPosDefHessian, ⟨le_rfl, zero_le_one⟩,
    by positivity, fun x y h ↦ ?_⟩
  rw [t8F_gradHessian, t8F_gradHessian, ← sub_smul, t8F_localDualNorm, Real.rpow_zero, mul_one,
    t8F_localNorm x h, PiLp.smul_apply, smul_eq_mul, abs_mul]
  have hsqrt_pos : 0 < Real.sqrt (t8Phi'' (x 0)) := Real.sqrt_pos.mpr (t8Phi''_pos (x 0))
  have habs : |t8Phi'' (x 0) - t8Phi'' (y 0)| ≤ t8HMax :=
    abs_sub_le_iff.mpr ⟨by linarith [t8Phi''_le_hMax (x 0), t8Phi''_pos (y 0)],
      by linarith [t8Phi''_le_hMax (y 0), t8Phi''_pos (x 0)]⟩
  have hbound : t8HMax ≤ (2 : ℝ) ^ 35 * t8Phi'' (x 0) := by
    have hnum : t8HMax ≤ (2 : ℝ) ^ 35 * t8Alpha := by
      rw [t8HMax_val]; unfold t8Alpha; norm_num
    nlinarith [t8Phi''_ge_alpha (x 0)]
  rw [div_le_iff₀ hsqrt_pos]
  calc |t8Phi'' (x 0) - t8Phi'' (y 0)| * |h 0|
      ≤ t8HMax * |h 0| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
    _ ≤ ((2 : ℝ) ^ 35 * t8Phi'' (x 0)) * |h 0| :=
        mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
    _ = (2 : ℝ) ^ 35 * (Real.sqrt (t8Phi'' (x 0)) * |h 0|) * Real.sqrt (t8Phi'' (x 0)) := by
        have hsq : Real.sqrt (t8Phi'' (x 0)) * Real.sqrt (t8Phi'' (x 0)) = t8Phi'' (x 0) :=
          Real.mul_self_sqrt (t8Phi''_pos (x 0)).le
        calc ((2 : ℝ) ^ 35 * t8Phi'' (x 0)) * |h 0|
            = (2 : ℝ) ^ 35 * (Real.sqrt (t8Phi'' (x 0)) * Real.sqrt (t8Phi'' (x 0))) * |h 0| := by
              rw [hsq]
          _ = _ := by ring

private lemma t8Phi''_lipschitz (u v : ℝ) :
    |t8Phi'' u - t8Phi'' v| ≤ (2 : ℝ) ^ 60 * |u - v| := by
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := t8Phi'') (f' := t8Phi''') (s := Set.univ) (C := (2 : ℝ) ^ 60)
    (fun t _ ↦ (hasDerivAt_t8Phi'' t).hasDerivWithinAt)
    (fun t _ ↦ by simpa [Real.norm_eq_abs] using t8Phi'''_abs_le t)
    convex_univ (mem_univ v) (mem_univ u)
  simpa [Real.norm_eq_abs] using hlip

private lemma t8F_isLocalHessianHolder_one : IsLocalHessianHolder t8F 1 ((2 : ℝ) ^ 85) := by
  refine isLocalHessianHolder_iff.mpr ⟨t8F_hasPosDefHessian, ⟨zero_le_one, le_rfl⟩,
    by positivity, fun x y h ↦ ?_⟩
  rw [t8F_gradHessian, t8F_gradHessian, ← sub_smul, t8F_localDualNorm, Real.rpow_one,
    t8F_localNorm x (x - y), t8F_localNorm x h, PiLp.smul_apply, smul_eq_mul, abs_mul,
    PiLp.sub_apply]
  have hsqrt_pos : 0 < Real.sqrt (t8Phi'' (x 0)) := Real.sqrt_pos.mpr (t8Phi''_pos (x 0))
  have hsqrt_ge : (2 : ℝ) ^ (-7 : ℤ) ≤ Real.sqrt (t8Phi'' (x 0)) := by
    have hsq : ((2 : ℝ) ^ (-7 : ℤ)) ^ 2 = t8Alpha := by unfold t8Alpha; norm_num
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-7 : ℤ)), hsq]
    exact Real.sqrt_le_sqrt (t8Phi''_ge_alpha (x 0))
  have h3 : (2 : ℝ) ^ 60 ≤ (2 : ℝ) ^ 85 * (t8Phi'' (x 0) * Real.sqrt (t8Phi'' (x 0))) := by
    have hprod : t8Alpha * (2 : ℝ) ^ (-7 : ℤ) ≤ t8Phi'' (x 0) * Real.sqrt (t8Phi'' (x 0)) :=
      mul_le_mul (t8Phi''_ge_alpha (x 0)) hsqrt_ge (by positivity) (t8Phi''_pos (x 0)).le
    have hnum : (2 : ℝ) ^ 60 ≤ (2 : ℝ) ^ 85 * (t8Alpha * (2 : ℝ) ^ (-7 : ℤ)) := by
      unfold t8Alpha; norm_num
    nlinarith
  rw [div_le_iff₀ hsqrt_pos]
  calc |t8Phi'' (x 0) - t8Phi'' (y 0)| * |h 0|
      ≤ ((2 : ℝ) ^ 60 * |x 0 - y 0|) * |h 0| :=
        mul_le_mul_of_nonneg_right (t8Phi''_lipschitz (x 0) (y 0)) (abs_nonneg _)
    _ ≤ ((2 : ℝ) ^ 85 * (t8Phi'' (x 0) * Real.sqrt (t8Phi'' (x 0))) * |x 0 - y 0|) * |h 0| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)) (abs_nonneg _)
    _ = (2 : ℝ) ^ 85 * (Real.sqrt (t8Phi'' (x 0)) * |x 0 - y 0|) *
          (Real.sqrt (t8Phi'' (x 0)) * |h 0|) * Real.sqrt (t8Phi'' (x 0)) := by
        have hsq : Real.sqrt (t8Phi'' (x 0)) * Real.sqrt (t8Phi'' (x 0)) = t8Phi'' (x 0) :=
          Real.mul_self_sqrt (t8Phi''_pos (x 0)).le
        calc (2 : ℝ) ^ 85 * (t8Phi'' (x 0) * Real.sqrt (t8Phi'' (x 0))) * |x 0 - y 0| * |h 0|
            = (2 : ℝ) ^ 85 * (Real.sqrt (t8Phi'' (x 0)) * Real.sqrt (t8Phi'' (x 0)) *
                Real.sqrt (t8Phi'' (x 0))) * |x 0 - y 0| * |h 0| := by rw [hsq]
          _ = _ := by ring

private lemma t8F_isLocalHolderSmoothQ_two : IsLocalHolderSmoothQ t8F 2 ((2 : ℝ) ^ 35) :=
  isLocalHolderSmoothQ_iff.mpr
    ⟨2, 0, Or.inl rfl,
      (isLocalHolderSmooth_two t8F 0 ((2 : ℝ) ^ 35)).mpr t8F_isLocalHessianHolder_zero,
      by norm_num⟩

private lemma t8F_isLocalHolderSmoothQ_three : IsLocalHolderSmoothQ t8F 3 ((2 : ℝ) ^ 85) :=
  isLocalHolderSmoothQ_iff.mpr
    ⟨2, 1, Or.inl rfl,
      (isLocalHolderSmooth_two t8F 1 ((2 : ℝ) ^ 85)).mpr t8F_isLocalHessianHolder_one,
      by norm_num⟩

private lemma t8F_isLocalHolderSmoothQ_five_halves :
    IsLocalHolderSmoothQ t8F (5 / 2) ((2 : ℝ) ^ 60) := by
  have hint := t8F_isLocalHessianHolder_zero.log_convex_zero_one t8F_isLocalHessianHolder_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hL : ((2 : ℝ) ^ 35) ^ (1 - 1 / 2 : ℝ) * ((2 : ℝ) ^ 85) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ 60 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.mul_rpow (by positivity) (by positivity),
      show (2 : ℝ) ^ 35 * (2 : ℝ) ^ 85 = ((2 : ℝ) ^ 60) ^ (2 : ℝ) by
        rw [Real.rpow_two]; ring,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hL] at hint
  exact isLocalHolderSmoothQ_iff.mpr
    ⟨2, 1 / 2, Or.inl rfl,
      (isLocalHolderSmooth_two t8F (1 / 2) ((2 : ℝ) ^ 60)).mpr hint, by norm_num⟩

private lemma t8F_hasBoundedHessianChange (seq : ℕ → EuclideanSpace ℝ (Fin 1)) :
    HasBoundedHessianChange t8F seq t8Gamma := by
  rw [hasBoundedHessianChange_iff]
  refine ⟨t8Gamma_pos, fun k ↦ ?_⟩
  rw [t8F_localDualNorm_sq, t8F_localDualNorm_sq]
  unfold t8Gamma
  have h1 : t8Alpha / t8Phi'' (seq (k + 1) 0) ≤ 1 :=
    (div_le_one (t8Phi''_pos _)).mpr (t8Phi''_ge_alpha _)
  have h2 : 1 / t8HMax ≤ 1 / t8Phi'' (seq k 0) :=
    one_div_le_one_div_of_le (t8Phi''_pos _) (t8Phi''_le_hMax _)
  calc (t8Alpha / t8HMax) * ((gradient t8F (seq (k + 1)) 0) ^ 2 / t8Phi'' (seq (k + 1) 0))
      = (t8Alpha / t8Phi'' (seq (k + 1) 0)) * (1 / t8HMax) *
          (gradient t8F (seq (k + 1)) 0) ^ 2 := by ring
    _ ≤ 1 * (1 / t8Phi'' (seq k 0)) * (gradient t8F (seq (k + 1)) 0) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (by positivity [t8HMax_pos]) zero_le_one) (sq_nonneg _)
    _ = (gradient t8F (seq (k + 1)) 0) ^ 2 / t8Phi'' (seq k 0) := by ring

private lemma t8F_mem_initialLevelSet_iff {z : EuclideanSpace ℝ (Fin 1)} :
    z ∈ initialLevelSet t8F t8X0 ↔ |z 0| ≤ 2 := by
  rw [mem_initialLevelSet_iff]
  change t8Phi (z 0) ≤ t8Phi (t8X0 0) ↔ |z 0| ≤ 2
  rw [t8X0_apply]
  have habs : t8Phi (z 0) = t8Phi |z 0| := by
    rcases le_total 0 (z 0) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, t8Phi_neg]
  rw [habs]
  exact t8Phi_strictMonoOn_Ici.le_iff_le (abs_nonneg (z 0)) (by norm_num)

private lemma t8R1_two_bounds : 2 ≤ t8R1 2 ∧ t8R1 2 ≤ 9 / 4 := by
  unfold t8R1
  refine ⟨?_, ?_⟩
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma t8Phi_two_ge : (3 / 4 : ℝ) ≤ t8Phi 2 := by
  unfold t8Phi
  have hre : t8Eta ≤ t8REta 2 := t8Eta_le_t8REta 2
  have h1 := t8R1_two_bounds.2
  have hA : 0 ≤ t8A * (t8REta 2 - t8Eta) := mul_nonneg t8A_pos.le (sub_nonneg.mpr hre)
  nlinarith [t8Alpha_pos]

private lemma t8Phi'_two_bounds : 1 ≤ t8Phi' 2 ∧ t8Phi' 2 ≤ 2 := by
  unfold t8Phi'
  have hr := t8R1_two_bounds
  have hdiv_le : 2 / t8R1 2 ≤ 1 := (div_le_one (t8R1_pos 2)).mpr hr.1
  have hdiv_ge : 8 / 9 ≤ 2 / t8R1 2 := by
    rw [div_le_div_iff₀ (by norm_num) (t8R1_pos 2)]; linarith
  have hre_ge : 2 ≤ t8REta 2 := by
    have := abs_le_t8REta 2; rw [abs_of_pos two_pos] at this; exact this
  have hA_le : t8A * 2 / t8REta 2 ≤ t8A := by
    rw [div_le_iff₀ (t8REta_pos 2)]; nlinarith [t8A_pos]
  have hA_nn : 0 ≤ t8A * 2 / t8REta 2 := by positivity [t8A_pos, t8REta_pos 2]
  have hsmall : 2 * t8Alpha + t8A ≤ 8 / 9 := by unfold t8Alpha t8A; norm_num
  exact ⟨by linarith [t8Alpha_pos], by linarith⟩

private lemma t8Phi''_on_Icc_one_two {t : ℝ} (ht1 : 1 ≤ t) :
    (1 / 2 : ℝ) ≤ t8Phi'' t ∧ t8Phi'' t ≤ 2 := by
  unfold t8Phi''
  have hr1 : 2 ≤ t8R1 t ^ 2 := by rw [t8R1_sq]; nlinarith
  have hr2 : 2 ≤ t8R1 t ^ 3 := by
    have h1 := one_le_t8R1 t
    have : t8R1 t ^ 3 = t8R1 t ^ 2 * t8R1 t := by ring
    nlinarith
  have hinv_le : 1 / t8R1 t ^ 3 ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos hr2
  have hinv_nn : 0 ≤ 1 / t8R1 t ^ 3 := by positivity [t8R1_pos t]
  have hre : 1 ≤ t8REta t := by
    have := abs_le_t8REta t; rw [abs_of_nonneg (by linarith)] at this; linarith
  have hA_le : t8A * t8Eta ^ 2 / t8REta t ^ 3 ≤ t8A * t8Eta ^ 2 :=
    div_le_self (by positivity [t8A_pos]) (one_le_pow₀ hre)
  have hA_nn : 0 ≤ t8A * t8Eta ^ 2 / t8REta t ^ 3 := by positivity [t8A_pos, t8REta_pos t]
  have hsmall : t8Alpha + t8A * t8Eta ^ 2 ≤ 1 := by unfold t8Alpha t8A t8Eta; norm_num
  exact ⟨by linarith [t8Alpha_pos], by linarith⟩

private lemma t8Phi'''_abs_le_on_Ici {t : ℝ} (ht1 : 1 ≤ t) : |t8Phi''' t| ≤ 4 := by
  unfold t8Phi'''
  have h1 : |3 * t / t8R1 t ^ 5| ≤ 3 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (pow_pos (t8R1_pos t) 5), div_le_iff₀ (pow_pos (t8R1_pos t) 5)]
    have h5 : t8R1 t ≤ t8R1 t ^ 5 := le_self_pow₀ (one_le_t8R1 t) (by norm_num)
    nlinarith [abs_le_t8R1 t]
  have h2 : |3 * t8A * t8Eta ^ 2 * t / t8REta t ^ 5| ≤ 1 := by
    have hre : 1 ≤ t8REta t := by
      have := abs_le_t8REta t; rw [abs_of_nonneg (by linarith)] at this; linarith
    rw [abs_div, abs_mul, abs_of_pos (by positivity [t8A_pos, t8Eta_pos]),
      abs_of_pos (pow_pos (t8REta_pos t) 5), div_le_iff₀ (pow_pos (t8REta_pos t) 5)]
    have h5 : t8REta t ≤ t8REta t ^ 5 := le_self_pow₀ hre (by norm_num)
    have hsmall : 3 * t8A * t8Eta ^ 2 ≤ 1 := by unfold t8A t8Eta; norm_num
    calc 3 * t8A * t8Eta ^ 2 * |t| ≤ 1 * t8REta t :=
          mul_le_mul hsmall (abs_le_t8REta t) (abs_nonneg t) zero_le_one
      _ ≤ 1 * t8REta t ^ 5 := by linarith
  calc |3 * t / t8R1 t ^ 5 - 3 * t8A * t8Eta ^ 2 * t / t8REta t ^ 5|
      ≤ |3 * t / t8R1 t ^ 5| + |3 * t8A * t8Eta ^ 2 * t / t8REta t ^ 5| := abs_sub _ _
    _ ≤ 3 + 1 := add_le_add h1 h2
    _ = 4 := by norm_num

private lemma t8Phi'_abs_le_two {t : ℝ} (ht : |t| ≤ 2) : |t8Phi' t| ≤ 2 := by
  have h1 : t8Phi' (-2) ≤ t8Phi' t := t8Phi'_strictMono.monotone (abs_le.mp ht).1
  have h2 : t8Phi' t ≤ t8Phi' 2 := t8Phi'_strictMono.monotone (abs_le.mp ht).2
  rw [t8Phi'_neg] at h1
  exact abs_le.mpr ⟨by linarith [t8Phi'_two_bounds.2], by linarith [t8Phi'_two_bounds.2]⟩

private lemma t8F_levelSetDiam_bounds :
    1 ≤ levelSetDiam t8F t8X0 ∧ levelSetDiam t8F t8X0 ≤ 4 * ((2 : ℝ) ^ 10 + 1) ∧
      HasBoundedLevelSet t8F t8X0 (levelSetDiam t8F t8X0) := by
  have hB : HasBoundedLevelSet t8F t8X0 (4 * ((2 : ℝ) ^ 10 + 1)) := by
    rw [hasBoundedLevelSet_iff]
    refine ⟨by norm_num, fun y hy z hz ↦ ?_⟩
    have hy' : |y 0| ≤ 2 := t8F_mem_initialLevelSet_iff.mp hy
    have hz' : |z 0| ≤ 2 := t8F_mem_initialLevelSet_iff.mp hz
    rw [t8F_localNorm, PiLp.sub_apply]
    have hsqrt : Real.sqrt (t8Phi'' (y 0)) ≤ (2 : ℝ) ^ 10 + 1 := by
      have hle := t8Phi''_le_hMax (y 0)
      unfold t8HMax at hle
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, hle⟩
    have hsub : |y 0 - z 0| ≤ 4 := (abs_sub _ _).trans (by linarith)
    linarith [mul_le_mul hsqrt hsub (abs_nonneg _) (by norm_num)]
  have hbdd := hB.bddAbove_localLevelDiamSet
  have hD := hasBoundedLevelSet_levelSetDiam hbdd
  have hge : 1 ≤ levelSetDiam t8F t8X0 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ initialLevelSet t8F t8X0 :=
      t8F_mem_initialLevelSet_iff.mpr (by simp)
    have hpair := hD.localNorm_sub_le (self_mem_initialLevelSet t8F t8X0) h0
    rw [sub_zero, t8F_localNorm, t8X0_apply, abs_of_pos two_pos] at hpair
    have h2 : (1 / 2 : ℝ) ≤ t8Phi'' 2 := (t8Phi''_on_Icc_one_two (by norm_num)).1
    have hsq : (1 : ℝ) ≤ Real.sqrt (t8Phi'' 2) * 2 := by
      have : (1 / 2 : ℝ) ≤ Real.sqrt (t8Phi'' 2) :=
        Real.le_sqrt_of_sq_le (by linarith)
      linarith
    linarith
  exact ⟨hge, hB.levelSetDiam_le, hD⟩

private lemma t8F_bregmanMax_bounds :
    0 < bregmanMax t8F t8X0 ∧ bregmanMax t8F t8X0 ≤ 16 ∧
      BddAbove (bregmanMaxSet t8F t8X0) ∧ HasBoundedBregman t8F t8X0 (bregmanMax t8F t8X0) := by
  have hB : HasBoundedBregman t8F t8X0 16 := by
    rw [hasBoundedBregman_iff]
    refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
    have hx' := t8F_mem_initialLevelSet_iff.mp hx
    have hy' := t8F_mem_initialLevelSet_iff.mp hy
    rw [t8F_bregmanSymm]
    have h1 : |t8Phi' (x 0) - t8Phi' (y 0)| ≤ 4 :=
      (abs_sub _ _).trans (by linarith [t8Phi'_abs_le_two hx', t8Phi'_abs_le_two hy'])
    have h2 : |x 0 - y 0| ≤ 4 := (abs_sub _ _).trans (by linarith)
    calc (t8Phi' (x 0) - t8Phi' (y 0)) * (x 0 - y 0)
        ≤ |(t8Phi' (x 0) - t8Phi' (y 0)) * (x 0 - y 0)| := le_abs_self _
      _ = |t8Phi' (x 0) - t8Phi' (y 0)| * |x 0 - y 0| := abs_mul _ _
      _ ≤ 4 * 4 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ = 16 := by norm_num
  have hbdd := hB.bddAbove_bregmanMaxSet
  have hV := t8F_hasPosDefHessian.hasBoundedBregman_bregmanMax hbdd
  have hpos : 0 < bregmanMax t8F t8X0 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ initialLevelSet t8F t8X0 :=
      t8F_mem_initialLevelSet_iff.mpr (by simp)
    have hne : t8X0 ≠ 0 := fun h ↦ by
      have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
      rw [t8X0_apply] at h0'; simp at h0'
    exact lt_of_lt_of_le (t8F_hasPosDefHessian.bregmanSymm_pos_iff.mpr hne)
      (hV.bregmanSymm_le (self_mem_initialLevelSet t8F t8X0) h0)
  exact ⟨hpos, hB.bregmanMax_le, hbdd, hV⟩

private lemma t8F_bregmanSymm_ge_alpha (x y : EuclideanSpace ℝ (Fin 1)) :
    t8Alpha * (x 0 - y 0) ^ 2 ≤ bregmanSymm t8F x y := by
  rw [t8F_bregmanSymm]
  rcases eq_or_ne (x 0) (y 0) with h | h
  · rw [h, sub_self]; simp
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope t8Phi' t8Phi'' hlt
        (fun t _ ↦ (hasDerivAt_t8Phi' t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hasDerivAt_t8Phi' t)
      have hdiff : t8Phi'' c * (y 0 - x 0) = t8Phi' (y 0) - t8Phi' (x 0) :=
        (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hc
      have heq : (t8Phi' (x 0) - t8Phi' (y 0)) * (x 0 - y 0) = t8Phi'' c * (x 0 - y 0) ^ 2 := by
        nlinarith
      rw [heq]; exact mul_le_mul_of_nonneg_right (t8Phi''_ge_alpha c) (sq_nonneg _)
    · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope t8Phi' t8Phi'' hgt
        (fun t _ ↦ (hasDerivAt_t8Phi' t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hasDerivAt_t8Phi' t)
      have hdiff : t8Phi'' c * (x 0 - y 0) = t8Phi' (x 0) - t8Phi' (y 0) :=
        (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hc
      have heq : (t8Phi' (x 0) - t8Phi' (y 0)) * (x 0 - y 0) = t8Phi'' c * (x 0 - y 0) ^ 2 := by
        nlinarith
      rw [heq]; exact mul_le_mul_of_nonneg_right (t8Phi''_ge_alpha c) (sq_nonneg _)

private lemma t8Phi'_probe_le : t8Phi' (1 / 64 : ℝ) ≤ (1 / 64 : ℝ) * (1 / 2000 : ℝ) := by
  unfold t8Phi'
  set u : ℝ := 1 / 64
  have hu : 0 < u := by positivity
  have h1 : 1 - 1 / t8R1 u ≤ u ^ 2 / 2 := by
    have hmul : (1 - u ^ 2 / 2) * t8R1 u ≤ 1 := by
      have hsq : ((1 - u ^ 2 / 2) * t8R1 u) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, t8R1_sq]; dsimp [u]; norm_num
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - u ^ 2 / 2 by dsimp [u]; norm_num) (t8R1_pos u).le]
    have hdiv : 1 - u ^ 2 / 2 ≤ 1 / t8R1 u := (le_div_iff₀ (t8R1_pos u)).mpr hmul
    linarith
  have h2 : t8A / t8REta u ≤ t8A / u := by
    have hre : u ≤ t8REta u := by
      have := abs_le_t8REta u; rw [abs_of_pos hu] at this; exact this
    exact div_le_div_of_nonneg_left t8A_pos.le hu hre
  have hfact : (1 + t8Alpha) * u - u / t8R1 u + t8A * u / t8REta u =
      u * (t8Alpha + (1 - 1 / t8R1 u) + t8A / t8REta u) := by ring
  rw [hfact]
  have hsum : t8Alpha + u ^ 2 / 2 + t8A / u ≤ 1 / 2000 := by
    dsimp [u]; unfold t8Alpha t8A; norm_num
  exact mul_le_mul_of_nonneg_left (by linarith) hu.le

private lemma t8F_relativeSize_two_bounds :
    HasBoundedRelativeSize t8F t8X0 2 (bregmanMax t8F t8X0) (relativeSize t8F t8X0 2) ∧
      0 < relativeSize t8F t8X0 2 ∧
      bregmanMax t8F t8X0 * ((2 : ℝ) ^ 20 * 2000) ≤ relativeSize t8F t8X0 2 ^ 2 ∧
      0 < linrateThreshold 2 (bregmanMax t8F t8X0) (levelSetDiam t8F t8X0)
        (relativeSize t8F t8X0 2) ∧
      linrateThreshold 2 (bregmanMax t8F t8X0) (levelSetDiam t8F t8X0)
        (relativeSize t8F t8X0 2) ≤ 1 / 50 := by
  obtain ⟨hV_pos, hV_le, hbddV, -⟩ := t8F_bregmanMax_bounds
  obtain ⟨hD_ge, hD_le, -⟩ := t8F_levelSetDiam_bounds
  have hbddD : BddAbove (relativeSizeSet t8F t8X0 2) := by
    refine ⟨Real.sqrt (16 * t8HMax / t8Alpha), ?_⟩
    rintro r hr
    rw [relativeSizeSet_def] at hr
    rcases hr with ⟨x, hx, y, hy, hxy, rfl⟩
    have hβ_pos : 0 < bregmanSymm t8F x y := t8F_hasPosDefHessian.bregmanSymm_pos_iff.mpr hxy
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, ← Real.rpow_two ((bregmanMax t8F t8X0 / bregmanSymm t8F x y) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (div_nonneg hV_pos.le hβ_pos.le), show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      Real.rpow_one, t8F_localNorm_sq, PiLp.sub_apply]
    have hnum : t8Phi'' (x 0) * (x 0 - y 0) ^ 2 * bregmanMax t8F t8X0 ≤
        16 * t8HMax * (x 0 - y 0) ^ 2 := by
      have h1 : t8Phi'' (x 0) * bregmanMax t8F t8X0 ≤ 16 * t8HMax := by
        nlinarith [t8Phi''_le_hMax (x 0), t8Phi''_pos (x 0)]
      nlinarith [sq_nonneg (x 0 - y 0)]
    have hα := t8F_bregmanSymm_ge_alpha x y
    rw [mul_div_assoc', div_le_div_iff₀ hβ_pos t8Alpha_pos]
    have h1 : t8Phi'' (x 0) * (x 0 - y 0) ^ 2 * bregmanMax t8F t8X0 * t8Alpha ≤
        16 * t8HMax * (t8Alpha * (x 0 - y 0) ^ 2) := by
      have : 16 * t8HMax * (t8Alpha * (x 0 - y 0) ^ 2) =
          (16 * t8HMax * (x 0 - y 0) ^ 2) * t8Alpha := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hnum t8Alpha_pos.le
    have h2 : 16 * t8HMax * (t8Alpha * (x 0 - y 0) ^ 2) ≤
        16 * t8HMax * bregmanSymm t8F x y :=
      mul_le_mul_of_nonneg_left hα (by positivity [t8HMax_pos])
    exact h1.trans h2
  have hrel := t8F_hasPosDefHessian.hasBoundedRelativeSize_relativeSize le_rfl hbddV hbddD
  let yP : EuclideanSpace ℝ (Fin 1) := (1 / 64 : ℝ) • t8E0
  have hyP0 : yP 0 = 1 / 64 := by simp [yP, t8E0]
  have hmem : localNorm t8F 0 (0 - yP) *
      (bregmanMax t8F t8X0 / bregmanSymm t8F 0 yP) ^ (1 / 2 : ℝ) ∈
      relativeSizeSet t8F t8X0 2 := by
    rw [relativeSizeSet_def]
    refine ⟨0, t8F_mem_initialLevelSet_iff.mpr (by simp),
      yP, t8F_mem_initialLevelSet_iff.mpr (by rw [hyP0]; norm_num), ?_, rfl⟩
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [hyP0] at h0; simp at h0
  have hle_D2 : localNorm t8F 0 (0 - yP) *
      (bregmanMax t8F t8X0 / bregmanSymm t8F 0 yP) ^ (1 / 2 : ℝ) ≤ relativeSize t8F t8X0 2 := by
    rw [relativeSize_def]; exact le_csSup hbddD hmem
  have hβP : bregmanSymm t8F 0 yP = t8Phi' (1 / 64 : ℝ) * (1 / 64 : ℝ) := by
    rw [t8F_bregmanSymm, PiLp.zero_apply, hyP0, t8Phi'_zero]; ring
  have hβP_pos : 0 < bregmanSymm t8F 0 yP := by
    rw [hβP]
    exact mul_pos (by rw [← t8Phi'_zero]; exact t8Phi'_strictMono (by norm_num)) (by norm_num)
  have hD2_sq : bregmanMax t8F t8X0 * ((2 : ℝ) ^ 20 * 2000) ≤ relativeSize t8F t8X0 2 ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg (localNorm_nonneg _ _ _)
      (Real.rpow_nonneg (div_nonneg hV_pos.le hβP_pos.le) _)) hle_D2 2
    rw [mul_pow, ← Real.rpow_two ((bregmanMax t8F t8X0 / bregmanSymm t8F 0 yP) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (div_nonneg hV_pos.le hβP_pos.le), show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      Real.rpow_one, t8F_localNorm_sq, PiLp.zero_apply, PiLp.sub_apply, PiLp.zero_apply,
      hyP0, hβP] at hsq
    have hphi' : 0 < t8Phi' (1 / 64 : ℝ) := by
      rw [← t8Phi'_zero]; exact t8Phi'_strictMono (by norm_num)
    have hfrac : bregmanMax t8F t8X0 * ((2 : ℝ) ^ 20 * 2000) ≤
        t8Phi'' 0 * (0 - 1 / 64 : ℝ) ^ 2 *
          (bregmanMax t8F t8X0 / (t8Phi' (1 / 64 : ℝ) * (1 / 64 : ℝ))) := by
      rw [mul_div_assoc', le_div_iff₀ (mul_pos hphi' (by norm_num))]
      have h1 : t8Phi' (1 / 64 : ℝ) * (1 / 64 : ℝ) ≤ (1 / 64 : ℝ) ^ 2 / 2000 := by
        nlinarith [t8Phi'_probe_le]
      have h2 : (2 : ℝ) ^ 20 * 2000 * (t8Phi' (1 / 64 : ℝ) * (1 / 64 : ℝ)) ≤
          t8Phi'' 0 * (0 - 1 / 64 : ℝ) ^ 2 := by
        nlinarith [t8Phi''_zero_ge, h1]
      nlinarith [hV_pos]
    exact hfrac.trans hsq
  have hD2_pos : 0 < relativeSize t8F t8X0 2 := by
    have hnn := t8F_hasPosDefHessian.relativeSize_nonneg t8X0 2
    nlinarith [hD2_sq, hV_pos]
  have hth_pos : 0 < linrateThreshold 2 (bregmanMax t8F t8X0) (levelSetDiam t8F t8X0)
      (relativeSize t8F t8X0 2) :=
    linrateThreshold_pos le_rfl hV_pos (by linarith) hD2_pos
  have hth_le : linrateThreshold 2 (bregmanMax t8F t8X0) (levelSetDiam t8F t8X0)
      (relativeSize t8F t8X0 2) ≤ 1 / 50 := by
    rw [linrateThreshold_def, show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_one,
      Real.rpow_two, Real.rpow_two, mul_div_assoc', div_le_iff₀ (sq_pos_of_pos hD2_pos)]
    have hDsq : levelSetDiam t8F t8X0 ^ 2 ≤ (4 * ((2 : ℝ) ^ 10 + 1)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hD_le 2
    have hnum : 2 * (4 * ((2 : ℝ) ^ 10 + 1)) ^ 2 ≤ (1 / 50 : ℝ) * ((2 : ℝ) ^ 20 * 2000) := by
      norm_num
    nlinarith [hV_pos, hDsq, hD2_sq]
  exact ⟨hrel, hD2_pos, hD2_sq, hth_pos, hth_le⟩

private lemma t8F_g0_bounds :
    (1 / 2 : ℝ) ≤ localDualNorm t8F t8X0 (gradient t8F t8X0) ∧
      localDualNorm t8F t8X0 (gradient t8F t8X0) ≤ 3 := by
  rw [t8F_localDualNorm, t8F_grad, t8X0_apply, PiLp.smul_apply, smul_eq_mul, t8E0_apply, mul_one,
    abs_of_pos (lt_of_lt_of_le one_pos t8Phi'_two_bounds.1)]
  have hH := t8Phi''_on_Icc_one_two (by norm_num : (1 : ℝ) ≤ 2)
  have hsq_pos : 0 < Real.sqrt (t8Phi'' 2) := Real.sqrt_pos.mpr (by linarith)
  have hsq_le : Real.sqrt (t8Phi'' 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hsq_ge : 2 / 3 ≤ Real.sqrt (t8Phi'' 2) := Real.le_sqrt_of_sq_le (by linarith)
  refine ⟨(le_div_iff₀ hsq_pos).mpr (by linarith [t8Phi'_two_bounds.1]),
    (div_le_iff₀ hsq_pos).mpr (by linarith [t8Phi'_two_bounds.2])⟩

private lemma t8F_rnSeq_one_bounds {q M_q : ℝ} (hq2 : 2 ≤ q) (hq3 : q ≤ 3)
    (hM : (2 : ℝ) ^ 35 ≤ M_q) :
    (∀ t ≤ 1, (1 / 2 : ℝ) ≤ t8F (rnSeq t8F q M_q t8X0 t) - t8F 0) ∧
      (∀ t ≤ 1, (9 / 10 : ℝ) * localDualNorm t8F t8X0 (gradient t8F t8X0) ≤
        localDualNorm t8F (rnSeq t8F q M_q t8X0 t)
          (gradient t8F (rnSeq t8F q M_q t8X0 t))) := by
  set g₀ := localDualNorm t8F t8X0 (gradient t8F t8X0)
  obtain ⟨hg0_ge, hg0_le⟩ := t8F_g0_bounds
  have htheta : (10000 : ℝ) ≤ rnTheta t8F q M_q t8X0 := by
    rw [rnTheta_def]
    have hq1 : 0 < q - 1 := by linarith
    have hexp1 : (1 / 2 : ℝ) ≤ 1 / (q - 1) := one_div_le_one_div_of_le hq1 (by linarith)
    have hM1 : (2 : ℝ) ^ 36 ≤ 9 * M_q := by linarith
    have h1 : (2 : ℝ) ^ 18 ≤ (9 * M_q) ^ (1 / (q - 1)) := by
      have hge1 : (1 : ℝ) ≤ 9 * M_q := by linarith
      calc (2 : ℝ) ^ 18 = ((2 : ℝ) ^ 36) ^ (1 / 2 : ℝ) := by
            rw [show (2 : ℝ) ^ 36 = ((2 : ℝ) ^ 18) ^ (2 : ℝ) by rw [Real.rpow_two]; ring,
              ← Real.rpow_mul (by positivity)]
            norm_num
        _ ≤ (9 * M_q) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hM1 (by norm_num)
        _ ≤ (9 * M_q) ^ (1 / (q - 1)) := Real.rpow_le_rpow_of_exponent_le hge1 hexp1
    have h2 : (1 / 2 : ℝ) ≤ g₀ ^ ((q - 2) / (q - 1)) := by
      have hexp2_nn : 0 ≤ (q - 2) / (q - 1) := div_nonneg (by linarith) hq1.le
      have hexp2_le : (q - 2) / (q - 1) ≤ 1 := (div_le_one hq1).mpr (by linarith)
      rcases le_total 1 g₀ with hg1 | hg1
      · exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (Real.one_le_rpow hg1 hexp2_nn)
      · calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ ((q - 2) / (q - 1)) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp2_le
          _ ≤ g₀ ^ ((q - 2) / (q - 1)) :=
              Real.rpow_le_rpow (by norm_num) hg0_ge hexp2_nn
    have hmul := mul_le_mul h1 h2 (by norm_num) (by positivity)
    linarith [show (2 : ℝ) ^ 18 * (1 / 2 : ℝ) = 131072 by norm_num]
  have hstep_pos : 0 < rnStepsize t8F q M_q t8X0 := by
    rw [rnStepsize_def]; exact one_div_pos.mpr (by linarith)
  have hstep_le : rnStepsize t8F q M_q t8X0 ≤ 1 / 10000 := by
    rw [rnStepsize_def]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  let x₁ := rnSeq t8F q M_q t8X0 1
  have hx1_eq : x₁ 0 = 2 - rnStepsize t8F q M_q t8X0 * (t8Phi' 2 / t8Phi'' 2) := by
    dsimp [x₁]
    rw [rnSeq_succ, rnSeq_zero, rnStep_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      t8X0_apply, t8F_newtonDir_apply, t8X0_apply]
  have hH2 := t8Phi''_on_Icc_one_two (by norm_num : (1 : ℝ) ≤ 2)
  have hnd_pos : 0 < t8Phi' 2 / t8Phi'' 2 :=
    div_pos (lt_of_lt_of_le one_pos t8Phi'_two_bounds.1) (by linarith)
  have hnd_le : t8Phi' 2 / t8Phi'' 2 ≤ 4 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith [t8Phi'_two_bounds.2])
  have hx1_lo : 2 - 1 / 1000 ≤ x₁ 0 := by nlinarith [hx1_eq]
  have hx1_hi : x₁ 0 ≤ 2 := by nlinarith [hx1_eq]
  have hx1_Icc : x₁ 0 ∈ Icc (1 : ℝ) 2 := ⟨by linarith, hx1_hi⟩
  have h2_Icc : (2 : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hphi_diff : |t8Phi 2 - t8Phi (x₁ 0)| ≤ 2 * |2 - x₁ 0| := by
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := t8Phi) (f' := t8Phi') (s := Icc 1 2) (C := 2)
      (fun t _ ↦ (hasDerivAt_t8Phi t).hasDerivWithinAt)
      (fun t ht ↦ by
        simpa [Real.norm_eq_abs] using
          t8Phi'_abs_le_two (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
      (convex_Icc 1 2) hx1_Icc h2_Icc
    simpa [Real.norm_eq_abs] using hlip
  have hphi'_diff : |t8Phi' 2 - t8Phi' (x₁ 0)| ≤ 2 * |2 - x₁ 0| := by
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := t8Phi') (f' := t8Phi'') (s := Icc 1 2) (C := 2)
      (fun t _ ↦ (hasDerivAt_t8Phi' t).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (t8Phi''_pos t)]
        exact (t8Phi''_on_Icc_one_two ht.1).2)
      (convex_Icc 1 2) hx1_Icc h2_Icc
    simpa [Real.norm_eq_abs] using hlip
  have hphi''_diff : |t8Phi'' (x₁ 0) - t8Phi'' 2| ≤ 4 * |x₁ 0 - 2| := by
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := t8Phi'') (f' := t8Phi''') (s := Icc 1 2) (C := 4)
      (fun t _ ↦ (hasDerivAt_t8Phi'' t).hasDerivWithinAt)
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using t8Phi'''_abs_le_on_Ici ht.1)
      (convex_Icc 1 2) h2_Icc hx1_Icc
    simpa [Real.norm_eq_abs] using hlip
  have hdist : |2 - x₁ 0| ≤ 1 / 1000 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hdist' : |x₁ 0 - 2| ≤ 1 / 1000 := by rw [abs_sub_comm]; exact hdist
  have hF0 : t8F 0 = 0 := by change t8Phi ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0; simp [t8Phi_zero]
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · rw [rnSeq_zero, hF0, sub_zero]; change (1 / 2 : ℝ) ≤ t8Phi (t8X0 0)
      rw [t8X0_apply]; linarith [t8Phi_two_ge]
    · rw [hF0, sub_zero]; change (1 / 2 : ℝ) ≤ t8Phi (x₁ 0)
      have h1 : |t8Phi 2 - t8Phi (x₁ 0)| ≤ 1 / 500 := hphi_diff.trans (by linarith)
      have := (abs_le.mp h1).2
      linarith [t8Phi_two_ge]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
    · rw [rnSeq_zero]; nlinarith [localDualNorm_nonneg t8F t8X0 (gradient t8F t8X0)]
    · change (9 / 10 : ℝ) * g₀ ≤ localDualNorm t8F x₁ (gradient t8F x₁)
      have hnum : (499 / 500 : ℝ) * t8Phi' 2 ≤ t8Phi' (x₁ 0) := by
        have h1 : |t8Phi' 2 - t8Phi' (x₁ 0)| ≤ 1 / 500 := hphi'_diff.trans (by linarith)
        have := (abs_le.mp h1).2
        linarith [t8Phi'_two_bounds.1]
      have hden : t8Phi'' (x₁ 0) ≤ (11 / 10 : ℝ) ^ 2 * t8Phi'' 2 := by
        have h1 : |t8Phi'' (x₁ 0) - t8Phi'' 2| ≤ 1 / 250 := hphi''_diff.trans (by linarith)
        have := (abs_le.mp h1).2
        linarith [hH2.1]
      have hden_sqrt : Real.sqrt (t8Phi'' (x₁ 0)) ≤ (11 / 10 : ℝ) * Real.sqrt (t8Phi'' 2) := by
        have h1 := Real.sqrt_le_sqrt hden
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h1
        exact h1
      have hphi'_x1_pos : 0 < t8Phi' (x₁ 0) := by linarith [t8Phi'_two_bounds.1]
      rw [t8F_localDualNorm, t8F_grad, PiLp.smul_apply, smul_eq_mul, t8E0_apply, mul_one,
        abs_of_pos hphi'_x1_pos]
      have hg0_eq : g₀ = t8Phi' 2 / Real.sqrt (t8Phi'' 2) := by
        dsimp [g₀]
        rw [t8F_localDualNorm, t8F_grad, t8X0_apply, PiLp.smul_apply, smul_eq_mul, t8E0_apply,
          mul_one, abs_of_pos (lt_of_lt_of_le one_pos t8Phi'_two_bounds.1)]
      rw [hg0_eq]
      have hsq1_pos : 0 < Real.sqrt (t8Phi'' (x₁ 0)) := Real.sqrt_pos.mpr (t8Phi''_pos _)
      have hsq2_pos : 0 < Real.sqrt (t8Phi'' 2) := Real.sqrt_pos.mpr (by linarith)
      calc (9 / 10 : ℝ) * (t8Phi' 2 / Real.sqrt (t8Phi'' 2))
          ≤ ((499 / 500 : ℝ) * t8Phi' 2) / ((11 / 10 : ℝ) * Real.sqrt (t8Phi'' 2)) := by
            rw [mul_div_assoc', div_le_div_iff₀ hsq2_pos (by positivity)]
            nlinarith [t8Phi'_two_bounds.1, hsq2_pos]
        _ ≤ t8Phi' (x₁ 0) / Real.sqrt (t8Phi'' (x₁ 0)) :=
            div_le_div₀ (by linarith) hnum hsq1_pos hden_sqrt

private lemma t8_log_ten_ninths_le : 2 * Real.log (10 / 9 : ℝ) ≤ 2 / 9 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
  linarith

end TheoremEightWitness

/-! ### Theorem 10 counterexamples with exact `levelSetDiam`, `bregmanMax`, and
`relativeSize` -/

section TheoremEightCounterexamples

/-- Counterexample refuting omitting `ε ≤ f_m^*` in Theorem 10 (`\label{th:linrate2}`, `UN.tex`,
lines 1351–1358, `arXiv:2405.18926v2`) under exact `levelSetDiam`, `bregmanMax`, and
`relativeSize`, showing both the repaired-bracket and literal `UN.tex` bounds become negative
(`< 1 ≤ k`). -/
theorem exists_counterexample_theorem_eight_eps_gt_fm_star :
    ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x₀ x_star : EuclideanSpace ℝ (Fin d)) (k : ℕ) (q M_q s V D D_s γ ε δ : ℝ),
      IsLocalHolderSmoothQ f q M_q ∧ 0 < M_q ∧ IsMinOn f Set.univ x_star ∧
      D = levelSetDiam f x₀ ∧ HasBoundedLevelSet f x₀ D ∧
      V = bregmanMax f x₀ ∧ D_s = relativeSize f x₀ s ∧
      HasBoundedRelativeSize f x₀ s V D_s ∧
      HasBoundedHessianChange f (rnSeq f q M_q x₀) γ ∧
      s < q ∧ 1 ≤ k ∧ 0 < ε ∧ linrateThreshold s V D D_s < ε ∧
      (∀ t ≤ k, ε ≤ f (rnSeq f q M_q x₀ t) - f x_star) ∧
      0 < δ ∧ (∀ t ≤ k, δ ≤ localDualNorm f (rnSeq f q M_q x₀ t)
        (gradient f (rnSeq f q M_q x₀ t))) ∧
      2 * γ⁻¹ * (q / s) * ((s - 1) / s) ^ ((s - 1) / (q - 1)) *
          (9 * M_q * D_s ^ s * D ^ (q - s) / V) ^ (1 / (q - 1)) * (s * (q - 1) / (q - s)) *
          (1 - (s / q) *
            (((s - 1) / s) ^ (s - 1) * D_s ^ s * ε / (V * D ^ s)) ^ ((q - s) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) / δ) < (k : ℝ) ∧
      2 * γ⁻¹ * (q / s) * ((s - 1) / s) ^ ((s - 1) / (q - 1)) *
          (9 * M_q * D_s ^ s * D ^ (q - s) / V) ^ (1 / (q - 1)) * (s * (q - 1) / (q - s)) *
          (1 - (s / q) *
            ((s / (s - 1)) ^ (s - 1) * D_s ^ s * ε / (V * D ^ s)) ^ ((q - s) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) / δ) < (k : ℝ) := by
  let V := bregmanMax t8F t8X0
  let D := levelSetDiam t8F t8X0
  let D_2 := relativeSize t8F t8X0 2
  let g₀ := localDualNorm t8F t8X0 (gradient t8F t8X0)
  obtain ⟨hD_ge, -, hD_bdd⟩ := t8F_levelSetDiam_bounds
  obtain ⟨hV_pos, -, -, -⟩ := t8F_bregmanMax_bounds
  obtain ⟨hrel, hD2_pos, hD2_sq, hth_pos, hth_le⟩ := t8F_relativeSize_two_bounds
  obtain ⟨hg0_ge, -⟩ := t8F_g0_bounds
  obtain ⟨hstep_f, hstep_g⟩ := t8F_rnSeq_one_bounds (q := 3) (M_q := (2 : ℝ) ^ 85)
    (by norm_num) le_rfl (by norm_num)
  refine ⟨1, t8F, t8X0, 0, 1, 3, (2 : ℝ) ^ 85, 2, V, D, D_2, t8Gamma, 1 / 2, (9 / 10 : ℝ) * g₀,
    t8F_isLocalHolderSmoothQ_three, by positivity, t8F_min, rfl, hD_bdd, rfl, rfl, hrel,
    t8F_hasBoundedHessianChange _, by norm_num, le_rfl, by norm_num, by linarith, hstep_f,
    by positivity, hstep_g, ?_⟩
  have hlog_eq : g₀ / ((9 / 10 : ℝ) * g₀) = 10 / 9 := by
    field_simp [(by linarith : (0 : ℝ) < g₀).ne']
  have hpref : (100 : ℝ) ≤
      2 * t8Gamma⁻¹ * ((3 : ℝ) / 2) * (((2 : ℝ) - 1) / 2) ^ (((2 : ℝ) - 1) / (3 - 1)) *
        (9 * (2 : ℝ) ^ 85 * D_2 ^ (2 : ℝ) * D ^ ((3 : ℝ) - 2) / V) ^ (1 / ((3 : ℝ) - 1)) *
        (2 * (3 - 1) / (3 - 2)) := by
    have hD2_div : (1 : ℝ) ≤ D_2 ^ 2 / V := (one_le_div hV_pos).mpr (by nlinarith [hD2_sq, hV_pos])
    have hbase : (1 : ℝ) ≤ (1 / 2 : ℝ) * (9 * (2 : ℝ) ^ 85 * D_2 ^ (2 : ℝ) *
        D ^ ((3 : ℝ) - 2) / V) := by
      rw [Real.rpow_two, show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]
      have : (1 / 2 : ℝ) * (9 * (2 : ℝ) ^ 85 * D_2 ^ 2 * D / V) =
          ((9 / 2 : ℝ) * (2 : ℝ) ^ 85) * (D_2 ^ 2 / V) * D := by ring
      rw [this]
      have h1 : (1 : ℝ) ≤ (9 / 2 : ℝ) * (2 : ℝ) ^ 85 := by norm_num
      nlinarith [mul_le_mul h1 hD2_div zero_le_one (by positivity)]
    have hmul_pow : (1 : ℝ) ≤ (((2 : ℝ) - 1) / 2) ^ (((2 : ℝ) - 1) / (3 - 1)) *
        (9 * (2 : ℝ) ^ 85 * D_2 ^ (2 : ℝ) * D ^ ((3 : ℝ) - 2) / V) ^ (1 / ((3 : ℝ) - 1)) := by
      rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num,
        show ((2 : ℝ) - 1) / ((3 : ℝ) - 1) = 1 / 2 by norm_num,
        show (1 : ℝ) / ((3 : ℝ) - 1) = 1 / 2 by norm_num,
        ← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.one_le_rpow hbase (by norm_num)
    have hg_inv := t8Gamma_inv_ge
    have hcoeff : (100 : ℝ) ≤ 2 * t8Gamma⁻¹ * ((3 : ℝ) / 2) * (2 * (3 - 1) / (3 - 2)) := by
      linarith [show (2 : ℝ) ^ 34 ≥ 100 by norm_num]
    calc (100 : ℝ) ≤ 2 * t8Gamma⁻¹ * ((3 : ℝ) / 2) * (2 * (3 - 1) / (3 - 2)) * 1 := by linarith
      _ ≤ 2 * t8Gamma⁻¹ * ((3 : ℝ) / 2) * (2 * (3 - 1) / (3 - 2)) *
            ((((2 : ℝ) - 1) / 2) ^ (((2 : ℝ) - 1) / (3 - 1)) *
              (9 * (2 : ℝ) ^ 85 * D_2 ^ (2 : ℝ) * D ^ ((3 : ℝ) - 2) / V) ^ (1 / ((3 : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left hmul_pow (by positivity)
      _ = _ := by ring
  have hrat : (2 : ℝ) ^ (4 : ℝ) ≤
      ((2 - 1) / 2 : ℝ) ^ (2 - 1 : ℝ) * D_2 ^ (2 : ℝ) * (1 / 2 : ℝ) / (V * D ^ (2 : ℝ)) := by
    have heq : ((2 - 1) / 2 : ℝ) ^ (2 - 1 : ℝ) * D_2 ^ (2 : ℝ) * (1 / 2 : ℝ) / (V * D ^ (2 : ℝ)) =
        (1 / 2 : ℝ) / linrateThreshold 2 V D D_2 := by
      rw [div_linrateThreshold (by norm_num : (2 : ℝ) ≤ 2)]; ring
    rw [heq, le_div_iff₀ hth_pos]
    nlinarith [hth_le, show (2 : ℝ) ^ (4 : ℝ) = 16 by norm_num]
  have hb1 : 1 - (2 / 3 : ℝ) *
      (((2 - 1) / 2 : ℝ) ^ (2 - 1 : ℝ) * D_2 ^ (2 : ℝ) * (1 / 2 : ℝ) / (V * D ^ (2 : ℝ))) ^
        ((3 - 2 : ℝ) / (2 * (3 - 1))) ≤ -1 / 3 := by
    have hpow := Real.rpow_le_rpow (by positivity) hrat (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul zero_le_two, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      at hpow
    rw [show (3 - 2 : ℝ) / (2 * (3 - 1)) = 1 / 4 by norm_num]
    linarith
  have hrat2 : (2 : ℝ) ^ (4 : ℝ) ≤
      (2 / (2 - 1 : ℝ)) ^ (2 - 1 : ℝ) * D_2 ^ (2 : ℝ) * (1 / 2 : ℝ) / (V * D ^ (2 : ℝ)) := by
    have hscale : ((2 - 1) / 2 : ℝ) ^ (2 - 1 : ℝ) ≤ (2 / (2 - 1 : ℝ)) ^ (2 - 1 : ℝ) := by
      norm_num
    exact hrat.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg hD2_pos.le _)) (by norm_num))
      (mul_nonneg hV_pos.le (Real.rpow_nonneg (by linarith) _)))
  have hb2 : 1 - (2 / 3 : ℝ) *
      ((2 / (2 - 1 : ℝ)) ^ (2 - 1 : ℝ) * D_2 ^ (2 : ℝ) * (1 / 2 : ℝ) / (V * D ^ (2 : ℝ))) ^
        ((3 - 2 : ℝ) / (2 * (3 - 1))) ≤ -1 / 3 := by
    have hpow := Real.rpow_le_rpow (by positivity) hrat2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul zero_le_two, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      at hpow
    rw [show (3 - 2 : ℝ) / (2 * (3 - 1)) = 1 / 4 by norm_num]
    linarith
  change _ ∧ _
  rw [show localDualNorm t8F t8X0 (gradient t8F t8X0) / ((9 / 10 : ℝ) * g₀) = 10 / 9 from hlog_eq]
  push_cast
  exact ⟨by nlinarith [t8_log_ten_ninths_le], by nlinarith [t8_log_ten_ninths_le]⟩

/-- Counterexample isolating the inverted `(s / (s - 1)) ^ (s - 1)` bracket factor in
Theorem 10 (`\label{th:linrate2}`, `UN.tex`, lines 1355–1358, `arXiv:2405.18926v2`) under exact
`levelSetDiam`, `bregmanMax`, `relativeSize`, repaired `γ⁻¹`, and
`ε ≤ linrateThreshold s V D D_s`. -/
theorem exists_counterexample_theorem_eight_inverted_bracket :
    ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x₀ x_star : EuclideanSpace ℝ (Fin d)) (k : ℕ) (q M_q s V D D_s γ ε δ : ℝ),
      IsLocalHolderSmoothQ f q M_q ∧ 0 < M_q ∧ IsMinOn f Set.univ x_star ∧
      D = levelSetDiam f x₀ ∧ HasBoundedLevelSet f x₀ D ∧
      V = bregmanMax f x₀ ∧ D_s = relativeSize f x₀ s ∧
      HasBoundedRelativeSize f x₀ s V D_s ∧
      HasBoundedHessianChange f (rnSeq f q M_q x₀) γ ∧
      s < q ∧ 1 ≤ k ∧ 0 < ε ∧ ε ≤ linrateThreshold s V D D_s ∧
      (∀ t ≤ k, ε ≤ f (rnSeq f q M_q x₀ t) - f x_star) ∧
      0 < δ ∧ (∀ t ≤ k, δ ≤ localDualNorm f (rnSeq f q M_q x₀ t)
        (gradient f (rnSeq f q M_q x₀ t))) ∧
      2 * γ⁻¹ * (q / s) * ((s - 1) / s) ^ ((s - 1) / (q - 1)) *
          (9 * M_q * D_s ^ s * D ^ (q - s) / V) ^ (1 / (q - 1)) * (s * (q - 1) / (q - s)) *
          (1 - (s / q) *
            ((s / (s - 1)) ^ (s - 1) * D_s ^ s * ε / (V * D ^ s)) ^ ((q - s) / (s * (q - 1)))) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) / δ) < (k : ℝ) := by
  let V := bregmanMax t8F t8X0
  let D := levelSetDiam t8F t8X0
  let D_2 := relativeSize t8F t8X0 2
  let ε := linrateThreshold 2 V D D_2
  let g₀ := localDualNorm t8F t8X0 (gradient t8F t8X0)
  obtain ⟨hD_ge, -, hD_bdd⟩ := t8F_levelSetDiam_bounds
  obtain ⟨hV_pos, -, -, -⟩ := t8F_bregmanMax_bounds
  obtain ⟨hrel, hD2_pos, hD2_sq, hth_pos, hth_le⟩ := t8F_relativeSize_two_bounds
  obtain ⟨hg0_ge, -⟩ := t8F_g0_bounds
  obtain ⟨hstep_f, hstep_g⟩ := t8F_rnSeq_one_bounds (q := 5 / 2) (M_q := (2 : ℝ) ^ 60)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨1, t8F, t8X0, 0, 1, 5 / 2, (2 : ℝ) ^ 60, 2, V, D, D_2, t8Gamma, ε, (9 / 10 : ℝ) * g₀,
    t8F_isLocalHolderSmoothQ_five_halves, by positivity, t8F_min, rfl, hD_bdd, rfl, rfl, hrel,
    t8F_hasBoundedHessianChange _, by norm_num, le_rfl, hth_pos, le_rfl,
    fun t ht ↦ (by linarith : ε ≤ 1 / 2).trans (hstep_f t ht),
    by positivity, hstep_g, ?_⟩
  have hlog_eq : g₀ / ((9 / 10 : ℝ) * g₀) = 10 / 9 := by
    field_simp [(by linarith : (0 : ℝ) < g₀).ne']
  have hpref : (1000 : ℝ) ≤
      2 * t8Gamma⁻¹ * ((5 / 2 : ℝ) / 2) * (((2 : ℝ) - 1) / 2) ^ (((2 : ℝ) - 1) / (5 / 2 - 1)) *
        (9 * (2 : ℝ) ^ 60 * D_2 ^ (2 : ℝ) * D ^ ((5 / 2 : ℝ) - 2) / V) ^
          (1 / ((5 / 2 : ℝ) - 1)) *
        (2 * (5 / 2 - 1) / (5 / 2 - 2)) := by
    have hD2_div : (1 : ℝ) ≤ D_2 ^ 2 / V := (one_le_div hV_pos).mpr (by nlinarith [hD2_sq, hV_pos])
    have hD_pow : (1 : ℝ) ≤ D ^ (1 / 2 : ℝ) := Real.one_le_rpow hD_ge (by norm_num)
    have hbase : (1 : ℝ) ≤ (1 / 2 : ℝ) * (9 * (2 : ℝ) ^ 60 * D_2 ^ (2 : ℝ) *
        D ^ ((5 / 2 : ℝ) - 2) / V) := by
      rw [Real.rpow_two, show (5 / 2 : ℝ) - 2 = 1 / 2 by norm_num]
      have : (1 / 2 : ℝ) * (9 * (2 : ℝ) ^ 60 * D_2 ^ 2 * D ^ (1 / 2 : ℝ) / V) =
          ((9 / 2 : ℝ) * (2 : ℝ) ^ 60) * (D_2 ^ 2 / V) * D ^ (1 / 2 : ℝ) := by ring
      rw [this]
      have h1 : (1 : ℝ) ≤ (9 / 2 : ℝ) * (2 : ℝ) ^ 60 := by norm_num
      nlinarith [mul_le_mul h1 hD2_div zero_le_one (by positivity)]
    have hmul_pow : (1 : ℝ) ≤ (((2 : ℝ) - 1) / 2) ^ (((2 : ℝ) - 1) / (5 / 2 - 1)) *
        (9 * (2 : ℝ) ^ 60 * D_2 ^ (2 : ℝ) * D ^ ((5 / 2 : ℝ) - 2) / V) ^
          (1 / ((5 / 2 : ℝ) - 1)) := by
      rw [show ((2 : ℝ) - 1) / 2 = 1 / 2 by norm_num,
        show ((2 : ℝ) - 1) / ((5 / 2 : ℝ) - 1) = 2 / 3 by norm_num,
        show (1 : ℝ) / ((5 / 2 : ℝ) - 1) = 2 / 3 by norm_num,
        ← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.one_le_rpow hbase (by norm_num)
    have hg_inv := t8Gamma_inv_ge
    have hcoeff : (1000 : ℝ) ≤
        2 * t8Gamma⁻¹ * ((5 / 2 : ℝ) / 2) * (2 * (5 / 2 - 1) / (5 / 2 - 2)) := by
      linarith [show (2 : ℝ) ^ 34 ≥ 1000 by norm_num]
    calc (1000 : ℝ) ≤ 2 * t8Gamma⁻¹ * ((5 / 2 : ℝ) / 2) * (2 * (5 / 2 - 1) / (5 / 2 - 2)) * 1 := by
          linarith
      _ ≤ 2 * t8Gamma⁻¹ * ((5 / 2 : ℝ) / 2) * (2 * (5 / 2 - 1) / (5 / 2 - 2)) *
            ((((2 : ℝ) - 1) / 2) ^ (((2 : ℝ) - 1) / (5 / 2 - 1)) *
              (9 * (2 : ℝ) ^ 60 * D_2 ^ (2 : ℝ) * D ^ ((5 / 2 : ℝ) - 2) / V) ^
                (1 / ((5 / 2 : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left hmul_pow (by positivity)
      _ = _ := by ring
  have harg : (2 / (2 - 1 : ℝ)) ^ (2 - 1 : ℝ) * D_2 ^ (2 : ℝ) * ε / (V * D ^ (2 : ℝ)) = 4 := by
    dsimp [ε]
    rw [linrateThreshold_def, show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_one,
      Real.rpow_two, Real.rpow_two]
    have hV_ne : V ≠ 0 := hV_pos.ne'
    have hD_ne : D ≠ 0 := (by linarith : (0 : ℝ) < D).ne'
    have hD2_ne : D_2 ≠ 0 := hD2_pos.ne'
    field_simp [hV_ne, hD_ne, hD2_ne]; ring
  have hbr : 1 - (2 / (5 / 2 : ℝ)) *
      ((2 / (2 - 1 : ℝ)) ^ (2 - 1 : ℝ) * D_2 ^ (2 : ℝ) * ε / (V * D ^ (2 : ℝ))) ^
        ((5 / 2 - 2 : ℝ) / (2 * (5 / 2 - 1))) ≤ -1 / 200 := by
    rw [harg, show (5 / 2 - 2 : ℝ) / (2 * (5 / 2 - 1)) = 1 / 6 by norm_num,
      show (2 / (5 / 2 : ℝ)) = 4 / 5 by norm_num]
    have h6 : ((201 / 160 : ℝ) ^ (6 : ℝ)) ≤ 4 := by norm_num
    have hpow := Real.rpow_le_rpow (by positivity) h6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_mul (by norm_num), show (6 : ℝ) * (1 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]
      at hpow
    linarith
  rw [show localDualNorm t8F t8X0 (gradient t8F t8X0) / ((9 / 10 : ℝ) * g₀) = 10 / 9 from hlog_eq]
  push_cast
  nlinarith [t8_log_ten_ninths_le]

/-- Counterexample refuting dropping Stage 1's `+ (q - 1)` term in the `s = q` limit of
Theorem 10 (`\label{th:linrate2}`, `UN.tex`, line 1363, `arXiv:2405.18926v2`) under exact
`levelSetDiam`, `bregmanMax`, and `relativeSize`. -/
theorem exists_counterexample_theorem_eight_limit_missing_stage_one :
    ∃ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (x₀ x_star : EuclideanSpace ℝ (Fin d)) (k : ℕ) (q M_q V D D_q γ ε δ : ℝ),
      IsLocalHolderSmoothQ f q M_q ∧ 0 < M_q ∧ IsMinOn f Set.univ x_star ∧
      D = levelSetDiam f x₀ ∧ HasBoundedLevelSet f x₀ D ∧
      V = bregmanMax f x₀ ∧ D_q = relativeSize f x₀ q ∧
      HasBoundedRelativeSize f x₀ q V D_q ∧
      HasBoundedHessianChange f (rnSeq f q M_q x₀) γ ∧
      1 ≤ k ∧ 0 < ε ∧ ε ≤ linrateThreshold q V D D_q ∧
      (∀ t ≤ k, ε ≤ f (rnSeq f q M_q x₀ t) - f x_star) ∧
      0 < δ ∧ (∀ t ≤ k, δ ≤ localDualNorm f (rnSeq f q M_q x₀ t)
        (gradient f (rnSeq f q M_q x₀ t))) ∧
      2 * γ⁻¹ * ((q - 1) / q) * (9 * M_q * D_q ^ q / V) ^ (1 / (q - 1)) *
          Real.log ((q / (q - 1)) ^ (q - 1) * (V * D ^ q / (D_q ^ q * ε))) +
        2 * Real.log (localDualNorm f x₀ (gradient f x₀) / δ) < (k : ℝ) := by
  let V := bregmanMax t8F t8X0
  let D := levelSetDiam t8F t8X0
  let D_2 := relativeSize t8F t8X0 2
  let ε := linrateThreshold 2 V D D_2
  let g₀ := localDualNorm t8F t8X0 (gradient t8F t8X0)
  obtain ⟨hD_ge, -, hD_bdd⟩ := t8F_levelSetDiam_bounds
  obtain ⟨hV_pos, -, -, -⟩ := t8F_bregmanMax_bounds
  obtain ⟨hrel, hD2_pos, -, hth_pos, hth_le⟩ := t8F_relativeSize_two_bounds
  obtain ⟨hg0_ge, -⟩ := t8F_g0_bounds
  obtain ⟨hstep_f, hstep_g⟩ := t8F_rnSeq_one_bounds (q := 2) (M_q := (2 : ℝ) ^ 35)
    le_rfl (by norm_num) le_rfl
  refine ⟨1, t8F, t8X0, 0, 1, 2, (2 : ℝ) ^ 35, V, D, D_2, t8Gamma, ε, (9 / 10 : ℝ) * g₀,
    t8F_isLocalHolderSmoothQ_two, by positivity, t8F_min, rfl, hD_bdd, rfl, rfl, hrel,
    t8F_hasBoundedHessianChange _, le_rfl, hth_pos, le_rfl,
    fun t ht ↦ (by linarith : ε ≤ 1 / 2).trans (hstep_f t ht),
    by positivity, hstep_g, ?_⟩
  have hlog_eq : g₀ / ((9 / 10 : ℝ) * g₀) = 10 / 9 := by
    field_simp [(by linarith : (0 : ℝ) < g₀).ne']
  have harg : (2 / (2 - 1 : ℝ)) ^ (2 - 1 : ℝ) * (V * D ^ (2 : ℝ) / (D_2 ^ (2 : ℝ) * ε)) = 1 := by
    dsimp [ε]
    rw [linrateThreshold_def, show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_one,
      Real.rpow_two, Real.rpow_two]
    have hV_ne : V ≠ 0 := hV_pos.ne'
    have hD_ne : D ≠ 0 := (by linarith : (0 : ℝ) < D).ne'
    have hD2_ne : D_2 ≠ 0 := hD2_pos.ne'
    field_simp [hV_ne, hD_ne, hD2_ne]
  rw [harg, Real.log_one, mul_zero, zero_add,
    show localDualNorm t8F t8X0 (gradient t8F t8X0) / ((9 / 10 : ℝ) * g₀) = 10 / 9 from hlog_eq]
  push_cast
  linarith [t8_log_ten_ninths_le]

end TheoremEightCounterexamples

end Papers.arxiv_2405_18926
