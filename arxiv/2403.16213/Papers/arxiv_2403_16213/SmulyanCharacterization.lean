module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Daher, "Caracterisation of Frechet
   differentiability norm for dual complex Banach spaces", arXiv:2403.16213,
   https://arxiv.org/abs/2403.16213v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16213.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.List.TFAE

import PaperLib.Analysis.NormedSpace.SeparableSmoothDual
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Analysis.Normed.Module.Dual.Goldstine

/-!
# Šmulian Characterization for Dual Complex Banach Spaces (`arXiv:2403.16213v1`)

Formalizes Theorem `\label{K}` and Corollary `\label{wq}` from Section 1 of Mohammad Daher,
*"Caracterisation of Fréchet differentiability norm for dual complex Banach spaces"*,
`arXiv:2403.16213v1` (`arXiv:2403.16213`), with positive (`lp (fun _ : ℕ ↦ ℂ) 2`) and negative
(`Fin 2 → ℂ`) non-vacuity witnesses under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16213.theorem_K`: Theorem `\label{K}` (`main.tex` lines 183–313), proved
  via phase-normalized `(u_n, v_n)` `(⇒)` and Goldstine `D_n`, `E_n` weak$^*$-neighborhoods `(⇐)`.
* `Papers.arxiv_2403_16213.isFrechetDiffBanach_strongDual_iff_isPointwiseStronglySmooth`,
  `Papers.arxiv_2403_16213.isFrechetDiffBanach_strongDual_iff_dualSeqAlmostNorming`,
  `Papers.arxiv_2403_16213.corollary_wq`: Corollary `\label{wq}` (`List.TFAE`, lines 317–330).
* `Papers.arxiv_2403_16213.isFrechetDiffBanach_strongDual_lp_two_complex`,
  `Papers.arxiv_2403_16213.isPointwiseStronglySmooth_strongDual_lp_two_complex`,
  `Papers.arxiv_2403_16213.dualSeqAlmostNorming_lp_two_complex`: positive Hilbert witnesses.
* `Papers.arxiv_2403_16213.not_isFrechetDiffBanach_strongDual_pi_fin_two_complex`,
  `Papers.arxiv_2403_16213.not_isPointwiseStronglySmooth_strongDual_pi_fin_two_complex`,
  `Papers.arxiv_2403_16213.not_dualSeqAlmostNorming_pi_fin_two_complex`: negative witnesses.

## Source correspondence

- Source preprint: `main.tex` (`arXiv:2403.16213v1`, submitted
  2024-03-24).
- `\label{K}` (`main.tex` lines 183–313): `theorem_K`.
- `\label{wq}` (`main.tex` lines 317–330): `corollary_wq`,
  `isFrechetDiffBanach_strongDual_iff_isPointwiseStronglySmooth`,
  `isFrechetDiffBanach_strongDual_iff_dualSeqAlmostNorming`.

## Formalization Notes

None (minor notational slips—writing `u_n` for `u_n^*` in `\eqref{LL}` and normalizing the
Goldstine unit-ball sequences `x_n, y_n` onto `S_X`—are handled via standard typing).
-/

public section

open Filter Metric NormedSpace
open scoped Topology

namespace Papers.arxiv_2403_16213

section TheoremK

private lemma dualSeqAlmostNorming_of_isPointwiseStronglySmooth
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hPSS : IsPointwiseStronglySmooth ℂ (StrongDual ℂ X)) : DualSeqAlmostNorming ℂ X := by
  rw [dualSeqAlmostNorming_def]
  intro f g x' hf hg hx' hfx hgx
  obtain ⟨x'', ⟨_, _, hx''_exp⟩, _⟩ :=
    (isPointwiseStronglySmooth_def ℂ (StrongDual ℂ X)).mp hPSS x' hx'
  let J := inclusionInDoubleDualLi ℂ (E := X)
  let lam : ℕ → ℂ := fun n ↦ (‖x' (f n)‖ : ℂ) / x' (f n)
  let mu : ℕ → ℂ := fun n ↦ (‖x' (g n)‖ : ℂ) / x' (g n)
  let u : ℕ → X := fun n ↦ lam n • f n
  let v : ℕ → X := fun n ↦ mu n • g n
  have hnorm_f : Tendsto (fun n ↦ ‖x' (f n)‖) atTop (𝓝 1) := by
    simpa [Function.comp_def] using continuous_norm.continuousAt.tendsto.comp hfx
  have hnorm_g : Tendsto (fun n ↦ ‖x' (g n)‖) atTop (𝓝 1) := by
    simpa [Function.comp_def] using continuous_norm.continuousAt.tendsto.comp hgx
  have hlam : Tendsto lam atTop (𝓝 1) := by
    have hnum : Tendsto (fun n ↦ (‖x' (f n)‖ : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      simpa [Function.comp_def, Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hnorm_f
    have hdiv := hnum.div hfx one_ne_zero; rw [div_one] at hdiv; exact hdiv
  have hmu : Tendsto mu atTop (𝓝 1) := by
    have hnum : Tendsto (fun n ↦ (‖x' (g n)‖ : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      simpa [Function.comp_def, Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hnorm_g
    have hdiv := hnum.div hgx one_ne_zero; rw [div_one] at hdiv; exact hdiv
  have huv : Tendsto (fun n ↦ ‖u n - v n‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hexp⟩ := hx''_exp (ε / 2) (half_pos hε)
    obtain ⟨Nf, hNf⟩ := eventually_atTop.mp
      ((tendsto_order.1 hnorm_f).1 (max (1 - δ) 0) (max_lt (by linarith) zero_lt_one))
    obtain ⟨Ng, hNg⟩ := eventually_atTop.mp
      ((tendsto_order.1 hnorm_g).1 (max (1 - δ) 0) (max_lt (by linarith) zero_lt_one))
    refine ⟨max Nf Ng, fun n hn ↦ ?_⟩
    have hf_gt := hNf n ((le_max_left _ _).trans hn)
    have hg_gt := hNg n ((le_max_right _ _).trans hn)
    have hf_pos : 0 < ‖x' (f n)‖ := (le_max_right (1 - δ) 0).trans_lt hf_gt
    have hg_pos : 0 < ‖x' (g n)‖ := (le_max_right (1 - δ) 0).trans_lt hg_gt
    have hlam_norm : ‖lam n‖ = 1 := by
      dsimp [lam]; rw [norm_div, Complex.norm_real, norm_norm, div_self hf_pos.ne']
    have hmu_norm : ‖mu n‖ = 1 := by
      dsimp [mu]; rw [norm_div, Complex.norm_real, norm_norm, div_self hg_pos.ne']
    have hu_norm : ‖u n‖ = 1 := by rw [norm_smul, hlam_norm, hf n, mul_one]
    have hv_norm : ‖v n‖ = 1 := by rw [norm_smul, hmu_norm, hg n, mul_one]
    have hJux : J (u n) x' = (‖x' (f n)‖ : ℂ) := by
      change x' (lam n • f n) = _
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (norm_pos_iff.mp hf_pos)]
    have hJvx : J (v n) x' = (‖x' (g n)‖ : ℂ) := by
      change x' (mu n • g n) = _
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (norm_pos_iff.mp hg_pos)]
    have hJu_lt := hexp (J (u n)) (by rw [J.norm_map, hu_norm]) ‖x' (f n)‖ hJux
      ((le_max_left (1 - δ) 0).trans_lt hf_gt)
    have hJv_lt := hexp (J (v n)) (by rw [J.norm_map, hv_norm]) ‖x' (g n)‖ hJvx
      ((le_max_left (1 - δ) 0).trans_lt hg_gt)
    have huv_lt : ‖u n - v n‖ < ε := by
      calc ‖u n - v n‖ = ‖J (u n - v n)‖ := (J.norm_map _).symm
        _ = ‖(J (u n) - x'') + (x'' - J (v n))‖ := by rw [map_sub, sub_add_sub_cancel]
        _ ≤ ‖J (u n) - x''‖ + ‖x'' - J (v n)‖ := norm_add_le _ _
        _ = ‖x'' - J (u n)‖ + ‖x'' - J (v n)‖ := by rw [norm_sub_rev]
        _ < ε / 2 + ε / 2 := add_lt_add hJu_lt hJv_lt
        _ = ε := add_halves ε
    simpa [Real.dist_eq] using huv_lt
  have hv_le : ∀ n, ‖v n‖ ≤ 1 := fun n ↦ by
    by_cases h0 : x' (g n) = 0
    · simp [v, mu, h0]
    · have hmn : ‖mu n‖ = 1 := by
        dsimp [mu]
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h0)]
      rw [norm_smul, hmn, hg n, mul_one]
  have hbound : ∀ᶠ n in atTop,
      ‖f n - g n‖ ≤ ‖(lam n)⁻¹‖ * ‖u n - v n‖ + ‖(lam n)⁻¹ - (mu n)⁻¹‖ := by
    filter_upwards [hlam.eventually_ne one_ne_zero, hmu.eventually_ne one_ne_zero] with n hln hmn
    have hfn : f n = (lam n)⁻¹ • u n := by simp [u, smul_smul, inv_mul_cancel₀ hln]
    have hgn : g n = (mu n)⁻¹ • v n := by simp [v, smul_smul, inv_mul_cancel₀ hmn]
    have hdecomp : f n - g n = (lam n)⁻¹ • (u n - v n) + ((lam n)⁻¹ - (mu n)⁻¹) • v n := by
      rw [hfn, hgn, smul_sub, sub_smul]; abel
    calc ‖f n - g n‖
        ≤ ‖(lam n)⁻¹ • (u n - v n)‖ + ‖((lam n)⁻¹ - (mu n)⁻¹) • v n‖ := by
          rw [hdecomp]; exact norm_add_le _ _
      _ = ‖(lam n)⁻¹‖ * ‖u n - v n‖ + ‖(lam n)⁻¹ - (mu n)⁻¹‖ * ‖v n‖ := by
          rw [norm_smul, norm_smul]
      _ ≤ ‖(lam n)⁻¹‖ * ‖u n - v n‖ + ‖(lam n)⁻¹ - (mu n)⁻¹‖ := by
          gcongr; exact mul_le_of_le_one_right (norm_nonneg _) (hv_le n)
  have hlim_rhs : Tendsto
      (fun n ↦ ‖(lam n)⁻¹‖ * ‖u n - v n‖ + ‖(lam n)⁻¹ - (mu n)⁻¹‖) atTop (𝓝 0) := by
    have hlam_inv : Tendsto (fun n ↦ (lam n)⁻¹) atTop (𝓝 1) := by
      simpa using hlam.inv₀ one_ne_zero
    have hmu_inv : Tendsto (fun n ↦ (mu n)⁻¹) atTop (𝓝 1) := by
      simpa using hmu.inv₀ one_ne_zero
    have hnorm_inv : Tendsto (fun n ↦ ‖(lam n)⁻¹‖) atTop (𝓝 1) := by
      simpa [Function.comp_def] using continuous_norm.continuousAt.tendsto.comp hlam_inv
    have hdiff_inv : Tendsto (fun n ↦ ‖(lam n)⁻¹ - (mu n)⁻¹‖) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ (lam n)⁻¹ - (mu n)⁻¹) atTop (𝓝 0) := by
        simpa using hlam_inv.sub hmu_inv
      simpa [Function.comp_def] using continuous_norm.continuousAt.tendsto.comp h0
    simpa using (hnorm_inv.mul huv).add hdiff_inv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Eventually.of_forall fun n ↦ norm_nonneg _) hbound

private lemma exists_mem_closedBall_weakStar_nbhd
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (ψ : StrongDual ℂ (StrongDual ℂ X)) (hψ : ‖ψ‖ ≤ 1)
    (a u : StrongDual ℂ X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z ∈ closedBall (0 : X) 1,
      let φ := inclusionInDoubleDualWeak ℂ X (toWeakSpace ℂ X z)
      ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧ ‖φ a - ψ a‖ < δ ∧ ‖φ u - ψ u‖ < δ := by
  have hmem : StrongDual.toWeakDual ψ ∈
      closure (inclusionInDoubleDualWeak ℂ X '' (toWeakSpace ℂ X '' closedBall 0 1)) := by
    rw [closure_image_inclusionInDoubleDualWeak_closedBall_zero_one, Set.mem_preimage,
      StrongDual.toStrongDual_toWeakDual]
    exact (mem_closedBall_zero_iff (E := StrongDual ℂ (StrongDual ℂ X))).2 hψ
  let U : Set (WeakDual ℂ (StrongDual ℂ X)) := {φ | ‖φ a - ψ a‖ < δ ∧ ‖φ u - ψ u‖ < δ}
  have hU : IsOpen U :=
    (isOpen_lt ((WeakDual.eval_continuous a).sub continuous_const).norm continuous_const).inter
      (isOpen_lt ((WeakDual.eval_continuous u).sub continuous_const).norm continuous_const)
  have hψU : StrongDual.toWeakDual ψ ∈ U := by simp [U, hδ]
  obtain ⟨_, ⟨ha_lt, hu_lt⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_closure_iff.1 hmem U hU hψU
  refine ⟨z, hz, ?_, ha_lt, hu_lt⟩
  rw [inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
    StrongDual.toStrongDual_toWeakDual]
  exact (double_dual_bound ℂ X z).trans (mem_closedBall_zero_iff.1 hz)

private noncomputable def sphereNormalize {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (w₀ : X) (z : ℕ → X) (n : ℕ) : X :=
  if ‖z n‖ = 0 then w₀ else ‖z n‖⁻¹ • z n

private lemma sphereNormalize_spec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (a' : StrongDual ℂ X) (ha' : ‖a'‖ = 1) (w₀ : X) (hw₀ : ‖w₀‖ = 1)
    (z : ℕ → X) (hz_norm : ∀ n, ‖z n‖ ≤ 1) (haz : Tendsto (fun n ↦ a' (z n)) atTop (𝓝 1)) :
    (∀ n, ‖sphereNormalize w₀ z n‖ = 1) ∧
      Tendsto (fun n ↦ a' (sphereNormalize w₀ z n)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ‖sphereNormalize w₀ z n - z n‖) atTop (𝓝 0) := by
  have hz_tend : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ ‖a' (z n)‖) atTop (𝓝 1) := by
      simpa [Function.comp_def] using continuous_norm.continuousAt.tendsto.comp haz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun n ↦ by simpa [ha'] using a'.le_opNorm (z n)) hz_norm
  have hz_pos : ∀ᶠ n in atTop, 0 < ‖z n‖ := (tendsto_order.1 hz_tend).1 0 zero_lt_one
  have hnorm : ∀ n, ‖sphereNormalize w₀ z n‖ = 1 := fun n ↦ by
    dsimp [sphereNormalize]
    by_cases h0 : ‖z n‖ = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), hw₀]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ h0]
  refine ⟨hnorm, ?_, ?_⟩
  · have hinv : Tendsto (fun n ↦ (‖z n‖ : ℂ)⁻¹) atTop (𝓝 1) := by
      simpa [Function.comp_def, Complex.ofReal_one] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hz_tend).inv₀
          (Complex.ofReal_ne_zero.mpr one_ne_zero)
    have hmul : Tendsto (fun n ↦ (‖z n‖ : ℂ)⁻¹ * a' (z n)) atTop (𝓝 1) := by
      simpa using hinv.mul haz
    refine hmul.congr' ?_
    filter_upwards [hz_pos] with n hn
    dsimp [sphereNormalize]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne'), ← Complex.coe_smul, map_smul,
      smul_eq_mul, Complex.ofReal_inv]
  · refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hz_tend :
        Tendsto (fun n ↦ 1 - ‖z n‖) atTop (𝓝 0)).congr' ?_
    filter_upwards [hz_pos] with n hn
    have hdiff : sphereNormalize w₀ z n - z n = (1 - ‖z n‖) • sphereNormalize w₀ z n := by
      dsimp [sphereNormalize]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne'), smul_smul]
      have h1 : (1 - ‖z n‖) * ‖z n‖⁻¹ = ‖z n‖⁻¹ - 1 := by field_simp [hn.ne']
      rw [h1, sub_smul, one_smul]
    rw [hdiff, norm_smul, hnorm n, mul_one, Real.norm_of_nonneg (by linarith [hz_norm n])]

private lemma tendsto_zero_of_norm_lt_inv {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    (hf : ∀ n, ‖f n‖ < 1 / ((n : ℝ) + 1)) : Tendsto f atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) (fun n ↦ (hf n).le)

private lemma isPointwiseStronglySmooth_of_dualSeqAlmostNorming
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hDual : DualSeqAlmostNorming ℂ X) : IsPointwiseStronglySmooth ℂ (StrongDual ℂ X) := by
  rw [dualSeqAlmostNorming_def] at hDual
  rw [isPointwiseStronglySmooth_def]
  intro a' ha'
  obtain ⟨a'', ha''_norm_le, ha''_a'⟩ := exists_dual_vector'' ℂ a'
  rw [ha', RCLike.ofReal_one] at ha''_a'
  have ha''_norm : ‖a''‖ = 1 := le_antisymm ha''_norm_le <| by
    calc (1 : ℝ) = ‖a'' a'‖ := by simp [ha''_a']
      _ ≤ ‖a''‖ * ‖a'‖ := a''.le_opNorm a'
      _ = ‖a''‖ := by rw [ha', mul_one]
  have ha''_exp : ∀ ε > 0, ∃ δ > 0, ∀ y'' : StrongDual ℂ (StrongDual ℂ X), ‖y''‖ ≤ 1 →
      ∀ r : ℝ, y'' a' = (r : ℂ) → 1 - δ < r → ‖a'' - y''‖ < ε := by
    by_contra! hnot
    obtain ⟨ε, hε, hcounter⟩ := hnot
    have hchoose : ∀ n : ℕ, ∃ x'' : StrongDual ℂ (StrongDual ℂ X), ‖x''‖ ≤ 1 ∧
        ∃ r : ℝ, x'' a' = (r : ℂ) ∧ 1 - 1 / ((n : ℝ) + 1) < r ∧ ε ≤ ‖x'' - a''‖ := fun n ↦ by
      obtain ⟨x'', hx''_norm, r, hx''_eq, hr_gt, hx''_dist⟩ :=
        hcounter (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨x'', hx''_norm, r, hx''_eq, hr_gt, by rwa [norm_sub_rev]⟩
    choose x'' hx''_norm r hx''_eq hx''_gt hx''_dist using hchoose
    have hu_choose : ∀ n : ℕ, ∃ u : StrongDual ℂ X,
        ‖u‖ ≤ 1 ∧ 3 * ε / 4 ≤ RCLike.re ((x'' n - a'') u) := fun n ↦ by
      obtain ⟨u, hu_norm, hu_re⟩ :=
        StrongDual.exists_norm_le_one_re_ge (x'' n - a'') (by positivity : 0 < ε / 4)
      exact ⟨u, hu_norm, by linarith [hx''_dist n]⟩
    choose u hu_norm hu_re using hu_choose
    let D (n : ℕ) : Set (WeakDual ℂ (StrongDual ℂ X)) :=
      {φ | ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧
        ‖φ a' - 1‖ < 1 / ((n : ℝ) + 1) ∧ ‖φ (u n) - a'' (u n)‖ < 1 / ((n : ℝ) + 1)}
    let E (n : ℕ) : Set (WeakDual ℂ (StrongDual ℂ X)) :=
      {φ | ‖WeakDual.toStrongDual φ‖ ≤ 1 ∧
        ‖φ a' - x'' n a'‖ < 1 / ((n : ℝ) + 1) ∧ ‖φ (u n) - x'' n (u n)‖ < 1 / ((n : ℝ) + 1)}
    have hx_raw_choose : ∀ n : ℕ, ∃ x ∈ closedBall (0 : X) 1,
        inclusionInDoubleDualWeak ℂ X (toWeakSpace ℂ X x) ∈ D n := fun n ↦ by
      simpa [D, ha''_a'] using exists_mem_closedBall_weakStar_nbhd a'' ha''_norm_le a' (u n)
        (δ := 1 / ((n : ℝ) + 1)) (by positivity)
    have hy_raw_choose : ∀ n : ℕ, ∃ y ∈ closedBall (0 : X) 1,
        inclusionInDoubleDualWeak ℂ X (toWeakSpace ℂ X y) ∈ E n :=
      fun n ↦ exists_mem_closedBall_weakStar_nbhd (x'' n) (hx''_norm n) a' (u n)
        (δ := 1 / ((n : ℝ) + 1)) (by positivity)
    choose x_raw hx_raw_ball hx_raw_D using hx_raw_choose
    choose y_raw hy_raw_ball hy_raw_E using hy_raw_choose
    have hx_raw_norm : ∀ n, ‖x_raw n‖ ≤ 1 := fun n ↦ mem_closedBall_zero_iff.1 (hx_raw_ball n)
    have hy_raw_norm : ∀ n, ‖y_raw n‖ ≤ 1 := fun n ↦ mem_closedBall_zero_iff.1 (hy_raw_ball n)
    have hX : Tendsto (fun n ↦ a' (x_raw n)) atTop (𝓝 1) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr <| tendsto_zero_of_norm_lt_inv fun n ↦ by
        simpa [D, inclusionInDoubleDualWeak_apply] using (hx_raw_D n).2.1
    have hB : Tendsto (fun n ↦ u n (x_raw n) - a'' (u n)) atTop (𝓝 0) :=
      tendsto_zero_of_norm_lt_inv fun n ↦ by
        simpa [D, inclusionInDoubleDualWeak_apply] using (hx_raw_D n).2.2
    have hKU : Tendsto (fun n ↦ a' (y_raw n) - x'' n a') atTop (𝓝 0) :=
      tendsto_zero_of_norm_lt_inv fun n ↦ by
        simpa [E, inclusionInDoubleDualWeak_apply] using (hy_raw_E n).2.1
    have hH : Tendsto (fun n ↦ u n (y_raw n) - x'' n (u n)) atTop (𝓝 0) :=
      tendsto_zero_of_norm_lt_inv fun n ↦ by
        simpa [E, inclusionInDoubleDualWeak_apply] using (hy_raw_E n).2.2
    have hr_le : ∀ n : ℕ, r n ≤ 1 := fun n ↦ by
      calc r n = Complex.re (r n : ℂ) := (Complex.ofReal_re (r n)).symm
        _ ≤ ‖(r n : ℂ)‖ := Complex.re_le_norm _
        _ = ‖x'' n a'‖ := by rw [hx''_eq n]
        _ ≤ ‖x'' n‖ * ‖a'‖ := (x'' n).le_opNorm a'
        _ ≤ 1 * 1 := mul_le_mul (hx''_norm n) ha'.le (norm_nonneg a') zero_le_one
        _ = 1 := one_mul 1
    have hDF : Tendsto (fun n ↦ x'' n a') atTop (𝓝 1) := by
      have hr_tend : Tendsto r atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
          (fun n ↦ (hx''_gt n).le) hr_le
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          tendsto_one_div_add_atTop_nhds_zero_nat
      have heq : (fun n ↦ x'' n a') = fun n ↦ (r n : ℂ) := funext hx''_eq
      rw [heq]
      simpa [Function.comp_def, Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend
    have hO : Tendsto (fun n ↦ a' (y_raw n)) atTop (𝓝 1) := by
      have heq : (fun n ↦ a' (y_raw n)) = fun n ↦ (a' (y_raw n) - x'' n a') + x'' n a' := by
        ext n; ring
      rw [heq]; simpa using hKU.add hDF
    have hx0_pos : 0 < ‖x_raw 0‖ := by
      have h1 : 1 - ‖a' (x_raw 0)‖ ≤ ‖a' (x_raw 0) - 1‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le (1 : ℂ) (a' (x_raw 0))
      have h2 : ‖a' (x_raw 0)‖ ≤ ‖x_raw 0‖ := by simpa [ha'] using a'.le_opNorm (x_raw 0)
      have h3 : ‖a' (x_raw 0) - 1‖ < 1 := by
        simpa [D, inclusionInDoubleDualWeak_apply] using (hx_raw_D 0).2.1
      linarith
    let w₀ : X := ‖x_raw 0‖⁻¹ • x_raw 0
    have hw₀ : ‖w₀‖ = 1 := by simp [w₀, norm_smul, inv_mul_cancel₀ hx0_pos.ne']
    let x_seq := sphereNormalize w₀ x_raw
    let y_seq := sphereNormalize w₀ y_raw
    obtain ⟨hx_seq_norm, hax_seq, hxx_zero⟩ :=
      sphereNormalize_spec a' ha' w₀ hw₀ x_raw hx_raw_norm hX
    obtain ⟨hy_seq_norm, hay_seq, hyy_zero⟩ :=
      sphereNormalize_spec a' ha' w₀ hw₀ y_raw hy_raw_norm hO
    have hseq_zero : Tendsto (fun n ↦ ‖x_seq n - y_seq n‖) atTop (𝓝 0) :=
      hDual x_seq y_seq a' hx_seq_norm hy_seq_norm ha' hax_seq hay_seq
    have hraw_zero : Tendsto (fun n ↦ ‖x_raw n - y_raw n‖) atTop (𝓝 0) := by
      have hle : ∀ n, ‖x_raw n - y_raw n‖ ≤
          ‖x_seq n - x_raw n‖ + ‖x_seq n - y_seq n‖ + ‖y_seq n - y_raw n‖ := fun n ↦ by
        calc ‖x_raw n - y_raw n‖
            = ‖(x_raw n - x_seq n) + (x_seq n - y_seq n) + (y_seq n - y_raw n)‖ := by
              congr 1; abel
          _ ≤ ‖(x_raw n - x_seq n) + (x_seq n - y_seq n)‖ + ‖y_seq n - y_raw n‖ :=
              norm_add_le _ _
          _ ≤ (‖x_raw n - x_seq n‖ + ‖x_seq n - y_seq n‖) + ‖y_seq n - y_raw n‖ := by
              gcongr; exact norm_add_le _ _
          _ = ‖x_seq n - x_raw n‖ + ‖x_seq n - y_seq n‖ + ‖y_seq n - y_raw n‖ := by
              rw [norm_sub_rev (x_raw n) (x_seq n)]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (hxx_zero.add hseq_zero).add hyy_zero) (fun _ ↦ norm_nonneg _) hle
    have hB_ev :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hB).eventually_lt_const (by positivity : 0 < ε / 8)
    have hH_ev :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hH).eventually_lt_const (by positivity : 0 < ε / 8)
    have hraw_low : ∀ᶠ n in atTop, ε / 2 ≤ ‖x_raw n - y_raw n‖ := by
      filter_upwards [hB_ev, hH_ev] with n hBn hHn
      have hre : 3 * ε / 4 ≤ ‖x'' n (u n) - a'' (u n)‖ := by
        simpa using (hu_re n).trans (RCLike.re_le_norm _)
      have htri : ‖x'' n (u n) - a'' (u n)‖ ≤
          ‖u n (x_raw n) - a'' (u n)‖ + ‖u n (x_raw n - y_raw n)‖ +
            ‖u n (y_raw n) - x'' n (u n)‖ := by
        calc ‖x'' n (u n) - a'' (u n)‖
            = ‖(u n (x_raw n) - a'' (u n)) - u n (x_raw n - y_raw n) -
                (u n (y_raw n) - x'' n (u n))‖ := by rw [map_sub]; congr 1; ring
          _ ≤ ‖(u n (x_raw n) - a'' (u n)) - u n (x_raw n - y_raw n)‖ +
                ‖u n (y_raw n) - x'' n (u n)‖ := norm_sub_le _ _
          _ ≤ (‖u n (x_raw n) - a'' (u n)‖ + ‖u n (x_raw n - y_raw n)‖) +
                ‖u n (y_raw n) - x'' n (u n)‖ := by gcongr; exact norm_sub_le _ _
      have hu_pair : ‖u n (x_raw n - y_raw n)‖ ≤ ‖x_raw n - y_raw n‖ :=
        ((u n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hu_norm n))
      linarith
    have hle0 : ε / 2 ≤ 0 := ge_of_tendsto hraw_zero hraw_low
    linarith
  refine ⟨a'', ⟨ha''_norm, ha''_a', ha''_exp⟩, fun b'' ⟨hb''_norm, hb''_a', _⟩ ↦ ?_⟩
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hdist⟩ := ha''_exp ε hε
  rw [zero_add, norm_sub_rev]
  exact (hdist b'' hb''_norm.le 1 (by simp [hb''_a']) (by linarith)).le

/-- For every complex normed space `X` (in particular every complex Banach space),
`IsPointwiseStronglySmooth ℂ (StrongDual ℂ X)` holds if and only if `DualSeqAlmostNorming ℂ X`
holds. -/
theorem theorem_K (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    IsPointwiseStronglySmooth ℂ (StrongDual ℂ X) ↔ DualSeqAlmostNorming ℂ X :=
  ⟨dualSeqAlmostNorming_of_isPointwiseStronglySmooth,
   isPointwiseStronglySmooth_of_dualSeqAlmostNorming⟩

end TheoremK

section CorollaryWq

/-- Equivalence between Fréchet differentiability of the dual norm and pointwise strong-exposure
smoothness of `StrongDual ℂ X`. -/
theorem isFrechetDiffBanach_strongDual_iff_isPointwiseStronglySmooth (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] :
    IsFrechetDiffBanach (StrongDual ℂ X) ↔ IsPointwiseStronglySmooth ℂ (StrongDual ℂ X) :=
  (isPointwiseStronglySmooth_iff_isFrechetDiffBanach ℂ (StrongDual ℂ X)).symm

/-- Equivalence between Fréchet differentiability of the dual norm and `DualSeqAlmostNorming`. -/
theorem isFrechetDiffBanach_strongDual_iff_dualSeqAlmostNorming (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℂ X] :
    IsFrechetDiffBanach (StrongDual ℂ X) ↔ DualSeqAlmostNorming ℂ X :=
  (isFrechetDiffBanach_strongDual_iff_isPointwiseStronglySmooth X).trans (theorem_K X)

/-- Three-way equivalence for the strong dual of a complex normed space `X` (in particular any
complex Banach space): Fréchet differentiability of `StrongDual ℂ X`, `DualSeqAlmostNorming ℂ X`,
and `IsPointwiseStronglySmooth ℂ (StrongDual ℂ X)`. -/
theorem corollary_wq (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] :
    List.TFAE
      [IsFrechetDiffBanach (StrongDual ℂ X), DualSeqAlmostNorming ℂ X,
       IsPointwiseStronglySmooth ℂ (StrongDual ℂ X)] := by
  tfae_have 1 ↔ 3 := isFrechetDiffBanach_strongDual_iff_isPointwiseStronglySmooth X
  tfae_have 3 ↔ 2 := theorem_K X
  tfae_finish

end CorollaryWq

section Witnesses

/-- Positive witness: `StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` has a Fréchet differentiable norm. -/
theorem isFrechetDiffBanach_strongDual_lp_two_complex :
    IsFrechetDiffBanach (StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  (isFrechetDiffBanach_iff_isFrechetSmoothNorm (StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2))).mpr
    (NormedSpace.isFrechetSmoothNorm_strongDual_lp_two ℂ ℕ)

/-- Positive witness: `StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)` is pointwise strongly smooth. -/
theorem isPointwiseStronglySmooth_strongDual_lp_two_complex :
    IsPointwiseStronglySmooth ℂ (StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  (isFrechetDiffBanach_strongDual_iff_isPointwiseStronglySmooth _).mp
    isFrechetDiffBanach_strongDual_lp_two_complex

/-- Positive witness: `lp (fun _ : ℕ ↦ ℂ) 2` satisfies `DualSeqAlmostNorming`. -/
theorem dualSeqAlmostNorming_lp_two_complex :
    DualSeqAlmostNorming ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  (theorem_K (lp (fun _ : ℕ ↦ ℂ) 2)).mp isPointwiseStronglySmooth_strongDual_lp_two_complex

/-- Negative witness: `StrongDual ℂ (Fin 2 → ℂ)` does not have a Fréchet differentiable norm. -/
theorem not_isFrechetDiffBanach_strongDual_pi_fin_two_complex :
    ¬ IsFrechetDiffBanach (StrongDual ℂ (Fin 2 → ℂ)) := fun hF ↦
  let _ : NormedSpace.IsFrechetSmoothNorm (StrongDual ℂ (Fin 2 → ℂ)) :=
    (isFrechetDiffBanach_iff_isFrechetSmoothNorm (StrongDual ℂ (Fin 2 → ℂ))).mp hF
  NormedSpace.not_isSmoothNorm_strongDual_pi_fin_two ℂ
    (NormedSpace.IsFrechetSmoothNorm.toIsSmoothNorm (E := StrongDual ℂ (Fin 2 → ℂ)))

/-- Negative witness: `StrongDual ℂ (Fin 2 → ℂ)` is not pointwise strongly smooth. -/
theorem not_isPointwiseStronglySmooth_strongDual_pi_fin_two_complex :
    ¬ IsPointwiseStronglySmooth ℂ (StrongDual ℂ (Fin 2 → ℂ)) := fun hP ↦
  not_isFrechetDiffBanach_strongDual_pi_fin_two_complex
    ((isFrechetDiffBanach_strongDual_iff_isPointwiseStronglySmooth (Fin 2 → ℂ)).mpr hP)

/-- Negative witness: `Fin 2 → ℂ` does not satisfy `DualSeqAlmostNorming`. -/
theorem not_dualSeqAlmostNorming_pi_fin_two_complex :
    ¬ DualSeqAlmostNorming ℂ (Fin 2 → ℂ) := fun hD ↦
  not_isPointwiseStronglySmooth_strongDual_pi_fin_two_complex ((theorem_K (Fin 2 → ℂ)).mpr hD)

end Witnesses

end Papers.arxiv_2403_16213

end
