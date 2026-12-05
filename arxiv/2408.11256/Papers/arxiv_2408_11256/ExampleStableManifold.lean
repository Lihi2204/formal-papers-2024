module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hyperbolic.LocalInvariantManifold
public import Papers.arxiv_2408_11256.Examples
public import Papers.arxiv_2408_11256.FixedPointClassification
public import Papers.arxiv_2408_11256.Prelims
public import Papers.arxiv_2408_11256.StableManifoldRegularity

import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Local Stable Manifold of `H_{5, 0, -0.1}` and Theorem 1.4 (c)

Formalization of Proposition 7.1 (`\label{prop:stable manifold}`, `BF_greens.tex` lines 865–898)
and the combined Theorem 1.4 (c) (`\label{thm:examples}` (c)) of Broderius and Fletcher, *An
analogue of Green's functions for quasiregular maps* (`arXiv:2408.11256`), under standard Lean
axioms (see `Examples` for `qrQuad_five_real_conj` and `exists_saddle_fixedPt_forall`):

- `fiveSaddlePt` & `saddleFixedPt_five`: explicit saddle fixed point
  $z_0 = \frac{1 + \sqrt{11}}{50}$ with eigenvalues $\frac{1 + \sqrt{11}}{5} \in (0, 1)$ and
  $1 + \sqrt{11} > 1$.
- `prop_stable_manifold`: Proposition 7.1 (`\label{prop:stable manifold}`, `BF_greens.tex`
  line 877), constructing an open rectangle $\mathcal{N} \ni z_0$ and a regular $C^\infty$ local
  stable curve $W^S = \gamma((-R, R))$ (`ContDiffOn ℝ ∞`, where `(∞ : ℕ∞)` denotes $C^\infty$
  smoothness in Mathlib) passing vertically through $z_0$ ($\gamma(0) = z_0$, $\gamma'(0) = i$,
  $\gamma'(s) \neq 0$, and $H_{5,0,-0.1}^n(\gamma(s)) \to z_0$), and proving both
  $\mathrm{comp}_{z_0}(BO(H_{5, 0, -0.1}) \cap \mathcal{N}) = W^S$ and
  $\mathrm{comp}_{z_0}(BO(H_{5, 0, -0.1})) \cap \mathcal{N} = W^S$.
- `theorem_1_4_c`: Theorem 1.4 (c) (`\label{thm:examples}` (c), `BF_greens.tex` line 183).
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology Metric
open scoped ComplexConjugate NNReal ContDiff

/-! ### Theorem 1.4 (c) (Part 2) & Proposition 7.1: `H_{5, 0, -0.1}` and Local Stable Manifold -/

/-- Saddle fixed point $z_0 = \frac{1 + \sqrt{11}}{50} \approx 0.086$ of $H_{5, 0, -0.1}$
(`BF_greens.tex` line 865). -/
@[expose] noncomputable def fiveSaddlePt : ℂ := (((1 + Real.sqrt 11) / 50 : ℝ) : ℂ)

lemma fiveSaddlePt_def : fiveSaddlePt = (((1 + Real.sqrt 11) / 50 : ℝ) : ℂ) := rfl

/-- Saddle fixed point $z_0 = \frac{1 + \sqrt{11}}{50} \approx 0.086$ of $H_{5, 0, -0.1}$ with
eigenvalues $\lambda_1 = \frac{1 + \sqrt{11}}{5} \in (0, 1)$ along $i\mathbb{R}$ and
$\lambda_2 = 1 + \sqrt{11} > 1$ along $\mathbb{R}$ (`BF_greens.tex` line 865). -/
theorem saddleFixedPt_five :
    IsSaddleFixedPt 5 (-1 / 10 : ℂ) fiveSaddlePt ∧
    IsSaddleFixedPtRot 5 0 (-1 / 10 : ℂ) fiveSaddlePt ∧
    jacEig1 5 fiveSaddlePt = (((1 + Real.sqrt 11) / 5 : ℝ) : ℂ) ∧
    jacEig2 5 fiveSaddlePt = ((1 + Real.sqrt 11 : ℝ) : ℂ) ∧
    fderiv ℝ (qrQuad 5 0 (-1 / 10 : ℂ)) fiveSaddlePt Complex.I =
      (((1 + Real.sqrt 11) / 5 : ℝ)) • Complex.I ∧
    fderiv ℝ (qrQuad 5 0 (-1 / 10 : ℂ)) fiveSaddlePt 1 =
      (1 + Real.sqrt 11 : ℝ) • (1 : ℂ) := by
  have h11_sq : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h11_gt3 : 3 < Real.sqrt 11 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h11_lt4 : Real.sqrt 11 < 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hz_re : fiveSaddlePt.re = (1 + Real.sqrt 11) / 50 := by simp [fiveSaddlePt]
  have hz_im : fiveSaddlePt.im = 0 := by simp [fiveSaddlePt]
  have hfix : qrQuad 5 0 (-1 / 10 : ℂ) fiveSaddlePt = fiveSaddlePt := by
    rw [fiveSaddlePt, qrQuad_five_real_conj.1]; congr 1; nlinarith
  have heigs : jacEig1 5 fiveSaddlePt = (((1 + Real.sqrt 11) / 5 : ℝ) : ℂ) ∧
      jacEig2 5 fiveSaddlePt = ((1 + Real.sqrt 11 : ℝ) : ℂ) := by
    have hb_eq : (5 : ℝ) ^ 2 * ((1 + Real.sqrt 11) / 50) + 5 * ((1 + Real.sqrt 11) / 50) =
        3 * (1 + Real.sqrt 11) / 5 := by ring
    have hd_eq : ((5 : ℝ) ^ 2 * ((1 + Real.sqrt 11) / 50) + 5 * ((1 + Real.sqrt 11) / 50)) ^ 2 -
        (4 * (5 : ℝ) ^ 3 * ((1 + Real.sqrt 11) / 50) ^ 2 + 4 * 5 * 0 ^ 2) =
        (2 * (1 + Real.sqrt 11) / 5) ^ 2 := by ring
    rw [jacEig1_def, jacEig2_def, hz_re, hz_im,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (by linarith)),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (by rw [hd_eq]; positivity)),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (by positivity)),
      hd_eq, Real.sqrt_sq (by linarith), hb_eq, ← Complex.ofReal_sub, ← Complex.ofReal_add]
    exact ⟨by congr 1; ring, by congr 1; ring⟩
  have hfd_I : fderiv ℝ (qrQuad 5 0 (-1 / 10 : ℂ)) fiveSaddlePt Complex.I =
      (((1 + Real.sqrt 11) / 5 : ℝ)) • Complex.I := by
    have h1 := fderiv_qrQuad_zero_phase_coord 5 (-1 / 10 : ℂ) fiveSaddlePt 0 1
    simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, mul_one] at h1
    rw [h1, qrQuadZeroPhaseJac_def]; simp [hz_re, hz_im, Complex.real_smul]; ring
  have hfd_one : fderiv ℝ (qrQuad 5 0 (-1 / 10 : ℂ)) fiveSaddlePt 1 =
      (1 + Real.sqrt 11 : ℝ) • (1 : ℂ) := by
    have h1 := fderiv_qrQuad_zero_phase_coord 5 (-1 / 10 : ℂ) fiveSaddlePt 1 0
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero] at h1
    rw [h1, qrQuadZeroPhaseJac_def]; simp [hz_re, hz_im, Complex.real_smul]; ring
  have hli : LinearIndependent ℝ ![Complex.I, (1 : ℂ)] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul] at hg
    intro i; fin_cases i
    · simpa using congrArg Complex.im hg
    · simpa using congrArg Complex.re hg
  refine ⟨⟨hfix, ?_, ?_⟩, ⟨hfix, Complex.I, 1, (1 + Real.sqrt 11) / 5, 1 + Real.sqrt 11,
      hli, ?_, ?_, hfd_I, hfd_one⟩, heigs.1, heigs.2, hfd_I, hfd_one⟩
  · rw [heigs.1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  · rw [heigs.2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

private noncomputable def fiveMuS : ℝ := (1 + Real.sqrt 11) / 5
private noncomputable def fiveMuU : ℝ := 1 + Real.sqrt 11

private lemma fiveMu_bounds :
    4.31 < fiveMuU ∧ fiveMuU < 4.32 ∧ 0.862 < fiveMuS ∧ fiveMuS < 0.864 := by
  have h11_lo : 3.31 < Real.sqrt 11 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h11_hi : Real.sqrt 11 < 3.32 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  dsimp [fiveMuU, fiveMuS]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private noncomputable def fiveCoords : (ℝ × ℝ) ≃L[ℝ] ℂ :=
  { toFun := fun q ↦ (q.2 : ℂ) + Complex.I * (q.1 : ℂ)
    map_add' := fun a b ↦ by simp; ring
    map_smul' := fun r a ↦ by simp [Complex.real_smul]; ring
    invFun := fun w ↦ (w.im, w.re)
    left_inv := fun ⟨s, u⟩ ↦ by simp
    right_inv := fun w ↦ Complex.ext (by simp) (by simp)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private lemma fiveCoords_apply (q : ℝ × ℝ) : fiveCoords q = (q.2 : ℂ) + Complex.I * (q.1 : ℂ) := rfl
private lemma fiveCoords_symm_apply (w : ℂ) : fiveCoords.symm w = (w.im, w.re) := rfl

attribute [local irreducible] fiveCoords

private noncomputable def fiveConjMap (q : ℝ × ℝ) : ℝ × ℝ :=
  (fiveMuS * q.1 + 10 * q.1 * q.2, fiveMuU * q.2 + 25 * q.2 ^ 2 - q.1 ^ 2)

private lemma fiveConjMap_eq_conj (q : ℝ × ℝ) :
    fiveCoords.symm (qrQuad 5 0 (-1 / 10 : ℂ) (fiveSaddlePt + fiveCoords q) - fiveSaddlePt) =
      fiveConjMap q := by
  have h11_sq : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have hc_re : (-1 / 10 : ℂ).re = -1 / 10 := by simp
  have hc_im : (-1 / 10 : ℂ).im = 0 := by simp
  have hre_in : (fiveSaddlePt + fiveCoords q).re = (1 + Real.sqrt 11) / 50 + q.2 := by
    simp [fiveSaddlePt, fiveCoords_apply]
  have him_in : (fiveSaddlePt + fiveCoords q).im = q.1 := by simp [fiveSaddlePt, fiveCoords_apply]
  apply Prod.ext
  · rw [fiveCoords_symm_apply, Complex.sub_im, qrQuad_zero_phase_im, hc_im, hre_in, him_in]
    simp [fiveSaddlePt, fiveConjMap, fiveMuS]; ring
  · rw [fiveCoords_symm_apply, Complex.sub_re, qrQuad_zero_phase_re, hc_re, hre_in, him_in]
    simp only [fiveSaddlePt, Complex.ofReal_re, fiveConjMap, fiveMuU]; nlinarith

private lemma exists_five_stable_graph :
    ∃ (τ : ℝ → ℝ) (r : ℝ),
      0 < r ∧ r ≤ 1 / 500 ∧ τ 0 = 0 ∧
      (∀ s : ℝ, |τ s| ≤ |s| / 4) ∧
      (∀ s₁ s₂ : ℝ, |τ s₁ - τ s₂| ≤ (1 / 4) * |s₁ - s₂|) ∧
      HasDerivAt (fun s : ℝ ↦ fiveSaddlePt + fiveCoords (s, τ s)) Complex.I 0 ∧
      (∀ s : ℝ, |s| ≤ r →
        fiveConjMap (s, τ s) = ((fiveConjMap (s, τ s)).1, τ (fiveConjMap (s, τ s)).1)) ∧
      (∀ s : ℝ, |s| ≤ r → fiveSaddlePt + fiveCoords (s, τ s) ∈
        boundedOrbitSet (qrQuad 5 0 (-1 / 10 : ℂ))) ∧
      (∀ s : ℝ, |s| ≤ r →
        Tendsto (fun n : ℕ ↦ (qrQuad 5 0 (-1 / 10 : ℂ))^[n] (fiveSaddlePt + fiveCoords (s, τ s)))
          atTop (𝓝 fiveSaddlePt)) := by
  obtain ⟨_, _, _, _, hfd_I, hfd_one⟩ := saddleFixedPt_five
  have hfix : qrQuad 5 0 (-1 / 10 : ℂ) fiveSaddlePt = fiveSaddlePt := saddleFixedPt_five.1.1
  obtain ⟨hμu_lo, hμu_hi, hμs_lo, hμs_hi⟩ := fiveMu_bounds
  let mkScale (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun x ↦ c * x
      map_add' := fun a b ↦ mul_add c a b
      map_smul' := fun r a ↦ by simp [smul_eq_mul]; ring
      invFun := fun x ↦ c⁻¹ * x
      left_inv := fun x ↦ by field_simp [hc]
      right_inv := fun x ↦ by field_simp [hc]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  let As : ℝ ≃L[ℝ] ℝ := mkScale fiveMuS (by linarith)
  let Au : ℝ ≃L[ℝ] ℝ := mkScale fiveMuU (by linarith)
  have hAs : ‖(As : ℝ →L[ℝ] ℝ)‖ < 1 :=
    (ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ by
      change |fiveMuS * x| ≤ fiveMuS * |x|
      rw [abs_mul, abs_of_pos (by linarith)]).trans_lt (by linarith)
  have hAu : ‖(Au.symm : ℝ →L[ℝ] ℝ)‖ < 1 :=
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ by
      change |fiveMuU⁻¹ * y| ≤ fiveMuU⁻¹ * |y|
      rw [abs_mul, abs_of_pos (by positivity)]).trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
  have hstrict : HasStrictFDerivAt (qrQuad 5 0 (-1 / 10 : ℂ))
      ((fiveCoords : (ℝ × ℝ) →L[ℝ] ℂ).comp
        (((As : ℝ →L[ℝ] ℝ).prodMap (Au : ℝ →L[ℝ] ℝ)).comp (fiveCoords.symm : ℂ →L[ℝ] ℝ × ℝ)))
      fiveSaddlePt := by
    have hcd := (contDiff_qrQuad 5 0 (-1 / 10 : ℂ)).hasStrictFDerivAt (x := fiveSaddlePt) (by simp)
    have hlin : fderiv ℝ (qrQuad 5 0 (-1 / 10 : ℂ)) fiveSaddlePt =
        (fiveCoords : (ℝ × ℝ) →L[ℝ] ℂ).comp
          (((As : ℝ →L[ℝ] ℝ).prodMap (Au : ℝ →L[ℝ] ℝ)).comp
            (fiveCoords.symm : ℂ →L[ℝ] ℝ × ℝ)) := by
      ext w
      have hw : w = w.im • Complex.I + w.re • (1 : ℂ) := by
        apply Complex.ext <;> simp [Complex.real_smul]
      nth_rw 1 [hw]; rw [map_add, map_smul, map_smul, hfd_I, hfd_one]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        fiveCoords_symm_apply, fiveCoords_apply]
      simp [As, Au, mkScale, fiveMuS, fiveMuU, Complex.real_smul]; ring
    rw [← hlin]; exact hcd
  obtain ⟨τ, r₀, μ, hr₀, hμ1, hτ0, hτ_lip, _, hcurve_deriv, hinv, horbit, _⟩ :=
    Dynamics.exists_localStableGraph_at fiveCoords hfix hstrict hAs hAu
      (γ := (1 / 4 : ℝ≥0)) (by norm_num) (by norm_num)
  let r : ℝ := min r₀ (1 / 500)
  have hr_pos : 0 < r := lt_min hr₀ (by norm_num)
  have hr_le : r ≤ 1 / 500 := min_le_right _ _; have hr_le0 : r ≤ r₀ := min_le_left _ _
  have hlip : ∀ s₁ s₂ : ℝ, |τ s₁ - τ s₂| ≤ (1 / 4) * |s₁ - s₂| := fun s₁ s₂ ↦ by
    simpa [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
      LipschitzWith.dist_le_mul (K := (1 / 4 : ℝ≥0)) hτ_lip s₁ s₂
  have hbound_τ : ∀ s : ℝ, |τ s| ≤ |s| / 4 := fun s ↦ by
    have := hlip s 0; rw [hτ0, sub_zero, sub_zero] at this; linarith
  have hτ_cont : Continuous τ := Metric.continuous_iff.mpr fun t ε hε ↦
    ⟨4 * ε, by positivity, fun u hu ↦ by rw [Real.dist_eq] at hu ⊢; linarith [hlip u t]⟩
  refine ⟨τ, r, hr_pos, hr_le, hτ0, hbound_τ, hlip,
    by simpa [fiveCoords_apply] using hcurve_deriv.hasDerivAt, fun s hs ↦ ?_,
    fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hmem : (s, τ s) ∈ Dynamics.stableLipGraph τ ∩ Metric.closedBall (0 : ℝ × ℝ) r₀ :=
      ⟨rfl, by rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs, max_le_iff]; exact ⟨hs.trans hr_le0, (hbound_τ s).trans (by linarith)⟩⟩
    have h1 := hinv (s, τ s) hmem; rw [fiveConjMap_eq_conj] at h1; exact Prod.ext rfl h1
  · obtain ⟨_, xseq, hx0, hbd, hstep⟩ := horbit s (hs.trans hr_le0)
    have horb_eq : ∀ n : ℕ, (qrQuad 5 0 (-1 / 10 : ℂ))^[n] (fiveSaddlePt + fiveCoords (s, τ s)) =
        fiveSaddlePt + fiveCoords (xseq n, τ (xseq n)) := fun n ↦ by
      induction n with
      | zero => simp [hx0]
      | succ n ih => rw [Function.iterate_succ_apply', ih, hstep n]
    refine mem_boundedOrbitSet_iff.mpr
      ⟨‖fiveSaddlePt‖ + ‖(fiveCoords : (ℝ × ℝ) →L[ℝ] ℂ)‖ * r + 1, by positivity, fun n ↦ ?_⟩
    rw [horb_eq n]
    have hμ_inv_le : μ⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hμ1.le)
    have hxn_le : |xseq n| ≤ r := by
      have h1 := hbd n; rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1; nlinarith [abs_nonneg s]
    have hpair_le : ‖(xseq n, τ (xseq n))‖ ≤ r := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
      exact ⟨hxn_le, (hbound_τ _).trans (by linarith)⟩
    calc ‖fiveSaddlePt + fiveCoords (xseq n, τ (xseq n))‖
        ≤ ‖fiveSaddlePt‖ + ‖fiveCoords (xseq n, τ (xseq n))‖ := norm_add_le _ _
      _ ≤ ‖fiveSaddlePt‖ + ‖(fiveCoords : (ℝ × ℝ) →L[ℝ] ℂ)‖ * ‖(xseq n, τ (xseq n))‖ := by
          gcongr; exact (fiveCoords : (ℝ × ℝ) →L[ℝ] ℂ).le_opNorm _
      _ ≤ ‖fiveSaddlePt‖ + ‖(fiveCoords : (ℝ × ℝ) →L[ℝ] ℂ)‖ * r + 1 := by
          nlinarith [norm_nonneg (fiveCoords : (ℝ × ℝ) →L[ℝ] ℂ)]
  · obtain ⟨_, xseq, hx0, hbd, hstep⟩ := horbit s (hs.trans hr_le0)
    have horb_eq : ∀ n : ℕ, (qrQuad 5 0 (-1 / 10 : ℂ))^[n] (fiveSaddlePt + fiveCoords (s, τ s)) =
        fiveSaddlePt + fiveCoords (xseq n, τ (xseq n)) := fun n ↦ by
      induction n with
      | zero => simp [hx0]
      | succ n ih => rw [Function.iterate_succ_apply', ih, hstep n]
    simp_rw [horb_eq]
    have hx_tendsto : Tendsto xseq atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_)
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hμ1)).mul_const ‖s‖
    have hτ_tendsto : Tendsto (fun n ↦ τ (xseq n)) atTop (𝓝 0) := by
      have ht : Tendsto (τ ∘ xseq) atTop (𝓝 (τ 0)) := (hτ_cont.tendsto 0).comp hx_tendsto
      rw [Function.comp_def] at ht
      simpa [hτ0] using ht
    have hcoords : Tendsto (fun n ↦ fiveCoords (xseq n, τ (xseq n))) atTop
        (𝓝 (fiveCoords (0, 0))) := by
      have ht := fiveCoords.continuous.continuousAt.tendsto.comp
        (hx_tendsto.prodMk_nhds hτ_tendsto)
      rwa [Function.comp_def] at ht
    have hcomp := (tendsto_const_nhds (x := fiveSaddlePt)).add hcoords
    simpa only [Prod.mk_zero_zero, map_zero, add_zero] using hcomp

private lemma fiveConjMap_vert_expand {τ : ℝ → ℝ} {h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1 / 2000)
    (hbound_τ : ∀ s : ℝ, |τ s| ≤ |s| / 4)
    (hlip : ∀ s₁ s₂ : ℝ, |τ s₁ - τ s₂| ≤ (1 / 4) * |s₁ - s₂|)
    (hinv_r : ∀ s : ℝ, |s| ≤ 4 * h →
      fiveConjMap (s, τ s) = ((fiveConjMap (s, τ s)).1, τ (fiveConjMap (s, τ s)).1))
    {s u : ℝ} (hs : |s| ≤ 2 * h) (hu : |u| ≤ h) :
    |(fiveConjMap (s, u)).1| ≤ (87 / 100) * |s| ∧
    (τ s < u → 4 * (u - τ s) ≤ (fiveConjMap (s, u)).2 - τ (fiveConjMap (s, u)).1) ∧
    (u < τ s → 4 * (τ s - u) ≤ τ (fiveConjMap (s, u)).1 - (fiveConjMap (s, u)).2) := by
  obtain ⟨hμu_lo, hμu_hi, hμs_lo, hμs_hi⟩ := fiveMu_bounds
  have hs_abs := abs_le.mp hs; have hu_abs := abs_le.mp hu
  have hτs_abs := abs_le.mp ((hbound_τ s).trans (div_le_div_of_nonneg_right hs (by norm_num)))
  have hf1 : |(fiveConjMap (s, u)).1| ≤ (87 / 100) * |s| := by
    have hmul : |fiveMuS + 10 * u| ≤ 87 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(fiveConjMap (s, u)).1| = |s| * |fiveMuS + 10 * u| := by
          rw [← abs_mul]; congr 1; simp [fiveConjMap]; ring
      _ ≤ |s| * (87 / 100) := mul_le_mul_of_nonneg_left hmul (abs_nonneg s)
      _ = (87 / 100) * |s| := mul_comm _ _
  set s₀' := (fiveConjMap (s, τ s)).1
  have hτ₀'_eq : (fiveConjMap (s, τ s)).2 = τ s₀' := congrArg Prod.snd (hinv_r s (by linarith))
  have hds : |(fiveConjMap (s, u)).1 - s₀'| ≤ (1 / 100) * |u - τ s| := by
    have h1 : (fiveConjMap (s, u)).1 - s₀' = (10 * s) * (u - τ s) := by
      simp [fiveConjMap, s₀']; ring
    rw [h1, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have hdτ : |τ (fiveConjMap (s, u)).1 - τ s₀'| ≤ (1 / 400) * |u - τ s| :=
    (hlip _ _).trans (by linarith)
  have hdu : (fiveConjMap (s, u)).2 - τ s₀' = (fiveMuU + 25 * (u + τ s)) * (u - τ s) := by
    rw [← hτ₀'_eq]; simp [fiveConjMap]; ring
  have hslope : 4.28 ≤ fiveMuU + 25 * (u + τ s) := by linarith [hu_abs.1, hτs_abs.1]
  refine ⟨hf1, fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · have hdτ' := (abs_le.mp hdτ).2; rw [abs_of_pos (sub_pos.mpr hgt)] at hdτ'
    have hdu' : 4.28 * (u - τ s) ≤ (fiveConjMap (s, u)).2 - τ s₀' := by rw [hdu]; nlinarith
    linarith
  · have hdτ' := (abs_le.mp hdτ).1; rw [abs_of_neg (sub_neg.mpr hlt)] at hdτ'
    have hdu_neg : τ s₀' - (fiveConjMap (s, u)).2 =
        (fiveMuU + 25 * (u + τ s)) * (τ s - u) := by linear_combination -hdu
    have hdu' : 4.28 * (τ s - u) ≤ τ s₀' - (fiveConjMap (s, u)).2 := by rw [hdu_neg]; nlinarith
    linarith

private lemma fiveConjMap_iterate_eq (q : ℝ × ℝ) (n : ℕ) :
    (qrQuad 5 0 (-1 / 10 : ℂ))^[n] (fiveSaddlePt + fiveCoords q) =
      fiveSaddlePt + fiveCoords (fiveConjMap^[n] q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    have h1 := congrArg (fun p ↦ fiveSaddlePt + fiveCoords p)
      (fiveConjMap_eq_conj (fiveConjMap^[n] q))
    simpa [fiveCoords.apply_symm_apply] using h1

private lemma five_re (z : ℂ) :
    (qrQuad 5 0 (-1 / 10 : ℂ) z).re = 25 * z.re ^ 2 - z.im ^ 2 - 1 / 10 := by
  have hc : (-1 / 10 : ℂ).re = -1 / 10 := by simp
  rw [qrQuad_zero_phase_re, hc]; ring

private lemma five_im (z : ℂ) :
    (qrQuad 5 0 (-1 / 10 : ℂ) z).im = 10 * z.re * z.im := by
  have hc : (-1 / 10 : ℂ).im = 0 := by simp
  rw [qrQuad_zero_phase_im, hc]; ring

private lemma mem_escapingSet_of_iterate {k : ℕ} {z : ℂ}
    (hk : (qrQuad 5 0 (-1 / 10 : ℂ))^[k] z ∈ escapingSet (qrQuad 5 0 (-1 / 10 : ℂ))) :
    z ∈ escapingSet (qrQuad 5 0 (-1 / 10 : ℂ)) := by
  induction k with
  | zero => simpa using hk
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hk
    change (qrQuad 5 0 (-1 / 10 : ℂ))^[k] z ∈
      qrQuad 5 0 (-1 / 10 : ℂ) ⁻¹' escapingSet (qrQuad 5 0 (-1 / 10 : ℂ)) at hk
    rw [preimage_escapingSet_qrQuad (by norm_num : (1 : ℝ) < 5) 0 (-1 / 10 : ℂ)] at hk
    exact ih hk

private lemma imag_axis_subset_escapingSet_five {z : ℂ} (hz : z.re = 0) :
    z ∈ escapingSet (qrQuad 5 0 (-1 / 10 : ℂ)) := by
  let f := qrQuad 5 0 (-1 / 10 : ℂ)
  let fR : ℝ → ℝ := fun t ↦ 25 * t ^ 2 - 1 / 10
  let x₀ : ℝ := -z.im ^ 2 - 1 / 10
  let x₁ : ℝ := fR x₀
  let x₂ : ℝ := fR x₁
  let x₃ : ℝ := fR x₂
  have hfz : f z = (x₀ : ℂ) := by
    apply Complex.ext
    · rw [five_re, hz, Complex.ofReal_re]; dsimp [x₀]; ring
    · rw [five_im, hz, Complex.ofReal_im]; ring
  have hx₀ : x₀ ≤ -1 / 10 := by dsimp [x₀]; nlinarith only [sq_nonneg z.im]
  have hx₁ : 3 / 20 ≤ x₁ := by dsimp [x₁, fR]; nlinarith only [hx₀]
  have hx₂ : 9 / 20 ≤ x₂ := by dsimp [x₂, fR]; nlinarith only [hx₁]
  have hx₃ : 4 ≤ x₃ := by dsimp [x₃, fR]; nlinarith only [hx₂]
  have h4_eq : f^[4] z = (x₃ : ℂ) := by
    have hstep : ∀ t : ℝ, f (t : ℂ) = (fR t : ℂ) := fun t ↦ qrQuad_five_real_conj.1 t
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply, hfz]
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply, hstep x₀]
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply, hstep x₁]
    rw [Function.iterate_one, hstep x₂]
  have hnorm4 : max (max ‖(-1 / 10 : ℂ)‖ 2) 4 ≤ ‖f^[4] z‖ := by
    rw [h4_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hx₃])]
    have hcnorm : ‖(-1 / 10 : ℂ)‖ = 1 / 10 := by norm_num
    rw [hcnorm]; norm_num; linarith only [hx₃]
  exact mem_escapingSet_of_iterate (k := 4)
    (exterior_subset_escapingSet_qrQuad (by norm_num) 0 (-1 / 10 : ℂ) hnorm4)

private lemma connectedComponentIn_five_pos_re :
    ∀ z ∈ connectedComponentIn (boundedOrbitSet (qrQuad 5 0 (-1 / 10 : ℂ))) fiveSaddlePt,
      ∀ n : ℕ, 0 < ((qrQuad 5 0 (-1 / 10 : ℂ))^[n] z).re := by
  let f := qrQuad 5 0 (-1 / 10 : ℂ)
  let C₀ := connectedComponentIn (boundedOrbitSet f) fiveSaddlePt
  have hfix : f fiveSaddlePt = fiveSaddlePt := saddleFixedPt_five.1.1
  have hz₀_BO : fiveSaddlePt ∈ boundedOrbitSet f := by
    refine mem_boundedOrbitSet_iff.mpr ⟨‖fiveSaddlePt‖ + 1, by positivity, fun n ↦ ?_⟩
    rw [Function.iterate_fixed hfix n]; linarith
  have hC₀_pos : C₀ ⊆ {w : ℂ | 0 < w.re} := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (isOpen_lt continuous_const Complex.continuous_re)
      (isOpen_lt Complex.continuous_re (continuous_const : Continuous fun _ : ℂ ↦ (0 : ℝ)))
      (Set.disjoint_left.mpr fun w (hw1 : 0 < w.re) (hw2 : w.re < 0) ↦ by linarith only [hw1, hw2])
      (fun w hw ↦ ?_)
      ⟨fiveSaddlePt, mem_connectedComponentIn hz₀_BO, ?_⟩
    · by_contra hnot
      change ¬(0 < w.re ∨ w.re < 0) at hnot; push Not at hnot
      have hre0 : w.re = 0 := le_antisymm hnot.1 hnot.2
      have hw_BO := connectedComponentIn_subset _ _ hw
      rw [boundedOrbitSet_qrQuad_eq_compl (by norm_num) 0 (-1 / 10 : ℂ)] at hw_BO
      exact hw_BO (imag_axis_subset_escapingSet_five hre0)
    · have h11 : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
      change 0 < (((1 + Real.sqrt 11) / 50 : ℝ) : ℂ).re
      rw [Complex.ofReal_re]; positivity
  have hC₀_inv : Set.MapsTo f C₀ C₀ := fun z hz ↦ by
    have himg_pre : IsPreconnected (f '' C₀) :=
      isPreconnected_connectedComponentIn.image f (continuous_qrQuad 5 0 (-1 / 10 : ℂ)).continuousOn
    have himg_sub : f '' C₀ ⊆ boundedOrbitSet f := by
      rintro _ ⟨w, hw, rfl⟩
      change w ∈ f ⁻¹' boundedOrbitSet f
      rw [preimage_boundedOrbitSet_qrQuad (by norm_num : (1 : ℝ) < 5) 0 (-1 / 10 : ℂ)]
      exact connectedComponentIn_subset _ _ hw
    exact himg_pre.subset_connectedComponentIn
      ⟨fiveSaddlePt, mem_connectedComponentIn hz₀_BO, hfix⟩ himg_sub ⟨z, hz, rfl⟩
  intro z hz n
  have hiter_C₀ : f^[n] z ∈ C₀ := by
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [Function.iterate_succ_apply']; exact hC₀_inv ih
  exact hC₀_pos hiter_C₀

private lemma escape_of_above_one_tenth {w : ℂ}
    (hw_lo : 1 / 10 < w.re) (hw_hi : w.re ≤ 3 / 20) (hw_im : |w.im| ≤ 1 / 20000) :
    w ∈ escapingSet (qrQuad 5 0 (-1 / 10 : ℂ)) := by
  let f := qrQuad 5 0 (-1 / 10 : ℂ)
  let w₁ := f w; let w₂ := f w₁; let w₃ := f w₂; let w₄ := f w₃
  have hy₀ := abs_le.mp hw_im
  have hw₁_lo : 0.14 < w₁.re := by
    dsimp [w₁]; rw [five_re]; nlinarith only [hw_lo, hy₀.1, hy₀.2]
  have hw₁_hi : w₁.re ≤ 0.5 := by
    dsimp [w₁]; rw [five_re]; nlinarith only [hw_lo, hw_hi, hy₀.1, hy₀.2]
  have hw₁_im : |w₁.im| ≤ 1 / 10000 := by
    dsimp [w₁]; rw [five_im, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
      abs_of_pos (by linarith)]
    nlinarith only [hw_lo, hw_hi, hw_im]
  have hy₁ := abs_le.mp hw₁_im
  have hw₂_lo : 0.38 < w₂.re := by
    dsimp [w₂]; rw [five_re]; nlinarith only [hw₁_lo, hy₁.1, hy₁.2]
  have hw₂_hi : w₂.re ≤ 6.2 := by
    dsimp [w₂]; rw [five_re]; nlinarith only [hw₁_lo, hw₁_hi, hy₁.1, hy₁.2]
  have hw₂_im : |w₂.im| ≤ 1 / 1000 := by
    dsimp [w₂]; rw [five_im, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
      abs_of_pos (by linarith)]
    nlinarith only [hw₁_lo, hw₁_hi, hw₁_im]
  have hy₂ := abs_le.mp hw₂_im
  have hw₃_lo : 3.5 < w₃.re := by
    dsimp [w₃]; rw [five_re]; nlinarith only [hw₂_lo, hy₂.1, hy₂.2]
  have hw₃_im : |w₃.im| ≤ 1 / 10 := by
    dsimp [w₃]; rw [five_im, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
      abs_of_pos (by linarith)]
    nlinarith only [hw₂_lo, hw₂_hi, hw₂_im]
  have hy₃ := abs_le.mp hw₃_im
  have hw₄_lo : 10 < w₄.re := by
    dsimp [w₄]; rw [five_re]; nlinarith only [hw₃_lo, hy₃.1, hy₃.2]
  have hnorm4 : max (max ‖(-1 / 10 : ℂ)‖ 2) 4 ≤ ‖f^[4] w‖ := by
    have h4 : f^[4] w = w₄ := by simp [w₁, w₂, w₃, w₄, Function.iterate_succ_apply']
    have hcnorm : ‖(-1 / 10 : ℂ)‖ = 1 / 10 := by norm_num
    rw [h4, hcnorm]
    have hre : w₄.re ≤ ‖w₄‖ := Complex.re_le_norm w₄
    norm_num; linarith
  exact mem_escapingSet_of_iterate (k := 4)
    (exterior_subset_escapingSet_qrQuad (by norm_num) 0 (-1 / 10 : ℂ) hnorm4)

private lemma escape_of_above_h_le_one_tenth {h : ℝ} (hh0 : 0 < h) (hh : h ≤ 1 / 2000) :
    ∀ (k : ℕ) (w : ℂ),
      fiveSaddlePt.re + h ≤ w.re → w.re ≤ 1 / 10 → |w.im| ≤ h / 10 →
      1 / 10 - w.re ≤ (k : ℝ) * (2 * h) →
      w ∈ escapingSet (qrQuad 5 0 (-1 / 10 : ℂ)) := by
  have h11_sq : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h11_lo : 3.31 < Real.sqrt 11 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hz₀_re : fiveSaddlePt.re = (1 + Real.sqrt 11) / 50 := by simp [fiveSaddlePt]
  have hz₀_lo : 0.0862 < fiveSaddlePt.re := by rw [hz₀_re]; linarith
  let f := qrQuad 5 0 (-1 / 10 : ℂ)
  have hstep : ∀ w : ℂ, fiveSaddlePt.re + h ≤ w.re → w.re ≤ 1 / 10 → |w.im| ≤ h / 10 →
      w.re + 2 * h < (f w).re ∧ (f w).re ≤ 3 / 20 ∧ |(f w).im| ≤ h / 10 := by
    intro w hw_lo hw_hi hw_im
    have him_sq : w.im ^ 2 ≤ h / 200000 := by
      have h1 := abs_le.mp hw_im
      nlinarith only [hh0, hh, h1.1, h1.2]
    have hid : (f w).re - w.re =
        (w.re - fiveSaddlePt.re) * (Real.sqrt 11 + 25 * (w.re - fiveSaddlePt.re)) - w.im ^ 2 := by
      rw [five_re, hz₀_re]; ring_nf; rw [h11_sq]; ring
    have hre_gt : w.re + 2 * h < (f w).re := by
      have hu : h ≤ w.re - fiveSaddlePt.re := by linarith
      nlinarith only [hh0, hu, him_sq, hid, h11_lo]
    have hre_le : (f w).re ≤ 3 / 20 := by
      rw [five_re]; nlinarith only [hw_lo, hw_hi, sq_nonneg w.im, hh0, hz₀_lo]
    have him_le : |(f w).im| ≤ h / 10 := by
      rw [five_im, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10),
        abs_of_pos (by linarith)]
      nlinarith only [hw_hi, hw_im, abs_nonneg w.im, hw_lo, hz₀_lo, hh0]
    exact ⟨hre_gt, hre_le, him_le⟩
  intro k
  induction k with
  | zero =>
    intro w hw_lo hw_hi hw_im hk0
    obtain ⟨hre_gt, hre_le, him_le⟩ := hstep w hw_lo hw_hi hw_im
    have hw_eq : w.re = 1 / 10 := by norm_num at hk0; linarith
    have hgt1 : 1 / 10 < (f w).re := by linarith only [hre_gt, hw_eq, hh0]
    have him' : |(f w).im| ≤ 1 / 20000 := him_le.trans (by linarith)
    exact mem_escapingSet_of_iterate (k := 1) (by
      rw [Function.iterate_one]
      exact escape_of_above_one_tenth hgt1 hre_le him')
  | succ k ih =>
    intro w hw_lo hw_hi hw_im hk
    obtain ⟨hre_gt, hre_le, him_le⟩ := hstep w hw_lo hw_hi hw_im
    by_cases hgt : 1 / 10 < (f w).re
    · exact mem_escapingSet_of_iterate (k := 1) (by
        rw [Function.iterate_one]
        exact escape_of_above_one_tenth hgt hre_le (him_le.trans (by linarith)))
    · push Not at hgt
      have hih := ih (f w) (by linarith) hgt him_le (by push_cast at hk; linarith)
      exact mem_escapingSet_of_iterate (k := 1) (by rw [Function.iterate_one]; exact hih)

private lemma nonpos_re_of_below_neg_h {h : ℝ} (hh0 : 0 < h) :
    ∀ (k : ℕ) (w : ℂ),
      w.re ≤ fiveSaddlePt.re - h → w.re ≤ (k : ℝ) * h →
      ∃ m : ℕ, ((qrQuad 5 0 (-1 / 10 : ℂ))^[m] w).re ≤ 0 := by
  have h11_sq : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h11_lo : 3.31 < Real.sqrt 11 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h11_hi : Real.sqrt 11 < 3.32 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hz₀_re : fiveSaddlePt.re = (1 + Real.sqrt 11) / 50 := by simp [fiveSaddlePt]
  have hz₀_hi : fiveSaddlePt.re < 0.0864 := by rw [hz₀_re]; linarith
  let f := qrQuad 5 0 (-1 / 10 : ℂ)
  intro k
  induction k with
  | zero =>
    intro w _ hk0
    exact ⟨0, by simpa using hk0⟩
  | succ k ih =>
    intro w hw_hi hk
    by_cases hw0 : w.re ≤ 0
    · exact ⟨0, by simpa using hw0⟩
    · push Not at hw0
      have hid : w.re - (f w).re =
          (fiveSaddlePt.re - w.re) * (Real.sqrt 11 - 25 * (fiveSaddlePt.re - w.re)) +
            w.im ^ 2 := by
        rw [five_re, hz₀_re]; ring_nf; rw [h11_sq]; ring
      have hv_lo : h ≤ fiveSaddlePt.re - w.re := by linarith
      have hv_hi : fiveSaddlePt.re - w.re < 0.0864 := by linarith
      have hdrop : h < w.re - (f w).re := by
        nlinarith only [hid, hv_lo, hv_hi, h11_lo, sq_nonneg w.im, hh0]
      obtain ⟨m, hm⟩ := ih (f w) (by linarith) (by push_cast at hk; linarith)
      exact ⟨m + 1, by simpa only [Function.iterate_succ_apply] using hm⟩

/-- **Proposition 7.1** (`\label{prop:stable manifold}`, `BF_greens.tex` lines 875–878):
there exists an open neighborhood $\mathcal{N}$ of $z_0 = \frac{1 + \sqrt{11}}{50}$ and a
regular $C^\infty$ local stable curve $W^S = \gamma((-R, R))$ (`ContDiffOn ℝ ∞`, where
`(∞ : ℕ∞)` denotes $C^\infty$ smoothness in Mathlib) passing vertically through $z_0$
($\gamma(0) = z_0$, $\gamma'(0) = i$, $\gamma'(s) \neq 0$ on $(-R, R)$, and
$H_{5,0,-0.1}^n(\gamma(s)) \to z_0$) such that both
$\mathrm{comp}_{z_0}(BO(H_{5, 0, -0.1}) \cap \mathcal{N}) = W^S$ and
$\mathrm{comp}_{z_0}(BO(H_{5, 0, -0.1})) \cap \mathcal{N} = W^S$. -/
theorem prop_stable_manifold :
    ∃ (𝒩 : Set ℂ) (γ : ℝ → ℂ) (R : ℝ),
      IsOpen 𝒩 ∧ fiveSaddlePt ∈ 𝒩 ∧ 0 < R ∧
      Continuous γ ∧ Function.Injective γ ∧
      ContDiffOn ℝ ∞ γ (Set.Ioo (-R) R) ∧
      (∀ s ∈ Set.Ioo (-R) R, deriv γ s ≠ 0) ∧
      γ 0 = fiveSaddlePt ∧ HasDerivAt γ Complex.I 0 ∧
      γ '' Set.Ioo (-R) R ⊆ 𝒩 ∧
      (∀ s ∈ Set.Ioo (-R) R,
        Tendsto (fun n : ℕ ↦ (qrQuad 5 0 (-1 / 10 : ℂ))^[n] (γ s)) atTop (𝓝 fiveSaddlePt)) ∧
      connectedComponentIn (boundedOrbitSet (qrQuad 5 0 (-1 / 10 : ℂ)) ∩ 𝒩) fiveSaddlePt =
        γ '' Set.Ioo (-R) R ∧
      connectedComponentIn (boundedOrbitSet (qrQuad 5 0 (-1 / 10 : ℂ))) fiveSaddlePt ∩ 𝒩 =
        γ '' Set.Ioo (-R) R := by
  obtain ⟨τ, r, hr_pos, hr_le, hτ0, hbound_τ, hlip, hderiv0, hinv_r, hBO_r, horbit_r⟩ :=
    exists_five_stable_graph
  obtain ⟨hμu_lo, hμu_hi, hμs_lo, hμs_hi⟩ := fiveMu_bounds
  let f := qrQuad 5 0 (-1 / 10 : ℂ); let h : ℝ := r / 4; let R : ℝ := h / 10
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ 1 / 2000 := by dsimp [h]; linarith
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hRr : R < r := by dsimp [R, h]; linarith
  have hτ_inv_eq : ∀ s : ℝ, |s| ≤ r →
      fiveMuU * τ s + 25 * (τ s) ^ 2 - s ^ 2 = τ (fiveMuS * s + 10 * s * τ s) := fun s hs ↦ by
    have h1 := congrArg Prod.snd (hinv_r s hs)
    dsimp [fiveConjMap] at h1
    exact h1
  obtain ⟨κ, _, hτ_deriv, hτ_smooth⟩ :=
    stable_graph_contDiffOn_infty hμu_lo hμu_hi hμs_lo hμs_hi hr_pos hr_le hR_pos hRr
      hbound_τ hlip hτ_inv_eq
  let 𝒩 : Set ℂ := {z : ℂ | |(fiveCoords.symm (z - fiveSaddlePt)).1| < R ∧
    |(fiveCoords.symm (z - fiveSaddlePt)).2| < h}
  let γ : ℝ → ℂ := fun s ↦ fiveSaddlePt + fiveCoords (s, τ s)
  have h𝒩_open : IsOpen 𝒩 :=
    (isOpen_lt (continuous_abs.comp (continuous_fst.comp (fiveCoords.symm.continuous.comp
      (continuous_id.sub continuous_const)))) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_snd.comp (fiveCoords.symm.continuous.comp
      (continuous_id.sub continuous_const)))) continuous_const)
  have hz₀_mem : fiveSaddlePt ∈ 𝒩 := by simp [𝒩, hR_pos, hh0]
  have hτ_cont : Continuous τ := Metric.continuous_iff.mpr fun s ε hε ↦
    ⟨4 * ε, by positivity, fun t ht ↦ by rw [Real.dist_eq] at ht ⊢; linarith [hlip t s]⟩
  have hγ_cont : Continuous γ :=
    continuous_const.add (fiveCoords.continuous.comp (continuous_id.prodMk hτ_cont))
  have hγ_inj : Function.Injective γ := fun s₁ s₂ heq ↦ by
    simpa [γ] using congrArg (fun z ↦ (fiveCoords.symm (z - fiveSaddlePt)).1) heq
  have hγ_smooth : ContDiffOn ℝ ∞ γ (Set.Ioo (-R) R) :=
    contDiffOn_const.add
      ((fiveCoords : (ℝ × ℝ) →L[ℝ] ℂ).contDiff.comp_contDiffOn (contDiffOn_id.prodMk hτ_smooth))
  have hγ_deriv_ne : ∀ s ∈ Set.Ioo (-R) R, deriv γ s ≠ 0 := fun s hs heq ↦ by
    have hτ_c : HasDerivAt (fun t : ℝ ↦ (τ t : ℂ)) (κ s : ℂ) s := by
      simpa [Function.comp_def, Complex.ofRealCLM_apply, Complex.real_smul] using
        HasDerivAt.scomp s (Complex.ofRealCLM.hasDerivAt (x := τ s)) (hτ_deriv s hs)
    have hI_c : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I s := by
      simpa [Complex.ofRealCLM_apply] using
        ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I)
    have hγ_s : HasDerivAt γ ((κ s : ℂ) + Complex.I) s := by
      have hfun : γ = fun t : ℝ ↦ fiveSaddlePt + ((τ t : ℂ) + Complex.I * (t : ℂ)) :=
        funext fun t ↦ by simp only [γ, fiveCoords_apply]
      rw [hfun]
      exact (hτ_c.add hI_c).const_add fiveSaddlePt
    have him := congrArg Complex.im (hγ_s.deriv.symm.trans heq)
    simp at him
  have hγ0 : γ 0 = fiveSaddlePt := by
    have : (0 : ℝ × ℝ) = (0, τ 0) := Prod.ext rfl hτ0.symm; simp [γ, ← this]
  have hγ_sub_𝒩 : γ '' Set.Ioo (-R) R ⊆ 𝒩 := by
    rintro _ ⟨s, hs, rfl⟩; refine ⟨by simpa [γ] using abs_lt.mpr hs, ?_⟩
    simp only [γ, add_sub_cancel_left, fiveCoords.symm_apply_apply]
    exact (hbound_τ s).trans_lt (by have := abs_lt.mpr hs; dsimp [R] at this; linarith)
  have hγ_sub_BO : γ '' Set.Ioo (-R) R ⊆ boundedOrbitSet f := by
    rintro _ ⟨s, hs, rfl⟩; exact hBO_r s ((abs_lt.mpr hs).le.trans (by dsimp [R, h]; linarith))
  have hγ_orbit : ∀ s ∈ Set.Ioo (-R) R,
      Tendsto (fun n : ℕ ↦ f^[n] (γ s)) atTop (𝓝 fiveSaddlePt) := fun s hs ↦
    horbit_r s ((abs_lt.mpr hs).le.trans (by dsimp [R, h]; linarith))
  have hz₀_BO : fiveSaddlePt ∈ boundedOrbitSet f := by
    have h0 : γ 0 ∈ γ '' Set.Ioo (-R) R := ⟨0, ⟨by linarith, hR_pos⟩, rfl⟩
    rw [hγ0] at h0; exact hγ_sub_BO h0
  have hsub_local_comp :
      γ '' Set.Ioo (-R) R ⊆ connectedComponentIn (boundedOrbitSet f ∩ 𝒩) fiveSaddlePt :=
    ((isConnected_Ioo (by linarith : -R < R)).image γ
      hγ_cont.continuousOn).isPreconnected.subset_connectedComponentIn
      ⟨0, ⟨by linarith, hR_pos⟩, hγ0⟩ (Set.subset_inter hγ_sub_BO hγ_sub_𝒩)
  have hsub_global_comp :
      γ '' Set.Ioo (-R) R ⊆ connectedComponentIn (boundedOrbitSet f) fiveSaddlePt ∩ 𝒩 :=
    fun z hz ↦ ⟨connectedComponentIn_mono fiveSaddlePt Set.inter_subset_left (hsub_local_comp hz),
      hγ_sub_𝒩 hz⟩
  have hglobal_sub_graph :
      connectedComponentIn (boundedOrbitSet f) fiveSaddlePt ∩ 𝒩 ⊆ γ '' Set.Ioo (-R) R := by
    intro z hz
    have hz_C₀ : z ∈ connectedComponentIn (boundedOrbitSet f) fiveSaddlePt := hz.1
    have hz_BO : z ∈ boundedOrbitSet f := connectedComponentIn_subset _ _ hz_C₀
    have hz_𝒩 : z ∈ 𝒩 := hz.2
    let q_z := fiveCoords.symm (z - fiveSaddlePt)
    have hsqz : q_z.1 ∈ Set.Ioo (-R) R := abs_lt.mp hz_𝒩.1
    have hu_eq : q_z.2 = τ q_z.1 := by
      by_contra hne
      have hstay_ind : ∀ n : ℕ, (∀ j < n, |(fiveConjMap^[j] q_z).2| ≤ h) →
          |(fiveConjMap^[n] q_z).1| ≤ R ∧
          (τ q_z.1 < q_z.2 →
            4 ^ n * (q_z.2 - τ q_z.1) ≤ (fiveConjMap^[n] q_z).2 - τ (fiveConjMap^[n] q_z).1) ∧
          (q_z.2 < τ q_z.1 →
            4 ^ n * (τ q_z.1 - q_z.2) ≤ τ (fiveConjMap^[n] q_z).1 - (fiveConjMap^[n] q_z).2) := by
        intro n
        induction n with
        | zero =>
          intro _
          refine ⟨hz_𝒩.1.le, fun _ ↦ by simp, fun _ ↦ by simp⟩
        | succ n ih =>
          intro hstay
          obtain ⟨hs_n, hgt_n, hlt_n⟩ := ih fun j hj ↦ hstay j (Nat.lt_succ_of_lt hj)
          have hbox_n : |(fiveConjMap^[n] q_z).2| ≤ h := hstay n (Nat.lt_succ_self n)
          have hstep := fiveConjMap_vert_expand hh0 hh_le hbound_τ hlip
            (fun s hs ↦ hinv_r s (by dsimp [h] at hs ⊢; linarith))
            (s := (fiveConjMap^[n] q_z).1) (u := (fiveConjMap^[n] q_z).2)
            (hs_n.trans (by dsimp [R]; linarith)) hbox_n
          rw [Function.iterate_succ_apply']
          refine ⟨(hstep.1.trans (by linarith only [hs_n, hR_pos])), fun hgt ↦ ?_, fun hlt ↦ ?_⟩
          · have h1 := hstep.2.1 (sub_pos.mp ((mul_pos (by positivity) (sub_pos.mpr hgt)).trans_le
              (hgt_n hgt)))
            calc 4 ^ (n + 1) * (q_z.2 - τ q_z.1) = 4 * (4 ^ n * (q_z.2 - τ q_z.1)) := by ring
              _ ≤ 4 * ((fiveConjMap^[n] q_z).2 - τ (fiveConjMap^[n] q_z).1) :=
                  mul_le_mul_of_nonneg_left (hgt_n hgt) (by norm_num)
              _ ≤ (fiveConjMap (fiveConjMap^[n] q_z)).2 -
                  τ (fiveConjMap (fiveConjMap^[n] q_z)).1 := h1
          · have h1 := hstep.2.2 (sub_pos.mp ((mul_pos (by positivity) (sub_pos.mpr hlt)).trans_le
              (hlt_n hlt)))
            calc 4 ^ (n + 1) * (τ q_z.1 - q_z.2) = 4 * (4 ^ n * (τ q_z.1 - q_z.2)) := by ring
              _ ≤ 4 * (τ (fiveConjMap^[n] q_z).1 - (fiveConjMap^[n] q_z).2) :=
                  mul_le_mul_of_nonneg_left (hlt_n hlt) (by norm_num)
              _ ≤ τ (fiveConjMap (fiveConjMap^[n] q_z)).1 -
                  (fiveConjMap (fiveConjMap^[n] q_z)).2 := h1
      have hex_exit : ∃ n : ℕ, h < |(fiveConjMap^[n] q_z).2| := by
        by_contra hnone; push Not at hnone
        obtain ⟨M, hM⟩ := exists_nat_gt ((2 * h) / (3 * |q_z.2 - τ q_z.1|))
        have hpos_d : 0 < |q_z.2 - τ q_z.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have h4M : 1 + (M : ℝ) * 3 ≤ (4 : ℝ) ^ M := by
          have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 3) M
          norm_num at this; exact this
        have hM1 : 2 * h < (M : ℝ) * 3 * |q_z.2 - τ q_z.1| := by
          have h1 := (div_lt_iff₀ (by positivity : 0 < 3 * |q_z.2 - τ q_z.1|)).mp hM
          linarith
        have h4_big : 2 * h < (4 : ℝ) ^ M * |q_z.2 - τ q_z.1| := by
          nlinarith only [h4M, hM1, hpos_d]
        obtain ⟨hs_M, hgt_M, hlt_M⟩ := hstay_ind M fun j _ ↦ hnone j
        have hτ_M : |τ (fiveConjMap^[M] q_z).1| ≤ h / 40 :=
          (hbound_τ _).trans (by dsimp [R] at hs_M; linarith)
        have hdiff_le : |(fiveConjMap^[M] q_z).2 - τ (fiveConjMap^[M] q_z).1| < 2 * h := by
          calc |(fiveConjMap^[M] q_z).2 - τ (fiveConjMap^[M] q_z).1|
              ≤ |(fiveConjMap^[M] q_z).2| + |τ (fiveConjMap^[M] q_z).1| := abs_sub _ _
            _ ≤ h + h / 40 := add_le_add (hnone M) hτ_M
            _ < 2 * h := by linarith
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := hlt_M hlt
          rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at h4_big
          have hpos_rhs : 0 < (4 : ℝ) ^ M * (τ q_z.1 - q_z.2) :=
            mul_pos (by positivity) (sub_pos.mpr hlt)
          have h2 : |(fiveConjMap^[M] q_z).2 - τ (fiveConjMap^[M] q_z).1| =
              τ (fiveConjMap^[M] q_z).1 - (fiveConjMap^[M] q_z).2 := by
            rw [abs_sub_comm, abs_of_pos (by linarith only [h1, hpos_rhs])]
          rw [h2] at hdiff_le
          linarith only [h4_big, h1, hdiff_le]
        · have h1 := hgt_M hgt
          rw [abs_of_pos (sub_pos.mpr hgt)] at h4_big
          have hpos_rhs : 0 < (4 : ℝ) ^ M * (q_z.2 - τ q_z.1) :=
            mul_pos (by positivity) (sub_pos.mpr hgt)
          have h2 : |(fiveConjMap^[M] q_z).2 - τ (fiveConjMap^[M] q_z).1| =
              (fiveConjMap^[M] q_z).2 - τ (fiveConjMap^[M] q_z).1 :=
            abs_of_pos (by linarith only [h1, hpos_rhs])
          rw [h2] at hdiff_le
          linarith only [h4_big, h1, hdiff_le]
      classical
      let N := Nat.find hex_exit
      have hN_gt : h < |(fiveConjMap^[N] q_z).2| := Nat.find_spec hex_exit
      have hN_min : ∀ j < N, |(fiveConjMap^[j] q_z).2| ≤ h := fun j hj ↦
        not_lt.mp (Nat.find_min hex_exit hj)
      have hN_pos : 0 < N := by
        by_contra h0; push Not at h0
        have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
        rw [hN0, Function.iterate_zero_apply] at hN_gt
        linarith [hz_𝒩.2]
      obtain ⟨N₀, hN_eq⟩ := Nat.exists_eq_succ_of_ne_zero hN_pos.ne'
      obtain ⟨hs_prev, _, _⟩ := hstay_ind N₀ fun j hj ↦ hN_min j (hN_eq ▸ Nat.lt_succ_of_lt hj)
      have hbox_prev : |(fiveConjMap^[N₀] q_z).2| ≤ h := hN_min N₀ (hN_eq ▸ Nat.lt_succ_self N₀)
      obtain ⟨hs_N, hgt_N, hlt_N⟩ := hstay_ind N hN_min
      have hτ_N : |τ (fiveConjMap^[N] q_z).1| ≤ h / 40 :=
        (hbound_τ _).trans (by dsimp [R] at hs_N; linarith)
      have hfzN : f^[N] z = fiveSaddlePt + fiveCoords (fiveConjMap^[N] q_z) := by
        have h1 := fiveConjMap_iterate_eq q_z N
        simpa [q_z] using h1
      have hre_N : (f^[N] z).re = fiveSaddlePt.re + (fiveConjMap^[N] q_z).2 := by
        rw [hfzN, Complex.add_re, fiveCoords_apply]; simp
      have him_N : (f^[N] z).im = (fiveConjMap^[N] q_z).1 := by
        rw [hfzN, Complex.add_im, fiveCoords_apply]; simp [fiveSaddlePt]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := hlt_N hlt
        have hdiff_pos : 0 < τ (fiveConjMap^[N] q_z).1 - (fiveConjMap^[N] q_z).2 :=
          lt_of_lt_of_le (mul_pos (by positivity) (sub_pos.mpr hlt)) h1
        have hu_lt_h : (fiveConjMap^[N] q_z).2 < h := by linarith [(abs_le.mp hτ_N).2]
        have hu_neg_h : (fiveConjMap^[N] q_z).2 < -h := by
          rcases lt_or_ge (fiveConjMap^[N] q_z).2 0 with hneg | hnonneg
          · rw [abs_of_neg hneg] at hN_gt; linarith
          · rw [abs_of_nonneg hnonneg] at hN_gt; linarith
        have hw_below : (f^[N] z).re ≤ fiveSaddlePt.re - h := by linarith
        obtain ⟨k, hk⟩ := exists_nat_gt ((f^[N] z).re / h)
        have hre_le_kh : (f^[N] z).re ≤ (k : ℝ) * h := ((div_lt_iff₀ hh0).mp hk).le
        obtain ⟨m, hm⟩ := nonpos_re_of_below_neg_h hh0 k (f^[N] z) hw_below hre_le_kh
        have hpos_re := connectedComponentIn_five_pos_re z hz_C₀ (m + N)
        rw [Function.iterate_add_apply] at hpos_re
        dsimp only [f] at hm
        linarith only [hm, hpos_re]
      · have h1 := hgt_N hgt
        have hdiff_pos : 0 < (fiveConjMap^[N] q_z).2 - τ (fiveConjMap^[N] q_z).1 :=
          lt_of_lt_of_le (mul_pos (by positivity) (sub_pos.mpr hgt)) h1
        have hu_gt_neg_h : -h < (fiveConjMap^[N] q_z).2 := by linarith [(abs_le.mp hτ_N).1]
        have hu_pos_h : h < (fiveConjMap^[N] q_z).2 := by
          rcases lt_or_ge (fiveConjMap^[N] q_z).2 0 with hneg | hnonneg
          · rw [abs_of_neg hneg] at hN_gt; linarith
          · rw [abs_of_nonneg hnonneg] at hN_gt; linarith
        have hqN_hi : (fiveConjMap^[N] q_z).2 ≤ 5 * h := by
          rw [hN_eq, Function.iterate_succ_apply']
          dsimp [fiveConjMap]
          have hsp := abs_le.mp (hs_prev.trans (by dsimp [R]; linarith : R ≤ h))
          have hup := abs_le.mp hbox_prev
          nlinarith only [hsp.1, hsp.2, hup.1, hup.2, hμu_lo, hμu_hi, hh0, hh_le]
        have h11_hi : Real.sqrt 11 < 3.32 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
        have hz₀_hi : fiveSaddlePt.re < 0.0864 := by
          have : fiveSaddlePt.re = (1 + Real.sqrt 11) / 50 := by simp [fiveSaddlePt]
          rw [this]; linarith
        have hre_le_tenth : (f^[N] z).re ≤ 1 / 10 := by linarith
        have him_le_R : |(f^[N] z).im| ≤ h / 10 := by rw [him_N]; exact hs_N
        obtain ⟨k, hk⟩ := exists_nat_gt ((1 / 10 - (f^[N] z).re) / (2 * h))
        have hre_k : 1 / 10 - (f^[N] z).re ≤ (k : ℝ) * (2 * h) :=
          ((div_lt_iff₀ (by positivity : 0 < 2 * h)).mp hk).le
        have hesc_N := escape_of_above_h_le_one_tenth hh0 hh_le k (f^[N] z)
          (by linarith) hre_le_tenth him_le_R hre_k
        have hesc_z := mem_escapingSet_of_iterate hesc_N
        rw [boundedOrbitSet_qrQuad_eq_compl (by norm_num) 0 (-1 / 10 : ℂ)] at hz_BO
        exact hz_BO hesc_z
    refine ⟨q_z.1, hsqz, ?_⟩
    have h1 : fiveSaddlePt + fiveCoords (q_z.1, τ q_z.1) = fiveSaddlePt + fiveCoords q_z :=
      congrArg (fun q ↦ fiveSaddlePt + fiveCoords q) (Prod.ext rfl hu_eq.symm)
    have h2 : fiveSaddlePt + fiveCoords q_z = z := by simp [q_z]
    exact h1.trans h2
  have hglobal_comp_eq :
      connectedComponentIn (boundedOrbitSet f) fiveSaddlePt ∩ 𝒩 = γ '' Set.Ioo (-R) R :=
    le_antisymm hglobal_sub_graph hsub_global_comp
  have hlocal_comp_eq :
      connectedComponentIn (boundedOrbitSet f ∩ 𝒩) fiveSaddlePt = γ '' Set.Ioo (-R) R := by
    refine le_antisymm (fun z hz ↦ hglobal_sub_graph ⟨?_, ?_⟩) hsub_local_comp
    · exact connectedComponentIn_mono fiveSaddlePt Set.inter_subset_left hz
    · exact (connectedComponentIn_subset _ _ hz).2
  exact ⟨𝒩, γ, R, h𝒩_open, hz₀_mem, hR_pos, hγ_cont, hγ_inj, hγ_smooth, hγ_deriv_ne, hγ0,
    hderiv0, hγ_sub_𝒩, hγ_orbit, hlocal_comp_eq, hglobal_comp_eq⟩

/-- **Theorem 1.4 (c)** (`\label{thm:examples}` (c), `BF_greens.tex` lines 183, 875–896): for every
$K > 1$ and $\theta \in \mathbb{R}$ there exists $c \in \mathbb{C}$ such that $H_{K,\theta,c}$ has a
saddle fixed point, and there exist $K > 1$, $\theta \in (-\pi/2, \pi/2]$, $c \in \mathbb{C}$, a
saddle fixed point $z_0$, an open neighborhood $\mathcal{N}$ of $z_0$, and a regular $C^\infty$
local stable curve $\gamma : (-R, R) \to \mathcal{N}$ (`ContDiffOn ℝ ∞`, where `(∞ : ℕ∞)` denotes
$C^\infty$ smoothness in Mathlib; $\gamma(0) = z_0$, $\gamma'(0) = i$, $\gamma'(s) \neq 0$,
$H_{K,\theta,c}^n(\gamma(s)) \to z_0$) that equals both
$\mathrm{comp}_{z_0}(BO(H_{K,\theta,c}) \cap \mathcal{N})$ and
$\mathrm{comp}_{z_0}(BO(H_{K,\theta,c})) \cap \mathcal{N}$. -/
theorem theorem_1_4_c :
    (∀ (K : ℝ) (_ : 1 < K) (θ : ℝ), ∃ (c z : ℂ), IsSaddleFixedPtRot K θ c z) ∧
    (∃ (K : ℝ) (_ : 1 < K) (θ : ℝ) (_ : θ ∈ Set.Ioc (-Real.pi / 2) (Real.pi / 2))
      (c z₀ : ℂ) (𝒩 : Set ℂ) (γ : ℝ → ℂ) (R : ℝ),
      IsSaddleFixedPtRot K θ c z₀ ∧ IsOpen 𝒩 ∧ z₀ ∈ 𝒩 ∧ 0 < R ∧
      Continuous γ ∧ Function.Injective γ ∧
      ContDiffOn ℝ ∞ γ (Set.Ioo (-R) R) ∧
      (∀ s ∈ Set.Ioo (-R) R, deriv γ s ≠ 0) ∧
      γ 0 = z₀ ∧ HasDerivAt γ Complex.I 0 ∧
      γ '' Set.Ioo (-R) R ⊆ 𝒩 ∧
      (∀ s ∈ Set.Ioo (-R) R,
        Tendsto (fun n : ℕ ↦ (qrQuad K θ c)^[n] (γ s)) atTop (𝓝 z₀)) ∧
      connectedComponentIn (boundedOrbitSet (qrQuad K θ c) ∩ 𝒩) z₀ = γ '' Set.Ioo (-R) R ∧
      connectedComponentIn (boundedOrbitSet (qrQuad K θ c)) z₀ ∩ 𝒩 = γ '' Set.Ioo (-R) R) := by
  obtain ⟨𝒩, γ, R, h𝒩, hz₀, hR, hγ_cont, hγ_inj, hγ_smooth, hγ_deriv_ne, hγ0, hγ_deriv, hγ_sub,
    hγ_orb, hlocal, hglobal⟩ := prop_stable_manifold
  exact ⟨fun _ hK θ ↦ exists_saddle_fixedPt_forall hK θ,
    ⟨5, by norm_num, 0, ⟨by linarith [Real.pi_pos], by positivity⟩, (-1 / 10 : ℂ),
      fiveSaddlePt, 𝒩, γ, R, saddleFixedPt_five.2.1,
      h𝒩, hz₀, hR, hγ_cont, hγ_inj, hγ_smooth, hγ_deriv_ne, hγ0, hγ_deriv, hγ_sub, hγ_orb,
      hlocal, hglobal⟩⟩

end Papers.arxiv_2408_11256
