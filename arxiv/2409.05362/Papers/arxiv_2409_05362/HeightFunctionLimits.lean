module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Imoto, Tetsuo Deguchi, "Exact Bethe
   quantum numbers of the massive XXZ chain in the two down-spin sector", arXiv:2409.05362 (v1),
   https://arxiv.org/abs/2409.05362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05362.Defs
public import Papers.arxiv_2409_05362.DifferenceFunction
public import Papers.arxiv_2409_05362.SingularPoints
public import Papers.arxiv_2409_05362.DifferenceLimits

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Height Function Continuity, Singular Limits, and Boundary Degeneration

Section 3 continuous extension (`heightFnCont`, `generalHeightFnCont`) and Sections 5.2–5.4 of
Imoto and Deguchi (`arXiv:2409.05362v1`): limits at $K^{J_1}$, $0^+$, and $\pi/2^-$
(`eq:height_fuc_pi/2lim_even`, `eq:height_fuc_pi/2lim_odd`), $N = 2$ degeneracy, $h > 1/2$ for
even $N \ge 4$, and boundary degeneration (`no_interior_logBAE_boundary_pair`).
-/

public section

namespace Papers.arxiv_2409_05362

open Filter
open scoped Topology

private lemma cos_pos_Ioo {x : ℝ} (h1 : -Real.pi / 2 < x) (h2 : x < Real.pi / 2) :
    0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩

private lemma tan_pos_Ioo {x : ℝ} (h1 : 0 < x) (h2 : x < Real.pi / 2) : 0 < Real.tan x :=
  Real.tan_eq_sin_div_cos x ▸ div_pos (Real.sin_pos_of_pos_of_lt_pi h1 (by linarith))
    (cos_pos_Ioo (by linarith [Real.pi_pos]) h2)

private lemma tan_sub_eq_div_tan {a b : ℝ} (ha : Real.cos a ≠ 0) (hb : Real.cos b ≠ 0) :
    Real.tan (a - b) = (Real.tan a - Real.tan b) / (1 + Real.tan a * Real.tan b) := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos]; field_simp [ha, hb]

private lemma cos_sub_half_int_pi (A : ℝ) (m : ℤ) :
    Real.cos (A - Real.pi * ((m : ℝ) + 1 / 2)) = (-1 : ℝ) ^ m * Real.sin A := by
  rw [show A - Real.pi * ((m : ℝ) + 1 / 2) = (A - Real.pi / 2) - (m : ℝ) * Real.pi by ring,
    Real.cos_sub_int_mul_pi, Real.cos_sub_pi_div_two]

private lemma sin_sub_half_int_pi (A : ℝ) (m : ℤ) :
    Real.sin (A - Real.pi * ((m : ℝ) + 1 / 2)) = -((-1 : ℝ) ^ m * Real.cos A) := by
  rw [show A - Real.pi * ((m : ℝ) + 1 / 2) = (A - Real.pi / 2) - (m : ℝ) * Real.pi by ring,
    Real.sin_sub_int_mul_pi, Real.sin_sub_pi_div_two]; ring

/-! ## Continuous Extension Across $\lambda_1^{*J_1}$ -/

/-- Continuous extension of `heightFn` across $\mu_2(\mu_1) - \mu_1 = -\pi/2$. -/
noncomputable def heightFnCont (N : ℕ) (ζ μ₁ : ℝ) : ℝ :=
  if diffP N ζ μ₁ = -Real.pi / 2 then
    (N : ℝ) / Real.pi * Real.arctan (Real.tan (mu2 N ζ μ₁) / Real.tanh (ζ / 2)) + 1 / 2
  else heightFn N ζ μ₁

/-- Definitional expansion of `heightFnCont`. -/
lemma heightFnCont_def (N : ℕ) (ζ μ₁ : ℝ) : heightFnCont N ζ μ₁ = if diffP N ζ μ₁ = -Real.pi / 2
    then (N : ℝ) / Real.pi * Real.arctan (Real.tan (mu2 N ζ μ₁) / Real.tanh (ζ / 2)) + 1 / 2
    else heightFn N ζ μ₁ := by rfl

/-- Wherever `diffP N ζ μ₁ ≠ -Real.pi / 2`, `heightFnCont` agrees with `heightFn`. -/
lemma heightFnCont_eq_heightFn_of_ne {N : ℕ} {ζ μ₁ : ℝ} (h : diffP N ζ μ₁ ≠ -Real.pi / 2) :
    heightFnCont N ζ μ₁ = heightFn N ζ μ₁ :=
  heightFnCont_def N ζ μ₁ ▸ ite_eq_right_iff.mpr fun heq ↦ absurd heq h

/-- Value of `heightFnCont` at $\mu_1 = \lambda_1^{*J_1}$ ($0 \le m$, $m + 1 < N / 2$). -/
lemma heightFnCont_lambdaStar {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 < (N : ℝ) / 2) :
    heightFnCont N ζ (lambdaStar N ζ ((m : ℝ) + 1 / 2)) = (N : ℝ) / Real.pi * Real.arctan
      (Real.tan (mu2 N ζ (lambdaStar N ζ ((m : ℝ) + 1 / 2))) / Real.tanh (ζ / 2)) + 1 / 2 :=
  heightFnCont_def N ζ _ ▸
    ite_eq_left_iff.mpr fun h ↦ absurd (diffP_lambdaStar hN hζ hm hmN).2.2.2 h

/-- General-parity continuous extension of `generalHeightFn` across $\mu_2 - \mu_1 = -\pi/2$. -/
noncomputable def generalHeightFnCont (N : ℕ) (ζ J₁ μ₁ : ℝ) : ℝ :=
  if generalMu2 N ζ J₁ μ₁ - μ₁ = -Real.pi / 2 then
    (N : ℝ) / Real.pi * Real.arctan (Real.tan (generalMu2 N ζ J₁ μ₁) / Real.tanh (ζ / 2)) + 1 / 2
  else generalHeightFn N ζ J₁ μ₁

/-- Definitional expansion of `generalHeightFnCont`. -/
lemma generalHeightFnCont_def (N : ℕ) (ζ J₁ μ₁ : ℝ) :
    generalHeightFnCont N ζ J₁ μ₁ = if generalMu2 N ζ J₁ μ₁ - μ₁ = -Real.pi / 2 then
      (N : ℝ) / Real.pi * Real.arctan (Real.tan (generalMu2 N ζ J₁ μ₁) / Real.tanh (ζ / 2)) + 1 / 2
    else generalHeightFn N ζ J₁ μ₁ := by rfl

/-- Agreement of `generalHeightFnCont` with `generalHeightFn` away from $-\pi/2$. -/
lemma generalHeightFnCont_eq_generalHeightFn_of_ne {N : ℕ} {ζ J₁ μ₁ : ℝ}
    (h : generalMu2 N ζ J₁ μ₁ - μ₁ ≠ -Real.pi / 2) :
    generalHeightFnCont N ζ J₁ μ₁ = generalHeightFn N ζ J₁ μ₁ :=
  generalHeightFnCont_def N ζ J₁ μ₁ ▸ ite_eq_right_iff.mpr fun heq ↦ absurd heq h

/-- For even $N$ and valid half-integer $J_1$, `generalHeightFnCont` agrees with `heightFnCont`. -/
theorem generalHeightFnCont_eq_heightFnCont {N : ℕ} (hN : Even N) {ζ J₁ μ₁ : ℝ}
    (hJ₁ : IsValidBQN N J₁) : generalHeightFnCont N ζ J₁ μ₁ = heightFnCont N ζ μ₁ := by
  rw [generalHeightFnCont_def, heightFnCont_def, generalMu2_eq_mu2 hN hJ₁,
    generalHeightFn_eq_heightFn hN hJ₁, diffP_def]

private noncomputable def heightTailCont (ζ θ : ℝ) : ℝ :=
  1 / 2 + 1 / Real.pi * Real.arctan (Real.tanh ζ * Real.cos θ / Real.sin θ)

private lemma sin_neg_Ioo_neg_pi_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) 0) : Real.sin θ < 0 := by
  have h := Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.2] : 0 < -θ) (by linarith [hθ.1])
  rwa [Real.sin_neg, neg_pos] at h

private lemma heightTail_eq_heightTailCont {ζ θ : ℝ} (hζ : 0 < ζ)
    (hθ : θ ∈ Set.Ioo (-Real.pi) 0) : (if θ = -Real.pi / 2 then (1 / 2 : ℝ) else
      -1 / Real.pi * Real.arctan (Real.tan θ / Real.tanh ζ) - (gaussFloor θ : ℝ)) =
      heightTailCont ζ θ := by
  have htz := (tanh_mem_Ioo hζ).1; have hsin := sin_neg_Ioo_neg_pi_zero hθ
  have hcot : (Real.tan θ / Real.tanh ζ)⁻¹ = Real.tanh ζ * Real.cos θ / Real.sin θ := by
    rw [inv_div, Real.tan_eq_sin_div_cos, div_div_eq_mul_div, mul_comm (Real.tanh ζ)]
  rw [heightTailCont]; split_ifs with hmid
  · rw [hmid, neg_div, Real.cos_neg, Real.cos_pi_div_two, mul_zero, zero_div, Real.arctan_zero,
      mul_zero, add_zero]
  · rcases lt_or_gt_of_ne hmid with hlt | hgt
    · have hc := cos_pos_Ioo (by linarith [hθ.1, Real.pi_pos])
        (by linarith : θ + Real.pi < Real.pi / 2)
      rw [Real.cos_add_pi] at hc
      have harc := Real.arctan_inv_of_pos (div_pos (Real.tan_eq_sin_div_cos θ ▸
        div_pos_of_neg_of_neg hsin (by linarith)) htz)
      rw [gaussFloor_eq_neg_one (by linarith [hθ.1, Real.pi_pos]) hlt, Int.cast_neg, Int.cast_one,
        show Real.arctan (Real.tan θ / Real.tanh ζ) = Real.pi / 2 -
          Real.arctan (Real.tanh ζ * Real.cos θ / Real.sin θ) by linarith [hcot ▸ harc]]
      field_simp [Real.pi_ne_zero]; ring
    · have harc := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos (Real.tan_eq_sin_div_cos θ ▸
        div_neg_of_neg_of_pos hsin (cos_pos_Ioo hgt (by linarith [hθ.2, Real.pi_pos]))) htz)
      rw [gaussFloor_eq_zero hgt (by linarith [hθ.2, Real.pi_pos]), Int.cast_zero, sub_zero,
        show Real.arctan (Real.tan θ / Real.tanh ζ) = -(Real.pi / 2) -
          Real.arctan (Real.tanh ζ * Real.cos θ / Real.sin θ) by linarith [hcot ▸ harc]]
      field_simp [Real.pi_ne_zero]; ring

/-- Continuity of `heightFnCont N ζ` wherever $\cos\mu_1 \ne 0$, `mu2TanDen N ζ μ₁ ≠ 0`, and
$P(\mu_1) \in (-\pi, \pi/2)$. -/
theorem continuousAt_heightFnCont_of_mem {N : ℕ} {ζ μ₁ : ℝ} (hζ : 0 < ζ) (hcos : Real.cos μ₁ ≠ 0)
    (hden : mu2TanDen N ζ μ₁ ≠ 0) (hdiff : diffP N ζ μ₁ ∈ Set.Ioo (-Real.pi) (Real.pi / 2)) :
    ContinuousAt (heightFnCont N ζ) μ₁ := by
  have hcm := (hasDerivAt_mu2 (N := N) hζ hcos hden).continuousAt
  have hcd := (hasDerivAt_diffP (N := N) hζ hcos hden).continuousAt
  have hlead : ContinuousAt (fun x ↦ (N : ℝ) / Real.pi *
      Real.arctan (Real.tan (mu2 N ζ x) / Real.tanh (ζ / 2))) μ₁ :=
    continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp (((Real.continuousAt_tan.mpr
      (cos_pos_Ioo (mu2_mem_Ioo N ζ μ₁).1 (mu2_mem_Ioo N ζ μ₁).2).ne').comp hcm).div_const _))
  by_cases hneg : diffP N ζ μ₁ < 0
  · have htail : ContinuousAt (fun x ↦ heightTailCont ζ (diffP N ζ x)) μ₁ :=
      (continuousAt_const.add (continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
        ((continuousAt_const.mul Real.continuous_cos.continuousAt).div
          Real.continuous_sin.continuousAt (sin_neg_Ioo_neg_pi_zero ⟨hdiff.1, hneg⟩).ne)))).comp
        hcd
    refine (hlead.add htail).congr ?_
    filter_upwards [hcd.preimage_mem_nhds (Ioo_mem_nhds hdiff.1 hneg)] with x hx
    simp only [Pi.add_apply]; rw [heightFnCont_def, ← heightTail_eq_heightTailCont hζ hx]
    split_ifs <;> [rfl; (rw [heightFn_def, ← diffP_def N ζ x]; ring)]
  · push Not at hneg; have hlo : -Real.pi / 2 < diffP N ζ μ₁ := by linarith [Real.pi_pos]
    have htail : ContinuousAt (fun x ↦ -1 / Real.pi *
        Real.arctan (Real.tan (diffP N ζ x) / Real.tanh ζ)) μ₁ :=
      continuousAt_const.mul (Real.continuous_arctan.continuousAt.comp
        (((Real.continuousAt_tan.mpr (cos_pos_Ioo hlo hdiff.2).ne').comp hcd).div_const _))
    refine (hlead.add htail).congr ?_
    filter_upwards [hcd.preimage_mem_nhds (Ioo_mem_nhds hlo hdiff.2)] with x hx
    simp only [Pi.add_apply]; rw [heightFnCont_eq_heightFn_of_ne (ne_of_gt hx.1), heightFn_def,
      ← diffP_def N ζ x, gaussFloor_eq_zero hx.1 hx.2, Int.cast_zero, sub_zero]; ring

/-- Continuity of `heightFn N ζ` wherever $\cos\mu_1 \ne 0$, `mu2TanDen N ζ μ₁ ≠ 0`, and
$P(\mu_1) \in (-\pi, \pi/2) \setminus \{-\pi/2\}$. -/
theorem continuousAt_heightFn_of_diffP_ne {N : ℕ} {ζ μ₁ : ℝ} (hζ : 0 < ζ) (hcos : Real.cos μ₁ ≠ 0)
    (hden : mu2TanDen N ζ μ₁ ≠ 0) (hdiff : diffP N ζ μ₁ ∈ Set.Ioo (-Real.pi) (Real.pi / 2))
    (hne : diffP N ζ μ₁ ≠ -Real.pi / 2) : ContinuousAt (heightFn N ζ) μ₁ :=
  (continuousAt_heightFnCont_of_mem hζ hcos hden hdiff).congr
    (by filter_upwards [(hasDerivAt_diffP (N := N) hζ hcos hden).continuousAt.eventually_ne hne]
          with x hx; exact heightFnCont_eq_heightFn_of_ne hx)

/-- At $\mu_1 = \lambda_1^{*J_1}$ ($0 \le m$, $m + 1 < N/2$), `heightFn N ζ` converges along
$\mathcal{N}[\ne](\lambda_1^{*J_1})$ to `heightFnCont N ζ (lambdaStar N ζ (m + 1/2))`. -/
theorem tendsto_heightFn_lambdaStar_nhdsNE {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 < (N : ℝ) / 2) :
    Tendsto (heightFn N ζ) (𝓝[≠] (lambdaStar N ζ ((m : ℝ) + 1 / 2)))
      (𝓝 (heightFnCont N ζ (lambdaStar N ζ ((m : ℝ) + 1 / 2)))) := by
  set lam := lambdaStar N ζ ((m : ℝ) + 1 / 2)
  obtain ⟨hmem, hden, _, hdiff_eq⟩ := diffP_lambdaStar hN hζ hm hmN
  have hcont := continuousAt_heightFnCont_of_mem hζ
    (cos_pos_Ioo (by linarith [Real.pi_pos, hmem.1]) hmem.2).ne' hden
    (by rw [hdiff_eq]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hIoo : Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∈ 𝓝 lam :=
    Ioo_mem_nhds (by linarith [Real.pi_pos, hmem.1]) hmem.2
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hIoo (((continuousOn_mu2TanDen (N := N) hζ).continuousAt hIoo).eventually_ne hden))
  have hsub : ∀ x ∈ Set.Ioo (lam - δ) (lam + δ),
      x ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧ mu2TanDen N ζ x ≠ 0 := fun x hx ↦
    hδball (Metric.mem_ball.mpr (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩))
  have hanti := strictAntiOn_diffP hN hζ (fun x hx ↦ (hsub x hx).1) (fun x hx ↦ (hsub x hx).2)
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (a := lam - δ) (b := lam + δ)
    (by linarith) (by linarith))) self_mem_nhdsWithin] with x ⟨hxIoo, hxne⟩
  refine heightFnCont_eq_heightFn_of_ne ?_; rw [← hdiff_eq]
  rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hxne) with hlt | hgt
  · exact (hanti hxIoo ⟨by linarith, by linarith⟩ hlt).ne'
  · exact (hanti ⟨by linarith, by linarith⟩ hxIoo hgt).ne

/-- Continuity of `heightFnCont N ζ` on each inter-singular interval. -/
theorem continuousOn_heightFnCont_Ioo {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 0 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    ContinuousOn (heightFnCont N ζ) (Set.Ioo (singularK N ζ ((m : ℝ) + 1 / 2))
      (if (m : ℝ) + 1 < (N : ℝ) / 2
        then singularK N ζ ((m : ℝ) + 3 / 2) else Real.pi / 2)) := by
  intro μ₁ hμ; have hsub := singularK_interval_Ioo_subset hN hNeven hζ hm hmN hμ
  have hlo : 0 < μ₁ := by
    rcases eq_or_lt_of_le hm with rfl | hm1
    · have h1 := hμ.1; rwa [Int.cast_zero, zero_add, singularK_one_half hN hζ] at h1
    · exact lt_trans (singularK_mem_Ioo hN hζ hm1 hmN).2.1 hμ.1
  have hm2 := mu2_mem_Ioo N ζ μ₁
  refine (continuousAt_heightFnCont_of_mem hζ (cos_pos_Ioo hsub.1 hsub.2).ne'
    (mu2TanDen_ne_zero_on_Ioo hN hNeven hζ hm hmN hμ).2 ?_).continuousWithinAt
  rw [diffP_def]; exact ⟨by linarith [hm2.1, hsub.2], by linarith [hm2.2, hlo]⟩

/-! ## Limits at Singular Points $K^{J_1}$ and $0^+$ -/

private lemma tendsto_arctan_div_atTop {f : ℝ → ℝ} {l : Filter ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto f l atTop) : Tendsto (fun x ↦ Real.arctan (f x / c)) l (𝓝 (Real.pi / 2)) :=
  (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (((tendsto_const_nhds (x := c⁻¹)).pos_mul_atTop (inv_pos.mpr hc) hf).congr
      fun _ ↦ (div_eq_inv_mul _ _).symm)

private lemma tendsto_arctan_div_atBot {f : ℝ → ℝ} {l : Filter ℝ} {c : ℝ} (hc : 0 < c)
    (hf : Tendsto f l atBot) : Tendsto (fun x ↦ Real.arctan (f x / c)) l (𝓝 (-(Real.pi / 2))) :=
  (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    (((tendsto_const_nhds (x := c⁻¹)).pos_mul_atBot (inv_pos.mpr hc) hf).congr
      fun _ ↦ (div_eq_inv_mul _ _).symm)

private lemma tendsto_heightLead_atTop {N : ℕ} {ζ : ℝ} (hζ : 0 < ζ) {l : Filter ℝ}
    (htan : Tendsto (fun μ ↦ Real.tan (mu2 N ζ μ)) l atTop) : Tendsto (fun μ ↦
      (N : ℝ) / Real.pi * Real.arctan (Real.tan (mu2 N ζ μ) / Real.tanh (ζ / 2)))
      l (𝓝 ((N : ℝ) / 2)) := by
  have h := (tendsto_const_nhds (x := (N : ℝ) / Real.pi)).mul
    (tendsto_arctan_div_atTop (tanh_half_mem_Ioo hζ).1 htan)
  rwa [show (N : ℝ) / Real.pi * (Real.pi / 2) = (N : ℝ) / 2 by field_simp [Real.pi_ne_zero]] at h

private lemma tendsto_tail_of_diffP_lim {N : ℕ} {ζ K c : ℝ} {l : Filter ℝ}
    (hdiff : Tendsto (diffP N ζ) l (𝓝 c)) (hcos : Real.cos c ≠ 0)
    (htan : Real.tan c = (Real.tan K)⁻¹) : Tendsto (fun μ ↦
      1 / Real.pi * Real.arctan (Real.tan (diffP N ζ μ) / Real.tanh ζ))
      l (𝓝 (1 / Real.pi * Real.arctan (1 / (Real.tanh ζ * Real.tan K)))) := by
  have h := (tendsto_const_nhds (x := 1 / Real.pi)).mul
    (Real.continuous_arctan.continuousAt.tendsto.comp
      (((Real.continuousAt_tan.mpr hcos).tendsto.comp hdiff).div_const (Real.tanh ζ)))
  simpa [htan, div_eq_mul_inv, mul_comm] using h

private lemma tendsto_heightFn_of_parts {N : ℕ} {ζ L T g : ℝ} {l : Filter ℝ}
    (h1 : Tendsto (fun μ ↦ (N : ℝ) / Real.pi *
      Real.arctan (Real.tan (mu2 N ζ μ) / Real.tanh (ζ / 2))) l (𝓝 L))
    (h2 : Tendsto (fun μ ↦ 1 / Real.pi * Real.arctan (Real.tan (diffP N ζ μ) / Real.tanh ζ))
      l (𝓝 T)) (h3 : ∀ᶠ μ in l, (gaussFloor (diffP N ζ μ) : ℝ) = g) :
    Tendsto (heightFn N ζ) l (𝓝 (L - T - g)) :=
  ((h1.sub h2).sub_const g).congr' (h3.mono fun μ h ↦ by rw [heightFn_def, ← diffP_def N ζ μ, h])

private lemma one_div_pi_arctan_mem_Ioo {x : ℝ} (hx : 0 < x) :
    0 < 1 / Real.pi * Real.arctan x ∧ 1 / Real.pi * Real.arctan x < 1 / 2 :=
  ⟨mul_pos (one_div_pos.mpr Real.pi_pos) (Real.arctan_pos.mpr hx),
    (mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two x) (one_div_pos.mpr Real.pi_pos)).trans_eq
      (by field_simp [Real.pi_ne_zero])⟩

/-- Right limit and bounds of `heightFn` at the singular point $K^{J_1}$ in $((N-1)/2, N/2)$. -/
theorem tendsto_heightFn_singularK_right {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    let K := singularK N ζ ((m : ℝ) + 1 / 2)
    Tendsto (heightFn N ζ) (𝓝[>] K)
      (𝓝 ((N : ℝ) / 2 - 1 / Real.pi * Real.arctan (1 / (Real.tanh ζ * Real.tan K)))) ∧
      ((N : ℝ) - 1) / 2 <
        (N : ℝ) / 2 - 1 / Real.pi * Real.arctan (1 / (Real.tanh ζ * Real.tan K)) ∧
      (N : ℝ) / 2 - 1 / Real.pi * Real.arctan (1 / (Real.tanh ζ * Real.tan K)) < (N : ℝ) / 2 := by
  intro K; have hK := (singularK_mem_Ioo hN hζ hm hmN).2
  have hdiff_lim := (tendsto_diffP_singularK_right hN hζ hm hmN).1
  have hgauss : ∀ᶠ μ in 𝓝[>] K, (gaussFloor (diffP N ζ μ) : ℝ) = 0 := by
    filter_upwards [hdiff_lim (Ioo_mem_nhds (a := -Real.pi / 2) (b := Real.pi / 2)
      (by linarith [hK.2, Real.pi_pos]) (by linarith [hK.1]))] with _ hμ
    rw [gaussFloor_eq_zero hμ.1 hμ.2, Int.cast_zero]
  have hlim := tendsto_heightFn_of_parts (tendsto_heightLead_atTop (N := N) hζ
    ((tendsto_mu2Tan_singularK_right hN hζ hm hmN).congr fun μ ↦ by rw [mu2_def, Real.tan_arctan]))
    (tendsto_tail_of_diffP_lim hdiff_lim
      (cos_pos_Ioo (by linarith [hK.2, Real.pi_pos]) (by linarith [hK.1])).ne'
      (Real.tan_pi_div_two_sub K)) hgauss
  have ⟨_, _⟩ := one_div_pi_arctan_mem_Ioo
    (div_pos one_pos (mul_pos (tanh_mem_Ioo hζ).1 (tan_pos_Ioo hK.1 hK.2)))
  exact ⟨by rwa [sub_zero] at hlim, by linarith, by linarith⟩

/-- Left limit and bounds of `heightFn` at the singular point $K^{J_1}$ in
$(-(N-1)/2, -(N-2)/2)$. -/
theorem tendsto_heightFn_singularK_left {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) :
    let K := singularK N ζ ((m : ℝ) + 1 / 2)
    Tendsto (heightFn N ζ) (𝓝[<] K)
      (𝓝 (-(N : ℝ) / 2 - 1 / Real.pi * Real.arctan (1 / (Real.tanh ζ * Real.tan K)) + 1)) ∧
      -((N : ℝ) - 1) / 2 <
        -(N : ℝ) / 2 - 1 / Real.pi * Real.arctan (1 / (Real.tanh ζ * Real.tan K)) + 1 ∧
      -(N : ℝ) / 2 - 1 / Real.pi * Real.arctan (1 / (Real.tanh ζ * Real.tan K)) + 1 <
        -((N : ℝ) - 2) / 2 := by
  intro K; have hK := (singularK_mem_Ioo hN hζ hm hmN).2
  have hdiff_lim := (tendsto_diffP_singularK_left hN hζ hm hmN).1
  have hcos_d : Real.cos (-Real.pi / 2 - K) ≠ 0 := by
    rw [show -Real.pi / 2 - K = -(Real.pi / 2 + K) by ring, Real.cos_neg, Real.cos_add,
      Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub]
    exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hK.1 (by linarith [hK.2, Real.pi_pos])).ne'
  have htan_eq : Real.tan (-Real.pi / 2 - K) = (Real.tan K)⁻¹ := by
    rw [show -Real.pi / 2 - K = (Real.pi / 2 - K) - Real.pi by ring, Real.tan_eq_sin_div_cos,
      Real.sin_sub_pi, Real.cos_sub_pi, neg_div_neg_eq, ← Real.tan_eq_sin_div_cos,
      Real.tan_pi_div_two_sub]
  have hgauss : ∀ᶠ μ in 𝓝[<] K, (gaussFloor (diffP N ζ μ) : ℝ) = -1 := by
    filter_upwards [hdiff_lim (Ioo_mem_nhds (a := -3 * Real.pi / 2) (b := -Real.pi / 2)
      (by linarith [hK.2, Real.pi_pos]) (by linarith [hK.1]))] with _ hμ
    rw [gaussFloor_eq_neg_one hμ.1 hμ.2, Int.cast_neg, Int.cast_one]
  have hlead : Tendsto (fun μ ↦ (N : ℝ) / Real.pi * Real.arctan (Real.tan (mu2 N ζ μ) /
      Real.tanh (ζ / 2))) (𝓝[<] K) (𝓝 (-(N : ℝ) / 2)) := by
    have h := (tendsto_const_nhds (x := (N : ℝ) / Real.pi)).mul (tendsto_arctan_div_atBot
      (tanh_half_mem_Ioo hζ).1 (tendsto_mu2Tan_singularK_left hN hζ hm hmN))
    rw [show (N : ℝ) / Real.pi * -(Real.pi / 2) = -(N : ℝ) / 2 by
      field_simp [Real.pi_ne_zero]] at h
    exact h.congr fun μ ↦ by rw [mu2_def, Real.tan_arctan]
  have hlim := tendsto_heightFn_of_parts hlead
    (tendsto_tail_of_diffP_lim hdiff_lim hcos_d htan_eq) hgauss
  have ⟨_, _⟩ := one_div_pi_arctan_mem_Ioo
    (div_pos one_pos (mul_pos (tanh_mem_Ioo hζ).1 (tan_pos_Ioo hK.1 hK.2)))
  exact ⟨by rwa [sub_neg_eq_add] at hlim, by linarith, by linarith⟩

/-- Right limit of `heightFn` at $0$:
$\lim_{\mu_1 \downarrow 0} h(\zeta, \mu_1) = \frac{N-1}{2}$. -/
theorem tendsto_heightFn_zero_right {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (heightFn N ζ) (𝓝[>] 0) (𝓝 (((N : ℝ) - 1) / 2)) := by
  have hmu2_lt : Tendsto (mu2 N ζ) (𝓝[>] 0) (𝓝[<] (Real.pi / 2)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_mu2_zero_right hN hζ, Eventually.of_forall fun μ ↦ (mu2_mem_Ioo N ζ μ).2⟩
  have hdiff_lt : Tendsto (diffP N ζ) (𝓝[>] 0) (𝓝[<] (Real.pi / 2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_diffP_zero_right hN hζ, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    rw [Set.mem_Iio, diffP_def]; linarith [(mu2_mem_Ioo N ζ μ).2, Set.mem_Ioi.mp hμ]
  have hlim_tail : Tendsto (fun μ ↦ 1 / Real.pi *
      Real.arctan (Real.tan (diffP N ζ μ) / Real.tanh ζ)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have h := (tendsto_const_nhds (x := 1 / Real.pi)).mul
      (tendsto_arctan_div_atTop (tanh_mem_Ioo hζ).1 (Real.tendsto_tan_pi_div_two.comp hdiff_lt))
    rwa [show 1 / Real.pi * (Real.pi / 2) = (1 / 2 : ℝ) by field_simp [Real.pi_ne_zero]] at h
  have hgauss : ∀ᶠ μ in 𝓝[>] 0, (gaussFloor (diffP N ζ μ) : ℝ) = 0 := by
    filter_upwards [(tendsto_diffP_zero_right hN hζ) (Ioo_mem_nhds (a := -Real.pi / 2)
      (b := Real.pi) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])),
      self_mem_nhdsWithin] with μ h1 h2
    rw [diffP_def, gaussFloor_eq_zero (by simpa [diffP_def] using h1.1)
      (by linarith [(mu2_mem_Ioo N ζ μ).2, Set.mem_Ioi.mp h2]), Int.cast_zero]
  have hres := tendsto_heightFn_of_parts
    (tendsto_heightLead_atTop (N := N) hζ (Real.tendsto_tan_pi_div_two.comp hmu2_lt))
    hlim_tail hgauss
  rwa [show (N : ℝ) / 2 - 1 / 2 - 0 = ((N : ℝ) - 1) / 2 by ring] at hres

/-! ## Limits at $\pi/2^-$ for Even and Odd $N$ -/

private lemma tendsto_phaseA_top_pi_div_two_left {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (fun μ ↦ phaseA N ζ μ - Real.pi * (((N : ℝ) - 1) / 2))
      (𝓝[<] (Real.pi / 2)) (𝓝[<] (Real.pi / 2)) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    have h := ((tendsto_const_nhds (x := (N : ℝ))).mul (tendsto_arctan_div_atTop
      (tanh_half_mem_Ioo hζ).1 Real.tendsto_tan_pi_div_two)).sub_const
      (Real.pi * (((N : ℝ) - 1) / 2))
    rw [show (N : ℝ) * (Real.pi / 2) - Real.pi * (((N : ℝ) - 1) / 2) = Real.pi / 2 by ring] at h
    exact h.congr fun μ ↦ by simp [phaseA_def],
    Eventually.of_forall fun μ ↦ by
      have hlt := mul_lt_mul_of_pos_left
        (Real.arctan_lt_pi_div_two (Real.tan μ / Real.tanh (ζ / 2))) (Nat.cast_pos.mpr hN)
      rw [Set.mem_Iio, phaseA_def]; linarith⟩

/-- Left limit of `generalMu2` at $\pi/2$ for $J_1 = (N - 1)/2$. -/
theorem tendsto_generalMu2_pi_div_two_left {N : ℕ} (hN : 0 < N) {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (generalMu2 N ζ (((N : ℝ) - 1) / 2)) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
  let θ : ℝ → ℝ := fun μ ↦ phaseA N ζ μ - Real.pi * (((N : ℝ) - 1) / 2)
  have htz := (tanh_mem_Ioo hζ).1; have hθ := tendsto_phaseA_top_pi_div_two_left hN hζ
  have htanμ := Real.tendsto_tan_pi_div_two; have htanθ := Real.tendsto_tan_pi_div_two.comp hθ
  have hsinθ : Tendsto (fun μ ↦ Real.sin (θ μ)) (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
    have h := Real.continuous_sin.continuousAt.tendsto.comp (hθ.mono_right nhdsWithin_le_nhds)
    simpa only [Function.comp_def, Real.sin_pi_div_two] using h
  have hrat : Tendsto (fun μ ↦ ((Real.tan (θ μ))⁻¹ - Real.tanh ζ / Real.tan μ) /
      ((Real.tan μ)⁻¹ * (Real.tan (θ μ))⁻¹ + Real.tanh ζ)) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have h := ((tendsto_inv_atTop_zero.comp htanθ).sub
      ((tendsto_const_nhds (x := Real.tanh ζ)).div_atTop htanμ)).div
      (((tendsto_inv_atTop_zero.comp htanμ).mul (tendsto_inv_atTop_zero.comp htanθ)).add
        (tendsto_const_nhds (x := Real.tanh ζ))) (by linarith)
    change Tendsto (fun μ ↦ ((Real.tan (θ μ))⁻¹ - Real.tanh ζ / Real.tan μ) /
      ((Real.tan μ)⁻¹ * (Real.tan (θ μ))⁻¹ + Real.tanh ζ)) (𝓝[<] (Real.pi / 2))
      (𝓝 ((0 - 0) / (0 * 0 + Real.tanh ζ))) at h
    simpa only [sub_zero, zero_mul, zero_add, zero_div] using h
  have harg : Tendsto (fun μ ↦ (Real.tan μ * Real.cos (θ μ) - Real.tanh ζ * Real.sin (θ μ)) /
      (Real.cos (θ μ) + Real.tan μ * Real.tanh ζ * Real.sin (θ μ)))
      (𝓝[<] (Real.pi / 2)) (𝓝 0) := hrat.congr' (by
    filter_upwards [htanμ (Ioi_mem_atTop 0), hsinθ (Ioi_mem_nhds zero_lt_one),
      (hθ.mono_right nhdsWithin_le_nhds) (Ioi_mem_nhds (a := -Real.pi / 2)
        (by linarith [Real.pi_pos])), hθ self_mem_nhdsWithin] with μ htμ hsθ hθ_gt hθ_lt
    rw [Real.tan_eq_sin_div_cos (θ μ)]
    field_simp [(Set.mem_Ioi.mp htμ).ne', (Set.mem_Ioi.mp hsθ).ne', (cos_pos_Ioo hθ_gt hθ_lt).ne'])
  simpa only [Real.arctan_zero] using (Real.continuous_arctan.continuousAt.tendsto.comp harg).congr
    fun μ ↦ (generalMu2_def N ζ (((N : ℝ) - 1) / 2) μ).symm

/-- Left limit of `generalHeightFn` at $\pi/2$ for $J_1 = (N - 1)/2$ and $N \ge 2$. -/
theorem tendsto_generalHeightFn_pi_div_two_left {N : ℕ} (hN : 2 ≤ N) {ζ : ℝ} (hζ : 0 < ζ) :
    Tendsto (generalHeightFn N ζ (((N : ℝ) - 1) / 2)) (𝓝[<] (Real.pi / 2)) (𝓝 (1 / 2)) := by
  let gm := generalMu2 N ζ (((N : ℝ) - 1) / 2)
  have hNpos : 0 < N := by omega
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have htz := (tanh_mem_Ioo hζ).1; have htz2 := tanh_half_mem_Ioo hζ
  set t : ℝ := Real.tanh (ζ / 2); set c : ℝ := 2 / (1 + t ^ 2)
  have hc_lt2 : c < 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos htz2.1]
  have hg_pos : ∀ᶠ b in 𝓝[>] (0 : ℝ), 0 < Real.tan ((N : ℝ) * b) - c * Real.tan b := by
    have hg_deriv : HasDerivAt (fun y : ℝ ↦ Real.tan ((N : ℝ) * y) - c * Real.tan y)
        ((N : ℝ) - c) 0 :=
      (((Real.hasDerivAt_tan (by simp)).comp 0 ((hasDerivAt_id 0).const_mul (N : ℝ))).sub
        ((Real.hasDerivAt_tan (by simp)).const_mul c)).congr_deriv (by simp)
    have hslope : Tendsto (fun b : ℝ ↦ (Real.tan ((N : ℝ) * b) - c * Real.tan b) / b)
        (𝓝[>] 0) (𝓝 ((N : ℝ) - c)) := ((hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))).congr
      fun b ↦ by simp [slope_def_field]
    filter_upwards [hslope (Ioi_mem_nhds (by linarith : 0 < (N : ℝ) - c)),
      self_mem_nhdsWithin] with b hb1 hb2
    simpa [div_mul_cancel₀ _ (Set.mem_Ioi.mp hb2).ne'] using
      mul_pos (Set.mem_Ioi.mp hb1) (Set.mem_Ioi.mp hb2)
  have hβ_lim0 : Tendsto (fun μ ↦ Real.pi / 2 - Real.arctan (Real.tan μ / t))
      (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := Real.pi / 2)).sub
      (tendsto_arctan_div_atTop htz2.1 Real.tendsto_tan_pi_div_two)
    rwa [sub_self] at h
  have hβ_lim : Tendsto (fun μ ↦ Real.pi / 2 - Real.arctan (Real.tan μ / t))
      (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hβ_lim0, Eventually.of_forall fun μ ↦ sub_pos.mpr (Real.arctan_lt_pi_div_two _)⟩
  have hmu2_pos : ∀ᶠ μ in 𝓝[<] (Real.pi / 2), 0 < gm μ := by
    have hθ := tendsto_phaseA_top_pi_div_two_left hNpos hζ
    filter_upwards [hβ_lim hg_pos, hβ_lim self_mem_nhdsWithin,
      (hβ_lim.mono_right nhdsWithin_le_nhds) (Iio_mem_nhds Real.pi_div_two_pos),
      (hθ.mono_right nhdsWithin_le_nhds) (Ioi_mem_nhds Real.pi_div_two_pos),
      hθ self_mem_nhdsWithin, Ioo_mem_nhdsLT Real.pi_div_two_pos]
      with μ hμg hβ_gt hβ_lt hθ_gt hθ_lt hμIoo
    set α := Real.arctan (Real.tan μ / t); set β := Real.pi / 2 - α
    set θ := phaseA N ζ μ - Real.pi * (((N : ℝ) - 1) / 2)
    change 0 < θ at hθ_gt; change θ < Real.pi / 2 at hθ_lt
    have htanβ : 0 < Real.tan β := tan_pos_Ioo hβ_gt hβ_lt
    have htanμ_pos := tan_pos_Ioo hμIoo.1 hμIoo.2
    have hsinθ := Real.sin_pos_of_pos_of_lt_pi hθ_gt (by linarith [Real.pi_pos])
    have hcosθ := cos_pos_Ioo (by linarith [Real.pi_pos]) hθ_lt
    have htanμ_eq : Real.tan μ = t / Real.tan β := by
      rw [show β = Real.pi / 2 - α from rfl, Real.tan_pi_div_two_sub,
        show Real.tan α = Real.tan μ / t from Real.tan_arctan _]; field_simp [htz2.1.ne']
    have htanθ_eq : Real.tan θ = (Real.tan ((N : ℝ) * β))⁻¹ := by
      rw [show θ = Real.pi / 2 - (N : ℝ) * β by dsimp [θ, β, α]; rw [phaseA_def]; ring,
        Real.tan_pi_div_two_sub]
    have hnum_eq : Real.tan μ * Real.sin θ * (Real.tan ((N : ℝ) * β) - c * Real.tan β) =
        Real.tan μ * Real.cos θ - Real.tanh ζ * Real.sin θ := by
      rw [show Real.tan ((N : ℝ) * β) = Real.cos θ / Real.sin θ by
        rw [← inv_inv (Real.tan ((N : ℝ) * β)), ← htanθ_eq, Real.tan_eq_sin_div_cos θ, inv_div]]
      dsimp [c]; rw [htanμ_eq, tanh_eq_two_tanh_half ζ, show Real.tanh (ζ / 2) = t from rfl]
      field_simp [hsinθ.ne', htz2.1.ne', htanβ.ne']
    rw [show gm μ = _ from generalMu2_def N ζ (((N : ℝ) - 1) / 2) μ]
    exact Real.arctan_pos.mpr (div_pos (hnum_eq ▸ mul_pos (mul_pos htanμ_pos hsinθ) hμg)
      (add_pos hcosθ (mul_pos (mul_pos htanμ_pos htz) hsinθ)))
  have hlim_mu2 := tendsto_generalMu2_pi_div_two_left hNpos hζ
  have hlim_lead : Tendsto (fun μ ↦ (N : ℝ) / Real.pi *
      Real.arctan (Real.tan (gm μ) / t)) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    simpa [Real.tan_zero, Real.arctan_zero] using (tendsto_const_nhds (x := (N : ℝ) / Real.pi)).mul
      (Real.continuous_arctan.continuousAt.tendsto.comp (((Real.continuousAt_tan.mpr
        (by rw [Real.cos_zero]; exact one_ne_zero)).tendsto.comp hlim_mu2).div_const _))
  have hdiff_lim : Tendsto (fun μ ↦ gm μ - μ) (𝓝[<] (Real.pi / 2)) (𝓝 (-Real.pi / 2)) := by
    have h := hlim_mu2.sub (tendsto_id.mono_left nhdsWithin_le_nhds); rwa [zero_sub, ← neg_div] at h
  have hdiff_gt : Tendsto (fun μ ↦ gm μ - μ) (𝓝[<] (Real.pi / 2)) (𝓝[>] (-Real.pi / 2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hdiff_lim, ?_⟩
    filter_upwards [hmu2_pos, self_mem_nhdsWithin] with _ h1 h2
    rw [Set.mem_Ioi]; linarith [h1, Set.mem_Iio.mp h2]
  have hlim_tail : Tendsto (fun μ ↦ 1 / Real.pi * Real.arctan (Real.tan (gm μ - μ) / Real.tanh ζ))
      (𝓝[<] (Real.pi / 2)) (𝓝 (-1 / 2)) := by
    have h := (tendsto_const_nhds (x := 1 / Real.pi)).mul (tendsto_arctan_div_atBot htz
      ((by simpa [neg_div] using Real.tendsto_tan_neg_pi_div_two :
        Tendsto Real.tan (𝓝[>] (-Real.pi / 2)) atBot).comp hdiff_gt))
    rwa [show 1 / Real.pi * -(Real.pi / 2) = (-1 / 2 : ℝ) by field_simp [Real.pi_ne_zero]] at h
  have hsub := hlim_lead.sub hlim_tail; rw [show (0 : ℝ) - -1 / 2 = 1 / 2 by norm_num] at hsub
  refine hsub.congr' ?_
  filter_upwards [hmu2_pos, self_mem_nhdsWithin,
    hdiff_lim (Iio_mem_nhds (by linarith [Real.pi_pos] : -Real.pi / 2 < Real.pi / 2))]
    with μ h1 h2 h3
  rw [generalHeightFn_def, gaussFloor_eq_zero (by linarith [Set.mem_Iio.mp h2]) h3,
    Int.cast_zero, sub_zero]

/-- Left limit of `heightFn` at $\pi/2$ for even $N \ge 2$. -/
theorem tendsto_heightFn_pi_div_two_left {N : ℕ} (hN : 0 < N) (hNeven : Even N)
    {ζ : ℝ} (hζ : 0 < ζ) : Tendsto (heightFn N ζ) (𝓝[<] (Real.pi / 2)) (𝓝 (1 / 2)) := by
  rcases hNeven with ⟨r, rfl⟩
  exact (tendsto_generalHeightFn_pi_div_two_left (by omega : 2 ≤ r + r) hζ).congr
    fun μ ↦ generalHeightFn_eq_heightFn ⟨r, rfl⟩ ((isValidBQN_iff _ _).mpr ⟨0, by simp⟩)

/-! ## $N = 2$ Degeneracy, $h > 1/2$ for Even $N \ge 4$, and Boundary Degeneration -/

/-- For $N = 2$, the height function is identically equal to $1/2$ on $(0, \pi/2)$. -/
theorem heightFn_two_eq_half {ζ μ₁ : ℝ} (hζ : 0 < ζ) (hμ : μ₁ ∈ Set.Ioo 0 (Real.pi / 2)) :
    heightFn 2 ζ μ₁ = 1 / 2 := by
  set t : ℝ := Real.tanh (ζ / 2); have htpos : 0 < t := (tanh_half_mem_Ioo hζ).1
  set α : ℝ := Real.arctan (Real.tan μ₁ / t)
  have hα_pos : 0 < α := Real.arctan_pos.mpr (div_pos (tan_pos_Ioo hμ.1 hμ.2) htpos)
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hsα := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
  have hcα := cos_pos_Ioo (by linarith [Real.pi_pos]) hα_lt
  have htanμ_eq : Real.tan μ₁ = t * (Real.sin α / Real.cos α) := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan, mul_div_cancel₀ _ htpos.ne']
  have ht_eq : Real.tanh (ζ / 2) = t := rfl; have h1t2 : 1 + t ^ 2 ≠ 0 := by positivity
  have hden_nz : Real.sin (2 * α) - Real.tan μ₁ * Real.tanh ζ * Real.cos (2 * α) ≠ 0 := by
    rw [two_mul α, Real.sin_add, Real.cos_add, htanμ_eq, tanh_eq_two_tanh_half ζ, ht_eq,
      show (Real.sin α * Real.cos α + Real.cos α * Real.sin α) -
        t * (Real.sin α / Real.cos α) * (2 * t / (1 + t ^ 2)) *
          (Real.cos α * Real.cos α - Real.sin α * Real.sin α) =
        2 * Real.sin α * (Real.cos α ^ 2 + t ^ 2 * Real.sin α ^ 2) /
          (Real.cos α * (1 + t ^ 2)) by field_simp [hcα.ne', h1t2]; ring]; positivity
  have hmu2Tan : mu2Tan 2 ζ μ₁ = t * Real.cos α / Real.sin α := by
    rw [mu2Tan_def, show phaseA 2 ζ μ₁ = 2 * α by rw [phaseA_def]; push_cast; rfl,
      div_eq_iff hden_nz, two_mul α, Real.sin_add, Real.cos_add, htanμ_eq,
      tanh_eq_two_tanh_half ζ, ht_eq]; field_simp [hsα.ne', hcα.ne', h1t2]; ring
  have hmu2_pos : 0 < mu2 2 ζ μ₁ := mu2_def 2 ζ μ₁ ▸ hmu2Tan ▸ Real.arctan_pos.mpr (by positivity)
  have hmu2_lt := (mu2_mem_Ioo 2 ζ μ₁).2
  rw [heightFn_def, show ((2 : ℕ) : ℝ) = 2 by norm_num,
    show Real.tan (mu2 2 ζ μ₁) / Real.tanh (ζ / 2) = Real.tan (Real.pi / 2 - α) by
      rw [mu2_def, Real.tan_arctan, hmu2Tan, ht_eq, Real.tan_pi_div_two_sub,
        Real.tan_eq_sin_div_cos]; field_simp [htpos.ne', hsα.ne', hcα.ne'],
    show Real.tan (mu2 2 ζ μ₁ - μ₁) / Real.tanh ζ = Real.tan (Real.pi / 2 - 2 * α) by
      rw [tan_sub_eq_div_tan (cos_pos_Ioo (by linarith [Real.pi_pos, hmu2_pos]) hmu2_lt).ne'
        (cos_pos_Ioo (by linarith [Real.pi_pos, hμ.1]) hμ.2).ne', mu2_def, Real.tan_arctan, hmu2Tan,
        htanμ_eq, tanh_eq_two_tanh_half ζ, ht_eq, Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos,
        two_mul α, Real.sin_add, Real.cos_add]
      field_simp [htpos.ne', hsα.ne', hcα.ne', h1t2]; ring,
    Real.arctan_tan (by linarith) (by linarith), Real.arctan_tan (by linarith) (by linarith),
    gaussFloor_eq_zero (by linarith [hmu2_pos, hμ.2]) (by linarith [hmu2_lt, hμ.1]),
    Int.cast_zero, sub_zero]; field_simp [Real.pi_ne_zero]; ring

private lemma phaseA_lambdaStar_top_sub_one {r : ℕ} (hr : 2 ≤ r) {ζ : ℝ} (hζ : 0 < ζ) :
    phaseA (r + r) ζ (lambdaStar (r + r) ζ ((((r + r : ℕ) : ℝ) - 1) / 2 - 1)) =
      ((r : ℝ) - 1) * Real.pi := by
  have hNreal : (0 : ℝ) < ((r + r : ℕ) : ℝ) := by positivity
  set J₁ : ℝ := (((r + r : ℕ) : ℝ) - 1) / 2
  have hm_eq : J₁ - 1 + 1 / 2 = (r : ℝ) - 1 := by dsimp [J₁]; push_cast; ring
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by exact_mod_cast (by omega : 0 < (r : ℤ) - 1)
  have hA := phaseA_lambdaStar (by omega : 0 < r + r) hζ
    (by rw [hm_eq]; linarith [mul_pos (div_pos Real.pi_pos hNreal) hr1, Real.pi_pos])
    (by rw [hm_eq, div_mul_eq_mul_div, div_lt_div_iff₀ hNreal two_pos]; push_cast
        nlinarith [Real.pi_pos]) (J₁ := J₁ - 1)
  rwa [hm_eq, mul_comm] at hA

private lemma trig_top_ratio_id (N : ℕ) {t β : ℝ} (ht0 : t ≠ 0) (hsβ : Real.sin β ≠ 0) :
    let d := Real.sin ((N : ℝ) * β) +
      t * (Real.cos β / Real.sin β) * (2 * t / (1 + t ^ 2)) * Real.cos ((N : ℝ) * β)
    d ≠ 0 →
    ((t * (Real.cos β / Real.sin β) * Real.sin ((N : ℝ) * β) -
        (2 * t / (1 + t ^ 2)) * Real.cos ((N : ℝ) * β)) / d) / t * (Real.cos β / Real.sin β) - 1 =
      Real.sin (((N : ℝ) - 2) * β) / (Real.sin β ^ 2 * d) := by
  intro d hden; have h1t2 : 1 + t ^ 2 ≠ 0 := by positivity
  have hnum : (t * (Real.cos β / Real.sin β) * Real.sin ((N : ℝ) * β) -
        (2 * t / (1 + t ^ 2)) * Real.cos ((N : ℝ) * β)) * Real.cos β - d * (t * Real.sin β) =
      t / Real.sin β * Real.sin (((N : ℝ) - 2) * β) := by
    dsimp [d]; rw [show ((N : ℝ) - 2) * β = (N : ℝ) * β - (β + β) by ring, Real.sin_sub,
      Real.sin_add, Real.cos_add]; field_simp [hsβ, h1t2]; ring
  rw [show ((t * (Real.cos β / Real.sin β) * Real.sin ((N : ℝ) * β) -
      (2 * t / (1 + t ^ 2)) * Real.cos ((N : ℝ) * β)) / d) / t * (Real.cos β / Real.sin β) - 1 =
      ((t * (Real.cos β / Real.sin β) * Real.sin ((N : ℝ) * β) -
        (2 * t / (1 + t ^ 2)) * Real.cos ((N : ℝ) * β)) * Real.cos β - d * (t * Real.sin β)) /
        (d * (t * Real.sin β)) by field_simp [ht0, hsβ, hden], hnum]
  field_simp [ht0, hsβ, hden]

private lemma mu2TanDen_ne_zero_top {r : ℕ} (hr : 2 ≤ r) {ζ μ₁ : ℝ} (hζ : 0 < ζ)
    (hμ : μ₁ ∈ Set.Ioo (singularK (r + r) ζ ((((r + r : ℕ) : ℝ) - 1) / 2)) (Real.pi / 2)) :
    0 < (-1 : ℝ) ^ ((r : ℤ) - 1) * mu2TanDen (r + r) ζ μ₁ ∧ mu2TanDen (r + r) ζ μ₁ ≠ 0 := by
  set m : ℤ := (r : ℤ) - 1
  have hnot : ¬ ((m : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2) := by dsimp [m]; push_cast; linarith
  refine mu2TanDen_ne_zero_on_Ioo (by omega : 2 ≤ r + r) ⟨r, rfl⟩ hζ (by omega)
    (by dsimp [m]; push_cast; linarith) ?_
  rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
    show (m : ℝ) + 1 / 2 = (((r + r : ℕ) : ℝ) - 1) / 2 by dsimp [m]; push_cast; ring]

/-- For even $N \ge 4$, the top branch $(K^{(N-1)/2}, \pi/2)$ lies strictly above $1/2$. -/
theorem half_lt_heightFn_top {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N) {ζ μ₁ : ℝ} (hζ : 0 < ζ)
    (hμ : μ₁ ∈ Set.Ioo (singularK N ζ (((N : ℝ) - 1) / 2)) (Real.pi / 2)) :
    (1 / 2 : ℝ) < heightFn N ζ μ₁ := by
  rcases hNeven with ⟨r, rfl⟩; have hr : 2 ≤ r := by omega
  have hNpos : 0 < r + r := by omega
  have hNreal : (0 : ℝ) < ((r + r : ℕ) : ℝ) := by positivity
  set J₁ : ℝ := (((r + r : ℕ) : ℝ) - 1) / 2; set m : ℤ := (r : ℤ) - 1
  have hJ_eq : (m : ℝ) + 1 / 2 = J₁ := by dsimp [m, J₁]; push_cast; ring
  have hmN : (m : ℝ) + 1 / 2 ≤ J₁ := le_of_eq hJ_eq
  have hK_spec := hJ_eq ▸ singularK_spec (by omega : 2 ≤ r + r) hζ (by dsimp [m]; omega) hmN
  have hK_mem := hJ_eq ▸ singularK_mem_Ioo (by omega : 2 ≤ r + r) hζ (by dsimp [m]; omega) hmN
  have hμ0 : 0 < μ₁ := lt_trans hK_mem.2.1 hμ.1
  have hμ_in : μ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [Real.pi_pos], hμ.2⟩
  have ht := tanh_half_mem_Ioo hζ; set t : ℝ := Real.tanh (ζ / 2)
  set α : ℝ := Real.arctan (Real.tan μ₁ / t); set β : ℝ := Real.pi / 2 - α
  have hα_pos : 0 < α := Real.arctan_pos.mpr (div_pos (tan_pos_Ioo hμ0 hμ.2) ht.1)
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hβ_pos : 0 < β := sub_pos.mpr hα_lt
  have hsβ := Real.sin_pos_of_pos_of_lt_pi hβ_pos (by dsimp [β]; linarith)
  have hA_lo : ((r : ℝ) - 1) * Real.pi < phaseA (r + r) ζ μ₁ := by
    have hlt := strictMonoOn_phaseA hNpos hζ
      ⟨lambdaStar_gt_neg_pi_div_two _ _ _, lambdaStar_lt_pi_div_two _ _ _⟩ hμ_in
      (lt_trans hK_spec.1.1 hμ.1)
    linarith [phaseA_lambdaStar_top_sub_one hr hζ]
  have hNβ_lt : ((r + r : ℕ) : ℝ) * β < Real.pi := by
    linarith [show ((r + r : ℕ) : ℝ) * β = (r : ℝ) * Real.pi - phaseA (r + r) ζ μ₁ by
      dsimp [β]; rw [phaseA_def]; push_cast; ring]
  have hsin_N2β := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 2 < r + r) :
      (2 : ℝ) < ((r + r : ℕ) : ℝ))) hβ_pos) (by nlinarith [Real.pi_pos])
  have hvalid : IsValidBQN (r + r) J₁ := (isValidBQN_even_iff ⟨r, rfl⟩ _).mpr ⟨m, hJ_eq.symm⟩
  set θ : ℝ := phaseA (r + r) ζ μ₁ - Real.pi * J₁
  have hθ_eq : θ = Real.pi / 2 - ((r + r : ℕ) : ℝ) * β := by
    dsimp [θ, β, J₁]; rw [phaseA_def]; push_cast; ring
  have hθ_lo : -Real.pi / 2 < θ := by rw [hθ_eq]; linarith
  have hθ_hi : θ < Real.pi / 2 := by rw [hθ_eq]; linarith [mul_pos hNreal hβ_pos]
  have hden₀_pos : 0 < Real.cos θ + Real.tan μ₁ * Real.tanh ζ * Real.sin θ := by
    rw [show Real.cos θ + Real.tan μ₁ * Real.tanh ζ * Real.sin θ =
      (-1 : ℝ) ^ m * mu2TanDen (r + r) ζ μ₁ by
      dsimp [θ]; rw [← hJ_eq, cos_sub_half_int_pi, sin_sub_half_int_pi, mu2TanDen_def]; ring]
    exact (mu2TanDen_ne_zero_top hr hζ hμ).1
  have htan_mu2_eq : Real.tan (mu2 (r + r) ζ μ₁) = (Real.tan μ₁ * Real.cos θ -
      Real.tanh ζ * Real.sin θ) / (Real.cos θ + Real.tan μ₁ * Real.tanh ζ * Real.sin θ) := by
    rw [← generalMu2_eq_mu2 ⟨r, rfl⟩ hvalid, generalMu2_def, Real.tan_arctan]
  have htanα_eq : Real.tan α = Real.cos β / Real.sin β := by
    rw [← inv_div, ← Real.tan_eq_sin_div_cos, show β = Real.pi / 2 - α from rfl,
      Real.tan_pi_div_two_sub, inv_inv]
  have htanμ_eq : Real.tan μ₁ = t * (Real.cos β / Real.sin β) := by
    rw [← htanα_eq, show Real.tan α = Real.tan μ₁ / t from Real.tan_arctan _]
    exact (mul_div_cancel₀ _ ht.1.ne').symm
  have harc_gt : Real.pi / 2 - α < Real.arctan (Real.tan (mu2 (r + r) ζ μ₁) / t) := by
    have hcθ : Real.cos θ = Real.sin (((r + r : ℕ) : ℝ) * β) := by
      rw [hθ_eq, Real.cos_pi_div_two_sub]
    have hsθ : Real.sin θ = Real.cos (((r + r : ℕ) : ℝ) * β) := by
      rw [hθ_eq, Real.sin_pi_div_two_sub]
    have hdiff_id := trig_top_ratio_id (r + r) ht.1.ne' hsβ.ne' (by
      rw [← hcθ, ← hsθ, ← htanμ_eq, ← tanh_eq_two_tanh_half ζ]; exact hden₀_pos.ne')
    rw [← hcθ, ← hsθ, ← htanμ_eq, ← tanh_eq_two_tanh_half ζ, ← htan_mu2_eq, ← htanα_eq] at hdiff_id
    have hrat : 1 < Real.tan (mu2 (r + r) ζ μ₁) / t * Real.tan α := by
      rw [← sub_pos, hdiff_id]; exact div_pos hsin_N2β (mul_pos (sq_pos_of_pos hsβ) hden₀_pos)
    have harc := Real.arctan_strictMono (show Real.tan (Real.pi / 2 - α) <
        Real.tan (mu2 (r + r) ζ μ₁) / t by
      rw [Real.tan_pi_div_two_sub]
      exact (inv_lt_iff_one_lt_mul₀ (tan_pos_Ioo hα_pos hα_lt)).mpr hrat)
    rwa [Real.arctan_tan (by linarith) (by linarith)] at harc
  have hdiff_in : diffP (r + r) ζ μ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) :=
    ⟨diffP_gt_neg_pi_div_two_top (by omega : 2 ≤ r + r) ⟨r, rfl⟩ hζ hμ,
      by rw [diffP_def]; linarith [(mu2_mem_Ioo (r + r) ζ μ₁).2, hμ0]⟩
  have htan_tail : Real.tan (mu2 (r + r) ζ μ₁ - μ₁) / Real.tanh ζ = Real.tan (-θ) := by
    have hcosθ := (cos_pos_Ioo hθ_lo hθ_hi).ne'; have h1μ : 1 + Real.tan μ₁ ^ 2 ≠ 0 := by positivity
    rw [tan_sub_eq_div_tan (cos_pos_Ioo (mu2_mem_Ioo (r + r) ζ μ₁).1
        (mu2_mem_Ioo (r + r) ζ μ₁).2).ne' (cos_pos_Ioo hμ_in.1 hμ_in.2).ne',
      htan_mu2_eq, Real.tan_neg, Real.tan_eq_sin_div_cos θ,
      show 1 + (Real.tan μ₁ * Real.cos θ - Real.tanh ζ * Real.sin θ) /
          (Real.cos θ + Real.tan μ₁ * Real.tanh ζ * Real.sin θ) * Real.tan μ₁ =
          Real.cos θ * (1 + Real.tan μ₁ ^ 2) /
            (Real.cos θ + Real.tan μ₁ * Real.tanh ζ * Real.sin θ) by
        field_simp [hden₀_pos.ne']; ring]
    field_simp [hden₀_pos.ne', hcosθ, h1μ, (tanh_mem_Ioo hζ).1.ne']; ring
  rw [heightFn_def, ← diffP_def (r + r) ζ μ₁, gaussFloor_eq_zero hdiff_in.1 hdiff_in.2,
    Int.cast_zero, sub_zero, diffP_def, htan_tail, Real.arctan_tan (by linarith) (by linarith),
    show 1 / Real.pi * -θ = J₁ - ((r + r : ℕ) : ℝ) / Real.pi * α by
      dsimp [θ]; rw [phaseA_def]; field_simp [Real.pi_ne_zero]; ring]
  have hstrict := sub_lt_sub_right (mul_lt_mul_of_pos_left (by linarith : Real.pi / 2 <
    Real.arctan (Real.tan (mu2 (r + r) ζ μ₁) / t) + α) (div_pos hNreal Real.pi_pos)) J₁
  have hhalf : ((r + r : ℕ) : ℝ) / Real.pi * (Real.pi / 2) - J₁ = 1 / 2 := by
    dsimp [J₁]; field_simp [Real.pi_ne_zero]; ring
  linarith

private lemma ne_singularK_of_bae1 {N : ℕ} (hN : 2 ≤ N) {ζ J₁ l₁ l₂ : ℝ} (hζ : 0 < ζ)
    {m : ℤ} (hm : 1 ≤ m) (hmN : (m : ℝ) + 1 / 2 ≤ ((N : ℝ) - 1) / 2) (hJ : (m : ℝ) + 1 / 2 = J₁)
    (hl₁ : l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hl₂ : l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hcd : Real.cos (l₁ - l₂) ≠ 0)
    (hA : phaseA N ζ l₁ = Real.pi * J₁ + Real.arctan (Real.tan (l₁ - l₂) / Real.tanh ζ))
    (heq : l₁ = singularK N ζ J₁) : False := by
  have hc1 := (cos_pos_Ioo hl₁.1 hl₁.2).ne'; have hc2 := (cos_pos_Ioo hl₂.1 hl₂.2).ne'
  have h12 : 1 + Real.tan l₁ * Real.tan l₂ ≠ 0 := fun h0 ↦ hcd <| by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos] at h0
    rw [Real.cos_sub]; field_simp [hc1, hc2] at h0; simpa using h0
  set θ : ℝ := phaseA N ζ l₁ - Real.pi * J₁
  have hcosθ : Real.cos θ ≠ 0 := (cos_pos_Ioo
    (by linarith [Real.neg_pi_div_two_lt_arctan (Real.tan (l₁ - l₂) / Real.tanh ζ)])
    (by linarith [Real.arctan_lt_pi_div_two (Real.tan (l₁ - l₂) / Real.tanh ζ)])).ne'
  have htan_eq : Real.tan (l₁ - l₂) / Real.tanh ζ = Real.tan θ := by
    rw [← Real.tan_arctan (Real.tan (l₁ - l₂) / Real.tanh ζ)]; congr 1; dsimp [θ]; linarith
  rw [tan_sub_eq_div_tan hc1 hc2, Real.tan_eq_sin_div_cos θ, div_div,
    div_eq_div_iff (mul_ne_zero h12 (tanh_mem_Ioo hζ).1.ne') hcosθ] at htan_eq
  have hmul_eq : Real.tan l₂ * (Real.cos θ + Real.tan l₁ * Real.tanh ζ * Real.sin θ) =
      Real.tan l₁ * Real.cos θ - Real.tanh ζ * Real.sin θ := by linarith
  have hden_0 : Real.cos θ + Real.tan l₁ * Real.tanh ζ * Real.sin θ = 0 := by
    have hKz := (singularK_spec hN hζ hm hmN).2
    rw [hJ, ← heq, mu2TanDen_def] at hKz
    dsimp [θ]; rw [← hJ, cos_sub_half_int_pi, sin_sub_half_int_pi]
    linear_combination (-1 : ℝ) ^ m * hKz
  have hnum_pos := (singularK_num_pos_and_cont hN hζ hm hmN).2.1; rw [hJ, ← heq] at hnum_pos
  have hnum_eq : Real.tan l₁ * Real.cos θ - Real.tanh ζ * Real.sin θ = (-1 : ℝ) ^ m *
      (Real.tan l₁ * Real.sin (phaseA N ζ l₁) + Real.tanh ζ * Real.cos (phaseA N ζ l₁)) := by
    dsimp [θ]; rw [← hJ, cos_sub_half_int_pi, sin_sub_half_int_pi]; ring
  rw [hden_0, mul_zero, hnum_eq] at hmul_eq; exact hnum_pos.ne hmul_eq

/-- Any solution `(l₁, l₂) ∈ (-π/2, π/2)²` of `SatisfiesLogBAE` with `cos (l₁ - l₂) ≠ 0` and
$J_1 = (N - 1)/2$ (for even $N \ge 4$) satisfies $1/2 < J_2$. -/
theorem lt_bqn_of_satisfiesLogBAE_top {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N)
    {ζ J₂ l₁ l₂ : ℝ} (hζ : 0 < ζ) (hl₁ : l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hl₂ : l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hcd : Real.cos (l₁ - l₂) ≠ 0)
    (h : SatisfiesLogBAE N ζ (((N : ℝ) - 1) / 2) J₂ l₁ l₂) : (1 / 2 : ℝ) < J₂ := by
  rcases hNeven with ⟨r, rfl⟩; have hr : 2 ≤ r := by omega
  have hNpos : 0 < r + r := by omega
  have hNreal : (0 : ℝ) < ((r + r : ℕ) : ℝ) := by positivity
  set J₁ : ℝ := (((r + r : ℕ) : ℝ) - 1) / 2; set m : ℤ := (r : ℤ) - 1
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hJ_eq : (m : ℝ) + 1 / 2 = J₁ := by dsimp [m, J₁]; push_cast; ring
  have hmN : (m : ℝ) + 1 / 2 ≤ J₁ := le_of_eq hJ_eq
  obtain ⟨hbae1, hbae2⟩ := (satisfiesLogBAE_iff _ _ _ _ _ _).mp h
  have hA_eq : phaseA (r + r) ζ l₁ = Real.pi * J₁ + Real.arctan (Real.tan (l₁ - l₂) / Real.tanh ζ)
      + Real.pi * (gaussFloor (l₁ - l₂) : ℝ) := by
    have hbae1' := hbae1; rw [satisfiesLogBAE1_iff] at hbae1'
    have hmul := congr_arg (fun x ↦ ((r + r : ℕ) : ℝ) / 2 * x) hbae1'
    rw [phaseA_def]; field_simp [hNreal.ne'] at hmul ⊢; linarith
  have hA_lt : phaseA (r + r) ζ l₁ < (r : ℝ) * Real.pi := by
    rw [phaseA_def]
    linarith [mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two (Real.tan l₁ / Real.tanh (ζ / 2)))
      hNreal, show ((r + r : ℕ) : ℝ) * (Real.pi / 2) = (r : ℝ) * Real.pi by push_cast; ring]
  have hpiJ : Real.pi * J₁ = (r : ℝ) * Real.pi - Real.pi / 2 := by dsimp [J₁]; push_cast; ring
  have harc_gt := Real.neg_pi_div_two_lt_arctan (Real.tan (l₁ - l₂) / Real.tanh ζ)
  have hdiff_lt : l₁ - l₂ < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hgt := lt_of_le_of_ne hge fun heq ↦ hcd (by rw [← heq, Real.cos_pi_div_two])
    rw [gaussFloor_eq_one hgt (by linarith [hl₁.2, hl₂.1, Real.pi_pos]),
      Int.cast_one, mul_one, hpiJ] at hA_eq; linarith
  have hdiff_gt : -Real.pi / 2 < l₁ - l₂ := by
    by_contra hle; push Not at hle
    have hlt := lt_of_le_of_ne hle fun heq ↦
      hcd (by rw [heq, neg_div, Real.cos_neg, Real.cos_pi_div_two])
    rw [gaussFloor_eq_neg_one (by linarith [hl₁.1, hl₂.2, Real.pi_pos]) hlt,
      Int.cast_neg, Int.cast_one, mul_neg_one, hpiJ] at hA_eq
    have hA_pos : 0 < phaseA (r + r) ζ l₁ := by
      nlinarith [Real.pi_pos, show (2 : ℝ) ≤ r by exact_mod_cast hr]
    have hl₁_pos : 0 < l₁ := by
      by_contra hl1; push Not at hl1
      have hAle := (strictMonoOn_phaseA hNpos hζ).monotoneOn hl₁
        ⟨by linarith [Real.pi_pos], Real.pi_div_two_pos⟩ hl1
      rw [phaseA_zero] at hAle; linarith
    linarith [hl₂.2]
  rw [gaussFloor_eq_zero hdiff_gt hdiff_lt, Int.cast_zero, mul_zero, add_zero] at hA_eq
  have hstar_lt : lambdaStar (r + r) ζ (J₁ - 1) < l₁ := by
    by_contra hle; push Not at hle
    have hAle := (strictMonoOn_phaseA hNpos hζ).monotoneOn hl₁
      ⟨lambdaStar_gt_neg_pi_div_two _ _ _, lambdaStar_lt_pi_div_two _ _ _⟩ hle
    rw [phaseA_lambdaStar_top_sub_one hr hζ] at hAle; linarith
  set K : ℝ := singularK (r + r) ζ J₁
  have hvalid : IsValidBQN (r + r) J₁ := (isValidBQN_even_iff ⟨r, rfl⟩ _).mpr ⟨m, hJ_eq.symm⟩
  have hmu2_of : mu2TanDen (r + r) ζ l₁ ≠ 0 → l₂ = mu2 (r + r) ζ l₁ := fun hd ↦
    ((satisfiesLogBAE1_iff_mu2 hNpos ⟨r, rfl⟩ hζ hvalid hl₁ hl₂ hcd hd).mp hbae1).1
  have hK_lt : K < l₁ := by
    rcases lt_trichotomy l₁ K with hlt | heq | hgt
    · set m' : ℤ := (r : ℤ) - 2
      have hm'N : (m' : ℝ) + 1 < ((r + r : ℕ) : ℝ) / 2 := by dsimp [m']; push_cast; linarith
      have hden_ne : mu2TanDen (r + r) ζ l₁ ≠ 0 := fun h0 ↦ by
        have hs := mu2TanDen_sign_left (by omega : 2 ≤ r + r) hζ hm1 hmN
          ⟨by rwa [hJ_eq], by rwa [hJ_eq]⟩
        rw [h0, mul_zero] at hs; exact lt_irrefl 0 hs
      have hdiff_lt_K := diffP_lt_neg_pi_div_two_of_mem (by omega : 2 ≤ r + r) ⟨r, rfl⟩
        hζ (by dsimp [m']; omega) hm'N ⟨by rwa [show (m' : ℝ) + 1 / 2 = J₁ - 1 by
          dsimp [m', J₁]; push_cast; ring], by rwa [show (m' : ℝ) + 3 / 2 = J₁ by
          dsimp [m', J₁]; push_cast; ring]⟩
      rw [diffP_def, ← hmu2_of hden_ne] at hdiff_lt_K; linarith
    · exact False.elim (ne_singularK_of_bae1 (by omega : 2 ≤ r + r) hζ hm1 hmN
        hJ_eq hl₁ hl₂ hcd hA_eq heq)
    · exact hgt
  rw [satisfiesLogBAE2_iff, hmu2_of (mu2TanDen_ne_zero_top hr hζ ⟨hK_lt, hl₁.2⟩).2] at hbae2
  have hJ2_eq : J₂ = heightFn (r + r) ζ l₁ := by
    have hmul := congr_arg (fun x ↦ ((r + r : ℕ) : ℝ) / (2 * Real.pi) * x) hbae2
    rw [heightFn_def]; field_simp [hNreal.ne', Real.pi_ne_zero] at hmul ⊢; linarith
  rw [hJ2_eq]; exact half_lt_heightFn_top hN ⟨r, rfl⟩ hζ ⟨hK_lt, hl₁.2⟩

/-- For even $N \ge 4$ and $\zeta > 0$, no pair $(\lambda_1, \lambda_2) \in (-\pi/2, \pi/2)^2$
with $\cos(\lambda_1 - \lambda_2) \ne 0$ satisfies `SatisfiesLogBAE` for any of the eight boundary
pairs $(\pm(N-1)/2, \pm 1/2)$ or $(\pm 1/2, \pm(N-1)/2)$. -/
theorem no_interior_logBAE_boundary_pair {N : ℕ} (hN : 4 ≤ N) (hNeven : Even N)
    {ζ : ℝ} (hζ : 0 < ζ) {J₁ J₂ : ℝ}
    (hpair : (J₁ = ((N : ℝ) - 1) / 2 ∧ (J₂ = 1 / 2 ∨ J₂ = -1 / 2)) ∨
      (J₁ = -(((N : ℝ) - 1) / 2) ∧ (J₂ = 1 / 2 ∨ J₂ = -1 / 2)) ∨
      (J₂ = ((N : ℝ) - 1) / 2 ∧ (J₁ = 1 / 2 ∨ J₁ = -1 / 2)) ∨
      (J₂ = -(((N : ℝ) - 1) / 2) ∧ (J₁ = 1 / 2 ∨ J₁ = -1 / 2)))
    {l₁ l₂ : ℝ} (hl₁ : l₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hl₂ : l₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (hcd : Real.cos (l₁ - l₂) ≠ 0) :
    ¬ SatisfiesLogBAE N ζ J₁ J₂ l₁ l₂ := by
  intro h
  have hneg_mem : ∀ {x : ℝ}, x ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) →
      -x ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := fun hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hdiff_ne_int : ∀ k : ℤ, (2 * (l₁ - l₂) + Real.pi) / (2 * Real.pi) ≠ (k : ℝ) := by
    intro k hk; have hpi : 0 < 2 * Real.pi := by positivity
    have hkeq := (div_eq_iff hpi.ne').mp hk
    have h1 : (-1 : ℤ) < 2 * k :=
      by exact_mod_cast (by nlinarith [hl₁.1, hl₂.2, Real.pi_pos, hkeq] : (-1 : ℝ) < 2 * (k : ℝ))
    have h2 : 2 * k < (3 : ℤ) :=
      by exact_mod_cast (by nlinarith [hl₁.2, hl₂.1, Real.pi_pos, hkeq] : 2 * (k : ℝ) < 3)
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [Int.cast_zero, zero_mul] at hkeq
      exact hcd (by rw [show l₁ - l₂ = -Real.pi / 2 by linarith [hkeq], neg_div,
        Real.cos_neg, Real.cos_pi_div_two])
    · simp only [Int.cast_one, one_mul] at hkeq
      exact hcd (by rw [show l₁ - l₂ = Real.pi / 2 by linarith [hkeq], Real.cos_pi_div_two])
  have htop : ∀ {a b J : ℝ}, a ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) →
      b ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) → Real.cos (a - b) ≠ 0 →
      (J = 1 / 2 ∨ J = -1 / 2) → ¬ SatisfiesLogBAE N ζ (((N : ℝ) - 1) / 2) J a b := by
    intro a b J ha hb hcab hJ hs
    have hgt := lt_bqn_of_satisfiesLogBAE_top hN hNeven hζ ha hb hcab hs
    rcases hJ with rfl | rfl <;> linarith
  have hneg_half : ∀ {J : ℝ}, J = 1 / 2 ∨ J = -1 / 2 → -J = 1 / 2 ∨ -J = -1 / 2 := fun hJ ↦ by
    rcases hJ with rfl | rfl <;> [right; left] <;> norm_num
  rcases hpair with ⟨rfl, hJ2⟩ | ⟨rfl, hJ2⟩ | ⟨rfl, hJ1⟩ | ⟨rfl, hJ1⟩
  · exact htop hl₁ hl₂ hcd hJ2 h
  · have hneg := satisfiesLogBAE_neg hdiff_ne_int h; rw [neg_neg] at hneg
    exact htop (hneg_mem hl₁) (hneg_mem hl₂)
      (by rwa [show -l₁ - -l₂ = -(l₁ - l₂) by ring, Real.cos_neg]) (hneg_half hJ2) hneg
  · exact htop hl₂ hl₁ (by rwa [show l₂ - l₁ = -(l₁ - l₂) by ring, Real.cos_neg])
      hJ1 (satisfiesLogBAE_swap h)
  · have hneg := satisfiesLogBAE_neg hdiff_ne_int h; rw [neg_neg] at hneg
    exact htop (hneg_mem hl₂) (hneg_mem hl₁) (by rwa [show -l₂ - -l₁ = l₁ - l₂ by ring])
      (hneg_half hJ1) (satisfiesLogBAE_swap hneg)

end Papers.arxiv_2409_05362
