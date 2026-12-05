module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
José Afonso Barrionuevo, Felipe Gonçalves, José Victor Medeiros, Lucas Oliveira, "On the Uniqueness
of the Norton-Sullivan Quasiconformal extension", arXiv:2409.19805v2 (2026-01-30),
https://arxiv.org/abs/2409.19805v2. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2409.19805/README.md. -/

public import Papers.arxiv_2409_19805.Quasiconformal

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sections 1.1–1.2 Results on the Norton–Sullivan Family and `BLip(ℝ)` (`arxiv-2409.19805`)

Formalization of all mathematical results in Sections 1.1–1.2 of Barrionuevo, Gonçalves, Medeiros,
and Oliveira, *On the Uniqueness of the Norton-Sullivan Quasiconformal extension*
(`FinalBGOM.tex`), in `namespace Papers.«arxiv-2409.19805»`.

## Main declarations

- **Inclusions & `TendstoBLPlus` / `(P1)` APIs**:
  `IsBiLipschitzHomeo.isQuasisymmetricHomeo`, `isBiLipschitzHomeo_pwLinear`,
  `not_isBiLipschitzC1_pwLinear`, `tendstoBLPlus_const`,
  `isAdmissibleExtension_p1_iff_tendstoUniformlyOn`.
- **Affine group action on `𝒜`**: `IsAdmissibleExtension.actExtension`, `actExtension_mul`,
  `actExtension_one`.
- **Norton–Sullivan family & admissibility**: `actExtension_nortonSullivanBase`,
  `nortonSullivanMap_one_two_eq_nortonSullivanExt`, `nortonSullivanExt_mul`,
  `isAdmissibleExtension_nortonSullivanMap`.
- **Quasiconformality and `α = 0` failure**: `isQuasiconformalUHP_nortonSullivanExt`,
  `norm_beltramiCoeff_nortonSullivanMap_eq`, `isQuasiconformalUHP_nortonSullivanMap`,
  `not_isQuasiconformalUHP_nortonSullivan_zero`,
  `not_isQuasiconformalUHP_nortonSullivan_zero_sinPerturbed`.
- **Section 1.1 converse & cubic counterexample**:
  `isBiLipschitzHomeo_of_nortonSullivan_isQuasiconformal`,
  `cube_isQuasisymmetric_not_biLipschitz_not_qc`.

## Source correspondence

- `FinalBGOM.tex`:
  - Section 1.1 (`BLip(ℝ) ⊊ QS(ℝ)`, `ℰ_{NS}(f) ∈ QC(ℍ)` iff `f ∈ BLip(ℝ)`, `x ↦ x ^ 3`):
    `IsBiLipschitzHomeo.isQuasisymmetricHomeo`, `isQuasiconformalUHP_nortonSullivanExt`,
    `nortonSullivanExt_mul`, `isBiLipschitzHomeo_of_nortonSullivan_isQuasiconformal`,
    `cube_isQuasisymmetric_not_biLipschitz_not_qc`.
  - Section 1.2 (Affine group action, Definition 2, Eq. `\label{eq:Fquasiconf-est-alt}`, `α = 0`
    non-quasiconformality): `IsAdmissibleExtension.actExtension`, `actExtension_mul`,
    `actExtension_one`, `actExtension_nortonSullivanBase`,
    `isAdmissibleExtension_nortonSullivanMap`, `norm_beltramiCoeff_nortonSullivanMap_eq`,
    `isQuasiconformalUHP_nortonSullivanMap`, `not_isQuasiconformalUHP_nortonSullivan_zero`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UpperHalfPlane
open scoped UpperHalfPlane

namespace Papers.arxiv_2409_19805

/-! ### 1. Real-Line Inclusions, `TendstoBLPlus`, and `(P1)` Equivalence -/

section RealInclusionsAndConvergence

/-- Inclusion `BLip(ℝ) ⊆ QS(ℝ)`: every bi-Lipschitz increasing homeomorphism of `ℝ` is
quasisymmetric. -/
theorem IsBiLipschitzHomeo.isQuasisymmetricHomeo {f : ℝ → ℝ} (hf : IsBiLipschitzHomeo f) :
    Real.IsQuasisymmetricHomeo f := by
  rw [isBiLipschitzHomeo_iff] at hf
  obtain ⟨hinc, c, hc, hbd⟩ := hf
  have hc_pos : 0 < c := by linarith
  refine ⟨c ^ 2, hinc, one_le_pow₀ hc, fun x t ht ↦ ?_⟩
  have h1 := hbd (x + t) x
  have h2 := hbd x (x - t)
  rw [show (x + t) - x = t by ring, abs_of_pos ht] at h1
  rw [show x - (x - t) = t by ring, abs_of_pos ht] at h2
  have hpos1 : 0 < f (x + t) - f x := sub_pos.mpr (hinc.1 (by linarith))
  have hpos2 : 0 < f x - f (x - t) := sub_pos.mpr (hinc.1 (by linarith))
  rw [abs_of_pos hpos1] at h1
  rw [abs_of_pos hpos2] at h2
  have hlow : (1 / c ^ 2) * (f x - f (x - t)) ≤ f (x + t) - f x := by
    calc (1 / c ^ 2) * (f x - f (x - t))
        ≤ (1 / c ^ 2) * (c * t) := mul_le_mul_of_nonneg_left h2.2 (by positivity)
      _ = c⁻¹ * t := by field_simp [hc_pos.ne']
      _ ≤ f (x + t) - f x := h1.1
  have hhigh : f (x + t) - f x ≤ c ^ 2 * (f x - f (x - t)) := by
    calc f (x + t) - f x ≤ c * t := h1.2
      _ = c ^ 2 * (c⁻¹ * t) := by field_simp [hc_pos.ne']
      _ ≤ c ^ 2 * (f x - f (x - t)) := mul_le_mul_of_nonneg_left h2.1 (sq_nonneg c)
  exact ⟨hlow, hhigh⟩

/-- Every bundled `BiLipschitzHomeo` is quasisymmetric. -/
theorem BiLipschitzHomeo.isQuasisymmetricHomeo (f : BiLipschitzHomeo) :
    Real.IsQuasisymmetricHomeo f :=
  f.isBiLipschitzHomeo.isQuasisymmetricHomeo

/-- Piecewise-linear map `x ↦ if x ≤ 0 then x else 2 * x`, witnessing `BL₊(ℝ) ⊊ BLip(ℝ)`. -/
noncomputable def pwLinear (x : ℝ) : ℝ := if x ≤ 0 then x else 2 * x

lemma pwLinear_def : pwLinear = fun x : ℝ ↦ if x ≤ 0 then x else 2 * x := rfl

@[simp, grind =]
lemma pwLinear_apply (x : ℝ) : pwLinear x = if x ≤ 0 then x else 2 * x := rfl

/-- Positive witness: `pwLinear` belongs to `BLip(ℝ)`. -/
theorem isBiLipschitzHomeo_pwLinear : IsBiLipschitzHomeo pwLinear := by
  have hmono : StrictMono pwLinear := fun x y hxy ↦ by dsimp [pwLinear]; split_ifs <;> linarith
  have hcont : Continuous pwLinear :=
    continuous_id.if (fun x hx ↦ by
      rw [show {x : ℝ | x ≤ 0} = Set.Iic 0 from rfl, frontier_Iic] at hx; rw [hx]; simp)
      (continuous_const.mul continuous_id)
  have hsurj : Function.Surjective pwLinear := fun y ↦ by
    rcases le_or_gt y 0 with hy | hy
    · exact ⟨y, by simp [pwLinear, hy]⟩
    · exact ⟨y / 2, by simp [pwLinear, (half_pos hy).not_ge]; ring⟩
  have hstep : ∀ u v : ℝ, u ≤ v → 2⁻¹ * (v - u) ≤ pwLinear v - pwLinear u ∧
      pwLinear v - pwLinear u ≤ 2 * (v - u) := fun u v huv ↦ by
    dsimp [pwLinear]; split_ifs <;> constructor <;> linarith
  refine ⟨⟨hmono, hcont, hsurj⟩, 2, by norm_num, fun x y ↦ ?_⟩
  rcases le_total x y with hxy | hxy
  · have h := hstep x y hxy
    rw [← abs_of_nonneg (sub_nonneg.mpr hxy), abs_sub_comm y x,
      ← abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hxy)),
      abs_sub_comm (pwLinear y) (pwLinear x)] at h
    exact h
  · have h := hstep y x hxy
    rw [← abs_of_nonneg (sub_nonneg.mpr hxy),
      ← abs_of_nonneg (sub_nonneg.mpr (hmono.monotone hxy))] at h
    exact h

/-- Separation witness for `BL₊(ℝ) ⊊ BLip(ℝ)`: `pwLinear` is not differentiable at `0`. -/
theorem not_isBiLipschitzC1_pwLinear : ¬ IsBiLipschitzC1 pwLinear := by
  intro hc1
  have hdiff : DifferentiableAt ℝ pwLinear 0 := hc1.differentiable 0
  have hwithinL : HasDerivWithinAt pwLinear 1 (Set.Iic 0) 0 :=
    (hasDerivWithinAt_id 0 (Set.Iic 0)).congr
      (fun x hx ↦ by simp [pwLinear, Set.mem_Iic.mp hx]) (by simp [pwLinear])
  have hwithinR : HasDerivWithinAt pwLinear 2 (Set.Ici 0) 0 := by
    have h2 : HasDerivWithinAt (fun x : ℝ ↦ 2 * x) 2 (Set.Ici 0) 0 := by
      simpa using (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).const_mul (2 : ℝ)
    exact h2.congr (fun x hx ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hpos
      · simp [pwLinear]
      · simp [pwLinear, hpos.not_ge]) (by simp [pwLinear])
  have hdL : deriv pwLinear 0 = 1 :=
    (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
      (hwithinL.derivWithin (uniqueDiffWithinAt_Iic 0))
  have hdR : deriv pwLinear 0 = 2 :=
    (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hwithinR.derivWithin (uniqueDiffWithinAt_Ici 0))
  linarith

/-- Constant sequence witness for `TendstoBLPlus`. -/
theorem tendstoBLPlus_const (f : BiLipschitzC1) : TendstoBLPlus (fun _ ↦ f) f := by
  rw [tendstoBLPlus_iff]
  obtain ⟨b, B, hb, hbd⟩ := f.exists_deriv_bounds
  refine ⟨fun K _ ↦ ?_, fun K _ ↦ ?_, b, B, hb, fun _ x ↦ hbd x⟩ <;>
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε; filter_upwards with _ _ _; simpa

/-- Pointwise convergence `fn n x → f x` from `TendstoBLPlus`. -/
theorem TendstoBLPlus.tendsto_pointwise {fn : ℕ → BiLipschitzC1} {f : BiLipschitzC1}
    (h : TendstoBLPlus fn f) (x : ℝ) : Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x)) :=
  ((tendstoBLPlus_iff.mp h).1 {x} isCompact_singleton).tendsto_at (mem_singleton x)

/-- Pointwise derivative convergence `deriv (fn n) x → deriv f x` from `TendstoBLPlus`. -/
theorem TendstoBLPlus.tendsto_deriv_pointwise {fn : ℕ → BiLipschitzC1} {f : BiLipschitzC1}
    (h : TendstoBLPlus fn f) (x : ℝ) : Tendsto (fun n ↦ deriv (fn n) x) atTop (𝓝 (deriv f x)) :=
  ((tendstoBLPlus_iff.mp h).2.1 {x} isCompact_singleton).tendsto_at (mem_singleton x)

/-- Equivalence between the `(ε, δ)` formulation of `(P1)` and `TendstoUniformlyOn` along
`𝓝[>] (0 : ℝ)`. -/
theorem isAdmissibleExtension_p1_iff_tendstoUniformlyOn
    (E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)) (f : BiLipschitzC1) (K : Set ℝ) :
    (∀ ε > 0, ∃ δ > 0, ∀ y (hy : y ∈ Set.Ioo 0 δ), ∀ x ∈ K,
      ‖((E f (uhpPt x y hy.1) : ℍ) : ℂ) - (f x : ℂ)‖ < ε) ↔
    TendstoUniformlyOn
      (fun (y : ℝ) (x : ℝ) ↦ extendUHP (E f) ((x : ℂ) + (y : ℂ) * Complex.I))
      (fun x ↦ (f x : ℂ)) (𝓝[>] (0 : ℝ)) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  have hpt_eq : ∀ {x y : ℝ} (hy : 0 < y),
      extendUHP (E f) ((x : ℂ) + (y : ℂ) * Complex.I) = ((E f (uhpPt x y hy) : ℍ) : ℂ) :=
    fun {x y} hy ↦ by rw [← coe_uhpPt x y hy, extendUHP_coe]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    filter_upwards [Ioo_mem_nhdsGT hδ] with y hy x hx
    rw [dist_comm, Complex.dist_eq, hpt_eq hy.1]
    exact hbound y hy x hx
  · intro h ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h ε hε))
    refine ⟨δ, hδ, fun y hy x hx ↦ ?_⟩
    have hy_ball : dist y 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2
    have hd := hball hy_ball hy.1 x hx
    rw [dist_comm, Complex.dist_eq, hpt_eq hy.1] at hd
    exact hd

/-- Boundary uniform convergence `(P1)` expressed as `TendstoUniformlyOn` along `𝓝[>] 0`. -/
theorem IsAdmissibleExtension.tendstoUniformlyOn {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hE : IsAdmissibleExtension E) (f : BiLipschitzC1) {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (y : ℝ) (x : ℝ) ↦ extendUHP (E f) ((x : ℂ) + (y : ℂ) * Complex.I))
      (fun x ↦ (f x : ℂ)) (𝓝[>] (0 : ℝ)) K :=
  (isAdmissibleExtension_p1_iff_tendstoUniformlyOn E f K).mp
    ((isAdmissibleExtension_iff.mp hE).1 f K hK)

end RealInclusionsAndConvergence

/-! ### 2. Affine Group Action on `𝒜` and Admissibility of the Norton–Sullivan Family -/

section GroupActionAndAdmissibility

/-- The affine group action preserves admissibility (`g • E ∈ 𝒜`). -/
theorem IsAdmissibleExtension.actExtension (g : AffineParam) {E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)}
    (hE : IsAdmissibleExtension E) : IsAdmissibleExtension (actExtension g E) := by
  rw [isAdmissibleExtension_iff] at hE ⊢
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hE
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f K hK ε hε
    obtain ⟨b, B, hb, hbd⟩ := f.exists_deriv_bounds
    have hB_pos : 0 < B := lt_of_lt_of_le hb ((hbd 0).1.trans (hbd 0).2)
    let K' : Set ℝ := (fun p : ℝ × ℝ ↦ p.1 + p.2) '' (K ×ˢ Set.Icc (-|g.shift|) |g.shift|)
    have hK' : IsCompact K' := (hK.prod isCompact_Icc).image (continuous_fst.add continuous_snd)
    set M : ℝ := 1 + |g.shift| / g.scale + g.scale⁻¹
    have hgs := g.scale_pos
    have hM_pos : 0 < M := by positivity
    obtain ⟨δ', hδ', hbound⟩ := hp1 f K' hK' (ε / (2 * M)) (by positivity)
    refine ⟨min 1 (min (δ' / g.scale) (ε / (2 * (B * |g.shift| + 1)))),
      lt_min zero_lt_one (lt_min (div_pos hδ' g.scale_pos) (by positivity)), fun y hy x hx ↦ ?_⟩
    have hy1 : y < 1 := hy.2.trans_le (min_le_left _ _)
    have hy_d : g.scale * y < δ' := by
      rw [mul_comm]
      exact (lt_div_iff₀ g.scale_pos).mp
        (hy.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hy_lip : B * |g.shift| * y < ε / 2 := by
      have h := hy.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      calc B * |g.shift| * y ≤ B * |g.shift| * (ε / (2 * (B * |g.shift| + 1))) :=
            mul_le_mul_of_nonneg_left h.le (by positivity)
        _ < (B * |g.shift| + 1) * (ε / (2 * (B * |g.shift| + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
        _ = ε / 2 := by field_simp [(by positivity : B * |g.shift| + 1 ≠ 0)]
    have hx' : x + g.shift * y ∈ K' := ⟨(x, g.shift * y), ⟨hx,
      abs_le.mp (by rw [abs_mul, abs_of_pos hy.1]; nlinarith [abs_nonneg g.shift])⟩, rfl⟩
    set w := E f (shearScale g.shift g.scale g.scale_pos (uhpPt x y hy.1))
    have hsw : shearScale g.shift g.scale g.scale_pos (uhpPt x y hy.1) =
        uhpPt (x + g.shift * y) (g.scale * y) (mul_pos g.scale_pos hy.1) := by
      apply UpperHalfPlane.ext_re_im <;> simp
    have hw_bd : ‖(w : ℂ) - (f (x + g.shift * y) : ℂ)‖ < ε / (2 * M) := by
      simpa [w, hsw] using hbound (g.scale * y) ⟨mul_pos g.scale_pos hy.1, hy_d⟩
        (x + g.shift * y) hx'
    have hre_bd : |w.re - f (x + g.shift * y)| < ε / (2 * M) := by
      have h1 : |((w : ℂ) - (f (x + g.shift * y) : ℂ)).re| ≤
          ‖(w : ℂ) - (f (x + g.shift * y) : ℂ)‖ := Complex.abs_re_le_norm _
      simpa using h1.trans_lt hw_bd
    have him_bd : |w.im| < ε / (2 * M) := by
      have h1 : |((w : ℂ) - (f (x + g.shift * y) : ℂ)).im| ≤
          ‖(w : ℂ) - (f (x + g.shift * y) : ℂ)‖ := Complex.abs_im_le_norm _
      simpa using h1.trans_lt hw_bd
    have hfx_bd : |f (x + g.shift * y) - f x| ≤ B * |g.shift| * y := by
      have hlip : ∀ u v : ℝ, |f u - f v| ≤ B * |u - v| := fun u v ↦ by
        rcases le_total u v with huv | huv
        · rw [abs_sub_comm u v, abs_sub_comm (f u) (f v), abs_of_nonneg (sub_nonneg.mpr huv),
            abs_of_nonneg (sub_nonneg.mpr (f.strictMono.monotone huv))]
          exact image_sub_le_mul_sub_of_deriv_le f.differentiable (fun t ↦ (hbd t).2) huv
        · rw [abs_of_nonneg (sub_nonneg.mpr huv),
            abs_of_nonneg (sub_nonneg.mpr (f.strictMono.monotone huv))]
          exact image_sub_le_mul_sub_of_deriv_le f.differentiable (fun t ↦ (hbd t).2) huv
      calc |f (x + g.shift * y) - f x| ≤ B * |(x + g.shift * y) - x| := hlip _ _
        _ = B * |g.shift| * y := by rw [add_sub_cancel_left, abs_mul, abs_of_pos hy.1, mul_assoc]
    have htri :
        ‖((Papers.arxiv_2409_19805.actExtension g E f (uhpPt x y hy.1) : ℍ) : ℂ) - (f x : ℂ)‖ ≤
          |(w.re + (-g.shift / g.scale) * w.im) - f x| + |g.scale⁻¹ * w.im| := by
      have hact :
          ((Papers.arxiv_2409_19805.actExtension g E f (uhpPt x y hy.1) : ℍ) : ℂ) - (f x : ℂ) =
            (((w.re + (-g.shift / g.scale) * w.im - f x : ℝ) : ℂ) +
            ((g.scale⁻¹ * w.im : ℝ) : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp [actExtension_apply, w]
      rw [hact]
      calc ‖((w.re + (-g.shift / g.scale) * w.im - f x : ℝ) : ℂ) +
            ((g.scale⁻¹ * w.im : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((w.re + (-g.shift / g.scale) * w.im - f x : ℝ) : ℂ)‖ +
            ‖((g.scale⁻¹ * w.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |(w.re + (-g.shift / g.scale) * w.im) - f x| + |g.scale⁻¹ * w.im| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have hre_split : |(w.re + (-g.shift / g.scale) * w.im) - f x| ≤
        |w.re - f (x + g.shift * y)| + |f (x + g.shift * y) - f x| +
          (|g.shift| / g.scale) * |w.im| := by
      rw [show (w.re + (-g.shift / g.scale) * w.im) - f x =
          (w.re - f (x + g.shift * y)) + (f (x + g.shift * y) - f x) +
            (-g.shift / g.scale) * w.im by ring]
      calc |(w.re - f (x + g.shift * y)) + (f (x + g.shift * y) - f x) +
            (-g.shift / g.scale) * w.im|
          ≤ |(w.re - f (x + g.shift * y)) + (f (x + g.shift * y) - f x)| +
            |(-g.shift / g.scale) * w.im| := abs_add_le _ _
        _ ≤ |w.re - f (x + g.shift * y)| + |f (x + g.shift * y) - f x| +
            (|g.shift| / g.scale) * |w.im| := by
            gcongr
            · exact abs_add_le _ _
            · rw [abs_mul, abs_div, abs_neg, abs_of_pos g.scale_pos]
    have him2 : |g.scale⁻¹ * w.im| = g.scale⁻¹ * |w.im| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr g.scale_pos)]
    have hM_eq : |w.re - f (x + g.shift * y)| + (|g.shift| / g.scale) * |w.im| +
        g.scale⁻¹ * |w.im| < ε / 2 := by
      calc |w.re - f (x + g.shift * y)| + (|g.shift| / g.scale) * |w.im| + g.scale⁻¹ * |w.im|
          < ε / (2 * M) + (|g.shift| / g.scale) * (ε / (2 * M)) + g.scale⁻¹ * (ε / (2 * M)) :=
            add_lt_add_of_lt_of_le
              (add_lt_add_of_lt_of_le hre_bd
                (mul_le_mul_of_nonneg_left him_bd.le (div_nonneg (abs_nonneg g.shift) hgs.le)))
              (mul_le_mul_of_nonneg_left him_bd.le (inv_pos.mpr hgs).le)
        _ = ε / 2 := by dsimp [M]; field_simp [hM_pos.ne', hgs.ne']
    linarith
  · intro a b ha z
    have hEaff := hp2 a b ha (shearScale g.shift g.scale g.scale_pos z)
    have hre : (E (BiLipschitzC1.affine a b ha) (shearScale g.shift g.scale g.scale_pos z)).re =
        a * (z.re + g.shift * z.im) + b := by
      rw [← UpperHalfPlane.coe_re, hEaff]; simp
    have him : (E (BiLipschitzC1.affine a b ha) (shearScale g.shift g.scale g.scale_pos z)).im =
        a * (g.scale * z.im) := by
      rw [← UpperHalfPlane.coe_im, hEaff]; simp
    have hrhs_re : ((a : ℂ) * (z : ℂ) + (b : ℂ)).re = a * z.re + b := by simp
    have hrhs_im : ((a : ℂ) * (z : ℂ) + (b : ℂ)).im = a * z.im := by simp
    apply Complex.ext
    · rw [UpperHalfPlane.coe_re, actExtension_apply, shearScale_symm_re, hre, him, hrhs_re]
      field_simp [g.scale_pos.ne']; ring
    · rw [UpperHalfPlane.coe_im, actExtension_apply, shearScale_symm_im, him, hrhs_im]
      field_simp [g.scale_pos.ne']
  · intro f h z; simp [actExtension_apply, hp3 f h]
  · intro fn f hfn z
    exact ((shearScale g.shift g.scale g.scale_pos).symm.continuous.continuousAt.tendsto).comp
      (hp4 fn f hfn (shearScale g.shift g.scale g.scale_pos z))

/-- Left group action associativity `g • (h • E) = (g * h) • E`. -/
theorem actExtension_mul (g h : AffineParam) (E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)) :
    actExtension g (actExtension h E) = actExtension (g * h) E := by
  ext f z
  have harg : shearScale h.shift h.scale h.scale_pos (shearScale g.shift g.scale g.scale_pos z) =
      shearScale (g.shift + g.scale * h.shift) (g.scale * h.scale)
        (mul_pos g.scale_pos h.scale_pos) z := by
    rw [← Homeomorph.trans_apply, shearScale_trans_shearScale]
  apply Complex.ext
  · simp only [actExtension_apply, UpperHalfPlane.coe_re, shearScale_symm_re, shearScale_symm_im,
      AffineParam.mul_shift, AffineParam.mul_scale, harg]
    field_simp [g.scale_pos.ne', h.scale_pos.ne']; ring
  · simp only [actExtension_apply, UpperHalfPlane.coe_im, shearScale_symm_im,
      AffineParam.mul_shift, AffineParam.mul_scale, harg]
    field_simp [g.scale_pos.ne', h.scale_pos.ne']

/-- Identity law for the affine group action: `(1 : AffineParam) • E = E`. -/
theorem actExtension_one (E : BiLipschitzC1 → (ℍ ≃ₜ ℍ)) :
    actExtension 1 E = E := by
  ext f z; apply Complex.ext <;> simp [actExtension_apply, shearScale_zero_one]

/-- Orbit relation `(a, α) • ℰ_{0, 1} = ℰ_{a, α}` for all `a ∈ ℝ` and `α > 0`. -/
theorem actExtension_nortonSullivanBase (a : ℝ) {α : ℝ} (hα : 0 < α) :
    actExtension ⟨a, α, hα⟩ (nortonSullivanMap 0 1 zero_le_one) =
      nortonSullivanMap a α hα.le := by
  ext f z; apply Complex.ext
  · simp only [actExtension_apply, UpperHalfPlane.coe_re, shearScale_symm_re,
      nortonSullivanMap_zero_one, nortonSullivanBase_re, shearScale_re, nortonSullivanBase_im,
      shearScale_im, nortonSullivanMap_re_of_pos a hα f z]
    rw [show z.re + a * z.im - α * z.im = z.re - (α - a) * z.im by ring]
    field_simp [hα.ne']; ring
  · simp only [actExtension_apply, UpperHalfPlane.coe_im, shearScale_symm_im,
      nortonSullivanMap_zero_one, nortonSullivanBase_im, shearScale_re, shearScale_im,
      nortonSullivanMap_im_of_pos a hα f z]
    rw [show z.re + a * z.im - α * z.im = z.re - (α - a) * z.im by ring]

/-- Identification `ℰ_{1, 2} = ℰ_{NS}` on `BL₊(ℝ)`. -/
theorem nortonSullivanMap_one_two_eq_nortonSullivanExt (f : BiLipschitzC1) :
    nortonSullivanMap 1 2 (by norm_num) f = nortonSullivanExt f.toBiLipschitzHomeo := by
  refine Homeomorph.ext fun z ↦ UpperHalfPlane.ext_re_im ?_ ?_
  · rw [nortonSullivanMap_re_of_pos 1 zero_lt_two f z, nortonSullivanExt_re,
      BiLipschitzC1.toBiLipschitzHomeo_apply, BiLipschitzC1.toBiLipschitzHomeo_apply]
    norm_num; ring
  · rw [nortonSullivanMap_im_of_pos 1 zero_lt_two f z, nortonSullivanExt_im,
      BiLipschitzC1.toBiLipschitzHomeo_apply, BiLipschitzC1.toBiLipschitzHomeo_apply]
    norm_num; ring

/-- Multiplicativity of the Norton–Sullivan extension on `BLip(ℝ)`:
`ℰ_{NS}(f ∘ g) = ℰ_{NS}(f) ∘ ℰ_{NS}(g)`. -/
theorem nortonSullivanExt_mul (f g : BiLipschitzHomeo) (z : ℍ) :
    nortonSullivanExt (f * g) z = nortonSullivanExt f (nortonSullivanExt g z) := by
  apply UpperHalfPlane.ext_re_im
  · simp only [nortonSullivanExt_re, BiLipschitzHomeo.mul_apply, nortonSullivanExt_im]
    rw [show (g (z.re + z.im) + g (z.re - z.im)) / 2 +
        (g (z.re + z.im) - g (z.re - z.im)) / 2 = g (z.re + z.im) by ring,
      show (g (z.re + z.im) + g (z.re - z.im)) / 2 -
        (g (z.re + z.im) - g (z.re - z.im)) / 2 = g (z.re - z.im) by ring]
  · simp only [nortonSullivanExt_im, BiLipschitzHomeo.mul_apply, nortonSullivanExt_re]
    rw [show (g (z.re + z.im) + g (z.re - z.im)) / 2 +
        (g (z.re + z.im) - g (z.re - z.im)) / 2 = g (z.re + z.im) by ring,
      show (g (z.re + z.im) + g (z.re - z.im)) / 2 -
        (g (z.re + z.im) - g (z.re - z.im)) / 2 = g (z.re - z.im) by ring]

/-- Normalization of `ℰ_{NS}` on positive affine maps. -/
theorem nortonSullivanExt_affine (a b : ℝ) (ha : 0 < a) (z : ℍ) :
    (nortonSullivanExt (BiLipschitzHomeo.affine a b ha) z : ℂ) =
      (a : ℂ) * (z : ℂ) + (b : ℂ) := by
  apply Complex.ext
  · simp only [UpperHalfPlane.coe_re, nortonSullivanExt_re, BiLipschitzHomeo.affine_apply,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  · simp only [UpperHalfPlane.coe_im, nortonSullivanExt_im, BiLipschitzHomeo.affine_apply,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring

private lemma isAdmissibleExtension_nortonSullivanBase :
    IsAdmissibleExtension (nortonSullivanMap 0 1 zero_le_one) := by
  rw [isAdmissibleExtension_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f K _ ε hε
    obtain ⟨b, B, hb, hbd⟩ := f.exists_deriv_bounds
    have hB_pos : 0 < B := lt_of_lt_of_le hb ((hbd 0).1.trans (hbd 0).2)
    refine ⟨ε / (B + 1), by positivity, fun y hy x _ ↦ ?_⟩
    have hsub : f x - f (x - y) ≤ B * y := by
      simpa using image_sub_le_mul_sub_of_deriv_le f.differentiable (fun t ↦ (hbd t).2)
        (by linarith [hy.1] : x - y ≤ x)
    have hpos : 0 ≤ f x - f (x - y) :=
      sub_nonneg.mpr (f.strictMono.monotone (by linarith [hy.1]))
    have hnorm : ‖((nortonSullivanMap 0 1 zero_le_one f (uhpPt x y hy.1) : ℍ) : ℂ) -
        (f x : ℂ)‖ = |f x - f (x - y)| := by
      simp only [nortonSullivanMap_zero_one, coe_nortonSullivanBase, uhpPt_re, uhpPt_im,
        add_sub_cancel_left]
      rw [Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, abs_of_nonneg hpos]
    calc f x - f (x - y) ≤ B * y := hsub
      _ < B * (ε / (B + 1)) := mul_lt_mul_of_pos_left hy.2 hB_pos
      _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_right (lt_add_one B) (by positivity)
      _ = ε := by field_simp [(by positivity : B + 1 ≠ 0)]
  · intro a b ha z
    apply Complex.ext
    · simp only [UpperHalfPlane.coe_re, nortonSullivanMap_zero_one, nortonSullivanBase_re,
        BiLipschitzC1.affine_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    · simp only [UpperHalfPlane.coe_im, nortonSullivanMap_zero_one, nortonSullivanBase_im,
        BiLipschitzC1.affine_apply, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      ring
  · intro f g z; apply UpperHalfPlane.ext_re_im <;> simp [nortonSullivanMap_zero_one]
  · intro fn f hfn z
    refine UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff.mpr ?_
    simp only [Function.comp_def, nortonSullivanMap_zero_one, coe_nortonSullivanBase]
    have h1 : Tendsto (fun n ↦ (fn n z.re : ℂ)) atTop (𝓝 (f z.re : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hfn.tendsto_pointwise z.re)
    have h2 : Tendsto (fun n ↦ ((fn n z.re - fn n (z.re - z.im) : ℝ) : ℂ)) atTop
        (𝓝 ((f z.re - f (z.re - z.im) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((hfn.tendsto_pointwise z.re).sub (hfn.tendsto_pointwise (z.re - z.im)))
    exact h1.add (tendsto_const_nhds.mul h2)

private lemma isAdmissibleExtension_nortonSullivanZero (a : ℝ) :
    IsAdmissibleExtension (nortonSullivanMap a 0 le_rfl) := by
  rw [isAdmissibleExtension_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f K _ ε hε
    obtain ⟨b, B, hb, hbd⟩ := f.exists_deriv_bounds
    have hB_pos : 0 < B := lt_of_lt_of_le hb ((hbd 0).1.trans (hbd 0).2)
    set M : ℝ := B * (2 * |a| + 1) + 1
    refine ⟨ε / M, by positivity, fun y hy x _ ↦ ?_⟩
    have hy1 := hy.1
    have hmv : |f (x + a * y) - f x| ≤ B * |a| * y := by
      have hlip : ∀ u v : ℝ, u ≤ v → f v - f u ≤ B * (v - u) := fun u v huv ↦
        image_sub_le_mul_sub_of_deriv_le f.differentiable (fun t ↦ (hbd t).2) huv
      rcases le_total x (x + a * y) with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr (f.strictMono.monotone hle))]
        calc f (x + a * y) - f x ≤ B * ((x + a * y) - x) := hlip x (x + a * y) hle
          _ = B * (a * y) := by ring
          _ ≤ B * (|a| * y) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self a) hy.1.le)
                hB_pos.le
          _ = B * |a| * y := (mul_assoc _ _ _).symm
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (f.strictMono.monotone hle))]
        calc f x - f (x + a * y) ≤ B * (x - (x + a * y)) := hlip (x + a * y) x hle
          _ = B * ((-a) * y) := by ring
          _ ≤ B * (|a| * y) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (neg_le_abs a) hy.1.le)
                hB_pos.le
          _ = B * |a| * y := (mul_assoc _ _ _).symm
    have hd_bd : |deriv f (x + a * y)| ≤ B :=
      abs_le.mpr ⟨by linarith [(hbd (x + a * y)).1], (hbd (x + a * y)).2⟩
    have hre : |(nortonSullivanMap a 0 le_rfl f (uhpPt x y hy.1)).re - f x| ≤
        B * |a| * y + |a| * y * B := by
      simp only [nortonSullivanMap_re_zero, uhpPt_re, uhpPt_im]
      rw [show (f (x + a * y) - a * y * deriv f (x + a * y)) - f x =
          (f (x + a * y) - f x) - a * y * deriv f (x + a * y) by ring]
      calc |(f (x + a * y) - f x) - a * y * deriv f (x + a * y)|
          ≤ |f (x + a * y) - f x| + |a * y * deriv f (x + a * y)| := abs_sub _ _
        _ ≤ B * |a| * y + |a| * y * B := by
            gcongr; rw [abs_mul, abs_mul, abs_of_pos hy.1]
            exact mul_le_mul_of_nonneg_left hd_bd (by positivity)
    have him : |(nortonSullivanMap a 0 le_rfl f (uhpPt x y hy.1)).im| ≤ y * B := by
      simp only [nortonSullivanMap_im_zero, uhpPt_re, uhpPt_im, abs_mul, abs_of_pos hy1]
      exact mul_le_mul_of_nonneg_left hd_bd hy1.le
    have htri : ‖((nortonSullivanMap a 0 le_rfl f (uhpPt x y hy.1) : ℍ) : ℂ) - (f x : ℂ)‖ ≤
        |(nortonSullivanMap a 0 le_rfl f (uhpPt x y hy.1)).re - f x| +
          |(nortonSullivanMap a 0 le_rfl f (uhpPt x y hy.1)).im| := by
      have hsub : ((nortonSullivanMap a 0 le_rfl f (uhpPt x y hy.1) : ℍ) : ℂ) - (f x : ℂ) =
          (((nortonSullivanMap a 0 le_rfl f (uhpPt x y hy.1)).re - f x : ℝ) : ℂ) +
            ((nortonSullivanMap a 0 le_rfl f (uhpPt x y hy.1)).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hsub]
      calc ‖((_ : ℝ) : ℂ) + ((_ : ℝ) : ℂ) * Complex.I‖
          ≤ ‖((_ : ℝ) : ℂ)‖ + ‖((_ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = _ := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have hM_lt : (B * (2 * |a| + 1)) * y < ε := by
      calc (B * (2 * |a| + 1)) * y ≤ (B * (2 * |a| + 1)) * (ε / M) :=
            mul_le_mul_of_nonneg_left hy.2.le (by positivity)
        _ < M * (ε / M) := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (by positivity)
        _ = ε := by field_simp [(by positivity : M ≠ 0)]
    linarith
  · intro c b hc z
    have hfn : (BiLipschitzC1.affine c b hc : ℝ → ℝ) = fun t ↦ c * t + b :=
      funext (BiLipschitzC1.affine_apply c b hc)
    have hd : deriv (BiLipschitzC1.affine c b hc) (z.re + a * z.im) = c := by
      rw [hfn]
      have hda : HasDerivAt (fun t : ℝ ↦ c * t + b) c (z.re + a * z.im) := by
        simpa using ((hasDerivAt_id (z.re + a * z.im)).const_mul c).add_const b
      exact hda.deriv
    apply Complex.ext
    · simp only [UpperHalfPlane.coe_re, nortonSullivanMap_re_zero, BiLipschitzC1.affine_apply, hd,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    · simp only [UpperHalfPlane.coe_im, nortonSullivanMap_im_zero, hd,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      ring
  · intro f g z
    set w := nortonSullivanMap a 0 le_rfl g z
    have hw_s : w.re + a * w.im = g (z.re + a * z.im) := by
      simp only [w, nortonSullivanMap_re_zero, nortonSullivanMap_im_zero]
      ring
    have hd_comp : deriv (f * g) (z.re + a * z.im) =
        deriv f (g (z.re + a * z.im)) * deriv g (z.re + a * z.im) :=
      deriv_comp (z.re + a * z.im) (f.differentiable _) (g.differentiable _)
    apply UpperHalfPlane.ext_re_im
    · simp only [nortonSullivanMap_re_zero, BiLipschitzC1.mul_apply, hd_comp, hw_s]
      simp only [w, nortonSullivanMap_im_zero]
      ring
    · simp only [nortonSullivanMap_im_zero, hd_comp, hw_s]
      simp only [w, nortonSullivanMap_im_zero]
      ring
  · intro fn f hfn z
    refine UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff.mpr ?_
    simp only [Function.comp_def, nortonSullivanMap_apply_zero]
    have hd_pt := hfn.tendsto_deriv_pointwise (z.re + a * z.im)
    have h1 : Tendsto (fun n ↦ ((fn n (z.re + a * z.im) -
          a * z.im * deriv (fn n) (z.re + a * z.im) : ℝ) : ℂ)) atTop
        (𝓝 ((f (z.re + a * z.im) - a * z.im * deriv f (z.re + a * z.im) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((hfn.tendsto_pointwise (z.re + a * z.im)).sub (tendsto_const_nhds.mul hd_pt))
    have h2 : Tendsto (fun n ↦ Complex.I * ((z.im * deriv (fn n) (z.re + a * z.im) : ℝ) : ℂ))
        atTop (𝓝 (Complex.I * ((z.im * deriv f (z.re + a * z.im) : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul hd_pt))
    exact h1.add h2

/-- Every extension `ℰ_{a, α}` (`a ∈ ℝ`, `α ≥ 0`) is admissible (`ℰ_{a, α} ∈ 𝒜`). -/
theorem isAdmissibleExtension_nortonSullivanMap (a α : ℝ) (hα : 0 ≤ α) :
    IsAdmissibleExtension (nortonSullivanMap a α hα) := by
  rcases hα.eq_or_lt with rfl | hpos
  · exact isAdmissibleExtension_nortonSullivanZero a
  · rw [← actExtension_nortonSullivanBase a hpos]
    exact isAdmissibleExtension_nortonSullivanBase.actExtension ⟨a, α, hpos⟩

end GroupActionAndAdmissibility

/-! ### 3. Cubic Counterexample Separating `QS(ℝ)` from `BLip(ℝ)` and `QC(ℍ)` -/

section CubicCounterexample

/-- Section 1.1 counterexample: `x ↦ x ^ 3` belongs to `QS(ℝ) \ BLip(ℝ)`, and its
Norton–Sullivan extension is not quasiconformal on `ℍ`. -/
theorem cube_isQuasisymmetric_not_biLipschitz_not_qc :
    Real.IsQuasisymmetricHomeo (fun x : ℝ ↦ x ^ 3) ∧
      ¬ IsBiLipschitzHomeo (fun x : ℝ ↦ x ^ 3) ∧
      ¬ ∃ K : ℝ, Complex.IsQuasiconformalHomeomorphOn K
          (nortonSullivanRaw fun x : ℝ ↦ x ^ 3)
          UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet := by
  have hmono : StrictMono (fun x : ℝ ↦ x ^ 3) := fun a b hab ↦ by
    by_cases ha : a = 0
    · subst ha; nlinarith [pow_pos hab 3]
    · have hsq : 0 < (2 * b + a) ^ 2 + 3 * a ^ 2 := by positivity
      have hid : b ^ 3 - a ^ 3 = (b - a) * (((2 * b + a) ^ 2 + 3 * a ^ 2) / 4) := by ring
      nlinarith
  have hcont : Continuous (fun x : ℝ ↦ x ^ 3) := by fun_prop
  have hsurj : Function.Surjective (fun x : ℝ ↦ x ^ 3) := fun y ↦ by
    set R : ℝ := |y| + 1
    have hR1 : 1 ≤ R := by linarith [abs_nonneg y]
    have hlo : (-R) ^ 3 ≤ y := by
      have h1 : R ≤ R ^ 3 := by nlinarith [sq_nonneg R]
      have h2 : -R ≤ y := neg_le.mpr ((neg_le_abs y).trans (by linarith [abs_nonneg y]))
      nlinarith [show (-R) ^ 3 = -(R ^ 3) by ring]
    have hhi : y ≤ R ^ 3 := by
      have h1 : R ≤ R ^ 3 := by nlinarith [sq_nonneg R]
      have h2 : y ≤ R := (le_abs_self y).trans (by linarith)
      linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨x, hx⟩
  have hinc : Real.IsIncreasingHomeo (fun x : ℝ ↦ x ^ 3) := ⟨hmono, hcont, hsurj⟩
  have hqs : Real.IsQuasisymmetricHomeo (fun x : ℝ ↦ x ^ 3) := by
    refine ⟨16, hinc, by norm_num, fun x t ht ↦ ?_⟩
    have h1 : (x + t) ^ 3 - x ^ 3 ≤ 16 * (x ^ 3 - (x - t) ^ 3) := by
      have hid : 20 * (16 * (x ^ 3 - (x - t) ^ 3) - ((x + t) ^ 3 - x ^ 3)) =
          t * ((30 * x - 17 * t) ^ 2 + 11 * t ^ 2) := by ring
      nlinarith [sq_nonneg (30 * x - 17 * t), sq_nonneg t]
    have h2 : x ^ 3 - (x - t) ^ 3 ≤ 16 * ((x + t) ^ 3 - x ^ 3) := by
      have hid : 20 * (16 * ((x + t) ^ 3 - x ^ 3) - (x ^ 3 - (x - t) ^ 3)) =
          t * ((30 * x + 17 * t) ^ 2 + 11 * t ^ 2) := by ring
      nlinarith [sq_nonneg (30 * x + 17 * t), sq_nonneg t]
    exact ⟨by linarith, h1⟩
  have hnot_blip : ¬ IsBiLipschitzHomeo (fun x : ℝ ↦ x ^ 3) := by
    rintro ⟨_, c, hc, hbd⟩
    have h := (hbd (c + 1) 0).2
    dsimp only at h
    rw [sub_zero, zero_pow (by norm_num), sub_zero,
      abs_of_pos (by positivity : (0 : ℝ) < (c + 1) ^ 3),
      abs_of_pos (by positivity : (0 : ℝ) < c + 1)] at h
    have h2 : (c + 1) ^ 2 ≤ c :=
      le_of_mul_le_mul_right (by linarith : (c + 1) ^ 2 * (c + 1) ≤ c * (c + 1)) (by linarith)
    nlinarith
  refine ⟨hqs, hnot_blip, ?_⟩
  rintro ⟨K, hqc⟩
  let e : ℝ ≃ₜ ℝ := increasingHomeoToHomeomorph hinc
  have he_fn : (⇑e : ℝ → ℝ) = fun x : ℝ ↦ x ^ 3 :=
    funext (increasingHomeoToHomeomorph_apply hinc)
  have hmaps : Set.MapsTo (nortonSullivanRaw e) UpperHalfPlane.upperHalfPlaneSet
      UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦ by
    change 0 < (nortonSullivanRaw e z).im
    rw [nortonSullivanRaw_im, he_fn]
    have hlt : z.re - z.im < z.re + z.im := by linarith [show 0 < z.im from hz]
    exact div_pos (sub_pos.mpr (hmono hlt)) zero_lt_two
  have hqc' : Complex.IsQuasiconformalHomeomorphOn K (nortonSullivanRaw e)
      UpperHalfPlane.upperHalfPlaneSet UpperHalfPlane.upperHalfPlaneSet := by
    simpa [he_fn] using hqc
  exact hnot_blip (by simpa [he_fn] using
    isBiLipschitzHomeo_of_nortonSullivan_isQuasiconformal hmaps hqc')

end CubicCounterexample

end Papers.arxiv_2409_19805
