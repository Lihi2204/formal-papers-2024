module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.ELVanish

/-!
# Small-`|r|` Uniqueness of Smooth Euler–Lagrange Maximizers (Theorem 3.15)

This module formalizes in Lean with standard axioms Theorem 3.15 (`Theorem_maximizer_small_r`,
`6v_perm4.tex:554-623`) of Gorin–Kenyon (`arXiv:2408.14446`), together with the piecewise-constant
block smooth density constructor and the non-convex `3 × 3` counterexample at `r = 0`:

1. **Theorem 3.15 (`Theorem_maximizer_small_r`, `6v_perm4.tex:554-556`)**:
   `theorem_maximizer_small_r_of_hasAdditiveELPotential` and `theorem_maximizer_small_r` prove that
   for `|r| < smallRThreshold c C`, a smooth Euler–Lagrange solution of class `[c, C]` (with
   `HasAdditiveELPotential`, automatic when `IsConvexArray I`) is the strict unique maximizer of
   `permutonEnergy r` on `restrictedHeightSet x y I`.
2. **Non-convex counterexample at `r = 0`**:
   `counterexample_nonconvex_smoothELSolution_not_maximizer` exhibits a `3 × 3` non-convex array
   `I u v = decide (u ≠ v)` at `r = 0` where a smooth EL solution of class `[1, 2]` fails to
   maximize `permutonEnergy 0`.

## Main declarations

* `Papers.arxiv_2408_14446.smallRThreshold`,
  `Papers.arxiv_2408_14446.theorem_maximizer_small_r_of_hasAdditiveELPotential`,
  `Papers.arxiv_2408_14446.theorem_maximizer_small_r`: Theorem 3.15 (`Theorem_maximizer_small_r`).
* `Papers.arxiv_2408_14446.isCellContinuousDensity_blockHeightFun`,
  `Papers.arxiv_2408_14446.counterexample_nonconvex_smoothELSolution_not_maximizer`: block smooth
  density constructor and non-convex optimality refutation at `r = 0`.

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v1`):
* `\label{Theorem_maximizer_small_r}` (`6v_perm4.tex:554-556`):
  `theorem_maximizer_small_r_of_hasAdditiveELPotential`, `theorem_maximizer_small_r`.

## Formalization Notes

1. Theorem 3.15 requires `HasAdditiveELPotential` (automatic when `IsConvexArray I`), as proved
   sharp even at `r = 0` by `counterexample_nonconvex_smoothELSolution_not_maximizer`.
2. Passing from `S^{[2]} = h₀_{xy}[(1 + ν) ln(1 + ν) - ν + r f ν]` (`6v_perm4.tex:601`) to
   `6v_perm4.tex:619` multiplies `r f ν` by `-h₀_{xy} = ĝ ≤ C`, absorbed by
   `smallRThreshold c C = min (c / (8 C²)) (c² / (80 C²))`.
-/

@[expose] public section

noncomputable section

open Filter Function InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2408_14446

/-! ### 4. Theorem 3.15 (`Theorem_maximizer_small_r`, `6v_perm4.tex:554-556`) -/

/-- Quantitative small-`|r|` threshold `r₀(c, C) = min (c / (8 C²)) (c² / (80 C²))` for
Theorem 3.15 (`6v_perm4.tex:554-623`). -/
def smallRThreshold (c C : ℝ) : ℝ :=
  min (c / (8 * C ^ 2)) (c ^ 2 / (80 * C ^ 2))

/-- Definitional unfolding of `smallRThreshold`. -/
theorem smallRThreshold_def (c C : ℝ) :
    smallRThreshold c C = min (c / (8 * C ^ 2)) (c ^ 2 / (80 * C ^ 2)) := rfl

/-- `smallRThreshold c C` is strictly positive whenever `0 < c` and `0 < C`. -/
theorem smallRThreshold_pos {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    0 < smallRThreshold c C := by
  rw [smallRThreshold_def]; exact lt_min (by positivity) (by positivity)

/-- **Theorem 3.15 (`Theorem_maximizer_small_r`, general additive-potential form,
`6v_perm4.tex:554-623`)**: for `0 < c < C` and `|r| < smallRThreshold c C`, if
`h₀ ∈ restrictedHeightSet x y I` has a cell-continuous density `ĝ` of class `[c, C]` satisfying
`HasAdditiveELPotential x y I r ĝ`, then `permutonEnergy r h < permutonEnergy r h₀` for every
`h ∈ restrictedHeightSet x y I` with `h ≠ h₀`. -/
theorem theorem_maximizer_small_r_of_hasAdditiveELPotential {k l : ℕ}
    (x : UnitGrid k) (y : UnitGrid l) (I : Matrix (Fin k) (Fin l) Bool)
    {c C : ℝ} (hc : 0 < c) (hcC : c < C) {r : ℝ} (hr : |r| < smallRThreshold c C)
    {h₀ : HeightFun} (hh₀_mem : h₀ ∈ restrictedHeightSet x y I)
    {ĝ : ℝ × ℝ → ℝ} {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hĝ : IsCellContinuousDensity x y I c C h₀ ĝ gCell)
    (hpot : HasAdditiveELPotential x y I r ĝ)
    {h : HeightFun} (hh_mem : h ∈ restrictedHeightSet x y I) (hne : h ≠ h₀) :
    permutonEnergy r h < permutonEnergy r h₀ := by
  classical
  have hC_pos : 0 < C := hc.trans hcC
  let lam2 := Permuton.indep.toMeasure
  have hE_hat := permutonEnergy_eq_of_withDensity r h₀ hĝ.2.1 hĝ.1 hĝ.toMeasure_eq_withDensity
    hĝ.integrable_mul_log
  by_cases hbot : permutonEnergy r h = ⊥
  · rw [hbot, hE_hat]; exact EReal.bot_lt_coe _
  -- Extract Lebesgue density `g` of `μ_h` from `permutonEnergy r h ≠ ⊥`.
  let μ := h.toPermuton.toMeasure
  have hkl_ne_top : klDiv μ lam2 ≠ ⊤ := by
    intro htop
    apply hbot
    rw [permutonEnergy_def]
    change -((klDiv μ lam2 : EReal)) + ((r * heightQuadTerm h : ℝ) : EReal) = ⊥
    rw [htop, EReal.coe_ennreal_top, EReal.neg_top, EReal.bot_add]
  obtain ⟨hac, hllr_int⟩ := klDiv_ne_top_iff.mp hkl_ne_top
  let g : ℝ × ℝ → ℝ := fun p ↦ (μ.rnDeriv lam2 p).toReal
  have hg0 : ∀ p, 0 ≤ g p := fun _ ↦ ENNReal.toReal_nonneg
  have hg_meas : Measurable g := (Measure.measurable_rnDeriv μ lam2).ennreal_toReal
  have hdens : μ = lam2.withDensity (fun p ↦ ENNReal.ofReal (g p)) := by
    have hae : (fun p ↦ ENNReal.ofReal (g p)) =ᵐ[lam2] μ.rnDeriv lam2 := by
      filter_upwards [μ.rnDeriv_lt_top lam2] with p hp
      exact ENNReal.ofReal_toReal hp.ne
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq μ lam2 hac]
  have hg_int : Integrable g lam2 := Measure.integrable_toReal_rnDeriv
  have hkl_rn_int : Integrable (fun p ↦ klFun (g p)) lam2 :=
    (integrable_klFun_rnDeriv_iff hac).mpr hllr_int
  have hglog_int : Integrable (fun p ↦ g p * Real.log (g p)) lam2 := by
    have heq : (fun p ↦ g p * Real.log (g p)) =
        fun p ↦ (klFun (g p) + g p) - 1 := by
      ext p; rw [klFun_apply]; ring
    rw [heq]
    exact (hkl_rn_int.add hg_int).sub (integrable_const 1)
  have hE_h := permutonEnergy_eq_of_withDensity r h hg_meas hg0 hdens hglog_int
  rw [hE_h, hE_hat, EReal.coe_lt_coe_iff]
  -- Convert iterated `g log g` and `ĝ log ĝ` integrals to `lam2` integrals.
  have hdbl_to_lam2 : ∀ {F : ℝ × ℝ → ℝ}, Integrable F lam2 →
      (∫ y₀ in (0 : ℝ)..1, ∫ x₀ in (0 : ℝ)..1, F (x₀, y₀)) = ∫ p, F p ∂lam2 := fun {F} hF ↦ by
    dsimp only [lam2] at hF ⊢
    have hFp : Integrable F (unitUniformMeasure.prod unitUniformMeasure) :=
      Permuton.indep_def ▸ hF
    rw [Permuton.indep_def, integral_prod_symm F hFp]
    simp_rw [integral_unitUniformMeasure]
  rw [hdbl_to_lam2 hglog_int, hdbl_to_lam2 hĝ.integrable_mul_log]
  -- Define `ν p := if p ∈ openCellDomain x y I then (g p - ĝ p) / ĝ p else 0` (`6v_perm4.tex:593`).
  let ν : ℝ × ℝ → ℝ := fun p ↦
    if p ∈ openCellDomain x y I then (g p - ĝ p) / ĝ p else 0
  have hopen_meas : MeasurableSet (openCellDomain x y I) :=
    (isOpen_openCellDomain x y I).measurableSet
  have hν_meas : Measurable ν :=
    Measurable.ite hopen_meas ((hg_meas.sub hĝ.2.1).div hĝ.2.1) measurable_const
  -- Bounds on `ĝ` on and off `openCellDomain x y I`.
  have hĝ_bounds_ae : ∀ᵐ p ∂lam2,
      (p ∈ openCellDomain x y I → c ≤ ĝ p ∧ ĝ p ≤ C) ∧
      (p ∉ openCellDomain x y I → ĝ p = 0) := by
    filter_upwards [IsCellContinuousDensity.ae_mem_iUnion_cellIoo x y] with p ⟨u, v, hp_uv⟩
    rw [hĝ.2.2.2.2.1 u v p hp_uv]
    cases hI : I u v
    · have hn : p ∉ openCellDomain x y I := fun hm ↦ by
        obtain ⟨u', v', hIu'v', hp_u'v'⟩ := mem_openCellDomain.mp hm
        have heq_uv : (u', v') = (u, v) := by
          by_contra hne_uv
          have hdisj : Disjoint (cellIoo x y u' v') (cellIoo x y u v) := by
            rw [Set.disjoint_left, cellIoo_def, cellIoo_def]
            intro z hz1 hz2
            by_cases hu : u' = u
            · have hv : v' ≠ v := fun h ↦ hne_uv (Prod.ext hu h)
              rcases lt_or_gt_of_ne hv with hlt | hlt
              · exact lt_irrefl z.2 ((hz1.2.2.trans_le
                  (y.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).trans hz2.2.1)
              · exact lt_irrefl z.2 ((hz2.2.2.trans_le
                  (y.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).trans hz1.2.1)
            · rcases lt_or_gt_of_ne hu with hlt | hlt
              · exact lt_irrefl z.1 ((hz1.1.2.trans_le
                  (x.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).trans hz2.1.1)
              · exact lt_irrefl z.1 ((hz2.1.2.trans_le
                  (x.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).trans hz1.1.1)
          exact Set.disjoint_left.mp hdisj hp_u'v' hp_uv
        rcases Prod.mk.inj heq_uv with ⟨rfl, rfl⟩
        rw [hI] at hIu'v'; exact Bool.false_ne_true hIu'v'
      exact ⟨fun hm ↦ absurd hm hn,
        fun _ ↦ hĝ.2.2.2.2.2.1 u v hI p (cellIoo_subset_cellIcc x y u v hp_uv)⟩
    · have hm : p ∈ openCellDomain x y I := mem_openCellDomain.mpr ⟨u, v, hI, hp_uv⟩
      exact ⟨fun _ ↦ hĝ.2.2.2.2.2.2 u v hI p (cellIoo_subset_cellIcc x y u v hp_uv),
        fun hnot ↦ absurd hm hnot⟩
  have hĝ_le_C_ae : ∀ᵐ p ∂lam2, ĝ p ≤ C := by
    filter_upwards [hĝ_bounds_ae] with p ⟨h1, h2⟩
    by_cases hp : p ∈ openCellDomain x y I
    · exact (h1 hp).2
    · rw [h2 hp]; exact hC_pos.le
  have hg_zero_ae :=
    ae_zero_outside_openCellDomain_of_mem_restrictedHeightSet x y I hh_mem hg0 hg_meas hdens
  -- Key a.e. relations: `ν p * ĝ p = g p - ĝ p`, `-1 ≤ ν p`, and `|ν p| ≤ (1 / c) * |g p - ĝ p|`.
  have hν_rel_ae : ∀ᵐ p ∂lam2,
      ν p * ĝ p = g p - ĝ p ∧ g p = ĝ p * (1 + ν p) ∧ -1 ≤ ν p ∧
      |ν p| ≤ (1 / c) * |g p - ĝ p| := by
    filter_upwards [hĝ_bounds_ae, hg_zero_ae] with p ⟨hĝ_in, hĝ_out⟩ hg_out
    by_cases hp : p ∈ openCellDomain x y I
    · obtain ⟨hc_le, _⟩ := hĝ_in hp
      have hĝ_pos : 0 < ĝ p := hc.trans_le hc_le
      dsimp only [ν]
      rw [ite_eq_left hp]
      have h1 : (g p - ĝ p) / ĝ p * ĝ p = g p - ĝ p := div_mul_cancel₀ _ hĝ_pos.ne'
      have h2 : g p = ĝ p * (1 + (g p - ĝ p) / ĝ p) := by field_simp [hĝ_pos.ne']; ring
      have h3 : -1 ≤ (g p - ĝ p) / ĝ p := by
        rw [le_div_iff₀ hĝ_pos]; linarith [hg0 p]
      have h4 : |(g p - ĝ p) / ĝ p| ≤ (1 / c) * |g p - ĝ p| := by
        rw [abs_div, abs_of_pos hĝ_pos, one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hc hc_le
      exact ⟨h1, h2, h3, h4⟩
    · dsimp only [ν]
      rw [ite_eq_right hp, hg_out hp, hĝ_out hp]
      simp
  have hν_int : Integrable ν lam2 := by
    refine ((hg_int.sub hĝ.integrable).abs.const_mul (1 / c)).mono' hν_meas.aestronglyMeasurable ?_
    filter_upwards [hν_rel_ae] with p hp
    rw [Real.norm_eq_abs]; exact hp.2.2.2
  -- Total mass of `g` and `ĝ` is `1`, so `∫ |ν| ≤ (1 / c) * ∫ |g - ĝ| ≤ 2 / c` and `∫ (g - ĝ) = 0`.
  have hg_m' : Measurable fun p ↦ ENNReal.ofReal (g p) := by fun_prop
  have hĝ_m' : Measurable fun p ↦ ENNReal.ofReal (ĝ p) := by
    have : Measurable ĝ := hĝ.2.1; fun_prop
  have hg_mass1 : ∫ p, g p ∂lam2 = 1 := by
    have h1 : ∫ _, (1 : ℝ) ∂μ = 1 := by simp [μ]
    rw [hdens, integral_withDensity_eq_integral_toReal_smul
      hg_m' (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    have heq : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (g p)).toReal • (1 : ℝ)) = g := by
      ext p; rw [ENNReal.toReal_ofReal (hg0 p), smul_eq_mul, mul_one]
    rwa [heq] at h1
  have hĝ_mass1 : ∫ p, ĝ p ∂lam2 = 1 := by
    have h1 : ∫ _, (1 : ℝ) ∂h₀.toPermuton.toMeasure = 1 := by simp
    rw [hĝ.toMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
      hĝ_m' (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    have heq : (fun p : ℝ × ℝ ↦ (ENNReal.ofReal (ĝ p)).toReal • (1 : ℝ)) = ĝ := by
      ext p; rw [ENNReal.toReal_ofReal (hĝ.1 p), smul_eq_mul, mul_one]
    rwa [heq] at h1
  have hν_l1 : ∫ p, |ν p| ∂lam2 ≤ 2 / c := by
    calc ∫ p, |ν p| ∂lam2
        ≤ ∫ p, (1 / c) * |g p - ĝ p| ∂lam2 :=
          integral_mono_ae hν_int.abs ((hg_int.sub hĝ.integrable).abs.const_mul _)
            (hν_rel_ae.mono fun _ hp ↦ hp.2.2.2)
      _ = (1 / c) * ∫ p, |g p - ĝ p| ∂lam2 := integral_const_mul _ _
      _ ≤ (1 / c) * ∫ p, (g p + ĝ p) ∂lam2 := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono_ae (hg_int.sub hĝ.integrable).abs (hg_int.add hĝ.integrable)
              (ae_of_all _ fun p ↦ ?_)) (one_div_nonneg.mpr hc.le)
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hg0 p), abs_of_nonneg (hĝ.1 p)])
      _ = 2 / c := by
          rw [integral_add hg_int hĝ.integrable, hg_mass1, hĝ_mass1]; ring
  -- Define `f s t := h s t - h₀ s t` and verify `f x₀ y₀ = ∫_0^{y₀} ∫_{x₀}^1 ν * ĝ` on `[0, 1]²`.
  let f : ℝ → ℝ → ℝ := fun s t ↦ h s t - h₀ s t
  have hf_cont : Continuous (Function.uncurry f) :=
    h.continuous_uncurry.sub h₀.continuous_uncurry
  have hf_eq : ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ y₀ ∈ Set.Icc (0 : ℝ) 1,
      f x₀ y₀ = ∫ t in (0 : ℝ)..y₀, ∫ s in x₀..1, ν (s, t) * ĝ (s, t) := by
    intro x₀ hx₀ y₀ hy₀
    have hprod_int : Integrable (fun p ↦ ν p * ĝ p) lam2 :=
      (hg_int.sub hĝ.integrable).congr (hν_rel_ae.mono fun _ hp ↦ hp.1.symm)
    rw [← setIntegral_rect_indep hprod_int hx₀.1 hx₀.2 le_rfl le_rfl hy₀.1 hy₀.2]
    have hcongr : ∫ p in Set.Icc x₀ 1 ×ˢ Set.Icc 0 y₀, ν p * ĝ p ∂lam2 =
        ∫ p in Set.Icc x₀ 1 ×ˢ Set.Icc 0 y₀, (g p - ĝ p) ∂lam2 :=
      integral_congr_ae (ae_restrict_of_ae (hν_rel_ae.mono fun _ hp ↦ hp.1))
    rw [hcongr, integral_sub hg_int.integrableOn hĝ.integrable.integrableOn]
    have hg_rect : ∫ p in Set.Icc x₀ 1 ×ˢ Set.Icc 0 y₀, g p ∂lam2 = h x₀ y₀ := by
      rw [← h.measureReal_Icc_one_prod_zero_toPermuton hx₀ hy₀]
      change _ = μ.real (Set.Icc x₀ 1 ×ˢ Set.Icc 0 y₀)
      rw [hdens, measureReal_def, withDensity_apply _ (measurableSet_Icc.prod measurableSet_Icc),
        ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg0),
        ENNReal.toReal_ofReal
          (setIntegral_nonneg (measurableSet_Icc.prod measurableSet_Icc) fun p _ ↦ hg0 p)]
    have hĝ_rect : ∫ p in Set.Icc x₀ 1 ×ˢ Set.Icc 0 y₀, ĝ p ∂lam2 = h₀ x₀ y₀ := by
      rw [setIntegral_rect_indep hĝ.integrable hx₀.1 hx₀.2 le_rfl le_rfl hy₀.1 hy₀.2,
        ← hĝ.2.2.1 x₀ hx₀ y₀ hy₀]
    rw [hg_rect, hĝ_rect]
  -- Exact second-order energy expansion (`6v_perm4.tex:578-602`):
  -- `(E_h - E_h₀) = - ∫ ĝ * klFun(1 + ν) - r * ∫ ĝ * f * ν`!
  obtain ⟨hlog_diff_int, hlog_diff_val⟩ := integral_diff_mul_log_eq_neg_two_r_integral_height x y I
    hc hĝ hpot hh_mem hh₀_mem hg0 hg_meas hdens hĝ.1 hĝ.2.1 hĝ.toMeasure_eq_withDensity
  have hquad_diff : heightQuadTerm h - heightQuadTerm h₀ =
      -2 * (∫ p, h₀ p.1 p.2 * (g p - ĝ p) ∂lam2) -
        ∫ p, ĝ p * f p.1 p.2 * ν p ∂lam2 := by
    rw [heightQuadTerm_eq_half_sub_integral h, heightQuadTerm_eq_half_sub_integral h₀]
    have hpair_g : ∫ p, h p.1 p.2 ∂μ = ∫ p, h p.1 p.2 * g p ∂lam2 := by
      rw [hdens, integral_withDensity_eq_integral_toReal_smul
        hg_m' (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (hg0 p), smul_eq_mul, mul_comm]
    have hpair_ĝ : ∫ p, h₀ p.1 p.2 ∂h₀.toPermuton.toMeasure = ∫ p, h₀ p.1 p.2 * ĝ p ∂lam2 := by
      rw [hĝ.toMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
        hĝ_m' (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (hĝ.1 p), smul_eq_mul, mul_comm]
    have hcomm : ∫ p, h p.1 p.2 * ĝ p ∂lam2 = ∫ p, h₀ p.1 p.2 * g p ∂lam2 := by
      have h1 : ∫ p, h p.1 p.2 * ĝ p ∂lam2 = ∫ p, h p.1 p.2 ∂h₀.toPermuton.toMeasure := by
        rw [hĝ.toMeasure_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
          hĝ_m' (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        dsimp only; rw [ENNReal.toReal_ofReal (hĝ.1 p), smul_eq_mul, mul_comm]
      have h2 : ∫ p, h₀ p.1 p.2 * g p ∂lam2 = ∫ p, h₀ p.1 p.2 ∂μ := by
        rw [hdens, integral_withDensity_eq_integral_toReal_smul
          hg_m' (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        dsimp only; rw [ENNReal.toReal_ofReal (hg0 p), smul_eq_mul, mul_comm]
      rw [h1, h2]; exact integral_heightFun_comm h h₀
    have ih_g : Integrable (fun p ↦ h p.1 p.2 * g p) lam2 := by
      refine hg_int.mono' (h.continuous_uncurry.measurable.mul hg_meas).aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (h.mem_Icc_zero_one p.1 p.2).1, abs_of_nonneg (hg0 p)]
      exact mul_le_of_le_one_left (hg0 p) (h.mem_Icc_zero_one p.1 p.2).2
    have ih_ĝ : Integrable (fun p ↦ h p.1 p.2 * ĝ p) lam2 := by
      refine hĝ.integrable.mono'
        (h.continuous_uncurry.measurable.mul hĝ.2.1).aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (h.mem_Icc_zero_one p.1 p.2).1, abs_of_nonneg (hĝ.1 p)]
      exact mul_le_of_le_one_left (hĝ.1 p) (h.mem_Icc_zero_one p.1 p.2).2
    have ih₀_g : Integrable (fun p ↦ h₀ p.1 p.2 * g p) lam2 := by
      refine hg_int.mono' (h₀.continuous_uncurry.measurable.mul hg_meas).aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (h₀.mem_Icc_zero_one p.1 p.2).1, abs_of_nonneg (hg0 p)]
      exact mul_le_of_le_one_left (hg0 p) (h₀.mem_Icc_zero_one p.1 p.2).2
    have ih₀_ĝ : Integrable (fun p ↦ h₀ p.1 p.2 * ĝ p) lam2 := by
      refine hĝ.integrable.mono'
        (h₀.continuous_uncurry.measurable.mul hĝ.2.1).aestronglyMeasurable ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (h₀.mem_Icc_zero_one p.1 p.2).1, abs_of_nonneg (hĝ.1 p)]
      exact mul_le_of_le_one_left (hĝ.1 p) (h₀.mem_Icc_zero_one p.1 p.2).2
    have if_νĝ : Integrable (fun p ↦ ĝ p * f p.1 p.2 * ν p) lam2 := by
      have hae_eq : (fun p ↦ ĝ p * f p.1 p.2 * ν p) =ᵐ[lam2]
          fun p ↦ (h p.1 p.2 * g p - h p.1 p.2 * ĝ p) -
            (h₀ p.1 p.2 * g p - h₀ p.1 p.2 * ĝ p) := by
        filter_upwards [hν_rel_ae] with p hp
        dsimp only [f]
        have h1 := hp.1
        linear_combination f p.1 p.2 * h1
      exact ((ih_g.sub ih_ĝ).sub (ih₀_g.sub ih₀_ĝ)).congr hae_eq.symm
    have hfn_ν : ∫ p, ĝ p * f p.1 p.2 * ν p ∂lam2 =
        (∫ p, h p.1 p.2 * g p ∂lam2 - ∫ p, h p.1 p.2 * ĝ p ∂lam2) -
          (∫ p, h₀ p.1 p.2 * g p ∂lam2 - ∫ p, h₀ p.1 p.2 * ĝ p ∂lam2) := by
      have hae_eq : (fun p ↦ ĝ p * f p.1 p.2 * ν p) =ᵐ[lam2]
          fun p ↦ (h p.1 p.2 * g p - h p.1 p.2 * ĝ p) -
            (h₀ p.1 p.2 * g p - h₀ p.1 p.2 * ĝ p) := by
        filter_upwards [hν_rel_ae] with p hp
        dsimp only [f]
        linear_combination f p.1 p.2 * hp.1
      have s1 := integral_sub (ih_g.sub ih_ĝ) (ih₀_g.sub ih₀_ĝ)
      have s2 := integral_sub ih_g ih_ĝ
      have s3 := integral_sub ih₀_g ih₀_ĝ
      dsimp only [Pi.sub_apply] at s1 s2 s3
      rw [integral_congr_ae hae_eq, s1, s2, s3]
    have hh₀_sub : ∫ p, h₀ p.1 p.2 * (g p - ĝ p) ∂lam2 =
        ∫ p, h₀ p.1 p.2 * g p ∂lam2 - ∫ p, h₀ p.1 p.2 * ĝ p ∂lam2 := by
      have heq : (fun p ↦ h₀ p.1 p.2 * (g p - ĝ p)) =
          fun p ↦ h₀ p.1 p.2 * g p - h₀ p.1 p.2 * ĝ p := by ext; ring
      rw [heq, integral_sub ih₀_g ih₀_ĝ]
    rw [hpair_g, hpair_ĝ, hfn_ν, hh₀_sub, hcomm]
    ring
  -- Pointwise KL identity: `ĝ * klFun(1 + ν) = g log g - ĝ log ĝ - (g - ĝ) log ĝ - (g - ĝ)` a.e.
  have hkl_pt_ae : (fun p ↦ ĝ p * klFun (1 + ν p)) =ᵐ[lam2]
      fun p ↦ ((g p * Real.log (g p) - ĝ p * Real.log (ĝ p)) -
        (g p - ĝ p) * Real.log (ĝ p)) - (g p - ĝ p) := by
    filter_upwards [hĝ_bounds_ae, hg_zero_ae, hν_rel_ae]
      with p ⟨hĝ_in, hĝ_out⟩ hg_out ⟨hν1, hν2, _, _⟩
    by_cases hp : p ∈ openCellDomain x y I
    · have hĝ_pos : 0 < ĝ p := hc.trans_le (hĝ_in hp).1
      rw [klFun_apply]
      by_cases hg_pos : 0 < g p
      · have h1ν_pos : 0 < 1 + ν p := by
          by_contra hle; push Not at hle
          have : g p ≤ 0 := by rw [hν2]; exact mul_nonpos_of_nonneg_of_nonpos hĝ_pos.le hle
          linarith
        have hlog_prod : Real.log (g p) = Real.log (ĝ p) + Real.log (1 + ν p) := by
          rw [hν2, Real.log_mul hĝ_pos.ne' h1ν_pos.ne']
        rw [hlog_prod, hν2]
        ring
      · have hg_eq0 : g p = 0 := le_antisymm (le_of_not_gt hg_pos) (hg0 p)
        have h1ν_eq0 : 1 + ν p = 0 := by
          rw [hg_eq0] at hν2
          exact (mul_eq_zero.mp hν2.symm).resolve_left hĝ_pos.ne'
        rw [hg_eq0, h1ν_eq0]
        simp
    · rw [hg_out hp, hĝ_out hp]; simp
  have hkl_prod_int : Integrable (fun p ↦ ĝ p * klFun (1 + ν p)) lam2 :=
    (((hglog_int.sub hĝ.integrable_mul_log).sub hlog_diff_int).sub
      (hg_int.sub hĝ.integrable)).congr hkl_pt_ae.symm
  have hkl_prod_val : ∫ p, ĝ p * klFun (1 + ν p) ∂lam2 =
      (∫ p, g p * Real.log (g p) ∂lam2 - ∫ p, ĝ p * Real.log (ĝ p) ∂lam2) -
        (-2 * r * ∫ p, h₀ p.1 p.2 * (g p - ĝ p) ∂lam2) := by
    have s1 := integral_sub ((hglog_int.sub hĝ.integrable_mul_log).sub hlog_diff_int)
      (hg_int.sub hĝ.integrable)
    have s2 := integral_sub (hglog_int.sub hĝ.integrable_mul_log) hlog_diff_int
    have s3 := integral_sub hglog_int hĝ.integrable_mul_log
    have s4 := integral_sub hg_int hĝ.integrable
    dsimp only [Pi.sub_apply] at s1 s2 s3 s4
    rw [integral_congr_ae hkl_pt_ae, s1, s2, s3, s4, hlog_diff_val, hg_mass1, hĝ_mass1]
    ring
  -- Combine `hkl_prod_val` and `hquad_diff`:
  -- `(-∫ g log g + r * heightQuadTerm h) - (-∫ ĝ log ĝ + r * heightQuadTerm h₀)`
  -- `= - ∫ ĝ * klFun(1 + ν) - r * ∫ ĝ * f * ν`!
  let S_le : Set (ℝ × ℝ) := {p | |ν p| ≤ 1 / 2}
  let S_gt : Set (ℝ × ℝ) := {p | 1 / 2 < |ν p|}
  have hS_le : MeasurableSet S_le :=
    measurableSet_le (continuous_abs.measurable.comp hν_meas) measurable_const
  have hS_gt : MeasurableSet S_gt :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hν_meas)
  let J_sq := ∫ p in S_le, (ν p) ^ 2 ∂lam2
  let J_l1 := ∫ p in S_gt, |ν p| ∂lam2
  have hJ_sq_nn : 0 ≤ J_sq := setIntegral_nonneg hS_le fun _ _ ↦ sq_nonneg _
  have hJ_l1_nn : 0 ≤ J_l1 := setIntegral_nonneg hS_gt fun _ _ ↦ abs_nonneg _
  -- Lower bound `∫ ĝ * klFun(1 + ν) ≥ (c / 4) * J_sq + (c / 10) * J_l1`.
  have hsq_ind_int : Integrable (S_le.indicator fun p ↦ (ν p) ^ 2) lam2 := by
    refine Integrable.of_bound (((hν_meas.pow_const 2).indicator hS_le).aestronglyMeasurable)
      (1 / 4) (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ S_le
    · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |ν p| ≤ 1 / 2 := hp
      have h2 := sq_le_sq.mpr (show |ν p| ≤ |1 / 2| by simpa using h1)
      linarith
    · rw [Set.indicator_of_notMem hp, norm_zero]; norm_num
  have hl1_ind_int : Integrable (S_gt.indicator fun p ↦ |ν p|) lam2 := hν_int.abs.indicator hS_gt
  have hkl_lb : (c / 4) * J_sq + (c / 10) * J_l1 ≤ ∫ p, ĝ p * klFun (1 + ν p) ∂lam2 := by
    have hae_lb : ∀ᵐ p ∂lam2,
        (c / 4) * S_le.indicator (fun q ↦ (ν q) ^ 2) p +
          (c / 10) * S_gt.indicator (fun q ↦ |ν q|) p ≤ ĝ p * klFun (1 + ν p) := by
      filter_upwards [hĝ_bounds_ae, hν_rel_ae] with p ⟨hĝ_in, _⟩ ⟨_, _, hν_ge, _⟩
      by_cases hp_open : p ∈ openCellDomain x y I
      · have hc_le : c ≤ ĝ p := (hĝ_in hp_open).1
        have hkl_ge := klFun_one_add_ge hν_ge
        have hkl_nn : 0 ≤ klFun (1 + ν p) := klFun_nonneg (by linarith)
        by_cases hle : |ν p| ≤ 1 / 2
        · have hn : p ∉ S_gt := not_lt.mpr hle
          rw [Set.indicator_of_mem hle, Set.indicator_of_notMem hn, mul_zero, add_zero]
          rw [ite_eq_left hle] at hkl_ge
          calc (c / 4) * (ν p) ^ 2 = c * ((ν p) ^ 2 / 4) := by ring
            _ ≤ ĝ p * klFun (1 + ν p) := mul_le_mul hc_le hkl_ge (by positivity) (hc.le.trans hc_le)
        · have hgt : p ∈ S_gt := lt_of_not_ge hle
          rw [Set.indicator_of_notMem hle, Set.indicator_of_mem hgt, mul_zero, zero_add]
          rw [ite_eq_right hle] at hkl_ge
          calc (c / 10) * |ν p| = c * (|ν p| / 10) := by ring
            _ ≤ ĝ p * klFun (1 + ν p) := mul_le_mul hc_le hkl_ge (by positivity) (hc.le.trans hc_le)
      · have hν0 : ν p = 0 := by dsimp only [ν]; rw [ite_eq_right hp_open]
        have h0_le : p ∈ S_le := by change |ν p| ≤ 1 / 2; rw [hν0, abs_zero]; norm_num
        have h0_gt : p ∉ S_gt := by change ¬ 1 / 2 < |ν p|; rw [hν0, abs_zero]; norm_num
        rw [Set.indicator_of_mem h0_le, Set.indicator_of_notMem h0_gt, hν0]
        simp [klFun_apply]
    have hlin_int := (hsq_ind_int.const_mul (c / 4)).add (hl1_ind_int.const_mul (c / 10))
    have hint_le := integral_mono_ae hlin_int hkl_prod_int hae_lb
    dsimp only [Pi.add_apply] at hint_le
    have hs := integral_add (hsq_ind_int.const_mul (c / 4)) (hl1_ind_int.const_mul (c / 10))
    rwa [hs, integral_const_mul, integral_const_mul, integral_indicator hS_le,
      integral_indicator hS_gt] at hint_le
  -- Bound `|r * ∫ ĝ * f * ν|` using `lemma_weighted_product_bound`.
  have hw_ub := lemma_weighted_product_bound hc hC_pos.le hĝ.1 hĝ.2.1 hĝ_le_C_ae
    hν_meas hν_int hν_l1 hf_cont hf_eq
  have hr_term_ub : -(r * ∫ p, ĝ p * f p.1 p.2 * ν p ∂lam2) ≤
      |r| * C ^ 2 * J_sq + |r| * (4 * C ^ 2 / c) * J_l1 := by
    calc -(r * ∫ p, ĝ p * f p.1 p.2 * ν p ∂lam2)
        ≤ |r * ∫ p, ĝ p * f p.1 p.2 * ν p ∂lam2| := neg_le_abs _
      _ = |r| * |∫ p, ĝ p * f p.1 p.2 * ν p ∂lam2| := abs_mul _ _
      _ ≤ |r| * (C ^ 2 * J_sq + (4 * C ^ 2 / c) * J_l1) :=
          mul_le_mul_of_nonneg_left hw_ub (abs_nonneg r)
      _ = |r| * C ^ 2 * J_sq + |r| * (4 * C ^ 2 / c) * J_l1 := by ring
  -- Non-vanishing of `J_sq + J_l1`: if both vanish, `ν = 0` a.e., so `g = ĝ` a.e. and `h = h₀`!
  have hJ_pos : 0 < J_sq + J_l1 := by
    by_contra hle0
    have hJ_sq0 : J_sq = 0 := le_antisymm (by linarith) hJ_sq_nn
    have hJ_l10 : J_l1 = 0 := le_antisymm (by linarith) hJ_l1_nn
    have hsq_ae0 : (S_le.indicator fun p ↦ (ν p) ^ 2) =ᵐ[lam2] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun p ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) p) hsq_ind_int).mp ?_
      rwa [integral_indicator hS_le]
    have hl1_ae0 : (S_gt.indicator fun p ↦ |ν p|) =ᵐ[lam2] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun p ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) p) hl1_ind_int).mp ?_
      rwa [integral_indicator hS_gt]
    have hg_eq_ĝ_ae : g =ᵐ[lam2] ĝ := by
      filter_upwards [hsq_ae0, hl1_ae0, hν_rel_ae] with p hp_sq hp_l1 ⟨hν1, _, _, _⟩
      have hνp0 : ν p = 0 := by
        by_cases hle : |ν p| ≤ 1 / 2
        · change S_le.indicator (fun q ↦ (ν q) ^ 2) p = 0 at hp_sq
          rw [Set.indicator_of_mem hle] at hp_sq
          exact sq_eq_zero_iff.mp hp_sq
        · have hgt : p ∈ S_gt := lt_of_not_ge hle
          change S_gt.indicator (fun q ↦ |ν q|) p = 0 at hp_l1
          rw [Set.indicator_of_mem hgt] at hp_l1
          exact abs_eq_zero.mp hp_l1
      rw [hνp0, zero_mul] at hν1
      linarith
    have hmu_eq : h.toPermuton.toMeasure = h₀.toPermuton.toMeasure := by
      change μ = h₀.toPermuton.toMeasure
      rw [hdens, hĝ.toMeasure_eq_withDensity]
      exact withDensity_congr_ae (hg_eq_ĝ_ae.mono fun p hp ↦ by dsimp only; rw [hp])
    exact hne (HeightFun.equivPermuton.injective (Permuton.ext hmu_eq))
  -- Strict negativity of the small-`|r|` coefficients from `|r| < smallRThreshold c C`.
  rw [smallRThreshold_def, lt_min_iff] at hr
  have hcoeff1 : |r| * C ^ 2 < c / 8 := by
    have := (lt_div_iff₀ (show (0 : ℝ) < 8 * C ^ 2 by positivity)).mp hr.1
    linarith
  have hcoeff2 : |r| * (4 * C ^ 2 / c) < c / 20 := by
    have h1 := (lt_div_iff₀ (show (0 : ℝ) < 80 * C ^ 2 by positivity)).mp hr.2
    rw [show |r| * (4 * C ^ 2 / c) = (|r| * (80 * C ^ 2)) / (20 * c) by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- Conclude `E(h) - E(h₀) ≤ -(c / 8) * J_sq - (c / 20) * J_l1 < 0`.
  have hstrict : (|r| * C ^ 2 - c / 4) * J_sq + (|r| * (4 * C ^ 2 / c) - c / 10) * J_l1 < 0 := by
    have h1 : (|r| * C ^ 2 - c / 4) * J_sq ≤ -(c / 8) * J_sq :=
      mul_le_mul_of_nonneg_right (by linarith) hJ_sq_nn
    have h2 : (|r| * (4 * C ^ 2 / c) - c / 10) * J_l1 ≤ -(c / 20) * J_l1 :=
      mul_le_mul_of_nonneg_right (by linarith) hJ_l1_nn
    have hpos_sum : 0 < (c / 8) * J_sq + (c / 20) * J_l1 := by
      have : (c / 20) * (J_sq + J_l1) ≤ (c / 8) * J_sq + (c / 20) * J_l1 := by nlinarith
      exact lt_of_lt_of_le (mul_pos (by positivity) hJ_pos) this
    linarith
  have hr_quad : r * heightQuadTerm h - r * heightQuadTerm h₀ =
      -2 * r * (∫ p, h₀ p.1 p.2 * (g p - ĝ p) ∂lam2) -
        r * ∫ p, ĝ p * f p.1 p.2 * ν p ∂lam2 := by
    linear_combination r * hquad_diff
  linarith [hr_quad, hkl_prod_val, hkl_lb, hr_term_ub, hstrict]

/-- **Theorem 3.15 (`Theorem_maximizer_small_r`, `6v_perm4.tex:554-556`)**: for any convex array
`IsConvexArray I`, real constants `0 < c < C`, and `|r| < smallRThreshold c C`, any smooth EL
solution `IsSmoothELSolution x y I r c C h₀` is the strict unique maximizer of `permutonEnergy r`
on `restrictedHeightSet x y I`. -/
theorem theorem_maximizer_small_r {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (hI : IsConvexArray I)
    {c C : ℝ} (hc : 0 < c) (hcC : c < C) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, |r| < r₀ →
      ∀ h₀ : HeightFun, IsSmoothELSolution x y I r c C h₀ →
        h₀ ∈ restrictedHeightSet x y I ∧
        ∀ h ∈ restrictedHeightSet x y I, h ≠ h₀ → permutonEnergy r h < permutonEnergy r h₀ := by
  refine ⟨smallRThreshold c C, smallRThreshold_pos hc (hc.trans hcC), fun r hr h₀ hs ↦ ?_⟩
  rcases hs with ⟨hh₀_mem, ĝ, gCell, hĝ, hel⟩
  have hpot := IsSmoothELSolution.hasAdditiveELPotential_of_isConvexArray hI hc hĝ hel
  exact ⟨hh₀_mem, fun h hh hne ↦
    theorem_maximizer_small_r_of_hasAdditiveELPotential x y I hc hcC hr hh₀_mem hĝ hpot hh hne⟩

/-! ### 5. Block Smooth Densities and Non-Convex `3 × 3` Counterexample at `r = 0` -/

/-- `blockHeightFun x y B` belongs to `restrictedHeightSet x y I` whenever `B u v = 0` on all
forbidden cells `I u v = false`. -/
theorem blockHeightFun_mem_restrictedHeightSet {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) (B : Matrix (Fin k) (Fin l) ℝ)
    (hB0 : ∀ u v, 0 ≤ B u v) (hrow : ∀ u, ∑ v, B u v = x.step u)
    (hcol : ∀ v, ∑ u, B u v = y.step v)
    (hsupp : ∀ u v, I u v = false → B u v = 0) :
    blockHeightFun x y B hB0 hrow hcol ∈ restrictedHeightSet x y I := by
  rw [mem_restrictedHeightSet_iff_measure_cellIcc_eq_zero, toMeasure_blockHeightFun]
  intro u v hIf
  rw [blockMeasure_cellIcc x y hB0 u v, hsupp u v hIf, ENNReal.ofReal_zero]

/-- Piecewise-constant cell density constructor: if `B` is supported on `{I u v = true}` with cell
densities `B u v / (x.step u * y.step v) ∈ [c, C]` on active cells, then `blockHeightFun x y B`
admits an explicit `IsCellContinuousDensity x y I c C`. -/
theorem isCellContinuousDensity_blockHeightFun {k l : ℕ} (x : UnitGrid k) (y : UnitGrid l)
    (I : Matrix (Fin k) (Fin l) Bool) {c C : ℝ} (B : Matrix (Fin k) (Fin l) ℝ)
    (hB0 : ∀ u v, 0 ≤ B u v) (hrow : ∀ u, ∑ v, B u v = x.step u)
    (hcol : ∀ v, ∑ u, B u v = y.step v)
    (hsupp : ∀ u v, I u v = false → B u v = 0)
    (hbnd : ∀ u v, I u v = true →
      c ≤ B u v / (x.step u * y.step v) ∧ B u v / (x.step u * y.step v) ≤ C) :
    let d : Fin k → Fin l → ℝ := fun u v ↦ B u v / (x.step u * y.step v)
    let g : ℝ × ℝ → ℝ := fun p ↦ ∑ u : Fin k, ∑ v : Fin l,
      (cellIoo x y u v).indicator (fun _ ↦ d u v) p
    let gCell : Fin k → Fin l → ℝ → ℝ → ℝ := fun u v _ _ ↦ d u v
    IsCellContinuousDensity x y I c C (blockHeightFun x y B hB0 hrow hcol) g gCell := by
  intro d g gCell
  have hd0 : ∀ u v, 0 ≤ d u v := fun u v ↦
    div_nonneg (hB0 u v) (mul_pos (x.step_pos u) (y.step_pos v)).le
  have hg0 : ∀ p, 0 ≤ g p := fun p ↦
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      Set.indicator_nonneg (fun _ _ ↦ hd0 u v) p
  have hg_meas : Measurable g :=
    Finset.measurable_sum _ fun u _ ↦ Finset.measurable_sum _ fun v _ ↦
      measurable_const.indicator (isOpen_cellIoo x y u v).measurableSet
  have hdisj_oo : ∀ {u₁ u₂ : Fin k} {v₁ v₂ : Fin l}, (u₁, v₁) ≠ (u₂, v₂) →
      Disjoint (cellIoo x y u₁ v₁) (cellIoo x y u₂ v₂) := fun {u₁ u₂ v₁ v₂} hne ↦ by
    rw [Set.disjoint_left, cellIoo_def, cellIoo_def]
    intro z hz1 hz2
    by_cases hu : u₁ = u₂
    · have hv : v₁ ≠ v₂ := fun h ↦ hne (Prod.ext hu h)
      rcases lt_or_gt_of_ne hv with hlt | hlt
      · exact lt_irrefl z.2 ((hz1.2.2.trans_le
          (y.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).trans hz2.2.1)
      · exact lt_irrefl z.2 ((hz2.2.2.trans_le
          (y.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).trans hz1.2.1)
    · rcases lt_or_gt_of_ne hu with hlt | hlt
      · exact lt_irrefl z.1 ((hz1.1.2.trans_le
          (x.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).trans hz2.1.1)
      · exact lt_irrefl z.1 ((hz2.1.2.trans_le
          (x.monotone (Fin.succ_le_castSucc_iff.mpr hlt))).trans hz1.1.1)
  have hg_int : Integrable g Permuton.indep.toMeasure :=
    integrable_finsetSum _ fun u _ ↦ integrable_finsetSum _ fun v _ ↦
      (integrable_const (d u v)).indicator (isOpen_cellIoo x y u v).measurableSet
  have hrep : ∀ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ y₀ ∈ Set.Icc (0 : ℝ) 1,
      blockHeightFun x y B hB0 hrow hcol x₀ y₀ =
        ∫ t in (0 : ℝ)..y₀, ∫ s in x₀..1, g (s, t) := by
    intro x₀ hx₀ y₀ hy₀
    set R := Set.Icc x₀ 1 ×ˢ Set.Icc 0 y₀
    have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
    rw [← setIntegral_rect_indep hg_int hx₀.1 hx₀.2 le_rfl le_rfl hy₀.1 hy₀.2,
      ← (blockHeightFun x y B hB0 hrow hcol).measureReal_Icc_one_prod_zero_toPermuton hx₀ hy₀,
      toMeasure_blockHeightFun]
    dsimp only [g]
    rw [integral_finsetSum _ fun u _ ↦ (integrable_finsetSum _ fun v _ ↦
      (integrable_const (d u v)).indicator (isOpen_cellIoo x y u v).measurableSet).integrableOn]
    have hsum_bm : (blockMeasure x y B).real R =
        ∑ u : Fin k, ∑ v : Fin l, d u v * volume.real (R ∩ cellIcc x y u v) := by
      rw [measureReal_def, blockMeasure_def]
      have hfin_sum : ∀ {ι : Type} (s : Finset ι) (μf : ι → Measure (ℝ × ℝ)),
          (∀ i ∈ s, μf i R ≠ ⊤) → ((∑ i ∈ s, μf i) R).toReal = ∑ i ∈ s, (μf i R).toReal := by
        classical
        intro ι s μf
        induction s using Finset.induction with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hfin
          have hfa : μf a R ≠ ⊤ := hfin a (Finset.mem_insert_self a s)
          have hfs : (∑ i ∈ s, μf i) R ≠ ⊤ := by
            have heq : (∑ i ∈ s, μf i) R = ∑ i ∈ s, μf i R := by
              clear ih hfin hfa ha
              induction s using Finset.induction with
              | empty => simp
              | insert b t hb iht => rw [Finset.sum_insert hb, Finset.sum_insert hb, add_apply, iht]
            rw [heq]
            exact (ENNReal.sum_lt_top.mpr fun i hi ↦
              (hfin i (Finset.mem_insert_of_mem hi)).lt_top).ne
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ENNReal.toReal_add hfa hfs,
            ih fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)]
      have hcell_lt_top : ∀ (u : Fin k) (v : Fin l),
          (ENNReal.ofReal (d u v) • volume.restrict (cellIcc x y u v)) R ≠ ⊤ := fun u v ↦ by
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply hR_meas]
        refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
        refine (lt_of_le_of_lt (measure_mono Set.inter_subset_right) ?_).ne
        rw [cellIcc_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
          Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      change ((∑ u : Fin k, ∑ v : Fin l,
          ENNReal.ofReal (d u v) • volume.restrict (cellIcc x y u v)) R).toReal =
        ∑ u : Fin k, ∑ v : Fin l, d u v * volume.real (R ∩ cellIcc x y u v)
      have houter := hfin_sum (Finset.univ : Finset (Fin k))
        (fun u : Fin k ↦ ∑ v : Fin l, ENNReal.ofReal (d u v) • volume.restrict (cellIcc x y u v))
        fun u _ ↦ by
          have heq : (∑ v : Fin l, ENNReal.ofReal (d u v) • volume.restrict (cellIcc x y u v)) R =
              ∑ v : Fin l, (ENNReal.ofReal (d u v) • volume.restrict (cellIcc x y u v)) R := by
            classical
            induction (Finset.univ : Finset (Fin l)) using Finset.induction with
            | empty => simp
            | insert b t hb iht => rw [Finset.sum_insert hb, Finset.sum_insert hb, add_apply, iht]
          rw [heq]
          exact (ENNReal.sum_lt_top.mpr fun v _ ↦ (hcell_lt_top u v).lt_top).ne
      refine houter.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
      have hinner := hfin_sum (Finset.univ : Finset (Fin l))
        (fun v : Fin l ↦ ENNReal.ofReal (d u v) • volume.restrict (cellIcc x y u v))
        fun v _ ↦ hcell_lt_top u v
      refine hinner.trans (Finset.sum_congr rfl fun v _ ↦ ?_)
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hR_meas, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hd0 u v), ← measureReal_def, Set.inter_comm]
    rw [hsum_bm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_finsetSum _ fun v _ ↦
      ((integrable_const (d u v)).indicator (isOpen_cellIoo x y u v).measurableSet).integrableOn]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hind : R.indicator (fun p ↦ (cellIoo x y u v).indicator (fun _ ↦ d u v) p) =
        (R ∩ cellIoo x y u v).indicator (fun _ ↦ d u v) :=
      Set.indicator_indicator R (cellIoo x y u v) (fun _ ↦ d u v)
    rw [← integral_indicator hR_meas, hind,
      integral_indicator (hR_meas.inter (isOpen_cellIoo x y u v).measurableSet),
      setIntegral_const, smul_eq_mul, mul_comm]
    congr 1
    have hsub_sq : R ∩ cellIoo x y u v ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      rintro ⟨s, t⟩ ⟨⟨hs, ht⟩, _⟩
      exact ⟨⟨hx₀.1.trans hs.1, hs.2⟩, ⟨ht.1, ht.2.trans hy₀.2⟩⟩
    rw [measureReal_def, measureReal_def, Permuton.indep_def, unitUniformMeasure_def,
      Measure.prod_restrict, ← Measure.volume_eq_prod,
      Measure.restrict_apply (hR_meas.inter (isOpen_cellIoo x y u v).measurableSet),
      Set.inter_eq_left.mpr hsub_sq]
    congr 1
    rw [show R = Set.Icc x₀ 1 ×ˢ Set.Icc 0 y₀ from rfl, cellIcc_def, cellIoo_def,
      Set.prod_inter_prod, Set.prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Measure.prod_prod, Set.Icc_inter_Icc, Real.volume_Icc]
    have hvol_cc_oo : ∀ (a₁ b₁ a₂ b₂ : ℝ),
        volume (Set.Icc a₁ b₁ ∩ Set.Ioo a₂ b₂) = ENNReal.ofReal (min b₁ b₂ - max a₁ a₂) := by
      intro a₁ b₁ a₂ b₂
      have hsub1 : Set.Ioo (max a₁ a₂) (min b₁ b₂) ⊆ Set.Icc a₁ b₁ ∩ Set.Ioo a₂ b₂ :=
        fun z hz ↦ ⟨⟨(le_max_left _ _).trans hz.1.le, hz.2.le.trans (min_le_left _ _)⟩,
          ⟨lt_of_le_of_lt (le_max_right _ _) hz.1, lt_of_lt_of_le hz.2 (min_le_right _ _)⟩⟩
      have hsub2 : Set.Icc a₁ b₁ ∩ Set.Ioo a₂ b₂ ⊆ Set.Icc (max a₁ a₂) (min b₁ b₂) :=
        fun z ⟨h1, h2⟩ ↦ ⟨max_le h1.1 h2.1.le, le_min h1.2 h2.2.le⟩
      exact le_antisymm
        ((measure_mono hsub2).trans_eq Real.volume_Icc)
        ((Real.volume_Ioo (a := max a₁ a₂) (b := min b₁ b₂)).symm.trans_le (measure_mono hsub1))
    rw [hvol_cc_oo, hvol_cc_oo, Set.Icc_inter_Icc, Real.volume_Icc]
  refine ⟨hg0, hg_meas, hrep, fun u v ↦ continuousOn_const, fun u v p hp ↦ ?_,
    fun u v hIf p _ ↦ ?_, fun u v hIt p _ ↦ hbnd u v hIt⟩
  · dsimp only [g, gCell]
    have hu : ∀ u' : Fin k, (∑ v' : Fin l, (cellIoo x y u' v').indicator (fun _ ↦ d u' v') p) =
        if u' = u then d u v else 0 := fun u' ↦ by
      rcases eq_or_ne u' u with rfl | heq_u
      · rw [ite_eq_left rfl]
        have hv : ∀ v' : Fin l, (cellIoo x y u' v').indicator (fun _ ↦ d u' v') p =
            if v' = v then d u' v else 0 := fun v' ↦ by
          rcases eq_or_ne v' v with rfl | heq_v
          · rw [ite_eq_left rfl]; exact Set.indicator_of_mem hp (fun _ ↦ d u' v')
          · rw [ite_eq_right heq_v]
            exact Set.indicator_of_notMem
              (fun hm ↦ Set.disjoint_left.mp (hdisj_oo (fun h ↦ heq_v (Prod.mk.inj h).2)) hm hp)
              (fun _ ↦ d u' v')
        simp_rw [hv]; simp
      · rw [ite_eq_right heq_u]
        exact Finset.sum_eq_zero fun v' _ ↦ Set.indicator_of_notMem
          (fun hm ↦ Set.disjoint_left.mp (hdisj_oo (fun h ↦ heq_u (Prod.mk.inj h).1)) hm hp)
          (fun _ ↦ d u' v')
    simp_rw [hu]; simp
  · dsimp only [gCell, d]; rw [hsupp u v hIf, zero_div]

/-- **Counterexample to Theorem 3.15 without `IsConvexArray` / `HasAdditiveELPotential`**:
on the uniform `3 × 3` grid `x = y = (0, 1/3, 2/3, 1)` with non-convex array
`I u v = decide (u ≠ v)` at `r = 0`, there exist `h_cyc, h_unif ∈ restrictedHeightSet x y I` such
that `IsSmoothELSolution x y I 0 1 2 h_cyc` holds, yet
`permutonEnergy 0 h_cyc < permutonEnergy 0 h_unif`. -/
theorem counterexample_nonconvex_smoothELSolution_not_maximizer :
    ∃ (x : UnitGrid 3) (I : Matrix (Fin 3) (Fin 3) Bool) (h_cyc h_unif : HeightFun),
      ¬ IsConvexArray I ∧
      IsSmoothELSolution x x I 0 1 2 h_cyc ∧
      h_unif ∈ restrictedHeightSet x x I ∧
      permutonEnergy 0 h_cyc < permutonEnergy 0 h_unif := by
  let x : UnitGrid 3 :=
    { toRealGrid :=
        { pts := fun i ↦ (i.val : ℝ) / 3
          strictMono := fun i j hij ↦ by
            have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
            linarith }
      pts_zero := by simp
      pts_last := by norm_num [Fin.val_last] }
  have hx_step : ∀ u : Fin 3, x.step u = 1 / 3 := fun u ↦ by
    rw [UnitGrid.step_def]
    change ((u.succ.val : ℝ) / 3) - ((u.castSucc.val : ℝ) / 3) = 1 / 3
    rw [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  let I : Matrix (Fin 3) (Fin 3) Bool := Matrix.of fun u v ↦ decide (u ≠ v)
  have hnot_conv : ¬ IsConvexArray I := by
    intro hI
    have h02 := hI.col_mem_of_le (u := 1) (v₁ := 0) (v := 1) (v₂ := 2)
      (by simp) (by simp) (by decide) (by decide)
    have h11 : I 1 1 = false := by simp only [I, Matrix.of_apply]; decide
    rw [h11] at h02
    exact Bool.false_ne_true h02
  -- Cyclic uneven weights `1/9` on `(0, 1), (1, 2), (2, 0)` and `2/9` on `(1, 0), (2, 1), (0, 2)`.
  let bCyc : Fin 3 → Fin 3 → ℝ := fun u v ↦
    if u = v then 0
    else if (u.val + 1) % 3 = v.val then 1 / 9
    else 2 / 9
  let bUnif : Fin 3 → Fin 3 → ℝ := fun u v ↦
    if u = v then 0 else 1 / 6
  let B_cyc : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of bCyc
  let B_unif : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of bUnif
  have hBc0 : ∀ u v, 0 ≤ B_cyc u v := fun u v ↦ by
    simp only [B_cyc, Matrix.of_apply, bCyc]; split_ifs <;> norm_num
  have hBc_row : ∀ u, ∑ v, B_cyc u v = x.step u := fun u ↦ by
    rw [hx_step u, Fin.sum_univ_three]
    fin_cases u <;> simp only [B_cyc, Matrix.of_apply, bCyc] <;> norm_num
  have hBc_col : ∀ v, ∑ u, B_cyc u v = x.step v := fun v ↦ by
    rw [hx_step v, Fin.sum_univ_three]
    fin_cases v <;> simp only [B_cyc, Matrix.of_apply, bCyc] <;> norm_num
  have hBu0 : ∀ u v, 0 ≤ B_unif u v := fun u v ↦ by
    simp only [B_unif, Matrix.of_apply, bUnif]; split_ifs <;> norm_num
  have hBu_row : ∀ u, ∑ v, B_unif u v = x.step u := fun u ↦ by
    rw [hx_step u, Fin.sum_univ_three]
    fin_cases u <;> simp only [B_unif, Matrix.of_apply, bUnif] <;> norm_num
  have hBu_col : ∀ v, ∑ u, B_unif u v = x.step v := fun v ↦ by
    rw [hx_step v, Fin.sum_univ_three]
    fin_cases v <;> simp only [B_unif, Matrix.of_apply, bUnif] <;> norm_num
  let h_cyc := blockHeightFun x x B_cyc hBc0 hBc_row hBc_col
  let h_unif := blockHeightFun x x B_unif hBu0 hBu_row hBu_col
  have hsupp_cyc : ∀ u v, I u v = false → B_cyc u v = 0 := fun u v hIf ↦ by
    have heq : u = v := by simpa [I] using hIf
    simp [B_cyc, bCyc, heq]
  have hsupp_unif : ∀ u v, I u v = false → B_unif u v = 0 := fun u v hIf ↦ by
    have heq : u = v := by simpa [I] using hIf
    simp [B_unif, bUnif, heq]
  have hmem_cyc : h_cyc ∈ restrictedHeightSet x x I :=
    blockHeightFun_mem_restrictedHeightSet x x I B_cyc hBc0 hBc_row hBc_col hsupp_cyc
  have hmem_unif : h_unif ∈ restrictedHeightSet x x I :=
    blockHeightFun_mem_restrictedHeightSet x x I B_unif hBu0 hBu_row hBu_col hsupp_unif
  have hdens_cyc := isCellContinuousDensity_blockHeightFun x x I (c := 1) (C := 2) B_cyc
    hBc0 hBc_row hBc_col hsupp_cyc
    (fun u v hIt ↦ by
      have hne : u ≠ v := by simpa [I] using hIt
      rw [hx_step u, hx_step v]
      simp only [B_cyc, Matrix.of_apply, bCyc, ite_eq_right hne]
      split_ifs <;> norm_num)
  -- Key fact: if `u_i ≠ v_j` in `Fin 3` (`i, j ∈ {1, 2}`), then `u₁ = u₂` or `v₁ = v₂`.
  have hno_rect : ∀ (u₁ u₂ v₁ v₂ : Fin 3),
      B_cyc u₁ v₁ ≠ 0 → B_cyc u₂ v₂ ≠ 0 → B_cyc u₁ v₂ ≠ 0 → B_cyc u₂ v₁ ≠ 0 →
      u₁ = u₂ ∨ v₁ = v₂ := by
    intro u₁ u₂ v₁ v₂ h11 h22 h12 h21
    have hn11 : u₁ ≠ v₁ := fun h ↦ h11 (by simp [B_cyc, bCyc, h])
    have hn22 : u₂ ≠ v₂ := fun h ↦ h22 (by simp [B_cyc, bCyc, h])
    have hn12 : u₁ ≠ v₂ := fun h ↦ h12 (by simp [B_cyc, bCyc, h])
    have hn21 : u₂ ≠ v₁ := fun h ↦ h21 (by simp [B_cyc, bCyc, h])
    have hval : u₁.val = u₂.val ∨ v₁.val = v₂.val := by
      have := Fin.val_ne_of_ne hn11
      have := Fin.val_ne_of_ne hn22
      have := Fin.val_ne_of_ne hn12
      have := Fin.val_ne_of_ne hn21
      omega
    exact hval.imp Fin.ext Fin.ext
  have hsmooth_cyc : IsSmoothELSolution x x I 0 1 2 h_cyc := by
    refine ⟨hmem_cyc, _, _, hdens_cyc, ?_⟩
    intro x₁ x₂ y₁ y₂ hx1 hx12 hx2 hy1 hy12 hy2 hLL hRR hLR hRL
    have hx1_oo : x₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx1, hx12.trans_lt hx2⟩
    have hx2_oo : x₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx1.trans_le hx12, hx2⟩
    have hy1_oo : y₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy1, hy12.trans_lt hy2⟩
    have hy2_oo : y₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy1.trans_le hy12, hy2⟩
    rw [hdens_cyc.quadLimLL_eq hx1_oo hy1_oo] at hLL ⊢
    rw [hdens_cyc.quadLimRR_eq hx2_oo hy2_oo] at hRR ⊢
    rw [hdens_cyc.quadLimLR_eq hx1_oo hy2_oo] at hLR ⊢
    rw [hdens_cyc.quadLimRL_eq hx2_oo hy1_oo] at hRL ⊢
    set u₁ := x.leftCellIdx x₁ hx1_oo.1 hx1_oo.2.le
    set u₂ := x.rightCellIdx x₂ hx2_oo.1.le hx2_oo.2
    set v₁ := x.leftCellIdx y₁ hy1_oo.1 hy1_oo.2.le
    set v₂ := x.rightCellIdx y₂ hy2_oo.1.le hy2_oo.2
    have hb11 : B_cyc u₁ v₁ ≠ 0 := fun h0 ↦ by simp [h0] at hLL
    have hb22 : B_cyc u₂ v₂ ≠ 0 := fun h0 ↦ by simp [h0] at hRR
    have hb12 : B_cyc u₁ v₂ ≠ 0 := fun h0 ↦ by simp [h0] at hLR
    have hb21 : B_cyc u₂ v₁ ≠ 0 := fun h0 ↦ by simp [h0] at hRL
    have hprod_pos : 0 < (B_cyc u₁ v₂ / (x.step u₁ * x.step v₂)) *
        (B_cyc u₂ v₁ / (x.step u₂ * x.step v₁)) := mul_pos hLR hRL
    have hdiv1 : ((B_cyc u₁ v₁ / (x.step u₁ * x.step v₁)) *
        (B_cyc u₂ v₂ / (x.step u₂ * x.step v₂))) /
        ((B_cyc u₁ v₂ / (x.step u₁ * x.step v₂)) *
        (B_cyc u₂ v₁ / (x.step u₂ * x.step v₁))) = 1 := by
      rcases hno_rect u₁ u₂ v₁ v₂ hb11 hb22 hb12 hb21 with hu | hv
      · rw [hu] at hLR ⊢
        rw [mul_comm (B_cyc u₂ v₂ / _) _, div_self (mul_pos hRL hLR).ne']
      · rw [hv] at hRL ⊢
        exact div_self (mul_pos hLR hRL).ne'
    change Real.log (((B_cyc u₁ v₁ / (x.step u₁ * x.step v₁)) *
        (B_cyc u₂ v₂ / (x.step u₂ * x.step v₂))) /
        ((B_cyc u₁ v₂ / (x.step u₁ * x.step v₂)) *
        (B_cyc u₂ v₁ / (x.step u₂ * x.step v₁)))) - _ = 0
    rw [hdiv1, Real.log_one]; ring
  -- Strictly lower energy: `E_0(h_cyc) = -(2/3) log 2 < -log(3/2) = E_0(h_unif)` since `27/8 < 4`.
  have hlt_energy : permutonEnergy 0 h_cyc < permutonEnergy 0 h_unif := by
    rw [permutonEnergy_zero_blockHeightFun x x B_cyc hBc0 hBc_row hBc_col,
      permutonEnergy_zero_blockHeightFun x x B_unif hBu0 hBu_row hBu_col,
      EReal.coe_lt_coe_iff]
    have hrow_cyc : ∀ u : Fin 3,
        ∑ v : Fin 3, B_cyc u v * Real.log (B_cyc u v / (x.step u * x.step v)) =
          (2 / 9) * Real.log 2 := fun u ↦ by
      rw [Fin.sum_univ_three, hx_step u, hx_step 0, hx_step 1, hx_step 2]
      fin_cases u <;> simp only [B_cyc, Matrix.of_apply, bCyc] <;> norm_num
    have hrow_unif : ∀ u : Fin 3,
        ∑ v : Fin 3, B_unif u v * Real.log (B_unif u v / (x.step u * x.step v)) =
          (1 / 3) * Real.log (3 / 2) := fun u ↦ by
      rw [Fin.sum_univ_three, hx_step u, hx_step 0, hx_step 1, hx_step 2]
      fin_cases u <;> simp only [B_unif, Matrix.of_apply, bUnif] <;> norm_num <;> ring
    simp_rw [hrow_cyc, hrow_unif, Fin.sum_univ_three]
    have hlog_pow : Real.log ((3 / 2 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    linarith
  exact ⟨x, I, h_cyc, h_unif, hnot_conv, hsmooth_cyc, hmem_unif, hlt_energy⟩

end Papers.arxiv_2408_14446
end
