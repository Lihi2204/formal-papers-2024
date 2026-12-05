module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhou Wei, Michel Théra, Jen-Chih Yao,
   "Perturbation Analysis of Error Bounds for Convex Functions on Banach Spaces",
   arXiv:2410.03687 (v1), https://arxiv.org/abs/2410.03687. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_03687/README.md.
-/

public import Papers.arxiv_2410_03687.Defs

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Primal Error-Bound Moduli and Local Perturbation Stability

Primal directional-derivative representations for global and local error bound moduli of proper
lower semicontinuous convex functions on Banach spaces, subdifferential and directional-derivative
lower bounds, and equivalent characterizations of uniform local error-bound stability under local
and rank-one linear perturbations (`arXiv:2410.03687v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_03687.globalErrorModulus_eq`,
  `Papers.arxiv_2410_03687.globalErrorModulus_eq_biInf_dirDeriv`,
  `Papers.arxiv_2410_03687.localErrorModulus_eq`: primal directional-derivative formulas for
  `Er(f)` and `Er(f, x̄)`.
* `Papers.arxiv_2410_03687.neg_norm_le_minSphereDirDeriv_of_mem_subdifferential`,
  `Papers.arxiv_2410_03687.dist_zero_subdifferential_ge`,
  `Papers.arxiv_2410_03687.sublevelZero_eq_singleton_of_minSphereDirDeriv_pos`,
  `Papers.arxiv_2410_03687.localErrorModulus_ge_abs_minSphereDirDeriv`,
  `Papers.arxiv_2410_03687.hasLocalErrorBound_of_minSphereDirDeriv_ne_zero`,
  `Papers.arxiv_2410_03687.const_zero_localErrorModulus_and_minSphereDirDeriv`: subdifferential
  and directional-derivative modulus bounds and strictness witness `f ≡ 0` on `ℝ`.
* `Papers.arxiv_2410_03687.minSphereDirDeriv_ne_zero_tfae`,
  `Papers.arxiv_2410_03687.minSphereDirDeriv_ne_zero_iff_exists_ptb_le_localErrorModulus`,
  `Papers.arxiv_2410_03687.minSphereDirDeriv_ne_zero_iff_linearPerturb_le_localErrorModulus`,
  `Papers.arxiv_2410_03687.minSphereDirDeriv_ne_zero_iff_exists_pos_iInf_ptb`,
  `Papers.arxiv_2410_03687.minSphereDirDeriv_eq_zero_iff_forall_iInf_ptb_eq_zero`,
  `Papers.arxiv_2410_03687.nonvacuity_local_stability`: local perturbation stability equivalences,
  infimum characterizations, and concrete joint non-vacuity witness.

## Source correspondence

Read against `Perturbation_Version1-1.tex` (`arXiv:2410.03687v1`):
* Primal modulus formulas (lines 541–600):
  `globalErrorModulus_eq`, `globalErrorModulus_eq_biInf_dirDeriv`, `localErrorModulus_eq`.
* Modulus lower bounds and remark (lines 604–647):
  `sublevelZero_eq_singleton_of_minSphereDirDeriv_pos`, `dist_zero_subdifferential_ge`,
  `neg_norm_le_minSphereDirDeriv_of_mem_subdifferential`,
  `localErrorModulus_ge_abs_minSphereDirDeriv`, `hasLocalErrorBound_of_minSphereDirDeriv_ne_zero`,
  `const_zero_localErrorModulus_and_minSphereDirDeriv`.
* Local error-bound stability (lines 666–746, `\label{3.10}`–`\label{3.12}`):
  `minSphereDirDeriv_ne_zero_tfae`,
  `minSphereDirDeriv_ne_zero_iff_exists_ptb_le_localErrorModulus`,
  `minSphereDirDeriv_ne_zero_iff_linearPerturb_le_localErrorModulus`.
* Corollary 3.2 (lines 752–765):
  `minSphereDirDeriv_ne_zero_iff_exists_pos_iInf_ptb`,
  `minSphereDirDeriv_eq_zero_iff_forall_iInf_ptb_eq_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_03687

open Filter Set Topology Metric VariationalAnalysis
open scoped ENNReal NNReal

/-! ### Private variational and `EReal` helpers -/

private lemma ofReal_le_toENNReal {r : ℝ} {x : EReal} (h : (r : EReal) ≤ x) :
    ENNReal.ofReal r ≤ x.toENNReal := by
  simpa [EReal.toENNReal_of_ne_top (EReal.coe_ne_top r)] using EReal.toENNReal_le_toENNReal h

private lemma toENNReal_le_ofReal {x : EReal} {r : ℝ} (h : x ≤ (r : EReal)) :
    x.toENNReal ≤ ENNReal.ofReal r := by
  simpa [EReal.toENNReal_of_ne_top (EReal.coe_ne_top r)] using EReal.toENNReal_le_toENNReal h

private lemma ofReal_le_ereal_abs_of_le_neg {a : ℝ} {γ : EReal} (h : γ ≤ ((-a : ℝ) : EReal)) :
    ENNReal.ofReal a ≤ γ.abs := by
  cases γ with
  | bot => simp
  | top => exact absurd h (not_le_of_gt (EReal.coe_lt_top _))
  | coe r => exact EReal.abs_def r ▸
      ENNReal.ofReal_le_ofReal (by linarith [EReal.coe_le_coe_iff.mp h, neg_le_abs r])

private lemma ofReal_le_ereal_abs_of_le {a : ℝ} {γ : EReal} (h : (a : EReal) ≤ γ) :
    ENNReal.ofReal a ≤ γ.abs := by
  cases γ with
  | bot => exact absurd h (not_le_of_gt (EReal.bot_lt_coe _))
  | top => simp
  | coe r => exact EReal.abs_def r ▸
      ENNReal.ofReal_le_ofReal ((EReal.coe_le_coe_iff.mp h).trans (le_abs_self r))

private lemma ofReal_lt_ereal_abs_iff {a : ℝ} (ha : 0 < a) {γ : EReal} :
    ENNReal.ofReal a < γ.abs ↔ γ < ((-a : ℝ) : EReal) ∨ (a : EReal) < γ := by
  cases γ with
  | bot => exact ⟨fun _ ↦ .inl (EReal.bot_lt_coe _), fun _ ↦ by simp⟩
  | top => exact ⟨fun _ ↦ .inr (EReal.coe_lt_top _), fun _ ↦ by simp⟩
  | coe r =>
      rw [EReal.abs_def, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hr_pos : 0 < |r| := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le h)
        exact (lt_abs.mp ((ENNReal.ofReal_lt_ofReal_iff hr_pos).mp h)).elim .inr
          (fun hr ↦ .inl (by linarith))
      · have habs : a < |r| := h.elim (fun hr ↦ lt_abs.mpr (.inr (by linarith)))
          (fun hr ↦ lt_abs.mpr (.inl hr))
        exact (ENNReal.ofReal_lt_ofReal_iff (ha.trans habs)).mpr habs

private lemma ereal_abs_pos_of_ne_zero {γ : EReal} (hne : γ ≠ 0) : 0 < γ.abs := by
  cases γ with
  | bot | top => simp
  | coe r => exact EReal.abs_def r ▸
      ENNReal.ofReal_pos.mpr (abs_pos.mpr fun hr0 ↦ hne (by simp [hr0]))

private lemma iInf_add_coe_local {ι : Type*} (g : ι → EReal) (c : ℝ) :
    (⨅ i, (g i + (c : EReal))) = (⨅ i, g i) + (c : EReal) := by
  refine le_antisymm ?_ (le_iInf fun i ↦ add_le_add_left (iInf_le g i) (c : EReal))
  rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c)) (.inl (EReal.coe_ne_top c))]
  exact le_iInf fun i ↦ (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c))
    (.inl (EReal.coe_ne_top c))).mpr (iInf_le (fun j ↦ g j + (c : EReal)) i)

private lemma posPart_ne_top_and_toReal {X : Type*} {f : X → EReal} {z : X}
    (hnonneg : 0 ≤ f z) (htop : f z ≠ ⊤) :
    posPart f z ≠ ⊤ ∧ (posPart f z).toReal = (f z).toReal :=
  ⟨by rwa [posPart_apply, ne_eq, EReal.toENNReal_eq_top_iff],
    by rw [posPart_eq_ofReal_toReal htop, ENNReal.toReal_ofReal (EReal.toReal_nonneg hnonneg)]⟩

private lemma secant_ge_of_ekeland_step {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EReal} (hbot : ∀ w, f w ≠ ⊥) {y h : X} (hy_top : f y ≠ ⊤) (hh : ‖h‖ = 1)
    (σ : ℝ) {t : ℝ} (ht : 0 < t) (hnonneg : 0 ≤ f (y + t • h))
    (hstep : y + t • h ≠ y → posPart f (y + t • h) ≠ ⊤ →
      (f y).toReal < (posPart f (y + t • h)).toReal + σ * dist (y + t • h) y) :
    ((-σ : ℝ) : EReal) ≤ (f (y + t • h) - f y) / (t : EReal) := by
  have hfy_eq : f y = ((f y).toReal : EReal) := (EReal.coe_toReal hy_top (hbot y)).symm
  by_cases hfw_top : f (y + t • h) = ⊤
  · rw [hfw_top, hfy_eq, EReal.top_sub_coe,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t)]; exact le_top
  · obtain ⟨hpw_top, hpw_toReal⟩ := posPart_ne_top_and_toReal hnonneg hfw_top
    have hdist : dist (y + t • h) y = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hh, mul_one, Real.norm_of_nonneg ht.le]
    have hek := hstep (dist_ne_zero.mp (hdist.trans_ne ht.ne')) hpw_top
    rw [hpw_toReal, hdist] at hek
    rw [(EReal.coe_toReal hfw_top (hbot _)).symm, hfy_eq, ← EReal.coe_sub, ← EReal.coe_div,
      EReal.coe_le_coe_iff, le_div_iff₀ ht]; linarith

private lemma ekeland_ennreal {X : Type*} [MetricSpace X] [CompleteSpace X] {F : X → ℝ≥0∞}
    (hF : LowerSemicontinuous F) {σ : ℝ} (hσ : 0 < σ) {x₀ : X} (hx₀ : F x₀ ≠ ⊤) :
    ∃ y : X, F y ≠ ⊤ ∧ (F y).toReal + σ * dist y x₀ ≤ (F x₀).toReal ∧
      ∀ z : X, z ≠ y → F z ≠ ⊤ → (F y).toReal < (F z).toReal + σ * dist z y := by
  set M : ℝ≥0∞ := F x₀ + 1
  have hM_top : M ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hx₀, ENNReal.one_ne_top⟩
  have hx₀_lt_M : F x₀ < M := ENNReal.lt_add_right hx₀ one_ne_zero
  let φ : X → ℝ := fun z ↦ (min (F z) M).toReal
  have hmin_top : ∀ z : X, min (F z) M ≠ ⊤ := fun z ↦ ne_top_of_le_ne_top hM_top (min_le_right _ _)
  have hφ_lsc : LowerSemicontinuous φ := lowerSemicontinuous_iff_isClosed_preimage.mpr fun c ↦ by
    by_cases hc0 : 0 ≤ c
    · convert (((lowerSemicontinuous_iff_isClosed_preimage.mp hF) (ENNReal.ofReal c)).union
        (isClosed_const (p := M ≤ ENNReal.ofReal c))) using 1
      ext z; simp [φ, ← ENNReal.le_ofReal_iff_toReal_le (hmin_top z) hc0, min_le_iff]
    · convert isClosed_empty using 1; ext z
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le, φ]
      exact lt_of_lt_of_le (not_le.mp hc0) ENNReal.toReal_nonneg
  have hφ_bdd : BddBelow (range φ) := ⟨0, by rintro _ ⟨z, rfl⟩; exact ENNReal.toReal_nonneg⟩
  obtain ⟨y, hy_le, hy_min⟩ := hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hσ x₀
  have hφ_x₀ : φ x₀ = (F x₀).toReal := by simp [φ, min_eq_left hx₀_lt_M.le]
  have hx₀_toReal_lt := (ENNReal.toReal_lt_toReal hx₀ hM_top).mpr hx₀_lt_M
  have hy_lt_M : F y < M := by
    by_contra hMF; push Not at hMF
    have hφ_y : φ y = M.toReal := by simp [φ, min_eq_right hMF]
    linarith [mul_nonneg hσ.le (dist_nonneg (x := y) (y := x₀))]
  have hφ_y : φ y = (F y).toReal := by simp [φ, min_eq_left hy_lt_M.le]
  refine ⟨y, ne_top_of_lt hy_lt_M, by linarith, fun z hzy hz_top ↦ ?_⟩
  rcases le_or_gt (F z) M with hzM | hMz
  · have hφ_z : φ z = (F z).toReal := by simp [φ, min_eq_left hzM]
    linarith [hy_min z hzy]
  · linarith [(ENNReal.toReal_lt_toReal hM_top hz_top).mpr hMz,
      mul_nonneg hσ.le (dist_nonneg (x := z) (y := y)),
      mul_nonneg hσ.le (dist_nonneg (x := y) (y := x₀))]

private lemma minSphereDirDeriv_eq_bot_of_apply_eq_top {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → EReal} (hbot : ∀ z, f z ≠ ⊥)
    (hne : (sublevelZero f).Nonempty) {x : X} (htop : f x = ⊤) :
    minSphereDirDeriv f x = ⊥ := by
  obtain ⟨u, hu⟩ := hne
  have hu_top : f u ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top 0) (mem_sublevelZero_iff.mp hu)
  have hu_ne : u ≠ x := fun heq ↦ hu_top (heq ▸ htop)
  have hnorm_pos : 0 < ‖u - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne)
  have hle := minSphereDirDeriv_le_secant_norm f x hu_ne
  rw [(EReal.coe_toReal hu_top (hbot u)).symm, htop, EReal.sub_top,
    EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hnorm_pos) (EReal.coe_ne_top _)] at hle
  exact le_bot_iff.mp hle

private lemma posPart_div_infEDist_le_dirDeriv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → EReal} (hf : InGamma0 f) (hne : (sublevelZero f).Nonempty)
    {x : X} (hx : 0 < f x) :
    posPart f x / Metric.infEDist x (sublevelZero f) ≤ (-minSphereDirDeriv f x).toENNReal := by
  by_cases htop : f x = ⊤
  · rw [minSphereDirDeriv_eq_bot_of_apply_eq_top hf.ne_bot hne htop, EReal.neg_bot,
      EReal.toENNReal_top]; exact le_top
  rw [Metric.infEDist, ← iInf_subtype'', div_eq_mul_inv, ENNReal.inv_iInf, ENNReal.mul_iSup]
  refine iSup_le fun ⟨u, hu⟩ ↦ ?_
  have hu_le0 : f u ≤ 0 := mem_sublevelZero_iff.mp hu
  have hu_ne : u ≠ x := fun heq ↦ not_le_of_gt hx (heq ▸ hu_le0)
  have hnorm_pos : 0 < ‖u - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne)
  have hnorm_eq : ‖u - x‖ = dist x u := by rw [dist_comm, dist_eq_norm]
  set rx : ℝ := (f x).toReal
  have hnum : f u - f x ≤ ((-rx : ℝ) : EReal) := by
    rw [(EReal.coe_toReal htop (hf.ne_bot x)).symm]
    exact (EReal.sub_le_sub hu_le0 le_rfl).trans_eq
      (by rw [← EReal.coe_zero, ← EReal.coe_sub, zero_sub])
  have hdiv : minSphereDirDeriv f x ≤ ((-(rx / dist x u) : ℝ) : EReal) :=
    (minSphereDirDeriv_le_secant_norm f x hu_ne).trans
      ((EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hnorm_pos.le) hnum).trans_eq
        (by rw [hnorm_eq, ← EReal.coe_div, neg_div]))
  rw [← div_eq_mul_inv, posPart_eq_ofReal_toReal htop, edist_dist,
    ← ENNReal.ofReal_div_of_pos (hnorm_eq ▸ hnorm_pos)]
  exact ofReal_le_toENNReal (by rwa [← EReal.neg_le_neg_iff, neg_neg, ← EReal.coe_neg])

private lemma exists_ekeland_dirDeriv_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {f : X → EReal} (hf : InGamma0 f) (hne : (sublevelZero f).Nonempty)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {x₀ : X} (hx₀ : 0 < f x₀)
    (hlt : posPart f x₀ / Metric.infEDist x₀ (sublevelZero f) < ENNReal.ofReal τ₀) :
    ∃ y₀ : X, dist y₀ x₀ < Metric.infDist x₀ (sublevelZero f) ∧ 0 < f y₀ ∧ f y₀ ≠ ⊤ ∧
      (-minSphereDirDeriv f y₀).toENNReal ≤ ENNReal.ofReal τ₀ := by
  let d₀ : ℝ := Metric.infDist x₀ (sublevelZero f)
  have hd_pos : 0 < d₀ := ((isClosed_sublevelZero hf.lowerSemicontinuous).notMem_iff_infDist_pos
    hne).mp (notMem_sublevelZero_iff.mpr hx₀)
  have hd_eq : Metric.infEDist x₀ (sublevelZero f) = ENNReal.ofReal d₀ := by
    dsimp [d₀]; rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hne)]
  rw [hd_eq, ENNReal.div_lt_iff (.inl (ENNReal.ofReal_pos.mpr hd_pos).ne')
    (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hτ₀.le] at hlt
  have hpos_top : posPart f x₀ ≠ ⊤ := ne_top_of_lt hlt
  have hx₀_real_lt : (posPart f x₀).toReal < τ₀ * d₀ := by
    simpa [ENNReal.toReal_ofReal (mul_nonneg hτ₀.le hd_pos.le)] using
      (ENNReal.toReal_lt_toReal hpos_top ENNReal.ofReal_ne_top).mpr hlt
  obtain ⟨y₀, hy₀_pos_top, hy₀_le, hy₀_min⟩ :=
    ekeland_ennreal (lowerSemicontinuous_posPart hf.lowerSemicontinuous) hτ₀ hpos_top
  have hy₀_f_top : f y₀ ≠ ⊤ := by
    rwa [posPart_apply, ne_eq, EReal.toENNReal_eq_top_iff] at hy₀_pos_top
  have hy₀_dist : dist y₀ x₀ < d₀ :=
    lt_of_mul_lt_mul_left (by linarith [ENNReal.toReal_nonneg (a := posPart f y₀)]) hτ₀.le
  have hy₀_pos : 0 < f y₀ := notMem_sublevelZero_iff.mp fun hy_mem ↦
    not_lt_of_ge (dist_comm x₀ y₀ ▸ Metric.infDist_le_dist_of_mem hy_mem) hy₀_dist
  obtain ⟨_, hy₀_toReal_eq⟩ := posPart_ne_top_and_toReal hy₀_pos.le hy₀_f_top
  refine ⟨y₀, hy₀_dist, hy₀_pos, hy₀_f_top, ?_⟩
  have hmin_ge : ((-τ₀ : ℝ) : EReal) ≤ minSphereDirDeriv f y₀ := by
    rw [minSphereDirDeriv_def]; refine le_iInf fun ⟨h, hh⟩ ↦ ?_
    have hh_norm : ‖h‖ = 1 := by simpa using hh
    have hopen := (lowerSemicontinuous_iff_isOpen_preimage.mp hf.lowerSemicontinuous) 0
    have hev_pos : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (0 : EReal) < f (y₀ + t • h) :=
      (hopen.preimage (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds
        (by simpa using hy₀_pos)
    refine ge_of_tendsto (tendsto_secant_erealDirDeriv hf.ne_bot hf.convex_epigraph hy₀_f_top h) ?_
    rw [eventually_nhdsWithin_iff]; filter_upwards [hev_pos] with t ht_fpos ht_pos
    exact secant_ge_of_ekeland_step hf.ne_bot hy₀_f_top hh_norm τ₀ ht_pos ht_fpos.le
      fun hne_y hp_top ↦ hy₀_toReal_eq ▸ hy₀_min (y₀ + t • h) hne_y hp_top
  exact toENNReal_le_ofReal (by rwa [← EReal.neg_le_neg_iff, neg_neg, ← EReal.coe_neg])

/-! ### Primal formulas for global and local error bound moduli -/

section PrimalModulusFormulas

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Primal directional-derivative representation of the global error bound modulus on a Banach
space: for any `f ∈ Γ₀(X)` with nonempty zero sublevel set `S_f`,
`Er(f) = ⨅_{f(x) > 0} (-inf_{‖h‖ = 1} d^+ f(x, h))`. -/
theorem globalErrorModulus_eq {f : X → EReal} (hf : InGamma0 f)
    (hne : (sublevelZero f).Nonempty) :
    globalErrorModulus f = ⨅ x : {x : X // 0 < f x}, (-minSphereDirDeriv f x.1).toENNReal := by
  refine le_antisymm (by rw [globalErrorModulus_def]; exact iInf_mono fun x ↦
    posPart_div_infEDist_le_dirDeriv hf hne x.2) ?_
  by_contra hnot; push Not at hnot
  obtain ⟨τ₀, _, hlt_lhs, hlt_rhs⟩ := ENNReal.lt_iff_exists_real_btwn.mp hnot
  have hτ₀_pos : 0 < τ₀ := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hlt_lhs)
  rw [globalErrorModulus_def, iInf_lt_iff] at hlt_lhs; obtain ⟨⟨x₀, hx₀_pos⟩, hx₀_lt⟩ := hlt_lhs
  obtain ⟨y₀, _, hy₀_pos, _, hy₀_dir⟩ := exists_ekeland_dirDeriv_le hf hne hτ₀_pos hx₀_pos hx₀_lt
  exact not_lt_of_ge ((iInf_le (fun x : {x : X // 0 < f x} ↦
    (-minSphereDirDeriv f x.1).toENNReal) ⟨y₀, hy₀_pos⟩).trans hy₀_dir) hlt_rhs

/-- Bounded-infimum form of `globalErrorModulus_eq` over `{x : X | 0 < f x}`. -/
theorem globalErrorModulus_eq_biInf_dirDeriv {f : X → EReal} (hf : InGamma0 f)
    (hne : (sublevelZero f).Nonempty) :
    globalErrorModulus f =
      ⨅ (x : X) (_ : 0 < f x), (-minSphereDirDeriv f x).toENNReal := by
  rw [globalErrorModulus_eq hf hne, iInf_subtype]

/-- Primal directional-derivative representation of the local error bound modulus on a Banach
space: for any `f ∈ Γ₀(X)` and boundary point `x̄ ∈ frontier S_f`,
`Er(f, x̄) = liminf_{x → x̄, f(x) > 0} (-inf_{‖h‖ = 1} d^+ f(x, h))`. -/
theorem localErrorModulus_eq {f : X → EReal} (hf : InGamma0 f) {xBar : X}
    (hxBar : xBar ∈ frontier (sublevelZero f)) :
    localErrorModulus f xBar =
      Filter.liminf (fun x : X ↦ (-minSphereDirDeriv f x).toENNReal)
        (𝓝[{x : X | 0 < f x}] xBar) := by
  have hxBar_mem : xBar ∈ sublevelZero f :=
    ((isClosed_sublevelZero hf.lowerSemicontinuous).frontier_eq ▸ hxBar).1
  have hne : (sublevelZero f).Nonempty := ⟨xBar, hxBar_mem⟩
  refine le_antisymm (by
    rw [localErrorModulus_def]; refine Filter.liminf_le_liminf ?_; rw [eventually_nhdsWithin_iff]
    exact Filter.Eventually.of_forall fun x hx ↦ posPart_div_infEDist_le_dirDeriv hf hne hx) ?_
  by_contra hnot; push Not at hnot
  obtain ⟨τ₀, _, hlt_lhs, hlt_rhs⟩ := ENNReal.lt_iff_exists_real_btwn.mp hnot
  have hτ₀_pos : 0 < τ₀ := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hlt_lhs)
  have hev_rhs := Filter.eventually_lt_of_lt_liminf hlt_rhs (by isBoundedDefault)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hev_rhs
  obtain ⟨r, hr_pos, hball_rhs⟩ := hev_rhs
  have hfreq : ∃ᶠ x : X in 𝓝[{x : X | 0 < f x}] xBar,
      posPart f x / Metric.infEDist x (sublevelZero f) < ENNReal.ofReal τ₀ := by
    by_contra hnot_freq; rw [Filter.not_frequently] at hnot_freq
    refine not_lt_of_ge ?_ hlt_lhs; rw [localErrorModulus_def]
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hnot_freq] with x hx using not_lt.mp hx
  have hball_half : Metric.ball xBar (r / 2) ∈ 𝓝[{x : X | 0 < f x}] xBar :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds xBar (half_pos hr_pos))
  obtain ⟨x₀, hx₀_lt, hx₀_ball, hx₀_pos⟩ :=
    (hfreq.and_eventually (Filter.inter_mem hball_half self_mem_nhdsWithin)).exists
  obtain ⟨y₀, hy₀_dist, hy₀_pos, _, hy₀_dir⟩ :=
    exists_ekeland_dirDeriv_le hf hne hτ₀_pos hx₀_pos hx₀_lt
  have hd_le : Metric.infDist x₀ (sublevelZero f) ≤ dist x₀ xBar :=
    Metric.infDist_le_dist_of_mem hxBar_mem
  have hy₀_ball : y₀ ∈ Metric.ball xBar r := by
    rw [Metric.mem_ball] at hx₀_ball ⊢
    linarith [dist_triangle y₀ x₀ xBar, (hy₀_dist.trans_le hd_le).trans hx₀_ball]
  exact not_lt_of_ge hy₀_dir (hball_rhs y₀ hy₀_ball hy₀_pos)

end PrimalModulusFormulas

/-! ### Subdifferential distance inequality and directional-derivative modulus lower bound -/

section SubdifferentialAndModulusLowerBound

/-- Every subgradient `x* ∈ ∂f(x̄)` bounds the unit-sphere directional-derivative infimum from
below by `-‖x*‖`. -/
theorem neg_norm_le_minSphereDirDeriv_of_mem_subdifferential {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] {f : X → EReal} {xBar : X}
    {xStar : StrongDual ℝ X}
    (hxStar : xStar ∈ TauCeti.subdifferential (topDualPairing ℝ X).flip f xBar) :
    ((-‖xStar‖ : ℝ) : EReal) ≤ minSphereDirDeriv f xBar := by
  rw [TauCeti.mem_subdifferential_iff] at hxStar; rcases hxStar with ⟨hx_bot, hx_top, hsub⟩
  have hr₀ : f xBar = ((f xBar).toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
  rw [minSphereDirDeriv_def]; refine le_iInf fun ⟨h, hh⟩ ↦ ?_
  have hh_norm : ‖h‖ = 1 := by simpa using hh
  refine (EReal.coe_le_coe_iff.mpr (neg_le_of_abs_le
    (by simpa [Real.norm_eq_abs, hh_norm] using xStar.le_opNorm h))).trans ?_
  rw [erealDirDeriv_def]; refine le_iInf fun ⟨t, ht⟩ ↦ ?_
  have hstep := hsub (xBar + t • h)
  have hpair : (topDualPairing ℝ X).flip ((xBar + t • h) - xBar) xStar = t * xStar h := by
    simp [add_sub_cancel_left]
  dsimp only
  by_cases hft_top : f (xBar + t • h) = ⊤
  · rw [hft_top, hr₀, EReal.top_sub_coe,
      EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t)]; exact le_top
  · have hft_bot : f (xBar + t • h) ≠ ⊥ := fun hb ↦
      not_le_of_gt (EReal.bot_lt_coe _) (by rwa [hb, hr₀, hpair, ← EReal.coe_add] at hstep)
    have hrt : f (xBar + t • h) = ((f (xBar + t • h)).toReal : EReal) :=
      (EReal.coe_toReal hft_top hft_bot).symm
    rw [hpair, hr₀, hrt, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
    rw [hrt, hr₀, ← EReal.coe_sub, ← EReal.coe_div, EReal.coe_le_coe_iff, le_div_iff₀ ht]; linarith

/-- The distance `d(0, ∂f(x̄))` from `0` to the convex subdifferential bounds
`(-inf_{‖h‖ = 1} d^+ f(x̄, h))` from above in `ℝ≥0∞`. -/
theorem dist_zero_subdifferential_ge {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → EReal) (xBar : X) :
    (-minSphereDirDeriv f xBar).toENNReal ≤
      Metric.infEDist 0 (TauCeti.subdifferential (topDualPairing ℝ X).flip f xBar) := by
  rw [Metric.infEDist]; refine le_iInf₂ fun xStar hxStar ↦ ?_
  have hle := neg_norm_le_minSphereDirDeriv_of_mem_subdifferential hxStar
  rw [edist_dist, dist_zero_left]
  exact toENNReal_le_ofReal (by rwa [← EReal.neg_le_neg_iff, neg_neg, ← EReal.coe_neg])

/-- When `f(x̄) = 0` and `inf_{‖h‖ = 1} d^+ f(x̄, h) > 0`, `x̄` is the unique element of the zero
lower level set `S_f`. -/
theorem sublevelZero_eq_singleton_of_minSphereDirDeriv_pos {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → EReal} {xBar : X} (hx0 : f xBar = 0)
    (hpos : 0 < minSphereDirDeriv f xBar) :
    sublevelZero f = {xBar} := by
  ext x; simp only [mem_sublevelZero_iff, mem_singleton_iff]
  refine ⟨fun hx_le ↦ ?_, fun hxe ↦ by simp [hxe, hx0]⟩
  by_contra hx_ne
  have hnorm_pos : 0 < ‖x - xBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
  have hsec := minSphereDirDeriv_le_secant_norm f xBar hx_ne; rw [hx0, sub_zero] at hsec
  have hdiv_np : f x / (‖x - xBar‖ : EReal) ≤ 0 := by
    simpa [EReal.zero_div] using
      EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hnorm_pos.le) hx_le
  exact not_le_of_gt (hpos.trans_le hsec) hdiv_np

private lemma abs_le_of_forall_pos_lt_le_ennreal {γ : EReal} {B : ℝ≥0∞} (hpos : 0 < γ)
    (hbound : ∀ M : ℝ, 0 < M → (M : EReal) < γ → ENNReal.ofReal M ≤ B) :
    γ.abs ≤ B := by
  by_contra hlt; push Not at hlt
  obtain ⟨M, _, hB_lt, hM_abs⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have hM_pos : 0 < M := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hB_lt)
  rcases (ofReal_lt_ereal_abs_iff hM_pos).mp hM_abs with hγ_neg | hM_lt
  · exact not_lt_of_ge hpos.le (hγ_neg.trans (EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr hM_pos)))
  · exact not_lt_of_ge (hbound M hM_pos hM_lt) hB_lt

private lemma ofReal_le_localErrorModulus_of_apply_lt_neg {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {g : X → EReal} (hg : InGamma0 g) {xBar u₀ : X}
    (hx_sub : xBar ∈ sublevelZero g) {a B : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hgu : g u₀ < ((-a : ℝ) : EReal)) (hdist : ‖u₀ - xBar‖ < a / B) :
    ENNReal.ofReal B ≤ localErrorModulus g xBar := by
  have hu_lt0 : g u₀ < 0 := hgu.trans (EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr ha))
  have hu_top : g u₀ ≠ ⊤ := ne_top_of_lt hgu
  have hu_sub : u₀ ∈ sublevelZero g := mem_sublevelZero_iff.mpr hu_lt0.le
  set ru : ℝ := (g u₀).toReal
  have hru_eq : g u₀ = (ru : EReal) := (EReal.coe_toReal hu_top (hg.ne_bot u₀)).symm
  have hru_lt : ru < -a := EReal.coe_lt_coe_iff.mp (hru_eq ▸ hgu)
  by_cases hx_front : xBar ∈ frontier (sublevelZero g)
  · rw [localErrorModulus_eq hg hx_front]; refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds xBar (sub_pos.mpr hdist)] with x hx_ball hx_pos
    have hgx_pos : 0 < g x := hx_pos
    by_cases hgx_top : g x = ⊤
    · rw [minSphereDirDeriv_eq_bot_of_apply_eq_top hg.ne_bot ⟨u₀, hu_sub⟩ hgx_top,
        EReal.neg_bot, EReal.toENNReal_top]; exact le_top
    have hu_ne : u₀ ≠ x := fun heq ↦ not_lt_of_ge (heq ▸ hu_lt0.le) hgx_pos
    have hu_x_pos : 0 < ‖u₀ - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne)
    have hu_x_lt : ‖u₀ - x‖ < a / B := by
      have htri : ‖u₀ - x‖ ≤ ‖u₀ - xBar‖ + ‖xBar - x‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (u₀ - xBar) (xBar - x)
      rw [norm_sub_rev xBar x] at htri; linarith [Metric.mem_ball.mp hx_ball, dist_eq_norm x xBar]
    have hsec := minSphereDirDeriv_le_secant_norm g x hu_ne
    rw [hru_eq, (EReal.coe_toReal hgx_top (hg.ne_bot x)).symm, ← EReal.coe_sub,
      ← EReal.coe_div] at hsec
    have hquot_le : (ru - (g x).toReal) / ‖u₀ - x‖ ≤ -B := (div_le_iff₀ hu_x_pos).mpr
      (by linarith [(lt_div_iff₀ hB).mp hu_x_lt, EReal.toReal_pos hgx_pos hgx_top])
    have hdir_le := hsec.trans (EReal.coe_le_coe_iff.mpr hquot_le)
    exact ofReal_le_toENNReal (by rwa [← EReal.neg_le_neg_iff, neg_neg, ← EReal.coe_neg])
  · have hx_int : xBar ∈ interior (sublevelZero g) := by
      rw [(isClosed_sublevelZero hg.lowerSemicontinuous).frontier_eq, Set.mem_sdiff] at hx_front
      push Not at hx_front; exact hx_front hx_sub
    have hbot_flt : 𝓝[{x : X | 0 < g x}] xBar = ⊥ := Filter.empty_mem_iff_bot.mp
      (mem_nhdsWithin.mpr ⟨interior (sublevelZero g), isOpen_interior, hx_int,
        fun _ ⟨hx_i, hx_p⟩ ↦ not_le_of_gt hx_p (mem_sublevelZero_iff.mp (interior_subset hx_i))⟩)
    rw [localErrorModulus_def, hbot_flt, Filter.liminf_bot]; exact le_top

/-- Directional-derivative lower bound for the local error bound modulus on a Banach space: for
`f ∈ Γ₀(X)` and `x̄ ∈ X` with `f(x̄) = 0` and `inf_{‖h‖ = 1} d^+ f(x̄, h) ≠ 0`,
`|inf_{‖h‖ = 1} d^+ f(x̄, h)| ≤ Er(f, x̄)`. -/
theorem localErrorModulus_ge_abs_minSphereDirDeriv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {f : X → EReal} (hf : InGamma0 f) {xBar : X}
    (hx0 : f xBar = 0) (hne : minSphereDirDeriv f xBar ≠ 0) :
    (minSphereDirDeriv f xBar).abs ≤ localErrorModulus f xBar := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [← EReal.abs_neg]
    refine abs_le_of_forall_pos_lt_le_ennreal
      (by rwa [← neg_zero, EReal.neg_lt_neg_iff]) fun B hB hB_lt ↦ ?_
    obtain ⟨M, hBM, hM_lt⟩ : ∃ M : ℝ, B < M ∧ (M : EReal) < -minSphereDirDeriv f xBar := by
      cases hγ : -minSphereDirDeriv f xBar with
      | bot => rw [hγ] at hB_lt; exact absurd hB_lt (not_lt_of_ge bot_le)
      | top => exact ⟨B + 1, by linarith, EReal.coe_lt_top _⟩
      | coe r =>
          have hBr := EReal.coe_lt_coe_iff.mp (hγ ▸ hB_lt)
          exact ⟨(B + r) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    have hγ_lt : minSphereDirDeriv f xBar < ((-M : ℝ) : EReal) := by
      rwa [EReal.coe_neg, ← EReal.neg_lt_neg_iff, neg_neg]
    rw [minSphereDirDeriv_def, iInf_lt_iff] at hγ_lt; obtain ⟨⟨h₀, hh₀⟩, hh₀_lt⟩ := hγ_lt
    have hh₀_norm : ‖h₀‖ = 1 := by simpa using hh₀
    rw [erealDirDeriv_def, iInf_lt_iff] at hh₀_lt; obtain ⟨⟨t₀, ht₀⟩, ht₀_lt⟩ := hh₀_lt
    set u₀ : X := xBar + t₀ • h₀
    dsimp only at ht₀_lt; rw [hx0, sub_zero] at ht₀_lt
    have hu₀_top : f u₀ ≠ ⊤ := fun htop ↦ not_top_lt (by
      rwa [htop, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr ht₀) (EReal.coe_ne_top t₀)]
        at ht₀_lt)
    have hfu₀_eq : f u₀ = ((f u₀).toReal : EReal) := (EReal.coe_toReal hu₀_top (hf.ne_bot u₀)).symm
    rw [hfu₀_eq, ← EReal.coe_div, EReal.coe_lt_coe_iff, div_lt_iff₀ ht₀] at ht₀_lt
    have hfu₀_lt : f u₀ < ((-(M * t₀) : ℝ) : EReal) :=
      hfu₀_eq ▸ EReal.coe_lt_coe_iff.mpr (by linarith)
    have hu₀_dist : ‖u₀ - xBar‖ < (M * t₀) / B := by
      simpa [u₀, add_sub_cancel_left, norm_smul, hh₀_norm, Real.norm_of_nonneg ht₀.le] using
        (lt_div_iff₀ hB).mpr (by nlinarith : t₀ * B < M * t₀)
    exact ofReal_le_localErrorModulus_of_apply_lt_neg hf (by simp [hx0])
      (mul_pos (hB.trans hBM) ht₀) hB hfu₀_lt hu₀_dist
  · refine abs_le_of_forall_pos_lt_le_ennreal hgt fun M hM hM_lt ↦ ?_
    have hsub_eq := sublevelZero_eq_singleton_of_minSphereDirDeriv_pos hx0 hgt
    rw [localErrorModulus_def]; refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    rw [eventually_nhdsWithin_iff]; refine Filter.Eventually.of_forall fun x hx_pos ↦ ?_
    have hfx_pos : 0 < f x := hx_pos
    have hx_ne : x ≠ xBar := fun heq ↦ hfx_pos.ne' (heq ▸ hx0)
    have hnorm_pos : 0 < ‖x - xBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
    rw [hsub_eq, Metric.infEDist_singleton, edist_dist, dist_eq_norm]
    by_cases hfx_top : f x = ⊤
    · rw [posPart_apply, hfx_top, EReal.toENNReal_top,
        ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]; exact le_top
    · have hsec := hM_lt.le.trans (minSphereDirDeriv_le_secant_norm f xBar hx_ne)
      rw [hx0, sub_zero, (EReal.coe_toReal hfx_top (hf.ne_bot x)).symm, ← EReal.coe_div,
        EReal.coe_le_coe_iff, le_div_iff₀ hnorm_pos] at hsec
      rw [posPart_eq_ofReal_toReal hfx_top,
        ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hnorm_pos).ne')
          (.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hM.le]
      exact ENNReal.ofReal_le_ofReal hsec

/-- Whenever `f ∈ Γ₀(X)`, `f(x̄) = 0`, and `inf_{‖h‖ = 1} d^+ f(x̄, h) ≠ 0`, `f` admits a local
error bound at `x̄`. -/
theorem hasLocalErrorBound_of_minSphereDirDeriv_ne_zero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {f : X → EReal} (hf : InGamma0 f) {xBar : X}
    (hx0 : f xBar = 0) (hne : minSphereDirDeriv f xBar ≠ 0) :
    HasLocalErrorBound f xBar := by
  rw [hasLocalErrorBound_iff_pos_localErrorModulus (subset_closure (by simp [hx0]))]
  exact lt_of_lt_of_le (ereal_abs_pos_of_ne_zero hne)
    (localErrorModulus_ge_abs_minSphereDirDeriv hf hx0 hne)

/-- Strict-inequality witness for the directional-derivative lower bound: on `X = ℝ`, the zero
function `f ≡ 0` belongs to `Γ₀(ℝ)` and satisfies `Er(f, x̄) = ⊤` while
`inf_{‖h‖ = 1} d^+ f(x̄, h) = 0`, so `|inf_{‖h‖ = 1} d^+ f(x̄, h)| < Er(f, x̄)`. -/
theorem const_zero_localErrorModulus_and_minSphereDirDeriv (xBar : ℝ) :
    InGamma0 (fun _ : ℝ ↦ (0 : EReal)) ∧
      localErrorModulus (fun _ : ℝ ↦ (0 : EReal)) xBar = ⊤ ∧
      minSphereDirDeriv (fun _ : ℝ ↦ (0 : EReal)) xBar = 0 ∧
      (minSphereDirDeriv (fun _ : ℝ ↦ (0 : EReal)) xBar).abs <
        localErrorModulus (fun _ : ℝ ↦ (0 : EReal)) xBar := by
  have hgamma : InGamma0 (fun _ : ℝ ↦ (0 : EReal)) :=
    ⟨⟨fun _ ↦ EReal.coe_ne_bot 0, ⟨0, EReal.coe_ne_top 0⟩⟩, continuous_const.lowerSemicontinuous,
      fun ⟨x₁, t₁⟩ h₁ ⟨x₂, t₂⟩ h₂ a b ha hb _ ↦ by
        simp only [mem_ofPred_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff, Prod.smul_mk,
          Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢; nlinarith⟩
  have hmod : localErrorModulus (fun _ : ℝ ↦ (0 : EReal)) xBar = ⊤ := by
    rw [localErrorModulus_def, show {x : ℝ | (0 : EReal) < 0} = ∅ by ext x; simp,
      nhdsWithin_empty, Filter.liminf_bot]
  have hdir : minSphereDirDeriv (fun _ : ℝ ↦ (0 : EReal)) xBar = 0 := by
    have hconst : ∀ h : Metric.sphere (0 : ℝ) 1,
        erealDirDeriv (fun _ : ℝ ↦ (0 : EReal)) xBar h.1 = 0 := fun _ ↦ by
      rw [erealDirDeriv_def]; have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
      simp_rw [show ∀ t : {t : ℝ // 0 < t}, ((0 : EReal) - 0) / (t.1 : EReal) = 0 from
        fun _ ↦ by simp [EReal.zero_div]]; exact iInf_const
    rw [minSphereDirDeriv_def]; have : Nonempty (Metric.sphere (0 : ℝ) 1) := ⟨⟨1, by simp⟩⟩
    simp_rw [hconst]; exact iInf_const
  exact ⟨hgamma, hmod, hdir, by rw [hdir, hmod, EReal.abs_zero]; exact ENNReal.zero_lt_top⟩

end SubdifferentialAndModulusLowerBound

/-! ### Stability of local error bounds under perturbations -/

private lemma minSphereDirDeriv_eq_top_of_subsingleton {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] [Subsingleton X] (f : X → EReal) (xBar : X) :
    minSphereDirDeriv f xBar = ⊤ := by
  have : IsEmpty (Metric.sphere (0 : X) 1) :=
    ⟨fun ⟨h, hh⟩ ↦ by simp [Subsingleton.elim h 0] at hh⟩
  rw [minSphereDirDeriv_def]; exact iInf_of_empty _

private lemma minSphereDirDeriv_bounds_of_isEpsPerturbationAt {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f g : X → EReal} (hf : InGamma0 f) (hg : InGamma0 g) {xBar : X} {ε : ℝ}
    (hε : 0 ≤ ε) (hptb : IsEpsPerturbationAt f g xBar ε) :
    minSphereDirDeriv f xBar ≤ minSphereDirDeriv g xBar + (ε : EReal) ∧
      minSphereDirDeriv g xBar ≤ minSphereDirDeriv f xBar + (ε : EReal) := by
  rw [minSphereDirDeriv_def, minSphereDirDeriv_def]; refine ⟨?_, ?_⟩
  · rw [← iInf_add_coe_local]; refine iInf_mono fun ⟨h, hh⟩ ↦ ?_
    exact (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot ε)) (.inl (EReal.coe_ne_top ε))).mp
      (erealDirDeriv_bounds_of_isEpsPerturbationAt hf.ne_bot hg.ne_bot
        hf.convex_epigraph hg.convex_epigraph hε hptb (by simpa using hh)).1
  · rw [← iInf_add_coe_local]
    exact iInf_mono fun ⟨h, hh⟩ ↦ (erealDirDeriv_bounds_of_isEpsPerturbationAt hf.ne_bot
      hg.ne_bot hf.convex_epigraph hg.convex_epigraph hε hptb (by simpa using hh)).2

section LocalPerturbationStability

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma localErrorModulus_eq_top_of_lt_zero {g : X → EReal} (hg : InGamma0 g) {xBar : X}
    (hlt : g xBar < 0) :
    localErrorModulus g xBar = ⊤ := by
  let r : ℝ := (g xBar).toReal
  have hgx_eq : g xBar = (r : EReal) := (EReal.coe_toReal (ne_top_of_lt hlt) (hg.ne_bot _)).symm
  have hm_pos : 0 < -r / 2 := by linarith [EReal.coe_lt_coe_iff.mp (hgx_eq ▸ hlt)]
  have hlt_a : g xBar < ((-(-r / 2) : ℝ) : EReal) :=
    hgx_eq ▸ EReal.coe_lt_coe_iff.mpr (by linarith)
  rw [← top_le_iff, ← EReal.abs_top]
  exact abs_le_of_forall_pos_lt_le_ennreal (EReal.coe_lt_top 0) fun B hB _ ↦
    ofReal_le_localErrorModulus_of_apply_lt_neg hg (mem_sublevelZero_iff.mpr hlt.le) hm_pos hB
      hlt_a (by simpa using div_pos hm_pos hB)

private lemma exists_ptb_lower_bound_of_minSphereDirDeriv_ne_zero {f : X → EReal}
    (hf : InGamma0 f) {xBar : X} (hγ_ne : minSphereDirDeriv f xBar ≠ 0) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ g : X → EReal,
      InGamma0 g → IsEpsPerturbationAt f g xBar ε → xBar ∈ sublevelZero g →
        ENNReal.ofReal c ≤ localErrorModulus g xBar := by
  obtain ⟨r, _, hr0_lt, hr_lt⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp (ereal_abs_pos_of_ne_zero hγ_ne)
  set c : ℝ := r / 2
  have hc : 0 < c := half_pos (ENNReal.ofReal_pos.mp hr0_lt)
  have hcε_lt : ENNReal.ofReal (c + c) < (minSphereDirDeriv f xBar).abs := by
    simpa [c, add_halves] using hr_lt
  refine ⟨c, c, hc, hc, fun g hg hptb hx_sub ↦ ?_⟩
  rcases lt_or_eq_of_le (mem_sublevelZero_iff.mp hx_sub) with hgx_lt | hgx0
  · rw [localErrorModulus_eq_top_of_lt_zero hg hgx_lt]; exact le_top
  · have hb := minSphereDirDeriv_bounds_of_isEpsPerturbationAt hf hg hc.le hptb
    rcases (ofReal_lt_ereal_abs_iff (add_pos hc hc)).mp hcε_lt with hcε_neg | hcε_pos
    · have hg_lt : minSphereDirDeriv g xBar < ((-c : ℝ) : EReal) :=
        lt_of_le_of_lt hb.2 ((EReal.add_lt_add_right_coe hcε_neg c).trans_eq
          (by rw [← EReal.coe_add]; congr 1; ring))
      have hg_neg : minSphereDirDeriv g xBar < 0 :=
        hg_lt.trans (EReal.coe_lt_coe_iff.mpr (neg_lt_zero.mpr hc))
      exact (ofReal_le_ereal_abs_of_le_neg hg_lt.le).trans
        (localErrorModulus_ge_abs_minSphereDirDeriv hg hgx0 hg_neg.ne)
    · have hg_gt : (c : EReal) < minSphereDirDeriv g xBar := by
        have h1 : (c : EReal) + (c : EReal) < minSphereDirDeriv g xBar + (c : EReal) := by
          rw [← EReal.coe_add]; exact lt_of_lt_of_le hcε_pos hb.1
        by_contra hle; push Not at hle; exact not_le_of_gt h1 (add_le_add_left hle (c : EReal))
      have hg_pos : 0 < minSphereDirDeriv g xBar := (EReal.coe_pos.mpr hc).trans hg_gt
      exact (ofReal_le_ereal_abs_of_le hg_gt.le).trans
        (localErrorModulus_ge_abs_minSphereDirDeriv hg hgx0 hg_pos.ne')

private lemma exists_linearPerturb_localErrorModulus_le_five_mul {f : X → EReal}
    (hf : InGamma0 f) {xBar : X} (hx0 : f xBar = 0) (hγ0 : minSphereDirDeriv f xBar = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ hStar : StrongDual ℝ X, ‖hStar‖ = 1 ∧
      localErrorModulus (linearPerturb f xBar η hStar) xBar ≤ ENNReal.ofReal (5 * η) := by
  have hf_nonneg : ∀ x : X, 0 ≤ f x := fun x ↦ by
    by_cases hxe : x = xBar
    · simp [hxe, hx0]
    · have hnorm_pos : 0 < ‖x - xBar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxe)
      have hsec := minSphereDirDeriv_le_secant_norm f xBar hxe; rw [hγ0, hx0, sub_zero] at hsec
      cases hfx : f x with
      | bot => exact absurd hfx (hf.ne_bot x)
      | top => exact le_top
      | coe rx =>
          rw [hfx, ← EReal.coe_div, ← EReal.coe_zero, EReal.coe_le_coe_iff, div_nonneg_iff] at hsec
          exact hsec.elim (fun ⟨hrx, _⟩ ↦ EReal.coe_nonneg.mpr hrx) (fun ⟨_, hnp⟩ ↦ by linarith)
  have hγ_lt_η : minSphereDirDeriv f xBar < (η : EReal) := hγ0 ▸ EReal.coe_pos.mpr hη
  rw [minSphereDirDeriv_def, iInf_lt_iff] at hγ_lt_η; obtain ⟨⟨h₀, hh₀⟩, hh₀_lt⟩ := hγ_lt_η
  have hh₀_norm : ‖h₀‖ = 1 := by simpa using hh₀
  have hh₀_ge0 : 0 ≤ erealDirDeriv f xBar h₀ := hγ0 ▸ minSphereDirDeriv_le f xBar hh₀_norm
  let α : ℝ := (erealDirDeriv f xBar h₀).toReal
  have hα_eq : erealDirDeriv f xBar h₀ = (α : EReal) := (EReal.coe_toReal (ne_top_of_lt hh₀_lt)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) hh₀_ge0)).symm
  have hα_nonneg : 0 ≤ α := EReal.coe_le_coe_iff.mp (by simpa [hα_eq] using hh₀_ge0)
  have hα_lt_η : α < η := EReal.coe_lt_coe_iff.mp (by simpa [hα_eq] using hh₀_lt)
  obtain ⟨hStar, hhStar_norm, hhStar_eval⟩ :=
    exists_dual_vector ℝ h₀ (by rw [hh₀_norm]; exact one_ne_zero)
  have hhStar_eval1 : hStar h₀ = 1 := by simpa [hh₀_norm] using hhStar_eval
  let g : X → EReal := linearPerturb f xBar η hStar
  have hg : InGamma0 g := inGamma0_linearPerturb hf xBar η hStar
  have hfxBar_top : f xBar ≠ ⊤ := by rw [hx0]; exact EReal.coe_ne_top 0
  have hnear : ∀ r : ℝ, 0 < r → ∃ z ∈ Metric.ball xBar r,
      0 < g z ∧ (-minSphereDirDeriv g z).toENNReal ≤ ENNReal.ofReal (5 * η) := fun r hr ↦ by
    have htend := hα_eq ▸ tendsto_secant_erealDirDeriv hf.ne_bot hf.convex_epigraph hfxBar_top h₀
    have hev_lt : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
        δ < r / 2 ∧ (f (xBar + δ • h₀) - f xBar) / (δ : EReal) < ((α + η : ℝ) : EReal) := by
      refine (eventually_nhdsWithin_iff.mpr ?_).and
        (htend.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.mpr (by linarith))))
      filter_upwards [Iio_mem_nhds (half_pos hr)] with δ hδ _ using hδ
    obtain ⟨δ, ⟨hδ_lt_r, hsec_lt⟩, hδ_pos⟩ := (hev_lt.and self_mem_nhdsWithin).exists
    set x₁ : X := xBar + δ • h₀; rw [hx0, sub_zero] at hsec_lt
    have hx₁_top : f x₁ ≠ ⊤ := fun htop ↦ not_top_lt (by
      rwa [htop, EReal.top_div_of_pos_ne_top (EReal.coe_pos.mpr hδ_pos) (EReal.coe_ne_top δ)]
        at hsec_lt)
    obtain ⟨hpx₁_top, hpx₁_toReal⟩ := posPart_ne_top_and_toReal (hf_nonneg x₁) hx₁_top
    have hx₁_real_lt : (posPart f x₁).toReal < (α + η) * δ := by
      rw [(EReal.coe_toReal hx₁_top (hf.ne_bot x₁)).symm, ← EReal.coe_div,
        EReal.coe_lt_coe_iff, div_lt_iff₀ hδ_pos] at hsec_lt; rwa [hpx₁_toReal]
    obtain ⟨z, hpz_top, hz_le, hz_min⟩ := ekeland_ennreal
      (lowerSemicontinuous_posPart hf.lowerSemicontinuous) (by linarith : 0 < 2 * (α + η)) hpx₁_top
    have hfz_top : f z ≠ ⊤ := by rwa [posPart_apply, ne_eq, EReal.toENNReal_eq_top_iff] at hpz_top
    obtain ⟨_, hpz_toReal⟩ := posPart_ne_top_and_toReal (hf_nonneg z) hfz_top
    have hz_dist : dist z x₁ < δ / 2 := by nlinarith [ENNReal.toReal_nonneg (a := posPart f z)]
    have hz_ball : z ∈ Metric.ball xBar r := by
      have hx₁_dist : dist x₁ xBar = δ := by
        simp [x₁, dist_eq_norm, add_sub_cancel_left, norm_smul, hh₀_norm,
          Real.norm_of_nonneg hδ_pos.le]
      rw [Metric.mem_ball]; linarith [dist_triangle z x₁ xBar]
    have hgz_pos : 0 < g z := by
      have heval_zx : hStar (z - xBar) = hStar (z - x₁) + δ := by
        rw [show z - xBar = (z - x₁) + δ • h₀ by simp only [x₁]; abel, map_add, map_smul,
          smul_eq_mul, hhStar_eval1, mul_one]
      have hop : |hStar (z - x₁)| ≤ ‖z - x₁‖ := by
        simpa [Real.norm_eq_abs, hhStar_norm] using hStar.le_opNorm (z - x₁)
      have hzx_gt : δ / 2 < hStar (z - xBar) := by
        linarith [neg_le_of_abs_le hop, dist_eq_norm z x₁ ▸ hz_dist]
      dsimp only [g]
      rw [linearPerturb_apply, (EReal.coe_toReal hfz_top (hf.ne_bot z)).symm, ← EReal.coe_add]
      exact EReal.coe_pos.mpr (by nlinarith [EReal.toReal_nonneg (hf_nonneg z)])
    have hdir_ge : ((-(5 * η) : ℝ) : EReal) ≤ minSphereDirDeriv g z := by
      rw [minSphereDirDeriv_def]; refine le_iInf fun ⟨h, hh⟩ ↦ ?_
      have hh_norm : ‖h‖ = 1 := by simpa using hh
      dsimp only [g]; rw [erealDirDeriv_linearPerturb hf.ne_bot xBar η hStar hfz_top h]
      have hf_dir_ge : ((-(2 * (α + η)) : ℝ) : EReal) ≤ erealDirDeriv f z h := by
        rw [erealDirDeriv_def]
        exact le_iInf fun ⟨t, ht⟩ ↦ secant_ge_of_ekeland_step hf.ne_bot hfz_top hh_norm
          (2 * (α + η)) ht (hf_nonneg _) fun hne_z hpw_top ↦ hpz_toReal ▸ hz_min _ hne_z hpw_top
      have hhStar_ge : -1 ≤ hStar h := neg_le_of_abs_le (by
        simpa [Real.norm_eq_abs, hhStar_norm, hh_norm] using hStar.le_opNorm h)
      have h5_le : ((-(5 * η) : ℝ) : EReal) ≤
          ((-(2 * (α + η)) : ℝ) : EReal) + ((η * hStar h : ℝ) : EReal) := by
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith
      exact h5_le.trans (add_le_add_left hf_dir_ge _)
    exact ⟨z, hz_ball, hgz_pos,
      toENNReal_le_ofReal (by rwa [← EReal.neg_le_neg_iff, neg_neg, ← EReal.coe_neg])⟩
  have hx_front : xBar ∈ frontier (sublevelZero g) := by
    rw [(isClosed_sublevelZero hg.lowerSemicontinuous).frontier_eq, Set.mem_sdiff]
    refine ⟨by simp [g, hx0], fun hx_int ↦ ?_⟩
    obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
    obtain ⟨z, hz_ball, hgz_pos, _⟩ := hnear r hr
    exact not_le_of_gt hgz_pos (mem_sublevelZero_iff.mp (hball_sub hz_ball))
  refine ⟨hStar, hhStar_norm, ?_⟩; change localErrorModulus g xBar ≤ ENNReal.ofReal (5 * η)
  rw [localErrorModulus_eq hg hx_front]; by_contra hgt; push Not at hgt
  have hev := Filter.eventually_lt_of_lt_liminf hgt (by isBoundedDefault)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at hev
  obtain ⟨r, hr, hball_gt⟩ := hev; obtain ⟨z, hz_ball, hgz_pos, hz_le⟩ := hnear r hr
  exact not_lt_of_ge hz_le (hball_gt z hz_ball hgz_pos)

/-- Three-way characterization of uniform local error-bound stability on a Banach space: for
`f ∈ Γ₀(X)` and `x̄ ∈ X` with `f(x̄) = 0`, the following are equivalent:
1. `inf_{‖h‖ = 1} d^+ f(x̄, h) ≠ 0`;
2. there exist `c, ε > 0` such that `Er(g, x̄) ≥ c` for all `g ∈ Γ₀(X) ∩ Ptb(f, x̄, ε)` with
   `x̄ ∈ S_g`;
3. there exist `c, ε > 0` such that `Er(g, x̄) ≥ c` for all rank-one linear perturbations
   `g = f + ε ⟨u*, · - x̄⟩` with `‖u*‖ ≤ 1`. -/
theorem minSphereDirDeriv_ne_zero_tfae {f : X → EReal} (hf : InGamma0 f) {xBar : X}
    (hx0 : f xBar = 0) :
    List.TFAE
      [ minSphereDirDeriv f xBar ≠ 0,
        ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ g : X → EReal,
          InGamma0 g → IsEpsPerturbationAt f g xBar ε → xBar ∈ sublevelZero g →
            ENNReal.ofReal c ≤ localErrorModulus g xBar,
        ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ uStar : StrongDual ℝ X, ‖uStar‖ ≤ 1 →
          ENNReal.ofReal c ≤ localErrorModulus (linearPerturb f xBar ε uStar) xBar ] := by
  tfae_have 1 → 2 := exists_ptb_lower_bound_of_minSphereDirDeriv_ne_zero hf
  tfae_have 2 → 3 := fun ⟨c, ε, hc, hε, hbound⟩ ↦
    ⟨c, ε, hc, hε, fun uStar hu ↦ hbound _ (inGamma0_linearPerturb hf xBar ε uStar)
      (isEpsPerturbationAt_linearPerturb hf.ne_bot (by rw [hx0]; exact EReal.coe_ne_top 0)
        hε.le hu) (by rw [mem_sublevelZero_iff, linearPerturb_self, hx0])⟩
  tfae_have 3 → 1 := by
    rintro ⟨c₀, ε₀, hc₀, hε₀, hlin⟩ hγ0
    rcases subsingleton_or_nontrivial X with hsub | _
    · exact EReal.top_ne_zero (minSphereDirDeriv_eq_top_of_subsingleton f xBar ▸ hγ0)
    · let η : ℝ := min ε₀ (c₀ / 6)
      have hη_pos : 0 < η := lt_min hε₀ (by positivity)
      obtain ⟨hStar, hhStar_norm, hmod_le⟩ :=
        exists_linearPerturb_localErrorModulus_le_five_mul hf hx0 hγ0 hη_pos
      let uStar : StrongDual ℝ X := (η / ε₀) • hStar
      have hu_norm : ‖uStar‖ ≤ 1 := by
        rw [norm_smul, hhStar_norm, mul_one, Real.norm_of_nonneg (div_nonneg hη_pos.le hε₀.le)]
        exact (div_le_one hε₀).mpr (min_le_left _ _)
      have hpert_eq : linearPerturb f xBar ε₀ uStar = linearPerturb f xBar η hStar := by
        ext x; simp only [linearPerturb_apply, uStar, smul_apply, smul_eq_mul]
        rw [show ε₀ * (η / ε₀ * hStar (x - xBar)) = η * hStar (x - xBar) by field_simp [hε₀.ne']]
      have hle_enn := (hpert_eq ▸ hlin uStar hu_norm).trans hmod_le
      linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn,
        min_le_right ε₀ (c₀ / 6)]
  tfae_finish

/-- Equivalence between `inf_{‖h‖ = 1} d^+ f(x̄, h) ≠ 0` and uniform local error bounds across all
`g ∈ Γ₀(X) ∩ Ptb(f, x̄, ε)` satisfying `x̄ ∈ S_g`. -/
theorem minSphereDirDeriv_ne_zero_iff_exists_ptb_le_localErrorModulus {f : X → EReal}
    (hf : InGamma0 f) {xBar : X} (hx0 : f xBar = 0) :
    minSphereDirDeriv f xBar ≠ 0 ↔
      ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ g : X → EReal,
        InGamma0 g → IsEpsPerturbationAt f g xBar ε → xBar ∈ sublevelZero g →
          ENNReal.ofReal c ≤ localErrorModulus g xBar :=
  (minSphereDirDeriv_ne_zero_tfae hf hx0).out 1 2

/-- Equivalence between `inf_{‖h‖ = 1} d^+ f(x̄, h) ≠ 0` and uniform local error bounds across all
rank-one linear tilts `f + ε ⟨u*, · - x̄⟩` with `‖u*‖ ≤ 1`. -/
theorem minSphereDirDeriv_ne_zero_iff_linearPerturb_le_localErrorModulus {f : X → EReal}
    (hf : InGamma0 f) {xBar : X} (hx0 : f xBar = 0) :
    minSphereDirDeriv f xBar ≠ 0 ↔
      ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ uStar : StrongDual ℝ X, ‖uStar‖ ≤ 1 →
        ENNReal.ofReal c ≤ localErrorModulus (linearPerturb f xBar ε uStar) xBar :=
  (minSphereDirDeriv_ne_zero_tfae hf hx0).out 1 3

/-- Corollary 3.2(i) (`Perturbation_Version1-1.tex`, lines 752–758): infimum characterization of
`inf_{‖h‖ = 1} d^+ f(x̄, h) ≠ 0` via positivity of the worst-case local error bound modulus over
`Γ₀(X) ∩ Ptb(f, x̄, ε)` with `x̄ ∈ S_g`. -/
theorem minSphereDirDeriv_ne_zero_iff_exists_pos_iInf_ptb {f : X → EReal} (hf : InGamma0 f)
    {xBar : X} (hx0 : f xBar = 0) :
    minSphereDirDeriv f xBar ≠ 0 ↔
      ∃ ε : ℝ, 0 < ε ∧ 0 < ⨅ (g : X → EReal)
        (_ : InGamma0 g ∧ IsEpsPerturbationAt f g xBar ε ∧ xBar ∈ sublevelZero g),
        localErrorModulus g xBar := by
  rw [minSphereDirDeriv_ne_zero_iff_exists_ptb_le_localErrorModulus hf hx0]
  refine ⟨fun ⟨c, ε, hc, hε, hbound⟩ ↦ ⟨ε, hε, lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc)
    (le_iInf₂ fun g ⟨hg, hptb, hx_sub⟩ ↦ hbound g hg hptb hx_sub)⟩, fun ⟨ε, hε, hpos⟩ ↦ ?_⟩
  obtain ⟨c_enn, hc_pos, hc_lt⟩ := exists_between hpos
  have hc_top : c_enn ≠ ⊤ := ne_top_of_lt hc_lt
  refine ⟨c_enn.toReal, ε, ENNReal.toReal_pos hc_pos.ne' hc_top, hε, fun g hg hptb hx_sub ↦ ?_⟩
  rw [ENNReal.ofReal_toReal hc_top]; exact hc_lt.le.trans (iInf₂_le g ⟨hg, hptb, hx_sub⟩)

/-- Corollary 3.2(ii) (`Perturbation_Version1-1.tex`, lines 759–765): infimum characterization of
`inf_{‖h‖ = 1} d^+ f(x̄, h) = 0`: for every `ε > 0`, the infimum of `Er(g, x̄)` over
`g ∈ Γ₀(X) ∩ Ptb(f, x̄, ε)` with `x̄ ∈ S_g` vanishes. -/
theorem minSphereDirDeriv_eq_zero_iff_forall_iInf_ptb_eq_zero {f : X → EReal}
    (hf : InGamma0 f) {xBar : X} (hx0 : f xBar = 0) :
    minSphereDirDeriv f xBar = 0 ↔ ∀ ε : ℝ, 0 < ε →
      (⨅ (g : X → EReal) (_ : InGamma0 g ∧ IsEpsPerturbationAt f g xBar ε ∧ xBar ∈ sublevelZero g),
        localErrorModulus g xBar) = 0 := by
  rw [← not_ne_iff, minSphereDirDeriv_ne_zero_iff_exists_pos_iInf_ptb hf hx0]
  simp only [not_exists, not_and, not_lt, nonpos_iff_eq_zero]

end LocalPerturbationStability

/-! ### Concrete joint-hypothesis non-vacuity witness for primal moduli and local stability -/

section NonvacuityLocalStability

/-- Concrete joint-hypothesis non-vacuity witness on `X = ℝ` for Theorem 3.1, Corollary 3.1,
Theorem 3.2, and Corollary 3.2: `f(x) = x` satisfies `f ∈ Γ₀(ℝ)`, `S_f = (-∞, 0]`,
`0 ∈ bdry(S_f)`, `f(0) = 0`, `inf_{|h| = 1} d^+ f(0, h) = -1 ≠ 0`, `HasLocalErrorBound f 0`, and
uniform local error-bound stability under `ε`-perturbations. -/
theorem nonvacuity_local_stability :
    let f : ℝ → EReal := fun x ↦ (x : EReal)
    InGamma0 f ∧ (sublevelZero f).Nonempty ∧ (0 : ℝ) ∈ frontier (sublevelZero f) ∧ f 0 = 0 ∧
      minSphereDirDeriv f 0 = ((-1 : ℝ) : EReal) ∧ minSphereDirDeriv f 0 ≠ 0 ∧
      HasLocalErrorBound f 0 ∧
      (∃ ε : ℝ, 0 < ε ∧ 0 < ⨅ (g : ℝ → EReal)
        (_ : InGamma0 g ∧ IsEpsPerturbationAt f g 0 ε ∧ (0 : ℝ) ∈ sublevelZero g),
        localErrorModulus g 0) := by
  intro f
  obtain ⟨hf, _, _, _, hloc, _, _⟩ := nonvacuity_errorBound_and_perturbation_defs
  have hsub : sublevelZero f = Iic (0 : ℝ) := by
    ext x
    simp [f, mem_sublevelZero_iff]
  have hfr : (0 : ℝ) ∈ frontier (sublevelZero f) := by
    rw [hsub, frontier_Iic]
    exact mem_singleton 0
  have hdd : ∀ h : ℝ, erealDirDeriv f 0 h = (h : EReal) := by
    intro h
    rw [erealDirDeriv_def]
    have hconst : ∀ t : {t : ℝ // 0 < t},
        (f (0 + t.1 • h) - f 0) / (t.1 : EReal) = (h : EReal) := by
      intro ⟨t, ht⟩
      simp only [f, zero_add, smul_eq_mul, EReal.coe_zero, sub_zero, ← EReal.coe_div,
        EReal.coe_eq_coe_iff]
      exact mul_div_cancel_left₀ h ht.ne'
    have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, zero_lt_one⟩⟩
    simp_rw [hconst]
    exact iInf_const
  have hmin : minSphereDirDeriv f 0 = ((-1 : ℝ) : EReal) := by
    rw [minSphereDirDeriv_eq_biInf]
    refine le_antisymm ?_ (le_iInf₂ fun h hh ↦ ?_)
    · refine (iInf₂_le (-1 : ℝ) (by norm_num)).trans_eq ?_
      rw [hdd (-1)]
    · rw [hdd h, EReal.coe_le_coe_iff]
      have habs : |h| = 1 := by simpa [Real.norm_eq_abs] using hh
      linarith [(abs_le.mp habs.le).1]
  have hne : minSphereDirDeriv f 0 ≠ 0 := by
    rw [hmin]
    norm_num
  have hstab := (minSphereDirDeriv_ne_zero_iff_exists_pos_iInf_ptb hf rfl).mp hne
  exact ⟨hf, ⟨0, by rw [hsub]; exact le_rfl⟩, hfr, rfl, hmin, hne, hloc, hstab⟩

end NonvacuityLocalStability

end Papers.arxiv_2410_03687
