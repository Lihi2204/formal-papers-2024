module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Aguilar, Karina Behera, Tron Omland,
   Nicole Wu, "On the Bures metric, C*-norm, and the quantum metric", arXiv:2406.07219,
   https://arxiv.org/abs/2406.07219v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07219.FiniteDimensionalEquiv

/-!
# Metric Inequivalence of the Bures Metric and Quantum Metric on $\mathbb{C}^2$

This module formalizes Section 4 of Aguilar, Behera, Omland, and Wu
(`arXiv:2406.07219`):

* `explicit_quantumDensityDist_twoPoint`: on the unital
  $C^*$-algebra `ℂ × ℂ` equipped with the $L$-seminorm `L^B(x_1, x_2) = |x_1 - x_2|`
  (`CStarAlgebra.twoPointLipSeminorm`) and the faithful trace `τ(x_1, x_2) = x_1 + x_2`
  (`CStarAlgebra.prodSumTrace`), the density-induced quantum distance satisfies
  `d_{L^B}^τ(x, y) = ‖x_1 - y_1‖ = ‖x - y‖_{ℂ^2}` for all `x, y ∈ D_τ(ℂ^2)`.
* `buresDist_twoPoint_oneZero`: explicit Bures distance `d_B^τ((1, 0), y) = √(1 - √(y_1.re))` on
  `D_τ(ℂ^2)`.
* `tendsto_buresDist_div_quantumDensityDist_atTop`: along `y_n = (1 - (n + 2)⁻¹, (n + 2)⁻¹)`,
  the ratio `d_B^τ((1, 0), y_n) / d_{L^B}^τ((1, 0), y_n)` diverges to `+∞` as `n → ∞`.
* `metricEquivalent_quantumDensity_self`: compiling witness showing that the literal
  `$d = d_{L^B}^\tau$` branch in the source statement of `\label{t:metric-inequiv}` (which should
  read `$d = d_B^\tau$`) is metrically equivalent to itself.
* `topologicalEquivalent_and_not_metricEquivalent_bures_twoPoint`:
  on `D_\tau(\mathbb{C}^2)`, the Bures metric `d_B^\tau` is topologically equivalent to both
  `d_{L^B}^\tau` and `d_{\mathbb{C}^2}`, yet is metrically equivalent to neither.

## Main declarations

* `Papers.arxiv_2406_07219.twoPointDensityMetric`
* `Papers.arxiv_2406_07219.twoPointBuresMetric`
* `Papers.arxiv_2406_07219.explicit_quantumDensityDist_twoPoint`
* `Papers.arxiv_2406_07219.buresDist_twoPoint_oneZero`
* `Papers.arxiv_2406_07219.tendsto_buresDist_div_quantumDensityDist_atTop`
* `Papers.arxiv_2406_07219.metricEquivalent_quantumDensity_self`
* `Papers.arxiv_2406_07219.topologicalEquivalent_and_not_metricEquivalent_bures_twoPoint`

## Source correspondence

* `main.tex`: `\label{s:non-metric}`, `\label{t:metric-inequiv}`.

## Formalization Notes

* `main.tex`, Theorem 4.2 (`\label{t:metric-inequiv}`, line 671):
  states "Let $d = d_{L^B}^\tau$, the Bures metric, or $d = d_\A$", where $d_{L^B}^\tau$ was
  written in place of $d_B^\tau$. See `README.md#formalization-notes`.
-/

@[expose] public section

open scoped ComplexOrder NNReal Topology
open PaperLib Filter CStarAlgebra PositiveLinearMap PaperLib.CStarAlgebra PaperLib.PositiveLinearMap

namespace Papers.arxiv_2406_07219

section TwoPointMetricInequivalence

/-- The sum trace `τ(x_1, x_2) = x_1 + x_2` on `ℂ × ℂ`. -/
noncomputable def prodSumTrace : (ℂ × ℂ) →ₚ[ℂ] ℂ where
  toFun x := x.1 + x.2
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
  monotone' x y h := by
    rw [Prod.le_def] at h
    exact add_le_add h.1 h.2

private lemma prodSumTrace_apply (x : ℂ × ℂ) : prodSumTrace x = x.1 + x.2 := by
  rfl

/-- `prodSumTrace` is tracial on `ℂ × ℂ`. -/
theorem isTracial_prodSumTrace : PaperLib.PositiveLinearMap.IsTracial prodSumTrace := by
  intro a b
  simp [prodSumTrace_apply, mul_comm]

/-- `prodSumTrace` is faithful on `ℂ × ℂ`. -/
theorem isFaithful_prodSumTrace : prodSumTrace.IsFaithful := by
  rw [PaperLib.PositiveLinearMap.isFaithful_iff_nonneg]
  intro a ha h0
  have h12 : (0 : ℂ) ≤ a.1 ∧ (0 : ℂ) ≤ a.2 := Prod.le_def.mp ha
  have hre1 : 0 ≤ a.1.re := (Complex.le_def.mp h12.1).1
  have him1 : a.1.im = 0 := (Complex.le_def.mp h12.1).2.symm
  have hre2 : 0 ≤ a.2.re := (Complex.le_def.mp h12.2).1
  have him2 : a.2.im = 0 := (Complex.le_def.mp h12.2).2.symm
  have hre : a.1.re + a.2.re = 0 := by
    simpa [prodSumTrace_apply] using congrArg Complex.re h0
  exact Prod.ext
    (Complex.ext (by simp only [Prod.fst_zero, Complex.zero_re]; linarith)
      (by simp only [Prod.fst_zero, Complex.zero_im, him1]))
    (Complex.ext (by simp only [Prod.snd_zero, Complex.zero_re]; linarith)
      (by simp only [Prod.snd_zero, Complex.zero_im, him2]))

/-- `(1, 0)` belongs to `densitySpace (ℂ × ℂ) prodSumTrace`. -/
lemma mem_densitySpace_prodSumTrace :
    ((1 : ℂ), (0 : ℂ)) ∈ densitySpace (ℂ × ℂ) prodSumTrace := by
  rw [mem_densitySpace_iff, Prod.le_def]
  exact ⟨⟨zero_le_one, le_rfl⟩, by simp [prodSumTrace_apply]⟩

private theorem buresDist_prodSumTrace_eq (y : densitySpace (ℂ × ℂ) prodSumTrace) :
    buresDist prodSumTrace ⟨((1 : ℂ), (0 : ℂ)), mem_densitySpace_prodSumTrace⟩ y =
      Real.sqrt (1 - Real.sqrt y.1.1.re) := by
  have hy_nonneg : (0 : ℂ) ≤ y.1.1 ∧ (0 : ℂ) ≤ y.1.2 := Prod.le_def.mp y.2.1
  have hy1_re : 0 ≤ y.1.1.re := (Complex.le_def.mp hy_nonneg.1).1
  have hsqrt1 : CFC.sqrt ((1 : ℂ), (0 : ℂ)) = ((1 : ℂ), (0 : ℂ)) := by
    rw [CFC.sqrt_map_prod zero_le_one le_rfl, CFC.sqrt_one, CFC.sqrt_zero]
  have hsqrty : CFC.sqrt y.1 = (CFC.sqrt y.1.1, CFC.sqrt y.1.2) :=
    CFC.sqrt_map_prod hy_nonneg.1 hy_nonneg.2
  have hprod : CFC.sqrt ((1 : ℂ), (0 : ℂ)) * CFC.sqrt y.1 = (CFC.sqrt y.1.1, (0 : ℂ)) := by
    rw [hsqrt1, hsqrty]
    ext <;> simp
  have habs : cstarAbs (CFC.sqrt ((1 : ℂ), (0 : ℂ)) * CFC.sqrt y.1) =
      (CFC.sqrt y.1.1, (0 : ℂ)) := by
    rw [hprod]
    exact cstarAbs_of_nonneg (Prod.le_def.mpr ⟨CFC.sqrt_nonneg _, le_rfl⟩)
  have hsqrt_re : (CFC.sqrt y.1.1).re = Real.sqrt y.1.1.re := by
    have hsq : CFC.sqrt y.1.1 * CFC.sqrt y.1.1 = y.1.1 :=
      CFC.sqrt_mul_sqrt_self y.1.1 hy_nonneg.1
    have hnonneg_s : 0 ≤ CFC.sqrt y.1.1 := CFC.sqrt_nonneg _
    have hs_re : 0 ≤ (CFC.sqrt y.1.1).re := (Complex.le_def.mp hnonneg_s).1
    have hs_im : (CFC.sqrt y.1.1).im = 0 := (Complex.le_def.mp hnonneg_s).2.symm
    have hre_sq : y.1.1.re = (CFC.sqrt y.1.1).re * (CFC.sqrt y.1.1).re := by
      have := congrArg Complex.re hsq
      simpa [Complex.mul_re, hs_im] using this.symm
    exact ((Real.sqrt_eq_iff_mul_self_eq hy1_re hs_re).mpr hre_sq).symm
  rw [buresDist_def, buresFidelity_def, habs, prodSumTrace_apply]
  simp [hsqrt_re]

/-- `twoPointLipSeminorm` is an $L$-seminorm on `ℂ × ℂ`. -/
theorem isLSeminorm_twoPointLipSeminorm :
    ExtendedLipSeminorm.IsLSeminorm twoPointLipSeminorm := by
  refine ⟨dense_lipschitzSubmodule_twoPointLipSeminorm, ?_,
    isCompactQuantumMetric_twoPointLipSeminorm⟩
  intro p
  simp only [twoPointLipSeminorm_apply, ENNReal.coe_eq_zero, nnNorm_eq_zero, sub_eq_zero]
  constructor
  · intro h
    exact ⟨p.1, Prod.ext (by simp) (by simp [h])⟩
  · rintro ⟨c, rfl⟩
    simp

/-- The density-induced quantum metric `d_{L^B}^τ` on `D_τ(ℂ × ℂ)` for `L^B(x_1, x_2) = |x_1 - x_2|`
and `τ(x_1, x_2) = x_1 + x_2`. -/
@[instance_reducible]
noncomputable def twoPointDensityMetric :
    MetricSpace (densitySpace (ℂ × ℂ) prodSumTrace) :=
  quantumDensityMetric twoPointLipSeminorm isLSeminorm_twoPointLipSeminorm
    isTracial_prodSumTrace isFaithful_prodSumTrace

/-- The Bures metric `d_B^τ` on `D_τ(ℂ × ℂ)` for `τ(x_1, x_2) = x_1 + x_2`. -/
@[instance_reducible]
noncomputable def twoPointBuresMetric :
    MetricSpace (densitySpace (ℂ × ℂ) prodSumTrace) :=
  buresMetricSpace isTracial_prodSumTrace isFaithful_prodSumTrace

/-- The $C^*$-norm subspace metric `d_{ℂ^2}` on `D_τ(ℂ × ℂ)`. -/
@[instance_reducible]
noncomputable def twoPointCStarMetric :
    MetricSpace (densitySpace (ℂ × ℂ) prodSumTrace) :=
  Subtype.metricSpace

private lemma twoPoint_second_sub_eq {x y : densitySpace (ℂ × ℂ) prodSumTrace} :
    x.1.2 - y.1.2 = -(x.1.1 - y.1.1) := by
  have hx : x.1.1 + x.1.2 = 1 := by
    simpa [prodSumTrace_apply] using x.2.2
  have hy : y.1.1 + y.1.2 = 1 := by
    simpa [prodSumTrace_apply] using y.2.2
  linear_combination hx - hy

/-- Explicit formula for the quantum metric `d_{L^B}^τ` on `D_τ(ℂ^2)`: for all `x, y ∈ D_τ(ℂ × ℂ)`,
`d_{L^B}^τ(x, y) = ‖x_1 - y_1‖ = ‖x - y‖_{ℂ^2}`. -/
theorem explicit_quantumDensityDist_twoPoint (x y : densitySpace (ℂ × ℂ) prodSumTrace) :
    quantumDensityDist twoPointLipSeminorm isTracial_prodSumTrace x y = ‖x.1.1 - y.1.1‖ ∧
      ‖x.1 - y.1‖ = ‖x.1.1 - y.1.1‖ ∧
      quantumDensityDist twoPointLipSeminorm isTracial_prodSumTrace x y =
        @dist _ twoPointCStarMetric.toDist x y := by
  have hnorm_eq : ‖x.1 - y.1‖ = ‖x.1.1 - y.1.1‖ := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, twoPoint_second_sub_eq, norm_neg, max_self]
  have hlt : twoPointLipSeminorm.mongeKantorovichEDist
      (densityStateMap isTracial_prodSumTrace x).1
      (densityStateMap isTracial_prodSumTrace y).1 < ⊤ :=
    isLSeminorm_twoPointLipSeminorm.isCompactQuantumMetric.1
      _ (densityStateMap isTracial_prodSumTrace x).2
      _ (densityStateMap isTracial_prodSumTrace y).2
  obtain ⟨hbdd, hsSup⟩ := twoPointLipSeminorm.mongeKantorovichDist_eq_sSup hlt
  have hdist_eq :
      quantumDensityDist twoPointLipSeminorm isTracial_prodSumTrace x y = ‖x.1.1 - y.1.1‖ := by
    rw [quantumDensityDist_def, hsSup]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      have hz_le : ‖z.1 - z.2‖ ≤ 1 := by
        exact_mod_cast (by simpa [twoPointLipSeminorm_apply] using hz : ‖z.1 - z.2‖₊ ≤ 1)
      have hdiff :
          (densityStateMap isTracial_prodSumTrace x : (ℂ × ℂ) → ℂ) z -
            (densityStateMap isTracial_prodSumTrace y : (ℂ × ℂ) → ℂ) z =
            (x.1.1 - y.1.1) * (z.1 - z.2) := by
        simp only [densityStateMap_apply, prodSumTrace_apply, Prod.fst_mul, Prod.snd_mul]
        linear_combination z.2 * (twoPoint_second_sub_eq (x := x) (y := y))
      change ‖(densityStateMap isTracial_prodSumTrace x : (ℂ × ℂ) → ℂ) z -
        (densityStateMap isTracial_prodSumTrace y : (ℂ × ℂ) → ℂ) z‖ ≤ ‖x.1.1 - y.1.1‖
      rw [hdiff, norm_mul]
      calc ‖x.1.1 - y.1.1‖ * ‖z.1 - z.2‖
        _ ≤ ‖x.1.1 - y.1.1‖ * 1 := mul_le_mul_of_nonneg_left hz_le (norm_nonneg _)
        _ = ‖x.1.1 - y.1.1‖ := mul_one _
    · have hmem : ‖x.1.1 - y.1.1‖ ∈
          {r : ℝ | ∃ z : ℂ × ℂ, twoPointLipSeminorm z ≤ 1 ∧
            r = ‖(densityStateMap isTracial_prodSumTrace x : (ℂ × ℂ) → ℂ) z -
              (densityStateMap isTracial_prodSumTrace y : (ℂ × ℂ) → ℂ) z‖} := by
        refine ⟨((1 : ℂ), (0 : ℂ)), ?_, ?_⟩
        · simp [twoPointLipSeminorm_apply]
        · simp [densityStateMap_apply, prodSumTrace_apply]
      exact le_csSup hbdd hmem
  refine ⟨hdist_eq, hnorm_eq, ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm, hdist_eq, hnorm_eq]

/-- Closed-form Bures distance `d_B^τ((1, 0), y) = √(1 - √(y_1.re))` on `D_τ(ℂ × ℂ)`. -/
theorem buresDist_twoPoint_oneZero (y : densitySpace (ℂ × ℂ) prodSumTrace) :
    buresDist prodSumTrace ⟨((1 : ℂ), (0 : ℂ)), mem_densitySpace_prodSumTrace⟩ y =
      Real.sqrt (1 - Real.sqrt y.1.1.re) :=
  buresDist_prodSumTrace_eq y

/-- The witness sequence `y_n = (1 - (n + 2)⁻¹, (n + 2)⁻¹)` in `D_τ(ℂ × ℂ)` approaching `(1, 0)`. -/
noncomputable def twoPointWitnessSeq (n : ℕ) : densitySpace (ℂ × ℂ) prodSumTrace :=
  ⟨(((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ), ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)), by
    rw [mem_densitySpace_iff, Prod.le_def]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hinv_nonneg : 0 ≤ ((n : ℝ) + 2)⁻¹ := inv_nonneg.mpr hn_pos.le
    have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hre1 : (0 : ℂ × ℂ).1.re ≤
        (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ), ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)).1.re := by
      simp only [Prod.fst_zero, Complex.zero_re, Complex.ofReal_re]
      linarith
    have hre2 : (0 : ℂ × ℂ).2.re ≤
        (((1 - ((n : ℝ) + 2)⁻¹ : ℝ) : ℂ), ((((n : ℝ) + 2)⁻¹ : ℝ) : ℂ)).2.re := by
      simp only [Prod.snd_zero, Complex.zero_re, Complex.ofReal_re]
      exact hinv_nonneg
    refine ⟨⟨Complex.le_def.mpr ⟨hre1, by simp⟩, Complex.le_def.mpr ⟨hre2, by simp⟩⟩, ?_⟩
    rw [prodSumTrace_apply, ← Complex.ofReal_add, sub_add_cancel, Complex.ofReal_one]⟩

private lemma twoPointWitnessSeq_ne_oneZero (n : ℕ) :
    twoPointWitnessSeq n ≠ ⟨((1 : ℂ), (0 : ℂ)), mem_densitySpace_prodSumTrace⟩ := by
  intro h
  have h1 := congrArg (fun z : densitySpace (ℂ × ℂ) prodSumTrace ↦ z.1.2) h
  dsimp [twoPointWitnessSeq] at h1
  have h0 : (((n : ℝ) + 2)⁻¹ : ℝ) = 0 := Complex.ofReal_eq_zero.mp h1
  have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
  linarith

/-- Divergence of the ratio `d_B^τ((1, 0), y_n) / d_{L^B}^τ((1, 0), y_n)` to `+∞` along the
sequence `y_n = (1 - (n + 2)⁻¹, (n + 2)⁻¹) ∈ D_τ(ℂ × ℂ)`. -/
theorem tendsto_buresDist_div_quantumDensityDist_atTop :
    Tendsto
      (fun n : ℕ ↦
        buresDist prodSumTrace ⟨((1 : ℂ), (0 : ℂ)), mem_densitySpace_prodSumTrace⟩
            (twoPointWitnessSeq n) /
          quantumDensityDist twoPointLipSeminorm isTracial_prodSumTrace
            ⟨((1 : ℂ), (0 : ℂ)), mem_densitySpace_prodSumTrace⟩ (twoPointWitnessSeq n))
      atTop atTop := by
  have hbound : ∀ n : ℕ,
      Real.sqrt (((n : ℝ) + 2) / 2) ≤
        buresDist prodSumTrace ⟨((1 : ℂ), (0 : ℂ)), mem_densitySpace_prodSumTrace⟩
            (twoPointWitnessSeq n) /
          quantumDensityDist twoPointLipSeminorm isTracial_prodSumTrace
            ⟨((1 : ℂ), (0 : ℂ)), mem_densitySpace_prodSumTrace⟩ (twoPointWitnessSeq n) := by
    intro n
    set t : ℝ := ((n : ℝ) + 2)⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (by positivity)
    have ht_lt : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht_lt.le
    have hq :
        quantumDensityDist twoPointLipSeminorm isTracial_prodSumTrace
          ⟨((1 : ℂ), (0 : ℂ)), mem_densitySpace_prodSumTrace⟩ (twoPointWitnessSeq n) = t := by
      rw [(explicit_quantumDensityDist_twoPoint _ _).1]
      dsimp [twoPointWitnessSeq]
      have hsub : (1 : ℂ) - ((1 - t : ℝ) : ℂ) = (t : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hb :
        buresDist prodSumTrace ⟨((1 : ℂ), (0 : ℂ)), mem_densitySpace_prodSumTrace⟩
          (twoPointWitnessSeq n) = Real.sqrt (1 - Real.sqrt (1 - t)) :=
      buresDist_twoPoint_oneZero (twoPointWitnessSeq n)
    have hsqrt_le : Real.sqrt (1 - t) ≤ 1 := by
      rw [Real.sqrt_le_one]
      linarith
    have hnum_ge : Real.sqrt (t / 2) ≤ Real.sqrt (1 - Real.sqrt (1 - t)) := by
      refine Real.sqrt_le_sqrt ?_
      have hmul : (1 - Real.sqrt (1 - t)) * (1 + Real.sqrt (1 - t)) = t := by
        nlinarith [Real.sq_sqrt h1t_nonneg]
      have hden_pos : 0 < 1 + Real.sqrt (1 - t) := by linarith [Real.sqrt_nonneg (1 - t)]
      have hden_le : 1 + Real.sqrt (1 - t) ≤ 2 := by linarith
      have hdiv : t / 2 ≤ t / (1 + Real.sqrt (1 - t)) :=
        div_le_div_of_nonneg_left ht_pos.le hden_pos hden_le
      have heq_div : 1 - Real.sqrt (1 - t) = t / (1 + Real.sqrt (1 - t)) := by
        rw [eq_div_iff hden_pos.ne']
        exact hmul
      linarith
    rw [hq, hb]
    calc Real.sqrt (((n : ℝ) + 2) / 2)
      _ = Real.sqrt (t⁻¹ / 2) := by rw [← inv_inv ((n : ℝ) + 2)]
      _ = Real.sqrt (t / 2) / t := by
          have h1 : t⁻¹ / 2 = (t / 2) * (t⁻¹) ^ 2 := by field_simp [ht_pos.ne']
          rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_nonneg.mpr ht_pos.le),
            ← div_eq_mul_inv]
      _ ≤ Real.sqrt (1 - Real.sqrt (1 - t)) / t :=
          div_le_div_of_nonneg_right hnum_ge ht_pos.le
  refine tendsto_atTop_mono hbound ?_
  have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const zero_lt_two
  exact Real.tendsto_sqrt_atTop.comp hlin

/-- Counterexample witness to the literal `$d = d_{L^B}^\tau$` case in Theorem 4.2
(`\label{t:metric-inequiv}`, line 671, where `$d_{L^B}^\tau$` was printed in place of `$d_B^\tau$`):
the metric `d_{L^B}^\tau` on `D_τ(ℂ × ℂ)` is metrically equivalent to itself. -/
theorem metricEquivalent_quantumDensity_self :
    Metric.MetricEquivalent twoPointDensityMetric.toPseudoMetricSpace
      twoPointDensityMetric.toPseudoMetricSpace :=
  Metric.MetricEquivalent.refl _

/-- Metric inequivalence on `D_τ(ℂ × ℂ)` (`\label{t:metric-inequiv}`, repaired for
`d ∈ {d_B^τ, d_{ℂ^2}}`):
1. `d_B^τ` and `d_{L^B}^τ` are topologically equivalent on `D_τ(ℂ × ℂ)` but not metric equivalent.
2. `d_B^τ` and `d_{ℂ^2}` are topologically equivalent on `D_τ(ℂ × ℂ)` but not metric equivalent.
3. By Theorem 4.1 (`explicit_quantumDensityDist_twoPoint`), `d_{L^B}^τ` and `d_{ℂ^2}` coincide
   identically on `D_τ(ℂ × ℂ)` and hence are both topologically and metric equivalent. -/
theorem topologicalEquivalent_and_not_metricEquivalent_bures_twoPoint :
    (Metric.TopologicalEquivalent twoPointDensityMetric.toPseudoMetricSpace
        twoPointBuresMetric.toPseudoMetricSpace ∧
      ¬ Metric.MetricEquivalent twoPointDensityMetric.toPseudoMetricSpace
        twoPointBuresMetric.toPseudoMetricSpace) ∧
    (Metric.TopologicalEquivalent twoPointCStarMetric.toPseudoMetricSpace
        twoPointBuresMetric.toPseudoMetricSpace ∧
      ¬ Metric.MetricEquivalent twoPointCStarMetric.toPseudoMetricSpace
        twoPointBuresMetric.toPseudoMetricSpace) ∧
    (Metric.TopologicalEquivalent twoPointDensityMetric.toPseudoMetricSpace
        twoPointCStarMetric.toPseudoMetricSpace ∧
      Metric.MetricEquivalent twoPointDensityMetric.toPseudoMetricSpace
        twoPointCStarMetric.toPseudoMetricSpace) := by
  have hnot_bures_quantum :
      ¬ Metric.MetricEquivalent twoPointDensityMetric.toPseudoMetricSpace
        twoPointBuresMetric.toPseudoMetricSpace := by
    intro hmeq
    obtain ⟨_, β, _, _, hdiv⟩ :=
      (Metric.metricEquivalent_iff_div twoPointDensityMetric twoPointBuresMetric).mp hmeq
    obtain ⟨N, hN⟩ :=
      Filter.tendsto_atTop_atTop.mp tendsto_buresDist_div_quantumDensityDist_atTop (β + 1)
    have hge := hN N le_rfl
    have hle :=
      (hdiv ⟨((1 : ℂ), (0 : ℂ)), mem_densitySpace_prodSumTrace⟩ (twoPointWitnessSeq N)
        (twoPointWitnessSeq_ne_oneZero N).symm).2
    rw [twoPointBuresMetric, buresMetricSpace_dist, twoPointDensityMetric, quantumDensityMetric,
      ExtendedLipSeminorm.quantumDensityMetricSpace_dist] at hle
    change buresDist prodSumTrace ⟨((1 : ℂ), (0 : ℂ)), mem_densitySpace_prodSumTrace⟩
        (twoPointWitnessSeq N) /
      quantumDensityDist twoPointLipSeminorm isTracial_prodSumTrace
        ⟨((1 : ℂ), (0 : ℂ)), mem_densitySpace_prodSumTrace⟩ (twoPointWitnessSeq N) ≤ β at hle
    linarith
  have h_eq_cstar :
      Metric.MetricEquivalent twoPointDensityMetric.toPseudoMetricSpace
        twoPointCStarMetric.toPseudoMetricSpace := by
    refine ⟨1, 1, zero_lt_one, zero_lt_one, fun x y ↦ ?_⟩
    have h := (explicit_quantumDensityDist_twoPoint x y).2.2
    have hdist : @dist _ twoPointDensityMetric.toDist x y =
        quantumDensityDist twoPointLipSeminorm isTracial_prodSumTrace x y :=
      ExtendedLipSeminorm.quantumDensityMetricSpace_dist twoPointLipSeminorm
        isLSeminorm_twoPointLipSeminorm isTracial_prodSumTrace isFaithful_prodSumTrace x y
    rw [← hdist] at h
    simp [h]
  have hnot_bures_cstar :
      ¬ Metric.MetricEquivalent twoPointCStarMetric.toPseudoMetricSpace
        twoPointBuresMetric.toPseudoMetricSpace := by
    intro hmeq
    exact hnot_bures_quantum (h_eq_cstar.trans hmeq)
  refine ⟨⟨?_, hnot_bures_quantum⟩, ⟨?_, hnot_bures_cstar⟩,
    ⟨h_eq_cstar.topologicalEquivalent, h_eq_cstar⟩⟩
  · exact (topologicalEquivalent_bures_quantumDensity isLSeminorm_twoPointLipSeminorm
      isTracial_prodSumTrace isFaithful_prodSumTrace).symm
  · exact topologicalEquivalent_cstar_bures isTracial_prodSumTrace isFaithful_prodSumTrace

end TwoPointMetricInequivalence

end Papers.arxiv_2406_07219
