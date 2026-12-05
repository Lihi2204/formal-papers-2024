module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio del Amo, George Datseris, Mark
   Holland, "Limitations of the Generalized Pareto Distribution-based estimators for the local
   dimension", arXiv:2411.14297 (v1), https://arxiv.org/abs/2411.14297v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14297.Basic
public import PaperLib.Probability.ExtremeValue.ExtremalIndex
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Relations

/-!
# Peaks over Threshold vs. Block Maxima for Moving-Maximum Exponentials

Formalizes the i.i.d. vs. moving-maximum exponential example from Section 2 (`Background`,
`MAIN.tex` lines 176–205) of Ignacio del Amo, George Datseris, and Mark Holland, *"Limitations of
the Generalized Pareto Distribution-based estimators for the local dimension"*
(`arXiv:2411.14297v1`).

## Main declarations
- `expMeanCDF`, `expMeanCDF_eq_cdf_expMeasure`: mean-`lam` exponential CDF $F_V(y) =
  1 - e^{-y/\lambda}$.
- `tendsto_pot_exp`, `tendsto_pot_movingMax_exp`, `tendsto_blockMax_exp`: CDF-level PoT limits
  for $F_V$ and $F_U = F_V^2$, and block-maxima Gumbel limit for $F_V$.
- `movingMax`, `finset_sup'_movingMax_eq`, `hasExtremalIndex_movingMax_exp`: moving maximum
  $U_i = \max(V_i, V_{i+1})$ and extremal index $\theta = 1/2$.
- `tendsto_prob_blockMax_exp`, `tendsto_prob_blockMax_movingMax_exp_same_thresh`,
  `tendsto_prob_blockMax_movingMax_exp_quantile`, `tendsto_prob_pot_exp`,
  `tendsto_prob_pot_movingMax_exp`: probability-space block-maxima limits (showing the $\log 2$
  quantile shift giving $\theta = 1/2$) and PoT limits (showing $\theta$ does not appear in PoT).

## Source correspondence
- `MAIN.tex` Section 2 (`Background`, lines 176–205).

## Formalization Notes
- `MAIN.tex` lines 179 and 185 normalize by `(y + \log n) / \lambda` instead of
  `\lambda(y + \log n)` for scale `\lambda`, and line 185 omits the `\log 2` shift between the
  `V_i` and `U_i` thresholds; lines 193–200 write `F_V(y - g_p)` and `1 - e^{-x/\lambda}` instead
  of `F_V(y + g_p)` and `1 - e^{-y/\lambda}`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2411_14297

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Topology

public section

/-! ### Peaks over Threshold vs. Block Maxima for i.i.d. and moving-maximum exponentials -/

section MovingMaxExample

/-- Cumulative distribution function $F_V(y) = 1 - e^{-y/\lambda}$ for $y \ge 0$ of an
exponential variable with mean $\lambda > 0$. -/
@[expose]
noncomputable def expMeanCDF (lam y : ℝ) : ℝ :=
  if 0 ≤ y then 1 - Real.exp (-y / lam) else 0

/-- Definitional unfolding of `expMeanCDF`. -/
lemma expMeanCDF_def (lam y : ℝ) :
    expMeanCDF lam y = if 0 ≤ y then 1 - Real.exp (-y / lam) else 0 :=
  rfl

/-- Evaluation of `expMeanCDF` on nonnegative inputs. -/
@[simp]
lemma expMeanCDF_of_nonneg {lam y : ℝ} (hy : 0 ≤ y) :
    expMeanCDF lam y = 1 - Real.exp (-y / lam) :=
  ite_eq_left hy

/-- Evaluation of `expMeanCDF` on negative inputs. -/
@[simp]
lemma expMeanCDF_of_neg {lam y : ℝ} (hy : y < 0) :
    expMeanCDF lam y = 0 :=
  ite_eq_right (not_le.mpr hy)

/-- `expMeanCDF lam y` agrees with `cdf (expMeasure lam⁻¹) y` for `0 < lam`. -/
theorem expMeanCDF_eq_cdf_expMeasure {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    expMeanCDF lam y = cdf (expMeasure lam⁻¹) y := by
  rw [cdf_expMeasure_eq (inv_pos.mpr hlam)]
  by_cases hy : 0 ≤ y
  · rw [expMeanCDF_of_nonneg hy, ite_eq_left hy]
    ring_nf
  · push Not at hy
    rw [expMeanCDF_of_neg hy, ite_eq_right (not_le.mpr hy)]

/-- Peaks-over-Threshold conditional excess limit for $F_V(y) = 1 - e^{-y/\lambda}$:
$\lim_{g \to \infty} \frac{F_V(y + g) - F_V(g)}{1 - F_V(g)} = 1 - e^{-y/\lambda}$ for $y \ge 0$. -/
theorem tendsto_pot_exp (lam : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun g : ℝ ↦
        (expMeanCDF lam (y + g) - expMeanCDF lam g) / (1 - expMeanCDF lam g))
      atTop (𝓝 (1 - Real.exp (-y / lam))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with g hg
  rw [expMeanCDF_of_nonneg (by linarith), expMeanCDF_of_nonneg hg]
  have hexp_ne : Real.exp (-g / lam) ≠ 0 := (Real.exp_pos _).ne'
  have hsplit : Real.exp (-(y + g) / lam) = Real.exp (-y / lam) * Real.exp (-g / lam) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hsplit]
  field_simp [hexp_ne]
  ring

/-- Peaks-over-Threshold conditional excess limit for the moving-maximum marginal CDF
$F_U(y) = F_V(y)^2$: the extremal index $\theta = 1/2$ cancels out, yielding the exact same
limit $1 - e^{-y/\lambda}$. -/
theorem tendsto_pot_movingMax_exp {lam : ℝ} (hlam : 0 < lam) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun g : ℝ ↦
        ((expMeanCDF lam (y + g)) ^ 2 - (expMeanCDF lam g) ^ 2) /
          (1 - (expMeanCDF lam g) ^ 2))
      atTop (𝓝 (1 - Real.exp (-y / lam))) := by
  have hexp0 : Tendsto (fun g : ℝ ↦ Real.exp (-g / lam)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const hlam)
  have hcdf : Tendsto (fun g : ℝ ↦ expMeanCDF lam g) atTop (𝓝 1) := by
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hexp0
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with g hg
    exact (expMeanCDF_of_nonneg hg).symm
  have hcdf_shift : Tendsto (fun g : ℝ ↦ expMeanCDF lam (y + g)) atTop (𝓝 1) :=
    hcdf.comp (tendsto_atTop_add_const_left atTop y tendsto_id)
  have h1 : Tendsto (fun g : ℝ ↦
      ((expMeanCDF lam (y + g) - expMeanCDF lam g) / (1 - expMeanCDF lam g)) *
        ((expMeanCDF lam (y + g) + expMeanCDF lam g) / (1 + expMeanCDF lam g)))
      atTop (𝓝 ((1 - Real.exp (-y / lam)) * ((1 + 1) / (1 + 1)))) :=
    (tendsto_pot_exp lam hy).mul ((hcdf_shift.add hcdf).div (tendsto_const_nhds.add hcdf)
      (by norm_num))
  have hsimp : (1 - Real.exp (-y / lam)) * ((1 + 1) / (1 + 1)) = 1 - Real.exp (-y / lam) := by ring
  rw [hsimp] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with g hg
  rw [expMeanCDF_of_nonneg hg]
  set e := Real.exp (-g / lam)
  set a := expMeanCDF lam (y + g)
  have hfac : 1 - (1 - e) ^ 2 = e * (2 - e) := by ring
  have h1sub : 1 - (1 - e) = e := by ring
  have h1add : 1 + (1 - e) = 2 - e := by ring
  rw [hfac, h1sub, h1add, div_mul_div_comm]
  congr 1
  ring

/-- Block maxima limit for i.i.d. exponential variables with mean `lam > 0`:
$\lim_{n \to \infty} F_V(\lambda(y + \log n))^n = e^{-e^{-y}}$. -/
theorem tendsto_blockMax_exp {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (expMeanCDF lam (lam * (y + Real.log n))) ^ n)
      atTop (𝓝 (Real.exp (-Real.exp (-y)))) := by
  have hmul_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (1 - expMeanCDF lam (lam * (y + Real.log n)))) atTop (𝓝 (Real.exp (-y))) := by
    refine tendsto_const_nhds.congr' ?_
    have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 1, hlog_atTop.eventually_ge_atTop (-y)] with n hn hlog
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [expMeanCDF_of_nonneg (mul_nonneg hlam.le (by linarith))]
    have hlogn : Real.exp (-Real.log (n : ℝ)) = ((n : ℝ))⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hn_pos]
    have hexp_eq : Real.exp (-(lam * (y + Real.log n)) / lam) = Real.exp (-y) / (n : ℝ) := by
      have hdiv : -(lam * (y + Real.log n)) / lam = -y + (-Real.log n) := by
        field_simp [hlam.ne']
        ring
      rw [hdiv, Real.exp_add, hlogn, div_eq_mul_inv]
    rw [sub_sub_cancel, hexp_eq]
    field_simp [hn_pos.ne']
  refine (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub ?_).mpr hmul_lim
  refine Eventually.of_forall fun n ↦ ?_
  rw [expMeanCDF_eq_cdf_expMeasure hlam]
  exact ⟨cdf_nonneg _ _, cdf_le_one _ _⟩

/-- Moving maximum $U_i = \max(V_i, V_{i+1})$ constructed from a sequence
$(V_i)_{i \in \mathbb{N}}$. -/
@[expose]
def movingMax (V : ℕ → ℝ) (i : ℕ) : ℝ :=
  max (V i) (V (i + 1))

/-- Definitional unfolding of `movingMax`. -/
lemma movingMax_def (V : ℕ → ℝ) (i : ℕ) :
    movingMax V i = max (V i) (V (i + 1)) :=
  rfl

/-- The block maximum of $n + 1$ consecutive moving maxima $\max_{0 \le i \le n} U_i$ equals the
block maximum $\max_{0 \le i \le n + 1} V_i$ of $n + 2$ underlying variables. -/
theorem finset_sup'_movingMax_eq (V : ℕ → ℝ) (n : ℕ) :
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (movingMax V) =
      (Finset.range (n + 2)).sup' Finset.nonempty_range_add_one V := by
  refine le_antisymm ?_ ?_ <;> rw [Finset.sup'_le_iff]
  · intro i hi
    have hi_lt : i < n + 1 := Finset.mem_range.mp hi
    rw [movingMax_def]
    exact sup_le
      (Finset.le_sup' V (Finset.mem_range.mpr (by omega)))
      (Finset.le_sup' V (Finset.mem_range.mpr (by omega)))
  · intro i hi
    have hi_lt : i < n + 2 := Finset.mem_range.mp hi
    by_cases hlast : i = n + 1
    · subst hlast
      exact (le_sup_right : V (n + 1) ≤ movingMax V n).trans
        (Finset.le_sup' (movingMax V) (Finset.mem_range.mpr (by omega)))
    · exact (le_sup_left : V i ≤ movingMax V i).trans
        (Finset.le_sup' (movingMax V) (Finset.mem_range.mpr (by omega)))

/-- The moving maximum process $U_i = \max(V_i, V_{i+1})$ built from i.i.d. exponential
variables $V_i$ has extremal index $\theta = 1/2$ (`HasExtremalIndex`), exhibiting the
$e^{-(1/2)\tau}$ clustering factor in block maxima. -/
theorem hasExtremalIndex_movingMax_exp {Ω : Type*} [MeasurableSpace Ω]
    {V : ℕ → Ω → ℝ} {P : Measure Ω} [hP : IsProbabilityMeasure P]
    {lam : ℝ} (hlam : 0 < lam)
    (hindep : iIndepFun V P) (hlaw : ∀ i : ℕ, HasLaw (V i) (expMeasure lam⁻¹) P) :
    HasExtremalIndex (fun i ω ↦ movingMax (fun k ↦ V k ω) i) P
      ((Measure.pi fun _ : Fin 2 ↦ expMeasure lam⁻¹).map (fun p ↦ max (p 0) (p 1)))
      (1 / 2) := by
  let μV := expMeasure lam⁻¹
  have hprobV : IsProbabilityMeasure μV := isProbabilityMeasure_expMeasure (inv_pos.mpr hlam)
  let μU := (Measure.pi fun _ : Fin 2 ↦ μV).map (fun p ↦ max (p 0) (p 1))
  have hmeas_max : Measurable (fun p : Fin 2 → ℝ ↦ max (p 0) (p 1)) :=
    (measurable_pi_apply 0).sup (measurable_pi_apply 1)
  have hlawU : ∀ i : ℕ, HasLaw (fun ω ↦ movingMax (fun k ↦ V k ω) i) μU P := by
    intro i
    have hpair_meas : Measurable (fun q : ℝ × ℝ ↦ (![q.1, q.2] : Fin 2 → ℝ)) := by
      refine Measurable.of_eval fun j ↦ ?_
      fin_cases j <;> simp [measurable_fst, measurable_snd]
    have hind2 : IndepFun (V i) (V (i + 1)) P := hindep.indepFun (by omega)
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map
      (hlaw i).aemeasurable (hlaw (i + 1)).aemeasurable).mp hind2
    rw [(hlaw i).map_eq, (hlaw (i + 1)).map_eq] at hprod
    have heq_pi : Measure.pi (fun _ : Fin 2 ↦ μV) =
        (μV.prod μV).map (fun q : ℝ × ℝ ↦ ![q.1, q.2]) := by
      refine Measure.pi_eq fun s hs ↦ ?_
      have hpre : (fun q : ℝ × ℝ ↦ ![q.1, q.2]) ⁻¹' (Set.univ.pi s) = s 0 ×ˢ s 1 := by
        ext ⟨x, y⟩
        simp [Fin.forall_fin_two]
      rw [Measure.map_apply hpair_meas (MeasurableSet.univ_pi hs), hpre,
        Measure.prod_prod, Fin.prod_univ_two]
    have hae_pair : AEMeasurable (fun ω ↦ (V i ω, V (i + 1) ω)) P :=
      (hlaw i).aemeasurable.prodMk (hlaw (i + 1)).aemeasurable
    refine ⟨(hmeas_max.comp hpair_meas).comp_aemeasurable hae_pair, ?_⟩
    have hfun_eq : (fun ω ↦ movingMax (fun k ↦ V k ω) i) =
        (fun p : Fin 2 → ℝ ↦ max (p 0) (p 1)) ∘
          ((fun q : ℝ × ℝ ↦ (![q.1, q.2] : Fin 2 → ℝ)) ∘
            fun ω ↦ (V i ω, V (i + 1) ω)) := by
      ext ω
      simp [movingMax_def]
    rw [hfun_eq, ← AEMeasurable.map_map_of_aemeasurable hmeas_max.aemeasurable
      (hpair_meas.comp_aemeasurable hae_pair),
      ← AEMeasurable.map_map_of_aemeasurable hpair_meas.aemeasurable hae_pair,
      hprod, ← heq_pi]
  have hcdfU : ∀ x : ℝ, cdf μU x = (cdf μV x) ^ 2 := by
    intro x
    have hprobU : IsProbabilityMeasure μU :=
      (hlawU 0).isProbabilityMeasure_iff.mp hP
    have hmap_apply : μU (Iic x) =
        (Measure.pi fun _ : Fin 2 ↦ μV) ((fun p : Fin 2 → ℝ ↦ max (p 0) (p 1)) ⁻¹' Iic x) :=
      Measure.map_apply hmeas_max measurableSet_Iic
    rw [cdf_eq_real, Measure.real, hmap_apply]
    have hpre : (fun p : Fin 2 → ℝ ↦ max (p 0) (p 1)) ⁻¹' Iic x =
        Set.univ.pi ![Iic x, Iic x] := by
      ext p
      simp [Fin.forall_fin_two]
    rw [hpre, Measure.pi_pi, Fin.prod_univ_two, sq, cdf_eq_real]
    simp [Measure.real, ENNReal.toReal_mul]
  rw [hasExtremalIndex_iff]
  refine ⟨hP, hlawU, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro τ hτ u hsurv
  have hcdf_lim : Tendsto (fun n : ℕ ↦ cdf μU (u n)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ survivalFun μU (u n)) atTop (𝓝 0) := by
      have hmul := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul hsurv
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      change ((n : ℝ))⁻¹ * ((n : ℝ) * survivalFun μU (u n)) = survivalFun μU (u n)
      field_simp [hnne]
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub h0
    rw [sub_zero] at h1
    refine h1.congr fun n ↦ ?_
    rw [survivalFun_def, sub_sub_cancel]
  have hcdfV_lim : Tendsto (fun n : ℕ ↦ cdf μV (u n)) atTop (𝓝 1) := by
    have hsq : Tendsto (fun n : ℕ ↦ (cdf μV (u n)) ^ 2) atTop (𝓝 1) :=
      hcdf_lim.congr fun n ↦ hcdfU (u n)
    have hsqrt := hsq.sqrt
    rw [Real.sqrt_one] at hsqrt
    refine hsqrt.congr fun n ↦ ?_
    exact Real.sqrt_sq (cdf_nonneg μV (u n))
  have hsurvV : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 - cdf μV (u n))) atTop (𝓝 (τ / 2)) := by
    have hdiv := hsurv.div (tendsto_const_nhds (x := (1 : ℝ)).add hcdfV_lim) (by norm_num)
    have h11 : τ / (1 + 1) = τ / 2 := by ring
    rw [h11] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hcdfV_lim.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    change ((n : ℝ) * survivalFun μU (u n)) / (1 + cdf μV (u n)) =
      (n : ℝ) * (1 - cdf μV (u n))
    rw [survivalFun_def, hcdfU]
    have hne : 1 + cdf μV (u n) ≠ 0 := by linarith
    field_simp [hne]
    ring
  have hpowV : Tendsto (fun n : ℕ ↦ (cdf μV (u n)) ^ (n + 1)) atTop (𝓝 (Real.exp (-(τ / 2)))) := by
    have hpow_n := (tendsto_pow_exp_neg_iff_tendsto_mul_one_sub
      (Eventually.of_forall fun n ↦ ⟨cdf_nonneg μV (u n), cdf_le_one μV (u n)⟩)).mpr hsurvV
    have hmul := hpow_n.mul hcdfV_lim
    rw [mul_one] at hmul
    refine hmul.congr fun n ↦ ?_
    rw [pow_succ]
  have hpowV_shift :
      Tendsto (fun n : ℕ ↦ (cdf μV (u (n + 1))) ^ (n + 2)) atTop (𝓝 (Real.exp (-(τ / 2)))) :=
    (tendsto_add_atTop_iff_nat 1).mpr hpowV
  have hhalf : -(1 / 2 : ℝ) * τ = -(τ / 2) := by ring
  rw [hhalf]
  refine hpowV_shift.congr fun n ↦ ?_
  let _ : Nonempty (Fin (n + 2)) := ⟨0⟩
  have hev : {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun i ↦ movingMax (fun k ↦ V k ω) i) ≤ u (n + 1)} =
      {ω | (Finset.univ.sup' Finset.univ_nonempty fun r : Fin (n + 2) ↦ V r ω) ≤ u (n + 1)} := by
    ext ω
    simp [finset_sup'_movingMax_eq, Finset.sup'_le_iff, Fin.forall_iff]
  rw [hev, TauCeti.Probability.measureReal_setOf_max_le_iid (hindep.precomp Fin.val_injective)
    (fun r : Fin (n + 2) ↦ hlaw r) (u (n + 1)), Fintype.card_fin]

private lemma measure_sup'_eq_const_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → ℝ} {μ : Measure ℝ} [NullSingletonClass μ]
    (hlaw : ∀ i : ℕ, HasLaw (V i) μ P) (s : Finset ℕ) (hs : s.Nonempty) (x : ℝ) :
    P {ω | s.sup' hs (fun i ↦ V i ω) = x} = 0 := by
  have hsub : {ω | s.sup' hs (fun i ↦ V i ω) = x} ⊆ ⋃ i ∈ s, {ω | V i ω = x} := by
    intro ω hω
    obtain ⟨i, his, hi⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ V i ω)
    exact mem_iUnion₂.mpr ⟨i, his, hi.symm.trans hω⟩
  refine measure_mono_null hsub (measure_biUnion_null_iff s.countable_toSet |>.mpr fun i _ ↦ ?_)
  have hpre : {ω | V i ω = x} = V i ⁻¹' {x} := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hlaw i).aemeasurable (measurableSet_singleton x),
    (hlaw i).map_eq, measure_singleton]

private lemma measureReal_sup'_lt_eq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → ℝ} {μ : Measure ℝ} [NullSingletonClass μ]
    (hlaw : ∀ i : ℕ, HasLaw (V i) μ P) (s : Finset ℕ) (hs : s.Nonempty) (x : ℝ) :
    P.real {ω | s.sup' hs (fun i ↦ V i ω) < x} = P.real {ω | s.sup' hs (fun i ↦ V i ω) ≤ x} := by
  have hae : ({ω | s.sup' hs (fun i ↦ V i ω) < x} : Set Ω) =ᵐ[P]
      {ω | s.sup' hs (fun i ↦ V i ω) ≤ x} := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null
        (fun ω ⟨h1, h2⟩ ↦ (h2 (mem_ofPred_eq.mpr (mem_ofPred_eq.mp h1).le)).elim)
        (measure_sup'_eq_const_zero hlaw s hs x),
      measure_mono_null (fun ω ⟨h1, h2⟩ ↦ le_antisymm h1 (not_lt.mp h2))
        (measure_sup'_eq_const_zero hlaw s hs x)⟩
  rw [Measure.real, Measure.real, measure_congr hae]

/-- Probability-space block-maxima limit for i.i.d. exponential variables $V_i$ with mean
`lam > 0`: $\lim_{n\to\infty} \mathbb{P}(\max_{0 \le i \le n} V_i < \lambda(y + \log(n+1)))
= e^{-e^{-y}}$. -/
theorem tendsto_prob_blockMax_exp {Ω : Type*} [MeasurableSpace Ω]
    {V : ℕ → Ω → ℝ} {P : Measure Ω}
    {lam : ℝ} (hlam : 0 < lam)
    (hindep : iIndepFun V P) (hlaw : ∀ i : ℕ, HasLaw (V i) (expMeasure lam⁻¹) P) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ V i ω) < lam * (y + Real.log (n + 1 : ℕ))})
      atTop (𝓝 (Real.exp (-Real.exp (-y)))) := by
  have hlim := (tendsto_add_atTop_iff_nat 1).mpr (tendsto_blockMax_exp hlam y)
  refine hlim.congr fun n ↦ ?_
  rw [measureReal_sup'_lt_eq_le hlaw]
  let _ : Nonempty (Fin (n + 1)) := ⟨0⟩
  have hev : {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ V i ω) ≤
        lam * (y + Real.log (n + 1 : ℕ))} =
      {ω | (Finset.univ.sup' Finset.univ_nonempty fun r : Fin (n + 1) ↦ V r ω) ≤
        lam * (y + Real.log (n + 1 : ℕ))} := by
    ext ω
    simp [Finset.sup'_le_iff, Fin.forall_iff]
  rw [hev, TauCeti.Probability.measureReal_setOf_max_le_iid (hindep.precomp Fin.val_injective)
    (fun r : Fin (n + 1) ↦ hlaw r), Fintype.card_fin, expMeanCDF_eq_cdf_expMeasure hlam]

/-- Probability-space block-maxima limit for `movingMax V` at the quantile threshold
$\lambda(y + \log(n+1))$ (calibrated to $F_V$): because $\max_{0 \le i \le n} U_i =
\max_{0 \le i \le n+1} V_i$, the limit is $e^{-e^{-y}}$ rather than $e^{-(1/2)e^{-y}}$. -/
theorem tendsto_prob_blockMax_movingMax_exp_same_thresh {Ω : Type*} [MeasurableSpace Ω]
    {V : ℕ → Ω → ℝ} {P : Measure Ω}
    {lam : ℝ} (hlam : 0 < lam)
    (hindep : iIndepFun V P) (hlaw : ∀ i : ℕ, HasLaw (V i) (expMeasure lam⁻¹) P) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ movingMax (fun k ↦ V k ω) i) < lam * (y + Real.log (n + 1 : ℕ))})
      atTop (𝓝 (Real.exp (-Real.exp (-y)))) := by
  have hcdf_lim : Tendsto (fun n : ℕ ↦ cdf (expMeasure lam⁻¹)
      (lam * (y + Real.log ((n + 1 : ℕ) : ℝ)))) atTop (𝓝 1) := by
    have harg : Tendsto (fun n : ℕ ↦ lam * (y + Real.log ((n + 1 : ℕ) : ℝ))) atTop atTop :=
      ((tendsto_const_nhds (x := y)).add_atTop (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))).const_mul_atTop hlam
    exact (tendsto_cdf_atTop (expMeasure lam⁻¹)).comp harg
  have hmul := ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_blockMax_exp hlam y)).mul hcdf_lim
  rw [mul_one] at hmul
  refine hmul.congr fun n ↦ ?_
  have hs_eq : {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun i ↦ movingMax (fun k ↦ V k ω) i) < lam * (y + Real.log (n + 1 : ℕ))} =
      {ω | (Finset.range (n + 2)).sup' Finset.nonempty_range_add_one
      (fun i ↦ V i ω) < lam * (y + Real.log (n + 1 : ℕ))} := by
    ext ω
    simp [finset_sup'_movingMax_eq]
  rw [hs_eq, measureReal_sup'_lt_eq_le hlaw]
  let _ : Nonempty (Fin (n + 2)) := ⟨0⟩
  have hev : {ω | (Finset.range (n + 2)).sup' Finset.nonempty_range_add_one (fun i ↦ V i ω) ≤
        lam * (y + Real.log (n + 1 : ℕ))} =
      {ω | (Finset.univ.sup' Finset.univ_nonempty fun r : Fin (n + 2) ↦ V r ω) ≤
        lam * (y + Real.log (n + 1 : ℕ))} := by
    ext ω
    simp [Finset.sup'_le_iff, Fin.forall_iff]
  rw [hev, TauCeti.Probability.measureReal_setOf_max_le_iid (hindep.precomp Fin.val_injective)
    (fun r : Fin (n + 2) ↦ hlaw r), Fintype.card_fin, pow_succ, expMeanCDF_eq_cdf_expMeasure hlam]
  push_cast
  rfl

/-- When normalized by the marginal quantile $\lambda(y + \log(2(n+1)))$ of $U_i$, the block
maximum of `movingMax V` exhibits the extremal index factor $\theta = 1/2$:
$\lim_{n\to\infty} \mathbb{P}(\max_{0 \le i \le n} U_i < \lambda(y + \log(2(n+1)))) =
e^{-(1/2)e^{-y}}$. -/
theorem tendsto_prob_blockMax_movingMax_exp_quantile {Ω : Type*} [MeasurableSpace Ω]
    {V : ℕ → Ω → ℝ} {P : Measure Ω}
    {lam : ℝ} (hlam : 0 < lam)
    (hindep : iIndepFun V P) (hlaw : ∀ i : ℕ, HasLaw (V i) (expMeasure lam⁻¹) P) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ movingMax (fun k ↦ V k ω) i) < lam * (y + Real.log (2 * (n + 1 : ℕ)))})
      atTop (𝓝 (Real.exp (-(1 / 2 : ℝ) * Real.exp (-y)))) := by
  have hy' : -(1 / 2 : ℝ) * Real.exp (-y) = -Real.exp (-(y + Real.log 2)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log 2), Real.exp_log (by norm_num)]
    ring
  rw [hy']
  have h1 := tendsto_prob_blockMax_movingMax_exp_same_thresh hlam hindep hlaw (y + Real.log 2)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with n _
  have hlog : y + Real.log 2 + Real.log ((n + 1 : ℕ) : ℝ) =
      y + Real.log (2 * ((n + 1 : ℕ) : ℝ)) := by
    rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr (Nat.succ_pos n)).ne']
    ring
  rw [hlog]

/-- Probability-space Peaks-over-Threshold conditional limit for i.i.d. exponential variables
$V_n$ with mean `lam > 0`:
$\lim_{g \to \infty} \mathbb{P}(V_n - g \le y \mid g < V_n) = 1 - e^{-y/\lambda}$ for `y ≥ 0`. -/
theorem tendsto_prob_pot_exp {Ω : Type*} [MeasurableSpace Ω]
    {V : ℕ → Ω → ℝ} {P : Measure Ω}
    {lam : ℝ} (hlam : 0 < lam) (hlaw : ∀ i : ℕ, HasLaw (V i) (expMeasure lam⁻¹) P)
    (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun g : ℝ ↦ (P[| {ω | g < V n ω}]).real {ω | V n ω - g ≤ y})
      atTop (𝓝 (1 - Real.exp (-y / lam))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with g hg
  have hgt_eq : P {ω | g < V n ω} = (expMeasure lam⁻¹) (Ioi g) := by
    have hpre : {ω | g < V n ω} = V n ⁻¹' Ioi g := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hlaw n).aemeasurable measurableSet_Ioi,
      (hlaw n).map_eq]
  have hinter_eq : P ({ω | g < V n ω} ∩ {ω | V n ω - g ≤ y}) =
      (expMeasure lam⁻¹) (Ioi g ∩ Iic (y + g)) := by
    have hpre : {ω | g < V n ω} ∩ {ω | V n ω - g ≤ y} = V n ⁻¹' (Ioi g ∩ Iic (y + g)) := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ioi, mem_Iic]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
    rw [hpre, ← Measure.map_apply_of_aemeasurable (hlaw n).aemeasurable
      (measurableSet_Ioi.inter measurableSet_Iic), (hlaw n).map_eq]
  have hae_gt : NullMeasurableSet {ω | g < V n ω} P := by
    have hpre : {ω | g < V n ω} = V n ⁻¹' Ioi g := rfl
    rw [hpre]
    exact (hlaw n).aemeasurable.nullMeasurableSet_preimage measurableSet_Ioi
  have hcond : (P[| {ω | g < V n ω}]).real {ω | V n ω - g ≤ y} =
      (P.real {ω | g < V n ω})⁻¹ * P.real ({ω | g < V n ω} ∩ {ω | V n ω - g ≤ y}) := by
    rw [Measure.real, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply₀' hae_gt, Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  rw [hcond, Measure.real, Measure.real, hgt_eq, hinter_eq]
  have hdiff : Ioi g ∩ Iic (y + g) = Ioi g \ Ioi (y + g) := by
    ext x
    rw [Set.mem_inter_iff, Set.mem_sdiff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, not_lt.mpr h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, not_lt.mp h2⟩⟩
  have hsub : Ioi (y + g) ⊆ Ioi g := Ioi_subset_Ioi (by linarith)
  have hr : 0 < lam⁻¹ := inv_pos.mpr hlam
  let _ : IsProbabilityMeasure (expMeasure lam⁻¹) := isProbabilityMeasure_expMeasure hr
  have hIoi_g : (expMeasure lam⁻¹).real (Ioi g) = Real.exp (-lam⁻¹ * g) := by
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure hr g,
      ite_eq_left_iff.mpr (fun h ↦ (h hg).elim)]
    ring_nf
  have hIoi_yg : (expMeasure lam⁻¹).real (Ioi (y + g)) = Real.exp (-lam⁻¹ * (y + g)) := by
    rw [TauCeti.Probability.measureReal_Ioi_expMeasure hr (y + g),
      ite_eq_left_iff.mpr (fun h ↦ (h (by linarith)).elim)]
    ring_nf
  rw [hdiff, measure_sdiff hsub measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _), eq_comm]
  change ((expMeasure lam⁻¹).real (Ioi g))⁻¹ *
      ((expMeasure lam⁻¹).real (Ioi g) - (expMeasure lam⁻¹).real (Ioi (y + g))) =
      1 - Real.exp (-y / lam)
  rw [hIoi_g, hIoi_yg]
  have hexp_pos : 0 < Real.exp (-lam⁻¹ * g) := Real.exp_pos _
  have hsplit : Real.exp (-lam⁻¹ * (y + g)) = Real.exp (-y / lam) * Real.exp (-lam⁻¹ * g) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  field_simp [hexp_pos.ne']

/-- Probability-space Peaks-over-Threshold conditional limit for the moving-maximum process
$U_n = \max(V_n, V_{n+1})$: the extremal index $\theta = 1/2$ does not appear in the PoT limit,
which remains $1 - e^{-y/\lambda}$. -/
theorem tendsto_prob_pot_movingMax_exp {Ω : Type*} [MeasurableSpace Ω]
    {V : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ} (hlam : 0 < lam)
    (hindep : iIndepFun V P) (hlaw : ∀ i : ℕ, HasLaw (V i) (expMeasure lam⁻¹) P)
    (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Tendsto (fun g : ℝ ↦
        (P[| {ω | g < movingMax (fun k ↦ V k ω) n}]).real
          {ω | movingMax (fun k ↦ V k ω) n - g ≤ y})
      atTop (𝓝 (1 - Real.exp (-y / lam))) := by
  refine (tendsto_pot_movingMax_exp hlam hy).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with g hg
  let _ : IsProbabilityMeasure (expMeasure lam⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hlam)
  have hcomp_le (x : ℝ) :
      P.real {ω | movingMax (fun k ↦ V k ω) n ≤ x} = (expMeanCDF lam x) ^ 2 := by
    have hev : {ω | movingMax (fun k ↦ V k ω) n ≤ x} =
        {ω | V n ω ≤ x} ∩ {ω | V (n + 1) ω ≤ x} := by
      ext ω
      simp [movingMax_def]
    have hind2 : IndepFun (V n) (V (n + 1)) P := hindep.indepFun (by omega)
    have hind_sets := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind2)
      (Iic x) (Iic x) measurableSet_Iic measurableSet_Iic
    have hpre1 : V n ⁻¹' Iic x = {ω | V n ω ≤ x} := rfl
    have hpre2 : V (n + 1) ⁻¹' Iic x = {ω | V (n + 1) ω ≤ x} := rfl
    rw [hpre1, hpre2] at hind_sets
    have hmeas1 : P {ω | V n ω ≤ x} = (expMeasure lam⁻¹) (Iic x) := by
      rw [← hpre1, ← Measure.map_apply_of_aemeasurable (hlaw n).aemeasurable measurableSet_Iic,
        (hlaw n).map_eq]
    have hmeas2 : P {ω | V (n + 1) ω ≤ x} = (expMeasure lam⁻¹) (Iic x) := by
      rw [← hpre2,
        ← Measure.map_apply_of_aemeasurable (hlaw (n + 1)).aemeasurable measurableSet_Iic,
        (hlaw (n + 1)).map_eq]
    rw [hev, Measure.real, hind_sets, hmeas1, hmeas2, ENNReal.toReal_mul, ← sq]
    have hcdf : ((expMeasure lam⁻¹) (Iic x)).toReal = expMeanCDF lam x := by
      rw [expMeanCDF_eq_cdf_expMeasure hlam, cdf_eq_real]
      rfl
    rw [hcdf]
  have hmeas_mv : AEMeasurable (fun ω ↦ movingMax (fun k ↦ V k ω) n) P :=
    (hlaw n).aemeasurable.sup (hlaw (n + 1)).aemeasurable
  have hae_gt : NullMeasurableSet {ω | g < movingMax (fun k ↦ V k ω) n} P := by
    have hpre : {ω | g < movingMax (fun k ↦ V k ω) n} =
        (fun ω ↦ movingMax (fun k ↦ V k ω) n) ⁻¹' Ioi g := rfl
    rw [hpre]
    exact hmeas_mv.nullMeasurableSet_preimage measurableSet_Ioi
  have hcond :
      (P[| {ω | g < movingMax (fun k ↦ V k ω) n}]).real
          {ω | movingMax (fun k ↦ V k ω) n - g ≤ y} =
        (P.real {ω | g < movingMax (fun k ↦ V k ω) n})⁻¹ *
          P.real ({ω | g < movingMax (fun k ↦ V k ω) n} ∩
            {ω | movingMax (fun k ↦ V k ω) n - g ≤ y}) := by
    rw [Measure.real, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply₀' hae_gt, Set.inter_comm, ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  have hm_le : NullMeasurableSet {ω | movingMax (fun k ↦ V k ω) n ≤ g} P := by
    have hpre : {ω | movingMax (fun k ↦ V k ω) n ≤ g} =
        (fun ω ↦ movingMax (fun k ↦ V k ω) n) ⁻¹' Iic g := rfl
    rw [hpre]
    exact hmeas_mv.nullMeasurableSet_preimage measurableSet_Iic
  have hprob_gt : P.real {ω | g < movingMax (fun k ↦ V k ω) n} =
      1 - (expMeanCDF lam g) ^ 2 := by
    have hcompl : {ω | g < movingMax (fun k ↦ V k ω) n} =
        {ω | movingMax (fun k ↦ V k ω) n ≤ g}ᶜ := by
      ext ω; simp [not_le]
    have huniv : P.real Set.univ = 1 := by simp [Measure.real, measure_univ]
    rw [hcompl, measureReal_compl₀ hm_le, huniv, hcomp_le g]
  have hprob_inter :
      P.real ({ω | g < movingMax (fun k ↦ V k ω) n} ∩
          {ω | movingMax (fun k ↦ V k ω) n - g ≤ y}) =
        (expMeanCDF lam (y + g)) ^ 2 - (expMeanCDF lam g) ^ 2 := by
    have hdiff : {ω | g < movingMax (fun k ↦ V k ω) n} ∩
          {ω | movingMax (fun k ↦ V k ω) n - g ≤ y} =
        {ω | movingMax (fun k ↦ V k ω) n ≤ y + g} \
          {ω | movingMax (fun k ↦ V k ω) n ≤ g} := by
      ext ω
      rw [Set.mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, mem_ofPred_eq,
        mem_ofPred_eq, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, not_le.mpr h1⟩,
        fun ⟨h1, h2⟩ ↦ ⟨not_le.mp h2, by linarith⟩⟩
    have hsub : {ω | movingMax (fun k ↦ V k ω) n ≤ g} ⊆
        {ω | movingMax (fun k ↦ V k ω) n ≤ y + g} := fun _ h ↦
      le_trans (mem_ofPred_eq.mp h) (by linarith)
    rw [hdiff, Measure.real, measure_sdiff hsub hm_le (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]
    change P.real {ω | movingMax (fun k ↦ V k ω) n ≤ y + g} -
      P.real {ω | movingMax (fun k ↦ V k ω) n ≤ g} = _
    rw [hcomp_le (y + g), hcomp_le g]
  rw [hcond, hprob_gt, hprob_inter, div_eq_inv_mul]

end MovingMaxExample

end

end Papers.arxiv_2411_14297
