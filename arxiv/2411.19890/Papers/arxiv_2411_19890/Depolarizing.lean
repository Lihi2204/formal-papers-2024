module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Belzig, Li Gao, Graeme Smith, Peixue
   Wu, "Reverse-Type Data Processing Inequality", arXiv:2411.19890v3,
   https://arxiv.org/abs/2411.19890, DOI: https://doi.org/10.1007/s00220-025-05474-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19890.Defs
public import Papers.arxiv_2411_19890.Channels
public import Papers.arxiv_2411_19890.ComparisonCriteria
public import Papers.arxiv_2411_19890.QubitBkm
public import Papers.arxiv_2411_19890.QubitChannelBkm
public import PaperLib.Analysis.Matrix.SchattenNorm

import PaperLib.InformationTheory.QuantumChannel.BkmMetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Entropy

/-!
# Relative Expansion and Contraction for Depolarizing Channels (`arXiv:2411.19890v3`)

Formalization of Section 5.1, Remark 3.4, Table 1 rows 1–2, and Proposition 5.4 (counterexample
and sharp `1 / 2`-factor repair) for $d$-dimensional and qubit depolarizing channels.

## Source correspondence

- `Final.tex:202-204` (`Table 1`, rows 1–2): `le_relExpansionCoeff_depolarizing`,
  `relContractionCoeff_depolarizing_le`, `relExpansionCoeff_depolarizing_fin_two`,
  `relContractionCoeff_depolarizing_fin_two`.
- `Final.tex:434-441` (`Remark 3.4`): `depolarizing_fin_two_fixed_maxMixed_pos`.
- `Final.tex:830-855`: `depolarizingChannel_loewner`,
  `relativeEntropy_depolarizing_bounds`, `le_relExpansionCoeff_depolarizing`,
  `relContractionCoeff_depolarizing_le`.
- `Final.tex:858-888`: `depolarizingChannel_blochState`,
  `relExpansionCoeff_depolarizing_fin_two`, `relContractionCoeff_depolarizing_fin_two`,
  `relExpansionCoeff_depolarizing_fin_two_of_lt`,
  `relContractionCoeff_depolarizing_fin_two_of_lt`.
- `Final.tex:890-894` (`Remark 5.3`): `contractionCoeff_depolarizing_le`,
  `contractionCoeff_depolarizing_lt_one_sub`, `contractionCoeff_depolarizing_fin_two`.
- `Final.tex:919-924` (`Proposition 5.4`): `prop_five_three_counterexample`,
  `prop_five_three_repaired`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory Set Topology
open scoped ComplexOrder ENNReal Matrix MatrixOrder

namespace Papers.arxiv_2411_19890

section Helpers

private lemma lintegral_Ioo_of_hasDerivAt {f F : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (f t) t) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f t) = ENNReal.ofReal (F 1 - F 0) := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hF t (by simpa [Set.uIcc_of_le zero_le_one] using ht))
    (hf_cont.intervalIntegrable_of_Icc zero_le_one)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hf_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun t ht ↦ hf_nn t ⟨ht.1.le, ht.2⟩)),
    ← intervalIntegral.integral_of_le zero_le_one, hFTC]

private lemma lintegral_Ioo_one_sub :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - t) = ENNReal.ofReal (1 / 2) := by
  have h := lintegral_Ioo_of_hasDerivAt ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id)
    (fun _ ht ↦ sub_nonneg.mpr ht.2) fun t _ ↦ by
      simpa using (hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2)
  norm_num at h; exact h

private lemma lintegral_Ioo_inv_one_add :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 + t)⁻¹) = ENNReal.ofReal (Real.log 2) := by
  have h := lintegral_Ioo_of_hasDerivAt
    (((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).inv₀ fun _ ht ↦ by
      dsimp; linarith [ht.1]) (fun _ ht ↦ inv_nonneg.mpr (by dsimp; linarith [ht.1]))
    fun t ht ↦ by simpa using ((hasDerivAt_id' t).const_add 1).log (by linarith [ht.1])
  simpa [one_add_one_eq_two, Real.log_one] using h

private lemma fin3_dot_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three, ← sq]; positivity

private lemma fin3_dot_pos {v : Fin 3 → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  refine lt_of_le_of_ne (fin3_dot_nonneg v) fun h0 ↦ hv ?_
  have hsum : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using h0.symm
  ext i; fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private lemma smul_dot_self (a : ℝ) (v : Fin 3 → ℝ) : (a • v) ⬝ᵥ (a • v) = a ^ 2 * (v ⬝ᵥ v) := by
  simp [smul_dotProduct, dotProduct_smul, sq, mul_assoc]

private lemma exists_lt_of_ofReal_lt {x : ℝ≥0∞} {a : ℝ} (ha : 0 ≤ a) (h : ENNReal.ofReal a < x) :
    ∃ c : ℝ, a < c ∧ ENNReal.ofReal c ≤ x := by
  by_cases htop : x = ⊤
  · exact ⟨a + 1, by linarith, htop ▸ le_top⟩
  have h1 := ENNReal.toReal_strict_mono htop h; rw [ENNReal.toReal_ofReal ha] at h1
  exact ⟨(a + x.toReal) / 2, by linarith,
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq (ENNReal.ofReal_toReal htop)⟩

private lemma exists_lt_of_lt_ofReal {x : ℝ≥0∞} {a : ℝ} (ha : 0 < a) (h : x < ENNReal.ofReal a) :
    ∃ c : ℝ, 0 < c ∧ c < a ∧ x ≤ ENNReal.ofReal c := by
  have hntop : x ≠ ⊤ := ne_top_of_lt h
  have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal ha.le] at h1
  exact ⟨max (a / 2) ((x.toReal + a) / 2), lt_of_lt_of_le (half_pos ha) (le_max_left _ _),
    max_lt (by linarith) (by linarith), (ENNReal.ofReal_toReal hntop).symm.trans_le
      (ENNReal.ofReal_le_ofReal (le_trans (by linarith [@ENNReal.toReal_nonneg x])
        (le_max_right _ _)))⟩

end Helpers

/-! ### Section 5.1 and Remark 5.3: $d$-Dimensional Depolarizing Channels -/

section DimDepolarizing

private lemma depolarizing_denom_pos (m : Type*) [Fintype m] [Nonempty m] {p : ℝ} (hp : p < 1) :
    0 < 1 - ((Fintype.card m : ℝ) - 1) / Fintype.card m * p := by
  have hd : (1 : ℝ) ≤ Fintype.card m := Nat.one_le_cast.mpr Fintype.card_pos
  have hf : ((Fintype.card m : ℝ) - 1) / Fintype.card m < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  nlinarith [div_nonneg (sub_nonneg.mpr hd) (by linarith : (0 : ℝ) ≤ Fintype.card m)]

private lemma depolarizingChannel_of_trace_zero {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) {X : Matrix m m ℂ} (hX : X.trace = 0) :
    depolarizingChannel m p hp X = ((1 - p : ℝ) : ℂ) • X := by
  rw [depolarizingChannel_apply, hX, zero_smul, smul_zero, add_zero, Complex.coe_smul]

/-- **Proposition 5.1 (Loewner comparison)** (`Final.tex:841-843`): for $0 < p_2 < p_1 < 1$ and
any density matrix $\omega$,
$\frac{1 - \frac{d - 1}{d} p_1}{1 - \frac{d - 1}{d} p_2} \mathcal{D}_{p_2}(\omega) \le
\mathcal{D}_{p_1}(\omega) \le \frac{p_1}{p_2} \mathcal{D}_{p_2}(\omega)$. -/
theorem depolarizingChannel_loewner {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂_pos : 0 < p₂) (hp₂₁ : p₂ < p₁) (hp₁_lt : p₁ < 1)
    {ω : Matrix m m ℂ} (hω : ω.IsDensityMatrix) :
    let d : ℝ := Fintype.card m
    ((1 - (d - 1) / d * p₁) / (1 - (d - 1) / d * p₂)) • depolarizingChannel m p₂ hp₂ ω ≤
      depolarizingChannel m p₁ hp₁ ω ∧
    depolarizingChannel m p₁ hp₁ ω ≤ (p₁ / p₂) • depolarizingChannel m p₂ hp₂ ω := by
  intro d; have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have ha₂_pos : 0 < 1 - (d - 1) / d * p₂ := depolarizing_denom_pos m (hp₂₁.trans hp₁_lt)
  have hsub : 1 - (d - 1) / d * p₂ = (d - d * p₂ + p₂) / d := by field_simp [hd_pos.ne']; ring
  have hden : d - d * p₂ + p₂ ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hsub; linarith
  let c₁ := (1 - (d - 1) / d * p₁) / (1 - (d - 1) / d * p₂)
  let e := (p₁ - p₂) / (d * (1 - (d - 1) / d * p₂))
  have hc₁_eq : c₁ = (d - (d - 1) * p₁) / (d - d * p₂ + p₂) := by
    dsimp [c₁]; rw [hsub]; field_simp [hd_pos.ne', hden]
  have he_eq : e = (p₁ - p₂) / (d - d * p₂ + p₂) := by
    dsimp [e]; rw [hsub]; field_simp [hd_pos.ne', hden]
  refine ⟨Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
  · have hc_ω : 1 - p₁ = c₁ * (1 - p₂) - e := by
      rw [hc₁_eq, he_eq, div_mul_eq_mul_div, ← sub_div, eq_div_iff hden]; ring
    have hc_id : p₁ / d = c₁ * (p₂ / d) + e := by
      rw [hc₁_eq, he_eq, div_mul_div_comm, ← mul_div_mul_right (p₁ - p₂) _ hd_pos.ne',
        ← add_div, div_eq_div_iff hd_pos.ne' (mul_ne_zero hden hd_pos.ne')]; ring
    rw [show depolarizingChannel m p₁ hp₁ ω - c₁ • depolarizingChannel m p₂ hp₂ ω =
        e • ((1 : Matrix m m ℂ) - ω) by
      simp only [depolarizingChannel_apply, hω.trace, one_smul]
      change ((1 - p₁) • ω + (p₁ / d) • (1 : Matrix m m ℂ)) -
        c₁ • ((1 - p₂) • ω + (p₂ / d) • 1) = e • (1 - ω); rw [hc_ω, hc_id]; module]
    exact (Matrix.le_iff.mp hω.le_one).smul (div_nonneg (sub_nonneg.mpr hp₂₁.le) (by positivity))
  · have hc_ω : 1 - p₁ = (p₁ / p₂) * (1 - p₂) - (p₁ - p₂) / p₂ := by
      rw [div_mul_eq_mul_div, ← sub_div, eq_div_iff hp₂_pos.ne']; ring
    have hc_id : (p₁ / p₂) * (p₂ / d) = p₁ / d := by field_simp [hp₂_pos.ne', hd_pos.ne']
    rw [show (p₁ / p₂) • depolarizingChannel m p₂ hp₂ ω - depolarizingChannel m p₁ hp₁ ω =
        ((p₁ - p₂) / p₂) • ω by
      simp only [depolarizingChannel_apply, hω.trace, one_smul]
      change (p₁ / p₂) • ((1 - p₂) • ω + (p₂ / d) • (1 : Matrix m m ℂ)) -
        ((1 - p₁) • ω + (p₁ / d) • 1) = ((p₁ - p₂) / p₂) • ω; rw [hc_ω, ← hc_id]; module]
    exact hω.posSemidef.smul (div_nonneg (sub_nonneg.mpr hp₂₁.le) hp₂_pos.le)

private lemma bkmMetric_depolarizing_bounds {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂_pos : 0 < p₂) (hp₂₁ : p₂ < p₁) (hp₁_lt : p₁ < 1)
    {ω X : Matrix m m ℂ} (hω : ω.IsDensityMatrix) (hX : X.trace = 0) :
    ENNReal.ofReal (((1 - p₁) / (1 - p₂)) ^ 2 * (p₂ / p₁)) *
        Matrix.bkmMetric (depolarizingChannel m p₂ hp₂ ω) (depolarizingChannel m p₂ hp₂ X) ≤
      Matrix.bkmMetric (depolarizingChannel m p₁ hp₁ ω) (depolarizingChannel m p₁ hp₁ X) ∧
    Matrix.bkmMetric (depolarizingChannel m p₁ hp₁ ω) (depolarizingChannel m p₁ hp₁ X) ≤
      ENNReal.ofReal (((1 - p₁) / (1 - p₂)) ^ 2 *
          ((1 - ((Fintype.card m : ℝ) - 1) / Fintype.card m * p₂) /
            (1 - ((Fintype.card m : ℝ) - 1) / Fintype.card m * p₁))) *
        Matrix.bkmMetric (depolarizingChannel m p₂ hp₂ ω) (depolarizingChannel m p₂ hp₂ X) := by
  let d : ℝ := Fintype.card m; let a₁ := 1 - (d - 1) / d * p₁; let a₂ := 1 - (d - 1) / d * p₂
  have ha₁ : 0 < a₁ := depolarizing_denom_pos m hp₁_lt
  have ha₂ : 0 < a₂ := depolarizing_denom_pos m (hp₂₁.trans hp₁_lt)
  have hbkm (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
      Matrix.bkmMetric (depolarizingChannel m p hp ω) (depolarizingChannel m p hp X) =
        ENNReal.ofReal ((1 - p) ^ 2) * Matrix.bkmMetric (depolarizingChannel m p hp ω) X := by
    rw [depolarizingChannel_of_trace_zero p hp hX, Matrix.bkmMetric_smul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hp.2)]
  obtain ⟨hlo, hhi⟩ := depolarizingChannel_loewner hp₁ hp₂ hp₂_pos hp₂₁ hp₁_lt hω
  have hdm₁ := (depolarizingChannel m p₁ hp₁).map_isDensityMatrix hω
  have hdm₂ := (depolarizingChannel m p₂ hp₂).map_isDensityMatrix hω
  have hlo' : depolarizingChannel m p₂ hp₂ ω ≤ (a₂ / a₁) • depolarizingChannel m p₁ hp₁ ω := by
    have h := (Matrix.le_iff.mp hlo).smul (div_pos ha₂ ha₁).le
    rw [smul_sub, smul_smul, show a₂ / a₁ * (a₁ / a₂) = 1 by field_simp [ha₁.ne', ha₂.ne'],
      one_smul] at h; exact Matrix.le_iff.mpr h
  have hbase_lo : ENNReal.ofReal (p₂ / p₁) * Matrix.bkmMetric (depolarizingChannel m p₂ hp₂ ω) X ≤
      Matrix.bkmMetric (depolarizingChannel m p₁ hp₁ ω) X := by
    simpa [inv_div] using inv_mul_bkmMetric_le_of_le_smul hdm₁ hdm₂
      (div_pos (hp₂_pos.trans hp₂₁) hp₂_pos) hhi X
  have hbase_hi := bkmMetric_le_of_le_smul hdm₂.posSemidef hdm₁.posSemidef (div_pos ha₂ ha₁) hlo' X
  have hrew (c : ℝ) (hc : 0 < c) : ENNReal.ofReal ((1 - p₁) ^ 2) *
        (ENNReal.ofReal c * Matrix.bkmMetric (depolarizingChannel m p₂ hp₂ ω) X) =
      ENNReal.ofReal (((1 - p₁) / (1 - p₂)) ^ 2 * c) *
        Matrix.bkmMetric (depolarizingChannel m p₂ hp₂ ω) (depolarizingChannel m p₂ hp₂ X) := by
    rw [hbkm p₂ hp₂, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hc.le)]
    congr 2; field_simp [(sub_pos.mpr (hp₂₁.trans hp₁_lt)).ne']
  rw [hbkm p₁ hp₁]
  exact ⟨(hrew _ (div_pos hp₂_pos (hp₂_pos.trans hp₂₁))).symm ▸
      mul_le_mul_of_nonneg_left hbase_lo zero_le,
    (hrew _ (div_pos ha₂ ha₁)).symm ▸ mul_le_mul_of_nonneg_left hbase_hi zero_le⟩

private lemma relativeEntropy_le_of_bkmMetric_traceless {m : Type*} [Fintype m] [DecidableEq m]
    (N M : QuantumChannel m m) {c : ℝ} {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) (hkerN : LinearMap.ker (N σ).mulVecLin ≤ LinearMap.ker (N ρ).mulVecLin)
    (hkerM : LinearMap.ker (M σ).mulVecLin ≤ LinearMap.ker (M ρ).mulVecLin)
    (hbkm : ∀ ω X : Matrix m m ℂ, ω.IsDensityMatrix → X.trace = 0 →
      ENNReal.ofReal c * Matrix.bkmMetric (N ω) (N X) ≤ Matrix.bkmMetric (M ω) (M X)) :
    ((ENNReal.ofReal c : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (N ρ) (N σ) ≤
      Matrix.relativeEntropy (M ρ) (M σ) := by
  have hNρ := N.map_isDensityMatrix hρ; have hNσ := N.map_isDensityMatrix hσ
  have hMρ := M.map_isDensityMatrix hρ; have hMσ := M.map_isDensityMatrix hσ
  rw [hNρ.posSemidef.relativeEntropy_eq_lintegral_bkmMetric hNσ.posSemidef
      (hNρ.trace.trans hNσ.trace.symm) hkerN,
    hMρ.posSemidef.relativeEntropy_eq_lintegral_bkmMetric hMσ.posSemidef
      (hMρ.trace.trans hMσ.trace.symm) hkerM,
    ← EReal.coe_ennreal_mul, EReal.coe_ennreal_le_coe_ennreal_iff,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
  have hstep := hbkm ((1 - t) • σ + t • ρ) (ρ - σ) (hσ.convexComb hρ ⟨ht.1.le, ht.2.le⟩)
    (by rw [Matrix.trace_sub, hρ.trace, hσ.trace, sub_self])
  simp only [N.map_add, N.map_smul_real, M.map_add, M.map_smul_real, N.map_sub, M.map_sub] at hstep
  rw [mul_left_comm]; exact mul_le_mul_right hstep (ENNReal.ofReal (1 - t))

/-- **Proposition 5.1 (pointwise relative entropy bounds)** (`Final.tex:830-834`): for $0 < p_2
< p_1 < 1$ and density matrices $\rho, \sigma$,
$D(\mathcal{D}_{p_1}(\rho) \| \mathcal{D}_{p_1}(\sigma))$ lies between
$\left(\frac{1 - p_1}{1 - p_2}\right)^2 \frac{p_2}{p_1}
D(\mathcal{D}_{p_2}(\rho) \| \mathcal{D}_{p_2}(\sigma))$ and
$\left(\frac{1 - p_1}{1 - p_2}\right)^2 \frac{1 - \frac{d - 1}{d} p_2}{1 - \frac{d - 1}{d} p_1}
D(\mathcal{D}_{p_2}(\rho) \| \mathcal{D}_{p_2}(\sigma))$. -/
theorem relativeEntropy_depolarizing_bounds {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂_pos : 0 < p₂) (hp₂₁ : p₂ < p₁) (hp₁_lt : p₁ < 1)
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    let d : ℝ := Fintype.card m
    ((ENNReal.ofReal (((1 - p₁) / (1 - p₂)) ^ 2 * (p₂ / p₁)) : ℝ≥0∞) : EReal) *
        Matrix.relativeEntropy (depolarizingChannel m p₂ hp₂ ρ)
          (depolarizingChannel m p₂ hp₂ σ) ≤
      Matrix.relativeEntropy (depolarizingChannel m p₁ hp₁ ρ)
        (depolarizingChannel m p₁ hp₁ σ) ∧
    Matrix.relativeEntropy (depolarizingChannel m p₁ hp₁ ρ)
        (depolarizingChannel m p₁ hp₁ σ) ≤
      ((ENNReal.ofReal (((1 - p₁) / (1 - p₂)) ^ 2 *
          ((1 - (d - 1) / d * p₂) / (1 - (d - 1) / d * p₁))) : ℝ≥0∞) : EReal) *
        Matrix.relativeEntropy (depolarizingChannel m p₂ hp₂ ρ)
          (depolarizingChannel m p₂ hp₂ σ) := by
  intro d
  have hker (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp0 : 0 < p) :
      LinearMap.ker (depolarizingChannel m p hp σ).mulVecLin ≤
        LinearMap.ker (depolarizingChannel m p hp ρ).mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr (depolarizingChannel_posDef ⟨hp0, hp.2⟩ hσ).mulVec_injective]
    exact bot_le
  have hk₁ := hker p₁ hp₁ (hp₂_pos.trans hp₂₁); have hk₂ := hker p₂ hp₂ hp₂_pos
  let c₂ := ((1 - p₁) / (1 - p₂)) ^ 2 * ((1 - (d - 1) / d * p₂) / (1 - (d - 1) / d * p₁))
  have hc₂ : 0 < c₂ := mul_pos (sq_pos_of_pos (div_pos (sub_pos.mpr hp₁_lt)
    (sub_pos.mpr (hp₂₁.trans hp₁_lt)))) (div_pos (depolarizing_denom_pos m (hp₂₁.trans hp₁_lt))
      (depolarizing_denom_pos m hp₁_lt))
  have h2 := relativeEntropy_le_of_bkmMetric_traceless (depolarizingChannel m p₁ hp₁)
    (depolarizingChannel m p₂ hp₂) (c := c₂⁻¹) hρ hσ hk₁ hk₂ fun ω X hω hX ↦ by
      have h := mul_le_mul_of_nonneg_left
        (bkmMetric_depolarizing_bounds hp₁ hp₂ hp₂_pos hp₂₁ hp₁_lt hω hX).2
        (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal c₂⁻¹)
      rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hc₂).le, inv_mul_cancel₀ hc₂.ne',
        ENNReal.ofReal_one, one_mul] at h
  refine ⟨relativeEntropy_le_of_bkmMetric_traceless (depolarizingChannel m p₂ hp₂)
    (depolarizingChannel m p₁ hp₁) hρ hσ hk₂ hk₁ fun ω X hω hX ↦
      (bkmMetric_depolarizing_bounds hp₁ hp₂ hp₂_pos hp₂₁ hp₁_lt hω hX).1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left h2 (EReal.coe_ennreal_nonneg (ENNReal.ofReal c₂))
  rwa [← mul_assoc, ← EReal.coe_ennreal_mul, ← ENNReal.ofReal_mul hc₂.le,
    mul_inv_cancel₀ hc₂.ne', ENNReal.ofReal_one, EReal.coe_ennreal_one, one_mul] at hmul

/-- **Proposition 5.1 (relative expansion bound)** (`Final.tex:833`, Table 1 row 1):
$\widecheck{\eta}_{\mathcal{D}_{p_1}, \mathcal{D}_{p_2}} \ge
\left(\frac{1 - p_1}{1 - p_2}\right)^2 \frac{p_2}{p_1}$ for $0 < p_2 < p_1 < 1$. -/
theorem le_relExpansionCoeff_depolarizing {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂_pos : 0 < p₂) (hp₂₁ : p₂ < p₁) (hp₁_lt : p₁ < 1) :
    ENNReal.ofReal (((1 - p₁) / (1 - p₂)) ^ 2 * (p₂ / p₁)) ≤
      relExpansionCoeff (depolarizingChannel m p₁ hp₁) (depolarizingChannel m p₂ hp₂) :=
  le_relExpansionCoeff_of_forall _ _
    (mul_nonneg (sq_nonneg _) (div_pos hp₂_pos (hp₂_pos.trans hp₂₁)).le)
    fun _ _ hρ hσ _ ↦ (relativeEntropy_depolarizing_bounds hp₁ hp₂ hp₂_pos hp₂₁ hp₁_lt hρ hσ).1

/-- **Proposition 5.1 (relative contraction bound)** (`Final.tex:833`, Table 1 row 1):
$\eta_{\mathcal{D}_{p_1}, \mathcal{D}_{p_2}} \le
\left(\frac{1 - p_1}{1 - p_2}\right)^2 \frac{1 - \frac{d - 1}{d} p_2}{1 - \frac{d - 1}{d} p_1}$
for $0 < p_2 < p_1 < 1$. -/
theorem relContractionCoeff_depolarizing_le {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂_pos : 0 < p₂) (hp₂₁ : p₂ < p₁) (hp₁_lt : p₁ < 1) :
    let d : ℝ := Fintype.card m
    relContractionCoeff (depolarizingChannel m p₁ hp₁) (depolarizingChannel m p₂ hp₂) ≤
      ENNReal.ofReal (((1 - p₁) / (1 - p₂)) ^ 2 *
        ((1 - (d - 1) / d * p₂) / (1 - (d - 1) / d * p₁))) :=
  relContractionCoeff_le_of_forall _ _
    (mul_nonneg (sq_nonneg _) (div_pos (depolarizing_denom_pos m (hp₂₁.trans hp₁_lt))
      (depolarizing_denom_pos m hp₁_lt)).le)
    fun _ _ hρ hσ _ ↦ (relativeEntropy_depolarizing_bounds hp₁ hp₂ hp₂_pos hp₂₁ hp₁_lt hρ hσ).2

/-- **Remark 5.3** (`Final.tex:891-893`): for $p \in [0, 1]$,
$\eta_{\mathcal{D}_p} \le \frac{(1 - p)^2}{1 - \frac{d - 1}{d} p}$. -/
theorem contractionCoeff_depolarizing_le {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let d : ℝ := Fintype.card m
    contractionCoeff (depolarizingChannel m p hp) ≤
      ENNReal.ofReal ((1 - p) ^ 2 / (1 - (d - 1) / d * p)) := by
  intro d; rcases hp.2.eq_or_lt with rfl | hp1
  · rw [contractionCoeff_def]
    simpa using relContractionCoeff_le_of_forall _ _ le_rfl fun ρ σ hρ hσ _ ↦ by
      have heq : depolarizingChannel m 1 hp ρ = depolarizingChannel m 1 hp σ := by
        simp [depolarizingChannel_apply, hρ.trace, hσ.trace]
      rw [heq, Matrix.relativeEntropy_self]; simp
  have ha_pos : 0 < 1 - (d - 1) / d * p := depolarizing_denom_pos m hp1
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  rw [contractionCoeff_def]
  refine relContractionCoeff_le_of_bkmMetric _ _ (div_nonneg (sq_nonneg _) ha_pos.le)
    fun σ X hσ _ hXtr _ ↦ ?_
  have hlo_inv : σ ≤ (1 - (d - 1) / d * p)⁻¹ • depolarizingChannel m p hp σ := by
    have hlo : (1 - (d - 1) / d * p) • σ ≤ depolarizingChannel m p hp σ := Matrix.le_iff.mpr <| by
      have hc : 1 - p = (1 - (d - 1) / d * p) - p / d := by field_simp [hd_pos.ne']; ring
      rw [show depolarizingChannel m p hp σ - (1 - (d - 1) / d * p) • σ =
          (p / d) • ((1 : Matrix m m ℂ) - σ) by
        simp only [depolarizingChannel_apply, hσ.trace, one_smul]
        change ((1 - p) • σ + (p / d) • (1 : Matrix m m ℂ)) - (1 - (d - 1) / d * p) • σ =
          (p / d) • (1 - σ); rw [hc]; module]
      exact (Matrix.le_iff.mp hσ.le_one).smul (div_nonneg hp.1 hd_pos.le)
    have h := (Matrix.le_iff.mp hlo).smul (inv_pos.mpr ha_pos).le
    rw [smul_sub, smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul] at h; exact Matrix.le_iff.mpr h
  have h1 := bkmMetric_le_of_le_smul hσ.posSemidef
    ((depolarizingChannel m p hp).map_posSemidef hσ.posSemidef) (inv_pos.mpr ha_pos) hlo_inv X
  rw [depolarizingChannel_of_trace_zero p hp hXtr, Matrix.bkmMetric_smul, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hp.2), QuantumChannel.id_apply, QuantumChannel.id_apply,
    div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 zero_le

/-- **Remark 5.3 (strict improvement over $1 - p$)** (`Final.tex:892`): for `Nontrivial m` and
$p \in (0, 1)$, $\frac{(1 - p)^2}{1 - \frac{d - 1}{d} p} < 1 - p$. -/
theorem contractionCoeff_depolarizing_lt_one_sub {m : Type*} [Fintype m] [Nontrivial m]
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let d : ℝ := Fintype.card m
    (1 - p) ^ 2 / (1 - (d - 1) / d * p) < 1 - p := by
  intro d; have hd : (1 : ℝ) < d := Nat.one_lt_cast.mpr Fintype.one_lt_card
  have hfrac : (d - 1) / d < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  calc (1 - p) ^ 2 / (1 - (d - 1) / d * p) < (1 - p) ^ 2 / (1 - p) :=
        div_lt_div_of_pos_left (sq_pos_of_pos h1p) h1p (by nlinarith [hp.1])
    _ = 1 - p := by field_simp [h1p.ne']

end DimDepolarizing

/-! ### Proposition 5.2: Exact Qubit Depolarizing Coefficients -/

section QubitDepolarizing

/-- Action of the qubit depolarizing channel $\mathcal{D}_p$ on Bloch states (`Final.tex:858-888`):
$\mathcal{D}_p(\rho(\vec{w})) = \rho((1 - p)\vec{w})$. -/
theorem depolarizingChannel_blochState (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (w : Fin 3 → ℝ) :
    depolarizingChannel (Fin 2) p hp (blochState w) = blochState ((1 - p) • w) := by
  rw [depolarizingChannel_apply, blochState_trace, one_smul, Fintype.card_fin]
  ext i j; simp only [blochState_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Complex.real_smul, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Affine-map form of `depolarizingChannel_blochState` for `QubitChannelBkm`. -/
theorem depolarizingChannel_blochState_affine (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (w : Fin 3 → ℝ) :
    depolarizingChannel (Fin 2) p hp (blochState w) =
      blochState (((1 - p : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ w + 0) := by
  simpa [Matrix.smul_mulVec] using depolarizingChannel_blochState p hp w

private lemma depolarizing_fin_two_pauli (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (y : Fin 3 → ℝ) :
    depolarizingChannel (Fin 2) p hp (TauCeti.pauli y) = TauCeti.pauli ((1 - p) • y) := by
  rw [depolarizingChannel_of_trace_zero p hp (TauCeti.trace_pauli y), TauCeti.pauli.map_smul,
    Complex.coe_smul]

private lemma fin3_cosSq_le_one {w y : Fin 3 → ℝ} (hw : w ≠ 0) (hy : y ≠ 0) :
    (w ⬝ᵥ y) ^ 2 / ((w ⬝ᵥ w) * (y ⬝ᵥ y)) ≤ 1 := by
  refine (div_le_one (mul_pos (fin3_dot_pos hw) (fin3_dot_pos hy))).mpr ?_
  have heq : (w ⨯₃ y) ⬝ᵥ (w ⨯₃ y) = (w ⬝ᵥ w) * (y ⬝ᵥ y) - (w ⬝ᵥ y) ^ 2 := by
    simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring
  linarith [fin3_dot_nonneg (w ⨯₃ y)]

private lemma qubitAngleFactor_smul_eq {a : ℝ} (ha : a ≠ 0) (w y : Fin 3 → ℝ) :
    qubitAngleFactor (a • w) (a • y) = if w = 0 ∨ y = 0 then 1
      else (w ⬝ᵥ y) ^ 2 / ((w ⬝ᵥ w) * (y ⬝ᵥ y)) +
        (1 - (w ⬝ᵥ y) ^ 2 / ((w ⬝ᵥ w) * (y ⬝ᵥ y))) *
          qubitAuxF (Real.sqrt (a ^ 2 * (w ⬝ᵥ w))) := by
  by_cases h0 : w = 0 ∨ y = 0
  · rcases h0 with rfl | rfl <;> simp
  · push Not at h0
    simp only [h0, or_self, ↓reduceIte, qubitAngleFactor_def, smul_ne_zero ha h0.1,
      smul_ne_zero ha h0.2, smul_dot_self]
    rw [show ((a • w) ⬝ᵥ (a • y)) ^ 2 = a ^ 4 * (w ⬝ᵥ y) ^ 2 by
      simp [smul_dotProduct, dotProduct_smul]; ring]
    congr 1 <;> [skip; congr 2] <;>
      field_simp [ha, (fin3_dot_pos h0.1).ne', (fin3_dot_pos h0.2).ne']

private lemma strictMonoOn_qubitAuxF_div_one_sub_sq :
    StrictMonoOn (fun x : ℝ ↦ qubitAuxF x / (1 - x ^ 2)) (Set.Ico (0 : ℝ) 1) := by
  intro a ha b hb hab; rcases ha.1.eq_or_lt with rfl | ha0
  · simpa using (one_lt_div (by nlinarith [hab, hb.2])).mpr
      (one_sub_sq_lt_qubitAuxF_of_mem_Ioo ⟨hab, hb.2⟩)
  let g : ℝ → ℝ := fun t ↦ (Real.log (1 + t) - Real.log (1 - t)) / (2 * t)
  have hg_eq (t : ℝ) (ht : t ∈ Set.Icc a b) : qubitAuxF t / (1 - t ^ 2) = g t := by
    have hm : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha0 ht.1, lt_of_le_of_lt ht.2 hb.2⟩
    rw [qubitAuxF_of_mem_Ioo hm, Real.log_div (by linarith [hm.1]) (by linarith [hm.2])]
    dsimp [g]; field_simp [(by nlinarith [hm.1, hm.2] : 1 - t ^ 2 ≠ 0), hm.1.ne']
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    ((ContinuousOn.log ((continuousOn_const (c := (1 : ℝ))).add continuousOn_id)
      fun _ ht ↦ by dsimp; linarith [ht.1, ha0]).sub
      (ContinuousOn.log ((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id)
        fun _ ht ↦ by dsimp; linarith [ht.2, hb.2])).div
      ((continuousOn_const (c := (2 : ℝ))).mul continuousOn_id)
        fun _ ht ↦ by dsimp; linarith [ht.1, ha0]
  have hg_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt g
      ((4 * t / (1 - t ^ 2) - 2 * (Real.log (1 + t) - Real.log (1 - t))) / (2 * t) ^ 2) t := by
    intro t ht; have ht0 : 0 < t := lt_trans ha0 ht.1; have ht1 : t < 1 := lt_trans ht.2 hb.2
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
      simpa using ((hasDerivAt_id' t).const_add 1).log (by linarith)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-(1 - t)⁻¹) t := by
      simpa [neg_div] using ((hasDerivAt_id' t).const_sub 1).log (by linarith)
    convert (h1.sub h2).div (by simpa using (hasDerivAt_id' t).const_mul 2) (by positivity) using 1
    dsimp; field_simp [ht0.ne', (by nlinarith : 1 - t ^ 2 ≠ 0)]; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hab hg_cont hg_deriv
  have hcm : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans ha0 hc.1, lt_trans hc.2 hb.2⟩
  have haux := qubitAuxF_lt_one_of_mem_Ioo hcm
  rw [qubitAuxF_of_mem_Ioo hcm, Real.log_div (by linarith [hcm.1]) (by linarith [hcm.2])] at haux
  have hc2 : 0 < 1 - c ^ 2 := by nlinarith [hcm.1, hcm.2]
  have hmul := mul_lt_mul_of_pos_left haux
    (div_pos (by linarith [hcm.1]) hc2 : 0 < 4 * c / (1 - c ^ 2))
  rw [mul_one, show 4 * c / (1 - c ^ 2) * ((1 - c ^ 2) / (2 * c) *
      (Real.log (1 + c) - Real.log (1 - c))) = 2 * (Real.log (1 + c) - Real.log (1 - c)) by
    field_simp [hcm.1.ne', hc2.ne']; ring] at hmul
  have hgab : g a < g b := sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp
    (hslope ▸ div_pos (sub_pos.mpr hmul) (sq_pos_of_pos (by linarith [hcm.1]))))
  dsimp only; rwa [hg_eq a (Set.left_mem_Icc.mpr hab.le), hg_eq b (Set.right_mem_Icc.mpr hab.le)]

private lemma depolarizing_fin_two_bkm_upper {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂)
    {w : Fin 3 → ℝ} (ha₂w : a₂ ^ 2 * (w ⬝ᵥ w) < 1) (y : Fin 3 → ℝ) :
    Matrix.bkmMetric (blochState (a₁ • w)) (TauCeti.pauli (a₁ • y)) ≤
      ENNReal.ofReal ((a₁ / a₂) ^ 2) *
        Matrix.bkmMetric (blochState (a₂ • w)) (TauCeti.pauli (a₂ • y)) := by
  have ha₂ : 0 < a₂ := lt_of_lt_of_le ha₁ ha₁₂; have hW_nn : 0 ≤ w ⬝ᵥ w := fin3_dot_nonneg w
  have hw₁_lt : (a₁ • w) ⬝ᵥ (a₁ • w) < 1 := by
    rw [smul_dot_self]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) ha₁₂) hW_nn) ha₂w
  have hw₂_lt : (a₂ • w) ⬝ᵥ (a₂ • w) < 1 := by rwa [smul_dot_self]
  let r₁ := Real.sqrt (a₁ ^ 2 * (w ⬝ᵥ w)); let r₂ := Real.sqrt (a₂ ^ 2 * (w ⬝ᵥ w))
  have hr₁_sq : r₁ ^ 2 = a₁ ^ 2 * (w ⬝ᵥ w) := Real.sq_sqrt (mul_nonneg (sq_nonneg _) hW_nn)
  have hr₂_sq : r₂ ^ 2 = a₂ ^ 2 * (w ⬝ᵥ w) := Real.sq_sqrt (mul_nonneg (sq_nonneg _) hW_nn)
  have hr₁_mem : r₁ ∈ Set.Ico (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _,
    (Real.sqrt_lt' one_pos).mpr (by simpa only [smul_dot_self, one_pow] using hw₁_lt)⟩
  have hr₂_mem : r₂ ∈ Set.Ico (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _,
    (Real.sqrt_lt' one_pos).mpr (by simpa only [smul_dot_self, one_pow] using hw₂_lt)⟩
  have hr₁₂ : r₁ ≤ r₂ :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) ha₁₂) hW_nn)
  let C : ℝ := if w = 0 ∨ y = 0 then 1 else (w ⬝ᵥ y) ^ 2 / ((w ⬝ᵥ w) * (y ⬝ᵥ y))
  have hC_ge : 0 ≤ C := by
    dsimp [C]; split_ifs
    · exact zero_le_one
    · exact div_nonneg (sq_nonneg _) (mul_nonneg hW_nn (fin3_dot_nonneg y))
  have hC_le : C ≤ 1 := by
    dsimp [C]; split_ifs with h0
    · exact le_rfl
    · exact fin3_cosSq_le_one (not_or.mp h0).1 (not_or.mp h0).2
  have hrew (a : ℝ) (ha : a ≠ 0) :
      qubitAngleFactor (a • w) (a • y) / (1 - Real.sqrt (a ^ 2 * (w ⬝ᵥ w)) ^ 2) =
        C * (1 - Real.sqrt (a ^ 2 * (w ⬝ᵥ w)) ^ 2)⁻¹ + (1 - C) *
          (qubitAuxF (Real.sqrt (a ^ 2 * (w ⬝ᵥ w))) /
            (1 - Real.sqrt (a ^ 2 * (w ⬝ᵥ w)) ^ 2)) := by
    rw [qubitAngleFactor_smul_eq ha]; dsimp [C]; split_ifs <;> ring
  have hcomb : qubitAngleFactor (a₁ • w) (a₁ • y) / (1 - r₁ ^ 2) ≤
      qubitAngleFactor (a₂ • w) (a₂ • y) / (1 - r₂ ^ 2) := by
    rw [hrew a₁ ha₁.ne', hrew a₂ ha₂.ne']
    exact add_le_add (mul_le_mul_of_nonneg_left (inv_anti₀ (by rw [hr₂_sq]; exact sub_pos.mpr ha₂w)
        (sub_le_sub_left (sq_le_sq' (by linarith [hr₁_mem.1]) hr₁₂) 1)) hC_ge)
      (mul_le_mul_of_nonneg_left
        (strictMonoOn_qubitAuxF_div_one_sub_sq.monotoneOn hr₁_mem hr₂_mem hr₁₂)
        (sub_nonneg.mpr hC_le))
  rw [bkmMetric_blochState_eq_angle hw₁_lt, bkmMetric_blochState_eq_angle hw₂_lt,
    ← ENNReal.ofReal_mul (sq_nonneg _), smul_dot_self, smul_dot_self, smul_dot_self,
    smul_dot_self, ← hr₁_sq, ← hr₂_sq]
  refine ENNReal.ofReal_le_ofReal ?_; have hY_nn : 0 ≤ y ⬝ᵥ y := fin3_dot_nonneg y
  calc 4 * (a₁ ^ 2 * (y ⬝ᵥ y)) / (1 - r₁ ^ 2) * qubitAngleFactor (a₁ • w) (a₁ • y)
      = 4 * a₁ ^ 2 * (y ⬝ᵥ y) * (qubitAngleFactor (a₁ • w) (a₁ • y) / (1 - r₁ ^ 2)) := by ring
    _ ≤ 4 * a₁ ^ 2 * (y ⬝ᵥ y) * (qubitAngleFactor (a₂ • w) (a₂ • y) / (1 - r₂ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (a₁ / a₂) ^ 2 * (4 * (a₂ ^ 2 * (y ⬝ᵥ y)) / (1 - r₂ ^ 2) *
          qubitAngleFactor (a₂ • w) (a₂ • y)) := by field_simp [ha₂.ne']

private lemma depolarizing_fin_two_bkm_parallel {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp1 : p < 1)
    {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    Matrix.bkmMetric (depolarizingChannel (Fin 2) p hp (blochState ![0, 0, r]))
        (depolarizingChannel (Fin 2) p hp (TauCeti.pauli ![0, 0, 1])) =
      ENNReal.ofReal (4 * (1 - p) ^ 2 / (1 - (1 - p) ^ 2 * r ^ 2)) := by
  have hw_dot : ((1 - p) • (![0, 0, r] : Fin 3 → ℝ)) ⬝ᵥ ((1 - p) • ![0, 0, r]) =
      (1 - p) ^ 2 * r ^ 2 := by simp [dotProduct, Fin.sum_univ_three]; ring
  have hy_dot : ((1 - p) • (![0, 0, 1] : Fin 3 → ℝ)) ⬝ᵥ ((1 - p) • ![0, 0, 1]) = (1 - p) ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  have hw : ((1 - p) • (![0, 0, r] : Fin 3 → ℝ)) ⬝ᵥ ((1 - p) • ![0, 0, r]) < 1 := by
    rw [hw_dot]; nlinarith [show (1 - p) ^ 2 ≤ 1 by nlinarith [hp.1, hp1],
      show r ^ 2 < 1 by nlinarith [hr.1, hr.2], sq_nonneg (1 - p)]
  rw [depolarizingChannel_blochState, depolarizing_fin_two_pauli, bkmMetric_blochState_eq_angle hw,
    hw_dot, hy_dot, qubitAngleFactor_smul_eq (sub_pos.mpr hp1).ne']
  split_ifs with h0
  · simp
  · push Not at h0; have hr0 : r ≠ 0 := fun h ↦ h0.1 (by subst h; ext i; fin_cases i <;> rfl)
    simp [dotProduct, Fin.sum_univ_three, ← sq, div_self (pow_ne_zero 2 hr0)]

/-- **Proposition 5.2 (qubit relative expansion)** (`Final.tex:860-862`, Table 1 row 2):
for $0 < p_2 < p_1 < 1$,
$\widecheck{\eta}_{\mathcal{D}_{p_1}, \mathcal{D}_{p_2}} =
\left(\frac{1 - p_1}{1 - p_2}\right)^2 \frac{p_2(2 - p_2)}{p_1(2 - p_1)}$. -/
theorem relExpansionCoeff_depolarizing_fin_two {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (hp₂_pos : 0 < p₂) (hp₂₁ : p₂ < p₁) (hp₁_lt : p₁ < 1) :
    relExpansionCoeff (depolarizingChannel (Fin 2) p₁ hp₁)
        (depolarizingChannel (Fin 2) p₂ hp₂) =
      ENNReal.ofReal (((1 - p₁) / (1 - p₂)) ^ 2 * (p₂ * (2 - p₂) / (p₁ * (2 - p₁)))) := by
  let L := ((1 - p₁) / (1 - p₂)) ^ 2 * (p₂ * (2 - p₂) / (p₁ * (2 - p₁)))
  have h1p₁ : 0 < 1 - p₁ := sub_pos.mpr hp₁_lt
  have h1p₂ : 0 < 1 - p₂ := sub_pos.mpr (hp₂₁.trans hp₁_lt)
  have hc₄ : 0 < p₂ * (2 - p₂) / (p₁ * (2 - p₁)) :=
    div_pos (mul_pos hp₂_pos (by linarith)) (mul_pos (hp₂_pos.trans hp₂₁) (by linarith))
  have hL_pos : 0 < L := mul_pos (sq_pos_of_pos (div_pos h1p₁ h1p₂)) hc₄
  refine le_antisymm ?_ ?_
  · by_contra hgt; push Not at hgt
    obtain ⟨c, hLc, hc_le⟩ := exists_lt_of_ofReal_lt hL_pos.le hgt
    have hbkm := (le_relExpansionCoeff_iff_bkmMetric (depolarizingChannel (Fin 2) p₁ hp₁)
      (depolarizingChannel (Fin 2) p₂ hp₂) (hL_pos.trans hLc)).mp hc_le
    have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, c * (4 * (1 - p₂) ^ 2 / (1 - (1 - p₂) ^ 2 * r ^ 2)) ≤
        4 * (1 - p₁) ^ 2 / (1 - (1 - p₁) ^ 2 * r ^ 2) := by
      refine Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦ ?_
      have hσ : (blochState ![0, 0, r]).IsDensityMatrix := by
        rw [blochState_isDensityMatrix_iff]; simp [dotProduct, Fin.sum_univ_three]
        nlinarith [hr.1, hr.2]
      have hσpd : (blochState ![0, 0, r]).PosDef := by
        rw [blochState_posDef_iff]; simp [dotProduct, Fin.sum_univ_three]; nlinarith [hr.1, hr.2]
      have hpt := hbkm (blochState ![0, 0, r]) (TauCeti.pauli ![0, 0, 1]) hσ
        (TauCeti.isHermitian_pauli _) (TauCeti.trace_pauli _)
        (by rw [LinearMap.ker_eq_bot.mpr hσpd.mulVec_injective]; exact bot_le)
      have hden1 : 0 < 1 - (1 - p₁) ^ 2 * r ^ 2 := by
        nlinarith [show (1 - p₁) ^ 2 < 1 by nlinarith [hp₁.1, hp₁_lt], hr.1, hr.2,
          sq_nonneg (1 - p₁)]
      rwa [depolarizing_fin_two_bkm_parallel hp₁ hp₁_lt ⟨hr.1.le, hr.2⟩,
        depolarizing_fin_two_bkm_parallel hp₂ (hp₂₁.trans hp₁_lt) ⟨hr.1.le, hr.2⟩,
        ← ENNReal.ofReal_mul (hL_pos.trans hLc).le, ENNReal.ofReal_le_ofReal_iff (by positivity)]
        at hpt
    have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[<] 1) (𝓝 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have htend (p : ℝ) (hp_den : 1 - (1 - p) ^ 2 * (1 : ℝ) ^ 2 ≠ 0) :=
      (tendsto_const_nhds (x := 4 * (1 - p) ^ 2)).div
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hid.pow 2))) hp_den
    have hlim := le_of_tendsto_of_tendsto
      ((htend p₂ (by nlinarith [hp₁_lt, hp₂_pos, hp₂₁])).const_mul c)
      (htend p₁ (by nlinarith [hp₁_lt, hp₂_pos, hp₂₁])) hev
    rw [show 1 - (1 - p₂) ^ 2 * (1 : ℝ) ^ 2 = p₂ * (2 - p₂) by ring,
      show 1 - (1 - p₁) ^ 2 * (1 : ℝ) ^ 2 = p₁ * (2 - p₁) by ring] at hlim
    have hc_le_L : c ≤ L := ((le_div_iff₀ (div_pos (mul_pos (by norm_num) (sq_pos_of_pos h1p₂))
      (mul_pos hp₂_pos (by linarith)))).mpr hlim).trans_eq (by
        dsimp only [L]; field_simp [h1p₂.ne', hp₂_pos.ne', (show 2 - p₂ ≠ 0 by linarith),
          (hp₂_pos.trans hp₂₁).ne', (show 2 - p₁ ≠ 0 by linarith)])
    linarith
  · have hq := qubit_le_relExpansionCoeff (depolarizingChannel (Fin 2) p₁ hp₁)
      (depolarizingChannel (Fin 2) p₂ hp₂)
      ((1 - p₁ : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      ((1 - p₂ : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
      (fun w _ ↦ depolarizingChannel_blochState_affine p₁ hp₁ w)
      (fun w _ ↦ depolarizingChannel_blochState_affine p₂ hp₂ w)
      (div_pos h1p₂ h1p₁) hc₄ one_pos ?_ ?_ ?_
    · refine le_trans (le_of_eq ?_) hq; congr 1; field_simp [h1p₁.ne', h1p₂.ne']
    · intro y; simp only [Matrix.smul_mulVec, Matrix.one_mulVec, smul_dot_self,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1p₂.le, Real.sqrt_sq h1p₁.le, ← mul_assoc]
      exact le_of_eq (by field_simp [h1p₁.ne'])
    · intro w hw; simp only [Matrix.smul_mulVec, Matrix.one_mulVec, add_zero, smul_dot_self]
      rw [show 1 - (1 - p₁) ^ 2 * (w ⬝ᵥ w) = (1 - w ⬝ᵥ w) + p₁ * (2 - p₁) * (w ⬝ᵥ w) by ring,
        show 1 - (1 - p₂) ^ 2 * (w ⬝ᵥ w) = (1 - w ⬝ᵥ w) + p₂ * (2 - p₂) * (w ⬝ᵥ w) by ring, mul_add]
      have hc₄_le : p₂ * (2 - p₂) / (p₁ * (2 - p₁)) ≤ 1 :=
        (div_le_one (mul_pos (hp₂_pos.trans hp₂₁) (by linarith))).mpr (by nlinarith)
      have hc₄_mul : p₂ * (2 - p₂) / (p₁ * (2 - p₁)) * (p₁ * (2 - p₁) * (w ⬝ᵥ w)) =
          p₂ * (2 - p₂) * (w ⬝ᵥ w) := by
        rw [← mul_assoc]; field_simp [(hp₂_pos.trans hp₂₁).ne', (show 2 - p₁ ≠ 0 by linarith)]
      linarith [mul_le_of_le_one_left (sub_nonneg.mpr hw) hc₄_le]
    · intro w y hw _; simp only [Matrix.smul_mulVec, Matrix.one_mulVec, add_zero, one_mul]
      rw [qubitAngleFactor_smul_eq h1p₂.ne', qubitAngleFactor_smul_eq h1p₁.ne']
      split_ifs with h0
      · exact le_rfl
      · push Not at h0
        have hle1 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
            Real.sqrt ((1 - p) ^ 2 * (w ⬝ᵥ w)) ≤ 1 :=
          Real.sqrt_le_one.mpr (by nlinarith [show (1 - p) ^ 2 ≤ 1 by nlinarith])
        have hf := antitoneOn_qubitAuxF ⟨Real.sqrt_nonneg _, hle1 hp₁.1 hp₁_lt⟩
          ⟨Real.sqrt_nonneg _, hle1 hp₂.1 (hp₂₁.trans hp₁_lt)⟩ (Real.sqrt_le_sqrt
            (mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) (by linarith))
              (fin3_dot_nonneg w)))
        nlinarith [fin3_cosSq_le_one h0.1 h0.2]

private lemma le_relContractionCoeff_depolarizing_fin_two {p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₁_lt : p₁ < 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (hp₂_lt : p₂ < 1) :
    ENNReal.ofReal (((1 - p₁) / (1 - p₂)) ^ 2) ≤
      relContractionCoeff (depolarizingChannel (Fin 2) p₁ hp₁)
        (depolarizingChannel (Fin 2) p₂ hp₂) := by
  let U := ((1 - p₁) / (1 - p₂)) ^ 2
  have hU_pos : 0 < U := sq_pos_of_pos (div_pos (sub_pos.mpr hp₁_lt) (sub_pos.mpr hp₂_lt))
  by_contra hlt; push Not at hlt
  obtain ⟨C, hC_pos, hCU, hle⟩ := exists_lt_of_lt_ofReal hU_pos hlt
  have hbkm := (relContractionCoeff_le_iff_bkmMetric
    (depolarizingChannel (Fin 2) p₁ hp₁) (depolarizingChannel (Fin 2) p₂ hp₂) hC_pos).mp hle
  have hσpd : (blochState 0).PosDef := by rw [blochState_posDef_iff]; simp
  have hpt := hbkm (blochState 0) (TauCeti.pauli ![0, 0, 1])
    (by rw [blochState_isDensityMatrix_iff]; simp) (TauCeti.isHermitian_pauli _)
    (TauCeti.trace_pauli _) (by rw [LinearMap.ker_eq_bot.mpr hσpd.mulVec_injective]; exact bot_le)
  have hr0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  rw [show (0 : Fin 3 → ℝ) = ![0, 0, 0] from by ext i; fin_cases i <;> rfl,
    depolarizing_fin_two_bkm_parallel hp₁ hp₁_lt hr0,
    depolarizing_fin_two_bkm_parallel hp₂ hp₂_lt hr0] at hpt
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
    div_one, ← ENNReal.ofReal_mul hC_pos.le] at hpt
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hpt
  have h1p₂ : 0 < 4 * (1 - p₂) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hp₂_lt))
  have hle_U : U ≤ C := ((div_le_iff₀ h1p₂).mpr hpt).trans_eq'
    (by dsimp [U]; field_simp [(sub_pos.mpr hp₂_lt).ne'])
  linarith

/-- **Proposition 5.2 (qubit relative contraction)** (`Final.tex:863-865`, Table 1 row 2):
for $0 < p_2 < p_1 < 1$,
$\eta_{\mathcal{D}_{p_1}, \mathcal{D}_{p_2}} = \left(\frac{1 - p_1}{1 - p_2}\right)^2$. -/
theorem relContractionCoeff_depolarizing_fin_two {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (hp₂_pos : 0 < p₂) (hp₂₁ : p₂ < p₁) (hp₁_lt : p₁ < 1) :
    relContractionCoeff (depolarizingChannel (Fin 2) p₁ hp₁)
        (depolarizingChannel (Fin 2) p₂ hp₂) =
      ENNReal.ofReal (((1 - p₁) / (1 - p₂)) ^ 2) := by
  refine le_antisymm ?_
    (le_relContractionCoeff_depolarizing_fin_two hp₁ hp₁_lt hp₂ (hp₂₁.trans hp₁_lt))
  refine relContractionCoeff_le_of_bkmMetric _ _ (sq_nonneg _) fun σ X hσ hX hXtr _ ↦ ?_
  obtain ⟨w, _, rfl⟩ := (isDensityMatrix_fin_two_iff_exists_blochState σ).mp hσ
  rw [(TauCeti.pauli_pauliCoord hX hXtr).symm, depolarizingChannel_blochState,
    depolarizingChannel_blochState, depolarizing_fin_two_pauli, depolarizing_fin_two_pauli]
  have ha₂w : (1 - p₂) ^ 2 * (w ⬝ᵥ w) < 1 := by
    have : (1 - p₂) ^ 2 < 1 := by nlinarith [hp₂_pos, hp₂₁, hp₁_lt]
    nlinarith [fin3_dot_nonneg w]
  exact depolarizing_fin_two_bkm_upper (sub_pos.mpr hp₁_lt) (by linarith) ha₂w _

/-- Swapped qubit relative expansion coefficient (`Final.tex:186`, Prop 5.2): for
$0 < p_1 < p_2 < 1$, $\widecheck{\eta}_{\mathcal{D}_{p_1}, \mathcal{D}_{p_2}} =
\left(\frac{1 - p_1}{1 - p_2}\right)^2$. -/
theorem relExpansionCoeff_depolarizing_fin_two_of_lt {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (hp₁_pos : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1) :
    relExpansionCoeff (depolarizingChannel (Fin 2) p₁ hp₁)
        (depolarizingChannel (Fin 2) p₂ hp₂) =
      ENNReal.ofReal (((1 - p₁) / (1 - p₂)) ^ 2) := by
  rw [relExpansionCoeff_eq_inv_relContractionCoeff,
    relContractionCoeff_depolarizing_fin_two hp₂ hp₁ hp₁_pos hp₁₂ hp₂_lt,
    ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (div_pos (sub_pos.mpr hp₂_lt)
      (sub_pos.mpr (hp₁₂.trans hp₂_lt))))]
  congr 1; field_simp [(sub_pos.mpr hp₂_lt).ne', (sub_pos.mpr (hp₁₂.trans hp₂_lt)).ne']

/-- Swapped qubit relative contraction coefficient (`Final.tex:186`, Prop 5.2): for
$0 < p_1 < p_2 < 1$, $\eta_{\mathcal{D}_{p_1}, \mathcal{D}_{p_2}} =
\left(\frac{1 - p_1}{1 - p_2}\right)^2 \frac{p_2(2 - p_2)}{p_1(2 - p_1)}$. -/
theorem relContractionCoeff_depolarizing_fin_two_of_lt {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) (hp₁_pos : 0 < p₁) (hp₁₂ : p₁ < p₂) (hp₂_lt : p₂ < 1) :
    relContractionCoeff (depolarizingChannel (Fin 2) p₁ hp₁)
        (depolarizingChannel (Fin 2) p₂ hp₂) =
      ENNReal.ofReal (((1 - p₁) / (1 - p₂)) ^ 2 * (p₂ * (2 - p₂) / (p₁ * (2 - p₁)))) := by
  have hrec := congrArg (·⁻¹) (relExpansionCoeff_eq_inv_relContractionCoeff
    (depolarizingChannel (Fin 2) p₂ hp₂) (depolarizingChannel (Fin 2) p₁ hp₁))
  rw [inv_inv] at hrec
  rw [← hrec, relExpansionCoeff_depolarizing_fin_two hp₂ hp₁ hp₁_pos hp₁₂ hp₂_lt,
    ← ENNReal.ofReal_inv_of_pos (mul_pos (sq_pos_of_pos (div_pos (sub_pos.mpr hp₂_lt)
      (sub_pos.mpr (hp₁₂.trans hp₂_lt)))) (div_pos (mul_pos hp₁_pos (by linarith))
      (mul_pos (hp₁_pos.trans hp₁₂) (by linarith))))]
  congr 1; field_simp [(sub_pos.mpr hp₂_lt).ne', (sub_pos.mpr (hp₁₂.trans hp₂_lt)).ne',
    hp₁_pos.ne', (hp₁_pos.trans hp₁₂).ne', (show 2 - p₁ ≠ 0 by linarith),
    (show 2 - p₂ ≠ 0 by linarith)]

/-- **Remark 5.3 (exact qubit contraction coefficient)** (`Final.tex:894`): for $p \in [0, 1]$,
$\eta_{\mathcal{D}_p} = (1 - p)^2$. -/
theorem contractionCoeff_depolarizing_fin_two {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    contractionCoeff (depolarizingChannel (Fin 2) p hp) = ENNReal.ofReal ((1 - p) ^ 2) := by
  rcases hp.2.eq_or_lt with rfl | hp1
  · have h := contractionCoeff_depolarizing_le (m := Fin 2) hp
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div, ENNReal.ofReal_zero] at h ⊢
    exact le_antisymm h zero_le
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hle : contractionCoeff (depolarizingChannel (Fin 2) p hp) ≤
      ENNReal.ofReal ((1 - p) ^ 2) := by
    rcases hp.1.eq_or_lt with rfl | _
    · simpa using contractionCoeff_le_one (depolarizingChannel (Fin 2) 0 hp)
    rw [contractionCoeff_def]
    refine relContractionCoeff_le_of_bkmMetric _ _ (sq_nonneg _) fun σ X hσ hX hXtr _ ↦ ?_
    obtain ⟨w, hw, rfl⟩ := (isDensityMatrix_fin_two_iff_exists_blochState σ).mp hσ
    rw [(TauCeti.pauli_pauliCoord hX hXtr).symm, QuantumChannel.id_apply, QuantumChannel.id_apply]
    rcases hw.eq_or_lt with hw1 | hw1
    · by_cases hy0 : TauCeti.pauliCoord X = 0
      · rw [hy0]; simp
      · rw [bkmMetric_blochState_pure_eq_top hw1 hy0,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos h1p)).ne']; exact le_top
    · rw [depolarizingChannel_blochState, depolarizing_fin_two_pauli]
      simpa using depolarizing_fin_two_bkm_upper h1p (a₂ := 1) (by linarith [hp.1])
        (by simpa using hw1) (TauCeti.pauliCoord X)
  have hD0 : QuantumChannel.id (Fin 2) = depolarizingChannel (Fin 2) 0 (by norm_num) := by
    ext M i j; simp [depolarizingChannel_apply]
  have hge := le_relContractionCoeff_depolarizing_fin_two hp hp1 (by norm_num) zero_lt_one
  rw [contractionCoeff_def] at hle ⊢; rw [hD0] at hle ⊢; exact le_antisymm hle (by simpa using hge)

end QubitDepolarizing

/-! ### Remark 3.4: Fixed Maximally Mixed Reference State -/

section Remark34

private lemma bkmMetric_blochState_line_parallel {w : Fin 3 → ℝ} (hw : w ⬝ᵥ w ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Matrix.bkmMetric (((1 - t : ℝ) : ℂ) • blochState 0 + (t : ℂ) • blochState w)
        (blochState w - blochState 0) =
      ENNReal.ofReal ((w ⬝ᵥ w) / (1 - t ^ 2 * (w ⬝ᵥ w))) := by
  have hline : ((1 - t : ℝ) : ℂ) • blochState 0 + (t : ℂ) • blochState w = blochState (t • w) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [blochState_apply] <;> ring
  have hsub : blochState w - blochState 0 = TauCeti.pauli ((1 / 2 : ℝ) • w) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [blochState_apply, TauCeti.pauli_apply] <;> ring
  have htw_dot := smul_dot_self t w; have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have htw_lt : (t • w) ⬝ᵥ (t • w) < 1 := by
    rw [htw_dot]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw (sq_nonneg t)) (by nlinarith)
  rw [hline, hsub, bkmMetric_blochState_eq_angle htw_lt]; congr 1
  have hy_dot : ((1 / 2 : ℝ) • w) ⬝ᵥ ((1 / 2 : ℝ) • w) = (w ⬝ᵥ w) / 4 := by
    rw [smul_dot_self]; ring
  have hang : qubitAngleFactor (t • w) ((1 / 2 : ℝ) • w) = 1 := by
    by_cases hw0 : w = 0
    · subst hw0; simp
    · rw [qubitAngleFactor_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (smul_ne_zero ht.1.ne' hw0)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (smul_ne_zero (by norm_num) hw0)),
        show ((t • w) ⬝ᵥ ((1 / 2 : ℝ) • w)) ^ 2 = ((t / 2) * (w ⬝ᵥ w)) ^ 2 by
          simp [smul_dotProduct, dotProduct_smul]; ring_nf, htw_dot, hy_dot]
      field_simp [ht.1.ne', (fin3_dot_pos hw0).ne']; ring
  rw [htw_dot, hy_dot, hang]; ring

private lemma relativeEntropy_blochState_maxMixed_bounds {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u ≤ 1) :
    ((ENNReal.ofReal (1 / 2 * (u ⬝ᵥ u)) : ℝ≥0∞) : EReal) ≤
      Matrix.relativeEntropy (blochState u) (blochState 0) ∧
    Matrix.relativeEntropy (blochState u) (blochState 0) ≤
      ((ENNReal.ofReal (Real.log 2 * (u ⬝ᵥ u)) : ℝ≥0∞) : EReal) := by
  have hU_nn : 0 ≤ u ⬝ᵥ u := fin3_dot_nonneg u
  have h0_dm : (blochState 0).IsDensityMatrix := (blochState_isDensityMatrix_iff 0).mpr (by simp)
  have h0_pd : (blochState 0).PosDef := by rw [blochState_posDef_iff]; simp
  rw [((blochState_isDensityMatrix_iff u).mpr hu).posSemidef.relativeEntropy_eq_lintegral_bkmMetric
      h0_dm.posSemidef (by rw [blochState_trace, blochState_trace])
      (by rw [LinearMap.ker_eq_bot.mpr h0_pd.mulVec_injective]; exact bot_le),
    EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal (1 / 2 * (u ⬝ᵥ u))
        = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - t) * ENNReal.ofReal (u ⬝ᵥ u) := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_one_sub,
            ← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ _ := setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ by
          rw [bkmMetric_blochState_line_parallel hu ht]
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) zero_le
          have hden : 0 < 1 - t ^ 2 * (u ⬝ᵥ u) := by
            have := mul_le_mul_of_nonneg_left hu (sq_nonneg t); nlinarith [ht.1, ht.2]
          exact (le_div_iff₀ hden).mpr (mul_le_of_le_one_right hU_nn
            (sub_le_self 1 (by positivity))))
  · calc _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((u ⬝ᵥ u) * (1 + t)⁻¹) :=
        setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ by
          rw [bkmMetric_blochState_line_parallel hu ht,
            ← ENNReal.ofReal_mul (sub_nonneg.mpr ht.2.le)]
          refine ENNReal.ofReal_le_ofReal ?_; have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
          calc (1 - t) * ((u ⬝ᵥ u) / (1 - t ^ 2 * (u ⬝ᵥ u)))
              ≤ (1 - t) * ((u ⬝ᵥ u) / (1 - t ^ 2)) := mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left hU_nn (by linarith) (by nlinarith [sq_nonneg t]))
                (sub_nonneg.mpr ht.2.le)
            _ = (u ⬝ᵥ u) * (1 + t)⁻¹ := by
                rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
                field_simp [(sub_pos.mpr ht.2).ne', (by linarith [ht.1] : 1 + t ≠ 0)])
      _ = ENNReal.ofReal (Real.log 2 * (u ⬝ᵥ u)) := by
          simp_rw [ENNReal.ofReal_mul hU_nn]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_Ioo_inv_one_add, ← ENNReal.ofReal_mul hU_nn, mul_comm (u ⬝ᵥ u)]

/-- **Remark 3.4** (`Final.tex:434-441`): for the qubit depolarizing channel $\mathcal{D}_p$
($p \in [0, 1)$) and fixed maximally mixed reference state $\sigma = \frac{1}{2} I_2$,
$\inf_{\rho} \frac{D(\mathcal{D}_p(\rho) \| \mathcal{D}_p(\sigma))}{D(\rho \| \sigma)} > 0$,
witnessed explicitly by $c = \frac{(1 - p)^2}{2 \ln 2} > 0$. -/
theorem depolarizing_fin_two_fixed_maxMixed_pos {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    let σ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let c : ℝ := (1 - p) ^ 2 / (2 * Real.log 2)
    0 < c ∧ ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsDensityMatrix →
      ((ENNReal.ofReal c : ℝ≥0∞) : EReal) * Matrix.relativeEntropy ρ σ ≤
        Matrix.relativeEntropy
          (depolarizingChannel (Fin 2) p ⟨hp.1, hp.2.le⟩ ρ)
          (depolarizingChannel (Fin 2) p ⟨hp.1, hp.2.le⟩ σ) := by
  intro σ c; have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_pos : 0 < c := div_pos (sq_pos_of_pos h1p) (mul_pos two_pos hlog2)
  refine ⟨hc_pos, fun ρ hρ ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := (isDensityMatrix_fin_two_iff_exists_blochState ρ).mp hρ
  have hσ_eq : σ = blochState 0 := by rw [blochState_def, map_zero, add_zero, Complex.coe_smul]
  let hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.le⟩
  have hw_p : ((1 - p) • w) ⬝ᵥ ((1 - p) • w) ≤ 1 := by
    rw [smul_dot_self]
    nlinarith [sq_nonneg (1 - p), show (1 - p) ^ 2 ≤ 1 by nlinarith [hp.1, hp.2]]
  rw [hσ_eq, depolarizingChannel_blochState p hp', depolarizingChannel_blochState p hp', smul_zero]
  calc ((ENNReal.ofReal c : ℝ≥0∞) : EReal) * Matrix.relativeEntropy (blochState w) (blochState 0)
      ≤ ((ENNReal.ofReal c : ℝ≥0∞) : EReal) *
          ((ENNReal.ofReal (Real.log 2 * (w ⬝ᵥ w)) : ℝ≥0∞) : EReal) :=
        mul_le_mul_of_nonneg_left (relativeEntropy_blochState_maxMixed_bounds hw).2
          (EReal.coe_ennreal_nonneg _)
    _ = ((ENNReal.ofReal (1 / 2 * (((1 - p) • w) ⬝ᵥ ((1 - p) • w))) : ℝ≥0∞) : EReal) := by
        rw [← EReal.coe_ennreal_mul, ← ENNReal.ofReal_mul hc_pos.le, smul_dot_self]
        congr 2; dsimp [c]; field_simp [hlog2.ne']
    _ ≤ _ := (relativeEntropy_blochState_maxMixed_bounds hw_p).1

end Remark34

/-! ### Proposition 5.4: Counterexample and Sharp `1 / 2`-Factor Repair -/

section Prop54

private lemma real_smul_le_of_le {n : Type*} {c : ℝ} (hc : 0 ≤ c) {A B : Matrix n n ℂ}
    (h : A ≤ B) : (c : ℝ) • A ≤ (c : ℝ) • B :=
  Matrix.le_iff.mpr (by rw [← smul_sub]; exact (Matrix.le_iff.mp h).smul hc)

private lemma relativeEntropy_bounds_of_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haρ : a • (1 : Matrix n n ℂ) ≤ ρ) (haσ : a • (1 : Matrix n n ℂ) ≤ σ)
    (hρb : ρ ≤ b • (1 : Matrix n n ℂ)) (hσb : σ ≤ b • (1 : Matrix n n ℂ)) :
    ((ENNReal.ofReal (1 / (2 * b) * Matrix.schattenNorm 2 (ρ - σ) ^ 2) : ℝ≥0∞) : EReal) ≤
      Matrix.relativeEntropy ρ σ ∧
    Matrix.relativeEntropy ρ σ ≤
      ((ENNReal.ofReal (1 / (2 * a) * Matrix.schattenNorm 2 (ρ - σ) ^ 2) : ℝ≥0∞) : EReal) := by
  have hb_psd : (b • (1 : Matrix n n ℂ)).PosSemidef := Matrix.PosSemidef.one.smul hb.le
  have hσ_pd : σ.PosDef := by
    rw [show σ = a • (1 : Matrix n n ℂ) + (σ - a • 1) by abel]
    exact (Matrix.PosDef.one.smul ha).add_posSemidef (Matrix.le_iff.mp haσ)
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hσ_pd.mulVec_injective]; exact bot_le
  have hrew (c : ℝ) (hc : 0 < c) :
      ENNReal.ofReal (1 / (2 * c) * RCLike.re ((ρ - σ)ᴴ * (ρ - σ)).trace) =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (1 - t) * Matrix.bkmMetric (c • (1 : Matrix n n ℂ)) (ρ - σ) := by
    rw [Matrix.PosSemidef.bkmMetric_smul_one hc, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      lintegral_Ioo_one_sub, show 1 / (2 * c) * RCLike.re ((ρ - σ)ᴴ * (ρ - σ)).trace =
        (1 / 2) * (c⁻¹ * RCLike.re ((ρ - σ)ᴴ * (ρ - σ)).trace) by ring,
      ENNReal.ofReal_mul (by norm_num)]
  have htau (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      (((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ).IsDensityMatrix ∧
      a • (1 : Matrix n n ℂ) ≤ ((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ ∧
      ((1 - t : ℝ) : ℂ) • σ + (t : ℂ) • ρ ≤ b • (1 : Matrix n n ℂ) := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le; rw [Complex.coe_smul, Complex.coe_smul]
    have hs (c : ℝ) : (1 - t) • (c • (1 : Matrix n n ℂ)) + t • (c • (1 : Matrix n n ℂ)) =
        c • (1 : Matrix n n ℂ) := by rw [← add_smul]; simp
    refine ⟨hσ.convexComb hρ ⟨ht.1.le, ht.2.le⟩,
      (hs a).symm.trans_le
        (add_le_add (real_smul_le_of_le h1t haσ) (real_smul_le_of_le ht.1.le haρ)),
      (add_le_add (real_smul_le_of_le h1t hσb) (real_smul_le_of_le ht.1.le hρb)).trans_eq (hs b)⟩
  rw [hρ.posSemidef.relativeEntropy_eq_lintegral_bkmMetric hσ.posSemidef
      (hρ.trace.trans hσ.trace.symm) hker,
    EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_le_coe_ennreal_iff,
    Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hrew b hb, hrew a ha]
  refine ⟨setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_),
    setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)⟩
  · exact mul_le_mul_of_nonneg_left ((htau t ht).1.posSemidef.bkmMetric_le_of_sub_posSemidef hb_psd
      (Matrix.le_iff.mp (htau t ht).2.2) _) zero_le
  · exact mul_le_mul_of_nonneg_left
      ((Matrix.PosDef.one.smul ha).posSemidef.bkmMetric_le_of_sub_posSemidef
        (htau t ht).1.posSemidef (Matrix.le_iff.mp (htau t ht).2.1) _) zero_le

/-- **Repaired Proposition 5.4** (`Final.tex:919-924`): if a channel $\mathcal{M}$ satisfies
$0 < \lambda_{\min} I \le \mathcal{M}(\tau) \le \lambda_{\max} I$ for all density matrices
$\tau$, then for all density matrices $\rho, \sigma$,
$\frac{1}{2 \lambda_{\max}} \|\mathcal{M}(\rho - \sigma)\|_2^2 \le
D(\mathcal{M}(\rho) \| \mathcal{M}(\sigma)) \le
\frac{1}{2 \lambda_{\min}} \|\mathcal{M}(\rho - \sigma)\|_2^2$. -/
theorem prop_five_three_repaired {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : QuantumChannel m n) {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (hminmax : lamMin ≤ lamMax)
    (hbound : ∀ τ : Matrix m m ℂ, τ.IsDensityMatrix →
      lamMin • (1 : Matrix n n ℂ) ≤ M τ ∧ M τ ≤ lamMax • (1 : Matrix n n ℂ))
    {ρ σ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    ((ENNReal.ofReal (1 / (2 * lamMax) * Matrix.schattenNorm 2 (M (ρ - σ)) ^ 2) : ℝ≥0∞) :
        EReal) ≤
      Matrix.relativeEntropy (M ρ) (M σ) ∧
    Matrix.relativeEntropy (M ρ) (M σ) ≤
      ((ENNReal.ofReal (1 / (2 * lamMin) * Matrix.schattenNorm 2 (M (ρ - σ)) ^ 2) : ℝ≥0∞) :
        EReal) := by
  rw [show M (ρ - σ) = M ρ - M σ from M.map_sub ρ σ]
  exact relativeEntropy_bounds_of_smul_one (M.map_isDensityMatrix hρ) (M.map_isDensityMatrix hσ)
    hmin (lt_of_lt_of_le hmin hminmax) (hbound ρ hρ).1 (hbound σ hσ).1
    (hbound ρ hρ).2 (hbound σ hσ).2

private lemma fin2_diag_psd {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Matrix.diagonal ![(a : ℂ), (b : ℂ)]).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]; intro i
  fin_cases i <;> exact Complex.zero_le_real.mpr (by assumption)

private lemma fin2_smul_one_le_diag {a x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) :
    (a : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ Matrix.diagonal ![(x : ℂ), (y : ℂ)] := by
  rw [Matrix.le_iff]
  convert fin2_diag_psd (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) using 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]

private lemma fin2_diag_sub_conj_mul (a₁ a₂ b₁ b₂ : ℝ) :
    (Matrix.diagonal ![(a₁ : ℂ), a₂] - Matrix.diagonal ![(b₁ : ℂ), b₂])ᴴ *
      (Matrix.diagonal ![(a₁ : ℂ), a₂] - Matrix.diagonal ![(b₁ : ℂ), b₂]) =
    Matrix.diagonal ![(((a₁ - b₁) ^ 2 : ℝ) : ℂ), (((a₂ - b₂) ^ 2 : ℝ) : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← Complex.ofReal_sub, ← Complex.ofReal_mul, sq]

private lemma prop_five_three_ce_aux (M : QuantumChannel (Fin 2) (Fin 2))
    (hM_eq : ∀ τ : Matrix (Fin 2) (Fin 2) ℂ, τ.IsDensityMatrix →
      M τ = (1 / 2 : ℝ) • τ + (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(3 / 5 : ℂ), 2 / 5]
    let σ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (∀ τ : Matrix (Fin 2) (Fin 2) ℂ, τ.IsDensityMatrix →
      (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ M τ ∧ M τ ≤ (3 / 4 : ℝ) • 1) ∧
    ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
    Matrix.relativeEntropy (M ρ) (M σ) <
      ((ENNReal.ofReal (1 / (3 / 4 : ℝ) * Matrix.schattenNorm 2 (M (ρ - σ)) ^ 2) : ℝ≥0∞) :
        EReal) := by
  intro ρ σ
  have hM_bound : ∀ τ : Matrix (Fin 2) (Fin 2) ℂ, τ.IsDensityMatrix →
      (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ M τ ∧ M τ ≤ (3 / 4 : ℝ) • 1 := by
    intro τ hτ; refine ⟨Matrix.le_iff.mpr ?_, Matrix.le_iff.mpr ?_⟩
    · rw [show M τ - (1 / 4 : ℝ) • 1 = (1 / 2 : ℝ) • τ by rw [hM_eq τ hτ]; module]
      exact hτ.posSemidef.smul (by norm_num)
    · rw [show (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M τ = (1 / 2 : ℝ) • (1 - τ) by
        rw [hM_eq τ hτ]; module]
      exact (Matrix.le_iff.mp hτ.le_one).smul (by norm_num)
  have hρ_dm : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨by simpa [ρ] using fin2_diag_psd (a := 3 / 5) (b := 2 / 5) (by norm_num) (by norm_num),
      by simp [ρ, Matrix.trace, Fin.sum_univ_two]; norm_num⟩
  have hσ_dm : σ.IsDensityMatrix := Matrix.isDensityMatrix_maxMixed_fin_two
  have hMρ_eq : M ρ = Matrix.diagonal ![((11 / 20 : ℝ) : ℂ), ((9 / 20 : ℝ) : ℂ)] := by
    rw [hM_eq ρ hρ_dm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, Complex.real_smul] <;> norm_num
  have hMσ_eq : M σ = Matrix.diagonal ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
    rw [hM_eq σ hσ_dm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ, Complex.real_smul] <;> norm_num
  have hge920_ρ : (9 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ M ρ := by
    rw [hMρ_eq]
    exact fin2_smul_one_le_diag (x := 11 / 20) (y := 9 / 20) (by norm_num) (by norm_num)
  have hge920_σ : (9 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ M σ := by
    rw [hMσ_eq]; exact fin2_smul_one_le_diag (x := 1 / 2) (y := 1 / 2) (by norm_num) (by norm_num)
  have hnorm_sq : Matrix.schattenNorm 2 (M (ρ - σ)) ^ 2 = 1 / 200 := by
    rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, M.map_sub, hMρ_eq, hMσ_eq,
      fin2_diag_sub_conj_mul (11 / 20) (9 / 20) (1 / 2) (1 / 2)]
    simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  have hup := (relativeEntropy_bounds_of_smul_one (M.map_isDensityMatrix hρ_dm)
    (M.map_isDensityMatrix hσ_dm) (by norm_num : (0 : ℝ) < 9 / 20) (by norm_num : (0 : ℝ) < 1)
    hge920_ρ hge920_σ (by simpa using (M.map_isDensityMatrix hρ_dm).le_one)
    (by simpa using (M.map_isDensityMatrix hσ_dm).le_one)).2
  rw [← M.map_sub, hnorm_sq] at hup
  refine ⟨hM_bound, hρ_dm, hσ_dm, lt_of_le_of_lt hup ?_⟩
  rw [hnorm_sq, EReal.coe_ennreal_lt_coe_ennreal_iff, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num

/-- **Counterexample to literal Proposition 5.4** (`Final.tex:919-924`): the qubit depolarizing
channel $\mathcal{M} = \mathcal{D}_{1/2}$ satisfies $\frac{1}{4} I_2 \le \mathcal{M}(\tau) \le
\frac{3}{4} I_2$ for all density matrices $\tau$, yet for
$\rho = \mathrm{diag}(3/5, 2/5)$ and $\sigma = \frac{1}{2} I_2$,
$D(\mathcal{M}(\rho) \| \mathcal{M}(\sigma)) < \frac{1}{3/4} \|\mathcal{M}(\rho - \sigma)\|_2^2$,
refuting the missing `1 / 2` factor in the literal inequality. -/
theorem prop_five_three_counterexample :
    let M := depolarizingChannel (Fin 2) (1 / 2 : ℝ) (by norm_num)
    let lamMin : ℝ := 1 / 4
    let lamMax : ℝ := 3 / 4
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(3 / 5 : ℂ), 2 / 5]
    let σ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    0 < lamMin ∧ lamMin < lamMax ∧
      (∀ τ : Matrix (Fin 2) (Fin 2) ℂ, τ.IsDensityMatrix →
        lamMin • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ M τ ∧
        M τ ≤ lamMax • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      Matrix.relativeEntropy (M ρ) (M σ) <
        ((ENNReal.ofReal (1 / lamMax * Matrix.schattenNorm 2 (M (ρ - σ)) ^ 2) : ℝ≥0∞) :
          EReal) := by
  intro M lamMin lamMax ρ σ
  refine ⟨by norm_num, by norm_num, prop_five_three_ce_aux M fun τ hτ ↦ ?_⟩
  simp only [M, depolarizingChannel_apply, hτ.trace, one_smul, Fintype.card_fin]; norm_num

end Prop54

end Papers.arxiv_2411_19890

end
