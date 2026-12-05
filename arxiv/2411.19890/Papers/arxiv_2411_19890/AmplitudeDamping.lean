module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula Belzig, Li Gao, Graeme Smith, Peixue
   Wu, "Reverse-Type Data Processing Inequality", arXiv:2411.19890,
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
public import Papers.arxiv_2411_19890.TraceContraction
public import PaperLib.InformationTheory.QuantumChannel.HilbertSchmidt

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.PosDef

/-!
# Amplitude Damping Channels: Reverse DPI, Contraction, Erratum, Limits (`arXiv:2411.19890`)

Formalization of amplitude damping results from Sections 5.3, 6.2, 7, and Table 1 Row 5:
Lemma 6.3 (`traceContractCoeff_ampDampChannel`, `contractionCoeff_ampDampChannel_bounds`),
Proposition 5.7 (`relExpansionCoeff_ampDamp_pos`), the `(1/5, 19/100)` bound
(`nineteen_twentysevenths_le_relExpansionCoeff_ampDamp`,
`two_thirds_le_relExpansionCoeff_ampDamp_point`), Table 1 Row 5 Erratum 3
(`table1_row5_counterexample`, `relContractionCoeff_ampDamp_le_of_le`), and Section 7 boundary
limits (`tendsto_relEntropy_ratio_ampDamp_ket_one`, `tendsto_relEntropy_ratio_ampDamp_pauliX_bkm`,
`tendsto_relEntropy_ratio_ampDamp_pauliX`).

## Source correspondence

- `Final.tex:210`: `table1_row5_counterexample`, `relContractionCoeff_ampDamp_le_of_le`.
- `Final.tex:1164-1253`: `ampDampChannel_blochState`,
  `relExpansionCoeff_ampDamp_pos`.
- `Final.tex:1617-1644`:
  `traceContractCoeff_ampDampChannel`, `contractionCoeff_ampDampChannel_bounds`.
- `Final.tex:1670`: `nineteen_twentysevenths_le_relExpansionCoeff_ampDamp`,
  `two_thirds_le_relExpansionCoeff_ampDamp_point`.
- `Final.tex:1739-1753`: `tendsto_relEntropy_ratio_ampDamp_ket_one`,
  `tendsto_relEntropy_ratio_ampDamp_pauliX_bkm`, `tendsto_relEntropy_ratio_ampDamp_pauliX`.
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory Set Topology
open scoped ComplexOrder ENNReal Matrix MatrixOrder

namespace Papers.arxiv_2411_19890

/-! ### Lemma 6.3: Trace and Relative Entropy Contraction of Amplitude Damping -/

section Lemma63

private lemma traceless_hermitian_fin_two_eq {D : Matrix (Fin 2) (Fin 2) ℂ}
    (hD : D.IsHermitian) (htr : D.trace = 0) :
    D = !![((D 0 0).re : ℂ), D 0 1; star (D 0 1), -((D 0 0).re : ℂ)] := by
  have him : (D 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hD.eq 0) 0)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have h00 : D 0 0 = ((D 0 0).re : ℂ) := Complex.ext rfl (by simpa using him)
  have h11 : D 1 1 = -((D 0 0).re : ℂ) := by
    rw [Matrix.trace_fin_two] at htr; linear_combination htr - h00
  have h10 : D 1 0 = star (D 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hD.eq 1) 0).symm
  ext i j; fin_cases i <;> fin_cases j; exacts [h00, rfl, h10, h11]

/-- Exact trace-distance contraction coefficient of $\mathcal{A}_\gamma$ (`Final.tex:1624-1643`):
$\eta_{\mathcal{A}_\gamma}^{\mathrm{tr}} = \sqrt{1 - \gamma}$ for $\gamma \in [0, 1]$. -/
theorem traceContractCoeff_ampDampChannel {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    traceContractCoeff (ampDampChannel γ hγ) = Real.sqrt (1 - γ) := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
  refine le_antisymm ?_ ?_
  · refine traceContractCoeff_le_of_bound (ampDampChannel γ hγ) (Real.sqrt_nonneg _)
      fun ρ σ hρ hσ _ ↦ ?_
    let D := ρ - σ
    have hDeq : D = !![((D 0 0).re : ℂ), D 0 1; star (D 0 1), -((D 0 0).re : ℂ)] :=
      traceless_hermitian_fin_two_eq (hρ.isHermitian.sub hσ.isHermitian)
        (by rw [Matrix.trace_sub, hρ.trace, hσ.trace, sub_self])
    set x : ℝ := (D 0 0).re; set z : ℂ := D 0 1
    have hAD : ampDampChannel γ hγ D =
        !![(((1 - γ) * x : ℝ) : ℂ), (Real.sqrt (1 - γ) : ℂ) * z;
          star ((Real.sqrt (1 - γ) : ℂ) * z), -(((1 - γ) * x : ℝ) : ℂ)] := by
      conv_lhs => rw [hDeq, ampDampChannel_apply]
      ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    rw [hAD, Matrix.traceNorm_fin_two_traceless_hermitian, show Matrix.traceNorm D =
      2 * Real.sqrt (x ^ 2 + ‖z‖ ^ 2) by
        conv_lhs => rw [hDeq, Matrix.traceNorm_fin_two_traceless_hermitian]]
    have hzn : ‖(Real.sqrt (1 - γ) : ℂ) * z‖ ^ 2 = (1 - γ) * ‖z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt h1γ]
    have hsqx : ((1 - γ) * x) ^ 2 ≤ (1 - γ) * x ^ 2 := by
      have : 0 ≤ (1 - γ) * γ * x ^ 2 := mul_nonneg (mul_nonneg h1γ hγ.1) (sq_nonneg x); linarith
    have hrt := Real.sqrt_le_sqrt (by linarith :
      ((1 - γ) * x) ^ 2 + (1 - γ) * ‖z‖ ^ 2 ≤ (1 - γ) * (x ^ 2 + ‖z‖ ^ 2))
    rw [Real.sqrt_mul h1γ, ← hzn] at hrt; linarith
  · let ρ := blochState ![1, 0, 0]; let σ := blochState ![-1, 0, 0]
    have hρ : ρ.IsDensityMatrix :=
      (blochState_isDensityMatrix_iff _).mpr (by simp [dotProduct, Fin.sum_univ_three])
    have hσ : σ.IsDensityMatrix :=
      (blochState_isDensityMatrix_iff _).mpr (by simp [dotProduct, Fin.sum_univ_three])
    have hne : ρ ≠ σ := fun h ↦ by
      have := congrFun (congrFun h 0) 1; norm_num [ρ, σ, blochState_apply] at this
    have hdiff : ρ - σ = !![((0 : ℝ) : ℂ), (1 : ℂ); star (1 : ℂ), -((0 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [ρ, σ, blochState_apply]
    have hAdiff : ampDampChannel γ hγ (ρ - σ) = !![((0 : ℝ) : ℂ), (Real.sqrt (1 - γ) : ℂ);
        star ((Real.sqrt (1 - γ) : ℂ)), -((0 : ℝ) : ℂ)] := by
      rw [hdiff, ampDampChannel_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hw := le_traceContractCoeff_of_witness (ampDampChannel γ hγ) hρ hσ hne
    rw [show Matrix.traceNorm (ρ - σ) = 2 by
        rw [hdiff, Matrix.traceNorm_fin_two_traceless_hermitian]; norm_num,
      show Matrix.traceNorm (ampDampChannel γ hγ (ρ - σ)) = 2 * Real.sqrt (1 - γ) by
        rw [hAdiff, Matrix.traceNorm_fin_two_traceless_hermitian]
        simp [abs_of_nonneg (Real.sqrt_nonneg _)]] at hw
    linarith

/-- **Lemma 6.3** (`Final.tex:1617-1621`):
$1 - \gamma \le \eta_{\mathcal{A}_\gamma} \le \sqrt{1 - \gamma}$ for $\gamma \in [0, 1]$. -/
theorem contractionCoeff_ampDampChannel_bounds {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - γ) ≤ contractionCoeff (ampDampChannel γ hγ) ∧
      contractionCoeff (ampDampChannel γ hγ) ≤ ENNReal.ofReal (Real.sqrt (1 - γ)) := by
  have h := contractionCoeff_between_traceContractCoeff (ampDampChannel γ hγ)
  rwa [traceContractCoeff_ampDampChannel hγ, Real.sq_sqrt (sub_nonneg.mpr hγ.2)] at h

end Lemma63

/-! ### Bloch Representation and Composition of Amplitude Damping Channels -/

section BlochAndComp

/-- Canonical $3 \times 3$ Bloch matrix $T_\gamma = \mathrm{diag}(\sqrt{1-\gamma},
\sqrt{1-\gamma}, 1 - \gamma)$ of $\mathcal{A}_\gamma$. -/
@[expose] def ampDampMatrix (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ]

/-- Definitional expansion of `ampDampMatrix`. -/
theorem ampDampMatrix_def (γ : ℝ) :
    ampDampMatrix γ = Matrix.diagonal ![Real.sqrt (1 - γ), Real.sqrt (1 - γ), 1 - γ] := by rfl

/-- Action of $\mathcal{A}_\gamma$ on Bloch states (`Final.tex:1196`). -/
theorem ampDampChannel_blochState {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (w : Fin 3 → ℝ) :
    ampDampChannel γ hγ (blochState w) = blochState (ampDampMatrix γ *ᵥ w + ![0, 0, γ]) := by
  ext i j; rw [ampDampChannel_apply, blochState_apply, blochState_apply]
  fin_cases i <;> fin_cases j <;>
    simp [ampDampMatrix, Matrix.mulVec_diagonal, div_eq_inv_mul] <;> ring

private lemma ampDampChannel_diagonal {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (a b : ℂ) :
    ampDampChannel γ hγ (Matrix.diagonal ![a, b]) =
      Matrix.diagonal ![a + (γ : ℂ) * b, ((1 - γ : ℝ) : ℂ) * b] := by
  rw [ampDampChannel_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Composition law for amplitude damping channels (`Final.tex:1597`). -/
theorem ampDampChannel_comp_of_le {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hle : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 1) :
    let h1 : γ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₁, hle.trans hγ₂.le⟩
    let h2 : γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₁.trans hle, hγ₂.le⟩
    let δ : ℝ := (γ₂ - γ₁) / (1 - γ₁)
    let hδ : δ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hle) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    (ampDampChannel δ hδ).comp (ampDampChannel γ₁ h1) = ampDampChannel γ₂ h2 := by
  intro h1 h2 δ hδ; have hden : 0 < 1 - γ₁ := by linarith
  have h1δ : 1 - δ = (1 - γ₂) / (1 - γ₁) := by dsimp [δ]; field_simp [hden.ne']; ring
  have hsqrtC : (Real.sqrt (1 - δ) : ℂ) * (Real.sqrt (1 - γ₁) : ℂ) =
      (Real.sqrt (1 - γ₂) : ℂ) := mod_cast (by
    rw [h1δ, ← Real.sqrt_mul (div_nonneg (by linarith) hden.le)]
    congr 1; field_simp [hden.ne'] : Real.sqrt (1 - δ) * Real.sqrt (1 - γ₁) = Real.sqrt (1 - γ₂))
  have hc1 : (δ : ℂ) * (1 - (γ₁ : ℂ)) + (γ₁ : ℂ) = (γ₂ : ℂ) :=
    mod_cast (by dsimp [δ]; field_simp [hden.ne']; ring : δ * (1 - γ₁) + γ₁ = γ₂)
  have hc2 : (1 - (δ : ℂ)) * (1 - (γ₁ : ℂ)) = 1 - (γ₂ : ℂ) :=
    mod_cast (by rw [h1δ]; field_simp [hden.ne'] : (1 - δ) * (1 - γ₁) = 1 - γ₂)
  ext X i j; rw [QuantumChannel.comp_apply, ampDampChannel_apply, ampDampChannel_apply,
    ampDampChannel_apply]
  fin_cases i <;> fin_cases j <;> simp [Fin.isValue]
  · linear_combination (X 1 1) * hc1
  · linear_combination (X 0 1) * hsqrtC
  · linear_combination (X 1 0) * hsqrtC
  · linear_combination (X 1 1) * hc2

private lemma ampDamp_bloch_dot_le_one {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) {w : Fin 3 → ℝ}
    (hw : w ⬝ᵥ w ≤ 1) :
    (ampDampMatrix γ *ᵥ w + ![0, 0, γ]) ⬝ᵥ (ampDampMatrix γ *ᵥ w + ![0, 0, γ]) ≤ 1 := by
  rw [← blochState_isDensityMatrix_iff, ← ampDampChannel_blochState hγ w]
  exact (ampDampChannel γ hγ).map_isDensityMatrix ((blochState_isDensityMatrix_iff w).mpr hw)

private lemma one_sub_ampDamp_dot {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (w : Fin 3 → ℝ) :
    1 - (ampDampMatrix γ *ᵥ w + ![0, 0, γ]) ⬝ᵥ (ampDampMatrix γ *ᵥ w + ![0, 0, γ]) =
      (1 - γ) * (1 - w ⬝ᵥ w) + γ * (1 - γ) * (1 - w 2) ^ 2 := by
  simp [ampDampMatrix, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  linear_combination -(w 0 ^ 2 + w 1 ^ 2) * Real.sq_sqrt (sub_nonneg.mpr hγ.2)

private lemma ampDamp_dot_vec {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (w y : Fin 3 → ℝ) :
    (ampDampMatrix γ *ᵥ w + ![0, 0, γ]) ⬝ᵥ (ampDampMatrix γ *ᵥ y) =
      (1 - γ) * (w ⬝ᵥ y + γ * y 2 * (1 - w 2)) := by
  simp [ampDampMatrix, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  linear_combination (w 0 * y 0 + w 1 * y 1) * Real.sq_sqrt (sub_nonneg.mpr hγ.2)

private lemma ampDamp_vec_dot_self {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1) (y : Fin 3 → ℝ) :
    (ampDampMatrix γ *ᵥ y) ⬝ᵥ (ampDampMatrix γ *ᵥ y) =
      (1 - γ) * (y 0 ^ 2 + y 1 ^ 2) + (1 - γ) ^ 2 * y 2 ^ 2 := by
  simp [ampDampMatrix, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  linear_combination (y 0 ^ 2 + y 1 ^ 2) * Real.sq_sqrt (sub_nonneg.mpr hγ.2)

private lemma fin3_dotProduct_self_nonneg (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_three, ← sq]; positivity

private lemma fin3_dotProduct_self_pos_iff (v : Fin 3 → ℝ) : 0 < v ⬝ᵥ v ↔ v ≠ 0 := by
  refine ⟨fun h h0 ↦ by subst h0; simp at h, fun hne ↦
    lt_of_le_of_ne (fin3_dotProduct_self_nonneg v) fun h0 ↦ hne ?_⟩
  have hs : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using h0.symm
  ext i; fin_cases i <;> dsimp <;>
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)])

end BlochAndComp

/-! ### Analytic Ratio Bounds for `qubitAuxF` -/

section QubitAuxFRatio

private lemma lt_of_slope_pos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b)) (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hpos : ∀ t ∈ Set.Ioo a b, 0 < f' t) : f a < f b := by
  obtain ⟨c, hcb, hs⟩ := exists_hasDerivAt_eq_slope f f' hab hc hd
  exact sub_pos.mp ((div_pos_iff.mp (hs ▸ hpos c hcb)).elim (·.1) fun h ↦ by linarith)

private lemma hasDerivAt_log_one_add_sub_one_sub {t : ℝ} (hp : 1 + t ≠ 0) (hm : 1 - t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + s) - Real.log (1 - s)) ((1 + t)⁻¹ + (1 - t)⁻¹) t :=
  ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log (by simpa using hp)).sub
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log (by simpa using hm))).congr_deriv
    (by simp; ring)

private lemma auxH_pos {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 2 * x * (3 - x ^ 2) / ((1 - x ^ 2) * (3 + x ^ 2)) -
      (Real.log (1 + x) - Real.log (1 - x)) := by
  let auxH : ℝ → ℝ := fun s ↦
    2 * s * (3 - s ^ 2) / ((1 - s ^ 2) * (3 + s ^ 2)) - (Real.log (1 + s) - Real.log (1 - s))
  have hc : ContinuousOn auxH (Set.Icc 0 x) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t (ht : t ∈ Set.Icc 0 x) ↦
      mul_ne_zero (by nlinarith [ht.1, ht.2, hx.2]) (by positivity)).sub
      ((ContinuousOn.log (by fun_prop) fun t (h : t ∈ Set.Icc 0 x) ↦ by linarith [h.1]).sub
        (ContinuousOn.log (by fun_prop) fun t (h : t ∈ Set.Icc 0 x) ↦ by linarith [h.2, hx.2]))
  have hd : ∀ t ∈ Set.Ioo 0 x,
      HasDerivAt auxH (32 * t ^ 4 / ((1 - t ^ 2) ^ 2 * (3 + t ^ 2) ^ 2)) t := fun t ht ↦ by
    have ht1 : t < 1 := ht.2.trans hx.2; have hsq : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1]
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    refine ((((((hasDerivAt_id t).const_mul 2).mul ((hasDerivAt_const t (3 : ℝ)).sub hd2)).div
      (((hasDerivAt_const t (1 : ℝ)).sub hd2).mul ((hasDerivAt_const t (3 : ℝ)).add hd2))
      (by simpa using mul_ne_zero hsq (by positivity : 3 + t ^ 2 ≠ 0))).sub
      (hasDerivAt_log_one_add_sub_one_sub (by linarith [ht.1]) (by linarith))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]
    field_simp [(by linarith : 1 - t ≠ 0), (by linarith [ht.1] : 1 + t ≠ 0), hsq,
      (by positivity : 3 + t ^ 2 ≠ 0)]; ring
  simpa [auxH] using lt_of_slope_pos hx.1 hc hd fun t ht ↦ div_pos
    (mul_pos (by norm_num) (pow_pos ht.1 4))
    (mul_pos (pow_pos (by nlinarith [ht.1, ht.2, hx.2]) 2) (by positivity))

/-- Strict antitonicity of $x \mapsto (1 - f(x))(1 - x^2)/x^2$ on $(0, 1)$. -/
theorem strictAntiOn_one_sub_qubitAuxF_mul_div :
    StrictAntiOn (fun x : ℝ ↦ (1 - qubitAuxF x) * (1 - x ^ 2) / x ^ 2) (Set.Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  let g : ℝ → ℝ := fun t ↦ (1 - t ^ 2) / t ^ 2 -
    (1 - t ^ 2) ^ 2 / (2 * t ^ 3) * (Real.log (1 + t) - Real.log (1 - t))
  have hg_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      (1 - qubitAuxF t) * (1 - t ^ 2) / t ^ 2 = g t := by
    rw [qubitAuxF_of_mem_Ioo ht, Real.log_div (by linarith [ht.1]) (by linarith [ht.2])]
    dsimp [g]; field_simp [ht.1.ne']
  let dG : ℝ → ℝ := fun t ↦ -((1 - t ^ 2) * (3 + t ^ 2)) / (2 * t ^ 4) *
    (2 * t * (3 - t ^ 2) / ((1 - t ^ 2) * (3 + t ^ 2)) - (Real.log (1 + t) - Real.log (1 - t)))
  have hc_g : ContinuousOn g (Set.Icc a b) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t (ht : t ∈ Set.Icc a b) ↦
      pow_ne_zero 2 (lt_of_lt_of_le ha.1 ht.1).ne').sub
      ((ContinuousOn.div (by fun_prop) (by fun_prop) fun t (ht : t ∈ Set.Icc a b) ↦
        mul_ne_zero two_ne_zero (pow_ne_zero 3 (lt_of_lt_of_le ha.1 ht.1).ne')).mul
        ((ContinuousOn.log (by fun_prop) fun t (h : t ∈ Set.Icc a b) ↦ by linarith [h.1, ha.1]).sub
          (ContinuousOn.log (by fun_prop)
            fun t (h : t ∈ Set.Icc a b) ↦ by linarith [h.2, hb.2])))
  have hd : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun s ↦ -g s) (-dG t) t := fun t ht ↦ by
    have ht0 : 0 < t := lt_trans ha.1 ht.1; have ht1 : t < 1 := lt_trans ht.2 hb.2
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub hd2).div hd2 (pow_ne_zero 2 ht0.ne')
    have h2 := ((((hasDerivAt_const t (1 : ℝ)).sub hd2).pow 2).div (hd3.const_mul 2)
      (by simpa using mul_ne_zero two_ne_zero (pow_ne_zero 3 ht0.ne'))).mul
      (hasDerivAt_log_one_add_sub_one_sub (by linarith) (by linarith))
    refine (((h1.sub h2).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp [dG]; simp only [pow_one]; field_simp [ht0.ne', (by linarith : 1 - t ≠ 0),
      (by linarith : 1 + t ≠ 0), (by nlinarith : 1 - t ^ 2 ≠ 0), (by positivity : 3 + t ^ 2 ≠ 0)]
    ring
  have hlt := lt_of_slope_pos (f := fun s ↦ -g s) hab hc_g.neg hd fun t ht ↦ by
    have ht0 : 0 < t := lt_trans ha.1 ht.1; have ht1 : t < 1 := lt_trans ht.2 hb.2
    have h2 : -((1 - t ^ 2) * (3 + t ^ 2)) / (2 * t ^ 4) < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (by nlinarith) (by positivity)))
        (mul_pos two_pos (pow_pos ht0 4))
    exact neg_pos.mpr (mul_neg_of_neg_of_pos h2 (auxH_pos ⟨ht0, ht1⟩))
  dsimp only at hlt ⊢; rw [hg_eq ha, hg_eq hb]; linarith

/-- Explicit endpoint form of `strictAntiOn_one_sub_qubitAuxF_mul_div`. -/
theorem one_sub_qubitAuxF_div_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < 1) :
    1 - qubitAuxF y ≤ (y ^ 2 / x ^ 2) * ((1 - x ^ 2) / (1 - y ^ 2)) * (1 - qubitAuxF x) :=
  ((le_div_iff₀ (by nlinarith [hx, hxy])).mpr ((div_le_iff₀ (pow_pos (lt_of_lt_of_le hx hxy) 2)).mp
    (strictAntiOn_one_sub_qubitAuxF_mul_div.antitoneOn ⟨hx, hxy.trans_lt hy⟩
      ⟨lt_of_lt_of_le hx hxy, hy⟩ hxy))).trans_eq (by ring)

/-- Strict monotonicity of $x \mapsto f(x)/(1 - x^2)$ on $(0, 1)$. -/
theorem strictMonoOn_qubitAuxF_div_one_sub_sq :
    StrictMonoOn (fun x : ℝ ↦ qubitAuxF x / (1 - x ^ 2)) (Set.Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  let k : ℝ → ℝ := fun t ↦ (Real.log (1 + t) - Real.log (1 - t)) / (2 * t)
  have hk_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : qubitAuxF t / (1 - t ^ 2) = k t := by
    rw [qubitAuxF_of_mem_Ioo ht, Real.log_div (by linarith [ht.1]) (by linarith [ht.2])]
    dsimp [k]; field_simp [ht.1.ne', (by nlinarith [ht.1, ht.2] : 1 - t ^ 2 ≠ 0)]
  have hc : ContinuousOn k (Set.Icc a b) :=
    ((ContinuousOn.log (by fun_prop) fun t (h : t ∈ Set.Icc a b) ↦ by linarith [h.1, ha.1]).sub
      (ContinuousOn.log (by fun_prop)
        fun t (h : t ∈ Set.Icc a b) ↦ by linarith [h.2, hb.2])).div
      (by fun_prop) fun t (ht : t ∈ Set.Icc a b) ↦ by linarith [ht.1, ha.1]
  have hd : ∀ t ∈ Set.Ioo a b, HasDerivAt k
      ((2 * t / (1 - t ^ 2) - (Real.log (1 + t) - Real.log (1 - t))) / (2 * t ^ 2)) t :=
    fun t ht ↦ by
      have ht0 : 0 < t := lt_trans ha.1 ht.1; have ht1 : t < 1 := lt_trans ht.2 hb.2
      have hq := (hasDerivAt_log_one_add_sub_one_sub (by linarith) (by linarith)).div
        ((hasDerivAt_id t).const_mul 2) (by simpa using ht0.ne')
      refine (hq.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [id_eq]; field_simp [ht0.ne', (by linarith : 1 + t ≠ 0),
        (by linarith : 1 - t ≠ 0), (by nlinarith : 1 - t ^ 2 ≠ 0)]; ring
  have hlt := lt_of_slope_pos hab hc hd fun t ht ↦ by
    have ht0 : 0 < t := lt_trans ha.1 ht.1; have ht1 : t < 1 := lt_trans ht.2 hb.2
    have hlt1 := qubitAuxF_lt_one_of_mem_Ioo ⟨ht0, ht1⟩
    rw [qubitAuxF_of_mem_Ioo ⟨ht0, ht1⟩, Real.log_div (by linarith) (by linarith)] at hlt1
    have hmul := mul_lt_mul_of_pos_left hlt1
      (div_pos (mul_pos two_pos ht0) (by nlinarith : 0 < 1 - t ^ 2))
    have heq : 2 * t / (1 - t ^ 2) * ((1 - t ^ 2) / (2 * t) *
        (Real.log (1 + t) - Real.log (1 - t))) = Real.log (1 + t) - Real.log (1 - t) := by
      field_simp [ht0.ne', (by nlinarith : 1 - t ^ 2 ≠ 0)]
    exact div_pos (by linarith) (mul_pos two_pos (sq_pos_of_pos ht0))
  dsimp only; rwa [hk_eq ha, hk_eq hb]

/-- Uniform ratio comparison for `qubitAuxF` on $[0, 1)$. -/
theorem qubitAuxF_le_max_one_div_mul_qubitAuxF {x y : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    qubitAuxF y ≤ max 1 ((1 - y ^ 2) / (1 - x ^ 2)) * qubitAuxF x := by
  have hx_pos : 0 < qubitAuxF x := qubitAuxF_pos_of_mem_Ico hx
  rcases le_or_gt x y with hxy | hyx
  · exact (antitoneOn_qubitAuxF ⟨hx.1, hx.2.le⟩ ⟨hy.1, hy.2.le⟩ hxy).trans
      (by nlinarith [le_max_left (1 : ℝ) ((1 - y ^ 2) / (1 - x ^ 2))])
  · have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h1y : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hle : qubitAuxF y / (1 - y ^ 2) ≤ qubitAuxF x / (1 - x ^ 2) := by
      rcases hy.1.eq_or_lt with hy0 | hy0
      · rw [← hy0, qubitAuxF_zero]
        simpa using (div_le_div_iff₀ zero_lt_one h1x).mpr
          (by linarith [one_sub_sq_le_qubitAuxF ⟨hx.1, hx.2.le⟩])
      · exact strictMonoOn_qubitAuxF_div_one_sub_sq.monotoneOn
          ⟨hy0, hy.2⟩ ⟨lt_trans hy0 hyx, hx.2⟩ hyx.le
    calc qubitAuxF y = (1 - y ^ 2) * (qubitAuxF y / (1 - y ^ 2)) := by field_simp [h1y.ne']
      _ ≤ (1 - y ^ 2) * (qubitAuxF x / (1 - x ^ 2)) := mul_le_mul_of_nonneg_left hle h1y.le
      _ ≤ max 1 ((1 - y ^ 2) / (1 - x ^ 2)) * qubitAuxF x :=
          (by ring : (1 - y ^ 2) * (qubitAuxF x / (1 - x ^ 2)) =
            ((1 - y ^ 2) / (1 - x ^ 2)) * qubitAuxF x) ▸
            mul_le_mul_of_nonneg_right (le_max_right _ _) hx_pos.le

end QubitAuxFRatio

/-! ### Proposition 5.7 and Quantitative `(1/5, 19/100)` Expansion Bound -/

section AmpDampExpansion

private lemma one_sub_ampDamp_dot_le {γa γb : ℝ} (ha : γa ∈ Set.Ioo (0 : ℝ) 1)
    (hb : γb ∈ Set.Ioo (0 : ℝ) 1) {w : Fin 3 → ℝ} (hw : w ⬝ᵥ w ≤ 1) :
    1 - (ampDampMatrix γa *ᵥ w + ![0, 0, γa]) ⬝ᵥ (ampDampMatrix γa *ᵥ w + ![0, 0, γa]) ≤
      max ((1 - γa) / (1 - γb)) (γa * (1 - γa) / (γb * (1 - γb))) *
        (1 - (ampDampMatrix γb *ᵥ w + ![0, 0, γb]) ⬝ᵥ (ampDampMatrix γb *ᵥ w + ![0, 0, γb])) := by
  set K := max ((1 - γa) / (1 - γb)) (γa * (1 - γa) / (γb * (1 - γb)))
  have h1b : 0 < 1 - γb := sub_pos.mpr hb.2
  have hA : 1 - γa ≤ K * (1 - γb) := (div_le_iff₀ h1b).mp (le_max_left _ _)
  have hB : γa * (1 - γa) ≤ K * (γb * (1 - γb)) :=
    (div_le_iff₀ (mul_pos hb.1 h1b)).mp (le_max_right _ _)
  rw [one_sub_ampDamp_dot ⟨ha.1.le, ha.2.le⟩ w, one_sub_ampDamp_dot ⟨hb.1.le, hb.2.le⟩ w]
  nlinarith [sub_nonneg.mpr hw, sq_nonneg (1 - w 2)]

private lemma ampDamp_mulVec_ne_zero {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ Set.Ico (0 : ℝ) 1)
    {y : Fin 3 → ℝ} (hv₂ : ampDampMatrix γ₂ *ᵥ y ≠ 0) : ampDampMatrix γ₁ *ᵥ y ≠ 0 := by
  intro h; apply hv₂; have h1γ : 0 < 1 - γ₁ := sub_pos.mpr hγ₁.2
  have hz : (ampDampMatrix γ₁ *ᵥ y) ⬝ᵥ (ampDampMatrix γ₁ *ᵥ y) = 0 := by simp [h]
  rw [ampDamp_vec_dot_self ⟨hγ₁.1, hγ₁.2.le⟩] at hz
  have hs : y 0 ^ 2 + y 1 ^ 2 + (1 - γ₁) * y 2 ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith [hz])).resolve_left h1γ.ne'
  have hnn : 0 ≤ (1 - γ₁) * y 2 ^ 2 := mul_nonneg h1γ.le (sq_nonneg _)
  have hy : y = 0 := by
    ext i; fin_cases i <;> dsimp
    · exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (y 0), sq_nonneg (y 1)])
    · exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (y 0), sq_nonneg (y 1)])
    · have h2 : (1 - γ₁) * y 2 ^ 2 = 0 := by linarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left h1γ.ne')
  simp [hy]

private lemma ampDamp_uv_sq_le {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ Set.Icc (0 : ℝ) 1)
    (hγ₂ : γ₂ ∈ Set.Icc (0 : ℝ) 1) (h1γ₁ : γ₁ < 1) {α : ℝ} (hα : 0 < α) (w y : Fin 3 → ℝ) :
    ((ampDampMatrix γ₂ *ᵥ w + ![0, 0, γ₂]) ⬝ᵥ (ampDampMatrix γ₂ *ᵥ y)) ^ 2 ≤
      (1 + α) * ((1 - γ₂) / (1 - γ₁)) ^ 2 *
          ((ampDampMatrix γ₁ *ᵥ w + ![0, 0, γ₁]) ⬝ᵥ (ampDampMatrix γ₁ *ᵥ y)) ^ 2 +
        (1 + α⁻¹) * (1 - γ₂) ^ 2 * (γ₁ - γ₂) ^ 2 * y 2 ^ 2 * (1 - w 2) ^ 2 := by
  let A := (1 - γ₂) / (1 - γ₁) * ((ampDampMatrix γ₁ *ᵥ w + ![0, 0, γ₁]) ⬝ᵥ (ampDampMatrix γ₁ *ᵥ y))
  let B := (1 - γ₂) * (γ₂ - γ₁) * y 2 * (1 - w 2)
  have hrel : (ampDampMatrix γ₂ *ᵥ w + ![0, 0, γ₂]) ⬝ᵥ (ampDampMatrix γ₂ *ᵥ y) = A + B := by
    dsimp [A, B]; rw [ampDamp_dot_vec hγ₂, ampDamp_dot_vec hγ₁]
    field_simp [(sub_pos.mpr h1γ₁).ne']; ring
  have ham : (A + B) ^ 2 ≤ (1 + α) * A ^ 2 + (1 + α⁻¹) * B ^ 2 := by
    have : (1 + α) * A ^ 2 + (1 + α⁻¹) * B ^ 2 - (A + B) ^ 2 = (α * A - B) ^ 2 / α := by
      field_simp [hα.ne']; ring
    linarith [div_nonneg (sq_nonneg (α * A - B)) hα.le]
  rw [hrel]; refine ham.trans_eq ?_; dsimp [A, B]; ring

private lemma ampDamp_err_term_le {γ₁ γ₂ : ℝ} (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1) {w y : Fin 3 → ℝ}
    (hw : w ⬝ᵥ w ≤ 1) (hv₂ : ampDampMatrix γ₂ *ᵥ y ≠ 0) {α u_min : ℝ} (hα : 0 < α)
    (hu_min : 0 < u_min) :
    let u₂ := ampDampMatrix γ₂ *ᵥ w + ![0, 0, γ₂]
    let v₂ := ampDampMatrix γ₂ *ᵥ y
    u_min ≤ u₂ ⬝ᵥ u₂ →
    ((1 + α⁻¹) * (1 - γ₂) ^ 2 * (γ₁ - γ₂) ^ 2 * y 2 ^ 2 * (1 - w 2) ^ 2) /
        ((u₂ ⬝ᵥ u₂) * (v₂ ⬝ᵥ v₂)) * (1 - qubitAuxF (Real.sqrt (u₂ ⬝ᵥ u₂))) ≤
      ((1 + α⁻¹) * (γ₁ - γ₂) ^ 2 / (γ₂ * (1 - γ₂) * u_min)) * qubitAuxF (Real.sqrt (u₂ ⬝ᵥ u₂)) := by
  intro u₂ v₂ hu₂_min; have h2 : γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₂.1.le, hγ₂.2.le⟩
  have h1γ₂ : 0 < 1 - γ₂ := sub_pos.mpr hγ₂.2; have hden : 0 < γ₂ * (1 - γ₂) := mul_pos hγ₂.1 h1γ₂
  have hu₂_le := ampDamp_bloch_dot_le_one h2 hw; have hu₂_pos := lt_of_lt_of_le hu_min hu₂_min
  have hv₂_pos : 0 < v₂ ⬝ᵥ v₂ := (fin3_dotProduct_self_pos_iff v₂).mpr hv₂
  have hprod : ((1 - γ₂) ^ 2 * y 2 ^ 2) * (γ₂ * (1 - γ₂) * (1 - w 2) ^ 2) ≤
      (v₂ ⬝ᵥ v₂) * (1 - u₂ ⬝ᵥ u₂) := mul_le_mul
    (by dsimp [v₂]; rw [ampDamp_vec_dot_self h2 y]; exact le_add_of_nonneg_left (by positivity))
    (by dsimp [u₂]; rw [one_sub_ampDamp_dot h2 w]
        exact le_add_of_nonneg_left (mul_nonneg h1γ₂.le (sub_nonneg.mpr hw)))
    (by positivity) hv₂_pos.le
  set err_c := (1 + α⁻¹) * (γ₁ - γ₂) ^ 2 / (γ₂ * (1 - γ₂) * u_min)
  have hdiv_le : ((1 + α⁻¹) * (1 - γ₂) ^ 2 * (γ₁ - γ₂) ^ 2 * y 2 ^ 2 * (1 - w 2) ^ 2) /
      ((u₂ ⬝ᵥ u₂) * (v₂ ⬝ᵥ v₂)) ≤ err_c * (1 - u₂ ⬝ᵥ u₂) := by
    rw [div_le_iff₀ (mul_pos hu₂_pos hv₂_pos)]
    calc (1 + α⁻¹) * (1 - γ₂) ^ 2 * (γ₁ - γ₂) ^ 2 * y 2 ^ 2 * (1 - w 2) ^ 2
        = (1 + α⁻¹) * (γ₁ - γ₂) ^ 2 / (γ₂ * (1 - γ₂)) *
            (((1 - γ₂) ^ 2 * y 2 ^ 2) * (γ₂ * (1 - γ₂) * (1 - w 2) ^ 2)) := by
          field_simp [hγ₂.1.ne', h1γ₂.ne']
      _ ≤ (1 + α⁻¹) * (γ₁ - γ₂) ^ 2 / (γ₂ * (1 - γ₂)) * ((v₂ ⬝ᵥ v₂) * (1 - u₂ ⬝ᵥ u₂)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ (1 + α⁻¹) * (γ₁ - γ₂) ^ 2 / (γ₂ * (1 - γ₂)) *
            ((v₂ ⬝ᵥ v₂) * (1 - u₂ ⬝ᵥ u₂)) * (u₂ ⬝ᵥ u₂ / u_min) :=
          le_mul_of_one_le_right (mul_nonneg (by positivity)
            (mul_nonneg hv₂_pos.le (sub_nonneg.mpr hu₂_le))) ((one_le_div hu_min).mpr hu₂_min)
      _ = err_c * (1 - u₂ ⬝ᵥ u₂) * ((u₂ ⬝ᵥ u₂) * (v₂ ⬝ᵥ v₂)) := by
          dsimp [err_c]; field_simp [hden.ne', hu_min.ne']
  have herr_f := one_sub_sq_le_qubitAuxF ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hu₂_le⟩
  rw [Real.sq_sqrt hu₂_pos.le] at herr_f
  exact (mul_le_mul_of_nonneg_right hdiv_le (sub_nonneg.mpr (qubitAuxF_le_one _))).trans
    ((mul_le_of_le_one_right (mul_nonneg (by positivity) (sub_nonneg.mpr hu₂_le))
      (by linarith [qubitAuxF_nonneg (Real.sqrt (u₂ ⬝ᵥ u₂))])).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

private lemma ampDamp_angleFactor_interior_le {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1) (hgt : γ₂ < γ₁) {w y : Fin 3 → ℝ} (hw : w ⬝ᵥ w ≤ 1)
    (hv₂ : ampDampMatrix γ₂ *ᵥ y ≠ 0) {α u_min M C : ℝ} (hα : 0 < α) (hu_min : 0 < u_min) :
    let u₁ := ampDampMatrix γ₁ *ᵥ w + ![0, 0, γ₁]
    let u₂ := ampDampMatrix γ₂ *ᵥ w + ![0, 0, γ₂]
    u_min ≤ u₁ ⬝ᵥ u₁ → u_min ≤ u₂ ⬝ᵥ u₂ →
    (u₂ ⬝ᵥ u₂ ≤ u₁ ⬝ᵥ u₁ → u₁ ⬝ᵥ u₁ / (u₂ ⬝ᵥ u₂) ≤ M) →
    (1 + α) * ((1 - γ₂) / (1 - γ₁)) ^ 2 *
      max M (max ((1 - γ₁) / (1 - γ₂)) (γ₁ * (1 - γ₁) / (γ₂ * (1 - γ₂)))) ≤ C →
    (1 + (1 + α⁻¹) * (γ₁ - γ₂) ^ 2 / (γ₂ * (1 - γ₂) * u_min)) *
      max 1 (max ((1 - γ₂) / (1 - γ₁)) (γ₂ * (1 - γ₂) / (γ₁ * (1 - γ₁)))) ≤ C →
    qubitAngleFactor u₂ (ampDampMatrix γ₂ *ᵥ y) ≤
      C * qubitAngleFactor u₁ (ampDampMatrix γ₁ *ᵥ y) := by
  intro u₁ u₂ hu₁_min hu₂_min hM hC₁ hC₂
  have h1 : γ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₁.1.le, hγ₁.2.le⟩
  have h2 : γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₂.1.le, hγ₂.2.le⟩
  let v₁ := ampDampMatrix γ₁ *ᵥ y; let v₂ := ampDampMatrix γ₂ *ᵥ y
  set K₁ := max ((1 - γ₁) / (1 - γ₂)) (γ₁ * (1 - γ₁) / (γ₂ * (1 - γ₂)))
  set K₂ := max ((1 - γ₂) / (1 - γ₁)) (γ₂ * (1 - γ₂) / (γ₁ * (1 - γ₁)))
  have hu₁_le : u₁ ⬝ᵥ u₁ ≤ 1 := ampDamp_bloch_dot_le_one h1 hw
  have hu₂_le : u₂ ⬝ᵥ u₂ ≤ 1 := ampDamp_bloch_dot_le_one h2 hw
  have hu₁_pos := lt_of_lt_of_le hu_min hu₁_min; have hu₂_pos := lt_of_lt_of_le hu_min hu₂_min
  have hv₁_ne := ampDamp_mulVec_ne_zero ⟨hγ₁.1.le, hγ₁.2⟩ hv₂
  have hv₁_pos := (fin3_dotProduct_self_pos_iff v₁).mpr hv₁_ne
  have hv₂_pos := (fin3_dotProduct_self_pos_iff v₂).mpr hv₂
  have hv₁_le_v₂ : v₁ ⬝ᵥ v₁ ≤ v₂ ⬝ᵥ v₂ := by
    dsimp [v₁, v₂]; rw [ampDamp_vec_dot_self h1, ampDamp_vec_dot_self h2]
    have : 1 - γ₁ ≤ 1 - γ₂ := by linarith
    have : (1 - γ₁) ^ 2 ≤ (1 - γ₂) ^ 2 := by nlinarith [sub_pos.mpr hγ₁.2]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
  have h1u₁ : 1 - u₁ ⬝ᵥ u₁ ≤ K₁ * (1 - u₂ ⬝ᵥ u₂) := one_sub_ampDamp_dot_le hγ₁ hγ₂ hw
  have h1u₂ : 1 - u₂ ⬝ᵥ u₂ ≤ K₂ * (1 - u₁ ⬝ᵥ u₁) := one_sub_ampDamp_dot_le hγ₂ hγ₁ hw
  have h1f₂_nn : 0 ≤ 1 - qubitAuxF (Real.sqrt (u₂ ⬝ᵥ u₂)) := sub_nonneg.mpr (qubitAuxF_le_one _)
  have h1f₁_nn : 0 ≤ 1 - qubitAuxF (Real.sqrt (u₁ ⬝ᵥ u₁)) := sub_nonneg.mpr (qubitAuxF_le_one _)
  have hC_nn : 0 ≤ C := le_trans (mul_nonneg (by have := hγ₂.1; have := hγ₂.2; positivity)
    (le_trans zero_le_one (le_max_left _ _))) hC₂
  have hmain_ratio : (1 - qubitAuxF (Real.sqrt (u₂ ⬝ᵥ u₂))) / (u₂ ⬝ᵥ u₂) ≤
      max M K₁ * ((1 - qubitAuxF (Real.sqrt (u₁ ⬝ᵥ u₁))) / (u₁ ⬝ᵥ u₁)) := by
    rcases le_total (u₁ ⬝ᵥ u₁) (u₂ ⬝ᵥ u₂) with h12 | h21
    · rcases hu₂_le.eq_or_lt with hu₂_eq | hu₂_lt
      · have hu₁_eq : u₁ ⬝ᵥ u₁ = 1 := by rw [hu₂_eq, sub_self, mul_zero] at h1u₁; linarith
        rw [hu₂_eq, hu₁_eq, Real.sqrt_one, qubitAuxF_one]; norm_num
        exact Or.inl (by simpa [hu₁_eq, hu₂_eq] using hM (by rw [hu₁_eq, hu₂_eq]))
      · have haux := one_sub_qubitAuxF_div_le (Real.sqrt_pos.mpr hu₁_pos) (Real.sqrt_le_sqrt h12)
          ((Real.sqrt_lt' one_pos).mpr (by simpa using hu₂_lt))
        rw [Real.sq_sqrt hu₁_pos.le, Real.sq_sqrt hu₂_pos.le] at haux
        have hK_le : (1 - u₁ ⬝ᵥ u₁) / (1 - u₂ ⬝ᵥ u₂) ≤ K₁ :=
          (div_le_iff₀ (sub_pos.mpr hu₂_lt)).mpr h1u₁
        exact ((div_le_div_of_nonneg_right haux hu₂_pos.le).trans_eq
          (by field_simp [hu₁_pos.ne', hu₂_pos.ne', (sub_pos.mpr hu₂_lt).ne'])).trans
          (mul_le_mul_of_nonneg_right (hK_le.trans (le_max_right _ _))
            (div_nonneg h1f₁_nn hu₁_pos.le))
    · have hf_anti := antitoneOn_qubitAuxF ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hu₂_le⟩
        ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hu₁_le⟩ (Real.sqrt_le_sqrt h21)
      calc (1 - qubitAuxF (Real.sqrt (u₂ ⬝ᵥ u₂))) / (u₂ ⬝ᵥ u₂)
          ≤ (1 - qubitAuxF (Real.sqrt (u₁ ⬝ᵥ u₁))) / (u₂ ⬝ᵥ u₂) :=
            div_le_div_of_nonneg_right (by linarith) hu₂_pos.le
        _ = (u₁ ⬝ᵥ u₁ / (u₂ ⬝ᵥ u₂)) * ((1 - qubitAuxF (Real.sqrt (u₁ ⬝ᵥ u₁))) / (u₁ ⬝ᵥ u₁)) := by
            field_simp [hu₁_pos.ne', hu₂_pos.ne']
        _ ≤ max M K₁ * ((1 - qubitAuxF (Real.sqrt (u₁ ⬝ᵥ u₁))) / (u₁ ⬝ᵥ u₁)) :=
            mul_le_mul_of_nonneg_right ((hM h21).trans (le_max_left _ _))
              (div_nonneg h1f₁_nn hu₁_pos.le)
  have hf₂_le_f₁ : (1 + (1 + α⁻¹) * (γ₁ - γ₂) ^ 2 / (γ₂ * (1 - γ₂) * u_min)) *
      qubitAuxF (Real.sqrt (u₂ ⬝ᵥ u₂)) ≤ C * qubitAuxF (Real.sqrt (u₁ ⬝ᵥ u₁)) := by
    have hf₂_le : qubitAuxF (Real.sqrt (u₂ ⬝ᵥ u₂)) ≤
        max 1 K₂ * qubitAuxF (Real.sqrt (u₁ ⬝ᵥ u₁)) := by
      rcases hu₁_le.eq_or_lt with hu₁_eq | hu₁_lt
      · have hu₂_eq : u₂ ⬝ᵥ u₂ = 1 := by rw [hu₁_eq, sub_self, mul_zero] at h1u₂; linarith
        rw [hu₂_eq, hu₁_eq, Real.sqrt_one, qubitAuxF_one, mul_zero]
      · have hu₂_lt : u₂ ⬝ᵥ u₂ < 1 :=
          hu₂_le.lt_of_ne fun h2eq ↦ by rw [h2eq, sub_self, mul_zero] at h1u₁; linarith
        have hq := qubitAuxF_le_max_one_div_mul_qubitAuxF
          ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).mpr (by simpa using hu₁_lt)⟩
          ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).mpr (by simpa using hu₂_lt)⟩
        rw [Real.sq_sqrt hu₁_pos.le, Real.sq_sqrt hu₂_pos.le] at hq
        exact hq.trans (mul_le_mul_of_nonneg_right (max_le_max_left 1
          ((div_le_iff₀ (sub_pos.mpr hu₁_lt)).mpr h1u₂)) (qubitAuxF_nonneg _))
    exact (mul_le_mul_of_nonneg_left hf₂_le (by have := hγ₂.1; have := hγ₂.2; positivity)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC₂ (qubitAuxF_nonneg _))
  rw [qubitAngleFactor_of_ne_zero ((fin3_dotProduct_self_pos_iff u₂).mp hu₂_pos) hv₂,
    qubitAngleFactor_of_ne_zero ((fin3_dotProduct_self_pos_iff u₁).mp hu₁_pos) hv₁_ne]
  have huv_sq := ampDamp_uv_sq_le h1 h2 hγ₁.2 hα w y
  have herr_term := ampDamp_err_term_le (γ₁ := γ₁) hγ₂ hw hv₂ hα hu_min hu₂_min
  have hdiv : (u₂ ⬝ᵥ v₂) ^ 2 / ((u₂ ⬝ᵥ u₂) * (v₂ ⬝ᵥ v₂)) * (1 - qubitAuxF (Real.sqrt (u₂ ⬝ᵥ u₂))) ≤
      ((1 + α) * ((1 - γ₂) / (1 - γ₁)) ^ 2 *
          ((1 - qubitAuxF (Real.sqrt (u₂ ⬝ᵥ u₂))) / (u₂ ⬝ᵥ u₂))) * ((u₁ ⬝ᵥ v₁) ^ 2 / (v₂ ⬝ᵥ v₂)) +
        ((1 + α⁻¹) * (1 - γ₂) ^ 2 * (γ₁ - γ₂) ^ 2 * y 2 ^ 2 * (1 - w 2) ^ 2) /
          ((u₂ ⬝ᵥ u₂) * (v₂ ⬝ᵥ v₂)) * (1 - qubitAuxF (Real.sqrt (u₂ ⬝ᵥ u₂))) :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right huv_sq
      (mul_pos hu₂_pos hv₂_pos).le) h1f₂_nn).trans_eq (by ring)
  have h1m : (1 + α) * ((1 - γ₂) / (1 - γ₁)) ^ 2 *
        ((1 - qubitAuxF (Real.sqrt (u₂ ⬝ᵥ u₂))) / (u₂ ⬝ᵥ u₂)) ≤
      C * ((1 - qubitAuxF (Real.sqrt (u₁ ⬝ᵥ u₁))) / (u₁ ⬝ᵥ u₁)) :=
    calc _ ≤ (1 + α) * ((1 - γ₂) / (1 - γ₁)) ^ 2 *
          (max M K₁ * ((1 - qubitAuxF (Real.sqrt (u₁ ⬝ᵥ u₁))) / (u₁ ⬝ᵥ u₁))) :=
        mul_le_mul_of_nonneg_left hmain_ratio (mul_nonneg (by linarith) (sq_nonneg _))
      _ = ((1 + α) * ((1 - γ₂) / (1 - γ₁)) ^ 2 * max M K₁) *
          ((1 - qubitAuxF (Real.sqrt (u₁ ⬝ᵥ u₁))) / (u₁ ⬝ᵥ u₁)) := by ring
      _ ≤ C * ((1 - qubitAuxF (Real.sqrt (u₁ ⬝ᵥ u₁))) / (u₁ ⬝ᵥ u₁)) :=
        mul_le_mul_of_nonneg_right hC₁ (div_nonneg h1f₁_nn hu₁_pos.le)
  have hcomb : (1 + α) * ((1 - γ₂) / (1 - γ₁)) ^ 2 *
        ((1 - qubitAuxF (Real.sqrt (u₂ ⬝ᵥ u₂))) / (u₂ ⬝ᵥ u₂)) * ((u₁ ⬝ᵥ v₁) ^ 2 / (v₂ ⬝ᵥ v₂)) ≤
      C * ((u₁ ⬝ᵥ v₁) ^ 2 / ((u₁ ⬝ᵥ u₁) * (v₁ ⬝ᵥ v₁)) *
        (1 - qubitAuxF (Real.sqrt (u₁ ⬝ᵥ u₁)))) :=
    (mul_le_mul h1m (div_le_div_of_nonneg_left (sq_nonneg (u₁ ⬝ᵥ v₁)) hv₁_pos hv₁_le_v₂)
      (div_nonneg (sq_nonneg _) hv₂_pos.le)
      (mul_nonneg hC_nn (div_nonneg h1f₁_nn hu₁_pos.le))).trans_eq (by ring)
  linarith

private lemma ampDamp_expansion_h1_h2 {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1) (hle : γ₂ < γ₁) :
    let c₁ := (1 - γ₂) / (1 - γ₁)
    let K₁ := max ((1 - γ₁) / (1 - γ₂)) (γ₁ * (1 - γ₁) / (γ₂ * (1 - γ₂)))
    (∀ y : Fin 3 → ℝ, Real.sqrt ((ampDampMatrix γ₂ *ᵥ y) ⬝ᵥ (ampDampMatrix γ₂ *ᵥ y)) ≤
      c₁ * Real.sqrt ((ampDampMatrix γ₁ *ᵥ y) ⬝ᵥ (ampDampMatrix γ₁ *ᵥ y))) ∧
    (∀ w : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 →
      K₁⁻¹ * (1 - (ampDampMatrix γ₁ *ᵥ w + ![0, 0, γ₁]) ⬝ᵥ
        (ampDampMatrix γ₁ *ᵥ w + ![0, 0, γ₁])) ≤
        1 - (ampDampMatrix γ₂ *ᵥ w + ![0, 0, γ₂]) ⬝ᵥ (ampDampMatrix γ₂ *ᵥ w + ![0, 0, γ₂])) := by
  intro c₁ K₁; have h1γ₁ := sub_pos.mpr hγ₁.2; have h1γ₂ := sub_pos.mpr hγ₂.2
  have hK₁ : 0 < K₁ := lt_of_lt_of_le (div_pos h1γ₁ h1γ₂) (le_max_left _ _)
  refine ⟨fun y ↦ ?_, fun w hw ↦ (inv_mul_le_iff₀ hK₁).mpr (one_sub_ampDamp_dot_le hγ₁ hγ₂ hw)⟩
  dsimp only [c₁]; rw [← Real.sqrt_sq (div_pos h1γ₂ h1γ₁).le, ← Real.sqrt_mul (sq_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  rw [ampDamp_vec_dot_self ⟨hγ₂.1.le, hγ₂.2.le⟩ y, ampDamp_vec_dot_self ⟨hγ₁.1.le, hγ₁.2.le⟩ y]
  have h12 : 1 ≤ (1 - γ₂) / (1 - γ₁) := (one_le_div h1γ₁).mpr (by linarith)
  have h1_eq : (1 - γ₂) / (1 - γ₁) * (1 - γ₁) = 1 - γ₂ := by field_simp [h1γ₁.ne']
  have h2_eq : ((1 - γ₂) / (1 - γ₁)) ^ 2 * (1 - γ₁) ^ 2 = (1 - γ₂) ^ 2 := by field_simp [h1γ₁.ne']
  have hsq_ge : 1 - γ₂ ≤ ((1 - γ₂) / (1 - γ₁)) ^ 2 * (1 - γ₁) := by nlinarith
  nlinarith [sq_nonneg (y 2), (by positivity : 0 ≤ y 0 ^ 2 + y 1 ^ 2), h1γ₁]

/-- **Proposition 5.7** (`Final.tex:1177-1182`):
for any $\gamma_1, \gamma_2 \in (0, 1)$, $\widecheck{\eta}_{\mathcal{A}_{\gamma_1},
\mathcal{A}_{\gamma_2}} > 0$. -/
theorem relExpansionCoeff_ampDamp_pos {γ₁ γ₂ : ℝ} (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < relExpansionCoeff (ampDampChannel γ₁ ⟨hγ₁.1.le, hγ₁.2.le⟩)
      (ampDampChannel γ₂ ⟨hγ₂.1.le, hγ₂.2.le⟩) := by
  have h1 : γ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₁.1.le, hγ₁.2.le⟩
  have h2 : γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₂.1.le, hγ₂.2.le⟩
  by_cases hle : γ₁ ≤ γ₂
  · let δ : ℝ := (γ₂ - γ₁) / (1 - γ₁)
    have hδ : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hle) (by linarith [hγ₁.2]),
      (div_le_one (by linarith [hγ₁.2])).mpr (by linarith [hγ₁.1, hγ₂.2])⟩
    refine lt_of_lt_of_le zero_lt_one (ENNReal.ofReal_one ▸
      le_relExpansionCoeff_of_forall (ampDampChannel γ₁ h1) (ampDampChannel γ₂ h2) zero_le_one
        fun ρ σ hρ hσ _ ↦ ?_)
    simp only [ENNReal.ofReal_one, EReal.coe_ennreal_one, one_mul]
    rw [← ampDampChannel_comp_of_le hγ₁.1.le hle hγ₂.2,
      QuantumChannel.comp_apply, QuantumChannel.comp_apply]
    exact (ampDampChannel δ hδ).relativeEntropy_map_le_of_isDensityMatrix
      ((ampDampChannel γ₁ h1).map_isDensityMatrix hρ)
      ((ampDampChannel γ₁ h1).map_isDensityMatrix hσ)
  · push Not at hle
    have h1γ₁ := sub_pos.mpr hγ₁.2; have h1γ₂ := sub_pos.mpr hγ₂.2
    let K₁ := max ((1 - γ₁) / (1 - γ₂)) (γ₁ * (1 - γ₁) / (γ₂ * (1 - γ₂)))
    let K₂ := max ((1 - γ₂) / (1 - γ₁)) (γ₂ * (1 - γ₂) / (γ₁ * (1 - γ₁)))
    let δ := 1 / (2 * max 1 K₁)
    let c₅ := max (K₂ / δ) (max (2 * ((1 - γ₂) / (1 - γ₁)) ^ 2 * max 2 K₁)
      ((1 + 4 * (γ₁ - γ₂) ^ 2 / (γ₂ * (1 - γ₂))) * max 1 K₂))
    have hK₁ : 0 < K₁ := lt_of_lt_of_le (div_pos h1γ₁ h1γ₂) (le_max_left _ _)
    have hK₂ : 0 < K₂ := lt_of_lt_of_le (div_pos h1γ₂ h1γ₁) (le_max_left _ _)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hc₅ : 0 < c₅ := lt_of_lt_of_le (div_pos hK₂ hδ) (le_max_left _ _)
    obtain ⟨h1b, h2b⟩ := ampDamp_expansion_h1_h2 hγ₁ hγ₂ hle
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity))
      (qubit_le_relExpansionCoeff (ampDampChannel γ₁ h1) (ampDampChannel γ₂ h2)
        (ampDampMatrix γ₁) (ampDampMatrix γ₂) ![0, 0, γ₁] ![0, 0, γ₂]
        (fun w _ ↦ ampDampChannel_blochState h1 w) (fun w _ ↦ ampDampChannel_blochState h2 w)
        (div_pos h1γ₂ h1γ₁) (inv_pos.mpr hK₁) hc₅ h1b h2b fun w y hw hv₂ ↦ ?_)
    set u₁ := ampDampMatrix γ₁ *ᵥ w + ![0, 0, γ₁]; set u₂ := ampDampMatrix γ₂ *ᵥ w + ![0, 0, γ₂]
    have hu₁_le : u₁ ⬝ᵥ u₁ ≤ 1 := ampDamp_bloch_dot_le_one h1 hw
    have hu₁_nn := fin3_dotProduct_self_nonneg u₁
    by_cases hbranch : δ ≤ 1 - u₂ ⬝ᵥ u₂
    · have h1u_bound₂ : 1 - u₂ ⬝ᵥ u₂ ≤ K₂ * (1 - u₁ ⬝ᵥ u₁) := one_sub_ampDamp_dot_le hγ₂ hγ₁ hw
      have h1u₁ : δ / K₂ ≤ 1 - u₁ ⬝ᵥ u₁ := (div_le_iff₀ hK₂).mpr (by linarith)
      have hf₁ : δ / K₂ ≤ qubitAngleFactor u₁ (ampDampMatrix γ₁ *ᵥ y) :=
        le_trans (by rwa [← Real.sq_sqrt hu₁_nn] at h1u₁)
          ((one_sub_sq_le_qubitAuxF ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hu₁_le⟩).trans
            (qubitAuxF_le_qubitAngleFactor hu₁_le))
      calc qubitAngleFactor u₂ (ampDampMatrix γ₂ *ᵥ y) ≤ 1 := qubitAngleFactor_le_one _ _
        _ = (K₂ / δ) * (δ / K₂) := by field_simp [hK₂.ne', hδ.ne']
        _ ≤ c₅ * qubitAngleFactor u₁ (ampDampMatrix γ₁ *ᵥ y) :=
            mul_le_mul (le_max_left _ _) hf₁ (div_nonneg hδ.le hK₂.le) hc₅.le
    · push Not at hbranch
      have hδ_le_half : δ ≤ 1 / 2 := by
        have := le_max_left (1 : ℝ) K₁; dsimp [δ]; rw [div_le_iff₀ (by positivity)]; linarith
      have hK₁δ : K₁ * δ ≤ 1 / 2 := by
        have := le_max_right (1 : ℝ) K₁; dsimp [δ]; rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      have h1u_bound₁ : 1 - u₁ ⬝ᵥ u₁ ≤ K₁ * (1 - u₂ ⬝ᵥ u₂) := one_sub_ampDamp_dot_le hγ₁ hγ₂ hw
      refine ampDamp_angleFactor_interior_le hγ₁ hγ₂ hle hw hv₂ one_pos (by norm_num)
        (by nlinarith : 1 / 2 ≤ u₁ ⬝ᵥ u₁) (by linarith : 1 / 2 ≤ u₂ ⬝ᵥ u₂) (M := 2)
        (fun _ ↦ (div_le_iff₀ (by linarith)).mpr (by linarith)) ?_ ?_
      · exact (show (1 + (1 : ℝ)) * ((1 - γ₂) / (1 - γ₁)) ^ 2 * max 2 K₁ =
          2 * ((1 - γ₂) / (1 - γ₁)) ^ 2 * max 2 K₁ by ring) ▸ (le_max_left _ _).trans
          (le_max_right _ _)
      · have hle2 : (1 + (1 + (1 : ℝ)⁻¹) * (γ₁ - γ₂) ^ 2 / (γ₂ * (1 - γ₂) * (1 / 2))) *
            max 1 K₂ = (1 + 4 * (γ₁ - γ₂) ^ 2 / (γ₂ * (1 - γ₂))) * max 1 K₂ := by
          field_simp [(mul_pos hγ₂.1 h1γ₂).ne']; ring
        exact hle2 ▸ (le_max_right _ _).trans (le_max_right _ _)

private lemma fin3_abs_sqrt_sub_le (u₁ u₂ : Fin 3 → ℝ) :
    Real.sqrt (u₁ ⬝ᵥ u₁) - Real.sqrt (u₂ ⬝ᵥ u₂) ≤ Real.sqrt ((u₁ - u₂) ⬝ᵥ (u₁ - u₂)) := by
  have h1 := fin3_dotProduct_self_nonneg u₁; have h2 := fin3_dotProduct_self_nonneg u₂
  by_cases hsign : Real.sqrt (u₁ ⬝ᵥ u₁) ≤ Real.sqrt (u₂ ⬝ᵥ u₂)
  · linarith [Real.sqrt_nonneg ((u₁ - u₂) ⬝ᵥ (u₁ - u₂))]
  · have hcs_sq : (u₁ ⬝ᵥ u₂) ^ 2 ≤ (u₁ ⬝ᵥ u₁) * (u₂ ⬝ᵥ u₂) := by
      have hc : (u₁ ⨯₃ u₂) ⬝ᵥ (u₁ ⨯₃ u₂) = (u₁ ⬝ᵥ u₁) * (u₂ ⬝ᵥ u₂) - (u₁ ⬝ᵥ u₂) ^ 2 := by
        simp [dotProduct, cross_apply, Fin.sum_univ_three]; ring
      linarith [fin3_dotProduct_self_nonneg (u₁ ⨯₃ u₂)]
    have hcs : u₁ ⬝ᵥ u₂ ≤ Real.sqrt (u₁ ⬝ᵥ u₁) * Real.sqrt (u₂ ⬝ᵥ u₂) :=
      (Real.sqrt_mul h1 _).symm ▸ Real.le_sqrt_of_sq_le hcs_sq
    have hdiff : (u₁ - u₂) ⬝ᵥ (u₁ - u₂) = u₁ ⬝ᵥ u₁ - 2 * (u₁ ⬝ᵥ u₂) + u₂ ⬝ᵥ u₂ := by
      simp [dotProduct, Fin.sum_univ_three]; ring
    exact Real.le_sqrt_of_sq_le (by rw [hdiff]; nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2])

/-- Explicit lower bound $\frac{19}{27} \le \widecheck{\eta}_{\mathcal{A}_{1/5},
\mathcal{A}_{19/100}}$ (`Final.tex:231, 1670`). -/
theorem nineteen_twentysevenths_le_relExpansionCoeff_ampDamp :
    let h15 : (1 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    let h19 : (19 / 100 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    ENNReal.ofReal (19 / 27) ≤
      relExpansionCoeff (ampDampChannel (1 / 5) h15) (ampDampChannel (19 / 100) h19) := by
  intro h15 h19
  have h15_o : (1 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h19_o : (19 / 100 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨h1, h2⟩ := ampDamp_expansion_h1_h2 h15_o h19_o (by norm_num)
  have h1' : ∀ y, Real.sqrt ((ampDampMatrix (19 / 100) *ᵥ y) ⬝ᵥ (ampDampMatrix (19 / 100) *ᵥ y)) ≤
      (81 / 80 : ℝ) * Real.sqrt ((ampDampMatrix (1 / 5) *ᵥ y) ⬝ᵥ (ampDampMatrix (1 / 5) *ᵥ y)) :=
    fun y ↦ (h1 y).trans_eq (by norm_num)
  have h2' : ∀ w, w ⬝ᵥ w ≤ 1 →
      (1539 / 1600 : ℝ) * (1 - (ampDampMatrix (1 / 5) *ᵥ w + ![0, 0, 1 / 5]) ⬝ᵥ
        (ampDampMatrix (1 / 5) *ᵥ w + ![0, 0, 1 / 5])) ≤
      1 - (ampDampMatrix (19 / 100) *ᵥ w + ![0, 0, 19 / 100]) ⬝ᵥ
        (ampDampMatrix (19 / 100) *ᵥ w + ![0, 0, 19 / 100]) := fun w hw ↦
    le_trans (mul_le_mul_of_nonneg_right (by norm_num)
      (sub_nonneg.mpr (ampDamp_bloch_dot_le_one h15 hw))) (h2 w hw)
  have h3 : ∀ w y : Fin 3 → ℝ, w ⬝ᵥ w ≤ 1 → ampDampMatrix (19 / 100) *ᵥ y ≠ 0 →
      qubitAngleFactor (ampDampMatrix (19 / 100) *ᵥ w + ![0, 0, 19 / 100])
          (ampDampMatrix (19 / 100) *ᵥ y) ≤
        (4 / 3 : ℝ) * qubitAngleFactor (ampDampMatrix (1 / 5) *ᵥ w + ![0, 0, 1 / 5])
          (ampDampMatrix (1 / 5) *ᵥ y) := by
    intro w y hw hv₂
    set u₁ := ampDampMatrix (1 / 5) *ᵥ w + ![0, 0, 1 / 5]
    set u₂ := ampDampMatrix (19 / 100) *ᵥ w + ![0, 0, 19 / 100]
    have hu₁_le : u₁ ⬝ᵥ u₁ ≤ 1 := ampDamp_bloch_dot_le_one h15 hw
    have hu₁_nn := fin3_dotProduct_self_nonneg u₁; have hu₂_nn := fin3_dotProduct_self_nonneg u₂
    have hdiff_u : (u₁ - u₂) ⬝ᵥ (u₁ - u₂) ≤ (1 / 50 : ℝ) ^ 2 := by
      have ha_lo : (89 / 100 : ℝ) < Real.sqrt (4 / 5) := Real.lt_sqrt_of_sq_lt (by norm_num)
      have ha_hi : Real.sqrt (4 / 5) ≤ (9 / 10 : ℝ) := by rw [Real.sqrt_le_iff]; norm_num
      have hrt19 : Real.sqrt (81 / 100) = 9 / 10 := by
        rw [show (81 / 100 : ℝ) = (9 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hadiff : (Real.sqrt (4 / 5) - Real.sqrt (81 / 100)) ^ 2 ≤ 1 / 10000 := by
        rw [hrt19]; nlinarith
      have hdot_w : w ⬝ᵥ w = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
        simp [dotProduct, Fin.sum_univ_three, sq]
      have hw2_ge : -1 ≤ w 2 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      have hvec (γ : ℝ) (i : Fin 3) : (ampDampMatrix γ *ᵥ w + ![0, 0, γ]) i =
          ![Real.sqrt (1 - γ) * w 0, Real.sqrt (1 - γ) * w 1, (1 - γ) * w 2 + γ] i := by
        fin_cases i <;> simp [ampDampMatrix, Matrix.mulVec_diagonal]
      have hdot_diff : (u₁ - u₂) ⬝ᵥ (u₁ - u₂) =
          (Real.sqrt (4 / 5) - Real.sqrt (81 / 100)) ^ 2 * (w 0 ^ 2 + w 1 ^ 2) +
            ((1 - w 2) / 100) ^ 2 := by
        simp only [u₁, u₂, dotProduct, Fin.sum_univ_three, Pi.sub_apply, hvec,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num; ring
      rw [hdot_diff]; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    have hdist : Real.sqrt ((u₁ - u₂) ⬝ᵥ (u₁ - u₂)) ≤ 1 / 50 :=
      (Real.sqrt_le_sqrt hdiff_u).trans_eq (Real.sqrt_sq (by norm_num))
    have hrt425 : Real.sqrt (4 / 25 : ℝ) = 2 / 5 := by
      rw [show (4 / 25 : ℝ) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    by_cases hsmall : u₁ ⬝ᵥ u₁ ≤ 4 / 25 ∨ u₂ ⬝ᵥ u₂ ≤ 4 / 25
    · have hrt_u₁ : Real.sqrt (u₁ ⬝ᵥ u₁) ≤ 21 / 50 := by
        rcases hsmall with hs | hs
        · linarith [Real.sqrt_le_sqrt hs, hrt425]
        · linarith [Real.sqrt_le_sqrt hs, hrt425, fin3_abs_sqrt_sub_le u₁ u₂]
      have hu₁_ub : u₁ ⬝ᵥ u₁ ≤ 441 / 2500 := by
        rw [← Real.sq_sqrt hu₁_nn]; nlinarith [Real.sqrt_nonneg (u₁ ⬝ᵥ u₁)]
      have h1f := one_sub_sq_le_qubitAuxF ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr hu₁_le⟩
      rw [Real.sq_sqrt hu₁_nn] at h1f
      have h34 : (3 / 4 : ℝ) ≤ qubitAngleFactor u₁ (ampDampMatrix (1 / 5) *ᵥ y) :=
        le_trans (by linarith) (h1f.trans (qubitAuxF_le_qubitAngleFactor hu₁_le))
      linarith [qubitAngleFactor_le_one u₂ (ampDampMatrix (19 / 100) *ᵥ y)]
    · push Not at hsmall
      refine ampDamp_angleFactor_interior_le h15_o h19_o (by norm_num) hw hv₂
        (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (0 : ℝ) < 4 / 25)
        hsmall.1.le hsmall.2.le (M := 441 / 400) ?_ (by norm_num) (by norm_num)
      intro _
      have hrt₂_ge : (2 / 5 : ℝ) ≤ Real.sqrt (u₂ ⬝ᵥ u₂) := hrt425 ▸ Real.sqrt_le_sqrt hsmall.2.le
      have hrt_rat : Real.sqrt (u₁ ⬝ᵥ u₁) ≤ (21 / 20 : ℝ) * Real.sqrt (u₂ ⬝ᵥ u₂) := by
        linarith [fin3_abs_sqrt_sub_le u₁ u₂]
      rw [div_le_iff₀ (by linarith [hsmall.2]), ← Real.sq_sqrt hu₁_nn, ← Real.sq_sqrt hu₂_nn]
      nlinarith [Real.sqrt_nonneg (u₁ ⬝ᵥ u₁), Real.sqrt_nonneg (u₂ ⬝ᵥ u₂)]
  exact (le_of_eq (by norm_num)).trans (qubit_le_relExpansionCoeff (ampDampChannel (1 / 5) h15)
    (ampDampChannel (19 / 100) h19) (ampDampMatrix (1 / 5)) (ampDampMatrix (19 / 100))
    ![0, 0, 1 / 5] ![0, 0, 19 / 100]
    (fun w _ ↦ ampDampChannel_blochState h15 w) (fun w _ ↦ ampDampChannel_blochState h19 w)
    (by norm_num) (by norm_num) (by norm_num) h1' h2' h3)

/-- Quantitative bound $\frac{2}{3} \le \widecheck{\eta}_{\mathcal{A}_{1/5},
\mathcal{A}_{19/100}}$ used in Section 6.2 (`Final.tex:231, 1670`). -/
theorem two_thirds_le_relExpansionCoeff_ampDamp_point :
    let h15 : (1 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    let h19 : (19 / 100 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    ENNReal.ofReal (2 / 3) ≤
      relExpansionCoeff (ampDampChannel (1 / 5) h15) (ampDampChannel (19 / 100) h19) :=
  (ENNReal.ofReal_le_ofReal (by norm_num)).trans
    nineteen_twentysevenths_le_relExpansionCoeff_ampDamp

end AmpDampExpansion

/-! ### Diagonal Relative Entropy Helper and Table 1 Row 5 Erratum -/

section ErratumTable1Row5

private lemma ofReal_div_mem_relRatioSet
    (N M : QuantumChannel (Fin 2) (Fin 2)) {ρ σ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσpd : σ.PosDef) (hne : ρ ≠ σ)
    (hMne : M ρ ≠ M σ) {r₁ r₂ : ℝ}
    (hD1 : Matrix.relativeEntropy (N ρ) (N σ) = (r₁ : EReal))
    (hD2 : Matrix.relativeEntropy (M ρ) (M σ) = (r₂ : EReal)) :
    0 < r₂ ∧ ENNReal.ofReal (r₁ / r₂) ∈ relRatioSet N M := by
  have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hσpd.mulVec_injective]; exact bot_le
  have hr₂_pos : 0 < r₂ := by
    have h0 := (M.map_isDensityMatrix hρ).relativeEntropy_pos_of_ne
      (M.map_isDensityMatrix hσ) hMne
    rwa [hD2, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h0
  rw [relRatioSet_def]
  refine ⟨hr₂_pos, ρ, σ, hρ, hσ, hne, hker, Or.inl hMne, by rw [hD1]; simp, ?_⟩
  rw [hD1, hD2, ENNReal.ofReal_div_of_pos hr₂_pos]; simp

private lemma cfc_diagonal_ofReal {r : Type*} [Fintype r] [DecidableEq r]
    (d : r → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun k : r ↦ (d k : ℂ)) =
      Matrix.diagonal fun k : r ↦ (f (d k) : ℂ) := by
  refine Matrix.toEuclideanLin.injective ((EuclideanSpace.basisFun r ℂ).toBasis.ext fun k ↦ ?_)
  have hH : (Matrix.diagonal fun j : r ↦ (d j : ℂ)).IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.conjTranspose_apply, eq_comm]
  have heig : (Matrix.diagonal fun j : r ↦ (d j : ℂ)).toEuclideanLin
      (EuclideanSpace.basisFun r ℂ k) = (d k : ℂ) • EuclideanSpace.basisFun r ℂ k := by
    ext j
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, eq_comm]
  simp only [OrthonormalBasis.coe_toBasis]
  rw [hH.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig]
  ext j; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, eq_comm]

private lemma relativeEntropy_diagonal_eq {r : Type*} [Fintype r] [DecidableEq r]
    (p q : r → ℝ) (hq : ∀ i, 0 < q i) :
    Matrix.relativeEntropy (Matrix.diagonal fun i ↦ (p i : ℂ))
        (Matrix.diagonal fun i ↦ (q i : ℂ)) =
      ((∑ i : r, p i * (Real.log (p i) - Real.log (q i)) : ℝ) : EReal) := by
  have hB : (Matrix.diagonal fun i ↦ (q i : ℂ)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i ↦ mod_cast hq i
  rw [Matrix.relativeEntropy_of_posDef hB, cfc_diagonal_ofReal, cfc_diagonal_ofReal]
  have hprod : Matrix.diagonal (fun i ↦ (p i : ℂ)) *
      (Matrix.diagonal (fun i ↦ (Real.log (p i) : ℂ)) -
        Matrix.diagonal (fun i ↦ (Real.log (q i) : ℂ))) =
      Matrix.diagonal fun i ↦ ((p i * (Real.log (p i) - Real.log (q i)) : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hprod, Matrix.trace_diagonal, map_sum]; simp

private lemma relativeEntropy_diagonal_fin_two {a₁ a₂ b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    Matrix.relativeEntropy (Matrix.diagonal ![((a₁ : ℝ) : ℂ), ((a₂ : ℝ) : ℂ)])
        (Matrix.diagonal ![((b₁ : ℝ) : ℂ), ((b₂ : ℝ) : ℂ)]) =
      ((a₁ * (Real.log a₁ - Real.log b₁) + a₂ * (Real.log a₂ - Real.log b₂) : ℝ) : EReal) := by
  have h := relativeEntropy_diagonal_eq ![a₁, a₂] ![b₁, b₂] fun i ↦ by
    fin_cases i <;> [exact hb₁; exact hb₂]
  have hl : Matrix.diagonal ![((a₁ : ℝ) : ℂ), ((a₂ : ℝ) : ℂ)] =
      Matrix.diagonal fun i ↦ ((![a₁, a₂] i : ℝ) : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hr : Matrix.diagonal ![((b₁ : ℝ) : ℂ), ((b₂ : ℝ) : ℂ)] =
      Matrix.diagonal fun i ↦ ((![b₁, b₂] i : ℝ) : ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hl, hr, h]; simp [Fin.sum_univ_two]

/-- **Case 1 Erratum counterexample for Table 1 Row 5** (`Final.tex:210`):
$\eta_{\mathcal{A}_{1/5}, \mathcal{A}_{4/5}} > 2 = \sqrt{(1 - 1/5)/(1 - 4/5)}$. -/
theorem table1_row5_counterexample :
    let γ₁ : ℝ := 1 / 5; let γ₂ : ℝ := 4 / 5
    let hγ₁ : γ₁ ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    let hγ₂ : γ₂ ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    ENNReal.ofReal (Real.sqrt ((1 - γ₁) / (1 - γ₂))) <
      relContractionCoeff (ampDampChannel γ₁ hγ₁) (ampDampChannel γ₂ hγ₂) := by
  intro γ₁ γ₂ hγ₁ hγ₂
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), 0]
  let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(9 / 10 : ℂ), 1 / 10]
  have hρ : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num, by simp [ρ]⟩
  have hσpd : σ.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hσ : σ.IsDensityMatrix :=
    Matrix.isDensityMatrix_iff.mpr ⟨hσpd.posSemidef, by simp [σ]; norm_num⟩
  have hne : ρ ≠ σ := fun h ↦ by have := congrFun (congrFun h 0) 0; norm_num [ρ, σ] at this
  have hA1ρ : ampDampChannel γ₁ hγ₁ ρ = Matrix.diagonal ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by
    dsimp [ρ]; rw [ampDampChannel_diagonal]; simp
  have hA1σ : ampDampChannel γ₁ hγ₁ σ =
      Matrix.diagonal ![((23 / 25 : ℝ) : ℂ), ((2 / 25 : ℝ) : ℂ)] := by
    dsimp [σ]; rw [ampDampChannel_diagonal]; norm_num [γ₁]
  have hA2ρ : ampDampChannel γ₂ hγ₂ ρ = Matrix.diagonal ![((1 : ℝ) : ℂ), ((0 : ℝ) : ℂ)] := by
    dsimp [ρ]; rw [ampDampChannel_diagonal]; simp
  have hA2σ : ampDampChannel γ₂ hγ₂ σ =
      Matrix.diagonal ![((49 / 50 : ℝ) : ℂ), ((1 / 50 : ℝ) : ℂ)] := by
    dsimp [σ]; rw [ampDampChannel_diagonal]; norm_num [γ₂]
  have hA2ne : ampDampChannel γ₂ hγ₂ ρ ≠ ampDampChannel γ₂ hγ₂ σ := fun h ↦ by
    have := congrFun (congrFun h 0) 0; rw [hA2ρ, hA2σ] at this; norm_num at this
  have hD1 : Matrix.relativeEntropy (ampDampChannel γ₁ hγ₁ ρ) (ampDampChannel γ₁ hγ₁ σ) =
      ((Real.log (25 / 23) : ℝ) : EReal) := by
    rw [hA1ρ, hA1σ, relativeEntropy_diagonal_fin_two (by norm_num) (by norm_num)]
    congr 1; rw [show (25 / 23 : ℝ) = (23 / 25)⁻¹ by norm_num, Real.log_inv]; simp
  have hD2 : Matrix.relativeEntropy (ampDampChannel γ₂ hγ₂ ρ) (ampDampChannel γ₂ hγ₂ σ) =
      ((Real.log (50 / 49) : ℝ) : EReal) := by
    rw [hA2ρ, hA2σ, relativeEntropy_diagonal_fin_two (by norm_num) (by norm_num)]
    congr 1; rw [show (50 / 49 : ℝ) = (49 / 50)⁻¹ by norm_num, Real.log_inv]; simp
  have hlog1 : (2 / 25 : ℝ) ≤ Real.log (25 / 23) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 23 / 25)
    rw [show (25 / 23 : ℝ) = (23 / 25)⁻¹ by norm_num, Real.log_inv]; linarith
  have hlog2_ub : Real.log (50 / 49) ≤ 1 / 49 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50 / 49)).trans_eq (by norm_num)
  obtain ⟨hlog2_pos, hmem⟩ := ofReal_div_mem_relRatioSet (ampDampChannel γ₁ hγ₁)
    (ampDampChannel γ₂ hγ₂) hρ hσ hσpd hne hA2ne hD1 hD2
  rw [show Real.sqrt ((1 - γ₁) / (1 - γ₂)) = 2 by
    rw [show (1 - γ₁) / (1 - γ₂) = 2 ^ 2 by norm_num [γ₁, γ₂], Real.sqrt_sq (by norm_num)]]
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) hlog2_pos)).mpr
    ((lt_div_iff₀ hlog2_pos).mpr (by linarith)))
    (relContractionCoeff_def (ampDampChannel γ₁ hγ₁) (ampDampChannel γ₂ hγ₂) ▸ le_sSup hmem)

/-- **Sharp repair of Table 1 Row 5** (`Final.tex:210`): when $0 \le \gamma_2 \le \gamma_1 < 1$,
$\eta_{\mathcal{A}_{\gamma_1}, \mathcal{A}_{\gamma_2}} \le
\sqrt{\frac{1 - \gamma_1}{1 - \gamma_2}}$. -/
theorem relContractionCoeff_ampDamp_le_of_le {γ₁ γ₂ : ℝ} (hγ₂ : 0 ≤ γ₂) (hle : γ₂ ≤ γ₁)
    (hγ₁ : γ₁ < 1) :
    let h1 : γ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₂.trans hle, hγ₁.le⟩
    let h2 : γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₂, hle.trans hγ₁.le⟩
    relContractionCoeff (ampDampChannel γ₁ h1) (ampDampChannel γ₂ h2) ≤
      ENNReal.ofReal (Real.sqrt ((1 - γ₁) / (1 - γ₂))) := by
  intro h1 h2; let δ : ℝ := (γ₁ - γ₂) / (1 - γ₂)
  have hδ : δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hle) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hcomp := ampDampChannel_comp_of_le hγ₂ hle hγ₁
  have h1δ_eq : 1 - δ = (1 - γ₁) / (1 - γ₂) := by
    dsimp [δ]; field_simp [(by linarith : 1 - γ₂ ≠ 0)]; ring
  have hrt_pos : 0 < Real.sqrt (1 - δ) :=
    Real.sqrt_pos.mpr (by rw [h1δ_eq]; exact div_pos (by linarith) (by linarith))
  have hrel := (relContractionCoeff_le_iff (ampDampChannel δ hδ) (QuantumChannel.id (Fin 2))
    hrt_pos).mp (contractionCoeff_def (ampDampChannel δ hδ) ▸
      (contractionCoeff_ampDampChannel_bounds hδ).2)
  rw [← h1δ_eq]
  refine relContractionCoeff_le_of_forall (ampDampChannel γ₁ h1) (ampDampChannel γ₂ h2)
    (Real.sqrt_nonneg _) fun ρ σ hρ hσ hker ↦ ?_
  rw [← hcomp, QuantumChannel.comp_apply, QuantumChannel.comp_apply]
  have hle' := hrel (ampDampChannel γ₂ h2 ρ) (ampDampChannel γ₂ h2 σ)
    ((ampDampChannel γ₂ h2).map_isDensityMatrix hρ) ((ampDampChannel γ₂ h2).map_isDensityMatrix hσ)
    ((ampDampChannel γ₂ h2).ker_le_map hρ.posSemidef hσ.posSemidef hker)
  rwa [QuantumChannel.id_apply, QuantumChannel.id_apply] at hle'

end ErratumTable1Row5

/-! ### Section 7: Boundary Limit Formulas (`Final.tex:1739-1753`) -/

section Section7Limits

private lemma Ioo_mem_nhdsNE {r : ℝ} (hr : 0 < r) : Set.Ioo (-r) r ∈ 𝓝[≠] (0 : ℝ) :=
  nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr)

private lemma ket_one_rel_div_tendsto {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    let g : ℝ → ℝ := fun ε ↦ -γ * Real.log (1 + ((1 - γ) / γ) * ε) - (1 - γ) * Real.log (1 - ε)
    Tendsto (fun ε : ℝ ↦ g ε / (ε ^ 2 / 2)) (𝓝[>] 0) (𝓝 ((1 - γ) / γ)) := by
  intro g; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  let g' : ℝ → ℝ := fun ε ↦ (1 - γ) * ε / ((1 - ε) * (γ + (1 - γ) * ε))
  have hd_g : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), HasDerivAt g (g' ε) ε :=
    Filter.eventually_of_mem (Ioo_mem_nhdsNE (lt_min one_pos (div_pos hγ.1 h1γ))) fun ε hε ↦ by
      have h1m : 1 - ε ≠ 0 := by linarith [hε.2, min_le_left (1 : ℝ) (γ / (1 - γ))]
      have hadd : 0 < γ + (1 - γ) * ε := by
        have h1 : -(γ / (1 - γ)) < ε :=
          lt_of_le_of_lt (neg_le_neg (min_le_right (1 : ℝ) (γ / (1 - γ)))) hε.1
        have h2 : -γ < (1 - γ) * ε := by
          have := (lt_div_iff₀ h1γ).mp (show -ε < γ / (1 - γ) by linarith)
          linarith
        linarith
      have hlog1p : 1 + ((1 - γ) / γ) * ε ≠ 0 := by
        rw [show 1 + ((1 - γ) / γ) * ε = (γ + (1 - γ) * ε) / γ by field_simp [hγ.1.ne']]
        exact div_ne_zero hadd.ne' hγ.1.ne'
      have hd1 := (((hasDerivAt_id ε).const_mul ((1 - γ) / γ)).const_add 1).log
        (by simpa using hlog1p)
      have hd2 := ((hasDerivAt_const ε (1 : ℝ)).sub (hasDerivAt_id ε)).log (by simpa using h1m)
      refine (((hd1.const_mul (-γ)).sub (hd2.const_mul (1 - γ))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      dsimp [g']; field_simp [hγ.1.ne', h1m, hadd.ne', hlog1p]; ring
  have hd_q : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) ε ε :=
    Eventually.of_forall fun ε ↦ by convert (hasDerivAt_pow 2 ε).div_const 2 using 1; ring
  have hga : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    have hg0 : g 0 = 0 := by simp [g]
    have hc : ContinuousAt g 0 :=
      (((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).log
        (by norm_num)).const_mul (-γ)).sub
        (((continuousAt_const.sub continuousAt_id).log (by norm_num)).const_mul (1 - γ))
    simpa [hg0] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hqb : Tendsto (fun ε : ℝ ↦ ε ^ 2 / 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((continuous_pow 2).div_const 2).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hratio : Tendsto (fun ε : ℝ ↦ g' ε / ε) (𝓝[≠] 0) (𝓝 ((1 - γ) / γ)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (1 - γ) / ((1 - ε) * (γ + (1 - γ) * ε))) 0 :=
      continuousAt_const.div ((continuousAt_const.sub continuousAt_id).mul
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id))) (by simp [hγ.1.ne'])
    exact ((by simp : (1 - γ) / ((1 - (0 : ℝ)) * (γ + (1 - γ) * 0)) = (1 - γ) / γ) ▸
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : ε ≠ 0) ↦ by
        dsimp [g']; field_simp [hε])
  exact (HasDerivAt.lhopital_zero_nhdsNE hd_g hd_q self_mem_nhdsWithin hga hqb hratio).mono_left
    (nhdsWithin_mono _ fun _ hx ↦ hx.out.ne')

/-- **Section 7 boundary limit at $|1\rangle\langle 1|$** (`Final.tex:1739-1742`):
$\widecheck{\eta}_{\mathcal{A}_{\gamma_1}, \mathcal{A}_{\gamma_2}} \le
\frac{\gamma_2 (1 - \gamma_1)}{\gamma_1 (1 - \gamma_2)}$. -/
theorem tendsto_relEntropy_ratio_ampDamp_ket_one {γ₁ γ₂ : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1) (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1) :
    let h1 : γ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₁.1.le, hγ₁.2.le⟩
    let h2 : γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₂.1.le, hγ₂.2.le⟩
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := blochState ![0, 0, -1]
    let σ : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun ε ↦ (1 - ε) • blochState ![0, 0, -1] + ε • blochState ![0, 0, 1]
    Tendsto (fun ε : ℝ ↦
        (Matrix.relativeEntropy (ampDampChannel γ₁ h1 ρ) (ampDampChannel γ₁ h1 (σ ε))).toReal /
          (Matrix.relativeEntropy (ampDampChannel γ₂ h2 ρ) (ampDampChannel γ₂ h2 (σ ε))).toReal)
      (𝓝[>] 0) (𝓝 (γ₂ * (1 - γ₁) / (γ₁ * (1 - γ₂)))) ∧
    relExpansionCoeff (ampDampChannel γ₁ h1) (ampDampChannel γ₂ h2) ≤
      ENNReal.ofReal (γ₂ * (1 - γ₁) / (γ₁ * (1 - γ₂))) := by
  intro h1 h2 ρ σ; have h1γ₂ : 0 < 1 - γ₂ := sub_pos.mpr hγ₂.2
  have hρ_dm : ρ.IsDensityMatrix :=
    (blochState_isDensityMatrix_iff _).mpr (by simp [dotProduct, Fin.sum_univ_three])
  have h01_dm : (blochState ![0, 0, 1]).IsDensityMatrix :=
    (blochState_isDensityMatrix_iff _).mpr (by simp [dotProduct, Fin.sum_univ_three])
  have hρ_diag : ρ = Matrix.diagonal ![((0 : ℝ) : ℂ), ((1 : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [ρ, blochState_apply]
  have hσ_diag (ε : ℝ) : σ ε = Matrix.diagonal ![((ε : ℝ) : ℂ), ((1 - ε : ℝ) : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ, blochState_apply, Complex.real_smul]
  have hval {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hγ_cc : γ ∈ Set.Icc (0 : ℝ) 1)
      {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
      Matrix.relativeEntropy (ampDampChannel γ hγ_cc ρ) (ampDampChannel γ hγ_cc (σ ε)) =
        ((-γ * Real.log (1 + ((1 - γ) / γ) * ε) - (1 - γ) * Real.log (1 - ε) : ℝ) : EReal) := by
    have hAρ : ampDampChannel γ hγ_cc ρ =
        Matrix.diagonal ![((γ : ℝ) : ℂ), ((1 - γ : ℝ) : ℂ)] := by
      rw [hρ_diag, ampDampChannel_diagonal]; simp
    have hAσ : ampDampChannel γ hγ_cc (σ ε) =
        Matrix.diagonal ![((γ + (1 - γ) * ε : ℝ) : ℂ), (((1 - γ) * (1 - ε) : ℝ) : ℂ)] := by
      rw [hσ_diag, ampDampChannel_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp; ring
    have h1p : 0 < 1 + ((1 - γ) / γ) * ε := by
      rw [show (1 : ℝ) + (1 - γ) / γ * ε = (γ + (1 - γ) * ε) / γ by field_simp [hγ.1.ne']]
      exact div_pos (by nlinarith [hγ.1, hγ.2, hε.1]) hγ.1
    rw [hAρ, hAσ, relativeEntropy_diagonal_fin_two (by nlinarith [hγ.1, hγ.2, hε.1])
      (mul_pos (sub_pos.mpr hγ.2) (sub_pos.mpr hε.2))]
    have hlog1 : Real.log (γ + (1 - γ) * ε) = Real.log γ + Real.log (1 + ((1 - γ) / γ) * ε) := by
      rw [← Real.log_mul hγ.1.ne' h1p.ne']; congr 1; field_simp [hγ.1.ne']
    congr 1; rw [hlog1, Real.log_mul (sub_pos.mpr hγ.2).ne' (sub_pos.mpr hε.2).ne']; ring
  have htend_ratio :=
    (ket_one_rel_div_tendsto hγ₁).div (ket_one_rel_div_tendsto hγ₂) (div_pos h1γ₂ hγ₂.1).ne'
  have hlim_eq : ((1 - γ₁) / γ₁) / ((1 - γ₂) / γ₂) = γ₂ * (1 - γ₁) / (γ₁ * (1 - γ₂)) := by
    field_simp [hγ₁.1.ne', hγ₂.1.ne', h1γ₂.ne']
  have hev_Ioo : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have htend_final : Tendsto (fun ε : ℝ ↦
      (Matrix.relativeEntropy (ampDampChannel γ₁ h1 ρ) (ampDampChannel γ₁ h1 (σ ε))).toReal /
        (Matrix.relativeEntropy (ampDampChannel γ₂ h2 ρ) (ampDampChannel γ₂ h2 (σ ε))).toReal)
      (𝓝[>] 0) (𝓝 (γ₂ * (1 - γ₁) / (γ₁ * (1 - γ₂)))) := by
    refine (hlim_eq ▸ htend_ratio).congr' (EventuallyEq.symm (hev_Ioo.mono fun ε hε ↦ ?_))
    dsimp only; rw [hval hγ₁ h1 hε, hval hγ₂ h2 hε, EReal.toReal_coe, EReal.toReal_coe]
    exact (div_div_div_cancel_right₀ (div_ne_zero (pow_ne_zero 2 hε.1.ne') two_ne_zero) _ _).symm
  refine ⟨htend_final, ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp htend_final)
    (hev_Ioo.mono fun ε hε ↦ ?_)⟩
  have hσε_dm : (σ ε).IsDensityMatrix := hρ_dm.convexComb h01_dm ⟨hε.1.le, hε.2.le⟩
  have hσε_pd : (σ ε).PosDef := hσ_diag ε ▸ Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i
    · simpa using (show (0 : ℂ) < (ε : ℂ) by exact_mod_cast hε.1)
    · simpa using (show (0 : ℂ) < ((1 - ε : ℝ) : ℂ) by exact_mod_cast sub_pos.mpr hε.2)
  have hne : ρ ≠ σ ε := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; rw [hρ_diag, hσ_diag] at h00
    exact hε.1.ne' (Complex.ofReal_eq_zero.mp (by simpa using h00.symm))
  have hA2ne : ampDampChannel γ₂ h2 ρ ≠ ampDampChannel γ₂ h2 (σ ε) := fun h ↦ by
    have h11 := congrArg Complex.re (congrFun (congrFun h 1) 1)
    simp [ρ, σ, ampDampChannel_apply, blochState_apply] at h11; nlinarith [hγ₂.2, hε.1]
  obtain ⟨_, hmem⟩ := ofReal_div_mem_relRatioSet (ampDampChannel γ₁ h1) (ampDampChannel γ₂ h2)
    hρ_dm hσε_dm hσε_pd hne hA2ne (hval hγ₁ h1 hε) (hval hγ₂ h2 hε)
  dsimp only [Function.comp_def]
  rw [hval hγ₁ h1 hε, hval hγ₂ h2 hε, EReal.toReal_coe, EReal.toReal_coe]
  exact relExpansionCoeff_def (ampDampChannel γ₁ h1) (ampDampChannel γ₂ h2) ▸ sInf_le hmem

private lemma cfc_blochState {u : Fin 3 → ℝ} (hu : u ≠ 0) (f : ℝ → ℝ) :
    let r := Real.sqrt (u ⬝ᵥ u)
    cfc f (blochState u) =
      (((f ((1 + r) / 2) + f ((1 - r) / 2)) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (((f ((1 + r) / 2) - f ((1 - r) / 2)) / (2 * r) : ℝ) : ℂ) • TauCeti.pauli u := by
  intro r; have hu_pos : 0 < u ⬝ᵥ u := (fin3_dotProduct_self_pos_iff u).mpr hu
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos; let e : Fin 3 → ℝ := r⁻¹ • u
  have he_sq : TauCeti.pauli e * TauCeti.pauli e = 1 := by
    have he_dot : e ⬝ᵥ e = 1 := by
      simp only [e, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      field_simp [hr_pos.ne']; exact (Real.sq_sqrt hu_pos.le).symm
    rw [TauCeti.pauli_mul_self, he_dot, Complex.ofReal_one, one_smul]
  let P₁ : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 + TauCeti.pauli e)
  let P₂ : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - TauCeti.pauli e)
  have hP₁₂ : P₁ * P₂ = 0 := by
    dsimp [P₁, P₂]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [Matrix.add_mul, Matrix.mul_sub, he_sq]; abel
  have hP₂₁ : P₂ * P₁ = 0 := by
    dsimp [P₁, P₂]; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp [Matrix.sub_mul, Matrix.mul_add, he_sq]
  have hP_sum : P₁ + P₂ = 1 := by ext i j; simp [P₁, P₂, Complex.real_smul]; ring
  have hP₁_sq : P₁ * P₁ = P₁ := by
    rw [show P₁ * P₁ = P₁ * (1 - P₂) by rw [← hP_sum, add_sub_cancel_right], Matrix.mul_sub,
      Matrix.mul_one, hP₁₂, sub_zero]
  have hP₂_sq : P₂ * P₂ = P₂ := by
    rw [show P₂ * P₂ = P₂ * (1 - P₁) by rw [← hP_sum, add_sub_cancel_left], Matrix.mul_sub,
      Matrix.mul_one, hP₂₁, sub_zero]
  have hbloch : blochState u = (((1 + r) / 2 : ℝ) : ℂ) • P₁ + (((1 - r) / 2 : ℝ) : ℂ) • P₂ := by
    have hpu : TauCeti.pauli u = (r : ℂ) • TauCeti.pauli e := by
      rw [show u = r • e by simp [e, smul_smul, mul_inv_cancel₀ hr_pos.ne'],
        TauCeti.pauli.map_smul, Complex.coe_smul]
    rw [blochState_def, hpu]; dsimp [P₁, P₂]; ext i j; simp [Complex.real_smul]; ring
  have hAP₁ : blochState u * P₁ = (((1 + r) / 2 : ℝ) : ℂ) • P₁ := by
    rw [hbloch, Matrix.add_mul, Matrix.smul_mul _ P₁ P₁, Matrix.smul_mul _ P₂ P₁,
      hP₁_sq, hP₂₁, smul_zero, add_zero]
  have hAP₂ : blochState u * P₂ = (((1 - r) / 2 : ℝ) : ℂ) • P₂ := by
    rw [hbloch, Matrix.add_mul, Matrix.smul_mul _ P₁ P₂, Matrix.smul_mul _ P₂ P₂,
      hP₁₂, hP₂_sq, smul_zero, zero_add]
  have hlin : cfc f (blochState u) =
      ((f ((1 + r) / 2) : ℝ) : ℂ) • P₁ + ((f ((1 - r) / 2) : ℝ) : ℂ) • P₂ := by
    refine Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)
    have hx : x = P₁.toEuclideanLin x + P₂.toEuclideanLin x := WithLp.ofLp_injective 2 <| by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_add,
        ← Matrix.add_mulVec, hP_sum, Matrix.one_mulVec]
    have he (P : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (hAP : blochState u * P = c • P) :
        (blochState u).toEuclideanLin (P.toEuclideanLin x) = c • P.toEuclideanLin x :=
      WithLp.ofLp_injective 2 <| by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul,
          Matrix.mulVec_mulVec, hAP, Matrix.smul_mulVec]
    conv_lhs => rw [hx, map_add,
      (blochState_isHermitian u).toEuclideanLin_cfc_apply_of_apply_eq_smul f (he P₁ _ hAP₁),
      (blochState_isHermitian u).toEuclideanLin_cfc_apply_of_apply_eq_smul f (he P₂ _ hAP₂)]
    simp only [map_add, map_smul]; rfl
  have hpe : TauCeti.pauli e = (r⁻¹ : ℂ) • TauCeti.pauli u := by
    rw [show e = r⁻¹ • u from rfl, TauCeti.pauli.map_smul, ← Complex.coe_smul, Complex.ofReal_inv]
  rw [hlin]; dsimp [P₁, P₂]; rw [hpe]; ext i j; simp [Complex.real_smul, div_eq_mul_inv]; ring

private lemma ampDamp_pauliX_eq_blochState {γ p ε : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hε_sq : ε ^ 2 < p * (1 - p)) :
    let hA : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ.1, hγ.2.le⟩
    let σ := Matrix.diagonal ![(1 - p : ℂ), p] + (ε : ℂ) • TauCeti.pauli ![1, 0, 0]
    let u : Fin 3 → ℝ := ![2 * Real.sqrt (1 - γ) * ε, 0, 1 - 2 * ((1 - γ) * p)]
    ampDampChannel γ hA σ = blochState u ∧
      u ⬝ᵥ u = (1 - 2 * ((1 - γ) * p)) ^ 2 + 4 * (1 - γ) * ε ^ 2 ∧
      u ⬝ᵥ u < 1 ∧ (ampDampChannel γ hA σ).PosDef := by
  intro hA σ u; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hsq : (2 * Real.sqrt (1 - γ) * ε) ^ 2 = 4 * (1 - γ) * ε ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt h1γ.le]; ring
  have hu_dot : u ⬝ᵥ u = (1 - 2 * ((1 - γ) * p)) ^ 2 + 4 * (1 - γ) * ε ^ 2 := by
    simp only [u, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; linarith [mul_zero (0 : ℝ)]
  have hu_lt1 : u ⬝ᵥ u < 1 := by
    have hgap : 0 ≤ 4 * (1 - γ) * γ * p ^ 2 := by have := hγ.1; positivity
    nlinarith [show 1 - (1 - 2 * ((1 - γ) * p)) ^ 2 - 4 * (1 - γ) * (p * (1 - p)) =
      4 * (1 - γ) * γ * p ^ 2 by ring]
  have hbl : ampDampChannel γ hA σ = blochState u := by
    rw [ampDampChannel_apply, blochState_apply]; ext i j
    fin_cases i <;> fin_cases j <;> simp [σ, u, TauCeti.pauli_apply] <;> ring
  exact ⟨hbl, hu_dot, hu_lt1, hbl ▸ (blochState_posDef_iff u).mpr hu_lt1⟩

private lemma pauliX_rel_tendsto {γ p : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let hA : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ.1.le, hγ.2.le⟩
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 - p : ℂ), p]
    let σ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun ε ↦ ρ + (ε : ℂ) • TauCeti.pauli ![1, 0, 0]
    let q := (1 - γ) * p
    let L := 4 * (1 - γ) / (1 - (1 - 2 * q) ^ 2) * qubitAuxF |1 - 2 * q|
    0 < L ∧ Tendsto (fun ε : ℝ ↦
        (Matrix.relativeEntropy (ampDampChannel γ hA ρ) (ampDampChannel γ hA (σ ε))).toReal /
          (ε ^ 2 / 2)) (𝓝[≠] 0) (𝓝 L) := by
  intro hA ρ σ q L; have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hq0 : 0 < q := mul_pos h1γ hp.1; have hq1 : q < 1 := by nlinarith [hγ.1, hp.2]
  set a : ℝ := 1 - 2 * q; have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hL_pos : 0 < L := by
    have := qubitAuxF_pos_of_mem_Ico ⟨abs_nonneg a, ha_abs⟩
    have : 0 < 1 - a ^ 2 := by nlinarith [sq_abs a]
    dsimp [L]; positivity
  refine ⟨hL_pos, ?_⟩
  set A := ampDampChannel γ hA ρ
  set X : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![Real.sqrt (1 - γ), 0, 0]
  have hA_diag : A = Matrix.diagonal ![((1 - q : ℝ) : ℂ), ((q : ℝ) : ℂ)] := by
    dsimp [A, ρ]; rw [ampDampChannel_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [q]; ring
  have hA_bloch : A = blochState ![0, 0, a] := by
    rw [hA_diag, blochState_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp [a]; ring
  have hA_pd : A.PosDef := hA_diag ▸ Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i
    · simpa using (show (0 : ℂ) < ((1 - q : ℝ) : ℂ) by exact_mod_cast sub_pos.mpr hq1)
    · simpa using (show (0 : ℂ) < (q : ℂ) by exact_mod_cast hq0)
  have hmap (ε : ℝ) : ampDampChannel γ hA (σ ε) = A + (ε : ℂ) • X := by
    dsimp [A]; rw [ampDampChannel_apply, ampDampChannel_apply]; ext i j
    fin_cases i <;> fin_cases j <;> simp [σ, ρ, X, TauCeti.pauli_apply, Complex.real_smul] <;> ring
  have hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker X.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr hA_pd.mulVec_injective]; exact bot_le
  have hfwd := (hA_pd.posSemidef.hasDerivAt_relativeEntropy_line (TauCeti.isHermitian_pauli _)
    (TauCeti.trace_pauli _) hker).2.2.2
  have hbkm : (Matrix.bkmMetric A X).toReal = L := by
    have ha_dot : ![0, 0, a] ⬝ᵥ ![0, 0, a] = a ^ 2 := by simp [dotProduct, Fin.sum_univ_three]; ring
    have ha_lt : ![0, 0, a] ⬝ᵥ ![0, 0, a] < 1 := by
      rw [ha_dot, ← sq_abs a]; nlinarith [abs_nonneg a]
    have hX_dot : ![Real.sqrt (1 - γ), 0, 0] ⬝ᵥ ![Real.sqrt (1 - γ), 0, 0] = 1 - γ :=
      calc (![Real.sqrt (1 - γ), 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![Real.sqrt (1 - γ), 0, 0]
          = Real.sqrt (1 - γ) * Real.sqrt (1 - γ) := by simp [dotProduct, Fin.sum_univ_three]
        _ = 1 - γ := Real.mul_self_sqrt h1γ.le
    have hang : qubitAngleFactor ![0, 0, a] ![Real.sqrt (1 - γ), 0, 0] = qubitAuxF |a| := by
      by_cases ha0 : a = 0
      · have h0 : (![0, 0, a] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> simp [ha0]
        rw [h0, qubitAngleFactor_zero_left]; simp [ha0, qubitAuxF_zero]
      · have hw0 : (![0, 0, a] : Fin 3 → ℝ) ≠ 0 := fun h ↦ ha0 (by simpa using congrFun h 2)
        have hv0 : (![Real.sqrt (1 - γ), 0, 0] : Fin 3 → ℝ) ≠ 0 :=
          fun h ↦ (Real.sqrt_pos.mpr h1γ).ne' (by simpa using congrFun h 0)
        rw [qubitAngleFactor_of_ne_zero hw0 hv0]
        simp [dotProduct, Fin.sum_univ_three, ← sq, Real.sqrt_sq_eq_abs]
    rw [hA_bloch, bkmMetric_blochState_eq_angle ha_lt _, ha_dot, hX_dot, hang,
      ENNReal.toReal_ofReal hL_pos.le]
  have hδ_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (mul_pos hp.1 (sub_pos.mpr hp.2))
  have hev : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
      (Matrix.relativeEntropy (ampDampChannel γ hA ρ) (ampDampChannel γ hA (σ ε))).toReal /
          (ε ^ 2 / 2) =
        8 * (1 - γ) * (qubitAuxF (Real.sqrt (a ^ 2 + 4 * (1 - γ) * ε ^ 2)) /
          (1 - (Real.sqrt (a ^ 2 + 4 * (1 - γ) * ε ^ 2)) ^ 2)) -
        (Matrix.relativeEntropy (A + (ε : ℂ) • X) A).toReal / (ε ^ 2 / 2) :=
    Filter.eventually_of_mem (Filter.inter_mem (Ioo_mem_nhdsNE hδ_pos) self_mem_nhdsWithin)
      fun ε ⟨hε, (hε0 : ε ≠ 0)⟩ ↦ by
        have hε_sq : ε ^ 2 < p * (1 - p) := by
          rw [← sq_abs ε, ← Real.sq_sqrt (mul_pos hp.1 (sub_pos.mpr hp.2)).le]
          exact sq_lt_sq' (by linarith [abs_nonneg ε]) (abs_lt.mpr hε)
        obtain ⟨hbl, hu_dot, hu_lt1, hpd⟩ := ampDamp_pauliX_eq_blochState ⟨hγ.1.le, hγ.2⟩ hε_sq
        set u : Fin 3 → ℝ := ![2 * Real.sqrt (1 - γ) * ε, 0, a]
        have hu_ne : u ≠ 0 := fun h ↦ by
          have h0 := congrFun h 0; simp only [u, Matrix.cons_val_zero, Pi.zero_apply] at h0
          exact (mul_eq_zero.mp h0).elim (fun _ ↦ (Real.sqrt_pos.mpr h1γ).ne' (by linarith)) hε0
        set r := Real.sqrt (u ⬝ᵥ u)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr ((fin3_dotProduct_self_pos_iff u).mpr hu_ne)
        have hr_lt : r < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hu_lt1)
        have hc2_eq : (Real.log ((1 + r) / 2) - Real.log ((1 - r) / 2)) / (2 * r) =
            qubitAuxF r / (1 - r ^ 2) := by
          rw [qubitAuxF_of_mem_Ioo ⟨hr_pos, hr_lt⟩, Real.log_div (by linarith) two_ne_zero,
            Real.log_div (by linarith) two_ne_zero, Real.log_div (by linarith) (by linarith)]
          field_simp [hr_pos.ne', (by nlinarith : 1 - r ^ 2 ≠ 0)]; ring
        have hX_logA : (X * cfc Real.log A).trace = 0 := by
          have hd : A = Matrix.diagonal fun k ↦ ((![1 - q, q] k : ℝ) : ℂ) := by
            rw [hA_diag]; ext i j; fin_cases i <;> fin_cases j <;> simp
          rw [hd, cfc_diagonal_ofReal]
          simp [X, TauCeti.pauli_apply, Matrix.trace_fin_two, Matrix.vecMul_diagonal]
        have hX_logB : (X * cfc Real.log (A + (ε : ℂ) • X)).trace =
            ((qubitAuxF r / (1 - r ^ 2) * (4 * (1 - γ) * ε) : ℝ) : ℂ) := by
          rw [← hmap ε, hbl, cfc_blochState hu_ne Real.log, hc2_eq]
          have hxu : ![Real.sqrt (1 - γ), 0, 0] ⬝ᵥ u = 2 * (1 - γ) * ε :=
            calc ![Real.sqrt (1 - γ), 0, 0] ⬝ᵥ u
                = Real.sqrt (1 - γ) * (2 * Real.sqrt (1 - γ) * ε) := by
                  simp [u, dotProduct, Fin.sum_univ_three]
              _ = 2 * (1 - γ) * ε := by
                  rw [← mul_assoc, mul_left_comm (Real.sqrt (1 - γ)) 2, Real.mul_self_sqrt h1γ.le]
          simp only [X, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
            Matrix.trace_smul, TauCeti.trace_pauli, TauCeti.trace_pauli_mul_pauli, hxu, smul_eq_mul]
          push_cast; ring
        have hsum : (Matrix.relativeEntropy A (A + (ε : ℂ) • X)).toReal +
            (Matrix.relativeEntropy (A + (ε : ℂ) • X) A).toReal =
            4 * (1 - γ) * ε ^ 2 * (qubitAuxF r / (1 - r ^ 2)) := by
          rw [Matrix.relativeEntropy_of_posDef (hmap ε ▸ hpd),
            Matrix.relativeEntropy_of_posDef hA_pd,
            EReal.toReal_coe, EReal.toReal_coe, ← map_add, ← Matrix.trace_add]
          have hmat : A * (cfc Real.log A - cfc Real.log (A + (ε : ℂ) • X)) +
              (A + (ε : ℂ) • X) * (cfc Real.log (A + (ε : ℂ) • X) - cfc Real.log A) =
              (ε : ℂ) • (X * cfc Real.log (A + (ε : ℂ) • X) - X * cfc Real.log A) := by
            rw [smul_sub]; simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul]; abel
          rw [hmat, Matrix.trace_smul, Matrix.trace_sub, hX_logB, hX_logA, sub_zero, smul_eq_mul,
            RCLike.re_eq_complex_re, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
        have h1 := eq_sub_of_add_eq hsum
        rw [show (ampDampChannel γ hA) ρ = A from rfl, hmap ε, h1, sub_div,
          show r = Real.sqrt (a ^ 2 + 4 * (1 - γ) * ε ^ 2) by simp only [r, hu_dot]; rfl]
        field_simp [div_ne_zero (pow_ne_zero 2 hε0) two_ne_zero]; ring
  have ht_r : Tendsto (fun ε : ℝ ↦ Real.sqrt (a ^ 2 + 4 * (1 - γ) * ε ^ 2)) (𝓝[≠] 0) (𝓝 |a|) := by
    have hc : Continuous (fun ε : ℝ ↦ Real.sqrt (a ^ 2 + 4 * (1 - γ) * ε ^ 2)) := by fun_prop
    simpa [Real.sqrt_sq_eq_abs] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have ht_main : Tendsto (fun ε : ℝ ↦
      8 * (1 - γ) * (qubitAuxF (Real.sqrt (a ^ 2 + 4 * (1 - γ) * ε ^ 2)) /
        (1 - (Real.sqrt (a ^ 2 + 4 * (1 - γ) * ε ^ 2)) ^ 2))) (𝓝[≠] 0) (𝓝 (2 * L)) := by
    have hden : 1 - |a| ^ 2 ≠ 0 := by rw [sq_abs]; nlinarith [abs_lt.mp ha_abs]
    have ht_q := ((continuous_qubitAuxF.tendsto |a|).comp ht_r).div
      (tendsto_const_nhds.sub (ht_r.pow 2)) hden
    exact (by dsimp [L]; rw [sq_abs a]; ring :
      8 * (1 - γ) * (qubitAuxF |a| / (1 - |a| ^ 2)) = 2 * L) ▸ (tendsto_const_nhds.mul ht_q)
  rw [hbkm] at hfwd
  exact ((show 2 * L - L = L by ring) ▸ ht_main.sub hfwd).congr' (EventuallyEq.symm hev)

/-- **Section 7 boundary limit at $\rho = \mathrm{diag}(1-p, p)$ with Pauli-$X$ perturbation**
(`Final.tex:1745-1752`), BKM / `qubitAuxF` form valid for all $p \in (0, 1)$. -/
theorem tendsto_relEntropy_ratio_ampDamp_pauliX_bkm {γ₁ γ₂ p : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1) (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let h1 : γ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₁.1.le, hγ₁.2.le⟩
    let h2 : γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₂.1.le, hγ₂.2.le⟩
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 - p : ℂ), p]
    let σ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun ε ↦ ρ + (ε : ℂ) • TauCeti.pauli ![1, 0, 0]
    let L₁ := 4 * (1 - γ₁) / (1 - (1 - 2 * (1 - γ₁) * p) ^ 2) *
      qubitAuxF |1 - 2 * (1 - γ₁) * p|
    let L₂ := 4 * (1 - γ₂) / (1 - (1 - 2 * (1 - γ₂) * p) ^ 2) *
      qubitAuxF |1 - 2 * (1 - γ₂) * p|
    Tendsto (fun ε : ℝ ↦
        (Matrix.relativeEntropy (ampDampChannel γ₁ h1 ρ) (ampDampChannel γ₁ h1 (σ ε))).toReal /
          (Matrix.relativeEntropy (ampDampChannel γ₂ h2 ρ) (ampDampChannel γ₂ h2 (σ ε))).toReal)
      (𝓝[≠] 0) (𝓝 (L₁ / L₂)) ∧
    ENNReal.ofReal (L₁ / L₂) ≤
      relContractionCoeff (ampDampChannel γ₁ h1) (ampDampChannel γ₂ h2) := by
  intro h1 h2 ρ σ L₁ L₂
  obtain ⟨_, ht1⟩ := pauliX_rel_tendsto hγ₁ hp
  obtain ⟨hL2_pos, ht2⟩ := pauliX_rel_tendsto hγ₂ hp
  have ht_ratio : Tendsto (fun ε : ℝ ↦
      (Matrix.relativeEntropy (ampDampChannel γ₁ h1 ρ) (ampDampChannel γ₁ h1 (σ ε))).toReal /
        (Matrix.relativeEntropy (ampDampChannel γ₂ h2 ρ) (ampDampChannel γ₂ h2 (σ ε))).toReal)
      (𝓝[≠] 0) (𝓝 (L₁ / L₂)) :=
    (show (4 * (1 - γ₁) / (1 - (1 - 2 * ((1 - γ₁) * p)) ^ 2) * qubitAuxF |1 - 2 * ((1 - γ₁) * p)|) /
        (4 * (1 - γ₂) / (1 - (1 - 2 * ((1 - γ₂) * p)) ^ 2) * qubitAuxF |1 - 2 * ((1 - γ₂) * p)|) =
        L₁ / L₂ by dsimp [L₁, L₂]; ring_nf) ▸
      (ht1.div ht2 hL2_pos.ne').congr' (Filter.eventually_of_mem self_mem_nhdsWithin
        fun ε (hε : ε ≠ 0) ↦ div_div_div_cancel_right₀ (div_ne_zero (pow_ne_zero 2 hε) two_ne_zero)
          _ _)
  refine ⟨ht_ratio, le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp ht_ratio) ?_⟩
  have hρ_dm : ρ.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
      fin_cases i
      · simpa using (show (0 : ℂ) ≤ ((1 - p : ℝ) : ℂ) by exact_mod_cast sub_nonneg.mpr hp.2.le)
      · simpa using (show (0 : ℂ) ≤ (p : ℂ) by exact_mod_cast hp.1.le), by simp [ρ]⟩
  have hδ_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (mul_pos hp.1 (sub_pos.mpr hp.2))
  refine Filter.eventually_of_mem (Filter.inter_mem (Ioo_mem_nhdsNE hδ_pos) self_mem_nhdsWithin)
    fun ε ⟨hε, (hε0 : ε ≠ 0)⟩ ↦ ?_
  have hε_sq : ε ^ 2 < p * (1 - p) := by
    rw [← sq_abs ε, ← Real.sq_sqrt (mul_pos hp.1 (sub_pos.mpr hp.2)).le]
    exact sq_lt_sq' (by linarith [abs_nonneg ε]) (abs_lt.mpr hε)
  have h0cc : (0 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hσ_eq : ampDampChannel 0 h0cc (σ ε) = σ ε := by
    rw [ampDampChannel_apply]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hσε_pd : (σ ε).PosDef :=
    hσ_eq ▸ (ampDamp_pauliX_eq_blochState ⟨le_rfl, one_pos⟩ hε_sq).2.2.2
  have hσε_dm : (σ ε).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨hσε_pd.posSemidef, by simp [σ, ρ]⟩
  have hne : ρ ≠ σ ε := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [σ, ρ, TauCeti.pauli_apply] at h01
    exact hε0 (Complex.ofReal_eq_zero.mp h01.symm)
  have hA1_pd := (ampDamp_pauliX_eq_blochState ⟨hγ₁.1.le, hγ₁.2⟩ hε_sq).2.2.2
  have hA2_pd := (ampDamp_pauliX_eq_blochState ⟨hγ₂.1.le, hγ₂.2⟩ hε_sq).2.2.2
  have hA2ne : ampDampChannel γ₂ h2 ρ ≠ ampDampChannel γ₂ h2 (σ ε) := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [ρ, σ, ampDampChannel_apply, TauCeti.pauli_apply] at h01
    exact h01.symm.elim hε0 fun hrt ↦ (Real.sqrt_pos.mpr (sub_pos.mpr hγ₂.2)).ne' hrt
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ, Matrix.relativeEntropy (ampDampChannel γ₁ h1 ρ)
      (ampDampChannel γ₁ h1 (σ ε)) = (r₁ : EReal) := ⟨_, Matrix.relativeEntropy_of_posDef hA1_pd⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r₂ : ℝ, Matrix.relativeEntropy (ampDampChannel γ₂ h2 ρ)
      (ampDampChannel γ₂ h2 (σ ε)) = (r₂ : EReal) := ⟨_, Matrix.relativeEntropy_of_posDef hA2_pd⟩
  obtain ⟨_, hmem⟩ := ofReal_div_mem_relRatioSet (ampDampChannel γ₁ h1) (ampDampChannel γ₂ h2)
    hρ_dm hσε_dm hσε_pd hne hA2ne hr₁ hr₂
  dsimp only [Function.comp_def]; rw [hr₁, hr₂, EReal.toReal_coe, EReal.toReal_coe]
  exact relContractionCoeff_def (ampDampChannel γ₁ h1) (ampDampChannel γ₂ h2) ▸ le_sSup hmem

private lemma pauliX_L_eq {γ p : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hne : 2 * (1 - γ) * p ≠ 1) :
    4 * (1 - γ) / (1 - (1 - 2 * (1 - γ) * p) ^ 2) * qubitAuxF |1 - 2 * (1 - γ) * p| =
      2 * (1 - γ) / (1 - 2 * (1 - γ) * p) *
        (Real.log (1 - (1 - γ) * p) - Real.log ((1 - γ) * p)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  let q := (1 - γ) * p; let a := 1 - 2 * q
  have hq0 : 0 < q := mul_pos h1γ hp.1; have hq1 : q < 1 := by nlinarith [hγ.1, hp.2]
  have ha0 : a ≠ 0 := fun h ↦ hne (by dsimp [a, q] at h; linarith)
  have ha_abs : |a| ∈ Set.Ioo (0 : ℝ) 1 := ⟨abs_pos.mpr ha0, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hq_eq : 4 * (1 - γ) / (1 - a ^ 2) * qubitAuxF |a| =
      4 * (1 - γ) / (1 - a ^ 2) * ((1 - |a| ^ 2) / (2 * |a|) *
        (Real.log (1 + |a|) - Real.log (1 - |a|))) := by
    rw [qubitAuxF_of_mem_Ioo ha_abs, Real.log_div (by linarith [ha_abs.1]) (by linarith [ha_abs.2])]
  have h1pa : 1 + a = 2 * (1 - q) := by dsimp [a]; ring
  have h1ma : 1 - a = 2 * q := by dsimp [a]; ring
  have hlog_sub : (Real.log (1 + |a|) - Real.log (1 - |a|)) / |a| =
      (Real.log (1 - q) - Real.log q) / a := by
    rcases le_or_gt 0 a with hap | han
    · rw [abs_of_nonneg hap, h1pa, h1ma, Real.log_mul two_ne_zero (by linarith),
        Real.log_mul two_ne_zero hq0.ne']; ring
    · rw [abs_of_neg han, show 1 + -a = 1 - a by ring, show 1 - -a = 1 + a by ring,
        h1pa, h1ma, Real.log_mul two_ne_zero hq0.ne', Real.log_mul two_ne_zero (by linarith)]
      field_simp [ha0]; ring
  have hsq : 1 - a ^ 2 ≠ 0 := by nlinarith [sq_abs a, ha_abs.2]
  calc 4 * (1 - γ) / (1 - (1 - 2 * (1 - γ) * p) ^ 2) * qubitAuxF |1 - 2 * (1 - γ) * p|
      = 4 * (1 - γ) / (1 - a ^ 2) * qubitAuxF |a| := by dsimp [a, q]; ring_nf
    _ = 4 * (1 - γ) / (1 - a ^ 2) * ((1 - |a| ^ 2) / (2 * |a|) *
          (Real.log (1 + |a|) - Real.log (1 - |a|))) := hq_eq
    _ = 2 * (1 - γ) * ((Real.log (1 + |a|) - Real.log (1 - |a|)) / |a|) := by
        rw [sq_abs a]; field_simp [hsq, abs_ne_zero.mpr ha0]; ring
    _ = 2 * (1 - γ) / a * (Real.log (1 - q) - Real.log q) := by rw [hlog_sub]; ring
    _ = _ := by dsimp [a, q]; ring_nf

/-- **Section 7 boundary limit at $\rho = \mathrm{diag}(1-p, p)$ with Pauli-$X$ perturbation**
(`Final.tex:1745-1753`), algebraic logarithmic form away from $2(1 - \gamma_i)p = 1$. -/
theorem tendsto_relEntropy_ratio_ampDamp_pauliX {γ₁ γ₂ p : ℝ}
    (hγ₁ : γ₁ ∈ Set.Ioo (0 : ℝ) 1) (hγ₂ : γ₂ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hp₁ : 2 * (1 - γ₁) * p ≠ 1) (hp₂ : 2 * (1 - γ₂) * p ≠ 1) :
    let h1 : γ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₁.1.le, hγ₁.2.le⟩
    let h2 : γ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ₂.1.le, hγ₂.2.le⟩
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 - p : ℂ), p]
    let σ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun ε ↦ ρ + (ε : ℂ) • TauCeti.pauli ![1, 0, 0]
    let val : ℝ := ((1 - γ₁) / (1 - γ₂)) *
      ((1 - 2 * (1 - γ₂) * p) * (Real.log (1 - (1 - γ₁) * p) - Real.log ((1 - γ₁) * p)) /
        ((1 - 2 * (1 - γ₁) * p) * (Real.log (1 - (1 - γ₂) * p) - Real.log ((1 - γ₂) * p))))
    Tendsto (fun ε : ℝ ↦
        (Matrix.relativeEntropy (ampDampChannel γ₁ h1 ρ) (ampDampChannel γ₁ h1 (σ ε))).toReal /
          (Matrix.relativeEntropy (ampDampChannel γ₂ h2 ρ) (ampDampChannel γ₂ h2 (σ ε))).toReal)
      (𝓝[≠] 0) (𝓝 val) ∧
    ENNReal.ofReal val ≤ relContractionCoeff (ampDampChannel γ₁ h1) (ampDampChannel γ₂ h2) := by
  intro h1 h2 ρ σ val; have h1γ₂ : 0 < 1 - γ₂ := sub_pos.mpr hγ₂.2
  have hlog₂ : Real.log (1 - (1 - γ₂) * p) - Real.log ((1 - γ₂) * p) ≠ 0 := fun h0 ↦ hp₂ (by
    have hq_lt : (1 - γ₂) * p < 1 := by nlinarith [hγ₂.1, h1γ₂, hp.1, hp.2]
    have := Real.log_injOn_pos (by linarith : 0 < 1 - (1 - γ₂) * p) (mul_pos h1γ₂ hp.1)
      (sub_eq_zero.mp h0)
    linarith)
  have hval : (4 * (1 - γ₁) / (1 - (1 - 2 * (1 - γ₁) * p) ^ 2) *
        qubitAuxF |1 - 2 * (1 - γ₁) * p|) /
      (4 * (1 - γ₂) / (1 - (1 - 2 * (1 - γ₂) * p) ^ 2) *
        qubitAuxF |1 - 2 * (1 - γ₂) * p|) = val := by
    rw [pauliX_L_eq hγ₁ hp hp₁, pauliX_L_eq hγ₂ hp hp₂]; dsimp [val]
    field_simp [h1γ₂.ne', sub_ne_zero.mpr hp₁.symm, sub_ne_zero.mpr hp₂.symm, hlog₂]
  simpa only [hval] using tendsto_relEntropy_ratio_ampDamp_pauliX_bkm hγ₁ hγ₂ hp

end Section7Limits
end Papers.arxiv_2411_19890
end
