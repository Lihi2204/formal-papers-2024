module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong T. M. Chu, Meixia Lin, Kim-Chuan Toh,
   "Wasserstein distributionally robust optimization and its tractable regularization
   formulations", arXiv:2402.03942, https://arxiv.org/abs/2402.03942. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03942.Defs

/-!
# Equivalence Between Worst-Case Loss and Regularization, and Continuity

This module formalizes continuity of the regularization upper bound and worst-case loss as
functions of the Wasserstein radius, together with exact-equivalence theorems and explicit
approximate worst-case distributions from *Wasserstein distributionally robust optimization and its
tractable regularization formulations* by Hong T. M. Chu, Meixia Lin, and Kim-Chuan Toh
(`arXiv:2402.03942`), under standard Lean axioms.

1. **Radius continuity (Section 3.1 discussion)**: continuity of `wdroRegBound` on `[0, ∞)` (in
   fact on all of `ℝ`), and continuity of `wdroWorstCaseReal` on `[0, ∞)` whenever it matches
   `wdroRegBound` for every `δ > 0`.
2. **Equivalence for `r = 1` (Section 3.2)**: approximate slope-attainment condition
   `IsApproxTightAtRadius` (`(A2)`), explicit two-point mixture approximate worst-case
   distributions in `wassersteinBall d 1 P_N δ`, and the exact coincidence
   `wdroLowerBound = wdroWorstCase = wdroRegBound` (`ℒ = 𝒮 = 𝒰`).
3. **Relaxed pointwise bounds for `r = 1` (Remark 3.1 & Appendix C)**: singleton worst-case
   identities and two-sided bounds between the weighted average and maximum of pointwise weak
   Lipschitz constants `L_vec : Fin N → ℝ`, together with equivalence between pointwise
   `IsApproxTightAtRadius` and the `inf' L_vec` formulation.
4. **Equivalence for `r > 1` (Section 3.3)**: target distance set `targetDistSet` (`𝒟`),
   approximate slope-attainment condition `IsApproxTightRpow` (`(B)`), its equivalence with
   `IsApproxTightAtRadius` when `E_{P_N}[ψ^r] = 0`, explicit finitely supported approximate
   worst-case distributions in both `E_{P_N}[ψ^r] ≠ 0` and `E_{P_N}[ψ^r] = 0` cases, and the
   exact coincidence `wdroWorstCase = wdroRegBound` (`𝒮 = 𝒰`).

## Main declarations

- `Papers.arxiv_2402_03942.continuous_wdroRegBound`,
  `Papers.arxiv_2402_03942.continuousOn_wdroRegBound`,
  `Papers.arxiv_2402_03942.continuousOn_wdroWorstCaseReal_of_eq_wdroRegBound`.
- `Papers.arxiv_2402_03942.IsApproxTightAtRadius`,
  `Papers.arxiv_2402_03942.exists_mem_wassersteinBall_dirac_one_integral_ge`,
  `Papers.arxiv_2402_03942.exists_twoPointMixture_mem_wassersteinBall_one`,
  `Papers.arxiv_2402_03942.exists_mem_wassersteinBall_one_integral_ge`,
  `Papers.arxiv_2402_03942.wdroLowerBound_eq_wdroWorstCase_eq_wdroRegBound_one`,
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_one_eq`.
- `Papers.arxiv_2402_03942.isApproxTightAtRadius_iff_forall_lt_inf'`,
  `Papers.arxiv_2402_03942.wdroSingletonWorstCase_one_eq`,
  `Papers.arxiv_2402_03942.wdroWorstCase_one_relaxed_bounds`,
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_one_relaxed_bounds`.
- `Papers.arxiv_2402_03942.targetDistSet`,
  `Papers.arxiv_2402_03942.IsApproxTightRpow`,
  `Papers.arxiv_2402_03942.isApproxTightRpow_iff_isApproxTightAtRadius_of_integral_eq_zero`,
  `Papers.arxiv_2402_03942.exists_finiteSupport_mem_wassersteinBall_rpow`,
  `Papers.arxiv_2402_03942.exists_mem_wassersteinBall_rpow_integral_ge`,
  `Papers.arxiv_2402_03942.wdroWorstCase_rpow_eq_wdroRegBound`,
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_rpow_eq_wdroRegBound`.

## Source correspondence

- Section 3.1 discussion (line 620): `continuous_wdroRegBound`, `continuousOn_wdroRegBound`,
  `continuousOn_wdroWorstCaseReal_of_eq_wdroRegBound`.
- Section 3.2, Theorem 3.2 (`\label{thm:main_r1}`, lines 626–694): `IsApproxTightAtRadius`,
  `exists_mem_wassersteinBall_one_integral_ge`,
  `wdroLowerBound_eq_wdroWorstCase_eq_wdroRegBound_one`, `wdroWorstCaseReal_one_eq`.
- Section 3.2 Remark 3.1 (`\label{remark}`, lines 705–713) & Appendix C Theorem C.1
  (`\label{thm:weaker_main_r1}`, lines 2148–2196):
  `isApproxTightAtRadius_iff_forall_lt_inf'`, `wdroSingletonWorstCase_one_eq`,
  `wdroWorstCase_one_relaxed_bounds`, `wdroWorstCaseReal_one_relaxed_bounds`.
- Section 3.3, Theorem 3.3 (`\label{thm:main_r2}`, lines 760–872): `targetDistSet`,
  `IsApproxTightRpow`, `isApproxTightRpow_iff_isApproxTightAtRadius_of_integral_eq_zero`,
  `exists_mem_wassersteinBall_rpow_integral_ge`, `wdroWorstCase_rpow_eq_wdroRegBound`,
  `wdroWorstCaseReal_rpow_eq_wdroRegBound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2402_03942

/-! ### 1. Continuity of the regularization bound and worst-case loss -/

section Continuity

/-- Continuity of `δ ↦ wdroRegBound P₀ r L δ ℓ` on `ℝ` for every `0 ≤ r`. -/
theorem continuous_wdroRegBound {Z : Type*} [MeasurableSpace Z] (P₀ : Measure Z) {r : ℝ}
    (hr : 0 ≤ r) (L : ℝ) (ℓ : Z → ℝ) :
    Continuous (fun δ : ℝ ↦ wdroRegBound P₀ r L δ ℓ) := by
  simp only [wdroRegBound_def]
  exact (Real.continuous_rpow_const hr).comp
    (continuous_const.add (continuous_const.mul continuous_id))

/-- Continuity of `δ ↦ wdroRegBound P₀ r L δ ℓ` on `[0, ∞)` for `1 ≤ r`. -/
theorem continuousOn_wdroRegBound {Z : Type*} [MeasurableSpace Z] (P₀ : Measure Z) {r : ℝ}
    (hr : 1 ≤ r) (L : ℝ) (ℓ : Z → ℝ) :
    ContinuousOn (fun δ : ℝ ↦ wdroRegBound P₀ r L δ ℓ) (Set.Ici 0) :=
  (continuous_wdroRegBound P₀ (zero_le_one.trans hr) L ℓ).continuousOn

/-- Continuity of `δ ↦ wdroWorstCaseReal d r P_N δ (fun z ↦ ψ z ^ r)` on `[0, ∞)` whenever
`wdroWorstCaseReal` agrees with `wdroRegBound` for every `δ > 0`. -/
theorem continuousOn_wdroWorstCaseReal_of_eq_wdroRegBound {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ}
    (hr : 1 ≤ r) {L : ℝ} {ψ : Z → ℝ} (hψ_meas : Measurable ψ)
    (hψ_sign : r = 1 ∨ ∀ z, 0 ≤ ψ z) (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ)
    (heq : ∀ δ : ℝ, 0 < δ →
      wdroWorstCaseReal d r (MeasureTheory.finiteProbMeasure Z_data μ) δ (fun z ↦ ψ z ^ r) =
        wdroRegBound (MeasureTheory.finiteProbMeasure Z_data μ) r L δ (fun z ↦ ψ z ^ r)) :
    ContinuousOn
      (fun δ : ℝ ↦
        wdroWorstCaseReal d r (MeasureTheory.finiteProbMeasure Z_data μ) δ (fun z ↦ ψ z ^ r))
      (Set.Ici 0) := by
  let P_N : Measure Z := MeasureTheory.finiteProbMeasure Z_data μ
  let ℓ : Z → ℝ := fun z ↦ ψ z ^ r
  have hℓ_sign : r = 1 ∨ ∀ z, 0 ≤ ℓ z := hψ_sign.imp id fun h z ↦ Real.rpow_nonneg (h z) r
  have hzero := (wdroWorstCase_zero_radius Z_data hμ hd hr hψ_meas hψ_sign hLip).2.2.2
  have hreg_zero : wdroRegBound P_N r L 0 ℓ = ∫ z, ℓ z ∂P_N :=
    wdroRegBound_zero_radius P_N hr L hℓ_sign
  refine (continuousOn_wdroRegBound P_N hr L ℓ).congr fun δ hδ ↦ ?_
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · exact hzero.trans hreg_zero.symm
  · exact heq δ hδ_pos

/-- Specialized `r = 1` radius continuity of `δ ↦ wdroWorstCaseReal d 1 P_N δ ψ` on `[0, ∞)`
whenever it equals `∫ z, ψ z ∂P_N + L * δ` for all `δ > 0`. -/
theorem continuousOn_wdroWorstCaseReal_one_of_eq {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {L : ℝ}
    {ψ : Z → ℝ} (hψ_meas : Measurable ψ) (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ)
    (heq : ∀ δ : ℝ, 0 < δ →
      wdroWorstCaseReal d 1 (MeasureTheory.finiteProbMeasure Z_data μ) δ ψ =
        ∫ z, ψ z ∂MeasureTheory.finiteProbMeasure Z_data μ + L * δ) :
    ContinuousOn
      (fun δ : ℝ ↦ wdroWorstCaseReal d 1 (MeasureTheory.finiteProbMeasure Z_data μ) δ ψ)
      (Set.Ici 0) := by
  have hmain := continuousOn_wdroWorstCaseReal_of_eq_wdroRegBound Z_data hμ hd le_rfl hψ_meas
    (Or.inl rfl) hLip (fun δ hδ ↦ by simpa [Real.rpow_one, wdroRegBound_one] using heq δ hδ)
  simpa [Real.rpow_one] using hmain

end Continuity

/-! ### 2. Equivalence when `r = 1` -/

section EquivalenceOne

/-- Approximate slope-attainment condition `(A2)` at `S ⊆ Z` with constant `L` and radius `δ`:
for every `ε ∈ (0, L)` and `z ∈ S`, there exists `z' ∈ Z` with `δ ≤ d(z', z) < ∞` and
`ψ(z') - ψ(z) ≥ (L - ε) d(z', z)`. -/
def IsApproxTightAtRadius {Z : Type*} (d : Z → Z → ℝ≥0∞) (S : Set Z) (L δ : ℝ)
    (ψ : Z → ℝ) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) L, ∀ z ∈ S, ∃ z' : Z,
    ENNReal.ofReal δ ≤ d z' z ∧ d z' z < ⊤ ∧
      (L - ε) * (d z' z).toReal ≤ ψ z' - ψ z

/-- Definitional equation for `IsApproxTightAtRadius`. -/
theorem isApproxTightAtRadius_def {Z : Type*} (d : Z → Z → ℝ≥0∞) (S : Set Z) (L δ : ℝ)
    (ψ : Z → ℝ) :
    IsApproxTightAtRadius d S L δ ψ =
      (∀ ε ∈ Set.Ioo (0 : ℝ) L, ∀ z ∈ S, ∃ z' : Z,
        ENNReal.ofReal δ ≤ d z' z ∧ d z' z < ⊤ ∧
          (L - ε) * (d z' z).toReal ≤ ψ z' - ψ z) := rfl

/-- Characterization of `IsApproxTightAtRadius`. -/
@[simp, grind =]
theorem isApproxTightAtRadius_iff {Z : Type*} {d : Z → Z → ℝ≥0∞} {S : Set Z} {L δ : ℝ}
    {ψ : Z → ℝ} :
    IsApproxTightAtRadius d S L δ ψ ↔
      ∀ ε ∈ Set.Ioo (0 : ℝ) L, ∀ z ∈ S, ∃ z' : Z,
        ENNReal.ofReal δ ≤ d z' z ∧ d z' z < ⊤ ∧
          (L - ε) * (d z' z).toReal ≤ ψ z' - ψ z := Iff.rfl

/-- Antitonicity of `IsApproxTightAtRadius` in the anchor subset `S`. -/
theorem IsApproxTightAtRadius.mono_set {Z : Type*} {d : Z → Z → ℝ≥0∞} {S T : Set Z}
    (hST : T ⊆ S) {L δ : ℝ} {ψ : Z → ℝ} (h : IsApproxTightAtRadius d S L δ ψ) :
    IsApproxTightAtRadius d T L δ ψ :=
  fun ε hε z hz ↦ h ε hε z (hST hz)

/-- Antitonicity of `IsApproxTightAtRadius` in the radius `δ`. -/
theorem IsApproxTightAtRadius.anti_radius {Z : Type*} {d : Z → Z → ℝ≥0∞} {S : Set Z}
    {L δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) {ψ : Z → ℝ} (h : IsApproxTightAtRadius d S L δ₂ ψ) :
    IsApproxTightAtRadius d S L δ₁ ψ := by
  intro ε hε z hz
  obtain ⟨z', hdz, hfin, hslope⟩ := h ε hε z hz
  exact ⟨z', (ENNReal.ofReal_le_ofReal hδ).trans hdz, hfin, hslope⟩

private def diracProb {Z : Type*} [MeasurableSpace Z] (z : Z) : ProbabilityMeasure Z :=
  ⟨Measure.dirac z, inferInstance⟩

private lemma toMeasure_convexComb_dirac_eq_finiteProbMeasure {Z : Type*} [MeasurableSpace Z]
    (z' z₀ : Z) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    (convexCombProbMeasure (diracProb z') (diracProb z₀) hη).toMeasure =
      MeasureTheory.finiteProbMeasure ![z', z₀] ![η, 1 - η] := by
  rw [toMeasure_convexCombProbMeasure, MeasureTheory.finiteProbMeasure_def, Fin.sum_univ_two]
  rfl

private lemma integrable_mixtureProbMeasure {Z : Type*} [MeasurableSpace Z] {ι : Type*}
    [Fintype ι] {μ : ι → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    (P : ι → ProbabilityMeasure Z) {f : Z → ℝ}
    (hf : ∀ i, Integrable f (P i).toMeasure) :
    Integrable f (mixtureProbMeasure hμ P).toMeasure := by
  rw [toMeasure_mixtureProbMeasure, integrable_finsetSum_measure]
  intro i _
  exact (hf i).smul_measure ENNReal.ofReal_ne_top

private lemma integral_mixtureProbMeasure {Z : Type*} [MeasurableSpace Z] {ι : Type*}
    [Fintype ι] {μ : ι → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    (P : ι → ProbabilityMeasure Z) {f : Z → ℝ}
    (hf : ∀ i, Integrable f (P i).toMeasure) :
    ∫ z, f z ∂(mixtureProbMeasure hμ P).toMeasure =
      ∑ i, μ i * ∫ z, f z ∂(P i).toMeasure := by
  rw [toMeasure_mixtureProbMeasure,
    integral_finsetSum_measure (fun i _ ↦ (hf i).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hμ.nonneg i), smul_eq_mul]

private lemma ereal_coe_le_of_forall_sub_pos_le {a : ℝ} {x : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((a - ε : ℝ) : EReal) ≤ x) :
    (a : EReal) ≤ x := by
  induction x with
  | bot => exact absurd (h 1 zero_lt_one) (not_le_of_gt (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe y =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' := h ε hε
    rw [EReal.coe_le_coe_iff] at hε'
    linarith

private lemma twoPoint_dirac_one_spec {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (z₀ : Z)
    {ψ : Z → ℝ} (hA2 : IsApproxTightAtRadius d {z₀} L δ ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z' : Z) (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1),
      let P_ε : ProbabilityMeasure Z := convexCombProbMeasure (diracProb z') (diracProb z₀) hη
      wassersteinDiscrepancy d 1 P_ε.toMeasure (Measure.dirac z₀) ≤ ENNReal.ofReal δ ∧
        ψ z₀ + L * δ - ε ≤ ∫ z, ψ z ∂P_ε.toMeasure := by
  let ε₁ : ℝ := min (L / 2) (ε / δ)
  have hε₁_pos : 0 < ε₁ := lt_min (by linarith) (div_pos hε hδ)
  have hε₁_lt : ε₁ < L := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε₁_mul : ε₁ * δ ≤ ε := by
    calc
      ε₁ * δ ≤ (ε / δ) * δ := mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.le
      _ = ε := div_mul_cancel₀ ε hδ.ne'
  obtain ⟨z', hdz, hfin, hslope⟩ := hA2 ε₁ ⟨hε₁_pos, hε₁_lt⟩ z₀ (Set.mem_singleton z₀)
  let D : ℝ := (d z' z₀).toReal
  have hd_eq : d z' z₀ = ENNReal.ofReal D := (ENNReal.ofReal_toReal hfin.ne).symm
  have hδ_le_D : δ ≤ D := by
    rw [hd_eq] at hdz
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hdz
  have hD_pos : 0 < D := hδ.trans_le hδ_le_D
  let η : ℝ := δ / D
  have hη : η ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hδ.le hD_pos.le, div_le_one_of_le₀ hδ_le_D hD_pos.le⟩
  let P_ε : ProbabilityMeasure Z := convexCombProbMeasure (diracProb z') (diracProb z₀) hη
  have hP_eq : P_ε.toMeasure = MeasureTheory.finiteProbMeasure ![z', z₀] ![η, 1 - η] :=
    toMeasure_convexComb_dirac_eq_finiteProbMeasure z' z₀ hη
  refine ⟨z', η, hη, ?_, ?_⟩
  · rw [wassersteinDiscrepancy_dirac_right P_ε.toMeasure z₀ 1 hd.measurable, hP_eq,
      MeasureTheory.lintegral_finiteProbMeasure]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ENNReal.rpow_one, div_self one_ne_zero, hd.self_eq_zero z₀, mul_zero, add_zero]
    rw [hd_eq, ← ENNReal.ofReal_mul hη.1, div_mul_cancel₀ δ hD_pos.ne']
  · rw [hP_eq, MeasureTheory.integral_finiteProbMeasure ![z', z₀]
      (fun i ↦ by fin_cases i <;> [exact hη.1; exact sub_nonneg.2 hη.2]) ψ]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    have hη_mul : η * D = δ := div_mul_cancel₀ δ hD_pos.ne'
    calc
      ψ z₀ + L * δ - ε ≤ ψ z₀ + L * δ - ε₁ * δ := by linarith
      _ = ψ z₀ + η * ((L - ε₁) * D) := by rw [← hη_mul]; ring
      _ ≤ ψ z₀ + η * (ψ z' - ψ z₀) := by gcongr
      _ = η * ψ z' + (1 - η) * ψ z₀ := by ring

/-- **Singleton approximate worst-case distribution (`r = 1`)**: under `IsApproxTightAtRadius` at
`{z₀}` with `0 < L` and `0 < δ`, for every `ε > 0` there is a two-point probability measure in
`wassersteinBall d 1 (Measure.dirac z₀) δ` whose `ψ`-expectation is at least `ψ z₀ + L * δ - ε`.
-/
theorem exists_mem_wassersteinBall_dirac_one_integral_ge {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {L δ : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (z₀ : Z) {ψ : Z → ℝ}
    (hA2 : IsApproxTightAtRadius d {z₀} L δ ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P_ε ∈ wassersteinBall d 1 (Measure.dirac z₀) δ,
      ψ z₀ + L * δ - ε ≤ ∫ z, ψ z ∂P_ε.toMeasure := by
  obtain ⟨z', η, hη, hW, hint⟩ := twoPoint_dirac_one_spec hd hL hδ z₀ hA2 hε
  exact ⟨convexCombProbMeasure (diracProb z') (diracProb z₀) hη,
    mem_wassersteinBall_iff.2 hW, hint⟩

/-- Under `IsApproxTightAtRadius` at `{z₀}` with `0 < L` and `0 < δ`, the singleton worst-case
expected loss is at least `ψ z₀ + L * δ`. -/
theorem le_wdroSingletonWorstCase_one {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (z₀ : Z)
    {ψ : Z → ℝ} (hA2 : IsApproxTightAtRadius d {z₀} L δ ψ) :
    ((ψ z₀ + L * δ : ℝ) : EReal) ≤ wdroSingletonWorstCase d 1 z₀ δ ψ := by
  refine ereal_coe_le_of_forall_sub_pos_le fun ε hε ↦ ?_
  obtain ⟨z', η, hη, hW, hint⟩ := twoPoint_dirac_one_spec hd hL hδ z₀ hA2 hε
  let P_ε : ProbabilityMeasure Z := convexCombProbMeasure (diracProb z') (diracProb z₀) hη
  have hP_eq : P_ε.toMeasure = MeasureTheory.finiteProbMeasure ![z', z₀] ![η, 1 - η] :=
    toMeasure_convexComb_dirac_eq_finiteProbMeasure z' z₀ hη
  have hP_int : Integrable ψ P_ε.toMeasure := by
    rw [hP_eq]; exact MeasureTheory.integrable_finiteProbMeasure _ _ _
  calc
    ((ψ z₀ + L * δ - ε : ℝ) : EReal) ≤ ((∫ z, ψ z ∂P_ε.toMeasure : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.2 hint
    _ = erealExpect P_ε.toMeasure ψ := (erealExpect_of_integrable hP_int).symm
    _ ≤ wdroSingletonWorstCase d 1 z₀ δ ψ := by
      rw [wdroSingletonWorstCase_def, wdroWorstCase_def]
      exact le_iSup₂ (f := fun P _ ↦ erealExpect P.toMeasure ψ) P_ε
        (mem_wassersteinBall_iff.2 hW)

/-- **Explicit two-point mixture approximate worst-case distribution (`r = 1`)**: constructs
`z_tilde : Fin N → Z` and `η : Fin N → ℝ` with `η i ∈ [0, 1]` such that the weighted mixture of
two-point distributions `η_i δ_{z̃_i} + (1 - η_i) δ_{Z_i}` lies in `wassersteinBall d 1 P_N δ`,
admits an explicit `finiteProbMeasure` representation on `Fin N ⊕ Fin N`, and achieves expectation
at least `∫ z, ψ z ∂P_N + L * δ - ε`. -/
theorem exists_twoPointMixture_mem_wassersteinBall_one {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {L δ : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) {ψ : Z → ℝ}
    (hA2 : IsApproxTightAtRadius d (Set.range Z_data) L δ ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z_tilde : Fin N → Z) (η : Fin N → ℝ) (hη : ∀ i, η i ∈ Set.Icc (0 : ℝ) 1),
      let P_ε : ProbabilityMeasure Z :=
        mixtureProbMeasure hμ fun i ↦
          convexCombProbMeasure
            (⟨Measure.dirac (z_tilde i), inferInstance⟩ : ProbabilityMeasure Z)
            (⟨Measure.dirac (Z_data i), inferInstance⟩ : ProbabilityMeasure Z) (hη i)
      P_ε ∈ wassersteinBall d 1 (MeasureTheory.finiteProbMeasure Z_data μ) δ ∧
        (∃ (x : Fin N ⊕ Fin N → Z) (w : Fin N ⊕ Fin N → ℝ),
          MeasureTheory.IsWeightVec w ∧ P_ε.toMeasure = MeasureTheory.finiteProbMeasure x w) ∧
        ∫ z, ψ z ∂MeasureTheory.finiteProbMeasure Z_data μ + L * δ - ε ≤
          ∫ z, ψ z ∂P_ε.toMeasure := by
  have hsingle : ∀ i : Fin N, ∃ z' : Z, ∃ η : ℝ, ∃ hη : η ∈ Set.Icc (0 : ℝ) 1,
      wassersteinDiscrepancy d 1
          (convexCombProbMeasure (diracProb z') (diracProb (Z_data i)) hη).toMeasure
          (Measure.dirac (Z_data i)) ≤ ENNReal.ofReal δ ∧
        ψ (Z_data i) + L * δ - ε ≤
          ∫ z, ψ z ∂(convexCombProbMeasure (diracProb z') (diracProb (Z_data i)) hη).toMeasure :=
    fun i ↦ twoPoint_dirac_one_spec hd hL hδ (Z_data i)
      (hA2.mono_set (Set.singleton_subset_iff.2 (Set.mem_range_self i))) hε
  classical
  choose z_tilde η hη hW hint using hsingle
  let P_i : Fin N → ProbabilityMeasure Z := fun i ↦
    convexCombProbMeasure (diracProb (z_tilde i)) (diracProb (Z_data i)) (hη i)
  let P_ε : ProbabilityMeasure Z := mixtureProbMeasure hμ P_i
  have hPi_int : ∀ i, Integrable ψ (P_i i).toMeasure := fun i ↦ by
    rw [toMeasure_convexComb_dirac_eq_finiteProbMeasure]
    exact MeasureTheory.integrable_finiteProbMeasure _ _ _
  refine ⟨z_tilde, η, hη, ?_, ?_, ?_⟩
  · exact sum_smul_mem_wassersteinBall_finiteProbMeasure Z_data hμ hd.measurable le_rfl hδ.le P_i
      hW
  · let x : Fin N ⊕ Fin N → Z := Sum.elim z_tilde Z_data
    let w : Fin N ⊕ Fin N → ℝ := Sum.elim (fun i ↦ μ i * η i) (fun i ↦ μ i * (1 - η i))
    have hw : MeasureTheory.IsWeightVec w := by
      refine ⟨fun j ↦ ?_, ?_⟩
      · rcases j with i | i
        · exact mul_nonneg (hμ.nonneg i) (hη i).1
        · exact mul_nonneg (hμ.nonneg i) (sub_nonneg.2 (hη i).2)
      · rw [Fintype.sum_sum_type]
        calc
          (∑ i : Fin N, μ i * η i) + ∑ i : Fin N, μ i * (1 - η i)
            = ∑ i : Fin N, (μ i * η i + μ i * (1 - η i)) := Finset.sum_add_distrib.symm
          _ = ∑ i : Fin N, μ i := Finset.sum_congr rfl fun i _ ↦ by ring
          _ = 1 := hμ.sum_eq_one
    refine ⟨x, w, hw, ?_⟩
    rw [toMeasure_mixtureProbMeasure, MeasureTheory.finiteProbMeasure_def, Fintype.sum_sum_type]
    have hL_sum :
        ∑ i : Fin N, ENNReal.ofReal (μ i) • (P_i i).toMeasure =
          (∑ i : Fin N, ENNReal.ofReal (μ i * η i) • Measure.dirac (z_tilde i)) +
            ∑ i : Fin N, ENNReal.ofReal (μ i * (1 - η i)) • Measure.dirac (Z_data i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [P_i]
      rw [toMeasure_convexCombProbMeasure, smul_add, smul_smul, smul_smul,
        ← ENNReal.ofReal_mul (hμ.nonneg i), ← ENNReal.ofReal_mul (hμ.nonneg i)]
      rfl
    exact hL_sum
  · change ∫ z, ψ z ∂MeasureTheory.finiteProbMeasure Z_data μ + L * δ - ε ≤
        ∫ z, ψ z ∂(mixtureProbMeasure hμ P_i).toMeasure
    rw [integral_mixtureProbMeasure hμ P_i hPi_int,
      MeasureTheory.integral_finiteProbMeasure Z_data hμ.nonneg ψ]
    calc
      (∑ i : Fin N, μ i • ψ (Z_data i)) + L * δ - ε
        = ∑ i : Fin N, μ i * (ψ (Z_data i) + L * δ - ε) := by
          simp only [smul_eq_mul, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.sum_mul, hμ.sum_eq_one, one_mul]
      _ ≤ ∑ i : Fin N, μ i * ∫ z, ψ z ∂(P_i i).toMeasure :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hint i) (hμ.nonneg i)

/-- **Approximate worst-case distribution (`r = 1`)**: under `IsApproxTightAtRadius` at
`Set.range Z_data` with `0 < L` and `0 < δ`, for every `ε > 0` there exists an explicit finitely
supported `P_ε ∈ wassersteinBall d 1 P_N δ` with
`∫ z, ψ z ∂P_N + L * δ - ε ≤ ∫ z, ψ z ∂P_ε.toMeasure`. -/
theorem exists_mem_wassersteinBall_one_integral_ge {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {L δ : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) {ψ : Z → ℝ}
    (hA2 : IsApproxTightAtRadius d (Set.range Z_data) L δ ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P_ε ∈ wassersteinBall d 1 (MeasureTheory.finiteProbMeasure Z_data μ) δ,
      ∫ z, ψ z ∂MeasureTheory.finiteProbMeasure Z_data μ + L * δ - ε ≤
        ∫ z, ψ z ∂P_ε.toMeasure := by
  obtain ⟨z_tilde, η, hη, hmem, _, hint⟩ :=
    exists_twoPointMixture_mem_wassersteinBall_one Z_data hμ hd hL hδ hA2 hε
  exact ⟨_, hmem, hint⟩

/-- **Exact equivalence when `r = 1` (`EReal` form)**: under weak Lipschitzness and approximate
slope attainment `(A2)` on `Set.range Z_data` with `0 < L` and `0 < δ`, the singleton lower
bound, worst-case expected loss, and regularization upper bound coincide:
`ℒ = 𝒮 = E_{P_N}[ψ(Z)] + L δ`. -/
theorem wdroLowerBound_eq_wdroWorstCase_eq_wdroRegBound_one {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {L δ : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) {ψ : Z → ℝ} (hψ_meas : Measurable ψ)
    (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ)
    (hA2 : IsApproxTightAtRadius d (Set.range Z_data) L δ ψ) :
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    wdroLowerBound Z_data μ d 1 δ ψ = wdroWorstCase d 1 P_N δ ψ ∧
      wdroWorstCase d 1 P_N δ ψ = ((∫ z, ψ z ∂P_N + L * δ : ℝ) : EReal) := by
  dsimp only
  let P_N := MeasureTheory.finiteProbMeasure Z_data μ
  have hlow_ge : ((∫ z, ψ z ∂P_N + L * δ : ℝ) : EReal) ≤ wdroLowerBound Z_data μ d 1 δ ψ := by
    rw [wdroLowerBound_def]
    have hsum : ((∫ z, ψ z ∂P_N + L * δ : ℝ) : EReal) =
        ∑ i : Fin N, (μ i : EReal) * ((ψ (Z_data i) + L * δ : ℝ) : EReal) := by
      rw [MeasureTheory.integral_finiteProbMeasure Z_data hμ.nonneg ψ]
      have h1 : (∑ i : Fin N, μ i * (ψ (Z_data i) + L * δ)) =
          (∑ i : Fin N, μ i • ψ (Z_data i)) + L * δ := by
        simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          hμ.sum_eq_one, one_mul]
      rw [← h1, EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_mul _ _).symm
    rw [hsum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.2 (hμ.nonneg i))
    exact le_wdroSingletonWorstCase_one hd hL hδ (Z_data i)
      (hA2.mono_set (Set.singleton_subset_iff.2 (Set.mem_range_self i)))
  have hlow_le : wdroLowerBound Z_data μ d 1 δ ψ ≤ wdroWorstCase d 1 P_N δ ψ :=
    wdroLowerBound_le_wdroWorstCase Z_data hμ hd le_rfl hδ.le ψ
  have hupp : wdroWorstCase d 1 P_N δ ψ ≤ ((∫ z, ψ z ∂P_N + L * δ : ℝ) : EReal) := by
    simpa [Real.rpow_one, wdroRegBound_one] using
      wdroWorstCase_le_wdroRegBound Z_data hμ hd le_rfl hδ.le hψ_meas (Or.inl rfl) hLip
  have hS : wdroWorstCase d 1 P_N δ ψ = ((∫ z, ψ z ∂P_N + L * δ : ℝ) : EReal) :=
    le_antisymm hupp (hlow_ge.trans hlow_le)
  exact ⟨le_antisymm hlow_le (hS.symm ▸ hlow_ge), hS⟩

/-- **Exact equivalence when `r = 1` (`ℝ` form)**: under weak Lipschitzness and approximate slope
attainment `(A2)` on `Set.range Z_data` with `0 < L` and `0 < δ`,
`wdroWorstCaseReal d 1 P_N δ ψ = ∫ z, ψ z ∂P_N + L * δ`. -/
theorem wdroWorstCaseReal_one_eq {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ} (hμ : MeasureTheory.IsWeightVec μ)
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) {ψ : Z → ℝ}
    (hψ_meas : Measurable ψ) (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ)
    (hA2 : IsApproxTightAtRadius d (Set.range Z_data) L δ ψ) :
    wdroWorstCaseReal d 1 (MeasureTheory.finiteProbMeasure Z_data μ) δ ψ =
      ∫ z, ψ z ∂MeasureTheory.finiteProbMeasure Z_data μ + L * δ := by
  apply EReal.coe_injective
  have hcoe := wdroWorstCase_eq_coe_wdroWorstCaseReal Z_data hμ hd le_rfl hδ.le hψ_meas
    (Or.inl rfl) hLip
  simp only [Real.rpow_one] at hcoe
  rw [← hcoe]
  exact (wdroLowerBound_eq_wdroWorstCase_eq_wdroRegBound_one Z_data hμ hd hL hδ hψ_meas hLip
    hA2).2

/-- Radius continuity of `δ ↦ wdroWorstCaseReal d 1 P_N δ ψ` on `[0, ∞)` when
`IsApproxTightAtRadius` holds at every positive radius `δ > 0`. -/
theorem continuousOn_wdroWorstCaseReal_one_of_isApproxTightAtRadius {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {L : ℝ}
    (hL : 0 < L) {ψ : Z → ℝ} (hψ_meas : Measurable ψ)
    (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ)
    (hA2 : ∀ δ : ℝ, 0 < δ → IsApproxTightAtRadius d (Set.range Z_data) L δ ψ) :
    ContinuousOn
      (fun δ : ℝ ↦ wdroWorstCaseReal d 1 (MeasureTheory.finiteProbMeasure Z_data μ) δ ψ)
      (Set.Ici 0) :=
  continuousOn_wdroWorstCaseReal_one_of_eq Z_data hμ hd hψ_meas hLip
    fun δ hδ ↦ wdroWorstCaseReal_one_eq Z_data hμ hd hL hδ hψ_meas hLip (hA2 δ hδ)

end EquivalenceOne

/-! ### 3. Relaxed pointwise bounds when `r = 1` -/

section RelaxedPointwiseOne

/-- Equivalence between pointwise `IsApproxTightAtRadius` at each `{Z_data i}` with constant
`L_vec i > 0` and the uniform-`ε ∈ (0, min_i L_vec i)` condition. -/
theorem isApproxTightAtRadius_iff_forall_lt_inf' {Z : Type*} {N : ℕ} (Z_data : Fin N → Z)
    (hne : (Finset.univ : Finset (Fin N)).Nonempty) (d : Z → Z → ℝ≥0∞) (L_vec : Fin N → ℝ)
    (hL : ∀ i, 0 < L_vec i) (δ : ℝ) (ψ : Z → ℝ) :
    (∀ i : Fin N, IsApproxTightAtRadius d {Z_data i} (L_vec i) δ ψ) ↔
      (∀ ε ∈ Set.Ioo (0 : ℝ) (Finset.univ.inf' hne L_vec), ∀ i : Fin N, ∃ z' : Z,
        ENNReal.ofReal δ ≤ d z' (Z_data i) ∧ d z' (Z_data i) < ⊤ ∧
          (L_vec i - ε) * (d z' (Z_data i)).toReal ≤ ψ z' - ψ (Z_data i)) := by
  constructor
  · intro h ε hε i
    have hεi : ε ∈ Set.Ioo (0 : ℝ) (L_vec i) :=
      ⟨hε.1, lt_of_lt_of_le hε.2 (Finset.inf'_le L_vec (Finset.mem_univ i))⟩
    exact h i ε hεi (Z_data i) (Set.mem_singleton (Z_data i))
  · intro h i ε hε z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    let m : ℝ := Finset.univ.inf' hne L_vec
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).2 fun j _ ↦ hL j
    let ε' : ℝ := min ε (m / 2)
    have hε'_mem : ε' ∈ Set.Ioo (0 : ℝ) m :=
      ⟨lt_min hε.1 (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    obtain ⟨z', hdz, hfin, hslope⟩ := h ε' hε'_mem i
    refine ⟨z', hdz, hfin, ?_⟩
    have hle : L_vec i - ε ≤ L_vec i - ε' := sub_le_sub_left (min_le_left _ _) _
    exact (mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg).trans hslope

private lemma dirac_eq_finiteProbMeasure_finOne {Z : Type*} [MeasurableSpace Z] (z₀ : Z) :
    Measure.dirac z₀ = MeasureTheory.finiteProbMeasure (fun _ : Fin 1 ↦ z₀) (fun _ ↦ 1) := by
  rw [MeasureTheory.finiteProbMeasure_def]
  simp

private lemma isWeightVec_finOne : MeasureTheory.IsWeightVec (fun _ : Fin 1 ↦ (1 : ℝ)) :=
  ⟨fun _ ↦ zero_le_one, by simp⟩

/-- **Singleton worst-case identity (`r = 1`)**: under `IsWeakLipschitzAt d {z₀} L ψ` and
`IsApproxTightAtRadius d {z₀} L δ ψ` with `0 < L` and `0 < δ`,
`wdroSingletonWorstCase d 1 z₀ δ ψ = ((ψ z₀ + L * δ : ℝ) : EReal)`. -/
theorem wdroSingletonWorstCase_one_eq {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (z₀ : Z)
    {ψ : Z → ℝ} (hψ_meas : Measurable ψ) (hLip : IsWeakLipschitzAt d {z₀} L ψ)
    (hA2 : IsApproxTightAtRadius d {z₀} L δ ψ) :
    wdroSingletonWorstCase d 1 z₀ δ ψ = ((ψ z₀ + L * δ : ℝ) : EReal) := by
  have hrange : Set.range (fun _ : Fin 1 ↦ z₀) = {z₀} := by ext z; simp [eq_comm]
  rw [wdroSingletonWorstCase_def, dirac_eq_finiteProbMeasure_finOne z₀]
  have hmain := (wdroLowerBound_eq_wdroWorstCase_eq_wdroRegBound_one (fun _ : Fin 1 ↦ z₀)
    isWeightVec_finOne hd hL hδ hψ_meas (hrange ▸ hLip) (hrange ▸ hA2)).2
  simpa [← dirac_eq_finiteProbMeasure_finOne z₀] using hmain

/-- **Singleton real worst-case identity (`r = 1`)**: under `IsWeakLipschitzAt d {z₀} L ψ` and
`IsApproxTightAtRadius d {z₀} L δ ψ` with `0 < L` and `0 < δ`,
`wdroWorstCaseReal d 1 (Measure.dirac z₀) δ ψ = ψ z₀ + L * δ`. -/
theorem wdroWorstCaseReal_dirac_one_eq {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {L δ : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (z₀ : Z) {ψ : Z → ℝ} (hψ_meas : Measurable ψ)
    (hLip : IsWeakLipschitzAt d {z₀} L ψ) (hA2 : IsApproxTightAtRadius d {z₀} L δ ψ) :
    wdroWorstCaseReal d 1 (Measure.dirac z₀) δ ψ = ψ z₀ + L * δ := by
  have hrange : Set.range (fun _ : Fin 1 ↦ z₀) = {z₀} := by ext z; simp [eq_comm]
  rw [dirac_eq_finiteProbMeasure_finOne z₀]
  have hmain := wdroWorstCaseReal_one_eq (fun _ : Fin 1 ↦ z₀) isWeightVec_finOne hd hL hδ hψ_meas
    (hrange ▸ hLip) (hrange ▸ hA2)
  simpa [← dirac_eq_finiteProbMeasure_finOne z₀] using hmain

/-- **Relaxed pointwise bounds when `r = 1` (`EReal` form)**: given pointwise weak Lipschitz
constants `L_vec : Fin N → ℝ` with `0 < L_vec i` satisfying the `inf' L_vec` approximate
slope-attainment condition at each `Z_data i`, every singleton worst-case equals
`ψ (Z_data i) + L_vec i * δ`, `wdroLowerBound` equals `∫ ψ ∂P_N + (∑ i, μ i * L_vec i) * δ`,
and `wdroWorstCase` is sandwiched between `∫ ψ ∂P_N + (∑ i, μ i * L_vec i) * δ` and
`∫ ψ ∂P_N + (sup' L_vec) * δ`. -/
theorem wdroWorstCase_one_relaxed_bounds {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d)
    (L_vec : Fin N → ℝ) (hL_pos : ∀ i, 0 < L_vec i) {δ : ℝ} (hδ : 0 < δ) {ψ : Z → ℝ}
    (hψ_meas : Measurable ψ) (hLip : ∀ i, IsWeakLipschitzAt d {Z_data i} (L_vec i) ψ)
    (hC2 : ∀ ε ∈ Set.Ioo (0 : ℝ) (Finset.univ.inf' (Finset.univ_nonempty_iff.2 hμ.nonempty) L_vec),
      ∀ i : Fin N, ∃ z' : Z,
        ENNReal.ofReal δ ≤ d z' (Z_data i) ∧ d z' (Z_data i) < ⊤ ∧
          (L_vec i - ε) * (d z' (Z_data i)).toReal ≤ ψ z' - ψ (Z_data i)) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty_iff.2 hμ.nonempty
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    (∀ i : Fin N, wdroSingletonWorstCase d 1 (Z_data i) δ ψ =
      ((ψ (Z_data i) + L_vec i * δ : ℝ) : EReal)) ∧
      wdroLowerBound Z_data μ d 1 δ ψ =
        ((∫ z, ψ z ∂P_N + (∑ i : Fin N, μ i * L_vec i) * δ : ℝ) : EReal) ∧
      ((∫ z, ψ z ∂P_N + (∑ i : Fin N, μ i * L_vec i) * δ : ℝ) : EReal) ≤
        wdroWorstCase d 1 P_N δ ψ ∧
      wdroWorstCase d 1 P_N δ ψ ≤
        ((∫ z, ψ z ∂P_N + Finset.univ.sup' hne L_vec * δ : ℝ) : EReal) := by
  dsimp only
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty_iff.2 hμ.nonempty
  let P_N := MeasureTheory.finiteProbMeasure Z_data μ
  have hA2 : ∀ i : Fin N, IsApproxTightAtRadius d {Z_data i} (L_vec i) δ ψ :=
    (isApproxTightAtRadius_iff_forall_lt_inf' Z_data hne d L_vec hL_pos δ ψ).2 hC2
  have hsingle : ∀ i : Fin N,
      wdroSingletonWorstCase d 1 (Z_data i) δ ψ = ((ψ (Z_data i) + L_vec i * δ : ℝ) : EReal) :=
    fun i ↦ wdroSingletonWorstCase_one_eq hd (hL_pos i) hδ (Z_data i) hψ_meas (hLip i) (hA2 i)
  have hlow_eq : wdroLowerBound Z_data μ d 1 δ ψ =
      ((∫ z, ψ z ∂P_N + (∑ i : Fin N, μ i * L_vec i) * δ : ℝ) : EReal) := by
    rw [wdroLowerBound_def]
    simp_rw [hsingle, ← EReal.coe_mul]
    rw [← EReal.coe_finsetSum, EReal.coe_eq_coe_iff,
      MeasureTheory.integral_finiteProbMeasure Z_data hμ.nonneg ψ]
    simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  have hlow_le : ((∫ z, ψ z ∂P_N + (∑ i : Fin N, μ i * L_vec i) * δ : ℝ) : EReal) ≤
      wdroWorstCase d 1 P_N δ ψ :=
    hlow_eq ▸ wdroLowerBound_le_wdroWorstCase Z_data hμ hd le_rfl hδ.le ψ
  let L_max : ℝ := Finset.univ.sup' hne L_vec
  have hLip_max : IsWeakLipschitzAt d (Set.range Z_data) L_max ψ := by
    obtain ⟨i₀, _⟩ := hne
    have hL_max_nonneg : 0 ≤ L_max :=
      (hL_pos i₀).le.trans (Finset.le_sup' L_vec (Finset.mem_univ i₀))
    refine ⟨hL_max_nonneg, ?_⟩
    rintro z ⟨i, rfl⟩ z'
    exact ((hLip i).mono_const (Finset.le_sup' L_vec (Finset.mem_univ i))).bound
      (Set.mem_singleton (Z_data i)) z'
  have hupp : wdroWorstCase d 1 P_N δ ψ ≤ ((∫ z, ψ z ∂P_N + L_max * δ : ℝ) : EReal) := by
    simpa [Real.rpow_one, wdroRegBound_one] using
      wdroWorstCase_le_wdroRegBound Z_data hμ hd le_rfl hδ.le hψ_meas (Or.inl rfl) hLip_max
  exact ⟨hsingle, hlow_eq, hlow_le, hupp⟩

/-- **Relaxed pointwise bounds when `r = 1` (`ℝ` form)**: under pointwise weak Lipschitz constants
`L_vec : Fin N → ℝ` with `0 < L_vec i` and the `inf' L_vec` approximate slope-attainment
condition, `wdroWorstCaseReal d 1 P_N δ ψ` is bounded below by
`∫ ψ ∂P_N + (∑ i, μ i * L_vec i) * δ` and above by `∫ ψ ∂P_N + (sup' L_vec) * δ`. -/
theorem wdroWorstCaseReal_one_relaxed_bounds {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d)
    (L_vec : Fin N → ℝ) (hL_pos : ∀ i, 0 < L_vec i) {δ : ℝ} (hδ : 0 < δ) {ψ : Z → ℝ}
    (hψ_meas : Measurable ψ) (hLip : ∀ i, IsWeakLipschitzAt d {Z_data i} (L_vec i) ψ)
    (hC2 : ∀ ε ∈ Set.Ioo (0 : ℝ) (Finset.univ.inf' (Finset.univ_nonempty_iff.2 hμ.nonempty) L_vec),
      ∀ i : Fin N, ∃ z' : Z,
        ENNReal.ofReal δ ≤ d z' (Z_data i) ∧ d z' (Z_data i) < ⊤ ∧
          (L_vec i - ε) * (d z' (Z_data i)).toReal ≤ ψ z' - ψ (Z_data i)) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty_iff.2 hμ.nonempty
    let P_N := MeasureTheory.finiteProbMeasure Z_data μ
    ∫ z, ψ z ∂P_N + (∑ i : Fin N, μ i * L_vec i) * δ ≤ wdroWorstCaseReal d 1 P_N δ ψ ∧
      wdroWorstCaseReal d 1 P_N δ ψ ≤ ∫ z, ψ z ∂P_N + Finset.univ.sup' hne L_vec * δ := by
  dsimp only
  let hne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty_iff.2 hμ.nonempty
  let P_N := MeasureTheory.finiteProbMeasure Z_data μ
  let L_max : ℝ := Finset.univ.sup' hne L_vec
  have hLip_max : IsWeakLipschitzAt d (Set.range Z_data) L_max ψ := by
    obtain ⟨i₀, _⟩ := hne
    refine ⟨(hL_pos i₀).le.trans (Finset.le_sup' L_vec (Finset.mem_univ i₀)), ?_⟩
    rintro z ⟨i, rfl⟩ z'
    exact ((hLip i).mono_const (Finset.le_sup' L_vec (Finset.mem_univ i))).bound
      (Set.mem_singleton (Z_data i)) z'
  have hcoe := wdroWorstCase_eq_coe_wdroWorstCaseReal Z_data hμ hd le_rfl hδ.le hψ_meas
    (Or.inl rfl) hLip_max
  simp only [Real.rpow_one] at hcoe
  obtain ⟨_, _, hlow, hupp⟩ :=
    wdroWorstCase_one_relaxed_bounds Z_data hμ hd L_vec hL_pos hδ hψ_meas hLip hC2
  rw [hcoe, EReal.coe_le_coe_iff] at hlow hupp
  exact ⟨hlow, hupp⟩

end RelaxedPointwiseOne

/-! ### 4. Equivalence when `r > 1` -/

section EquivalenceRpow

/-- Target distance set `𝒟(z) ⊆ ℝ` in condition `(B)` for exponent `r > 1`:
`{ψ(z) / (E_{P_N}[ψ^r])^(1/r) * δ}` when `E_{P_N}[ψ^r] ≠ 0`, and `[δ, ∞)` otherwise. -/
def targetDistSet {Z : Type*} [MeasurableSpace Z] (P_N : Measure Z) (r δ : ℝ)
    (ψ : Z → ℝ) (z : Z) : Set ℝ :=
  @ite _ (∫ u, ψ u ^ r ∂P_N ≠ 0) (Classical.propDecidable _)
    {ψ z / (∫ u, ψ u ^ r ∂P_N) ^ (1 / r) * δ} (Set.Ici δ)

/-- Definitional equation for `targetDistSet`. -/
theorem targetDistSet_def {Z : Type*} [MeasurableSpace Z] (P_N : Measure Z) (r δ : ℝ)
    (ψ : Z → ℝ) (z : Z) :
    targetDistSet P_N r δ ψ z =
      @ite _ (∫ u, ψ u ^ r ∂P_N ≠ 0) (Classical.propDecidable _)
        {ψ z / (∫ u, ψ u ^ r ∂P_N) ^ (1 / r) * δ} (Set.Ici δ) := rfl

/-- Evaluation of `targetDistSet` when `∫ u, ψ u ^ r ∂P_N ≠ 0`. -/
theorem targetDistSet_of_ne_zero {Z : Type*} [MeasurableSpace Z] {P_N : Measure Z} {r δ : ℝ}
    {ψ : Z → ℝ} (h : ∫ u, ψ u ^ r ∂P_N ≠ 0) (z : Z) :
    targetDistSet P_N r δ ψ z = {ψ z / (∫ u, ψ u ^ r ∂P_N) ^ (1 / r) * δ} :=
  ite_eq_left h

/-- Evaluation of `targetDistSet` when `∫ u, ψ u ^ r ∂P_N = 0`. -/
theorem targetDistSet_of_eq_zero {Z : Type*} [MeasurableSpace Z] {P_N : Measure Z} {r δ : ℝ}
    {ψ : Z → ℝ} (h : ∫ u, ψ u ^ r ∂P_N = 0) (z : Z) :
    targetDistSet P_N r δ ψ z = Set.Ici δ :=
  ite_eq_right (not_not.2 h)

/-- Approximate slope-attainment condition `(B)` for `r > 1` on `S ⊆ Z`: for every
`ε ∈ (0, L)` and `z ∈ S`, there exists `z' ∈ Z` with `d(z', z) < ∞`,
`(d z' z).toReal ∈ targetDistSet P_N r δ ψ z`, and
`(L - ε) * (d z' z).toReal ≤ ψ z' - ψ z`. -/
def IsApproxTightRpow {Z : Type*} [MeasurableSpace Z] (P_N : Measure Z)
    (d : Z → Z → ℝ≥0∞) (S : Set Z) (r L δ : ℝ) (ψ : Z → ℝ) : Prop :=
  ∀ ε ∈ Set.Ioo (0 : ℝ) L, ∀ z ∈ S, ∃ z' : Z,
    d z' z < ⊤ ∧ (d z' z).toReal ∈ targetDistSet P_N r δ ψ z ∧
      (L - ε) * (d z' z).toReal ≤ ψ z' - ψ z

/-- Definitional equation for `IsApproxTightRpow`. -/
theorem isApproxTightRpow_def {Z : Type*} [MeasurableSpace Z] (P_N : Measure Z)
    (d : Z → Z → ℝ≥0∞) (S : Set Z) (r L δ : ℝ) (ψ : Z → ℝ) :
    IsApproxTightRpow P_N d S r L δ ψ =
      (∀ ε ∈ Set.Ioo (0 : ℝ) L, ∀ z ∈ S, ∃ z' : Z,
        d z' z < ⊤ ∧ (d z' z).toReal ∈ targetDistSet P_N r δ ψ z ∧
          (L - ε) * (d z' z).toReal ≤ ψ z' - ψ z) := rfl

/-- Characterization of `IsApproxTightRpow`. -/
@[simp, grind =]
theorem isApproxTightRpow_iff {Z : Type*} [MeasurableSpace Z] {P_N : Measure Z}
    {d : Z → Z → ℝ≥0∞} {S : Set Z} {r L δ : ℝ} {ψ : Z → ℝ} :
    IsApproxTightRpow P_N d S r L δ ψ ↔
      ∀ ε ∈ Set.Ioo (0 : ℝ) L, ∀ z ∈ S, ∃ z' : Z,
        d z' z < ⊤ ∧ (d z' z).toReal ∈ targetDistSet P_N r δ ψ z ∧
          (L - ε) * (d z' z).toReal ≤ ψ z' - ψ z := Iff.rfl

/-- Antitonicity of `IsApproxTightRpow` in the anchor subset `S`. -/
theorem IsApproxTightRpow.mono_set {Z : Type*} [MeasurableSpace Z] {P_N : Measure Z}
    {d : Z → Z → ℝ≥0∞} {S T : Set Z} (hST : T ⊆ S) {r L δ : ℝ} {ψ : Z → ℝ}
    (h : IsApproxTightRpow P_N d S r L δ ψ) :
    IsApproxTightRpow P_N d T r L δ ψ :=
  fun ε hε z hz ↦ h ε hε z (hST hz)

/-- When `E_{P_N}[ψ^r] = 0`, condition `(B)` (`IsApproxTightRpow`) coincides with condition
`(A2)` (`IsApproxTightAtRadius`). -/
theorem isApproxTightRpow_iff_isApproxTightAtRadius_of_integral_eq_zero {Z : Type*}
    [MeasurableSpace Z] {P_N : Measure Z} {d : Z → Z → ℝ≥0∞} {S : Set Z} {r L δ : ℝ}
    {ψ : Z → ℝ} (h0 : ∫ u, ψ u ^ r ∂P_N = 0) :
    IsApproxTightRpow P_N d S r L δ ψ ↔ IsApproxTightAtRadius d S L δ ψ := by
  have hle : ∀ {x : ℝ≥0∞}, x < ⊤ → (x.toReal ∈ Set.Ici δ ↔ ENNReal.ofReal δ ≤ x) := by
    intro x hx
    have hx_eq : x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx.ne).symm
    conv_rhs => rw [hx_eq]
    rw [ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, Set.mem_Ici]
  simp only [isApproxTightRpow_iff, isApproxTightAtRadius_iff, targetDistSet_of_eq_zero h0]
  exact ⟨fun h ε hε z hz ↦ by
      obtain ⟨z', hfin, hmem, hslope⟩ := h ε hε z hz
      exact ⟨z', (hle hfin).1 hmem, hfin, hslope⟩,
    fun h ε hε z hz ↦ by
      obtain ⟨z', hdz, hfin, hslope⟩ := h ε hε z hz
      exact ⟨z', hfin, (hle hfin).2 hdz, hslope⟩⟩

/-- When `IsCostFunction d` holds and `ψ z = 0`, choosing `z' = z` satisfies condition `(B)` at
`z` whenever `E_{P_N}[ψ^r] ≠ 0`. -/
theorem zero_mem_targetDistSet_self {Z : Type*} [MeasurableSpace Z] {P_N : Measure Z}
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r δ : ℝ} {ψ : Z → ℝ}
    (h0 : ∫ u, ψ u ^ r ∂P_N ≠ 0) {z : Z} (hz : ψ z = 0) :
    d z z < ⊤ ∧ (d z z).toReal ∈ targetDistSet P_N r δ ψ z ∧
      ∀ L ε : ℝ, (L - ε) * (d z z).toReal ≤ ψ z - ψ z := by
  rw [hd.self_eq_zero z, targetDistSet_of_ne_zero h0 z]
  simp [hz]

private lemma isCoupling_sum_dirac_prod_dirac {Z : Type*} [MeasurableSpace Z] {N : ℕ}
    (z_tilde Z_data : Fin N → Z) {μ : Fin N → ℝ} :
    TauCeti.IsCoupling
      (∑ i : Fin N, ENNReal.ofReal (μ i) • (Measure.dirac (z_tilde i)).prod
        (Measure.dirac (Z_data i)))
      (MeasureTheory.finiteProbMeasure z_tilde μ)
      (MeasureTheory.finiteProbMeasure Z_data μ) := by
  classical
  have hind : ∀ s : Finset (Fin N),
      TauCeti.IsCoupling
        (∑ i ∈ s, ENNReal.ofReal (μ i) • (Measure.dirac (z_tilde i)).prod
          (Measure.dirac (Z_data i)))
        (∑ i ∈ s, ENNReal.ofReal (μ i) • Measure.dirac (z_tilde i))
        (∑ i ∈ s, ENNReal.ofReal (μ i) • Measure.dirac (Z_data i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
      exact ((TauCeti.isCoupling_prod (Measure.dirac (z_tilde i))
        (Measure.dirac (Z_data i))).smul (ENNReal.ofReal (μ i))).add ih
  simpa [MeasureTheory.finiteProbMeasure_def] using hind Finset.univ

/-- **Explicit finitely supported approximate worst-case distribution (`r > 1`)**: under
`IsApproxTightRpow` on `Set.range Z_data` with `1 < r`, `0 < δ`, and `0 ≤ ψ`, for every
`ε ∈ (0, min L (δ * L))` there exists an explicit finitely supported
`P_ε ∈ wassersteinBall d r P_N δ` (represented as `finiteProbMeasure` on `Fin N ⊕ Fin N`,
reducing to `finiteProbMeasure z_tilde μ` when `E_{P_N}[ψ^r] ≠ 0` and a mixture of two-point
distributions when `E_{P_N}[ψ^r] = 0`) with
`((∫ z, ψ z ^ r ∂P_N) ^ (1 / r) + L * δ - ε) ^ r ≤ ∫ z, ψ z ^ r ∂P_ε.toMeasure`. -/
theorem exists_finiteSupport_mem_wassersteinBall_rpow {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r L δ : ℝ}
    (hr : 1 < r) (hδ : 0 < δ) {ψ : Z → ℝ} (hψ0 : ∀ z, 0 ≤ ψ z)
    (hB : IsApproxTightRpow (MeasureTheory.finiteProbMeasure Z_data μ) d (Set.range Z_data)
      r L δ ψ)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (min L (δ * L))) :
    ∃ (x : Fin N ⊕ Fin N → Z) (w : Fin N ⊕ Fin N → ℝ) (hw : MeasureTheory.IsWeightVec w),
      let P_ε : ProbabilityMeasure Z :=
        ⟨MeasureTheory.finiteProbMeasure x w,
          MeasureTheory.isProbabilityMeasure_finiteProbMeasure x hw⟩
      P_ε ∈ wassersteinBall d r (MeasureTheory.finiteProbMeasure Z_data μ) δ ∧
        ((∫ z, ψ z ^ r ∂MeasureTheory.finiteProbMeasure Z_data μ) ^ (1 / r) + L * δ - ε) ^ r ≤
          ∫ z, ψ z ^ r ∂P_ε.toMeasure := by
  let P_N : Measure Z := MeasureTheory.finiteProbMeasure Z_data μ
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hε_pos : 0 < ε := hε.1
  have hε_lt_dL : ε < δ * L := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have hε_div_mem : ε / δ ∈ Set.Ioo (0 : ℝ) L :=
    ⟨div_pos hε_pos hδ, (div_lt_iff₀ hδ).2 (by linarith)⟩
  have hchoose : ∀ i : Fin N, ∃ z' : Z,
      d z' (Z_data i) < ⊤ ∧
        (d z' (Z_data i)).toReal ∈ targetDistSet P_N r δ ψ (Z_data i) ∧
        (L - ε / δ) * (d z' (Z_data i)).toReal ≤ ψ z' - ψ (Z_data i) := fun i ↦
    hB (ε / δ) hε_div_mem (Z_data i) (Set.mem_range_self i)
  classical
  choose z_tilde hfin hmem_D hslope using hchoose
  let D : Fin N → ℝ := fun i ↦ (d (z_tilde i) (Z_data i)).toReal
  have hd_eq : ∀ i, d (z_tilde i) (Z_data i) = ENNReal.ofReal (D i) := fun i ↦
    (ENNReal.ofReal_toReal (hfin i).ne).symm
  let A : ℝ := ∫ z, ψ z ^ r ∂P_N
  have hA_eq : A = ∑ i : Fin N, μ i * ψ (Z_data i) ^ r := by
    simp only [A, P_N, MeasureTheory.integral_finiteProbMeasure Z_data hμ.nonneg, smul_eq_mul]
  have hA_nonneg : 0 ≤ A := by
    rw [hA_eq]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμ.nonneg i) (Real.rpow_nonneg (hψ0 _) r)
  by_cases hA_ne : A ≠ 0
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA_ne)
    let a : ℝ := A ^ (1 / r)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hA_pos _
    have ha_rpow : a ^ r = A := by
      dsimp only [a]
      rw [← Real.rpow_mul hA_nonneg, one_div_mul_cancel hr0.ne', Real.rpow_one]
    have hD_eq : ∀ i : Fin N, D i = ψ (Z_data i) / a * δ := fun i ↦ by
      have hi := hmem_D i
      rw [targetDistSet_of_ne_zero hA_ne] at hi
      exact Set.mem_singleton_iff.1 hi
    let x : Fin N ⊕ Fin N → Z := Sum.elim z_tilde Z_data
    let w : Fin N ⊕ Fin N → ℝ := Sum.elim μ (fun _ ↦ 0)
    have hw : MeasureTheory.IsWeightVec w := by
      refine ⟨fun j ↦ ?_, ?_⟩
      · rcases j with i | i
        · exact hμ.nonneg i
        · exact le_rfl
      · rw [Fintype.sum_sum_type]
        simp [w, hμ.sum_eq_one]
    have hPx : MeasureTheory.finiteProbMeasure x w =
        MeasureTheory.finiteProbMeasure z_tilde μ := by
      rw [MeasureTheory.finiteProbMeasure_def, MeasureTheory.finiteProbMeasure_def,
        Fintype.sum_sum_type]
      simp [x, w]
    let P_ε : ProbabilityMeasure Z :=
      ⟨MeasureTheory.finiteProbMeasure x w,
        MeasureTheory.isProbabilityMeasure_finiteProbMeasure x hw⟩
    refine ⟨x, w, hw, mem_wassersteinBall_iff.2 ?_, ?_⟩
    · change wassersteinDiscrepancy d r (MeasureTheory.finiteProbMeasure x w) P_N ≤ ENNReal.ofReal δ
      rw [hPx]
      let π : Measure (Z × Z) :=
        ∑ i : Fin N, ENNReal.ofReal (μ i) • (Measure.dirac (z_tilde i)).prod
          (Measure.dirac (Z_data i))
      have hcoup : TauCeti.IsCoupling π (MeasureTheory.finiteProbMeasure z_tilde μ) P_N :=
        isCoupling_sum_dirac_prod_dirac z_tilde Z_data
      have hlint : ∫⁻ p, d p.1 p.2 ^ r ∂π = ENNReal.ofReal (δ ^ r) := by
        have hc : Measurable fun p : Z × Z ↦ d p.1 p.2 ^ r := hd.measurable.pow_const r
        have hstep : ∫⁻ p, d p.1 p.2 ^ r ∂π =
            ∑ i : Fin N, ENNReal.ofReal (μ i) * d (z_tilde i) (Z_data i) ^ r := by
          simp only [π, lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          rw [lintegral_prod _ hc.aemeasurable, lintegral_dirac' _ (by fun_prop)]
          exact lintegral_dirac' _ (hc.comp (measurable_const.prodMk measurable_id))
        rw [hstep]
        have hreal_sum : ∑ i : Fin N, μ i * D i ^ r = δ ^ r := by
          calc
            ∑ i : Fin N, μ i * D i ^ r
              = ∑ i : Fin N, μ i * ((δ / a) * ψ (Z_data i)) ^ r := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [hD_eq i]; ring_nf
            _ = (δ / a) ^ r * ∑ i : Fin N, μ i * ψ (Z_data i) ^ r := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Real.mul_rpow (div_nonneg hδ.le ha_pos.le) (hψ0 (Z_data i))]; ring
            _ = (δ ^ r / a ^ r) * A := by
                rw [Real.div_rpow hδ.le ha_pos.le, hA_eq]
            _ = (δ ^ r / A) * A := by rw [ha_rpow]
            _ = δ ^ r := div_mul_cancel₀ _ hA_ne
        calc
          ∑ i : Fin N, ENNReal.ofReal (μ i) * d (z_tilde i) (Z_data i) ^ r
            = ∑ i : Fin N, ENNReal.ofReal (μ i * D i ^ r) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hDi_nonneg : 0 ≤ D i := ENNReal.toReal_nonneg
              rw [hd_eq i, ENNReal.ofReal_rpow_of_nonneg hDi_nonneg hr0.le,
                ← ENNReal.ofReal_mul (hμ.nonneg i)]
          _ = ENNReal.ofReal (∑ i : Fin N, μ i * D i ^ r) :=
              (ENNReal.ofReal_sum_of_nonneg fun i _ ↦
                mul_nonneg (hμ.nonneg i) (Real.rpow_nonneg ENNReal.toReal_nonneg r)).symm
          _ = ENNReal.ofReal (δ ^ r) := by rw [hreal_sum]
      calc
        wassersteinDiscrepancy d r (MeasureTheory.finiteProbMeasure z_tilde μ) P_N
          ≤ (∫⁻ p, d p.1 p.2 ^ r ∂π) ^ (1 / r) :=
            wassersteinDiscrepancy_le_of_isCoupling hr.le hcoup
        _ = (ENNReal.ofReal (δ ^ r)) ^ (1 / r) := by rw [hlint]
        _ = ENNReal.ofReal ((δ ^ r) ^ (1 / r)) :=
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hδ.le r) (by positivity)
        _ = ENNReal.ofReal δ := by
            rw [← Real.rpow_mul hδ.le, mul_one_div_cancel hr0.ne', Real.rpow_one]
    · change (a + L * δ - ε) ^ r ≤
        ∫ z, ψ z ^ r ∂(MeasureTheory.finiteProbMeasure x w)
      rw [hPx, MeasureTheory.integral_finiteProbMeasure z_tilde hμ.nonneg]
      let c : ℝ := (a + L * δ - ε) / a
      have hc_nonneg : 0 ≤ c := by
        have hpos : 0 < a + L * δ - ε := by linarith
        exact div_nonneg hpos.le ha_pos.le
      have hpoint : ∀ i : Fin N, c * ψ (Z_data i) ≤ ψ (z_tilde i) := fun i ↦ by
        have hi := hslope i
        rw [show (d (z_tilde i) (Z_data i)).toReal = D i from rfl, hD_eq i] at hi
        have hmul : (L - ε / δ) * (ψ (Z_data i) / a * δ) = (L * δ - ε) / a * ψ (Z_data i) := by
          field_simp [hδ.ne', ha_pos.ne']
        have hc_eq : c = 1 + (L * δ - ε) / a := by
          dsimp only [c]; field_simp [ha_pos.ne']; ring
        rw [hc_eq, add_mul, one_mul, ← hmul]
        linarith
      calc
        (a + L * δ - ε) ^ r = (c * a) ^ r := by
          dsimp only [c]; rw [div_mul_cancel₀ _ ha_pos.ne']
        _ = c ^ r * a ^ r := Real.mul_rpow hc_nonneg ha_pos.le
        _ = c ^ r * ∑ i : Fin N, μ i * ψ (Z_data i) ^ r := by rw [ha_rpow, hA_eq]
        _ = ∑ i : Fin N, μ i * (c * ψ (Z_data i)) ^ r := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.mul_rpow hc_nonneg (hψ0 (Z_data i))]; ring
        _ ≤ ∑ i : Fin N, μ i * ψ (z_tilde i) ^ r := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (hμ.nonneg i)
            exact Real.rpow_le_rpow (mul_nonneg hc_nonneg (hψ0 (Z_data i))) (hpoint i) hr0.le
        _ = ∑ i : Fin N, μ i • ψ (z_tilde i) ^ r := by simp [smul_eq_mul]
  · have hA_zero : A = 0 := not_ne_iff.1 hA_ne
    have hψ_zero_of_ne : ∀ i : Fin N, μ i ≠ 0 → ψ (Z_data i) = 0 := by
      intro i hμi
      have hsum_zero : ∑ j : Fin N, μ j * ψ (Z_data j) ^ r = 0 := hA_eq ▸ hA_zero
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hμ.nonneg j) (Real.rpow_nonneg (hψ0 (Z_data j)) r)).1
        hsum_zero i (Finset.mem_univ i)
      rcases mul_eq_zero.1 hterm with h0 | hrpow0
      · exact absurd h0 hμi
      · exact (Real.rpow_eq_zero (hψ0 (Z_data i)) hr0.ne').1 hrpow0
    have hδ_le_D : ∀ i : Fin N, δ ≤ D i := fun i ↦ by
      have hi := hmem_D i
      rw [targetDistSet_of_eq_zero hA_zero] at hi
      exact Set.mem_Ici.1 hi
    have hD_pos : ∀ i : Fin N, 0 < D i := fun i ↦ hδ.trans_le (hδ_le_D i)
    let η : Fin N → ℝ := fun i ↦ δ ^ r / D i ^ r
    have hη : ∀ i : Fin N, η i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
      have hDr_pos : 0 < D i ^ r := Real.rpow_pos_of_pos (hD_pos i) r
      have hle : δ ^ r ≤ D i ^ r := Real.rpow_le_rpow hδ.le (hδ_le_D i) hr0.le
      exact ⟨div_nonneg (Real.rpow_nonneg hδ.le r) hDr_pos.le, div_le_one_of_le₀ hle hDr_pos.le⟩
    let P_i : Fin N → ProbabilityMeasure Z := fun i ↦
      convexCombProbMeasure (diracProb (z_tilde i)) (diracProb (Z_data i)) (hη i)
    let P_mix : ProbabilityMeasure Z := mixtureProbMeasure hμ P_i
    let x : Fin N ⊕ Fin N → Z := Sum.elim z_tilde Z_data
    let w : Fin N ⊕ Fin N → ℝ := Sum.elim (fun i ↦ μ i * η i) (fun i ↦ μ i * (1 - η i))
    have hw : MeasureTheory.IsWeightVec w := by
      refine ⟨fun j ↦ ?_, ?_⟩
      · rcases j with i | i
        · exact mul_nonneg (hμ.nonneg i) (hη i).1
        · exact mul_nonneg (hμ.nonneg i) (sub_nonneg.2 (hη i).2)
      · rw [Fintype.sum_sum_type]
        calc
          (∑ i : Fin N, μ i * η i) + ∑ i : Fin N, μ i * (1 - η i)
            = ∑ i : Fin N, (μ i * η i + μ i * (1 - η i)) := Finset.sum_add_distrib.symm
          _ = ∑ i : Fin N, μ i := Finset.sum_congr rfl fun i _ ↦ by ring
          _ = 1 := hμ.sum_eq_one
    have hPx : MeasureTheory.finiteProbMeasure x w = P_mix.toMeasure := by
      rw [toMeasure_mixtureProbMeasure, MeasureTheory.finiteProbMeasure_def, Fintype.sum_sum_type,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [P_i, x, w]
      rw [toMeasure_convexCombProbMeasure, smul_add, smul_smul, smul_smul,
        ← ENNReal.ofReal_mul (hμ.nonneg i), ← ENNReal.ofReal_mul (hμ.nonneg i)]
      rfl
    refine ⟨x, w, hw, mem_wassersteinBall_iff.2 ?_, ?_⟩
    · have hW : ∀ i : Fin N,
          wassersteinDiscrepancy d r (P_i i).toMeasure (Measure.dirac (Z_data i)) ≤
            ENNReal.ofReal δ := fun i ↦ by
        have hPi_eq : (P_i i).toMeasure =
            MeasureTheory.finiteProbMeasure ![z_tilde i, Z_data i] ![η i, 1 - η i] :=
          toMeasure_convexComb_dirac_eq_finiteProbMeasure (z_tilde i) (Z_data i) (hη i)
        rw [wassersteinDiscrepancy_dirac_right (P_i i).toMeasure (Z_data i) r hd.measurable,
          hPi_eq, MeasureTheory.lintegral_finiteProbMeasure]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, hd.self_eq_zero (Z_data i),
          ENNReal.zero_rpow_of_pos hr0, mul_zero, add_zero]
        have hDr_ne : D i ^ r ≠ 0 := (Real.rpow_pos_of_pos (hD_pos i) r).ne'
        rw [hd_eq i, ENNReal.ofReal_rpow_of_nonneg (hD_pos i).le hr0.le,
          ← ENNReal.ofReal_mul (hη i).1, div_mul_cancel₀ (δ ^ r) hDr_ne,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hδ.le r) (by positivity),
          ← Real.rpow_mul hδ.le, mul_one_div_cancel hr0.ne', Real.rpow_one]
      have hmem := sum_smul_mem_wassersteinBall_finiteProbMeasure Z_data hμ hd.measurable hr.le
        hδ.le P_i hW
      change wassersteinDiscrepancy d r (MeasureTheory.finiteProbMeasure x w) P_N ≤ ENNReal.ofReal δ
      rw [hPx]
      exact mem_wassersteinBall_iff.1 hmem
    · have hPi_int : ∀ i, Integrable (fun z ↦ ψ z ^ r) (P_i i).toMeasure := fun i ↦ by
        rw [toMeasure_convexComb_dirac_eq_finiteProbMeasure]
        exact MeasureTheory.integrable_finiteProbMeasure _ _ _
      change (A ^ (1 / r) + L * δ - ε) ^ r ≤
        ∫ z, ψ z ^ r ∂(MeasureTheory.finiteProbMeasure x w)
      rw [hPx, integral_mixtureProbMeasure hμ P_i hPi_int]
      have hAr0 : A ^ (1 / r) = 0 := by
        rw [hA_zero, Real.zero_rpow (one_div_pos.2 hr0).ne']
      rw [hAr0, zero_add]
      have hLε_nonneg : 0 ≤ L * δ - ε := by linarith
      have hterm_le : ∀ i : Fin N,
          μ i * (η i * ((L - ε / δ) * D i) ^ r) ≤
            μ i * ∫ z, ψ z ^ r ∂(P_i i).toMeasure := fun i ↦ by
        rw [toMeasure_convexComb_dirac_eq_finiteProbMeasure,
          MeasureTheory.integral_finiteProbMeasure ![z_tilde i, Z_data i]
            (fun j ↦ by fin_cases j <;> [exact (hη i).1; exact sub_nonneg.2 (hη i).2])
            (fun z ↦ ψ z ^ r)]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_eq_mul]
        by_cases hμi : μ i = 0
        · simp [hμi]
        · have hψZi : ψ (Z_data i) = 0 := hψ_zero_of_ne i hμi
          have hslope_i : (L - ε / δ) * D i ≤ ψ (z_tilde i) := by
            have hs := hslope i
            rwa [hψZi, sub_zero] at hs
          have hbase_nonneg : 0 ≤ (L - ε / δ) * D i := by
            have h1 : 0 ≤ L - ε / δ := sub_nonneg.2 hε_div_mem.2.le
            exact mul_nonneg h1 (hD_pos i).le
          have hrpow_le : ((L - ε / δ) * D i) ^ r ≤ ψ (z_tilde i) ^ r :=
            Real.rpow_le_rpow hbase_nonneg hslope_i hr0.le
          have htail : 0 ≤ (1 - η i) * ψ (Z_data i) ^ r :=
            mul_nonneg (sub_nonneg.2 (hη i).2) (Real.rpow_nonneg (hψ0 (Z_data i)) r)
          refine mul_le_mul_of_nonneg_left ?_ (hμ.nonneg i)
          linarith [mul_le_mul_of_nonneg_left hrpow_le (hη i).1]
      calc
        (L * δ - ε) ^ r = ∑ i : Fin N, μ i * (η i * ((L - ε / δ) * D i) ^ r) := by
          have hterm_eq : ∀ i : Fin N, η i * ((L - ε / δ) * D i) ^ r = (L * δ - ε) ^ r := by
            intro i
            have h1 : 0 ≤ L - ε / δ := sub_nonneg.2 hε_div_mem.2.le
            have hDr_ne : D i ^ r ≠ 0 := (Real.rpow_pos_of_pos (hD_pos i) r).ne'
            calc
              η i * ((L - ε / δ) * D i) ^ r
                = (δ ^ r / D i ^ r) * ((L - ε / δ) ^ r * D i ^ r) := by
                  rw [Real.mul_rpow h1 (hD_pos i).le]
              _ = δ ^ r * (L - ε / δ) ^ r := by
                  rw [mul_comm ((L - ε / δ) ^ r) (D i ^ r), ← mul_assoc, div_mul_cancel₀ _ hDr_ne]
              _ = (δ * (L - ε / δ)) ^ r := (Real.mul_rpow hδ.le h1).symm
              _ = (L * δ - ε) ^ r := by congr 1; field_simp [hδ.ne']
          simp_rw [hterm_eq]
          rw [← Finset.sum_mul, hμ.sum_eq_one, one_mul]
        _ ≤ ∑ i : Fin N, μ i * ∫ z, ψ z ^ r ∂(P_i i).toMeasure :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i

/-- **Approximate worst-case distribution (`r > 1`)**: under `IsApproxTightRpow` on
`Set.range Z_data` with `1 < r`, `0 < δ`, and `0 ≤ ψ`, for every `ε ∈ (0, min L (δ * L))`
there exists an explicit finitely supported `P_ε ∈ wassersteinBall d r P_N δ` with
`((∫ z, ψ z ^ r ∂P_N) ^ (1 / r) + L * δ - ε) ^ r ≤ ∫ z, ψ z ^ r ∂P_ε.toMeasure`. -/
theorem exists_mem_wassersteinBall_rpow_integral_ge {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r L δ : ℝ}
    (hr : 1 < r) (hδ : 0 < δ) {ψ : Z → ℝ} (hψ0 : ∀ z, 0 ≤ ψ z)
    (hB : IsApproxTightRpow (MeasureTheory.finiteProbMeasure Z_data μ) d (Set.range Z_data)
      r L δ ψ)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (min L (δ * L))) :
    ∃ P_ε ∈ wassersteinBall d r (MeasureTheory.finiteProbMeasure Z_data μ) δ,
      ((∫ z, ψ z ^ r ∂MeasureTheory.finiteProbMeasure Z_data μ) ^ (1 / r) + L * δ - ε) ^ r ≤
        ∫ z, ψ z ^ r ∂P_ε.toMeasure := by
  obtain ⟨x, w, hw, hmem, hint⟩ :=
    exists_finiteSupport_mem_wassersteinBall_rpow Z_data hμ hd hr hδ hψ0 hB hε
  exact ⟨_, hmem, hint⟩

/-- **Exact equivalence when `r > 1` (`ℝ` form)**: under weak Lipschitzness `(A1)` and
approximate slope attainment `(B)` on `Set.range Z_data` with `1 < r`, `0 < L`, `0 < δ`, and
`0 ≤ ψ`,
`wdroWorstCaseReal d r P_N δ (fun z ↦ ψ z ^ r) = ((∫ z, ψ z ^ r ∂P_N) ^ (1 / r) + L * δ) ^ r`.
-/
theorem wdroWorstCaseReal_rpow_eq_wdroRegBound {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r L δ : ℝ}
    (hr : 1 < r) (hL : 0 < L) (hδ : 0 < δ) {ψ : Z → ℝ} (hψ_meas : Measurable ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ)
    (hB : IsApproxTightRpow (MeasureTheory.finiteProbMeasure Z_data μ) d (Set.range Z_data)
      r L δ ψ) :
    wdroWorstCaseReal d r (MeasureTheory.finiteProbMeasure Z_data μ) δ (fun z ↦ ψ z ^ r) =
      ((∫ z, ψ z ^ r ∂MeasureTheory.finiteProbMeasure Z_data μ) ^ (1 / r) + L * δ) ^ r := by
  let P_N : Measure Z := MeasureTheory.finiteProbMeasure Z_data μ
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hupp : wdroWorstCaseReal d r P_N δ (fun z ↦ ψ z ^ r) ≤
      ((∫ z, ψ z ^ r ∂P_N) ^ (1 / r) + L * δ) ^ r := by
    simpa [wdroRegBound_def] using
      wdroWorstCaseReal_le_wdroRegBound Z_data hμ hd hr.le hδ.le hψ_meas (Or.inr hψ0) hLip
  obtain ⟨hbdd, _⟩ :=
    bddAbove_integral_rpow_wassersteinBall Z_data hμ hd hr.le hδ.le hψ_meas (Or.inr hψ0) hLip
  let m : ℝ := min L (δ * L)
  have hm_pos : 0 < m := lt_min hL (mul_pos hδ hL)
  have hstep : ∀ n : ℕ,
      ((∫ z, ψ z ^ r ∂P_N) ^ (1 / r) + L * δ - m / ((n : ℝ) + 2)) ^ r ≤
        wdroWorstCaseReal d r P_N δ (fun z ↦ ψ z ^ r) := fun n ↦ by
    have hεn : m / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) m := by
      refine ⟨by positivity, ?_⟩
      exact div_lt_self hm_pos (by linarith)
    obtain ⟨P_ε, hP_ε, hint⟩ :=
      exists_mem_wassersteinBall_rpow_integral_ge Z_data hμ hd hr hδ hψ0 hB hεn
    exact hint.trans (le_csSup hbdd ⟨P_ε, hP_ε, rfl⟩)
  let b : ℝ := (∫ z, ψ z ^ r ∂P_N) ^ (1 / r) + L * δ
  have hcont : Continuous fun t : ℝ ↦ (b - t) ^ r :=
    (Real.continuous_rpow_const hr0.le).comp (continuous_const.sub continuous_id)
  have htend_zero : Tendsto (fun n : ℕ ↦ m / ((n : ℝ) + 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto (fun n : ℕ ↦ (b - m / ((n : ℝ) + 2)) ^ r) atTop (nhds ((b - 0) ^ r)) :=
    (hcont.tendsto 0).comp htend_zero
  have hlow : ((∫ z, ψ z ^ r ∂P_N) ^ (1 / r) + L * δ) ^ r ≤
      wdroWorstCaseReal d r P_N δ (fun z ↦ ψ z ^ r) := by
    simpa [b] using le_of_tendsto' htend hstep
  exact le_antisymm hupp hlow

/-- **Exact equivalence when `r > 1` (`EReal` form)**: under weak Lipschitzness `(A1)` and
approximate slope attainment `(B)` on `Set.range Z_data` with `1 < r`, `0 < L`, `0 < δ`, and
`0 ≤ ψ`,
`wdroWorstCase d r P_N δ (fun z ↦ ψ z ^ r) = (wdroRegBound P_N r L δ (fun z ↦ ψ z ^ r) : EReal)`.
-/
theorem wdroWorstCase_rpow_eq_wdroRegBound {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r L δ : ℝ}
    (hr : 1 < r) (hL : 0 < L) (hδ : 0 < δ) {ψ : Z → ℝ} (hψ_meas : Measurable ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ)
    (hB : IsApproxTightRpow (MeasureTheory.finiteProbMeasure Z_data μ) d (Set.range Z_data)
      r L δ ψ) :
    wdroWorstCase d r (MeasureTheory.finiteProbMeasure Z_data μ) δ (fun z ↦ ψ z ^ r) =
      (wdroRegBound (MeasureTheory.finiteProbMeasure Z_data μ) r L δ
        (fun z ↦ ψ z ^ r) : EReal) := by
  rw [wdroWorstCase_eq_coe_wdroWorstCaseReal Z_data hμ hd hr.le hδ.le hψ_meas (Or.inr hψ0) hLip,
    wdroWorstCaseReal_rpow_eq_wdroRegBound Z_data hμ hd hr hL hδ hψ_meas hψ0 hLip hB,
    wdroRegBound_def]

/-- Radius continuity of `δ ↦ wdroWorstCaseReal d r P_N δ (fun z ↦ ψ z ^ r)` on `[0, ∞)` when
`IsApproxTightRpow` holds at every positive radius `δ > 0`. -/
theorem continuousOn_wdroWorstCaseReal_rpow_of_isApproxTightRpow {Z : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] {N : ℕ} (Z_data : Fin N → Z) {μ : Fin N → ℝ}
    (hμ : MeasureTheory.IsWeightVec μ) {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r L : ℝ}
    (hr : 1 < r) (hL : 0 < L) {ψ : Z → ℝ} (hψ_meas : Measurable ψ) (hψ0 : ∀ z, 0 ≤ ψ z)
    (hLip : IsWeakLipschitzAt d (Set.range Z_data) L ψ)
    (hB : ∀ δ : ℝ, 0 < δ →
      IsApproxTightRpow (MeasureTheory.finiteProbMeasure Z_data μ) d (Set.range Z_data)
        r L δ ψ) :
    ContinuousOn
      (fun δ : ℝ ↦
        wdroWorstCaseReal d r (MeasureTheory.finiteProbMeasure Z_data μ) δ (fun z ↦ ψ z ^ r))
      (Set.Ici 0) :=
  continuousOn_wdroWorstCaseReal_of_eq_wdroRegBound Z_data hμ hd hr.le hψ_meas (Or.inr hψ0) hLip
    fun δ hδ ↦ by
      simpa [wdroRegBound_def] using
        wdroWorstCaseReal_rpow_eq_wdroRegBound Z_data hμ hd hr hL hδ hψ_meas hψ0 hLip (hB δ hδ)

end EquivalenceRpow

end Papers.arxiv_2402_03942
