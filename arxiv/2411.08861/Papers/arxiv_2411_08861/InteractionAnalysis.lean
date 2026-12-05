module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Drago Plecko, "Interaction Testing in
   Variation Analysis", arXiv:2411.08861 (v1), https://arxiv.org/abs/2411.08861. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2411_08861.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
/-!
# Interaction Analysis, Admissibility, and Parsimonious TV Decompositions

Formalizes Section 1 (Example 1 `\label{ex:intro-decompositions}`,
Eqs. `\label{eq:pearl-mediation-formula}`--`\label{eq:intro-TE-SE}`), Section 3 (Example 2
`\label{ex:str-ia-crit}`, Remark 1 `\label{rem:binary-y}`, Eq. `\label{eq:x-de-ie-sbe}`, Table 1
`\label{tab:ia-testing-summary}`, Proposition 2 `\label{prop:str-admissibility}`, Theorem 1
`\label{thm:1st-tv-decomp}`, Definition 11 `\label{def:ia-test}`, Algorithm 1
`\label{algo:ia-testing}`), and Appendices A & C from Drago Plečko, *Interaction Testing in
Variation Analysis* (`arXiv:2411.08861v1`), under standard Lean axioms.

## Main declarations

* `IsAdmissibleContrast`, `InteractionTest`, `TVDecompTerms`: admissibility and TV output tuple.
* `ConfoundedSCM`: `tv_eq_xTE_add_xSE_add_xTESE`, `xTESE_eq_sum_unitPosterior`,
  `xTESE_eq_neg_xSE_sub_xSE`, `NoFXZInteractionProb`, `StrTESEZeroProb`,
  `xTESE_eq_zero_of_strTESEZero`, `xTESE_eq_zero_of_strTESEZeroProb`, `isAdmissibleContrast_xTESE`.
* `StandardFairnessModel`: `te_eq_nde_sub_nie`, `te_eq_nde_add_pie_add_deieMarginal`,
  `tv_eq_ett_sub_xSEReverse`, `tv_eq_ett_add_xSE_add_xTESE`, `outcomeProb`, `StrTESEZeroProb`,
  `StrDEIEZeroProb`, `xDEIE_eq_sum_unitPosterior`, `xTESE_eq_sum_unitPosterior`,
  `xDEIE_eq_neg_xDE_sub_xDE`, `xDEIE_eq_neg_xIE_sub_xIE`, `xTESE_eq_xTE_sub_xTE`,
  `xTESE_eq_neg_xSE_sub_xSE`, `IsMarkovian.toConfoundedSCM`, `xTESE_eq_zero_of_strTESEZero`,
  `xTESE_eq_zero_of_strTESEZeroProb`, `xDEIE_eq_zero_of_strDEIEZero`,
  `xDEIE_eq_zero_of_strDEIEZeroProb`, `tv_eq_xDE_add_xIE_add_xDEIE_add_xSE_add_xTESE`,
  `parsimoniousTVDecomp_sum_eq_tv`, `parsimoniousTVDecomp_sum_eq_tv_of_nullHyp`, `rem1BinarySFM`.
-/
@[expose] public section
namespace Papers.arxiv_2411_08861
open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Finite Uniform Product Measures, Independence Helpers, and Testing Structures -/
/-- Numerical `{0, 1}` encoding of a binary `Bool` variable in `ℝ`. -/
def boolIndicator (b : Bool) : ℝ := if b then 1 else 0
theorem boolIndicator_def (b : Bool) : boolIndicator b = if b then 1 else 0 := rfl
@[simp] theorem boolIndicator_false : boolIndicator false = 0 := rfl
@[simp] theorem boolIndicator_true : boolIndicator true = 1 := rfl
/-- Uniform probability measure `(card α)⁻¹ • ∑ a, dirac a` on a finite type `α`. -/
noncomputable def finiteUniformMeasure (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  (Fintype.card α : ℝ≥0∞)⁻¹ • ∑ a : α, Measure.dirac a
theorem finiteUniformMeasure_def (α : Type*) [Fintype α] [MeasurableSpace α] :
    finiteUniformMeasure α = (Fintype.card α : ℝ≥0∞)⁻¹ • ∑ a : α, Measure.dirac a := rfl
theorem finiteUniformMeasure_apply {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Set α) [DecidablePred (· ∈ s)] :
    finiteUniformMeasure α s = (Fintype.card α : ℝ≥0∞)⁻¹ * ∑ a : α, if a ∈ s then 1 else 0 := by
  simp only [finiteUniformMeasure, smul_apply, sum_apply, smul_eq_mul]; congr 1
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Measure.dirac_apply' a MeasurableSet.of_discrete]; by_cases ha : a ∈ s <;> simp [ha]
theorem finiteUniformMeasure_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (x : α) :
    finiteUniformMeasure α {x} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical rw [finiteUniformMeasure_apply]; simp
/-- `finiteUniformMeasure α` is a probability measure on any nonempty finite discrete space. -/
instance instIsProbabilityMeasureFiniteUniformMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (finiteUniformMeasure α) where
  measure_univ := by
    rw [finiteUniformMeasure_apply]; simp only [Set.mem_univ, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
theorem condExpEvent_prod_finiteUniform {α β : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype β] [Nonempty β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (Y : α × β → ℝ) (P : α × β → Prop) [DecidablePred P] :
    condExpEvent ((finiteUniformMeasure α).prod (finiteUniformMeasure β)) Y {ω | P ω} =
      (∑ a : α, ∑ b : β, if P (a, b) then (1 : ℝ) else 0)⁻¹ *
        ∑ a : α, ∑ b : β, if P (a, b) then Y (a, b) else 0 := by
  let μ := (finiteUniformMeasure α).prod (finiteUniformMeasure β)
  let c : ℝ := ((Fintype.card α : ℝ) * Fintype.card β)⁻¹
  have hsing : ∀ ω : α × β, μ.real {ω} = c := fun ⟨a, b⟩ ↦ by
    rw [measureReal_def, show ({(a, b)} : Set (α × β)) = {a} ×ˢ {b} by ext p; simp [Prod.ext_iff],
      Measure.prod_prod, finiteUniformMeasure_singleton, finiteUniformMeasure_singleton,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ← mul_inv]
  have hint (f : α × β → ℝ) : (∫ ω in {ω | P ω}, f ω ∂μ) =
      c * ∑ a : α, ∑ b : β, if P (a, b) then f (a, b) else 0 := by
    rw [← integral_indicator MeasurableSet.of_discrete, integral_fintype Integrable.of_finite]
    simp only [hsing, smul_eq_mul, ← Finset.mul_sum, Fintype.sum_prod_type]; congr 1
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      by_cases hP : P (a, b) <;> simp [hP]
  have h1 := hint fun _ ↦ (1 : ℝ); rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  have hc : c ≠ 0 := inv_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  rw [condExpEvent_eq_setAverage _ _ MeasurableSet.of_discrete, setAverage_eq, smul_eq_mul, h1,
    hint Y, mul_inv, mul_assoc, mul_left_comm _ c, inv_mul_cancel_left₀ hc]
theorem iIndep_of_forall_univ {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    {m : ι → MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : ∀ g : ι → Set Ω, (∀ i, MeasurableSet[m i] (g i)) → μ (⋂ i, g i) = ∏ i, μ (g i)) :
    iIndep m μ := by
  classical rw [iIndep_iff]; intro s f hf; let g i := if i ∈ s then f i else Set.univ
  have hg (i) : MeasurableSet[m i] (g i) := by by_cases hi : i ∈ s <;> simp [g, hi, hf i]
  have hinter : (⋂ i ∈ s, f i) = ⋂ i, g i := Set.ext fun x ↦ by
    simp only [Set.mem_iInter, g]; exact ⟨fun hx i ↦ by split_ifs with hi <;> [exact hx i hi;
      trivial], fun hx i hi ↦ by simpa [hi] using hx i⟩
  have hprod : (∏ i ∈ s, μ (f i)) = ∏ i, μ (g i) := (Finset.prod_congr rfl fun i hi ↦ by
    simp [g, hi]).trans (Finset.prod_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [g, hi])
  rw [hinter, hprod, h g hg]
theorem comap_congr {Ω α : Type*} [MeasurableSpace α] {u₁ u₂ : Ω → α} (hu : u₁ = u₂)
    {s : Set Ω} (hs : MeasurableSet[MeasurableSpace.comap u₁ inferInstance] s) :
    MeasurableSet[MeasurableSpace.comap u₂ inferInstance] s := hu ▸ hs
theorem measurableSet_comap_const_unit {Ω : Type*} {s : Set Ω}
    (hs : MeasurableSet[MeasurableSpace.comap (fun _ : Ω ↦ ()) inferInstance] s) :
    s = ∅ ∨ s = Set.univ := by
  rcases hs with ⟨t, _, rfl⟩
  by_cases h : () ∈ t <;> [exact Or.inr (by ext _; simp [h]); exact Or.inl (by ext _; simp [h])]
private theorem integrable_integral_of_indep {Ω α β : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hind : Indep m₁ m₂ μ)
    {A : Ω → α} (hA : Measurable[m₁] A) {B : Ω → β} (hB : Measurable[m₂] B) {F : α → β → ℝ}
    (hF : Measurable (Function.uncurry F)) (hInt : Integrable (fun ω ↦ F (A ω) (B ω)) μ) :
    Integrable (fun ω ↦ ∫ ω', F (A ω) (B ω') ∂μ) μ := by
  have hA_m := hA.mono hm₁ le_rfl; have hB_m := hB.mono hm₂ le_rfl
  have hIndAB : IndepFun A B μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left
      (indep_of_indep_of_le_right hind (@Measurable.comap_le Ω β m₂ _ B hB))
      (@Measurable.comap_le Ω α m₁ _ A hA)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hA_m.aemeasurable hB_m.aemeasurable).mp hIndAB
  have hInt_prod : Integrable (Function.uncurry F) ((Measure.map A μ).prod (Measure.map B μ)) :=
    hmap ▸ (integrable_map_measure hF.aestronglyMeasurable (hA_m.prodMk hB_m).aemeasurable).mpr hInt
  have hEq : (fun a ↦ ∫ ω', F a (B ω') ∂μ) = fun a ↦ ∫ b, F a b ∂Measure.map B μ := funext fun a ↦
    (integral_map hB_m.aemeasurable
      (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).symm
  have hInt_left : Integrable (fun a ↦ ∫ ω', F a (B ω') ∂μ) (Measure.map A μ) :=
    hEq.symm ▸ hInt_prod.integral_prod_left
  exact (integrable_map_measure hInt_left.aestronglyMeasurable hA_m.aemeasurable).mp hInt_left
private theorem indep_prod_fst_snd {α β : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype β] [Nonempty β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {s₁ s₂ : Set (α × β)}
    (h₁ : MeasurableSet[MeasurableSpace.comap Prod.fst inferInstance] s₁)
    (h₂ : MeasurableSet[MeasurableSpace.comap Prod.snd inferInstance] s₂) :
    ((finiteUniformMeasure α).prod (finiteUniformMeasure β)) (s₁ ∩ s₂) =
      ((finiteUniformMeasure α).prod (finiteUniformMeasure β)) s₁ *
        ((finiteUniformMeasure α).prod (finiteUniformMeasure β)) s₂ := by
  rcases h₁ with ⟨A, _, rfl⟩; rcases h₂ with ⟨B, _, rfl⟩
  have hA : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set β) := by ext; simp
  have hB : Prod.snd ⁻¹' B = (Set.univ : Set α) ×ˢ B := by ext; simp
  have hAB : Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B = A ×ˢ B := by ext; simp
  rw [hAB, hA, hB, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]; simp
private theorem isMarkovian_confounded_prod {α β : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype β] [Nonempty β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (M : ConfoundedSCM (α × β) Bool Bool α β Unit)
    (huZ : M.uZ = Prod.fst) (huX : M.uX = Prod.snd) (huY : M.uY = fun _ ↦ ()) :
    M.IsMarkovian ((finiteUniformMeasure α).prod (finiteUniformMeasure β)) := by
  refine ⟨measurable_of_finite _, measurable_of_finite _, measurable_of_finite _,
    measurable_of_finite _, measurable_of_finite _, measurable_of_finite _,
    iIndep_of_forall_univ fun g hg ↦ ?_⟩
  rw [show (⋂ i : Fin 3, g i) = (g 0 ∩ g 1) ∩ g 2 by
    ext; simp only [Set.mem_iInter, Fin.forall_fin_succ, IsEmpty.forall_iff, Set.mem_inter_iff]
    tauto, Fin.prod_univ_three]
  rcases measurableSet_comap_const_unit (comap_congr huY (hg 2)) with h2 | h2
  · simp [h2]
  · simpa [h2] using indep_prod_fst_snd (comap_congr huZ (hg 0)) (comap_congr huX (hg 1))
private theorem isMarkovian_sfm_prod {α β : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype β] [Nonempty β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (M : StandardFairnessModel (α × β) Unit Bool Bool Unit α β Unit)
    (huZ : M.uZ = fun _ ↦ ()) (huX : M.uX = Prod.fst) (huW : M.uW = Prod.snd)
    (huY : M.uY = fun _ ↦ ()) :
    M.IsMarkovian ((finiteUniformMeasure α).prod (finiteUniformMeasure β)) := by
  refine ⟨measurable_of_finite _, measurable_of_finite _, measurable_of_finite _,
    measurable_of_finite _, measurable_of_finite _, measurable_of_finite _,
    measurable_of_finite _, measurable_of_finite _, iIndep_of_forall_univ fun g hg ↦ ?_⟩
  rw [show (⋂ i : Fin 4, g i) = g 0 ∩ (g 1 ∩ g 2) ∩ g 3 by
    ext; simp only [Set.mem_iInter, Fin.forall_fin_succ, IsEmpty.forall_iff, Set.mem_inter_iff]
    tauto, Fin.prod_univ_four]
  rcases measurableSet_comap_const_unit (comap_congr huZ (hg 0)) with h0 | h0
  · simp [h0]
  · rcases measurableSet_comap_const_unit (comap_congr huY (hg 3)) with h3 | h3
    · simp [h3]
    · simpa [h0, h3] using indep_prod_fst_snd (comap_congr huX (hg 1)) (comap_congr huW (hg 2))
private theorem sum_fin10 (f : Fin 10 → ℝ) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; abel
/-- Contrast value `contrastVal` is admissible for `StrZero` if `StrZero → contrastVal = 0`. -/
def IsAdmissibleContrast (StrZero : Prop) (contrastVal : ℝ) : Prop := StrZero → contrastVal = 0
theorem isAdmissibleContrast_def (StrZero : Prop) (contrastVal : ℝ) :
    IsAdmissibleContrast StrZero contrastVal = (StrZero → contrastVal = 0) := rfl
@[simp] theorem isAdmissibleContrast_iff (StrZero : Prop) (contrastVal : ℝ) :
    IsAdmissibleContrast StrZero contrastVal ↔ (StrZero → contrastVal = 0) := Iff.rfl
/-- Interaction test for `StrZero`, pairing an admissible contrast with rejection flag `reject`. -/
@[ext] structure InteractionTest (StrZero : Prop) where
  /-- Evaluated interaction contrast $\mathcal{C}(\mathcal{D})$. -/
  contrastVal : ℝ
  /-- Proof that `contrastVal` is admissible for `StrZero`. -/
  admissible : IsAdmissibleContrast StrZero contrastVal
  /-- Hypothesis-test decision (`true` rejects $H_0$, `false` retains $H_0$). -/
  reject : Bool
namespace InteractionTest
/-- Null hypothesis $H_0 : \mathcal{C}(\mathcal{D}) = 0$ tested by `T`. -/
def nullHyp {StrZero : Prop} (T : InteractionTest StrZero) : Prop := T.contrastVal = 0
theorem nullHyp_def {StrZero : Prop} (T : InteractionTest StrZero) :
    T.nullHyp = (T.contrastVal = 0) := rfl
@[simp] theorem nullHyp_iff {StrZero : Prop} (T : InteractionTest StrZero) :
    T.nullHyp ↔ T.contrastVal = 0 := Iff.rfl
theorem nullHyp_of_strZero {StrZero : Prop} (T : InteractionTest StrZero) (h : StrZero) :
    T.nullHyp := T.admissible h
end InteractionTest
/-- Five-component additive representation `(de, ie, deie, se, tese)` of total variation. -/
@[ext] structure TVDecompTerms where
  /-- Direct effect component $x\text{-DE}_{x_0, x_1}(y \mid x_0)$. -/
  de : ℝ
  /-- Indirect effect component $x\text{-IE}_{x_0, x_1}(y \mid x_0)$. -/
  ie : ℝ
  /-- Direct-indirect interaction component ($x\text{-DE-IE}_{x_0, x_1}(y \mid x_0)$ or `0`). -/
  deie : ℝ
  /-- Spurious effect component $x\text{-SE}_{x_0, x_1}(y)$. -/
  se : ℝ
  /-- Total-spurious interaction component ($x\text{-TE-SE}_{x_0, x_1}(y)$ or `0`). -/
  tese : ℝ
/-- Total sum `de + ie + deie + se + tese` of a `TVDecompTerms` tuple. -/
def TVDecompTerms.sum (d : TVDecompTerms) : ℝ := d.de + d.ie + d.deie + d.se + d.tese
theorem TVDecompTerms.sum_def (d : TVDecompTerms) :
    d.sum = d.de + d.ie + d.deie + d.se + d.tese := rfl
@[simp] theorem TVDecompTerms.sum_mk (de ie deie se tese : ℝ) :
    (TVDecompTerms.mk de ie deie se tese).sum = de + ie + deie + se + tese := rfl
/-! ### ConfoundedSCM Decompositions, Symmetries, and Proposition 2 (TE-SE) -/
namespace ConfoundedSCM
variable {Ω ZVal XVal UZ UX UY : Type*} (M : ConfoundedSCM Ω ZVal XVal UZ UX UY)
section Measurable
variable [MeasurableSpace Ω]
theorem xTESE_eq_xTE_sub_xTE (μ : Measure Ω) (x0 x1 : XVal) :
    M.xTESE μ x0 x1 = M.xTE μ x0 x1 x1 - M.xTE μ x0 x1 x0 := rfl
/-- Absence of `(X, Z)` interaction in $p_y(x, z) := \mathbb{E}_\mu[f_Y(x, z, U_Y)]$. -/
def NoFXZInteractionProb (μ : Measure Ω) : Prop :=
  ∃ (p1 : XVal → ℝ) (p2 : ZVal → ℝ), ∀ x z, M.outcomeRisk μ x z = p1 x + p2 z
theorem noFXZInteractionProb_def (μ : Measure Ω) : M.NoFXZInteractionProb μ =
    (∃ (p1 : XVal → ℝ) (p2 : ZVal → ℝ), ∀ x z, M.outcomeRisk μ x z = p1 x + p2 z) := rfl
/-- Probability-scale `Str-TE-SE = 0` criterion replacing $f_y$ with $p_y$. -/
def StrTESEZeroProb (μ : Measure Ω) : Prop := M.NoFXZInteractionProb μ ∨ M.FXIndepZ
theorem strTESEZeroProb_def (μ : Measure Ω) :
    M.StrTESEZeroProb μ = (M.NoFXZInteractionProb μ ∨ M.FXIndepZ) := rfl
private noncomputable def probSCM (μ : Measure Ω) : ConfoundedSCM Ω ZVal XVal UZ UX UY :=
  { M with fY := fun x z _ ↦ M.outcomeRisk μ x z }
@[simp] theorem condExpEvent_obsY_eventX (μ : Measure Ω) (x : XVal) :
    condExpEvent μ M.obsY (M.eventX x) = condExpEvent μ (M.poY x) (M.eventX x) :=
  condExpEvent_congr fun ω hω ↦ by rw [mem_eventX] at hω; rw [← M.poY_obs ω, hω]
/-- Three-way total variation decomposition on a `ConfoundedSCM`: `tv = xTE + xSE + xTESE`. -/
theorem tv_eq_xTE_add_xSE_add_xTESE (μ : Measure Ω) (x0 x1 : XVal) :
    M.tv μ x0 x1 = M.xTE μ x0 x1 x0 + M.xSE μ x0 x1 + M.xTESE μ x0 x1 := by
  rw [tv_def, condExpEvent_obsY_eventX, condExpEvent_obsY_eventX, xTE_def, xSE_def, xTESE_def]; ring
/-- Structural basis expansion of `xTESE` on a finite discrete sample space (`ConfoundedSCM`). -/
theorem xTESE_eq_sum_unitPosterior [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (x0 x1 : XVal) : M.xTESE μ x0 x1 = ∑ u : Ω, (M.poY x1 u - M.poY x0 u) *
      (unitPosterior μ (M.eventX x1) u - unitPosterior μ (M.eventX x0) u) :=
  SecondOrderSpuriousContrast.eval_eq_sum_unitPosterior μ
    ⟨M.poY x0, M.poY x1, M.eventX x0, M.eventX x1⟩
/-- Spurious-effect symmetry identity `xTESE = -xSE μ x1 x0 - xSE μ x0 x1` (`ConfoundedSCM`). -/
theorem xTESE_eq_neg_xSE_sub_xSE (μ : Measure Ω) (x0 x1 : XVal) :
    M.xTESE μ x0 x1 = -M.xSE μ x1 x0 - M.xSE μ x0 x1 := by rw [xTESE_def, xSE_def, xSE_def]; ring
section Markovian
variable {M : ConfoundedSCM Ω ZVal XVal UZ UX UY} [MeasurableSpace ZVal] [MeasurableSpace XVal]
  [MeasurableSpace UZ] [MeasurableSpace UX] [MeasurableSpace UY] {μ : Measure Ω}
/-- Under Markovianity and integrable potential outcomes, `StrTESEZero` implies `xTESE = 0`. -/
theorem xTESE_eq_zero_of_strTESEZero [MeasurableSingletonClass XVal] [IsProbabilityMeasure μ]
    {x0 x1 : XVal} (hM : M.IsMarkovian μ) (hx0 : μ (M.eventX x0) ≠ 0)
    (hx1 : μ (M.eventX x1) ≠ 0) (hint0 : Integrable (M.poY x0) μ)
    (hint1 : Integrable (M.poY x1) μ) (hStr : M.StrTESEZero) : M.xTESE μ x0 x1 = 0 := by
  obtain ⟨ω₀, _⟩ : (M.eventX x0).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun h ↦ hx0 (by simp [h])
  let z₀ : ZVal := M.obsZ ω₀
  have hInd {S₁ S₂ : Set (Fin 3)} (hd : ∀ i, ¬(i ∈ S₁ ∧ i ∈ S₂))
      (hX : Measurable[⨆ i ∈ S₁, M.exogMeasurableSpace i] M.obsX) {g : Ω → ℝ}
      (hg : Measurable[⨆ i ∈ S₂, M.exogMeasurableSpace i] g) {x : XVal}
      (hx : μ (M.eventX x) ≠ 0) : condExpEvent μ g (M.eventX x) = ∫ ω, g ω ∂μ :=
    condExpEvent_eq_integral_of_indep (hM.biSup_le S₁) (hM.biSup_le S₂)
      (hM.indep_biSup_disjoint (Set.disjoint_iff.mpr fun i h ↦ hd i h)) (by
        let : MeasurableSpace Ω := ⨆ i ∈ S₁, M.exogMeasurableSpace i
        exact hX (measurableSet_singleton x)) hx hg
  rcases hStr with ⟨f1, f2, hf⟩ | ⟨gX, hgX⟩
  · let g : Ω → ℝ := fun ω ↦ M.fY x1 z₀ (M.uY ω) - M.fY x0 z₀ (M.uY ω)
    have hg_meas : Measurable[⨆ i ∈ ({2} : Set (Fin 3)), M.exogMeasurableSpace i] g := by
      have hfY := hM.measurable_fY; have huY := hM.measurable_uY_biSup (S := {2}) (by simp)
      let : MeasurableSpace Ω := ⨆ i ∈ ({2} : Set (Fin 3)), M.exogMeasurableSpace i
      exact (hfY.comp (measurable_const.prodMk (measurable_const.prodMk huY))).sub
        (hfY.comp (measurable_const.prodMk (measurable_const.prodMk huY)))
    have hX_meas := hM.measurable_obsX_biSup (S := {0, 1}) (by simp) (by simp)
    have hcond {x : XVal} (hx : μ (M.eventX x) ≠ 0) :
        condExpEvent μ (M.poY x1) (M.eventX x) - condExpEvent μ (M.poY x0) (M.eventX x) =
          ∫ ω, g ω ∂μ := by
      have hEx : MeasurableSet (M.eventX x) := hM.measurable_obsX (measurableSet_singleton x)
      rw [← condExpEvent_sub_of_integrableOn hEx hint1.integrableOn hint0.integrableOn,
        show (fun ω ↦ M.poY x1 ω - M.poY x0 ω) = g by
          ext ω; rw [poY_apply, poY_apply, hf, hf]; dsimp only [g]; rw [hf, hf]; ring]
      exact hInd (fun i ⟨a, b⟩ ↦ by fin_cases i <;> simp at a b) hX_meas hg_meas hx
    rw [xTESE_def, hcond hx1, hcond hx0, sub_self]
  · have hX_meas : Measurable[⨆ i ∈ ({1} : Set (Fin 3)), M.exogMeasurableSpace i] M.obsX := by
      rw [show M.obsX = fun ω ↦ M.fX z₀ (M.uX ω) from funext fun ω ↦ by
        rw [obsX_apply, hgX (M.obsZ ω) (M.uX ω), hgX z₀ (M.uX ω)]]
      have hfX := hM.measurable_fX; have huX := hM.measurable_uX_biSup (S := {1}) (by simp)
      let : MeasurableSpace Ω := ⨆ i ∈ ({1} : Set (Fin 3)), M.exogMeasurableSpace i
      exact hfX.comp (measurable_const.prodMk huX)
    have hY_meas (x : XVal) :
        Measurable[⨆ i ∈ ({0, 2} : Set (Fin 3)), M.exogMeasurableSpace i] (M.poY x) := by
      have hfY := hM.measurable_fY; have hZ := hM.measurable_obsZ_biSup (S := {0, 2}) (by simp)
      have huY := hM.measurable_uY_biSup (S := {0, 2}) (by simp)
      let : MeasurableSpace Ω := ⨆ i ∈ ({0, 2} : Set (Fin 3)), M.exogMeasurableSpace i
      exact hfY.comp (measurable_const.prodMk (hZ.prodMk huY))
    have hd : ∀ i : Fin 3, ¬(i ∈ ({1} : Set (Fin 3)) ∧ i ∈ ({0, 2} : Set (Fin 3))) :=
      fun i ⟨a, b⟩ ↦ by fin_cases i <;> simp at a b
    rw [xTESE_def, hInd hd hX_meas (hY_meas x1) hx1, hInd hd hX_meas (hY_meas x0) hx1,
      hInd hd hX_meas (hY_meas x1) hx0, hInd hd hX_meas (hY_meas x0) hx0, sub_self]
/-- `xTESE` is an admissible interaction contrast for `StrTESEZero` on a `ConfoundedSCM`. -/
theorem isAdmissibleContrast_xTESE [MeasurableSingletonClass XVal] [IsProbabilityMeasure μ]
    {x0 x1 : XVal} (hM : M.IsMarkovian μ) (hx0 : μ (M.eventX x0) ≠ 0)
    (hx1 : μ (M.eventX x1) ≠ 0) (hint0 : Integrable (M.poY x0) μ)
    (hint1 : Integrable (M.poY x1) μ) : IsAdmissibleContrast M.StrTESEZero (M.xTESE μ x0 x1) :=
  M.xTESE_eq_zero_of_strTESEZero hM hx0 hx1 hint0 hint1
private theorem IsMarkovian.integrable_poRisk (hM : M.IsMarkovian μ) {x : XVal}
    (hInt : Integrable (M.poY x) μ) : Integrable (M.poRisk μ x) μ := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  exact integrable_integral_of_indep (hM.biSup_le {0}) (hM.biSup_le {2})
    (hM.indep_biSup_disjoint (by rw [Set.disjoint_left]; rintro i hi hT; simp at hi hT; omega))
    (hM.measurable_obsZ_biSup (by simp)) (hM.measurable_uY_biSup (by simp))
    (hM.measurable_fY.comp (measurable_const.prodMk measurable_id)) hInt
/-- Probability-scale admissibility: under `IsMarkovian`, `StrTESEZeroProb μ` gives `xTESE = 0`. -/
theorem xTESE_eq_zero_of_strTESEZeroProb [MeasurableSingletonClass XVal] (hM : M.IsMarkovian μ)
    {x0 x1 : XVal} (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    (hi0 : Integrable (M.poY x0) μ) (hi1 : Integrable (M.poY x1) μ)
    (hStr : M.StrTESEZeroProb μ) : M.xTESE μ x0 x1 = 0 := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  have hMeas : Measurable (fun q : XVal × ZVal ↦ M.outcomeRisk μ q.1 q.2) :=
    (hM.measurable_fY.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk (hM.measurable_uY.comp measurable_snd)))
        ).stronglyMeasurable.integral_prod_right'.measurable
  have hMp : (M.probSCM μ).IsMarkovian μ :=
    ⟨hM.measurable_uZ, hM.measurable_uX, hM.measurable_uY, hM.measurable_fZ, hM.measurable_fX,
      hMeas.comp (measurable_fst.prodMk measurable_snd.fst), hM.indep_exog⟩
  have hX := hM.measurable_obsX_biSup (S := {0, 1}) (by simp) (by simp)
  have hEx (x) : MeasurableSet[⨆ i ∈ ({0, 1} : Set (Fin 3)), M.exogMeasurableSpace i]
      (M.eventX x) := by
    let : MeasurableSpace Ω := ⨆ i ∈ ({0, 1} : Set (Fin 3)), M.exogMeasurableSpace i
    exact hX (measurableSet_singleton x)
  rw [show M.xTESE μ x0 x1 = (M.probSCM μ).xTESE μ x0 x1 by
    rw [xTESE_def, (M.probSCM μ).xTESE_def,
      hM.condExpEvent_poY_eq_condExpEvent_poRisk (hEx x1) hi1,
      hM.condExpEvent_poY_eq_condExpEvent_poRisk (hEx x1) hi0,
      hM.condExpEvent_poY_eq_condExpEvent_poRisk (hEx x0) hi1,
      hM.condExpEvent_poY_eq_condExpEvent_poRisk (hEx x0) hi0]; rfl]
  exact (M.probSCM μ).xTESE_eq_zero_of_strTESEZero hMp hx0 hx1
    (hM.integrable_poRisk hi0) (hM.integrable_poRisk hi1) (hStr.elim
      (fun ⟨p1, p2, hp⟩ ↦ Or.inl ⟨fun x _ ↦ p1 x, fun z _ ↦ p2 z, fun x z _ ↦ hp x z⟩) Or.inr)
end Markovian
end Measurable
end ConfoundedSCM
/-! ### StandardFairnessModel: Decompositions, Symmetries, Prop. 2, Theorem 1, and Algorithm 1 -/
namespace StandardFairnessModel
variable {Ω ZVal XVal WVal UZ UX UW UY : Type*}
  (M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY)
private theorem poYNested_crossDiff_eq_zero_of_noFXW {x0 x1 : XVal} (h : M.NoFXWInteraction) :
    (fun ω ↦ (M.poY x1 ω - M.poYNested x0 x1 ω) - (M.poYNested x1 x0 ω - M.poY x0 ω)) =
      fun _ ↦ 0 := by
  rcases h with ⟨f1, f2, hf⟩; ext ω; rw [← M.strDEIEDiff_poYNested x0 x1 ω, strDEIEDiff_def,
    hf, hf, hf, hf]; ring
section Measurable
variable [MeasurableSpace Ω]
theorem te_eq_poExpMarginal_sub (μ : Measure Ω) (x0 x1 : XVal) :
    M.te μ x0 x1 = M.poExpMarginal μ x1 x1 - M.poExpMarginal μ x0 x0 := by
  rw [te_def, poExpMarginal_def, poExpMarginal_def, poYNested_self, poYNested_self]
/-- Pearl's mediation formula decomposing the average treatment effect `te` into `nde - nie`. -/
theorem te_eq_nde_sub_nie (μ : Measure Ω) (x0 x1 : XVal) :
    M.te μ x0 x1 = M.nde μ x0 x1 - M.nie μ x0 x1 := by
  rw [te_eq_poExpMarginal_sub, nde_def, nie_def]; ring
/-- Repaired VanderWeele three-way decomposition: `te = nde + pie + deieMarginal`. -/
theorem te_eq_nde_add_pie_add_deieMarginal (μ : Measure Ω) (x0 x1 : XVal) :
    M.te μ x0 x1 = M.nde μ x0 x1 + M.pie μ x0 x1 + M.deieMarginal μ x0 x1 := by
  rw [te_eq_poExpMarginal_sub, nde_def, pie_def, deieMarginal_def]; ring
/-- Two-term confounded decomposition of total variation: `tv = ett - xSEReverse`. -/
theorem tv_eq_ett_sub_xSEReverse (μ : Measure Ω) (x0 x1 : XVal) :
    M.tv μ x0 x1 = M.ett μ x0 x1 - M.xSEReverse μ x0 x1 := by
  rw [tv_eq_poExp_sub, ett_def, xSEReverse_def]; ring
/-- Three-term confounded decomposition of total variation: `tv = ett + xSE + xTESE`. -/
theorem tv_eq_ett_add_xSE_add_xTESE (μ : Measure Ω) (x0 x1 : XVal) :
    M.tv μ x0 x1 = M.ett μ x0 x1 + M.xSE μ x0 x1 + M.xTESE μ x0 x1 :=
  M.toConfoundedSCM.tv_eq_xTE_add_xSE_add_xTESE μ x0 x1
/-- Probability-scale outcome mechanism $p_y(x, z, w) := \mathbb{E}_\mu[Y_{x, z, w}]$. -/
noncomputable abbrev outcomeProb (μ : Measure Ω) (x : XVal) (z : ZVal) (w : WVal) : ℝ :=
  M.outcomeRisk μ x z w
theorem outcomeProb_def (μ : Measure Ω) (x : XVal) (z : ZVal) (w : WVal) :
    M.outcomeProb μ x z w = M.outcomeRisk μ x z w := rfl
theorem outcomeProb_eq_measureReal_eq_one (μ : Measure Ω) {x : XVal} {z : ZVal} {w : WVal}
    (hmeas : Measurable (M.poYXZW x z w))
    (hbin : ∀ ω, M.poYXZW x z w ω = 0 ∨ M.poYXZW x z w ω = 1) :
    M.outcomeProb μ x z w = μ.real {ω | M.poYXZW x z w ω = 1} := by
  conv_lhs => rw [outcomeProb_def, outcomeRisk_def, show M.poYXZW x z w =
    {ω | M.poYXZW x z w ω = 1}.indicator fun _ ↦ (1 : ℝ) by
      ext ω; rcases hbin ω with h0 | h1 <;> [simp [h0]; simp [h1]]]
  exact integral_indicator_one (hmeas (measurableSet_singleton 1))
/-- Probability-scale absence of `(X, W)` interaction in $p_y(x, z, w)$. -/
def NoFXWInteractionProb (μ : Measure Ω) : Prop :=
  ∃ (p1 : XVal → ZVal → ℝ) (p2 : ZVal → WVal → ℝ), ∀ x z w, M.outcomeProb μ x z w = p1 x z + p2 z w
theorem noFXWInteractionProb_def (μ : Measure Ω) : M.NoFXWInteractionProb μ = (∃ (p1 : XVal →
    ZVal → ℝ) (p2 : ZVal → WVal → ℝ), ∀ x z w, M.outcomeProb μ x z w = p1 x z + p2 z w) := rfl
/-- Probability-scale `Str-DE-IE = 0` criterion replacing $f_y$ with `outcomeProb`. -/
def StrDEIEZeroProb (μ : Measure Ω) : Prop := M.NoFXWInteractionProb μ ∨ M.FWIndepX
theorem strDEIEZeroProb_def (μ : Measure Ω) :
    M.StrDEIEZeroProb μ = (M.NoFXWInteractionProb μ ∨ M.FWIndepX) := rfl
/-- Probability-scale `Str-TE-SE = 0` criterion on an SFM replacing $f_y$ with `outcomeRisk`. -/
def StrTESEZeroProb (μ : Measure Ω) : Prop := (∃ (p1 : XVal → UW → ℝ) (p2 : ZVal → UW → ℝ),
    ∀ x z uW, M.outcomeRisk μ x z (M.fW x z uW) = p1 x uW + p2 z uW) ∨ M.FXIndepZ
theorem strTESEZeroProb_def (μ : Measure Ω) : M.StrTESEZeroProb μ = ((∃ (p1 : XVal → UW → ℝ)
    (p2 : ZVal → UW → ℝ), ∀ x z uW, M.outcomeRisk μ x z (M.fW x z uW) = p1 x uW + p2 z uW) ∨
      M.FXIndepZ) := rfl
theorem StrDEIEZero.strDEIEZeroProb [Nonempty XVal] [Nonempty WVal] {μ : Measure Ω}
    (hStr : M.StrDEIEZero) (hint : ∀ x z w, Integrable (M.poYXZW x z w) μ) :
    M.StrDEIEZeroProb μ :=
  hStr.elim (fun hNo ↦ by
    obtain ⟨x0⟩ := ‹Nonempty XVal›; obtain ⟨w0⟩ := ‹Nonempty WVal›
    refine Or.inl ⟨fun x z ↦ M.outcomeProb μ x z w0,
      fun z w ↦ M.outcomeProb μ x0 z w - M.outcomeProb μ x0 z w0, fun x z w ↦ ?_⟩
    have hpt : (fun ω ↦ M.poYXZW x z w ω + M.poYXZW x0 z w0 ω) =
        fun ω ↦ M.poYXZW x z w0 ω + M.poYXZW x0 z w ω := funext fun ω ↦ by
      have h0 := (M.noFXWInteraction_iff_strDEIEDiff_eq_zero.mp hNo) x0 x z w0 w (M.uY ω)
      simp only [strDEIEDiff_def, poYXZW_apply] at h0 ⊢; linarith
    have hi := congr_arg (fun g : Ω → ℝ ↦ ∫ ω, g ω ∂μ) hpt
    rw [integral_add (hint x z w) (hint x0 z w0), integral_add (hint x z w0) (hint x0 z w)] at hi
    simp only [outcomeProb_def, outcomeRisk_def]; linarith) Or.inr
private noncomputable def probSFM (μ : Measure Ω) :
    StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY :=
  { M with fY := fun x z w _ ↦ M.outcomeRisk μ x z w }
theorem te_eq_firstOrderContrast_eval (μ : Measure Ω) (x0 x1 : XVal) :
    M.te μ x0 x1 = (FirstOrderContrast.mk (M.poY x0) (M.poY x1) Set.univ Set.univ).eval μ := rfl
theorem xTESE_eq_secondOrderSpuriousContrast_eval (μ : Measure Ω) (x0 x1 : XVal) :
    M.xTESE μ x0 x1 = (SecondOrderSpuriousContrast.mk (M.poY x0) (M.poY x1) (M.eventX x0)
      (M.eventX x1)).toSecondOrderContrast.eval μ := rfl
/-- Structural basis expansion of `xDEIE` on a finite discrete sample space. -/
theorem xDEIE_eq_sum_unitPosterior [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (x0 x1 x : XVal) : M.xDEIE μ x0 x1 x = ∑ u : Ω,
      ((M.poY x1 u - M.poYNested x0 x1 u) - (M.poYNested x1 x0 u - M.poY x0 u)) *
        unitPosterior μ (M.eventX x) u :=
  SecondOrderCausalContrast.eval_eq_sum_unitPosterior μ
    ⟨M.poY x0, M.poYNested x1 x0, M.poYNested x0 x1, M.poY x1, M.eventX x⟩
theorem xTESE_eq_sum_unitPosterior [Fintype Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) (x0 x1 : XVal) : M.xTESE μ x0 x1 = ∑ u : Ω, (M.poY x1 u - M.poY x0 u) *
      (unitPosterior μ (M.eventX x1) u - unitPosterior μ (M.eventX x0) u) :=
  M.toConfoundedSCM.xTESE_eq_sum_unitPosterior μ x0 x1
theorem xDEIE_eq_neg_xDE_sub_xDE (μ : Measure Ω) (x0 x1 x : XVal) :
    M.xDEIE μ x0 x1 x = -M.xDE μ x1 x0 x - M.xDE μ x0 x1 x := by
  rw [xDEIE_def, xDE_def, xDE_def]; ring
theorem xDEIE_eq_zero_iff_xDE_eq_neg (μ : Measure Ω) (x0 x1 x : XVal) :
    M.xDEIE μ x0 x1 x = 0 ↔ M.xDE μ x0 x1 x = -M.xDE μ x1 x0 x := by
  rw [xDEIE_eq_neg_xDE_sub_xDE]; constructor <;> intro h <;> linarith
theorem xDEIE_eq_neg_xIE_sub_xIE (μ : Measure Ω) (x0 x1 x : XVal) :
    M.xDEIE μ x0 x1 x = -M.xIE μ x1 x0 x - M.xIE μ x0 x1 x := by
  rw [xDEIE_def, xIE_def, xIE_def]; ring
theorem xTESE_eq_xTE_sub_xTE (μ : Measure Ω) (x0 x1 : XVal) :
    M.xTESE μ x0 x1 = M.xTE μ x0 x1 x1 - M.xTE μ x0 x1 x0 := rfl
theorem xTESE_eq_neg_xSE_sub_xSE (μ : Measure Ω) (x0 x1 : XVal) :
    M.xTESE μ x0 x1 = -M.xSE μ x1 x0 - M.xSE μ x0 x1 :=
  M.toConfoundedSCM.xTESE_eq_neg_xSE_sub_xSE μ x0 x1
theorem xTESE_eq_zero_iff_xSE_eq_neg (μ : Measure Ω) (x0 x1 : XVal) :
    M.xTESE μ x0 x1 = 0 ↔ M.xSE μ x0 x1 = -M.xSE μ x1 x0 := by
  rw [xTESE_eq_neg_xSE_sub_xSE]; constructor <;> intro h <;> linarith
private theorem xDEIE_eq_zero_of_fWIndepX {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    (μ : Measure Ω) {x0 x1 x : XVal} (h : M.FWIndepX) : M.xDEIE μ x0 x1 x = 0 := by
  rcases h with ⟨gW, hgW⟩
  have hN (y) : M.poYNested y x0 = M.poYNested y x1 :=
    funext fun ω ↦ by rw [poYNested_apply, poYNested_apply, poW_apply, poW_apply, hgW x0, hgW x1]
  rw [xDEIE_def, poExp_def, poExp_def, poExp_def, poExp_def, hN x1, ← hN x0]; ring
/-- On measurable `eventX x` with integrable potential outcomes, `StrDEIEZero` gives `xDEIE = 0`. -/
theorem xDEIE_eq_zero_of_strDEIEZero {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    {μ : Measure Ω} {x0 x1 x : XVal} (hEx : MeasurableSet (M.eventX x))
    (h11 : IntegrableOn (M.poY x1) (M.eventX x) μ)
    (h01 : IntegrableOn (M.poYNested x0 x1) (M.eventX x) μ)
    (h10 : IntegrableOn (M.poYNested x1 x0) (M.eventX x) μ)
    (h00 : IntegrableOn (M.poY x0) (M.eventX x) μ) (hStr : M.StrDEIEZero) :
    M.xDEIE μ x0 x1 x = 0 :=
  hStr.elim (fun hNo ↦ by
    rw [xDEIE_def, poExp_def, poExp_def, poExp_def, poExp_def, poYNested_self, poYNested_self,
      ← condExpEvent_sub_of_integrableOn hEx h11 h01,
      ← condExpEvent_sub_of_integrableOn hEx h10 h00,
      ← condExpEvent_sub_of_integrableOn (Y₁ := fun ω ↦ M.poY x1 ω - M.poYNested x0 x1 ω)
        (Y₂ := fun ω ↦ M.poYNested x1 x0 ω - M.poY x0 ω) hEx (h11.sub h01) (h10.sub h00),
      M.poYNested_crossDiff_eq_zero_of_noFXW hNo, condExpEvent_zero]) (xDEIE_eq_zero_of_fWIndepX μ)
theorem xDEIE_eq_zero_of_strDEIEZero_of_finite [Finite Ω] [MeasurableSingletonClass Ω]
    {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY} (μ : Measure Ω) {x0 x1 : XVal}
    (hStr : M.StrDEIEZero) (x : XVal) : M.xDEIE μ x0 x1 x = 0 :=
  hStr.elim (fun hNo ↦ by
    rw [xDEIE_def, poExp_def, poExp_def, poExp_def, poExp_def, poYNested_self, poYNested_self,
      ← condExpEvent_sub, ← condExpEvent_sub, ← condExpEvent_sub,
      M.poYNested_crossDiff_eq_zero_of_noFXW hNo, condExpEvent_zero]) (xDEIE_eq_zero_of_fWIndepX μ)
/-- Admissible `InteractionTest M.StrDEIEZero` constructed from `xDEIE`. -/
noncomputable def xDEIEInteractionTest {μ : Measure Ω} {x0 x1 x : XVal}
    (hEx : MeasurableSet (M.eventX x)) (h11 : IntegrableOn (M.poY x1) (M.eventX x) μ)
    (h01 : IntegrableOn (M.poYNested x0 x1) (M.eventX x) μ)
    (h10 : IntegrableOn (M.poYNested x1 x0) (M.eventX x) μ)
    (h00 : IntegrableOn (M.poY x0) (M.eventX x) μ) (reject : Bool) :
    InteractionTest M.StrDEIEZero :=
  ⟨M.xDEIE μ x0 x1 x, M.xDEIE_eq_zero_of_strDEIEZero hEx h11 h01 h10 h00, reject⟩
theorem xDEIEInteractionTest_def {μ : Measure Ω} {x0 x1 x : XVal}
    (hEx : MeasurableSet (M.eventX x)) (h11 : IntegrableOn (M.poY x1) (M.eventX x) μ)
    (h01 : IntegrableOn (M.poYNested x0 x1) (M.eventX x) μ)
    (h10 : IntegrableOn (M.poYNested x1 x0) (M.eventX x) μ)
    (h00 : IntegrableOn (M.poY x0) (M.eventX x) μ) (reject : Bool) :
    M.xDEIEInteractionTest hEx h11 h01 h10 h00 reject =
      ⟨M.xDEIE μ x0 x1 x, M.xDEIE_eq_zero_of_strDEIEZero hEx h11 h01 h10 h00, reject⟩ := rfl
section Markovian
variable [MeasurableSpace ZVal] [MeasurableSpace XVal] [MeasurableSpace WVal] [MeasurableSpace UZ]
  [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY] {μ : Measure Ω}
/-- Absorbing `fW` of a Markovian `StandardFairnessModel` yields a Markovian `ConfoundedSCM`. -/
theorem IsMarkovian.toConfoundedSCM {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    [IsProbabilityMeasure μ] (hM : M.IsMarkovian μ) : M.toConfoundedSCM.IsMarkovian μ := by
  refine ⟨hM.measurable_uZ, hM.measurable_uX, hM.measurable_uW.prodMk hM.measurable_uY,
    hM.measurable_fZ, hM.measurable_fX, hM.measurable_fY.comp (measurable_fst.prodMk
      (measurable_snd.fst.prodMk ((hM.measurable_fW.comp (measurable_fst.prodMk
        (measurable_snd.fst.prodMk measurable_snd.snd.fst))).prodMk measurable_snd.snd.snd))),
    iIndep_of_forall_univ fun g hg ↦ ?_⟩
  have hsub (i : Fin 4) (S : Set (Fin 4)) (hS : i ∈ S) {A : Set Ω}
      (hA : MeasurableSet[M.exogMeasurableSpace i] A) :
      MeasurableSet[⨆ j ∈ S, M.exogMeasurableSpace j] A := le_biSup M.exogMeasurableSpace hS A hA
  have hg01 : MeasurableSet[⨆ i ∈ ({0, 1} : Set (Fin 4)), M.exogMeasurableSpace i] (g 0 ∩ g 1) := by
    have h0 := hsub 0 {0, 1} (by simp) (hg 0); have h1 := hsub 1 {0, 1} (by simp) (hg 1)
    let : MeasurableSpace Ω := ⨆ i ∈ ({0, 1} : Set (Fin 4)), M.exogMeasurableSpace i
    exact h0.inter h1
  have hg2 : MeasurableSet[⨆ i ∈ ({2, 3} : Set (Fin 4)), M.exogMeasurableSpace i] (g 2) := by
    have huW := hM.measurable_uW_biSup (S := {2, 3}) (by simp)
    have huY := hM.measurable_uY_biSup (S := {2, 3}) (by simp)
    let : MeasurableSpace Ω := ⨆ i ∈ ({2, 3} : Set (Fin 4)), M.exogMeasurableSpace i
    exact (huW.prodMk huY).comap_le _ (hg 2)
  have hd {S T : Set (Fin 4)} (h : ∀ i, ¬(i ∈ S ∧ i ∈ T)) :=
    hM.indep_biSup_disjoint (Set.disjoint_iff.mpr h)
  rw [show (⋂ i : Fin 3, g i) = (g 0 ∩ g 1) ∩ g 2 by
      ext; simp only [Set.mem_iInter, Fin.forall_fin_succ, IsEmpty.forall_iff, Set.mem_inter_iff]
      tauto,
    Fin.prod_univ_three, ((hd fun i ⟨a, b⟩ ↦ by fin_cases i <;> simp at a b
      ).indepSet_of_measurableSet hg01 hg2).measure_inter_eq_mul,
    ((hd fun i ⟨a, b⟩ ↦ by fin_cases i <;> simp at a b).indepSet_of_measurableSet
      (hsub 0 {0} rfl (hg 0)) (hsub 1 {1} rfl (hg 1))).measure_inter_eq_mul]
/-- Under Markovianity and integrable potential outcomes, `StrTESEZero` implies `xTESE = 0`. -/
theorem xTESE_eq_zero_of_strTESEZero {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    [MeasurableSingletonClass XVal] [IsProbabilityMeasure μ] {x0 x1 : XVal} (hM : M.IsMarkovian μ)
    (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0) (hint0 : Integrable (M.poY x0) μ)
    (hint1 : Integrable (M.poY x1) μ) (hStr : M.StrTESEZero) : M.xTESE μ x0 x1 = 0 :=
  M.toConfoundedSCM.xTESE_eq_zero_of_strTESEZero hM.toConfoundedSCM hx0 hx1 hint0 hint1 hStr
/-- Admissible `InteractionTest M.StrTESEZero` constructed from `xTESE`. -/
noncomputable def xTESEInteractionTest [MeasurableSingletonClass XVal] [IsProbabilityMeasure μ]
    {x0 x1 : XVal} (hM : M.IsMarkovian μ) (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    (hint0 : Integrable (M.poY x0) μ) (hint1 : Integrable (M.poY x1) μ) (reject : Bool) :
    InteractionTest M.StrTESEZero :=
  ⟨M.xTESE μ x0 x1, M.xTESE_eq_zero_of_strTESEZero hM hx0 hx1 hint0 hint1, reject⟩
theorem xTESEInteractionTest_def [MeasurableSingletonClass XVal] [IsProbabilityMeasure μ]
    {x0 x1 : XVal} (hM : M.IsMarkovian μ) (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    (hint0 : Integrable (M.poY x0) μ) (hint1 : Integrable (M.poY x1) μ) (reject : Bool) :
    M.xTESEInteractionTest hM hx0 hx1 hint0 hint1 reject =
      ⟨M.xTESE μ x0 x1, M.xTESE_eq_zero_of_strTESEZero hM hx0 hx1 hint0 hint1, reject⟩ := rfl
private theorem IsMarkovian.integrable_poRiskNested
    {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY} (hM : M.IsMarkovian μ)
    {x_y x_w : XVal} (hInt : Integrable (M.poYNested x_y x_w) μ) :
    Integrable (M.poRiskNested μ x_y x_w) μ := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  let S : Set (Fin 4) := {0, 2}; let T : Set (Fin 4) := {3}
  have hZW : Measurable[⨆ i ∈ S, M.exogMeasurableSpace i] (fun ω ↦ (M.obsZ ω, M.poW x_w ω)) := by
    have hZ := hM.measurable_obsZ_biSup (S := S) (by simp [S])
    have hW := hM.measurable_poW_biSup x_w (S := S) (by simp [S]) (by simp [S])
    let : MeasurableSpace Ω := ⨆ i ∈ S, M.exogMeasurableSpace i; exact hZ.prodMk hW
  have hF : Measurable (Function.uncurry fun (zw : ZVal × WVal) uY ↦ M.fY x_y zw.1 zw.2 uY) :=
    hM.measurable_fY.comp (measurable_const.prodMk
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  exact integrable_integral_of_indep (hM.biSup_le S) (hM.biSup_le T)
    (hM.indep_biSup_disjoint (by
      rw [Set.disjoint_left]; rintro i hi hT; simp [S, T] at hi hT; omega))
    hZW (hM.measurable_uY_biSup (by simp [T])) hF hInt
private theorem IsMarkovian.probSFM {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    (hM : M.IsMarkovian μ) : (M.probSFM μ).IsMarkovian μ := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  have hMeas : Measurable (fun q : XVal × ZVal × WVal ↦ M.outcomeRisk μ q.1 q.2.1 q.2.2) :=
    (hM.measurable_fY.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk
      (measurable_fst.snd.snd.prodMk (hM.measurable_uY.comp measurable_snd))))
        ).stronglyMeasurable.integral_prod_right'.measurable
  exact ⟨hM.measurable_uZ, hM.measurable_uX, hM.measurable_uW, hM.measurable_uY,
    hM.measurable_fZ, hM.measurable_fX, hM.measurable_fW,
    hMeas.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)),
    hM.indep_exog⟩
private theorem poExp_eq_probSFM {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    [MeasurableSingletonClass XVal] (hM : M.IsMarkovian μ) {x_y x_w x_z : XVal}
    (hi : Integrable (M.poYNested x_y x_w) μ) :
    M.poExp μ x_y x_w x_z = (M.probSFM μ).poExp μ x_y x_w x_z := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  have hX := hM.measurable_obsX_biSup (S := {0, 1, 2}) (by simp) (by simp)
  exact hM.condExpEvent_poYNested_eq_condExpEvent_poRiskNested (by
    let : MeasurableSpace Ω := ⨆ i ∈ ({0, 1, 2} : Set (Fin 4)), M.exogMeasurableSpace i
    exact hX (measurableSet_singleton x_z)) hi
/-- Probability-scale `xTESE` admissibility on an SFM under `IsMarkovian`. -/
theorem xTESE_eq_zero_of_strTESEZeroProb {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    [MeasurableSingletonClass XVal] (hM : M.IsMarkovian μ) {x0 x1 : XVal}
    (hx0 : μ (M.eventX x0) ≠ 0) (hx1 : μ (M.eventX x1) ≠ 0)
    (hi0 : Integrable (M.poY x0) μ) (hi1 : Integrable (M.poY x1) μ)
    (hStr : M.StrTESEZeroProb μ) : M.xTESE μ x0 x1 = 0 := by
  have : IsProbabilityMeasure μ := hM.indep_exog.isProbabilityMeasure
  rw [show M.xTESE μ x0 x1 = (M.probSFM μ).xTESE μ x0 x1 by
    rw [xTESE_def, (M.probSFM μ).xTESE_def, poExp_eq_probSFM hM hi1, poExp_eq_probSFM hM hi0,
      poExp_eq_probSFM hM hi1, poExp_eq_probSFM hM hi0]]
  exact (M.probSFM μ).xTESE_eq_zero_of_strTESEZero hM.probSFM hx0 hx1
    (hM.integrable_poRiskNested hi0) (hM.integrable_poRiskNested hi1) (hStr.elim
      (fun ⟨p1, p2, hp⟩ ↦ Or.inl ⟨fun x p ↦ p1 x p.1, fun z p ↦ p2 z p.1, fun x z p ↦ hp x z p.1⟩)
      Or.inr)
/-- Probability-scale `xDEIE` admissibility on an SFM under `IsMarkovian`. -/
theorem xDEIE_eq_zero_of_strDEIEZeroProb {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY}
    [MeasurableSingletonClass XVal] (hM : M.IsMarkovian μ) {x0 x1 x : XVal}
    (hi11 : Integrable (M.poY x1) μ) (hi01 : Integrable (M.poYNested x0 x1) μ)
    (hi10 : Integrable (M.poYNested x1 x0) μ) (hi00 : Integrable (M.poY x0) μ)
    (hStr : M.StrDEIEZeroProb μ) : M.xDEIE μ x0 x1 x = 0 := by
  rw [show M.xDEIE μ x0 x1 x = (M.probSFM μ).xDEIE μ x0 x1 x by
    rw [xDEIE_def, (M.probSFM μ).xDEIE_def, poExp_eq_probSFM hM hi11, poExp_eq_probSFM hM hi01,
      poExp_eq_probSFM hM hi10, poExp_eq_probSFM hM hi00]]
  exact (M.probSFM μ).xDEIE_eq_zero_of_strDEIEZero (hM.measurable_obsX (measurableSet_singleton x))
    (hM.integrable_poRiskNested hi11).integrableOn (hM.integrable_poRiskNested hi01).integrableOn
    (hM.integrable_poRiskNested hi10).integrableOn (hM.integrable_poRiskNested hi00).integrableOn
    (hStr.elim (fun ⟨p1, p2, hp⟩ ↦ Or.inl ⟨fun x z _ ↦ p1 x z, fun z w _ ↦ p2 z w,
      fun x z w _ ↦ hp x z w⟩) Or.inr)
end Markovian
theorem tv_eq_xTE_add_xSE_add_xTESE (μ : Measure Ω) (x0 x1 : XVal) :
    M.tv μ x0 x1 = M.xTE μ x0 x1 x0 + M.xSE μ x0 x1 + M.xTESE μ x0 x1 :=
  M.toConfoundedSCM.tv_eq_xTE_add_xSE_add_xTESE μ x0 x1
theorem xTE_eq_xDE_add_xIE_add_xDEIE (μ : Measure Ω) (x0 x1 x : XVal) :
    M.xTE μ x0 x1 x = M.xDE μ x0 x1 x + M.xIE μ x0 x1 x + M.xDEIE μ x0 x1 x := by
  rw [xTE_def, xDE_def, xIE_def, xDEIE_def]; ring
/-- Five-term total variation decomposition: `tv = xDE + xIE + xDEIE + xSE + xTESE`. -/
theorem tv_eq_xDE_add_xIE_add_xDEIE_add_xSE_add_xTESE (μ : Measure Ω) (x0 x1 : XVal) :
    M.tv μ x0 x1 = M.xDE μ x0 x1 x0 + M.xIE μ x0 x1 x0 + M.xDEIE μ x0 x1 x0 +
      M.xSE μ x0 x1 + M.xTESE μ x0 x1 := by
  rw [tv_eq_xTE_add_xSE_add_xTESE, xTE_eq_xDE_add_xIE_add_xDEIE]
/-- Four-branch parsimonious total variation decomposition driven by `(rejectTESE, rejectDEIE)`. -/
noncomputable def parsimoniousTVDecomp (μ : Measure Ω) (x0 x1 : XVal)
    (rejectTESE rejectDEIE : Bool) : TVDecompTerms :=
  ⟨M.xDE μ x0 x1 x0, M.xIE μ x0 x1 x0, if rejectDEIE then M.xDEIE μ x0 x1 x0 else 0,
    M.xSE μ x0 x1, if rejectTESE then M.xTESE μ x0 x1 else 0⟩
@[simp] theorem parsimoniousTVDecomp_false_false (μ : Measure Ω) (x0 x1 : XVal) :
    M.parsimoniousTVDecomp μ x0 x1 false false =
      ⟨M.xDE μ x0 x1 x0, M.xIE μ x0 x1 x0, 0, M.xSE μ x0 x1, 0⟩ := rfl
@[simp] theorem parsimoniousTVDecomp_false_true (μ : Measure Ω) (x0 x1 : XVal) :
    M.parsimoniousTVDecomp μ x0 x1 false true =
      ⟨M.xDE μ x0 x1 x0, M.xIE μ x0 x1 x0, M.xDEIE μ x0 x1 x0, M.xSE μ x0 x1, 0⟩ := rfl
@[simp] theorem parsimoniousTVDecomp_true_false (μ : Measure Ω) (x0 x1 : XVal) :
    M.parsimoniousTVDecomp μ x0 x1 true false =
      ⟨M.xDE μ x0 x1 x0, M.xIE μ x0 x1 x0, 0, M.xSE μ x0 x1, M.xTESE μ x0 x1⟩ := rfl
@[simp] theorem parsimoniousTVDecomp_true_true (μ : Measure Ω) (x0 x1 : XVal) :
    M.parsimoniousTVDecomp μ x0 x1 true true =
    ⟨M.xDE μ x0 x1 x0, M.xIE μ x0 x1 x0, M.xDEIE μ x0 x1 x0, M.xSE μ x0 x1, M.xTESE μ x0 x1⟩ := rfl
/-- When retained nulls hold (`¬ reject → contrast = 0`), `parsimoniousTVDecomp` sums to `tv`. -/
theorem parsimoniousTVDecomp_sum_eq_tv (μ : Measure Ω) (x0 x1 : XVal)
    (rejectTESE rejectDEIE : Bool) (hTESE : ¬ rejectTESE → M.xTESE μ x0 x1 = 0)
    (hDEIE : ¬ rejectDEIE → M.xDEIE μ x0 x1 x0 = 0) :
    (M.parsimoniousTVDecomp μ x0 x1 rejectTESE rejectDEIE).sum = M.tv μ x0 x1 := by
  rw [M.tv_eq_xDE_add_xIE_add_xDEIE_add_xSE_add_xTESE μ x0 x1]
  cases rejectTESE <;> cases rejectDEIE <;> simp_all
/-- When retained `InteractionTest`s satisfy `nullHyp`, `parsimoniousTVDecomp` sums to `tv`. -/
theorem parsimoniousTVDecomp_sum_eq_tv_of_nullHyp [MeasurableSpace ZVal] [MeasurableSpace XVal]
    [MeasurableSingletonClass XVal] [MeasurableSpace WVal] [MeasurableSpace UZ]
    [MeasurableSpace UX] [MeasurableSpace UW] [MeasurableSpace UY] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {x0 x1 : XVal} (hM : M.IsMarkovian μ) (hx0 : μ (M.eventX x0) ≠ 0)
    (hx1 : μ (M.eventX x1) ≠ 0) (hint0 : Integrable (M.poY x0) μ) (hint1 : Integrable (M.poY x1) μ)
    (hEx0 : MeasurableSet (M.eventX x0)) (h11 : IntegrableOn (M.poY x1) (M.eventX x0) μ)
    (h01 : IntegrableOn (M.poYNested x0 x1) (M.eventX x0) μ)
    (h10 : IntegrableOn (M.poYNested x1 x0) (M.eventX x0) μ)
    (h00 : IntegrableOn (M.poY x0) (M.eventX x0) μ) (rejectTESE rejectDEIE : Bool)
    (hTESE : ¬ rejectTESE → (M.xTESEInteractionTest hM hx0 hx1 hint0 hint1 rejectTESE).nullHyp)
    (hDEIE : ¬ rejectDEIE → (M.xDEIEInteractionTest hEx0 h11 h01 h10 h00 rejectDEIE).nullHyp) :
    (M.parsimoniousTVDecomp μ x0 x1 rejectTESE rejectDEIE).sum = M.tv μ x0 x1 :=
  M.parsimoniousTVDecomp_sum_eq_tv μ x0 x1 rejectTESE rejectDEIE hTESE hDEIE
end Measurable
end StandardFairnessModel
/-! ### Concrete Probability-Space Models: Example 1 Erratum, Example 2, Remark 1, and Appendix C -/
/-- Explicit Markovian SFM on `Bool × Bool` with `X = ω.1`, `W = X`, and `Y = X * W`. -/
def vanderWeeleCounterexampleSFM :
    StandardFairnessModel (Bool × Bool) Unit Bool Bool Unit Bool Bool Unit :=
  ⟨fun _ ↦ (), Prod.fst, Prod.snd, fun _ ↦ (), fun _ ↦ (), fun _ uX ↦ uX, fun x _ _ ↦ x,
    fun x _ w _ ↦ boolIndicator x * boolIndicator w⟩
/-- Uniform probability measure on `Bool × Bool` for `vanderWeeleCounterexampleSFM`. -/
noncomputable abbrev vanderWeeleCounterexampleMeasure : Measure (Bool × Bool) :=
  (finiteUniformMeasure Bool).prod (finiteUniformMeasure Bool)
/-- On `vanderWeeleCounterexampleSFM`, `te = 1` whereas `nde + pie - deieMarginal = -1 ≠ te`. -/
theorem vanderWeelePrintedDecomp_counterexample :
    let M := vanderWeeleCounterexampleSFM; let μ := vanderWeeleCounterexampleMeasure
    M.IsMarkovian μ ∧ M.te μ false true = 1 ∧
    M.nde μ false true + M.pie μ false true - M.deieMarginal μ false true = -1 ∧
    M.nde μ false true + M.pie μ false true - M.deieMarginal μ false true ≠ M.te μ false true := by
  refine ⟨isMarkovian_sfm_prod vanderWeeleCounterexampleSFM rfl rfl rfl rfl, ?_⟩
  have hExp (xy xw : Bool) : vanderWeeleCounterexampleSFM.poExpMarginal
      vanderWeeleCounterexampleMeasure xy xw = boolIndicator xy * boolIndicator xw := by
    change condExpEvent vanderWeeleCounterexampleMeasure _ {ω | True} = _
    rw [condExpEvent_prod_finiteUniform]; cases xy <;> cases xw <;> norm_num
      [vanderWeeleCounterexampleSFM, StandardFairnessModel.poYNested_apply,
        StandardFairnessModel.poY_apply, StandardFairnessModel.poW_apply, Fintype.sum_bool]
  simp only [StandardFairnessModel.te_eq_poExpMarginal_sub, StandardFairnessModel.nde_def,
    StandardFairnessModel.pie_def, StandardFairnessModel.deieMarginal_def, hExp,
    boolIndicator_false, boolIndicator_true]; norm_num
/-- Uniform probability measure on `Bool × Fin 10` for the concrete binary Bernoulli SCMs. -/
noncomputable abbrev bernoulliFin10Measure : Measure (Bool × Fin 10) :=
  (finiteUniformMeasure Bool).prod (finiteUniformMeasure (Fin 10))
/-- Concrete confounded SCM $\mathcal{M}_1$ (`Z ~ Bern(0.5)`, `X ~ Bern(0.5)`, `Y = X + Z + XZ`). -/
def ex2M1 : ConfoundedSCM (Bool × Fin 10) Bool Bool Bool (Fin 10) Unit :=
  ⟨Prod.fst, Prod.snd, fun _ ↦ (), id, fun _ uX ↦ decide (uX.1 < 5),
    fun x z _ ↦ boolIndicator x + boolIndicator z + boolIndicator x * boolIndicator z⟩
/-- Concrete confounded SCM $\mathcal{M}_2$ (`Z ~ Bern(0.5)`, `X ~ Bern(0.5+0.1Z)`, `Y = X+Z`). -/
def ex2M2 : ConfoundedSCM (Bool × Fin 10) Bool Bool Bool (Fin 10) Unit :=
  ⟨Prod.fst, Prod.snd, fun _ ↦ (), id, fun z uX ↦ decide (uX.1 < if z then 6 else 5),
    fun x z _ ↦ boolIndicator x + boolIndicator z⟩
/-- Perturbed confounded SCM $\mathcal{M}_2'$ adding `+ XZ` to `ex2M2` (`Y = X + Z + XZ`). -/
def ex2M2Perturbed : ConfoundedSCM (Bool × Fin 10) Bool Bool Bool (Fin 10) Unit :=
  ⟨Prod.fst, Prod.snd, fun _ ↦ (), id, fun z uX ↦ decide (uX.1 < if z then 6 else 5),
    fun x z _ ↦ boolIndicator x + boolIndicator z + boolIndicator x * boolIndicator z⟩
/-- Concrete SFM $\mathcal{M}_3$ (`X ~ Bern(0.5)`, `W ~ Bern(0.5)`, `Y = X + W + XW`). -/
def ex2M3 : StandardFairnessModel (Bool × Fin 10) Unit Bool Bool Unit Bool (Fin 10) Unit :=
  ⟨fun _ ↦ (), Prod.fst, Prod.snd, fun _ ↦ (), fun _ ↦ (), fun _ uX ↦ uX,
    fun _ _ uW ↦ decide (uW.1 < 5),
    fun x _ w _ ↦ boolIndicator x + boolIndicator w + boolIndicator x * boolIndicator w⟩
/-- Concrete SFM $\mathcal{M}_4$ (`X ~ Bern(0.5)`, `W ~ Bern(0.5 + 0.1 X)`, `Y = X + W`). -/
def ex2M4 : StandardFairnessModel (Bool × Fin 10) Unit Bool Bool Unit Bool (Fin 10) Unit :=
  ⟨fun _ ↦ (), Prod.fst, Prod.snd, fun _ ↦ (), fun _ ↦ (), fun _ uX ↦ uX,
  fun x _ uW ↦ decide (uW.1 < if x then 6 else 5), fun x _ w _ ↦ boolIndicator x + boolIndicator w⟩
/-- Perturbed SFM $\mathcal{M}_4'$ adding `+ XW` to `ex2M4` (`Y = X + W + XW`). -/
def ex2M4Perturbed : StandardFairnessModel (Bool × Fin 10) Unit Bool Bool Unit Bool (Fin 10) Unit :=
  ⟨fun _ ↦ (), Prod.fst, Prod.snd, fun _ ↦ (), fun _ ↦ (), fun _ uX ↦ uX,
    fun x _ uW ↦ decide (uW.1 < if x then 6 else 5),
    fun x _ w _ ↦ boolIndicator x + boolIndicator w + boolIndicator x * boolIndicator w⟩
/-- Concrete confounded SCM with `Z ~ Bern(0.5)`, `X ~ Bern(0.5 + 0.2 Z)`, and `Y = X + Z + XZ`. -/
def appCTESESCM : ConfoundedSCM (Bool × Fin 10) Bool Bool Bool (Fin 10) Unit :=
  ⟨Prod.fst, Prod.snd, fun _ ↦ (), id, fun z uX ↦ decide (uX.1 < if z then 7 else 5),
    fun x z _ ↦ boolIndicator x + boolIndicator z + boolIndicator x * boolIndicator z⟩
theorem isMarkovian_ex2Models :
    ex2M1.IsMarkovian bernoulliFin10Measure ∧ ex2M2.IsMarkovian bernoulliFin10Measure ∧
      ex2M2Perturbed.IsMarkovian bernoulliFin10Measure ∧ ex2M3.IsMarkovian bernoulliFin10Measure ∧
      ex2M4.IsMarkovian bernoulliFin10Measure ∧ ex2M4Perturbed.IsMarkovian bernoulliFin10Measure :=
  ⟨isMarkovian_confounded_prod ex2M1 rfl rfl rfl, isMarkovian_confounded_prod ex2M2 rfl rfl rfl,
    isMarkovian_confounded_prod ex2M2Perturbed rfl rfl rfl,
    isMarkovian_sfm_prod ex2M3 rfl rfl rfl rfl, isMarkovian_sfm_prod ex2M4 rfl rfl rfl rfl,
    isMarkovian_sfm_prod ex2M4Perturbed rfl rfl rfl rfl⟩
theorem ex2M1_strTESEZero : ex2M1.StrTESEZero := Or.inr ⟨fun uX ↦ decide (uX.1 < 5), fun _ _ ↦ rfl⟩
theorem ex2M2_strTESEZero : ex2M2.StrTESEZero :=
  Or.inl ⟨fun x _ ↦ boolIndicator x, fun z _ ↦ boolIndicator z, fun _ _ _ ↦ rfl⟩
private theorem not_strTESEZero_of_witness
    {M : ConfoundedSCM (Bool × Fin 10) Bool Bool Bool (Fin 10) Unit}
    (hfY : M.fY true true () - M.fY false true () ≠ M.fY true false () - M.fY false false ())
    (hfX : M.fX false ⟨5, by omega⟩ ≠ M.fX true ⟨5, by omega⟩) : ¬ M.StrTESEZero := fun h ↦
  h.elim (fun hNo ↦
    hfY ((M.noFXZInteraction_iff_crossDiff_eq_zero.mp hNo) false true false true ()))
    fun ⟨_, hgX⟩ ↦ hfX ((hgX false ⟨5, by omega⟩).trans (hgX true ⟨5, by omega⟩).symm)
theorem not_ex2M2Perturbed_strTESEZero : ¬ ex2M2Perturbed.StrTESEZero :=
  not_strTESEZero_of_witness (by norm_num [ex2M2Perturbed]) (by decide)
theorem ex2M3_strDEIEZero : ex2M3.StrDEIEZero :=
  Or.inr ⟨fun _ uW ↦ decide (uW.1 < 5), fun _ _ _ ↦ rfl⟩
theorem ex2M4_strDEIEZero : ex2M4.StrDEIEZero :=
  Or.inl ⟨fun x _ _ ↦ boolIndicator x, fun _ w _ ↦ boolIndicator w, fun _ _ _ _ ↦ rfl⟩
theorem not_ex2M4Perturbed_strDEIEZero : ¬ ex2M4Perturbed.StrDEIEZero := fun h ↦ h.elim
  (fun hNo ↦ by
    have h0 := (ex2M4Perturbed.noFXWInteraction_iff_strDEIEDiff_eq_zero.mp hNo) false true ()
      false true ()
    norm_num [StandardFairnessModel.strDEIEDiff_def, ex2M4Perturbed] at h0)
  fun ⟨_, hgW⟩ ↦ absurd ((hgW false () ⟨5, by omega⟩).trans (hgW true () ⟨5, by omega⟩).symm)
    (by decide)
private noncomputable def boolFin10Avg (P : Bool × Fin 10 → Prop) [DecidablePred P]
    (Y : Bool × Fin 10 → ℝ) : ℝ :=
  (∑ z : Bool, ∑ u : Fin 10, if P (z, u) then (1 : ℝ) else 0)⁻¹ *
    ∑ z : Bool, ∑ u : Fin 10, if P (z, u) then Y (z, u) else 0
private theorem xTE_boolFin10 (M : ConfoundedSCM (Bool × Fin 10) Bool Bool Bool (Fin 10) Unit)
    (xz : Bool) : M.xTE bernoulliFin10Measure false true xz =
      boolFin10Avg (fun ω ↦ M.obsX ω = xz) (fun ω ↦ M.poY true ω - M.poY false ω) := by
  rw [ConfoundedSCM.xTE_def, ← condExpEvent_sub]
  exact condExpEvent_prod_finiteUniform _ (fun ω ↦ M.obsX ω = xz)
/-- For `ex2M2Perturbed`, `xTE` equals `17 / 11` and `13 / 9`, giving `xTESE = 10 / 99`. -/
theorem ex2M2Perturbed_xTESE_eq :
    ex2M2Perturbed.xTE bernoulliFin10Measure false true true = 17 / 11 ∧
      ex2M2Perturbed.xTE bernoulliFin10Measure false true false = 13 / 9 ∧
      ex2M2Perturbed.xTESE bernoulliFin10Measure false true = 10 / 99 := by
  have h (xz : Bool) : ex2M2Perturbed.xTE bernoulliFin10Measure false true xz =
      if xz then 17 / 11 else 13 / 9 := by
    rw [xTE_boolFin10]; cases xz <;>
      · simp only [boolFin10Avg, Fintype.sum_bool, sum_fin10, ex2M2Perturbed,
          ConfoundedSCM.obsX_apply, ConfoundedSCM.obsZ_apply, ConfoundedSCM.poY_apply, id_eq]
        norm_num
  exact ⟨h true, h false, by rw [ConfoundedSCM.xTESE_eq_xTE_sub_xTE, h true, h false]; norm_num⟩
/-- `appCTESESCM` (`X ~ Bern(0.5 + 0.2 Z)`) is Markovian with `xTESE = 5 / 24 ≠ 0`. -/
theorem appCTESESCM_xTESE_eq :
    appCTESESCM.IsMarkovian bernoulliFin10Measure ∧ ¬ appCTESESCM.StrTESEZero ∧
      appCTESESCM.xTESE bernoulliFin10Measure false true = 5 / 24 ∧
      appCTESESCM.xTESE bernoulliFin10Measure false true ≠ 0 := by
  refine ⟨isMarkovian_confounded_prod appCTESESCM rfl rfl rfl,
    not_strTESEZero_of_witness (by norm_num [appCTESESCM]) (by decide), ?_⟩
  have hval : appCTESESCM.xTESE bernoulliFin10Measure false true = 5 / 24 := by
    rw [ConfoundedSCM.xTESE_eq_xTE_sub_xTE, xTE_boolFin10, xTE_boolFin10]
    simp only [boolFin10Avg, Fintype.sum_bool, sum_fin10, appCTESESCM, ConfoundedSCM.obsX_apply,
      ConfoundedSCM.obsZ_apply, ConfoundedSCM.poY_apply, id_eq]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩
/-- For `ex2M4Perturbed`, `¬ StrDEIEZero` holds and `xDEIE = 1 / 10 ≠ 0` for every `x`. -/
theorem ex2M4Perturbed_xDEIE_eq (x : Bool) :
    ¬ ex2M4Perturbed.StrDEIEZero ∧
      ex2M4Perturbed.xDEIE bernoulliFin10Measure false true x = 1 / 10 ∧
      ex2M4Perturbed.xDEIE bernoulliFin10Measure false true x ≠ 0 := by
  have hval : ex2M4Perturbed.xDEIE bernoulliFin10Measure false true x = 1 / 10 := by
    rw [StandardFairnessModel.xDEIE_def, StandardFairnessModel.poExp_def,
      StandardFairnessModel.poExp_def, StandardFairnessModel.poExp_def,
      StandardFairnessModel.poExp_def, ← condExpEvent_sub, ← condExpEvent_sub, ← condExpEvent_sub]
    change condExpEvent bernoulliFin10Measure _ {ω | ex2M4Perturbed.obsX ω = x} = 1 / 10
    rw [condExpEvent_prod_finiteUniform]; cases x <;>
      · simp only [Fintype.sum_bool, sum_fin10, ex2M4Perturbed, StandardFairnessModel.obsX_apply,
          StandardFairnessModel.poYNested_apply, StandardFairnessModel.poW_apply]; norm_num
  exact ⟨not_ex2M4Perturbed_strDEIEZero, hval, by rw [hval]; norm_num⟩
/-- Product uniform measure on `Bool × Bool × Bool × Fin 10` for `rem1BinarySFM`. -/
noncomputable abbrev rem1BinaryMeasure : Measure (Bool × Bool × Bool × Fin 10) :=
  (finiteUniformMeasure Bool).prod ((finiteUniformMeasure Bool).prod bernoulliFin10Measure)
/-- Binary-outcome Markovian SFM witness separating `StrDEIEZeroProb` from `StrDEIEZero`. -/
def rem1BinarySFM :
    StandardFairnessModel (Bool × Bool × Bool × Fin 10) Bool Bool Bool Bool Bool Bool (Fin 10) :=
  ⟨fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2.1, fun ω ↦ ω.2.2.2, id, fun z uX ↦ z && uX,
    fun x _ uW ↦ x && uW, fun x z w uY ↦ boolIndicator
      (decide (uY.1 < (if x then 2 else 0) + (if z then 3 else 0) + (if w then 4 else 0)))⟩
/-- `rem1BinarySFM` has `{0, 1}`-valued outcomes and satisfies `IsMarkovian`, `StrDEIEZeroProb`,
`¬ StrDEIEZero`, `¬ FWIndepX`, `∀ x, xDEIE = 0`, `StrTESEZeroProb`, `¬ StrTESEZero`, `xTESE = 0`. -/
theorem rem1BinarySFM_witness :
    (∀ x z w ω, rem1BinarySFM.poYXZW x z w ω = 0 ∨ rem1BinarySFM.poYXZW x z w ω = 1) ∧
    rem1BinarySFM.IsMarkovian rem1BinaryMeasure ∧
    rem1BinarySFM.StrDEIEZeroProb rem1BinaryMeasure ∧ ¬ rem1BinarySFM.StrDEIEZero ∧
    ¬ rem1BinarySFM.FWIndepX ∧ (∀ x, rem1BinarySFM.xDEIE rem1BinaryMeasure false true x = 0) ∧
    rem1BinarySFM.StrTESEZeroProb rem1BinaryMeasure ∧ ¬ rem1BinarySFM.StrTESEZero ∧
    rem1BinarySFM.xTESE rem1BinaryMeasure false true = 0 := by
  have hbin (x z w) (ω) : rem1BinarySFM.poYXZW x z w ω = 0 ∨ rem1BinarySFM.poYXZW x z w ω = 1 := by
    rw [StandardFairnessModel.poYXZW_apply]; dsimp only [rem1BinarySFM]
    by_cases h : ω.2.2.2.1 < (if x then 2 else 0) + (if z then 3 else 0) + (if w then 4 else 0) <;>
      simp [h]
  have hM : rem1BinarySFM.IsMarkovian rem1BinaryMeasure := by
    refine ⟨measurable_of_finite _, measurable_of_finite _, measurable_of_finite _,
      measurable_of_finite _, measurable_of_finite _, measurable_of_finite _,
      measurable_of_finite _, measurable_of_finite _, iIndep_of_forall_univ fun g hg ↦ ?_⟩
    rcases hg 0 with ⟨A0, _, hA0⟩; rcases hg 1 with ⟨A1, _, hA1⟩
    rcases hg 2 with ⟨A2, _, hA2⟩; rcases hg 3 with ⟨A3, _, hA3⟩
    rw [show (⋂ i : Fin 4, g i) = A0 ×ˢ (A1 ×ˢ (A2 ×ˢ A3)) by
        ext ⟨_, _, _, _⟩; simp [Fin.forall_fin_succ, ← hA0, ← hA1, ← hA2, ← hA3, rem1BinarySFM],
      Fin.prod_univ_four,
      show g 0 = A0 ×ˢ Set.univ by ext ⟨_, _, _, _⟩; simp [← hA0, rem1BinarySFM],
      show g 1 = Set.univ ×ˢ (A1 ×ˢ Set.univ) by ext ⟨_, _, _, _⟩; simp [← hA1, rem1BinarySFM],
      show g 2 = Set.univ ×ˢ (Set.univ ×ˢ (A2 ×ˢ Set.univ)) by
        ext ⟨_, _, _, _⟩; simp [← hA2, rem1BinarySFM],
      show g 3 = Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ A3)) by
        ext ⟨_, _, _, _⟩; simp [← hA3, rem1BinarySFM]]
    simp only [rem1BinaryMeasure, bernoulliFin10Measure, Measure.prod_prod, measure_univ, mul_one,
      one_mul, mul_assoc]
  have hRisk (x z w : Bool) : rem1BinarySFM.outcomeRisk rem1BinaryMeasure x z w =
      (2 * boolIndicator x + 3 * boolIndicator z + 4 * boolIndicator w) / 10 := by
    rw [StandardFairnessModel.outcomeRisk_def]
    change (∫ ω, rem1BinarySFM.fY x z w ω.2.2.2 ∂rem1BinaryMeasure) = _
    rw [rem1BinaryMeasure, bernoulliFin10Measure]
    simp only [integral_prod _ Integrable.of_finite, integral_const, probReal_univ, one_smul]
    rw [integral_fintype Integrable.of_finite]
    have hs (u : Fin 10) : (finiteUniformMeasure (Fin 10)).real {u} = (10 : ℝ)⁻¹ := by
      rw [measureReal_def, finiteUniformMeasure_singleton]; norm_num
    simp only [hs, smul_eq_mul, sum_fin10]; cases x <;> cases z <;> cases w <;>
      norm_num [rem1BinarySFM]
  have hDEIEProb : rem1BinarySFM.StrDEIEZeroProb rem1BinaryMeasure :=
    Or.inl ⟨fun x z ↦ (2 * boolIndicator x + 3 * boolIndicator z) / 10,
      fun _ w ↦ 4 * boolIndicator w / 10,
      fun x z w ↦ by rw [StandardFairnessModel.outcomeProb_def, hRisk]; ring⟩
  have hTESEProb : rem1BinarySFM.StrTESEZeroProb rem1BinaryMeasure :=
    Or.inl ⟨fun x uW ↦ (2 * boolIndicator x + 4 * boolIndicator (x && uW)) / 10,
      fun z _ ↦ 3 * boolIndicator z / 10,
      fun x z uW ↦ by rw [hRisk]; dsimp only [rem1BinarySFM]; ring⟩
  have hnotFW : ¬ rem1BinarySFM.FWIndepX := fun ⟨_, hgW⟩ ↦
    absurd ((hgW false false true).trans (hgW true false true).symm) (by decide)
  have hnotDEIE : ¬ rem1BinarySFM.StrDEIEZero := fun hS ↦ hS.elim (fun hNo ↦ by
    have h := (rem1BinarySFM.noFXWInteraction_iff_strDEIEDiff_eq_zero.mp hNo)
      false true false false true ⟨5, by omega⟩
    norm_num [StandardFairnessModel.strDEIEDiff_def, rem1BinarySFM] at h) hnotFW
  have hnotTESE : ¬ rem1BinarySFM.StrTESEZero := fun hS ↦ hS.elim (fun hNo ↦ by
    have h := (rem1BinarySFM.toConfoundedSCM.noFXZInteraction_iff_crossDiff_eq_zero.mp hNo)
      false true false true (false, ⟨4, by omega⟩)
    change (1 : ℝ) - 0 = 0 - 0 at h; norm_num at h) fun ⟨_, hgX⟩ ↦
      absurd ((hgX false true).trans (hgX true true).symm) (by decide)
  have hsing_ne (a b c : Bool) : rem1BinaryMeasure {(a, b, c, (0 : Fin 10))} ≠ 0 := by
    rw [show ({(a, b, c, (0 : Fin 10))} : Set (Bool × Bool × Bool × Fin 10)) =
        {a} ×ˢ ({b} ×ˢ ({c} ×ˢ {0})) by ext ⟨_, _, _, _⟩; simp [Prod.ext_iff],
      rem1BinaryMeasure, bernoulliFin10Measure, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, finiteUniformMeasure_singleton, finiteUniformMeasure_singleton,
      finiteUniformMeasure_singleton, finiteUniformMeasure_singleton]; norm_num
  have hx (b : Bool) : rem1BinaryMeasure (rem1BinarySFM.eventX b) ≠ 0 := fun h0 ↦
    hsing_ne b b false (measure_mono_null (by cases b <;> exact Set.singleton_subset_iff.mpr rfl)
      h0)
  exact ⟨hbin, hM, hDEIEProb, hnotDEIE, hnotFW,
    fun x ↦ rem1BinarySFM.xDEIE_eq_zero_of_strDEIEZeroProb hM Integrable.of_finite
      Integrable.of_finite Integrable.of_finite Integrable.of_finite hDEIEProb,
    hTESEProb, hnotTESE, rem1BinarySFM.xTESE_eq_zero_of_strTESEZeroProb hM (hx false) (hx true)
      Integrable.of_finite Integrable.of_finite hTESEProb⟩
end Papers.arxiv_2411_08861
