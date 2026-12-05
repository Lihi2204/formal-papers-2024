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

public import Papers.arxiv_2411_08861.Granular
public import Papers.arxiv_2411_08861.InteractionAnalysis
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Group.Measure

/-!
# Granular Interaction Examples, Population Granularity, and Synthetic SCMs

Formalizes Section 4 Example 5 (`\label{ex:de-se-ia}`, printed symmetric vs. repaired shifted-mean
Gaussian models), Section 4.1 Population Granularity (Eqs. (56)--(57), `xzwyDEIE`, Example 6
`\label{ex:de-ie-granularity}`), the six Appendix C witness SCMs (`A5StructuralAdmissibility.tex`),
and the five 3D synthetic SCMs $\mathcal{M}_1$--$\mathcal{M}_5$ of Table 2
(`\label{tab:synthetic-ias}`, `A3Experiments.tex`) from Drago Plečko, *Interaction Testing in
Variation Analysis* (`arXiv:2411.08861v1`), under standard Lean axioms.
-/

@[expose] public section
namespace Papers.arxiv_2411_08861
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Measurability Helpers and Section 4, Example 5 (`\label{ex:de-se-ia}`, Erratum #2) -/
private theorem measurable_decide_lt {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun a ↦ decide (f a < g a)) := by
  rw [show (fun a ↦ decide (f a < g a)) = fun a ↦ if f a < g a then true else false by
    ext a; by_cases h : f a < g a <;> simp [h]]
  exact Measurable.ite (measurableSet_lt hf hg) measurable_const measurable_const
private theorem measurable_expit : Measurable expit := by
  rw [show expit = fun a ↦ Real.exp a / (1 + Real.exp a) from funext expit_def]
  fun_prop
private local instance instIsProbRestrictIcc01 :
    IsProbabilityMeasure (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) where
  measure_univ := by simp [Real.volume_Icc]
private theorem measurable_quadFY {ZVal : Type*} [MeasurableSpace ZVal] :
    Measurable (fun p : Bool × ZVal × ℝ × Unit ↦
      p.2.2.1 + boolIndicator p.1 * p.2.2.1 ^ 2) :=
  measurable_snd.snd.fst.add (((measurable_of_finite boolIndicator).comp measurable_fst).mul
    (measurable_snd.snd.fst.pow_const 2))
private theorem xDE_quadOutcome_eq {Ω ZVal UZ UX UW : Type*} [MeasurableSpace Ω]
    (M : StandardFairnessModel Ω ZVal Bool ℝ UZ UX UW Unit) {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hfY : ∀ x z w u, M.fY x z w u = w + boolIndicator x * w ^ 2)
    (hW : MemLp (M.poW false) 2 μ) {x : Bool} (hm : MeasurableSet (M.eventX x)) :
    M.xDE μ false true x = ⨍ ω in M.eventX x, M.poW false ω ^ 2 ∂μ := by
  have hi0 : IntegrableOn (M.poY false) (M.eventX x) μ := (show M.poY false = M.poW false by
    ext ω; simp [StandardFairnessModel.poY_apply, hfY]) ▸
      (hW.integrable one_le_two).integrableOn
  have hi1 : IntegrableOn (M.poYNested true false) (M.eventX x) μ :=
    (show M.poYNested true false = fun ω ↦ M.poW false ω + M.poW false ω ^ 2 by
      ext ω; simp [StandardFairnessModel.poYNested_apply, hfY]) ▸
      ((hW.integrable one_le_two).add hW.integrable_sq).integrableOn
  change M.poExp μ true false x - M.poExp μ false false x = _
  rw [StandardFairnessModel.poExp_def, StandardFairnessModel.poExp_def,
    StandardFairnessModel.poYNested_self, ← condExpEvent_sub_of_integrableOn hm hi1 hi0,
    condExpEvent_eq_setAverage _ _ hm]
  exact setAverage_congr_fun hm (Filter.Eventually.of_forall fun ω _ ↦ by
    simp [StandardFairnessModel.poYNested_apply, StandardFairnessModel.poY_apply, hfY])
private theorem isMarkovian_ex5_prod {UZ : Type*} [MeasurableSpace UZ]
    (μZ : Measure UZ) [IsProbabilityMeasure μZ]
    (M : StandardFairnessModel (UZ × ℝ × ℝ) ℝ Bool ℝ UZ ℝ ℝ Unit)
    (huZ : M.uZ = Prod.fst) (huX : M.uX = fun ω ↦ ω.2.1) (huW : M.uW = fun ω ↦ ω.2.2)
    (huY : M.uY = fun _ ↦ ()) (hfZ : Measurable M.fZ)
    (hfX : Measurable (Function.uncurry M.fX)) (hfW : M.fW = fun _ z uW ↦ uW + z)
    (hfY : M.fY = fun x _ w _ ↦ w + boolIndicator x * w ^ 2) :
    M.IsMarkovian
      (μZ.prod ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod (gaussianReal 0 1))) := by
  refine ⟨huZ ▸ measurable_fst, huX ▸ measurable_snd.fst, huW ▸ measurable_snd.snd,
    huY ▸ measurable_const, hfZ, hfX, hfW ▸ measurable_snd.snd.add measurable_snd.fst,
    hfY ▸ measurable_quadFY, iIndep_of_forall_univ fun g hg ↦ ?_⟩
  rw [show (⋂ i : Fin 4, g i) = (g 0 ∩ (g 1 ∩ g 2)) ∩ g 3 by ext; simp only [Set.mem_iInter,
    Fin.forall_fin_succ, IsEmpty.forall_iff, Set.mem_inter_iff]; tauto, Fin.prod_univ_four]
  rcases measurableSet_comap_const_unit (comap_congr huY (hg 3)) with h3 | h3; · simp [h3]
  rcases comap_congr huZ (hg 0) with ⟨A, _, hg0⟩; rcases comap_congr huX (hg 1) with ⟨B, _, hg1⟩
  rcases comap_congr huW (hg 2) with ⟨C, _, hg2⟩
  rw [← hg0, ← hg1, ← hg2, h3, Set.inter_univ,
    show Prod.fst ⁻¹' A ∩ ((fun ω : UZ × ℝ × ℝ ↦ ω.2.1) ⁻¹' B ∩
      (fun ω : UZ × ℝ × ℝ ↦ ω.2.2) ⁻¹' C) = A ×ˢ (B ×ˢ C) from rfl,
    show (Prod.fst : UZ × ℝ × ℝ → UZ) ⁻¹' A = A ×ˢ (Set.univ : Set (ℝ × ℝ)) by
      ext ⟨_, _, _⟩; simp,
    show (fun ω : UZ × ℝ × ℝ ↦ ω.2.1) ⁻¹' B =
      (Set.univ : Set UZ) ×ˢ (B ×ˢ (Set.univ : Set ℝ)) by ext ⟨_, _, _⟩; simp,
    show (fun ω : UZ × ℝ × ℝ ↦ ω.2.2) ⁻¹' C =
      (Set.univ : Set UZ) ×ˢ ((Set.univ : Set ℝ) ×ˢ C) by ext ⟨_, _, _⟩; simp]
  simp [Measure.prod_prod, mul_assoc]
private theorem not_ex5_strDESEZero {UZ : Type*}
    (M : StandardFairnessModel (UZ × ℝ × ℝ) ℝ Bool ℝ UZ ℝ ℝ Unit) (c : ℝ)
    (hfX : M.fX = fun z uX ↦ decide (uX < expit (z - c)))
    (hfW : M.fW = fun _ z uW ↦ uW + z)
    (hfY : M.fY = fun x _ w _ ↦ w + boolIndicator x * w ^ 2) : ¬ M.StrDESEZero
  | Or.inl ⟨gX, hgX⟩ => by
      have hneg : M.fX (c - 1) (1 / 2) = false := by
        rw [hfX]; simp only [sub_sub_cancel_left, expit_def, decide_eq_false_iff_not, not_lt]
        rw [div_le_iff₀ (by positivity)]
        linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
      have hpos : M.fX (c + 1) (1 / 2) = true := by
        rw [hfX]; simp only [add_sub_cancel_left, expit_def, decide_eq_true_eq]
        rw [lt_div_iff₀ (by positivity)]
        linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
      exact Bool.false_ne_true
        (hneg ▸ hpos ▸ (hgX (c - 1) (1 / 2)).trans (hgX (c + 1) (1 / 2)).symm)
  | Or.inr (Or.inl ⟨⟨_, hgW⟩, _⟩) => one_ne_zero (α := ℝ) (by
      have h := (hgW false 1 0).trans (hgW false 0 0).symm
      rw [hfW] at h; simp at h)
  | Or.inr (Or.inr hAdd) => by
      have h := (M.fYXAdditive_iff_crossDiff_eq_zero.mp hAdd) false true 0 0 0 1 ()
      rw [hfY] at h; norm_num [boolIndicator_false, boolIndicator_true] at h
/-- Product measure `𝒩(0, 1) ⊗ (Unif[0, 1] ⊗ 𝒩(0, 1))` for the printed Example 5 model. -/
noncomputable abbrev ex5PrintedMeasure : Measure (ℝ × ℝ × ℝ) :=
  (gaussianReal 0 1).prod ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod (gaussianReal 0 1))
/-- **Example 5 (Printed Gaussian Model)**: SFM on `ℝ × ℝ × ℝ` with
$Z = \varepsilon_z$, $X = \mathbf{1}(U_X < \mathrm{expit}(Z))$, $W = \varepsilon_w + Z$,
$Y = W + X W^2$. -/
noncomputable def ex5PrintedSFM : StandardFairnessModel (ℝ × ℝ × ℝ) ℝ Bool ℝ ℝ ℝ ℝ Unit :=
  ⟨fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2, fun _ ↦ (), id,
    fun z uX ↦ decide (uX < expit z), fun _ z uW ↦ uW + z,
    fun x _ w _ ↦ w + boolIndicator x * w ^ 2⟩
/-- `ex5PrintedSFM` is Markovian under `ex5PrintedMeasure`. -/
theorem ex5PrintedSFM_isMarkovian : ex5PrintedSFM.IsMarkovian ex5PrintedMeasure :=
  isMarkovian_ex5_prod (gaussianReal 0 1) ex5PrintedSFM rfl rfl rfl rfl measurable_id
    (measurable_decide_lt measurable_snd (measurable_expit.comp measurable_fst)) rfl rfl
/-- Structural `DE-SE` interaction is active (`¬ StrDESEZero`) in `ex5PrintedSFM`. -/
theorem not_ex5PrintedSFM_strDESEZero : ¬ ex5PrintedSFM.StrDESEZero :=
  not_ex5_strDESEZero ex5PrintedSFM 0 (by ext z uX; simp [ex5PrintedSFM]) rfl rfl
private def ex5Reflect : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  Prod.map Neg.neg (Prod.map (fun u : ℝ ↦ 1 - u) Neg.neg)
private theorem ex5PrintedMeasure_map_reflect :
    ex5PrintedMeasure.map ex5Reflect = ex5PrintedMeasure := by
  have hunif : (Measure.restrict volume (Set.Icc (0 : ℝ) 1)).map (fun u : ℝ ↦ 1 - u) =
      Measure.restrict volume (Set.Icc (0 : ℝ) 1) := by
    conv_lhs => rw [← show (fun u : ℝ ↦ 1 - u) ⁻¹' Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 by
      ext; simp only [Set.mem_preimage, Set.mem_Icc]; exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith,
        by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩]
    rw [← Measure.restrict_map (by fun_prop) measurableSet_Icc,
      show (fun u : ℝ ↦ 1 - u) = (fun u : ℝ ↦ 1 + u) ∘ Neg.neg by ext; simp [sub_eq_add_neg],
      ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_neg_eq_self, map_add_left_eq_self]
  have hm1 : Measurable (fun u : ℝ ↦ 1 - u) := measurable_const.sub measurable_id
  unfold ex5PrintedMeasure ex5Reflect
  rw [← Measure.map_prod_map _ _ measurable_neg (hm1.prodMap measurable_neg),
    ← Measure.map_prod_map _ _ hm1 measurable_neg, gaussianReal_map_neg, neg_zero, hunif]
private theorem ex5Reflect_preimage_eventX_true_ae :
    ex5Reflect ⁻¹' ex5PrintedSFM.eventX true =ᵐ[ex5PrintedMeasure] ex5PrintedSFM.eventX false := by
  have hbd : ex5PrintedMeasure {ω : ℝ × ℝ × ℝ | ω.2.1 = expit ω.1} = 0 := by
    have hm_eq : MeasurableSet {ω : ℝ × ℝ × ℝ | ω.2.1 = expit ω.1} :=
      measurableSet_eq_fun measurable_snd.fst (measurable_expit.comp measurable_fst)
    rw [ex5PrintedMeasure, Measure.prod_apply hm_eq]
    convert lintegral_zero (μ := gaussianReal 0 1) with z
    have h0 : Measure.restrict volume (Set.Icc (0 : ℝ) 1) {expit z} = 0 :=
      le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans (by simp))
    rw [show Prod.mk z ⁻¹' {ω : ℝ × ℝ × ℝ | ω.2.1 = expit ω.1} =
      ({expit z} : Set ℝ) ×ˢ (Set.univ : Set ℝ) by ext ⟨_, _⟩; simp,
      Measure.prod_prod, h0, zero_mul]
  have hsig (z : ℝ) : 1 - expit (-z) = expit z := by rw [expit_neg, sub_sub_cancel]
  have hiff (ω) : ω ∈ ex5Reflect ⁻¹' ex5PrintedSFM.eventX true ↔ expit ω.1 < ω.2.1 := by
    change decide (1 - ω.2.1 < expit (-ω.1)) = true ↔ _
    rw [decide_eq_true_eq, ← hsig ω.1]; exact ⟨by intro; linarith, by intro; linarith⟩
  have hiff0 (ω) : ω ∈ ex5PrintedSFM.eventX false ↔ expit ω.1 ≤ ω.2.1 := by
    change decide (ω.2.1 < expit ω.1) = false ↔ _; rw [decide_eq_false_iff_not, not_lt]
  exact ae_eq_set.mpr ⟨measure_mono_null (fun ω ⟨h1, h2⟩ ↦ h2 ((hiff0 ω).mpr ((hiff ω).mp h1).le))
    measure_empty, measure_mono_null (fun ω ⟨h1, h2⟩ ↦ le_antisymm
      (not_lt.mp fun hlt ↦ h2 ((hiff ω).mpr hlt)) ((hiff0 ω).mp h1)) hbd⟩
/-- **Erratum #2**: in `ex5PrintedSFM`, reflection symmetry
$(Z, U_X, \varepsilon_w) \mapsto (-Z, 1 - U_X, -\varepsilon_w)$ forces `x-DE-SE = 0` (`≠ 1`). -/
theorem ex5PrintedSFM_xDESE_eq_zero : ex5PrintedSFM.xDESE ex5PrintedMeasure false true = 0 ∧
    ex5PrintedSFM.xDESE ex5PrintedMeasure false true ≠ 1 := by
  have hm (x : Bool) : MeasurableSet (ex5PrintedSFM.eventX x) :=
    ex5PrintedSFM_isMarkovian.measurable_obsX (measurableSet_singleton x)
  have hrefl_meas : Measurable ex5Reflect :=
    measurable_neg.prodMap ((measurable_const.sub measurable_id).prodMap measurable_neg)
  have hsym (f : ℝ × ℝ × ℝ → ℝ) (hf : Measurable f) (hinv : ∀ ω, f (ex5Reflect ω) = f ω) :
      (∫ ω in ex5PrintedSFM.eventX true, f ω ∂ex5PrintedMeasure) =
        ∫ ω in ex5PrintedSFM.eventX false, f ω ∂ex5PrintedMeasure := by
    conv_lhs => rw [← ex5PrintedMeasure_map_reflect]
    rw [setIntegral_map (hm true) hf.aestronglyMeasurable hrefl_meas.aemeasurable]
    simp_rw [hinv]
    exact setIntegral_congr_set ex5Reflect_preimage_eventX_true_ae
  have hm_eq := hsym (fun _ ↦ 1) measurable_const fun _ ↦ rfl
  rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hm_eq
  have hW_lp : MemLp (ex5PrintedSFM.poW false) 2 ex5PrintedMeasure :=
    (show ex5PrintedSFM.poW false = fun ω : ℝ × ℝ × ℝ ↦ ω.2.2 + ω.1 from rfl) ▸
      (((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_snd
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1))).comp_snd (gaussianReal 0 1)).add
        ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_fst _)
  have hint_eq := hsym (fun y ↦ ex5PrintedSFM.poW false y ^ 2)
    ((measurable_snd.snd.add measurable_fst).pow_const 2) fun ω ↦ by
      simp [StandardFairnessModel.poW_apply, StandardFairnessModel.obsZ_apply, ex5PrintedSFM,
        ex5Reflect]; ring
  have hval : ex5PrintedSFM.xDESE ex5PrintedMeasure false true = 0 := by
    rw [ex5PrintedSFM.xDESE_eq_xDE_sub,
      xDE_quadOutcome_eq ex5PrintedSFM (fun _ _ _ _ ↦ rfl) hW_lp (hm true),
      xDE_quadOutcome_eq ex5PrintedSFM (fun _ _ _ _ ↦ rfl) hW_lp (hm false),
      setAverage_eq, setAverage_eq, hm_eq, hint_eq, sub_self]
  exact ⟨hval, by rw [hval]; norm_num⟩
/-- Product measure `(Bern(0.5) ⊗ 𝒩(0, 1)) ⊗ (Unif[0, 1] ⊗ 𝒩(0, 1))` for the repaired Example 5
model. -/
noncomputable abbrev ex5RepairedMeasure : Measure ((Bool × ℝ) × ℝ × ℝ) :=
  ((finiteUniformMeasure Bool).prod (gaussianReal 0 1)).prod
    ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod (gaussianReal 0 1))
/-- **Example 5 (Repaired Shifted-Mean Gaussian Model)**: SFM on
`(Bool × ℝ) × ℝ × ℝ` with $Z = \mathbf{1}(B) + \varepsilon_z \sim \frac{1}{2}\mathcal{N}(0, 1) +
\frac{1}{2}\mathcal{N}(1, 1)$, $X = \mathbf{1}(U_X < \mathrm{expit}(Z - 1/2))$,
$W = \varepsilon_w + Z$, and $Y = W + X W^2$. -/
noncomputable def ex5RepairedSFM :
    StandardFairnessModel ((Bool × ℝ) × ℝ × ℝ) ℝ Bool ℝ (Bool × ℝ) ℝ ℝ Unit :=
  ⟨fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2, fun _ ↦ (),
    fun p ↦ boolIndicator p.1 + p.2, fun z uX ↦ decide (uX < expit (z - 1 / 2)),
    fun _ z uW ↦ uW + z, fun x _ w _ ↦ w + boolIndicator x * w ^ 2⟩
/-- `ex5RepairedSFM` is Markovian under `ex5RepairedMeasure`. -/
theorem ex5RepairedSFM_isMarkovian : ex5RepairedSFM.IsMarkovian ex5RepairedMeasure :=
  isMarkovian_ex5_prod ((finiteUniformMeasure Bool).prod (gaussianReal 0 1)) ex5RepairedSFM
    rfl rfl rfl rfl (((measurable_of_finite boolIndicator).comp measurable_fst).add measurable_snd)
    (measurable_decide_lt measurable_snd
      (measurable_expit.comp (measurable_fst.sub measurable_const))) rfl rfl
/-- Structural `DE-SE` interaction is active (`¬ StrDESEZero`) in `ex5RepairedSFM`. -/
theorem not_ex5RepairedSFM_strDESEZero : ¬ ex5RepairedSFM.StrDESEZero :=
  not_ex5_strDESEZero ex5RepairedSFM (1 / 2) rfl rfl rfl
private theorem integral_quad_gaussianReal_zero_one (a b : ℝ) :
    (∫ x : ℝ, (a + b * x) + x ^ 2 ∂gaussianReal 0 1) = a + 1 := by
  have hid : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h1 : Integrable (fun x : ℝ ↦ a + b * x) (gaussianReal 0 1) :=
    (integrable_const a).add (hid.const_mul b)
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  rw [integral_add h1 hsq, integral_add (integrable_const a) (hid.const_mul b), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_id_gaussianReal, mul_zero,
    add_zero]; linarith [show (∫ x, x ^ 2 ∂gaussianReal 0 1) = 1 by simpa using hv]
private theorem integral_indicator_decide_lt_Icc01 (x : Bool) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (∫ uX, ({uX : ℝ | decide (uX < c) = x}).indicator (fun _ ↦ (1 : ℝ)) uX
      ∂Measure.restrict volume (Set.Icc (0 : ℝ) 1)) = if x then c else 1 - c := by
  let μU := Measure.restrict volume (Set.Icc (0 : ℝ) 1)
  have hm (b : Bool) : MeasurableSet {uX : ℝ | decide (uX < c) = b} :=
    measurable_decide_lt measurable_id measurable_const (measurableSet_singleton b)
  have htrue : μU.real {uX : ℝ | decide (uX < c) = true} = c := by
    have hset : {uX : ℝ | decide (uX < c) = true} ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 c := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, decide_eq_true_eq, Set.mem_Icc,
        Set.mem_Ico]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩
    rw [measureReal_def, Measure.restrict_apply (hm true), hset, ← measureReal_def,
      Real.volume_real_Ico_of_le hc0.le, sub_zero]
  rw [integral_indicator (hm x), setIntegral_const, smul_eq_mul, mul_one]
  cases x
  · rw [show {uX : ℝ | decide (uX < c) = false} = {uX : ℝ | decide (uX < c) = true}ᶜ by
      ext u; simp, probReal_compl_eq_one_sub (hm true), htrue]; rfl
  · exact htrue
private theorem gaussianPDFReal_zero_one_mul_expit (z : ℝ) :
    gaussianPDFReal 0 1 z * expit (z - 1 / 2) =
      gaussianPDFReal 0 1 (z - 1) * (1 - expit (z - 1 / 2)) := by
  have hexp : Real.exp (-((z - 1 - 0) ^ 2) / (2 * (1 : ℝ≥0))) =
      Real.exp (z - 1 / 2) * Real.exp (-((z - 0) ^ 2) / (2 * (1 : ℝ≥0))) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [gaussianPDFReal_def, one_sub_expit, expit_def]
  dsimp only; rw [hexp]
  have hd : 1 + Real.exp (z - 1 / 2) ≠ 0 := by linarith [Real.exp_pos (z - 1 / 2)]
  field_simp [hd]
private theorem integral_expit_mul_gaussianReal_zero_one (K : ℝ → ℝ) :
    (∫ ε, expit (0 + ε - 1 / 2) * K (0 + ε) ∂gaussianReal 0 1) =
      ∫ ε, (1 - expit (1 + ε - 1 / 2)) * K (1 + ε) ∂gaussianReal 0 1 := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  have hpt (z : ℝ) : gaussianPDFReal 0 1 z • (expit (0 + z - 1 / 2) * K (0 + z)) =
      gaussianPDFReal 0 1 (z - 1) • ((1 - expit (z - 1 / 2)) * K z) := by
    simp only [zero_add, smul_eq_mul, ← mul_assoc, gaussianPDFReal_zero_one_mul_expit]
  simp_rw [hpt]
  rw [← integral_add_right_eq_self (μ := volume)
    (fun z ↦ gaussianPDFReal 0 1 (z - 1) • ((1 - expit (z - 1 / 2)) * K z)) 1]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ε ↦ by simp [add_comm ε 1])
private theorem setIntegral_eventX_ex5Repaired (x : Bool) (G : ℝ → ℝ → ℝ) (K : ℝ → ℝ)
    (hGK : ∀ z, (∫ uW, G z uW ∂gaussianReal 0 1) = K z)
    (hK : ∀ c : ℝ, Integrable (fun ε ↦ K (c + ε)) (gaussianReal 0 1))
    (hInt : Integrable (fun ω : (Bool × ℝ) × ℝ × ℝ ↦ G (ex5RepairedSFM.obsZ ω) ω.2.2)
      ex5RepairedMeasure) :
    (∫ ω in ex5RepairedSFM.eventX x, G (ex5RepairedSFM.obsZ ω) ω.2.2 ∂ex5RepairedMeasure) =
      (1 / 2 : ℝ) * ∫ ε, K (boolIndicator x + ε) ∂gaussianReal 0 1 := by
  let γ := gaussianReal 0 1
  let μU := Measure.restrict volume (Set.Icc (0 : ℝ) 1)
  have hm : MeasurableSet (ex5RepairedSFM.eventX x) :=
    ex5RepairedSFM_isMarkovian.measurable_obsX (measurableSet_singleton x)
  let F : (Bool × ℝ) × ℝ × ℝ → ℝ :=
    (ex5RepairedSFM.eventX x).indicator fun ω ↦ G (ex5RepairedSFM.obsZ ω) ω.2.2
  have hF : Integrable F ex5RepairedMeasure := hInt.indicator hm
  have hinner (b : Bool) (ε : ℝ) : (∫ q, F ((b, ε), q) ∂μU.prod γ) =
      (if x then expit (boolIndicator b + ε - 1 / 2) else 1 - expit (boolIndicator b + ε - 1 / 2)) *
        K (boolIndicator b + ε) := by
    let z := boolIndicator b + ε
    have hsplit : (fun q : ℝ × ℝ ↦ F ((b, ε), q)) = fun q ↦
        ({uX : ℝ | decide (uX < expit (z - 1 / 2)) = x}).indicator (fun _ ↦ (1 : ℝ)) q.1 *
          G z q.2 := by
      ext ⟨uX, uW⟩
      have hmem : ((b, ε), (uX, uW)) ∈ ex5RepairedSFM.eventX x ↔
          decide (uX < expit (z - 1 / 2)) = x := Iff.rfl
      by_cases h : decide (uX < expit (z - 1 / 2)) = x
      · change F ((b, ε), (uX, uW)) =
          ({uX : ℝ | decide (uX < expit (z - 1 / 2)) = x}).indicator (fun _ ↦ (1 : ℝ)) uX * G z uW
        rw [Set.indicator_of_mem h, one_mul]; exact Set.indicator_of_mem (hmem.mpr h) _
      · change F ((b, ε), (uX, uW)) =
          ({uX : ℝ | decide (uX < expit (z - 1 / 2)) = x}).indicator (fun _ ↦ (1 : ℝ)) uX * G z uW
        rw [Set.indicator_of_notMem h, zero_mul]
        exact Set.indicator_of_notMem (mt hmem.mp h) _
    rw [hsplit, integral_prod_mul, integral_indicator_decide_lt_Icc01 x (expit_pos _)
      (expit_lt_one _), hGK z]
  have hs (b : Bool) : (finiteUniformMeasure Bool).real {b} = 1 / 2 := by
    rw [measureReal_def, finiteUniformMeasure_singleton]; norm_num
  have h1sub (c : ℝ) : (∫ ε, (1 - expit (c + ε - 1 / 2)) * K (c + ε) ∂γ) =
      (∫ ε, K (c + ε) ∂γ) - ∫ ε, expit (c + ε - 1 / 2) * K (c + ε) ∂γ := by
    have hi : Integrable (fun ε ↦ expit (c + ε - 1 / 2) * K (c + ε)) γ :=
      (hK c).bdd_mul ((measurable_expit.comp
        ((measurable_const.add measurable_id).sub measurable_const)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ε ↦ by
          rw [Real.norm_of_nonneg (expit_pos _).le]; exact (expit_lt_one _).le)
    rw [show (fun ε ↦ (1 - expit (c + ε - 1 / 2)) * K (c + ε)) =
      fun ε ↦ K (c + ε) - expit (c + ε - 1 / 2) * K (c + ε) by ext; ring, integral_sub (hK c) hi]
  rw [← integral_indicator hm]
  change (∫ ω, F ω ∂ex5RepairedMeasure) = _
  rw [ex5RepairedMeasure, integral_prod F hF, integral_prod _ hF.integral_prod_left]
  dsimp only [μU, γ] at hinner
  simp_rw [hinner]
  rw [integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, hs, smul_eq_mul, boolIndicator_false, boolIndicator_true]
  have hshift := integral_expit_mul_gaussianReal_zero_one K
  rcases x with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte, boolIndicator_false]; linarith [h1sub 0, hshift]
  · simp only [↓reduceIte, boolIndicator_true]; linarith [h1sub 1, hshift]
/-- **Repaired Example 5**: `xDE` is `2` and `3`, so `xDESE = 1`. -/
theorem ex5RepairedSFM_xDESE_eq_one : ex5RepairedSFM.xDE ex5RepairedMeasure false true false = 2 ∧
    ex5RepairedSFM.xDE ex5RepairedMeasure false true true = 3 ∧
    ex5RepairedSFM.xDESE ex5RepairedMeasure false true = 1 := by
  let γ := gaussianReal 0 1
  let μU := Measure.restrict volume (Set.Icc (0 : ℝ) 1)
  have hW_lp : MemLp (ex5RepairedSFM.poW false) 2 ex5RepairedMeasure :=
    (show ex5RepairedSFM.poW false = fun ω : (Bool × ℝ) × ℝ × ℝ ↦
      ω.2.2 + (boolIndicator ω.1.1 + ω.1.2) from rfl) ▸
      (((memLp_id_gaussianReal 2).comp_snd μU).comp_snd
        ((finiteUniformMeasure Bool).prod γ)).add
        ((((MemLp.of_discrete (f := boolIndicator)).comp_fst γ).comp_fst (μU.prod γ)).add
          (((memLp_id_gaussianReal 2).comp_snd (finiteUniformMeasure Bool)).comp_fst (μU.prod γ)))
  have hK2 (c : ℝ) : (∫ ε : ℝ, (c + ε) ^ 2 + 1 ∂γ) = c ^ 2 + 2 := by
    rw [show (fun ε : ℝ ↦ (c + ε) ^ 2 + 1) = fun ε ↦ ((c ^ 2 + 1) + (2 * c) * ε) + ε ^ 2 by
      ext; ring, integral_quad_gaussianReal_zero_one]; ring
  have hprob (b : Bool) : ex5RepairedMeasure.real (ex5RepairedSFM.eventX b) = 1 / 2 := by
    have h1 := setIntegral_eventX_ex5Repaired b (fun _ _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ by rw [integral_const, probReal_univ, one_smul])
      (fun _ ↦ integrable_const 1) (integrable_const 1)
    rw [setIntegral_const, smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul,
      mul_one] at h1
    exact h1
  have hnum (b : Bool) :
      (∫ ω in ex5RepairedSFM.eventX b, ex5RepairedSFM.poW false ω ^ 2 ∂ex5RepairedMeasure) =
        (1 / 2 : ℝ) * (boolIndicator b ^ 2 + 2) := by
    have hGK (z : ℝ) : (∫ uW : ℝ, (uW + z) ^ 2 ∂γ) = z ^ 2 + 1 := by
      rw [show (fun uW : ℝ ↦ (uW + z) ^ 2) = fun uW ↦ (z ^ 2 + (2 * z) * uW) + uW ^ 2 by
        ext; ring, integral_quad_gaussianReal_zero_one]
    have hK_int (c : ℝ) : Integrable (fun ε : ℝ ↦ (c + ε) ^ 2 + 1) γ :=
      (((memLp_const c).add (memLp_id_gaussianReal 2)).integrable_sq).add (integrable_const 1)
    exact (setIntegral_eventX_ex5Repaired b (fun z uW ↦ (uW + z) ^ 2) (fun z ↦ z ^ 2 + 1)
      hGK hK_int hW_lp.integrable_sq).trans (by rw [hK2])
  have hxDE (b : Bool) :
      ex5RepairedSFM.xDE ex5RepairedMeasure false true b = boolIndicator b ^ 2 + 2 := by
    have hm : MeasurableSet (ex5RepairedSFM.eventX b) :=
      ex5RepairedSFM_isMarkovian.measurable_obsX (measurableSet_singleton b)
    rw [xDE_quadOutcome_eq ex5RepairedSFM (fun _ _ _ _ ↦ rfl) hW_lp hm, setAverage_eq,
      smul_eq_mul, hprob b, hnum b]; ring
  have h0 := hxDE false; have h1 := hxDE true
  norm_num [boolIndicator_false, boolIndicator_true] at h0 h1
  exact ⟨h0, h1, by rw [ex5RepairedSFM.xDESE_eq_xDE_sub, h1, h0]; norm_num⟩

/-! ### Section 4.1: Population Granularity, Mixture Reduction, and Example 6 -/
namespace StandardFairnessModel
section PopulationGranularity
variable {Ω ZVal XVal WVal UZ UX UW UY : Type*}
  (M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY)
/-- Full observational stratum `{ω | X = x ∧ Z = z ∧ W = w ∧ Y = y}` (`4Granular.tex` line 211). -/
def eventXZWY (x : XVal) (z : ZVal) (w : WVal) (y : ℝ) : Set Ω :=
  {ω | M.obsX ω = x ∧ M.obsZ ω = z ∧ M.obsW ω = w ∧ M.obsY ω = y}
theorem eventXZWY_def (x : XVal) (z : ZVal) (w : WVal) (y : ℝ) :
    M.eventXZWY x z w y = {ω | M.obsX ω = x ∧ M.obsZ ω = z ∧ M.obsW ω = w ∧ M.obsY ω = y} := rfl
@[simp] theorem mem_eventXZWY (x : XVal) (z : ZVal) (w : WVal) (y : ℝ) (ω : Ω) :
    ω ∈ M.eventXZWY x z w y ↔ M.obsX ω = x ∧ M.obsZ ω = z ∧ M.obsW ω = w ∧ M.obsY ω = y := Iff.rfl
/-- `(x, z, w, y)`-stratum direct-indirect interaction (`4Granular.tex` line 211). -/
noncomputable def xzwyDEIE [MeasurableSpace Ω] (μ : Measure Ω) (x0 x1 x : XVal) (z : ZVal)
    (w : WVal) (y : ℝ) : ℝ := condExpEvent μ (M.unitDEIE x0 x1) (M.eventXZWY x z w y)
theorem xzwyDEIE_def [MeasurableSpace Ω] (μ : Measure Ω) (x0 x1 x : XVal) (z : ZVal)
    (w : WVal) (y : ℝ) :
    M.xzwyDEIE μ x0 x1 x z w y = condExpEvent μ (M.unitDEIE x0 x1) (M.eventXZWY x z w y) := rfl
/-- Structural admissibility of `xzwDEIE` under `StrDEIEZero`. -/
theorem xzwDEIE_eq_zero_of_strDEIEZero [MeasurableSpace Ω] (μ : Measure Ω) (x0 x1 x : XVal)
    (z : ZVal) (w : WVal) (hStr : M.StrDEIEZero) : M.xzwDEIE μ x0 x1 x z w = 0 := by
  change condExpEvent μ (M.unitDEIE x0 x1) (M.eventXZW x z w) = 0
  rw [funext (M.unitDEIE_eq_zero_of_strDEIEZero x0 x1 hStr), condExpEvent_zero]
/-- Structural admissibility of `xzwyDEIE` under `StrDEIEZero`. -/
theorem xzwyDEIE_eq_zero_of_strDEIEZero [MeasurableSpace Ω] (μ : Measure Ω) (x0 x1 x : XVal)
    (z : ZVal) (w : WVal) (y : ℝ) (hStr : M.StrDEIEZero) : M.xzwyDEIE μ x0 x1 x z w y = 0 := by
  rw [xzwyDEIE, funext (M.unitDEIE_eq_zero_of_strDEIEZero x0 x1 hStr), condExpEvent_zero]
section MarkovianMixture
variable {M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY} [MeasurableSpace Ω]
  [MeasurableSpace ZVal] [MeasurableSingletonClass ZVal] [MeasurableSpace XVal]
  [MeasurableSingletonClass XVal] [MeasurableSpace WVal] [MeasurableSpace UZ] [MeasurableSpace UX]
  [MeasurableSpace UW] [MeasurableSpace UY] {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- Conditional ignorability reduction `zxDEIE = zDEIE` on `μ (M.eventXZ x z) ≠ 0`. -/
theorem zxDEIE_eq_zDEIE (hM : M.IsMarkovian μ) {x0 x1 x : XVal} {z : ZVal}
    (hxz : μ (M.eventXZ x z) ≠ 0) : M.zxDEIE μ x0 x1 x z = M.zDEIE μ x0 x1 z := by
  let gz : Ω → ℝ := fun ω ↦ M.strDEIEDiff x0 x1 z (M.fW x0 z (M.uW ω)) (M.fW x1 z (M.uW ω)) (M.uY ω)
  have hgz : Measurable[⨆ i ∈ ({2, 3} : Set (Fin 4)), M.exogMeasurableSpace i] gz := by
    have hfW := hM.measurable_fW; have hfY := hM.measurable_fY
    have huW := hM.measurable_uW_biSup (S := {2, 3}) (by simp)
    have huY := hM.measurable_uY_biSup (S := {2, 3}) (by simp)
    let : MeasurableSpace Ω := ⨆ i ∈ ({2, 3} : Set (Fin 4)), M.exogMeasurableSpace i
    have ht (a b : XVal) : Measurable (fun ω ↦ M.fY a z (M.fW b z (M.uW ω)) (M.uY ω)) :=
      hfY.comp (measurable_const.prodMk (measurable_const.prodMk
        ((hfW.comp (measurable_const.prodMk (measurable_const.prodMk huW))).prodMk huY)))
    exact ((ht x1 x1).sub (ht x0 x1)).sub ((ht x1 x0).sub (ht x0 x0))
  have hEZ : MeasurableSet[⨆ i ∈ ({0, 1} : Set (Fin 4)), M.exogMeasurableSpace i] (M.eventZ z) :=
    hM.measurable_obsZ_biSup (by simp) (measurableSet_singleton z)
  have hEXZ : MeasurableSet[⨆ i ∈ ({0, 1} : Set (Fin 4)), M.exogMeasurableSpace i]
      (M.eventXZ x z) := (hM.measurable_obsX_biSup (by simp) (by simp)
    (measurableSet_singleton x)).inter hEZ
  have hz : μ (M.eventZ z) ≠ 0 := fun h0 ↦ hxz (measure_mono_null (fun _ h ↦ h.2) h0)
  have hind := hM.indep_biSup_disjoint (S := {0, 1}) (T := {2, 3}) (by simp)
  rw [zxDEIE_def, zDEIE_def, condExpEvent_congr (E := M.eventXZ x z) (Y₂ := gz) (fun ω hω ↦ by
      simp [unitDEIE_eq_strDEIEDiff, poW_apply, hω.2, gz]),
    condExpEvent_congr (E := M.eventZ z) (Y₂ := gz) (fun ω hω ↦ by
      rw [mem_eventZ] at hω; simp [unitDEIE_eq_strDEIEDiff, poW_apply, hω, gz]),
    condExpEvent_eq_integral_of_indep (hM.biSup_le _) (hM.biSup_le _) hind hEXZ hxz hgz,
    condExpEvent_eq_integral_of_indep (hM.biSup_le _) (hM.biSup_le _) hind hEZ hz hgz]
/-- **Section 4.1, Eq. (56) (`4Granular.tex` lines 196--197)**: conditional mixture of `zDEIE`. -/
theorem xDEIE_eq_sum_zDEIE_mul_condProb [Fintype ZVal] (hM : M.IsMarkovian μ) (x0 x1 x : XVal)
    (h11 : IntegrableOn (M.poY x1) (M.eventX x) μ)
    (h01 : IntegrableOn (M.poYNested x0 x1) (M.eventX x) μ)
    (h10 : IntegrableOn (M.poYNested x1 x0) (M.eventX x) μ)
    (h00 : IntegrableOn (M.poY x0) (M.eventX x) μ) :
    M.xDEIE μ x0 x1 x = ∑ z : ZVal, M.zDEIE μ x0 x1 z * condProb μ (M.eventZ z) (M.eventX x) := by
  have hEx : MeasurableSet (M.eventX x) := hM.measurable_obsX (measurableSet_singleton x)
  rw [M.xDEIE_eq_sum_zxDEIE_mul_condProb μ x0 x1 x hM.measurable_obsZ hEx h11 h01 h10 h00]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hxz : μ (M.eventXZ x z) = 0
  · rw [condProb_def, Measure.real_def, cond_apply hEx,
      show M.eventX x ∩ M.eventZ z = M.eventXZ x z from rfl, hxz, mul_zero, ENNReal.toReal_zero,
      mul_zero, mul_zero]
  · rw [zxDEIE_eq_zDEIE hM hxz]
/-- **Section 4.1, Eq. (57) (`4Granular.tex` lines 198--199)**: marginal mixture under `FXIndepZ`.
-/
theorem xDEIE_eq_sum_zDEIE_mul_prob [Fintype ZVal] (hM : M.IsMarkovian μ) (hXZ : M.FXIndepZ)
    {x0 x1 x : XVal} (hx : μ (M.eventX x) ≠ 0)
    (h11 : IntegrableOn (M.poY x1) (M.eventX x) μ)
    (h01 : IntegrableOn (M.poYNested x0 x1) (M.eventX x) μ)
    (h10 : IntegrableOn (M.poYNested x1 x0) (M.eventX x) μ)
    (h00 : IntegrableOn (M.poY x0) (M.eventX x) μ) :
    M.xDEIE μ x0 x1 x = ∑ z : ZVal, M.zDEIE μ x0 x1 z * μ.real (M.eventZ z) := by
  rw [xDEIE_eq_sum_zDEIE_mul_condProb hM x0 x1 x h11 h01 h10 h00]; obtain ⟨_, hgX⟩ := hXZ
  obtain ⟨ω₀, _⟩ : (M.eventX x).Nonempty := by
    by_contra h; exact hx (by rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty])
  have hEx1 : MeasurableSet[⨆ i ∈ ({1} : Set (Fin 4)), M.exogMeasurableSpace i] (M.eventX x) := by
    have hfX := hM.measurable_fX; have huX := hM.measurable_uX_biSup (S := {1}) (by simp)
    let : MeasurableSpace Ω := ⨆ i ∈ ({1} : Set (Fin 4)), M.exogMeasurableSpace i
    change MeasurableSet (M.obsX ⁻¹' {x})
    rw [show M.obsX = fun ω ↦ M.fX (M.obsZ ω₀) (M.uX ω) by ext; simp [obsX_apply, hgX]]
    exact (hfX.comp (measurable_const.prodMk huX)) (measurableSet_singleton x)
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hEz0 : MeasurableSet[⨆ i ∈ ({0} : Set (Fin 4)), M.exogMeasurableSpace i] (M.eventZ z) :=
    hM.measurable_obsZ_biSup (by simp) (measurableSet_singleton z)
  have hind := (hM.indep_biSup_disjoint (S := {1}) (T := {0}) (by simp)).indepSet_of_measurableSet
    hEx1 hEz0
  rw [condProb_def, Measure.real_def, cond_apply (hM.biSup_le {1} _ hEx1),
    hind.measure_inter_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hx (measure_ne_top μ _),
    one_mul, ← measureReal_def]
end MarkovianMixture
end PopulationGranularity
end StandardFairnessModel
private theorem isMarkovian_prod2_sfm {α β WVal : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype β] [Nonempty β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [MeasurableSpace WVal]
    (M : StandardFairnessModel (α × β) Bool Bool WVal α β Unit Unit)
    (huZ : M.uZ = Prod.fst) (huX : M.uX = Prod.snd) (huW : M.uW = fun _ ↦ ())
    (huY : M.uY = fun _ ↦ ()) (hfW : Measurable (fun p : Bool × Bool × Unit ↦ M.fW p.1 p.2.1 p.2.2))
    (hfY : Measurable (fun p : Bool × Bool × WVal × Unit ↦ M.fY p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    M.IsMarkovian ((finiteUniformMeasure α).prod (finiteUniformMeasure β)) := by
  refine ⟨measurable_of_finite _, measurable_of_finite _, measurable_of_finite _,
    measurable_of_finite _, measurable_of_finite _, measurable_of_finite _, hfW, hfY,
    iIndep_of_forall_univ fun g hg ↦ ?_⟩
  rw [show (⋂ i : Fin 4, g i) = (g 0 ∩ g 1) ∩ (g 2 ∩ g 3) by ext; simp only [Set.mem_iInter,
    Fin.forall_fin_succ, IsEmpty.forall_iff, Set.mem_inter_iff]; tauto, Fin.prod_univ_four]
  rcases measurableSet_comap_const_unit (comap_congr huW (hg 2)) with h2 | h2; · simp [h2]
  rcases measurableSet_comap_const_unit (comap_congr huY (hg 3)) with h3 | h3; · simp [h3]
  rcases comap_congr huZ (hg 0) with ⟨A, _, hg0⟩; rcases comap_congr huX (hg 1) with ⟨B, _, hg1⟩
  rw [← hg0, ← hg1, h2, h3, Set.univ_inter, Set.inter_univ, show Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B =
      A ×ˢ B from rfl, show Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set β) by ext; simp,
    show Prod.snd ⁻¹' B = (Set.univ : Set α) ×ˢ B by ext; simp]; simp [Measure.prod_prod]
/-- Uniform probability measure on `Bool × Bool` for Example 6. -/
noncomputable abbrev ex6Measure : Measure (Bool × Bool) :=
  (finiteUniformMeasure Bool).prod (finiteUniformMeasure Bool)
/-- **Example 6**: SFM on `Bool × Bool` with $Z, X \sim
\mathrm{Bern}(0.5)$, $W = 1 - X$, and $Y = (2Z - 1) X W$ (`4Granular.tex` lines 166--171). -/
def ex6SFM : StandardFairnessModel (Bool × Bool) Bool Bool ℝ Bool Bool Unit Unit :=
  ⟨Prod.fst, Prod.snd, fun _ ↦ (), fun _ ↦ (), id, fun _ uX ↦ uX,
    fun x _ _ ↦ 1 - (if x then 1 else 0),
    fun x z w _ ↦ (2 * (if z then 1 else 0) - 1) * (if x then 1 else 0) * w⟩
/-- `ex6SFM` is Markovian under `ex6Measure` and satisfies `FXIndepZ`. -/
theorem ex6SFM_isMarkovian : ex6SFM.IsMarkovian ex6Measure ∧ ex6SFM.FXIndepZ :=
  ⟨isMarkovian_prod2_sfm ex6SFM rfl rfl rfl rfl (measurable_of_finite _)
    (((measurable_of_finite fun q : Bool × Bool ↦ (2 * (if q.2 then (1 : ℝ) else 0) - 1) *
      (if q.1 then 1 else 0)).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      measurable_snd.snd.fst), ⟨id, fun _ _ ↦ rfl⟩⟩
/-- Structural `DE-IE` interaction is active (`¬ StrDEIEZero`) in `ex6SFM`. -/
theorem not_ex6SFM_strDEIEZero : ¬ ex6SFM.StrDEIEZero
  | Or.inl hNo => absurd ((ex6SFM.noFXWInteraction_iff_strDEIEDiff_eq_zero.mp hNo)
      false true true 0 1 ()) (by norm_num [StandardFairnessModel.strDEIEDiff_def, ex6SFM])
  | Or.inr ⟨_, hgW⟩ => one_ne_zero (α := ℝ) (by
      simpa [ex6SFM] using (hgW false false ()).trans (hgW true false ()).symm)
/-- **Example 6**: `zDEIE` is `-1` (`true`) and `1` (`false`),
while `xDEIE` vanishes for both `x`. -/
theorem ex6SFM_results : ex6SFM.zDEIE ex6Measure false true true = -1 ∧
    ex6SFM.zDEIE ex6Measure false true false = 1 ∧ -ex6SFM.zDEIE ex6Measure false true true = 1 ∧
    -ex6SFM.zDEIE ex6Measure false true false = -1 ∧
    ex6SFM.xDEIE ex6Measure false true false = 0 ∧ ex6SFM.xDEIE ex6Measure false true true = 0 := by
  have hz (z : Bool) : ex6SFM.zDEIE ex6Measure false true z = if z then -1 else 1 := by
    rw [StandardFairnessModel.zDEIE_def, StandardFairnessModel.eventZ_def,
      condExpEvent_prod_finiteUniform]
    cases z <;> norm_num [Fintype.sum_bool, ex6SFM,
      StandardFairnessModel.unitDEIE_eq_strDEIEDiff, StandardFairnessModel.strDEIEDiff_def,
      StandardFairnessModel.poW_apply, StandardFairnessModel.obsZ_apply]
  have hx (x : Bool) : ex6SFM.xDEIE ex6Measure false true x = 0 := by
    simp only [StandardFairnessModel.xDEIE_def, StandardFairnessModel.poExp_def, ← condExpEvent_sub]
    change condExpEvent ex6Measure (ex6SFM.unitDEIE false true) {ω | ex6SFM.obsX ω = x} = 0
    rw [condExpEvent_prod_finiteUniform]; cases x <;> norm_num [Fintype.sum_bool, ex6SFM,
      StandardFairnessModel.unitDEIE_eq_strDEIEDiff, StandardFairnessModel.strDEIEDiff_def,
      StandardFairnessModel.poW_apply, StandardFairnessModel.obsX_apply,
      StandardFairnessModel.obsZ_apply]
  have hz1 := hz true; have hz0 := hz false; norm_num at hz1 hz0
  exact ⟨hz1, hz0, by linarith, by linarith, hx false, hx true⟩

/-! ### Appendix C: Six Concrete Granular Witness SCMs (`A5StructuralAdmissibility.tex`) -/
/-- Carrier specialization on `Bool × Fin 10` for the six Appendix C granular witness SCMs. -/
abbrev AppCSFM := StandardFairnessModel (Bool × Fin 10) Bool Bool ℝ Bool (Fin 10) Unit Unit
/-- Shared `Bool × Fin 10` constructor with `Z ~ Bern(0.5)` and `X ~ Bern(0.5 + 0.2 Z)`. -/
abbrev mkAppCSFM (fW : Bool → Bool → Unit → ℝ) (fY : Bool → Bool → ℝ → Unit → ℝ) : AppCSFM :=
  ⟨Prod.fst, Prod.snd, fun _ ↦ (), fun _ ↦ (), id, fun z uX ↦ decide (uX.1 < if z then 7 else 5),
    fW, fY⟩
/-- Additive mediator mechanism `W = X + Z` shared by Appendix C witnesses A and B. -/
abbrev appCFWAdd (x z : Bool) (_ : Unit) : ℝ := boolIndicator x + boolIndicator z
/-- Multiplicative mediator mechanism `W = X * Z` shared by Appendix C witnesses C. -/
abbrev appCFWMul (x z : Bool) (_ : Unit) : ℝ := boolIndicator x * boolIndicator z
/-- Appendix C IE-SE witness A: `W = X + Z`, `Y = Z * W`. -/
def appCIESESCM_A : AppCSFM := mkAppCSFM appCFWAdd fun _ z w _ ↦ boolIndicator z * w
/-- Appendix C IE-SE witness B: `W = X + Z`, `Y = W^2`. -/
def appCIESESCM_B : AppCSFM := mkAppCSFM appCFWAdd fun _ _ w _ ↦ w ^ 2
/-- Appendix C IE-SE witness C: `W = X * Z`, `Y = W`. -/
def appCIESESCM_C : AppCSFM := mkAppCSFM appCFWMul fun _ _ w _ ↦ w
/-- Appendix C DE-IE-SE witness B: `W = X + Z`, `Y = X * W^2`. -/
def appCDEIESESCM_B : AppCSFM := mkAppCSFM appCFWAdd fun x _ w _ ↦ boolIndicator x * w ^ 2
/-- Appendix C DE-IE-SE witness A: `W = X + Z`, `Y = X * Z * W`. -/
def appCDEIESESCM_A : AppCSFM :=
  mkAppCSFM appCFWAdd fun x z w _ ↦ boolIndicator x * boolIndicator z * w
/-- Appendix C DE-IE-SE witness C: `W = X * Z`, `Y = X * W`. -/
def appCDEIESESCM_C : AppCSFM := mkAppCSFM appCFWMul fun x _ w _ ↦ boolIndicator x * w
private theorem appC_condExp_diff_eq {fW fY} (g : Bool → ℝ) :
    condExpEvent bernoulliFin10Measure (fun ω ↦ g ω.1) {ω | (mkAppCSFM fW fY).obsX ω = true} -
      condExpEvent bernoulliFin10Measure (fun ω ↦ g ω.1) {ω | (mkAppCSFM fW fY).obsX ω = false} =
        (5 / 24 : ℝ) * (g true - g false) := by
  have h10 (f : Fin 10 → ℝ) : ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 := by simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; abel
  rw [condExpEvent_prod_finiteUniform, condExpEvent_prod_finiteUniform]
  simp only [Fintype.sum_bool, h10, StandardFairnessModel.obsX_apply,
    StandardFairnessModel.obsZ_apply, id_eq]; norm_num; ring
private theorem appC_eventX_ne_zero {fW fY} (x : Bool) :
    bernoulliFin10Measure ((mkAppCSFM fW fY).eventX x) ≠ 0 := by
  obtain ⟨u₀, hmem⟩ : ∃ u₀ : Fin 10, (false, u₀) ∈ (mkAppCSFM fW fY).eventX x := by
    cases x <;>
      [exact ⟨⟨9, by omega⟩, by simp [StandardFairnessModel.obsX_apply,
        StandardFairnessModel.obsZ_apply]⟩;
       exact ⟨⟨0, by omega⟩, by simp [StandardFairnessModel.obsX_apply,
        StandardFairnessModel.obsZ_apply]⟩]
  intro h0; have hs := measure_mono_null (Set.singleton_subset_iff.mpr hmem) h0
  rw [show ({(false, u₀)} : Set (Bool × Fin 10)) = {false} ×ˢ {u₀} by ext; simp [Prod.ext_iff],
    Measure.prod_prod, finiteUniformMeasure_singleton, finiteUniformMeasure_singleton] at hs
  norm_num at hs
private abbrev appCIESEDiff (fW : Bool → Bool → Unit → ℝ) (fY : Bool → Bool → ℝ → Unit → ℝ)
    (z : Bool) : ℝ := fY false z (fW true z ()) () - fY false z (fW false z ()) ()
private abbrev appCDEIESEDiff (fW : Bool → Bool → Unit → ℝ) (fY : Bool → Bool → ℝ → Unit → ℝ)
    (z : Bool) : ℝ := (fY true z (fW true z ()) () - fY false z (fW true z ()) ()) -
  (fY true z (fW false z ()) () - fY false z (fW false z ()) ())
private theorem verify_appCIESE (fW : Bool → Bool → Unit → ℝ) (fY : Bool → Bool → ℝ → Unit → ℝ)
    {q : ℝ} (hfY : Measurable (fun p : Bool × Bool × ℝ × Unit ↦ fY p.1 p.2.1 p.2.2.1 p.2.2.2) :=
      by fun_prop)
    (hval : (5 / 24 : ℝ) * (appCIESEDiff fW fY true - appCIESEDiff fW fY false) = q := by
      norm_num [appCIESEDiff, appCFWAdd, appCFWMul, boolIndicator_false, boolIndicator_true])
    (hq : q ≠ 0 := by norm_num) :
    (mkAppCSFM fW fY).IsMarkovian bernoulliFin10Measure ∧ ¬ (mkAppCSFM fW fY).StrIESEZero ∧
      (mkAppCSFM fW fY).xIESE bernoulliFin10Measure false true = q ∧
      (mkAppCSFM fW fY).xIESE bernoulliFin10Measure false true ≠ 0 := by
  have hM := isMarkovian_prod2_sfm (mkAppCSFM fW fY) rfl rfl rfl rfl (measurable_of_finite _) hfY
  have hx : (mkAppCSFM fW fY).xIESE bernoulliFin10Measure false true = q := by
    simp only [StandardFairnessModel.xIESE_def, StandardFairnessModel.poExp_def,
      StandardFairnessModel.poYNested_self, ← condExpEvent_sub]
    exact (appC_condExp_diff_eq (appCIESEDiff fW fY)).trans hval
  exact ⟨hM, fun hS ↦ (hx ▸ hq) ((mkAppCSFM fW fY).xIESE_eq_zero_of_strIESEZero hM
    (appC_eventX_ne_zero false) (appC_eventX_ne_zero true)
    Integrable.of_finite Integrable.of_finite hS), hx, hx ▸ hq⟩
private theorem verify_appCDEIESE (fW : Bool → Bool → Unit → ℝ) (fY : Bool → Bool → ℝ → Unit → ℝ)
    {q : ℝ} (hfY : Measurable (fun p : Bool × Bool × ℝ × Unit ↦ fY p.1 p.2.1 p.2.2.1 p.2.2.2) :=
      by fun_prop)
    (hval : (5 / 24 : ℝ) * (appCDEIESEDiff fW fY true - appCDEIESEDiff fW fY false) = q := by
      norm_num [appCDEIESEDiff, appCFWAdd, appCFWMul, boolIndicator_false, boolIndicator_true])
    (hq : q ≠ 0 := by norm_num) :
    (mkAppCSFM fW fY).IsMarkovian bernoulliFin10Measure ∧ ¬ (mkAppCSFM fW fY).StrDEIESEZero ∧
      (mkAppCSFM fW fY).xDEIESE bernoulliFin10Measure false true = q ∧
      (mkAppCSFM fW fY).xDEIESE bernoulliFin10Measure false true ≠ 0 := by
  have hM := isMarkovian_prod2_sfm (mkAppCSFM fW fY) rfl rfl rfl rfl (measurable_of_finite _) hfY
  have hx : (mkAppCSFM fW fY).xDEIESE bernoulliFin10Measure false true = q := by
    simp only [StandardFairnessModel.xDEIESE_def, StandardFairnessModel.poExp_def,
      StandardFairnessModel.poYNested_self, ← condExpEvent_sub]
    exact (appC_condExp_diff_eq (appCDEIESEDiff fW fY)).trans hval
  exact ⟨hM, fun hS ↦ (hx ▸ hq) ((mkAppCSFM fW fY).xDEIESE_eq_zero_of_strDEIESEZero hM
    (appC_eventX_ne_zero false) (appC_eventX_ne_zero true) Integrable.of_finite
    Integrable.of_finite Integrable.of_finite Integrable.of_finite hS), hx, hx ▸ hq⟩
private theorem appC_addW {fY} : (mkAppCSFM appCFWAdd fY).FWAdditive :=
  ⟨fun x _ ↦ boolIndicator x, fun z _ ↦ boolIndicator z, fun _ _ _ ↦ rfl⟩
/-- Verification of `appCIESESCM_A`: Markovian, `¬ StrIESEZero`, and `xIESE = 5 / 24 ≠ 0`. -/
theorem appCIESESCM_A_verified : appCIESESCM_A.IsMarkovian bernoulliFin10Measure ∧
    ¬ appCIESESCM_A.StrIESEZero ∧ appCIESESCM_A.xIESE bernoulliFin10Measure false true = 5 / 24 ∧
    appCIESESCM_A.xIESE bernoulliFin10Measure false true ≠ 0 := by
  unfold appCIESESCM_A; exact verify_appCIESE _ _
/-- Verification of `appCIESESCM_B`: non-Markovian interaction (`FWAdditive`, `xIESE = 5 / 12`). -/
theorem appCIESESCM_B_verified : appCIESESCM_B.FWAdditive ∧
    appCIESESCM_B.IsMarkovian bernoulliFin10Measure ∧ ¬ appCIESESCM_B.StrIESEZero ∧
    appCIESESCM_B.xIESE bernoulliFin10Measure false true = 5 / 12 ∧
    appCIESESCM_B.xIESE bernoulliFin10Measure false true ≠ 0 := by
  unfold appCIESESCM_B; exact ⟨appC_addW, verify_appCIESE _ _⟩
/-- Verification of `appCIESESCM_C`: Markovian, `¬ StrIESEZero`, and `xIESE = 5 / 24 ≠ 0`. -/
theorem appCIESESCM_C_verified : appCIESESCM_C.IsMarkovian bernoulliFin10Measure ∧
    ¬ appCIESESCM_C.StrIESEZero ∧ appCIESESCM_C.xIESE bernoulliFin10Measure false true = 5 / 24 ∧
    appCIESESCM_C.xIESE bernoulliFin10Measure false true ≠ 0 := by
  unfold appCIESESCM_C; exact verify_appCIESE _ _
/-- Verification of `appCDEIESESCM_B`: `FWAdditive`, `¬ StrDEIESEZero`, `xDEIESE = 5 / 12 ≠ 0`. -/
theorem appCDEIESESCM_B_verified : appCDEIESESCM_B.FWAdditive ∧
    appCDEIESESCM_B.IsMarkovian bernoulliFin10Measure ∧ ¬ appCDEIESESCM_B.StrDEIESEZero ∧
    appCDEIESESCM_B.xDEIESE bernoulliFin10Measure false true = 5 / 12 ∧
    appCDEIESESCM_B.xDEIESE bernoulliFin10Measure false true ≠ 0 := by
  unfold appCDEIESESCM_B; exact ⟨appC_addW, verify_appCDEIESE _ _⟩
/-- Verification of `appCDEIESESCM_A`: `FWAdditive`, `¬ StrDEIESEZero`, `xDEIESE = 5 / 24 ≠ 0`. -/
theorem appCDEIESESCM_A_verified : appCDEIESESCM_A.FWAdditive ∧
    appCDEIESESCM_A.IsMarkovian bernoulliFin10Measure ∧ ¬ appCDEIESESCM_A.StrDEIESEZero ∧
    appCDEIESESCM_A.xDEIESE bernoulliFin10Measure false true = 5 / 24 ∧
    appCDEIESESCM_A.xDEIESE bernoulliFin10Measure false true ≠ 0 := by
  unfold appCDEIESESCM_A; exact ⟨appC_addW, verify_appCDEIESE _ _⟩
/-- Verification of `appCDEIESESCM_C`: Markovian, `¬ StrDEIESEZero`, and `xDEIESE = 5 / 24 ≠ 0`. -/
theorem appCDEIESESCM_C_verified : appCDEIESESCM_C.IsMarkovian bernoulliFin10Measure ∧
    ¬ appCDEIESESCM_C.StrDEIESEZero ∧
    appCDEIESESCM_C.xDEIESE bernoulliFin10Measure false true = 5 / 24 ∧
    appCDEIESESCM_C.xDEIESE bernoulliFin10Measure false true ≠ 0 := by
  unfold appCDEIESESCM_C; exact verify_appCDEIESE _ _

/-! ### Section 6.1 & Appendix D: Synthetic SCMs $\mathcal{M}_1$--$\mathcal{M}_5$ -/
/-- Five-way structural interaction summary `(tese, deie, dese, iese, deiese)` for Table 2. -/
@[ext]
structure InteractionProfile where
  /-- Whether `TE ⊗ SE` interaction is structurally active (`¬ StrTESEZero`). -/
  tese : Bool
  /-- Whether `DE ⊗ IE` interaction is structurally active (`¬ StrDEIEZero`). -/
  deie : Bool
  /-- Whether `DE ⊗ SE` interaction is structurally active (`¬ StrDESEZero`). -/
  dese : Bool
  /-- Whether `IE ⊗ SE` interaction is structurally active (`¬ StrIESEZero`). -/
  iese : Bool
  /-- Whether `DE ⊗ IE ⊗ SE` interaction is structurally active (`¬ StrDEIESEZero`). -/
  deiese : Bool
  deriving DecidableEq, Repr
/-- Evaluates the five-component structural `InteractionProfile` of an SFM. -/
noncomputable def StandardFairnessModel.interactionProfile
    {Ω ZVal XVal WVal UZ UX UW UY : Type*} [AddCommGroup WVal] [Module ℝ WVal]
    (M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY) : InteractionProfile := by
  classical exact ⟨decide (¬ M.StrTESEZero), decide (¬ M.StrDEIEZero), decide (¬ M.StrDESEZero),
    decide (¬ M.StrIESEZero), decide (¬ M.StrDEIESEZero)⟩
@[simp] theorem StandardFairnessModel.interactionProfile_tese
    {Ω ZVal XVal WVal UZ UX UW UY : Type*} [AddCommGroup WVal] [Module ℝ WVal]
    (M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY) :
    M.interactionProfile.tese = true ↔ ¬ M.StrTESEZero := by
  classical simp [StandardFairnessModel.interactionProfile]
@[simp] theorem StandardFairnessModel.interactionProfile_deie
    {Ω ZVal XVal WVal UZ UX UW UY : Type*} [AddCommGroup WVal] [Module ℝ WVal]
    (M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY) :
    M.interactionProfile.deie = true ↔ ¬ M.StrDEIEZero := by
  classical simp [StandardFairnessModel.interactionProfile]
@[simp] theorem StandardFairnessModel.interactionProfile_dese
    {Ω ZVal XVal WVal UZ UX UW UY : Type*} [AddCommGroup WVal] [Module ℝ WVal]
    (M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY) :
    M.interactionProfile.dese = true ↔ ¬ M.StrDESEZero := by
  classical simp [StandardFairnessModel.interactionProfile]
@[simp] theorem StandardFairnessModel.interactionProfile_iese
    {Ω ZVal XVal WVal UZ UX UW UY : Type*} [AddCommGroup WVal] [Module ℝ WVal]
    (M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY) :
    M.interactionProfile.iese = true ↔ ¬ M.StrIESEZero := by
  classical simp [StandardFairnessModel.interactionProfile]
@[simp] theorem StandardFairnessModel.interactionProfile_deiese
    {Ω ZVal XVal WVal UZ UX UW UY : Type*} [AddCommGroup WVal] [Module ℝ WVal]
    (M : StandardFairnessModel Ω ZVal XVal WVal UZ UX UW UY) :
    M.interactionProfile.deiese = true ↔ ¬ M.StrDEIESEZero := by
  classical simp [StandardFairnessModel.interactionProfile]
/-- Exogenous sample space `(Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × ℝ` for $\mathcal{M}_1$--$\mathcal{M}_5$.
-/
abbrev SynthSampleSpace : Type := (Fin 3 → ℝ) × ℝ × (Fin 3 → ℝ) × ℝ
/-- 3-dimensional `StandardFairnessModel` carrier for $\mathcal{M}_1$--$\mathcal{M}_5$. -/
abbrev SynthSFM : Type :=
  StandardFairnessModel SynthSampleSpace (Fin 3 → ℝ) Bool (Fin 3 → ℝ) (Fin 3 → ℝ) ℝ (Fin 3 → ℝ) ℝ
private theorem profile_of {M : SynthSFM} {b1 b2 b3 b4 b5 : Bool}
    (h : (b1 = true ↔ ¬ M.StrTESEZero) ∧ (b2 = true ↔ ¬ M.StrDEIEZero) ∧
      (b3 = true ↔ ¬ M.StrDESEZero) ∧ (b4 = true ↔ ¬ M.StrIESEZero) ∧
      (b5 = true ↔ ¬ M.StrDEIESEZero)) : M.interactionProfile = ⟨b1, b2, b3, b4, b5⟩ := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  ext <;> rw [Bool.eq_iff_iff] <;> simp [h1, h2, h3, h4, h5]
/-- Explicit 3-vector constructor `(a, b, c) : Fin 3 → ℝ` for $\mathcal{M}_1$--$\mathcal{M}_5$. -/
def vec3 (a b c : ℝ) : Fin 3 → ℝ | 0 => a | 1 => b | 2 => c
@[simp] theorem vec3_zero (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp] theorem vec3_one (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp] theorem vec3_two (a b c : ℝ) : vec3 a b c 2 = c := rfl
private def linComb3 (c0 c1 c2 : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
  ⟨⟨fun w ↦ c0 * w 0 + c1 * w 1 + c2 * w 2, fun _ _ ↦ by simp only [Pi.add_apply]; ring⟩,
    fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩
/-- Shared logistic treatment mechanism of $\mathcal{M}_1$--$\mathcal{M}_5$ (`A3Experiments.tex`,
where `\text{logit}` denotes the inverse-logit / logistic link `expit`). -/
noncomputable def synthFX (z : Fin 3 → ℝ) (uX : ℝ) : Bool :=
  decide (uX < expit (0.3 * z 0 - 0.2 * z 1 + 0.5 * z 2 + 0.2 * (z 0) ^ 2))
theorem synthFX_def (z : Fin 3 → ℝ) (uX : ℝ) : synthFX z uX =
    decide (uX < expit (0.3 * z 0 - 0.2 * z 1 + 0.5 * z 2 + 0.2 * (z 0) ^ 2)) := rfl
/-- Shared 3D synthetic SFM constructor with exogenous projections and `synthFX`. -/
noncomputable abbrev mkSynthSFM (fW : Bool → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (fY : Bool → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ) : SynthSFM :=
  ⟨fun ω ↦ ω.1, fun ω ↦ ω.2.1, fun ω ↦ ω.2.2.1, fun ω ↦ ω.2.2.2, id, synthFX, fW, fY⟩
/-- Shared linear mediator mechanism of $\mathcal{M}_1$ and $\mathcal{M}_4$. -/
abbrev synthFW14 (x : Bool) (z ε : Fin 3 → ℝ) : Fin 3 → ℝ :=
  vec3 (0.4 * z 0 + 0.1 * z 1 - 0.3 * z 2 + 0.5 * boolIndicator x + ε 0)
    (0.2 * z 0 - 0.1 * z 1 + 0.3 * z 2 + 0.4 * boolIndicator x + ε 1)
    (0.3 * z 0 - 0.2 * z 1 + 0.1 * z 2 + 0.3 * boolIndicator x + ε 2)
/-- Shared quadratic mediator mechanism of $\mathcal{M}_3$ and $\mathcal{M}_5$. -/
abbrev synthFW35 (x : Bool) (z ε : Fin 3 → ℝ) : Fin 3 → ℝ :=
  vec3 (0.3 * (z 0) ^ 2 + ε 0) (0.5 * z 1 + ε 1) (0.4 * boolIndicator x + ε 2)
/-- **Synthetic SCM $\mathcal{M}_1$ (`A3Experiments.tex` lines 8--18)**. -/
noncomputable def synthM1 : SynthSFM := mkSynthSFM synthFW14 fun x z w η ↦
  0.5 * w 0 + 0.4 * w 1 + 0.3 * w 2 + 0.2 * z 0 + 0.1 * z 1 + 0.4 * z 2 +
    0.7 * boolIndicator x + 0.2 * boolIndicator x * w 0 + η
/-- **Synthetic SCM $\mathcal{M}_2$ (`A3Experiments.tex` lines 22--32)**. -/
noncomputable def synthM2 : SynthSFM := mkSynthSFM
  (fun x z ε ↦ vec3 (0.3 * z 0 - 0.5 * z 1 + 0.2 * z 2 + 0.2 * boolIndicator x + ε 0)
    (-0.1 * z 0 + 0.3 * z 1 + 0.1 * z 2 + 0.1 * boolIndicator x + ε 1)
    (0.2 * z 0 + 0.2 * z 1 - 0.3 * z 2 + 0.4 * boolIndicator x + ε 2))
  fun x z w η ↦ 0.4 * w 0 + 0.3 * w 1 + 0.2 * w 2 + 0.1 * z 0 + 0.3 * z 1 + 0.2 * z 2 +
    0.4 * boolIndicator x +
    (0.1 * w 0 - 0.3 * w 1 - 0.3 * w 2) * (0.1 * z 0 - 0.2 * z 1 + 0.2 * z 2) + η
/-- **Synthetic SCM $\mathcal{M}_3$ (`A3Experiments.tex` lines 36--46)**. -/
noncomputable def synthM3 : SynthSFM := mkSynthSFM synthFW35 fun _ z w η ↦
  0.3 * w 0 + 0.2 * w 1 + 0.1 * w 2 + 0.2 * z 0 + 0.1 * z 1 + 0.3 * z 2 + η
/-- **Synthetic SCM $\mathcal{M}_4$ (`A3Experiments.tex` lines 50--60)**. -/
noncomputable def synthM4 : SynthSFM := mkSynthSFM synthFW14 fun x z w η ↦
  0.5 * w 0 + 0.4 * w 1 + 0.3 * w 2 + 0.2 * z 0 + 0.1 * z 1 + 0.4 * z 2 +
    0.3 * boolIndicator x * z 0 + η
/-- **Synthetic SCM $\mathcal{M}_5$ (`A3Experiments.tex` lines 64--75)**. -/
noncomputable def synthM5 : SynthSFM := mkSynthSFM synthFW35 fun x z w η ↦
  0.4 * w 0 + 0.3 * w 1 + 0.2 * w 2 + 0.2 * z 0 + 0.1 * z 1 + 0.3 * z 2 +
    0.5 * boolIndicator x * z 0 * w 2 - 0.4 * z 1 * w 2 + boolIndicator x * z 2 + η
private theorem not_synthFX_indepZ : ¬ ∃ gX : ℝ → Bool, ∀ z uX, synthFX z uX = gX uX := by
  rintro ⟨gX, hgX⟩
  have h0 : synthFX 0 (1 / 2) = false := by norm_num [synthFX_def, expit_def, Pi.zero_apply]
  have h1 : synthFX (vec3 0 0 2) (1 / 2) = true := by
    rw [synthFX_def, decide_eq_true_eq]; simp only [vec3_zero, vec3_one, vec3_two]
    rw [show (0.3 : ℝ) * 0 - 0.2 * 0 + 0.5 * 2 + 0.2 * 0 ^ 2 = 1 by ring, expit_def,
      lt_div_iff₀ (by positivity)]; linarith [Real.one_lt_exp_iff.mpr zero_lt_one]
  exact Bool.false_ne_true (h0 ▸ h1 ▸ (hgX 0 (1 / 2)).trans (hgX (vec3 0 0 2) (1 / 2)).symm)
private theorem not_synth_tese (M : SynthSFM) (z1 : Fin 3 → ℝ) (hfX : M.fX = synthFX := by rfl)
    (hdiff : M.fY true z1 (M.fW true z1 0) 0 - M.fY false z1 (M.fW false z1 0) 0 ≠
      M.fY true 0 (M.fW true 0 0) 0 - M.fY false 0 (M.fW false 0 0) 0 := by norm_num [synthM1,
      synthM2, synthM4, synthM5, Pi.zero_apply, boolIndicator_false, boolIndicator_true]) :
    ¬ M.StrTESEZero
  | Or.inl hNo => hdiff ((M.toConfoundedSCM.noFXZInteraction_iff_crossDiff_eq_zero.mp hNo)
      false true 0 z1 (0, 0))
  | Or.inr ⟨gX, hgX⟩ => not_synthFX_indepZ ⟨gX, fun z uX ↦ hfX ▸ hgX z uX⟩
private theorem not_synth_deie (M : SynthSFM) (i : Fin 3) (z w1 : Fin 3 → ℝ)
    (hXW : M.strDEIEDiff false true z 0 w1 0 ≠ 0 := by
      norm_num [StandardFairnessModel.strDEIEDiff_def, synthM1, synthM5, Pi.zero_apply,
        boolIndicator_false, boolIndicator_true])
    (hWX : M.fW false 0 0 i ≠ M.fW true 0 0 i := by norm_num [synthM1, synthM5, Pi.zero_apply,
      boolIndicator_false, boolIndicator_true]) :
    ¬ M.NoFXWInteraction ∧ ¬ M.FWIndepX ∧ ¬ M.StrDEIEZero :=
  let h1 : ¬ M.NoFXWInteraction := fun hNo ↦
    hXW ((M.noFXWInteraction_iff_strDEIEDiff_eq_zero.mp hNo) false true z 0 w1 0)
  let h2 : ¬ M.FWIndepX := fun ⟨_, hgW⟩ ↦
    hWX (congr_fun ((hgW false 0 0).trans (hgW true 0 0).symm) i)
  ⟨h1, h2, fun h ↦ h.elim h1 h2⟩
private theorem not_synth_dese (M : SynthSFM) (z1 w1 : Fin 3 → ℝ) (hfX : M.fX = synthFX := by rfl)
    (hfW : M.fW false 0 0 0 ≠ M.fW false (vec3 1 0 0) 0 0 := by norm_num [synthM1, synthM4,
      synthM5, Pi.zero_apply, boolIndicator_false, boolIndicator_true])
    (hfY : M.fY true z1 w1 0 - M.fY false z1 w1 0 ≠ M.fY true 0 0 0 - M.fY false 0 0 0 := by
      norm_num [synthM1, synthM4, synthM5, Pi.zero_apply, boolIndicator_false,
        boolIndicator_true]) : ¬ M.StrDESEZero
  | Or.inl ⟨gX, hgX⟩ => not_synthFX_indepZ ⟨gX, fun z uX ↦ hfX ▸ hgX z uX⟩
  | Or.inr (Or.inl ⟨⟨_, hgW⟩, _⟩) =>
      hfW (congr_fun ((hgW false 0 0).trans (hgW false (vec3 1 0 0) 0).symm) 0)
  | Or.inr (Or.inr hAdd) =>
      hfY ((M.fYXAdditive_iff_crossDiff_eq_zero.mp hAdd) false true 0 z1 0 w1 0)
private theorem not_synth_iese (M : SynthSFM) (i : Fin 3) (z1 w1 : Fin 3 → ℝ)
    (hfX : M.fX = synthFX := by rfl)
    (hfWX : M.fW false 0 0 i ≠ M.fW true 0 0 i := by norm_num [synthM2, synthM5, Pi.zero_apply,
      boolIndicator_false, boolIndicator_true])
    (hzw : M.fY false z1 w1 0 - M.fY false z1 0 0 ≠ M.fY false 0 w1 0 - M.fY false 0 0 0 := by
      norm_num [synthM2, synthM5, Pi.zero_apply, boolIndicator_false, boolIndicator_true])
    (hfYW : M.fY false 0 0 0 ≠ M.fY false 0 (vec3 1 0 0) 0 := by norm_num [synthM2, synthM5,
      Pi.zero_apply, boolIndicator_false, boolIndicator_true]) : ¬ M.StrIESEZero
  | Or.inl ⟨gX, hgX⟩ => not_synthFX_indepZ ⟨gX, fun z uX ↦ hfX ▸ hgX z uX⟩
  | Or.inr (Or.inl ⟨_, hgW⟩) => hfWX (congr_fun ((hgW false 0 0).trans (hgW true 0 0).symm) i)
  | Or.inr (Or.inr (Or.inl ⟨_, _, L, hfY⟩)) => by
      have h (z) : M.fY false z w1 0 - M.fY false z 0 0 = L false 0 w1 := by
        simp only [hfY, map_zero]; ring
      exact hzw ((h z1).trans (h 0).symm)
  | Or.inr (Or.inr (Or.inr ⟨_, hgY⟩)) =>
      hfYW ((hgY false 0 0 0).trans (hgY false 0 (vec3 1 0 0) 0).symm)
private theorem strIESE_and_DEIESE_of_wAdd_lin {M : SynthSFM}
    (hW : M.FWAdditive) (hL : M.FYLinearWNoZW) : M.StrIESEZero ∧ M.StrDEIESEZero :=
  ⟨Or.inr (Or.inr (Or.inl ⟨hW, hL⟩)), Or.inr (Or.inr (Or.inl ⟨hW, let ⟨f1, L, hf⟩ := hL
    ⟨f1, L, fun _ _ _ ↦ 0, fun x z w η ↦ by simp [hf]⟩⟩))⟩
private theorem str_of_fYXAdd {M : SynthSFM} (h : M.FYXAdditive) :
    M.StrDEIEZero ∧ M.StrDESEZero ∧ M.StrDEIESEZero :=
  let ⟨f1, f2, hf⟩ := h; let hNo : M.NoFXWInteraction := ⟨fun x _ η ↦ f1 x η, f2, hf⟩
  ⟨Or.inl hNo, Or.inr (Or.inr h), Or.inr (Or.inr (Or.inr hNo))⟩
private theorem synthFW14_add {fY} : (mkSynthSFM synthFW14 fY).FWAdditive :=
  ⟨fun x ε ↦ vec3 (0.5 * boolIndicator x + ε 0) (0.4 * boolIndicator x + ε 1)
      (0.3 * boolIndicator x + ε 2),
    fun z _ ↦ vec3 (0.4 * z 0 + 0.1 * z 1 - 0.3 * z 2) (0.2 * z 0 - 0.1 * z 1 + 0.3 * z 2)
      (0.3 * z 0 - 0.2 * z 1 + 0.1 * z 2),
    fun _ _ _ ↦ by ext i; fin_cases i <;> simp only [synthFW14, Pi.add_apply, vec3] <;> ring⟩
/-- Row 1 of Table 2: $\mathcal{M}_1$ has `✓, ✓, ✓, ✗, ✗`. -/
theorem synthM1_interactions : ¬ synthM1.StrTESEZero ∧ ¬ synthM1.StrDEIEZero ∧
    ¬ synthM1.StrDESEZero ∧ synthM1.StrIESEZero ∧ synthM1.StrDEIESEZero :=
  ⟨not_synth_tese synthM1 (vec3 1 0 0), (not_synth_deie synthM1 0 0 (vec3 1 0 0)).2.2,
    not_synth_dese synthM1 0 (vec3 1 0 0), strIESE_and_DEIESE_of_wAdd_lin (M := synthM1)
      synthFW14_add ⟨fun x z η ↦ 0.2 * z 0 + 0.1 * z 1 + 0.4 * z 2 + 0.7 * boolIndicator x + η,
        fun x _ ↦ linComb3 (0.5 + 0.2 * boolIndicator x) 0.4 0.3,
        fun _ _ _ _ ↦ by dsimp [synthM1, linComb3]; ring⟩⟩
/-- Row 2 of Table 2: $\mathcal{M}_2$ has `✓, ✗, ✗, ✓, ✗`. -/
theorem synthM2_interactions : ¬ synthM2.StrTESEZero ∧ synthM2.StrDEIEZero ∧
    synthM2.StrDESEZero ∧ ¬ synthM2.StrIESEZero ∧ synthM2.StrDEIESEZero :=
  let ⟨h1, h2, h5⟩ := str_of_fYXAdd (M := synthM2) ⟨fun x η ↦ 0.4 * boolIndicator x + η,
    fun z w _ ↦ 0.4 * w 0 + 0.3 * w 1 + 0.2 * w 2 + 0.1 * z 0 + 0.3 * z 1 + 0.2 * z 2 +
      (0.1 * w 0 - 0.3 * w 1 - 0.3 * w 2) * (0.1 * z 0 - 0.2 * z 1 + 0.2 * z 2),
    fun _ _ _ _ ↦ by dsimp [synthM2]; ring⟩
  ⟨not_synth_tese synthM2 (vec3 1 0 0), h1, h2, not_synth_iese synthM2 0 (vec3 1 0 0) (vec3 1 0 0),
    h5⟩
/-- Row 3 of Table 2: $\mathcal{M}_3$ has `✗, ✗, ✗, ✗, ✗`. -/
theorem synthM3_interactions : synthM3.StrTESEZero ∧ synthM3.StrDEIEZero ∧
    synthM3.StrDESEZero ∧ synthM3.StrIESEZero ∧ synthM3.StrDEIESEZero :=
  let ⟨h1, h2, _⟩ := str_of_fYXAdd (M := synthM3) ⟨fun _ η ↦ η,
    fun z w _ ↦ 0.3 * w 0 + 0.2 * w 1 + 0.1 * w 2 + 0.2 * z 0 + 0.1 * z 1 + 0.3 * z 2,
    fun _ _ _ _ ↦ by dsimp [synthM3]; ring⟩
  ⟨Or.inl ⟨fun x p ↦ 0.04 * boolIndicator x + p.2,
      fun z p ↦ 0.3 * (0.3 * (z 0) ^ 2 + p.1 0) + 0.2 * (0.5 * z 1 + p.1 1) + 0.1 * p.1 2 +
        0.2 * z 0 + 0.1 * z 1 + 0.3 * z 2,
      fun x z p ↦ by change synthM3.fY x z (synthM3.fW x z p.1) p.2 = _
                     dsimp [synthM3, synthFW35]; ring⟩, h1, h2,
    strIESE_and_DEIESE_of_wAdd_lin (M := synthM3) ⟨fun x _ ↦ vec3 0 0 (0.4 * boolIndicator x),
      fun z ε ↦ vec3 (0.3 * (z 0) ^ 2 + ε 0) (0.5 * z 1 + ε 1) (ε 2),
      fun _ _ _ ↦ by ext i; fin_cases i <;> simp [synthM3, synthFW35, vec3]⟩
      ⟨fun _ z η ↦ 0.2 * z 0 + 0.1 * z 1 + 0.3 * z 2 + η, fun _ _ ↦ linComb3 0.3 0.2 0.1,
        fun _ _ _ _ ↦ by dsimp [synthM3, linComb3]; ring⟩⟩
/-- Row 4 of Table 2: $\mathcal{M}_4$ has `✓, ✗, ✓, ✗, ✗`. -/
theorem synthM4_interactions : ¬ synthM4.StrTESEZero ∧ synthM4.StrDEIEZero ∧
    ¬ synthM4.StrDESEZero ∧ synthM4.StrIESEZero ∧ synthM4.StrDEIESEZero :=
  ⟨not_synth_tese synthM4 (vec3 1 0 0),
    Or.inl ⟨fun x z η ↦ 0.2 * z 0 + 0.1 * z 1 + 0.4 * z 2 + 0.3 * boolIndicator x * z 0 + η,
      fun _ w _ ↦ 0.5 * w 0 + 0.4 * w 1 + 0.3 * w 2, fun _ _ _ _ ↦ by dsimp [synthM4]; ring⟩,
    not_synth_dese synthM4 (vec3 1 0 0) 0,
    strIESE_and_DEIESE_of_wAdd_lin (M := synthM4) synthFW14_add
      ⟨fun x z η ↦ 0.2 * z 0 + 0.1 * z 1 + 0.4 * z 2 + 0.3 * boolIndicator x * z 0 + η,
        fun _ _ ↦ linComb3 0.5 0.4 0.3, fun _ _ _ _ ↦ by dsimp [synthM4, linComb3]; ring⟩⟩
/-- Row 5 of Table 2: $\mathcal{M}_5$ has `✓, ✓, ✓, ✓, ✓`. -/
theorem synthM5_interactions : ¬ synthM5.StrTESEZero ∧ ¬ synthM5.StrDEIEZero ∧
    ¬ synthM5.StrDESEZero ∧ ¬ synthM5.StrIESEZero ∧ ¬ synthM5.StrDEIESEZero := by
  obtain ⟨hNoXW, hFWX, hDEIE⟩ := not_synth_deie synthM5 2 (vec3 1 0 0) (vec3 0 0 1)
  refine ⟨not_synth_tese synthM5 (vec3 0 0 1), hDEIE, not_synth_dese synthM5 (vec3 0 0 1) 0,
    not_synth_iese synthM5 2 (vec3 0 1 0) (vec3 0 0 1), fun h ↦ ?_⟩
  rcases h with ⟨gX, hgX⟩ | hWX | ⟨_, _, L, _, hfY⟩ | hNo
  exacts [not_synthFX_indepZ ⟨gX, hgX⟩, hFWX hWX, by
    have h1 (z : Fin 3 → ℝ) :
        synthM5.fY true z (vec3 0 0 1) 0 - synthM5.fY false z (vec3 0 0 1) 0 -
          (synthM5.fY true z 0 0 - synthM5.fY false z 0 0) =
          L true 0 (vec3 0 0 1) - L false 0 (vec3 0 0 1) := by simp only [hfY, map_zero]; ring
    have h0 := (h1 (vec3 1 0 0)).trans (h1 0).symm
    norm_num [synthM5, Pi.zero_apply, boolIndicator_false, boolIndicator_true] at h0, hNoXW hNo]
/-- **Table 2 (`\label{tab:synthetic-ias}`, `6Experiments.tex` lines 16--20)**: complete verified
25-cell interaction profile summary for $\mathcal{M}_1$--$\mathcal{M}_5$. -/
theorem table2_synthetic_interactionProfiles :
    synthM1.interactionProfile = ⟨true, true, true, false, false⟩ ∧
      synthM2.interactionProfile = ⟨true, false, false, true, false⟩ ∧
      synthM3.interactionProfile = ⟨false, false, false, false, false⟩ ∧
      synthM4.interactionProfile = ⟨true, false, true, false, false⟩ ∧
      synthM5.interactionProfile = ⟨true, true, true, true, true⟩ :=
  ⟨profile_of (by simp [synthM1_interactions]), profile_of (by simp [synthM2_interactions]),
    profile_of (by simp [synthM3_interactions]), profile_of (by simp [synthM4_interactions]),
    profile_of (by simp [synthM5_interactions])⟩
end Papers.arxiv_2411_08861
