module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Eugene Ndiaye,
   "Finite Sample Confidence Regions for Linear Regression Parameters Using Arbitrary
   Predictors", arXiv:2401.15254 (v1), https://arxiv.org/abs/2401.15254. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15254.NoiseModelsAndWitnesses

import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Conditional

/-!
# Joint Intended-Domain Inhabitation Witnesses

This module constructs full joint intended-domain inhabitation witnesses for finite-sample
residual-interval confidence regions, verifying that all hypotheses of the paper's theorems hold
simultaneously on non-degenerate probabilistic regression models with general-position covariates,
heteroscedastic symmetric noise, and nonlinear cross-sample predictors.

## Main declarations

* `Papers.arxiv_2401_15254.rademacherBoolMeasure`, `Papers.arxiv_2401_15254.boolSign`,
  `Papers.arxiv_2401_15254.joint_intended_domain_witness`,
  `Papers.arxiv_2401_15254.joint_intended_domain_witness_quarter`,
  `Papers.arxiv_2401_15254.dependent_covariates_intended_domain_witness`: full joint
  intended-domain witnesses combining conditional noise independence, predictor conditional
  independence, heteroscedastic symmetric noise, nonlinear prediction, general-position
  covariates (both independent and dependent), compactness, exact Big-M MILP equivalence, and
  finite-sample coverage.

## Source correspondence

* Intended-domain inhabitation witnesses validating the joint hypotheses of Sections 3–5 of
  Guille-Escuret and Ndiaye (`arXiv:2401.15254v1`).
-/

@[expose] public section

namespace Papers.arxiv_2401_15254

open Finset MeasureTheory ProbabilityTheory

open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory

attribute [local instance] Classical.propDecidable

/-! ### Full Joint Intended-Domain Inhabitation Witnesses -/

/-- Symmetric Bernoulli measure on `Bool` assigning probability `1 / 2` to `true` and `false`. -/
noncomputable def rademacherBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding lemma for `rademacherBoolMeasure`. -/
theorem rademacherBoolMeasure_def :
    rademacherBoolMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := rfl

instance isProbabilityMeasure_rademacherBoolMeasure :
    IsProbabilityMeasure rademacherBoolMeasure where
  measure_univ := by simp [rademacherBoolMeasure, ENNReal.inv_two_add_inv_two]

/-- Rademacher sign map sending `true ↦ 1` and `false ↦ -1`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem boolSign_true : boolSign true = 1 := rfl

@[simp] theorem boolSign_false : boolSign false = -1 := rfl

/-- `boolSign` is measurable on `Bool`. -/
theorem measurable_boolSign : Measurable boolSign := Measurable.of_discrete

/-- Pushforward of `rademacherBoolMeasure` along `boolSign` is symmetric under negation. -/
theorem boolSign_map_neg :
    (rademacherBoolMeasure.map boolSign).map (fun e => -e) =
      rademacherBoolMeasure.map boolSign := by
  rw [Measure.map_map measurable_neg measurable_boolSign]
  ext s hs
  rw [Measure.map_apply (measurable_neg.comp measurable_boolSign) hs,
    Measure.map_apply measurable_boolSign hs,
    rademacherBoolMeasure, add_apply, add_apply,
    smul_apply, smul_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ ((measurable_neg.comp measurable_boolSign) hs),
    Measure.dirac_apply' _ ((measurable_neg.comp measurable_boolSign) hs),
    Measure.dirac_apply' _ (measurable_boolSign hs),
    Measure.dirac_apply' _ (measurable_boolSign hs)]
  simp only [one_div, smul_eq_mul, Set.indicator_apply, Set.mem_preimage, Function.comp_apply,
    boolSign_true, boolSign_false, neg_neg, Pi.one_apply]
  rw [add_comm]

private noncomputable def scaledNoiseKernelLocal {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) (s : α → ℝ) (hs : Measurable s) :
    ProbabilityTheory.Kernel α ℝ :=
  ((ProbabilityTheory.Kernel.deterministic s hs) ×ₖ κ).map (fun p : ℝ × ℝ => p.1 * p.2)

private instance isMarkovKernel_scaledNoiseKernelLocal {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel κ] (s : α → ℝ) (hs : Measurable s) :
    IsMarkovKernel (scaledNoiseKernelLocal κ s hs) := Kernel.IsMarkovKernel.map _ measurable_mul

private lemma scaledNoiseKernelLocal_apply {α : Type*} [MeasurableSpace α]
    (κ : ProbabilityTheory.Kernel α ℝ) [IsMarkovKernel κ] (s : α → ℝ) (hs : Measurable s)
    (x : α) : scaledNoiseKernelLocal κ s hs x = (κ x).map (fun e => s x * e) := by
  rw [scaledNoiseKernelLocal, Kernel.map_apply _ measurable_mul, Kernel.prod_apply,
    Kernel.deterministic_apply]
  ext t ht
  rw [Measure.map_apply measurable_mul ht, Measure.map_apply (measurable_const_mul (s x)) ht,
    Measure.prod_apply (measurable_mul ht), lintegral_dirac' _
      (measurable_measure_prodMk_left (measurable_mul ht))]; rfl

private lemma condQuantileBalance_scaled_boolSign {α : Type*} [MeasurableSpace α]
    (s : α → ℝ) (hs : Measurable s) (hs_pos : ∀ x, s x ≠ 0) (x : α) :
    condQuantileBalance
      (scaledNoiseKernelLocal
        (ProbabilityTheory.Kernel.const α (rademacherBoolMeasure.map boolSign)) s hs) x =
      1 / 2 := by
  let κ₀ : ProbabilityTheory.Kernel α ℝ :=
    ProbabilityTheory.Kernel.const α (rademacherBoolMeasure.map boolSign)
  let κ : ProbabilityTheory.Kernel α ℝ := scaledNoiseKernelLocal κ₀ s hs
  have hsym : (κ x).map (fun e => -e) = κ x := by
    rw [scaledNoiseKernelLocal_apply, ProbabilityTheory.Kernel.const_apply,
      Measure.map_map measurable_neg (measurable_const_mul (s x))]
    have hcomp : (fun e : ℝ => -e) ∘ (fun e : ℝ => s x * e) =
        (fun e : ℝ => s x * e) ∘ (fun e : ℝ => -e) := by
      ext e; simp
    rw [hcomp, ← Measure.map_map (measurable_const_mul (s x)) measurable_neg, boolSign_map_neg]
  have h0 : (κ x) {0} = 0 := by
    rw [scaledNoiseKernelLocal_apply, ProbabilityTheory.Kernel.const_apply,
      Measure.map_apply (measurable_const_mul (s x)) (measurableSet_singleton 0),
      Measure.map_apply measurable_boolSign
        ((measurable_const_mul (s x)) (measurableSet_singleton 0))]
    have hpre : boolSign ⁻¹' ((fun e : ℝ => s x * e) ⁻¹' {0}) = ∅ := by
      ext b
      cases b <;> simp [boolSign, hs_pos x]
    rw [hpre, measure_empty]
  exact condQuantileBalance_eq_half_of_symmetric κ x hsym h0

private lemma span_pair_ne_eq_top {v w : EuclideanSpace ℝ (Fin 2)}
    (hdet : v 0 * w 1 - v 1 * w 0 ≠ 0) :
    Submodule.span ℝ ({v, w} : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  let D : ℝ := v 0 * w 1 - v 1 * w 0
  let a : ℝ := (z 0 * w 1 - z 1 * w 0) / D
  let b : ℝ := (v 0 * z 1 - v 1 * z 0) / D
  have hcomb : a • v + b • w = z := by
    ext j
    fin_cases j <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, a, b]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
        dsimp only [D]
        ring
  rw [← hcomb]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))

private lemma span_dir4_eq_top (S : Finset (Fin 4)) (hS : S.card = 2) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let dir : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁, e₀ + e₁, e₀ - e₁]
    Submodule.span ℝ (S.image dir : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
  intro e₀ e₁ dir
  rcases Finset.card_eq_two.mp hS with ⟨i, j, hij, rfl⟩
  rw [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton,
    Set.image_insert_eq, Set.image_singleton]
  refine span_pair_ne_eq_top ?_
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    (simp only [dir, e₀, e₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.single_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue]; norm_num)

private lemma span_dir5_eq_top (S : Finset (Fin 5)) (hS : S.card = 2) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let dir : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
      ![e₀, e₁, e₀ + e₁, e₀ - e₁, e₀ + (2 : ℝ) • e₁]
    Submodule.span ℝ (S.image dir : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
  intro e₀ e₁ dir
  rcases Finset.card_eq_two.mp hS with ⟨i, j, hij, rfl⟩
  rw [Finset.coe_image, Finset.coe_insert, Finset.coe_singleton,
    Set.image_insert_eq, Set.image_singleton]
  refine span_pair_ne_eq_top ?_
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [dir, e₀, e₁] <;> norm_num

private lemma ae_map_eq_at_atom {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X : Ω → α} {f g : α → β}
    (h : f =ᵐ[μ.map X] g) {x : α} (hx : (μ.map X) {x} ≠ 0) : f x = g x := by
  rw [Filter.EventuallyEq, ae_iff] at h
  by_contra hne
  exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hne) h)

private lemma heteroscedastic_generalPosition_witness {m : ℕ} (hm : 2 ≤ m)
    (dir : Fin m → EuclideanSpace ℝ (Fin 2))
    (hspan_dir : ∀ S : Finset (Fin m), S.card = 2 →
      Submodule.span ℝ (S.image dir : Set (EuclideanSpace ℝ (Fin 2))) = ⊤)
    (hdir_ne : ∀ i, dir i ≠ 0)
    (α : ℝ) (hα0 : 0 ≤ α) (hk_eq : kThreshold m α (1 / 2) = 2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin m → Ω → EuclideanSpace ℝ (Fin 2)) (ε Y Yhat : Fin m → Ω → ℝ)
      (θStar : EuclideanSpace ℝ (Fin 2))
      (κ : Fin m → ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 2)) ℝ)
      (_ : ∀ i, IsMarkovKernel (κ i))
      (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)),
      θStar ≠ 0 ∧
      (∀ i, P.map (fun ω => (X i ω, ε i ω)) = P.map (X i) ⊗ₘ κ i) ∧
      (∀ i x, condQuantileBalance (κ i) x = 1 / 2) ∧
      (∃ x₁ x₂, κ ⟨0, by omega⟩ x₁ ≠ κ ⟨0, by omega⟩ x₂) ∧
      CondIndepNoise ε X hX_vec hX P ∧
      (∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω)) ∧
      ((fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω)) ∧
      (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, (1 / 2 : ℝ) ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∧
      (∀ i, ∀ᵐ x ∂(P.map (X i)), (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P x) ∧
      (∀ i x, (P.map (X i)) {x} ≠ 0 →
        (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P x) ∧
      (∀ i ω, (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P (X i ω)) ∧
      (∀ ω (S : Finset (Fin m)), S.card = kThreshold m α (1 / 2) →
        Submodule.span ℝ (S.image (fun i => X i ω) : Set (EuclideanSpace ℝ (Fin 2))) = ⊤) ∧
      (∀ ω, IsCompact (riiConfidenceRegion α (1 / 2)
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω))) ∧
      (∀ ω, ∃ M₀ : ℝ, ∀ M, M₀ ≤ M →
        milpShadowSet (kThreshold m α (1 / 2)) M
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) =
        riiConfidenceRegion α (1 / 2)
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)) ∧
      1 - α ≤ P.real {ω | θStar ∈ riiConfidenceRegion α (1 / 2)
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)} := by
  let Ω := Fin m → Bool × Bool
  let P : Measure Ω :=
    Measure.pi (fun _ : Fin m => rademacherBoolMeasure.prod rademacherBoolMeasure)
  let scale : Bool → ℝ := fun b => if b then 1 else 2
  let X : Fin m → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω => scale (ω i).1 • dir i
  let η : Fin m → Ω → ℝ := fun i ω => boolSign (ω i).2
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => ‖x‖ + 1
  let ε : Fin m → Ω → ℝ := fun i ω => s (X i ω) * η i ω
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let θStar : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀ - (3 : ℝ) • e₁
  let Y : Fin m → Ω → ℝ := fun i ω => linearResponse θStar (X i ω) (ε i ω)
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let pred : (Fin m → EuclideanSpace ℝ (Fin 2)) → Fin m → ℝ := fun x i =>
    ⟪θStar, x i⟫_ℝ + Real.sin (‖x i‖ ^ 2) + (x i0 (0 : Fin 2)) * (x i1 (1 : Fin 2))
  let Yhat : Fin m → Ω → ℝ := fun i ω => pred (fun j => X j ω) i
  have hscale_meas : Measurable scale := Measurable.of_discrete
  have hs_meas : Measurable s := continuous_norm.measurable.add measurable_const
  have hs_pos : ∀ x, s x ≠ 0 := fun x => by dsimp only [s]; linarith [norm_nonneg x]
  have hX : ∀ i, Measurable (X i) := fun i =>
    (hscale_meas.comp (measurable_fst.comp (measurable_pi_apply i))).smul_const (dir i)
  have hX_vec : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hX
  have hη : ∀ i, Measurable (η i) := fun i =>
    measurable_boolSign.comp (measurable_snd.comp (measurable_pi_apply i))
  have hε : ∀ i, Measurable (ε i) := fun i => (hs_meas.comp (hX i)).mul (hη i)
  have hY : ∀ i, Measurable (Y i) := fun i =>
    (rfl : Y i = fun ω => ⟪θStar, X i ω⟫_ℝ + ε i ω) ▸
      ((innerSL ℝ θStar).continuous.measurable.comp (hX i)).add (hε i)
  have hpred : Measurable pred := measurable_pi_iff.mpr fun i =>
    (((innerSL ℝ θStar).continuous.measurable.comp (measurable_pi_apply i)).add
      (Real.measurable_sin.comp
        ((continuous_norm.measurable.comp (measurable_pi_apply i)).pow_const 2))).add
      (((PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable.comp (measurable_pi_apply i0)).mul
        ((PiLp.continuous_apply 2 (fun _ => ℝ) 1).measurable.comp (measurable_pi_apply i1)))
  have hYhat : ∀ i, Measurable (Yhat i) := fun i =>
    (measurable_pi_apply i).comp (hpred.comp hX_vec)
  have hθStar_ne : θStar ≠ 0 := fun h0 => by
    have hcoord := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0
    simp [θStar, e₀, e₁] at hcoord
  let baseKernel : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 2)) ℝ :=
    ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin 2))
      (rademacherBoolMeasure.map boolSign)
  let κ : Fin m → ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 2)) ℝ :=
    fun _ => scaledNoiseKernelLocal baseKernel s hs_meas
  let fX : Fin m → Bool → EuclideanSpace ℝ (Fin 2) := fun i b => scale b • dir i
  have hfX : ∀ i, Measurable (fX i) := fun i => hscale_meas.smul_const (dir i)
  have hev : ∀ i, P.map (Function.eval i) = rademacherBoolMeasure.prod rademacherBoolMeasure :=
    fun i => (measurePreserving_eval (fun _ : Fin m =>
      rademacherBoolMeasure.prod rademacherBoolMeasure) i).map_eq
  have hmap_X : ∀ i, P.map (X i) = rademacherBoolMeasure.map (fX i) := fun i => by
    rw [show X i = fX i ∘ Prod.fst ∘ Function.eval i from rfl,
      ← Measure.map_map (hfX i) (measurable_fst.comp (measurable_pi_apply i)),
      ← Measure.map_map measurable_fst (measurable_pi_apply i), hev i,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hε_disint : ∀ i, P.map (fun ω => (X i ω, ε i ω)) = P.map (X i) ⊗ₘ κ i := by
    intro i
    let g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
      fun p => (p.1, s p.1 * p.2)
    have hg : Measurable g :=
      measurable_fst.prodMk ((hs_meas.comp measurable_fst).mul measurable_snd)
    have hmap_ε : P.map (fun ω => (X i ω, ε i ω)) =
        ((rademacherBoolMeasure.map (fX i)).prod
          (rademacherBoolMeasure.map boolSign)).map g := by
      rw [Measure.map_prod_map rademacherBoolMeasure rademacherBoolMeasure
          (hfX i) measurable_boolSign, ← hev i,
        Measure.map_map ((hfX i).prodMap measurable_boolSign) (measurable_pi_apply i),
        Measure.map_map hg
          (((hfX i).prodMap measurable_boolSign).comp (measurable_pi_apply i))]
      rfl
    rw [hmap_ε, ← hmap_X i]
    ext A hA
    rw [Measure.map_apply hg hA, Measure.prod_apply (hg hA), Measure.compProd_apply hA]
    refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [κ]
    rw [scaledNoiseKernelLocal_apply, ProbabilityTheory.Kernel.const_apply,
      Measure.map_apply (measurable_const_mul (s x)) (measurable_prodMk_left hA)]
    rfl
  have hε_cond : ∀ i, ProbabilityTheory.condDistrib (ε i) (X i) P =ᵐ[P.map (X i)] κ i :=
    fun i => condDistrib_ae_eq_of_measure_eq_compProd (hX i).aemeasurable (hε i).aemeasurable
      (hε_disint i)
  have hκ_bal : ∀ i x, condQuantileBalance (κ i) x = 1 / 2 :=
    fun _ x => condQuantileBalance_scaled_boolSign s hs_meas hs_pos x
  have hκ_het : ∃ x₁ x₂, κ i0 x₁ ≠ κ i0 x₂ := by
    refine ⟨dir i0, (2 : ℝ) • dir i0, fun heq => ?_⟩
    have hnorm_pos : 0 < ‖dir i0‖ := norm_pos_iff.mpr (hdir_ne i0)
    let y : ℝ := s (dir i0) * 1
    have h1 : κ i0 (dir i0) {y} = (1 / 2 : ℝ≥0∞) := by
      have hpre1 : (fun e : ℝ => s (dir i0) * e) ⁻¹' {y} = {1} := by
        ext e; simp [y, hs_pos (dir i0)]
      have hpre2 : boolSign ⁻¹' {1} = {true} := by
        ext b
        cases b
        · simp only [Set.mem_preimage, Set.mem_singleton_iff, boolSign_false, Bool.false_eq_true,
            iff_false]
          norm_num
        · simp [boolSign]
      dsimp only [κ]
      rw [scaledNoiseKernelLocal_apply, ProbabilityTheory.Kernel.const_apply,
        Measure.map_apply (measurable_const_mul (s (dir i0))) (measurableSet_singleton y),
        hpre1, Measure.map_apply measurable_boolSign (measurableSet_singleton (1 : ℝ)),
        hpre2, rademacherBoolMeasure, add_apply, smul_apply, smul_apply]
      simp
    have h2 : κ i0 ((2 : ℝ) • dir i0) {y} = 0 := by
      have hne_pos : s ((2 : ℝ) • dir i0) * 1 ≠ y := by
        simp only [y, s, norm_smul, Real.norm_ofNat, mul_one]; linarith
      have hne_neg : s ((2 : ℝ) • dir i0) * (-1) ≠ y := by
        simp only [y, s, norm_smul, Real.norm_ofNat]; linarith [norm_nonneg (dir i0)]
      have hpre : boolSign ⁻¹' ((fun e : ℝ => s ((2 : ℝ) • dir i0) * e) ⁻¹' {y}) = ∅ := by
        ext b
        cases b
        · exact iff_of_false hne_neg False.elim
        · exact iff_of_false hne_pos False.elim
      dsimp only [κ]
      rw [scaledNoiseKernelLocal_apply, ProbabilityTheory.Kernel.const_apply,
        Measure.map_apply (measurable_const_mul (s ((2 : ℝ) • dir i0))) (measurableSet_singleton y),
        Measure.map_apply measurable_boolSign
          ((measurable_const_mul (s ((2 : ℝ) • dir i0))) (measurableSet_singleton y)),
        hpre, measure_empty]
    have h12 : (1 / 2 : ℝ≥0∞) = 0 := h1.symm.trans (heq ▸ h2)
    norm_num at h12
  have hIndep_pair : ProbabilityTheory.iIndepFun (fun i ω => (X i ω, ε i ω)) P :=
    iIndepFun_pi fun i => ((hscale_meas.comp measurable_fst).smul_const (dir i) |>.prodMk
      ((hs_meas.comp ((hscale_meas.comp measurable_fst).smul_const (dir i))).mul
        (measurable_boolSign.comp measurable_snd))).aemeasurable
  have hNoise : CondIndepNoise ε X hX_vec hX P :=
    condIndepNoise_of_iIndepFun hX_vec hX hε hIndep_pair
  have hX_indep : ProbabilityTheory.iIndepFun X P :=
    hIndep_pair.comp (fun _ p => p.1) (fun _ => measurable_fst)
  have hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω) :=
    condIndepFun_of_deterministic_pred hX_vec (measurable_pi_iff.mpr hY)
      (fun x (_ : Unit) => pred x) () hpred
  have hA2_ae : ∀ i, ∀ᵐ x ∂(P.map (X i)), (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P x :=
    fun i => by filter_upwards [hε_cond i] with x hx; rw [noiseQuantileBalance_def,
      condQuantileBalance_def, hx, ← condQuantileBalance_def, hκ_bal i x]
  have hA2_atom : ∀ i x, (P.map (X i)) {x} ≠ 0 →
      (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P x := fun i x hx => by
    rw [noiseQuantileBalance_def, condQuantileBalance_def, ae_map_eq_at_atom (hε_cond i) hx,
      ← condQuantileBalance_def, hκ_bal i x]
  have hX_atom_pos : ∀ i ω, (P.map (X i)) {X i ω} ≠ 0 := fun i ω h0 => by
    rw [hmap_X i, Measure.map_apply (hfX i) (measurableSet_singleton (X i ω))] at h0
    have hrad0 : rademacherBoolMeasure {(ω i).1} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr rfl) h0
    cases h : (ω i).1 <;>
      rw [h, rademacherBoolMeasure, add_apply, smul_apply, smul_apply] at hrad0 <;>
      simp at hrad0
  have hA2_omega : ∀ i ω, (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P (X i ω) :=
    fun i ω => hA2_atom i (X i ω) (hX_atom_pos i ω)
  have hA2_int : ∀ i, (1 / 2 : ℝ) ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P :=
    fun i => expectation_ge_of_ae_ge (ε i) (X i) (hX i) P
      (ae_of_ae_map (hX i).aemeasurable (hA2_ae i))
  have hspan_omega : ∀ ω (S : Finset (Fin m)), S.card = kThreshold m α (1 / 2) →
      Submodule.span ℝ (S.image (fun i => X i ω) : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
    intro ω S hS
    rw [hk_eq] at hS
    have hle : Submodule.span ℝ (S.image dir : Set (EuclideanSpace ℝ (Fin 2))) ≤
        Submodule.span ℝ (S.image (fun i => X i ω) : Set (EuclideanSpace ℝ (Fin 2))) :=
      Submodule.span_le.mpr fun y hy => by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨i, hi, rfl⟩
        have hXi : X i ω ∈ Submodule.span ℝ
            (S.image (fun j => X j ω) : Set (EuclideanSpace ℝ (Fin 2))) :=
          Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem (fun j => X j ω) hi))
        have hsc_ne : scale (ω i).1 ≠ 0 := by cases (ω i).1 <;> norm_num [scale]
        simpa [X, smul_smul, inv_mul_cancel₀ hsc_ne] using
          Submodule.smul_mem _ (scale (ω i).1)⁻¹ hXi
    rw [hspan_dir S hS] at hle
    exact top_le_iff.mp hle
  have hcompact : ∀ ω, IsCompact (riiConfidenceRegion α (1 / 2)
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)) := fun ω =>
    isCompact_riiConfidenceRegion_of_forall_span_eq_top α (1 / 2)
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) (hspan_omega ω)
  have hmilp : ∀ ω, ∃ M₀ : ℝ, ∀ M, M₀ ≤ M →
      milpShadowSet (kThreshold m α (1 / 2)) M
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) =
      riiConfidenceRegion α (1 / 2)
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) := fun ω =>
    exists_bigMThreshold_rii_of_isBounded α (1 / 2)
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)
      (isBounded_riiConfidenceRegion_of_forall_span_eq_top α (1 / 2)
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) (hspan_omega ω))
  have hcov : 1 - α ≤ P.real {ω | θStar ∈ riiConfidenceRegion α (1 / 2)
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)} :=
    riiConfidenceRegion_coverage θStar hX_vec hX hε hYhat (fun _ _ => rfl)
      hNoise hPred hα0 (by norm_num) (by norm_num) (Or.inl ⟨hX_indep, hA2_int⟩)
  exact ⟨Ω, inferInstance, inferInstance, P, inferInstance, X, ε, Y, Yhat, θStar,
    κ, inferInstance, hX_vec, hX, hθStar_ne, hε_disint, hκ_bal, hκ_het, hNoise,
    fun _ _ => rfl, hPred, ⟨hX_indep, hA2_int⟩, hA2_ae, hA2_atom, hA2_omega,
    hspan_omega, hcompact, hmilp, hcov⟩

private lemma kThreshold_eq_two_of_binomTail {m : ℕ} (hm : 3 ≤ m) {α b : ℝ}
    (h2 : 1 - α ≤ binomTail m 2 b) (h3 : binomTail m 3 b < 1 - α)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : kThreshold m α b = 2 := by
  rw [kThreshold_def]
  refine le_antisymm (csSup_le' fun k hk => by
    by_contra hk2
    have hle := (binomTail_antitone_left m hb0 hb1 (by omega : 3 ≤ k)).trans_lt h3
    linarith [hk.2]) (le_csSup ⟨m, fun _ hk => hk.1⟩ ⟨by omega, h2⟩)

private lemma kThreshold_4_five_sixteenths :
    kThreshold 4 (5 / 16) (1 / 2) = 2 := by
  refine kThreshold_eq_two_of_binomTail (by omega) ?_ ?_ (by norm_num) (by norm_num)
  · rw [binomTail_def, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self]; norm_num
  · rw [binomTail_def, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self]; norm_num

private lemma kThreshold_5_quarter :
    kThreshold 5 (1 / 4) (1 / 2) = 2 := by
  refine kThreshold_eq_two_of_binomTail (by omega) ?_ ?_ (by norm_num) (by norm_num)
  · rw [binomTail_def, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self]; norm_num
  · rw [binomTail_def, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.Icc_self, Finset.sum_singleton]
    simp only [Nat.choose_succ_succ, Nat.choose_zero_right, Nat.choose_self]; norm_num

/-- Full joint intended-domain inhabitation witness (`d = 2`, `m = 4`, `α = 5 / 16`, `b = 1 / 2`):
`kThreshold 4 (5 / 16) (1 / 2) = kThresholdPositive 4 (5 / 16) (1 / 2) = 2 = d`, general-position
random covariates around `{e₀, e₁, e₀ + e₁, e₀ - e₁}`, heteroscedastic symmetric noise, a
nonlinear cross-sample predictor `Yhat`, `CondIndepNoise`, predictor conditional independence,
expected and almost-everywhere conditional quantile balance bounds, universal `2`-subset spanning,
compactness and exact Big-M MILP equivalence for all realizations, and finite-sample
`1 - α = 11 / 16` coverage. -/
theorem joint_intended_domain_witness :
    kThreshold 4 (5 / 16) (1 / 2) = 2 ∧
    kThresholdPositive 4 (5 / 16) (1 / 2) = 2 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 4 → Ω → EuclideanSpace ℝ (Fin 2)) (ε Y Yhat : Fin 4 → Ω → ℝ)
      (θStar : EuclideanSpace ℝ (Fin 2))
      (κ : Fin 4 → ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 2)) ℝ)
      (_ : ∀ i, IsMarkovKernel (κ i))
      (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)),
      θStar ≠ 0 ∧
      (∀ i, P.map (fun ω => (X i ω, ε i ω)) = P.map (X i) ⊗ₘ κ i) ∧
      (∀ i x, condQuantileBalance (κ i) x = 1 / 2) ∧
      (∃ x₁ x₂, κ 0 x₁ ≠ κ 0 x₂) ∧
      CondIndepNoise ε X hX_vec hX P ∧
      (∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω)) ∧
      ((fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω)) ∧
      (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, (1 / 2 : ℝ) ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∧
      (∀ i, ∀ᵐ x ∂(P.map (X i)), (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P x) ∧
      (∀ i x, (P.map (X i)) {x} ≠ 0 →
        (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P x) ∧
      (∀ i ω, (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P (X i ω)) ∧
      (∀ ω (S : Finset (Fin 4)), S.card = kThreshold 4 (5 / 16) (1 / 2) →
        Submodule.span ℝ (S.image (fun i => X i ω) : Set (EuclideanSpace ℝ (Fin 2))) = ⊤) ∧
      (∀ ω, IsCompact (riiConfidenceRegion (5 / 16) (1 / 2)
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω))) ∧
      (∀ ω, ∃ M₀ : ℝ, ∀ M, M₀ ≤ M →
        milpShadowSet (kThreshold 4 (5 / 16) (1 / 2)) M
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) =
        riiConfidenceRegion (5 / 16) (1 / 2)
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)) ∧
      1 - (5 / 16 : ℝ) ≤ P.real {ω | θStar ∈ riiConfidenceRegion (5 / 16) (1 / 2)
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)} := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let dir : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁, e₀ + e₁, e₀ - e₁]
  have hdir_ne : ∀ i, dir i ≠ 0 := fun i h0 => by
    fin_cases i
    · have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0; simp [dir, e₀] at h
    · have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h0; simp [dir, e₁] at h
    · have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0; simp [dir, e₀, e₁] at h
    · have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0; simp [dir, e₀, e₁] at h
  have hk_pos : kThresholdPositive 4 (5 / 16) (1 / 2) = 2 := by
    rw [kThresholdPositive_eq_kThreshold_of_le (by omega) (by norm_num),
      kThreshold_4_five_sixteenths]
  exact ⟨kThreshold_4_five_sixteenths, hk_pos,
    heteroscedastic_generalPosition_witness (by omega) dir span_dir4_eq_top hdir_ne
      (5 / 16) (by norm_num) kThreshold_4_five_sixteenths⟩

/-- Full joint intended-domain inhabitation witness at significance level `α = 1 / 4` (`d = 2`,
`m = 5`, `b = 1 / 2`, `1 - α = 3 / 4`): `kThreshold 5 (1 / 4) (1 / 2) = 2 = d`, achieving all
coverage, heteroscedasticity, nonlinearity, compactness, and Big-M MILP equivalence properties
simultaneously. -/
theorem joint_intended_domain_witness_quarter :
    kThreshold 5 (1 / 4) (1 / 2) = 2 ∧
    kThresholdPositive 5 (1 / 4) (1 / 2) = 2 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 5 → Ω → EuclideanSpace ℝ (Fin 2)) (ε Y Yhat : Fin 5 → Ω → ℝ)
      (θStar : EuclideanSpace ℝ (Fin 2))
      (κ : Fin 5 → ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 2)) ℝ)
      (_ : ∀ i, IsMarkovKernel (κ i))
      (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)),
      θStar ≠ 0 ∧
      (∀ i, P.map (fun ω => (X i ω, ε i ω)) = P.map (X i) ⊗ₘ κ i) ∧
      (∀ i x, condQuantileBalance (κ i) x = 1 / 2) ∧
      (∃ x₁ x₂, κ 0 x₁ ≠ κ 0 x₂) ∧
      CondIndepNoise ε X hX_vec hX P ∧
      (∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω)) ∧
      ((fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω)) ∧
      (ProbabilityTheory.iIndepFun X P ∧
        ∀ i, (1 / 2 : ℝ) ≤ ∫ ω, noiseQuantileBalance (ε i) (X i) P (X i ω) ∂P) ∧
      (∀ i, ∀ᵐ x ∂(P.map (X i)), (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P x) ∧
      (∀ i x, (P.map (X i)) {x} ≠ 0 →
        (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P x) ∧
      (∀ i ω, (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P (X i ω)) ∧
      (∀ ω (S : Finset (Fin 5)), S.card = kThreshold 5 (1 / 4) (1 / 2) →
        Submodule.span ℝ (S.image (fun i => X i ω) : Set (EuclideanSpace ℝ (Fin 2))) = ⊤) ∧
      (∀ ω, IsCompact (riiConfidenceRegion (1 / 4) (1 / 2)
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω))) ∧
      (∀ ω, ∃ M₀ : ℝ, ∀ M, M₀ ≤ M →
        milpShadowSet (kThreshold 5 (1 / 4) (1 / 2)) M
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) =
        riiConfidenceRegion (1 / 4) (1 / 2)
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)) ∧
      1 - (1 / 4 : ℝ) ≤ P.real {ω | θStar ∈ riiConfidenceRegion (1 / 4) (1 / 2)
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)} := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let dir : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
    ![e₀, e₁, e₀ + e₁, e₀ - e₁, e₀ + (2 : ℝ) • e₁]
  have hdir_ne : ∀ i, dir i ≠ 0 := fun i h0 => by
    fin_cases i
    · have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0; simp [dir, e₀] at h
    · have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h0; simp [dir, e₁] at h
    · have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0; simp [dir, e₀, e₁] at h
    · have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0; simp [dir, e₀, e₁] at h
    · have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0; simp [dir, e₀, e₁] at h
  have hk_pos : kThresholdPositive 5 (1 / 4) (1 / 2) = 2 := by
    rw [kThresholdPositive_eq_kThreshold_of_le (by omega) (by norm_num),
      kThreshold_5_quarter]
  exact ⟨kThreshold_5_quarter, hk_pos,
    heteroscedastic_generalPosition_witness (by omega) dir span_dir5_eq_top hdir_ne
      (1 / 4) (by norm_num) kThreshold_5_quarter⟩

private lemma condIndep_of_indep_join_local {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {m₁ m₂ m₃ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (hIndep : Indep (m₁ ⊔ m₂) m₃ P) : CondIndep m₁ m₂ m₃ hm₁ P := by
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hm₂ hm₁ hm₃ fun H hH => ?_
  have hH' : StronglyMeasurable[⊥ ⊔ m₃] (H.indicator (fun _ => (1 : ℝ))) := by
    rw [bot_sup_eq]; exact stronglyMeasurable_const.indicator hH
  have hint : Integrable (H.indicator (fun _ => (1 : ℝ))) P :=
    Integrable.indicator (integrable_const 1) (hm₃ H hH)
  have h1 : P[H.indicator (fun _ => (1 : ℝ)) | m₂ ⊔ m₁] =ᵐ[P]
      P[H.indicator (fun _ => (1 : ℝ)) | ⊥] := by
    rw [sup_comm]
    exact hIndep.condExp_eq_of_le_of_stronglyMeasurable_sup bot_le (sup_le hm₁ hm₂) hm₃ hH' hint
  have h2 : P[H.indicator (fun _ => (1 : ℝ)) | m₁] =ᵐ[P]
      P[H.indicator (fun _ => (1 : ℝ)) | ⊥] :=
    (indep_of_indep_of_le_left hIndep le_sup_left).condExp_eq_of_le_of_stronglyMeasurable_sup
      bot_le hm₁ hm₃ hH' hint
  exact h1.trans h2.symm

/-- Dependent-covariate intended-domain witness (`d = 2`, `m = 4`, `α = 5 / 16`, `b = 1 / 2`):
covariates share a common random scale factor so `¬ iIndepFun X P` (breaking mutual covariate
independence), while the almost-everywhere conditional quantile balance bound
(`∀ᵐ x ∂(P.map (X i)), 1 / 2 ≤ d_{εᵢ}(x)`) and `CondIndepNoise` hold alongside heteroscedasticity,
nonlinear prediction, universal `2`-subset spanning, compactness, Big-M MILP equivalence, and
`1 - α = 11 / 16` coverage. -/
theorem dependent_covariates_intended_domain_witness :
    kThreshold 4 (5 / 16) (1 / 2) = 2 ∧
    kThresholdPositive 4 (5 / 16) (1 / 2) = 2 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin 4 → Ω → EuclideanSpace ℝ (Fin 2)) (ε Y Yhat : Fin 4 → Ω → ℝ)
      (θStar : EuclideanSpace ℝ (Fin 2))
      (κ : Fin 4 → ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 2)) ℝ)
      (_ : ∀ i, IsMarkovKernel (κ i))
      (hX_vec : Measurable fun ω i => X i ω) (hX : ∀ i, Measurable (X i)),
      θStar ≠ 0 ∧
      ¬ ProbabilityTheory.iIndepFun X P ∧
      (∀ i, P.map (fun ω => (X i ω, ε i ω)) = P.map (X i) ⊗ₘ κ i) ∧
      (∀ i x, condQuantileBalance (κ i) x = 1 / 2) ∧
      (∃ x₁ x₂, κ 0 x₁ ≠ κ 0 x₂) ∧
      CondIndepNoise ε X hX_vec hX P ∧
      (∀ i ω, Y i ω = linearResponse θStar (X i ω) (ε i ω)) ∧
      ((fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω)) ∧
      (∀ i, ∀ᵐ x ∂(P.map (X i)), (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P x) ∧
      (∀ ω (S : Finset (Fin 4)), S.card = kThreshold 4 (5 / 16) (1 / 2) →
        Submodule.span ℝ (S.image (fun i => X i ω) : Set (EuclideanSpace ℝ (Fin 2))) = ⊤) ∧
      (∀ ω, IsCompact (riiConfidenceRegion (5 / 16) (1 / 2)
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω))) ∧
      (∀ ω, ∃ M₀ : ℝ, ∀ M, M₀ ≤ M →
        milpShadowSet (kThreshold 4 (5 / 16) (1 / 2)) M
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) =
        riiConfidenceRegion (5 / 16) (1 / 2)
          (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)) ∧
      1 - (5 / 16 : ℝ) ≤ P.real {ω | θStar ∈ riiConfidenceRegion (5 / 16) (1 / 2)
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)} := by
  let Ω := Bool × (Fin 4 → Bool)
  let P2 : Measure (Fin 4 → Bool) := Measure.pi (fun _ : Fin 4 => rademacherBoolMeasure)
  let P : Measure Ω := rademacherBoolMeasure.prod P2
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let dir : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![e₀, e₁, e₀ + e₁, e₀ - e₁]
  have hdir_ne : ∀ i, dir i ≠ 0 := fun i h0 => by
    fin_cases i
    · have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0; simp [dir, e₀] at h
    · have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h0; simp [dir, e₁] at h
    · have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0; simp [dir, e₀, e₁] at h
    · have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0; simp [dir, e₀, e₁] at h
  let scale : Bool → ℝ := fun b => if b then 1 else 2
  let X : Fin 4 → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω => scale ω.1 • dir i
  let η : Fin 4 → Ω → ℝ := fun i ω => boolSign (ω.2 i)
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => ‖x‖ + 1
  let ε : Fin 4 → Ω → ℝ := fun i ω => s (X i ω) * η i ω
  let θStar : EuclideanSpace ℝ (Fin 2) := (2 : ℝ) • e₀ - (3 : ℝ) • e₁
  let Y : Fin 4 → Ω → ℝ := fun i ω => linearResponse θStar (X i ω) (ε i ω)
  let pred : (Fin 4 → EuclideanSpace ℝ (Fin 2)) → Fin 4 → ℝ := fun x i =>
    ⟪θStar, x i⟫_ℝ + Real.sin (‖x i‖ ^ 2) + (x 0 (0 : Fin 2)) * (x 1 (1 : Fin 2))
  let Yhat : Fin 4 → Ω → ℝ := fun i ω => pred (fun j => X j ω) i
  have hscale_meas : Measurable scale := Measurable.of_discrete
  have hs_meas : Measurable s := continuous_norm.measurable.add measurable_const
  have hs_pos : ∀ x, s x ≠ 0 := fun x => by dsimp only [s]; linarith [norm_nonneg x]
  have hX : ∀ i, Measurable (X i) := fun i =>
    (hscale_meas.comp measurable_fst).smul_const (dir i)
  have hX_vec : Measurable (fun ω i => X i ω) := measurable_pi_iff.mpr hX
  have hη : ∀ i, Measurable (η i) := fun i =>
    measurable_boolSign.comp ((measurable_pi_apply i).comp measurable_snd)
  have hε : ∀ i, Measurable (ε i) := fun i => (hs_meas.comp (hX i)).mul (hη i)
  have hY : ∀ i, Measurable (Y i) := fun i =>
    (rfl : Y i = fun ω => ⟪θStar, X i ω⟫_ℝ + ε i ω) ▸
      ((innerSL ℝ θStar).continuous.measurable.comp (hX i)).add (hε i)
  have hpred : Measurable pred := measurable_pi_iff.mpr fun i =>
    (((innerSL ℝ θStar).continuous.measurable.comp (measurable_pi_apply i)).add
      (Real.measurable_sin.comp
        ((continuous_norm.measurable.comp (measurable_pi_apply i)).pow_const 2))).add
      (((PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable.comp (measurable_pi_apply 0)).mul
        ((PiLp.continuous_apply 2 (fun _ => ℝ) 1).measurable.comp (measurable_pi_apply 1)))
  have hYhat : ∀ i, Measurable (Yhat i) := fun i =>
    (measurable_pi_apply i).comp (hpred.comp hX_vec)
  have hθStar_ne : θStar ≠ 0 := fun h0 => by
    have hcoord := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0
    simp [θStar, e₀, e₁] at hcoord
  have hX_not_indep : ¬ ProbabilityTheory.iIndepFun X P := by
    intro hind
    have h01 : IndepFun (X 0) (X 1) P := hind.indepFun (by decide : (0 : Fin 4) ≠ 1)
    have hpre_eq : ∀ i, X i ⁻¹' {dir i} = {ω : Ω | ω.1 = true} := fun i => by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, X]
      cases h : ω.1
      · simp only [scale, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true, iff_false]
        intro h2
        have h1 : (1 : ℝ) • dir i = (0 : ℝ) • dir i := by
          calc (1 : ℝ) • dir i = (2 : ℝ) • dir i - (1 : ℝ) • dir i := by module
            _ = dir i - dir i := by rw [h2, one_smul]
            _ = (0 : ℝ) • dir i := by simp
        rw [one_smul, zero_smul] at h1
        exact hdir_ne i h1
      · simp [scale]
    have htrue_meas : P {ω : Ω | ω.1 = true} = (1 / 2 : ℝ≥0∞) := by
      rw [show {ω : Ω | ω.1 = true} = Prod.fst ⁻¹' {true} from rfl,
        ← Measure.map_apply measurable_fst (measurableSet_singleton true),
        Measure.map_fst_prod, measure_univ, one_smul,
        rademacherBoolMeasure, add_apply, smul_apply, smul_apply]
      simp
    have hmul := h01.measure_inter_preimage_eq_mul {dir 0} {dir 1}
      (measurableSet_singleton (dir 0)) (measurableSet_singleton (dir 1))
    rw [hpre_eq 0, hpre_eq 1, Set.inter_self, htrue_meas] at hmul
    have hmul_real := congrArg ENNReal.toReal hmul
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat] at hmul_real
    norm_num at hmul_real
  let baseKernel : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 2)) ℝ :=
    ProbabilityTheory.Kernel.const (EuclideanSpace ℝ (Fin 2))
      (rademacherBoolMeasure.map boolSign)
  let κ : Fin 4 → ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 2)) ℝ :=
    fun _ => scaledNoiseKernelLocal baseKernel s hs_meas
  let fX : Fin 4 → Bool → EuclideanSpace ℝ (Fin 2) := fun i b => scale b • dir i
  have hfX : ∀ i, Measurable (fX i) := fun i => hscale_meas.smul_const (dir i)
  have hmap_X : ∀ i, P.map (X i) = rademacherBoolMeasure.map (fX i) := fun i => by
    rw [show X i = fX i ∘ Prod.fst from rfl,
      ← Measure.map_map (hfX i) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hε_disint : ∀ i, P.map (fun ω => (X i ω, ε i ω)) = P.map (X i) ⊗ₘ κ i := by
    intro i
    let g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ :=
      fun p => (p.1, s p.1 * p.2)
    have hg : Measurable g :=
      measurable_fst.prodMk ((hs_meas.comp measurable_fst).mul measurable_snd)
    have hev_i : P2.map (Function.eval i) = rademacherBoolMeasure :=
      (measurePreserving_eval (fun _ : Fin 4 => rademacherBoolMeasure) i).map_eq
    have hmap_pair : P.map (fun ω => (ω.1, ω.2 i)) =
        rademacherBoolMeasure.prod rademacherBoolMeasure := by
      have hproj : (fun ω : Ω => (ω.1, ω.2 i)) = Prod.map id (Function.eval i) := rfl
      rw [hproj, ← Measure.map_prod_map rademacherBoolMeasure P2 measurable_id
        (measurable_pi_apply i), Measure.map_id, hev_i]
    have hmap_ε : P.map (fun ω => (X i ω, ε i ω)) =
        ((rademacherBoolMeasure.map (fX i)).prod
          (rademacherBoolMeasure.map boolSign)).map g := by
      rw [Measure.map_prod_map rademacherBoolMeasure rademacherBoolMeasure
          (hfX i) measurable_boolSign, ← hmap_pair,
        Measure.map_map ((hfX i).prodMap measurable_boolSign)
          (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)),
        Measure.map_map hg
          (((hfX i).prodMap measurable_boolSign).comp
            (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))]
      rfl
    rw [hmap_ε, ← hmap_X i]
    ext A hA
    rw [Measure.map_apply hg hA, Measure.prod_apply (hg hA), Measure.compProd_apply hA]
    refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [κ]
    rw [scaledNoiseKernelLocal_apply, ProbabilityTheory.Kernel.const_apply,
      Measure.map_apply (measurable_const_mul (s x)) (measurable_prodMk_left hA)]
    rfl
  have hε_cond : ∀ i, ProbabilityTheory.condDistrib (ε i) (X i) P =ᵐ[P.map (X i)] κ i :=
    fun i => condDistrib_ae_eq_of_measure_eq_compProd (hX i).aemeasurable (hε i).aemeasurable
      (hε_disint i)
  have hκ_bal : ∀ i x, condQuantileBalance (κ i) x = 1 / 2 :=
    fun _ x => condQuantileBalance_scaled_boolSign s hs_meas hs_pos x
  have hκ_het : ∃ x₁ x₂, κ 0 x₁ ≠ κ 0 x₂ := by
    refine ⟨dir 0, (2 : ℝ) • dir 0, fun heq => ?_⟩
    have hnorm_pos : 0 < ‖dir 0‖ := norm_pos_iff.mpr (hdir_ne 0)
    let y : ℝ := s (dir 0) * 1
    have h1 : κ 0 (dir 0) {y} = (1 / 2 : ℝ≥0∞) := by
      have hpre1 : (fun e : ℝ => s (dir 0) * e) ⁻¹' {y} = {1} := by
        ext e; simp [y, hs_pos (dir 0)]
      have hpre2 : boolSign ⁻¹' {1} = {true} := by
        ext b
        cases b
        · simp only [Set.mem_preimage, Set.mem_singleton_iff, boolSign_false, Bool.false_eq_true,
            iff_false]
          norm_num
        · simp [boolSign]
      dsimp only [κ]
      rw [scaledNoiseKernelLocal_apply, ProbabilityTheory.Kernel.const_apply,
        Measure.map_apply (measurable_const_mul (s (dir 0))) (measurableSet_singleton y),
        hpre1, Measure.map_apply measurable_boolSign (measurableSet_singleton (1 : ℝ)),
        hpre2, rademacherBoolMeasure, add_apply, smul_apply, smul_apply]
      simp
    have h2 : κ 0 ((2 : ℝ) • dir 0) {y} = 0 := by
      have hne_pos : s ((2 : ℝ) • dir 0) * 1 ≠ y := by
        simp only [y, s, norm_smul, Real.norm_ofNat, mul_one]; linarith
      have hne_neg : s ((2 : ℝ) • dir 0) * (-1) ≠ y := by
        simp only [y, s, norm_smul, Real.norm_ofNat]; linarith [norm_nonneg (dir 0)]
      have hpre : boolSign ⁻¹' ((fun e : ℝ => s ((2 : ℝ) • dir 0) * e) ⁻¹' {y}) = ∅ := by
        ext b
        cases b
        · exact iff_of_false hne_neg False.elim
        · exact iff_of_false hne_pos False.elim
      dsimp only [κ]
      rw [scaledNoiseKernelLocal_apply, ProbabilityTheory.Kernel.const_apply,
        Measure.map_apply (measurable_const_mul (s ((2 : ℝ) • dir 0))) (measurableSet_singleton y),
        Measure.map_apply measurable_boolSign
          ((measurable_const_mul (s ((2 : ℝ) • dir 0))) (measurableSet_singleton y)),
        hpre, measure_empty]
    have h12 : (1 / 2 : ℝ≥0∞) = 0 := h1.symm.trans (heq ▸ h2)
    norm_num at h12
  have hNoise : CondIndepNoise ε X hX_vec hX P := by
    have hmX_le_fst : MeasurableSpace.comap (fun ω i => X i ω) inferInstance ≤
        MeasurableSpace.comap (Prod.fst : Ω → Bool) inferInstance := by
      rw [show (fun ω i => X i ω) = (fun b i => scale b • dir i) ∘ Prod.fst from rfl,
        ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono
        (measurable_pi_iff.mpr fun i => hscale_meas.smul_const (dir i)).comap_le
    have hη_indep_P2 :
        ProbabilityTheory.iIndepFun (fun i (v : Fin 4 → Bool) => boolSign (v i)) P2 :=
      iIndepFun_pi fun _ => measurable_boolSign.aemeasurable
    let fOpt : Option (Fin 4) → Ω → ℝ := fun o ω =>
      match o with
      | none => boolSign ω.1
      | some j => η j ω
    have hfOpt_meas : ∀ o, Measurable (fOpt o) := fun o => by
      cases o with
      | none => exact measurable_boolSign.comp measurable_fst
      | some j => exact hη j
    have hfOpt_indep : ProbabilityTheory.iIndepFun fOpt P := by
      rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hsets
      let S' : Finset (Fin 4) := S.biUnion fun o => match o with | none => ∅ | some j => {j}
      have hS'_mem : ∀ j, j ∈ S' ↔ some j ∈ S := fun j => by
        simp only [S', Finset.mem_biUnion]
        constructor
        · rintro ⟨o, ho, hj⟩
          cases o with
          | none => exact absurd hj (Finset.notMem_empty j)
          | some k => rw [Finset.mem_singleton] at hj; subst hj; exact ho
        · intro hj; exact ⟨some j, hj, Finset.mem_singleton_self j⟩
      have hS'_sets : ∀ j ∈ S', MeasurableSet (sets (some j)) :=
        fun j hj => hsets (some j) ((hS'_mem j).mp hj)
      let B : Set (Fin 4 → Bool) :=
        ⋂ j ∈ S', (fun v : Fin 4 → Bool => boolSign (v j)) ⁻¹' sets (some j)
      have hP2_B : P2 B =
          ∏ j ∈ S', P2 ((fun v : Fin 4 → Bool => boolSign (v j)) ⁻¹' sets (some j)) :=
        (ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mp hη_indep_P2) S' hS'_sets
      have hprod_S' : ∏ j ∈ S', P ((fun ω : Ω => boolSign (ω.2 j)) ⁻¹' sets (some j)) =
          ∏ o ∈ S.erase none, P (fOpt o ⁻¹' sets o) := by
        refine Finset.prod_bij (fun j _ => some j)
          (fun j hj => Finset.mem_erase.mpr ⟨Option.some_ne_none j, (hS'_mem j).mp hj⟩)
          (fun _ _ _ _ h => Option.some.inj h)
          (fun o ho => by
            rcases Finset.mem_erase.mp ho with ⟨hne, hoS⟩
            cases o with
            | none => exact absurd rfl hne
            | some j => exact ⟨j, (hS'_mem j).mpr hoS, rfl⟩)
          (fun _ _ => rfl)
      by_cases hnone : none ∈ S
      · let A : Set Bool := boolSign ⁻¹' sets none
        have hinter_eq : (⋂ o ∈ S, fOpt o ⁻¹' sets o) = A ×ˢ B := by
          ext ⟨b, v⟩
          simp only [Set.mem_iInter, Set.mem_preimage]
          constructor
          · intro h
            refine ⟨h none hnone, ?_⟩
            simp only [Set.mem_iInter, Set.mem_preimage, B]
            intro j hj
            simpa [fOpt] using h (some j) ((hS'_mem j).mp hj)
          · rintro ⟨hb, hv⟩ o ho
            simp only [Set.mem_iInter, Set.mem_preimage, B] at hv
            cases o with
            | none => exact hb
            | some j => simpa [fOpt] using hv j ((hS'_mem j).mpr ho)
        have hnone_pre : fOpt none ⁻¹' sets none = A ×ˢ Set.univ :=
          Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
        have hsome_pre : ∀ j, P ((fun ω : Ω => boolSign (ω.2 j)) ⁻¹' sets (some j)) =
            P2 ((fun v : Fin 4 → Bool => boolSign (v j)) ⁻¹' sets (some j)) := fun j => by
          have hpre : (fun ω : Ω => boolSign (ω.2 j)) ⁻¹' sets (some j) =
              Set.univ ×ˢ ((fun v : Fin 4 → Bool => boolSign (v j)) ⁻¹' sets (some j)) :=
            Set.ext fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
          dsimp only [P]
          rw [hpre, Measure.prod_prod, measure_univ, one_mul]
        rw [← Finset.mul_prod_erase S _ hnone, ← hprod_S', hinter_eq]
        dsimp only [P]
        rw [hnone_pre, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, hP2_B]
        exact congrArg (rademacherBoolMeasure A * ·)
          (Finset.prod_congr rfl fun j _ => (hsome_pre j).symm)
      · have hinter_eq : (⋂ o ∈ S, fOpt o ⁻¹' sets o) = Set.univ ×ˢ B := by
          ext ⟨b, v⟩
          simp only [Set.mem_iInter, Set.mem_preimage]
          constructor
          · intro h
            refine ⟨trivial, ?_⟩
            simp only [Set.mem_iInter, Set.mem_preimage, B]
            intro j hj
            simpa [fOpt] using h (some j) ((hS'_mem j).mp hj)
          · rintro ⟨_, hv⟩ o ho
            simp only [Set.mem_iInter, Set.mem_preimage, B] at hv
            cases o with
            | none => exact absurd ho hnone
            | some j => simpa [fOpt] using hv j ((hS'_mem j).mpr ho)
        have hsome_pre : ∀ j, P ((fun ω : Ω => boolSign (ω.2 j)) ⁻¹' sets (some j)) =
            P2 ((fun v : Fin 4 → Bool => boolSign (v j)) ⁻¹' sets (some j)) := fun j => by
          have hpre : (fun ω : Ω => boolSign (ω.2 j)) ⁻¹' sets (some j) =
              Set.univ ×ˢ ((fun v : Fin 4 → Bool => boolSign (v j)) ⁻¹' sets (some j)) :=
            Set.ext fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
          dsimp only [P]
          rw [hpre, Measure.prod_prod, measure_univ, one_mul]
        rw [Finset.erase_eq_of_notMem hnone] at hprod_S'
        rw [← hprod_S', hinter_eq]
        dsimp only [P]
        rw [Measure.prod_prod, measure_univ, one_mul, hP2_B]
        exact Finset.prod_congr rfl fun j _ => (hsome_pre j).symm
    have hfst_le_none : MeasurableSpace.comap (Prod.fst : Ω → Bool) inferInstance ≤
        MeasurableSpace.comap (fOpt none) inferInstance := by
      let gBool : ℝ → Bool := fun r => decide (r = 1)
      have hfst_eq : (Prod.fst : Ω → Bool) = gBool ∘ fOpt none := by
        ext ω
        cases h : ω.1 <;>
          simp only [h, Function.comp_apply, gBool, fOpt, boolSign_true, boolSign_false] <;>
          norm_num
      have hgBool : Measurable gBool := by
        intro s _
        by_cases h1 : true ∈ s <;> by_cases h0 : false ∈ s
        · have hpre : gBool ⁻¹' s = Set.univ := by
            ext r
            simp only [Set.mem_preimage, Set.mem_univ, iff_true]
            cases gBool r <;> assumption
          rw [hpre]; exact MeasurableSet.univ
        · have hpre : gBool ⁻¹' s = {1} := by
            ext r; simp only [Set.mem_preimage, gBool, Set.mem_singleton_iff]
            by_cases hr : r = 1 <;> simp [hr, h1, h0]
          rw [hpre]; exact measurableSet_singleton (1 : ℝ)
        · have hpre : gBool ⁻¹' s = {(1 : ℝ)}ᶜ := by
            ext r; simp only [Set.mem_preimage, gBool, Set.mem_compl_iff, Set.mem_singleton_iff]
            by_cases hr : r = 1 <;> simp [hr, h1, h0]
          rw [hpre]; exact (measurableSet_singleton (1 : ℝ)).compl
        · have hpre : gBool ⁻¹' s = ∅ := by
            ext r; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            cases hgr : gBool r <;> simp [h1, h0]
          rw [hpre]; exact MeasurableSet.empty
      rw [hfst_eq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hgBool.comap_le
    have hε_le : ∀ j, MeasurableSpace.comap (ε j) inferInstance ≤
        MeasurableSpace.comap (fun ω i => X i ω) inferInstance ⊔
          MeasurableSpace.comap (η j) inferInstance := fun j => by
      have hXj_m : Measurable[MeasurableSpace.comap (fun ω i => X i ω) inferInstance] (X j) :=
        @Measurable.comp Ω (Fin 4 → EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          (MeasurableSpace.comap (fun ω i => X i ω) inferInstance) MeasurableSpace.pi inferInstance
          (Function.eval j) (fun ω i => X i ω)
          (measurable_pi_apply j) (Measurable.of_comap_le le_rfl)
      have hηj_m : Measurable[MeasurableSpace.comap (η j) inferInstance] (η j) :=
        Measurable.of_comap_le le_rfl
      have hεj_meas : Measurable[MeasurableSpace.comap (fun ω i => X i ω) inferInstance ⊔
          MeasurableSpace.comap (η j) inferInstance] (ε j) :=
        ((hs_meas.comp hXj_m).mono le_sup_left le_rfl).mul
          (hηj_m.mono le_sup_right le_rfl)
      exact hεj_meas.comap_le
    refine ⟨?_, ?_⟩
    · refine TauCeti.Probability.iCondIndep_of_condIndep_compl hX_vec.comap_le fun i => ?_
      have hm₃_le : MeasurableSpace.comap (fun ω i => X i ω) inferInstance ⊔
          (⨆ j : {j : Fin 4 // j ≠ i}, MeasurableSpace.comap (η j.1) inferInstance) ≤
            Prod.instMeasurableSpace :=
        sup_le hX_vec.comap_le (iSup_le fun j => (hη j.1).comap_le)
      have hind_opt : Indep (MeasurableSpace.comap (fOpt (some i)) inferInstance)
          (⨆ o : {o : Option (Fin 4) // o ≠ some i},
            MeasurableSpace.comap (fOpt o.1) inferInstance) P := by
        have hcomp := (hfOpt_indep.indepFun_set {some i} {o : Option (Fin 4) | o ≠ some i}
          (by rw [Set.disjoint_singleton_left]; simp) hfOpt_meas).comp
          (measurable_pi_apply (⟨some i, Set.mem_singleton (some i)⟩ :
            ({some i} : Set (Option (Fin 4)))))
          (Measurable.of_eval fun (o : {o : Option (Fin 4) // o ≠ some i}) =>
            measurable_pi_apply (⟨o.1, o.2⟩ : ({o : Option (Fin 4) | o ≠ some i} :
              Set (Option (Fin 4)))))
        have hcomap_other :
            MeasurableSpace.comap (fun ω (o : {o : Option (Fin 4) // o ≠ some i}) => fOpt o.1 ω)
              inferInstance =
              ⨆ o : {o : Option (Fin 4) // o ≠ some i},
                MeasurableSpace.comap (fOpt o.1) inferInstance := by
          simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
          rfl
        rwa [← hcomap_other]
      have hm₃_le_opt : MeasurableSpace.comap (fun ω i => X i ω) inferInstance ⊔
          (⨆ j : {j : Fin 4 // j ≠ i}, MeasurableSpace.comap (η j.1) inferInstance) ≤
          ⨆ o : {o : Option (Fin 4) // o ≠ some i},
            MeasurableSpace.comap (fOpt o.1) inferInstance :=
        sup_le
          ((hmX_le_fst.trans hfst_le_none).trans
            (le_iSup (fun o : {o : Option (Fin 4) // o ≠ some i} =>
              MeasurableSpace.comap (fOpt o.1) inferInstance)
              ⟨none, fun h => nomatch h⟩))
          (iSup_le fun j =>
            le_iSup (fun o : {o : Option (Fin 4) // o ≠ some i} =>
              MeasurableSpace.comap (fOpt o.1) inferInstance)
              ⟨some j.1, fun h => j.2 (Option.some.inj h)⟩)
      have hind_m₃_ηi : Indep
          (MeasurableSpace.comap (fun ω i => X i ω) inferInstance ⊔
            ⨆ j : {j : Fin 4 // j ≠ i}, MeasurableSpace.comap (η j.1) inferInstance)
          (MeasurableSpace.comap (η i) inferInstance) P :=
        Indep.symm (indep_of_indep_of_le_right hind_opt hm₃_le_opt)
      have hci_base : CondIndep
          (MeasurableSpace.comap (fun ω i => X i ω) inferInstance)
          (MeasurableSpace.comap (fun ω i => X i ω) inferInstance ⊔
            ⨆ j : {j : Fin 4 // j ≠ i}, MeasurableSpace.comap (η j.1) inferInstance)
          (MeasurableSpace.comap (η i) inferInstance) hX_vec.comap_le P := by
        have h1 : MeasurableSpace.comap (fun ω i => X i ω) inferInstance ⊔
            (MeasurableSpace.comap (fun ω i => X i ω) inferInstance ⊔
              ⨆ j : {j : Fin 4 // j ≠ i}, MeasurableSpace.comap (η j.1) inferInstance) =
            MeasurableSpace.comap (fun ω i => X i ω) inferInstance ⊔
              ⨆ j : {j : Fin 4 // j ≠ i}, MeasurableSpace.comap (η j.1) inferInstance :=
          sup_of_le_right le_sup_left
        exact condIndep_of_indep_join_local hX_vec.comap_le hm₃_le (hη i).comap_le
          (h1.symm ▸ hind_m₃_ηi)
      have hci_sup : CondIndep
          (MeasurableSpace.comap (fun ω i => X i ω) inferInstance)
          (MeasurableSpace.comap (fun ω i => X i ω) inferInstance ⊔
            MeasurableSpace.comap (η i) inferInstance)
          (MeasurableSpace.comap (fun ω i => X i ω) inferInstance ⊔
            ⨆ j : {j : Fin 4 // j ≠ i}, MeasurableSpace.comap (η j.1) inferInstance)
          hX_vec.comap_le P := by
        refine TauCeti.Probability.condIndep_of_indicator_condExp_eq
          (sup_le hX_vec.comap_le (hη i).comap_le) hX_vec.comap_le hm₃_le fun H hH => ?_
        rw [sup_eq_left.mpr (le_sup_of_le_left le_rfl), sup_comm]
        exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
          (hη i).comap_le hX_vec.comap_le hm₃_le hci_base.symm hH
      have hm_other_ε_le : (⨆ j : {j : Fin 4 // j ≠ i},
          MeasurableSpace.comap (ε j.1) inferInstance) ≤
            MeasurableSpace.comap (fun ω i => X i ω) inferInstance ⊔
              ⨆ j : {j : Fin 4 // j ≠ i}, MeasurableSpace.comap (η j.1) inferInstance :=
        iSup_le fun j => (hε_le j.1).trans
          (sup_le_sup_left (le_iSup (fun k : {k : Fin 4 // k ≠ i} =>
            MeasurableSpace.comap (η k.1) inferInstance) j) _)
      exact ProbabilityTheory.condIndep_of_condIndep_of_le_right
        (ProbabilityTheory.condIndep_of_condIndep_of_le_left hci_sup (hε_le i))
        hm_other_ε_le
    · intro i
      have hmX_le_Xi : MeasurableSpace.comap (fun ω i => X i ω) inferInstance ≤
          MeasurableSpace.comap (X i) inferInstance := by
        have hfst_le_Xi : MeasurableSpace.comap (Prod.fst : Ω → Bool) inferInstance ≤
            MeasurableSpace.comap (X i) inferInstance := by
          let fDec : EuclideanSpace ℝ (Fin 2) → Bool := fun x => decide (x = dir i)
          have hfst_eq : (Prod.fst : Ω → Bool) = fDec ∘ X i := by
            ext ω
            simp only [Function.comp_apply, X, fDec]
            cases h : ω.1
            · simp only [scale, Bool.false_eq_true, ↓reduceIte]
              rw [eq_comm, decide_eq_false_iff_not]
              intro h2
              have h1 : (1 : ℝ) • dir i = (0 : ℝ) • dir i := by
                calc (1 : ℝ) • dir i = (2 : ℝ) • dir i - (1 : ℝ) • dir i := by module
                  _ = dir i - dir i := by rw [h2, one_smul]
                  _ = (0 : ℝ) • dir i := by simp
              rw [one_smul, zero_smul] at h1
              exact hdir_ne i h1
            · simp [scale]
          have hfDec : Measurable fDec := by
            intro s _
            by_cases h1 : true ∈ s <;> by_cases h0 : false ∈ s
            · have hpre : fDec ⁻¹' s = Set.univ := by
                ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
                cases fDec x <;> assumption
              rw [hpre]; exact MeasurableSet.univ
            · have hpre : fDec ⁻¹' s = {dir i} := by
                ext x; simp only [Set.mem_preimage, fDec, Set.mem_singleton_iff]
                by_cases hx : x = dir i <;> simp [hx, h1, h0]
              rw [hpre]; exact measurableSet_singleton (dir i)
            · have hpre : fDec ⁻¹' s = {dir i}ᶜ := by
                ext x; simp only [Set.mem_preimage, fDec, Set.mem_compl_iff, Set.mem_singleton_iff]
                by_cases hx : x = dir i <;> simp [hx, h1, h0]
              rw [hpre]; exact (measurableSet_singleton (dir i)).compl
            · have hpre : fDec ⁻¹' s = ∅ := by
                ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
                cases hfx : fDec x <;> simp [h1, h0]
              rw [hpre]; exact MeasurableSet.empty
          rw [hfst_eq, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono hfDec.comap_le
        exact hmX_le_fst.trans hfst_le_Xi
      refine TauCeti.Probability.condIndep_of_indicator_condExp_eq (hε i).comap_le
        (hX i).comap_le hX_vec.comap_le fun H hH => ?_
      have hH_Xi : MeasurableSet[MeasurableSpace.comap (X i) inferInstance] H := hmX_le_Xi H hH
      have hH_sup : MeasurableSet[MeasurableSpace.comap (ε i) inferInstance ⊔
          MeasurableSpace.comap (X i) inferInstance] H :=
        (le_sup_right : MeasurableSpace.comap (X i) inferInstance ≤
          MeasurableSpace.comap (ε i) inferInstance ⊔ MeasurableSpace.comap (X i) inferInstance)
          H hH_Xi
      have hsm_sup : StronglyMeasurable[MeasurableSpace.comap (ε i) inferInstance ⊔
          MeasurableSpace.comap (X i) inferInstance] (H.indicator (fun _ => (1 : ℝ))) :=
        stronglyMeasurable_const.indicator hH_sup
      have hsm_Xi : StronglyMeasurable[MeasurableSpace.comap (X i) inferInstance]
          (H.indicator (fun _ => (1 : ℝ))) :=
        stronglyMeasurable_const.indicator hH_Xi
      have hm_sup_le : MeasurableSpace.comap (ε i) inferInstance ⊔
          MeasurableSpace.comap (X i) inferInstance ≤ Prod.instMeasurableSpace :=
        sup_le (hε i).comap_le (hX i).comap_le
      have hint : Integrable (H.indicator (fun _ => (1 : ℝ))) P :=
        Integrable.indicator (integrable_const 1) (hX_vec.comap_le H hH)
      exact Filter.EventuallyEq.of_eq
        ((condExp_of_stronglyMeasurable hm_sup_le hsm_sup hint).trans
          (condExp_of_stronglyMeasurable (hX i).comap_le hsm_Xi hint).symm)
  have hPred : (fun ω i => Y i ω) ⟂ᵢ[(fun ω i => X i ω), hX_vec; P] (fun ω i => Yhat i ω) :=
    condIndepFun_of_deterministic_pred hX_vec (measurable_pi_iff.mpr hY)
      (fun x (_ : Unit) => pred x) () hpred
  have hA2_ae : ∀ i, ∀ᵐ x ∂(P.map (X i)), (1 / 2 : ℝ) ≤ noiseQuantileBalance (ε i) (X i) P x :=
    fun i => by filter_upwards [hε_cond i] with x hx; rw [noiseQuantileBalance_def,
      condQuantileBalance_def, hx, ← condQuantileBalance_def, hκ_bal i x]
  have hspan_omega : ∀ ω (S : Finset (Fin 4)), S.card = kThreshold 4 (5 / 16) (1 / 2) →
      Submodule.span ℝ (S.image (fun i => X i ω) : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
    intro ω S hS
    rw [kThreshold_4_five_sixteenths] at hS
    have hle : Submodule.span ℝ (S.image dir : Set (EuclideanSpace ℝ (Fin 2))) ≤
        Submodule.span ℝ (S.image (fun i => X i ω) : Set (EuclideanSpace ℝ (Fin 2))) :=
      Submodule.span_le.mpr fun y hy => by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨i, hi, rfl⟩
        have hXi : X i ω ∈ Submodule.span ℝ
            (S.image (fun j => X j ω) : Set (EuclideanSpace ℝ (Fin 2))) :=
          Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem (fun j => X j ω) hi))
        have hsc_ne : scale ω.1 ≠ 0 := by cases ω.1 <;> norm_num [scale]
        simpa [X, smul_smul, inv_mul_cancel₀ hsc_ne] using
          Submodule.smul_mem _ (scale ω.1)⁻¹ hXi
    rw [span_dir4_eq_top S hS] at hle
    exact top_le_iff.mp hle
  have hcompact : ∀ ω, IsCompact (riiConfidenceRegion (5 / 16) (1 / 2)
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)) := fun ω =>
    isCompact_riiConfidenceRegion_of_forall_span_eq_top (5 / 16) (1 / 2)
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) (hspan_omega ω)
  have hmilp : ∀ ω, ∃ M₀ : ℝ, ∀ M, M₀ ≤ M →
      milpShadowSet (kThreshold 4 (5 / 16) (1 / 2)) M
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) =
      riiConfidenceRegion (5 / 16) (1 / 2)
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) := fun ω =>
    exists_bigMThreshold_rii_of_isBounded (5 / 16) (1 / 2)
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)
      (isBounded_riiConfidenceRegion_of_forall_span_eq_top (5 / 16) (1 / 2)
        (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω) (hspan_omega ω))
  have hcov : 1 - (5 / 16 : ℝ) ≤ P.real {ω | θStar ∈ riiConfidenceRegion (5 / 16) (1 / 2)
      (fun i => X i ω) (fun i => Y i ω) (fun i => Yhat i ω)} :=
    riiConfidenceRegion_coverage θStar hX_vec hX hε hYhat (fun _ _ => rfl)
      hNoise hPred (by norm_num) (by norm_num) (by norm_num) (Or.inr hA2_ae)
  have hk_pos : kThresholdPositive 4 (5 / 16) (1 / 2) = 2 := by
    rw [kThresholdPositive_eq_kThreshold_of_le (by omega) (by norm_num),
      kThreshold_4_five_sixteenths]
  exact ⟨kThreshold_4_five_sixteenths, hk_pos, Ω, inferInstance, inferInstance, P, inferInstance,
    X, ε, Y, Yhat, θStar, κ, inferInstance, hX_vec, hX, hθStar_ne, hX_not_indep,
    hε_disint, hκ_bal, hκ_het, hNoise, fun _ _ => rfl, hPred, hA2_ae,
    hspan_omega, hcompact, hmilp, hcov⟩
end Papers.arxiv_2401_15254
