module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Gerasimenko, "Towards kinetic
   equations of open systems of active soft matter", arXiv:2412.09137,
   https://arxiv.org/abs/2412.09137, DOI: https://doi.org/10.1007/978-3-031-77378-5_11. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_09137/README.md.
-/

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Papers.arxiv_2412_09137.ObservableSemigroup
public import TauCeti.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Dual Markov Jump Liouville Operators and Adjointness

This module formalizes the dual Markov jump Liouville operators on `L^1(Config Ω n)` and their
exact Fubini adjointness, mass conservation, `L^1` contraction, disjoint subset commutation, and
environment-permutation equivariance.

## Main declarations

- `Papers.arxiv_2412_09137.dualTracerOp`, `Papers.arxiv_2412_09137.dualEnv1Op`,
  `Papers.arxiv_2412_09137.dualEnv2Op`, `Papers.arxiv_2412_09137.dualIntOp`,
  `Papers.arxiv_2412_09137.dualSubsetGenerator`: elementary and subset-restricted bounded dual
  Liouville operators on `Lp ℝ 1 (configMeasure μ n)`.
- `Papers.arxiv_2412_09137.integral_obsSubsetGenerator_mul_eq`,
  `Papers.arxiv_2412_09137.integral_exp_obsSubsetGenerator_mul_eq`: exact Fubini duality between
  observable and dual subset generators and semigroups.
- `Papers.arxiv_2412_09137.integral_dualSubsetGenerator_eq_zero`,
  `Papers.arxiv_2412_09137.integral_exp_dualSubsetGenerator_eq`,
  `Papers.arxiv_2412_09137.norm_exp_dualSubsetGenerator_le`: mass conservation and Markov `L^1`
  contraction.
- `Papers.arxiv_2412_09137.commute_dualSubsetGenerator`,
  `Papers.arxiv_2412_09137.commute_exp_dualSubsetGenerator`,
  `Papers.arxiv_2412_09137.compMeasurePreserving_dualSubsetGenerator`,
  `Papers.arxiv_2412_09137.compMeasurePreserving_exp_dualSubsetGenerator`: disjoint
  commutativity and permutation equivariance.

## Source correspondence

Corresponds to Section 3 of V. I. Gerasimenko, *Towards kinetic equations of open systems of
active soft matter*, `arXiv:2412.09137` (`main.tex`, lines
560–615):
- Subset dual Liouville generator `\label{dgen}` (`main.tex:573-610`): `dualTracerOp`,
  `dualEnv1Op`, `dualEnv2Op`, `dualIntOp`, `dualSubsetGenerator`.
- Adjointness, mass conservation, contraction, commutation, and symmetry:
  `integral_obsSubsetGenerator_mul_eq`, `integral_exp_dualSubsetGenerator_eq`,
  `norm_exp_dualSubsetGenerator_le`, `commute_exp_dualSubsetGenerator`,
  `compMeasurePreserving_exp_dualSubsetGenerator`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory NormedSpace Topology
open scoped ENNReal Finset NNReal Nat

namespace Papers.arxiv_2412_09137

noncomputable section

/-! ### Internal Product-Measure Dual Jump Operator Engine -/

section DualProdEngine

private def swapFirstTwo {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] : A × (B × C) ≃ᵐ B × (A × C) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl C)).trans MeasurableEquiv.prodAssoc)

private lemma measurePreserving_swapFirstTwo {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μA : Measure A) (μB : Measure B) (μC : Measure C)
    [SigmaFinite μA] [SigmaFinite μB] [SigmaFinite μC] :
    MeasurePreserving (swapFirstTwo : A × (B × C) ≃ᵐ B × (A × C))
      (μA.prod (μB.prod μC)) (μB.prod (μA.prod μC)) :=
  (⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩ :
    MeasurePreserving MeasurableEquiv.prodAssoc _ _).comp
    (((Measure.measurePreserving_swap.prod (MeasurePreserving.id μC)).comp
      ((⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩ :
        MeasurePreserving MeasurableEquiv.prodAssoc
          ((μA.prod μB).prod μC) (μA.prod (μB.prod μC))).symm MeasurableEquiv.prodAssoc)))

private def swapFirstCoord {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] :
    (Ω × Y) × Ω ≃ᵐ (Ω × Y) × Ω :=
  MeasurableEquiv.prodComm.trans (swapFirstTwo.trans MeasurableEquiv.prodComm)

@[simp] private lemma swapFirstCoord_apply {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (q : (Ω × Y) × Ω) : swapFirstCoord q = ((q.2, q.1.2), q.1.1) := rfl

private lemma measurePreserving_swapFirstCoord {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] (μ : Measure Ω) (ρ : Measure Y) [SigmaFinite μ] [SigmaFinite ρ] :
    MeasurePreserving (swapFirstCoord : (Ω × Y) × Ω ≃ᵐ (Ω × Y) × Ω)
      ((μ.prod ρ).prod μ) ((μ.prod ρ).prod μ) :=
  (Measure.measurePreserving_swap.comp
    ((measurePreserving_swapFirstTwo μ μ ρ).comp Measure.measurePreserving_swap))

private lemma integrable_bounded_comp_mul {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    {ν : Measure X} (b : BoundedBorelMap Z ℝ) {m : X → Z} (hm : Measurable m) {g : X → ℝ}
    (hg : Integrable g ν) : Integrable (fun x ↦ b (m x) * g x) ν := by
  refine (hg.norm.const_mul ‖b‖).mono'
    ((b.measurable.comp hm).aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with x; rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (BoundedBorelMap.norm_coe_le_norm b (m x)) (norm_nonneg _)

private structure DualProdData (Ω Y : Type*) [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) (ρ : Measure Y) where
  rate : Ω → Y → ℝ
  bound : ℝ
  kern : Ω → Ω → Y → ℝ
  measurable_rate : Measurable (Function.uncurry rate)
  rate_nonneg : ∀ u y, 0 ≤ rate u y
  rate_le : ∀ u y, rate u y ≤ bound
  measurable_kern : Measurable fun p : Ω × Ω × Y ↦ kern p.1 p.2.1 p.2.2
  kern_nonneg : ∀ v u y, 0 ≤ kern v u y
  integral_kern : ∀ u y, ∫ v, kern v u y ∂μ = 1

section ProdOps
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω} {ρ : Measure Y}

private lemma DualProdData.integrable_kern (d : DualProdData Ω Y μ ρ) (u : Ω) (y : Y) :
    Integrable (fun v ↦ d.kern v u y) μ := by
  by_contra hnot; linarith [integral_undef hnot, d.integral_kern u y]

private lemma DualProdData.integrable_loss (d : DualProdData Ω Y μ ρ) (g : Lp ℝ 1 (μ.prod ρ)) :
    Integrable (fun p : Ω × Y ↦ d.rate p.1 p.2 * g p) (μ.prod ρ) := by
  refine ((L1.integrable_coeFn g).norm.const_mul (max 0 d.bound)).mono'
    (d.measurable_rate.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) ?_
  filter_upwards with p; rw [norm_mul, Real.norm_of_nonneg (d.rate_nonneg p.1 p.2)]
  exact mul_le_mul_of_nonneg_right ((d.rate_le p.1 p.2).trans (le_max_right 0 _)) (norm_nonneg _)

private lemma DualProdData.integral_norm_kern_slice (d : DualProdData Ω Y μ ρ)
    (g : Lp ℝ 1 (μ.prod ρ)) (p : Ω × Y) :
    (∫ u, ‖d.rate p.1 p.2 * d.kern u p.1 p.2 * g p‖ ∂μ) = d.rate p.1 p.2 * ‖g p‖ := by
  have h1 : (fun u ↦ ‖d.rate p.1 p.2 * d.kern u p.1 p.2 * g p‖) =
      fun u ↦ (d.rate p.1 p.2 * ‖g p‖) * d.kern u p.1 p.2 := funext fun u ↦ by
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (d.rate_nonneg p.1 p.2),
      Real.norm_of_nonneg (d.kern_nonneg u p.1 p.2)]; ring
  rw [h1, integral_const_mul, d.integral_kern p.1 p.2, mul_one]

private lemma DualProdData.integrable_gain_swapped (d : DualProdData Ω Y μ ρ) [SigmaFinite μ]
    (g : Lp ℝ 1 (μ.prod ρ)) :
    Integrable (fun q : (Ω × Y) × Ω ↦ d.rate q.1.1 q.1.2 * d.kern q.2 q.1.1 q.1.2 * g q.1)
      ((μ.prod ρ).prod μ) := by
  have hm1 : Measurable fun q : (Ω × Y) × Ω ↦ d.rate q.1.1 q.1.2 * d.kern q.2 q.1.1 q.1.2 :=
    (d.measurable_rate.comp measurable_fst).mul (d.measurable_kern.comp (measurable_snd.prodMk
      ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))))
  rw [integrable_prod_iff (f := fun q : (Ω × Y) × Ω ↦
    d.rate q.1.1 q.1.2 * d.kern q.2 q.1.1 q.1.2 * g q.1)
    (hm1.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g).comp_fst)]
  refine ⟨Eventually.of_forall fun p ↦ by
    simpa only [mul_assoc] using ((d.integrable_kern p.1 p.2).const_mul
      (d.rate p.1 p.2 * g p)).congr (Eventually.of_forall fun u ↦ by ring), ?_⟩
  simp_rw [d.integral_norm_kern_slice g]
  refine ((L1.integrable_coeFn g).norm.const_mul (max 0 d.bound)).mono'
    (d.measurable_rate.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g).norm) ?_
  filter_upwards with p
  rw [norm_mul, Real.norm_of_nonneg (d.rate_nonneg p.1 p.2), Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right ((d.rate_le p.1 p.2).trans (le_max_right 0 _)) (norm_nonneg _)

variable [SigmaFinite μ] [SigmaFinite ρ]

private lemma DualProdData.integrable_gain_prod (d : DualProdData Ω Y μ ρ)
    (g : Lp ℝ 1 (μ.prod ρ)) :
    Integrable (fun q : (Ω × Y) × Ω ↦ d.rate q.2 q.1.2 * d.kern q.1.1 q.2 q.1.2 * g (q.2, q.1.2))
      ((μ.prod ρ).prod μ) := by
  simpa only [Function.comp_def, swapFirstCoord_apply] using
    ((measurePreserving_swapFirstCoord μ ρ).integrable_comp_emb
      swapFirstCoord.measurableEmbedding).2 (d.integrable_gain_swapped g)

private def DualProdData.rawFun (d : DualProdData Ω Y μ ρ) (g : Lp ℝ 1 (μ.prod ρ)) :
    Lp ℝ 1 (μ.prod ρ) :=
  ((d.integrable_gain_prod g).integral_prod_left.sub (d.integrable_loss g)).toL1
    (fun p : Ω × Y ↦
      (∫ v, d.rate v p.2 * d.kern p.1 v p.2 * g (v, p.2) ∂μ) - d.rate p.1 p.2 * g p)

private lemma DualProdData.coeFn_rawFun (d : DualProdData Ω Y μ ρ) (g : Lp ℝ 1 (μ.prod ρ)) :
    (d.rawFun g : Ω × Y → ℝ) =ᵐ[μ.prod ρ] fun p : Ω × Y ↦
      (∫ v, d.rate v p.2 * d.kern p.1 v p.2 * g (v, p.2) ∂μ) - d.rate p.1 p.2 * g p :=
  ((d.integrable_gain_prod g).integral_prod_left.sub (d.integrable_loss g)).coeFn_toL1

private lemma DualProdData.norm_rawFun_le (d : DualProdData Ω Y μ ρ) (g : Lp ℝ 1 (μ.prod ρ)) :
    ‖d.rawFun g‖ ≤ (2 * max 0 d.bound) * ‖g‖ := by
  set C := max 0 d.bound
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm,
    integral_congr_ae ((d.coeFn_rawFun g).mono fun _ hp ↦ congrArg norm hp)]
  have hgain := d.integrable_gain_prod g
  have hIntC : Integrable (fun p : Ω × Y ↦ C * ‖g p‖) (μ.prod ρ) :=
    (L1.integrable_coeFn g).norm.const_mul C
  have h1 : (∫ p : Ω × Y,
        ‖(∫ v, d.rate v p.2 * d.kern p.1 v p.2 * g (v, p.2) ∂μ) - d.rate p.1 p.2 * g p‖
          ∂(μ.prod ρ)) ≤
      (∫ p : Ω × Y, ∫ v, ‖d.rate v p.2 * d.kern p.1 v p.2 * g (v, p.2)‖ ∂μ ∂(μ.prod ρ)) +
        ∫ p : Ω × Y, C * ‖g p‖ ∂(μ.prod ρ) := by
    rw [← integral_add hgain.norm.integral_prod_left hIntC]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hgain.norm.integral_prod_left.add hIntC) (Eventually.of_forall fun p ↦ ?_)
    dsimp only; refine (norm_sub_le _ _).trans (add_le_add (norm_integral_le_integral_norm _) ?_)
    rw [norm_mul, Real.norm_of_nonneg (d.rate_nonneg p.1 p.2)]
    exact mul_le_mul_of_nonneg_right ((d.rate_le p.1 p.2).trans (le_max_right 0 _)) (norm_nonneg _)
  have h2 : (∫ p : Ω × Y, ∫ v, ‖d.rate v p.2 * d.kern p.1 v p.2 * g (v, p.2)‖ ∂μ ∂(μ.prod ρ)) ≤
      ∫ p : Ω × Y, C * ‖g p‖ ∂(μ.prod ρ) := by
    rw [← integral_prod _ hgain.norm]
    have hpull := (measurePreserving_swapFirstCoord μ ρ).integral_comp
      swapFirstCoord.measurableEmbedding
      (fun q : (Ω × Y) × Ω ↦ ‖d.rate q.1.1 q.1.2 * d.kern q.2 q.1.1 q.1.2 * g q.1‖)
    simp only [swapFirstCoord_apply] at hpull
    rw [hpull, integral_prod _ (d.integrable_gain_swapped g).norm]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
      integral_nonneg fun _ ↦ norm_nonneg _) hIntC (Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [d.integral_norm_kern_slice g p]
    exact mul_le_mul_of_nonneg_right ((d.rate_le p.1 p.2).trans (le_max_right 0 _)) (norm_nonneg _)
  exact (h1.trans (add_le_add h2 le_rfl)).trans_eq (by rw [integral_const_mul]; ring)

private def DualProdData.toCLM (d : DualProdData Ω Y μ ρ) :
    Lp ℝ 1 (μ.prod ρ) →L[ℝ] Lp ℝ 1 (μ.prod ρ) :=
  LinearMap.mkContinuous
    { toFun := d.rawFun
      map_add' := fun f g ↦ Lp.ext_iff.2 <| by
        have hswap : (fun q : (Ω × Y) × Ω ↦ (f + g) (q.2, q.1.2)) =ᵐ[(μ.prod ρ).prod μ]
            fun q ↦ f (q.2, q.1.2) + g (q.2, q.1.2) :=
          (measurePreserving_swapFirstCoord μ ρ).quasiMeasurePreserving.ae_eq_comp
            (Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_add f g))
        filter_upwards [d.coeFn_rawFun (f + g), d.coeFn_rawFun f, d.coeFn_rawFun g,
          Lp.coeFn_add (d.rawFun f) (d.rawFun g), Lp.coeFn_add f g,
          Measure.ae_ae_of_ae_prod hswap, (d.integrable_gain_prod f).prod_right_ae,
          (d.integrable_gain_prod g).prod_right_ae] with p hpfg hpf hpg hpadd hadd hv hf hg
        have h_eq : (fun v ↦ d.rate v p.2 * d.kern p.1 v p.2 * (f + g) (v, p.2)) =ᵐ[μ]
            fun v ↦ d.rate v p.2 * d.kern p.1 v p.2 * f (v, p.2) +
              d.rate v p.2 * d.kern p.1 v p.2 * g (v, p.2) :=
          hv.mono fun v hv' ↦ by dsimp only at hv' ⊢; rw [hv', mul_add]
        rw [hpfg, hpadd, Pi.add_apply, hpf, hpg, hadd, Pi.add_apply,
          integral_congr_ae h_eq, integral_add hf hg]
        ring
      map_smul' := fun r f ↦ Lp.ext_iff.2 <| by
        have hswap : (fun q : (Ω × Y) × Ω ↦ (r • f) (q.2, q.1.2)) =ᵐ[(μ.prod ρ).prod μ]
            fun q ↦ r * f (q.2, q.1.2) :=
          (measurePreserving_swapFirstCoord μ ρ).quasiMeasurePreserving.ae_eq_comp
            (Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_smul r f))
        filter_upwards [d.coeFn_rawFun (r • f), d.coeFn_rawFun f, Lp.coeFn_smul r (d.rawFun f),
          Lp.coeFn_smul r f, Measure.ae_ae_of_ae_prod hswap] with p hprf hpf hpsmul hsmul hv
        have h_eq : (fun v ↦ d.rate v p.2 * d.kern p.1 v p.2 * (r • f) (v, p.2)) =ᵐ[μ]
            fun v ↦ r * (d.rate v p.2 * d.kern p.1 v p.2 * f (v, p.2)) :=
          hv.mono fun v hv' ↦ by dsimp only at hv' ⊢; rw [hv']; ring
        rw [RingHom.id_apply, hprf, hpsmul, Pi.smul_apply, smul_eq_mul, hpf, hsmul, Pi.smul_apply,
          smul_eq_mul, integral_congr_ae h_eq, integral_const_mul]
        ring }
    (2 * max 0 d.bound) d.norm_rawFun_le

private lemma DualProdData.integral_adjoint (d : DualProdData Ω Y μ ρ)
    (b : BoundedBorelMap (Ω × Y) ℝ) (g : Lp ℝ 1 (μ.prod ρ)) :
    (∫ p : Ω × Y,
        (d.rate p.1 p.2 * ((∫ v, d.kern v p.1 p.2 * b (v, p.2) ∂μ) - b p)) * g p ∂(μ.prod ρ)) =
      ∫ p : Ω × Y, b p * (d.toCLM g) p ∂(μ.prod ρ) := by
  let H : (Ω × Y) × Ω → ℝ := fun q ↦
    b q.1 * (d.rate q.2 q.1.2 * d.kern q.1.1 q.2 q.1.2 * g (q.2, q.1.2))
  have hIntH := integrable_bounded_comp_mul b measurable_fst (d.integrable_gain_prod g)
  let H' : (Ω × Y) × Ω → ℝ := fun q ↦
    b (q.2, q.1.2) * (d.rate q.1.1 q.1.2 * d.kern q.2 q.1.1 q.1.2 * g q.1)
  have hIntH' : Integrable H' ((μ.prod ρ).prod μ) := by
    simpa only [Function.comp_def, swapFirstCoord_apply, H, H'] using
      ((measurePreserving_swapFirstCoord μ ρ).integrable_comp_emb
        swapFirstCoord.measurableEmbedding).2 hIntH
  have hH'_slice : ∀ q : Ω × Y, (∫ u, H' (q, u) ∂μ) =
      (d.rate q.1 q.2 * ∫ u, d.kern u q.1 q.2 * b (u, q.2) ∂μ) * g q := fun q ↦ by
    rw [show (fun u ↦ H' (q, u)) = fun u ↦ (d.rate q.1 q.2 * g q) * (d.kern u q.1 q.2 * b (u, q.2))
      from funext fun u ↦ by dsimp only [H']; ring, integral_const_mul]; ring
  have hFub : (∫ p : Ω × Y,
        b p * (∫ v, d.rate v p.2 * d.kern p.1 v p.2 * g (v, p.2) ∂μ) ∂(μ.prod ρ)) =
      ∫ q : Ω × Y, (d.rate q.1 q.2 * ∫ u, d.kern u q.1 q.2 * b (u, q.2) ∂μ) * g q ∂(μ.prod ρ) :=
    calc _ = ∫ z, H z ∂((μ.prod ρ).prod μ) := by
          rw [integral_prod _ hIntH]
          exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
            dsimp only [H]; rw [integral_const_mul])
      _ = ∫ z, H' z ∂((μ.prod ρ).prod μ) :=
          ((measurePreserving_swapFirstCoord μ ρ).integral_comp
            swapFirstCoord.measurableEmbedding H).symm
      _ = _ := by rw [integral_prod _ hIntH']; simp_rw [hH'_slice]
  have hIntLossB : Integrable (fun p : Ω × Y ↦ b p * (d.rate p.1 p.2 * g p)) (μ.prod ρ) :=
    integrable_bounded_comp_mul b measurable_id (d.integrable_loss g)
  have hRHS : (∫ p : Ω × Y, b p * (d.toCLM g) p ∂(μ.prod ρ)) =
      (∫ p : Ω × Y, b p * (∫ v, d.rate v p.2 * d.kern p.1 v p.2 * g (v, p.2) ∂μ) ∂(μ.prod ρ)) -
        ∫ p : Ω × Y, b p * (d.rate p.1 p.2 * g p) ∂(μ.prod ρ) :=
    (integral_congr_ae ((d.coeFn_rawFun g).mono fun p hp ↦ by
      change b p * d.rawFun g p = _; rw [hp, mul_sub])).trans (integral_sub
        (integrable_bounded_comp_mul b measurable_id (d.integrable_gain_prod g).integral_prod_left)
        hIntLossB)
  have hLHS : (∫ p : Ω × Y,
        (d.rate p.1 p.2 * ((∫ v, d.kern v p.1 p.2 * b (v, p.2) ∂μ) - b p)) * g p ∂(μ.prod ρ)) =
      (∫ q : Ω × Y, (d.rate q.1 q.2 * ∫ u, d.kern u q.1 q.2 * b (u, q.2) ∂μ) * g q ∂(μ.prod ρ)) -
        ∫ p : Ω × Y, b p * (d.rate p.1 p.2 * g p) ∂(μ.prod ρ) :=
    (congrArg (fun fn ↦ ∫ p, fn p ∂(μ.prod ρ)) (funext fun p ↦ by ring)).trans
      (integral_sub (hIntH'.integral_prod_left.congr (Eventually.of_forall hH'_slice)) hIntLossB)
  rw [hLHS, hRHS, hFub]

end ProdOps

section ConjOps
variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure X} {ρ : Measure Y} [SigmaFinite μ] [SigmaFinite ρ]

private def conjDualProdCLM (e : X ≃ᵐ Ω × Y) (he : MeasurePreserving e ν (μ.prod ρ))
    (d : DualProdData Ω Y μ ρ) : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 ν :=
  (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) e he).toContinuousLinearMap.comp
    (d.toCLM.comp (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) e.symm (he.symm e)).toContinuousLinearMap)

private lemma norm_conjDualProdCLM_le (e : X ≃ᵐ Ω × Y) (he : MeasurePreserving e ν (μ.prod ρ))
    (d : DualProdData Ω Y μ ρ) : ‖conjDualProdCLM e he d‖ ≤ 2 * max 0 d.bound := by
  refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg d.toCLM) fun f ↦ ?_).trans
    (LinearMap.mkContinuous_norm_le _ (by positivity) d.norm_rawFun_le)
  simp only [conjDualProdCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
  exact (d.toCLM.le_opNorm _).trans_eq (by rw [LinearIsometry.norm_map])

private lemma coeFn_conjDualProdCLM (e : X ≃ᵐ Ω × Y) (he : MeasurePreserving e ν (μ.prod ρ))
    (d : DualProdData Ω Y μ ρ) (f : Lp ℝ 1 ν) :
    (conjDualProdCLM e he d f : X → ℝ) =ᵐ[ν] fun x : X ↦
      (∫ v, d.rate v (e x).2 * d.kern (e x).1 v (e x).2 * f (e.symm (v, (e x).2)) ∂μ) -
        d.rate (e x).1 (e x).2 * f x := by
  set hmps := he.symm e
  set g : Lp ℝ 1 (μ.prod ρ) := Lp.compMeasurePreserving e.symm hmps f
  have hg := Lp.coeFn_compMeasurePreserving f hmps
  have hg_self : (fun x ↦ g (e x)) =ᵐ[ν] f :=
    (he.quasiMeasurePreserving.ae_eq_comp hg).mono fun x hx ↦ by
      simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hx
  have hg_slice : ∀ᵐ x ∂ν, ∀ᵐ v ∂μ, g (v, (e x).2) = f (e.symm (v, (e x).2)) :=
    he.quasiMeasurePreserving.ae_eq_comp (Measure.ae_ae_of_ae_prod
      ((measurePreserving_swapFirstCoord μ ρ).quasiMeasurePreserving.ae_eq_comp
        (Measure.quasiMeasurePreserving_fst.ae_eq_comp hg)))
  filter_upwards [Lp.coeFn_compMeasurePreserving (d.toCLM g) he,
    he.quasiMeasurePreserving.ae_eq_comp (d.coeFn_rawFun g), hg_self, hg_slice] with
    x hx1 hx2 hgx hgv
  dsimp only [Function.comp_def] at hx1 hx2
  change (Lp.compMeasurePreserving e he (d.toCLM g)) x = _
  rw [hx1]
  change d.rawFun g (e x) = _
  rw [hx2, hgx]; congr 1
  exact integral_congr_ae (hgv.mono fun _ hv ↦ by dsimp only at hv ⊢; rw [hv])

private lemma integral_conjDualProdCLM_adjoint (e : X ≃ᵐ Ω × Y)
    (he : MeasurePreserving e ν (μ.prod ρ)) (d : DualProdData Ω Y μ ρ) (b : BoundedBorelMap X ℝ)
    (f : Lp ℝ 1 ν) :
    (∫ x : X, (d.rate (e x).1 (e x).2 *
        ((∫ v, d.kern v (e x).1 (e x).2 * b (e.symm (v, (e x).2)) ∂μ) - b x)) * f x ∂ν) =
      ∫ x : X, b x * (conjDualProdCLM e he d f) x ∂ν := by
  set hmps := he.symm e
  set b' : BoundedBorelMap (Ω × Y) ℝ := BoundedBorelMap.compL e.symm e.symm.measurable b
  set g : Lp ℝ 1 (μ.prod ρ) := Lp.compMeasurePreserving e.symm hmps f
  have hRHS : (∫ x : X, b x * (conjDualProdCLM e he d f) x ∂ν) =
      ∫ p : Ω × Y, b' p * (d.toCLM g) p ∂(μ.prod ρ) := by
    rw [← hmps.integral_comp e.symm.measurableEmbedding]
    refine integral_congr_ae ((hmps.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving (d.toCLM g) he)).mono fun p hp ↦ ?_)
    dsimp only [Function.comp_def] at hp
    change b (e.symm p) * (Lp.compMeasurePreserving e he (d.toCLM g)) (e.symm p) = _
    rw [hp, MeasurableEquiv.apply_symm_apply, ← BoundedBorelMap.compL_apply]
  have hLHS : (∫ x : X, (d.rate (e x).1 (e x).2 *
        ((∫ v, d.kern v (e x).1 (e x).2 * b (e.symm (v, (e x).2)) ∂μ) - b x)) * f x ∂ν) =
      ∫ p : Ω × Y,
        (d.rate p.1 p.2 * ((∫ v, d.kern v p.1 p.2 * b' (v, p.2) ∂μ) - b' p)) * g p ∂(μ.prod ρ) := by
    rw [← he.integral_comp e.measurableEmbedding]
    refine integral_congr_ae ((he.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f hmps)).mono fun x hx ↦ ?_)
    dsimp only [Function.comp_def] at hx ⊢
    rw [hx, MeasurableEquiv.symm_apply_apply]
    simp only [b', BoundedBorelMap.compL_apply, MeasurableEquiv.symm_apply_apply]
  rw [hLHS, hRHS]; exact d.integral_adjoint b' g

end ConjOps

private lemma measurePreserving_configRefl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) : MeasurePreserving (MeasurableEquiv.refl (Config Ω n))
      (configMeasure μ n) (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) :=
  ⟨(MeasurableEquiv.refl _).measurable, by
    change Measure.map id (configMeasure μ n) = _; rw [Measure.map_id, configMeasure_def]⟩

private def splitEnvSuccEquiv {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (i : Fin (m + 1)) :
    Config Ω (m + 1) ≃ᵐ Ω × Config Ω m :=
  ((MeasurableEquiv.refl Ω).prodCongr
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ω) i)).trans swapFirstTwo

private lemma splitEnvSuccEquiv_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (i : Fin (m + 1))
    (x : Config Ω (m + 1)) :
    splitEnvSuccEquiv i x = (x.2 i, (x.1, fun j ↦ x.2 (i.succAbove j))) := rfl

private lemma splitEnvSuccEquiv_symm_rest {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (i : Fin (m + 1)) (x : Config Ω (m + 1)) (v : Ω) :
    (splitEnvSuccEquiv i).symm (v, (x.1, fun j ↦ x.2 (i.succAbove j))) =
      (x.1, Function.update x.2 i v) := by
  have heq : splitEnvSuccEquiv i (x.1, Function.update x.2 i v) =
      (v, (x.1, fun j ↦ x.2 (i.succAbove j))) := by
    rw [splitEnvSuccEquiv_apply]; dsimp only; rw [Function.update_self]
    congr 2; ext j; exact Function.update_of_ne (Fin.succAbove_ne i j) v x.2
  rw [← heq, MeasurableEquiv.symm_apply_apply]

private lemma measurePreserving_splitEnvSuccEquiv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SigmaFinite μ] {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (splitEnvSuccEquiv (Ω := Ω) i)
      (configMeasure μ (m + 1)) (μ.prod (configMeasure μ m)) := by
  rw [configMeasure_def μ (m + 1), configMeasure_def μ m]
  exact (measurePreserving_swapFirstTwo μ μ _).comp
    ((MeasurePreserving.id μ).prod (measurePreserving_piFinSuccAbove (fun _ ↦ μ) i))

private lemma norm_exp_smul_le_of_opNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E} {C : ℝ} (hT : ‖T‖ ≤ 2 * max 0 C) (t : ℝ) :
    ‖NormedSpace.exp (t • T)‖ ≤ Real.exp (2 * |t| * max 0 C) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  refine (TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le T t).trans ?_
  rw [Real.norm_eq_abs]
  exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hT (abs_nonneg t)).trans_eq (by ring))

end DualProdEngine

/-! ### Elementary and Subset-Restricted Dual Liouville Operators -/

section DualOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

private def dualTracerProdData {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) :
    DualProdData Ω (Fin n → Ω) μ (Measure.pi fun _ : Fin n ↦ μ) :=
  ⟨fun u _ ↦ sys.rateTracer u, sys.rateTracerBound, fun v u _ ↦ sys.kernelTracer v u,
    sys.measurable_rateTracer.comp measurable_fst, fun u _ ↦ sys.rateTracer_nonneg u,
    fun u _ ↦ sys.rateTracer_le u,
    sys.measurable_kernelTracer.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)),
    fun v u _ ↦ sys.kernelTracer_nonneg v u, fun u _ ↦ sys.integral_kernelTracer u⟩

private def dualIntProdData {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n) :
    DualProdData Ω (Fin n → Ω) μ (Measure.pi fun _ : Fin n ↦ μ) :=
  ⟨fun u y ↦ sys.rateInt u (y i), sys.rateIntBound, fun v u y ↦ sys.kernelInt v u (y i),
    sys.measurable_rateInt.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp
      measurable_snd)),
    fun u y ↦ sys.rateInt_nonneg u (y i), fun u y ↦ sys.rateInt_le u (y i),
    sys.measurable_kernelInt.comp (measurable_fst.prodMk ((measurable_fst.comp
      measurable_snd).prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))),
    fun v u y ↦ sys.kernelInt_nonneg v u (y i), fun u y ↦ sys.integral_kernelInt u (y i)⟩

private def dualEnv1SuccData (sys : TwoBodyOpenSystem Ω μ) (m : ℕ) :
    DualProdData Ω (Config Ω m) μ (configMeasure μ m) :=
  ⟨fun w _ ↦ sys.rateEnv1 w, sys.rateEnv1Bound, fun v w _ ↦ sys.kernelEnv1 v w,
    sys.measurable_rateEnv1.comp measurable_fst, fun w _ ↦ sys.rateEnv1_nonneg w,
    fun w _ ↦ sys.rateEnv1_le w,
    sys.measurable_kernelEnv1.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)),
    fun v w _ ↦ sys.kernelEnv1_nonneg v w, fun w _ ↦ sys.integral_kernelEnv1 w⟩

private def dualEnv2SuccData {m : ℕ} (sys : TwoBodyOpenSystem Ω μ) (j₂ : Fin m) :
    DualProdData Ω (Config Ω m) μ (configMeasure μ m) :=
  ⟨fun w r ↦ sys.rateEnv2 w (r.2 j₂), sys.rateEnv2Bound, fun v w r ↦ sys.kernelEnv2 v w (r.2 j₂),
    sys.measurable_rateEnv2.comp (measurable_fst.prodMk
      ((measurable_pi_apply j₂).comp (measurable_snd.comp measurable_snd))),
    fun w r ↦ sys.rateEnv2_nonneg w (r.2 j₂), fun w r ↦ sys.rateEnv2_le w (r.2 j₂),
    sys.measurable_kernelEnv2.comp (measurable_fst.prodMk ((measurable_fst.comp
      measurable_snd).prodMk ((measurable_pi_apply j₂).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))),
    fun v w r ↦ sys.kernelEnv2_nonneg v w (r.2 j₂),
    fun w r ↦ sys.integral_kernelEnv2 w (r.2 j₂)⟩

/-- Dual free tracer Liouville operator `Λ_s^*(◇)` on `Lp ℝ 1 (configMeasure μ n)`
(`main.tex:581-586`). -/
def dualTracerOp {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) :
    Lp ℝ 1 (configMeasure μ n) →L[ℝ] Lp ℝ 1 (configMeasure μ n) :=
  conjDualProdCLM (MeasurableEquiv.refl (Config Ω n)) (measurePreserving_configRefl μ n)
    (dualTracerProdData sys)

/-- Almost-everywhere evaluation of `dualTracerOp` (`main.tex:581-586`). -/
theorem coeFn_dualTracerOp {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (f : Lp ℝ 1 (configMeasure μ n)) :
    (dualTracerOp sys f : Config Ω n → ℝ) =ᵐ[configMeasure μ n] fun x : Config Ω n ↦
      (∫ v, sys.rateTracer v * sys.kernelTracer x.1 v * f (v, x.2) ∂μ) -
        sys.rateTracer x.1 * f x :=
  coeFn_conjDualProdCLM _ (measurePreserving_configRefl μ n) (dualTracerProdData sys) f

/-- Operator norm bound `‖dualTracerOp sys‖ ≤ 2 * max 0 sys.rateTracerBound`. -/
theorem norm_dualTracerOp_le {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) :
    ‖dualTracerOp (n := n) sys‖ ≤ 2 * max 0 sys.rateTracerBound :=
  norm_conjDualProdCLM_le _ (measurePreserving_configRefl μ n) (dualTracerProdData sys)

/-- Norm bound for the group `exp (t • dualTracerOp sys)` for arbitrary `t : ℝ`. -/
theorem norm_exp_dualTracerOp_le {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (t : ℝ) :
    ‖NormedSpace.exp (t • dualTracerOp (n := n) sys)‖ ≤
      Real.exp (2 * |t| * max 0 sys.rateTracerBound) :=
  norm_exp_smul_le_of_opNorm_le (norm_dualTracerOp_le sys) t

/-- Exact Fubini adjointness between `obsTracerOp` and `dualTracerOp`. -/
theorem integral_obsTracerOp_mul_eq {n : ℕ} (sys : TwoBodyOpenSystem Ω μ)
    (b : BoundedBorelMap (Config Ω n) ℝ) (f : Lp ℝ 1 (configMeasure μ n)) :
    (∫ x : Config Ω n, (obsTracerOp sys b) x * f x ∂(configMeasure μ n)) =
      ∫ x : Config Ω n, b x * (dualTracerOp sys f) x ∂(configMeasure μ n) := by
  simpa only [obsTracerOp_apply, dualTracerOp, dualTracerProdData, MeasurableEquiv.refl_apply,
    MeasurableEquiv.symm_refl] using
    integral_conjDualProdCLM_adjoint _ (measurePreserving_configRefl μ n)
      (dualTracerProdData sys) b f

/-- Dual one-body environment Liouville operator `Λ^{*[1]}(i)` on `Lp ℝ 1 (configMeasure μ n)`
(`main.tex:587-593`). -/
def dualEnv1Op : {n : ℕ} → TwoBodyOpenSystem Ω μ → Fin n →
    Lp ℝ 1 (configMeasure μ n) →L[ℝ] Lp ℝ 1 (configMeasure μ n)
  | m + 1, sys, i =>
    conjDualProdCLM (splitEnvSuccEquiv i) (measurePreserving_splitEnvSuccEquiv μ i)
      (dualEnv1SuccData sys m)

/-- Almost-everywhere evaluation of `dualEnv1Op` (`main.tex:587-593`). -/
theorem coeFn_dualEnv1Op {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n)
    (f : Lp ℝ 1 (configMeasure μ n)) :
    (dualEnv1Op sys i f : Config Ω n → ℝ) =ᵐ[configMeasure μ n] fun x : Config Ω n ↦
      (∫ v, sys.rateEnv1 v * sys.kernelEnv1 (x.2 i) v * f (x.1, Function.update x.2 i v) ∂μ) -
        sys.rateEnv1 (x.2 i) * f x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  filter_upwards [coeFn_conjDualProdCLM (splitEnvSuccEquiv i)
    (measurePreserving_splitEnvSuccEquiv μ i) (dualEnv1SuccData sys m) f] with x hx
  simpa only [dualEnv1Op, dualEnv1SuccData, splitEnvSuccEquiv_apply,
    splitEnvSuccEquiv_symm_rest] using hx

/-- Operator norm bound `‖dualEnv1Op sys i‖ ≤ 2 * max 0 sys.rateEnv1Bound`. -/
theorem norm_dualEnv1Op_le {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n) :
    ‖dualEnv1Op sys i‖ ≤ 2 * max 0 sys.rateEnv1Bound := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  exact norm_conjDualProdCLM_le _ (measurePreserving_splitEnvSuccEquiv μ i) (dualEnv1SuccData sys m)

/-- Norm bound for the group `exp (t • dualEnv1Op sys i)` for arbitrary `t : ℝ`. -/
theorem norm_exp_dualEnv1Op_le {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n) (t : ℝ) :
    ‖NormedSpace.exp (t • dualEnv1Op sys i)‖ ≤ Real.exp (2 * |t| * max 0 sys.rateEnv1Bound) :=
  norm_exp_smul_le_of_opNorm_le (norm_dualEnv1Op_le sys i) t

/-- Exact Fubini adjointness between `obsEnv1Op` and `dualEnv1Op`. -/
theorem integral_obsEnv1Op_mul_eq {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n)
    (b : BoundedBorelMap (Config Ω n) ℝ) (f : Lp ℝ 1 (configMeasure μ n)) :
    (∫ x : Config Ω n, (obsEnv1Op sys i b) x * f x ∂(configMeasure μ n)) =
      ∫ x : Config Ω n, b x * (dualEnv1Op sys i f) x ∂(configMeasure μ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  simpa only [obsEnv1Op_apply, dualEnv1Op, dualEnv1SuccData, splitEnvSuccEquiv_apply,
    splitEnvSuccEquiv_symm_rest] using
    integral_conjDualProdCLM_adjoint (splitEnvSuccEquiv i)
      (measurePreserving_splitEnvSuccEquiv μ i) (dualEnv1SuccData sys m) b f

/-- Dual two-body environment collision operator `Λ^{*[2]}(i₁, i₂)` on
`Lp ℝ 1 (configMeasure μ n)` (`main.tex:594-602`), set to `0` on the diagonal `i₁ = i₂`. -/
def dualEnv2Op : {n : ℕ} → TwoBodyOpenSystem Ω μ → Fin n → Fin n →
    Lp ℝ 1 (configMeasure μ n) →L[ℝ] Lp ℝ 1 (configMeasure μ n)
  | _ + 1, sys, i₁, i₂ =>
    if h : i₁ = i₂ then 0
    else conjDualProdCLM (splitEnvSuccEquiv i₁) (measurePreserving_splitEnvSuccEquiv μ i₁)
      (dualEnv2SuccData sys (Classical.choose (Fin.exists_succAbove_eq (Ne.symm h))))

@[simp] theorem dualEnv2Op_self {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n) :
    dualEnv2Op sys i i = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'; simp [dualEnv2Op]

/-- Almost-everywhere evaluation of `dualEnv2Op sys i₁ i₂` for `i₁ ≠ i₂` (`main.tex:594-602`). -/
theorem coeFn_dualEnv2Op {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) {i₁ i₂ : Fin n} (h : i₁ ≠ i₂)
    (f : Lp ℝ 1 (configMeasure μ n)) :
    (dualEnv2Op sys i₁ i₂ f : Config Ω n → ℝ) =ᵐ[configMeasure μ n] fun x : Config Ω n ↦
      (∫ v, sys.rateEnv2 v (x.2 i₂) * sys.kernelEnv2 (x.2 i₁) v (x.2 i₂) *
          f (x.1, Function.update x.2 i₁ v) ∂μ) -
        sys.rateEnv2 (x.2 i₁) (x.2 i₂) * f x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i₁).ne'
  set j₂ := Classical.choose (Fin.exists_succAbove_eq (Ne.symm h))
  have hj₂ : i₁.succAbove j₂ = i₂ := Classical.choose_spec (Fin.exists_succAbove_eq (Ne.symm h))
  rw [show dualEnv2Op sys i₁ i₂ = conjDualProdCLM (splitEnvSuccEquiv i₁)
      (measurePreserving_splitEnvSuccEquiv μ i₁) (dualEnv2SuccData sys j₂) by
    simp [dualEnv2Op, h, j₂]]
  filter_upwards [coeFn_conjDualProdCLM (splitEnvSuccEquiv i₁)
    (measurePreserving_splitEnvSuccEquiv μ i₁) (dualEnv2SuccData sys j₂) f] with x hx
  simpa only [dualEnv2SuccData, splitEnvSuccEquiv_apply, splitEnvSuccEquiv_symm_rest, hj₂] using hx

/-- Operator norm bound `‖dualEnv2Op sys i₁ i₂‖ ≤ 2 * max 0 sys.rateEnv2Bound`. -/
theorem norm_dualEnv2Op_le {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i₁ i₂ : Fin n) :
    ‖dualEnv2Op sys i₁ i₂‖ ≤ 2 * max 0 sys.rateEnv2Bound := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i₁).ne'
  simp only [dualEnv2Op]; split_ifs with h
  · rw [norm_zero]; positivity
  · exact norm_conjDualProdCLM_le _ (measurePreserving_splitEnvSuccEquiv μ i₁) _

/-- Exact Fubini adjointness between `obsEnv2Op` and `dualEnv2Op` for `i₁ ≠ i₂`. -/
theorem integral_obsEnv2Op_mul_eq {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) {i₁ i₂ : Fin n}
    (h : i₁ ≠ i₂) (b : BoundedBorelMap (Config Ω n) ℝ) (f : Lp ℝ 1 (configMeasure μ n)) :
    (∫ x : Config Ω n, (obsEnv2Op sys i₁ i₂ b) x * f x ∂(configMeasure μ n)) =
      ∫ x : Config Ω n, b x * (dualEnv2Op sys i₁ i₂ f) x ∂(configMeasure μ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i₁).ne'
  set j₂ := Classical.choose (Fin.exists_succAbove_eq (Ne.symm h))
  have hj₂ : i₁.succAbove j₂ = i₂ := Classical.choose_spec (Fin.exists_succAbove_eq (Ne.symm h))
  rw [show dualEnv2Op sys i₁ i₂ = conjDualProdCLM (splitEnvSuccEquiv i₁)
      (measurePreserving_splitEnvSuccEquiv μ i₁) (dualEnv2SuccData sys j₂) by
    simp [dualEnv2Op, h, j₂]]
  simpa only [obsEnv2Op_apply, dualEnv2SuccData, splitEnvSuccEquiv_apply,
    splitEnvSuccEquiv_symm_rest, hj₂] using
    integral_conjDualProdCLM_adjoint (splitEnvSuccEquiv i₁)
      (measurePreserving_splitEnvSuccEquiv μ i₁) (dualEnv2SuccData sys j₂) b f

/-- Dual tracer-environment interaction operator `Λ^{*[◇+1]}(◇, i)` on
`Lp ℝ 1 (configMeasure μ n)` (`main.tex:603-610`). -/
def dualIntOp {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n) :
    Lp ℝ 1 (configMeasure μ n) →L[ℝ] Lp ℝ 1 (configMeasure μ n) :=
  conjDualProdCLM (MeasurableEquiv.refl (Config Ω n)) (measurePreserving_configRefl μ n)
    (dualIntProdData sys i)

/-- Almost-everywhere evaluation of `dualIntOp` (`main.tex:603-610`). -/
theorem coeFn_dualIntOp {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n)
    (f : Lp ℝ 1 (configMeasure μ n)) :
    (dualIntOp sys i f : Config Ω n → ℝ) =ᵐ[configMeasure μ n] fun x : Config Ω n ↦
      (∫ v, sys.rateInt v (x.2 i) * sys.kernelInt x.1 v (x.2 i) * f (v, x.2) ∂μ) -
        sys.rateInt x.1 (x.2 i) * f x :=
  coeFn_conjDualProdCLM _ (measurePreserving_configRefl μ n) (dualIntProdData sys i) f

/-- Operator norm bound `‖dualIntOp sys i‖ ≤ 2 * max 0 sys.rateIntBound`. -/
theorem norm_dualIntOp_le {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n) :
    ‖dualIntOp sys i‖ ≤ 2 * max 0 sys.rateIntBound :=
  norm_conjDualProdCLM_le _ (measurePreserving_configRefl μ n) (dualIntProdData sys i)

/-- Exact Fubini adjointness between `obsIntOp` and `dualIntOp`. -/
theorem integral_obsIntOp_mul_eq {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (i : Fin n)
    (b : BoundedBorelMap (Config Ω n) ℝ) (f : Lp ℝ 1 (configMeasure μ n)) :
    (∫ x : Config Ω n, (obsIntOp sys i b) x * f x ∂(configMeasure μ n)) =
      ∫ x : Config Ω n, b x * (dualIntOp sys i f) x ∂(configMeasure μ n) := by
  simpa only [obsIntOp_apply, dualIntOp, dualIntProdData, MeasurableEquiv.refl_apply,
    MeasurableEquiv.symm_refl] using
    integral_conjDualProdCLM_adjoint _ (measurePreserving_configRefl μ n)
      (dualIntProdData sys i) b f

/-- Subset-restricted dual Liouville generator on `Lp ℝ 1 (configMeasure μ n)` acting on
environment indices `W ⊆ Fin n` and optionally including `◇` (`\label{dgen}`,
`main.tex:573-578`). -/
def dualSubsetGenerator {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) (hasTracer : Bool)
    (W : Finset (Fin n)) :
    Lp ℝ 1 (configMeasure μ n) →L[ℝ] Lp ℝ 1 (configMeasure μ n) :=
  (if hasTracer then dualTracerOp sys + ε • ∑ i ∈ W, dualIntOp sys i else 0) +
    ∑ i ∈ W, dualEnv1Op sys i + ∑ i₁ ∈ W, ∑ i₂ ∈ W.erase i₁, dualEnv2Op sys i₁ i₂

/-- Unfolding identity for `dualSubsetGenerator`. -/
theorem dualSubsetGenerator_def {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (hasTracer : Bool) (W : Finset (Fin n)) :
    dualSubsetGenerator sys ε hasTracer W =
      (if hasTracer then dualTracerOp sys + ε • ∑ i ∈ W, dualIntOp sys i else 0) +
        ∑ i ∈ W, dualEnv1Op sys i + ∑ i₁ ∈ W, ∑ i₂ ∈ W.erase i₁, dualEnv2Op sys i₁ i₂ := by
  unfold dualSubsetGenerator; rfl

@[simp] theorem dualSubsetGenerator_true_empty {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ) :
    dualSubsetGenerator sys ε true (∅ : Finset (Fin n)) = dualTracerOp sys := by
  simp [dualSubsetGenerator_def]

@[simp] theorem dualSubsetGenerator_false_singleton {n : ℕ} (sys : TwoBodyOpenSystem Ω μ)
    (ε : ℝ) (i : Fin n) :
    dualSubsetGenerator sys ε false {i} = dualEnv1Op sys i := by
  simp [dualSubsetGenerator_def]

end DualOperators

/-! ### Bilinear Adjointness, Mass Conservation, Contraction, Commutation & Equivariance -/

section AdjointnessAndProperties

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

private def pairLeftCLM {X : Type*} [MeasurableSpace X] {ν : Measure X} (f : Lp ℝ 1 ν) :
    BoundedBorelMap X ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ ∫ x, b x * f x ∂ν
      map_add' := fun b₁ b₂ ↦ by
        simp only [BoundedBorelMap.add_apply, add_mul]
        exact integral_add (integrable_bounded_comp_mul b₁ measurable_id (L1.integrable_coeFn f))
          (integrable_bounded_comp_mul b₂ measurable_id (L1.integrable_coeFn f))
      map_smul' := fun r b ↦ by
        simp only [BoundedBorelMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul r _ }
    ‖f‖ fun b ↦ by
      rw [Real.norm_eq_abs, mul_comm]
      have hle : |∫ x, b x * f x ∂ν| ≤ ∫ x, ‖b x * f x‖ ∂ν :=
        norm_integral_le_integral_norm (fun x ↦ b x * f x)
      exact hle.trans ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
        norm_nonneg _) ((L1.integrable_coeFn f).norm.const_mul ‖b‖)
        (Eventually.of_forall fun x ↦ by
          dsimp only; rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (BoundedBorelMap.norm_coe_le_norm b x)
            (norm_nonneg _))).trans_eq (by rw [integral_const_mul, ← L1.norm_eq_integral_norm f]))

private def pairRightCLM {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (b : BoundedBorelMap X ℝ) : Lp ℝ 1 ν →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, b x * f x ∂ν
      map_add' := fun f₁ f₂ ↦ by
        rw [integral_congr_ae ((Lp.coeFn_add f₁ f₂).mono fun x hx ↦ by
          rw [hx, Pi.add_apply, mul_add])]
        exact integral_add (integrable_bounded_comp_mul b measurable_id (L1.integrable_coeFn f₁))
          (integrable_bounded_comp_mul b measurable_id (L1.integrable_coeFn f₂))
      map_smul' := fun r f ↦ by
        have hae : (fun x ↦ b x * (r • f) x) =ᵐ[ν] fun x ↦ r * (b x * f x) :=
          (Lp.coeFn_smul r f).mono fun x hx ↦ by
            dsimp only at hx ⊢
            rw [hx, Pi.smul_apply, smul_eq_mul]; ring
        rw [RingHom.id_apply, smul_eq_mul, integral_congr_ae hae, integral_const_mul] }
    ‖b‖ fun f ↦ ((pairLeftCLM f).le_opNorm b).trans
      ((mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _)
        (norm_nonneg b)).trans_eq (mul_comm _ _))

private def signBoundedBorelMap {X : Type*} [MeasurableSpace X] {ν : Measure X} (g : Lp ℝ 1 ν) :
    BoundedBorelMap X ℝ :=
  let m := (Lp.aestronglyMeasurable g).mk g
  BoundedBorelMap.ofFunction (fun x ↦ if 0 ≤ m x then (1 : ℝ) else -1)
    (Measurable.ite (measurableSet_Ici.preimage
      (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable)
      measurable_const measurable_const) ⟨1, zero_le_one, fun _ ↦ by split_ifs <;> simp⟩

private lemma norm_signBoundedBorelMap_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (g : Lp ℝ 1 ν) : ‖signBoundedBorelMap g‖ ≤ 1 :=
  (BoundedBorelMap.norm_le zero_le_one).2 fun _ ↦ by
    unfold signBoundedBorelMap; rw [BoundedBorelMap.ofFunction_apply]; split_ifs <;> simp

private lemma integral_signBoundedBorelMap_mul {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (g : Lp ℝ 1 ν) : ∫ x, signBoundedBorelMap g x * g x ∂ν = ‖g‖ := by
  rw [L1.norm_eq_integral_norm]; refine integral_congr_ae ?_
  filter_upwards [(Lp.aestronglyMeasurable g).ae_eq_mk] with x hx
  unfold signBoundedBorelMap; rw [BoundedBorelMap.ofFunction_apply, hx, Real.norm_eq_abs]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · push Not at h; rw [neg_one_mul, abs_of_neg h]

/-- An `Lp ℝ 1 ν` element is uniquely determined by its pairings against all bounded Borel
functions. -/
theorem eq_of_forall_integral_boundedBorelMap_mul_eq {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {g₁ g₂ : Lp ℝ 1 ν}
    (h : ∀ b : BoundedBorelMap X ℝ, ∫ x, b x * g₁ x ∂ν = ∫ x, b x * g₂ x ∂ν) : g₁ = g₂ := by
  refine sub_eq_zero.1 (norm_eq_zero.1 ?_)
  rw [← integral_signBoundedBorelMap_mul (g₁ - g₂)]
  change pairRightCLM (signBoundedBorelMap (g₁ - g₂)) (g₁ - g₂) = 0
  rw [map_sub, sub_eq_zero]; exact h _

private lemma integral_sum_adjoint {X ι : Type*} [MeasurableSpace X] {ν : Measure X} (s : Finset ι)
    (A : ι → BoundedBorelMap X ℝ →L[ℝ] BoundedBorelMap X ℝ)
    (B : ι → Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 ν)
    (hadj : ∀ i ∈ s, ∀ b f, ∫ x, (A i b) x * f x ∂ν = ∫ x, b x * (B i f) x ∂ν)
    (b : BoundedBorelMap X ℝ) (f : Lp ℝ 1 ν) :
    (∫ x, ((∑ i ∈ s, A i) b) x * f x ∂ν) = ∫ x, b x * ((∑ i ∈ s, B i) f) x ∂ν := by
  change pairLeftCLM f ((∑ i ∈ s, A i) b) = pairRightCLM b ((∑ i ∈ s, B i) f)
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi ↦ hadj i hi b f

/-- Exact bilinear Fubini adjointness between `obsSubsetGenerator` and `dualSubsetGenerator`. -/
theorem integral_obsSubsetGenerator_mul_eq {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (hasTracer : Bool) (W : Finset (Fin n)) (b : BoundedBorelMap (Config Ω n) ℝ)
    (f : Lp ℝ 1 (configMeasure μ n)) :
    (∫ x : Config Ω n, (obsSubsetGenerator sys ε hasTracer W b) x * f x ∂(configMeasure μ n)) =
      ∫ x : Config Ω n, b x * (dualSubsetGenerator sys ε hasTracer W f) x ∂(configMeasure μ n) := by
  change pairLeftCLM f (obsSubsetGenerator sys ε hasTracer W b) =
    pairRightCLM b (dualSubsetGenerator sys ε hasTracer W f)
  have h0 : pairLeftCLM f ((if hasTracer then obsTracerOp sys + ε • ∑ i ∈ W, obsIntOp sys i
      else 0 : BoundedBorelMap (Config Ω n) ℝ →L[ℝ] BoundedBorelMap (Config Ω n) ℝ) b) =
    pairRightCLM b ((if hasTracer then dualTracerOp sys + ε • ∑ i ∈ W, dualIntOp sys i
      else 0 : Lp ℝ 1 (configMeasure μ n) →L[ℝ] Lp ℝ 1 (configMeasure μ n)) f) := by
    cases hasTracer
    · simp
    · simp only [↓reduceIte, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        map_add, map_smul]
      exact congrArg₂ (· + ·) (integral_obsTracerOp_mul_eq sys b f)
        (congrArg (ε • ·) (integral_sum_adjoint W (obsIntOp sys) (dualIntOp sys)
          (fun i _ ↦ integral_obsIntOp_mul_eq sys i) b f))
  have h1 := integral_sum_adjoint W (obsEnv1Op sys) (dualEnv1Op sys)
    (fun i _ ↦ integral_obsEnv1Op_mul_eq sys i) b f
  have h2 := integral_sum_adjoint W _ _ (fun i₁ _ ↦
    integral_sum_adjoint (W.erase i₁) (obsEnv2Op sys i₁) (dualEnv2Op sys i₁)
      (fun i₂ hi₂ ↦ integral_obsEnv2Op_mul_eq sys (Finset.ne_of_mem_erase hi₂).symm)) b f
  rw [obsSubsetGenerator_def, dualSubsetGenerator_def]
  simp only [FunLike.coe_add, Pi.add_apply, map_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2

/-- Exponential / semigroup adjointness between `obsSubsetGenerator` and `dualSubsetGenerator`. -/
theorem integral_exp_obsSubsetGenerator_mul_eq {n : ℕ} (sys : TwoBodyOpenSystem Ω μ)
    (ε t : ℝ) (hasTracer : Bool) (W : Finset (Fin n)) (b : BoundedBorelMap (Config Ω n) ℝ)
    (f : Lp ℝ 1 (configMeasure μ n)) :
    (∫ x : Config Ω n, (NormedSpace.exp (t • obsSubsetGenerator sys ε hasTracer W) b) x * f x
        ∂(configMeasure μ n)) =
      ∫ x : Config Ω n, b x * (NormedSpace.exp (t • dualSubsetGenerator sys ε hasTracer W) f) x
        ∂(configMeasure μ n) := by
  let A := obsSubsetGenerator sys ε hasTracer W
  let B := dualSubsetGenerator sys ε hasTracer W
  have hpow : ∀ k : ℕ, ∀ b₀ f₀,
      pairLeftCLM f₀ (((t • A) ^ k) b₀) = pairRightCLM b₀ (((t • B) ^ k) f₀) := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro b₀ f₀
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ih ((t • A) b₀) f₀, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      change pairLeftCLM (((t • B) ^ k) f₀) ((t • A) b₀) =
        pairRightCLM b₀ ((t • B) (((t • B) ^ k) f₀))
      rw [FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, map_smul, map_smul]
      exact congrArg (t • ·) (integral_obsSubsetGenerator_mul_eq sys ε hasTracer W b₀ _)
  have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL
    (ContinuousLinearMap.apply ℝ (BoundedBorelMap (Config Ω n) ℝ) b)).mapL (pairLeftCLM f)
  have h2 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)).mapL
    (ContinuousLinearMap.apply ℝ (Lp ℝ 1 (configMeasure μ n)) f)).mapL (pairRightCLM b)
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply]
  rw [FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, map_smul, map_smul,
    hpow k b f]

private def constOneObs (n : ℕ) : BoundedBorelMap (Config Ω n) ℝ :=
  BoundedBorelMap.ofFunction (fun _ ↦ 1) measurable_const ⟨1, zero_le_one, fun _ ↦ by simp⟩

/-- Mass conservation at the generator level: `∫ (dualSubsetGenerator sys ε hasTracer W f) = 0`. -/
theorem integral_dualSubsetGenerator_eq_zero {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (hasTracer : Bool) (W : Finset (Fin n)) (f : Lp ℝ 1 (configMeasure μ n)) :
    ∫ x : Config Ω n, (dualSubsetGenerator sys ε hasTracer W f) x ∂(configMeasure μ n) = 0 := by
  have hone : (∫ x, (dualSubsetGenerator sys ε hasTracer W f) x ∂(configMeasure μ n)) =
      ∫ x, constOneObs (Ω := Ω) n x * (dualSubsetGenerator sys ε hasTracer W f) x
        ∂(configMeasure μ n) := by simp [constOneObs]
  rw [hone, ← integral_obsSubsetGenerator_mul_eq, obsSubsetGenerator_apply_eq_zero sys ε
    hasTracer W (fun _ _ _ ↦ by simp [constOneObs]) (fun _ _ _ _ ↦ by simp [constOneObs])]
  simp

/-- Mass conservation under the dual semigroup `exp (t • dualSubsetGenerator sys ε hasTracer W)`. -/
theorem integral_exp_dualSubsetGenerator_eq {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ)
    (hasTracer : Bool) (W : Finset (Fin n)) (f : Lp ℝ 1 (configMeasure μ n)) :
    (∫ x : Config Ω n,
        (NormedSpace.exp (t • dualSubsetGenerator sys ε hasTracer W) f) x ∂(configMeasure μ n)) =
      ∫ x : Config Ω n, f x ∂(configMeasure μ n) := by
  have hone : ∀ g : Lp ℝ 1 (configMeasure μ n),
      (∫ x, g x ∂(configMeasure μ n)) = ∫ x, constOneObs (Ω := Ω) n x * g x ∂(configMeasure μ n) :=
    fun _ ↦ by simp [constOneObs]
  rw [hone, hone f, ← integral_exp_obsSubsetGenerator_mul_eq,
    exp_obsSubsetGenerator_apply_eq_self sys ε t hasTracer W
      (fun _ _ _ ↦ by simp [constOneObs]) (fun _ _ _ _ ↦ by simp [constOneObs])]

/-- Markov `L^1` contraction bound `‖exp (t • dualSubsetGenerator sys ε hasTracer W)‖ ≤ 1` for
`0 ≤ ε` and `0 ≤ t`. -/
theorem norm_exp_dualSubsetGenerator_le {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) {ε t : ℝ}
    (hε : 0 ≤ ε) (ht : 0 ≤ t) (hasTracer : Bool) (W : Finset (Fin n)) :
    ‖NormedSpace.exp (t • dualSubsetGenerator sys ε hasTracer W)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]; set g := NormedSpace.exp (t • dualSubsetGenerator sys ε hasTracer W) f
  set s := signBoundedBorelMap g
  rw [← integral_signBoundedBorelMap_mul g, ← integral_exp_obsSubsetGenerator_mul_eq]
  change pairLeftCLM f (NormedSpace.exp (t • obsSubsetGenerator sys ε hasTracer W) s) ≤ ‖f‖
  have hpair : ‖pairLeftCLM f‖ ≤ ‖f‖ := LinearMap.mkContinuous_norm_le _ (norm_nonneg f) _
  have hexp : ‖NormedSpace.exp (t • obsSubsetGenerator sys ε hasTracer W) s‖ ≤ 1 :=
    ((NormedSpace.exp (t • obsSubsetGenerator sys ε hasTracer W)).le_opNorm s).trans
      ((mul_le_mul (norm_exp_obsSubsetGenerator_le sys hε ht hasTracer W)
        (norm_signBoundedBorelMap_le g) (norm_nonneg s) zero_le_one).trans_eq (one_mul 1))
  exact (le_abs_self _).trans (((pairLeftCLM f).le_opNorm _).trans
    ((mul_le_mul hpair hexp (norm_nonneg _) (norm_nonneg f)).trans_eq (mul_one _)))

/-- Dual subset-restricted Liouville generators on disjoint particle subsets commute. -/
theorem commute_dualSubsetGenerator {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    {hasTracer₁ hasTracer₂ : Bool} {W₁ W₂ : Finset (Fin n)}
    (htr : (hasTracer₁ && hasTracer₂) = false) (hW : Disjoint W₁ W₂) :
    Commute (dualSubsetGenerator sys ε hasTracer₁ W₁)
      (dualSubsetGenerator sys ε hasTracer₂ W₂) := by
  rw [Commute, SemiconjBy]; ext1 f
  refine eq_of_forall_integral_boundedBorelMap_mul_eq fun b ↦ ?_
  have hcomm : obsSubsetGenerator sys ε hasTracer₂ W₂ (obsSubsetGenerator sys ε hasTracer₁ W₁ b) =
      obsSubsetGenerator sys ε hasTracer₁ W₁ (obsSubsetGenerator sys ε hasTracer₂ W₂ b) :=
    congrArg (fun T ↦ T b) (commute_obsSubsetGenerator sys ε htr hW).symm
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ← integral_obsSubsetGenerator_mul_eq, hcomm]

/-- Semigroup exponentials of dual subset-restricted Liouville generators on disjoint particle
subsets commute. -/
theorem commute_exp_dualSubsetGenerator {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε t₁ t₂ : ℝ)
    {hasTracer₁ hasTracer₂ : Bool} {W₁ W₂ : Finset (Fin n)}
    (htr : (hasTracer₁ && hasTracer₂) = false) (hW : Disjoint W₁ W₂) :
    Commute (NormedSpace.exp (t₁ • dualSubsetGenerator sys ε hasTracer₁ W₁))
      (NormedSpace.exp (t₂ • dualSubsetGenerator sys ε hasTracer₂ W₂)) :=
  (((commute_dualSubsetGenerator sys ε htr hW).smul_left t₁).smul_right t₂).exp

omit [MeasurableSpace Ω] in
private lemma permuteEnv_update_local {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Config Ω n)
    (i : Fin n) (v : Ω) :
    (x.1, Function.update (permuteEnv σ x).2 i v) =
      permuteEnv σ (x.1, Function.update x.2 (σ i) v) := by
  rw [permuteEnv_apply, permuteEnv_apply]; ext j; · rfl
  dsimp only; by_cases hji : j = i
  · subst hji; simp
  · simp [Function.update_of_ne hji, Function.update_of_ne (σ.injective.ne hji)]

private lemma compL_permuteEnv_obsSubsetGenerator {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (hasTracer : Bool) (W : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (b : BoundedBorelMap (Config Ω n) ℝ) :
    BoundedBorelMap.compL (permuteEnv σ) (measurable_permuteEnv σ)
        (obsSubsetGenerator sys ε hasTracer (W.map σ.symm.toEmbedding) b) =
      obsSubsetGenerator sys ε hasTracer W
        (BoundedBorelMap.compL (permuteEnv σ) (measurable_permuteEnv σ) b) := by
  have heval : ∀ {ι : Type} (s : Finset ι) (F : ι → BoundedBorelMap (Config Ω n) ℝ) (y),
      (∑ k ∈ s, F k) y = ∑ k ∈ s, F k y := fun s F y ↦ by
    simpa only [BoundedBorelMap.evalCLM_apply] using map_sum (BoundedBorelMap.evalCLM y) F s
  have hupd : ∀ (i : Fin n) (y : Config Ω n) (v : Ω),
      (y.1, Function.update (fun j ↦ y.2 (σ j)) (σ.symm i) v) =
        permuteEnv σ (y.1, Function.update y.2 i v) := fun i y v ↦ by
    simpa only [permuteEnv_apply, σ.apply_symm_apply] using permuteEnv_update_local σ y (σ.symm i) v
  ext x; rw [BoundedBorelMap.compL_apply, obsSubsetGenerator_def, obsSubsetGenerator_def]
  simp only [FunLike.coe_add, Pi.add_apply, BoundedBorelMap.add_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · cases hasTracer
    · simp
    · simp only [↓reduceIte, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
        BoundedBorelMap.add_apply, BoundedBorelMap.smul_apply, smul_eq_mul, FunLike.coe_sum,
        Finset.sum_apply, heval, Finset.sum_map, Equiv.toEmbedding_apply, obsTracerOp_apply,
        obsIntOp_apply, BoundedBorelMap.compL_apply, permuteEnv_apply, σ.apply_symm_apply]
  · simp only [FunLike.coe_sum, Finset.sum_apply, heval, Finset.sum_map, Equiv.toEmbedding_apply,
      obsEnv1Op_apply, BoundedBorelMap.compL_apply, permuteEnv_apply, σ.apply_symm_apply, hupd]
  · simp only [FunLike.coe_sum, Finset.sum_apply, heval, Finset.sum_map, Equiv.toEmbedding_apply]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [← Equiv.toEmbedding_apply σ.symm i₁, ← Finset.map_erase σ.symm.toEmbedding W i₁,
      Finset.sum_map]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    simp only [obsEnv2Op_apply, BoundedBorelMap.compL_apply, permuteEnv_apply,
      σ.apply_symm_apply, hupd, Equiv.toEmbedding_apply]

private lemma integral_compMeasurePreserving_permuteEnv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (b : BoundedBorelMap (Config Ω n) ℝ) (g : Lp ℝ 1 (configMeasure μ n)) :
    (∫ x : Config Ω n, b x * (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv σ)
        (measurePreserving_permuteEnv μ σ) g) x ∂(configMeasure μ n)) =
      ∫ x : Config Ω n, (BoundedBorelMap.compL (permuteEnv σ.symm)
        (measurable_permuteEnv σ.symm) b) x * g x ∂(configMeasure μ n) := by
  have hemb : MeasurableEmbedding (permuteEnv (Ω := Ω) σ.symm) := (MeasurableEquiv.mk
    ⟨permuteEnv σ.symm, permuteEnv σ, permuteEnv_symm_apply σ.symm, permuteEnv_symm_apply σ⟩
    (measurable_permuteEnv σ.symm) (measurable_permuteEnv σ)).measurableEmbedding
  have hmp := measurePreserving_permuteEnv μ σ.symm
  rw [← hmp.integral_comp hemb]
  refine integral_congr_ae ((hmp.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving g (measurePreserving_permuteEnv μ σ))).mono fun x hx ↦ ?_)
  dsimp only [Function.comp_def] at hx ⊢
  change b (permuteEnv σ.symm x) * (Lp.compMeasurePreserving (permuteEnv σ)
    (measurePreserving_permuteEnv μ σ) g) (permuteEnv σ.symm x) = _
  have hinv : permuteEnv σ (permuteEnv σ.symm x) = x := by
    simpa only [Equiv.symm_symm] using permuteEnv_symm_apply σ.symm x
  rw [hx, hinv, BoundedBorelMap.compL_apply]

/-- Equivariance of `dualSubsetGenerator` under environment coordinate permutations
`σ : Equiv.Perm (Fin n)`. -/
theorem compMeasurePreserving_dualSubsetGenerator {n : ℕ} (sys : TwoBodyOpenSystem Ω μ) (ε : ℝ)
    (hasTracer : Bool) (W : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (f : Lp ℝ 1 (configMeasure μ n)) :
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv σ) (measurePreserving_permuteEnv μ σ)
        (dualSubsetGenerator sys ε hasTracer W f) =
      dualSubsetGenerator sys ε hasTracer (W.map σ.toEmbedding)
        (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv σ)
          (measurePreserving_permuteEnv μ σ) f) := by
  refine eq_of_forall_integral_boundedBorelMap_mul_eq fun b ↦ ?_
  let bσ := BoundedBorelMap.compL (E := ℝ) (permuteEnv (Ω := Ω) σ.symm)
    (measurable_permuteEnv σ.symm) b
  have hL2 : BoundedBorelMap.compL (permuteEnv (Ω := Ω) σ.symm) (measurable_permuteEnv σ.symm)
        (obsSubsetGenerator sys ε hasTracer (W.map σ.toEmbedding) b) =
      obsSubsetGenerator sys ε hasTracer W bσ := by
    simpa only [Equiv.symm_symm] using
      compL_permuteEnv_obsSubsetGenerator sys ε hasTracer W σ.symm b
  exact (integral_compMeasurePreserving_permuteEnv σ b
    (dualSubsetGenerator sys ε hasTracer W f)).trans
    ((integral_obsSubsetGenerator_mul_eq sys ε hasTracer W bσ f).symm.trans
      ((congrArg (fun fn : BoundedBorelMap (Config Ω n) ℝ ↦
        ∫ x, fn x * f x ∂(configMeasure μ n)) hL2.symm).trans
        ((integral_compMeasurePreserving_permuteEnv σ
          (obsSubsetGenerator sys ε hasTracer (W.map σ.toEmbedding) b) f).symm.trans
          (integral_obsSubsetGenerator_mul_eq sys ε hasTracer (W.map σ.toEmbedding) b _))))

/-- Equivariance of `exp (t • dualSubsetGenerator sys ε hasTracer W)` under environment coordinate
permutations `σ : Equiv.Perm (Fin n)`. -/
theorem compMeasurePreserving_exp_dualSubsetGenerator {n : ℕ} (sys : TwoBodyOpenSystem Ω μ)
    (ε t : ℝ) (hasTracer : Bool) (W : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (f : Lp ℝ 1 (configMeasure μ n)) :
    Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv σ) (measurePreserving_permuteEnv μ σ)
        (NormedSpace.exp (t • dualSubsetGenerator sys ε hasTracer W) f) =
      NormedSpace.exp (t • dualSubsetGenerator sys ε hasTracer (W.map σ.toEmbedding))
        (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv σ)
          (measurePreserving_permuteEnv μ σ) f) := by
  let E := Lp ℝ 1 (configMeasure μ n)
  let U : E →L[ℝ] E := (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv σ)
    (measurePreserving_permuteEnv μ σ)).toContinuousLinearMap
  let A : E →L[ℝ] E := dualSubsetGenerator sys ε hasTracer W
  let B : E →L[ℝ] E := dualSubsetGenerator sys ε hasTracer (W.map σ.toEmbedding)
  have hpow : ∀ k : ℕ, U (((t • A) ^ k) f) = ((t • B) ^ k) (U f) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, FunLike.coe_smul,
        FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, map_smul]
      change t • (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (permuteEnv σ)
        (measurePreserving_permuteEnv μ σ) (A (((t • A) ^ k) f))) = _
      rw [compMeasurePreserving_dualSubsetGenerator sys ε hasTracer W σ (((t • A) ^ k) f)]
      change t • B (U (((t • A) ^ k) f)) = _; rw [ih]
  have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL
    (ContinuousLinearMap.apply ℝ E f)).mapL U
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B)).mapL
    (ContinuousLinearMap.apply ℝ E (U f))
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply]
  rw [FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, map_smul, hpow k]

end AdjointnessAndProperties

end

end Papers.arxiv_2412_09137
