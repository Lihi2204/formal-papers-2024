module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Huang, Vishal Gupta,
   "Decision-Focused Learning with Directional Gradients", arXiv:2402.03256 (v4),
   https://arxiv.org/abs/2402.03256. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03256.Witnesses
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Uniform
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Genuine-Carrier Counterexamples for `B`-Scaling and Clarke Subdifferential Discrepancies

Compiling counterexamples on genuine canonical carriers satisfying every standing and local
hypothesis of Michael Huang and Vishal Gupta, *Decision-Focused Learning with Directional Gradients*
(`arXiv:2402.03256v4`), witnessing the two `B → 0+` scaling discrepancies and the non-unique
Clarke-subdifferential footnote claim (in addition to the Lipschitz and differentiability
counterexamples in `Defs` and the fixed-bandwidth counterexample in `ErrataFixedBandwidth`):

* `Papers.«arxiv-2402.03256».prodLogisticMeasure`,
  `Papers.«arxiv-2402.03256».prodLogisticMeasure_def`, and
  `Papers.«arxiv-2402.03256».isProbabilityMeasure_prodLogisticMeasure`: product logistic probability
  measure on `Fin M × ℝ`.
* `Papers.«arxiv-2402.03256».errata_generalization_B_sq_counterexample`: disproves the `(B ^ 2 / h)`
  scaling of `ℜ^n(ℱ)` in `\label{thm:gen-bound-all}` (`1_Main.tex:586`) as `B → 0+` using a
  finite-dimensional logistic product model `Fin M × ℝ` (`M = 4 * n`).
* `Papers.«arxiv-2402.03256».errata_excessRegret_B_cube_counterexample`: disproves the
  `√(B ^ 3 * L * ℜ^n(ℱ))` scaling in `\label{thm:ExcessRegret}` (i) (`1_Main.tex:664`) as
  `B → 0+` on the same `Fin M × ℝ` logistic family at the tuned bandwidth `tunedBandwidthGeneral`.
* `Papers.«arxiv-2402.03256».errata_sl_properties_clarke_counterexample`: shows on the 2D box
  polyhedron `Z = [-1, 1]^2` with a canonical `IsVertexTieBreakPolicy` that neither `pgbGrad`
  nor `pgcGrad` necessarily lies in the Clarke subdifferential at non-unique points
  (`\label{lem:SL-properties}` part (c) footnote 1, `1_Main.tex:413`).

## Source correspondence

Read against `1_Main.tex` (`arXiv:2402.03256v4`):

* `\label{thm:gen-bound-all}` (`1_Main.tex:571-589, 1349-1456`):
  `errata_generalization_B_sq_counterexample`.
* `\label{thm:ExcessRegret}` (i) (`1_Main.tex:660-665, 1611-1639`):
  `errata_excessRegret_B_cube_counterexample`.
* `\label{lem:SL-properties}` (c) footnote 1 (`1_Main.tex:413`):
  `errata_sl_properties_clarke_counterexample`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv-2402.03256/README.md`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2402_03256

/-! ### Shared logistic product helpers for `Fin M × ℝ` -/

section ProductHelpers

/-- Product probability measure `(Measure.uniformOfFinset Finset.univ).prod (logisticMeasure 0 1)`
on `Fin M × ℝ`. -/
def prodLogisticMeasure (M : ℕ) : Measure (Fin M × ℝ) :=
  (Measure.uniformOfFinset (Finset.univ : Finset (Fin M))).prod
    (TauCeti.Probability.logisticMeasure 0 1)

/-- Definitional unfolding for `prodLogisticMeasure`. -/
theorem prodLogisticMeasure_def (M : ℕ) :
    prodLogisticMeasure M =
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin M))).prod
        (TauCeti.Probability.logisticMeasure 0 1) := rfl

private lemma isProbabilityMeasure_uniformFin (M : ℕ) [NeZero M] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin M))) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin,
    ENNReal.div_self, NeZero.ne M]

/-- `prodLogisticMeasure M` is a probability measure whenever `[NeZero M]`. -/
theorem isProbabilityMeasure_prodLogisticMeasure (M : ℕ) [NeZero M] :
    IsProbabilityMeasure (prodLogisticMeasure M) := by
  dsimp only [prodLogisticMeasure]
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin M))) :=
    isProbabilityMeasure_uniformFin M
  have : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
  exact inferInstance

private lemma logisticMeasure_singleton_zero (x : ℝ) :
    TauCeti.Probability.logisticMeasure 0 1 ({x} : Set ℝ) = 0 := by
  rw [TauCeti.Probability.logisticMeasure_eq_withDensity,
    withDensity_apply _ (measurableSet_singleton x)]
  exact setLIntegral_measure_zero _ _ (by simp)

private lemma logisticMeasure_Iio_eq_sigmoid (x : ℝ) :
    TauCeti.Probability.logisticMeasure 0 1 (Iio x) = ENNReal.ofReal (Real.sigmoid x) := by
  have hIic : TauCeti.Probability.logisticMeasure 0 1 (Iic x) =
      ENNReal.ofReal (Real.sigmoid x) := by
    simpa [sub_zero, div_one] using TauCeti.Probability.logisticMeasure_Iic zero_lt_one 0 x
  have hdiff : Iic x = Iio x ∪ {x} := (Iio_union_right).symm
  have hdisj : Disjoint (Iio x) {x} := Set.disjoint_singleton_right.mpr (lt_irrefl x)
  rw [← hIic, hdiff, measure_union hdisj (measurableSet_singleton x),
    logisticMeasure_singleton_zero x, add_zero]

private lemma logisticMeasure_real_abs_gt_le {t : ℝ} (_ht : 0 ≤ t) :
    (TauCeti.Probability.logisticMeasure 0 1).real {u : ℝ | t < |u|} ≤ 2 * Real.exp (-t) := by
  have : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
  have hsub : {u : ℝ | t < |u|} ⊆ Iic (-t) ∪ Ioi t := fun u hu ↦ by
    simp only [Set.mem_ofPred_eq] at hu
    rcases lt_abs.mp hu with hgt | hlt
    · exact Or.inr hgt
    · exact Or.inl (by change u ≤ -t; linarith)
  have hlo : (TauCeti.Probability.logisticMeasure 0 1).real (Iic (-t)) ≤ Real.exp (-t) := by
    rw [measureReal_def, TauCeti.Probability.logisticMeasure_Iic zero_lt_one 0 (-t),
      sub_zero, div_one, ENNReal.toReal_ofReal (Real.sigmoid_nonneg _), Real.sigmoid_def, neg_neg]
    calc (1 + Real.exp t)⁻¹ ≤ (Real.exp t)⁻¹ :=
          inv_anti₀ (Real.exp_pos t) (by linarith)
      _ = Real.exp (-t) := (Real.exp_neg t).symm
  have hhi : (TauCeti.Probability.logisticMeasure 0 1).real (Ioi t) ≤ Real.exp (-t) := by
    have hcomp : Ioi t = (Iic t)ᶜ := Set.compl_Iic.symm
    rw [hcomp, measureReal_compl measurableSet_Iic, probReal_univ, measureReal_def,
      TauCeti.Probability.logisticMeasure_Iic zero_lt_one 0 t, sub_zero, div_one,
      ENNReal.toReal_ofReal (Real.sigmoid_nonneg _), ← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]
    calc (1 + Real.exp t)⁻¹ ≤ (Real.exp t)⁻¹ :=
          inv_anti₀ (Real.exp_pos t) (by linarith)
      _ = Real.exp (-t) := (Real.exp_neg t).symm
  calc (TauCeti.Probability.logisticMeasure 0 1).real {u : ℝ | t < |u|}
      ≤ (TauCeti.Probability.logisticMeasure 0 1).real (Iic (-t) ∪ Ioi t) :=
        measureReal_mono hsub
    _ ≤ (TauCeti.Probability.logisticMeasure 0 1).real (Iic (-t)) +
          (TauCeti.Probability.logisticMeasure 0 1).real (Ioi t) :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-t) := by linarith

private lemma measurableSet_all_coords_bounded (M n : ℕ) (r : ℝ) :
    MeasurableSet {ωs : Fin n → Fin M × ℝ | ∀ i : Fin n, |(ωs i).2| ≤ r} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le
    (continuous_abs.measurable.comp (continuous_snd.measurable.comp (measurable_pi_apply i)))
    measurable_const

private lemma prob_all_coords_bounded_ge (M n : ℕ) [NeZero M] (hn : 0 < n) :
    let μ := prodLogisticMeasure M
    let Pn : Measure (Fin n → Fin M × ℝ) := Measure.pi fun _ : Fin n ↦ μ
    let S : ℝ := max 10 (2 * (Real.log (16 * (n : ℝ)) + 4))
    (7 / 8 : ℝ) ≤ Pn.real {ωs : Fin n → Fin M × ℝ | ∀ i : Fin n, |(ωs i).2| ≤ S / 2} := by
  intro μ Pn S
  have : IsProbabilityMeasure μ := isProbabilityMeasure_prodLogisticMeasure M
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin M))) :=
    isProbabilityMeasure_uniformFin M
  have : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
  let G : Set (Fin n → Fin M × ℝ) := {ωs | ∀ i : Fin n, |(ωs i).2| ≤ S / 2}
  let B_i (i : Fin n) : Set (Fin n → Fin M × ℝ) := {ωs | S / 2 < |(ωs i).2|}
  have hcompl : Gᶜ = ⋃ i : Fin n, B_i i := by ext ωs; simp [G, B_i]
  have hS0 : 0 ≤ S / 2 := by dsimp [S]; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hexp_bd : 2 * Real.exp (-(S / 2)) ≤ 1 / (8 * (n : ℝ)) := by
    have hS_ge : Real.log (16 * (n : ℝ)) ≤ S / 2 := by
      have := le_max_right (10 : ℝ) (2 * (Real.log (16 * (n : ℝ)) + 4))
      dsimp [S]; linarith
    have hexp_le : Real.exp (-(S / 2)) ≤ (16 * (n : ℝ))⁻¹ := by
      calc Real.exp (-(S / 2)) ≤ Real.exp (-Real.log (16 * (n : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (16 * (n : ℝ))))⁻¹ := Real.exp_neg _
        _ = (16 * (n : ℝ))⁻¹ := by rw [Real.exp_log (by positivity)]
    calc 2 * Real.exp (-(S / 2)) ≤ 2 * (16 * (n : ℝ))⁻¹ := by linarith
      _ = 1 / (8 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
  have hBi_le : ∀ i : Fin n, Pn.real (B_i i) ≤ 1 / (8 * (n : ℝ)) := fun i ↦ by
    let tailSet : Set ℝ := {u : ℝ | S / 2 < |u|}
    let prodTail : Set (Fin M × ℝ) := Set.univ ×ˢ tailSet
    have hB_eq : B_i i = (fun ωs : Fin n → Fin M × ℝ ↦ ωs i) ⁻¹' prodTail := by
      ext ωs; simp [B_i, prodTail, tailSet]
    have hmap : Pn.map (fun ωs : Fin n → Fin M × ℝ ↦ ωs i) = μ :=
      (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq
    have hm_tail : MeasurableSet tailSet :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have hm_prod : MeasurableSet prodTail := MeasurableSet.univ.prod hm_tail
    rw [hB_eq, measureReal_def, ← Measure.map_apply (measurable_pi_apply i) hm_prod, hmap]
    dsimp only [μ, prodLogisticMeasure]
    rw [Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
    exact (logisticMeasure_real_abs_gt_le hS0).trans hexp_bd
  have hGc_le : Pn.real Gᶜ ≤ 1 / 8 := by
    rw [hcompl]
    calc Pn.real (⋃ i : Fin n, B_i i) ≤ ∑ i : Fin n, Pn.real (B_i i) :=
          measureReal_iUnion_fintype_le (μ := Pn) B_i
      _ ≤ ∑ _ : Fin n, (1 / (8 * (n : ℝ))) := Finset.sum_le_sum fun i _ ↦ hBi_le i
      _ = (n : ℝ) * (1 / (8 * (n : ℝ))) := by simp
      _ = 1 / 8 := by field_simp [hn_pos.ne']
  have hm_G : MeasurableSet G := measurableSet_all_coords_bounded M n (S / 2)
  rw [measureReal_compl hm_G, probReal_univ] at hGc_le
  linarith

private lemma volume_eucl1Equiv_eq :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))) = (volume : Measure ℝ).map eucl1Equiv := by
  let v : EuclideanSpace ℝ (Fin 1) := eucl1Equiv 1
  have hv_norm : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    simp [v]
  have hv_ne : v ≠ 0 := fun h ↦ by
    have : ‖v‖ = 0 := by simp [h]
    linarith
  have h := MeasureTheory.volume_eq_of_finrank_eq_one
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) hv_ne
  have hen : ‖v‖ₑ = 1 := by
    rw [eNorm_eq_nnNorm, ← ENNReal.coe_one]
    congr 1
    exact NNReal.coe_injective (by simpa using hv_norm)
  have hfun : (fun x : ℝ ↦ x • v) = (eucl1Equiv : ℝ → EuclideanSpace ℝ (Fin 1)) := by
    ext x i; fin_cases i; simp [v]
  simpa only [hen, one_smul, hfun] using h

private lemma hasLipschitzLogCondDensity_finM_shift (M : ℕ) [NeZero M]
    (ℱ : Set (Fin M × ℝ → EuclideanSpace ℝ (Fin 1)))
    (hℱ_form : ∀ f ∈ ℱ, ∃ c : Fin M → ℝ, f = fun p ↦ eucl1Equiv (p.2 + c p.1)) :
    @HasLipschitzLogCondDensity (Fin M × ℝ) (Fin M × ℝ) _ 1 (prodLogisticMeasure M)
      (by have : IsProbabilityMeasure (prodLogisticMeasure M) :=
          isProbabilityMeasure_prodLogisticMeasure M
          exact inferInstance)
      id (fun _ ↦ eucl1Equiv 1) ℱ 1 := by
  have : IsProbabilityMeasure (prodLogisticMeasure M) := isProbabilityMeasure_prodLogisticMeasure M
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin M))) :=
    isProbabilityMeasure_uniformFin M
  have : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
  refine ⟨zero_lt_one, fun f hf ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hℱ_form f hf
  let φ : Fin M × ℝ → ℝ := fun p ↦ p.2 + c p.1
  have hφ_meas : Measurable φ :=
    continuous_snd.measurable.add ((measurable_from_top : Measurable c).comp measurable_fst)
  let g₀ : ℝ → ℝ :=
    fun x ↦ (M : ℝ)⁻¹ * ∑ k : Fin M, TauCeti.Probability.logisticPDFReal (c k) 1 x
  have hmap_φ : (prodLogisticMeasure M).map φ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (g₀ x)) := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hφ_meas hA, withDensity_apply _ hA]
    dsimp only [prodLogisticMeasure]
    have hpre : MeasurableSet (φ ⁻¹' A) := hφ_meas hA
    rw [Measure.prod_apply hpre, MeasureTheory.lintegral_fintype]
    have hterm : ∀ k : Fin M,
        TauCeti.Probability.logisticMeasure 0 1 (Prod.mk k ⁻¹' (φ ⁻¹' A)) *
          Measure.uniformOfFinset (Finset.univ : Finset (Fin M)) {k} =
          (M : ℝ≥0∞)⁻¹ * (TauCeti.Probability.logisticMeasure (c k) 1) A := fun k ↦ by
      rw [mul_comm, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ k),
        Finset.card_univ, Fintype.card_fin]
      have haff : (TauCeti.Probability.logisticMeasure 0 1).map (fun u ↦ c k + 1 * u) =
          TauCeti.Probability.logisticMeasure (c k) 1 := by
        simpa [mul_zero, add_zero, abs_one, one_mul] using
          TauCeti.Probability.map_affine_logisticMeasure 0 1 (a := c k) (b := 1) one_ne_zero
      have hset : Prod.mk k ⁻¹' (φ ⁻¹' A) = (fun u ↦ c k + 1 * u) ⁻¹' A := by
        ext u; simp only [Set.mem_preimage, φ, one_mul]; rw [add_comm]
      rw [hset, ← Measure.map_apply (by fun_prop : Measurable fun u : ℝ ↦ c k + 1 * u) hA, haff]
    simp_rw [hterm, ← Finset.mul_sum]
    have hden : ∀ k : Fin M, (TauCeti.Probability.logisticMeasure (c k) 1) A =
        ∫⁻ x in A, ENNReal.ofReal (TauCeti.Probability.logisticPDFReal (c k) 1 x) ∂volume :=
      fun k ↦ by
        rw [TauCeti.Probability.logisticMeasure_eq_withDensity, withDensity_apply _ hA]
        refine setLIntegral_congr_fun hA fun x _ ↦ ?_
        exact TauCeti.Probability.logisticPDF_eq_ofReal (c k) 1 x
    simp_rw [hden]
    have hm_pdf : ∀ k : Fin M, Measurable
        (fun x ↦ ENNReal.ofReal (TauCeti.Probability.logisticPDFReal (c k) 1 x)) := fun k ↦
      ENNReal.measurable_ofReal.comp (TauCeti.Probability.measurable_logisticPDFReal (c k) 1)
    rw [← lintegral_finsetSum Finset.univ (fun k _ ↦ hm_pdf k),
      ← lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦ hm_pdf k)]
    refine setLIntegral_congr_fun hA fun x _ ↦ ?_
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le),
      ENNReal.ofReal_inv_of_pos hM_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        (TauCeti.Probability.logisticPDFReal_pos zero_lt_one (c k) x).le]
  have hmap_eucl : (prodLogisticMeasure M).map (fun p ↦ eucl1Equiv (p.2 + c p.1)) =
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).withDensity
        (fun t ↦ ENNReal.ofReal (g₀ (t 0))) := by
    have hcomp : (fun p : Fin M × ℝ ↦ eucl1Equiv (p.2 + c p.1)) = eucl1Equiv ∘ φ := rfl
    rw [hcomp, ← Measure.map_map eucl1Equiv.measurable hφ_meas, hmap_φ,
      MeasurableEquiv.map_withDensity eucl1Equiv volume _, ← volume_eucl1Equiv_eq]
    rfl
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ g₀ (t 0)
  have hg_lip : IsLipschitzLogDensity 1 g := by
    have heq : g = fun t ↦ ∑ k : Fin M,
        ((M : ℝ)⁻¹ : ℝ) * TauCeti.Probability.logisticPDFReal (c k) 1 (t 0) := by
      ext t; simp [g, g₀, Finset.mul_sum]
    rw [heq]
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    exact isLipschitzLogDensity_finsetSum zero_lt_one Finset.univ Finset.univ_nonempty
      (fun _ ↦ (M : ℝ)⁻¹) (fun _ _ ↦ inv_pos.mpr hM_pos) _
      (fun k _ ↦ by
        simpa only [one_div_one] using isLipschitzLogDensity_logisticPDFReal zero_lt_one)
  have hT_meas : Measurable (fun p : Fin M × ℝ ↦ eucl1Equiv (p.2 + c p.1)) :=
    eucl1Equiv.measurable.comp hφ_meas
  have hcd := condDistrib_const_withDensity (μ := prodLogisticMeasure M)
    (eucl1Equiv 1) rfl hT_meas hmap_eucl
  refine ⟨fun _ ↦ g, ?_⟩
  filter_upwards [hcd] with y hy
  exact ⟨hg_lip, hy⟩

private lemma expectedDecisionLoss_finM_shift (M : ℕ) [NeZero M] {B : ℝ} (hB : 0 < B)
    (c : Fin M → ℝ) :
    expectedDecisionLoss (prodLogisticMeasure M) id (fun _ ↦ eucl1Equiv 1)
      (polyhedralPolicy (vPoly B)) (fun p ↦ eucl1Equiv (p.2 + c p.1)) =
      (M : ℝ)⁻¹ * ∑ k : Fin M, B * (1 - 2 * Real.sigmoid (c k)) := by
  let μ := prodLogisticMeasure M
  have : IsProbabilityMeasure μ := isProbabilityMeasure_prodLogisticMeasure M
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin M))) :=
    isProbabilityMeasure_uniformFin M
  have : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
  let L_fn : Fin M × ℝ → ℝ := fun p ↦
    trueDecisionLoss (polyhedralPolicy (vPoly B)) (eucl1Equiv (p.2 + c p.1)) (eucl1Equiv 1)
  have hL_eval : ∀ p : Fin M × ℝ, L_fn p = if 0 ≤ p.2 + c p.1 then -B else B := fun p ↦ by
    dsimp only [L_fn]
    rw [trueDecisionLoss_vPoly hB, mul_one]
  have hφ_meas : Measurable (fun p : Fin M × ℝ ↦ p.2 + c p.1) :=
    continuous_snd.measurable.add ((measurable_from_top : Measurable c).comp measurable_fst)
  have hL_meas : Measurable L_fn := by
    rw [show L_fn = fun p ↦ if 0 ≤ p.2 + c p.1 then -B else B from funext hL_eval]
    exact Measurable.ite (measurableSet_le measurable_const hφ_meas)
      measurable_const measurable_const
  have hL_int : Integrable L_fn μ :=
    Integrable.of_bound hL_meas.aestronglyMeasurable B (ae_of_all μ fun p ↦ by
      rw [Real.norm_eq_abs, hL_eval]; split_ifs <;> simp [abs_of_pos hB])
  simp only [expectedDecisionLoss_apply, id_eq]
  change ∫ p, L_fn p ∂μ = _
  dsimp only [μ, prodLogisticMeasure]
  rw [MeasureTheory.integral_prod L_fn hL_int]
  have hinner : ∀ k : Fin M,
      (∫ u : ℝ, L_fn (k, u) ∂TauCeti.Probability.logisticMeasure 0 1) =
        B * (1 - 2 * Real.sigmoid (c k)) := fun k ↦ by
    have hpt : (fun u : ℝ ↦ L_fn (k, u)) =
        fun u ↦ -B + 2 * B * (Iio (-(c k))).indicator (fun _ ↦ (1 : ℝ)) u := by
      ext u; rw [hL_eval]
      by_cases hu : u < -(c k)
      · have hnot : ¬ 0 ≤ u + c k := by linarith
        simp [hnot, Set.indicator_of_mem (Set.mem_Iio.mpr hu)]; ring
      · have hge : 0 ≤ u + c k := by linarith
        simp [hge, Set.indicator_of_notMem (Set.mem_Iio.not.mpr hu)]
    have hind : Integrable (fun u : ℝ ↦ 2 * B * (Iio (-(c k))).indicator (fun _ ↦ (1 : ℝ)) u)
        (TauCeti.Probability.logisticMeasure 0 1) :=
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iio).const_mul (2 * B)
    rw [hpt, integral_add (integrable_const (-B)) hind, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul,
      show (fun u ↦ (Iio (-(c k))).indicator (fun _ ↦ (1 : ℝ)) u) =
        (Iio (-(c k))).indicator 1 from rfl,
      integral_indicator_one measurableSet_Iio, measureReal_def, logisticMeasure_Iio_eq_sigmoid,
      ENNReal.toReal_ofReal (Real.sigmoid_nonneg _), Real.sigmoid_neg]
    ring
  simp_rw [hinner]
  rw [MeasureTheory.integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

end ProductHelpers

/-! ### Counterexample 1: `B ^ 2 / h` scaling in `thm:gen-bound-all` -/

section CounterexampleGenBSq

/-- Counterexample showing that a `(B ^ 2 / h) * ℜ^n(ℱ)` Rademacher term in the uniform PGB
generalization bound fails as `B → 0+`: for every `C > 0`, there exists a probability model
satisfying every boundedness, smoothness, measurability, and separability hypothesis on
`Fin M × ℝ` (`M = 4 * n`, `L = 1`, `Z = closedBall 0 B`) for which the probability of the
`(B ^ 2 / h)`-scaled uniform generalization event is strictly below `1 - δ`. -/
theorem errata_generalization_B_sq_counterexample :
    ∀ C : ℝ, 0 < C →
      ∃ (n M : ℕ) (_ : 0 < n) (_ : NeZero M) (B h δ L : ℝ)
        (ℱ : Set (Fin M × ℝ → EuclideanSpace ℝ (Fin 1)))
        (E : Fin M × ℝ → ℝ),
        let μ : Measure (Fin M × ℝ) := prodLogisticMeasure M
        let X : Fin M × ℝ → Fin M × ℝ := id
        let Y : Fin M × ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ eucl1Equiv 1
        let Z : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 B
        let π : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := polyhedralPolicy (vPoly B)
        IsProbabilityMeasure μ ∧
          HasBoundedFeasibleSet Z B ∧
          Measurable X ∧
          Measurable Y ∧
          HasUnitBoundedResponse μ Y ∧
          @HasLipschitzLogCondDensity (Fin M × ℝ) (Fin M × ℝ) _ 1 μ
            (by
              have : IsProbabilityMeasure μ := isProbabilityMeasure_prodLogisticMeasure M
              exact inferInstance)
            X Y ℱ L ∧
          IsPlugInPolicy Z π ∧
          Measurable π ∧
          HasCountablePointwiseDenseVec ℱ ∧
          (∀ f ∈ ℱ, Measurable f) ∧
          Integrable (fun ω ↦ E (X ω)) μ ∧
          (∀ f ∈ ℱ, ∀ a, ‖f a‖ ≤ E a) ∧
          (∀ a, ∃ C, ∀ f ∈ ℱ, ‖f a‖ ≤ C) ∧
          Integrable (multivariateEmpiricalRademacherComplexity ℱ)
            (Measure.pi fun _ : Fin n ↦ μ.map X) ∧
          0 < h ∧ h < 1 / L ∧ 0 < δ ∧ δ < 1 / 2 ∧
          (Measure.pi fun _ : Fin n ↦ μ).real
            {ωs : Fin n → Fin M × ℝ |
              sSup ((fun f ↦
                |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) -
                  ∫ ω, trueDecisionLoss π (f (X ω)) (Y ω) ∂μ|) '' ℱ) ≤
                C * (B * L * h +
                  (B ^ 2 / h) * multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ +
                  B * √(Real.log (1 / δ) / (n : ℝ)))} < 1 - δ := by
  intro C hC
  let n : ℕ := Nat.ceil (16 * C ^ 2 * Real.log 4) + 1
  have hn : 0 < n := Nat.succ_pos _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let M : ℕ := 4 * n
  have hM_ne : NeZero M := ⟨by omega⟩
  have hM_pos : (0 : ℝ) < M := by dsimp [M]; positivity
  let μ : Measure (Fin M × ℝ) := prodLogisticMeasure M
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_prodLogisticMeasure M
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin M))) :=
    isProbabilityMeasure_uniformFin M
  have : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
  let S : ℝ := max 10 (2 * (Real.log (16 * (n : ℝ)) + 4))
  have hS10 : 10 ≤ S := le_max_left _ _
  let fOf (σ : Fin M → Bool) (p : Fin M × ℝ) : EuclideanSpace ℝ (Fin 1) :=
    eucl1Equiv (p.2 + if σ p.1 then S else -S)
  let ℱ : Set (Fin M × ℝ → EuclideanSpace ℝ (Fin 1)) := Set.range fOf
  let R : ℝ := multivariatePopulationRademacherComplexity (Fin n) (μ.map id) ℱ
  let h : ℝ := min (1 / 2) (1 / (8 * (C + 1)))
  have hh : 0 < h := by dsimp [h]; positivity
  have hh1 : h < 1 / 1 := (min_le_left _ _).trans_lt (by norm_num)
  let δ : ℝ := 1 / 4
  have hδ : 0 < δ := by norm_num [δ]
  have hδ1 : δ < 1 / 2 := by norm_num [δ]
  let B : ℝ := h / (8 * (C + 1) * max R 1)
  have hmaxR : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB : 0 < B := by dsimp [B]; positivity
  let E : Fin M × ℝ → ℝ := fun p ↦ |p.2| + S
  let Z : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 B
  let π : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := polyhedralPolicy (vPoly B)
  have hZ : HasBoundedFeasibleSet Z B := hasBoundedFeasibleSet_closedBall hB
  have hY_bnd : HasUnitBoundedResponse μ (fun _ ↦ eucl1Equiv 1) :=
    Eventually.of_forall fun _ ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      simp
  have hℱ_form : ∀ f ∈ ℱ, ∃ c : Fin M → ℝ, f = fun p ↦ eucl1Equiv (p.2 + c p.1) := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨fun k ↦ if σ k then S else -S, rfl⟩
  have hcond : @HasLipschitzLogCondDensity (Fin M × ℝ) (Fin M × ℝ) _ 1 μ
      (by have : IsProbabilityMeasure μ := isProbabilityMeasure_prodLogisticMeasure M
          exact inferInstance)
      id (fun _ ↦ eucl1Equiv 1) ℱ 1 := by
    convert hasLipschitzLogCondDensity_finM_shift M ℱ hℱ_form
  have hvt : IsVertexTieBreakPolicy Z π :=
    (isVertexTieBreakPolicy_def Z π).mpr ⟨2, inferInstance, vPoly B, vPoly_injective hB,
      (closedBall_zero_extremePoints hB).symm, rfl⟩
  have hπ_plug : IsPlugInPolicy Z π := hvt.isPlugInPolicy hZ.1 hZ.2.1
  have hπ_meas : Measurable π := hvt.measurable
  have hsep : HasCountablePointwiseDenseVec ℱ :=
    HasCountablePointwiseDenseVec.of_countable (Set.countable_range fOf)
  have hf_meas : ∀ f ∈ ℱ, Measurable f := by
    rintro _ ⟨σ, rfl⟩
    exact eucl1Equiv.measurable.comp (continuous_snd.measurable.add
      ((measurable_from_top : Measurable fun k : Fin M ↦ if σ k then S else -S).comp
        measurable_fst))
  have hE_int : Integrable (fun ω ↦ E (id ω)) μ := by
    have hsnd : Integrable (fun p : Fin M × ℝ ↦ |p.2|) μ := by
      have hid := (TauCeti.Probability.integrable_id_logisticMeasure 0 1).abs
      have hm : μ.map Prod.snd = TauCeti.Probability.logisticMeasure 0 1 := by
        dsimp only [μ, prodLogisticMeasure]
        rw [Measure.map_snd_prod, measure_univ, one_smul]
      have hm_eq : Integrable (fun x : ℝ ↦ |x|) (μ.map Prod.snd) := hm ▸ hid
      exact (integrable_map_measure continuous_abs.measurable.aestronglyMeasurable
        continuous_snd.measurable.aemeasurable).mp hm_eq
    exact hsnd.add (integrable_const S)
  have hf_env : ∀ f ∈ ℱ, ∀ a, ‖f a‖ ≤ E a := by
    rintro _ ⟨σ, rfl⟩ p
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    change |p.2 + if σ p.1 then S else -S| ≤ |p.2| + S
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    split_ifs <;> simp [abs_of_nonneg (by linarith : 0 ≤ S)]
  have hrad_int : Integrable (multivariateEmpiricalRademacherComplexity ℱ)
      (Measure.pi fun _ : Fin n ↦ μ.map id) :=
    integrable_multivariateEmpiricalRademacherComplexity_of_envelope measurable_id hsep hf_meas
      hE_int hf_env
  refine ⟨n, M, hn, hM_ne, B, h, δ, 1, ℱ, E, hμ_prob, hZ, measurable_id, measurable_const,
    hY_bnd, hcond, hπ_plug, hπ_meas, hsep, hf_meas, hE_int, hf_env,
    (fun a ↦ ⟨E a, fun f hf ↦ hf_env f hf a⟩), hrad_int, hh, hh1, hδ, hδ1, ?_⟩
  · let Pn : Measure (Fin n → Fin M × ℝ) := Measure.pi fun _ : Fin n ↦ μ
    let rhs : ℝ :=
      C * (B * 1 * h + (B ^ 2 / h) * R + B * √(Real.log (1 / δ) / (n : ℝ)))
    have hrhs_lt : rhs < B / 2 := by
      have h1 : C * (B * 1 * h) ≤ B / 8 := by
        have hCh : C * h ≤ 1 / 8 := by
          have hh_le : h ≤ 1 / (8 * (C + 1)) := min_le_right _ _
          have hC_lt : C / (8 * (C + 1)) < 1 / 8 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
          calc C * h ≤ C * (1 / (8 * (C + 1))) := mul_le_mul_of_nonneg_left hh_le hC.le
            _ = C / (8 * (C + 1)) := by ring
            _ ≤ 1 / 8 := hC_lt.le
        calc C * (B * 1 * h) = B * (C * h) := by ring
          _ ≤ B * (1 / 8) := mul_le_mul_of_nonneg_left hCh hB.le
          _ = B / 8 := by ring
      have h2 : C * ((B ^ 2 / h) * R) < B / 8 := by
        have hR_le : R ≤ max R 1 := le_max_left _ _
        have hCB : C * (B * max R 1 / h) < 1 / 8 := by
          have heq : B * max R 1 / h = 1 / (8 * (C + 1)) := by
            dsimp [B]; field_simp [hh.ne', hmaxR.ne']
          rw [heq]
          rw [show C * (1 / (8 * (C + 1))) = C / (8 * (C + 1)) by ring,
            div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith
        calc C * ((B ^ 2 / h) * R) ≤ C * ((B ^ 2 / h) * max R 1) := by
              gcongr
          _ = B * (C * (B * max R 1 / h)) := by ring
          _ < B * (1 / 8) := mul_lt_mul_of_pos_left hCB hB
          _ = B / 8 := by ring
      have h3 : C * (B * √(Real.log (1 / δ) / (n : ℝ))) ≤ B / 4 := by
        have hn_ge : 16 * C ^ 2 * Real.log 4 ≤ (n : ℝ) := by
          have := Nat.le_ceil (16 * C ^ 2 * Real.log 4)
          have hle : (Nat.ceil (16 * C ^ 2 * Real.log 4) : ℝ) ≤ n := by
            dsimp [n]; exact_mod_cast Nat.le_succ _
          linarith
        have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have hdiv : Real.log (1 / δ) / (n : ℝ) ≤ 1 / (16 * C ^ 2) := by
          rw [show (1 / δ : ℝ) = 4 by norm_num [δ], div_le_div_iff₀ hn_pos (by positivity)]
          linarith [mul_le_mul_of_nonneg_right hn_ge zero_le_one,
            show Real.log 4 * (16 * C ^ 2) = 16 * C ^ 2 * Real.log 4 by ring]
        have hsqrt : √(Real.log (1 / δ) / (n : ℝ)) ≤ 1 / (4 * C) := by
          calc √(Real.log (1 / δ) / (n : ℝ)) ≤ √(1 / (16 * C ^ 2)) := Real.sqrt_le_sqrt hdiv
            _ = 1 / (4 * C) := by
                rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
                  show (16 * C ^ 2 : ℝ) = (4 * C) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        have hCsqrt : C * √(Real.log (1 / δ) / (n : ℝ)) ≤ 1 / 4 :=
          (mul_le_mul_of_nonneg_left hsqrt hC.le).trans_eq (by field_simp [hC.ne'])
        calc C * (B * √(Real.log (1 / δ) / (n : ℝ))) =
              B * (C * √(Real.log (1 / δ) / (n : ℝ))) := by ring
          _ ≤ B * (1 / 4) := mul_le_mul_of_nonneg_left hCsqrt hB.le
          _ = B / 4 := by ring
      dsimp only [rhs]; linarith
    let G : Set (Fin n → Fin M × ℝ) := {ωs | ∀ i : Fin n, |(ωs i).2| ≤ S / 2}
    let A : Set (Fin n → Fin M × ℝ) :=
      {ωs | sSup ((fun f ↦
        |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (id (ωs i))) (eucl1Equiv 1)) -
          ∫ ω, trueDecisionLoss π (f (id ω)) (eucl1Equiv 1) ∂μ|) '' ℱ) ≤ rhs}
    have hdisj : G ⊆ Aᶜ := by
      intro ωs hωs hωsA
      change ∀ i : Fin n, |(ωs i).2| ≤ S / 2 at hωs
      change sSup ((fun f ↦
        |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (id (ωs i))) (eucl1Equiv 1)) -
          ∫ ω, trueDecisionLoss π (f (id ω)) (eucl1Equiv 1) ∂μ|) '' ℱ) ≤ rhs at hωsA
      let seen : Finset (Fin M) := Finset.univ.image fun i : Fin n ↦ (ωs i).1
      let σ : Fin M → Bool := fun k ↦ decide (k ∉ seen)
      have hemp_eq : (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fOf σ (ωs i)) (eucl1Equiv 1) = B := by
        have hpt : ∀ i : Fin n, pgbLoss Z h (fOf σ (ωs i)) (eucl1Equiv 1) = B := fun i ↦ by
          have hmem : (ωs i).1 ∈ seen := Finset.mem_image_of_mem _ (Finset.mem_univ i)
          have hsig : σ (ωs i).1 = false := by simp [σ, hmem]
          have hle : (ωs i).2 - S ≤ 0 := by linarith [(abs_le.mp (hωs i)).2, hS10]
          dsimp only [fOf]; rw [hsig]; simp only [Bool.false_eq_true, ↓reduceIte, ← sub_eq_add_neg]
          exact pgbLoss_closedBall_of_nonpos hB hh (Or.inl rfl) (by linarith)
        simp_rw [hpt, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']
      have hexp_le : expectedDecisionLoss μ id (fun _ ↦ eucl1Equiv 1) π (fOf σ) ≤ -(B / 5) := by
        rw [show μ = prodLogisticMeasure M from rfl,
          show π = polyhedralPolicy (vPoly B) from rfl]
        dsimp only [fOf]
        rw [expectedDecisionLoss_finM_shift M hB (fun k ↦ if σ k then S else -S)]
        have hexpS : Real.sigmoid (-S) ≤ 1 / 5 := by
          rw [Real.sigmoid_def, neg_neg]
          have hexp10 : (4 : ℝ) ≤ Real.exp S := by
            have h1 := Real.add_one_le_exp S
            linarith [hS10]
          calc (1 + Real.exp S)⁻¹ ≤ (5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
            _ = 1 / 5 := by norm_num
        have hseen_card : seen.card ≤ n :=
          Finset.card_image_le.trans (by simp)
        have hterm : ∀ k : Fin M,
            B * (1 - 2 * Real.sigmoid (if σ k then S else -S)) ≤
              if k ∈ seen then B else -(3 / 5 : ℝ) * B := fun k ↦ by
          by_cases hk : k ∈ seen
          · simp only [hk, ↓reduceIte]
            have := Real.sigmoid_nonneg (if σ k then S else -S)
            nlinarith
          · have hsig : σ k = true := by simp [σ, hk]
            simp only [hk, ↓reduceIte, hsig]
            have hsigS : 1 - 2 * Real.sigmoid S = -1 + 2 * Real.sigmoid (-S) := by
              rw [Real.sigmoid_neg]; ring
            rw [hsigS]
            nlinarith [hexpS]
        have hsum_le : ∑ k : Fin M, B * (1 - 2 * Real.sigmoid (if σ k then S else -S)) ≤
            (seen.card : ℝ) * B + ((M - seen.card : ℕ) : ℝ) * (-(3 / 5 : ℝ) * B) := by
          calc ∑ k : Fin M, B * (1 - 2 * Real.sigmoid (if σ k then S else -S))
              ≤ ∑ k : Fin M, if k ∈ seen then B else -(3 / 5 : ℝ) * B :=
                Finset.sum_le_sum fun k _ ↦ hterm k
            _ = ∑ _k ∈ seen, B + ∑ _k ∈ Finset.univ \ seen, (-(3 / 5 : ℝ) * B) := by
                rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
                  ← Finset.sdiff_eq_filter]
            _ = (seen.card : ℝ) * B + ((M - seen.card : ℕ) : ℝ) * (-(3 / 5 : ℝ) * B) := by
                rw [Finset.sum_const, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        have hsub_cast : ((M - seen.card : ℕ) : ℝ) = (M : ℝ) - (seen.card : ℝ) :=
          Nat.cast_sub (hseen_card.trans (by dsimp [M]; omega))
        have hbd_seen : (seen.card : ℝ) ≤ n := by exact_mod_cast hseen_card
        have hsum2 : (seen.card : ℝ) * B + ((M - seen.card : ℕ) : ℝ) * (-(3 / 5 : ℝ) * B) ≤
            -(4 * (n : ℝ) / 5) * B := by
          rw [hsub_cast, show (M : ℝ) = 4 * (n : ℝ) by dsimp [M]; push_cast; ring]
          nlinarith [hB]
        calc (M : ℝ)⁻¹ * ∑ k : Fin M, B * (1 - 2 * Real.sigmoid (if σ k then S else -S))
            ≤ (M : ℝ)⁻¹ * (-(4 * (n : ℝ) / 5) * B) :=
              mul_le_mul_of_nonneg_left (hsum_le.trans hsum2) (by positivity)
          _ = -(B / 5) := by
              rw [show (M : ℝ) = 4 * (n : ℝ) by dsimp [M]; push_cast; ring]
              field_simp [hn_pos.ne']
      have hdiff_ge : B ≤ |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fOf σ (id (ωs i))) (eucl1Equiv 1)) -
          ∫ ω, trueDecisionLoss π (fOf σ (id ω)) (eucl1Equiv 1) ∂μ| := by
        have hint_eq : ∫ ω, trueDecisionLoss π (fOf σ (id ω)) (eucl1Equiv 1) ∂μ =
            expectedDecisionLoss μ id (fun _ ↦ eucl1Equiv 1) π (fOf σ) := rfl
        rw [hint_eq, show (fun i ↦ pgbLoss Z h (fOf σ (id (ωs i))) (eucl1Equiv 1)) =
            fun i ↦ pgbLoss Z h (fOf σ (ωs i)) (eucl1Equiv 1) from rfl, hemp_eq]
        exact (by linarith :
          B ≤ B - expectedDecisionLoss μ id (fun _ ↦ eucl1Equiv 1) π (fOf σ)).trans
          (le_abs_self _)
      have hbdd : BddAbove ((fun f ↦
          |((n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (id (ωs i))) (eucl1Equiv 1)) -
            ∫ ω, trueDecisionLoss π (f (id ω)) (eucl1Equiv 1) ∂μ|) '' ℱ) := by
        refine ⟨2 * B, ?_⟩
        rintro _ ⟨f, hf, rfl⟩
        have hemp_bd : |(n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (id (ωs i))) (eucl1Equiv 1)| ≤ B := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
          refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ abs_pgbLoss_le_of_norm_le_one hZ hh (f (ωs i))
              (by rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
                Real.sqrt_sq_eq_abs]; simp))) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
          simp [hn_pos.ne']
        have hint_bd : |∫ ω, trueDecisionLoss π (f (id ω)) (eucl1Equiv 1) ∂μ| ≤ B :=
          abs_expectedDecisionLoss_le hZ measurable_id measurable_const hY_bnd hπ_plug hπ_meas
            (hf_meas f hf)
        exact (abs_sub _ _).trans (by linarith)
      have hsup_ge := hdiff_ge.trans (le_csSup hbdd (mem_image_of_mem _ ⟨σ, rfl⟩))
      linarith [hsup_ge, hωsA, hrhs_lt]
    have hA_sub : A ⊆ Gᶜ := fun ωs hωsA hωsG ↦ hdisj hωsG hωsA
    have hm_G : MeasurableSet G := measurableSet_all_coords_bounded M n (S / 2)
    have hG := prob_all_coords_bounded_ge M n hn
    have hA_le : Pn.real A ≤ 1 / 8 := by
      calc Pn.real A ≤ Pn.real Gᶜ := measureReal_mono hA_sub
        _ = 1 - Pn.real G := by rw [measureReal_compl hm_G, probReal_univ]
        _ ≤ 1 / 8 := by linarith [hG]
    calc Pn.real A ≤ 1 / 8 := hA_le
      _ < 1 - δ := by norm_num [δ]

end CounterexampleGenBSq

/-! ### Counterexample 2: `B ^ 3` scaling in `thm:ExcessRegret` (i) -/

section CounterexampleExcessRegretBCube

/-- Counterexample showing that a `√(B ^ 3 * L * ℜ^n(ℱ))` excess-regret scaling fails as `B → 0+`:
for every `C > 0`, there exist `n`, `M = 4 * n`, `B > 0`, `L = 1`, a finite predictor class `ℱ` on
`Fin M × ℝ` independent of `B`, and a Borel-measurable empirical PGB minimizer `fhat` at the tuned
bandwidth `tunedBandwidthGeneral L ℜ^n(ℱ) n` satisfying every boundedness, smoothness, and
separability assumption, yet `E[excessRegret (fhat)] > C * (√(B ^ 3 * L * ℜ^n(ℱ)) + B / √n)`. -/
theorem errata_excessRegret_B_cube_counterexample :
    ∀ C : ℝ, 0 < C →
      ∃ (n M : ℕ) (_ : 0 < n) (_ : NeZero M) (B L : ℝ)
        (ℱ : Set (Fin M × ℝ → EuclideanSpace ℝ (Fin 1)))
        (E : Fin M × ℝ → ℝ)
        (fhat : (Fin n → Fin M × ℝ) → Fin M × ℝ → EuclideanSpace ℝ (Fin 1)),
        let μ : Measure (Fin M × ℝ) := prodLogisticMeasure M
        let X : Fin M × ℝ → Fin M × ℝ := id
        let Y : Fin M × ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ eucl1Equiv 1
        let Z : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 B
        let π : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := polyhedralPolicy (vPoly B)
        let h : ℝ := tunedBandwidthGeneral L
          (multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ) n
        IsProbabilityMeasure μ ∧
          HasBoundedFeasibleSet Z B ∧
          Measurable X ∧
          Measurable Y ∧
          HasUnitBoundedResponse μ Y ∧
          ℱ.Nonempty ∧
          @HasLipschitzLogCondDensity (Fin M × ℝ) (Fin M × ℝ) _ 1 μ
            (by
              have : IsProbabilityMeasure μ := isProbabilityMeasure_prodLogisticMeasure M
              exact inferInstance)
            X Y ℱ L ∧
          IsPlugInPolicy Z π ∧
          Measurable π ∧
          HasCountablePointwiseDenseVec ℱ ∧
          (∀ f ∈ ℱ, Measurable f) ∧
          Integrable (fun ω ↦ E (X ω)) μ ∧
          (∀ f ∈ ℱ, ∀ a, ‖f a‖ ≤ E a) ∧
          (∀ a, ∃ C, ∀ f ∈ ℱ, ‖f a‖ ≤ C) ∧
          Integrable (multivariateEmpiricalRademacherComplexity ℱ)
            (Measure.pi fun _ : Fin n ↦ μ.map X) ∧
          (∀ ωs, fhat ωs ∈ ℱ) ∧
          (∀ ωs, ∀ f ∈ ℱ,
            (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fhat ωs (X (ωs i))) (Y (ωs i)) ≤
              (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (X (ωs i))) (Y (ωs i))) ∧
          AEStronglyMeasurable
            (fun ωs ↦ expectedDecisionLoss μ X Y π (fhat ωs))
            (Measure.pi fun _ : Fin n ↦ μ) ∧
          C * (√(B ^ 3 * L *
            multivariatePopulationRademacherComplexity (Fin n) (μ.map X) ℱ) +
            B / √(n : ℝ)) <
            ∫ ωs, excessRegret μ X Y π ℱ (fhat ωs) ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  intro C hC
  let n : ℕ := Nat.ceil ((128 * C) ^ 2) + 1
  have hn : 0 < n := Nat.succ_pos _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let M : ℕ := 4 * n
  have hM_ne : NeZero M := ⟨by omega⟩
  have hM_pos : (0 : ℝ) < M := by dsimp [M]; positivity
  let μ : Measure (Fin M × ℝ) := prodLogisticMeasure M
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_prodLogisticMeasure M
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin M))) :=
    isProbabilityMeasure_uniformFin M
  have : IsProbabilityMeasure (TauCeti.Probability.logisticMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_logisticMeasure zero_lt_one 0
  let S : ℝ := max 10 (2 * (Real.log (16 * (n : ℝ)) + 4))
  have hS10 : 10 ≤ S := le_max_left _ _
  let fOf (σ : Fin M → Bool) (p : Fin M × ℝ) : EuclideanSpace ℝ (Fin 1) :=
    eucl1Equiv (p.2 + if σ p.1 then S else -S)
  let fTrue (p : Fin M × ℝ) : EuclideanSpace ℝ (Fin 1) := eucl1Equiv (p.2 + S)
  let goodSig : Finset (Fin M → Bool) :=
    Finset.univ.filter fun σ : Fin M → Bool ↦
      (Finset.univ.filter fun k : Fin M ↦ σ k = true).card ≤ n
  have hfalse_mem : (fun _ : Fin M ↦ false) ∈ goodSig :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  let K₀ : ℕ := Fintype.card goodSig
  have hK₀_pos : 0 < K₀ := Fintype.card_pos_iff.mpr ⟨⟨fun _ ↦ false, hfalse_mem⟩⟩
  let e₀ : Fin K₀ ≃ goodSig := (Fintype.equivFin goodSig).symm
  let gIdx (k : Fin (K₀ + 1)) : Fin M × ℝ → EuclideanSpace ℝ (Fin 1) :=
    if hk : k.1 < K₀ then fOf (e₀ ⟨k.1, hk⟩).1 else fTrue
  let ℱ : Set (Fin M × ℝ → EuclideanSpace ℝ (Fin 1)) := Set.range gIdx
  have hℱ_ne : ℱ.Nonempty := ⟨fTrue, ⟨⟨K₀, Nat.lt_succ_self K₀⟩, by simp [gIdx]⟩⟩
  let R : ℝ := multivariatePopulationRademacherComplexity (Fin n) (μ.map id) ℱ
  let maxR : ℝ := max R 1
  have hmaxR : 0 < maxR := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let B : ℝ := 1 / ((128 * C) ^ 2 * maxR + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  let E : Fin M × ℝ → ℝ := fun p ↦ |p.2| + S
  let Z : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 B
  let π : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := polyhedralPolicy (vPoly B)
  let h : ℝ := tunedBandwidthGeneral 1 R n
  have hh : 0 < h := tunedBandwidthGeneral_pos zero_lt_one R hn
  have hh1 : h < 1 := by simpa only [one_div_one] using tunedBandwidthGeneral_lt_inv zero_lt_one R n
  have hZ : HasBoundedFeasibleSet Z B := hasBoundedFeasibleSet_closedBall hB
  have hY_bnd : HasUnitBoundedResponse μ (fun _ ↦ eucl1Equiv 1) :=
    Eventually.of_forall fun _ ↦ by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      simp
  have hℱ_form : ∀ f ∈ ℱ, ∃ c : Fin M → ℝ, f = fun p ↦ eucl1Equiv (p.2 + c p.1) := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k.1 < K₀
    · refine ⟨fun m ↦ if (e₀ ⟨k.1, hk⟩).1 m then S else -S, ?_⟩
      simp [gIdx, hk, fOf]
    · refine ⟨fun _ ↦ S, ?_⟩
      simp [gIdx, hk, fTrue]
  have hcond : @HasLipschitzLogCondDensity (Fin M × ℝ) (Fin M × ℝ) _ 1 μ
      (by have : IsProbabilityMeasure μ := isProbabilityMeasure_prodLogisticMeasure M
          exact inferInstance)
      id (fun _ ↦ eucl1Equiv 1) ℱ 1 := by
    convert hasLipschitzLogCondDensity_finM_shift M ℱ hℱ_form
  have hvt : IsVertexTieBreakPolicy Z π :=
    (isVertexTieBreakPolicy_def Z π).mpr ⟨2, inferInstance, vPoly B, vPoly_injective hB,
      (closedBall_zero_extremePoints hB).symm, rfl⟩
  have hπ_plug : IsPlugInPolicy Z π := hvt.isPlugInPolicy hZ.1 hZ.2.1
  have hπ_meas : Measurable π := hvt.measurable
  have hsep : HasCountablePointwiseDenseVec ℱ :=
    HasCountablePointwiseDenseVec.of_countable (Set.countable_range gIdx)
  have hf_meas : ∀ f ∈ ℱ, Measurable f := by
    intro f hf
    obtain ⟨c, rfl⟩ := hℱ_form f hf
    exact eucl1Equiv.measurable.comp (continuous_snd.measurable.add
      ((measurable_from_top : Measurable c).comp measurable_fst))
  have hE_int : Integrable (fun ω ↦ E (id ω)) μ := by
    have hsnd : Integrable (fun p : Fin M × ℝ ↦ |p.2|) μ := by
      have hid := (TauCeti.Probability.integrable_id_logisticMeasure 0 1).abs
      have hm : μ.map Prod.snd = TauCeti.Probability.logisticMeasure 0 1 := by
        dsimp only [μ, prodLogisticMeasure]
        rw [Measure.map_snd_prod, measure_univ, one_smul]
      have hm_eq : Integrable (fun x : ℝ ↦ |x|) (μ.map Prod.snd) := hm ▸ hid
      exact (integrable_map_measure continuous_abs.measurable.aestronglyMeasurable
        continuous_snd.measurable.aemeasurable).mp hm_eq
    exact hsnd.add (integrable_const S)
  have hf_env : ∀ f ∈ ℱ, ∀ a, ‖f a‖ ≤ E a := by
    intro f hf p
    obtain ⟨c, hc⟩ := hℱ_form f hf
    have h_abs : ∀ m : Fin M, |c m| ≤ S := by
      rcases hf with ⟨k, rfl⟩
      by_cases hk : k.1 < K₀
      · have hceq : c = fun m ↦ if (e₀ ⟨k.1, hk⟩).1 m then S else -S := by
          ext m
          have := congrArg (fun fn : Fin M × ℝ → EuclideanSpace ℝ (Fin 1) ↦ (fn (m, 0)) 0) hc
          dsimp [gIdx] at this
          simp only [hk, ↓reduceDIte, fOf, eucl1Equiv_apply, zero_add] at this
          exact this.symm
        intro m; rw [hceq]; dsimp only; split_ifs <;> simp [abs_of_nonneg (by linarith : 0 ≤ S)]
      · have hceq : c = fun _ ↦ S := by
          ext m
          have := congrArg (fun fn : Fin M × ℝ → EuclideanSpace ℝ (Fin 1) ↦ (fn (m, 0)) 0) hc
          dsimp [gIdx] at this
          simp only [hk, ↓reduceDIte, fTrue, eucl1Equiv_apply, zero_add] at this
          exact this.symm
        intro m; rw [hceq]; simp [abs_of_nonneg (by linarith : 0 ≤ S)]
    rw [hc, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]
    change |p.2 + c p.1| ≤ |p.2| + S
    exact (abs_add_le _ _).trans (add_le_add le_rfl (h_abs p.1))
  let emp (ωs : Fin n → Fin M × ℝ) (k : Fin (K₀ + 1)) : ℝ :=
    (n : ℝ)⁻¹ * ∑ i : Fin n, pgbLoss Z h (gIdx k (ωs i)) (eucl1Equiv 1)
  let minSet (ωs : Fin n → Fin M × ℝ) : Finset (Fin (K₀ + 1)) :=
    Finset.univ.filter fun k : Fin (K₀ + 1) ↦ ∀ j : Fin (K₀ + 1), emp ωs k ≤ emp ωs j
  have hminSet_ne : ∀ ωs, (minSet ωs).Nonempty := fun ωs ↦ by
    obtain ⟨k, _, hk⟩ := Finset.univ.exists_min_image (emp ωs) Finset.univ_nonempty
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun j ↦ hk j (Finset.mem_univ j)⟩⟩
  let kBest (ωs : Fin n → Fin M × ℝ) : Fin (K₀ + 1) := (minSet ωs).min' (hminSet_ne ωs)
  let fhat (ωs : Fin n → Fin M × ℝ) : Fin M × ℝ → EuclideanSpace ℝ (Fin 1) := gIdx (kBest ωs)
  have hfhat_mem : ∀ ωs, fhat ωs ∈ ℱ := fun ωs ↦ ⟨kBest ωs, rfl⟩
  have hfhat_min : ∀ ωs, ∀ f ∈ ℱ,
      (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (fhat ωs (id (ωs i))) (eucl1Equiv 1) ≤
        (n : ℝ)⁻¹ * ∑ i, pgbLoss Z h (f (id (ωs i))) (eucl1Equiv 1) := by
    rintro ωs _ ⟨j, rfl⟩
    have hmem : kBest ωs ∈ minSet ωs := Finset.min'_mem (minSet ωs) (hminSet_ne ωs)
    exact (Finset.mem_filter.mp hmem).2 j
  have hemp_meas : ∀ k : Fin (K₀ + 1), Measurable (fun ωs ↦ emp ωs k) := fun k ↦ by
    have hVcont := continuous_valueObj hZ.1 hZ.2.1
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have hg_i : Measurable (fun ωs : Fin n → Fin M × ℝ ↦ gIdx k (ωs i)) :=
      (hf_meas (gIdx k) ⟨k, rfl⟩).comp (measurable_pi_apply i)
    have hpgb : (fun ωs : Fin n → Fin M × ℝ ↦ pgbLoss Z h (gIdx k (ωs i)) (eucl1Equiv 1)) =
        fun ωs ↦ (valueObj Z (gIdx k (ωs i)) -
          valueObj Z (gIdx k (ωs i) - h • eucl1Equiv 1)) / h := by
      ext ωs; exact pgbLoss_apply Z h _ _
    rw [hpgb]
    exact ((hVcont.measurable.comp hg_i).sub
      (hVcont.measurable.comp (hg_i.sub measurable_const))).div_const h
  have hkBest_meas : Measurable kBest := by
    intro s _
    have hpre : kBest ⁻¹' s = ⋃ k ∈ s, {ωs : Fin n → Fin M × ℝ | kBest ωs = k} := by
      ext ωs; simp
    rw [hpre]
    refine MeasurableSet.biUnion (Set.toFinite s).countable fun k _ ↦ ?_
    let A (m : Fin (K₀ + 1)) : Set (Fin n → Fin M × ℝ) :=
      ⋂ j : Fin (K₀ + 1), {ωs | emp ωs m ≤ emp ωs j}
    have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦
      MeasurableSet.iInter fun j ↦ measurableSet_le (hemp_meas m) (hemp_meas j)
    have hmem_A : ∀ m ωs, ωs ∈ A m ↔ m ∈ minSet ωs := fun m ωs ↦ by
      simp [A, minSet, Set.mem_iInter]
    have heq_set : {ωs : Fin n → Fin M × ℝ | kBest ωs = k} =
        A k ∩ ⋂ (k' : Fin (K₀ + 1)), {ωs | k' < k → ωs ∉ A k'} := by
      ext ωs
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, hmem_A]
      constructor
      · intro hk
        refine ⟨hk ▸ Finset.min'_mem _ (hminSet_ne ωs), fun k' hk' hk'mem ↦ ?_⟩
        have hle := Finset.min'_le (minSet ωs) k' hk'mem
        change kBest ωs ≤ k' at hle
        rw [hk] at hle
        exact not_lt_of_ge hle hk'
      · rintro ⟨hk_mem, hno_lt⟩
        have h1 : kBest ωs ≤ k := Finset.min'_le (minSet ωs) k hk_mem
        have h2 : ¬ kBest ωs < k := fun hlt ↦
          hno_lt (kBest ωs) hlt (Finset.min'_mem (minSet ωs) (hminSet_ne ωs))
        exact le_antisymm h1 (not_lt.mp h2)
    rw [heq_set]
    refine (hA_meas k).inter (MeasurableSet.iInter fun k' ↦ ?_)
    by_cases hk' : k' < k
    · have heq' : {ωs : Fin n → Fin M × ℝ | k' < k → ωs ∉ A k'} = (A k')ᶜ := by
        ext ωs; simp [hk']
      rw [heq']; exact (hA_meas k').compl
    · have heq' : {ωs : Fin n → Fin M × ℝ | k' < k → ωs ∉ A k'} = Set.univ := by
        ext ωs; simp [hk']
      rw [heq']; exact MeasurableSet.univ
  have hfhat_meas : AEStronglyMeasurable
      (fun ωs ↦ expectedDecisionLoss μ id (fun _ ↦ eucl1Equiv 1) π (fhat ωs))
      (Measure.pi fun _ : Fin n ↦ μ) := by
    have hcomp : (fun ωs ↦ expectedDecisionLoss μ id (fun _ ↦ eucl1Equiv 1) π (fhat ωs)) =
        (fun k : Fin (K₀ + 1) ↦
          expectedDecisionLoss μ id (fun _ ↦ eucl1Equiv 1) π (gIdx k)) ∘ kBest := rfl
    rw [hcomp]
    exact ((measurable_from_top : Measurable fun k : Fin (K₀ + 1) ↦
      expectedDecisionLoss μ id (fun _ ↦ eucl1Equiv 1) π (gIdx k)).comp
        hkBest_meas).aestronglyMeasurable
  have hrad_int : Integrable (multivariateEmpiricalRademacherComplexity ℱ)
      (Measure.pi fun _ : Fin n ↦ μ.map id) :=
    integrable_multivariateEmpiricalRademacherComplexity_of_envelope measurable_id hsep hf_meas
      hE_int hf_env
  refine ⟨n, M, hn, hM_ne, B, 1, ℱ, E, fhat, hμ_prob, hZ, measurable_id, measurable_const,
    hY_bnd, hℱ_ne, hcond, hπ_plug, hπ_meas, hsep, hf_meas, hE_int, hf_env,
    (fun a ↦ ⟨E a, fun f hf ↦ hf_env f hf a⟩), hrad_int, hfhat_mem, hfhat_min, hfhat_meas, ?_⟩
  let Pn : Measure (Fin n → Fin M × ℝ) := Measure.pi fun _ : Fin n ↦ μ
  have hexpS : Real.sigmoid (-S) ≤ 1 / 5 := by
    rw [Real.sigmoid_def, neg_neg]
    have hexp4 : (4 : ℝ) ≤ Real.exp S := by linarith [Real.add_one_le_exp S, hS10]
    calc (1 + Real.exp S)⁻¹ ≤ (5 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ = 1 / 5 := by norm_num
  have hfTrue_le : expectedDecisionLoss μ id (fun _ ↦ eucl1Equiv 1) π fTrue ≤ -(3 / 5 : ℝ) * B := by
    rw [show μ = prodLogisticMeasure M from rfl, show π = polyhedralPolicy (vPoly B) from rfl]
    change expectedDecisionLoss (prodLogisticMeasure M) id (fun _ ↦ eucl1Equiv 1)
      (polyhedralPolicy (vPoly B)) (fun p ↦ eucl1Equiv (p.2 + (fun _ ↦ S) p.1)) ≤ _
    rw [expectedDecisionLoss_finM_shift M hB (fun _ ↦ S)]
    have hsigS : 1 - 2 * Real.sigmoid S = -1 + 2 * Real.sigmoid (-S) := by
      rw [Real.sigmoid_neg]; ring
    have hterm : B * (1 - 2 * Real.sigmoid S) ≤ -(3 / 5 : ℝ) * B := by
      rw [hsigS]; nlinarith [hexpS]
    calc (M : ℝ)⁻¹ * ∑ _ : Fin M, B * (1 - 2 * Real.sigmoid S)
        ≤ (M : ℝ)⁻¹ * ∑ _ : Fin M, (-(3 / 5 : ℝ) * B) := by gcongr
      _ = (M : ℝ)⁻¹ * ((M : ℝ) * (-(3 / 5 : ℝ) * B)) := by simp
      _ = -(3 / 5 : ℝ) * B := by field_simp [hM_pos.ne']
  have hfOf_ge : ∀ σ ∈ goodSig,
      (1 / 5 : ℝ) * B ≤ expectedDecisionLoss μ id (fun _ ↦ eucl1Equiv 1) π (fOf σ) := by
    intro σ hσ
    rw [show μ = prodLogisticMeasure M from rfl, show π = polyhedralPolicy (vPoly B) from rfl]
    dsimp only [fOf]
    rw [expectedDecisionLoss_finM_shift M hB (fun k ↦ if σ k then S else -S)]
    let T : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ σ k = true
    have hT_card : T.card ≤ n := (Finset.mem_filter.mp hσ).2
    have hterm : ∀ k : Fin M,
        (if k ∈ T then -B else (3 / 5 : ℝ) * B) ≤
          B * (1 - 2 * Real.sigmoid (if σ k then S else -S)) := fun k ↦ by
      by_cases hk : k ∈ T
      · have hsig : σ k = true := (Finset.mem_filter.mp hk).2
        simp only [hk, ↓reduceIte, hsig]
        have hsig_le : Real.sigmoid S ≤ 1 := by
          rw [← neg_neg S, Real.sigmoid_neg]
          linarith [Real.sigmoid_nonneg (-S)]
        nlinarith [hB]
      · have hsig_f : σ k = false := by
          simpa [T] using hk
        simp only [hk, ↓reduceIte, hsig_f, Bool.false_eq_true]
        nlinarith [hexpS, hB]
    have hsum_ge : (T.card : ℝ) * (-B) + ((M - T.card : ℕ) : ℝ) * ((3 / 5 : ℝ) * B) ≤
        ∑ k : Fin M, B * (1 - 2 * Real.sigmoid (if σ k then S else -S)) := by
      calc (T.card : ℝ) * (-B) + ((M - T.card : ℕ) : ℝ) * ((3 / 5 : ℝ) * B)
          = ∑ _k ∈ T, (-B) + ∑ _k ∈ Finset.univ \ T, ((3 / 5 : ℝ) * B) := by
            rw [Finset.sum_const, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        _ = ∑ k : Fin M, if k ∈ T then -B else (3 / 5 : ℝ) * B := by
            rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
              ← Finset.sdiff_eq_filter]
        _ ≤ ∑ k : Fin M, B * (1 - 2 * Real.sigmoid (if σ k then S else -S)) :=
            Finset.sum_le_sum fun k _ ↦ hterm k
    have hsub_cast : ((M - T.card : ℕ) : ℝ) = (M : ℝ) - (T.card : ℝ) :=
      Nat.cast_sub (hT_card.trans (by dsimp [M]; omega))
    have hT_real : (T.card : ℝ) ≤ n := by exact_mod_cast hT_card
    have hsum2 : (4 * (n : ℝ) / 5) * B ≤
        (T.card : ℝ) * (-B) + ((M - T.card : ℕ) : ℝ) * ((3 / 5 : ℝ) * B) := by
      rw [hsub_cast, show (M : ℝ) = 4 * (n : ℝ) by dsimp [M]; push_cast; ring]
      nlinarith [hB]
    calc (1 / 5 : ℝ) * B = (M : ℝ)⁻¹ * ((4 * (n : ℝ) / 5) * B) := by
          rw [show (M : ℝ) = 4 * (n : ℝ) by dsimp [M]; push_cast; ring]
          field_simp [hn_pos.ne']
      _ ≤ (M : ℝ)⁻¹ * ∑ k : Fin M, B * (1 - 2 * Real.sigmoid (if σ k then S else -S)) :=
          mul_le_mul_of_nonneg_left (hsum2.trans hsum_ge) (by positivity)
  have hinf_le : sInf (expectedDecisionLoss μ id (fun _ ↦ eucl1Equiv 1) π '' ℱ) ≤
      -(3 / 5 : ℝ) * B := by
    have hbd : BddBelow (expectedDecisionLoss μ id (fun _ ↦ eucl1Equiv 1) π '' ℱ) :=
      ⟨-B, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ (abs_le.mp (abs_expectedDecisionLoss_le hZ measurable_id
        measurable_const hY_bnd hπ_plug hπ_meas (hf_meas f hf))).1⟩
    exact (csInf_le hbd (mem_image_of_mem _ ⟨⟨K₀, Nat.lt_succ_self K₀⟩, by simp [gIdx]⟩)).trans
      hfTrue_le
  let G : Set (Fin n → Fin M × ℝ) := {ωs | ∀ i : Fin n, |(ωs i).2| ≤ S / 2}
  have hm_G : MeasurableSet G := measurableSet_all_coords_bounded M n (S / 2)
  have hreg_G : ∀ ωs ∈ G,
      (4 / 5 : ℝ) * B ≤ excessRegret μ id (fun _ ↦ eucl1Equiv 1) π ℱ (fhat ωs) := by
    intro ωs hωs
    change ∀ i : Fin n, |(ωs i).2| ≤ S / 2 at hωs
    let seen : Finset (Fin M) := Finset.univ.image fun i : Fin n ↦ (ωs i).1
    let σ₀ : Fin M → Bool := fun m ↦ decide (m ∈ seen)
    have hσ₀_mem : σ₀ ∈ goodSig := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hfilt : (Finset.univ.filter fun m : Fin M ↦ σ₀ m = true) = seen := by
        ext m; simp [σ₀]
      rw [hfilt]
      exact Finset.card_image_le.trans (by simp)
    let i₀ : Fin K₀ := e₀.symm ⟨σ₀, hσ₀_mem⟩
    let k₀ : Fin (K₀ + 1) := ⟨i₀.1, Nat.lt_succ_of_lt i₀.2⟩
    have hk₀_emp : emp ωs k₀ = -B := by
      have hpt : ∀ i : Fin n, pgbLoss Z h (gIdx k₀ (ωs i)) (eucl1Equiv 1) = -B := fun i ↦ by
        have hg_eq : gIdx k₀ = fOf σ₀ := by
          dsimp only [gIdx, k₀]
          split_ifs with hk
          · simp [i₀]
          · exact absurd i₀.2 hk
        have hmem : (ωs i).1 ∈ seen := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hsig : σ₀ (ωs i).1 = true := by simp [σ₀, hmem]
        have hge : h ≤ ((ωs i).2 + S) * 1 := by
          linarith [(abs_le.mp (hωs i)).1, hS10, hh1]
        rw [hg_eq]
        dsimp only [fOf]
        simp only [hsig, ↓reduceIte]
        exact pgbLoss_closedBall_of_ge hB hh (Or.inl rfl) hge
      dsimp only [emp]
      simp_rw [hpt, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have h_all_ge : ∀ j : Fin (K₀ + 1), -B ≤ emp ωs j := fun j ↦ by
      dsimp only [emp]
      have hpt : ∀ i : Fin n, -B ≤ pgbLoss Z h (gIdx j (ωs i)) (eucl1Equiv 1) := fun i ↦ by
        obtain ⟨c, hc⟩ := hℱ_form (gIdx j) ⟨j, rfl⟩
        rw [hc]
        exact pgbLoss_closedBall_ge hB hh (Or.inl rfl) _
      calc -B = (n : ℝ)⁻¹ * ((n : ℝ) * (-B)) := by field_simp [hn_pos.ne']
        _ = (n : ℝ)⁻¹ * ∑ _i : Fin n, (-B) := by simp
        _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, pgbLoss Z h (gIdx j (ωs i)) (eucl1Equiv 1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
              (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hk₀_in : k₀ ∈ minSet ωs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ by rw [hk₀_emp]; exact h_all_ge j⟩
    have hbest_lt : (kBest ωs).1 < K₀ :=
      lt_of_le_of_lt (Fin.le_def.mp (Finset.min'_le (minSet ωs) k₀ hk₀_in)) i₀.2
    have hfhat_eq : fhat ωs = fOf (e₀ ⟨(kBest ωs).1, hbest_lt⟩).1 := by
      dsimp only [fhat, gIdx]
      simp only [hbest_lt, ↓reduceDIte]
    have hexp_ge : (1 / 5 : ℝ) * B ≤
        expectedDecisionLoss μ id (fun _ ↦ eucl1Equiv 1) π (fhat ωs) := by
      rw [hfhat_eq]
      exact hfOf_ge _ (e₀ ⟨(kBest ωs).1, hbest_lt⟩).2
    rw [excessRegret_apply]
    linarith [hexp_ge, hinf_le]
  have hreg_nn : ∀ ωs, 0 ≤ excessRegret μ id (fun _ ↦ eucl1Equiv 1) π ℱ (fhat ωs) := fun ωs ↦
    excessRegret_nonneg μ id (fun _ ↦ eucl1Equiv 1) π (fun g hg ↦ (abs_le.mp
      (abs_expectedDecisionLoss_le hZ measurable_id measurable_const hY_bnd hπ_plug hπ_meas
        (hf_meas g hg))).1) (hfhat_mem ωs)
  have hreg_int : Integrable (fun ωs ↦ excessRegret μ id (fun _ ↦ eucl1Equiv 1) π ℱ (fhat ωs))
      Pn := by
    refine Integrable.of_bound
      ((hfhat_meas.sub aestronglyMeasurable_const) : AEStronglyMeasurable
        (fun ωs ↦ excessRegret μ id (fun _ ↦ eucl1Equiv 1) π ℱ (fhat ωs)) Pn)
      (2 * B) (ae_of_all Pn fun ωs ↦ ?_)
    have hle := excessRegret_le_two_mul_B μ id (fun _ ↦ eucl1Equiv 1) π (fun g hg ↦
      abs_expectedDecisionLoss_le hZ measurable_id measurable_const hY_bnd hπ_plug hπ_meas
        (hf_meas g hg)) (hfhat_mem ωs)
    rw [Real.norm_eq_abs, abs_of_nonneg (hreg_nn ωs)]
    exact hle
  have hind_le : ∀ ωs, ((4 / 5 : ℝ) * B) * G.indicator (fun _ ↦ (1 : ℝ)) ωs ≤
      excessRegret μ id (fun _ ↦ eucl1Equiv 1) π ℱ (fhat ωs) := fun ωs ↦ by
    by_cases hωs : ωs ∈ G
    · simp only [Set.indicator_of_mem hωs, mul_one]
      exact hreg_G ωs hωs
    · simp only [Set.indicator_of_notMem hωs, mul_zero]
      exact hreg_nn ωs
  have hind_int : Integrable (fun ωs ↦ ((4 / 5 : ℝ) * B) * G.indicator (fun _ ↦ (1 : ℝ)) ωs)
      Pn := ((integrable_const (1 : ℝ)).indicator hm_G).const_mul _
  have hG := prob_all_coords_bounded_ge M n hn
  have h_lhs_ge : (7 / 10 : ℝ) * B ≤
      ∫ ωs, excessRegret μ id (fun _ ↦ eucl1Equiv 1) π ℱ (fhat ωs) ∂Pn := by
    have h1 := integral_mono hind_int hreg_int hind_le
    rw [integral_const_mul, show (fun ωs ↦ G.indicator (fun _ ↦ (1 : ℝ)) ωs) = G.indicator 1
      from rfl, integral_indicator_one hm_G] at h1
    have h2 : (7 / 10 : ℝ) * B ≤ ((4 / 5 : ℝ) * B) * Pn.real G := by nlinarith [hG, hB]
    exact h2.trans h1
  have hBR : B * R < 1 / (128 * C) ^ 2 := by
    have h1 : B * maxR < 1 / (128 * C) ^ 2 := by
      dsimp [B]
      rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_left (le_max_left R 1) hB.le).trans_lt h1
  have hterm1 : C * √(B ^ 3 * 1 * R) < B / 128 := by
    have hsqrt_BR : √(B * R) < 1 / (128 * C) := by
      calc √(B * R) < √(1 / (128 * C) ^ 2) := Real.sqrt_lt_sqrt (by
            have hR_nn : 0 ≤ R := by
              rw [show R = multivariatePopulationRademacherComplexity (Fin n) (μ.map id) ℱ
                from rfl, multivariatePopulationRademacherComplexity_def]
              refine integral_nonneg fun x ↦ multivariateEmpiricalRademacherComplexity_nonneg
                ⟨S + Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |(x i).2|), ?_⟩
              rintro _ hf i
              refine (hf_env _ hf (x i)).trans ?_
              dsimp [E]
              linarith [Finset.le_sup' (fun j : Fin n ↦ |(x j).2|) (Finset.mem_univ i)]
            exact mul_nonneg hB.le hR_nn) hBR
        _ = 1 / (128 * C) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
    have heq : √(B ^ 3 * 1 * R) = B * √(B * R) := by
      rw [show B ^ 3 * 1 * R = B ^ 2 * (B * R) by ring, Real.sqrt_mul (sq_nonneg B),
        Real.sqrt_sq hB.le]
    rw [heq]
    calc C * (B * √(B * R)) < C * (B * (1 / (128 * C))) := by gcongr
      _ = B / 128 := by field_simp [hC.ne']
  have hterm2 : C * (B / √(n : ℝ)) ≤ B / 128 := by
    have hn_ge : (128 * C) ^ 2 ≤ (n : ℝ) := by
      have hceil := Nat.le_ceil ((128 * C) ^ 2)
      have hle : (Nat.ceil ((128 * C) ^ 2) : ℝ) ≤ n := by
        dsimp [n]; exact_mod_cast Nat.le_succ _
      exact hceil.trans hle
    have h128_le : 128 * C ≤ √(n : ℝ) := by
      calc 128 * C = √((128 * C) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √(n : ℝ) := Real.sqrt_le_sqrt hn_ge
    have hdiv : C / √(n : ℝ) ≤ 1 / 128 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hn_pos) (by norm_num)]
      linarith
    calc C * (B / √(n : ℝ)) = B * (C / √(n : ℝ)) := by ring
      _ ≤ B * (1 / 128) := mul_le_mul_of_nonneg_left hdiv hB.le
      _ = B / 128 := by ring
  have h_rhs_lt : C * (√(B ^ 3 * 1 * R) + B / √(n : ℝ)) < B / 64 := by linarith
  calc C * (√(B ^ 3 * 1 * R) + B / √(n : ℝ)) < B / 64 := h_rhs_lt
    _ < (7 / 10 : ℝ) * B := by linarith
    _ ≤ ∫ ωs, excessRegret μ id (fun _ ↦ eucl1Equiv 1) π ℱ (fhat ωs) ∂Pn := h_lhs_ge

end CounterexampleExcessRegretBCube

/-! ### Counterexample 3: Clarke subdifferential claim in `lem:SL-properties` (c) footnote 1 -/

section CounterexampleClarkeSubdiff

private def box2Verts : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(-1 : ℝ), 1],
    WithLp.toLp 2 ![1, -1],
    WithLp.toLp 2 ![(-1 : ℝ), -1],
    WithLp.toLp 2 ![1, 1]]

private lemma box2Verts_injective : Function.Injective box2Verts := by
  intro i j hij
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hij
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hij
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [box2Verts] at h0 h1; linarith)

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma box2_extremePoints :
    ({z : EuclideanSpace ℝ (Fin 2) | |z 0| ≤ 1 ∧ |z 1| ≤ 1}).extremePoints ℝ =
      Set.range box2Verts := by
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := {z | |z 0| ≤ 1 ∧ |z 1| ≤ 1}
  ext w
  constructor
  · intro hw
    rw [mem_extremePoints_iff_left] at hw
    have hw0 : |w 0| ≤ 1 := hw.1.1
    have hw1 : |w 1| ≤ 1 := hw.1.2
    have habs0 : |w 0| = 1 := by
      by_contra hne
      have hlt : |w 0| < 1 := lt_of_le_of_ne hw0 hne
      let eps : ℝ := 1 - |w 0|
      let d0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![eps, 0]
      have hx1 : w - d0 ∈ Z := by
        refine ⟨?_, by simpa [d0] using hw1⟩
        change |w 0 - eps| ≤ 1
        rcases abs_le.mp hw0 with ⟨hlo, hhi⟩
        rw [abs_le]; dsimp [eps]
        rcases le_total 0 (w 0) with hw_nn | hw_np
        · rw [abs_of_nonneg hw_nn]; constructor <;> linarith
        · rw [abs_of_nonpos hw_np]; constructor <;> linarith
      have hx2 : w + d0 ∈ Z := by
        refine ⟨?_, by simpa [d0] using hw1⟩
        change |w 0 + eps| ≤ 1
        rcases abs_le.mp hw0 with ⟨hlo, hhi⟩
        rw [abs_le]; dsimp [eps]
        rcases le_total 0 (w 0) with hw_nn | hw_np
        · rw [abs_of_nonneg hw_nn]; constructor <;> linarith
        · rw [abs_of_nonpos hw_np]; constructor <;> linarith
      have hseg : w ∈ openSegment ℝ (w - d0) (w + d0) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext i; fin_cases i <;> simp [d0] <;> ring
      have heq := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) (hw.2 _ hx1 _ hx2 hseg)
      change w 0 - eps = w 0 at heq
      dsimp [eps] at heq
      linarith
    have habs1 : |w 1| = 1 := by
      by_contra hne
      have hlt : |w 1| < 1 := lt_of_le_of_ne hw1 hne
      let eps : ℝ := 1 - |w 1|
      let d1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, eps]
      have hx1 : w - d1 ∈ Z := by
        refine ⟨by simpa [d1] using hw0, ?_⟩
        change |w 1 - eps| ≤ 1
        rcases abs_le.mp hw1 with ⟨hlo, hhi⟩
        rw [abs_le]; dsimp [eps]
        rcases le_total 0 (w 1) with hw_nn | hw_np
        · rw [abs_of_nonneg hw_nn]; constructor <;> linarith
        · rw [abs_of_nonpos hw_np]; constructor <;> linarith
      have hx2 : w + d1 ∈ Z := by
        refine ⟨by simpa [d1] using hw0, ?_⟩
        change |w 1 + eps| ≤ 1
        rcases abs_le.mp hw1 with ⟨hlo, hhi⟩
        rw [abs_le]; dsimp [eps]
        rcases le_total 0 (w 1) with hw_nn | hw_np
        · rw [abs_of_nonneg hw_nn]; constructor <;> linarith
        · rw [abs_of_nonpos hw_np]; constructor <;> linarith
      have hseg : w ∈ openSegment ℝ (w - d1) (w + d1) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext i; fin_cases i <;> simp [d1] <;> ring
      have heq := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) (hw.2 _ hx1 _ hx2 hseg)
      change w 1 - eps = w 1 at heq
      dsimp [eps] at heq
      linarith
    rcases abs_eq zero_le_one |>.mp habs0 with h0p | h0n <;>
      rcases abs_eq zero_le_one |>.mp habs1 with h1p | h1n
    · refine ⟨3, ?_⟩; ext i; fin_cases i <;> simp [box2Verts, h0p, h1p]
    · refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [box2Verts, h0p, h1n]
    · refine ⟨0, ?_⟩; ext i; fin_cases i <;> simp [box2Verts, h0n, h1p]
    · refine ⟨2, ?_⟩; ext i; fin_cases i <;> simp [box2Verts, h0n, h1n]
  · rintro ⟨k, rfl⟩
    rw [mem_extremePoints_iff_left]
    have hmem : box2Verts k ∈ Z := by
      fin_cases k <;> simp [Z, box2Verts]
    refine ⟨hmem, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hcoord : ∀ j : Fin 2, (box2Verts k) j = -1 ∨ (box2Verts k) j = 1 := by
      intro j; fin_cases k <;> fin_cases j <;> simp [box2Verts]
    ext j
    have hj_comb := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u j) hcomb
    change a * x₁ j + b * x₂ j = (box2Verts k) j at hj_comb
    have hx1j : |x₁ j| ≤ 1 := by
      fin_cases j
      · exact hx₁.1
      · exact hx₁.2
    have hx2j : |x₂ j| ≤ 1 := by
      fin_cases j
      · exact hx₂.1
      · exact hx₂.2
    rcases abs_le.mp hx1j with ⟨_, _⟩
    rcases abs_le.mp hx2j with ⟨_, _⟩
    rcases hcoord j with hj_eq | hj_eq <;> rw [hj_eq] at hj_comb ⊢ <;> nlinarith

private lemma valueObj_box2 (s : EuclideanSpace ℝ (Fin 2)) :
    valueObj ({z : EuclideanSpace ℝ (Fin 2) | |z 0| ≤ 1 ∧ |z 1| ≤ 1}) s = -(|s 0| + |s 1|) := by
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := {z | |z 0| ≤ 1 ∧ |z 1| ≤ 1}
  have hZne : Z.Nonempty := ⟨0, by simp [Z]⟩
  let z₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![if 0 ≤ s 0 then (-1 : ℝ) else 1, if 0 ≤ s 1 then (-1 : ℝ) else 1]
  have hz₀_mem : z₀ ∈ Z := by
    refine ⟨?_, ?_⟩ <;> dsimp [z₀] <;> split_ifs <;> norm_num
  have hz₀_val : ⟪s, z₀⟫ = -(|s 0| + |s 1|) := by
    rw [inner_fin2]
    have h0 : s 0 * z₀ 0 = -|s 0| := by
      dsimp [z₀]; split_ifs with hs0
      · rw [abs_of_nonneg hs0]; ring
      · rw [abs_of_neg (not_le.mp hs0)]; ring
    have h1 : s 1 * z₀ 1 = -|s 1| := by
      dsimp [z₀]; split_ifs with hs1
      · rw [abs_of_nonneg hs1]; ring
      · rw [abs_of_neg (not_le.mp hs1)]; ring
    rw [h0, h1]; ring
  have hleast : IsLeast ((fun z ↦ ⟪s, z⟫) '' Z) (-(|s 0| + |s 1|)) := by
    refine ⟨⟨z₀, hz₀_mem, hz₀_val⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [inner_fin2]
    rcases abs_le.mp hz.1 with ⟨hz0_lo, hz0_hi⟩
    rcases abs_le.mp hz.2 with ⟨hz1_lo, hz1_hi⟩
    have h0 : -|s 0| ≤ s 0 * z 0 := by
      rcases le_total 0 (s 0) with hs0 | hs0
      · rw [abs_of_nonneg hs0]; nlinarith
      · rw [abs_of_nonpos hs0]; nlinarith
    have h1 : -|s 1| ≤ s 1 * z 1 := by
      rcases le_total 0 (s 1) with hs1 | hs1
      · rw [abs_of_nonneg hs1]; nlinarith
      · rw [abs_of_nonpos hs1]; nlinarith
    linarith
  exact hleast.csInf_eq

/-- Counterexample showing that at non-unique points, `pgbGrad` and `pgcGrad` need not lie in the
Clarke subdifferential of `s ↦ pgbLoss Z h s y` or `s ↦ pgcLoss Z h s y`: on the compact convex
polyhedron `Z = [-1, 1]^2 ⊆ ℝ^2` with `y = (1, 0)`, `t = 0`, any `h > 0`, and a canonical
fixed-order vertex tie-breaking policy `π` (`IsVertexTieBreakPolicy Z π`), both surrogate losses
are independent of the second coordinate `s 1`, forcing every element of their Clarke
subdifferentials at `t = 0` to have zero second component, whereas
`pgbGrad π h 0 y = (-2 / h, 2 / h)` and `pgcGrad π h 0 y = (-1 / h, 1 / h)`. -/
theorem errata_sl_properties_clarke_counterexample :
    ∀ h : ℝ, 0 < h →
      ∃ (Z : Set (EuclideanSpace ℝ (Fin 2)))
        (π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (t y : EuclideanSpace ℝ (Fin 2)),
        HasBoundedFeasibleSet Z (√2) ∧
          TauCeti.IsConvexPolyhedron Z ∧
          IsPlugInPolicy Z π ∧
          IsVertexTieBreakPolicy Z π ∧
          Measurable π ∧
          ‖y‖ ≤ 1 ∧
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (pgbGrad π h t y) ∉
            VariationalAnalysis.clarkeSubdiff (fun s ↦ pgbLoss Z h s y) t ∧
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (pgcGrad π h t y) ∉
            VariationalAnalysis.clarkeSubdiff (fun s ↦ pgcLoss Z h s y) t := by
  intro h hh
  let Z : Set (EuclideanSpace ℝ (Fin 2)) := {z | |z 0| ≤ 1 ∧ |z 1| ≤ 1}
  let π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := polyhedralPolicy box2Verts
  let t : EuclideanSpace ℝ (Fin 2) := 0
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hZ_closed : IsClosed Z := by
    have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 0|) :=
      continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 1|) :=
      continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
    exact (isClosed_le h0 continuous_const).inter (isClosed_le h1 continuous_const)
  have hZ_sub : Z ⊆ Metric.closedBall 0 (√2) := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : z 0 ^ 2 ≤ 1 := by
        have := sq_le_sq₀ (abs_nonneg (z 0)) zero_le_one |>.mpr hz.1
        simpa [sq_abs] using this
      have h1 : z 1 ^ 2 ≤ 1 := by
        have := sq_le_sq₀ (abs_nonneg (z 1)) zero_le_one |>.mpr hz.2
        simpa [sq_abs] using this
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  have hZ_bdd : HasBoundedFeasibleSet Z (√2) := by
    refine ⟨⟨0, by simp [Z]⟩, (isCompact_closedBall 0 (√2)).of_isClosed_subset hZ_closed hZ_sub,
      by positivity, fun z hz ↦ ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hZ_sub hz
  have hZ_poly : TauCeti.IsConvexPolyhedron Z := by
    rw [TauCeti.isConvexPolyhedron_iff]
    let c0 := (innerSL ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).toContinuousAffineMap
    let c1 := (innerSL ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).toContinuousAffineMap
    have hc0 : ∀ x, c0 x = x 0 := fun x ↦ by
      simp [c0, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    have hc1 : ∀ x, c1 x = x 1 := fun x ↦ by
      simp [c1, innerSL_apply_apply, EuclideanSpace.inner_single_left]
    let g0 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ := c0 - ContinuousAffineMap.const ℝ _ 1
    let g1 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ := -c0 - ContinuousAffineMap.const ℝ _ 1
    let g2 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ := c1 - ContinuousAffineMap.const ℝ _ 1
    let g3 : EuclideanSpace ℝ (Fin 2) →ᴬ[ℝ] ℝ := -c1 - ContinuousAffineMap.const ℝ _ 1
    refine ⟨4, ![g0, g1, g2, g3], Set.ext fun x ↦ ?_⟩
    change (|x 0| ≤ 1 ∧ |x 1| ≤ 1) ↔ ∀ i : Fin 4, (![g0, g1, g2, g3] i) x ≤ 0
    rw [abs_le, abs_le]
    constructor
    · rintro ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩ i
      fin_cases i <;> simp [g0, g1, g2, g3, hc0, hc1] <;> linarith
    · intro hi
      have h0 := hi 0; have h1 := hi 1; have h2 := hi 2; have h3 := hi 3
      simp [g0, g1, g2, g3, hc0, hc1] at h0 h1 h2 h3
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hvt : IsVertexTieBreakPolicy Z π :=
    (isVertexTieBreakPolicy_def Z π).mpr
      ⟨4, inferInstance, box2Verts, box2Verts_injective, box2_extremePoints.symm, rfl⟩
  have hπ_plug : IsPlugInPolicy Z π := hvt.isPlugInPolicy hZ_bdd.1 hZ_bdd.2.1
  have hπ_meas : Measurable π := hvt.measurable
  have hy_norm : ‖y‖ ≤ 1 := by
    have hsq : ‖y‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [y]
    exact Real.le_sqrt_of_sq_le (by linarith) |>.trans_eq Real.sqrt_one
  have hπ0 : π t = box2Verts 0 := by
    have hidx : polyhedralBestIdx box2Verts t = 0 :=
      Fin.le_zero_iff.mp (polyhedralBestIdx_le box2Verts t fun m ↦ by simp [t])
    rw [show π = polyhedralPolicy box2Verts from rfl, polyhedralPolicy_def, hidx]
  have hπ_sub : π (t - h • y) = box2Verts 1 := by
    have hidx : polyhedralBestIdx box2Verts (t - h • y) = 1 := by
      rw [polyhedralBestIdx_eq_iff]
      refine ⟨fun m ↦ ?_, fun j hj ↦ ?_⟩
      · rw [inner_fin2, inner_fin2]
        fin_cases m <;> simp [t, y, box2Verts] <;> linarith
      · obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
        rw [inner_fin2, inner_fin2]
        simp [t, y, box2Verts]; linarith
    rw [show π = polyhedralPolicy box2Verts from rfl, polyhedralPolicy_def, hidx]
  have hπ_add : π (t + h • y) = box2Verts 0 := by
    have hidx : polyhedralBestIdx box2Verts (t + h • y) = 0 :=
      Fin.le_zero_iff.mp (polyhedralBestIdx_le box2Verts (t + h • y) fun m ↦ by
        rw [inner_fin2, inner_fin2]
        fin_cases m <;> simp [t, y, box2Verts] <;> linarith)
    rw [show π = polyhedralPolicy box2Verts from rfl, polyhedralPolicy_def, hidx]
  have hpgb_dir : VariationalAnalysis.clarkeDirDeriv (fun s ↦ pgbLoss Z h s y) t e₂ = 0 := by
    rw [VariationalAnalysis.clarkeDirDeriv_def]
    have hzero : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (((pgbLoss Z h (p.1 + p.2 • e₂) y - pgbLoss Z h p.1 y) / p.2 : ℝ) : EReal)) =
        fun _ ↦ (0 : EReal) := by
      ext p
      have heq0 : ∀ s : EuclideanSpace ℝ (Fin 2), pgbLoss Z h s y = (|s 0 - h| - |s 0|) / h :=
        fun s ↦ by
          rw [pgbLoss_apply, valueObj_box2, valueObj_box2]
          change (-(|s 0| + |s 1|) - -(|s 0 - h * y 0| + |s 1 - h * y 1|)) / h = _
          simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
          ring
      rw [heq0 (p.1 + p.2 • e₂), heq0 p.1]
      have hc0 : (p.1 + p.2 • e₂) 0 = p.1 0 := by simp [e₂]
      rw [hc0, sub_self, zero_div]
      rfl
    rw [hzero]
    simp
  have hpgc_dir : VariationalAnalysis.clarkeDirDeriv (fun s ↦ pgcLoss Z h s y) t e₂ = 0 := by
    rw [VariationalAnalysis.clarkeDirDeriv_def]
    have hzero : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        (((pgcLoss Z h (p.1 + p.2 • e₂) y - pgcLoss Z h p.1 y) / p.2 : ℝ) : EReal)) =
        fun _ ↦ (0 : EReal) := by
      ext p
      have heq0 : ∀ s : EuclideanSpace ℝ (Fin 2),
          pgcLoss Z h s y = (|s 0 - h| - |s 0 + h|) / (2 * h) := fun s ↦ by
        rw [pgcLoss_apply, valueObj_box2, valueObj_box2]
        change (-(|s 0 + h * y 0| + |s 1 + h * y 1|) -
          -(|s 0 - h * y 0| + |s 1 - h * y 1|)) / (2 * h) = _
        simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
          sub_zero]
        ring
      rw [heq0 (p.1 + p.2 • e₂), heq0 p.1]
      have hc0 : (p.1 + p.2 • e₂) 0 = p.1 0 := by simp [e₂]
      rw [hc0, sub_self, zero_div]
      rfl
    rw [hzero]
    simp
  refine ⟨Z, π, t, y, hZ_bdd, hZ_poly, hπ_plug, hvt, hπ_meas, hy_norm, ?_, ?_⟩
  · intro hmem
    have hle := hmem e₂
    rw [hpgb_dir, InnerProductSpace.toDual_apply_apply] at hle
    have hval : ⟪pgbGrad π h t y, e₂⟫ = 2 / h := by
      rw [pgbGrad_def, hπ0, hπ_sub, inner_fin2]
      simp [box2Verts, e₂]
      ring
    rw [hval] at hle
    have hpos : (0 : ℝ) < 2 / h := by positivity
    exact not_le_of_gt (EReal.coe_pos.mpr hpos) hle
  · intro hmem
    have hle := hmem e₂
    rw [hpgc_dir, InnerProductSpace.toDual_apply_apply] at hle
    have hval : ⟪pgcGrad π h t y, e₂⟫ = 1 / h := by
      rw [pgcGrad_def, hπ_add, hπ_sub, inner_fin2]
      simp [box2Verts, e₂]
      ring
    rw [hval] at hle
    have hpos : (0 : ℝ) < 1 / h := by positivity
    exact not_le_of_gt (EReal.coe_pos.mpr hpos) hle

end CounterexampleClarkeSubdiff

end Papers.arxiv_2402_03256

end
