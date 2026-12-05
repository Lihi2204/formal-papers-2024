module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Cebra, Alexander Strang, "The
   Almost Sure Evolution of Hierarchy Among Similar Competitors", arXiv:2402.06005 (v1),
   https://arxiv.org/abs/2402.06005. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06005.Expectation.Theorem1
public import Papers.arxiv_2402_06005.GraphReduction.TriangleReduction

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorems 2 and 3: Almost Sure Transitivity in Concentration Limits

This module formalizes Theorems 2 and 3 and the repaired Supplementary Corollary 3.1 from
Section 1.2 and Supplementary Section C of Cebra and Strang (`arXiv:2402.06005v1`,
`main.tex:267-300, 1114-1337`):

- `theorem2_almost_sure_transitivity` and `theorem2_almost_sure_transitivity_strict`: Theorem 2
  (`main.tex:267-279, 1114-1138`), explicitly supplying `HasQuadraticCovBound π` so Supplementary
  Corollary 1.1 applies.
- `volume_slice_cylinder_le`: Lebesgue measure bound for the thin hyperplane slab inside a ball
  (`main.tex:1222-1305`), constructed via orthonormal basis extension (`b 0 = ‖g‖⁻¹ • g`).
- `theorem3_almost_sure_transitivity` and `theorem3_almost_sure_transitivity_strict`: Theorem 3
  (`main.tex:294-300, 1156-1329`), repairing the `main.tex:1274, 1278, 1308` nestedness-direction
  and fixed-`κ'` supremum gaps via a lacunary sequence `κ_{k+1} ≤ κ_k / 2` and a single nested
  union `S(κ')` satisfying `Vol(S(κ')) = O_<(κ'^T)`.
- `supp_corollary3_1_of_ae_grad_nonzero`: sharp repaired version of Supplementary Corollary 3.1
  (`main.tex:1333-1337`) assuming `∀ᵐ z ∂volume, g z ≠ 0`.
-/

public section

namespace Papers.arxiv_2402_06005

open Filter MeasureTheory SimpleGraph Topology
open scoped BigOperators InnerProductSpace ENNReal

section Helpers

private lemma measurable_norm_sq_cyclic_finThree {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → Ω → ℝ} (hf : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f)) :
    Measurable fun Y : Fin 3 → Ω ↦ ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 := by
  rw [show (fun Y : Fin 3 → Ω ↦ ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
      (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2) =
      fun Y ↦ 2 / 3 * (f (Y 0) (Y 1) + f (Y 1) (Y 2) + f (Y 2) (Y 0)) ^ 2 from
    funext fun Y ↦ norm_sq_edgeFlowCyclic_competitiveEdgeFlow_finThree Y hf]
  have hm : ∀ i j : Fin 3, Measurable fun Y : Fin 3 → Ω ↦ f (Y i) (Y j) := fun i j ↦
    hf_meas.comp (Measurable.prodMk (measurable_pi_apply i) (measurable_pi_apply j))
  exact ((((hm 0 1).add (hm 1 2)).add (hm 2 0)).pow_const 2).const_mul (2 / 3)

private lemma tendsto_toReal_one_of_compl_tendsto_zero {α : Type*} [MeasurableSpace α]
    {μ : ℝ → Measure α} (hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (μ κ))
    {S : ℝ → Set α} (hS : ∀ κ, 0 < κ → MeasurableSet (S κ))
    (hc : Tendsto (fun κ ↦ (μ κ (S κ)ᶜ).toReal) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun κ ↦ (μ κ (S κ)).toReal) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun κ ↦ 1 - (μ κ (S κ)ᶜ).toReal) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hc
  refine h1.congr' (eventually_mem_nhdsWithin.mono fun κ (hκ : 0 < κ) ↦ ?_)
  have := hprob κ hκ
  rw [measure_compl (hS κ hκ) (measure_ne_top _ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  ring

private lemma tendsto_rpow_pos_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun κ : ℝ ↦ κ ^ p) (𝓝[>] 0) (𝓝 0) := by
  simpa [Real.zero_rpow hp.ne'] using
    ((Real.continuous_rpow_const hp.le).tendsto 0).mono_left nhdsWithin_le_nhds

end Helpers

section Theorem2

/-- **Theorem 2** (`main.tex:267-279, 1114-1138`): under the smoothness, tail-concentration, and
covariance-scaling hypotheses of Theorem 1 (`HasTailConcentration` and `HasQuadraticCovBound`),
if there exists `α(κ) = O_>(κ^4)` with `Pr{f(Y, W)^2 > 3 α(κ)} → 1`, then
`Pr{G(X, f, E) transitive} → 1` as `κ → 0+`. (Note: the paper also states `g ≠ 0`, which is not
needed for the Markov + union-bound step itself and is only used in Theorem 3 to construct `α`.) -/
theorem theorem2_almost_sure_transitivity {T : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B)
    {z g : EuclideanSpace ℝ (Fin T)} {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ}
    (hf_quad : IsQuadraticallyApproximableAt f z g Hxx Hxy)
    {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))}
    (hconc : HasTailConcentration π z) (hcov : HasQuadraticCovBound π)
    {α : ℝ → ℝ} (hα : DecaysSlowerThan α (fun κ ↦ κ ^ (4 : ℕ)))
    (hpair : Tendsto (fun κ ↦ ((π κ).prod (π κ) {p | 3 * α κ < f p.1 p.2 ^ 2}).toReal)
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun κ ↦ (Measure.pi (fun _ : V ↦ π κ) {X | IsTransitiveNetwork G X f}).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  classical
  have hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ) := by
    rw [hasTailConcentration_def] at hconc; exact hconc.1
  have hFc : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | ‖(⊤ : SimpleGraph (Fin 3)).edgeFlowCyclic
        (competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f)‖ ^ 2 < α κ}).toReal)
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_toReal_one_of_compl_tendsto_zero
      (fun κ hκ ↦ by have := hprob κ hκ; infer_instance)
      (fun κ _ ↦ measurableSet_lt (measurable_norm_sq_cyclic_finThree hf_skew hf_meas)
        measurable_const) ?_
    have hsup := supp_corollary1_1 hf_skew hf_meas hB hf_quad hconc hcov hα
    refine hsup.congr' (eventually_mem_nhdsWithin.mono fun κ _ ↦ ?_)
    congr 1; congr 1; ext Y; simp [not_lt]
  have hF : Tendsto (fun κ ↦ (Measure.pi (fun _ : Fin 3 ↦ π κ)
      {Y | 3 * α κ < ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2}).toReal)
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpair tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
      have := hprob κ hκ
      have hmp := measurePreserving_pair_of_ne (V := Fin 3) (π κ) (by decide : (0 : Fin 3) ≠ 1)
      have hsub : (fun Y : Fin 3 → EuclideanSpace ℝ (Fin T) ↦ (Y 0, Y 1)) ⁻¹'
            {p | 3 * α κ < f p.1 p.2 ^ 2} ⊆
          {Y | 3 * α κ < ‖competitiveEdgeFlow (⊤ : SimpleGraph (Fin 3)) Y f‖ ^ 2} := by
        intro Y hY
        simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hY ⊢
        rw [norm_sq_competitiveEdgeFlow_finThree Y hf_skew]
        have hsq1 : 0 ≤ f (Y 1) (Y 2) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ f (Y 2) (Y 0) ^ 2 := sq_nonneg _
        have hsq0 : 0 ≤ f (Y 0) (Y 1) ^ 2 := sq_nonneg _
        linarith
      have hmeas_pair : MeasurableSet {p : EuclideanSpace ℝ (Fin T) ×
          EuclideanSpace ℝ (Fin T) | 3 * α κ < f p.1 p.2 ^ 2} :=
        measurableSet_lt measurable_const (hf_meas.pow_const 2)
      rw [← hmp.measure_preimage hmeas_pair.nullMeasurableSet]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    · filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
      have := hprob κ hκ
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])
  exact supp_lemma4_prob_transitive_of_separator G π hprob hf_skew hf_meas α hFc hF

/-- Strict-tie variant of Theorem 2 (`main.tex:267-279, 1114-1138`). -/
theorem theorem2_almost_sure_transitivity_strict {T : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B)
    {z g : EuclideanSpace ℝ (Fin T)} {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ}
    (hf_quad : IsQuadraticallyApproximableAt f z g Hxx Hxy)
    {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))}
    (hconc : HasTailConcentration π z) (hcov : HasQuadraticCovBound π)
    {α : ℝ → ℝ} (hα : DecaysSlowerThan α (fun κ ↦ κ ^ (4 : ℕ)))
    (hpair : Tendsto (fun κ ↦ ((π κ).prod (π κ) {p | 3 * α κ < f p.1 p.2 ^ 2}).toReal)
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun κ ↦ (Measure.pi (fun _ : V ↦ π κ)
      {X | IsStrictTransitiveNetwork G X f}).toReal) (𝓝[>] 0) (𝓝 1) := by
  have hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ) := by
    rw [hasTailConcentration_def] at hconc; exact hconc.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (theorem2_almost_sure_transitivity G hf_skew hf_meas hB hf_quad hconc hcov hα hpair)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
    have := hprob κ hκ
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun _ h ↦ h.isStrictTransitiveNetwork)
  · filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
    have := hprob κ hκ
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])

end Theorem2

section CylinderVolume

private lemma orthonormal_singleton_zero {T : ℕ} [NeZero T]
    (u : EuclideanSpace ℝ (Fin T)) (hu : ‖u‖ = 1) :
    Orthonormal ℝ (({(0 : Fin T)} : Set (Fin T)).domRestrict
      (fun i : Fin T ↦ if i = 0 then u else 0)) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hi : (i : Fin T) = 0 := Set.mem_singleton_iff.mp i.2
    simp [hi, hu]
  · exfalso
    have hi : (i : Fin T) = 0 := Set.mem_singleton_iff.mp i.2
    have hj : (j : Fin T) = 0 := Set.mem_singleton_iff.mp j.2
    exact hij (Subtype.ext (hi.trans hj.symm))

private lemma slice_coord_bounds {T : ℕ} [NeZero T]
    {g : EuclideanSpace ℝ (Fin T)} (hg_pos : 0 < ‖g‖)
    (b : OrthonormalBasis (Fin T) ℝ (EuclideanSpace ℝ (Fin T)))
    (hb0 : b 0 = ‖g‖⁻¹ • g) (z x y : EuclideanSpace ℝ (Fin T))
    {R w : ℝ} (hyR : ‖y - z‖ ≤ R) (hyw : |⟪g, x - y⟫_ℝ| ≤ w) :
    ∀ i : Fin T,
      (if i = 0 then ⟪‖g‖⁻¹ • g, x - z⟫_ℝ - w / ‖g‖ else -R) ≤ b.repr (y - z) i ∧
      b.repr (y - z) i ≤ (if i = 0 then ⟪‖g‖⁻¹ • g, x - z⟫_ℝ + w / ‖g‖ else R) := by
  intro i
  by_cases hi0 : i = 0
  · subst hi0
    have hdiff : ⟪‖g‖⁻¹ • g, x - z⟫_ℝ - b.repr (y - z) 0 = ‖g‖⁻¹ * ⟪g, x - y⟫_ℝ := by
      rw [b.repr_apply_apply, hb0, ← inner_sub_right, sub_sub_sub_cancel_right,
        real_inner_smul_left]
    have habs : |⟪‖g‖⁻¹ • g, x - z⟫_ℝ - b.repr (y - z) 0| ≤ w / ‖g‖ := by
      rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hg_pos)]
      exact (mul_le_mul_of_nonneg_left hyw (inv_nonneg.mpr hg_pos.le)).trans_eq
        (inv_mul_eq_div _ _)
    simp only [↓reduceIte]
    exact ⟨by linarith [(abs_le.mp habs).2], by linarith [(abs_le.mp habs).1]⟩
  · have hbi : |b.repr (y - z) i| ≤ R := by
      rw [b.repr_apply_apply]
      calc |⟪b i, y - z⟫_ℝ|
          ≤ ‖b i‖ * ‖y - z‖ := abs_real_inner_le_norm _ _
        _ = 1 * ‖y - z‖ := by rw [b.orthonormal.norm_eq_one i]
        _ ≤ R := by linarith
    split_ifs
    exact abs_le.mp hbi

private lemma volume_Icc_slice_cylinder {T : ℕ} [NeZero T]
    (lo hi : Fin T → ℝ) (a b : ℝ) (h0 : hi 0 - lo 0 = a)
    (hrest : ∀ i ≠ (0 : Fin T), hi i - lo i = b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume (Set.Icc lo hi) = ENNReal.ofReal (a * b ^ (T - 1)) := by
  rw [Real.volume_Icc_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin T))]
  have hrest' : ∀ i ∈ Finset.univ.erase (0 : Fin T),
      ENNReal.ofReal (hi i - lo i) = ENNReal.ofReal b := fun i hi_mem ↦
    congrArg ENNReal.ofReal (hrest i (Finset.mem_erase.mp hi_mem).1)
  rw [h0, Finset.prod_congr rfl hrest', Finset.prod_const, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_fin, ← ENNReal.ofReal_pow hb,
    ← ENNReal.ofReal_mul ha]

private lemma exists_orthonormalBasis_zero {T : ℕ} [NeZero T]
    (u : EuclideanSpace ℝ (Fin T)) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin T) ℝ (EuclideanSpace ℝ (Fin T)), b 0 = u := by
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin T)) = Fintype.card (Fin T) := by
    rw [finrank_euclideanSpace_fin (𝕜 := ℝ) (n := T), Fintype.card_fin]
  obtain ⟨b, hb0⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    hcard (orthonormal_singleton_zero u hu)
  exact ⟨b, by simpa using hb0 (⟨(0 : Fin T), Set.mem_singleton 0⟩ : ({(0 : Fin T)} : Set (Fin T)))⟩

private lemma measurePreserving_orthonormal_sub {T : ℕ}
    (b : OrthonormalBasis (Fin T) ℝ (EuclideanSpace ℝ (Fin T)))
    (z : EuclideanSpace ℝ (Fin T)) :
    MeasurePreserving (fun y : EuclideanSpace ℝ (Fin T) ↦ (b.repr (y - z)).ofLp)
      volume volume := by
  have hmp_sub : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin T) ↦ y - z) volume volume := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right
      (volume : Measure (EuclideanSpace ℝ (Fin T))) (-z)
  exact (PiLp.volume_preserving_ofLp (ι := Fin T)).comp
    ((b.measurePreserving_repr).comp hmp_sub)

/-- Volume bound for a slab-intersected ball in `EuclideanSpace ℝ (Fin T)`
(`main.tex:1222-1305`): `{y | ‖y - z‖ ≤ R ∧ |⟪g, x - y⟫| ≤ w}` is measurable and has Lebesgue
volume at most `(2 * w / ‖g‖) * (2 * R) ^ (T - 1)`. -/
theorem volume_slice_cylinder_le {T : ℕ} (hT : 1 ≤ T)
    {g : EuclideanSpace ℝ (Fin T)} (hg : g ≠ 0)
    (z x : EuclideanSpace ℝ (Fin T)) {R w : ℝ} (hR : 0 ≤ R) (hw : 0 ≤ w) :
    MeasurableSet {y : EuclideanSpace ℝ (Fin T) | ‖y - z‖ ≤ R ∧ |⟪g, x - y⟫_ℝ| ≤ w} ∧
      volume {y : EuclideanSpace ℝ (Fin T) | ‖y - z‖ ≤ R ∧ |⟪g, x - y⟫_ℝ| ≤ w} ≤
        ENNReal.ofReal ((2 * w / ‖g‖) * (2 * R) ^ (T - 1)) := by
  have : NeZero T := ⟨by omega⟩
  have hmeasA : MeasurableSet
      {y : EuclideanSpace ℝ (Fin T) | ‖y - z‖ ≤ R ∧ |⟪g, x - y⟫_ℝ| ≤ w} := by
    have h1 : IsClosed {y : EuclideanSpace ℝ (Fin T) | ‖y - z‖ ≤ R} :=
      isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    have h2 : IsClosed {y : EuclideanSpace ℝ (Fin T) | |⟪g, x - y⟫_ℝ| ≤ w} :=
      isClosed_le (continuous_abs.comp (continuous_const.inner
        (continuous_const.sub continuous_id))) continuous_const
    exact h1.measurableSet.inter h2.measurableSet
  refine ⟨hmeasA, ?_⟩
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  let u : EuclideanSpace ℝ (Fin T) := ‖g‖⁻¹ • g
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hg_pos.ne']
  obtain ⟨b, hb0'⟩ := exists_orthonormalBasis_zero u hu
  let φ : EuclideanSpace ℝ (Fin T) → (Fin T → ℝ) := fun y ↦ (b.repr (y - z)).ofLp
  have hmp_φ : MeasurePreserving φ volume volume := measurePreserving_orthonormal_sub b z
  let c : ℝ := ⟪u, x - z⟫_ℝ
  let δ : ℝ := w / ‖g‖
  let lo : Fin T → ℝ := fun i ↦ if i = 0 then c - δ else -R
  let hi : Fin T → ℝ := fun i ↦ if i = 0 then c + δ else R
  have hsub : {y : EuclideanSpace ℝ (Fin T) | ‖y - z‖ ≤ R ∧ |⟪g, x - y⟫_ℝ| ≤ w} ⊆
      φ ⁻¹' Set.Icc lo hi := fun y ⟨hyR, hyw⟩ ↦
    Set.mem_preimage.mpr (Set.mem_Icc.mpr
      ⟨fun i ↦ (slice_coord_bounds hg_pos b hb0' z x y hyR hyw i).1,
       fun i ↦ (slice_coord_bounds hg_pos b hb0' z x y hyR hyw i).2⟩)
  have h0 : hi 0 - lo 0 = 2 * w / ‖g‖ := by simp only [hi, lo, δ, ↓reduceIte]; ring
  have hrest : ∀ i ≠ (0 : Fin T), hi i - lo i = 2 * R := fun i hi0 ↦ by
    dsimp only [hi, lo]
    split_ifs
    · exact False.elim (hi0 ‹_›)
    · ring
  have hvol_eq := volume_Icc_slice_cylinder lo hi (2 * w / ‖g‖) (2 * R) h0 hrest
    (div_nonneg (mul_nonneg zero_le_two hw) hg_pos.le) (mul_nonneg zero_le_two hR)
  exact (measure_mono hsub).trans ((hmp_φ.measure_preimage
    measurableSet_Icc.nullMeasurableSet).le.trans_eq hvol_eq)

end CylinderVolume

section Theorem3

private lemma exists_nat_pos_subsingleton_absurd {T : ℕ} {g : EuclideanSpace ℝ (Fin T)}
    (hg_ne : g ≠ 0) : 1 ≤ T := by
  by_contra h
  have h0 : T = 0 := by omega
  subst h0
  exact hg_ne (Subsingleton.elim g 0)

private lemma decaysSlowerThan_pow3_pow4 :
    DecaysSlowerThan (fun κ : ℝ ↦ κ ^ (3 : ℕ)) (fun κ : ℝ ↦ κ ^ (4 : ℕ)) := by
  have hp3 := decaysAtLeastAs_pow (by decide : (3 : ℕ) ≠ 0)
  have hp4 := decaysAtLeastAs_pow (by decide : (4 : ℕ) ≠ 0)
  rw [decaysAtLeastAs_def] at hp3 hp4
  rw [decaysSlowerThan_def, decaysFasterThan_def]
  refine ⟨hp3.1, hp3.2.1, hp3.1, hp3.2.1, ?_⟩
  refine ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
  rw [id_eq, abs_of_pos (pow_pos hκ 4)]
  field_simp [hκ.ne']

private lemma decaysSlowerThan_rpow_id {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    DecaysSlowerThan (fun κ : ℝ ↦ κ ^ a) id := by
  rw [decaysSlowerThan_def, decaysFasterThan_def]
  have hpos : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ ^ a :=
    eventually_mem_nhdsWithin.mono fun _ hκ ↦ Real.rpow_pos_of_pos hκ a
  refine ⟨tendsto_rpow_pos_zero ha0, hpos, tendsto_rpow_pos_zero ha0, hpos, ?_⟩
  refine (tendsto_rpow_pos_zero (sub_pos.mpr ha1)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
  dsimp only [id]
  rw [abs_of_pos hκ, eq_div_iff (Real.rpow_pos_of_pos hκ a).ne', ← Real.rpow_add hκ]
  simp

private lemma exists_lacunary_seq {p : ℝ → ℝ} {δ κ_max : ℝ} (hmax : 0 < κ_max)
    (hnot : ∀ r > 0, ∃ κ, 0 < κ ∧ κ < r ∧ δ ≤ p κ) :
    ∃ κ : ℕ → ℝ, (∀ k, 0 < κ k) ∧ (∀ k, κ k ≤ κ_max) ∧
      (∀ k, κ (k + 1) ≤ κ k / 2) ∧ (∀ k, δ ≤ p (κ k)) := by
  choose f hf using hnot
  let step : {r : ℝ // 0 < r} → {r : ℝ // 0 < r} := fun r ↦
    ⟨f (r.1 / 2) (half_pos r.2), (hf (r.1 / 2) (half_pos r.2)).1⟩
  let seq : ℕ → {r : ℝ // 0 < r} := Nat.rec
    ⟨f (min κ_max 1) (lt_min hmax zero_lt_one),
      (hf (min κ_max 1) (lt_min hmax zero_lt_one)).1⟩
    (fun _ prev ↦ step prev)
  let κ : ℕ → ℝ := fun k ↦ (seq k).1
  have hκ_pos : ∀ k, 0 < κ k := fun k ↦ (seq k).2
  have hκ_step : ∀ k, κ (k + 1) < κ k / 2 := fun k ↦
    (hf ((seq k).1 / 2) (half_pos (seq k).2)).2.1
  have hκ_le : ∀ k, κ k ≤ κ_max := by
    intro k; induction k with
    | zero => exact ((hf (min κ_max 1) (lt_min hmax zero_lt_one)).2.1.le).trans (min_le_left _ _)
    | succ k ih => exact (hκ_step k).le.trans (half_le_self (hκ_pos k).le |>.trans ih)
  have hκ_p : ∀ k, δ ≤ p (κ k) := by
    intro k; cases k with
    | zero => exact (hf (min κ_max 1) (lt_min hmax zero_lt_one)).2.2
    | succ k => exact (hf ((seq k).1 / 2) (half_pos (seq k).2)).2.2
  exact ⟨κ, hκ_pos, hκ_le, fun k ↦ (hκ_step k).le, hκ_p⟩

private lemma lacunary_geom_le {κ : ℕ → ℝ}
    (hstep : ∀ k, κ (k + 1) ≤ κ k / 2) (k₀ m : ℕ) :
    κ (m + k₀) ≤ (2⁻¹ : ℝ) ^ m * κ k₀ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : κ (m + 1 + k₀) = κ ((m + k₀) + 1) := by ring_nf
    rw [h1]
    calc κ ((m + k₀) + 1)
        ≤ κ (m + k₀) / 2 := hstep (m + k₀)
      _ = 2⁻¹ * κ (m + k₀) := by ring
      _ ≤ 2⁻¹ * ((2⁻¹ : ℝ) ^ m * κ k₀) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (2⁻¹ : ℝ) ^ (m + 1) * κ k₀ := by rw [pow_succ']; ring

private lemma lacunary_tendsto_zero {κ : ℕ → ℝ} (hpos : ∀ k, 0 < κ k)
    (hstep : ∀ k, κ (k + 1) ≤ κ k / 2) : Tendsto κ atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun k ↦ hpos k⟩
  have hgeom : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k * κ 0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2⁻¹ : ℝ) < 1)).mul tendsto_const_nhds
  refine squeeze_zero (fun k ↦ (hpos k).le) (fun k ↦ ?_) hgeom
  simpa using lacunary_geom_le hstep 0 k

private lemma pair_le_prod_slice_contradiction {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {E : Set (α × α)} (hE : MeasurableSet E)
    {A : α → Set α} (hsub : ∀ x, Prod.mk x ⁻¹' E ⊆ A x)
    {δ : ℝ} (hδ : 0 < δ) (hle : δ ≤ (μ.prod μ E).toReal) :
    ∃ x, δ / 2 ≤ (μ (A x)).toReal := by
  by_contra hall; push Not at hall
  have hpt : ∀ x, μ (Prod.mk x ⁻¹' E) ≤ ENNReal.ofReal (δ / 2) := fun x ↦ by
    refine (measure_mono (hsub x)).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hall x).le
  have hprod_le : μ.prod μ E ≤ ENNReal.ofReal (δ / 2) := by
    rw [Measure.prod_apply hE]
    calc ∫⁻ x, μ (Prod.mk x ⁻¹' E) ∂μ
        ≤ ∫⁻ _, ENNReal.ofReal (δ / 2) ∂μ := lintegral_mono hpt
      _ = ENNReal.ofReal (δ / 2) := by simp
  have hreal_le : (μ.prod μ E).toReal ≤ δ / 2 :=
    (ENNReal.toReal_mono (by simp) hprod_le).trans_eq (ENNReal.toReal_ofReal (half_pos hδ).le)
  linarith

/-- **Theorem 3 (Almost Sure Transitivity)** (`main.tex:294-300, 1156-1329`): if the hypotheses
of Theorem 1 (`HasTailConcentration`, `HasQuadraticCovBound`) hold, `g ≠ 0`, and `π` concentrates
to `z` at rate `O_=(κ)` (`ConcentratesAtRate π z id`), then `Pr{G(X, f, E) transitive} → 1`
as `κ → 0+`. -/
theorem theorem3_almost_sure_transitivity {T : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B)
    {z g : EuclideanSpace ℝ (Fin T)} {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ}
    (hf_quad : IsQuadraticallyApproximableAt f z g Hxx Hxy) (hg_ne : g ≠ 0)
    {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))}
    (hconc : HasTailConcentration π z) (hcov : HasQuadraticCovBound π)
    (hconc_rate : ConcentratesAtRate π z id) :
    Tendsto (fun κ ↦ (Measure.pi (fun _ : V ↦ π κ) {X | IsTransitiveNetwork G X f}).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  have hT : 1 ≤ T := exists_nat_pos_subsingleton_absurd hg_ne
  have hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ) := by
    rw [hasTailConcentration_def] at hconc; exact hconc.1
  let α : ℝ → ℝ := fun κ ↦ κ ^ (3 : ℕ)
  refine theorem2_almost_sure_transitivity G hf_skew hf_meas hB hf_quad hconc hcov
    decaysSlowerThan_pow3_pow4 ?_
  refine tendsto_toReal_one_of_compl_tendsto_zero
    (fun κ hκ ↦ by have := hprob κ hκ; infer_instance)
    (fun κ _ ↦ measurableSet_lt measurable_const (hf_meas.pow_const 2)) ?_
  have hcompl_eq : ∀ κ, {p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) |
      3 * α κ < f p.1 p.2 ^ 2}ᶜ = {p | f p.1 p.2 ^ 2 ≤ 3 * α κ} := fun κ ↦ by
    ext p; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  rw [show (fun κ ↦ ((π κ).prod (π κ) {p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) |
      3 * α κ < f p.1 p.2 ^ 2}ᶜ).toReal) =
      fun κ ↦ ((π κ).prod (π κ) {p | f p.1 p.2 ^ 2 ≤ 3 * α κ}).toReal from
    funext fun κ ↦ by rw [hcompl_eq κ]]
  obtain ⟨r₀, M', hr₀, hM', hlin⟩ := hf_quad.linear_error_bound
  let a : ℝ := 1 - 1 / (4 * ((T : ℝ) + 1))
  have ha0 : 0 < a := by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have : 4 * ((T : ℝ) + 1) ≥ 8 := by linarith
    dsimp only [a]; linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) this]
  have ha1 : a < 1 := by
    have hpos : 0 < 1 / (4 * ((T : ℝ) + 1)) := by positivity
    dsimp only [a]; linarith
  have ha34 : (3 : ℝ) / 2 ≤ 2 * a := by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have h8 : (8 : ℝ) ≤ 4 * ((T : ℝ) + 1) := by linarith
    have hinv : 1 / (4 * ((T : ℝ) + 1)) ≤ (1 / 8 : ℝ) := by
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) h8
    dsimp only [a]; linarith
  have hexp_ge : (T : ℝ) + 1 / 4 ≤ ((T : ℝ) - 1) * a + 3 / 2 := by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hTm1 : 0 ≤ (T : ℝ) - 1 := sub_nonneg.mpr hT1
    have hden : 0 < 4 * ((T : ℝ) + 1) := by positivity
    have hfrac : ((T : ℝ) - 1) / (4 * ((T : ℝ) + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hden (by norm_num)]; linarith
    calc (T : ℝ) + 1 / 4
        ≤ (T : ℝ) + 1 / 2 - ((T : ℝ) - 1) / (4 * ((T : ℝ) + 1)) := by linarith
      _ = ((T : ℝ) - 1) * (1 - 1 / (4 * ((T : ℝ) + 1))) + 3 / 2 := by ring
  let R : ℝ → ℝ := fun κ ↦ κ ^ a
  let w : ℝ → ℝ := fun κ ↦ Real.sqrt (3 * κ ^ 3) + 4 * M' * R κ ^ 2
  have hconc_rate' := hconc_rate
  rw [concentratesAtRate_def] at hconc_rate'
  have hR_tail : Tendsto (fun κ ↦ (π κ {x | R κ < ‖x - z‖}).toReal) (𝓝[>] 0) (𝓝 0) :=
    hconc_rate'.2.2.2.1 R (decaysSlowerThan_rpow_id ha0 ha1)
  let κ_max : ℝ := min 1 ((r₀ / 2) ^ a⁻¹)
  have hκ_max_pos : 0 < κ_max := lt_min zero_lt_one (Real.rpow_pos_of_pos (half_pos hr₀) _)
  have hκ_max_band : ∀ κ, 0 < κ → κ ≤ κ_max → κ ≤ 1 ∧ R κ < r₀ := fun κ hκ hle ↦ by
    refine ⟨hle.trans (min_le_left _ _), ?_⟩
    have hrpow : κ ^ a ≤ ((r₀ / 2) ^ a⁻¹) ^ a :=
      Real.rpow_le_rpow hκ.le (hle.trans (min_le_right _ _)) ha0.le
    rw [Real.rpow_inv_rpow (half_pos hr₀).le ha0.ne'] at hrpow
    exact hrpow.trans_lt (half_lt_self hr₀)
  let A : EuclideanSpace ℝ (Fin T) → ℝ → Set (EuclideanSpace ℝ (Fin T)) := fun x κ ↦
    {y | ‖y - z‖ ≤ R κ ∧ |⟪g, x - y⟫_ℝ| ≤ w κ}
  let E : ℝ → Set (EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T)) := fun κ ↦
    {p | ‖p.1 - z‖ ≤ R κ ∧ p.2 ∈ A p.1 κ}
  have hE_meas : ∀ κ, MeasurableSet (E κ) := fun κ ↦ by
    dsimp only [E, A]
    have h1 : MeasurableSet {p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) |
        ‖p.1 - z‖ ≤ R κ} :=
      isClosed_le (continuous_norm.comp (continuous_fst.sub continuous_const))
        continuous_const |>.measurableSet
    have h2 : MeasurableSet {p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) |
        ‖p.2 - z‖ ≤ R κ} :=
      isClosed_le (continuous_norm.comp (continuous_snd.sub continuous_const))
        continuous_const |>.measurableSet
    have h3 : MeasurableSet {p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) |
        |⟪g, p.1 - p.2⟫_ℝ| ≤ w κ} :=
      isClosed_le (continuous_abs.comp (continuous_const.inner
        (continuous_fst.sub continuous_snd))) continuous_const |>.measurableSet
    exact h1.inter (h2.inter h3)
  have hsub_pair : ∀ κ, 0 < κ → κ ≤ κ_max →
      {p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) | f p.1 p.2 ^ 2 ≤ 3 * α κ} ⊆
        {p | R κ < ‖p.1 - z‖} ∪ {p | R κ < ‖p.2 - z‖} ∪ E κ := fun κ hκ hle p hp ↦ by
    by_cases hp1 : R κ < ‖p.1 - z‖
    · exact Or.inl (Or.inl hp1)
    · by_cases hp2 : R κ < ‖p.2 - z‖
      · exact Or.inl (Or.inr hp2)
      · right
        have hp1' : ‖p.1 - z‖ ≤ R κ := not_lt.mp hp1
        have hp2' : ‖p.2 - z‖ ≤ R κ := not_lt.mp hp2
        have hRr0 := (hκ_max_band κ hκ hle).2
        have hb1 : p.1 ∈ Metric.ball z r₀ := Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)
        have hb2 : p.2 ∈ Metric.ball z r₀ := Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)
        have herr := hlin p.1 hb1 p.2 hb2
        rw [localLinearModel_def] at herr
        have hsum_sq : (‖p.1 - z‖ + ‖p.2 - z‖) ^ 2 ≤ (2 * R κ) ^ 2 :=
          pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith) 2
        have herr' : |f p.1 p.2 - ⟪g, p.1 - p.2⟫_ℝ| ≤ 4 * M' * R κ ^ 2 :=
          herr.trans ((mul_le_mul_of_nonneg_left hsum_sq hM').trans_eq (by ring))
        have hfabs : |f p.1 p.2| ≤ Real.sqrt (3 * α κ) :=
          (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt hp)
        have hinner_le : |⟪g, p.1 - p.2⟫_ℝ| ≤ w κ := by
          have htri : |⟪g, p.1 - p.2⟫_ℝ| ≤ |f p.1 p.2| + |f p.1 p.2 - ⟪g, p.1 - p.2⟫_ℝ| := by
            have hsub := abs_sub_abs_le_abs_sub (⟪g, p.1 - p.2⟫_ℝ) (f p.1 p.2)
            rw [abs_sub_comm] at hsub
            linarith
          exact htri.trans (add_le_add hfabs herr')
        exact ⟨hp1', hp2', hinner_le⟩
  have hE_zero : Tendsto (fun κ ↦ ((π κ).prod (π κ) (E κ)).toReal) (𝓝[>] 0) (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_nhds] at hnot
    push Not at hnot
    rcases hnot with ⟨δ, hδ, hfreq⟩
    have hnot' : ∀ r > 0, ∃ κ, 0 < κ ∧ κ < r ∧
        δ ≤ ((π κ).prod (π κ) (E κ)).toReal := fun r hr ↦ by
      obtain ⟨κ, hnot_lt, ⟨hκ_pos, hκ_lt⟩⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hr)).exists
      have hdist : dist (((π κ).prod (π κ)) (E κ)).toReal 0 =
          (((π κ).prod (π κ)) (E κ)).toReal := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
      rw [hdist] at hnot_lt
      exact ⟨κ, hκ_pos, hκ_lt, hnot_lt⟩
    obtain ⟨κseq, hκ_pos, hκ_le, hκ_step, hκ_p⟩ := exists_lacunary_seq hκ_max_pos hnot'
    have hx_ex : ∀ k, ∃ x : EuclideanSpace ℝ (Fin T),
        δ / 2 ≤ ((π (κseq k)) (A x (κseq k))).toReal := fun k ↦ by
      have := hprob (κseq k) (hκ_pos k)
      exact pair_le_prod_slice_contradiction (π (κseq k)) (hE_meas (κseq k))
        (fun x y hy ↦ by
          simp only [E, Set.mem_preimage, Set.mem_ofPred_eq] at hy
          exact hy.2) hδ (hκ_p k)
    choose xseq hxseq using hx_ex
    let S : ℝ → Set (EuclideanSpace ℝ (Fin T)) := fun t ↦
      ⋃ k : ℕ, if κseq k ≤ t then A (xseq k) (κseq k) else ∅
    have hS_meas : ∀ t, 0 < t → MeasurableSet (S t) := fun t _ ↦
      MeasurableSet.iUnion fun k ↦ by
        split_ifs
        · exact (volume_slice_cylinder_le hT hg_ne z (xseq k)
            (Real.rpow_pos_of_pos (hκ_pos k) a).le
            (by positivity)).1
        · exact MeasurableSet.empty
    have hS_mono : ∀ ⦃t' t : ℝ⦄, 0 < t' → t' ≤ t → S t' ⊆ S t := fun t' t _ hle y hy ↦ by
      rcases Set.mem_iUnion.mp hy with ⟨k, hk⟩
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      by_cases h1 : κseq k ≤ t'
      · simp only [h1, ↓reduceIte] at hk
        simp only [h1.trans hle, ↓reduceIte]
        exact hk
      · simp only [h1, ↓reduceIte, Set.mem_empty_iff_false] at hk
    let C₀ : ℝ := (2 * (Real.sqrt 3 + 4 * M') / ‖g‖) * (2 : ℝ) ^ (T - 1)
    have hC₀ : 0 ≤ C₀ := by positivity
    let p : ℝ := (T : ℝ) + 1 / 4
    have hp_pos : 0 < p := by positivity
    let r : ℝ := (2⁻¹ : ℝ) ^ p
    have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
    have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp_pos
    have hr_lt1 : ENNReal.ofReal r < 1 := ENNReal.ofReal_lt_one.mpr hr1
    let C₁ : ℝ := C₀ * (1 - r)⁻¹
    have hC₁ : 0 ≤ C₁ := mul_nonneg hC₀ (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))
    have hvol_k : ∀ k, volume (A (xseq k) (κseq k)) ≤ ENNReal.ofReal (C₀ * (κseq k) ^ p) := by
      intro k
      have hk_pos := hκ_pos k
      have hk1 : κseq k ≤ 1 := (hκ_max_band _ hk_pos (hκ_le k)).1
      have hw_le : w (κseq k) ≤ (Real.sqrt 3 + 4 * M') * (κseq k) ^ ((3 : ℝ) / 2) := by
        have hsqrt : Real.sqrt (3 * α (κseq k)) = Real.sqrt 3 * (κseq k) ^ ((3 : ℝ) / 2) := by
          have h3 : 3 * α (κseq k) = 3 * ((κseq k) ^ ((3 : ℝ) / 2)) ^ 2 := by
            dsimp only [α]
            rw [← Real.rpow_natCast ((κseq k) ^ ((3 : ℝ) / 2)) 2,
              ← Real.rpow_mul hk_pos.le, ← Real.rpow_natCast (κseq k) 3]
            norm_num
          rw [h3, Real.sqrt_mul (by norm_num), Real.sqrt_sq (Real.rpow_nonneg hk_pos.le _)]
        have h2a : R (κseq k) ^ 2 ≤ (κseq k) ^ ((3 : ℝ) / 2) := by
          have hr2 : R (κseq k) ^ 2 = (κseq k) ^ (2 * a) := by
            dsimp only [R]
            rw [← Real.rpow_natCast (κseq k ^ a) 2, ← Real.rpow_mul hk_pos.le]; ring_nf
          rw [hr2]
          exact Real.rpow_le_rpow_of_exponent_ge hk_pos hk1 ha34
        dsimp only [w]; rw [hsqrt]
        nlinarith [mul_le_mul_of_nonneg_left h2a (by positivity : (0 : ℝ) ≤ 4 * M')]
      have hcyl : volume (A (xseq k) (κseq k)) ≤
          ENNReal.ofReal ((2 * w (κseq k) / ‖g‖) * (2 * R (κseq k)) ^ (T - 1)) :=
        (volume_slice_cylinder_le hT hg_ne z (xseq k)
          (Real.rpow_pos_of_pos hk_pos a).le (by positivity)).2
      have hpow_le : (2 * w (κseq k) / ‖g‖) * (2 * R (κseq k)) ^ (T - 1) ≤ C₀ * (κseq k) ^ p := by
        have hR_pow : R (κseq k) ^ (T - 1) = (κseq k) ^ (((T : ℝ) - 1) * a) := by
          dsimp only [R]
          rw [← Real.rpow_natCast (κseq k ^ a) (T - 1), ← Real.rpow_mul hk_pos.le,
            Nat.cast_sub hT]
          simp [mul_comm]
        have hmul_pow : (κseq k) ^ ((3 : ℝ) / 2) * (κseq k) ^ (((T : ℝ) - 1) * a) ≤
            (κseq k) ^ p := by
          rw [← Real.rpow_add hk_pos, add_comm]
          exact Real.rpow_le_rpow_of_exponent_ge hk_pos hk1 hexp_ge
        calc (2 * w (κseq k) / ‖g‖) * (2 * R (κseq k)) ^ (T - 1)
            ≤ (2 * ((Real.sqrt 3 + 4 * M') * (κseq k) ^ ((3 : ℝ) / 2)) / ‖g‖) *
                ((2 : ℝ) ^ (T - 1) * R (κseq k) ^ (T - 1)) := by
              rw [mul_pow]; gcongr
          _ = C₀ * ((κseq k) ^ ((3 : ℝ) / 2) * (κseq k) ^ (((T : ℝ) - 1) * a)) := by
              rw [hR_pow]; dsimp only [C₀]; ring
          _ ≤ C₀ * (κseq k) ^ p := mul_le_mul_of_nonneg_left hmul_pow hC₀
      exact hcyl.trans (ENNReal.ofReal_le_ofReal hpow_le)
    have hvol_S : ∀ t, 0 < t → volume (S t) ≤ ENNReal.ofReal (C₁ * t ^ p) := fun t ht ↦ by
      have htend := (lacunary_tendsto_zero hκ_pos hκ_step).mono_right nhdsWithin_le_nhds
      obtain ⟨k₀_ex, hk₀_ex⟩ := (htend.eventually (eventually_le_nhds ht)).exists
      classical
      have hex : ∃ k, κseq k ≤ t := ⟨k₀_ex, hk₀_ex⟩
      let k₀ := Nat.find hex
      have hle_k₀ : κseq k₀ ≤ t := Nat.find_spec hex
      let g_term : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (C₀ * t ^ p) * (ENNReal.ofReal r) ^ m
      have hk_term : ∀ k, volume (if κseq k ≤ t then A (xseq k) (κseq k) else ∅) ≤
          if k₀ ≤ k then g_term (k - k₀) else 0 := by
        intro k
        by_cases h1 : κseq k ≤ t
        · have h2 : k₀ ≤ k := Nat.find_le h1
          simp only [h1, ↓reduceIte, h2, g_term]
          have heq : (k - k₀) + k₀ = k := Nat.sub_add_cancel h2
          have hk_le_t : κseq k ≤ (2⁻¹ : ℝ) ^ (k - k₀) * t := by
            calc κseq k = κseq ((k - k₀) + k₀) := by rw [heq]
              _ ≤ (2⁻¹ : ℝ) ^ (k - k₀) * κseq k₀ := lacunary_geom_le hκ_step k₀ (k - k₀)
              _ ≤ (2⁻¹ : ℝ) ^ (k - k₀) * t := mul_le_mul_of_nonneg_left hle_k₀ (by positivity)
          have hpow : C₀ * (κseq k) ^ p ≤ C₀ * (t ^ p * r ^ (k - k₀)) := by
            have hle_m : (κseq k) ^ p ≤ ((2⁻¹ : ℝ) ^ (k - k₀) * t) ^ p :=
              Real.rpow_le_rpow (hκ_pos k).le hk_le_t hp_pos.le
            have hrpow : ((2⁻¹ : ℝ) ^ (k - k₀) * t) ^ p = t ^ p * r ^ (k - k₀) := by
              rw [Real.mul_rpow (by positivity) ht.le, ← Real.rpow_natCast (2⁻¹ : ℝ),
                ← Real.rpow_mul (by norm_num), mul_comm ((k - k₀ : ℕ) : ℝ) p,
                Real.rpow_mul (by norm_num), Real.rpow_natCast]; ring
            exact mul_le_mul_of_nonneg_left (hle_m.trans_eq hrpow) hC₀
          refine (hvol_k k).trans ((ENNReal.ofReal_le_ofReal hpow).trans_eq ?_)
          rw [show C₀ * (t ^ p * r ^ (k - k₀)) = (C₀ * t ^ p) * r ^ (k - k₀) by ring,
            ENNReal.ofReal_mul (mul_nonneg hC₀ (Real.rpow_nonneg ht.le _)),
            ENNReal.ofReal_pow hr0]
        · simp only [h1, ↓reduceIte, measure_empty, zero_le]
      have hsum_le : volume (S t) ≤
          ∑' k : ℕ, if k₀ ≤ k then g_term (k - k₀) else 0 :=
        (measure_iUnion_le _).trans (tsum_le_tsum hk_term)
      have hshift : (∑' k : ℕ, if k₀ ≤ k then g_term (k - k₀) else 0) =
          ∑' m : ℕ, g_term m := by
        let F : ℕ → ℝ≥0∞ := fun k ↦ if k₀ ≤ k then g_term (k - k₀) else 0
        have hinj : ∑' m : ℕ, F (m + k₀) = ∑' k : ℕ, F k := by
          refine Function.Injective.tsum_eq (add_left_injective k₀) ?_
          intro b hb
          by_contra hnb
          have hnot : ¬ (k₀ ≤ b) := fun h ↦ hnb ⟨b - k₀, Nat.sub_add_cancel h⟩
          exact hb (by dsimp only [F]; split_ifs; rfl)
        rw [← hinj]
        refine tsum_congr fun m ↦ ?_
        have hle : k₀ ≤ m + k₀ := Nat.le_add_left k₀ m
        simp only [F, hle, ↓reduceIte, Nat.add_sub_cancel]
      have hgeo : (∑' m : ℕ, g_term m) = ENNReal.ofReal (C₁ * t ^ p) := by
        dsimp only [g_term]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0,
          ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hr1),
          ← ENNReal.ofReal_mul (mul_nonneg hC₀ (Real.rpow_nonneg ht.le _))]
        congr 1; dsimp only [C₁]; ring
      exact hsum_le.trans_eq (hshift.trans hgeo)
    have hvol_fast : DecaysFasterThan (fun t ↦ (volume (S t)).toReal) (fun t : ℝ ↦ t ^ T) := by
      have hpT := decaysAtLeastAs_pow (by omega : T ≠ 0); rw [decaysAtLeastAs_def] at hpT
      rw [decaysFasterThan_def]
      refine ⟨hpT.1, hpT.2.1, squeeze_zero' ?_ ?_
        (by simpa using (tendsto_rpow_pos_zero (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C₁)⟩
      · filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
        exact div_nonneg (abs_nonneg _) (pow_pos ht T).le
      · filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
        have hvr := (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvol_S t ht)).trans_eq
          (ENNReal.toReal_ofReal (mul_nonneg hC₁ (Real.rpow_nonneg ht.le _)))
        rw [abs_of_nonneg ENNReal.toReal_nonneg, div_le_iff₀ (pow_pos ht T)]
        refine hvr.trans_eq ?_
        rw [show p = (T : ℝ) + 1 / 4 from rfl, Real.rpow_add ht, Real.rpow_natCast]; ring_nf
    have hSt_zero : Tendsto (fun t ↦ (π t (S t)).toReal) (𝓝[>] 0) (𝓝 0) :=
      hconc_rate'.2.2.2.2 S hS_meas hS_mono
        (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
          ((hvol_S t ht).trans_lt ENNReal.ofReal_lt_top).ne) hvol_fast
    have hSk_zero : Tendsto (fun k ↦ (π (κseq k) (S (κseq k))).toReal) atTop (𝓝 0) :=
      hSt_zero.comp (lacunary_tendsto_zero hκ_pos hκ_step)
    have hSk_ge : ∀ k, δ / 2 ≤ (π (κseq k) (S (κseq k))).toReal := fun k ↦ by
      have := hprob (κseq k) (hκ_pos k)
      refine (hxseq k).trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
      intro y hy
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      simp only [le_rfl, ↓reduceIte]; exact hy
    have hlim_ge : δ / 2 ≤ 0 := ge_of_tendsto' hSk_zero hSk_ge
    linarith only [hδ, hlim_ge]
  have htail_two : Tendsto (fun κ ↦ 2 * ((π κ) {x | R κ < ‖x - z‖}).toReal +
      ((π κ).prod (π κ) (E κ)).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hR_tail).add hE_zero
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ htail_two
  filter_upwards [Ioo_mem_nhdsGT hκ_max_pos] with κ ⟨hκ, hlt⟩
  have hle : κ ≤ κ_max := hlt.le
  have := hprob κ hκ
  have hfst : ((π κ).prod (π κ)) {p | R κ < ‖p.1 - z‖} = (π κ) {x | R κ < ‖x - z‖} := by
    have heq : {p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) | R κ < ‖p.1 - z‖} =
        {x | R κ < ‖x - z‖} ×ˢ Set.univ := by ext p; simp
    rw [heq, Measure.prod_prod, measure_univ, mul_one]
  have hsnd : ((π κ).prod (π κ)) {p | R κ < ‖p.2 - z‖} = (π κ) {x | R κ < ‖x - z‖} := by
    have heq : {p : EuclideanSpace ℝ (Fin T) × EuclideanSpace ℝ (Fin T) | R κ < ‖p.2 - z‖} =
        Set.univ ×ˢ {x | R κ < ‖x - z‖} := by ext p; simp
    rw [heq, Measure.prod_prod, measure_univ, one_mul]
  have hub : ((π κ).prod (π κ)) {p | f p.1 p.2 ^ 2 ≤ 3 * α κ} ≤
      2 * (π κ) {x | R κ < ‖x - z‖} + ((π κ).prod (π κ)) (E κ) := by
    calc ((π κ).prod (π κ)) {p | f p.1 p.2 ^ 2 ≤ 3 * α κ}
        ≤ ((π κ).prod (π κ)) ({p | R κ < ‖p.1 - z‖} ∪ {p | R κ < ‖p.2 - z‖} ∪ E κ) :=
            measure_mono (hsub_pair κ hκ hle)
      _ ≤ ((π κ).prod (π κ)) ({p | R κ < ‖p.1 - z‖} ∪ {p | R κ < ‖p.2 - z‖}) +
            ((π κ).prod (π κ)) (E κ) := measure_union_le _ _
      _ ≤ (((π κ).prod (π κ)) {p | R κ < ‖p.1 - z‖} +
            ((π κ).prod (π κ)) {p | R κ < ‖p.2 - z‖}) + ((π κ).prod (π κ)) (E κ) :=
          add_le_add (measure_union_le _ _) le_rfl
      _ = 2 * (π κ) {x | R κ < ‖x - z‖} + ((π κ).prod (π κ)) (E κ) := by
          rw [hfst, hsnd, two_mul]
  have hrt := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (measure_ne_top _ _),
      measure_ne_top _ _⟩) hub
  have hrt' : (((π κ).prod (π κ)) {p | f p.1 p.2 ^ 2 ≤ 3 * α κ}).toReal ≤
      2 * ((π κ) {x | R κ < ‖x - z‖}).toReal + (((π κ).prod (π κ)) (E κ)).toReal := by
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
      (measure_ne_top _ _), ENNReal.toReal_mul] at hrt
    simpa using hrt
  exact hrt'

/-- Strict-tie variant of Theorem 3 (`main.tex:294-300, 1320-1329`). -/
theorem theorem3_almost_sure_transitivity_strict {T : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B)
    {z g : EuclideanSpace ℝ (Fin T)} {Hxx Hxy : Matrix (Fin T) (Fin T) ℝ}
    (hf_quad : IsQuadraticallyApproximableAt f z g Hxx Hxy) (hg_ne : g ≠ 0)
    {π : ℝ → Measure (EuclideanSpace ℝ (Fin T))}
    (hconc : HasTailConcentration π z) (hcov : HasQuadraticCovBound π)
    (hconc_rate : ConcentratesAtRate π z id) :
    Tendsto (fun κ ↦ (Measure.pi (fun _ : V ↦ π κ)
      {X | IsStrictTransitiveNetwork G X f}).toReal) (𝓝[>] 0) (𝓝 1) := by
  have hprob : ∀ κ, 0 < κ → IsProbabilityMeasure (π κ) := by
    rw [hasTailConcentration_def] at hconc; exact hconc.1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (theorem3_almost_sure_transitivity G hf_skew hf_meas hB hf_quad hg_ne hconc hcov hconc_rate)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
    have := hprob κ hκ
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun _ h ↦ h.isStrictTransitiveNetwork)
  · filter_upwards [eventually_mem_nhdsWithin] with κ (hκ : 0 < κ)
    have := hprob κ hκ
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [prob_le_one])

/-- Sharp repaired Supplementary Corollary 3.1 (`main.tex:1333-1337`): adding the missing
hypothesis `∀ᵐ z ∂volume, g z ≠ 0` (that the local performance gradient vanishes at most on a
Lebesgue-null set) yields almost-sure transitivity for `volume`-almost every centroid `z`. -/
theorem supp_corollary3_1_of_ae_grad_nonzero {T : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    {f : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T) → ℝ}
    (hf_skew : IsSkewSymmetric f) (hf_meas : Measurable (Function.uncurry f))
    (hB : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |f x y| ≤ B)
    (g : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T))
    (Hxx Hxy : EuclideanSpace ℝ (Fin T) → Matrix (Fin T) (Fin T) ℝ)
    (hf_quad : ∀ z, IsQuadraticallyApproximableAt f z (g z) (Hxx z) (Hxy z))
    (hg_ae : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin T))), g z ≠ 0)
    (π : EuclideanSpace ℝ (Fin T) → ℝ → Measure (EuclideanSpace ℝ (Fin T)))
    (hconc : ∀ z, HasTailConcentration (π z) z) (hcov : ∀ z, HasQuadraticCovBound (π z))
    (hconc_rate : ∀ z, ConcentratesAtRate (π z) z id) :
    ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin T))),
      Tendsto (fun κ ↦ (Measure.pi (fun _ : V ↦ π z κ)
        {X | IsTransitiveNetwork G X f}).toReal) (𝓝[>] 0) (𝓝 1) :=
  hg_ae.mono fun z hz ↦ theorem3_almost_sure_transitivity G hf_skew hf_meas hB (hf_quad z) hz
    (hconc z) (hcov z) (hconc_rate z)

end Theorem3

end Papers.arxiv_2402_06005
