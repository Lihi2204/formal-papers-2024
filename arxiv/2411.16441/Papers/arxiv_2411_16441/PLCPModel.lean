module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, Sanjoy Kumar Jhawar, Martin
   Haenggi, "Line-constrained nearest-neighbor distance distributions and two-turn bounds for
   Poisson line Cox processes", arXiv:2411.16441 (v3), https://arxiv.org/abs/2411.16441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.Conditioning
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import PaperLib.Probability.StochasticGeometry.ContactDistribution.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2411_16441.Defs
public import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
public import TauCeti.Probability.PointProcess.Poisson.IntegerValued
public import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Spatial PLCP Existence Witnesses, Simplicity, and Joint Measurability

This module provides:
1. Non-vacuity existence witnesses `exists_typicalPointPLCP`, `exists_typicalIntersectionPLCP`,
   and `exists_randomAngleTypicalIntersectionPLCP` via
   `ProbabilityTheory.isDirectedPoisson_compProd_partition`.
2. Almost-sure integrality and simplicity for Cox processes and Definition 2.1 PLPs.
3. General compact-box closed-relation joint measurability
   (`exists_measurableSet_compactClosedWitness` and
   `exists_measurableSet_compactClosedWitnessPair`).
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2411_16441

/-! ## Non-Vacuity Witnesses for Spatial PLCP Models -/

private theorem indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h1 : Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := by
    ext ⟨a, b⟩; simp
  have h2 : (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ (univ : Set β) := by
    ext ⟨a, b⟩; simp
  have h3 : (Prod.snd : α × β → β) ⁻¹' t = (univ : Set α) ×ˢ t := by
    ext ⟨a, b⟩; simp
  rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

private theorem exists_basePLCP (lam mu : ℝ) (hlam : 0 ≤ lam) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀)
      (Φ_L : Ω₀ → Measure (ℝ × ℝ)) (Φ_b : Ω₀ → Measure (EuclideanSpace ℝ (Fin 2))),
      IsPlanarPoissonLineProcess P₀ Φ_L lam ∧
        IsDirectedPoisson P₀ Φ_b Φ_L (plcpDirectedMeasure mu) := by
  let P_L : Measure (Measure (ℝ × ℝ)) := (def1PlpIntensity lam).poissonLaw
  have hPLP_L : IsPlanarPoissonLineProcess P_L id lam :=
    isPlanarPoissonLineProcess_iff.mpr
      ⟨hlam, TauCeti.Probability.isPoissonRandomMeasure_poissonLaw (def1PlpIntensity lam)⟩
  have : IsProbabilityMeasure P_L := hPLP_L.isProbabilityMeasure
  let E : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    disjointed (fun n ↦ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (n + 1))
  have hE_meas : ∀ n, MeasurableSet (E n) :=
    MeasurableSet.disjointed fun _ ↦ measurableSet_closedBall
  have hE_disj : Pairwise (Function.onFun Disjoint E) := disjoint_disjointed _
  have hE_union : ⋃ n, E n = univ := by
    rw [iUnion_disjointed]
    ext z
    simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact ⟨n, by linarith⟩
  have hfin : ∀ᵐ μ_L ∂P_L, ∀ n : ℕ, plcpDirectedMeasure mu μ_L (E n) < ∞ := by
    rw [ae_all_iff]
    intro n
    have hball := plcpDirectedMeasure_closedBall_lt_top mu hPLP_L ((n : ℝ) + 1)
    filter_upwards [hball] with μ_L hμ_L
    exact (measure_mono (disjointed_subset _ _)).trans_lt hμ_L
  obtain ⟨κ, hκ, hDP⟩ := isDirectedPoisson_compProd_partition
    (measurable_plcpDirectedMeasure mu) hE_meas hE_disj hE_union hfin
  have hid : IdentDistrib (Prod.fst : Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2)) → _)
      id (P_L.compProd κ) P_L :=
    ⟨measurable_fst.aemeasurable, aemeasurable_id, by
      change (P_L.compProd κ).fst = P_L.map id
      rw [Measure.fst_compProd, Measure.map_id]⟩
  have hPLP : IsPlanarPoissonLineProcess (P_L.compProd κ) Prod.fst lam :=
    isPlanarPoissonLineProcess_iff.mpr
      ⟨hlam, hPLP_L.isPoissonRandomMeasure.of_identDistrib measurable_fst hid.symm⟩
  exact ⟨_, inferInstance, P_L.compProd κ, Prod.fst, Prod.snd, hPLP, hDP⟩

private theorem isDirectedPoisson_comp_fst {Ω₁ Ω₂ Ω₀ X : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₀] [MeasurableSpace X]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁]
    {N : Ω₂ → Measure X} {ξ : Ω₂ → Ω₀} {Λ : Ω₀ → Measure X}
    (hDP : IsDirectedPoisson P₂ N ξ Λ) :
    IsDirectedPoisson (P₁.prod P₂) (N ∘ Prod.snd) (ξ ∘ Prod.snd) Λ := by
  have := hDP.isProbabilityMeasure
  refine isDirectedPoisson_iff.mpr ⟨inferInstance, hDP.measurable_left.comp measurable_snd,
    hDP.measurable_param.comp measurable_snd, hDP.measurable_kernel, ?_⟩
  intro h hh f hf
  have hL :
      Measurable fun p : Ω₁ × Ω₂ ↦
        h (ξ p.2) * (ENNReal.expNeg (∫⁻ x, f x ∂N p.2) : ℝ≥0∞) := by
    have hm1 : Measurable fun p : Ω₁ × Ω₂ ↦ N p.2 :=
      hDP.measurable_left.comp measurable_snd
    have hm2 : Measurable fun p : Ω₁ × Ω₂ ↦ ξ p.2 :=
      hDP.measurable_param.comp measurable_snd
    fun_prop
  have hR :
      Measurable fun p : Ω₁ × Ω₂ ↦
        h (ξ p.2) *
          (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ (ξ p.2)) : ℝ≥0∞) := by
    have hm2 : Measurable fun p : Ω₁ × Ω₂ ↦ ξ p.2 :=
      hDP.measurable_param.comp measurable_snd
    have hm3 := hDP.measurable_kernel.comp hm2
    fun_prop
  dsimp only [Function.comp_apply]
  rw [lintegral_prod _ hL.aemeasurable, lintegral_prod _ hR.aemeasurable]
  have heq_in :
      (∫⁻ ω₂ : Ω₂, h (ξ ω₂) * (ENNReal.expNeg (∫⁻ x, f x ∂N ω₂) : ℝ≥0∞) ∂P₂) =
        ∫⁻ ω₂ : Ω₂, h (ξ ω₂) *
          (ENNReal.expNeg (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞) ∂Λ (ξ ω₂)) : ℝ≥0∞) ∂P₂ :=
    hDP.lintegral_mul_expNeg hh hf
  simp_rw [heq_in]

/-- **Non-Vacuity Witness (Typical-Point Spatial PLCP)**: For every $\lambda \ge 0$ and
$\mu \ge 0$, there exists a probability space supporting a genuine spatial `IsTypicalPointPLCP`
with line density $\lambda$ and point intensity $\mu$. -/
theorem exists_typicalPointPLCP {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Φ_L : Ω → Measure (ℝ × ℝ))
      (Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
      (Φ_x : Ω → Measure ℝ),
      IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x := by
  obtain ⟨Ω₀, _, P₀, Φ_L₀, Φ_b₀, hPLP₀, hDP₀⟩ := exists_basePLCP lam mu hlam
  have := hPLP₀.isProbabilityMeasure
  have := sigmaFinite_linePointIntensity mu
  let P_x : Measure (Measure ℝ) := (ENNReal.ofReal mu • (volume : Measure ℝ)).poissonLaw
  have hPRM_x : TauCeti.Probability.IsPoissonRandomMeasure P_x id
      (ENNReal.ofReal mu • (volume : Measure ℝ)) :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _
  have := hPRM_x.isProbabilityMeasure
  let P : Measure (Measure ℝ × Ω₀) := P_x.prod P₀
  have hid_x : IdentDistrib (Prod.fst : Measure ℝ × Ω₀ → Measure ℝ) id P P_x :=
    ⟨measurable_fst.aemeasurable, aemeasurable_id, by
      change (P_x.prod P₀).fst = P_x.map id
      rw [Measure.fst_prod, Measure.map_id]⟩
  have hLx : IsLinePointProcess P Prod.fst mu :=
    isLinePointProcess_iff.mpr ⟨hmu, hPRM_x.of_identDistrib measurable_fst hid_x.symm⟩
  have hid_L : IdentDistrib (Φ_L₀ ∘ Prod.snd : Measure ℝ × Ω₀ → Measure (ℝ × ℝ)) Φ_L₀ P P₀ :=
    ⟨(hPLP₀.measurable.comp measurable_snd).aemeasurable, hPLP₀.measurable.aemeasurable, by
      rw [← Measure.map_map hPLP₀.measurable measurable_snd]
      exact congrArg (Measure.map Φ_L₀) (by
        change (P_x.prod P₀).snd = P₀
        exact Measure.snd_prod)⟩
  have hPLP : IsPlanarPoissonLineProcess P (Φ_L₀ ∘ Prod.snd) lam :=
    isPlanarPoissonLineProcess_iff.mpr
      ⟨hlam, hPLP₀.isPoissonRandomMeasure.of_identDistrib
        (hPLP₀.measurable.comp measurable_snd) hid_L.symm⟩
  have hDP : IsDirectedPoisson P (Φ_b₀ ∘ Prod.snd) (Φ_L₀ ∘ Prod.snd) (plcpDirectedMeasure mu) :=
    isDirectedPoisson_comp_fst hDP₀
  have hind : IndepFun (Prod.fst : Measure ℝ × Ω₀ → Measure ℝ)
      (fun ω ↦ ((Φ_L₀ ∘ Prod.snd) ω, (Φ_b₀ ∘ Prod.snd) ω)) P :=
    (indepFun_fst_snd_prod P_x P₀).comp measurable_id (hPLP₀.measurable.prodMk hDP₀.measurable_left)
  exact ⟨_, inferInstance, P, Φ_L₀ ∘ Prod.snd, Φ_b₀ ∘ Prod.snd, Prod.fst,
    isTypicalPointPLCP_iff.mpr ⟨hPLP, hDP, hLx, hind⟩⟩

/-- **Non-Vacuity Witness (Typical-Intersection Spatial PLCP)**: For every $\lambda \ge 0$,
$\mu \ge 0$, and $\theta \in (0, \pi)$, there exists a probability space supporting a genuine
spatial `IsTypicalIntersectionPLCP`. -/
theorem exists_typicalIntersectionPLCP {lam mu θ : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hθ : θ ∈ Ioo 0 π) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Φ_L : Ω → Measure (ℝ × ℝ))
      (Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
      (Φ_x Φ_y : Ω → Measure ℝ),
      IsTypicalIntersectionPLCP P lam mu θ Φ_L Φ_branches Φ_x Φ_y := by
  obtain ⟨Ω₀, _, P₀, Φ_L₀, Φ_b₀, hPLP₀, hDP₀⟩ := exists_basePLCP lam mu hlam
  have := hPLP₀.isProbabilityMeasure
  have := sigmaFinite_linePointIntensity mu
  let P_1 : Measure (Measure ℝ) := (ENNReal.ofReal mu • (volume : Measure ℝ)).poissonLaw
  have hPRM_1 : TauCeti.Probability.IsPoissonRandomMeasure P_1 id
      (ENNReal.ofReal mu • (volume : Measure ℝ)) :=
    TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _
  have := hPRM_1.isProbabilityMeasure
  let P_y0 : Measure (Measure ℝ × Ω₀) := P_1.prod P₀
  let P : Measure (Measure ℝ × (Measure ℝ × Ω₀)) := P_1.prod P_y0
  let Φ_x : Measure ℝ × (Measure ℝ × Ω₀) → Measure ℝ := Prod.fst
  let Φ_y : Measure ℝ × (Measure ℝ × Ω₀) → Measure ℝ := Prod.fst ∘ Prod.snd
  let Φ_L : Measure ℝ × (Measure ℝ × Ω₀) → Measure (ℝ × ℝ) := Φ_L₀ ∘ Prod.snd ∘ Prod.snd
  let Φ_b : Measure ℝ × (Measure ℝ × Ω₀) → Measure (EuclideanSpace ℝ (Fin 2)) :=
    Φ_b₀ ∘ Prod.snd ∘ Prod.snd
  have hsnd_P : P.map Prod.snd = P_y0 := by
    change (P_1.prod P_y0).snd = P_y0
    exact Measure.snd_prod
  have hsnd_Py0 : P_y0.map Prod.snd = P₀ := by
    change (P_1.prod P₀).snd = P₀
    exact Measure.snd_prod
  have hid_x : IdentDistrib Φ_x id P P_1 :=
    ⟨measurable_fst.aemeasurable, aemeasurable_id, by
      change (P_1.prod P_y0).fst = P_1.map id
      rw [Measure.fst_prod, Measure.map_id]⟩
  have hLx : IsLinePointProcess P Φ_x mu :=
    isLinePointProcess_iff.mpr ⟨hmu, hPRM_1.of_identDistrib measurable_fst hid_x.symm⟩
  have hid_y : IdentDistrib Φ_y id P P_1 :=
    ⟨(measurable_fst.comp measurable_snd).aemeasurable, aemeasurable_id, by
      rw [← Measure.map_map measurable_fst measurable_snd, hsnd_P]
      change (P_1.prod P₀).fst = P_1.map id
      rw [Measure.fst_prod, Measure.map_id]⟩
  have hLy : IsLinePointProcess P Φ_y mu :=
    isLinePointProcess_iff.mpr
      ⟨hmu, hPRM_1.of_identDistrib (measurable_fst.comp measurable_snd) hid_y.symm⟩
  have hid_L : IdentDistrib Φ_L Φ_L₀ P P₀ :=
    ⟨(hPLP₀.measurable.comp (measurable_snd.comp measurable_snd)).aemeasurable,
      hPLP₀.measurable.aemeasurable, by
      rw [← Measure.map_map hPLP₀.measurable (measurable_snd.comp measurable_snd),
        ← Measure.map_map measurable_snd measurable_snd, hsnd_P, hsnd_Py0]⟩
  have hPLP : IsPlanarPoissonLineProcess P Φ_L lam :=
    isPlanarPoissonLineProcess_iff.mpr
      ⟨hlam, hPLP₀.isPoissonRandomMeasure.of_identDistrib
        (hPLP₀.measurable.comp (measurable_snd.comp measurable_snd)) hid_L.symm⟩
  have hDP_y0 : IsDirectedPoisson P_y0 (Φ_b₀ ∘ Prod.snd) (Φ_L₀ ∘ Prod.snd)
      (plcpDirectedMeasure mu) := isDirectedPoisson_comp_fst hDP₀
  have hDP : IsDirectedPoisson P Φ_b Φ_L (plcpDirectedMeasure mu) :=
    isDirectedPoisson_comp_fst hDP_y0
  have hind_x : IndepFun Φ_x (fun ω ↦ (Φ_y ω, Φ_L ω, Φ_b ω)) P := by
    have hm : Measurable fun p : Measure ℝ × Ω₀ ↦ (p.1, Φ_L₀ p.2, Φ_b₀ p.2) :=
      measurable_fst.prodMk ((hPLP₀.measurable.comp measurable_snd).prodMk
        (hDP₀.measurable_left.comp measurable_snd))
    exact (indepFun_fst_snd_prod P_1 P_y0).comp measurable_id hm
  have hind_y : IndepFun Φ_y (fun ω ↦ (Φ_L ω, Φ_b ω)) P := by
    have hind_y0 : IndepFun (Prod.fst : Measure ℝ × Ω₀ → Measure ℝ)
        (fun p ↦ (Φ_L₀ p.2, Φ_b₀ p.2)) P_y0 :=
      (indepFun_fst_snd_prod P_1 P₀).comp measurable_id
        (hPLP₀.measurable.prodMk hDP₀.measurable_left)
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hmap :
        P (Φ_y ⁻¹' s ∩ (fun ω ↦ (Φ_L ω, Φ_b ω)) ⁻¹' t) =
          P_y0 (Prod.fst ⁻¹' s ∩ (fun p ↦ (Φ_L₀ p.2, Φ_b₀ p.2)) ⁻¹' t) := by
      have hmS : MeasurableSet
          (Prod.fst ⁻¹' s ∩ (fun p : Measure ℝ × Ω₀ ↦ (Φ_L₀ p.2, Φ_b₀ p.2)) ⁻¹' t) :=
        (measurable_fst hs).inter
          ((hPLP₀.measurable.comp measurable_snd).prodMk
            (hDP₀.measurable_left.comp measurable_snd) ht)
      rw [show Φ_y ⁻¹' s ∩ (fun ω ↦ (Φ_L ω, Φ_b ω)) ⁻¹' t =
          Prod.snd ⁻¹' (Prod.fst ⁻¹' s ∩ (fun p ↦ (Φ_L₀ p.2, Φ_b₀ p.2)) ⁻¹' t) from rfl,
        ← Measure.map_apply measurable_snd hmS, hsnd_P]
    have hmap1 : P (Φ_y ⁻¹' s) = P_y0 (Prod.fst ⁻¹' s) := by
      rw [show Φ_y ⁻¹' s = Prod.snd ⁻¹' (Prod.fst ⁻¹' s) from rfl,
        ← Measure.map_apply measurable_snd (measurable_fst hs), hsnd_P]
    have hmap2 :
        P ((fun ω ↦ (Φ_L ω, Φ_b ω)) ⁻¹' t) = P_y0 ((fun p ↦ (Φ_L₀ p.2, Φ_b₀ p.2)) ⁻¹' t) := by
      have hmT : MeasurableSet ((fun p : Measure ℝ × Ω₀ ↦ (Φ_L₀ p.2, Φ_b₀ p.2)) ⁻¹' t) :=
        ((hPLP₀.measurable.comp measurable_snd).prodMk
          (hDP₀.measurable_left.comp measurable_snd)) ht
      rw [show (fun ω ↦ (Φ_L ω, Φ_b ω)) ⁻¹' t =
          Prod.snd ⁻¹' ((fun p ↦ (Φ_L₀ p.2, Φ_b₀ p.2)) ⁻¹' t) from rfl,
        ← Measure.map_apply measurable_snd hmT, hsnd_P]
    rw [hmap, hmap1, hmap2]
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_y0) s t hs ht
  exact ⟨_, inferInstance, P, Φ_L, Φ_b, Φ_x, Φ_y,
    isTypicalIntersectionPLCP_iff.mpr ⟨hθ, hPLP, hDP, hLx, hLy, hind_x, hind_y⟩⟩

/-- **Non-Vacuity Witness (Random-Angle Typical-Intersection Spatial PLCP)**
(`arXiv:2411.16441v3`, Section 2.2(b) and Theorem 4.2): For every $\lambda \ge 0$ and
$\mu \ge 0$, there exists a probability space supporting a genuine spatial
`IsRandomAngleTypicalIntersectionPLCP` whose intersection angle $\Theta$ has density
$\frac{1}{2}\sin\theta$ on $(0, \pi)$ independently of
$(\Phi_x, \Phi_y, \Phi_L, \Phi_{\text{branches}})$. -/
theorem exists_randomAngleTypicalIntersectionPLCP {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Θ : Ω → ℝ)
      (Φ_L : Ω → Measure (ℝ × ℝ))
      (Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2)))
      (Φ_x Φ_y : Ω → Measure ℝ),
      IsRandomAngleTypicalIntersectionPLCP P lam mu Θ Φ_L Φ_branches Φ_x Φ_y := by
  obtain ⟨Ω₁, _, P₁, Φ_L₁, Φ_b₁, Φ_x₁, Φ_y₁, h1⟩ :=
    exists_typicalIntersectionPLCP hlam hmu ⟨half_pos pi_pos, half_lt_self pi_pos⟩
  have := h1.isProbabilityMeasure
  have := isProbabilityMeasure_intersectionAngleMeasure
  let P : Measure (ℝ × Ω₁) := intersectionAngleMeasure.prod P₁
  let Θ : ℝ × Ω₁ → ℝ := Prod.fst
  let Φ_L : ℝ × Ω₁ → Measure (ℝ × ℝ) := Φ_L₁ ∘ Prod.snd
  let Φ_b : ℝ × Ω₁ → Measure (EuclideanSpace ℝ (Fin 2)) := Φ_b₁ ∘ Prod.snd
  let Φ_x : ℝ × Ω₁ → Measure ℝ := Φ_x₁ ∘ Prod.snd
  let Φ_y : ℝ × Ω₁ → Measure ℝ := Φ_y₁ ∘ Prod.snd
  have hsnd_P : P.map Prod.snd = P₁ := by
    change (intersectionAngleMeasure.prod P₁).snd = P₁
    exact Measure.snd_prod
  have hlaw_Θ : HasLaw Θ intersectionAngleMeasure P :=
    ⟨measurable_fst.aemeasurable, by
      change (intersectionAngleMeasure.prod P₁).fst = intersectionAngleMeasure
      exact Measure.fst_prod⟩
  have hPLP : IsPlanarPoissonLineProcess P Φ_L lam := by
    have hid : IdentDistrib Φ_L Φ_L₁ P P₁ :=
      ⟨(h1.isPlanarPoissonLineProcess.measurable.comp measurable_snd).aemeasurable,
        h1.isPlanarPoissonLineProcess.measurable.aemeasurable, by
        rw [← Measure.map_map h1.isPlanarPoissonLineProcess.measurable measurable_snd, hsnd_P]⟩
    exact isPlanarPoissonLineProcess_iff.mpr
      ⟨hlam, h1.isPlanarPoissonLineProcess.isPoissonRandomMeasure.of_identDistrib
        (h1.isPlanarPoissonLineProcess.measurable.comp measurable_snd) hid.symm⟩
  have hDP : IsDirectedPoisson P Φ_b Φ_L (plcpDirectedMeasure mu) :=
    isDirectedPoisson_comp_fst h1.isDirectedPoisson
  have hLx : IsLinePointProcess P Φ_x mu := by
    have hid : IdentDistrib Φ_x Φ_x₁ P P₁ :=
      ⟨(h1.isLinePointProcess_x.measurable.comp measurable_snd).aemeasurable,
        h1.isLinePointProcess_x.measurable.aemeasurable, by
        rw [← Measure.map_map h1.isLinePointProcess_x.measurable measurable_snd, hsnd_P]⟩
    exact isLinePointProcess_iff.mpr
      ⟨hmu, h1.isLinePointProcess_x.isPoissonRandomMeasure.of_identDistrib
        (h1.isLinePointProcess_x.measurable.comp measurable_snd) hid.symm⟩
  have hLy : IsLinePointProcess P Φ_y mu := by
    have hid : IdentDistrib Φ_y Φ_y₁ P P₁ :=
      ⟨(h1.isLinePointProcess_y.measurable.comp measurable_snd).aemeasurable,
        h1.isLinePointProcess_y.measurable.aemeasurable, by
        rw [← Measure.map_map h1.isLinePointProcess_y.measurable measurable_snd, hsnd_P]⟩
    exact isLinePointProcess_iff.mpr
      ⟨hmu, h1.isLinePointProcess_y.isPoissonRandomMeasure.of_identDistrib
        (h1.isLinePointProcess_y.measurable.comp measurable_snd) hid.symm⟩
  have hind_Θ : IndepFun Θ (fun ω ↦ (Φ_x ω, Φ_y ω, Φ_L ω, Φ_b ω)) P := by
    have hm : Measurable fun ω₁ : Ω₁ ↦ (Φ_x₁ ω₁, Φ_y₁ ω₁, Φ_L₁ ω₁, Φ_b₁ ω₁) :=
      h1.isLinePointProcess_x.measurable.prodMk
        (h1.isLinePointProcess_y.measurable.prodMk
          (h1.isPlanarPoissonLineProcess.measurable.prodMk h1.isDirectedPoisson.measurable_left))
    exact (indepFun_fst_snd_prod intersectionAngleMeasure P₁).comp measurable_id hm
  have hind_x : IndepFun Φ_x (fun ω ↦ (Φ_y ω, Φ_L ω, Φ_b ω)) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hm_t : MeasurableSet ((fun ω₁ : Ω₁ ↦ (Φ_y₁ ω₁, Φ_L₁ ω₁, Φ_b₁ ω₁)) ⁻¹' t) :=
      (h1.isLinePointProcess_y.measurable.prodMk
        (h1.isPlanarPoissonLineProcess.measurable.prodMk h1.isDirectedPoisson.measurable_left)) ht
    have hm_s : MeasurableSet (Φ_x₁ ⁻¹' s) := h1.isLinePointProcess_x.measurable hs
    have h12 :
        P (Φ_x ⁻¹' s ∩ (fun ω ↦ (Φ_y ω, Φ_L ω, Φ_b ω)) ⁻¹' t) =
          P₁ (Φ_x₁ ⁻¹' s ∩ (fun ω₁ ↦ (Φ_y₁ ω₁, Φ_L₁ ω₁, Φ_b₁ ω₁)) ⁻¹' t) := by
      rw [show Φ_x ⁻¹' s ∩ (fun ω ↦ (Φ_y ω, Φ_L ω, Φ_b ω)) ⁻¹' t =
          Prod.snd ⁻¹' (Φ_x₁ ⁻¹' s ∩ (fun ω₁ ↦ (Φ_y₁ ω₁, Φ_L₁ ω₁, Φ_b₁ ω₁)) ⁻¹' t) from rfl,
        ← Measure.map_apply measurable_snd (hm_s.inter hm_t), hsnd_P]
    have h1' : P (Φ_x ⁻¹' s) = P₁ (Φ_x₁ ⁻¹' s) := by
      rw [show Φ_x ⁻¹' s = Prod.snd ⁻¹' (Φ_x₁ ⁻¹' s) from rfl,
        ← Measure.map_apply measurable_snd hm_s, hsnd_P]
    have h2' :
        P ((fun ω ↦ (Φ_y ω, Φ_L ω, Φ_b ω)) ⁻¹' t) =
          P₁ ((fun ω₁ ↦ (Φ_y₁ ω₁, Φ_L₁ ω₁, Φ_b₁ ω₁)) ⁻¹' t) := by
      rw [show (fun ω ↦ (Φ_y ω, Φ_L ω, Φ_b ω)) ⁻¹' t =
          Prod.snd ⁻¹' ((fun ω₁ ↦ (Φ_y₁ ω₁, Φ_L₁ ω₁, Φ_b₁ ω₁)) ⁻¹' t) from rfl,
        ← Measure.map_apply measurable_snd hm_t, hsnd_P]
    rw [h12, h1', h2']
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp h1.indepFun_x) s t hs ht
  have hind_y : IndepFun Φ_y (fun ω ↦ (Φ_L ω, Φ_b ω)) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hm_t : MeasurableSet ((fun ω₁ : Ω₁ ↦ (Φ_L₁ ω₁, Φ_b₁ ω₁)) ⁻¹' t) :=
      (h1.isPlanarPoissonLineProcess.measurable.prodMk h1.isDirectedPoisson.measurable_left) ht
    have hm_s : MeasurableSet (Φ_y₁ ⁻¹' s) := h1.isLinePointProcess_y.measurable hs
    have h12 :
        P (Φ_y ⁻¹' s ∩ (fun ω ↦ (Φ_L ω, Φ_b ω)) ⁻¹' t) =
          P₁ (Φ_y₁ ⁻¹' s ∩ (fun ω₁ ↦ (Φ_L₁ ω₁, Φ_b₁ ω₁)) ⁻¹' t) := by
      rw [show Φ_y ⁻¹' s ∩ (fun ω ↦ (Φ_L ω, Φ_b ω)) ⁻¹' t =
          Prod.snd ⁻¹' (Φ_y₁ ⁻¹' s ∩ (fun ω₁ ↦ (Φ_L₁ ω₁, Φ_b₁ ω₁)) ⁻¹' t) from rfl,
        ← Measure.map_apply measurable_snd (hm_s.inter hm_t), hsnd_P]
    have h1' : P (Φ_y ⁻¹' s) = P₁ (Φ_y₁ ⁻¹' s) := by
      rw [show Φ_y ⁻¹' s = Prod.snd ⁻¹' (Φ_y₁ ⁻¹' s) from rfl,
        ← Measure.map_apply measurable_snd hm_s, hsnd_P]
    have h2' :
        P ((fun ω ↦ (Φ_L ω, Φ_b ω)) ⁻¹' t) = P₁ ((fun ω₁ ↦ (Φ_L₁ ω₁, Φ_b₁ ω₁)) ⁻¹' t) := by
      rw [show (fun ω ↦ (Φ_L ω, Φ_b ω)) ⁻¹' t =
          Prod.snd ⁻¹' ((fun ω₁ ↦ (Φ_L₁ ω₁, Φ_b₁ ω₁)) ⁻¹' t) from rfl,
        ← Measure.map_apply measurable_snd hm_t, hsnd_P]
    rw [h12, h1', h2']
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp h1.indepFun_y) s t hs ht
  exact ⟨_, inferInstance, P, Θ, Φ_L, Φ_b, Φ_x, Φ_y,
    isRandomAngleTypicalIntersectionPLCP_iff.mpr
      ⟨hlaw_Θ, hPLP, hDP, hLx, hLy, hind_Θ, hind_x, hind_y⟩⟩

/-! ## Almost-Sure Integrality, Simplicity, and Compact-Box Joint Measurability -/

theorem IsCoxProcess.ae_isIntegerValued_of_covering {Ω X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {P : Measure Ω} {N Λ : Ω → Measure X} (hCox : IsCoxProcess P N Λ)
    {B : ℕ → Set X} (hB_meas : ∀ n, MeasurableSet (B n)) (hB_union : ⋃ n, B n = univ)
    (hfin : ∀ n, ∀ᵐ ω ∂P, Λ ω (B n) < ∞) :
    ∀ᵐ ω ∂P, (N ω).IsIntegerValued := by
  classical
  obtain ⟨C, hcount, hpi, huniv, hgen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := X)
  have hmeas : ∀ A ∈ C, MeasurableSet A := fun A hA ↦ by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom hA
  have hpiece (n : ℕ) : ∀ᵐ ω ∂P, ((N ω).restrict (B n)).IsIntegerValued := by
    have hcounts : ∀ A ∈ C, ∀ᵐ ω ∂P, ∃ k : ℕ, N ω (A ∩ B n) = k := by
      intro A hA
      exact hCox.ae_exists_eq_natCast ((hmeas A hA).inter (hB_meas n))
        ((hfin n).mono fun ω hω ↦ (measure_mono inter_subset_right).trans_lt hω)
    filter_upwards [(ae_ball_iff hcount).2 hcounts] with ω hω
    apply Measure.isIntegerValued_of_isPiSystem hgen hpi
    · intro A hA
      simpa only [Measure.restrict_apply (hmeas A hA)] using hω A hA
    · simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter] using hω univ huniv
  filter_upwards [ae_all_iff.2 hpiece] with ω hω
  exact Measure.isIntegerValued_of_restrict hB_union hω

theorem IsPlanarPoissonLineProcess.ae_null_set_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) (hzero : def1PlpIntensity lam A = 0) :
    ∀ᵐ ω ∂P, Φ_L ω A = 0 := by
  have hCox := isCoxProcess_const_iff.mpr h.isPoissonRandomMeasure
  have hint : ∫⁻ ω, Φ_L ω A ∂P = 0 := by
    rw [hCox.lintegral_apply_eq hA, lintegral_const, hzero, zero_mul]
  exact (lintegral_eq_zero_iff ((Measure.measurable_coe hA).comp h.measurable)).mp hint

theorem IsPlanarPoissonLineProcess.ae_isSimple_full {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_L : Ω → Measure (ℝ × ℝ)} {lam : ℝ}
    (h : IsPlanarPoissonLineProcess P Φ_L lam) :
    ∀ᵐ ω ∂P, (Φ_L ω).IsIntegerValued ∧ SigmaFinite (Φ_L ω) ∧
      (∀ q : ℝ × ℝ, Φ_L ω {q} ≤ 1) ∧
      Φ_L ω ((Ico 0 π)ᶜ ×ˢ univ) = 0 ∧
      Φ_L ω ({π / 2} ×ˢ univ) = 0 ∧
      (∀ n : ℕ, Φ_L ω (Icc 0 π ×ˢ Icc (-(n : ℝ)) n) < ∞) := by
  have h1 := h.isPoissonRandomMeasure.ae_isIntegerValued
  have h2 := h.isPoissonRandomMeasure.ae_sigmaFinite
  have h3 := h.isPoissonRandomMeasure.ae_apply_singleton_le_one
  have h4 : ∀ᵐ ω ∂P, Φ_L ω ((Ico 0 π)ᶜ ×ˢ univ) = 0 := by
    refine h.ae_null_set_zero (measurableSet_Ico.compl.prod MeasurableSet.univ) ?_
    rw [def1PlpIntensity_def, smul_apply, smul_eq_mul, Measure.prod_prod]
    simp
  have h5 : ∀ᵐ ω ∂P, Φ_L ω ({π / 2} ×ˢ univ) = 0 := by
    refine h.ae_null_set_zero ((measurableSet_singleton _).prod MeasurableSet.univ) ?_
    rw [def1PlpIntensity_def, smul_apply, smul_eq_mul, Measure.prod_prod]
    simp
  have h6 : ∀ᵐ ω ∂P, ∀ n : ℕ, Φ_L ω (Icc 0 π ×ˢ Icc (-(n : ℝ)) n) < ∞ := by
    rw [ae_all_iff]
    intro n
    refine h.isPoissonRandomMeasure.ae_lt_top (measurableSet_Icc.prod measurableSet_Icc) ?_
    rw [def1PlpIntensity_def, smul_apply, smul_eq_mul, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top)
        measure_Icc_lt_top)
  filter_upwards [h1, h2, h3, h4, h5, h6] with ω ha hb hc hd he hf
  exact ⟨ha, hb, hc, hd, he, hf⟩

theorem lintegral_eq_tsum_of_isSimple {μ : Measure (ℝ × ℝ)} [SigmaFinite μ]
    (hint : μ.IsIntegerValued) (hsimp : ∀ q, μ {q} ≤ 1)
    {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂μ = ∑' q : μ.positiveSingletons, f (q : ℝ × ℝ) := by
  have hsum := hint.eq_sum_smul_dirac
  conv_lhs => rw [hsum]
  rw [lintegral_sum_measure]
  refine tsum_congr fun q ↦ ?_
  have hpos : μ {(q : ℝ × ℝ)} ≠ 0 := (Measure.mem_positiveSingletons_iff μ (q : ℝ × ℝ)).mp q.2
  have h1 : 1 ≤ μ {(q : ℝ × ℝ)} := hint.one_le_apply hpos
  have hq : μ {(q : ℝ × ℝ)} = 1 := le_antisymm (hsimp (q : ℝ × ℝ)) h1
  rw [hq, one_smul, lintegral_dirac' _ hf]

theorem positiveSingletons_inter_finite_of_lt_top {μ : Measure (ℝ × ℝ)}
    (hint : μ.IsIntegerValued) {K : Set (ℝ × ℝ)} (hK : μ K < ∞) :
    (μ.positiveSingletons ∩ K).Finite := by
  by_contra hinf
  obtain ⟨F, hFK, hcard⟩ :=
    (Set.not_finite.mp hinf).exists_subset_card_eq (⌊(μ K).toNNReal⌋₊ + 1)
  have hsum_le : (F.card : ℝ≥0∞) ≤ μ K := by
    have h1 : (F.card : ℝ≥0∞) = ∑ _q ∈ F, (1 : ℝ≥0∞) := by simp
    have h2 : ∑ _q ∈ F, (1 : ℝ≥0∞) ≤ ∑ q ∈ F, μ {q} := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      exact hint.one_le_apply ((Measure.mem_positiveSingletons_iff μ q).mp (hFK hq).1)
    have h3 : ∑ q ∈ F, μ {q} = μ (F : Set (ℝ × ℝ)) := MeasureTheory.sum_measure_singleton
    have h4 : μ (F : Set (ℝ × ℝ)) ≤ μ K := measure_mono fun q hq ↦ (hFK hq).2
    exact h1 ▸ h2.trans (h3 ▸ h4)
  rw [hcard] at hsum_le
  have htoNN : (⌊(μ K).toNNReal⌋₊ + 1 : ℝ≥0) ≤ (μ K).toNNReal := by
    rw [← ENNReal.coe_le_coe]
    simpa [ENNReal.coe_toNNReal hK.ne] using hsum_le
  exact absurd htoNN (not_le_of_gt (Nat.lt_floor_add_one ((μ K).toNNReal)))

private theorem atom_of_ball_subseq {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {K : Set X} (hμK : μ K < ∞)
    {x_n q_n : ℕ → X} {qStar : X} (hqStar : qStar ∈ K)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hφ_tend : Tendsto (fun k ↦ q_n (φ k)) atTop (𝓝 qStar))
    (hmeas : ∀ n, 1 ≤ μ (Metric.ball (x_n n) (1 / (2 * ((n : ℝ) + 1))) ∩ K))
    (hclos : ∀ n, q_n n ∈ closure (Metric.ball (x_n n) (1 / (2 * ((n : ℝ) + 1))) ∩ K)) :
    1 ≤ μ {qStar} := by
  have : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hμK⟩
  have hinter : (⋂ m : ℕ, Metric.closedBall qStar (1 / ((m : ℝ) + 1))) = {qStar} := by
    ext y
    simp only [mem_iInter, Metric.mem_closedBall, mem_singleton_iff]
    constructor
    · intro hy
      exact eq_of_forall_dist_le fun ε hε ↦ by
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
        exact (hy m).trans (le_of_lt hm)
    · rintro rfl m
      rw [dist_self]
      positivity
  have hball_ge : ∀ m : ℕ, 1 ≤ (μ.restrict K) (Metric.closedBall qStar (1 / ((m : ℝ) + 1))) := by
    intro m
    let ε : ℝ := 1 / ((m : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨K1, hK1⟩ := Metric.tendsto_atTop.mp hφ_tend (ε / 2) (half_pos hε)
    obtain ⟨K2, hK2⟩ := exists_nat_gt (2 / ε)
    let k := max K1 K2
    have hk1 : dist (q_n (φ k)) qStar < ε / 2 := hK1 k (le_max_left K1 K2)
    have hφk_ge : k ≤ φ k := hφ_mono.id_le k
    have hk2 : 1 / ((φ k : ℝ) + 1) < ε / 2 := by
      have hK2_lt : 2 / ε < (φ k : ℝ) + 1 := by
        have h1 : (K2 : ℝ) ≤ k := by exact_mod_cast le_max_right K1 K2
        have h2 : (k : ℝ) ≤ φ k := by exact_mod_cast hφk_ge
        linarith
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (φ k : ℝ) + 1)]
      rw [div_lt_iff₀ hε] at hK2_lt
      linarith
    have hsub : Metric.ball (x_n (φ k)) (1 / (2 * ((φ k : ℝ) + 1))) ∩ K ⊆
        Metric.closedBall qStar ε ∩ K := by
      intro y hy
      refine ⟨?_, hy.2⟩
      rw [Metric.mem_closedBall]
      have hy_ball : dist y (x_n (φ k)) < 1 / (2 * ((φ k : ℝ) + 1)) := Metric.mem_ball.mp hy.1
      have hq_clos : q_n (φ k) ∈ Metric.closedBall (x_n (φ k))
          (1 / (2 * ((φ k : ℝ) + 1))) :=
        closure_minimal (inter_subset_left.trans Metric.ball_subset_closedBall)
          Metric.isClosed_closedBall (hclos (φ k))
      have hqx : dist (x_n (φ k)) (q_n (φ k)) ≤ 1 / (2 * ((φ k : ℝ) + 1)) := by
        rw [dist_comm]
        exact Metric.mem_closedBall.mp hq_clos
      have hhalf :
          1 / (2 * ((φ k : ℝ) + 1)) + 1 / (2 * ((φ k : ℝ) + 1)) = 1 / ((φ k : ℝ) + 1) := by
        field_simp; ring
      calc
        dist y qStar ≤ dist y (x_n (φ k)) + dist (x_n (φ k)) (q_n (φ k)) +
            dist (q_n (φ k)) qStar := dist_triangle4 y _ _ qStar
        _ ≤ 1 / (2 * ((φ k : ℝ) + 1)) + 1 / (2 * ((φ k : ℝ) + 1)) +
            dist (q_n (φ k)) qStar := by gcongr
        _ = 1 / ((φ k : ℝ) + 1) + dist (q_n (φ k)) qStar := by rw [hhalf]
        _ ≤ ε := by linarith
    have hmono := measure_mono (μ := μ) hsub
    rw [← Measure.restrict_apply measurableSet_closedBall] at hmono
    exact (hmeas (φ k)).trans hmono
  have hlim : Tendsto
      (fun m : ℕ ↦ (μ.restrict K) (Metric.closedBall qStar (1 / ((m : ℝ) + 1))))
      atTop (𝓝 ((μ.restrict K) {qStar})) := by
    rw [← hinter]
    refine tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_closedBall.nullMeasurableSet)
      ?_ ⟨0, measure_ne_top _ _⟩
    intro i j hij
    exact Metric.closedBall_subset_closedBall (one_div_le_one_div_of_le (by positivity) (by gcongr))
  have hres := ge_of_tendsto hlim (Eventually.of_forall hball_ge)
  rwa [Measure.restrict_apply (measurableSet_singleton _), singleton_inter_of_mem hqStar] at hres

/-- General compact-box closed-relation joint measurability lemma: for a compact metric subset `K`
and closed relation `R ⊆ X × Z`, there is a jointly measurable `E ⊆ Measure X × Z` characterizing
`∃ q ∈ K, 1 ≤ μ {q} ∧ (q, z) ∈ R` whenever `μ K < ∞`. -/
theorem exists_measurableSet_compactClosedWitness {X Z : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {K : Set X} (hK : IsCompact K) {R : Set (X × Z)} (hR : IsClosed R) :
    ∃ E : Set (Measure X × Z), MeasurableSet E ∧
      ∀ (μ : Measure X) (z : Z), μ K < ∞ →
        ((μ, z) ∈ E ↔ ∃ q ∈ K, 1 ≤ μ {q} ∧ (q, z) ∈ R) := by
  classical
  have hr_pos : ∀ n : ℕ, (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := fun _ ↦ by positivity
  have hcov : ∀ n : ℕ, ∃ F : Finset X,
      K ⊆ ⋃ x ∈ F, Metric.ball x (1 / (2 * ((n : ℝ) + 1))) := by
    intro n
    obtain ⟨b', _, hb'_fin, hb'_cov⟩ := hK.elim_finite_subcover_image
      (b := K) (c := fun x ↦ Metric.ball x (1 / (2 * ((n : ℝ) + 1))))
      (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self (hr_pos n)))
    exact ⟨hb'_fin.toFinset, by simpa [hb'_fin.mem_toFinset] using hb'_cov⟩
  choose F hF_cov using hcov
  let cell (n : ℕ) (x : X) : Set X := Metric.ball x (1 / (2 * ((n : ℝ) + 1))) ∩ K
  let cellClos (n : ℕ) (x : X) : Set X := closure (cell n x) ∩ K
  let E : Set (Measure X × Z) :=
    ⋂ n : ℕ, ⋃ x ∈ F n,
      {μ : Measure X | 1 ≤ μ (cell n x)} ×ˢ {z : Z | ∃ q ∈ cellClos n x, (q, z) ∈ R}
  refine ⟨E, ?_, ?_⟩
  · refine MeasurableSet.iInter fun n ↦ Finset.measurableSet_biUnion (F n) fun x _ ↦ ?_
    have hcell_meas : MeasurableSet (cell n x) :=
      measurableSet_ball.inter hK.isClosed.measurableSet
    have hm1 : MeasurableSet {μ : Measure X | 1 ≤ μ (cell n x)} :=
      measurableSet_le measurable_const (Measure.measurable_coe hcell_meas)
    have hclos_comp : IsCompact (cellClos n x) :=
      hK.of_isClosed_subset (isClosed_closure.inter hK.isClosed) inter_subset_right
    have hm2 : MeasurableSet {z : Z | ∃ q ∈ cellClos n x, (q, z) ∈ R} := by
      have : CompactSpace (cellClos n x) := isCompact_iff_compactSpace.mp hclos_comp
      let R' : Set (cellClos n x × Z) :=
        (fun p : cellClos n x × Z ↦ ((p.1 : X), p.2)) ⁻¹' R
      have hR' : IsClosed R' := hR.preimage (continuous_subtype_val.prodMap continuous_id)
      have himg : Prod.snd '' R' = {z : Z | ∃ q ∈ cellClos n x, (q, z) ∈ R} := by
        ext z
        simp only [mem_image, mem_preimage, Prod.exists, Subtype.exists, mem_ofPred_eq, R']
        constructor
        · rintro ⟨q, hq, _z', hRqz, rfl⟩; exact ⟨q, hq, hRqz⟩
        · rintro ⟨q, hq, hRqz⟩; exact ⟨q, hq, z, hRqz, rfl⟩
      rw [← himg]
      exact (isClosedMap_snd_of_compactSpace _ hR').measurableSet
    exact hm1.prod hm2
  · intro μ z hμK
    constructor
    · intro hzE
      simp only [E, mem_iInter, mem_iUnion, mem_prod, mem_ofPred_eq] at hzE
      choose x_n hx_mem hx_meas q_n hq_mem hq_R using hzE
      obtain ⟨qStar, hqStar_mem, φ, hφ_mono, hφ_tend⟩ := hK.isSeqCompact (fun n ↦ (hq_mem n).2)
      refine ⟨qStar, hqStar_mem, ?_, ?_⟩
      · exact atom_of_ball_subseq hμK hqStar_mem hφ_mono hφ_tend hx_meas
          (fun n ↦ (hq_mem n).1)
      · have hseq_R : Tendsto (fun k ↦ (q_n (φ k), z)) atTop (𝓝 (qStar, z)) :=
          Tendsto.prodMk_nhds hφ_tend tendsto_const_nhds
        exact hR.mem_of_tendsto hseq_R (Eventually.of_forall fun k ↦ hq_R (φ k))
    · rintro ⟨q, hqK, hqμ, hqR⟩
      simp only [E, mem_iInter, mem_iUnion, mem_prod, mem_ofPred_eq]
      intro n
      have hq_cov := hF_cov n hqK
      simp only [mem_iUnion, exists_prop] at hq_cov
      obtain ⟨x, hxF, hqball⟩ := hq_cov
      refine ⟨x, hxF, ?_, q, ⟨subset_closure ⟨hqball, hqK⟩, hqK⟩, hqR⟩
      exact hqμ.trans (measure_mono (singleton_subset_iff.mpr ⟨hqball, hqK⟩))

/-- Pair version of `exists_measurableSet_compactClosedWitness` for two-turn reachable sets
over compact line-parameter boxes `K₁, K₂ ⊆ X`. -/
theorem exists_measurableSet_compactClosedWitnessPair {X Z : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {R : Set ((X × X) × Z)} (hR : IsClosed R) :
    ∃ E : Set (Measure X × Z), MeasurableSet E ∧
      ∀ (μ : Measure X) (z : Z), μ K₁ < ∞ → μ K₂ < ∞ →
        ((μ, z) ∈ E ↔ ∃ q₁ ∈ K₁, ∃ q₂ ∈ K₂, 1 ≤ μ {q₁} ∧ 1 ≤ μ {q₂} ∧ ((q₁, q₂), z) ∈ R) := by
  classical
  have hr_pos : ∀ n : ℕ, (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := fun _ ↦ by positivity
  have hcov₁ : ∀ n : ℕ, ∃ F₁ : Finset X,
      K₁ ⊆ ⋃ x ∈ F₁, Metric.ball x (1 / (2 * ((n : ℝ) + 1))) := by
    intro n
    obtain ⟨b', _, hb'_fin, hb'_cov⟩ := hK₁.elim_finite_subcover_image
      (b := K₁) (c := fun x ↦ Metric.ball x (1 / (2 * ((n : ℝ) + 1))))
      (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self (hr_pos n)))
    exact ⟨hb'_fin.toFinset, by simpa [hb'_fin.mem_toFinset] using hb'_cov⟩
  have hcov₂ : ∀ n : ℕ, ∃ F₂ : Finset X,
      K₂ ⊆ ⋃ x ∈ F₂, Metric.ball x (1 / (2 * ((n : ℝ) + 1))) := by
    intro n
    obtain ⟨b', _, hb'_fin, hb'_cov⟩ := hK₂.elim_finite_subcover_image
      (b := K₂) (c := fun x ↦ Metric.ball x (1 / (2 * ((n : ℝ) + 1))))
      (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ mem_biUnion hx (Metric.mem_ball_self (hr_pos n)))
    exact ⟨hb'_fin.toFinset, by simpa [hb'_fin.mem_toFinset] using hb'_cov⟩
  choose F₁ hF₁_cov using hcov₁
  choose F₂ hF₂_cov using hcov₂
  let cell₁ (n : ℕ) (x : X) : Set X := Metric.ball x (1 / (2 * ((n : ℝ) + 1))) ∩ K₁
  let cell₂ (n : ℕ) (x : X) : Set X := Metric.ball x (1 / (2 * ((n : ℝ) + 1))) ∩ K₂
  let clos₁ (n : ℕ) (x : X) : Set X := closure (cell₁ n x) ∩ K₁
  let clos₂ (n : ℕ) (x : X) : Set X := closure (cell₂ n x) ∩ K₂
  let E : Set (Measure X × Z) :=
    ⋂ n : ℕ, ⋃ p ∈ (F₁ n).product (F₂ n),
      {μ : Measure X | 1 ≤ μ (cell₁ n p.1) ∧ 1 ≤ μ (cell₂ n p.2)} ×ˢ
        {z : Z | ∃ q₁ ∈ clos₁ n p.1, ∃ q₂ ∈ clos₂ n p.2, ((q₁, q₂), z) ∈ R}
  refine ⟨E, ?_, ?_⟩
  · refine MeasurableSet.iInter fun n ↦
      Finset.measurableSet_biUnion ((F₁ n).product (F₂ n)) fun p _ ↦ ?_
    have hc₁ : MeasurableSet (cell₁ n p.1) := measurableSet_ball.inter hK₁.isClosed.measurableSet
    have hc₂ : MeasurableSet (cell₂ n p.2) := measurableSet_ball.inter hK₂.isClosed.measurableSet
    have hm1 : MeasurableSet {μ : Measure X | 1 ≤ μ (cell₁ n p.1) ∧ 1 ≤ μ (cell₂ n p.2)} :=
      (measurableSet_le measurable_const (Measure.measurable_coe hc₁)).inter
        (measurableSet_le measurable_const (Measure.measurable_coe hc₂))
    have hcomp₁ : IsCompact (clos₁ n p.1) :=
      hK₁.of_isClosed_subset (isClosed_closure.inter hK₁.isClosed) inter_subset_right
    have hcomp₂ : IsCompact (clos₂ n p.2) :=
      hK₂.of_isClosed_subset (isClosed_closure.inter hK₂.isClosed) inter_subset_right
    have hm2 : MeasurableSet
        {z : Z | ∃ q₁ ∈ clos₁ n p.1, ∃ q₂ ∈ clos₂ n p.2, ((q₁, q₂), z) ∈ R} := by
      have : CompactSpace (clos₁ n p.1 ×ˢ clos₂ n p.2) :=
        isCompact_iff_compactSpace.mp (hcomp₁.prod hcomp₂)
      let R' : Set ((clos₁ n p.1 ×ˢ clos₂ n p.2) × Z) :=
        (fun u : (clos₁ n p.1 ×ˢ clos₂ n p.2) × Z ↦ ((u.1 : X × X), u.2)) ⁻¹' R
      have hR' : IsClosed R' := hR.preimage (continuous_subtype_val.prodMap continuous_id)
      have himg :
          Prod.snd '' R' =
            {z : Z | ∃ q₁ ∈ clos₁ n p.1, ∃ q₂ ∈ clos₂ n p.2, ((q₁, q₂), z) ∈ R} := by
        ext z
        simp only [mem_image, mem_preimage, Prod.exists, Subtype.exists, mem_prod, mem_ofPred_eq,
          R']
        constructor
        · rintro ⟨q₁, q₂, ⟨h1, h2⟩, _z', hRqz, rfl⟩; exact ⟨q₁, h1, q₂, h2, hRqz⟩
        · rintro ⟨q₁, h1, q₂, h2, hRqz⟩; exact ⟨q₁, q₂, ⟨h1, h2⟩, z, hRqz, rfl⟩
      rw [← himg]
      exact (isClosedMap_snd_of_compactSpace _ hR').measurableSet
    exact hm1.prod hm2
  · intro μ z hμK₁ hμK₂
    constructor
    · intro hzE
      simp only [E, mem_iInter, mem_iUnion, mem_prod, mem_ofPred_eq] at hzE
      choose p_n hp_mem hp_meas q₁_n hq₁_mem q₂_n hq₂_mem hp_R using hzE
      obtain ⟨⟨q₁Star, q₂Star⟩, ⟨hq₁Star, hq₂Star⟩, φ, hφ_mono, hφ_tend⟩ :=
        (hK₁.prod hK₂).isSeqCompact (fun n ↦ mk_mem_prod (hq₁_mem n).2 (hq₂_mem n).2)
      have hφ_tend₁ : Tendsto (fun k ↦ q₁_n (φ k)) atTop (𝓝 q₁Star) :=
        (continuous_fst.tendsto _).comp hφ_tend
      have hφ_tend₂ : Tendsto (fun k ↦ q₂_n (φ k)) atTop (𝓝 q₂Star) :=
        (continuous_snd.tendsto _).comp hφ_tend
      refine ⟨q₁Star, hq₁Star, q₂Star, hq₂Star, ?_, ?_, ?_⟩
      · exact atom_of_ball_subseq hμK₁ hq₁Star hφ_mono hφ_tend₁
          (fun n ↦ (hp_meas n).1) (fun n ↦ (hq₁_mem n).1)
      · exact atom_of_ball_subseq hμK₂ hq₂Star hφ_mono hφ_tend₂
          (fun n ↦ (hp_meas n).2) (fun n ↦ (hq₂_mem n).1)
      · have hseq_R : Tendsto (fun k ↦ ((q₁_n (φ k), q₂_n (φ k)), z)) atTop
            (𝓝 ((q₁Star, q₂Star), z)) :=
          Tendsto.prodMk_nhds (Tendsto.prodMk_nhds hφ_tend₁ hφ_tend₂) tendsto_const_nhds
        exact hR.mem_of_tendsto hseq_R (Eventually.of_forall fun k ↦ hp_R (φ k))
    · rintro ⟨q₁, hq₁, q₂, hq₂, hμ₁, hμ₂, hRqz⟩
      simp only [E, mem_iInter, mem_iUnion, mem_prod, mem_ofPred_eq]
      intro n
      have h1 := hF₁_cov n hq₁
      have h2 := hF₂_cov n hq₂
      simp only [mem_iUnion, exists_prop] at h1 h2
      obtain ⟨x₁, hx₁, hqb₁⟩ := h1
      obtain ⟨x₂, hx₂, hqb₂⟩ := h2
      refine ⟨(x₁, x₂), Finset.mem_product.mpr ⟨hx₁, hx₂⟩, ?_,
        q₁, ⟨subset_closure ⟨hqb₁, hq₁⟩, hq₁⟩, q₂, ⟨subset_closure ⟨hqb₂, hq₂⟩, hq₂⟩, hRqz⟩
      exact ⟨hμ₁.trans (measure_mono (singleton_subset_iff.mpr ⟨hqb₁, hq₁⟩)),
        hμ₂.trans (measure_mono (singleton_subset_iff.mpr ⟨hqb₂, hq₂⟩))⟩

end Papers.arxiv_2411_16441
