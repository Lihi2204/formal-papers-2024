module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nascimento, R. Sanchis, D. Ungaretti,
   "Percolation with random one-dimensional reinforcements", arXiv:2406.08614,
   https://arxiv.org/abs/2406.08614, DOI: https://doi.org/10.1016/j.spa.2025.104704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2406_08614.Defs
public import Papers.arxiv_2406_08614.ImprovedMoment
public import Papers.arxiv_2406_08614.OverlapCones
import PaperLib.Probability.Percolation.CorrelationInequality
import PaperLib.Probability.Percolation.PhaseDichotomy
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.MeasuredSets
/-!
# The Overlap Model: Annealed Ergodicity, Theorem 1, and Cylinder Corollary (`arxiv-2406.08614`)
Proof of Theorem 1 via annealed
uniform edge coupling and vertical-shift ergodicity, together with the Szabó–Valesin
ladder-graph cylinder corollary (Remark 1) and concrete `[Nontrivial]` witnesses.
## Main declarations
- **Theorem 1**:
  `inhomBondTheta_overlap_eq_zero_ae_of_integrable`, `inhomBondTheta_overlap_eq_zero_ae_iff`.
- **Remark 1 (Szabó–Valesin cylinder conjecture on quasi-transitive graphs)**:
  `inhomBondTheta_cylinder_eq_zero_of_lt_bondCritProb`,
  `bondCritProb_le_inhomCritProbCurve_cylinder`,
  `inhomCritProbCurve_cylinder_eq_bondCritProb`.
- **Nontrivial witnesses**: `exists_nontrivial_overlapGoodEnv_witness`,
  `exists_nontrivial_not_overlapGoodEnv_witness`.
## Source correspondence
- `main.tex`: `\label{teo:overlap}`,
  `\label{eq:teo_first_moment}` (`inhomBondTheta_overlap_eq_zero_ae_of_integrable`,
  `inhomBondTheta_overlap_eq_zero_ae_iff`); Remark 1
      (`inhomBondTheta_cylinder_eq_zero_of_lt_bondCritProb`,
  `bondCritProb_le_inhomCritProbCurve_cylinder`, `inhomCritProbCurve_cylinder_eq_bondCritProb`).
## Formalization notes
- Lines 626–629: the ergodic blockade argument shifts the joint event `{Λ ∈ A} ∩ D` so that
  shifted cones contain the shifted tail boxes on both sides of the origin.
- Remark 1 (line 349): Overlap domination yields `p_c(G □ ℤ) ≤ p_c^{(F × ℤ)}(q)` for all
  `q ∈ [0, 1)` (`bondCritProb_le_inhomCritProbCurve_cylinder`) and exact equality
  `p_c^{(F × ℤ)}(q) = p_c(G □ ℤ)` for supercritical reinforced `q ∈ (p_c(G □ ℤ), 1)`
  (`inhomCritProbCurve_cylinder_eq_bondCritProb`).
## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2406_08614
open MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped ENNReal Topology symmDiff unitInterval
/-! ### 4. Annealed Uniform Coupling, Vertical-Shift Ergodicity, and Theorem 1 -/
section AnnealedErgodicityAndTheorem1
private noncomputable def uniformEdgeMeasure (E : Type*) : Measure (E → unitInterval) :=
  Measure.infinitePi fun _ : E ↦ (volume : Measure unitInterval)
private instance instIsProbabilityMeasureUniformEdgeMeasure (E : Type*) :
    IsProbabilityMeasure (uniformEdgeMeasure E) := by
  dsimp [uniformEdgeMeasure]; infer_instance
private lemma measurable_bool_of_true_set {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Bool}
    (hf : MeasurableSet {ω | f ω = true}) : Measurable f := fun s _ ↦ by
  by_cases ht : true ∈ s <;> by_cases hf' : false ∈ s
  · rw [show f ⁻¹' s = Set.univ by ext ω; cases h : f ω <;> simp [h, ht, hf']]; exact .univ
  · rw [show f ⁻¹' s = {ω | f ω = true} by ext ω; cases h : f ω <;> simp [h, ht, hf']]; exact hf
  · rw [show f ⁻¹' s = {ω | f ω = true}ᶜ by ext ω; cases h : f ω <;> simp [h, ht, hf']]
    exact hf.compl
  · rw [show f ⁻¹' s = ∅ by ext ω; cases h : f ω <;> simp [h, ht, hf']]; exact .empty
private lemma measurable_decide_le (r : unitInterval) :
    Measurable (fun u : unitInterval ↦ decide (u ≤ r)) :=
  measurable_bool_of_true_set (by
    rw [show {u : unitInterval | decide (u ≤ r) = true} = Set.Iic r by ext u; simp]
    exact measurableSet_Iic)
private lemma map_decide_le_volume (r : unitInterval) :
    (volume : Measure unitInterval).map (fun u : unitInterval ↦ decide (u ≤ r)) =
      bernoulliMeasure true false r := by
  have hm := measurable_decide_le r
  refine eq_bernoulliMeasure
    (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_) (fun s hs ht hf ↦ ?_)
  · rw [Measure.map_apply hm hs, show (fun u : unitInterval ↦ decide (u ≤ r)) ⁻¹' s = Set.univ by
      ext u; by_cases h : u ≤ r <;> simp [h, ht, hf], measure_univ]
  · rw [Measure.map_apply hm hs, show (fun u : unitInterval ↦ decide (u ≤ r)) ⁻¹' s = Set.Iic r by
      ext u; by_cases h : u ≤ r <;> simp [h, ht, hf], unitInterval.volume_Iic,
      ENNReal.ofReal_eq_coe_nnreal r.2.1]; rfl
  · rw [Measure.map_apply hm hs, show (fun u : unitInterval ↦ decide (u ≤ r)) ⁻¹' s = Set.Ioi r by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioi, ← not_le]
      by_cases h : u ≤ r <;> simp [h, ht, hf], unitInterval.volume_Ioi]
    change ENNReal.ofReal (unitInterval.symm r : ℝ) = _
    rw [ENNReal.ofReal_eq_coe_nnreal (unitInterval.nonneg (unitInterval.symm r))]; rfl
  · rw [Measure.map_apply hm hs, show (fun u : unitInterval ↦ decide (u ≤ r)) ⁻¹' s = ∅ by
      ext u; by_cases h : u ≤ r <;> simp [h, ht, hf], measure_empty]
private noncomputable def thresholdBondConfig {E : Type*} (prof : E → unitInterval)
    (U : E → unitInterval) : E → Bool := fun e ↦ decide (U e ≤ prof e)
private lemma map_thresholdBondConfig_uniformEdgeMeasure {E : Type*} (prof : E → unitInterval) :
    (uniformEdgeMeasure E).map (thresholdBondConfig prof) = bernoulliProdMeasure prof := by
  change (Measure.infinitePi fun _ : E ↦ (volume : Measure unitInterval)).map
    (fun U e ↦ decide (U e ≤ prof e)) = _
  rw [Measure.infinitePi_map_pi (μ := fun _ : E ↦ (volume : Measure unitInterval))
      (fun e ↦ measurable_decide_le (prof e)), bernoulliProdMeasure_def]
  congr 1; funext e; exact map_decide_le_volume (prof e)
private noncomputable def annealedConfig {V : Type*} (G : SimpleGraph V) (o : V)
    (p q : unitInterval) (ω : (ℤ → ℕ+) × ((G □ hasse ℤ).edgeSet → unitInterval)) :
    (G □ hasse ℤ).edgeSet → Bool :=
  thresholdBondConfig (inhomBondProfile (G □ hasse ℤ) (overlapRegion G o ω.1) p q) ω.2
private lemma measurable_annealedConfig {V : Type*} (G : SimpleGraph V) (o : V)
    (p q : unitInterval) : Measurable (annealedConfig G o p q) := by
  have hmem_meas : ∀ u : V × ℤ, MeasurableSet {Λ : ℤ → ℕ+ | u ∈ overlapRegion G o Λ} :=
    fun ⟨v, z⟩ ↦ by
      rw [show {Λ : ℤ → ℕ+ | (v, z) ∈ overlapRegion G o Λ} =
          ⋃ m : ℤ, (fun Λ : ℤ → ℕ+ ↦ Λ m) ⁻¹' {k : ℕ+ | (v, z) ∈ box G o m (k : ℝ)} by
        ext Λ; simp [mem_overlapRegion, overlapBox_def]]
      exact MeasurableSet.iUnion fun m ↦ MeasurableSet.preimage .of_discrete (measurable_pi_apply m)
  refine Measurable.of_eval fun e ↦ measurable_bool_of_true_set ?_
  let A_e : Set (ℤ → ℕ+) := {Λ | edgeInRegion (overlapRegion G o Λ) e}
  have hmA : MeasurableSet A_e := by
    change MeasurableSet {Λ : ℤ → ℕ+ | edgeInRegion (overlapRegion G o Λ) e}
    rcases e with ⟨e_val, he_mem⟩
    refine Sym2.ind (fun u₁ u₂ hu ↦ ?_) e_val he_mem
    rw [show {Λ : ℤ → ℕ+ | edgeInRegion (overlapRegion G o Λ) ⟨s(u₁, u₂), hu⟩} =
        {Λ | u₁ ∈ overlapRegion G o Λ} ∩ {Λ | u₂ ∈ overlapRegion G o Λ} by
      ext Λ; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, edgeInRegion_mk]]
    exact (hmem_meas u₁).inter (hmem_meas u₂)
  rw [show {ω : (ℤ → ℕ+) × ((G □ hasse ℤ).edgeSet → unitInterval) |
      annealedConfig G o p q ω e = true} =
      ((Prod.fst ⁻¹' A_e) ∩ (Prod.snd ⁻¹' ((fun U ↦ U e) ⁻¹' Set.Iic q))) ∪
      ((Prod.fst ⁻¹' A_eᶜ) ∩ (Prod.snd ⁻¹' ((fun U ↦ U e) ⁻¹' Set.Iic p))) by
    ext ⟨Λ, U⟩; simp only [annealedConfig, thresholdBondConfig, decide_eq_true_eq,
      Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_Iic]
    by_cases he : Λ ∈ A_e
    · rw [inhomBondProfile_of_mem (G □ hasse ℤ) he]; simp [he]
    · rw [inhomBondProfile_of_notMem (G □ hasse ℤ) he]; simp [he]]
  exact ((hmA.preimage measurable_fst).inter
      ((measurableSet_Iic.preimage (measurable_pi_apply e)).preimage measurable_snd)).union
    ((hmA.compl.preimage measurable_fst).inter
      ((measurableSet_Iic.preimage (measurable_pi_apply e)).preimage measurable_snd))
private def annealedShift {V : Type*} (G : SimpleGraph V) (k : ℤ) :
    ((ℤ → ℕ+) × ((G □ hasse ℤ).edgeSet → unitInterval)) ≃ᵐ
      ((ℤ → ℕ+) × ((G □ hasse ℤ).edgeSet → unitInterval)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ ℕ+) (Equiv.addRight (-k))).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ : (G □ hasse ℤ).edgeSet ↦ unitInterval)
      (verticalShiftIso G (-k)).mapEdgeSet)
private lemma annealedShift_fst {V : Type*} (G : SimpleGraph V) (k : ℤ)
    (ω : (ℤ → ℕ+) × ((G □ hasse ℤ).edgeSet → unitInterval)) (n : ℤ) :
    (annealedShift G k ω).1 n = ω.1 (n + k) := by
  change (MeasurableEquiv.piCongrLeft (fun _ : ℤ ↦ ℕ+) (Equiv.addRight (-k)) ω.1) n = ω.1 (n + k)
  rw [MeasurableEquiv.coe_piCongrLeft]
  have h := Equiv.piCongrLeft_apply_apply (fun _ : ℤ ↦ ℕ+) (Equiv.addRight (-k)) ω.1 (n + k)
  rwa [show Equiv.addRight (-k) (n + k) = n from add_neg_cancel_right n k] at h
private lemma annealedShift_snd {V : Type*} (G : SimpleGraph V) (k : ℤ)
    (ω : (ℤ → ℕ+) × ((G □ hasse ℤ).edgeSet → unitInterval)) (e : (G □ hasse ℤ).edgeSet) :
    (annealedShift G k ω).2 e = ω.2 ((verticalShiftIso G k).mapEdgeSet e) := by
  change (MeasurableEquiv.piCongrLeft (fun _ : (G □ hasse ℤ).edgeSet ↦ unitInterval)
    (verticalShiftIso G (-k)).mapEdgeSet ω.2) e = _
  rw [MeasurableEquiv.coe_piCongrLeft]
  have h := Equiv.piCongrLeft_apply_apply (fun _ : (G □ hasse ℤ).edgeSet ↦ unitInterval)
    (verticalShiftIso G (-k)).mapEdgeSet ω.2 ((verticalShiftIso G k).mapEdgeSet e)
  rwa [show (verticalShiftIso G (-k)).mapEdgeSet ((verticalShiftIso G k).mapEdgeSet e) = e from by
    rw [← verticalShiftIso_symm]; exact (verticalShiftIso G k).mapEdgeSet.symm_apply_apply e] at h
private lemma mapEdgeSet_verticalShiftIso_add {V : Type*} (G : SimpleGraph V) (k₁ k₂ : ℤ)
    (e : (G □ hasse ℤ).edgeSet) :
    (verticalShiftIso G k₂).mapEdgeSet ((verticalShiftIso G k₁).mapEdgeSet e) =
      (verticalShiftIso G (k₁ + k₂)).mapEdgeSet e := by
  rcases e with ⟨e_val, _⟩; refine Subtype.ext ?_
  change Sym2.map (verticalShiftIso G k₂) (Sym2.map (verticalShiftIso G k₁) e_val) =
    Sym2.map (verticalShiftIso G (k₁ + k₂)) e_val
  rw [Sym2.map_map]; exact Sym2.map_congr fun ⟨_, z⟩ _ ↦ Prod.ext rfl (add_assoc z k₁ k₂)
private lemma annealedShift_iterate {V : Type*} (G : SimpleGraph V) (k : ℤ) (m : ℕ) :
    ((annealedShift G k : _ → _)^[m]) = annealedShift G ((m : ℤ) * k) := by
  induction m with
  | zero =>
    funext ⟨Λ, U⟩; refine Prod.ext (funext fun n ↦ by simp [annealedShift_fst]) (funext fun e ↦ ?_)
    simp only [Function.iterate_zero, id_eq, annealedShift_snd]
    congr 1; rw [show ((0 : ℕ) : ℤ) * k = 0 by simp, verticalShiftIso_zero]; ext1; simp
  | succ m ih =>
    rw [Function.iterate_succ', ih]; funext ⟨Λ, U⟩
    refine Prod.ext (funext fun n ↦ ?_) (funext fun e ↦ ?_)
    · simp only [Function.comp_apply, annealedShift_fst, Nat.cast_succ]; ring_nf
    · simp only [Function.comp_apply, annealedShift_snd, mapEdgeSet_verticalShiftIso_add]
      rw [show k + (m : ℤ) * k = ((m + 1 : ℕ) : ℤ) * k by push_cast; ring]
private lemma measurePreserving_annealedShift {V : Type*} (G : SimpleGraph V) (k : ℤ)
    (μ : Measure ℕ+) [IsProbabilityMeasure μ] :
    MeasurePreserving (annealedShift G k)
      ((envMeasure μ).prod (uniformEdgeMeasure (G □ hasse ℤ).edgeSet))
      ((envMeasure μ).prod (uniformEdgeMeasure (G □ hasse ℤ).edgeSet)) :=
  MeasurePreserving.prod
    ⟨(MeasurableEquiv.piCongrLeft _ _).measurable, by
      rw [envMeasure_def]
      exact Measure.infinitePi_map_piCongrLeft (fun _ : ℤ ↦ μ) (Equiv.addRight (-k))⟩
    ⟨(MeasurableEquiv.piCongrLeft _ _).measurable, by
      dsimp only [uniformEdgeMeasure]
      exact Measure.infinitePi_map_piCongrLeft
        (fun _ : (G □ hasse ℤ).edgeSet ↦ (volume : Measure unitInterval))
        (verticalShiftIso G (-k)).mapEdgeSet⟩
private def annealedCylinderRing (E : Type*) :
    Set (Set ((ℤ → ℕ+) × (E → unitInterval))) :=
  {C | ∃ (F₁ : Finset ℤ) (F₂ : Finset E)
    (B : Set ((↥(F₁ : Set ℤ) → ℕ+) × (↥(F₂ : Set E) → unitInterval))),
    MeasurableSet B ∧
      C = (fun ω : (ℤ → ℕ+) × (E → unitInterval) ↦
        ((F₁ : Set ℤ).domRestrict ω.1, (F₂ : Set E).domRestrict ω.2)) ⁻¹' B}
private lemma isSetRing_annealedCylinderRing (E : Type*) :
    IsSetRing (annealedCylinderRing E) := by
  classical
  have hstep : ∀ {F₁ G₁ : Finset ℤ} {F₂ G₂ : Finset E}
      {B : Set ((↥(F₁ : Set ℤ) → ℕ+) × (↥(F₂ : Set E) → unitInterval))}
      {D : Set ((↥(G₁ : Set ℤ) → ℕ+) × (↥(G₂ : Set E) → unitInterval))}
      (_ : MeasurableSet B) (_ : MeasurableSet D),
      ∃ (B' D' : Set ((↥((F₁ ∪ G₁ : Finset ℤ) : Set ℤ) → ℕ+) ×
          (↥((F₂ ∪ G₂ : Finset E) : Set E) → unitInterval))),
        MeasurableSet B' ∧ MeasurableSet D' ∧
        (fun ω : (ℤ → ℕ+) × (E → unitInterval) ↦
          ((F₁ : Set ℤ).domRestrict ω.1, (F₂ : Set E).domRestrict ω.2)) ⁻¹' B =
          (fun ω ↦ (((F₁ ∪ G₁ : Finset ℤ) : Set ℤ).domRestrict ω.1,
            ((F₂ ∪ G₂ : Finset E) : Set E).domRestrict ω.2)) ⁻¹' B' ∧
        (fun ω : (ℤ → ℕ+) × (E → unitInterval) ↦
          ((G₁ : Set ℤ).domRestrict ω.1, (G₂ : Set E).domRestrict ω.2)) ⁻¹' D =
          (fun ω ↦ (((F₁ ∪ G₁ : Finset ℤ) : Set ℤ).domRestrict ω.1,
            ((F₂ ∪ G₂ : Finset E) : Set E).domRestrict ω.2)) ⁻¹' D' := by
    intro F₁ G₁ F₂ G₂ B D hmB hmD
    let r₁ : (↥((F₁ ∪ G₁ : Finset ℤ) : Set ℤ) → ℕ+) ×
        (↥((F₂ ∪ G₂ : Finset E) : Set E) → unitInterval) →
        (↥(F₁ : Set ℤ) → ℕ+) × (↥(F₂ : Set E) → unitInterval) :=
      fun p ↦ (fun i ↦ p.1 ⟨i.1, Finset.mem_coe.mpr (Finset.mem_union_left G₁ i.2)⟩,
        fun e ↦ p.2 ⟨e.1, Finset.mem_coe.mpr (Finset.mem_union_left G₂ e.2)⟩)
    let r₂ : (↥((F₁ ∪ G₁ : Finset ℤ) : Set ℤ) → ℕ+) ×
        (↥((F₂ ∪ G₂ : Finset E) : Set E) → unitInterval) →
        (↥(G₁ : Set ℤ) → ℕ+) × (↥(G₂ : Set E) → unitInterval) :=
      fun p ↦ (fun i ↦ p.1 ⟨i.1, Finset.mem_coe.mpr (Finset.mem_union_right F₁ i.2)⟩,
        fun e ↦ p.2 ⟨e.1, Finset.mem_coe.mpr (Finset.mem_union_right F₂ e.2)⟩)
    exact ⟨r₁ ⁻¹' B, r₂ ⁻¹' D,
      hmB.preimage (((Measurable.of_eval fun _ ↦ measurable_pi_apply _).comp measurable_fst).prodMk
        ((Measurable.of_eval fun _ ↦ measurable_pi_apply _).comp measurable_snd)),
      hmD.preimage (((Measurable.of_eval fun _ ↦ measurable_pi_apply _).comp measurable_fst).prodMk
        ((Measurable.of_eval fun _ ↦ measurable_pi_apply _).comp measurable_snd)), rfl, rfl⟩
  refine ⟨⟨∅, ∅, ∅, .empty, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨F₁, F₂, B, hmB, rfl⟩ ⟨G₁, G₂, D, hmD, rfl⟩
    obtain ⟨B', D', hmB', hmD', hB', hD'⟩ := hstep hmB hmD
    exact ⟨F₁ ∪ G₁, F₂ ∪ G₂, B' ∪ D', hmB'.union hmD', by rw [hB', hD']; rfl⟩
  · rintro _ _ ⟨F₁, F₂, B, hmB, rfl⟩ ⟨G₁, G₂, D, hmD, rfl⟩
    obtain ⟨B', D', hmB', hmD', hB', hD'⟩ := hstep hmB hmD
    exact ⟨F₁ ∪ G₁, F₂ ∪ G₂, B' \ D', hmB'.diff hmD', by rw [hB', hD']; rfl⟩
private lemma measurableSpace_annealed_eq_generateFrom (E : Type*) :
    (Prod.instMeasurableSpace : MeasurableSpace ((ℤ → ℕ+) × (E → unitInterval))) =
      MeasurableSpace.generateFrom (annealedCylinderRing E) := by
  refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
  · rw [MeasurableSpace.comap_le_iff_le_map]; refine iSup_le fun z _ ⟨A, hmA, hA⟩ ↦ ?_
    change MeasurableSet[MeasurableSpace.generateFrom (annealedCylinderRing E)] (Prod.fst ⁻¹' _)
    rw [← hA]; exact MeasurableSpace.measurableSet_generateFrom
      ⟨{z}, ∅, (fun p ↦ p.1 ⟨z, Finset.mem_singleton_self z⟩) ⁻¹' A,
        hmA.preimage ((measurable_pi_apply _).comp measurable_fst), rfl⟩
  · rw [MeasurableSpace.comap_le_iff_le_map]; refine iSup_le fun e _ ⟨A, hmA, hA⟩ ↦ ?_
    change MeasurableSet[MeasurableSpace.generateFrom (annealedCylinderRing E)] (Prod.snd ⁻¹' _)
    rw [← hA]; exact MeasurableSpace.measurableSet_generateFrom
      ⟨∅, {e}, (fun p ↦ p.2 ⟨e, Finset.mem_singleton_self e⟩) ⁻¹' A,
        hmA.preimage ((measurable_pi_apply _).comp measurable_snd), rfl⟩
  · rintro _ ⟨F₁, F₂, B, hmB, rfl⟩
    exact hmB.preimage (((Set.measurable_restrict (F₁ : Set ℤ)).comp measurable_fst).prodMk
      ((Set.measurable_restrict (F₂ : Set E)).comp measurable_snd))
private lemma exists_disjoint_annealed_finset {V : Type*} (G : SimpleGraph V) (F₁ : Finset ℤ)
    (F₂ : Finset (G □ hasse ℤ).edgeSet) :
    ∃ m : ℕ, 1 ≤ m ∧
      Disjoint (F₁ : Set ℤ) ((fun z ↦ z + (m : ℤ)) '' (F₁ : Set ℤ)) ∧
      Disjoint (F₂ : Set (G □ hasse ℤ).edgeSet)
        ((verticalShiftIso G (m : ℤ)).mapEdgeSet '' (F₂ : Set (G □ hasse ℤ).edgeSet)) := by
  classical
  let M₁ : ℕ := F₁.sup Int.natAbs
  let M₂ : ℕ := F₂.sup fun e ↦ e.1.toFinset.sup fun u ↦ u.2.natAbs
  let m : ℕ := 2 * max M₁ M₂ + 1
  have hle₁ : ∀ z ∈ F₁, |z| ≤ ((max M₁ M₂ : ℕ) : ℤ) := fun z hz ↦ by
    simpa [Int.natCast_natAbs] using
      Int.ofNat_le.mpr ((Finset.le_sup (f := Int.natAbs) hz).trans (le_max_left M₁ M₂))
  have hle₂ : ∀ e ∈ F₂, ∀ u ∈ e.1, |u.2| ≤ ((max M₁ M₂ : ℕ) : ℤ) := fun e he u hu ↦ by
    simpa [Int.natCast_natAbs] using Int.ofNat_le.mpr
      (((Finset.le_sup (f := fun v : V × ℤ ↦ v.2.natAbs) (Sym2.mem_toFinset.mpr hu)).trans
        (Finset.le_sup (f := fun g : (G □ hasse ℤ).edgeSet ↦
          g.1.toFinset.sup fun v ↦ v.2.natAbs) he)).trans (le_max_right M₁ M₂))
  refine ⟨m, by omega, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun z hzF ⟨z', hz'F, hEq⟩ ↦ ?_
    have := abs_le.mp (hle₁ z' hz'F); have hz2 := abs_le.mp (hEq ▸ hle₁ z hzF)
    dsimp only [m] at hz2; push_cast at hz2; omega
  · refine Set.disjoint_left.mpr fun e heF ⟨e', he'F, hEq⟩ ↦ ?_
    obtain ⟨u, hu⟩ : ∃ u, u ∈ e'.1 := Sym2.ind (fun a _ ↦ ⟨a, Sym2.mem_mk_left a _⟩) e'.1
    have := abs_le.mp (hle₂ e' he'F u hu)
    have hu2 := abs_le.mp (hle₂ e heF (u.1, u.2 + (m : ℤ))
      (by rw [← congrArg Subtype.val hEq]; exact Sym2.mem_map.mpr ⟨u, hu, rfl⟩))
    dsimp only [m] at hu2; push_cast at hu2; omega
private lemma map_swapProdMid {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    [IsProbabilityMeasure μC] [IsProbabilityMeasure μD] :
    ((μA.prod μB).prod (μC.prod μD)).map
      (fun x : (A × B) × (C × D) ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))) =
      (μA.prod μC).prod (μB.prod μD) :=
  ((((measurePreserving_prodAssoc μA μC (μB.prod μD)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μA).prod ((measurePreserving_prodAssoc μC μB μD).comp
      ((Measure.measurePreserving_swap (μ := μB) (ν := μC) |>.prod (MeasurePreserving.id μD)).comp
        ((measurePreserving_prodAssoc μB μC μD).symm MeasurableEquiv.prodAssoc)))).comp
      (measurePreserving_prodAssoc μA μB (μC.prod μD))))).map_eq
private lemma annealed_inter_shift_eq_mul_of_mem_ring {V : Type*} (G : SimpleGraph V)
    (μ : Measure ℕ+) [IsProbabilityMeasure μ]
    {C : Set ((ℤ → ℕ+) × ((G □ hasse ℤ).edgeSet → unitInterval))}
    (hC : C ∈ annealedCylinderRing (G □ hasse ℤ).edgeSet) :
    let P := (envMeasure μ).prod (uniformEdgeMeasure (G □ hasse ℤ).edgeSet)
    ∃ m : ℕ, P (C ∩ ((annealedShift G 1 : _ → _)^[m]) ⁻¹' C) = P C * P C := by
  intro P; obtain ⟨F₁, F₂, B, hmB, rfl⟩ := hC
  obtain ⟨m, _, hdisj₁, hdisj₂⟩ := exists_disjoint_annealed_finset G F₁ F₂
  let S₁ : Set ℤ := (F₁ : Set ℤ); let T₁ : Set ℤ := (fun z ↦ z + (m : ℤ)) '' S₁
  let S₂ : Set (G □ hasse ℤ).edgeSet := (F₂ : Set (G □ hasse ℤ).edgeSet)
  let T₂ : Set (G □ hasse ℤ).edgeSet := (verticalShiftIso G (m : ℤ)).mapEdgeSet '' S₂
  let resS : (ℤ → ℕ+) × ((G □ hasse ℤ).edgeSet → unitInterval) →
      (↥(F₁ : Set ℤ) → ℕ+) × (↥(F₂ : Set (G □ hasse ℤ).edgeSet) → unitInterval) :=
    fun ω ↦ ((F₁ : Set ℤ).domRestrict ω.1, (F₂ : Set (G □ hasse ℤ).edgeSet).domRestrict ω.2)
  let resT : (ℤ → ℕ+) × ((G □ hasse ℤ).edgeSet → unitInterval) →
      (T₁ → ℕ+) × (T₂ → unitInterval) := fun ω ↦ (T₁.domRestrict ω.1, T₂.domRestrict ω.2)
  let gT : (T₁ → ℕ+) × (T₂ → unitInterval) →
      (↥(F₁ : Set ℤ) → ℕ+) × (↥(F₂ : Set (G □ hasse ℤ).edgeSet) → unitInterval) :=
    fun p ↦ (fun z ↦ p.1 ⟨z.1 + (m : ℤ), ⟨z.1, z.2, rfl⟩⟩,
      fun e ↦ p.2 ⟨(verticalShiftIso G (m : ℤ)).mapEdgeSet e.1, ⟨e.1, e.2, rfl⟩⟩)
  have hmgT : Measurable gT :=
    ((Measurable.of_eval fun _ ↦ measurable_pi_apply _).comp measurable_fst).prodMk
      ((Measurable.of_eval fun _ ↦ measurable_pi_apply _).comp measurable_snd)
  have hpre : ((annealedShift G 1 : _ → _)^[m]) ⁻¹' (resS ⁻¹' B) = resT ⁻¹' (gT ⁻¹' B) := by
    rw [annealedShift_iterate, mul_one]; ext ω; simp only [Set.mem_preimage, resS, resT, gT]
    have h1 : (F₁ : Set ℤ).domRestrict (annealedShift G (m : ℤ) ω).1 =
        fun z ↦ ω.1 (z.1 + (m : ℤ)) := funext fun z ↦ annealedShift_fst G (m : ℤ) ω z.1
    have h2 : (F₂ : Set (G □ hasse ℤ).edgeSet).domRestrict (annealedShift G (m : ℤ) ω).2 =
        fun e ↦ ω.2 ((verticalShiftIso G (m : ℤ)).mapEdgeSet e.1) :=
      funext fun e ↦ annealedShift_snd G (m : ℤ) ω e.1
    rw [h1, h2]; rfl
  have hm_resS : Measurable resS := ((Set.measurable_restrict S₁).comp measurable_fst).prodMk
    ((Set.measurable_restrict S₂).comp measurable_snd)
  have hm_resT : Measurable resT := ((Set.measurable_restrict T₁).comp measurable_fst).prodMk
    ((Set.measurable_restrict T₂).comp measurable_snd)
  have hmap_pair : P.map (fun ω ↦ (resS ω, resT ω)) = (P.map resS).prod (P.map resT) := by
    let pair₁ : (ℤ → ℕ+) → (S₁ → ℕ+) × (T₁ → ℕ+) := fun Λ ↦ (S₁.domRestrict Λ, T₁.domRestrict Λ)
    let pair₂ : ((G □ hasse ℤ).edgeSet → unitInterval) →
        (S₂ → unitInterval) × (T₂ → unitInterval) := fun U ↦ (S₂.domRestrict U, T₂.domRestrict U)
    have hpres₁ : MeasurePreserving pair₁ (envMeasure μ)
        (((envMeasure μ).map S₁.domRestrict).prod ((envMeasure μ).map T₁.domRestrict)) :=
      ⟨(Set.measurable_restrict S₁).prodMk (Set.measurable_restrict T₁), by
        rw [envMeasure_def, TauCeti.Probability.infinitePi_map_pair_domRestrict _ hdisj₁,
          Measure.infinitePi_map_restrict', Measure.infinitePi_map_restrict']⟩
    have hpres₂ : MeasurePreserving pair₂ (uniformEdgeMeasure (G □ hasse ℤ).edgeSet)
        (((uniformEdgeMeasure (G □ hasse ℤ).edgeSet).map S₂.domRestrict).prod
          ((uniformEdgeMeasure (G □ hasse ℤ).edgeSet).map T₂.domRestrict)) :=
      ⟨(Set.measurable_restrict S₂).prodMk (Set.measurable_restrict T₂), by
        dsimp only [uniformEdgeMeasure]
        rw [TauCeti.Probability.infinitePi_map_pair_domRestrict _ hdisj₂,
          Measure.infinitePi_map_restrict', Measure.infinitePi_map_restrict']⟩
    let shuf := fun x : ((S₁ → ℕ+) × (T₁ → ℕ+)) × ((S₂ → unitInterval) × (T₂ → unitInterval)) ↦
      ((x.1.1, x.2.1), (x.1.2, x.2.2))
    have hm_shuf : Measurable shuf :=
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    rw [show (fun ω ↦ (resS ω, resT ω)) = shuf ∘ Prod.map pair₁ pair₂ from rfl,
      ← Measure.map_map hm_shuf (hpres₁.measurable.prodMap hpres₂.measurable),
      (hpres₁.prod hpres₂).map_eq, map_swapProdMid,
      Measure.map_prod_map (envMeasure μ) (uniformEdgeMeasure (G □ hasse ℤ).edgeSet)
        (Set.measurable_restrict S₁) (Set.measurable_restrict S₂),
      Measure.map_prod_map (envMeasure μ) (uniformEdgeMeasure (G □ hasse ℤ).edgeSet)
        (Set.measurable_restrict T₁) (Set.measurable_restrict T₂)]; rfl
  refine ⟨m, ?_⟩
  change P (resS ⁻¹' B ∩ ((annealedShift G 1 : _ → _)^[m]) ⁻¹' (resS ⁻¹' B)) =
    P (resS ⁻¹' B) * P (resS ⁻¹' B)
  have hinter : resS ⁻¹' B ∩ ((annealedShift G 1 : _ → _)^[m]) ⁻¹' (resS ⁻¹' B) =
      (fun ω ↦ (resS ω, resT ω)) ⁻¹' (B ×ˢ (gT ⁻¹' B)) := by rw [hpre]; rfl
  rw [hinter, ← Measure.map_apply (hm_resS.prodMk hm_resT) (hmB.prod (hmB.preimage hmgT)),
    hmap_pair, Measure.prod_prod, Measure.map_apply hm_resS hmB,
    Measure.map_apply hm_resT (hmB.preimage hmgT), ← hpre,
    ((measurePreserving_annealedShift G 1 μ).iterate m).measure_preimage
      (hmB.preimage hm_resS).nullMeasurableSet]
private lemma ergodic_annealedShift_one {V : Type*} (G : SimpleGraph V) (μ : Measure ℕ+)
    [IsProbabilityMeasure μ] :
    Ergodic (annealedShift G 1)
      ((envMeasure μ).prod (uniformEdgeMeasure (G □ hasse ℤ).edgeSet)) := by
  let P := (envMeasure μ).prod (uniformEdgeMeasure (G □ hasse ℤ).edgeSet)
  let T : ((ℤ → ℕ+) × ((G □ hasse ℤ).edgeSet → unitInterval)) →
      ((ℤ → ℕ+) × ((G □ hasse ℤ).edgeSet → unitInterval)) := annealedShift G 1
  have hmp : MeasurePreserving T P P := measurePreserving_annealedShift G 1 μ
  refine Ergodic.of_preimage_eq hmp fun A hA hinv ↦ ?_
  have hdiff : ∀ X Y : Set ((ℤ → ℕ+) × ((G □ hasse ℤ).edgeSet → unitInterval)),
      |P.real X - P.real Y| ≤ P.real (X ∆ Y) := fun X Y ↦ abs_sub_le_iff.mpr
    ⟨by linarith [measureReal_mono (μ := P) (show X ⊆ Y ∪ (X ∆ Y) from fun ω h ↦ by
          by_cases hY : ω ∈ Y <;> simp_all), measureReal_union_le (μ := P) Y (X ∆ Y)],
     by linarith [measureReal_mono (μ := P) (show Y ⊆ X ∪ (X ∆ Y) from fun ω h ↦ by
          by_cases hX : ω ∈ X <;> simp_all), measureReal_union_le (μ := P) X (X ∆ Y)]⟩
  have hprob_eq : P.real A = P.real A * P.real A := by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨C, hC_ring, hC_dist⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := P)
      (isSetRing_annealedCylinderRing (G □ hasse ℤ).edgeSet)
      ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.mpr ⟨∅, ∅, Set.univ, .univ, rfl⟩, by simp⟩
      (measurableSpace_annealed_eq_generateFrom _) hA
      (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 4))
    obtain ⟨m, hmix⟩ := annealed_inter_shift_eq_mul_of_mem_ring G μ hC_ring
    have hinv_m : (T^[m]) ⁻¹' A = A := by
      clear hmix; induction m with
      | zero => rfl | succ _ ih => rw [Function.iterate_succ, Set.preimage_comp, ih, hinv]
    have hmC : MeasurableSet C := (measurableSpace_annealed_eq_generateFrom _).symm ▸
      MeasurableSpace.measurableSet_generateFrom hC_ring
    have hsym_m : P (((T^[m]) ⁻¹' C) ∆ A) = P (C ∆ A) := by
      rw [show ((T^[m]) ⁻¹' C) ∆ A = (T^[m]) ⁻¹' (C ∆ A) by
        ext ω; simp only [Set.mem_symmDiff, Set.mem_preimage]
        have : (T^[m]) ω ∈ A ↔ ω ∈ A := by change ω ∈ (T^[m]) ⁻¹' A ↔ ω ∈ A; rw [hinv_m]
        tauto]
      exact (hmp.iterate m).measure_preimage (hmC.symmDiff hA).nullMeasurableSet
    have hC_real : P.real (C ∆ A) < ε / 4 :=
      (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hC_dist).trans_eq
        (ENNReal.toReal_ofReal (by linarith))
    have hinter_abs : |P.real A - P.real C * P.real C| ≤ 2 * P.real (C ∆ A) := by
      rw [show P.real C * P.real C = P.real (C ∩ (T^[m]) ⁻¹' C) by
        change _ = (P _).toReal; rw [hmix, ENNReal.toReal_mul]; rfl]
      refine (hdiff _ _).trans <| (measureReal_mono (show (A ∆ (C ∩ (T^[m]) ⁻¹' C)) ⊆
        (C ∆ A) ∪ (((T^[m]) ⁻¹' C) ∆ A) from fun ω hω ↦ by
          simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hω ⊢; tauto)).trans <|
        (measureReal_union_le _ _).trans ?_
      rw [measureReal_def (s := ((T^[m]) ⁻¹' C) ∆ A), hsym_m, ← measureReal_def]; linarith
    have hsq : |P.real C * P.real C - P.real A * P.real A| ≤ 2 * |P.real A - P.real C| := by
      have hle2 : |P.real C + P.real A| ≤ 2 := by
        rw [abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
        linarith [show P.real C ≤ 1 by simp, show P.real A ≤ 1 by simp]
      rw [show P.real C * P.real C - P.real A * P.real A =
          (P.real C - P.real A) * (P.real C + P.real A) by ring, abs_mul, abs_sub_comm]
      nlinarith [abs_nonneg (P.real A - P.real C)]
    rw [Real.dist_eq]
    have hAC : |P.real A - P.real C| ≤ P.real (C ∆ A) := abs_sub_comm (P.real C) _ ▸ hdiff C A
    linarith [abs_sub_le (P.real A) (P.real C * P.real C) (P.real A * P.real A)]
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases mul_eq_zero.mp (by linarith : P.real A * (1 - P.real A) = 0) with h0 | h1
  · left; rw [ae_eq_empty]
    exact (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
  · right; rw [ae_eq_univ, prob_compl_eq_zero_iff hA]
    exact (ENNReal.toReal_eq_one_iff (P A)).mp (by rw [measureReal_def] at h1; linarith)
private lemma ae_infinitely_often_ergodic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → Ω} (hf : Ergodic f P) {E : Set Ω}
    (hmE : MeasurableSet E) (hpos : 0 < P E) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (f^[n]) ω ∈ E := by
  let S : Set Ω := ⋂ N : ℕ, ⋃ n ∈ Set.Ici N, (f^[n]) ⁻¹' E
  have hmS : MeasurableSet S := MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hmE.preimage (hf.measurable.iterate n)
  have hsub : f ⁻¹' S ⊆ S := fun ω hω ↦ by
    simp only [S, Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion, Set.mem_Ici, exists_prop]
      at hω ⊢
    intro N; obtain ⟨n, hn, hmem⟩ := hω N
    exact ⟨n + 1, by omega, by rwa [Function.iterate_succ, Function.comp_apply]⟩
  rcases hf.ae_empty_or_univ_of_preimage_ae_le hmS.nullMeasurableSet
      (Eventually.of_forall hsub) with h0 | h1
  · exfalso
    have hwand : ∀ k : ℕ, P ((f^[k]) ⁻¹' E \ ⋃ m ∈ Set.Ici (k + 1), (f^[m]) ⁻¹' E) = 0 :=
      fun k ↦ by
        let W := (f^[k]) ⁻¹' E \ ⋃ m ∈ Set.Ici (k + 1), (f^[m]) ⁻¹' E
        have hmW : MeasurableSet W := (hmE.preimage (hf.measurable.iterate k)).diff
          (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
            hmE.preimage (hf.measurable.iterate m))
        have hdisj : Pairwise fun i j : ℕ ↦ Disjoint ((f^[i]) ⁻¹' W) ((f^[j]) ⁻¹' W) := by
          intro i j hij; wlog hlt : i < j generalizing i j
          · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
          refine Set.disjoint_left.mpr fun ω hi hj ↦ ?_
          have hj1 : (f^[k + j]) ω ∈ E := by
            simpa only [Set.mem_preimage, Function.iterate_add_apply] using hj.1
          exact hi.2 (Set.mem_biUnion (show k + 1 ≤ k + (j - i) by omega) <| by
            change (f^[k + (j - i)]) ((f^[i]) ω) ∈ E
            rwa [← Function.iterate_add_apply, show k + (j - i) + i = k + j by omega])
        by_contra hne0
        have htop : P (⋃ i : ℕ, (f^[i]) ⁻¹' W) = ⊤ := by
          rw [measure_iUnion hdisj fun i ↦ hmW.preimage (hf.measurable.iterate i)]
          simp_rw [(hf.toMeasurePreserving.iterate _).measure_preimage hmW.nullMeasurableSet]
          exact ENNReal.tsum_const_eq_top_of_ne_zero hne0
        exact measure_ne_top P _ htop
    have hE_sub : E ⊆ S ∪ ⋃ k : ℕ,
        ((f^[k]) ⁻¹' E \ ⋃ m ∈ Set.Ici (k + 1), (f^[m]) ⁻¹' E) := fun ω hωE ↦ by
      by_cases hS : ω ∈ S
      · exact Or.inl hS
      · simp only [S, Set.mem_iInter, Set.mem_iUnion, Set.mem_Ici, not_forall, not_exists] at hS
        obtain ⟨N, hN⟩ := hS; classical
        let F : Finset ℕ := (Finset.range (max N 1)).filter fun k ↦ (f^[k]) ω ∈ E
        have h0F : 0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hωE⟩
        refine Or.inr (Set.mem_iUnion.mpr
          ⟨F.max' ⟨0, h0F⟩, (Finset.mem_filter.mp (F.max'_mem ⟨0, h0F⟩)).2, ?_⟩)
        simp only [Set.mem_iUnion, Set.mem_Ici, Set.mem_preimage, not_exists]
        intro m hm hfm; by_cases hmN : N ≤ m
        · exact hN m hmN hfm
        · have hmF : m ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hfm⟩
          have hle := Finset.le_max' F m hmF; omega
    exact hpos.ne' (measure_mono_null hE_sub <|
      measure_union_null (ae_eq_empty.mp h0) (measure_iUnion_null hwand))
  · filter_upwards [ae_eq_univ.mp h1] with ω hω N
    simp only [S, Set.mem_iInter, Set.mem_iUnion, Set.mem_Ici, Set.mem_preimage, exists_prop]
      at hω
    exact hω N
private lemma annealedConfig_shift_eq {V : Type*} (G : SimpleGraph V) (o : V)
    (p q : unitInterval) (k : ℤ)
    (ω : (ℤ → ℕ+) × ((G □ hasse ℤ).edgeSet → unitInterval)) (e : (G □ hasse ℤ).edgeSet) :
    annealedConfig G o p q (annealedShift G k ω) e =
      annealedConfig G o p q ω ((verticalShiftIso G k).mapEdgeSet e) := by
  have hreg : edgeInRegion (overlapRegion G o (annealedShift G k ω).1) e ↔
      edgeInRegion (overlapRegion G o ω.1) ((verticalShiftIso G k).mapEdgeSet e) := by
    have himg : verticalShiftIso G (-k) '' overlapRegion G o ω.1 =
        overlapRegion G o (annealedShift G k ω).1 := by
      rw [verticalShiftIso_image_overlapRegion, funext (annealedShift_fst G k ω)]
      congr 1; funext n; simp [sub_neg_eq_add]
    rcases e with ⟨e_val, he_mem⟩; refine Sym2.ind (fun u₁ u₂ hu ↦ ?_) e_val he_mem
    have hmap : (verticalShiftIso G k).mapEdgeSet ⟨s(u₁, u₂), hu⟩ =
        ⟨s(verticalShiftIso G k u₁, verticalShiftIso G k u₂), (G □ hasse ℤ).mem_edgeSet.mpr
          ((verticalShiftIso G k).map_rel_iff.mpr ((G □ hasse ℤ).mem_edgeSet.mp hu))⟩ := by
      ext1; simp
    rw [hmap, edgeInRegion_mk, edgeInRegion_mk, ← himg]
    have hmem_iff : ∀ u : V × ℤ, u ∈ verticalShiftIso G (-k) '' overlapRegion G o ω.1 ↔
        verticalShiftIso G k u ∈ overlapRegion G o ω.1 := fun ⟨v, z⟩ ↦ by
      simp only [Set.mem_image, Prod.exists, verticalShiftIso_apply, Prod.mk.injEq]
      exact ⟨fun ⟨_, m, hwm, hwv, hmz⟩ ↦ hwv ▸ (show m = z + k by omega) ▸ hwm,
        fun h ↦ ⟨v, z + k, h, rfl, by omega⟩⟩
    rw [hmem_iff, hmem_iff]
  dsimp only [annealedConfig, thresholdBondConfig]; rw [annealedShift_snd]
  by_cases he : edgeInRegion (overlapRegion G o (annealedShift G k ω).1) e
  · rw [inhomBondProfile_of_mem (G □ hasse ℤ) he,
      inhomBondProfile_of_mem (G □ hasse ℤ) (hreg.mp he)]
  · rw [inhomBondProfile_of_notMem (G □ hasse ℤ) he,
      inhomBondProfile_of_notMem (G □ hasse ℤ) (mt hreg.mpr he)]
private lemma reachable_annealedShift_iff {V : Type*} (G : SimpleGraph V) (o : V)
    (p q : unitInterval) (k : ℤ)
    (ω : (ℤ → ℕ+) × ((G □ hasse ℤ).edgeSet → unitInterval)) (u w : V × ℤ) :
    ((G □ hasse ℤ).bondOpenGraph (annealedConfig G o p q (annealedShift G k ω))).Reachable u w ↔
      ((G □ hasse ℤ).bondOpenGraph (annealedConfig G o p q ω)).Reachable
        (verticalShiftIso G k u) (verticalShiftIso G k w) := by
  let ψ : (G □ hasse ℤ).bondOpenGraph (annealedConfig G o p q (annealedShift G k ω)) ≃g
      (G □ hasse ℤ).bondOpenGraph (annealedConfig G o p q ω) :=
    { toEquiv := (verticalShiftIso G k).toEquiv
      map_rel_iff' := fun {a b} ↦ by
        simp only [RelIso.coe_fn_toEquiv, bondOpenGraph_adj, (verticalShiftIso G k).map_rel_iff]
        have hstep : ∀ hab : (G □ hasse ℤ).Adj a b,
            annealedConfig G o p q (annealedShift G k ω)
                ⟨s(a, b), (G □ hasse ℤ).mem_edgeSet.mpr hab⟩ =
              annealedConfig G o p q ω
                ⟨s(verticalShiftIso G k a, verticalShiftIso G k b),
                  (G □ hasse ℤ).mem_edgeSet.mpr ((verticalShiftIso G k).map_rel_iff.mpr hab)⟩ :=
          fun hab ↦ by
            have h1 := annealedConfig_shift_eq G o p q k ω
              ⟨s(a, b), (G □ hasse ℤ).mem_edgeSet.mpr hab⟩
            have hm : (verticalShiftIso G k).mapEdgeSet
                ⟨s(a, b), (G □ hasse ℤ).mem_edgeSet.mpr hab⟩ =
                ⟨s(verticalShiftIso G k a, verticalShiftIso G k b),
                  (G □ hasse ℤ).mem_edgeSet.mpr ((verticalShiftIso G k).map_rel_iff.mpr hab)⟩ := by
              ext1; simp
            rwa [hm] at h1
        exact ⟨fun ⟨hab, hω⟩ ↦ ⟨hab, hstep hab ▸ hω⟩,
          fun ⟨hab, hω⟩ ↦ ⟨hab, (hstep hab).symm ▸ hω⟩⟩ }
  exact ψ.reachable_iff.symm
private lemma infinite_inter_region_ae_of_lt_bondCritProb {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (o : V) (R : Set (V × ℤ))
    {p q : unitInterval} (hp : (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0)) :
    ∀ᵐ η ∂(inhomBondMeasure (G □ hasse ℤ) R p q),
      ∀ u : V × ℤ, ((G □ hasse ℤ).bondCluster η u).Infinite →
        ((G □ hasse ℤ).bondCluster η u ∩ R).Infinite := by
  have _ : Countable V := hconn.countable_of_locallyFinite
  let H := G □ hasse ℤ
  have hconn_prod : H.Connected := hconn.boxProd connected_hasse_int
  let stripFun : H.edgeSet → Bool → Bool := by
    classical exact fun e b ↦ if edgeInRegion R e then false else b
  let stripR : (H.edgeSet → Bool) → (H.edgeSet → Bool) := fun η e ↦ stripFun e (η e)
  have hm_strip : Measurable stripR :=
    Measurable.of_eval fun e ↦ (measurable_of_countable (stripFun e)).comp (measurable_pi_apply e)
  have hmap_strip : (inhomBondMeasure H R p q).map stripR =
      bernoulliProdMeasure (fun e : H.edgeSet ↦
        @ite unitInterval (edgeInRegion R e) (Classical.propDecidable _) 0 p) := by
    rw [inhomBondMeasure_def, bernoulliProdMeasure_def, bernoulliProdMeasure_def]
    dsimp only [stripR]
    rw [Measure.infinitePi_map_pi
      (μ := fun i : H.edgeSet ↦ bernoulliMeasure true false (inhomBondProfile H R p q i))
      (fun e ↦ measurable_of_countable (stripFun e))]
    congr 1; funext e; classical
    by_cases he : edgeInRegion R e
    · have hsf : stripFun e = fun _ ↦ false :=
        funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd he h
      rw [hsf, inhomBondProfile_of_mem H he, map_bernoulliMeasure,
        bernoulliMeasure_self_eq_dirac, ite_eq_left_iff.mpr fun h ↦ absurd he h,
        bernoulliMeasure_zero]
    · have hsf : stripFun e = id := funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h he
      rw [hsf, Measure.map_id, inhomBondProfile_of_notMem H he,
        ite_eq_right_iff.mpr fun h ↦ absurd h he]
  have hglob0 : (inhomBondMeasure H R p q) (stripR ⁻¹' H.bondGlobalInfEvent) = 0 := by
    have hreal_le : (inhomBondMeasure H R p q).real (stripR ⁻¹' H.bondGlobalInfEvent) ≤
        (H.bondMeasure p).real H.bondGlobalInfEvent := by
      rw [← map_measureReal_apply hm_strip H.measurableSet_bondGlobalInfEvent, hmap_strip,
        H.bondMeasure_def, bernoulliHomMeasure_def]
      refine bernoulliProdMeasure_real_mono_of_isUpperSet (fun e ↦ ?_)
        H.isUpperSet_bondGlobalInfEvent H.measurableSet_bondGlobalInfEvent
      by_cases he : edgeInRegion R e
      · have h1 : @ite unitInterval (edgeInRegion R e) (Classical.propDecidable _) 0 p = 0 :=
          @ite_eq_left_iff unitInterval (edgeInRegion R e) (Classical.propDecidable _) 0 p
            |>.mpr fun h ↦ absurd he h
        rw [h1]; exact unitInterval.nonneg p
      · have h2 : @ite unitInterval (edgeInRegion R e) (Classical.propDecidable _) 0 p = p :=
          @ite_eq_right_iff unitInterval (edgeInRegion R e) (Classical.propDecidable _) 0 p
            |>.mpr fun h ↦ absurd h he
        rw [h2]
    have hp0 := H.bondMeasure_real_bondGlobalInfEvent_eq_zero_of_lt_bondCritProb hconn_prod hp
    exact (ENNReal.toReal_eq_zero_iff _).mp
      (le_antisymm (hreal_le.trans_eq hp0) measureReal_nonneg) |>.resolve_right (measure_ne_top _ _)
  filter_upwards [compl_mem_ae_iff.mpr hglob0] with η hη_not_glob u hu_inf hfin_inter
  apply hη_not_glob; change ∃ w : V × ℤ, (H.bondCluster (stripR η) w).Infinite; classical
  let K : Set (V × ℤ) := H.bondCluster η u ∩ R
  let Bnd : Finset (V × ℤ) := insert u (hfin_inter.toFinset.biUnion fun x ↦ H.neighborFinset x)
  have hex_bnd : ∀ {z a : V × ℤ} (q : (H.bondOpenGraph η).Walk z a),
      a ∈ Bnd → (∀ x ∈ q.support, x ∈ H.bondCluster η u) → z ∉ K →
      ∃ b ∈ Bnd, (H.bondOpenGraph (stripR η)).Reachable b z := by
    intro z a q; induction q with
    | nil => exact fun ha _ _ ↦ ⟨_, ha, Reachable.refl _⟩
    | @cons x y c hxy rest ih =>
      intro hcB hcl hxK
      have hnot_reg : ¬ edgeInRegion R ⟨s(x, y), H.mem_edgeSet.mpr hxy.1⟩ := fun hreg ↦
        hxK ⟨hcl x (Walk.start_mem_support _), hreg x (Sym2.mem_mk_left x y)⟩
      have hadj' : (H.bondOpenGraph (stripR η)).Adj y x := by
        refine ⟨hxy.1.symm, ?_⟩
        rw [show (⟨s(y, x), H.mem_edgeSet.mpr hxy.1.symm⟩ : H.edgeSet) =
            ⟨s(x, y), H.mem_edgeSet.mpr hxy.1⟩ by ext1; exact Sym2.eq_swap]
        dsimp only [stripR, stripFun]
        have hneg : @ite Bool (edgeInRegion R ⟨s(x, y), H.mem_edgeSet.mpr hxy.1⟩)
            (Classical.propDecidable _) false (η ⟨s(x, y), H.mem_edgeSet.mpr hxy.1⟩) =
            η ⟨s(x, y), H.mem_edgeSet.mpr hxy.1⟩ :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot_reg
        rw [hneg]; exact hxy.2
      by_cases hyK : y ∈ K
      · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨y, hfin_inter.mem_toFinset.mpr hyK, (H.mem_neighborFinset y x).mpr hxy.1.symm⟩),
          Reachable.refl _⟩
      · obtain ⟨b, hbB, hreach⟩ := ih hcB
          (fun v hv ↦ hcl v (Walk.support_cons hxy rest ▸ List.mem_cons_of_mem _ hv)) hyK
        exact ⟨b, hbB, hreach.trans hadj'.reachable⟩
  have hcov : H.bondCluster η u \ K ⊆
      ⋃ b ∈ (Bnd : Set (V × ℤ)), H.bondCluster (stripR η) b := by
    rintro z ⟨⟨w⟩, hzK⟩
    obtain ⟨b, hbB, hreach⟩ := hex_bnd w.reverse (Finset.mem_insert_self u _)
      (fun x hx ↦ ⟨w.takeUntil x (List.mem_reverse.mp (Walk.support_reverse w ▸ hx))⟩) hzK
    exact Set.mem_biUnion hbB hreach
  by_contra! hall_fin
  exact (hu_inf.sdiff hfin_inter) ((Bnd.finite_toSet.biUnion fun b _ ↦ hall_fin b).subset hcov)
private lemma not_infinite_origin_of_two_sided_blockades {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (o : V) {g : ℝ → ℝ} {n₀ : ℕ} {p q : unitInterval}
    {Λ : ℤ → ℕ+} {U : (G □ hasse ℤ).edgeSet → unitInterval}
    (hinterR : ((G □ hasse ℤ).bondCluster (annealedConfig G o p q (Λ, U)) (o, 0)).Infinite →
      ((G □ hasse ℤ).bondCluster (annealedConfig G o p q (Λ, U)) (o, 0) ∩
        overlapRegion G o Λ).Infinite)
    {k₁ k₂ : ℕ} (hk₁_ge : 2 * n₀ ≤ k₁) (hk₂_ge : 2 * n₀ ≤ k₂)
    (hgood₁ : (annealedShift G (k₁ : ℤ) (Λ, U)).1 ∈ overlapGoodEnv G o g n₀)
    (hdisc₁ : annealedConfig G o p q (annealedShift G (k₁ : ℤ) (Λ, U)) ∈
      overlapConeDisconnEvent G o g n₀)
    (hgood₂ : (annealedShift G (-(k₂ : ℤ)) (Λ, U)).1 ∈ overlapGoodEnv G o g n₀)
    (hdisc₂ : annealedConfig G o p q (annealedShift G (-(k₂ : ℤ)) (Λ, U)) ∈
      overlapConeDisconnEvent G o g n₀) :
    ¬ ((G □ hasse ℤ).bondCluster (annealedConfig G o p q (Λ, U)) (o, 0)).Infinite := by
  intro hinf
  have ho0 : (o, (0 : ℤ)) ∈ overlapBox G o Λ 0 := by
    rw [mem_overlapBox, mem_metricBall_iff]
    exact ⟨by simp, by linarith [show (1 : ℤ) ≤ (Λ 0 : ℤ) by exact_mod_cast (Λ 0).pos],
      by linarith [show (1 : ℤ) ≤ (Λ 0 : ℤ) by exact_mod_cast (Λ 0).pos]⟩
  let MidIdx : Finset ℤ := Finset.Icc (-((k₂ + 2 * n₀ : ℕ) : ℤ)) (((k₁ + 2 * n₀ : ℕ) : ℤ))
  have hfin_mid : (⋃ m ∈ (MidIdx : Set ℤ), overlapBox G o Λ m).Finite :=
    MidIdx.finite_toSet.biUnion fun m _ ↦ by rw [overlapBox_def]; exact finite_box G o m _
  obtain ⟨x, ⟨hx_cl, hx_R⟩, hx_not_mid⟩ := ((hinterR hinf).sdiff hfin_mid).nonempty
  obtain ⟨m, hxm⟩ := (mem_overlapRegion G o Λ).mp hx_R
  have hm_out : m ∉ MidIdx := fun hm_in ↦ hx_not_mid (Set.mem_biUnion hm_in hxm)
  simp only [MidIdx, Finset.mem_Icc, not_and_or, not_le] at hm_out
  rcases hm_out with hm_low | hm_high
  · have ho_up : verticalShiftIso G (k₂ : ℤ) (o, 0) ∈ overlapUpCone G o g n₀ := by
      refine hgood₂.1 (Set.mem_biUnion hk₂_ge ?_)
      have hmem_img : verticalShiftIso G (k₂ : ℤ) (o, 0) ∈
          verticalShiftIso G (k₂ : ℤ) '' box G o 0 (Λ 0 : ℝ) :=
        Set.mem_image_of_mem _ (by rwa [overlapBox_def] at ho0)
      rw [verticalShiftIso_image_box, zero_add] at hmem_img
      rw [overlapBox_def, annealedShift_fst, add_neg_cancel]; exact hmem_img
    have hx_down : verticalShiftIso G (k₂ : ℤ) x ∈ overlapDownCone G o g n₀ := by
      let r : ℕ := (-(m + (k₂ : ℤ))).toNat
      have hmr : -(r : ℤ) = m + (k₂ : ℤ) := by
        have := Int.toNat_of_nonneg (by push_cast at hm_low; omega : 0 ≤ -(m + (k₂ : ℤ))); omega
      refine hgood₂.2.1 (Set.mem_biUnion
        (Int.ofNat_le.mp (by push_cast at hm_low; omega : ((2 * n₀ : ℕ) : ℤ) ≤ (r : ℤ))) ?_)
      have hl : (annealedShift G (-(k₂ : ℤ)) (Λ, U)).1 (-(r : ℤ)) = Λ m := by
        rw [annealedShift_fst, hmr]; ring_nf
      rw [overlapBox_def, hl, hmr, ← verticalShiftIso_image_box G (k₂ : ℤ) o m (Λ m : ℝ)]
      exact Set.mem_image_of_mem _ hxm
    have hreach_shift :
        ((G □ hasse ℤ).bondOpenGraph
          (annealedConfig G o p q (annealedShift G (-(k₂ : ℤ)) (Λ, U)))).Reachable
            (verticalShiftIso G (k₂ : ℤ) (o, 0)) (verticalShiftIso G (k₂ : ℤ) x) := by
      rw [reachable_annealedShift_iff, ← verticalShiftIso_symm]
      have hcl' : ((G □ hasse ℤ).bondOpenGraph (annealedConfig G o p q (Λ, U))).Reachable
          (o, 0) x := hx_cl
      simpa only [RelIso.symm_apply_apply] using hcl'
    exact hdisc₂ ⟨_, ho_up, _, hx_down, hreach_shift⟩
  · have ho_down : verticalShiftIso G (-(k₁ : ℤ)) (o, 0) ∈ overlapDownCone G o g n₀ := by
      refine hgood₁.2.1 (Set.mem_biUnion hk₁_ge ?_)
      have hmem_img : verticalShiftIso G (-(k₁ : ℤ)) (o, 0) ∈
          verticalShiftIso G (-(k₁ : ℤ)) '' box G o 0 (Λ 0 : ℝ) :=
        Set.mem_image_of_mem _ (by rwa [overlapBox_def] at ho0)
      rw [verticalShiftIso_image_box, zero_add] at hmem_img
      rw [overlapBox_def, annealedShift_fst, neg_add_cancel]; exact hmem_img
    have hx_up : verticalShiftIso G (-(k₁ : ℤ)) x ∈ overlapUpCone G o g n₀ := by
      let r : ℕ := (m - (k₁ : ℤ)).toNat
      have hmr : (r : ℤ) = m - (k₁ : ℤ) := Int.toNat_of_nonneg (by push_cast at hm_high; omega)
      refine hgood₁.1 (Set.mem_biUnion
        (Int.ofNat_le.mp (by push_cast at hm_high; omega : ((2 * n₀ : ℕ) : ℤ) ≤ (r : ℤ))) ?_)
      have hl : (annealedShift G (k₁ : ℤ) (Λ, U)).1 (r : ℤ) = Λ m := by
        rw [annealedShift_fst, hmr, sub_add_cancel]
      rw [overlapBox_def, hl, hmr, sub_eq_add_neg,
        ← verticalShiftIso_image_box G (-(k₁ : ℤ)) o m (Λ m : ℝ)]
      exact Set.mem_image_of_mem _ hxm
    have hreach_shift :
        ((G □ hasse ℤ).bondOpenGraph
          (annealedConfig G o p q (annealedShift G (k₁ : ℤ) (Λ, U)))).Reachable
            (verticalShiftIso G (-(k₁ : ℤ)) x) (verticalShiftIso G (-(k₁ : ℤ)) (o, 0)) := by
      rw [reachable_annealedShift_iff, ← verticalShiftIso_symm]
      have hcl' : ((G □ hasse ℤ).bondOpenGraph (annealedConfig G o p q (Λ, U))).Reachable
          x (o, 0) := hx_cl.symm
      simpa only [RelIso.apply_symm_apply] using hcl'
    exact hdisc₁ ⟨_, hx_up, _, ho_down, hreach_shift⟩
/-- **One-direction Overlap Model subcriticality** (`\label{teo:overlap}`, `⇐` direction):
for any locally finite, connected, quasi-transitive graph `G` and probability law `μ` on `ℕ+`
with finite first moment, whenever `p < p_c(G □ hasse ℤ)` and `q < 1`, almost surely
`inhomBondTheta (G □ hasse ℤ) (overlapRegion G o Λ) p q (o, 0) = 0`. -/
theorem inhomBondTheta_overlap_eq_zero_ae_of_integrable {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (o : V)
    {μ : Measure ℕ+} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ)
    {p q : unitInterval} (hp : (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0))
    (hq : (q : ℝ) < 1) :
    ∀ᵐ Λ ∂(envMeasure μ),
      inhomBondTheta (G □ hasse ℤ) (overlapRegion G o Λ) p q (o, 0) = 0 := by
  have _ : Countable V := hconn.countable_of_locallyFinite
  let H := G □ hasse ℤ
  obtain ⟨f, g, _, hf_nn, _, hint_mul, hg_mono, hg_nn, hg_tend, _, hg_left, hg_div⟩ :=
    exists_improved_moment_of_integrable μ hint
  obtain ⟨N₀, _, hN₀⟩ := exists_pos_measure_overlapGoodEnv G o hg_tend hg_div
    (summable_tail_of_integrable_mul hf_nn hint_mul hg_mono hg_left)
  obtain ⟨N₁, _, hN₁⟩ := exists_homogeneous_cone_crossing_le_half hconn hqt o hp hg_mono hg_nn
    hg_div
  let n₀ : ℕ := max 1 (max N₀ N₁)
  have hn₀_1 : 1 ≤ n₀ := le_max_left 1 _
  have hpos_good : 0 < (envMeasure μ).real (overlapGoodEnv G o g n₀) :=
    (hN₀ n₀ ((le_max_left N₀ N₁).trans (le_max_right 1 _))).2
  have hcone : 1 / 2 ≤ (H.bondMeasure p).real (overlapConeDisconnEvent G o g n₀) :=
    hN₁ n₀ ((le_max_right N₀ N₁).trans (le_max_right 1 _))
  let P_ann := (envMeasure μ).prod (uniformEdgeMeasure H.edgeSet)
  let E_good_disconn : Set ((ℤ → ℕ+) × (H.edgeSet → unitInterval)) :=
    (Prod.fst ⁻¹' overlapGoodEnv G o g n₀) ∩
      (annealedConfig G o p q ⁻¹' overlapConeDisconnEvent G o g n₀)
  have hm_E : MeasurableSet E_good_disconn :=
    ((measurableSet_overlapGoodEnv G o g n₀).preimage measurable_fst).inter
      ((measurableSet_overlapConeDisconnEvent G o g n₀).preimage
        (measurable_annealedConfig G o p q))
  have hslice_eq : ∀ (Λ : ℤ → ℕ+) {S : Set (H.edgeSet → Bool)}, MeasurableSet S →
      uniformEdgeMeasure H.edgeSet (Prod.mk Λ ⁻¹' (annealedConfig G o p q ⁻¹' S)) =
        inhomBondMeasure H (overlapRegion G o Λ) p q S := fun Λ {S} hmS ↦ by
    let prof := inhomBondProfile H (overlapRegion G o Λ) p q
    have hm_th : Measurable (thresholdBondConfig prof) :=
      Measurable.of_eval fun e ↦ (measurable_decide_le (prof e)).comp (measurable_pi_apply e)
    change uniformEdgeMeasure H.edgeSet (thresholdBondConfig prof ⁻¹' S) = _
    rw [← Measure.map_apply hm_th hmS, map_thresholdBondConfig_uniformEdgeMeasure,
      ← inhomBondMeasure_def]
  have hP_pos : 0 < P_ann E_good_disconn := by
    let B : Set (V × ℤ) := realMetricBall G o (g ((2 * n₀ : ℕ) : ℝ)) ×ˢ
      {z : ℤ | -(n₀ : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ (n₀ : ℝ)}
    let E_B : Set H.edgeSet := {e | ∃ x ∈ e.1, x ∈ B}
    let c₀ : ℝ := (1 / 2 : ℝ) * (1 - max (p : ℝ) (q : ℝ)) ^ E_B.ncard
    have hc₀_pos : 0 < c₀ := mul_pos (by norm_num) (pow_pos (sub_pos.mpr
      (max_lt (lt_of_lt_of_le hp (H.bondCritProb_mem_Icc (o, 0)).2) hq)) _)
    rw [Measure.prod_apply hm_E]
    have hle_ind : ∀ Λ : ℤ → ℕ+,
        (overlapGoodEnv G o g n₀).indicator (fun _ ↦ ENNReal.ofReal c₀) Λ ≤
          uniformEdgeMeasure H.edgeSet (Prod.mk Λ ⁻¹' E_good_disconn) := fun Λ ↦ by
      by_cases hΛ : Λ ∈ overlapGoodEnv G o g n₀
      · simp only [Set.indicator_of_mem hΛ]
        rw [show Prod.mk Λ ⁻¹' E_good_disconn =
            Prod.mk Λ ⁻¹' (annealedConfig G o p q ⁻¹' overlapConeDisconnEvent G o g n₀) by
          ext U; simp [E_good_disconn, hΛ],
          hslice_eq Λ (measurableSet_overlapConeDisconnEvent G o g n₀), ← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal
          (quenched_overlapConeDisconnEvent_ge_of_mem_overlapGoodEnv hconn o hg_mono hn₀_1
            (q := q) hcone hΛ)
      · simp [Set.indicator_of_notMem hΛ]
    have hpos_lint : 0 < ∫⁻ Λ,
        (overlapGoodEnv G o g n₀).indicator (fun _ ↦ ENNReal.ofReal c₀) Λ ∂(envMeasure μ) := by
      rw [lintegral_indicator (measurableSet_overlapGoodEnv G o g n₀), setLIntegral_const]
      refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀_pos).ne' fun h0 ↦ ?_
      simp [measureReal_def, h0] at hpos_good
    exact lt_of_lt_of_le hpos_lint (lintegral_mono hle_ind)
  have herg_pos : Ergodic (annealedShift G 1) P_ann := ergodic_annealedShift_one G μ
  have herg_neg : Ergodic (annealedShift G (-1)) P_ann := by
    have hsymm : (annealedShift G 1).symm = annealedShift G (-1) := by
      apply MeasurableEquiv.ext; funext ω; apply (annealedShift G 1).injective
      rw [(annealedShift G 1).apply_symm_apply]
      refine Prod.ext (funext fun n ↦ ?_) (funext fun e ↦ ?_)
      · rw [annealedShift_fst, annealedShift_fst]; ring_nf
      · rw [annealedShift_snd, annealedShift_snd, mapEdgeSet_verticalShiftIso_add]
        have h0 : (verticalShiftIso G (1 + -1)).mapEdgeSet e = e := by
          rw [add_neg_cancel, verticalShiftIso_zero]; ext1; simp
        rw [h0]
    rw [← hsymm]; exact herg_pos.symm
  have hae_both_prod := (ae_infinitely_often_ergodic herg_pos hm_E hP_pos).and
    (ae_infinitely_often_ergodic herg_neg hm_E hP_pos)
  filter_upwards [Measure.measure_ae_null_of_prod_null (ae_iff.mp hae_both_prod)] with Λ hΛ_null
  have hae_U_blockades : ∀ᵐ U ∂(uniformEdgeMeasure H.edgeSet),
      (∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ (annealedShift G 1)^[m] (Λ, U) ∈ E_good_disconn) ∧
      (∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ (annealedShift G (-1))^[m] (Λ, U) ∈ E_good_disconn) :=
    ae_iff.mpr hΛ_null
  have hm_map : Measurable
      (thresholdBondConfig (inhomBondProfile H (overlapRegion G o Λ) p q)) :=
    Measurable.of_eval fun e ↦ (measurable_decide_le _).comp (measurable_pi_apply e)
  have hae_U_interR : ∀ᵐ U ∂(uniformEdgeMeasure H.edgeSet),
      (H.bondCluster (annealedConfig G o p q (Λ, U)) (o, 0)).Infinite →
        (H.bondCluster (annealedConfig G o p q (Λ, U)) (o, 0) ∩ overlapRegion G o Λ).Infinite := by
    have hmap_eq := map_thresholdBondConfig_uniformEdgeMeasure
      (inhomBondProfile H (overlapRegion G o Λ) p q)
    rw [← inhomBondMeasure_def] at hmap_eq
    filter_upwards [ae_of_ae_map hm_map.aemeasurable (hmap_eq ▸
      infinite_inter_region_ae_of_lt_bondCritProb hconn o (overlapRegion G o Λ) hp (q := q))]
      with U hU
    exact hU (o, 0)
  have hae_not_inf : ∀ᵐ U ∂(uniformEdgeMeasure H.edgeSet),
      ¬ (H.bondCluster (annealedConfig G o p q (Λ, U)) (o, 0)).Infinite := by
    filter_upwards [hae_U_blockades, hae_U_interR] with U ⟨hup, hdown⟩ hinterR
    obtain ⟨k₁, hk₁_ge, hk₁_mem⟩ := hup (2 * n₀)
    obtain ⟨k₂, hk₂_ge, hk₂_mem⟩ := hdown (2 * n₀)
    rw [annealedShift_iterate, mul_one] at hk₁_mem
    rw [annealedShift_iterate, mul_neg, mul_one] at hk₂_mem
    exact not_infinite_origin_of_two_sided_blockades o hinterR hk₁_ge hk₂_ge
      hk₁_mem.1 hk₁_mem.2 hk₂_mem.1 hk₂_mem.2
  have hzero_enn :
      inhomBondMeasure H (overlapRegion G o Λ) p q (H.bondInfClusterEvent (o, 0)) = 0 := by
    rw [← hslice_eq Λ (H.measurableSet_bondInfClusterEvent (o, 0)),
      show Prod.mk Λ ⁻¹' (annealedConfig G o p q ⁻¹' H.bondInfClusterEvent (o, 0)) =
        {U | ¬ ¬ (H.bondCluster (annealedConfig G o p q (Λ, U)) (o, 0)).Infinite} by
      ext U; simp [mem_bondInfClusterEvent]]
    exact ae_iff.mp hae_not_inf
  rw [inhomBondTheta_def, measureReal_def]; dsimp only [H] at hzero_enn; rw [hzero_enn]; simp
/-- **Theorem 1**:
for any locally finite, connected, infinite, quasi-transitive simple graph `G`, origin `o : V`,
probability law `μ` on `ℕ+`, and parameters `0 ≤ p < p_c(G □ hasse ℤ) < q < 1`,
`inhomBondTheta (G □ hasse ℤ) (overlapRegion G o Λ) p q (o, 0) = 0` holds for `envMeasure μ`-almost
every environment `Λ` if and only if `Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ`. -/
theorem inhomBondTheta_overlap_eq_zero_ae_iff {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (o : V)
    (μ : Measure ℕ+) [IsProbabilityMeasure μ] {p q : unitInterval}
    (hp : (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0))
    (hq_gt : (G □ hasse ℤ).bondCritProb (o, 0) < (q : ℝ)) (hq_lt : (q : ℝ) < 1) :
    (∀ᵐ Λ ∂(envMeasure μ),
      inhomBondTheta (G □ hasse ℤ) (overlapRegion G o Λ) p q (o, 0) = 0) ↔
      Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ := by
  refine ⟨fun hae_zero ↦ ?_, fun hint ↦
    inhomBondTheta_overlap_eq_zero_ae_of_integrable hconn hqt o hint hp hq_lt⟩
  by_contra hnot_int
  have hae_univ := overlapRegion_eq_univ_ae_of_not_integrable (G := G) hconn o hnot_int
  have _ : Countable V := hconn.countable_of_locallyFinite
  have hpos_q : 0 < (G □ hasse ℤ).bondTheta q (o, 0) :=
    (G □ hasse ℤ).bondTheta_pos_of_bondCritProb_lt (hconn.boxProd connected_hasse_int) hq_gt (o, 0)
  have hfalse : ∀ᵐ _Λ ∂(envMeasure μ), False := by
    filter_upwards [hae_zero, hae_univ] with Λ h0 huniv
    rw [huniv, inhomBondTheta_univ] at h0; linarith
  exact absurd (ae_iff.mp hfalse) (by simp)
end AnnealedErgodicityAndTheorem1
/-! ### 5. Remark 1: Deterministic Cylinders and the Szabó–Valesin Conjecture -/
section SzaboValesinCylinder
/-- **Szabó–Valesin subcriticality for deterministic cylinders** (Remark 1, line 349):
for any locally finite, connected, quasi-transitive simple graph `G`, any finite vertex subset
`F ⊆ V`, any `p < p_c(G □ hasse ℤ)`, and any `q < 1`, the cylinder `F ×ˢ Set.univ` satisfies
`inhomBondTheta (G □ hasse ℤ) (F ×ˢ Set.univ) p q (o, 0) = 0`. -/
theorem inhomBondTheta_cylinder_eq_zero_of_lt_bondCritProb {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (o : V)
    {F : Set V} (hF : F.Finite) {p q : unitInterval}
    (hp : (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0)) (hq : (q : ℝ) < 1) :
    inhomBondTheta (G □ hasse ℤ) (F ×ˢ Set.univ) p q (o, 0) = 0 := by
  have _ : Countable V := hconn.countable_of_locallyFinite
  by_cases hpq : p ≤ q
  · classical
    let r₀ : ℕ := hF.toFinset.sup (G.dist o) + 1
    let r_pnat : ℕ+ := ⟨r₀, Nat.succ_pos _⟩
    let μ : Measure ℕ+ := Measure.dirac r_pnat
    have hae := inhomBondTheta_overlap_eq_zero_ae_of_integrable hconn hqt o (μ := μ)
      (integrable_dirac (by simp)) hp hq
    have hae_const : ∀ᵐ Λ ∂(envMeasure μ), ∀ z : ℤ, Λ z = r_pnat :=
      ae_all_iff.mpr fun z ↦ ae_iff.mpr (by
        change envMeasure μ ((fun Λ : ℤ → ℕ+ ↦ Λ z) ⁻¹' {r_pnat}ᶜ) = 0
        rw [← Measure.map_apply (measurable_pi_apply z) .of_discrete, envMeasure_def,
          Measure.infinitePi_map_eval]; simp [μ])
    obtain ⟨Λ, hΛ_zero, hΛ_const⟩ := (hae.and hae_const).exists
    have hsub : F ×ˢ (Set.univ : Set ℤ) ⊆ overlapRegion G o Λ := fun ⟨v, z⟩ ⟨hvF, _⟩ ↦ by
      rw [mem_overlapRegion]; refine ⟨z, ?_⟩
      rw [mem_overlapBox, hΛ_const z, mem_metricBall_iff, ← (hconn o v).coe_dist_eq_edist]
      have hdist : G.dist o v ≤ r₀ :=
        (Finset.le_sup (f := G.dist o) (hF.mem_toFinset.mpr hvF)).trans (Nat.le_succ _)
      exact ⟨Nat.cast_le.mpr hdist, by dsimp [r_pnat]; omega, by dsimp [r_pnat]; omega⟩
    exact le_antisymm
      ((inhomBondTheta_mono_region (G □ hasse ℤ) hsub hpq (o, 0)).trans_eq hΛ_zero)
      measureReal_nonneg
  · have hle_p := inhomBondTheta_mono_q (G □ hasse ℤ) (F ×ˢ Set.univ) p (le_of_not_ge hpq) (o, 0)
    rw [inhomBondTheta_same] at hle_p
    exact le_antisymm (hle_p.trans_eq <| (G □ hasse ℤ).bondTheta_eq_zero_of_lt_bondCritProb
      (hconn.boxProd connected_hasse_int) hp (o, 0)) measureReal_nonneg
/-- **Szabó–Valesin lower bound for deterministic cylinders** (Remark 1, line 349):
for any locally finite, connected, quasi-transitive simple graph `G`, any finite vertex set
`F ⊆ V`, and any `q ∈ [0, 1)`, `(G □ hasse ℤ).bondCritProb (o, 0)` bounds
`inhomCritProbCurve (G □ hasse ℤ) (F ×ˢ Set.univ) (o, 0) q` from below. -/
theorem bondCritProb_le_inhomCritProbCurve_cylinder {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (o : V)
    {F : Set V} (hF : F.Finite) {q : unitInterval} (hq_lt : (q : ℝ) < 1) :
    (G □ hasse ℤ).bondCritProb (o, 0) ≤
      inhomCritProbCurve (G □ hasse ℤ) (F ×ˢ Set.univ) (o, 0) q := by
  let H := G □ hasse ℤ
  rcases eq_or_lt_of_le (H.bondCritProb_mem_Icc (o, 0)).1 with hpc0 | hpc_pos
  · rw [← hpc0]; exact (inhomCritProbCurve_mem_Icc H (F ×ˢ Set.univ) (o, 0) q).1
  · rw [inhomCritProbCurve_def]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let p₀ : unitInterval := ⟨max 0 (H.bondCritProb (o, 0) - ε / 2), le_max_left _ _,
      max_le zero_le_one (by linarith [(H.bondCritProb_mem_Icc (o, 0)).2])⟩
    have hp₀_lt : (p₀ : ℝ) < H.bondCritProb (o, 0) := max_lt hpc_pos (by linarith)
    have hzero := inhomBondTheta_cylinder_eq_zero_of_lt_bondCritProb hconn hqt o hF hp₀_lt hq_lt
    let Z : Set unitInterval := {p : unitInterval | inhomBondTheta H (F ×ˢ Set.univ) p q (o, 0) = 0}
    have hle_sup : (p₀ : ℝ) ≤ sSup ((Subtype.val : unitInterval → ℝ) '' Z) :=
      le_csSup (bddAbove_Icc.mono (Subtype.coe_image_subset _ _)) ⟨p₀, hzero, rfl⟩
    have hge : H.bondCritProb (o, 0) - ε / 2 ≤ (p₀ : ℝ) := le_max_right _ _
    dsimp only [Z] at hle_sup; linarith
/-- **Szabó–Valesin constant critical curve theorem** (Remark 1, lines 215 & 349):
for any locally finite, connected, quasi-transitive simple graph `G`, any finite vertex set
`F ⊆ V`, and any supercritical reinforced parameter `q ∈ (p_c(G □ hasse ℤ), 1)`,
`inhomCritProbCurve (G □ hasse ℤ) (F ×ˢ Set.univ) (o, 0) q =
  (G □ hasse ℤ).bondCritProb (o, 0)`. -/
theorem inhomCritProbCurve_cylinder_eq_bondCritProb {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (o : V)
    {F : Set V} (hF : F.Finite) {q : unitInterval}
    (hq_gt : (G □ hasse ℤ).bondCritProb (o, 0) < (q : ℝ)) (hq_lt : (q : ℝ) < 1) :
    inhomCritProbCurve (G □ hasse ℤ) (F ×ˢ Set.univ) (o, 0) q =
      (G □ hasse ℤ).bondCritProb (o, 0) := by
  have _ : Countable V := hconn.countable_of_locallyFinite
  let H := G □ hasse ℤ
  have hconn_prod : H.Connected := hconn.boxProd connected_hasse_int
  refine le_antisymm ?_ (bondCritProb_le_inhomCritProbCurve_cylinder hconn hqt o hF hq_lt)
  rw [inhomCritProbCurve_def]
  set S_zero := (Subtype.val : unitInterval → ℝ) ''
    {p : unitInterval | inhomBondTheta H (F ×ˢ Set.univ) p q (o, 0) = 0}
  rcases S_zero.eq_empty_or_nonempty with hE | hNE
  · rw [hE, Real.sSup_empty]; exact (H.bondCritProb_mem_Icc (o, 0)).1
  · refine csSup_le hNE ?_
    rintro _ ⟨p, hp0, rfl⟩; by_contra! hgt
    let r : unitInterval := ⟨min (p : ℝ) (q : ℝ), le_min p.2.1 q.2.1, min_le_of_left_le p.2.2⟩
    have hr_pos : 0 < H.bondTheta r (o, 0) :=
      H.bondTheta_pos_of_bondCritProb_lt hconn_prod (lt_min hgt hq_gt) (o, 0)
    have hprof_le : (fun _ : H.edgeSet ↦ r) ≤ inhomBondProfile H (F ×ˢ Set.univ) p q := fun e ↦ by
      by_cases he : edgeInRegion (F ×ˢ Set.univ) e
      · rw [inhomBondProfile_of_mem H he]; exact Subtype.coe_le_coe.mp (min_le_right _ _)
      · rw [inhomBondProfile_of_notMem H he]; exact Subtype.coe_le_coe.mp (min_le_left _ _)
    have hle_theta : H.bondTheta r (o, 0) ≤ inhomBondTheta H (F ×ˢ Set.univ) p q (o, 0) := by
      rw [H.bondTheta_def, H.bondMeasure_def, bernoulliHomMeasure_def, inhomBondTheta_def,
        inhomBondMeasure_def]
      exact bernoulliProdMeasure_real_mono_of_isUpperSet hprof_le
        (H.isUpperSet_bondInfClusterEvent (o, 0)) (H.measurableSet_bondInfClusterEvent (o, 0))
    have hp0' : inhomBondTheta H (F ×ˢ Set.univ) p q (o, 0) = 0 := hp0
    linarith
end SzaboValesinCylinder
/-! ### 6. Concrete `[Nontrivial]` Witnesses -/
section Witnesses
/-- `[Nontrivial]` positive witness for `overlapGoodEnv` and `overlapConeDisconnEvent` on
`hasse ℤ`: for `g(x) = max 1 (x / 4)` and `n₀ = 2`, the constant environment `Λ ≡ 1` lies in
`overlapGoodEnv (hasse ℤ) 0 g 2` and the empty configuration disconnects the cones. -/
theorem exists_nontrivial_overlapGoodEnv_witness :
    ∃ (g : ℝ → ℝ) (n₀ : ℕ) (Λ : ℤ → ℕ+)
      (ω : ((hasse ℤ) □ (hasse ℤ)).edgeSet → Bool),
      1 ≤ n₀ ∧ Λ ∈ overlapGoodEnv (hasse ℤ) 0 g n₀ ∧
      ω ∈ overlapConeDisconnEvent (hasse ℤ) 0 g n₀ := by
  let g : ℝ → ℝ := fun x ↦ max 1 (x / 4)
  refine ⟨g, 2, fun _ ↦ 1, fun _ ↦ false, by decide, ?_, ?_⟩
  · refine overlapGoodEnv_of_le (hasse ℤ) 0 (g := g) (n₀ := 2)
      (fun n hn ↦ ?_) (fun _ _ ↦ by simp [g]) (fun _ _ ↦ by simp [g]) (fun _ _ ↦ by simp [g])
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [g]; exact max_le (by linarith) (by linarith)
  · rw [mem_overlapConeDisconnEvent]
    rintro ⟨u, hu, w, hw, hreach⟩
    rw [bondOpenGraph_false, reachable_bot] at hreach; subst hreach
    exact Set.disjoint_left.mp
      (disjoint_overlapUpCone_overlapDownCone (hasse ℤ) 0 g (by decide : 1 ≤ 2)) hu hw
/-- `[Nontrivial]` negative witness for `overlapGoodEnv` on `hasse ℤ`: for `g(x) = max 1 (x / 4)`
and `n₀ = 2`, the constant environment `Λ ≡ 5` violates `overlapGoodEnv (hasse ℤ) 0 g 2`, and the
all-open configuration connects `overlapUpCone` to `overlapDownCone`. -/
theorem exists_nontrivial_not_overlapGoodEnv_witness :
    ∃ (g : ℝ → ℝ) (n₀ : ℕ) (Λ : ℤ → ℕ+)
      (ω : ((hasse ℤ) □ (hasse ℤ)).edgeSet → Bool),
      1 ≤ n₀ ∧ Λ ∉ overlapGoodEnv (hasse ℤ) 0 g n₀ ∧
      ω ∉ overlapConeDisconnEvent (hasse ℤ) 0 g n₀ := by
  let g : ℝ → ℝ := fun x ↦ max 1 (x / 4)
  refine ⟨g, 2, fun _ ↦ 5, fun _ ↦ true, by decide, ?_, ?_⟩
  · intro hgood
    have hmid := hgood.2.2 0 ⟨by decide, by decide⟩
    dsimp [g] at hmid; norm_num at hmid
  · rw [mem_overlapConeDisconnEvent, not_not]
    have h0_ball : (0 : ℤ) ∈ realMetricBall (hasse ℤ) 0 (g ((4 : ℕ) : ℝ)) :=
      self_mem_realMetricBall (hasse ℤ) 0 (le_trans zero_le_one (le_max_left _ _))
    have hu : ((0 : ℤ), (2 : ℤ)) ∈ overlapUpCone (hasse ℤ) 0 g 2 :=
      (mem_overlapUpCone (hasse ℤ) 0 g 2).mpr ⟨4, le_rfl, h0_ball, by norm_num⟩
    have hw : ((0 : ℤ), (-2 : ℤ)) ∈ overlapDownCone (hasse ℤ) 0 g 2 :=
      (mem_overlapDownCone (hasse ℤ) 0 g 2).mpr ⟨4, le_rfl, h0_ball, by norm_num⟩
    refine ⟨(0, 2), hu, (0, -2), hw, ?_⟩
    rw [bondOpenGraph_true]
    exact (connected_hasse_int.boxProd connected_hasse_int) (0, 2) (0, -2)
end Witnesses
end Papers.arxiv_2406_08614
