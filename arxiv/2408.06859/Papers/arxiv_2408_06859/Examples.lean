module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Gantert, Timo Vilkas, "The averaging
   process on infinite graphs", arXiv:2408.06859v1, https://arxiv.org/abs/2408.06859. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06859.ConvergenceL2
public import Papers.arxiv_2408_06859.FiniteConsensus
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import TauCeti.Probability.PointProcess.Poisson.Construction
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization

/-!
# Concrete Intended-Domain Instantiations

This module verifies that the hypotheses of the main results in
`Papers.arxiv_2408_06859` are jointly satisfiable on concrete intended-domain objects:

* `intLineGraph` (`SimpleGraph ℤ` with nearest-neighbor edges `|x - y| = 1`): connected,
  bounded degree `2`, and infinite (`[Infinite ℤ]`).
* `canonClockLaw` and `canonAveragingMeasure`: canonical product probability space
  `(G.edgeSet → Measure ℝ) × (V → ℝ)` carrying independent homogeneous rate-`r` Poisson edge
  clocks and independent i.i.d. symmetric Rademacher (`±1`) initial opinions.
* `tendsto_eLpNorm_intLineGraph_rademacher`: concrete instantiation of Theorem 1.1
  (`tendsto_eLpNorm_avgProcess_constWeight_sub_mean`) on the 1D integer lattice `ℤ` with rate `1`
  and weight `1 / 2`.
* `tendsto_completeTwo_consensus_ae`: concrete instantiation of Lemma 2.6
  (`tendsto_avgProcess_finite_ae`) on the two-vertex complete graph
  `SimpleGraph.completeGraph (Fin 2)`.

## Source correspondence

* `main.tex` (`arXiv:2408.06859v1`): Section 1 (the 1D lattice `ℤ`
  and bounded-degree infinite graphs, lines 30–35 and 166–170) and Lemma 2.6 (lines 293–297).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_06859

section IntendedDomainExamples

/-! ### 1D integer lattice `ℤ` -/

/-- The nearest-neighbor simple graph on `ℤ` where `x` and `y` are adjacent iff `|x - y| = 1`. -/
def intLineGraph : SimpleGraph ℤ :=
  SimpleGraph.fromRel fun x y : ℤ ↦ |x - y| = 1

/-- Adjacency characterization for `intLineGraph`. -/
theorem intLineGraph_adj (x y : ℤ) :
    intLineGraph.Adj x y ↔ x ≠ y ∧ (|x - y| = 1 ∨ |y - x| = 1) :=
  SimpleGraph.fromRel_adj _ x y

private theorem intLineGraph_adj_add_one (x : ℤ) : intLineGraph.Adj x (x + 1) := by
  rw [intLineGraph_adj]
  refine ⟨by omega, Or.inl ?_⟩
  have h : x - (x + 1) = -1 := by ring
  rw [h]
  rfl

private theorem intLineGraph_reachable_add_nat (x : ℤ) (n : ℕ) :
    intLineGraph.Reachable x (x + (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : intLineGraph.Reachable (x + (n : ℤ)) (x + ((n + 1 : ℕ) : ℤ)) := by
      have heq : x + ((n + 1 : ℕ) : ℤ) = (x + (n : ℤ)) + 1 := by push_cast; ring
      rw [heq]
      exact (intLineGraph_adj_add_one (x + (n : ℤ))).reachable
    exact ih.trans hstep

/-- The nearest-neighbor graph `intLineGraph` on `ℤ` is connected. -/
theorem intLineGraph_connected : intLineGraph.Connected where
  preconnected x y := by
    rcases le_total x y with hxy | hyx
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxy)
      have hy : y = x + (n : ℤ) := by linarith
      rw [hy]
      exact intLineGraph_reachable_add_nat x n
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hyx)
      have hx : x = y + (n : ℤ) := by linarith
      rw [hx]
      exact (intLineGraph_reachable_add_nat y n).symm

/-- Every vertex of `intLineGraph` has at most `2` neighbors (`x - 1` and `x + 1`). -/
theorem intLineGraph_hasBoundedDegree : intLineGraph.HasBoundedDegree 2 := by
  rw [SimpleGraph.hasBoundedDegree_iff_finite_ncard_le]
  intro x
  have hsub : intLineGraph.neighborSet x ⊆ ({x - 1, x + 1} : Set ℤ) := by
    intro y hy
    rw [SimpleGraph.mem_neighborSet, intLineGraph_adj] at hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hy with ⟨_, h | h⟩ <;> rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h <;> omega
  refine ⟨({x - 1, x + 1} : Set ℤ).toFinite.subset hsub, ?_⟩
  calc
    (intLineGraph.neighborSet x).ncard ≤ ({x - 1, x + 1} : Set ℤ).ncard :=
      Set.ncard_le_ncard hsub ({x - 1, x + 1} : Set ℤ).toFinite
    _ ≤ 2 := by
      calc
        ({x - 1, x + 1} : Set ℤ).ncard ≤ ({x + 1} : Set ℤ).ncard + 1 :=
          Set.ncard_insert_le (x - 1) {x + 1}
        _ = 2 := by simp

/-! ### Canonical product probability space for clocks and Rademacher opinions -/

private theorem sigmaFinite_edgeIntensity_aux (r : ℝ) : SigmaFinite (edgeIntensity r) := by
  have hfin : IsFiniteMeasureOnCompacts (edgeIntensity r) := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [edgeIntensity_def, smul_apply, Measure.restrict_apply hK.measurableSet, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono Set.inter_subset_left).trans_lt hK.measure_lt_top)
  infer_instance

/-- The symmetric Rademacher probability law `½ δ_{-1} + ½ δ_1` on `ℝ`. -/
def rademacherLaw : Measure ℝ :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) + ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ))

private theorem isProbabilityMeasure_rademacherLaw : IsProbabilityMeasure rademacherLaw := by
  refine ⟨?_⟩
  simp only [rademacherLaw, add_apply, smul_apply, Measure.dirac_apply,
    Set.mem_univ, Set.indicator_of_mem, smul_eq_mul, one_div, Pi.one_apply, mul_one]
  exact ENNReal.inv_two_add_inv_two

private theorem isPoissonRandomMeasure_poissonLaw_aux {X : Type*} [MeasurableSpace X]
    (Λ : Measure X) [SigmaFinite Λ] :
    TauCeti.Probability.IsPoissonRandomMeasure Λ.poissonLaw id Λ :=
  TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
    fun _ hf ↦ Measure.laplaceFunctional_poissonLaw Λ hf

/-- Product law of independent rate-`r` edge Poisson clocks on `G.edgeSet → Measure ℝ`. -/
def canonClockLaw {V : Type*} (G : SimpleGraph V) (r : ℝ) : Measure (G.edgeSet → Measure ℝ) :=
  have : SigmaFinite (edgeIntensity r) := sigmaFinite_edgeIntensity_aux r
  have : IsProbabilityMeasure (edgeIntensity r).poissonLaw :=
    (isPoissonRandomMeasure_poissonLaw_aux (edgeIntensity r)).isProbabilityMeasure
  Measure.infinitePi fun _ : G.edgeSet ↦ (edgeIntensity r).poissonLaw

private theorem isProbabilityMeasure_canonClockLaw {V : Type*} (G : SimpleGraph V) (r : ℝ) :
    IsProbabilityMeasure (canonClockLaw G r) := by
  have : SigmaFinite (edgeIntensity r) := sigmaFinite_edgeIntensity_aux r
  have : IsProbabilityMeasure (edgeIntensity r).poissonLaw :=
    (isPoissonRandomMeasure_poissonLaw_aux (edgeIntensity r)).isProbabilityMeasure
  unfold canonClockLaw
  infer_instance

/-- Joint product probability measure `(canonClockLaw G r).prod (Measure.infinitePi rademacherLaw)`
on `(G.edgeSet → Measure ℝ) × (V → ℝ)`. -/
def canonAveragingMeasure {V : Type*} (G : SimpleGraph V) (r : ℝ) :
    Measure ((G.edgeSet → Measure ℝ) × (V → ℝ)) :=
  have : IsProbabilityMeasure rademacherLaw := isProbabilityMeasure_rademacherLaw
  (canonClockLaw G r).prod (Measure.infinitePi fun _ : V ↦ rademacherLaw)

private theorem isProbabilityMeasure_canonAveragingMeasure {V : Type*}
    (G : SimpleGraph V) (r : ℝ) :
    IsProbabilityMeasure (canonAveragingMeasure G r) := by
  have : IsProbabilityMeasure (canonClockLaw G r) := isProbabilityMeasure_canonClockLaw G r
  have : IsProbabilityMeasure rademacherLaw := isProbabilityMeasure_rademacherLaw
  unfold canonAveragingMeasure
  infer_instance

private theorem iIndepFun_comp_map_eval {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {Q : Measure (ι → α)} {π : Ω → ι → α}
    (hπ : Measurable π) (hmap : P.map π = Q)
    (hind : ProbabilityTheory.iIndepFun (fun i (ξ : ι → α) ↦ ξ i) Q) :
    ProbabilityTheory.iIndepFun (fun i ω ↦ π ω i) P := by
  classical
  rw [ProbabilityTheory.iIndepFun_iff] at hind ⊢
  intro s f' hf'
  have hex : ∀ i : ι, ∃ g' : Set α, MeasurableSet g' ∧
      ∀ hi : i ∈ s, (fun ω ↦ π ω i) ⁻¹' g' = f' i := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨g', hg', heq⟩ := hf' i hi
      exact ⟨g', hg', fun _ ↦ heq⟩
    · exact ⟨Set.univ, MeasurableSet.univ, fun h ↦ absurd h hi⟩
  choose g' hg' heq using hex
  have hpre : ∀ i ∈ s, π ⁻¹' ((fun ξ : ι → α ↦ ξ i) ⁻¹' g' i) = f' i := fun i hi ↦ heq i hi
  have hinter : (⋂ i ∈ s, f' i) = π ⁻¹' (⋂ i ∈ s, (fun ξ : ι → α ↦ ξ i) ⁻¹' g' i) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h i hi ↦ by have hm := h i hi; rw [← hpre i hi] at hm; exact hm,
      fun h i hi ↦ by rw [← hpre i hi]; exact h i hi⟩
  have hm_inter : MeasurableSet (⋂ i ∈ s, (fun ξ : ι → α ↦ ξ i) ⁻¹' g' i) :=
    Finset.measurableSet_biInter s fun i hi ↦ (measurable_pi_apply i) (hg' i)
  rw [hinter, ← Measure.map_apply hπ hm_inter, hmap]
  rw [hind s fun i hi ↦ ⟨g' i, hg' i, rfl⟩]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← hpre i hi, ← Measure.map_apply hπ ((measurable_pi_apply i) (hg' i)), hmap]

private theorem indepFun_snd_fst_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    ProbabilityTheory.IndepFun (Prod.snd : Ω₁ × Ω₂ → Ω₂) (Prod.fst : Ω₁ × Ω₂ → Ω₁)
      (P₁.prod P₂) := by
  rw [ProbabilityTheory.IndepFun_iff]
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  have hinter : (Prod.snd ⁻¹' A) ∩ (Prod.fst ⁻¹' B) = B ×ˢ A := by
    ext ⟨x, y⟩
    simp [and_comm]
  have hsnd : (Prod.snd : Ω₁ × Ω₂ → Ω₂) ⁻¹' A = Set.univ ×ˢ A := by
    ext ⟨x, y⟩; simp
  have hfst : (Prod.fst : Ω₁ × Ω₂ → Ω₁) ⁻¹' B = B ×ˢ Set.univ := by
    ext ⟨x, y⟩; simp
  rw [hinter, hsnd, hfst, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, one_mul, mul_one, mul_comm]

private theorem isEdgePoissonClocks_canonAveragingMeasure {V : Type*}
    (G : SimpleGraph V) (r : ℝ) :
    IsEdgePoissonClocks G r (canonAveragingMeasure G r) (fun e ω ↦ ω.1 e) := by
  have : SigmaFinite (edgeIntensity r) := sigmaFinite_edgeIntensity_aux r
  have hprm0 := isPoissonRandomMeasure_poissonLaw_aux (edgeIntensity r)
  have : IsProbabilityMeasure (edgeIntensity r).poissonLaw := hprm0.isProbabilityMeasure
  have : IsProbabilityMeasure (canonClockLaw G r) := isProbabilityMeasure_canonClockLaw G r
  have : IsProbabilityMeasure rademacherLaw := isProbabilityMeasure_rademacherLaw
  have : IsProbabilityMeasure (Measure.infinitePi fun _ : V ↦ rademacherLaw) := inferInstance
  have hmap_fst : (canonAveragingMeasure G r).map Prod.fst = canonClockLaw G r := by
    simp [canonAveragingMeasure, Measure.map_fst_prod]
  refine ⟨fun e ↦ ?_, ?_⟩
  · have heval : (canonClockLaw G r).map (fun ξ : G.edgeSet → Measure ℝ ↦ ξ e) =
        (edgeIntensity r).poissonLaw :=
      Measure.infinitePi_map_eval (fun _ : G.edgeSet ↦ (edgeIntensity r).poissonLaw) e
    have hlaw_e : (canonAveragingMeasure G r).map (fun ω ↦ ω.1 e) =
        (edgeIntensity r).poissonLaw := by
      have hcomp : (fun ω : (G.edgeSet → Measure ℝ) × (V → ℝ) ↦ ω.1 e) =
          (fun ξ : G.edgeSet → Measure ℝ ↦ ξ e) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply e) measurable_fst, hmap_fst, heval]
    have hident : ProbabilityTheory.IdentDistrib id (fun ω ↦ ω.1 e)
        (edgeIntensity r).poissonLaw (canonAveragingMeasure G r) :=
      { aemeasurable_fst := aemeasurable_id
        aemeasurable_snd := ((measurable_pi_apply e).comp measurable_fst).aemeasurable
        map_eq := by rw [Measure.map_id, hlaw_e] }
    exact hprm0.of_identDistrib ((measurable_pi_apply e).comp measurable_fst) hident
  · exact iIndepFun_comp_map_eval measurable_fst hmap_fst
      (ProbabilityTheory.iIndepFun_infinitePi fun _ : G.edgeSet ↦ measurable_id)

/-! ### Instantiation of Theorem 1.1 on `ℤ` and Lemma 2.5 on `K₂` -/

/-- Concrete instantiation of Theorem 1.1 (`tendsto_eLpNorm_avgProcess_constWeight_sub_mean`)
on the 1D integer lattice `ℤ` at Poisson clock rate `1`, constant weight `1 / 2`, and i.i.d.
symmetric Rademacher (`±1`) initial opinions (mean `0`): at every vertex `v : ℤ`, the `L^2`
norm of the averaging process converges to `0` as `t → ∞`. -/
theorem tendsto_eLpNorm_intLineGraph_rademacher (v : ℤ) :
    Filter.Tendsto
      (fun t : ℝ ↦
        eLpNorm
          (fun ω : (intLineGraph.edgeSet → Measure ℝ) × (ℤ → ℝ) ↦
            avgProcess intLineGraph 2 1 (fun _ _ ↦ 1 / 2) (fun e ↦ ω.1 e) t
              (fun u ↦ ω.2 u) v - 0)
          2 (canonAveragingMeasure intLineGraph 1))
      Filter.atTop (nhds 0) := by
  let P := canonAveragingMeasure intLineGraph 1
  have : IsProbabilityMeasure P := isProbabilityMeasure_canonAveragingMeasure intLineGraph 1
  have : IsProbabilityMeasure rademacherLaw := isProbabilityMeasure_rademacherLaw
  have : IsProbabilityMeasure (canonClockLaw intLineGraph 1) :=
    isProbabilityMeasure_canonClockLaw intLineGraph 1
  have : IsProbabilityMeasure (Measure.infinitePi fun _ : ℤ ↦ rademacherLaw) := inferInstance
  have hN : IsEdgePoissonClocks intLineGraph 1 P (fun e ω ↦ ω.1 e) :=
    isEdgePoissonClocks_canonAveragingMeasure intLineGraph 1
  have hmap_snd : P.map Prod.snd = Measure.infinitePi fun _ : ℤ ↦ rademacherLaw := by
    simp [P, canonAveragingMeasure, Measure.map_snd_prod]
  have hlaw_u : ∀ u : ℤ, P.map (fun ω ↦ ω.2 u) = rademacherLaw := by
    intro u
    have hcomp : (fun ω : (intLineGraph.edgeSet → Measure ℝ) × (ℤ → ℝ) ↦ ω.2 u) =
        (fun η : ℤ → ℝ ↦ η u) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply u) measurable_snd, hmap_snd,
      Measure.infinitePi_map_eval (fun _ : ℤ ↦ rademacherLaw) u]
  have hη₀_meas : ∀ u : ℤ, Measurable (fun ω : (intLineGraph.edgeSet → Measure ℝ) × (ℤ → ℝ) ↦
      ω.2 u) := fun u ↦ (measurable_pi_apply u).comp measurable_snd
  have hη₀_memLp : ∀ u : ℤ, MemLp (fun ω : (intLineGraph.edgeSet → Measure ℝ) × (ℤ → ℝ) ↦
      ω.2 u) 2 P := by
    intro u
    refine MemLp.of_bound (hη₀_meas u).aestronglyMeasurable 1 ?_
    have hae_rad : rademacherLaw {x : ℝ | ¬‖x‖ ≤ 1} = 0 := by
      have hset : {x : ℝ | ¬‖x‖ ≤ 1} ⊆ ({-1, 1} : Set ℝ)ᶜ := by
        intro x hx
        simp only [Set.mem_ofPred_eq, not_le, Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at hx ⊢
        constructor <;> intro h <;> subst h <;> norm_num at hx
      refine measure_mono_null hset ?_
      simp [rademacherLaw]
    have hm : MeasurableSet {x : ℝ | ‖x‖ ≤ 1} := measurableSet_le measurable_norm measurable_const
    have hset_eq : {a : (intLineGraph.edgeSet → Measure ℝ) × (ℤ → ℝ) | ¬‖a.2 u‖ ≤ 1} =
        (fun ω ↦ ω.2 u) ⁻¹' {x : ℝ | ‖x‖ ≤ 1}ᶜ := rfl
    rw [ae_iff, hset_eq, ← Measure.map_apply (hη₀_meas u) hm.compl, hlaw_u u]
    exact hae_rad
  have hη₀_mean : ∀ u : ℤ, ∫ ω, ω.2 u ∂P = 0 := by
    intro u
    have hident : ProbabilityTheory.IdentDistrib id (fun ω ↦ ω.2 u) rademacherLaw P :=
      { aemeasurable_fst := aemeasurable_id
        aemeasurable_snd := (hη₀_meas u).aemeasurable
        map_eq := by rw [Measure.map_id, hlaw_u u] }
    rw [← hident.integral_eq]
    rw [rademacherLaw, integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp only [id_eq, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
      norm_num
    · exact Integrable.smul_measure (integrable_dirac (by norm_num)) (by norm_num)
    · exact Integrable.smul_measure (integrable_dirac (by norm_num)) (by norm_num)
  have hη₀_indep : ProbabilityTheory.iIndepFun
      (fun (u : ℤ) (ω : (intLineGraph.edgeSet → Measure ℝ) × (ℤ → ℝ)) ↦ ω.2 u) P :=
    iIndepFun_comp_map_eval measurable_snd hmap_snd
      (ProbabilityTheory.iIndepFun_infinitePi fun _ : ℤ ↦ measurable_id)
  have hindep : ProbabilityTheory.IndepFun
      (fun (ω : (intLineGraph.edgeSet → Measure ℝ) × (ℤ → ℝ)) (w : ℤ) ↦ ω.2 w)
      (fun ω e ↦ ω.1 e) P :=
    indepFun_snd_fst_prod (canonClockLaw intLineGraph 1)
      (Measure.infinitePi fun _ : ℤ ↦ rademacherLaw)
  have hident : ∀ u w : ℤ, ProbabilityTheory.IdentDistrib
      (fun ω : (intLineGraph.edgeSet → Measure ℝ) × (ℤ → ℝ) ↦ ω.2 u)
      (fun ω ↦ ω.2 w) P P := fun u w ↦
    { aemeasurable_fst := (hη₀_meas u).aemeasurable
      aemeasurable_snd := (hη₀_meas w).aemeasurable
      map_eq := by rw [hlaw_u u, hlaw_u w] }
  exact tendsto_eLpNorm_avgProcess_constWeight_sub_mean
    intLineGraph_connected intLineGraph_hasBoundedDegree zero_lt_one hN
    ⟨by norm_num, le_rfl⟩ hη₀_meas hη₀_memLp hη₀_mean hη₀_indep hindep hident v

/-- Concrete instantiation of Lemma 2.6 (`tendsto_avgProcess_finite_ae`) on the two-vertex
complete graph `SimpleGraph.completeGraph (Fin 2)` with rate `1`, weight `1 / 2`, and initial
opinions `(0, 1)`: almost surely both vertices converge to `1 / 2` as `t → ∞`. -/
theorem tendsto_completeTwo_consensus_ae :
    ∀ᵐ ω ∂(canonAveragingMeasure (SimpleGraph.completeGraph (Fin 2)) 1),
      ∀ v : Fin 2,
        Filter.Tendsto
          (fun t : ℝ ↦
            avgProcess (SimpleGraph.completeGraph (Fin 2)) 1 1 (fun _ _ ↦ 1 / 2)
              (fun e ↦ ω.1 e) t (fun u : Fin 2 ↦ (u.val : ℝ)) v)
          Filter.atTop (nhds (1 / 2)) := by
  let G := SimpleGraph.completeGraph (Fin 2)
  have hconn : G.Connected := SimpleGraph.connected_top
  have hG : G.HasBoundedDegree 1 := by
    rw [SimpleGraph.hasBoundedDegree_iff_finite_ncard_le]
    intro x
    refine ⟨Set.toFinite _, ?_⟩
    have hsub : G.neighborSet x ⊆ ({x} : Set (Fin 2))ᶜ := by
      intro y hy
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.top_adj] at hy
      exact hy.symm
    calc
      (G.neighborSet x).ncard ≤ ({x} : Set (Fin 2))ᶜ.ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 1 := by
        rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hN := isEdgePoissonClocks_canonAveragingMeasure G 1
  have hmean :
      ((∑ u : Fin 2, (u.val : ℝ)) / (Fintype.card (Fin 2) : ℝ)) = 1 / 2 := by
    norm_num [Fin.sum_univ_two]
  have hres := tendsto_avgProcess_finite_ae hconn hG zero_lt_one hN
    (by norm_num) le_rfl (fun _ _ ↦ ⟨le_rfl, by norm_num⟩) (fun u _ ↦ (u.val : ℝ))
  simpa only [hmean] using hres

end IntendedDomainExamples

end Papers.arxiv_2408_06859
end
