module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Martyn, "The discrete charm of
   iterated function systems. A computer scientist's perspective on approximation of IFS
   invariant sets and measures", arXiv:2410.15139, https://arxiv.org/abs/2410.15139v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15139.DiscreteIFS
public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation

import TauCeti.Probability.Kernel.ClosedClass.Invariance
import TauCeti.Probability.MarkovChain.ClosedClass

/-!
# Hyperbolic IFS Discretizations, Shadowing, and Hausdorff Convergence

Formalization of Section 6.4 (`\label{sec_RIA_hyperbolic}`, lines 897–1018) of Tomasz Martyn,
*"The discrete charm of iterated function systems. A computer scientist's perspective on
approximation of IFS invariant sets and measures"*, `arXiv:2410.15139v1`:

* Theorem 6.7: `difs_contraction_ball` — forward-invariant finite open ball
  $S = B(o, r + \varepsilon) \cap \mathcal{D}^n(\delta)$, nonemptiness, finiteness, and inclusion
  of all recurrent states $\mathcal{A} \subseteq S$.
* Remark 6.3: `ifs_mapsTo_ball_and_attractor_subset` — forward-invariant
  open/closed balls and attractor localization $A_\infty \subseteq \overline{B}(o, r + \varepsilon)$
  for the continuous hyperbolic IFS.
* Corollary 6.8: `coro_difs_contr`,
  `existsUnique_invariant_probability_of_singleton_component`, and
  `existsUnique_invariant_probability_of_periodicCore_subset_basin` — positive recurrence,
  a.s. escape from transient states, and sufficient uniqueness criteria.
* Lemma 6.9: `orbit`, `dist_orbit_roundoff_le`,
  `dist_wordMap_roundoff_le`, and `exists_difs_and_ifs_shadowing_paths` — IFS/DIFS orbit shadowing.
* Theorem 6.10 and Corollary 6.11:
  `hausdorffDist_posRecurrentClass_attractor_le`, `dist_posRecurrentClassCompact_attractor_le`,
  `forall_pos_exists_delta_hausdorffDist_lt`, and
  `tendsto_hausdorffDist_posRecurrentClass_attractor_zero` — Hausdorff convergence of every
  positive recurrent class to $A_\infty$ as $\delta \to 0^+$.

* Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2410_15139

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Lattice Countability, Closed-Class Markov Transfer, and Roundoff Bridge -/

section LatticeBridge

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `discretizationLattice b δ` is countable as a subtype of `E`. -/
instance instCountableDiscretizationLattice (b : Module.Basis (Fin n) ℝ E) (δ : ℝ) :
    Countable (discretizationLattice b δ) :=
  (countable_discretizationLattice b δ).to_subtype

private lemma roundoffMap_iterate_eq_maps {ι : Type*} [Fintype ι] {b : Module.Basis (Fin n) ℝ E}
    {δ : ℝ} {w : ι → E → E} {d : DIFS (discretizationLattice b δ) ι}
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1) (i : ι)
    (x : discretizationLattice b δ) (k : ℕ) :
    ((d.maps i)^[k] x : E) = (roundoffMap b δ (w i))^[k] x.1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', hd i, ih]

private lemma isAbsorbingSet_preimage_iff {ι : Type*} [Fintype ι]
    {b : Module.Basis (Fin n) ℝ E} {δ : ℝ} {w : ι → E → E}
    {d : DIFS (discretizationLattice b δ) ι}
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1) (i : ι)
    {Λ : Set E} (hΛ : Λ ⊆ discretizationLattice b δ) :
    IsAbsorbingSet (d.maps i) Set.univ (Subtype.val ⁻¹' Λ) ↔
      IsAbsorbingSet (roundoffMap b δ (w i)) (discretizationLattice b δ) Λ := by
  have hmaps_lat : MapsTo (roundoffMap b δ (w i)) (discretizationLattice b δ)
      (discretizationLattice b δ) := mapsTo_roundoffMap_lattice b δ (w i)
  have hmaps_sub : MapsTo (d.maps i) Set.univ Set.univ := mapsTo_univ _ _
  have hne : (⟨0, zero_mem_discretizationLattice b δ⟩ : discretizationLattice b δ) ∈ Set.univ :=
    trivial
  refine ⟨fun h ↦ ⟨⟨0, zero_mem_discretizationLattice b δ⟩, hmaps_lat, hΛ, fun x hx ↦ ?_⟩,
    fun h ↦ ⟨⟨⟨0, zero_mem_discretizationLattice b δ⟩, hne⟩, hmaps_sub, Set.subset_univ _,
      fun x _ ↦ ?_⟩⟩
  · obtain ⟨N, hN⟩ := h.2.2.2 ⟨x, hx⟩ trivial
    refine ⟨N, fun k hk ↦ ?_⟩
    simpa only [Set.mem_preimage, roundoffMap_iterate_eq_maps hd i ⟨x, hx⟩ k] using hN k hk
  · obtain ⟨N, hN⟩ := h.2.2.2 x.1 x.2
    refine ⟨N, fun k hk ↦ ?_⟩
    simpa only [Set.mem_preimage, ← roundoffMap_iterate_eq_maps hd i x k] using hN k hk

private lemma periodicCore_maps_eq {ι : Type*} [Fintype ι]
    {b : Module.Basis (Fin n) ℝ E} {δ : ℝ} {w : ι → E → E}
    {d : DIFS (discretizationLattice b δ) ι}
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1) (i : ι) :
    periodicCore (d.maps i) Set.univ =
      Subtype.val ⁻¹' periodicCore (roundoffMap b δ (w i)) (discretizationLattice b δ) := by
  ext x
  simp only [mem_periodicCore_iff, Set.mem_univ, true_and, Set.mem_preimage, x.2]
  constructor
  · rintro ⟨p, hp0, hpx⟩
    refine ⟨p, hp0, ?_⟩
    change (roundoffMap b δ (w i))^[p] x.1 = x.1
    rw [← roundoffMap_iterate_eq_maps hd i x p, hpx.eq]
  · rintro ⟨p, hp0, hpx⟩
    refine ⟨p, hp0, Subtype.ext ?_⟩
    rw [roundoffMap_iterate_eq_maps hd i x p, hpx.eq]

lemma hasMinimalAbsorbingSet_of_isRoundoff {ι : Type*} [Fintype ι]
    {b : Module.Basis (Fin n) ℝ E} {δ : ℝ} (hδ : 0 < δ) {w : ι → E → E}
    {d : DIFS (discretizationLattice b δ) ι}
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1)
    {i : ι} {r : ℝ≥0} (hw : ContractingWith r (w i)) :
    HasMinimalAbsorbingSet (d.maps i) Set.univ := by
  rw [hasMinimalAbsorbingSet_iff, periodicCore_maps_eq hd i]
  exact (isAbsorbingSet_preimage_iff hd i Set.inter_subset_left).mpr
    (hasMinimalAbsorbingSet_contraction b hδ hw)

private lemma minimalAbsorbingComponents_preimage_eq {ι : Type*} [Fintype ι]
    {b : Module.Basis (Fin n) ℝ E} {δ : ℝ} {w : ι → E → E}
    {d : DIFS (discretizationLattice b δ) ι}
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1) (i : ι) :
    minimalAbsorbingComponents (d.maps i) Set.univ =
      (fun K : Set E ↦ (Subtype.val ⁻¹' K : Set (discretizationLattice b δ))) ''
        minimalAbsorbingComponents (roundoffMap b δ (w i)) (discretizationLattice b δ) := by
  have horb : ∀ x y : discretizationLattice b δ,
      OrbRel (d.maps i) x y ↔ OrbRel (roundoffMap b δ (w i)) x.1 y.1 := fun x y ↦ by
    simp only [orbRel_def, Subtype.ext_iff, roundoffMap_iterate_eq_maps hd i]
  ext K
  simp only [minimalAbsorbingComponents_def, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x.1 ∈ periodicCore (roundoffMap b δ (w i)) (discretizationLattice b δ) := by
      simpa [periodicCore_maps_eq hd i] using hx
    refine ⟨_, ⟨x.1, hx', rfl⟩, ?_⟩
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, periodicCore_maps_eq hd i, horb]
  · rintro ⟨K₀, ⟨x₀, hx₀, rfl⟩, rfl⟩
    let x : discretizationLattice b δ := ⟨x₀, hx₀.1⟩
    have hx : x ∈ periodicCore (d.maps i) Set.univ := by
      rw [periodicCore_maps_eq hd i]
      exact hx₀
    refine ⟨x, hx, ?_⟩
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, periodicCore_maps_eq hd i, horb]
    rfl

private lemma componentBasin_preimage_eq {ι : Type*} [Fintype ι]
    {b : Module.Basis (Fin n) ℝ E} {δ : ℝ} {w : ι → E → E}
    {d : DIFS (discretizationLattice b δ) ι}
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1) (j : ι) (K : Set E) :
    componentBasin (d.maps j) Set.univ (Subtype.val ⁻¹' K) =
      Subtype.val ⁻¹' componentBasin (roundoffMap b δ (w j)) (discretizationLattice b δ) K := by
  ext x
  simp only [mem_componentBasin_iff, Set.mem_univ, true_and, Set.mem_preimage, x.2,
    roundoffMap_iterate_eq_maps hd j]

private lemma ncard_minimalAbsorbingComponents_eq {ι : Type*} [Fintype ι]
    {b : Module.Basis (Fin n) ℝ E} {δ : ℝ} {w : ι → E → E}
    {d : DIFS (discretizationLattice b δ) ι}
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1) (i : ι) :
    (minimalAbsorbingComponents (d.maps i) Set.univ).ncard =
      (minimalAbsorbingComponents (roundoffMap b δ (w i)) (discretizationLattice b δ)).ncard := by
  rw [minimalAbsorbingComponents_preimage_eq hd i]
  refine Set.InjOn.ncard_image fun K₁ hK₁ K₂ hK₂ heq ↦ ?_
  have hsub₁ : K₁ ⊆ discretizationLattice b δ :=
    (subset_periodicCore_of_mem_minimalAbsorbingComponents hK₁).trans Set.inter_subset_left
  have hsub₂ : K₂ ⊆ discretizationLattice b δ :=
    (subset_periodicCore_of_mem_minimalAbsorbingComponents hK₂).trans Set.inter_subset_left
  ext x
  by_cases hx : x ∈ discretizationLattice b δ
  · have hmem := Set.ext_iff.mp heq ⟨x, hx⟩
    simpa only [Set.mem_preimage] using hmem
  · constructor <;> intro h <;> exact (hx (by first | exact hsub₁ h | exact hsub₂ h)).elim

private lemma exists_recurrentClass_subset_of_isClosedSet_of_finite {S : Type*}
    [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] {C : Set S} (hC_ne : C.Nonempty) (hC_fin : C.Finite)
    (hC_closed : κ.IsClosedSet C) :
    ∃ A ∈ recurrentClasses κ, A ⊆ C := by
  have hC_meas : MeasurableSet C := (Set.to_countable C).measurableSet
  have : IsMarkovKernel (κ.subtype hC_meas) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hC_meas).mpr hC_closed
  have : Finite C := hC_fin
  have : Nonempty C := hC_ne.to_subtype
  obtain ⟨y, hy⟩ := Kernel.exists_isRecurrent (κ := κ.subtype hC_meas)
  have hy_amb : κ.IsRecurrent y.1 := (Kernel.isRecurrent_subtype_iff κ hC_meas y).mp hy
  refine ⟨κ.communicatingClass y.1, ⟨y.1, hy_amb, rfl⟩, fun z hz ↦ ?_⟩
  have hreach := ((Kernel.communicates_def y.1 z).mp
    ((Kernel.mem_communicatingClass_iff y.1 z).mp hz)).1
  exact hC_closed.mem_of_reaches hC_meas y.2 hreach

private lemma ae_escape_transient_of_mem_isClosedSet_of_finite {S : Type*}
    [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] (κ : Kernel S S)
    [IsMarkovKernel κ] {C : Set S} (hC_fin : C.Finite) (hC_closed : κ.IsClosedSet C)
    {x : S} (hx : x ∈ C) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) κ, ∃ i : ℕ, ω i ∉ transientStates κ := by
  have hC_meas : MeasurableSet C := (Set.to_countable C).measurableSet
  have : IsMarkovKernel (κ.subtype hC_meas) :=
    (Kernel.isMarkovKernel_subtype_iff_isClosedSet hC_meas).mpr hC_closed
  have : Finite C := hC_fin
  let κC := κ.subtype hC_meas
  let xC : C := ⟨x, hx⟩
  have hdirac : (Measure.dirac xC).map (Subtype.val : C → S) = Measure.dirac x :=
    Measure.map_dirac' (measurable_subtype_coe : Measurable (Subtype.val : C → S)) xC
  have hae_sub :=
    Kernel.ae_hittingAfter_isClosedSet_communicatingClass_ne_top κC (Measure.dirac xC)
  have hi_meas : Measurable (fun (ω : ℕ → C) k ↦ (ω k).val) :=
    measurable_pi_iff.2 fun k ↦ measurable_subtype_coe.comp (measurable_pi_apply k)
  rw [← hdirac, ← Kernel.markovChainLaw_map_subtype κ hC_meas (Measure.dirac xC),
    ae_map_iff hi_meas.aemeasurable]
  · refine hae_sub.mono fun ω hω ↦ ?_
    have hex : ∃ n : ℕ, κC.IsClosedSet (κC.communicatingClass (ω n)) := by
      simpa only [ne_eq, hittingAfter_eq_top_iff, zero_le, forall_const, Set.mem_ofPred_eq,
        not_forall, not_not] using hω
    obtain ⟨n, hn⟩ := hex
    have hrec_sub : κC.IsRecurrent (ω n) := by
      have hmeas_cc := κC.measurableSet_communicatingClass (ω n)
      have : IsMarkovKernel (κC.subtype hmeas_cc) :=
        (Kernel.isMarkovKernel_subtype_iff_isClosedSet hmeas_cc).mpr hn
      have : Kernel.IsIrreducible Measure.count (κC.subtype hmeas_cc) :=
        Kernel.isIrreducible_subtype_communicatingClass (ω n)
      exact (Kernel.isRecurrent_subtype_iff κC hmeas_cc ⟨ω n, by simp⟩).mp
        (Kernel.isRecurrent_of_finite (κ := κC.subtype hmeas_cc) ⟨ω n, by simp⟩)
    refine ⟨n, ?_⟩
    rw [mem_transientStates_iff, Kernel.isTransient_iff, not_not]
    exact (Kernel.isRecurrent_subtype_iff κ hC_meas (ω n)).mp hrec_sub
  · have hmeas_tr : MeasurableSet (transientStates κ) := (Set.to_countable _).measurableSet
    rw [show {ω : ℕ → S | ∃ i : ℕ, ω i ∉ transientStates κ} =
        ⋃ i : ℕ, (fun ω : ℕ → S ↦ ω i) ⁻¹' (transientStates κ)ᶜ by ext; simp]
    exact MeasurableSet.iUnion fun i ↦ hmeas_tr.compl.preimage (measurable_pi_apply i)

end LatticeBridge

/-! ### Contraction Ball Containment, Continuous Restriction, and Positive Recurrence -/

section HyperbolicDIFSBall

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum contraction factor $\lambda_{\max} = \max_{i \in \iota} \lambda_i$. -/
def maxContractFactor (r : ι → ℝ≥0) : ℝ≥0 :=
  Finset.univ.sup' Finset.univ_nonempty r

lemma le_maxContractFactor (r : ι → ℝ≥0) (i : ι) : r i ≤ maxContractFactor r :=
  Finset.le_sup' r (Finset.mem_univ i)

lemma maxContractFactor_lt_one {r : ι → ℝ≥0} (hr : ∀ i, r i < 1) :
    maxContractFactor r < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i

omit [NormedSpace ℝ E] in
lemma isHyperbolicIFSWith_maxContractFactor {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) :
    Dynamics.IsHyperbolicIFSWith (maxContractFactor r) w :=
  ⟨maxContractFactor_lt_one fun i ↦ (hw i).1,
    fun i ↦ (hw i).2.weaken (le_maxContractFactor r i)⟩

/-- Maximum fixed-point distance $r_{\max} = \max_{i \in \iota} d(x_f^{(i)}, o)$. -/
noncomputable def maxFixedPointDist (b : Module.Basis (Fin n) ℝ E) {w : ι → E → E}
    {r : ι → ℝ≥0} (hw : ∀ i : ι, ContractingWith (r i) (w i)) (o : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    dist (Classical.choose (contraction_existsUnique_fixedPoint b (hw i))) o

private lemma fixedPoint_eq_of_contracting (b : Module.Basis (Fin n) ℝ E) {w : E → E}
    {r : ℝ≥0} (hw : ContractingWith r w) {xf : E} (hxf : w xf = xf) :
    Classical.choose (contraction_existsUnique_fixedPoint b hw) = xf :=
  (Classical.choose_spec (contraction_existsUnique_fixedPoint b hw)).2 xf hxf |>.symm

private lemma dist_fixedPoint_le_maxFixedPointDist (b : Module.Basis (Fin n) ℝ E)
    {w : ι → E → E} {r : ι → ℝ≥0} (hw : ∀ i : ι, ContractingWith (r i) (w i))
    {xf : ι → E} (hxf : ∀ i, w i (xf i) = xf i) (o : E) (i : ι) :
    dist (xf i) o ≤ maxFixedPointDist b hw o := by
  have hle : dist (Classical.choose (contraction_existsUnique_fixedPoint b (hw i))) o ≤
      maxFixedPointDist b hw o :=
    Finset.le_sup' (fun j ↦
      dist (Classical.choose (contraction_existsUnique_fixedPoint b (hw j))) o)
      (Finset.mem_univ i)
  rwa [fixedPoint_eq_of_contracting b (hw i) (hxf i)] at hle

lemma maxFixedPointDist_nonneg (b : Module.Basis (Fin n) ℝ E) {w : ι → E → E}
    {r : ι → ℝ≥0} (hw : ∀ i : ι, ContractingWith (r i) (w i)) (o : E) :
    0 ≤ maxFixedPointDist b hw o := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact dist_nonneg.trans
    (Finset.le_sup' (fun j ↦
      dist (Classical.choose (contraction_existsUnique_fixedPoint b (hw j))) o)
      (Finset.mem_univ i₀))

/-- Expansion factor $\alpha = \frac{1 + \lambda_{\max}}{1 - \lambda_{\max}}$. -/
noncomputable def contractionBallFactor (lmax : ℝ≥0) : ℝ :=
  (1 + (lmax : ℝ)) / (1 - (lmax : ℝ))

lemma one_le_contractionBallFactor {lmax : ℝ≥0} (hl : lmax < 1) :
    1 ≤ contractionBallFactor lmax := by
  have hl_lt : (lmax : ℝ) < 1 := NNReal.coe_lt_one.mpr hl
  have hpos : 0 < 1 - (lmax : ℝ) := sub_pos.mpr hl_lt
  rw [contractionBallFactor, one_le_div hpos]
  linarith [lmax.coe_nonneg]

omit [NormedSpace ℝ E] in
private lemma dist_roundoffMap_center_lt {w : E → E} {r lmax : ℝ≥0} (hw : ContractingWith r w)
    (hrl : r ≤ lmax) (hl : lmax < 1) {o xf : E} (hxf : w xf = xf) {rmax θ rad ε : ℝ}
    (hxf_le : dist xf o ≤ rmax)
    (hrad : rad = contractionBallFactor lmax * rmax + θ / (1 - (lmax : ℝ)))
    {x y : E} (hxy : dist y (w x) ≤ θ) (hx : dist x o < rad + ε) (hε : 0 < ε) :
    dist y o < rad + ε := by
  have hl_lt : (lmax : ℝ) < 1 := NNReal.coe_lt_one.mpr hl
  have hpos : 0 < 1 - (lmax : ℝ) := sub_pos.mpr hl_lt
  have hstep1 : dist (w x) o ≤ (lmax : ℝ) * (dist x o + rmax) + rmax := by
    calc dist (w x) o
        ≤ dist (w x) xf + dist xf o := dist_triangle _ _ _
      _ = dist (w x) (w xf) + dist xf o := by rw [hxf]
      _ ≤ (r : ℝ) * dist x xf + rmax := add_le_add (hw.2.dist_le_mul x xf) hxf_le
      _ ≤ (lmax : ℝ) * dist x xf + rmax := by gcongr
      _ ≤ (lmax : ℝ) * (dist x o + dist xf o) + rmax := by
          gcongr
          simpa [dist_comm] using dist_triangle x o xf
      _ ≤ (lmax : ℝ) * (dist x o + rmax) + rmax := by gcongr
  have hstep2 : dist y o ≤ (lmax : ℝ) * (rad + ε + rmax) + rmax + θ := by
    calc dist y o
        ≤ dist y (w x) + dist (w x) o := dist_triangle _ _ _
      _ ≤ θ + ((lmax : ℝ) * (dist x o + rmax) + rmax) := add_le_add hxy hstep1
      _ ≤ θ + ((lmax : ℝ) * ((rad + ε) + rmax) + rmax) := by gcongr
      _ = (lmax : ℝ) * (rad + ε + rmax) + rmax + θ := by ring
  have halg : (lmax : ℝ) * (rad + ε + rmax) + rmax + θ = rad + (lmax : ℝ) * ε := by
    rw [hrad, contractionBallFactor]
    field_simp [hpos.ne']
    ring
  have hlt : rad + (lmax : ℝ) * ε < rad + ε := by
    nlinarith [hl_lt, hε]
  exact hstep2.trans_lt (halg.symm ▸ hlt)

/-- Theorem 6.7: for any DIFS on $\mathcal{D}^n(\delta)$ whose maps
are $\delta$-roundoffs of contractions $w_i$ on $(E, d)$, any center $o \in E$, and any
$\varepsilon > 0$, letting $r = \alpha r_{\max} + \theta (1 - \lambda_{\max})^{-1}$ and
$S = B(o, r + \varepsilon) \cap \mathcal{D}^n(\delta)$, every DIFS map preserves $S$, $S$ is a
finite nonempty closed class, and the set $\mathcal{A}$ of all recurrent states is nonempty, finite,
and contained in $S$. -/
theorem difs_contraction_ball (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) {xf : ι → E} (hxf : ∀ i, w i (xf i) = xf i)
    (d : DIFS (discretizationLattice b δ) ι)
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1)
    (o : E) {ε : ℝ} (hε : 0 < ε) :
    let lmax := maxContractFactor r
    let rmax := maxFixedPointDist b hw o
    let rad := contractionBallFactor lmax * rmax + halfCubeDiam b δ / (1 - (lmax : ℝ))
    let S₀ : Set E := Metric.ball o (rad + ε) ∩ discretizationLattice b δ
    let S : Set (discretizationLattice b δ) := Subtype.val ⁻¹' Metric.ball o (rad + ε)
    (∀ i : ι, MapsTo (roundoffMap b δ (w i)) S₀ S₀) ∧
      (∀ i : ι, MapsTo (d.maps i) S S) ∧
      S.Nonempty ∧ S.Finite ∧ d.kernel.IsClosedSet S ∧
      (⋃₀ recurrentClasses d.kernel).Nonempty ∧
      (⋃₀ recurrentClasses d.kernel).Finite ∧
      ⋃₀ recurrentClasses d.kernel ⊆ S := by
  intro lmax rmax rad S₀ S
  have hl : lmax < 1 := maxContractFactor_lt_one fun i ↦ (hw i).1
  have hl_lt : (lmax : ℝ) < 1 := NNReal.coe_lt_one.mpr hl
  have hpos : 0 < 1 - (lmax : ℝ) := sub_pos.mpr hl_lt
  have hmaps_S₀ : ∀ i : ι, MapsTo (roundoffMap b δ (w i)) S₀ S₀ := fun i x ⟨hx_ball, _⟩ ↦ by
    refine ⟨Metric.mem_ball.mpr ?_, roundoffMap_mem_lattice b δ (w i) x⟩
    exact dist_roundoffMap_center_lt (hw i) (le_maxContractFactor r i) hl (hxf i)
      (dist_fixedPoint_le_maxFixedPointDist b hw hxf o i) rfl
      (dist_roundoffMap_le b hδ (w i) x) (Metric.mem_ball.mp hx_ball) hε
  have hmaps_S : ∀ i : ι, MapsTo (d.maps i) S S := fun i x hx ↦ by
    have hx₀ : x.1 ∈ S₀ := ⟨hx, x.2⟩
    have hmem := (hmaps_S₀ i hx₀).1
    dsimp only [S]
    rw [Set.mem_preimage, hd i x]
    exact hmem
  have hS_closed : d.kernel.IsClosedSet S := by
    rw [d.isClosedSet_iff_setHutchinsonOp_subset]
    exact Dynamics.setHutchinsonOp_subset_of_mapsTo hmaps_S
  have hM_sub : ∀ i : ι,
      periodicCore (roundoffMap b δ (w i)) (discretizationLattice b δ) ⊆ S₀ := by
    intro i x hx
    have hball := periodicCore_contraction_subset b hδ (hw i) (hxf i) hx
    have hdist_xf : dist x (xf i) ≤ halfCubeDiam b δ / (1 - (lmax : ℝ)) := by
      have h1 : 1 - (lmax : ℝ) ≤ 1 - (r i : ℝ) := by
        gcongr
        exact NNReal.coe_le_coe.mpr (le_maxContractFactor r i)
      exact (Metric.mem_closedBall.mp hball.1).trans
        (div_le_div_of_nonneg_left (halfCubeDiam_nonneg b δ) hpos h1)
    refine ⟨Metric.mem_ball.mpr ?_, hball.2⟩
    have hα : 1 ≤ contractionBallFactor lmax := one_le_contractionBallFactor hl
    have hrmax : 0 ≤ rmax := maxFixedPointDist_nonneg b hw o
    have hxf_le : dist (xf i) o ≤ rmax := dist_fixedPoint_le_maxFixedPointDist b hw hxf o i
    calc dist x o
        ≤ dist x (xf i) + dist (xf i) o := dist_triangle _ _ _
      _ ≤ halfCubeDiam b δ / (1 - (lmax : ℝ)) + rmax := add_le_add hdist_xf hxf_le
      _ ≤ halfCubeDiam b δ / (1 - (lmax : ℝ)) + contractionBallFactor lmax * rmax := by
          gcongr; exact le_mul_of_one_le_left hrmax hα
      _ = rad := by dsimp only [rad]; ring
      _ < rad + ε := lt_add_of_pos_right rad hε
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmin₀ : HasMinimalAbsorbingSet (roundoffMap b δ (w i₀)) (discretizationLattice b δ) :=
    hasMinimalAbsorbingSet_contraction b hδ (hw i₀)
  obtain ⟨y₀, hy₀⟩ := hmin₀.nonempty
  have hy₀_S₀ := hM_sub i₀ hy₀
  have hS_ne : S.Nonempty := ⟨⟨y₀, hy₀_S₀.2⟩, hy₀_S₀.1⟩
  have hS₀_fin : S₀.Finite :=
    (finite_closedBall_inter_lattice b hδ o (rad + ε)).subset
      (Set.inter_subset_inter_left _ Metric.ball_subset_closedBall)
  have hS_fin : S.Finite := by
    have hS_eq : S = Subtype.val ⁻¹' S₀ := by ext y; simp [S, S₀]
    rw [hS_eq]
    refine hS₀_fin.preimage ?_
    intro a _ b _ h; exact Subtype.ext h
  obtain ⟨A₀, hA₀_rec, hA₀_sub⟩ :=
    exists_recurrentClass_subset_of_isClosedSet_of_finite d.kernel hS_ne hS_fin hS_closed
  have hsU_ne : (⋃₀ recurrentClasses d.kernel).Nonempty :=
    let ⟨x, hx⟩ := nonempty_of_mem_recurrentClasses hA₀_rec
    ⟨x, A₀, hA₀_rec, hx⟩
  have hsU_sub : ⋃₀ recurrentClasses d.kernel ⊆ S := by
    rintro x ⟨A, hA, hxA⟩
    have hmin_sub : HasMinimalAbsorbingSet (d.maps i₀) Set.univ :=
      hasMinimalAbsorbingSet_of_isRoundoff hδ hd (hw i₀)
    obtain ⟨N, hN⟩ := hmin_sub.2.2.2 x trivial
    have hy_per : (d.maps i₀)^[N] x ∈ periodicCore (d.maps i₀) Set.univ := hN N le_rfl
    have hy_S : (d.maps i₀)^[N] x ∈ S := by
      rw [periodicCore_maps_eq hd i₀] at hy_per
      exact (hM_sub i₀ hy_per).1
    have hclosedA := isClosedSet_of_mem_recurrentClasses hA
    have hmeasA : MeasurableSet A := (Set.to_countable A).measurableSet
    have hyA : (d.maps i₀)^[N] x ∈ A :=
      hclosedA.mem_of_reaches hmeasA hxA (d.reaches_iterate_map i₀ x N)
    have hcomm :=
      ((Kernel.communicates_def ((d.maps i₀)^[N] x) x).mp
        (((Kernel.mem_communicatingClass_iff _ _).mp
          (eq_communicatingClass_of_mem_recurrentClasses hA hyA ▸ hxA)))).1
    exact hS_closed.mem_of_reaches (Set.to_countable S).measurableSet hy_S hcomm
  exact ⟨hmaps_S₀, hmaps_S, hS_ne, hS_fin, hS_closed, hsU_ne, hS_fin.subset hsU_sub, hsU_sub⟩

/-- Remark 6.3: the continuous hyperbolic IFS maps $B(o, \alpha r_{\max} +
\varepsilon)$ and $\overline{B}(o, \alpha r_{\max} + \varepsilon)$ into themselves, and its
attractor $A_\infty$ satisfies $A_\infty \subseteq \overline{B}(o, \alpha r_{\max} + \varepsilon)$.
-/
theorem ifs_mapsTo_ball_and_attractor_subset (b : Module.Basis (Fin n) ℝ E)
    {w : ι → E → E} {r : ι → ℝ≥0} (hw : ∀ i : ι, ContractingWith (r i) (w i))
    {xf : ι → E} (hxf : ∀ i, w i (xf i) = xf i) (o : E) {ε : ℝ} (hε : 0 < ε) :
    let _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let _ : Nonempty E := ⟨0⟩
    let lmax := maxContractFactor r
    let rad₀ := contractionBallFactor lmax * maxFixedPointDist b hw o
    (∀ i : ι, MapsTo (w i) (Metric.ball o (rad₀ + ε)) (Metric.ball o (rad₀ + ε))) ∧
      (∀ i : ι, MapsTo (w i) (Metric.closedBall o (rad₀ + ε))
        (Metric.closedBall o (rad₀ + ε))) ∧
      ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E) ⊆
        Metric.closedBall o (rad₀ + ε) := by
  intro _ _ _ lmax rad₀
  have hl : lmax < 1 := maxContractFactor_lt_one fun i ↦ (hw i).1
  have hmaps_open : ∀ i : ι, MapsTo (w i) (Metric.ball o (rad₀ + ε))
      (Metric.ball o (rad₀ + ε)) := fun i x hx ↦ by
    have hrad : rad₀ = contractionBallFactor lmax * maxFixedPointDist b hw o +
        0 / (1 - (lmax : ℝ)) := by simp [rad₀]
    exact Metric.mem_ball.mpr <| dist_roundoffMap_center_lt (hw i) (le_maxContractFactor r i)
      hl (hxf i) (dist_fixedPoint_le_maxFixedPointDist b hw hxf o i) hrad
      (by simp) (Metric.mem_ball.mp hx) hε
  have hmaps_closed : ∀ i : ι, MapsTo (w i) (Metric.closedBall o (rad₀ + ε))
      (Metric.closedBall o (rad₀ + ε)) := fun i x hx ↦ by
    rw [Metric.mem_closedBall] at hx ⊢
    have hl_lt : (lmax : ℝ) < 1 := NNReal.coe_lt_one.mpr hl
    have hpos : 0 < 1 - (lmax : ℝ) := sub_pos.mpr hl_lt
    have hrmax := dist_fixedPoint_le_maxFixedPointDist b hw hxf o i
    calc dist (w i x) o
        ≤ dist (w i x) (xf i) + dist (xf i) o := dist_triangle _ _ _
      _ = dist (w i x) (w i (xf i)) + dist (xf i) o := by rw [hxf i]
      _ ≤ (r i : ℝ) * dist x (xf i) + maxFixedPointDist b hw o :=
          add_le_add ((hw i).2.dist_le_mul _ _) hrmax
      _ ≤ (lmax : ℝ) * (dist x o + dist (xf i) o) + maxFixedPointDist b hw o := by
          gcongr
          · exact NNReal.coe_le_coe.mpr (le_maxContractFactor r i)
          · simpa [dist_comm] using dist_triangle x o (xf i)
      _ ≤ (lmax : ℝ) * ((rad₀ + ε) + maxFixedPointDist b hw o) + maxFixedPointDist b hw o := by
          gcongr
      _ = rad₀ + (lmax : ℝ) * ε := by
          dsimp only [rad₀, contractionBallFactor]; field_simp [hpos.ne']; ring
      _ ≤ rad₀ + ε := by nlinarith [hl_lt, hε]
  have hne : (Metric.closedBall o (rad₀ + ε)).Nonempty :=
    ⟨o, Metric.mem_closedBall_self (by
      have := one_le_contractionBallFactor hl
      have := maxFixedPointDist_nonneg b hw o
      positivity)⟩
  refine ⟨hmaps_open, hmaps_closed,
    Dynamics.attractor_subset_of_mapsTo _ Metric.isClosed_closedBall hne hmaps_closed⟩

/-- Corollary 6.8: for a DIFS on $\mathcal{D}^n(\delta)$ whose maps
are $\delta$-roundoffs of contractions, $\mathcal{A}$ is nonempty and finite, all recurrent
classes are positive recurrent ($\mathcal{A}_{\mathcal{F}} = \mathcal{A}^+_{\mathcal{F}} \ne
\varnothing$), stationary probability measures exist, and every trajectory from any initial state
in $\mathcal{D}^n(\delta)$ escapes transient states almost surely (so RIA renders a stationary
measure on one of $\mathcal{A}_k^+$ via `ae_tail_orbit_eq_recurrentClass` and
`hasLaw_indexSampler_ria`). -/
theorem coro_difs_contr (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) {xf : ι → E} (hxf : ∀ i, w i (xf i) = xf i)
    (d : DIFS (discretizationLattice b δ) ι)
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1) :
    (⋃₀ recurrentClasses d.kernel).Nonempty ∧
      (⋃₀ recurrentClasses d.kernel).Finite ∧
      posRecurrentClasses d.kernel = recurrentClasses d.kernel ∧
      (posRecurrentClasses d.kernel).Nonempty ∧
      (∃ π : Measure (discretizationLattice b δ),
        IsProbabilityMeasure π ∧ d.kernel.Invariant π) ∧
      (∀ x : discretizationLattice b δ,
        ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) d.kernel,
          ∃ i : ℕ, ω i ∉ transientStates d.kernel) := by
  obtain ⟨_, _, _, _, _, hsU_ne, hsU_fin, _⟩ :=
    difs_contraction_ball b hδ hw hxf d hd 0 zero_lt_one
  have hsU_eq : posRecurrentClasses d.kernel = recurrentClasses d.kernel := by
    ext A
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun x hxA ↦ ?_⟩⟩
    have hA_fin : A.Finite := hsU_fin.subset (Set.subset_sUnion_of_mem h)
    have hclosed := isClosedSet_of_mem_recurrentClasses h
    have hmeas : MeasurableSet A := (Set.to_countable A).measurableSet
    have : IsMarkovKernel (d.kernel.subtype hmeas) :=
      (Kernel.isMarkovKernel_subtype_iff_isClosedSet hmeas).mpr hclosed
    have : Finite A := hA_fin
    have hsub_rec : (d.kernel.subtype hmeas).IsRecurrent ⟨x, hxA⟩ :=
      (Kernel.isRecurrent_subtype_iff d.kernel hmeas ⟨x, hxA⟩).mpr
        (isRecurrent_of_mem_recurrentClasses h hxA)
    have hsub_pos := hsub_rec.isPositiveRecurrent_of_finite
    have hlt_eq := Kernel.lintegral_hittingAfter_markovChainLaw_subtype d.kernel hmeas
      (Measure.dirac (⟨x, hxA⟩ : A)) (measurableSet_singleton x) 1
    have hdirac : (Measure.dirac (⟨x, hxA⟩ : A)).map (Subtype.val : A → _) = Measure.dirac x :=
      Measure.map_dirac' measurable_subtype_coe ⟨x, hxA⟩
    rw [hdirac] at hlt_eq
    have hpre : (Subtype.val : A → discretizationLattice b δ) ⁻¹' {x} = {(⟨x, hxA⟩ : A)} := by
      ext y; simp [Subtype.ext_iff]
    rw [hpre] at hlt_eq
    have hcast (t : WithTop ℕ) :
        ENat.toENNReal t = t.recTopCoe (⊤ : ℝ≥0∞) (fun n ↦ (n : ℝ≥0∞)) := by
      cases t <;> rfl
    rw [Kernel.isPositiveRecurrent_iff, Kernel.meanReturnTime_def] at hsub_pos ⊢
    simp_rw [hcast] at hsub_pos ⊢
    rwa [← hlt_eq]
  have hpos_ne : (posRecurrentClasses d.kernel).Nonempty := by
    rw [hsU_eq]
    obtain ⟨_, A, hA, _⟩ := hsU_ne
    exact ⟨A, hA⟩
  have hex_inv := (d.exists_invariant_probability_iff_nonempty_posRecurrentClasses).mpr hpos_ne
  have hesc : ∀ x : discretizationLattice b δ,
      ∀ᵐ ω ∂markovChainLaw (Measure.dirac x) d.kernel,
        ∃ i : ℕ, ω i ∉ transientStates d.kernel := fun x ↦ by
    obtain ⟨_, _, _, hS_fin, hS_closed, _, _, _⟩ :=
      difs_contraction_ball b hδ hw hxf d hd x.1 zero_lt_one
    have hrad_pos : 0 < contractionBallFactor (maxContractFactor r) *
        maxFixedPointDist b hw x.1 + halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) + 1 := by
      have h1 := one_le_contractionBallFactor (maxContractFactor_lt_one fun i ↦ (hw i).1)
      have h2 := maxFixedPointDist_nonneg b hw x.1
      have h3 := halfCubeDiam_nonneg b δ
      have h4 : 0 < 1 - (maxContractFactor r : ℝ) :=
        sub_pos.mpr (NNReal.coe_lt_one.mpr (maxContractFactor_lt_one fun i ↦ (hw i).1))
      positivity
    exact ae_escape_transient_of_mem_isClosedSet_of_finite d.kernel hS_fin hS_closed
      (Metric.mem_ball_self hrad_pos)
  exact ⟨hsU_ne, hsU_fin, hsU_eq, hpos_ne, hex_inv, hesc⟩

/-- Corollary 6.8 (uniqueness via single minimal absorbing component).
-/
theorem existsUnique_invariant_probability_of_singleton_component
    (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) {xf : ι → E} (hxf : ∀ i, w i (xf i) = xf i)
    (d : DIFS (discretizationLattice b δ) ι)
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1) {i : ι}
    (hcard : (minimalAbsorbingComponents (roundoffMap b δ (w i))
      (discretizationLattice b δ)).ncard = 1) :
    ∃! π : Measure (discretizationLattice b δ), IsProbabilityMeasure π ∧ d.kernel.Invariant π := by
  obtain ⟨_, _, hpos_eq, hpos_ne, _, _⟩ := coro_difs_contr b hδ hw hxf d hd
  have hmin := hasMinimalAbsorbingSet_of_isRoundoff hδ hd (hw i)
  have hfin_comp : (minimalAbsorbingComponents (d.maps i) Set.univ).Finite := by
    rw [minimalAbsorbingComponents_preimage_eq hd i]
    exact Set.Finite.image _ <| Set.finite_of_ncard_ne_zero (by rw [hcard]; exact one_ne_zero)
  have hcard_rec := (d.ncard_recurrentClasses_le i hmin hfin_comp).2
  rw [ncard_minimalAbsorbingComponents_eq hd i, hcard, ← hpos_eq] at hcard_rec
  have hpos_ge : 1 ≤ (posRecurrentClasses d.kernel).ncard := by
    obtain ⟨A, hA⟩ := hpos_ne
    have hpos_fin : (posRecurrentClasses d.kernel).Finite := by
      rw [hpos_eq]; exact (d.ncard_recurrentClasses_le i hmin hfin_comp).1
    exact Set.ncard_pos hpos_fin |>.mpr ⟨A, hA⟩
  exact d.existsUnique_invariant_probability_of_ncard_posRecurrentClasses_eq_one
    (le_antisymm hcard_rec hpos_ge)

/-- Corollary 6.8 (uniqueness via basin containment). -/
theorem existsUnique_invariant_probability_of_periodicCore_subset_basin
    (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) {xf : ι → E} (hxf : ∀ i, w i (xf i) = xf i)
    (d : DIFS (discretizationLattice b δ) ι)
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1)
    {i j : ι} {K : Set E}
    (hK : K ∈ minimalAbsorbingComponents (roundoffMap b δ (w j)) (discretizationLattice b δ))
    (hsub : periodicCore (roundoffMap b δ (w i)) (discretizationLattice b δ) ⊆
      componentBasin (roundoffMap b δ (w j)) (discretizationLattice b δ) K) :
    ∃! π : Measure (discretizationLattice b δ), IsProbabilityMeasure π ∧ d.kernel.Invariant π := by
  obtain ⟨_, _, hpos_eq, hpos_ne, _, _⟩ := coro_difs_contr b hδ hw hxf d hd
  have hmin := hasMinimalAbsorbingSet_of_isRoundoff hδ hd (hw i)
  have hK' : Subtype.val ⁻¹' K ∈ minimalAbsorbingComponents (d.maps j) Set.univ := by
    rw [minimalAbsorbingComponents_preimage_eq hd j]; exact ⟨K, hK, rfl⟩
  have hsub' : periodicCore (d.maps i) Set.univ ⊆
      componentBasin (d.maps j) Set.univ (Subtype.val ⁻¹' K) := by
    rw [periodicCore_maps_eq hd i, componentBasin_preimage_eq hd j K]
    exact Set.preimage_mono hsub
  have hsubsing := d.subsingleton_recurrentClasses_of_periodicCore_subset_basin i j hmin hK' hsub'
  rw [← hpos_eq] at hsubsing
  obtain ⟨A, hA⟩ := hpos_ne
  exact (d.existsUnique_invariant_probability_of_unique_posRecurrentClass
    (hsubsing.eq_singleton_of_mem hA)).1

end HyperbolicDIFSBall

/-! ### Orbit Shadowing Lemma and Hausdorff Distance Convergence -/

section OrbitWords

variable {E : Type*} {ι : Type*}

/-- Forward random-iteration trajectory $x_{k+1} = w_{i_k}(x_k)$ starting at `x₀`. -/
def orbit (w : ι → E → E) (x₀ : E) (seq : ℕ → ι) : ℕ → E
  | 0 => x₀
  | k + 1 => w (seq k) (orbit w x₀ seq k)

@[simp, grind =]
lemma orbit_zero (w : ι → E → E) (x₀ : E) (seq : ℕ → ι) : orbit w x₀ seq 0 = x₀ := rfl

@[simp, grind =]
lemma orbit_succ (w : ι → E → E) (x₀ : E) (seq : ℕ → ι) (k : ℕ) :
    orbit w x₀ seq (k + 1) = w (seq k) (orbit w x₀ seq k) := rfl

/-- Reversed finite prefix `seq (k - 1) :: ... :: [seq 0]` so `wordMap w` equals `orbit w`. -/
def revPrefix (seq : ℕ → ι) : ℕ → Dynamics.Word ι
  | 0 => []
  | k + 1 => seq k :: revPrefix seq k

@[simp, grind =]
lemma length_revPrefix (seq : ℕ → ι) (k : ℕ) : (revPrefix seq k).length = k := by
  induction k with | zero => rfl | succ k ih => simp [revPrefix, ih]

lemma orbit_eq_wordMap (w : ι → E → E) (x₀ : E) (seq : ℕ → ι) (k : ℕ) :
    orbit w x₀ seq k = Dynamics.wordMap w (revPrefix seq k) x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [orbit, revPrefix, Dynamics.wordMap_cons, ih]

lemma wordMap_eq_orbit [Nonempty ι] (w : ι → E → E) (x₀ : E) (u : Dynamics.Word ι) :
    ∃ seq : ℕ → ι, Dynamics.wordMap w u x₀ = orbit w x₀ seq u.length := by
  classical
  let seq : ℕ → ι := fun k ↦ if h : k < u.length then u[u.length - 1 - k] else Classical.arbitrary ι
  refine ⟨seq, ?_⟩
  suffices h : ∀ (v : Dynamics.Word ι) (s : ℕ → ι),
      (∀ (k : ℕ) (hk : k < v.length), s k = v[v.length - 1 - k]'(by omega)) →
      Dynamics.wordMap w v x₀ = orbit w x₀ s v.length by
    exact h u seq fun k hk ↦ by simp [seq, hk]
  intro v s hs
  induction v with
  | nil => rfl
  | cons a t ih =>
    have hs_t : ∀ (k : ℕ) (hk : k < t.length), s k = t[t.length - 1 - k]'(by omega) := by
      intro k hk
      have h1 := hs k (Nat.lt_succ_of_lt hk)
      have hidx : (a :: t).length - 1 - k = (t.length - 1 - k) + 1 := by simp; omega
      simpa only [hidx, List.getElem_cons_succ] using h1
    have hlast : s t.length = a := by
      have h1 := hs t.length (by simp)
      have hidx : (a :: t).length - 1 - t.length = 0 := by simp
      simpa only [hidx, List.getElem_cons_zero] using h1
    simp only [List.length_cons, orbit_succ, Dynamics.wordMap_cons, Function.comp_apply,
      ih hs_t, hlast]

private lemma pos_pow_apply_wordMap {S ι : Type*} [Fintype ι] [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (d : DIFS S ι) (x : S) (u : Dynamics.Word ι) :
    0 < (d.kernel ^ u.length) x {Dynamics.wordMap d.maps u x} := by
  induction u with
  | nil =>
    rw [List.length_nil, show (d.kernel ^ 0 : Kernel S S) = Kernel.id from rfl, Kernel.id_apply,
      Dynamics.wordMap_nil, id_eq, Measure.dirac_apply_of_mem (Set.mem_singleton x)]
    exact zero_lt_one
  | cons i u ih =>
    rw [List.length_cons, Dynamics.wordMap_cons, Function.comp_apply]
    have hstep : 0 < d.kernel (Dynamics.wordMap d.maps u x)
        {d.maps i (Dynamics.wordMap d.maps u x)} :=
      (d.kernel_apply_singleton_pos_iff _ _).mpr ⟨i, rfl⟩
    rw [← pow_one d.kernel] at hstep
    exact Kernel.pow_add_apply_pos ih hstep

private lemma exists_wordMap_eq_of_pos_pow_apply {S ι : Type*} [Fintype ι] [MeasurableSpace S]
    [Countable S] [MeasurableSingletonClass S] (d : DIFS S ι) {x y : S} {k : ℕ}
    (hk : 0 < (d.kernel ^ k) x {y}) :
    ∃ u : Dynamics.Word ι, u.length = k ∧ Dynamics.wordMap d.maps u x = y := by
  induction k generalizing y with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    by_contra hne
    rw [show (d.kernel ^ 0 : Kernel S S) = Kernel.id from rfl, Kernel.id_apply,
      Measure.dirac_apply' _ (measurableSet_singleton y),
      Set.indicator_of_notMem (by simpa [Set.mem_singleton_iff, eq_comm] using hne)] at hk
    exact lt_irrefl 0 hk
  | succ k ih =>
    rw [Kernel.pow_add_apply_singleton d.kernel k 1 x y, pos_iff_ne_zero, Ne,
      tsum_eq_zero_iff] at hk
    push Not at hk
    obtain ⟨z, hz⟩ := hk
    have hzk : 0 < (d.kernel ^ k) x {z} := pos_iff_ne_zero.mpr (left_ne_zero_of_mul hz)
    have hzy : 0 < d.kernel z {y} := by
      simpa only [pow_one, pos_iff_ne_zero] using right_ne_zero_of_mul hz
    obtain ⟨u, rfl, hu_eq⟩ := ih hzk
    obtain ⟨i, hi⟩ := (d.kernel_apply_singleton_pos_iff z y).mp hzy
    exact ⟨i :: u, rfl, by rw [Dynamics.wordMap_cons, Function.comp_apply, hu_eq, hi]⟩

end OrbitWords

section ShadowingAndHausdorff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Lemma 6.9: along any index sequence
`seq : ℕ → ι`, the exact IFS orbit and the $\delta$-rounded DIFS orbit starting at the same point
$x_0$ stay within $\theta(1 - \lambda_{\max})^{-1}$ at every step $k \in \mathbb{N}$. -/
theorem dist_orbit_roundoff_le (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {w : ι → E → E} {r : ι → ℝ≥0} (hw : ∀ i : ι, ContractingWith (r i) (w i))
    (x₀ : E) (seq : ℕ → ι) (k : ℕ) :
    dist (orbit w x₀ seq k) (orbit (fun i ↦ roundoffMap b δ (w i)) x₀ seq k) ≤
      halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) := by
  have hlam : maxContractFactor r < 1 := maxContractFactor_lt_one fun i ↦ (hw i).1
  have hlam_lt : (maxContractFactor r : ℝ) < 1 := NNReal.coe_lt_one.mpr hlam
  have hpos : 0 < 1 - (maxContractFactor r : ℝ) := sub_pos.mpr hlam_lt
  have htheta : 0 ≤ halfCubeDiam b δ := halfCubeDiam_nonneg b δ
  induction k with
  | zero => simp [div_nonneg htheta hpos.le]
  | succ k ih =>
    rw [orbit_succ, orbit_succ]
    calc dist (w (seq k) (orbit w x₀ seq k))
          (roundoffMap b δ (w (seq k)) (orbit (fun i ↦ roundoffMap b δ (w i)) x₀ seq k))
        ≤ dist (w (seq k) (orbit w x₀ seq k))
            (w (seq k) (orbit (fun i ↦ roundoffMap b δ (w i)) x₀ seq k)) +
          dist (w (seq k) (orbit (fun i ↦ roundoffMap b δ (w i)) x₀ seq k))
            (roundoffMap b δ (w (seq k))
              (orbit (fun i ↦ roundoffMap b δ (w i)) x₀ seq k)) := dist_triangle _ _ _
      _ ≤ (r (seq k) : ℝ) *
            dist (orbit w x₀ seq k) (orbit (fun i ↦ roundoffMap b δ (w i)) x₀ seq k) +
            halfCubeDiam b δ := by
          refine add_le_add ((hw (seq k)).2.dist_le_mul _ _) ?_
          rw [dist_comm]
          exact dist_roundoffMap_le b hδ _ _
      _ ≤ (maxContractFactor r : ℝ) * (halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ))) +
            halfCubeDiam b δ := by
          gcongr
          exact NNReal.coe_le_coe.mpr (le_maxContractFactor r (seq k))
      _ = halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) := by
          field_simp [hpos.ne']; ring

/-- Word-map form of Lemma 6.9. -/
theorem dist_wordMap_roundoff_le (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    {w : ι → E → E} {r : ι → ℝ≥0} (hw : ∀ i : ι, ContractingWith (r i) (w i))
    (x₀ : E) (u : Dynamics.Word ι) :
    dist (Dynamics.wordMap w u x₀) (Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x₀) ≤
      halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) := by
  induction u with
  | nil =>
    have hlam_lt : (maxContractFactor r : ℝ) < 1 :=
      NNReal.coe_lt_one.mpr (maxContractFactor_lt_one fun i ↦ (hw i).1)
    have hpos : 0 < 1 - (maxContractFactor r : ℝ) := sub_pos.mpr hlam_lt
    simp [div_nonneg (halfCubeDiam_nonneg b δ) hpos.le]
  | cons i u ih =>
    have hlam : maxContractFactor r < 1 := maxContractFactor_lt_one fun j ↦ (hw j).1
    have hpos : 0 < 1 - (maxContractFactor r : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hlam)
    rw [Dynamics.wordMap_cons, Function.comp_apply, Dynamics.wordMap_cons, Function.comp_apply]
    calc dist (w i (Dynamics.wordMap w u x₀))
          (roundoffMap b δ (w i) (Dynamics.wordMap (fun j ↦ roundoffMap b δ (w j)) u x₀))
        ≤ dist (w i (Dynamics.wordMap w u x₀))
            (w i (Dynamics.wordMap (fun j ↦ roundoffMap b δ (w j)) u x₀)) +
          dist (w i (Dynamics.wordMap (fun j ↦ roundoffMap b δ (w j)) u x₀))
            (roundoffMap b δ (w i) (Dynamics.wordMap (fun j ↦ roundoffMap b δ (w j)) u x₀)) :=
          dist_triangle _ _ _
      _ ≤ (maxContractFactor r : ℝ) * dist (Dynamics.wordMap w u x₀)
            (Dynamics.wordMap (fun j ↦ roundoffMap b δ (w j)) u x₀) +
            halfCubeDiam b δ := by
          refine add_le_add ((hw i).2.dist_le_mul _ _ |>.trans ?_) ?_
          · exact mul_le_mul_of_nonneg_right
              (NNReal.coe_le_coe.mpr (le_maxContractFactor r i)) dist_nonneg
          · rw [dist_comm]; exact dist_roundoffMap_le b hδ _ _
      _ ≤ (maxContractFactor r : ℝ) * (halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ))) +
            halfCubeDiam b δ := by gcongr
      _ = halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) := by
          field_simp [hpos.ne']; ring

omit [Nonempty ι] in
private lemma wordMap_maps_iterate_eq {b : Module.Basis (Fin n) ℝ E} {δ : ℝ} {w : ι → E → E}
    {d : DIFS (discretizationLattice b δ) ι}
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1) (u : Dynamics.Word ι)
    (x : discretizationLattice b δ) :
    (Dynamics.wordMap d.maps u x).1 = Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i)) u x.1 := by
  induction u with
  | nil => rfl
  | cons i u ih => simp [Dynamics.wordMap_cons, hd i, ih]

/-- Positive-probability IFS-to-DIFS and DIFS-to-IFS finite-path shadowing correspondence
(Lemma 6.9). -/
theorem exists_difs_and_ifs_shadowing_paths (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i))
    (d : DIFS (discretizationLattice b δ) ι)
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1)
    {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i) (x₀ : discretizationLattice b δ) :
    (∀ u : Dynamics.Word ι, 0 < Dynamics.wordProd q u ∧
      0 < (d.kernel ^ u.length) x₀ {Dynamics.wordMap d.maps u x₀} ∧
      dist (Dynamics.wordMap w u x₀.1) (Dynamics.wordMap d.maps u x₀).1 ≤
        halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ))) ∧
    (∀ k : ℕ, ∀ y : discretizationLattice b δ, 0 < (d.kernel ^ k) x₀ {y} →
      ∃ u : Dynamics.Word ι, u.length = k ∧ Dynamics.wordMap d.maps u x₀ = y ∧
        0 < Dynamics.wordProd q u ∧
        dist (Dynamics.wordMap w u x₀.1) y.1 ≤
          halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ))) := by
  refine ⟨fun u ↦ ⟨Dynamics.wordProd_pos hq_pos u, pos_pow_apply_wordMap d x₀ u, ?_⟩,
    fun k y hy ↦ ?_⟩
  · rw [wordMap_maps_iterate_eq hd]
    exact dist_wordMap_roundoff_le b hδ hw x₀.1 u
  · obtain ⟨u, hu_len, hu_eq⟩ := exists_wordMap_eq_of_pos_pow_apply d hy
    refine ⟨u, hu_len, hu_eq, Dynamics.wordProd_pos hq_pos u, ?_⟩
    rw [← hu_eq, wordMap_maps_iterate_eq hd]
    exact dist_wordMap_roundoff_le b hδ hw x₀.1 u

/-- Theorem 6.10: every positive recurrent communication class
`A ∈ posRecurrentClasses d.kernel` of a discretized hyperbolic IFS lies within Hausdorff distance
$\theta(1 - \lambda_{\max})^{-1}$ of the continuous IFS attractor $A_\infty$. -/
theorem hausdorffDist_posRecurrentClass_attractor_le (b : Module.Basis (Fin n) ℝ E) {δ : ℝ}
    (hδ : 0 < δ) [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i))
    (d : DIFS (discretizationLattice b δ) ι)
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1)
    {A : Set (discretizationLattice b δ)} (hA : A ∈ posRecurrentClasses d.kernel) :
    let _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let _ : Nonempty E := ⟨0⟩
    Metric.hausdorffDist (Subtype.val '' A)
        ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E) ≤
      halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) := by
  intro _ _ _
  have hlam := maxContractFactor_lt_one fun i ↦ (hw i).1
  have hlam_lt : (maxContractFactor r : ℝ) < 1 := NNReal.coe_lt_one.mpr hlam
  have hpos : 0 < 1 - (maxContractFactor r : ℝ) := sub_pos.mpr hlam_lt
  have hrad_nn : 0 ≤ halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) :=
    div_nonneg (halfCubeDiam_nonneg b δ) hpos.le
  set hw_ifs := isHyperbolicIFSWith_maxContractFactor hw
  set A_inf : TopologicalSpace.NonemptyCompacts E := hw_ifs.isHyperbolicIFS.attractor
  have hA_rec := posRecurrentClasses_subset_recurrentClasses hA
  have hA_closed := isClosedSet_of_mem_recurrentClasses hA_rec
  have hA_maps : ∀ i : ι, MapsTo (d.maps i) A A := fun i x hx ↦
    ((d.isClosedSet_iff_setHutchinsonOp_subset A).mp hA_closed)
      (Dynamics.mem_setHutchinsonOp_iff.mpr ⟨i, x, hx, rfl⟩)
  have hA_word : ∀ (u : Dynamics.Word ι) {x : discretizationLattice b δ},
      x ∈ A → Dynamics.wordMap d.maps u x ∈ A := by
    intro u
    induction u with
    | nil => intro x hx; exact hx
    | cons i u ih => intro x hx; exact hA_maps i (ih hx)
  have hcoe_iter : ∀ (x₀ : E) (m : ℕ) (z : E),
      z ∈ ((Dynamics.hutchinsonOp w hw_ifs.continuous)^[m] ({x₀} :
        TopologicalSpace.NonemptyCompacts E) : Set E) →
      ∃ u : Dynamics.Word ι, u.length = m ∧ Dynamics.wordMap w u x₀ = z := by
    intro x₀ m
    induction m with
    | zero =>
      intro z hz
      have hzx : z = x₀ := by simpa using hz
      exact ⟨[], rfl, hzx.symm⟩
    | succ m ih =>
      intro z hz
      rw [Function.iterate_succ_apply', Dynamics.coe_hutchinsonOp] at hz
      rcases Set.mem_iUnion.mp hz with ⟨i, y, hy, rfl⟩
      obtain ⟨u, hu_len, rfl⟩ := ih y hy
      exact ⟨i :: u, by simp [hu_len], rfl⟩
  refine Metric.hausdorffDist_le_of_infDist hrad_nn ?_ ?_
  · rintro _ ⟨x, hxA, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm1, hmpos⟩ :=
      (isPosCommunicatingClass_of_mem_recurrentClasses hA_rec).reachesPos_self hxA
    obtain ⟨u, hu_len, hu_eq⟩ := exists_wordMap_eq_of_pos_pow_apply d hmpos
    have hu_ne : 0 < u.length := hu_len.symm ▸ hm1
    have hlam_m : ((maxContractFactor r : ℝ) ^ u.length) < 1 :=
      pow_lt_one₀ (maxContractFactor r).coe_nonneg hlam_lt hu_ne.ne'
    obtain ⟨a₀, ha₀⟩ := A_inf.nonempty
    have hwm_iter : ∀ (k : ℕ) (g : ι → E → E) (z : E),
        Dynamics.wordMap g ((List.replicate k u).flatten) z = (Dynamics.wordMap g u)^[k] z := by
      intro k g z
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.replicate_succ, List.flatten_cons, Dynamics.wordMap_append, Function.comp_apply,
          iterate_succ_apply', ihk]
    have hd_fix : ∀ k : ℕ, Dynamics.wordMap (fun i ↦ roundoffMap b δ (w i))
        ((List.replicate k u).flatten) x.1 = x.1 := by
      intro k
      rw [hwm_iter]
      induction k with
      | zero => rfl
      | succ k ihk =>
        rw [iterate_succ_apply', ihk, ← wordMap_maps_iterate_eq hd u x, hu_eq]
    have ha_mem : ∀ k : ℕ,
        Dynamics.wordMap w ((List.replicate k u).flatten) a₀ ∈ (A_inf : Set E) := by
      intro k
      rw [hwm_iter]
      have hstep : ∀ (v : Dynamics.Word ι) (y : E),
          y ∈ (A_inf : Set E) → Dynamics.wordMap w v y ∈ (A_inf : Set E) := by
        intro v
        induction v with
        | nil => intro y hy; exact hy
        | cons i v ihv =>
          intro y hy
          rw [Dynamics.wordMap_cons, Function.comp_apply]
          exact Dynamics.image_attractor_subset hw_ifs.isHyperbolicIFS i ⟨_, ihv y hy, rfl⟩
      induction k with
      | zero => exact ha₀
      | succ k ihk =>
        rw [iterate_succ_apply']
        exact hstep u _ ihk
    have htend : Tendsto (fun j : ℕ ↦ ((maxContractFactor r : ℝ) ^ u.length) ^ j *
        dist x.1 a₀) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (pow_nonneg (maxContractFactor r).coe_nonneg _) hlam_m).mul_const (dist x.1 a₀)
    obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp htend ε hε
    have hpow_lt : ((maxContractFactor r : ℝ) ^ u.length) ^ j * dist x.1 a₀ < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (mul_nonneg (pow_nonneg (pow_nonneg
        (maxContractFactor r).coe_nonneg _) _) dist_nonneg)] using hj j le_rfl
    let w_rep : Dynamics.Word ι := (List.replicate j u).flatten
    have hdist_u : dist ((Dynamics.wordMap w u)^[j] x.1) ((Dynamics.wordMap w u)^[j] a₀) ≤
        ((maxContractFactor r : ℝ) ^ u.length) ^ j * dist x.1 a₀ := by
      have hlip := (Dynamics.lipschitzWith_wordMap hw_ifs.lipschitzWith u).iterate j
      simpa only [NNReal.coe_pow] using hlip.dist_le_mul x.1 a₀
    have hshadow := dist_wordMap_roundoff_le b hδ hw x.1 w_rep
    rw [hd_fix j, hwm_iter j w x.1] at hshadow
    have htri : dist x.1 (Dynamics.wordMap w w_rep a₀) ≤
        halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) + ε := by
      calc dist x.1 (Dynamics.wordMap w w_rep a₀)
          ≤ dist x.1 ((Dynamics.wordMap w u)^[j] x.1) +
              dist ((Dynamics.wordMap w u)^[j] x.1) (Dynamics.wordMap w w_rep a₀) :=
            dist_triangle _ _ _
        _ ≤ halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) +
              ((maxContractFactor r : ℝ) ^ u.length) ^ j * dist x.1 a₀ := by
            rw [dist_comm x.1 ((Dynamics.wordMap w u)^[j] x.1), hwm_iter j w a₀]
            exact add_le_add hshadow hdist_u
        _ ≤ halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) + ε := by linarith
    exact (Metric.infDist_le_dist_of_mem (ha_mem j)).trans htri
  · intro a ha
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨x₀, hx₀A⟩ := nonempty_of_mem_recurrentClasses hA_rec
    let B₀ : TopologicalSpace.NonemptyCompacts E := {x₀.1}
    have htend := Dynamics.tendsto_iterate_hutchinsonOp hw_ifs.isHyperbolicIFS B₀
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨m, hm⟩ := htend ε hε
    have hm_dist : Metric.hausdorffDist (A_inf : Set E)
        (((Dynamics.hutchinsonOp w hw_ifs.continuous)^[m] B₀ :
          TopologicalSpace.NonemptyCompacts E) : Set E) < ε := by
      have hdm : dist ((Dynamics.hutchinsonOp w hw_ifs.continuous)^[m] B₀) A_inf < ε := by
        simpa [A_inf] using hm m le_rfl
      rwa [TopologicalSpace.NonemptyCompacts.dist_eq, Metric.hausdorffDist_comm] at hdm
    have hinf_lt : Metric.infDist a
        (((Dynamics.hutchinsonOp w hw_ifs.continuous)^[m] B₀ :
          TopologicalSpace.NonemptyCompacts E) : Set E) < ε := by
      have hbd1 : Bornology.IsBounded (A_inf : Set E) := A_inf.isCompact.isBounded
      have hbd2 : Bornology.IsBounded
          (((Dynamics.hutchinsonOp w hw_ifs.continuous)^[m] B₀ :
            TopologicalSpace.NonemptyCompacts E) : Set E) :=
        ((Dynamics.hutchinsonOp w hw_ifs.continuous)^[m] B₀).isCompact.isBounded
      have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A_inf.nonempty
        ((Dynamics.hutchinsonOp w hw_ifs.continuous)^[m] B₀).nonempty hbd1 hbd2
      exact (Metric.infDist_le_hausdorffDist_of_mem ha hfin).trans_lt hm_dist
    obtain ⟨z, hz, hza⟩ :=
      (Metric.infDist_lt_iff
        ((Dynamics.hutchinsonOp w hw_ifs.continuous)^[m] B₀).nonempty).mp hinf_lt
    obtain ⟨u, _, rfl⟩ := hcoe_iter x₀.1 m z hz
    have hmemA : Dynamics.wordMap d.maps u x₀ ∈ A := hA_word u hx₀A
    have hshadow := dist_wordMap_roundoff_le b hδ hw x₀.1 u
    rw [← wordMap_maps_iterate_eq hd u x₀] at hshadow
    have htri : dist a (Dynamics.wordMap d.maps u x₀).1 ≤
        halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) + ε := by
      calc dist a (Dynamics.wordMap d.maps u x₀).1
          ≤ dist a (Dynamics.wordMap w u x₀.1) +
              dist (Dynamics.wordMap w u x₀.1) (Dynamics.wordMap d.maps u x₀).1 :=
            dist_triangle _ _ _
        _ ≤ ε + halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) :=
            add_le_add hza.le hshadow
        _ = halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) + ε := add_comm _ _
    exact (Metric.infDist_le_dist_of_mem (s := Subtype.val '' A) ⟨_, hmemA, rfl⟩).trans htri

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Nonempty ι] in
lemma nonempty_coe_posRecurrentClass {S : Type*} [MeasurableSpace S] {κ : Kernel S S}
    [IsMarkovKernel κ] {A : Set S} (hA : A ∈ posRecurrentClasses κ) (f : S → E) :
    (f '' A).Nonempty :=
  (nonempty_of_mem_recurrentClasses (posRecurrentClasses_subset_recurrentClasses hA)).image f

lemma finite_coe_posRecurrentClass (b : Module.Basis (Fin n) ℝ E) {δ : ℝ} (hδ : 0 < δ)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i)) (d : DIFS (discretizationLattice b δ) ι)
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1)
    {A : Set (discretizationLattice b δ)} (hA : A ∈ posRecurrentClasses d.kernel) :
    (Subtype.val '' A).Finite := by
  have hA_rec := posRecurrentClasses_subset_recurrentClasses hA
  obtain ⟨_, _, _, _, _, _, hsU_fin, _⟩ := difs_contraction_ball b hδ hw
    (fun i ↦ (contraction_existsUnique_fixedPoint b (hw i)).choose_spec.1) d hd 0 zero_lt_one
  exact (hsU_fin.subset (Set.subset_sUnion_of_mem hA_rec)).image _

omit [NormedSpace ℝ E] [Fintype ι] [Nonempty ι] in
/-- Compact hyperspace packaging `TopologicalSpace.NonemptyCompacts E` of a finite positive
recurrent class. -/
noncomputable def posRecurrentClassCompact {S : Set E} (hS_ne : S.Nonempty) (hS_fin : S.Finite) :
    TopologicalSpace.NonemptyCompacts E :=
  ⟨⟨S, hS_fin.isCompact⟩, hS_ne⟩

/-- Theorem 6.10 in `TopologicalSpace.NonemptyCompacts E` metric form. -/
theorem dist_posRecurrentClassCompact_attractor_le (b : Module.Basis (Fin n) ℝ E) {δ : ℝ}
    (hδ : 0 < δ) [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i))
    (d : DIFS (discretizationLattice b δ) ι)
    (hd : ∀ i x, (d.maps i x : E) = roundoffMap b δ (w i) x.1)
    {A : Set (discretizationLattice b δ)} (hA : A ∈ posRecurrentClasses d.kernel) :
    let _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let _ : Nonempty E := ⟨0⟩
    dist (posRecurrentClassCompact (nonempty_coe_posRecurrentClass hA Subtype.val)
        (finite_coe_posRecurrentClass b hδ hw d hd hA))
        ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor) ≤
      halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) := by
  intro _ _ _
  exact hausdorffDist_posRecurrentClass_attractor_le b hδ hw d hd hA

/-- Corollary 6.11 (uniform $\varepsilon$-$\delta$ form): every positive recurrent class
`A ∈ posRecurrentClasses (d δ hδ).kernel` converges uniformly to the continuous attractor
$A_\infty$ in the Hausdorff distance as $\delta \to 0^+$. -/
theorem forall_pos_exists_delta_hausdorffDist_lt (b : Module.Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i))
    (d : ∀ δ : ℝ, 0 < δ → DIFS (discretizationLattice b δ) ι)
    (hd : ∀ δ (hδ : 0 < δ) i x, ((d δ hδ).maps i x : E) = roundoffMap b δ (w i) x.1)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let _ : Nonempty E := ⟨0⟩
    ∃ δ₀ > 0, ∀ (δ : ℝ) (hδ : 0 < δ), δ < δ₀ →
      ∀ A ∈ posRecurrentClasses (d δ hδ).kernel,
        Metric.hausdorffDist (Subtype.val '' A)
          ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E) < ε := by
  intro _ _ _
  have hlam := maxContractFactor_lt_one fun i ↦ (hw i).1
  have hpos : 0 < 1 - (maxContractFactor r : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hlam)
  have htend : Tendsto (fun δ ↦ halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using
      (tendsto_halfCubeDiam_zero b).div_const (1 - (maxContractFactor r : ℝ))
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ₀, hδ₀, hlt⟩ := htend ε hε
  refine ⟨δ₀, hδ₀, fun δ hδ hδ_lt A hA ↦ ?_⟩
  have hbd := hausdorffDist_posRecurrentClass_attractor_le b hδ hw (d δ hδ) (hd δ hδ) hA
  have hdist_delta : dist δ 0 < δ₀ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hδ]
  have hrad_lt : halfCubeDiam b δ / (1 - (maxContractFactor r : ℝ)) < ε := by
    have hmem := hlt hδ hdist_delta
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (halfCubeDiam_nonneg b δ) hpos.le)] at hmem
  exact hbd.trans_lt hrad_lt

/-- Corollary 6.11 (`𝓝[>] 0` filter limit form): for any selection
$\delta \mapsto \mathcal{A}^+(\delta)$ of positive recurrent classes,
$\mathcal{A}^+(\delta) \to A_\infty$ in the Hausdorff metric as $\delta \to 0^+$. -/
theorem tendsto_hausdorffDist_posRecurrentClass_attractor_zero (b : Module.Basis (Fin n) ℝ E)
    [MeasurableSpace E] [BorelSpace E] {w : ι → E → E} {r : ι → ℝ≥0}
    (hw : ∀ i : ι, ContractingWith (r i) (w i))
    (d : ∀ δ : ℝ, 0 < δ → DIFS (discretizationLattice b δ) ι)
    (hd : ∀ δ (hδ : 0 < δ) i x, ((d δ hδ).maps i x : E) = roundoffMap b δ (w i) x.1)
    (A_sel : ℝ → Set E)
    (hA_sel : ∀ (δ : ℝ) (hδ : 0 < δ), ∃ A ∈ posRecurrentClasses (d δ hδ).kernel,
      A_sel δ = Subtype.val '' A) :
    let _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    let _ : Nonempty E := ⟨0⟩
    Tendsto (fun δ ↦ Metric.hausdorffDist (A_sel δ)
        ((isHyperbolicIFSWith_maxContractFactor hw).isHyperbolicIFS.attractor : Set E))
      (𝓝[>] 0) (𝓝 0) := by
  intro _ _ _
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hlt⟩ := forall_pos_exists_delta_hausdorffDist_lt b hw d hd hε
  refine ⟨δ₀, hδ₀, fun {δ} hδ_gt hδ_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at hδ_gt
  have hδ_lt : δ < δ₀ := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hδ_gt] at hδ_dist
  obtain ⟨A, hA, hA_eq⟩ := hA_sel δ hδ_gt
  have hdist := hlt δ hδ_gt hδ_lt A hA
  rw [← hA_eq] at hdist
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] using hdist

end ShadowingAndHausdorff

end Papers.arxiv_2410_15139
