module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.HairyCycleExample
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Eq. (1.5), Section 6.2 Bow-Tie Components, and Joint Theorem Instantiations

This module completes the auxiliary results and joint non-vacuity instantiations of
`arXiv:2403.02137v1` (*Are giants in random digraphs `almost' local?* by Remco van der Hofstad
and Manish Pandey):

1. **Forward-backward local weak convergence (eq. 1.5)**:
   `TendstoFBLocalWeak.tendsto_integral_empiricalBallProp`, `randRootBallEvent`, and
   `TendstoFBLocalWeak.tendsto_prob_uniformRoot_ballClass`.
2. **Section 6.2 bow-tie and weak-component completions**:
   `inCompMaxSCCSet` ($\mathscr{C}_{\max}^-$), `inCompMaxSCCCard`, `infOutSet`, `largeOutSet`,
   `bowtie_maxSCC_eq_inter` (Figure 2), `inCompMaxSCC_prop_prob_ge_add_tendsto_zero`,
   `outCompMaxSCC_limit_le_inCompInfProb`, `inCompMaxSCC_limit_le_outCompInfProb`, and
   `maxWCCSize` / `maxSCCSize_le_maxWCCSize`.
3. **Joint non-vacuity instantiations** on `(Measure.dirac (), hairyCycleModel, hairyMixMeasure)`
   for Theorems 1.2, 1.3, 1.4, 1.5, and 1.6, plus Remark 1.2 (`rem-limiting-giant`).

## Main declarations

- `Papers.«arxiv-2403.02137».randRootBallEvent`,
  `Papers.«arxiv-2403.02137».TendstoFBLocalWeak.tendsto_prob_uniformRoot_ballClass`
- `Papers.«arxiv-2403.02137».inCompMaxSCCSet`,
  `Papers.«arxiv-2403.02137».inCompMaxSCCCard`, `Papers.«arxiv-2403.02137».infOutSet`,
  `Papers.«arxiv-2403.02137».bowtie_maxSCC_eq_inter`,
  `Papers.«arxiv-2403.02137».outCompMaxSCC_limit_le_inCompInfProb`,
  `Papers.«arxiv-2403.02137».inCompMaxSCC_limit_le_outCompInfProb`,
  `Papers.«arxiv-2403.02137».maxWCCSize`, `Papers.«arxiv-2403.02137».maxSCCSize_le_maxWCCSize`
- `Papers.«arxiv-2403.02137».hairyCycle_strongGiant_limit`,
  `Papers.«arxiv-2403.02137».hairyCycle_thm13_instantiation`,
  `Papers.«arxiv-2403.02137».hairyCycle_thm14_leafBall_instantiation`,
  `Papers.«arxiv-2403.02137».hairyCycle_sccCount_instantiation`

## Source correspondence

- `arxiv_submission_version.tex` (`arXiv:2403.02137v1`):
  - Eq. `(eq: local weak convergence)` (lines 294-297): `randRootBallEvent`,
    `TendstoFBLocalWeak.tendsto_prob_uniformRoot_ballClass`.
  - Section 6.2 (`sec-large-weak-components`, lines 1203-1241): `inCompMaxSCCSet`,
    `bowtie_maxSCC_eq_inter`, `outCompMaxSCC_limit_le_inCompInfProb`, `maxWCCSize`,
    `maxSCCSize_le_maxWCCSize`.
  - Grounded non-vacuity checks for `thm: strong giant is local`, `rem-limiting-giant`,
    `thm: given degree vertices in giant`, `thm: local limit of giant scc`,
    `thm: limiting number of scc`, and `thm: Number of scc in locally tree-like graph`.

## Formalization notes

None (see `ErrataWitnesses.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2403_02137

open Filter Finset Function MeasureTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section Eq1_5_LocalWeakBallConvergence

private noncomputable def ballClassIndicatorBCF (r : ℕ) (hr : 1 ≤ r) (H : RootedDigraphSpace) :
    RootedDigraphSpace →ᵇ ℝ :=
  localConstIndicatorBCF hr {x | ballClass r hr x = H} (fun _ _ hxy ↦ by simp [hxy])

private lemma empiricalLocalMean_ballClassIndicatorBCF {n : ℕ} (D : Digraph (Fin n)) (r : ℕ)
    (hr : 1 ≤ r) (H : RootedDigraphSpace) :
    empiricalLocalMean D (ballClassIndicatorBCF r hr H) = empiricalBallProp D r hr H := by
  classical
  simp [ballClassIndicatorBCF, empiricalLocalMean_def, empiricalBallProp_def, Set.indicator_apply]

/-- Forward-backward local weak convergence implies convergence of expected ball proportions
(`eq: local weak convergence`, eq. 1.5). -/
theorem TendstoFBLocalWeak.tendsto_integral_empiricalBallProp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : (n : ℕ) → Ω → Digraph (Fin n)}
    {μ : ProbabilityMeasure RootedDigraphSpace} (hweak : TendstoFBLocalWeak P G μ)
    (r : ℕ) (hr : 1 ≤ r) (H : RootedDigraphSpace) :
    Tendsto (fun n ↦ ∫ ω, empiricalBallProp (G n ω) r hr H ∂P) atTop
      (𝓝 ((μ : Measure RootedDigraphSpace).real {x | ballClass r hr x = H})) := by
  let S : Set RootedDigraphSpace := {x | ballClass r hr x = H}
  have hS : ∀ x y, ballClass r hr x = ballClass r hr y → (x ∈ S ↔ y ∈ S) :=
    fun _ _ hxy ↦ by simp [S, hxy]
  have hmeas : MeasurableSet S := measurableSet_of_ballClass hr hS
  have hint : ∫ x, ballClassIndicatorBCF r hr H x ∂(μ : Measure RootedDigraphSpace) =
      (μ : Measure RootedDigraphSpace).real S := by
    simp only [ballClassIndicatorBCF, localConstIndicatorBCF_apply]
    rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  rw [tendstoFBLocalWeak_def] at hweak
  simpa [empiricalLocalMean_ballClassIndicatorBCF, hint] using hweak (ballClassIndicatorBCF r hr H)

/-- Product-space event `{B_r^{(G_n)}(o_n) ≅ H}` for uniform root `o_n = rootChoiceProj n` (`∅`
when `n = 0`). -/
def randRootBallEvent {Ω : Type*} (G : (n : ℕ) → Ω → Digraph (Fin n)) (r : ℕ) (hr : 1 ≤ r)
    (H : RootedDigraphSpace) : ℕ → Set (Ω × RootChoice)
  | 0 => ∅
  | m + 1 => {p : Ω × RootChoice |
      ballClass r hr (finToRootedDigraphSpace (G (m + 1) p.1) (rootChoiceProj (m + 1) p.2)) = H}

lemma randRootBallEvent_zero {Ω : Type*} (G : (n : ℕ) → Ω → Digraph (Fin n)) (r : ℕ) (hr : 1 ≤ r)
    (H : RootedDigraphSpace) : randRootBallEvent G r hr H 0 = ∅ := by rfl

private lemma measurableSet_randRootBallEvent {Ω : Type*} [MeasurableSpace Ω]
    {G : (n : ℕ) → Ω → Digraph (Fin n)} (hGm : ∀ n, IsRandomDigraph (G n))
    (r : ℕ) (hr : 1 ≤ r) (H : RootedDigraphSpace) :
    ∀ n, MeasurableSet (randRootBallEvent G r hr H n)
  | 0 => MeasurableSet.empty
  | m + 1 => by
    classical
    have heq : randRootBallEvent G r hr H (m + 1) =
        ⋃ v : Fin (m + 1),
          {ω : Ω | ballClass r hr (finToRootedDigraphSpace (G (m + 1) ω) v) = H} ×ˢ
            {c : RootChoice | rootChoiceProj (m + 1) c = v} := by
      ext ⟨ω, c⟩
      simp only [randRootBallEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
      exact ⟨fun h ↦ ⟨rootChoiceProj (m + 1) c, h, rfl⟩, fun ⟨v, hv, hc⟩ ↦ hc ▸ hv⟩
    rw [heq]
    refine MeasurableSet.iUnion fun v ↦ MeasurableSet.prod ?_ ?_
    · rw [show {ω : Ω | ballClass r hr (finToRootedDigraphSpace (G (m + 1) ω) v) = H} =
          (fun ω ↦ decide (ballClass r hr (finToRootedDigraphSpace (G (m + 1) ω) v) = H)) ⁻¹'
            {true} by ext ω; simp]
      exact (measurableSet_singleton true).preimage (measurable_of_isRandomDigraph (hGm (m + 1))
        fun D ↦ decide (ballClass r hr (finToRootedDigraphSpace D v) = H))
    · exact (measurable_rootChoiceProj (m + 1)) (measurableSet_singleton v)

private lemma prob_randRootBallEvent_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) (r : ℕ) (hr : 1 ≤ r) (H : RootedDigraphSpace)
    (m : ℕ) :
    (P.prod rootLaw).real (randRootBallEvent G r hr H (m + 1)) =
      ∫ ω, empiricalBallProp (G (m + 1) ω) r hr H ∂P := by
  classical
  let s := randRootBallEvent G r hr H (m + 1)
  have hs : MeasurableSet s := measurableSet_randRootBallEvent hGm r hr H (m + 1)
  have hInt : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) (P.prod rootLaw) :=
    Integrable.of_bound ((measurable_const.indicator hs).aestronglyMeasurable) 1
      (Eventually.of_forall fun p ↦ by by_cases hp : p ∈ s <;> simp [hp])
  have hprob : (P.prod rootLaw).real s =
      ∫ p, s.indicator (fun _ ↦ (1 : ℝ)) p ∂(P.prod rootLaw) := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  rw [hprob, MeasureTheory.integral_prod _ hInt]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hfun : (fun c : RootChoice ↦ s.indicator (fun _ ↦ (1 : ℝ)) (ω, c)) =
      fun c ↦ (fun v : Fin (m + 1) ↦
        if ballClass r hr (finToRootedDigraphSpace (G (m + 1) ω) v) = H then (1 : ℝ) else 0)
          (rootChoiceProj (m + 1) c) := by
    ext c
    simp only [s, randRootBallEvent, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [hfun, integral_rootChoiceProj (n := m + 1) (fun v ↦
    if ballClass r hr (finToRootedDigraphSpace (G (m + 1) ω) v) = H then (1 : ℝ) else 0)]
  simp only [empiricalBallProp_def]

/-- **Eq. (1.5)** (`eq: local weak convergence`): forward-backward local weak convergence equals
uniform-root ball-probability convergence `\mathbb{P}(B_r^{(G_n)}(o_n) \cong H) \to
\mu(B_r^{(G)}(o) \cong H)`. -/
theorem TendstoFBLocalWeak.tendsto_prob_uniformRoot_ballClass {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    (hGm : ∀ n, IsRandomDigraph (G n)) {μ : ProbabilityMeasure RootedDigraphSpace}
    (hweak : TendstoFBLocalWeak P G μ) (r : ℕ) (hr : 1 ≤ r) (H : RootedDigraphSpace) :
    Tendsto (fun n ↦ (P.prod rootLaw).real (randRootBallEvent G r hr H n)) atTop
      (𝓝 ((μ : Measure RootedDigraphSpace).real {x | ballClass r hr x = H})) := by
  have ht := (hweak.tendsto_integral_empiricalBallProp r hr H).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun m : ℕ ↦ ∫ ω, empiricalBallProp (G (m + 1) ω) r hr H ∂P) atTop _ at ht
  have heq : (fun m : ℕ ↦ ∫ ω, empiricalBallProp (G (m + 1) ω) r hr H ∂P) =
      fun m ↦ (P.prod rootLaw).real (randRootBallEvent G r hr H (m + 1)) :=
    funext fun m ↦ (prob_randRootBallEvent_eq_integral hGm r hr H m).symm
  rw [heq] at ht
  exact (tendsto_add_atTop_iff_nat 1).mp ht

end Eq1_5_LocalWeakBallConvergence

section Section6_2_WeakComponentsAndBowTie

/-- Vertex set `\mathscr{C}_{\max}^-` of the in-component of `maxSCCFinset D`. -/
def inCompMaxSCCSet {V : Type*} [Fintype V] (D : Digraph V) : Set V :=
  ⋃ v ∈ maxSCCFinset D, inCompSet D v

lemma inCompMaxSCCSet_def {V : Type*} [Fintype V] (D : Digraph V) :
    inCompMaxSCCSet D = ⋃ v ∈ maxSCCFinset D, inCompSet D v := by rfl

/-- Cardinality `|\mathscr{C}_{\max}^-|` of the in-component of `maxSCCFinset D`. -/
noncomputable def inCompMaxSCCCard {V : Type*} [Fintype V] (D : Digraph V) : ℕ :=
  (inCompMaxSCCSet D).ncard

lemma inCompMaxSCCCard_def {V : Type*} [Fintype V] (D : Digraph V) :
    inCompMaxSCCCard D = (inCompMaxSCCSet D).ncard := by rfl

theorem inCompMaxSCCSet_eq_inCompSet_of_mem {V : Type*} [Fintype V] {D : Digraph V} {v : V}
    (hv : v ∈ maxSCCFinset D) : inCompMaxSCCSet D = inCompSet D v := by
  have _ : Nonempty V := ⟨v⟩
  obtain ⟨C, hC_eq, _⟩ := (isMaxSCCFinset_def D (maxSCCFinset D)).mp (isMaxSCCFinset_maxSCCFinset D)
  have hvC : D.toSCC v = C := Digraph.SCC.mem_finset.mp (hC_eq.symm ▸ hv)
  ext x; simp only [inCompMaxSCCSet_def, Set.mem_iUnion, exists_prop]
  refine ⟨?_, fun hx ↦ ⟨v, hv, hx⟩⟩
  rintro ⟨u, hu, hx⟩
  have huC : D.toSCC u = C := Digraph.SCC.mem_finset.mp (hC_eq.symm ▸ hu)
  rwa [← inCompSet_eq_of_toSCC_eq (huC.trans hvC.symm)]

/-- **Figure 2 (`Fig: bowtie`) identity**: on any finite nonempty digraph, the largest SCC is the
intersection of its in-component `\mathscr{C}_{\max}^-` and out-component
`\mathscr{C}_{\max}^+`. -/
theorem bowtie_maxSCC_eq_inter {V : Type*} [Fintype V] [Nonempty V] (D : Digraph V) :
    (maxSCCFinset D : Set V) = inCompMaxSCCSet D ∩ outCompMaxSCCSet D := by
  obtain ⟨C, hC_eq, _⟩ := (isMaxSCCFinset_def D (maxSCCFinset D)).mp (isMaxSCCFinset_maxSCCFinset D)
  obtain ⟨v, hvC⟩ := D.toSCC_surjective C
  have hv : v ∈ maxSCCFinset D := hC_eq ▸ Digraph.SCC.mem_finset.mpr hvC
  rw [inCompMaxSCCSet_eq_inCompSet_of_mem hv, outCompMaxSCCSet_eq_outCompSet_of_mem hv,
    ← sccVertexSet_eq_inCompSet_inter_outCompSet, sccVertexSet_eq_carrier, hvC,
    ← Digraph.SCC.coe_finset, hC_eq]

/-- Set `{x : |\mathscr{C}^+_o| = \infty}` on `RootedDigraphSpace`. -/
def infOutSet : Set RootedDigraphSpace := {x : RootedDigraphSpace | outCompENatCardSpace x = ⊤}

/-- Set `{x : |\mathscr{C}^+_o| \ge k}` on `RootedDigraphSpace`. -/
def largeOutSet (k : ℕ) : Set RootedDigraphSpace :=
  {x : RootedDigraphSpace | (k : ℕ∞) ≤ outCompENatCardSpace x}

@[simp, grind =]
theorem mem_largeOutSet_iff {k : ℕ} {x : RootedDigraphSpace} :
    x ∈ largeOutSet k ↔ (k : ℕ∞) ≤ outCompENatCardSpace x := by rfl

@[simp, grind =]
theorem mem_infOutSet_iff {x : RootedDigraphSpace} :
    x ∈ infOutSet ↔ outCompENatCardSpace x = ⊤ := by rfl

theorem infOutSet_eq_iInter : infOutSet = ⋂ k : ℕ, largeOutSet k := by
  ext x; simp [ENat.eq_top_iff_forall_ge]

theorem measurableSet_largeOutSet (k : ℕ) : MeasurableSet (largeOutSet k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show largeOutSet 0 = Set.univ from by ext x; simp]; exact MeasurableSet.univ
  · exact measurableSet_of_ballClass hk fun _ _ h ↦
      outCompENatCard_ge_iff_of_ballClass_eq hk le_rfl h

theorem measurableSet_infOutSet : MeasurableSet infOutSet := by
  rw [infOutSet_eq_iInter]; exact MeasurableSet.iInter measurableSet_largeOutSet

private theorem tendsto_measureReal_largeOutSet (μ : ProbabilityMeasure RootedDigraphSpace) :
    Tendsto (fun k : ℕ ↦ (μ : Measure RootedDigraphSpace).real (largeOutSet k)) atTop
      (𝓝 ((μ : Measure RootedDigraphSpace).real infOutSet)) := by
  rw [infOutSet_eq_iInter]
  have hmeas := MeasureTheory.tendsto_measure_iInter_atTop
    (fun k ↦ (measurableSet_largeOutSet k).nullMeasurableSet)
    (fun _ _ h _ hx ↦ by rw [mem_largeOutSet_iff] at hx ⊢; exact (Nat.cast_le.mpr h).trans hx)
    ⟨0, measure_ne_top (μ : Measure RootedDigraphSpace) _⟩
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hmeas

private lemma maxSCCSize_le_outCompCard_of_mem_inCompMaxSCCSet {V : Type*} [Fintype V]
    {D : Digraph V} {x : V} (hx : x ∈ inCompMaxSCCSet D) : maxSCCSize D ≤ outCompCard D x := by
  simp only [inCompMaxSCCSet_def, Set.mem_iUnion, exists_prop] at hx
  obtain ⟨v, hv_mem, hxv⟩ := hx
  have _ : Nonempty V := ⟨v⟩
  obtain ⟨C, hC_eq, hC_card⟩ :=
    (isMaxSCCFinset_def D (maxSCCFinset D)).mp (isMaxSCCFinset_maxSCCFinset D)
  have hvC : D.toSCC v = C := Digraph.SCC.mem_finset.mp (hC_eq.symm ▸ hv_mem)
  have hsub : (maxSCCFinset D : Set V) ⊆ outCompSet D x := by
    intro u hu
    have huC : D.toSCC u = C := Digraph.SCC.mem_finset.mp (hC_eq.symm ▸ hu)
    have hvu : D.edist v u < ⊤ := by
      rw [lt_top_iff_ne_top, Digraph.edist_ne_top_iff_reflTransGen]
      exact (Digraph.toSCC_eq_iff.mp (hvC.trans huC.symm)).1
    exact mem_outCompSet_iff.mpr (lt_of_le_of_lt (D.edist_triangle x v u)
      (WithTop.add_lt_top.mpr ⟨mem_inCompSet_iff.mp hxv, hvu⟩))
  rw [← hC_card, hC_eq, ← Set.ncard_coe_finset, outCompCard_def]
  exact Set.ncard_le_ncard hsub (Set.toFinite _)

/-- Symmetric Section 6.2 bound: `|\mathscr{C}_{\max}^-| / n \le \mu(|\mathscr{C}^+_o| = \infty)
+ o_{\mathbb{P}}(1)`. -/
theorem inCompMaxSCC_prop_prob_ge_add_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hmax_div : ∀ M : ℕ, Tendsto (fun n ↦ P.real {ω | maxSCCSize (G n ω) < M}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (μ : Measure RootedDigraphSpace).real infOutSet + ε ≤
      (inCompMaxSCCCard (G n ω) : ℝ) / (n : ℝ)}) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ :=
    Metric.tendsto_atTop.mp (tendsto_measureReal_largeOutSet μ) (ε / 2) (half_pos hε)
  let k : ℕ := max K 1
  have hk1 : 1 ≤ k := le_max_right K 1
  have hlk : (μ : Measure RootedDigraphSpace).real (largeOutSet k) <
      (μ : Measure RootedDigraphSpace).real infOutSet + ε / 2 := by
    have hk' := hK k (le_max_left K 1); rw [Real.dist_eq, abs_lt] at hk'; linarith [hk'.2]
  have hloc := hconv.tendstoInProb_indicator_of_ballClass hk1 (largeOutSet k)
    fun _ _ h ↦ outCompENatCard_ge_iff_of_ballClass_eq hk1 le_rfl h
  have hsum : Tendsto (fun n ↦
      P.real {ω | maxSCCSize (G n ω) < k} +
      P.real {ω | ε / 2 ≤ empiricalLocalMean (G n ω) ((largeOutSet k).indicator (fun _ ↦ (1 : ℝ))) -
        (μ : Measure RootedDigraphSpace).real (largeOutSet k)}) atTop (𝓝 0) := by
    simpa using (hmax_div k).add (hloc.prob_sub_ge_tendsto_zero (half_pos hε))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ measureReal_nonneg) fun n ↦ (measureReal_mono ?_).trans (measureReal_union_le _ _)
  classical intro ω hω; by_contra hnot
  simp only [Set.mem_ofPred_eq, Set.mem_union, not_or, not_lt, not_le] at hω hnot
  have heq_mean : empiricalLocalMean (G n ω) ((largeOutSet k).indicator (fun _ ↦ (1 : ℝ))) =
      ((#{x : Fin n | k ≤ outCompCard (G n ω) x} : ℕ) : ℝ) / (n : ℝ) := by
    rw [empiricalLocalMean_def, div_eq_inv_mul]; congr 1; rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hmem : finToRootedDigraphSpace (G n ω) v ∈ largeOutSet k ↔ k ≤ outCompCard (G n ω) v := by
      rw [finToRootedDigraphSpace_def, mem_largeOutSet_iff,
        outCompENatCardSpace_toRootedDigraphSpace, ← natCast_outCompCard_eq_outCompENatCard,
        Nat.cast_le]
    by_cases hv : k ≤ outCompCard (G n ω) v
    · simp [Set.indicator_of_mem (hmem.mpr hv), hv]
    · simp [Set.indicator_of_notMem (fun h ↦ hv (hmem.mp h)), hv]
  have hcard_le : (inCompMaxSCCCard (G n ω) : ℝ) / (n : ℝ) ≤
      empiricalLocalMean (G n ω) ((largeOutSet k).indicator (fun _ ↦ (1 : ℝ))) := by
    rw [heq_mean, inCompMaxSCCCard_def, ← Set.ncard_coe_finset]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Set.ncard_le_ncard (fun x hx ↦ by
      simpa using hnot.1.trans (maxSCCSize_le_outCompCard_of_mem_inCompMaxSCCSet hx))
      (Set.toFinite _))) (Nat.cast_nonneg n)
  linarith [hnot.2]

private lemma le_of_prob_ge_add_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInProb P X (fun _ ↦ a))
    (hub : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | b + ε ≤ X n ω}) atTop (𝓝 0)) : a ≤ b := by
  by_contra hlt; push Not at hlt
  let ε : ℝ := (a - b) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hsum : Tendsto (fun n ↦ P.real {ω | X n ω ≤ a - ε} + P.real {ω | b + ε ≤ X n ω})
      atTop (𝓝 0) := by simpa using (hX.prob_sub_le_tendsto_zero hε).add (hub ε hε)
  have h1 : ∀ n, (1 : ℝ) ≤ P.real {ω | X n ω ≤ a - ε} + P.real {ω | b + ε ≤ X n ω} := fun n ↦ by
    have huniv : (Set.univ : Set Ω) ⊆ {ω | X n ω ≤ a - ε} ∪ {ω | b + ε ≤ X n ω} := fun ω _ ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq]; dsimp [ε]; by_cases h : X n ω ≤ a - (a - b) / 3
      · exact .inl h
      · exact .inr (by linarith)
    exact (probReal_univ (μ := P)).symm.le.trans ((measureReal_mono huniv).trans
      (measureReal_union_le _ _))
  linarith [ge_of_tendsto hsum (Eventually.of_forall h1)]

/-- **Section 6.2 Open Problem deduction** (line 1234): if `|\mathscr{C}_{\max}^+| / n \convp
\alpha^+` (with `|\mathscr{C}_{\max}| \convp \infty`), then `\alpha^+ \le \mu(|\mathscr{C}_o^-| =
\infty)`. -/
theorem outCompMaxSCC_limit_le_inCompInfProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hmax_div : ∀ M : ℕ, Tendsto (fun n ↦ P.real {ω | maxSCCSize (G n ω) < M}) atTop (𝓝 0))
    {α_plus : ℝ}
    (hlim : TendstoInProb P (fun n ω ↦ (outCompMaxSCCCard (G n ω) : ℝ) / (n : ℝ))
      (fun _ ↦ α_plus)) :
    α_plus ≤ (μ : Measure RootedDigraphSpace).real infInSet :=
  le_of_prob_ge_add_tendsto_zero hlim
    fun _ hε ↦ outCompMaxSCC_prop_prob_ge_add_tendsto_zero hconv hmax_div hε

/-- Symmetric Section 6.2 deduction: if `|\mathscr{C}_{\max}^-| / n \convp \alpha^-`, then
`\alpha^- \le \mu(|\mathscr{C}_o^+| = \infty)`. -/
theorem inCompMaxSCC_limit_le_outCompInfProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : (n : ℕ) → Ω → Digraph (Fin n)}
    {μ : ProbabilityMeasure RootedDigraphSpace} (hconv : TendstoFBLocalInProb P G μ)
    (hmax_div : ∀ M : ℕ, Tendsto (fun n ↦ P.real {ω | maxSCCSize (G n ω) < M}) atTop (𝓝 0))
    {α_minus : ℝ}
    (hlim : TendstoInProb P (fun n ω ↦ (inCompMaxSCCCard (G n ω) : ℝ) / (n : ℝ))
      (fun _ ↦ α_minus)) :
    α_minus ≤ (μ : Measure RootedDigraphSpace).real infOutSet :=
  le_of_prob_ge_add_tendsto_zero hlim
    fun _ hε ↦ inCompMaxSCC_prop_prob_ge_add_tendsto_zero hconv hmax_div hε

/-- Maximum size of an undirected weakly connected component `Digraph.WCC` (`Ignoring the
directions of edges`, lines 1239-1240). -/
noncomputable def maxWCCSize {V : Type*} [Fintype V] (D : Digraph V) : ℕ := by
  classical
  let _ : Fintype D.WCC := Fintype.ofFinite D.WCC
  exact (Finset.univ : Finset D.WCC).sup fun W ↦ W.finset.card

theorem maxSCCSize_le_maxWCCSize {V : Type*} [Fintype V] (D : Digraph V) :
    maxSCCSize D ≤ maxWCCSize D := by
  classical
  let _ : Fintype D.WCC := Fintype.ofFinite D.WCC
  rcases isEmpty_or_nonempty V with hE | hNE
  · simp
  · obtain ⟨C, hC⟩ := exists_scc_card_eq_maxSCCSize D
    have hsub : C.finset ⊆ C.toWCC.finset := fun v hv ↦ by
      rw [Digraph.SCC.mem_finset] at hv
      rw [Digraph.WCC.mem_finset, ← hv, Digraph.SCC.toWCC_toSCC]
    calc maxSCCSize D = C.finset.card := hC.symm
      _ ≤ C.toWCC.finset.card := Finset.card_le_card hsub
      _ ≤ maxWCCSize D :=
          Finset.le_sup (f := fun W : D.WCC ↦ W.finset.card) (Finset.mem_univ C.toWCC)

end Section6_2_WeakComponentsAndBowTie

section JointNonVacuityInstantiations

theorem ballClass_two_spine_ne_leaf :
    ballClass 2 (by omega) spineRoot ≠ ballClass 2 (by omega) leafRoot := by
  intro heq
  have hout_l : outDegreeSpace leafRoot = 0 := by
    rw [leafRoot_def, outDegreeSpace_toRootedDigraphSpace]
    have hempty : hairyLine.outNeighborSet (0, true) = ∅ := by
      ext v; simp [Digraph.mem_outNeighborSet_iff, hairyLine_adj_iff]
    simp [hempty]
  have hdeg := outDegreeSpace_eq_of_ballClass_eq (r := 2) le_rfl heq
  linarith [spineRoot_degrees_and_giantOut.2.1, hout_l]

/-- Joint non-vacuity instantiation of Theorem 1.2 and Remark 1.2 (`rem-limiting-giant`) on
`(Measure.dirac (), hairyCycleModel, hairyMixMeasure)`. -/
theorem hairyCycle_strongGiant_limit :
    TendstoInProb (Measure.dirac ())
        (fun n ω ↦ (maxSCCSize (hairyCycleModel n ω) : ℝ) / (n : ℝ)) (fun _ ↦ 1 / 2) ∧
      TendstoInProb (Measure.dirac ())
        (fun n ω ↦ (secondSCCSize (hairyCycleModel n ω) : ℝ) / (n : ℝ)) (fun _ ↦ 0) ∧
      sccInfProb hairyMixMeasure < survivalProb hairyMixMeasure := by
  have hmain := (strongGiant_iff_almostLocalGiantCond hairyCycle_isRandomDigraph
    hairyCycle_tendstoFBLocalInProb).mpr hairyCycle_almostLocalGiantCond
  rw [hairyMixMeasure_survivalProb] at hmain
  exact ⟨hmain.1, hmain.2,
    by rw [hairyMixMeasure_sccInfProb, hairyMixMeasure_survivalProb]; norm_num⟩

/-- Joint non-vacuity instantiation of Theorem 1.3 (`v_1(1, 2)/n`, half-degree sum, and exact
induced arc density) on `(Measure.dirac (), hairyCycleModel, hairyMixMeasure)`. -/
theorem hairyCycle_thm13_instantiation :
    TendstoInProb (Measure.dirac ())
        (fun n ω ↦ (giantDegCount (hairyCycleModel n ω) 1 2 : ℝ) / (n : ℝ)) (fun _ ↦ 1 / 2) ∧
      TendstoInProb (Measure.dirac ())
        (fun n ω ↦ giantHalfDegSum (hairyCycleModel n ω) / (n : ℝ)) (fun _ ↦ 3 / 4) ∧
      TendstoInProb (Measure.dirac ())
        (fun n ω ↦
          (((hairyCycleModel n ω).induce
            (maxSCCFinset (hairyCycleModel n ω) : Set (Fin n))).arcCount : ℝ) / (n : ℝ))
        (fun _ ↦ 1 / 2) := by
  have h1 := giantDegCount_prop_tendstoInProb hairyCycle_isRandomDigraph
    hairyCycle_tendstoFBLocalInProb hairyCycle_almostLocalGiantCond 1 2
  have h1_rhs : (hairyMixMeasure : Measure RootedDigraphSpace).real
      (infInOutSet ∩ degPairSet 1 2) = 1 / 2 := by
    classical
    rw [hairyMixMeasure_real (measurableSet_infInOutSet.inter (measurableSet_degPairSet 1 2))]
    have hs : spineRoot ∈ infInOutSet ∩ degPairSet 1 2 := by
      rw [Set.mem_inter_iff, mem_degPairSet_iff]
      exact ⟨spineRoot_mem_infInOutSet, spineRoot_degrees_and_giantOut.1,
        spineRoot_degrees_and_giantOut.2.1⟩
    have hl : leafRoot ∉ infInOutSet ∩ degPairSet 1 2 := fun h ↦ leafRoot_notMem_infInOutSet h.1
    simp [hs, hl]
  have h2 := giantHalfDegSum_prop_tendstoInProb hairyCycle_isRandomDigraph
    hairyCycle_tendstoFBLocalInProb hairyCycle_almostLocalGiantCond
    hairyCycle_uniformIntegrable_inDeg hairyCycle_uniformIntegrable_outDeg
  have h3 := giantInduceArcCount_prop_tendstoInProb hairyCycle_isRandomDigraph
    hairyCycle_tendstoFBLocalInProb hairyCycle_almostLocalGiantCond
    hairyCycle_uniformIntegrable_inDeg hairyCycle_uniformIntegrable_outDeg
  rw [h1_rhs] at h1
  rw [hairyMixMeasure_halfDeg_integral] at h2
  rw [hairyMixMeasure_giantOutDeg_integral] at h3
  exact ⟨h1, h2, h3⟩

/-- Joint non-vacuity instantiation of Theorem 1.4 at `r = 2`, `H = ballClass 2 _ leafRoot`. -/
theorem hairyCycle_thm14_leafBall_instantiation :
    let H := ballClass 2 (by omega) leafRoot
    TendstoInProb (Measure.dirac ())
        (fun n ω ↦ giantBallProp (hairyCycleModel n ω) 2 (by omega) H) (fun _ ↦ 0) ∧
      TendstoInProb (Measure.dirac ())
        (fun n ω ↦ giantComplBallProp (hairyCycleModel n ω) 2 (by omega) H) (fun _ ↦ 1 / 2) := by
  intro H
  have h1 := giantBallProp_tendstoInProb hairyCycle_isRandomDigraph
    hairyCycle_tendstoFBLocalInProb hairyCycle_almostLocalGiantCond 2 (by omega) H
  have h2 := giantComplBallProp_tendstoInProb hairyCycle_isRandomDigraph
    hairyCycle_tendstoFBLocalInProb hairyCycle_almostLocalGiantCond 2 (by omega) H
  have hm_ball : MeasurableSet {x : RootedDigraphSpace | ballClass 2 (by omega) x = H} :=
    measurableSet_of_ballClass (r := 2) (by omega) fun _ _ h ↦ by simp [h]
  have hr1 : (hairyMixMeasure : Measure RootedDigraphSpace).real
      (infInOutSet ∩ {x | ballClass 2 (by omega) x = H}) = 0 := by
    classical
    rw [hairyMixMeasure_real (measurableSet_infInOutSet.inter hm_ball)]
    have hs : spineRoot ∉ infInOutSet ∩ {x | ballClass 2 (by omega) x = H} := fun h ↦
      ballClass_two_spine_ne_leaf h.2
    have hl : leafRoot ∉ infInOutSet ∩ {x | ballClass 2 (by omega) x = H} := fun h ↦
      leafRoot_notMem_infInOutSet h.1
    simp [hs, hl]
  have hr2 : (hairyMixMeasure : Measure RootedDigraphSpace).real
      (infInOutSetᶜ ∩ {x | ballClass 2 (by omega) x = H}) = 1 / 2 := by
    classical
    rw [hairyMixMeasure_real (measurableSet_infInOutSet.compl.inter hm_ball)]
    have hs : spineRoot ∉ infInOutSetᶜ ∩ {x | ballClass 2 (by omega) x = H} := fun h ↦
      h.1 spineRoot_mem_infInOutSet
    have hl : leafRoot ∈ infInOutSetᶜ ∩ {x | ballClass 2 (by omega) x = H} :=
      ⟨leafRoot_notMem_infInOutSet, rfl⟩
    simp [hs, hl]
  rw [hr1] at h1; rw [hr2] at h2
  exact ⟨h1, h2⟩

/-- Joint non-vacuity instantiation of Theorems 1.5 and 1.6 on `hairyCycleModel`. -/
theorem hairyCycle_sccCount_instantiation :
    TendstoInProb (Measure.dirac ())
      (fun n ω ↦ (sccCount (hairyCycleModel n ω) : ℝ) / (n : ℝ)) (fun _ ↦ 1 / 2) := by
  have h := sccCount_prop_tendstoInProb_of_isLocallyTreeLike hairyCycle_isRandomDigraph
    hairyCycle_isLocallyTreeLike hairyCycle_almostLocalGiantCond
  rw [hairyMixMeasure_survivalProb] at h
  norm_num at h
  exact h

end JointNonVacuityInstantiations

end Papers.arxiv_2403_02137
