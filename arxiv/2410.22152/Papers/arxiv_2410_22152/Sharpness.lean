module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyang Li, "Critical site percolation
   and cutsets", arXiv:2410.22152, https://arxiv.org/abs/2410.22152, DOI:
   https://doi.org/10.1214/25-ecp679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.PivotalRusso
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2410_22152.Basic

import PaperLib.Probability.Percolation.DisjointOccurrence
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Russo Differential Inequality and Disjoint-Occurrence Exit Bounds for Site Percolation

Under standard Lean axioms, this module formalizes the finite-box boundary exit probability curve,
its Margulis–Russo differential lower bound in terms of the boundary functional $\varphi_p^v(S)$,
and the van den Berg–Kesten exit inequalities for Bernoulli site percolation on locally finite
connected graphs (`arXiv:2410.22152`, Section 2).

## Main declarations

- `Papers.arxiv_2410_22152.siteBoxExitEvent`,
  `Papers.arxiv_2410_22152.mem_siteBoxExitEvent_iff_exists_walk_compl`,
  `Papers.arxiv_2410_22152.iInter_siteBoxExitEvent_graphBallFinset`,
  `Papers.arxiv_2410_22152.tendsto_siteMeasure_real_siteBoxExitEvent_graphBallFinset`:
  finite-box boundary exit event $\{x \leftrightarrow \Lambda^c\}$, complement-walk equivalence,
  and radial convergence to $\theta_G^{\mathrm{site}}(p, w)$.
- `Papers.arxiv_2410_22152.siteBoxExitProb`,
  `Papers.arxiv_2410_22152.siteBoxExitProb_eq_multilinearExt`,
  `Papers.arxiv_2410_22152.continuousOn_siteBoxExitProb`,
  `Papers.arxiv_2410_22152.hasDerivAt_siteBoxExitProb`,
  `Papers.arxiv_2410_22152.differentiableAt_siteBoxExitProb`: real probability curve
  $q \mapsto \mathbb{P}_q(v \leftrightarrow \Lambda^c)$, multilinear polynomial representation on
  $[0, 1]$, continuity on $[0, 1]$, and Russo differentiability on $(0, 1)$.
- `Papers.arxiv_2410_22152.boxDisconnectedFinset`,
  `Papers.arxiv_2410_22152.boxDisconnectedFinset_eq_iff`,
  `Papers.arxiv_2410_22152.indepSet_siteSubgraphReachSetEvent_boxDisconnectedFinset`,
  `siteMeasure_real_pivotalSet_inter_boxDisconnectedFinset_of_mem_vertexInterior`,
  `siteMeasure_real_pivotalSet_inter_boxDisconnectedFinset_of_notMem_vertexInterior`,
  `Papers.arxiv_2410_22152.deriv_siteBoxExitProb_ge`: random disconnected subset
  $\mathcal{H} = \{x \in \Lambda \mid x \nleftrightarrow \Lambda^c\}$, coordinate-splitting
  characterization, exact pivotality factorizations, and differential inequality for
  $\frac{d}{dp}\mathbb{P}_p(v \leftrightarrow \Lambda^c)$.
- `siteMeasure_siteSubgraphReachSetEvent_le_tsum_of_mem_vertexInterior`,
  `siteMeasure_siteSubgraphReachSetEvent_le_tsum_of_notMem_vertexInterior`,
  `siteMeasure_real_siteSubgraphReachSetEvent_le_tsum_of_mem_vertexInterior`,
  `siteMeasure_real_siteSubgraphReachSetEvent_le_tsum_of_notMem_vertexInterior`,
  `siteMeasure_real_siteSubgraphReachSetEvent_le_sum_of_mem_vertexInterior`,
  `siteMeasure_real_siteSubgraphReachSetEvent_le_sum_of_notMem_vertexInterior`,
  `Papers.arxiv_2410_22152.siteTheta_le_sum_siteSubgraphReachSetEvent_mul_siteTheta`:
  disjoint-occurrence exit bounds for $\{u \xleftrightarrow{A} B\}$ across $S \setminus S^\circ$
  for arbitrary subsets $S \subseteq V$ (and finite $S$) together with the recursive inequality for
  $\theta_G^{\mathrm{site}}(p, u)$.

## Source correspondence

- `percLP.tex`:
  - Section 2, Lemma 2.6 (`\label{l72}`, lines 332–387), including Equation (2.4) (`\label{pp1}`,
    line 351), Equation (2.5) (`\label{pp2}`, lines 363–366), and Equation (2.6) (`\label{pp3}`,
    lines 371–374).
  - Section 2, Lemma 2.7 (`\label{l73}`, lines 389–412) and its infinite-cluster specialization
    used in the proof of Lemma 2.5(2) (line 448).

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2410_22152

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

variable {V : Type*}

/-! ### 1. Finite-Box Boundary Connectivity, Radial Limit, and Probability Curve -/

private lemma exists_first_exit_walk {G : SimpleGraph V} {U : Set V} :
    ∀ {a b : V} (p : G.Walk a b), a ∈ U → b ∉ U →
      ∃ (x y : V) (hxy : G.Adj x y) (p₁ : G.Walk a x) (p₂ : G.Walk y b),
        x ∈ U ∧ y ∉ U ∧ (∀ z ∈ p₁.support, z ∈ U) ∧ p = p₁.append (Walk.cons hxy p₂)
  | _, _, .nil, ha, hb => False.elim (hb ha)
  | a, _, @Walk.cons _ _ _ w _ hadj q, ha, hb => by
    by_cases hw : w ∈ U
    · obtain ⟨x, y, hxy, q₁, p₂, hxU, hyU, hq₁, rfl⟩ := exists_first_exit_walk q hw hb
      refine ⟨x, y, hxy, Walk.cons hadj q₁, p₂, hxU, hyU, fun z hz ↦ ?_, rfl⟩
      rcases List.mem_cons.mp (Walk.support_cons hadj q₁ ▸ hz) with rfl | hz'
      · exact ha
      · exact hq₁ z hz'
    · exact ⟨a, w, hadj, Walk.nil, q, ha, hw, fun z hz ↦ List.mem_singleton.mp hz ▸ ha, rfl⟩

private noncomputable def siteZeroExtend (U : Set V) (η : ↥U → Bool) (x : V) : Bool := by
  classical exact if hx : x ∈ U then η ⟨x, hx⟩ else false

private lemma siteZeroExtend_of_mem {U : Set V} (η : ↥U → Bool) {x : V} (hx : x ∈ U) :
    siteZeroExtend U η x = η ⟨x, hx⟩ := by
  classical simp [siteZeroExtend, hx]

private lemma siteZeroExtend_of_notMem {U : Set V} (η : ↥U → Bool) {x : V} (hx : x ∉ U) :
    siteZeroExtend U η x = false := by
  classical simp [siteZeroExtend, hx]

private lemma siteZeroExtend_mono (U : Set V) : Monotone (siteZeroExtend U) :=
  fun _ _ hle x ↦ by
    by_cases hx : x ∈ U
    · rw [siteZeroExtend_of_mem _ hx, siteZeroExtend_of_mem _ hx]; exact hle ⟨x, hx⟩
    · rw [siteZeroExtend_of_notMem _ hx, siteZeroExtend_of_notMem _ hx]

private lemma siteZeroExtend_domRestrict_le (U : Set V) (ω : V → Bool) :
    siteZeroExtend U (U.domRestrict ω) ≤ ω := fun x ↦ by
  by_cases hx : x ∈ U
  · rw [siteZeroExtend_of_mem _ hx]; rfl
  · rw [siteZeroExtend_of_notMem _ hx]; exact Bool.false_le (ω x)

private lemma domRestrict_siteZeroExtend (U : Set V) (η : ↥U → Bool) :
    U.domRestrict (siteZeroExtend U η) = η := by
  ext ⟨x, hx⟩; exact siteZeroExtend_of_mem η hx

private lemma measurableSet_comap_of_finite_support {U W : Set V} (hUW : U ⊆ W) (hU : U.Finite)
    {E : Set (V → Bool)}
    (hcongr : ∀ ω₁ ω₂ : V → Bool, (∀ z ∈ U, ω₁ z = ω₂ z) → (ω₁ ∈ E ↔ ω₂ ∈ E)) :
    MeasurableSet[MeasurableSpace.comap W.domRestrict MeasurableSpace.pi] E := by
  have : Finite ↥U := hU.to_subtype
  let res : (↥W → Bool) → (↥U → Bool) := fun η z ↦ η ⟨z.1, hUW z.2⟩
  have hres_meas : Measurable res := Measurable.of_eval fun z ↦ measurable_pi_apply _
  let EU : Set (↥U → Bool) := U.domRestrict '' E
  have hEU_meas : MeasurableSet EU := Set.Countable.measurableSet (Set.to_countable EU)
  refine ⟨res ⁻¹' EU, hres_meas hEU_meas, Set.ext fun ω ↦ ?_⟩
  simp only [Set.mem_preimage, EU, Set.mem_image]
  exact ⟨fun ⟨ω', hω', heq⟩ ↦ (hcongr ω' ω fun z hz ↦ congrFun heq ⟨z, hz⟩).mp hω',
    fun hω ↦ ⟨ω, hω, rfl⟩⟩

/-- Finite-box boundary exit event $\{x \leftrightarrow \Lambda^c\}$: vertex $x$ reaches the
internal vertex boundary of $\Lambda$ via an open path supported inside $\Lambda$. -/
noncomputable def siteBoxExitEvent (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) (x : V) :
    Set (V → Bool) :=
  siteSubgraphReachSetEvent G (Λ : Set V) x (finiteInternalBoundary G Λ : Set V)

/-- Definitional expansion of `siteBoxExitEvent`. -/
theorem siteBoxExitEvent_def (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) (x : V) :
    siteBoxExitEvent G Λ x =
      siteSubgraphReachSetEvent G (Λ : Set V) x (finiteInternalBoundary G Λ : Set V) := rfl

/-- Membership characterization for `siteBoxExitEvent`. -/
@[simp, grind =]
theorem mem_siteBoxExitEvent {G : SimpleGraph V} [G.LocallyFinite] {Λ : Finset V} {x : V}
    {ω : V → Bool} :
    ω ∈ siteBoxExitEvent G Λ x ↔
      ∃ y ∈ finiteInternalBoundary G Λ, ω ∈ siteSubgraphConnEvent G (Λ : Set V) x y := by
  simp [siteBoxExitEvent_def]

/-- Identification of `siteBoxExitEvent G Λ x` with
`G.siteArmEvent Λ (finiteInternalBoundary G Λ) x`. -/
theorem siteBoxExitEvent_eq_siteArmEvent (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V)
    (x : V) :
    siteBoxExitEvent G Λ x = G.siteArmEvent Λ (finiteInternalBoundary G Λ) x := by
  ext ω; simp [siteBoxExitEvent_def, G.siteArmEvent_def]

/-- When $x \notin \Lambda$, `siteBoxExitEvent G Λ x` is empty. -/
theorem siteBoxExitEvent_of_notMem {G : SimpleGraph V} [G.LocallyFinite] {Λ : Finset V} {x : V}
    (hx : x ∉ Λ) : siteBoxExitEvent G Λ x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hω ↦ by
    obtain ⟨_, _, w, hw⟩ := mem_siteBoxExitEvent.mp hω
    exact hx (Finset.mem_coe.mp (hw x w.start_mem_support).1)

/-- Every configuration in `siteBoxExitEvent G Λ x` opens vertex $x$. -/
theorem eval_true_of_mem_siteBoxExitEvent {G : SimpleGraph V} [G.LocallyFinite] {Λ : Finset V}
    {x : V} {ω : V → Bool} (hω : ω ∈ siteBoxExitEvent G Λ x) : ω x = true := by
  obtain ⟨_, _, w, hw⟩ := mem_siteBoxExitEvent.mp hω
  exact (hw x w.start_mem_support).2

/-- Wired-complement characterization of `siteBoxExitEvent`: for $x \in \Lambda$,
$\omega \in \mathrm{siteBoxExitEvent}\ G\ \Lambda\ x$ holds iff there is a walk in $G$ from $x$ to
$\Lambda^c$ whose vertices inside $\Lambda$ are all open in $\omega$. -/
theorem mem_siteBoxExitEvent_iff_exists_walk_compl {G : SimpleGraph V} [G.LocallyFinite]
    {Λ : Finset V} {x : V} (hx : x ∈ Λ) {ω : V → Bool} :
    ω ∈ siteBoxExitEvent G Λ x ↔
      ∃ z ∉ (Λ : Set V), ∃ w : G.Walk x z, ∀ u ∈ w.support, u ∈ Λ → ω u = true := by
  rw [mem_siteBoxExitEvent]
  constructor
  · rintro ⟨y, hyB, w₀, hw₀⟩
    obtain ⟨_, z, hadj, hzΛ⟩ := mem_finiteInternalBoundary.mp hyB
    refine ⟨z, by simpa using hzΛ, w₀.concat hadj, fun u hu huΛ ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu₀ | rfl
    · exact (hw₀ u hu₀).2
    · exact absurd huΛ hzΛ
  · rintro ⟨z, hzΛ, w, hw⟩
    obtain ⟨a, b, hab, p₁, p₂, haΛ, hbΛ, hp₁, hw_eq⟩ :=
      exists_first_exit_walk w (Finset.mem_coe.mpr hx) hzΛ
    refine ⟨a, mem_finiteInternalBoundary.mpr ⟨Finset.mem_coe.mp haΛ, b, hab, by simpa using hbΛ⟩,
      p₁, fun u hu ↦ ⟨hp₁ u hu, hw u ?_ (Finset.mem_coe.mp (hp₁ u hu))⟩⟩
    rw [hw_eq, Walk.support_append]
    exact List.mem_append_left _ hu

/-- `siteBoxExitEvent G Λ x` depends only on coordinates in $\Lambda$. -/
theorem mem_siteBoxExitEvent_congr {G : SimpleGraph V} [G.LocallyFinite] {Λ : Finset V} {x : V}
    {ω₁ ω₂ : V → Bool} (hΛ : ∀ z ∈ Λ, ω₁ z = ω₂ z) :
    ω₁ ∈ siteBoxExitEvent G Λ x ↔ ω₂ ∈ siteBoxExitEvent G Λ x :=
  mem_siteSubgraphReachSetEvent_congr fun z hz ↦ hΛ z (Finset.mem_coe.mp hz)

/-- `siteBoxExitEvent` is an increasing event. -/
theorem isUpperSet_siteBoxExitEvent (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) (x : V) :
    IsUpperSet (siteBoxExitEvent G Λ x) :=
  isUpperSet_siteSubgraphReachSetEvent G (Λ : Set V) x (finiteInternalBoundary G Λ : Set V)

/-- `siteBoxExitEvent G Λ x` is measurable in the product $\sigma$-algebra on `V → Bool`. -/
theorem measurableSet_siteBoxExitEvent (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V)
    (x : V) : MeasurableSet (siteBoxExitEvent G Λ x) := by
  rw [siteBoxExitEvent_eq_siteArmEvent]
  exact G.measurableSet_siteArmEvent Λ (finiteInternalBoundary G Λ) x

/-- Exit events across concentric graph balls `graphBallFinset G w n` are antitone in the radius
$n$. -/
theorem siteBoxExitEvent_graphBallFinset_anti (G : SimpleGraph V) [G.LocallyFinite] (w : V) :
    Antitone (fun n : ℕ ↦ siteBoxExitEvent G (graphBallFinset G w n) w) := by
  intro m n hmn ω hω
  rw [mem_siteBoxExitEvent_iff_exists_walk_compl (self_mem_graphBallFinset G w n)] at hω
  rw [mem_siteBoxExitEvent_iff_exists_walk_compl (self_mem_graphBallFinset G w m)]
  obtain ⟨z, hz, p, hp⟩ := hω
  exact ⟨z,
    fun hzm ↦ hz (Finset.mem_coe.mpr (graphBallFinset_mono G w hmn (Finset.mem_coe.mp hzm))),
    p, fun u hu hum ↦ hp u hu (graphBallFinset_mono G w hmn hum)⟩

/-- Intersecting `siteBoxExitEvent G (graphBallFinset G w n) w` over all radii $n \in \mathbb{N}$
recovers `G.siteInfClusterEvent w`. -/
theorem iInter_siteBoxExitEvent_graphBallFinset (G : SimpleGraph V) [G.LocallyFinite] (w : V) :
    (⋂ n : ℕ, siteBoxExitEvent G (graphBallFinset G w n) w) = G.siteInfClusterEvent w := by
  ext ω
  simp only [Set.mem_iInter, G.mem_siteInfClusterEvent]
  refine ⟨fun hall hfin ↦ ?_, fun hinf n ↦ ?_⟩
  · classical
    let N : ℕ := (hfin.image (G.dist w)).toFinset.sup id
    obtain ⟨y, hyB, p, hp⟩ := mem_siteBoxExitEvent.mp (hall (N + 1))
    obtain ⟨_, z, hadj, hz_not⟩ := mem_finiteInternalBoundary.mp hyB
    have hy_cl : y ∈ G.siteCluster ω w :=
      (G.mem_siteCluster_iff_exists_walk ω w y).mpr ⟨p, fun u hu ↦ (hp u hu).2⟩
    have hy_dist : G.dist w y ≤ N :=
      Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr ⟨y, hy_cl, rfl⟩)
    have hz_succ : z ∈ graphBallFinset G w (N + 1) := by
      have hrw : G.Reachable w y := ⟨p⟩
      obtain ⟨r, _, hr_len⟩ := hrw.exists_path_of_dist
      exact mem_graphBallFinset_iff_reachable_and_dist_le.mpr
        ⟨⟨p.concat hadj⟩, (G.dist_le (r.concat hadj)).trans
          (by simp [Walk.length_concat, hr_len, hy_dist])⟩
    exact hz_not hz_succ
  · obtain ⟨z, hz_cl, hz_not⟩ :=
      (hinf.sdiff (Finset.finite_toSet (graphBallFinset G w n))).nonempty
    obtain ⟨p, hp⟩ := (G.mem_siteCluster_iff_exists_walk ω w z).mp hz_cl
    exact (mem_siteBoxExitEvent_iff_exists_walk_compl (self_mem_graphBallFinset G w n)).mpr
      ⟨z, hz_not, p, fun u hu _ ↦ hp u hu⟩

/-- Radial limit: as $n \to \infty$, $\mathbb{P}_p(w \leftrightarrow B_G(w, n)^c) \to
\theta_G^{\mathrm{site}}(p, w)$. -/
theorem tendsto_siteMeasure_real_siteBoxExitEvent_graphBallFinset (G : SimpleGraph V)
    [G.LocallyFinite] (p : unitInterval) (w : V) :
    Tendsto
      (fun n : ℕ ↦ (G.siteMeasure p).real (siteBoxExitEvent G (graphBallFinset G w n) w))
      atTop (nhds (G.siteTheta p w)) := by
  let E : ℕ → Set (V → Bool) := fun n ↦ siteBoxExitEvent G (graphBallFinset G w n) w
  have hm : ∀ n : ℕ, NullMeasurableSet (E n) (G.siteMeasure p) := fun n ↦
    (measurableSet_siteBoxExitEvent G (graphBallFinset G w n) w).nullMeasurableSet
  have htend := tendsto_measure_iInter_atTop hm (siteBoxExitEvent_graphBallFinset_anti G w)
    ⟨0, measure_ne_top _ _⟩
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (G.siteMeasure p) (⋂ n, E n))).comp htend
  rwa [iInter_siteBoxExitEvent_graphBallFinset G w] at hreal

/-- Real-parameter probability curve $q \mapsto \mathbb{P}_{\mathrm{proj}_{[0, 1]}(q)}(v
\leftrightarrow \Lambda^c)$ for finite-box boundary connectivity. -/
noncomputable def siteBoxExitProb (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) (v : V)
    (q : ℝ) : ℝ :=
  (G.siteMeasure (Set.projIcc 0 1 zero_le_one q)).real (siteBoxExitEvent G Λ v)

/-- Definitional expansion of `siteBoxExitProb`. -/
theorem siteBoxExitProb_def (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) (v : V) (q : ℝ) :
    siteBoxExitProb G Λ v q =
      (G.siteMeasure (Set.projIcc 0 1 zero_le_one q)).real (siteBoxExitEvent G Λ v) := rfl

/-- Evaluation of `siteBoxExitProb` at a `unitInterval` parameter $p \in [0, 1]$. -/
@[simp]
theorem siteBoxExitProb_coe (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) (v : V)
    (p : unitInterval) :
    siteBoxExitProb G Λ v (p : ℝ) = (G.siteMeasure p).real (siteBoxExitEvent G Λ v) := by
  simp [siteBoxExitProb_def, Set.projIcc_val]

private lemma domRestrict_image_siteBoxExitEvent_eq (G : SimpleGraph V) [G.LocallyFinite]
    (Λ : Finset V) (v : V) :
    (Λ : Set V).domRestrict '' siteBoxExitEvent G Λ v =
      {η : ↥(Λ : Set V) → Bool | siteZeroExtend (Λ : Set V) η ∈ siteBoxExitEvent G Λ v} := by
  ext η
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    exact (mem_siteBoxExitEvent_congr fun z hz ↦
      (siteZeroExtend_of_mem ((Λ : Set V).domRestrict ω) (Finset.mem_coe.mpr hz)).symm).mp hω
  · intro hη
    exact ⟨siteZeroExtend (Λ : Set V) η, hη, domRestrict_siteZeroExtend (Λ : Set V) η⟩

private lemma preimage_domRestrict_image_siteBoxExitEvent (G : SimpleGraph V) [G.LocallyFinite]
    (Λ : Finset V) (v : V) :
    (Λ : Set V).domRestrict ⁻¹' ((Λ : Set V).domRestrict '' siteBoxExitEvent G Λ v) =
      siteBoxExitEvent G Λ v := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_image]
  exact ⟨fun ⟨ω', hω', heq⟩ ↦
    (mem_siteBoxExitEvent_congr fun z hz ↦ congrFun heq ⟨z, Finset.mem_coe.mpr hz⟩).mp hω',
    fun hω ↦ ⟨ω, hω, rfl⟩⟩

private lemma isUpperSet_domRestrict_image_siteBoxExitEvent (G : SimpleGraph V) [G.LocallyFinite]
    (Λ : Finset V) (v : V) :
    IsUpperSet ((Λ : Set V).domRestrict '' siteBoxExitEvent G Λ v) := by
  rw [domRestrict_image_siteBoxExitEvent_eq]
  exact fun _ _ hle hη ↦
    isUpperSet_siteBoxExitEvent G Λ v (siteZeroExtend_mono (Λ : Set V) hle) hη

private lemma siteMeasure_real_siteBoxExitEvent_eq_bernoulliHomMeasure (G : SimpleGraph V)
    [G.LocallyFinite] (Λ : Finset V) (v : V) (q : unitInterval) :
    (G.siteMeasure q).real (siteBoxExitEvent G Λ v) =
      (bernoulliHomMeasure ↥(Λ : Set V) q).real
        ((Λ : Set V).domRestrict '' siteBoxExitEvent G Λ v) := by
  have hmeas_res : Measurable ((Λ : Set V).domRestrict : (V → Bool) → (↥(Λ : Set V) → Bool)) :=
    Measurable.of_eval fun z ↦ measurable_pi_apply z.1
  have hmap : (G.siteMeasure q).map (Λ : Set V).domRestrict =
      bernoulliHomMeasure ↥(Λ : Set V) q := by
    rw [G.siteMeasure_def, bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure,
      bernoulliHomMeasure_def]
  have hE_meas : MeasurableSet ((Λ : Set V).domRestrict '' siteBoxExitEvent G Λ v) :=
    Set.Countable.measurableSet (Set.to_countable _)
  rw [← hmap, map_measureReal_apply hmeas_res hE_meas,
    preimage_domRestrict_image_siteBoxExitEvent]

/-- On $[0, 1]$, `siteBoxExitProb G Λ v` coincides with the diagonal of the multilinear polynomial
extension of `(Λ : Set V).domRestrict '' siteBoxExitEvent G Λ v`. -/
theorem siteBoxExitProb_eq_multilinearExt (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V)
    (v : V) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    siteBoxExitProb G Λ v s =
      multilinearExt ((Λ : Set V).domRestrict '' siteBoxExitEvent G Λ v) (fun _ ↦ s) := by
  let qs : unitInterval := Set.projIcc 0 1 zero_le_one s
  have hqs : (qs : ℝ) = s := by
    change (Set.projIcc 0 1 zero_le_one s : ℝ) = s
    rw [Set.coe_projIcc, min_eq_right hs.2, max_eq_right hs.1]
  rw [siteBoxExitProb_def, siteMeasure_real_siteBoxExitEvent_eq_bernoulliHomMeasure,
    ← multilinearExt_const_coe_eq_bernoulliHomMeasure_real, hqs]

/-- `siteBoxExitProb G Λ v` is continuous on $[0, 1]$. -/
theorem continuousOn_siteBoxExitProb (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) (v : V) :
    ContinuousOn (siteBoxExitProb G Λ v) (Set.Icc 0 1) := by
  let EΛ := (Λ : Set V).domRestrict '' siteBoxExitEvent G Λ v
  have hcont : Continuous (fun s : ℝ ↦ multilinearExt EΛ (fun _ ↦ s)) :=
    ((contDiff_multilinearExt EΛ).comp (contDiff_pi.mpr fun _ ↦ contDiff_id)).continuous
  exact hcont.continuousOn.congr fun _ hs ↦ siteBoxExitProb_eq_multilinearExt G Λ v hs

private lemma preimage_pivotalSet_domRestrict_image_siteBoxExitEvent (G : SimpleGraph V)
    [G.LocallyFinite] (Λ : Finset V) (v : V) (z : ↥(Λ : Set V)) :
    (Λ : Set V).domRestrict ⁻¹'
        pivotalSet ((Λ : Set V).domRestrict '' siteBoxExitEvent G Λ v) z =
      pivotalSet (siteBoxExitEvent G Λ v) z.1 := by
  ext ω
  let EΛ := (Λ : Set V).domRestrict '' siteBoxExitEvent G Λ v
  change setCoord ((Λ : Set V).domRestrict ω) z true ∈ EΛ ∧
      setCoord ((Λ : Set V).domRestrict ω) z false ∉ EΛ ↔
    setCoord ω z.1 true ∈ siteBoxExitEvent G Λ v ∧ setCoord ω z.1 false ∉ siteBoxExitEvent G Λ v
  have hcomm : ∀ b : Bool,
      (Λ : Set V).domRestrict (setCoord ω z.1 b) = setCoord ((Λ : Set V).domRestrict ω) z b := by
    intro b; ext u
    by_cases huz : u = z
    · subst huz; simp
    · simp [Set.domRestrict_apply, setCoord_of_ne _ _ huz,
        setCoord_of_ne _ _ (fun h ↦ huz (Subtype.ext h))]
  have hpre := preimage_domRestrict_image_siteBoxExitEvent G Λ v
  rw [← hcomm true, ← hcomm false]
  exact and_congr
    (by change setCoord ω z.1 true ∈ (Λ : Set V).domRestrict ⁻¹' EΛ ↔ _; rw [hpre])
    (not_congr (by change setCoord ω z.1 false ∈ (Λ : Set V).domRestrict ⁻¹' EΛ ↔ _; rw [hpre]))

/-- Coordinate outside $\Lambda$ is never pivotal for `siteBoxExitEvent G Λ v`. -/
theorem pivotalSet_siteBoxExitEvent_of_notMem {G : SimpleGraph V} [G.LocallyFinite] {Λ : Finset V}
    {v y : V} (hy : y ∉ Λ) : pivotalSet (siteBoxExitEvent G Λ v) y = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ω ⟨h1, h0⟩ ↦ h0 ?_
  refine (mem_siteBoxExitEvent_congr fun z hz ↦ ?_).mp h1
  have hzy : z ≠ y := fun h ↦ hy (h ▸ hz)
  rw [setCoord_of_ne _ _ hzy, setCoord_of_ne _ _ hzy]

/-- Margulis–Russo `HasDerivAt` formula for `siteBoxExitProb G Λ v` at any interior parameter
$p \in (0, 1)$. -/
theorem hasDerivAt_siteBoxExitProb (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) (v : V)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    HasDerivAt (siteBoxExitProb G Λ v)
      (∑ y ∈ Λ, (G.siteMeasure p).real (pivotalSet (siteBoxExitEvent G Λ v) y)) (p : ℝ) := by
  let EΛ := (Λ : Set V).domRestrict '' siteBoxExitEvent G Λ v
  have hd := hasDerivAt_multilinearExt_const_of_isUpperSet
    (isUpperSet_domRestrict_image_siteBoxExitEvent G Λ v) p
  have hmeas_res : Measurable ((Λ : Set V).domRestrict : (V → Bool) → (↥(Λ : Set V) → Bool)) :=
    Measurable.of_eval fun z ↦ measurable_pi_apply z.1
  have hmap : (G.siteMeasure p).map (Λ : Set V).domRestrict =
      bernoulliHomMeasure ↥(Λ : Set V) p := by
    rw [G.siteMeasure_def, bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure,
      bernoulliHomMeasure_def]
  have hsum : (∑ z : ↥(Λ : Set V), (bernoulliHomMeasure ↥(Λ : Set V) p).real (pivotalSet EΛ z)) =
      ∑ y ∈ Λ, (G.siteMeasure p).real (pivotalSet (siteBoxExitEvent G Λ v) y) := by
    have hterm : ∀ z : ↥(Λ : Set V),
        (bernoulliHomMeasure ↥(Λ : Set V) p).real (pivotalSet EΛ z) =
          (G.siteMeasure p).real (pivotalSet (siteBoxExitEvent G Λ v) z.1) := fun z ↦ by
      rw [← hmap, map_measureReal_apply hmeas_res
        (Set.Countable.measurableSet (Set.to_countable _)),
        preimage_pivotalSet_domRestrict_image_siteBoxExitEvent]
    simp_rw [hterm]
    exact Finset.sum_coe_sort Λ fun y ↦
      (G.siteMeasure p).real (pivotalSet (siteBoxExitEvent G Λ v) y)
  rw [hsum] at hd
  have hev : siteBoxExitProb G Λ v =ᶠ[nhds (p : ℝ)] fun s : ℝ ↦ multilinearExt EΛ (fun _ ↦ s) :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds hp0 hp1) fun _ hs ↦
      siteBoxExitProb_eq_multilinearExt G Λ v ⟨hs.1.le, hs.2.le⟩
  exact hd.congr_of_eventuallyEq hev

/-- `siteBoxExitProb G Λ v` is genuinely differentiable at every $p \in (0, 1)$. -/
theorem differentiableAt_siteBoxExitProb (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V)
    (v : V) {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    DifferentiableAt ℝ (siteBoxExitProb G Λ v) (p : ℝ) :=
  (hasDerivAt_siteBoxExitProb G Λ v hp0 hp1).differentiableAt

/-- Margulis–Russo `deriv` formula for `siteBoxExitProb G Λ v` on $(0, 1)$. -/
theorem deriv_siteBoxExitProb (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) (v : V)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    deriv (siteBoxExitProb G Λ v) (p : ℝ) =
      ∑ y ∈ Λ, (G.siteMeasure p).real (pivotalSet (siteBoxExitEvent G Λ v) y) :=
  (hasDerivAt_siteBoxExitProb G Λ v hp0 hp1).deriv

/-- Infinite-series Margulis–Russo `deriv` formula over all $y \in V$ on $(0, 1)$. -/
theorem deriv_siteBoxExitProb_eq_tsum (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V) (v : V)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    deriv (siteBoxExitProb G Λ v) (p : ℝ) =
      ∑' y : V, (G.siteMeasure p).real (pivotalSet (siteBoxExitEvent G Λ v) y) := by
  rw [deriv_siteBoxExitProb G Λ v hp0 hp1, tsum_eq_sum fun y hy ↦ ?_]
  rw [pivotalSet_siteBoxExitEvent_of_notMem hy, measureReal_empty]

/-! ### 2. Disconnected Box Subset, Coordinate Splitting, and Differential Inequality -/

/-- Random subset $\mathcal{H} := \{x \in \Lambda \mid x \nleftrightarrow \Lambda^c\}$ of box
vertices failing to exit $\Lambda$. -/
noncomputable def boxDisconnectedFinset (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V)
    (ω : V → Bool) : Finset V :=
  @Finset.filter V (fun x ↦ ω ∉ siteBoxExitEvent G Λ x) (fun _ ↦ Classical.propDecidable _) Λ

/-- Definitional expansion of `boxDisconnectedFinset`. -/
theorem boxDisconnectedFinset_def (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V)
    (ω : V → Bool) :
    boxDisconnectedFinset G Λ ω =
      @Finset.filter V (fun x ↦ ω ∉ siteBoxExitEvent G Λ x)
        (fun _ ↦ Classical.propDecidable _) Λ := rfl

/-- Membership characterization for `boxDisconnectedFinset`. -/
@[simp, grind =]
theorem mem_boxDisconnectedFinset {G : SimpleGraph V} [G.LocallyFinite] {Λ : Finset V}
    {ω : V → Bool} {x : V} :
    x ∈ boxDisconnectedFinset G Λ ω ↔ x ∈ Λ ∧ ω ∉ siteBoxExitEvent G Λ x := by
  classical simp [boxDisconnectedFinset_def]

/-- `boxDisconnectedFinset G Λ ω` is always a subset of $\Lambda$. -/
theorem boxDisconnectedFinset_subset (G : SimpleGraph V) [G.LocallyFinite] (Λ : Finset V)
    (ω : V → Bool) : boxDisconnectedFinset G Λ ω ⊆ Λ :=
  fun _ hx ↦ (mem_boxDisconnectedFinset.mp hx).1

/-- For $x \in \Lambda$, $x \in \mathrm{boxDisconnectedFinset}\ G\ \Lambda\ \omega$ iff
$\omega \notin \mathrm{siteBoxExitEvent}\ G\ \Lambda\ x$. -/
theorem mem_boxDisconnectedFinset_iff_notMem_siteBoxExitEvent {G : SimpleGraph V}
    [G.LocallyFinite] {Λ : Finset V} {x : V} (hx : x ∈ Λ) {ω : V → Bool} :
    x ∈ boxDisconnectedFinset G Λ ω ↔ ω ∉ siteBoxExitEvent G Λ x := by
  rw [mem_boxDisconnectedFinset, and_iff_right hx]

/-- Exact coordinate-splitting characterization of `boxDisconnectedFinset G Λ ω = S`:
$S \subseteq \Lambda$, every vertex $x \in \Lambda \setminus S$ reaches
`finiteInternalBoundary G Λ` via an open path inside $\Lambda \setminus S$, and every internal
boundary vertex $y \in \mathrm{finiteInternalBoundary}\ G\ S$ is closed in $\omega$. -/
theorem boxDisconnectedFinset_eq_iff (G : SimpleGraph V) [G.LocallyFinite] (Λ S : Finset V)
    (ω : V → Bool) :
    boxDisconnectedFinset G Λ ω = S ↔
      S ⊆ Λ ∧
      (∀ x ∈ Λ, x ∉ S →
        ω ∈ siteSubgraphReachSetEvent G ((Λ : Set V) \ (S : Set V)) x
          (finiteInternalBoundary G Λ : Set V)) ∧
      (∀ y ∈ finiteInternalBoundary G S, ω y = false) := by
  classical
  constructor
  · rintro rfl
    refine ⟨boxDisconnectedFinset_subset G Λ ω, fun x hxΛ hxNot ↦ ?_, fun y hyB ↦ ?_⟩
    · have hxExit : ω ∈ siteBoxExitEvent G Λ x :=
        not_not.mp fun hnot ↦ hxNot (mem_boxDisconnectedFinset.mpr ⟨hxΛ, hnot⟩)
      obtain ⟨u, huB, w, hw⟩ := mem_siteBoxExitEvent.mp hxExit
      refine ⟨u, Finset.mem_coe.mpr huB, w, fun z hz ↦ ⟨⟨(hw z hz).1, fun hzD ↦ ?_⟩, (hw z hz).2⟩⟩
      have hzNot := (mem_boxDisconnectedFinset.mp (Finset.mem_coe.mp hzD)).2
      exact hzNot (mem_siteBoxExitEvent.mpr
        ⟨u, huB, w.dropUntil z hz, fun a ha ↦ hw a (w.support_dropUntil_subset_support hz ha)⟩)
    · obtain ⟨hyD, z, hadj, hzNotD⟩ := mem_finiteInternalBoundary.mp hyB
      obtain ⟨hyΛ, hyNotExit⟩ := mem_boxDisconnectedFinset.mp hyD
      cases hωy : ω y
      · rfl
      · exfalso
        by_cases hzΛ : z ∈ Λ
        · have hzExit : ω ∈ siteBoxExitEvent G Λ z :=
            not_not.mp fun hnot ↦ hzNotD (mem_boxDisconnectedFinset.mpr ⟨hzΛ, hnot⟩)
          obtain ⟨u, huB, w, hw⟩ := mem_siteBoxExitEvent.mp hzExit
          refine hyNotExit (mem_siteBoxExitEvent.mpr ⟨u, huB, Walk.cons hadj w, fun a ha ↦ ?_⟩)
          rcases List.mem_cons.mp (Walk.support_cons hadj w ▸ ha) with rfl | ha'
          · exact ⟨Finset.mem_coe.mpr hyΛ, hωy⟩
          · exact hw a ha'
        · exact hyNotExit (mem_siteBoxExitEvent.mpr
            ⟨y, mem_finiteInternalBoundary.mpr ⟨hyΛ, z, hadj, hzΛ⟩, Walk.nil, fun a ha ↦ by
              rw [Walk.support_nil, List.mem_singleton] at ha
              subst ha; exact ⟨Finset.mem_coe.mpr hyΛ, hωy⟩⟩)
  · rintro ⟨hSΛ, hOut, hBdry⟩
    ext x
    rw [mem_boxDisconnectedFinset]
    constructor
    · rintro ⟨hxΛ, hxNotExit⟩
      by_contra hxNotS
      exact hxNotExit (siteSubgraphReachSetEvent_mono G Set.sdiff_subset Set.Subset.rfl x
        (hOut x hxΛ hxNotS))
    · intro hxS
      have hxΛ : x ∈ Λ := hSΛ hxS
      refine ⟨hxΛ, fun hxExit ↦ ?_⟩
      obtain ⟨z, hzΛ, w, hw⟩ := (mem_siteBoxExitEvent_iff_exists_walk_compl hxΛ).mp hxExit
      have hzNotS : z ∉ (S : Set V) := fun hzS ↦ hzΛ (Finset.mem_coe.mpr (hSΛ hzS))
      obtain ⟨a, b, hab, p₁, p₂, haS, hbS, _, hw_eq⟩ :=
        exists_first_exit_walk w (Finset.mem_coe.mpr hxS) hzNotS
      have haBdry : a ∈ finiteInternalBoundary G S :=
        mem_finiteInternalBoundary.mpr ⟨Finset.mem_coe.mp haS, b, hab, by simpa using hbS⟩
      have ha_supp : a ∈ w.support := by
        rw [hw_eq, Walk.support_append]
        exact List.mem_append_left _ p₁.end_mem_support
      have ha_true : ω a = true := hw a ha_supp (hSΛ (Finset.mem_coe.mp haS))
      have ha_false : ω a = false := hBdry a haBdry
      exact Bool.false_ne_true (ha_false.symm.trans ha_true)

private lemma measurableSet_comap_compl_vertexInterior_boxDisconnectedFinset (G : SimpleGraph V)
    [G.LocallyFinite] (Λ S : Finset V) :
    MeasurableSet[MeasurableSpace.comap (vertexInterior G (S : Set V))ᶜ.domRestrict
        MeasurableSpace.pi]
      {ω : V → Bool | boxDisconnectedFinset G Λ ω = S} := by
  let U : Set V := (Λ : Set V) \ vertexInterior G (S : Set V)
  have hUW : U ⊆ (vertexInterior G (S : Set V))ᶜ := fun _ hz ↦ hz.2
  have hU_fin : U.Finite := Λ.finite_toSet.subset Set.sdiff_subset
  refine measurableSet_comap_of_finite_support hUW hU_fin fun ω₁ ω₂ hagree ↦ ?_
  simp only [Set.mem_ofPred_eq, boxDisconnectedFinset_eq_iff]
  by_cases hSΛ : S ⊆ Λ
  · simp only [hSΛ, true_and]
    refine and_congr ?_ ?_
    · refine forall₂_congr fun x _ ↦ imp_congr_right fun _ ↦
        mem_siteSubgraphReachSetEvent_congr fun z hz ↦
          hagree z ⟨hz.1, fun hzInt ↦ hz.2 (vertexInterior_subset G (S : Set V) hzInt)⟩
    · refine forall₂_congr fun y hyB ↦ ?_
      have hy_diff := mem_sdiff_vertexInterior_iff_mem_finiteInternalBoundary.mpr hyB
      rw [hagree y ⟨Finset.mem_coe.mpr (hSΛ (Finset.mem_coe.mp hy_diff.1)), hy_diff.2⟩]
  · simp [hSΛ]

/-- `{ω | boxDisconnectedFinset G Λ ω = S}` is measurable in the product $\sigma$-algebra on
`V → Bool`. -/
theorem measurableSet_boxDisconnectedFinset (G : SimpleGraph V) [G.LocallyFinite]
    (Λ S : Finset V) : MeasurableSet {ω : V → Bool | boxDisconnectedFinset G Λ ω = S} :=
  (Measurable.of_eval fun z : ↥(vertexInterior G (S : Set V))ᶜ ↦ measurable_pi_apply z.1).comap_le _
    (measurableSet_comap_compl_vertexInterior_boxDisconnectedFinset G Λ S)

private lemma measurableSet_comap_vertexInterior_siteSubgraphReachSetEvent (G : SimpleGraph V)
    (S : Finset V) (v : V) (B : Set V) :
    MeasurableSet[MeasurableSpace.comap (vertexInterior G (S : Set V)).domRestrict
        MeasurableSpace.pi]
      (siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) v B) :=
  measurableSet_comap_of_finite_support Set.Subset.rfl
    (S.finite_toSet.subset (vertexInterior_subset G (S : Set V)))
    fun _ _ h ↦ mem_siteSubgraphReachSetEvent_congr h

/-- Interior connectivity event
`siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) v (G.neighborSet y)` and
`{ω | boxDisconnectedFinset G Λ ω = S}` depend on disjoint vertex sets and are therefore
independent under `G.siteMeasure p`. -/
theorem indepSet_siteSubgraphReachSetEvent_boxDisconnectedFinset (G : SimpleGraph V)
    [G.LocallyFinite] (p : unitInterval) (Λ S : Finset V) (v y : V) :
    IndepSet
      (siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) v (G.neighborSet y))
      {ω : V → Bool | boxDisconnectedFinset G Λ ω = S}
      (G.siteMeasure p) := by
  rw [G.siteMeasure_def, bernoulliHomMeasure_def]
  exact (indep_comap_domRestrict_bernoulliProdMeasure (fun _ : V ↦ p)
    (disjoint_compl_right :
      Disjoint (vertexInterior G (S : Set V)) (vertexInterior G (S : Set V))ᶜ))
    |>.indepSet_of_measurableSet
      (measurableSet_comap_vertexInterior_siteSubgraphReachSetEvent G S v (G.neighborSet y))
      (measurableSet_comap_compl_vertexInterior_boxDisconnectedFinset G Λ S)

private lemma setCoord_true_mem_siteBoxExitEvent_of_mem_finiteInternalBoundary {G : SimpleGraph V}
    [G.LocallyFinite] {Λ S : Finset V} {ω : V → Bool} {y : V} (hSΛ : S ⊆ Λ)
    (hOut : ∀ x ∈ Λ, x ∉ S →
      ω ∈ siteSubgraphReachSetEvent G ((Λ : Set V) \ (S : Set V)) x
        (finiteInternalBoundary G Λ : Set V))
    (hy : y ∈ finiteInternalBoundary G S) :
    setCoord ω y true ∈ siteBoxExitEvent G Λ y := by
  obtain ⟨hyS, x, hadj, hxNotS⟩ := mem_finiteInternalBoundary.mp hy
  have hyΛ : y ∈ Λ := hSΛ hyS
  by_cases hxΛ : x ∈ Λ
  · obtain ⟨t, htB, w₂, hw₂⟩ := hOut x hxΛ hxNotS
    refine mem_siteBoxExitEvent.mpr ⟨t, Finset.mem_coe.mp htB, Walk.cons hadj w₂, fun u hu ↦ ?_⟩
    rcases List.mem_cons.mp (Walk.support_cons hadj w₂ ▸ hu) with hu_eq | hu'
    · rw [hu_eq]; exact ⟨Finset.mem_coe.mpr hyΛ, setCoord_same ω y true⟩
    · exact ⟨(hw₂ u hu').1.1,
        Bool.eq_true_of_true_le ((hw₂ u hu').2 ▸ le_setCoord_true ω y u)⟩
  · refine mem_siteBoxExitEvent.mpr
      ⟨y, mem_finiteInternalBoundary.mpr ⟨hyΛ, x, hadj, hxΛ⟩, Walk.nil, fun u hu ↦ ?_⟩
    rw [Walk.support_nil, List.mem_singleton] at hu
    rw [hu]; exact ⟨Finset.mem_coe.mpr hyΛ, setCoord_same ω y true⟩

private lemma pivotalSet_inter_boxDisconnectedFinset_eq_of_mem_vertexInterior {G : SimpleGraph V}
    [G.LocallyFinite] {Λ S : Finset V} {v y : V} (hSΛ : S ⊆ Λ)
    (hv : v ∈ vertexInterior G (S : Set V)) (hy : y ∈ finiteInternalBoundary G S) :
    pivotalSet (siteBoxExitEvent G Λ v) y ∩ {ω | boxDisconnectedFinset G Λ ω = S} =
      siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) v (G.neighborSet y) ∩
        {ω | boxDisconnectedFinset G Λ ω = S} := by
  ext ω
  simp only [Set.mem_inter_iff, mem_pivotalSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hopen, _⟩, hH⟩
    refine ⟨?_, hH⟩
    obtain ⟨_, _, hBdry⟩ := (boxDisconnectedFinset_eq_iff G Λ S ω).mp hH
    have hvΛ : v ∈ Λ := hSΛ (Finset.mem_coe.mp (vertexInterior_subset G (S : Set V) hv))
    obtain ⟨u, huΛ, w, hw⟩ := (mem_siteBoxExitEvent_iff_exists_walk_compl hvΛ).mp hopen
    have huNotInt : u ∉ vertexInterior G (S : Set V) := fun huInt ↦
      huΛ (Finset.mem_coe.mpr (hSΛ (Finset.mem_coe.mp (vertexInterior_subset G (S : Set V) huInt))))
    obtain ⟨z, y', hzy', w₁, w₂, hzInt, hy'NotInt, hw₁, hw_eq⟩ :=
      exists_first_exit_walk w hv huNotInt
    have hy'S : y' ∈ (S : Set V) := (mem_vertexInterior.mp hzInt).2 y' hzy'
    have hy'Bdry : y' ∈ finiteInternalBoundary G S :=
      mem_sdiff_vertexInterior_iff_mem_finiteInternalBoundary.mp ⟨hy'S, hy'NotInt⟩
    have hy'_supp : y' ∈ w.support := by
      rw [hw_eq, Walk.support_append, Walk.support_cons, List.tail_cons]
      exact List.mem_append_right _ w₂.start_mem_support
    have hy'_true : setCoord ω y true y' = true :=
      hw y' hy'_supp (hSΛ (Finset.mem_coe.mp hy'S))
    have hy'_eq : y' = y := by
      by_contra hne
      rw [setCoord_of_ne ω true hne, hBdry y' hy'Bdry] at hy'_true
      exact Bool.false_ne_true hy'_true
    refine ⟨z, hy'_eq ▸ hzy'.symm, w₁, fun a ha ↦ ⟨hw₁ a ha, ?_⟩⟩
    have ha_ne_y : a ≠ y := fun heq ↦ hy'NotInt ((heq.trans hy'_eq.symm) ▸ hw₁ a ha)
    have ha_supp : a ∈ w.support := by
      rw [hw_eq, Walk.support_append]
      exact List.mem_append_left _ ha
    have ha_true := hw a ha_supp
      (hSΛ (Finset.mem_coe.mp (vertexInterior_subset G (S : Set V) (hw₁ a ha))))
    rwa [setCoord_of_ne ω true ha_ne_y] at ha_true
  · rintro ⟨⟨z, hzy, w₁, hw₁⟩, hH⟩
    refine ⟨⟨?_, ?_⟩, hH⟩
    · obtain ⟨_, hOut, _⟩ := (boxDisconnectedFinset_eq_iff G Λ S ω).mp hH
      obtain ⟨t, htB, w₂, hw₂⟩ := mem_siteBoxExitEvent.mp
        (setCoord_true_mem_siteBoxExitEvent_of_mem_finiteInternalBoundary hSΛ hOut hy)
      refine mem_siteBoxExitEvent.mpr
        ⟨t, htB, (w₁.concat hzy.symm).append w₂, fun a ha ↦ ?_⟩
      rw [Walk.support_append] at ha
      rcases List.mem_append.mp ha with ha₁ | ha₂
      · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ha₁
        rcases ha₁ with ha_w₁ | ha_eq
        · exact ⟨Finset.mem_coe.mpr
            (hSΛ (Finset.mem_coe.mp (vertexInterior_subset G (S : Set V) (hw₁ a ha_w₁).1))),
            Bool.eq_true_of_true_le ((hw₁ a ha_w₁).2 ▸ le_setCoord_true ω y a)⟩
        · rw [ha_eq]
          exact ⟨Finset.mem_coe.mpr (hSΛ (finiteInternalBoundary_subset G S hy)),
            setCoord_same ω y true⟩
      · exact hw₂ a (List.tail_subset _ ha₂)
    · obtain ⟨_, _, hBdry⟩ := (boxDisconnectedFinset_eq_iff G Λ S ω).mp hH
      have hy_false : ω y = false := hBdry y hy
      rw [show setCoord ω y false = ω by rw [← hy_false, setCoord_self]]
      have hvS : v ∈ S := Finset.mem_coe.mp (vertexInterior_subset G (S : Set V) hv)
      exact (mem_boxDisconnectedFinset.mp (hH.symm ▸ hvS)).2

/-- Interior pivotality factorization: for $S \subseteq \Lambda$, $v \in S^\circ$, and
$y \in S \setminus S^\circ$,
$\mathbb{P}_p(\mathrm{Piv}_y(v \leftrightarrow \Lambda^c) \cap \{\mathcal{H} = S\}) =
\mathbb{P}_p(v \xleftrightarrow{S^\circ} \partial_V y)\,\mathbb{P}_p(\mathcal{H} = S)$. -/
theorem siteMeasure_real_pivotalSet_inter_boxDisconnectedFinset_of_mem_vertexInterior
    {G : SimpleGraph V} [G.LocallyFinite] (p : unitInterval) {Λ S : Finset V} {v y : V}
    (hS : S ⊆ Λ) (hv : v ∈ vertexInterior G (S : Set V)) (hy : y ∈ finiteInternalBoundary G S) :
    (G.siteMeasure p).real
        (pivotalSet (siteBoxExitEvent G Λ v) y ∩ {ω | boxDisconnectedFinset G Λ ω = S}) =
      (G.siteMeasure p).real
          (siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) v (G.neighborSet y)) *
        (G.siteMeasure p).real {ω | boxDisconnectedFinset G Λ ω = S} := by
  rw [pivotalSet_inter_boxDisconnectedFinset_eq_of_mem_vertexInterior hS hv hy, measureReal_def,
    (indepSet_siteSubgraphReachSetEvent_boxDisconnectedFinset G p Λ S v y).measure_inter_eq_mul,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

/-- Boundary pivotality factorization: for $S \subseteq \Lambda$, $v \in S \setminus S^\circ$, and
any vertex $y \in V$,
$\mathbb{P}_p(\mathrm{Piv}_y(v \leftrightarrow \Lambda^c) \cap \{\mathcal{H} = S\}) =
\mathbf{1}_{\{v\}}(y)\,\mathbb{P}_p(\mathcal{H} = S)$. -/
theorem siteMeasure_real_pivotalSet_inter_boxDisconnectedFinset_of_notMem_vertexInterior
    {G : SimpleGraph V} [G.LocallyFinite] (p : unitInterval) {Λ S : Finset V} {v : V}
    (hS : S ⊆ Λ) (hv : v ∈ (S : Set V) \ vertexInterior G (S : Set V)) (y : V) :
    (G.siteMeasure p).real
        (pivotalSet (siteBoxExitEvent G Λ v) y ∩ {ω | boxDisconnectedFinset G Λ ω = S}) =
      ({v} : Set V).indicator 1 y *
        (G.siteMeasure p).real {ω | boxDisconnectedFinset G Λ ω = S} := by
  have hvBdry : v ∈ finiteInternalBoundary G S :=
    mem_sdiff_vertexInterior_iff_mem_finiteInternalBoundary.mp hv
  by_cases hyv : y = v
  · subst hyv
    rw [Set.indicator_of_mem (Set.mem_singleton y) 1, Pi.one_apply, one_mul]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, mem_pivotalSet, Set.mem_ofPred_eq, and_iff_right_iff_imp]
    intro hH
    obtain ⟨_, hOut, _⟩ := (boxDisconnectedFinset_eq_iff G Λ S ω).mp hH
    refine ⟨setCoord_true_mem_siteBoxExitEvent_of_mem_finiteInternalBoundary hS hOut hvBdry,
      fun h0 ↦ ?_⟩
    have hv_true := eval_true_of_mem_siteBoxExitEvent h0
    rw [setCoord_same] at hv_true
    exact Bool.false_ne_true hv_true
  · rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hyv) 1, zero_mul]
    have hemp : pivotalSet (siteBoxExitEvent G Λ v) y ∩ {ω | boxDisconnectedFinset G Λ ω = S} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω ⟨⟨hopen, _⟩, hH⟩ ↦ by
        obtain ⟨_, _, hBdry⟩ := (boxDisconnectedFinset_eq_iff G Λ S ω).mp hH
        have hv_true := eval_true_of_mem_siteBoxExitEvent hopen
        rw [setCoord_of_ne ω true (Ne.symm hyv), hBdry v hvBdry] at hv_true
        exact Bool.false_ne_true hv_true
    rw [hemp, measureReal_empty]

/-- The image of `sitePhi G p · v` over finite vertex sets containing $v$ is nonempty. -/
theorem nonempty_image_sitePhi (G : SimpleGraph V) [G.LocallyFinite] (p : unitInterval) (v : V) :
    ((fun S : Finset V ↦ sitePhi G p S v) '' {S : Finset V | v ∈ S}).Nonempty :=
  ⟨sitePhi G p {v} v, {v}, Finset.mem_singleton_self v, rfl⟩

/-- The image of `sitePhi G p · v` over finite sets containing $v$ is bounded below by $0$. -/
theorem bddBelow_image_sitePhi (G : SimpleGraph V) [G.LocallyFinite] (p : unitInterval) (v : V) :
    BddBelow ((fun S : Finset V ↦ sitePhi G p S v) '' {S : Finset V | v ∈ S}) :=
  ⟨0, by rintro _ ⟨S, _, rfl⟩; exact sitePhi_nonneg G p S v⟩

/-- The infimum $\inf_{S : v \in S, |S| < \infty} \varphi_p^v(S)$ is nonnegative. -/
theorem sInf_image_sitePhi_nonneg (G : SimpleGraph V) [G.LocallyFinite] (p : unitInterval)
    (v : V) :
    0 ≤ sInf ((fun S : Finset V ↦ sitePhi G p S v) '' {S : Finset V | v ∈ S}) :=
  le_csInf (nonempty_image_sitePhi G p v)
    (by rintro _ ⟨S, _, rfl⟩; exact sitePhi_nonneg G p S v)

/-- For every finite set $S$ containing $v$,
$\inf_{T : v \in T} \varphi_p^v(T) \le \varphi_p^v(S)$. -/
theorem sInf_image_sitePhi_le (G : SimpleGraph V) [G.LocallyFinite] (p : unitInterval)
    {S : Finset V} {v : V} (hv : v ∈ S) :
    sInf ((fun S : Finset V ↦ sitePhi G p S v) '' {S : Finset V | v ∈ S}) ≤ sitePhi G p S v :=
  csInf_le (bddBelow_image_sitePhi G p v) ⟨S, hv, rfl⟩

private lemma pivotalSet_inter_eval_false_eq_inter_compl {ι : Type*} (E : Set (ι → Bool)) (y : ι) :
    pivotalSet E y ∩ {ω | ω y = false} = pivotalSet E y ∩ Eᶜ := by
  ext ω
  simp only [Set.mem_inter_iff, mem_pivotalSet, Set.mem_ofPred_eq, Set.mem_compl_iff]
  refine ⟨fun ⟨⟨h1, h0⟩, hy⟩ ↦ ⟨⟨h1, h0⟩, ?_⟩, fun ⟨⟨h1, h0⟩, hnot⟩ ↦ ⟨⟨h1, h0⟩, ?_⟩⟩
  · rwa [show ω = setCoord ω y false by rw [← hy, setCoord_self]]
  · cases hy : ω y
    · rfl
    · exact False.elim (hnot (by rwa [show ω = setCoord ω y true by rw [← hy, setCoord_self]]))

private lemma siteMeasure_real_pivotalSet_mul_one_sub (G : SimpleGraph V) (p : unitInterval)
    {E : Set (V → Bool)} (hE : MeasurableSet E) (y : V) :
    (1 - (p : ℝ)) * (G.siteMeasure p).real (pivotalSet E y) =
      (G.siteMeasure p).real (pivotalSet E y ∩ Eᶜ) := by
  have hm_false :
      MeasurableSet[MeasurableSpace.comap ({y} : Set V).domRestrict MeasurableSpace.pi]
        {ω : V → Bool | ω y = false} :=
    ⟨(fun η : ({y} : Set V) → Bool ↦ η ⟨y, rfl⟩) ⁻¹' {false},
      (measurableSet_singleton false).preimage (measurable_pi_apply _), rfl⟩
  have hind : IndepSet (pivotalSet E y) {ω | ω y = false} (G.siteMeasure p) := by
    rw [G.siteMeasure_def, bernoulliHomMeasure_def]
    exact (indep_comap_domRestrict_bernoulliProdMeasure (fun _ : V ↦ p)
      (disjoint_compl_left : Disjoint ({y}ᶜ : Set V) {y})).indepSet_of_measurableSet
        (measurableSet_comap_compl_pivotalSet hE y) hm_false
  rw [← pivotalSet_inter_eval_false_eq_inter_compl, measureReal_def (s := _ ∩ _),
    hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    G.siteMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_false, mul_comm]

/-- **Margulis–Russo differential inequality for finite-box exit probability**: on any locally
finite connected graph $G$, for every $p \in (0, 1)$, finite $\Lambda \subseteq V$, and
$v \in \Lambda$,
$\frac{1}{1 - p} \bigl(\inf_{S : v \in S, |S| < \infty} \varphi_p^v(S)\bigr)
(1 - \mathbb{P}_p(v \leftrightarrow \Lambda^c)) \le
\frac{d}{dp}\mathbb{P}_p(v \leftrightarrow \Lambda^c)$. -/
theorem deriv_siteBoxExitProb_ge {G : SimpleGraph V} [G.LocallyFinite] {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {Λ : Finset V} {v : V} (hv : v ∈ Λ) :
    1 / (1 - (p : ℝ)) *
        sInf ((fun S : Finset V ↦ sitePhi G p S v) '' {S : Finset V | v ∈ S}) *
        (1 - (G.siteMeasure p).real (siteBoxExitEvent G Λ v)) ≤
      deriv (siteBoxExitProb G Λ v) (p : ℝ) := by
  classical
  let E : Set (V → Bool) := siteBoxExitEvent G Λ v
  have hE_meas : MeasurableSet E := measurableSet_siteBoxExitEvent G Λ v
  have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  rw [deriv_siteBoxExitProb G Λ v hp0 hp1]
  have hpiv_eq : ∑ y ∈ Λ, (G.siteMeasure p).real (pivotalSet E y) =
      1 / (1 - (p : ℝ)) * ∑ y ∈ Λ, (G.siteMeasure p).real (pivotalSet E y ∩ Eᶜ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← siteMeasure_real_pivotalSet_mul_one_sub G p hE_meas y]; field_simp [h1p_pos.ne']
  change 1 / (1 - (p : ℝ)) *
      sInf ((fun S : Finset V ↦ sitePhi G p S v) '' {S : Finset V | v ∈ S}) *
      (1 - (G.siteMeasure p).real E) ≤
    ∑ y ∈ Λ, (G.siteMeasure p).real (pivotalSet E y)
  rw [hpiv_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr h1p_pos.le)
  let candidates : Finset (Finset V) := Λ.powerset.filter fun S ↦ v ∈ S
  have hpart_compl : Eᶜ = ⋃ S ∈ candidates, {ω | boxDisconnectedFinset G Λ ω = S} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, candidates, Finset.mem_filter,
      Finset.mem_powerset]
    exact ⟨fun hnot ↦ ⟨boxDisconnectedFinset G Λ ω,
        ⟨boxDisconnectedFinset_subset G Λ ω,
          (mem_boxDisconnectedFinset_iff_notMem_siteBoxExitEvent hv).mpr hnot⟩, rfl⟩,
      fun ⟨_, ⟨_, hvS⟩, hEq⟩ ↦
        (mem_boxDisconnectedFinset_iff_notMem_siteBoxExitEvent hv).mp (hEq.symm ▸ hvS)⟩
  have hdisj_S : Set.PairwiseDisjoint (candidates : Set (Finset V))
      (fun S ↦ {ω : V → Bool | boxDisconnectedFinset G Λ ω = S}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have h1_sub : 1 - (G.siteMeasure p).real E =
      ∑ S ∈ candidates, (G.siteMeasure p).real {ω | boxDisconnectedFinset G Λ ω = S} := by
    rw [← probReal_compl_eq_one_sub hE_meas, hpart_compl,
      measureReal_biUnion_finset hdisj_S fun S _ ↦ measurableSet_boxDisconnectedFinset G Λ S]
  have hpiv_part : ∀ y : V,
      (G.siteMeasure p).real (pivotalSet E y ∩ Eᶜ) =
        ∑ S ∈ candidates,
          (G.siteMeasure p).real (pivotalSet E y ∩ {ω | boxDisconnectedFinset G Λ ω = S}) := by
    intro y
    have hsplit : pivotalSet E y ∩ Eᶜ =
        ⋃ S ∈ candidates, (pivotalSet E y ∩ {ω | boxDisconnectedFinset G Λ ω = S}) := by
      rw [hpart_compl, Set.inter_iUnion₂]
    rw [hsplit]
    exact measureReal_biUnion_finset
      (fun _ h₁ _ h₂ hne ↦ (hdisj_S h₁ h₂ hne).mono Set.inter_subset_right Set.inter_subset_right)
      fun S _ ↦ (measurableSet_pivotalSet hE_meas y).inter
        (measurableSet_boxDisconnectedFinset G Λ S)
  simp_rw [hpiv_part]
  rw [Finset.sum_comm, h1_sub, Finset.mul_sum]
  refine Finset.sum_le_sum fun S hScand ↦ ?_
  obtain ⟨hSΛ, hvS⟩ := Finset.mem_filter.mp hScand
  rw [Finset.mem_powerset] at hSΛ
  have hsub_bd : finiteInternalBoundary G S ⊆ Λ := (finiteInternalBoundary_subset G S).trans hSΛ
  have hbd_le : ∑ y ∈ finiteInternalBoundary G S,
        (G.siteMeasure p).real (pivotalSet E y ∩ {ω | boxDisconnectedFinset G Λ ω = S}) ≤
      ∑ y ∈ Λ,
        (G.siteMeasure p).real (pivotalSet E y ∩ {ω | boxDisconnectedFinset G Λ ω = S}) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_bd fun _ _ _ ↦ measureReal_nonneg
  have hbd_eq : ∑ y ∈ finiteInternalBoundary G S,
        (G.siteMeasure p).real (pivotalSet E y ∩ {ω | boxDisconnectedFinset G Λ ω = S}) =
      sitePhi G p S v * (G.siteMeasure p).real {ω | boxDisconnectedFinset G Λ ω = S} := by
    by_cases hvInt : v ∈ vertexInterior G (S : Set V)
    · rw [sitePhi_of_mem_vertexInterior p hvInt, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y hy ↦
        siteMeasure_real_pivotalSet_inter_boxDisconnectedFinset_of_mem_vertexInterior p hSΛ hvInt hy
    · have hv_diff : v ∈ (S : Set V) \ vertexInterior G (S : Set V) := ⟨hvS, hvInt⟩
      have hvBdry : v ∈ finiteInternalBoundary G S :=
        mem_sdiff_vertexInterior_iff_mem_finiteInternalBoundary.mp hv_diff
      rw [sitePhi_of_notMem_vertexInterior p hvInt, one_mul]
      have hterm : ∀ y ∈ finiteInternalBoundary G S,
          (G.siteMeasure p).real (pivotalSet E y ∩ {ω | boxDisconnectedFinset G Λ ω = S}) =
            ({v} : Set V).indicator 1 y *
              (G.siteMeasure p).real {ω | boxDisconnectedFinset G Λ ω = S} := fun y _ ↦
        siteMeasure_real_pivotalSet_inter_boxDisconnectedFinset_of_notMem_vertexInterior
          p hSΛ hv_diff y
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul,
        Finset.sum_eq_single v
          (fun y _ hyv ↦ Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hyv) 1)
          (fun hnot ↦ absurd hvBdry hnot),
        Set.indicator_of_mem (Set.mem_singleton v) 1, Pi.one_apply, one_mul]
  exact (mul_le_mul_of_nonneg_right (sInf_image_sitePhi_le G p hvS) measureReal_nonneg).trans
    (hbd_eq.symm.le.trans hbd_le)

/-! ### 3. Disjoint-Occurrence Exit Bounds and Infinite-Cluster Recursive Inequality -/

private lemma siteMeasure_siteSubgraphReachSetEvent_inter_finset_le_tsum {G : SimpleGraph V}
    (p : unitInterval) {A B S : Set V} (F : Finset V) {u : V}
    (hu : u ∈ vertexInterior G S) (hBS : Disjoint B S) :
    G.siteMeasure p (siteSubgraphReachSetEvent G (A ∩ (F : Set V)) u B) ≤
      ∑' y : ↥(setInternalBoundary G S),
        G.siteMeasure p (siteSubgraphReachSetEvent G (vertexInterior G S) u (G.neighborSet y.1)) *
          G.siteMeasure p (siteSubgraphReachSetEvent G A y.1 B) := by
  classical
  let UF : Set V := (F : Set V)
  let BF : Finset V := F.filter (· ∈ setInternalBoundary G S)
  have hmeas_res : Measurable (UF.domRestrict : (V → Bool) → (↥UF → Bool)) :=
    Measurable.of_eval fun z ↦ measurable_pi_apply z.1
  have hmap : (G.siteMeasure p).map UF.domRestrict = bernoulliHomMeasure ↥UF p := by
    rw [G.siteMeasure_def, bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure,
      bernoulliHomMeasure_def]
  let EF : Set (↥UF → Bool) :=
    {η | siteZeroExtend UF η ∈ siteSubgraphReachSetEvent G (A ∩ UF) u B}
  let LF : V → Set (↥UF → Bool) := fun y ↦
    {η | siteZeroExtend UF η ∈
      siteSubgraphReachSetEvent G (vertexInterior G S ∩ UF) u (G.neighborSet y)}
  let RF : V → Set (↥UF → Bool) := fun y ↦
    {η | siteZeroExtend UF η ∈ siteSubgraphReachSetEvent G (A ∩ UF) y B}
  have hLF_up : ∀ y, IsUpperSet (LF y) := fun y _ _ hle hη ↦
    isUpperSet_siteSubgraphReachSetEvent G _ u _ (siteZeroExtend_mono UF hle) hη
  have hRF_up : ∀ y, IsUpperSet (RF y) := fun y _ _ hle hη ↦
    isUpperSet_siteSubgraphReachSetEvent G _ y _ (siteZeroExtend_mono UF hle) hη
  have hEF_pre : siteSubgraphReachSetEvent G (A ∩ UF) u B = UF.domRestrict ⁻¹' EF := by
    ext ω
    exact mem_siteSubgraphReachSetEvent_congr fun z hz ↦
      (siteZeroExtend_of_mem (UF.domRestrict ω) hz.2).symm
  have hLF_sub : ∀ y, UF.domRestrict ⁻¹' LF y ⊆
      siteSubgraphReachSetEvent G (vertexInterior G S) u (G.neighborSet y) := fun y _ hω ↦
    siteSubgraphReachSetEvent_mono G Set.inter_subset_left Set.Subset.rfl u
      (isUpperSet_siteSubgraphReachSetEvent G (vertexInterior G S ∩ UF) u (G.neighborSet y)
        (siteZeroExtend_domRestrict_le UF _) hω)
  have hRF_sub : ∀ y, UF.domRestrict ⁻¹' RF y ⊆ siteSubgraphReachSetEvent G A y B := fun y _ hω ↦
    siteSubgraphReachSetEvent_mono G Set.inter_subset_left Set.Subset.rfl y
      (isUpperSet_siteSubgraphReachSetEvent G (A ∩ UF) y B (siteZeroExtend_domRestrict_le UF _) hω)
  have hcover : EF ⊆ ⋃ y ∈ BF, disjointOccur (LF y) (RF y) := by
    intro η ⟨x, hxB, hconn⟩
    obtain ⟨w, hw_path, hw⟩ := mem_siteSubgraphConnEvent_iff_exists_isPath.mp hconn
    have hxNotInt : x ∉ vertexInterior G S := fun hxInt ↦
      Set.disjoint_left.mp hBS hxB (vertexInterior_subset G S hxInt)
    obtain ⟨z, y, hzy, w₁, w₂, hzInt, hyNotInt, hw₁, hw_eq⟩ :=
      exists_first_exit_walk w hu hxNotInt
    have hyS : y ∈ S := (mem_vertexInterior.mp hzInt).2 y hzy
    have hyBdry : y ∈ setInternalBoundary G S := by
      rw [setInternalBoundary_eq_sdiff_vertexInterior]; exact ⟨hyS, hyNotInt⟩
    have hsupp_eq : w.support = w₁.support ++ w₂.support := by
      rw [hw_eq, Walk.support_append, Walk.support_cons, List.tail_cons]
    have hy_w : y ∈ w.support := hsupp_eq ▸ List.mem_append_right _ w₂.start_mem_support
    have hyBF : y ∈ BF := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (hw y hy_w).1.2, hyBdry⟩
    have hnd := hw_path.support_nodup
    rw [hsupp_eq, List.nodup_append] at hnd
    let K₁ : Set ↥UF := {v : ↥UF | v.1 ∈ w₁.support}
    let K₂ : Set ↥UF := {v : ↥UF | v.1 ∈ w₂.support}
    have hK₁_open : K₁ ⊆ openCoords η := fun v hv ↦ by
      have htrue := (hw v.1 (hsupp_eq ▸ List.mem_append_left _ hv)).2
      rwa [siteZeroExtend_of_mem η v.2] at htrue
    have hK₂_open : K₂ ⊆ openCoords η := fun v hv ↦ by
      have htrue := (hw v.1 (hsupp_eq ▸ List.mem_append_right _ hv)).2
      rwa [siteZeroExtend_of_mem η v.2] at htrue
    have hdisj_K : Disjoint K₁ K₂ :=
      Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ hnd.2.2 v.1 hv₁ v.1 hv₂ rfl
    have hmem₁ : indicatorConfig K₁ ∈ LF y := by
      refine ⟨z, hzy.symm, w₁, fun a ha ↦ ?_⟩
      have haUF : a ∈ UF := (hw a (hsupp_eq ▸ List.mem_append_left _ ha)).1.2
      refine ⟨⟨hw₁ a ha, haUF⟩, ?_⟩
      rw [siteZeroExtend_of_mem _ haUF, indicatorConfig_apply_eq_true]; exact ha
    have hmem₂ : indicatorConfig K₂ ∈ RF y := by
      refine ⟨x, hxB, w₂, fun a ha ↦ ?_⟩
      have haAUF : a ∈ A ∩ UF := (hw a (hsupp_eq ▸ List.mem_append_right _ ha)).1
      refine ⟨haAUF, ?_⟩
      rw [siteZeroExtend_of_mem _ haAUF.2, indicatorConfig_apply_eq_true]; exact ha
    exact Set.mem_biUnion hyBF ((mem_disjointOccur_iff_of_isUpperSet (hLF_up y) (hRF_up y)).mpr
      ⟨K₁, K₂, hK₁_open, hK₂_open, hdisj_K, hmem₁, hmem₂⟩)
  have hreal : (G.siteMeasure p).real (siteSubgraphReachSetEvent G (A ∩ UF) u B) ≤
      ∑ y ∈ BF,
        (G.siteMeasure p).real
          (siteSubgraphReachSetEvent G (vertexInterior G S) u (G.neighborSet y)) *
        (G.siteMeasure p).real (siteSubgraphReachSetEvent G A y B) := by
    have hEF_prob : (G.siteMeasure p).real (siteSubgraphReachSetEvent G (A ∩ UF) u B) =
        (bernoulliHomMeasure ↥UF p).real EF := by
      rw [hEF_pre, ← hmap,
        map_measureReal_apply hmeas_res (Set.Countable.measurableSet (Set.to_countable _))]
    rw [hEF_prob]
    refine (measureReal_mono hcover (measure_ne_top _ _)).trans ?_
    refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
    refine (bernoulliHomMeasure_real_disjointOccur_le p (hLF_up y) (hRF_up y)).trans ?_
    have hL_le : (bernoulliHomMeasure ↥UF p).real (LF y) ≤
        (G.siteMeasure p).real
          (siteSubgraphReachSetEvent G (vertexInterior G S) u (G.neighborSet y)) := by
      rw [← hmap,
        map_measureReal_apply hmeas_res (Set.Countable.measurableSet (Set.to_countable _))]
      exact measureReal_mono (hLF_sub y) (measure_ne_top _ _)
    have hR_le : (bernoulliHomMeasure ↥UF p).real (RF y) ≤
        (G.siteMeasure p).real (siteSubgraphReachSetEvent G A y B) := by
      rw [← hmap,
        map_measureReal_apply hmeas_res (Set.Countable.measurableSet (Set.to_countable _))]
      exact measureReal_mono (hRF_sub y) (measure_ne_top _ _)
    exact mul_le_mul hL_le hR_le measureReal_nonneg measureReal_nonneg
  have henn := ENNReal.ofReal_le_ofReal hreal
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg] at henn
  let g : ↥(setInternalBoundary G S) → ℝ≥0∞ := fun y ↦
    G.siteMeasure p (siteSubgraphReachSetEvent G (vertexInterior G S) u (G.neighborSet y.1)) *
      G.siteMeasure p (siteSubgraphReachSetEvent G A y.1 B)
  let emb : {y // y ∈ BF} ↪ ↥(setInternalBoundary G S) :=
    ⟨fun y ↦ ⟨y.1, (Finset.mem_filter.mp y.2).2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  refine henn.trans ?_
  have hsum_eq : ∑ y ∈ BF,
      ENNReal.ofReal
        ((G.siteMeasure p).real
            (siteSubgraphReachSetEvent G (vertexInterior G S) u (G.neighborSet y)) *
          (G.siteMeasure p).real (siteSubgraphReachSetEvent G A y B)) =
      ∑ z ∈ BF.attach.map emb, g z := by
    rw [Finset.sum_map, ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  rw [hsum_eq]
  exact CompleteLattice.summable.sum_le_tsum (BF.attach.map emb) fun _ _ ↦ zero_le

/-- **Interior van den Berg–Kesten exit bound for arbitrary subsets $S \subseteq V$**: on any
locally finite graph $G$, for any (not necessarily finite) vertex subset $S \subseteq V$ with
$u \in S^\circ$ and $B \cap S = \emptyset$,
$\mathbb{P}_p(u \xleftrightarrow{A} B) \le \sum_{y \in S \setminus S^\circ}
\mathbb{P}_p(u \xleftrightarrow{S^\circ} \partial_V y)\,\mathbb{P}_p(y \xleftrightarrow{A} B)$ in
`ℝ≥0∞`. -/
theorem siteMeasure_siteSubgraphReachSetEvent_le_tsum_of_mem_vertexInterior {G : SimpleGraph V}
    [G.LocallyFinite] (p : unitInterval) {A B S : Set V} {u : V}
    (hu : u ∈ vertexInterior G S) (hBS : Disjoint B S) :
    G.siteMeasure p (siteSubgraphReachSetEvent G A u B) ≤
      ∑' y : ↥(setInternalBoundary G S),
        G.siteMeasure p (siteSubgraphReachSetEvent G (vertexInterior G S) u (G.neighborSet y.1)) *
          G.siteMeasure p (siteSubgraphReachSetEvent G A y.1 B) := by
  have hm : Monotone fun n : ℕ ↦
      siteSubgraphReachSetEvent G (A ∩ (graphBallFinset G u n : Set V)) u B :=
    fun _ _ hmn ↦ siteSubgraphReachSetEvent_mono G
      (Set.inter_subset_inter_right A (Finset.coe_subset.mpr (graphBallFinset_mono G u hmn)))
      Set.Subset.rfl u
  rw [← iUnion_siteSubgraphReachSetEvent_inter_graphBallFinset G A u B]
  exact le_of_tendsto (tendsto_measure_iUnion_atTop hm) (Eventually.of_forall fun n ↦
    siteMeasure_siteSubgraphReachSetEvent_inter_finset_le_tsum p (graphBallFinset G u n) hu hBS)

/-- Real-valued `tsum` form of `siteMeasure_siteSubgraphReachSetEvent_le_tsum_of_mem_vertexInterior`
for arbitrary $S \subseteq V$ whenever `sitePhiENNReal G p S u ≠ ⊤`. -/
theorem siteMeasure_real_siteSubgraphReachSetEvent_le_tsum_of_mem_vertexInterior
    {G : SimpleGraph V} [G.LocallyFinite] (p : unitInterval) {A B S : Set V} {u : V}
    (hu : u ∈ vertexInterior G S) (hBS : Disjoint B S) (hfin : sitePhiENNReal G p S u ≠ ⊤) :
    (G.siteMeasure p).real (siteSubgraphReachSetEvent G A u B) ≤
      ∑' y : ↥(setInternalBoundary G S),
        (G.siteMeasure p).real
            (siteSubgraphReachSetEvent G (vertexInterior G S) u (G.neighborSet y.1)) *
          (G.siteMeasure p).real (siteSubgraphReachSetEvent G A y.1 B) := by
  let g : ↥(setInternalBoundary G S) → ℝ≥0∞ := fun y ↦
    G.siteMeasure p (siteSubgraphReachSetEvent G (vertexInterior G S) u (G.neighborSet y.1)) *
      G.siteMeasure p (siteSubgraphReachSetEvent G A y.1 B)
  have hg_le : ∑' y, g y ≤ sitePhiENNReal G p S u := by
    rw [sitePhiENNReal_of_mem_vertexInterior p hu]
    exact tsum_le_tsum fun y ↦ mul_le_of_le_one_right zero_le prob_le_one
  have hg_ne_top : ∑' y, g y ≠ ⊤ := ne_top_of_le_ne_top hfin hg_le
  have hle := ENNReal.toReal_mono hg_ne_top
    (siteMeasure_siteSubgraphReachSetEvent_le_tsum_of_mem_vertexInterior p hu hBS)
  rw [← measureReal_def,
    ENNReal.tsum_toReal_eq fun y ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    at hle
  simpa only [g, ENNReal.toReal_mul, ← measureReal_def] using hle

/-- **Interior van den Berg–Kesten exit bound (finite-$S$ real sum)**: on any locally finite graph
$G$, for any finite $S \subseteq V$ with $u \in S^\circ$ and $B \cap S = \emptyset$,
$\mathbb{P}_p(u \xleftrightarrow{A} B) \le \sum_{y \in S \setminus S^\circ}
\mathbb{P}_p(u \xleftrightarrow{S^\circ} \partial_V y)\,\mathbb{P}_p(y \xleftrightarrow{A} B)$. -/
theorem siteMeasure_real_siteSubgraphReachSetEvent_le_sum_of_mem_vertexInterior {G : SimpleGraph V}
    [G.LocallyFinite] (p : unitInterval) {A B : Set V} {S : Finset V} {u : V}
    (hu : u ∈ vertexInterior G (S : Set V)) (hBS : Disjoint B (S : Set V)) :
    (G.siteMeasure p).real (siteSubgraphReachSetEvent G A u B) ≤
      ∑ y ∈ finiteInternalBoundary G S,
        (G.siteMeasure p).real
          (siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) u (G.neighborSet y)) *
        (G.siteMeasure p).real (siteSubgraphReachSetEvent G A y B) := by
  have hle := siteMeasure_real_siteSubgraphReachSetEvent_le_tsum_of_mem_vertexInterior p (A := A)
    hu hBS (sitePhiENNReal_coe_finset_ne_top G p S u)
  rw [← coe_finiteInternalBoundary_eq_setInternalBoundary S] at hle
  exact hle.trans_eq (Finset.tsum_subtype (finiteInternalBoundary G S) fun y ↦
    (G.siteMeasure p).real
        (siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) u (G.neighborSet y)) *
      (G.siteMeasure p).real (siteSubgraphReachSetEvent G A y B))

/-- **Boundary exit bound for arbitrary subsets $S \subseteq V$ (`ℝ≥0∞`)**: for any graph $G$ and
any (not necessarily finite) $S \subseteq V$ with $u \in S$ and $u \notin S^\circ$,
$\mathbb{P}_p(u \xleftrightarrow{A} B) \le \sum_{y \in S \setminus S^\circ}
\mathbf{1}_{\{u\}}(y)\,\mathbb{P}_p(y \xleftrightarrow{A} B)$. -/
theorem siteMeasure_siteSubgraphReachSetEvent_le_tsum_of_notMem_vertexInterior
    {G : SimpleGraph V} (p : unitInterval) {A B S : Set V} {u : V}
    (huS : u ∈ S) (huInt : u ∉ vertexInterior G S) :
    G.siteMeasure p (siteSubgraphReachSetEvent G A u B) ≤
      ∑' y : ↥(setInternalBoundary G S),
        ({u} : Set V).indicator 1 y.1 *
          G.siteMeasure p (siteSubgraphReachSetEvent G A y.1 B) := by
  have huBdry : u ∈ setInternalBoundary G S := by
    rw [setInternalBoundary_eq_sdiff_vertexInterior]; exact ⟨huS, huInt⟩
  rw [tsum_eq_single ⟨u, huBdry⟩ fun y hy ↦ by
    have hyu : y.1 ≠ u := fun h ↦ hy (Subtype.ext h)
    rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hyu) 1, zero_mul]]
  rw [Set.indicator_of_mem (Set.mem_singleton u) 1, Pi.one_apply, one_mul]

/-- **Boundary exit bound for arbitrary subsets $S \subseteq V$ (`ℝ`)**: for any graph $G$ and any
(not necessarily finite) $S \subseteq V$ with $u \in S$ and $u \notin S^\circ$,
$\mathbb{P}_p(u \xleftrightarrow{A} B) \le \sum_{y \in S \setminus S^\circ}
\mathbf{1}_{\{u\}}(y)\,\mathbb{P}_p(y \xleftrightarrow{A} B)$. -/
theorem siteMeasure_real_siteSubgraphReachSetEvent_le_tsum_of_notMem_vertexInterior
    {G : SimpleGraph V} (p : unitInterval) {A B S : Set V} {u : V}
    (huS : u ∈ S) (huInt : u ∉ vertexInterior G S) :
    (G.siteMeasure p).real (siteSubgraphReachSetEvent G A u B) ≤
      ∑' y : ↥(setInternalBoundary G S),
        ({u} : Set V).indicator 1 y.1 *
          (G.siteMeasure p).real (siteSubgraphReachSetEvent G A y.1 B) := by
  have huBdry : u ∈ setInternalBoundary G S := by
    rw [setInternalBoundary_eq_sdiff_vertexInterior]; exact ⟨huS, huInt⟩
  rw [tsum_eq_single ⟨u, huBdry⟩ fun y hy ↦ by
    have hyu : y.1 ≠ u := fun h ↦ hy (Subtype.ext h)
    rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr hyu) 1, zero_mul]]
  rw [Set.indicator_of_mem (Set.mem_singleton u) 1, Pi.one_apply, one_mul]

/-- **Boundary exit bound (finite-$S$ real sum)**: for any finite $S \subseteq V$ with $u \in S$
and $u \notin S^\circ$,
$\mathbb{P}_p(u \xleftrightarrow{A} B) \le \sum_{y \in S \setminus S^\circ}
\mathbf{1}_{\{u\}}(y)\,\mathbb{P}_p(y \xleftrightarrow{A} B)$. -/
theorem siteMeasure_real_siteSubgraphReachSetEvent_le_sum_of_notMem_vertexInterior
    {G : SimpleGraph V} [G.LocallyFinite] (p : unitInterval) {A B : Set V} {S : Finset V} {u : V}
    (huS : u ∈ S) (huInt : u ∉ vertexInterior G (S : Set V)) :
    (G.siteMeasure p).real (siteSubgraphReachSetEvent G A u B) ≤
      ∑ y ∈ finiteInternalBoundary G S,
        ({u} : Set V).indicator 1 y *
          (G.siteMeasure p).real (siteSubgraphReachSetEvent G A y B) := by
  have hle := siteMeasure_real_siteSubgraphReachSetEvent_le_tsum_of_notMem_vertexInterior p
    (A := A) (B := B) (Finset.mem_coe.mpr huS) huInt
  rw [← coe_finiteInternalBoundary_eq_setInternalBoundary S] at hle
  exact hle.trans_eq (Finset.tsum_subtype (finiteInternalBoundary G S) fun y ↦
    ({u} : Set V).indicator 1 y *
      (G.siteMeasure p).real (siteSubgraphReachSetEvent G A y B))

/-- **Infinite-cluster recursive bound across $S \setminus S^\circ$**: on a locally finite
connected graph $G$, for any finite $S \subseteq V$ and $u \in S^\circ$,
$\theta_G^{\mathrm{site}}(p, u) \le \sum_{y \in S \setminus S^\circ}
\mathbb{P}_p(u \xleftrightarrow{S^\circ} \partial_V y)\,\theta_G^{\mathrm{site}}(p, y)$. -/
theorem siteTheta_le_sum_siteSubgraphReachSetEvent_mul_siteTheta {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) (p : unitInterval) {S : Finset V} {u : V}
    (hu : u ∈ vertexInterior G (S : Set V)) :
    G.siteTheta p u ≤
      ∑ y ∈ finiteInternalBoundary G S,
        (G.siteMeasure p).real
          (siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) u (G.neighborSet y)) *
        G.siteTheta p y := by
  classical
  let N : ℕ := S.sup (G.dist u)
  have hev : ∀ᶠ n : ℕ in atTop,
      (G.siteMeasure p).real (siteReachSetEvent G u (graphBallFinset G u n : Set V)ᶜ) ≤
        ∑ y ∈ finiteInternalBoundary G S,
          (G.siteMeasure p).real
            (siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) u (G.neighborSet y)) *
          (G.siteMeasure p).real (siteReachSetEvent G y (graphBallFinset G u n : Set V)ᶜ) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hsub : (S : Set V) ⊆ (graphBallFinset G u n : Set V) := fun z hz ↦
      Finset.mem_coe.mpr ((mem_graphBallFinset_iff_dist_le hG).mpr
        ((Finset.le_sup (f := G.dist u) (Finset.mem_coe.mp hz)).trans hn))
    have hdisj : Disjoint (graphBallFinset G u n : Set V)ᶜ (S : Set V) :=
      Set.disjoint_compl_left_iff_subset.mpr hsub
    simpa only [siteReachSetEvent_def] using
      siteMeasure_real_siteSubgraphReachSetEvent_le_sum_of_mem_vertexInterior p
        (A := Set.univ) (B := (graphBallFinset G u n : Set V)ᶜ) hu hdisj
  have htend_lhs := tendsto_siteMeasure_real_compl_graphBallFinset hG p u u
  have htend_sum : ∀ T : Finset V,
      Tendsto
        (fun n : ℕ ↦ ∑ y ∈ T,
          (G.siteMeasure p).real
            (siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) u (G.neighborSet y)) *
          (G.siteMeasure p).real (siteReachSetEvent G y (graphBallFinset G u n : Set V)ᶜ))
        atTop
        (nhds (∑ y ∈ T,
          (G.siteMeasure p).real
            (siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) u (G.neighborSet y)) *
          G.siteTheta p y)) := fun T ↦ by
    induction T using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
    | insert y₀ s hy₀ ih =>
      simp_rw [Finset.sum_insert hy₀]
      exact ((tendsto_siteMeasure_real_compl_graphBallFinset hG p u y₀).const_mul _).add ih
  exact le_of_tendsto_of_tendsto htend_lhs (htend_sum (finiteInternalBoundary G S)) hev

/-! ### 4. Concrete Non-Vacuity Witnesses on `SimpleGraph.natRayGraph` -/

/-- On the infinite half-line `SimpleGraph.natRayGraph`, the two-vertex box $\Lambda = \{0, 1\}$ has
interior $\{0, 1\}^\circ = \{0\}$, internal boundary $\{1\}$, $\varphi_p^0(\{0, 1\}) = p$,
$\mathbb{P}_p(0 \leftrightarrow \{0, 1\}^c) = p^2$, and derivative $2p$ on $(0, 1)$. -/
theorem natRayGraph_twoPointBox_witness {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    (0 : ℕ) ∈ vertexInterior natRayGraph (({0, 1} : Finset ℕ) : Set ℕ) ∧
      finiteInternalBoundary natRayGraph {0, 1} = {1} ∧
      sitePhi natRayGraph p {0, 1} 0 = (p : ℝ) ∧
      siteBoxExitProb natRayGraph {0, 1} 0 (p : ℝ) = (p : ℝ) ^ 2 ∧
      deriv (siteBoxExitProb natRayGraph {0, 1} 0) (p : ℝ) = 2 * (p : ℝ) := by
  let Λ : Finset ℕ := {0, 1}
  have h0_int : (0 : ℕ) ∈ vertexInterior natRayGraph (Λ : Set ℕ) :=
    ⟨by simp [Λ], fun w hadj ↦ by rw [natRayGraph_adj] at hadj; simp [Λ]; omega⟩
  have h1_not_int : (1 : ℕ) ∉ vertexInterior natRayGraph (Λ : Set ℕ) := fun h ↦ by
    have h2 : (2 : ℕ) ∈ (Λ : Set ℕ) := h.2 2 (by rw [natRayGraph_adj]; left; rfl)
    simp [Λ] at h2
  have hbd : finiteInternalBoundary natRayGraph Λ = {1} := by
    ext x; rw [← mem_sdiff_vertexInterior_iff_mem_finiteInternalBoundary]
    simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_singleton]
    refine ⟨fun ⟨hx, hnot⟩ ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact absurd h0_int hnot
      · exact Finset.mem_singleton.mp hx1
    · rintro rfl; exact ⟨by simp [Λ], h1_not_int⟩
  have hint_eq : vertexInterior natRayGraph (Λ : Set ℕ) = {0} := by
    ext x; refine ⟨fun hx ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp
          (Finset.mem_coe.mp (vertexInterior_subset natRayGraph (Λ : Set ℕ) hx)) with rfl | hx1
      · exact Set.mem_singleton 0
      · rw [Finset.mem_singleton.mp hx1] at hx; exact absurd hx h1_not_int
    · rintro rfl; exact h0_int
  have hphi : sitePhi natRayGraph p Λ 0 = (p : ℝ) := by
    rw [sitePhi_of_mem_vertexInterior p h0_int, hbd, Finset.sum_singleton, hint_eq]
    have hev : siteSubgraphReachSetEvent natRayGraph ({0} : Set ℕ) 0
        (natRayGraph.neighborSet 1) = {ω : ℕ → Bool | ω 0 = true} := by
      ext ω; simp only [mem_siteSubgraphReachSetEvent, mem_neighborSet, mem_siteSubgraphConnEvent,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, _, w, hw⟩ ↦ (hw 0 w.start_mem_support).2, fun hω0 ↦
        ⟨0, by rw [natRayGraph_adj]; right; rfl, Walk.nil, fun z hz ↦ ?_⟩⟩
      rw [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact ⟨rfl, hω0⟩
    rw [hev, natRayGraph.siteMeasure_def, bernoulliHomMeasure_def,
      bernoulliProdMeasure_real_eval_true]
  have hexit_eq : ∀ q : unitInterval,
      (natRayGraph.siteMeasure q).real (siteBoxExitEvent natRayGraph Λ 0) = (q : ℝ) ^ 2 := by
    intro q
    have hev : siteBoxExitEvent natRayGraph Λ 0 = {ω : ℕ → Bool | ω 0 = true ∧ ω 1 = true} := by
      ext ω; rw [mem_siteBoxExitEvent, hbd]
      simp only [Finset.mem_singleton, exists_eq_left, mem_siteSubgraphConnEvent, Set.mem_ofPred_eq]
      refine ⟨fun ⟨w, hw⟩ ↦ ⟨(hw 0 w.start_mem_support).2, (hw 1 w.end_mem_support).2⟩,
        fun ⟨h0, h1⟩ ↦ ?_⟩
      have hadj01 : natRayGraph.Adj 0 1 := by rw [natRayGraph_adj]; left; rfl
      refine ⟨Walk.cons hadj01 Walk.nil, fun z hz ↦ ?_⟩
      rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hz
      rcases hz with rfl | rfl <;> [exact ⟨by simp [Λ], h0⟩; exact ⟨by simp [Λ], h1⟩]
    let emb : Fin 2 → ℕ := fun i ↦ i.1
    have hemb_inj : Function.Injective emb := fun _ _ h ↦ Fin.ext h
    have hpre : {ω : ℕ → Bool | ω 0 = true ∧ ω 1 = true} =
        (fun ω : ℕ → Bool ↦ fun i : Fin 2 ↦ ω (emb i)) ⁻¹' {fun _ ↦ true} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
        Fin.forall_fin_two, emb]; rfl
    rw [hev, hpre, natRayGraph.siteMeasure_def,
      ← map_measureReal_apply (Measurable.of_eval fun i : Fin 2 ↦ measurable_pi_apply (emb i))
        (measurableSet_singleton _),
      map_precomp_bernoulliHomMeasure hemb_inj q, bernoulliHomMeasure_def,
      bernoulliProdMeasure_real_singleton]
    simp [sq]
  have hprob : siteBoxExitProb natRayGraph Λ 0 (p : ℝ) = (p : ℝ) ^ 2 := by
    rw [siteBoxExitProb_coe, hexit_eq p]
  have hderiv : deriv (siteBoxExitProb natRayGraph Λ 0) (p : ℝ) = 2 * (p : ℝ) := by
    have hev_sq : siteBoxExitProb natRayGraph Λ 0 =ᶠ[nhds (p : ℝ)] fun s : ℝ ↦ s ^ 2 := by
      refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds hp0 hp1) fun s hs ↦ ?_
      let qs : unitInterval := ⟨s, hs.1.le, hs.2.le⟩
      change siteBoxExitProb natRayGraph Λ 0 (qs : ℝ) = (qs : ℝ) ^ 2
      rw [siteBoxExitProb_coe, hexit_eq qs]
    simpa using ((hasDerivAt_pow 2 (p : ℝ)).congr_of_eventuallyEq hev_sq).deriv
  exact ⟨h0_int, hbd, hphi, hprob, hderiv⟩

/-- Infinite-subset witness on `SimpleGraph.natRayGraph`: for the infinite set
$S = \{n \in \mathbb{N} \mid n \neq 2\}$, $0 \in S^\circ$, $S \setminus S^\circ = \{1, 3\}$,
$\varphi_p^0(S) = p$, and the general interior BK exit bound holds for $B = \{2\}$. -/
theorem natRayGraph_infiniteSet_exit_witness (p : unitInterval) :
    let S : Set ℕ := {n : ℕ | n ≠ 2}
    S.Infinite ∧
      (0 : ℕ) ∈ vertexInterior natRayGraph S ∧
      setInternalBoundary natRayGraph S = (({1, 3} : Finset ℕ) : Set ℕ) ∧
      sitePhiENNReal natRayGraph p S 0 = ENNReal.ofReal (p : ℝ) ∧
      natRayGraph.siteMeasure p (siteSubgraphReachSetEvent natRayGraph Set.univ 0 {2}) ≤
        ∑' y : ↥(setInternalBoundary natRayGraph S),
          natRayGraph.siteMeasure p
              (siteSubgraphReachSetEvent natRayGraph (vertexInterior natRayGraph S) 0
                (natRayGraph.neighborSet y.1)) *
            natRayGraph.siteMeasure p (siteSubgraphReachSetEvent natRayGraph Set.univ y.1 {2}) := by
  let S : Set ℕ := {n : ℕ | n ≠ 2}
  have hloc : natRayGraph.LocallyFinite := fun n ↦ @Fintype.ofFinite _ <|
    ((Set.finite_singleton (n + 1)).insert (n - 1)).subset fun m hm ↦ by
      rw [mem_neighborSet, natRayGraph_adj] at hm; simp; omega
  have hinf : S.Infinite := Set.infinite_of_injective_forall_mem
    (add_right_injective 3) fun k ↦ by simp [S]; omega
  have h0_int : (0 : ℕ) ∈ vertexInterior natRayGraph S :=
    ⟨by simp [S], fun w hadj ↦ by rw [natRayGraph_adj] at hadj; simp [S]; omega⟩
  have hbd : setInternalBoundary natRayGraph S = (({1, 3} : Finset ℕ) : Set ℕ) := by
    ext y; simp only [mem_setInternalBoundary, S, Set.mem_ofPred_eq, natRayGraph_adj, not_ne_iff,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hy, z, hadj, hz⟩ ↦ by omega, fun h ↦ by
      rcases h with rfl | rfl <;> [exact ⟨by omega, 2, Or.inl rfl, rfl⟩;
        exact ⟨by omega, 2, Or.inr rfl, rfl⟩]⟩
  have h1_not_int : (1 : ℕ) ∉ vertexInterior natRayGraph S := fun h ↦
    h.2 2 (by rw [natRayGraph_adj]; left; rfl) rfl
  have hwalk0 : ∀ {x : ℕ} (w : natRayGraph.Walk 0 x),
      (∀ z ∈ w.support, z ∈ vertexInterior natRayGraph S) → x = 0 := by
    intro x w hw
    rcases w with _ | @⟨_, b, _, hadj, rest⟩
    · rfl
    · have hb1 : b = 1 := by rw [natRayGraph_adj] at hadj; omega
      exact absurd (hb1 ▸ hw b (by simp)) h1_not_int
  have hphi : sitePhiENNReal natRayGraph p S 0 = ENNReal.ofReal (p : ℝ) := by
    rw [sitePhiENNReal_of_mem_vertexInterior p h0_int, hbd]
    erw [Finset.tsum_subtype ({1, 3} : Finset ℕ) fun y ↦
      natRayGraph.siteMeasure p
        (siteSubgraphReachSetEvent natRayGraph (vertexInterior natRayGraph S) 0
          (natRayGraph.neighborSet y))]
    rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ 3)]
    have hev1 : siteSubgraphReachSetEvent natRayGraph (vertexInterior natRayGraph S) 0
        (natRayGraph.neighborSet 1) = {ω : ℕ → Bool | ω 0 = true} := by
      ext ω; simp only [mem_siteSubgraphReachSetEvent, mem_neighborSet, mem_siteSubgraphConnEvent,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, _, w, hw⟩ ↦ (hw 0 w.start_mem_support).2, fun hω0 ↦
        ⟨0, by rw [natRayGraph_adj]; right; rfl, Walk.nil, fun z hz ↦ by
          rw [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact ⟨h0_int, hω0⟩⟩⟩
    have hev3 : siteSubgraphReachSetEvent natRayGraph (vertexInterior natRayGraph S) 0
        (natRayGraph.neighborSet 3) = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨x, hx3, w, hw⟩ ↦ by
      have hx0 := hwalk0 w fun z hz ↦ (hw z hz).1
      rw [hx0, mem_neighborSet, natRayGraph_adj] at hx3; omega
    have hm1 : natRayGraph.siteMeasure p {ω : ℕ → Bool | ω 0 = true} = ENNReal.ofReal (p : ℝ) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        natRayGraph.siteMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]
    rw [hev1, hev3, measure_empty, add_zero, hm1]
  have hdisj : Disjoint ({2} : Set ℕ) S := Set.disjoint_singleton_left.mpr fun h ↦ h rfl
  exact ⟨hinf, h0_int, hbd, hphi,
    @siteMeasure_siteSubgraphReachSetEvent_le_tsum_of_mem_vertexInterior ℕ natRayGraph hloc p
      Set.univ {2} S 0 h0_int hdisj⟩

end Papers.arxiv_2410_22152
