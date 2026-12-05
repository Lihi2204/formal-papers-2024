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

public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import PaperLib.Probability.Percolation.PhaseDichotomy
public import PaperLib.Probability.Percolation.SiteArmDecay

import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Rooted König Rays, Critical Site Percolation, Boundary Functionals, and Vertex Cutsets

Under standard Lean axioms, this module develops rooted König ray constructions, global site
percolation critical probabilities and phase dichotomy, restricted subgraph connectivity events,
boundary expected-connection functionals $\varphi_p^v(S)$, and vertex-cutset critical probabilities
for Bernoulli site percolation on locally finite connected infinite graphs (`arXiv:2410.22152`,
Sections 1 and 2).

## Main declarations

- `Papers.arxiv_2410_22152.exists_isRay_zero_eq`,
  `Papers.arxiv_2410_22152.exists_subgraph_isRay_zero_eq`: König rays from a given root.
- `Papers.arxiv_2410_22152.siteCritProbInf`,
  `Papers.arxiv_2410_22152.siteCritProbInf_eq_siteCritProb`,
  `Papers.arxiv_2410_22152.siteTheta_eq_zero_of_lt_siteCritProbInf`,
  `Papers.arxiv_2410_22152.siteTheta_pos_of_siteCritProbInf_lt`: global site threshold
  $p_c^{\mathrm{site}}(G)$, FKG distance bounds, vertex invariance, and phase dichotomy.
- `Papers.arxiv_2410_22152.vertexInterior`, `Papers.arxiv_2410_22152.setInternalBoundary`,
  `Papers.arxiv_2410_22152.finiteInternalBoundary`,
  `Papers.arxiv_2410_22152.siteSubgraphConnEvent`,
  `Papers.arxiv_2410_22152.siteSubgraphReachSetEvent`,
  `Papers.arxiv_2410_22152.siteReachSetEvent`, `Papers.arxiv_2410_22152.graphBallFinset`,
  `Papers.arxiv_2410_22152.sitePhi`, `Papers.arxiv_2410_22152.sitePhiENNReal`: $S^\circ$,
  $S \setminus S^\circ$, restricted open-path events, metric balls, radial limits, and
  $\varphi_p^v(S)$ on finite and arbitrary vertex subsets $S \subseteq V$.
- `Papers.arxiv_2410_22152.IsVertexCutsetSeparatingInfinity`,
  `Papers.arxiv_2410_22152.vertexCutArmEvent`, `Papers.arxiv_2410_22152.vertexCutSum`,
  `Papers.arxiv_2410_22152.vertexCutCritProb`, `Papers.arxiv_2410_22152.vertexCutCritProb_eq`,
  `Papers.arxiv_2410_22152.siteTheta_le_vertexCutSum`,
  `Papers.arxiv_2410_22152.vertexCutCritProb_le_siteCritProbInf`: vertex cutsets separating $x$
  from $\infty$, vertex-independence of $p_{\mathrm{cut}, V}'(G)$, and
  $p_{\mathrm{cut}, V}'(G) \le p_c^{\mathrm{site}}(G)$.

## Source correspondence

- `percLP.tex`:
  - Section 1, Equation (1.1) (`\label{dpc}`, lines 218–223): `siteCritProbInf` and phase dichotomy.
  - Section 2, Definition 2.1 (`\label{df21}`, lines 256–265), vertex-independence remark (line
    267), Lemma 2.4 (`\label{l04}`, lines 282–294), and interior/boundary functional
    definitions (lines 298–311).

## Formalization Notes

None in the sections formalized in this module (on line 290, the display writes $\Pi_E$ for
$\Pi_V$, corrected silently to vertex cutsets).
-/

@[expose] public section

namespace Papers.arxiv_2410_22152

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

variable {V : Type*}

/-! ### 1. Rooted König Rays in Locally Finite Graphs and Subgraphs -/

private lemma countable_of_connected_locallyFinite {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) : Countable V :=
  hG.countable_of_forall_countable_neighborSet fun _ ↦ (Set.toFinite _).countable

private lemma exists_eq_concat_of_not_nil {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b), ¬ w.Nil →
      ∃ (u : V) (q : G.Walk a u) (hadj : G.Adj u b), w = q.concat hadj
  | _, _, .nil, h => absurd Walk.Nil.nil h
  | _, _, .cons hadj .nil, _ => ⟨_, .nil, hadj, rfl⟩
  | _, _, .cons hadj (.cons h₂ r₂), _ => by
    obtain ⟨u, q, hadj', hq⟩ := exists_eq_concat_of_not_nil (.cons h₂ r₂) (by simp)
    exact ⟨u, .cons hadj q, hadj', by rw [hq]; rfl⟩

private lemma isRay_prepend_path {G : SimpleGraph V} {r : ℕ → V} (hr : G.IsRay r) {n₀ : ℕ}
    {y : V} {Q : G.Walk y (r n₀)} (hQ : Q.IsPath)
    (hdisj : ∀ i < Q.length, ∀ k : ℕ, Q.getVert i ≠ r (n₀ + k)) :
    G.IsRay (fun j ↦ if j < Q.length then Q.getVert j else r (n₀ + (j - Q.length))) ∧
      (if (0 : ℕ) < Q.length then Q.getVert 0 else r (n₀ + (0 - Q.length))) = y := by
  let r' : ℕ → V := fun j ↦ if j < Q.length then Q.getVert j else r (n₀ + (j - Q.length))
  have hr'0 : r' 0 = y := by
    dsimp only [r']; split_ifs with h0
    · exact Q.getVert_zero
    · have hlen0 : Q.length = 0 := Nat.eq_zero_of_not_pos h0
      rw [show n₀ + (0 - Q.length) = n₀ by omega, ← Q.getVert_length, hlen0, Q.getVert_zero]
  have hadj : ∀ j : ℕ, G.Adj (r' j) (r' (j + 1)) := fun j ↦ by
    dsimp only [r']; rcases lt_trichotomy (j + 1) Q.length with hlt | heq | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact Q.adj_getVert_succ (by omega)
    · have hj : j < Q.length := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        show n₀ + (j + 1 - Q.length) = n₀ by omega]
      have h1 := Q.adj_getVert_succ hj; rwa [heq, Q.getVert_length] at h1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
        show n₀ + (j + 1 - Q.length) = n₀ + (j - Q.length) + 1 by omega]
      exact hr.2 _
  have hinj : Function.Injective r' := fun a b hab ↦ by
    dsimp only [r'] at hab; split_ifs at hab with ha hb hb
    · exact hQ.getVert_injOn (show a ≤ Q.length from ha.le) (show b ≤ Q.length from hb.le) hab
    · exact absurd hab (hdisj a ha (b - Q.length))
    · exact absurd hab.symm (hdisj b hb (a - Q.length))
    · have := hr.1 hab; omega
  exact ⟨⟨hinj, hadj⟩, hr'0⟩

/-- In any locally finite infinite connected graph $G$, every $x \in V$ starts a ray in $G$. -/
theorem exists_isRay_zero_eq {G : SimpleGraph V} [G.LocallyFinite] [Infinite V] (hG : G.Connected)
    (x : V) : ∃ r : ℕ → V, G.IsRay r ∧ r 0 = x := by
  classical
  rcases hG.exists_infinite_neighborSet_or_exists_isRay with ⟨v, hv⟩ | ⟨r', hr'⟩
  · exact absurd (Set.toFinite (G.neighborSet v)) hv
  · let p : G.Walk x (r' 0) := (hG x (r' 0)).some.bypass
    have hex : ∃ k : ℕ, k ≤ p.length ∧ p.getVert k ∈ Set.range r' :=
      ⟨p.length, le_rfl, 0, p.getVert_length.symm⟩
    let k₀ : ℕ := Nat.find hex
    obtain ⟨hk₀_le, n₀, hn₀⟩ := Nat.find_spec hex
    have hmem : r' n₀ ∈ p.support := hn₀ ▸ p.getVert_mem_support k₀
    let Q : G.Walk x (r' n₀) := p.takeUntil (r' n₀) hmem
    have hQ_le : Q.length ≤ k₀ := by
      by_contra! hlt; exact p.getVert_lt_length_takeUntil_ne hmem hlt hn₀.symm
    refine ⟨_, isRay_prepend_path hr' ((Walk.bypass_isPath _).takeUntil hmem) fun i hi k hik ↦ ?_⟩
    have hi_lt : i < k₀ := lt_of_lt_of_le hi hQ_le
    exact Nat.find_min hex hi_lt
      ⟨hi_lt.le.trans hk₀_le, n₀ + k, hik.symm.trans (p.getVert_takeUntil hmem hi.le)⟩

/-- Every vertex $x$ of an infinite connected subgraph $H$ in a locally finite graph $G$ starts a
ray in $G$ whose vertices and consecutive edges lie in $H$. -/
theorem exists_subgraph_isRay_zero_eq {G : SimpleGraph V} [G.LocallyFinite] {H : G.Subgraph}
    (hH : H.Connected) (hinf : H.verts.Infinite) {x : V} (hx : x ∈ H.verts) :
    ∃ r : ℕ → V, G.IsRay r ∧ r 0 = x ∧ (∀ n, r n ∈ H.verts) ∧ (∀ n, H.Adj (r n) (r (n + 1))) := by
  classical
  have hloc : H.coe.LocallyFinite := fun u ↦ @Fintype.ofFinite _ <|
    ((Set.toFinite (G.neighborSet u.1)).subset
      (by rintro _ ⟨w, hw, rfl⟩; exact H.adj_sub hw)).of_finite_image Subtype.val_injective.injOn
  obtain ⟨r', hr', hr'0⟩ := @exists_isRay_zero_eq H.verts H.coe hloc hinf.to_subtype hH ⟨x, hx⟩
  exact ⟨fun n ↦ (r' n).1, ⟨Subtype.val_injective.comp hr'.1, fun n ↦ H.adj_sub (hr'.2 n)⟩,
    congrArg Subtype.val hr'0, fun n ↦ (r' n).2, fun n ↦ hr'.2 n⟩

/-! ### 2. Global Site Critical Probability and Phase Dichotomy -/

private lemma pow_length_succ_le_siteMeasure_real {G : SimpleGraph V} (p : unitInterval)
    {u v : V} {w : G.Walk u v} (hw : w.IsPath) {E : Set (V → Bool)}
    (hsub : ∀ ω : V → Bool, (∀ z ∈ w.support, ω z = true) → ω ∈ E) :
    (p : ℝ) ^ (w.length + 1) ≤ (G.siteMeasure p).real E := by
  have hinj : Function.Injective (fun j : Fin w.support.length ↦ w.support[j]) := fun _ _ hij ↦
    Fin.ext (hw.support_nodup.getElem_inj_iff.mp hij)
  have hle := precomp_bernoulliHomMeasure_real_le hinj p (B := E)
    (measurableSet_singleton (fun _ : Fin w.support.length ↦ true)) fun ω hω ↦ hsub ω fun z hz ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz; exact congrFun hω ⟨j, hj⟩
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton] at hle
  simpa [Walk.length_support, ← G.siteMeasure_def] using hle

private lemma siteMeasure_zero_real_eq_zero_of_subset {G : SimpleGraph V} {v : V}
    {E : Set (V → Bool)} (hsub : E ⊆ {ω : V → Bool | ω v = true}) :
    (G.siteMeasure 0).real E = 0 := by
  have h0 : (G.siteMeasure 0).real {ω : V → Bool | ω v = true} = 0 := by
    rw [G.siteMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true]; simp
  exact le_antisymm ((measureReal_mono hsub (measure_ne_top _ _)).trans h0.le) measureReal_nonneg

/-- Global almost-sure critical site percolation probability
$p_c^{\mathrm{site}}(G) := \inf\{p \in [0, 1] \mid \mathbb{P}_p(\mathcal{I}_G^{\mathrm{site}}) =
1\}$. -/
noncomputable def siteCritProbInf (G : SimpleGraph V) : ℝ :=
  sInf ((Subtype.val : unitInterval → ℝ) ''
    {p : unitInterval | G.siteMeasure p G.siteGlobalInfEvent = 1})

/-- Definitional expansion of `siteCritProbInf`. -/
theorem siteCritProbInf_def (G : SimpleGraph V) :
    siteCritProbInf G = sInf ((Subtype.val : unitInterval → ℝ) ''
      {p : unitInterval | G.siteMeasure p G.siteGlobalInfEvent = 1}) := rfl

private lemma bddBelow_siteGlobalInf (G : SimpleGraph V) :
    BddBelow ((Subtype.val : unitInterval → ℝ) ''
      {p : unitInterval | G.siteMeasure p G.siteGlobalInfEvent = 1}) :=
  ⟨0, by rintro _ ⟨p, _, rfl⟩; exact p.2.1⟩

/-- For every simple graph $G$, `siteCritProbInf G ∈ [0, 1]`. -/
theorem siteCritProbInf_mem_Icc (G : SimpleGraph V) : siteCritProbInf G ∈ Set.Icc (0 : ℝ) 1 := by
  rw [siteCritProbInf_def]
  rcases ((Subtype.val : unitInterval → ℝ) ''
      {p : unitInterval | G.siteMeasure p G.siteGlobalInfEvent = 1}).eq_empty_or_nonempty with
    hJ | ⟨_, ⟨q, hq, rfl⟩⟩
  · rw [hJ, Real.sInf_empty]; exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨le_csInf ⟨(q : ℝ), q, hq, rfl⟩ (by rintro _ ⟨r, _, rfl⟩; exact r.2.1),
      (csInf_le (bddBelow_siteGlobalInf G) ⟨q, hq, rfl⟩).trans q.2.2⟩

/-- At $p = 1$ on a locally finite infinite connected graph, `G.siteTheta 1 v = 1`. -/
theorem siteTheta_one {G : SimpleGraph V} [G.LocallyFinite] [Infinite V] (hG : G.Connected)
    (v : V) : G.siteTheta 1 v = 1 := by
  have : Countable V := countable_of_connected_locallyFinite hG
  exact G.siteTheta_one_of_infinite (Set.infinite_univ.mono fun u _ ↦ hG v u)

/-- At $p = 1$ on a locally finite infinite connected graph, an infinite open site cluster exists
almost surely. -/
theorem siteMeasure_one_siteGlobalInfEvent {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hG : G.Connected) : G.siteMeasure 1 G.siteGlobalInfEvent = 1 := by
  obtain ⟨v⟩ := hG.nonempty
  have hle : (1 : ℝ) ≤ (G.siteMeasure 1).real G.siteGlobalInfEvent := by
    rw [← siteTheta_one hG v, G.siteTheta_def]
    exact measureReal_mono (fun _ hω ↦ ⟨v, hω⟩) (measure_ne_top _ _)
  have hreal := le_antisymm measureReal_le_one hle
  rwa [measureReal_def, ENNReal.toReal_eq_one_iff] at hreal

/-- Shortest-path lower bound $p^{\mathrm{dist}_G(u, v) + 1} \le \tau_{G, p}^{\mathrm{site}}(u, v)$
whenever $u$ reaches $v$ in $G$. -/
theorem pow_dist_succ_le_siteTwoPoint {G : SimpleGraph V} (p : unitInterval) {u v : V}
    (huv : G.Reachable u v) : (p : ℝ) ^ (G.dist u v + 1) ≤ G.siteTwoPoint p u v := by
  obtain ⟨w, hw_path, hw_len⟩ := huv.exists_path_of_dist
  rw [← hw_len, G.siteTwoPoint_def]
  exact pow_length_succ_le_siteMeasure_real p hw_path fun ω hω ↦
    (G.mem_siteCluster_iff_exists_walk ω u v).mpr ⟨w, hω⟩

/-- FKG lower bound $\tau_{G, p}^{\mathrm{site}}(u, v) \, \theta_G^{\mathrm{site}}(p, v) \le
\theta_G^{\mathrm{site}}(p, u)$ on locally finite connected graphs. -/
theorem siteTwoPoint_mul_siteTheta_le {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    (p : unitInterval) (u v : V) : G.siteTwoPoint p u v * G.siteTheta p v ≤ G.siteTheta p u := by
  have : Countable V := countable_of_connected_locallyFinite hG
  rw [G.siteTwoPoint_def, G.siteTheta_def, G.siteTheta_def]
  have hfkg := bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet (fun _ : V ↦ p)
    (G.isUpperSet_siteConnEvent u v) (G.isUpperSet_siteInfClusterEvent v)
    (G.measurableSet_siteConnEvent u v) (G.measurableSet_siteInfClusterEvent v)
  rw [← bernoulliHomMeasure_def, ← G.siteMeasure_def] at hfkg
  have hsub : G.siteConnEvent u v ∩ G.siteInfClusterEvent v ⊆ G.siteInfClusterEvent u := by
    rintro ω ⟨huv, hinf⟩
    obtain ⟨hu, hreach⟩ := (G.mem_siteCluster ω u v).mp huv
    exact hinf.mono fun w hw ↦
      (G.mem_siteCluster ω u w).mpr ⟨hu, hreach.trans ((G.mem_siteCluster ω v w).mp hw).2⟩
  exact hfkg.trans (measureReal_mono hsub (measure_ne_top _ _))

/-- Graph-distance lower bound $p^{\mathrm{dist}_G(u, v) + 1} \, \theta_G^{\mathrm{site}}(p, v) \le
\theta_G^{\mathrm{site}}(p, u)$ on locally finite connected graphs. -/
theorem pow_dist_succ_mul_siteTheta_le {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    (p : unitInterval) (u v : V) :
    (p : ℝ) ^ (G.dist u v + 1) * G.siteTheta p v ≤ G.siteTheta p u :=
  (mul_le_mul_of_nonneg_right (pow_dist_succ_le_siteTwoPoint p (hG u v))
    measureReal_nonneg).trans (siteTwoPoint_mul_siteTheta_le hG p u v)

/-- On a locally finite connected graph, positivity of `G.siteTheta p v` is vertex-independent. -/
theorem siteTheta_pos_iff {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    (p : unitInterval) (u v : V) : 0 < G.siteTheta p u ↔ 0 < G.siteTheta p v := by
  suffices ∀ a b : V, 0 < G.siteTheta p b → 0 < G.siteTheta p a from ⟨this v u, this u v⟩
  intro a b hb; by_cases hp0 : p = 0
  · subst hp0; simp at hb
  · have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 fun h0 ↦ hp0 (Subtype.ext h0.symm)
    exact lt_of_lt_of_le (mul_pos (pow_pos hp_pos _) hb) (pow_dist_succ_mul_siteTheta_le hG p a b)

/-- Vertex-independence of `SimpleGraph.siteCritProb` on locally finite connected graphs. -/
theorem siteCritProb_eq {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected) (u v : V) :
    G.siteCritProb u = G.siteCritProb v := by
  rw [G.siteCritProb_def, G.siteCritProb_def]; congr 2; ext q
  have hpos := siteTheta_pos_iff hG q u v
  exact ⟨fun hu ↦ le_antisymm (not_lt.mp fun hv ↦ (hpos.mpr hv).ne' hu) measureReal_nonneg,
    fun hv ↦ le_antisymm (not_lt.mp fun hu ↦ (hpos.mp hu).ne' hv) measureReal_nonneg⟩

/-- On a locally finite connected graph, `G.siteMeasure p G.siteGlobalInfEvent = 1` iff
`0 < G.siteTheta p v`. -/
theorem siteMeasure_siteGlobalInfEvent_eq_one_iff_siteTheta_pos {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) (p : unitInterval) (v : V) :
    G.siteMeasure p G.siteGlobalInfEvent = 1 ↔ 0 < G.siteTheta p v := by
  have : Countable V := countable_of_connected_locallyFinite hG
  constructor
  · intro h1; by_contra hnot
    have hv0 : G.siteTheta p v = 0 := le_antisymm (not_lt.mp hnot) measureReal_nonneg
    have hall : ∀ u : V, G.siteMeasure p (G.siteInfClusterEvent u) = 0 := fun u ↦ by
      have hu0 : G.siteTheta p u = 0 :=
        le_antisymm (not_lt.mp fun hp ↦ ((siteTheta_pos_iff hG p u v).mp hp).ne' hv0)
          measureReal_nonneg
      rw [G.siteTheta_def, measureReal_def, ENNReal.toReal_eq_zero_iff] at hu0
      exact hu0.resolve_right (measure_ne_top _ _)
    rw [show G.siteGlobalInfEvent = ⋃ u : V, G.siteInfClusterEvent u by ext; simp,
      measure_iUnion_null hall] at h1
    exact zero_ne_one h1
  · intro hpos
    have hle : G.siteTheta p v ≤ (G.siteMeasure p).real G.siteGlobalInfEvent :=
      measureReal_mono (fun _ hω ↦ ⟨v, hω⟩) (measure_ne_top _ _)
    refine (G.siteMeasure_siteGlobalInfEvent_eq_zero_or_one_of_locallyFinite p).resolve_left
      fun h0 ↦ ?_
    have hr0 : (G.siteMeasure p).real G.siteGlobalInfEvent = 0 := by simp [measureReal_def, h0]
    linarith

/-- On any locally finite infinite connected graph $G$, `siteCritProbInf G` coincides with
`G.siteCritProb v` at every vertex $v \in V$. -/
theorem siteCritProbInf_eq_siteCritProb {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hG : G.Connected) (v : V) : siteCritProbInf G = G.siteCritProb v := by
  have : Countable V := countable_of_connected_locallyFinite hG
  rw [siteCritProbInf_def, G.siteCritProb_def]
  set B := (Subtype.val : unitInterval → ℝ) ''
    {p : unitInterval | G.siteMeasure p G.siteGlobalInfEvent = 1}
  set A := (Subtype.val : unitInterval → ℝ) '' {q : unitInterval | G.siteTheta q v = 0}
  have hB_ne : B.Nonempty := ⟨1, 1, siteMeasure_one_siteGlobalInfEvent hG, rfl⟩
  refine le_antisymm ?_ (csSup_le ((G.nonempty_siteTheta_eq_zero v).image _)
    fun _ ⟨q₀, hq₀, ha⟩ ↦ le_csInf hB_ne fun _ ⟨q₁, hq₁, hb⟩ ↦ by
      subst ha hb; dsimp only [Set.mem_ofPred_eq] at hq₀; by_contra! hlt
      linarith [G.siteTheta_mono (show q₁ ≤ q₀ from hlt.le) v, hq₀,
        (siteMeasure_siteGlobalInfEvent_eq_one_iff_siteTheta_pos hG q₁ v).mp hq₁])
  by_contra! hlt
  have h1' : sInf B ≤ 1 := csInf_le (bddBelow_siteGlobalInf G)
    ⟨1, siteMeasure_one_siteGlobalInfEvent hG, rfl⟩
  have h0' : 0 ≤ sSup A :=
    le_csSup (G.bddAbove_image_siteTheta_eq_zero v) ⟨0, G.siteTheta_zero v, rfl⟩
  set m : ℝ := (sSup A + sInf B) / 2 with hm_def
  let qm : unitInterval := ⟨m, ⟨by linarith [hm_def], by linarith [hm_def]⟩⟩
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ G.siteTheta qm v) with h0 | hpos
  · have := le_csSup (G.bddAbove_image_siteTheta_eq_zero v) ⟨qm, h0.symm, rfl⟩; linarith [hm_def]
  · have h1m := (siteMeasure_siteGlobalInfEvent_eq_one_iff_siteTheta_pos hG qm v).mpr hpos
    have := csInf_le (bddBelow_siteGlobalInf G) ⟨qm, h1m, rfl⟩; linarith [hm_def]

/-- If `0 < G.siteTheta p v` on a locally finite connected graph, then `siteCritProbInf G ≤ p`. -/
theorem siteCritProbInf_le_of_siteTheta_pos {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {p : unitInterval} {v : V} (h : 0 < G.siteTheta p v) : siteCritProbInf G ≤ (p : ℝ) :=
  csInf_le (bddBelow_siteGlobalInf G)
    ⟨p, (siteMeasure_siteGlobalInfEvent_eq_one_iff_siteTheta_pos hG p v).mpr h, rfl⟩

/-- If `G.siteTheta p v = 0` for all $v$ on a locally finite infinite connected graph, then
`p ≤ siteCritProbInf G`. -/
theorem le_siteCritProbInf_of_forall_siteTheta_eq_zero {G : SimpleGraph V} [G.LocallyFinite]
    [Infinite V] (hG : G.Connected) {p : unitInterval} (h : ∀ v : V, G.siteTheta p v = 0) :
    (p : ℝ) ≤ siteCritProbInf G := by
  obtain ⟨v⟩ := hG.nonempty; rw [siteCritProbInf_eq_siteCritProb hG v, G.siteCritProb_def]
  exact le_csSup (G.bddAbove_image_siteTheta_eq_zero v) ⟨p, h v, rfl⟩

/-- Subcritical local vanishing: for $p < p_c^{\mathrm{site}}(G)$, `G.siteTheta p v = 0`. -/
theorem siteTheta_eq_zero_of_lt_siteCritProbInf {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {p : unitInterval} (hp : (p : ℝ) < siteCritProbInf G) (v : V) :
    G.siteTheta p v = 0 :=
  le_antisymm (not_lt.mp fun hpos ↦ hp.not_ge (siteCritProbInf_le_of_siteTheta_pos hG hpos))
    measureReal_nonneg

/-- Subcritical global vanishing: for $p < p_c^{\mathrm{site}}(G)$, almost surely no infinite open
site cluster exists. -/
theorem siteMeasure_siteGlobalInfEvent_eq_zero_of_lt_siteCritProbInf {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.Connected) {p : unitInterval} (hp : (p : ℝ) < siteCritProbInf G) :
    G.siteMeasure p G.siteGlobalInfEvent = 0 := by
  have : Countable V := countable_of_connected_locallyFinite hG
  exact (G.siteMeasure_siteGlobalInfEvent_eq_zero_or_one_of_locallyFinite p).resolve_right
    fun h1 ↦ hp.not_ge (csInf_le (bddBelow_siteGlobalInf G) ⟨p, h1, rfl⟩)

/-- Supercritical local percolation: for $p_c^{\mathrm{site}}(G) < p$, `0 < G.siteTheta p v`. -/
theorem siteTheta_pos_of_siteCritProbInf_lt {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hG : G.Connected) {p : unitInterval} (hp : siteCritProbInf G < (p : ℝ)) (v : V) :
    0 < G.siteTheta p v := by
  have : Countable V := countable_of_connected_locallyFinite hG
  have hne : ((Subtype.val : unitInterval → ℝ) ''
      {q : unitInterval | G.siteMeasure q G.siteGlobalInfEvent = 1}).Nonempty :=
    ⟨1, 1, siteMeasure_one_siteGlobalInfEvent hG, rfl⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, hqp⟩ := exists_lt_of_csInf_lt hne hp
  exact lt_of_lt_of_le ((siteMeasure_siteGlobalInfEvent_eq_one_iff_siteTheta_pos hG q v).mp hq)
    (G.siteTheta_mono (Subtype.mk_le_mk.mpr hqp.le) v)

/-- Supercritical global percolation: for $p_c^{\mathrm{site}}(G) < p$, an infinite open site
cluster exists almost surely. -/
theorem siteMeasure_siteGlobalInfEvent_eq_one_of_siteCritProbInf_lt {G : SimpleGraph V}
    [G.LocallyFinite] [Infinite V] (hG : G.Connected) {p : unitInterval}
    (hp : siteCritProbInf G < (p : ℝ)) : G.siteMeasure p G.siteGlobalInfEvent = 1 := by
  obtain ⟨v⟩ := hG.nonempty
  exact (siteMeasure_siteGlobalInfEvent_eq_one_iff_siteTheta_pos hG p v).mpr
    (siteTheta_pos_of_siteCritProbInf_lt hG hp v)

/-! ### 3. Vertex Interiors, Restricted Connectivity, Metric Balls, and $\varphi_p^v(S)$ -/

/-- The vertex interior $S^\circ := \{u \in S \mid \forall w,\; G.\mathrm{Adj}\ u\ w \to w \in
S\}$. -/
def vertexInterior (G : SimpleGraph V) (S : Set V) : Set V := {u ∈ S | ∀ w : V, G.Adj u w → w ∈ S}

/-- Definitional expansion of `vertexInterior`. -/
theorem vertexInterior_def (G : SimpleGraph V) (S : Set V) :
    vertexInterior G S = {u ∈ S | ∀ w : V, G.Adj u w → w ∈ S} := rfl

/-- Membership characterization for `vertexInterior`. -/
@[simp, grind =] theorem mem_vertexInterior {G : SimpleGraph V} {S : Set V} {u : V} :
    u ∈ vertexInterior G S ↔ u ∈ S ∧ ∀ w : V, G.Adj u w → w ∈ S := Iff.rfl

/-- Every vertex in `vertexInterior G S` belongs to `S`. -/
theorem vertexInterior_subset (G : SimpleGraph V) (S : Set V) : vertexInterior G S ⊆ S :=
  fun _ hu ↦ hu.1

/-- `vertexInterior` is monotone with respect to set inclusion. -/
theorem vertexInterior_mono (G : SimpleGraph V) {S T : Set V} (hST : S ⊆ T) :
    vertexInterior G S ⊆ vertexInterior G T :=
  fun _ ⟨hu, hN⟩ ↦ ⟨hST hu, fun w hadj ↦ hST (hN w hadj)⟩

/-- Internal vertex boundary $\{y \in S \mid \exists z,\; G.\mathrm{Adj}\ y\ z \land z \notin S\}$
of an arbitrary vertex subset $S \subseteq V$. -/
def setInternalBoundary (G : SimpleGraph V) (S : Set V) : Set V :=
  {y ∈ S | ∃ z : V, G.Adj y z ∧ z ∉ S}

/-- Definitional expansion of `setInternalBoundary`. -/
theorem setInternalBoundary_def (G : SimpleGraph V) (S : Set V) :
    setInternalBoundary G S = {y ∈ S | ∃ z : V, G.Adj y z ∧ z ∉ S} := rfl

/-- Membership characterization for `setInternalBoundary`: $y \in S$ has a neighbor outside $S$. -/
@[simp, grind =] theorem mem_setInternalBoundary {G : SimpleGraph V} {S : Set V} {y : V} :
    y ∈ setInternalBoundary G S ↔ y ∈ S ∧ ∃ z : V, G.Adj y z ∧ z ∉ S := Iff.rfl

/-- Every vertex in `setInternalBoundary G S` belongs to `S`. -/
theorem setInternalBoundary_subset (G : SimpleGraph V) (S : Set V) :
    setInternalBoundary G S ⊆ S := fun _ hy ↦ hy.1

/-- For any vertex subset $S \subseteq V$, `setInternalBoundary G S = S \ vertexInterior G S`. -/
theorem setInternalBoundary_eq_sdiff_vertexInterior (G : SimpleGraph V) (S : Set V) :
    setInternalBoundary G S = S \ vertexInterior G S := by
  ext y
  rw [mem_setInternalBoundary, Set.mem_sdiff, mem_vertexInterior]
  exact ⟨fun ⟨hy, z, hadj, hz⟩ ↦ ⟨hy, fun h ↦ hz (h.2 z hadj)⟩,
    fun ⟨hy, hnot⟩ ↦ ⟨hy, by push Not at hnot; exact hnot hy⟩⟩

/-- Classical wrapper around `SimpleGraph.internalBoundary` avoiding a `[DecidableEq V]` binder. -/
noncomputable def finiteInternalBoundary (G : SimpleGraph V) [G.LocallyFinite] (S : Finset V) :
    Finset V := by classical exact G.internalBoundary S

/-- Definitional expansion of `finiteInternalBoundary`. -/
theorem finiteInternalBoundary_def (G : SimpleGraph V) [G.LocallyFinite] (S : Finset V) :
    finiteInternalBoundary G S = @SimpleGraph.internalBoundary V G _ (Classical.decEq V) S := rfl

/-- Membership characterization for `finiteInternalBoundary`: $y \in S$ has a neighbor outside
$S$. -/
@[simp, grind =] theorem mem_finiteInternalBoundary {G : SimpleGraph V} [G.LocallyFinite]
    {S : Finset V} {y : V} :
    y ∈ finiteInternalBoundary G S ↔ y ∈ S ∧ ∃ z : V, G.Adj y z ∧ z ∉ S := by
  classical exact G.mem_internalBoundary

/-- `finiteInternalBoundary G S` is a subset of `S`. -/
theorem finiteInternalBoundary_subset (G : SimpleGraph V) [G.LocallyFinite] (S : Finset V) :
    finiteInternalBoundary G S ⊆ S := by classical exact G.internalBoundary_subset S

/-- For any finite vertex set $S$, $y \in S \setminus S^\circ \iff y \in
\mathrm{finiteInternalBoundary}\ G\ S$. -/
theorem mem_sdiff_vertexInterior_iff_mem_finiteInternalBoundary {G : SimpleGraph V}
    [G.LocallyFinite] {S : Finset V} {y : V} :
    y ∈ (S : Set V) \ vertexInterior G (S : Set V) ↔ y ∈ finiteInternalBoundary G S := by
  rw [Set.mem_sdiff, Finset.mem_coe, mem_vertexInterior, mem_finiteInternalBoundary]
  exact ⟨fun ⟨hy, hnot⟩ ↦ ⟨hy, by push Not at hnot; exact hnot hy⟩,
    fun ⟨hy, z, hadj, hz⟩ ↦ ⟨hy, fun h ↦ hz (h.2 z hadj)⟩⟩

/-- Set-coercion equality $(S : \mathrm{Set}\ V) \setminus S^\circ =
\mathrm{finiteInternalBoundary}\ G\ S$. -/
theorem coe_finiteInternalBoundary_eq_sdiff_vertexInterior {G : SimpleGraph V} [G.LocallyFinite]
    (S : Finset V) :
    (finiteInternalBoundary G S : Set V) = (S : Set V) \ vertexInterior G (S : Set V) :=
  Set.ext fun _ ↦ mem_sdiff_vertexInterior_iff_mem_finiteInternalBoundary.symm

/-- For any finite vertex set $S$, `(finiteInternalBoundary G S : Set V)` equals
`setInternalBoundary G (S : Set V)`. -/
theorem coe_finiteInternalBoundary_eq_setInternalBoundary {G : SimpleGraph V} [G.LocallyFinite]
    (S : Finset V) :
    (finiteInternalBoundary G S : Set V) = setInternalBoundary G (S : Set V) :=
  (coe_finiteInternalBoundary_eq_sdiff_vertexInterior S).trans
    (setInternalBoundary_eq_sdiff_vertexInterior G (S : Set V)).symm

/-- Restricted two-point site connectivity event $\{u \xleftrightarrow{U} x\}$. -/
def siteSubgraphConnEvent (G : SimpleGraph V) (U : Set V) (u x : V) : Set (V → Bool) :=
  {ω | ∃ w : G.Walk u x, ∀ z ∈ w.support, z ∈ U ∧ ω z = true}

/-- Definitional expansion of `siteSubgraphConnEvent`. -/
theorem siteSubgraphConnEvent_def (G : SimpleGraph V) (U : Set V) (u x : V) :
    siteSubgraphConnEvent G U u x =
      {ω | ∃ w : G.Walk u x, ∀ z ∈ w.support, z ∈ U ∧ ω z = true} := rfl

/-- Membership characterization for `siteSubgraphConnEvent`. -/
@[simp, grind =] theorem mem_siteSubgraphConnEvent {G : SimpleGraph V} {U : Set V} {u x : V}
    {ω : V → Bool} :
    ω ∈ siteSubgraphConnEvent G U u x ↔
      ∃ w : G.Walk u x, ∀ z ∈ w.support, z ∈ U ∧ ω z = true := Iff.rfl

/-- Path characterization of `siteSubgraphConnEvent` via loop-erasure `Walk.bypass`. -/
theorem mem_siteSubgraphConnEvent_iff_exists_isPath {G : SimpleGraph V} {U : Set V} {u x : V}
    {ω : V → Bool} :
    ω ∈ siteSubgraphConnEvent G U u x ↔
      ∃ w : G.Walk u x, w.IsPath ∧ ∀ z ∈ w.support, z ∈ U ∧ ω z = true := by
  classical
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w.bypass, w.bypass_isPath,
      fun z hz ↦ hw z (w.support_bypass_subset_support hz)⟩, fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩⟩

/-- `siteSubgraphConnEvent` is symmetric in its endpoint vertices. -/
theorem siteSubgraphConnEvent_symm (G : SimpleGraph V) (U : Set V) (u x : V) :
    siteSubgraphConnEvent G U u x = siteSubgraphConnEvent G U x u :=
  Set.ext fun _ ↦ ⟨fun ⟨w, hw⟩ ↦ ⟨w.reverse, fun z hz ↦ hw z (by simpa using hz)⟩,
    fun ⟨w, hw⟩ ↦ ⟨w.reverse, fun z hz ↦ hw z (by simpa using hz)⟩⟩

/-- `siteSubgraphConnEvent` is monotone in the allowed vertex region $U$. -/
theorem siteSubgraphConnEvent_mono (G : SimpleGraph V) {U U' : Set V} (hUU' : U ⊆ U') (u x : V) :
    siteSubgraphConnEvent G U u x ⊆ siteSubgraphConnEvent G U' u x :=
  fun _ ⟨w, hw⟩ ↦ ⟨w, fun z hz ↦ ⟨hUU' (hw z hz).1, (hw z hz).2⟩⟩

/-- Membership in `siteSubgraphConnEvent G U u x` depends only on coordinates in $U$. -/
theorem mem_siteSubgraphConnEvent_congr {G : SimpleGraph V} {U : Set V} {u x : V}
    {ω₁ ω₂ : V → Bool} (hU : ∀ z ∈ U, ω₁ z = ω₂ z) :
    ω₁ ∈ siteSubgraphConnEvent G U u x ↔ ω₂ ∈ siteSubgraphConnEvent G U u x :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w, fun z hz ↦ ⟨(hw z hz).1, (hU z (hw z hz).1).symm.trans (hw z hz).2⟩⟩,
    fun ⟨w, hw⟩ ↦ ⟨w, fun z hz ↦ ⟨(hw z hz).1, (hU z (hw z hz).1).trans (hw z hz).2⟩⟩⟩

/-- `siteSubgraphConnEvent` is an increasing event. -/
theorem isUpperSet_siteSubgraphConnEvent (G : SimpleGraph V) (U : Set V) (u x : V) :
    IsUpperSet (siteSubgraphConnEvent G U u x) :=
  fun _ _ hle ⟨w, hw⟩ ↦
    ⟨w, fun z hz ↦ ⟨(hw z hz).1, Bool.eq_true_of_true_le ((hw z hz).2 ▸ hle z)⟩⟩

/-- For $u, x \in U$, `siteSubgraphConnEvent G U u x` is the preimage under `U.domRestrict` of
`(G.induce U).siteConnEvent ⟨u, hu⟩ ⟨x, hx⟩`. -/
theorem siteSubgraphConnEvent_eq_preimage_induce {G : SimpleGraph V} {U : Set V} {u x : V}
    (hu : u ∈ U) (hx : x ∈ U) :
    siteSubgraphConnEvent G U u x =
      (U.domRestrict : (V → Bool) → (↥U → Bool)) ⁻¹'
        (G.induce U).siteConnEvent ⟨u, hu⟩ ⟨x, hx⟩ := by
  ext ω
  rw [mem_siteSubgraphConnEvent, Set.mem_preimage]
  change _ ↔ ⟨x, hx⟩ ∈ (G.induce U).siteCluster (U.domRestrict ω) ⟨u, hu⟩
  rw [(G.induce U).mem_siteCluster_iff_exists_walk]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨w', hw'⟩ ↦ ?_⟩
  · refine ⟨w.induce U fun z hz ↦ (hw z hz).1, ?_⟩
    have hrec : ∀ {a b : V} (q : G.Walk a b) (hq : ∀ z ∈ q.support, z ∈ U ∧ ω z = true)
        (y : ↥U), y ∈ (q.induce U fun z hz ↦ (hq z hz).1).support → ω y.1 = true := by
      intro a b q; induction q with
      | @nil c =>
        intro hq y hy; rw [Walk.induce_nil, Walk.support_nil, List.mem_singleton] at hy
        subst hy; exact (hq c (by simp)).2
      | @cons c d _ hadj rest ih =>
        intro hq y hy; rw [Walk.induce_cons, Walk.support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact (hq c (by simp)).2
        · exact ih (fun z hz ↦ hq z (Walk.support_cons hadj rest ▸ List.mem_cons_of_mem _ hz)) y hy'
    exact hrec w hw
  · have hrec : ∀ {a b : ↥U} (q : (G.induce U).Walk a b),
        (∀ y ∈ q.support, ω y.1 = true) →
        ∃ w : G.Walk a.1 b.1, ∀ z ∈ w.support, z ∈ U ∧ ω z = true := by
      intro a b q; induction q with
      | @nil c =>
        intro hq; refine ⟨.nil, fun z hz ↦ ?_⟩
        rw [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact ⟨c.2, hq c (by simp)⟩
      | @cons c d _ hadj rest ih =>
        intro hq
        obtain ⟨w, hw⟩ := ih fun y hy ↦
          hq y (Walk.support_cons hadj rest ▸ List.mem_cons_of_mem _ hy)
        have hadjG : G.Adj c.1 d.1 := hadj
        refine ⟨Walk.cons hadjG w, fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp (Walk.support_cons hadjG w ▸ hz) with rfl | hz'
        · exact ⟨c.2, hq c (by simp)⟩
        · exact hw z hz'
    exact hrec w' hw'

/-- Over a countable vertex type $V$, `siteSubgraphConnEvent G U u x` is measurable. -/
theorem measurableSet_siteSubgraphConnEvent [Countable V] (G : SimpleGraph V) (U : Set V)
    (u x : V) : MeasurableSet (siteSubgraphConnEvent G U u x) := by
  by_cases hux : u ∈ U ∧ x ∈ U
  · have : Countable ↥U := Subtype.val_injective.countable
    rw [siteSubgraphConnEvent_eq_preimage_induce hux.1 hux.2]
    exact ((G.induce U).measurableSet_siteConnEvent _ _).preimage
      (Measurable.of_eval fun z : ↥U ↦ measurable_pi_apply z.1)
  · have hemp : siteSubgraphConnEvent G U u x = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨w, hw⟩ ↦
      hux ⟨(hw u w.start_mem_support).1, (hw x w.end_mem_support).1⟩
    rw [hemp]; exact MeasurableSet.empty

/-- Event $\{u \xleftrightarrow{U} B\}$ that $u$ reaches $B \subseteq V$ via an open path in $U$. -/
def siteSubgraphReachSetEvent (G : SimpleGraph V) (U : Set V) (u : V) (B : Set V) :
    Set (V → Bool) := {ω | ∃ x ∈ B, ω ∈ siteSubgraphConnEvent G U u x}

/-- Definitional expansion of `siteSubgraphReachSetEvent`. -/
theorem siteSubgraphReachSetEvent_def (G : SimpleGraph V) (U : Set V) (u : V) (B : Set V) :
    siteSubgraphReachSetEvent G U u B = {ω | ∃ x ∈ B, ω ∈ siteSubgraphConnEvent G U u x} := rfl

/-- Membership characterization for `siteSubgraphReachSetEvent`. -/
@[simp, grind =] theorem mem_siteSubgraphReachSetEvent {G : SimpleGraph V} {U : Set V} {u : V}
    {B : Set V} {ω : V → Bool} :
    ω ∈ siteSubgraphReachSetEvent G U u B ↔ ∃ x ∈ B, ω ∈ siteSubgraphConnEvent G U u x := Iff.rfl

/-- `siteSubgraphReachSetEvent` is monotone in both the allowed region $U$ and target set $B$. -/
theorem siteSubgraphReachSetEvent_mono (G : SimpleGraph V) {U U' B B' : Set V} (hUU' : U ⊆ U')
    (hBB' : B ⊆ B') (u : V) :
    siteSubgraphReachSetEvent G U u B ⊆ siteSubgraphReachSetEvent G U' u B' :=
  fun _ ⟨x, hxB, hx⟩ ↦ ⟨x, hBB' hxB, siteSubgraphConnEvent_mono G hUU' u x hx⟩

/-- Membership in `siteSubgraphReachSetEvent G U u B` depends only on coordinates in $U$. -/
theorem mem_siteSubgraphReachSetEvent_congr {G : SimpleGraph V} {U : Set V} {u : V} {B : Set V}
    {ω₁ ω₂ : V → Bool} (hU : ∀ z ∈ U, ω₁ z = ω₂ z) :
    ω₁ ∈ siteSubgraphReachSetEvent G U u B ↔ ω₂ ∈ siteSubgraphReachSetEvent G U u B :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ mem_siteSubgraphConnEvent_congr hU

/-- `siteSubgraphReachSetEvent` is an increasing event. -/
theorem isUpperSet_siteSubgraphReachSetEvent (G : SimpleGraph V) (U : Set V) (u : V) (B : Set V) :
    IsUpperSet (siteSubgraphReachSetEvent G U u B) :=
  fun _ _ hle ⟨x, hxB, hx⟩ ↦ ⟨x, hxB, isUpperSet_siteSubgraphConnEvent G U u x hle hx⟩

/-- Over a countable vertex type $V$, `siteSubgraphReachSetEvent G U u B` is measurable. -/
theorem measurableSet_siteSubgraphReachSetEvent [Countable V] (G : SimpleGraph V) (U : Set V)
    (u : V) (B : Set V) : MeasurableSet (siteSubgraphReachSetEvent G U u B) := by
  rw [show siteSubgraphReachSetEvent G U u B =
      ⋃ (x : V) (_ : x ∈ B), siteSubgraphConnEvent G U u x by ext; simp]
  exact .iUnion fun x ↦ .iUnion fun _ ↦ measurableSet_siteSubgraphConnEvent G U u x

/-- Unrestricted target-set reachability event $\{u \leftrightarrow B\}$ in site percolation. -/
def siteReachSetEvent (G : SimpleGraph V) (u : V) (B : Set V) : Set (V → Bool) :=
  siteSubgraphReachSetEvent G Set.univ u B

/-- Definitional expansion of `siteReachSetEvent`. -/
theorem siteReachSetEvent_def (G : SimpleGraph V) (u : V) (B : Set V) :
    siteReachSetEvent G u B = siteSubgraphReachSetEvent G Set.univ u B := rfl

/-- Membership characterization for `siteReachSetEvent`. -/
@[simp, grind =] theorem mem_siteReachSetEvent {G : SimpleGraph V} {u : V} {B : Set V}
    {ω : V → Bool} :
    ω ∈ siteReachSetEvent G u B ↔ ∃ x ∈ B, ω ∈ siteSubgraphConnEvent G Set.univ u x := Iff.rfl

/-- Cluster characterization: $\omega \in \mathrm{siteReachSetEvent}\ G\ u\ B \iff
G.\mathrm{siteCluster}\ \omega\ u \cap B \neq \emptyset$. -/
theorem mem_siteReachSetEvent_iff {G : SimpleGraph V} {u : V} {B : Set V} {ω : V → Bool} :
    ω ∈ siteReachSetEvent G u B ↔ ∃ x ∈ B, x ∈ G.siteCluster ω u := by
  simp only [mem_siteReachSetEvent, mem_siteSubgraphConnEvent, Set.mem_univ, true_and,
    G.mem_siteCluster_iff_exists_walk]

/-- `siteReachSetEvent` is monotone in the target set $B$. -/
theorem siteReachSetEvent_mono (G : SimpleGraph V) (u : V) {B B' : Set V} (hBB' : B ⊆ B') :
    siteReachSetEvent G u B ⊆ siteReachSetEvent G u B' :=
  siteSubgraphReachSetEvent_mono G Set.Subset.rfl hBB' u

/-- `siteReachSetEvent` is an increasing event. -/
theorem isUpperSet_siteReachSetEvent (G : SimpleGraph V) (u : V) (B : Set V) :
    IsUpperSet (siteReachSetEvent G u B) :=
  isUpperSet_siteSubgraphReachSetEvent G Set.univ u B

/-- Over a countable vertex type $V$, `siteReachSetEvent G u B` is measurable. -/
theorem measurableSet_siteReachSetEvent [Countable V] (G : SimpleGraph V) (u : V) (B : Set V) :
    MeasurableSet (siteReachSetEvent G u B) :=
  measurableSet_siteSubgraphReachSetEvent G Set.univ u B

/-- Closed graph-metric ball $B_G(v, n)$ of radius $n$ around $v$ in a locally finite graph $G$. -/
noncomputable def graphBallFinset (G : SimpleGraph V) [G.LocallyFinite] (v : V) (n : ℕ) :
    Finset V :=
  Nat.rec {v} (fun _ B ↦ by classical exact B ∪ B.biUnion fun x ↦ G.neighborFinset x) n

/-- Radius-$0$ graph ball is `{v}`. -/
@[simp] theorem graphBallFinset_zero (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    graphBallFinset G v 0 = {v} := rfl

private lemma mem_graphBallFinset_succ {G : SimpleGraph V} [G.LocallyFinite] {v u : V} {n : ℕ} :
    u ∈ graphBallFinset G v (n + 1) ↔
      u ∈ graphBallFinset G v n ∨ ∃ x ∈ graphBallFinset G v n, G.Adj x u := by
  classical
  change u ∈ graphBallFinset G v n ∪
    (graphBallFinset G v n).biUnion (fun x ↦ G.neighborFinset x) ↔ _
  simp only [Finset.mem_union, Finset.mem_biUnion, mem_neighborFinset]

/-- The center $v$ belongs to `graphBallFinset G v n` for every $n$. -/
theorem self_mem_graphBallFinset (G : SimpleGraph V) [G.LocallyFinite] (v : V) (n : ℕ) :
    v ∈ graphBallFinset G v n :=
  Nat.rec (by simp) (fun _ ih ↦ mem_graphBallFinset_succ.mpr (Or.inl ih)) n

/-- `graphBallFinset G v` is monotone in the radius $n$. -/
theorem graphBallFinset_mono (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    Monotone (graphBallFinset G v) :=
  monotone_nat_of_le_succ fun _ _ hx ↦ mem_graphBallFinset_succ.mpr (Or.inl hx)

private lemma mem_graphBallFinset_iff_exists_walk {G : SimpleGraph V} [G.LocallyFinite] {v u : V}
    {n : ℕ} : u ∈ graphBallFinset G v n ↔ ∃ w : G.Walk v u, w.length ≤ n := by
  constructor
  · induction n generalizing u with
    | zero =>
      simp only [graphBallFinset_zero, Finset.mem_singleton]
      rintro rfl; exact ⟨Walk.nil, le_rfl⟩
    | succ n ih =>
      rw [mem_graphBallFinset_succ]; rintro (hu | ⟨x, hx, hadj⟩)
      · obtain ⟨w, hw⟩ := ih hu; exact ⟨w, hw.trans (Nat.le_succ n)⟩
      · obtain ⟨w, hw⟩ := ih hx; exact ⟨w.concat hadj, by simp [Walk.length_concat, hw]⟩
  · rintro ⟨w, hw⟩
    have hget : ∀ k ≤ w.length, w.getVert k ∈ graphBallFinset G v k := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        exact mem_graphBallFinset_succ.mpr
          (Or.inr ⟨w.getVert k, ih (Nat.le_of_succ_le hk), w.adj_getVert_succ hk⟩)
    have hmem := graphBallFinset_mono G v hw (hget w.length le_rfl)
    rwa [w.getVert_length] at hmem

/-- In any locally finite graph $G$, $u \in \mathrm{graphBallFinset}\ G\ v\ n$ iff $u$ is
reachable from $v$ within graph distance $n$. -/
theorem mem_graphBallFinset_iff_reachable_and_dist_le {G : SimpleGraph V} [G.LocallyFinite]
    {v u : V} {n : ℕ} : u ∈ graphBallFinset G v n ↔ G.Reachable v u ∧ G.dist v u ≤ n := by
  rw [mem_graphBallFinset_iff_exists_walk]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨⟨w⟩, (G.dist_le w).trans hw⟩, fun ⟨hr, hd⟩ ↦ by
    obtain ⟨w, _, hw⟩ := hr.exists_path_of_dist; exact ⟨w, hw.le.trans hd⟩⟩

/-- In a locally finite connected graph $G$, $u \in \mathrm{graphBallFinset}\ G\ v\ n \iff
\mathrm{dist}_G(v, u) \le n$. -/
theorem mem_graphBallFinset_iff_dist_le {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected)
    {v u : V} {n : ℕ} : u ∈ graphBallFinset G v n ↔ G.dist v u ≤ n :=
  mem_graphBallFinset_iff_reachable_and_dist_le.trans (and_iff_right (hG v u))

/-- On a locally finite connected graph $G$, reaching the complements of all metric balls
`graphBallFinset G v n` from $w$ equals `G.siteInfClusterEvent w`. -/
theorem iInter_siteReachSetEvent_compl_graphBallFinset {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (v w : V) :
    (⋂ n : ℕ, siteReachSetEvent G w (graphBallFinset G v n : Set V)ᶜ) =
      G.siteInfClusterEvent w := by
  ext ω; simp only [Set.mem_iInter, mem_siteReachSetEvent_iff, Set.mem_compl_iff, Finset.mem_coe,
    G.mem_siteInfClusterEvent]
  refine ⟨fun hall hfin ↦ ?_, fun hinf n ↦ ?_⟩
  · classical
    obtain ⟨x, hx_not, hx_cl⟩ := hall ((hfin.image (G.dist v)).toFinset.sup id)
    exact hx_not ((mem_graphBallFinset_iff_dist_le hG).mpr
      (Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr ⟨x, hx_cl, rfl⟩)))
  · obtain ⟨x, hx_cl, hx_not⟩ :=
      (hinf.sdiff (Finset.finite_toSet (graphBallFinset G v n))).nonempty
    exact ⟨x, hx_not, hx_cl⟩

/-- As $n \to \infty$, $\mathbb{P}_p(w \leftrightarrow B_G(v, n)^c) \to
\theta_G^{\mathrm{site}}(p, w)$. -/
theorem tendsto_siteMeasure_real_compl_graphBallFinset {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (p : unitInterval) (v w : V) :
    Tendsto
      (fun n : ℕ ↦
        (G.siteMeasure p).real (siteReachSetEvent G w (graphBallFinset G v n : Set V)ᶜ))
      atTop (nhds (G.siteTheta p w)) := by
  have : Countable V := countable_of_connected_locallyFinite hG
  let E : ℕ → Set (V → Bool) := fun n ↦ siteReachSetEvent G w (graphBallFinset G v n : Set V)ᶜ
  have hm : ∀ n : ℕ, NullMeasurableSet (E n) (G.siteMeasure p) := fun _ ↦
    (measurableSet_siteReachSetEvent G w _).nullMeasurableSet
  have hanti : Antitone E := fun _ _ hmn ↦
    siteReachSetEvent_mono G w (Set.compl_subset_compl.mpr (graphBallFinset_mono G v hmn))
  have htend := tendsto_measure_iInter_atTop hm hanti ⟨0, measure_ne_top _ _⟩
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (G.siteMeasure p) (⋂ n, E n))).comp htend
  rwa [iInter_siteReachSetEvent_compl_graphBallFinset hG v w] at hreal

private lemma siteMeasure_real_mono_of_finite_support (G : SimpleGraph V) {p q : unitInterval}
    (hpq : p ≤ q) {F : Set V} (hF : F.Finite) {E : Set (V → Bool)} (hupper : IsUpperSet E)
    (hcongr : ∀ ω₁ ω₂ : V → Bool, (∀ z ∈ F, ω₁ z = ω₂ z) → (ω₁ ∈ E ↔ ω₂ ∈ E)) :
    (G.siteMeasure p).real E ≤ (G.siteMeasure q).real E := by
  classical
  have : Finite ↥F := hF.to_subtype
  let EF : Set (↥F → Bool) := F.domRestrict '' E
  have hpre : E = F.domRestrict ⁻¹' EF := Set.ext fun ω ↦ ⟨fun hω ↦ ⟨ω, hω, rfl⟩,
    fun ⟨ω', hω', heq⟩ ↦ (hcongr ω' ω fun z hz ↦ congrFun heq ⟨z, hz⟩).mp hω'⟩
  have hEF_upper : IsUpperSet EF := by
    rintro x y hxy ⟨ω₁, hω₁, rfl⟩
    let extF : (↥F → Bool) → (V → Bool) := fun g z ↦ if hz : z ∈ F then g ⟨z, hz⟩ else false
    have h1 : extF (F.domRestrict ω₁) ∈ E := (hcongr ω₁ _ fun z hz ↦ by simp [extF, hz]).mp hω₁
    have hle : extF (F.domRestrict ω₁) ≤ extF y := fun z ↦ by
      by_cases hz : z ∈ F <;> [simpa [extF, hz] using hxy ⟨z, hz⟩; simp [extF, hz]]
    exact ⟨extF y, hupper hle h1, funext fun ⟨z, hz⟩ ↦ by simp [extF, hz]⟩
  have hEF_meas : MeasurableSet EF := Set.Countable.measurableSet (Set.to_countable EF)
  have hdom_meas : Measurable (F.domRestrict : (V → Bool) → (↥F → Bool)) :=
    Measurable.of_eval fun x : ↥F ↦ measurable_pi_apply x.1
  have hmap_eq : ∀ r : unitInterval,
      (G.siteMeasure r).real E = (bernoulliHomMeasure ↥F r).real EF := fun r ↦ by
    have hmr : (G.siteMeasure r).map F.domRestrict = bernoulliHomMeasure ↥F r := by
      rw [G.siteMeasure_def, bernoulliHomMeasure_def, map_domRestrict_bernoulliProdMeasure,
        bernoulliHomMeasure_def]
    rw [← hmr, map_measureReal_apply hdom_meas hEF_meas, ← hpre]
  rw [hmap_eq p, hmap_eq q]
  exact bernoulliHomMeasure_real_mono_of_isUpperSet hpq hEF_upper hEF_meas

/-- Boundary expected-connection functional $\varphi_p^v(S)$ for a finite vertex subset
$S \subseteq V$. -/
noncomputable def sitePhi (G : SimpleGraph V) [G.LocallyFinite] (p : unitInterval) (S : Finset V)
    (v : V) : ℝ := by
  classical
  exact if v ∈ vertexInterior G (S : Set V) then
    ∑ y ∈ finiteInternalBoundary G S,
      (G.siteMeasure p).real
        (siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) v (G.neighborSet y))
  else 1

/-- Definitional expansion of `sitePhi`. -/
theorem sitePhi_def (G : SimpleGraph V) [G.LocallyFinite] (p : unitInterval) (S : Finset V)
    (v : V) :
    sitePhi G p S v =
      @ite ℝ (v ∈ vertexInterior G (S : Set V)) (Classical.propDecidable _)
        (∑ y ∈ finiteInternalBoundary G S,
          (G.siteMeasure p).real
            (siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) v (G.neighborSet y)))
        1 := rfl

/-- Evaluation of `sitePhi G p S v` when $v \in S^\circ$. -/
theorem sitePhi_of_mem_vertexInterior {G : SimpleGraph V} [G.LocallyFinite] (p : unitInterval)
    {S : Finset V} {v : V} (hv : v ∈ vertexInterior G (S : Set V)) :
    sitePhi G p S v =
      ∑ y ∈ finiteInternalBoundary G S,
        (G.siteMeasure p).real
          (siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) v (G.neighborSet y)) := by
  classical rw [sitePhi_def, ite_eq_left_iff]; exact fun h ↦ absurd hv h

/-- Evaluation of `sitePhi G p S v` when $v \notin S^\circ$. -/
theorem sitePhi_of_notMem_vertexInterior {G : SimpleGraph V} [G.LocallyFinite] (p : unitInterval)
    {S : Finset V} {v : V} (hv : v ∉ vertexInterior G (S : Set V)) : sitePhi G p S v = 1 := by
  classical rw [sitePhi_def, ite_eq_right_iff]; exact fun h ↦ absurd h hv

/-- `sitePhi G p S v` is nonnegative for all $p$, $S$, and $v$. -/
theorem sitePhi_nonneg (G : SimpleGraph V) [G.LocallyFinite] (p : unitInterval) (S : Finset V)
    (v : V) : 0 ≤ sitePhi G p S v := by
  rw [sitePhi_def]; split_ifs
  · exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  · exact zero_le_one

/-- `sitePhi G p S v` is monotone in $p \in [0, 1]$. -/
theorem sitePhi_mono (G : SimpleGraph V) [G.LocallyFinite] {p q : unitInterval} (hpq : p ≤ q)
    (S : Finset V) (v : V) : sitePhi G p S v ≤ sitePhi G q S v := by
  by_cases hv : v ∈ vertexInterior G (S : Set V)
  · rw [sitePhi_of_mem_vertexInterior p hv, sitePhi_of_mem_vertexInterior q hv]
    exact Finset.sum_le_sum fun _ _ ↦ siteMeasure_real_mono_of_finite_support G hpq
      (S.finite_toSet.subset (vertexInterior_subset G _))
      (isUpperSet_siteSubgraphReachSetEvent G _ v _)
      fun _ _ h ↦ mem_siteSubgraphReachSetEvent_congr h
  · rw [sitePhi_of_notMem_vertexInterior p hv, sitePhi_of_notMem_vertexInterior q hv]

/-- At $p = 0$, `sitePhi G 0 S v = 0` whenever $v \in S^\circ$. -/
theorem sitePhi_zero_of_mem_vertexInterior {G : SimpleGraph V} [G.LocallyFinite] {S : Finset V}
    {v : V} (hv : v ∈ vertexInterior G (S : Set V)) : sitePhi G 0 S v = 0 := by
  rw [sitePhi_of_mem_vertexInterior 0 hv]
  exact Finset.sum_eq_zero fun _ _ ↦ siteMeasure_zero_real_eq_zero_of_subset
    fun _ ⟨_, _, w, hw⟩ ↦ (hw v w.start_mem_support).2

/-- Exhaustion of `siteSubgraphReachSetEvent G U u B` by intersections with finite metric balls
`graphBallFinset G u n` on any locally finite graph $G$. -/
theorem iUnion_siteSubgraphReachSetEvent_inter_graphBallFinset (G : SimpleGraph V)
    [G.LocallyFinite] (U : Set V) (u : V) (B : Set V) :
    (⋃ n : ℕ, siteSubgraphReachSetEvent G (U ∩ (graphBallFinset G u n : Set V)) u B) =
      siteSubgraphReachSetEvent G U u B := by
  classical
  ext ω; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨_, hω⟩ ↦ siteSubgraphReachSetEvent_mono G Set.inter_subset_left Set.Subset.rfl u hω,
    fun ⟨x, hxB, w, hw⟩ ↦ ⟨w.length, x, hxB, w, fun z hz ↦ ⟨⟨(hw z hz).1, ?_⟩, (hw z hz).2⟩⟩⟩
  exact Finset.mem_coe.mpr (mem_graphBallFinset_iff_exists_walk.mpr
    ⟨w.takeUntil z hz, w.length_takeUntil_le_length hz⟩)

/-- Extended-real boundary functional $\varphi_p^v(S) \in [0, \infty]$ for arbitrary $S \subseteq
V$. -/
noncomputable def sitePhiENNReal (G : SimpleGraph V) (p : unitInterval) (S : Set V) (v : V) :
    ℝ≥0∞ := by
  classical exact if v ∈ vertexInterior G S then ∑' y : ↥(setInternalBoundary G S),
    G.siteMeasure p (siteSubgraphReachSetEvent G (vertexInterior G S) v (G.neighborSet y.1)) else 1

/-- Definitional expansion of `sitePhiENNReal`. -/
theorem sitePhiENNReal_def (G : SimpleGraph V) (p : unitInterval) (S : Set V) (v : V) :
    sitePhiENNReal G p S v = @ite ℝ≥0∞ (v ∈ vertexInterior G S) (Classical.propDecidable _)
      (∑' y : ↥(setInternalBoundary G S),
        G.siteMeasure p (siteSubgraphReachSetEvent G (vertexInterior G S) v (G.neighborSet y.1)))
      1 := rfl

/-- Evaluation of `sitePhiENNReal G p S v` when $v \in S^\circ$. -/
theorem sitePhiENNReal_of_mem_vertexInterior {G : SimpleGraph V} (p : unitInterval) {S : Set V}
    {v : V} (hv : v ∈ vertexInterior G S) :
    sitePhiENNReal G p S v = ∑' y : ↥(setInternalBoundary G S),
      G.siteMeasure p (siteSubgraphReachSetEvent G (vertexInterior G S) v (G.neighborSet y.1)) := by
  classical rw [sitePhiENNReal_def, ite_eq_left_iff]; exact fun h ↦ absurd hv h

/-- Evaluation of `sitePhiENNReal G p S v` when $v \notin S^\circ$. -/
theorem sitePhiENNReal_of_notMem_vertexInterior {G : SimpleGraph V} (p : unitInterval) {S : Set V}
    {v : V} (hv : v ∉ vertexInterior G S) : sitePhiENNReal G p S v = 1 := by
  classical rw [sitePhiENNReal_def, ite_eq_right_iff]; exact fun h ↦ absurd h hv

/-- Compatibility of `sitePhiENNReal` on a coerced finite set `(S : Set V)` with `sitePhi`. -/
theorem sitePhiENNReal_coe_finset (G : SimpleGraph V) [G.LocallyFinite] (p : unitInterval)
    (S : Finset V) (v : V) :
    sitePhiENNReal G p (S : Set V) v = ENNReal.ofReal (sitePhi G p S v) := by
  by_cases hv : v ∈ vertexInterior G (S : Set V)
  · rw [sitePhiENNReal_of_mem_vertexInterior p hv, sitePhi_of_mem_vertexInterior p hv,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg,
      ← coe_finiteInternalBoundary_eq_setInternalBoundary S]
    erw [Finset.tsum_subtype (finiteInternalBoundary G S) fun y ↦
      G.siteMeasure p
        (siteSubgraphReachSetEvent G (vertexInterior G (S : Set V)) v (G.neighborSet y))]
    exact Finset.sum_congr rfl fun _ _ ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  · rw [sitePhiENNReal_of_notMem_vertexInterior p hv, sitePhi_of_notMem_vertexInterior p hv,
      ENNReal.ofReal_one]

/-- Real projection `(sitePhiENNReal G p (S : Set V) v).toReal` recovers `sitePhi G p S v`. -/
@[simp] theorem toReal_sitePhiENNReal_coe_finset (G : SimpleGraph V) [G.LocallyFinite]
    (p : unitInterval) (S : Finset V) (v : V) :
    (sitePhiENNReal G p (S : Set V) v).toReal = sitePhi G p S v := by
  rw [sitePhiENNReal_coe_finset, ENNReal.toReal_ofReal (sitePhi_nonneg G p S v)]

/-- For any finite subset $S$, `sitePhiENNReal G p (S : Set V) v` is finite (`≠ ⊤`). -/
theorem sitePhiENNReal_coe_finset_ne_top (G : SimpleGraph V) [G.LocallyFinite] (p : unitInterval)
    (S : Finset V) (v : V) : sitePhiENNReal G p (S : Set V) v ≠ ⊤ :=
  sitePhiENNReal_coe_finset G p S v ▸ ENNReal.ofReal_ne_top

/-- `sitePhiENNReal G p S v` is monotone in $p \in [0, 1]$ for arbitrary $S \subseteq V$. -/
theorem sitePhiENNReal_mono (G : SimpleGraph V) [G.LocallyFinite] {p q : unitInterval}
    (hpq : p ≤ q) (S : Set V) (v : V) : sitePhiENNReal G p S v ≤ sitePhiENNReal G q S v := by
  by_cases hv : v ∈ vertexInterior G S
  · rw [sitePhiENNReal_of_mem_vertexInterior p hv, sitePhiENNReal_of_mem_vertexInterior q hv]
    refine tsum_le_tsum fun y ↦ ?_
    let E : ℕ → Set (V → Bool) := fun n ↦ siteSubgraphReachSetEvent G
      (vertexInterior G S ∩ (graphBallFinset G v n : Set V)) v (G.neighborSet y.1)
    have hm : Monotone E := fun _ _ hmn ↦ siteSubgraphReachSetEvent_mono G
      (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr (graphBallFinset_mono G v hmn)))
      Set.Subset.rfl v
    rw [← iUnion_siteSubgraphReachSetEvent_inter_graphBallFinset G (vertexInterior G S) v _]
    refine le_of_tendsto_of_tendsto (tendsto_measure_iUnion_atTop hm)
      (tendsto_measure_iUnion_atTop hm) (Eventually.of_forall fun n ↦ ?_)
    change G.siteMeasure p (E n) ≤ G.siteMeasure q (E n)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (G.siteMeasure p) (E n)),
      ← ENNReal.ofReal_toReal (measure_ne_top (G.siteMeasure q) (E n)),
      ← measureReal_def, ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal (siteMeasure_real_mono_of_finite_support G hpq
      ((graphBallFinset G v n).finite_toSet.subset Set.inter_subset_right)
      (isUpperSet_siteSubgraphReachSetEvent G _ v _) fun _ _ ↦ mem_siteSubgraphReachSetEvent_congr)
  · rw [sitePhiENNReal_of_notMem_vertexInterior p hv, sitePhiENNReal_of_notMem_vertexInterior q hv]

/-- At $p = 0$, `sitePhiENNReal G 0 S v = 0` for any $S \subseteq V$ with $v \in S^\circ$. -/
theorem sitePhiENNReal_zero_of_mem_vertexInterior {G : SimpleGraph V} {S : Set V} {v : V}
    (hv : v ∈ vertexInterior G S) : sitePhiENNReal G 0 S v = 0 := by
  rw [sitePhiENNReal_of_mem_vertexInterior 0 hv]; refine tsum_eq_zero_iff.mpr fun y ↦ ?_
  have hr0 := siteMeasure_zero_real_eq_zero_of_subset (G := G) (v := v)
    (E := siteSubgraphReachSetEvent G (vertexInterior G S) v (G.neighborSet y.1))
    fun _ ⟨_, _, w, hw⟩ ↦ (hw v w.start_mem_support).2
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hr0
  exact hr0.resolve_right (measure_ne_top _ _)

/-! ### 4. Vertex Cutsets Separating Infinity, Vertex-Independence, and Lower Bound -/

/-- A subset $K \subseteq V$ is a vertex cutset separating $x$ from $\infty$ in $G$ if every ray
in $G$ starting at $x$ visits at least one vertex of $K$. -/
def IsVertexCutsetSeparatingInfinity (G : SimpleGraph V) (x : V) (K : Set V) : Prop :=
  ∀ r : ℕ → V, G.IsRay r → r 0 = x → ∃ n : ℕ, r n ∈ K

/-- Definitional expansion of `IsVertexCutsetSeparatingInfinity`. -/
theorem isVertexCutsetSeparatingInfinity_def (G : SimpleGraph V) (x : V) (K : Set V) :
    IsVertexCutsetSeparatingInfinity G x K =
      (∀ r : ℕ → V, G.IsRay r → r 0 = x → ∃ n : ℕ, r n ∈ K) := rfl

/-- Unfolding equivalence for `IsVertexCutsetSeparatingInfinity`. -/
@[simp, grind =] theorem isVertexCutsetSeparatingInfinity_iff {G : SimpleGraph V} {x : V}
    {K : Set V} :
    IsVertexCutsetSeparatingInfinity G x K ↔
      ∀ r : ℕ → V, G.IsRay r → r 0 = x → ∃ n : ℕ, r n ∈ K := Iff.rfl

/-- The singleton `{x}` separates $x$ from $\infty$. -/
theorem isVertexCutsetSeparatingInfinity_singleton_self (G : SimpleGraph V) (x : V) :
    IsVertexCutsetSeparatingInfinity G x {x} :=
  fun _ _ hr0 ↦ ⟨0, Set.mem_singleton_iff.mpr hr0⟩

/-- The full vertex set `Set.univ` separates $x$ from $\infty$. -/
theorem isVertexCutsetSeparatingInfinity_univ (G : SimpleGraph V) (x : V) :
    IsVertexCutsetSeparatingInfinity G x Set.univ := fun _ _ _ ↦ ⟨0, trivial⟩

/-- For any finite vertex set $S$ with $x \in S$, `finiteInternalBoundary G S` separates $x$ from
$\infty$. -/
theorem isVertexCutsetSeparatingInfinity_finiteInternalBoundary {G : SimpleGraph V}
    [G.LocallyFinite] {S : Finset V} {x : V} (hx : x ∈ S) :
    IsVertexCutsetSeparatingInfinity G x (finiteInternalBoundary G S : Set V) := by
  classical
  intro r hr hr0
  obtain ⟨N, hN⟩ := Ray.eventually_notMem_of_finite ⟨r, hr⟩ S.finite_toSet
  have hex : ∃ k : ℕ, r k ∉ (S : Set V) := ⟨N, hN N le_rfl⟩
  let m : ℕ := Nat.find hex
  have hm_not : r m ∉ (S : Set V) := Nat.find_spec hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hm_not (hm0 ▸ hr0.symm ▸ hx)
  exact ⟨m - 1, Finset.mem_coe.mpr (mem_finiteInternalBoundary.mpr
    ⟨Finset.mem_coe.mp (not_not.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))),
      r m, by simpa only [Nat.sub_add_cancel hm_pos] using hr.2 (m - 1), hm_not⟩)⟩

/-- Open-arm event $A(x, v, K)$ that $x$ is connected to $v$ by a simple open path avoiding
$K \setminus \{v\}$. -/
def vertexCutArmEvent (G : SimpleGraph V) (x : V) (K : Set V) (v : V) : Set (V → Bool) :=
  {ω | ∃ w : G.Walk x v, w.IsPath ∧ ∀ z ∈ w.support, ω z = true ∧ (z ∈ K → z = v)}

/-- Definitional expansion of `vertexCutArmEvent`. -/
theorem vertexCutArmEvent_def (G : SimpleGraph V) (x : V) (K : Set V) (v : V) :
    vertexCutArmEvent G x K v =
      {ω | ∃ w : G.Walk x v, w.IsPath ∧ ∀ z ∈ w.support, ω z = true ∧ (z ∈ K → z = v)} := rfl

/-- Membership characterization for `vertexCutArmEvent`. -/
@[simp, grind =] theorem mem_vertexCutArmEvent {G : SimpleGraph V} {x : V} {K : Set V} {v : V}
    {ω : V → Bool} :
    ω ∈ vertexCutArmEvent G x K v ↔
      ∃ w : G.Walk x v, w.IsPath ∧ ∀ z ∈ w.support, ω z = true ∧ (z ∈ K → z = v) := Iff.rfl

/-- Unrestricted-walk characterization of `vertexCutArmEvent` via loop-erasure `Walk.bypass`. -/
theorem mem_vertexCutArmEvent_iff_exists_walk {G : SimpleGraph V} {x : V} {K : Set V} {v : V}
    {ω : V → Bool} :
    ω ∈ vertexCutArmEvent G x K v ↔
      ∃ w : G.Walk x v, ∀ z ∈ w.support, ω z = true ∧ (z ∈ K → z = v) := by
  classical
  exact ⟨fun ⟨w, _, hw⟩ ↦ ⟨w, hw⟩, fun ⟨w, hw⟩ ↦ ⟨w.bypass, w.bypass_isPath,
    fun z hz ↦ hw z (w.support_bypass_subset_support hz)⟩⟩

/-- Identification of `vertexCutArmEvent` with `siteSubgraphConnEvent` on $K^c \cup \{v\}$. -/
theorem vertexCutArmEvent_eq_siteSubgraphConnEvent (G : SimpleGraph V) (x : V) (K : Set V)
    (v : V) : vertexCutArmEvent G x K v = siteSubgraphConnEvent G (insert v Kᶜ) x v := by
  ext ω; rw [mem_vertexCutArmEvent_iff_exists_walk, mem_siteSubgraphConnEvent]
  exact exists_congr fun _ ↦ forall₂_congr fun _ _ ↦ by
    simp only [Set.mem_insert_iff, Set.mem_compl_iff]; tauto

/-- `vertexCutArmEvent` is an increasing event. -/
theorem isUpperSet_vertexCutArmEvent (G : SimpleGraph V) (x : V) (K : Set V) (v : V) :
    IsUpperSet (vertexCutArmEvent G x K v) := by
  rw [vertexCutArmEvent_eq_siteSubgraphConnEvent]
  exact isUpperSet_siteSubgraphConnEvent G _ x v

/-- Over a countable vertex type $V$, `vertexCutArmEvent G x K v` is measurable. -/
theorem measurableSet_vertexCutArmEvent [Countable V] (G : SimpleGraph V) (x : V) (K : Set V)
    (v : V) : MeasurableSet (vertexCutArmEvent G x K v) := by
  rw [vertexCutArmEvent_eq_siteSubgraphConnEvent]
  exact measurableSet_siteSubgraphConnEvent G _ x v

private def walkClosedSubgraph {G G' : SimpleGraph V} (hle : G' ≤ G) (C : Set V) : G.Subgraph where
  verts := C
  Adj u v := u ∈ C ∧ v ∈ C ∧ G'.Adj u v
  adj_sub h := hle h.2.2
  edge_vert h := h.1
  symm := ⟨fun _ _ ⟨hu, hv, hadj⟩ ↦ ⟨hv, hu, hadj.symm⟩⟩

private lemma connected_walkClosedSubgraph {G G' : SimpleGraph V} (hle : G' ≤ G) {C : Set V}
    {x : V} (hxC : x ∈ C) (hreach : ∀ u ∈ C, ∃ p : G'.Walk x u, ∀ z ∈ p.support, z ∈ C) :
    (walkClosedSubgraph hle C).Connected := by
  let H := walkClosedSubgraph hle C
  have hrec : ∀ {a b : V} (p : G'.Walk a b) (ha : a ∈ C) (hb : b ∈ C),
      (∀ z ∈ p.support, z ∈ C) → H.coe.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p; induction p with
    | nil => intro _ _ _; exact .refl _
    | @cons _ d _ hadj rest ih =>
      intro ha hb hp
      have hd : d ∈ C :=
        hp d (Walk.support_cons hadj rest ▸ List.mem_cons_of_mem _ rest.start_mem_support)
      exact (show H.coe.Adj ⟨_, ha⟩ ⟨d, hd⟩ from ⟨ha, hd, hadj⟩).reachable.trans
        (ih hd hb fun z hz ↦ hp z (Walk.support_cons hadj rest ▸ List.mem_cons_of_mem _ hz))
  refine Subgraph.connected_iff'.mpr ((connected_iff H.coe).mpr ⟨fun ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ?_,
    ⟨⟨x, hxC⟩⟩⟩)
  obtain ⟨p₁, hp₁⟩ := hreach u₁ hu₁; obtain ⟨p₂, hp₂⟩ := hreach u₂ hu₂
  exact (hrec p₁ hxC hu₁ hp₁).symm.trans (hrec p₂ hxC hu₂ hp₂)

private lemma finite_avoiding_component_of_cutset {G : SimpleGraph V} [G.LocallyFinite] {x : V}
    {K : Set V} (hK : IsVertexCutsetSeparatingInfinity G x K) (hx : x ∉ K) :
    {u : V | ∃ p : G.Walk x u, ∀ z ∈ p.support, z ∉ K}.Finite := by
  classical
  let C : Set V := {u : V | ∃ p : G.Walk x u, ∀ z ∈ p.support, z ∉ K}
  have hxC : x ∈ C := ⟨Walk.nil, fun z hz ↦ by
    rw [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hx⟩
  have hH_conn := connected_walkClosedSubgraph (le_refl G) hxC fun u ⟨p, hp⟩ ↦
    ⟨p, fun z hz ↦ ⟨p.takeUntil z hz, fun w hw ↦ hp w (p.support_takeUntil_subset_support hz hw)⟩⟩
  by_contra hinf
  obtain ⟨r, hr, hr0, hr_verts, _⟩ := exists_subgraph_isRay_zero_eq hH_conn hinf hxC
  obtain ⟨n, hrn⟩ := hK r hr hr0; obtain ⟨p, hp⟩ := hr_verts n
  exact hp (r n) p.end_mem_support hrn

/-- For any vertex cutset $K$ separating $x$ from $\infty$ in a locally finite graph $G$, only
finitely many $v \in K$ have a nonempty open-arm event $A(x, v, K)$. -/
theorem finite_support_vertexCutArmEvent {G : SimpleGraph V} [G.LocallyFinite] {x : V} {K : Set V}
    (hK : IsVertexCutsetSeparatingInfinity G x K) :
    {v : K | (vertexCutArmEvent G x K v.1).Nonempty}.Finite := by
  by_cases hx : x ∈ K
  · exact (Set.finite_singleton (⟨x, hx⟩ : K)).subset fun _ ⟨_, w, _, hw⟩ ↦
      Subtype.ext ((hw x w.start_mem_support).2 hx).symm
  · let C : Set V := {u : V | ∃ p : G.Walk x u, ∀ z ∈ p.support, z ∉ K}
    have hN_fin := (finite_avoiding_component_of_cutset hK hx).biUnion
      fun u _ ↦ Set.toFinite (G.neighborSet u)
    refine (hN_fin.subset ?_).of_finite_image Subtype.val_injective.injOn
    rintro _ ⟨⟨v, hvK⟩, ⟨_, w, hw_path, hw⟩, rfl⟩
    obtain ⟨u, q, hadj, rfl⟩ := exists_eq_concat_of_not_nil w fun hn ↦ hx (Walk.Nil.eq hn ▸ hvK)
    have hnd := hw_path.support_nodup; rw [Walk.support_concat, List.nodup_append] at hnd
    exact Set.mem_biUnion ⟨q, fun z hz hzK ↦ hnd.2.2 z hz v (List.mem_singleton_self v)
      ((hw z (Walk.support_concat q hadj ▸ List.mem_append_left _ hz)).2 hzK)⟩ hadj

/-- For any vertex cutset $K$ separating $x$ from $\infty$ in a locally finite graph $G$,
$v \mapsto \mathbb{P}_p(A(x, v, K))$ ($v \in K$) is summable. -/
theorem summable_vertexCutArmEvent {G : SimpleGraph V} [G.LocallyFinite] (p : unitInterval)
    {x : V} {K : Set V} (hK : IsVertexCutsetSeparatingInfinity G x K) :
    Summable (fun v : K ↦ (G.siteMeasure p).real (vertexCutArmEvent G x K v.1)) := by
  classical
  refine summable_of_ne_finset_zero (s := (finite_support_vertexCutArmEvent hK).toFinset)
    fun v hvF ↦ ?_
  rw [Set.Finite.mem_toFinset] at hvF; simp [Set.not_nonempty_iff_eq_empty.mp hvF]

/-- Expected number of first-hit open cutset vertices $\sum_{v \in K} \mathbb{P}_p(A(x, v, K))$. -/
noncomputable def vertexCutSum (G : SimpleGraph V) (p : unitInterval) (x : V) (K : Set V) : ℝ :=
  ∑' v : K, (G.siteMeasure p).real (vertexCutArmEvent G x K v.1)

/-- Definitional expansion of `vertexCutSum`. -/
theorem vertexCutSum_def (G : SimpleGraph V) (p : unitInterval) (x : V) (K : Set V) :
    vertexCutSum G p x K = ∑' v : K, (G.siteMeasure p).real (vertexCutArmEvent G x K v.1) := rfl

/-- `vertexCutSum` is nonnegative. -/
theorem vertexCutSum_nonneg (G : SimpleGraph V) (p : unitInterval) (x : V) (K : Set V) :
    0 ≤ vertexCutSum G p x K := tsum_nonneg fun _ ↦ measureReal_nonneg

/-- At $p = 0$, `vertexCutSum G 0 x K = 0` for every vertex set $K$. -/
@[simp] theorem vertexCutSum_zero (G : SimpleGraph V) (x : V) (K : Set V) :
    vertexCutSum G 0 x K = 0 := by
  rw [vertexCutSum_def]
  have h0 : ∀ v : K, (G.siteMeasure 0).real (vertexCutArmEvent G x K v.1) = 0 := fun _ ↦
    siteMeasure_zero_real_eq_zero_of_subset fun _ ⟨w, _, hw⟩ ↦ (hw x w.start_mem_support).1
  simp [h0]

/-- When $K$ is coerced from a `Finset V`, `vertexCutSum` equals the finite sum over $F$. -/
theorem vertexCutSum_coe_finset (G : SimpleGraph V) (p : unitInterval) (x : V) (F : Finset V) :
    vertexCutSum G p x (F : Set V) =
      ∑ v ∈ F, (G.siteMeasure p).real (vertexCutArmEvent G x (F : Set V) v) :=
  Finset.tsum_subtype F fun v ↦ (G.siteMeasure p).real (vertexCutArmEvent G x (F : Set V) v)

/-- Monotonicity of `vertexCutSum` in $p \in [0, 1]$ for any vertex cutset $K$ separating $x$ from
$\infty$ in a locally finite graph. -/
theorem vertexCutSum_mono {G : SimpleGraph V} [G.LocallyFinite] {p q : unitInterval} (hpq : p ≤ q)
    {x : V} {K : Set V} (hK : IsVertexCutsetSeparatingInfinity G x K) :
    vertexCutSum G p x K ≤ vertexCutSum G q x K := by
  rw [vertexCutSum_def, vertexCutSum_def]
  refine (summable_vertexCutArmEvent p hK).tsum_le_tsum (fun v ↦ ?_)
    (summable_vertexCutArmEvent q hK)
  by_cases hx : x ∈ K
  · by_cases hvx : v.1 = x
    · have heq : vertexCutArmEvent G x K v.1 = {ω : V → Bool | ω x = true} := by
        rw [hvx]; ext ω; exact ⟨fun ⟨w, _, hw⟩ ↦ (hw x w.start_mem_support).1, fun hω ↦
          ⟨.nil, .nil, fun z hz ↦ by
            rw [Walk.support_nil, List.mem_singleton] at hz; exact ⟨hz ▸ hω, fun _ ↦ hz⟩⟩⟩
      rw [heq, G.siteMeasure_def, G.siteMeasure_def, bernoulliHomMeasure_def,
        bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true,
        bernoulliProdMeasure_real_eval_true]; exact hpq
    · have hemp : vertexCutArmEvent G x K v.1 = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨w, _, hw⟩ ↦ hvx ((hw x w.start_mem_support).2 hx).symm
      simp [hemp]
  · let C : Set V := {u : V | ∃ r : G.Walk x u, ∀ z ∈ r.support, z ∉ K}
    refine siteMeasure_real_mono_of_finite_support G hpq
      ((finite_avoiding_component_of_cutset hK hx).insert v.1)
      (isUpperSet_vertexCutArmEvent G x K v.1) fun ω₁ ω₂ hEq ↦ ?_
    have hsupp : ∀ {w : G.Walk x v.1}, w.IsPath →
        (∀ z ∈ w.support, z ∈ K → z = v.1) → ∀ z ∈ w.support, z ∈ insert v.1 C := by
      classical
      intro w hwp hw z hz; by_cases hzv : z = v.1
      · exact hzv ▸ Set.mem_insert v.1 C
      · refine Set.mem_insert_of_mem v.1 ⟨w.takeUntil z hz, fun u hu huK ↦ ?_⟩
        have huv : u = v.1 := hw u (w.support_takeUntil_subset_support hz hu) huK
        have hlt := w.length_takeUntil_lt_length hz hzv
        obtain ⟨i, hi_eq, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hu
        rw [w.getVert_takeUntil hz hi_le] at hi_eq
        have := hwp.getVert_injOn (show i ≤ w.length from hi_le.trans hlt.le)
          (show w.length ≤ w.length from le_rfl) (hi_eq.trans (huv.trans w.getVert_length.symm))
        omega
    exact ⟨fun ⟨w, hwp, hw⟩ ↦ ⟨w, hwp, fun z hz ↦
        ⟨(hEq z (hsupp hwp (fun u hu ↦ (hw u hu).2) z hz)).symm.trans (hw z hz).1, (hw z hz).2⟩⟩,
      fun ⟨w, hwp, hw⟩ ↦ ⟨w, hwp, fun z hz ↦
        ⟨(hEq z (hsupp hwp (fun u hu ↦ (hw u hu).2) z hz)).trans (hw z hz).1, (hw z hz).2⟩⟩⟩

/-- For any finite vertex set $S$ containing $x$, `vertexCutSum` across `finiteInternalBoundary G S`
is bounded above by `sitePhi G p S x`. -/
theorem vertexCutSum_finiteInternalBoundary_le_sitePhi {G : SimpleGraph V} [G.LocallyFinite]
    (p : unitInterval) {S : Finset V} {x : V} (hx : x ∈ S) :
    vertexCutSum G p x (finiteInternalBoundary G S : Set V) ≤ sitePhi G p S x := by
  rw [vertexCutSum_coe_finset]
  by_cases hxi : x ∈ vertexInterior G (S : Set V)
  · rw [sitePhi_of_mem_vertexInterior p hxi]
    refine Finset.sum_le_sum fun y hy ↦ measureReal_mono (fun ω ⟨w, hw_path, hw⟩ ↦ ?_)
      (measure_ne_top _ _)
    have hy_not : y ∉ vertexInterior G (S : Set V) :=
      (mem_sdiff_vertexInterior_iff_mem_finiteInternalBoundary.mpr hy).2
    have hpre_int : ∀ k < w.length, w.getVert k ∈ vertexInterior G (S : Set V) := fun k hk ↦ by
      induction k with
      | zero => simpa only [w.getVert_zero] using hxi
      | succ k ih =>
        have hmemS := (ih (Nat.lt_of_succ_lt hk)).2 _ (w.adj_getVert_succ (Nat.lt_of_succ_lt hk))
        by_contra hnot
        have heq_y := (hw _ (w.getVert_mem_support (k + 1))).2 (Finset.mem_coe.mpr
          (mem_sdiff_vertexInterior_iff_mem_finiteInternalBoundary.mp ⟨hmemS, hnot⟩))
        have := hw_path.getVert_injOn (show k + 1 ≤ w.length from hk.le)
          (show w.length ≤ w.length from le_rfl) (heq_y.trans w.getVert_length.symm)
        omega
    obtain ⟨u, q, hadj, rfl⟩ := exists_eq_concat_of_not_nil w fun hn ↦ hy_not (Walk.Nil.eq hn ▸ hxi)
    refine ⟨u, hadj.symm, q, fun z hz ↦ ?_⟩
    obtain ⟨k, rfl, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    have hgk : (q.concat hadj).getVert k = q.getVert k := by
      rw [Walk.concat_eq_append, Walk.getVert_append]; split_ifs with hlt
      · rfl
      · have hk_eq : k = q.length := by omega
        subst hk_eq; simp [q.getVert_length]
    rw [← hgk]
    exact ⟨hpre_int k (by simp [Walk.length_concat]; omega),
      (hw _ ((q.concat hadj).getVert_mem_support k)).1⟩
  · rw [sitePhi_of_notMem_vertexInterior p hxi]
    have hxB := mem_sdiff_vertexInterior_iff_mem_finiteInternalBoundary.mp ⟨hx, hxi⟩
    classical
    rw [Finset.sum_eq_single x (fun y _ hyx ↦ ?_) (fun h ↦ absurd hxB h)]
    · exact measureReal_le_one
    · have hemp : vertexCutArmEvent G x (finiteInternalBoundary G S : Set V) y = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ ⟨w, _, hw⟩ ↦
          hyx ((hw x w.start_mem_support).2 hxB).symm
      simp [hemp]

/-- Vertex-cut critical probability
$p_{\mathrm{cut}, V}'(G, x) := \sup\bigl\{p \in [0, 1] \;\big|\; \inf_K \sum_{v \in K}
\mathbb{P}_p(A(x, v, K)) = 0\bigr\}$. -/
noncomputable def vertexCutCritProb (G : SimpleGraph V) (x : V) : ℝ :=
  sSup ((Subtype.val : unitInterval → ℝ) ''
    {p : unitInterval |
      sInf (vertexCutSum G p x '' {K : Set V | IsVertexCutsetSeparatingInfinity G x K}) = 0})

/-- Definitional expansion of `vertexCutCritProb`. -/
theorem vertexCutCritProb_def (G : SimpleGraph V) (x : V) :
    vertexCutCritProb G x = sSup ((Subtype.val : unitInterval → ℝ) ''
      {p : unitInterval |
        sInf (vertexCutSum G p x '' {K : Set V | IsVertexCutsetSeparatingInfinity G x K}) = 0}) :=
  rfl

/-- The family of vertex cutsets separating $x$ from $\infty$ is nonempty (containing `{x}`). -/
theorem nonempty_isVertexCutsetSeparatingInfinity (G : SimpleGraph V) (x : V) :
    {K : Set V | IsVertexCutsetSeparatingInfinity G x K}.Nonempty :=
  ⟨{x}, isVertexCutsetSeparatingInfinity_singleton_self G x⟩

/-- The image of `vertexCutSum G p x` over vertex cutsets is bounded below by $0$. -/
theorem bddBelow_image_vertexCutSum (G : SimpleGraph V) (p : unitInterval) (x : V) :
    BddBelow (vertexCutSum G p x '' {K : Set V | IsVertexCutsetSeparatingInfinity G x K}) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact vertexCutSum_nonneg G p x _⟩

/-- The infimum of `vertexCutSum G p x` over all vertex cutsets separating $x$ from $\infty$ is
nonnegative. -/
theorem sInf_vertexCutSum_nonneg (G : SimpleGraph V) (p : unitInterval) (x : V) :
    0 ≤ sInf (vertexCutSum G p x '' {K : Set V | IsVertexCutsetSeparatingInfinity G x K}) :=
  le_csInf ((nonempty_isVertexCutsetSeparatingInfinity G x).image _)
    (by rintro _ ⟨_, _, rfl⟩; exact vertexCutSum_nonneg G p x _)

/-- The parameter set in `vertexCutCritProb G x` is nonempty (containing $0$). -/
theorem nonempty_vertexCutSum_eq_zero (G : SimpleGraph V) (x : V) :
    {p : unitInterval |
      sInf (vertexCutSum G p x ''
        {K : Set V | IsVertexCutsetSeparatingInfinity G x K}) = 0}.Nonempty :=
  ⟨0, le_antisymm ((csInf_le (bddBelow_image_vertexCutSum G 0 x)
      ⟨{x}, isVertexCutsetSeparatingInfinity_singleton_self G x, rfl⟩).trans
      (vertexCutSum_zero G x {x}).le) (sInf_vertexCutSum_nonneg G 0 x)⟩

/-- The parameter set in `vertexCutCritProb G x` is bounded above by $1$. -/
theorem bddAbove_image_vertexCutSum_eq_zero (G : SimpleGraph V) (x : V) :
    BddAbove ((Subtype.val : unitInterval → ℝ) ''
      {p : unitInterval |
        sInf (vertexCutSum G p x '' {K : Set V | IsVertexCutsetSeparatingInfinity G x K}) = 0}) :=
  bddAbove_Icc.mono (Subtype.coe_image_subset _ _)

/-- For every graph $G$ and vertex $x$, `vertexCutCritProb G x ∈ [0, 1]`. -/
theorem vertexCutCritProb_mem_Icc (G : SimpleGraph V) (x : V) :
    vertexCutCritProb G x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [vertexCutCritProb_def]; obtain ⟨p₀, hp₀⟩ := nonempty_vertexCutSum_eq_zero G x
  exact ⟨p₀.2.1.trans (le_csSup (bddAbove_image_vertexCutSum_eq_zero G x) ⟨p₀, hp₀, rfl⟩),
    csSup_le ⟨(p₀ : ℝ), p₀, hp₀, rfl⟩ (by rintro _ ⟨q, _, rfl⟩; exact q.2.2)⟩

private lemma sInf_vertexCutSum_eq_zero_imp {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) (p : unitInterval) (x y : V)
    (hy0 : sInf (vertexCutSum G p y '' {K : Set V | IsVertexCutsetSeparatingInfinity G y K}) = 0) :
    sInf (vertexCutSum G p x '' {K : Set V | IsVertexCutsetSeparatingInfinity G x K}) = 0 := by
  by_cases hp0 : p = 0
  · subst hp0
    exact (nonempty_vertexCutSum_eq_zero G x).elim fun _ _ ↦ le_antisymm
      ((csInf_le (bddBelow_image_vertexCutSum G 0 x)
        ⟨{x}, isVertexCutsetSeparatingInfinity_singleton_self G x, rfl⟩).trans
        (vertexCutSum_zero G x {x}).le) (sInf_vertexCutSum_nonneg G 0 x)
  · classical
    have : Countable V := countable_of_connected_locallyFinite hG
    have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 fun h0 ↦ hp0 (Subtype.ext h0.symm)
    let P : G.Walk x y := (hG x y).some.bypass
    have hP : P.IsPath := Walk.bypass_isPath _
    have hPM_pos : 0 < (p : ℝ) ^ (P.length + 1) := pow_pos hp_pos (P.length + 1)
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (sInf_vertexCutSum_nonneg G p x)
    rw [zero_add]
    obtain ⟨_, ⟨K, hKy, rfl⟩, hsum_lt⟩ :=
      exists_lt_of_csInf_lt ((nonempty_isVertexCutsetSeparatingInfinity G y).image _)
        (hy0.symm ▸ lt_min hPM_pos (mul_pos hPM_pos hε))
    have hdisj_ball : ∀ u ∈ graphBallFinset G y P.length, u ∉ K := fun u₀ hu₀_ball hu₀K ↦ by
      have hex_k : ∃ k : ℕ, ∃ u ∈ K, G.dist y u = k := ⟨G.dist y u₀, u₀, hu₀K, rfl⟩
      obtain ⟨v₀, hv₀K, hv₀_dist⟩ := Nat.find_spec hex_k
      have hk₀_le : Nat.find hex_k ≤ P.length := (Nat.find_min' hex_k ⟨u₀, hu₀K, rfl⟩).trans
        ((mem_graphBallFinset_iff_dist_le hG).mp hu₀_ball)
      obtain ⟨Q, hQ_path, hQ_len⟩ := (hG y v₀).exists_path_of_dist
      have hprob_ge : (p : ℝ) ^ (Nat.find hex_k + 1) ≤
          (G.siteMeasure p).real (vertexCutArmEvent G y K v₀) := by
        rw [← hv₀_dist, ← hQ_len]
        refine pow_length_succ_le_siteMeasure_real p hQ_path fun ω hω ↦ ⟨Q, hQ_path, fun z hz ↦ ?_⟩
        refine ⟨hω z hz, fun hzK ↦ by_contra fun hzv₀ ↦ Nat.find_min hex_k ?_ ⟨z, hzK, rfl⟩⟩
        exact (G.dist_le (Q.takeUntil z hz)).trans_lt
          (by rw [← hv₀_dist, ← hQ_len]; exact Q.length_takeUntil_lt_length hz hzv₀)
      have hpow_le := pow_le_pow_of_le_one p.2.1 p.2.2 (Nat.add_le_add_right hk₀_le 1)
      have hterm_le :=
        (summable_vertexCutArmEvent p hKy).le_tsum (⟨v₀, hv₀K⟩ : K) fun _ _ ↦ measureReal_nonneg
      rw [← vertexCutSum_def] at hterm_le; dsimp only at hterm_le
      linarith [min_le_left ((p : ℝ) ^ (P.length + 1)) ((p : ℝ) ^ (P.length + 1) * ε)]
    have hP_avoid : ∀ z ∈ P.support, z ∉ K := fun z hz ↦ hdisj_ball z
      ((mem_graphBallFinset_iff_dist_le hG).mpr <| by
        have hz_rev : z ∈ P.reverse.support := by simpa using hz
        exact (G.dist_le (P.reverse.takeUntil z hz_rev)).trans
          ((P.reverse.length_takeUntil_le_length hz_rev).trans (by simp)))
    have hKx : IsVertexCutsetSeparatingInfinity G x K := fun r hr hr0 ↦ by
      have hpre_fin := P.support.toFinset.finite_toSet.preimage hr.1.injOn
      let S_idx : Finset ℕ := hpre_fin.toFinset
      have h0_mem : 0 ∈ S_idx := by simp [S_idx, hr0, P.start_mem_support]
      let n₀ : ℕ := S_idx.max' ⟨0, h0_mem⟩
      have hn₀_mem : r n₀ ∈ P.reverse.support := by
        have hm := (Set.Finite.mem_toFinset hpre_fin).mp (Finset.max'_mem S_idx ⟨0, h0_mem⟩)
        rw [Set.mem_preimage, Finset.mem_coe, List.mem_toFinset] at hm; simpa using hm
      let Q : G.Walk y (r n₀) := P.reverse.takeUntil (r n₀) hn₀_mem
      obtain ⟨hr', hr'0⟩ := isRay_prepend_path hr (hP.reverse.takeUntil hn₀_mem) fun i hi k hik ↦ by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rw [Nat.add_zero] at hik
          exact P.reverse.getVert_lt_length_takeUntil_ne hn₀_mem hi
            ((P.reverse.getVert_takeUntil hn₀_mem hi.le).symm.trans hik)
        · have h1 := P.reverse.support_takeUntil_subset_support hn₀_mem (Q.getVert_mem_support i)
          have hmem_supp : r (n₀ + k) ∈ P.support := by rw [← hik]; simpa using h1
          have hmemS : n₀ + k ∈ S_idx := by
            rw [Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_coe, List.mem_toFinset]
            exact hmem_supp
          have := Finset.le_max' S_idx (n₀ + k) hmemS; omega
      obtain ⟨j, hjK⟩ := hKy _ hr' hr'0; split_ifs at hjK with hj_lt
      · have h1 := P.reverse.support_takeUntil_subset_support hn₀_mem (Q.getVert_mem_support j)
        exact absurd hjK (hP_avoid _ (by simpa using h1))
      · exact ⟨n₀ + (j - Q.length), hjK⟩
    let EP : Set (V → Bool) := {ω | ∀ z ∈ P.support, ω z = true}
    have hEP_upper : IsUpperSet EP :=
      fun _ _ hle hω z hz ↦ Bool.eq_true_of_true_le (hω z hz ▸ hle z)
    have hEP_meas : MeasurableSet EP := by
      rw [show EP = ⋂ z ∈ P.support.toFinset, {ω : V → Bool | ω z = true} by ext; simp [EP]]
      exact P.support.toFinset.measurableSet_biInter fun z _ ↦
        (measurableSet_singleton true).preimage (measurable_pi_apply z)
    have hterm_fkg : ∀ v : K,
        (p : ℝ) ^ (P.length + 1) * (G.siteMeasure p).real (vertexCutArmEvent G x K v.1) ≤
          (G.siteMeasure p).real (vertexCutArmEvent G y K v.1) := fun v ↦ by
      have hfkg := bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet (fun _ : V ↦ p)
        hEP_upper (isUpperSet_vertexCutArmEvent G x K v.1) hEP_meas
        (measurableSet_vertexCutArmEvent G x K v.1)
      rw [← bernoulliHomMeasure_def, ← G.siteMeasure_def] at hfkg
      have hsub : EP ∩ vertexCutArmEvent G x K v.1 ⊆ vertexCutArmEvent G y K v.1 := by
        rintro ω ⟨hEPω, w, _, hw⟩
        refine mem_vertexCutArmEvent_iff_exists_walk.mpr ⟨P.reverse.append w, fun z hz ↦ ?_⟩
        rcases List.mem_append.mp (Walk.support_append P.reverse w ▸ hz) with hzP | hzw
        · have hzP' : z ∈ P.support := by simpa using hzP
          exact ⟨hEPω z hzP', fun hzK ↦ absurd hzK (hP_avoid z hzP')⟩
        · exact hw z (List.tail_subset _ hzw)
      exact (mul_le_mul_of_nonneg_right
        (pow_length_succ_le_siteMeasure_real p hP fun _ hω ↦ hω) measureReal_nonneg).trans
        (hfkg.trans (measureReal_mono hsub (measure_ne_top _ _)))
    have hsum_fkg : (p : ℝ) ^ (P.length + 1) * vertexCutSum G p x K ≤ vertexCutSum G p y K := by
      rw [vertexCutSum_def, vertexCutSum_def, ← tsum_mul_left]
      exact ((summable_vertexCutArmEvent p hKx).mul_left _).tsum_le_tsum hterm_fkg
        (summable_vertexCutArmEvent p hKy)
    have hlt_mul : (p : ℝ) ^ (P.length + 1) * vertexCutSum G p x K <
        (p : ℝ) ^ (P.length + 1) * ε := hsum_fkg.trans_lt (hsum_lt.trans_le (min_le_right _ _))
    exact (csInf_le (bddBelow_image_vertexCutSum G p x) ⟨K, hKx, rfl⟩).trans
      (lt_of_mul_lt_mul_left hlt_mul hPM_pos.le).le

/-- **Vertex-independence of `vertexCutCritProb`**: on any locally finite connected graph $G$,
$p_{\mathrm{cut}, V}'(G, x)$ does not depend on the choice of root vertex $x \in V$. -/
theorem vertexCutCritProb_eq {G : SimpleGraph V} [G.LocallyFinite] (hG : G.Connected) (x y : V) :
    vertexCutCritProb G x = vertexCutCritProb G y := by
  rw [vertexCutCritProb_def, vertexCutCritProb_def]; congr 2; ext p
  exact ⟨sInf_vertexCutSum_eq_zero_imp hG p y x, sInf_vertexCutSum_eq_zero_imp hG p x y⟩

private noncomputable def rayPrefixWalk {G : SimpleGraph V} {r : ℕ → V} (hr : G.IsRay r) :
    ∀ n : ℕ, G.Walk (r 0) (r n)
  | 0 => Walk.nil
  | n + 1 => (rayPrefixWalk hr n).concat (hr.2 n)

private lemma support_rayPrefixWalk {G : SimpleGraph V} {r : ℕ → V} (hr : G.IsRay r) (n : ℕ) :
    (rayPrefixWalk hr n).support = (List.range (n + 1)).map r := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rayPrefixWalk, Walk.support_concat, ih, List.range_succ (n := n + 1),
      List.map_append, List.map_singleton]

/-- For any vertex cutset $K$ separating $x$ from $\infty$ in a locally finite graph $G$,
$\mathbb{P}_p(x \leftrightarrow \infty) \le \sum_{v \in K} \mathbb{P}_p(A(x, v, K))$. -/
theorem siteTheta_le_vertexCutSum {G : SimpleGraph V} [G.LocallyFinite] (p : unitInterval)
    {x : V} {K : Set V} (hK : IsVertexCutsetSeparatingInfinity G x K) :
    G.siteTheta p x ≤ vertexCutSum G p x K := by
  classical
  let F : Finset K := (finite_support_vertexCutArmEvent hK).toFinset
  have hsub : G.siteInfClusterEvent x ⊆ ⋃ v ∈ F, vertexCutArmEvent G x K v.1 := fun ω hω ↦ by
    have hinf : (G.siteCluster ω x).Infinite := hω
    have hωx : ω x = true := by
      cases h : ω x
      · exact absurd (G.siteCluster_of_false h ▸ hinf) Set.finite_empty.not_infinite
      · rfl
    have hx_cl : x ∈ G.siteCluster ω x := (G.mem_siteCluster ω x x).mpr ⟨hωx, Reachable.refl x⟩
    have hH_conn := connected_walkClosedSubgraph
      (fun a b h ↦ ((G.siteOpenGraph_adj ω a b).mp h).1) hx_cl fun u hu ↦ by
        obtain ⟨_, ⟨q⟩⟩ := (G.mem_siteCluster ω x u).mp hu
        exact ⟨q, fun z hz ↦ (G.mem_siteCluster ω x z).mpr ⟨hωx, ⟨q.takeUntil z hz⟩⟩⟩
    obtain ⟨r, hr, hr0, hr_cl, _⟩ := exists_subgraph_isRay_zero_eq hH_conn hinf hx_cl
    let n₀ : ℕ := Nat.find (hK r hr hr0)
    let w : G.Walk x (r n₀) := (rayPrefixWalk hr n₀).copy hr0 rfl
    have hw_path : w.IsPath := by
      rw [Walk.isPath_def, Walk.support_copy, support_rayPrefixWalk]
      exact List.nodup_range.map hr.1
    have hω_arm : ω ∈ vertexCutArmEvent G x K (r n₀) := by
      refine ⟨w, hw_path, fun z hz ↦ ?_⟩
      rw [Walk.support_copy, support_rayPrefixWalk, List.mem_map] at hz
      obtain ⟨k, hk_mem, rfl⟩ := hz
      have hk_lt := List.mem_range.mp hk_mem
      refine ⟨G.true_of_mem_siteCluster (hr_cl k), fun hrkK ↦ ?_⟩
      have hk_ge : ¬ k < n₀ := fun hlt ↦ Nat.find_min (hK r hr hr0) hlt hrkK
      rw [show k = n₀ by omega]
    let v₀ : K := ⟨r n₀, Nat.find_spec (hK r hr hr0)⟩
    exact Set.mem_biUnion ((Set.Finite.mem_toFinset _).mpr ⟨ω, hω_arm⟩ : v₀ ∈ F) hω_arm
  have hsum_eq : vertexCutSum G p x K =
      ∑ v ∈ F, (G.siteMeasure p).real (vertexCutArmEvent G x K v.1) := by
    rw [vertexCutSum_def]; refine tsum_eq_sum fun v hvF ↦ ?_
    rw [Set.Finite.mem_toFinset] at hvF; simp [Set.not_nonempty_iff_eq_empty.mp hvF]
  rw [G.siteTheta_def, hsum_eq]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le F _)

/-- On any locally finite graph $G$,
$\mathbb{P}_p(x \leftrightarrow \infty) \le \inf_K \sum_{v \in K} \mathbb{P}_p(A(x, v, K))$. -/
theorem siteTheta_le_sInf_vertexCutSum (G : SimpleGraph V) [G.LocallyFinite] (p : unitInterval)
    (x : V) :
    G.siteTheta p x ≤
      sInf (vertexCutSum G p x '' {K : Set V | IsVertexCutsetSeparatingInfinity G x K}) :=
  le_csInf ((nonempty_isVertexCutsetSeparatingInfinity G x).image _)
    (by rintro _ ⟨_, hK, rfl⟩; exact siteTheta_le_vertexCutSum p hK)

/-- **Vertex-cut critical probability lower bound**: on every locally finite infinite connected
graph $G$, $p_{\mathrm{cut}, V}'(G, x) \le p_c^{\mathrm{site}}(G)$. -/
theorem vertexCutCritProb_le_siteCritProbInf {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hG : G.Connected) (x : V) : vertexCutCritProb G x ≤ siteCritProbInf G := by
  rw [siteCritProbInf_eq_siteCritProb hG x, vertexCutCritProb_def, G.siteCritProb_def]
  refine csSup_le ((nonempty_vertexCutSum_eq_zero G x).image _) ?_
  rintro _ ⟨p, hp0, rfl⟩
  have hθ0 : G.siteTheta p x = 0 :=
    le_antisymm ((siteTheta_le_sInf_vertexCutSum G p x).trans hp0.le) measureReal_nonneg
  exact le_csSup (G.bddAbove_image_siteTheta_eq_zero x) ⟨p, hθ0, rfl⟩

/-- Non-vacuity witness on the infinite half-line `SimpleGraph.natRayGraph`: joint hypotheses hold
and $p_{\mathrm{cut}, V}'(\mathrm{natRayGraph}, 0) = p_c^{\mathrm{site}}(\mathrm{natRayGraph}) =
1$. -/
theorem natRayGraph_vertexCutCritProb_eq_one_and_siteCritProbInf_eq_one :
    vertexCutCritProb natRayGraph 0 = 1 ∧ siteCritProbInf natRayGraph = 1 := by
  have hloc : natRayGraph.LocallyFinite := fun n ↦ @Fintype.ofFinite _ <|
    ((Set.finite_singleton (n + 1)).insert (n - 1)).subset fun m hm ↦ by
      rw [mem_neighborSet, natRayGraph_adj] at hm; simp; omega
  have hcut1 : vertexCutCritProb natRayGraph 0 = 1 := by
    refine le_antisymm (vertexCutCritProb_mem_Icc natRayGraph 0).2 (le_of_forall_lt fun c hc ↦ ?_)
    let m : ℝ := max 0 ((c + 1) / 2)
    let p : unitInterval := ⟨m, ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩⟩
    have hp_lt1 : (p : ℝ) < 1 := max_lt zero_lt_one (by linarith)
    have hsInf0 : sInf (vertexCutSum natRayGraph p 0 ''
        {K : Set ℕ | IsVertexCutsetSeparatingInfinity natRayGraph 0 K}) = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        (sInf_vertexCutSum_nonneg natRayGraph p 0)
      rw [zero_add]; obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hp_lt1
      have hKN : IsVertexCutsetSeparatingInfinity natRayGraph 0 ({N} : Finset ℕ) := fun r hr hr0 ↦
        ⟨N, by
          suffices ∀ k : ℕ, r k = k by simp [this N]
          intro k; induction k using Nat.strong_induction_on with | ind k ih => ?_
          rcases k with _ | k
          · exact hr0
          · have hadj := hr.2 k; rw [natRayGraph_adj, ih k (Nat.lt_succ_self k)] at hadj
            rcases hadj with h1 | h2
            · omega
            · exact absurd (hr.1 (ih (r (k + 1)) (by omega))) (by omega)⟩
      have hsum_le : vertexCutSum natRayGraph p 0 (({N} : Finset ℕ) : Set ℕ) ≤ (p : ℝ) ^ N := by
        rw [vertexCutSum_coe_finset, Finset.sum_singleton]
        let req : Set (ℕ → Bool) := {ω | ∀ i : Fin N, ω i.1 = true}
        have hsub : vertexCutArmEvent natRayGraph 0 (({N} : Finset ℕ) : Set ℕ) N ⊆ req := by
          rintro ω ⟨w, _, hw⟩ ⟨k, hk⟩; refine (hw k ?_).1; by_contra hnot
          have hstep : ∀ j ≤ w.length, w.getVert j ≤ k := fun j hj ↦ by
            induction j with
            | zero => simp
            | succ j ih =>
              have hj_ne : w.getVert j ≠ k := fun heq ↦ hnot (heq ▸ w.getVert_mem_support j)
              have hadj := w.adj_getVert_succ hj
              have := ih (Nat.le_of_succ_le hj); rw [natRayGraph_adj] at hadj; omega
          have hlen := hstep w.length le_rfl; rw [w.getVert_length] at hlen; omega
        have hemb_inj : Function.Injective (fun i : Fin N ↦ i.1) := fun _ _ h ↦ Fin.ext h
        have hpre : req = (fun ω : ℕ → Bool ↦ fun i : Fin N ↦ ω i.1) ⁻¹' {fun _ ↦ true} := by
          ext ω; simp [req, funext_iff]
        have hreq_eq : (natRayGraph.siteMeasure p).real req = (p : ℝ) ^ N := by
          rw [natRayGraph.siteMeasure_def, hpre,
            ← map_measureReal_apply (Measurable.of_eval fun i : Fin N ↦ measurable_pi_apply i.1)
              (measurableSet_singleton _), map_precomp_bernoulliHomMeasure hemb_inj p,
            bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
          simp
        exact (measureReal_mono hsub (measure_ne_top _ _)).trans hreq_eq.le
      exact (csInf_le (bddBelow_image_vertexCutSum natRayGraph p 0) ⟨_, hKN, rfl⟩).trans
        (hsum_le.trans hN.le)
    have hle_sup := le_csSup (bddAbove_image_vertexCutSum_eq_zero natRayGraph 0) ⟨p, hsInf0, rfl⟩
    rw [← vertexCutCritProb_def] at hle_sup
    exact (lt_of_lt_of_le (by linarith) (le_max_right 0 ((c + 1) / 2)) : c < (p : ℝ)).trans_le
      hle_sup
  have hle := @vertexCutCritProb_le_siteCritProbInf ℕ natRayGraph hloc _ natRayGraph_connected 0
  exact ⟨hcut1, le_antisymm (siteCritProbInf_mem_Icc natRayGraph).2 (hcut1 ▸ hle)⟩

end Papers.arxiv_2410_22152
