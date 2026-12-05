module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Ethan Semrad, "Stability of
   Hypergraph Invariants and Transformations", arXiv:2412.02020v1,
   https://arxiv.org/abs/2412.02020. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.02020/README.md.
-/

public import Papers.arxiv_2412_02020.Graphification
public import PaperLib.AlgebraicTopology.PersistentHomology.DiagramSpace

/-!
# Hypernetwork Invariants and Stability Lower Bounds

Formalizes Section 4.1 of Needham and Semrad, *Stability of Hypergraph Invariants and
Transformations* (`arXiv:2412.02020v1`): hypernetwork and network invariants, stability lower
bounds on $d_{\mathcal{H}}$ and $d_{\mathcal{N}}$, graphification lower bounds
(`nodeAffinityGraph`, `edgeAffinityGraph`, `cliqueGraph`, `lineGraph`), invariance under weak
isomorphism, and the worked $5 \times 4$ vs $5 \times 3$ matrix example.

## Main declarations

- **Invariants**: `hypernetworkCap`, `nodeCap`, `edgeCap`, `nodeRad`, `edgeRad`,
  `hypernetworkSpec`, `nodeSpec`, `edgeSpec`, `networkCap`, `networkNodeCap`, `networkEdgeCap`,
  `networkRad`, `networkEdgeRad`, `networkSpec`, `networkNodeSpec`, `networkEdgeSpec`.
- **Correspondence minimax & lower bounds**: `corrMinMax`, `nodeMatchDist`, `edgeMatchDist`,
  `localNodeMatchLowerBound`, `localEdgeMatchLowerBound`, `localNodeSpecDist`, `localEdgeSpecDist`,
  `localNodeMatchLowerBound_le_hypernetworkDist`, `eqnLocalCounterexampleLeft`,
  `eqnLocalCounterexampleRight`, `not_hypernetworkDist_eq_localNodeMatchLowerBound`,
  `localNodeSpecDist_le_hypernetworkDist`, `half_correspondence_nodeCap_le_localNodeSpecDist`,
  `half_hausdorffDist_range_nodeCap_le`, `half_abs_cap_and_rad_le_hausdorffDist_range_nodeCap`,
  `half_hausdorffDist_hypernetworkSpec_le_localNodeSpecDist`,
  `half_abs_cap_le_hausdorffDist_hypernetworkSpec`, edge, network, and graphification bounds.
- **Weak isomorphism invariance**: `hypernetworkCap_eq_of_weakIso`, `nodeRad_eq_of_weakIso`,
  `edgeRad_eq_of_weakIso`, `hypernetworkSpec_eq_of_weakIso`, `range_nodeCap_eq_of_weakIso`,
  `range_edgeCap_eq_of_weakIso`, `range_nodeSpec_eq_of_weakIso`, `range_edgeSpec_eq_of_weakIso`,
  `localNodeSpecDist_eq_zero_of_weakIso`, `localEdgeSpecDist_eq_zero_of_weakIso`.
- **Worked example**: `exampleWeightLeft`, `exampleWeightRight`, `exampleHypernetworkLeft`,
  `exampleHypernetworkRight`, `node_bound_example`, `edge_bound_example`.

## Source correspondence

Section 4.1 (`\label{subsec:invariants}`) of `main_body.tex`
(`arXiv:2412.02020v1`):
- `\label{def:hypernetwork_invariants}`: `hypernetworkCap`, `nodeCap`, `edgeCap`, `nodeRad`,
  `edgeRad`, `hypernetworkSpec`, `nodeSpec`, `edgeSpec`, and `network*` counterparts.
- `\label{eqn:hausdorff_distance}`: `Metric.hausdorffDist`.
- `\label{thm:lowerbounds}`: `nodeMatchDist`, `edgeMatchDist`, `localNodeMatchLowerBound`,
  `localEdgeMatchLowerBound`, `localNodeSpecDist`, `localEdgeSpecDist`,
  `localNodeMatchLowerBound_le_hypernetworkDist`, `localNodeSpecDist_le_hypernetworkDist`,
  `half_correspondence_nodeCap_le_localNodeSpecDist`, `half_hausdorffDist_range_nodeCap_le`,
  `half_abs_cap_and_rad_le_hausdorffDist_range_nodeCap`,
  `half_hausdorffDist_hypernetworkSpec_le_localNodeSpecDist`,
  `half_abs_cap_le_hausdorffDist_hypernetworkSpec`, edge, network, and graphification bounds.
- `\label{cor:invariant_under_weak_iso}`: `*_eq_of_weakIso`, `*_eq_zero_of_weakIso`.
- `\label{ex:lowerbounds}`, `\label{tab:lowerbounds}`, `\label{fig:weightedomegas}`:
  `exampleWeightLeft`, `exampleWeightRight`, `exampleHypernetworkLeft`,
  `exampleHypernetworkRight`, `node_bound_example`, `edge_bound_example`.
-/

@[expose] public section

namespace Papers.arxiv_2412_02020

open scoped ENNReal NNReal

universe u

section Helpers

private lemma abs_sSup_sub_sSup_le_hausdorffDist {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hbA : Bornology.IsBounded A) (hbB : Bornology.IsBounded B) :
    |sSup A - sSup B| ≤ Metric.hausdorffDist A B := by
  have hfinAB := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  have hfinBA : Metric.hausdorffEDist B A ≠ ⊤ :=
    Metric.hausdorffEDist_comm (s := A) (t := B) ▸ hfinAB
  have hle : ∀ {X Y : Set ℝ}, X.Nonempty → Y.Nonempty → Bornology.IsBounded Y →
      Metric.hausdorffEDist X Y ≠ ⊤ → sSup X - sSup Y ≤ Metric.hausdorffDist X Y := by
    intro X Y hX hY hbY hfin
    refine sub_le_iff_le_add'.mpr (csSup_le hX fun x hx ↦ ?_)
    have hinf : x - sSup Y ≤ Metric.infDist x Y := (Metric.le_infDist hY).mpr fun y hy ↦ by
      rw [Real.dist_eq]; exact (sub_le_sub_left (le_csSup hbY.bddAbove hy) x).trans (le_abs_self _)
    exact sub_le_iff_le_add'.mp (hinf.trans (Metric.infDist_le_hausdorffDist_of_mem hx hfin))
  exact abs_sub_le_iff.mpr
    ⟨hle hA hB hbB hfinAB, (hle hB hA hbA hfinBA).trans_eq Metric.hausdorffDist_comm⟩

private lemma abs_sInf_sub_sInf_le_hausdorffDist {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hbA : Bornology.IsBounded A) (hbB : Bornology.IsBounded B) :
    |sInf A - sInf B| ≤ Metric.hausdorffDist A B := by
  have hfinAB := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  have hfinBA : Metric.hausdorffEDist B A ≠ ⊤ :=
    Metric.hausdorffEDist_comm (s := A) (t := B) ▸ hfinAB
  have hle : ∀ {X Y : Set ℝ}, X.Nonempty → Y.Nonempty → Bornology.IsBounded X →
      Metric.hausdorffEDist Y X ≠ ⊤ → sInf X - sInf Y ≤ Metric.hausdorffDist X Y := by
    intro X Y hX hY hbX hfin
    refine sub_le_comm.mpr (le_csInf hY fun y hy ↦ ?_)
    have hinf : sInf X - y ≤ Metric.infDist y X := (Metric.le_infDist hX).mpr fun x hx ↦ by
      rw [Real.dist_eq, abs_sub_comm]
      exact (sub_le_sub_right (csInf_le hbX.bddBelow hx) y).trans (le_abs_self _)
    rw [← Metric.hausdorffDist_comm]
    exact sub_le_comm.mp (hinf.trans (Metric.infDist_le_hausdorffDist_of_mem hy hfin))
  exact abs_sub_le_iff.mpr
    ⟨hle hA hB hbA hfinBA, (hle hB hA hbB hfinAB).trans_eq Metric.hausdorffDist_comm⟩

private lemma eq_of_finite_nonempty_hausdorffDist_eq_zero {A B : Set ℝ} (hfA : A.Finite)
    (hfB : B.Finite) (hneA : A.Nonempty) (hneB : B.Nonempty)
    (h : Metric.hausdorffDist A B = 0) : A = B :=
  (hfA.isClosed.hausdorffDist_zero_iff_eq hfB.isClosed
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hneA hneB hfA.isBounded
      hfB.isBounded)).mp h

private lemma eq_of_half_abs_le_zero {a b : ℝ} (h : (1 / 2 : ℝ) * |a - b| ≤ 0) : a = b :=
  sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _)))

private lemma eq_of_half_hausdorffDist_le_zero {A B : Set ℝ} (hfA : A.Finite) (hfB : B.Finite)
    (hneA : A.Nonempty) (hneB : B.Nonempty) (h : (1 / 2 : ℝ) * Metric.hausdorffDist A B ≤ 0) :
    A = B :=
  eq_of_finite_nonempty_hausdorffDist_eq_zero hfA hfB hneA hneB
    (le_antisymm (by linarith) Metric.hausdorffDist_nonneg)

private lemma isCorr_univ {α β : Type*} [Nonempty α] [Nonempty β] :
    Metric.IsCorrespondence (Set.univ : Set (α × β)) :=
  ⟨fun _ ↦ ⟨Classical.arbitrary _, trivial⟩, fun _ ↦ ⟨Classical.arbitrary _, trivial⟩⟩

private lemma finite_corr_nonempty_and_bddAbove {α β : Type*} [Finite α] [Finite β]
    [Nonempty α] {R : Set (α × β)} (hR : Metric.IsCorrespondence R) (f : α → β → ℝ) :
    ((fun p : α × β ↦ f p.1 p.2) '' R).Nonempty ∧
      BddAbove ((fun p : α × β ↦ f p.1 p.2) '' R) := by
  obtain ⟨a₀⟩ := ‹Nonempty α›; obtain ⟨b₀, hb₀⟩ := hR.1 a₀
  exact ⟨⟨f a₀ b₀, ⟨(a₀, b₀), hb₀, rfl⟩⟩, (R.toFinite.image _).bddAbove⟩

/-- Minimax correspondence value
$\inf_{R \in \mathcal{R}(\alpha, \beta)} \sup_{(a, b) \in R} f(a, b)$ over correspondences. -/
noncomputable def corrMinMax {α β : Type*} (f : α → β → ℝ) : ℝ :=
  sInf ((fun R : Set (α × β) ↦ sSup ((fun p : α × β ↦ f p.1 p.2) '' R)) ''
    {R : Set (α × β) | Metric.IsCorrespondence R})

theorem corrMinMax_def {α β : Type*} (f : α → β → ℝ) :
    corrMinMax f = sInf ((fun R : Set (α × β) ↦ sSup ((fun p : α × β ↦ f p.1 p.2) '' R)) ''
      {R : Set (α × β) | Metric.IsCorrespondence R}) := rfl

section CorrMinMaxAPI

variable {α β : Type*} [Finite α] [Finite β] [Nonempty α] [Nonempty β]

omit [Nonempty α] [Nonempty β] in
private lemma corrMinMax_set_bddBelow (f : α → β → ℝ) :
    BddBelow ((fun R : Set (α × β) ↦ sSup ((fun p : α × β ↦ f p.1 p.2) '' R)) ''
      {R : Set (α × β) | Metric.IsCorrespondence R}) :=
  ((Set.toFinite {R : Set (α × β) | Metric.IsCorrespondence R}).image _).bddBelow

/-- On finite nonempty domains, `corrMinMax f` is attained by some correspondence. -/
theorem exists_isCorrespondence_corrMinMax_eq (f : α → β → ℝ) :
    ∃ R : Set (α × β), Metric.IsCorrespondence R ∧
      corrMinMax f = sSup ((fun p : α × β ↦ f p.1 p.2) '' R) := by
  classical
  let C := {R : Set (α × β) // Metric.IsCorrespondence R}
  let _ : Finite C := Subtype.finite; let _ := Fintype.ofFinite C
  let _ : Nonempty C := ⟨⟨Set.univ, isCorr_univ⟩⟩
  let g : C → ℝ := fun R ↦ sSup ((fun p : α × β ↦ f p.1 p.2) '' R.1)
  obtain ⟨R₀, -, hmin⟩ := Finset.univ.exists_min_image g Finset.univ_nonempty
  refine ⟨R₀.1, R₀.2, le_antisymm (csInf_le (corrMinMax_set_bddBelow f) ⟨R₀.1, R₀.2, rfl⟩) ?_⟩
  exact le_csInf ⟨g R₀, R₀.1, R₀.2, rfl⟩
    (by rintro _ ⟨R, hR, rfl⟩; exact hmin ⟨R, hR⟩ (Finset.mem_univ _))

omit [Nonempty β] in
/-- Any correspondence bounding `f` by `c` bounds `corrMinMax f` by `c`. -/
theorem corrMinMax_le_of_isCorrespondence {f : α → β → ℝ} {R : Set (α × β)}
    (hR : Metric.IsCorrespondence R) {c : ℝ} (hc : ∀ p ∈ R, f p.1 p.2 ≤ c) :
    corrMinMax f ≤ c :=
  (csInf_le (corrMinMax_set_bddBelow f) ⟨R, hR, rfl⟩).trans
    (csSup_le (finite_corr_nonempty_and_bddAbove hR f).1 (by rintro _ ⟨p, hp, rfl⟩; exact hc p hp))

theorem corrMinMax_le_iff {f : α → β → ℝ} {c : ℝ} :
    corrMinMax f ≤ c ↔ ∃ R : Set (α × β), Metric.IsCorrespondence R ∧ ∀ p ∈ R, f p.1 p.2 ≤ c := by
  refine ⟨fun h ↦ ?_, fun ⟨R, hR, hc⟩ ↦ corrMinMax_le_of_isCorrespondence hR hc⟩
  obtain ⟨R, hR, heq⟩ := exists_isCorrespondence_corrMinMax_eq f
  exact ⟨R, hR, fun p hp ↦
    (le_csSup (finite_corr_nonempty_and_bddAbove hR f).2 ⟨p, hp, rfl⟩).trans (heq ▸ h)⟩

theorem le_corrMinMax_iff {f : α → β → ℝ} {c : ℝ} :
    c ≤ corrMinMax f ↔ ∀ R : Set (α × β), Metric.IsCorrespondence R → ∃ p ∈ R, c ≤ f p.1 p.2 := by
  refine ⟨fun hc R hR ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hne, hbdd⟩ := finite_corr_nonempty_and_bddAbove hR f
    obtain ⟨m, ⟨p, hp, rfl⟩, hmax⟩ :=
      (R.toFinite.image _).isCompact.exists_isMaxOn hne continuousOn_id
    have hsup : sSup ((fun p : α × β ↦ f p.1 p.2) '' R) = f p.1 p.2 :=
      le_antisymm (csSup_le hne fun _ hr ↦ hmax hr) (le_csSup hbdd ⟨p, hp, rfl⟩)
    exact ⟨p, hp, hc.trans ((csInf_le (corrMinMax_set_bddBelow f) ⟨R, hR, rfl⟩).trans_eq hsup)⟩
  · obtain ⟨R, hR, heq⟩ := exists_isCorrespondence_corrMinMax_eq f; obtain ⟨p, hp, hpc⟩ := h R hR
    exact hpc.trans
      ((le_csSup (finite_corr_nonempty_and_bddAbove hR f).2 ⟨p, hp, rfl⟩).trans_eq heq.symm)

/-- Nonnegativity of `corrMinMax` for nonnegative kernels. -/
theorem corrMinMax_nonneg {f : α → β → ℝ} (hf : ∀ a b, 0 ≤ f a b) : 0 ≤ corrMinMax f :=
  le_corrMinMax_iff.mpr fun _ hR ↦
    let ⟨a⟩ := ‹Nonempty α›; let ⟨b, hb⟩ := hR.1 a; ⟨(a, b), hb, hf a b⟩

/-- Monotonicity of `corrMinMax` under pointwise kernel inequality. -/
theorem corrMinMax_mono {f g : α → β → ℝ} (hfg : ∀ a b, f a b ≤ g a b) :
    corrMinMax f ≤ corrMinMax g := by
  obtain ⟨R, hR, heq⟩ := exists_isCorrespondence_corrMinMax_eq g
  refine corrMinMax_le_of_isCorrespondence hR fun p hp ↦ (hfg p.1 p.2).trans ?_
  exact (le_csSup (finite_corr_nonempty_and_bddAbove hR g).2 ⟨p, hp, rfl⟩).trans_eq heq.symm

/-- Swapping arguments preserves `corrMinMax`. -/
theorem corrMinMax_flip (f : α → β → ℝ) : corrMinMax (fun b a ↦ f a b) = corrMinMax f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨R, hR, heq⟩ := exists_isCorrespondence_corrMinMax_eq f
    exact corrMinMax_le_of_isCorrespondence hR.inv fun ⟨b, a⟩ hba ↦
      (le_csSup (finite_corr_nonempty_and_bddAbove hR f).2 ⟨(a, b), hba, rfl⟩).trans_eq heq.symm
  · obtain ⟨R, hR, heq⟩ := exists_isCorrespondence_corrMinMax_eq (fun b a ↦ f a b)
    exact corrMinMax_le_of_isCorrespondence hR.inv fun ⟨a, b⟩ hab ↦
      (le_csSup (finite_corr_nonempty_and_bddAbove hR (fun b a ↦ f a b)).2
        ⟨(b, a), hab, rfl⟩).trans_eq heq.symm

/-- Correspondence minimax of `|g a - h b|` equals Hausdorff distance of ranges. -/
theorem corrMinMax_abs_sub_eq_hausdorffDist_range (g : α → ℝ) (h : β → ℝ) :
    corrMinMax (fun a b ↦ |g a - h b|) = Metric.hausdorffDist (Set.range g) (Set.range h) := by
  refine le_antisymm ?_ ?_
  · let d := Metric.hausdorffDist (Set.range g) (Set.range h)
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (Set.range_nonempty g)
      (Set.range_nonempty h) (Set.finite_range g).isBounded (Set.finite_range h).isBounded
    refine corrMinMax_le_of_isCorrespondence (R := {p : α × β | |g p.1 - h p.2| ≤ d})
      ⟨fun a ↦ ?_, fun b ↦ ?_⟩ (fun _ hp ↦ hp)
    · obtain ⟨y, hy_mem, hy⟩ :=
        (Set.finite_range h).isCompact.exists_infDist_eq_dist (Set.range_nonempty h) (g a)
      obtain ⟨b, rfl⟩ := hy_mem; refine ⟨b, ?_⟩
      change |g a - h b| ≤ d; rw [← Real.dist_eq, ← hy]
      have ha_mem : g a ∈ Set.range g := ⟨a, rfl⟩
      exact Metric.infDist_le_hausdorffDist_of_mem ha_mem hfin
    · obtain ⟨x, hx_mem, hx⟩ :=
        (Set.finite_range g).isCompact.exists_infDist_eq_dist (Set.range_nonempty g) (h b)
      obtain ⟨a, rfl⟩ := hx_mem; refine ⟨a, ?_⟩
      change |g a - h b| ≤ d; rw [abs_sub_comm, ← Real.dist_eq, ← hx]
      have hfin' : Metric.hausdorffEDist (Set.range h) (Set.range g) ≠ ⊤ := by
        rwa [Metric.hausdorffEDist_comm]
      have hb_mem : h b ∈ Set.range h := ⟨b, rfl⟩
      exact (Metric.infDist_le_hausdorffDist_of_mem hb_mem hfin').trans_eq Metric.hausdorffDist_comm
  · obtain ⟨R, hR, heq⟩ := exists_isCorrespondence_corrMinMax_eq (fun a b ↦ |g a - h b|)
    rw [heq]
    have h0 : 0 ≤ sSup ((fun p : α × β ↦ |g p.1 - h p.2|) '' R) := by
      rw [← heq]; exact corrMinMax_nonneg fun _ _ ↦ abs_nonneg _
    have hbdd := (finite_corr_nonempty_and_bddAbove hR (fun a b ↦ |g a - h b|)).2
    refine Metric.hausdorffDist_le_of_mem_dist h0 ?_ ?_
    · rintro _ ⟨a, rfl⟩; obtain ⟨b, hb⟩ := hR.1 a
      exact ⟨h b, ⟨b, rfl⟩, by rw [Real.dist_eq]; exact le_csSup hbdd ⟨(a, b), hb, rfl⟩⟩
    · rintro _ ⟨b, rfl⟩; obtain ⟨a, ha⟩ := hR.2 b
      exact ⟨g a, ⟨a, rfl⟩, by
        rw [Real.dist_eq, abs_sub_comm]; exact le_csSup hbdd ⟨(a, b), ha, rfl⟩⟩

end CorrMinMaxAPI

end Helpers

section HypernetworkInvariants

/-- Hypernetwork capacity $\mathbf{Cap}(H) = \sup_{x \in X, y \in Y} \omega(x, y)$. -/
noncomputable def hypernetworkCap (H : Hypernetwork.{u}) : ℝ :=
  sSup (Set.range fun p : H.node × H.edge ↦ H.kernel p.1 p.2)
/-- Node-capacity function $\mathbf{Cap}^n_H(x) = \sup_{y \in Y} \omega(x, y)$. -/
noncomputable def nodeCap (H : Hypernetwork.{u}) (x : H.node) : ℝ :=
  sSup (Set.range fun y : H.edge ↦ H.kernel x y)
/-- Edge-capacity function $\mathbf{Cap}^e_H(y) = \sup_{x \in X} \omega(x, y)$. -/
noncomputable def edgeCap (H : Hypernetwork.{u}) (y : H.edge) : ℝ :=
  sSup (Set.range fun x : H.node ↦ H.kernel x y)
/-- Node-circum-radius $\mathbf{Rad}^n(H) = \inf_{x \in X} \mathbf{Cap}^n_H(x)$. -/
noncomputable def nodeRad (H : Hypernetwork.{u}) : ℝ := sInf (Set.range (nodeCap H))
/-- Edge-circum-radius $\mathbf{Rad}^e(H) = \inf_{y \in Y} \mathbf{Cap}^e_H(y)$. -/
noncomputable def edgeRad (H : Hypernetwork.{u}) : ℝ := sInf (Set.range (edgeCap H))
/-- Hypernetwork spectrum $\mathbf{Spec}(H) = \{\omega(x, y) \mid x \in X, y \in Y\}$. -/
def hypernetworkSpec (H : Hypernetwork.{u}) : Set ℝ :=
  Set.range fun p : H.node × H.edge ↦ H.kernel p.1 p.2
/-- Node spectrum $\mathbf{Spec}^n_H(x) = \{\omega(x, y) \mid y \in Y\}$. -/
def nodeSpec (H : Hypernetwork.{u}) (x : H.node) : Set ℝ := Set.range fun y : H.edge ↦ H.kernel x y
/-- Edge spectrum $\mathbf{Spec}^e_H(y) = \{\omega(x, y) \mid x \in X\}$. -/
def edgeSpec (H : Hypernetwork.{u}) (y : H.edge) : Set ℝ := Set.range fun x : H.node ↦ H.kernel x y
/-- Network capacity $\mathbf{Cap}(N) = \mathbf{Cap}(H(N))$. -/
noncomputable def networkCap (N : Network.{u}) : ℝ := hypernetworkCap (Hypernetwork.ofNetwork N)
/-- Network node-capacity function $\mathbf{Cap}^n_N(x) = \mathbf{Cap}^n_{H(N)}(x)$. -/
noncomputable def networkNodeCap (N : Network.{u}) (x : N.node) : ℝ :=
  nodeCap (Hypernetwork.ofNetwork N) x
/-- Network edge-capacity function $\mathbf{Cap}^e_N(y) = \mathbf{Cap}^e_{H(N)}(y)$. -/
noncomputable def networkEdgeCap (N : Network.{u}) (y : N.node) : ℝ :=
  edgeCap (Hypernetwork.ofNetwork N) y
/-- Network node-circum-radius $\mathbf{Rad}(N) = \mathbf{Rad}^n(H(N))$. -/
noncomputable def networkRad (N : Network.{u}) : ℝ := nodeRad (Hypernetwork.ofNetwork N)
/-- Network edge-circum-radius $\mathbf{Rad}^e(N) = \mathbf{Rad}^e(H(N))$. -/
noncomputable def networkEdgeRad (N : Network.{u}) : ℝ := edgeRad (Hypernetwork.ofNetwork N)
/-- Network spectrum $\mathbf{Spec}(N) = \mathbf{Spec}(H(N))$. -/
def networkSpec (N : Network.{u}) : Set ℝ := hypernetworkSpec (Hypernetwork.ofNetwork N)
/-- Network node spectrum $\mathbf{Spec}^n_N(x) = \mathbf{Spec}^n_{H(N)}(x)$. -/
def networkNodeSpec (N : Network.{u}) (x : N.node) : Set ℝ := nodeSpec (Hypernetwork.ofNetwork N) x
/-- Network edge spectrum $\mathbf{Spec}^e_N(y) = \mathbf{Spec}^e_{H(N)}(y)$. -/
def networkEdgeSpec (N : Network.{u}) (y : N.node) : Set ℝ := edgeSpec (Hypernetwork.ofNetwork N) y

theorem hypernetworkCap_def (H : Hypernetwork.{u}) :
    hypernetworkCap H = sSup (Set.range fun p : H.node × H.edge ↦ H.kernel p.1 p.2) := rfl
theorem nodeCap_def (H : Hypernetwork.{u}) (x : H.node) :
    nodeCap H x = sSup (Set.range fun y : H.edge ↦ H.kernel x y) := rfl
theorem edgeCap_def (H : Hypernetwork.{u}) (y : H.edge) :
    edgeCap H y = sSup (Set.range fun x : H.node ↦ H.kernel x y) := rfl
theorem nodeRad_def (H : Hypernetwork.{u}) : nodeRad H = sInf (Set.range (nodeCap H)) := rfl
theorem edgeRad_def (H : Hypernetwork.{u}) : edgeRad H = sInf (Set.range (edgeCap H)) := rfl
theorem hypernetworkSpec_def (H : Hypernetwork.{u}) :
    hypernetworkSpec H = Set.range fun p : H.node × H.edge ↦ H.kernel p.1 p.2 := rfl
theorem nodeSpec_def (H : Hypernetwork.{u}) (x : H.node) :
    nodeSpec H x = Set.range fun y : H.edge ↦ H.kernel x y := rfl
theorem edgeSpec_def (H : Hypernetwork.{u}) (y : H.edge) :
    edgeSpec H y = Set.range fun x : H.node ↦ H.kernel x y := rfl
theorem networkCap_def (N : Network.{u}) :
    networkCap N = hypernetworkCap (Hypernetwork.ofNetwork N) := rfl
theorem networkNodeCap_def (N : Network.{u}) (x : N.node) :
    networkNodeCap N x = nodeCap (Hypernetwork.ofNetwork N) x := rfl
theorem networkEdgeCap_def (N : Network.{u}) (y : N.node) :
    networkEdgeCap N y = edgeCap (Hypernetwork.ofNetwork N) y := rfl
theorem networkRad_def (N : Network.{u}) :
    networkRad N = nodeRad (Hypernetwork.ofNetwork N) := rfl
theorem networkEdgeRad_def (N : Network.{u}) :
    networkEdgeRad N = edgeRad (Hypernetwork.ofNetwork N) := rfl
theorem networkSpec_def (N : Network.{u}) :
    networkSpec N = hypernetworkSpec (Hypernetwork.ofNetwork N) := rfl
theorem networkNodeSpec_def (N : Network.{u}) (x : N.node) :
    networkNodeSpec N x = nodeSpec (Hypernetwork.ofNetwork N) x := rfl
theorem networkEdgeSpec_def (N : Network.{u}) (y : N.node) :
    networkEdgeSpec N y = edgeSpec (Hypernetwork.ofNetwork N) y := rfl
/-- Expresses `hypernetworkCap H` as `sSup (hypernetworkSpec H)`. -/
theorem hypernetworkCap_eq_sSup_hypernetworkSpec (H : Hypernetwork.{u}) :
    hypernetworkCap H = sSup (hypernetworkSpec H) := rfl
/-- Expresses `nodeCap H x` as `sSup (nodeSpec H x)`. -/
theorem nodeCap_eq_sSup_nodeSpec (H : Hypernetwork.{u}) (x : H.node) :
    nodeCap H x = sSup (nodeSpec H x) := rfl
/-- Expresses `edgeCap H y` as `sSup (edgeSpec H y)`. -/
theorem edgeCap_eq_sSup_edgeSpec (H : Hypernetwork.{u}) (y : H.edge) :
    edgeCap H y = sSup (edgeSpec H y) := rfl

@[simp, grind =] theorem mem_hypernetworkSpec_iff (H : Hypernetwork.{u}) {r : ℝ} :
    r ∈ hypernetworkSpec H ↔ ∃ x : H.node, ∃ y : H.edge, H.kernel x y = r := by
  simp [hypernetworkSpec_def]
@[simp, grind =] theorem mem_nodeSpec_iff (H : Hypernetwork.{u}) (x : H.node) {r : ℝ} :
    r ∈ nodeSpec H x ↔ ∃ y : H.edge, H.kernel x y = r := Iff.rfl
@[simp, grind =] theorem mem_edgeSpec_iff (H : Hypernetwork.{u}) (y : H.edge) {r : ℝ} :
    r ∈ edgeSpec H y ↔ ∃ x : H.node, H.kernel x y = r := Iff.rfl
@[simp, grind =] theorem mem_networkSpec_iff (N : Network.{u}) {r : ℝ} :
    r ∈ networkSpec N ↔ ∃ x y : N.node, N.kernel x y = r :=
  mem_hypernetworkSpec_iff (Hypernetwork.ofNetwork N)
@[simp, grind =] theorem mem_networkNodeSpec_iff (N : Network.{u}) (x : N.node) {r : ℝ} :
    r ∈ networkNodeSpec N x ↔ ∃ y : N.node, N.kernel x y = r := Iff.rfl
@[simp, grind =] theorem mem_networkEdgeSpec_iff (N : Network.{u}) (y : N.node) {r : ℝ} :
    r ∈ networkEdgeSpec N y ↔ ∃ x : N.node, N.kernel x y = r := Iff.rfl

/-- Edge capacity of `H` equals node capacity of `H.transpose`. -/
theorem edgeCap_eq_nodeCap_transpose (H : Hypernetwork.{u}) : edgeCap H = nodeCap H.transpose := rfl
/-- Edge circum-radius of `H` equals node circum-radius of `H.transpose`. -/
theorem edgeRad_eq_nodeRad_transpose (H : Hypernetwork.{u}) : edgeRad H = nodeRad H.transpose := rfl
/-- Edge spectrum of `H` equals node spectrum of `H.transpose`. -/
theorem edgeSpec_eq_nodeSpec_transpose (H : Hypernetwork.{u}) :
    edgeSpec H = nodeSpec H.transpose := rfl

@[simp] theorem hypernetworkSpec_transpose (H : Hypernetwork.{u}) :
    hypernetworkSpec H.transpose = hypernetworkSpec H := by
  ext r; simp only [mem_hypernetworkSpec_iff]
  exact ⟨fun ⟨y, x, h⟩ ↦ ⟨x, y, h⟩, fun ⟨x, y, h⟩ ↦ ⟨y, x, h⟩⟩

@[simp] theorem hypernetworkCap_transpose (H : Hypernetwork.{u}) :
    hypernetworkCap H.transpose = hypernetworkCap H := by
  rw [hypernetworkCap_eq_sSup_hypernetworkSpec, hypernetworkSpec_transpose,
    ← hypernetworkCap_eq_sSup_hypernetworkSpec]

/-- Hypernetwork spectrum as the union of all node spectra. -/
theorem hypernetworkSpec_eq_iUnion_nodeSpec (H : Hypernetwork.{u}) :
    hypernetworkSpec H = ⋃ x : H.node, nodeSpec H x := by ext r; simp
/-- Hypernetwork spectrum as the union of all edge spectra. -/
theorem hypernetworkSpec_eq_iUnion_edgeSpec (H : Hypernetwork.{u}) :
    hypernetworkSpec H = ⋃ y : H.edge, edgeSpec H y := by
  ext r; simp only [mem_hypernetworkSpec_iff, Set.mem_iUnion, mem_edgeSpec_iff]
  exact ⟨fun ⟨x, y, h⟩ ↦ ⟨y, x, h⟩, fun ⟨y, x, h⟩ ↦ ⟨x, y, h⟩⟩

/-- Node spectrum is finite when edges are finite. -/
theorem nodeSpec_finite (H : Hypernetwork.{u}) [Finite H.edge] (x : H.node) :
    (nodeSpec H x).Finite := Set.finite_range _
/-- Node spectrum is nonempty when edges are nonempty. -/
theorem nodeSpec_nonempty (H : Hypernetwork.{u}) [Nonempty H.edge] (x : H.node) :
    (nodeSpec H x).Nonempty := Set.range_nonempty _
/-- Edge spectrum is finite when nodes are finite. -/
theorem edgeSpec_finite (H : Hypernetwork.{u}) [Finite H.node] (y : H.edge) :
    (edgeSpec H y).Finite := Set.finite_range _
/-- Edge spectrum is nonempty when nodes are nonempty. -/
theorem edgeSpec_nonempty (H : Hypernetwork.{u}) [Nonempty H.node] (y : H.edge) :
    (edgeSpec H y).Nonempty := Set.range_nonempty _
/-- Hypernetwork spectrum is finite when both nodes and edges are finite. -/
theorem hypernetworkSpec_finite (H : Hypernetwork.{u}) [Finite H.node] [Finite H.edge] :
    (hypernetworkSpec H).Finite := Set.finite_range _
/-- Hypernetwork spectrum is nonempty when both nodes and edges are nonempty. -/
theorem hypernetworkSpec_nonempty (H : Hypernetwork.{u}) [Nonempty H.node] [Nonempty H.edge] :
    (hypernetworkSpec H).Nonempty := Set.range_nonempty _

/-- Kernel values at node `x` are bounded above by `nodeCap H x`. -/
theorem kernel_le_nodeCap (H : Hypernetwork.{u}) [Finite H.edge] (x : H.node) (y : H.edge) :
    H.kernel x y ≤ nodeCap H x := le_csSup (nodeSpec_finite H x).bddAbove ⟨y, rfl⟩
theorem nodeCap_le_iff (H : Hypernetwork.{u}) [Finite H.edge] [Nonempty H.edge]
    {x : H.node} {c : ℝ} : nodeCap H x ≤ c ↔ ∀ y : H.edge, H.kernel x y ≤ c :=
  ⟨fun h y ↦ (kernel_le_nodeCap H x y).trans h,
   fun h ↦ csSup_le (nodeSpec_nonempty H x) (by rintro _ ⟨y, rfl⟩; exact h y)⟩
/-- Every node in a finite nonempty-edge hypernetwork attains its `nodeCap`. -/
theorem exists_edge_kernel_eq_nodeCap (H : Hypernetwork.{u}) [Finite H.edge] [Nonempty H.edge]
    (x : H.node) : ∃ y : H.edge, H.kernel x y = nodeCap H x := by
  obtain ⟨m, ⟨y, rfl⟩, hmax⟩ := (nodeSpec_finite H x).isCompact.exists_isMaxOn
    (nodeSpec_nonempty H x) continuousOn_id
  exact ⟨y, le_antisymm (kernel_le_nodeCap H x y) (csSup_le (nodeSpec_nonempty H x) hmax)⟩
/-- Kernel values at edge `y` are bounded above by `edgeCap H y`. -/
theorem kernel_le_edgeCap (H : Hypernetwork.{u}) [Finite H.node] (x : H.node) (y : H.edge) :
    H.kernel x y ≤ edgeCap H y :=
  let _ : Finite H.transpose.edge := ‹Finite H.node›; kernel_le_nodeCap H.transpose y x
theorem edgeCap_le_iff (H : Hypernetwork.{u}) [Finite H.node] [Nonempty H.node]
    {y : H.edge} {c : ℝ} : edgeCap H y ≤ c ↔ ∀ x : H.node, H.kernel x y ≤ c :=
  let _ : Finite H.transpose.edge := ‹_›; let _ : Nonempty H.transpose.edge := ‹_›
  nodeCap_le_iff H.transpose
/-- Every edge in a nonempty finite-node hypernetwork attains its `edgeCap`. -/
theorem exists_node_kernel_eq_edgeCap (H : Hypernetwork.{u}) [Finite H.node] [Nonempty H.node]
    (y : H.edge) : ∃ x : H.node, H.kernel x y = edgeCap H y :=
  let _ : Finite H.transpose.edge := ‹_›; let _ : Nonempty H.transpose.edge := ‹_›
  exists_edge_kernel_eq_nodeCap H.transpose y
/-- Every kernel entry of a finite hypernetwork is bounded above by `hypernetworkCap H`. -/
theorem kernel_le_hypernetworkCap (H : Hypernetwork.{u}) [Finite H.node] [Finite H.edge]
    (x : H.node) (y : H.edge) : H.kernel x y ≤ hypernetworkCap H :=
  le_csSup (hypernetworkSpec_finite H).bddAbove ⟨(x, y), rfl⟩
theorem hypernetworkCap_le_iff (H : Hypernetwork.{u}) [Finite H.node] [Finite H.edge]
    [Nonempty H.node] [Nonempty H.edge] {c : ℝ} :
    hypernetworkCap H ≤ c ↔ ∀ x : H.node, ∀ y : H.edge, H.kernel x y ≤ c :=
  ⟨fun h x y ↦ (kernel_le_hypernetworkCap H x y).trans h,
   fun h ↦ csSup_le (hypernetworkSpec_nonempty H) (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact h x y)⟩
/-- A finite nonempty hypernetwork attains `hypernetworkCap` at some `(x, y)`. -/
theorem exists_kernel_eq_hypernetworkCap (H : Hypernetwork.{u}) [Finite H.node] [Finite H.edge]
    [Nonempty H.node] [Nonempty H.edge] :
    ∃ (x : H.node) (y : H.edge), H.kernel x y = hypernetworkCap H := by
  obtain ⟨m, ⟨⟨x, y⟩, rfl⟩, hmax⟩ := (hypernetworkSpec_finite H).isCompact.exists_isMaxOn
    (hypernetworkSpec_nonempty H) continuousOn_id
  exact ⟨x, y, le_antisymm (kernel_le_hypernetworkCap H x y)
    (csSup_le (hypernetworkSpec_nonempty H) hmax)⟩
/-- Expresses `hypernetworkCap H` as the supremum of `nodeCap H`. -/
theorem hypernetworkCap_eq_sSup_nodeCap (H : Hypernetwork.{u}) [Finite H.node] [Finite H.edge]
    [Nonempty H.node] [Nonempty H.edge] : hypernetworkCap H = sSup (Set.range (nodeCap H)) := by
  refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) ?_)
  · rw [hypernetworkCap_le_iff]
    exact fun x y ↦
      (kernel_le_nodeCap H x y).trans (le_csSup (Set.finite_range _).bddAbove ⟨x, rfl⟩)
  · rintro _ ⟨x, rfl⟩; exact (nodeCap_le_iff H).mpr fun y ↦ kernel_le_hypernetworkCap H x y
/-- Expresses `hypernetworkCap H` as the supremum of `edgeCap H`. -/
theorem hypernetworkCap_eq_sSup_edgeCap (H : Hypernetwork.{u}) [Finite H.node] [Finite H.edge]
    [Nonempty H.node] [Nonempty H.edge] : hypernetworkCap H = sSup (Set.range (edgeCap H)) := by
  let _ : Finite H.transpose.node := ‹_›; let _ : Nonempty H.transpose.node := ‹_›
  have h := hypernetworkCap_eq_sSup_nodeCap H.transpose
  rwa [hypernetworkCap_transpose, ← edgeCap_eq_nodeCap_transpose] at h
/-- Node circum-radius is bounded above by every node capacity. -/
theorem nodeRad_le_nodeCap (H : Hypernetwork.{u}) [Finite H.node] (x : H.node) :
    nodeRad H ≤ nodeCap H x := csInf_le (Set.finite_range _).bddBelow ⟨x, rfl⟩
theorem le_nodeRad_iff (H : Hypernetwork.{u}) [Finite H.node] [Nonempty H.node] {c : ℝ} :
    c ≤ nodeRad H ↔ ∀ x : H.node, c ≤ nodeCap H x :=
  ⟨fun h x ↦ h.trans (nodeRad_le_nodeCap H x),
   fun h ↦ le_csInf (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact h x)⟩
/-- Some node attains `nodeRad H` in finite nonempty hypernetworks. -/
theorem exists_node_nodeCap_eq_nodeRad (H : Hypernetwork.{u}) [Finite H.node] [Nonempty H.node] :
    ∃ x : H.node, nodeCap H x = nodeRad H := by
  obtain ⟨m, ⟨x, rfl⟩, hmin⟩ := (Set.finite_range (nodeCap H)).isCompact.exists_isMinOn
    (Set.range_nonempty _) continuousOn_id
  exact ⟨x, le_antisymm (le_csInf (Set.range_nonempty _) hmin) (nodeRad_le_nodeCap H x)⟩
/-- Edge circum-radius is bounded above by every edge capacity. -/
theorem edgeRad_le_edgeCap (H : Hypernetwork.{u}) [Finite H.edge] (y : H.edge) :
    edgeRad H ≤ edgeCap H y :=
  let _ : Finite H.transpose.node := ‹_›; nodeRad_le_nodeCap H.transpose y
theorem le_edgeRad_iff (H : Hypernetwork.{u}) [Finite H.edge] [Nonempty H.edge] {c : ℝ} :
    c ≤ edgeRad H ↔ ∀ y : H.edge, c ≤ edgeCap H y :=
  let _ : Finite H.transpose.node := ‹_›; let _ : Nonempty H.transpose.node := ‹_›
  le_nodeRad_iff H.transpose
/-- Some edge attains `edgeRad H` in finite nonempty hypernetworks. -/
theorem exists_edge_edgeCap_eq_edgeRad (H : Hypernetwork.{u}) [Finite H.edge] [Nonempty H.edge] :
    ∃ y : H.edge, edgeCap H y = edgeRad H :=
  let _ : Finite H.transpose.node := ‹_›; let _ : Nonempty H.transpose.node := ‹_›
  exists_node_nodeCap_eq_nodeRad H.transpose
/-- Node circum-radius is bounded above by hypernetwork capacity. -/
theorem nodeRad_le_hypernetworkCap (H : Hypernetwork.{u}) [Finite H.node] [Finite H.edge]
    [Nonempty H.node] [Nonempty H.edge] : nodeRad H ≤ hypernetworkCap H := by
  obtain ⟨x⟩ := ‹Nonempty H.node›
  exact (nodeRad_le_nodeCap H x).trans
    (hypernetworkCap_eq_sSup_nodeCap H ▸ le_csSup (Set.finite_range _).bddAbove ⟨x, rfl⟩)
/-- Edge circum-radius is bounded above by hypernetwork capacity. -/
theorem edgeRad_le_hypernetworkCap (H : Hypernetwork.{u}) [Finite H.node] [Finite H.edge]
    [Nonempty H.node] [Nonempty H.edge] : edgeRad H ≤ hypernetworkCap H := by
  let _ : Finite H.transpose.node := ‹_›; let _ : Nonempty H.transpose.node := ‹_›
  have h := nodeRad_le_hypernetworkCap H.transpose
  rwa [← edgeRad_eq_nodeRad_transpose, hypernetworkCap_transpose] at h
/-- For symmetric network kernels, edge capacity coincides with node capacity. -/
theorem networkEdgeCap_eq_networkNodeCap {N : Network.{u}}
    (hsym : ∀ x y : N.node, N.kernel x y = N.kernel y x) : networkEdgeCap N = networkNodeCap N := by
  funext x; change sSup (Set.range fun y : N.node ↦ N.kernel y x) =
    sSup (Set.range fun y : N.node ↦ N.kernel x y)
  congr 1; ext r; simp [hsym]
/-- For symmetric network kernels, edge circum-radius coincides with node circum-radius. -/
theorem networkEdgeRad_eq_networkRad {N : Network.{u}}
    (hsym : ∀ x y : N.node, N.kernel x y = N.kernel y x) : networkEdgeRad N = networkRad N := by
  rw [networkEdgeRad_def, networkRad_def, edgeRad_def, nodeRad_def]
  congr 2; exact networkEdgeCap_eq_networkNodeCap hsym
/-- For symmetric network kernels, edge spectrum coincides with node spectrum. -/
theorem networkEdgeSpec_eq_networkNodeSpec {N : Network.{u}}
    (hsym : ∀ x y : N.node, N.kernel x y = N.kernel y x) :
    networkEdgeSpec N = networkNodeSpec N := by funext x; ext r; simp [hsym]

end HypernetworkInvariants

section LowerBoundsAndInvariance

local instance instFiniteOfNetworkNode (N : Network.{u}) [Finite N.node] :
    Finite (Hypernetwork.ofNetwork N).node := ‹_›
local instance instFiniteOfNetworkEdge (N : Network.{u}) [Finite N.node] :
    Finite (Hypernetwork.ofNetwork N).edge := ‹_›
local instance instNonemptyOfNetworkNode (N : Network.{u}) [Nonempty N.node] :
    Nonempty (Hypernetwork.ofNetwork N).node := ‹_›
local instance instNonemptyOfNetworkEdge (N : Network.{u}) [Nonempty N.node] :
    Nonempty (Hypernetwork.ofNetwork N).edge := ‹_›
local instance instFiniteNodeAffinityNode (H : Hypernetwork.{u}) [Finite H.node] :
    Finite (nodeAffinityGraph H).node := ‹_›
local instance instNonemptyNodeAffinityNode (H : Hypernetwork.{u}) [Nonempty H.node] :
    Nonempty (nodeAffinityGraph H).node := ‹_›
local instance instFiniteEdgeAffinityNode (H : Hypernetwork.{u}) [Finite H.edge] :
    Finite (edgeAffinityGraph H).node := ‹_›
local instance instNonemptyEdgeAffinityNode (H : Hypernetwork.{u}) [Nonempty H.edge] :
    Nonempty (edgeAffinityGraph H).node := ‹_›
local instance instFiniteCliqueNode (H : Hypernetwork.{u}) [Finite H.node] [Finite H.edge] :
    Finite (cliqueGraph H).node := ‹_›
local instance instNonemptyCliqueNode (H : Hypernetwork.{u}) [Finite H.edge] [Nonempty H.node] :
    Nonempty (cliqueGraph H).node := ‹_›
local instance instFiniteLineNode (H : Hypernetwork.{u}) [Finite H.node] [Finite H.edge] :
    Finite (lineGraph H).node := ‹_›
local instance instNonemptyLineNode (H : Hypernetwork.{u}) [Finite H.node] [Nonempty H.edge] :
    Nonempty (lineGraph H).node := ‹_›

/-- Local node-matching distance
$F_n(x, x') = \min_{T \in \mathcal{R}(Y, Y')} \max_{(y, y') \in T}
|\omega(x, y) - \omega'(x', y')|$. -/
noncomputable def nodeMatchDist (H H' : Hypernetwork.{u}) (x : H.node) (x' : H'.node) : ℝ :=
  corrMinMax fun y y' ↦ |H.kernel x y - H'.kernel x' y'|
/-- Local edge-matching distance
$F_e(y, y') = \min_{S \in \mathcal{R}(X, X')} \max_{(x, x') \in S}
|\omega(x, y) - \omega'(x', y')|$. -/
noncomputable def edgeMatchDist (H H' : Hypernetwork.{u}) (y : H.edge) (y' : H'.edge) : ℝ :=
  nodeMatchDist H.transpose H'.transpose y y'
/-- Local node-matching lower bound
$\frac{1}{2} \min_{S \in \mathcal{R}(X, X')} \max_{(x, x') \in S} F_n(x, x')$. -/
noncomputable def localNodeMatchLowerBound (H H' : Hypernetwork.{u}) : ℝ :=
  (1 / 2 : ℝ) * corrMinMax (nodeMatchDist H H')
/-- Local edge-matching lower bound
$\frac{1}{2} \min_{T \in \mathcal{R}(Y, Y')} \max_{(y, y') \in T} F_e(y, y')$. -/
noncomputable def localEdgeMatchLowerBound (H H' : Hypernetwork.{u}) : ℝ :=
  localNodeMatchLowerBound H.transpose H'.transpose
/-- Local node-spectrum distance $\mathcal{L}_n(H, H')$. -/
noncomputable def localNodeSpecDist (H H' : Hypernetwork.{u}) : ℝ :=
  (1 / 2 : ℝ) * corrMinMax fun x x' ↦ Metric.hausdorffDist (nodeSpec H x) (nodeSpec H' x')
/-- Local edge-spectrum distance $\mathcal{L}_e(H, H')$. -/
noncomputable def localEdgeSpecDist (H H' : Hypernetwork.{u}) : ℝ :=
  localNodeSpecDist H.transpose H'.transpose

theorem nodeMatchDist_def (H H' : Hypernetwork.{u}) (x : H.node) (x' : H'.node) :
    nodeMatchDist H H' x x' = corrMinMax fun y y' ↦ |H.kernel x y - H'.kernel x' y'| := rfl
theorem edgeMatchDist_def (H H' : Hypernetwork.{u}) (y : H.edge) (y' : H'.edge) :
    edgeMatchDist H H' y y' = nodeMatchDist H.transpose H'.transpose y y' := rfl
/-- Expresses `edgeMatchDist` directly via `corrMinMax` over nodes. -/
theorem edgeMatchDist_eq_corrMinMax (H H' : Hypernetwork.{u}) (y : H.edge) (y' : H'.edge) :
    edgeMatchDist H H' y y' = corrMinMax fun x x' ↦ |H.kernel x y - H'.kernel x' y'| := rfl
/-- Definitional equation for `localNodeMatchLowerBound`. -/
theorem localNodeMatchLowerBound_def (H H' : Hypernetwork.{u}) :
    localNodeMatchLowerBound H H' = (1 / 2 : ℝ) * corrMinMax (nodeMatchDist H H') := rfl
/-- Definitional equation for `localEdgeMatchLowerBound`. -/
theorem localEdgeMatchLowerBound_def (H H' : Hypernetwork.{u}) :
    localEdgeMatchLowerBound H H' = localNodeMatchLowerBound H.transpose H'.transpose := rfl
/-- Expresses `localEdgeMatchLowerBound` via `corrMinMax` of `edgeMatchDist`. -/
theorem localEdgeMatchLowerBound_eq_corrMinMax (H H' : Hypernetwork.{u}) :
    localEdgeMatchLowerBound H H' = (1 / 2 : ℝ) * corrMinMax (edgeMatchDist H H') := rfl
/-- Definitional equation for `localNodeSpecDist`. -/
theorem localNodeSpecDist_def (H H' : Hypernetwork.{u}) :
    localNodeSpecDist H H' = (1 / 2 : ℝ) *
      corrMinMax fun x x' ↦ Metric.hausdorffDist (nodeSpec H x) (nodeSpec H' x') := rfl
/-- Definitional equation for `localEdgeSpecDist`. -/
theorem localEdgeSpecDist_def (H H' : Hypernetwork.{u}) :
    localEdgeSpecDist H H' = localNodeSpecDist H.transpose H'.transpose := rfl
/-- Expresses `localEdgeSpecDist` via `corrMinMax` of edge-spectrum Hausdorff distances. -/
theorem localEdgeSpecDist_eq_corrMinMax (H H' : Hypernetwork.{u}) :
    localEdgeSpecDist H H' = (1 / 2 : ℝ) *
      corrMinMax fun y y' ↦ Metric.hausdorffDist (edgeSpec H y) (edgeSpec H' y') := rfl
/-- Transposing both hypernetworks preserves `hypernetworkDist`. -/
theorem hypernetworkDist_transpose (H H' : Hypernetwork.{u}) :
    hypernetworkDist H.transpose H'.transpose = hypernetworkDist H H' := by
  rw [hypernetworkDist_def, hypernetworkDist_def, hypernetworkEDist_transpose]

/-- Nonnegativity of `nodeMatchDist`. -/
theorem nodeMatchDist_nonneg (H H' : Hypernetwork.{u}) [Finite H.edge] [Finite H'.edge]
    [Nonempty H.edge] [Nonempty H'.edge] (x : H.node) (x' : H'.node) :
    0 ≤ nodeMatchDist H H' x x' := corrMinMax_nonneg fun _ _ ↦ abs_nonneg _
/-- Nonnegativity of `edgeMatchDist`. -/
theorem edgeMatchDist_nonneg (H H' : Hypernetwork.{u}) [Finite H.node] [Finite H'.node]
    [Nonempty H.node] [Nonempty H'.node] (y : H.edge) (y' : H'.edge) :
    0 ≤ edgeMatchDist H H' y y' := by
  rw [edgeMatchDist_eq_corrMinMax]; exact corrMinMax_nonneg fun _ _ ↦ abs_nonneg _
/-- Nonnegativity of `localNodeSpecDist`. -/
theorem localNodeSpecDist_nonneg (H H' : Hypernetwork.{u}) [Finite H.node] [Finite H'.node]
    [Nonempty H.node] [Nonempty H'.node] : 0 ≤ localNodeSpecDist H H' :=
  mul_nonneg (by norm_num) (corrMinMax_nonneg fun _ _ ↦ Metric.hausdorffDist_nonneg)
/-- Nonnegativity of `localEdgeSpecDist`. -/
theorem localEdgeSpecDist_nonneg (H H' : Hypernetwork.{u}) [Finite H.edge] [Finite H'.edge]
    [Nonempty H.edge] [Nonempty H'.edge] : 0 ≤ localEdgeSpecDist H H' := by
  rw [localEdgeSpecDist_eq_corrMinMax]
  exact mul_nonneg (by norm_num) (corrMinMax_nonneg fun _ _ ↦ Metric.hausdorffDist_nonneg)
/-- Symmetry of `localNodeSpecDist`. -/
theorem localNodeSpecDist_comm (H H' : Hypernetwork.{u}) [Finite H.node] [Finite H'.node]
    [Nonempty H.node] [Nonempty H'.node] : localNodeSpecDist H H' = localNodeSpecDist H' H := by
  simp only [localNodeSpecDist_def]; congr 1; rw [← corrMinMax_flip]
  exact congrArg corrMinMax (funext fun _ ↦ funext fun _ ↦ Metric.hausdorffDist_comm)
/-- Symmetry of `localEdgeSpecDist`. -/
theorem localEdgeSpecDist_comm (H H' : Hypernetwork.{u}) [Finite H.edge] [Finite H'.edge]
    [Nonempty H.edge] [Nonempty H'.edge] : localEdgeSpecDist H H' = localEdgeSpecDist H' H :=
  let _ : Finite H.transpose.node := ‹_›; let _ : Finite H'.transpose.node := ‹_›
  let _ : Nonempty H.transpose.node := ‹_›; let _ : Nonempty H'.transpose.node := ‹_›
  localNodeSpecDist_comm H.transpose H'.transpose
/-- Identifies `nodeMatchDist H H' x x'` with Hausdorff distance of node spectra. -/
theorem nodeMatchDist_eq_hausdorffDist_nodeSpec (H H' : Hypernetwork.{u}) [Finite H.edge]
    [Finite H'.edge] [Nonempty H.edge] [Nonempty H'.edge] (x : H.node) (x' : H'.node) :
    nodeMatchDist H H' x x' = Metric.hausdorffDist (nodeSpec H x) (nodeSpec H' x') :=
  corrMinMax_abs_sub_eq_hausdorffDist_range (H.kernel x) (H'.kernel x')
/-- Identifies `edgeMatchDist H H' y y'` with Hausdorff distance of edge spectra. -/
theorem edgeMatchDist_eq_hausdorffDist_edgeSpec (H H' : Hypernetwork.{u}) [Finite H.node]
    [Finite H'.node] [Nonempty H.node] [Nonempty H'.node] (y : H.edge) (y' : H'.edge) :
    edgeMatchDist H H' y y' = Metric.hausdorffDist (edgeSpec H y) (edgeSpec H' y') :=
  let _ : Finite H.transpose.edge := ‹_›; let _ : Finite H'.transpose.edge := ‹_›
  let _ : Nonempty H.transpose.edge := ‹_›; let _ : Nonempty H'.transpose.edge := ‹_›
  nodeMatchDist_eq_hausdorffDist_nodeSpec H.transpose H'.transpose y y'
/-- Equality of `localNodeSpecDist` and `localNodeMatchLowerBound` on finite nonempty edges. -/
theorem localNodeSpecDist_eq_localNodeMatchLowerBound (H H' : Hypernetwork.{u})
    [Finite H.edge] [Finite H'.edge] [Nonempty H.edge] [Nonempty H'.edge] :
    localNodeSpecDist H H' = localNodeMatchLowerBound H H' := by
  simp only [localNodeSpecDist_def, localNodeMatchLowerBound_def]
  congr 2; funext x x'; exact (nodeMatchDist_eq_hausdorffDist_nodeSpec H H' x x').symm
/-- Equality of `localEdgeSpecDist` and `localEdgeMatchLowerBound` on finite nonempty nodes. -/
theorem localEdgeSpecDist_eq_localEdgeMatchLowerBound (H H' : Hypernetwork.{u})
    [Finite H.node] [Finite H'.node] [Nonempty H.node] [Nonempty H'.node] :
    localEdgeSpecDist H H' = localEdgeMatchLowerBound H H' :=
  let _ : Finite H.transpose.edge := ‹_›; let _ : Finite H'.transpose.edge := ‹_›
  let _ : Nonempty H.transpose.edge := ‹_›; let _ : Nonempty H'.transpose.edge := ‹_›
  localNodeSpecDist_eq_localNodeMatchLowerBound H.transpose H'.transpose
/-- Bound comparing `localNodeSpecDist` against `localNodeMatchLowerBound`. -/
theorem localNodeSpecDist_le_localNodeMatchLowerBound (H H' : Hypernetwork.{u})
    [Finite H.edge] [Finite H'.edge] [Nonempty H.edge] [Nonempty H'.edge] :
    localNodeSpecDist H H' ≤ localNodeMatchLowerBound H H' :=
  (localNodeSpecDist_eq_localNodeMatchLowerBound H H').le
/-- Bound comparing `localEdgeSpecDist` against `localEdgeMatchLowerBound`. -/
theorem localEdgeSpecDist_le_localEdgeMatchLowerBound (H H' : Hypernetwork.{u})
    [Finite H.node] [Finite H'.node] [Nonempty H.node] [Nonempty H'.node] :
    localEdgeSpecDist H H' ≤ localEdgeMatchLowerBound H H' :=
  (localEdgeSpecDist_eq_localEdgeMatchLowerBound H H').le
/-- Half Hausdorff distance of node-capacity ranges bounded by correspondence minimax. -/
theorem half_hausdorffDist_range_nodeCap_le (H H' : Hypernetwork.{u}) [Finite H.node]
    [Finite H'.node] [Nonempty H.node] [Nonempty H'.node] :
    (1 / 2 : ℝ) * Metric.hausdorffDist (Set.range (nodeCap H)) (Set.range (nodeCap H')) ≤
      (1 / 2 : ℝ) * corrMinMax (fun x x' ↦ |nodeCap H x - nodeCap H' x'|) :=
  mul_le_mul_of_nonneg_left
    (corrMinMax_abs_sub_eq_hausdorffDist_range (nodeCap H) (nodeCap H')).ge (by norm_num)
/-- Half Hausdorff distance of edge-capacity ranges bounded by correspondence minimax. -/
theorem half_hausdorffDist_range_edgeCap_le (H H' : Hypernetwork.{u}) [Finite H.edge]
    [Finite H'.edge] [Nonempty H.edge] [Nonempty H'.edge] :
    (1 / 2 : ℝ) * Metric.hausdorffDist (Set.range (edgeCap H)) (Set.range (edgeCap H')) ≤
      (1 / 2 : ℝ) * corrMinMax (fun y y' ↦ |edgeCap H y - edgeCap H' y'|) :=
  let _ : Finite H.transpose.node := ‹_›; let _ : Finite H'.transpose.node := ‹_›
  let _ : Nonempty H.transpose.node := ‹_›; let _ : Nonempty H'.transpose.node := ‹_›
  half_hausdorffDist_range_nodeCap_le H.transpose H'.transpose

section HypernetworkLowerBounds

variable (H H' : Hypernetwork.{u})
  [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge]
  [Nonempty H.node] [Nonempty H.edge] [Nonempty H'.node] [Nonempty H'.edge]

/-- Nonnegativity of `localNodeMatchLowerBound`. -/
theorem localNodeMatchLowerBound_nonneg : 0 ≤ localNodeMatchLowerBound H H' :=
  mul_nonneg (by norm_num) (corrMinMax_nonneg fun _ _ ↦ nodeMatchDist_nonneg H H' _ _)
/-- Nonnegativity of `localEdgeMatchLowerBound`. -/
theorem localEdgeMatchLowerBound_nonneg : 0 ≤ localEdgeMatchLowerBound H H' := by
  rw [localEdgeMatchLowerBound_eq_corrMinMax]
  exact mul_nonneg (by norm_num) (corrMinMax_nonneg fun _ _ ↦ edgeMatchDist_nonneg H H' _ _)

/-- Repaired lower bound: the local node-matching quantity is at most $d_{\mathcal{H}}(H, H')$.
-/
theorem localNodeMatchLowerBound_le_hypernetworkDist :
    localNodeMatchLowerBound H H' ≤ hypernetworkDist H H' := by
  classical
  let CNode := {S : Set (H.node × H'.node) // Metric.IsCorrespondence S}
  let CEdge := {T : Set (H.edge × H'.edge) // Metric.IsCorrespondence T}
  let _ : Finite CNode := Subtype.finite; let _ : Finite CEdge := Subtype.finite
  let _ := Fintype.ofFinite (CNode × CEdge)
  let _ : Nonempty (CNode × CEdge) := ⟨(⟨Set.univ, isCorr_univ⟩, ⟨Set.univ, isCorr_univ⟩)⟩
  obtain ⟨⟨⟨S₀, hS₀⟩, ⟨T₀, hT₀⟩⟩, -, hp₀⟩ := Finset.univ.exists_min_image
    (fun p : CNode × CEdge ↦ hypernetworkEDistortion H H' p.1.1 p.2.1) Finset.univ_nonempty
  have hinf : (⨅ (S : Set (H.node × H'.node)) (_ : Metric.IsCorrespondence S)
      (T : Set (H.edge × H'.edge)) (_ : Metric.IsCorrespondence T),
        hypernetworkEDistortion H H' S T) = hypernetworkEDistortion H H' S₀ T₀ :=
    le_antisymm (iInf₂_le_of_le S₀ hS₀ (iInf₂_le T₀ hT₀))
      (le_iInf₂ fun S hS ↦ le_iInf₂ fun T hT ↦ hp₀ (⟨S, hS⟩, ⟨T, hT⟩) (Finset.mem_univ _))
  have hfin := hypernetworkEDistortion_ne_top_of_isBounded
    (Hypernetwork.IsBounded.of_finite H) (Hypernetwork.IsBounded.of_finite H') S₀ T₀
  have hdist_eq : hypernetworkDist H H' = (1 / 2 : ℝ) * hypernetworkDistortion H H' S₀ T₀ := by
    rw [hypernetworkDist_def, hypernetworkEDist_def, hinf, hypernetworkDistortion_def,
      ENNReal.toReal_div, ENNReal.toReal_ofNat, one_div_mul_eq_div]
  have hpt : ∀ p ∈ S₀, nodeMatchDist H H' p.1 p.2 ≤ hypernetworkDistortion H H' S₀ T₀ := by
    intro p hp; refine corrMinMax_le_of_isCorrespondence hT₀ fun q hq ↦ ?_
    have hed : ENNReal.ofReal |H.kernel p.1 q.1 - H'.kernel p.2 q.2| ≤
        hypernetworkEDistortion H H' S₀ T₀ := by
      simpa only [edist_dist, Real.dist_eq] using edist_kernel_le_hypernetworkEDistortion hp hq
    simpa only [hypernetworkDistortion_def, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hfin hed
  rw [hdist_eq, localNodeMatchLowerBound_def]
  exact mul_le_mul_of_nonneg_left (corrMinMax_le_of_isCorrespondence hS₀ hpt) (by norm_num)

/-- Local node-spectrum distance $\mathcal{L}_n(H, H') \le d_{\mathcal{H}}(H, H')$. -/
theorem localNodeSpecDist_le_hypernetworkDist : localNodeSpecDist H H' ≤ hypernetworkDist H H' :=
  (localNodeSpecDist_le_localNodeMatchLowerBound H H').trans
    (localNodeMatchLowerBound_le_hypernetworkDist H H')
/-- Correspondence minimax bound on node capacities below $\mathcal{L}_n(H, H')$. -/
theorem half_correspondence_nodeCap_le_localNodeSpecDist :
    (1 / 2 : ℝ) * corrMinMax (fun x x' ↦ |nodeCap H x - nodeCap H' x'|) ≤
      localNodeSpecDist H H' :=
  mul_le_mul_of_nonneg_left (corrMinMax_mono fun x x' ↦
    abs_sSup_sub_sSup_le_hausdorffDist (nodeSpec_nonempty H x) (nodeSpec_nonempty H' x')
      (nodeSpec_finite H x).isBounded (nodeSpec_finite H' x').isBounded) (by norm_num)
/-- Capacity and node-circum-radius gap bounded by Hausdorff distance of `nodeCap` ranges. -/
theorem half_abs_cap_and_rad_le_hausdorffDist_range_nodeCap :
    (1 / 2 : ℝ) * max |hypernetworkCap H - hypernetworkCap H'| |nodeRad H - nodeRad H'| ≤
      (1 / 2 : ℝ) * Metric.hausdorffDist (Set.range (nodeCap H)) (Set.range (nodeCap H')) := by
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num)
  · rw [hypernetworkCap_eq_sSup_nodeCap H, hypernetworkCap_eq_sSup_nodeCap H']
    exact abs_sSup_sub_sSup_le_hausdorffDist (Set.range_nonempty _) (Set.range_nonempty _)
      (Set.finite_range _).isBounded (Set.finite_range _).isBounded
  · exact abs_sInf_sub_sInf_le_hausdorffDist (Set.range_nonempty _) (Set.range_nonempty _)
      (Set.finite_range _).isBounded (Set.finite_range _).isBounded
/-- Half Hausdorff distance between hypernetwork spectra bounded by $\mathcal{L}_n(H, H')$. -/
theorem half_hausdorffDist_hypernetworkSpec_le_localNodeSpecDist :
    (1 / 2 : ℝ) * Metric.hausdorffDist (hypernetworkSpec H) (hypernetworkSpec H') ≤
      localNodeSpecDist H H' := by
  obtain ⟨S, hS, heq⟩ := exists_isCorrespondence_corrMinMax_eq
    (fun x x' ↦ Metric.hausdorffDist (nodeSpec H x) (nodeSpec H' x'))
  rw [localNodeSpecDist_def, heq]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  let M := sSup ((fun p : H.node × H'.node ↦
    Metric.hausdorffDist (nodeSpec H p.1) (nodeSpec H' p.2)) '' S)
  have hM0 : 0 ≤ M := (corrMinMax_nonneg fun _ _ ↦ Metric.hausdorffDist_nonneg).trans_eq heq
  have hbdd := (finite_corr_nonempty_and_bddAbove hS
    (fun x x' ↦ Metric.hausdorffDist (nodeSpec H x) (nodeSpec H' x'))).2
  refine Metric.hausdorffDist_le_of_mem_dist hM0 ?_ ?_
  · rintro _ ⟨⟨x, y⟩, rfl⟩; obtain ⟨x', hx'⟩ := hS.1 x
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (nodeSpec_nonempty H x)
      (nodeSpec_nonempty H' x') (nodeSpec_finite H x).isBounded (nodeSpec_finite H' x').isBounded
    obtain ⟨r', hr'_mem, hr'⟩ := (nodeSpec_finite H' x').isCompact.exists_infDist_eq_dist
      (nodeSpec_nonempty H' x') (H.kernel x y)
    obtain ⟨y', rfl⟩ := hr'_mem; refine ⟨_, ⟨(x', y'), rfl⟩, ?_⟩; rw [← hr']
    have hy_mem : H.kernel x y ∈ nodeSpec H x := ⟨y, rfl⟩
    exact (Metric.infDist_le_hausdorffDist_of_mem hy_mem hfin).trans
      (le_csSup hbdd ⟨(x, x'), hx', rfl⟩)
  · rintro _ ⟨⟨x', y'⟩, rfl⟩; obtain ⟨x, hx⟩ := hS.2 x'
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (nodeSpec_nonempty H' x')
      (nodeSpec_nonempty H x) (nodeSpec_finite H' x').isBounded (nodeSpec_finite H x).isBounded
    obtain ⟨r, hr_mem, hr⟩ := (nodeSpec_finite H x).isCompact.exists_infDist_eq_dist
      (nodeSpec_nonempty H x) (H'.kernel x' y')
    obtain ⟨y, rfl⟩ := hr_mem; refine ⟨_, ⟨(x, y), rfl⟩, ?_⟩; rw [← hr]
    have hy'_mem : H'.kernel x' y' ∈ nodeSpec H' x' := ⟨y', rfl⟩
    have hle : Metric.hausdorffDist (nodeSpec H x) (nodeSpec H' x') ≤ M :=
      le_csSup hbdd ⟨(x, x'), hx, rfl⟩
    rw [Metric.hausdorffDist_comm] at hle
    exact (Metric.infDist_le_hausdorffDist_of_mem hy'_mem hfin).trans hle
/-- Half capacity gap bounded by half Hausdorff distance of hypernetwork spectra. -/
theorem half_abs_cap_le_hausdorffDist_hypernetworkSpec :
    (1 / 2 : ℝ) * |hypernetworkCap H - hypernetworkCap H'| ≤
      (1 / 2 : ℝ) * Metric.hausdorffDist (hypernetworkSpec H) (hypernetworkSpec H') :=
  mul_le_mul_of_nonneg_left (abs_sSup_sub_sSup_le_hausdorffDist (hypernetworkSpec_nonempty H)
    (hypernetworkSpec_nonempty H') (hypernetworkSpec_finite H).isBounded
    (hypernetworkSpec_finite H').isBounded) (by norm_num)
/-- Half Hausdorff distance of `nodeCap` ranges is a lower bound on $d_{\mathcal{H}}(H, H')$. -/
theorem half_hausdorffDist_range_nodeCap_le_hypernetworkDist :
    (1 / 2 : ℝ) * Metric.hausdorffDist (Set.range (nodeCap H)) (Set.range (nodeCap H')) ≤
      hypernetworkDist H H' :=
  (half_hausdorffDist_range_nodeCap_le H H').trans
    ((half_correspondence_nodeCap_le_localNodeSpecDist H H').trans
      (localNodeSpecDist_le_hypernetworkDist H H'))
/-- Half Hausdorff distance of hypernetwork spectra is a lower bound on $d_{\mathcal{H}}$. -/
theorem half_hausdorffDist_hypernetworkSpec_le_hypernetworkDist :
    (1 / 2 : ℝ) * Metric.hausdorffDist (hypernetworkSpec H) (hypernetworkSpec H') ≤
      hypernetworkDist H H' :=
  (half_hausdorffDist_hypernetworkSpec_le_localNodeSpecDist H H').trans
    (localNodeSpecDist_le_hypernetworkDist H H')
/-- Half capacity gap is a lower bound on $d_{\mathcal{H}}(H, H')$. -/
theorem half_abs_hypernetworkCap_le_hypernetworkDist :
    (1 / 2 : ℝ) * |hypernetworkCap H - hypernetworkCap H'| ≤ hypernetworkDist H H' :=
  (half_abs_cap_le_hausdorffDist_hypernetworkSpec H H').trans
    (half_hausdorffDist_hypernetworkSpec_le_hypernetworkDist H H')
/-- Half node circum-radius gap is a lower bound on $d_{\mathcal{H}}(H, H')$. -/
theorem half_abs_nodeRad_le_hypernetworkDist :
    (1 / 2 : ℝ) * |nodeRad H - nodeRad H'| ≤ hypernetworkDist H H' :=
  ((mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans
    (half_abs_cap_and_rad_le_hausdorffDist_range_nodeCap H H')).trans
    (half_hausdorffDist_range_nodeCap_le_hypernetworkDist H H')
/-- Local edge-matching lower bound is at most $d_{\mathcal{H}}(H, H')$. -/
theorem localEdgeMatchLowerBound_le_hypernetworkDist :
    localEdgeMatchLowerBound H H' ≤ hypernetworkDist H H' := by
  let _ : Finite H.transpose.node := ‹_›; let _ : Finite H'.transpose.node := ‹_›
  let _ : Nonempty H.transpose.node := ‹_›; let _ : Nonempty H'.transpose.node := ‹_›
  rw [localEdgeMatchLowerBound_def, ← hypernetworkDist_transpose H H']
  exact localNodeMatchLowerBound_le_hypernetworkDist H.transpose H'.transpose
/-- Local edge-spectrum distance $\mathcal{L}_e(H, H') \le d_{\mathcal{H}}(H, H')$. -/
theorem localEdgeSpecDist_le_hypernetworkDist : localEdgeSpecDist H H' ≤ hypernetworkDist H H' :=
  (localEdgeSpecDist_le_localEdgeMatchLowerBound H H').trans
    (localEdgeMatchLowerBound_le_hypernetworkDist H H')
/-- Correspondence minimax bound on edge capacities below $\mathcal{L}_e(H, H')$. -/
theorem half_correspondence_edgeCap_le_localEdgeSpecDist :
    (1 / 2 : ℝ) * corrMinMax (fun y y' ↦ |edgeCap H y - edgeCap H' y'|) ≤
      localEdgeSpecDist H H' :=
  let _ : Finite H.transpose.node := ‹_›; let _ : Finite H'.transpose.node := ‹_›
  let _ : Nonempty H.transpose.node := ‹_›; let _ : Nonempty H'.transpose.node := ‹_›
  half_correspondence_nodeCap_le_localNodeSpecDist H.transpose H'.transpose
/-- Capacity and edge-circum-radius gap bounded by Hausdorff distance of `edgeCap` ranges. -/
theorem half_abs_cap_and_edgeRad_le_hausdorffDist_range_edgeCap :
    (1 / 2 : ℝ) * max |hypernetworkCap H - hypernetworkCap H'| |edgeRad H - edgeRad H'| ≤
      (1 / 2 : ℝ) * Metric.hausdorffDist (Set.range (edgeCap H)) (Set.range (edgeCap H')) := by
  let _ : Finite H.transpose.node := ‹_›; let _ : Finite H'.transpose.node := ‹_›
  let _ : Nonempty H.transpose.node := ‹_›; let _ : Nonempty H'.transpose.node := ‹_›
  have h := half_abs_cap_and_rad_le_hausdorffDist_range_nodeCap H.transpose H'.transpose
  rwa [hypernetworkCap_transpose, hypernetworkCap_transpose, ← edgeRad_eq_nodeRad_transpose,
    ← edgeRad_eq_nodeRad_transpose, ← edgeCap_eq_nodeCap_transpose,
    ← edgeCap_eq_nodeCap_transpose] at h
/-- Half Hausdorff distance between hypernetwork spectra bounded by $\mathcal{L}_e(H, H')$. -/
theorem half_hausdorffDist_hypernetworkSpec_le_localEdgeSpecDist :
    (1 / 2 : ℝ) * Metric.hausdorffDist (hypernetworkSpec H) (hypernetworkSpec H') ≤
      localEdgeSpecDist H H' := by
  let _ : Finite H.transpose.node := ‹_›; let _ : Finite H'.transpose.node := ‹_›
  let _ : Nonempty H.transpose.node := ‹_›; let _ : Nonempty H'.transpose.node := ‹_›
  have h := half_hausdorffDist_hypernetworkSpec_le_localNodeSpecDist H.transpose H'.transpose
  rwa [hypernetworkSpec_transpose, hypernetworkSpec_transpose, ← localEdgeSpecDist_def] at h
/-- Half Hausdorff distance of `edgeCap` ranges is a lower bound on $d_{\mathcal{H}}(H, H')$. -/
theorem half_hausdorffDist_range_edgeCap_le_hypernetworkDist :
    (1 / 2 : ℝ) * Metric.hausdorffDist (Set.range (edgeCap H)) (Set.range (edgeCap H')) ≤
      hypernetworkDist H H' :=
  (half_hausdorffDist_range_edgeCap_le H H').trans
    ((half_correspondence_edgeCap_le_localEdgeSpecDist H H').trans
      (localEdgeSpecDist_le_hypernetworkDist H H'))
/-- Half edge circum-radius gap is a lower bound on $d_{\mathcal{H}}(H, H')$. -/
theorem half_abs_edgeRad_le_hypernetworkDist :
    (1 / 2 : ℝ) * |edgeRad H - edgeRad H'| ≤ hypernetworkDist H H' :=
  ((mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans
    (half_abs_cap_and_edgeRad_le_hausdorffDist_range_edgeCap H H')).trans
    (half_hausdorffDist_range_edgeCap_le_hypernetworkDist H H')

end HypernetworkLowerBounds

/-! ### Counterexample to equality in the local-matching formula -/

/-- First $2 \times 2$ counterexample hypernetwork with incidence matrix $[[1, 0], [0, 1]]$. -/
abbrev eqnLocalCounterexampleLeft : Hypernetwork.{0} where
  node := Fin 2; edge := Fin 2; kernel i j := if i = j then 1 else 0
/-- Second $2 \times 2$ counterexample hypernetwork with incidence matrix $[[1, 0], [1, 0]]$. -/
abbrev eqnLocalCounterexampleRight : Hypernetwork.{0} where
  node := Fin 2; edge := Fin 2; kernel _ j := if j = 0 then 1 else 0

/-- The local node-matching lower bound vanishes on `eqnLocalCounterexampleLeft` and
`eqnLocalCounterexampleRight`. -/
theorem localNodeMatchLowerBound_eqnLocalCounterexample :
    localNodeMatchLowerBound eqnLocalCounterexampleLeft eqnLocalCounterexampleRight = 0 := by
  rw [← localNodeSpecDist_eq_localNodeMatchLowerBound, localNodeSpecDist_def]
  have hspecL : ∀ x : Fin 2, nodeSpec eqnLocalCounterexampleLeft x = {0, 1} := by
    intro x; ext r; simp only [mem_nodeSpec_iff]
    fin_cases x <;> constructor
    · rintro ⟨y, rfl⟩; fin_cases y <;> simp
    · rintro (rfl | rfl) <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
    · rintro ⟨y, rfl⟩; fin_cases y <;> simp
    · rintro (rfl | rfl) <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩]
  have hspecR : ∀ x' : Fin 2, nodeSpec eqnLocalCounterexampleRight x' = {0, 1} := by
    intro x'; ext r; simp only [mem_nodeSpec_iff]
    refine ⟨fun ⟨y, hy⟩ ↦ by subst hy; fin_cases y <;> simp, ?_⟩
    rintro (rfl | rfl) <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]
  have hzero : corrMinMax (fun x x' ↦ Metric.hausdorffDist
      (nodeSpec eqnLocalCounterexampleLeft x) (nodeSpec eqnLocalCounterexampleRight x')) = 0 :=
    le_antisymm (corrMinMax_le_of_isCorrespondence isCorr_univ fun p _ ↦ by
      rw [hspecL p.1, hspecR p.2, Metric.hausdorffDist_self_zero])
      (corrMinMax_nonneg fun _ _ ↦ Metric.hausdorffDist_nonneg)
  rw [hzero, mul_zero]

/-- Exact hypernetwork distance `1 / 2` between `eqnLocalCounterexampleLeft` and
`eqnLocalCounterexampleRight`. -/
theorem hypernetworkDist_eqnLocalCounterexample :
    hypernetworkDist eqnLocalCounterexampleLeft eqnLocalCounterexampleRight = 1 / 2 := by
  have hed : hypernetworkEDist eqnLocalCounterexampleLeft eqnLocalCounterexampleRight = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine (hypernetworkEDist_le_half_hypernetworkEDistortion isCorr_univ isCorr_univ).trans ?_
      refine ENNReal.div_le_div_right ?_ 2
      rw [hypernetworkEDistortion_le_iff]; rintro ⟨x, x'⟩ - ⟨y, y'⟩ -
      fin_cases x <;> fin_cases y <;> fin_cases y' <;> simp [edist_dist]
    · rw [hypernetworkEDist_def]
      refine ENNReal.div_le_div_right (le_iInf₂ fun S hS ↦ le_iInf₂ fun T hT ↦ ?_) 2
      obtain ⟨x₀', hx₀'⟩ := hS.1 (0 : Fin 2); obtain ⟨x₁', hx₁'⟩ := hS.1 (1 : Fin 2)
      obtain ⟨y₀', hy₀'⟩ := hT.1 (0 : Fin 2)
      fin_cases y₀'
      · exact (by simp : (1 : ℝ≥0∞) ≤ edist (eqnLocalCounterexampleLeft.kernel 1 0)
          (eqnLocalCounterexampleRight.kernel x₁' 0)).trans
          (edist_kernel_le_hypernetworkEDistortion hx₁' hy₀')
      · exact (by simp : (1 : ℝ≥0∞) ≤ edist (eqnLocalCounterexampleLeft.kernel 0 0)
          (eqnLocalCounterexampleRight.kernel x₀' 1)).trans
          (edist_kernel_le_hypernetworkEDistortion hx₀' hy₀')
  rw [hypernetworkDist_def, hed]; norm_num [ENNReal.toReal_div]

/-- Counterexample showing that `hypernetworkDist` can strictly exceed
`localNodeMatchLowerBound`. -/
theorem not_hypernetworkDist_eq_localNodeMatchLowerBound :
    hypernetworkDist eqnLocalCounterexampleLeft eqnLocalCounterexampleRight ≠
      localNodeMatchLowerBound eqnLocalCounterexampleLeft eqnLocalCounterexampleRight := by
  rw [hypernetworkDist_eqnLocalCounterexample, localNodeMatchLowerBound_eqnLocalCounterexample]
  norm_num

/-! ### Network and graphification lower bounds -/

section NetworkLowerBounds

variable (N N' : Network.{u}) [Finite N.node] [Finite N'.node] [Nonempty N.node] [Nonempty N'.node]

private lemma hypernetworkDist_ofNetwork_le_networkDist_of_finite :
    hypernetworkDist (Hypernetwork.ofNetwork N) (Hypernetwork.ofNetwork N') ≤ networkDist N N' :=
  hypernetworkDist_ofNetwork_le_networkDist (networkEDist_ne_top_of_isBounded
    (Network.IsBounded.of_finite N) (Network.IsBounded.of_finite N') ⟨fun _ ↦ ‹_›, fun _ ↦ ‹_›⟩)
/-- Network local node-spectrum lower bound on `networkDist`. -/
theorem localNodeSpecDist_ofNetwork_le_networkDist :
    localNodeSpecDist (Hypernetwork.ofNetwork N) (Hypernetwork.ofNetwork N') ≤ networkDist N N' :=
  (localNodeSpecDist_le_hypernetworkDist _ _).trans
    (hypernetworkDist_ofNetwork_le_networkDist_of_finite N N')
/-- Network local edge-spectrum lower bound on `networkDist`. -/
theorem localEdgeSpecDist_ofNetwork_le_networkDist :
    localEdgeSpecDist (Hypernetwork.ofNetwork N) (Hypernetwork.ofNetwork N') ≤ networkDist N N' :=
  (localEdgeSpecDist_le_hypernetworkDist _ _).trans
    (hypernetworkDist_ofNetwork_le_networkDist_of_finite N N')
/-- Correspondence minimax bound on network node capacities below `networkDist`. -/
theorem half_correspondence_networkNodeCap_le_networkDist :
    (1 / 2 : ℝ) * corrMinMax (fun x x' ↦ |networkNodeCap N x - networkNodeCap N' x'|) ≤
      networkDist N N' :=
  (half_correspondence_nodeCap_le_localNodeSpecDist _ _).trans
    (localNodeSpecDist_ofNetwork_le_networkDist N N')
/-- Half Hausdorff distance of `networkNodeCap` ranges below `networkDist`. -/
theorem half_hausdorffDist_range_networkNodeCap_le_networkDist :
    (1 / 2 : ℝ) *
        Metric.hausdorffDist (Set.range (networkNodeCap N)) (Set.range (networkNodeCap N')) ≤
      networkDist N N' :=
  (half_hausdorffDist_range_nodeCap_le_hypernetworkDist _ _).trans
    (hypernetworkDist_ofNetwork_le_networkDist_of_finite N N')
/-- Half Hausdorff distance of network spectra below `networkDist`. -/
theorem half_hausdorffDist_networkSpec_le_networkDist :
    (1 / 2 : ℝ) * Metric.hausdorffDist (networkSpec N) (networkSpec N') ≤ networkDist N N' :=
  (half_hausdorffDist_hypernetworkSpec_le_hypernetworkDist _ _).trans
    (hypernetworkDist_ofNetwork_le_networkDist_of_finite N N')
/-- Half network capacity gap below `networkDist`. -/
theorem half_abs_networkCap_le_networkDist :
    (1 / 2 : ℝ) * |networkCap N - networkCap N'| ≤ networkDist N N' :=
  (half_abs_hypernetworkCap_le_hypernetworkDist _ _).trans
    (hypernetworkDist_ofNetwork_le_networkDist_of_finite N N')
/-- Half network circum-radius gap below `networkDist`. -/
theorem half_abs_networkRad_le_networkDist :
    (1 / 2 : ℝ) * |networkRad N - networkRad N'| ≤ networkDist N N' :=
  (half_abs_nodeRad_le_hypernetworkDist _ _).trans
    (hypernetworkDist_ofNetwork_le_networkDist_of_finite N N')
/-- Half network edge-circum-radius gap below `networkDist`. -/
theorem half_abs_networkEdgeRad_le_networkDist :
    (1 / 2 : ℝ) * |networkEdgeRad N - networkEdgeRad N'| ≤ networkDist N N' :=
  (half_abs_edgeRad_le_hypernetworkDist _ _).trans
    (hypernetworkDist_ofNetwork_le_networkDist_of_finite N N')

end NetworkLowerBounds

section GraphificationLowerBounds

variable (H H' : Hypernetwork.{u})
  [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge]
  [Nonempty H.node] [Nonempty H.edge] [Nonempty H'.node] [Nonempty H'.edge]

/-- Local node-spectrum lower bound for `nodeAffinityGraph` below $d_{\mathcal{H}}(H, H')$. -/
theorem localNodeSpecDist_nodeAffinityGraph_le :
    localNodeSpecDist (Hypernetwork.ofNetwork (nodeAffinityGraph H))
      (Hypernetwork.ofNetwork (nodeAffinityGraph H')) ≤ hypernetworkDist H H' :=
  (localNodeSpecDist_ofNetwork_le_networkDist _ _).trans (networkDist_nodeAffinityGraph_le H H')
/-- Capacity gap of `nodeAffinityGraph` as a lower bound on $d_{\mathcal{H}}(H, H')$. -/
theorem half_abs_networkCap_nodeAffinityGraph_le :
    (1 / 2 : ℝ) * |networkCap (nodeAffinityGraph H) - networkCap (nodeAffinityGraph H')| ≤
      hypernetworkDist H H' :=
  (half_abs_networkCap_le_networkDist _ _).trans (networkDist_nodeAffinityGraph_le H H')
/-- Circum-radius gap of `nodeAffinityGraph` as a lower bound on $d_{\mathcal{H}}(H, H')$. -/
theorem half_abs_networkRad_nodeAffinityGraph_le :
    (1 / 2 : ℝ) * |networkRad (nodeAffinityGraph H) - networkRad (nodeAffinityGraph H')| ≤
      hypernetworkDist H H' :=
  (half_abs_networkRad_le_networkDist _ _).trans (networkDist_nodeAffinityGraph_le H H')
/-- Spectrum Hausdorff lower bound for `nodeAffinityGraph` below $d_{\mathcal{H}}(H, H')$. -/
theorem half_hausdorffDist_networkSpec_nodeAffinityGraph_le :
    (1 / 2 : ℝ) * Metric.hausdorffDist (networkSpec (nodeAffinityGraph H))
      (networkSpec (nodeAffinityGraph H')) ≤ hypernetworkDist H H' :=
  (half_hausdorffDist_networkSpec_le_networkDist _ _).trans (networkDist_nodeAffinityGraph_le H H')
/-- Node-capacity Hausdorff lower bound for `nodeAffinityGraph` below $d_{\mathcal{H}}$. -/
theorem half_hausdorffDist_range_networkNodeCap_nodeAffinityGraph_le :
    (1 / 2 : ℝ) * Metric.hausdorffDist (Set.range (networkNodeCap (nodeAffinityGraph H)))
      (Set.range (networkNodeCap (nodeAffinityGraph H'))) ≤ hypernetworkDist H H' :=
  (half_hausdorffDist_range_networkNodeCap_le_networkDist _ _).trans
    (networkDist_nodeAffinityGraph_le H H')
/-- Local node-spectrum lower bound for `edgeAffinityGraph` below $d_{\mathcal{H}}(H, H')$. -/
theorem localNodeSpecDist_edgeAffinityGraph_le :
    localNodeSpecDist (Hypernetwork.ofNetwork (edgeAffinityGraph H))
      (Hypernetwork.ofNetwork (edgeAffinityGraph H')) ≤ hypernetworkDist H H' :=
  (localNodeSpecDist_ofNetwork_le_networkDist _ _).trans (networkDist_edgeAffinityGraph_le H H')
/-- Capacity gap of `edgeAffinityGraph` as a lower bound on $d_{\mathcal{H}}(H, H')$. -/
theorem half_abs_networkCap_edgeAffinityGraph_le :
    (1 / 2 : ℝ) * |networkCap (edgeAffinityGraph H) - networkCap (edgeAffinityGraph H')| ≤
      hypernetworkDist H H' :=
  (half_abs_networkCap_le_networkDist _ _).trans (networkDist_edgeAffinityGraph_le H H')
/-- Circum-radius gap of `edgeAffinityGraph` as a lower bound on $d_{\mathcal{H}}(H, H')$. -/
theorem half_abs_networkRad_edgeAffinityGraph_le :
    (1 / 2 : ℝ) * |networkRad (edgeAffinityGraph H) - networkRad (edgeAffinityGraph H')| ≤
      hypernetworkDist H H' :=
  (half_abs_networkRad_le_networkDist _ _).trans (networkDist_edgeAffinityGraph_le H H')
/-- Spectrum Hausdorff lower bound for `edgeAffinityGraph` below $d_{\mathcal{H}}(H, H')$. -/
theorem half_hausdorffDist_networkSpec_edgeAffinityGraph_le :
    (1 / 2 : ℝ) * Metric.hausdorffDist (networkSpec (edgeAffinityGraph H))
      (networkSpec (edgeAffinityGraph H')) ≤ hypernetworkDist H H' :=
  (half_hausdorffDist_networkSpec_le_networkDist _ _).trans (networkDist_edgeAffinityGraph_le H H')
/-- Node-capacity Hausdorff lower bound for `edgeAffinityGraph` below $d_{\mathcal{H}}$. -/
theorem half_hausdorffDist_range_networkNodeCap_edgeAffinityGraph_le :
    (1 / 2 : ℝ) * Metric.hausdorffDist (Set.range (networkNodeCap (edgeAffinityGraph H)))
      (Set.range (networkNodeCap (edgeAffinityGraph H'))) ≤ hypernetworkDist H H' :=
  (half_hausdorffDist_range_networkNodeCap_le_networkDist _ _).trans
    (networkDist_edgeAffinityGraph_le H H')
/-- Local node-spectrum lower bound for `cliqueGraph` below $d_{\mathcal{H}}(H, H')$. -/
theorem localNodeSpecDist_cliqueGraph_le :
    localNodeSpecDist (Hypernetwork.ofNetwork (cliqueGraph H))
      (Hypernetwork.ofNetwork (cliqueGraph H')) ≤ hypernetworkDist H H' :=
  (localNodeSpecDist_ofNetwork_le_networkDist _ _).trans (networkDist_cliqueGraph_le H H')
/-- Capacity gap of `cliqueGraph` as a lower bound on $d_{\mathcal{H}}(H, H')$. -/
theorem half_abs_networkCap_cliqueGraph_le :
    (1 / 2 : ℝ) * |networkCap (cliqueGraph H) - networkCap (cliqueGraph H')| ≤
      hypernetworkDist H H' :=
  (half_abs_networkCap_le_networkDist _ _).trans (networkDist_cliqueGraph_le H H')
/-- Circum-radius gap of `cliqueGraph` as a lower bound on $d_{\mathcal{H}}(H, H')$. -/
theorem half_abs_networkRad_cliqueGraph_le :
    (1 / 2 : ℝ) * |networkRad (cliqueGraph H) - networkRad (cliqueGraph H')| ≤
      hypernetworkDist H H' :=
  (half_abs_networkRad_le_networkDist _ _).trans (networkDist_cliqueGraph_le H H')
/-- Spectrum Hausdorff lower bound for `cliqueGraph` below $d_{\mathcal{H}}(H, H')$. -/
theorem half_hausdorffDist_networkSpec_cliqueGraph_le :
    (1 / 2 : ℝ) * Metric.hausdorffDist (networkSpec (cliqueGraph H))
      (networkSpec (cliqueGraph H')) ≤ hypernetworkDist H H' :=
  (half_hausdorffDist_networkSpec_le_networkDist _ _).trans (networkDist_cliqueGraph_le H H')
/-- Node-capacity Hausdorff lower bound for `cliqueGraph` below $d_{\mathcal{H}}$. -/
theorem half_hausdorffDist_range_networkNodeCap_cliqueGraph_le :
    (1 / 2 : ℝ) * Metric.hausdorffDist (Set.range (networkNodeCap (cliqueGraph H)))
      (Set.range (networkNodeCap (cliqueGraph H'))) ≤ hypernetworkDist H H' :=
  (half_hausdorffDist_range_networkNodeCap_le_networkDist _ _).trans
    (networkDist_cliqueGraph_le H H')
/-- Local node-spectrum lower bound for `lineGraph` below $d_{\mathcal{H}}(H, H')$. -/
theorem localNodeSpecDist_lineGraph_le :
    localNodeSpecDist (Hypernetwork.ofNetwork (lineGraph H))
      (Hypernetwork.ofNetwork (lineGraph H')) ≤ hypernetworkDist H H' :=
  (localNodeSpecDist_ofNetwork_le_networkDist _ _).trans (networkDist_lineGraph_le H H')
/-- Capacity gap of `lineGraph` as a lower bound on $d_{\mathcal{H}}(H, H')$. -/
theorem half_abs_networkCap_lineGraph_le :
    (1 / 2 : ℝ) * |networkCap (lineGraph H) - networkCap (lineGraph H')| ≤
      hypernetworkDist H H' :=
  (half_abs_networkCap_le_networkDist _ _).trans (networkDist_lineGraph_le H H')
/-- Circum-radius gap of `lineGraph` as a lower bound on $d_{\mathcal{H}}(H, H')$. -/
theorem half_abs_networkRad_lineGraph_le :
    (1 / 2 : ℝ) * |networkRad (lineGraph H) - networkRad (lineGraph H')| ≤
      hypernetworkDist H H' :=
  (half_abs_networkRad_le_networkDist _ _).trans (networkDist_lineGraph_le H H')
/-- Spectrum Hausdorff lower bound for `lineGraph` below $d_{\mathcal{H}}(H, H')$. -/
theorem half_hausdorffDist_networkSpec_lineGraph_le :
    (1 / 2 : ℝ) * Metric.hausdorffDist (networkSpec (lineGraph H))
      (networkSpec (lineGraph H')) ≤ hypernetworkDist H H' :=
  (half_hausdorffDist_networkSpec_le_networkDist _ _).trans (networkDist_lineGraph_le H H')
/-- Node-capacity Hausdorff lower bound for `lineGraph` below $d_{\mathcal{H}}$. -/
theorem half_hausdorffDist_range_networkNodeCap_lineGraph_le :
    (1 / 2 : ℝ) * Metric.hausdorffDist (Set.range (networkNodeCap (lineGraph H)))
      (Set.range (networkNodeCap (lineGraph H'))) ≤ hypernetworkDist H H' :=
  (half_hausdorffDist_range_networkNodeCap_le_networkDist _ _).trans
    (networkDist_lineGraph_le H H')

end GraphificationLowerBounds

/-! ### Invariance under weak isomorphism -/

private lemma hypernetworkDist_eq_zero_of_weakIso {H H' : Hypernetwork.{u}}
    (h : H.WeakIso H') : hypernetworkDist H H' = 0 := by
  rw [hypernetworkDist_def, hypernetworkEDist_eq_zero_iff_weakIso.mpr h, ENNReal.toReal_zero]

private lemma networkDist_eq_zero_of_weakIso {N N' : Network.{u}}
    (h : N.WeakIso N') : networkDist N N' = 0 := by
  rw [networkDist_def, networkEDist_eq_zero_iff_weakIso.mpr h, ENNReal.toReal_zero]

section HypernetworkWeakIso

variable {H H' : Hypernetwork.{u}}
  [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge]
  [Nonempty H.node] [Nonempty H.edge] [Nonempty H'.node] [Nonempty H'.edge]

/-- Weakly isomorphic hypernetworks have zero local node-matching distance. -/
theorem localNodeMatchLowerBound_eq_zero_of_weakIso (h : H.WeakIso H') :
    localNodeMatchLowerBound H H' = 0 :=
  le_antisymm ((localNodeMatchLowerBound_le_hypernetworkDist H H').trans_eq
    (hypernetworkDist_eq_zero_of_weakIso h)) (localNodeMatchLowerBound_nonneg H H')
/-- Weakly isomorphic hypernetworks have zero local edge-matching distance. -/
theorem localEdgeMatchLowerBound_eq_zero_of_weakIso (h : H.WeakIso H') :
    localEdgeMatchLowerBound H H' = 0 :=
  le_antisymm ((localEdgeMatchLowerBound_le_hypernetworkDist H H').trans_eq
    (hypernetworkDist_eq_zero_of_weakIso h)) (localEdgeMatchLowerBound_nonneg H H')
/-- Weakly isomorphic hypernetworks have zero `localNodeSpecDist`. -/
theorem localNodeSpecDist_eq_zero_of_weakIso (h : H.WeakIso H') : localNodeSpecDist H H' = 0 :=
  le_antisymm ((localNodeSpecDist_le_hypernetworkDist H H').trans_eq
    (hypernetworkDist_eq_zero_of_weakIso h)) (localNodeSpecDist_nonneg H H')
/-- Weakly isomorphic hypernetworks have zero `localEdgeSpecDist`. -/
theorem localEdgeSpecDist_eq_zero_of_weakIso (h : H.WeakIso H') : localEdgeSpecDist H H' = 0 :=
  le_antisymm ((localEdgeSpecDist_le_hypernetworkDist H H').trans_eq
    (hypernetworkDist_eq_zero_of_weakIso h)) (localEdgeSpecDist_nonneg H H')
/-- Weakly isomorphic hypernetworks have zero correspondence minimax distance on `nodeCap`. -/
theorem corrMinMax_nodeCap_eq_zero_of_weakIso (h : H.WeakIso H') :
    corrMinMax (fun x x' ↦ |nodeCap H x - nodeCap H' x'|) = 0 := by
  have hle : (1 / 2 : ℝ) * corrMinMax (fun x x' ↦ |nodeCap H x - nodeCap H' x'|) ≤ 0 :=
    (half_correspondence_nodeCap_le_localNodeSpecDist H H').trans_eq
      (localNodeSpecDist_eq_zero_of_weakIso h)
  have hge : 0 ≤ corrMinMax (fun x x' ↦ |nodeCap H x - nodeCap H' x'|) :=
    corrMinMax_nonneg fun _ _ ↦ abs_nonneg _
  linarith
/-- Weakly isomorphic hypernetworks have zero correspondence minimax distance on `edgeCap`. -/
theorem corrMinMax_edgeCap_eq_zero_of_weakIso (h : H.WeakIso H') :
    corrMinMax (fun y y' ↦ |edgeCap H y - edgeCap H' y'|) = 0 := by
  have hle : (1 / 2 : ℝ) * corrMinMax (fun y y' ↦ |edgeCap H y - edgeCap H' y'|) ≤ 0 :=
    (half_correspondence_edgeCap_le_localEdgeSpecDist H H').trans_eq
      (localEdgeSpecDist_eq_zero_of_weakIso h)
  have hge : 0 ≤ corrMinMax (fun y y' ↦ |edgeCap H y - edgeCap H' y'|) :=
    corrMinMax_nonneg fun _ _ ↦ abs_nonneg _
  linarith
/-- Weakly isomorphic hypernetworks have equal hypernetwork capacity. -/
theorem hypernetworkCap_eq_of_weakIso (h : H.WeakIso H') : hypernetworkCap H = hypernetworkCap H' :=
  eq_of_half_abs_le_zero ((half_abs_hypernetworkCap_le_hypernetworkDist H H').trans_eq
    (hypernetworkDist_eq_zero_of_weakIso h))
/-- Weakly isomorphic hypernetworks have equal node circum-radius. -/
theorem nodeRad_eq_of_weakIso (h : H.WeakIso H') : nodeRad H = nodeRad H' :=
  eq_of_half_abs_le_zero ((half_abs_nodeRad_le_hypernetworkDist H H').trans_eq
    (hypernetworkDist_eq_zero_of_weakIso h))
/-- Weakly isomorphic hypernetworks have equal edge circum-radius. -/
theorem edgeRad_eq_of_weakIso (h : H.WeakIso H') : edgeRad H = edgeRad H' :=
  eq_of_half_abs_le_zero ((half_abs_edgeRad_le_hypernetworkDist H H').trans_eq
    (hypernetworkDist_eq_zero_of_weakIso h))
/-- Weakly isomorphic hypernetworks have equal hypernetwork spectrum. -/
theorem hypernetworkSpec_eq_of_weakIso (h : H.WeakIso H') :
    hypernetworkSpec H = hypernetworkSpec H' :=
  eq_of_half_hausdorffDist_le_zero (hypernetworkSpec_finite H) (hypernetworkSpec_finite H')
    (hypernetworkSpec_nonempty H) (hypernetworkSpec_nonempty H')
    ((half_hausdorffDist_hypernetworkSpec_le_hypernetworkDist H H').trans_eq
      (hypernetworkDist_eq_zero_of_weakIso h))
/-- Weakly isomorphic hypernetworks have equal node-capacity image sets. -/
theorem range_nodeCap_eq_of_weakIso (h : H.WeakIso H') :
    Set.range (nodeCap H) = Set.range (nodeCap H') :=
  eq_of_half_hausdorffDist_le_zero (Set.finite_range _) (Set.finite_range _)
    (Set.range_nonempty _) (Set.range_nonempty _)
    ((half_hausdorffDist_range_nodeCap_le_hypernetworkDist H H').trans_eq
      (hypernetworkDist_eq_zero_of_weakIso h))
/-- Weakly isomorphic hypernetworks have equal edge-capacity image sets. -/
theorem range_edgeCap_eq_of_weakIso (h : H.WeakIso H') :
    Set.range (edgeCap H) = Set.range (edgeCap H') :=
  eq_of_half_hausdorffDist_le_zero (Set.finite_range _) (Set.finite_range _)
    (Set.range_nonempty _) (Set.range_nonempty _)
    ((half_hausdorffDist_range_edgeCap_le_hypernetworkDist H H').trans_eq
      (hypernetworkDist_eq_zero_of_weakIso h))
/-- Weakly isomorphic hypernetworks have equal sets of node spectra. -/
theorem range_nodeSpec_eq_of_weakIso (h : H.WeakIso H') :
    Set.range (nodeSpec H) = Set.range (nodeSpec H') := by
  have h0 : corrMinMax (fun x x' ↦ Metric.hausdorffDist (nodeSpec H x) (nodeSpec H' x')) ≤ 0 := by
    have hL := localNodeSpecDist_eq_zero_of_weakIso h; rw [localNodeSpecDist_def] at hL; linarith
  obtain ⟨S, hS, hle⟩ := corrMinMax_le_iff.mp h0
  have heq : ∀ p ∈ S, nodeSpec H p.1 = nodeSpec H' p.2 := fun p hp ↦
    eq_of_finite_nonempty_hausdorffDist_eq_zero (nodeSpec_finite H p.1) (nodeSpec_finite H' p.2)
      (nodeSpec_nonempty H p.1) (nodeSpec_nonempty H' p.2)
      (le_antisymm (hle p hp) Metric.hausdorffDist_nonneg)
  ext s; constructor
  · rintro ⟨x, rfl⟩; obtain ⟨x', hx'⟩ := hS.1 x; exact ⟨x', (heq (x, x') hx').symm⟩
  · rintro ⟨x', rfl⟩; obtain ⟨x, hx⟩ := hS.2 x'; exact ⟨x, heq (x, x') hx⟩
/-- Weakly isomorphic hypernetworks have equal sets of edge spectra. -/
theorem range_edgeSpec_eq_of_weakIso (h : H.WeakIso H') :
    Set.range (edgeSpec H) = Set.range (edgeSpec H') :=
  let _ : Finite H.transpose.node := ‹_›; let _ : Finite H'.transpose.node := ‹_›
  let _ : Nonempty H.transpose.node := ‹_›; let _ : Nonempty H'.transpose.node := ‹_›
  range_nodeSpec_eq_of_weakIso h.transpose

end HypernetworkWeakIso

section NetworkWeakIso

variable {N N' : Network.{u}} [Finite N.node] [Finite N'.node] [Nonempty N.node] [Nonempty N'.node]

/-- Weakly isomorphic networks have equal capacity. -/
theorem networkCap_eq_of_weakIso (h : N.WeakIso N') : networkCap N = networkCap N' :=
  eq_of_half_abs_le_zero ((half_abs_networkCap_le_networkDist N N').trans_eq
    (networkDist_eq_zero_of_weakIso h))
/-- Weakly isomorphic networks have equal circum-radius. -/
theorem networkRad_eq_of_weakIso (h : N.WeakIso N') : networkRad N = networkRad N' :=
  eq_of_half_abs_le_zero ((half_abs_networkRad_le_networkDist N N').trans_eq
    (networkDist_eq_zero_of_weakIso h))
/-- Weakly isomorphic networks have equal spectrum. -/
theorem networkSpec_eq_of_weakIso (h : N.WeakIso N') : networkSpec N = networkSpec N' :=
  eq_of_half_hausdorffDist_le_zero (hypernetworkSpec_finite _) (hypernetworkSpec_finite _)
    (hypernetworkSpec_nonempty _) (hypernetworkSpec_nonempty _)
    ((half_hausdorffDist_networkSpec_le_networkDist N N').trans_eq
      (networkDist_eq_zero_of_weakIso h))
/-- Weakly isomorphic networks have equal node-capacity image sets. -/
theorem range_networkNodeCap_eq_of_weakIso (h : N.WeakIso N') :
    Set.range (networkNodeCap N) = Set.range (networkNodeCap N') :=
  eq_of_half_hausdorffDist_le_zero (Set.finite_range _) (Set.finite_range _)
    (Set.range_nonempty _) (Set.range_nonempty _)
    ((half_hausdorffDist_range_networkNodeCap_le_networkDist N N').trans_eq
      (networkDist_eq_zero_of_weakIso h))

end NetworkWeakIso

end LowerBoundsAndInvariance

section WorkedExample

/-- Weighted incidence matrix $\omega \in \mathbb{R}^{5 \times 4}$ from the worked example. -/
def exampleWeightLeft : Fin 5 → Fin 4 → ℝ
  | 0, 0 => 0.2 | 0, 1 => 0.4 | 0, 2 => 0   | 0, 3 => 0
  | 1, 0 => 0.6 | 1, 1 => 0   | 1, 2 => 0.2 | 1, 3 => 0
  | 2, 0 => 0   | 2, 1 => 0   | 2, 2 => 0.8 | 2, 3 => 0
  | 3, 0 => 0   | 3, 1 => 0.2 | 3, 2 => 0.6 | 3, 3 => 0.4
  | 4, 0 => 0   | 4, 1 => 0.6 | 4, 2 => 0   | 4, 3 => 0.4
/-- Weighted incidence matrix $\omega' \in \mathbb{R}^{5 \times 3}$ from the worked example. -/
def exampleWeightRight : Fin 5 → Fin 3 → ℝ
  | 0, 0 => 0.7 | 0, 1 => 0   | 0, 2 => 0
  | 1, 0 => 0.5 | 1, 1 => 0.3 | 1, 2 => 0
  | 2, 0 => 0   | 2, 1 => 0.7 | 2, 2 => 0
  | 3, 0 => 0   | 3, 1 => 0.1 | 3, 2 => 0.7
  | 4, 0 => 0.3 | 4, 1 => 0   | 4, 2 => 0.5
/-- First hypernetwork $H_{\mathrm{ex}}$ of the worked lower-bound example. -/
abbrev exampleHypernetworkLeft : Hypernetwork.{0} where
  node := Fin 5; edge := Fin 4; kernel := exampleWeightLeft
/-- Second hypernetwork $H'_{\mathrm{ex}}$ of the worked lower-bound example. -/
abbrev exampleHypernetworkRight : Hypernetwork.{0} where
  node := Fin 5; edge := Fin 3; kernel := exampleWeightRight

private lemma nodeCap_fin_eq (H : Hypernetwork.{0}) [Finite H.edge] [Nonempty H.edge]
    {i : H.node} (j₀ : H.edge) {c : ℝ}
    (hle : ∀ j : H.edge, H.kernel i j ≤ c) (heq : H.kernel i j₀ = c) : nodeCap H i = c :=
  le_antisymm ((nodeCap_le_iff H).mpr hle) (heq ▸ kernel_le_nodeCap H i j₀)
private lemma edgeCap_fin_eq (H : Hypernetwork.{0}) [Finite H.node] [Nonempty H.node]
    {j : H.edge} (i₀ : H.node) {c : ℝ}
    (hle : ∀ i : H.node, H.kernel i j ≤ c) (heq : H.kernel i₀ j = c) : edgeCap H j = c :=
  le_antisymm ((edgeCap_le_iff H).mpr hle) (heq ▸ kernel_le_edgeCap H i₀ j)

private lemma nodeCap_exampleLeft_eq (i : Fin 5) :
    nodeCap exampleHypernetworkLeft i = ![0.4, 0.6, 0.8, 0.6, 0.6] i := by
  have hle : ∀ j : Fin 4, exampleHypernetworkLeft.kernel i j ≤ ![0.4, 0.6, 0.8, 0.6, 0.6] i :=
    fun j ↦ by fin_cases i <;> fin_cases j <;> norm_num [exampleWeightLeft]
  exact nodeCap_fin_eq exampleHypernetworkLeft (![1, 0, 2, 2, 1] i) hle
    (by fin_cases i <;> norm_num [exampleWeightLeft])

private lemma nodeCap_exampleRight_eq (i : Fin 5) :
    nodeCap exampleHypernetworkRight i = ![0.7, 0.5, 0.7, 0.7, 0.5] i := by
  have hle : ∀ j : Fin 3, exampleHypernetworkRight.kernel i j ≤ ![0.7, 0.5, 0.7, 0.7, 0.5] i :=
    fun j ↦ by fin_cases i <;> fin_cases j <;> norm_num [exampleWeightRight]
  exact nodeCap_fin_eq exampleHypernetworkRight (![0, 0, 1, 2, 2] i) hle
    (by fin_cases i <;> norm_num [exampleWeightRight])

private lemma edgeCap_exampleLeft_eq (j : Fin 4) :
    edgeCap exampleHypernetworkLeft j = ![0.6, 0.6, 0.8, 0.4] j := by
  have hle : ∀ i : Fin 5, exampleHypernetworkLeft.kernel i j ≤ ![0.6, 0.6, 0.8, 0.4] j :=
    fun i ↦ by fin_cases i <;> fin_cases j <;> norm_num [exampleWeightLeft]
  fin_cases j
  · exact edgeCap_fin_eq exampleHypernetworkLeft 1 hle (by norm_num [exampleWeightLeft])
  · exact edgeCap_fin_eq exampleHypernetworkLeft 4 hle (by norm_num [exampleWeightLeft])
  · exact edgeCap_fin_eq exampleHypernetworkLeft 2 hle (by norm_num [exampleWeightLeft])
  · exact edgeCap_fin_eq exampleHypernetworkLeft 3 hle (by norm_num [exampleWeightLeft])

private lemma edgeCap_exampleRight_eq (j : Fin 3) :
    edgeCap exampleHypernetworkRight j = 0.7 := by
  have hle : ∀ i : Fin 5, exampleHypernetworkRight.kernel i j ≤ 0.7 := fun i ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [exampleWeightRight]
  fin_cases j
  · exact edgeCap_fin_eq exampleHypernetworkRight 0 hle (by norm_num [exampleWeightRight])
  · exact edgeCap_fin_eq exampleHypernetworkRight 2 hle (by norm_num [exampleWeightRight])
  · exact edgeCap_fin_eq exampleHypernetworkRight 3 hle (by norm_num [exampleWeightRight])

/-- Hypernetwork capacity of `exampleHypernetworkLeft` equals `0.8`. -/
theorem hypernetworkCap_exampleLeft : hypernetworkCap exampleHypernetworkLeft = 0.8 :=
  le_antisymm ((hypernetworkCap_le_iff exampleHypernetworkLeft).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [exampleWeightLeft])
    ((by norm_num [exampleWeightLeft] :
      (0.8 : ℝ) ≤ exampleHypernetworkLeft.kernel (2 : Fin 5) (2 : Fin 4)).trans
      (kernel_le_hypernetworkCap exampleHypernetworkLeft 2 2))
/-- Hypernetwork capacity of `exampleHypernetworkRight` equals `0.7`. -/
theorem hypernetworkCap_exampleRight : hypernetworkCap exampleHypernetworkRight = 0.7 :=
  le_antisymm ((hypernetworkCap_le_iff exampleHypernetworkRight).mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [exampleWeightRight])
    ((by norm_num [exampleWeightRight] :
      (0.7 : ℝ) ≤ exampleHypernetworkRight.kernel (0 : Fin 5) (0 : Fin 3)).trans
      (kernel_le_hypernetworkCap exampleHypernetworkRight 0 0))
/-- Node circum-radius of `exampleHypernetworkLeft` equals `0.4`. -/
theorem nodeRad_exampleLeft : nodeRad exampleHypernetworkLeft = 0.4 :=
  le_antisymm ((nodeRad_le_nodeCap exampleHypernetworkLeft (0 : Fin 5)).trans_eq
    (by simp [nodeCap_exampleLeft_eq])) ((le_nodeRad_iff exampleHypernetworkLeft).mpr fun i ↦ by
      rw [nodeCap_exampleLeft_eq i]; fin_cases i <;> norm_num)
/-- Node circum-radius of `exampleHypernetworkRight` equals `0.5`. -/
theorem nodeRad_exampleRight : nodeRad exampleHypernetworkRight = 0.5 :=
  le_antisymm ((nodeRad_le_nodeCap exampleHypernetworkRight (1 : Fin 5)).trans_eq
    (by simp [nodeCap_exampleRight_eq])) ((le_nodeRad_iff exampleHypernetworkRight).mpr fun i ↦ by
      rw [nodeCap_exampleRight_eq i]; fin_cases i <;> norm_num)
/-- Edge circum-radius of `exampleHypernetworkLeft` equals `0.4`. -/
theorem edgeRad_exampleLeft : edgeRad exampleHypernetworkLeft = 0.4 :=
  le_antisymm ((edgeRad_le_edgeCap exampleHypernetworkLeft (3 : Fin 4)).trans_eq
    (by simp [edgeCap_exampleLeft_eq])) ((le_edgeRad_iff exampleHypernetworkLeft).mpr fun j ↦ by
      rw [edgeCap_exampleLeft_eq j]; fin_cases j <;> norm_num)
/-- Edge circum-radius of `exampleHypernetworkRight` equals `0.7`. -/
theorem edgeRad_exampleRight : edgeRad exampleHypernetworkRight = 0.7 :=
  le_antisymm ((edgeRad_le_edgeCap exampleHypernetworkRight (0 : Fin 3)).trans_eq
    (edgeCap_exampleRight_eq 0))
    ((le_edgeRad_iff exampleHypernetworkRight).mpr fun j ↦ by rw [edgeCap_exampleRight_eq j])

/-- Image of `nodeCap exampleHypernetworkLeft` equals `{0.4, 0.6, 0.8}`. -/
theorem range_nodeCap_exampleLeft :
    Set.range (nodeCap exampleHypernetworkLeft) = {0.4, 0.6, 0.8} := by
  ext r; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, nodeCap_exampleLeft_eq i]; fin_cases i <;> norm_num, ?_⟩
  rintro (rfl | rfl | rfl) <;>
    [exact ⟨0, by simp [nodeCap_exampleLeft_eq]⟩; exact ⟨1, by simp [nodeCap_exampleLeft_eq]⟩;
     exact ⟨2, by simp [nodeCap_exampleLeft_eq]⟩]
/-- Image of `nodeCap exampleHypernetworkRight` equals `{0.5, 0.7}`. -/
theorem range_nodeCap_exampleRight :
    Set.range (nodeCap exampleHypernetworkRight) = {0.5, 0.7} := by
  ext r; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ by rw [← hi, nodeCap_exampleRight_eq i]; fin_cases i <;> norm_num, ?_⟩
  rintro (rfl | rfl) <;>
    [exact ⟨1, by simp [nodeCap_exampleRight_eq]⟩; exact ⟨0, by simp [nodeCap_exampleRight_eq]⟩]
/-- Image of `edgeCap exampleHypernetworkLeft` equals `{0.4, 0.6, 0.8}`. -/
theorem range_edgeCap_exampleLeft :
    Set.range (edgeCap exampleHypernetworkLeft) = {0.4, 0.6, 0.8} := by
  ext r; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨j, hj⟩ ↦ by rw [← hj, edgeCap_exampleLeft_eq j]; fin_cases j <;> norm_num, ?_⟩
  rintro (rfl | rfl | rfl) <;>
    [exact ⟨3, by simp [edgeCap_exampleLeft_eq]⟩; exact ⟨0, by simp [edgeCap_exampleLeft_eq]⟩;
     exact ⟨2, by simp [edgeCap_exampleLeft_eq]⟩]
/-- Image of `edgeCap exampleHypernetworkRight` equals `{0.7}`. -/
theorem range_edgeCap_exampleRight : Set.range (edgeCap exampleHypernetworkRight) = {0.7} := by
  ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ edgeCap_exampleRight_eq j, fun h ↦ ⟨0, h ▸ edgeCap_exampleRight_eq 0⟩⟩
/-- Spectrum of `exampleHypernetworkLeft` equals `{0, 0.2, 0.4, 0.6, 0.8}`. -/
theorem hypernetworkSpec_exampleLeft :
    hypernetworkSpec exampleHypernetworkLeft = {0, 0.2, 0.4, 0.6, 0.8} := by
  ext r; simp only [mem_hypernetworkSpec_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, j, hij⟩ ↦ by
    rw [← hij]; fin_cases i <;> fin_cases j <;> norm_num [exampleWeightLeft], ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl) <;>
    [exact ⟨0, 2, by norm_num [exampleWeightLeft]⟩; exact ⟨0, 0, by norm_num [exampleWeightLeft]⟩;
     exact ⟨0, 1, by norm_num [exampleWeightLeft]⟩; exact ⟨1, 0, by norm_num [exampleWeightLeft]⟩;
     exact ⟨2, 2, by norm_num [exampleWeightLeft]⟩]
/-- Spectrum of `exampleHypernetworkRight` equals `{0, 0.1, 0.3, 0.5, 0.7}`. -/
theorem hypernetworkSpec_exampleRight :
    hypernetworkSpec exampleHypernetworkRight = {0, 0.1, 0.3, 0.5, 0.7} := by
  ext r; simp only [mem_hypernetworkSpec_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, j, hij⟩ ↦ by
    rw [← hij]; fin_cases i <;> fin_cases j <;> norm_num [exampleWeightRight], ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl) <;>
    [exact ⟨0, 1, by norm_num [exampleWeightRight]⟩; exact ⟨3, 1, by norm_num [exampleWeightRight]⟩;
     exact ⟨1, 1, by norm_num [exampleWeightRight]⟩; exact ⟨1, 0, by norm_num [exampleWeightRight]⟩;
     exact ⟨0, 0, by norm_num [exampleWeightRight]⟩]
/-- Capacity difference lower bound equals `0.05` on the worked example. -/
theorem half_abs_cap_example :
    (1 / 2 : ℝ) *
        |hypernetworkCap exampleHypernetworkLeft - hypernetworkCap exampleHypernetworkRight| =
      0.05 := by rw [hypernetworkCap_exampleLeft, hypernetworkCap_exampleRight]; norm_num
/-- Spectrum Hausdorff lower bound equals `0.05` on the worked example. -/
theorem half_hausdorffDist_spec_example :
    (1 / 2 : ℝ) * Metric.hausdorffDist (hypernetworkSpec exampleHypernetworkLeft)
        (hypernetworkSpec exampleHypernetworkRight) = 0.05 := by
  refine le_antisymm ?_ (half_abs_cap_example.symm.trans_le
    (half_abs_cap_le_hausdorffDist_hypernetworkSpec _ _))
  rw [hypernetworkSpec_exampleLeft, hypernetworkSpec_exampleRight]
  have hhd : Metric.hausdorffDist ({0, 0.2, 0.4, 0.6, 0.8} : Set ℝ) {0, 0.1, 0.3, 0.5, 0.7} ≤
      0.1 := by
    refine Metric.hausdorffDist_le_of_mem_dist (by norm_num) ?_ ?_
    · rintro x (rfl | rfl | rfl | rfl | rfl) <;>
        [exact ⟨0, by simp, by norm_num [Real.dist_eq]⟩;
         exact ⟨0.1, by simp, by norm_num [Real.dist_eq]⟩;
         exact ⟨0.3, by simp, by norm_num [Real.dist_eq]⟩;
         exact ⟨0.5, by simp, by norm_num [Real.dist_eq]⟩;
         exact ⟨0.7, by simp, by norm_num [Real.dist_eq]⟩]
    · rintro y (rfl | rfl | rfl | rfl | rfl) <;>
        [exact ⟨0, by simp, by norm_num [Real.dist_eq]⟩;
         exact ⟨0.2, by simp, by norm_num [Real.dist_eq]⟩;
         exact ⟨0.4, by simp, by norm_num [Real.dist_eq]⟩;
         exact ⟨0.6, by simp, by norm_num [Real.dist_eq]⟩;
         exact ⟨0.8, by simp, by norm_num [Real.dist_eq]⟩]
  linarith
/-- Max of capacity and node-circum-radius lower bounds equals `0.05` on the worked example. -/
theorem half_max_cap_nodeRad_example :
    (1 / 2 : ℝ) * max
        |hypernetworkCap exampleHypernetworkLeft - hypernetworkCap exampleHypernetworkRight|
        |nodeRad exampleHypernetworkLeft - nodeRad exampleHypernetworkRight| = 0.05 := by
  rw [hypernetworkCap_exampleLeft, hypernetworkCap_exampleRight, nodeRad_exampleLeft,
    nodeRad_exampleRight]; norm_num
/-- Node-capacity Hausdorff lower bound equals `0.05` on the worked example. -/
theorem half_hausdorffDist_nodeCap_example :
    (1 / 2 : ℝ) * Metric.hausdorffDist (Set.range (nodeCap exampleHypernetworkLeft))
        (Set.range (nodeCap exampleHypernetworkRight)) = 0.05 := by
  refine le_antisymm ?_ (half_max_cap_nodeRad_example.symm.trans_le
    (half_abs_cap_and_rad_le_hausdorffDist_range_nodeCap _ _))
  rw [range_nodeCap_exampleLeft, range_nodeCap_exampleRight]
  have hhd : Metric.hausdorffDist ({0.4, 0.6, 0.8} : Set ℝ) {0.5, 0.7} ≤ 0.1 := by
    refine Metric.hausdorffDist_le_of_mem_dist (by norm_num) ?_ ?_
    · rintro x (rfl | rfl | rfl) <;> [exact ⟨0.5, by simp, by norm_num [Real.dist_eq]⟩;
        exact ⟨0.5, by simp, by norm_num [Real.dist_eq]⟩;
        exact ⟨0.7, by simp, by norm_num [Real.dist_eq]⟩]
    · rintro y (rfl | rfl) <;> [exact ⟨0.4, by simp, by norm_num [Real.dist_eq]⟩;
        exact ⟨0.6, by simp, by norm_num [Real.dist_eq]⟩]
  linarith
/-- Node-capacity correspondence minimax lower bound equals `0.05` on the worked example. -/
theorem half_corrMinMax_nodeCap_example :
    (1 / 2 : ℝ) * corrMinMax
        (fun x x' ↦ |nodeCap exampleHypernetworkLeft x - nodeCap exampleHypernetworkRight x'|) =
      0.05 := by rw [corrMinMax_abs_sub_eq_hausdorffDist_range, half_hausdorffDist_nodeCap_example]
/-- Max of capacity and edge-circum-radius lower bounds equals `0.15` on the worked example. -/
theorem half_max_cap_edgeRad_example :
    (1 / 2 : ℝ) * max
        |hypernetworkCap exampleHypernetworkLeft - hypernetworkCap exampleHypernetworkRight|
        |edgeRad exampleHypernetworkLeft - edgeRad exampleHypernetworkRight| = 0.15 := by
  rw [hypernetworkCap_exampleLeft, hypernetworkCap_exampleRight, edgeRad_exampleLeft,
    edgeRad_exampleRight]; norm_num
/-- Edge-capacity Hausdorff lower bound equals `0.15` on the worked example. -/
theorem half_hausdorffDist_edgeCap_example :
    (1 / 2 : ℝ) * Metric.hausdorffDist (Set.range (edgeCap exampleHypernetworkLeft))
        (Set.range (edgeCap exampleHypernetworkRight)) = 0.15 := by
  refine le_antisymm ?_ (half_max_cap_edgeRad_example.symm.trans_le
    (half_abs_cap_and_edgeRad_le_hausdorffDist_range_edgeCap _ _))
  rw [range_edgeCap_exampleLeft, range_edgeCap_exampleRight]
  have hhd : Metric.hausdorffDist ({0.4, 0.6, 0.8} : Set ℝ) {0.7} ≤ 0.3 := by
    refine Metric.hausdorffDist_le_of_mem_dist (by norm_num) ?_ ?_
    · rintro x (rfl | rfl | rfl) <;> exact ⟨0.7, by simp, by norm_num [Real.dist_eq]⟩
    · rintro y rfl; exact ⟨0.6, by simp, by norm_num [Real.dist_eq]⟩
  linarith
/-- Edge-capacity correspondence minimax lower bound equals `0.15` on the worked example. -/
theorem half_corrMinMax_edgeCap_example :
    (1 / 2 : ℝ) * corrMinMax
        (fun y y' ↦ |edgeCap exampleHypernetworkLeft y - edgeCap exampleHypernetworkRight y'|) =
      0.15 := by rw [corrMinMax_abs_sub_eq_hausdorffDist_range, half_hausdorffDist_edgeCap_example]
/-- Node-invariant lower bound `0.05 ≤ d_H` for the worked example. -/
theorem node_bound_example :
    (0.05 : ℝ) ≤ hypernetworkDist exampleHypernetworkLeft exampleHypernetworkRight :=
  half_abs_cap_example.symm.trans_le (half_abs_hypernetworkCap_le_hypernetworkDist _ _)
/-- Edge-invariant lower bound `0.15 ≤ d_H` for the worked example. -/
theorem edge_bound_example :
    (0.15 : ℝ) ≤ hypernetworkDist exampleHypernetworkLeft exampleHypernetworkRight :=
  (show (0.15 : ℝ) = (1 / 2 : ℝ) * |edgeRad exampleHypernetworkLeft -
      edgeRad exampleHypernetworkRight| by
    rw [edgeRad_exampleLeft, edgeRad_exampleRight]; norm_num).trans_le
      (half_abs_edgeRad_le_hypernetworkDist _ _)

end WorkedExample

end Papers.arxiv_2412_02020
