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

public import Papers.arxiv_2412_02020.Hypernetwork

/-!
# Graphifications and Affinity Networks

Formalizes Section 3 of Needham and Semrad, *Stability of Hypergraph Invariants and
Transformations* (`arXiv:2412.02020v1`): finite networks and hypernetworks, the common-carrier weak
isomorphism lift, bipartite/clique-expansion/line-graph graphifications, labeled bipartite
networks and the bipartite bijection/isometry theorem, node- and edge-affinity networks,
$1$-Lipschitz stability under hypernetwork Gromov–Hausdorff distance, and the ultrametric-type
inequality for affinity kernels.

## Main declarations

- **Finite objects**: `FiniteNetwork`, `FiniteHypernetwork`.
- **Weak isomorphism lift**: `exists_weakIso_lift_hypernetwork`, `exists_weakIso_lift_network`,
  `FiniteHypernetwork.exists_weakIso_lift`, `FiniteNetwork.exists_weakIso_lift`.
- **Graphifications**: `bipartiteGraph`, `bipartiteFiniteGraph`, `cliqueGraph`,
  `cliqueFiniteGraph`, `lineGraph`, `lineFiniteGraph`.
- **Labeled bipartite networks**: `LabeledBipartiteNetwork`, `IsLabeledCorrespondence`,
  `labeledNetworkEDistRaw`, `labeledNetworkDistRaw`, `labeledNetworkEDist`,
  `labeledNetworkDist`, `bipartiteEquiv`, `hypernetworkEDist_eq_labeledNetworkEDist`,
  `hypernetworkDist_eq_labeledNetworkDist`, `two_mul_hypernetworkDist_eq_labeledNetworkDistRaw`,
  `not_hypernetworkDist_eq_labeledNetworkDistRaw`.
- **Affinity networks and stability**: `NodeChain`, `EdgeChain`, `nodeAffinity`, `edgeAffinity`,
  `nodeAffinityGraph`, `edgeAffinityGraph`, `nodeAffinityGraph_weakIso`,
  `edgeAffinityGraph_weakIso`, `networkEDist_nodeAffinityGraph_le`,
  `networkDist_nodeAffinityGraph_le`, `networkEDist_edgeAffinityGraph_le`,
  `networkDist_edgeAffinityGraph_le`, `networkEDist_cliqueGraph_le`,
  `networkDist_cliqueGraph_le`, `networkEDist_lineGraph_le`, `networkDist_lineGraph_le`,
  `not_cliqueGraph_dist_le_nodeAffinityGraph_dist`, `nodeAffinity_ge_min`,
  `neg_nodeAffinity_le_max`, `edgeAffinity_ge_min`, `neg_edgeAffinity_le_max`.

## Source correspondence

Section 3 (`\label{sec:graphification}`) of `main_body.tex`
(`arXiv:2412.02020v1`, with `\label{ex:affinity}` formalized in `AffinityExample.lean`):
- `\label{sec:graphification}`: `FiniteNetwork`, `FiniteHypernetwork`.
- `\label{lem:weakiso_lift}`: `exists_weakIso_lift_hypernetwork`,
  `exists_weakIso_lift_network`, `FiniteHypernetwork.exists_weakIso_lift`,
  `FiniteNetwork.exists_weakIso_lift`.
- `\label{def:bipartite}`: `bipartiteGraph`, `bipartiteFiniteGraph`.
- `\label{def:graphifications}`: `cliqueGraph`, `cliqueFiniteGraph`, `lineGraph`,
  `lineFiniteGraph`.
- `\label{def:labeledbipartite}`: `LabeledBipartiteNetwork`, `IsLabeledCorrespondence`,
  `labeledNetworkDistRaw`, `labeledNetworkEDist`, `labeledNetworkDist`.
- `\label{thm:bipartite-biLip}`: `bipartiteEquiv`, `hypernetworkEDist_eq_labeledNetworkEDist`,
  `hypernetworkDist_eq_labeledNetworkDist`, `two_mul_hypernetworkDist_eq_labeledNetworkDistRaw`,
  `not_hypernetworkDist_eq_labeledNetworkDistRaw`.
- `\label{def:affinity}`: `NodeChain`, `NodeChain.energy`, `EdgeChain`, `EdgeChain.energy`,
  `nodeAffinity`, `edgeAffinity`.
- `\label{def:affinitygraph}`: `nodeAffinityGraph`, `edgeAffinityGraph`,
  `nodeAffinityFiniteGraph`, `edgeAffinityFiniteGraph`.
- `\label{lem:affinty}`: `nodeAffinityGraph_weakIso`, `edgeAffinityGraph_weakIso`.
- `\label{thm:affinitylipschitz}`: `networkEDist_nodeAffinityGraph_le`,
  `networkDist_nodeAffinityGraph_le`, `networkEDist_edgeAffinityGraph_le`,
  `networkDist_edgeAffinityGraph_le`.
- `\label{cor:lipschitz}`: `networkEDist_cliqueGraph_le`, `networkDist_cliqueGraph_le`,
  `networkEDist_lineGraph_le`, `networkDist_lineGraph_le`,
  `not_cliqueGraph_dist_le_nodeAffinityGraph_dist`.
- `\label{rem:affinity_relation}`: `nodeAffinity_ge_min`, `neg_nodeAffinity_le_max`,
  `edgeAffinity_ge_min`, `neg_edgeAffinity_le_max`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2412_02020

universe u

section HelperLemmas

private lemma isCorr_proj_surj' {α β : Type*} {R : Set (α × β)} (hR : Metric.IsCorrespondence R) :
    Function.Surjective (fun p : ↥R ↦ p.1.1) ∧ Function.Surjective (fun p : ↥R ↦ p.1.2) :=
  ⟨fun x ↦ let ⟨y, hy⟩ := hR.1 x; ⟨⟨(x, y), hy⟩, rfl⟩,
   fun y ↦ let ⟨x, hx⟩ := hR.2 y; ⟨⟨(x, y), hx⟩, rfl⟩⟩

private lemma isCorr_of_surj_range' {W α β : Type*} {φ : W → α} {φ' : W → β}
    (hφ : Function.Surjective φ) (hφ' : Function.Surjective φ') :
    Metric.IsCorrespondence (Set.range fun w ↦ (φ w, φ' w)) :=
  ⟨fun x ↦ let ⟨w, hw⟩ := hφ x; ⟨φ' w, w, Prod.ext hw rfl⟩,
   fun y ↦ let ⟨w, hw⟩ := hφ' y; ⟨φ w, w, Prod.ext rfl hw⟩⟩

private lemma min_le_min_add {a b a' b' c : ℝ}
    (ha : a ≤ a' + c) (hb : b ≤ b' + c) : min a b ≤ min a' b' + c :=
  (le_min ((min_le_left a b).trans ha) ((min_le_right a b).trans hb)).trans_eq
    (min_add_add_right a' b' c)

private lemma abs_sub_le_of_min_sub_min {a b a' b' c : ℝ}
    (ha : |a - a'| ≤ c) (hb : |b - b'| ≤ c) : |min a b - min a' b'| ≤ c := by
  rw [abs_sub_le_iff] at ha hb ⊢
  exact ⟨sub_le_iff_le_add'.mpr (min_le_min_add (sub_le_iff_le_add'.mp ha.1)
    (sub_le_iff_le_add'.mp hb.1)),
    sub_le_iff_le_add'.mpr (min_le_min_add (sub_le_iff_le_add'.mp ha.2)
    (sub_le_iff_le_add'.mp hb.2))⟩

end HelperLemmas

section FiniteObjects

/-- A finite network $(X, \omega) \in \mathcal{FN}$, where the node set $X$ is finite. -/
@[ext]
structure FiniteNetwork : Type (u + 1) extends Network.{u} where
  /-- Finiteness of the node set. -/
  [finiteNode : Finite node]

instance (N : FiniteNetwork.{u}) : Finite N.node := N.finiteNode

/-- Every finite network is bounded. -/
theorem FiniteNetwork.isBounded (N : FiniteNetwork.{u}) : N.toNetwork.IsBounded :=
  Network.IsBounded.of_finite N.toNetwork

/-- A finite hypernetwork $(X, Y, \omega) \in \mathcal{FH}$ with finite node and hyperedge sets. -/
@[ext]
structure FiniteHypernetwork : Type (u + 1) extends Hypernetwork.{u} where
  /-- Finiteness of the node set. -/
  [finiteNode : Finite node]
  /-- Finiteness of the hyperedge set. -/
  [finiteEdge : Finite edge]

instance (H : FiniteHypernetwork.{u}) : Finite H.node := H.finiteNode
instance (H : FiniteHypernetwork.{u}) : Finite H.edge := H.finiteEdge

/-- Every finite hypernetwork is bounded. -/
theorem FiniteHypernetwork.isBounded (H : FiniteHypernetwork.{u}) : H.toHypernetwork.IsBounded :=
  Hypernetwork.IsBounded.of_finite H.toHypernetwork

/-- Transpose of a finite hypernetwork. -/
def FiniteHypernetwork.transpose (H : FiniteHypernetwork.{u}) : FiniteHypernetwork.{u} where
  toHypernetwork := H.toHypernetwork.transpose
  finiteNode := H.finiteEdge
  finiteEdge := H.finiteNode

@[simp] theorem FiniteHypernetwork.transpose_toHypernetwork (H : FiniteHypernetwork.{u}) :
    H.transpose.toHypernetwork = H.toHypernetwork.transpose := rfl

@[simp] theorem FiniteHypernetwork.transpose_transpose (H : FiniteHypernetwork.{u}) :
    H.transpose.transpose = H := rfl

end FiniteObjects

section WeakIsoLift

private lemma sSup_range_eq_max_edist_toReal {α : Type*} [Finite α] [Nonempty α]
    (f : α → ℝ) :
    ENNReal.ofReal (sSup (Set.range fun a ↦ |f a|)) = ⨆ a : α, ENNReal.ofReal |f a| := by
  classical
  let _ := Fintype.ofFinite α
  have hne : (Set.range fun a : α ↦ |f a|).Nonempty := Set.range_nonempty _
  have hbd : BddAbove (Set.range fun a : α ↦ |f a|) := (Set.finite_range _).bddAbove
  have hfin : (⨆ b : α, ENNReal.ofReal |f b|) ≠ ⊤ := by
    obtain ⟨M, hM⟩ := hbd
    exact ne_top_of_le_ne_top (b := ENNReal.ofReal M) ENNReal.ofReal_ne_top
      (iSup_le fun b ↦ ENNReal.ofReal_le_ofReal (hM ⟨b, rfl⟩))
  refine le_antisymm ?_ ?_
  · rw [ENNReal.ofReal_le_iff_le_toReal hfin]
    refine csSup_le hne ?_
    rintro _ ⟨a, rfl⟩
    exact (ENNReal.toReal_ofReal (abs_nonneg _)).symm.le.trans
      (ENNReal.toReal_mono hfin (le_iSup (fun b : α ↦ ENNReal.ofReal |f b|) a))
  · refine iSup_le fun a ↦ ENNReal.ofReal_le_ofReal (le_csSup hbd ⟨a, rfl⟩)

/-- Common-carrier weak isomorphism lift for finite nonempty hypernetworks: given finite nonempty
$H, H'$, there exist finite nonempty common carriers $\overline{X}, \overline{Y}$ and
kernels $\overline{\omega}, \overline{\omega}'$ weakly isomorphic to $H$ and $H'$ realizing
$d_{\mathcal{H}}$ as half the maximum pointwise kernel difference. -/
theorem exists_weakIso_lift_hypernetwork (H H' : Hypernetwork.{u})
    [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge]
    [Nonempty H.node] [Nonempty H.edge] [Nonempty H'.node] [Nonempty H'.edge] :
    ∃ (Xbar Ybar : Type u) (_ : Finite Xbar) (_ : Finite Ybar)
      (_ : Nonempty Xbar) (_ : Nonempty Ybar) (ω ω' : Xbar → Ybar → ℝ),
      let Hbar : Hypernetwork.{u} := ⟨Xbar, Ybar, ω⟩
      let Hbar' : Hypernetwork.{u} := ⟨Xbar, Ybar, ω'⟩
      H.WeakIso Hbar ∧ H'.WeakIso Hbar' ∧
        hypernetworkDist H H' = hypernetworkDist Hbar Hbar' ∧
        hypernetworkDist H H' =
          (1 / 2) *
            sSup (Set.range fun p : Xbar × Ybar ↦ |ω p.1 p.2 - ω' p.1 p.2|) ∧
        (∀ x : Xbar, ∀ y : Ybar, |ω x y - ω' x y| ≤ 2 * hypernetworkDist H H') := by
  classical
  let CNode := {S : Set (H.node × H'.node) // Metric.IsCorrespondence S}
  let CEdge := {T : Set (H.edge × H'.edge) // Metric.IsCorrespondence T}
  let _ : Finite CNode := Subtype.finite
  let _ : Finite CEdge := Subtype.finite
  let _ := Fintype.ofFinite (CNode × CEdge)
  have hS_univ : Metric.IsCorrespondence (Set.univ : Set (H.node × H'.node)) :=
    ⟨fun _ ↦ ⟨Classical.arbitrary _, trivial⟩, fun _ ↦ ⟨Classical.arbitrary _, trivial⟩⟩
  have hT_univ : Metric.IsCorrespondence (Set.univ : Set (H.edge × H'.edge)) :=
    ⟨fun _ ↦ ⟨Classical.arbitrary _, trivial⟩, fun _ ↦ ⟨Classical.arbitrary _, trivial⟩⟩
  let pUniv : CNode × CEdge := (⟨Set.univ, hS_univ⟩, ⟨Set.univ, hT_univ⟩)
  let _ : Nonempty (CNode × CEdge) := ⟨pUniv⟩
  let F : CNode × CEdge → ℝ≥0∞ := fun p ↦ hypernetworkEDistortion H H' p.1.1 p.2.1
  obtain ⟨⟨⟨S₀, hS₀⟩, ⟨T₀, hT₀⟩⟩, -, hp₀⟩ :=
    Finset.univ.exists_min_image F Finset.univ_nonempty
  let Xbar : Type u := ↥S₀
  let Ybar : Type u := ↥T₀
  have hXbar_ne : Nonempty Xbar :=
    let ⟨x'⟩ := ‹Nonempty H.node›
    let ⟨y', hy'⟩ := hS₀.1 x'
    ⟨⟨(x', y'), hy'⟩⟩
  have hYbar_ne : Nonempty Ybar :=
    let ⟨y⟩ := ‹Nonempty H.edge›
    let ⟨z, hz⟩ := hT₀.1 y
    ⟨⟨(y, z), hz⟩⟩
  let ω : Xbar → Ybar → ℝ := fun w z ↦ H.kernel w.1.1 z.1.1
  let ω' : Xbar → Ybar → ℝ := fun w z ↦ H'.kernel w.1.2 z.1.2
  let Hbar : Hypernetwork.{u} := ⟨Xbar, Ybar, ω⟩
  let Hbar' : Hypernetwork.{u} := ⟨Xbar, Ybar, ω'⟩
  have hW : H.WeakIso Hbar := by
    rw [Hypernetwork.weakIso_iff_finite]
    obtain ⟨hφ, -⟩ := isCorr_proj_surj' hS₀
    obtain ⟨hψ, -⟩ := isCorr_proj_surj' hT₀
    exact ⟨Xbar, Ybar, (fun w ↦ w.1.1), id, (fun z ↦ z.1.1), id,
      hφ, Function.surjective_id, hψ, Function.surjective_id, fun _ _ ↦ rfl⟩
  have hW' : H'.WeakIso Hbar' := by
    rw [Hypernetwork.weakIso_iff_finite]
    obtain ⟨-, hφ'⟩ := isCorr_proj_surj' hS₀
    obtain ⟨-, hψ'⟩ := isCorr_proj_surj' hT₀
    exact ⟨Xbar, Ybar, (fun w ↦ w.1.2), id, (fun z ↦ z.1.2), id,
      hφ', Function.surjective_id, hψ', Function.surjective_id, fun _ _ ↦ rfl⟩
  have heq_ed : hypernetworkEDist H H' = hypernetworkEDist Hbar Hbar' :=
    (Hypernetwork.WeakIso.refl H).hypernetworkEDist_eq (Hypernetwork.WeakIso.refl H') |>.trans
      (hW.hypernetworkEDist_eq hW')
  have heq_d : hypernetworkDist H H' = hypernetworkDist Hbar Hbar' := by
    rw [hypernetworkDist_def, hypernetworkDist_def, heq_ed]
  have hinf_eq : (⨅ (S : Set (H.node × H'.node)) (_ : Metric.IsCorrespondence S)
      (T : Set (H.edge × H'.edge)) (_ : Metric.IsCorrespondence T),
        hypernetworkEDistortion H H' S T) = hypernetworkEDistortion H H' S₀ T₀ := by
    refine le_antisymm (iInf₂_le_of_le S₀ hS₀ (iInf₂_le T₀ hT₀)) ?_
    exact le_iInf₂ fun S hS ↦ le_iInf₂ fun T hT ↦
      hp₀ (⟨S, hS⟩, ⟨T, hT⟩) (Finset.mem_univ _)
  have hdist_eq : hypernetworkEDistortion H H' S₀ T₀ =
      ENNReal.ofReal (sSup (Set.range fun p : Xbar × Ybar ↦ |ω p.1 p.2 - ω' p.1 p.2|)) := by
    have hsup1 : hypernetworkEDistortion H H' S₀ T₀ =
        ⨆ p : Xbar × Ybar, ENNReal.ofReal |ω p.1 p.2 - ω' p.1 p.2| := by
      refine le_antisymm ?_ ?_
      · rw [hypernetworkEDistortion_le_iff]
        rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy
        rw [edist_dist, Real.dist_eq]
        exact le_iSup (fun p : Xbar × Ybar ↦ ENNReal.ofReal |ω p.1 p.2 - ω' p.1 p.2|)
          (⟨(x, x'), hx⟩, ⟨(y, y'), hy⟩)
      · refine iSup_le fun ⟨⟨⟨x, x'⟩, hx⟩, ⟨⟨y, y'⟩, hy⟩⟩ ↦ ?_
        rw [← Real.dist_eq, ← edist_dist]
        exact edist_kernel_le_hypernetworkEDistortion hx hy
    rw [hsup1, ← sSup_range_eq_max_edist_toReal (fun p : Xbar × Ybar ↦ ω p.1 p.2 - ω' p.1 p.2)]
  have hed_val : hypernetworkEDist H H' =
      ENNReal.ofReal (sSup (Set.range fun p : Xbar × Ybar ↦ |ω p.1 p.2 - ω' p.1 p.2|)) / 2 := by
    rw [hypernetworkEDist_def, hinf_eq, hdist_eq]
  have hd_val : hypernetworkDist H H' =
      (1 / 2) * sSup (Set.range fun p : Xbar × Ybar ↦ |ω p.1 p.2 - ω' p.1 p.2|) := by
    have hnonneg : 0 ≤ sSup (Set.range fun p : Xbar × Ybar ↦ |ω p.1 p.2 - ω' p.1 p.2|) := by
      let p0 : Xbar × Ybar := (hXbar_ne.some, hYbar_ne.some)
      exact (abs_nonneg _).trans
        (le_csSup (Set.finite_range _).bddAbove ⟨p0, rfl⟩)
    rw [hypernetworkDist_def, hed_val, ENNReal.toReal_div,
      ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_ofNat, one_div_mul_eq_div]
  refine ⟨Xbar, Ybar, inferInstance, inferInstance, hXbar_ne, hYbar_ne, ω, ω',
    hW, hW', heq_d, hd_val, fun x y ↦ ?_⟩
  rw [hd_val]
  have hle : |ω x y - ω' x y| ≤
      sSup (Set.range fun p : Xbar × Ybar ↦ |ω p.1 p.2 - ω' p.1 p.2|) :=
    le_csSup (Set.finite_range _).bddAbove ⟨(x, y), rfl⟩
  linarith

/-- `FiniteHypernetwork` form of `exists_weakIso_lift_hypernetwork`. -/
theorem FiniteHypernetwork.exists_weakIso_lift (H H' : FiniteHypernetwork.{u})
    [Nonempty H.node] [Nonempty H.edge] [Nonempty H'.node] [Nonempty H'.edge] :
    ∃ (Xbar Ybar : Type u) (_ : Finite Xbar) (_ : Finite Ybar)
      (_ : Nonempty Xbar) (_ : Nonempty Ybar) (ω ω' : Xbar → Ybar → ℝ),
      let Hbar : FiniteHypernetwork.{u} := ⟨⟨Xbar, Ybar, ω⟩⟩
      let Hbar' : FiniteHypernetwork.{u} := ⟨⟨Xbar, Ybar, ω'⟩⟩
      H.toHypernetwork.WeakIso Hbar.toHypernetwork ∧
        H'.toHypernetwork.WeakIso Hbar'.toHypernetwork ∧
        hypernetworkDist H.toHypernetwork H'.toHypernetwork =
          hypernetworkDist Hbar.toHypernetwork Hbar'.toHypernetwork ∧
        hypernetworkDist H.toHypernetwork H'.toHypernetwork =
          (1 / 2) * sSup (Set.range fun p : Xbar × Ybar ↦ |ω p.1 p.2 - ω' p.1 p.2|) := by
  obtain ⟨Xbar, Ybar, hFX, hFY, hNX, hNY, ω, ω', hW, hW', hD, hM, -⟩ :=
    exists_weakIso_lift_hypernetwork H.toHypernetwork H'.toHypernetwork
  exact ⟨Xbar, Ybar, hFX, hFY, hNX, hNY, ω, ω', hW, hW', hD, hM⟩

/-- Common-carrier weak isomorphism lift for finite nonempty networks. -/
theorem exists_weakIso_lift_network (N N' : Network.{u})
    [Finite N.node] [Finite N'.node] [Nonempty N.node] [Nonempty N'.node] :
    ∃ (Xbar : Type u) (_ : Finite Xbar) (_ : Nonempty Xbar) (ω ω' : Xbar → Xbar → ℝ),
      let Nbar : Network.{u} := ⟨Xbar, ω⟩
      let Nbar' : Network.{u} := ⟨Xbar, ω'⟩
      N.WeakIso Nbar ∧ N'.WeakIso Nbar' ∧
        networkDist N N' = networkDist Nbar Nbar' ∧
        networkDist N N' =
          (1 / 2) * sSup (Set.range fun p : Xbar × Xbar ↦ |ω p.1 p.2 - ω' p.1 p.2|) ∧
        (∀ x y : Xbar, |ω x y - ω' x y| ≤ 2 * networkDist N N') := by
  classical
  let CNode := {R : Set (N.node × N'.node) // Metric.IsCorrespondence R}
  let _ : Finite CNode := Subtype.finite
  let _ := Fintype.ofFinite CNode
  have hR_univ : Metric.IsCorrespondence (Set.univ : Set (N.node × N'.node)) :=
    ⟨fun _ ↦ ⟨Classical.arbitrary _, trivial⟩, fun _ ↦ ⟨Classical.arbitrary _, trivial⟩⟩
  let _ : Nonempty CNode := ⟨⟨Set.univ, hR_univ⟩⟩
  let F : CNode → ℝ≥0∞ := fun p ↦ networkEDistortion N N' p.1
  obtain ⟨⟨R₀, hR₀⟩, -, hp₀⟩ := Finset.univ.exists_min_image F Finset.univ_nonempty
  let Xbar : Type u := ↥R₀
  have hXbar_ne : Nonempty Xbar :=
    let ⟨x⟩ := ‹Nonempty N.node›
    let ⟨y, hy⟩ := hR₀.1 x
    ⟨⟨(x, y), hy⟩⟩
  let ω : Xbar → Xbar → ℝ := fun u v ↦ N.kernel u.1.1 v.1.1
  let ω' : Xbar → Xbar → ℝ := fun u v ↦ N'.kernel u.1.2 v.1.2
  let Nbar : Network.{u} := ⟨Xbar, ω⟩
  let Nbar' : Network.{u} := ⟨Xbar, ω'⟩
  have hW : N.WeakIso Nbar := by
    intro ε hε
    obtain ⟨hφ, -⟩ := isCorr_proj_surj' hR₀
    exact ⟨Xbar, (fun u ↦ u.1.1), id, hφ, Function.surjective_id,
      fun u v ↦ by simpa only [Nbar, ω, id_eq, sub_self, abs_zero] using hε⟩
  have hW' : N'.WeakIso Nbar' := by
    intro ε hε
    obtain ⟨-, hφ'⟩ := isCorr_proj_surj' hR₀
    exact ⟨Xbar, (fun u ↦ u.1.2), id, hφ', Function.surjective_id,
      fun u v ↦ by simpa only [Nbar', ω', id_eq, sub_self, abs_zero] using hε⟩
  have heq_ed : networkEDist N N' = networkEDist Nbar Nbar' :=
    (Network.WeakIso.refl N).networkEDist_eq (Network.WeakIso.refl N') |>.trans
      (hW.networkEDist_eq hW')
  have heq_d : networkDist N N' = networkDist Nbar Nbar' := by
    rw [networkDist_def, networkDist_def, heq_ed]
  have hinf_eq : (⨅ (R : Set (N.node × N'.node)) (_ : Metric.IsCorrespondence R),
      networkEDistortion N N' R) = networkEDistortion N N' R₀ := by
    refine le_antisymm (iInf₂_le R₀ hR₀) ?_
    exact le_iInf₂ fun R hR ↦ hp₀ ⟨R, hR⟩ (Finset.mem_univ _)
  have hdist_eq : networkEDistortion N N' R₀ =
      ENNReal.ofReal (sSup (Set.range fun p : Xbar × Xbar ↦ |ω p.1 p.2 - ω' p.1 p.2|)) := by
    have hsup1 : networkEDistortion N N' R₀ =
        ⨆ p : Xbar × Xbar, ENNReal.ofReal |ω p.1 p.2 - ω' p.1 p.2| := by
      refine le_antisymm ?_ ?_
      · rw [networkEDistortion_le_iff]
        rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy
        rw [edist_dist, Real.dist_eq]
        exact le_iSup (fun p : Xbar × Xbar ↦ ENNReal.ofReal |ω p.1 p.2 - ω' p.1 p.2|)
          (⟨(x, x'), hx⟩, ⟨(y, y'), hy⟩)
      · refine iSup_le fun ⟨⟨⟨x, x'⟩, hx⟩, ⟨⟨y, y'⟩, hy⟩⟩ ↦ ?_
        rw [← Real.dist_eq, ← edist_dist]
        exact edist_kernel_le_networkEDistortion hx hy
    rw [hsup1, ← sSup_range_eq_max_edist_toReal (fun p : Xbar × Xbar ↦ ω p.1 p.2 - ω' p.1 p.2)]
  have hed_val : networkEDist N N' =
      ENNReal.ofReal (sSup (Set.range fun p : Xbar × Xbar ↦ |ω p.1 p.2 - ω' p.1 p.2|)) / 2 := by
    rw [networkEDist_def, hinf_eq, hdist_eq]
  have hd_val : networkDist N N' =
      (1 / 2) * sSup (Set.range fun p : Xbar × Xbar ↦ |ω p.1 p.2 - ω' p.1 p.2|) := by
    have hnonneg : 0 ≤ sSup (Set.range fun p : Xbar × Xbar ↦ |ω p.1 p.2 - ω' p.1 p.2|) := by
      let p0 : Xbar × Xbar := (hXbar_ne.some, hXbar_ne.some)
      exact (abs_nonneg _).trans (le_csSup (Set.finite_range _).bddAbove ⟨p0, rfl⟩)
    rw [networkDist_def, hed_val, ENNReal.toReal_div,
      ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_ofNat, one_div_mul_eq_div]
  refine ⟨Xbar, inferInstance, hXbar_ne, ω, ω', hW, hW', heq_d, hd_val, fun x y ↦ ?_⟩
  rw [hd_val]
  have hle : |ω x y - ω' x y| ≤
      sSup (Set.range fun p : Xbar × Xbar ↦ |ω p.1 p.2 - ω' p.1 p.2|) :=
    le_csSup (Set.finite_range _).bddAbove ⟨(x, y), rfl⟩
  linarith

/-- `FiniteNetwork` form of `exists_weakIso_lift_network`. -/
theorem FiniteNetwork.exists_weakIso_lift (N N' : FiniteNetwork.{u})
    [Nonempty N.node] [Nonempty N'.node] :
    ∃ (Xbar : Type u) (_ : Finite Xbar) (_ : Nonempty Xbar) (ω ω' : Xbar → Xbar → ℝ),
      let Nbar : FiniteNetwork.{u} := ⟨⟨Xbar, ω⟩⟩
      let Nbar' : FiniteNetwork.{u} := ⟨⟨Xbar, ω'⟩⟩
      N.toNetwork.WeakIso Nbar.toNetwork ∧ N'.toNetwork.WeakIso Nbar'.toNetwork ∧
        networkDist N.toNetwork N'.toNetwork = networkDist Nbar.toNetwork Nbar'.toNetwork ∧
        networkDist N.toNetwork N'.toNetwork =
          (1 / 2) * sSup (Set.range fun p : Xbar × Xbar ↦ |ω p.1 p.2 - ω' p.1 p.2|) := by
  obtain ⟨Xbar, hFX, hNX, ω, ω', hW, hW', hD, hM, -⟩ :=
    exists_weakIso_lift_network N.toNetwork N'.toNetwork
  exact ⟨Xbar, hFX, hNX, ω, ω', hW, hW', hD, hM⟩

end WeakIsoLift

section Graphifications

/-- The bipartite network $\mathsf{B}(H) = (X \sqcup Y, \omega_{\mathsf{B}})$ associated with a
hypernetwork $H = (X, Y, \omega)$. -/
def bipartiteGraph (H : Hypernetwork.{u}) : Network.{u} where
  node := H.node ⊕ H.edge
  kernel w z := match w, z with
    | .inl x, .inr y => H.kernel x y
    | .inr y, .inl x => H.kernel x y
    | _, _ => 0

@[simp] theorem bipartiteGraph_node (H : Hypernetwork.{u}) :
    (bipartiteGraph H).node = (H.node ⊕ H.edge) := rfl

@[simp] theorem bipartiteGraph_kernel_inl_inl (H : Hypernetwork.{u}) (x x' : H.node) :
    (bipartiteGraph H).kernel (.inl x) (.inl x') = 0 := rfl

@[simp] theorem bipartiteGraph_kernel_inr_inr (H : Hypernetwork.{u}) (y y' : H.edge) :
    (bipartiteGraph H).kernel (.inr y) (.inr y') = 0 := rfl

@[simp] theorem bipartiteGraph_kernel_inl_inr (H : Hypernetwork.{u}) (x : H.node) (y : H.edge) :
    (bipartiteGraph H).kernel (.inl x) (.inr y) = H.kernel x y := rfl

@[simp] theorem bipartiteGraph_kernel_inr_inl (H : Hypernetwork.{u}) (y : H.edge) (x : H.node) :
    (bipartiteGraph H).kernel (.inr y) (.inl x) = H.kernel x y := rfl

/-- Finite network version of `bipartiteGraph` on `FiniteHypernetwork`. -/
def bipartiteFiniteGraph (H : FiniteHypernetwork.{u}) : FiniteNetwork.{u} where
  toNetwork := bipartiteGraph H.toHypernetwork
  finiteNode := inferInstanceAs (Finite (H.node ⊕ H.edge))

/-- Transpose instances so `cliqueGraph H.transpose` and `lineGraph H` share typeclasses. -/
instance Hypernetwork.instFiniteTransposeEdge (H : Hypernetwork.{u}) [Finite H.node] :
    Finite H.transpose.edge := ‹Finite H.node›

/-- Transpose edge nonemptiness instance for `lineGraph H`. -/
instance Hypernetwork.instNonemptyTransposeEdge (H : Hypernetwork.{u}) [Nonempty H.node] :
    Nonempty H.transpose.edge := ‹Nonempty H.node›

/-- Kernel $\omega_{\mathsf{Q}}(x_1, x_2) = \max_{y \in Y} |\min(\omega(x_1, y), \omega(x_2, y))|$
of the clique expansion network (returning $0$ when $Y$ is empty). -/
noncomputable def cliqueGraphKernel (H : Hypernetwork.{u}) [Finite H.edge]
    (x₁ x₂ : H.node) : ℝ := by
  classical
  let _ := Fintype.ofFinite H.edge
  exact if h : Nonempty H.edge then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr h)
      (fun y ↦ |min (H.kernel x₁ y) (H.kernel x₂ y)|)
  else 0

/-- The clique expansion network $\mathsf{Q}(H) = (X, \omega_{\mathsf{Q}})$ of a hypernetwork $H$
with finite edge set. -/
noncomputable def cliqueGraph (H : Hypernetwork.{u}) [Finite H.edge] : Network.{u} where
  node := H.node
  kernel := cliqueGraphKernel H

@[simp] theorem cliqueGraph_node (H : Hypernetwork.{u}) [Finite H.edge] :
    (cliqueGraph H).node = H.node := rfl

/-- Characterization of the clique expansion kernel using `Finset.sup'` when $Y$ is nonempty. -/
theorem cliqueGraph_kernel_eq_sup' (H : Hypernetwork.{u}) [Fintype H.edge] [Nonempty H.edge]
    (x₁ x₂ : H.node) :
    (cliqueGraph H).kernel x₁ x₂ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun y : H.edge ↦ |min (H.kernel x₁ y) (H.kernel x₂ y)|) := by
  classical
  change (if h : Nonempty H.edge then _ else 0) = _
  split_ifs
  convert rfl

/-- Characterization of the clique expansion kernel via `sSup`. -/
theorem cliqueGraph_kernel_eq_sSup (H : Hypernetwork.{u}) [Finite H.edge] (x₁ x₂ : H.node) :
    (cliqueGraph H).kernel x₁ x₂ =
      sSup (Set.range fun y : H.edge ↦ |min (H.kernel x₁ y) (H.kernel x₂ y)|) := by
  classical
  let _ := Fintype.ofFinite H.edge
  change (if h : Nonempty H.edge then _ else 0) = _
  split_ifs with h
  · have hbd : BddAbove (Set.range fun y : H.edge ↦ |min (H.kernel x₁ y) (H.kernel x₂ y)|) :=
      (Set.finite_range _).bddAbove
    refine le_antisymm ?_ ?_
    · exact Finset.sup'_le _ _ fun y _ ↦ le_csSup hbd ⟨y, rfl⟩
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      exact Finset.le_sup' (fun z : H.edge ↦ |min (H.kernel x₁ z) (H.kernel x₂ z)|)
        (Finset.mem_univ y)
  · have hempty : IsEmpty H.edge := not_nonempty_iff.mp h
    simp [Set.range_eq_empty]

/-- Each hyperedge bounds `|min (H.kernel x₁ y) (H.kernel x₂ y)|` below `cliqueGraph`. -/
theorem abs_min_le_cliqueGraph_kernel (H : Hypernetwork.{u}) [Finite H.edge]
    (x₁ x₂ : H.node) (y : H.edge) :
    |min (H.kernel x₁ y) (H.kernel x₂ y)| ≤ (cliqueGraph H).kernel x₁ x₂ := by
  rw [cliqueGraph_kernel_eq_sSup]
  exact le_csSup (Set.finite_range _).bddAbove ⟨y, rfl⟩

/-- Upper-bound equivalence for the clique expansion kernel when $Y$ is nonempty. -/
theorem cliqueGraph_kernel_le_iff (H : Hypernetwork.{u}) [Finite H.edge] [Nonempty H.edge]
    {x₁ x₂ : H.node} {c : ℝ} :
    (cliqueGraph H).kernel x₁ x₂ ≤ c ↔
      ∀ y : H.edge, |min (H.kernel x₁ y) (H.kernel x₂ y)| ≤ c := by
  rw [cliqueGraph_kernel_eq_sSup]
  refine ⟨fun h y ↦ (le_csSup (Set.finite_range _).bddAbove ⟨y, rfl⟩).trans h, fun h ↦ ?_⟩
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨y, rfl⟩; exact h y)

/-- Nonnegativity of the clique expansion kernel. -/
theorem cliqueGraph_kernel_nonneg (H : Hypernetwork.{u}) [Finite H.edge] (x₁ x₂ : H.node) :
    0 ≤ (cliqueGraph H).kernel x₁ x₂ := by
  by_cases h : Nonempty H.edge
  · obtain ⟨y⟩ := h
    exact (abs_nonneg _).trans (abs_min_le_cliqueGraph_kernel H x₁ x₂ y)
  · rw [cliqueGraph_kernel_eq_sSup]
    have hempty : IsEmpty H.edge := not_nonempty_iff.mp h
    simp [Set.range_eq_empty]

/-- Symmetry of the clique expansion kernel. -/
theorem cliqueGraph_kernel_symm (H : Hypernetwork.{u}) [Finite H.edge] (x₁ x₂ : H.node) :
    (cliqueGraph H).kernel x₁ x₂ = (cliqueGraph H).kernel x₂ x₁ := by
  simp only [cliqueGraph_kernel_eq_sSup, min_comm]

/-- Finite network version of `cliqueGraph` on `FiniteHypernetwork`. -/
noncomputable def cliqueFiniteGraph (H : FiniteHypernetwork.{u}) : FiniteNetwork.{u} where
  toNetwork := cliqueGraph H.toHypernetwork
  finiteNode := H.finiteNode

/-- The line graph $\mathsf{L}(H) = (Y, \omega_{\mathsf{L}})$ of a hypernetwork $H$ with finite
node set, where $\omega_{\mathsf{L}}(y_1, y_2) = \max_{x \in X} |\min(\omega(x, y_1),
\omega(x, y_2))|$. -/
noncomputable def lineGraph (H : Hypernetwork.{u}) [Finite H.node] : Network.{u} :=
  cliqueGraph H.transpose

@[simp] theorem lineGraph_node (H : Hypernetwork.{u}) [Finite H.node] :
    (lineGraph H).node = H.edge := rfl

/-- Line graph as the clique expansion of `H.transpose`. -/
theorem lineGraph_eq_cliqueGraph_transpose (H : Hypernetwork.{u}) [Finite H.node] :
    lineGraph H = cliqueGraph H.transpose := rfl

/-- Characterization of the line graph kernel using `Finset.sup'` when $X$ is nonempty. -/
theorem lineGraph_kernel_eq_sup' (H : Hypernetwork.{u}) [Fintype H.node] [Nonempty H.node]
    (y₁ y₂ : H.edge) :
    (lineGraph H).kernel y₁ y₂ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : H.node ↦ |min (H.kernel x y₁) (H.kernel x y₂)|) := by
  let _ : Fintype H.transpose.edge := ‹Fintype H.node›
  exact cliqueGraph_kernel_eq_sup' H.transpose y₁ y₂

/-- Characterization of the line graph kernel via `sSup`. -/
theorem lineGraph_kernel_eq_sSup (H : Hypernetwork.{u}) [Finite H.node] (y₁ y₂ : H.edge) :
    (lineGraph H).kernel y₁ y₂ =
      sSup (Set.range fun x : H.node ↦ |min (H.kernel x y₁) (H.kernel x y₂)|) :=
  cliqueGraph_kernel_eq_sSup H.transpose y₁ y₂

/-- Each node bounds `|min (H.kernel x y₁) (H.kernel x y₂)|` below `lineGraph`. -/
theorem abs_min_le_lineGraph_kernel (H : Hypernetwork.{u}) [Finite H.node]
    (x : H.node) (y₁ y₂ : H.edge) :
    |min (H.kernel x y₁) (H.kernel x y₂)| ≤ (lineGraph H).kernel y₁ y₂ :=
  abs_min_le_cliqueGraph_kernel H.transpose y₁ y₂ x

/-- Upper-bound equivalence for the line graph kernel when $X$ is nonempty. -/
theorem lineGraph_kernel_le_iff (H : Hypernetwork.{u}) [Finite H.node] [Nonempty H.node]
    {y₁ y₂ : H.edge} {c : ℝ} :
    (lineGraph H).kernel y₁ y₂ ≤ c ↔
      ∀ x : H.node, |min (H.kernel x y₁) (H.kernel x y₂)| ≤ c :=
  cliqueGraph_kernel_le_iff H.transpose

/-- Nonnegativity of the line graph kernel. -/
theorem lineGraph_kernel_nonneg (H : Hypernetwork.{u}) [Finite H.node] (y₁ y₂ : H.edge) :
    0 ≤ (lineGraph H).kernel y₁ y₂ :=
  cliqueGraph_kernel_nonneg H.transpose y₁ y₂

/-- Symmetry of the line graph kernel. -/
theorem lineGraph_kernel_symm (H : Hypernetwork.{u}) [Finite H.node] (y₁ y₂ : H.edge) :
    (lineGraph H).kernel y₁ y₂ = (lineGraph H).kernel y₂ y₁ :=
  cliqueGraph_kernel_symm H.transpose y₁ y₂

/-- Finite network version of `lineGraph` on `FiniteHypernetwork`. -/
noncomputable def lineFiniteGraph (H : FiniteHypernetwork.{u}) : FiniteNetwork.{u} where
  toNetwork := lineGraph H.toHypernetwork
  finiteNode := H.finiteEdge

end Graphifications

section LabeledBipartite

/-- A labeled bipartite finite network $N = (X \sqcup Y, \omega) \in \mathcal{B}$ with fixed
finite parts `left` ($X$) and `right` ($Y$), vanishing intra-part weights, and symmetric
cross-part kernel. -/
@[ext]
structure LabeledBipartiteNetwork : Type (u + 1) where
  /-- Left part (nodes of the corresponding hypernetwork). -/
  left : Type u
  /-- Right part (hyperedges of the corresponding hypernetwork). -/
  right : Type u
  /-- Finiteness of the left part. -/
  [finiteLeft : Finite left]
  /-- Finiteness of the right part. -/
  [finiteRight : Finite right]
  /-- Symmetric bipartite kernel on `left ⊕ right`. -/
  kernel : left ⊕ right → left ⊕ right → ℝ
  /-- Vanishing kernel on pairs in the left part. -/
  kernel_left_left : ∀ x x' : left, kernel (.inl x) (.inl x') = 0
  /-- Vanishing kernel on pairs in the right part. -/
  kernel_right_right : ∀ y y' : right, kernel (.inr y) (.inr y') = 0
  /-- Symmetry between left-right and right-left pairs. -/
  kernel_symm : ∀ (x : left) (y : right), kernel (.inl x) (.inr y) = kernel (.inr y) (.inl x)

instance (N : LabeledBipartiteNetwork.{u}) : Finite N.left := N.finiteLeft
instance (N : LabeledBipartiteNetwork.{u}) : Finite N.right := N.finiteRight

/-- Underlying `Network` of a `LabeledBipartiteNetwork`. -/
abbrev LabeledBipartiteNetwork.toNetwork (N : LabeledBipartiteNetwork.{u}) : Network.{u} where
  node := N.left ⊕ N.right
  kernel := N.kernel

/-- Underlying `FiniteNetwork` of a `LabeledBipartiteNetwork`. -/
def LabeledBipartiteNetwork.toFiniteNetwork (N : LabeledBipartiteNetwork.{u}) :
    FiniteNetwork.{u} where
  toNetwork := N.toNetwork
  finiteNode := inferInstance

/-- A correspondence $R \in \mathcal{R}_{\mathcal{B}}(X \sqcup Y, X' \sqcup Y')$ between labeled
bipartite networks preserving the left/right partition. -/
def IsLabeledCorrespondence (N N' : LabeledBipartiteNetwork.{u})
    (R : Set ((N.left ⊕ N.right) × (N'.left ⊕ N'.right))) : Prop :=
  Metric.IsCorrespondence R ∧
    ∀ p ∈ R, (∃ x x', p = (.inl x, .inl x')) ∨ (∃ y y', p = (.inr y, .inr y'))

theorem isLabeledCorrespondence_def (N N' : LabeledBipartiteNetwork.{u})
    (R : Set ((N.left ⊕ N.right) × (N'.left ⊕ N'.right))) :
    IsLabeledCorrespondence N N' R =
      (Metric.IsCorrespondence R ∧
        ∀ p ∈ R, (∃ x x', p = (.inl x, .inl x')) ∨ (∃ y y', p = (.inr y, .inr y'))) := rfl

@[simp, grind =]
theorem isLabeledCorrespondence_iff (N N' : LabeledBipartiteNetwork.{u})
    {R : Set ((N.left ⊕ N.right) × (N'.left ⊕ N'.right))} :
    IsLabeledCorrespondence N N' R ↔
      Metric.IsCorrespondence R ∧
        ∀ p ∈ R, (∃ x x', p = (.inl x, .inl x')) ∨ (∃ y y', p = (.inr y, .inr y')) := Iff.rfl

/-- Extended raw labeled network distance (without the factor $1/2$, matching the literal
infimum of $\mathrm{edis}_{\mathcal{N}}(R)$ over labeled correspondences). -/
noncomputable def labeledNetworkEDistRaw (N N' : LabeledBipartiteNetwork.{u}) : ℝ≥0∞ :=
  ⨅ (R : Set ((N.left ⊕ N.right) × (N'.left ⊕ N'.right))) (_ : IsLabeledCorrespondence N N' R),
    networkEDistortion N.toNetwork N'.toNetwork R

/-- Real raw labeled network distance $d_{\mathcal{B}}^{\mathrm{raw}}(N, N')$ without the $1/2$
normalization factor. -/
noncomputable def labeledNetworkDistRaw (N N' : LabeledBipartiteNetwork.{u}) : ℝ :=
  (labeledNetworkEDistRaw N N').toReal

/-- Normalized extended labeled network distance $d_{\mathcal{B}}(N, N') \in [0, \infty]$ (with
the $1/2$ factor matching `networkEDist` and `hypernetworkEDist`). -/
noncomputable def labeledNetworkEDist (N N' : LabeledBipartiteNetwork.{u}) : ℝ≥0∞ :=
  labeledNetworkEDistRaw N N' / 2

/-- Normalized real labeled network distance $d_{\mathcal{B}}(N, N') \in \mathbb{R}_{\ge 0}$. -/
noncomputable def labeledNetworkDist (N N' : LabeledBipartiteNetwork.{u}) : ℝ :=
  (labeledNetworkEDist N N').toReal

theorem labeledNetworkEDistRaw_def (N N' : LabeledBipartiteNetwork.{u}) :
    labeledNetworkEDistRaw N N' =
      ⨅ (R : Set ((N.left ⊕ N.right) × (N'.left ⊕ N'.right))) (_ : IsLabeledCorrespondence N N' R),
        networkEDistortion N.toNetwork N'.toNetwork R := rfl

theorem labeledNetworkDistRaw_def (N N' : LabeledBipartiteNetwork.{u}) :
    labeledNetworkDistRaw N N' = (labeledNetworkEDistRaw N N').toReal := rfl

theorem labeledNetworkEDist_def (N N' : LabeledBipartiteNetwork.{u}) :
    labeledNetworkEDist N N' = labeledNetworkEDistRaw N N' / 2 := rfl

theorem labeledNetworkDist_def (N N' : LabeledBipartiteNetwork.{u}) :
    labeledNetworkDist N N' = (labeledNetworkEDist N N').toReal := rfl

/-- When labeled correspondences exist, `labeledNetworkDistRaw` equals the real infimum of
`networkDistortion` over labeled correspondences. -/
theorem labeledNetworkDistRaw_eq_sInf (N N' : LabeledBipartiteNetwork.{u})
    (hne : ∃ R, IsLabeledCorrespondence N N' R) :
    labeledNetworkDistRaw N N' =
      sInf ((fun R ↦ networkDistortion N.toNetwork N'.toNetwork R) ''
        {R | IsLabeledCorrespondence N N' R}) := by
  classical
  have hN : N.toNetwork.IsBounded := Network.IsBounded.of_finite N.toNetwork
  have hN' : N'.toNetwork.IsBounded := Network.IsBounded.of_finite N'.toNetwork
  let _ : Finite {R | IsLabeledCorrespondence N N' R} := Subtype.finite
  let _ := Fintype.ofFinite {R | IsLabeledCorrespondence N N' R}
  obtain ⟨R₀, hR₀⟩ := hne
  let _ : Nonempty {R | IsLabeledCorrespondence N N' R} := ⟨⟨R₀, hR₀⟩⟩
  obtain ⟨⟨Rₘ, hRₘ⟩, -, hmin⟩ := Finset.univ.exists_min_image
    (fun R : {R | IsLabeledCorrespondence N N' R} ↦ networkEDistortion N.toNetwork N'.toNetwork R.1)
    Finset.univ_nonempty
  have hfin : networkEDistortion N.toNetwork N'.toNetwork Rₘ ≠ ⊤ :=
    networkEDistortion_ne_top_of_isBounded hN hN' Rₘ
  have hinf_eq : labeledNetworkEDistRaw N N' =
      networkEDistortion N.toNetwork N'.toNetwork Rₘ := by
    refine le_antisymm (iInf₂_le Rₘ hRₘ) ?_
    exact le_iInf₂ fun R hR ↦ hmin ⟨R, hR⟩ (Finset.mem_univ _)
  rw [labeledNetworkDistRaw_def, hinf_eq, ← networkDistortion_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, Rₘ, hRₘ, rfl⟩ ?_
    rintro _ ⟨R, hR, rfl⟩
    exact ENNReal.toReal_mono (networkEDistortion_ne_top_of_isBounded hN hN' R)
      (hmin ⟨R, hR⟩ (Finset.mem_univ _))
  · exact csInf_le ⟨0, by rintro _ ⟨R, -, rfl⟩; exact networkDistortion_nonneg _ _ _⟩
      ⟨Rₘ, hRₘ, rfl⟩

/-- The bipartite graphification bijection $\mathsf{B} : \mathcal{FH} \simeq \mathcal{B}$
between finite hypernetworks and labeled bipartite networks. -/
def bipartiteEquiv : FiniteHypernetwork.{u} ≃ LabeledBipartiteNetwork.{u} where
  toFun H :=
    { left := H.node
      right := H.edge
      finiteLeft := H.finiteNode
      finiteRight := H.finiteEdge
      kernel := (bipartiteGraph H.toHypernetwork).kernel
      kernel_left_left := fun _ _ ↦ rfl
      kernel_right_right := fun _ _ ↦ rfl
      kernel_symm := fun _ _ ↦ rfl }
  invFun N :=
    { node := N.left
      edge := N.right
      finiteNode := N.finiteLeft
      finiteEdge := N.finiteRight
      kernel := fun x y ↦ N.kernel (.inl x) (.inr y) }
  left_inv _ := rfl
  right_inv N := by
    refine LabeledBipartiteNetwork.ext rfl rfl (heq_of_eq ?_)
    funext w z
    rcases w with x | y <;> rcases z with x' | y'
    · exact (N.kernel_left_left x x').symm
    · rfl
    · exact N.kernel_symm x' y
    · exact (N.kernel_right_right y y').symm

@[simp] theorem bipartiteEquiv_apply_left (H : FiniteHypernetwork.{u}) :
    (bipartiteEquiv H).left = H.node := rfl

@[simp] theorem bipartiteEquiv_apply_right (H : FiniteHypernetwork.{u}) :
    (bipartiteEquiv H).right = H.edge := rfl

@[simp] theorem bipartiteEquiv_apply_kernel (H : FiniteHypernetwork.{u}) :
    (bipartiteEquiv H).kernel = (bipartiteGraph H.toHypernetwork).kernel := rfl

@[simp] theorem bipartiteEquiv_apply_toNetwork (H : FiniteHypernetwork.{u}) :
    (bipartiteEquiv H).toNetwork = bipartiteGraph H.toHypernetwork := rfl

@[simp] theorem bipartiteEquiv_symm_apply_toHypernetwork (N : LabeledBipartiteNetwork.{u}) :
    (bipartiteEquiv.symm N).toHypernetwork =
      ⟨N.left, N.right, fun x y ↦ N.kernel (.inl x) (.inr y)⟩ := rfl

private def pairToLabeledCorr {H₁ H₂ : FiniteHypernetwork.{u}}
    (S : Set (H₁.node × H₂.node)) (T : Set (H₁.edge × H₂.edge)) :
    Set ((bipartiteEquiv H₁).toNetwork.node × (bipartiteEquiv H₂).toNetwork.node) :=
  (fun p ↦ (.inl p.1, .inl p.2)) '' S ∪ (fun q ↦ (.inr q.1, .inr q.2)) '' T

private lemma isLabeledCorr_pairToLabeledCorr {H₁ H₂ : FiniteHypernetwork.{u}}
    {S : Set (H₁.node × H₂.node)} {T : Set (H₁.edge × H₂.edge)}
    (hS : Metric.IsCorrespondence S) (hT : Metric.IsCorrespondence T) :
    IsLabeledCorrespondence (bipartiteEquiv H₁) (bipartiteEquiv H₂) (pairToLabeledCorr S T) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro (x | y)
    · obtain ⟨x', hx'⟩ := hS.1 x; exact ⟨.inl x', Or.inl ⟨(x, x'), hx', rfl⟩⟩
    · obtain ⟨y', hy'⟩ := hT.1 y; exact ⟨.inr y', Or.inr ⟨(y, y'), hy', rfl⟩⟩
  · rintro (x' | y')
    · obtain ⟨x, hx⟩ := hS.2 x'; exact ⟨.inl x, Or.inl ⟨(x, x'), hx, rfl⟩⟩
    · obtain ⟨y, hy⟩ := hT.2 y'; exact ⟨.inr y, Or.inr ⟨(y, y'), hy, rfl⟩⟩
  · rintro p (⟨⟨x, x'⟩, -, rfl⟩ | ⟨⟨y, y'⟩, -, rfl⟩)
    · exact Or.inl ⟨x, x', rfl⟩
    · exact Or.inr ⟨y, y', rfl⟩

private lemma networkEDistortion_pairToLabeledCorr {H₁ H₂ : FiniteHypernetwork.{u}}
    (S : Set (H₁.node × H₂.node)) (T : Set (H₁.edge × H₂.edge)) :
    networkEDistortion (bipartiteEquiv H₁).toNetwork (bipartiteEquiv H₂).toNetwork
      (pairToLabeledCorr S T) =
      hypernetworkEDistortion H₁.toHypernetwork H₂.toHypernetwork S T := by
  refine le_antisymm ?_ ?_
  · rw [networkEDistortion_le_iff]
    rintro p (⟨⟨x, x'⟩, hx, rfl⟩ | ⟨⟨y, y'⟩, hy, rfl⟩)
      q (⟨⟨z, z'⟩, hz, rfl⟩ | ⟨⟨w, w'⟩, hw, rfl⟩)
    · simp
    · simpa using edist_kernel_le_hypernetworkEDistortion hx hw
    · simpa using edist_kernel_le_hypernetworkEDistortion hz hy
    · simp
  · rw [hypernetworkEDistortion_le_iff]
    rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy
    have hp : (Sum.inl x, Sum.inl x') ∈ pairToLabeledCorr S T := Or.inl ⟨(x, x'), hx, rfl⟩
    have hq : (Sum.inr y, Sum.inr y') ∈ pairToLabeledCorr S T := Or.inr ⟨(y, y'), hy, rfl⟩
    simpa using edist_kernel_le_networkEDistortion hp hq

private lemma labeledNetworkEDistRaw_eq_inf_hypernetworkEDistortion
    (H₁ H₂ : FiniteHypernetwork.{u}) :
    labeledNetworkEDistRaw (bipartiteEquiv H₁) (bipartiteEquiv H₂) =
      ⨅ (S : Set (H₁.node × H₂.node)) (_ : Metric.IsCorrespondence S)
        (T : Set (H₁.edge × H₂.edge)) (_ : Metric.IsCorrespondence T),
          hypernetworkEDistortion H₁.toHypernetwork H₂.toHypernetwork S T := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun S hS ↦ le_iInf₂ fun T hT ↦ ?_
    exact iInf₂_le_of_le (pairToLabeledCorr S T) (isLabeledCorr_pairToLabeledCorr hS hT)
      (networkEDistortion_pairToLabeledCorr S T).le
  · refine le_iInf₂ fun R hR ↦ ?_
    let S : Set (H₁.node × H₂.node) := {p | (.inl p.1, .inl p.2) ∈ R}
    let T : Set (H₁.edge × H₂.edge) := {q | (.inr q.1, .inr q.2) ∈ R}
    have hS : Metric.IsCorrespondence S := by
      refine ⟨fun x ↦ ?_, fun x' ↦ ?_⟩
      · obtain ⟨z, hz⟩ := hR.1.1 (.inl x)
        rcases hR.2 _ hz with ⟨x₀, x'₀, hEq⟩ | ⟨y₀, y'₀, hEq⟩
        · obtain rfl : x = x₀ := Sum.inl.inj (congrArg Prod.fst hEq)
          obtain rfl : z = .inl x'₀ := congrArg Prod.snd hEq
          exact ⟨x'₀, hz⟩
        · exact False.elim (by cases congrArg Prod.fst hEq)
      · obtain ⟨w, hw⟩ := hR.1.2 (.inl x')
        rcases hR.2 _ hw with ⟨x₀, x'₀, hEq⟩ | ⟨y₀, y'₀, hEq⟩
        · obtain rfl : x' = x'₀ := Sum.inl.inj (congrArg Prod.snd hEq)
          obtain rfl : w = .inl x₀ := congrArg Prod.fst hEq
          exact ⟨x₀, hw⟩
        · exact False.elim (by cases congrArg Prod.snd hEq)
    have hT : Metric.IsCorrespondence T := by
      refine ⟨fun y ↦ ?_, fun y' ↦ ?_⟩
      · obtain ⟨z, hz⟩ := hR.1.1 (.inr y)
        rcases hR.2 _ hz with ⟨x₀, x'₀, hEq⟩ | ⟨y₀, y'₀, hEq⟩
        · exact False.elim (by cases congrArg Prod.fst hEq)
        · obtain rfl : y = y₀ := Sum.inr.inj (congrArg Prod.fst hEq)
          obtain rfl : z = .inr y'₀ := congrArg Prod.snd hEq
          exact ⟨y'₀, hz⟩
      · obtain ⟨w, hw⟩ := hR.1.2 (.inr y')
        rcases hR.2 _ hw with ⟨x₀, x'₀, hEq⟩ | ⟨y₀, y'₀, hEq⟩
        · exact False.elim (by cases congrArg Prod.snd hEq)
        · obtain rfl : y' = y'₀ := Sum.inr.inj (congrArg Prod.snd hEq)
          obtain rfl : w = .inr y₀ := congrArg Prod.fst hEq
          exact ⟨y₀, hw⟩
    have hdist_le :
        hypernetworkEDistortion H₁.toHypernetwork H₂.toHypernetwork S T ≤
          networkEDistortion (bipartiteEquiv H₁).toNetwork (bipartiteEquiv H₂).toNetwork R := by
      rw [hypernetworkEDistortion_le_iff]
      rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy
      simpa using edist_kernel_le_networkEDistortion
        (N := (bipartiteEquiv H₁).toNetwork) (N' := (bipartiteEquiv H₂).toNetwork) hx hy
    exact (iInf₂_le_of_le S hS (iInf₂_le T hT)).trans hdist_le

/-- Under the standard $1/2$ normalization, `bipartiteEquiv` is an exact isometry for
extended distances across all finite hypernetworks. -/
theorem hypernetworkEDist_eq_labeledNetworkEDist (H₁ H₂ : FiniteHypernetwork.{u}) :
    hypernetworkEDist H₁.toHypernetwork H₂.toHypernetwork =
      labeledNetworkEDist (bipartiteEquiv H₁) (bipartiteEquiv H₂) := by
  rw [hypernetworkEDist_def, labeledNetworkEDist_def,
    labeledNetworkEDistRaw_eq_inf_hypernetworkEDistortion]

/-- Real-valued exact isometry under the $1/2$ normalization. -/
theorem hypernetworkDist_eq_labeledNetworkDist (H₁ H₂ : FiniteHypernetwork.{u}) :
    hypernetworkDist H₁.toHypernetwork H₂.toHypernetwork =
      labeledNetworkDist (bipartiteEquiv H₁) (bipartiteEquiv H₂) := by
  rw [hypernetworkDist_def, labeledNetworkDist_def, hypernetworkEDist_eq_labeledNetworkEDist]

/-- Exact relation under the unscaled labeled network distance $d_{\mathcal{B}}^{\mathrm{raw}}$:
$2\, d_{\mathcal{H}}(H_1, H_2) = d_{\mathcal{B}}^{\mathrm{raw}}(\mathsf{B}(H_1), \mathsf{B}(H_2))$.
-/
theorem two_mul_hypernetworkDist_eq_labeledNetworkDistRaw (H₁ H₂ : FiniteHypernetwork.{u}) :
    2 * hypernetworkDist H₁.toHypernetwork H₂.toHypernetwork =
      labeledNetworkDistRaw (bipartiteEquiv H₁) (bipartiteEquiv H₂) := by
  have heq : 2 * hypernetworkEDist H₁.toHypernetwork H₂.toHypernetwork =
      labeledNetworkEDistRaw (bipartiteEquiv H₁) (bipartiteEquiv H₂) := by
    rw [hypernetworkEDist_eq_labeledNetworkEDist, labeledNetworkEDist_def,
      mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [hypernetworkDist_def, labeledNetworkDistRaw_def, ← heq, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat]

/-- First 1-node, 1-edge counterexample hypernetwork (weight `0`) witnessing the factor-of-$2$
discrepancy in `labeledNetworkDistRaw`. -/
def bipartiteCounterexampleLeft : FiniteHypernetwork.{0} where
  node := Fin 1; edge := Fin 1; kernel _ _ := 0

/-- Second 1-node, 1-edge counterexample hypernetwork (weight `2`) witnessing the factor-of-$2$
discrepancy in `labeledNetworkDistRaw`. -/
def bipartiteCounterexampleRight : FiniteHypernetwork.{0} where
  node := Fin 1; edge := Fin 1; kernel _ _ := 2

/-- Counterexample showing that $d_{\mathcal{H}}(H_1, H_2) = d_{\mathcal{B}}^{\mathrm{raw}}(
\mathsf{B}(H_1), \mathsf{B}(H_2))$ fails under the unscaled definition of $d_{\mathcal{B}}$:
here $d_{\mathcal{H}} = 1 \ne 2 = d_{\mathcal{B}}^{\mathrm{raw}}$. -/
theorem not_hypernetworkDist_eq_labeledNetworkDistRaw :
    hypernetworkDist bipartiteCounterexampleLeft.toHypernetwork
        bipartiteCounterexampleRight.toHypernetwork ≠
      labeledNetworkDistRaw (bipartiteEquiv bipartiteCounterexampleLeft)
        (bipartiteEquiv bipartiteCounterexampleRight) := by
  have hed_val :
      hypernetworkEDist bipartiteCounterexampleLeft.toHypernetwork
        bipartiteCounterexampleRight.toHypernetwork = 1 := by
    let S : Set (bipartiteCounterexampleLeft.node × bipartiteCounterexampleRight.node) := Set.univ
    let T : Set (bipartiteCounterexampleLeft.edge × bipartiteCounterexampleRight.edge) := Set.univ
    have hS : Metric.IsCorrespondence S :=
      ⟨fun _ ↦ ⟨(0 : Fin 1), trivial⟩, fun _ ↦ ⟨(0 : Fin 1), trivial⟩⟩
    have hT : Metric.IsCorrespondence T :=
      ⟨fun _ ↦ ⟨(0 : Fin 1), trivial⟩, fun _ ↦ ⟨(0 : Fin 1), trivial⟩⟩
    have hdist_le : hypernetworkEDistortion bipartiteCounterexampleLeft.toHypernetwork
        bipartiteCounterexampleRight.toHypernetwork S T ≤ 2 := by
      rw [hypernetworkEDistortion_le_iff]
      rintro ⟨_, _⟩ - ⟨_, _⟩ -
      simp [bipartiteCounterexampleLeft, bipartiteCounterexampleRight, edist_dist]
    have hdist_ge :
        ∀ (S' : Set (bipartiteCounterexampleLeft.node × bipartiteCounterexampleRight.node))
          (_ : Metric.IsCorrespondence S')
          (T' : Set (bipartiteCounterexampleLeft.edge × bipartiteCounterexampleRight.edge))
          (_ : Metric.IsCorrespondence T'),
          (2 : ℝ≥0∞) ≤ hypernetworkEDistortion bipartiteCounterexampleLeft.toHypernetwork
            bipartiteCounterexampleRight.toHypernetwork S' T' := by
      intro S' hS' T' hT'
      obtain ⟨x', hx'⟩ := hS'.1 (0 : Fin 1)
      obtain ⟨y', hy'⟩ := hT'.1 (0 : Fin 1)
      have h0 : edist (bipartiteCounterexampleLeft.kernel (0 : Fin 1) (0 : Fin 1))
          (bipartiteCounterexampleRight.kernel x' y') = 2 := by
        simp [bipartiteCounterexampleLeft, bipartiteCounterexampleRight, edist_dist]
      exact h0.symm.trans_le (edist_kernel_le_hypernetworkEDistortion hx' hy')
    have hinf :
        (⨅ (S' : Set (bipartiteCounterexampleLeft.node × bipartiteCounterexampleRight.node))
          (_ : Metric.IsCorrespondence S')
          (T' : Set (bipartiteCounterexampleLeft.edge × bipartiteCounterexampleRight.edge))
          (_ : Metric.IsCorrespondence T'),
            hypernetworkEDistortion bipartiteCounterexampleLeft.toHypernetwork
              bipartiteCounterexampleRight.toHypernetwork S' T') = 2 :=
      le_antisymm ((iInf₂_le_of_le S hS (iInf₂_le T hT)).trans hdist_le)
        (le_iInf₂ fun S' hS' ↦ le_iInf₂ fun T' hT' ↦ hdist_ge S' hS' T' hT')
    rw [hypernetworkEDist_def, hinf]
    exact ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top
  have hd_val : hypernetworkDist bipartiteCounterexampleLeft.toHypernetwork
      bipartiteCounterexampleRight.toHypernetwork = 1 := by
    rw [hypernetworkDist_def, hed_val, ENNReal.toReal_one]
  rw [← two_mul_hypernetworkDist_eq_labeledNetworkDistRaw, hd_val]
  norm_num

end LabeledBipartite

section AffinityNetworks

/-- A node chain $c_n = ((x_0, y_0), (x_1, y_0), \dots, (x_k, y_k), (x_{k+1}, y_k))$ from
$x_0$ to $x_1$ in $X$ passing through hyperedges in $Y$. -/
inductive NodeChain (X Y : Type u) : X → X → Type u where
  | step {x₀ x₁ : X} (y : Y) : NodeChain X Y x₀ x₁
  | cons {x₀ x₁ x₂ : X} (y : Y) : NodeChain X Y x₁ x₂ → NodeChain X Y x₀ x₂

/-- Energy $\mathcal{E}_n(c_n) = \min_{(x, y) \in c_n} |\omega(x, y)|$ of a node chain. -/
def NodeChain.energy {X Y : Type u} (ω : X → Y → ℝ) :
    {x₀ x₁ : X} → NodeChain X Y x₀ x₁ → ℝ
  | x₀, x₁, .step y => min |ω x₀ y| |ω x₁ y|
  | x₀, _, .cons (x₁ := x₁) y c => min (min |ω x₀ y| |ω x₁ y|) (c.energy ω)

@[simp] theorem NodeChain.energy_step {X Y : Type u} (ω : X → Y → ℝ) {x₀ x₁ : X} (y : Y) :
    (NodeChain.step (x₀ := x₀) (x₁ := x₁) y).energy ω = min |ω x₀ y| |ω x₁ y| := rfl

@[simp] theorem NodeChain.energy_cons {X Y : Type u} (ω : X → Y → ℝ) {x₀ x₁ x₂ : X} (y : Y)
    (c : NodeChain X Y x₁ x₂) :
    (NodeChain.cons (x₀ := x₀) y c).energy ω = min (min |ω x₀ y| |ω x₁ y|) (c.energy ω) := rfl

/-- Energy of every node chain is nonnegative. -/
theorem NodeChain.energy_nonneg {X Y : Type u} (ω : X → Y → ℝ) {x₀ x₁ : X}
    (c : NodeChain X Y x₀ x₁) : 0 ≤ c.energy ω := by
  induction c with
  | step y => exact le_min (abs_nonneg _) (abs_nonneg _)
  | cons y c ih => exact le_min (le_min (abs_nonneg _) (abs_nonneg _)) ih

/-- Node chain energy is bounded by any uniform bound `C` on `|ω x y|`. -/
theorem NodeChain.energy_le_upper {X Y : Type u} {ω : X → Y → ℝ} {C : ℝ}
    (hC : ∀ x y, |ω x y| ≤ C) {x₀ x₁ : X} (c : NodeChain X Y x₀ x₁) : c.energy ω ≤ C := by
  cases c with
  | step y => exact (min_le_left _ _).trans (hC _ y)
  | cons y c => exact (min_le_left _ _).trans ((min_le_left _ _).trans (hC _ y))

/-- Energy of a node chain is attained at some incidence pair `(x, y)`. -/
theorem NodeChain.exists_mem_energy_eq {X Y : Type u} (ω : X → Y → ℝ) {x₀ x₁ : X}
    (c : NodeChain X Y x₀ x₁) : ∃ x : X, ∃ y : Y, c.energy ω = |ω x y| := by
  induction c with
  | @step a b y =>
    rcases le_total |ω a y| |ω b y| with h | h
    · exact ⟨a, y, min_eq_left h⟩
    · exact ⟨b, y, min_eq_right h⟩
  | @cons a b d y c ih =>
    rcases le_total (min |ω a y| |ω b y|) (c.energy ω) with h | h
    · rw [NodeChain.energy, min_eq_left h]
      rcases le_total |ω a y| |ω b y| with hab | hab
      · exact ⟨a, y, min_eq_left hab⟩
      · exact ⟨b, y, min_eq_right hab⟩
    · rw [NodeChain.energy, min_eq_right h]
      exact ih

/-- Concatenation of two compatible node chains. -/
def NodeChain.append {X Y : Type u} :
    {x₀ x₁ x₂ : X} → NodeChain X Y x₀ x₁ → NodeChain X Y x₁ x₂ → NodeChain X Y x₀ x₂
  | _, _, _, .step y, c₂ => .cons y c₂
  | _, _, _, .cons y c₁, c₂ => .cons y (c₁.append c₂)

/-- Energy of concatenated node chains equals the minimum of their energies. -/
theorem NodeChain.energy_append {X Y : Type u} (ω : X → Y → ℝ) {x₀ x₁ x₂ : X}
    (c₁ : NodeChain X Y x₀ x₁) (c₂ : NodeChain X Y x₁ x₂) :
    (c₁.append c₂).energy ω = min (c₁.energy ω) (c₂.energy ω) := by
  induction c₁ with
  | step y => rfl
  | cons y c₁ ih => simp [NodeChain.append, NodeChain.energy, ih, min_assoc]

/-- Reverse of a node chain from $x_0$ to $x_1$ as a node chain from $x_1$ to $x_0$. -/
def NodeChain.reverse {X Y : Type u} : {x₀ x₁ : X} → NodeChain X Y x₀ x₁ → NodeChain X Y x₁ x₀
  | _, _, .step y => .step y
  | _, _, .cons y c => c.reverse.append (.step y)

/-- Reversing a node chain preserves its energy. -/
theorem NodeChain.energy_reverse {X Y : Type u} (ω : X → Y → ℝ) {x₀ x₁ : X}
    (c : NodeChain X Y x₀ x₁) : c.reverse.energy ω = c.energy ω := by
  induction c with
  | step y => exact min_comm _ _
  | cons y c ih =>
    rw [NodeChain.reverse, NodeChain.energy_append, ih, NodeChain.energy, NodeChain.energy,
      min_comm (c.energy ω), min_comm |ω _ y|]

/-- An edge chain $c_e$ from $y_0$ to $y_1$ in $Y$, equivalently a node chain in
$H^{\mathsf{T}}$. -/
abbrev EdgeChain (X Y : Type u) (y₀ y₁ : Y) : Type u := NodeChain Y X y₀ y₁

/-- Energy $\mathcal{E}_e(c_e)$ of an edge chain in a hypernetwork with kernel $\omega$. -/
def EdgeChain.energy {X Y : Type u} (ω : X → Y → ℝ) {y₀ y₁ : Y}
    (c : EdgeChain X Y y₀ y₁) : ℝ :=
  NodeChain.energy (fun y x ↦ ω x y) c

/-- Node affinity $\mathcal{A}_n(x_1, x_2) = \sup_{c_n \in C_n(x_1, x_2)} \mathcal{E}_n(c_n)$. -/
noncomputable def nodeAffinity (H : Hypernetwork.{u}) (x₁ x₂ : H.node) : ℝ :=
  sSup (Set.range fun c : NodeChain H.node H.edge x₁ x₂ ↦ c.energy H.kernel)

/-- Edge affinity $\mathcal{A}_e(y_1, y_2) = \sup_{c_e \in C_e(y_1, y_2)} \mathcal{E}_e(c_e)$. -/
noncomputable def edgeAffinity (H : Hypernetwork.{u}) (y₁ y₂ : H.edge) : ℝ :=
  nodeAffinity H.transpose y₁ y₂

/-- Edge affinity equals node affinity of the transposed hypernetwork. -/
theorem edgeAffinity_eq_nodeAffinity_transpose (H : Hypernetwork.{u}) (y₁ y₂ : H.edge) :
    edgeAffinity H y₁ y₂ = nodeAffinity H.transpose y₁ y₂ := rfl

/-- Supremum characterization of `edgeAffinity` over edge chains. -/
theorem edgeAffinity_eq_sSup (H : Hypernetwork.{u}) (y₁ y₂ : H.edge) :
    edgeAffinity H y₁ y₂ =
      sSup (Set.range fun c : EdgeChain H.node H.edge y₁ y₂ ↦ c.energy H.kernel) := rfl

/-- Node-affinity network $\mathsf{A_n}(H) = (X, \omega_{\mathsf{A_n}})$. -/
noncomputable def nodeAffinityGraph (H : Hypernetwork.{u}) : Network.{u} where
  node := H.node
  kernel := nodeAffinity H

/-- Finite network version of `nodeAffinityGraph`. -/
noncomputable def nodeAffinityFiniteGraph (H : FiniteHypernetwork.{u}) : FiniteNetwork.{u} where
  toNetwork := nodeAffinityGraph H.toHypernetwork
  finiteNode := H.finiteNode

/-- Edge-affinity network $\mathsf{A_e}(H) = (Y, \omega_{\mathsf{A_e}})$. -/
noncomputable def edgeAffinityGraph (H : Hypernetwork.{u}) : Network.{u} where
  node := H.edge
  kernel := edgeAffinity H

/-- Finite network version of `edgeAffinityGraph`. -/
noncomputable def edgeAffinityFiniteGraph (H : FiniteHypernetwork.{u}) : FiniteNetwork.{u} where
  toNetwork := edgeAffinityGraph H.toHypernetwork
  finiteNode := H.finiteEdge

/-- Edge-affinity network equals the node-affinity network of the transposed hypernetwork. -/
theorem edgeAffinityGraph_eq_nodeAffinityGraph_transpose (H : Hypernetwork.{u}) :
    edgeAffinityGraph H = nodeAffinityGraph H.transpose := rfl

/-- Chain energies in a bounded hypernetwork are bounded above. -/
theorem nodeAffinity_bddAbove (H : Hypernetwork.{u}) (hH : H.IsBounded) (x₁ x₂ : H.node) :
    BddAbove (Set.range fun c : NodeChain H.node H.edge x₁ x₂ ↦ c.energy H.kernel) := by
  obtain ⟨C, hC⟩ := hH
  exact ⟨C, by rintro _ ⟨c, rfl⟩; exact NodeChain.energy_le_upper hC c⟩

/-- Every node chain's energy is at most `nodeAffinity`. -/
theorem energy_le_nodeAffinity (H : Hypernetwork.{u}) (hH : H.IsBounded) {x₁ x₂ : H.node}
    (c : NodeChain H.node H.edge x₁ x₂) : c.energy H.kernel ≤ nodeAffinity H x₁ x₂ :=
  le_csSup (nodeAffinity_bddAbove H hH x₁ x₂) ⟨c, rfl⟩

/-- Node affinity is nonnegative when `H.edge` is nonempty. -/
theorem nodeAffinity_nonneg (H : Hypernetwork.{u}) [Nonempty H.edge] (x₁ x₂ : H.node) :
    0 ≤ nodeAffinity H x₁ x₂ := by
  by_cases hbd : BddAbove (Set.range fun c : NodeChain H.node H.edge x₁ x₂ ↦ c.energy H.kernel)
  · obtain ⟨y⟩ := ‹Nonempty H.edge›
    exact (NodeChain.energy_nonneg H.kernel (.step y)).trans
      (le_csSup hbd ⟨.step y, rfl⟩)
  · simp [nodeAffinity, Real.sSup_of_not_bddAbove hbd]

/-- Node affinity is symmetric in its node arguments. -/
theorem nodeAffinity_symm (H : Hypernetwork.{u}) (x₁ x₂ : H.node) :
    nodeAffinity H x₁ x₂ = nodeAffinity H x₂ x₁ := by
  simp only [nodeAffinity]
  have h1 : (Set.range fun c : NodeChain H.node H.edge x₁ x₂ ↦ c.energy H.kernel) =
      Set.range fun c : NodeChain H.node H.edge x₂ x₁ ↦ c.energy H.kernel := by
    ext r; constructor <;> rintro ⟨c, rfl⟩ <;>
      exact ⟨c.reverse, NodeChain.energy_reverse H.kernel c⟩
  rw [h1]

/-- On finite hypernetworks with nonempty edges, `nodeAffinity` is attained by a node chain. -/
theorem exists_nodeChain_energy_eq_nodeAffinity (H : Hypernetwork.{u})
    [Finite H.node] [Finite H.edge] [Nonempty H.edge] (x₁ x₂ : H.node) :
    ∃ c : NodeChain H.node H.edge x₁ x₂, c.energy H.kernel = nodeAffinity H x₁ x₂ := by
  classical
  let s : Set ℝ := Set.range fun c : NodeChain H.node H.edge x₁ x₂ ↦ c.energy H.kernel
  have hsub : s ⊆ Set.range fun p : H.node × H.edge ↦ |H.kernel p.1 p.2| := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨x, y, hxy⟩ := c.exists_mem_energy_eq H.kernel
    exact ⟨(x, y), hxy.symm⟩
  have hfin : s.Finite := (Set.finite_range _).subset hsub
  obtain ⟨y₀⟩ := ‹Nonempty H.edge›
  have hne : s.Nonempty := ⟨(NodeChain.step y₀).energy H.kernel, ⟨.step y₀, rfl⟩⟩
  let _ := hfin.fintype
  obtain ⟨m, hm, hmax⟩ :=
    s.toFinset.exists_max_image id ((Set.Finite.toFinset_nonempty hfin).mpr hne)
  have hm_s : m ∈ s := (Set.Finite.mem_toFinset hfin).mp hm
  have hsup : nodeAffinity H x₁ x₂ = m :=
    le_antisymm (csSup_le hne fun r hr ↦ hmax r ((Set.Finite.mem_toFinset hfin).mpr hr))
      (le_csSup hfin.bddAbove hm_s)
  obtain ⟨c, hc⟩ := show m ∈ s from hm_s
  exact ⟨c, hc.trans hsup.symm⟩

private lemma exists_nodeChain_lift {H H' : Hypernetwork.{u}}
    {S : Set (H.node × H'.node)} {T : Set (H.edge × H'.edge)}
    (hS : Metric.IsCorrespondence S) (hT : Metric.IsCorrespondence T)
    {M : ℝ} (hM : ∀ p ∈ S, ∀ q ∈ T, |H.kernel p.1 q.1 - H'.kernel p.2 q.2| ≤ M)
    {x₁ x₂ : H.node} {x₁' x₂' : H'.node} (h₁ : (x₁, x₁') ∈ S) (h₂ : (x₂, x₂') ∈ S)
    (c : NodeChain H.node H.edge x₁ x₂) :
    ∃ c' : NodeChain H'.node H'.edge x₁' x₂',
      |c.energy H.kernel - c'.energy H'.kernel| ≤ M := by
  induction c generalizing x₁' with
  | @step a b y =>
    obtain ⟨y', hy'⟩ := hT.1 y
    refine ⟨.step y', abs_sub_le_of_min_sub_min ?_ ?_⟩
    · exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hM _ h₁ _ hy')
    · exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hM _ h₂ _ hy')
  | @cons a b d y c ih =>
    obtain ⟨y', hy'⟩ := hT.1 y
    obtain ⟨b', hb'⟩ := hS.1 b
    obtain ⟨c', hc'⟩ := ih hb' h₂
    refine ⟨.cons y' c', abs_sub_le_of_min_sub_min (abs_sub_le_of_min_sub_min ?_ ?_) hc'⟩
    · exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hM _ h₁ _ hy')
    · exact (abs_abs_sub_abs_le_abs_sub _ _).trans (hM _ hb' _ hy')

private lemma Hypernetwork.instFiniteTransposeNode (H : Hypernetwork.{u}) [Finite H.edge] :
    Finite H.transpose.node := ‹Finite H.edge›

private lemma hypernetworkEDist_ne_top_of_finite_nonempty (H H' : Hypernetwork.{u})
    [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge]
    [Nonempty H.node] [Nonempty H.edge] [Nonempty H'.node] [Nonempty H'.edge] :
    hypernetworkEDist H H' ≠ ⊤ :=
  hypernetworkEDist_ne_top_of_isBounded (Hypernetwork.IsBounded.of_finite H)
    (Hypernetwork.IsBounded.of_finite H')
    ⟨fun _ ↦ ‹Nonempty H'.node›, fun _ ↦ ‹Nonempty H.node›⟩
    ⟨fun _ ↦ ‹Nonempty H'.edge›, fun _ ↦ ‹Nonempty H.edge›⟩

private lemma networkEDistortion_nodeAffinityGraph_le {H H' : Hypernetwork.{u}}
    [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge]
    [Nonempty H.edge] [Nonempty H'.edge]
    {S : Set (H.node × H'.node)} {T : Set (H.edge × H'.edge)}
    (hS : Metric.IsCorrespondence S) (hT : Metric.IsCorrespondence T) :
    networkEDistortion (nodeAffinityGraph H) (nodeAffinityGraph H') S ≤
      hypernetworkEDistortion H H' S T := by
  have hfin : hypernetworkEDistortion H H' S T ≠ ⊤ :=
    hypernetworkEDistortion_ne_top_of_isBounded
      (Hypernetwork.IsBounded.of_finite H) (Hypernetwork.IsBounded.of_finite H') S T
  let M : ℝ := hypernetworkDistortion H H' S T
  have hM : ∀ p ∈ S, ∀ q ∈ T, |H.kernel p.1 q.1 - H'.kernel p.2 q.2| ≤ M := by
    intro p hp q hq
    have hed : ENNReal.ofReal |H.kernel p.1 q.1 - H'.kernel p.2 q.2| ≤
        hypernetworkEDistortion H H' S T := by
      simpa only [edist_dist, Real.dist_eq] using edist_kernel_le_hypernetworkEDistortion hp hq
    simpa only [M, hypernetworkDistortion_def, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hfin hed
  have hM_inv : ∀ p ∈ SetRel.inv S, ∀ q ∈ SetRel.inv T,
      |H'.kernel p.1 q.1 - H.kernel p.2 q.2| ≤ M := by
    intro p hp q hq; rw [abs_sub_comm]; exact hM (p.2, p.1) hp (q.2, q.1) hq
  refine (networkEDistortion_le_iff (N := nodeAffinityGraph H)
    (N' := nodeAffinityGraph H') (R := S)).mpr ?_
  rintro ⟨x₁, x₁'⟩ hx₁ ⟨x₂, x₂'⟩ hx₂
  have hle1 : nodeAffinity H x₁ x₂ ≤ nodeAffinity H' x₁' x₂' + M := by
    obtain ⟨c, hc⟩ := exists_nodeChain_energy_eq_nodeAffinity H x₁ x₂
    obtain ⟨c', hc'⟩ := exists_nodeChain_lift hS hT hM hx₁ hx₂ c
    have h1 : c.energy H.kernel ≤ c'.energy H'.kernel + M :=
      sub_le_iff_le_add'.mp ((abs_sub_le_iff.mp hc').1)
    linarith [energy_le_nodeAffinity H' (Hypernetwork.IsBounded.of_finite H') c']
  have hle2 : nodeAffinity H' x₁' x₂' ≤ nodeAffinity H x₁ x₂ + M := by
    obtain ⟨c', hc'⟩ := exists_nodeChain_energy_eq_nodeAffinity H' x₁' x₂'
    obtain ⟨c, hc⟩ := exists_nodeChain_lift hS.inv hT.inv hM_inv hx₁ hx₂ c'
    have h1 : c'.energy H'.kernel ≤ c.energy H.kernel + M :=
      sub_le_iff_le_add'.mp ((abs_sub_le_iff.mp hc).1)
    linarith [energy_le_nodeAffinity H (Hypernetwork.IsBounded.of_finite H) c]
  have habs : |nodeAffinity H x₁ x₂ - nodeAffinity H' x₁' x₂'| ≤ M :=
    abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr hle1, sub_le_iff_le_add'.mpr hle2⟩
  calc
    edist ((nodeAffinityGraph H).kernel x₁ x₂) ((nodeAffinityGraph H').kernel x₁' x₂')
      = ENNReal.ofReal |nodeAffinity H x₁ x₂ - nodeAffinity H' x₁' x₂'| := by
        rw [edist_dist, Real.dist_eq]; rfl
    _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal habs
    _ = hypernetworkEDistortion H H' S T := ENNReal.ofReal_toReal hfin

/-- The node-affinity graphification $\mathsf{A_n}$ preserves weak isomorphism on finite
hypernetworks with nonempty edge sets. -/
theorem nodeAffinityGraph_weakIso {H H' : Hypernetwork.{u}}
    [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge]
    [Nonempty H.edge] [Nonempty H'.edge] (h : H.WeakIso H') :
    (nodeAffinityGraph H).WeakIso (nodeAffinityGraph H') := by
  rw [Hypernetwork.weakIso_iff_exists_correspondence_eq_of_finite] at h
  obtain ⟨S, T, hS, hT, hEq⟩ := h
  have hdist0 : hypernetworkEDistortion H H' S T = 0 := by
    rw [← nonpos_iff_eq_zero, hypernetworkEDistortion_le_iff]
    rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy; simp [hEq _ hx _ hy]
  rw [← networkEDist_eq_zero_iff_weakIso, ← nonpos_iff_eq_zero]
  exact (networkEDist_le_half_networkEDistortion hS).trans
    ((ENNReal.div_le_div_right (networkEDistortion_nodeAffinityGraph_le hS hT) 2).trans
      (by simp [hdist0]))

/-- The edge-affinity graphification $\mathsf{A_e}$ preserves weak isomorphism on finite
hypernetworks with nonempty node sets. -/
theorem edgeAffinityGraph_weakIso {H H' : Hypernetwork.{u}}
    [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge]
    [Nonempty H.node] [Nonempty H'.node] (h : H.WeakIso H') :
    (edgeAffinityGraph H).WeakIso (edgeAffinityGraph H') := by
  let _ := H.instFiniteTransposeNode; let _ := H'.instFiniteTransposeNode
  exact nodeAffinityGraph_weakIso h.transpose

/-- Extended $1$-Lipschitz stability of $\mathsf{A_n}$:
$d_{\mathcal{N}}(\mathsf{A_n}(H), \mathsf{A_n}(H')) \le d_{\mathcal{H}}(H, H')$. -/
theorem networkEDist_nodeAffinityGraph_le (H H' : Hypernetwork.{u})
    [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge]
    [Nonempty H.edge] [Nonempty H'.edge] :
    networkEDist (nodeAffinityGraph H) (nodeAffinityGraph H') ≤ hypernetworkEDist H H' := by
  rw [networkEDist_def, hypernetworkEDist_def]; gcongr
  exact le_iInf₂ fun S hS ↦ le_iInf₂ fun _ hT ↦
    iInf₂_le_of_le S hS (networkEDistortion_nodeAffinityGraph_le hS hT)

/-- Real $1$-Lipschitz stability of $\mathsf{A_n}$ for finite nonempty hypernetworks:
$d_{\mathcal{N}}(\mathsf{A_n}(H), \mathsf{A_n}(H')) \le d_{\mathcal{H}}(H, H')$. -/
theorem networkDist_nodeAffinityGraph_le (H H' : Hypernetwork.{u})
    [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge]
    [Nonempty H.node] [Nonempty H.edge] [Nonempty H'.node] [Nonempty H'.edge] :
    networkDist (nodeAffinityGraph H) (nodeAffinityGraph H') ≤ hypernetworkDist H H' :=
  ENNReal.toReal_mono (hypernetworkEDist_ne_top_of_finite_nonempty H H')
    (networkEDist_nodeAffinityGraph_le H H')

/-- Extended $1$-Lipschitz stability of $\mathsf{A_e}$:
$d_{\mathcal{N}}(\mathsf{A_e}(H), \mathsf{A_e}(H')) \le d_{\mathcal{H}}(H, H')$. -/
theorem networkEDist_edgeAffinityGraph_le (H H' : Hypernetwork.{u})
    [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge]
    [Nonempty H.node] [Nonempty H'.node] :
    networkEDist (edgeAffinityGraph H) (edgeAffinityGraph H') ≤ hypernetworkEDist H H' := by
  let _ := H.instFiniteTransposeNode; let _ := H'.instFiniteTransposeNode
  rw [edgeAffinityGraph_eq_nodeAffinityGraph_transpose,
    edgeAffinityGraph_eq_nodeAffinityGraph_transpose, ← hypernetworkEDist_transpose H H']
  exact networkEDist_nodeAffinityGraph_le H.transpose H'.transpose

/-- Real $1$-Lipschitz stability of $\mathsf{A_e}$ for finite nonempty hypernetworks:
$d_{\mathcal{N}}(\mathsf{A_e}(H), \mathsf{A_e}(H')) \le d_{\mathcal{H}}(H, H')$. -/
theorem networkDist_edgeAffinityGraph_le (H H' : Hypernetwork.{u})
    [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge]
    [Nonempty H.node] [Nonempty H.edge] [Nonempty H'.node] [Nonempty H'.edge] :
    networkDist (edgeAffinityGraph H) (edgeAffinityGraph H') ≤ hypernetworkDist H H' :=
  ENNReal.toReal_mono (hypernetworkEDist_ne_top_of_finite_nonempty H H')
    (networkEDist_edgeAffinityGraph_le H H')

private lemma networkEDistortion_cliqueGraph_le {H H' : Hypernetwork.{u}}
    [Finite H.edge] [Finite H'.edge]
    {S : Set (H.node × H'.node)} {T : Set (H.edge × H'.edge)} (hT : Metric.IsCorrespondence T) :
    networkEDistortion (cliqueGraph H) (cliqueGraph H') S ≤ hypernetworkEDistortion H H' S T := by
  have hpt : ∀ (x₁ : H.node) (x₁' : H'.node) (x₂ : H.node) (x₂' : H'.node),
      (x₁, x₁') ∈ S → (x₂, x₂') ∈ S →
      edist ((cliqueGraph H).kernel x₁ x₂) ((cliqueGraph H').kernel x₁' x₂') ≤
        hypernetworkEDistortion H H' S T := by
    intro x₁ x₁' x₂ x₂' hx₁ hx₂
    by_cases hE : Nonempty H.edge
    · have hE' : Nonempty H'.edge := hT.nonempty_iff.mp hE
      let d : ℝ≥0∞ := hypernetworkEDistortion H H' S T
      by_cases htop : d = ⊤
      · exact le_top.trans_eq htop.symm
      · have hreal : ∀ (x : H.node) (x' : H'.node) (y : H.edge) (y' : H'.edge),
            (x, x') ∈ S → (y, y') ∈ T → |H.kernel x y - H'.kernel x' y'| ≤ d.toReal := by
          intro x x' y y' hx hy
          have hed : ENNReal.ofReal |H.kernel x y - H'.kernel x' y'| ≤ d := by
            simpa only [edist_dist, Real.dist_eq] using
              edist_kernel_le_hypernetworkEDistortion hx hy
          simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono htop hed
        have h1 : (cliqueGraph H).kernel x₁ x₂ ≤ (cliqueGraph H').kernel x₁' x₂' + d.toReal := by
          rw [cliqueGraph_kernel_le_iff]; intro y; obtain ⟨y', hy'⟩ := hT.1 y
          have hm := (abs_abs_sub_abs_le_abs_sub _ _).trans
            (abs_sub_le_of_min_sub_min (hreal _ _ _ _ hx₁ hy') (hreal _ _ _ _ hx₂ hy'))
          exact (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hm).1).trans
            (add_le_add_left (abs_min_le_cliqueGraph_kernel H' x₁' x₂' y') _)
        have h2 : (cliqueGraph H').kernel x₁' x₂' ≤ (cliqueGraph H).kernel x₁ x₂ + d.toReal := by
          rw [cliqueGraph_kernel_le_iff]; intro y'; obtain ⟨y, hy⟩ := hT.2 y'
          have hm := (abs_abs_sub_abs_le_abs_sub _ _).trans
            (abs_sub_le_of_min_sub_min (hreal _ _ _ _ hx₁ hy) (hreal _ _ _ _ hx₂ hy))
          exact (sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hm).2).trans
            (add_le_add_left (abs_min_le_cliqueGraph_kernel H x₁ x₂ y) _)
        have habs : |(cliqueGraph H).kernel x₁ x₂ - (cliqueGraph H').kernel x₁' x₂'| ≤ d.toReal :=
          abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr h1, sub_le_iff_le_add'.mpr h2⟩
        calc
          edist ((cliqueGraph H).kernel x₁ x₂) ((cliqueGraph H').kernel x₁' x₂')
            = ENNReal.ofReal |(cliqueGraph H).kernel x₁ x₂ - (cliqueGraph H').kernel x₁' x₂'| := by
              rw [edist_dist, Real.dist_eq]
          _ ≤ ENNReal.ofReal d.toReal := ENNReal.ofReal_le_ofReal habs
          _ = d := ENNReal.ofReal_toReal htop
    · have hE' : ¬ Nonempty H'.edge := mt hT.nonempty_iff.mpr hE
      have he1 : IsEmpty H.edge := not_nonempty_iff.mp hE
      have he2 : IsEmpty H'.edge := not_nonempty_iff.mp hE'
      simp [cliqueGraph_kernel_eq_sSup, Set.range_eq_empty]
  exact (networkEDistortion_le_iff (N := cliqueGraph H)
    (N' := cliqueGraph H') (R := S)).mpr fun ⟨x₁, x₁'⟩ hx₁ ⟨x₂, x₂'⟩ hx₂ ↦
      hpt x₁ x₁' x₂ x₂' hx₁ hx₂

/-- Extended $1$-Lipschitz stability of the clique expansion map $\mathsf{Q}$:
$d_{\mathcal{N}}(\mathsf{Q}(H), \mathsf{Q}(H')) \le d_{\mathcal{H}}(H, H')$. -/
theorem networkEDist_cliqueGraph_le (H H' : Hypernetwork.{u}) [Finite H.edge] [Finite H'.edge] :
    networkEDist (cliqueGraph H) (cliqueGraph H') ≤ hypernetworkEDist H H' := by
  rw [networkEDist_def, hypernetworkEDist_def]; gcongr
  exact le_iInf₂ fun S hS ↦ le_iInf₂ fun _ hT ↦
    iInf₂_le_of_le S hS (networkEDistortion_cliqueGraph_le hT)

/-- Real $1$-Lipschitz stability of the clique expansion map $\mathsf{Q}$ for finite nonempty
hypernetworks: $d_{\mathcal{N}}(\mathsf{Q}(H), \mathsf{Q}(H')) \le d_{\mathcal{H}}(H, H')$. -/
theorem networkDist_cliqueGraph_le (H H' : Hypernetwork.{u})
    [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge]
    [Nonempty H.node] [Nonempty H.edge] [Nonempty H'.node] [Nonempty H'.edge] :
    networkDist (cliqueGraph H) (cliqueGraph H') ≤ hypernetworkDist H H' :=
  ENNReal.toReal_mono (hypernetworkEDist_ne_top_of_finite_nonempty H H')
    (networkEDist_cliqueGraph_le H H')

/-- Extended $1$-Lipschitz stability of the line graph map $\mathsf{L}$:
$d_{\mathcal{N}}(\mathsf{L}(H), \mathsf{L}(H')) \le d_{\mathcal{H}}(H, H')$. -/
theorem networkEDist_lineGraph_le (H H' : Hypernetwork.{u}) [Finite H.node] [Finite H'.node] :
    networkEDist (lineGraph H) (lineGraph H') ≤ hypernetworkEDist H H' := by
  rw [lineGraph_eq_cliqueGraph_transpose, lineGraph_eq_cliqueGraph_transpose,
    ← hypernetworkEDist_transpose H H']
  exact networkEDist_cliqueGraph_le H.transpose H'.transpose

/-- Real $1$-Lipschitz stability of the line graph map $\mathsf{L}$ for finite nonempty
hypernetworks: $d_{\mathcal{N}}(\mathsf{L}(H), \mathsf{L}(H')) \le d_{\mathcal{H}}(H, H')$. -/
theorem networkDist_lineGraph_le (H H' : Hypernetwork.{u})
    [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge]
    [Nonempty H.node] [Nonempty H.edge] [Nonempty H'.node] [Nonempty H'.edge] :
    networkDist (lineGraph H) (lineGraph H') ≤ hypernetworkDist H H' :=
  ENNReal.toReal_mono (hypernetworkEDist_ne_top_of_finite_nonempty H H')
    (networkEDist_lineGraph_le H H')

/-- First $3 \times 2$ counterexample hypernetwork with incidence matrix
$[[1, 0], [1, 1], [0, 1]]$ refuting the intermediate inequality $d_{\mathcal{N}}(\mathsf{Q}(H),
\mathsf{Q}(H')) \le d_{\mathcal{N}}(\mathsf{A_n}(H), \mathsf{A_n}(H'))$. -/
abbrev cliqueVsAffinityLeft : Hypernetwork.{0} where
  node := Fin 3; edge := Fin 2
  kernel i j := if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 0) then 0 else 1

/-- Second $3 \times 2$ counterexample hypernetwork with all-$1$ incidence matrix refuting the
intermediate inequality $d_{\mathcal{N}}(\mathsf{Q}(H), \mathsf{Q}(H')) \le
d_{\mathcal{N}}(\mathsf{A_n}(H), \mathsf{A_n}(H'))$. -/
abbrev cliqueVsAffinityRight : Hypernetwork.{0} where
  node := Fin 3; edge := Fin 2; kernel _ _ := 1

private lemma half_le_networkEDist_of_exists_edist_ge_one {N N' : Network.{u}}
    (h : ∃ x₁ x₂ : N.node, ∀ x₁' x₂' : N'.node,
      (1 : ℝ≥0∞) ≤ edist (N.kernel x₁ x₂) (N'.kernel x₁' x₂')) :
    (1 / 2 : ℝ≥0∞) ≤ networkEDist N N' := by
  rw [networkEDist_def]; gcongr
  obtain ⟨x₁, x₂, hx⟩ := h
  refine le_iInf₂ fun R hR ↦ ?_
  obtain ⟨x₁', hx₁'⟩ := hR.1 x₁
  obtain ⟨x₂', hx₂'⟩ := hR.1 x₂
  exact (hx x₁' x₂').trans (edist_kernel_le_networkEDistortion hx₁' hx₂')

/-- Counterexample showing that $d_{\mathcal{N}}(\mathsf{Q}(H), \mathsf{Q}(H')) \le
d_{\mathcal{N}}(\mathsf{A_n}(H), \mathsf{A_n}(H'))$ does not hold in general: for
`cliqueVsAffinityLeft` and `cliqueVsAffinityRight`, the node-affinity distance is $0$ whereas the
clique-expansion distance is $1/2$. -/
theorem not_cliqueGraph_dist_le_nodeAffinityGraph_dist :
    ¬ networkDist (cliqueGraph cliqueVsAffinityLeft) (cliqueGraph cliqueVsAffinityRight) ≤
      networkDist (nodeAffinityGraph cliqueVsAffinityLeft)
        (nodeAffinityGraph cliqueVsAffinityRight) := by
  have hL_aff : ∀ x₁ x₂ : Fin 3, nodeAffinity cliqueVsAffinityLeft x₁ x₂ = 1 := by
    have hbd : ∀ x y, |cliqueVsAffinityLeft.kernel x y| ≤ 1 := fun x y ↦ by
      fin_cases x <;> fin_cases y <;> norm_num [cliqueVsAffinityLeft]
    intro x₁ x₂; refine le_antisymm ?_ ?_
    · refine csSup_le ⟨(NodeChain.step 0).energy cliqueVsAffinityLeft.kernel, ⟨.step 0, rfl⟩⟩ ?_
      rintro _ ⟨c, rfl⟩; exact NodeChain.energy_le_upper hbd c
    · have hchain : ∃ c : NodeChain (Fin 3) (Fin 2) x₁ x₂,
          c.energy cliqueVsAffinityLeft.kernel = 1 := by
        fin_cases x₁ <;> fin_cases x₂
        · exact ⟨.step 0, by norm_num [NodeChain.energy]⟩
        · exact ⟨.step 0, by norm_num [NodeChain.energy]⟩
        · exact ⟨.cons (x₁ := 1) 0 (.step 1), by norm_num [NodeChain.energy]⟩
        · exact ⟨.step 0, by norm_num [NodeChain.energy]⟩
        · exact ⟨.step 0, by norm_num [NodeChain.energy]⟩
        · exact ⟨.step 1, by norm_num [NodeChain.energy]⟩
        · exact ⟨.cons (x₁ := 1) 1 (.step 0), by norm_num [NodeChain.energy]⟩
        · exact ⟨.step 1, by norm_num [NodeChain.energy]⟩
        · exact ⟨.step 1, by norm_num [NodeChain.energy]⟩
      obtain ⟨c, hc⟩ := hchain
      exact hc ▸ energy_le_nodeAffinity cliqueVsAffinityLeft (Hypernetwork.IsBounded.of_finite _) c
  have hR_aff : ∀ x₁ x₂ : Fin 3, nodeAffinity cliqueVsAffinityRight x₁ x₂ = 1 := by
    have hbd : ∀ x y, |cliqueVsAffinityRight.kernel x y| ≤ 1 := fun _ _ ↦ by norm_num
    intro x₁ x₂; refine le_antisymm ?_ ?_
    · refine csSup_le ⟨(NodeChain.step 0).energy cliqueVsAffinityRight.kernel, ⟨.step 0, rfl⟩⟩ ?_
      rintro _ ⟨c, rfl⟩; exact NodeChain.energy_le_upper hbd c
    · have hc : (NodeChain.step (0 : Fin 2) : NodeChain (Fin 3) (Fin 2) x₁ x₂).energy
          cliqueVsAffinityRight.kernel = 1 := by norm_num [NodeChain.energy]
      exact hc ▸ energy_le_nodeAffinity cliqueVsAffinityRight
        (Hypernetwork.IsBounded.of_finite _) (.step 0)
  have hAff_eq : nodeAffinityGraph cliqueVsAffinityLeft =
      nodeAffinityGraph cliqueVsAffinityRight :=
    Network.ext rfl (heq_of_eq (funext fun a ↦ funext fun b ↦ (hL_aff a b).trans (hR_aff a b).symm))
  have hAff_dist : networkDist (nodeAffinityGraph cliqueVsAffinityLeft)
      (nodeAffinityGraph cliqueVsAffinityRight) = 0 := by rw [hAff_eq, networkDist_self]
  have hQ_L : (cliqueGraph cliqueVsAffinityLeft).kernel (0 : Fin 3) (2 : Fin 3) = 0 := by
    rw [cliqueGraph_kernel_eq_sSup]
    have hr : (Set.range fun y : Fin 2 ↦
        |min (cliqueVsAffinityLeft.kernel 0 y) (cliqueVsAffinityLeft.kernel 2 y)|) = {0} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨y, hy⟩ ↦ by fin_cases y <;> norm_num at hy <;> exact hy.symm,
        fun hr ↦ ⟨0, by norm_num [hr]⟩⟩
    exact hr ▸ csSup_singleton 0
  have hQ_R : ∀ x₁ x₂ : Fin 3, (cliqueGraph cliqueVsAffinityRight).kernel x₁ x₂ = 1 := by
    intro x₁ x₂; rw [cliqueGraph_kernel_eq_sSup]
    have hr : (Set.range fun y : Fin 2 ↦
        |min (cliqueVsAffinityRight.kernel x₁ y) (cliqueVsAffinityRight.kernel x₂ y)|) = {1} := by
      ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hy⟩ ↦ by norm_num at hy; exact hy.symm, fun hr ↦ ⟨0, by norm_num [hr]⟩⟩
    exact hr ▸ csSup_singleton 1
  have hQ_ed : (1 / 2 : ℝ≥0∞) ≤
      networkEDist (cliqueGraph cliqueVsAffinityLeft) (cliqueGraph cliqueVsAffinityRight) := by
    refine half_le_networkEDist_of_exists_edist_ge_one ⟨(0 : Fin 3), (2 : Fin 3), fun x₁' x₂' ↦ ?_⟩
    rw [hQ_L, hQ_R x₁' x₂', edist_dist, Real.dist_eq]; norm_num
  have hQ_fin : networkEDist (cliqueGraph cliqueVsAffinityLeft)
      (cliqueGraph cliqueVsAffinityRight) ≠ ⊤ :=
    ((networkEDist_cliqueGraph_le cliqueVsAffinityLeft cliqueVsAffinityRight).trans_lt
      (lt_top_iff_ne_top.mpr (hypernetworkEDist_ne_top_of_finite_nonempty _ _))).ne
  have hQ_pos : (1 / 2 : ℝ) ≤
      networkDist (cliqueGraph cliqueVsAffinityLeft) (cliqueGraph cliqueVsAffinityRight) := by
    have h12 : ((1 / 2 : ℝ≥0∞)).toReal ≤
        (networkEDist (cliqueGraph cliqueVsAffinityLeft)
          (cliqueGraph cliqueVsAffinityRight)).toReal :=
      ENNReal.toReal_mono hQ_fin hQ_ed
    simpa [networkDist_def, ENNReal.toReal_div] using h12
  rw [hAff_dist]; linarith

/-- Ultrametric-type inequality for node affinity:
$\omega_{\mathsf{A_n}}(x, x'') \ge
\min(\omega_{\mathsf{A_n}}(x, x'), \omega_{\mathsf{A_n}}(x', x''))$. -/
theorem nodeAffinity_ge_min (H : Hypernetwork.{u}) [Finite H.node] [Finite H.edge]
    [Nonempty H.edge] (x x' x'' : H.node) :
    min (nodeAffinity H x x') (nodeAffinity H x' x'') ≤ nodeAffinity H x x'' := by
  obtain ⟨c₁, hc₁⟩ := exists_nodeChain_energy_eq_nodeAffinity H x x'
  obtain ⟨c₂, hc₂⟩ := exists_nodeChain_energy_eq_nodeAffinity H x' x''
  have h := energy_le_nodeAffinity H (Hypernetwork.IsBounded.of_finite H) (c₁.append c₂)
  rwa [NodeChain.energy_append, hc₁, hc₂] at h

/-- Strong triangle inequality for negated node affinity:
$-\omega_{\mathsf{A_n}}(x, x'') \le
\max(-\omega_{\mathsf{A_n}}(x, x'), -\omega_{\mathsf{A_n}}(x', x''))$. -/
theorem neg_nodeAffinity_le_max (H : Hypernetwork.{u}) [Finite H.node] [Finite H.edge]
    [Nonempty H.edge] (x x' x'' : H.node) :
    -nodeAffinity H x x'' ≤ max (-nodeAffinity H x x') (-nodeAffinity H x' x'') := by
  rw [max_neg_neg, neg_le_neg_iff]
  exact nodeAffinity_ge_min H x x' x''

/-- Ultrametric-type inequality for edge affinity:
$\omega_{\mathsf{A_e}}(y, y'') \ge
\min(\omega_{\mathsf{A_e}}(y, y'), \omega_{\mathsf{A_e}}(y', y''))$. -/
theorem edgeAffinity_ge_min (H : Hypernetwork.{u}) [Finite H.node] [Finite H.edge]
    [Nonempty H.node] (y y' y'' : H.edge) :
    min (edgeAffinity H y y') (edgeAffinity H y' y'') ≤ edgeAffinity H y y'' := by
  let _ := H.instFiniteTransposeNode
  exact nodeAffinity_ge_min H.transpose y y' y''

/-- Strong triangle inequality for negated edge affinity:
$-\omega_{\mathsf{A_e}}(y, y'') \le
\max(-\omega_{\mathsf{A_e}}(y, y'), -\omega_{\mathsf{A_e}}(y', y''))$. -/
theorem neg_edgeAffinity_le_max (H : Hypernetwork.{u}) [Finite H.node] [Finite H.edge]
    [Nonempty H.node] (y y' y'' : H.edge) :
    -edgeAffinity H y y'' ≤ max (-edgeAffinity H y y') (-edgeAffinity H y' y'') := by
  let _ := H.instFiniteTransposeNode
  exact neg_nodeAffinity_le_max H.transpose y y' y''

end AffinityNetworks

end Papers.arxiv_2412_02020
