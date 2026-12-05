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

public import Mathlib.Combinatorics.Hypergraph.Basic
public import PaperLib.Combinatorics.IncidenceWeightedHypergraph.Laplacian
public import PaperLib.Topology.MetricSpace.Correspondence

/-!
# Hypernetworks and Hypernetwork Gromov–Hausdorff Distances

Formalizes Section 2 of Needham and Semrad, *Stability of Hypergraph Invariants and
Transformations* (`arXiv:2412.02020v1`): networks, hypergraphs, weighted hypergraphs,
hypernetworks, strong and weak isomorphisms, network and hypernetwork Gromov–Hausdorff distances
$d_{\mathcal{N}}$ and $d_{\mathcal{H}}$, the metric theorem on weak isomorphism classes, and the
mapping formulation $d^{\mathrm{map}}_{\mathcal{H}}$.

## Main declarations

- **Networks**: `Network`, `Network.IsBounded`, `networkEDistortion`, `networkDistortion`,
  `networkEDist`, `networkDist`, `Network.WeakIso`, `networkEDist_self`, `networkEDist_comm`,
  `networkEDist_triangle`, `networkEDist_eq_zero_iff_weakIso`, `NetworkQuot`.
- **Hypergraphs & hypernetworks**: `Hypernetwork`, `Hypernetwork.IsBounded`,
  `Hypernetwork.ofNetwork`, `Hypernetwork.ofMatrix`, `Hypernetwork.transpose`,
  `Hypernetwork.ofHypergraph`, `Hypernetwork.ofIncidenceWeightedHypergraph`,
  `WeightedHypergraph`, `WeightedHypergraph.ofWeight`, `WeightedHypergraph.toHypernetwork`.
- **Isomorphisms**: `Hypernetwork.StrongIso`, `Hypernetwork.WeakIso`,
  `Hypernetwork.StrongIso.weakIso`, `Hypernetwork.weakIso_iff_exists_correspondence_eq_of_finite`,
  `Hypernetwork.weakIso_iff_finite`.
- **Hypernetwork GH & metric theorem**: `hypernetworkEDistortion`, `hypernetworkDistortion`,
  `hypernetworkEDist`, `hypernetworkDist`, `hypernetworkEDist_self`, `hypernetworkEDist_comm`,
  `hypernetworkEDist_triangle`, `hypernetworkEDist_eq_zero_iff_weakIso`, `HypernetworkQuot`,
  `BoundedNonemptyHypernetwork`, `BoundedNonemptyHypernetworkQuot`, `exampleDistanceZeroLeft`,
  `exampleDistanceZeroRight`, `hypernetworkEDist_ofNetwork_le_networkEDist`,
  `lowerBoundNetworkLeft`, `lowerBoundNetworkRight`.
- **Mapping formulation**: `networkMapEDis`, `networkMapECodis`, `networkMapEDist`,
  `networkMapDist`, `networkMapEDist_eq_networkEDist`, `hypernetworkMapEDis`,
  `hypernetworkMapECodisLeft`, `hypernetworkMapECodisRight`, `hypernetworkMapEDist`,
  `hypernetworkMapDist`, `hypernetworkMapEDist_eq_hypernetworkEDist`,
  `hypernetworkMapDist_eq_hypernetworkDist`.

## Source correspondence

Section 2 (`\label{sec:hypernetworks}`) of `main_body.tex`
(`arXiv:2412.02020v1`):
- `\label{def:network_GH}`: `Network`, `networkEDistortion`, `networkDistortion`, `networkEDist`,
  `networkDist`.
- `\label{def:network_weakiso}`: `Network.WeakIso`, `networkEDist_self`, `networkEDist_comm`,
  `networkEDist_triangle`, `networkEDist_eq_zero_iff_weakIso`, `NetworkQuot`.
- `\label{def:hypergraph}`: `Hypernetwork.ofHypergraph`,
  `Hypernetwork.ofIncidenceWeightedHypergraph`, `WeightedHypergraph`,
  `WeightedHypergraph.toHypernetwork`.
- `\label{def:hypernetwork}`, `\label{ex:hypernetworks}`: `Hypernetwork`, `Hypernetwork.ofNetwork`,
  `Hypernetwork.ofMatrix`, `Hypernetwork.ofHypergraph`, `Hypernetwork.transpose`.
- `\label{def:weak-iso-1}`, `\label{rmk:strong_and_weak}`: `Hypernetwork.WeakIso`,
  `Hypernetwork.StrongIso`, `Hypernetwork.StrongIso.weakIso`.
- `\label{finite_case_weak_iso}`: `Hypernetwork.weakIso_iff_exists_correspondence_eq_of_finite`,
  `Hypernetwork.weakIso_iff_finite`.
- `\label{def:hypernetwork_distance}`: `hypernetworkEDistortion`, `hypernetworkDistortion`,
  `hypernetworkEDist`, `hypernetworkDist`.
- `\label{thm:metric}`: `hypernetworkEDist_self`, `hypernetworkEDist_comm`,
  `hypernetworkEDist_triangle`, `hypernetworkEDist_eq_zero_iff_weakIso`, `HypernetworkQuot`,
  `instPseudoEMetricSpaceHypernetwork`, `instEMetricSpaceHypernetworkQuot`,
  `BoundedNonemptyHypernetwork`, `BoundedNonemptyHypernetworkQuot`,
  `instPseudoMetricSpaceBoundedNonemptyHypernetwork`,
  `instMetricSpaceBoundedNonemptyHypernetworkQuot`.
- `\label{ex:distance_zero}`: `exampleDistanceZeroLeft`, `exampleDistanceZeroRight`,
  `hypernetworkEDist_exampleDistanceZero`, `weakIso_exampleDistanceZero`,
  `not_strongIso_exampleDistanceZero`.
- `\label{ex:hypernetwork_lower_bounds_network}`: `hypernetworkEDist_ofNetwork_le_networkEDist`,
  `hypernetworkDist_ofNetwork_le_networkDist`, `lowerBoundNetworkLeft`, `lowerBoundNetworkRight`,
  `networkDist_lowerBoundNetwork`, `hypernetworkDist_lowerBoundNetwork`.
- `\label{eqn:GH_map}`, `\label{eqn:codist}`, `\label{prop:GH}`: `networkMapEDist`,
  `networkMapEDist_eq_networkEDist`, `hypernetworkMapEDis`, `hypernetworkMapECodisLeft`,
  `hypernetworkMapECodisRight`, `hypernetworkMapEDist`, `hypernetworkMapDist`,
  `hypernetworkMapEDist_eq_hypernetworkEDist`, `hypernetworkMapDist_eq_hypernetworkDist`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2412_02020

universe u

private lemma edist_abs_sub_le_of_bounded {a b C₁ C₂ : ℝ} (ha : |a| ≤ C₁) (hb : |b| ≤ C₂) :
    edist a b ≤ ENNReal.ofReal (C₁ + C₂) := by
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal ((abs_sub a b).trans (add_le_add ha hb))

private lemma ennreal_eq_zero_of_forall_pos_le {x : ℝ≥0∞}
    (hx : ∀ ε : ℝ, 0 < ε → x ≤ ENNReal.ofReal ε) : x = 0 := by
  by_contra hx0
  have hm0 : min x 1 ≠ 0 := (lt_min (pos_iff_ne_zero.mpr hx0) one_pos).ne'
  have hmT : min x 1 ≠ ⊤ := (lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top).ne
  have hy0 : (0 : ℝ≥0∞) < min x 1 / 2 := ENNReal.div_pos hm0 ENNReal.ofNat_ne_top
  have hyT : min x 1 / 2 ≠ ⊤ := ENNReal.div_ne_top hmT two_ne_zero
  have hle : x ≤ min x 1 / 2 := (hx _ (ENNReal.toReal_pos hy0.ne' hyT)).trans_eq
    (ENNReal.ofReal_toReal hyT)
  exact not_lt_of_ge hle ((ENNReal.half_lt_self hm0 hmT).trans_le (min_le_left _ _))

private lemma ennreal_toReal_triangle_of_ne_top {a b c : ℝ≥0∞}
    (hle : a ≤ b + c) (hb : b ≠ ⊤) (hc : c ≠ ⊤) : a.toReal ≤ b.toReal + c.toReal :=
  (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb, hc⟩) hle).trans_eq (ENNReal.toReal_add hb hc)

private lemma exists_corr_of_nonempty_iff {α β : Type*} (hne : Nonempty α ↔ Nonempty β) :
    ∃ R : Set (α × β), Metric.IsCorrespondence R := by
  classical
  by_cases h₁ : Nonempty α
  · exact ⟨Set.univ, fun _ ↦ ⟨(hne.mp h₁).some, trivial⟩, fun _ ↦ ⟨h₁.some, trivial⟩⟩
  · rw [not_nonempty_iff] at h₁
    exact ⟨∅, Metric.isCorrespondence_empty_iff.mpr
      ⟨h₁, not_nonempty_iff.mp fun hn ↦ h₁.false (hne.mpr hn).some⟩⟩

private lemma isCorr_of_surj_range {W α β : Type*} {φ : W → α} {φ' : W → β}
    (hφ : Function.Surjective φ) (hφ' : Function.Surjective φ') :
    Metric.IsCorrespondence (Set.range fun w ↦ (φ w, φ' w)) :=
  ⟨fun x ↦ let ⟨w, hw⟩ := hφ x; ⟨φ' w, w, Prod.ext hw rfl⟩,
   fun y ↦ let ⟨w, hw⟩ := hφ' y; ⟨φ w, w, Prod.ext rfl hw⟩⟩

private lemma isCorr_proj_surj {α β : Type*} {R : Set (α × β)} (hR : Metric.IsCorrespondence R) :
    Function.Surjective (fun p : ↥R ↦ p.1.1) ∧ Function.Surjective (fun p : ↥R ↦ p.1.2) :=
  ⟨fun x ↦ let ⟨y, hy⟩ := hR.1 x; ⟨⟨(x, y), hy⟩, rfl⟩,
   fun y ↦ let ⟨x, hx⟩ := hR.2 y; ⟨⟨(x, y), hx⟩, rfl⟩⟩

private lemma iInf_pred_eq_subtype {α : Type*} (P : α → Prop) (f : α → ℝ≥0∞) (h : ∃ x, P x) :
    (⨅ (x) (_ : P x), f x) = ⨅ x : {x // P x}, f x.1 := by
  obtain ⟨x₀, hx₀⟩ := h
  let _ : Nonempty {x // P x} := ⟨⟨x₀, hx₀⟩⟩
  exact le_antisymm (le_iInf fun x ↦ iInf₂_le x.1 x.2)
    (le_iInf₂ fun x hx ↦ iInf_le (fun x : {x // P x} ↦ f x.1) ⟨x, hx⟩)

private lemma iInf_pred_add_le {α₁ α₂ α₃ : Type*} (P₁ : α₁ → Prop) (P₂ : α₂ → Prop)
    (P₃ : α₃ → Prop) (f₁ : α₁ → ℝ≥0∞) (f₂ : α₂ → ℝ≥0∞) (f₃ : α₃ → ℝ≥0∞)
    (comp : ∀ {a b}, P₁ a → P₂ b → ∃ c, P₃ c ∧ f₃ c ≤ f₁ a + f₂ b) :
    (⨅ (c) (_ : P₃ c), f₃ c) ≤ (⨅ (a) (_ : P₁ a), f₁ a) + (⨅ (b) (_ : P₂ b), f₂ b) := by
  by_cases h₁ : ∃ a, P₁ a
  · by_cases h₂ : ∃ b, P₂ b
    · obtain ⟨a₀, ha₀⟩ := h₁; obtain ⟨b₀, hb₀⟩ := h₂; obtain ⟨c₀, hc₀, _⟩ := comp ha₀ hb₀
      let _ : Nonempty {a // P₁ a} := ⟨⟨a₀, ha₀⟩⟩
      let _ : Nonempty {b // P₂ b} := ⟨⟨b₀, hb₀⟩⟩
      let _ : Nonempty {c // P₃ c} := ⟨⟨c₀, hc₀⟩⟩
      rw [iInf_pred_eq_subtype P₁ f₁ ⟨a₀, ha₀⟩, iInf_pred_eq_subtype P₂ f₂ ⟨b₀, hb₀⟩,
        iInf_pred_eq_subtype P₃ f₃ ⟨c₀, hc₀⟩, ENNReal.iInf_add]
      refine le_iInf fun a ↦ ?_; rw [ENNReal.add_iInf]
      exact le_iInf fun b ↦ let ⟨c, hc, hle⟩ := comp a.2 b.2
        (iInf_le (fun x : {x // P₃ x} ↦ f₃ x.1) ⟨c, hc⟩).trans hle
    · push Not at h₂
      rw [iInf_eq_top.mpr fun b ↦ iInf_eq_top.mpr fun hb ↦ (h₂ b hb).elim, add_top]; exact le_top
  · push Not at h₁
    rw [iInf_eq_top.mpr fun a ↦ iInf_eq_top.mpr fun ha ↦ (h₁ a ha).elim, top_add]; exact le_top

private lemma edist_congr_of_edist_zero {α : Type*} (d : α → α → ℝ≥0∞)
    (hcomm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {x₁ x₂ x₁' x₂' : α} (h₁ : d x₁ x₁' = 0) (h₂ : d x₂ x₂' = 0) : d x₁ x₂ = d x₁' x₂' := by
  refine le_antisymm ?_ ?_
  · exact (htri x₁ x₁' x₂).trans (by
      rw [h₁, zero_add]; exact (htri x₁' x₂' x₂).trans (by rw [hcomm x₂' x₂, h₂, add_zero]))
  · exact (htri x₁' x₁ x₂').trans (by
      rw [hcomm x₁' x₁, h₁, zero_add]; exact (htri x₁ x₂ x₂').trans (by rw [h₂, add_zero]))

section Networks

/-- A network $(X, \omega)$ with node type `node : Type u` and kernel `kernel : node → node → ℝ`. -/
@[ext]
structure Network : Type (u + 1) where
  /-- The set (type) of nodes of the network. -/
  node : Type u
  /-- The real-valued pairwise kernel on the nodes. -/
  kernel : node → node → ℝ

/-- A network $N = (X, \omega)$ is bounded if $|\omega(x, y)|$ has a uniform real bound. -/
def Network.IsBounded (N : Network.{u}) : Prop := ∃ C : ℝ, ∀ x y : N.node, |N.kernel x y| ≤ C

theorem Network.isBounded_def (N : Network.{u}) :
    N.IsBounded = ∃ C : ℝ, ∀ x y : N.node, |N.kernel x y| ≤ C := rfl

/-- Every network with a finite node type is bounded. -/
theorem Network.IsBounded.of_finite (N : Network.{u}) [Finite N.node] : N.IsBounded := by
  classical
  cases isEmpty_or_nonempty N.node
  · exact ⟨0, fun x ↦ isEmptyElim x⟩
  · obtain ⟨C, hC⟩ := (Set.finite_range fun p : N.node × N.node ↦ |N.kernel p.1 p.2|).bddAbove
    exact ⟨C, fun x y ↦ hC ⟨(x, y), rfl⟩⟩

/-- Extended network distortion $\mathrm{edis}_{\mathcal{N}}(R) \in [0, \infty]$. -/
noncomputable def networkEDistortion (N N' : Network.{u}) (R : Set (N.node × N'.node)) : ℝ≥0∞ :=
  ⨆ (p ∈ R) (q ∈ R), edist (N.kernel p.1 q.1) (N'.kernel p.2 q.2)

/-- Real network distortion $\mathrm{dis}_{\mathcal{N}}(R) \in \mathbb{R}_{\ge 0}$. -/
noncomputable def networkDistortion (N N' : Network.{u}) (R : Set (N.node × N'.node)) : ℝ :=
  (networkEDistortion N N' R).toReal

/-- Extended network Gromov–Hausdorff distance $d_{\mathcal{N}}(N, N') \in [0, \infty]$. -/
noncomputable def networkEDist (N N' : Network.{u}) : ℝ≥0∞ :=
  (⨅ (R : Set (N.node × N'.node)) (_ : Metric.IsCorrespondence R),
    networkEDistortion N N' R) / 2

/-- Real network Gromov–Hausdorff distance $d_{\mathcal{N}}(N, N') \in \mathbb{R}_{\ge 0}$. -/
noncomputable def networkDist (N N' : Network.{u}) : ℝ := (networkEDist N N').toReal

/-- Two networks $N, N'$ are weakly isomorphic ($N \cong^w N'$) if for all $\varepsilon > 0$ there
exist $Z : \mathrm{Type}\ u$ and surjections $\varphi : Z \to X$, $\varphi' : Z \to X'$ with
$|\omega(\varphi(z), \varphi(z')) - \omega'(\varphi'(z), \varphi'(z'))| < \varepsilon$. -/
def Network.WeakIso (N N' : Network.{u}) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (Z : Type u) (φ : Z → N.node) (φ' : Z → N'.node),
    Function.Surjective φ ∧ Function.Surjective φ' ∧
      ∀ z z' : Z, |N.kernel (φ z) (φ z') - N'.kernel (φ' z) (φ' z')| < ε

theorem networkEDistortion_def (N N' : Network.{u}) (R : Set (N.node × N'.node)) :
    networkEDistortion N N' R =
      ⨆ (p ∈ R) (q ∈ R), edist (N.kernel p.1 q.1) (N'.kernel p.2 q.2) := rfl

theorem networkDistortion_def (N N' : Network.{u}) (R : Set (N.node × N'.node)) :
    networkDistortion N N' R = (networkEDistortion N N' R).toReal := rfl

theorem networkEDist_def (N N' : Network.{u}) :
    networkEDist N N' = (⨅ (R : Set (N.node × N'.node)) (_ : Metric.IsCorrespondence R),
      networkEDistortion N N' R) / 2 := rfl

theorem networkDist_def (N N' : Network.{u}) : networkDist N N' = (networkEDist N N').toReal := rfl

theorem Network.weakIso_def (N N' : Network.{u}) :
    N.WeakIso N' = (∀ ε : ℝ, 0 < ε → ∃ (Z : Type u) (φ : Z → N.node) (φ' : Z → N'.node),
      Function.Surjective φ ∧ Function.Surjective φ' ∧
        ∀ z z' : Z, |N.kernel (φ z) (φ z') - N'.kernel (φ' z) (φ' z')| < ε) := rfl

@[simp] theorem networkEDistortion_empty (N N' : Network.{u}) :
    networkEDistortion N N' (∅ : Set (N.node × N'.node)) = 0 := by simp [networkEDistortion_def]

theorem edist_kernel_le_networkEDistortion {N N' : Network.{u}}
    {R : Set (N.node × N'.node)} {p q : N.node × N'.node} (hp : p ∈ R) (hq : q ∈ R) :
    edist (N.kernel p.1 q.1) (N'.kernel p.2 q.2) ≤ networkEDistortion N N' R :=
  le_iSup₂_of_le p hp (le_iSup₂_of_le q hq le_rfl)

theorem networkEDistortion_le_iff {N N' : Network.{u}} {R : Set (N.node × N'.node)} {c : ℝ≥0∞} :
    networkEDistortion N N' R ≤ c ↔
      ∀ p ∈ R, ∀ q ∈ R, edist (N.kernel p.1 q.1) (N'.kernel p.2 q.2) ≤ c := by
  simp only [networkEDistortion_def, iSup_le_iff]

/-- Network distortion is always nonnegative. -/
theorem networkDistortion_nonneg (N N' : Network.{u}) (R : Set (N.node × N'.node)) :
    0 ≤ networkDistortion N N' R := ENNReal.toReal_nonneg

@[simp] theorem networkEDistortion_diagonal (N : Network.{u}) :
    networkEDistortion N N (Set.diagonal N.node) = 0 := by
  rw [← nonpos_iff_eq_zero, networkEDistortion_le_iff]
  rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy; obtain rfl : x = x' := hx; obtain rfl : y = y' := hy; simp

private lemma networkEDistortion_inv_le {N N' : Network.{u}} (R : Set (N.node × N'.node)) :
    networkEDistortion N' N (SetRel.inv R) ≤ networkEDistortion N N' R := by
  rw [networkEDistortion_le_iff]
  rintro ⟨y, x⟩ hp ⟨y', x'⟩ hq
  rw [edist_comm]; exact edist_kernel_le_networkEDistortion (p := (x, y)) (q := (x', y')) hp hq

@[simp] theorem networkEDistortion_inv (N N' : Network.{u}) (R : Set (N.node × N'.node)) :
    networkEDistortion N' N (SetRel.inv R) = networkEDistortion N N' R :=
  le_antisymm (networkEDistortion_inv_le R)
    (by simpa only [SetRel.inv_inv] using networkEDistortion_inv_le (SetRel.inv R))

/-- Subadditivity of extended network distortion under relational composition. -/
theorem networkEDistortion_comp_le {N₁ N₂ N₃ : Network.{u}}
    (R : Set (N₁.node × N₂.node)) (S : Set (N₂.node × N₃.node)) :
    networkEDistortion N₁ N₃ (SetRel.comp R S) ≤
      networkEDistortion N₁ N₂ R + networkEDistortion N₂ N₃ S := by
  rw [networkEDistortion_le_iff]
  rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩ ⟨x', z'⟩ ⟨y', hxy', hyz'⟩
  exact (edist_triangle (N₁.kernel x x') (N₂.kernel y y') (N₃.kernel z z')).trans
    (add_le_add (edist_kernel_le_networkEDistortion hxy hxy')
      (edist_kernel_le_networkEDistortion hyz hyz'))

/-- Any relation between bounded networks has finite extended distortion. -/
theorem networkEDistortion_ne_top_of_isBounded {N N' : Network.{u}}
    (hN : N.IsBounded) (hN' : N'.IsBounded) (R : Set (N.node × N'.node)) :
    networkEDistortion N N' R ≠ ⊤ := by
  obtain ⟨C₁, hC₁⟩ := hN; obtain ⟨C₂, hC₂⟩ := hN'
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (C₁ + C₂)) ENNReal.ofReal_ne_top ?_
  rw [networkEDistortion_le_iff]
  exact fun ⟨x, x'⟩ _ ⟨y, y'⟩ _ ↦ edist_abs_sub_le_of_bounded (hC₁ x y) (hC₂ x' y')

/-- Real network Gromov–Hausdorff distance is always nonnegative. -/
theorem networkDist_nonneg (N N' : Network.{u}) : 0 ≤ networkDist N N' := ENNReal.toReal_nonneg

/-- Lifting finite `networkDist` back to `ℝ≥0∞` recovers `networkEDist`. -/
theorem ofReal_networkDist {N N' : Network.{u}} (h : networkEDist N N' ≠ ⊤) :
    ENNReal.ofReal (networkDist N N') = networkEDist N N' := ENNReal.ofReal_toReal h

/-- For any correspondence $R$, `networkEDist N N' ≤ networkEDistortion N N' R / 2`. -/
theorem networkEDist_le_half_networkEDistortion {N N' : Network.{u}}
    {R : Set (N.node × N'.node)} (hR : Metric.IsCorrespondence R) :
    networkEDist N N' ≤ networkEDistortion N N' R / 2 := by
  rw [networkEDist_def]; gcongr; exact iInf₂_le R hR

/-- Real counterpart of `networkEDist_le_half_networkEDistortion` when finite. -/
theorem networkDist_le_half_networkDistortion {N N' : Network.{u}}
    {R : Set (N.node × N'.node)} (hR : Metric.IsCorrespondence R)
    (hfin : networkEDistortion N N' R ≠ ⊤) :
    networkDist N N' ≤ networkDistortion N N' R / 2 := by
  rw [networkDist_def, networkDistortion_def, ← ENNReal.toReal_ofNat (n := 2), ← ENNReal.toReal_div]
  exact ENNReal.toReal_mono (ENNReal.div_ne_top hfin two_ne_zero)
    (networkEDist_le_half_networkEDistortion hR)

/-- Bounded networks with compatible emptiness have finite extended network distance. -/
theorem networkEDist_ne_top_of_isBounded {N N' : Network.{u}}
    (hN : N.IsBounded) (hN' : N'.IsBounded) (hne : Nonempty N.node ↔ Nonempty N'.node) :
    networkEDist N N' ≠ ⊤ := by
  obtain ⟨R, hR⟩ := exists_corr_of_nonempty_iff hne
  exact ne_top_of_le_ne_top
    (ENNReal.div_ne_top (networkEDistortion_ne_top_of_isBounded hN hN' R) two_ne_zero)
    (networkEDist_le_half_networkEDistortion hR)

@[simp] theorem networkEDist_self (N : Network.{u}) : networkEDist N N = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact (networkEDist_le_half_networkEDistortion Metric.isCorrespondence_diagonal).trans (by simp)

@[simp] theorem networkDist_self (N : Network.{u}) : networkDist N N = 0 := by
  simp [networkDist_def]

private lemma networkEDist_comm_le (N N' : Network.{u}) :
    networkEDist N' N ≤ networkEDist N N' := by
  rw [networkEDist_def, networkEDist_def]; gcongr
  exact le_iInf₂ fun R hR ↦ iInf₂_le_of_le (SetRel.inv R) hR.inv (networkEDistortion_inv N N' R).le

/-- Symmetry of `networkEDist`. -/
theorem networkEDist_comm (N N' : Network.{u}) : networkEDist N N' = networkEDist N' N :=
  le_antisymm (networkEDist_comm_le N' N) (networkEDist_comm_le N N')

/-- Symmetry of `networkDist`. -/
theorem networkDist_comm (N N' : Network.{u}) : networkDist N N' = networkDist N' N := by
  rw [networkDist_def, networkEDist_comm, ← networkDist_def]

/-- Triangle inequality for `networkEDist` across arbitrary networks. -/
theorem networkEDist_triangle (N₁ N₂ N₃ : Network.{u}) :
    networkEDist N₁ N₃ ≤ networkEDist N₁ N₂ + networkEDist N₂ N₃ := by
  rw [networkEDist_def, networkEDist_def, networkEDist_def, ← ENNReal.add_div]; gcongr
  exact iInf_pred_add_le Metric.IsCorrespondence Metric.IsCorrespondence Metric.IsCorrespondence
    (networkEDistortion N₁ N₂) (networkEDistortion N₂ N₃) (networkEDistortion N₁ N₃)
    fun hR hS ↦ ⟨SetRel.comp _ _, hR.comp hS, networkEDistortion_comp_le _ _⟩

/-- Triangle inequality for real `networkDist` whenever the intermediate distances are finite. -/
theorem networkDist_triangle {N₁ N₂ N₃ : Network.{u}}
    (h₁₂ : networkEDist N₁ N₂ ≠ ⊤) (h₂₃ : networkEDist N₂ N₃ ≠ ⊤) :
    networkDist N₁ N₃ ≤ networkDist N₁ N₂ + networkDist N₂ N₃ :=
  ennreal_toReal_triangle_of_ne_top (networkEDist_triangle N₁ N₂ N₃) h₁₂ h₂₃

/-- Reflexivity of network weak isomorphism. -/
theorem Network.WeakIso.refl (N : Network.{u}) : N.WeakIso N :=
  fun _ hε ↦ ⟨N.node, id, id, Function.surjective_id, Function.surjective_id,
    fun _ _ ↦ by simpa only [id_eq, sub_self, abs_zero] using hε⟩

/-- Symmetry of network weak isomorphism. -/
theorem Network.WeakIso.symm {N N' : Network.{u}} (h : N.WeakIso N') : N'.WeakIso N := by
  intro ε hε; obtain ⟨Z, φ, φ', hφ, hφ', hbound⟩ := h ε hε
  exact ⟨Z, φ', φ, hφ', hφ, fun z z' ↦ by rw [abs_sub_comm]; exact hbound z z'⟩

/-- Two networks have extended Gromov–Hausdorff distance zero iff they are weakly isomorphic. -/
theorem networkEDist_eq_zero_iff_weakIso {N N' : Network.{u}} :
    networkEDist N N' = 0 ↔ N.WeakIso N' := by
  constructor
  · intro h ε hε
    rw [networkEDist_def, ENNReal.div_eq_zero_iff] at h
    rcases h with h | h
    · have hlt : (⨅ (R : Set (N.node × N'.node)) (_ : Metric.IsCorrespondence R),
          networkEDistortion N N' R) < ENNReal.ofReal ε := by
        simpa only [h] using ENNReal.ofReal_pos.mpr hε
      rw [iInf_lt_iff] at hlt; obtain ⟨R, hlt⟩ := hlt
      rw [iInf_lt_iff] at hlt; obtain ⟨hR, hdist⟩ := hlt
      obtain ⟨hφ, hφ'⟩ := isCorr_proj_surj hR
      refine ⟨↥R, fun z ↦ z.1.1, fun z ↦ z.1.2, hφ, hφ', fun z z' ↦ ?_⟩
      rw [← ENNReal.ofReal_lt_ofReal_iff hε, ← Real.dist_eq, ← edist_dist]
      exact (edist_kernel_le_networkEDistortion z.2 z'.2).trans_lt hdist
    · norm_num at h
  · intro h
    refine ennreal_eq_zero_of_forall_pos_le fun ε hε ↦ ?_
    obtain ⟨Z, φ, φ', hφ, hφ', hbound⟩ := h ε hε
    let R := Set.range fun z ↦ (φ z, φ' z)
    have hdist : networkEDistortion N N' R ≤ ENNReal.ofReal ε := by
      rw [networkEDistortion_le_iff]; rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff hε.le]; exact (hbound z z').le
    exact (networkEDist_le_half_networkEDistortion (isCorr_of_surj_range hφ hφ')).trans
      (ENNReal.half_le_self.trans hdist)

/-- Transitivity of network weak isomorphism. -/
theorem Network.WeakIso.trans {N₁ N₂ N₃ : Network.{u}}
    (h₁₂ : N₁.WeakIso N₂) (h₂₃ : N₂.WeakIso N₃) : N₁.WeakIso N₃ := by
  rw [← networkEDist_eq_zero_iff_weakIso] at h₁₂ h₂₃ ⊢
  exact nonpos_iff_eq_zero.mp ((networkEDist_triangle N₁ N₂ N₃).trans (by simp [h₁₂, h₂₃]))

/-- When `networkEDist N N' ≠ ⊤`, real network GH distance vanishes iff $N \cong^w N'$. -/
theorem networkDist_eq_zero_iff_weakIso {N N' : Network.{u}}
    (hfin : networkEDist N N' ≠ ⊤) : networkDist N N' = 0 ↔ N.WeakIso N' := by
  rw [networkDist_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
    networkEDist_eq_zero_iff_weakIso]

/-- Equivalence relation on networks given by weak isomorphism. -/
instance instSetoidNetwork : Setoid Network.{u} where
  r := Network.WeakIso; iseqv := ⟨Network.WeakIso.refl, Network.WeakIso.symm, Network.WeakIso.trans⟩

/-- Quotient of networks modulo weak isomorphism. -/
def NetworkQuot : Type (u + 1) := Quotient instSetoidNetwork.{u}

/-- Weakly isomorphic pairs of networks have equal `networkEDist`. -/
theorem Network.WeakIso.networkEDist_eq {N₁ N₂ N₁' N₂' : Network.{u}}
    (h₁ : N₁.WeakIso N₁') (h₂ : N₂.WeakIso N₂') : networkEDist N₁ N₂ = networkEDist N₁' N₂' :=
  edist_congr_of_edist_zero networkEDist networkEDist_comm networkEDist_triangle
    (networkEDist_eq_zero_iff_weakIso.mpr h₁) (networkEDist_eq_zero_iff_weakIso.mpr h₂)

/-- Extended metric space structure on the weak-isomorphism quotient `NetworkQuot`. -/
noncomputable instance instEMetricSpaceNetworkQuot : EMetricSpace NetworkQuot.{u} where
  edist := Quotient.lift₂ networkEDist fun _ _ _ _ h₁ h₂ ↦ h₁.networkEDist_eq h₂
  edist_self := Quotient.ind networkEDist_self; edist_comm := Quotient.ind₂ networkEDist_comm
  edist_triangle := Quotient.ind fun a ↦ Quotient.ind₂ fun b c ↦ networkEDist_triangle a b c
  eq_of_edist_eq_zero := by
    rintro ⟨a⟩ ⟨b⟩ h; exact Quotient.sound (networkEDist_eq_zero_iff_weakIso.mp h)

end Networks

section HypergraphsAndHypernetworks

/-- A hypernetwork $H = (X, Y, \omega)$ with node type `node`, edge type `edge`, and kernel
`kernel : node → edge → ℝ`. -/
@[ext]
structure Hypernetwork : Type (u + 1) where
  /-- The set (type) of nodes of the hypernetwork. -/
  node : Type u
  /-- The set (type) of hyperedges of the hypernetwork. -/
  edge : Type u
  /-- The real-valued node-hyperedge kernel. -/
  kernel : node → edge → ℝ

/-- A hypernetwork $H = (X, Y, \omega)$ is bounded if $|\omega(x, y)|$ has a uniform real bound. -/
def Hypernetwork.IsBounded (H : Hypernetwork.{u}) : Prop :=
  ∃ C : ℝ, ∀ x : H.node, ∀ y : H.edge, |H.kernel x y| ≤ C

theorem Hypernetwork.isBounded_def (H : Hypernetwork.{u}) :
    H.IsBounded = ∃ C : ℝ, ∀ x : H.node, ∀ y : H.edge, |H.kernel x y| ≤ C := rfl

/-- Every hypernetwork with finite node and edge types is bounded. -/
theorem Hypernetwork.IsBounded.of_finite (H : Hypernetwork.{u})
    [Finite H.node] [Finite H.edge] : H.IsBounded := by
  classical
  by_cases hne : Nonempty H.node ∧ Nonempty H.edge
  · obtain ⟨C, hC⟩ := (Set.finite_range fun p : H.node × H.edge ↦ |H.kernel p.1 p.2|).bddAbove
    exact ⟨C, fun x y ↦ hC ⟨(x, y), rfl⟩⟩
  · exact ⟨0, fun x y ↦ (hne ⟨⟨x⟩, ⟨y⟩⟩).elim⟩

/-- Canonical embedding of a network $(X, \omega)$ into a hypernetwork $(X, X, \omega)$. -/
def Hypernetwork.ofNetwork (N : Network.{u}) : Hypernetwork.{u} where
  node := N.node; edge := N.node; kernel := N.kernel

@[simp] theorem Hypernetwork.ofNetwork_node (N : Network.{u}) : (ofNetwork N).node = N.node := rfl
@[simp] theorem Hypernetwork.ofNetwork_edge (N : Network.{u}) : (ofNetwork N).edge = N.node := rfl
@[simp] theorem Hypernetwork.ofNetwork_kernel (N : Network.{u}) :
    (ofNetwork N).kernel = N.kernel := rfl

/-- Canonical hypernetwork associated with a real matrix $M \in \mathbb{R}^{m \times n}$. -/
def Hypernetwork.ofMatrix {m n : Type u} (M : m → n → ℝ) : Hypernetwork.{u} where
  node := m; edge := n; kernel := M

@[simp] theorem Hypernetwork.ofMatrix_node {m n : Type u} (M : m → n → ℝ) :
    (ofMatrix M).node = m := rfl
@[simp] theorem Hypernetwork.ofMatrix_edge {m n : Type u} (M : m → n → ℝ) :
    (ofMatrix M).edge = n := rfl
@[simp] theorem Hypernetwork.ofMatrix_kernel {m n : Type u} (M : m → n → ℝ) :
    (ofMatrix M).kernel = M := rfl

/-- Transpose hypernetwork $H^{\mathsf{T}} = (Y, X, (y, x) \mapsto \omega(x, y))$. -/
def Hypernetwork.transpose (H : Hypernetwork.{u}) : Hypernetwork.{u} where
  node := H.edge; edge := H.node; kernel y x := H.kernel x y

@[simp] theorem Hypernetwork.transpose_node (H : Hypernetwork.{u}) :
    H.transpose.node = H.edge := rfl
@[simp] theorem Hypernetwork.transpose_edge (H : Hypernetwork.{u}) :
    H.transpose.edge = H.node := rfl
@[simp] theorem Hypernetwork.transpose_kernel (H : Hypernetwork.{u}) (y : H.edge) (x : H.node) :
    H.transpose.kernel y x = H.kernel x y := rfl
@[simp] theorem Hypernetwork.transpose_transpose (H : Hypernetwork.{u}) :
    H.transpose.transpose = H := rfl

/-- The binary $\{0, 1\}$ incidence hypernetwork associated with a canonical hypergraph
`H : _root_.Hypergraph α`, with node set `↥H.vertexSet` and hyperedge set `↥H.edgeSet`. -/
noncomputable def Hypernetwork.ofHypergraph {α : Type u} (H : _root_.Hypergraph α) :
    Hypernetwork.{u} where
  node := ↥H.vertexSet
  edge := ↥H.edgeSet
  kernel x e := by
    classical
    exact if x.1 ∈ e.1 then 1 else 0

@[simp] theorem Hypernetwork.ofHypergraph_node {α : Type u} (H : _root_.Hypergraph α) :
    (Hypernetwork.ofHypergraph H).node = ↥H.vertexSet := rfl

@[simp] theorem Hypernetwork.ofHypergraph_edge {α : Type u} (H : _root_.Hypergraph α) :
    (Hypernetwork.ofHypergraph H).edge = ↥H.edgeSet := rfl

/-- The incidence hypernetwork kernel equals `1` when `x ∈ e`. -/
theorem Hypernetwork.ofHypergraph_kernel_of_mem {α : Type u} (H : _root_.Hypergraph α)
    {x : H.vertexSet} {e : H.edgeSet} (hx : x.1 ∈ e.1) :
    (Hypernetwork.ofHypergraph H).kernel x e = 1 := by
  classical
  change (if x.1 ∈ e.1 then (1 : ℝ) else 0) = 1
  simp [hx]

/-- The incidence hypernetwork kernel equals `0` when `x ∉ e`. -/
theorem Hypernetwork.ofHypergraph_kernel_of_notMem {α : Type u} (H : _root_.Hypergraph α)
    {x : H.vertexSet} {e : H.edgeSet} (hx : x.1 ∉ e.1) :
    (Hypernetwork.ofHypergraph H).kernel x e = 0 := by
  classical
  change (if x.1 ∈ e.1 then (1 : ℝ) else 0) = 0
  simp [hx]

/-- When `H.vertexSet` is finite, both `node` and `edge` of `Hypernetwork.ofHypergraph H` are
finite (`E(H) ⊆ 𝒫(V(H))`). -/
theorem Hypernetwork.finite_ofHypergraph_of_finite_vertexSet {α : Type u}
    {H : _root_.Hypergraph α} (hV : H.vertexSet.Finite) :
    Finite (Hypernetwork.ofHypergraph H).node ∧ Finite (Hypernetwork.ofHypergraph H).edge :=
  ⟨hV.to_subtype, (hV.powerset.subset H.edgeSet_subset_powerset_vertexSet).to_subtype⟩

/-- The hypernetwork associated with a canonical `IncidenceWeightedHypergraph V E`. -/
def Hypernetwork.ofIncidenceWeightedHypergraph {V E : Type u}
    (G : IncidenceWeightedHypergraph V E) : Hypernetwork.{u} where
  node := V
  edge := E
  kernel := G.weight

@[simp] theorem Hypernetwork.ofIncidenceWeightedHypergraph_node {V E : Type u}
    (G : IncidenceWeightedHypergraph V E) :
    (Hypernetwork.ofIncidenceWeightedHypergraph G).node = V := rfl

@[simp] theorem Hypernetwork.ofIncidenceWeightedHypergraph_edge {V E : Type u}
    (G : IncidenceWeightedHypergraph V E) :
    (Hypernetwork.ofIncidenceWeightedHypergraph G).edge = E := rfl

@[simp] theorem Hypernetwork.ofIncidenceWeightedHypergraph_kernel {V E : Type u}
    (G : IncidenceWeightedHypergraph V E) (x : V) (e : E) :
    (Hypernetwork.ofIncidenceWeightedHypergraph G).kernel x e = G.weight x e := rfl

/-- A set-based weighted hypergraph on `α` extends `_root_.Hypergraph α` with real incidence
weights $\omega(x, e)$ vanishing whenever $e \notin E(H)$ or $x \notin e$. -/
@[ext]
structure WeightedHypergraph (α : Type u) extends _root_.Hypergraph α where
  /-- Real weight function returning `0` outside incident vertex-hyperedge pairs. -/
  weight : α → Set α → ℝ
  /-- Incidence weights vanish whenever `e ∉ edgeSet` or `x ∉ e`. -/
  weight_eq_zero_of_not_mem : ∀ x e, e ∉ edgeSet ∨ x ∉ e → weight x e = 0

/-- Construct a `WeightedHypergraph` from a `_root_.Hypergraph` and an arbitrary weight map. -/
noncomputable def WeightedHypergraph.ofWeight {α : Type u} (H : _root_.Hypergraph α)
    (w : α → Set α → ℝ) : WeightedHypergraph α where
  toHypergraph := H
  weight x e := by classical exact if e ∈ H.edgeSet ∧ x ∈ e then w x e else 0
  weight_eq_zero_of_not_mem x e h := by
    classical
    have hnot : ¬ (e ∈ H.edgeSet ∧ x ∈ e) := by tauto
    change (if e ∈ H.edgeSet ∧ x ∈ e then w x e else 0) = 0; simp [hnot]

@[simp] theorem WeightedHypergraph.ofWeight_toHypergraph {α : Type u} (H : _root_.Hypergraph α)
    (w : α → Set α → ℝ) : (WeightedHypergraph.ofWeight H w).toHypergraph = H := rfl

/-- Weight of `WeightedHypergraph.ofWeight H w` on an incident pair `(x, e)`. -/
theorem WeightedHypergraph.ofWeight_weight_of_mem {α : Type u} (H : _root_.Hypergraph α)
    (w : α → Set α → ℝ) {x : α} {e : Set α} (he : e ∈ H.edgeSet) (hx : x ∈ e) :
    (WeightedHypergraph.ofWeight H w).weight x e = w x e := by
  classical
  change (if e ∈ H.edgeSet ∧ x ∈ e then w x e else 0) = w x e
  simp [he, hx]

/-- Weight of `WeightedHypergraph.ofWeight H w` outside incident pairs. -/
theorem WeightedHypergraph.ofWeight_weight_of_not_mem {α : Type u} (H : _root_.Hypergraph α)
    (w : α → Set α → ℝ) {x : α} {e : Set α} (h : e ∉ H.edgeSet ∨ x ∉ e) :
    (WeightedHypergraph.ofWeight H w).weight x e = 0 :=
  (WeightedHypergraph.ofWeight H w).weight_eq_zero_of_not_mem x e h

/-- The hypernetwork associated with a weighted hypergraph `W : WeightedHypergraph α`. -/
def WeightedHypergraph.toHypernetwork {α : Type u} (W : WeightedHypergraph α) :
    Hypernetwork.{u} where
  node := ↥W.vertexSet
  edge := ↥W.edgeSet
  kernel x e := W.weight x.1 e.1

@[simp] theorem WeightedHypergraph.toHypernetwork_node {α : Type u} (W : WeightedHypergraph α) :
    W.toHypernetwork.node = ↥W.vertexSet := rfl

@[simp] theorem WeightedHypergraph.toHypernetwork_edge {α : Type u} (W : WeightedHypergraph α) :
    W.toHypernetwork.edge = ↥W.edgeSet := rfl

@[simp] theorem WeightedHypergraph.toHypernetwork_kernel {α : Type u} (W : WeightedHypergraph α)
    (x : W.vertexSet) (e : W.edgeSet) : W.toHypernetwork.kernel x e = W.weight x.1 e.1 := rfl

/-- When `W.vertexSet` is finite, both `node` and `edge` of `W.toHypernetwork` are finite. -/
theorem WeightedHypergraph.finite_toHypernetwork_of_finite_vertexSet {α : Type u}
    {W : WeightedHypergraph α} (hV : W.vertexSet.Finite) :
    Finite W.toHypernetwork.node ∧ Finite W.toHypernetwork.edge :=
  ⟨hV.to_subtype, (hV.powerset.subset W.edgeSet_subset_powerset_vertexSet).to_subtype⟩

end HypergraphsAndHypernetworks

section Isomorphisms

/-- Two hypernetworks $H, H'$ are strongly isomorphic if there exist bijections
$\varphi : X \simeq X'$ and $\psi : Y \simeq Y'$ preserving $\omega$. -/
def Hypernetwork.StrongIso (H H' : Hypernetwork.{u}) : Prop :=
  ∃ (φ : H.node ≃ H'.node) (ψ : H.edge ≃ H'.edge),
    ∀ x : H.node, ∀ y : H.edge, H.kernel x y = H'.kernel (φ x) (ψ y)

theorem Hypernetwork.strongIso_def (H H' : Hypernetwork.{u}) :
    H.StrongIso H' = ∃ (φ : H.node ≃ H'.node) (ψ : H.edge ≃ H'.edge),
      ∀ x : H.node, ∀ y : H.edge, H.kernel x y = H'.kernel (φ x) (ψ y) := rfl

/-- Reflexivity of strong isomorphism. -/
theorem Hypernetwork.StrongIso.refl (H : Hypernetwork.{u}) : H.StrongIso H :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ _ ↦ rfl⟩

/-- Symmetry of strong isomorphism. -/
theorem Hypernetwork.StrongIso.symm {H H' : Hypernetwork.{u}} (h : H.StrongIso H') :
    H'.StrongIso H := by
  obtain ⟨φ, ψ, hEq⟩ := h
  exact ⟨φ.symm, ψ.symm, fun x' y' ↦ by simpa using (hEq (φ.symm x') (ψ.symm y')).symm⟩

/-- Transitivity of strong isomorphism. -/
theorem Hypernetwork.StrongIso.trans {H₁ H₂ H₃ : Hypernetwork.{u}}
    (h₁₂ : H₁.StrongIso H₂) (h₂₃ : H₂.StrongIso H₃) : H₁.StrongIso H₃ := by
  obtain ⟨φ₁, ψ₁, hEq₁⟩ := h₁₂; obtain ⟨φ₂, ψ₂, hEq₂⟩ := h₂₃
  exact ⟨φ₁.trans φ₂, ψ₁.trans ψ₂, fun x y ↦ (hEq₁ x y).trans (hEq₂ (φ₁ x) (ψ₁ y))⟩

/-- Two hypernetworks $H, H'$ are weakly isomorphic ($H \cong^w H'$) if for all $\varepsilon > 0$
there exist $W, Z : \mathrm{Type}\ u$ and surjections $\varphi : W \to X$, $\varphi' : W \to X'$,
$\psi : Z \to Y$, $\psi' : Z \to Y'$ with
$|\omega(\varphi(w), \psi(z)) - \omega'(\varphi'(w), \psi'(z))| < \varepsilon$. -/
def Hypernetwork.WeakIso (H H' : Hypernetwork.{u}) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (W Z : Type u) (φ : W → H.node) (φ' : W → H'.node)
    (ψ : Z → H.edge) (ψ' : Z → H'.edge),
      Function.Surjective φ ∧ Function.Surjective φ' ∧
        Function.Surjective ψ ∧ Function.Surjective ψ' ∧
          ∀ w : W, ∀ z : Z, |H.kernel (φ w) (ψ z) - H'.kernel (φ' w) (ψ' z)| < ε

theorem Hypernetwork.weakIso_def (H H' : Hypernetwork.{u}) :
    H.WeakIso H' = (∀ ε : ℝ, 0 < ε → ∃ (W Z : Type u) (φ : W → H.node) (φ' : W → H'.node)
      (ψ : Z → H.edge) (ψ' : Z → H'.edge),
        Function.Surjective φ ∧ Function.Surjective φ' ∧
          Function.Surjective ψ ∧ Function.Surjective ψ' ∧
            ∀ w : W, ∀ z : Z, |H.kernel (φ w) (ψ z) - H'.kernel (φ' w) (ψ' z)| < ε) := rfl

/-- Every strong isomorphism induces a weak isomorphism. -/
theorem Hypernetwork.StrongIso.weakIso {H H' : Hypernetwork.{u}} (h : H.StrongIso H') :
    H.WeakIso H' := by
  obtain ⟨φ, ψ, hEq⟩ := h; intro ε hε
  exact ⟨H.node, H.edge, id, φ, id, ψ, Function.surjective_id, φ.surjective,
    Function.surjective_id, ψ.surjective,
    fun w z ↦ by simpa only [id_eq, hEq w z, sub_self, abs_zero] using hε⟩

/-- Reflexivity of hypernetwork weak isomorphism. -/
theorem Hypernetwork.WeakIso.refl (H : Hypernetwork.{u}) : H.WeakIso H :=
  (Hypernetwork.StrongIso.refl H).weakIso

/-- Symmetry of hypernetwork weak isomorphism. -/
theorem Hypernetwork.WeakIso.symm {H H' : Hypernetwork.{u}} (h : H.WeakIso H') :
    H'.WeakIso H := by
  intro ε hε; obtain ⟨W, Z, φ, φ', ψ, ψ', hφ, hφ', hψ, hψ', hbound⟩ := h ε hε
  exact ⟨W, Z, φ', φ, ψ', ψ, hφ', hφ, hψ', hψ,
    fun w z ↦ by rw [abs_sub_comm]; exact hbound w z⟩

/-- Weak isomorphism is preserved by hypernetwork transpose. -/
theorem Hypernetwork.WeakIso.transpose {H H' : Hypernetwork.{u}} (h : H.WeakIso H') :
    H.transpose.WeakIso H'.transpose := by
  intro ε hε; obtain ⟨W, Z, φ, φ', ψ, ψ', hφ, hφ', hψ, hψ', hbound⟩ := h ε hε
  exact ⟨Z, W, ψ, ψ', φ, φ', hψ, hψ', hφ, hφ', fun z w ↦ hbound w z⟩

end Isomorphisms

section HypernetworkMetric

/-- Extended hypernetwork distortion $\mathrm{edis}_{\mathcal{H}}(S, T) \in [0, \infty]$. -/
noncomputable def hypernetworkEDistortion (H H' : Hypernetwork.{u})
    (S : Set (H.node × H'.node)) (T : Set (H.edge × H'.edge)) : ℝ≥0∞ :=
  ⨆ (p ∈ S) (q ∈ T), edist (H.kernel p.1 q.1) (H'.kernel p.2 q.2)

/-- Real hypernetwork distortion $\mathrm{dis}_{\mathcal{H}}(S, T) \in \mathbb{R}_{\ge 0}$. -/
noncomputable def hypernetworkDistortion (H H' : Hypernetwork.{u})
    (S : Set (H.node × H'.node)) (T : Set (H.edge × H'.edge)) : ℝ :=
  (hypernetworkEDistortion H H' S T).toReal

/-- Extended hypernetwork Gromov–Hausdorff distance $d_{\mathcal{H}}(H, H') \in [0, \infty]$. -/
noncomputable def hypernetworkEDist (H H' : Hypernetwork.{u}) : ℝ≥0∞ :=
  (⨅ (S : Set (H.node × H'.node)) (_ : Metric.IsCorrespondence S)
    (T : Set (H.edge × H'.edge)) (_ : Metric.IsCorrespondence T),
      hypernetworkEDistortion H H' S T) / 2

/-- Real hypernetwork Gromov–Hausdorff distance $d_{\mathcal{H}}(H, H') \in \mathbb{R}_{\ge 0}$. -/
noncomputable def hypernetworkDist (H H' : Hypernetwork.{u}) : ℝ := (hypernetworkEDist H H').toReal

theorem hypernetworkEDistortion_def (H H' : Hypernetwork.{u})
    (S : Set (H.node × H'.node)) (T : Set (H.edge × H'.edge)) :
    hypernetworkEDistortion H H' S T =
      ⨆ (p ∈ S) (q ∈ T), edist (H.kernel p.1 q.1) (H'.kernel p.2 q.2) := rfl

theorem hypernetworkDistortion_def (H H' : Hypernetwork.{u})
    (S : Set (H.node × H'.node)) (T : Set (H.edge × H'.edge)) :
    hypernetworkDistortion H H' S T = (hypernetworkEDistortion H H' S T).toReal := rfl

theorem hypernetworkEDist_def (H H' : Hypernetwork.{u}) :
    hypernetworkEDist H H' = (⨅ (S : Set (H.node × H'.node)) (_ : Metric.IsCorrespondence S)
      (T : Set (H.edge × H'.edge)) (_ : Metric.IsCorrespondence T),
        hypernetworkEDistortion H H' S T) / 2 := rfl

theorem hypernetworkDist_def (H H' : Hypernetwork.{u}) :
    hypernetworkDist H H' = (hypernetworkEDist H H').toReal := rfl

@[simp] theorem hypernetworkEDistortion_empty_left (H H' : Hypernetwork.{u})
    (T : Set (H.edge × H'.edge)) :
    hypernetworkEDistortion H H' (∅ : Set (H.node × H'.node)) T = 0 := by
  simp [hypernetworkEDistortion_def]

@[simp] theorem hypernetworkEDistortion_empty_right (H H' : Hypernetwork.{u})
    (S : Set (H.node × H'.node)) :
    hypernetworkEDistortion H H' S (∅ : Set (H.edge × H'.edge)) = 0 := by
  simp [hypernetworkEDistortion_def]

/-- Every pair `(p, q) ∈ S × T` has kernel `edist` bounded by `hypernetworkEDistortion H H' S T`. -/
theorem edist_kernel_le_hypernetworkEDistortion {H H' : Hypernetwork.{u}}
    {S : Set (H.node × H'.node)} {T : Set (H.edge × H'.edge)}
    {p : H.node × H'.node} {q : H.edge × H'.edge} (hp : p ∈ S) (hq : q ∈ T) :
    edist (H.kernel p.1 q.1) (H'.kernel p.2 q.2) ≤ hypernetworkEDistortion H H' S T :=
  le_iSup₂_of_le p hp (le_iSup₂_of_le q hq le_rfl)

theorem hypernetworkEDistortion_le_iff {H H' : Hypernetwork.{u}}
    {S : Set (H.node × H'.node)} {T : Set (H.edge × H'.edge)} {c : ℝ≥0∞} :
    hypernetworkEDistortion H H' S T ≤ c ↔
      ∀ p ∈ S, ∀ q ∈ T, edist (H.kernel p.1 q.1) (H'.kernel p.2 q.2) ≤ c := by
  simp only [hypernetworkEDistortion_def, iSup_le_iff]

/-- Hypernetwork distortion is always nonnegative. -/
theorem hypernetworkDistortion_nonneg (H H' : Hypernetwork.{u})
    (S : Set (H.node × H'.node)) (T : Set (H.edge × H'.edge)) :
    0 ≤ hypernetworkDistortion H H' S T := ENNReal.toReal_nonneg

@[simp] theorem hypernetworkEDistortion_diagonal (H : Hypernetwork.{u}) :
    hypernetworkEDistortion H H (Set.diagonal H.node) (Set.diagonal H.edge) = 0 := by
  rw [← nonpos_iff_eq_zero, hypernetworkEDistortion_le_iff]
  rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy; obtain rfl : x = x' := hx; obtain rfl : y = y' := hy; simp

private lemma hypernetworkEDistortion_inv_le {H H' : Hypernetwork.{u}}
    (S : Set (H.node × H'.node)) (T : Set (H.edge × H'.edge)) :
    hypernetworkEDistortion H' H (SetRel.inv S) (SetRel.inv T) ≤
      hypernetworkEDistortion H H' S T := by
  rw [hypernetworkEDistortion_le_iff]
  rintro ⟨x', x⟩ hp ⟨y', y⟩ hq
  rw [edist_comm]; exact edist_kernel_le_hypernetworkEDistortion (p := (x, x')) (q := (y, y')) hp hq

@[simp] theorem hypernetworkEDistortion_inv (H H' : Hypernetwork.{u})
    (S : Set (H.node × H'.node)) (T : Set (H.edge × H'.edge)) :
    hypernetworkEDistortion H' H (SetRel.inv S) (SetRel.inv T) =
      hypernetworkEDistortion H H' S T :=
  le_antisymm (hypernetworkEDistortion_inv_le S T) (by
    simpa only [SetRel.inv_inv] using hypernetworkEDistortion_inv_le (SetRel.inv S) (SetRel.inv T))

/-- Subadditivity of extended hypernetwork distortion under relational composition. -/
theorem hypernetworkEDistortion_comp_le {H₁ H₂ H₃ : Hypernetwork.{u}}
    (S₁ : Set (H₁.node × H₂.node)) (S₂ : Set (H₂.node × H₃.node))
    (T₁ : Set (H₁.edge × H₂.edge)) (T₂ : Set (H₂.edge × H₃.edge)) :
    hypernetworkEDistortion H₁ H₃ (SetRel.comp S₁ S₂) (SetRel.comp T₁ T₂) ≤
      hypernetworkEDistortion H₁ H₂ S₁ T₁ + hypernetworkEDistortion H₂ H₃ S₂ T₂ := by
  rw [hypernetworkEDistortion_le_iff]
  rintro ⟨x₁, x₃⟩ ⟨x₂, hx₁₂, hx₂₃⟩ ⟨y₁, y₃⟩ ⟨y₂, hy₁₂, hy₂₃⟩
  exact (edist_triangle (H₁.kernel x₁ y₁) (H₂.kernel x₂ y₂) (H₃.kernel x₃ y₃)).trans
    (add_le_add (edist_kernel_le_hypernetworkEDistortion hx₁₂ hy₁₂)
      (edist_kernel_le_hypernetworkEDistortion hx₂₃ hy₂₃))

/-- Transposing both hypernetworks swaps node and edge relations in distortion. -/
theorem hypernetworkEDistortion_transpose (H H' : Hypernetwork.{u})
    (S : Set (H.node × H'.node)) (T : Set (H.edge × H'.edge)) :
    hypernetworkEDistortion H.transpose H'.transpose T S = hypernetworkEDistortion H H' S T := by
  dsimp only [hypernetworkEDistortion, Hypernetwork.transpose]
  refine le_antisymm (iSup₂_le fun q hq ↦ iSup₂_le fun p hp ↦ ?_)
    (iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_)
  · exact le_iSup₂_of_le p hp (le_iSup₂_of_le q hq le_rfl)
  · exact le_iSup₂_of_le q hq (le_iSup₂_of_le p hp le_rfl)

/-- Any pair of relations between bounded hypernetworks has finite extended distortion. -/
theorem hypernetworkEDistortion_ne_top_of_isBounded {H H' : Hypernetwork.{u}}
    (hH : H.IsBounded) (hH' : H'.IsBounded)
    (S : Set (H.node × H'.node)) (T : Set (H.edge × H'.edge)) :
    hypernetworkEDistortion H H' S T ≠ ⊤ := by
  obtain ⟨C₁, hC₁⟩ := hH; obtain ⟨C₂, hC₂⟩ := hH'
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal (C₁ + C₂)) ENNReal.ofReal_ne_top ?_
  rw [hypernetworkEDistortion_le_iff]
  exact fun ⟨x, x'⟩ _ ⟨y, y'⟩ _ ↦ edist_abs_sub_le_of_bounded (hC₁ x y) (hC₂ x' y')

/-- Real hypernetwork Gromov–Hausdorff distance is always nonnegative. -/
theorem hypernetworkDist_nonneg (H H' : Hypernetwork.{u}) :
    0 ≤ hypernetworkDist H H' := ENNReal.toReal_nonneg

/-- Lifting finite `hypernetworkDist` back to `ℝ≥0∞` recovers `hypernetworkEDist`. -/
theorem ofReal_hypernetworkDist {H H' : Hypernetwork.{u}} (h : hypernetworkEDist H H' ≠ ⊤) :
    ENNReal.ofReal (hypernetworkDist H H') = hypernetworkEDist H H' := ENNReal.ofReal_toReal h

/-- For correspondences $(S, T)$,
`hypernetworkEDist H H' ≤ hypernetworkEDistortion H H' S T / 2`. -/
theorem hypernetworkEDist_le_half_hypernetworkEDistortion {H H' : Hypernetwork.{u}}
    {S : Set (H.node × H'.node)} {T : Set (H.edge × H'.edge)}
    (hS : Metric.IsCorrespondence S) (hT : Metric.IsCorrespondence T) :
    hypernetworkEDist H H' ≤ hypernetworkEDistortion H H' S T / 2 := by
  rw [hypernetworkEDist_def]; gcongr; exact iInf₂_le_of_le S hS (iInf₂_le T hT)

/-- Real counterpart of `hypernetworkEDist_le_half_hypernetworkEDistortion` when finite. -/
theorem hypernetworkDist_le_half_hypernetworkDistortion {H H' : Hypernetwork.{u}}
    {S : Set (H.node × H'.node)} {T : Set (H.edge × H'.edge)}
    (hS : Metric.IsCorrespondence S) (hT : Metric.IsCorrespondence T)
    (hfin : hypernetworkEDistortion H H' S T ≠ ⊤) :
    hypernetworkDist H H' ≤ hypernetworkDistortion H H' S T / 2 := by
  rw [hypernetworkDist_def, hypernetworkDistortion_def, ← ENNReal.toReal_ofNat (n := 2),
    ← ENNReal.toReal_div]
  exact ENNReal.toReal_mono (ENNReal.div_ne_top hfin two_ne_zero)
    (hypernetworkEDist_le_half_hypernetworkEDistortion hS hT)

/-- Bounded hypernetworks with compatible node/edge emptiness have finite extended distance. -/
theorem hypernetworkEDist_ne_top_of_isBounded {H H' : Hypernetwork.{u}}
    (hH : H.IsBounded) (hH' : H'.IsBounded)
    (hnode : Nonempty H.node ↔ Nonempty H'.node)
    (hedge : Nonempty H.edge ↔ Nonempty H'.edge) : hypernetworkEDist H H' ≠ ⊤ := by
  obtain ⟨S, hS⟩ := exists_corr_of_nonempty_iff hnode
  obtain ⟨T, hT⟩ := exists_corr_of_nonempty_iff hedge
  exact ne_top_of_le_ne_top
    (ENNReal.div_ne_top (hypernetworkEDistortion_ne_top_of_isBounded hH hH' S T) two_ne_zero)
    (hypernetworkEDist_le_half_hypernetworkEDistortion hS hT)

/-- Transposing both hypernetworks preserves `hypernetworkEDist`. -/
theorem hypernetworkEDist_transpose (H H' : Hypernetwork.{u}) :
    hypernetworkEDist H.transpose H'.transpose = hypernetworkEDist H H' := by
  rw [hypernetworkEDist_def, hypernetworkEDist_def]; congr 1
  refine le_antisymm ?_ ?_
  · exact le_iInf₂ fun S hS ↦ le_iInf₂ fun T hT ↦
      iInf₂_le_of_le T hT (iInf₂_le_of_le S hS (hypernetworkEDistortion_transpose H H' S T).le)
  · exact le_iInf₂ fun T hT ↦ le_iInf₂ fun S hS ↦
      iInf₂_le_of_le S hS (iInf₂_le_of_le T hT (hypernetworkEDistortion_transpose H H' S T).ge)

@[simp] theorem hypernetworkEDist_self (H : Hypernetwork.{u}) : hypernetworkEDist H H = 0 := by
  rw [← nonpos_iff_eq_zero]
  exact (hypernetworkEDist_le_half_hypernetworkEDistortion
    Metric.isCorrespondence_diagonal Metric.isCorrespondence_diagonal).trans (by simp)

@[simp] theorem hypernetworkDist_self (H : Hypernetwork.{u}) : hypernetworkDist H H = 0 := by
  simp [hypernetworkDist_def]

private lemma hypernetworkEDist_comm_le (H H' : Hypernetwork.{u}) :
    hypernetworkEDist H' H ≤ hypernetworkEDist H H' := by
  rw [hypernetworkEDist_def, hypernetworkEDist_def]; gcongr
  exact le_iInf₂ fun S hS ↦ le_iInf₂ fun T hT ↦ iInf₂_le_of_le (SetRel.inv S) hS.inv
    (iInf₂_le_of_le (SetRel.inv T) hT.inv (hypernetworkEDistortion_inv H H' S T).le)

/-- Symmetry of `hypernetworkEDist`. -/
theorem hypernetworkEDist_comm (H H' : Hypernetwork.{u}) :
    hypernetworkEDist H H' = hypernetworkEDist H' H :=
  le_antisymm (hypernetworkEDist_comm_le H' H) (hypernetworkEDist_comm_le H H')

/-- Symmetry of `hypernetworkDist`. -/
theorem hypernetworkDist_comm (H H' : Hypernetwork.{u}) :
    hypernetworkDist H H' = hypernetworkDist H' H := by
  rw [hypernetworkDist_def, hypernetworkEDist_comm, ← hypernetworkDist_def]

private lemma hypernetwork_iInf_eq_prod (H H' : Hypernetwork.{u}) :
    (⨅ (S : Set (H.node × H'.node)) (_ : Metric.IsCorrespondence S)
      (T : Set (H.edge × H'.edge)) (_ : Metric.IsCorrespondence T),
        hypernetworkEDistortion H H' S T) =
      ⨅ (p : Set (H.node × H'.node) × Set (H.edge × H'.edge))
        (_ : Metric.IsCorrespondence p.1 ∧ Metric.IsCorrespondence p.2),
          hypernetworkEDistortion H H' p.1 p.2 := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun p hp ↦ iInf₂_le_of_le p.1 hp.1 (iInf₂_le p.2 hp.2)
  · refine le_iInf₂ fun S hS ↦ le_iInf₂ fun T hT ↦
      iInf₂_le (⟨S, T⟩ : Set (H.node × H'.node) × Set (H.edge × H'.edge)) ⟨hS, hT⟩

/-- Triangle inequality for `hypernetworkEDist` across arbitrary hypernetworks. -/
theorem hypernetworkEDist_triangle (H₁ H₂ H₃ : Hypernetwork.{u}) :
    hypernetworkEDist H₁ H₃ ≤ hypernetworkEDist H₁ H₂ + hypernetworkEDist H₂ H₃ := by
  rw [hypernetworkEDist_def, hypernetworkEDist_def, hypernetworkEDist_def, ← ENNReal.add_div]
  gcongr
  rw [hypernetwork_iInf_eq_prod H₁ H₃, hypernetwork_iInf_eq_prod H₁ H₂,
    hypernetwork_iInf_eq_prod H₂ H₃]
  exact iInf_pred_add_le
    (fun p : Set (H₁.node × H₂.node) × Set (H₁.edge × H₂.edge) ↦
      Metric.IsCorrespondence p.1 ∧ Metric.IsCorrespondence p.2)
    (fun q : Set (H₂.node × H₃.node) × Set (H₂.edge × H₃.edge) ↦
      Metric.IsCorrespondence q.1 ∧ Metric.IsCorrespondence q.2)
    (fun r : Set (H₁.node × H₃.node) × Set (H₁.edge × H₃.edge) ↦
      Metric.IsCorrespondence r.1 ∧ Metric.IsCorrespondence r.2)
    (fun p ↦ hypernetworkEDistortion H₁ H₂ p.1 p.2)
    (fun q ↦ hypernetworkEDistortion H₂ H₃ q.1 q.2)
    (fun r ↦ hypernetworkEDistortion H₁ H₃ r.1 r.2)
    fun hp hq ↦ ⟨(SetRel.comp _ _, SetRel.comp _ _),
      ⟨hp.1.comp hq.1, hp.2.comp hq.2⟩, hypernetworkEDistortion_comp_le _ _ _ _⟩

/-- Triangle inequality for real `hypernetworkDist` when intermediate distances are finite. -/
theorem hypernetworkDist_triangle {H₁ H₂ H₃ : Hypernetwork.{u}}
    (h₁₂ : hypernetworkEDist H₁ H₂ ≠ ⊤) (h₂₃ : hypernetworkEDist H₂ H₃ ≠ ⊤) :
    hypernetworkDist H₁ H₃ ≤ hypernetworkDist H₁ H₂ + hypernetworkDist H₂ H₃ :=
  ennreal_toReal_triangle_of_ne_top (hypernetworkEDist_triangle H₁ H₂ H₃) h₁₂ h₂₃

/-- Two hypernetworks have extended Gromov–Hausdorff distance zero iff they are weakly
isomorphic. -/
theorem hypernetworkEDist_eq_zero_iff_weakIso {H H' : Hypernetwork.{u}} :
    hypernetworkEDist H H' = 0 ↔ H.WeakIso H' := by
  constructor
  · intro h ε hε
    rw [hypernetworkEDist_def, ENNReal.div_eq_zero_iff] at h
    rcases h with h | h
    · have hlt : (⨅ (S : Set (H.node × H'.node)) (_ : Metric.IsCorrespondence S)
          (T : Set (H.edge × H'.edge)) (_ : Metric.IsCorrespondence T),
            hypernetworkEDistortion H H' S T) < ENNReal.ofReal ε := by
        simpa only [h] using ENNReal.ofReal_pos.mpr hε
      rw [iInf_lt_iff] at hlt; obtain ⟨S, hlt⟩ := hlt
      rw [iInf_lt_iff] at hlt; obtain ⟨hS, hlt⟩ := hlt
      rw [iInf_lt_iff] at hlt; obtain ⟨T, hlt⟩ := hlt
      rw [iInf_lt_iff] at hlt; obtain ⟨hT, hdist⟩ := hlt
      obtain ⟨hφ, hφ'⟩ := isCorr_proj_surj hS; obtain ⟨hψ, hψ'⟩ := isCorr_proj_surj hT
      refine ⟨↥S, ↥T, fun w ↦ w.1.1, fun w ↦ w.1.2, fun z ↦ z.1.1, fun z ↦ z.1.2,
        hφ, hφ', hψ, hψ', fun w z ↦ ?_⟩
      rw [← ENNReal.ofReal_lt_ofReal_iff hε, ← Real.dist_eq, ← edist_dist]
      exact (edist_kernel_le_hypernetworkEDistortion w.2 z.2).trans_lt hdist
    · norm_num at h
  · intro h
    refine ennreal_eq_zero_of_forall_pos_le fun ε hε ↦ ?_
    obtain ⟨W, Z, φ, φ', ψ, ψ', hφ, hφ', hψ, hψ', hbound⟩ := h ε hε
    let S := Set.range fun w ↦ (φ w, φ' w); let T := Set.range fun z ↦ (ψ z, ψ' z)
    have hdist : hypernetworkEDistortion H H' S T ≤ ENNReal.ofReal ε := by
      rw [hypernetworkEDistortion_le_iff]; rintro _ ⟨w, rfl⟩ _ ⟨z, rfl⟩
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff hε.le]; exact (hbound w z).le
    exact (hypernetworkEDist_le_half_hypernetworkEDistortion
      (isCorr_of_surj_range hφ hφ') (isCorr_of_surj_range hψ hψ')).trans
      (ENNReal.half_le_self.trans hdist)

/-- Transitivity of hypernetwork weak isomorphism. -/
theorem Hypernetwork.WeakIso.trans {H₁ H₂ H₃ : Hypernetwork.{u}}
    (h₁₂ : H₁.WeakIso H₂) (h₂₃ : H₂.WeakIso H₃) : H₁.WeakIso H₃ := by
  rw [← hypernetworkEDist_eq_zero_iff_weakIso] at h₁₂ h₂₃ ⊢
  exact nonpos_iff_eq_zero.mp ((hypernetworkEDist_triangle H₁ H₂ H₃).trans (by simp [h₁₂, h₂₃]))

/-- When `hypernetworkEDist H H' ≠ ⊤`, real hypernetwork GH distance vanishes iff
$H \cong^w H'$. -/
theorem hypernetworkDist_eq_zero_iff_weakIso {H H' : Hypernetwork.{u}}
    (hfin : hypernetworkEDist H H' ≠ ⊤) : hypernetworkDist H H' = 0 ↔ H.WeakIso H' := by
  rw [hypernetworkDist_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
    hypernetworkEDist_eq_zero_iff_weakIso]

/-- On finite hypernetworks, weak isomorphism is equivalent to the existence of node and edge
correspondences on which the kernels agree identically. -/
theorem Hypernetwork.weakIso_iff_exists_correspondence_eq_of_finite
    {H H' : Hypernetwork.{u}} [Finite H.node] [Finite H.edge]
    [Finite H'.node] [Finite H'.edge] :
    H.WeakIso H' ↔ ∃ (S : Set (H.node × H'.node)) (T : Set (H.edge × H'.edge)),
      Metric.IsCorrespondence S ∧ Metric.IsCorrespondence T ∧
        ∀ p ∈ S, ∀ q ∈ T, H.kernel p.1 q.1 = H'.kernel p.2 q.2 := by
  classical
  constructor
  · intro h
    choose W Z φ φ' ψ ψ' hφ hφ' hψ hψ' hbound using
      fun n : ℕ ↦ h (1 / ((n : ℝ) + 1)) (by positivity)
    let f : ℕ → Set (H.node × H'.node) × Set (H.edge × H'.edge) := fun n ↦
      (Set.range (fun w ↦ (φ n w, φ' n w)), Set.range (fun z ↦ (ψ n z, ψ' n z)))
    obtain ⟨⟨S, T⟩, hST_inf⟩ := Finite.exists_infinite_fiber f
    have hST_set : (f ⁻¹' {(S, T)}).Infinite := Set.infinite_coe_iff.mp hST_inf
    obtain ⟨n₀, hn₀⟩ := hST_set.nonempty
    have hS_eq : (f n₀).1 = S := congrArg Prod.fst hn₀
    have hT_eq : (f n₀).2 = T := congrArg Prod.snd hn₀
    refine ⟨S, T, hS_eq ▸ isCorr_of_surj_range (hφ n₀) (hφ' n₀),
      hT_eq ▸ isCorr_of_surj_range (hψ n₀) (hψ' n₀), fun p hp q hq ↦ ?_⟩
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    obtain ⟨n, hn_eq, hn_gt⟩ := hST_set.exists_gt K
    obtain ⟨w, hw⟩ := show p ∈ (f n).1 from (congrArg Prod.fst hn_eq).symm ▸ hp
    obtain ⟨z, hz⟩ := show q ∈ (f n).2 from (congrArg Prod.snd hn_eq).symm ▸ hq
    rw [← hw, ← hz]
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn_gt.le)
    exact ((hbound n w z).trans_le h1 |>.trans hK).le.trans (zero_add ε).ge
  · rintro ⟨S, T, hS, hT, hEq⟩ ε hε
    obtain ⟨hφ, hφ'⟩ := isCorr_proj_surj hS; obtain ⟨hψ, hψ'⟩ := isCorr_proj_surj hT
    exact ⟨↥S, ↥T, fun w ↦ w.1.1, fun w ↦ w.1.2, fun z ↦ z.1.1, fun z ↦ z.1.2,
      hφ, hφ', hψ, hψ', fun w z ↦ by simpa only [hEq w.1 w.2 z.1 z.2, sub_self, abs_zero] using hε⟩

/-- On finite hypernetworks, weak isomorphism is equivalent to exact kernel agreement along
surjective maps from common index types $W$ and $Z$. -/
theorem Hypernetwork.weakIso_iff_finite {H H' : Hypernetwork.{u}}
    [Finite H.node] [Finite H.edge] [Finite H'.node] [Finite H'.edge] :
    H.WeakIso H' ↔ ∃ (W Z : Type u) (φ : W → H.node) (φ' : W → H'.node)
      (ψ : Z → H.edge) (ψ' : Z → H'.edge),
        Function.Surjective φ ∧ Function.Surjective φ' ∧
          Function.Surjective ψ ∧ Function.Surjective ψ' ∧
            ∀ w : W, ∀ z : Z, H.kernel (φ w) (ψ z) = H'.kernel (φ' w) (ψ' z) := by
  rw [Hypernetwork.weakIso_iff_exists_correspondence_eq_of_finite]
  constructor
  · rintro ⟨S, T, hS, hT, hEq⟩
    obtain ⟨hφ, hφ'⟩ := isCorr_proj_surj hS; obtain ⟨hψ, hψ'⟩ := isCorr_proj_surj hT
    exact ⟨↥S, ↥T, fun w ↦ w.1.1, fun w ↦ w.1.2, fun z ↦ z.1.1, fun z ↦ z.1.2,
      hφ, hφ', hψ, hψ', fun w z ↦ hEq w.1 w.2 z.1 z.2⟩
  · rintro ⟨W, Z, φ, φ', ψ, ψ', hφ, hφ', hψ, hψ', hEq⟩
    refine ⟨Set.range (fun w ↦ (φ w, φ' w)), Set.range (fun z ↦ (ψ z, ψ' z)),
      isCorr_of_surj_range hφ hφ', isCorr_of_surj_range hψ hψ', ?_⟩
    rintro _ ⟨w, rfl⟩ _ ⟨z, rfl⟩; exact hEq w z

/-- Extended pseudometric space structure on `Hypernetwork.{u}` induced by `hypernetworkEDist`. -/
noncomputable instance instPseudoEMetricSpaceHypernetwork :
    PseudoEMetricSpace Hypernetwork.{u} where
  edist := hypernetworkEDist; edist_self := hypernetworkEDist_self
  edist_comm := hypernetworkEDist_comm; edist_triangle := hypernetworkEDist_triangle

/-- Equivalence relation on hypernetworks given by weak isomorphism. -/
instance instSetoidHypernetwork : Setoid Hypernetwork.{u} where
  r := Hypernetwork.WeakIso
  iseqv := ⟨Hypernetwork.WeakIso.refl, Hypernetwork.WeakIso.symm, Hypernetwork.WeakIso.trans⟩

/-- Quotient of hypernetworks modulo weak isomorphism ($\mathcal{H} / \cong^w$). -/
def HypernetworkQuot : Type (u + 1) := Quotient instSetoidHypernetwork.{u}

/-- Canonical projection from a hypernetwork to its weak isomorphism class. -/
def Hypernetwork.toQuot (H : Hypernetwork.{u}) : HypernetworkQuot.{u} :=
  Quotient.mk instSetoidHypernetwork H

/-- Weakly isomorphic pairs of hypernetworks have equal `hypernetworkEDist`. -/
theorem Hypernetwork.WeakIso.hypernetworkEDist_eq {H₁ H₂ H₁' H₂' : Hypernetwork.{u}}
    (h₁ : H₁.WeakIso H₁') (h₂ : H₂.WeakIso H₂') :
    hypernetworkEDist H₁ H₂ = hypernetworkEDist H₁' H₂' :=
  edist_congr_of_edist_zero hypernetworkEDist hypernetworkEDist_comm hypernetworkEDist_triangle
    (hypernetworkEDist_eq_zero_iff_weakIso.mpr h₁) (hypernetworkEDist_eq_zero_iff_weakIso.mpr h₂)

/-- Extended metric space structure on the weak-isomorphism quotient `HypernetworkQuot`. -/
noncomputable instance instEMetricSpaceHypernetworkQuot : EMetricSpace HypernetworkQuot.{u} where
  edist := Quotient.lift₂ hypernetworkEDist fun _ _ _ _ h₁ h₂ ↦ h₁.hypernetworkEDist_eq h₂
  edist_self := Quotient.ind hypernetworkEDist_self
  edist_comm := Quotient.ind₂ hypernetworkEDist_comm
  edist_triangle := Quotient.ind fun a ↦ Quotient.ind₂ fun b c ↦
    hypernetworkEDist_triangle a b c
  eq_of_edist_eq_zero := by
    rintro ⟨a⟩ ⟨b⟩ h; exact Quotient.sound (hypernetworkEDist_eq_zero_iff_weakIso.mp h)

/-- A bounded hypernetwork with nonempty node and edge sets, ensuring finite real-valued
hypernetwork distance between any two objects. -/
@[ext]
structure BoundedNonemptyHypernetwork : Type (u + 1) extends Hypernetwork.{u} where
  /-- Uniform bound on `|kernel x y|`. -/
  bounded : toHypernetwork.IsBounded
  /-- Nonemptiness of the node set. -/
  nonemptyNode : Nonempty node
  /-- Nonemptiness of the edge set. -/
  nonemptyEdge : Nonempty edge

/-- Any finite hypernetwork with nonempty node and edge sets yields a
`BoundedNonemptyHypernetwork`. -/
def BoundedNonemptyHypernetwork.ofFinite (H : Hypernetwork.{u})
    [Finite H.node] [Finite H.edge] [Nonempty H.node] [Nonempty H.edge] :
    BoundedNonemptyHypernetwork.{u} where
  toHypernetwork := H; bounded := Hypernetwork.IsBounded.of_finite H
  nonemptyNode := ‹Nonempty H.node›; nonemptyEdge := ‹Nonempty H.edge›

/-- Any two bounded nonempty hypernetworks are at finite extended hypernetwork distance. -/
theorem BoundedNonemptyHypernetwork.edist_ne_top (H₁ H₂ : BoundedNonemptyHypernetwork.{u}) :
    hypernetworkEDist H₁.toHypernetwork H₂.toHypernetwork ≠ ⊤ :=
  hypernetworkEDist_ne_top_of_isBounded H₁.bounded H₂.bounded
    ⟨fun _ ↦ H₂.nonemptyNode, fun _ ↦ H₁.nonemptyNode⟩
    ⟨fun _ ↦ H₂.nonemptyEdge, fun _ ↦ H₁.nonemptyEdge⟩

/-- Pseudometric space structure on bounded nonempty hypernetworks via `hypernetworkDist`. -/
noncomputable instance instPseudoMetricSpaceBoundedNonemptyHypernetwork :
    PseudoMetricSpace BoundedNonemptyHypernetwork.{u} where
  dist H₁ H₂ := hypernetworkDist H₁.toHypernetwork H₂.toHypernetwork
  dist_self H := hypernetworkDist_self H.toHypernetwork
  dist_comm H₁ H₂ := hypernetworkDist_comm H₁.toHypernetwork H₂.toHypernetwork
  dist_triangle H₁ H₂ H₃ := hypernetworkDist_triangle (H₁.edist_ne_top H₂) (H₂.edist_ne_top H₃)
  edist H₁ H₂ := hypernetworkEDist H₁.toHypernetwork H₂.toHypernetwork
  edist_dist H₁ H₂ := (ofReal_hypernetworkDist (H₁.edist_ne_top H₂)).symm

/-- Equivalence relation on bounded nonempty hypernetworks given by weak isomorphism. -/
instance instSetoidBoundedNonemptyHypernetwork : Setoid BoundedNonemptyHypernetwork.{u} where
  r H₁ H₂ := H₁.toHypernetwork.WeakIso H₂.toHypernetwork
  iseqv := ⟨fun H ↦ Hypernetwork.WeakIso.refl H.toHypernetwork,
    fun h ↦ h.symm, fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩

/-- Quotient of bounded nonempty hypernetworks modulo weak isomorphism. -/
def BoundedNonemptyHypernetworkQuot : Type (u + 1) :=
  Quotient instSetoidBoundedNonemptyHypernetwork.{u}

/-- Weakly isomorphic pairs of bounded nonempty hypernetworks have equal `hypernetworkDist`. -/
theorem BoundedNonemptyHypernetwork.hypernetworkDist_eq
    {H₁ H₂ H₁' H₂' : BoundedNonemptyHypernetwork.{u}}
    (h₁ : H₁.toHypernetwork.WeakIso H₁'.toHypernetwork)
    (h₂ : H₂.toHypernetwork.WeakIso H₂'.toHypernetwork) :
    hypernetworkDist H₁.toHypernetwork H₂.toHypernetwork =
      hypernetworkDist H₁'.toHypernetwork H₂'.toHypernetwork := by
  rw [hypernetworkDist_def, hypernetworkDist_def, h₁.hypernetworkEDist_eq h₂]

/-- Metric space structure on `BoundedNonemptyHypernetworkQuot`. -/
noncomputable instance instMetricSpaceBoundedNonemptyHypernetworkQuot :
    MetricSpace BoundedNonemptyHypernetworkQuot.{u} where
  dist := Quotient.lift₂ (fun H₁ H₂ ↦ hypernetworkDist H₁.toHypernetwork H₂.toHypernetwork)
    fun _ _ _ _ h₁ h₂ ↦ BoundedNonemptyHypernetwork.hypernetworkDist_eq h₁ h₂
  dist_self := Quotient.ind fun H ↦ hypernetworkDist_self H.toHypernetwork
  dist_comm := Quotient.ind₂ fun H₁ H₂ ↦ hypernetworkDist_comm H₁.toHypernetwork H₂.toHypernetwork
  dist_triangle := Quotient.ind fun H₁ ↦ Quotient.ind₂ fun H₂ H₃ ↦
    hypernetworkDist_triangle (H₁.edist_ne_top H₂) (H₂.edist_ne_top H₃)
  edist := Quotient.lift₂ (fun H₁ H₂ ↦ hypernetworkEDist H₁.toHypernetwork H₂.toHypernetwork)
    fun _ _ _ _ h₁ h₂ ↦ h₁.hypernetworkEDist_eq h₂
  edist_dist := Quotient.ind₂ fun H₁ H₂ ↦ (ofReal_hypernetworkDist (H₁.edist_ne_top H₂)).symm
  eq_of_dist_eq_zero := by
    rintro ⟨H₁⟩ ⟨H₂⟩ h
    exact Quotient.sound ((hypernetworkDist_eq_zero_iff_weakIso (H₁.edist_ne_top H₂)).mp h)

end HypernetworkMetric

section Examples

/-- First hypernetwork from the zero-distance non-isomorphic example. -/
def exampleDistanceZeroLeft : Hypernetwork.{0} where
  node := Fin 1; edge := Fin 1; kernel _ _ := 1

/-- Second hypernetwork from the zero-distance non-isomorphic example. -/
def exampleDistanceZeroRight : Hypernetwork.{0} where
  node := Fin 2; edge := Fin 1; kernel _ _ := 1

/-- The example hypernetworks have extended hypernetwork GH distance zero. -/
theorem hypernetworkEDist_exampleDistanceZero :
    hypernetworkEDist exampleDistanceZeroLeft exampleDistanceZeroRight = 0 := by
  rw [← nonpos_iff_eq_zero]
  let S : Set (exampleDistanceZeroLeft.node × exampleDistanceZeroRight.node) := Set.univ
  let T : Set (exampleDistanceZeroLeft.edge × exampleDistanceZeroRight.edge) := Set.univ
  have hS : Metric.IsCorrespondence S :=
    ⟨fun _ ↦ ⟨(0 : Fin 2), trivial⟩, fun _ ↦ ⟨(0 : Fin 1), trivial⟩⟩
  have hT : Metric.IsCorrespondence T :=
    ⟨fun _ ↦ ⟨(0 : Fin 1), trivial⟩, fun _ ↦ ⟨(0 : Fin 1), trivial⟩⟩
  have hdist :
      hypernetworkEDistortion exampleDistanceZeroLeft exampleDistanceZeroRight S T = 0 := by
    rw [← nonpos_iff_eq_zero, hypernetworkEDistortion_le_iff]
    rintro ⟨_, _⟩ - ⟨_, _⟩ -; simp [exampleDistanceZeroLeft, exampleDistanceZeroRight]
  exact (hypernetworkEDist_le_half_hypernetworkEDistortion hS hT).trans (by simp [hdist])

/-- The example hypernetworks are weakly isomorphic. -/
theorem weakIso_exampleDistanceZero :
    exampleDistanceZeroLeft.WeakIso exampleDistanceZeroRight :=
  hypernetworkEDist_eq_zero_iff_weakIso.mp hypernetworkEDist_exampleDistanceZero

/-- The example hypernetworks are not strongly isomorphic, as their node cardinalities differ. -/
theorem not_strongIso_exampleDistanceZero :
    ¬ exampleDistanceZeroLeft.StrongIso exampleDistanceZeroRight := by
  rintro ⟨φ, -, -⟩
  let _ : Fintype exampleDistanceZeroLeft.node := inferInstanceAs (Fintype (Fin 1))
  let _ : Fintype exampleDistanceZeroRight.node := inferInstanceAs (Fintype (Fin 2))
  have hcard := Fintype.card_congr φ
  change Fintype.card (Fin 1) = Fintype.card (Fin 2) at hcard; norm_num at hcard

/-- The network-to-hypernetwork embedding $N \mapsto (X, X, \omega)$ is $1$-Lipschitz:
$d_{\mathcal{H}}(H(N), H(N')) \le d_{\mathcal{N}}(N, N')$. -/
theorem hypernetworkEDist_ofNetwork_le_networkEDist (N N' : Network.{u}) :
    hypernetworkEDist (Hypernetwork.ofNetwork N) (Hypernetwork.ofNetwork N') ≤
      networkEDist N N' := by
  rw [hypernetworkEDist_def, networkEDist_def]; gcongr
  refine le_iInf₂ fun R hR ↦ ?_
  have heq : hypernetworkEDistortion (Hypernetwork.ofNetwork N) (Hypernetwork.ofNetwork N') R R =
      networkEDistortion N N' R := rfl
  exact (iInf₂_le_of_le R hR (iInf₂_le R hR)).trans_eq heq

/-- Real counterpart of `hypernetworkEDist_ofNetwork_le_networkEDist` when finite. -/
theorem hypernetworkDist_ofNetwork_le_networkDist {N N' : Network.{u}}
    (hfin : networkEDist N N' ≠ ⊤) :
    hypernetworkDist (Hypernetwork.ofNetwork N) (Hypernetwork.ofNetwork N') ≤ networkDist N N' :=
  ENNReal.toReal_mono hfin (hypernetworkEDist_ofNetwork_le_networkEDist N N')

/-- First 2-node network from the lower-bound strictness example, with identity kernel. -/
def lowerBoundNetworkLeft : Network.{0} where
  node := Fin 2; kernel i j := if i = j then 1 else 0

/-- Second 2-node network from the lower-bound strictness example, with off-diagonal kernel. -/
def lowerBoundNetworkRight : Network.{0} where
  node := Fin 2; kernel i j := if i = j then 0 else 1

/-- The two 2-node networks have network Gromov–Hausdorff distance `1 / 2`. -/
theorem networkDist_lowerBoundNetwork :
    networkDist lowerBoundNetworkLeft lowerBoundNetworkRight = 1 / 2 := by
  have hdiag : ∀ a b : Fin 2,
      edist (lowerBoundNetworkLeft.kernel a b) (lowerBoundNetworkRight.kernel a b) ≤ 1 :=
    fun a b ↦ by fin_cases a <;> fin_cases b <;>
      simp [lowerBoundNetworkLeft, lowerBoundNetworkRight, edist_dist]
  have hconst : ∀ a b : Fin 2,
      edist (lowerBoundNetworkLeft.kernel a a) (lowerBoundNetworkRight.kernel b b) = 1 :=
    fun a b ↦ by fin_cases a <;> fin_cases b <;>
      simp [lowerBoundNetworkLeft, lowerBoundNetworkRight, edist_dist]
  have hed : networkEDist lowerBoundNetworkLeft lowerBoundNetworkRight = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · let S : Set (lowerBoundNetworkLeft.node × lowerBoundNetworkRight.node) :=
        Set.diagonal (Fin 2)
      have hS : Metric.IsCorrespondence S := Metric.isCorrespondence_diagonal
      have hle : networkEDistortion lowerBoundNetworkLeft lowerBoundNetworkRight S ≤ 1 := by
        rw [networkEDistortion_le_iff]
        rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy; obtain rfl : x = x' := hx; obtain rfl : y = y' := hy
        exact hdiag x y
      exact (networkEDist_le_half_networkEDistortion hS).trans (by gcongr)
    · rw [networkEDist_def]; gcongr; refine le_iInf₂ fun R hR ↦ ?_
      let x₀ : Fin 2 := 0; obtain ⟨y, hy⟩ := hR.1 x₀
      exact (hconst x₀ y).symm.trans_le (edist_kernel_le_networkEDistortion hy hy)
  rw [networkDist_def, hed]; norm_num [ENNReal.toReal_div]

/-- Viewed as hypernetworks, the two 2-node networks have hypernetwork GH distance zero. -/
theorem hypernetworkDist_lowerBoundNetwork :
    hypernetworkDist (Hypernetwork.ofNetwork lowerBoundNetworkLeft)
      (Hypernetwork.ofNetwork lowerBoundNetworkRight) = 0 := by
  have hzero : ∀ a b c : Fin 2, b ≠ c →
      edist ((Hypernetwork.ofNetwork lowerBoundNetworkLeft).kernel a b)
        ((Hypernetwork.ofNetwork lowerBoundNetworkRight).kernel a c) = 0 :=
    fun a b c hbc ↦ by fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp_all [lowerBoundNetworkLeft, lowerBoundNetworkRight]
  have hed : hypernetworkEDist (Hypernetwork.ofNetwork lowerBoundNetworkLeft)
      (Hypernetwork.ofNetwork lowerBoundNetworkRight) = 0 := by
    rw [← nonpos_iff_eq_zero]
    let S : Set ((Hypernetwork.ofNetwork lowerBoundNetworkLeft).node ×
        (Hypernetwork.ofNetwork lowerBoundNetworkRight).node) := Set.diagonal (Fin 2)
    let T0 : Set (Fin 2 × Fin 2) := {p | p.1 ≠ p.2}
    let T : Set ((Hypernetwork.ofNetwork lowerBoundNetworkLeft).edge ×
        (Hypernetwork.ofNetwork lowerBoundNetworkRight).edge) := T0
    have hS : Metric.IsCorrespondence S := Metric.isCorrespondence_diagonal
    have hT0 : Metric.IsCorrespondence T0 := by
      refine ⟨fun x ↦ ⟨1 - x, ?_⟩, fun y ↦ ⟨1 - y, ?_⟩⟩ <;> [fin_cases x; fin_cases y] <;> decide
    have hT : Metric.IsCorrespondence T := hT0
    have hdist : hypernetworkEDistortion (Hypernetwork.ofNetwork lowerBoundNetworkLeft)
        (Hypernetwork.ofNetwork lowerBoundNetworkRight) S T = 0 := by
      rw [← nonpos_iff_eq_zero, hypernetworkEDistortion_le_iff]
      rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy; obtain rfl : x = x' := hx
      exact (hzero x y y' hy).le
    exact (hypernetworkEDist_le_half_hypernetworkEDistortion hS hT).trans (by simp [hdist])
  rw [hypernetworkDist_def, hed, ENNReal.toReal_zero]

end Examples

section MappingFormulation

/-- Extended functional distortion $\mathrm{edis}(\varphi)$ of $\varphi : X \to X'$. -/
noncomputable def networkMapEDis (N N' : Network.{u}) (φ : N.node → N'.node) : ℝ≥0∞ :=
  ⨆ (x : N.node) (y : N.node), edist (N.kernel x y) (N'.kernel (φ x) (φ y))

/-- Extended functional codistortion $\mathrm{ecodis}(\varphi, \varphi')$ for networks. -/
noncomputable def networkMapECodis (N N' : Network.{u})
    (φ : N.node → N'.node) (φ' : N'.node → N.node) : ℝ≥0∞ :=
  ⨆ (x : N.node) (x' : N'.node), edist (N.kernel x (φ' x')) (N'.kernel (φ x) x')

/-- Mapping formulation of extended network Gromov–Hausdorff distance. -/
noncomputable def networkMapEDist (N N' : Network.{u}) : ℝ≥0∞ :=
  (⨅ (φ : N.node → N'.node) (φ' : N'.node → N.node),
    max (max (networkMapEDis N N' φ) (networkMapEDis N' N φ'))
      (max (networkMapECodis N N' φ φ') (networkMapECodis N' N φ' φ))) / 2

/-- Mapping formulation of real network Gromov–Hausdorff distance. -/
noncomputable def networkMapDist (N N' : Network.{u}) : ℝ := (networkMapEDist N N').toReal

theorem networkMapEDis_def (N N' : Network.{u}) (φ : N.node → N'.node) :
    networkMapEDis N N' φ =
      ⨆ (x : N.node) (y : N.node), edist (N.kernel x y) (N'.kernel (φ x) (φ y)) := rfl

theorem networkMapECodis_def (N N' : Network.{u})
    (φ : N.node → N'.node) (φ' : N'.node → N.node) :
    networkMapECodis N N' φ φ' =
      ⨆ (x : N.node) (x' : N'.node), edist (N.kernel x (φ' x')) (N'.kernel (φ x) x') := rfl

theorem networkMapEDist_def (N N' : Network.{u}) :
    networkMapEDist N N' = (⨅ (φ : N.node → N'.node) (φ' : N'.node → N.node),
      max (max (networkMapEDis N N' φ) (networkMapEDis N' N φ'))
        (max (networkMapECodis N N' φ φ') (networkMapECodis N' N φ' φ))) / 2 := rfl

theorem networkMapDist_def (N N' : Network.{u}) :
    networkMapDist N N' = (networkMapEDist N N').toReal := rfl

/-- Equivalence between mapping and correspondence formulations of `networkEDist`. -/
theorem networkMapEDist_eq_networkEDist (N N' : Network.{u}) :
    networkMapEDist N N' = networkEDist N N' := by
  rw [networkMapEDist_def, networkEDist_def]; congr 1
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun R hR ↦ ?_
    let φ : N.node → N'.node := fun x ↦ (hR.1 x).choose
    let φ' : N'.node → N.node := fun x' ↦ (hR.2 x').choose
    have hφ : ∀ x, (x, φ x) ∈ R := fun x ↦ (hR.1 x).choose_spec
    have hφ' : ∀ x', (φ' x', x') ∈ R := fun x' ↦ (hR.2 x').choose_spec
    refine iInf₂_le_of_le φ φ' (max_le (max_le (iSup₂_le fun x y ↦ ?_) (iSup₂_le fun x' y' ↦ ?_))
      (max_le (iSup₂_le fun x x' ↦ ?_) (iSup₂_le fun x' x ↦ ?_)))
    · exact edist_kernel_le_networkEDistortion (hφ x) (hφ y)
    · rw [edist_comm]; exact edist_kernel_le_networkEDistortion (hφ' x') (hφ' y')
    · exact edist_kernel_le_networkEDistortion (hφ x) (hφ' x')
    · rw [edist_comm]; exact edist_kernel_le_networkEDistortion (hφ' x') (hφ x)
  · refine le_iInf₂ fun φ φ' ↦ ?_
    let R := Set.range (fun x ↦ (x, φ x)) ∪ Set.range (fun x' ↦ (φ' x', x'))
    have hR : Metric.IsCorrespondence R :=
      ⟨fun x ↦ ⟨φ x, Or.inl ⟨x, rfl⟩⟩, fun x' ↦ ⟨φ' x', Or.inr ⟨x', rfl⟩⟩⟩
    refine iInf₂_le_of_le R hR (networkEDistortion_le_iff.mpr ?_)
    rintro p (⟨x, rfl⟩ | ⟨x', rfl⟩) q (⟨y, rfl⟩ | ⟨y', rfl⟩)
    · exact (le_iSup₂ (f := fun a b ↦ edist (N.kernel a b) (N'.kernel (φ a) (φ b))) x y).trans
        (le_max_of_le_left (le_max_left _ _))
    · exact (le_iSup₂ (f := fun a b ↦ edist (N.kernel a (φ' b)) (N'.kernel (φ a) b)) x y').trans
        (le_max_of_le_right (le_max_left _ _))
    · rw [edist_comm]
      exact (le_iSup₂ (f := fun a b ↦ edist (N'.kernel a (φ b)) (N.kernel (φ' a) b)) x' y).trans
        (le_max_of_le_right (le_max_right _ _))
    · rw [edist_comm]
      exact (le_iSup₂ (f := fun a b ↦ edist (N'.kernel a b) (N.kernel (φ' a) (φ' b))) x' y').trans
        (le_max_of_le_left (le_max_right _ _))

/-- Real counterpart of `networkMapEDist_eq_networkEDist`. -/
theorem networkMapDist_eq_networkDist (N N' : Network.{u}) :
    networkMapDist N N' = networkDist N N' := by
  rw [networkMapDist_def, networkMapEDist_eq_networkEDist, ← networkDist_def]

/-- Extended functional distortion $\mathrm{edis}(\varphi, \psi)$ for hypernetwork maps. -/
noncomputable def hypernetworkMapEDis (H H' : Hypernetwork.{u})
    (φ : H.node → H'.node) (ψ : H.edge → H'.edge) : ℝ≥0∞ :=
  ⨆ (x : H.node) (y : H.edge), edist (H.kernel x y) (H'.kernel (φ x) (ψ y))

/-- Extended left functional codistortion $\mathrm{ecodis}(\varphi, \psi')$. -/
noncomputable def hypernetworkMapECodisLeft (H H' : Hypernetwork.{u})
    (φ : H.node → H'.node) (ψ' : H'.edge → H.edge) : ℝ≥0∞ :=
  ⨆ (x : H.node) (y' : H'.edge), edist (H.kernel x (ψ' y')) (H'.kernel (φ x) y')

/-- Extended right functional codistortion $\mathrm{ecodis}(\varphi', \psi)$. -/
noncomputable def hypernetworkMapECodisRight (H H' : Hypernetwork.{u})
    (φ' : H'.node → H.node) (ψ : H.edge → H'.edge) : ℝ≥0∞ :=
  ⨆ (x' : H'.node) (y : H.edge), edist (H.kernel (φ' x') y) (H'.kernel x' (ψ y))

/-- Mapping formulation of extended hypernetwork Gromov–Hausdorff distance
$d^{\mathrm{map}}_{\mathcal{H}}(H, H') \in [0, \infty]$. -/
noncomputable def hypernetworkMapEDist (H H' : Hypernetwork.{u}) : ℝ≥0∞ :=
  (⨅ (φ : H.node → H'.node) (ψ : H.edge → H'.edge)
    (φ' : H'.node → H.node) (ψ' : H'.edge → H.edge),
      max (max (hypernetworkMapEDis H H' φ ψ) (hypernetworkMapEDis H' H φ' ψ'))
        (max (hypernetworkMapECodisRight H H' φ' ψ) (hypernetworkMapECodisLeft H H' φ ψ'))) / 2

/-- Mapping formulation of real hypernetwork Gromov–Hausdorff distance
$d^{\mathrm{map}}_{\mathcal{H}}(H, H') \in \mathbb{R}_{\ge 0}$. -/
noncomputable def hypernetworkMapDist (H H' : Hypernetwork.{u}) : ℝ :=
  (hypernetworkMapEDist H H').toReal

theorem hypernetworkMapEDis_def (H H' : Hypernetwork.{u})
    (φ : H.node → H'.node) (ψ : H.edge → H'.edge) :
    hypernetworkMapEDis H H' φ ψ =
      ⨆ (x : H.node) (y : H.edge), edist (H.kernel x y) (H'.kernel (φ x) (ψ y)) := rfl

theorem hypernetworkMapECodisLeft_def (H H' : Hypernetwork.{u})
    (φ : H.node → H'.node) (ψ' : H'.edge → H.edge) :
    hypernetworkMapECodisLeft H H' φ ψ' =
      ⨆ (x : H.node) (y' : H'.edge), edist (H.kernel x (ψ' y')) (H'.kernel (φ x) y') := rfl

theorem hypernetworkMapECodisRight_def (H H' : Hypernetwork.{u})
    (φ' : H'.node → H.node) (ψ : H.edge → H'.edge) :
    hypernetworkMapECodisRight H H' φ' ψ =
      ⨆ (x' : H'.node) (y : H.edge), edist (H.kernel (φ' x') y) (H'.kernel x' (ψ y)) := rfl

/-- Swapping hypernetwork order exchanges right and left extended functional codistortions. -/
theorem hypernetworkMapECodisRight_eq_left (H H' : Hypernetwork.{u})
    (φ' : H'.node → H.node) (ψ : H.edge → H'.edge) :
    hypernetworkMapECodisRight H H' φ' ψ = hypernetworkMapECodisLeft H' H φ' ψ := by
  simp only [hypernetworkMapECodisRight_def, hypernetworkMapECodisLeft_def]
  exact iSup_congr fun _ ↦ iSup_congr fun _ ↦ edist_comm _ _

theorem hypernetworkMapEDist_def (H H' : Hypernetwork.{u}) :
    hypernetworkMapEDist H H' = (⨅ (φ : H.node → H'.node) (ψ : H.edge → H'.edge)
      (φ' : H'.node → H.node) (ψ' : H'.edge → H.edge),
        max (max (hypernetworkMapEDis H H' φ ψ) (hypernetworkMapEDis H' H φ' ψ'))
          (max (hypernetworkMapECodisRight H H' φ' ψ)
            (hypernetworkMapECodisLeft H H' φ ψ'))) / 2 := rfl

theorem hypernetworkMapDist_def (H H' : Hypernetwork.{u}) :
    hypernetworkMapDist H H' = (hypernetworkMapEDist H H').toReal := rfl

/-- Equivalence between the mapping formulation $d^{\mathrm{map}}_{\mathcal{H}}$ and the
correspondence formulation $d_{\mathcal{H}}$ in $[0, \infty]$. -/
theorem hypernetworkMapEDist_eq_hypernetworkEDist (H H' : Hypernetwork.{u}) :
    hypernetworkMapEDist H H' = hypernetworkEDist H H' := by
  rw [hypernetworkMapEDist_def, hypernetworkEDist_def]; congr 1
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun S hS ↦ le_iInf₂ fun T hT ↦ ?_
    let φ : H.node → H'.node := fun x ↦ (hS.1 x).choose
    let φ' : H'.node → H.node := fun x' ↦ (hS.2 x').choose
    let ψ : H.edge → H'.edge := fun y ↦ (hT.1 y).choose
    let ψ' : H'.edge → H.edge := fun y' ↦ (hT.2 y').choose
    have hφ : ∀ x, (x, φ x) ∈ S := fun x ↦ (hS.1 x).choose_spec
    have hφ' : ∀ x', (φ' x', x') ∈ S := fun x' ↦ (hS.2 x').choose_spec
    have hψ : ∀ y, (y, ψ y) ∈ T := fun y ↦ (hT.1 y).choose_spec
    have hψ' : ∀ y', (ψ' y', y') ∈ T := fun y' ↦ (hT.2 y').choose_spec
    refine iInf₂_le_of_le φ ψ (iInf₂_le_of_le φ' ψ'
      (max_le (max_le (iSup₂_le fun x y ↦ ?_) (iSup₂_le fun x' y' ↦ ?_))
        (max_le (iSup₂_le fun x' y ↦ ?_) (iSup₂_le fun x y' ↦ ?_))))
    · exact edist_kernel_le_hypernetworkEDistortion (hφ x) (hψ y)
    · rw [edist_comm]; exact edist_kernel_le_hypernetworkEDistortion (hφ' x') (hψ' y')
    · exact edist_kernel_le_hypernetworkEDistortion (hφ' x') (hψ y)
    · exact edist_kernel_le_hypernetworkEDistortion (hφ x) (hψ' y')
  · refine le_iInf₂ fun φ ψ ↦ le_iInf₂ fun φ' ψ' ↦ ?_
    let S := Set.range (fun x ↦ (x, φ x)) ∪ Set.range (fun x' ↦ (φ' x', x'))
    let T := Set.range (fun y ↦ (y, ψ y)) ∪ Set.range (fun y' ↦ (ψ' y', y'))
    have hS : Metric.IsCorrespondence S :=
      ⟨fun x ↦ ⟨φ x, Or.inl ⟨x, rfl⟩⟩, fun x' ↦ ⟨φ' x', Or.inr ⟨x', rfl⟩⟩⟩
    have hT : Metric.IsCorrespondence T :=
      ⟨fun y ↦ ⟨ψ y, Or.inl ⟨y, rfl⟩⟩, fun y' ↦ ⟨ψ' y', Or.inr ⟨y', rfl⟩⟩⟩
    refine iInf₂_le_of_le S hS (iInf₂_le_of_le T hT (hypernetworkEDistortion_le_iff.mpr ?_))
    rintro p (⟨x, rfl⟩ | ⟨x', rfl⟩) q (⟨y, rfl⟩ | ⟨y', rfl⟩)
    · exact (le_iSup₂ (f := fun a b ↦ edist (H.kernel a b) (H'.kernel (φ a) (ψ b))) x y).trans
        (le_max_of_le_left (le_max_left _ _))
    · exact (le_iSup₂
          (f := fun a b ↦ edist (H.kernel a (ψ' b)) (H'.kernel (φ a) b)) x y').trans
        (le_max_of_le_right (le_max_right _ _))
    · exact (le_iSup₂
          (f := fun a b ↦ edist (H.kernel (φ' a) b) (H'.kernel a (ψ b))) x' y).trans
        (le_max_of_le_right (le_max_left _ _))
    · rw [edist_comm]
      exact (le_iSup₂
          (f := fun a b ↦ edist (H'.kernel a b) (H.kernel (φ' a) (ψ' b))) x' y').trans
        (le_max_of_le_left (le_max_right _ _))

/-- Equivalence between the real mapping formulation and the real correspondence formulation of
hypernetwork Gromov–Hausdorff distance. -/
theorem hypernetworkMapDist_eq_hypernetworkDist (H H' : Hypernetwork.{u}) :
    hypernetworkMapDist H H' = hypernetworkDist H H' := by
  rw [hypernetworkMapDist_def, hypernetworkMapEDist_eq_hypernetworkEDist, ← hypernetworkDist_def]

end MappingFormulation

end Papers.arxiv_2412_02020
