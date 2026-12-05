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

public import Papers.arxiv_2412_02020.Invariants
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityHomology
public import PaperLib.AlgebraicTopology.SimplicialComplex.DowkerTheorem
public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalModule

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Dowker Filtrations and Persistent Homology Stability

Formalizes Section 4.2 of Needham and Semrad, *Stability of Hypergraph Invariants and
Transformations* (`arXiv:2412.02020v1`): the Dowker threshold relation $R_{\delta, H}$, Dowker
node and edge filtered simplicial complexes $\mathfrak{D}^n_{\delta, H}$ and
$\mathfrak{D}^e_{\delta, H}$, degree-$k$ contravariant persistent homology diagrams with field
coefficients, functorial Dowker duality $PH_k(\mathfrak{D}^n_H) \cong PH_k(\mathfrak{D}^e_H)$,
the contravariant contiguity interleaving stability lemma, the repaired stability theorem for
Dowker persistent homology ($d_I \le 2 d_{\mathcal{H}}$), and a sharp factor-of-$2$ counterexample.

## Main declarations

- **Dowker filtrations**: `dowkerRelation`, `dowkerNodeComplex`, `dowkerEdgeComplex`,
  `dowkerNodeComplex_antitone`, `dowkerEdgeComplex_antitone`,
  `dowkerEdgeComplex_eq_dowkerNodeComplex_transpose`, `dowkerNodePersistence`,
  `dowkerEdgePersistence`, `dowkerEdgePersistence_eq_dowkerNodePersistence_transpose`,
  `dowkerNodePersistenceIsoEdge`.
- **Contiguity interleaving stability**: `dowker_contiguity_stability`.
- **Dowker persistence stability**: `realInterleavingDist_dowkerNodePersistence_le`,
  `realInterleavingDist_dowkerEdgePersistence_le`,
  `realInterleavingDist_dowkerNodePersistence_finite_le`,
  `realInterleavingDist_dowkerEdgePersistence_finite_le`,
  `toReal_realInterleavingDist_dowkerNodePersistence_le`,
  `toReal_realInterleavingDist_dowkerEdgePersistence_le`,
  `realInterleavingDist_dowkerNodePersistence_eq_zero_of_weakIso`,
  `realInterleavingDist_dowkerEdgePersistence_eq_zero_of_weakIso`.
- **Factor-of-2 counterexample and sharpness**: `dowkerCounterexampleLeft`,
  `dowkerCounterexampleRight`, `hypernetworkEDist_dowkerCounterexample`,
  `hypernetworkDist_dowkerCounterexample`, `realInterleavingDist_dowkerCounterexample`,
  `not_realInterleavingDist_dowker_le_hypernetworkEDist`,
  `hypernetworkDist_lt_toReal_realInterleavingDist_dowkerCounterexample`.

## Source correspondence

Section 4.2 (`\label{sec:persistent_homology}`) of `main_body.tex`
(`arXiv:2412.02020v1`):
- `\label{def:dowker_filtrations}`, `\label{eqn:relation}`, `\label{eqn:dowkernode}`,
  `\label{eqn:dowkeredge}`: `dowkerRelation`, `dowkerNodeComplex`, `dowkerEdgeComplex`,
  `dowkerNodeComplex_antitone`, `dowkerEdgeComplex_antitone`, `dowkerNodePersistence`,
  `dowkerEdgePersistence`.
- `\label{lemma:contiguity}`: `dowker_contiguity_stability`.
- `\label{thm:dowker}`: `dowkerNodePersistenceIsoEdge`,
  `realInterleavingDist_dowkerNodePersistence_le`,
  `realInterleavingDist_dowkerEdgePersistence_le`,
  `realInterleavingDist_dowkerNodePersistence_finite_le`,
  `realInterleavingDist_dowkerEdgePersistence_finite_le`,
  `toReal_realInterleavingDist_dowkerNodePersistence_le`,
  `toReal_realInterleavingDist_dowkerEdgePersistence_le`.
-/

@[expose] public section

open CategoryTheory PaperLib.CategoryTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2412_02020

universe u v

section DowkerFiltrations

/-- The Dowker threshold relation $R_{\delta, H} = \{(x, y) \mid \omega(x, y) \ge \delta\}$ of a
hypernetwork $H$ at level $\delta \in \mathbb{R}$. -/
def dowkerRelation (H : Hypernetwork.{u}) (δ : ℝ) : Set (H.node × H.edge) :=
  {p | δ ≤ H.kernel p.1 p.2}

/-- Definitional equation for `dowkerRelation`. -/
theorem dowkerRelation_def (H : Hypernetwork.{u}) (δ : ℝ) :
    dowkerRelation H δ = {p | δ ≤ H.kernel p.1 p.2} := rfl

@[simp, grind =]
theorem mem_dowkerRelation_iff {H : Hypernetwork.{u}} {δ : ℝ} {x : H.node} {y : H.edge} :
    (x, y) ∈ dowkerRelation H δ ↔ δ ≤ H.kernel x y := Iff.rfl

/-- Contravariant inclusion of the Dowker threshold relation:
$\delta' \le \delta \implies R_{\delta, H} \subseteq R_{\delta', H}$. -/
theorem dowkerRelation_antitone {H : Hypernetwork.{u}} {δ' δ : ℝ} (h : δ' ≤ δ) :
    dowkerRelation H δ ⊆ dowkerRelation H δ' :=
  fun _ hp ↦ h.trans hp

/-- The Dowker $\delta$-node simplicial complex $\mathfrak{D}^n_{\delta, H}$ on `H.node`, whose
faces are nonempty finite sets $\sigma \subseteq X$ admitting a hyperedge $y \in Y$ with
$\omega(x, y) \ge \delta$ for all $x \in \sigma$. -/
def dowkerNodeComplex (H : Hypernetwork.{u}) (δ : ℝ) : PreAbstractSimplicialComplex H.node where
  faces := {σ : Finset H.node | σ.Nonempty ∧ ∃ y : H.edge, ∀ x ∈ σ, (x, y) ∈ dowkerRelation H δ}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, y, hy⟩
    exact ⟨hσ, fun τ hτσ hτ ↦ ⟨hτ, y, fun x hx ↦ hy x (hτσ hx)⟩⟩

/-- Definitional equation for `dowkerNodeComplex`. -/
theorem dowkerNodeComplex_def (H : Hypernetwork.{u}) (δ : ℝ) :
    (dowkerNodeComplex H δ).faces =
      {σ : Finset H.node | σ.Nonempty ∧ ∃ y : H.edge, ∀ x ∈ σ, (x, y) ∈ dowkerRelation H δ} :=
  rfl

@[simp, grind =]
theorem mem_dowkerNodeComplex_iff {H : Hypernetwork.{u}} {δ : ℝ} {σ : Finset H.node} :
    σ ∈ dowkerNodeComplex H δ ↔
      σ.Nonempty ∧ ∃ y : H.edge, ∀ x ∈ σ, δ ≤ H.kernel x y := Iff.rfl

/-- Contravariant monotonicity of the Dowker node filtration:
$\delta' \le \delta \implies \mathfrak{D}^n_{\delta, H} \le \mathfrak{D}^n_{\delta', H}$. -/
theorem dowkerNodeComplex_antitone (H : Hypernetwork.{u}) :
    ∀ {δ' δ : ℝ}, δ' ≤ δ → dowkerNodeComplex H δ ≤ dowkerNodeComplex H δ' := by
  rintro δ' δ h σ ⟨hσ, y, hy⟩
  exact ⟨hσ, y, fun x hx ↦ h.trans (hy x hx)⟩

/-- The Dowker $\delta$-edge simplicial complex $\mathfrak{D}^e_{\delta, H}$ on `H.edge`, whose
faces are nonempty finite sets $\tau \subseteq Y$ admitting a node $x \in X$ with
$\omega(x, y) \ge \delta$ for all $y \in \tau$. -/
def dowkerEdgeComplex (H : Hypernetwork.{u}) (δ : ℝ) : PreAbstractSimplicialComplex H.edge where
  faces := {τ : Finset H.edge | τ.Nonempty ∧ ∃ x : H.node, ∀ y ∈ τ, (x, y) ∈ dowkerRelation H δ}
  isRelLowerSet_faces := by
    rintro τ ⟨hτ, x, hx⟩
    exact ⟨hτ, fun σ hστ hσ ↦ ⟨hσ, x, fun y hy ↦ hx y (hστ hy)⟩⟩

/-- Definitional equation for `dowkerEdgeComplex`. -/
theorem dowkerEdgeComplex_def (H : Hypernetwork.{u}) (δ : ℝ) :
    (dowkerEdgeComplex H δ).faces =
      {τ : Finset H.edge | τ.Nonempty ∧ ∃ x : H.node, ∀ y ∈ τ, (x, y) ∈ dowkerRelation H δ} :=
  rfl

@[simp, grind =]
theorem mem_dowkerEdgeComplex_iff {H : Hypernetwork.{u}} {δ : ℝ} {τ : Finset H.edge} :
    τ ∈ dowkerEdgeComplex H δ ↔
      τ.Nonempty ∧ ∃ x : H.node, ∀ y ∈ τ, δ ≤ H.kernel x y := Iff.rfl

/-- Contravariant monotonicity of the Dowker edge filtration:
$\delta' \le \delta \implies \mathfrak{D}^e_{\delta, H} \le \mathfrak{D}^e_{\delta', H}$. -/
theorem dowkerEdgeComplex_antitone (H : Hypernetwork.{u}) :
    ∀ {δ' δ : ℝ}, δ' ≤ δ → dowkerEdgeComplex H δ ≤ dowkerEdgeComplex H δ' := by
  rintro δ' δ h τ ⟨hτ, x, hx⟩
  exact ⟨hτ, x, fun y hy ↦ h.trans (hx y hy)⟩

/-- Node/edge Dowker duality: the Dowker edge complex of $H$ equals the Dowker node complex of
the transposed hypernetwork $H^{\top}$. -/
theorem dowkerEdgeComplex_eq_dowkerNodeComplex_transpose (H : Hypernetwork.{u}) (δ : ℝ) :
    dowkerEdgeComplex H δ = dowkerNodeComplex H.transpose δ := rfl

/-- Identification of `dowkerNodeComplex H δ` with the left Dowker precomplex of
`dowkerRelation H δ`. -/
theorem dowkerNodeComplex_eq_dowkerLeft (H : Hypernetwork.{u}) (δ : ℝ) :
    dowkerNodeComplex H δ = PreAbstractSimplicialComplex.dowkerLeft (dowkerRelation H δ) := rfl

/-- Identification of `dowkerEdgeComplex H δ` with the right Dowker precomplex of
`dowkerRelation H δ`. -/
theorem dowkerEdgeComplex_eq_dowkerRight (H : Hypernetwork.{u}) (δ : ℝ) :
    dowkerEdgeComplex H δ = PreAbstractSimplicialComplex.dowkerRight (dowkerRelation H δ) := rfl

/-- Degree-$k$ Dowker node persistent homology diagram $PH_k(\mathfrak{D}^n_H)$ over a field
`𝔽`, realized covariantly at parameter $t \in \mathbb{R}$ via $\mathfrak{D}^n_{-t, H}$. -/
noncomputable def dowkerNodePersistence (𝔽 : Type v) [Field 𝔽] (H : Hypernetwork.{u}) (k : ℕ) :
    Preorder.Diagram ℝ (ModuleCat.{max u v} 𝔽) :=
  PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram 𝔽
    (dowkerNodeComplex_antitone H) k

/-- Definitional equation for `dowkerNodePersistence`. -/
theorem dowkerNodePersistence_def (𝔽 : Type v) [Field 𝔽] (H : Hypernetwork.{u}) (k : ℕ) :
    dowkerNodePersistence 𝔽 H k =
      PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram 𝔽
        (dowkerNodeComplex_antitone H) k := rfl

/-- Degree-$k$ Dowker edge persistent homology diagram $PH_k(\mathfrak{D}^e_H)$ over a field
`𝔽`, realized covariantly at parameter $t \in \mathbb{R}$ via $\mathfrak{D}^e_{-t, H}$. -/
noncomputable def dowkerEdgePersistence (𝔽 : Type v) [Field 𝔽] (H : Hypernetwork.{u}) (k : ℕ) :
    Preorder.Diagram ℝ (ModuleCat.{max u v} 𝔽) :=
  PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram 𝔽
    (dowkerEdgeComplex_antitone H) k

/-- Definitional equation for `dowkerEdgePersistence`. -/
theorem dowkerEdgePersistence_def (𝔽 : Type v) [Field 𝔽] (H : Hypernetwork.{u}) (k : ℕ) :
    dowkerEdgePersistence 𝔽 H k =
      PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram 𝔽
        (dowkerEdgeComplex_antitone H) k := rfl

/-- Duality between Dowker edge persistence of $H$ and Dowker node persistence of $H^{\top}$. -/
theorem dowkerEdgePersistence_eq_dowkerNodePersistence_transpose
    (𝔽 : Type v) [Field 𝔽] (H : Hypernetwork.{u}) (k : ℕ) :
    dowkerEdgePersistence 𝔽 H k = dowkerNodePersistence 𝔽 H.transpose k := rfl

/-- **Functorial Dowker Persistence Duality**: for every hypernetwork $H$, field $\mathbb{F}$,
and degree $k \in \mathbb{N}$, the degree-$k$ Dowker node and edge persistent homology diagrams
are naturally isomorphic: $PH_k(\mathfrak{D}^n_H) \cong PH_k(\mathfrak{D}^e_H)$. -/
noncomputable def dowkerNodePersistenceIsoEdge
    (𝔽 : Type v) [Field 𝔽] (H : Hypernetwork.{u}) (k : ℕ) :
    dowkerNodePersistence 𝔽 H k ≅ dowkerEdgePersistence 𝔽 H k :=
  PreAbstractSimplicialComplex.dowkerLeftAntitoneDiagramIsoDowkerRight 𝔽
    (F := dowkerRelation H) (fun {_δ' _δ} h ↦ dowkerRelation_antitone h) k

end DowkerFiltrations

section StabilityLemma

/-- **Contiguity Interleaving Stability Lemma**: contravariantly filtered simplicial complexes
admitting $\eta$-shifted families of simplicial maps whose naturality squares and two-step round
trips commute up to simplicial contiguity have degree-$k$ persistent homology interleaving distance
at most $\eta$. -/
theorem dowker_contiguity_stability
    (𝔽 : Type v) [Field 𝔽] {V W : Type u} [DecidableEq V] [DecidableEq W]
    {F : ℝ → PreAbstractSimplicialComplex V} (hF : ∀ {δ' δ : ℝ}, δ' ≤ δ → F δ ≤ F δ')
    {G : ℝ → PreAbstractSimplicialComplex W} (hG : ∀ {δ' δ : ℝ}, δ' ≤ δ → G δ ≤ G δ')
    (k : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (φ : ∀ δ : ℝ, PreAbstractSimplicialComplex.SimplicialMap (F δ) (G (δ - η)))
    (ψ : ∀ δ : ℝ, PreAbstractSimplicialComplex.SimplicialMap (G δ) (F (δ - η)))
    (hφ : ∀ {δ' δ : ℝ} (h : δ' ≤ δ), PreAbstractSimplicialComplex.AreContiguous
      ((PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (hG (sub_le_sub_right h η))).comp (φ δ))
      ((φ δ').comp (PreAbstractSimplicialComplex.SimplicialMap.inclusion (hF h))))
    (hψ : ∀ {δ' δ : ℝ} (h : δ' ≤ δ), PreAbstractSimplicialComplex.AreContiguous
      ((PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (hF (sub_le_sub_right h η))).comp (ψ δ))
      ((ψ δ').comp (PreAbstractSimplicialComplex.SimplicialMap.inclusion (hG h))))
    (hψφ : ∀ δ : ℝ, PreAbstractSimplicialComplex.AreContiguous ((ψ (δ - η)).comp (φ δ))
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (hF ((sub_le_self _ hη).trans (sub_le_self _ hη)))))
    (hφψ : ∀ δ : ℝ, PreAbstractSimplicialComplex.AreContiguous ((φ (δ - η)).comp (ψ δ))
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (hG ((sub_le_self _ hη).trans (sub_le_self _ hη))))) :
    realInterleavingDist
      (PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram 𝔽 hF k)
      (PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram 𝔽 hG k) ≤
        ENNReal.ofReal η :=
  open PreAbstractSimplicialComplex in
  realInterleavingDist_contravariantPrecomplexHomologyDiagram_le_of_contiguity
    𝔽 hF hG k hη φ ψ hφ hψ hψφ hφψ

end StabilityLemma

section DowkerStabilityTheorem

private lemma abs_sub_le_of_edist_le {a b r : ℝ} (hr : 0 ≤ r)
    (h : edist a b ≤ ENNReal.ofReal r) : |a - b| ≤ r := by
  rwa [edist_dist, Real.dist_eq, ENNReal.ofReal_le_ofReal_iff hr] at h

private noncomputable def dowkerShiftMap {H H' : Hypernetwork.{u}}
    [DecidableEq H'.node]
    (φ : H.node → H'.node) (ψ : H.edge → H'.edge) {r : ℝ}
    (hdis : ∀ x y, H.kernel x y - r ≤ H'.kernel (φ x) (ψ y)) (δ : ℝ) :
    PreAbstractSimplicialComplex.SimplicialMap
      (dowkerNodeComplex H δ) (dowkerNodeComplex H' (δ - r)) where
  toFun := φ
  map_face' := by
    rintro σ ⟨hσ, y, hy⟩
    refine ⟨hσ.image φ, ψ y, ?_⟩
    intro x' hx'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hx'
    exact (sub_le_sub_right (hy x hx) r).trans (hdis x y)

private lemma realInterleavingDist_dowkerNodePersistence_le_of_maps
    (𝔽 : Type v) [Field 𝔽] {H H' : Hypernetwork.{u}} (k : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (φ : H.node → H'.node) (ψ : H.edge → H'.edge)
    (φ' : H'.node → H.node) (ψ' : H'.edge → H.edge)
    (hdis1 : hypernetworkMapEDis H H' φ ψ ≤ ENNReal.ofReal r)
    (hdis2 : hypernetworkMapEDis H' H φ' ψ' ≤ ENNReal.ofReal r)
    (hcodR : hypernetworkMapECodisRight H H' φ' ψ ≤ ENNReal.ofReal r)
    (hcodL : hypernetworkMapECodisLeft H H' φ ψ' ≤ ENNReal.ofReal r) :
    realInterleavingDist (dowkerNodePersistence 𝔽 H k) (dowkerNodePersistence 𝔽 H' k) ≤
      ENNReal.ofReal r := by
  classical
  rw [hypernetworkMapEDis_def] at hdis1 hdis2
  rw [hypernetworkMapECodisRight_def] at hcodR
  rw [hypernetworkMapECodisLeft_def] at hcodL
  have h1 : ∀ x y, H.kernel x y - r ≤ H'.kernel (φ x) (ψ y) := fun x y ↦ by
    have hle := abs_sub_le_of_edist_le hr
      ((le_iSup₂ (f := fun a b ↦ edist (H.kernel a b) (H'.kernel (φ a) (ψ b))) x y).trans hdis1)
    linarith [(abs_sub_le_iff.mp hle).1]
  have h2 : ∀ x' y', H'.kernel x' y' - r ≤ H.kernel (φ' x') (ψ' y') := fun x' y' ↦ by
    have hle := abs_sub_le_of_edist_le hr
      ((le_iSup₂ (f := fun a b ↦ edist (H'.kernel a b) (H.kernel (φ' a) (ψ' b))) x' y').trans
        hdis2)
    linarith [(abs_sub_le_iff.mp hle).1]
  have hR : ∀ x' y, H'.kernel x' (ψ y) - r ≤ H.kernel (φ' x') y := fun x' y ↦ by
    have hle := abs_sub_le_of_edist_le hr
      ((le_iSup₂ (f := fun a b ↦ edist (H.kernel (φ' a) b) (H'.kernel a (ψ b))) x' y).trans
        hcodR)
    linarith [(abs_sub_le_iff.mp hle).2]
  have hL : ∀ x y', H.kernel x (ψ' y') - r ≤ H'.kernel (φ x) y' := fun x y' ↦ by
    have hle := abs_sub_le_of_edist_le hr
      ((le_iSup₂ (f := fun (a : H.node) (b : H'.edge) ↦
        edist (H.kernel a (ψ' b)) (H'.kernel (φ a) b)) x y').trans hcodL)
    linarith [(abs_sub_le_iff.mp hle).1]
  let Φ := fun δ ↦ dowkerShiftMap φ ψ h1 δ
  let Ψ := fun δ ↦ dowkerShiftMap φ' ψ' h2 δ
  refine dowker_contiguity_stability 𝔽
    (dowkerNodeComplex_antitone H) (dowkerNodeComplex_antitone H') k hr Φ Ψ
    (fun {_ _} _ ↦ PreAbstractSimplicialComplex.AreContiguous.of_eqOn fun _ _ ↦ by
      simp [Φ, dowkerShiftMap])
    (fun {_ _} _ ↦ PreAbstractSimplicialComplex.AreContiguous.of_eqOn fun _ _ ↦ by
      simp [Ψ, dowkerShiftMap])
    (fun δ σ ⟨hσ, y, hy⟩ ↦ ?_) (fun δ σ' ⟨hσ', y', hy'⟩ ↦ ?_)
  · rw [mem_dowkerNodeComplex_iff]
    refine ⟨(hσ.image _).mono Finset.subset_union_left, y, ?_⟩
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have hx' := hy x hx
      rw [mem_dowkerRelation_iff] at hx'
      have ha := h1 x y
      have hb := hR (φ x) y
      simp only [Φ, Ψ, dowkerShiftMap, PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
        PreAbstractSimplicialComplex.SimplicialMap.coe_mk, Function.comp_apply]
      linarith
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have hx' := hy x hx
      rw [mem_dowkerRelation_iff] at hx'
      simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion, id_eq]
      linarith
  · rw [mem_dowkerNodeComplex_iff]
    refine ⟨(hσ'.image _).mono Finset.subset_union_left, y', ?_⟩
    intro z' hz'
    rcases Finset.mem_union.mp hz' with hz' | hz'
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hz'
      have hx'' := hy' x' hx'
      rw [mem_dowkerRelation_iff] at hx''
      have ha := h2 x' y'
      have hb := hL (φ' x') y'
      simp only [Φ, Ψ, dowkerShiftMap, PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
        PreAbstractSimplicialComplex.SimplicialMap.coe_mk, Function.comp_apply]
      linarith
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hz'
      have hx'' := hy' x' hx'
      rw [mem_dowkerRelation_iff] at hx''
      simp only [PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion, id_eq]
      linarith

private lemma ennreal_eq_zero_or_pos_of_ne_top {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    ∀ ε : ℝ, 0 < ε → x < ENNReal.ofReal (x.toReal + ε) := fun ε hε ↦ by
  have hlt : x.toReal < x.toReal + ε := lt_add_of_pos_right x.toReal hε
  calc
    x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx).symm
    _ < ENNReal.ofReal (x.toReal + ε) :=
      (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)).mpr hlt

/-- **Stability of Dowker Node Persistent Homology**: for arbitrary hypernetworks $H, H'$ and any
degree $k \in \mathbb{N}$,
$d_I(PH_k(\mathfrak{D}^n_H), PH_k(\mathfrak{D}^n_{H'})) \le 2\,d_{\mathcal{H}}(H, H')$. -/
theorem realInterleavingDist_dowkerNodePersistence_le
    (𝔽 : Type v) [Field 𝔽] (H H' : Hypernetwork.{u}) (k : ℕ) :
    realInterleavingDist (dowkerNodePersistence 𝔽 H k) (dowkerNodePersistence 𝔽 H' k) ≤
      2 * hypernetworkEDist H H' := by
  by_cases htop : hypernetworkEDist H H' = ⊤
  · rw [htop, mul_comm, ENNReal.top_mul two_ne_zero]; exact le_top
  · have h2top : 2 * hypernetworkEDist H H' ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top htop
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let r : ℝ := (2 * hypernetworkEDist H H').toReal + (ε : ℝ)
    have hr : 0 ≤ r := add_nonneg ENNReal.toReal_nonneg hε'.le
    have hlt_two : 2 * hypernetworkEDist H H' < ENNReal.ofReal r :=
      ennreal_eq_zero_or_pos_of_ne_top h2top (ε : ℝ) hε'
    have hlt : hypernetworkMapEDist H H' < ENNReal.ofReal r / 2 := by
      rw [hypernetworkMapEDist_eq_hypernetworkEDist]
      exact (ENNReal.lt_div_iff_mul_lt (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).mpr
        (by simpa [mul_comm] using hlt_two)
    rw [hypernetworkMapEDist_def] at hlt
    have hlt_inf :
        (⨅ (φ : H.node → H'.node) (ψ : H.edge → H'.edge)
          (φ' : H'.node → H.node) (ψ' : H'.edge → H.edge),
            max (max (hypernetworkMapEDis H H' φ ψ) (hypernetworkMapEDis H' H φ' ψ'))
              (max (hypernetworkMapECodisRight H H' φ' ψ)
                (hypernetworkMapECodisLeft H H' φ ψ'))) < ENNReal.ofReal r := by
      by_contra hge
      rw [not_lt] at hge
      exact not_le_of_gt hlt (ENNReal.div_le_div_right hge 2)
    rw [iInf_lt_iff] at hlt_inf; obtain ⟨φ, hlt_inf⟩ := hlt_inf
    rw [iInf_lt_iff] at hlt_inf; obtain ⟨ψ, hlt_inf⟩ := hlt_inf
    rw [iInf_lt_iff] at hlt_inf; obtain ⟨φ', hlt_inf⟩ := hlt_inf
    rw [iInf_lt_iff] at hlt_inf; obtain ⟨ψ', hmax⟩ := hlt_inf
    have hle := hmax.le
    have hdis1 : hypernetworkMapEDis H H' φ ψ ≤ ENNReal.ofReal r :=
      (le_max_left _ _).trans ((le_max_left _ _).trans hle)
    have hdis2 : hypernetworkMapEDis H' H φ' ψ' ≤ ENNReal.ofReal r :=
      (le_max_right _ _).trans ((le_max_left _ _).trans hle)
    have hcodR : hypernetworkMapECodisRight H H' φ' ψ ≤ ENNReal.ofReal r :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hle)
    have hcodL : hypernetworkMapECodisLeft H H' φ ψ' ≤ ENNReal.ofReal r :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hle)
    have hdist_le := realInterleavingDist_dowkerNodePersistence_le_of_maps 𝔽 k hr φ ψ φ' ψ'
      hdis1 hdis2 hcodR hcodL
    refine hdist_le.trans ?_
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε'.le, ENNReal.ofReal_toReal h2top,
      ENNReal.ofReal_coe_nnreal]

/-- **Stability of Dowker Edge Persistent Homology**: for arbitrary hypernetworks $H, H'$ and any
degree $k \in \mathbb{N}$,
$d_I(PH_k(\mathfrak{D}^e_H), PH_k(\mathfrak{D}^e_{H'})) \le 2\,d_{\mathcal{H}}(H, H')$. -/
theorem realInterleavingDist_dowkerEdgePersistence_le
    (𝔽 : Type v) [Field 𝔽] (H H' : Hypernetwork.{u}) (k : ℕ) :
    realInterleavingDist (dowkerEdgePersistence 𝔽 H k) (dowkerEdgePersistence 𝔽 H' k) ≤
      2 * hypernetworkEDist H H' := by
  rw [dowkerEdgePersistence_eq_dowkerNodePersistence_transpose,
    dowkerEdgePersistence_eq_dowkerNodePersistence_transpose, ← hypernetworkEDist_transpose H H']
  exact realInterleavingDist_dowkerNodePersistence_le 𝔽 H.transpose H'.transpose k

/-- Finite-hypernetwork formulation of Dowker node persistent homology stability. -/
theorem realInterleavingDist_dowkerNodePersistence_finite_le
    (𝔽 : Type v) [Field 𝔽] (H H' : FiniteHypernetwork.{u}) (k : ℕ) :
    realInterleavingDist (dowkerNodePersistence 𝔽 H.toHypernetwork k)
        (dowkerNodePersistence 𝔽 H'.toHypernetwork k) ≤
      2 * hypernetworkEDist H.toHypernetwork H'.toHypernetwork :=
  realInterleavingDist_dowkerNodePersistence_le 𝔽 H.toHypernetwork H'.toHypernetwork k

/-- Finite-hypernetwork formulation of Dowker edge persistent homology stability. -/
theorem realInterleavingDist_dowkerEdgePersistence_finite_le
    (𝔽 : Type v) [Field 𝔽] (H H' : FiniteHypernetwork.{u}) (k : ℕ) :
    realInterleavingDist (dowkerEdgePersistence 𝔽 H.toHypernetwork k)
        (dowkerEdgePersistence 𝔽 H'.toHypernetwork k) ≤
      2 * hypernetworkEDist H.toHypernetwork H'.toHypernetwork :=
  realInterleavingDist_dowkerEdgePersistence_le 𝔽 H.toHypernetwork H'.toHypernetwork k

/-- Real-valued Dowker node stability when `hypernetworkEDist H H' ≠ ⊤`. -/
theorem toReal_realInterleavingDist_dowkerNodePersistence_le
    (𝔽 : Type v) [Field 𝔽] {H H' : Hypernetwork.{u}} (k : ℕ)
    (hfin : hypernetworkEDist H H' ≠ ⊤) :
    (realInterleavingDist (dowkerNodePersistence 𝔽 H k) (dowkerNodePersistence 𝔽 H' k)).toReal ≤
      2 * hypernetworkDist H H' := by
  have h2 : 2 * hypernetworkEDist H H' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin
  have hle := ENNReal.toReal_mono h2 (realInterleavingDist_dowkerNodePersistence_le 𝔽 H H' k)
  simpa [hypernetworkDist_def, ENNReal.toReal_mul] using hle

/-- Real-valued Dowker edge stability when `hypernetworkEDist H H' ≠ ⊤`. -/
theorem toReal_realInterleavingDist_dowkerEdgePersistence_le
    (𝔽 : Type v) [Field 𝔽] {H H' : Hypernetwork.{u}} (k : ℕ)
    (hfin : hypernetworkEDist H H' ≠ ⊤) :
    (realInterleavingDist (dowkerEdgePersistence 𝔽 H k) (dowkerEdgePersistence 𝔽 H' k)).toReal ≤
      2 * hypernetworkDist H H' := by
  have h2 : 2 * hypernetworkEDist H H' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hfin
  have hle := ENNReal.toReal_mono h2 (realInterleavingDist_dowkerEdgePersistence_le 𝔽 H H' k)
  simpa [hypernetworkDist_def, ENNReal.toReal_mul] using hle

/-- Real-valued Dowker node stability for finite nonempty hypernetworks (`∈ \mathcal{FH}`). -/
theorem toReal_realInterleavingDist_dowkerNodePersistence_finite_le
    (𝔽 : Type v) [Field 𝔽] (H H' : FiniteHypernetwork.{u})
    [Nonempty H.node] [Nonempty H.edge] [Nonempty H'.node] [Nonempty H'.edge] (k : ℕ) :
    (realInterleavingDist (dowkerNodePersistence 𝔽 H.toHypernetwork k)
        (dowkerNodePersistence 𝔽 H'.toHypernetwork k)).toReal ≤
      2 * hypernetworkDist H.toHypernetwork H'.toHypernetwork :=
  toReal_realInterleavingDist_dowkerNodePersistence_le 𝔽 k
    (hypernetworkEDist_ne_top_of_isBounded H.isBounded H'.isBounded
      (iff_of_true ‹_› ‹_›) (iff_of_true ‹_› ‹_›))

/-- Real-valued Dowker edge stability for finite nonempty hypernetworks (`∈ \mathcal{FH}`). -/
theorem toReal_realInterleavingDist_dowkerEdgePersistence_finite_le
    (𝔽 : Type v) [Field 𝔽] (H H' : FiniteHypernetwork.{u})
    [Nonempty H.node] [Nonempty H.edge] [Nonempty H'.node] [Nonempty H'.edge] (k : ℕ) :
    (realInterleavingDist (dowkerEdgePersistence 𝔽 H.toHypernetwork k)
        (dowkerEdgePersistence 𝔽 H'.toHypernetwork k)).toReal ≤
      2 * hypernetworkDist H.toHypernetwork H'.toHypernetwork :=
  toReal_realInterleavingDist_dowkerEdgePersistence_le 𝔽 k
    (hypernetworkEDist_ne_top_of_isBounded H.isBounded H'.isBounded
      (iff_of_true ‹_› ‹_›) (iff_of_true ‹_› ‹_›))

/-- Weakly isomorphic hypernetworks have zero interleaving distance between their Dowker node
persistent homology diagrams. -/
theorem realInterleavingDist_dowkerNodePersistence_eq_zero_of_weakIso
    (𝔽 : Type v) [Field 𝔽] {H H' : Hypernetwork.{u}} (h : H.WeakIso H') (k : ℕ) :
    realInterleavingDist (dowkerNodePersistence 𝔽 H k) (dowkerNodePersistence 𝔽 H' k) = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hed : hypernetworkEDist H H' = 0 := hypernetworkEDist_eq_zero_iff_weakIso.mpr h
  simpa [hed] using realInterleavingDist_dowkerNodePersistence_le 𝔽 H H' k

/-- Weakly isomorphic hypernetworks have zero interleaving distance between their Dowker edge
persistent homology diagrams. -/
theorem realInterleavingDist_dowkerEdgePersistence_eq_zero_of_weakIso
    (𝔽 : Type v) [Field 𝔽] {H H' : Hypernetwork.{u}} (h : H.WeakIso H') (k : ℕ) :
    realInterleavingDist (dowkerEdgePersistence 𝔽 H k) (dowkerEdgePersistence 𝔽 H' k) = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hed : hypernetworkEDist H H' = 0 := hypernetworkEDist_eq_zero_iff_weakIso.mpr h
  simpa [hed] using realInterleavingDist_dowkerEdgePersistence_le 𝔽 H H' k

end DowkerStabilityTheorem

section FactorTwoCounterexample

/-- First 1-node, 1-edge hypernetwork in the factor-of-2 counterexample, with constant kernel
`0`. -/
def dowkerCounterexampleLeft : FiniteHypernetwork.{0} where
  node := Fin 1
  edge := Fin 1
  kernel _ _ := 0

/-- Second 1-node, 1-edge hypernetwork in the factor-of-2 counterexample, with constant kernel
`1`. -/
def dowkerCounterexampleRight : FiniteHypernetwork.{0} where
  node := Fin 1
  edge := Fin 1
  kernel _ _ := 1

/-- The counterexample hypernetworks have extended hypernetwork GH distance `1 / 2`. -/
theorem hypernetworkEDist_dowkerCounterexample :
    hypernetworkEDist dowkerCounterexampleLeft.toHypernetwork
      dowkerCounterexampleRight.toHypernetwork = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · let S : Set (dowkerCounterexampleLeft.node × dowkerCounterexampleRight.node) := Set.univ
    let T : Set (dowkerCounterexampleLeft.edge × dowkerCounterexampleRight.edge) := Set.univ
    have hS : Metric.IsCorrespondence S :=
      ⟨fun _ ↦ ⟨(0 : Fin 1), trivial⟩, fun _ ↦ ⟨(0 : Fin 1), trivial⟩⟩
    have hT : Metric.IsCorrespondence T :=
      ⟨fun _ ↦ ⟨(0 : Fin 1), trivial⟩, fun _ ↦ ⟨(0 : Fin 1), trivial⟩⟩
    have hdist : hypernetworkEDistortion dowkerCounterexampleLeft.toHypernetwork
        dowkerCounterexampleRight.toHypernetwork S T ≤ 1 := by
      rw [hypernetworkEDistortion_le_iff]
      rintro ⟨_, _⟩ - ⟨_, _⟩ -
      simp [dowkerCounterexampleLeft, dowkerCounterexampleRight, edist_dist]
    exact (hypernetworkEDist_le_half_hypernetworkEDistortion hS hT).trans (by gcongr)
  · rw [hypernetworkEDist_def]
    gcongr
    refine le_iInf₂ fun S hS ↦ le_iInf₂ fun T hT ↦ ?_
    obtain ⟨x', hx'⟩ := hS.1 (0 : Fin 1)
    obtain ⟨y', hy'⟩ := hT.1 (0 : Fin 1)
    have he := edist_kernel_le_hypernetworkEDistortion
      (H := dowkerCounterexampleLeft.toHypernetwork)
      (H' := dowkerCounterexampleRight.toHypernetwork) hx' hy'
    simpa [dowkerCounterexampleLeft, dowkerCounterexampleRight, edist_dist] using he

/-- The counterexample hypernetworks have real hypernetwork GH distance `1 / 2`. -/
theorem hypernetworkDist_dowkerCounterexample :
    hypernetworkDist dowkerCounterexampleLeft.toHypernetwork
      dowkerCounterexampleRight.toHypernetwork = 1 / 2 := by
  rw [hypernetworkDist_def, hypernetworkEDist_dowkerCounterexample]
  norm_num [ENNReal.toReal_div]

private lemma dowkerNodeComplex_counterexampleLeft (δ : ℝ) :
    dowkerNodeComplex dowkerCounterexampleLeft.toHypernetwork δ =
      if δ ≤ 0 then (⊤ : PreAbstractSimplicialComplex (Fin 1)) else ⊥ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_dowkerNodeComplex_iff]
  split_ifs with h
  · exact ⟨fun hσ ↦ hσ.1, fun hσ ↦ ⟨hσ, (0 : Fin 1), fun _ _ ↦ h⟩⟩
  · exact ⟨fun ⟨⟨x, hx⟩, _, hy⟩ ↦ h (hy x hx), False.elim⟩

private lemma dowkerNodeComplex_counterexampleRight (δ : ℝ) :
    dowkerNodeComplex dowkerCounterexampleRight.toHypernetwork δ =
      if δ ≤ 1 then (⊤ : PreAbstractSimplicialComplex (Fin 1)) else ⊥ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_dowkerNodeComplex_iff]
  split_ifs with h
  · exact ⟨fun hσ ↦ hσ.1, fun hσ ↦ ⟨hσ, (0 : Fin 1), fun _ _ ↦ h⟩⟩
  · exact ⟨fun ⟨⟨x, hx⟩, _, hy⟩ ↦ h (hy x hx), False.elim⟩

private lemma subsingleton_precomplexHomology_bot
    (R : Type v) [Ring R] {V : Type u} [LinearOrder V] (k : ℕ) :
    Subsingleton (PreAbstractSimplicialComplex.precomplexHomology R
      (⊥ : PreAbstractSimplicialComplex V) k) := by
  rw [PreAbstractSimplicialComplex.precomplexHomology_def]
  let K : PreAbstractSimplicialComplex V := ⊥
  let C := TauCeti.orderedSimplicialChainComplex K.vertexComplex R
  let S := C.sc k
  have hcell : IsEmpty (AbstractSimplicialComplex.RealizationCell K.vertexComplex k) := ⟨fun c ↦ by
    have hcard : 0 < c.1.1.card := by rw [c.2]; omega
    obtain ⟨v, _⟩ := Finset.card_pos.mp hcard
    exact v.2⟩
  have hX₂ : Subsingleton S.X₂ := by
    let e : S.X₂ ≃ TauCeti.OrderedSimplicialChain K.vertexComplex R k :=
      (CategoryTheory.eqToIso (TauCeti.orderedSimplicialChainComplex_X R k)).toLinearEquiv.toEquiv
    exact e.subsingleton
  have hH : Subsingleton S.moduleCatLeftHomologyData.H := by
    change Subsingleton (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
    infer_instance
  exact S.moduleCatHomologyIso.toLinearEquiv.toEquiv.subsingleton

private lemma subsingleton_precomplexHomologyOrderFree_bot
    (R : Type v) [Ring R] {V : Type u} (k : ℕ) :
    Subsingleton (PreAbstractSimplicialComplex.precomplexHomologyOrderFree R
      (⊥ : PreAbstractSimplicialComplex V) k) := by
  rw [PreAbstractSimplicialComplex.precomplexHomologyOrderFree_def]
  exact @subsingleton_precomplexHomology_bot R _ V
    (PreAbstractSimplicialComplex.wellOrderLinearOrder V) k

private lemma nontrivial_precomplexHomology_top_unique_zero
    {V : Type u} [LinearOrder V] [Unique V] (R : Type v) [Ring R] [Nontrivial R] :
    Nontrivial (PreAbstractSimplicialComplex.precomplexHomology R
      (⊤ : PreAbstractSimplicialComplex V) 0) := by
  rw [PreAbstractSimplicialComplex.precomplexHomology_def]
  let C := TauCeti.orderedSimplicialChainComplex
    (⊤ : PreAbstractSimplicialComplex V).vertexComplex R
  let S := C.sc 0
  let eH : C.homology 0 ≃ₗ[R] S.moduleCatLeftHomologyData.H := S.moduleCatHomologyIso.toLinearEquiv
  have hcell1 : IsEmpty (AbstractSimplicialComplex.RealizationCell
      (⊤ : PreAbstractSimplicialComplex V).vertexComplex 1) := ⟨fun c ↦ by
    have hcard_le : c.1.1.card ≤ 1 := Finset.card_le_one.mpr fun a _ b _ ↦ Subsingleton.elim a b
    have hcard_eq : c.1.1.card = 2 := c.2
    omega⟩
  have hX₁ : Subsingleton S.X₁ := by
    have hprev : (ComplexShape.down ℕ).prev 0 = 1 := by simp
    change Subsingleton (C.X ((ComplexShape.down ℕ).prev 0))
    rw [hprev]
    let e : C.X 1 ≃ TauCeti.OrderedSimplicialChain
        (⊤ : PreAbstractSimplicialComplex V).vertexComplex R 1 :=
      (CategoryTheory.eqToIso (TauCeti.orderedSimplicialChainComplex_X R 1)).toLinearEquiv.toEquiv
    exact e.subsingleton
  have hrange : LinearMap.range S.moduleCatToCycles = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero, Submodule.mem_bot]
  have hker : LinearMap.ker S.g.hom = ⊤ := by
    have hg0 : S.g = 0 := by
      change C.d 0 ((ComplexShape.down ℕ).next 0) = 0
      exact C.shape 0 _ (by simp [ComplexShape.down_Rel])
    ext x
    simp [hg0]
  let eQ : S.moduleCatLeftHomologyData.H ≃ₗ[R] LinearMap.ker S.g.hom :=
    Submodule.quotEquivOfEqBot _ hrange
  let eK : LinearMap.ker S.g.hom ≃ₗ[R] S.X₂ := LinearEquiv.ofTop _ hker
  let eX₂ : S.X₂ ≃ₗ[R] TauCeti.OrderedSimplicialChain
      (⊤ : PreAbstractSimplicialComplex V).vertexComplex R 0 :=
    (CategoryTheory.eqToIso (TauCeti.orderedSimplicialChainComplex_X R 0)).toLinearEquiv
  let eTot : C.homology 0 ≃ₗ[R] TauCeti.OrderedSimplicialChain
      (⊤ : PreAbstractSimplicialComplex V).vertexComplex R 0 :=
    ((eH.trans eQ).trans eK).trans eX₂
  have hv0 : (default : V) ∈ (⊤ : PreAbstractSimplicialComplex V).vertices :=
    Finset.singleton_nonempty (default : V)
  let c₀ : AbstractSimplicialComplex.RealizationCell
      (⊤ : PreAbstractSimplicialComplex V).vertexComplex 0 :=
    AbstractSimplicialComplex.RealizationCell.vertex
      (⊤ : PreAbstractSimplicialComplex V).vertexComplex ⟨default, hv0⟩
  have hne : (Finsupp.single c₀ (1 : R) :
      TauCeti.OrderedSimplicialChain
        (⊤ : PreAbstractSimplicialComplex V).vertexComplex R 0) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  exact ⟨⟨eTot.symm (Finsupp.single c₀ (1 : R)), 0, fun h ↦ hne (by
    have h' := congrArg eTot h
    simp at h')⟩⟩

private lemma nontrivial_precomplexHomologyOrderFree_top_fin_one_zero
    (R : Type v) [Ring R] [Nontrivial R] :
    Nontrivial (PreAbstractSimplicialComplex.precomplexHomologyOrderFree R
      (⊤ : PreAbstractSimplicialComplex (Fin 1)) 0) := by
  rw [PreAbstractSimplicialComplex.precomplexHomologyOrderFree_def]
  exact @nontrivial_precomplexHomology_top_unique_zero (Fin 1)
    (PreAbstractSimplicialComplex.wellOrderLinearOrder (Fin 1)) inferInstance R _ _

/-- Exact degree-`0` interleaving distance for the counterexample hypernetworks: `d_I = 1`. -/
theorem realInterleavingDist_dowkerCounterexample (𝔽 : Type v) [Field 𝔽] :
    realInterleavingDist
        (dowkerNodePersistence 𝔽 dowkerCounterexampleLeft.toHypernetwork 0)
        (dowkerNodePersistence 𝔽 dowkerCounterexampleRight.toHypernetwork 0) = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · have hle := realInterleavingDist_dowkerNodePersistence_finite_le 𝔽
      dowkerCounterexampleLeft dowkerCounterexampleRight 0
    rw [hypernetworkEDist_dowkerCounterexample, one_div,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)] at hle
    exact hle
  · by_contra! hlt
    have hlt' : realInterleavingDist
        (dowkerNodePersistence 𝔽 dowkerCounterexampleLeft.toHypernetwork 0)
        (dowkerNodePersistence 𝔽 dowkerCounterexampleRight.toHypernetwork 0) <
        ((1 : ℝ≥0) : ℝ≥0∞) := by simpa using hlt
    obtain ⟨δ, hδ_lt, ⟨I⟩⟩ :=
      PaperLib.CategoryTheory.exists_lt_interleaving_of_interleavingDist_lt hlt'
    have hδ_nonneg : 0 ≤ (δ : ℝ) := δ.2
    have hδ_lt_real : (δ : ℝ) < 1 := NNReal.coe_lt_coe.mpr hδ_lt
    have hshift : Preorder.realShiftRay δ = (δ : ℝ) := rfl
    let t₁ : ℝ := (-1 : ℝ) + Preorder.realShiftRay δ
    let t₂ : ℝ := t₁ + Preorder.realShiftRay δ
    have ht₁_eq : t₁ = (-1 : ℝ) + (δ : ℝ) := rfl
    have ht₂_eq : t₂ = (-1 : ℝ) + (δ : ℝ) + (δ : ℝ) := rfl
    have hψφ := I.ψ_φ (-1 : ℝ)
    have hright_neg1 :
        dowkerNodeComplex dowkerCounterexampleRight.toHypernetwork (-(-1 : ℝ)) = ⊤ := by
      rw [dowkerNodeComplex_counterexampleRight]
      exact ite_eq_left (by norm_num)
    have hright_shift :
        dowkerNodeComplex dowkerCounterexampleRight.toHypernetwork (-t₂) = ⊤ := by
      rw [dowkerNodeComplex_counterexampleRight, ht₂_eq]
      exact ite_eq_left (by linarith)
    have hleft_mid :
        dowkerNodeComplex dowkerCounterexampleLeft.toHypernetwork (-t₁) = ⊥ := by
      rw [dowkerNodeComplex_counterexampleLeft, ht₁_eq]
      exact ite_eq_right (by linarith)
    have hsub : Subsingleton
        ((dowkerNodePersistence 𝔽 dowkerCounterexampleLeft.toHypernetwork 0).obj t₁) := by
      simp only [dowkerNodePersistence_def,
        PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram_obj, hleft_mid]
      exact subsingleton_precomplexHomologyOrderFree_bot 𝔽 0
    have hzero : I.ψ (-1 : ℝ) ≫ I.φ t₁ = 0 := by
      have hψ0 : I.ψ (-1 : ℝ) = 0 :=
        ModuleCat.hom_ext (LinearMap.ext fun _ ↦ @Subsingleton.elim _ hsub _ _)
      rw [hψ0, Limits.zero_comp]
    let backMor :
        (dowkerNodePersistence 𝔽 dowkerCounterexampleRight.toHypernetwork 0).obj t₂ ⟶
        (dowkerNodePersistence 𝔽 dowkerCounterexampleRight.toHypernetwork 0).obj (-1 : ℝ) :=
      PreAbstractSimplicialComplex.precomplexHomologyMapOrderFree 𝔽
        (PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (by rw [hright_neg1, hright_shift] :
            dowkerNodeComplex dowkerCounterexampleRight.toHypernetwork (-t₂) ≤
            dowkerNodeComplex dowkerCounterexampleRight.toHypernetwork (-(-1 : ℝ)))) 0
    have hid :
        (dowkerNodePersistence 𝔽 dowkerCounterexampleRight.toHypernetwork 0).map
          (homOfLE ((le_add_of_nonneg_right
            (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)).trans
            (le_add_of_nonneg_right
              (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)))) ≫
          backMor =
        𝟙 ((dowkerNodePersistence 𝔽 dowkerCounterexampleRight.toHypernetwork 0).obj (-1 : ℝ)) := by
      simp only [dowkerNodePersistence_def,
        PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram_obj,
        PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram_map]
      dsimp only [backMor]
      rw [← PreAbstractSimplicialComplex.precomplexHomologyMapOrderFree_comp]
      have hcomp :
          (PreAbstractSimplicialComplex.SimplicialMap.inclusion
            (by rw [hright_neg1, hright_shift] :
              dowkerNodeComplex dowkerCounterexampleRight.toHypernetwork (-t₂) ≤
              dowkerNodeComplex dowkerCounterexampleRight.toHypernetwork (-(-1 : ℝ)))).comp
            (PreAbstractSimplicialComplex.SimplicialMap.inclusion
              (dowkerNodeComplex_antitone dowkerCounterexampleRight.toHypernetwork
                (neg_le_neg ((le_add_of_nonneg_right
                  (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)).trans
                  (le_add_of_nonneg_right
                    (monotone_shift_nonneg Preorder.monotone_realShiftRay δ)))))) =
          PreAbstractSimplicialComplex.SimplicialMap.id _ :=
        DFunLike.ext _ _ fun _ ↦ by simp
      rw [hcomp, PreAbstractSimplicialComplex.precomplexHomologyMapOrderFree_id]
    have hcontra :
        (0 :
          (dowkerNodePersistence 𝔽 dowkerCounterexampleRight.toHypernetwork 0).obj (-1 : ℝ) ⟶
          (dowkerNodePersistence 𝔽 dowkerCounterexampleRight.toHypernetwork 0).obj (-1 : ℝ)) =
        𝟙 _ := by
      have hlhs : (I.ψ (-1 : ℝ) ≫ I.φ t₁) ≫ backMor = 0 := by
        rw [hzero, Limits.zero_comp]
      have hrhs : (I.ψ (-1 : ℝ) ≫ I.φ t₁) ≫ backMor =
          𝟙 ((dowkerNodePersistence 𝔽 dowkerCounterexampleRight.toHypernetwork 0).obj
            (-1 : ℝ)) := by
        change (I.ψ (-1 : ℝ) ≫ I.φ ((-1 : ℝ) + Preorder.realShiftRay δ)) ≫ backMor = _
        rw [hψφ, hid]
      exact hlhs.symm.trans hrhs
    have hnt : Nontrivial
        ((dowkerNodePersistence 𝔽 dowkerCounterexampleRight.toHypernetwork 0).obj (-1 : ℝ)) := by
      simp only [dowkerNodePersistence_def,
        PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram_obj, hright_neg1]
      exact nontrivial_precomplexHomologyOrderFree_top_fin_one_zero 𝔽
    obtain ⟨x, y, hxy⟩ := hnt
    have hx0 : x = 0 := by
      have hx := congrArg
        (fun f : (dowkerNodePersistence 𝔽 dowkerCounterexampleRight.toHypernetwork 0).obj
            (-1 : ℝ) ⟶ _ ↦ f.hom x) hcontra
      simpa using hx.symm
    have hy0 : y = 0 := by
      have hy := congrArg
        (fun f : (dowkerNodePersistence 𝔽 dowkerCounterexampleRight.toHypernetwork 0).obj
            (-1 : ℝ) ⟶ _ ↦ f.hom y) hcontra
      simpa using hy.symm
    exact hxy (hx0.trans hy0.symm)

/-- Counterexample refuting the unscaled Dowker stability bound `d_I ≤ d_H`:
on `dowkerCounterexampleLeft` and `dowkerCounterexampleRight`, `d_I = 1 > 1 / 2 = d_H`. -/
theorem not_realInterleavingDist_dowker_le_hypernetworkEDist (𝔽 : Type v) [Field 𝔽] :
    ¬ (realInterleavingDist
        (dowkerNodePersistence 𝔽 dowkerCounterexampleLeft.toHypernetwork 0)
        (dowkerNodePersistence 𝔽 dowkerCounterexampleRight.toHypernetwork 0) ≤
      hypernetworkEDist dowkerCounterexampleLeft.toHypernetwork
        dowkerCounterexampleRight.toHypernetwork) := by
  rw [realInterleavingDist_dowkerCounterexample, hypernetworkEDist_dowkerCounterexample]
  norm_num

/-- Real-valued disproof of the unscaled Dowker stability bound: `d_H = 1 / 2 < 1 = d_I`. -/
theorem hypernetworkDist_lt_toReal_realInterleavingDist_dowkerCounterexample
    (𝔽 : Type v) [Field 𝔽] :
    hypernetworkDist dowkerCounterexampleLeft.toHypernetwork
        dowkerCounterexampleRight.toHypernetwork <
      (realInterleavingDist
        (dowkerNodePersistence 𝔽 dowkerCounterexampleLeft.toHypernetwork 0)
        (dowkerNodePersistence 𝔽 dowkerCounterexampleRight.toHypernetwork 0)).toReal := by
  rw [hypernetworkDist_dowkerCounterexample, realInterleavingDist_dowkerCounterexample]
  norm_num

end FactorTwoCounterexample

end Papers.arxiv_2412_02020
