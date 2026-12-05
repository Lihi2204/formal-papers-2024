module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Ghosh, Włodzimierz Zwonek,
   "Holomorphic retracts in the Lie ball and the tetrablock", arXiv:2406.18396 (v1),
   https://arxiv.org/abs/2406.18396. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.SymmetrizedBidisc
public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
public import PaperLib.Geometry.BoundedSymmetricDomain.MatrixBall
public import PaperLib.Geometry.Complex.CaratheodoryMetric
public import PaperLib.Geometry.Complex.KobayashiMetric
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Shared Carriers and Core Predicates for Holomorphic Retracts, the Lie Ball, and the Tetrablock

This module defines the shared geometric carriers and retract predicates used across the
formalization of Gargi Ghosh and Włodzimierz Zwonek, *"Holomorphic retracts in the Lie ball and
the tetrablock"* (`arXiv:2406.18396v1`):

1. **Holomorphic and linear retractions and retracts**:
   `IsHolomorphicRetraction`, `IsHolomorphicRetract`, `IsLinearRetractionOn`, `IsLinearRetractOn`,
   `fixedPointsOn`, and `IsExtensionSet`.
2. **Connected complex submanifolds, tangent spaces, Lempert domains, and complex geodesics**:
   `IsComplexSubmanifold`, `tangentSpaceAt`, `poincareCaratheodoryDistOn`, `IsTautSet`,
   `IsLempertDomain`, `IsLeftInverse`, `IsNormalizedLeftInverse`, `IsComplexGeodesic`,
   `IsWeaklyTotallyGeodesic`, and `kobayashiIndicatrix`.
3. **Proper holomorphic maps of finite multiplicity and critical sets**:
   `IsProperHolomorphicMultiplicity`, `criticalSet`, and `criticalLocus`.
4. **The Lie ball $L_n$, symmetric matrix ball $R_{III}(2)$, and the tetrablock $\mathbb{E}$**:
   `complexQuadForm`, `lieBall`, `lieBallShilovBoundary`, `lieBallTwoToBidisc`,
   `symmMatrixTwoBall`, `lieBallThreeToSymmMatrix`, `tetrablockMap`, `tetrablock`,
   `royalVariety`, and `tetrablockSymmetrizedSlice`.

## Main declarations

* `Papers.arxiv_2406_18396.IsHolomorphicRetraction`,
  `Papers.arxiv_2406_18396.IsHolomorphicRetract`,
  `Papers.arxiv_2406_18396.IsLinearRetractionOn`,
  `Papers.arxiv_2406_18396.IsLinearRetractOn`.
* `Papers.arxiv_2406_18396.IsComplexSubmanifold`,
  `Papers.arxiv_2406_18396.HolomorphicOnSubmanifold`,
  `Papers.arxiv_2406_18396.IsSubmanifoldBiholomorphicOn`,
  `Papers.arxiv_2406_18396.IsSubmanifoldBiholomorphicEquiv`,
  `Papers.arxiv_2406_18396.IsLempertDomain`,
  `Papers.arxiv_2406_18396.IsComplexGeodesic`,
  `Papers.arxiv_2406_18396.IsLeftInverse`,
  `Papers.arxiv_2406_18396.kobayashiIndicatrix`.
* `Papers.arxiv_2406_18396.IsProperHolomorphicMultiplicity`,
  `Papers.arxiv_2406_18396.criticalSet`,
  `Papers.arxiv_2406_18396.criticalLocus`.
* `Papers.arxiv_2406_18396.lieBall`,
  `Papers.arxiv_2406_18396.symmMatrixTwoBall`,
  `Papers.arxiv_2406_18396.tetrablockMap`,
  `Papers.arxiv_2406_18396.tetrablock`,
  `Papers.arxiv_2406_18396.royalVariety`,
  `Papers.arxiv_2406_18396.tetrablockSymmetrizedSlice`.

## Source correspondence

* `main.tex` (lines 350–499, 514–547, 613–619, 662–676, 742–746,
  834–835): foundational definitions for Sections 1–4.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2406_18396

/-! ### 1. Holomorphic and Linear Retractions, Fixed Points, and Extension Sets -/

section Retracts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A map $R : E \to E$ is a holomorphic retraction on $D \subseteq E$ if $R$ is complex
differentiable on $D$, maps $D$ into $D$, and satisfies $R(R(z)) = R(z)$ for every $z \in D$. -/
def IsHolomorphicRetraction (D : Set E) (R : E → E) : Prop :=
  DifferentiableOn ℂ R D ∧ MapsTo R D D ∧ ∀ z ∈ D, R (R z) = R z

/-- Definitional unfolding of `IsHolomorphicRetraction`. -/
lemma isHolomorphicRetraction_def (D : Set E) (R : E → E) :
    IsHolomorphicRetraction D R =
      (DifferentiableOn ℂ R D ∧ MapsTo R D D ∧ ∀ z ∈ D, R (R z) = R z) := rfl

@[simp, grind =]
lemma isHolomorphicRetraction_iff {D : Set E} {R : E → E} :
    IsHolomorphicRetraction D R ↔
      DifferentiableOn ℂ R D ∧ MapsTo R D D ∧ ∀ z ∈ D, R (R z) = R z := Iff.rfl

/-- A subset $V \subseteq D$ is a holomorphic retract of $D$ if $V = R(D)$ for some holomorphic
retraction $R$ on $D$ (equivalently $R|_V = \mathrm{id}_V$). -/
def IsHolomorphicRetract (D V : Set E) : Prop :=
  ∃ R : E → E, IsHolomorphicRetraction D R ∧ R '' D = V

/-- Definitional unfolding of `IsHolomorphicRetract`. -/
lemma isHolomorphicRetract_def (D V : Set E) :
    IsHolomorphicRetract D V = (∃ R : E → E, IsHolomorphicRetraction D R ∧ R '' D = V) := rfl

@[simp, grind =]
lemma isHolomorphicRetract_iff {D V : Set E} :
    IsHolomorphicRetract D V ↔ ∃ R : E → E, IsHolomorphicRetraction D R ∧ R '' D = V := Iff.rfl

/-- A continuous $\mathbb{C}$-linear map $L : E \to_L[\mathbb{C}] E$ is a linear retraction on
$S \subseteq E$ if $L$ maps $S$ into $S$ and $L(L(z)) = L(z)$ for every $z \in S$. -/
def IsLinearRetractionOn (S : Set E) (L : E →L[ℂ] E) : Prop :=
  MapsTo L S S ∧ ∀ z ∈ S, L (L z) = L z

/-- Definitional unfolding of `IsLinearRetractionOn`. -/
lemma isLinearRetractionOn_def (S : Set E) (L : E →L[ℂ] E) :
    IsLinearRetractionOn S L = (MapsTo L S S ∧ ∀ z ∈ S, L (L z) = L z) := rfl

@[simp, grind =]
lemma isLinearRetractionOn_iff {S : Set E} {L : E →L[ℂ] E} :
    IsLinearRetractionOn S L ↔ MapsTo L S S ∧ ∀ z ∈ S, L (L z) = L z := Iff.rfl

/-- A subset $W \subseteq S$ is a linear retract of $S \subseteq E$ if $W = L(S)$ for some
continuous $\mathbb{C}$-linear retraction $L$ on $S$. -/
def IsLinearRetractOn (S W : Set E) : Prop :=
  ∃ L : E →L[ℂ] E, IsLinearRetractionOn S L ∧ L '' S = W

/-- Definitional unfolding of `IsLinearRetractOn`. -/
lemma isLinearRetractOn_def (S W : Set E) :
    IsLinearRetractOn S W = (∃ L : E →L[ℂ] E, IsLinearRetractionOn S L ∧ L '' S = W) := rfl

@[simp, grind =]
lemma isLinearRetractOn_iff {S W : Set E} :
    IsLinearRetractOn S W ↔ ∃ L : E →L[ℂ] E, IsLinearRetractionOn S L ∧ L '' S = W := Iff.rfl

end Retracts

section FixedPoints

variable {α : Type*}

/-- The fixed-point locus $\mathrm{Fix}_D(F) = \{z \in D : F(z) = z\}$ of a self-map on $D$. -/
def fixedPointsOn (D : Set α) (F : α → α) : Set α :=
  {z ∈ D | F z = z}

/-- Definitional unfolding of `fixedPointsOn`. -/
lemma fixedPointsOn_def (D : Set α) (F : α → α) :
    fixedPointsOn D F = {z ∈ D | F z = z} := rfl

@[simp, grind =]
lemma mem_fixedPointsOn_iff {D : Set α} {F : α → α} {z : α} :
    z ∈ fixedPointsOn D F ↔ z ∈ D ∧ F z = z := Iff.rfl

end FixedPoints

/-! ### 2. Connected Complex Submanifolds, Lempert Domains, and Complex Geodesics -/

section SubmanifoldsAndLempert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A subset $M \subseteq E$ is a connected $k$-dimensional complex-analytic submanifold if $M$ is
connected and, under a continuous $\mathbb{C}$-linear isomorphism $L : E \simeq_L[\mathbb{C}]
(\mathrm{Fin}\,n \to \mathbb{C})$, its image $L(M)$ is a $k$-dimensional complex-analytic
submanifold in the sense of `TauCeti.IsAnalyticSubmanifold`. -/
def IsComplexSubmanifold (k : ℕ) (M : Set E) : Prop :=
  IsConnected M ∧ ∃ (n : ℕ) (L : E ≃L[ℂ] (Fin n → ℂ)), TauCeti.IsAnalyticSubmanifold k (L '' M)

/-- Definitional unfolding of `IsComplexSubmanifold`. -/
lemma isComplexSubmanifold_def (k : ℕ) (M : Set E) :
    IsComplexSubmanifold k M =
      (IsConnected M ∧
        ∃ (n : ℕ) (L : E ≃L[ℂ] (Fin n → ℂ)), TauCeti.IsAnalyticSubmanifold k (L '' M)) := rfl

@[simp, grind =]
lemma isComplexSubmanifold_iff {k : ℕ} {M : Set E} :
    IsComplexSubmanifold k M ↔
      IsConnected M ∧
        ∃ (n : ℕ) (L : E ≃L[ℂ] (Fin n → ℂ)), TauCeti.IsAnalyticSubmanifold k (L '' M) := Iff.rfl

/-- Intrinsic complex-analyticity of a map $f : E \to F$ along a $k$-dimensional complex
submanifold $M \subseteq E$, transported via a continuous $\mathbb{C}$-linear equivalence
$L : E \simeq_L[\mathbb{C}] (\mathrm{Fin}\,n \to \mathbb{C})$. -/
def HolomorphicOnSubmanifold {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (k : ℕ) (f : E → F) (M : Set E) : Prop :=
  ∃ (n : ℕ) (L : E ≃L[ℂ] (Fin n → ℂ)), TauCeti.AnalyticOnSubmanifold k (f ∘ L.symm) (L '' M)

/-- Definitional unfolding of `HolomorphicOnSubmanifold`. -/
lemma holomorphicOnSubmanifold_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (k : ℕ) (f : E → F) (M : Set E) :
    HolomorphicOnSubmanifold k f M =
      (∃ (n : ℕ) (L : E ≃L[ℂ] (Fin n → ℂ)),
        TauCeti.AnalyticOnSubmanifold k (f ∘ L.symm) (L '' M)) := rfl

/-- The complex tangent space
$T_z M = \mathrm{span}_{\mathbb{C}}(\mathrm{tangentConeAt}\,\mathbb{C}\,M\,z)$ of $M \subseteq E$
at $z \in E$. On any complex-analytic submanifold, `tangentConeAt ℂ M z` is already a
$\mathbb{C}$-linear subspace (`TauCeti.IsSliceChart.tangentConeAt_eq_preimage`). -/
noncomputable def tangentSpaceAt (M : Set E) (z : E) : Submodule ℂ E :=
  Submodule.span ℂ (tangentConeAt ℂ M z)

/-- Definitional unfolding of `tangentSpaceAt`. -/
lemma tangentSpaceAt_def (M : Set E) (z : E) :
    tangentSpaceAt M z = Submodule.span ℂ (tangentConeAt ℂ M z) := rfl

/-- A subset $M \subseteq D$ is a norm-preserving bounded holomorphic extension set in $D$ (for
$k$-dimensional submanifolds) if every bounded complex-analytic function $f : M \to \mathbb{C}$
extends to a holomorphic function $F : D \to \mathbb{C}$ with the same supremum norm. -/
def IsExtensionSet (k : ℕ) (D M : Set E) : Prop :=
  M ⊆ D ∧ ∀ f : E → ℂ, HolomorphicOnSubmanifold k f M →
    BddAbove ((fun z ↦ ‖f z‖) '' M) →
    ∃ F : E → ℂ, DifferentiableOn ℂ F D ∧ EqOn F f M ∧
      sSup ((fun z ↦ ‖F z‖) '' D) = sSup ((fun z ↦ ‖f z‖) '' M)

/-- Definitional unfolding of `IsExtensionSet`. -/
lemma isExtensionSet_def (k : ℕ) (D M : Set E) :
    IsExtensionSet k D M =
      (M ⊆ D ∧ ∀ f : E → ℂ, HolomorphicOnSubmanifold k f M →
        BddAbove ((fun z ↦ ‖f z‖) '' M) →
        ∃ F : E → ℂ, DifferentiableOn ℂ F D ∧ EqOn F f M ∧
          sSup ((fun z ↦ ‖F z‖) '' D) = sSup ((fun z ↦ ‖f z‖) '' M)) := rfl

/-- The Poincaré-normalized Carathéodory pseudodistance
$c_D(z, w) = \mathrm{artanh}(c_D^{\mathrm{M\ddot{o}b}}(z, w))$, matching the Poincaré
normalization of `Complex.lempertDistOn`. -/
noncomputable def poincareCaratheodoryDistOn (D : Set E) (z w : E) : ℝ :=
  Real.artanh (Complex.caratheodoryDistOn D z w)

/-- Definitional unfolding of `poincareCaratheodoryDistOn`. -/
lemma poincareCaratheodoryDistOn_def (D : Set E) (z w : E) :
    poincareCaratheodoryDistOn D z w = Real.artanh (Complex.caratheodoryDistOn D z w) := rfl

/-- A subset $S \subseteq E$ is taut if every sequence of holomorphic discs
$\varphi_m : \mathbb{D} \to S$ either admits a subsequence converging uniformly on every closed
disc $\overline{B}(0, r)$ ($0 < r < 1$) to a holomorphic disc $\varphi : \mathbb{D} \to S$, or is
compactly divergent in $S$ (for every compact $K \subseteq S$ and $0 < r < 1$, eventually
$\varphi_m(\overline{B}(0, r)) \cap K = \emptyset$). -/
def IsTautSet (S : Set E) : Prop :=
  ∀ φ : ℕ → ℂ → E, (∀ m, Complex.IsHolomorphicDisc S (φ m)) →
    (∃ (ψ : ℕ → ℕ) (g : ℂ → E), StrictMono ψ ∧ Complex.IsHolomorphicDisc S g ∧
      ∀ r : ℝ, 0 < r → r < 1 →
        TendstoUniformlyOn (fun m ↦ φ (ψ m)) g atTop (closedBall (0 : ℂ) r)) ∨
    (∀ K : Set E, K ⊆ S → IsCompact K → ∀ r : ℝ, 0 < r → r < 1 →
      ∀ᶠ m in atTop, Disjoint (φ m '' closedBall (0 : ℂ) r) K)

/-- Definitional unfolding of `IsTautSet`. -/
lemma isTautSet_def (S : Set E) :
    IsTautSet S =
      (∀ φ : ℕ → ℂ → E, (∀ m, Complex.IsHolomorphicDisc S (φ m)) →
        (∃ (ψ : ℕ → ℕ) (g : ℂ → E), StrictMono ψ ∧ Complex.IsHolomorphicDisc S g ∧
          ∀ r : ℝ, 0 < r → r < 1 →
            TendstoUniformlyOn (fun m ↦ φ (ψ m)) g atTop (closedBall (0 : ℂ) r)) ∨
        (∀ K : Set E, K ⊆ S → IsCompact K → ∀ r : ℝ, 0 < r → r < 1 →
          ∀ᶠ m in atTop, Disjoint (φ m '' closedBall (0 : ℂ) r) K)) := rfl

/-- A domain $D \subseteq E$ is a Lempert domain if $D$ is open, connected, taut, and its Lempert
function equals its Poincaré-normalized Carathéodory pseudodistance on $D \times D$. -/
def IsLempertDomain (D : Set E) : Prop :=
  IsOpen D ∧ IsConnected D ∧ IsTautSet D ∧
    ∀ z ∈ D, ∀ w ∈ D, Complex.lempertDistOn D z w = poincareCaratheodoryDistOn D z w

/-- Definitional unfolding of `IsLempertDomain`. -/
lemma isLempertDomain_def (D : Set E) :
    IsLempertDomain D =
      (IsOpen D ∧ IsConnected D ∧ IsTautSet D ∧
        ∀ z ∈ D, ∀ w ∈ D, Complex.lempertDistOn D z w = poincareCaratheodoryDistOn D z w) := rfl

@[simp, grind =]
lemma isLempertDomain_iff {D : Set E} :
    IsLempertDomain D ↔
      IsOpen D ∧ IsConnected D ∧ IsTautSet D ∧
        ∀ z ∈ D, ∀ w ∈ D, Complex.lempertDistOn D z w = poincareCaratheodoryDistOn D z w := Iff.rfl

/-- Intrinsic Poincaré Carathéodory pseudodistance on a $k$-dimensional complex submanifold
$M \subseteq E$, taking the supremum over intrinsic holomorphic maps $F : M \to \mathbb{D}$. -/
noncomputable def submanifoldCaratheodoryDist (k : ℕ) (M : Set E) (z w : E) : ℝ :=
  Real.artanh (sSup {r : ℝ | ∃ F : E → ℂ, HolomorphicOnSubmanifold k F M ∧
    MapsTo F M (ball (0 : ℂ) 1) ∧ r = TauCeti.pseudoHyperbolicExpr (F z) (F w)})

/-- Definitional unfolding of `submanifoldCaratheodoryDist`. -/
lemma submanifoldCaratheodoryDist_def (k : ℕ) (M : Set E) (z w : E) :
    submanifoldCaratheodoryDist k M z w =
      Real.artanh (sSup {r : ℝ | ∃ F : E → ℂ, HolomorphicOnSubmanifold k F M ∧
        MapsTo F M (ball (0 : ℂ) 1) ∧ r = TauCeti.pseudoHyperbolicExpr (F z) (F w)}) := rfl

/-- A subset $M \subseteq E$ is a $k$-dimensional Lempert submanifold if $M$ is a connected
$k$-dimensional complex submanifold, $M$ is taut, and $l_M = c_M$ on $M \times M$. -/
def IsLempertSubmanifold (k : ℕ) (M : Set E) : Prop :=
  IsComplexSubmanifold k M ∧ IsTautSet M ∧
    ∀ z ∈ M, ∀ w ∈ M, Complex.lempertDistOn M z w = submanifoldCaratheodoryDist k M z w

/-- Definitional unfolding of `IsLempertSubmanifold`. -/
lemma isLempertSubmanifold_def (k : ℕ) (M : Set E) :
    IsLempertSubmanifold k M =
      (IsComplexSubmanifold k M ∧ IsTautSet M ∧
        ∀ z ∈ M, ∀ w ∈ M, Complex.lempertDistOn M z w = submanifoldCaratheodoryDist k M z w) := rfl

/-- A holomorphic map $F : D \to \mathbb{D}$ is a left inverse for a holomorphic disc
$f : \mathbb{D} \to D$ if $F \circ f$ restricts to a biholomorphic automorphism of $\mathbb{D}$. -/
def IsLeftInverse (D : Set E) (f : ℂ → E) (F : E → ℂ) : Prop :=
  DifferentiableOn ℂ F D ∧ MapsTo F D (ball (0 : ℂ) 1) ∧
    Complex.IsBiholomorphicOn (F ∘ f) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)

/-- Definitional unfolding of `IsLeftInverse`. -/
lemma isLeftInverse_def (D : Set E) (f : ℂ → E) (F : E → ℂ) :
    IsLeftInverse D f F =
      (DifferentiableOn ℂ F D ∧ MapsTo F D (ball (0 : ℂ) 1) ∧
        Complex.IsBiholomorphicOn (F ∘ f) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) := rfl

/-- A holomorphic map $F : D \to \mathbb{D}$ is a normalized left inverse for $f : \mathbb{D} \to D$
if $F(f(\lambda)) = \lambda$ for all $\lambda \in \mathbb{D}$. -/
def IsNormalizedLeftInverse (D : Set E) (f : ℂ → E) (F : E → ℂ) : Prop :=
  DifferentiableOn ℂ F D ∧ MapsTo F D (ball (0 : ℂ) 1) ∧
    EqOn (F ∘ f) id (ball (0 : ℂ) 1)

/-- Definitional unfolding of `IsNormalizedLeftInverse`. -/
lemma isNormalizedLeftInverse_def (D : Set E) (f : ℂ → E) (F : E → ℂ) :
    IsNormalizedLeftInverse D f F =
      (DifferentiableOn ℂ F D ∧ MapsTo F D (ball (0 : ℂ) 1) ∧
        EqOn (F ∘ f) id (ball (0 : ℂ) 1)) := rfl

/-- A holomorphic disc $f : \mathbb{D} \to D$ is a complex geodesic in $D$ if it admits a
holomorphic left inverse $F : D \to \mathbb{D}$. -/
def IsComplexGeodesic (D : Set E) (f : ℂ → E) : Prop :=
  Complex.IsHolomorphicDisc D f ∧ ∃ F : E → ℂ, IsLeftInverse D f F

/-- Definitional unfolding of `IsComplexGeodesic`. -/
lemma isComplexGeodesic_def (D : Set E) (f : ℂ → E) :
    IsComplexGeodesic D f =
      (Complex.IsHolomorphicDisc D f ∧ ∃ F : E → ℂ, IsLeftInverse D f F) := rfl

@[simp, grind =]
lemma isComplexGeodesic_iff {D : Set E} {f : ℂ → E} :
    IsComplexGeodesic D f ↔
      Complex.IsHolomorphicDisc D f ∧ ∃ F : E → ℂ, IsLeftInverse D f F := Iff.rfl

/-- A subset $V \subseteq D$ is weakly totally geodesic in $D$ if for every pair of points
$w, z \in V$, there exists a complex geodesic $f : \mathbb{D} \to D$ whose image lies in $V$ and
passes through both $w$ and $z$. -/
def IsWeaklyTotallyGeodesic (D V : Set E) : Prop :=
  V ⊆ D ∧ ∀ w ∈ V, ∀ z ∈ V, ∃ f : ℂ → E, IsComplexGeodesic D f ∧
    f '' ball (0 : ℂ) 1 ⊆ V ∧ w ∈ f '' ball (0 : ℂ) 1 ∧ z ∈ f '' ball (0 : ℂ) 1

/-- Definitional unfolding of `IsWeaklyTotallyGeodesic`. -/
lemma isWeaklyTotallyGeodesic_def (D V : Set E) :
    IsWeaklyTotallyGeodesic D V =
      (V ⊆ D ∧ ∀ w ∈ V, ∀ z ∈ V, ∃ f : ℂ → E, IsComplexGeodesic D f ∧
        f '' ball (0 : ℂ) 1 ⊆ V ∧ w ∈ f '' ball (0 : ℂ) 1 ∧ z ∈ f '' ball (0 : ℂ) 1) := rfl

/-- The Kobayashi–Royden indicatrix $I_D(z) = \{X \in E : \kappa_D(z; X) < 1\}$ at $z \in D$. -/
def kobayashiIndicatrix (D : Set E) (z : E) : Set E :=
  {X : E | Complex.kobayashiMetric D z X < 1}

/-- Definitional unfolding of `kobayashiIndicatrix`. -/
lemma kobayashiIndicatrix_def (D : Set E) (z : E) :
    kobayashiIndicatrix D z = {X : E | Complex.kobayashiMetric D z X < 1} := rfl

@[simp, grind =]
lemma mem_kobayashiIndicatrix_iff {D : Set E} {z X : E} :
    X ∈ kobayashiIndicatrix D z ↔ Complex.kobayashiMetric D z X < 1 := Iff.rfl

end SubmanifoldsAndLempert

/-! ### 3. Proper Holomorphic Maps of Multiplicity $k$ and Critical Sets -/

section ProperHolomorphic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The critical set $\mathcal{J}(\pi) = \{z \in D : \neg (d_z \pi).\mathrm{IsInvertible}\}$ of a
map $\pi : E \to F$ on $D \subseteq E$. In finite equal dimensions $\mathbb{C}^n \to \mathbb{C}^n$,
this is equivalently $\{z \in D : \det \pi'(z) = 0\}$. -/
def criticalSet (D : Set E) (π : E → F) : Set E :=
  {z ∈ D | ¬ (fderiv ℂ π z).IsInvertible}

/-- Definitional unfolding of `criticalSet`. -/
lemma criticalSet_def (D : Set E) (π : E → F) :
    criticalSet D π = {z ∈ D | ¬ (fderiv ℂ π z).IsInvertible} := rfl

@[simp, grind =]
lemma mem_criticalSet_iff {D : Set E} {π : E → F} {z : E} :
    z ∈ criticalSet D π ↔ z ∈ D ∧ ¬ (fderiv ℂ π z).IsInvertible := Iff.rfl

/-- The critical locus (branch locus) $\pi(\mathcal{J}(\pi)) \subseteq G$ of $\pi$ on $D$. -/
def criticalLocus (D : Set E) (π : E → F) : Set F :=
  π '' criticalSet D π

/-- Definitional unfolding of `criticalLocus`. -/
lemma criticalLocus_def (D : Set E) (π : E → F) :
    criticalLocus D π = π '' criticalSet D π := rfl

/-- A map $\pi : E \to F$ restricts to a proper holomorphic map $D \to G$ of multiplicity $k \ge 1$
if $D$ and $G$ are open connected domains, $\pi$ is holomorphic on $D$ and surjects $D$ onto $G$,
preimages in $D$ of compact subsets of $G$ are compact, the critical locus $\pi(\mathcal{J}(\pi))$
is closed in $G$ and proper, and every regular value $w \in G \setminus \pi(\mathcal{J}(\pi))$ has
exact fiber cardinality $\mathrm{ncard}(D \cap \pi^{-1}\{w\}) = k$. -/
def IsProperHolomorphicMultiplicity (k : ℕ) (D : Set E) (G : Set F) (π : E → F) : Prop :=
  1 ≤ k ∧ IsOpen D ∧ IsConnected D ∧ IsOpen G ∧ IsConnected G ∧
    DifferentiableOn ℂ π D ∧ SurjOn π D G ∧ MapsTo π D G ∧
    (∀ K ⊆ G, IsCompact K → IsCompact (D ∩ π ⁻¹' K)) ∧
    IsClosed (Subtype.val ⁻¹' criticalLocus D π : Set G) ∧
    (G \ criticalLocus D π).Nonempty ∧
    ∀ w ∈ G \ criticalLocus D π, (D ∩ π ⁻¹' {w}).ncard = k

/-- Definitional unfolding of `IsProperHolomorphicMultiplicity`. -/
lemma isProperHolomorphicMultiplicity_def (k : ℕ) (D : Set E) (G : Set F) (π : E → F) :
    IsProperHolomorphicMultiplicity k D G π =
      (1 ≤ k ∧ IsOpen D ∧ IsConnected D ∧ IsOpen G ∧ IsConnected G ∧
        DifferentiableOn ℂ π D ∧ SurjOn π D G ∧ MapsTo π D G ∧
        (∀ K ⊆ G, IsCompact K → IsCompact (D ∩ π ⁻¹' K)) ∧
        IsClosed (Subtype.val ⁻¹' criticalLocus D π : Set G) ∧
        (G \ criticalLocus D π).Nonempty ∧
        ∀ w ∈ G \ criticalLocus D π, (D ∩ π ⁻¹' {w}).ncard = k) := rfl

end ProperHolomorphic

/-! ### 4. The Lie Ball $L_n$, $R_{III}(2)$, and the Tetrablock $\mathbb{E}$ -/

section ConcreteDomains

/-- The complex symmetric quadratic form $z \bullet z = \sum_{j=0}^{n-1} z_j^2$ on
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def complexQuadForm {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ j : Fin n, (z.ofLp j) ^ 2

/-- Definitional unfolding of `complexQuadForm`. -/
lemma complexQuadForm_def {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    complexQuadForm z = ∑ j : Fin n, (z.ofLp j) ^ 2 := rfl

/-- The classical Cartan domain of type IV (Lie ball)
$L_n = \{z \in \mathbb{B}_n : 2\|z\|^2 - |z \bullet z|^2 < 1\} \subseteq \mathbb{C}^n$. -/
def lieBall (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z : EuclideanSpace ℂ (Fin n) | ‖z‖ < 1 ∧ 2 * ‖z‖ ^ 2 - ‖complexQuadForm z‖ ^ 2 < 1}

/-- Definitional unfolding of `lieBall`. -/
lemma lieBall_def (n : ℕ) :
    lieBall n =
      {z : EuclideanSpace ℂ (Fin n) | ‖z‖ < 1 ∧ 2 * ‖z‖ ^ 2 - ‖complexQuadForm z‖ ^ 2 < 1} := rfl

@[simp, grind =]
lemma mem_lieBall_iff {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ lieBall n ↔ ‖z‖ < 1 ∧ 2 * ‖z‖ ^ 2 - ‖complexQuadForm z‖ ^ 2 < 1 := Iff.rfl

/-- The Shilov boundary $\partial_S L_n = \{\omega x : |\omega| = 1,\; x \in \mathbb{R}^n,\;
\sum x_j^2 = 1\}$ of the Lie ball $L_n$. -/
def lieBallShilovBoundary (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z : EuclideanSpace ℂ (Fin n) |
    ∃ (ω : ℂ) (x : EuclideanSpace ℝ (Fin n)),
      ‖ω‖ = 1 ∧ ‖x‖ = 1 ∧ ∀ j : Fin n, z.ofLp j = ω * (x.ofLp j : ℂ)}

/-- Definitional unfolding of `lieBallShilovBoundary`. -/
lemma lieBallShilovBoundary_def (n : ℕ) :
    lieBallShilovBoundary n =
      {z : EuclideanSpace ℂ (Fin n) |
        ∃ (ω : ℂ) (x : EuclideanSpace ℝ (Fin n)),
          ‖ω‖ = 1 ∧ ‖x‖ = 1 ∧ ∀ j : Fin n, z.ofLp j = ω * (x.ofLp j : ℂ)} := rfl

/-- Standard coordinate embedding of $L_2 \times \{0\}$ inside `EuclideanSpace ℂ (Fin 3)`. -/
def lieBallTwoSlice : Set (EuclideanSpace ℂ (Fin 3)) :=
  {z : EuclideanSpace ℂ (Fin 3) |
    WithLp.toLp 2 (fun i : Fin 2 ↦ z.ofLp ⟨i.val, by omega⟩) ∈ lieBall 2 ∧ z.ofLp 2 = 0}

/-- Definitional unfolding of `lieBallTwoSlice`. -/
lemma lieBallTwoSlice_def :
    lieBallTwoSlice =
      {z : EuclideanSpace ℂ (Fin 3) |
        WithLp.toLp 2 (fun i : Fin 2 ↦ z.ofLp ⟨i.val, by omega⟩) ∈ lieBall 2 ∧ z.ofLp 2 = 0} := rfl

/-- The linear map $\phi(z_1, z_2) = (z_1 + i z_2, -z_1 + i z_2)$ mapping $L_2$ biholomorphically
onto the open unit bidisc $\mathbb{D}^2 \subseteq \mathbb{C}^2$. -/
noncomputable def lieBallTwoToBidisc (z : EuclideanSpace ℂ (Fin 2)) : Fin 2 → ℂ :=
  ![z.ofLp 0 + Complex.I * z.ofLp 1, -z.ofLp 0 + Complex.I * z.ofLp 1]

/-- Definitional unfolding of `lieBallTwoToBidisc`. -/
lemma lieBallTwoToBidisc_def (z : EuclideanSpace ℂ (Fin 2)) :
    lieBallTwoToBidisc z =
      ![z.ofLp 0 + Complex.I * z.ofLp 1, -z.ofLp 0 + Complex.I * z.ofLp 1] := rfl

/-- The classical Cartan domain $R_{III}(2)$ of $2 \times 2$ complex symmetric matrices of operator
norm strictly less than $1$, realized in `Fin 3 → ℂ` via $(a_{11}, a_{12}, a_{22}) \leftrightarrow
\begin{bmatrix} a_{11} & a_{12} \\ a_{12} & a_{22} \end{bmatrix} \in \mathrm{matrixTwoBall}$. -/
noncomputable def symmMatrixEmbed (a : Fin 3 → ℂ) : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  Complex.toMatrixTwo.symm (Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => a 0
    | 0, 1 => a 1
    | 1, 0 => a 1
    | 1, 1 => a 2)

/-- Definitional unfolding of `symmMatrixEmbed`. -/
lemma symmMatrixEmbed_def (a : Fin 3 → ℂ) :
    symmMatrixEmbed a =
      Complex.toMatrixTwo.symm (Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => a 0
        | 0, 1 => a 1
        | 1, 0 => a 1
        | 1, 1 => a 2) := rfl

/-- The classical symmetric Cartan domain $R_{III}(2) \subseteq \mathbb{C}^3$ of $2 \times 2$
symmetric complex matrices with largest singular value $< 1$. -/
def symmMatrixTwoBall : Set (Fin 3 → ℂ) :=
  {a : Fin 3 → ℂ | symmMatrixEmbed a ∈ Complex.matrixTwoBall}

/-- Definitional unfolding of `symmMatrixTwoBall`. -/
lemma symmMatrixTwoBall_def :
    symmMatrixTwoBall = {a : Fin 3 → ℂ | symmMatrixEmbed a ∈ Complex.matrixTwoBall} := rfl

@[simp, grind =]
lemma mem_symmMatrixTwoBall_iff {a : Fin 3 → ℂ} :
    a ∈ symmMatrixTwoBall ↔ symmMatrixEmbed a ∈ Complex.matrixTwoBall := Iff.rfl

/-- The linear isomorphism $\psi : L_3 \to R_{III}(2)$ sending $(z_1, z_2, z_3)$ to the symmetric
matrix $\begin{bmatrix} z_1 + i z_2 & z_3 \\ z_3 & -z_1 + i z_2 \end{bmatrix}$ in coordinates
$(a_{11}, a_{12}, a_{22})$. -/
noncomputable def lieBallThreeToSymmMatrix (z : EuclideanSpace ℂ (Fin 3)) : Fin 3 → ℂ :=
  ![z.ofLp 0 + Complex.I * z.ofLp 1, z.ofLp 2, -z.ofLp 0 + Complex.I * z.ofLp 1]

/-- Definitional unfolding of `lieBallThreeToSymmMatrix`. -/
lemma lieBallThreeToSymmMatrix_def (z : EuclideanSpace ℂ (Fin 3)) :
    lieBallThreeToSymmMatrix z =
      ![z.ofLp 0 + Complex.I * z.ofLp 1, z.ofLp 2, -z.ofLp 0 + Complex.I * z.ofLp 1] := rfl

/-- The $2$-proper holomorphic mapping $\Lambda : R_{III}(2) \to \mathbb{E}$ given in symmetric
matrix coordinates $(a_{11}, a_{12}, a_{22})$ by
$\Lambda(A) = (a_{11}, a_{22}, a_{11} a_{22} - a_{12}^2)$. -/
def tetrablockMap (a : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![a 0, a 2, a 0 * a 2 - (a 1) ^ 2]

/-- Definitional unfolding of `tetrablockMap`. -/
lemma tetrablockMap_def (a : Fin 3 → ℂ) :
    tetrablockMap a = ![a 0, a 2, a 0 * a 2 - (a 1) ^ 2] := rfl

/-- The tetrablock $\mathbb{E} = \Lambda(R_{III}(2)) \subseteq \mathbb{C}^3$. -/
def tetrablock : Set (Fin 3 → ℂ) :=
  tetrablockMap '' symmMatrixTwoBall

/-- Definitional unfolding of `tetrablock`. -/
lemma tetrablock_def : tetrablock = tetrablockMap '' symmMatrixTwoBall := rfl

/-- The royal variety $\mathcal{R} = \{(a, b, a b) : a, b \in \mathbb{D}\} \subseteq \mathbb{E}$. -/
def royalVariety : Set (Fin 3 → ℂ) :=
  {x : Fin 3 → ℂ | ‖x 0‖ < 1 ∧ ‖x 1‖ < 1 ∧ x 2 = x 0 * x 1}

/-- Definitional unfolding of `royalVariety`. -/
lemma royalVariety_def :
    royalVariety = {x : Fin 3 → ℂ | ‖x 0‖ < 1 ∧ ‖x 1‖ < 1 ∧ x 2 = x 0 * x 1} := rfl

@[simp, grind =]
lemma mem_royalVariety_iff {x : Fin 3 → ℂ} :
    x ∈ royalVariety ↔ ‖x 0‖ < 1 ∧ ‖x 1‖ < 1 ∧ x 2 = x 0 * x 1 := Iff.rfl

/-- The diagonal symmetrized-bidisc retract slice
$\{(s/2, s/2, p) : (s, p) \in \mathbb{G}_2\} \subseteq \mathbb{E}$. -/
def tetrablockSymmetrizedSlice : Set (Fin 3 → ℂ) :=
  {x : Fin 3 → ℂ | ∃ sp ∈ Complex.symmetrizedBidisc,
    x = ![sp.1 / 2, sp.1 / 2, sp.2]}

/-- Definitional unfolding of `tetrablockSymmetrizedSlice`. -/
lemma tetrablockSymmetrizedSlice_def :
    tetrablockSymmetrizedSlice =
      {x : Fin 3 → ℂ | ∃ sp ∈ Complex.symmetrizedBidisc,
        x = ![sp.1 / 2, sp.1 / 2, sp.2]} := rfl

end ConcreteDomains

end Papers.arxiv_2406_18396
