module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. O. Ivanov, I. N. Mikhailov, A. A.
   Tuzhilin, "Gromov-Hausdorff Geometry of Metric Trees", arXiv:2412.18888v1,
   https://arxiv.org/abs/2412.18888. Original paper copyright (c) 2024 A. O. Ivanov,
   I. N. Mikhailov, A. A. Tuzhilin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Metric.GromovHausdorffCloud.Cloud
public import PaperLib.Geometry.Metric.GromovHausdorffCloud.HausdorffGeodesic
public import PaperLib.Topology.Hyperspace.NonemptyCloseds
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.Closeds
public import Papers.arxiv_2412_18888.EuclideanCoboundedness
public import Papers.arxiv_2412_18888.InfiniteMetricTrees
public import Papers.arxiv_2412_18888.SegmentMetricGraphs
public import Papers.arxiv_2412_18888.UltrametrizationAndKuratowski
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Hausdorff Geodesics and New Geodesics in Gromov–Hausdorff Clouds

This module formalizes under standard Lean axioms Sections 7 and 9 of A. O. Ivanov,
I. N. Mikhailov, and A. A. Tuzhilin, *Gromov–Hausdorff Geometry of Metric Trees*
(`arXiv:2412.18888v1`):

1. **Canonical Hausdorff geodesics (Section 7, Theorem 7.1, `\label{thm:HausdorffGeodesic}`)**:
   For nonempty closed subsets $A, B$ at finite Hausdorff distance $d = d_H(A, B) < \infty$ in a
   proper geodesic metric space $X$, the sets $C_t = B_t(A) \cap B_{d - t}(B)$ ($t \in [0, d]$)
   are nonempty and closed, and $t \mapsto C_t$ is a shortest geodesic in the Hausdorff hyperspace
   $\mathcal{C}(X)$ (`TopologicalSpace.NonemptyCloseds X` / `TopologicalSpace.Closeds X`). Also
   formalizes the counterexample (`literalProductHausdorffCurve_eq_empty_witness`) showing that
   the literal product typo $B_t(A) \cap B_{dt}(B)$ on line 454 fails nonemptiness on
   $A = \{0\}, B = \{2\} \subseteq \mathbb{R}$ at $t = 0$.
2. **New geodesics in Gromov–Hausdorff clouds (Section 9, Theorem 9.1, `\label{thm:HGHgeodesic}`)**:
   Whenever $X$ is a proper geodesic metric space and $A \subseteq X$ is a closed subset with
   $d_H(A, X) = d_{\mathrm{GH}}(A, X) < \infty$, the canonical Hausdorff geodesic connecting $A$
   and $X$ projects to a shortest geodesic (`TauCeti.IsGeodesicSegment`) in the cloud
   `Metric.GHCloud X` ($[X]$).
3. **Real line cloud and metric tree clouds (Theorem 9.2 `\label{thm:HausdEqGromovHausdR}`,
   Corollary 9.3 `\label{cor:Rgeodesic}`, Corollary 9.4 `\label{cor:infinitetreecloud}`)**:
   Proves $d_{\mathrm{GH}}(X, \mathbb{R}) = d_H(X, \mathbb{R})$ for every subset
   $X \subseteq \mathbb{R}$, deduces that canonical Hausdorff geodesics from closed cobounded
   subsets $X \subseteq \mathbb{R}$ to $\mathbb{R}$ are shortest geodesics in $[\mathbb{R}]$, and
   establishes the metric-tree cloud geodesic corollary under $d_H(X, T) < \infty$ (together with
   an explicit witness on $T = \mathbb{R}$ showing why $d_H(X, T) < \infty$ is necessary).
4. **Integer lattice $\mathbb{Z}^n_\infty \subseteq \mathbb{R}^n_\infty$ (Theorem 9.5
   `\label{thm:RninftyZninfty}` and final unlabelled Corollary)**:
   Proves $d_H(\mathbb{R}^n_\infty, \mathbb{Z}^n_\infty) =
   d_{\mathrm{GH}}(\mathbb{R}^n_\infty, \mathbb{Z}^n_\infty)$ via ultrametrization and deduces
   that the canonical Hausdorff geodesic from $\mathbb{Z}^n_\infty$ to $\mathbb{R}^n_\infty$ is a
   shortest geodesic in $[\mathbb{R}^n_\infty]$.

## Main declarations

- `Papers.arxiv_2412_18888.canonicalHausdorffCurve`,
  `Papers.arxiv_2412_18888.nonempty_canonicalHausdorffCurve`,
  `Papers.arxiv_2412_18888.hausdorffEDist_canonicalHausdorffCurve`,
  `Papers.arxiv_2412_18888.eVariationOn_canonicalHausdorffCloseds_eq`,
  `Papers.arxiv_2412_18888.isGeodesicSegment_canonicalHausdorffCurve`: canonical Hausdorff
  geodesic in $\mathcal{C}(X)$ (Theorem 7.1).
- `Papers.arxiv_2412_18888.literalProductHausdorffCurve`,
  `Papers.arxiv_2412_18888.literalProductHausdorffCurve_eq_empty_witness`: counterexample to the
  literal $B_t(A) \cap B_{dt}(B)$ typo on line 454.
- `Papers.arxiv_2412_18888.ghCloudCanonicalCurve`,
  `Papers.arxiv_2412_18888.isGeodesicSegment_ghCloudCanonicalCurve`,
  `Papers.arxiv_2412_18888.eVariationOn_ghCloudCanonicalCurve_eq`: shortest geodesic in
  `Metric.GHCloud X` (Theorem 9.1).
- `Papers.arxiv_2412_18888.correspondenceEGHDist_real_eq_hausdorffEDist`,
  `Papers.arxiv_2412_18888.isGeodesicSegment_ghCloudCanonicalCurve_real`,
  `Papers.arxiv_2412_18888.isGeodesicSegment_ghCloudCanonicalCurve_metricTree`,
  `Papers.arxiv_2412_18888.infiniteHausdorffDistZeroBoundaryWitness`: real-line and metric-tree
  cloud geodesics (Theorem 9.2, Corollary 9.3, Corollary 9.4).
- `Papers.arxiv_2412_18888.RealLinfty`, `Papers.arxiv_2412_18888.intLatticeLinfty`,
  `Papers.arxiv_2412_18888.correspondenceEGHDist_intLatticeLinfty_eq_hausdorffEDist`,
  `Papers.arxiv_2412_18888.isGeodesicSegment_ghCloudCanonicalCurve_intLatticeLinfty`:
  $\mathbb{Z}^n_\infty \subseteq \mathbb{R}^n_\infty$ distance equality and cloud geodesic
  (Theorem 9.5 and final unlabelled Corollary).

## Source correspondence

- Section 7, Theorem 7.1 (`\label{thm:HausdorffGeodesic}`, `main.tex`, lines 454–474):
  `canonicalHausdorffCurve`, `nonempty_canonicalHausdorffCurve`,
  `isClosed_canonicalHausdorffCurve`, `hausdorffEDist_canonicalHausdorffCurve`,
  `hausdorffDist_canonicalHausdorffCurve`, `eVariationOn_canonicalHausdorffCloseds_eq`,
  `HausdorffFiniteComponent`, `isGeodesicSegment_canonicalHausdorffCurve`,
  `literalProductHausdorffCurve_eq_empty_witness`.
- Section 9, Theorem 9.1 (`\label{thm:HGHgeodesic}`, `main.tex`, lines 548–559):
  `ghCloudCanonicalCurve`, `correspondenceEGHDist_canonicalHausdorffCurve_univ_lt_top`,
  `isGeodesicSegment_ghCloudCanonicalCurve`, `eVariationOn_ghCloudCanonicalCurve_eq`.
- Section 9, Theorem 9.2 (`\label{thm:HausdEqGromovHausdR}`, `main.tex`, lines 561–569):
  `correspondenceEGHDist_real_eq_hausdorffEDist`,
  `toReal_correspondenceEGHDist_real_eq_hausdorffDist`.
- Section 9, Corollary 9.3 (`\label{cor:Rgeodesic}`, `main.tex`, lines 571–577):
  `isGeodesicSegment_ghCloudCanonicalCurve_real`.
- Section 9, Corollary 9.4 (`\label{cor:infinitetreecloud}`, `main.tex`, lines 579–585):
  `isGeodesicSegment_ghCloudCanonicalCurve_metricTree`,
  `isGeodesicSegment_ghCloudCanonicalCurve_segmentTree`,
  `infiniteHausdorffDistZeroBoundaryWitness`.
- Section 9, Theorem 9.5 (`\label{thm:RninftyZninfty}`, `main.tex`, lines 587–597) and final
  unlabelled Corollary (`main.tex`, lines 599–605): `RealLinfty`, `intLatticeLinfty`,
  `correspondenceEGHDist_intLatticeLinfty_eq_hausdorffEDist`,
  `isGeodesicSegment_ghCloudCanonicalCurve_intLatticeLinfty`.
-/

public section

noncomputable section

open Set Metric
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_18888

private def univIsometryEquiv (X : Type*) [PseudoMetricSpace X] : (Set.univ : Set X) ≃ᵢ X where
  toEquiv := Equiv.Set.univ X
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

private def setCongrIsometryEquiv {X : Type*} [PseudoMetricSpace X] {A B : Set X} (h : A = B) :
    A ≃ᵢ B where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

private lemma correspondenceEGHDist_congr_left {X X' Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace X'] [PseudoMetricSpace Y] (e : X ≃ᵢ X') :
    Metric.correspondenceEGHDist X Y = Metric.correspondenceEGHDist X' Y := by
  rw [Metric.correspondenceEGHDist_comm, Metric.correspondenceEGHDist_congr_right e,
    Metric.correspondenceEGHDist_comm]

/-- Rescaling $[0, 1]$ by `Metric.hausdorffDist A B` lands in `[0, Metric.hausdorffDist A B]`. -/
theorem mul_hausdorffDist_mem_Icc {X : Type*} [PseudoMetricSpace X] {A B : Set X}
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    τ * Metric.hausdorffDist A B ∈ Set.Icc 0 (Metric.hausdorffDist A B) :=
  ⟨mul_nonneg hτ.1 Metric.hausdorffDist_nonneg,
    mul_le_of_le_one_left Metric.hausdorffDist_nonneg hτ.2⟩

private lemma isClosed_of_inter_closedBall_finite {X : Type*} [MetricSpace X] {S : Set X}
    (hfin : ∀ a : X, (S ∩ Metric.closedBall a 1).Finite) : IsClosed S := by
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun a ha ↦ ?_) subset_closure
  have hmem : a ∈ closure (S ∩ Metric.closedBall a 1) := by
    rw [mem_closure_iff_nhds] at ha ⊢
    intro U hU
    exact ha (U ∩ Metric.closedBall a 1)
      (Filter.inter_mem hU (Metric.closedBall_mem_nhds a zero_lt_one))
      |> fun ⟨x, hxU, hxS⟩ ↦ ⟨x, hxU.1, hxS, hxU.2⟩
  rw [(hfin a).isClosed.closure_eq] at hmem
  exact hmem.1

/-! ### 1. Section 7: Canonical Hausdorff Geodesics in $\mathcal{C}(X)$ -/

section CanonicalHausdorffGeodesics

/-- The canonical Hausdorff geodesic family $C_t = B_t(A) \cap B_{d - t}(B)$ in a metric space
$X$, where $d = d_H(A, B)$. -/
@[expose] def canonicalHausdorffCurve {X : Type*} [MetricSpace X] (A B : Set X) (t : ℝ) : Set X :=
  Metric.canonicalHausdorffGeodesic A B t

/-- Equational unfolding of `canonicalHausdorffCurve` in terms of `closedNeighborhood`. -/
theorem canonicalHausdorffCurve_eq_inter_closedNeighborhood {X : Type*} [MetricSpace X]
    [ProperSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist A B)) :
    canonicalHausdorffCurve A B t =
      closedNeighborhood t A ∩ closedNeighborhood (Metric.hausdorffDist A B - t) B := by
  have h1 : Metric.closedBallUnion t A = closedNeighborhood t A := by
    rw [Metric.closedBallUnion_eq_cthickening hA hAne ht.1, closedNeighborhood_eq_cthickening]
  have h2 : Metric.closedBallUnion (Metric.hausdorffDist A B - t) B =
      closedNeighborhood (Metric.hausdorffDist A B - t) B := by
    rw [Metric.closedBallUnion_eq_cthickening hB hBne (sub_nonneg.mpr ht.2),
      closedNeighborhood_eq_cthickening]
  rw [canonicalHausdorffCurve, Metric.canonicalHausdorffGeodesic_def, h1, h2]

/-- Literal product formula $B_t(A) \cap B_{dt}(B)$ printed on line 454 of `main.tex`. -/
def literalProductHausdorffCurve {X : Type*} [MetricSpace X] (A B : Set X) (t : ℝ) : Set X :=
  closedNeighborhood t A ∩ closedNeighborhood (Metric.hausdorffDist A B * t) B

/-- Counterexample to the literal $B_t(A) \cap B_{dt}(B)$ typo on line 454: for
$A = \{0\}$ and $B = \{2\}$ in $\mathbb{R}$, $d_H(A, B) = 2$, so $0 \in [0, d_H(A, B)]$, yet
$B_0(A) \cap B_{d \cdot 0}(B) = \{0\} \cap \{2\} = \emptyset$. -/
theorem literalProductHausdorffCurve_eq_empty_witness :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Metric.hausdorffDist ({0} : Set ℝ) {2}) ∧
      literalProductHausdorffCurve ({0} : Set ℝ) {2} 0 = ∅ := by
  have hd : Metric.hausdorffDist ({0} : Set ℝ) {2} = 2 := by
    rw [Metric.hausdorffDist_singleton, Real.dist_eq]; norm_num
  refine ⟨⟨le_rfl, by rw [hd]; norm_num⟩, ?_⟩
  ext x
  simp only [literalProductHausdorffCurve, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
    not_and, mul_zero, closedNeighborhood_eq_cthickening, Metric.cthickening_zero,
    isClosed_singleton.closure_eq, Set.mem_singleton_iff]
  rintro rfl
  norm_num

/-- Each set $C_t$ ($t \in [0, d_H(A, B)]$) along the canonical Hausdorff curve is closed. -/
theorem isClosed_canonicalHausdorffCurve {X : Type*} [MetricSpace X] [ProperSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist A B)) :
    IsClosed (canonicalHausdorffCurve A B t) :=
  Metric.isClosed_canonicalHausdorffGeodesic hA hB hAne hBne ht

/-- Endpoint identity $C_0 = A$ when $A, B$ are closed, $B$ is nonempty,
and $d_H(A, B) < \infty$. -/
theorem canonicalHausdorffCurve_zero {X : Type*} [MetricSpace X] [ProperSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hBne : B.Nonempty)
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    canonicalHausdorffCurve A B 0 = A :=
  Metric.canonicalHausdorffGeodesic_zero hA hB hBne hfin

/-- Endpoint identity $C_{d_H(A, B)} = B$ when $A, B$ are closed, $A$ is nonempty, and
$d_H(A, B) < \infty$. -/
theorem canonicalHausdorffCurve_hausdorffDist {X : Type*} [MetricSpace X] [ProperSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAne : A.Nonempty)
    (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    canonicalHausdorffCurve A B (Metric.hausdorffDist A B) = B :=
  Metric.canonicalHausdorffGeodesic_self hA hB hAne hfin

/-- Theorem 7.1 (`\label{thm:HausdorffGeodesic}`), part 1: in a proper geodesic metric space $X$,
for nonempty closed subsets $A, B \subseteq X$ with $d_H(A, B) < \infty$, every $C_t$
($t \in [0, d_H(A, B)]$) is nonempty. -/
theorem nonempty_canonicalHausdorffCurve {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist A B)) :
    (canonicalHausdorffCurve A B t).Nonempty :=
  Metric.canonicalHausdorffGeodesic_nonempty hA hB hAne hBne hfin ht

/-- Theorem 7.1 (`\label{thm:HausdorffGeodesic}`), extended Hausdorff distance along $C_t$:
$\mathrm{ed}_H(C_s, C_t) = \mathrm{ENNReal.ofReal}\,|s - t|$ for all $s, t \in [0, d_H(A, B)]$. -/
theorem hausdorffEDist_canonicalHausdorffCurve {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 (Metric.hausdorffDist A B))
    (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist A B)) :
    Metric.hausdorffEDist (canonicalHausdorffCurve A B s) (canonicalHausdorffCurve A B t) =
      ENNReal.ofReal |s - t| :=
  Metric.hausdorffEDist_canonicalHausdorffGeodesic hA hB hAne hBne hfin hs ht

/-- Theorem 7.1 (`\label{thm:HausdorffGeodesic}`), real Hausdorff distance along $C_t$:
$d_H(C_s, C_t) = |s - t|$ for all $s, t \in [0, d_H(A, B)]$. -/
theorem hausdorffDist_canonicalHausdorffCurve {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 (Metric.hausdorffDist A B))
    (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist A B)) :
    Metric.hausdorffDist (canonicalHausdorffCurve A B s) (canonicalHausdorffCurve A B t) =
      |s - t| :=
  Metric.hausdorffDist_canonicalHausdorffGeodesic hA hB hAne hBne hfin hs ht

/-- Bundle $C_t$ ($t \in [0, d_H(A, B)]$) as an element of the hyperspace
`TopologicalSpace.NonemptyCloseds X` of nonempty closed subsets of $X$. -/
def canonicalHausdorffNonemptyCloseds {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤)
    (t : Set.Icc 0 (Metric.hausdorffDist A B)) : TopologicalSpace.NonemptyCloseds X :=
  ⟨Metric.canonicalHausdorffGeodesicCloseds hA hB hAne hBne t,
    nonempty_canonicalHausdorffCurve hA hB hAne hBne hfin t.2⟩

/-- Carrier of `canonicalHausdorffNonemptyCloseds` is `canonicalHausdorffCurve`. -/
@[simp] theorem coe_canonicalHausdorffNonemptyCloseds {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤)
    (t : Set.Icc 0 (Metric.hausdorffDist A B)) :
    ((canonicalHausdorffNonemptyCloseds hA hB hAne hBne hfin t :
      TopologicalSpace.NonemptyCloseds X) : Set X) = canonicalHausdorffCurve A B t := by
  rfl

/-- Unit-interval parameterization $\tau \mapsto C_{\tau d}$ of the canonical Hausdorff geodesic
in `TopologicalSpace.Closeds X`, clamped to $[0, d]$ outside $[0, 1]$. -/
@[expose] def canonicalHausdorffClosedsParam {X : Type*} [MetricSpace X] [ProperSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (τ : ℝ) : TopologicalSpace.Closeds X :=
  Metric.canonicalHausdorffGeodesicCloseds hA hB hAne hBne
    ⟨max 0 (min 1 τ) * Metric.hausdorffDist A B,
      mul_hausdorffDist_mem_Icc (X := X) ⟨le_max_left _ _,
        max_le zero_le_one (min_le_left _ _)⟩⟩

/-- Theorem 7.1 (`\label{thm:HausdorffGeodesic}`), shortest-curve length in $\mathcal{C}(X)$:
the extended variation of $\tau \mapsto C_{\tau d}$ on $[0, 1]$ equals the Hausdorff distance
$d_H(A, B) = \mathrm{edist}(C_0, C_1)$ between its endpoints. -/
theorem eVariationOn_canonicalHausdorffCloseds_eq {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    eVariationOn (canonicalHausdorffClosedsParam hA hB hAne hBne) (Set.Icc 0 1) =
      Metric.hausdorffEDist A B := by
  let γ := canonicalHausdorffClosedsParam hA hB hAne hBne
  have hγ0 : (γ 0 : Set X) = A := by
    have h0 : max (0 : ℝ) (min 1 0) * Metric.hausdorffDist A B = 0 := by norm_num
    dsimp only [γ, canonicalHausdorffClosedsParam]
    rw [Metric.coe_canonicalHausdorffGeodesicCloseds]
    dsimp only
    rw [h0]
    exact Metric.canonicalHausdorffGeodesic_zero hA hB hBne hfin
  have hγ1 : (γ 1 : Set X) = B := by
    have h1 : max (0 : ℝ) (min 1 1) * Metric.hausdorffDist A B = Metric.hausdorffDist A B := by
      norm_num
    dsimp only [γ, canonicalHausdorffClosedsParam]
    rw [Metric.coe_canonicalHausdorffGeodesicCloseds]
    dsimp only
    rw [h1]
    exact Metric.canonicalHausdorffGeodesic_self hA hB hAne hfin
  have hlip : LipschitzOnWith (Metric.hausdorffDist A B).toNNReal γ (Set.Icc 0 1) := by
    intro s hs t ht
    have hs' : max (0 : ℝ) (min 1 s) = s := by rw [min_eq_right hs.2, max_eq_right hs.1]
    have ht' : max (0 : ℝ) (min 1 t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
    have hed : edist (γ s) (γ t) = ENNReal.ofReal (|s - t| * Metric.hausdorffDist A B) := by
      dsimp only [γ, canonicalHausdorffClosedsParam]
      rw [Metric.edist_canonicalHausdorffGeodesicCloseds (X := X) hA hB hAne hBne hfin]
      dsimp only
      rw [hs', ht', ← sub_mul, abs_mul, abs_of_nonneg Metric.hausdorffDist_nonneg]
    rw [hed, edist_dist, Real.dist_eq,
      ENNReal.ofReal_mul' Metric.hausdorffDist_nonneg, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ Metric.hausdorffDist_nonneg, mul_comm]
  refine le_antisymm ?_ ?_
  · have hcomp := hlip.comp_eVariationOn_le (mapsTo_id (Set.Icc (0 : ℝ) 1))
    rw [eVariationOn_id_Icc, ENNReal.ofNNReal_toNNReal, sub_zero, ENNReal.ofReal_one, mul_one,
      Metric.hausdorffDist, ENNReal.ofReal_toReal hfin] at hcomp
    exact hcomp
  · have hle := eVariationOn.edist_le γ
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hed01 : edist (γ 0) (γ 1) = Metric.hausdorffEDist A B := by
      change Metric.hausdorffEDist (γ 0 : Set X) (γ 1 : Set X) = Metric.hausdorffEDist A B
      rw [hγ0, hγ1]
    rwa [hed01] at hle

/-- The finite Hausdorff distance component $\mathcal{C}_A(X) = \{S \in \mathcal{C}(X) :
d_H(S, A) < \infty\}$ of nonempty closed subsets of $X$. -/
@[expose] def HausdorffFiniteComponent {X : Type*} [PseudoEMetricSpace X] (A : Set X) : Type _ :=
  {S : TopologicalSpace.Closeds X //
    (S : Set X).Nonempty ∧ Metric.hausdorffEDist (S : Set X) A ≠ ⊤}

/-- Hausdorff distance `Metric.hausdorffDist` makes `HausdorffFiniteComponent A` a `MetricSpace`. -/
noncomputable instance instMetricSpaceHausdorffFiniteComponent {X : Type*} [MetricSpace X]
    (A : Set X) : MetricSpace (HausdorffFiniteComponent A) where
  dist S₁ S₂ := Metric.hausdorffDist (S₁.1 : Set X) (S₂.1 : Set X)
  dist_self _ := Metric.hausdorffDist_self_zero
  dist_comm _ _ := Metric.hausdorffDist_comm
  dist_triangle S₁ S₂ S₃ := by
    have h12 : Metric.hausdorffEDist (S₁.1 : Set X) (S₂.1 : Set X) ≠ ⊤ := by
      intro htop
      have hle : Metric.hausdorffEDist (S₁.1 : Set X) (S₂.1 : Set X) ≤
          Metric.hausdorffEDist (S₁.1 : Set X) A + Metric.hausdorffEDist A (S₂.1 : Set X) :=
        Metric.hausdorffEDist_triangle
      rw [Metric.hausdorffEDist_comm (s := A), htop] at hle
      exact ENNReal.add_ne_top.mpr ⟨S₁.2.2, S₂.2.2⟩ (top_unique hle)
    exact Metric.hausdorffDist_triangle h12
  eq_of_dist_eq_zero {S₁ S₂} h0 := by
    have h12 : Metric.hausdorffEDist (S₁.1 : Set X) (S₂.1 : Set X) ≠ ⊤ := by
      intro htop
      have hle : Metric.hausdorffEDist (S₁.1 : Set X) (S₂.1 : Set X) ≤
          Metric.hausdorffEDist (S₁.1 : Set X) A + Metric.hausdorffEDist A (S₂.1 : Set X) :=
        Metric.hausdorffEDist_triangle
      rw [Metric.hausdorffEDist_comm (s := A), htop] at hle
      exact ENNReal.add_ne_top.mpr ⟨S₁.2.2, S₂.2.2⟩ (top_unique hle)
    have hset : (S₁.1 : Set X) = (S₂.1 : Set X) :=
      (Metric.hausdorffDist_eq_zero_iff_eq_of_isClosed S₁.1.isClosed S₂.1.isClosed h12).mp h0
    exact Subtype.ext (SetLike.ext_iff.mpr (Set.ext_iff.mp hset))

/-- Lift $C_t$ ($t \in [0, d_H(A, B)]$) into `HausdorffFiniteComponent A`. -/
@[expose] def canonicalHausdorffComponentPoint {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist A B)) : HausdorffFiniteComponent A :=
  ⟨Metric.canonicalHausdorffGeodesicCloseds hA hB hAne hBne ⟨t, ht⟩,
    nonempty_canonicalHausdorffCurve hA hB hAne hBne hfin ht, by
      have h0 : (0 : ℝ) ∈ Set.Icc 0 (Metric.hausdorffDist A B) :=
        ⟨le_rfl, Metric.hausdorffDist_nonneg⟩
      have heq := hausdorffEDist_canonicalHausdorffCurve hA hB hAne hBne hfin ht h0
      rw [canonicalHausdorffCurve_zero hA hB hBne hfin] at heq
      rw [Metric.coe_canonicalHausdorffGeodesicCloseds]
      exact heq.trans_ne ENNReal.ofReal_ne_top⟩

/-- Theorem 7.1 (`\label{thm:HausdorffGeodesic}`), metric geodesic statement: inside the finite
Hausdorff component $\mathcal{C}_A(X)$ (`HausdorffFiniteComponent A`), the reparameterized
canonical curve $\tau \mapsto C_{\tau d}$ is a shortest geodesic (`TauCeti.IsGeodesicSegment`)
from $A$ to $B$. -/
theorem isGeodesicSegment_canonicalHausdorffCurve {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) (hfin : Metric.hausdorffEDist A B ≠ ⊤) :
    TauCeti.IsGeodesicSegment
      (fun τ : ℝ ↦ canonicalHausdorffComponentPoint hA hB hAne hBne hfin
        (mul_hausdorffDist_mem_Icc (X := X)
          ⟨le_max_left 0 (min 1 τ), max_le zero_le_one (min_le_left 1 τ)⟩))
      (canonicalHausdorffComponentPoint hA hB hAne hBne hfin ⟨le_rfl, Metric.hausdorffDist_nonneg⟩)
      (canonicalHausdorffComponentPoint hA hB hAne hBne hfin
        ⟨Metric.hausdorffDist_nonneg, le_rfl⟩) := by
  refine TauCeti.isGeodesicSegment_of_dist_le ?_ ?_ ?_
  · have h0 : max (0 : ℝ) (min 1 0) * Metric.hausdorffDist A B = 0 := by norm_num
    simp only [h0]
  · have h1 : max (0 : ℝ) (min 1 1) * Metric.hausdorffDist A B = Metric.hausdorffDist A B := by
      norm_num
    simp only [h1]
  · intro s hs t ht hst
    have hs' : max (0 : ℝ) (min 1 s) = s := by rw [min_eq_right hs.2, max_eq_right hs.1]
    have ht' : max (0 : ℝ) (min 1 t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
    change Metric.hausdorffDist
      (canonicalHausdorffCurve A B (max 0 (min 1 s) * Metric.hausdorffDist A B))
      (canonicalHausdorffCurve A B (max 0 (min 1 t) * Metric.hausdorffDist A B)) ≤
      (t - s) * Metric.hausdorffDist
        (canonicalHausdorffCurve A B 0) (canonicalHausdorffCurve A B (Metric.hausdorffDist A B))
    rw [hs', ht', canonicalHausdorffCurve_zero hA hB hBne hfin,
      canonicalHausdorffCurve_hausdorffDist hA hB hAne hfin,
      hausdorffDist_canonicalHausdorffCurve hA hB hAne hBne hfin
        (mul_hausdorffDist_mem_Icc (X := X) hs) (mul_hausdorffDist_mem_Icc (X := X) ht),
      ← sub_mul, abs_mul (s - t), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst),
      abs_of_nonneg Metric.hausdorffDist_nonneg]

end CanonicalHausdorffGeodesics

/-! ### 2. Section 9, Theorem 9.1: Shortest Geodesics in Gromov–Hausdorff Clouds -/

section CloudGeodesicsSection9

/-- If a subset $A \subseteq X$ is at finite extended Hausdorff distance from `Set.univ`, then
$A$ is nonempty whenever $X$ is nonempty. -/
theorem nonempty_of_hausdorffEDist_univ_ne_top {X : Type*} [PseudoEMetricSpace X] [Nonempty X]
    {A : Set X} (hfin : Metric.hausdorffEDist A (Set.univ : Set X) ≠ ⊤) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty] at hA
  rw [hA, Metric.hausdorffEDist_comm, Metric.hausdorffEDist_empty Set.univ_nonempty] at hfin
  exact hfin rfl

/-- Along the canonical Hausdorff geodesic between a closed nonempty subset $A \subseteq X$ and
`Set.univ` ($d_H(A, X) < \infty$), the correspondence Gromov–Hausdorff distance to $X$ is finite
for every $t \in [0, d_H(A, X)]$. -/
theorem correspondenceEGHDist_canonicalHausdorffCurve_univ_lt_top {X : Type*} [MetricSpace X]
    [ProperSpace X] [TauCeti.IsGeodesicSpace X] {A : Set X} (hA : IsClosed A) (hAne : A.Nonempty)
    (hfin : Metric.hausdorffEDist A (Set.univ : Set X) ≠ ⊤)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Metric.hausdorffDist A (Set.univ : Set X))) :
    Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) t) X < ⊤ := by
  have : Nonempty X := ⟨hAne.some⟩
  have hle :
      Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) t) X ≤
        Metric.hausdorffEDist
          (canonicalHausdorffCurve A (Set.univ : Set X) t) (Set.univ : Set X) := by
    rw [← Metric.correspondenceEGHDist_congr_right (univIsometryEquiv X)]
    exact correspondenceEGHDist_subtype_le_hausdorffEDist _ (Set.univ : Set X)
  have hts : Metric.hausdorffEDist (canonicalHausdorffCurve A (Set.univ : Set X) t)
      (Set.univ : Set X) = ENNReal.ofReal (Metric.hausdorffDist A (Set.univ : Set X) - t) := by
    have hself := canonicalHausdorffCurve_hausdorffDist hA isClosed_univ hAne hfin
    have heq := hausdorffEDist_canonicalHausdorffCurve hA isClosed_univ hAne Set.univ_nonempty
      hfin ht ⟨Metric.hausdorffDist_nonneg, le_rfl⟩
    rw [hself, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at heq
    exact heq
  exact (hle.trans_eq hts).trans_lt ENNReal.ofReal_lt_top

/-- Lift a nonempty subset $A \subseteq X$ with
$\mathrm{ed}_{\mathrm{GH}}^{\mathrm{corr}}(A, X) < \infty$ to `Metric.GHCloud X`. -/
def ghCloudOfNonemptySubset {X : Type*} [MetricSpace X] {A : Set X} (hAne : A.Nonempty)
    (hAfin : Metric.correspondenceEGHDist A X < ⊤) : Metric.GHCloud X :=
  let _ : Nonempty A := hAne.to_subtype
  Metric.GHCloud.mkOfFinite A hAfin

/-- Basepoint $[X]$ of `Metric.GHCloud X` witnessed by a nonempty subset $A \subseteq X$. -/
def ghCloudBasepointOfNonempty {X : Type*} [MetricSpace X] {A : Set X} (hAne : A.Nonempty) :
    Metric.GHCloud X :=
  let _ : Nonempty X := ⟨hAne.some⟩
  Metric.GHCloud.basepoint

/-- Unit-interval canonical Hausdorff curve $\tau \mapsto [C_{\tau d}] \in [X]$ in the
Gromov–Hausdorff cloud `Metric.GHCloud X` connecting $A$ ($\tau = 0$) to $X$ ($\tau = 1$). -/
def ghCloudCanonicalCurve {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A : Set X} (hA : IsClosed A) (hAne : A.Nonempty)
    (hfin : Metric.hausdorffEDist A (Set.univ : Set X) ≠ ⊤) (τ : ℝ) : Metric.GHCloud X :=
  let _ : Nonempty X := ⟨hAne.some⟩
  let t : ℝ := max 0 (min 1 τ) * Metric.hausdorffDist A (Set.univ : Set X)
  have ht : t ∈ Set.Icc 0 (Metric.hausdorffDist A (Set.univ : Set X)) :=
    mul_hausdorffDist_mem_Icc (X := X)
      ⟨le_max_left 0 (min 1 τ), max_le zero_le_one (min_le_left 1 τ)⟩
  let _ : Nonempty (canonicalHausdorffCurve A (Set.univ : Set X) t) :=
    (nonempty_canonicalHausdorffCurve hA isClosed_univ hAne Set.univ_nonempty hfin ht).to_subtype
  Metric.GHCloud.mkOfFinite (canonicalHausdorffCurve A (Set.univ : Set X) t)
    (correspondenceEGHDist_canonicalHausdorffCurve_univ_lt_top hA hAne hfin ht)

/-- At $\tau = 0$, `ghCloudCanonicalCurve` equals `ghCloudOfNonemptySubset hAne hAfin` ($[A]$). -/
theorem ghCloudCanonicalCurve_zero {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A : Set X} (hA : IsClosed A) (hAne : A.Nonempty)
    (hfin : Metric.hausdorffEDist A (Set.univ : Set X) ≠ ⊤)
    (hAfin : Metric.correspondenceEGHDist A X < ⊤) :
    ghCloudCanonicalCurve hA hAne hfin 0 = ghCloudOfNonemptySubset hAne hAfin := by
  let _ : Nonempty X := ⟨hAne.some⟩
  let _ : Nonempty A := hAne.to_subtype
  have h0 : max (0 : ℝ) (min 1 0) * Metric.hausdorffDist A (Set.univ : Set X) = 0 := by norm_num
  have hC0 : canonicalHausdorffCurve A (Set.univ : Set X) 0 = A :=
    canonicalHausdorffCurve_zero hA isClosed_univ Set.univ_nonempty hfin
  have hset : canonicalHausdorffCurve A (Set.univ : Set X)
      (max 0 (min 1 0) * Metric.hausdorffDist A (Set.univ : Set X)) = A := by rw [h0, hC0]
  let _ : Nonempty (canonicalHausdorffCurve A (Set.univ : Set X)
      (max 0 (min 1 0) * Metric.hausdorffDist A (Set.univ : Set X))) :=
    (hset ▸ hAne).to_subtype
  dsimp only [ghCloudCanonicalCurve, ghCloudOfNonemptySubset]
  apply (Metric.GHCloud.mkOfFinite_eq_iff _ _).mpr
  rw [correspondenceEGHDist_congr_left (setCongrIsometryEquiv hset)]
  exact Metric.correspondenceEGHDist_self A

/-- At $\tau = 1$, `ghCloudCanonicalCurve` equals `ghCloudBasepointOfNonempty hAne` ($[X]$). -/
theorem ghCloudCanonicalCurve_one {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A : Set X} (hA : IsClosed A) (hAne : A.Nonempty)
    (hfin : Metric.hausdorffEDist A (Set.univ : Set X) ≠ ⊤) :
    ghCloudCanonicalCurve hA hAne hfin 1 = ghCloudBasepointOfNonempty hAne := by
  let _ : Nonempty X := ⟨hAne.some⟩
  have h1 : max (0 : ℝ) (min 1 1) * Metric.hausdorffDist A (Set.univ : Set X) =
      Metric.hausdorffDist A (Set.univ : Set X) := by norm_num
  have hC1 : canonicalHausdorffCurve A (Set.univ : Set X)
      (Metric.hausdorffDist A (Set.univ : Set X)) = Set.univ :=
    canonicalHausdorffCurve_hausdorffDist hA isClosed_univ hAne hfin
  have hset : canonicalHausdorffCurve A (Set.univ : Set X)
      (max 0 (min 1 1) * Metric.hausdorffDist A (Set.univ : Set X)) = Set.univ := by rw [h1, hC1]
  let _ : Nonempty (canonicalHausdorffCurve A (Set.univ : Set X)
      (max 0 (min 1 1) * Metric.hausdorffDist A (Set.univ : Set X))) :=
    (hset ▸ Set.univ_nonempty).to_subtype
  dsimp only [ghCloudCanonicalCurve, ghCloudBasepointOfNonempty]
  rw [Metric.GHCloud.basepoint_def]
  apply (Metric.GHCloud.mkOfFinite_eq_iff _ _).mpr
  rw [correspondenceEGHDist_congr_left
    ((setCongrIsometryEquiv hset).trans (univIsometryEquiv X))]
  exact Metric.correspondenceEGHDist_self X

/-- Pairwise distance along `ghCloudCanonicalCurve` in `Metric.GHCloud X` when
$d_{\mathrm{GH}}(A, X) = d_H(A, X) < \infty$:
$\mathrm{edist}([C_{\tau_1 d}], [C_{\tau_2 d}]) =
\mathrm{ENNReal.ofReal}(|\tau_1 - \tau_2| \cdot d_H(A, X))$. -/
theorem edist_ghCloudCanonicalCurve_eq {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A : Set X} (hA : IsClosed A) (hAne : A.Nonempty)
    (hfin : Metric.hausdorffEDist A (Set.univ : Set X) ≠ ⊤)
    (hEq : Metric.correspondenceEGHDist A X = Metric.hausdorffEDist A (Set.univ : Set X))
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1) :
    edist (ghCloudCanonicalCurve hA hAne hfin τ₁) (ghCloudCanonicalCurve hA hAne hfin τ₂) =
      ENNReal.ofReal (|τ₁ - τ₂| * Metric.hausdorffDist A (Set.univ : Set X)) := by
  wlog hle : τ₁ ≤ τ₂ generalizing τ₁ τ₂
  · rw [edist_comm, abs_sub_comm]
    exact this hτ₂ hτ₁ (le_of_not_ge hle)
  have : Nonempty X := ⟨hAne.some⟩
  let d := Metric.hausdorffDist A (Set.univ : Set X)
  have hd_nonneg : 0 ≤ d := Metric.hausdorffDist_nonneg
  have h1 : max (0 : ℝ) (min 1 τ₁) = τ₁ := by rw [min_eq_right hτ₁.2, max_eq_right hτ₁.1]
  have h2 : max (0 : ℝ) (min 1 τ₂) = τ₂ := by rw [min_eq_right hτ₂.2, max_eq_right hτ₂.1]
  have ht₁ : τ₁ * d ∈ Set.Icc 0 d := mul_hausdorffDist_mem_Icc (X := X) hτ₁
  have ht₂ : τ₂ * d ∈ Set.Icc 0 d := mul_hausdorffDist_mem_Icc (X := X) hτ₂
  have h0 : (0 : ℝ) ∈ Set.Icc 0 d := ⟨le_rfl, hd_nonneg⟩
  have hd_mem : d ∈ Set.Icc 0 d := ⟨hd_nonneg, le_rfl⟩
  have hC0 : canonicalHausdorffCurve A (Set.univ : Set X) 0 = A :=
    canonicalHausdorffCurve_zero hA isClosed_univ Set.univ_nonempty hfin
  have hCd : canonicalHausdorffCurve A (Set.univ : Set X) d = Set.univ :=
    canonicalHausdorffCurve_hausdorffDist hA isClosed_univ hAne hfin
  have hsub_le : ∀ {s t : ℝ}, s ∈ Set.Icc 0 d → t ∈ Set.Icc 0 d → s ≤ t →
      Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) s)
        (canonicalHausdorffCurve A (Set.univ : Set X) t) ≤ ENNReal.ofReal (t - s) := by
    intro s t hs ht hst
    calc
      Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) s)
          (canonicalHausdorffCurve A (Set.univ : Set X) t)
        ≤ Metric.hausdorffEDist (canonicalHausdorffCurve A (Set.univ : Set X) s)
            (canonicalHausdorffCurve A (Set.univ : Set X) t) :=
          correspondenceEGHDist_subtype_le_hausdorffEDist
            (canonicalHausdorffCurve A (Set.univ : Set X) s)
            (canonicalHausdorffCurve A (Set.univ : Set X) t)
      _ = ENNReal.ofReal |s - t| :=
          hausdorffEDist_canonicalHausdorffCurve hA isClosed_univ hAne Set.univ_nonempty hfin hs ht
      _ = ENNReal.ofReal (t - s) := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  have hU1 : Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) 0)
      (canonicalHausdorffCurve A (Set.univ : Set X) (τ₁ * d)) ≤ ENNReal.ofReal (τ₁ * d) := by
    simpa only [sub_zero] using hsub_le h0 ht₁ ht₁.1
  have hU2 : Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) (τ₁ * d))
      (canonicalHausdorffCurve A (Set.univ : Set X) (τ₂ * d)) ≤
      ENNReal.ofReal (τ₂ * d - τ₁ * d) :=
    hsub_le ht₁ ht₂ (mul_le_mul_of_nonneg_right hle hd_nonneg)
  have hU3 : Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) (τ₂ * d))
      (canonicalHausdorffCurve A (Set.univ : Set X) d) ≤ ENNReal.ofReal (d - τ₂ * d) :=
    hsub_le ht₂ hd_mem ht₂.2
  have h_end : Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) 0)
      (canonicalHausdorffCurve A (Set.univ : Set X) d) = ENNReal.ofReal d := by
    rw [hC0, hCd, Metric.correspondenceEGHDist_congr_right (univIsometryEquiv X), hEq]
    exact (ENNReal.ofReal_toReal hfin).symm
  have htri : ENNReal.ofReal d ≤
      Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) 0)
        (canonicalHausdorffCurve A (Set.univ : Set X) (τ₁ * d)) +
      Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) (τ₁ * d))
        (canonicalHausdorffCurve A (Set.univ : Set X) (τ₂ * d)) +
      Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) (τ₂ * d))
        (canonicalHausdorffCurve A (Set.univ : Set X) d) := by
    rw [← h_end]
    refine (Metric.correspondenceEGHDist_triangle
      (canonicalHausdorffCurve A (Set.univ : Set X) 0)
      (canonicalHausdorffCurve A (Set.univ : Set X) (τ₂ * d))
      (canonicalHausdorffCurve A (Set.univ : Set X) d)).trans ?_
    exact add_le_add_left (Metric.correspondenceEGHDist_triangle
      (canonicalHausdorffCurve A (Set.univ : Set X) 0)
      (canonicalHausdorffCurve A (Set.univ : Set X) (τ₁ * d))
      (canonicalHausdorffCurve A (Set.univ : Set X) (τ₂ * d))) _
  have hsum_eq :
      ENNReal.ofReal (τ₁ * d) + ENNReal.ofReal (τ₂ * d - τ₁ * d) + ENNReal.ofReal (d - τ₂ * d) =
        ENNReal.ofReal d := by
    rw [← ENNReal.ofReal_add ht₁.1 (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hle hd_nonneg)),
      ← ENNReal.ofReal_add (by linarith [ht₁.1, mul_le_mul_of_nonneg_right hle hd_nonneg])
        (sub_nonneg.mpr ht₂.2)]
    ring_nf
  have hmid : Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) (τ₁ * d))
      (canonicalHausdorffCurve A (Set.univ : Set X) (τ₂ * d)) =
      ENNReal.ofReal (τ₂ * d - τ₁ * d) := by
    refine le_antisymm hU2 ?_
    by_contra hlt
    push Not at hlt
    have hstrict :
        Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) 0)
          (canonicalHausdorffCurve A (Set.univ : Set X) (τ₁ * d)) +
        Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) (τ₁ * d))
          (canonicalHausdorffCurve A (Set.univ : Set X) (τ₂ * d)) +
        Metric.correspondenceEGHDist (canonicalHausdorffCurve A (Set.univ : Set X) (τ₂ * d))
          (canonicalHausdorffCurve A (Set.univ : Set X) d) <
        ENNReal.ofReal (τ₁ * d) + ENNReal.ofReal (τ₂ * d - τ₁ * d) + ENNReal.ofReal (d - τ₂ * d) :=
      ENNReal.add_lt_add_of_lt_of_le (hU3.trans_lt ENNReal.ofReal_lt_top).ne
        (ENNReal.add_lt_add_of_le_of_lt (hU1.trans_lt ENNReal.ofReal_lt_top).ne hU1 hlt) hU3
    rw [hsum_eq] at hstrict
    exact (htri.trans_lt hstrict).false
  have heq_sub1 : canonicalHausdorffCurve A (Set.univ : Set X)
      (max 0 (min 1 τ₁) * d) = canonicalHausdorffCurve A (Set.univ : Set X) (τ₁ * d) := by rw [h1]
  have heq_sub2 : canonicalHausdorffCurve A (Set.univ : Set X)
      (max 0 (min 1 τ₂) * d) = canonicalHausdorffCurve A (Set.univ : Set X) (τ₂ * d) := by rw [h2]
  have hmax1 : max 0 (min 1 τ₁) * d ∈ Set.Icc 0 d := h1.symm ▸ ht₁
  have hmax2 : max 0 (min 1 τ₂) * d ∈ Set.Icc 0 d := h2.symm ▸ ht₂
  let _ : Nonempty (canonicalHausdorffCurve A (Set.univ : Set X) (max 0 (min 1 τ₁) * d)) :=
    (nonempty_canonicalHausdorffCurve hA isClosed_univ hAne Set.univ_nonempty hfin hmax1).to_subtype
  let _ : Nonempty (canonicalHausdorffCurve A (Set.univ : Set X) (max 0 (min 1 τ₂) * d)) :=
    (nonempty_canonicalHausdorffCurve hA isClosed_univ hAne Set.univ_nonempty hfin hmax2).to_subtype
  dsimp only [ghCloudCanonicalCurve]
  rw [Metric.GHCloud.edist_mkOfFinite]
  rw [correspondenceEGHDist_congr_left (setCongrIsometryEquiv heq_sub1),
    Metric.correspondenceEGHDist_congr_right (setCongrIsometryEquiv heq_sub2), hmid]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), sub_mul]

/-- Theorem 9.1 (`\label{thm:HGHgeodesic}`), main geodesic statement: for any proper geodesic
metric space $X$ and closed nonempty subset $A \subseteq X$ with
$d_H(A, X) = d_{\mathrm{GH}}(A, X) < \infty$, the canonical Hausdorff geodesic connecting $A$ and
$X$ is a shortest geodesic (`TauCeti.IsGeodesicSegment`) in the cloud `Metric.GHCloud X` ($[X]$). -/
theorem isGeodesicSegment_ghCloudCanonicalCurve {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A : Set X} (hA : IsClosed A) (hAne : A.Nonempty)
    (hfin : Metric.hausdorffEDist A (Set.univ : Set X) ≠ ⊤)
    (hEq : Metric.correspondenceEGHDist A X = Metric.hausdorffEDist A (Set.univ : Set X)) :
    TauCeti.IsGeodesicSegment (ghCloudCanonicalCurve hA hAne hfin)
      (ghCloudOfNonemptySubset hAne (hEq ▸ hfin.lt_top))
      (ghCloudBasepointOfNonempty hAne) := by
  let hAfin : Metric.correspondenceEGHDist A X < ⊤ := hEq ▸ hfin.lt_top
  refine TauCeti.isGeodesicSegment_of_dist_le
    (ghCloudCanonicalCurve_zero hA hAne hfin hAfin)
    (ghCloudCanonicalCurve_one hA hAne hfin) ?_
  intro s hs t ht hst
  have hdist01 :
      dist (ghCloudOfNonemptySubset hAne hAfin) (ghCloudBasepointOfNonempty hAne) =
        Metric.hausdorffDist A (Set.univ : Set X) := by
    let _ : Nonempty A := hAne.to_subtype
    let _ : Nonempty X := ⟨hAne.some⟩
    dsimp only [ghCloudOfNonemptySubset, ghCloudBasepointOfNonempty]
    rw [Metric.GHCloud.basepoint_def, Metric.GHCloud.dist_mkOfFinite, hEq, Metric.hausdorffDist]
  rw [hdist01, dist_edist, edist_ghCloudCanonicalCurve_eq hA hAne hfin hEq hs ht,
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hst) Metric.hausdorffDist_nonneg)]

/-- Theorem 9.1 (`\label{thm:HGHgeodesic}`), curve-length identity: the length (`eVariationOn`)
of `ghCloudCanonicalCurve` on $[0, 1]$ in `Metric.GHCloud X` equals the distance between its
endpoints $[A]$ and $[X]$. -/
theorem eVariationOn_ghCloudCanonicalCurve_eq {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] {A : Set X} (hA : IsClosed A) (hAne : A.Nonempty)
    (hfin : Metric.hausdorffEDist A (Set.univ : Set X) ≠ ⊤)
    (hEq : Metric.correspondenceEGHDist A X = Metric.hausdorffEDist A (Set.univ : Set X)) :
    eVariationOn (ghCloudCanonicalCurve hA hAne hfin) (Set.Icc 0 1) =
      edist (ghCloudOfNonemptySubset hAne (hEq ▸ hfin.lt_top))
        (ghCloudBasepointOfNonempty hAne) :=
  (isGeodesicSegment_ghCloudCanonicalCurve hA hAne hfin hEq).eVariationOn_eq

end CloudGeodesicsSection9

/-! ### 3. Section 9, Theorem 9.2, Corollary 9.3, and Corollary 9.4: $\mathbb{R}$ and Metric
Trees -/

section RealLineAndMetricTreeClouds

/-- Theorem 9.2 (`\label{thm:HausdEqGromovHausdR}`, extended distance): for any subset
$X \subseteq \mathbb{R}$, $d_{\mathrm{GH}}(X, \mathbb{R}) = d_H(X, \mathbb{R})$. -/
theorem correspondenceEGHDist_real_eq_hausdorffEDist (X : Set ℝ) :
    Metric.correspondenceEGHDist X ℝ = Metric.hausdorffEDist X (Set.univ : Set ℝ) := by
  by_cases hfin : Metric.hausdorffEDist X (Set.univ : Set ℝ) = ⊤
  · rw [hfin]
    exact (correspondenceEGHDist_real_subset_eq_top_iff_hausdorffEDist_eq_top X).mpr hfin
  · have hAne : X.Nonempty := nonempty_of_hausdorffEDist_univ_ne_top hfin
    have hbd : relativeBoundary X = ∅ := by
      ext a
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ha
      let r : ℝ := Metric.hausdorffDist X (Set.univ : Set ℝ) + 1
      have hr_pos : 0 < r := by linarith [Metric.hausdorffDist_nonneg (s := X) (t := Set.univ)]
      have hlt : Metric.hausdorffEDist (Set.univ : Set ℝ) X < ENNReal.ofReal r := by
        rw [Metric.hausdorffEDist_comm, ← ENNReal.ofReal_toReal hfin]
        exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (lt_add_one _)
      obtain ⟨x, hxX, hxa⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt (Set.mem_univ (a - r)) hlt
      obtain ⟨y, hyX, hya⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt (Set.mem_univ (a + r)) hlt
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hr_pos, Real.dist_eq] at hxa hya
      have hxa' : x < a := by linarith [(abs_lt.mp hxa).1]
      have hya' : a < y := by linarith [(abs_lt.mp hya).2]
      have ha_mem : a ∈ metricSegment ℝ x y := by
        rw [Metric.mem_metricSegment_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq]
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        ring
      exact (mem_relativeBoundary_iff_forall_notMem_metricSegment.mp ha).2 x hxX y hyX ha_mem
    exact correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary hAne (Or.inl hbd)

/-- Theorem 9.2 (`\label{thm:HausdEqGromovHausdR}`, real distance): for any subset
$X \subseteq \mathbb{R}$,
$(d_{\mathrm{GH}}(X, \mathbb{R})).\mathrm{toReal} = d_H(X, \mathbb{R})$. -/
theorem toReal_correspondenceEGHDist_real_eq_hausdorffDist (X : Set ℝ) :
    (Metric.correspondenceEGHDist X ℝ).toReal = Metric.hausdorffDist X (Set.univ : Set ℝ) := by
  rw [Metric.hausdorffDist, correspondenceEGHDist_real_eq_hausdorffEDist X]

/-- Corollary 9.3 (`\label{cor:Rgeodesic}`): for any nonempty closed subset $X \subseteq \mathbb{R}$
with $d_{\mathrm{GH}}(X, \mathbb{R}) < \infty$, the canonical Hausdorff geodesic connecting $X$
and $\mathbb{R}$ is a shortest geodesic (`TauCeti.IsGeodesicSegment`) in the cloud
`Metric.GHCloud ℝ` ($[\mathbb{R}]$). -/
theorem isGeodesicSegment_ghCloudCanonicalCurve_real {X : Set ℝ} (hX : IsClosed X)
    (hfin : Metric.correspondenceEGHDist X ℝ < ⊤) :
    let hHfin : Metric.hausdorffEDist X (Set.univ : Set ℝ) ≠ ⊤ :=
      correspondenceEGHDist_real_eq_hausdorffEDist X ▸ hfin.ne
    let hAne : X.Nonempty := nonempty_of_hausdorffEDist_univ_ne_top hHfin
    TauCeti.IsGeodesicSegment
      (ghCloudCanonicalCurve hX hAne hHfin)
      (ghCloudOfNonemptySubset hAne hfin)
      (ghCloudBasepointOfNonempty hAne) := by
  have hHfin : Metric.hausdorffEDist X (Set.univ : Set ℝ) ≠ ⊤ :=
    correspondenceEGHDist_real_eq_hausdorffEDist X ▸ hfin.ne
  exact isGeodesicSegment_ghCloudCanonicalCurve hX
    (nonempty_of_hausdorffEDist_univ_ne_top hHfin) hHfin
    (correspondenceEGHDist_real_eq_hausdorffEDist X)

/-- Corollary 9.4 (`\label{cor:infinitetreecloud}`): let $T$ be a proper metric tree
(`[MetricSpace T] [Metric.IsRealTree T] [ProperSpace T]`) and $X \subseteq T$ a nonempty closed
subset at finite Hausdorff distance $d_H(X, T) < \infty$ such that either
$\partial_X T = \emptyset$, or $\partial_X T \ne \emptyset$ and
$\overrightarrow{d_H}(\partial_X T, X) < d_H(X, T)$. Then the canonical Hausdorff geodesic
connecting $X$ to $T$ is a shortest geodesic (`TauCeti.IsGeodesicSegment`) in the cloud
`Metric.GHCloud T` ($[T]$). -/
theorem isGeodesicSegment_ghCloudCanonicalCurve_metricTree {T : Type*} [MetricSpace T]
    [Metric.IsRealTree T] [ProperSpace T] {X : Set T} (hX : IsClosed X) (hAne : X.Nonempty)
    (hfin : Metric.hausdorffEDist X (Set.univ : Set T) ≠ ⊤)
    (hbd : relativeBoundary X = ∅ ∨ ((relativeBoundary X).Nonempty ∧
      orientedHausdorffEDist (relativeBoundary X) X < Metric.hausdorffEDist X (Set.univ : Set T))) :
    let hEq : Metric.correspondenceEGHDist X T = Metric.hausdorffEDist X (Set.univ : Set T) :=
      correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary hAne hbd
    TauCeti.IsGeodesicSegment (ghCloudCanonicalCurve hX hAne hfin)
      (ghCloudOfNonemptySubset hAne (hEq ▸ hfin.lt_top))
      (ghCloudBasepointOfNonempty hAne) :=
  isGeodesicSegment_ghCloudCanonicalCurve hX hAne hfin
    (correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary hAne hbd)

/-- Corollary 9.4 (`\label{cor:infinitetreecloud}`) for locally finite segment-glued metric trees
`SegmentMetricSpace S rel` with positive infimal edge length (`HasPosInfEdgeLen`): properness of
`SegmentMetricSpace S rel` is deduced automatically from
`properSpace_segmentMetricSpace_of_isLocallyFinite_of_hasPosInfEdgeLen`. -/
theorem isGeodesicSegment_ghCloudCanonicalCurve_segmentTree {I : Type*}
    (S : SegmentFamily I) (rel : EndpointSetoid S) [Fact (IsSegmentTree S rel)]
    (hLoc : (toMetricGraph S rel).IsLocallyFinite)
    (hInf : (toMetricGraph S rel).HasPosInfEdgeLen)
    {X : Set (SegmentMetricSpace S rel)} (hX : IsClosed X) (hAne : X.Nonempty)
    (hfin : Metric.hausdorffEDist X (Set.univ : Set (SegmentMetricSpace S rel)) ≠ ⊤)
    (hbd : relativeBoundary X = ∅ ∨ ((relativeBoundary X).Nonempty ∧
      orientedHausdorffEDist (relativeBoundary X) X <
        Metric.hausdorffEDist X (Set.univ : Set (SegmentMetricSpace S rel)))) :
    let _ : ProperSpace (SegmentMetricSpace S rel) :=
      properSpace_segmentMetricSpace_of_isLocallyFinite_of_hasPosInfEdgeLen S rel hLoc hInf
    let hEq : Metric.correspondenceEGHDist X (SegmentMetricSpace S rel) =
        Metric.hausdorffEDist X (Set.univ : Set (SegmentMetricSpace S rel)) :=
      correspondenceEGHDist_eq_hausdorffEDist_of_relativeBoundary hAne hbd
    TauCeti.IsGeodesicSegment (ghCloudCanonicalCurve hX hAne hfin)
      (ghCloudOfNonemptySubset hAne (hEq ▸ hfin.lt_top))
      (ghCloudBasepointOfNonempty hAne) :=
  @isGeodesicSegment_ghCloudCanonicalCurve_metricTree (SegmentMetricSpace S rel) _ _
    (properSpace_segmentMetricSpace_of_isLocallyFinite_of_hasPosInfEdgeLen S rel hLoc hInf)
    X hX hAne hfin hbd

/-- Counterexample showing why Corollary 9.4 (`\label{cor:infinitetreecloud}`) requires the
finiteness hypothesis $d_H(X, T) < \infty$: on the proper metric tree $T = \mathbb{R}$, the closed
subset $X = (-\infty, 0] \cup \{k^2 : k \in \mathbb{N}\}$ is nonempty and satisfies
$\partial_X \mathbb{R} = \emptyset$, yet $d_H(X, \mathbb{R}) = \infty$ and
$d_{\mathrm{GH}}(X, \mathbb{R}) = \infty$. -/
theorem infiniteHausdorffDistZeroBoundaryWitness :
    let X : Set ℝ := Set.Iic (0 : ℝ) ∪ Set.range (fun k : ℕ ↦ (k : ℝ) ^ 2)
    X.Nonempty ∧ IsClosed X ∧ relativeBoundary X = ∅ ∧
      Metric.hausdorffEDist X (Set.univ : Set ℝ) = ⊤ ∧
      Metric.correspondenceEGHDist X ℝ = ⊤ := by
  intro X
  have hAne : X.Nonempty := ⟨0, Or.inl (Set.mem_Iic.mpr le_rfl)⟩
  have hClosedSq : IsClosed (Set.range (fun k : ℕ ↦ (k : ℝ) ^ 2)) := by
    refine isClosed_of_inter_closedBall_finite fun a ↦ ?_
    let M : ℕ := Nat.ceil (|a| + 2) + 1
    refine ((Finset.range (M + 1)).image (fun k : ℕ ↦ (k : ℝ) ^ 2)).finite_toSet.subset ?_
    rintro _ ⟨⟨k, rfl⟩, hxB⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), rfl⟩
    by_contra hgt
    have hk1 : M + 1 ≤ k := Nat.lt_of_not_ge hgt
    have hk_real : (M : ℝ) + 1 ≤ (k : ℝ) := by
      have : ((M + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk1
      push_cast at this; exact this
    have hx_big : |a| + 2 < (k : ℝ) ^ 2 := by
      have : ((M : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
      have : |a| + 2 ≤ (M : ℝ) := by dsimp [M]; push_cast; linarith [Nat.le_ceil (|a| + 2)]
      nlinarith
    rw [Metric.mem_closedBall, Real.dist_eq] at hxB
    linarith [(abs_le.mp hxB).2, le_abs_self a]
  have hClosed : IsClosed X := isClosed_Iic.union hClosedSq
  have hbd : relativeBoundary X = ∅ := by
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    have ha_notX : a ∉ X := (mem_relativeBoundary_iff.mp ha).1
    have ha_pos : 0 < a := lt_of_not_ge fun hle ↦ ha_notX (Or.inl hle)
    let m : ℕ := Nat.ceil a + 1
    have hm_gt : a < (m : ℝ) ^ 2 := by
      have hm1 : a + 1 ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith [Nat.le_ceil a]
      nlinarith
    have hxX : (0 : ℝ) ∈ X := Or.inl le_rfl
    have hyX : ((m : ℝ) ^ 2) ∈ X := Or.inr ⟨m, rfl⟩
    have ha_mem : a ∈ metricSegment ℝ (0 : ℝ) ((m : ℝ) ^ 2) := by
      rw [Metric.mem_metricSegment_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    exact (mem_relativeBoundary_iff_forall_notMem_metricSegment.mp ha).2 _ hxX _ hyX ha_mem
  have hH_top : Metric.hausdorffEDist X (Set.univ : Set ℝ) = ⊤ := by
    by_contra hfin
    obtain ⟨ε, hε⟩ := (exists_isCover_real_iff_hausdorffEDist_lt_top X).mpr (Ne.lt_top hfin)
    let N : ℕ := Nat.ceil (ε : ℝ) + 2
    let z : ℝ := (N : ℝ) ^ 2 + (N : ℝ)
    rw [Metric.isCover_iff_subset_iUnion_closedEBall] at hε
    have hz := hε (Set.mem_univ z)
    simp only [Set.mem_iUnion, Metric.mem_closedEBall, exists_prop] at hz
    obtain ⟨x, hxX, hzx⟩ := hz
    have hε0 : (0 : ℝ) ≤ (ε : ℝ) := ε.2
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff hε0] at hzx
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (ε : ℝ))]
    have hεN : (ε : ℝ) + 1 ≤ (N : ℝ) := by
      dsimp [N]; push_cast; linarith [Nat.le_ceil (ε : ℝ)]
    rcases hxX with hx0 | ⟨k, rfl⟩
    · have hxle : x ≤ 0 := Set.mem_Iic.mp hx0
      have : (N : ℝ) ≤ z - x := by dsimp [z]; nlinarith
      linarith [(abs_le.mp hzx).2]
    · by_cases hkN : k ≤ N
      · have hk_le : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
          gcongr
        have : z - (k : ℝ) ^ 2 ≥ (N : ℝ) := by dsimp [z]; linarith
        linarith [(abs_le.mp hzx).2]
      · have hk1 : N + 1 ≤ k := Nat.succ_le_of_lt (Nat.not_le.mp hkN)
        have hk_ge : ((N : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 2 := by
          have : ((N + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk1
          push_cast at this
          nlinarith
        have : (k : ℝ) ^ 2 - z ≥ (N : ℝ) + 1 := by dsimp [z]; nlinarith
        linarith [(abs_le.mp hzx).1]
  exact ⟨hAne, hClosed, hbd, hH_top,
    (correspondenceEGHDist_real_eq_hausdorffEDist X).trans hH_top⟩

end RealLineAndMetricTreeClouds

/-! ### 4. Section 9, Theorem 9.5 and Final Corollary:
$\mathbb{Z}^n_\infty \subseteq \mathbb{R}^n_\infty$ -/

section RealLinftyIntLattice

/-- Euclidean space $\mathbb{R}^n_\infty$ endowed with the $\ell_\infty$ metric (`PiLp ⊤`). -/
abbrev RealLinfty (n : ℕ) : Type := PiLp ⊤ (fun _ : Fin n ↦ ℝ)

/-- The integer lattice $\mathbb{Z}^n_\infty \subseteq \mathbb{R}^n_\infty$. -/
def intLatticeLinfty (n : ℕ) : Set (RealLinfty n) :=
  {x : RealLinfty n | ∀ i : Fin n, ∃ k : ℤ, (k : ℝ) = x.ofLp i}

/-- Membership characterization for `intLatticeLinfty n`. -/
theorem mem_intLatticeLinfty_iff {n : ℕ} {x : RealLinfty n} :
    x ∈ intLatticeLinfty n ↔ ∀ i : Fin n, ∃ k : ℤ, (k : ℝ) = x.ofLp i :=
  Iff.rfl

/-- `intLatticeLinfty n` is nonempty for every $n \in \mathbb{N}$ (it contains $0$). -/
theorem nonempty_intLatticeLinfty (n : ℕ) : (intLatticeLinfty n).Nonempty :=
  ⟨0, fun _ ↦ ⟨0, Int.cast_zero⟩⟩

private lemma isClosed_range_intCast : IsClosed (Set.range (Int.cast : ℤ → ℝ)) := by
  refine isClosed_of_inter_closedBall_finite fun a ↦ ?_
  refine ((Finset.Icc (⌊a⌋ - 1) (⌈a⌉ + 1)).image (Int.cast : ℤ → ℝ)).finite_toSet.subset ?_
  rintro _ ⟨⟨k, rfl⟩, hxB⟩
  rw [Finset.mem_coe, Finset.mem_image]
  refine ⟨k, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
  · rw [Metric.mem_closedBall, Real.dist_eq] at hxB
    have h1 : (⌊a⌋ : ℝ) - 1 ≤ (k : ℝ) := by linarith [Int.floor_le a, (abs_le.mp hxB).1]
    exact_mod_cast h1
  · rw [Metric.mem_closedBall, Real.dist_eq] at hxB
    have h2 : (k : ℝ) ≤ (⌈a⌉ : ℝ) + 1 := by linarith [Int.le_ceil a, (abs_le.mp hxB).2]
    exact_mod_cast h2

/-- `intLatticeLinfty n` is a closed subset of $\mathbb{R}^n_\infty$
for every $n \in \mathbb{N}$. -/
theorem isClosed_intLatticeLinfty (n : ℕ) : IsClosed (intLatticeLinfty n) := by
  have heq : intLatticeLinfty n =
      ⋂ i : Fin n, (fun x : RealLinfty n ↦ x.ofLp i) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x; simp [intLatticeLinfty]
  rw [heq]
  refine isClosed_iInter fun i ↦ ?_
  exact isClosed_range_intCast.preimage ((continuous_apply i).comp (PiLp.continuous_ofLp ⊤ _))

/-- Explicit Hausdorff extended distance between $\mathbb{Z}^n_\infty$ and $\mathbb{R}^n_\infty$:
$\mathrm{ed}_H(\mathbb{Z}^n_\infty, \mathbb{R}^n_\infty) = 0$ for $n = 0$ and
$\mathrm{ed}_H(\mathbb{Z}^n_\infty, \mathbb{R}^n_\infty) = \mathrm{ENNReal.ofReal}(1 / 2)$ for
$1 \le n$. -/
theorem hausdorffEDist_intLatticeLinfty_univ (n : ℕ) :
    Metric.hausdorffEDist (intLatticeLinfty n) (Set.univ : Set (RealLinfty n)) =
      if n = 0 then 0 else ENNReal.ofReal (1 / 2) := by
  split_ifs with hn0
  · subst hn0
    have huniv : intLatticeLinfty 0 = Set.univ := by
      ext x; simp [intLatticeLinfty]
    rw [huniv, Metric.hausdorffEDist_self]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let i₀ : Fin n := ⟨0, hn_pos⟩
    have hle : Metric.hausdorffEDist (intLatticeLinfty n) (Set.univ : Set (RealLinfty n)) ≤
        ENNReal.ofReal (1 / 2) := by
      refine Metric.hausdorffEDist_le_of_mem_edist
        (fun x _ ↦ ⟨x, Set.mem_univ x, by simp⟩) fun y _ ↦ ?_
      let z : RealLinfty n := WithLp.toLp ⊤ (fun i : Fin n ↦ (round (y.ofLp i) : ℝ))
      refine ⟨z, fun i ↦ ⟨round (y.ofLp i), rfl⟩, ?_⟩
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [dist_eq_norm, PiLp.norm_eq_ciSup]
      refine ciSup_le fun i ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs]
      exact abs_sub_round (y.ofLp i)
    have hge : ENNReal.ofReal (1 / 2) ≤
        Metric.hausdorffEDist (intLatticeLinfty n) (Set.univ : Set (RealLinfty n)) := by
      let y₀ : RealLinfty n := WithLp.toLp ⊤ (fun _ : Fin n ↦ (1 / 2 : ℝ))
      calc
        ENNReal.ofReal (1 / 2) ≤ Metric.infEDist y₀ (intLatticeLinfty n) := by
          refine le_iInf fun z ↦ le_iInf fun hz ↦ ?_
          obtain ⟨k, hk⟩ := hz i₀
          rw [edist_dist]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcomp : dist (y₀.ofLp i₀) (z.ofLp i₀) ≤ dist y₀ z :=
            PiLp.dist_apply_le y₀ z i₀
          refine le_trans ?_ hcomp
          rw [Real.dist_eq, ← hk]
          dsimp [y₀]
          rcases le_or_gt k 0 with hk0 | hk1
          · have hk_real : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
            rw [abs_of_nonneg (by linarith)]
            linarith
          · have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk1
            rw [abs_of_nonpos (by linarith)]
            linarith
        _ ≤ Metric.hausdorffEDist (Set.univ : Set (RealLinfty n)) (intLatticeLinfty n) :=
          Metric.infEDist_le_hausdorffEDist_of_mem (Set.mem_univ y₀)
        _ = Metric.hausdorffEDist (intLatticeLinfty n) (Set.univ : Set (RealLinfty n)) :=
          Metric.hausdorffEDist_comm
    exact le_antisymm hle hge

/-- In $\mathbb{Z}^n_\infty$, distinct points are at $\ell_\infty$-distance at least $1$. -/
private lemma one_le_dist_of_ne_intLatticeLinfty {n : ℕ} {x y : intLatticeLinfty n} (hxy : x ≠ y) :
    (1 : ℝ) ≤ dist x y := by
  have hval : (x : RealLinfty n) ≠ (y : RealLinfty n) := Subtype.coe_ne_coe.mpr hxy
  obtain ⟨i, hi⟩ : ∃ i : Fin n, (x : RealLinfty n).ofLp i ≠ (y : RealLinfty n).ofLp i := by
    by_contra hall
    push Not at hall
    exact hval (WithLp.ofLp_injective ⊤ (funext hall))
  obtain ⟨kx, hkx⟩ := x.2 i
  obtain ⟨ky, hky⟩ := y.2 i
  have hkne : kx ≠ ky := fun h ↦ hi (by rw [← hkx, ← hky, h])
  have h1 : (1 : ℝ) ≤ |(kx : ℝ) - (ky : ℝ)| := by
    rcases lt_trichotomy kx ky with hlt | rfl | hgt
    · have : (kx : ℝ) + 1 ≤ (ky : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · exact absurd rfl hkne
    · have : (ky : ℝ) + 1 ≤ (kx : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  calc
    (1 : ℝ) ≤ |(kx : ℝ) - (ky : ℝ)| := h1
    _ = dist ((x : RealLinfty n).ofLp i) ((y : RealLinfty n).ofLp i) := by
      rw [Real.dist_eq, hkx, hky]
    _ ≤ dist (x : RealLinfty n) (y : RealLinfty n) := PiLp.dist_apply_le _ _ i

/-- For $1 \le n$, the ultrametrization $U(\mathbb{Z}^n_\infty)$ has extended diameter at least $1$
(in fact equal to $1$, as a countable equilateral simplex of diameter $1$). -/
private lemma one_le_ediam_ultrametrization_intLatticeLinfty {n : ℕ} (hn : n ≠ 0) :
    (1 : ℝ≥0∞) ≤ Metric.ediam (Set.univ : Set (Ultrametrization (intLatticeLinfty n))) := by
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let x₀ : intLatticeLinfty n := ⟨0, fun _ ↦ ⟨0, Int.cast_zero⟩⟩
  let x₁ : intLatticeLinfty n :=
    ⟨WithLp.toLp ⊤ (fun _ : Fin n ↦ (1 : ℝ)), fun _ ↦ ⟨1, Int.cast_one⟩⟩
  have hne : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrArg (fun z : intLatticeLinfty n ↦ (z : RealLinfty n).ofLp i₀) h
    dsimp [x₀, x₁] at h0
    norm_num at h0
  have hu : (1 : ℝ) ≤ ultrametricPseudoDist x₀ x₁ := by
    refine le_ultrametricPseudoDist_iff.mpr fun L ↦ ?_
    have hsteps : ∀ (k : ℕ) (p : Fin (k + 1) → intLatticeLinfty n),
        p 0 ≠ p (Fin.last k) → ∃ j : Fin k, p j.castSucc ≠ p j.succ := by
      intro k
      induction k with
      | zero => intro p hp; exact absurd rfl hp
      | succ m ih =>
        intro p hp
        by_cases h01 : p 0 = p (Fin.succ 0)
        · obtain ⟨j, hj⟩ := ih (fun r ↦ p r.succ) (by simpa [h01] using hp)
          exact ⟨j.succ, hj⟩
        · exact ⟨0, h01⟩
    have hLne : L.pts 0 ≠ L.pts (Fin.last L.steps) := by
      rw [L.source, L.target]; exact hne
    obtain ⟨j, hj⟩ := hsteps L.steps L.pts hLne
    exact (one_le_dist_of_ne_intLatticeLinfty hj).trans (L.dist_step_le_ultrametricLength j)
  have hedist_ge : (1 : ℝ≥0∞) ≤ edist (ultrametricProj x₀) (ultrametricProj x₁) := by
    rw [edist_dist]
    have hdist : dist (ultrametricProj x₀) (ultrametricProj x₁) = ultrametricPseudoDist x₀ x₁ := rfl
    rw [hdist, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hu
  exact hedist_ge.trans (Metric.edist_le_ediam_of_mem (Set.mem_univ _) (Set.mem_univ _))

/-- Theorem 9.5 (`\label{thm:RninftyZninfty}`, extended distance): for every $n \in \mathbb{N}$,
$d_{\mathrm{GH}}(\mathbb{Z}^n_\infty, \mathbb{R}^n_\infty) =
d_H(\mathbb{Z}^n_\infty, \mathbb{R}^n_\infty)$. -/
theorem correspondenceEGHDist_intLatticeLinfty_eq_hausdorffEDist (n : ℕ) :
    Metric.correspondenceEGHDist (intLatticeLinfty n) (RealLinfty n) =
      Metric.hausdorffEDist (intLatticeLinfty n) (Set.univ : Set (RealLinfty n)) := by
  refine le_antisymm ?_ ?_
  · rw [← Metric.correspondenceEGHDist_congr_right (univIsometryEquiv (RealLinfty n))]
    exact correspondenceEGHDist_subtype_le_hausdorffEDist _ (Set.univ : Set (RealLinfty n))
  · rw [hausdorffEDist_intLatticeLinfty_univ n]
    split_ifs with hn0
    · exact bot_le
    · let _ : Nonempty (intLatticeLinfty n) := (nonempty_intLatticeLinfty n).to_subtype
      let _ : Nonempty (RealLinfty n) := ⟨0⟩
      let ePUnit : Ultrametrization (RealLinfty n) ≃ᵢ PUnit.{1} :=
        isDottedConnected_of_pathConnectedSpace.ultrametrizationIsometryEquivPUnit
      have hhalf : ENNReal.ofReal (1 / 2) = (1 : ℝ≥0∞) / 2 := by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      calc
        ENNReal.ofReal (1 / 2) = (1 : ℝ≥0∞) / 2 := hhalf
        _ ≤ Metric.ediam (Set.univ : Set (Ultrametrization (intLatticeLinfty n))) / 2 := by
          gcongr
          exact one_le_ediam_ultrametrization_intLatticeLinfty hn0
        _ = Metric.correspondenceEGHDist (Ultrametrization (intLatticeLinfty n)) PUnit.{1} :=
          (Metric.correspondenceEGHDist_punit_eq_ediam_div_two _).symm
        _ = Metric.correspondenceEGHDist (Ultrametrization (intLatticeLinfty n))
              (Ultrametrization (RealLinfty n)) :=
          Metric.correspondenceEGHDist_congr_right ePUnit.symm
        _ ≤ Metric.correspondenceEGHDist (intLatticeLinfty n) (RealLinfty n) :=
          correspondenceEGHDist_ultrametrization_le _ _

/-- Theorem 9.5 (`\label{thm:RninftyZninfty}`, real distance): for every $n \in \mathbb{N}$,
$(d_{\mathrm{GH}}(\mathbb{Z}^n_\infty, \mathbb{R}^n_\infty)).\mathrm{toReal} =
d_H(\mathbb{Z}^n_\infty, \mathbb{R}^n_\infty)$. -/
theorem toReal_correspondenceEGHDist_intLatticeLinfty_eq_hausdorffDist (n : ℕ) :
    (Metric.correspondenceEGHDist (intLatticeLinfty n) (RealLinfty n)).toReal =
      Metric.hausdorffDist (intLatticeLinfty n) (Set.univ : Set (RealLinfty n)) := by
  rw [Metric.hausdorffDist, correspondenceEGHDist_intLatticeLinfty_eq_hausdorffEDist n]

/-- Final unlabelled Corollary (`main.tex`, lines 599–605): for every $n \in \mathbb{N}$, the
canonical Hausdorff geodesic connecting $\mathbb{Z}^n_\infty$ and $\mathbb{R}^n_\infty$ is a
shortest geodesic (`TauCeti.IsGeodesicSegment`) in the cloud
`Metric.GHCloud (RealLinfty n)` ($[\mathbb{R}^n_\infty]$). -/
theorem isGeodesicSegment_ghCloudCanonicalCurve_intLatticeLinfty (n : ℕ) :
    let hHfin : Metric.hausdorffEDist (intLatticeLinfty n) (Set.univ : Set (RealLinfty n)) ≠ ⊤ := by
      rw [hausdorffEDist_intLatticeLinfty_univ n]
      split_ifs <;> simp
    let hZfin : Metric.correspondenceEGHDist (intLatticeLinfty n) (RealLinfty n) < ⊤ :=
      (correspondenceEGHDist_intLatticeLinfty_eq_hausdorffEDist n) ▸ hHfin.lt_top
    TauCeti.IsGeodesicSegment
      (ghCloudCanonicalCurve (isClosed_intLatticeLinfty n) (nonempty_intLatticeLinfty n) hHfin)
      (ghCloudOfNonemptySubset (nonempty_intLatticeLinfty n) hZfin)
      (ghCloudBasepointOfNonempty (nonempty_intLatticeLinfty n)) := by
  intro hHfin hZfin
  exact isGeodesicSegment_ghCloudCanonicalCurve (isClosed_intLatticeLinfty n)
    (nonempty_intLatticeLinfty n) hHfin
    (correspondenceEGHDist_intLatticeLinfty_eq_hausdorffEDist n)

end RealLinftyIntLattice

end Papers.arxiv_2412_18888
