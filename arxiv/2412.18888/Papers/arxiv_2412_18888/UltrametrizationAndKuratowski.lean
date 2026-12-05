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
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Topology.Order.IntermediateValue

/-!
# Ultrametrization, Kuratowski's Embedding, and Connectivity Distance

This module formalizes under standard Lean axioms the Gromov–Hausdorff preliminaries,
ultrametrization functor, dotted-connected metric spaces, Kuratowski's isometric embedding into
bounded continuous functions, segment thickenings $D_t(X)$, Gromov–Hausdorff closure of
path-connected spaces, and the exact formula for Gromov–Hausdorff distance to path-connected and
dotted-connected spaces from A. O. Ivanov, I. N. Mikhailov, and A. A. Tuzhilin,
*Gromov-Hausdorff Geometry of Metric Trees* (`arXiv:2412.18888v1`).

## Main declarations

- `Papers.arxiv_2412_18888.closedNeighborhood`,
  `Papers.arxiv_2412_18888.hausdorffEDist_eq_iInf_closedNeighborhood`,
  `Papers.arxiv_2412_18888.orientedHausdorffEDist`,
  `Papers.arxiv_2412_18888.orientedHausdorffDist`,
  `Papers.arxiv_2412_18888.two_mul_correspondenceEGHDist_punit_eq_ediam`,
  `Papers.arxiv_2412_18888.two_mul_correspondenceEGHDist_punit_right_eq_ediam`: closed
  $r$-neighborhoods $B_r(A)$, oriented Hausdorff distance $\overrightarrow{d_H}(A, B)$, and
  $2 d_{\mathrm{GH}}(\Delta_1, X) = \mathrm{diam}\, X$.
- `Papers.arxiv_2412_18888.DottedLine`, `Papers.arxiv_2412_18888.ultrametricPseudoDist`,
  `Papers.arxiv_2412_18888.Ultrametrization`, `Papers.arxiv_2412_18888.ultrametricProj`,
  `Papers.arxiv_2412_18888.correspondenceEGHDist_ultrametrization_le`: dotted lines, $|xy|_u$,
  quotient ultrametrization $\pi : X \to U(X)$, and contraction of Gromov–Hausdorff distance.
- `Papers.arxiv_2412_18888.IsDottedConnected`,
  `Papers.arxiv_2412_18888.isDottedConnected_of_pathConnectedSpace`,
  `Papers.arxiv_2412_18888.RatIccZeroOne`,
  `Papers.arxiv_2412_18888.isDottedConnected_ratIccZeroOne`,
  `Papers.arxiv_2412_18888.not_pathConnectedSpace_ratIccZeroOne`: dotted-connected spaces and
  separation from path-connectedness on $[0, 1] \cap \mathbb{Q}$.
- `Papers.arxiv_2412_18888.kuratowskiEmbedding`,
  `Papers.arxiv_2412_18888.isometry_kuratowskiEmbedding`,
  `Papers.arxiv_2412_18888.KuratowskiSegmentSpace`,
  `Papers.arxiv_2412_18888.pathConnectedSpace_kuratowskiSegmentSpace`,
  `Papers.arxiv_2412_18888.correspondenceEGHDist_kuratowskiSegmentSpace_le`,
  `Papers.arxiv_2412_18888.isDottedConnected_iff_forall_pos_exists_pathConnected`,
  `Papers.arxiv_2412_18888.isDottedConnected_of_tendsto_pathConnected`: Kuratowski's embedding,
  $D_t(X)$, and the Gromov–Hausdorff closure of path-connected spaces.
- `Papers.arxiv_2412_18888.pathConnectedGHDist`,
  `Papers.arxiv_2412_18888.dottedConnectedGHDist`,
  `Papers.arxiv_2412_18888.two_mul_pathConnectedGHDist_eq_ediam_ultrametrization`: connectivity
  distance identity $2 t(X) = 2 \tilde{t}(X) = \mathrm{diam}\, U(X)$.

## Source correspondence

- Section 2 (`\label{sec:GH}`, lines 295–335): `closedNeighborhood`,
  `isClosed_closedNeighborhood`, `hausdorffEDist_eq_iInf_closedNeighborhood`,
  `orientedHausdorffEDist`, `orientedHausdorffDist`, `orientedHausdorffEDist_empty_left`,
  `orientedHausdorffDist_empty_left`, `max_orientedHausdorffEDist_eq_hausdorffEDist`,
  `two_mul_correspondenceEGHDist_punit_eq_ediam`,
  `two_mul_correspondenceEGHDist_punit_right_eq_ediam`,
  `two_mul_toReal_correspondenceEGHDist_punit_eq_diam`.
- Section 4 (`Ultrametrization`, lines 350–387): `DottedLine`, `DottedLine.ultrametricLength`,
  `ultrametricPseudoDist`, `UltrametricPre`, `Ultrametrization`, `ultrametricProj`; Theorem 4.1
  (`\label{thm:UltraDownEst}`): `correspondenceEGHDist_ultrametrization_le`; Corollary 4.2
  (`\label{thm:UltraDownZero}`): `correspondenceEGHDist_ultrametrization_eq_zero`,
  `hausdorffEDist_eq_zero_iff_closure_eq`,
  `correspondenceEGHDist_ultrametrization_subtype_eq_zero_of_hausdorffEDist_eq_zero`; Corollary 4.3
  (`\label{cor:DiamsUltra}`): `correspondenceEGHDist_eq_and_ultrametrization_eq_of_zero`,
  `ediam_eq_and_ediam_ultrametrization_eq_of_zero`,
  `diam_eq_and_diam_ultrametrization_eq_of_zero`; Note 4.4 (`\label{rk:pathconnectedtodelta1}`) &
  line 386: `IsDottedConnected`, `isDottedConnected_of_pathConnectedSpace`, `RatIccZeroOne`,
  `isDottedConnected_ratIccZeroOne`, `not_pathConnectedSpace_ratIccZeroOne`.
- Section 5 (`Kuratowski's Embedding`, lines 390–427): `kuratowskiEmbedding`,
  `isometry_kuratowskiEmbedding`, `kuratowskiSegmentSet`, `KuratowskiSegmentSpace`; Lemma 5.2
  (`\label{lem: Dc(X)}`): `pathConnectedSpace_kuratowskiSegmentSpace`,
  `isDottedConnected_kuratowskiSegmentSpace_zero`,
  `correspondenceEGHDist_kuratowskiSegmentSpace_le`;
  Corollary 5.3 (`\label{cor:pathconnectedenseinBLconnected}`):
  `isDottedConnected_iff_forall_pos_exists_pathConnected`,
  `isDottedConnected_of_tendsto_pathConnected`.
- Section 8 (`Infinite metric trees`, lines 480–500): `pathConnectedGHDist`,
  `dottedConnectedGHDist`, `two_mul_pathConnectedGHDist_eq_ediam_ultrametrization`,
  `two_mul_toReal_pathConnectedGHDist_eq_diam_ultrametrization`.
-/

@[expose] public section
noncomputable section

open scoped ENNReal NNReal Topology BoundedContinuousFunction Convex unitInterval

universe u v w

namespace Papers.arxiv_2412_18888

/-! ### 1. Preliminaries: Closed Neighborhoods, Oriented Hausdorff Distance, and Singletons -/

section Preliminaries

variable {X : Type*} [PseudoMetricSpace X]

/-- Closed $r$-neighborhood $B_r(A) = \{x \in X : \mathrm{infEDist}(x, A) \le r\}$ of $A$. -/
def closedNeighborhood (r : ℝ) (A : Set X) : Set X :=
  {x : X | Metric.infEDist x A ≤ ENNReal.ofReal r}
/-- Equational unfolding of `closedNeighborhood`. -/
theorem closedNeighborhood_def (r : ℝ) (A : Set X) :
    closedNeighborhood r A = {x : X | Metric.infEDist x A ≤ ENNReal.ofReal r} := rfl
/-- `closedNeighborhood r A` coincides definitionally with `Metric.cthickening r A`. -/
theorem closedNeighborhood_eq_cthickening (r : ℝ) (A : Set X) :
    closedNeighborhood r A = Metric.cthickening r A := rfl
/-- Membership criterion for `closedNeighborhood` in terms of `Metric.infEDist`. -/
@[simp, grind =] theorem mem_closedNeighborhood_iff {r : ℝ} {A : Set X} {x : X} :
    x ∈ closedNeighborhood r A ↔ Metric.infEDist x A ≤ ENNReal.ofReal r := Iff.rfl

/-- For $r \ge 0$ and nonempty $A$, $x \in B_r(A) \iff \mathrm{infDist}(x, A) \le r$. -/
theorem mem_closedNeighborhood_iff_infDist_le {r : ℝ} {A : Set X} {x : X} (hr : 0 ≤ r)
    (hA : A.Nonempty) : x ∈ closedNeighborhood r A ↔ Metric.infDist x A ≤ r := by
  rw [mem_closedNeighborhood_iff, Metric.infDist,
    ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hA) hr]

/-- For $r \ge 0$ and nonempty $A$, $B_r(A) = \{x \in X : \mathrm{infDist}(x, A) \le r\}$. -/
theorem closedNeighborhood_eq_setOf_infDist_le {r : ℝ} {A : Set X} (hr : 0 ≤ r)
    (hA : A.Nonempty) : closedNeighborhood r A = {x : X | Metric.infDist x A ≤ r} := by
  ext x; exact mem_closedNeighborhood_iff_infDist_le hr hA

/-- The closed $r$-neighborhood of the empty set is empty. -/
@[simp, grind =] theorem closedNeighborhood_empty (r : ℝ) :
    closedNeighborhood r (∅ : Set X) = ∅ := Metric.cthickening_empty r
/-- The closed $0$-neighborhood of $A$ is its closure $\overline{A}$. -/
@[simp, grind =] theorem closedNeighborhood_zero (A : Set X) :
    closedNeighborhood 0 A = closure A := Metric.cthickening_zero A
/-- Every set is contained in its closed $r$-neighborhood. -/
theorem self_subset_closedNeighborhood (r : ℝ) (A : Set X) : A ⊆ closedNeighborhood r A :=
  Metric.self_subset_cthickening A
/-- `closedNeighborhood r A` is monotone in $r$. -/
theorem closedNeighborhood_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (A : Set X) :
    closedNeighborhood r₁ A ⊆ closedNeighborhood r₂ A := Metric.cthickening_mono h A
/-- `closedNeighborhood r A` is monotone in $A$. -/
theorem closedNeighborhood_subset_of_subset (r : ℝ) {A B : Set X} (h : A ⊆ B) :
    closedNeighborhood r A ⊆ closedNeighborhood r B := Metric.cthickening_subset_of_subset r h
/-- Every closed $r$-neighborhood $B_r(A)$ is closed in $X$. -/
theorem isClosed_closedNeighborhood {r : ℝ} {A : Set X} : IsClosed (closedNeighborhood r A) :=
  Metric.isClosed_cthickening

/-- Closed-neighborhood characterization of extended Hausdorff distance:
$d_H(A, B) = \inf \{r \ge 0 : A \subseteq B_r(B) \text{ and } B \subseteq B_r(A)\}$. -/
theorem hausdorffEDist_eq_iInf_closedNeighborhood (A B : Set X) :
    Metric.hausdorffEDist A B =
      ⨅ (r : ℝ) (_ : 0 ≤ r)
        (_ : A ⊆ closedNeighborhood r B ∧ B ⊆ closedNeighborhood r A), ENNReal.ofReal r := by
  refine le_antisymm (le_iInf₂ fun r _ ↦ le_iInf fun hAB ↦
    Metric.hausdorffEDist_le_of_infEDist (fun _ ha ↦ hAB.1 ha) (fun _ hb ↦ hAB.2 hb)) ?_
  by_cases htop : Metric.hausdorffEDist A B = ⊤
  · rw [htop]; exact le_top
  set d := (Metric.hausdorffEDist A B).toReal
  have hd_eq : ENNReal.ofReal d = Metric.hausdorffEDist A B := ENNReal.ofReal_toReal htop
  have hAB : A ⊆ closedNeighborhood d B ∧ B ⊆ closedNeighborhood d A :=
    ⟨fun _ ha ↦ mem_closedNeighborhood_iff.mpr
       ((Metric.infEDist_le_hausdorffEDist_of_mem ha).trans_eq hd_eq.symm),
     fun _ hb ↦ mem_closedNeighborhood_iff.mpr
       ((Metric.hausdorffEDist_comm (s := A) (t := B) ▸
         Metric.infEDist_le_hausdorffEDist_of_mem hb).trans_eq hd_eq.symm)⟩
  exact (iInf₂_le_of_le d ENNReal.toReal_nonneg (iInf_le _ hAB)).trans_eq hd_eq

/-- Extended oriented Hausdorff distance $\overrightarrow{d_H}(A, B) = \sup_{a \in A} |aB|$,
equal to $0$ when $A = \emptyset$. -/
def orientedHausdorffEDist (A B : Set X) : ℝ≥0∞ := ⨆ a ∈ A, Metric.infEDist a B
/-- Real oriented Hausdorff distance $\overrightarrow{d_H}(A, B).\mathrm{toReal} \in \mathbb{R}$,
equal to $0$ when $A = \emptyset$. -/
def orientedHausdorffDist (A B : Set X) : ℝ := (orientedHausdorffEDist A B).toReal
/-- Equational unfolding of `orientedHausdorffEDist`. -/
theorem orientedHausdorffEDist_def (A B : Set X) :
    orientedHausdorffEDist A B = ⨆ a ∈ A, Metric.infEDist a B := rfl
/-- Equational unfolding of `orientedHausdorffDist`. -/
theorem orientedHausdorffDist_def (A B : Set X) :
    orientedHausdorffDist A B = (orientedHausdorffEDist A B).toReal := rfl

/-- The extended oriented Hausdorff distance from $\emptyset$ to any set is $0$. -/
@[simp, grind =] theorem orientedHausdorffEDist_empty_left (B : Set X) :
    orientedHausdorffEDist (∅ : Set X) B = 0 := by simp [orientedHausdorffEDist_def]
/-- The real oriented Hausdorff distance from $\emptyset$ to any set is $0$. -/
@[simp, grind =] theorem orientedHausdorffDist_empty_left (B : Set X) :
    orientedHausdorffDist (∅ : Set X) B = 0 := by simp [orientedHausdorffDist_def]
/-- From a nonempty set $A$ to $\emptyset$, `orientedHausdorffEDist A ∅ = ⊤`. -/
@[simp] theorem orientedHausdorffEDist_empty_right {A : Set X} (hA : A.Nonempty) :
    orientedHausdorffEDist A (∅ : Set X) = ⊤ := by
  obtain ⟨a, ha⟩ := hA
  have hle := le_iSup₂ (f := fun x (_ : x ∈ A) ↦ Metric.infEDist x (∅ : Set X)) a ha
  rw [Metric.infEDist_empty, ← orientedHausdorffEDist_def] at hle
  exact top_unique hle

/-- The extended oriented Hausdorff distance from a set to itself is $0$. -/
@[simp, grind =] theorem orientedHausdorffEDist_self (A : Set X) :
    orientedHausdorffEDist A A = 0 := by
  simp only [orientedHausdorffEDist_def, ENNReal.iSup_eq_zero]
  exact fun _ ha ↦ Metric.infEDist_zero_of_mem ha
/-- The real oriented Hausdorff distance from a set to itself is $0$. -/
@[simp, grind =] theorem orientedHausdorffDist_self (A : Set X) :
    orientedHausdorffDist A A = 0 := by simp [orientedHausdorffDist_def]
/-- The real oriented Hausdorff distance is nonnegative. -/
theorem orientedHausdorffDist_nonneg (A B : Set X) : 0 ≤ orientedHausdorffDist A B :=
  ENNReal.toReal_nonneg
/-- Oriented Hausdorff distance from `{a}` to `B` equals `Metric.infEDist a B`. -/
@[simp, grind =] theorem orientedHausdorffEDist_singleton_left (a : X) (B : Set X) :
    orientedHausdorffEDist ({a} : Set X) B = Metric.infEDist a B := by
  simp [orientedHausdorffEDist_def]
/-- Pointwise bound `Metric.infEDist a B ≤ orientedHausdorffEDist A B` for `a ∈ A`. -/
theorem infEDist_le_orientedHausdorffEDist_of_mem {a : X} {A B : Set X} (ha : a ∈ A) :
    Metric.infEDist a B ≤ orientedHausdorffEDist A B :=
  le_iSup₂ (f := fun x (_ : x ∈ A) ↦ Metric.infEDist x B) a ha
/-- Least-upper-bound characterization of `orientedHausdorffEDist`. -/
@[simp, grind =] theorem orientedHausdorffEDist_le_iff {A B : Set X} {r : ℝ≥0∞} :
    orientedHausdorffEDist A B ≤ r ↔ ∀ a ∈ A, Metric.infEDist a B ≤ r := by
  simp [orientedHausdorffEDist_def]
/-- Inclusion $A \subseteq B_r(B)$ is equivalent to $\overrightarrow{d_H}(A, B) \le r$. -/
theorem subset_closedNeighborhood_iff_orientedHausdorffEDist_le {A B : Set X} {r : ℝ} :
    A ⊆ closedNeighborhood r B ↔ orientedHausdorffEDist A B ≤ ENNReal.ofReal r := by
  simp [Set.subset_def]

/-- The symmetric Hausdorff distance equals the maximum of the two oriented Hausdorff distances. -/
theorem max_orientedHausdorffEDist_eq_hausdorffEDist (A B : Set X) :
    max (orientedHausdorffEDist A B) (orientedHausdorffEDist B A) = Metric.hausdorffEDist A B := by
  rw [Metric.hausdorffEDist_def, orientedHausdorffEDist_def, orientedHausdorffEDist_def]
/-- Oriented Hausdorff distance is bounded above by the symmetric Hausdorff distance. -/
theorem orientedHausdorffEDist_le_hausdorffEDist (A B : Set X) :
    orientedHausdorffEDist A B ≤ Metric.hausdorffEDist A B := by
  rw [← max_orientedHausdorffEDist_eq_hausdorffEDist]; exact le_max_left _ _
/-- `orientedHausdorffEDist` is monotone in its first argument. -/
theorem orientedHausdorffEDist_mono_left {A₁ A₂ : Set X} (h : A₁ ⊆ A₂) (B : Set X) :
    orientedHausdorffEDist A₁ B ≤ orientedHausdorffEDist A₂ B :=
  orientedHausdorffEDist_le_iff.mpr fun _ ha ↦ infEDist_le_orientedHausdorffEDist_of_mem (h ha)
/-- `orientedHausdorffEDist` is antitone in its second argument. -/
theorem orientedHausdorffEDist_anti_right (A : Set X) {B₁ B₂ : Set X} (h : B₁ ⊆ B₂) :
    orientedHausdorffEDist A B₂ ≤ orientedHausdorffEDist A B₁ :=
  orientedHausdorffEDist_le_iff.mpr fun _ ha ↦
    (Metric.infEDist_anti h).trans (infEDist_le_orientedHausdorffEDist_of_mem ha)

variable (X) [Nonempty X]

/-- Single-point space identity: $2 d_{\mathrm{GH}}(\Delta_1, X) = \mathrm{ediam}(X)$ for any
nonempty pseudometric space $X$. -/
theorem two_mul_correspondenceEGHDist_punit_eq_ediam :
    2 * Metric.correspondenceEGHDist PUnit X = Metric.ediam (Set.univ : Set X) := by
  rw [Metric.correspondenceEGHDist_comm, Metric.correspondenceEGHDist_punit_eq_ediam_div_two,
    mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
/-- Symmetric single-point space identity $2 d_{\mathrm{GH}}(X, \Delta_1) = \mathrm{ediam}(X)$. -/
theorem two_mul_correspondenceEGHDist_punit_right_eq_ediam :
    2 * Metric.correspondenceEGHDist X PUnit = Metric.ediam (Set.univ : Set X) := by
  rw [Metric.correspondenceEGHDist_comm, two_mul_correspondenceEGHDist_punit_eq_ediam]
/-- Real diameter form $2 d_{\mathrm{GH}}(\Delta_1, X).\mathrm{toReal} = \mathrm{diam}(X)$. -/
theorem two_mul_toReal_correspondenceEGHDist_punit_eq_diam :
    2 * (Metric.correspondenceEGHDist PUnit X).toReal = Metric.diam (Set.univ : Set X) := by
  rw [Metric.diam, ← two_mul_correspondenceEGHDist_punit_eq_ediam, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat]

end Preliminaries

/-! ### 2. Ultrametrization and Dotted-Connected Metric Spaces -/

section Ultrametrization

/-- A dotted line connecting $x$ and $y$ in $X$ is a finite sequence $x = x_0, x_1, \dots, x_n = y$
of points in $X$ indexed by `Fin (steps + 1)`. -/
structure DottedLine (X : Type*) (x y : X) where
  /-- Number of steps $n \in \mathbb{N}$ along the dotted line. -/
  steps : ℕ
  /-- Vertex sequence $x_0, \dots, x_n \in X$. -/
  pts : Fin (steps + 1) → X
  /-- Initial endpoint condition $x_0 = x$. -/
  source : pts 0 = x
  /-- Terminal endpoint condition $x_n = y$. -/
  target : pts (Fin.last steps) = y

namespace DottedLine

/-- Trivial zero-step dotted line `[x]` connecting $x$ to itself. -/
def refl {X : Type*} (x : X) : DottedLine X x x := ⟨0, fun _ ↦ x, rfl, rfl⟩
/-- One-step dotted line `[x, y]` directly connecting $x$ and $y$. -/
def single {X : Type*} (x y : X) : DottedLine X x y := ⟨1, Fin.cases x (fun _ ↦ y), rfl, rfl⟩
instance instInhabited {X : Type*} (x y : X) : Inhabited (DottedLine X x y) := ⟨single x y⟩
/-- Reversal of a dotted line from $x$ to $y$ into a dotted line from $y$ to $x$. -/
def symm {X : Type*} {x y : X} (L : DottedLine X x y) : DottedLine X y x :=
  ⟨L.steps, fun i ↦ L.pts i.rev, by simpa using L.target, by simpa using L.source⟩

/-- Concatenation of a dotted line from $x$ to $y$ with a dotted line from $y$ to $z$. -/
def append {X : Type*} {x y z : X} (L₁ : DottedLine X x y) (L₂ : DottedLine X y z) :
    DottedLine X x z where
  steps := L₁.steps + L₂.steps
  pts i :=
    if h : (i : ℕ) ≤ L₁.steps then L₁.pts ⟨i, Nat.lt_succ_of_le h⟩
    else L₂.pts ⟨(i : ℕ) - L₁.steps, by omega⟩
  source := by simp [L₁.source]
  target := by
    dsimp only [Fin.last]
    split_ifs with h
    · have h0 : L₂.steps = 0 := by omega
      have hlast : (⟨L₁.steps + L₂.steps, Nat.lt_succ_of_le h⟩ : Fin (L₁.steps + 1)) =
          Fin.last L₁.steps := by ext; simp [h0]
      have h0last : (0 : Fin (L₂.steps + 1)) = Fin.last L₂.steps := by ext; simp [h0]
      rw [hlast, L₁.target, ← L₂.source, h0last, L₂.target]
    · have hlast : (⟨L₁.steps + L₂.steps - L₁.steps, by omega⟩ : Fin (L₂.steps + 1)) =
          Fin.last L₂.steps := by ext; dsimp; omega
      rw [hlast, L₂.target]

private lemma append_step_left {X : Type*} {x y z : X} (L₁ : DottedLine X x y)
    (L₂ : DottedLine X y z) {k : ℕ} (hk : k < L₁.steps) :
    (L₁.append L₂).pts (⟨k, Nat.lt_add_right L₂.steps hk⟩ : Fin (L₁.append L₂).steps).castSucc =
      L₁.pts (⟨k, hk⟩ : Fin L₁.steps).castSucc ∧
    (L₁.append L₂).pts (⟨k, Nat.lt_add_right L₂.steps hk⟩ : Fin (L₁.append L₂).steps).succ =
      L₁.pts (⟨k, hk⟩ : Fin L₁.steps).succ := by
  have h1 : k ≤ L₁.steps := by omega
  have h2 : k + 1 ≤ L₁.steps := by omega
  simp [append, Fin.castSucc, Fin.succ, h1, h2]

private lemma append_step_right {X : Type*} {x y z : X} (L₁ : DottedLine X x y)
    (L₂ : DottedLine X y z) {j : ℕ} (hj : j < L₂.steps) :
    (L₁.append L₂).pts (⟨L₁.steps + j, Nat.add_lt_add_left hj L₁.steps⟩ :
        Fin (L₁.append L₂).steps).castSucc =
      L₂.pts (⟨j, hj⟩ : Fin L₂.steps).castSucc ∧
    (L₁.append L₂).pts (⟨L₁.steps + j, Nat.add_lt_add_left hj L₁.steps⟩ :
        Fin (L₁.append L₂).steps).succ =
      L₂.pts (⟨j, hj⟩ : Fin L₂.steps).succ := by
  refine ⟨?_, ?_⟩
  · dsimp only [append, Fin.castSucc, Fin.castAdd, Fin.castLE]
    split_ifs with h
    · obtain rfl : j = 0 := by omega
      have hlast : (⟨L₁.steps + 0, Nat.lt_succ_of_le h⟩ : Fin (L₁.steps + 1)) =
          Fin.last L₁.steps := by ext; simp
      have h0 : (⟨0, Nat.lt_succ_of_lt hj⟩ : Fin (L₂.steps + 1)) = 0 := rfl
      rw [hlast, L₁.target, h0, L₂.source]
    · congr 1; ext; dsimp; omega
  · dsimp only [append, Fin.succ]
    split_ifs with h
    · omega
    · congr 1; ext; dsimp; omega

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- Ultrametric length $|L|_u = \max_{1 \le i \le n} \mathrm{dist}(x_{i-1}, x_i)$ of a dotted line
(equal to $0$ when $n = 0$). -/
def ultrametricLength {x y : X} (L : DottedLine X x y) : ℝ :=
  ((Finset.univ : Finset (Fin L.steps)).sup
    fun i ↦ nndist (L.pts i.castSucc) (L.pts i.succ) : ℝ≥0)
/-- Equational unfolding of `DottedLine.ultrametricLength`. -/
theorem ultrametricLength_def {x y : X} (L : DottedLine X x y) :
    L.ultrametricLength = ((Finset.univ : Finset (Fin L.steps)).sup
      fun i ↦ nndist (L.pts i.castSucc) (L.pts i.succ) : ℝ≥0) := rfl
/-- `ultrametricLength` is nonnegative. -/
theorem ultrametricLength_nonneg {x y : X} (L : DottedLine X x y) : 0 ≤ L.ultrametricLength :=
  NNReal.coe_nonneg _
/-- Every step along a dotted line has length at most `L.ultrametricLength`. -/
theorem dist_step_le_ultrametricLength {x y : X} (L : DottedLine X x y) (i : Fin L.steps) :
    dist (L.pts i.castSucc) (L.pts i.succ) ≤ L.ultrametricLength :=
  NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin L.steps ↦
    nndist (L.pts j.castSucc) (L.pts j.succ)) (Finset.mem_univ i))

/-- Upper-bound characterization of `L.ultrametricLength` for $r \ge 0$. -/
theorem ultrametricLength_le_iff {x y : X} {L : DottedLine X x y} {r : ℝ} (hr : 0 ≤ r) :
    L.ultrametricLength ≤ r ↔ ∀ i : Fin L.steps, dist (L.pts i.castSucc) (L.pts i.succ) ≤ r := by
  refine ⟨fun h i ↦ (L.dist_step_le_ultrametricLength i).trans h, fun h ↦ ?_⟩
  rw [ultrametricLength_def, ← Real.coe_toNNReal r hr, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _
  exact (Real.le_toNNReal_iff_coe_le hr).mpr (h i)

/-- The trivial zero-step dotted line `refl x` has ultrametric length $0$. -/
@[simp, grind =] theorem ultrametricLength_refl (x : X) : (refl x).ultrametricLength = 0 := by
  simp [ultrametricLength_def, refl]
/-- The one-step dotted line `single x y` has ultrametric length `dist x y`. -/
@[simp, grind =] theorem ultrametricLength_single (x y : X) :
    (single x y).ultrametricLength = dist x y := by
  refine le_antisymm ((ultrametricLength_le_iff dist_nonneg).mpr fun i ↦ ?_)
    ((single x y).dist_step_le_ultrametricLength ⟨0, Nat.zero_lt_one⟩)
  fin_cases i; exact le_rfl

/-- Reversing a dotted line preserves its ultrametric length. -/
@[simp, grind =] theorem ultrametricLength_symm {x y : X} (L : DottedLine X x y) :
    L.symm.ultrametricLength = L.ultrametricLength := by
  have hle : ∀ {a b : X} (M : DottedLine X a b),
      M.symm.ultrametricLength ≤ M.ultrametricLength := fun M ↦ by
    rw [ultrametricLength_le_iff M.ultrametricLength_nonneg]; intro i
    have hcs : i.castSucc.rev = i.rev.succ := by ext; simp [Fin.val_rev, Fin.val_castSucc]; omega
    have hsu : i.succ.rev = i.rev.castSucc := by ext; simp [Fin.val_rev, Fin.val_castSucc]
    change dist (M.pts i.castSucc.rev) (M.pts i.succ.rev) ≤ M.ultrametricLength
    rw [hcs, hsu, dist_comm]; exact M.dist_step_le_ultrametricLength i.rev
  exact le_antisymm (hle L) (by simpa [symm] using hle L.symm)

/-- Concatenating two dotted lines takes the maximum of their ultrametric lengths. -/
@[simp, grind =] theorem ultrametricLength_append {x y z : X} (L₁ : DottedLine X x y)
    (L₂ : DottedLine X y z) :
    (L₁.append L₂).ultrametricLength = max L₁.ultrametricLength L₂.ultrametricLength := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [ultrametricLength_le_iff (le_max_of_le_left L₁.ultrametricLength_nonneg)]
    intro ⟨k, hk⟩
    have hk' : k < L₁.steps + L₂.steps := hk
    by_cases hlt : k < L₁.steps
    · obtain ⟨hcs, hsu⟩ := append_step_left L₁ L₂ hlt
      rw [hcs, hsu]; exact (L₁.dist_step_le_ultrametricLength ⟨k, hlt⟩).trans (le_max_left _ _)
    · have hj : k - L₁.steps < L₂.steps := by omega
      have heq : (⟨k, hk⟩ : Fin (L₁.append L₂).steps) =
          ⟨L₁.steps + (k - L₁.steps), Nat.add_lt_add_left hj L₁.steps⟩ := by ext; dsimp; omega
      obtain ⟨hcs, hsu⟩ := append_step_right L₁ L₂ hj
      rw [heq, hcs, hsu]
      exact (L₂.dist_step_le_ultrametricLength ⟨k - L₁.steps, hj⟩).trans (le_max_right _ _)
  · rw [ultrametricLength_le_iff (L₁.append L₂).ultrametricLength_nonneg]; intro ⟨k, hk⟩
    obtain ⟨hcs, hsu⟩ := append_step_left L₁ L₂ hk
    rw [← hcs, ← hsu]
    exact (L₁.append L₂).dist_step_le_ultrametricLength ⟨k, Nat.lt_add_right L₂.steps hk⟩
  · rw [ultrametricLength_le_iff (L₁.append L₂).ultrametricLength_nonneg]; intro ⟨j, hj⟩
    obtain ⟨hcs, hsu⟩ := append_step_right L₁ L₂ hj
    rw [← hcs, ← hsu]
    exact (L₁.append L₂).dist_step_le_ultrametricLength ⟨L₁.steps + j, Nat.add_lt_add_left hj _⟩

end PseudoMetricSpace

end DottedLine

/-- Ultrametric pseudometric $|xy|_u = \inf \{|L|_u : L \in \mathcal{L}_{x, y}\}$ on $X$. -/
def ultrametricPseudoDist {X : Type*} [PseudoMetricSpace X] (x y : X) : ℝ :=
  sInf (Set.range (DottedLine.ultrametricLength : DottedLine X x y → ℝ))
/-- Equational unfolding of `ultrametricPseudoDist`. -/
theorem ultrametricPseudoDist_def {X : Type*} [PseudoMetricSpace X] (x y : X) :
    ultrametricPseudoDist x y =
      sInf (Set.range (DottedLine.ultrametricLength : DottedLine X x y → ℝ)) := rfl

private lemma bddBelow_range_ultrametricLength {X : Type*} [PseudoMetricSpace X] (x y : X) :
    BddBelow (Set.range (DottedLine.ultrametricLength : DottedLine X x y → ℝ)) :=
  ⟨0, by rintro _ ⟨L, rfl⟩; exact L.ultrametricLength_nonneg⟩

/-- `ultrametricPseudoDist x y` is at most the ultrametric length of any dotted line $x \to y$. -/
theorem ultrametricPseudoDist_le_ultrametricLength {X : Type*} [PseudoMetricSpace X] {x y : X}
    (L : DottedLine X x y) : ultrametricPseudoDist x y ≤ L.ultrametricLength :=
  csInf_le (bddBelow_range_ultrametricLength x y) ⟨L, rfl⟩
/-- `ultrametricPseudoDist` is nonnegative. -/
theorem ultrametricPseudoDist_nonneg {X : Type*} [PseudoMetricSpace X] (x y : X) :
    0 ≤ ultrametricPseudoDist x y :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨L, rfl⟩; exact L.ultrametricLength_nonneg)
/-- Greatest-lower-bound characterization of `ultrametricPseudoDist`. -/
theorem le_ultrametricPseudoDist_iff {X : Type*} [PseudoMetricSpace X] {x y : X} {r : ℝ} :
    r ≤ ultrametricPseudoDist x y ↔ ∀ L : DottedLine X x y, r ≤ L.ultrametricLength := by
  rw [ultrametricPseudoDist_def,
    le_csInf_iff (bddBelow_range_ultrametricLength x y) (Set.range_nonempty _)]; simp
/-- If $|xy|_u < r$, there exists a dotted line from $x$ to $y$ of ultrametric length $< r$. -/
theorem exists_dottedLine_ultrametricLength_lt {X : Type*} [PseudoMetricSpace X] {x y : X} {r : ℝ}
    (hr : ultrametricPseudoDist x y < r) : ∃ L : DottedLine X x y, L.ultrametricLength < r := by
  obtain ⟨_, ⟨L, rfl⟩, hL⟩ :=
    (csInf_lt_iff (bddBelow_range_ultrametricLength x y) (Set.range_nonempty _)).mp hr
  exact ⟨L, hL⟩
/-- `ultrametricPseudoDist x y` is bounded above by `dist x y`. -/
theorem ultrametricPseudoDist_le_dist {X : Type*} [PseudoMetricSpace X] (x y : X) :
    ultrametricPseudoDist x y ≤ dist x y :=
  (ultrametricPseudoDist_le_ultrametricLength (DottedLine.single x y)).trans_eq
    (DottedLine.ultrametricLength_single x y)
/-- Self-distance vanishes for `ultrametricPseudoDist`. -/
@[simp, grind =] theorem ultrametricPseudoDist_self {X : Type*} [PseudoMetricSpace X] (x : X) :
    ultrametricPseudoDist x x = 0 :=
  le_antisymm ((ultrametricPseudoDist_le_ultrametricLength (DottedLine.refl x)).trans_eq
    (DottedLine.ultrametricLength_refl x)) (ultrametricPseudoDist_nonneg x x)
/-- Symmetry of `ultrametricPseudoDist`. -/
theorem ultrametricPseudoDist_comm {X : Type*} [PseudoMetricSpace X] (x y : X) :
    ultrametricPseudoDist x y = ultrametricPseudoDist y x :=
  le_antisymm
    (le_ultrametricPseudoDist_iff.mpr fun L ↦
      (ultrametricPseudoDist_le_ultrametricLength L.symm).trans_eq L.ultrametricLength_symm)
    (le_ultrametricPseudoDist_iff.mpr fun L ↦
      (ultrametricPseudoDist_le_ultrametricLength L.symm).trans_eq L.ultrametricLength_symm)

/-- Strong ultrametric triangle inequality for `ultrametricPseudoDist`. -/
theorem ultrametricPseudoDist_triangle_max {X : Type*} [PseudoMetricSpace X] (x y z : X) :
    ultrametricPseudoDist x z ≤ max (ultrametricPseudoDist x y) (ultrametricPseudoDist y z) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set m := max (ultrametricPseudoDist x y) (ultrametricPseudoDist y z)
  obtain ⟨L₁, hL₁⟩ := exists_dottedLine_ultrametricLength_lt (x := x) (y := y) (r := m + ε)
    (by linarith [le_max_left (ultrametricPseudoDist x y) (ultrametricPseudoDist y z)])
  obtain ⟨L₂, hL₂⟩ := exists_dottedLine_ultrametricLength_lt (x := y) (y := z) (r := m + ε)
    (by linarith [le_max_right (ultrametricPseudoDist x y) (ultrametricPseudoDist y z)])
  exact (ultrametricPseudoDist_le_ultrametricLength (L₁.append L₂)).trans
    ((L₁.ultrametricLength_append L₂).trans_le (max_le hL₁.le hL₂.le))

/-- Type wrapper equipping $X$ with the ultrametric pseudometric `ultrametricPseudoDist`. -/
@[ext] structure UltrametricPre (X : Type*) where
  /-- Underlying point in $X$. -/
  val : X

instance instNonemptyUltrametricPre {X : Type*} [Nonempty X] : Nonempty (UltrametricPre X) :=
  ⟨⟨Classical.arbitrary X⟩⟩

/-- Ultrametric pseudometric space structure on `UltrametricPre X`. -/
instance instPseudoMetricSpaceUltrametricPre {X : Type*} [PseudoMetricSpace X] :
    PseudoMetricSpace (UltrametricPre X) where
  dist a b := ultrametricPseudoDist a.val b.val
  dist_self a := ultrametricPseudoDist_self a.val
  dist_comm a b := ultrametricPseudoDist_comm a.val b.val
  dist_triangle a b c :=
    (ultrametricPseudoDist_triangle_max a.val b.val c.val).trans <|
      max_le (by linarith [ultrametricPseudoDist_nonneg b.val c.val])
        (by linarith [ultrametricPseudoDist_nonneg a.val b.val])

/-- `UltrametricPre X` satisfies `IsUltrametricDist`. -/
instance instIsUltrametricDistUltrametricPre {X : Type*} [PseudoMetricSpace X] :
    IsUltrametricDist (UltrametricPre X) where
  dist_triangle_max a b c := ultrametricPseudoDist_triangle_max a.val b.val c.val

/-- Quotient ultrametrization $U(X)$ obtained by identifying points at zero `ultrametricPseudoDist`.
-/
def Ultrametrization (X : Type u) [PseudoMetricSpace X] : Type u :=
  SeparationQuotient (UltrametricPre X)
/-- Metric space structure on `Ultrametrization X`. -/
instance instMetricSpaceUltrametrization {X : Type*} [PseudoMetricSpace X] :
    MetricSpace (Ultrametrization X) :=
  inferInstanceAs (MetricSpace (SeparationQuotient (UltrametricPre X)))

/-- Natural ultrametrization projection $\pi : X \to U(X)$. -/
def ultrametricProj {X : Type*} [PseudoMetricSpace X] (x : X) : Ultrametrization X :=
  SeparationQuotient.mk ⟨x⟩
/-- Equational unfolding of `ultrametricProj`. -/
theorem ultrametricProj_def {X : Type*} [PseudoMetricSpace X] (x : X) :
    ultrametricProj x = SeparationQuotient.mk ⟨x⟩ := rfl
/-- The ultrametrization projection $\pi : X \to U(X)$ is surjective. -/
theorem surjective_ultrametricProj (X : Type*) [PseudoMetricSpace X] :
    Function.Surjective (ultrametricProj (X := X)) := fun u ↦ by
  obtain ⟨⟨x⟩, rfl⟩ := SeparationQuotient.surjective_mk u; exact ⟨x, rfl⟩
instance instNonemptyUltrametrization {X : Type*} [PseudoMetricSpace X] [Nonempty X] :
    Nonempty (Ultrametrization X) := ⟨ultrametricProj (Classical.arbitrary X)⟩

/-- Distance in `Ultrametrization X` equals `ultrametricPseudoDist`. -/
@[simp, grind =] theorem dist_ultrametricProj {X : Type*} [PseudoMetricSpace X] (x y : X) :
    dist (ultrametricProj x) (ultrametricProj y) = ultrametricPseudoDist x y :=
  SeparationQuotient.dist_mk (⟨x⟩ : UltrametricPre X) ⟨y⟩
/-- Extended distance in `Ultrametrization X` equals `ENNReal.ofReal (ultrametricPseudoDist x y)`.
-/
@[simp, grind =] theorem edist_ultrametricProj {X : Type*} [PseudoMetricSpace X] (x y : X) :
    edist (ultrametricProj x) (ultrametricProj y) = ENNReal.ofReal (ultrametricPseudoDist x y) := by
  rw [edist_dist, dist_ultrametricProj]
/-- Equality in `Ultrametrization X` holds iff `ultrametricPseudoDist x y = 0`. -/
@[simp, grind =] theorem ultrametricProj_eq_iff {X : Type*} [PseudoMetricSpace X] {x y : X} :
    ultrametricProj x = ultrametricProj y ↔ ultrametricPseudoDist x y = 0 := by
  rw [← dist_eq_zero, dist_ultrametricProj]

/-- `Ultrametrization X` is an ultrametric space. -/
instance instIsUltrametricDistUltrametrization {X : Type*} [PseudoMetricSpace X] :
    IsUltrametricDist (Ultrametrization X) where
  dist_triangle_max u v w := by
    obtain ⟨x, rfl⟩ := surjective_ultrametricProj X u
    obtain ⟨y, rfl⟩ := surjective_ultrametricProj X v
    obtain ⟨z, rfl⟩ := surjective_ultrametricProj X w
    simpa only [dist_ultrametricProj] using ultrametricPseudoDist_triangle_max x y z

/-- The natural projection $\pi : X \to U(X)$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_ultrametricProj (X : Type*) [PseudoMetricSpace X] :
    LipschitzWith 1 (ultrametricProj (X := X)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using ultrametricPseudoDist_le_dist x y
/-- The natural projection $\pi : X \to U(X)$ is continuous. -/
theorem continuous_ultrametricProj (X : Type*) [PseudoMetricSpace X] :
    Continuous (ultrametricProj (X := X)) := (lipschitzWith_one_ultrametricProj X).continuous

/-- Extended diameter of `Ultrametrization X` as a supremum over pairs in $X$. -/
theorem ediam_univ_ultrametrization (X : Type*) [PseudoMetricSpace X] :
    Metric.ediam (Set.univ : Set (Ultrametrization X)) =
      ⨆ (x : X) (y : X), ENNReal.ofReal (ultrametricPseudoDist x y) := by
  refine le_antisymm (Metric.ediam_le fun u _ v _ ↦ ?_)
    (iSup₂_le fun x y ↦ edist_ultrametricProj x y ▸
      Metric.edist_le_ediam_of_mem (Set.mem_univ _) (Set.mem_univ _))
  obtain ⟨x, rfl⟩ := surjective_ultrametricProj X u
  obtain ⟨y, rfl⟩ := surjective_ultrametricProj X v
  rw [edist_ultrametricProj]
  exact le_iSup₂ (f := fun a b ↦ ENNReal.ofReal (ultrametricPseudoDist a b)) x y

private lemma ultrametricPseudoDist_le_add_distortion {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {R : Set (X × Y)} (hR : ∀ x : X, ∃ y : Y, (x, y) ∈ R)
    (hfin : Metric.edistortion R ≠ ⊤) {x x' : X} {y y' : Y}
    (hxy : (x, y) ∈ R) (hx'y' : (x', y') ∈ R) :
    ultrametricPseudoDist y y' ≤ ultrametricPseudoDist x x' + Metric.distortion R := by
  have hle : ∀ L : DottedLine X x x',
      ultrametricPseudoDist y y' ≤ L.ultrametricLength + Metric.distortion R := fun L ↦ by
    rcases Nat.eq_zero_or_pos L.steps with h0 | hpos
    · have h0last : (0 : Fin (L.steps + 1)) = Fin.last L.steps := by ext; simp [h0]
      obtain rfl : x = x' := L.source.symm.trans (h0last ▸ L.target)
      have hsub := Metric.abs_dist_sub_le_distortion hfin hxy hx'y'
      rw [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at hsub
      linarith [ultrametricPseudoDist_le_dist y y', L.ultrametricLength_nonneg]
    · classical
      let ptsY : Fin (L.steps + 1) → Y := fun k ↦
        if k = 0 then y else if k = Fin.last L.steps then y' else (hR (L.pts k)).choose
      have h0_ne : (0 : Fin (L.steps + 1)) ≠ Fin.last L.steps := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      have hrel : ∀ k : Fin (L.steps + 1), (L.pts k, ptsY k) ∈ R := fun k ↦ by
        dsimp only [ptsY]; split_ifs with hk0 hkl
        · subst hk0; simpa [L.source] using hxy
        · subst hkl; simpa [L.target] using hx'y'
        · exact (hR (L.pts k)).choose_spec
      let LY : DottedLine Y y y' :=
        ⟨L.steps, ptsY, by simp [ptsY], by simp [ptsY, h0_ne.symm]⟩
      refine (ultrametricPseudoDist_le_ultrametricLength LY).trans ?_
      rw [DottedLine.ultrametricLength_le_iff
        (add_nonneg L.ultrametricLength_nonneg (Metric.distortion_nonneg R))]
      intro i
      have hstep := Metric.abs_dist_sub_le_distortion hfin (hrel i.castSucc) (hrel i.succ)
      linarith [(abs_le.mp hstep).1, L.dist_step_le_ultrametricLength i]
  have hglb : ultrametricPseudoDist y y' - Metric.distortion R ≤ ultrametricPseudoDist x x' :=
    le_ultrametricPseudoDist_iff.mpr fun L ↦ by linarith [hle L]
  linarith

/-- Ultrametrization contracts extended Gromov–Hausdorff distance:
$d_{\mathrm{GH}}(U(X), U(Y)) \le d_{\mathrm{GH}}(X, Y)$. -/
theorem correspondenceEGHDist_ultrametrization_le (X Y : Type*)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    Metric.correspondenceEGHDist (Ultrametrization X) (Ultrametrization Y) ≤
      Metric.correspondenceEGHDist X Y := by
  rw [Metric.correspondenceEGHDist_def, Metric.correspondenceEGHDist_def]; gcongr
  refine le_iInf₂ fun R hR ↦ ?_
  let RU : Set (Ultrametrization X × Ultrametrization Y) :=
    Prod.map ultrametricProj ultrametricProj '' R
  have hRU : Metric.IsCorrespondence RU :=
    ⟨fun u ↦ let ⟨x, hx⟩ := surjective_ultrametricProj X u
       let ⟨y, hxy⟩ := hR.1 x; ⟨ultrametricProj y, ⟨(x, y), hxy, by simp [hx]⟩⟩,
     fun v ↦ let ⟨y, hy⟩ := surjective_ultrametricProj Y v
       let ⟨x, hxy⟩ := hR.2 y; ⟨ultrametricProj x, ⟨(x, y), hxy, by simp [hy]⟩⟩⟩
  refine iInf₂_le_of_le RU hRU ?_
  by_cases hfin : Metric.edistortion R = ⊤
  · rw [hfin]; exact le_top
  rw [Metric.edistortion_le_iff]
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩ _ ⟨⟨x', y'⟩, hx'y', rfl⟩
  simp only [Prod.map_apply, edist_dist, Real.dist_eq, dist_ultrametricProj]
  have h1 := ultrametricPseudoDist_le_add_distortion hR.1 hfin hxy hx'y'
  have h2 := ultrametricPseudoDist_le_add_distortion (R := SetRel.inv R) hR.inv.1
    (by simpa using hfin) hxy hx'y'
  rw [Metric.distortion_inv] at h2
  exact (ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩)).trans_eq
    (Metric.ofReal_distortion hfin)

/-- Zero Gromov–Hausdorff distance is preserved under ultrametrization. -/
theorem correspondenceEGHDist_ultrametrization_eq_zero {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (h : Metric.correspondenceEGHDist X Y = 0) :
    Metric.correspondenceEGHDist (Ultrametrization X) (Ultrametrization Y) = 0 :=
  le_antisymm ((correspondenceEGHDist_ultrametrization_le X Y).trans_eq h) bot_le
/-- Subsets have zero Hausdorff distance if and only if their closures coincide. -/
theorem hausdorffEDist_eq_zero_iff_closure_eq {Z : Type*} [PseudoMetricSpace Z] (A B : Set Z) :
    Metric.hausdorffEDist A B = 0 ↔ closure A = closure B :=
  Metric.hausdorffEDist_zero_iff_closure_eq_closure
/-- For any subsets $A, B \subseteq Z$, $d_{\mathrm{GH}}(A, B) \le d_H(A, B)$. -/
theorem correspondenceEGHDist_subtype_le_hausdorffEDist {Z : Type*} [PseudoMetricSpace Z]
    (A B : Set Z) : Metric.correspondenceEGHDist A B ≤ Metric.hausdorffEDist A B := by
  simpa only [Subtype.range_coe] using Metric.correspondenceEGHDist_le_hausdorffEDist_of_isometry
    (isometry_subtype_coe : Isometry (Subtype.val : A → Z))
    (isometry_subtype_coe : Isometry (Subtype.val : B → Z))
/-- Subsets at zero Hausdorff distance have zero Gromov–Hausdorff distance. -/
theorem correspondenceEGHDist_subtype_eq_zero_of_hausdorffEDist_eq_zero {Z : Type*}
    [PseudoMetricSpace Z] {A B : Set Z} (h : Metric.hausdorffEDist A B = 0) :
    Metric.correspondenceEGHDist A B = 0 :=
  le_antisymm ((correspondenceEGHDist_subtype_le_hausdorffEDist A B).trans_eq h) bot_le
/-- Subsets at zero Hausdorff distance have ultrametrizations at zero Gromov–Hausdorff distance. -/
theorem correspondenceEGHDist_ultrametrization_subtype_eq_zero_of_hausdorffEDist_eq_zero
    {Z : Type*} [PseudoMetricSpace Z] {A B : Set Z} (h : Metric.hausdorffEDist A B = 0) :
    Metric.correspondenceEGHDist (Ultrametrization A) (Ultrametrization B) = 0 :=
  correspondenceEGHDist_ultrametrization_eq_zero
    (correspondenceEGHDist_subtype_eq_zero_of_hausdorffEDist_eq_zero h)

/-- Zero Gromov–Hausdorff distance preserves $d_{\mathrm{GH}}(Z, \cdot)$ on both $X$ and $U(X)$. -/
theorem correspondenceEGHDist_eq_and_ultrametrization_eq_of_zero {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (Z : Type*) [PseudoMetricSpace Z]
    (h : Metric.correspondenceEGHDist X Y = 0) :
    Metric.correspondenceEGHDist Z X = Metric.correspondenceEGHDist Z Y ∧
      Metric.correspondenceEGHDist Z (Ultrametrization X) =
        Metric.correspondenceEGHDist Z (Ultrametrization Y) :=
  ⟨Metric.correspondenceEGHDist_eq_of_zero_right h,
   Metric.correspondenceEGHDist_eq_of_zero_right (correspondenceEGHDist_ultrametrization_eq_zero h)⟩
/-- Subspace Hausdorff form of `correspondenceEGHDist_eq_and_ultrametrization_eq_of_zero`. -/
theorem correspondenceEGHDist_eq_and_ultrametrization_eq_of_hausdorffEDist_eq_zero
    {W : Type*} [PseudoMetricSpace W] {A B : Set W} (Z : Type*) [PseudoMetricSpace Z]
    (h : Metric.hausdorffEDist A B = 0) :
    Metric.correspondenceEGHDist Z A = Metric.correspondenceEGHDist Z B ∧
      Metric.correspondenceEGHDist Z (Ultrametrization A) =
        Metric.correspondenceEGHDist Z (Ultrametrization B) :=
  correspondenceEGHDist_eq_and_ultrametrization_eq_of_zero Z
    (correspondenceEGHDist_subtype_eq_zero_of_hausdorffEDist_eq_zero h)

/-- If $d_{\mathrm{GH}}(X, Y) = 0$ on nonempty spaces, then $\mathrm{ediam}(X) = \mathrm{ediam}(Y)$
and $\mathrm{ediam}(U(X)) = \mathrm{ediam}(U(Y))$. -/
theorem ediam_eq_and_ediam_ultrametrization_eq_of_zero {X Y : Type*}
    [PseudoMetricSpace X] [Nonempty X] [PseudoMetricSpace Y] [Nonempty Y]
    (h : Metric.correspondenceEGHDist X Y = 0) :
    Metric.ediam (Set.univ : Set X) = Metric.ediam (Set.univ : Set Y) ∧
      Metric.ediam (Set.univ : Set (Ultrametrization X)) =
        Metric.ediam (Set.univ : Set (Ultrametrization Y)) := by
  obtain ⟨h1, h2⟩ := correspondenceEGHDist_eq_and_ultrametrization_eq_of_zero PUnit.{1} h
  exact ⟨by rw [← two_mul_correspondenceEGHDist_punit_eq_ediam.{_, 0} X,
              ← two_mul_correspondenceEGHDist_punit_eq_ediam.{_, 0} Y, h1],
         by rw [← two_mul_correspondenceEGHDist_punit_eq_ediam.{_, 0} (Ultrametrization X),
              ← two_mul_correspondenceEGHDist_punit_eq_ediam.{_, 0} (Ultrametrization Y), h2]⟩
/-- Real `Metric.diam` invariance of $X$ and $U(X)$ under $d_{\mathrm{GH}}(X, Y) = 0$. -/
theorem diam_eq_and_diam_ultrametrization_eq_of_zero {X Y : Type*}
    [PseudoMetricSpace X] [Nonempty X] [PseudoMetricSpace Y] [Nonempty Y]
    (h : Metric.correspondenceEGHDist X Y = 0) :
    Metric.diam (Set.univ : Set X) = Metric.diam (Set.univ : Set Y) ∧
      Metric.diam (Set.univ : Set (Ultrametrization X)) =
        Metric.diam (Set.univ : Set (Ultrametrization Y)) := by
  obtain ⟨h1, h2⟩ := ediam_eq_and_ediam_ultrametrization_eq_of_zero h
  exact ⟨by simp [Metric.diam, h1], by simp [Metric.diam, h2]⟩
/-- Subspace Hausdorff form of `ediam_eq_and_ediam_ultrametrization_eq_of_zero`. -/
theorem ediam_subtype_eq_and_ediam_ultrametrization_eq_of_hausdorffEDist_eq_zero
    {W : Type*} [PseudoMetricSpace W] {A B : Set W} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : Metric.hausdorffEDist A B = 0) :
    Metric.ediam (Set.univ : Set A) = Metric.ediam (Set.univ : Set B) ∧
      Metric.ediam (Set.univ : Set (Ultrametrization A)) =
        Metric.ediam (Set.univ : Set (Ultrametrization B)) := by
  let _ : Nonempty A := hA.to_subtype; let _ : Nonempty B := hB.to_subtype
  exact ediam_eq_and_ediam_ultrametrization_eq_of_zero
    (correspondenceEGHDist_subtype_eq_zero_of_hausdorffEDist_eq_zero h)

/-! ### Dotted-Connected Spaces -/

/-- A pseudometric space $X$ is dotted-connected if it is nonempty and $U(X)$ is a subsingleton. -/
def IsDottedConnected (X : Type*) [PseudoMetricSpace X] : Prop :=
  Nonempty X ∧ Subsingleton (Ultrametrization X)
/-- Equational unfolding of `IsDottedConnected`. -/
theorem isDottedConnected_def (X : Type*) [PseudoMetricSpace X] :
    IsDottedConnected X = (Nonempty X ∧ Subsingleton (Ultrametrization X)) := rfl
/-- Logical characterization of `IsDottedConnected`. -/
@[simp, grind =] theorem isDottedConnected_iff {X : Type*} [PseudoMetricSpace X] :
    IsDottedConnected X ↔ Nonempty X ∧ Subsingleton (Ultrametrization X) := Iff.rfl
/-- Every dotted-connected space is nonempty. -/
theorem IsDottedConnected.nonempty {X : Type*} [PseudoMetricSpace X] (h : IsDottedConnected X) :
    Nonempty X := h.1

/-- Canonical isometric equivalence $U(X) \simeq_{\mathrm{isom}} \Delta_1$ when $X$ is
dotted-connected. -/
def IsDottedConnected.ultrametrizationIsometryEquivPUnit {X : Type*} [PseudoMetricSpace X]
    (h : IsDottedConnected X) : Ultrametrization X ≃ᵢ PUnit :=
  let _ : Subsingleton (Ultrametrization X) := h.2
  { toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ ultrametricProj h.1.some,
    left_inv := fun u ↦ Subsingleton.elim _ u, right_inv := fun _ ↦ rfl,
    isometry_toFun := Isometry.of_dist_eq fun u v ↦ by rw [Subsingleton.elim u v]; simp }

/-- Characterization of `IsDottedConnected X` via $U(X) \simeq_{\mathrm{isom}} \Delta_1$. -/
theorem isDottedConnected_iff_nonempty_isometryEquiv_punit {X : Type*} [PseudoMetricSpace X] :
    IsDottedConnected X ↔ Nonempty (Ultrametrization X ≃ᵢ PUnit) := by
  refine ⟨fun h ↦ ⟨h.ultrametrizationIsometryEquivPUnit⟩, fun ⟨e⟩ ↦ ?_⟩
  obtain ⟨x₀, _⟩ := surjective_ultrametricProj X (e.symm PUnit.unit)
  exact ⟨⟨x₀⟩, e.toEquiv.subsingleton⟩

/-- Characterization of `IsDottedConnected X` by vanishing of `ultrametricPseudoDist`. -/
theorem isDottedConnected_iff_ultrametricPseudoDist_eq_zero {X : Type*} [PseudoMetricSpace X] :
    IsDottedConnected X ↔ Nonempty X ∧ ∀ x y : X, ultrametricPseudoDist x y = 0 := by
  refine ⟨fun ⟨hne, hsub⟩ ↦ ⟨hne, fun x y ↦
      ultrametricProj_eq_iff.mp (@Subsingleton.elim _ hsub _ _)⟩,
    fun ⟨hne, hzero⟩ ↦ ⟨hne, ⟨fun u v ↦ ?_⟩⟩⟩
  obtain ⟨x, rfl⟩ := surjective_ultrametricProj X u
  obtain ⟨y, rfl⟩ := surjective_ultrametricProj X v
  exact ultrametricProj_eq_iff.mpr (hzero x y)

/-- Characterization of `IsDottedConnected X` by $\mathrm{ediam}(U(X)) = 0$. -/
theorem isDottedConnected_iff_ediam_ultrametrization_eq_zero {X : Type*} [PseudoMetricSpace X] :
    IsDottedConnected X ↔
      Nonempty X ∧ Metric.ediam (Set.univ : Set (Ultrametrization X)) = 0 := by
  rw [isDottedConnected_iff_ultrametricPseudoDist_eq_zero, ediam_univ_ultrametrization]
  refine and_congr_right fun _ ↦ ?_
  simp only [ENNReal.iSup_eq_zero, ENNReal.ofReal_eq_zero]
  exact ⟨fun h x y ↦ (h x y).le, fun h x y ↦ le_antisymm (h x y) (ultrametricPseudoDist_nonneg x y)⟩

/-- Characterization of `IsDottedConnected X` by dotted lines of arbitrarily small length. -/
theorem isDottedConnected_iff_forall_pos_exists_dottedLine {X : Type*} [PseudoMetricSpace X] :
    IsDottedConnected X ↔
      Nonempty X ∧ ∀ x y : X, ∀ ε : ℝ, 0 < ε → ∃ L : DottedLine X x y, L.ultrametricLength < ε := by
  rw [isDottedConnected_iff_ultrametricPseudoDist_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun h x y ε hε ↦
      exists_dottedLine_ultrametricLength_lt (by simpa [h x y] using hε), fun h x y ↦ ?_⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (ultrametricPseudoDist_nonneg x y)
  obtain ⟨L, hL⟩ := h x y ε hε
  exact (ultrametricPseudoDist_le_ultrametricLength L).trans (by linarith)

/-- Every path-connected pseudometric space is dotted-connected. -/
theorem isDottedConnected_of_pathConnectedSpace {X : Type*} [PseudoMetricSpace X]
    [PathConnectedSpace X] : IsDottedConnected X := by
  rw [isDottedConnected_iff_forall_pos_exists_dottedLine]
  refine ⟨PathConnectedSpace.nonempty, fun x y ε hε ↦ ?_⟩
  let γ : Path x y := PathConnectedSpace.somePath x y
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  have hN1 : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  let tpt : Fin (N + 2) → unitInterval := fun k ↦
    ⟨(k : ℝ) / (N + 1 : ℝ), ⟨div_nonneg (Nat.cast_nonneg k) hN1.le,
      (div_le_one hN1).mpr (by exact_mod_cast Nat.le_of_lt_succ k.2)⟩⟩
  let L : DottedLine X x y :=
    { steps := N + 1
      pts := fun k ↦ γ (tpt k)
      source := (congrArg γ (by ext; simp [tpt])).trans γ.source
      target := (congrArg γ (by ext; simp [tpt, Fin.last, div_self hN1.ne'])).trans γ.target }
  refine ⟨L, lt_of_le_of_lt ((DottedLine.ultrametricLength_le_iff (half_pos hε).le).mpr fun i ↦ ?_)
    (half_lt_self hε)⟩
  refine (hδ ?_).le
  rw [Subtype.dist_eq, Real.dist_eq, show ((i.castSucc : ℕ) : ℝ) / (N + 1 : ℝ) -
      ((i.succ : ℕ) : ℝ) / (N + 1 : ℝ) = -(1 / (N + 1 : ℝ)) by
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring,
    abs_neg, abs_of_pos (one_div_pos.mpr hN1)]
  exact hN

/-- Rational points of the closed unit interval $[0, 1] \cap \mathbb{Q}$ with the subspace metric.
-/
def RatIccZeroOne : Type := {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, (q : ℝ) = x}
instance instMetricSpaceRatIccZeroOne : MetricSpace RatIccZeroOne := Subtype.metricSpace

/-- The rational unit interval $[0, 1] \cap \mathbb{Q}$ is dotted-connected. -/
theorem isDottedConnected_ratIccZeroOne : IsDottedConnected RatIccZeroOne := by
  rw [isDottedConnected_iff_forall_pos_exists_dottedLine]
  refine ⟨⟨⟨0, ⟨le_rfl, zero_le_one⟩, 0, Rat.cast_zero⟩⟩, fun a b ε hε ↦ ?_⟩
  obtain ⟨⟨ha0, ha1⟩, qa, hqa⟩ := a.2; obtain ⟨⟨hb0, hb1⟩, qb, hqb⟩ := b.2
  have hqa0 : (0 : ℚ) ≤ qa := by exact_mod_cast hqa.symm ▸ ha0
  have hqa1 : qa ≤ 1 := by exact_mod_cast hqa.symm ▸ ha1
  have hqb0 : (0 : ℚ) ≤ qb := by exact_mod_cast hqb.symm ▸ hb0
  have hqb1 : qb ≤ 1 := by exact_mod_cast hqb.symm ▸ hb1
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hN1q : (0 : ℚ) < (N + 1 : ℚ) := by positivity
  have hN1r : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  let qpt : Fin (N + 2) → ℚ := fun k ↦
    (1 - (k : ℚ) / (N + 1 : ℚ)) * qa + ((k : ℚ) / (N + 1 : ℚ)) * qb
  have hqpt_mem : ∀ k : Fin (N + 2), ((qpt k : ℚ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ by
    have ht0 : (0 : ℚ) ≤ (k : ℚ) / (N + 1 : ℚ) := div_nonneg (Nat.cast_nonneg k) hN1q.le
    have ht1 : (k : ℚ) / (N + 1 : ℚ) ≤ 1 :=
      (div_le_one hN1q).mpr (by exact_mod_cast Nat.le_of_lt_succ k.2)
    exact ⟨by exact_mod_cast (show (0 : ℚ) ≤ qpt k by dsimp [qpt]; nlinarith),
           by exact_mod_cast (show qpt k ≤ 1 by dsimp [qpt]; nlinarith)⟩
  let L : DottedLine RatIccZeroOne a b :=
    { steps := N + 1, pts := fun k ↦ ⟨(qpt k : ℝ), hqpt_mem k, qpt k, rfl⟩,
      source := Subtype.ext (by dsimp [qpt]; push_cast; simp [hqa]),
      target := Subtype.ext (by
        dsimp [qpt, Fin.last]
        rw [Nat.cast_add, Nat.cast_one, div_self hN1q.ne']; push_cast; ring_nf; exact hqb) }
  refine ⟨L, lt_of_le_of_lt ((DottedLine.ultrametricLength_le_iff
    (one_div_pos.mpr hN1r).le).mpr fun i ↦ ?_) hN⟩
  change dist ((qpt i.castSucc : ℚ) : ℝ) ((qpt i.succ : ℚ) : ℝ) ≤ 1 / (N + 1 : ℝ)
  have hstep : ((qpt i.castSucc : ℚ) : ℝ) - ((qpt i.succ : ℚ) : ℝ) =
      (a.1 - b.1) / (N + 1 : ℝ) := by
    dsimp [qpt]; simp only [Nat.cast_add, Nat.cast_one]
    push_cast; rw [hqa, hqb]; ring
  rw [Real.dist_eq, hstep, abs_div, abs_of_pos hN1r]
  exact div_le_div_of_nonneg_right (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) hN1r.le

private lemma rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 := fun hr ↦ by
  have hden_ne : (r.den : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr r.den_nz)
  have hq : (r.num : ℚ) ^ 2 = 2 * (r.den : ℚ) ^ 2 :=
    (div_eq_iff hden_ne).mp (by rw [← div_pow, Rat.num_div_den, hr])
  have hnum : r.num ^ 2 = 2 * (r.den : ℤ) ^ 2 := by exact_mod_cast hq
  have hnat : r.num.natAbs ^ 2 = 2 * r.den ^ 2 := by zify; simpa [sq_abs] using hnum
  obtain ⟨k, hk⟩ := Nat.prime_two.dvd_of_dvd_pow ⟨r.den ^ 2, hnat⟩
  have hden_sq : r.den ^ 2 = 2 * k ^ 2 := by
    have h4 : 4 * k ^ 2 = 2 * r.den ^ 2 := by rw [hk] at hnat; ring_nf at hnat ⊢; exact hnat
    omega
  have hdvd_b : 2 ∣ r.den := Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, hden_sq⟩
  have h1 : 2 ∣ 1 := r.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩ hdvd_b
  omega

/-- The rational unit interval $[0, 1] \cap \mathbb{Q}$ is not path-connected. -/
theorem not_pathConnectedSpace_ratIccZeroOne : ¬ PathConnectedSpace RatIccZeroOne := fun hpc ↦ by
  let p₀ : RatIccZeroOne := ⟨0, ⟨le_rfl, zero_le_one⟩, 0, Rat.cast_zero⟩
  let p₁ : RatIccZeroOne := ⟨1, ⟨zero_le_one, le_rfl⟩, 1, Rat.cast_one⟩
  let γ : Path p₀ p₁ := @PathConnectedSpace.somePath _ _ hpc p₀ p₁
  let g : ℝ → ℝ := fun t ↦ (γ.extend t).1
  have hg : Continuous g := continuous_subtype_val.comp γ.continuous_extend
  have hg0 : g 0 = 0 := congrArg Subtype.val γ.extend_zero
  have hg1 : g 1 = 1 := congrArg Subtype.val γ.extend_one
  have hle2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr (by norm_num)
  have hz : Real.sqrt 2 / 2 ∈ Set.Icc (g 0) (g 1) := by
    rw [hg0, hg1]; exact ⟨by positivity, by linarith⟩
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hg.continuousOn hz
  obtain ⟨q, hq⟩ := (γ.extend t).2.2
  have h2q : 2 * (q : ℝ) = Real.sqrt 2 := by linarith [hq, ht]
  have hsq : (((2 * q) ^ 2 : ℚ) : ℝ) = 2 := by
    push_cast; nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
  exact rat_sq_ne_two (2 * q) (by exact_mod_cast hsq)

end Ultrametrization

/-! ### 3. Kuratowski's Embedding and Segment Thickenings $D_t(X)$ -/

section KuratowskiEmbedding

/-- Kuratowski's isometric embedding $\Phi_{x_0} : X \to C_b(X)$ sending $x \in X$ to
$y \mapsto \mathrm{dist}(x, y) - \mathrm{dist}(x_0, y)$. -/
def kuratowskiEmbedding {X : Type u} [PseudoMetricSpace X] (x₀ : X) (x : X) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ dist x y - dist x₀ y)
    ((continuous_const.dist continuous_id).sub (continuous_const.dist continuous_id)) (dist x x₀)
    (fun y ↦ by rw [Real.norm_eq_abs]; exact abs_dist_sub_le x x₀ y)
/-- Pointwise evaluation of `kuratowskiEmbedding`. -/
@[simp, grind =] theorem kuratowskiEmbedding_apply {X : Type*} [PseudoMetricSpace X]
    (x₀ x y : X) : kuratowskiEmbedding x₀ x y = dist x y - dist x₀ y := rfl
/-- At the basepoint $x_0$, `kuratowskiEmbedding x₀ x₀ = 0`. -/
@[simp] theorem kuratowskiEmbedding_basepoint {X : Type*} [PseudoMetricSpace X] (x₀ : X) :
    kuratowskiEmbedding x₀ x₀ = 0 := by ext y; simp

/-- Pairwise distance under `kuratowskiEmbedding x₀` equals `dist x₁ x₂`. -/
@[simp, grind =] theorem dist_kuratowskiEmbedding {X : Type*} [PseudoMetricSpace X]
    (x₀ x₁ x₂ : X) : dist (kuratowskiEmbedding x₀ x₁) (kuratowskiEmbedding x₀ x₂) = dist x₁ x₂ := by
  refine le_antisymm ((BoundedContinuousFunction.dist_le dist_nonneg).mpr fun y ↦ ?_) ?_
  · rw [kuratowskiEmbedding_apply, kuratowskiEmbedding_apply, Real.dist_eq,
      sub_sub_sub_cancel_right]; exact abs_dist_sub_le x₁ x₂ y
  · simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using
      BoundedContinuousFunction.dist_coe_le_dist (f := kuratowskiEmbedding x₀ x₁)
        (g := kuratowskiEmbedding x₀ x₂) x₂
/-- Kuratowski's map $\Phi_{x_0} : X \to C_b(X)$ is an isometry. -/
theorem isometry_kuratowskiEmbedding {X : Type*} [PseudoMetricSpace X] (x₀ : X) :
    Isometry (kuratowskiEmbedding x₀) := Isometry.of_dist_eq (dist_kuratowskiEmbedding x₀)

/-- Subset $D_t(X) \subseteq C_b(X)$ adjoining all affine segments $[\Phi_{x_0}(x), \Phi_{x_0}(y)]$
with $\mathrm{dist}(x, y) \le t$ to $\Phi_{x_0}(X)$. -/
def kuratowskiSegmentSet {X : Type u} [PseudoMetricSpace X] (x₀ : X) (t : ℝ) : Set (X →ᵇ ℝ) :=
  Set.range (kuratowskiEmbedding x₀) ∪
    ⋃ (x : X) (y : X) (_ : dist x y ≤ t),
      segment ℝ (kuratowskiEmbedding x₀ x) (kuratowskiEmbedding x₀ y)
/-- Equational unfolding of `kuratowskiSegmentSet`. -/
theorem kuratowskiSegmentSet_def {X : Type u} [PseudoMetricSpace X] (x₀ : X) (t : ℝ) :
    kuratowskiSegmentSet x₀ t = Set.range (kuratowskiEmbedding x₀) ∪
      ⋃ (x : X) (y : X) (_ : dist x y ≤ t),
        segment ℝ (kuratowskiEmbedding x₀ x) (kuratowskiEmbedding x₀ y) := rfl
/-- Every Kuratowski image $\Phi_{x_0}(x)$ belongs to `kuratowskiSegmentSet x₀ t`. -/
theorem kuratowskiEmbedding_mem_kuratowskiSegmentSet {X : Type*} [PseudoMetricSpace X]
    (x₀ : X) (t : ℝ) (x : X) : kuratowskiEmbedding x₀ x ∈ kuratowskiSegmentSet x₀ t :=
  Set.mem_union_left _ (Set.mem_range_self x)
/-- If $\mathrm{dist}(x, y) \le t$, $[\Phi_{x_0}(x), \Phi_{x_0}(y)] \subseteq D_t(X)$. -/
theorem segment_subset_kuratowskiSegmentSet {X : Type*} [PseudoMetricSpace X] {x₀ x y : X} {t : ℝ}
    (hxy : dist x y ≤ t) :
    segment ℝ (kuratowskiEmbedding x₀ x) (kuratowskiEmbedding x₀ y) ⊆
      kuratowskiSegmentSet x₀ t :=
  fun _ hf ↦ Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨x, y, Set.mem_iUnion.mpr ⟨hxy, hf⟩⟩)

/-- For $t \le 0$, $D_t(X) = \Phi_{x_0}(X)$. -/
theorem kuratowskiSegmentSet_of_nonpos {X : Type*} [PseudoMetricSpace X] (x₀ : X) {t : ℝ}
    (ht : t ≤ 0) : kuratowskiSegmentSet x₀ t = Set.range (kuratowskiEmbedding x₀) := by
  refine Set.Subset.antisymm ?_ Set.subset_union_left
  rintro f (hf | hf)
  · exact hf
  · simp only [Set.mem_iUnion] at hf
    obtain ⟨x, y, hxy, hseg⟩ := hf
    have heq : kuratowskiEmbedding x₀ x = kuratowskiEmbedding x₀ y := dist_eq_zero.mp <| by
      rw [dist_kuratowskiEmbedding]; exact le_antisymm (hxy.trans ht) dist_nonneg
    rw [heq, segment_same, Set.mem_singleton_iff] at hseg
    exact hseg ▸ Set.mem_range_self y
/-- At $t = 0$, $D_0(X) = \Phi_{x_0}(X)$. -/
@[simp, grind =] theorem kuratowskiSegmentSet_zero {X : Type*} [PseudoMetricSpace X] (x₀ : X) :
    kuratowskiSegmentSet x₀ 0 = Set.range (kuratowskiEmbedding x₀) :=
  kuratowskiSegmentSet_of_nonpos x₀ le_rfl

/-- Metric subspace $D_t(X) \subseteq C_b(X)$ in the same universe `Type u` as $X$. -/
def KuratowskiSegmentSpace {X : Type u} [PseudoMetricSpace X] (x₀ : X) (t : ℝ) : Type u :=
  ↥(kuratowskiSegmentSet x₀ t)
instance instMetricSpaceKuratowskiSegmentSpace {X : Type u} [PseudoMetricSpace X] (x₀ : X)
    (t : ℝ) : MetricSpace (KuratowskiSegmentSpace x₀ t) := Subtype.metricSpace
instance instNonemptyKuratowskiSegmentSpace {X : Type u} [PseudoMetricSpace X] (x₀ : X) (t : ℝ) :
    Nonempty (KuratowskiSegmentSpace x₀ t) :=
  ⟨⟨kuratowskiEmbedding x₀ x₀, kuratowskiEmbedding_mem_kuratowskiSegmentSet x₀ t x₀⟩⟩

private lemma joinedIn_kuratowskiSegmentSet_of_dottedLine {X : Type*} [PseudoMetricSpace X]
    {x₀ x y : X} {t : ℝ} (L : DottedLine X x y) (hL : L.ultrametricLength ≤ t) :
    JoinedIn (kuratowskiSegmentSet x₀ t) (kuratowskiEmbedding x₀ x) (kuratowskiEmbedding x₀ y) := by
  have hchain : ∀ k : ℕ, (hk : k ≤ L.steps) →
      JoinedIn (kuratowskiSegmentSet x₀ t) (kuratowskiEmbedding x₀ (L.pts 0))
        (kuratowskiEmbedding x₀ (L.pts ⟨k, Nat.lt_succ_of_le hk⟩)) := by
    intro k; induction k with
    | zero => exact fun _ ↦ JoinedIn.refl (kuratowskiEmbedding_mem_kuratowskiSegmentSet x₀ t _)
    | succ k ih =>
        intro hk
        have hstep : dist (L.pts (⟨k, hk⟩ : Fin L.steps).castSucc)
            (L.pts (⟨k, hk⟩ : Fin L.steps).succ) ≤ t :=
          (L.dist_step_le_ultrametricLength ⟨k, hk⟩).trans hL
        exact (ih (Nat.le_of_succ_le hk)).trans
          (JoinedIn.of_segment_subset (segment_subset_kuratowskiSegmentSet (x₀ := x₀) hstep))
  have hres := hchain L.steps le_rfl
  rwa [L.source, show (⟨L.steps, Nat.lt_succ_of_le le_rfl⟩ : Fin (L.steps + 1)) =
    Fin.last L.steps from rfl, L.target] at hres

/-- If $\mathrm{ediam}(U(X)) < \mathrm{ENNReal.ofReal}\, t$, then $D_t(X)$ is path-connected. -/
theorem pathConnectedSpace_kuratowskiSegmentSpace {X : Type u} [PseudoMetricSpace X] (x₀ : X)
    {t : ℝ} (ht : Metric.ediam (Set.univ : Set (Ultrametrization X)) < ENNReal.ofReal t) :
    PathConnectedSpace (KuratowskiSegmentSpace x₀ t) := by
  have ht_pos : 0 < t := ENNReal.ofReal_pos.mp (bot_le.trans_lt ht)
  change PathConnectedSpace ↥(kuratowskiSegmentSet x₀ t)
  rw [← isPathConnected_iff_pathConnectedSpace]
  refine ⟨kuratowskiEmbedding x₀ x₀, kuratowskiEmbedding_mem_kuratowskiSegmentSet x₀ t x₀, ?_⟩
  have hjoin_pt : ∀ x : X, JoinedIn (kuratowskiSegmentSet x₀ t)
      (kuratowskiEmbedding x₀ x₀) (kuratowskiEmbedding x₀ x) := fun x ↦ by
    have hed : ENNReal.ofReal (ultrametricPseudoDist x₀ x) < ENNReal.ofReal t :=
      edist_ultrametricProj x₀ x ▸
        (Metric.edist_le_ediam_of_mem (Set.mem_univ _) (Set.mem_univ _)).trans_lt ht
    obtain ⟨L, hL⟩ := exists_dottedLine_ultrametricLength_lt
      ((ENNReal.ofReal_lt_ofReal_iff ht_pos).mp hed)
    exact joinedIn_kuratowskiSegmentSet_of_dottedLine L hL.le
  rintro f (⟨x, rfl⟩ | hf_seg)
  · exact hjoin_pt x
  · simp only [Set.mem_iUnion] at hf_seg; obtain ⟨x, y, hxy, hf_mem⟩ := hf_seg
    exact (hjoin_pt x).trans <| JoinedIn.of_segment_subset <|
      ((convex_segment (kuratowskiEmbedding x₀ x) (kuratowskiEmbedding x₀ y)).segment_subset
        (left_mem_segment ℝ _ _) hf_mem).trans (segment_subset_kuratowskiSegmentSet hxy)

/-- If $\mathrm{ediam}(U(X)) = 0$, then $D_0(X)$ is dotted-connected. -/
theorem isDottedConnected_kuratowskiSegmentSpace_zero {X : Type u} [PseudoMetricSpace X] (x₀ : X)
    (h : Metric.ediam (Set.univ : Set (Ultrametrization X)) = 0) :
    IsDottedConnected (KuratowskiSegmentSpace x₀ 0) := by
  let _ : Nonempty X := ⟨x₀⟩
  let g : X → KuratowskiSegmentSpace x₀ 0 := fun x ↦
    ⟨kuratowskiEmbedding x₀ x, kuratowskiEmbedding_mem_kuratowskiSegmentSet x₀ 0 x⟩
  have hsurj : Function.Surjective g := fun ⟨f, hf⟩ ↦ by
    rw [kuratowskiSegmentSet_zero] at hf; obtain ⟨x, rfl⟩ := hf; exact ⟨x, rfl⟩
  have hzero : Metric.correspondenceEGHDist (KuratowskiSegmentSpace x₀ 0) X = 0 :=
    Metric.correspondenceEGHDist_eq_zero_of_surjective_dist_eq hsurj (dist_kuratowskiEmbedding x₀)
  exact isDottedConnected_iff_ediam_ultrametrization_eq_zero.mpr
    ⟨inferInstance, (ediam_eq_and_ediam_ultrametrization_eq_of_zero hzero).2.trans h⟩

private lemma dist_kuratowskiEmbedding_combo_le {X : Type*} [PseudoMetricSpace X] {x₀ u v : X}
    {a b t : ℝ} (hb : 0 ≤ b) (hab : a + b = 1) (huv : dist u v ≤ t) (hb2 : b ≤ 1 / 2) :
    dist (kuratowskiEmbedding x₀ u)
      (a • kuratowskiEmbedding x₀ u + b • kuratowskiEmbedding x₀ v) ≤ t / 2 := by
  have hdiff : kuratowskiEmbedding x₀ u -
      (a • kuratowskiEmbedding x₀ u + b • kuratowskiEmbedding x₀ v) =
        b • (kuratowskiEmbedding x₀ u - kuratowskiEmbedding x₀ v) := by
    calc
      kuratowskiEmbedding x₀ u - (a • kuratowskiEmbedding x₀ u + b • kuratowskiEmbedding x₀ v)
        = (a + b) • kuratowskiEmbedding x₀ u -
            (a • kuratowskiEmbedding x₀ u + b • kuratowskiEmbedding x₀ v) := by rw [hab, one_smul]
      _ = b • (kuratowskiEmbedding x₀ u - kuratowskiEmbedding x₀ v) := by
          rw [add_smul, smul_sub]; abel
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, ← dist_eq_norm,
    dist_kuratowskiEmbedding]
  nlinarith [dist_nonneg (x := u) (y := v)]

/-- For every $t \ge 0$, $d_{\mathrm{GH}}(X, D_t(X)) \le t / 2$. -/
theorem correspondenceEGHDist_kuratowskiSegmentSpace_le {X : Type u} [PseudoMetricSpace X]
    (x₀ : X) {t : ℝ} (ht : 0 ≤ t) :
    Metric.correspondenceEGHDist X (KuratowskiSegmentSpace x₀ t) ≤ ENNReal.ofReal (t / 2) := by
  let R : Set (X × KuratowskiSegmentSpace x₀ t) :=
    {q | dist (kuratowskiEmbedding x₀ q.1) q.2.1 ≤ t / 2}
  have hdiag : ∀ x : X, dist (kuratowskiEmbedding x₀ x) (kuratowskiEmbedding x₀ x) ≤ t / 2 :=
    fun x ↦ by rw [dist_self]; positivity
  have hR : Metric.IsCorrespondence R := by
    refine ⟨fun x ↦ ⟨(⟨kuratowskiEmbedding x₀ x,
        kuratowskiEmbedding_mem_kuratowskiSegmentSet x₀ t x⟩ : KuratowskiSegmentSpace x₀ t),
        hdiag x⟩, ?_⟩
    rintro ⟨f, ⟨x, rfl⟩ | hf_seg⟩
    · exact ⟨x, hdiag x⟩
    · simp only [Set.mem_iUnion] at hf_seg
      obtain ⟨u, v, huv, a, b, ha, hb, hab, rfl⟩ := hf_seg
      by_cases hb2 : b ≤ 1 / 2
      · exact ⟨u, dist_kuratowskiEmbedding_combo_le hb hab huv hb2⟩
      · push Not at hb2; refine ⟨v, ?_⟩
        change dist (kuratowskiEmbedding x₀ v)
          (a • kuratowskiEmbedding x₀ u + b • kuratowskiEmbedding x₀ v) ≤ t / 2
        rw [add_comm (a • _)]
        exact dist_kuratowskiEmbedding_combo_le ha (add_comm b a ▸ hab) (dist_comm v u ▸ huv)
          (by linarith)
  have hed : Metric.edistortion R ≤ ENNReal.ofReal t := by
    rw [Metric.edistortion_le_iff]
    rintro ⟨x, p⟩ (hp : dist (kuratowskiEmbedding x₀ x) p.1 ≤ t / 2)
      ⟨x', p'⟩ (hp' : dist (kuratowskiEmbedding x₀ x') p'.1 ≤ t / 2)
    rw [edist_dist, Real.dist_eq, ← dist_kuratowskiEmbedding x₀ x x']
    change ENNReal.ofReal |dist (kuratowskiEmbedding x₀ x) (kuratowskiEmbedding x₀ x') -
      dist p.1 p'.1| ≤ ENNReal.ofReal t
    refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
    · have h4 := dist_triangle4 (kuratowskiEmbedding x₀ x) p.1 p'.1 (kuratowskiEmbedding x₀ x')
      rw [dist_comm p'.1 (kuratowskiEmbedding x₀ x')] at h4; linarith
    · have h4 := dist_triangle4 p.1 (kuratowskiEmbedding x₀ x) (kuratowskiEmbedding x₀ x') p'.1
      rw [dist_comm p.1 (kuratowskiEmbedding x₀ x)] at h4; linarith
  calc
    Metric.correspondenceEGHDist X (KuratowskiSegmentSpace x₀ t)
      ≤ Metric.edistortion R / 2 := by
        rw [Metric.correspondenceEGHDist_def]; gcongr; exact iInf₂_le R hR
    _ ≤ ENNReal.ofReal t / 2 := by gcongr
    _ = ENNReal.ofReal (t / 2) := by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

private lemma ediam_ultrametrization_le_two_mul_of_isDottedConnected
    {X Y : Type*} [PseudoMetricSpace X] [Nonempty X] [PseudoMetricSpace Y]
    (hY : IsDottedConnected Y) :
    Metric.ediam (Set.univ : Set (Ultrametrization X)) ≤ 2 * Metric.correspondenceEGHDist X Y := by
  calc
    Metric.ediam (Set.univ : Set (Ultrametrization X))
      = 2 * Metric.correspondenceEGHDist (Ultrametrization X) PUnit.{1} :=
        (two_mul_correspondenceEGHDist_punit_right_eq_ediam.{_, 0} (Ultrametrization X)).symm
    _ = 2 * Metric.correspondenceEGHDist (Ultrametrization X) (Ultrametrization Y) := by
        rw [Metric.correspondenceEGHDist_isometryEquiv_right
          (hY.ultrametrizationIsometryEquivPUnit : Ultrametrization Y ≃ᵢ PUnit.{1}).symm]
    _ ≤ 2 * Metric.correspondenceEGHDist X Y := by
        gcongr; exact correspondenceEGHDist_ultrametrization_le X Y

private lemma nonempty_of_correspondenceEGHDist_lt_top {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [Nonempty Y] (h : Metric.correspondenceEGHDist X Y < ⊤) : Nonempty X := by
  by_contra hX; rw [not_nonempty_iff] at hX
  have hi : (⨅ (R : Set (X × Y)) (_ : Metric.IsCorrespondence R), Metric.edistortion R) = ⊤ :=
    iInf_eq_top.mpr fun R ↦ iInf_eq_top.mpr fun hR ↦
      False.elim (hX.false (hR.nonempty_iff.mpr ‹Nonempty Y›).some)
  rw [Metric.correspondenceEGHDist_def, hi, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top] at h
  exact lt_irrefl ⊤ h

/-- Gromov–Hausdorff closure characterization: a metric space $X$ in `Type u` is dotted-connected
if and only if for every $\varepsilon > 0$ there exists a path-connected metric space $Y$ in
`Type u` with $d_{\mathrm{GH}}(X, Y) < \varepsilon$. -/
theorem isDottedConnected_iff_forall_pos_exists_pathConnected (X : Type u) [MetricSpace X] :
    IsDottedConnected X ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ (Y : Type u) (_ : MetricSpace Y),
          PathConnectedSpace Y ∧ Metric.correspondenceEGHDist X Y < ENNReal.ofReal ε := by
  refine ⟨fun hX ε hε ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x₀⟩ := hX.1
    have hed0 := (isDottedConnected_iff_ediam_ultrametrization_eq_zero.mp hX).2
    refine ⟨KuratowskiSegmentSpace x₀ ε, inferInstance,
      pathConnectedSpace_kuratowskiSegmentSpace x₀ (by rw [hed0]; exact ENNReal.ofReal_pos.mpr hε),
      (correspondenceEGHDist_kuratowskiSegmentSpace_le x₀ hε.le).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))⟩
  · have hne : Nonempty X := by
      obtain ⟨Y, instM, hY, hlt⟩ := h 1 zero_lt_one
      let _ := instM; have _ : Nonempty Y := hY.nonempty
      exact nonempty_of_correspondenceEGHDist_lt_top (lt_trans hlt ENNReal.ofReal_lt_top)
    refine isDottedConnected_iff_ediam_ultrametrization_eq_zero.mpr ⟨hne, le_antisymm ?_ bot_le⟩
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨Y, instM, hY, hlt⟩ := h ((δ : ℝ) / 2) (half_pos (NNReal.coe_pos.mpr hδ))
    let _ := instM; let _ := hY
    have hlt_le := hlt.le
    calc
      Metric.ediam (Set.univ : Set (Ultrametrization X))
        ≤ 2 * Metric.correspondenceEGHDist X Y :=
          ediam_ultrametrization_le_two_mul_of_isDottedConnected
            (isDottedConnected_of_pathConnectedSpace (X := Y))
      _ ≤ 2 * ENNReal.ofReal ((δ : ℝ) / 2) := by gcongr
      _ = 0 + (δ : ℝ≥0∞) := by
          rw [zero_add, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
            mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_coe_nnreal]

/-- Sequential Gromov–Hausdorff closure: if $Y_n$ are path-connected pseudometric spaces with
$d_{\mathrm{GH}}(Y_n, X) \to 0$, then $X$ is dotted-connected. -/
theorem isDottedConnected_of_tendsto_pathConnected {X : Type u} [PseudoMetricSpace X]
    {Y : ℕ → Type v} [∀ n, PseudoMetricSpace (Y n)] [∀ n, PathConnectedSpace (Y n)]
    (hlim : Filter.Tendsto (fun n ↦ Metric.correspondenceEGHDist (Y n) X) Filter.atTop (𝓝 0)) :
    IsDottedConnected X := by
  have hne : Nonempty X := by
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))).exists
    have _ : Nonempty (Y n) := (inferInstance : PathConnectedSpace (Y n)).nonempty
    rw [Metric.correspondenceEGHDist_comm] at hn
    exact nonempty_of_correspondenceEGHDist_lt_top (lt_trans hn (by simp))
  refine isDottedConnected_iff_ediam_ultrametrization_eq_zero.mpr ⟨hne, le_antisymm ?_ bot_le⟩
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hhalf : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) / 2 :=
    ENNReal.div_pos (ENNReal.coe_ne_zero.mpr hδ.ne') ENNReal.ofNat_ne_top
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hhalf)).exists
  rw [Metric.correspondenceEGHDist_comm] at hn
  have hn_le := hn.le
  calc
    Metric.ediam (Set.univ : Set (Ultrametrization X))
      ≤ 2 * Metric.correspondenceEGHDist X (Y n) :=
        ediam_ultrametrization_le_two_mul_of_isDottedConnected
          (isDottedConnected_of_pathConnectedSpace (X := Y n))
    _ ≤ 2 * ((δ : ℝ≥0∞) / 2) := by gcongr
    _ = 0 + (δ : ℝ≥0∞) := by
        rw [zero_add, mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

end KuratowskiEmbedding

/-! ### 4. Gromov–Hausdorff Distance to Path-Connected and Dotted-Connected Spaces -/

section ConnectivityDistance

/-- Extended Gromov–Hausdorff distance $t(X) = \inf \{d_{\mathrm{GH}}(X, Y) : Y \text{ is
path-connected}\}$ in `Type u`. -/
def pathConnectedGHDist (X : Type u) [MetricSpace X] : ℝ≥0∞ :=
  ⨅ (Y : Type u) (_ : MetricSpace Y) (_ : PathConnectedSpace Y), Metric.correspondenceEGHDist X Y
/-- Extended Gromov–Hausdorff distance $\tilde{t}(X) = \inf \{d_{\mathrm{GH}}(X, Y) : Y \text{ is
dotted-connected}\}$ in `Type u`. -/
def dottedConnectedGHDist (X : Type u) [MetricSpace X] : ℝ≥0∞ :=
  ⨅ (Y : Type u) (_ : MetricSpace Y) (_ : IsDottedConnected Y), Metric.correspondenceEGHDist X Y
/-- Equational unfolding of `pathConnectedGHDist`. -/
theorem pathConnectedGHDist_def (X : Type u) [MetricSpace X] :
    pathConnectedGHDist X =
      ⨅ (Y : Type u) (_ : MetricSpace Y) (_ : PathConnectedSpace Y),
        Metric.correspondenceEGHDist X Y := rfl
/-- Equational unfolding of `dottedConnectedGHDist`. -/
theorem dottedConnectedGHDist_def (X : Type u) [MetricSpace X] :
    dottedConnectedGHDist X =
      ⨅ (Y : Type u) (_ : MetricSpace Y) (_ : IsDottedConnected Y),
        Metric.correspondenceEGHDist X Y := rfl
/-- Since every path-connected metric space is dotted-connected, $\tilde{t}(X) \le t(X)$. -/
theorem dottedConnectedGHDist_le_pathConnectedGHDist (X : Type u) [MetricSpace X] :
    dottedConnectedGHDist X ≤ pathConnectedGHDist X :=
  le_iInf₂ fun Y instM ↦ le_iInf fun hpc ↦ by
    let _ := instM; let _ := hpc
    exact iInf₂_le_of_le Y instM (iInf_le _ (isDottedConnected_of_pathConnectedSpace (X := Y)))

/-- Exact formulas $\tilde{t}(X) = t(X) = \mathrm{ediam}(U(X)) / 2$ for nonempty $X$. -/
theorem dottedConnectedGHDist_eq_ediam_ultrametrization_div_two (X : Type u) [MetricSpace X]
    [Nonempty X] :
    dottedConnectedGHDist X = Metric.ediam (Set.univ : Set (Ultrametrization X)) / 2 ∧
      pathConnectedGHDist X = Metric.ediam (Set.univ : Set (Ultrametrization X)) / 2 := by
  set c := Metric.ediam (Set.univ : Set (Ultrametrization X))
  have hlow : c / 2 ≤ dottedConnectedGHDist X := by
    refine le_iInf₂ fun Y instM ↦ le_iInf fun hY ↦ ?_
    let _ := instM
    rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
    exact ediam_ultrametrization_le_two_mul_of_isDottedConnected hY
  have hup : pathConnectedGHDist X ≤ c / 2 := by
    by_cases htop : c = ⊤
    · rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]; exact le_top
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let t : ℝ := c.toReal + 2 * (ε : ℝ)
    have ht_pos : 0 < t := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (by positivity)
    have hc_lt : c < ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr
        (by dsimp [t]; linarith [NNReal.coe_pos.mpr hε])
    have hpc : PathConnectedSpace (KuratowskiSegmentSpace x₀ t) :=
      pathConnectedSpace_kuratowskiSegmentSpace x₀ hc_lt
    calc
      pathConnectedGHDist X
        ≤ Metric.correspondenceEGHDist X (KuratowskiSegmentSpace x₀ t) :=
          iInf₂_le_of_le (KuratowskiSegmentSpace x₀ t) inferInstance (iInf_le _ hpc)
      _ ≤ ENNReal.ofReal (t / 2) := correspondenceEGHDist_kuratowskiSegmentSpace_le x₀ ht_pos.le
      _ = c / 2 + (ε : ℝ≥0∞) := by
          rw [show t / 2 = c.toReal / 2 + (ε : ℝ) by dsimp [t]; ring,
            ENNReal.ofReal_add (div_nonneg ENNReal.toReal_nonneg zero_le_two) ε.coe_nonneg,
            ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_toReal htop,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
  have hmid := dottedConnectedGHDist_le_pathConnectedGHDist X
  exact ⟨le_antisymm (hmid.trans hup) hlow, le_antisymm hup (hlow.trans hmid)⟩

/-- Equality $t(X) = \tilde{t}(X)$ for all metric spaces $X$. -/
theorem pathConnectedGHDist_eq_dottedConnectedGHDist (X : Type u) [MetricSpace X] :
    pathConnectedGHDist X = dottedConnectedGHDist X := by
  rcases isEmpty_or_nonempty X with hX | _
  · have htop1 : dottedConnectedGHDist X = ⊤ :=
      iInf_eq_top.mpr fun Y ↦ iInf_eq_top.mpr fun instM ↦ iInf_eq_top.mpr fun hY ↦ by
        let _ := instM; let _ : Nonempty Y := hY.nonempty
        by_contra hlt
        exact hX.false (nonempty_of_correspondenceEGHDist_lt_top (lt_top_iff_ne_top.mpr hlt)).some
    have htop2 : pathConnectedGHDist X = ⊤ :=
      top_unique (htop1 ▸ dottedConnectedGHDist_le_pathConnectedGHDist X)
    rw [htop2, htop1]
  · obtain ⟨hd, hp⟩ := dottedConnectedGHDist_eq_ediam_ultrametrization_div_two X
    exact hp.trans hd.symm

/-- Connectivity distance theorem: for any nonempty metric space $X$,
$2 t(X) = 2 \tilde{t}(X) = \mathrm{ediam}(U(X))$. -/
theorem two_mul_pathConnectedGHDist_eq_ediam_ultrametrization
    (X : Type u) [MetricSpace X] [Nonempty X] :
    2 * pathConnectedGHDist X = 2 * dottedConnectedGHDist X ∧
      2 * dottedConnectedGHDist X = Metric.ediam (Set.univ : Set (Ultrametrization X)) := by
  obtain ⟨hd, hp⟩ := dottedConnectedGHDist_eq_ediam_ultrametrization_div_two X
  exact ⟨by rw [hp, hd],
    by rw [hd, mul_comm, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

/-- Real diameter form $2 t(X).\mathrm{toReal} = 2 \tilde{t}(X).\mathrm{toReal} =
\mathrm{diam}(U(X))$ for any nonempty metric space $X$. -/
theorem two_mul_toReal_pathConnectedGHDist_eq_diam_ultrametrization
    (X : Type u) [MetricSpace X] [Nonempty X] :
    2 * (pathConnectedGHDist X).toReal = 2 * (dottedConnectedGHDist X).toReal ∧
      2 * (dottedConnectedGHDist X).toReal =
        Metric.diam (Set.univ : Set (Ultrametrization X)) := by
  obtain ⟨_, h2⟩ := two_mul_pathConnectedGHDist_eq_ediam_ultrametrization X
  refine ⟨by rw [pathConnectedGHDist_eq_dottedConnectedGHDist], ?_⟩
  rw [Metric.diam, ← h2, ENNReal.toReal_mul, ENNReal.toReal_ofNat]

/-- Non-degenerate benchmark witness: for $\{0, 1\} \subseteq \mathbb{R}$,
$\mathrm{ediam}(U(\{0, 1\})) = 1$ and $t(\{0, 1\}) = \tilde{t}(\{0, 1\}) = 1 / 2$. -/
theorem pathConnectedGHDist_pair_zero_one :
    Metric.ediam (Set.univ : Set (Ultrametrization ({0, 1} : Set ℝ))) = 1 ∧
      pathConnectedGHDist ({0, 1} : Set ℝ) = 1 / 2 ∧
      dottedConnectedGHDist ({0, 1} : Set ℝ) = 1 / 2 := by
  let p₀ : ({0, 1} : Set ℝ) := ⟨0, by simp⟩
  let p₁ : ({0, 1} : Set ℝ) := ⟨1, by simp⟩
  have _ : Nonempty ({0, 1} : Set ℝ) := ⟨p₀⟩
  have hdist01 : ultrametricPseudoDist p₀ p₁ = 1 := by
    refine le_antisymm ((ultrametricPseudoDist_le_dist p₀ p₁).trans_eq
      (by simp [p₀, p₁, Subtype.dist_eq])) (le_ultrametricPseudoDist_iff.mpr fun L ↦ ?_)
    suffices ∃ i : Fin L.steps, (L.pts i.castSucc).1 = 0 ∧ (L.pts i.succ).1 = 1 by
      obtain ⟨i, hi0, hi1⟩ := this
      exact (show (1 : ℝ) = dist (L.pts i.castSucc) (L.pts i.succ) by
        rw [Subtype.dist_eq, hi0, hi1, Real.dist_eq]; norm_num).trans_le
        (L.dist_step_le_ultrametricLength i)
    by_contra! hno
    have hall0 : ∀ k : ℕ, (hk : k ≤ L.steps) → (L.pts ⟨k, Nat.lt_succ_of_le hk⟩).1 = 0 := by
      intro k; induction k with
      | zero => exact fun _ ↦ congrArg Subtype.val L.source
      | succ k ih =>
          intro hk
          have hmem := (L.pts ⟨k + 1, Nat.lt_succ_of_le hk⟩).2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with h0 | h1
          · exact h0
          · exact False.elim (hno ⟨k, hk⟩ (ih (Nat.le_of_succ_le hk)) h1)
    have h0 : (L.pts (Fin.last L.steps)).1 = 0 := hall0 L.steps le_rfl
    have h1 : (L.pts (Fin.last L.steps)).1 = 1 := congrArg Subtype.val L.target
    linarith
  have hediam : Metric.ediam (Set.univ : Set (Ultrametrization ({0, 1} : Set ℝ))) = 1 := by
    rw [ediam_univ_ultrametrization]
    refine le_antisymm (iSup₂_le fun x y ↦ ?_) ?_
    · refine (ENNReal.ofReal_le_ofReal (ultrametricPseudoDist_le_dist x y)).trans ?_
      have hx : x.1 = 0 ∨ x.1 = 1 := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using x.2
      have hy : y.1 = 0 ∨ y.1 = 1 := by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using y.2
      have hd : dist x y ≤ 1 := by
        rw [Subtype.dist_eq, Real.dist_eq]
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> norm_num [hx, hy]
      simpa using ENNReal.ofReal_le_ofReal hd
    · exact (show (1 : ℝ≥0∞) = ENNReal.ofReal (ultrametricPseudoDist p₀ p₁) by
        simp [hdist01]).trans_le
        (le_iSup₂ (f := fun a b ↦ ENNReal.ofReal (ultrametricPseudoDist a b)) p₀ p₁)
  obtain ⟨hd, hp⟩ := dottedConnectedGHDist_eq_ediam_ultrametrization_div_two ({0, 1} : Set ℝ)
  exact ⟨hediam, by rw [hp, hediam], by rw [hd, hediam]⟩

end ConnectivityDistance

end Papers.arxiv_2412_18888
