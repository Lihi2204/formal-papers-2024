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
public import PaperLib.Topology.FixedPoint.Nadler
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UnitInterval

/-!
# Stability of Cost Functions

Formalizes Section 5 of Needham and Semrad, *Stability of Hypergraph Invariants and
Transformations* (`arXiv:2412.02020v1`): the network Hausdorff map, its connection to metric
Hausdorff spaces (`Metric.ClosedBoundeds`) and Gromov–Hausdorff stability, the hypernetwork
Hausdorff map, non-negative cross curvature (NNCC) spaces, and stability of NNCC under
hypernetwork Gromov–Hausdorff limits.

## Main declarations

- **Network Hausdorff map**: `Network.HausSet`, `networkHausFwd`, `networkHausBwd`,
  `networkHausKernel`, `networkHausdorffMap`, `networkEDist_networkHausdorffMap_le`,
  `networkDist_networkHausdorffMap_le_of_ne_top`, `networkDist_networkHausdorffMap_le`,
  `unbounded_networkHaus_not_bddAbove`.
- **Metric space Hausdorff stability**: `Network.ofMetricSpace`,
  `networkHausKernel_ofMetricSpace_eq_hausdorffDist`,
  `networkEDist_ofMetricSpace_closedBoundeds_eq_networkHausdorffMap`,
  `networkEDist_ofMetricSpace_closedBoundeds_le`, `correspondenceEGHDist_closedBoundeds_le`,
  `networkDist_ofMetricSpace_closedBoundeds_le`, `ghDist_nonemptyCompacts_le`.
- **Hypernetwork Hausdorff map**: `Hypernetwork.NonemptySubsets`, `hypernetworkHausFwd`,
  `hypernetworkHausBwd`, `hypernetworkHausKernel`, `hypernetworkHausdorffMap`,
  `Hypernetwork.strongIso_ofNetwork_hausdorffMap`,
  `hypernetworkEDist_hypernetworkHausdorffMap_le`,
  `hypernetworkDist_hypernetworkHausdorffMap_le_of_ne_top`,
  `hypernetworkDist_hypernetworkHausdorffMap_le`.
- **Non-negative cross curvature**: `Hypernetwork.IsNNCC`, `hypernetwork_isBounded_of_tendsto`,
  `hypernetwork_isNNCC_of_tendsto`.
- **Intended-domain examples**: `unitIntervalSqHypernetwork`, `expandedIntervalSqHypernetwork`,
  `isNNCC_unitIntervalSq_via_stability`, `exampleNonNNCCHypernetwork`,
  `not_isNNCC_exampleNonNNCCHypernetwork`, `networkHausKernel_Icc_zero_one_zero_two`.

## Source correspondence

Section 5 (`\label{sec:stability_of_cost_functions}`) of
`main_body.tex` (`arXiv:2412.02020v1`):
- `\label{thm:stability_of_Hausdorff_map}`: `Network.ofMetricSpace`,
  `networkHausKernel_ofMetricSpace_eq_hausdorffDist`,
  `networkEDist_ofMetricSpace_closedBoundeds_le`, `correspondenceEGHDist_closedBoundeds_le`,
  `networkDist_ofMetricSpace_closedBoundeds_le`, `ghDist_nonemptyCompacts_le`.
- `\label{thm:network_hausdorff_map}`: `Network.HausSet`, `networkHausFwd`, `networkHausBwd`,
  `networkHausKernel`, `networkHausdorffMap`, `networkEDist_networkHausdorffMap_le`,
  `networkDist_networkHausdorffMap_le_of_ne_top`, `networkDist_networkHausdorffMap_le`.
- `\label{thm:hypernetwork_hausdorff_map}`: `Hypernetwork.NonemptySubsets`,
  `hypernetworkHausFwd`, `hypernetworkHausBwd`, `hypernetworkHausKernel`,
  `hypernetworkHausdorffMap`, `hypernetworkEDist_hypernetworkHausdorffMap_le`,
  `hypernetworkDist_hypernetworkHausdorffMap_le_of_ne_top`,
  `hypernetworkDist_hypernetworkHausdorffMap_le`.
- `\label{def:NNCC}`: `Hypernetwork.IsNNCC`, `Hypernetwork.isNNCC_def`.
- `\label{thm:nonnegative_cross_curvature}`: `hypernetwork_isBounded_of_tendsto`,
  `hypernetwork_isNNCC_of_tendsto`.
-/

@[expose] public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_02020

universe u

private lemma abs_sub_le_toReal_of_edist_le {a b : ℝ} {e : ℝ≥0∞} (he : e ≠ ⊤)
    (h : edist a b ≤ e) : |a - b| ≤ e.toReal := by
  rw [← ENNReal.ofReal_toReal he, edist_dist, Real.dist_eq,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h
  exact h

private lemma csInf_le_csInf_add {ι : Type*} {B : Set ι} (hB : B.Nonempty)
    {f₁ f₂ : ι → ℝ} (hb₁ : BddBelow (f₁ '' B)) {r : ℝ}
    (hle : ∀ y ∈ B, f₁ y ≤ f₂ y + r) :
    sInf (f₁ '' B) ≤ sInf (f₂ '' B) + r := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (hB.image f₂) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact sub_le_iff_le_add.mpr ((csInf_le hb₁ ⟨y, hy, rfl⟩).trans (hle y hy))

private lemma csSup_le_csSup_add {ι : Type*} {A : Set ι} (hA : A.Nonempty)
    {g₁ g₂ : ι → ℝ} (hb₂ : BddAbove (g₂ '' A)) {r : ℝ}
    (hle : ∀ x ∈ A, g₁ x ≤ g₂ x + r) :
    sSup (g₁ '' A) ≤ sSup (g₂ '' A) + r := by
  refine csSup_le (hA.image g₁) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (hle x hx).trans (add_le_add (le_csSup hb₂ ⟨x, hx, rfl⟩) le_rfl)

private lemma abs_hausKernel_sub_le {ι₁ ι₂ : Type*} {A : Set ι₁} {B : Set ι₂}
    (hA : A.Nonempty) (hB : B.Nonempty) {k₁ k₂ : ι₁ → ι₂ → ℝ}
    (hb₁ : ∃ C₁ : ℝ, ∀ x ∈ A, ∀ y ∈ B, |k₁ x y| ≤ C₁)
    (hb₂ : ∃ C₂ : ℝ, ∀ x ∈ A, ∀ y ∈ B, |k₂ x y| ≤ C₂)
    {r : ℝ} (hdist : ∀ x ∈ A, ∀ y ∈ B, |k₁ x y - k₂ x y| ≤ r) :
    |max (sSup ((fun x ↦ sInf ((fun y ↦ k₁ x y) '' B)) '' A))
          (sSup ((fun y ↦ sInf ((fun x ↦ k₁ x y) '' A)) '' B)) -
     max (sSup ((fun x ↦ sInf ((fun y ↦ k₂ x y) '' B)) '' A))
          (sSup ((fun y ↦ sInf ((fun x ↦ k₂ x y) '' A)) '' B))| ≤ r := by
  obtain ⟨C₁, hC₁⟩ := hb₁
  obtain ⟨C₂, hC₂⟩ := hb₂
  have hbb₁ : ∀ x ∈ A, BddBelow ((fun y ↦ k₁ x y) '' B) := fun x hx ↦
    ⟨-C₁, by rintro _ ⟨y, hy, rfl⟩; exact (abs_le.mp (hC₁ x hx y hy)).1⟩
  have hbb₂ : ∀ x ∈ A, BddBelow ((fun y ↦ k₂ x y) '' B) := fun x hx ↦
    ⟨-C₂, by rintro _ ⟨y, hy, rfl⟩; exact (abs_le.mp (hC₂ x hx y hy)).1⟩
  have hbb₁' : ∀ y ∈ B, BddBelow ((fun x ↦ k₁ x y) '' A) := fun y hy ↦
    ⟨-C₁, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hC₁ x hx y hy)).1⟩
  have hbb₂' : ∀ y ∈ B, BddBelow ((fun x ↦ k₂ x y) '' A) := fun y hy ↦
    ⟨-C₂, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hC₂ x hx y hy)).1⟩
  obtain ⟨y₀, hy₀⟩ := id hB
  obtain ⟨x₀, hx₀⟩ := id hA
  have hba₁ : BddAbove ((fun x ↦ sInf ((fun y ↦ k₁ x y) '' B)) '' A) := ⟨C₁, by
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le (hbb₁ x hx) ⟨y₀, hy₀, rfl⟩).trans ((le_abs_self _).trans (hC₁ x hx y₀ hy₀))⟩
  have hba₂ : BddAbove ((fun x ↦ sInf ((fun y ↦ k₂ x y) '' B)) '' A) := ⟨C₂, by
    rintro _ ⟨x, hx, rfl⟩
    exact (csInf_le (hbb₂ x hx) ⟨y₀, hy₀, rfl⟩).trans ((le_abs_self _).trans (hC₂ x hx y₀ hy₀))⟩
  have hba₁' : BddAbove ((fun y ↦ sInf ((fun x ↦ k₁ x y) '' A)) '' B) := ⟨C₁, by
    rintro _ ⟨y, hy, rfl⟩
    exact (csInf_le (hbb₁' y hy) ⟨x₀, hx₀, rfl⟩).trans ((le_abs_self _).trans (hC₁ x₀ hx₀ y hy))⟩
  have hba₂' : BddAbove ((fun y ↦ sInf ((fun x ↦ k₂ x y) '' A)) '' B) := ⟨C₂, by
    rintro _ ⟨y, hy, rfl⟩
    exact (csInf_le (hbb₂' y hy) ⟨x₀, hx₀, rfl⟩).trans ((le_abs_self _).trans (hC₂ x₀ hx₀ y hy))⟩
  let f₁ := sSup ((fun x ↦ sInf ((fun y ↦ k₁ x y) '' B)) '' A)
  let f₂ := sSup ((fun x ↦ sInf ((fun y ↦ k₂ x y) '' B)) '' A)
  let g₁ := sSup ((fun y ↦ sInf ((fun x ↦ k₁ x y) '' A)) '' B)
  let g₂ := sSup ((fun y ↦ sInf ((fun x ↦ k₂ x y) '' A)) '' B)
  have hf₁₂ : f₁ ≤ f₂ + r := csSup_le_csSup_add hA hba₂ fun x hx ↦
    csInf_le_csInf_add hB (hbb₁ x hx) fun y hy ↦ by linarith [(abs_le.mp (hdist x hx y hy)).2]
  have hf₂₁ : f₂ ≤ f₁ + r := csSup_le_csSup_add hA hba₁ fun x hx ↦
    csInf_le_csInf_add hB (hbb₂ x hx) fun y hy ↦ by linarith [(abs_le.mp (hdist x hx y hy)).1]
  have hg₁₂ : g₁ ≤ g₂ + r := csSup_le_csSup_add hB hba₂' fun y hy ↦
    csInf_le_csInf_add hA (hbb₁' y hy) fun x hx ↦ by linarith [(abs_le.mp (hdist x hx y hy)).2]
  have hg₂₁ : g₂ ≤ g₁ + r := csSup_le_csSup_add hB hba₁' fun y hy ↦
    csInf_le_csInf_add hA (hbb₂' y hy) fun x hx ↦ by linarith [(abs_le.mp (hdist x hx y hy)).1]
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr (max_le (hf₁₂.trans (add_le_add (le_max_left f₂ g₂) le_rfl))
      (hg₁₂.trans (add_le_add (le_max_right f₂ g₂) le_rfl))),
    sub_le_iff_le_add'.mpr (max_le (hf₂₁.trans (add_le_add (le_max_left f₁ g₁) le_rfl))
      (hg₂₁.trans (add_le_add (le_max_right f₁ g₁) le_rfl)))⟩

private lemma iSup₂_edist_ne_top_of_bounded {ι₁ ι₂ : Type*}
    {k₁ k₂ : ι₁ → ι₂ → ℝ} {C₁ C₂ : ℝ} (h₁ : ∀ x y, |k₁ x y| ≤ C₁) (h₂ : ∀ x y, |k₂ x y| ≤ C₂) :
    (⨆ x, ⨆ y, edist (k₁ x y) (k₂ x y)) ≠ ⊤ :=
  ne_top_of_le_ne_top (b := ENNReal.ofReal (C₁ + C₂)) ENNReal.ofReal_ne_top
    (iSup₂_le fun x y ↦ by
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add (h₁ x y) (h₂ x y))))

private lemma edist_max_haus_map_le {ι₁ ι₂ ι₁' ι₂' : Type*}
    {A : Set ι₁} {B : Set ι₂} (hA : A.Nonempty) (hB : B.Nonempty)
    {k₁ : ι₁ → ι₂ → ℝ} {k₂ : ι₁' → ι₂' → ℝ} {f₁ : ι₁ → ι₁'} {f₂ : ι₂ → ι₂'}
    (hb₁ : ∃ C₁, ∀ x ∈ A, ∀ y ∈ B, |k₁ x y| ≤ C₁)
    (hb₂ : ∃ C₂, ∀ x ∈ A, ∀ y ∈ B, |k₂ (f₁ x) (f₂ y)| ≤ C₂)
    {e : ℝ≥0∞} (he : e ≠ ⊤)
    (hle : ∀ x ∈ A, ∀ y ∈ B, edist (k₁ x y) (k₂ (f₁ x) (f₂ y)) ≤ e) :
    edist (max (sSup ((fun x ↦ sInf ((fun y ↦ k₁ x y) '' B)) '' A))
               (sSup ((fun y ↦ sInf ((fun x ↦ k₁ x y) '' A)) '' B)))
          (max (sSup ((fun x' ↦ sInf ((fun y' ↦ k₂ x' y') '' (f₂ '' B))) '' (f₁ '' A)))
               (sSup ((fun y' ↦ sInf ((fun x' ↦ k₂ x' y') '' (f₁ '' A))) '' (f₂ '' B)))) ≤ e := by
  have hfwd : sSup ((fun x' ↦ sInf ((fun y' ↦ k₂ x' y') '' (f₂ '' B))) '' (f₁ '' A)) =
      sSup ((fun x ↦ sInf ((fun y ↦ k₂ (f₁ x) (f₂ y)) '' B)) '' A) := by
    simp only [Set.image_image]
  have hbwd : sSup ((fun y' ↦ sInf ((fun x' ↦ k₂ x' y') '' (f₁ '' A))) '' (f₂ '' B)) =
      sSup ((fun y ↦ sInf ((fun x ↦ k₂ (f₁ x) (f₂ y)) '' A)) '' B) := by
    simp only [Set.image_image]
  rw [hfwd, hbwd, edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal he]
  exact ENNReal.ofReal_le_ofReal (abs_hausKernel_sub_le hA hB hb₁ hb₂
    fun x hx y hy ↦ abs_sub_le_toReal_of_edist_le he (hle x hx y hy))

private lemma edist_max_haus_codis_le {ι₁ ι₂ ι₁' ι₂' : Type*}
    {A : Set ι₁} {B' : Set ι₂'} (hA : A.Nonempty) (hB' : B'.Nonempty)
    {k₁ : ι₁ → ι₂ → ℝ} {k₂ : ι₁' → ι₂' → ℝ} {f₁ : ι₁ → ι₁'} {f₂ : ι₂' → ι₂}
    (hb₁ : ∃ C₁, ∀ x ∈ A, ∀ y' ∈ B', |k₁ x (f₂ y')| ≤ C₁)
    (hb₂ : ∃ C₂, ∀ x ∈ A, ∀ y' ∈ B', |k₂ (f₁ x) y'| ≤ C₂)
    {e : ℝ≥0∞} (he : e ≠ ⊤)
    (hle : ∀ x ∈ A, ∀ y' ∈ B', edist (k₁ x (f₂ y')) (k₂ (f₁ x) y') ≤ e) :
    edist (max (sSup ((fun x ↦ sInf ((fun y ↦ k₁ x y) '' (f₂ '' B'))) '' A))
               (sSup ((fun y ↦ sInf ((fun x ↦ k₁ x y) '' A)) '' (f₂ '' B'))))
          (max (sSup ((fun x' ↦ sInf ((fun y' ↦ k₂ x' y') '' B')) '' (f₁ '' A)))
               (sSup ((fun y' ↦ sInf ((fun x' ↦ k₂ x' y') '' (f₁ '' A))) '' B'))) ≤ e := by
  have hfwd₁ : sSup ((fun x ↦ sInf ((fun y ↦ k₁ x y) '' (f₂ '' B'))) '' A) =
      sSup ((fun x ↦ sInf ((fun y' ↦ k₁ x (f₂ y')) '' B')) '' A) := by
    simp only [Set.image_image]
  have hbwd₁ : sSup ((fun y ↦ sInf ((fun x ↦ k₁ x y) '' A)) '' (f₂ '' B')) =
      sSup ((fun y' ↦ sInf ((fun x ↦ k₁ x (f₂ y')) '' A)) '' B') := by
    simp only [Set.image_image]
  have hfwd₂ : sSup ((fun x' ↦ sInf ((fun y' ↦ k₂ x' y') '' B')) '' (f₁ '' A)) =
      sSup ((fun x ↦ sInf ((fun y' ↦ k₂ (f₁ x) y') '' B')) '' A) := by
    simp only [Set.image_image]
  have hbwd₂ : sSup ((fun y' ↦ sInf ((fun x' ↦ k₂ x' y') '' (f₁ '' A))) '' B') =
      sSup ((fun y' ↦ sInf ((fun x ↦ k₂ (f₁ x) y') '' A)) '' B') := by
    simp only [Set.image_image]
  rw [hfwd₁, hbwd₁, hfwd₂, hbwd₂, edist_dist, Real.dist_eq, ← ENNReal.ofReal_toReal he]
  exact ENNReal.ofReal_le_ofReal (abs_hausKernel_sub_le hA hB' hb₁ hb₂
    fun x hx y' hy' ↦ abs_sub_le_toReal_of_edist_le he (hle x hx y' hy'))

section NetworkHausdorffMap

/-- The collection of nonempty subsets $A \subseteq X$ that are bounded above with respect to
`N.kernel`, i.e., $\sup_{x,y \in A} \omega(x, y) < \infty$. -/
def Network.HausSet (N : Network.{u}) : Set (Set N.node) :=
  {A | A.Nonempty ∧ BddAbove ((fun p : N.node × N.node ↦ N.kernel p.1 p.2) '' (A ×ˢ A))}

/-- Equational unfolding of `Network.HausSet`. -/
theorem Network.hausSet_def (N : Network.{u}) :
    N.HausSet =
      {A | A.Nonempty ∧ BddAbove ((fun p : N.node × N.node ↦ N.kernel p.1 p.2) '' (A ×ˢ A))} :=
  rfl

/-- Membership characterization for `Network.HausSet`. -/
@[simp, grind =]
theorem Network.mem_hausSet_iff {N : Network.{u}} {A : Set N.node} :
    A ∈ N.HausSet ↔
      A.Nonempty ∧ BddAbove ((fun p : N.node × N.node ↦ N.kernel p.1 p.2) '' (A ×ˢ A)) :=
  Iff.rfl

/-- Any nonempty subset of a bounded network belongs to `N.HausSet`. -/
theorem Network.mem_hausSet_of_isBounded {N : Network.{u}} (hN : N.IsBounded)
    {A : Set N.node} (hA : A.Nonempty) : A ∈ N.HausSet := by
  obtain ⟨C, hC⟩ := hN
  refine ⟨hA, C, ?_⟩
  rintro _ ⟨⟨x, y⟩, -, rfl⟩
  exact (le_abs_self _).trans (hC x y)

/-- Images of subsets in `N.HausSet` under bounded-distortion maps lie in `N'.HausSet`. -/
theorem Network.image_mem_hausSet {N N' : Network.{u}} {φ : N.node → N'.node} {ε : ℝ}
    (hε : ∀ x y, |N.kernel x y - N'.kernel (φ x) (φ y)| ≤ ε) {A : Set N.node}
    (hA : A ∈ N.HausSet) : φ '' A ∈ N'.HausSet := by
  obtain ⟨hAne, C, hC⟩ := hA
  refine ⟨hAne.image φ, C + ε, ?_⟩
  rintro _ ⟨⟨x', y'⟩, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
  have h1 : N.kernel x y ≤ C := hC ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have h2 : -ε ≤ N.kernel x y - N'.kernel (φ x) (φ y) := (abs_le.mp (hε x y)).1
  linarith

/-- Forward directed Hausdorff kernel $\vec{\omega}_{\mathrm{Haus}}(A, B) =
\sup_{x \in A} \inf_{y \in B} \omega(x, y)$ of a network. -/
noncomputable def networkHausFwd (N : Network.{u}) (A B : Set N.node) : ℝ :=
  sSup ((fun x ↦ sInf ((fun y ↦ N.kernel x y) '' B)) '' A)

/-- Backward directed Hausdorff kernel $\cev{\omega}_{\mathrm{Haus}}(A, B) =
\sup_{y \in B} \inf_{x \in A} \omega(x, y)$ of a network. -/
noncomputable def networkHausBwd (N : Network.{u}) (A B : Set N.node) : ℝ :=
  sSup ((fun y ↦ sInf ((fun x ↦ N.kernel x y) '' A)) '' B)

/-- Symmetrized Hausdorff kernel $\omega_{\mathrm{Haus}}(A, B) =
\max\{\vec{\omega}_{\mathrm{Haus}}(A, B), \cev{\omega}_{\mathrm{Haus}}(A, B)\}$ of a network. -/
noncomputable def networkHausKernel (N : Network.{u}) (A B : Set N.node) : ℝ :=
  max (networkHausFwd N A B) (networkHausBwd N A B)

/-- Equational unfolding of `networkHausFwd`. -/
theorem networkHausFwd_def (N : Network.{u}) (A B : Set N.node) :
    networkHausFwd N A B = sSup ((fun x ↦ sInf ((fun y ↦ N.kernel x y) '' B)) '' A) := rfl

/-- Equational unfolding of `networkHausBwd`. -/
theorem networkHausBwd_def (N : Network.{u}) (A B : Set N.node) :
    networkHausBwd N A B = sSup ((fun y ↦ sInf ((fun x ↦ N.kernel x y) '' A)) '' B) := rfl

/-- Equational unfolding of `networkHausKernel`. -/
theorem networkHausKernel_def (N : Network.{u}) (A B : Set N.node) :
    networkHausKernel N A B = max (networkHausFwd N A B) (networkHausBwd N A B) := rfl

/-- The network Hausdorff map $\mathrm{Haus}(N) = (\mathrm{Haus}(X), \omega_{\mathrm{Haus}})$. -/
noncomputable def networkHausdorffMap (N : Network.{u}) : Network.{u} where
  node := ↥N.HausSet
  kernel A B := networkHausKernel N A.1 B.1

@[simp]
theorem networkHausdorffMap_node (N : Network.{u}) :
    (networkHausdorffMap N).node = ↥N.HausSet := rfl

@[simp]
theorem networkHausdorffMap_kernel (N : Network.{u}) (A B : ↥N.HausSet) :
    (networkHausdorffMap N).kernel A B = networkHausKernel N A.1 B.1 := rfl

/-- On an unbounded network, two nonempty subsets in `N.HausSet` can have unbounded
$\{ \inf_{y \in B} \omega(x, y) \mid x \in A \}$, so $\omega_{\mathrm{Haus}}(A, B) = +\infty$. -/
theorem unbounded_networkHaus_not_bddAbove :
    ∃ (N : Network.{0}) (A B : N.HausSet),
      ¬ BddAbove ((fun x ↦ sInf ((fun y ↦ N.kernel x y) '' B.1)) '' A.1) := by
  let N : Network.{0} :=
    { node := ℕ ⊕ Unit
      kernel
      | Sum.inl n, Sum.inr () => (n : ℝ)
      | _, _ => 0 }
  let Aset : Set N.node := Set.range Sum.inl
  let Bset : Set N.node := {Sum.inr ()}
  have hA : Aset ∈ N.HausSet :=
    ⟨⟨Sum.inl 0, 0, rfl⟩, 0, by rintro _ ⟨⟨_, _⟩, ⟨⟨n, rfl⟩, ⟨m, rfl⟩⟩, rfl⟩; simp [N]⟩
  have hB : Bset ∈ N.HausSet := ⟨Set.singleton_nonempty _, 0, by
    rintro _ ⟨⟨_, _⟩, ⟨hx, hy⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hx hy; subst hx; subst hy; simp [N]⟩
  refine ⟨N, ⟨Aset, hA⟩, ⟨Bset, hB⟩, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hmem : (k : ℝ) ∈ (fun x ↦ sInf ((fun y ↦ N.kernel x y) '' Bset)) '' Aset := by
    refine ⟨Sum.inl k, ⟨k, rfl⟩, ?_⟩
    change sInf ((fun y ↦ N.kernel (Sum.inl k) y) '' Bset) = (k : ℝ)
    have himg : ((fun y ↦ N.kernel (Sum.inl k) y) '' Bset) = {(k : ℝ)} := by simp [Bset, N]
    rw [himg, csInf_singleton]
  linarith [hM hmem]

private lemma edist_networkHausKernel_map_le {N N' : Network.{u}}
    (hN : N.IsBounded) (hN' : N'.IsBounded) (φ : N.node → N'.node) (A B : ↥N.HausSet) :
    edist (networkHausKernel N A.1 B.1) (networkHausKernel N' (φ '' A.1) (φ '' B.1)) ≤
      networkMapEDis N N' φ := by
  obtain ⟨C₁, hC₁⟩ := hN; obtain ⟨C₂, hC₂⟩ := hN'
  exact edist_max_haus_map_le A.2.1 B.2.1 ⟨C₁, fun x _ y _ ↦ hC₁ x y⟩
    ⟨C₂, fun x _ y _ ↦ hC₂ (φ x) (φ y)⟩
    (iSup₂_edist_ne_top_of_bounded hC₁ fun x y ↦ hC₂ (φ x) (φ y))
    fun x _ y _ ↦ le_iSup₂ (f := fun a b ↦ edist (N.kernel a b) (N'.kernel (φ a) (φ b))) x y

private lemma edist_networkHausKernel_codis_le {N N' : Network.{u}}
    (hN : N.IsBounded) (hN' : N'.IsBounded) (φ : N.node → N'.node) (ψ : N'.node → N.node)
    (A : ↥N.HausSet) (B' : ↥N'.HausSet) :
    edist (networkHausKernel N A.1 (ψ '' B'.1)) (networkHausKernel N' (φ '' A.1) B'.1) ≤
      networkMapECodis N N' φ ψ := by
  obtain ⟨C₁, hC₁⟩ := hN; obtain ⟨C₂, hC₂⟩ := hN'
  exact edist_max_haus_codis_le A.2.1 B'.2.1 ⟨C₁, fun x _ y' _ ↦ hC₁ x (ψ y')⟩
    ⟨C₂, fun x _ y' _ ↦ hC₂ (φ x) y'⟩
    (iSup₂_edist_ne_top_of_bounded (fun x y' ↦ hC₁ x (ψ y')) fun x y' ↦ hC₂ (φ x) y')
    fun x _ y' _ ↦ le_iSup₂ (f := fun a b ↦ edist (N.kernel a (ψ b)) (N'.kernel (φ a) b)) x y'

/-- The network Hausdorff map is $1$-Lipschitz with respect to `networkEDist` on bounded
networks: $d_{\mathcal{N}}(\mathrm{Haus}(N), \mathrm{Haus}(N')) \le d_{\mathcal{N}}(N, N')$. -/
theorem networkEDist_networkHausdorffMap_le {N N' : Network.{u}}
    (hN : N.IsBounded) (hN' : N'.IsBounded) :
    networkEDist (networkHausdorffMap N) (networkHausdorffMap N') ≤ networkEDist N N' := by
  rw [← networkMapEDist_eq_networkEDist, ← networkMapEDist_eq_networkEDist,
    networkMapEDist_def, networkMapEDist_def]
  gcongr
  refine le_iInf₂ fun φ ψ ↦ ?_
  let φH : (networkHausdorffMap N).node → (networkHausdorffMap N').node :=
    fun A ↦ ⟨φ '' A.1, Network.mem_hausSet_of_isBounded hN' (A.2.1.image φ)⟩
  let ψH : (networkHausdorffMap N').node → (networkHausdorffMap N).node :=
    fun B' ↦ ⟨ψ '' B'.1, Network.mem_hausSet_of_isBounded hN (B'.2.1.image ψ)⟩
  refine iInf₂_le_of_le φH ψH (max_le (max_le (iSup₂_le fun A B ↦ ?_) (iSup₂_le fun A' B' ↦ ?_))
    (max_le (iSup₂_le fun A B' ↦ ?_) (iSup₂_le fun A' B ↦ ?_)))
  · exact (edist_networkHausKernel_map_le hN hN' φ A B).trans (le_max_of_le_left (le_max_left _ _))
  · exact (edist_networkHausKernel_map_le hN' hN ψ A' B').trans
      (le_max_of_le_left (le_max_right _ _))
  · exact (edist_networkHausKernel_codis_le hN hN' φ ψ A B').trans
      (le_max_of_le_right (le_max_left _ _))
  · exact (edist_networkHausKernel_codis_le hN' hN ψ φ A' B).trans
      (le_max_of_le_right (le_max_right _ _))

/-- Real-valued $1$-Lipschitz bound for the network Hausdorff map when `networkEDist N N' ≠ ⊤`. -/
theorem networkDist_networkHausdorffMap_le_of_ne_top {N N' : Network.{u}}
    (hN : N.IsBounded) (hN' : N'.IsBounded) (hfin : networkEDist N N' ≠ ⊤) :
    networkDist (networkHausdorffMap N) (networkHausdorffMap N') ≤ networkDist N N' :=
  ENNReal.toReal_mono hfin (networkEDist_networkHausdorffMap_le hN hN')

/-- Real-valued $1$-Lipschitz bound for the network Hausdorff map on bounded nonempty networks. -/
theorem networkDist_networkHausdorffMap_le {N N' : Network.{u}}
    (hN : N.IsBounded) (hN' : N'.IsBounded) [Nonempty N.node] [Nonempty N'.node] :
    networkDist (networkHausdorffMap N) (networkHausdorffMap N') ≤ networkDist N N' :=
  networkDist_networkHausdorffMap_le_of_ne_top hN hN'
    (networkEDist_ne_top_of_isBounded hN hN' (iff_of_true inferInstance inferInstance))

end NetworkHausdorffMap

section MetricHausdorffMap

/-- Canonical network `(X, dist)` associated with a pseudometric space `X`. -/
def Network.ofMetricSpace (X : Type u) [PseudoMetricSpace X] : Network.{u} where
  node := X
  kernel := dist

@[simp]
theorem Network.ofMetricSpace_node (X : Type u) [PseudoMetricSpace X] :
    (Network.ofMetricSpace X).node = X := rfl

@[simp]
theorem Network.ofMetricSpace_kernel (X : Type u) [PseudoMetricSpace X] (x y : X) :
    (Network.ofMetricSpace X).kernel x y = dist x y := rfl

/-- `Network.ofMetricSpace X` is bounded as a network iff `X` is a bounded metric space. -/
theorem Network.isBounded_ofMetricSpace_iff (X : Type u) [PseudoMetricSpace X] :
    (Network.ofMetricSpace X).IsBounded ↔ Bornology.IsBounded (Set.univ : Set X) := by
  rw [Network.isBounded_def, Metric.isBounded_iff]
  simp [abs_of_nonneg (dist_nonneg : 0 ≤ dist _ _)]

/-- Any `BoundedSpace` yields a bounded network via `Network.ofMetricSpace`. -/
theorem Network.IsBounded.of_boundedSpace (X : Type u) [PseudoMetricSpace X] [BoundedSpace X] :
    (Network.ofMetricSpace X).IsBounded :=
  (Network.isBounded_ofMetricSpace_iff X).mpr BoundedSpace.bounded_univ

/-- For a pseudometric space `X`, `A ∈ (Network.ofMetricSpace X).HausSet` iff `A` is nonempty
and bounded in `X`. -/
theorem Network.mem_hausSet_ofMetricSpace_iff {X : Type u} [PseudoMetricSpace X] {A : Set X} :
    A ∈ (Network.ofMetricSpace X).HausSet ↔ A.Nonempty ∧ Bornology.IsBounded A := by
  have heq : (A ∈ (Network.ofMetricSpace X).HausSet) =
      (A.Nonempty ∧ BddAbove ((fun p : X × X ↦ dist p.1 p.2) '' (A ×ˢ A))) := rfl
  rw [heq, Metric.isBounded_iff]
  constructor
  · rintro ⟨hAne, C, hC⟩; exact ⟨hAne, C, fun x hx y hy ↦ hC ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩
  · rintro ⟨hAne, C, hC⟩
    exact ⟨hAne, C, by rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact hC hx hy⟩

private lemma networkHausFwd_ofMetricSpace_eq_toReal {X : Type u} [PseudoMetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hbA : Bornology.IsBounded A) (hbB : Bornology.IsBounded B) :
    networkHausFwd (Network.ofMetricSpace X) A B =
      (⨆ x ∈ A, Metric.infEDist x B).toReal := by
  have hinf : ∀ x : X, sInf ((fun y ↦ dist x y) '' B) = Metric.infDist x B := fun x ↦
    (Metric.isGLB_infDist hB).csInf_eq (hB.image _)
  have hfwd_eq : networkHausFwd (Network.ofMetricSpace X) A B =
      sSup ((fun x ↦ Metric.infDist x B) '' A) := by
    change sSup ((fun x ↦ sInf ((fun y ↦ dist x y) '' B)) '' A) = _
    simp_rw [hinf]
  have hFne : (⨆ x ∈ A, Metric.infEDist x B) ≠ ⊤ := by
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
    rw [Metric.hausdorffEDist_def] at hfin
    exact ne_top_of_le_ne_top hfin le_sup_left
  have hba : BddAbove ((fun x ↦ Metric.infDist x B) '' A) := by
    obtain ⟨b₀, hb₀⟩ := hB; obtain ⟨R, hR⟩ := hbA.subset_closedBall b₀
    refine ⟨R, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hb₀).trans (Metric.mem_closedBall.mp (hR hx))
  rw [hfwd_eq]
  refine le_antisymm ?_ ?_
  · refine csSup_le (hA.image _) ?_; rintro _ ⟨x, hx, rfl⟩
    exact ENNReal.toReal_mono hFne (le_iSup₂ (f := fun x (_ : x ∈ A) ↦ Metric.infEDist x B) x hx)
  · have hnonneg : 0 ≤ sSup ((fun x ↦ Metric.infDist x B) '' A) := by
      obtain ⟨x₀, hx₀⟩ := hA; exact Metric.infDist_nonneg.trans (le_csSup hba ⟨x₀, hx₀, rfl⟩)
    rw [← ENNReal.le_ofReal_iff_toReal_le hFne hnonneg]
    refine iSup₂_le fun x hx ↦ ?_
    rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hB)]
    exact ENNReal.ofReal_le_ofReal (le_csSup hba ⟨x, hx, rfl⟩)

/-- On nonempty bounded subsets of a pseudometric space, `networkHausKernel` coincides with
`Metric.hausdorffDist`. -/
theorem networkHausKernel_ofMetricSpace_eq_hausdorffDist {X : Type u} [PseudoMetricSpace X]
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hbA : Bornology.IsBounded A) (hbB : Bornology.IsBounded B) :
    networkHausKernel (Network.ofMetricSpace X) A B = Metric.hausdorffDist A B := by
  have hfwd := networkHausFwd_ofMetricSpace_eq_toReal hA hB hbA hbB
  have hbwd : networkHausBwd (Network.ofMetricSpace X) A B =
      (⨆ y ∈ B, Metric.infEDist y A).toReal := by
    have hcomm : networkHausBwd (Network.ofMetricSpace X) A B =
        networkHausFwd (Network.ofMetricSpace X) B A := by
      change sSup ((fun y ↦ sInf ((fun x ↦ dist x y) '' A)) '' B) =
        sSup ((fun y ↦ sInf ((fun x ↦ dist y x) '' A)) '' B)
      simp_rw [dist_comm]
    rw [hcomm, networkHausFwd_ofMetricSpace_eq_toReal hB hA hbB hbA]
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  rw [Metric.hausdorffEDist_def] at hfin
  change max (networkHausFwd (Network.ofMetricSpace X) A B)
    (networkHausBwd (Network.ofMetricSpace X) A B) = Metric.hausdorffDist A B
  rw [hfwd, hbwd, Metric.hausdorffDist, Metric.hausdorffEDist_def,
    ← ENNReal.toReal_max (ne_top_of_le_ne_top hfin le_sup_left)
      (ne_top_of_le_ne_top hfin le_sup_right)]

/-- For `A, B ∈ (Network.ofMetricSpace X).HausSet`, the network Hausdorff kernel equals
`Metric.hausdorffDist A.1 B.1`. -/
@[simp]
theorem networkHausdorffMap_ofMetricSpace_kernel {X : Type u} [PseudoMetricSpace X]
    {A B : Set X} (hA : A ∈ (Network.ofMetricSpace X).HausSet)
    (hB : B ∈ (Network.ofMetricSpace X).HausSet) :
    (networkHausdorffMap (Network.ofMetricSpace X)).kernel ⟨A, hA⟩ ⟨B, hB⟩ =
      Metric.hausdorffDist A B := by
  have hA' := (Network.mem_hausSet_ofMetricSpace_iff (X := X)).mp hA
  have hB' := (Network.mem_hausSet_ofMetricSpace_iff (X := X)).mp hB
  exact networkHausKernel_ofMetricSpace_eq_hausdorffDist hA'.1 hB'.1 hA'.2 hB'.2

/-- `networkEDist` restricted to `Network.ofMetricSpace` coincides with
`Metric.correspondenceEGHDist`. -/
theorem networkEDist_ofMetricSpace_eq_correspondenceEGHDist (X Y : Type u)
    [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    networkEDist (Network.ofMetricSpace X) (Network.ofMetricSpace Y) =
      Metric.correspondenceEGHDist X Y := rfl

/-- On nonempty compact metric spaces, `networkDist` between `Network.ofMetricSpace X` and
`Network.ofMetricSpace Y` equals `GromovHausdorff.ghDist X Y`. -/
theorem networkDist_ofMetricSpace_eq_ghDist (X Y : Type u)
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    networkDist (Network.ofMetricSpace X) (Network.ofMetricSpace Y) =
      GromovHausdorff.ghDist X Y := by
  rw [networkDist_def, networkEDist_ofMetricSpace_eq_correspondenceEGHDist,
    ← GromovHausdorff.ghDist_eq_toReal_correspondenceEGHDist]

/-- On any metric space `X`, `Network.ofMetricSpace (Metric.ClosedBoundeds X)` is at
`networkEDist` zero from `networkHausdorffMap (Network.ofMetricSpace X)`. -/
theorem networkEDist_ofMetricSpace_closedBoundeds_eq_networkHausdorffMap
    (X : Type u) [MetricSpace X] :
    networkEDist (Network.ofMetricSpace (Metric.ClosedBoundeds X))
      (networkHausdorffMap (Network.ofMetricSpace X)) = 0 := by
  rw [← networkMapEDist_eq_networkEDist, networkMapEDist_def, ← nonpos_iff_eq_zero]
  let φ₀ : Metric.ClosedBoundeds X → ↥(Network.ofMetricSpace X).HausSet := fun A ↦
    ⟨(A : Set X), Network.mem_hausSet_ofMetricSpace_iff.mpr ⟨A.nonempty, A.isBounded⟩⟩
  let ψ₀ : ↥(Network.ofMetricSpace X).HausSet → Metric.ClosedBoundeds X := fun B ↦
    ⟨closure (B.1 : Set X),
      ((Network.mem_hausSet_ofMetricSpace_iff (X := X)).mp B.2).1.closure,
      isClosed_closure,
      ((Network.mem_hausSet_ofMetricSpace_iff (X := X)).mp B.2).2.closure⟩
  let φ : (Network.ofMetricSpace (Metric.ClosedBoundeds X)).node →
      (networkHausdorffMap (Network.ofMetricSpace X)).node := φ₀
  let ψ : (networkHausdorffMap (Network.ofMetricSpace X)).node →
      (Network.ofMetricSpace (Metric.ClosedBoundeds X)).node := ψ₀
  have h1 : networkMapEDis (Network.ofMetricSpace (Metric.ClosedBoundeds X))
      (networkHausdorffMap (Network.ofMetricSpace X)) φ = 0 := by
    rw [← nonpos_iff_eq_zero, networkMapEDis_def]
    refine iSup₂_le fun (A : Metric.ClosedBoundeds X) (B : Metric.ClosedBoundeds X) ↦ ?_
    dsimp only [Network.ofMetricSpace_kernel, φ, φ₀]
    rw [Metric.ClosedBoundeds.dist_eq, networkHausdorffMap_ofMetricSpace_kernel]
    simp
  have h2 : networkMapEDis (networkHausdorffMap (Network.ofMetricSpace X))
      (Network.ofMetricSpace (Metric.ClosedBoundeds X)) ψ = 0 := by
    rw [← nonpos_iff_eq_zero, networkMapEDis_def]
    refine iSup₂_le ?_
    rintro ⟨(A : Set X), hA⟩ ⟨(B : Set X), hB⟩
    dsimp only [Network.ofMetricSpace_kernel, ψ]
    rw [Metric.ClosedBoundeds.dist_eq, networkHausdorffMap_ofMetricSpace_kernel]
    change edist (Metric.hausdorffDist A B) (Metric.hausdorffDist (closure A) (closure B)) ≤ 0
    simp
  have h3 : networkMapECodis (Network.ofMetricSpace (Metric.ClosedBoundeds X))
      (networkHausdorffMap (Network.ofMetricSpace X)) φ ψ = 0 := by
    rw [← nonpos_iff_eq_zero, networkMapECodis_def]
    refine iSup₂_le ?_
    rintro (A : Metric.ClosedBoundeds X) ⟨(B : Set X), hB⟩
    dsimp only [Network.ofMetricSpace_kernel, φ, φ₀, ψ]
    rw [Metric.ClosedBoundeds.dist_eq, networkHausdorffMap_ofMetricSpace_kernel]
    change edist (Metric.hausdorffDist (A : Set X) (closure B))
        (Metric.hausdorffDist (A : Set X) B) ≤ 0
    simp
  have h4 : networkMapECodis (networkHausdorffMap (Network.ofMetricSpace X))
      (Network.ofMetricSpace (Metric.ClosedBoundeds X)) ψ φ = 0 := by
    rw [← nonpos_iff_eq_zero, networkMapECodis_def]
    refine iSup₂_le ?_
    rintro ⟨(A : Set X), hA⟩ (B : Metric.ClosedBoundeds X)
    dsimp only [Network.ofMetricSpace_kernel, φ, φ₀, ψ]
    rw [Metric.ClosedBoundeds.dist_eq, networkHausdorffMap_ofMetricSpace_kernel]
    change edist (Metric.hausdorffDist A (B : Set X))
        (Metric.hausdorffDist (closure A) (B : Set X)) ≤ 0
    simp
  have hle0 : (⨅ φ', ⨅ ψ', max
      (max (networkMapEDis (Network.ofMetricSpace (Metric.ClosedBoundeds X))
          (networkHausdorffMap (Network.ofMetricSpace X)) φ')
        (networkMapEDis (networkHausdorffMap (Network.ofMetricSpace X))
          (Network.ofMetricSpace (Metric.ClosedBoundeds X)) ψ'))
      (max (networkMapECodis (Network.ofMetricSpace (Metric.ClosedBoundeds X))
          (networkHausdorffMap (Network.ofMetricSpace X)) φ' ψ')
        (networkMapECodis (networkHausdorffMap (Network.ofMetricSpace X))
          (Network.ofMetricSpace (Metric.ClosedBoundeds X)) ψ' φ'))) ≤ 0 :=
    iInf₂_le_of_le φ ψ (by simp [h1, h2, h3, h4])
  exact (ENNReal.div_le_div_right hle0 2).trans (by simp)

private lemma isBounded_image_of_mapEDis_ne_top {X Y : Type u}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (φ : X → Y)
    (hφ : networkMapEDis (Network.ofMetricSpace X) (Network.ofMetricSpace Y) φ ≠ ⊤)
    {A : Set X} (hbA : Bornology.IsBounded A) : Bornology.IsBounded (φ '' A) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbA
  refine Metric.isBounded_iff.mpr ⟨C + (networkMapEDis (Network.ofMetricSpace X)
    (Network.ofMetricSpace Y) φ).toReal, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hle : edist (dist x y) (dist (φ x) (φ y)) ≤
      networkMapEDis (Network.ofMetricSpace X) (Network.ofMetricSpace Y) φ :=
    le_iSup₂ (f := fun a b ↦ edist (dist a b) (dist (φ a) (φ b))) x y
  linarith [hC hx hy, (abs_le.mp (abs_sub_le_toReal_of_edist_le hφ hle)).1]

private lemma exists_bound_dist_on_prod {X : Type u} [PseudoMetricSpace X] {A B : Set X}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hbA : Bornology.IsBounded A) (hbB : Bornology.IsBounded B) :
    ∃ C : ℝ, ∀ x ∈ A, ∀ y ∈ B, |dist x y| ≤ C := by
  obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨CA, hCA⟩ := Metric.isBounded_iff.mp hbA
  obtain ⟨CB, hCB⟩ := Metric.isBounded_iff.mp hbB
  refine ⟨max CA 0 + dist a₀ b₀ + max CB 0, fun x hx y hy ↦ ?_⟩
  rw [abs_of_nonneg dist_nonneg]
  linarith [dist_triangle4 x a₀ b₀ y, (hCA hx ha₀).trans (le_max_left CA 0),
    (hCB hb₀ hy).trans (le_max_left CB 0)]

private lemma edist_hausdorffDist_map_le {X Y : Type u} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (φ : X → Y) {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hbA : Bornology.IsBounded A) (hbB : Bornology.IsBounded B)
    (hφ : networkMapEDis (Network.ofMetricSpace X) (Network.ofMetricSpace Y) φ ≠ ⊤) :
    edist (Metric.hausdorffDist A B) (Metric.hausdorffDist (φ '' A) (φ '' B)) ≤
      networkMapEDis (Network.ofMetricSpace X) (Network.ofMetricSpace Y) φ := by
  have hbφA := isBounded_image_of_mapEDis_ne_top φ hφ hbA
  have hbφB := isBounded_image_of_mapEDis_ne_top φ hφ hbB
  have hbd₁ := exists_bound_dist_on_prod hA hB hbA hbB
  obtain ⟨C₂, hC₂⟩ := exists_bound_dist_on_prod (hA.image φ) (hB.image φ) hbφA hbφB
  rw [← networkHausKernel_ofMetricSpace_eq_hausdorffDist hA hB hbA hbB,
    ← networkHausKernel_ofMetricSpace_eq_hausdorffDist (hA.image φ) (hB.image φ) hbφA hbφB]
  exact edist_max_haus_map_le hA hB hbd₁
    ⟨C₂, fun x hx y hy ↦ hC₂ (φ x) ⟨x, hx, rfl⟩ (φ y) ⟨y, hy, rfl⟩⟩ hφ
    fun x _ y _ ↦ le_iSup₂ (f := fun a b ↦ edist (dist a b) (dist (φ a) (φ b))) x y

private lemma edist_hausdorffDist_codis_le {X Y : Type u} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (φ : X → Y) (ψ : Y → X) {A : Set X} {B' : Set Y}
    (hA : A.Nonempty) (hB' : B'.Nonempty) (hbA : Bornology.IsBounded A)
    (hbB' : Bornology.IsBounded B')
    (hcodis : networkMapECodis (Network.ofMetricSpace X) (Network.ofMetricSpace Y) φ ψ ≠ ⊤)
    (hφ : networkMapEDis (Network.ofMetricSpace X) (Network.ofMetricSpace Y) φ ≠ ⊤) :
    edist (Metric.hausdorffDist A (ψ '' B')) (Metric.hausdorffDist (φ '' A) B') ≤
      max (networkMapECodis (Network.ofMetricSpace X) (Network.ofMetricSpace Y) φ ψ)
        (networkMapEDis (Network.ofMetricSpace X) (Network.ofMetricSpace Y) φ) := by
  set r₁ := (networkMapECodis (Network.ofMetricSpace X) (Network.ofMetricSpace Y) φ ψ).toReal
  have hle : ∀ x y', edist (dist x (ψ y')) (dist (φ x) y') ≤
      networkMapECodis (Network.ofMetricSpace X) (Network.ofMetricSpace Y) φ ψ :=
    fun x y' ↦ le_iSup₂ (f := fun a b ↦ edist (dist a (ψ b)) (dist (φ a) b)) x y'
  have hdist : ∀ x : X, ∀ y' : Y, |dist x (ψ y') - dist (φ x) y'| ≤ r₁ :=
    fun x y' ↦ abs_sub_le_toReal_of_edist_le hcodis (hle x y')
  have hbφA := isBounded_image_of_mapEDis_ne_top φ hφ hbA
  have hbψB' : Bornology.IsBounded (ψ '' B') := by
    obtain ⟨a₀, _⟩ := hA; obtain ⟨b₀', hb₀'⟩ := hB'
    obtain ⟨CB', hCB'⟩ := Metric.isBounded_iff.mp hbB'
    refine Metric.isBounded_iff.mpr ⟨2 * (CB' + dist (φ a₀) b₀' + r₁), ?_⟩
    rintro _ ⟨y₁', hy₁', rfl⟩ _ ⟨y₂', hy₂', rfl⟩
    have h1 := (abs_le.mp (hdist a₀ y₁')).2; have h2 := (abs_le.mp (hdist a₀ y₂')).2
    have h3 : dist (φ a₀) y₁' ≤ dist (φ a₀) b₀' + dist b₀' y₁' := dist_triangle _ _ _
    have h4 : dist (φ a₀) y₂' ≤ dist (φ a₀) b₀' + dist b₀' y₂' := dist_triangle _ _ _
    have h7 : dist (ψ y₁') (ψ y₂') ≤ dist a₀ (ψ y₁') + dist a₀ (ψ y₂') := by
      rw [dist_comm a₀ (ψ y₁')]; exact dist_triangle _ _ _
    linarith [hCB' hb₀' hy₁', hCB' hb₀' hy₂']
  obtain ⟨C₂, hC₂⟩ := exists_bound_dist_on_prod (hA.image φ) hB' hbφA hbB'
  have hbd₂ : ∃ C₂' : ℝ, ∀ x ∈ A, ∀ y' ∈ B', |dist (φ x) y'| ≤ C₂' :=
    ⟨C₂, fun x hx y' hy' ↦ hC₂ (φ x) ⟨x, hx, rfl⟩ y' hy'⟩
  have hbd₁ : ∃ C₁ : ℝ, ∀ x ∈ A, ∀ y' ∈ B', |dist x (ψ y')| ≤ C₁ :=
    ⟨C₂ + r₁, fun x hx y' hy' ↦ by
      rw [abs_of_nonneg dist_nonneg]
      have h1 := (abs_of_nonneg (dist_nonneg (x := φ x) (y := y'))) ▸ hC₂ (φ x) ⟨x, hx, rfl⟩ y' hy'
      linarith [(abs_le.mp (hdist x y')).2]⟩
  rw [← networkHausKernel_ofMetricSpace_eq_hausdorffDist hA (hB'.image ψ) hbA hbψB',
    ← networkHausKernel_ofMetricSpace_eq_hausdorffDist (hA.image φ) hB' hbφA hbB']
  exact (edist_max_haus_codis_le hA hB' hbd₁ hbd₂ hcodis
    fun x _ y' _ ↦ hle x y').trans (le_max_left _ _)

/-- Stability of the Hausdorff hyperspace map `Metric.ClosedBoundeds` on arbitrary metric spaces:
$d_{\mathcal{N}}(\mathrm{Haus}(X), \mathrm{Haus}(X')) \le d_{\mathcal{N}}(X, X')$. -/
theorem networkEDist_ofMetricSpace_closedBoundeds_le (X X' : Type u)
    [MetricSpace X] [MetricSpace X'] :
    networkEDist (Network.ofMetricSpace (Metric.ClosedBoundeds X))
      (Network.ofMetricSpace (Metric.ClosedBoundeds X')) ≤
      networkEDist (Network.ofMetricSpace X) (Network.ofMetricSpace X') := by
  rw [← networkMapEDist_eq_networkEDist, ← networkMapEDist_eq_networkEDist,
    networkMapEDist_def, networkMapEDist_def]
  gcongr
  refine le_iInf₂ fun (φ : X → X') (ψ : X' → X) ↦ ?_
  by_cases hM :
      max (max (networkMapEDis (Network.ofMetricSpace X) (Network.ofMetricSpace X') φ)
            (networkMapEDis (Network.ofMetricSpace X') (Network.ofMetricSpace X) ψ))
          (max (networkMapECodis (Network.ofMetricSpace X) (Network.ofMetricSpace X') φ ψ)
            (networkMapECodis (Network.ofMetricSpace X') (Network.ofMetricSpace X) ψ φ)) = ⊤
  · rw [hM]; exact le_top
  · have hφ : networkMapEDis (Network.ofMetricSpace X) (Network.ofMetricSpace X') φ ≠ ⊤ :=
      ne_top_of_le_ne_top hM (le_max_of_le_left (le_max_left _ _))
    have hψ : networkMapEDis (Network.ofMetricSpace X') (Network.ofMetricSpace X) ψ ≠ ⊤ :=
      ne_top_of_le_ne_top hM (le_max_of_le_left (le_max_right _ _))
    have hc₁ : networkMapECodis (Network.ofMetricSpace X) (Network.ofMetricSpace X') φ ψ ≠ ⊤ :=
      ne_top_of_le_ne_top hM (le_max_of_le_right (le_max_left _ _))
    have hc₂ : networkMapECodis (Network.ofMetricSpace X') (Network.ofMetricSpace X) ψ φ ≠ ⊤ :=
      ne_top_of_le_ne_top hM (le_max_of_le_right (le_max_right _ _))
    let φH : Metric.ClosedBoundeds X → Metric.ClosedBoundeds X' := fun A ↦
      ⟨closure (φ '' (A : Set X)), (A.nonempty.image φ).closure, isClosed_closure,
        (isBounded_image_of_mapEDis_ne_top φ hφ A.isBounded).closure⟩
    let ψH : Metric.ClosedBoundeds X' → Metric.ClosedBoundeds X := fun B' ↦
      ⟨closure (ψ '' (B' : Set X')), (B'.nonempty.image ψ).closure, isClosed_closure,
        (isBounded_image_of_mapEDis_ne_top ψ hψ B'.isBounded).closure⟩
    let φH' : (Network.ofMetricSpace (Metric.ClosedBoundeds X)).node →
        (Network.ofMetricSpace (Metric.ClosedBoundeds X')).node := φH
    let ψH' : (Network.ofMetricSpace (Metric.ClosedBoundeds X')).node →
        (Network.ofMetricSpace (Metric.ClosedBoundeds X)).node := ψH
    refine iInf₂_le_of_le φH' ψH'
      (max_le (max_le (iSup₂_le fun (A B : Metric.ClosedBoundeds X) ↦ ?_)
          (iSup₂_le fun (A' B' : Metric.ClosedBoundeds X') ↦ ?_))
        (max_le (iSup₂_le fun (A : Metric.ClosedBoundeds X) (B' : Metric.ClosedBoundeds X') ↦ ?_)
          (iSup₂_le fun (A' : Metric.ClosedBoundeds X') (B : Metric.ClosedBoundeds X) ↦ ?_)))
    · dsimp only [Network.ofMetricSpace_kernel, φH']
      rw [Metric.ClosedBoundeds.dist_eq, Metric.ClosedBoundeds.dist_eq]
      change edist (Metric.hausdorffDist (A : Set X) (B : Set X))
          (Metric.hausdorffDist (closure (φ '' (A : Set X))) (closure (φ '' (B : Set X)))) ≤ _
      rw [Metric.hausdorffDist_closure]
      exact (edist_hausdorffDist_map_le φ A.nonempty B.nonempty A.isBounded B.isBounded hφ).trans
        (le_max_of_le_left (le_max_left _ _))
    · dsimp only [Network.ofMetricSpace_kernel, ψH']
      rw [Metric.ClosedBoundeds.dist_eq, Metric.ClosedBoundeds.dist_eq]
      change edist (Metric.hausdorffDist (A' : Set X') (B' : Set X'))
          (Metric.hausdorffDist (closure (ψ '' (A' : Set X'))) (closure (ψ '' (B' : Set X')))) ≤ _
      rw [Metric.hausdorffDist_closure]
      exact (edist_hausdorffDist_map_le ψ A'.nonempty B'.nonempty A'.isBounded B'.isBounded
        hψ).trans (le_max_of_le_left (le_max_right _ _))
    · dsimp only [Network.ofMetricSpace_kernel, φH', ψH']
      rw [Metric.ClosedBoundeds.dist_eq, Metric.ClosedBoundeds.dist_eq]
      change edist (Metric.hausdorffDist (A : Set X) (closure (ψ '' (B' : Set X'))))
          (Metric.hausdorffDist (closure (φ '' (A : Set X))) (B' : Set X')) ≤ _
      rw [Metric.hausdorffDist_closure₂, Metric.hausdorffDist_closure₁]
      exact (edist_hausdorffDist_codis_le φ ψ A.nonempty B'.nonempty A.isBounded B'.isBounded
        hc₁ hφ).trans (max_le (le_max_of_le_right (le_max_left _ _))
          (le_max_of_le_left (le_max_left _ _)))
    · dsimp only [Network.ofMetricSpace_kernel, φH', ψH']
      rw [Metric.ClosedBoundeds.dist_eq, Metric.ClosedBoundeds.dist_eq]
      change edist (Metric.hausdorffDist (A' : Set X') (closure (φ '' (B : Set X))))
          (Metric.hausdorffDist (closure (ψ '' (A' : Set X'))) (B : Set X)) ≤ _
      rw [Metric.hausdorffDist_closure₂, Metric.hausdorffDist_closure₁]
      exact (edist_hausdorffDist_codis_le ψ φ A'.nonempty B.nonempty A'.isBounded B.isBounded
        hc₂ hψ).trans (max_le (le_max_of_le_right (le_max_right _ _))
          (le_max_of_le_left (le_max_right _ _)))

/-- Extended Gromov–Hausdorff stability of the closed-bounded Hausdorff hyperspace
`Metric.ClosedBoundeds` on arbitrary metric spaces:
`correspondenceEGHDist (ClosedBoundeds X) (ClosedBoundeds X') ≤ correspondenceEGHDist X X'`. -/
theorem correspondenceEGHDist_closedBoundeds_le (X X' : Type u)
    [MetricSpace X] [MetricSpace X'] :
    Metric.correspondenceEGHDist (Metric.ClosedBoundeds X) (Metric.ClosedBoundeds X') ≤
      Metric.correspondenceEGHDist X X' := by
  rw [← networkEDist_ofMetricSpace_eq_correspondenceEGHDist,
    ← networkEDist_ofMetricSpace_eq_correspondenceEGHDist]
  exact networkEDist_ofMetricSpace_closedBoundeds_le X X'

/-- Real-valued stability of the Hausdorff hyperspace map `Metric.ClosedBoundeds` on metric spaces
when `networkEDist ≠ ⊤`. -/
theorem networkDist_ofMetricSpace_closedBoundeds_le_of_ne_top (X X' : Type u)
    [MetricSpace X] [MetricSpace X']
    (hfin : networkEDist (Network.ofMetricSpace X) (Network.ofMetricSpace X') ≠ ⊤) :
    networkDist (Network.ofMetricSpace (Metric.ClosedBoundeds X))
      (Network.ofMetricSpace (Metric.ClosedBoundeds X')) ≤
      networkDist (Network.ofMetricSpace X) (Network.ofMetricSpace X') :=
  ENNReal.toReal_mono hfin (networkEDist_ofMetricSpace_closedBoundeds_le X X')

/-- Real-valued stability of the Hausdorff hyperspace map `Metric.ClosedBoundeds` on bounded
nonempty metric spaces. -/
theorem networkDist_ofMetricSpace_closedBoundeds_le (X X' : Type u)
    [MetricSpace X] [MetricSpace X'] [BoundedSpace X] [BoundedSpace X']
    [Nonempty X] [Nonempty X'] :
    networkDist (Network.ofMetricSpace (Metric.ClosedBoundeds X))
      (Network.ofMetricSpace (Metric.ClosedBoundeds X')) ≤
      networkDist (Network.ofMetricSpace X) (Network.ofMetricSpace X') :=
  networkDist_ofMetricSpace_closedBoundeds_le_of_ne_top X X'
    (networkEDist_ne_top_of_isBounded (Network.IsBounded.of_boundedSpace X)
      (Network.IsBounded.of_boundedSpace X')
      (iff_of_true ⟨‹Nonempty X›.some⟩ ⟨‹Nonempty X'›.some⟩))

/-- Classical Mikhailov stability theorem in Mathlib's `GromovHausdorff.ghDist`: for nonempty
compact metric spaces `X` and `X'`, the Hausdorff hyperspaces of nonempty compact subsets satisfy
`ghDist (NonemptyCompacts X) (NonemptyCompacts X') ≤ ghDist X X'`. -/
theorem ghDist_nonemptyCompacts_le (X X' : Type u)
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace X'] [CompactSpace X'] [Nonempty X'] :
    GromovHausdorff.ghDist (TopologicalSpace.NonemptyCompacts X)
      (TopologicalSpace.NonemptyCompacts X') ≤ GromovHausdorff.ghDist X X' := by
  let _ : Nonempty (TopologicalSpace.NonemptyCompacts X) :=
    ⟨{ toCompacts := ⟨{‹Nonempty X›.some}, isCompact_singleton⟩
       nonempty' := Set.singleton_nonempty _ }⟩
  let _ : Nonempty (TopologicalSpace.NonemptyCompacts X') :=
    ⟨{ toCompacts := ⟨{‹Nonempty X'›.some}, isCompact_singleton⟩
       nonempty' := Set.singleton_nonempty _ }⟩
  have heq : ∀ (Z : Type u) [MetricSpace Z] [CompactSpace Z],
      networkEDist (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts Z))
        (Network.ofMetricSpace (Metric.ClosedBoundeds Z)) = 0 := by
    intro Z _ _
    rw [← networkMapEDist_eq_networkEDist, networkMapEDist_def, ← nonpos_iff_eq_zero]
    let f : (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts Z)).node →
        (Network.ofMetricSpace (Metric.ClosedBoundeds Z)).node :=
      TopologicalSpace.NonemptyCompacts.toClosedBoundeds
    let g : (Network.ofMetricSpace (Metric.ClosedBoundeds Z)).node →
        (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts Z)).node :=
      fun (A : Metric.ClosedBoundeds Z) ↦
        { toCompacts := ⟨(A : Set Z), A.isClosed.isCompact⟩, nonempty' := A.nonempty }
    have hf : networkMapEDis (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts Z))
        (Network.ofMetricSpace (Metric.ClosedBoundeds Z)) f = 0 := by
      rw [← nonpos_iff_eq_zero, networkMapEDis_def]
      refine iSup₂_le fun (K₁ : TopologicalSpace.NonemptyCompacts Z)
          (K₂ : TopologicalSpace.NonemptyCompacts Z) ↦ ?_
      dsimp only [Network.ofMetricSpace_kernel, f]
      rw [TopologicalSpace.NonemptyCompacts.isometry_toClosedBoundeds.dist_eq]
      simp
    have hg : networkMapEDis (Network.ofMetricSpace (Metric.ClosedBoundeds Z))
        (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts Z)) g = 0 := by
      rw [← nonpos_iff_eq_zero, networkMapEDis_def]
      refine iSup₂_le fun (A₁ : Metric.ClosedBoundeds Z) (A₂ : Metric.ClosedBoundeds Z) ↦ ?_
      dsimp only [Network.ofMetricSpace_kernel, g]
      rw [Metric.ClosedBoundeds.dist_eq, TopologicalSpace.NonemptyCompacts.dist_eq]
      simp
    have hfg₁ : networkMapECodis (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts Z))
        (Network.ofMetricSpace (Metric.ClosedBoundeds Z)) f g = 0 := by
      rw [← nonpos_iff_eq_zero, networkMapECodis_def]
      refine iSup₂_le fun (K : TopologicalSpace.NonemptyCompacts Z)
          (A : Metric.ClosedBoundeds Z) ↦ ?_
      dsimp only [Network.ofMetricSpace_kernel, f, g]
      rw [TopologicalSpace.NonemptyCompacts.dist_eq, Metric.ClosedBoundeds.dist_eq,
        TopologicalSpace.NonemptyCompacts.coe_toClosedBoundeds]
      simp
    have hgf₁ : networkMapECodis (Network.ofMetricSpace (Metric.ClosedBoundeds Z))
        (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts Z)) g f = 0 := by
      rw [← nonpos_iff_eq_zero, networkMapECodis_def]
      refine iSup₂_le fun (A : Metric.ClosedBoundeds Z)
          (K : TopologicalSpace.NonemptyCompacts Z) ↦ ?_
      dsimp only [Network.ofMetricSpace_kernel, f, g]
      rw [TopologicalSpace.NonemptyCompacts.dist_eq, Metric.ClosedBoundeds.dist_eq,
        TopologicalSpace.NonemptyCompacts.coe_toClosedBoundeds]
      simp
    have hle0 : (⨅ φ', ⨅ ψ', max
        (max (networkMapEDis (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts Z))
            (Network.ofMetricSpace (Metric.ClosedBoundeds Z)) φ')
          (networkMapEDis (Network.ofMetricSpace (Metric.ClosedBoundeds Z))
            (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts Z)) ψ'))
        (max (networkMapECodis (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts Z))
            (Network.ofMetricSpace (Metric.ClosedBoundeds Z)) φ' ψ')
          (networkMapECodis (Network.ofMetricSpace (Metric.ClosedBoundeds Z))
            (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts Z)) ψ' φ'))) ≤ 0 :=
      iInf₂_le_of_le f g (by simp [hf, hg, hfg₁, hgf₁])
    exact (ENNReal.div_le_div_right hle0 2).trans (by simp)
  have hed : networkEDist (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts X))
      (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts X')) ≤
      networkEDist (Network.ofMetricSpace X) (Network.ofMetricSpace X') :=
    calc
      networkEDist (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts X))
          (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts X'))
        ≤ networkEDist (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts X))
            (Network.ofMetricSpace (Metric.ClosedBoundeds X)) +
          (networkEDist (Network.ofMetricSpace (Metric.ClosedBoundeds X))
            (Network.ofMetricSpace (Metric.ClosedBoundeds X')) +
          networkEDist (Network.ofMetricSpace (Metric.ClosedBoundeds X'))
            (Network.ofMetricSpace (TopologicalSpace.NonemptyCompacts X'))) :=
          (networkEDist_triangle _ (Network.ofMetricSpace (Metric.ClosedBoundeds X)) _).trans
            (add_le_add le_rfl (networkEDist_triangle _
              (Network.ofMetricSpace (Metric.ClosedBoundeds X')) _))
      _ = networkEDist (Network.ofMetricSpace (Metric.ClosedBoundeds X))
            (Network.ofMetricSpace (Metric.ClosedBoundeds X')) := by
          rw [heq X, networkEDist_comm (Network.ofMetricSpace (Metric.ClosedBoundeds X')), heq X',
            zero_add, add_zero]
      _ ≤ networkEDist (Network.ofMetricSpace X) (Network.ofMetricSpace X') :=
          networkEDist_ofMetricSpace_closedBoundeds_le X X'
  rw [← networkDist_ofMetricSpace_eq_ghDist (TopologicalSpace.NonemptyCompacts X)
      (TopologicalSpace.NonemptyCompacts X'), ← networkDist_ofMetricSpace_eq_ghDist X X']
  exact ENNReal.toReal_mono (networkEDist_ne_top_of_isBounded (Network.IsBounded.of_boundedSpace X)
    (Network.IsBounded.of_boundedSpace X')
    (iff_of_true ⟨‹Nonempty X›.some⟩ ⟨‹Nonempty X'›.some⟩)) hed

end MetricHausdorffMap

section HypernetworkHausdorffMap

/-- The type of nonempty subsets of `α`, used as nodes and edges in `hypernetworkHausdorffMap`. -/
abbrev Hypernetwork.NonemptySubsets (α : Type u) : Type u := {A : Set α // A.Nonempty}

/-- Forward directed Hausdorff kernel $\vec{\omega}_{\mathrm{Haus}}(A, B) =
\sup_{x \in A} \inf_{y \in B} \omega(x, y)$ of a hypernetwork. -/
noncomputable def hypernetworkHausFwd (H : Hypernetwork.{u})
    (A : Set H.node) (B : Set H.edge) : ℝ :=
  sSup ((fun x ↦ sInf ((fun y ↦ H.kernel x y) '' B)) '' A)

/-- Backward directed Hausdorff kernel $\cev{\omega}_{\mathrm{Haus}}(A, B) =
\sup_{y \in B} \inf_{x \in A} \omega(x, y)$ of a hypernetwork. -/
noncomputable def hypernetworkHausBwd (H : Hypernetwork.{u})
    (A : Set H.node) (B : Set H.edge) : ℝ :=
  sSup ((fun y ↦ sInf ((fun x ↦ H.kernel x y) '' A)) '' B)

/-- Symmetrized Hausdorff kernel $\omega_{\mathrm{Haus}}(A, B) =
\max\{\vec{\omega}_{\mathrm{Haus}}(A, B), \cev{\omega}_{\mathrm{Haus}}(A, B)\}$ of a
hypernetwork. -/
noncomputable def hypernetworkHausKernel (H : Hypernetwork.{u})
    (A : Set H.node) (B : Set H.edge) : ℝ :=
  max (hypernetworkHausFwd H A B) (hypernetworkHausBwd H A B)

/-- Equational unfolding of `hypernetworkHausFwd`. -/
theorem hypernetworkHausFwd_def (H : Hypernetwork.{u}) (A : Set H.node) (B : Set H.edge) :
    hypernetworkHausFwd H A B = sSup ((fun x ↦ sInf ((fun y ↦ H.kernel x y) '' B)) '' A) := rfl

/-- Equational unfolding of `hypernetworkHausBwd`. -/
theorem hypernetworkHausBwd_def (H : Hypernetwork.{u}) (A : Set H.node) (B : Set H.edge) :
    hypernetworkHausBwd H A B = sSup ((fun y ↦ sInf ((fun x ↦ H.kernel x y) '' A)) '' B) := rfl

/-- Equational unfolding of `hypernetworkHausKernel`. -/
theorem hypernetworkHausKernel_def (H : Hypernetwork.{u}) (A : Set H.node) (B : Set H.edge) :
    hypernetworkHausKernel H A B =
      max (hypernetworkHausFwd H A B) (hypernetworkHausBwd H A B) := rfl

/-- The hypernetwork Hausdorff map
$\mathrm{Haus}(H) = (\mathrm{Haus}(X), \mathrm{Haus}(Y), \omega_{\mathrm{Haus}})$. -/
noncomputable def hypernetworkHausdorffMap (H : Hypernetwork.{u}) : Hypernetwork.{u} where
  node := Hypernetwork.NonemptySubsets H.node
  edge := Hypernetwork.NonemptySubsets H.edge
  kernel A B := hypernetworkHausKernel H A.1 B.1

@[simp]
theorem hypernetworkHausdorffMap_node (H : Hypernetwork.{u}) :
    (hypernetworkHausdorffMap H).node = Hypernetwork.NonemptySubsets H.node := rfl

@[simp]
theorem hypernetworkHausdorffMap_edge (H : Hypernetwork.{u}) :
    (hypernetworkHausdorffMap H).edge = Hypernetwork.NonemptySubsets H.edge := rfl

@[simp]
theorem hypernetworkHausdorffMap_kernel (H : Hypernetwork.{u})
    (A : Hypernetwork.NonemptySubsets H.node) (B : Hypernetwork.NonemptySubsets H.edge) :
    (hypernetworkHausdorffMap H).kernel A B = hypernetworkHausKernel H A.1 B.1 := rfl

/-- For a bounded network `N`, converting `networkHausdorffMap N` into a hypernetwork is strongly
isomorphic to `hypernetworkHausdorffMap (Hypernetwork.ofNetwork N)`. -/
theorem Hypernetwork.strongIso_ofNetwork_hausdorffMap {N : Network.{u}} (hN : N.IsBounded) :
    (Hypernetwork.ofNetwork (networkHausdorffMap N)).StrongIso
      (hypernetworkHausdorffMap (Hypernetwork.ofNetwork N)) :=
  ⟨{ toFun := fun A ↦ ⟨A.1, A.2.1⟩
     invFun := fun B ↦ ⟨B.1, Network.mem_hausSet_of_isBounded hN B.2⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl },
   { toFun := fun A ↦ ⟨A.1, A.2.1⟩
     invFun := fun B ↦ ⟨B.1, Network.mem_hausSet_of_isBounded hN B.2⟩
     left_inv := fun _ ↦ rfl
     right_inv := fun _ ↦ rfl },
   fun _ _ ↦ rfl⟩

private lemma edist_hypernetworkHausKernel_map_le {H H' : Hypernetwork.{u}}
    (hH : H.IsBounded) (hH' : H'.IsBounded) (φ : H.node → H'.node) (ψ : H.edge → H'.edge)
    (A : Hypernetwork.NonemptySubsets H.node) (B : Hypernetwork.NonemptySubsets H.edge) :
    edist (hypernetworkHausKernel H A.1 B.1) (hypernetworkHausKernel H' (φ '' A.1) (ψ '' B.1)) ≤
      hypernetworkMapEDis H H' φ ψ := by
  obtain ⟨C₁, hC₁⟩ := hH; obtain ⟨C₂, hC₂⟩ := hH'
  exact edist_max_haus_map_le A.2 B.2 ⟨C₁, fun x _ y _ ↦ hC₁ x y⟩
    ⟨C₂, fun x _ y _ ↦ hC₂ (φ x) (ψ y)⟩
    (iSup₂_edist_ne_top_of_bounded hC₁ fun x y ↦ hC₂ (φ x) (ψ y))
    fun x _ y _ ↦ le_iSup₂ (f := fun a b ↦ edist (H.kernel a b) (H'.kernel (φ a) (ψ b))) x y

private lemma edist_hypernetworkHausKernel_codisLeft_le {H H' : Hypernetwork.{u}}
    (hH : H.IsBounded) (hH' : H'.IsBounded) (φ : H.node → H'.node) (ψ' : H'.edge → H.edge)
    (A : Hypernetwork.NonemptySubsets H.node) (B' : Hypernetwork.NonemptySubsets H'.edge) :
    edist (hypernetworkHausKernel H A.1 (ψ' '' B'.1))
        (hypernetworkHausKernel H' (φ '' A.1) B'.1) ≤
      hypernetworkMapECodisLeft H H' φ ψ' := by
  obtain ⟨C₁, hC₁⟩ := hH; obtain ⟨C₂, hC₂⟩ := hH'
  exact edist_max_haus_codis_le A.2 B'.2 ⟨C₁, fun x _ y' _ ↦ hC₁ x (ψ' y')⟩
    ⟨C₂, fun x _ y' _ ↦ hC₂ (φ x) y'⟩
    (iSup₂_edist_ne_top_of_bounded (fun x y' ↦ hC₁ x (ψ' y')) fun x y' ↦ hC₂ (φ x) y')
    fun x _ y' _ ↦ le_iSup₂ (f := fun a b ↦ edist (H.kernel a (ψ' b)) (H'.kernel (φ a) b)) x y'

private lemma edist_hypernetworkHausKernel_codisRight_le {H H' : Hypernetwork.{u}}
    (hH : H.IsBounded) (hH' : H'.IsBounded) (φ' : H'.node → H.node) (ψ : H.edge → H'.edge)
    (A' : Hypernetwork.NonemptySubsets H'.node) (B : Hypernetwork.NonemptySubsets H.edge) :
    edist (hypernetworkHausKernel H (φ' '' A'.1) B.1)
        (hypernetworkHausKernel H' A'.1 (ψ '' B.1)) ≤
      hypernetworkMapECodisRight H H' φ' ψ := by
  rw [edist_comm, hypernetworkMapECodisRight_eq_left]
  exact edist_hypernetworkHausKernel_codisLeft_le hH' hH φ' ψ A' B

/-- The hypernetwork Hausdorff map is $1$-Lipschitz with respect to `hypernetworkEDist` on
bounded hypernetworks: $d_{\mathcal{H}}(\mathrm{Haus}(H), \mathrm{Haus}(H')) \le
d_{\mathcal{H}}(H, H')$. -/
theorem hypernetworkEDist_hypernetworkHausdorffMap_le {H H' : Hypernetwork.{u}}
    (hH : H.IsBounded) (hH' : H'.IsBounded) :
    hypernetworkEDist (hypernetworkHausdorffMap H) (hypernetworkHausdorffMap H') ≤
      hypernetworkEDist H H' := by
  rw [← hypernetworkMapEDist_eq_hypernetworkEDist, ← hypernetworkMapEDist_eq_hypernetworkEDist,
    hypernetworkMapEDist_def, hypernetworkMapEDist_def]
  gcongr
  refine le_iInf₂ fun φ ψ ↦ le_iInf₂ fun φ' ψ' ↦ ?_
  let φH : (hypernetworkHausdorffMap H).node → (hypernetworkHausdorffMap H').node :=
    fun A ↦ ⟨φ '' A.1, A.2.image φ⟩
  let ψH : (hypernetworkHausdorffMap H).edge → (hypernetworkHausdorffMap H').edge :=
    fun B ↦ ⟨ψ '' B.1, B.2.image ψ⟩
  let φ'H : (hypernetworkHausdorffMap H').node → (hypernetworkHausdorffMap H).node :=
    fun A' ↦ ⟨φ' '' A'.1, A'.2.image φ'⟩
  let ψ'H : (hypernetworkHausdorffMap H').edge → (hypernetworkHausdorffMap H).edge :=
    fun B' ↦ ⟨ψ' '' B'.1, B'.2.image ψ'⟩
  refine iInf₂_le_of_le φH ψH (iInf₂_le_of_le φ'H ψ'H
    (max_le (max_le (iSup₂_le fun A B ↦ ?_) (iSup₂_le fun A' B' ↦ ?_))
      (max_le (iSup₂_le fun A' B ↦ ?_) (iSup₂_le fun A B' ↦ ?_))))
  · exact (edist_hypernetworkHausKernel_map_le hH hH' φ ψ A B).trans
      (le_max_of_le_left (le_max_left _ _))
  · exact (edist_hypernetworkHausKernel_map_le hH' hH φ' ψ' A' B').trans
      (le_max_of_le_left (le_max_right _ _))
  · exact (edist_hypernetworkHausKernel_codisRight_le hH hH' φ' ψ A' B).trans
      (le_max_of_le_right (le_max_left _ _))
  · exact (edist_hypernetworkHausKernel_codisLeft_le hH hH' φ ψ' A B').trans
      (le_max_of_le_right (le_max_right _ _))

/-- Real-valued $1$-Lipschitz bound for the hypernetwork Hausdorff map when
`hypernetworkEDist H H' ≠ ⊤`. -/
theorem hypernetworkDist_hypernetworkHausdorffMap_le_of_ne_top {H H' : Hypernetwork.{u}}
    (hH : H.IsBounded) (hH' : H'.IsBounded) (hfin : hypernetworkEDist H H' ≠ ⊤) :
    hypernetworkDist (hypernetworkHausdorffMap H) (hypernetworkHausdorffMap H') ≤
      hypernetworkDist H H' :=
  ENNReal.toReal_mono hfin (hypernetworkEDist_hypernetworkHausdorffMap_le hH hH')

/-- Real-valued $1$-Lipschitz bound for the hypernetwork Hausdorff map on bounded nonempty
hypernetworks. -/
theorem hypernetworkDist_hypernetworkHausdorffMap_le {H H' : Hypernetwork.{u}}
    (hH : H.IsBounded) (hH' : H'.IsBounded)
    [Nonempty H.node] [Nonempty H.edge] [Nonempty H'.node] [Nonempty H'.edge] :
    hypernetworkDist (hypernetworkHausdorffMap H) (hypernetworkHausdorffMap H') ≤
      hypernetworkDist H H' :=
  hypernetworkDist_hypernetworkHausdorffMap_le_of_ne_top hH hH'
    (hypernetworkEDist_ne_top_of_isBounded hH hH'
      (iff_of_true inferInstance inferInstance) (iff_of_true inferInstance inferInstance))

end HypernetworkHausdorffMap

section NonNegativeCrossCurvature

/-- A bounded hypernetwork $H = (X, Y, \omega)$ is a non-negative cross curvature (NNCC) space
if for every $(x_0, x_1, \bar{y}) \in X \times X \times Y$ there exists $x : [0, 1] \to X$ with
$x(0) = x_0$ and $x(1) = x_1$ satisfying
$\omega(x(s), \bar{y}) - \omega(x(s), y) \le
(1 - s)(\omega(x_0, \bar{y}) - \omega(x_0, y)) + s(\omega(x_1, \bar{y}) - \omega(x_1, y))$
for all $y \in Y$ and $s \in [0, 1]$. -/
def Hypernetwork.IsNNCC (H : Hypernetwork.{u}) : Prop :=
  H.IsBounded ∧
    ∀ x₀ x₁ : H.node, ∀ yBar : H.edge,
      ∃ x : unitInterval → H.node,
        x 0 = x₀ ∧ x 1 = x₁ ∧
          ∀ (y : H.edge) (s : unitInterval),
            H.kernel (x s) yBar - H.kernel (x s) y ≤
              (1 - (s : ℝ)) * (H.kernel x₀ yBar - H.kernel x₀ y) +
                (s : ℝ) * (H.kernel x₁ yBar - H.kernel x₁ y)

/-- Equational unfolding of `Hypernetwork.IsNNCC`. -/
theorem Hypernetwork.isNNCC_def (H : Hypernetwork.{u}) :
    H.IsNNCC = (H.IsBounded ∧
      ∀ x₀ x₁ : H.node, ∀ yBar : H.edge,
        ∃ x : unitInterval → H.node,
          x 0 = x₀ ∧ x 1 = x₁ ∧
            ∀ (y : H.edge) (s : unitInterval),
              H.kernel (x s) yBar - H.kernel (x s) y ≤
                (1 - (s : ℝ)) * (H.kernel x₀ yBar - H.kernel x₀ y) +
                  (s : ℝ) * (H.kernel x₁ yBar - H.kernel x₁ y)) :=
  rfl

/-- An NNCC hypernetwork is bounded. -/
theorem Hypernetwork.IsNNCC.isBounded {H : Hypernetwork.{u}} (h : H.IsNNCC) : H.IsBounded := h.1

/-- Any hypernetwork that is the $d_{\mathcal{H}}$-limit of a sequence of bounded hypernetworks
is itself bounded. -/
theorem hypernetwork_isBounded_of_tendsto {Hseq : ℕ → Hypernetwork.{u}} {H : Hypernetwork.{u}}
    (hconv : Filter.Tendsto (fun n ↦ hypernetworkEDist (Hseq n) H) Filter.atTop (𝓝 0))
    (hb : ∀ n : ℕ, (Hseq n).IsBounded) : H.IsBounded := by
  obtain ⟨N, hN⟩ := (hconv.eventually (Iio_mem_nhds (zero_lt_one' ℝ≥0∞))).exists
  have hlt2 : (⨅ (S : Set ((Hseq N).node × H.node)) (_ : Metric.IsCorrespondence S)
      (T : Set ((Hseq N).edge × H.edge)) (_ : Metric.IsCorrespondence T),
      hypernetworkEDistortion (Hseq N) H S T) < 2 := by
    by_contra! hle
    have hge1 : (1 : ℝ≥0∞) ≤ hypernetworkEDist (Hseq N) H := by
      rw [hypernetworkEDist_def]
      calc
        (1 : ℝ≥0∞) = (2 : ℝ≥0∞) / 2 := (ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top).symm
        _ ≤ _ := ENNReal.div_le_div_right hle 2
    exact not_lt_of_ge hge1 hN
  rw [iInf_lt_iff] at hlt2; obtain ⟨S, hlt2⟩ := hlt2
  rw [iInf_lt_iff] at hlt2; obtain ⟨hS, hlt2⟩ := hlt2
  rw [iInf_lt_iff] at hlt2; obtain ⟨T, hlt2⟩ := hlt2
  rw [iInf_lt_iff] at hlt2; obtain ⟨hT, hdist⟩ := hlt2
  obtain ⟨C, hC⟩ := hb N
  refine ⟨C + 2, fun x y ↦ ?_⟩
  obtain ⟨x', hx'⟩ := hS.2 x
  obtain ⟨y', hy'⟩ := hT.2 y
  have hed : edist ((Hseq N).kernel x' y') (H.kernel x y) < ENNReal.ofReal 2 := by
    simpa only [ENNReal.ofReal_ofNat] using
      (edist_kernel_le_hypernetworkEDistortion hx' hy').trans_lt hdist
  rw [edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hed
  linarith [hC x' y', abs_sub_abs_le_abs_sub (H.kernel x y) ((Hseq N).kernel x' y'),
    abs_sub_comm (H.kernel x y) ((Hseq N).kernel x' y')]

/-- Stability of non-negative cross curvature under hypernetwork Gromov–Hausdorff limits:
if $H^n \to H = (X, Y, \omega)$ in $d_{\mathcal{H}}$, $X$ is compact metrizable, each slice
$\omega(\cdot, y)$ is locally Lipschitz, and each $H^n$ is NNCC, then $H$ is NNCC. -/
theorem hypernetwork_isNNCC_of_tendsto {X Y : Type u} [MetricSpace X] [CompactSpace X]
    {ω : X → Y → ℝ} {Hseq : ℕ → Hypernetwork.{u}}
    (hconv : Filter.Tendsto
      (fun n ↦ hypernetworkEDist (Hseq n) ⟨X, Y, ω⟩) Filter.atTop (𝓝 0))
    (hlip : ∀ y : Y, LocallyLipschitz (fun x ↦ ω x y))
    (hnncc : ∀ n : ℕ, (Hseq n).IsNNCC) :
    (⟨X, Y, ω⟩ : Hypernetwork.{u}).IsNNCC := by
  classical
  let H : Hypernetwork.{u} := ⟨X, Y, ω⟩
  have hHb : H.IsBounded := hypernetwork_isBounded_of_tendsto hconv fun n ↦ (hnncc n).isBounded
  refine ⟨hHb, fun x₀ x₁ yBar ↦ ?_⟩
  have hev : ∀ᶠ n in Filter.atTop, hypernetworkEDist (Hseq n) H < 1 :=
    hconv.eventually (Iio_mem_nhds (zero_lt_one' ℝ≥0∞))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let δ : ℕ → ℝ := fun m ↦
    (hypernetworkEDist (Hseq (m + N₀)) H).toReal + 1 / ((m : ℝ) + 1)
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (by positivity)
  have hδ_tendsto : Filter.Tendsto δ Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun m ↦ (hypernetworkEDist (Hseq (m + N₀)) H).toReal)
        Filter.atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (hconv.comp (Filter.tendsto_add_atTop_nat N₀))
    rw [ENNReal.toReal_zero] at h1
    simpa only [add_zero] using h1.add tendsto_one_div_add_atTop_nhds_zero_nat
  have hcorr : ∀ m : ℕ, ∃ (S : Set ((Hseq (m + N₀)).node × H.node))
      (T : Set ((Hseq (m + N₀)).edge × H.edge)),
      Metric.IsCorrespondence S ∧ Metric.IsCorrespondence T ∧
        hypernetworkEDistortion (Hseq (m + N₀)) H S T < ENNReal.ofReal (2 * δ m) := by
    intro m
    have hfin : hypernetworkEDist (Hseq (m + N₀)) H ≠ ⊤ :=
      (hN₀ (m + N₀) (Nat.le_add_left N₀ m)).ne_top
    have hlt_ed : hypernetworkEDist (Hseq (m + N₀)) H < ENNReal.ofReal (δ m) := by
      rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff (hδ_pos m)]
      exact lt_add_of_pos_right _ (by positivity)
    have hlt_inf : (⨅ (S : Set ((Hseq (m + N₀)).node × H.node)) (_ : Metric.IsCorrespondence S)
        (T : Set ((Hseq (m + N₀)).edge × H.edge)) (_ : Metric.IsCorrespondence T),
        hypernetworkEDistortion (Hseq (m + N₀)) H S T) < ENNReal.ofReal (2 * δ m) := by
      rw [hypernetworkEDist_def] at hlt_ed
      by_contra! hle
      have hge : ENNReal.ofReal (δ m) ≤ (⨅ (S : Set ((Hseq (m + N₀)).node × H.node))
          (_ : Metric.IsCorrespondence S) (T : Set ((Hseq (m + N₀)).edge × H.edge))
          (_ : Metric.IsCorrespondence T), hypernetworkEDistortion (Hseq (m + N₀)) H S T) / 2 := by
        calc
          ENNReal.ofReal (δ m) = ENNReal.ofReal (2 * δ m) / 2 := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
              ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
          _ ≤ _ := ENNReal.div_le_div_right hle 2
      exact not_lt_of_ge hge hlt_ed
    rw [iInf_lt_iff] at hlt_inf; obtain ⟨S, hlt_inf⟩ := hlt_inf
    rw [iInf_lt_iff] at hlt_inf; obtain ⟨hS, hlt_inf⟩ := hlt_inf
    rw [iInf_lt_iff] at hlt_inf; obtain ⟨T, hlt_inf⟩ := hlt_inf
    rw [iInf_lt_iff] at hlt_inf; obtain ⟨hT, hdist⟩ := hlt_inf
    exact ⟨S, T, hS, hT, hdist⟩
  choose S T hS hT hdist using hcorr
  have hbound_pair : ∀ (m : ℕ) {u : (Hseq (m + N₀)).node} {v : H.node}
      {w : (Hseq (m + N₀)).edge} {z : H.edge},
      (u, v) ∈ S m → (w, z) ∈ T m →
      |(Hseq (m + N₀)).kernel u w - H.kernel v z| ≤ 2 * δ m := fun m _ _ _ _ huv hwz ↦
    (abs_sub_le_toReal_of_edist_le ENNReal.ofReal_ne_top
      ((edist_kernel_le_hypernetworkEDistortion huv hwz).trans (hdist m).le)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  choose x₀n hx₀n using fun m ↦ (hS m).2 x₀
  choose x₁n hx₁n using fun m ↦ (hS m).2 x₁
  choose yBarn hyBarn using fun m ↦ (hT m).2 yBar
  choose xn hxn0 hxn1 hxnineq using fun m ↦ (hnncc (m + N₀)).2 (x₀n m) (x₁n m) (yBarn m)
  choose zn hzn using fun (s : unitInterval) (m : ℕ) ↦ (hS m).1 (xn m s)
  choose limPt subseq hsub_mono hsub_lim using
    fun s : unitInterval ↦ CompactSpace.tendsto_subseq (fun m ↦ zn s m)
  let x : unitInterval → H.node := fun s ↦ if s = 0 then x₀ else if s = 1 then x₁ else limPt s
  have hx0 : x 0 = x₀ := by simp [x]
  have h10 : (1 : unitInterval) ≠ 0 := fun h ↦ by
    have := congrArg Subtype.val h; norm_num at this
  have hx1 : x 1 = x₁ := by simp [x, h10]
  refine ⟨x, hx0, hx1, fun y s ↦ ?_⟩
  by_cases hs0 : s = 0
  · subst hs0; simp [hx0]
  · by_cases hs1 : s = 1
    · subst hs1; simp [hx1]
    · have hxs : x s = limPt s := by simp [x, hs0, hs1]
      choose yn hyn using fun m ↦ (hT m).2 y
      let φ : ℕ → ℕ := subseq s
      have hφ_lim : Filter.Tendsto (fun k ↦ zn s (φ k)) Filter.atTop (𝓝 (x s)) := by
        rw [hxs]; exact hsub_lim s
      have hLHS : Filter.Tendsto
          (fun k ↦ H.kernel (zn s (φ k)) yBar - H.kernel (zn s (φ k)) y)
          Filter.atTop (𝓝 (H.kernel (x s) yBar - H.kernel (x s) y)) :=
        ((hlip yBar).continuous.continuousAt.tendsto.comp hφ_lim).sub
          ((hlip y).continuous.continuousAt.tendsto.comp hφ_lim)
      have hδφ : Filter.Tendsto (fun k ↦ δ (φ k)) Filter.atTop (𝓝 0) :=
        hδ_tendsto.comp (hsub_mono s).tendsto_atTop
      have hRHS : Filter.Tendsto
          (fun k ↦ (1 - (s : ℝ)) * (H.kernel x₀ yBar - H.kernel x₀ y) +
            (s : ℝ) * (H.kernel x₁ yBar - H.kernel x₁ y) + 8 * δ (φ k))
          Filter.atTop
          (𝓝 ((1 - (s : ℝ)) * (H.kernel x₀ yBar - H.kernel x₀ y) +
            (s : ℝ) * (H.kernel x₁ yBar - H.kernel x₁ y))) := by
        simpa only [mul_zero, add_zero] using
          tendsto_const_nhds.add (tendsto_const_nhds.mul hδφ)
      refine le_of_tendsto_of_tendsto' hLHS hRHS fun k ↦ ?_
      set m : ℕ := φ k
      have ha := (abs_le.mp (hbound_pair m (hzn s m) (hyBarn m))).1
      have hb := (abs_le.mp (hbound_pair m (hzn s m) (hyn m))).2
      have hc := (abs_le.mp (hbound_pair m (hx₀n m) (hyBarn m))).2
      have hd := (abs_le.mp (hbound_pair m (hx₀n m) (hyn m))).1
      have he := (abs_le.mp (hbound_pair m (hx₁n m) (hyBarn m))).2
      have hf := (abs_le.mp (hbound_pair m (hx₁n m) (hyn m))).1
      have h0mul := mul_le_mul_of_nonneg_left (show
        (Hseq (m + N₀)).kernel (x₀n m) (yBarn m) - (Hseq (m + N₀)).kernel (x₀n m) (yn m) ≤
          H.kernel x₀ yBar - H.kernel x₀ y + 4 * δ m by linarith) (unitInterval.one_sub_nonneg s)
      have h1mul := mul_le_mul_of_nonneg_left (show
        (Hseq (m + N₀)).kernel (x₁n m) (yBarn m) - (Hseq (m + N₀)).kernel (x₁n m) (yn m) ≤
          H.kernel x₁ yBar - H.kernel x₁ y + 4 * δ m by linarith) (unitInterval.nonneg s)
      linarith [hxnineq m (yn m) s]

end NonNegativeCrossCurvature

section BenchmarkExamples

/-- Canonical compact-interval squared-distance cost hypernetwork
`([0, 1], [0, 1], fun x y ↦ ((x : ℝ) - (y : ℝ)) ^ 2)`. -/
def unitIntervalSqHypernetwork : Hypernetwork.{0} where
  node := unitInterval
  edge := unitInterval
  kernel x y := ((x : ℝ) - (y : ℝ)) ^ 2

/-- Approximating hypernetwork on the expanded interval `[0, 1 + 1 / (n + 1)]` with the
squared-distance kernel `(x - y)^2`. -/
noncomputable def expandedIntervalSqHypernetwork (n : ℕ) : Hypernetwork.{0} where
  node := Set.Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))
  edge := Set.Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1))
  kernel x y := ((x : ℝ) - (y : ℝ)) ^ 2

/-- Each `expandedIntervalSqHypernetwork n` is an NNCC space, with equality along the
Euclidean geodesic `x(s) = (1 - s) x₀ + s x₁`. -/
theorem isNNCC_expandedIntervalSqHypernetwork (n : ℕ) :
    (expandedIntervalSqHypernetwork n).IsNNCC := by
  refine ⟨⟨4, fun (x : Set.Icc (0 : ℝ) _) (y : Set.Icc (0 : ℝ) _) ↦ ?_⟩,
    fun (x₀ : Set.Icc (0 : ℝ) _) (x₁ : Set.Icc (0 : ℝ) _) (yBar : Set.Icc (0 : ℝ) _) ↦ ?_⟩
  · change |((x : ℝ) - (y : ℝ)) ^ 2| ≤ 4
    have hinv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hx0 : 0 ≤ (x : ℝ) := x.2.1; have hx1 : (x : ℝ) ≤ 2 := x.2.2.trans (by linarith)
    have hy0 : 0 ≤ (y : ℝ) := y.2.1; have hy1 : (y : ℝ) ≤ 2 := y.2.2.trans (by linarith)
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  · let x : unitInterval → Set.Icc (0 : ℝ) (1 + 1 / ((n : ℝ) + 1)) := fun s ↦
      ⟨(1 - (s : ℝ)) * (x₀ : ℝ) + (s : ℝ) * (x₁ : ℝ),
        ⟨add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg s) x₀.2.1)
          (mul_nonneg (unitInterval.nonneg s) x₁.2.1), by
          calc
            (1 - (s : ℝ)) * (x₀ : ℝ) + (s : ℝ) * (x₁ : ℝ)
              ≤ (1 - (s : ℝ)) * (1 + 1 / ((n : ℝ) + 1)) +
                  (s : ℝ) * (1 + 1 / ((n : ℝ) + 1)) := add_le_add
                  (mul_le_mul_of_nonneg_left x₀.2.2 (unitInterval.one_sub_nonneg s))
                  (mul_le_mul_of_nonneg_left x₁.2.2 (unitInterval.nonneg s))
            _ = 1 + 1 / ((n : ℝ) + 1) := by ring⟩⟩
    refine ⟨x, Subtype.ext (by simp [x]), Subtype.ext (by simp [x]),
      fun (y : Set.Icc (0 : ℝ) _) s ↦ ?_⟩
    change ((x s : ℝ) - (yBar : ℝ)) ^ 2 - ((x s : ℝ) - (y : ℝ)) ^ 2 ≤
      (1 - (s : ℝ)) * (((x₀ : ℝ) - (yBar : ℝ)) ^ 2 - ((x₀ : ℝ) - (y : ℝ)) ^ 2) +
        (s : ℝ) * (((x₁ : ℝ) - (yBar : ℝ)) ^ 2 - ((x₁ : ℝ) - (y : ℝ)) ^ 2)
    have hval : (x s : ℝ) = (1 - (s : ℝ)) * (x₀ : ℝ) + (s : ℝ) * (x₁ : ℝ) := rfl
    rw [hval]
    linarith [sq ((x₀ : ℝ) - (yBar : ℝ)), sq ((x₀ : ℝ) - (y : ℝ)),
      sq ((x₁ : ℝ) - (yBar : ℝ)), sq ((x₁ : ℝ) - (y : ℝ))]

/-- The sequence `expandedIntervalSqHypernetwork n` converges to `unitIntervalSqHypernetwork`
with respect to `hypernetworkEDist`. -/
theorem tendsto_hypernetworkEDist_expandedIntervalSq :
    Filter.Tendsto
      (fun n ↦ hypernetworkEDist (expandedIntervalSqHypernetwork n) unitIntervalSqHypernetwork)
      Filter.atTop (𝓝 0) := by
  have hsq : ∀ a b a' b' : ℝ, 0 ≤ a → a ≤ 2 → 0 ≤ b → b ≤ 2 → 0 ≤ a' → a' ≤ 2 →
      0 ≤ b' → b' ≤ 2 → |(a - b) ^ 2 - (a' - b') ^ 2| ≤ 4 * (|a - a'| + |b - b'|) := by
    intro a b a' b' ha0 ha2 hb0 hb2 ha'0 ha'2 hb'0 hb'2
    have hfac : (a - b) ^ 2 - (a' - b') ^ 2 = ((a - a') - (b - b')) * ((a - b) + (a' - b')) := by
      ring
    have hsum : |(a - b) + (a' - b')| ≤ 4 := by rw [abs_le]; constructor <;> linarith
    rw [hfac, abs_mul, mul_comm 4]
    exact mul_le_mul (abs_sub _ _) hsum (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have hbound : ∀ n : ℕ,
      hypernetworkEDist (expandedIntervalSqHypernetwork n) unitIntervalSqHypernetwork ≤
        ENNReal.ofReal (4 / ((n : ℝ) + 1)) := by
    intro n
    let c : ℝ := 1 + 1 / ((n : ℝ) + 1)
    have hc_pos : 0 < c := by positivity
    have hinv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    let φ : Set.Icc (0 : ℝ) c → unitInterval :=
      fun x ↦ ⟨(x : ℝ) / c, div_nonneg x.2.1 hc_pos.le, (div_le_one hc_pos).mpr x.2.2⟩
    let φ' : unitInterval → Set.Icc (0 : ℝ) c :=
      fun x ↦ ⟨(x : ℝ), x.2.1, x.2.2.trans (le_add_of_nonneg_right (by positivity))⟩
    have hdiff : ∀ x : Set.Icc (0 : ℝ) c, |(x : ℝ) - (φ x : ℝ)| ≤ 1 / ((n : ℝ) + 1) := fun x ↦ by
      have h1 : (x : ℝ) - (φ x : ℝ) = (x : ℝ) * ((1 / ((n : ℝ) + 1)) / c) := by
        simp only [φ, c]; field_simp [hc_pos.ne']; ring
      rw [h1, abs_mul, abs_of_nonneg x.2.1, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_right x.2.2 (by positivity)).trans_eq
        (mul_div_cancel₀ _ hc_pos.ne')
    have hle2 : ∀ z : Set.Icc (0 : ℝ) c, (z : ℝ) ≤ 2 := fun z ↦ z.2.2.trans (by linarith)
    rw [← hypernetworkMapEDist_eq_hypernetworkEDist, hypernetworkMapEDist_def]
    have hmax : max (max (hypernetworkMapEDis (expandedIntervalSqHypernetwork n)
          unitIntervalSqHypernetwork φ φ)
        (hypernetworkMapEDis unitIntervalSqHypernetwork (expandedIntervalSqHypernetwork n) φ' φ'))
        (max (hypernetworkMapECodisRight (expandedIntervalSqHypernetwork n)
            unitIntervalSqHypernetwork φ' φ)
          (hypernetworkMapECodisLeft (expandedIntervalSqHypernetwork n)
            unitIntervalSqHypernetwork φ φ')) ≤ ENNReal.ofReal (8 / ((n : ℝ) + 1)) := by
      refine max_le (max_le (iSup₂_le fun (x : Set.Icc (0 : ℝ) c) (y : Set.Icc (0 : ℝ) c) ↦ ?_)
        (iSup₂_le fun (x : unitInterval) (y : unitInterval) ↦ ?_))
        (max_le (iSup₂_le fun (x : unitInterval) (y : Set.Icc (0 : ℝ) c) ↦ ?_)
          (iSup₂_le fun (x : Set.Icc (0 : ℝ) c) (y : unitInterval) ↦ ?_))
      · rw [edist_dist, Real.dist_eq]
        refine ENNReal.ofReal_le_ofReal ((hsq x y (φ x) (φ y) x.2.1 (hle2 x) y.2.1 (hle2 y)
          (φ x).2.1 ((φ x).2.2.trans one_le_two) (φ y).2.1 ((φ y).2.2.trans one_le_two)).trans ?_)
        exact (mul_le_mul_of_nonneg_left (add_le_add (hdiff x) (hdiff y))
          (by norm_num)).trans_eq (by ring)
      · simp [expandedIntervalSqHypernetwork, unitIntervalSqHypernetwork, φ']
      · rw [edist_dist, Real.dist_eq]
        refine ENNReal.ofReal_le_ofReal ((hsq x y x (φ y) x.2.1 (x.2.2.trans one_le_two)
          y.2.1 (hle2 y) x.2.1 (x.2.2.trans one_le_two) (φ y).2.1
          ((φ y).2.2.trans one_le_two)).trans ?_)
        simp only [sub_self, abs_zero, zero_add]
        exact (mul_le_mul_of_nonneg_left (hdiff y) (by norm_num)).trans (by
          have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
          have : 4 * (1 / ((n : ℝ) + 1)) ≤ 8 * (1 / ((n : ℝ) + 1)) := by linarith
          simpa [div_eq_mul_inv] using this)
      · rw [edist_dist, Real.dist_eq]
        refine ENNReal.ofReal_le_ofReal ((hsq x y (φ x) y x.2.1 (hle2 x)
          y.2.1 (y.2.2.trans one_le_two) (φ x).2.1 ((φ x).2.2.trans one_le_two)
          y.2.1 (y.2.2.trans one_le_two)).trans ?_)
        simp only [sub_self, abs_zero, add_zero]
        exact (mul_le_mul_of_nonneg_left (hdiff x) (by norm_num)).trans (by
          have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
          have : 4 * (1 / ((n : ℝ) + 1)) ≤ 8 * (1 / ((n : ℝ) + 1)) := by linarith
          simpa [div_eq_mul_inv] using this)
    have hdiv : ENNReal.ofReal (8 / ((n : ℝ) + 1)) / 2 = ENNReal.ofReal (4 / ((n : ℝ) + 1)) := by
      have h8 : (8 : ℝ) / ((n : ℝ) + 1) = 2 * (4 / ((n : ℝ) + 1)) := by ring
      rw [h8, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_comm,
        ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
    exact (ENNReal.div_le_div_right (iInf₂_le_of_le φ φ (iInf₂_le_of_le φ' φ' hmax)) 2).trans_eq
      hdiv
  have ht : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) * (1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (4 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Filter.Tendsto (fun n : ℕ ↦ (4 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) := by
    simpa only [mul_one_div] using ht
  have ht0 : Filter.Tendsto (ENNReal.ofReal ∘ fun n : ℕ ↦ (4 : ℝ) / ((n : ℝ) + 1))
      Filter.atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
    (fun _ ↦ by simp) hbound

/-- Each kernel slice `x ↦ ((x : ℝ) - (y : ℝ)) ^ 2` on `unitInterval` is locally Lipschitz. -/
theorem locallyLipschitz_unitIntervalSq (y : unitInterval) :
    LocallyLipschitz (fun x : unitInterval ↦ unitIntervalSqHypernetwork.kernel x y) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun x₁ x₂ ↦ ?_).locallyLipschitz
  have hfac : ((x₁ : ℝ) - (y : ℝ)) ^ 2 - ((x₂ : ℝ) - (y : ℝ)) ^ 2 =
      ((x₁ : ℝ) - (x₂ : ℝ)) * (((x₁ : ℝ) - (y : ℝ)) + ((x₂ : ℝ) - (y : ℝ))) := by ring
  have hsum : |((x₁ : ℝ) - (y : ℝ)) + ((x₂ : ℝ) - (y : ℝ))| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [x₁.2.1, x₁.2.2, x₂.2.1, x₂.2.2, y.2.1, y.2.2]
  change |((x₁ : ℝ) - (y : ℝ)) ^ 2 - ((x₂ : ℝ) - (y : ℝ)) ^ 2| ≤ (2 : ℝ) * dist x₁ x₂
  rw [hfac, abs_mul, Subtype.dist_eq, Real.dist_eq, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

/-- Joint intended-domain instantiation of `hypernetwork_isNNCC_of_tendsto`: the compact
interval squared-distance cost `unitIntervalSqHypernetwork` is an NNCC space as the
$d_{\mathcal{H}}$-limit of `expandedIntervalSqHypernetwork n`. -/
theorem isNNCC_unitIntervalSq_via_stability : unitIntervalSqHypernetwork.IsNNCC :=
  hypernetwork_isNNCC_of_tendsto tendsto_hypernetworkEDist_expandedIntervalSq
    locallyLipschitz_unitIntervalSq isNNCC_expandedIntervalSqHypernetwork

/-- A finite bounded hypernetwork on `Bool × Fin 3` that fails the NNCC condition. -/
def exampleNonNNCCHypernetwork : Hypernetwork.{0} where
  node := Bool
  edge := Fin 3
  kernel
  | false, 1 => -1
  | true, 1 => 1
  | false, 2 => 1
  | true, 2 => -1
  | _, _ => 0

/-- Negative benchmark check: `exampleNonNNCCHypernetwork` is not an NNCC space. -/
theorem not_isNNCC_exampleNonNNCCHypernetwork : ¬ exampleNonNNCCHypernetwork.IsNNCC := by
  rintro ⟨-, h⟩
  obtain ⟨x, -, -, hx⟩ := h false true (0 : Fin 3)
  let s : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hkF0 : exampleNonNNCCHypernetwork.kernel false (0 : Fin 3) = 0 := rfl
  have hkT0 : exampleNonNNCCHypernetwork.kernel true (0 : Fin 3) = 0 := rfl
  have hkF1 : exampleNonNNCCHypernetwork.kernel false (1 : Fin 3) = -1 := rfl
  have hkT1 : exampleNonNNCCHypernetwork.kernel true (1 : Fin 3) = 1 := rfl
  have hkF2 : exampleNonNNCCHypernetwork.kernel false (2 : Fin 3) = 1 := rfl
  have hkT2 : exampleNonNNCCHypernetwork.kernel true (2 : Fin 3) = -1 := rfl
  cases hxs : x s
  · have h1 := hx (1 : Fin 3) s
    rw [hxs, hkF0, hkT0, hkF1, hkT1] at h1
    norm_num [s] at h1
  · have h2 := hx (2 : Fin 3) s
    rw [hxs, hkF0, hkT0, hkF2, hkT2] at h2
    norm_num [s] at h2

/-- Benchmark check on closed subintervals of `[0, 2]`: `networkHausKernel` on
`Network.ofMetricSpace (Set.Icc (0 : ℝ) 2)` computes the exact Hausdorff distance `1` between
`[0, 1]` and `[0, 2]`. -/
theorem networkHausKernel_Icc_zero_one_zero_two :
    networkHausKernel (Network.ofMetricSpace (Set.Icc (0 : ℝ) 2))
      {x : Set.Icc (0 : ℝ) 2 | (x : ℝ) ≤ 1} Set.univ = 1 := by
  let A : Set (Set.Icc (0 : ℝ) 2) := {x | (x : ℝ) ≤ 1}
  let B : Set (Set.Icc (0 : ℝ) 2) := Set.univ
  have hA : A.Nonempty := ⟨⟨0, by norm_num⟩, by norm_num [A]⟩
  have hB : B.Nonempty := ⟨⟨0, by norm_num⟩, Set.mem_univ _⟩
  have hbA : Bornology.IsBounded A := BoundedSpace.bounded_univ.subset (Set.subset_univ _)
  have hbB : Bornology.IsBounded B := BoundedSpace.bounded_univ
  change networkHausKernel (Network.ofMetricSpace (Set.Icc (0 : ℝ) 2)) A B = 1
  rw [networkHausKernel_ofMetricSpace_eq_hausdorffDist hA hB hbA hbB]
  refine le_antisymm ?_ ?_
  · refine Metric.hausdorffDist_le_of_mem_dist zero_le_one (fun x _ ↦ ⟨x, Set.mem_univ x, by simp⟩)
      fun y _ ↦ ?_
    by_cases hy : (y : ℝ) ≤ 1
    · exact ⟨y, hy, by simp⟩
    · refine ⟨⟨1, by norm_num⟩, by norm_num [A], ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [y.2.2]
  · have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
    let p₂ : Set.Icc (0 : ℝ) 2 := ⟨2, by norm_num⟩
    have hinf : (1 : ℝ) ≤ Metric.infDist p₂ A := by
      rw [Metric.le_infDist hA]
      intro a ha
      have hpa : (p₂ : ℝ) - (a : ℝ) ≥ 1 := by dsimp [p₂]; linarith [show (a : ℝ) ≤ 1 from ha]
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]
      exact hpa
    rw [Metric.hausdorffEDist_comm] at hfin
    rw [Metric.hausdorffDist_comm]
    exact hinf.trans (Metric.infDist_le_hausdorffDist_of_mem (Set.mem_univ p₂) hfin)

end BenchmarkExamples

end Papers.arxiv_2412_02020
