module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, Stéphane Mussard, Paola
   Ravelojaona, "Kolm-Pollack Form, Translation Homotheticity and Tropical Limit of Production
   Technologies", arXiv:2408.08130, https://arxiv.org/abs/2408.08130. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Non-Parametric Production Model and Distance Functions

Formalizes Section 2 (§2.1–§2.2) and the translation distance definitions of §4.1 from
Walter Briec, Stéphane Mussard, and Paola Ravelojaona, *Kolm-Pollack Form, Translation
Homotheticity and Tropical Limit of Production Technologies* (`arXiv:2408.08130`, CC BY 4.0).

## Main declarations

- `nonnegOrthant`, `posOrthant`, `freeDisposalCone`: orthants in $\mathbb{R}^d$ and free
  disposal cone $K = \mathbb{R}_+^m \times (-\mathbb{R}_+^n)$ with closedness and convexity APIs.
- `inputCorr`, `outputCorr`, `outputCorrImage`: input correspondence $L(y)$, output
  correspondence $P(x)$, and set-image correspondence $P(S)$.
- `IsClosedTech`, `IsBoundedTech`, `IsStronglyDisposable`, `IsProductionTech`,
  `IsGraphTransHomothetic`: Shephard axioms T1–T3, technology class $\mathcal{T}$, and T4.
- `deaVRSTech`, `deaCRSTech`, `fdhTech`: VRS DEA, CRS DEA, and FDH production sets
  $T_V(A)$, $T_C(A)$, $T_F(A)$, with `deaVRSTech_eq_convexHull_add_cone`, inclusion chain
  $T_F(A) \subseteq T_V(A) \subseteq T_C(A)$, `IsProductionTech` instances, and 2D witnesses.
- `farrellInput`, `farrellOutput`, `transInput`, `transOutput`: Farrell efficiency scores
  (`ENNReal`) and translation distance functions (`EReal`), with monotonicity, nonnegativity,
  finiteness, attainment, and translation homotheticity theorems.

## Source correspondence

- §2.1: `nonnegOrthant`, `posOrthant`, `freeDisposalCone`, `inputCorr`, `outputCorr`,
  `outputCorrImage`, `IsClosedTech`, `IsBoundedTech`, `IsStronglyDisposable`, `IsProductionTech`.
- §2.2: `deaVRSTech`, `deaVRSTech_eq_convexHull_add_cone`, `deaCRSTech`, `fdhTech`,
  `farrellInput`, `farrellOutput`.
- §4.1: `transInput`, `transOutput`, `IsGraphTransHomothetic`, topical translation homotheticity.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2408_08130

section OrthantsAndCone

/-- The nonnegative orthant $\mathbb{R}_+^d = \{z \in \mathbb{R}^d : \forall i, 0 \le z_i\}$. -/
def nonnegOrthant (d : ℕ) : Set (Fin d → ℝ) := {z | ∀ i, 0 ≤ z i}
theorem nonnegOrthant_def (d : ℕ) : nonnegOrthant d = {z | ∀ i, 0 ≤ z i} := rfl
@[simp, grind =] theorem mem_nonnegOrthant_iff {d : ℕ} {z : Fin d → ℝ} :
    z ∈ nonnegOrthant d ↔ ∀ i, 0 ≤ z i := Iff.rfl
theorem isClosed_nonnegOrthant (d : ℕ) : IsClosed (nonnegOrthant d) := by
  have h : nonnegOrthant d = ⋂ i : Fin d, {z : Fin d → ℝ | 0 ≤ z i} := by ext z; simp
  rw [h]; exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
theorem convex_nonnegOrthant (d : ℕ) : Convex ℝ (nonnegOrthant d) :=
  fun _ hx _ hy _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
theorem smul_mem_nonnegOrthant {d : ℕ} {c : ℝ} {x : Fin d → ℝ}
    (hc : 0 ≤ c) (hx : x ∈ nonnegOrthant d) : c • x ∈ nonnegOrthant d :=
  fun i ↦ mul_nonneg hc (hx i)

/-- The strictly positive orthant
$\mathbb{R}_{++}^d = \{z \in \mathbb{R}^d : \forall i, 0 < z_i\}$. -/
def posOrthant (d : ℕ) : Set (Fin d → ℝ) := {z | ∀ i, 0 < z i}
theorem posOrthant_def (d : ℕ) : posOrthant d = {z | ∀ i, 0 < z i} := rfl
@[simp, grind =] theorem mem_posOrthant_iff {d : ℕ} {z : Fin d → ℝ} :
    z ∈ posOrthant d ↔ ∀ i, 0 < z i := Iff.rfl
theorem posOrthant_subset_nonnegOrthant (d : ℕ) : posOrthant d ⊆ nonnegOrthant d :=
  fun _ hz i ↦ (hz i).le
theorem isOpen_posOrthant (d : ℕ) : IsOpen (posOrthant d) := by
  have h : posOrthant d = ⋂ i : Fin d, {z : Fin d → ℝ | 0 < z i} := by ext z; simp
  rw [h]; exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
theorem convex_posOrthant (d : ℕ) : Convex ℝ (posOrthant d) := by
  intro x hx y hy a b ha hb hab i
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [zero_add] at hab; simpa [hab] using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)

/-- The free disposal cone $K = \mathbb{R}_+^m \times (-\mathbb{R}_+^n)$. -/
def freeDisposalCone (m n : ℕ) : Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ j, p.2 j ≤ 0)}
theorem freeDisposalCone_def (m n : ℕ) :
    freeDisposalCone m n = {p | (∀ i, 0 ≤ p.1 i) ∧ (∀ j, p.2 j ≤ 0)} := rfl
@[simp, grind =] theorem mem_freeDisposalCone_iff {m n : ℕ} {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ freeDisposalCone m n ↔ (∀ i, 0 ≤ p.1 i) ∧ (∀ j, p.2 j ≤ 0) := Iff.rfl
theorem isClosed_freeDisposalCone (m n : ℕ) : IsClosed (freeDisposalCone m n) := by
  have h : freeDisposalCone m n =
      (nonnegOrthant m) ×ˢ (⋂ j : Fin n, {y : Fin n → ℝ | y j ≤ 0}) := by ext p; simp
  rw [h]
  exact (isClosed_nonnegOrthant m).prod
    (isClosed_iInter fun j ↦ isClosed_le (continuous_apply j) continuous_const)
theorem convex_freeDisposalCone (m n : ℕ) : Convex ℝ (freeDisposalCone m n) := by
  intro p hp q hq a b ha hb _
  exact ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)),
    fun j ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hp.2 j))
      (mul_nonpos_of_nonneg_of_nonpos hb (hq.2 j))⟩
theorem zero_mem_freeDisposalCone (m n : ℕ) :
    (0 : (Fin m → ℝ) × (Fin n → ℝ)) ∈ freeDisposalCone m n := ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
theorem add_mem_freeDisposalCone {m n : ℕ} {p q : (Fin m → ℝ) × (Fin n → ℝ)}
    (hp : p ∈ freeDisposalCone m n) (hq : q ∈ freeDisposalCone m n) :
    p + q ∈ freeDisposalCone m n :=
  ⟨fun i ↦ add_nonneg (hp.1 i) (hq.1 i), fun j ↦ add_nonpos (hp.2 j) (hq.2 j)⟩

end OrthantsAndCone

section Correspondences

/-- The input correspondence $L(y) = \{x \in \mathbb{R}^m : (x, y) \in T\}$. -/
def inputCorr {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (y : Fin n → ℝ) : Set (Fin m → ℝ) := {x | (x, y) ∈ T}
theorem inputCorr_def {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) (y : Fin n → ℝ) :
    inputCorr T y = {x | (x, y) ∈ T} := rfl
@[simp, grind =] theorem mem_inputCorr_iff {m n : ℕ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    {x : Fin m → ℝ} {y : Fin n → ℝ} : x ∈ inputCorr T y ↔ (x, y) ∈ T := Iff.rfl

/-- The output correspondence $P(x) = \{y \in \mathbb{R}^n : (x, y) \in T\}$. -/
def outputCorr {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (x : Fin m → ℝ) : Set (Fin n → ℝ) := {y | (x, y) ∈ T}
theorem outputCorr_def {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) (x : Fin m → ℝ) :
    outputCorr T x = {y | (x, y) ∈ T} := rfl
@[simp, grind =] theorem mem_outputCorr_iff {m n : ℕ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    {x : Fin m → ℝ} {y : Fin n → ℝ} : y ∈ outputCorr T x ↔ (x, y) ∈ T := Iff.rfl
theorem mem_inputCorr_iff_mem_outputCorr {m n : ℕ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    {x : Fin m → ℝ} {y : Fin n → ℝ} : x ∈ inputCorr T y ↔ y ∈ outputCorr T x := Iff.rfl

/-- Image of $S \subseteq \mathbb{R}^m$ under $P$, $P(S) = \bigcup_{x \in S} P(x)$. -/
def outputCorrImage {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (S : Set (Fin m → ℝ)) : Set (Fin n → ℝ) := ⋃ x ∈ S, outputCorr T x
theorem outputCorrImage_def {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (S : Set (Fin m → ℝ)) : outputCorrImage T S = ⋃ x ∈ S, outputCorr T x := rfl
@[simp, grind =] theorem mem_outputCorrImage_iff {m n : ℕ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    {S : Set (Fin m → ℝ)} {y : Fin n → ℝ} :
    y ∈ outputCorrImage T S ↔ ∃ x ∈ S, (x, y) ∈ T := by simp [outputCorrImage]

end Correspondences

section TechnologyAxioms

/-- Axiom T1: $T$ is a closed subset of $\mathbb{R}^m \times \mathbb{R}^n$. -/
def IsClosedTech {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : Prop := IsClosed T
theorem isClosedTech_def {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    IsClosedTech T = IsClosed T := rfl

/-- Axiom T2: for any $z \in T$, $(z - K) \cap T$ is bounded. -/
def IsBoundedTech {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ z ∈ T, Bornology.IsBounded {w ∈ T | z - w ∈ freeDisposalCone m n}
theorem isBoundedTech_def {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    IsBoundedTech T = ∀ z ∈ T, Bornology.IsBounded {w ∈ T | z - w ∈ freeDisposalCone m n} := rfl

/-- Axiom T3: $T$ is strongly disposable, $T = (T + K) \cap (\mathbb{R}_+^m \times
\mathbb{R}_+^n)$. -/
def IsStronglyDisposable {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : Prop :=
  T = {z | ∃ t ∈ T, ∃ k ∈ freeDisposalCone m n, z = t + k} ∩
    (nonnegOrthant m ×ˢ nonnegOrthant n)
theorem isStronglyDisposable_def {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    IsStronglyDisposable T = (T = {z | ∃ t ∈ T, ∃ k ∈ freeDisposalCone m n, z = t + k} ∩
      (nonnegOrthant m ×ˢ nonnegOrthant n)) := rfl
theorem isStronglyDisposable_iff_add {m n : ℕ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} :
    IsStronglyDisposable T ↔
      T = (T + freeDisposalCone m n) ∩ (nonnegOrthant m ×ˢ nonnegOrthant n) := by
  have h : {z | ∃ t ∈ T, ∃ k ∈ freeDisposalCone m n, z = t + k} = T + freeDisposalCone m n := by
    ext z; simp [Set.mem_add]; tauto
  rw [IsStronglyDisposable, h]
theorem IsStronglyDisposable.subset_nonnegOrthant {m n : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hT : IsStronglyDisposable T) :
    T ⊆ nonnegOrthant m ×ˢ nonnegOrthant n := fun z hz ↦ by rw [hT] at hz; exact hz.2
theorem IsStronglyDisposable.mono_mem {m n : ℕ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    (hT : IsStronglyDisposable T) {x x' : Fin m → ℝ} {y y' : Fin n → ℝ}
    (hmem : (x, y) ∈ T) (hx' : x' ∈ nonnegOrthant m) (hy' : y' ∈ nonnegOrthant n)
    (hx : ∀ i, x i ≤ x' i) (hy : ∀ j, y' j ≤ y j) : (x', y') ∈ T := by
  rw [hT]
  refine ⟨⟨(x, y), hmem, (x' - x, y' - y), ⟨fun i ↦ sub_nonneg.mpr (hx i), fun j ↦
    sub_nonpos.mpr (hy j)⟩, ?_⟩, ⟨hx', hy'⟩⟩
  ext i <;> simp

/-- Production technology class $\mathcal{T}$: subsets of $\mathbb{R}_+^m \times \mathbb{R}_+^n$
satisfying axioms T1 (closedness), T2 (boundedness), and T3 (strong disposability). -/
class IsProductionTech {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : Prop where
  subset_nonnegOrthant : T ⊆ nonnegOrthant m ×ˢ nonnegOrthant n
  isClosed : IsClosedTech T
  isBounded : IsBoundedTech T
  isStronglyDisposable : IsStronglyDisposable T

theorem IsProductionTech.mono_mem {m n : ℕ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    [hT : IsProductionTech T] {x x' : Fin m → ℝ} {y y' : Fin n → ℝ}
    (hmem : (x, y) ∈ T) (hx' : x' ∈ nonnegOrthant m) (hy' : y' ∈ nonnegOrthant n)
    (hx : ∀ i, x i ≤ x' i) (hy : ∀ j, y' j ≤ y j) : (x', y') ∈ T :=
  hT.isStronglyDisposable.mono_mem hmem hx' hy' hx hy

theorem IsProductionTech.isBounded_outputCorr {m n : ℕ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    [hT : IsProductionTech T] (x : Fin m → ℝ) : Bornology.IsBounded (outputCorr T x) := by
  by_cases hne : (outputCorr T x).Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have hnn := hT.subset_nonnegOrthant hy₀
    have hzero : (x, (0 : Fin n → ℝ)) ∈ T :=
      hT.mono_mem hy₀ hnn.1 (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) fun j ↦ hnn.2 j
    refine (hT.isBounded (x, 0) hzero).image_snd.subset fun y hy ↦
      ⟨(x, y), ⟨hy, ⟨fun _ ↦ by simp, fun j ↦ ?_⟩⟩, rfl⟩
    simpa using (hT.subset_nonnegOrthant hy).2 j
  · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact Bornology.isBounded_empty

/-- Axiom T4 (Graph translation homotheticity): for all $\delta \in \mathbb{R}$, if $(x, y) \in T$
and $(x + \delta \mathbf{1}_m, y + \delta \mathbf{1}_n) \ge 0$, then $(x + \delta \mathbf{1}_m,
y + \delta \mathbf{1}_n) \in T$. -/
def IsGraphTransHomothetic {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ (δ : ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ), (x, y) ∈ T →
    (fun i ↦ x i + δ) ∈ nonnegOrthant m → (fun j ↦ y j + δ) ∈ nonnegOrthant n →
    ((fun i ↦ x i + δ), (fun j ↦ y j + δ)) ∈ T
theorem isGraphTransHomothetic_def {m n : ℕ} (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    IsGraphTransHomothetic T = (∀ (δ : ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ), (x, y) ∈ T →
      (fun i ↦ x i + δ) ∈ nonnegOrthant m → (fun j ↦ y j + δ) ∈ nonnegOrthant n →
      ((fun i ↦ x i + δ), (fun j ↦ y j + δ)) ∈ T) := rfl

end TechnologyAxioms

section NonParametricHulls

private lemma isStronglyDisposable_add_cone_inter {m n : ℕ}
    (C : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    IsStronglyDisposable ((C + freeDisposalCone m n) ∩
      (nonnegOrthant m ×ˢ nonnegOrthant n)) := by
  rw [isStronglyDisposable_iff_add]; ext z; simp only [Set.mem_inter_iff, Set.mem_add]
  constructor
  · rintro ⟨⟨q, hq, k, hk, rfl⟩, hz⟩
    exact ⟨⟨q + k, ⟨⟨q, hq, k, hk, rfl⟩, hz⟩, 0, zero_mem_freeDisposalCone m n, add_zero _⟩, hz⟩
  · rintro ⟨⟨_, ⟨⟨q, hq, k₁, hk₁, rfl⟩, _⟩, k₂, hk₂, rfl⟩, hz⟩
    exact ⟨⟨q, hq, k₁ + k₂, add_mem_freeDisposalCone hk₁ hk₂, by abel⟩, hz⟩

private lemma dist_pi_zero_le_of_nonneg {d : ℕ} {v : Fin d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i, 0 ≤ v i) (hle : ∀ i, v i ≤ C) : dist v 0 ≤ C :=
  (dist_pi_le_iff hC).2 fun i ↦ by
    rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hv i)]; exact hle i

/-- Non-parametric VRS DEA technology $T_V(A)$ generated by observed vectors
$A : \mathrm{Fin}\,l \to \mathbb{R}^m \times \mathbb{R}^n$. -/
def deaVRSTech {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
    ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧ (∑ k, t k = 1) ∧
      (∀ i, ∑ k, t k * (A k).1 i ≤ p.1 i) ∧ (∀ j, p.2 j ≤ ∑ k, t k * (A k).2 j)}
theorem deaVRSTech_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    deaVRSTech A = {p | p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧ (∑ k, t k = 1) ∧
        (∀ i, ∑ k, t k * (A k).1 i ≤ p.1 i) ∧ (∀ j, p.2 j ≤ ∑ k, t k * (A k).2 j)} := rfl
theorem mem_deaVRSTech_iff {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ deaVRSTech A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧ (∑ k, t k = 1) ∧
        (∀ i, ∑ k, t k * (A k).1 i ≤ p.1 i) ∧ (∀ j, p.2 j ≤ ∑ k, t k * (A k).2 j) := Iff.rfl

private theorem mem_convexHull_range_iff {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Fin l → E) (q : E) :
    q ∈ convexHull ℝ (Set.range A) ↔
      ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧ (∑ k, t k = 1) ∧ q = ∑ k, t k • A k := by
  constructor
  · intro hq
    let S : Set E := {z | ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧ (∑ k, t k = 1) ∧ z = ∑ k, t k • A k}
    have hS_conv : Convex ℝ S := by
      rintro z₁ ⟨t₁, ht₁, hs₁, rfl⟩ z₂ ⟨t₂, ht₂, hs₂, rfl⟩ a b ha hb hab
      refine ⟨fun k ↦ a * t₁ k + b * t₂ k,
        fun k ↦ add_nonneg (mul_nonneg ha (ht₁ k)) (mul_nonneg hb (ht₂ k)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs₁, hs₂, mul_one, hab]
      · simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, add_smul]
    have hrange : Set.range A ⊆ S := by
      rintro z ⟨k, rfl⟩; classical
      refine ⟨Pi.single k 1, fun j ↦ ?_, by simp, by simp⟩
      by_cases hjk : j = k <;> simp [hjk]
    exact convexHull_min hrange hS_conv hq
  · rintro ⟨t, ht, hsum, rfl⟩
    have hcm : Finset.univ.centerMass t A ∈ convexHull ℝ (Set.range A) :=
      Finset.univ.centerMass_mem_convexHull (fun k _ ↦ ht k) (by simp [hsum])
        (fun k _ ↦ Set.mem_range_self k)
    simpa [Finset.centerMass, hsum] using hcm

theorem deaVRSTech_eq_convexHull_add_cone {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    deaVRSTech A =
      (convexHull ℝ (Set.range A) + freeDisposalCone m n) ∩
        (nonnegOrthant m ×ˢ nonnegOrthant n) := by
  ext ⟨x, y⟩
  simp only [mem_deaVRSTech_iff, Set.mem_inter_iff, Set.mem_add, Set.mem_prod,
    mem_freeDisposalCone_iff, mem_convexHull_range_iff]
  constructor
  · rintro ⟨hx, hy, t, ht, hsum, hle, hge⟩
    refine ⟨⟨∑ k, t k • A k, ⟨t, ht, hsum, rfl⟩,
      (x - (∑ k, t k • A k).1, y - (∑ k, t k • A k).2), ⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩,
      ⟨hx, hy⟩⟩
    · simp only [Pi.sub_apply, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, sub_nonneg]; exact hle i
    · simp only [Pi.sub_apply, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, sub_nonpos]; exact hge j
    · ext i <;> simp
  · rintro ⟨⟨q, ⟨t, ht, hsum, rfl⟩, k, hk, heq⟩, hx, hy⟩
    refine ⟨hx, hy, t, ht, hsum, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h1 := congr_fun (congr_arg Prod.fst heq) i
      simp only [Prod.fst_add, Pi.add_apply, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at h1; linarith [hk.1 i]
    · have h2 := congr_fun (congr_arg Prod.snd heq) j
      simp only [Prod.snd_add, Pi.add_apply, Prod.snd_sum, Prod.smul_snd, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at h2; linarith [hk.2 j]

theorem convex_deaVRSTech {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Convex ℝ (deaVRSTech A) := by
  rw [deaVRSTech_eq_convexHull_add_cone]
  exact ((convex_convexHull ℝ _).add (convex_freeDisposalCone m n)).inter
    ((convex_nonnegOrthant m).prod (convex_nonnegOrthant n))

theorem range_subset_deaVRSTech {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) :
    Set.range A ⊆ deaVRSTech A := by
  rintro p ⟨k, rfl⟩; rw [deaVRSTech_eq_convexHull_add_cone]
  exact ⟨⟨A k, subset_convexHull ℝ (Set.range A) ⟨k, rfl⟩, 0,
    zero_mem_freeDisposalCone m n, add_zero _⟩, hA k⟩

instance instIsProductionTechDeaVRSTech {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    IsProductionTech (deaVRSTech A) where
  subset_nonnegOrthant _ hz := ⟨hz.1, hz.2.1⟩
  isClosed := by
    rw [deaVRSTech_eq_convexHull_add_cone]
    exact ((isClosed_freeDisposalCone m n).add_left_of_isCompact
      ((Set.finite_range A).isCompact_convexHull ℝ)).inter
      ((isClosed_nonnegOrthant m).prod (isClosed_nonnegOrthant n))
  isBounded := by
    rintro z _
    let B : ℝ := ∑ k : Fin l, ∑ j : Fin n, |(A k).2 j|
    let R : ℝ := max (dist z.1 0) B
    have hR_nn : 0 ≤ R := le_trans dist_nonneg (le_max_left _ _)
    refine (Metric.isBounded_closedBall (x := (0 : (Fin m → ℝ) × (Fin n → ℝ)))
      (r := R)).subset fun w ⟨hw, hzw⟩ ↦ ?_
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    refine ⟨dist_pi_zero_le_of_nonneg hR_nn hw.1 fun i ↦ ?_,
      dist_pi_zero_le_of_nonneg hR_nn hw.2.1 fun j ↦ ?_⟩
    · have hdz : |z.1 i| ≤ dist z.1 0 := by simpa [Real.dist_eq] using dist_le_pi_dist z.1 0 i
      exact (sub_nonneg.mp (hzw.1 i)).trans ((le_abs_self _).trans (hdz.trans (le_max_left _ _)))
    · obtain ⟨_, _, t, ht, hsum, _, hge⟩ := hw
      refine (hge j).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans (le_max_right _ _))
      have htk : t k ≤ 1 := by
        have := Finset.single_le_sum (f := t) (fun k' _ ↦ ht k') (Finset.mem_univ k); linarith
      have hcomp : (A k).2 j ≤ ∑ j' : Fin n, |(A k).2 j'| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun j' ↦ |(A k).2 j'|)
          (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j))
      have hsnn : 0 ≤ ∑ j' : Fin n, |(A k).2 j'| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      exact (mul_le_mul_of_nonneg_left hcomp (ht k)).trans (by nlinarith)
  isStronglyDisposable := by
    rw [deaVRSTech_eq_convexHull_add_cone]; exact isStronglyDisposable_add_cone_inter _

/-- Non-parametric CRS DEA technology $T_C(A)$ generated by observed vectors
$A : \mathrm{Fin}\,l \to \mathbb{R}^m \times \mathbb{R}^n$. -/
def deaCRSTech {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  {p | p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
    ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧
      (∀ i, ∑ k, t k * (A k).1 i ≤ p.1 i) ∧ (∀ j, p.2 j ≤ ∑ k, t k * (A k).2 j)}
theorem deaCRSTech_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    deaCRSTech A = {p | p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧
        (∀ i, ∑ k, t k * (A k).1 i ≤ p.1 i) ∧ (∀ j, p.2 j ≤ ∑ k, t k * (A k).2 j)} := rfl
theorem mem_deaCRSTech_iff {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ deaCRSTech A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ t : Fin l → ℝ, (∀ k, 0 ≤ t k) ∧
        (∀ i, ∑ k, t k * (A k).1 i ≤ p.1 i) ∧ (∀ j, p.2 j ≤ ∑ k, t k * (A k).2 j) := Iff.rfl

theorem deaVRSTech_subset_deaCRSTech {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : deaVRSTech A ⊆ deaCRSTech A :=
  fun _ ⟨hp1, hp2, t, ht, _, hle, hge⟩ ↦ ⟨hp1, hp2, t, ht, hle, hge⟩

theorem convex_deaCRSTech {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Convex ℝ (deaCRSTech A) := by
  rintro p ⟨hp1, hp2, t₁, ht₁, hle₁, hge₁⟩ q ⟨hq1, hq2, t₂, ht₂, hle₂, hge₂⟩ a b ha hb hab
  refine ⟨convex_nonnegOrthant m hp1 hq1 ha hb hab, convex_nonnegOrthant n hp2 hq2 ha hb hab,
    fun k ↦ a * t₁ k + b * t₂ k, fun k ↦ add_nonneg (mul_nonneg ha (ht₁ k)) (mul_nonneg hb (ht₂ k)),
    fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hle₁ i) ha) (mul_le_mul_of_nonneg_left (hle₂ i) hb)
  · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hge₁ j) ha) (mul_le_mul_of_nonneg_left (hge₂ j) hb)

theorem smul_mem_deaCRSTech {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {c : ℝ} {p : (Fin m → ℝ) × (Fin n → ℝ)} (hc : 0 ≤ c) (hp : p ∈ deaCRSTech A) :
    c • p ∈ deaCRSTech A := by
  rcases hp with ⟨hp1, hp2, t, ht, hle, hge⟩
  refine ⟨smul_mem_nonnegOrthant hc hp1, smul_mem_nonnegOrthant hc hp2, fun k ↦ c * t k,
    fun k ↦ mul_nonneg hc (ht k), fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [mul_assoc, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left (hle i) hc
  · simpa [mul_assoc, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left (hge j) hc

theorem isStronglyDisposable_deaCRSTech {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsStronglyDisposable (deaCRSTech A) := by
  rw [isStronglyDisposable_iff_add]; ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, Set.mem_add, Set.mem_prod, mem_freeDisposalCone_iff]
  constructor
  · intro hp; exact ⟨⟨(x, y), hp, 0, zero_mem_freeDisposalCone m n, add_zero _⟩, ⟨hp.1, hp.2.1⟩⟩
  · rintro ⟨⟨⟨tx, ty⟩, ⟨_, _, t, ht, hle, hge⟩, ⟨kx, ky⟩, ⟨hkx, hky⟩, heq⟩, hx, hy⟩
    refine ⟨hx, hy, t, ht, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h1 := congr_fun (congr_arg Prod.fst heq) i
      simp only [Prod.fst_add, Pi.add_apply] at h1; linarith [hkx i, hle i]
    · have h2 := congr_fun (congr_arg Prod.snd heq) j
      simp only [Prod.snd_add, Pi.add_apply] at h2; linarith [hky j, hge j]

theorem range_subset_deaCRSTech {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) :
    Set.range A ⊆ deaCRSTech A :=
  (range_subset_deaVRSTech A hA).trans (deaVRSTech_subset_deaCRSTech A)

/-- Non-parametric Free Disposal Hull (FDH) technology $T_F(A) = (A + K) \cap (\mathbb{R}_+^m
\times \mathbb{R}_+^n)$. -/
def fdhTech {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    Set ((Fin m → ℝ) × (Fin n → ℝ)) :=
  (Set.range A + freeDisposalCone m n) ∩ (nonnegOrthant m ×ˢ nonnegOrthant n)
theorem fdhTech_def {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) :
    fdhTech A = (Set.range A + freeDisposalCone m n) ∩
      (nonnegOrthant m ×ˢ nonnegOrthant n) := rfl

theorem mem_fdhTech_iff {l m n : ℕ} {A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)}
    {p : (Fin m → ℝ) × (Fin n → ℝ)} :
    p ∈ fdhTech A ↔ p.1 ∈ nonnegOrthant m ∧ p.2 ∈ nonnegOrthant n ∧
      ∃ k : Fin l, (∀ i, (A k).1 i ≤ p.1 i) ∧ (∀ j, p.2 j ≤ (A k).2 j) := by
  simp only [fdhTech, Set.mem_inter_iff, Set.mem_add, Set.mem_prod,
    mem_freeDisposalCone_iff, Set.mem_range]
  constructor
  · rintro ⟨⟨_, ⟨k, rfl⟩, ⟨kx, ky⟩, ⟨hkx, hky⟩, heq⟩, hp1, hp2⟩
    refine ⟨hp1, hp2, k, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h1 := congr_fun (congr_arg Prod.fst heq) i
      simp only [Prod.fst_add, Pi.add_apply] at h1; linarith [hkx i]
    · have h2 := congr_fun (congr_arg Prod.snd heq) j
      simp only [Prod.snd_add, Pi.add_apply] at h2; linarith [hky j]
  · rintro ⟨hp1, hp2, k, hle, hge⟩
    refine ⟨⟨A k, ⟨k, rfl⟩, (p.1 - (A k).1, p.2 - (A k).2),
      ⟨fun i ↦ sub_nonneg.mpr (hle i), fun j ↦ sub_nonpos.mpr (hge j)⟩, ?_⟩, ⟨hp1, hp2⟩⟩
    ext i <;> simp

theorem fdhTech_subset_deaVRSTech {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : fdhTech A ⊆ deaVRSTech A := by
  intro p hp; rw [fdhTech] at hp; rw [deaVRSTech_eq_convexHull_add_cone]
  exact ⟨Set.add_subset_add_right (subset_convexHull ℝ (Set.range A)) hp.1, hp.2⟩

theorem range_subset_fdhTech {l m n : ℕ} (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ))
    (hA : ∀ k, (A k).1 ∈ nonnegOrthant m ∧ (A k).2 ∈ nonnegOrthant n) :
    Set.range A ⊆ fdhTech A := by
  rintro p ⟨k, rfl⟩
  exact ⟨⟨A k, ⟨k, rfl⟩, 0, zero_mem_freeDisposalCone m n, add_zero _⟩, hA k⟩

instance instIsProductionTechFdhTech {l m n : ℕ}
    (A : Fin l → (Fin m → ℝ) × (Fin n → ℝ)) : IsProductionTech (fdhTech A) where
  subset_nonnegOrthant _ hz := hz.2
  isClosed := ((isClosed_freeDisposalCone m n).add_left_of_isCompact
    (Set.finite_range A).isCompact).inter
    ((isClosed_nonnegOrthant m).prod (isClosed_nonnegOrthant n))
  isBounded := by
    intro z _
    let B : ℝ := ∑ k : Fin l, ∑ j : Fin n, |(A k).2 j|
    let R : ℝ := max (dist z.1 0) B
    have hR_nn : 0 ≤ R := le_trans dist_nonneg (le_max_left _ _)
    refine (Metric.isBounded_closedBall (x := (0 : (Fin m → ℝ) × (Fin n → ℝ)))
      (r := R)).subset fun w ⟨hw, hzw⟩ ↦ ?_
    rw [mem_fdhTech_iff] at hw; rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    refine ⟨dist_pi_zero_le_of_nonneg hR_nn hw.1 fun i ↦ ?_,
      dist_pi_zero_le_of_nonneg hR_nn hw.2.1 fun j ↦ ?_⟩
    · have hdz : |z.1 i| ≤ dist z.1 0 := by simpa [Real.dist_eq] using dist_le_pi_dist z.1 0 i
      exact (sub_nonneg.mp (hzw.1 i)).trans ((le_abs_self _).trans (hdz.trans (le_max_left _ _)))
    · obtain ⟨_, _, k, _, hge⟩ := hw
      refine (hge j).trans ?_
      have hk : (A k).2 j ≤ ∑ j' : Fin n, |(A k).2 j'| :=
        (le_abs_self _).trans (Finset.single_le_sum (f := fun j' ↦ |(A k).2 j'|)
          (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j))
      have hB : (∑ j' : Fin n, |(A k).2 j'|) ≤ B :=
        Finset.single_le_sum (f := fun k' ↦ ∑ j' : Fin n, |(A k').2 j'|)
          (fun k' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg _) (Finset.mem_univ k)
      exact (hk.trans hB).trans (le_max_right _ _)
  isStronglyDisposable := isStronglyDisposable_add_cone_inter _

section ConcreteWitnesses

/-- Concrete 2D non-degenerate dataset of three firms in $\mathbb{R}_+^1 \times \mathbb{R}_+^1$:
$(1, 1)$, $(2, 3)$, and $(4, 4)$. -/
def sampleData2D : Fin 3 → (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  ![(![1], ![1]), (![2], ![3]), (![4], ![4])]

theorem sampleData2D_nonneg :
    ∀ k, (sampleData2D k).1 ∈ nonnegOrthant 1 ∧ (sampleData2D k).2 ∈ nonnegOrthant 1 := by
  intro k; fin_cases k <;> simp [sampleData2D]

theorem isProductionTech_deaVRSTech_sampleData2D :
    IsProductionTech (deaVRSTech sampleData2D) := inferInstance
theorem isProductionTech_fdhTech_sampleData2D :
    IsProductionTech (fdhTech sampleData2D) := inferInstance

theorem strict_subset_fdh_deaVRS_sampleData2D :
    fdhTech sampleData2D ⊂ deaVRSTech sampleData2D := by
  refine ⟨fdhTech_subset_deaVRSTech sampleData2D, ?_⟩; intro hsub
  have hmem : ((![3 / 2], ![2]) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∈ deaVRSTech sampleData2D := by
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, ![1 / 2, 1 / 2, 0],
      fun k ↦ by fin_cases k <;> norm_num, by simp [Fin.sum_univ_three]; norm_num,
      fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i; simp [sampleData2D, Fin.sum_univ_three]; norm_num)
  have hfdh := hsub hmem; rw [mem_fdhTech_iff] at hfdh
  rcases hfdh with ⟨_, _, k, hle, hge⟩
  have hle0 := hle 0; have hge0 := hge 0
  fin_cases k <;> simp [sampleData2D] at hle0 hge0 <;> linarith

theorem strict_subset_deaVRS_deaCRS_sampleData2D :
    deaVRSTech sampleData2D ⊂ deaCRSTech sampleData2D := by
  refine ⟨deaVRSTech_subset_deaCRSTech sampleData2D, ?_⟩; intro hsub
  have hmem : ((![4], ![6]) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∈ deaCRSTech sampleData2D := by
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, ![0, 2, 0],
      fun k ↦ by fin_cases k <;> norm_num, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i; simp [sampleData2D, Fin.sum_univ_three]; norm_num
    · fin_cases j; simp [sampleData2D, Fin.sum_univ_three]; norm_num
  have hvrs := hsub hmem; rw [mem_deaVRSTech_iff] at hvrs
  rcases hvrs with ⟨_, _, t, ht, hsum, _, hge⟩; have hge0 := hge 0
  simp only [sampleData2D, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hge0 hsum
  linarith [ht 0, ht 1, ht 2]

/-- Concrete non-degenerate 2D technology $\{(x, y) \in \mathbb{R}_+^1 \times \mathbb{R}_+^1 :
y_0 \le x_0\}$ satisfying both `IsProductionTech` and `IsGraphTransHomothetic`. -/
def unitSlopeTech : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  {p | 0 ≤ p.1 0 ∧ 0 ≤ p.2 0 ∧ p.2 0 ≤ p.1 0}

instance instIsProductionTechUnitSlopeTech : IsProductionTech unitSlopeTech where
  subset_nonnegOrthant _ hp := ⟨fun i ↦ by fin_cases i; exact hp.1,
    fun j ↦ by fin_cases j; exact hp.2.1⟩
  isClosed := by
    have h : unitSlopeTech = {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | 0 ≤ p.1 0} ∩
        {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | 0 ≤ p.2 0} ∩
        {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) | p.2 0 ≤ p.1 0} := by ext p; simp [unitSlopeTech, and_assoc]
    rw [h]
    exact ((isClosed_le continuous_const ((continuous_apply 0).comp continuous_fst)).inter
      (isClosed_le continuous_const ((continuous_apply 0).comp continuous_snd))).inter
      (isClosed_le ((continuous_apply 0).comp continuous_snd)
        ((continuous_apply 0).comp continuous_fst))
  isBounded := by
    rintro z _
    refine (Metric.isBounded_closedBall (x := (0 : (Fin 1 → ℝ) × (Fin 1 → ℝ)))
      (r := dist z.1 0)).subset fun w ⟨hw, hzw⟩ ↦ ?_
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
    have hdz : |z.1 0| ≤ dist z.1 0 := by simpa [Real.dist_eq] using dist_le_pi_dist z.1 0 0
    refine ⟨dist_pi_zero_le_of_nonneg dist_nonneg (fun i ↦ by fin_cases i; exact hw.1)
        fun i ↦ ?_,
      dist_pi_zero_le_of_nonneg dist_nonneg (fun j ↦ by fin_cases j; exact hw.2.1)
        fun j ↦ ?_⟩
    · fin_cases i; exact (sub_nonneg.mp (hzw.1 0)).trans ((le_abs_self _).trans hdz)
    · fin_cases j; exact hw.2.2.trans ((sub_nonneg.mp (hzw.1 0)).trans ((le_abs_self _).trans hdz))
  isStronglyDisposable := by
    rw [isStronglyDisposable_iff_add]; ext ⟨x, y⟩
    simp only [unitSlopeTech, Set.mem_inter_iff, Set.mem_add, Set.mem_prod,
      mem_nonnegOrthant_iff, mem_freeDisposalCone_iff, Fin.forall_fin_one]
    constructor
    · intro hp; exact ⟨⟨(x, y), hp, 0, ⟨le_rfl, le_rfl⟩, add_zero _⟩, hp.1, hp.2.1⟩
    · rintro ⟨⟨⟨tx, ty⟩, htp, ⟨kx, ky⟩, ⟨hkx, hky⟩, heq⟩, hx, hy⟩
      have h1 := congr_fun (congr_arg Prod.fst heq) 0
      have h2 := congr_fun (congr_arg Prod.snd heq) 0
      simp only [Prod.fst_add, Pi.add_apply] at h1; simp only [Prod.snd_add, Pi.add_apply] at h2
      exact ⟨hx, hy, by linarith [htp.2.2]⟩

theorem isGraphTransHomothetic_unitSlopeTech : IsGraphTransHomothetic unitSlopeTech :=
  fun _ _ _ hxy hx hy ↦ ⟨hx 0, hy 0, by linarith [hxy.2.2]⟩

end ConcreteWitnesses

end NonParametricHulls

section DistanceAndEfficiency

/-- The input Farrell efficiency measure
$E_{\mathrm{in}}(x, y, T) = \inf\{\lambda \ge 0 : (\lambda x, y) \in T\}$ valued in `ENNReal`. -/
noncomputable def farrellInput {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : ENNReal :=
  sInf {r : ENNReal | ∃ lam : ℝ, 0 ≤ lam ∧ r = ENNReal.ofReal lam ∧ ((fun i ↦ lam * x i), y) ∈ T}
theorem farrellInput_def {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    farrellInput x y T = sInf {r : ENNReal | ∃ lam : ℝ, 0 ≤ lam ∧
      r = ENNReal.ofReal lam ∧ ((fun i ↦ lam * x i), y) ∈ T} := rfl

theorem farrellInput_le_of_mem {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} {lam : ℝ} (hlam : 0 ≤ lam)
    (hmem : ((fun i ↦ lam * x i), y) ∈ T) : farrellInput x y T ≤ ENNReal.ofReal lam :=
  sInf_le ⟨lam, hlam, rfl, hmem⟩
theorem farrellInput_le_one_of_mem {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hmem : (x, y) ∈ T) : farrellInput x y T ≤ 1 := by
  simpa using farrellInput_le_of_mem zero_le_one (by simpa using hmem)
theorem farrellInput_anti_tech {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    {T₁ T₂ : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hsub : T₁ ⊆ T₂) :
    farrellInput x y T₂ ≤ farrellInput x y T₁ :=
  sInf_le_sInf fun _ ⟨lam, hlam, hr, hmem⟩ ↦ ⟨lam, hlam, hr, hsub hmem⟩

/-- The output Farrell efficiency measure
$E_{\mathrm{out}}(x, y, T) = \sup\{\theta \ge 0 : (x, \theta y) \in T\}$ valued in `ENNReal`. -/
noncomputable def farrellOutput {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : ENNReal :=
  sSup {r : ENNReal | ∃ theta : ℝ, 0 ≤ theta ∧ r = ENNReal.ofReal theta ∧
    (x, (fun j ↦ theta * y j)) ∈ T}
theorem farrellOutput_def {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    farrellOutput x y T = sSup {r : ENNReal | ∃ theta : ℝ, 0 ≤ theta ∧
      r = ENNReal.ofReal theta ∧ (x, (fun j ↦ theta * y j)) ∈ T} := rfl
theorem le_farrellOutput_of_mem {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} {theta : ℝ} (htheta : 0 ≤ theta)
    (hmem : (x, (fun j ↦ theta * y j)) ∈ T) : ENNReal.ofReal theta ≤ farrellOutput x y T :=
  le_sSup ⟨theta, htheta, rfl, hmem⟩
theorem one_le_farrellOutput_of_mem {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hmem : (x, y) ∈ T) : 1 ≤ farrellOutput x y T := by
  simpa using le_farrellOutput_of_mem zero_le_one (by simpa using hmem)
theorem farrellOutput_mono_tech {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    {T₁ T₂ : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hsub : T₁ ⊆ T₂) :
    farrellOutput x y T₁ ≤ farrellOutput x y T₂ :=
  sSup_le_sSup fun _ ⟨theta, htheta, hr, hmem⟩ ↦ ⟨theta, htheta, hr, hsub hmem⟩

private lemma exists_coord_bound_outputCorr {m n : ℕ} (x : Fin m → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) [hT : IsProductionTech T] :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ outputCorr T x, ∀ j, y j ≤ R := by
  obtain ⟨R, hR⟩ := (hT.isBounded_outputCorr x).subset_closedBall (0 : Fin n → ℝ)
  refine ⟨max R 0, le_max_right _ _, fun y hy j ↦ ?_⟩
  have hcomp : dist (y j) 0 ≤ R := (dist_le_pi_dist y 0 j).trans (Metric.mem_closedBall.mp (hR hy))
  rw [Real.dist_eq, sub_zero] at hcomp
  exact (le_abs_self (y j)).trans (hcomp.trans (le_max_left _ _))

theorem farrellOutput_lt_top {m n : ℕ} (x : Fin m → ℝ) {y : Fin n → ℝ}
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) [hT : IsProductionTech T]
    (hy : ∃ j, 0 < y j) : farrellOutput x y T < ⊤ := by
  obtain ⟨j₀, hj₀⟩ := hy; obtain ⟨R, _, hR⟩ := exists_coord_bound_outputCorr x T
  have hle : farrellOutput x y T ≤ ENNReal.ofReal (R / y j₀) := by
    refine sSup_le fun r ⟨theta, _, hr, hmem⟩ ↦ ?_
    rw [hr]; exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hj₀).mpr (hR _ hmem j₀))
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

theorem farrellInput_attained {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hT : IsClosed T)
    (hne : ∃ lam : ℝ, 0 ≤ lam ∧ ((fun i ↦ lam * x i), y) ∈ T) :
    farrellInput x y T ≠ ⊤ ∧ ((fun i ↦ (farrellInput x y T).toReal * x i), y) ∈ T := by
  let S : Set ℝ := {lam : ℝ | 0 ≤ lam ∧ ((fun i ↦ lam * x i), y) ∈ T}
  obtain ⟨lam₀, hlam₀, hmem₀⟩ := hne; have hSbdd : BddBelow S := ⟨0, fun _ hl ↦ hl.1⟩
  have hmap : Continuous (fun lam : ℝ ↦ ((fun i ↦ lam * x i), y)) :=
    (continuous_pi fun i ↦ continuous_id.mul continuous_const).prodMk continuous_const
  have hmem_sInf : sInf S ∈ S := (isClosed_Ici.inter (hT.preimage hmap)).csInf_mem
    ⟨lam₀, hlam₀, hmem₀⟩ hSbdd
  have h_eq : farrellInput x y T = ENNReal.ofReal (sInf S) := le_antisymm
    (farrellInput_le_of_mem hmem_sInf.1 hmem_sInf.2)
    (le_sInf fun _ ⟨lam, hlam, hr, hmem⟩ ↦
      hr ▸ ENNReal.ofReal_le_ofReal (csInf_le hSbdd ⟨hlam, hmem⟩))
  refine ⟨by rw [h_eq]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [h_eq, ENNReal.toReal_ofReal hmem_sInf.1]; exact hmem_sInf.2

theorem farrellOutput_attained {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hT : IsClosed T)
    (hne : ∃ theta : ℝ, 0 ≤ theta ∧ (x, (fun j ↦ theta * y j)) ∈ T)
    (hbdd : BddAbove {theta : ℝ | 0 ≤ theta ∧ (x, (fun j ↦ theta * y j)) ∈ T}) :
    farrellOutput x y T ≠ ⊤ ∧ (x, (fun j ↦ (farrellOutput x y T).toReal * y j)) ∈ T := by
  let S : Set ℝ := {theta : ℝ | 0 ≤ theta ∧ (x, (fun j ↦ theta * y j)) ∈ T}
  obtain ⟨theta₀, htheta₀, hmem₀⟩ := hne
  have hmap : Continuous (fun theta : ℝ ↦ (x, (fun j ↦ theta * y j))) :=
    continuous_const.prodMk (continuous_pi fun j ↦ continuous_id.mul continuous_const)
  have hmem_sSup : sSup S ∈ S := (isClosed_Ici.inter (hT.preimage hmap)).csSup_mem
    ⟨theta₀, htheta₀, hmem₀⟩ hbdd
  have h_eq : farrellOutput x y T = ENNReal.ofReal (sSup S) := le_antisymm
    (sSup_le fun _ ⟨theta, htheta, hr, hmem⟩ ↦
      hr ▸ ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨htheta, hmem⟩))
    (le_farrellOutput_of_mem hmem_sSup.1 hmem_sSup.2)
  refine ⟨by rw [h_eq]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [h_eq, ENNReal.toReal_ofReal hmem_sSup.1]; exact hmem_sSup.2

private theorem ereal_sSup_attained {S : Set ℝ} (hS : IsClosed S) (hne : S.Nonempty)
    (hbdd : BddAbove S) :
    let v : EReal := sSup {d : EReal | ∃ r : ℝ, d = (r : EReal) ∧ r ∈ S}
    v ≠ ⊥ ∧ v ≠ ⊤ ∧ v.toReal ∈ S := by
  intro v; have hmem : sSup S ∈ S := hS.csSup_mem hne hbdd
  have hv : v = ((sSup S : ℝ) : EReal) := le_antisymm
    (sSup_le fun _ ⟨r, hr, hrm⟩ ↦ hr ▸ EReal.coe_le_coe_iff.mpr (le_csSup hbdd hrm))
    (le_sSup ⟨sSup S, rfl, hmem⟩)
  refine ⟨by rw [hv]; exact EReal.coe_ne_bot _, by rw [hv]; exact EReal.coe_ne_top _, ?_⟩
  rw [hv, EReal.toReal_coe]; exact hmem

/-- The input translation distance function
$\mathbb{D}_{\mathrm{in}}(x, y, T) = \sup\{\delta \in \mathbb{R} : (x - \delta \mathbf{1}_m, y)
\in T\}$ valued in `EReal`. -/
noncomputable def transInput {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : EReal :=
  sSup {d : EReal | ∃ delta : ℝ, d = (delta : EReal) ∧ ((fun i ↦ x i - delta), y) ∈ T}
theorem transInput_def {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    transInput x y T = sSup {d : EReal | ∃ delta : ℝ, d = (delta : EReal) ∧
      ((fun i ↦ x i - delta), y) ∈ T} := rfl
theorem le_transInput_of_mem {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} {delta : ℝ}
    (hmem : ((fun i ↦ x i - delta), y) ∈ T) : (delta : EReal) ≤ transInput x y T :=
  le_sSup ⟨delta, rfl, hmem⟩
theorem transInput_nonneg_of_mem {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hmem : (x, y) ∈ T) : 0 ≤ transInput x y T := by
  simpa using le_transInput_of_mem (delta := 0) (by simpa using hmem)
theorem transInput_mono_tech {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    {T₁ T₂ : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hsub : T₁ ⊆ T₂) :
    transInput x y T₁ ≤ transInput x y T₂ :=
  sSup_le_sSup fun _ ⟨delta, hd, hmem⟩ ↦ ⟨delta, hd, hsub hmem⟩
theorem transInput_mono_left {m n : ℕ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    (hT : IsStronglyDisposable T) {x x' : Fin m → ℝ} (y : Fin n → ℝ)
    (hx : ∀ i, x i ≤ x' i) : transInput x y T ≤ transInput x' y T := by
  refine sSup_le fun _ ⟨delta, hd, hmem⟩ ↦ hd ▸ le_transInput_of_mem ?_
  have hnn := hT.subset_nonnegOrthant hmem
  exact hT.mono_mem hmem (fun i ↦ (hnn.1 i).trans (sub_le_sub_right (hx i) delta))
    hnn.2 (fun i ↦ sub_le_sub_right (hx i) delta) (fun _ ↦ le_rfl)
theorem transInput_anti_right {m n : ℕ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    (hT : IsStronglyDisposable T) (x : Fin m → ℝ) {y y' : Fin n → ℝ}
    (hy' : y' ∈ nonnegOrthant n) (hy : ∀ j, y' j ≤ y j) :
    transInput x y T ≤ transInput x y' T := by
  refine sSup_le fun _ ⟨delta, hd, hmem⟩ ↦ hd ▸ le_transInput_of_mem ?_
  exact hT.mono_mem hmem (hT.subset_nonnegOrthant hmem).1 hy' (fun _ ↦ le_rfl) hy
theorem transInput_le_coord {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hT : T ⊆ nonnegOrthant m ×ˢ nonnegOrthant n)
    (i : Fin m) : transInput x y T ≤ (x i : EReal) :=
  sSup_le fun _ ⟨_, hd, hmem⟩ ↦ hd ▸ EReal.coe_le_coe_iff.mpr (sub_nonneg.mp ((hT hmem).1 i))
theorem transInput_lt_top {m n : ℕ} (hm : 1 ≤ m) (x : Fin m → ℝ) (y : Fin n → ℝ)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hT : T ⊆ nonnegOrthant m ×ˢ nonnegOrthant n) :
    transInput x y T < ⊤ := lt_of_le_of_lt (transInput_le_coord x y hT ⟨0, hm⟩) (EReal.coe_lt_top _)
theorem transInput_attained {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hT : IsClosed T)
    (hne : ∃ delta : ℝ, ((fun i ↦ x i - delta), y) ∈ T)
    (hbdd : BddAbove {delta : ℝ | ((fun i ↦ x i - delta), y) ∈ T}) :
    transInput x y T ≠ ⊥ ∧ transInput x y T ≠ ⊤ ∧
      ((fun i ↦ x i - (transInput x y T).toReal), y) ∈ T :=
  ereal_sSup_attained (hT.preimage
    ((continuous_pi fun _ ↦ continuous_const.sub continuous_id).prodMk continuous_const)) hne hbdd
theorem transInput_attained_of_mem {m n : ℕ} (hm : 1 ≤ m) {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} [hT : IsProductionTech T] (hmem : (x, y) ∈ T) :
    transInput x y T ≠ ⊥ ∧ transInput x y T ≠ ⊤ ∧
      ((fun i ↦ x i - (transInput x y T).toReal), y) ∈ T :=
  transInput_attained x y hT.isClosed ⟨0, by simpa using hmem⟩
    ⟨x ⟨0, hm⟩, fun _ hd ↦ sub_nonneg.mp ((hT.subset_nonnegOrthant hd).1 ⟨0, hm⟩)⟩

/-- The output translation distance function
$\mathbb{D}_{\mathrm{out}}(x, y, T) = \sup\{\delta \in \mathbb{R} : (x, y + \delta \mathbf{1}_n)
\in T\}$ valued in `EReal`. -/
noncomputable def transOutput {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) : EReal :=
  sSup {d : EReal | ∃ delta : ℝ, d = (delta : EReal) ∧ (x, (fun j ↦ y j + delta)) ∈ T}
theorem transOutput_def {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) :
    transOutput x y T = sSup {d : EReal | ∃ delta : ℝ, d = (delta : EReal) ∧
      (x, (fun j ↦ y j + delta)) ∈ T} := rfl
theorem le_transOutput_of_mem {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} {delta : ℝ}
    (hmem : (x, (fun j ↦ y j + delta)) ∈ T) : (delta : EReal) ≤ transOutput x y T :=
  le_sSup ⟨delta, rfl, hmem⟩
theorem transOutput_nonneg_of_mem {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hmem : (x, y) ∈ T) : 0 ≤ transOutput x y T := by
  simpa using le_transOutput_of_mem (delta := 0) (by simpa using hmem)
theorem transOutput_mono_tech {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    {T₁ T₂ : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hsub : T₁ ⊆ T₂) :
    transOutput x y T₁ ≤ transOutput x y T₂ :=
  sSup_le_sSup fun _ ⟨delta, hd, hmem⟩ ↦ ⟨delta, hd, hsub hmem⟩
theorem transOutput_mono_left {m n : ℕ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    (hT : IsStronglyDisposable T) {x x' : Fin m → ℝ} (y : Fin n → ℝ)
    (hx : ∀ i, x i ≤ x' i) : transOutput x y T ≤ transOutput x' y T := by
  refine sSup_le fun _ ⟨delta, hd, hmem⟩ ↦ hd ▸ le_transOutput_of_mem ?_
  have hnn := hT.subset_nonnegOrthant hmem
  exact hT.mono_mem hmem (fun i ↦ (hnn.1 i).trans (hx i)) hnn.2 hx (fun _ ↦ le_rfl)
theorem transOutput_anti_right {m n : ℕ} {T : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    (hT : IsStronglyDisposable T) (x : Fin m → ℝ) {y y' : Fin n → ℝ}
    (hmem' : (x, y') ∈ T) (hy : ∀ j, y' j ≤ y j) :
    transOutput x y T ≤ transOutput x y' T := by
  refine sSup_le fun _ ⟨delta, hd, hmem⟩ ↦ hd ▸ ?_
  by_cases hnonneg : 0 ≤ delta
  · refine le_transOutput_of_mem ?_
    have hnn' := hT.subset_nonnegOrthant hmem'
    exact hT.mono_mem hmem (hT.subset_nonnegOrthant hmem).1
      (fun j ↦ add_nonneg (hnn'.2 j) hnonneg) (fun _ ↦ le_rfl) (fun j ↦ by linarith [hy j])
  · push Not at hnonneg
    exact (EReal.coe_le_coe_iff.mpr hnonneg.le).trans (transOutput_nonneg_of_mem hmem')
theorem transOutput_lt_top {m n : ℕ} (hn : 1 ≤ n) (x : Fin m → ℝ) (y : Fin n → ℝ)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} [hT : IsProductionTech T] :
    transOutput x y T < ⊤ := by
  let j₀ : Fin n := ⟨0, hn⟩; obtain ⟨R, _, hR⟩ := exists_coord_bound_outputCorr x T
  have hle : transOutput x y T ≤ ((R - y j₀ : ℝ) : EReal) :=
    sSup_le fun _ ⟨_, hd, hmem⟩ ↦ hd ▸ EReal.coe_le_coe_iff.mpr (by linarith [hR _ hmem j₀])
  exact lt_of_le_of_lt hle (EReal.coe_lt_top _)
theorem transOutput_attained {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hT : IsClosed T)
    (hne : ∃ delta : ℝ, (x, (fun j ↦ y j + delta)) ∈ T)
    (hbdd : BddAbove {delta : ℝ | (x, (fun j ↦ y j + delta)) ∈ T}) :
    transOutput x y T ≠ ⊥ ∧ transOutput x y T ≠ ⊤ ∧
      (x, (fun j ↦ y j + (transOutput x y T).toReal)) ∈ T :=
  ereal_sSup_attained (hT.preimage
    (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_const.add continuous_id))) hne hbdd
theorem transOutput_attained_of_mem {m n : ℕ} (hn : 1 ≤ n) {x : Fin m → ℝ} {y : Fin n → ℝ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} [hT : IsProductionTech T] (hmem : (x, y) ∈ T) :
    transOutput x y T ≠ ⊥ ∧ transOutput x y T ≠ ⊤ ∧
      (x, (fun j ↦ y j + (transOutput x y T).toReal)) ∈ T := by
  obtain ⟨R, _, hR⟩ := exists_coord_bound_outputCorr x T
  exact transOutput_attained x y hT.isClosed ⟨0, by simpa using hmem⟩
    ⟨R - y ⟨0, hn⟩, fun _ hd ↦ by linarith [hR _ hd ⟨0, hn⟩]⟩

private theorem transInput_add_const_le {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) (α : ℝ) :
    transInput (fun i ↦ x i + α) y T ≤ transInput x y T + (α : EReal) := by
  refine sSup_le fun _ ⟨delta, hd, hmem⟩ ↦ hd ▸ ?_
  have hmem' : ((fun i ↦ x i - (delta - α)), y) ∈ T := by convert hmem using 2; ext i; ring
  have hle : ((delta - α : ℝ) : EReal) ≤ transInput x y T := le_transInput_of_mem hmem'
  rw [EReal.coe_sub] at hle
  exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot α))
    (Or.inl (EReal.coe_ne_top α))).mp hle
theorem transInput_add_const {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) (α : ℝ) :
    transInput (fun i ↦ x i + α) y T = transInput x y T + (α : EReal) := by
  refine le_antisymm (transInput_add_const_le x y T α) ?_
  have h1 := transInput_add_const_le (fun i ↦ x i + α) y T (-α)
  have hfun : (fun i ↦ x i + α + -α) = x := by ext i; ring
  rw [hfun, EReal.coe_neg] at h1
  exact EReal.add_le_of_le_sub (by simpa [sub_eq_add_neg] using h1)
private theorem transOutput_add_const_le {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) (α : ℝ) :
    transOutput x (fun j ↦ y j + α) T ≤ transOutput x y T - (α : EReal) := by
  refine sSup_le fun _ ⟨delta, hd, hmem⟩ ↦ hd ▸ ?_
  have hmem' : (x, (fun j ↦ y j + (delta + α))) ∈ T := by convert hmem using 2; ext j; ring
  have hle : ((delta + α : ℝ) : EReal) ≤ transOutput x y T := le_transOutput_of_mem hmem'
  rw [EReal.coe_add] at hle
  exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot α))
    (Or.inl (EReal.coe_ne_top α))).mpr hle
theorem transOutput_add_const {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (T : Set ((Fin m → ℝ) × (Fin n → ℝ))) (α : ℝ) :
    transOutput x (fun j ↦ y j + α) T = transOutput x y T - (α : EReal) := by
  refine le_antisymm (transOutput_add_const_le x y T α) ?_
  have h1 := transOutput_add_const_le x (fun j ↦ y j + α) T (-α)
  have hfun : (fun j ↦ y j + α + -α) = y := by ext j; ring
  rw [hfun, EReal.coe_neg] at h1
  exact EReal.sub_le_of_le_add (by simpa [sub_eq_add_neg] using h1)
theorem transInput_le_transInput_add_of_nonneg {m n : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hGT : IsGraphTransHomothetic T)
    (hT : T ⊆ nonnegOrthant m ×ˢ nonnegOrthant n)
    (x : Fin m → ℝ) (y : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    transInput x y T ≤ transInput (fun i ↦ x i + α) (fun j ↦ y j + α) T := by
  refine sSup_le fun _ ⟨delta, hd, hmem⟩ ↦ hd ▸ ?_
  have hnn := hT hmem
  have hmem' := hGT α (fun i ↦ x i - delta) y hmem
    (fun i ↦ add_nonneg (hnn.1 i) hα) (fun j ↦ add_nonneg (hnn.2 j) hα)
  refine le_transInput_of_mem ?_
  convert hmem' using 2; ext i; ring
theorem transOutput_le_transOutput_add_of_nonneg {m n : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hGT : IsGraphTransHomothetic T)
    (hT : T ⊆ nonnegOrthant m ×ˢ nonnegOrthant n)
    (x : Fin m → ℝ) (y : Fin n → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    transOutput x y T ≤ transOutput (fun i ↦ x i + α) (fun j ↦ y j + α) T := by
  refine sSup_le fun _ ⟨delta, hd, hmem⟩ ↦ hd ▸ ?_
  have hnn := hT hmem
  have hmem' := hGT α x (fun j ↦ y j + delta) hmem
    (fun i ↦ add_nonneg (hnn.1 i) hα) (fun j ↦ add_nonneg (hnn.2 j) hα)
  refine le_transOutput_of_mem ?_
  convert hmem' using 2; ext j; ring
theorem transOutput_add_eq_of_isGraphTransHomothetic {m n : ℕ}
    {T : Set ((Fin m → ℝ) × (Fin n → ℝ))} (hGT : IsGraphTransHomothetic T)
    (hT : T ⊆ nonnegOrthant m ×ˢ nonnegOrthant n)
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hmem : (x, y) ∈ T) {α : ℝ} (hα : 0 ≤ α) :
    transOutput (fun i ↦ x i + α) (fun j ↦ y j + α) T = transOutput x y T := by
  refine le_antisymm ?_ (transOutput_le_transOutput_add_of_nonneg hGT hT x y hα)
  refine sSup_le fun _ ⟨delta, hd, hmem'⟩ ↦ hd ▸ ?_
  by_cases hdelta : 0 ≤ delta
  · have hnn := hT hmem
    have hshift := hGT (-α) (fun i ↦ x i + α) (fun j ↦ (y j + α) + delta) hmem'
      (fun i ↦ by simpa using hnn.1 i) (fun j ↦ by
        have := add_nonneg (hnn.2 j) hdelta; simpa [add_assoc] using this)
    refine le_transOutput_of_mem ?_
    convert hshift using 2 <;> ext _ <;> ring
  · push Not at hdelta
    exact (EReal.coe_le_coe_iff.mpr hdelta.le).trans (transOutput_nonneg_of_mem hmem)

end DistanceAndEfficiency

end Papers.arxiv_2408_08130
