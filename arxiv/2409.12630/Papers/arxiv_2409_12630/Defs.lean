module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannis Kurtz, "Bounding the Optimal Number
   of Policies for Robust K-Adaptability", arXiv:2409.12630, https://arxiv.org/abs/2409.12630v3.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Stochastic.ScenarioOptimization.HellySupport
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Preliminaries and Problem Definitions for Robust $K$-Adaptability

Foundational definitions, canonical Euclidean/integer carriers, Calafiore--Campi support
theorems, two-stage robust optimization formulations `(2RO)`, `(k-ARO)`, `(2RO-C)`, and
`(k-ARO-C)`, recourse-stability definitions, and application model carriers (DDID, Capital
Budgeting, Capacitated Facility Location) from Section 2 and Section 4 of Kurtz (2025),
`arXiv:2409.12630v3`.

## Main declarations

- **Carriers and embeddings**: `EuclidVec`, `intToEuclid`, `setDiam`,
  `finite_of_isBounded_intToEuclid`, `sum_Ico_one_div_le_log_div`.
- **Calafiore--Campi and epigraph Helly support bounds**: `IsSupportConstraint`,
  `calafioreCampi_card_supportConstraints_le`, `exists_subset_isMinOn_concave_epigraph`.
- **Objective-uncertainty `(2RO)` and `(k-ARO)`**: `twoStageInnerVal`, `twoStageOptVal`,
  `kAdaptInnerVal`, `kAdaptOptVal`, `IsTwoStageOptimal`, `IsKAdaptOptimal`.
- **Constraint-uncertainty `(2RO-C)` and `(k-ARO-C)`**: `AffineConstrSystem`, `constrObj`,
  `twoStageConstrInnerVal`, `twoStageConstrOptVal`, `kAdaptConstrInnerVal`,
  `kAdaptConstrOptVal`, `IsConstrFeasible`, `IsKAdaptConstrFeasible`, `IsTwoStageConstrOptimal`,
  `IsKAdaptConstrOptimal`, `IsRecourseStable`, `feasibleSecondStageOn`.
- **Application instances**: `DDIDInstance`, `CapBudgetInstance`, `CapFacilityInstance`.

## Source correspondence

- Section 2.1 (Theorem 1, `main.tex:97-115`): Euclidean/diameter/convexity
  preliminaries, `calafioreCampi_card_supportConstraints_le`,
  `exists_subset_isMinOn_concave_epigraph`.
- Section 2.2 (`main.tex:117-163`): `(2RO)`, `(k-ARO)`,
  DDID, CB, CFL models.
- Section 4 (Eq. (2RO-C),
  `main.tex:306-348`): `(2RO-C)`, `(k-ARO-C)`, `IsRecourseStable`, `feasibleSecondStageOn`.

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2409_12630

open PaperLib
open scoped BigOperators Finset Matrix RealInnerProductSpace

/-! ### 1. Euclidean Space, Integer Vectors, Diameter, and Harmonic Sum Bound -/

section BasicCarriers

/-- Canonical `n`-dimensional Euclidean vector space `ℝ^n` equipped with the `ℓ₂` norm. -/
abbrev EuclidVec (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Canonical embedding of an integer vector `y : Fin n → ℤ` into `EuclidVec n`. -/
noncomputable def intToEuclid {n : ℕ} (y : Fin n → ℤ) : EuclidVec n :=
  WithLp.toLp 2 (fun i ↦ (y i : ℝ))

lemma intToEuclid_def {n : ℕ} (y : Fin n → ℤ) :
    intToEuclid y = WithLp.toLp 2 (fun i ↦ (y i : ℝ)) := by
  simp only [intToEuclid]

@[simp]
lemma intToEuclid_apply {n : ℕ} (y : Fin n → ℤ) (i : Fin n) :
    intToEuclid y i = (y i : ℝ) := by
  simp only [intToEuclid]

theorem intToEuclid_injective (n : ℕ) : Function.Injective (intToEuclid (n := n)) := by
  intro y₁ y₂ h
  funext i
  have h' : intToEuclid y₁ i = intToEuclid y₂ i := by rw [h]
  simp only [intToEuclid_apply] at h'
  exact_mod_cast h'

/-- Diameter of a set `S ⊆ EuclidVec n`. -/
noncomputable def setDiam {n : ℕ} (S : Set (EuclidVec n)) : ℝ :=
  Metric.diam S

lemma setDiam_def {n : ℕ} (S : Set (EuclidVec n)) : setDiam S = Metric.diam S := by
  simp only [setDiam]

theorem setDiam_nonneg {n : ℕ} (S : Set (EuclidVec n)) : 0 ≤ setDiam S :=
  Metric.diam_nonneg

theorem norm_sub_le_setDiam {n : ℕ} {S : Set (EuclidVec n)} (hS : Bornology.IsBounded S)
    {x y : EuclidVec n} (hx : x ∈ S) (hy : y ∈ S) :
    ‖x - y‖ ≤ setDiam S := by
  rw [setDiam_def, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hS hx hy

/-- Any integer-vector subset `Y ⊆ (Fin n → ℤ)` whose Euclidean image is bounded is finite. -/
theorem finite_of_isBounded_intToEuclid {n : ℕ} {Y : Set (Fin n → ℤ)}
    (hY : Bornology.IsBounded (intToEuclid '' Y)) : Y.Finite := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclidVec n)] at hY
  obtain ⟨R, hR⟩ := hY
  let N : ℤ := ⌈max R 0⌉
  have hsub : Y ⊆ {y : Fin n → ℤ | ∀ i : Fin n, y i ∈ Set.Icc (-N) N} := by
    intro y hy i
    have hball : intToEuclid y ∈ Metric.closedBall (0 : EuclidVec n) R := hR ⟨y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hcoord : |((y i : ℝ))| ≤ R := by
      have h1 : ‖(intToEuclid y) i‖ ≤ ‖intToEuclid y‖ := PiLp.norm_apply_le (intToEuclid y) i
      simpa [intToEuclid_apply, Real.norm_eq_abs] using h1.trans hball
    have hNR : R ≤ (N : ℝ) := (le_max_left R 0).trans (Int.le_ceil _)
    have habs : |((y i : ℝ))| ≤ (N : ℝ) := hcoord.trans hNR
    rw [abs_le] at habs
    exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
  exact (Set.Finite.pi' fun _ ↦ Set.finite_Icc (-N) N).subset hsub

/-- Elementary logarithmic bound `∑_{i = s + 1}^k 1 / i ≤ ln(k / s)` for `1 ≤ s ≤ k`. -/
theorem sum_Ico_one_div_le_log_div {s k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    ∑ i ∈ Finset.Ico (s + 1) (k + 1), (1 : ℝ) / (i : ℝ) ≤ Real.log ((k : ℝ) / (s : ℝ)) := by
  induction k, hsk using Nat.le_induction with
  | base =>
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    simp [div_self hs_pos.ne']
  | @succ k hsk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 1 ≤ k := hs.trans hsk
      positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hsub : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      have h_exp : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        have h1 : -(1 : ℝ) / ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          rw [← hsub]
          field_simp
          ring
        rw [← h1]
        exact Real.add_one_le_exp _
      have hlog := Real.log_le_log (div_pos hk_pos hk1_pos) h_exp
      rw [Real.log_div hk_pos.ne' hk1_pos.ne', Real.log_exp, neg_div] at hlog
      linarith
    rw [Finset.sum_Ico_succ_top (by omega : s + 1 ≤ k + 1)]
    have hsum := add_le_add ih hstep
    rw [Real.log_div hk_pos.ne' hs_pos.ne'] at hsum
    rw [Real.log_div hk1_pos.ne' hs_pos.ne']
    linarith

end BasicCarriers

/-! ### 2. Calafiore--Campi Support Bound and Epigraph Helly Reduction -/

section CalafioreCampi

/-- Constraint index `k` is a support constraint for minimizing `⟪c, x⟫` over `⋂ i, X_set i`
relative to `xStar` when removing constraint `k` permits a strictly better objective value. -/
def IsSupportConstraint {n m : ℕ} (X_set : Fin m → Set (EuclidVec n)) (c : EuclidVec n)
    (xStar : EuclidVec n) (k : Fin m) : Prop :=
  ∃ y ∈ (⋂ i ∈ (Finset.univ.erase k), X_set i), ⟪c, y⟫ < ⟪c, xStar⟫

lemma isSupportConstraint_def {n m : ℕ} (X_set : Fin m → Set (EuclidVec n)) (c : EuclidVec n)
    (xStar : EuclidVec n) (k : Fin m) :
    IsSupportConstraint X_set c xStar k =
      (∃ y ∈ (⋂ i ∈ (Finset.univ.erase k), X_set i), ⟪c, y⟫ < ⟪c, xStar⟫) := by
  simp only [IsSupportConstraint]

@[simp]
lemma isSupportConstraint_iff {n m : ℕ} {X_set : Fin m → Set (EuclidVec n)} {c : EuclidVec n}
    {xStar : EuclidVec n} {k : Fin m} :
    IsSupportConstraint X_set c xStar k ↔
      ∃ y ∈ (⋂ i ∈ (Finset.univ.erase k), X_set i), ⟪c, y⟫ < ⟪c, xStar⟫ :=
  isSupportConstraint_def X_set c xStar k ▸ Iff.rfl

/-- **Theorem 1 (Calafiore--Campi 2005)**: for convex sets
`X_set i ⊆ ℝ^n` (`i ∈ Fin m`) and optimal solution `xStar ∈ ⋂ i, X_set i` of `min ⟪c, x⟫`,
the number of support constraints is at most `n`. -/
theorem calafioreCampi_card_supportConstraints_le {n m : ℕ}
    (X_set : Fin m → Set (EuclidVec n)) (hconv : ∀ i, Convex ℝ (X_set i))
    (c : EuclidVec n) {xStar : EuclidVec n}
    (hx_mem : ∀ i, xStar ∈ X_set i)
    (hx_opt : ∀ y, (∀ i, y ∈ X_set i) → ⟪c, xStar⟫ ≤ ⟪c, y⟫)
    (T : Finset (Fin m)) (hT : ∀ k ∈ T, IsSupportConstraint X_set c xStar k) :
    T.card ≤ n := by
  let J : EuclidVec n → ℝ := fun x ↦ ⟪c, x⟫
  have hJ : ConvexOn ℝ (Set.univ : Set (EuclidVec n)) J :=
    (innerSL ℝ c).toLinearMap.convexOn convex_univ
  have hx_in : xStar ∈ Set.univ ∩ ⋂ i ∈ (Finset.univ : Finset (Fin m)), X_set i :=
    ⟨Set.mem_univ _, Set.mem_iInter₂.mpr fun i _ ↦ hx_mem i⟩
  have hx_min : IsMinOn J (Set.univ ∩ ⋂ i ∈ (Finset.univ : Finset (Fin m)), X_set i) xStar :=
    fun y hy ↦ hx_opt y fun i ↦ Set.mem_iInter₂.mp hy.2 i (Finset.mem_univ i)
  obtain ⟨I₀, -, hI₀_card, hI₀_min⟩ :=
    ChanceConstrained.exists_finset_card_le_finrank_isMinOn
      convex_univ hJ Finset.univ (fun i _ ↦ hconv i) hx_in hx_min
  have hsub : T ⊆ I₀ := by
    intro k hkT
    by_contra hkI
    obtain ⟨y, hy_mem, hlt⟩ := isSupportConstraint_iff.mp (hT k hkT)
    have hy_I₀ : y ∈ Set.univ ∩ ⋂ i ∈ I₀, X_set i := by
      refine ⟨Set.mem_univ _, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
      have hne : i ≠ k := fun heq ↦ hkI (heq ▸ hi)
      exact Set.mem_iInter₂.mp hy_mem i (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩)
    exact absurd (hI₀_min hy_I₀) (not_le_of_gt hlt)
  calc
    T.card ≤ I₀.card := Finset.card_le_card hsub
    _ ≤ Module.finrank ℝ (EuclidVec n) := hI₀_card
    _ = n := finrank_euclideanSpace_fin

/-- Epigraph support-reduction theorem via
`ChanceConstrained.exists_finset_card_le_finrank_isMinOn`: for a convex set `C ⊆ EuclidVec n`,
finite family `W`, and functions `φ y` concave on `C`, if `zStar` is the optimal value at
`ξStar ∈ C` of `max_{ξ ∈ C} min_{y ∈ W} φ y ξ`, then there exists a subset `I₀ ⊆ W` with
`1 ≤ I₀.card ≤ n + 1` preserving the upper bound `zStar` over all `ξ ∈ C`. -/
theorem exists_subset_isMinOn_concave_epigraph {n : ℕ} {α : Type*}
    {C : Set (EuclidVec n)} (hC_conv : Convex ℝ C)
    (W : Finset α) (φ : α → EuclidVec n → ℝ) (hφ : ∀ y ∈ W, ConcaveOn ℝ C (φ y))
    {ξStar : EuclidVec n} (hξStar : ξStar ∈ C) {zStar : ℝ}
    (hz_le : ∀ y ∈ W, zStar ≤ φ y ξStar)
    (hz_max : ∀ ξ ∈ C, ∀ z : ℝ, (∀ y ∈ W, z ≤ φ y ξ) → z ≤ zStar) :
    ∃ I₀ ⊆ W, I₀.Nonempty ∧ I₀.card ≤ n + 1 ∧
      ∀ ξ ∈ C, ∀ z : ℝ, (∀ y ∈ I₀, z ≤ φ y ξ) → z ≤ zStar := by
  let Z : Set (EuclidVec n × ℝ) := C ×ˢ Set.univ
  have hZ : Convex ℝ Z := hC_conv.prod convex_univ
  let hL : EuclidVec n × ℝ →ₗ[ℝ] ℝ := -(LinearMap.snd ℝ (EuclidVec n) ℝ)
  let J₀ : EuclidVec n × ℝ → ℝ := hL
  have hJ₀ : ConvexOn ℝ Z J₀ := hL.convexOn hZ
  let K : α → Set (EuclidVec n × ℝ) := fun y ↦ {p | p.1 ∈ C ∧ p.2 ≤ φ y p.1}
  have hK : ∀ y ∈ W, Convex ℝ (K y) := by
    intro y hy
    rintro ⟨ξ₁, z₁⟩ ⟨hξ₁, hz₁⟩ ⟨ξ₂, z₂⟩ ⟨hξ₂, hz₂⟩ a b ha hb hab
    refine ⟨hC_conv hξ₁ hξ₂ ha hb hab, ?_⟩
    have hconc := (hφ y hy).2 hξ₁ hξ₂ ha hb hab
    simp only [smul_eq_mul] at hconc ⊢
    have hcomb : a * z₁ + b * z₂ ≤ a * φ y ξ₁ + b * φ y ξ₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
    exact hcomb.trans hconc
  have hz_mem : (ξStar, zStar) ∈ Z ∩ ⋂ y ∈ W, K y := by
    refine ⟨⟨hξStar, Set.mem_univ _⟩, Set.mem_iInter₂.mpr fun y hy ↦ ⟨hξStar, hz_le y hy⟩⟩
  have hz_min : IsMinOn J₀ (Z ∩ ⋂ y ∈ W, K y) (ξStar, zStar) := by
    rintro ⟨ξ, z⟩ ⟨⟨hξC, _⟩, hmem⟩
    have hz_all : ∀ y ∈ W, z ≤ φ y ξ := fun y hy ↦ (Set.mem_iInter₂.mp hmem y hy).2
    change -zStar ≤ -z
    exact neg_le_neg (hz_max ξ hξC z hz_all)
  obtain ⟨I₀, hI₀W, hI₀card, hI₀min⟩ :=
    ChanceConstrained.exists_finset_card_le_finrank_isMinOn hZ hJ₀ W hK hz_mem hz_min
  have hfin : Module.finrank ℝ (EuclidVec n × ℝ) = n + 1 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
  have hI₀_ne : I₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hpt : (ξStar, zStar + 1) ∈ Z ∩ ⋂ y ∈ I₀, K y := by
      refine ⟨⟨hξStar, Set.mem_univ _⟩, Set.mem_iInter₂.mpr fun y hy ↦ ?_⟩
      simp [hemp] at hy
    have hle : J₀ (ξStar, zStar) ≤ J₀ (ξStar, zStar + 1) := hI₀min hpt
    dsimp only [J₀, hL, LinearMap.neg_apply, LinearMap.snd_apply] at hle
    linarith
  refine ⟨I₀, hI₀W, hI₀_ne, hfin ▸ hI₀card, fun ξ hξC z hz ↦ ?_⟩
  have hpt : (ξ, z) ∈ Z ∩ ⋂ y ∈ I₀, K y :=
    ⟨⟨hξC, Set.mem_univ _⟩, Set.mem_iInter₂.mpr fun y hy ↦ ⟨hξC, hz y hy⟩⟩
  have hle : J₀ (ξStar, zStar) ≤ J₀ (ξ, z) := hI₀min hpt
  dsimp only [J₀, hL, LinearMap.neg_apply, LinearMap.snd_apply] at hle
  linarith

end CalafioreCampi

/-! ### 3. Objective-Uncertainty Two-Stage Robust Problems `(2RO)` and `(k-ARO)` -/

section ObjectiveRobust

/-- Inner worst-case objective value `sup_{ξ ∈ U} inf_{y ∈ Y(x)} f y ξ` of `(2RO)` for a fixed
first-stage decision. -/
noncomputable def twoStageInnerVal {Y : Type*} {n_ξ : ℕ}
    (U : Set (EuclidVec n_ξ)) (Yx : Set Y) (f : Y → EuclidVec n_ξ → ℝ) : ℝ :=
  sSup ((fun ξ ↦ sInf ((fun y ↦ f y ξ) '' Yx)) '' U)

lemma twoStageInnerVal_def {Y : Type*} {n_ξ : ℕ}
    (U : Set (EuclidVec n_ξ)) (Yx : Set Y) (f : Y → EuclidVec n_ξ → ℝ) :
    twoStageInnerVal U Yx f = sSup ((fun ξ ↦ sInf ((fun y ↦ f y ξ) '' Yx)) '' U) := by
  simp only [twoStageInnerVal]

/-- Optimal value of the two-stage robust problem `(2RO)` under objective uncertainty. -/
noncomputable def twoStageOptVal {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → ℝ) : ℝ :=
  sInf ((fun x ↦ twoStageInnerVal U (Yset x) (f x)) '' X)

lemma twoStageOptVal_def {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → ℝ) :
    twoStageOptVal X U Yset f = sInf ((fun x ↦ twoStageInnerVal U (Yset x) (f x)) '' X) := by
  simp only [twoStageOptVal]

/-- Inner `k`-adaptable worst-case value `inf_{y^1,...,y^k ∈ Y(x)} sup_{ξ ∈ U} inf_{i} f(y^i, ξ)`
for a fixed first-stage decision. -/
noncomputable def kAdaptInnerVal {Y : Type*} {n_ξ : ℕ}
    (U : Set (EuclidVec n_ξ)) (Yx : Set Y) (f : Y → EuclidVec n_ξ → ℝ) (k : ℕ) : ℝ :=
  sInf ((fun y : Fin k → Y ↦ sSup ((fun ξ ↦ sInf (Set.range fun i : Fin k ↦ f (y i) ξ)) '' U)) ''
    {y : Fin k → Y | ∀ i, y i ∈ Yx})

lemma kAdaptInnerVal_def {Y : Type*} {n_ξ : ℕ}
    (U : Set (EuclidVec n_ξ)) (Yx : Set Y) (f : Y → EuclidVec n_ξ → ℝ) (k : ℕ) :
    kAdaptInnerVal U Yx f k =
      sInf ((fun y : Fin k → Y ↦
        sSup ((fun ξ ↦ sInf (Set.range fun i : Fin k ↦ f (y i) ξ)) '' U)) ''
          {y : Fin k → Y | ∀ i, y i ∈ Yx}) := by
  simp only [kAdaptInnerVal]

/-- Optimal value `opt(k)` of the `k`-adaptability problem `(k-ARO)` under objective uncertainty.
-/
noncomputable def kAdaptOptVal {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → ℝ) (k : ℕ) : ℝ :=
  sInf ((fun x ↦ kAdaptInnerVal U (Yset x) (f x) k) '' X)

lemma kAdaptOptVal_def {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → ℝ) (k : ℕ) :
    kAdaptOptVal X U Yset f k = sInf ((fun x ↦ kAdaptInnerVal U (Yset x) (f x) k) '' X) := by
  simp only [kAdaptOptVal]

/-- Optimality of a first-stage decision `x ∈ X` for `(2RO)`. -/
def IsTwoStageOptimal {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → ℝ) (x : X₀) : Prop :=
  x ∈ X ∧ twoStageInnerVal U (Yset x) (f x) = twoStageOptVal X U Yset f

lemma isTwoStageOptimal_def {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → ℝ) (x : X₀) :
    IsTwoStageOptimal X U Yset f x =
      (x ∈ X ∧ twoStageInnerVal U (Yset x) (f x) = twoStageOptVal X U Yset f) := by
  simp only [IsTwoStageOptimal]

@[simp]
lemma isTwoStageOptimal_iff {X₀ Y : Type*} {n_ξ : ℕ}
    {X : Set X₀} {U : Set (EuclidVec n_ξ)} {Yset : X₀ → Set Y}
    {f : X₀ → Y → EuclidVec n_ξ → ℝ} {x : X₀} :
    IsTwoStageOptimal X U Yset f x ↔
      x ∈ X ∧ twoStageInnerVal U (Yset x) (f x) = twoStageOptVal X U Yset f :=
  isTwoStageOptimal_def X U Yset f x ▸ Iff.rfl

/-- Optimality of a first-stage decision `x ∈ X` for `(k-ARO)`. -/
def IsKAdaptOptimal {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → ℝ) (k : ℕ) (x : X₀) : Prop :=
  x ∈ X ∧ kAdaptInnerVal U (Yset x) (f x) k = kAdaptOptVal X U Yset f k

lemma isKAdaptOptimal_def {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → ℝ) (k : ℕ) (x : X₀) :
    IsKAdaptOptimal X U Yset f k x =
      (x ∈ X ∧ kAdaptInnerVal U (Yset x) (f x) k = kAdaptOptVal X U Yset f k) := by
  simp only [IsKAdaptOptimal]

@[simp]
lemma isKAdaptOptimal_iff {X₀ Y : Type*} {n_ξ : ℕ}
    {X : Set X₀} {U : Set (EuclidVec n_ξ)} {Yset : X₀ → Set Y}
    {f : X₀ → Y → EuclidVec n_ξ → ℝ} {k : ℕ} {x : X₀} :
    IsKAdaptOptimal X U Yset f k x ↔
      x ∈ X ∧ kAdaptInnerVal U (Yset x) (f x) k = kAdaptOptVal X U Yset f k :=
  isKAdaptOptimal_def X U Yset f k x ▸ Iff.rfl

end ObjectiveRobust

/-! ### 4. Constraint-Uncertainty Problems `(2RO-C)`, `(k-ARO-C)`, and Recourse Stability -/

section ConstraintRobust

/-- Affine constraint data `A(ξ) x + B(ξ) y ≥ h(ξ)` parameterized by `ξ ∈ EuclidVec n_ξ`, where
`A(ξ) = A0 + ∑ i, ξ_i • Ai i`, `B(ξ) = B0 + ∑ i, ξ_i • Bi i`, and `h(ξ) = h0 + H *ᵥ ξ`. -/
@[ext]
structure AffineConstrSystem (n_x n_y n_ξ m : ℕ) where
  /-- Constant part `A` of the first-stage constraint matrix. -/
  A0 : Matrix (Fin m) (Fin n_x) ℝ
  /-- Linear coefficients `A^i` of `ξ_i` in `A(ξ)`. -/
  Ai : Fin n_ξ → Matrix (Fin m) (Fin n_x) ℝ
  /-- Constant part `B` of the second-stage recourse matrix. -/
  B0 : Matrix (Fin m) (Fin n_y) ℝ
  /-- Linear coefficients `B^i` of `ξ_i` in `B(ξ)`. -/
  Bi : Fin n_ξ → Matrix (Fin m) (Fin n_y) ℝ
  /-- Constant part `h` of the right-hand side. -/
  h0 : Fin m → ℝ
  /-- Linear coefficient matrix `H` of the right-hand side. -/
  Hi : Matrix (Fin m) (Fin n_ξ) ℝ

namespace AffineConstrSystem

variable {n_x n_y n_ξ m : ℕ}

/-- Evaluate `A(ξ) = A0 + ∑ i, ξ_i • Ai i`. -/
def evalA (sys : AffineConstrSystem n_x n_y n_ξ m) (ξ : EuclidVec n_ξ) :
    Matrix (Fin m) (Fin n_x) ℝ :=
  sys.A0 + ∑ i : Fin n_ξ, ξ i • sys.Ai i

lemma evalA_def (sys : AffineConstrSystem n_x n_y n_ξ m) (ξ : EuclidVec n_ξ) :
    sys.evalA ξ = sys.A0 + ∑ i : Fin n_ξ, ξ i • sys.Ai i := by
  let _ := sys.A0
  simp only [evalA]

/-- Evaluate `B(ξ) = B0 + ∑ i, ξ_i • Bi i`. -/
def evalB (sys : AffineConstrSystem n_x n_y n_ξ m) (ξ : EuclidVec n_ξ) :
    Matrix (Fin m) (Fin n_y) ℝ :=
  sys.B0 + ∑ i : Fin n_ξ, ξ i • sys.Bi i

lemma evalB_def (sys : AffineConstrSystem n_x n_y n_ξ m) (ξ : EuclidVec n_ξ) :
    sys.evalB ξ = sys.B0 + ∑ i : Fin n_ξ, ξ i • sys.Bi i := by
  let _ := sys.B0
  simp only [evalB]

/-- Evaluate `h(ξ) = h0 + H *ᵥ ξ`. -/
def evalH (sys : AffineConstrSystem n_x n_y n_ξ m) (ξ : EuclidVec n_ξ) : Fin m → ℝ :=
  sys.h0 + sys.Hi *ᵥ ξ.ofLp

lemma evalH_def (sys : AffineConstrSystem n_x n_y n_ξ m) (ξ : EuclidVec n_ξ) :
    sys.evalH ξ = sys.h0 + sys.Hi *ᵥ ξ.ofLp := by
  let _ := sys.h0
  simp only [evalH]

/-- Second-stage feasibility `A(ξ) x + B(ξ) y ≥ h(ξ)` coordinatewise in `Fin m`. -/
def IsFeasible (sys : AffineConstrSystem n_x n_y n_ξ m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (ξ : EuclidVec n_ξ) : Prop :=
  ∀ l : Fin m, sys.evalH ξ l ≤
    (sys.evalA ξ *ᵥ x.ofLp) l + (sys.evalB ξ *ᵥ (intToEuclid y).ofLp) l

lemma isFeasible_def (sys : AffineConstrSystem n_x n_y n_ξ m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (ξ : EuclidVec n_ξ) :
    sys.IsFeasible x y ξ = (∀ l : Fin m, sys.evalH ξ l ≤
      (sys.evalA ξ *ᵥ x.ofLp) l + (sys.evalB ξ *ᵥ (intToEuclid y).ofLp) l) := by
  let _ := sys.A0
  simp only [IsFeasible]

@[simp]
lemma isFeasible_iff (sys : AffineConstrSystem n_x n_y n_ξ m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (ξ : EuclidVec n_ξ) :
    sys.IsFeasible x y ξ ↔ ∀ l : Fin m, sys.evalH ξ l ≤
      (sys.evalA ξ *ᵥ x.ofLp) l + (sys.evalB ξ *ᵥ (intToEuclid y).ofLp) l :=
  isFeasible_def sys x y ξ ▸ Iff.rfl

/-- Fixed-recourse predicate `∀ i, sys.Bi i = 0`, so `B(ξ) = B0`. -/
def IsFixedRecourse (sys : AffineConstrSystem n_x n_y n_ξ m) : Prop :=
  ∀ i : Fin n_ξ, sys.Bi i = 0

lemma isFixedRecourse_def (sys : AffineConstrSystem n_x n_y n_ξ m) :
    sys.IsFixedRecourse = (∀ i : Fin n_ξ, sys.Bi i = 0) := by
  let _ := sys.Bi
  simp only [IsFixedRecourse]

@[simp]
lemma isFixedRecourse_iff {sys : AffineConstrSystem n_x n_y n_ξ m} :
    sys.IsFixedRecourse ↔ ∀ i : Fin n_ξ, sys.Bi i = 0 :=
  isFixedRecourse_def sys ▸ Iff.rfl

theorem evalB_eq_B0_of_isFixedRecourse {sys : AffineConstrSystem n_x n_y n_ξ m}
    (hfr : sys.IsFixedRecourse) (ξ : EuclidVec n_ξ) :
    sys.evalB ξ = sys.B0 := by
  rw [evalB_def]
  simp [isFixedRecourse_iff.mp hfr]

/-- Reformulated normal vector `a_l(x, y) ∈ EuclidVec n_ξ` whose `i`-th entry is
`((Ai i) *ᵥ x + (Bi i) *ᵥ y - H_i)_l`. -/
noncomputable def normalVec (sys : AffineConstrSystem n_x n_y n_ξ m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (l : Fin m) : EuclidVec n_ξ :=
  WithLp.toLp 2 fun i ↦
    (sys.Ai i *ᵥ x.ofLp) l + (sys.Bi i *ᵥ (intToEuclid y).ofLp) l - sys.Hi l i

lemma normalVec_def (sys : AffineConstrSystem n_x n_y n_ξ m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (l : Fin m) :
    sys.normalVec x y l = WithLp.toLp 2 fun i ↦
      (sys.Ai i *ᵥ x.ofLp) l + (sys.Bi i *ᵥ (intToEuclid y).ofLp) l - sys.Hi l i := by
  let _ := sys.Ai
  simp only [normalVec]

@[simp]
lemma normalVec_apply (sys : AffineConstrSystem n_x n_y n_ξ m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (l : Fin m) (i : Fin n_ξ) :
    sys.normalVec x y l i =
      (sys.Ai i *ᵥ x.ofLp) l + (sys.Bi i *ᵥ (intToEuclid y).ofLp) l - sys.Hi l i := by
  let _ := sys.Ai
  simp only [normalVec]

/-- Reformulated scalar right-hand side `h_l(x, y) = h0 l - (A0 *ᵥ x)_l - (B0 *ᵥ y)_l`. -/
noncomputable def rhsScalar (sys : AffineConstrSystem n_x n_y n_ξ m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (l : Fin m) : ℝ :=
  sys.h0 l - (sys.A0 *ᵥ x.ofLp) l - (sys.B0 *ᵥ (intToEuclid y).ofLp) l

lemma rhsScalar_def (sys : AffineConstrSystem n_x n_y n_ξ m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (l : Fin m) :
    sys.rhsScalar x y l =
      sys.h0 l - (sys.A0 *ᵥ x.ofLp) l - (sys.B0 *ᵥ (intToEuclid y).ofLp) l := by
  let _ := sys.h0
  simp only [rhsScalar]

/-- Exact equivalence between `sys.IsFeasible x y ξ` and the half-space inequalities
`⟪normalVec x y l, ξ⟫ ≥ rhsScalar x y l` (Eq. (6), `main.tex:502`). -/
theorem isFeasible_iff_inner_ge (sys : AffineConstrSystem n_x n_y n_ξ m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (ξ : EuclidVec n_ξ) :
    sys.IsFeasible x y ξ ↔
      ∀ l : Fin m, sys.rhsScalar x y l ≤ ⟪sys.normalVec x y l, ξ⟫ := by
  rw [isFeasible_iff]
  refine forall_congr' fun l ↦ ?_
  rw [PiLp.inner_apply, evalH_def, evalA_def, evalB_def, rhsScalar_def]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, normalVec_apply, RCLike.inner_apply, conj_trivial]
  have hA : (∑ j : Fin n_x, (sys.A0 l j + ∑ i : Fin n_ξ, ξ i * sys.Ai i l j) * x.ofLp j) =
      (∑ j : Fin n_x, sys.A0 l j * x.ofLp j) +
      ∑ i : Fin n_ξ, ξ i * ∑ j : Fin n_x, sys.Ai i l j * x.ofLp j := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hB : (∑ j : Fin n_y, (sys.B0 l j + ∑ i : Fin n_ξ, ξ i * sys.Bi i l j) *
        (intToEuclid y).ofLp j) =
      (∑ j : Fin n_y, sys.B0 l j * (intToEuclid y).ofLp j) +
      ∑ i : Fin n_ξ, ξ i * ∑ j : Fin n_y, sys.Bi i l j * (intToEuclid y).ofLp j := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hre : (∑ i : Fin n_ξ, ξ i *
      ((∑ j : Fin n_x, sys.Ai i l j * x.ofLp j) +
        (∑ j : Fin n_y, sys.Bi i l j * (intToEuclid y).ofLp j) - sys.Hi l i)) =
      (∑ i : Fin n_ξ, ξ i * ∑ j : Fin n_x, sys.Ai i l j * x.ofLp j) +
      (∑ i : Fin n_ξ, ξ i * ∑ j : Fin n_y, sys.Bi i l j * (intToEuclid y).ofLp j) -
      ∑ i : Fin n_ξ, sys.Hi l i * ξ.ofLp i := by
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hA, hB, hre]
  constructor <;> intro h <;> linarith

/-- Every feasibility set `{ξ | sys.IsFeasible x y ξ}` is closed in `EuclidVec n_ξ`. -/
theorem isClosed_isFeasible (sys : AffineConstrSystem n_x n_y n_ξ m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) :
    IsClosed {ξ : EuclidVec n_ξ | sys.IsFeasible x y ξ} := by
  have heq : {ξ : EuclidVec n_ξ | sys.IsFeasible x y ξ} =
      ⋂ l : Fin m, {ξ : EuclidVec n_ξ | sys.rhsScalar x y l ≤ ⟪sys.normalVec x y l, ξ⟫} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, isFeasible_iff_inner_ge]
  rw [heq]
  refine isClosed_iInter fun l ↦ isClosed_le continuous_const ?_
  exact continuous_const.inner continuous_id

end AffineConstrSystem

/-- Extended-real constraint-uncertainty objective `f(x, y, ξ) ∈ EReal`: equals `g(x, y, ξ)`
when `A(ξ) x + B(ξ) y ≥ h(ξ)` and `⊤` (`∞`) otherwise. -/
noncomputable def constrObj {n_x n_y n_ξ m : ℕ}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (sys : AffineConstrSystem n_x n_y n_ξ m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (ξ : EuclidVec n_ξ) : EReal :=
  @ite EReal (sys.IsFeasible x y ξ) (Classical.propDecidable _) (g x y ξ : EReal) ⊤

lemma constrObj_def {n_x n_y n_ξ m : ℕ}
    (g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ)
    (sys : AffineConstrSystem n_x n_y n_ξ m)
    (x : EuclidVec n_x) (y : Fin n_y → ℤ) (ξ : EuclidVec n_ξ) :
    constrObj g sys x y ξ =
      @ite EReal (sys.IsFeasible x y ξ) (Classical.propDecidable _) (g x y ξ : EReal) ⊤ := by
  let _ := sys.A0
  simp only [constrObj]

lemma constrObj_of_isFeasible {n_x n_y n_ξ m : ℕ}
    {g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ}
    {sys : AffineConstrSystem n_x n_y n_ξ m}
    {x : EuclidVec n_x} {y : Fin n_y → ℤ} {ξ : EuclidVec n_ξ}
    (h : sys.IsFeasible x y ξ) :
    constrObj g sys x y ξ = (g x y ξ : EReal) := by
  classical
  rw [constrObj_def, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

lemma constrObj_of_not_isFeasible {n_x n_y n_ξ m : ℕ}
    {g : EuclidVec n_x → (Fin n_y → ℤ) → EuclidVec n_ξ → ℝ}
    {sys : AffineConstrSystem n_x n_y n_ξ m}
    {x : EuclidVec n_x} {y : Fin n_y → ℤ} {ξ : EuclidVec n_ξ}
    (h : ¬ sys.IsFeasible x y ξ) :
    constrObj g sys x y ξ = ⊤ := by
  classical
  rw [constrObj_def, ite_eq_right_iff.mpr fun hp ↦ absurd hp h]

/-- Inner `(2RO-C)` value `sup_{ξ ∈ U} inf_{y ∈ Y(x)} f(x, y, ξ)` in `EReal`. -/
noncomputable def twoStageConstrInnerVal {Y : Type*} {n_ξ : ℕ}
    (U : Set (EuclidVec n_ξ)) (Yx : Set Y) (f : Y → EuclidVec n_ξ → EReal) : EReal :=
  ⨆ ξ ∈ U, ⨅ y ∈ Yx, f y ξ

lemma twoStageConstrInnerVal_def {Y : Type*} {n_ξ : ℕ}
    (U : Set (EuclidVec n_ξ)) (Yx : Set Y) (f : Y → EuclidVec n_ξ → EReal) :
    twoStageConstrInnerVal U Yx f = ⨆ ξ ∈ U, ⨅ y ∈ Yx, f y ξ := by
  simp only [twoStageConstrInnerVal]

/-- Optimal value of `(2RO-C)` in `EReal`. -/
noncomputable def twoStageConstrOptVal {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → EReal) : EReal :=
  ⨅ x ∈ X, twoStageConstrInnerVal U (Yset x) (f x)

lemma twoStageConstrOptVal_def {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → EReal) :
    twoStageConstrOptVal X U Yset f = ⨅ x ∈ X, twoStageConstrInnerVal U (Yset x) (f x) := by
  simp only [twoStageConstrOptVal]

/-- Inner `(k-ARO-C)` value `inf_{y^1,...,y^k ∈ Y(x)} sup_{ξ ∈ U} inf_{i} f(y^i, ξ)` in `EReal`. -/
noncomputable def kAdaptConstrInnerVal {Y : Type*} {n_ξ : ℕ}
    (U : Set (EuclidVec n_ξ)) (Yx : Set Y) (f : Y → EuclidVec n_ξ → EReal) (k : ℕ) : EReal :=
  ⨅ (y : Fin k → Y) (_ : ∀ i, y i ∈ Yx), ⨆ ξ ∈ U, ⨅ i : Fin k, f (y i) ξ

lemma kAdaptConstrInnerVal_def {Y : Type*} {n_ξ : ℕ}
    (U : Set (EuclidVec n_ξ)) (Yx : Set Y) (f : Y → EuclidVec n_ξ → EReal) (k : ℕ) :
    kAdaptConstrInnerVal U Yx f k =
      ⨅ (y : Fin k → Y) (_ : ∀ i, y i ∈ Yx), ⨆ ξ ∈ U, ⨅ i : Fin k, f (y i) ξ := by
  simp only [kAdaptConstrInnerVal]

/-- Optimal value of `(k-ARO-C)` in `EReal`. -/
noncomputable def kAdaptConstrOptVal {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → EReal) (k : ℕ) : EReal :=
  ⨅ x ∈ X, kAdaptConstrInnerVal U (Yset x) (f x) k

lemma kAdaptConstrOptVal_def {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → EReal) (k : ℕ) :
    kAdaptConstrOptVal X U Yset f k =
      ⨅ x ∈ X, kAdaptConstrInnerVal U (Yset x) (f x) k := by
  simp only [kAdaptConstrOptVal]

/-- Feasibility of `x` in `(2RO-C)`: for every `ξ ∈ U` there exists `y ∈ Y(x)` satisfying the
constraint system. -/
def IsConstrFeasible {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x) : Prop :=
  ∀ ξ ∈ U, ∃ y ∈ Yset x, sys.IsFeasible x y ξ

lemma isConstrFeasible_def {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x) :
    IsConstrFeasible sys U Yset x =
      (∀ ξ ∈ U, ∃ y ∈ Yset x, sys.IsFeasible x y ξ) := by
  let _ := sys.A0
  simp only [IsConstrFeasible]

@[simp]
lemma isConstrFeasible_iff {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)} {x : EuclidVec n_x} :
    IsConstrFeasible sys U Yset x ↔ ∀ ξ ∈ U, ∃ y ∈ Yset x, sys.IsFeasible x y ξ :=
  isConstrFeasible_def sys U Yset x ▸ Iff.rfl

/-- Feasibility of `x` in `(k-ARO-C)`: there exist `y^1, ..., y^k ∈ Y(x)` covering every `ξ ∈ U`.
-/
def IsKAdaptConstrFeasible {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (k : ℕ) (x : EuclidVec n_x) : Prop :=
  ∃ y : Fin k → (Fin n_y → ℤ), (∀ i, y i ∈ Yset x) ∧ ∀ ξ ∈ U, ∃ i, sys.IsFeasible x (y i) ξ

lemma isKAdaptConstrFeasible_def {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (k : ℕ) (x : EuclidVec n_x) :
    IsKAdaptConstrFeasible sys U Yset k x =
      (∃ y : Fin k → (Fin n_y → ℤ), (∀ i, y i ∈ Yset x) ∧
        ∀ ξ ∈ U, ∃ i, sys.IsFeasible x (y i) ξ) := by
  let _ := sys.A0
  simp only [IsKAdaptConstrFeasible]

@[simp]
lemma isKAdaptConstrFeasible_iff {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)} {k : ℕ} {x : EuclidVec n_x} :
    IsKAdaptConstrFeasible sys U Yset k x ↔
      ∃ y : Fin k → (Fin n_y → ℤ), (∀ i, y i ∈ Yset x) ∧
        ∀ ξ ∈ U, ∃ i, sys.IsFeasible x (y i) ξ :=
  isKAdaptConstrFeasible_def sys U Yset k x ▸ Iff.rfl

/-- Optimality of `x ∈ X` for `(2RO-C)`. -/
def IsTwoStageConstrOptimal {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → EReal) (x : X₀) : Prop :=
  x ∈ X ∧ twoStageConstrInnerVal U (Yset x) (f x) = twoStageConstrOptVal X U Yset f

lemma isTwoStageConstrOptimal_def {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → EReal) (x : X₀) :
    IsTwoStageConstrOptimal X U Yset f x =
      (x ∈ X ∧ twoStageConstrInnerVal U (Yset x) (f x) = twoStageConstrOptVal X U Yset f) := by
  simp only [IsTwoStageConstrOptimal]

@[simp]
lemma isTwoStageConstrOptimal_iff {X₀ Y : Type*} {n_ξ : ℕ}
    {X : Set X₀} {U : Set (EuclidVec n_ξ)} {Yset : X₀ → Set Y}
    {f : X₀ → Y → EuclidVec n_ξ → EReal} {x : X₀} :
    IsTwoStageConstrOptimal X U Yset f x ↔
      x ∈ X ∧ twoStageConstrInnerVal U (Yset x) (f x) = twoStageConstrOptVal X U Yset f :=
  isTwoStageConstrOptimal_def X U Yset f x ▸ Iff.rfl

/-- Optimality of `x ∈ X` for `(k-ARO-C)`. -/
def IsKAdaptConstrOptimal {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → EReal) (k : ℕ) (x : X₀) : Prop :=
  x ∈ X ∧ kAdaptConstrInnerVal U (Yset x) (f x) k = kAdaptConstrOptVal X U Yset f k

lemma isKAdaptConstrOptimal_def {X₀ Y : Type*} {n_ξ : ℕ}
    (X : Set X₀) (U : Set (EuclidVec n_ξ)) (Yset : X₀ → Set Y)
    (f : X₀ → Y → EuclidVec n_ξ → EReal) (k : ℕ) (x : X₀) :
    IsKAdaptConstrOptimal X U Yset f k x =
      (x ∈ X ∧ kAdaptConstrInnerVal U (Yset x) (f x) k = kAdaptConstrOptVal X U Yset f k) := by
  simp only [IsKAdaptConstrOptimal]

@[simp]
lemma isKAdaptConstrOptimal_iff {X₀ Y : Type*} {n_ξ : ℕ}
    {X : Set X₀} {U : Set (EuclidVec n_ξ)} {Yset : X₀ → Set Y}
    {f : X₀ → Y → EuclidVec n_ξ → EReal} {k : ℕ} {x : X₀} :
    IsKAdaptConstrOptimal X U Yset f k x ↔
      x ∈ X ∧ kAdaptConstrInnerVal U (Yset x) (f x) k = kAdaptConstrOptVal X U Yset f k :=
  isKAdaptConstrOptimal_def X U Yset f k x ▸ Iff.rfl

/-- Recourse stability (Section 4): for a given `x`, a convex region `D ⊆ U` is recourse-stable
when every second-stage solution `y ∈ Y(x)` feasible at some `ξ ∈ D` is feasible for all `ξ ∈ D`.
-/
def IsRecourseStable {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x)
    (D : Set (EuclidVec n_ξ)) : Prop :=
  D ⊆ U ∧ Convex ℝ D ∧
    {y ∈ Yset x | ∃ ξ ∈ D, sys.IsFeasible x y ξ} =
      {y ∈ Yset x | ∀ ξ ∈ D, sys.IsFeasible x y ξ}

lemma isRecourseStable_def {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m) (U : Set (EuclidVec n_ξ))
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x)
    (D : Set (EuclidVec n_ξ)) :
    IsRecourseStable sys U Yset x D =
      (D ⊆ U ∧ Convex ℝ D ∧
        {y ∈ Yset x | ∃ ξ ∈ D, sys.IsFeasible x y ξ} =
          {y ∈ Yset x | ∀ ξ ∈ D, sys.IsFeasible x y ξ}) := by
  let _ := sys.A0
  simp only [IsRecourseStable]

@[simp]
lemma isRecourseStable_iff {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m} {U : Set (EuclidVec n_ξ)}
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)} {x : EuclidVec n_x}
    {D : Set (EuclidVec n_ξ)} :
    IsRecourseStable sys U Yset x D ↔
      D ⊆ U ∧ Convex ℝ D ∧
        {y ∈ Yset x | ∃ ξ ∈ D, sys.IsFeasible x y ξ} =
          {y ∈ Yset x | ∀ ξ ∈ D, sys.IsFeasible x y ξ} :=
  isRecourseStable_def sys U Yset x D ▸ Iff.rfl

/-- The set `Y_D(x)` of second-stage solutions in `Y(x)` feasible for all `ξ ∈ D`. -/
def feasibleSecondStageOn {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m)
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x)
    (D : Set (EuclidVec n_ξ)) : Set (Fin n_y → ℤ) :=
  {y ∈ Yset x | ∀ ξ ∈ D, sys.IsFeasible x y ξ}

lemma feasibleSecondStageOn_def {n_x n_y n_ξ m : ℕ}
    (sys : AffineConstrSystem n_x n_y n_ξ m)
    (Yset : EuclidVec n_x → Set (Fin n_y → ℤ)) (x : EuclidVec n_x)
    (D : Set (EuclidVec n_ξ)) :
    feasibleSecondStageOn sys Yset x D = {y ∈ Yset x | ∀ ξ ∈ D, sys.IsFeasible x y ξ} := by
  let _ := sys.A0
  simp only [feasibleSecondStageOn]

@[simp]
lemma mem_feasibleSecondStageOn_iff {n_x n_y n_ξ m : ℕ}
    {sys : AffineConstrSystem n_x n_y n_ξ m}
    {Yset : EuclidVec n_x → Set (Fin n_y → ℤ)} {x : EuclidVec n_x}
    {D : Set (EuclidVec n_ξ)} {y : Fin n_y → ℤ} :
    y ∈ feasibleSecondStageOn sys Yset x D ↔ y ∈ Yset x ∧ ∀ ξ ∈ D, sys.IsFeasible x y ξ :=
  feasibleSecondStageOn_def sys Yset x D ▸ Iff.rfl

end ConstraintRobust

/-! ### 5. Application Problem Models (Section 2.2) -/

section ApplicationModels

/-- Robust Optimization with Decision-Dependent Information Discovery (DDID) instance
(Section 2.2): `W ⊆ {0, 1}^{n_ξ}`, `Y ⊆ {0, 1}^{n_y}`, polyhedral `U`, matrices `C, P`. -/
@[ext]
structure DDIDInstance (n_ξ n_y m_U : ℕ) where
  /-- First-stage binary discovery set `W ⊆ {0, 1}^{n_ξ}`. -/
  W : Set (Fin n_ξ → ℤ)
  /-- Second-stage binary decision set `Y ⊆ {0, 1}^{n_y}`. -/
  Y : Set (Fin n_y → ℤ)
  /-- Polyhedral constraint matrix `D` defining `U = {ξ | D *ᵥ ξ ≤ d}`. -/
  polyMat : Matrix (Fin m_U) (Fin n_ξ) ℝ
  /-- Polyhedral constraint right-hand side `d` defining `U = {ξ | D *ᵥ ξ ≤ d}`. -/
  polyRhs : Fin m_U → ℝ
  /-- First-stage matrix `C`. -/
  C : Matrix (Fin n_ξ) (Fin n_ξ) ℝ
  /-- Second-stage matrix `P`. -/
  P : Matrix (Fin n_ξ) (Fin n_y) ℝ

/-- Revealed uncertainty set `U(w, ξ̄) = {ξ ∈ U | ∀ i, w_i * ξ_i = w_i * ξ̄_i}`. -/
def DDIDInstance.revealedSet {n_ξ n_y m_U : ℕ} (inst : DDIDInstance n_ξ n_y m_U)
    (w : Fin n_ξ → ℤ) (ξBar : EuclidVec n_ξ) : Set (EuclidVec n_ξ) :=
  {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs ∧
    ∀ i : Fin n_ξ, (w i : ℝ) * ξ i = (w i : ℝ) * ξBar i}

lemma DDIDInstance.revealedSet_def {n_ξ n_y m_U : ℕ} (inst : DDIDInstance n_ξ n_y m_U)
    (w : Fin n_ξ → ℤ) (ξBar : EuclidVec n_ξ) :
    inst.revealedSet w ξBar = {ξ : EuclidVec n_ξ | inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs ∧
      ∀ i : Fin n_ξ, (w i : ℝ) * ξ i = (w i : ℝ) * ξBar i} := by
  let _ := inst.polyMat
  simp only [revealedSet]

@[simp]
lemma DDIDInstance.mem_revealedSet_iff {n_ξ n_y m_U : ℕ} {inst : DDIDInstance n_ξ n_y m_U}
    {w : Fin n_ξ → ℤ} {ξBar ξ : EuclidVec n_ξ} :
    ξ ∈ inst.revealedSet w ξBar ↔ inst.polyMat *ᵥ ξ.ofLp ≤ inst.polyRhs ∧
      ∀ i : Fin n_ξ, (w i : ℝ) * ξ i = (w i : ℝ) * ξBar i :=
  DDIDInstance.revealedSet_def inst w ξBar ▸ Iff.rfl

/-- Inner adversarial DDID objective `sup_{ξ ∈ U(w, ξ̄)} (ξᵀ C w + ξᵀ P y)`. -/
noncomputable def DDIDInstance.obj {n_ξ n_y m_U : ℕ} (inst : DDIDInstance n_ξ n_y m_U)
    (w : Fin n_ξ → ℤ) (y : Fin n_y → ℤ) (ξBar : EuclidVec n_ξ) : ℝ :=
  sSup ((fun ξ : EuclidVec n_ξ ↦
    ξ.ofLp ⬝ᵥ (inst.C *ᵥ fun i ↦ (w i : ℝ)) + ξ.ofLp ⬝ᵥ (inst.P *ᵥ fun j ↦ (y j : ℝ))) ''
    inst.revealedSet w ξBar)

lemma DDIDInstance.obj_def {n_ξ n_y m_U : ℕ} (inst : DDIDInstance n_ξ n_y m_U)
    (w : Fin n_ξ → ℤ) (y : Fin n_y → ℤ) (ξBar : EuclidVec n_ξ) :
    inst.obj w y ξBar = sSup ((fun ξ : EuclidVec n_ξ ↦
      ξ.ofLp ⬝ᵥ (inst.C *ᵥ fun i ↦ (w i : ℝ)) + ξ.ofLp ⬝ᵥ (inst.P *ᵥ fun j ↦ (y j : ℝ))) ''
      inst.revealedSet w ξBar) := by
  let _ := inst.C
  simp only [obj]

/-- Capital Budgeting (CB) instance (Section 2.2) with `n` projects and `ρ` risk factors. -/
@[ext]
structure CapBudgetInstance (n ρ : ℕ) where
  /-- Nominal project costs `c^0`. -/
  c0 : Fin n → ℝ
  /-- Cost factor loading matrix `Φ`. -/
  Phi : Matrix (Fin n) (Fin ρ) ℝ
  /-- Nominal project rewards `r^0`. -/
  r0 : Fin n → ℝ
  /-- Reward factor loading matrix `Ψ`. -/
  Psi : Matrix (Fin n) (Fin ρ) ℝ
  /-- Postponement penalty factor `κ`. -/
  kappa : ℝ
  /-- Total budget `B`. -/
  budget : ℝ

/-- Uncertain cost `c_i(ξ) = (1 + (1/2) Φ_iᵀ ξ) c_i^0` of project `i`. -/
noncomputable def CapBudgetInstance.cost {n ρ : ℕ} (cb : CapBudgetInstance n ρ)
    (ξ : EuclidVec ρ) (i : Fin n) : ℝ :=
  (1 + (1 / 2 : ℝ) * ∑ j : Fin ρ, cb.Phi i j * ξ j) * cb.c0 i

lemma CapBudgetInstance.cost_def {n ρ : ℕ} (cb : CapBudgetInstance n ρ)
    (ξ : EuclidVec ρ) (i : Fin n) :
    cb.cost ξ i = (1 + (1 / 2 : ℝ) * ∑ j : Fin ρ, cb.Phi i j * ξ j) * cb.c0 i := by
  let _ := cb.c0
  simp only [cost]

/-- Uncertain reward `r_i(ξ) = (1 + (1/2) Ψ_iᵀ ξ) r_i^0` of project `i`. -/
noncomputable def CapBudgetInstance.reward {n ρ : ℕ} (cb : CapBudgetInstance n ρ)
    (ξ : EuclidVec ρ) (i : Fin n) : ℝ :=
  (1 + (1 / 2 : ℝ) * ∑ j : Fin ρ, cb.Psi i j * ξ j) * cb.r0 i

lemma CapBudgetInstance.reward_def {n ρ : ℕ} (cb : CapBudgetInstance n ρ)
    (ξ : EuclidVec ρ) (i : Fin n) :
    cb.reward ξ i = (1 + (1 / 2 : ℝ) * ∑ j : Fin ρ, cb.Psi i j * ξ j) * cb.r0 i := by
  let _ := cb.r0
  simp only [reward]

/-- Total CB reward `r(ξ)ᵀ (x + κ y)` under scenario `ξ`. -/
noncomputable def CapBudgetInstance.obj {n ρ : ℕ} (cb : CapBudgetInstance n ρ)
    (x : Fin n → ℤ) (y : Fin n → ℤ) (ξ : EuclidVec ρ) : ℝ :=
  ∑ i : Fin n, cb.reward ξ i * ((x i : ℝ) + cb.kappa * (y i : ℝ))

lemma CapBudgetInstance.obj_def {n ρ : ℕ} (cb : CapBudgetInstance n ρ)
    (x : Fin n → ℤ) (y : Fin n → ℤ) (ξ : EuclidVec ρ) :
    cb.obj x y ξ = ∑ i : Fin n, cb.reward ξ i * ((x i : ℝ) + cb.kappa * (y i : ℝ)) := by
  let _ := cb.kappa
  simp only [obj]

/-- Capacitated Facility Location (CFL) instance (Section 2.2) with `|I|` locations,
`|J|` customers, and `n_ξ` uncertainty parameters. -/
@[ext]
structure CapFacilityInstance (numLoc numCust n_ξ : ℕ) where
  /-- Maximum number `p` of facilities that may be opened. -/
  maxOpen : ℕ
  /-- Integer capacity coefficient vector `c ∈ ℤ^{n_ξ}` defining `C(ξ) = cᵀ ξ`. -/
  capCoeff : Fin n_ξ → ℤ
  /-- Positive integer customer demands `d_j > 0`. -/
  demand : Fin numCust → ℕ
  /-- Customer demands are strictly positive. -/
  demand_pos : ∀ j, 0 < demand j
  /-- Transportation cost function `t_{ij}(ξ)`. -/
  transCost : Fin numLoc → Fin numCust → EuclidVec n_ξ → ℝ

end ApplicationModels

namespace Optimization

/-- Coordinate box uncertainty set `[l, u]` in `ι → ℝ`. -/
@[expose] def boxUncertaintySet {ι : Type*} (l u : ι → ℝ) : Set (ι → ℝ) :=
  {ξ : ι → ℝ | ∀ i, l i ≤ ξ i ∧ ξ i ≤ u i}

@[simp]
lemma mem_boxUncertaintySet_iff {ι : Type*} {l u ξ : ι → ℝ} :
    ξ ∈ boxUncertaintySet l u ↔ ∀ i, l i ≤ ξ i ∧ ξ i ≤ u i := Iff.rfl

lemma convex_boxUncertaintySet {ι : Type*} (l u : ι → ℝ) :
    Convex ℝ (boxUncertaintySet l u) := by
  intro x hx y hy a b ha hb hab i
  obtain ⟨hxl, hxu⟩ := hx i
  obtain ⟨hyl, hyu⟩ := hy i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · calc l i = (a + b) * l i := by rw [hab, one_mul]
      _ = a * l i + b * l i := add_mul a b (l i)
      _ ≤ a * x i + b * y i :=
        add_le_add (mul_le_mul_of_nonneg_left hxl ha) (mul_le_mul_of_nonneg_left hyl hb)
  · calc a * x i + b * y i
        ≤ a * u i + b * u i :=
          add_le_add (mul_le_mul_of_nonneg_left hxu ha) (mul_le_mul_of_nonneg_left hyu hb)
      _ = (a + b) * u i := (add_mul a b (u i)).symm
      _ = u i := by rw [hab, one_mul]

end Optimization

end Papers.arxiv_2409_12630
