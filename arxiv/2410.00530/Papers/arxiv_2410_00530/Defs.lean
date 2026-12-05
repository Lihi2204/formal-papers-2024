module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Papers.arxiv_2410_00530.GlobalSlope

import Papers.arxiv_2410_00530.Variational

/-!
# Pointwise Solutions and Critical Decay Sequences for the Global Eikonal Equation

This module defines pointwise subsolutions, supersolutions, and solutions of the (discounted)
global Eikonal equation `lam * u + G[u] = ℓ` with `⨅ x, u x = 0` (for both `[0, +∞]`-valued and
finite `ℝ`-valued candidates and data), establishes regularity and conversion bridges between them,
and formalizes the critical decay sequence hypothesis `(H₀)` together with its necessity on
complete metric spaces, following Section 3 of Lê and Tapia-García (`arXiv:2410.00530v1`) under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.00530».IsSubsolutionENN`, `Papers.«arxiv-2410.00530».IsSupersolutionENN`,
  `Papers.«arxiv-2410.00530».IsSolutionENN`: `[0, +∞]`-valued subsolutions, supersolutions, and
  solutions for extended nonnegative data `ℓ : X → ℝ≥0∞`.
- `Papers.«arxiv-2410.00530».IsSubsolution`, `Papers.«arxiv-2410.00530».IsSupersolution`,
  `Papers.«arxiv-2410.00530».IsSolution`: `[0, +∞]`-valued subsolutions, supersolutions, and
  solutions for real-valued data `ℓ : X → ℝ`.
- `Papers.«arxiv-2410.00530».IsRealSubsolution`, `Papers.«arxiv-2410.00530».IsRealSupersolution`,
  `Papers.«arxiv-2410.00530».IsRealSolution`: finite `ℝ`-valued subsolutions, supersolutions, and
  solutions.
- `Papers.«arxiv-2410.00530».HasCriticalDecaySeq`,
  `Papers.«arxiv-2410.00530».HasCriticalDecaySeqENN`: critical decay sequence condition `(H₀)` and
  its necessity `IsSolution.hasCriticalDecaySeq` on complete metric spaces.

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`):
- Section 3 (`\label{sec: global slope}`): Definition `\label{def.P-solu}`, Assumption
  `\label{ass.}` (`\label{eq: hyp}`).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_00530

section OrderHelpers

private lemma iInf_ofReal_eq_zero_iff_isGLB {α : Type*} {u : α → ℝ} (hu0 : ∀ x, 0 ≤ u x) :
    (⨅ x, ENNReal.ofReal (u x)) = 0 ↔ IsGLB (range u) 0 := by
  refine ⟨fun hinf ↦ ⟨by rintro _ ⟨x, rfl⟩; exact hu0 x, fun b hb ↦ by
    by_contra! hb0
    exact (not_le_of_gt (ENNReal.ofReal_pos.2 hb0))
      (hinf ▸ le_iInf fun x ↦ ENNReal.ofReal_le_ofReal (hb (mem_range_self x)))⟩, fun hglb ↦ ?_⟩
  have hne : Nonempty α := by
    by_contra! hemp
    have h1 : (1 : ℝ) ∈ lowerBounds (range u) := by rintro _ ⟨x, _⟩; exact hemp.elim x
    linarith [hglb.2 h1]
  obtain ⟨x₀⟩ := hne; by_contra hc0
  set c := ⨅ x, ENNReal.ofReal (u x)
  have hc_ne_top : c ≠ ⊤ := ((iInf_le _ x₀).trans_lt ENNReal.ofReal_lt_top).ne
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hc_ne_top
  have hc_lb : c.toReal ∈ lowerBounds (range u) := by
    rintro _ ⟨x, rfl⟩
    exact (ENNReal.ofReal_le_ofReal_iff (hu0 x)).1
      ((ENNReal.ofReal_toReal hc_ne_top).symm ▸ iInf_le _ x)
  linarith [hglb.2 hc_lb]

private lemma lowerSemicontinuous_ofReal_iff {α : Type*} [TopologicalSpace α] {v : α → ℝ}
    (hv0 : ∀ x, 0 ≤ v x) :
    LowerSemicontinuous (fun x ↦ ENNReal.ofReal (v x)) ↔ LowerSemicontinuous v := by
  refine ⟨fun h ↦ ?_, fun hv ↦
    ENNReal.continuous_ofReal.comp_lowerSemicontinuous hv fun _ _ h ↦ ENNReal.ofReal_le_ofReal h⟩
  rw [lowerSemicontinuous_iff]; intro x; rw [lowerSemicontinuousAt_iff]; intro a ha
  by_cases ha0 : a < 0
  · exact Eventually.of_forall fun y ↦ ha0.trans_le (hv0 y)
  · push Not at ha0
    filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 h x))
      (ENNReal.ofReal a) ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0).2 ha)] with y hy
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha0).1 hy

end OrderHelpers

section EikonalDefs

variable {X : Type*} [MetricSpace X]

/-! ### Pointwise subsolutions, supersolutions, solutions, and hypothesis `(H₀)` -/

/-- Pointwise subsolution of the (discounted) global Eikonal equation with extended nonnegative
data `ℓ : X → ℝ≥0∞`: `⨅ x, u x = 0` and `lam * u x + G[u](x) ≤ ℓ x` for all `x`. -/
def IsSubsolutionENN (lam : ℝ) (ℓ u : X → ℝ≥0∞) : Prop :=
  (⨅ x, u x) = 0 ∧ ∀ x, ENNReal.ofReal lam * u x + globalSlopeENN u x ≤ ℓ x

theorem isSubsolutionENN_def (lam : ℝ) (ℓ u : X → ℝ≥0∞) :
    IsSubsolutionENN lam ℓ u =
      ((⨅ x, u x) = 0 ∧ ∀ x, ENNReal.ofReal lam * u x + globalSlopeENN u x ≤ ℓ x) := by rfl

@[simp, grind =]
theorem isSubsolutionENN_iff {lam : ℝ} {ℓ u : X → ℝ≥0∞} :
    IsSubsolutionENN lam ℓ u ↔
      (⨅ x, u x) = 0 ∧ ∀ x, ENNReal.ofReal lam * u x + globalSlopeENN u x ≤ ℓ x := Iff.rfl

/-- Pointwise supersolution of the (discounted) global Eikonal equation with extended nonnegative
data `ℓ : X → ℝ≥0∞`: `v` is lower semicontinuous, `⨅ x, v x = 0`, and
`ℓ x ≤ lam * v x + G[v](x)` for all `x`. -/
def IsSupersolutionENN (lam : ℝ) (ℓ v : X → ℝ≥0∞) : Prop :=
  LowerSemicontinuous v ∧ (⨅ x, v x) = 0 ∧
    ∀ x, ℓ x ≤ ENNReal.ofReal lam * v x + globalSlopeENN v x

theorem isSupersolutionENN_def (lam : ℝ) (ℓ v : X → ℝ≥0∞) :
    IsSupersolutionENN lam ℓ v = (LowerSemicontinuous v ∧ (⨅ x, v x) = 0 ∧
      ∀ x, ℓ x ≤ ENNReal.ofReal lam * v x + globalSlopeENN v x) := by rfl

@[simp, grind =]
theorem isSupersolutionENN_iff {lam : ℝ} {ℓ v : X → ℝ≥0∞} :
    IsSupersolutionENN lam ℓ v ↔ LowerSemicontinuous v ∧ (⨅ x, v x) = 0 ∧
      ∀ x, ℓ x ≤ ENNReal.ofReal lam * v x + globalSlopeENN v x := Iff.rfl

/-- Pointwise solution of the (discounted) global Eikonal equation with extended nonnegative data
`ℓ : X → ℝ≥0∞`: both a subsolution and a supersolution. -/
def IsSolutionENN (lam : ℝ) (ℓ u : X → ℝ≥0∞) : Prop :=
  IsSubsolutionENN lam ℓ u ∧ IsSupersolutionENN lam ℓ u

theorem isSolutionENN_def (lam : ℝ) (ℓ u : X → ℝ≥0∞) :
    IsSolutionENN lam ℓ u = (IsSubsolutionENN lam ℓ u ∧ IsSupersolutionENN lam ℓ u) := by rfl

@[simp, grind =]
theorem isSolutionENN_iff {lam : ℝ} {ℓ u : X → ℝ≥0∞} :
    IsSolutionENN lam ℓ u ↔ IsSubsolutionENN lam ℓ u ∧ IsSupersolutionENN lam ℓ u := Iff.rfl

theorem isSolutionENN_iff_eq {lam : ℝ} {ℓ u : X → ℝ≥0∞} :
    IsSolutionENN lam ℓ u ↔ LowerSemicontinuous u ∧ (⨅ x, u x) = 0 ∧
      ∀ x, ENNReal.ofReal lam * u x + globalSlopeENN u x = ℓ x := by
  rw [isSolutionENN_iff, isSubsolutionENN_iff, isSupersolutionENN_iff]
  exact ⟨fun ⟨⟨hinf, hle⟩, hlsc, _, hge⟩ ↦ ⟨hlsc, hinf, fun x ↦ le_antisymm (hle x) (hge x)⟩,
    fun ⟨hlsc, hinf, heq⟩ ↦ ⟨⟨hinf, fun x ↦ (heq x).le⟩, hlsc, hinf, fun x ↦ (heq x).ge⟩⟩

/-- On a nonempty metric space, the zero function is always a subsolution of the (discounted)
global Eikonal equation. -/
theorem isSubsolutionENN_zero [Nonempty X] (lam : ℝ) (ℓ : X → ℝ≥0∞) :
    IsSubsolutionENN lam ℓ 0 := by simp [isSubsolutionENN_iff]

/-- Pointwise subsolution of the (discounted) global Eikonal equation for real-valued data
`ℓ : X → ℝ` and `[0, +∞]`-valued candidate `u : X → ℝ≥0∞`. -/
def IsSubsolution (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) : Prop :=
  (⨅ x, u x) = 0 ∧ ∀ x, ENNReal.ofReal lam * u x + globalSlopeENN u x ≤ ENNReal.ofReal (ℓ x)

theorem isSubsolution_def (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) :
    IsSubsolution lam ℓ u = ((⨅ x, u x) = 0 ∧
      ∀ x, ENNReal.ofReal lam * u x + globalSlopeENN u x ≤ ENNReal.ofReal (ℓ x)) := by rfl

@[simp, grind =]
theorem isSubsolution_iff {lam : ℝ} {ℓ : X → ℝ} {u : X → ℝ≥0∞} :
    IsSubsolution lam ℓ u ↔ (⨅ x, u x) = 0 ∧
      ∀ x, ENNReal.ofReal lam * u x + globalSlopeENN u x ≤ ENNReal.ofReal (ℓ x) := Iff.rfl

theorem isSubsolution_iff_isSubsolutionENN {lam : ℝ} {ℓ : X → ℝ} {u : X → ℝ≥0∞} :
    IsSubsolution lam ℓ u ↔ IsSubsolutionENN lam (fun x ↦ ENNReal.ofReal (ℓ x)) u := Iff.rfl

/-- Pointwise supersolution of the (discounted) global Eikonal equation for real-valued data
`ℓ : X → ℝ` and `[0, +∞]`-valued candidate `v : X → ℝ≥0∞`. -/
def IsSupersolution (lam : ℝ) (ℓ : X → ℝ) (v : X → ℝ≥0∞) : Prop :=
  LowerSemicontinuous v ∧ (⨅ x, v x) = 0 ∧
    ∀ x, ENNReal.ofReal (ℓ x) ≤ ENNReal.ofReal lam * v x + globalSlopeENN v x

theorem isSupersolution_def (lam : ℝ) (ℓ : X → ℝ) (v : X → ℝ≥0∞) :
    IsSupersolution lam ℓ v = (LowerSemicontinuous v ∧ (⨅ x, v x) = 0 ∧
      ∀ x, ENNReal.ofReal (ℓ x) ≤ ENNReal.ofReal lam * v x + globalSlopeENN v x) := by rfl

@[simp, grind =]
theorem isSupersolution_iff {lam : ℝ} {ℓ : X → ℝ} {v : X → ℝ≥0∞} :
    IsSupersolution lam ℓ v ↔ LowerSemicontinuous v ∧ (⨅ x, v x) = 0 ∧
      ∀ x, ENNReal.ofReal (ℓ x) ≤ ENNReal.ofReal lam * v x + globalSlopeENN v x := Iff.rfl

theorem isSupersolution_iff_isSupersolutionENN {lam : ℝ} {ℓ : X → ℝ} {v : X → ℝ≥0∞} :
    IsSupersolution lam ℓ v ↔ IsSupersolutionENN lam (fun x ↦ ENNReal.ofReal (ℓ x)) v := Iff.rfl

/-- Pointwise solution of the (discounted) global Eikonal equation for real-valued data
`ℓ : X → ℝ` and `[0, +∞]`-valued candidate `u : X → ℝ≥0∞`. -/
def IsSolution (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) : Prop :=
  IsSubsolution lam ℓ u ∧ IsSupersolution lam ℓ u

theorem isSolution_def (lam : ℝ) (ℓ : X → ℝ) (u : X → ℝ≥0∞) :
    IsSolution lam ℓ u = (IsSubsolution lam ℓ u ∧ IsSupersolution lam ℓ u) := by rfl

@[simp, grind =]
theorem isSolution_iff {lam : ℝ} {ℓ : X → ℝ} {u : X → ℝ≥0∞} :
    IsSolution lam ℓ u ↔ IsSubsolution lam ℓ u ∧ IsSupersolution lam ℓ u := Iff.rfl

theorem isSolution_iff_isSolutionENN {lam : ℝ} {ℓ : X → ℝ} {u : X → ℝ≥0∞} :
    IsSolution lam ℓ u ↔ IsSolutionENN lam (fun x ↦ ENNReal.ofReal (ℓ x)) u := Iff.rfl

theorem isSolution_iff_eq {lam : ℝ} {ℓ : X → ℝ} {u : X → ℝ≥0∞} :
    IsSolution lam ℓ u ↔ LowerSemicontinuous u ∧ (⨅ x, u x) = 0 ∧
      ∀ x, ENNReal.ofReal lam * u x + globalSlopeENN u x = ENNReal.ofReal (ℓ x) :=
  isSolutionENN_iff_eq

/-- On a nonempty metric space, the zero function is always a subsolution of the (discounted)
global Eikonal equation with real-valued data `ℓ`. -/
theorem isSubsolution_zero [Nonempty X] (lam : ℝ) (ℓ : X → ℝ) : IsSubsolution lam ℓ 0 :=
  isSubsolutionENN_zero lam (fun x ↦ ENNReal.ofReal (ℓ x))

/-- Pointwise subsolution of the (discounted) global Eikonal equation for finite real-valued
functions `u : X → ℝ`: `IsGLB (range u) 0` and `lam * u x + G[u](x) ≤ ℓ x` for all `x`. -/
def IsRealSubsolution (lam : ℝ) (ℓ u : X → ℝ) : Prop :=
  IsGLB (range u) 0 ∧
    ∀ x, ENNReal.ofReal (lam * u x) + globalSlope (fun y ↦ (u y : EReal)) x ≤ ENNReal.ofReal (ℓ x)

theorem isRealSubsolution_def (lam : ℝ) (ℓ u : X → ℝ) :
    IsRealSubsolution lam ℓ u = (IsGLB (range u) 0 ∧
      ∀ x, ENNReal.ofReal (lam * u x) + globalSlope (fun y ↦ (u y : EReal)) x ≤
        ENNReal.ofReal (ℓ x)) := by rfl

@[simp, grind =]
theorem isRealSubsolution_iff {lam : ℝ} {ℓ u : X → ℝ} :
    IsRealSubsolution lam ℓ u ↔ IsGLB (range u) 0 ∧
      ∀ x, ENNReal.ofReal (lam * u x) + globalSlope (fun y ↦ (u y : EReal)) x ≤
        ENNReal.ofReal (ℓ x) := Iff.rfl

/-- Pointwise supersolution of the (discounted) global Eikonal equation for finite real-valued
functions `v : X → ℝ`: `v` is lower semicontinuous, `IsGLB (range v) 0`, and
`ℓ x ≤ lam * v x + G[v](x)` for all `x`. -/
def IsRealSupersolution (lam : ℝ) (ℓ v : X → ℝ) : Prop :=
  LowerSemicontinuous v ∧ IsGLB (range v) 0 ∧
    ∀ x, ENNReal.ofReal (ℓ x) ≤ ENNReal.ofReal (lam * v x) + globalSlope (fun y ↦ (v y : EReal)) x

theorem isRealSupersolution_def (lam : ℝ) (ℓ v : X → ℝ) :
    IsRealSupersolution lam ℓ v = (LowerSemicontinuous v ∧ IsGLB (range v) 0 ∧
      ∀ x, ENNReal.ofReal (ℓ x) ≤
        ENNReal.ofReal (lam * v x) + globalSlope (fun y ↦ (v y : EReal)) x) := by rfl

@[simp, grind =]
theorem isRealSupersolution_iff {lam : ℝ} {ℓ v : X → ℝ} :
    IsRealSupersolution lam ℓ v ↔ LowerSemicontinuous v ∧ IsGLB (range v) 0 ∧
      ∀ x, ENNReal.ofReal (ℓ x) ≤
        ENNReal.ofReal (lam * v x) + globalSlope (fun y ↦ (v y : EReal)) x := Iff.rfl

/-- Pointwise solution of the (discounted) global Eikonal equation for finite real-valued
functions `u : X → ℝ`. -/
def IsRealSolution (lam : ℝ) (ℓ u : X → ℝ) : Prop :=
  IsRealSubsolution lam ℓ u ∧ IsRealSupersolution lam ℓ u

theorem isRealSolution_def (lam : ℝ) (ℓ u : X → ℝ) :
    IsRealSolution lam ℓ u = (IsRealSubsolution lam ℓ u ∧ IsRealSupersolution lam ℓ u) := by rfl

@[simp, grind =]
theorem isRealSolution_iff {lam : ℝ} {ℓ u : X → ℝ} :
    IsRealSolution lam ℓ u ↔ IsRealSubsolution lam ℓ u ∧ IsRealSupersolution lam ℓ u := Iff.rfl

theorem isRealSolution_iff_eq {lam : ℝ} {ℓ u : X → ℝ} :
    IsRealSolution lam ℓ u ↔ LowerSemicontinuous u ∧ IsGLB (range u) 0 ∧
      ∀ x, ENNReal.ofReal (lam * u x) + globalSlope (fun y ↦ (u y : EReal)) x =
        ENNReal.ofReal (ℓ x) := by
  rw [isRealSolution_iff, isRealSubsolution_iff, isRealSupersolution_iff]
  exact ⟨fun ⟨⟨hglb, hle⟩, hlsc, _, hge⟩ ↦ ⟨hlsc, hglb, fun x ↦ le_antisymm (hle x) (hge x)⟩,
    fun ⟨hlsc, hglb, heq⟩ ↦ ⟨⟨hglb, fun x ↦ (heq x).le⟩, hlsc, hglb, fun x ↦ (heq x).ge⟩⟩

/-! ### Regularity and bridge lemmas for sub- and supersolutions -/

/-- Every subsolution with finite right-hand side `ℓ : X → ℝ` has everywhere finite global slope. -/
theorem IsSubsolution.globalSlopeENN_ne_top {lam : ℝ} {ℓ : X → ℝ} {u : X → ℝ≥0∞}
    (hu : IsSubsolution lam ℓ u) (x : X) : globalSlopeENN u x ≠ ⊤ :=
  ((le_add_self.trans (hu.2 x)).trans_lt ENNReal.ofReal_lt_top).ne

/-- Every subsolution with finite right-hand side `ℓ : X → ℝ` is everywhere finite (`u x ≠ ⊤`). -/
theorem IsSubsolution.ne_top {lam : ℝ} {ℓ : X → ℝ} {u : X → ℝ≥0∞}
    (hu : IsSubsolution lam ℓ u) (x : X) : u x ≠ ⊤ :=
  ne_top_of_globalSlopeENN_ne_top (hu.globalSlopeENN_ne_top x)

/-- Existence of a subsolution forces the underlying metric space to be nonempty. -/
theorem IsSubsolution.nonempty {lam : ℝ} {ℓ : X → ℝ} {u : X → ℝ≥0∞}
    (hu : IsSubsolution lam ℓ u) : Nonempty X := by
  by_contra! hemp; exact ENNReal.top_ne_zero ((iInf_of_empty u).symm.trans hu.1)

/-- Every subsolution with finite right-hand side `ℓ : X → ℝ` is automatically lower
semicontinuous. -/
theorem IsSubsolution.lowerSemicontinuous {lam : ℝ} {ℓ : X → ℝ} {u : X → ℝ≥0∞}
    (hu : IsSubsolution lam ℓ u) : LowerSemicontinuous u :=
  lowerSemicontinuous_of_forall_globalSlopeENN_ne_top hu.globalSlopeENN_ne_top

/-- For `0 ≤ lam`, taking `.toReal` of an `ℝ≥0∞`-valued subsolution yields a finite real-valued
subsolution. -/
theorem IsSubsolution.isRealSubsolution_toReal {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ}
    {u : X → ℝ≥0∞} (hu : IsSubsolution lam ℓ u) :
    IsRealSubsolution lam ℓ (fun x ↦ (u x).toReal) := by
  rw [isRealSubsolution_iff]
  refine ⟨⟨?_, fun b hb ↦ ?_⟩, fun x ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩; exact ENNReal.toReal_nonneg
  · by_contra! hb0
    have hle : ENNReal.ofReal b ≤ ⨅ x, u x := le_iInf fun x ↦ by
      rw [← ENNReal.ofReal_toReal (hu.ne_top x)]
      exact ENNReal.ofReal_le_ofReal (hb (mem_range_self x))
    exact (not_le_of_gt (ENNReal.ofReal_pos.2 hb0)) (hu.1 ▸ hle)
  · rw [ENNReal.ofReal_mul hlam, ENNReal.ofReal_toReal (hu.ne_top x),
      globalSlope_toReal_eq_globalSlopeENN hu.ne_top x]; exact hu.2 x

/-- At any zero of `ℓ`, an `ℝ≥0∞`-valued subsolution vanishes. -/
theorem IsSubsolution.eq_zero_of_eq_zero {lam : ℝ} {ℓ : X → ℝ} {u : X → ℝ≥0∞}
    (hu : IsSubsolution lam ℓ u) {x : X} (hx : ℓ x = 0) : u x = 0 := by
  have hle0 : globalSlopeENN u x ≤ 0 := by
    have h := hu.2 x; rw [hx, ENNReal.ofReal_zero] at h; exact le_add_self.trans h
  exact nonpos_iff_eq_zero.1 ((le_iInf ((globalSlopeENN_eq_zero_iff (hu.ne_top x)).1
    (nonpos_iff_eq_zero.1 hle0))).trans_eq hu.1)

/-- For `0 ≤ lam` and nonnegative `u : X → ℝ`, `ENNReal.ofReal ∘ u` is an `ℝ≥0∞`-subsolution if
and only if `u` is a real-valued subsolution. -/
theorem isSubsolution_ofReal_iff {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ} (hu0 : ∀ x, 0 ≤ u x) :
    IsSubsolution lam ℓ (fun x ↦ ENNReal.ofReal (u x)) ↔ IsRealSubsolution lam ℓ u := by
  rw [isSubsolution_iff, isRealSubsolution_iff, iInf_ofReal_eq_zero_iff_isGLB hu0]
  refine and_congr_right' (forall_congr' fun x ↦ ?_)
  rw [← ENNReal.ofReal_mul hlam, globalSlopeENN_ofReal hu0 x]

/-- For `0 ≤ lam` and nonnegative `v : X → ℝ`, `ENNReal.ofReal ∘ v` is an `ℝ≥0∞`-supersolution if
and only if `v` is a real-valued supersolution. -/
theorem isSupersolution_ofReal_iff {lam : ℝ} (hlam : 0 ≤ lam) {ℓ v : X → ℝ} (hv0 : ∀ x, 0 ≤ v x) :
    IsSupersolution lam ℓ (fun x ↦ ENNReal.ofReal (v x)) ↔ IsRealSupersolution lam ℓ v := by
  rw [isSupersolution_iff, isRealSupersolution_iff, lowerSemicontinuous_ofReal_iff hv0,
    iInf_ofReal_eq_zero_iff_isGLB hv0]
  refine and_congr_right' (and_congr_right' (forall_congr' fun x ↦ ?_))
  rw [← ENNReal.ofReal_mul hlam, globalSlopeENN_ofReal hv0 x]

/-- For `0 ≤ lam` and nonnegative `u : X → ℝ`, `ENNReal.ofReal ∘ u` is an `ℝ≥0∞`-solution if and
only if `u` is a real-valued solution. -/
theorem isSolution_ofReal_iff {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ} (hu0 : ∀ x, 0 ≤ u x) :
    IsSolution lam ℓ (fun x ↦ ENNReal.ofReal (u x)) ↔ IsRealSolution lam ℓ u := by
  rw [isSolution_iff, isRealSolution_iff, isSubsolution_ofReal_iff hlam hu0,
    isSupersolution_ofReal_iff hlam hu0]

/-- Every real-valued subsolution is nonnegative everywhere. -/
theorem IsRealSubsolution.nonneg {lam : ℝ} {ℓ u : X → ℝ} (hu : IsRealSubsolution lam ℓ u) (x : X) :
    0 ≤ u x := hu.1.1 (mem_range_self x)

/-- Existence of a real-valued subsolution forces the underlying metric space to be nonempty. -/
theorem IsRealSubsolution.nonempty {lam : ℝ} {ℓ u : X → ℝ} (hu : IsRealSubsolution lam ℓ u) :
    Nonempty X := by
  by_contra! hemp
  have h1 : (1 : ℝ) ∈ lowerBounds (range u) := by rintro _ ⟨x, _⟩; exact hemp.elim x
  linarith [hu.1.2 h1]

/-- Every real-valued subsolution is automatically lower semicontinuous. -/
theorem IsRealSubsolution.lowerSemicontinuous {lam : ℝ} {ℓ u : X → ℝ}
    (hu : IsRealSubsolution lam ℓ u) : LowerSemicontinuous u :=
  lowerSemicontinuous_of_forall_globalSlope_ne_top fun x ↦
    ((le_add_self.trans (hu.2 x)).trans_lt ENNReal.ofReal_lt_top).ne

/-- At any zero of `ℓ`, a real-valued subsolution vanishes. -/
theorem IsRealSubsolution.eq_zero_of_eq_zero {lam : ℝ} {ℓ u : X → ℝ}
    (hu : IsRealSubsolution lam ℓ u) {x : X} (hx : ℓ x = 0) : u x = 0 := by
  have hle0 : globalSlope (fun y ↦ (u y : EReal)) x ≤ 0 := by
    have h := hu.2 x; rw [hx, ENNReal.ofReal_zero] at h; exact le_add_self.trans h
  have hlb : u x ∈ lowerBounds (range u) := by
    rintro _ ⟨y, rfl⟩; exact globalSlope_coe_eq_zero_iff.1 (nonpos_iff_eq_zero.1 hle0) y
  exact le_antisymm (hu.1.2 hlb) (hu.nonneg x)

/-! ### Critical decay sequence condition `(H₀)` -/

/-- Critical decay sequence condition `(H₀)` for real-valued data `ℓ : X → ℝ`: existence of a
sequence `x : ℕ → X` with `∑' n, ENNReal.ofReal (ℓ (x n)) * edist (x n) (x (n + 1)) < ⊤` and
`ℓ (x n) → 0`. -/
def HasCriticalDecaySeq (ℓ : X → ℝ) : Prop :=
  ∃ x : ℕ → X, (∑' n, ENNReal.ofReal (ℓ (x n)) * edist (x n) (x (n + 1))) < ⊤ ∧
    Tendsto (ℓ ∘ x) atTop (𝓝 0)

theorem hasCriticalDecaySeq_def (ℓ : X → ℝ) :
    HasCriticalDecaySeq ℓ = (∃ x : ℕ → X,
      (∑' n, ENNReal.ofReal (ℓ (x n)) * edist (x n) (x (n + 1))) < ⊤ ∧
      Tendsto (ℓ ∘ x) atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem hasCriticalDecaySeq_iff {ℓ : X → ℝ} :
    HasCriticalDecaySeq ℓ ↔ ∃ x : ℕ → X,
      (∑' n, ENNReal.ofReal (ℓ (x n)) * edist (x n) (x (n + 1))) < ⊤ ∧
      Tendsto (ℓ ∘ x) atTop (𝓝 0) := Iff.rfl

/-- Critical decay sequence condition `(H₀)` for extended nonnegative data `ℓ : X → ℝ≥0∞`. -/
def HasCriticalDecaySeqENN (ℓ : X → ℝ≥0∞) : Prop :=
  ∃ x : ℕ → X, (∑' n, ℓ (x n) * edist (x n) (x (n + 1))) < ⊤ ∧ Tendsto (ℓ ∘ x) atTop (𝓝 0)

theorem hasCriticalDecaySeqENN_def (ℓ : X → ℝ≥0∞) :
    HasCriticalDecaySeqENN ℓ = (∃ x : ℕ → X,
      (∑' n, ℓ (x n) * edist (x n) (x (n + 1))) < ⊤ ∧ Tendsto (ℓ ∘ x) atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem hasCriticalDecaySeqENN_iff {ℓ : X → ℝ≥0∞} :
    HasCriticalDecaySeqENN ℓ ↔ ∃ x : ℕ → X,
      (∑' n, ℓ (x n) * edist (x n) (x (n + 1))) < ⊤ ∧ Tendsto (ℓ ∘ x) atTop (𝓝 0) := Iff.rfl

/-- For nonnegative `ℓ : X → ℝ`, `ENNReal.ofReal ∘ ℓ` satisfies `HasCriticalDecaySeqENN` if and
only if `ℓ` satisfies `HasCriticalDecaySeq`. -/
theorem hasCriticalDecaySeqENN_ofReal_iff {ℓ : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) :
    HasCriticalDecaySeqENN (fun x ↦ ENNReal.ofReal (ℓ x)) ↔ HasCriticalDecaySeq ℓ := by
  rw [hasCriticalDecaySeqENN_iff, hasCriticalDecaySeq_iff]
  refine exists_congr fun x ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hreal : Tendsto (fun n ↦ (ENNReal.ofReal (ℓ (x n))).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    exact hreal.congr fun n ↦ ENNReal.toReal_ofReal (hℓ (x n))
  · simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp h

/-- If `ℓ : X → ℝ` vanishes at some point `x₀`, then `HasCriticalDecaySeq ℓ` holds via the
constant sequence at `x₀`. -/
theorem HasCriticalDecaySeq.of_exists_eq_zero {ℓ : X → ℝ} (h : ∃ x₀, ℓ x₀ = 0) :
    HasCriticalDecaySeq ℓ := by
  obtain ⟨x₀, hx₀⟩ := h; exact ⟨fun _ ↦ x₀, by simp, by simp [Function.comp_def, hx₀]⟩

/-- If `ℓ : X → ℝ≥0∞` vanishes at some point `x₀`, then `HasCriticalDecaySeqENN ℓ` holds via the
constant sequence at `x₀`. -/
theorem HasCriticalDecaySeqENN.of_exists_eq_zero {ℓ : X → ℝ≥0∞} (h : ∃ x₀, ℓ x₀ = 0) :
    HasCriticalDecaySeqENN ℓ := by
  obtain ⟨x₀, hx₀⟩ := h; exact ⟨fun _ ↦ x₀, by simp, by simp [Function.comp_def, hx₀]⟩

/-- On a complete metric space, existence of a solution to the undiscounted global Eikonal
equation `G[u] = ℓ` with `ℓ ≥ 0` implies `HasCriticalDecaySeq ℓ`. -/
theorem IsSolution.hasCriticalDecaySeq [CompleteSpace X] {ℓ : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) {u : X → ℝ≥0∞} (hu : IsSolution 0 ℓ u) : HasCriticalDecaySeq ℓ := by
  obtain ⟨x₀⟩ := hu.1.nonempty; obtain ⟨hlsc, _, heq⟩ := isSolution_iff_eq.1 hu
  obtain ⟨z, hz_lim, hz_sum⟩ :=
    exists_globalSlopeENN_tendsto_zero_tsum_lt_top hlsc ⟨x₀, hu.1.ne_top x₀⟩
  have hslope_eq : ∀ y, globalSlopeENN u y = ENNReal.ofReal (ℓ y) := fun y ↦ by simpa using heq y
  rw [← hasCriticalDecaySeqENN_ofReal_iff hℓ, hasCriticalDecaySeqENN_iff]
  exact ⟨z, by simpa only [← hslope_eq] using hz_sum,
    by simpa only [Function.comp_def, ← hslope_eq] using hz_lim⟩

/-- On a complete metric space, existence of a real-valued solution to the undiscounted global
Eikonal equation `G[u] = ℓ` with `ℓ ≥ 0` implies `HasCriticalDecaySeq ℓ`. -/
theorem IsRealSolution.hasCriticalDecaySeq [CompleteSpace X] {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : IsRealSolution 0 ℓ u) : HasCriticalDecaySeq ℓ :=
  ((isSolution_ofReal_iff le_rfl hu.1.nonneg).2 hu).hasCriticalDecaySeq hℓ

end EikonalDefs

end Papers.arxiv_2410_00530
