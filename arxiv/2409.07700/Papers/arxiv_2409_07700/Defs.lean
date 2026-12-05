module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. J. van Wijk, Samuel Coogan, Tamas
   G. Molnar, Manoranjan Majji, Kerianne L. Hobbs, "Disturbance-Robust Backup Control Barrier
   Functions: Safety Under Uncertain Dynamics", arXiv:2409.07700 (v1),
   https://arxiv.org/abs/2409.07700v1, DOI: https://doi.org/10.1109/LCSYS.2024.3514998. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Probability.Cdf.LatticeOscillation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Core Definitions for Disturbance-Robust Backup Control Barrier Functions

Foundational definitions and API lemmas for `arXiv:2409.07700v1`, stated on canonical `Mathlib`
and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `ODE.IsClassKInf`,
`ODE.IsForwardInvariantOn`, `ODE.IsLocalForwardODESol`, `ODE.IsGlobalForwardODESol`,
`ProbabilityTheory.IsPiecewiseContinuous`, and `gronwallBound`).

## Main declarations

* **Control-affine dynamics and barrier sets**: `affineField`, `closedLoopField`, `superlevelSet`,
  `lieDeriv`, `IsCBF`, `IsExtendedClassKInf`.
* **Piecewise-continuous disturbances and solutions**: `IsPiecewiseContinuousOn`,
  `IsPiecewiseContinuousVec`, `IsPiecewiseODESolOn`, `IsGlobalPiecewiseODESol`.
* **Backup flows and invariant/tightened sets**: `nominalBackupSet`, `disturbedBackupSetOf`,
  `robustDisturbedBackupSet`, `tightenedBackupSet`, `IsRobustBackupInvariant`,
  `sensitivityMap`, `robustnessTerm`, `gronwallDeviationBound`, `contractionDeviationBound`.
* **Pointwise CBF-QP and DR-bCBF-QP formulations**: `IsQuadraticMinOn`, `cbfQPFeasibleSet`,
  `IsCBFQPMinimizer`, `drbCBFQPFeasibleSet`, `IsDRbCBFQPMinimizer`.

## Source correspondence

* `sections/03_Preliminaries.tex`:
  control-affine dynamics, superlevel safe/backup sets, CBF definition, nominal backup set
  $\mathcal{C}_{\mathrm{BI}}$, sensitivity map $\Phi^n_{\mathrm{b}}$, and `(CBF-QP)`.
* `sections/04_DisturbanceRobustness.tex`:
  piecewise-continuous disturbances and ODE trajectories, disturbed and tightened backup sets
  $\mathcal{C}_{\mathrm{D}}$ and $\mathcal{C}_{\mathrm{I}}$, Grönwall and contraction flow-deviation
  bounds, robustness margins $\eta, \eta_{\mathrm{b}}$, and `(DR-bCBF-QP)`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement notes.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_07700

/-! ## 1. Control-Affine Systems, Safe Superlevel Sets, and CBFs -/

section ControlAffine

variable {n m : ℕ}

/-- Control-affine vector field `f x + (g x).toEuclideanLin u` on `EuclideanSpace ℝ (Fin n)` with
input `u : EuclideanSpace ℝ (Fin m)`. -/
noncomputable def affineField (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  f x + (g x).toEuclideanLin u

/-- Definitional equality for `affineField`. -/
theorem affineField_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    affineField f g u x = f x + (g x).toEuclideanLin u := rfl

@[simp, grind =]
theorem affineField_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    affineField f g u x = f x + (g x).toEuclideanLin u := rfl

/-- Closed-loop vector field `x ↦ affineField f g (k x) x` under feedback `k`. -/
noncomputable def closedLoopField (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  affineField f g (k x) x

/-- Definitional equality for `closedLoopField`. -/
theorem closedLoopField_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopField f g k x = affineField f g (k x) x := rfl

@[simp, grind =]
theorem closedLoopField_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    closedLoopField f g k x = f x + (g x).toEuclideanLin (k x) := rfl

end ControlAffine

section SuperlevelSets

variable {E : Type*}

/-- Zero-superlevel set `{x ∈ X | 0 ≤ h x}` associated to a domain `X : Set E` and scalar
barrier `h : E → ℝ`. -/
def superlevelSet (X : Set E) (h : E → ℝ) : Set E := {x ∈ X | 0 ≤ h x}

/-- Definitional equality for `superlevelSet`. -/
theorem superlevelSet_def (X : Set E) (h : E → ℝ) :
    superlevelSet X h = {x ∈ X | 0 ≤ h x} := rfl

@[simp, grind =]
theorem mem_superlevelSet_iff {X : Set E} {h : E → ℝ} {x : E} :
    x ∈ superlevelSet X h ↔ x ∈ X ∧ 0 ≤ h x := Iff.rfl

/-- `superlevelSet X h` is a subset of the ambient domain `X`. -/
theorem superlevelSet_subset (X : Set E) (h : E → ℝ) : superlevelSet X h ⊆ X :=
  fun _ hx ↦ hx.1

/-- `superlevelSet` is closed whenever `X` is closed and `h` is continuous on `X`. -/
theorem isClosed_superlevelSet [TopologicalSpace E] {X : Set E} {h : E → ℝ}
    (hX : IsClosed X) (hh : ContinuousOn h X) : IsClosed (superlevelSet X h) := by
  have heq : superlevelSet X h = X ∩ h ⁻¹' Ici 0 := by ext x; simp
  rw [heq]
  exact hh.preimage_isClosed_of_isClosed hX isClosed_Ici

end SuperlevelSets

section LieDerivativeAndCBF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lie derivative `fderiv ℝ h x (v x)` of a scalar function `h : E → ℝ` along `v : E → E`. -/
noncomputable def lieDeriv (v : E → E) (h : E → ℝ) (x : E) : ℝ := fderiv ℝ h x (v x)

/-- Definitional equality for `lieDeriv`. -/
theorem lieDeriv_def (v : E → E) (h : E → ℝ) (x : E) :
    lieDeriv v h x = fderiv ℝ h x (v x) := rfl

@[simp, grind =]
theorem lieDeriv_apply (v : E → E) (h : E → ℝ) (x : E) :
    lieDeriv v h x = fderiv ℝ h x (v x) := rfl

/-- On a real Hilbert space, `lieDeriv v h x` equals `⟪gradient h x, v x⟫_ℝ`. -/
theorem lieDeriv_eq_inner_gradient {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : H → H) (h : H → ℝ) (x : H) :
    lieDeriv v h x = ⟪gradient h x, v x⟫_ℝ := by
  rw [lieDeriv_apply, ← toDual_gradient, InnerProductSpace.toDual_apply_apply]

/-- Control barrier function condition for `h` on `superlevelSet X h` with respect to the
control-affine system `affineField f g` and admissible input set `U`. -/
def IsCBF {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧
    ∀ x ∈ superlevelSet X h,
      -α (h x) ≤ sSup ((fun u ↦ fderiv ℝ h x (affineField f g u x)) '' U)

/-- Definitional equality for `IsCBF`. -/
theorem isCBF_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin n))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsCBF f g X U h =
      (∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧
        ∀ x ∈ superlevelSet X h,
          -α (h x) ≤ sSup ((fun u ↦ fderiv ℝ h x (affineField f g u x)) '' U)) := rfl

theorem isCBF_iff {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsCBF f g X U h ↔
      ∃ α : ℝ → ℝ, ODE.IsClassKInf α ∧
        ∀ x ∈ superlevelSet X h,
          -α (h x) ≤ sSup ((fun u ↦ fderiv ℝ h x (affineField f g u x)) '' U) := Iff.rfl

/-- Extended class-$\mathcal{K}_\infty$ function on all of `ℝ`: continuous, vanishing at `0`,
strictly increasing on `ℝ`, and diverging to `±∞` at `±∞`. -/
def IsExtendedClassKInf (α : ℝ → ℝ) : Prop :=
  Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop ∧ Tendsto α atBot atBot

/-- Definitional equality for `IsExtendedClassKInf`. -/
theorem isExtendedClassKInf_def (α : ℝ → ℝ) :
    IsExtendedClassKInf α =
      (Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop ∧
        Tendsto α atBot atBot) := rfl

@[simp, grind =]
theorem isExtendedClassKInf_iff {α : ℝ → ℝ} :
    IsExtendedClassKInf α ↔
      Continuous α ∧ α 0 = 0 ∧ StrictMono α ∧ Tendsto α atTop atTop ∧ Tendsto α atBot atBot :=
  Iff.rfl

/-- Every extended class-$\mathcal{K}_\infty$ function is a class-$\mathcal{K}_\infty$ function
on `[0, ∞)`. -/
theorem IsExtendedClassKInf.isClassKInf {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) :
    ODE.IsClassKInf α :=
  ⟨⟨hα.1.continuousOn, hα.2.1, hα.2.2.1.strictMonoOn _⟩, hα.2.2.2.1⟩

/-- Extended class-$\mathcal{K}_\infty$ functions take negative values on negative inputs. -/
theorem IsExtendedClassKInf.neg_of_neg {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) {r : ℝ}
    (hr : r < 0) : α r < 0 :=
  hα.2.1 ▸ hα.2.2.1 hr

/-- Extended class-$\mathcal{K}_\infty$ functions satisfy `α r ≤ 0` for `r ≤ 0`. -/
theorem IsExtendedClassKInf.nonpos_of_nonpos {α : ℝ → ℝ} (hα : IsExtendedClassKInf α) {r : ℝ}
    (hr : r ≤ 0) : α r ≤ 0 :=
  hα.2.1 ▸ hα.2.2.1.monotone hr

/-- Positive linear functions `r ↦ c * r` (`0 < c`) are extended class-$\mathcal{K}_\infty$. -/
theorem isExtendedClassKInf_mul_left {c : ℝ} (hc : 0 < c) :
    IsExtendedClassKInf (fun r ↦ c * r) :=
  ⟨continuous_const.mul continuous_id, mul_zero c,
    fun _ _ hab ↦ mul_lt_mul_of_pos_left hab hc,
    Tendsto.const_mul_atTop hc tendsto_id,
    Tendsto.const_mul_atBot hc tendsto_id⟩

end LieDerivativeAndCBF

/-! ## 2. Piecewise-Continuous Disturbances and Piecewise ODE Solutions -/

section PiecewiseContinuous

variable {E : Type*} [NormedAddCommGroup E]

/-- A vector-valued curve `d : ℝ → E` is piecewise continuous on `[a, b]` if `‖d ·‖` is bounded
above on `[a, b]` and `d` is continuous outside a finite set `s : Finset ℝ`. -/
def IsPiecewiseContinuousOn (d : ℝ → E) (a b : ℝ) : Prop :=
  BddAbove ((fun t ↦ ‖d t‖) '' Icc a b) ∧ ∃ s : Finset ℝ, ContinuousOn d (Icc a b \ (s : Set ℝ))

/-- A vector-valued disturbance `d : ℝ → E` is piecewise continuous if it is piecewise continuous
on every compact interval `[a, b]`. -/
def IsPiecewiseContinuousVec (d : ℝ → E) : Prop :=
  ∀ a b : ℝ, IsPiecewiseContinuousOn d a b

/-- Definitional equality for `IsPiecewiseContinuousOn`. -/
theorem isPiecewiseContinuousOn_def (d : ℝ → E) (a b : ℝ) :
    IsPiecewiseContinuousOn d a b =
      (BddAbove ((fun t ↦ ‖d t‖) '' Icc a b) ∧
        ∃ s : Finset ℝ, ContinuousOn d (Icc a b \ (s : Set ℝ))) := rfl

@[simp, grind =]
theorem isPiecewiseContinuousOn_iff {d : ℝ → E} {a b : ℝ} :
    IsPiecewiseContinuousOn d a b ↔
      BddAbove ((fun t ↦ ‖d t‖) '' Icc a b) ∧
        ∃ s : Finset ℝ, ContinuousOn d (Icc a b \ (s : Set ℝ)) := Iff.rfl

/-- Definitional equality for `IsPiecewiseContinuousVec`. -/
theorem isPiecewiseContinuousVec_def (d : ℝ → E) :
    IsPiecewiseContinuousVec d = (∀ a b : ℝ, IsPiecewiseContinuousOn d a b) := rfl

@[simp, grind =]
theorem isPiecewiseContinuousVec_iff {d : ℝ → E} :
    IsPiecewiseContinuousVec d ↔ ∀ a b : ℝ, IsPiecewiseContinuousOn d a b := Iff.rfl

/-- Scalar specialization: `IsPiecewiseContinuousVec` coincides with
`ProbabilityTheory.IsPiecewiseContinuous` on `ℝ`. -/
theorem isPiecewiseContinuousVec_iff_real {d : ℝ → ℝ} :
    IsPiecewiseContinuousVec d ↔ ProbabilityTheory.IsPiecewiseContinuous d := by
  simp only [isPiecewiseContinuousVec_iff, isPiecewiseContinuousOn_iff,
    ProbabilityTheory.isPiecewiseContinuous_iff, Real.norm_eq_abs]

/-- Every continuous vector-valued function is piecewise continuous. -/
theorem IsPiecewiseContinuousVec.of_continuous {d : ℝ → E} (hd : Continuous d) :
    IsPiecewiseContinuousVec d := fun _ _ ↦
  ⟨(isCompact_Icc.image hd.norm).bddAbove, ∅, by simpa using hd.continuousOn⟩

/-- Constant vector-valued disturbances are piecewise continuous. -/
theorem isPiecewiseContinuousVec_const (c : E) :
    IsPiecewiseContinuousVec (fun _ : ℝ ↦ c) :=
  IsPiecewiseContinuousVec.of_continuous continuous_const

/-- Pointwise sum preserves `IsPiecewiseContinuousVec`. -/
theorem IsPiecewiseContinuousVec.add {d₁ d₂ : ℝ → E} (h₁ : IsPiecewiseContinuousVec d₁)
    (h₂ : IsPiecewiseContinuousVec d₂) : IsPiecewiseContinuousVec (fun t ↦ d₁ t + d₂ t) := by
  classical
  intro a b
  obtain ⟨⟨M₁, hM₁⟩, s₁, hc₁⟩ := h₁ a b
  obtain ⟨⟨M₂, hM₂⟩, s₂, hc₂⟩ := h₂ a b
  refine ⟨⟨M₁ + M₂, ?_⟩, s₁ ∪ s₂, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (norm_add_le (d₁ t) (d₂ t)).trans (add_le_add (hM₁ ⟨t, ht, rfl⟩) (hM₂ ⟨t, ht, rfl⟩))
  · exact (hc₁.mono (sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_left))).add
      (hc₂.mono (sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_right)))

/-- Time translation preserves `IsPiecewiseContinuousVec`. -/
theorem IsPiecewiseContinuousVec.comp_add {d : ℝ → E} (hd : IsPiecewiseContinuousVec d) (ϑ : ℝ) :
    IsPiecewiseContinuousVec (fun t ↦ d (t + ϑ)) := by
  intro a b
  obtain ⟨⟨M, hM⟩, s, hc⟩ := hd (a + ϑ) (b + ϑ)
  refine ⟨⟨M, ?_⟩, s.image (fun r ↦ r - ϑ), ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hM ⟨t + ϑ, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  · refine hc.comp (continuous_id.add continuous_const).continuousOn fun t ht ↦ ?_
    refine ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, fun hmem ↦ ht.2 ?_⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨t + ϑ, hmem, by ring⟩)

/-- Splicing two piecewise-continuous disturbances at a breakpoint `ϑ` preserves
`IsPiecewiseContinuousVec`. -/
theorem IsPiecewiseContinuousVec.splice {d₁ d₂ : ℝ → E} (h₁ : IsPiecewiseContinuousVec d₁)
    (h₂ : IsPiecewiseContinuousVec d₂) (ϑ : ℝ) :
    IsPiecewiseContinuousVec (fun t ↦ if t < ϑ then d₁ t else d₂ t) := by
  classical
  intro a b
  obtain ⟨⟨M₁, hM₁⟩, s₁, hc₁⟩ := h₁ a b
  obtain ⟨⟨M₂, hM₂⟩, s₂, hc₂⟩ := h₂ a b
  refine ⟨⟨max M₁ M₂, ?_⟩, insert ϑ (s₁ ∪ s₂), ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    dsimp only
    split_ifs
    · exact (hM₁ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    · exact (hM₂ ⟨t, ht, rfl⟩).trans (le_max_right _ _)
  · intro t ht
    have hne : t ≠ ϑ := fun heq ↦ ht.2 (by simp [heq])
    have ht₁ : t ∈ Icc a b \ (s₁ : Set ℝ) :=
      ⟨ht.1, fun hmem ↦ ht.2 (by simp [hmem])⟩
    have ht₂ : t ∈ Icc a b \ (s₂ : Set ℝ) :=
      ⟨ht.1, fun hmem ↦ ht.2 (by simp [hmem])⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcont : ContinuousWithinAt d₁ (Icc a b \ ↑(insert ϑ (s₁ ∪ s₂))) t :=
        (hc₁ t ht₁).mono (sdiff_subset_sdiff_right (Finset.coe_subset.mpr (by
          intro x hx; simp [hx])))
      refine hcont.congr_of_eventuallyEq ?_ (by simp [hlt])
      have hmem_nhds : Iio ϑ ∈ 𝓝[Icc a b \ ↑(insert ϑ (s₁ ∪ s₂))] t :=
        nhdsWithin_le_nhds (Iio_mem_nhds hlt)
      exact Filter.eventually_of_mem hmem_nhds fun u hu ↦ by simp [Set.mem_Iio.mp hu]
    · have hcont : ContinuousWithinAt d₂ (Icc a b \ ↑(insert ϑ (s₁ ∪ s₂))) t :=
        (hc₂ t ht₂).mono (sdiff_subset_sdiff_right (Finset.coe_subset.mpr (by
          intro x hx; simp [hx])))
      refine hcont.congr_of_eventuallyEq ?_ (by simp [not_lt.mpr hgt.le])
      have hmem_nhds : Ioi ϑ ∈ 𝓝[Icc a b \ ↑(insert ϑ (s₁ ∪ s₂))] t :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hgt)
      exact Filter.eventually_of_mem hmem_nhds fun u hu ↦ by
        simp [not_lt.mpr (Set.mem_Ioi.mp hu).le]

/-- Restricting a piecewise-continuous disturbance `d` on `[a, b]` yields
`IsPiecewiseContinuousOn` on any subinterval `[c, d'] ⊆ [a, b]`. -/
theorem IsPiecewiseContinuousOn.mono {d : ℝ → E} {a b c d' : ℝ}
    (hd : IsPiecewiseContinuousOn d a b) (hca : a ≤ c) (hdb : d' ≤ b) :
    IsPiecewiseContinuousOn d c d' := by
  obtain ⟨hbd, s, hc⟩ := hd
  exact ⟨hbd.mono (Set.image_mono (Icc_subset_Icc hca hdb)), s,
    hc.mono (sdiff_subset_sdiff_left (Icc_subset_Icc hca hdb))⟩

end PiecewiseContinuous

section PiecewiseSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `γ : ℝ → E` solves $\dot x = v(x) + d(t)$ inside `X` on `[a, b]` with `γ a = x₀`
if `a ≤ b`, `γ a = x₀`, `γ` is continuous on `[a, b]`, `γ(t) ∈ X` on `[a, b]`, and `γ` has
classical derivative `v (γ t) + d t` at all `t ∈ (a, b)` outside a finite set `s`. -/
def IsPiecewiseODESolOn (v : E → E) (d : ℝ → E) (X : Set E) (x₀ : E) (a b : ℝ)
    (γ : ℝ → E) : Prop :=
  a ≤ b ∧ γ a = x₀ ∧ ContinuousOn γ (Icc a b) ∧ (∀ t ∈ Icc a b, γ t ∈ X) ∧
    ∃ s : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt γ (v (γ t) + d t) t

/-- Definitional equality for `IsPiecewiseODESolOn`. -/
theorem isPiecewiseODESolOn_def (v : E → E) (d : ℝ → E) (X : Set E) (x₀ : E) (a b : ℝ)
    (γ : ℝ → E) :
    IsPiecewiseODESolOn v d X x₀ a b γ =
      (a ≤ b ∧ γ a = x₀ ∧ ContinuousOn γ (Icc a b) ∧ (∀ t ∈ Icc a b, γ t ∈ X) ∧
        ∃ s : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt γ (v (γ t) + d t) t) := rfl

@[grind =]
theorem isPiecewiseODESolOn_iff {v : E → E} {d : ℝ → E} {X : Set E} {x₀ : E} {a b : ℝ}
    {γ : ℝ → E} :
    IsPiecewiseODESolOn v d X x₀ a b γ ↔
      a ≤ b ∧ γ a = x₀ ∧ ContinuousOn γ (Icc a b) ∧ (∀ t ∈ Icc a b, γ t ∈ X) ∧
        ∃ s : Finset ℝ, ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt γ (v (γ t) + d t) t := Iff.rfl

/-- A global forward solution of $\dot x = v(x) + d(t)$ inside `X` starting at `x₀` is a curve
that solves `IsPiecewiseODESolOn v d X x₀ 0 T` for every `T ≥ 0`. -/
def IsGlobalPiecewiseODESol (v : E → E) (d : ℝ → E) (X : Set E) (x₀ : E) (γ : ℝ → E) : Prop :=
  ∀ T : ℝ, 0 ≤ T → IsPiecewiseODESolOn v d X x₀ 0 T γ

/-- Definitional equality for `IsGlobalPiecewiseODESol`. -/
theorem isGlobalPiecewiseODESol_def (v : E → E) (d : ℝ → E) (X : Set E) (x₀ : E) (γ : ℝ → E) :
    IsGlobalPiecewiseODESol v d X x₀ γ =
      (∀ T : ℝ, 0 ≤ T → IsPiecewiseODESolOn v d X x₀ 0 T γ) := rfl

@[grind =]
theorem isGlobalPiecewiseODESol_iff {v : E → E} {d : ℝ → E} {X : Set E} {x₀ : E} {γ : ℝ → E} :
    IsGlobalPiecewiseODESol v d X x₀ γ ↔
      ∀ T : ℝ, 0 ≤ T → IsPiecewiseODESolOn v d X x₀ 0 T γ := Iff.rfl

/-- Any `ODE.IsLocalForwardODESol v X x₀ T γ` is a zero-disturbance piecewise ODE solution on
`[0, T]`. -/
theorem isPiecewiseODESolOn_of_isLocalForwardODESol {v : E → E} {X : Set E} {x₀ : E} {T : ℝ}
    {γ : ℝ → E} (hγ : ODE.IsLocalForwardODESol v X x₀ T γ) :
    IsPiecewiseODESolOn v (fun _ ↦ 0) X x₀ 0 T γ :=
  ⟨hγ.nonneg, hγ.apply_zero, hγ.continuousOn, fun _ ht ↦ hγ.mem_domain ht,
    ∅, fun t ht _ ↦ by simpa only [add_zero] using hγ.hasDerivAt ht⟩

/-- Any `ODE.IsGlobalForwardODESol v X x₀ γ` is a zero-disturbance global piecewise ODE
solution. -/
theorem isGlobalPiecewiseODESol_of_isGlobalForwardODESol {v : E → E} {X : Set E} {x₀ : E}
    {γ : ℝ → E} (hγ : ODE.IsGlobalForwardODESol v X x₀ γ) :
    IsGlobalPiecewiseODESol v (fun _ ↦ 0) X x₀ γ := fun _ hT ↦
  isPiecewiseODESolOn_of_isLocalForwardODESol (ODE.IsGlobalForwardODESol.restrict_Icc hγ hT)

/-- Shifting a piecewise ODE solution on `[a, b]` to `[0, b - a]`. -/
theorem IsPiecewiseODESolOn.shift_zero {v : E → E} {d : ℝ → E} {X : Set E} {x₀ : E} {a b : ℝ}
    {γ : ℝ → E} (hγ : IsPiecewiseODESolOn v d X x₀ a b γ) :
    IsPiecewiseODESolOn v (fun t ↦ d (t + a)) X x₀ 0 (b - a) (fun t ↦ γ (t + a)) := by
  rcases hγ with ⟨hab, hinit, hcont, hX, s, hderiv⟩
  refine ⟨sub_nonneg.mpr hab, by simpa using hinit, ?_, ?_, s.image (fun r ↦ r - a), ?_⟩
  · exact hcont.comp (continuous_id.add continuous_const).continuousOn
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht
    exact hX (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro t ht hts
    have ht_ab : t + a ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hnot : t + a ∉ s := fun hm ↦ hts (Finset.mem_image.mpr ⟨t + a, hm, by ring⟩)
    have hshift : HasDerivAt (fun s : ℝ ↦ s + a) 1 t := by
      simpa using (hasDerivAt_id t).add_const a
    simpa only [Function.comp_def, one_smul] using
      (hderiv (t + a) ht_ab hnot).scomp t hshift

/-- Restricting a piecewise ODE solution on `[a, b]` to `[c, d'] ⊆ [a, b]`. -/
theorem IsPiecewiseODESolOn.restrict {v : E → E} {d : ℝ → E} {X : Set E} {x₀ : E} {a b c d' : ℝ}
    {γ : ℝ → E} (hγ : IsPiecewiseODESolOn v d X x₀ a b γ) (hcd : c ≤ d')
    (hca : a ≤ c) (hdb : d' ≤ b) :
    IsPiecewiseODESolOn v d X (γ c) c d' γ := by
  rcases hγ with ⟨_, _, hcont, hX, s, hderiv⟩
  exact ⟨hcd, rfl, hcont.mono (Icc_subset_Icc hca hdb),
    fun t ht ↦ hX t ⟨hca.trans ht.1, ht.2.trans hdb⟩, s,
    fun t ht hts ↦ hderiv t ⟨hca.trans_lt ht.1, ht.2.trans_le hdb⟩ hts⟩

end PiecewiseSolutions

/-! ## 3. Backup Sets, Tightened Invariant Sets, STM, and Flow Deviation Bounds -/

section BackupSetsPlain

variable {E : Type*}

/-- Nominal implicitly defined controlled invariant set $\mathcal{C}_{\mathrm{BI}}$ of
states whose nominal backup trajectory on `[0, T]` stays in `{h ≥ 0}` and ends in `{h_b ≥ 0}`. -/
def nominalBackupSet (X : Set E) (h h_b : E → ℝ) (T : ℝ) (φ_n : ℝ → E → E) : Set E :=
  {x ∈ X | (∀ τ ∈ Icc 0 T, 0 ≤ h (φ_n τ x)) ∧ 0 ≤ h_b (φ_n T x)}

/-- Definitional equality for `nominalBackupSet`. -/
theorem nominalBackupSet_def (X : Set E) (h h_b : E → ℝ) (T : ℝ) (φ_n : ℝ → E → E) :
    nominalBackupSet X h h_b T φ_n =
      {x ∈ X | (∀ τ ∈ Icc 0 T, 0 ≤ h (φ_n τ x)) ∧ 0 ≤ h_b (φ_n T x)} := rfl

@[simp, grind =]
theorem mem_nominalBackupSet_iff {X : Set E} {h h_b : E → ℝ} {T : ℝ} {φ_n : ℝ → E → E} {x : E} :
    x ∈ nominalBackupSet X h h_b T φ_n ↔
      x ∈ X ∧ (∀ τ ∈ Icc 0 T, 0 ≤ h (φ_n τ x)) ∧ 0 ≤ h_b (φ_n T x) := Iff.rfl

/-- Disturbed backup set $\mathcal{C}_{\mathrm{D}}$ for a specified disturbed backup flow
`φ_d : ℝ → E → E`. -/
def disturbedBackupSetOf (X : Set E) (h h_b : E → ℝ) (T : ℝ) (φ_d : ℝ → E → E) : Set E :=
  {x ∈ X | (∀ τ ∈ Icc 0 T, 0 ≤ h (φ_d τ x)) ∧ 0 ≤ h_b (φ_d T x)}

/-- Definitional equality for `disturbedBackupSetOf`. -/
theorem disturbedBackupSetOf_def (X : Set E) (h h_b : E → ℝ) (T : ℝ) (φ_d : ℝ → E → E) :
    disturbedBackupSetOf X h h_b T φ_d =
      {x ∈ X | (∀ τ ∈ Icc 0 T, 0 ≤ h (φ_d τ x)) ∧ 0 ≤ h_b (φ_d T x)} := rfl

@[simp, grind =]
theorem mem_disturbedBackupSetOf_iff {X : Set E} {h h_b : E → ℝ} {T : ℝ} {φ_d : ℝ → E → E}
    {x : E} :
    x ∈ disturbedBackupSetOf X h h_b T φ_d ↔
      x ∈ X ∧ (∀ τ ∈ Icc 0 T, 0 ≤ h (φ_d τ x)) ∧ 0 ≤ h_b (φ_d T x) := Iff.rfl

/-- Tightened forward invariant set $\mathcal{C}_{\mathrm{I}}$ governed by the nominal backup
flow `φ_n` and tightening terms `ε : ℝ → ℝ` and `ε_b : ℝ`. -/
def tightenedBackupSet (X : Set E) (h h_b : E → ℝ) (T : ℝ) (φ_n : ℝ → E → E)
    (ε : ℝ → ℝ) (ε_b : ℝ) : Set E :=
  {x ∈ X | (∀ τ ∈ Icc 0 T, ε τ ≤ h (φ_n τ x)) ∧ ε_b ≤ h_b (φ_n T x)}

/-- Definitional equality for `tightenedBackupSet`. -/
theorem tightenedBackupSet_def (X : Set E) (h h_b : E → ℝ) (T : ℝ) (φ_n : ℝ → E → E)
    (ε : ℝ → ℝ) (ε_b : ℝ) :
    tightenedBackupSet X h h_b T φ_n ε ε_b =
      {x ∈ X | (∀ τ ∈ Icc 0 T, ε τ ≤ h (φ_n τ x)) ∧ ε_b ≤ h_b (φ_n T x)} := rfl

@[simp, grind =]
theorem mem_tightenedBackupSet_iff {X : Set E} {h h_b : E → ℝ} {T : ℝ} {φ_n : ℝ → E → E}
    {ε : ℝ → ℝ} {ε_b : ℝ} {x : E} :
    x ∈ tightenedBackupSet X h h_b T φ_n ε ε_b ↔
      x ∈ X ∧ (∀ τ ∈ Icc 0 T, ε τ ≤ h (φ_n τ x)) ∧ ε_b ≤ h_b (φ_n T x) := Iff.rfl

end BackupSetsPlain

section BackupSets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Worst-case disturbed backup set $\mathcal{C}_{\mathrm{D}}$ quantifying uniformly over all
admissible piecewise-continuous disturbances `d` with `‖d t‖ ≤ ξ`. -/
def robustDisturbedBackupSet (X : Set E) (h h_b : E → ℝ) (T ξ : ℝ) (f_cl : E → E) : Set E :=
  {x ∈ X | ∀ d : ℝ → E, IsPiecewiseContinuousVec d → (∀ t, ‖d t‖ ≤ ξ) →
    ∀ γ : ℝ → E, IsPiecewiseODESolOn f_cl d X x 0 T γ →
      (∀ τ ∈ Icc 0 T, 0 ≤ h (γ τ)) ∧ 0 ≤ h_b (γ T)}

/-- Definitional equality for `robustDisturbedBackupSet`. -/
theorem robustDisturbedBackupSet_def (X : Set E) (h h_b : E → ℝ) (T ξ : ℝ) (f_cl : E → E) :
    robustDisturbedBackupSet X h h_b T ξ f_cl =
      {x ∈ X | ∀ d : ℝ → E, IsPiecewiseContinuousVec d → (∀ t, ‖d t‖ ≤ ξ) →
        ∀ γ : ℝ → E, IsPiecewiseODESolOn f_cl d X x 0 T γ →
          (∀ τ ∈ Icc 0 T, 0 ≤ h (γ τ)) ∧ 0 ≤ h_b (γ T)} := rfl

@[simp, grind =]
theorem mem_robustDisturbedBackupSet_iff {X : Set E} {h h_b : E → ℝ} {T ξ : ℝ} {f_cl : E → E}
    {x : E} :
    x ∈ robustDisturbedBackupSet X h h_b T ξ f_cl ↔
      x ∈ X ∧ ∀ d : ℝ → E, IsPiecewiseContinuousVec d → (∀ t, ‖d t‖ ≤ ξ) →
        ∀ γ : ℝ → E, IsPiecewiseODESolOn f_cl d X x 0 T γ →
          (∀ τ ∈ Icc 0 T, 0 ≤ h (γ τ)) ∧ 0 ≤ h_b (γ T) := Iff.rfl

/-- Robust forward invariance of the backup set `C_B` under `f_cl + d` for every admissible
piecewise-continuous disturbance bounded by `ξ`. -/
def IsRobustBackupInvariant (f_cl : E → E) (X C_B : Set E) (ξ : ℝ) : Prop :=
  ∀ x₀ ∈ C_B, ∀ d : ℝ → E, IsPiecewiseContinuousVec d → (∀ t, ‖d t‖ ≤ ξ) →
    ∀ T : ℝ, 0 ≤ T → ∀ γ : ℝ → E, IsPiecewiseODESolOn f_cl d X x₀ 0 T γ →
      ∀ t ∈ Icc 0 T, γ t ∈ C_B

/-- Definitional equality for `IsRobustBackupInvariant`. -/
theorem isRobustBackupInvariant_def (f_cl : E → E) (X C_B : Set E) (ξ : ℝ) :
    IsRobustBackupInvariant f_cl X C_B ξ =
      (∀ x₀ ∈ C_B, ∀ d : ℝ → E, IsPiecewiseContinuousVec d → (∀ t, ‖d t‖ ≤ ξ) →
        ∀ T : ℝ, 0 ≤ T → ∀ γ : ℝ → E, IsPiecewiseODESolOn f_cl d X x₀ 0 T γ →
          ∀ t ∈ Icc 0 T, γ t ∈ C_B) := rfl

@[grind =]
theorem isRobustBackupInvariant_iff {f_cl : E → E} {X C_B : Set E} {ξ : ℝ} :
    IsRobustBackupInvariant f_cl X C_B ξ ↔
      ∀ x₀ ∈ C_B, ∀ d : ℝ → E, IsPiecewiseContinuousVec d → (∀ t, ‖d t‖ ≤ ξ) →
        ∀ T : ℝ, 0 ≤ T → ∀ γ : ℝ → E, IsPiecewiseODESolOn f_cl d X x₀ 0 T γ →
          ∀ t ∈ Icc 0 T, γ t ∈ C_B := Iff.rfl

/-- Global-trajectory specialization of `IsRobustBackupInvariant`. -/
theorem IsRobustBackupInvariant.mem_of_isGlobalPiecewiseODESol {f_cl : E → E} {X C_B : Set E}
    {ξ : ℝ} (hinv : IsRobustBackupInvariant f_cl X C_B ξ) {x₀ : E} (hx₀ : x₀ ∈ C_B)
    {d : ℝ → E} (hd : IsPiecewiseContinuousVec d) (hd_bd : ∀ t, ‖d t‖ ≤ ξ)
    {γ : ℝ → E} (hγ : IsGlobalPiecewiseODESol f_cl d X x₀ γ) {t : ℝ} (ht : 0 ≤ t) :
    γ t ∈ C_B :=
  hinv x₀ hx₀ d hd hd_bd t ht γ (hγ t ht) t ⟨ht, le_rfl⟩

/-- Sensitivity map (state-transition Jacobian) `fderiv ℝ (fun y ↦ φ_n τ y) x` of the nominal
backup flow `φ_n` at horizon `τ` and state `x`. -/
noncomputable def sensitivityMap (φ_n : ℝ → E → E) (τ : ℝ) (x : E) : E →L[ℝ] E :=
  fderiv ℝ (fun y ↦ φ_n τ y) x

/-- Definitional equality for `sensitivityMap`. -/
theorem sensitivityMap_def (φ_n : ℝ → E → E) (τ : ℝ) (x : E) :
    sensitivityMap φ_n τ x = fderiv ℝ (fun y ↦ φ_n τ y) x := rfl

@[simp, grind =]
theorem sensitivityMap_apply (φ_n : ℝ → E → E) (τ : ℝ) (x v : E) :
    sensitivityMap φ_n τ x v = fderiv ℝ (fun y ↦ φ_n τ y) x v := rfl

/-- Disturbance-robustness margin $\eta(\tau, x) = \xi \|\nabla h(\phi^n_{\mathrm{b}}(\tau, x))
\Phi^n_{\mathrm{b}}(\tau, x)\|$ formulated via the dual operator norm of the composed linear
functional `(fderiv ℝ h (φ_n τ x)).comp (sensitivityMap φ_n τ x)`. -/
noncomputable def robustnessTerm (ξ : ℝ) (h : E → ℝ) (φ_n : ℝ → E → E) (τ : ℝ) (x : E) : ℝ :=
  ξ * ‖(fderiv ℝ h (φ_n τ x)).comp (sensitivityMap φ_n τ x)‖

/-- Definitional equality for `robustnessTerm`. -/
theorem robustnessTerm_def (ξ : ℝ) (h : E → ℝ) (φ_n : ℝ → E → E) (τ : ℝ) (x : E) :
    robustnessTerm ξ h φ_n τ x =
      ξ * ‖(fderiv ℝ h (φ_n τ x)).comp (sensitivityMap φ_n τ x)‖ := rfl

/-- At `ξ = 0`, the robustness margin vanishes identically. -/
@[simp, grind =]
theorem robustnessTerm_zero (h : E → ℝ) (φ_n : ℝ → E → E) (τ : ℝ) (x : E) :
    robustnessTerm 0 h φ_n τ x = 0 := by
  simp [robustnessTerm_def]

/-- On a Hilbert space, the dual operator norm in `robustnessTerm` equals the Hilbert norm of the
Riesz gradient covector `(sensitivityMap φ_n τ x).adjoint (gradient h (φ_n τ x))`. -/
theorem robustnessTerm_eq_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (ξ : ℝ) (h : H → ℝ) (φ_n : ℝ → H → H) (τ : ℝ) (x : H) :
    robustnessTerm ξ h φ_n τ x =
      ξ * ‖(InnerProductSpace.toDual ℝ H).symm
        ((fderiv ℝ h (φ_n τ x)).comp (sensitivityMap φ_n τ x))‖ := by
  rw [robustnessTerm_def, LinearIsometryEquiv.norm_map]

/-- Grönwall flow-deviation upper bound `(ξ / L) * (exp (L * τ) - 1)`, guarded at `L = 0` by
`ξ * τ`. -/
noncomputable def gronwallDeviationBound (ξ L τ : ℝ) : ℝ :=
  if L = 0 then ξ * τ else (ξ / L) * (Real.exp (L * τ) - 1)

/-- Definitional equality for `gronwallDeviationBound`. -/
theorem gronwallDeviationBound_def (ξ L τ : ℝ) :
    gronwallDeviationBound ξ L τ =
      if L = 0 then ξ * τ else (ξ / L) * (Real.exp (L * τ) - 1) := rfl

/-- `gronwallDeviationBound ξ L τ` coincides with `gronwallBound 0 L ξ τ`. -/
theorem gronwallDeviationBound_eq_gronwallBound (ξ L τ : ℝ) :
    gronwallDeviationBound ξ L τ = gronwallBound 0 L ξ τ := by
  simp only [gronwallDeviationBound, gronwallBound, zero_mul, zero_add]

@[simp, grind =]
theorem gronwallDeviationBound_zero_time (ξ L : ℝ) : gronwallDeviationBound ξ L 0 = 0 := by
  rw [gronwallDeviationBound_eq_gronwallBound, gronwallBound_x0]

/-- Contraction flow-deviation upper bound `(ξ / k_b) * (1 - exp (-k_b * τ))`, guarded at
`k_b = 0` by `ξ * τ`. -/
noncomputable def contractionDeviationBound (ξ k_b τ : ℝ) : ℝ :=
  if k_b = 0 then ξ * τ else (ξ / k_b) * (1 - Real.exp (-k_b * τ))

/-- Definitional equality for `contractionDeviationBound`. -/
theorem contractionDeviationBound_def (ξ k_b τ : ℝ) :
    contractionDeviationBound ξ k_b τ =
      if k_b = 0 then ξ * τ else (ξ / k_b) * (1 - Real.exp (-k_b * τ)) := rfl

@[simp, grind =]
theorem contractionDeviationBound_zero_time (ξ k_b : ℝ) :
    contractionDeviationBound ξ k_b 0 = 0 := by
  simp [contractionDeviationBound_def]

end BackupSets

/-! ## 4. Quadratic Programs `(CBF-QP)` and `(DR-bCBF-QP)` -/

section QuadraticPrograms

/-- Optimality predicate for `(1 / 2) * ‖u_p - u‖ ^ 2` minimized over
`S ⊆ EuclideanSpace ℝ (Fin m)`. -/
def IsQuadraticMinOn {m : ℕ} (u_p : EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m))) (u_safe : EuclideanSpace ℝ (Fin m)) : Prop :=
  u_safe ∈ S ∧ ∀ u ∈ S, (1 / 2 : ℝ) * ‖u_p - u_safe‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u_p - u‖ ^ 2

/-- Definitional equality for `IsQuadraticMinOn`. -/
theorem isQuadraticMinOn_def {m : ℕ} (u_p : EuclideanSpace ℝ (Fin m))
    (S : Set (EuclideanSpace ℝ (Fin m))) (u_safe : EuclideanSpace ℝ (Fin m)) :
    IsQuadraticMinOn u_p S u_safe =
      (u_safe ∈ S ∧
        ∀ u ∈ S, (1 / 2 : ℝ) * ‖u_p - u_safe‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u_p - u‖ ^ 2) := rfl

@[simp, grind =]
theorem isQuadraticMinOn_iff {m : ℕ} {u_p : EuclideanSpace ℝ (Fin m)}
    {S : Set (EuclideanSpace ℝ (Fin m))} {u_safe : EuclideanSpace ℝ (Fin m)} :
    IsQuadraticMinOn u_p S u_safe ↔
      u_safe ∈ S ∧ ∀ u ∈ S, (1 / 2 : ℝ) * ‖u_p - u_safe‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u_p - u‖ ^ 2 :=
  Iff.rfl

/-- Feasible control input set at `x` for `(CBF-QP)`. -/
noncomputable def cbfQPFeasibleSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {u ∈ U | -α (h x) ≤ fderiv ℝ h x (affineField f g u x)}

/-- Definitional equality for `cbfQPFeasibleSet`. -/
theorem cbfQPFeasibleSet_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (x : EuclideanSpace ℝ (Fin n)) :
    cbfQPFeasibleSet f g h α U x =
      {u ∈ U | -α (h x) ≤ fderiv ℝ h x (affineField f g u x)} := rfl

@[simp, grind =]
theorem mem_cbfQPFeasibleSet_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ cbfQPFeasibleSet f g h α U x ↔
      u ∈ U ∧ -α (h x) ≤ fderiv ℝ h x (affineField f g u x) := Iff.rfl

/-- Optimality predicate for `(CBF-QP)` at state `x` with primary input `u_p`. -/
def IsCBFQPMinimizer {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (u_p : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u_safe : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsQuadraticMinOn u_p (cbfQPFeasibleSet f g h α U x) u_safe

/-- Definitional equality for `IsCBFQPMinimizer`. -/
theorem isCBFQPMinimizer_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (u_p : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (u_safe : EuclideanSpace ℝ (Fin m)) :
    IsCBFQPMinimizer f g h α U u_p x u_safe =
      IsQuadraticMinOn u_p (cbfQPFeasibleSet f g h α U x) u_safe := rfl

/-- Discretized feasible control set at `x` for `(DR-bCBF-QP)` across grid times
`τ_k = k * Δ` (`k ≤ N`, where `N * Δ = T`). -/
noncomputable def drbCBFQPFeasibleSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_n : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ → ℝ) (ε_Δ ε_b : ℝ) (α α_b : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (ξ Δ : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u ∈ U |
    (∀ k : ℕ, k ≤ N →
      -α (h (φ_n ((k : ℝ) * Δ) x) - ε ((k : ℝ) * Δ) - ε_Δ) ≤
        fderiv ℝ h (φ_n ((k : ℝ) * Δ) x)
          (sensitivityMap φ_n ((k : ℝ) * Δ) x (affineField f g u x)) -
          robustnessTerm ξ h φ_n ((k : ℝ) * Δ) x) ∧
    -α_b (h_b (φ_n ((N : ℝ) * Δ) x) - ε_b) ≤
      fderiv ℝ h_b (φ_n ((N : ℝ) * Δ) x)
        (sensitivityMap φ_n ((N : ℝ) * Δ) x (affineField f g u x)) -
        robustnessTerm ξ h_b φ_n ((N : ℝ) * Δ) x}

/-- Definitional equality for `drbCBFQPFeasibleSet`. -/
theorem drbCBFQPFeasibleSet_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_n : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ → ℝ) (ε_Δ ε_b : ℝ) (α α_b : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (ξ Δ : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    drbCBFQPFeasibleSet f g h h_b φ_n ε ε_Δ ε_b α α_b U ξ Δ N x =
      {u ∈ U |
        (∀ k : ℕ, k ≤ N →
          -α (h (φ_n ((k : ℝ) * Δ) x) - ε ((k : ℝ) * Δ) - ε_Δ) ≤
            fderiv ℝ h (φ_n ((k : ℝ) * Δ) x)
              (sensitivityMap φ_n ((k : ℝ) * Δ) x (affineField f g u x)) -
              robustnessTerm ξ h φ_n ((k : ℝ) * Δ) x) ∧
        -α_b (h_b (φ_n ((N : ℝ) * Δ) x) - ε_b) ≤
          fderiv ℝ h_b (φ_n ((N : ℝ) * Δ) x)
            (sensitivityMap φ_n ((N : ℝ) * Δ) x (affineField f g u x)) -
            robustnessTerm ξ h_b φ_n ((N : ℝ) * Δ) x} := rfl

@[simp, grind =]
theorem mem_drbCBFQPFeasibleSet_iff {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_n : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ε : ℝ → ℝ} {ε_Δ ε_b : ℝ} {α α_b : ℝ → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {ξ Δ : ℝ} {N : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ drbCBFQPFeasibleSet f g h h_b φ_n ε ε_Δ ε_b α α_b U ξ Δ N x ↔
      u ∈ U ∧
        (∀ k : ℕ, k ≤ N →
          -α (h (φ_n ((k : ℝ) * Δ) x) - ε ((k : ℝ) * Δ) - ε_Δ) ≤
            fderiv ℝ h (φ_n ((k : ℝ) * Δ) x)
              (sensitivityMap φ_n ((k : ℝ) * Δ) x (affineField f g u x)) -
              robustnessTerm ξ h φ_n ((k : ℝ) * Δ) x) ∧
        -α_b (h_b (φ_n ((N : ℝ) * Δ) x) - ε_b) ≤
          fderiv ℝ h_b (φ_n ((N : ℝ) * Δ) x)
            (sensitivityMap φ_n ((N : ℝ) * Δ) x (affineField f g u x)) -
            robustnessTerm ξ h_b φ_n ((N : ℝ) * Δ) x := Iff.rfl

/-- Optimality predicate for `(DR-bCBF-QP)` at state `x` with primary input `u_p`. -/
def IsDRbCBFQPMinimizer {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_n : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ → ℝ) (ε_Δ ε_b : ℝ) (α α_b : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (u_p : EuclideanSpace ℝ (Fin m))
    (ξ Δ : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (u_safe : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsQuadraticMinOn u_p (drbCBFQPFeasibleSet f g h h_b φ_n ε ε_Δ ε_b α α_b U ξ Δ N x) u_safe

/-- Definitional equality for `IsDRbCBFQPMinimizer`. -/
theorem isDRbCBFQPMinimizer_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_n : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ → ℝ) (ε_Δ ε_b : ℝ) (α α_b : ℝ → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin m))) (u_p : EuclideanSpace ℝ (Fin m))
    (ξ Δ : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (u_safe : EuclideanSpace ℝ (Fin m)) :
    IsDRbCBFQPMinimizer f g h h_b φ_n ε ε_Δ ε_b α α_b U u_p ξ Δ N x u_safe =
      IsQuadraticMinOn u_p
        (drbCBFQPFeasibleSet f g h h_b φ_n ε ε_Δ ε_b α α_b U ξ Δ N x) u_safe := rfl

end QuadraticPrograms

end Papers.arxiv_2409_07700
