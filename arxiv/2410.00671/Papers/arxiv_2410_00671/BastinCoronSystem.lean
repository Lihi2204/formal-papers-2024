module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martin Gugat, "New Lyapunov functions for systems with source terms", arXiv:2410.00671,
https://arxiv.org/abs/2410.00671. Original paper copyright (c) 2024 Martin Gugat, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2410_00671/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

/-!
# Closed-Loop $2 \times 2$ Bastin--Coron Hyperbolic Balance System

This module formalizes the closed-loop linear $2 \times 2$ hyperbolic balance system studied by
Bastin and Coron and analyzed in Section 2 (`\eqref{bastincoron1}`--`\eqref{rb15062018a}`) of
Martin Gugat, *New Lyapunov functions for systems with source terms* (`arXiv:2410.00671`).

On a spatial interval $(0, L)$ with $L > 0$, coupling parameter $M \in \mathbb{R}$, and boundary
feedback gain $k \in \mathbb{R}$, the system is
$$
(\delta_+)_t + (\delta_+)_x + M \delta_- = 0, \qquad
(\delta_-)_t - (\delta_-)_x + M \delta_+ = 0,
$$
with boundary feedback $\delta_+(t, 0) = k \delta_-(t, 0)$ and $\delta_-(t, L) = \delta_+(t, L)$.

## Main declarations

* `HyperbolicBalance.BastinCoronState`, `HyperbolicBalance.lpIooEquivIntervalL2`,
  `HyperbolicBalance.toBastinCoronState`, `HyperbolicBalance.w1pToBastinCoronState`: the real
  Hilbert state space $L^2(0, L) \times L^2(0, L)$ and canonical embeddings from $L^2$ and
  $H^1(0, L) \times H^1(0, L)$.
* `HyperbolicBalance.bastinCoronDomain`, `HyperbolicBalance.bastinCoronTransportOp`,
  `HyperbolicBalance.bastinCoronSourceOp`, `HyperbolicBalance.bastinCoronOp`,
  `HyperbolicBalance.dense_bastinCoronDomain`: the densely defined transport operator with
  closed-loop boundary traces, the bounded source operator, and the full generator.
* `HyperbolicBalance.bastinCoronSemigroup`, `HyperbolicBalance.bastinCoronSemigroup_generator`,
  `HyperbolicBalance.surjective_smul_sub_bastinCoronTransportOp`: strongly continuous semigroup
  generation via Lumer--Phillips on an exponentially weighted Hilbert space, exponential shift,
  similarity transport, and bounded perturbation.
* `HyperbolicBalance.IsClassicalBastinCoronSol`,
  `HyperbolicBalance.classicalBastinCoronTrajectory`,
  `HyperbolicBalance.bastinCoronSemigroup_eq_of_isClassicalBastinCoronSol`: classical $C^1$
  pointwise solutions induce classical semigroup solutions equal to the semigroup orbit.
* `HyperbolicBalance.weightedBastinCoronEnergy`,
  `HyperbolicBalance.hasDerivWithinAt_weightedBastinCoronEnergy`,
  `HyperbolicBalance.bastinCoronSemigroup_norm_le_of_weightedEnergy_decay`: weighted quadratic
  Lyapunov functional, general time-derivative identity, norm equivalence, and density extension.

## Source correspondence

* `main.tex` (`\label{examplebyBastinandCoron}`,
  `\eqref{bastincoron1}`--`\eqref{rb15062018a}`):
  * State space and closed-loop PDE generator: `BastinCoronState`, `bastinCoronDomain`,
    `bastinCoronTransportOp`, `bastinCoronSourceOp`, `bastinCoronOp`, `bastinCoronSemigroup`,
    `IsClassicalBastinCoronSol`, `bastinCoronSemigroup_eq_of_isClassicalBastinCoronSol`.
  * General weighted quadratic energy identity: `weightedBastinCoronEnergy`,
    `hasDerivWithinAt_weightedBastinCoronEnergy`,
    `bastinCoronSemigroup_norm_le_of_weightedEnergy_decay`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped InnerProductSpace ENNReal Topology

namespace Papers.arxiv_2410_00671.HyperbolicBalance

/-! ### 1. State space and Sobolev / `L²` embeddings -/

/-- Real `L²` Hilbert space on the half-open interval `(a, b]`. -/
abbrev IntervalL2 (a b : ℝ) := Lp ℝ 2 (volume.restrict (Set.Ioc a b))
/-- Bounded multiplication operator on `IntervalL2 a b`. -/
def mulBoundedL2 {a b C : ℝ} (w : ℝ → ℝ)
    (hm : AEStronglyMeasurable w (volume.restrict (Set.Ioc a b)))
    (hb : ∀ᵐ y ∂(volume.restrict (Set.Ioc a b)), |w y| ≤ C) :
    IntervalL2 a b →L[ℝ] IntervalL2 a b :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict (Set.Ioc a b)) ∞ 2 2
    ((memLp_top_of_bound hm C (hb.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)).toLp w)
/-- Almost-everywhere pointwise action of `mulBoundedL2`. -/
theorem coeFn_mulBoundedL2 {a b C : ℝ} (w : ℝ → ℝ)
    (hm : AEStronglyMeasurable w (volume.restrict (Set.Ioc a b)))
    (hb : ∀ᵐ y ∂(volume.restrict (Set.Ioc a b)), |w y| ≤ C) (u : IntervalL2 a b) :
    (mulBoundedL2 w hm hb u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc a b)] fun y ↦ w y * u y := by
  have hmem := memLp_top_of_bound hm C (hb.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hmem.toLp w) u,
    MemLp.coeFn_toLp hmem] with y hy hw
  simpa [mulBoundedL2, hw] using hy
/-- Self inner-product formula for `mulBoundedL2`. -/
theorem inner_mulBoundedL2_self {a b C : ℝ} (w : ℝ → ℝ)
    (hm : AEStronglyMeasurable w (volume.restrict (Set.Ioc a b)))
    (hb : ∀ᵐ y ∂(volume.restrict (Set.Ioc a b)), |w y| ≤ C) (u : IntervalL2 a b) :
    ⟪mulBoundedL2 w hm hb u, u⟫_ℝ = ∫ y in Set.Ioc a b, w y * (u y) ^ 2 := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulBoundedL2 w hm hb u] with y hy
  rw [RCLike.inner_apply, conj_trivial, hy]; ring
/-- Complete real Hilbert state space `L²(0, L) × L²(0, L)` for the Bastin--Coron system. -/
abbrev BastinCoronState (L : ℝ) :=
  WithLp 2 (IntervalL2 0 L × IntervalL2 0 L)

/-- Squared norm decomposition on `BastinCoronState L`. -/
theorem bastinCoronState_norm_sq {L : ℝ} (x : BastinCoronState L) :
    ‖x‖ ^ 2 = ‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
/-- Inner product formula on `BastinCoronState L`. -/
theorem bastinCoronState_inner {L : ℝ} (x y : BastinCoronState L) :
    ⟪x, y⟫_ℝ = ⟪x.ofLp.1, y.ofLp.1⟫_ℝ + ⟪x.ofLp.2, y.ofLp.2⟫_ℝ :=
  WithLp.prod_inner_apply x y
private lemma restrict_Ioo_eq_Ioc (L : ℝ) :
    volume.restrict (Set.Ioo (0 : ℝ) L) = volume.restrict (Set.Ioc (0 : ℝ) L) :=
  Measure.restrict_congr_set (s := Set.Ioo 0 L) (t := Set.Ioc 0 L) MeasureTheory.Ioo_ae_eq_Ioc
private lemma memLp_Ioc_iff_Ioo {L : ℝ} (f : ℝ → ℝ) :
    MemLp f 2 (volume.restrict (Set.Ioc 0 L)) ↔ MemLp f 2 (volume.restrict (Set.Ioo 0 L)) := by
  rw [restrict_Ioo_eq_Ioc L]
/-- Linear isometric equivalence converting `Lp ℝ 2 (volume.restrict (Ioo 0 L))` to
`IntervalL2 0 L`. -/
def lpIooEquivIntervalL2 (L : ℝ) :
    Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) L)) ≃ₗᵢ[ℝ] IntervalL2 0 L where
  toFun f := ((memLp_Ioc_iff_Ioo (f : ℝ → ℝ)).mpr (Lp.memLp f)).toLp f
  invFun g := ((memLp_Ioc_iff_Ioo (g : ℝ → ℝ)).mp (Lp.memLp g)).toLp g
  left_inv f := by
    apply Lp.ext
    have hf := (memLp_Ioc_iff_Ioo (f : ℝ → ℝ)).mpr (Lp.memLp f)
    have hg := (memLp_Ioc_iff_Ioo (hf.toLp f : ℝ → ℝ)).mp (Lp.memLp (hf.toLp f))
    filter_upwards [MemLp.coeFn_toLp hg,
      ae_mono (le_of_eq (restrict_Ioo_eq_Ioc L)) (MemLp.coeFn_toLp hf)] with y h1 h2
    exact h1.trans h2
  right_inv g := by
    apply Lp.ext
    have hg := (memLp_Ioc_iff_Ioo (g : ℝ → ℝ)).mp (Lp.memLp g)
    have hf := (memLp_Ioc_iff_Ioo (hg.toLp g : ℝ → ℝ)).mpr (Lp.memLp (hg.toLp g))
    filter_upwards [MemLp.coeFn_toLp hf,
      ae_mono (le_of_eq (restrict_Ioo_eq_Ioc L).symm) (MemLp.coeFn_toLp hg)] with y h1 h2
    exact h1.trans h2
  map_add' f g := by
    apply Lp.ext
    have hf := (memLp_Ioc_iff_Ioo (f : ℝ → ℝ)).mpr (Lp.memLp f)
    have hg := (memLp_Ioc_iff_Ioo (g : ℝ → ℝ)).mpr (Lp.memLp g)
    have hfg := (memLp_Ioc_iff_Ioo ((f + g : Lp ℝ 2 _) : ℝ → ℝ)).mpr (Lp.memLp (f + g))
    filter_upwards [MemLp.coeFn_toLp hfg, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
      MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg,
      ae_mono (le_of_eq (restrict_Ioo_eq_Ioc L).symm) (Lp.coeFn_add f g)] with y h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5; rw [h1, h2, h3, h4, h5]
  map_smul' c f := by
    apply Lp.ext
    have hf := (memLp_Ioc_iff_Ioo (f : ℝ → ℝ)).mpr (Lp.memLp f)
    have hcf := (memLp_Ioc_iff_Ioo ((c • f : Lp ℝ 2 _) : ℝ → ℝ)).mpr (Lp.memLp (c • f))
    filter_upwards [MemLp.coeFn_toLp hcf, Lp.coeFn_smul c (hf.toLp f), MemLp.coeFn_toLp hf,
      ae_mono (le_of_eq (restrict_Ioo_eq_Ioc L).symm) (Lp.coeFn_smul c f)] with y h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢; rw [h1, h2, h3, h4]
  norm_map' f := by
    have hf := (memLp_Ioc_iff_Ioo (f : ℝ → ℝ)).mpr (Lp.memLp f)
    change ‖hf.toLp f‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg (fun ν ↦ (eLpNorm (f : ℝ → ℝ) 2 ν).toReal) (restrict_Ioo_eq_Ioc L).symm
/-- Almost-everywhere pointwise agreement of `lpIooEquivIntervalL2` on `Ioc 0 L`. -/
theorem coeFn_lpIooEquivIntervalL2_Ioc {L : ℝ}
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))) :
    (lpIooEquivIntervalL2 L f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] f := by
  change (((memLp_Ioc_iff_Ioo (f : ℝ → ℝ)).mpr (Lp.memLp f)).toLp f : ℝ → ℝ) =ᵐ[_] f
  exact MemLp.coeFn_toLp _
/-- Almost-everywhere pointwise agreement of `lpIooEquivIntervalL2` on `Ioo 0 L`. -/
theorem coeFn_lpIooEquivIntervalL2_Ioo {L : ℝ}
    (f : Lp ℝ 2 (volume.restrict (Set.Ioo 0 L))) :
    (lpIooEquivIntervalL2 L f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 L)] f :=
  ae_mono (le_of_eq (restrict_Ioo_eq_Ioc L)) (coeFn_lpIooEquivIntervalL2_Ioc f)
/-- Package two square-integrable functions on `(0, L]` as a state in `BastinCoronState L`. -/
def toBastinCoronState {L : ℝ} (f g : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 L)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 L))) : BastinCoronState L :=
  WithLp.toLp 2 (hf.toLp f, hg.toLp g)
/-- Unfolding formula for `toBastinCoronState`. -/
theorem toBastinCoronState_def {L : ℝ} (f g : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 L)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 L))) :
    toBastinCoronState f g hf hg = WithLp.toLp 2 (hf.toLp f, hg.toLp g) := by
  rw [toBastinCoronState]
/-- First coordinate of `toBastinCoronState`. -/
@[grind =]
theorem toBastinCoronState_fst {L : ℝ} (f g : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 L)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 L))) :
    (toBastinCoronState f g hf hg).ofLp.1 = hf.toLp f := by
  rw [toBastinCoronState_def]
/-- Second coordinate of `toBastinCoronState`. -/
@[grind =]
theorem toBastinCoronState_snd {L : ℝ} (f g : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 L)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 L))) :
    (toBastinCoronState f g hf hg).ofLp.2 = hg.toLp g := by
  rw [toBastinCoronState_def]
/-- Almost-everywhere equality for the first component of `toBastinCoronState`. -/
theorem coeFn_toBastinCoronState_fst {L : ℝ} (f g : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 L)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 L))) :
    ((toBastinCoronState f g hf hg).ofLp.1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] f := by
  rw [toBastinCoronState_fst]; exact hf.coeFn_toLp
/-- Almost-everywhere equality for the second component of `toBastinCoronState`. -/
theorem coeFn_toBastinCoronState_snd {L : ℝ} (f g : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc 0 L)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 L))) :
    ((toBastinCoronState f g hf hg).ofLp.2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] g := by
  rw [toBastinCoronState_snd]; exact hg.coeFn_toLp
/-- Canonical embedding of a pair `(uPos, uNeg) ∈ (H¹(0, L))²` into `BastinCoronState L`. -/
def w1pToBastinCoronState {L : ℝ}
    (u : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2 ×
      TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2) : BastinCoronState L :=
  WithLp.toLp 2
    (lpIooEquivIntervalL2 L (TauCeti.W1p.value u.1),
      lpIooEquivIntervalL2 L (TauCeti.W1p.value u.2))
/-- Unfolding formula for `w1pToBastinCoronState`. -/
theorem w1pToBastinCoronState_def {L : ℝ}
    (u : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2 ×
      TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2) :
    w1pToBastinCoronState u =
      WithLp.toLp 2
        (lpIooEquivIntervalL2 L (TauCeti.W1p.value u.1),
          lpIooEquivIntervalL2 L (TauCeti.W1p.value u.2)) := by
  rw [w1pToBastinCoronState]
/-- First coordinate of `w1pToBastinCoronState`. -/
@[grind =]
theorem w1pToBastinCoronState_fst {L : ℝ}
    (u : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2 ×
      TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2) :
    (w1pToBastinCoronState u).ofLp.1 = lpIooEquivIntervalL2 L (TauCeti.W1p.value u.1) := by
  rw [w1pToBastinCoronState_def]
/-- Second coordinate of `w1pToBastinCoronState`. -/
@[grind =]
theorem w1pToBastinCoronState_snd {L : ℝ}
    (u : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2 ×
      TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2) :
    (w1pToBastinCoronState u).ofLp.2 = lpIooEquivIntervalL2 L (TauCeti.W1p.value u.2) := by
  rw [w1pToBastinCoronState_def]
@[simp]
theorem w1pToBastinCoronState_zero (L : ℝ) :
    w1pToBastinCoronState (0 : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2 ×
      TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2) = 0 := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [w1pToBastinCoronState_def, ← TauCeti.W1p.valueL_apply]
@[simp]
theorem w1pToBastinCoronState_add {L : ℝ}
    (u v : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2 ×
      TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2) :
    w1pToBastinCoronState (u + v) = w1pToBastinCoronState u + w1pToBastinCoronState v := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [w1pToBastinCoronState_def, ← TauCeti.W1p.valueL_apply, map_add]
@[simp]
theorem w1pToBastinCoronState_smul {L : ℝ} (c : ℝ)
    (u : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2 ×
      TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2) :
    w1pToBastinCoronState (c • u) = c • w1pToBastinCoronState u := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [w1pToBastinCoronState_def, ← TauCeti.W1p.valueL_apply, map_smul]
/-- `w1pToBastinCoronState` is injective: `L²` values uniquely determine the `H¹` classes. -/
theorem w1pToBastinCoronState_injective (L : ℝ) :
    Function.Injective (w1pToBastinCoronState (L := L)) := by
  intro u v huv
  have h1 : lpIooEquivIntervalL2 L (TauCeti.W1p.value u.1) =
      lpIooEquivIntervalL2 L (TauCeti.W1p.value v.1) := by
    simpa only [w1pToBastinCoronState_fst] using congrArg (fun z ↦ z.ofLp.1) huv
  have h2 : lpIooEquivIntervalL2 L (TauCeti.W1p.value u.2) =
      lpIooEquivIntervalL2 L (TauCeti.W1p.value v.2) := by
    simpa only [w1pToBastinCoronState_snd] using congrArg (fun z ↦ z.ofLp.2) huv
  exact Prod.ext
    (TauCeti.W1p.ext_value ((lpIooEquivIntervalL2 L).injective h1))
    (TauCeti.W1p.ext_value ((lpIooEquivIntervalL2 L).injective h2))
/-- Almost-everywhere equality for the first component of `w1pToBastinCoronState`. -/
theorem coeFn_w1pToBastinCoronState_fst {L : ℝ}
    (u : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2 ×
      TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2) :
    ((w1pToBastinCoronState u).ofLp.1 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)]
      TauCeti.W1p.value u.1 := by
  rw [w1pToBastinCoronState_fst]; exact coeFn_lpIooEquivIntervalL2_Ioc _
/-- Almost-everywhere equality for the second component of `w1pToBastinCoronState`. -/
theorem coeFn_w1pToBastinCoronState_snd {L : ℝ}
    (u : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2 ×
      TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2) :
    ((w1pToBastinCoronState u).ofLp.2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)]
      TauCeti.W1p.value u.2 := by
  rw [w1pToBastinCoronState_snd]; exact coeFn_lpIooEquivIntervalL2_Ioc _
/-! ### 2. Closed-loop transport and source operators -/
/-- Domain of the closed-loop Bastin--Coron operator: pairs `(δPos, δNeg) ∈ (H¹(0, L))²`
satisfying the boundary feedback `δPos(0) = k * δNeg(0)` and `δNeg(L) = δPos(L)`. -/
def bastinCoronDomain {L : ℝ} (hL : 0 < L) (k : ℝ) : Submodule ℝ (BastinCoronState L) where
  carrier := {x : BastinCoronState L |
    ∃ (uPos uNeg : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2),
      x = w1pToBastinCoronState (uPos, uNeg) ∧
      (TauCeti.W1p.intervalTraceL hL uPos).1 = k * (TauCeti.W1p.intervalTraceL hL uNeg).1 ∧
      (TauCeti.W1p.intervalTraceL hL uNeg).2 = (TauCeti.W1p.intervalTraceL hL uPos).2}
  zero_mem' := ⟨0, 0, (w1pToBastinCoronState_zero L).symm, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨uPos, uNeg, rfl, h1, h2⟩ ⟨vPos, vNeg, rfl, h3, h4⟩
    refine ⟨uPos + vPos, uNeg + vNeg,
      (w1pToBastinCoronState_add (uPos, uNeg) (vPos, vNeg)).symm, ?_, ?_⟩
    · simp only [map_add, Prod.fst_add, h1, h3]; ring
    · simp only [map_add, Prod.snd_add, h2, h4]
  smul_mem' := by
    rintro c x ⟨uPos, uNeg, rfl, h1, h2⟩
    refine ⟨c • uPos, c • uNeg, (w1pToBastinCoronState_smul c (uPos, uNeg)).symm, ?_, ?_⟩
    · simp only [map_smul, Prod.smul_fst, smul_eq_mul, h1]; ring
    · simp only [map_smul, Prod.smul_snd, smul_eq_mul, h2]
/-- Membership characterization for `bastinCoronDomain`. -/
@[simp, grind =]
theorem mem_bastinCoronDomain_iff {L : ℝ} (hL : 0 < L) (k : ℝ) (x : BastinCoronState L) :
    x ∈ bastinCoronDomain hL k ↔
      ∃ (uPos uNeg : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2),
        x = w1pToBastinCoronState (uPos, uNeg) ∧
        (TauCeti.W1p.intervalTraceL hL uPos).1 = k * (TauCeti.W1p.intervalTraceL hL uNeg).1 ∧
        (TauCeti.W1p.intervalTraceL hL uNeg).2 = (TauCeti.W1p.intervalTraceL hL uPos).2 :=
  Iff.rfl
/-- Characterization of `bastinCoronDomain` on pairs in `H¹(0, L) × H¹(0, L)`. -/
theorem w1pToBastinCoronState_mem_bastinCoronDomain_iff {L : ℝ} (hL : 0 < L) (k : ℝ)
    (uPos uNeg : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2) :
    w1pToBastinCoronState (uPos, uNeg) ∈ bastinCoronDomain hL k ↔
      (TauCeti.W1p.intervalTraceL hL uPos).1 = k * (TauCeti.W1p.intervalTraceL hL uNeg).1 ∧
      (TauCeti.W1p.intervalTraceL hL uNeg).2 = (TauCeti.W1p.intervalTraceL hL uPos).2 := by
  rw [mem_bastinCoronDomain_iff]
  constructor
  · rintro ⟨vPos, vNeg, heq, h1, h2⟩
    have huv := Prod.mk.inj (w1pToBastinCoronState_injective L heq)
    rw [huv.1, huv.2]; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨uPos, uNeg, rfl, h1, h2⟩
/-- Unique `H¹(0, L)` first component of an element of `bastinCoronDomain`. -/
def domainFstW1p {L : ℝ} (hL : 0 < L) {k : ℝ} {x : BastinCoronState L}
    (hx : x ∈ bastinCoronDomain hL k) :
    TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2 :=
  ((mem_bastinCoronDomain_iff hL k x).mp hx).choose
/-- Unique `H¹(0, L)` second component of an element of `bastinCoronDomain`. -/
def domainSndW1p {L : ℝ} (hL : 0 < L) {k : ℝ} {x : BastinCoronState L}
    (hx : x ∈ bastinCoronDomain hL k) :
    TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2 :=
  ((mem_bastinCoronDomain_iff hL k x).mp hx).choose_spec.choose
/-- Specification of `domainFstW1p` and `domainSndW1p`: they represent `x` and satisfy the
closed-loop boundary traces. -/
theorem domainW1p_spec {L : ℝ} (hL : 0 < L) {k : ℝ} {x : BastinCoronState L}
    (hx : x ∈ bastinCoronDomain hL k) :
    x = w1pToBastinCoronState (domainFstW1p hL hx, domainSndW1p hL hx) ∧
      (TauCeti.W1p.intervalTraceL hL (domainFstW1p hL hx)).1 =
        k * (TauCeti.W1p.intervalTraceL hL (domainSndW1p hL hx)).1 ∧
      (TauCeti.W1p.intervalTraceL hL (domainSndW1p hL hx)).2 =
        (TauCeti.W1p.intervalTraceL hL (domainFstW1p hL hx)).2 :=
  ((mem_bastinCoronDomain_iff hL k x).mp hx).choose_spec.choose_spec
/-- Uniqueness of `(domainFstW1p, domainSndW1p)` against any representing pair `(uPos, uNeg)`. -/
theorem domainW1p_eq_of {L : ℝ} (hL : 0 < L) {k : ℝ} {x : BastinCoronState L}
    (hx : x ∈ bastinCoronDomain hL k)
    {uPos uNeg : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2}
    (hxu : x = w1pToBastinCoronState (uPos, uNeg)) :
    domainFstW1p hL hx = uPos ∧ domainSndW1p hL hx = uNeg :=
  Prod.mk.inj (w1pToBastinCoronState_injective L ((domainW1p_spec hL hx).1.symm.trans hxu))
/-- Closed-loop transport operator `(δPos, δNeg) ↦ (-(δPos)', (δNeg)')` on
`bastinCoronDomain hL k`. -/
def bastinCoronTransportOp {L : ℝ} (hL : 0 < L) (k : ℝ) :
    BastinCoronState L →ₗ.[ℝ] BastinCoronState L where
  domain := bastinCoronDomain hL k
  toFun :=
    { toFun := fun x ↦ WithLp.toLp 2
        (-lpIooEquivIntervalL2 L (TauCeti.W1p.gradient (domainFstW1p hL x.2)),
          lpIooEquivIntervalL2 L (TauCeti.W1p.gradient (domainSndW1p hL x.2)))
      map_add' := fun x y ↦ by
        have hsum := domainW1p_eq_of hL (x + y).2
          (uPos := domainFstW1p hL x.2 + domainFstW1p hL y.2)
          (uNeg := domainSndW1p hL x.2 + domainSndW1p hL y.2) <| by
          change (x : BastinCoronState L) + (y : BastinCoronState L) =
            w1pToBastinCoronState
              ((domainFstW1p hL x.2, domainSndW1p hL x.2) +
                (domainFstW1p hL y.2, domainSndW1p hL y.2))
          rw [w1pToBastinCoronState_add, ← (domainW1p_spec hL x.2).1,
            ← (domainW1p_spec hL y.2).1]
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · simp only [WithLp.ofLp_add, Prod.fst_add, ← TauCeti.W1p.gradientL_apply,
            hsum.1, map_add, neg_add]
        · simp only [WithLp.ofLp_add, Prod.snd_add, ← TauCeti.W1p.gradientL_apply,
            hsum.2, map_add]
      map_smul' := fun c x ↦ by
        have hsmul := domainW1p_eq_of hL (c • x).2
          (uPos := c • domainFstW1p hL x.2) (uNeg := c • domainSndW1p hL x.2) <| by
          change c • (x : BastinCoronState L) =
            w1pToBastinCoronState (c • (domainFstW1p hL x.2, domainSndW1p hL x.2))
          rw [w1pToBastinCoronState_smul, ← (domainW1p_spec hL x.2).1]
        apply WithLp.ofLp_injective 2
        apply Prod.ext <;>
          simp [hsmul.1, hsmul.2, ← TauCeti.W1p.gradientL_apply, map_smul, smul_neg] }
/-- The domain of `bastinCoronTransportOp hL k` is `bastinCoronDomain hL k`. -/
@[simp]
theorem bastinCoronTransportOp_domain {L : ℝ} (hL : 0 < L) (k : ℝ) :
    (bastinCoronTransportOp hL k).domain = bastinCoronDomain hL k := by
  dsimp only [bastinCoronTransportOp]
/-- Explicit action of `bastinCoronTransportOp hL k` in terms of any representing `H¹` pair. -/
theorem bastinCoronTransportOp_apply {L : ℝ} (hL : 0 < L) (k : ℝ)
    (x : (bastinCoronTransportOp hL k).domain)
    {uPos uNeg : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2}
    (hxu : (x : BastinCoronState L) = w1pToBastinCoronState (uPos, uNeg)) :
    bastinCoronTransportOp hL k x = WithLp.toLp 2
      (-lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uPos),
        lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uNeg)) := by
  have hdom : (x : BastinCoronState L) ∈ bastinCoronDomain hL k :=
    bastinCoronTransportOp_domain hL k ▸ x.2
  have heq := domainW1p_eq_of hL hdom hxu
  change WithLp.toLp 2
    (-lpIooEquivIntervalL2 L (TauCeti.W1p.gradient (domainFstW1p hL hdom)),
      lpIooEquivIntervalL2 L (TauCeti.W1p.gradient (domainSndW1p hL hdom))) = _
  rw [heq.1, heq.2]
/-- Action of `bastinCoronTransportOp hL k` on an embedded `H¹` pair. -/
@[simp]
theorem bastinCoronTransportOp_w1pToBastinCoronState {L : ℝ} (hL : 0 < L) (k : ℝ)
    {uPos uNeg : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2}
    (hx : w1pToBastinCoronState (uPos, uNeg) ∈ (bastinCoronTransportOp hL k).domain) :
    bastinCoronTransportOp hL k ⟨w1pToBastinCoronState (uPos, uNeg), hx⟩ = WithLp.toLp 2
      (-lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uPos),
        lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uNeg)) :=
  bastinCoronTransportOp_apply hL k ⟨_, hx⟩ rfl
/-- `bastinCoronDomain hL k` is dense in `BastinCoronState L` (it contains `W^{1,2}_0(0, L)²`). -/
theorem dense_bastinCoronDomain {L : ℝ} (hL : 0 < L) (k : ℝ) :
    Dense (bastinCoronDomain hL k : Set (BastinCoronState L)) := by
  let Ω : Opens ℝ := ⟨Set.Ioo 0 L, isOpen_Ioo⟩
  let eW : (TauCeti.W1p0 volume Ω 2 × TauCeti.W1p0 volume Ω 2) → BastinCoronState L :=
    fun p ↦ w1pToBastinCoronState ((p.1 : TauCeti.W1p volume Ω 2), (p.2 : TauCeti.W1p volume Ω 2))
  have hrange : DenseRange eW := by
    let valL := TauCeti.W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)
    have hd2 : DenseRange (Prod.map valL valL) :=
      TauCeti.W1p0.denseRange_valueL_two.prodMap TauCeti.W1p0.denseRange_valueL_two
    have hcomp1 : DenseRange (Prod.map (lpIooEquivIntervalL2 L) (lpIooEquivIntervalL2 L) ∘
        Prod.map valL valL) :=
      ((lpIooEquivIntervalL2 L).toHomeomorph.prodCongr
        (lpIooEquivIntervalL2 L).toHomeomorph).surjective.denseRange.comp hd2
        ((lpIooEquivIntervalL2 L).continuous.prodMap (lpIooEquivIntervalL2 L).continuous)
    let eLp := (WithLp.prodContinuousLinearEquiv 2 ℝ
      (IntervalL2 0 L) (IntervalL2 0 L)).symm
    have hcomp2 : DenseRange (eLp ∘
        (Prod.map (lpIooEquivIntervalL2 L) (lpIooEquivIntervalL2 L) ∘ Prod.map valL valL)) :=
      eLp.surjective.denseRange.comp hcomp1 eLp.continuous
    refine hcomp2.mono ?_
    rintro _ ⟨p, rfl⟩
    refine ⟨p, ?_⟩
    apply WithLp.ofLp_injective 2
    simp [eW, eLp, w1pToBastinCoronState, Prod.map, valL]
  refine hrange.mono ?_
  rintro _ ⟨p, rfl⟩
  refine (w1pToBastinCoronState_mem_bastinCoronDomain_iff hL k _ _).mpr ?_
  have h1 := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hL p.1.2
  have h2 := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hL p.2.2
  rw [h1, h2]
  simp
/-- Bounded source coupling operator `(δPos, δNeg) ↦ (-M • δNeg, -M • δPos)` on
`BastinCoronState L`. -/
def bastinCoronSourceOp (L M : ℝ) : BastinCoronState L →L[ℝ] BastinCoronState L :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (IntervalL2 0 L) (IntervalL2 0 L)
  let swap : (IntervalL2 0 L × IntervalL2 0 L) →L[ℝ]
      (IntervalL2 0 L × IntervalL2 0 L) :=
    ((-M) • ContinuousLinearMap.snd ℝ _ _).prod ((-M) • ContinuousLinearMap.fst ℝ _ _)
  (e.symm : _ →L[ℝ] _).comp (swap.comp (e : _ →L[ℝ] _))
/-- Unfolding formula for `bastinCoronSourceOp`. -/
theorem bastinCoronSourceOp_def (L M : ℝ) (x : BastinCoronState L) :
    bastinCoronSourceOp L M x = WithLp.toLp 2 (-M • x.ofLp.2, -M • x.ofLp.1) := by
  rw [bastinCoronSourceOp]; rfl
/-- Pointwise evaluation of `bastinCoronSourceOp`. -/
@[simp, grind =]
theorem bastinCoronSourceOp_apply (L M : ℝ) (x : BastinCoronState L) :
    bastinCoronSourceOp L M x = WithLp.toLp 2 (-M • x.ofLp.2, -M • x.ofLp.1) :=
  bastinCoronSourceOp_def L M x
/-- Exact norm preservation up to `|M|` for `bastinCoronSourceOp`. -/
theorem norm_bastinCoronSourceOp_apply (L M : ℝ) (x : BastinCoronState L) :
    ‖bastinCoronSourceOp L M x‖ = |M| * ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg M) (norm_nonneg x)), mul_pow,
    bastinCoronState_norm_sq, bastinCoronState_norm_sq, bastinCoronSourceOp_apply]
  simp only [norm_smul, Real.norm_eq_abs, neg_smul, norm_neg]
  ring
/-- Operator norm bound `‖bastinCoronSourceOp L M‖ ≤ |M|`. -/
theorem norm_bastinCoronSourceOp_le (L M : ℝ) : ‖bastinCoronSourceOp L M‖ ≤ |M| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg M) fun x ↦
    (norm_bastinCoronSourceOp_apply L M x).le
/-- Full closed-loop linear Bastin--Coron generator: transport plus bounded source coupling. -/
def bastinCoronOp {L : ℝ} (hL : 0 < L) (M k : ℝ) :
    BastinCoronState L →ₗ.[ℝ] BastinCoronState L :=
  (bastinCoronSourceOp L M : BastinCoronState L →ₗ[ℝ] BastinCoronState L) +ᵥ
    bastinCoronTransportOp hL k
/-- The domain of `bastinCoronOp hL M k` equals `bastinCoronDomain hL k`. -/
@[simp]
theorem bastinCoronOp_domain {L : ℝ} (hL : 0 < L) (M k : ℝ) :
    (bastinCoronOp hL M k).domain = bastinCoronDomain hL k := by
  rw [bastinCoronOp, LinearPMap.vadd_domain, bastinCoronTransportOp_domain]
/-- Action of `bastinCoronOp hL M k` on a domain vector represented by `(uPos, uNeg)`. -/
theorem bastinCoronOp_apply {L : ℝ} (hL : 0 < L) (M k : ℝ)
    (x : (bastinCoronOp hL M k).domain)
    {uPos uNeg : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2}
    (hxu : (x : BastinCoronState L) = w1pToBastinCoronState (uPos, uNeg)) :
    bastinCoronOp hL M k x =
      bastinCoronSourceOp L M (x : BastinCoronState L) +
        WithLp.toLp 2 (-lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uPos),
          lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uNeg)) := by
  have hx' : (x : BastinCoronState L) ∈ (bastinCoronTransportOp hL k).domain := by
    rw [bastinCoronTransportOp_domain, ← bastinCoronOp_domain hL M k]; exact x.2
  change bastinCoronSourceOp L M (x : BastinCoronState L) +
    bastinCoronTransportOp hL k ⟨(x : BastinCoronState L), hx'⟩ = _
  rw [bastinCoronTransportOp_apply hL k ⟨_, hx'⟩ hxu]
/-- `bastinCoronOp hL M k` is densely defined. -/
theorem dense_bastinCoronOp_domain {L : ℝ} (hL : 0 < L) (M k : ℝ) :
    Dense ((bastinCoronOp hL M k).domain : Set (BastinCoronState L)) := by
  rw [bastinCoronOp_domain]; exact dense_bastinCoronDomain hL k
/-! ### 3. Weighted quadratic energy and static integration by parts -/
/-- Weighted quadratic Lyapunov energy functional on `BastinCoronState L`:
`E(δ) = (1 / 2) ∫₀ᴸ (wPos(y) δPos(y)² + wNeg(y) δNeg(y)²) dy`. -/
def weightedBastinCoronEnergy (L : ℝ) (wPos wNeg : ℝ → ℝ) (x : BastinCoronState L) : ℝ :=
  (1 / 2) * ∫ y in (0 : ℝ)..L, wPos y * (x.ofLp.1 y) ^ 2 + wNeg y * (x.ofLp.2 y) ^ 2
/-- Unfolding formula for `weightedBastinCoronEnergy`. -/
theorem weightedBastinCoronEnergy_def (L : ℝ) (wPos wNeg : ℝ → ℝ) (x : BastinCoronState L) :
    weightedBastinCoronEnergy L wPos wNeg x =
      (1 / 2) * ∫ y in (0 : ℝ)..L, wPos y * (x.ofLp.1 y) ^ 2 + wNeg y * (x.ofLp.2 y) ^ 2 := by
  rw [weightedBastinCoronEnergy]
private lemma memLp_of_continuousOn_Icc {L : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 L)) :
    MemLp f 2 (volume.restrict (Set.Ioc 0 L)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact hC y (Set.Ioc_subset_Icc_self hy)
private lemma mulBoundedL2_of_continuousOn {L : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 L)) :
    ∃ (C : ℝ) (_ : AEStronglyMeasurable w (volume.restrict (Set.Ioc 0 L)))
      (_ : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 L)), |w y| ≤ C), True := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hm : AEStronglyMeasurable w (volume.restrict (Set.Ioc 0 L)) :=
    (hw.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hb : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 L)), |w y| ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    simpa [Real.norm_eq_abs] using hC y (Set.Ioc_subset_Icc_self hy)
  exact ⟨C, hm, hb, trivial⟩
private lemma integrableOn_Ioc_mul_sq {L : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 L)) (u : IntervalL2 0 L) :
    Integrable (fun y ↦ w y * (u y) ^ 2) (volume.restrict (Set.Ioc 0 L)) := by
  obtain ⟨_, hm, hb, _⟩ := mulBoundedL2_of_continuousOn hw
  refine (L2.integrable_inner (𝕜 := ℝ) (mulBoundedL2 w hm hb u) u).congr ?_
  filter_upwards [coeFn_mulBoundedL2 w hm hb u] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial]; ring
private lemma integrableOn_Ioc_mul_mul {L : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 L)) (u v : IntervalL2 0 L) :
    Integrable (fun y ↦ w y * u y * v y) (volume.restrict (Set.Ioc 0 L)) := by
  obtain ⟨_, hm, hb, _⟩ := mulBoundedL2_of_continuousOn hw
  refine (L2.integrable_inner (𝕜 := ℝ) (mulBoundedL2 w hm hb u) v).congr ?_
  filter_upwards [coeFn_mulBoundedL2 w hm hb u] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial]; ring
private lemma integral_sq_eq_norm_sq_Ioc {L : ℝ} (u : IntervalL2 0 L) :
    ∫ y in Set.Ioc (0 : ℝ) L, (u y) ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun y ↦ by simp [sq])
private lemma inner_mulBoundedL2_symm {L C : ℝ} {w : ℝ → ℝ}
    {hm : AEStronglyMeasurable w (volume.restrict (Set.Ioc 0 L))}
    {hb : ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 L)), |w y| ≤ C}
    (u v : IntervalL2 0 L) :
    ⟪mulBoundedL2 w hm hb u, v⟫_ℝ =
      ⟪u, mulBoundedL2 w hm hb v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulBoundedL2 w hm hb u,
    coeFn_mulBoundedL2 w hm hb v] with y hu hv
  rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, hu, hv]
  ring
private lemma weightedBastinCoronEnergy_eq_half_inner {L : ℝ} (hL : 0 ≤ L)
    {wPos wNeg : ℝ → ℝ} (hwPos : ContinuousOn wPos (Set.Icc 0 L))
    (hwNeg : ContinuousOn wNeg (Set.Icc 0 L)) :
    ∃ Wop : BastinCoronState L →L[ℝ] BastinCoronState L,
      ContinuousLinearMap.adjoint Wop = Wop ∧
      ∀ x : BastinCoronState L,
        weightedBastinCoronEnergy L wPos wNeg x = (1 / 2) * ⟪Wop x, x⟫_ℝ := by
  obtain ⟨_, hm₁, hb₁, _⟩ := mulBoundedL2_of_continuousOn hwPos
  obtain ⟨_, hm₂, hb₂, _⟩ := mulBoundedL2_of_continuousOn hwNeg
  let M₁ := mulBoundedL2 wPos hm₁ hb₁
  let M₂ := mulBoundedL2 wNeg hm₂ hb₂
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (IntervalL2 0 L) (IntervalL2 0 L)
  let Wop : BastinCoronState L →L[ℝ] BastinCoronState L :=
    (e.symm : _ →L[ℝ] _).comp ((M₁.prodMap M₂).comp (e : _ →L[ℝ] _))
  refine ⟨Wop, ?_, fun x ↦ ?_⟩
  · refine ((ContinuousLinearMap.eq_adjoint_iff Wop Wop).mpr fun a b ↦ ?_).symm
    have hW (z : BastinCoronState L) : Wop z = WithLp.toLp 2 (M₁ z.ofLp.1, M₂ z.ofLp.2) := rfl
    rw [hW a, hW b, bastinCoronState_inner, bastinCoronState_inner,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp,
      inner_mulBoundedL2_symm a.ofLp.1 b.ofLp.1,
      inner_mulBoundedL2_symm a.ofLp.2 b.ofLp.2]
  · have hW : Wop x = WithLp.toLp 2 (M₁ x.ofLp.1, M₂ x.ofLp.2) := rfl
    rw [weightedBastinCoronEnergy_def, intervalIntegral.integral_of_le hL,
      integral_add (integrableOn_Ioc_mul_sq hwPos x.ofLp.1)
        (integrableOn_Ioc_mul_sq hwNeg x.ofLp.2),
      hW, bastinCoronState_inner, WithLp.ofLp_toLp,
      inner_mulBoundedL2_self, inner_mulBoundedL2_self]
/-- Continuity of `weightedBastinCoronEnergy L wPos wNeg` on `BastinCoronState L` whenever the
weights are continuous on `[0, L]`. -/
theorem continuous_weightedBastinCoronEnergy {L : ℝ} (hL : 0 ≤ L) {wPos wNeg : ℝ → ℝ}
    (hwPos : ContinuousOn wPos (Set.Icc 0 L)) (hwNeg : ContinuousOn wNeg (Set.Icc 0 L)) :
    Continuous (weightedBastinCoronEnergy L wPos wNeg) := by
  obtain ⟨Wop, _, hrep⟩ := weightedBastinCoronEnergy_eq_half_inner hL hwPos hwNeg
  have hfn : weightedBastinCoronEnergy L wPos wNeg = fun x ↦ (1 / 2) * ⟪Wop x, x⟫_ℝ := funext hrep
  rw [hfn]
  exact continuous_const.mul ((Wop.continuous).inner continuous_id)
private lemma weightedBastinCoronEnergy_mono {L : ℝ} (hL : 0 ≤ L) {uPos uNeg vPos vNeg : ℝ → ℝ}
    (hu1 : ContinuousOn uPos (Set.Icc 0 L)) (hu2 : ContinuousOn uNeg (Set.Icc 0 L))
    (hv1 : ContinuousOn vPos (Set.Icc 0 L)) (hv2 : ContinuousOn vNeg (Set.Icc 0 L))
    (hle : ∀ y ∈ Set.Icc 0 L, uPos y ≤ vPos y ∧ uNeg y ≤ vNeg y) (x : BastinCoronState L) :
    weightedBastinCoronEnergy L uPos uNeg x ≤ weightedBastinCoronEnergy L vPos vNeg x := by
  have hi1 := (integrableOn_Ioc_mul_sq hu1 x.ofLp.1).add
    (integrableOn_Ioc_mul_sq hu2 x.ofLp.2)
  have hi2 := (integrableOn_Ioc_mul_sq hv1 x.ofLp.1).add
    (integrableOn_Ioc_mul_sq hv2 x.ofLp.2)
  rw [weightedBastinCoronEnergy_def, weightedBastinCoronEnergy_def,
    intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le hL]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hi1 hi2 measurableSet_Ioc fun y hy ↦ ?_)
    (by positivity)
  obtain ⟨h1, h2⟩ := hle y (Set.Ioc_subset_Icc_self hy)
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
private lemma weightedBastinCoronEnergy_const {L c : ℝ} (hL : 0 ≤ L) (x : BastinCoronState L) :
    weightedBastinCoronEnergy L (fun _ ↦ c) (fun _ ↦ c) x = (c / 2) * ‖x‖ ^ 2 := by
  rw [weightedBastinCoronEnergy_def, intervalIntegral.integral_of_le hL,
    integral_add (integrableOn_Ioc_mul_sq continuousOn_const x.ofLp.1)
      (integrableOn_Ioc_mul_sq continuousOn_const x.ofLp.2),
    integral_const_mul, integral_const_mul,
    integral_sq_eq_norm_sq_Ioc, integral_sq_eq_norm_sq_Ioc, bastinCoronState_norm_sq]
  ring
/-- Lower norm-equivalence bound for `weightedBastinCoronEnergy`. -/
theorem mul_norm_sq_le_weightedBastinCoronEnergy {L m : ℝ} (hL : 0 ≤ L) {wPos wNeg : ℝ → ℝ}
    (hwPos : ContinuousOn wPos (Set.Icc 0 L)) (hwNeg : ContinuousOn wNeg (Set.Icc 0 L))
    (hm : ∀ y ∈ Set.Icc 0 L, m ≤ wPos y ∧ m ≤ wNeg y) (x : BastinCoronState L) :
    (m / 2) * ‖x‖ ^ 2 ≤ weightedBastinCoronEnergy L wPos wNeg x := by
  rw [← weightedBastinCoronEnergy_const hL x]
  exact weightedBastinCoronEnergy_mono hL continuousOn_const continuousOn_const hwPos hwNeg hm x
/-- Upper norm-equivalence bound for `weightedBastinCoronEnergy`. -/
theorem weightedBastinCoronEnergy_le_mul_norm_sq {L Mw : ℝ} (hL : 0 ≤ L) {wPos wNeg : ℝ → ℝ}
    (hwPos : ContinuousOn wPos (Set.Icc 0 L)) (hwNeg : ContinuousOn wNeg (Set.Icc 0 L))
    (hM : ∀ y ∈ Set.Icc 0 L, wPos y ≤ Mw ∧ wNeg y ≤ Mw) (x : BastinCoronState L) :
    weightedBastinCoronEnergy L wPos wNeg x ≤ (Mw / 2) * ‖x‖ ^ 2 := by
  rw [← weightedBastinCoronEnergy_const hL x]
  exact weightedBastinCoronEnergy_mono hL hwPos hwNeg continuousOn_const continuousOn_const hM x
/-- Nonnegativity of `weightedBastinCoronEnergy` when the weights are nonnegative on `[0, L]`. -/
theorem weightedBastinCoronEnergy_nonneg {L : ℝ} (hL : 0 ≤ L) {wPos wNeg : ℝ → ℝ}
    (hwPos : ContinuousOn wPos (Set.Icc 0 L)) (hwNeg : ContinuousOn wNeg (Set.Icc 0 L))
    (hnonneg : ∀ y ∈ Set.Icc 0 L, 0 ≤ wPos y ∧ 0 ≤ wNeg y) (x : BastinCoronState L) :
    0 ≤ weightedBastinCoronEnergy L wPos wNeg x := by
  have h := mul_norm_sq_le_weightedBastinCoronEnergy hL hwPos hwNeg hnonneg x
  linarith
private lemma integral_mul_gradient_mul_value {L : ℝ} (hL : 0 < L)
    {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w)
    (u : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2) :
    ∫ y in (0 : ℝ)..L, w y * TauCeti.W1p.gradient u y * TauCeti.W1p.value u y =
      (1 / 2) * (w L * (TauCeti.W1p.intervalTraceL hL u).2 ^ 2 -
        w 0 * (TauCeti.W1p.intervalTraceL hL u).1 ^ 2 -
        ∫ y in (0 : ℝ)..L, deriv w y * (TauCeti.W1p.value u y) ^ 2) := by
  let uRep : ℝ → ℝ := fun y ↦ TauCeti.W1p.intervalRepresentativeL hL u (Set.projIcc 0 L hL.le y)
  have hu_ac := TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hL u
  have hu_deriv := TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hL u
  have hu_sq_deriv : ∀ᵐ y, y ∈ Set.uIoc 0 L →
      HasDerivAt (uRep * uRep) (2 * uRep y * TauCeti.W1p.gradient u y) y := by
    filter_upwards [hu_deriv] with y hy hyI
    exact ((hy hyI).mul (hy hyI)).congr_deriv (by ring)
  have hibp :=
    hw.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (hu_ac.mul hu_ac)
      (Eventually.of_forall fun y _ ↦ (hw.differentiable one_ne_zero y).hasDerivAt)
      hu_sq_deriv
  have hu0 : uRep 0 = (TauCeti.W1p.intervalTraceL hL u).1 := by
    simp [uRep, TauCeti.W1p.intervalTraceL_apply]
  have huL : uRep L = (TauCeti.W1p.intervalTraceL hL u).2 := by
    simp [uRep, TauCeti.W1p.intervalTraceL_apply]
  have hae : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] uRep :=
    restrict_Ioo_eq_Ioc L ▸ TauCeti.W1p.value_ae_eq_intervalRepresentativeL hL u
  have hLHS : ∫ y in (0 : ℝ)..L, w y * (2 * uRep y * TauCeti.W1p.gradient u y) =
      2 * ∫ y in (0 : ℝ)..L, w y * TauCeti.W1p.gradient u y * TauCeti.W1p.value u y := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      ← integral_const_mul]
    refine integral_congr_ae ?_; filter_upwards [hae] with y hy; rw [hy]; ring
  have hRHS : ∫ y in (0 : ℝ)..L, deriv w y * (uRep * uRep) y =
      ∫ y in (0 : ℝ)..L, deriv w y * (TauCeti.W1p.value u y) ^ 2 := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le]
    refine integral_congr_ae ?_; filter_upwards [hae] with y hy
    simp only [Pi.mul_apply, hy]; ring
  rw [hLHS, hRHS] at hibp
  have hmul : (uRep * uRep) L = (TauCeti.W1p.intervalTraceL hL u).2 ^ 2 := by
    simp [Pi.mul_apply, huL, sq]
  have hmul0 : (uRep * uRep) 0 = (TauCeti.W1p.intervalTraceL hL u).1 ^ 2 := by
    simp [Pi.mul_apply, hu0, sq]
  rw [hmul, hmul0] at hibp; linarith
private lemma weightedInner_bastinCoronTransportOp {L : ℝ} (hL : 0 < L) {k : ℝ}
    {wPos wNeg : ℝ → ℝ} (hwPos : ContDiff ℝ 1 wPos) (hwNeg : ContDiff ℝ 1 wNeg)
    {uPos uNeg : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2}
    (hbc : (TauCeti.W1p.intervalTraceL hL uPos).1 = k * (TauCeti.W1p.intervalTraceL hL uNeg).1 ∧
      (TauCeti.W1p.intervalTraceL hL uNeg).2 = (TauCeti.W1p.intervalTraceL hL uPos).2) :
    ∫ y in (0 : ℝ)..L,
        (wPos y * (-TauCeti.W1p.gradient uPos y) * TauCeti.W1p.value uPos y +
          wNeg y * TauCeti.W1p.gradient uNeg y * TauCeti.W1p.value uNeg y) =
      ((1 / 2) * ∫ y in (0 : ℝ)..L,
        (deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2 -
          deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2)) +
      (1 / 2) * ((wNeg L - wPos L) * (TauCeti.W1p.intervalTraceL hL uPos).2 ^ 2 +
        (wPos 0 * k ^ 2 - wNeg 0) * (TauCeti.W1p.intervalTraceL hL uNeg).1 ^ 2) := by
  let vPos := lpIooEquivIntervalL2 L (TauCeti.W1p.value uPos)
  let gPos := lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uPos)
  let vNeg := lpIooEquivIntervalL2 L (TauCeti.W1p.value uNeg)
  let gNeg := lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uNeg)
  have hint1 : Integrable
      (fun y ↦ wPos y * (-TauCeti.W1p.gradient uPos y) * TauCeti.W1p.value uPos y)
      (volume.restrict (Set.Ioc 0 L)) := by
    refine (integrableOn_Ioc_mul_mul hwPos.continuous.continuousOn gPos vPos).neg.congr ?_
    filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient uPos),
      coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uPos)] with y h1 h2
    rw [Pi.neg_apply, h1, h2]; ring
  have hint2 : Integrable
      (fun y ↦ wNeg y * TauCeti.W1p.gradient uNeg y * TauCeti.W1p.value uNeg y)
      (volume.restrict (Set.Ioc 0 L)) := by
    refine (integrableOn_Ioc_mul_mul hwNeg.continuous.continuousOn gNeg vNeg).congr ?_
    filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient uNeg),
      coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uNeg)] with y h1 h2; rw [h1, h2]
  have hint3 : Integrable (fun y ↦ deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2)
      (volume.restrict (Set.Ioc 0 L)) := by
    refine (integrableOn_Ioc_mul_sq (hwPos.continuous_deriv le_rfl).continuousOn
      vPos).congr ?_
    filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uPos)] with y h1; rw [h1]
  have hint4 : Integrable (fun y ↦ deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2)
      (volume.restrict (Set.Ioc 0 L)) := by
    refine (integrableOn_Ioc_mul_sq (hwNeg.continuous_deriv le_rfl).continuousOn
      vNeg).congr ?_
    filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uNeg)] with y h1; rw [h1]
  have hsplitL : ∫ y in (0 : ℝ)..L,
      (wPos y * (-TauCeti.W1p.gradient uPos y) * TauCeti.W1p.value uPos y +
        wNeg y * TauCeti.W1p.gradient uNeg y * TauCeti.W1p.value uNeg y) =
      -(∫ y in (0 : ℝ)..L, wPos y * TauCeti.W1p.gradient uPos y * TauCeti.W1p.value uPos y) +
      ∫ y in (0 : ℝ)..L, wNeg y * TauCeti.W1p.gradient uNeg y * TauCeti.W1p.value uNeg y := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_of_le hL.le, integral_add hint1 hint2, ← integral_neg]
    congr 1; refine integral_congr_ae (.of_forall fun y ↦ by ring)
  have hsplitR : (∫ y in (0 : ℝ)..L,
      (deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2 -
        deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2)) =
      (∫ y in (0 : ℝ)..L, deriv wPos y * (TauCeti.W1p.value uPos y) ^ 2) -
      ∫ y in (0 : ℝ)..L, deriv wNeg y * (TauCeti.W1p.value uNeg y) ^ 2 := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_of_le hL.le, integral_sub hint3 hint4]
  rw [hsplitL, hsplitR,
    integral_mul_gradient_mul_value hL hwPos uPos,
    integral_mul_gradient_mul_value hL hwNeg uNeg, hbc.1, hbc.2]
  ring
/-! ### 4. Semigroup generation via Lumer--Phillips and bounded perturbation -/
private lemma abs_lt_exp_two_mul_of_gt {L k μ : ℝ} (hL : 0 < L)
    (hμ : Real.log (k ^ 2 + 1) / (4 * L) < μ) :
    |k| < Real.exp (2 * μ * L) := by
  have hlt1 : |k| < Real.sqrt (k ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg k) (lt_add_one _)
  have harg : Real.log (k ^ 2 + 1) / 2 < 2 * μ * L := by
    have h1 : Real.log (k ^ 2 + 1) / (4 * L) * (4 * L) < μ * (4 * L) :=
      mul_lt_mul_of_pos_right hμ (by linarith)
    rw [div_mul_cancel₀ _ (by linarith)] at h1
    linarith
  have hlt2 : Real.sqrt (k ^ 2 + 1) < Real.exp (2 * μ * L) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), Real.exp_lt_exp]
    linarith
  exact hlt1.trans hlt2
private lemma exists_w1p_of_exp_primitive {L μ : ℝ} (hL : 0 < L) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 L)))
    (hg : MemLp g 2 (volume.restrict (Set.Ioo 0 L)))
    (hfc : AbsolutelyContinuousOnInterval f 0 L)
    (hdf : deriv f =ᵐ[volume.restrict (Set.Ioo 0 L)] fun x ↦ μ * f x + g x) :
    ∃ U : TauCeti.W1p volume ⟨Set.Ioo 0 L, isOpen_Ioo⟩ 2,
      (TauCeti.W1p.value U : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 L)] f ∧
      (TauCeti.W1p.gradient U : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 L)]
        (fun x ↦ μ * f x + g x) ∧
      TauCeti.W1p.intervalTraceL hL U = (f 0, f L) := by
  have hdm : MemLp (deriv f) 2 (volume.restrict (Set.Ioo 0 L)) :=
    ((hf.const_mul μ).add hg).ae_eq hdf.symm
  obtain ⟨U, hUv, hUg⟩ := hfc.exists_w1p_value_gradient_ae_eq hdm
  have hrep : ∀ t : Set.Icc 0 L, TauCeti.W1p.intervalRepresentativeL hL U t = f t.val := by
    let w : C(Set.Icc 0 L, ℝ) :=
      ⟨fun t ↦ f t.val, (Set.uIcc_of_le hL.le ▸ hfc.continuousOn).domRestrict⟩
    have heq : TauCeti.W1p.intervalRepresentativeL hL U = w := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hL U w).2
      filter_upwards [hUv, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      dsimp [w]
      rw [Set.projIcc_of_mem hL.le (Set.Ioo_subset_Icc_self hmem)]
      exact ht
    intro t; exact congrArg (fun q : C(Set.Icc 0 L, ℝ) ↦ q t) heq
  refine ⟨U, hUv, hUg.trans hdf, ?_⟩
  rw [TauCeti.W1p.intervalTraceL_apply, hrep, hrep]

/-- **Explicit resolvent surjectivity** of `μ • I - bastinCoronTransportOp hL k` for every
`μ > log (k² + 1) / (4 L)`, constructed from the 1D integrating factor formulas on `[0, L]`. -/
theorem surjective_smul_sub_bastinCoronTransportOp {L : ℝ} (hL : 0 < L) (k μ : ℝ)
    (hμ : Real.log (k ^ 2 + 1) / (4 * L) < μ) :
    Function.Surjective fun x : (bastinCoronTransportOp hL k).domain ↦
      μ • (x : BastinCoronState L) - bastinCoronTransportOp hL k x := by
  intro f
  let fPos : ℝ → ℝ := f.ofLp.1
  let fNeg : ℝ → ℝ := f.ofLp.2
  have hfPos_lp : MemLp fPos 2 (volume.restrict (Set.Ioo 0 L)) :=
    restrict_Ioo_eq_Ioc L ▸ Lp.memLp f.ofLp.1
  have hfNeg_lp : MemLp fNeg 2 (volume.restrict (Set.Ioo 0 L)) :=
    restrict_Ioo_eq_Ioc L ▸ Lp.memLp f.ofLp.2
  have hint_pos : IntervalIntegrable (fun s ↦ Real.exp (μ * s) * fPos s) volume 0 L :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr
      (hfPos_lp.integrable one_le_two)).continuousOn_mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hint_neg : IntervalIntegrable (fun s ↦ Real.exp (-μ * s) * fNeg s) volume 0 L :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mpr
      (hfNeg_lp.integrable one_le_two)).continuousOn_mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  let Ipos : ℝ := Real.exp (-μ * L) * ∫ s in (0 : ℝ)..L, Real.exp (μ * s) * fPos s
  let Ineg : ℝ := ∫ s in (0 : ℝ)..L, Real.exp (-μ * s) * fNeg s
  have hden_pos : 0 < 1 - k * Real.exp (-(2 * μ * L)) := by
    have hlt := abs_lt_exp_two_mul_of_gt hL hμ
    have hprod : k * Real.exp (-(2 * μ * L)) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact (le_abs_self k).trans_lt hlt
    linarith
  let cPos : ℝ := k * (Real.exp (-μ * L) * Ipos + Ineg) / (1 - k * Real.exp (-(2 * μ * L)))
  let cNeg : ℝ := Real.exp (-μ * L) * cPos + Ipos
  let Ppos : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, Real.exp (μ * s) * fPos s
  let Pneg : ℝ → ℝ := fun x ↦ ∫ s in x..L, Real.exp (-μ * s) * fNeg s
  let uPosFun : ℝ → ℝ := fun x ↦ Real.exp (-μ * x) * (cPos + Ppos x)
  let uNegFun : ℝ → ℝ := fun x ↦ Real.exp (μ * x) * (Real.exp (-μ * L) * cNeg + Pneg x)
  have hPpos_ac : AbsolutelyContinuousOnInterval Ppos 0 L :=
    hint_pos.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hPneg_eq : Pneg = fun x ↦ -∫ s in L..x, Real.exp (-μ * s) * fNeg s := by
    ext x; simp only [Pneg, intervalIntegral.integral_symm L x]
  have hPneg_ac : AbsolutelyContinuousOnInterval Pneg 0 L := by
    rw [hPneg_eq]
    exact (hint_neg.absolutelyContinuousOnInterval_intervalIntegral (c := L) (by simp)).neg
  have huPos_ac : AbsolutelyContinuousOnInterval uPosFun 0 L :=
    ((Real.contDiff_exp.comp (contDiff_const.mul
      contDiff_id)).contDiffOn.absolutelyContinuousOnInterval).mul
      ((contDiffOn_const (c := cPos)).absolutelyContinuousOnInterval.add hPpos_ac)
  have huNeg_ac : AbsolutelyContinuousOnInterval uNegFun 0 L :=
    ((Real.contDiff_exp.comp (contDiff_const.mul
      contDiff_id)).contDiffOn.absolutelyContinuousOnInterval).mul
      ((contDiffOn_const (c := Real.exp (-μ * L) * cNeg)).absolutelyContinuousOnInterval.add
        hPneg_ac)
  have hPpos_deriv : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 L)),
      HasDerivAt Ppos (Real.exp (μ * x) * fPos x) x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hint_pos.ae_hasDerivAt_integral] with x hx hmem
    have hx_uIcc : x ∈ Set.uIcc 0 L := Set.uIcc_of_le hL.le ▸ Set.Ioo_subset_Icc_self hmem
    have h0_uIcc : (0 : ℝ) ∈ Set.uIcc 0 L := Set.uIcc_of_le hL.le ▸ ⟨le_rfl, hL.le⟩
    exact hx hx_uIcc 0 h0_uIcc
  have hPneg_deriv : ∀ᵐ x ∂(volume.restrict (Set.Ioo 0 L)),
      HasDerivAt Pneg (-(Real.exp (-μ * x) * fNeg x)) x := by
    rw [hPneg_eq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hint_neg.ae_hasDerivAt_integral] with x hx hmem
    have hx_uIcc : x ∈ Set.uIcc 0 L := Set.uIcc_of_le hL.le ▸ Set.Ioo_subset_Icc_self hmem
    have hL_uIcc : L ∈ Set.uIcc 0 L := Set.uIcc_of_le hL.le ▸ ⟨hL.le, le_rfl⟩
    exact (hx hx_uIcc L hL_uIcc).neg
  have huPos_deriv : deriv uPosFun =ᵐ[volume.restrict (Set.Ioo 0 L)]
      fun x ↦ -μ * uPosFun x + fPos x := by
    filter_upwards [hPpos_deriv] with x hx
    have h1 : HasDerivAt (fun t ↦ Real.exp (-μ * t)) (-μ * Real.exp (-μ * x)) x :=
      (((hasDerivAt_id x).const_mul (-μ)).exp).congr_deriv (by dsimp; ring)
    have hmul := h1.mul (hx.const_add cPos)
    change deriv ((fun t ↦ Real.exp (-μ * t)) * (fun t ↦ cPos + Ppos t)) x = _
    rw [hmul.deriv]
    have hexp : Real.exp (-μ * x) * Real.exp (μ * x) = 1 := by rw [← Real.exp_add]; simp
    dsimp only [uPosFun]
    calc (-μ * Real.exp (-μ * x)) * (cPos + Ppos x) +
          Real.exp (-μ * x) * (Real.exp (μ * x) * fPos x)
        = -μ * (Real.exp (-μ * x) * (cPos + Ppos x)) +
            (Real.exp (-μ * x) * Real.exp (μ * x)) * fPos x := by ring
      _ = -μ * (Real.exp (-μ * x) * (cPos + Ppos x)) + fPos x := by rw [hexp, one_mul]
  have huNeg_deriv : deriv uNegFun =ᵐ[volume.restrict (Set.Ioo 0 L)]
      fun x ↦ μ * uNegFun x + -fNeg x := by
    filter_upwards [hPneg_deriv] with x hx
    have h1 : HasDerivAt (fun t ↦ Real.exp (μ * t)) (μ * Real.exp (μ * x)) x :=
      (((hasDerivAt_id x).const_mul μ).exp).congr_deriv (by dsimp; ring)
    have hmul := h1.mul (hx.const_add (Real.exp (-μ * L) * cNeg))
    change deriv ((fun t ↦ Real.exp (μ * t)) *
      (fun t ↦ Real.exp (-μ * L) * cNeg + Pneg t)) x = _
    rw [hmul.deriv]
    have hexp : Real.exp (μ * x) * Real.exp (-μ * x) = 1 := by rw [← Real.exp_add]; simp
    dsimp only [uNegFun]
    calc (μ * Real.exp (μ * x)) * (Real.exp (-μ * L) * cNeg + Pneg x) +
          Real.exp (μ * x) * (-(Real.exp (-μ * x) * fNeg x))
        = μ * (Real.exp (μ * x) * (Real.exp (-μ * L) * cNeg + Pneg x)) -
            (Real.exp (μ * x) * Real.exp (-μ * x)) * fNeg x := by ring
      _ = μ * (Real.exp (μ * x) * (Real.exp (-μ * L) * cNeg + Pneg x)) + -fNeg x := by
            rw [hexp, one_mul]; ring
  have huPos_lp : MemLp uPosFun 2 (volume.restrict (Set.Ioo 0 L)) :=
    restrict_Ioo_eq_Ioc L ▸ memLp_of_continuousOn_Icc
      (Set.uIcc_of_le hL.le ▸ huPos_ac.continuousOn)
  have huNeg_lp : MemLp uNegFun 2 (volume.restrict (Set.Ioo 0 L)) :=
    restrict_Ioo_eq_Ioc L ▸ memLp_of_continuousOn_Icc
      (Set.uIcc_of_le hL.le ▸ huNeg_ac.continuousOn)
  obtain ⟨Upos, hUposV, hUposG, hUposTr⟩ :=
    exists_w1p_of_exp_primitive hL huPos_lp hfPos_lp huPos_ac huPos_deriv
  obtain ⟨Uneg, hUnegV, hUnegG, hUnegTr⟩ :=
    exists_w1p_of_exp_primitive hL huNeg_lp hfNeg_lp.neg huNeg_ac huNeg_deriv
  have hbc1 : (TauCeti.W1p.intervalTraceL hL Upos).1 =
      k * (TauCeti.W1p.intervalTraceL hL Uneg).1 := by
    rw [hUposTr, hUnegTr]
    dsimp only [uPosFun, uNegFun, Ppos, Pneg]
    simp only [mul_zero, Real.exp_zero, intervalIntegral.integral_same, add_zero, one_mul]
    have hcPos : cPos * (1 - k * Real.exp (-(2 * μ * L))) =
        k * (Real.exp (-μ * L) * Ipos + Ineg) := div_mul_cancel₀ _ hden_pos.ne'
    have hexp2 : Real.exp (-(2 * μ * L)) = Real.exp (-μ * L) * Real.exp (-μ * L) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp2] at hcPos
    dsimp only [Ipos, cNeg] at hcPos ⊢
    change cPos = k * (Real.exp (-μ * L) * (Real.exp (-μ * L) * cPos +
      Real.exp (-μ * L) * ∫ s in (0 : ℝ)..L, Real.exp (μ * s) * fPos s) +
      ∫ s in (0 : ℝ)..L, Real.exp (-μ * s) * fNeg s)
    linear_combination hcPos
  have hbc2 : (TauCeti.W1p.intervalTraceL hL Uneg).2 = (TauCeti.W1p.intervalTraceL hL Upos).2 := by
    rw [hUposTr, hUnegTr]
    dsimp only [uPosFun, uNegFun, Ppos, Pneg]
    simp only [intervalIntegral.integral_same, add_zero, mul_add]
    have hexp : Real.exp (μ * L) * Real.exp (-μ * L) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (μ * L) * (Real.exp (-μ * L) * cNeg)
        = (Real.exp (μ * L) * Real.exp (-μ * L)) * cNeg := by ring
      _ = cNeg := by rw [hexp, one_mul]
      _ = Real.exp (-μ * L) * cPos + Ipos := rfl
  have hmem_dom : w1pToBastinCoronState (Upos, Uneg) ∈ (bastinCoronTransportOp hL k).domain := by
    rw [bastinCoronTransportOp_domain, w1pToBastinCoronState_mem_bastinCoronDomain_iff]
    exact ⟨hbc1, hbc2⟩
  refine ⟨⟨w1pToBastinCoronState (Upos, Uneg), hmem_dom⟩, ?_⟩
  change μ • w1pToBastinCoronState (Upos, Uneg) -
    bastinCoronTransportOp hL k ⟨w1pToBastinCoronState (Upos, Uneg), hmem_dom⟩ = f
  rw [bastinCoronTransportOp_w1pToBastinCoronState hL k hmem_dom]
  have hUposV' : (TauCeti.W1p.value Upos : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] uPosFun := by
    rwa [← restrict_Ioo_eq_Ioc L]
  have hUposG' : (TauCeti.W1p.gradient Upos : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)]
      fun x ↦ -μ * uPosFun x + fPos x := by
    rwa [← restrict_Ioo_eq_Ioc L]
  have hUnegV' : (TauCeti.W1p.value Uneg : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] uNegFun := by
    rwa [← restrict_Ioo_eq_Ioc L]
  have hUnegG' : (TauCeti.W1p.gradient Uneg : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)]
      fun x ↦ μ * uNegFun x + -fNeg x := by
    rwa [← restrict_Ioo_eq_Ioc L]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [Lp.coeFn_sub (μ • (w1pToBastinCoronState (Upos, Uneg)).ofLp.1)
          (-lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Upos)),
        Lp.coeFn_smul μ (w1pToBastinCoronState (Upos, Uneg)).ofLp.1,
        Lp.coeFn_neg (lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Upos)),
        coeFn_w1pToBastinCoronState_fst (Upos, Uneg),
        coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient Upos),
        hUposV', hUposG']
        with y hsub hsmul hneg hv1 hg1 hUv hUg
    have hlhs : ((μ • w1pToBastinCoronState (Upos, Uneg) -
        WithLp.toLp 2 (-lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Upos),
          lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Uneg))).ofLp.1 : ℝ → ℝ) y =
        (μ • (w1pToBastinCoronState (Upos, Uneg)).ofLp.1 -
          (-lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Upos))) y := rfl
    rw [hlhs, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hneg, Pi.neg_apply,
      hv1, hg1, hUv, hUg]
    dsimp only [fPos]; ring
  · apply Lp.ext
    filter_upwards [Lp.coeFn_sub (μ • (w1pToBastinCoronState (Upos, Uneg)).ofLp.2)
          (lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Uneg)),
        Lp.coeFn_smul μ (w1pToBastinCoronState (Upos, Uneg)).ofLp.2,
        coeFn_w1pToBastinCoronState_snd (Upos, Uneg),
        coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient Uneg),
        hUnegV', hUnegG']
        with y hsub hsmul hv2 hg2 hUv hUg
    have hlhs : ((μ • w1pToBastinCoronState (Upos, Uneg) -
        WithLp.toLp 2 (-lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Upos),
          lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Uneg))).ofLp.2 : ℝ → ℝ) y =
        (μ • (w1pToBastinCoronState (Upos, Uneg)).ofLp.2 -
          lpIooEquivIntervalL2 L (TauCeti.W1p.gradient Uneg)) y := rfl
    rw [hlhs, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hv2, hg2, hUv, hUg]
    dsimp only [fNeg]; ring
private lemma aestronglyMeasurable_Ioc_of_continuousOn {L : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 L)) :
    AEStronglyMeasurable w (volume.restrict (Set.Ioc 0 L)) :=
  (hw.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
private lemma exists_bound_Ioc_of_continuousOn {L : ℝ} {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 L)) :
    ∃ C : ℝ, ∀ᵐ y ∂(volume.restrict (Set.Ioc 0 L)), |w y| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  exact ⟨C, by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    simpa [Real.norm_eq_abs] using hC y (Set.Ioc_subset_Icc_self hy)⟩
private noncomputable def mulBoundedL2Equiv {L : ℝ} {s sInv : ℝ → ℝ}
    (hs : ContinuousOn s (Set.Icc 0 L)) (hsInv : ContinuousOn sInv (Set.Icc 0 L))
    (hinv : ∀ y ∈ Set.Ioc 0 L, s y * sInv y = 1) :
    IntervalL2 0 L ≃L[ℝ] IntervalL2 0 L :=
  let M := mulBoundedL2 s
    (aestronglyMeasurable_Ioc_of_continuousOn hs) (exists_bound_Ioc_of_continuousOn hs).choose_spec
  let Mi := mulBoundedL2 sInv
    (aestronglyMeasurable_Ioc_of_continuousOn hsInv)
    (exists_bound_Ioc_of_continuousOn hsInv).choose_spec
  { toLinearMap := M.toLinearMap
    invFun := Mi
    left_inv := fun u ↦ by
      apply Lp.ext
      change (Mi (M u) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] u
      filter_upwards [coeFn_mulBoundedL2 sInv
          (aestronglyMeasurable_Ioc_of_continuousOn hsInv)
          (exists_bound_Ioc_of_continuousOn hsInv).choose_spec (M u),
        coeFn_mulBoundedL2 s
          (aestronglyMeasurable_Ioc_of_continuousOn hs)
          (exists_bound_Ioc_of_continuousOn hs).choose_spec u,
        ae_restrict_mem measurableSet_Ioc] with y hy1 hy2 hy
      rw [hy1, hy2, ← mul_assoc, mul_comm (sInv y) (s y), hinv y hy, one_mul]
    right_inv := fun u ↦ by
      apply Lp.ext
      change (M (Mi u) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)] u
      filter_upwards [coeFn_mulBoundedL2 s
          (aestronglyMeasurable_Ioc_of_continuousOn hs)
          (exists_bound_Ioc_of_continuousOn hs).choose_spec (Mi u),
        coeFn_mulBoundedL2 sInv
          (aestronglyMeasurable_Ioc_of_continuousOn hsInv)
          (exists_bound_Ioc_of_continuousOn hsInv).choose_spec u,
        ae_restrict_mem measurableSet_Ioc] with y hy1 hy2 hy
      rw [hy1, hy2, ← mul_assoc, hinv y hy, one_mul]
    continuous_toFun := M.continuous
    continuous_invFun := Mi.continuous }
private lemma coeFn_mulBoundedL2Equiv {L : ℝ} {s sInv : ℝ → ℝ}
    (hs : ContinuousOn s (Set.Icc 0 L)) (hsInv : ContinuousOn sInv (Set.Icc 0 L))
    (hinv : ∀ y ∈ Set.Ioc 0 L, s y * sInv y = 1) (u : IntervalL2 0 L) :
    (mulBoundedL2Equiv hs hsInv hinv u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 L)]
      fun y ↦ s y * u y :=
  coeFn_mulBoundedL2 s (aestronglyMeasurable_Ioc_of_continuousOn hs)
    (exists_bound_Ioc_of_continuousOn hs).choose_spec u
private noncomputable def weightedEquivOfExp (L k : ℝ) :
    BastinCoronState L ≃L[ℝ] BastinCoronState L := by
  let α : ℝ := Real.log (k ^ 2 + 1) / (2 * L)
  let sPos : ℝ → ℝ := fun y ↦ Real.exp ((α / 2) * y)
  let sNeg : ℝ → ℝ := fun y ↦ Real.sqrt (k ^ 2 + 1) * Real.exp (-(α / 2) * y)
  let sPosInv : ℝ → ℝ := fun y ↦ Real.exp (-(α / 2) * y)
  let sNegInv : ℝ → ℝ := fun y ↦ (Real.sqrt (k ^ 2 + 1))⁻¹ * Real.exp ((α / 2) * y)
  have hsqrt_ne : Real.sqrt (k ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  let M₁ := mulBoundedL2Equiv (L := L) (s := sPos) (sInv := sPosInv)
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    (fun y _ ↦ by dsimp only [sPos, sPosInv]; rw [← Real.exp_add]; simp)
  let M₂ := mulBoundedL2Equiv (L := L) (s := sNeg) (sInv := sNegInv)
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    (fun y _ ↦ by
      dsimp only [sNeg, sNegInv]
      calc (Real.sqrt (k ^ 2 + 1) * Real.exp (-(α / 2) * y)) *
            ((Real.sqrt (k ^ 2 + 1))⁻¹ * Real.exp (α / 2 * y))
          = (Real.sqrt (k ^ 2 + 1) * (Real.sqrt (k ^ 2 + 1))⁻¹) *
              (Real.exp (-(α / 2) * y) * Real.exp (α / 2 * y)) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hsqrt_ne, ← Real.exp_add]; simp)
  let e : BastinCoronState L ≃L[ℝ]
      (IntervalL2 0 L × IntervalL2 0 L) :=
    WithLp.prodContinuousLinearEquiv 2 ℝ
      (IntervalL2 0 L) (IntervalL2 0 L)
  let F : BastinCoronState L →L[ℝ] BastinCoronState L :=
    e.symm.toContinuousLinearMap.comp
      ((M₁.toContinuousLinearMap.prodMap M₂.toContinuousLinearMap).comp e.toContinuousLinearMap)
  let G : BastinCoronState L →L[ℝ] BastinCoronState L :=
    e.symm.toContinuousLinearMap.comp
      ((M₁.symm.toContinuousLinearMap.prodMap M₂.symm.toContinuousLinearMap).comp
        e.toContinuousLinearMap)
  exact
    { toLinearMap := F.toLinearMap
      invFun := G
      left_inv := fun x ↦ by
        apply WithLp.ofLp_injective 2
        apply Prod.ext <;> simp [F, G, e]
      right_inv := fun x ↦ by
        apply WithLp.ofLp_injective 2
        apply Prod.ext <;> simp [F, G, e]
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
private lemma similar_generator_eq_of_conj {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (W : H ≃L[ℝ] H) (A₀ B₀ : H →ₗ.[ℝ] H)
    (hB₀_dom : ∀ z : H, z ∈ B₀.domain ↔ W.symm z ∈ A₀.domain)
    (hB₀_eq : ∀ (y : H) (hy : W.symm y ∈ A₀.domain),
      (B₀ ⟨y, (hB₀_dom y).mpr hy⟩ : H) = W (A₀ ⟨W.symm y, hy⟩))
    (T₀ : TauCeti.Semigroups.StronglyContinuousSemigroup H) (hT₀ : T₀.generator = B₀) :
    (T₀.similar W.symm).generator = A₀ := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · ext z
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain,
      TauCeti.Semigroups.StronglyContinuousSemigroup.mem_similar_domain_iff,
      ContinuousLinearEquiv.symm_symm, ← T₀.generator_domain, hT₀, hB₀_dom, W.symm_apply_apply]
  · have hx_dom : x ∈ (T₀.similar W.symm).domain := by
      rwa [← TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain]
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.similar_generator_apply T₀ W.symm hx_dom]
    have hWx : W x ∈ T₀.domain := by
      have hmem := (TauCeti.Semigroups.StronglyContinuousSemigroup.mem_similar_domain_iff
        T₀ W.symm x).mp hx_dom
      rwa [ContinuousLinearEquiv.symm_symm] at hmem
    have hWx_B₀ : W x ∈ B₀.domain := by rwa [← hT₀, T₀.generator_domain]
    have hgen_eq : ∀ (z : H) (hz1 : z ∈ T₀.generator.domain) (hz2 : z ∈ B₀.domain),
        (T₀.generator ⟨z, hz1⟩ : H) = B₀ ⟨z, hz2⟩ := by
      generalize T₀.generator = G at hT₀
      subst hT₀
      intro z hz1 hz2
      rfl
    have hsymm_x : W.symm.symm x = W x := by simp
    have h1 : (T₀.generator ⟨W.symm.symm x, by rwa [T₀.generator_domain]⟩ : H) =
        (T₀.generator ⟨W x, by rwa [T₀.generator_domain]⟩ : H) :=
      congrArg (fun p : T₀.generator.domain ↦ (T₀.generator p : H))
        (Subtype.ext hsymm_x)
    have hmemA : W.symm (W x) ∈ A₀.domain := by rw [W.symm_apply_apply]; exact hx₂
    rw [h1, hgen_eq (W x) (by rwa [T₀.generator_domain]) hWx_B₀, hB₀_eq (W x) hmemA]
    have h2 : (A₀ ⟨W.symm (W x), hmemA⟩ : H) = (A₀ ⟨x, hx₂⟩ : H) :=
      congrArg (fun p : A₀.domain ↦ (A₀ p : H)) (Subtype.ext (W.symm_apply_apply x))
    rw [h2, W.symm_apply_apply]

private lemma exists_transport_semigroup {L : ℝ} (hL : 0 < L) (k : ℝ) :
    ∃ S₀ : TauCeti.Semigroups.StronglyContinuousSemigroup (BastinCoronState L),
      S₀.generator = bastinCoronTransportOp hL k := by
  let α : ℝ := Real.log (k ^ 2 + 1) / (2 * L)
  let W := weightedEquivOfExp L k
  let A₀ := bastinCoronTransportOp hL k
  let B₀ : BastinCoronState L →ₗ.[ℝ] BastinCoronState L :=
    { domain := A₀.domain.comap (W.symm : BastinCoronState L →ₗ[ℝ] BastinCoronState L)
      toFun :=
        { toFun := fun y ↦ W (A₀ ⟨W.symm y, y.2⟩)
          map_add' := fun y₁ y₂ ↦ by
            have hmk : (⟨W.symm ↑(y₁ + y₂), (y₁ + y₂).2⟩ : A₀.domain) =
                ⟨W.symm y₁, y₁.2⟩ + ⟨W.symm y₂, y₂.2⟩ := Subtype.ext (W.symm.map_add _ _)
            exact (congrArg (fun z ↦ W (A₀ z)) hmk).trans (by rw [A₀.map_add, W.map_add])
          map_smul' := fun c y ↦ by
            have hmk : (⟨W.symm ↑(c • y), (c • y).2⟩ : A₀.domain) =
                c • ⟨W.symm y, y.2⟩ := Subtype.ext (W.symm.map_smul _ _)
            exact (congrArg (fun z ↦ W (A₀ z)) hmk).trans (by rw [A₀.map_smul, W.map_smul]; rfl) } }
  let Bshift := LinearPMap.subScalar B₀ (α / 2)
  have hdenseB : Dense (Bshift.domain : Set (BastinCoronState L)) := by
    rw [LinearPMap.subScalar_domain]
    have himg : (B₀.domain : Set (BastinCoronState L)) =
        (W : BastinCoronState L → BastinCoronState L) '' (A₀.domain : Set (BastinCoronState L)) :=
          by
      ext y
      simp only [SetLike.mem_coe, B₀, Submodule.mem_comap, Set.mem_image]
      exact ⟨fun hy ↦ ⟨W.symm y, hy, W.apply_symm_apply y⟩, fun ⟨x, hx, hxy⟩ ↦ by
        change W.symm y ∈ A₀.domain; rw [← hxy, W.symm_apply_apply]; exact hx⟩
    rw [himg]
    refine (W.surjective.denseRange.dense_image W.continuous) ?_
    rw [bastinCoronTransportOp_domain]; exact dense_bastinCoronDomain hL k
  have hdisB : TauCeti.Semigroups.IsDissipative Bshift := by
    rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
    intro y
    rw [LinearPMap.subScalar_apply]
    have hyB : (y : BastinCoronState L) ∈ B₀.domain := LinearPMap.subScalar_domain B₀ (α / 2) ▸ y.2
    let x : A₀.domain := ⟨W.symm y, hyB⟩
    have hxdom : (x : BastinCoronState L) ∈ bastinCoronDomain hL k := by
      rw [← bastinCoronTransportOp_domain]; exact x.2
    let uPos := domainFstW1p hL hxdom
    let uNeg := domainSndW1p hL hxdom
    have hspec := domainW1p_spec hL hxdom
    have hW1 (z : BastinCoronState L) :
        (W z).ofLp.1 =ᵐ[volume.restrict (Set.Ioc 0 L)]
          fun θ ↦ Real.exp ((α / 2) * θ) * z.ofLp.1 θ := by
      have hs : ContinuousOn (fun y ↦ Real.exp ((α / 2) * y)) (Set.Icc 0 L) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have hsInv : ContinuousOn (fun y ↦ Real.exp (-(α / 2) * y)) (Set.Icc 0 L) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      have hinv : ∀ y ∈ Set.Ioc 0 L,
          Real.exp ((α / 2) * y) * Real.exp (-(α / 2) * y) = 1 := fun y _ ↦ by
        rw [← Real.exp_add]; simp
      exact coeFn_mulBoundedL2Equiv hs hsInv hinv z.ofLp.1
    have hW2 (z : BastinCoronState L) :
        (W z).ofLp.2 =ᵐ[volume.restrict (Set.Ioc 0 L)]
          fun θ ↦ Real.sqrt (k ^ 2 + 1) * Real.exp (-(α / 2) * θ) * z.ofLp.2 θ := by
      have hs : ContinuousOn
          (fun y ↦ Real.sqrt (k ^ 2 + 1) * Real.exp (-(α / 2) * y)) (Set.Icc 0 L) :=
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      have hsInv : ContinuousOn
          (fun y ↦ (Real.sqrt (k ^ 2 + 1))⁻¹ * Real.exp ((α / 2) * y)) (Set.Icc 0 L) :=
        (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      have hsqrt_ne : Real.sqrt (k ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hinv : ∀ y ∈ Set.Ioc 0 L,
          (Real.sqrt (k ^ 2 + 1) * Real.exp (-(α / 2) * y)) *
            ((Real.sqrt (k ^ 2 + 1))⁻¹ * Real.exp ((α / 2) * y)) = 1 := fun y _ ↦ by
        calc (Real.sqrt (k ^ 2 + 1) * Real.exp (-(α / 2) * y)) *
              ((Real.sqrt (k ^ 2 + 1))⁻¹ * Real.exp ((α / 2) * y))
            = (Real.sqrt (k ^ 2 + 1) * (Real.sqrt (k ^ 2 + 1))⁻¹) *
                (Real.exp (-(α / 2) * y) * Real.exp ((α / 2) * y)) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ hsqrt_ne, ← Real.exp_add]; simp
      exact coeFn_mulBoundedL2Equiv hs hsInv hinv z.ofLp.2
    have hAx := bastinCoronTransportOp_apply hL k x hspec.1
    have hsub : B₀ ⟨y, hyB⟩ - (α / 2) • (y : BastinCoronState L) =
        W (A₀ x - (α / 2) • (x : BastinCoronState L)) := by
      change W (A₀ x) - (α / 2) • (y : BastinCoronState L) = _
      rw [W.map_sub, W.map_smul, show W (x : BastinCoronState L) = y from W.apply_symm_apply _]
    have hsub_eq : (B₀ ⟨(y : BastinCoronState L), (LinearPMap.subScalar_domain B₀ (α / 2) ▸ y.2)⟩ -
        (α / 2) • (y : BastinCoronState L)) =
        W (A₀ x - (α / 2) • (x : BastinCoronState L)) := by
      convert hsub
    rw [hsub_eq, bastinCoronState_inner, L2.inner_def, L2.inner_def]
    let wPos : ℝ → ℝ := fun θ ↦ Real.exp (α * θ)
    let wNeg : ℝ → ℝ := fun θ ↦ (k ^ 2 + 1) * Real.exp (-α * θ)
    have hwPos_c : ContDiff ℝ 1 wPos :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have hwNeg_c : ContDiff ℝ 1 wNeg :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    have hxy1 : (x : BastinCoronState L).ofLp.1 =ᵐ[volume.restrict (Set.Ioc 0 L)]
        TauCeti.W1p.value uPos := hspec.1 ▸ coeFn_w1pToBastinCoronState_fst (uPos, uNeg)
    have hxy2 : (x : BastinCoronState L).ofLp.2 =ᵐ[volume.restrict (Set.Ioc 0 L)]
        TauCeti.W1p.value uNeg := hspec.1 ▸ coeFn_w1pToBastinCoronState_snd (uPos, uNeg)
    have hA1 : (A₀ x).ofLp.1 =ᵐ[volume.restrict (Set.Ioc 0 L)]
        fun θ ↦ -TauCeti.W1p.gradient uPos θ := by
      rw [hAx]
      filter_upwards [Lp.coeFn_neg (lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uPos)),
        coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient uPos)] with θ h1 h2
      rw [h1, Pi.neg_apply, h2]
    have hA2 : (A₀ x).ofLp.2 =ᵐ[volume.restrict (Set.Ioc 0 L)] TauCeti.W1p.gradient uNeg := by
      rw [hAx]; exact coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient uNeg)
    have hI1 : ∫ θ in Set.Ioc (0 : ℝ) L,
        ⟪(W (A₀ x - (α / 2) • (x : BastinCoronState L))).ofLp.1 θ, (W x).ofLp.1 θ⟫_ℝ =
        ∫ θ in (0 : ℝ)..L,
          wPos θ * (-TauCeti.W1p.gradient uPos θ - (α / 2) * TauCeti.W1p.value uPos θ) *
            TauCeti.W1p.value uPos θ := by
      rw [intervalIntegral.integral_of_le hL.le]
      refine integral_congr_ae ?_
      filter_upwards [hW1 (A₀ x - (α / 2) • (x : BastinCoronState L)), hW1 (x : BastinCoronState L),
        Lp.coeFn_sub (A₀ x).ofLp.1 ((α / 2) • (x : BastinCoronState L).ofLp.1),
        Lp.coeFn_smul (α / 2) (x : BastinCoronState L).ofLp.1, hA1, hxy1]
        with θ hw1 hwx1 hsub1 hsmul1 ha1 hx1
      have hdiff1 : (A₀ x - (α / 2) • (x : BastinCoronState L)).ofLp.1 θ =
          -TauCeti.W1p.gradient uPos θ - (α / 2) * TauCeti.W1p.value uPos θ := by
        change ((A₀ x).ofLp.1 - (α / 2) • (x : BastinCoronState L).ofLp.1) θ = _
        rw [hsub1, Pi.sub_apply, hsmul1, Pi.smul_apply, smul_eq_mul, ha1, hx1]
      have hexp : Real.exp ((α / 2) * θ) * Real.exp ((α / 2) * θ) = wPos θ := by
        dsimp only [wPos]; rw [← Real.exp_add]; congr 1; ring
      rw [RCLike.inner_apply, conj_trivial, hw1, hwx1, hdiff1, hx1]
      calc Real.exp ((α / 2) * θ) * TauCeti.W1p.value uPos θ *
            (Real.exp ((α / 2) * θ) * (-TauCeti.W1p.gradient uPos θ -
              α / 2 * TauCeti.W1p.value uPos θ))
          = (Real.exp ((α / 2) * θ) * Real.exp ((α / 2) * θ)) *
              (-TauCeti.W1p.gradient uPos θ - α / 2 * TauCeti.W1p.value uPos θ) *
              TauCeti.W1p.value uPos θ := by ring
        _ = wPos θ * (-TauCeti.W1p.gradient uPos θ - α / 2 * TauCeti.W1p.value uPos θ) *
              TauCeti.W1p.value uPos θ := by rw [hexp]
    have hI2 : ∫ θ in Set.Ioc (0 : ℝ) L,
        ⟪(W (A₀ x - (α / 2) • (x : BastinCoronState L))).ofLp.2 θ, (W x).ofLp.2 θ⟫_ℝ =
        ∫ θ in (0 : ℝ)..L,
          wNeg θ * (TauCeti.W1p.gradient uNeg θ - (α / 2) * TauCeti.W1p.value uNeg θ) *
            TauCeti.W1p.value uNeg θ := by
      rw [intervalIntegral.integral_of_le hL.le]
      refine integral_congr_ae ?_
      filter_upwards [hW2 (A₀ x - (α / 2) • (x : BastinCoronState L)), hW2 (x : BastinCoronState L),
        Lp.coeFn_sub (A₀ x).ofLp.2 ((α / 2) • (x : BastinCoronState L).ofLp.2),
        Lp.coeFn_smul (α / 2) (x : BastinCoronState L).ofLp.2, hA2, hxy2]
        with θ hw2 hwx2 hsub2 hsmul2 ha2 hx2
      have hdiff2 : (A₀ x - (α / 2) • (x : BastinCoronState L)).ofLp.2 θ =
          TauCeti.W1p.gradient uNeg θ - (α / 2) * TauCeti.W1p.value uNeg θ := by
        change ((A₀ x).ofLp.2 - (α / 2) • (x : BastinCoronState L).ofLp.2) θ = _
        rw [hsub2, Pi.sub_apply, hsmul2, Pi.smul_apply, smul_eq_mul, ha2, hx2]
      have hexp : Real.exp (-(α / 2) * θ) * Real.exp (-(α / 2) * θ) = Real.exp (-α * θ) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsq : Real.sqrt (k ^ 2 + 1) * Real.sqrt (k ^ 2 + 1) = k ^ 2 + 1 :=
        Real.mul_self_sqrt (by positivity)
      rw [RCLike.inner_apply, conj_trivial, hw2, hwx2, hdiff2, hx2]
      calc Real.sqrt (k ^ 2 + 1) * Real.exp (-(α / 2) * θ) * TauCeti.W1p.value uNeg θ *
            (Real.sqrt (k ^ 2 + 1) * Real.exp (-(α / 2) * θ) *
              (TauCeti.W1p.gradient uNeg θ - α / 2 * TauCeti.W1p.value uNeg θ))
          = (Real.sqrt (k ^ 2 + 1) * Real.sqrt (k ^ 2 + 1)) *
              (Real.exp (-(α / 2) * θ) * Real.exp (-(α / 2) * θ)) *
              (TauCeti.W1p.gradient uNeg θ - α / 2 * TauCeti.W1p.value uNeg θ) *
              TauCeti.W1p.value uNeg θ := by ring
        _ = wNeg θ * (TauCeti.W1p.gradient uNeg θ - α / 2 * TauCeti.W1p.value uNeg θ) *
              TauCeti.W1p.value uNeg θ := by rw [hsq, hexp]
    let vPos := lpIooEquivIntervalL2 L (TauCeti.W1p.value uPos)
    let gPos := lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uPos)
    let vNeg := lpIooEquivIntervalL2 L (TauCeti.W1p.value uNeg)
    let gNeg := lpIooEquivIntervalL2 L (TauCeti.W1p.gradient uNeg)
    have hi_g1 : Integrable
        (fun θ ↦ wPos θ * (-TauCeti.W1p.gradient uPos θ) * TauCeti.W1p.value uPos θ)
        (volume.restrict (Set.Ioc 0 L)) := by
      refine (integrableOn_Ioc_mul_mul hwPos_c.continuous.continuousOn gPos vPos).neg.congr ?_
      filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient uPos),
        coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uPos)] with θ h1 h2
      rw [Pi.neg_apply, h1, h2]; ring
    have hi_g2 : Integrable
        (fun θ ↦ wNeg θ * TauCeti.W1p.gradient uNeg θ * TauCeti.W1p.value uNeg θ)
        (volume.restrict (Set.Ioc 0 L)) := by
      refine (integrableOn_Ioc_mul_mul hwNeg_c.continuous.continuousOn gNeg vNeg).congr ?_
      filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.gradient uNeg),
        coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uNeg)] with θ h1 h2; rw [h1, h2]
    have hi_v1 : Integrable (fun θ ↦ α * wPos θ * (TauCeti.W1p.value uPos θ) ^ 2)
        (volume.restrict (Set.Ioc 0 L)) := by
      refine ((integrableOn_Ioc_mul_sq hwPos_c.continuous.continuousOn
        vPos).const_mul α).congr ?_
      filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uPos)] with θ h1
      rw [h1]; ring
    have hi_v2 : Integrable (fun θ ↦ α * wNeg θ * (TauCeti.W1p.value uNeg θ) ^ 2)
        (volume.restrict (Set.Ioc 0 L)) := by
      refine ((integrableOn_Ioc_mul_sq hwNeg_c.continuous.continuousOn
        vNeg).const_mul α).congr ?_
      filter_upwards [coeFn_lpIooEquivIntervalL2_Ioc (TauCeti.W1p.value uNeg)] with θ h1
      rw [h1]; ring
    have hI1_int : Integrable
        (fun θ ↦ wPos θ * (-TauCeti.W1p.gradient uPos θ - (α / 2) * TauCeti.W1p.value uPos θ) *
          TauCeti.W1p.value uPos θ)
        (volume.restrict (Set.Ioc 0 L)) :=
      (hi_g1.sub (hi_v1.const_mul (1 / 2))).congr (.of_forall fun θ ↦ by
        dsimp only [Pi.sub_apply, Pi.smul_apply]; ring)
    have hI2_int : Integrable
        (fun θ ↦ wNeg θ * (TauCeti.W1p.gradient uNeg θ - (α / 2) * TauCeti.W1p.value uNeg θ) *
          TauCeti.W1p.value uNeg θ)
        (volume.restrict (Set.Ioc 0 L)) :=
      (hi_g2.sub (hi_v2.const_mul (1 / 2))).congr (.of_forall fun θ ↦ by
        dsimp only [Pi.sub_apply, Pi.smul_apply]; ring)
    have hcomb : (∫ θ in (0 : ℝ)..L,
          wPos θ * (-TauCeti.W1p.gradient uPos θ - (α / 2) * TauCeti.W1p.value uPos θ) *
            TauCeti.W1p.value uPos θ) +
        (∫ θ in (0 : ℝ)..L,
          wNeg θ * (TauCeti.W1p.gradient uNeg θ - (α / 2) * TauCeti.W1p.value uNeg θ) *
            TauCeti.W1p.value uNeg θ) =
        (∫ θ in (0 : ℝ)..L,
          wPos θ * (-TauCeti.W1p.gradient uPos θ) * TauCeti.W1p.value uPos θ +
          wNeg θ * TauCeti.W1p.gradient uNeg θ * TauCeti.W1p.value uNeg θ) -
        (1 / 2) * ∫ θ in (0 : ℝ)..L,
          (α * wPos θ * (TauCeti.W1p.value uPos θ) ^ 2 +
            α * wNeg θ * (TauCeti.W1p.value uNeg θ) ^ 2) := by
      rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
        intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le,
        ← integral_add hI1_int hI2_int, ← integral_const_mul]
      have hlin_pt :
          (fun θ ↦ wPos θ * (-TauCeti.W1p.gradient uPos θ - (α / 2) * TauCeti.W1p.value uPos θ) *
              TauCeti.W1p.value uPos θ +
            wNeg θ * (TauCeti.W1p.gradient uNeg θ - (α / 2) * TauCeti.W1p.value uNeg θ) *
              TauCeti.W1p.value uNeg θ) =
          (fun θ ↦ (wPos θ * (-TauCeti.W1p.gradient uPos θ) * TauCeti.W1p.value uPos θ +
              wNeg θ * TauCeti.W1p.gradient uNeg θ * TauCeti.W1p.value uNeg θ) -
            (1 / 2) * (α * wPos θ * (TauCeti.W1p.value uPos θ) ^ 2 +
              α * wNeg θ * (TauCeti.W1p.value uNeg θ) ^ 2)) := by
        ext θ; ring
      rw [hlin_pt]
      exact integral_sub (hi_g1.add hi_g2) ((hi_v1.add hi_v2).const_mul (1 / 2))
    have hdwPos : deriv wPos = fun θ ↦ α * wPos θ := by
      ext θ; dsimp only [wPos]
      exact (((hasDerivAt_id θ).const_mul α).exp.congr_deriv (by dsimp; ring)).deriv
    have hdwNeg : deriv wNeg = fun θ ↦ -α * wNeg θ := by
      ext θ; dsimp only [wNeg]
      exact ((((hasDerivAt_id θ).const_mul (-α)).exp.const_mul (k ^ 2 + 1)).congr_deriv
        (by dsimp; ring)).deriv
    have hLw : wNeg L - wPos L = 0 := by
      dsimp only [wPos, wNeg]
      have hexpL : Real.exp (α * L) = Real.sqrt (k ^ 2 + 1) := by
        rw [show α * L = Real.log (k ^ 2 + 1) / 2 from by dsimp [α]; field_simp [hL.ne'],
          Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
        congr 1; ring
      have hexpNL : Real.exp (-α * L) = (Real.sqrt (k ^ 2 + 1))⁻¹ := by
        rw [neg_mul, Real.exp_neg, hexpL]
      have hsq : Real.sqrt (k ^ 2 + 1) * Real.sqrt (k ^ 2 + 1) = k ^ 2 + 1 :=
        Real.mul_self_sqrt (by positivity)
      rw [hexpL, hexpNL]
      calc (k ^ 2 + 1) * (Real.sqrt (k ^ 2 + 1))⁻¹ - Real.sqrt (k ^ 2 + 1)
          = Real.sqrt (k ^ 2 + 1) *
              (Real.sqrt (k ^ 2 + 1) * (Real.sqrt (k ^ 2 + 1))⁻¹) -
              Real.sqrt (k ^ 2 + 1) := by rw [← mul_assoc, hsq]
        _ = 0 := by
              rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity : 0 < k ^ 2 + 1)).ne']; ring
    have h0w : wPos 0 * k ^ 2 - wNeg 0 = -1 := by
      dsimp only [wPos, wNeg]; simp
    have hyW : (y : BastinCoronState L) = W x := (W.apply_symm_apply (y : BastinCoronState L)).symm
    rw [hyW, hI1, hI2, hcomb, weightedInner_bastinCoronTransportOp hL hwPos_c hwNeg_c
      ⟨hspec.2.1, hspec.2.2⟩, hdwPos, hdwNeg]
    simp only [neg_mul, sub_neg_eq_add, mul_assoc, hLw, h0w, zero_mul, zero_add]
    have hsqnn : 0 ≤ (TauCeti.W1p.intervalTraceL hL uNeg).1 ^ 2 := sq_nonneg _
    linarith
  have hsurjB : Function.Surjective
      fun y : Bshift.domain ↦ (1 : ℝ) • (y : BastinCoronState L) - Bshift y := by
    intro z
    have hα_nn : 0 ≤ α / 2 :=
      div_nonneg (div_nonneg (Real.log_nonneg (by linarith [sq_nonneg k])) (by linarith))
        (by norm_num)
    have hμ : Real.log (k ^ 2 + 1) / (4 * L) < 1 + α / 2 := by
      have : α / 2 = Real.log (k ^ 2 + 1) / (4 * L) := by dsimp [α]; ring
      linarith
    obtain ⟨x, hx⟩ := surjective_smul_sub_bastinCoronTransportOp hL k (1 + α / 2) hμ (W.symm z)
    have hy_dom : W (x : BastinCoronState L) ∈ Bshift.domain := by
      rw [LinearPMap.subScalar_domain]
      change W.symm (W (x : BastinCoronState L)) ∈ A₀.domain
      rw [W.symm_apply_apply]; exact x.2
    refine ⟨⟨W (x : BastinCoronState L), hy_dom⟩, ?_⟩
    change (1 : ℝ) • W (x : BastinCoronState L) - Bshift ⟨W (x : BastinCoronState L), hy_dom⟩ = z
    rw [LinearPMap.subScalar_apply]
    have hB0 : B₀ ⟨W (x : BastinCoronState L), LinearPMap.subScalar_domain B₀ (α / 2) ▸ hy_dom⟩ =
        W (A₀ x) := by
      change W (A₀ ⟨W.symm (W (x : BastinCoronState L)), _⟩) = W (A₀ x)
      congr 1; apply congrArg A₀; ext; exact W.symm_apply_apply _
    rw [hB0, one_smul]
    have hlin : W (x : BastinCoronState L) - (W (A₀ x) - (α / 2) • W (x : BastinCoronState L)) =
        W ((1 + α / 2) • (x : BastinCoronState L) - A₀ x) := by
      rw [W.map_sub, W.map_smul, add_smul, one_smul]; abel
    rw [hlin]
    dsimp only [A₀] at hx ⊢
    rw [hx, W.apply_symm_apply]
  obtain ⟨T, hT⟩ := (hdisB.isMDissipative one_pos hsurjB).exists_contractionSemigroup_generator_eq
    hdenseB
  let T₀ := T.toStronglyContinuousSemigroup.expShift (-(α / 2))
  have hT₀ : T₀.generator = B₀ := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_expShift, hT,
      LinearPMap.subScalar_subScalar, add_neg_cancel, LinearPMap.subScalar_zero]
  have hB₀_dom : ∀ z : BastinCoronState L, z ∈ B₀.domain ↔ W.symm z ∈ A₀.domain := fun _ ↦ Iff.rfl
  have hB₀_eq : ∀ (y : BastinCoronState L) (hy : W.symm y ∈ A₀.domain),
      (B₀ ⟨y, (hB₀_dom y).mpr hy⟩ : BastinCoronState L) =
        W (A₀ ⟨W.symm y, hy⟩) := fun _ _ ↦ rfl
  exact ⟨T₀.similar W.symm, similar_generator_eq_of_conj W A₀ B₀ hB₀_dom hB₀_eq T₀ hT₀⟩
private noncomputable def bastinCoronSemigroupExists {L : ℝ} (hL : 0 < L) (M k : ℝ) :
    { S : TauCeti.Semigroups.StronglyContinuousSemigroup (BastinCoronState L) //
      S.generator = bastinCoronOp hL M k } := by
  classical
  have hex : ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup (BastinCoronState L),
      S.generator = bastinCoronOp hL M k := by
    obtain ⟨S₀, hS₀⟩ := exists_transport_semigroup hL k
    obtain ⟨_, _, hb⟩ := S₀.existsGrowthBound
    obtain ⟨S, hS, _⟩ := S₀.exists_generator_eq_vadd hb (bastinCoronSourceOp L M)
    exact ⟨S, by rw [hS, hS₀, bastinCoronOp]⟩
  exact ⟨hex.choose, hex.choose_spec⟩
/-- Closed-loop strongly continuous $C_0$-semigroup generated by `bastinCoronOp hL M k`. -/
def bastinCoronSemigroup {L : ℝ} (hL : 0 < L) (M k : ℝ) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (BastinCoronState L) :=
  (bastinCoronSemigroupExists hL M k).1
/-- The infinitesimal generator of `bastinCoronSemigroup hL M k` is `bastinCoronOp hL M k`. -/
@[simp]
theorem bastinCoronSemigroup_generator {L : ℝ} (hL : 0 < L) (M k : ℝ) :
    (bastinCoronSemigroup hL M k).generator = bastinCoronOp hL M k :=
  (bastinCoronSemigroupExists hL M k).2
/-- The generator domain of `bastinCoronSemigroup hL M k` is `bastinCoronDomain hL k`. -/
theorem bastinCoronSemigroup_domain {L : ℝ} (hL : 0 < L) (M k : ℝ) :
    (bastinCoronSemigroup hL M k).domain = bastinCoronDomain hL k := by
  rw [← (bastinCoronSemigroup hL M k).generator_domain, bastinCoronSemigroup_generator,
    bastinCoronOp_domain]
/-! ### 5. Classical pointwise PDE solutions and semigroup trajectories -/
/-- Classical pointwise solution predicate for the Bastin--Coron system on `[0, ∞) × [0, L]`:
both components are `C¹` on `[0, ∞) × [0, L]`, satisfy the pointwise PDEs with `derivWithin`
on `[0, L]` in space and `[0, ∞)` in time, and satisfy the boundary feedback equations. -/
@[expose] def IsClassicalBastinCoronSol (L M k : ℝ) (δPos δNeg : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 (Function.uncurry δPos) (Set.Ici 0 ×ˢ Set.Icc 0 L) ∧
    ContDiffOn ℝ 1 (Function.uncurry δNeg) (Set.Ici 0 ×ˢ Set.Icc 0 L) ∧
    (∀ t ∈ Set.Ici 0, ∀ x ∈ Set.Icc 0 L,
      HasDerivWithinAt (fun s ↦ δPos s x)
        (-derivWithin (fun y ↦ δPos t y) (Set.Icc 0 L) x - M * δNeg t x) (Set.Ici 0) t ∧
      HasDerivWithinAt (fun s ↦ δNeg s x)
        (derivWithin (fun y ↦ δNeg t y) (Set.Icc 0 L) x - M * δPos t x) (Set.Ici 0) t) ∧
    (∀ t ∈ Set.Ici 0, δPos t 0 = k * δNeg t 0 ∧ δNeg t L = δPos t L)
/-- Pointwise spatial continuity gives square integrability on `(0, L]` at any nonnegative time. -/
theorem IsClassicalBastinCoronSol.memLp_fst {L M k : ℝ} {δPos δNeg : ℝ → ℝ → ℝ}
    (hsol : IsClassicalBastinCoronSol L M k δPos δNeg) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (δPos t) 2 (volume.restrict (Set.Ioc 0 L)) := by
  by_cases hL : 0 ≤ L
  · exact memLp_of_continuousOn_Icc
      (hsol.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨ht, hx⟩)
  · simp [Set.Ioc_eq_empty_of_le (le_of_not_ge hL)]
/-- Pointwise spatial continuity gives square integrability on `(0, L]` at any nonnegative time. -/
theorem IsClassicalBastinCoronSol.memLp_snd {L M k : ℝ} {δPos δNeg : ℝ → ℝ → ℝ}
    (hsol : IsClassicalBastinCoronSol L M k δPos δNeg) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (δNeg t) 2 (volume.restrict (Set.Ioc 0 L)) := by
  by_cases hL : 0 ≤ L
  · exact memLp_of_continuousOn_Icc
      (hsol.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨ht, hx⟩)
  · simp [Set.Ioc_eq_empty_of_le (le_of_not_ge hL)]
/-- State-space trajectory `t ↦ (δPos(max t 0, ·), δNeg(max t 0, ·))` induced by a classical
solution `(δPos, δNeg)`. For `t ≥ 0` it agrees with `toBastinCoronState (δPos t) (δNeg t)`. -/
def classicalBastinCoronTrajectory {L M k : ℝ} {δPos δNeg : ℝ → ℝ → ℝ}
    (hsol : IsClassicalBastinCoronSol L M k δPos δNeg) (t : ℝ) : BastinCoronState L :=
  toBastinCoronState (δPos (max t 0)) (δNeg (max t 0))
    (hsol.memLp_fst (le_max_right t 0)) (hsol.memLp_snd (le_max_right t 0))
/-- For `t ≥ 0`, `classicalBastinCoronTrajectory` evaluates `δPos t` and `δNeg t`. -/
theorem classicalBastinCoronTrajectory_of_nonneg {L M k : ℝ} {δPos δNeg : ℝ → ℝ → ℝ}
    (hsol : IsClassicalBastinCoronSol L M k δPos δNeg) {t : ℝ} (ht : 0 ≤ t)
    (h₁ : MemLp (δPos t) 2 (volume.restrict (Set.Ioc 0 L)))
    (h₂ : MemLp (δNeg t) 2 (volume.restrict (Set.Ioc 0 L))) :
    classicalBastinCoronTrajectory hsol t = toBastinCoronState (δPos t) (δNeg t) h₁ h₂ := by
  rw [classicalBastinCoronTrajectory]
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [max_eq_left ht]
end HyperbolicBalance
end arxiv_2410_00671
end Papers
