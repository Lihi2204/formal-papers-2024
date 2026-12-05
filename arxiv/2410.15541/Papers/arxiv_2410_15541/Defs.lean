module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Tachi, "A Proper Definition of
   Higher Order Rigidity", arXiv:2410.15541, https://arxiv.org/abs/2410.15541. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Congruence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Definitions of Pinned Bar-and-Joint Frameworks, Arclength, and Higher-Order Rigidity

Core definitions for Tomohiro Tachi's *A Proper Definition of Higher Order Rigidity*
(`arXiv:2410.15541`), Sections 2, 3, and 5:

* Pinned bar-and-joint frameworks `(G, x₀, P)` in $\mathbb{R}^d$ (primarily $d = 3$) eliminating
  ambient rigid-body motions, squared edge elongation $D_e(\mathbf{X})$, and actual edge
  elongation $d_e(\mathbf{X})$.
* Smooth pinned paths $\mathbf{X}(t)$, path arclength
  $s(t) = \int_0^t \|\mathbf{X}'(\tau)\| \, d\tau$, finite flexibility/rigidity, proposed $n$-th
  order ($n \in \mathbb{N}$) and real $\alpha$-th order ($\alpha \in \mathbb{R}$) infinitesimal
  flexibility/rigidity via $D_e(\mathbf{X}(t)) = o(s(t)^n)$ as $t \to 0^+$.
* Classic $n$-th order flexes $(\mathbf{X}^{(1)}, \dots, \mathbf{X}^{(n)})$ and their connection
  to `EuclideanGeometry.infinitesimalFlexSubmodule`.

## Main declarations

* `Papers.arxiv_2410_15541.IsPinnedFrame`
* `Papers.arxiv_2410_15541.edgeSqElongation`, `Papers.arxiv_2410_15541.edgeElongation`
* `Papers.arxiv_2410_15541.arcLength`, `Papers.arxiv_2410_15541.IsAdmissiblePinnedPath`
* `Papers.arxiv_2410_15541.IsPinnedFinitelyFlexible`,
  `Papers.arxiv_2410_15541.IsPinnedFinitelyRigid`
* `Papers.arxiv_2410_15541.IsPinnedOrderFlexible`,
  `Papers.arxiv_2410_15541.IsPinnedOrderRigid`
* `Papers.arxiv_2410_15541.IsPinnedRealOrderFlexible`,
  `Papers.arxiv_2410_15541.IsPinnedRealOrderRigid`
* `Papers.arxiv_2410_15541.IsClassicOrderFlex`

## Source correspondence

* Section 2 (`Definition`, `high-order-flexibility.tex` lines 110--153):
  - Definition 1 (`Finite Flexibility of a bar-and-joint framework`):
    `IsPinnedFrame`, `edgeSqElongation`, `edgeElongation`, `IsAdmissiblePinnedPath`,
    `IsPinnedFinitelyFlexible`, `IsPinnedFinitelyRigid`.
  - Definition 2 (`Proposed Definition of n-th order rigidity`):
    `arcLength`, `IsPinnedOrderFlexible`, `IsPinnedOrderRigid`.
* Section 3 (`Flex and Flexibility`, `high-order-flexibility.tex` lines 171--177):
  - Definition 3 (`Classic Definition`): `IsClassicOrderFlex`.
* Section 5 (`Discussion`, `high-order-flexibility.tex` lines 386--393):
  - Non-integer order rigidity: `IsPinnedRealOrderFlexible`, `IsPinnedRealOrderRigid`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

@[expose] public section

open scoped ContDiff EuclideanGeometry InnerProductSpace Topology
open Asymptotics Filter MeasureTheory

namespace Papers.arxiv_2410_15541

section FrameworkAndElongation

variable {V : Type*} {d : ℕ}

/-- A subset of vertices `P : Set V` pins a configuration `x₀ : V → EuclideanSpace ℝ (Fin d)`
against ambient Euclidean rigid-body motions when the affine span of `x₀ '' P` is all of
$\mathbb{R}^d$. -/
def IsPinnedFrame (x₀ : V → EuclideanSpace ℝ (Fin d)) (P : Set V) : Prop :=
  affineSpan ℝ (x₀ '' P) = ⊤

/-- Definitional unfolding of `IsPinnedFrame`. -/
theorem isPinnedFrame_def (x₀ : V → EuclideanSpace ℝ (Fin d)) (P : Set V) :
    IsPinnedFrame x₀ P = (affineSpan ℝ (x₀ '' P) = ⊤) := rfl

/-- Unfolding characterization of `IsPinnedFrame`. -/
@[simp, grind =]
theorem isPinnedFrame_iff {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} :
    IsPinnedFrame x₀ P ↔ affineSpan ℝ (x₀ '' P) = ⊤ := Iff.rfl

/-- Any infinitesimal rigid motion vanishing on the pinned vertices of a pinned frame vanishes
identically on $\mathbb{R}^d$. -/
theorem IsPinnedFrame.eq_zero_of_isInfinitesimalRigidMotion
    {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V} (hP : IsPinnedFrame x₀ P)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : EuclideanGeometry.IsInfinitesimalRigidMotion v)
    (hfix : ∀ u ∈ P, v (x₀ u) = 0) :
    v = 0 := by
  obtain ⟨⟨A, b⟩, hAb, -⟩ :=
    (EuclideanGeometry.isInfinitesimalRigidMotion_iff_existsUnique (v := v)).mp hv
  rcases Set.eq_empty_or_nonempty P with rfl | ⟨u₀, hu₀⟩
  · simp [IsPinnedFrame] at hP
  · have hdir : (affineSpan ℝ (x₀ '' P)).direction = ⊤ := by rw [hP, AffineSubspace.direction_top]
    have hspan : Submodule.span ℝ (Set.range fun u : P ↦ x₀ u.1 - x₀ u₀) = ⊤ := by
      have hsub := EuclideanGeometry.direction_affineSpan_range_eq_span_sub
        (fun u : P ↦ x₀ u.1) ⟨u₀, hu₀⟩
      have hrange : Set.range (fun u : P ↦ x₀ u.1) = x₀ '' P := Set.image_eq_range x₀ P |>.symm
      rw [hrange, hdir] at hsub
      exact hsub.symm
    have hA0 : ∀ y : EuclideanSpace ℝ (Fin d), A.1 y = 0 := by
      intro y
      have hy : y ∈ Submodule.span ℝ (Set.range fun u : P ↦ x₀ u.1 - x₀ u₀) :=
        hspan ▸ Submodule.mem_top
      refine Submodule.span_induction (fun _ ⟨u, hu⟩ ↦ ?_) (map_zero _)
        (fun _ _ _ _ ih₁ ih₂ ↦ by rw [map_add, ih₁, ih₂, add_zero])
        (fun r _ _ ih ↦ by rw [map_smul, ih, smul_zero]) hy
      rw [← hu, map_sub]
      have h1 := hAb (x₀ u.1); rw [hfix u.1 u.2] at h1
      have h2 := hAb (x₀ u₀); rw [hfix u₀ hu₀] at h2
      have hdiff : A.1 (x₀ u.1) - A.1 (x₀ u₀) = 0 := by
        have := congrArg₂ (· - ·) h1.symm h2.symm
        simpa [add_sub_add_right_eq_sub] using this
      exact hdiff
    have hb0 : b = 0 := by
      have h0 := hAb (x₀ u₀)
      rw [hfix u₀ hu₀, hA0] at h0
      simpa using h0.symm
    funext y
    simp [hAb y, hA0 y, hb0]

/-- Squared-length elongation $D_e(\mathbf{X}) = \|\mathbf{x}_u - \mathbf{x}_v\|^2 -
\|\mathbf{x}_{0,u} - \mathbf{x}_{0,v}\|^2$ of bar $(u, v)$ relative to initial configuration
$\mathbf{X}_0$. -/
noncomputable def edgeSqElongation (x₀ : V → EuclideanSpace ℝ (Fin d)) (u v : V)
    (x : V → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x u - x v‖ ^ 2 - ‖x₀ u - x₀ v‖ ^ 2

/-- Definitional unfolding of `edgeSqElongation`. -/
theorem edgeSqElongation_def (x₀ : V → EuclideanSpace ℝ (Fin d)) (u v : V)
    (x : V → EuclideanSpace ℝ (Fin d)) :
    edgeSqElongation x₀ u v x = ‖x u - x v‖ ^ 2 - ‖x₀ u - x₀ v‖ ^ 2 := rfl

/-- Squared-length elongation vanishes at the initial configuration. -/
@[simp]
theorem edgeSqElongation_self (x₀ : V → EuclideanSpace ℝ (Fin d)) (u v : V) :
    edgeSqElongation x₀ u v x₀ = 0 :=
  sub_self _

/-- Symmetry of `edgeSqElongation` in the bar endpoints. -/
theorem edgeSqElongation_comm (x₀ : V → EuclideanSpace ℝ (Fin d)) (u v : V)
    (x : V → EuclideanSpace ℝ (Fin d)) :
    edgeSqElongation x₀ u v x = edgeSqElongation x₀ v u x := by
  simp only [edgeSqElongation, norm_sub_rev]

/-- Actual length elongation $d_e(\mathbf{X}) = \|\mathbf{x}_u - \mathbf{x}_v\| -
\|\mathbf{x}_{0,u} - \mathbf{x}_{0,v}\|$ of bar $(u, v)$ relative to $\mathbf{X}_0$. -/
noncomputable def edgeElongation (x₀ : V → EuclideanSpace ℝ (Fin d)) (u v : V)
    (x : V → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x u - x v‖ - ‖x₀ u - x₀ v‖

/-- Definitional unfolding of `edgeElongation`. -/
theorem edgeElongation_def (x₀ : V → EuclideanSpace ℝ (Fin d)) (u v : V)
    (x : V → EuclideanSpace ℝ (Fin d)) :
    edgeElongation x₀ u v x = ‖x u - x v‖ - ‖x₀ u - x₀ v‖ := rfl

/-- Actual length elongation vanishes at the initial configuration. -/
@[simp]
theorem edgeElongation_self (x₀ : V → EuclideanSpace ℝ (Fin d)) (u v : V) :
    edgeElongation x₀ u v x₀ = 0 :=
  sub_self _

/-- Algebraic factorization $D_e(\mathbf{X}) =
(\|\mathbf{x}_u - \mathbf{x}_v\| + \|\mathbf{x}_{0,u} - \mathbf{x}_{0,v}\|) d_e(\mathbf{X})$. -/
theorem edgeSqElongation_eq_mul_edgeElongation (x₀ : V → EuclideanSpace ℝ (Fin d)) (u v : V)
    (x : V → EuclideanSpace ℝ (Fin d)) :
    edgeSqElongation x₀ u v x =
      (‖x u - x v‖ + ‖x₀ u - x₀ v‖) * edgeElongation x₀ u v x := by
  simp only [edgeSqElongation, edgeElongation]
  ring

/-- Definition 3 (Classic $n$-th Order Flex): a sequence of formal derivatives
$\xi : \mathbb{N} \to (V \to \mathbb{R}^d)$ with $\xi_0 = \mathbf{X}_0$, vanishing on pinned
vertices $u \in P$ for $1 \le k \le n$, and satisfying
$\sum_{a=0}^k \binom{k}{a} \langle \xi_a(u) - \xi_a(v), \xi_{k-a}(u) - \xi_{k-a}(v) \rangle = 0$
for every bar $\{u, v\}$ and $1 \le k \le n$. -/
def IsClassicOrderFlex (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) (n : ℕ) (ξ : ℕ → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ξ 0 = x₀ ∧
    (∀ k ∈ Finset.Icc 1 n, ∀ u ∈ P, ξ k u = 0) ∧
    ∀ k ∈ Finset.Icc 1 n, ∀ ⦃u v : V⦄, G.Adj u v →
      ∑ a ∈ Finset.range (k + 1),
        (Nat.choose k a : ℝ) * ⟪ξ a u - ξ a v, ξ (k - a) u - ξ (k - a) v⟫_ℝ = 0

/-- Definitional unfolding of `IsClassicOrderFlex`. -/
theorem isClassicOrderFlex_def (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) (n : ℕ) (ξ : ℕ → V → EuclideanSpace ℝ (Fin d)) :
    IsClassicOrderFlex G x₀ P n ξ =
      (ξ 0 = x₀ ∧
        (∀ k ∈ Finset.Icc 1 n, ∀ u ∈ P, ξ k u = 0) ∧
        ∀ k ∈ Finset.Icc 1 n, ∀ ⦃u v : V⦄, G.Adj u v →
          ∑ a ∈ Finset.range (k + 1),
            (Nat.choose k a : ℝ) * ⟪ξ a u - ξ a v, ξ (k - a) u - ξ (k - a) v⟫_ℝ = 0) := rfl

/-- Unfolding characterization of `IsClassicOrderFlex`. -/
@[simp, grind =]
theorem isClassicOrderFlex_iff {G : SimpleGraph V} {x₀ : V → EuclideanSpace ℝ (Fin d)}
    {P : Set V} {n : ℕ} {ξ : ℕ → V → EuclideanSpace ℝ (Fin d)} :
    IsClassicOrderFlex G x₀ P n ξ ↔
      ξ 0 = x₀ ∧
        (∀ k ∈ Finset.Icc 1 n, ∀ u ∈ P, ξ k u = 0) ∧
        ∀ k ∈ Finset.Icc 1 n, ∀ ⦃u v : V⦄, G.Adj u v →
          ∑ a ∈ Finset.range (k + 1),
            (Nat.choose k a : ℝ) * ⟪ξ a u - ξ a v, ξ (k - a) u - ξ (k - a) v⟫_ℝ = 0 := Iff.rfl

/-- A classic $1$-st order flex is precisely a velocity field `ξ 1` in
`EuclideanGeometry.infinitesimalFlexSubmodule G x₀` vanishing on the pinned vertices `P`. -/
theorem isClassicOrderFlex_one_iff_mem_infinitesimalFlexSubmodule
    {G : SimpleGraph V} {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V}
    {ξ : ℕ → V → EuclideanSpace ℝ (Fin d)} :
    IsClassicOrderFlex G x₀ P 1 ξ ↔
      ξ 0 = x₀ ∧ (∀ u ∈ P, ξ 1 u = 0) ∧
        ξ 1 ∈ EuclideanGeometry.infinitesimalFlexSubmodule G x₀ := by
  simp only [isClassicOrderFlex_iff, Finset.mem_Icc,
    EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
  refine ⟨fun ⟨h0, hP, hbar⟩ ↦ ⟨h0, fun u hu ↦ hP 1 ⟨le_rfl, le_rfl⟩ u hu, fun u v huv ↦ ?_⟩,
    fun ⟨h0, hP, hflex⟩ ↦ ⟨h0, fun k hk u hu ↦ ?_, fun k hk u v huv ↦ ?_⟩⟩
  · have h1 := hbar 1 ⟨le_rfl, le_rfl⟩ huv
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero, tsub_self,
      h0, real_inner_comm (x₀ u - x₀ v)] at h1
    linarith
  · obtain rfl : k = 1 := by omega
    exact hP u hu
  · obtain rfl : k = 1 := by omega
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero, tsub_self,
      h0, real_inner_comm (x₀ u - x₀ v)]
    linarith [hflex u v huv]

end FrameworkAndElongation

section PathsAndRigidity

variable {V : Type*} [Fintype V] {d : ℕ}

/-- Euclidean $\ell^2$ norm on configuration space $\mathbb{R}^{d|V|}$, matching
$\|\mathbf{X}\| = \sqrt{\sum_u \|\mathbf{x}_u\|^2}$. -/
noncomputable def configNorm (x : V → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.toLp 2 x‖

/-- Definitional unfolding of `configNorm`. -/
theorem configNorm_def (x : V → EuclideanSpace ℝ (Fin d)) :
    configNorm x = ‖WithLp.toLp 2 x‖ := rfl

@[simp]
theorem configNorm_zero : configNorm (0 : V → EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [configNorm]

theorem configNorm_nonneg (x : V → EuclideanSpace ℝ (Fin d)) : 0 ≤ configNorm x :=
  norm_nonneg _

@[simp]
theorem configNorm_eq_zero_iff {x : V → EuclideanSpace ℝ (Fin d)} :
    configNorm x = 0 ↔ x = 0 := by
  simp [configNorm, WithLp.toLp_eq_zero]

/-- Arclength $s(t) = \int_0^t \|\mathbf{X}'(\tau)\| \, d\tau$ along a path
$\mathbf{X} : \mathbb{R} \to (V \to \mathbb{R}^d)$ measured in the Euclidean norm on
$\mathbb{R}^{d|V|}$. -/
noncomputable def arcLength (X : ℝ → V → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, configNorm (deriv X τ)

/-- Definitional unfolding of `arcLength`. -/
theorem arcLength_def (X : ℝ → V → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    arcLength X t = ∫ τ in (0 : ℝ)..t, configNorm (deriv X τ) := rfl

@[simp]
theorem arcLength_zero (X : ℝ → V → EuclideanSpace ℝ (Fin d)) :
    arcLength X 0 = 0 :=
  intervalIntegral.integral_same

/-- Continuity of speed $\tau \mapsto \|\mathbf{X}'(\tau)\|$ for a smooth path. -/
theorem continuous_configNorm_deriv {X : ℝ → V → EuclideanSpace ℝ (Fin d)}
    (hX : ContDiff ℝ ∞ X) :
    Continuous fun τ ↦ configNorm (deriv X τ) := by
  have hderiv : Continuous (deriv X) :=
    (hX.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
  exact Continuous.norm ((PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous.comp hderiv)

/-- `arcLength X` is nondecreasing on $[0, \infty)$ for any smooth path `X`. -/
theorem arcLength_mono {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : ContDiff ℝ ∞ X)
    {s t : ℝ} (hst : s ≤ t) :
    arcLength X s ≤ arcLength X t := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun τ ↦ configNorm (deriv X τ)) volume a b :=
    fun a b ↦ (continuous_configNorm_deriv hX).intervalIntegrable a b
  rw [arcLength, arcLength,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s t)]
  have hnonneg : 0 ≤ ∫ τ in s..t, configNorm (deriv X τ) :=
    intervalIntegral.integral_nonneg hst fun τ _ ↦ configNorm_nonneg _
  linarith

/-- `arcLength X t ≥ 0` for `t ≥ 0` when `X` is smooth. -/
theorem arcLength_nonneg {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : ContDiff ℝ ∞ X)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ arcLength X t := by
  rw [← arcLength_zero X]
  exact arcLength_mono hX ht

/-- Fundamental Theorem of Calculus: `(arcLength X)'(t) = ‖X'(t)‖` for every `t : ℝ`. -/
theorem hasDerivAt_arcLength {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : ContDiff ℝ ∞ X)
    (t : ℝ) :
    HasDerivAt (arcLength X) (configNorm (deriv X t)) t := by
  have hcont := continuous_configNorm_deriv hX
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- `arcLength X` is continuous on $\mathbb{R}$ for any smooth path `X`. -/
theorem continuous_arcLength {X : ℝ → V → EuclideanSpace ℝ (Fin d)} (hX : ContDiff ℝ ∞ X) :
    Continuous (arcLength X) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_arcLength hX t).continuousAt

/-- `arcLength X t → 0` as `t → 0⁺` for any smooth path `X`. -/
theorem tendsto_arcLength_nhdsGT_zero {X : ℝ → V → EuclideanSpace ℝ (Fin d)}
    (hX : ContDiff ℝ ∞ X) :
    Tendsto (arcLength X) (𝓝[>] 0) (𝓝 0) := by
  have h := (continuous_arcLength hX).tendsto 0
  rw [arcLength_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- An admissible pinned path at `(x₀, P)` is a non-trivial $C^\infty$ path
$\mathbf{X} : \mathbb{R} \to (V \to \mathbb{R}^d)$ with $\mathbf{X}(0) = \mathbf{X}_0$ fixing all
pinned vertices $u \in P$. -/
def IsAdmissiblePinnedPath (x₀ : V → EuclideanSpace ℝ (Fin d)) (P : Set V)
    (X : ℝ → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  ContDiff ℝ ∞ X ∧ X 0 = x₀ ∧ (∀ u ∈ P, ∀ t : ℝ, X t u = x₀ u) ∧ ∀ᶠ t in 𝓝[>] 0, X t ≠ x₀

/-- Definitional unfolding of `IsAdmissiblePinnedPath`. -/
theorem isAdmissiblePinnedPath_def (x₀ : V → EuclideanSpace ℝ (Fin d)) (P : Set V)
    (X : ℝ → V → EuclideanSpace ℝ (Fin d)) :
    IsAdmissiblePinnedPath x₀ P X =
      (ContDiff ℝ ∞ X ∧ X 0 = x₀ ∧ (∀ u ∈ P, ∀ t : ℝ, X t u = x₀ u) ∧
        ∀ᶠ t in 𝓝[>] 0, X t ≠ x₀) := rfl

/-- Unfolding characterization of `IsAdmissiblePinnedPath`. -/
@[simp, grind =]
theorem isAdmissiblePinnedPath_iff {x₀ : V → EuclideanSpace ℝ (Fin d)} {P : Set V}
    {X : ℝ → V → EuclideanSpace ℝ (Fin d)} :
    IsAdmissiblePinnedPath x₀ P X ↔
      ContDiff ℝ ∞ X ∧ X 0 = x₀ ∧ (∀ u ∈ P, ∀ t : ℝ, X t u = x₀ u) ∧
        ∀ᶠ t in 𝓝[>] 0, X t ≠ x₀ := Iff.rfl

/-- Definition 1 (Finite Flexibility): `(G, x₀, P)` is finitely flexible if there exists an
admissible pinned $C^\infty$ path $\mathbf{X}(t)$ through $\mathbf{X}(0) = \mathbf{X}_0$
preserving every bar length ($D_e(\mathbf{X}(t)) = 0$) near $t = 0^+$. -/
def IsPinnedFinitelyFlexible (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) : Prop :=
  ∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
    IsAdmissiblePinnedPath x₀ P X ∧
      ∀ᶠ t in 𝓝[>] 0, ∀ ⦃u v : V⦄, G.Adj u v → edgeSqElongation x₀ u v (X t) = 0

/-- Definitional unfolding of `IsPinnedFinitelyFlexible`. -/
theorem isPinnedFinitelyFlexible_def (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) :
    IsPinnedFinitelyFlexible G x₀ P =
      (∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
        IsAdmissiblePinnedPath x₀ P X ∧
          ∀ᶠ t in 𝓝[>] 0, ∀ ⦃u v : V⦄, G.Adj u v → edgeSqElongation x₀ u v (X t) = 0) := rfl

/-- Definition 1 (Finite Rigidity): `(G, x₀, P)` is finitely rigid when it is not finitely
flexible. -/
def IsPinnedFinitelyRigid (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) : Prop :=
  ¬ IsPinnedFinitelyFlexible G x₀ P

/-- Definitional unfolding of `IsPinnedFinitelyRigid`. -/
theorem isPinnedFinitelyRigid_def (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) :
    IsPinnedFinitelyRigid G x₀ P = ¬ IsPinnedFinitelyFlexible G x₀ P := rfl

/-- Definition 2 (Proposed $n$-th Order Infinitesimal Flexibility): `(G, x₀, P)` is $n$-th order
infinitesimally flexible ($n \in \mathbb{N}$) if there exists an admissible pinned $C^\infty$ path
$\mathbf{X}(t)$ through $\mathbf{X}(0) = \mathbf{X}_0$ such that
$D_e(\mathbf{X}(t)) = o(s(t)^n)$ as $t \to 0^+$ for every bar $e = \{u, v\}$ of $G$. -/
def IsPinnedOrderFlexible (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) (n : ℕ) : Prop :=
  ∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
    IsAdmissiblePinnedPath x₀ P X ∧
      ∀ ⦃u v : V⦄, G.Adj u v →
        (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ (arcLength X t) ^ n

/-- Definitional unfolding of `IsPinnedOrderFlexible`. -/
theorem isPinnedOrderFlexible_def (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) (n : ℕ) :
    IsPinnedOrderFlexible G x₀ P n =
      (∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
        IsAdmissiblePinnedPath x₀ P X ∧
          ∀ ⦃u v : V⦄, G.Adj u v →
            (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ (arcLength X t) ^ n) := rfl

/-- Definition 2 (Proposed $n$-th Order Infinitesimal Rigidity): `(G, x₀, P)` is $n$-th order
infinitesimally rigid when it is not $n$-th order infinitesimally flexible. -/
def IsPinnedOrderRigid (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) (n : ℕ) : Prop :=
  ¬ IsPinnedOrderFlexible G x₀ P n

/-- Definitional unfolding of `IsPinnedOrderRigid`. -/
theorem isPinnedOrderRigid_def (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) (n : ℕ) :
    IsPinnedOrderRigid G x₀ P n = ¬ IsPinnedOrderFlexible G x₀ P n := rfl

/-- Section 5 Discussion (Non-Integer Order Infinitesimal Flexibility): `(G, x₀, P)` is
$\alpha$-th order infinitesimally flexible ($\alpha \in \mathbb{R}$) if there exists an admissible
pinned $C^\infty$ path $\mathbf{X}(t)$ with $D_e(\mathbf{X}(t)) = o(s(t)^\alpha)$ as $t \to 0^+$
for every bar $e = \{u, v\}$ of $G$. -/
def IsPinnedRealOrderFlexible (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) (α : ℝ) : Prop :=
  ∃ X : ℝ → V → EuclideanSpace ℝ (Fin d),
    IsAdmissiblePinnedPath x₀ P X ∧
      ∀ ⦃u v : V⦄, G.Adj u v →
        (fun t ↦ edgeSqElongation x₀ u v (X t)) =o[𝓝[>] 0] fun t ↦ (arcLength X t) ^ α

/-- Section 5 Discussion (Non-Integer Order Infinitesimal Rigidity). -/
def IsPinnedRealOrderRigid (G : SimpleGraph V) (x₀ : V → EuclideanSpace ℝ (Fin d))
    (P : Set V) (α : ℝ) : Prop :=
  ¬ IsPinnedRealOrderFlexible G x₀ P α

end PathsAndRigidity

end Papers.arxiv_2410_15541
