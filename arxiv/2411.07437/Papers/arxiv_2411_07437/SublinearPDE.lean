module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David John Needham, John Christopher Meyer,
   "A note on time-asymptotic bounds with a sharp algebraic rate and a transitional exponent for
   the sublinear Fujita problem", arXiv:2411.07437 (v1), https://arxiv.org/abs/2411.07437, DOI:
   https://doi.org/10.1017/prm.2025.10111. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.SemilinearHeat.WeakMild
public import Papers.arxiv_2411_07437.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine

/-!
# Classical $C^{2,1}$ Regularity and $[F(p)]$ Solution Predicates

This module formalizes the classical parabolic $C(\overline{D}_T) \cap C^{2,1}(D_T)$ and global
$C(\overline{D}_\infty) \cap C^{2,1}(D_\infty)$ regularity classes, the nonlinear parabolic operator
$\mathcal{N}(\psi) = \psi_t - \psi_{xx} - [\psi^p]^+$, slab boundedness, classical solution,
subsolution, and supersolution predicates for $[F(p)]$, the interoperability bridge to
`TauCeti.PDE.IsGlobalClassicalSolution`, and the whole-line 1D parabolic maximum principle on
space-time slabs $\mathbb{R} \times [t_0, T]$ for Needham and Meyer (`arXiv:2411.07437v1`).

## Main declarations

* `Papers.«arxiv-2411.07437».IsParabolicC21Slab`, `Papers.«arxiv-2411.07437».IsParabolicC21Global`,
  `Papers.«arxiv-2411.07437».derivWithin_Ioc_eq_deriv`: classical parabolic $C^{2,1}$ regularity on
  finite slabs and half-spaces.
* `Papers.«arxiv-2411.07437».sublinearFujitaOp`, `Papers.«arxiv-2411.07437».sublinearFujitaOpSlab`,
  `Papers.«arxiv-2411.07437».IsBoundedOnSlab`: nonlinear parabolic operator $\mathcal{N}$ and slab
  boundedness `(F3)`.
* `Papers.«arxiv-2411.07437».IsSublinearFujitaSolSlab`,
  `Papers.«arxiv-2411.07437».IsSublinearFujitaGlobalSol`,
  `Papers.«arxiv-2411.07437».isSublinearFujitaGlobalSol_iff_forall_slab`,
  `Papers.«arxiv-2411.07437».IsSublinearFujitaGlobalSol.isGlobalClassicalSolution`,
  `Papers.«arxiv-2411.07437».not_isSublinearFujitaGlobalSol_zero`: classical slab and global
  solution predicates for $[F(p)]$, interoperability with `TauCeti.PDE.IsGlobalClassicalSolution`,
  and negative benchmark check.
* `Papers.«arxiv-2411.07437».IsSublinearPDESubsolSlab`,
  `Papers.«arxiv-2411.07437».IsSublinearPDESupersolSlab`,
  `Papers.«arxiv-2411.07437».IsSublinearFujitaSubsol`,
  `Papers.«arxiv-2411.07437».IsSublinearFujitaSupersol`,
  `Papers.«arxiv-2411.07437».IsSublinearFujitaSubsolFrom`,
  `Papers.«arxiv-2411.07437».IsSublinearFujitaSupersolFrom`: classical differential subsolution and
  supersolution predicates on $\overline{D}_T$ and $\mathbb{R} \times [t_0, T]$.
* `Papers.«arxiv-2411.07437».isParabolicC21Global_homogeneousSublinearState`,
  `Papers.«arxiv-2411.07437».sublinearFujitaOp_homogeneousSublinearState`,
  `Papers.«arxiv-2411.07437».isSublinearPDESubsolSlab_homogeneousSublinearState`,
  `Papers.«arxiv-2411.07437».le_zero_of_sub_heat_le_zero_slab`: global classical solution properties
  of $u_h(t)$ and whole-line 1D parabolic maximum principle on $\mathbb{R} \times [t_0, T]$.

## Source correspondence

* `\label{sec:intro}` (`\tag{F1}`--`\tag{F3}`): `IsBoundedOnSlab`, `IsSublinearFujitaSolSlab`,
  `IsSublinearFujitaGlobalSol`, `isSublinearFujitaGlobalSol_iff_forall_slab`.
* `\label{sec:subsupsol}`, `\label{eqn3.1}`: `IsParabolicC21Slab`, `IsParabolicC21Global`,
  `sublinearFujitaOp`, `sublinearFujitaOpSlab`, `IsSublinearPDESubsolSlab`,
  `IsSublinearPDESupersolSlab`, `IsSublinearFujitaSubsol`, `IsSublinearFujitaSupersol`,
  `IsSublinearFujitaSubsolFrom`, `IsSublinearFujitaSupersolFrom`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07437

open MeasureTheory Set Filter TauCeti.PDE
open scoped Topology

/-! ### 1. Classical $C^{2,1}$ Regularity -/

section Regularity

/-- Classical parabolic regularity $C(\mathbb{R} \times [t_0, T]) \cap
C^{2,1}(\mathbb{R} \times (t_0, T])$ on a finite slab, with space-first coordinates `(x, t)` and
one-sided time derivative `derivWithin (ψ x) (Set.Ioc t₀ T) t` up to the top slice $t = T$. -/
def IsParabolicC21Slab (t₀ T : ℝ) (ψ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry ψ) (parabolicSlabClosed t₀ T) ∧
    (∀ t ∈ Set.Ioc t₀ T, ContDiff ℝ 2 (fun y ↦ ψ y t)) ∧
    (∀ x, ∀ t ∈ Set.Ioc t₀ T, DifferentiableWithinAt ℝ (ψ x) (Set.Ioc t₀ T) t) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1) (parabolicSlab t₀ T) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ ψ y p.2)) p.1) (parabolicSlab t₀ T) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (ψ p.1) (Set.Ioc t₀ T) p.2) (parabolicSlab t₀ T)

theorem isParabolicC21Slab_def (t₀ T : ℝ) (ψ : ℝ → ℝ → ℝ) :
    IsParabolicC21Slab t₀ T ψ ↔
      ContinuousOn (Function.uncurry ψ) (parabolicSlabClosed t₀ T) ∧
        (∀ t ∈ Set.Ioc t₀ T, ContDiff ℝ 2 (fun y ↦ ψ y t)) ∧
        (∀ x, ∀ t ∈ Set.Ioc t₀ T, DifferentiableWithinAt ℝ (ψ x) (Set.Ioc t₀ T) t) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1) (parabolicSlab t₀ T) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ ψ y p.2)) p.1) (parabolicSlab t₀ T) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (ψ p.1) (Set.Ioc t₀ T) p.2)
          (parabolicSlab t₀ T) := by rfl

/-- Classical global parabolic regularity $C(\mathbb{R} \times [t_0, \infty)) \cap
C^{2,1}(\mathbb{R} \times (t_0, \infty))$ in space-first coordinates `(x, t)`. -/
def IsParabolicC21Global (t₀ : ℝ) (ψ : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ Set.Ici t₀) ∧
    (∀ t > t₀, ContDiff ℝ 2 (fun y ↦ ψ y t)) ∧
    (∀ x, ∀ t > t₀, DifferentiableAt ℝ (ψ x) t) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1) (Set.univ ×ˢ Set.Ioi t₀) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ ψ y p.2)) p.1)
      (Set.univ ×ˢ Set.Ioi t₀) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (ψ p.1) p.2) (Set.univ ×ˢ Set.Ioi t₀)

theorem isParabolicC21Global_def (t₀ : ℝ) (ψ : ℝ → ℝ → ℝ) :
    IsParabolicC21Global t₀ ψ ↔
      ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ Set.Ici t₀) ∧
        (∀ t > t₀, ContDiff ℝ 2 (fun y ↦ ψ y t)) ∧
        (∀ x, ∀ t > t₀, DifferentiableAt ℝ (ψ x) t) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1) (Set.univ ×ˢ Set.Ioi t₀) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ ψ y p.2)) p.1)
          (Set.univ ×ˢ Set.Ioi t₀) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ deriv (ψ p.1) p.2) (Set.univ ×ˢ Set.Ioi t₀) := by rfl

/-- On the open time interval $(t_0, T)$, `derivWithin f (Set.Ioc t₀ T) t` agrees with
`deriv f t`. -/
theorem derivWithin_Ioc_eq_deriv {f : ℝ → ℝ} {t₀ T t : ℝ} (ht : t ∈ Set.Ioo t₀ T) :
    derivWithin f (Set.Ioc t₀ T) t = deriv f t :=
  derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ioc_self)

private lemma deriv_sub_quot_le_of_uxx_le {f : ℝ → ℝ} {u h M : ℝ}
    (hh : 0 < h) (hf2 : ContDiff ℝ 2 f)
    (hM_bound : ∀ z ∈ Icc u (u + h), |deriv (deriv f) z| ≤ M) :
    |deriv f u - (f (u + h) - f u) / h| ≤ M * h := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hM_bound u ⟨le_rfl, by linarith⟩)
  have hf_diff : Differentiable ℝ f := hf2.differentiable (by norm_num)
  have hdf_diff : Differentiable ℝ (deriv f) := hf2.differentiable_deriv_two
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f (by linarith : u < u + h)
    hf_diff.continuous.continuousOn hf_diff.differentiableOn
  rw [add_sub_cancel_left] at hslope
  rw [← hslope, abs_sub_comm]
  have hconv := (convex_Icc u ξ).norm_image_sub_le_of_norm_deriv_le
    (C := M) (fun z _ ↦ hdf_diff z)
    (fun z hz ↦ by rw [Real.norm_eq_abs]; exact hM_bound z ⟨hz.1, hz.2.trans hξ.2.le⟩)
    (left_mem_Icc.mpr hξ.1.le) (right_mem_Icc.mpr hξ.1.le)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hξ.1.le)] at hconv
  exact hconv.trans (mul_le_mul_of_nonneg_left (by linarith [hξ.2]) hM)

private lemma continuousOn_ux_of_continuousOn_uxx {S : Set ℝ} {ψ : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ S))
    (hx : ∀ t ∈ S, ContDiff ℝ 2 (fun y ↦ ψ y t))
    (huxx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ ψ y p.2)) p.1) (Set.univ ×ˢ S)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1) (Set.univ ×ˢ S) := by
  rintro ⟨x₀, τ₀⟩ ⟨-, hτ₀ : τ₀ ∈ S⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set M := |deriv (deriv (fun y ↦ ψ y τ₀)) x₀| + 1
  have hM : 0 < M := by positivity
  obtain ⟨δ₁, hδ₁, hxx_near⟩ :=
    Metric.continuousWithinAt_iff.mp (huxx (x₀, τ₀) ⟨trivial, hτ₀⟩) 1 zero_lt_one
  set h := min (δ₁ / 2) (ε / (3 * M))
  have hh_pos : 0 < h := lt_min (half_pos hδ₁) (div_pos hε (by positivity))
  have hh_δ : h ≤ δ₁ / 2 := min_le_left _ _
  have hh_ε : M * h ≤ ε / 3 := by
    calc
      M * h ≤ M * (ε / (3 * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = ε / 3 := by field_simp
  have hquot_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (ψ (p.1 + h) p.2 - ψ p.1 p.2) / h)
      (Set.univ ×ˢ S) := by
    have hshift : ContinuousOn (fun p : ℝ × ℝ ↦ ψ (p.1 + h) p.2) (Set.univ ×ˢ S) :=
      hcont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.1 + h, p.2)).continuousOn
        fun p hp ↦ ⟨trivial, hp.2⟩
    exact (hshift.sub hcont).div_const h
  obtain ⟨δ₂, hδ₂, hq_near⟩ :=
    Metric.continuousWithinAt_iff.mp (hquot_cont (x₀, τ₀) ⟨trivial, hτ₀⟩) (ε / 3) (by positivity)
  refine ⟨min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁) hδ₂, ?_⟩
  rintro ⟨x, t⟩ ⟨-, ht : t ∈ S⟩ hdist
  have hdist₁ : dist (x, t) (x₀, τ₀) < δ₁ / 2 := hdist.trans_le (min_le_left _ _)
  have hdist₂ : dist (x, t) (x₀, τ₀) < δ₂ := hdist.trans_le (min_le_right _ _)
  rw [Prod.dist_eq] at hdist₁
  have hx_lt : |x - x₀| < δ₁ / 2 := by
    simpa [Real.dist_eq] using (le_max_left (dist x x₀) (dist t τ₀)).trans_lt hdist₁
  have ht_lt : dist t τ₀ < δ₁ :=
    ((le_max_right (dist x x₀) (dist t τ₀)).trans_lt hdist₁).trans (half_lt_self hδ₁)
  have hbound : ∀ u, |u - x₀| < δ₁ / 2 → ∀ s ∈ S, dist s τ₀ < δ₁ →
      |deriv (fun y ↦ ψ y s) u - (ψ (u + h) s - ψ u s) / h| ≤ ε / 3 := fun u hu s hs hst ↦ by
    refine (deriv_sub_quot_le_of_uxx_le hh_pos (hx s hs) fun z hz ↦ ?_).trans hh_ε
    have hz_dist : dist (z, s) (x₀, τ₀) < δ₁ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ hst
      rw [Real.dist_eq]
      have hzu : |z - u| ≤ h := by rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]; linarith [hz.2]
      calc
        |z - x₀| = |(z - u) + (u - x₀)| := by ring_nf
        _ ≤ |z - u| + |u - x₀| := abs_add_le _ _
        _ < h + δ₁ / 2 := add_lt_add_of_le_of_lt hzu hu
        _ ≤ δ₁ / 2 + δ₁ / 2 := add_le_add_left hh_δ _
        _ = δ₁ := add_halves δ₁
    have hnear := @hxx_near (z, s) ⟨trivial, hs⟩ hz_dist
    dsimp only at hnear; rw [Real.dist_eq] at hnear
    linarith [abs_sub_abs_le_abs_sub (deriv (deriv (fun y ↦ ψ y s)) z)
      (deriv (deriv (fun y ↦ ψ y τ₀)) x₀)]
  have hb1 := hbound x hx_lt t ht ht_lt
  have hb0 := hbound x₀ (by simp [half_pos hδ₁]) τ₀ hτ₀ (by simpa using hδ₁)
  have hmid : |(ψ (x + h) t - ψ x t) / h - (ψ (x₀ + h) τ₀ - ψ x₀ τ₀) / h| < ε / 3 := by
    simpa [Real.dist_eq] using @hq_near (x, t) ⟨trivial, ht⟩ hdist₂
  dsimp only; rw [Real.dist_eq]
  set d1 := deriv (fun y ↦ ψ y t) x - (ψ (x + h) t - ψ x t) / h
  set d2 := (ψ (x + h) t - ψ x t) / h - (ψ (x₀ + h) τ₀ - ψ x₀ τ₀) / h
  set d3 := deriv (fun y ↦ ψ y τ₀) x₀ - (ψ (x₀ + h) τ₀ - ψ x₀ τ₀) / h
  have hsplit : deriv (fun y ↦ ψ y t) x - deriv (fun y ↦ ψ y τ₀) x₀ = (d1 + d2) + (-d3) := by
    simp [d1, d2, d3]
  rw [hsplit]
  have htri1 := abs_add_le (d1 + d2) (-d3)
  rw [abs_neg] at htri1
  linarith [htri1, abs_add_le d1 d2]

namespace IsParabolicC21Slab

variable {t₀ T : ℝ} {ψ φ : ℝ → ℝ → ℝ}

theorem continuousOn (h : IsParabolicC21Slab t₀ T ψ) :
    ContinuousOn (Function.uncurry ψ) (parabolicSlabClosed t₀ T) := h.1

theorem contDiff_space (h : IsParabolicC21Slab t₀ T ψ) {t : ℝ} (ht : t ∈ Set.Ioc t₀ T) :
    ContDiff ℝ 2 (fun y ↦ ψ y t) := h.2.1 t ht

theorem differentiableWithinAt_time (h : IsParabolicC21Slab t₀ T ψ) (x : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioc t₀ T) :
    DifferentiableWithinAt ℝ (ψ x) (Set.Ioc t₀ T) t := h.2.2.1 x t ht

/-- Two-sided time differentiability on the interior $(t_0, T)$ of the slab. -/
theorem differentiableAt_time (h : IsParabolicC21Slab t₀ T ψ) (x : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo t₀ T) : DifferentiableAt ℝ (ψ x) t :=
  (h.differentiableWithinAt_time x (Ioo_subset_Ioc_self ht)).differentiableAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ioc_self)

theorem continuousOn_ux (h : IsParabolicC21Slab t₀ T ψ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1) (parabolicSlab t₀ T) := h.2.2.2.1

theorem continuousOn_uxx (h : IsParabolicC21Slab t₀ T ψ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ ψ y p.2)) p.1) (parabolicSlab t₀ T) :=
  h.2.2.2.2.1

theorem continuousOn_ut (h : IsParabolicC21Slab t₀ T ψ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (ψ p.1) (Set.Ioc t₀ T) p.2) (parabolicSlab t₀ T) :=
  h.2.2.2.2.2

/-- Constructor deducing joint continuity of $\psi_x$ automatically from joint continuity of
$\psi$ and $\psi_{xx}$ via the mean value theorem. -/
theorem of_uxx_ut
    (hcont : ContinuousOn (Function.uncurry ψ) (parabolicSlabClosed t₀ T))
    (hx : ∀ t ∈ Set.Ioc t₀ T, ContDiff ℝ 2 (fun y ↦ ψ y t))
    (ht : ∀ x, ∀ t ∈ Set.Ioc t₀ T, DifferentiableWithinAt ℝ (ψ x) (Set.Ioc t₀ T) t)
    (huxx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ ψ y p.2)) p.1)
      (parabolicSlab t₀ T))
    (hut : ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (ψ p.1) (Set.Ioc t₀ T) p.2)
      (parabolicSlab t₀ T)) : IsParabolicC21Slab t₀ T ψ := by
  have hc' : ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ Set.Ioc t₀ T) := by
    rw [← parabolicSlab_def]
    exact hcont.mono (parabolicSlab_subset_closed t₀ T)
  have huxx' : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ ψ y p.2)) p.1)
      (Set.univ ×ˢ Set.Ioc t₀ T) := by rwa [← parabolicSlab_def]
  have hux : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1)
      (parabolicSlab t₀ T) := by
    rw [parabolicSlab_def]
    exact continuousOn_ux_of_continuousOn_uxx hc' hx huxx'
  exact ⟨hcont, hx, ht, hux, huxx, hut⟩

/-- Closure of `IsParabolicC21Slab` under pointwise addition. -/
theorem add (hψ : IsParabolicC21Slab t₀ T ψ) (hφ : IsParabolicC21Slab t₀ T φ) :
    IsParabolicC21Slab t₀ T (fun x t ↦ ψ x t + φ x t) := by
  refine ⟨hψ.continuousOn.add hφ.continuousOn,
    fun t ht ↦ (hψ.contDiff_space ht).add (hφ.contDiff_space ht),
    fun x t ht ↦ (hψ.differentiableWithinAt_time x ht).add (hφ.differentiableWithinAt_time x ht),
    (hψ.continuousOn_ux.add hφ.continuousOn_ux).congr ?_,
    (hψ.continuousOn_uxx.add hφ.continuousOn_uxx).congr ?_,
    (hψ.continuousOn_ut.add hφ.continuousOn_ut).congr ?_⟩
  · rintro ⟨x, t⟩ hxt
    have ht : t ∈ Ioc t₀ T := mem_parabolicSlab.mp hxt
    exact deriv_fun_add ((hψ.contDiff_space ht).differentiable (by norm_num) x)
      ((hφ.contDiff_space ht).differentiable (by norm_num) x)
  · rintro ⟨x, t⟩ hxt; dsimp only [Pi.add_apply]
    have ht : t ∈ Ioc t₀ T := mem_parabolicSlab.mp hxt
    have hderiv_eq : deriv (fun y ↦ ψ y t + φ y t) =
        fun y ↦ deriv (fun z ↦ ψ z t) y + deriv (fun z ↦ φ z t) y :=
      funext fun y ↦ deriv_fun_add ((hψ.contDiff_space ht).differentiable (by norm_num) y)
        ((hφ.contDiff_space ht).differentiable (by norm_num) y)
    rw [hderiv_eq]
    exact deriv_fun_add ((hψ.contDiff_space ht).differentiable_deriv_two x)
      ((hφ.contDiff_space ht).differentiable_deriv_two x)
  · rintro ⟨x, t⟩ hxt
    have ht : t ∈ Ioc t₀ T := mem_parabolicSlab.mp hxt
    exact derivWithin_fun_add (hψ.differentiableWithinAt_time x ht)
      (hφ.differentiableWithinAt_time x ht)

/-- Closure of `IsParabolicC21Slab` under scalar multiplication. -/
theorem const_mul (c : ℝ) (hψ : IsParabolicC21Slab t₀ T ψ) :
    IsParabolicC21Slab t₀ T (fun x t ↦ c * ψ x t) :=
  ⟨(continuousOn_const (c := c)).mul hψ.continuousOn,
    fun t ht ↦ contDiff_const.mul (hψ.contDiff_space ht),
    fun x t ht ↦ (hψ.differentiableWithinAt_time x ht).const_mul c,
    ((continuousOn_const (c := c)).mul hψ.continuousOn_ux).congr fun ⟨_, _⟩ _ ↦ by simp,
    ((continuousOn_const (c := c)).mul hψ.continuousOn_uxx).congr fun ⟨_, _⟩ _ ↦ by simp,
    ((continuousOn_const (c := c)).mul hψ.continuousOn_ut).congr fun ⟨_, _⟩ _ ↦
      derivWithin_const_mul_field c⟩

/-- Closure of `IsParabolicC21Slab` under pointwise subtraction. -/
theorem sub (hψ : IsParabolicC21Slab t₀ T ψ) (hφ : IsParabolicC21Slab t₀ T φ) :
    IsParabolicC21Slab t₀ T (fun x t ↦ ψ x t - φ x t) := by
  simpa [sub_eq_add_neg] using hψ.add (hφ.const_mul (-1))

end IsParabolicC21Slab

namespace IsParabolicC21Global

variable {t₀ : ℝ} {ψ φ : ℝ → ℝ → ℝ}

theorem continuousOn (h : IsParabolicC21Global t₀ ψ) :
    ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ Set.Ici t₀) := h.1

theorem contDiff_space (h : IsParabolicC21Global t₀ ψ) {t : ℝ} (ht : t > t₀) :
    ContDiff ℝ 2 (fun y ↦ ψ y t) := h.2.1 t ht

theorem differentiableAt_time (h : IsParabolicC21Global t₀ ψ) (x : ℝ) {t : ℝ} (ht : t > t₀) :
    DifferentiableAt ℝ (ψ x) t := h.2.2.1 x t ht

theorem continuousOn_ux (h : IsParabolicC21Global t₀ ψ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1) (Set.univ ×ˢ Set.Ioi t₀) :=
  h.2.2.2.1

theorem continuousOn_uxx (h : IsParabolicC21Global t₀ ψ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ ψ y p.2)) p.1)
      (Set.univ ×ˢ Set.Ioi t₀) := h.2.2.2.2.1

theorem continuousOn_ut (h : IsParabolicC21Global t₀ ψ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (ψ p.1) p.2) (Set.univ ×ˢ Set.Ioi t₀) := h.2.2.2.2.2

/-- Constructor deducing joint continuity of $\psi_x$ automatically from joint continuity of
$\psi$ and $\psi_{xx}$ via the mean value theorem. -/
theorem of_uxx_ut
    (hcont : ContinuousOn (Function.uncurry ψ) (Set.univ ×ˢ Set.Ici t₀))
    (hx : ∀ t > t₀, ContDiff ℝ 2 (fun y ↦ ψ y t))
    (ht : ∀ x, ∀ t > t₀, DifferentiableAt ℝ (ψ x) t)
    (huxx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ ψ y p.2)) p.1)
      (Set.univ ×ˢ Set.Ioi t₀))
    (hut : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (ψ p.1) p.2) (Set.univ ×ˢ Set.Ioi t₀)) :
    IsParabolicC21Global t₀ ψ :=
  ⟨hcont, hx, ht,
    continuousOn_ux_of_continuousOn_uxx (hcont.mono (prod_mono le_rfl Ioi_subset_Ici_self)) hx huxx,
    huxx, hut⟩

/-- Restriction of global $C^{2,1}$ regularity from $[t_0, \infty)$ to $[t_1, \infty)$ for
$t_0 \le t_1$. -/
theorem mono {t₁ : ℝ} (h : IsParabolicC21Global t₀ ψ) (ht : t₀ ≤ t₁) :
    IsParabolicC21Global t₁ ψ :=
  ⟨h.continuousOn.mono (prod_mono le_rfl (Ici_subset_Ici.mpr ht)),
    fun _ ht' ↦ h.contDiff_space (ht.trans_lt ht'),
    fun x _ ht' ↦ h.differentiableAt_time x (ht.trans_lt ht'),
    h.continuousOn_ux.mono (prod_mono le_rfl (Ioi_subset_Ioi ht)),
    h.continuousOn_uxx.mono (prod_mono le_rfl (Ioi_subset_Ioi ht)),
    h.continuousOn_ut.mono (prod_mono le_rfl (Ioi_subset_Ioi ht))⟩

/-- Restriction of global $C^{2,1}$ regularity on $[t_0, \infty)$ to any finite slab
$[t_0, T]$. -/
theorem toSlab (h : IsParabolicC21Global t₀ ψ) (T : ℝ) : IsParabolicC21Slab t₀ T ψ := by
  have h1 : ContinuousOn (Function.uncurry ψ) (parabolicSlabClosed t₀ T) := by
    rw [parabolicSlabClosed_def]
    exact h.continuousOn.mono (prod_mono le_rfl Icc_subset_Ici_self)
  have h4 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1) (parabolicSlab t₀ T) := by
    rw [parabolicSlab_def]
    exact h.continuousOn_ux.mono (prod_mono le_rfl Ioc_subset_Ioi_self)
  have h5 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ ψ y p.2)) p.1)
      (parabolicSlab t₀ T) := by
    rw [parabolicSlab_def]
    exact h.continuousOn_uxx.mono (prod_mono le_rfl Ioc_subset_Ioi_self)
  refine ⟨h1, fun _ ht ↦ h.contDiff_space ht.1,
    fun x _ ht ↦ (h.differentiableAt_time x ht.1).differentiableWithinAt, h4, h5, ?_⟩
  rw [parabolicSlab_def]
  refine (h.continuousOn_ut.mono (prod_mono le_rfl Ioc_subset_Ioi_self)).congr ?_
  rintro ⟨x, t⟩ ⟨-, ht : t ∈ Ioc t₀ T⟩
  exact (h.differentiableAt_time x ht.1).derivWithin (uniqueDiffOn_Ioc t₀ T t ht)

/-- Closure of `IsParabolicC21Global` under pointwise addition. -/
theorem add (hψ : IsParabolicC21Global t₀ ψ) (hφ : IsParabolicC21Global t₀ φ) :
    IsParabolicC21Global t₀ (fun x t ↦ ψ x t + φ x t) := by
  refine ⟨hψ.continuousOn.add hφ.continuousOn,
    fun _ ht ↦ (hψ.contDiff_space ht).add (hφ.contDiff_space ht),
    fun x _ ht ↦ (hψ.differentiableAt_time x ht).add (hφ.differentiableAt_time x ht),
    ?_, ?_, ?_⟩
  · refine (hψ.continuousOn_ux.add hφ.continuousOn_ux).congr ?_
    rintro ⟨x, t⟩ ⟨-, ht : t > t₀⟩
    exact deriv_fun_add ((hψ.contDiff_space ht).differentiable (by norm_num) x)
      ((hφ.contDiff_space ht).differentiable (by norm_num) x)
  · refine (hψ.continuousOn_uxx.add hφ.continuousOn_uxx).congr ?_
    rintro ⟨x, t⟩ ⟨-, ht : t > t₀⟩
    dsimp only [Pi.add_apply]
    have hderiv_eq : deriv (fun y ↦ ψ y t + φ y t) =
        fun y ↦ deriv (fun z ↦ ψ z t) y + deriv (fun z ↦ φ z t) y :=
      funext fun y ↦ deriv_fun_add ((hψ.contDiff_space ht).differentiable (by norm_num) y)
        ((hφ.contDiff_space ht).differentiable (by norm_num) y)
    rw [hderiv_eq]
    exact deriv_fun_add ((hψ.contDiff_space ht).differentiable_deriv_two x)
      ((hφ.contDiff_space ht).differentiable_deriv_two x)
  · refine (hψ.continuousOn_ut.add hφ.continuousOn_ut).congr ?_
    rintro ⟨x, t⟩ ⟨-, ht : t > t₀⟩
    exact deriv_fun_add (hψ.differentiableAt_time x ht) (hφ.differentiableAt_time x ht)

/-- Closure of `IsParabolicC21Global` under scalar multiplication. -/
theorem const_mul (c : ℝ) (hψ : IsParabolicC21Global t₀ ψ) :
    IsParabolicC21Global t₀ (fun x t ↦ c * ψ x t) :=
  ⟨(continuousOn_const (c := c)).mul hψ.continuousOn,
    fun _ ht ↦ contDiff_const.mul (hψ.contDiff_space ht),
    fun x _ ht ↦ (hψ.differentiableAt_time x ht).const_mul c,
    ((continuousOn_const (c := c)).mul hψ.continuousOn_ux).congr fun ⟨_, _⟩ _ ↦ by simp,
    ((continuousOn_const (c := c)).mul hψ.continuousOn_uxx).congr fun ⟨_, _⟩ _ ↦ by simp,
    ((continuousOn_const (c := c)).mul hψ.continuousOn_ut).congr fun ⟨_, _⟩ _ ↦ by simp⟩

/-- Closure of `IsParabolicC21Global` under pointwise subtraction. -/
theorem sub (hψ : IsParabolicC21Global t₀ ψ) (hφ : IsParabolicC21Global t₀ φ) :
    IsParabolicC21Global t₀ (fun x t ↦ ψ x t - φ x t) := by
  simpa [sub_eq_add_neg] using hψ.add (hφ.const_mul (-1))

end IsParabolicC21Global

end Regularity

/-! ### 2. Nonlinear Operator $\mathcal{N}$, `[F(p)]` Predicates, and Maximum Principle -/

section PDEPredicates

/-- Nonlinear sublinear Fujita operator
$\mathcal{N}(\psi)(x, t) = \psi_t(x, t) - \psi_{xx}(x, t) - [\psi(x, t)^p]^+$ with two-sided time
derivative. -/
def sublinearFujitaOp (p : ℝ) (ψ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (ψ x) t - deriv (deriv (fun y ↦ ψ y t)) x - sublinearReaction p (ψ x t)

theorem sublinearFujitaOp_def (p : ℝ) (ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    sublinearFujitaOp p ψ x t =
      deriv (ψ x) t - deriv (deriv (fun y ↦ ψ y t)) x - sublinearReaction p (ψ x t) := by rfl

/-- Nonlinear sublinear Fujita operator on the slab $\mathbb{R} \times (t_0, T]$, using the
within-slab time derivative `derivWithin (ψ x) (Set.Ioc t₀ T) t`. -/
def sublinearFujitaOpSlab (p t₀ T : ℝ) (ψ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (ψ x) (Set.Ioc t₀ T) t - deriv (deriv (fun y ↦ ψ y t)) x -
    sublinearReaction p (ψ x t)

theorem sublinearFujitaOpSlab_def (p t₀ T : ℝ) (ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    sublinearFujitaOpSlab p t₀ T ψ x t =
      derivWithin (ψ x) (Set.Ioc t₀ T) t - deriv (deriv (fun y ↦ ψ y t)) x -
        sublinearReaction p (ψ x t) := by rfl

/-- On the open time interval $(t_0, T)$, the slab operator `sublinearFujitaOpSlab` agrees with
`sublinearFujitaOp`. -/
theorem sublinearFujitaOpSlab_eq_of_mem_Ioo {p t₀ T : ℝ} (ψ : ℝ → ℝ → ℝ) (x : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo t₀ T) :
    sublinearFujitaOpSlab p t₀ T ψ x t = sublinearFujitaOp p ψ x t := by
  simp [sublinearFujitaOpSlab, sublinearFujitaOp, derivWithin_Ioc_eq_deriv ht]

/-- For a globally $C^{2,1}$ function on $[t_0, \infty)$, `sublinearFujitaOpSlab` agrees with
`sublinearFujitaOp` on the entire half-open slab $(t_0, T]$ including $t = T$. -/
theorem sublinearFujitaOpSlab_eq_of_global {p t₀ T : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hψ : IsParabolicC21Global t₀ ψ) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioc t₀ T) :
    sublinearFujitaOpSlab p t₀ T ψ x t = sublinearFujitaOp p ψ x t := by
  have hd : derivWithin (ψ x) (Set.Ioc t₀ T) t = deriv (ψ x) t :=
    (hψ.differentiableAt_time x ht.1).derivWithin (uniqueDiffOn_Ioc t₀ T t ht)
  simp [sublinearFujitaOpSlab, sublinearFujitaOp, hd]

/-- For $p > 0$, $\mathcal{N}$ maps globally $C^{2,1}$ functions on $[t_0, \infty)$ to continuous
functions on $\mathbb{R} \times (t_0, \infty)$. -/
theorem continuousOn_sublinearFujitaOp {p t₀ : ℝ} (hp : 0 < p) {ψ : ℝ → ℝ → ℝ}
    (hψ : IsParabolicC21Global t₀ ψ) :
    ContinuousOn (Function.uncurry (sublinearFujitaOp p ψ)) (Set.univ ×ˢ Set.Ioi t₀) :=
  (hψ.continuousOn_ut.sub hψ.continuousOn_uxx).sub
    ((continuous_sublinearReaction hp).comp_continuousOn
      (hψ.continuousOn.mono (prod_mono le_rfl Ioi_subset_Ici_self)))

/-- For $p > 0$, the slab operator $\mathcal{N}$ maps $C^{2,1}$ functions on
$\mathbb{R} \times [t_0, T]$ to continuous functions on $\mathbb{R} \times (t_0, T]$. -/
theorem continuousOn_sublinearFujitaOpSlab {p t₀ T : ℝ} (hp : 0 < p) {ψ : ℝ → ℝ → ℝ}
    (hψ : IsParabolicC21Slab t₀ T ψ) :
    ContinuousOn (Function.uncurry (sublinearFujitaOpSlab p t₀ T ψ)) (parabolicSlab t₀ T) :=
  (hψ.continuousOn_ut.sub hψ.continuousOn_uxx).sub
    ((continuous_sublinearReaction hp).comp_continuousOn
      (hψ.continuousOn.mono (parabolicSlab_subset_closed t₀ T)))

/-- Uniform boundedness of $\psi$ on the closed space-time slab $\mathbb{R} \times [t_0, T]$. -/
def IsBoundedOnSlab (t₀ T : ℝ) (ψ : ℝ → ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ x, ∀ t ∈ Set.Icc t₀ T, |ψ x t| ≤ M

theorem isBoundedOnSlab_def (t₀ T : ℝ) (ψ : ℝ → ℝ → ℝ) :
    IsBoundedOnSlab t₀ T ψ ↔ ∃ M : ℝ, ∀ x, ∀ t ∈ Set.Icc t₀ T, |ψ x t| ≤ M := by rfl

namespace IsBoundedOnSlab

variable {t₀ T : ℝ} {ψ φ : ℝ → ℝ → ℝ}

/-- Monotonicity of `IsBoundedOnSlab` under slab inclusion $[t_0', T'] \subseteq [t_0, T]$. -/
theorem mono {t₀' T' : ℝ} (h : IsBoundedOnSlab t₀ T ψ) (ht₀ : t₀ ≤ t₀') (hT : T' ≤ T) :
    IsBoundedOnSlab t₀' T' ψ := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun x t ht ↦ hM x t ⟨ht₀.trans ht.1, ht.2.trans hT⟩⟩

/-- Closure of `IsBoundedOnSlab` under pointwise addition. -/
theorem add (hψ : IsBoundedOnSlab t₀ T ψ) (hφ : IsBoundedOnSlab t₀ T φ) :
    IsBoundedOnSlab t₀ T (fun x t ↦ ψ x t + φ x t) := by
  obtain ⟨M₁, hM₁⟩ := hψ
  obtain ⟨M₂, hM₂⟩ := hφ
  exact ⟨M₁ + M₂, fun x t ht ↦ (abs_add_le _ _).trans (add_le_add (hM₁ x t ht) (hM₂ x t ht))⟩

/-- Closure of `IsBoundedOnSlab` under scalar multiplication. -/
theorem const_mul (c : ℝ) (hψ : IsBoundedOnSlab t₀ T ψ) :
    IsBoundedOnSlab t₀ T (fun x t ↦ c * ψ x t) := by
  obtain ⟨M, hM⟩ := hψ
  exact ⟨|c| * M, fun x t ht ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM x t ht) (abs_nonneg c)⟩

/-- Closure of `IsBoundedOnSlab` under pointwise subtraction. -/
theorem sub (hψ : IsBoundedOnSlab t₀ T ψ) (hφ : IsBoundedOnSlab t₀ T φ) :
    IsBoundedOnSlab t₀ T (fun x t ↦ ψ x t - φ x t) := by
  simpa [sub_eq_add_neg] using hψ.add (hφ.const_mul (-1))

end IsBoundedOnSlab

/-- Classical solution to $[F(p)]$ on $\overline{D}_T = \mathbb{R} \times [0, T]$ for $T > 0$,
satisfying `(F1)`, `(F2)`, and `(F3)`. -/
def IsSublinearFujitaSolSlab (p T : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧ IsParabolicC21Slab 0 T u ∧ IsBoundedOnSlab 0 T u ∧
    (∀ x, u x 0 = u₀ x) ∧ ∀ x, ∀ t ∈ Set.Ioc 0 T, sublinearFujitaOpSlab p 0 T u x t = 0

theorem isSublinearFujitaSolSlab_def (p T : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsSublinearFujitaSolSlab p T u₀ u ↔
      0 < T ∧ IsParabolicC21Slab 0 T u ∧ IsBoundedOnSlab 0 T u ∧
        (∀ x, u x 0 = u₀ x) ∧
        ∀ x, ∀ t ∈ Set.Ioc 0 T, sublinearFujitaOpSlab p 0 T u x t = 0 := by rfl

/-- Classical global solution $u : \overline{D}_\infty \to \mathbb{R}$ to the sublinear Fujita
problem $[F(p)]$: globally $C(\overline{D}_\infty) \cap C^{2,1}(D_\infty)$, bounded on
$\overline{D}_T$ for every $T > 0$, matching initial data $u_0$ at $t = 0$, and satisfying
$u_t - u_{xx} - [u^p]^+ = 0$ on $D_\infty$. -/
def IsSublinearFujitaGlobalSol (p : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  IsParabolicC21Global 0 u ∧ (∀ T > 0, IsBoundedOnSlab 0 T u) ∧
    (∀ x, u x 0 = u₀ x) ∧ ∀ x, ∀ t > 0, sublinearFujitaOp p u x t = 0

theorem isSublinearFujitaGlobalSol_def (p : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsSublinearFujitaGlobalSol p u₀ u ↔
      IsParabolicC21Global 0 u ∧ (∀ T > 0, IsBoundedOnSlab 0 T u) ∧
        (∀ x, u x 0 = u₀ x) ∧ ∀ x, ∀ t > 0, sublinearFujitaOp p u x t = 0 := by rfl

/-- Interoperability bridge: in time-first coordinates `Function.swap u`, every global classical
solution of $[F(p)]$ satisfies `TauCeti.PDE.IsGlobalClassicalSolution`. -/
theorem IsSublinearFujitaGlobalSol.isGlobalClassicalSolution {p : ℝ} {u₀ : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsSublinearFujitaGlobalSol p u₀ u) :
    TauCeti.PDE.IsGlobalClassicalSolution (fun _ _ z ↦ sublinearReaction p z) u₀
      (Function.swap u) := by
  rw [TauCeti.PDE.isGlobalClassicalSolution_iff]
  refine ⟨hu.1.continuousOn.comp continuous_swap.continuousOn fun q hq ↦ ⟨trivial, hq.1⟩,
    hu.2.2.1, fun t ht x ↦ ⟨hu.1.differentiableAt_time x ht,
      (hu.1.contDiff_space ht).contDiffAt, ?_⟩⟩
  have hpde := hu.2.2.2 x t ht
  rw [sublinearFujitaOp_def, sub_eq_zero] at hpde
  exact hpde

/-- Negative benchmark: for any $u_0 \in K^+(\mathbb{R})$, the identically zero function is not a
global classical solution of $[F(p)]$. -/
theorem not_isSublinearFujitaGlobalSol_zero {p : ℝ} {u₀ : ℝ → ℝ}
    (hu₀ : IsSublinearInitialData u₀) :
    ¬ IsSublinearFujitaGlobalSol p u₀ (fun _ _ ↦ 0) := by
  intro h
  obtain ⟨x₀, hx₀⟩ := hu₀.exists_ne_zero
  exact hx₀ (h.2.2.1 x₀).symm

/-- Equivalence between being a global classical solution to $[F(p)]$ on $\overline{D}_\infty$ and
being a classical solution on $\overline{D}_T$ for every finite horizon $T > 0$. -/
theorem isSublinearFujitaGlobalSol_iff_forall_slab {p : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} :
    IsSublinearFujitaGlobalSol p u₀ u ↔ ∀ T > 0, IsSublinearFujitaSolSlab p T u₀ u := by
  refine ⟨fun h T hT ↦ ⟨hT, h.1.toSlab T, h.2.1 T hT, h.2.2.1, fun x t ht ↦
    sublinearFujitaOpSlab_eq_of_global h.1 x ht ▸ h.2.2.2 x t ht.1⟩, fun h ↦ ?_⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun T hT ↦ (h T hT).2.2.1,
    (h 1 zero_lt_one).2.2.2.1, fun x t ht ↦ ?_⟩
  · rintro ⟨x, t⟩ hxt
    have ht : 0 ≤ t := hxt.2
    have hc := (h (t + 1) (by linarith)).2.1.continuousOn (x, t)
      (mem_parabolicSlabClosed.mpr ⟨ht, by linarith⟩)
    refine hc.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨(Set.univ : Set ℝ) ×ˢ Set.Iio (t + 1),
      (isOpen_univ (X := ℝ)).prod isOpen_Iio, ⟨trivial, Set.mem_Iio.mpr (lt_add_one t)⟩, ?_⟩)
    rintro ⟨_, s⟩ ⟨⟨-, hs_lt⟩, ⟨-, hs_ge⟩⟩
    exact mem_parabolicSlabClosed.mpr ⟨hs_ge, hs_lt.le⟩
  · exact fun t ht ↦ (h (t + 1) (by linarith)).2.1.contDiff_space ⟨ht, by linarith⟩
  · exact fun x t ht ↦ (h (t + 1) (by linarith)).2.1.differentiableAt_time x ⟨ht, by linarith⟩
  · rintro ⟨x, t⟩ ⟨-, ht : 0 < t⟩
    have hc := (h (t + 1) (by linarith)).2.1.continuousOn_ux
    rw [parabolicSlab_def] at hc
    exact ((hc.mono (prod_mono le_rfl Ioo_subset_Ioc_self)).continuousAt
      (((isOpen_univ (X := ℝ)).prod isOpen_Ioo).mem_nhds
        ⟨trivial, ht, lt_add_one t⟩)).continuousWithinAt
  · rintro ⟨x, t⟩ ⟨-, ht : 0 < t⟩
    have hc := (h (t + 1) (by linarith)).2.1.continuousOn_uxx
    rw [parabolicSlab_def] at hc
    exact ((hc.mono (prod_mono le_rfl Ioo_subset_Ioc_self)).continuousAt
      (((isOpen_univ (X := ℝ)).prod isOpen_Ioo).mem_nhds
        ⟨trivial, ht, lt_add_one t⟩)).continuousWithinAt
  · rintro ⟨x, t⟩ ⟨-, ht : 0 < t⟩
    have hc0 := (h (t + 1) (by linarith)).2.1.continuousOn_ut
    rw [parabolicSlab_def] at hc0
    have hc : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (u q.1) q.2) (Set.univ ×ˢ Set.Ioo 0 (t + 1)) :=
      (hc0.mono (prod_mono le_rfl Ioo_subset_Ioc_self)).congr fun q hq ↦
        (derivWithin_Ioc_eq_deriv hq.2).symm
    exact (hc.continuousAt (((isOpen_univ (X := ℝ)).prod isOpen_Ioo).mem_nhds
      ⟨trivial, ht, lt_add_one t⟩)).continuousWithinAt
  · rw [← sublinearFujitaOpSlab_eq_of_mem_Ioo u x (t₀ := 0) (T := t + 1) ⟨ht, lt_add_one t⟩]
    exact (h (t + 1) (by linarith)).2.2.2.2 x t ⟨ht, by linarith⟩

/-- Classical differential subsolution to $\mathcal{N}(v) \le 0$ on a bounded space-time slab
$\mathbb{R} \times [t_0, T]$ with $t_0 < T$. -/
def IsSublinearPDESubsolSlab (p t₀ T : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  t₀ < T ∧ IsParabolicC21Slab t₀ T v ∧ IsBoundedOnSlab t₀ T v ∧
    ∀ x, ∀ t ∈ Set.Ioc t₀ T, sublinearFujitaOpSlab p t₀ T v x t ≤ 0

theorem isSublinearPDESubsolSlab_def (p t₀ T : ℝ) (v : ℝ → ℝ → ℝ) :
    IsSublinearPDESubsolSlab p t₀ T v ↔
      t₀ < T ∧ IsParabolicC21Slab t₀ T v ∧ IsBoundedOnSlab t₀ T v ∧
        ∀ x, ∀ t ∈ Set.Ioc t₀ T, sublinearFujitaOpSlab p t₀ T v x t ≤ 0 := by rfl

/-- Classical differential supersolution to $\mathcal{N}(v) \ge 0$ on a bounded space-time slab
$\mathbb{R} \times [t_0, T]$ with $t_0 < T$. -/
def IsSublinearPDESupersolSlab (p t₀ T : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  t₀ < T ∧ IsParabolicC21Slab t₀ T v ∧ IsBoundedOnSlab t₀ T v ∧
    ∀ x, ∀ t ∈ Set.Ioc t₀ T, 0 ≤ sublinearFujitaOpSlab p t₀ T v x t

theorem isSublinearPDESupersolSlab_def (p t₀ T : ℝ) (v : ℝ → ℝ → ℝ) :
    IsSublinearPDESupersolSlab p t₀ T v ↔
      t₀ < T ∧ IsParabolicC21Slab t₀ T v ∧ IsBoundedOnSlab t₀ T v ∧
        ∀ x, ∀ t ∈ Set.Ioc t₀ T, 0 ≤ sublinearFujitaOpSlab p t₀ T v x t := by rfl

/-- Classical subsolution to $[F(p)]$ on $\overline{D}_T = \mathbb{R} \times [0, T]$ with initial
comparison $v(x, 0) \le u_0(x)$. -/
def IsSublinearFujitaSubsol (p T : ℝ) (u₀ : ℝ → ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  IsSublinearPDESubsolSlab p 0 T v ∧ ∀ x, v x 0 ≤ u₀ x

theorem isSublinearFujitaSubsol_def (p T : ℝ) (u₀ : ℝ → ℝ) (v : ℝ → ℝ → ℝ) :
    IsSublinearFujitaSubsol p T u₀ v ↔
      IsSublinearPDESubsolSlab p 0 T v ∧ ∀ x, v x 0 ≤ u₀ x := by rfl

/-- Classical supersolution to $[F(p)]$ on $\overline{D}_T = \mathbb{R} \times [0, T]$ with initial
comparison $u_0(x) \le v(x, 0)$. -/
def IsSublinearFujitaSupersol (p T : ℝ) (u₀ : ℝ → ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  IsSublinearPDESupersolSlab p 0 T v ∧ ∀ x, u₀ x ≤ v x 0

theorem isSublinearFujitaSupersol_def (p T : ℝ) (u₀ : ℝ → ℝ) (v : ℝ → ℝ → ℝ) :
    IsSublinearFujitaSupersol p T u₀ v ↔
      IsSublinearPDESupersolSlab p 0 T v ∧ ∀ x, u₀ x ≤ v x 0 := by rfl

/-- Classical subsolution to $[F(p)]$ on $\mathbb{R} \times [t_0, T]$ relative to a reference
profile $u$ at $t = t_0$, i.e. $\mathcal{N}(v) \le 0$ and $v(x, t_0) \le u(x, t_0)$. -/
def IsSublinearFujitaSubsolFrom (p t₀ T : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  IsSublinearPDESubsolSlab p t₀ T v ∧ ∀ x, v x t₀ ≤ u x t₀

theorem isSublinearFujitaSubsolFrom_def (p t₀ T : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsSublinearFujitaSubsolFrom p t₀ T u v ↔
      IsSublinearPDESubsolSlab p t₀ T v ∧ ∀ x, v x t₀ ≤ u x t₀ := by rfl

/-- Classical supersolution to $[F(p)]$ on $\mathbb{R} \times [t_0, T]$ relative to a reference
profile $u$ at $t = t_0$, i.e. $\mathcal{N}(v) \ge 0$ and $u(x, t_0) \le v(x, t_0)$. -/
def IsSublinearFujitaSupersolFrom (p t₀ T : ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  IsSublinearPDESupersolSlab p t₀ T v ∧ ∀ x, u x t₀ ≤ v x t₀

theorem isSublinearFujitaSupersolFrom_def (p t₀ T : ℝ) (u v : ℝ → ℝ → ℝ) :
    IsSublinearFujitaSupersolFrom p t₀ T u v ↔
      IsSublinearPDESupersolSlab p t₀ T v ∧ ∀ x, u x t₀ ≤ v x t₀ := by rfl

/-- Every classical slab solution to $[F(p)]$ is a subsolution on $\overline{D}_T$. -/
theorem IsSublinearFujitaSolSlab.toSubsol {p T : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsSublinearFujitaSolSlab p T u₀ u) : IsSublinearFujitaSubsol p T u₀ u :=
  ⟨⟨h.1, h.2.1, h.2.2.1, fun x t ht ↦ (h.2.2.2.2 x t ht).le⟩, fun x ↦ (h.2.2.2.1 x).le⟩

/-- Every classical slab solution to $[F(p)]$ is a supersolution on $\overline{D}_T$. -/
theorem IsSublinearFujitaSolSlab.toSupersol {p T : ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsSublinearFujitaSolSlab p T u₀ u) : IsSublinearFujitaSupersol p T u₀ u :=
  ⟨⟨h.1, h.2.1, h.2.2.1, fun x t ht ↦ (h.2.2.2.2 x t ht).ge⟩, fun x ↦ (h.2.2.2.1 x).ge⟩

/-- Global $C(\overline{D}_\infty) \cap C^{2,1}(D_\infty)$ regularity of the spatially homogeneous
state $(x, t) \mapsto u_h(t)$ for $p < 1$. -/
theorem isParabolicC21Global_homogeneousSublinearState {p : ℝ} (hp₁ : p < 1) :
    IsParabolicC21Global 0 (fun _ t ↦ homogeneousSublinearState p t) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hexp_pos : 0 < 1 / (1 - p) := one_div_pos.mpr h1p
  refine ⟨?_, fun _ _ ↦ contDiff_const,
    fun _ _ ht ↦ (hasDerivAt_homogeneousSublinearState hp₁ ht).differentiableAt, ?_, ?_, ?_⟩
  · have hc : Continuous fun q : ℝ × ℝ ↦ ((1 - p) * q.2) ^ (1 / (1 - p)) :=
      (continuous_const.mul continuous_snd).rpow_const fun _ ↦ Or.inr hexp_pos.le
    exact hc.continuousOn.congr fun q _ ↦ homogeneousSublinearState_def p q.2
  · simpa [deriv_const] using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) _)
  · simpa [deriv_const] using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) _)
  · have hc : ContinuousOn (fun q : ℝ × ℝ ↦ ((1 - p) * q.2) ^ (p / (1 - p)))
        (Set.univ ×ˢ Set.Ioi 0) :=
      (continuousOn_const.mul continuousOn_snd).rpow_const fun q hq ↦
        Or.inl (mul_pos h1p hq.2).ne'
    exact hc.congr fun q hq ↦ deriv_homogeneousSublinearState hp₁ hq.2

/-- For $p < 1$ and $t > 0$, the spatially homogeneous state $u_h(t)$ solves
$\mathcal{N}(u_h)(x, t) = 0$ identically. -/
theorem sublinearFujitaOp_homogeneousSublinearState {p : ℝ} (hp₁ : p < 1) (x : ℝ) {t : ℝ}
    (ht : 0 < t) :
    sublinearFujitaOp p (fun _ s ↦ homogeneousSublinearState p s) x t = 0 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hpos : 0 < homogeneousSublinearState p t := homogeneousSublinearState_pos hp₁ ht
  have hpow : sublinearReaction p (homogeneousSublinearState p t) =
      ((1 - p) * t) ^ (p / (1 - p)) := by
    rw [sublinearReaction_of_nonneg hpos.le, homogeneousSublinearState_def,
      ← Real.rpow_mul (mul_pos h1p ht).le, one_div_mul_eq_div]
  simp [sublinearFujitaOp, deriv_homogeneousSublinearState hp₁ ht, hpow]

/-- On every space-time slab $\mathbb{R} \times [t_0, T]$ with $0 \le t_0 < T$ and $p < 1$, the
spatially homogeneous state $u_h(t)$ is a PDE subsolution (in fact an exact solution). -/
theorem isSublinearPDESubsolSlab_homogeneousSublinearState {p t₀ T : ℝ} (hp₁ : p < 1)
    (ht₀ : 0 ≤ t₀) (hT : t₀ < T) :
    IsSublinearPDESubsolSlab p t₀ T (fun _ s ↦ homogeneousSublinearState p s) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  have hglob : IsParabolicC21Global t₀ (fun _ s ↦ homogeneousSublinearState p s) :=
    (isParabolicC21Global_homogeneousSublinearState hp₁).mono ht₀
  refine ⟨hglob.toSlab T |> fun _ ↦ hT, hglob.toSlab T, ?_, fun x t ht ↦ ?_⟩
  · refine ⟨homogeneousSublinearState p T, fun _ t ht ↦ ?_⟩
    have ht_nonneg : 0 ≤ t := ht₀.trans ht.1
    rw [abs_of_nonneg (homogeneousSublinearState_nonneg hp₁.le ht_nonneg),
      homogeneousSublinearState_def, homogeneousSublinearState_def]
    exact Real.rpow_le_rpow (mul_nonneg h1p.le ht_nonneg)
      (mul_le_mul_of_nonneg_left ht.2 h1p.le) (one_div_nonneg.mpr h1p.le)
  · rw [sublinearFujitaOpSlab_eq_of_global hglob x ht,
      sublinearFujitaOp_homogeneousSublinearState hp₁ x (ht₀.trans_lt ht.1)]

/-- Whole-line 1D parabolic maximum principle on $\mathbb{R} \times [t_0, T]$: if $w$ is continuous
and bounded above on $\mathbb{R} \times [t_0, T]$, $C^2$ in space and differentiable in time on
$\mathbb{R} \times (t_0, T)$ with $w_t - w_{xx} \le 0$, and $w(\cdot, t_0) \le 0$, then $w \le 0$
throughout $\mathbb{R} \times [t_0, T]$. -/
theorem le_zero_of_sub_heat_le_zero_slab {t₀ T : ℝ} (hT : t₀ < T) {w : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry w) (parabolicSlabClosed t₀ T))
    (hbdd : ∃ M : ℝ, ∀ x, ∀ t ∈ Set.Icc t₀ T, w x t ≤ M)
    (hx : ∀ t ∈ Set.Ioo t₀ T, ∀ x, ContDiffAt ℝ 2 (fun y ↦ w y t) x)
    (ht : ∀ t ∈ Set.Ioo t₀ T, ∀ x, DifferentiableAt ℝ (w x) t)
    (hpde : ∀ x, ∀ t ∈ Set.Ioo t₀ T, deriv (w x) t - deriv (deriv (fun y ↦ w y t)) x ≤ 0)
    (hinit : ∀ x, w x t₀ ≤ 0) :
    ∀ x, ∀ t ∈ Set.Icc t₀ T, w x t ≤ 0 := by
  set T' := T - t₀
  let u' : ℝ → ℝ → ℝ := fun s x ↦ w x (s + t₀)
  obtain ⟨M, hM⟩ := hbdd
  have hu'cont : ContinuousOn (Function.uncurry u') (Icc 0 T' ×ˢ univ) :=
    hcont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (p.2, p.1 + t₀)).continuousOn
      fun p hp ↦ mem_parabolicSlabClosed.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
  have hbdd' : BddAbove (Function.uncurry (u' - 0) '' (Icc 0 T' ×ˢ univ)) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨⟨s, x⟩, hs, rfl⟩
    simpa [u'] using hM x (s + t₀) ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  have hmp := le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ 1) (b := 0) (c := 0) (u := u') (v := 0) (T := T')
    (Lam := 1) (β := 0) (γ := 0)
    (fun _ _ _ ↦ zero_le_one) (fun _ _ x ↦ by nlinarith [sq_nonneg x])
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ le_rfl) hu'cont continuousOn_const hbdd'
    (fun s hs x ↦ hx (s + t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x)
    (fun _ _ _ ↦ contDiffAt_const)
    (fun s hs x ↦ (ht (s + t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x).comp s
      (differentiableAt_id.add_const t₀))
    (fun _ _ _ ↦ differentiableAt_const 0)
    (fun s hs x ↦ by
      have hd : deriv (fun r ↦ w x (r + t₀)) s = deriv (w x) (s + t₀) :=
        deriv_comp_add_const (w x) t₀ s
      simpa [u', hd] using hpde x (s + t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (fun x ↦ by simpa [u'] using hinit x)
  intro x t ht_mem
  have hcw : ContinuousWithinAt (w x) (Ioo t₀ T) t :=
    ((hcont.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ mem_parabolicSlabClosed.mpr hs) t ht_mem).mono Ioo_subset_Icc_self
  refine hcw.closure_le (by rw [closure_Ioo hT.ne]; exact ht_mem) continuousWithinAt_const
    fun s hs ↦ ?_
  have hsub := hmp (t := s - t₀) ⟨(sub_pos.mpr hs.1).le, (sub_lt_sub_right hs.2 t₀).le⟩ x
  simpa [u', sub_add_cancel] using hsub

end PDEPredicates

end Papers.arxiv_2411_07437

end
