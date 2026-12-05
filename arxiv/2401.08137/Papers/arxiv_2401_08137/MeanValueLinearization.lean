module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.CyclicVectorFields
public import Papers.arxiv_2401_08137.TwoPositiveMatrices

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact

/-!
# Mean-Value Linearization on Convex Domains

This module develops the averaged Jacobian linearization `\eqref{differe-equa}` (`main.tex`
L465–472) for differences of solutions of cyclic feedback ODEs on open convex domains
$\Omega \subseteq \mathbb{R}^n$:

1. **Averaged Jacobian matrix `avgJacobian`**:
   $\tilde{A}_{ij}(t) = \int_0^1 \frac{\partial f_i}{\partial x_j}(t, r x(t) + (1 - r) y(t))\,dr$,
   with continuity `continuous_avgJacobian` on `ℝ` and the fundamental mean-value difference ODE
   `hasDerivAt_sub_eq_avgJacobian_mulVec`.
2. **Strongly $2$-positive structure of `avgJacobian`**:
   for any reduced negative cyclic feedback field `IsSimpleCyclicFeedbackField Ω T (-1) f` and
   solutions staying in `Ω`, `avgJacobian f x y t` is strictly subdiagonal strongly `2`-positive
   (`isStrictPrevTwoPositiveMatrix_avgJacobian`, `isStronglyTwoPositiveMatrix_avgJacobian`).

## Main declarations

- `Papers.«arxiv-2401.08137».avgJacobian`,
  `Papers.«arxiv-2401.08137».continuous_avgJacobian`,
  `Papers.«arxiv-2401.08137».sub_eq_avgJacobian_mulVec_of_convex`,
  `Papers.«arxiv-2401.08137».hasDerivAt_sub_eq_avgJacobian_mulVec`.
- `Papers.«arxiv-2401.08137».isStrictPrevTwoPositiveMatrix_avgJacobian`,
  `Papers.«arxiv-2401.08137».isStronglyTwoPositiveMatrix_avgJacobian`,
  `Papers.«arxiv-2401.08137».isTwoPositiveMatrix_avgJacobian`.

## Source correspondence

Corresponds to `main.tex` (`\label{differe-equa}`, L465–472)
and the Corollary 3.2 / Section 4 linear-difference bridge.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Matrix Set Topology

section MeanValueLinearization

/-- Averaged Jacobian matrix along the segment joining `y t` to `x t`:
`avgJacobian f x y t i j = ∫ r in (0 : ℝ)..1, partialDeriv f t (r • x t + (1 - r) • y t) i j`. -/
noncomputable def avgJacobian {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (x y : ℝ → Fin n → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∫ r in (0 : ℝ)..1, partialDeriv f t (r • x t + (1 - r) • y t) i j

/-- Defining equality for `avgJacobian`. -/
theorem avgJacobian_def {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (x y : ℝ → Fin n → ℝ) (t : ℝ) :
    avgJacobian f x y t =
      Matrix.of fun i j ↦
        ∫ r in (0 : ℝ)..1, partialDeriv f t (r • x t + (1 - r) • y t) i j := (rfl)

@[simp, grind =]
theorem avgJacobian_apply {n : ℕ} (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (x y : ℝ → Fin n → ℝ) (t : ℝ) (i j : Fin n) :
    avgJacobian f x y t i j =
      ∫ r in (0 : ℝ)..1, partialDeriv f t (r • x t + (1 - r) • y t) i j := (rfl)

private lemma partialDeriv_eq_uncurry_fderiv {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω))
    (t : ℝ) {x : Fin n → ℝ} (hx : x ∈ Ω) (i j : Fin n) :
    partialDeriv f t x i j =
      fderiv ℝ (Function.uncurry f) (t, x) (0, Pi.single j 1) i := by
  have hopen : IsOpen (Set.univ ×ˢ Ω) := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod hΩ
  have hmem : (t, x) ∈ Set.univ ×ˢ Ω := ⟨Set.mem_univ t, hx⟩
  have hfd_prod : HasFDerivAt (Function.uncurry f)
      (fderiv ℝ (Function.uncurry f) (t, x)) (t, x) :=
    ((hf.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hmem)).hasFDerivAt
  have hinj : HasFDerivAt (fun z : Fin n → ℝ ↦ (t, z))
      (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hslice : HasFDerivAt (f t)
      ((fderiv ℝ (Function.uncurry f) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) x :=
    hfd_prod.comp x hinj
  rw [hasFDerivAt_partialDeriv hslice i j]
  rfl

private lemma continuousOn_partialDeriv {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω)) (i j : Fin n) :
    ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ partialDeriv f p.1 p.2 i j) (Set.univ ×ˢ Ω) := by
  have hopen : IsOpen (Set.univ ×ˢ Ω) := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod hΩ
  have hcont_fderiv : ContinuousOn (fderiv ℝ (Function.uncurry f)) (Set.univ ×ˢ Ω) := by
    have h1 := hf.continuousOn_fderivWithin hopen.uniqueDiffOn le_rfl
    refine h1.congr fun p hp ↦ ?_
    exact (fderivWithin_of_isOpen (𝕜 := ℝ) hopen hp).symm
  have hcont_eval : ContinuousOn
      (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (Function.uncurry f) p (0, Pi.single j 1) i)
      (Set.univ ×ˢ Ω) := by
    have h1 : ContinuousOn
        (fun p : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (Function.uncurry f) p (0, Pi.single j 1))
        (Set.univ ×ˢ Ω) := by
      let v : ℝ × (Fin n → ℝ) := (0, Pi.single j 1)
      let ev := ContinuousLinearMap.apply ℝ (Fin n → ℝ) v
      exact ev.continuous.comp_continuousOn hcont_fderiv
    exact (continuous_apply i).comp_continuousOn h1
  refine hcont_eval.congr fun p hp ↦ ?_
  exact partialDeriv_eq_uncurry_fderiv hΩ hf p.1 hp.2 i j

private lemma convex_combo_mem {n : ℕ} {Ω : Set (Fin n → ℝ)} (hΩ_conv : Convex ℝ Ω)
    {u v : Fin n → ℝ} (hu : u ∈ Ω) (hv : v ∈ Ω) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    r • u + (1 - r) • v ∈ Ω :=
  hΩ_conv hu hv hr.1 (sub_nonneg.mpr hr.2) (by ring)

/-- Continuity of the averaged Jacobian `t ↦ avgJacobian f x y t` on `ℝ` for continuous curves
`x, y : ℝ → Fin n → ℝ` staying in an open convex domain `Ω` on which `f` is `C¹`. -/
theorem continuous_avgJacobian {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω))
    {x y : ℝ → Fin n → ℝ} (hx_cont : Continuous x) (hy_cont : Continuous y)
    (hx_mem : ∀ t, x t ∈ Ω) (hy_mem : ∀ t, y t ∈ Ω) :
    Continuous (avgJacobian f x y) := by
  change Continuous (fun t (i j : Fin n) ↦ avgJacobian f x y t i j)
  rw [continuous_pi_iff]
  intro i
  rw [continuous_pi_iff]
  intro j
  have hpd_cont := continuousOn_partialDeriv hΩ_open hf i j
  let g : ℝ × ℝ → ℝ := fun p ↦
    partialDeriv f p.1 (p.2 • x p.1 + (1 - p.2) • y p.1) i j
  have hg_cont : ContinuousOn g (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    let φ : ℝ × ℝ → ℝ × (Fin n → ℝ) := fun p ↦ (p.1, p.2 • x p.1 + (1 - p.2) • y p.1)
    have hφ_cont : Continuous φ := by
      refine continuous_fst.prodMk ?_
      exact (continuous_snd.smul (hx_cont.comp continuous_fst)).add
        ((continuous_const.sub continuous_snd).smul (hy_cont.comp continuous_fst))
    have hφ_maps : MapsTo φ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) (Set.univ ×ˢ Ω) := by
      rintro ⟨t, r⟩ ⟨_, hr⟩
      exact ⟨Set.mem_univ t, convex_combo_mem hΩ_conv (hx_mem t) (hy_mem t) hr⟩
    exact hpd_cont.comp hφ_cont.continuousOn hφ_maps
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcomp_t : IsCompact (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hsub : Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 :=
    Set.prod_mono (Set.subset_univ _) subset_rfl
  have hunif : UniformContinuousOn g (Set.Icc (t₀ - 1) (t₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    hcomp_t.uniformContinuousOn_of_continuous (hg_cont.mono hsub)
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun t ht ↦ ?_⟩
  have ht_dist : |t - t₀| < min δ 1 := by simpa [Real.dist_eq] using ht
  have ht_Icc : t ∈ Set.Icc (t₀ - 1) (t₀ + 1) := by
    have hlt1 : |t - t₀| < 1 := lt_of_lt_of_le ht_dist (min_le_right _ _)
    rw [abs_lt] at hlt1
    constructor <;> linarith
  have ht₀_Icc : t₀ ∈ Set.Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith, by linarith⟩
  have hcont_t : ContinuousOn (fun r ↦ g (t, r)) (Set.Icc 0 1) :=
    hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr ↦ ⟨Set.mem_univ t, hr⟩)
  have hcont_t₀ : ContinuousOn (fun r ↦ g (t₀, r)) (Set.Icc 0 1) :=
    hg_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr ↦ ⟨Set.mem_univ t₀, hr⟩)
  have hint_t : IntervalIntegrable (fun r ↦ g (t, r)) MeasureTheory.volume 0 1 :=
    hcont_t.intervalIntegrable_of_Icc zero_le_one
  have hint_t₀ : IntervalIntegrable (fun r ↦ g (t₀, r)) MeasureTheory.volume 0 1 :=
    hcont_t₀.intervalIntegrable_of_Icc zero_le_one
  have hpt : ∀ r ∈ Set.Icc (0 : ℝ) 1, ‖g (t, r) - g (t₀, r)‖ ≤ ε / 2 := fun r hr ↦ by
    have hdist_pair : dist (t, r) (t₀, r) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact lt_of_lt_of_le ht (min_le_left _ _)
    have hlt := hδ (t, r) ⟨ht_Icc, hr⟩ (t₀, r) ⟨ht₀_Icc, hr⟩ hdist_pair
    rw [dist_eq_norm] at hlt
    exact hlt.le
  have hsub_eq : avgJacobian f x y t i j - avgJacobian f x y t₀ i j =
      ∫ r in (0 : ℝ)..1, (g (t, r) - g (t₀, r)) := by
    simp only [avgJacobian_apply]
    exact (intervalIntegral.integral_sub hint_t hint_t₀).symm
  have hbound : ‖∫ r in (0 : ℝ)..1, (g (t, r) - g (t₀, r))‖ ≤ (ε / 2) * |1 - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦
      hpt r (by simpa [Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using Set.Ioc_subset_Icc_self hr)
  rw [dist_eq_norm, hsub_eq]
  have hle : ‖∫ r in (0 : ℝ)..1, (g (t, r) - g (t₀, r))‖ ≤ ε / 2 := by
    simpa using hbound
  linarith

/-- Mean-value integral identity for a `C¹` function on an open convex domain:
`f t u - f t v = (avgJacobian f (fun _ ↦ u) (fun _ ↦ v) t).mulVec (u - v)`. -/
theorem sub_eq_avgJacobian_mulVec_of_convex {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω))
    (t : ℝ) {u v : Fin n → ℝ} (hu : u ∈ Ω) (hv : v ∈ Ω) :
    f t u - f t v = (avgJacobian f (fun _ ↦ u) (fun _ ↦ v) t).mulVec (u - v) := by
  ext i
  let γ : ℝ → Fin n → ℝ := fun r ↦ r • u + (1 - r) • v
  have hγ_deriv : ∀ r : ℝ, HasDerivAt γ (u - v) r := fun r ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • u) ((1 : ℝ) • u) r :=
      (hasDerivAt_id r).smul_const u
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) • v) ((-1 : ℝ) • v) r :=
      ((hasDerivAt_id r).const_sub 1).smul_const v
    exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg])
  have hcomp_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ f t (γ s) i)
        (∑ j : Fin n, partialDeriv f t (γ r) i j * (u j - v j)) r := fun r hr ↦ by
    have hr' : r ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hr
    have hγ_mem : γ r ∈ Ω := convex_combo_mem hΩ_conv hu hv hr'
    have hdiff : DifferentiableAt ℝ (f t) (γ r) :=
      differentiableAt_of_contDiffOn_uncurry hΩ_open hf t hγ_mem
    have hchain := (hdiff.hasFDerivAt.comp_hasDerivAt r (hγ_deriv r))
    let pi := ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i
    have hcoord := pi.hasFDerivAt.comp_hasDerivAt r hchain
    refine hcoord.congr_deriv ?_
    simpa [pi, Pi.sub_apply] using
      hasFDerivAt_apply_eq_sum_partialDeriv hdiff.hasFDerivAt (u - v) i
  have hint_j : ∀ j : Fin n,
      IntervalIntegrable (fun r ↦ partialDeriv f t (γ r) i j * (u j - v j))
        MeasureTheory.volume 0 1 := fun j ↦ by
    have hpd := continuousOn_partialDeriv hΩ_open hf i j
    have hγ_cont : Continuous (fun r : ℝ ↦ (t, γ r)) :=
      continuous_const.prodMk
        ((continuous_id.smul continuous_const).add
          ((continuous_const.sub continuous_id).smul continuous_const))
    have hmaps : MapsTo (fun r : ℝ ↦ (t, γ r)) (Set.Icc 0 1) (Set.univ ×ˢ Ω) :=
      fun r hr ↦ ⟨Set.mem_univ t, convex_combo_mem hΩ_conv hu hv hr⟩
    have hcont : ContinuousOn (fun r ↦ partialDeriv f t (γ r) i j * (u j - v j)) (Set.Icc 0 1) :=
      (hpd.comp hγ_cont.continuousOn hmaps).mul continuousOn_const
    exact hcont.intervalIntegrable_of_Icc zero_le_one
  have hint_sum : IntervalIntegrable
      (fun r ↦ ∑ j : Fin n, partialDeriv f t (γ r) i j * (u j - v j))
      MeasureTheory.volume 0 1 := by
    have heq : (fun r ↦ ∑ j : Fin n, partialDeriv f t (γ r) i j * (u j - v j)) =
        ∑ j : Fin n, fun r ↦ partialDeriv f t (γ r) i j * (u j - v j) := by
      ext r
      simp [Finset.sum_apply]
    rw [heq]
    exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_j j
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv hint_sum
  have hγ0 : γ 0 = v := by simp [γ]
  have hγ1 : γ 1 = u := by simp [γ]
  rw [hγ1, hγ0] at hftc
  rw [Pi.sub_apply, ← hftc,
    intervalIntegral.integral_finsetSum (fun j _ ↦ hint_j j)]
  simp only [Matrix.mulVec, dotProduct, avgJacobian_apply, Pi.sub_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact intervalIntegral.integral_mul_const (u j - v j) _

/-- **Mean-Value Linearization ODE Identity**: if `x, y : ℝ → Fin n → ℝ` stay in an open convex
domain `Ω` where `f` is `C¹`, and solve `x'(t) = f t (x t)` and `y'(t) = f t (y t)`, then the
difference curve `z(t) = x(t) - y(t)` solves `z'(t) = (avgJacobian f x y t).mulVec (z t)`. -/
theorem hasDerivAt_sub_eq_avgJacobian_mulVec {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω))
    {x y : ℝ → Fin n → ℝ} (t : ℝ)
    (hx_mem : x t ∈ Ω) (hy_mem : y t ∈ Ω)
    (hx : HasDerivAt x (f t (x t)) t) (hy : HasDerivAt y (f t (y t)) t) :
    HasDerivAt (fun s ↦ x s - y s) ((avgJacobian f x y t).mulVec (x t - y t)) t := by
  have hsub : HasDerivAt (fun s ↦ x s - y s) (f t (x t) - f t (y t)) t := hx.sub hy
  have hmv := sub_eq_avgJacobian_mulVec_of_convex hΩ_open hΩ_conv hf t hx_mem hy_mem
  have hmat : avgJacobian f (fun _ ↦ x t) (fun _ ↦ y t) t = avgJacobian f x y t := by
    ext i j
    rfl
  rw [hmat] at hmv
  exact hsub.congr_deriv hmv

/-- Off-tridiagonal entries of `avgJacobian f x y t` vanish when `f` is a reduced cyclic feedback
field. -/
theorem avgJacobian_zero_of_nonadj {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {T Δ : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    {x y : ℝ → Fin n → ℝ} (t : ℝ) (hx : x t ∈ Ω) (hy : y t ∈ Ω)
    {i j : Fin n} (hij : j ≠ i) (hprev : j ≠ ODE.cyclicPrev i) (hnext : j ≠ ODE.cyclicNext i) :
    avgJacobian f x y t i j = 0 := by
  rcases isCyclicFeedbackField_iff.mp (isSimpleCyclicFeedbackField_iff.mp hf).2 with
    ⟨_, _, hΩ_conv, _, _, _, _, hf_zero, _, _⟩
  rw [avgJacobian_apply]
  have h0 : Set.EqOn (fun r : ℝ ↦ partialDeriv f t (r • x t + (1 - r) • y t) i j)
      (fun _ ↦ 0) (Set.uIcc 0 1) := by
    intro r hr
    have hr' : r ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hr
    exact hf_zero t _ (convex_combo_mem hΩ_conv hx hy hr') i j hij hprev hnext
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

/-- Strict sign preservation of cyclic-predecessor entries of `avgJacobian` for any reduced cyclic
feedback field: `0 < simpleSign Δ i * avgJacobian f x y t i (cyclicPrev i)`. -/
theorem avgJacobian_prev_sign_pos {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {T Δ : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    {x y : ℝ → Fin n → ℝ} (t : ℝ) (hx : x t ∈ Ω) (hy : y t ∈ Ω) (i : Fin n) :
    0 < simpleSign Δ i * avgJacobian f x y t i (ODE.cyclicPrev i) := by
  rcases isCyclicFeedbackField_iff.mp (isSimpleCyclicFeedbackField_iff.mp hf).2 with
    ⟨_, hΩ_open, hΩ_conv, _, _, hf_c1, _, _, hf_prev, _⟩
  let g : ℝ → ℝ := fun r ↦
    simpleSign Δ i * partialDeriv f t (r • x t + (1 - r) • y t) i (ODE.cyclicPrev i)
  have hpd := continuousOn_partialDeriv hΩ_open hf_c1 i (ODE.cyclicPrev i)
  have hγ_cont : Continuous (fun r : ℝ ↦ (t, r • x t + (1 - r) • y t)) :=
    continuous_const.prodMk
      ((continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const))
  have hmaps : MapsTo (fun r : ℝ ↦ (t, r • x t + (1 - r) • y t)) (Set.Icc 0 1) (Set.univ ×ˢ Ω) :=
    fun r hr ↦ ⟨Set.mem_univ t, convex_combo_mem hΩ_conv hx hy hr⟩
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    continuousOn_const.mul (hpd.comp hγ_cont.continuousOn hmaps)
  have hg_pos : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 < g r := fun r hr ↦
    hf_prev t _ (convex_combo_mem hΩ_conv hx hy hr) i
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hg_cont
  have hmin_pos : 0 < g r₀ := hg_pos r₀ hr₀_mem
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ g r₀) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hint_g : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    hg_cont.intervalIntegrable_of_Icc zero_le_one
  have hle : (∫ _ in (0 : ℝ)..1, g r₀) ≤ ∫ r in (0 : ℝ)..1, g r :=
    intervalIntegral.integral_mono_on zero_le_one hint_const hint_g fun r hr ↦ hr₀_min hr
  have hconst_val : (∫ _ in (0 : ℝ)..1, g r₀) = g r₀ := by simp
  have hmul_eq : ∫ r in (0 : ℝ)..1, g r =
      simpleSign Δ i * avgJacobian f x y t i (ODE.cyclicPrev i) := by
    simp [g, avgJacobian_apply, intervalIntegral.integral_const_mul]
  linarith

/-- Nonnegativity preservation of cyclic-successor entries of `avgJacobian` for any reduced cyclic
feedback field: `0 ≤ simpleSign Δ (cyclicNext i) * avgJacobian f x y t i (cyclicNext i)`. -/
theorem avgJacobian_next_sign_nonneg {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {T Δ : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsSimpleCyclicFeedbackField Ω T Δ f)
    {x y : ℝ → Fin n → ℝ} (t : ℝ) (hx : x t ∈ Ω) (hy : y t ∈ Ω) (i : Fin n) :
    0 ≤ simpleSign Δ (ODE.cyclicNext i) * avgJacobian f x y t i (ODE.cyclicNext i) := by
  rcases isCyclicFeedbackField_iff.mp (isSimpleCyclicFeedbackField_iff.mp hf).2 with
    ⟨_, _, hΩ_conv, _, _, _, _, _, _, hf_next⟩
  rw [avgJacobian_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_nonneg zero_le_one fun r hr ↦ ?_
  exact hf_next t _ (convex_combo_mem hΩ_conv hx hy hr) i

/-- Every averaged Jacobian of a reduced negative cyclic feedback field (`Δ = -1`) is a strictly
subdiagonal `2`-positive matrix. -/
theorem isStrictPrevTwoPositiveMatrix_avgJacobian {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {T : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsSimpleCyclicFeedbackField Ω T (-1) f)
    {x y : ℝ → Fin n → ℝ} (t : ℝ) (hx : x t ∈ Ω) (hy : y t ∈ Ω) :
    IsStrictPrevTwoPositiveMatrix (avgJacobian f x y t) := by
  have hprev : ∀ i : Fin n, 0 < feedbackSign i * avgJacobian f x y t i (ODE.cyclicPrev i) := by
    intro i
    simpa [simpleSign_neg_one_eq_feedbackSign] using avgJacobian_prev_sign_pos hf t hx hy i
  have hnext : ∀ i : Fin n,
      0 ≤ feedbackSign (ODE.cyclicNext i) * avgJacobian f x y t i (ODE.cyclicNext i) := by
    intro i
    simpa [simpleSign_neg_one_eq_feedbackSign] using avgJacobian_next_sign_nonneg hf t hx hy i
  refine (isStrictPrevTwoPositiveMatrix_iff _).mpr
    ⟨(isTwoPositiveMatrix_iff _).mpr ⟨fun i j hij hp hn ↦
      avgJacobian_zero_of_nonadj hf t hx hy hij hp hn, fun i ↦ (hprev i).le, hnext⟩, hprev⟩

/-- Every averaged Jacobian of a reduced negative cyclic feedback field (`Δ = -1`) is strongly
`2`-positive. -/
theorem isStronglyTwoPositiveMatrix_avgJacobian {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {T : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsSimpleCyclicFeedbackField Ω T (-1) f)
    {x y : ℝ → Fin n → ℝ} (t : ℝ) (hx : x t ∈ Ω) (hy : y t ∈ Ω) :
    IsStronglyTwoPositiveMatrix (avgJacobian f x y t) :=
  (isStronglyTwoPositiveMatrix_iff_strict_prev_or_next _).mpr
    (Or.inl (isStrictPrevTwoPositiveMatrix_avgJacobian hf t hx hy))

/-- Every averaged Jacobian of a reduced negative cyclic feedback field (`Δ = -1`) is
`2`-positive. -/
theorem isTwoPositiveMatrix_avgJacobian {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {T : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsSimpleCyclicFeedbackField Ω T (-1) f)
    {x y : ℝ → Fin n → ℝ} (t : ℝ) (hx : x t ∈ Ω) (hy : y t ∈ Ω) :
    IsTwoPositiveMatrix (avgJacobian f x y t) :=
  (isStrictPrevTwoPositiveMatrix_avgJacobian hf t hx hy).toIsTwoPositiveMatrix

end MeanValueLinearization

end Papers.arxiv_2401_08137
