module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello,
   "Polynomial-free unisolvence of polyharmonic splines with odd exponent by random sampling",
   arXiv:2401.13322, https://arxiv.org/abs/2401.13322. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Geometry.Manifold.Connected

/-!
# Analyticity, Singularity, Linear Independence, and Zero Sets of Polyharmonic Kernels

This module establishes the real-analytic and measure-theoretic ingredients for the
polynomial-free unisolvence proof in Sommariva--Vianello:

1. **Off-diagonal analyticity and squared-kernel regularity**: off the diagonal $x \ne y$,
   $z \mapsto \|z - y\|$ and $z \mapsto \Phi_\ell(z, y)$ are real-analytic in any real inner
   product space, while $(z \mapsto \Phi_{2k+1}(z, y)^2)$ is real-analytic everywhere (including at
   $z = y$), being a polynomial in the squared norm.
2. **One-dimensional odd-power singularity**: no nontrivial locally real-analytic multiple
   $\alpha(t) |t|^{2k+1}$ is real-analytic at $0$; consequently, $z \mapsto \Phi_{2k+1}(z, y)$ is
   not real-analytic at $z = y$ when the ambient space is nontrivial.
3. **Linear independence on open sets**: odd-order polyharmonic kernel translates
   $\{x \mapsto \Phi_{2k+1}(x, c_j)\}$ restricted to an open set $\Omega$ containing the centers
   are linearly independent over $\mathbb{R}$ if and only if the centers $c_j$ are distinct.
4. **Punctured domains and Mityagin zero-set corollary**: deleting a finite set $S$ from an open
   preconnected subset $\Omega \subseteq \mathbb{R}^d$ ($d \ge 2$) preserves preconnectedness,
   non-identically-zero continuous functions on $\Omega$ remain non-vanishing on
   $\Omega \setminus S$, and continuous functions on $\Omega$ that are real-analytic on
   $\Omega \setminus S$ and not identically zero have zero sets of Lebesgue measure zero.

## Main declarations

* `Papers.arxiv_2401_13322.analyticAt_norm_sub`,
  `Papers.arxiv_2401_13322.analyticAt_polyharmonicKernel`,
  `Papers.arxiv_2401_13322.analyticOnNhd_polyharmonicKernel`,
  `Papers.arxiv_2401_13322.analyticAt_sq_polyharmonicKernel_odd`.
* `Papers.arxiv_2401_13322.not_analyticAt_mul_abs_pow_odd`,
  `Papers.arxiv_2401_13322.not_analyticAt_polyharmonicKernel_self`.
* `Papers.arxiv_2401_13322.linearIndependent_polyharmonicKernel_of_injective`,
  `Papers.arxiv_2401_13322.linearIndependent_polyharmonicKernel_iff_injective`,
  `Papers.arxiv_2401_13322.exists_mem_sum_mul_polyharmonicKernel_ne_zero`.
* `Papers.arxiv_2401_13322.isPreconnected_sdiff_finite`,
  `Papers.arxiv_2401_13322.exists_mem_sdiff_ne_zero_of_continuousOn`,
  `Papers.arxiv_2401_13322.volume_zeroLocus_eq_zero_of_continuousOn_analyticOnNhd`.

## Source correspondence

Corresponds to `main_arxiv.tex` (Section 1, Introduction and
Proof of the main theorem):
* Off-diagonal real-analyticity of $\phi(\|x - \overline{x}\|_2)$ and global analyticity of
  $\phi_{n-1}^2$: `analyticAt_norm_sub`, `analyticAt_polyharmonicKernel`,
  `analyticOnNhd_polyharmonicKernel`, `analyticAt_sq_polyharmonicKernel_odd`.
* Linear independence of $\{\phi_j\}$ on $\Omega$ iff centers are distinct:
  `linearIndependent_polyharmonicKernel_of_injective`,
  `linearIndependent_polyharmonicKernel_iff_injective`,
  `exists_mem_sum_mul_polyharmonicKernel_ne_zero`.
* Singularity of $\alpha(t)|t|^\nu$ and $A\phi_{n-1}$ at $x_{n-1}$:
  `not_analyticAt_mul_abs_pow_odd`, `not_analyticAt_polyharmonicKernel_self`.
* Connectedness of punctured open sets and Mityagin null-set corollary:
  `isPreconnected_sdiff_finite`, `exists_mem_sdiff_ne_zero_of_continuousOn`,
  `volume_zeroLocus_eq_zero_of_continuousOn_analyticOnNhd`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2401_13322

/-! ### 1. Off-Diagonal Analyticity and Squared-Kernel Regularity -/

section OffDiagonalAnalytic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Off the center $y$, the Euclidean norm function $z \mapsto \|z - y\|$ is real-analytic at
every $x \ne y$ in a real inner product space. -/
theorem analyticAt_norm_sub {x y : E} (hxy : x ≠ y) :
    AnalyticAt ℝ (fun z ↦ ‖z - y‖) x := by
  have hsub : AnalyticAt ℝ (fun z : E ↦ z - y) x := analyticAt_id.sub analyticAt_const
  have hinner : AnalyticAt ℝ (fun z : E ↦ ⟪z - y, z - y⟫_ℝ) x :=
    ((innerSL ℝ (E := E)).analyticAt_bilinear (x - y, x - y)).comp_of_eq (hsub.prod hsub) rfl
  have hc : 0 < ⟪x - y, x - y⟫_ℝ := real_inner_self_pos.mpr (sub_ne_zero.mpr hxy)
  have hsqrt : AnalyticAt ℝ Real.sqrt ⟪x - y, x - y⟫_ℝ :=
    (((analyticAt_log hc).mul (analyticAt_const (v := (1 / 2 : ℝ)))).rexp').congr <| by
      filter_upwards [Ioi_mem_nhds hc] with s hs
      dsimp only [Pi.mul_apply]
      rw [← Real.rpow_def_of_pos hs, ← Real.sqrt_eq_rpow]
  refine (hsqrt.comp_of_eq hinner rfl).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  change Real.sqrt ⟪z - y, z - y⟫_ℝ = ‖z - y‖
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- For every order $\ell \in \mathbb{N}$ (odd or even), the polyharmonic kernel
$z \mapsto \Phi_\ell(z, y)$ is real-analytic at every off-diagonal point $x \ne y$. -/
theorem analyticAt_polyharmonicKernel (ℓ : ℕ) {x y : E} (hxy : x ≠ y) :
    AnalyticAt ℝ (fun z ↦ RadialBasis.polyharmonicKernel ℓ z y) x := by
  have hnorm : AnalyticAt ℝ (fun z ↦ ‖z - y‖) x := analyticAt_norm_sub hxy
  rcases Nat.even_or_odd ℓ with hev | hodd
  · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    refine ((hnorm.pow ℓ).mul ((analyticAt_log hpos).comp_of_eq hnorm rfl)).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
    rw [RadialBasis.polyharmonicKernel_def, RadialBasis.polyharmonicProfile_of_even hev]
  · refine (hnorm.pow ℓ).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.pow_apply]
    rw [RadialBasis.polyharmonicKernel_def, RadialBasis.polyharmonicProfile_of_odd hodd]

/-- For every order $\ell \in \mathbb{N}$ and center $y \notin U$, the polyharmonic kernel
$z \mapsto \Phi_\ell(z, y)$ is real-analytic on $U$. -/
theorem analyticOnNhd_polyharmonicKernel (ℓ : ℕ) (y : E) {U : Set E} (hy : y ∉ U) :
    AnalyticOnNhd ℝ (fun z ↦ RadialBasis.polyharmonicKernel ℓ z y) U :=
  fun _ hx ↦ analyticAt_polyharmonicKernel ℓ (fun hxy ↦ hy (hxy ▸ hx))

/-- For any odd order $2k + 1$, the squared polyharmonic kernel
$z \mapsto \Phi_{2k+1}(z, y)^2 = \|z - y\|^{2(2k+1)}$ is real-analytic everywhere, including at the
center $z = y$. -/
theorem analyticAt_sq_polyharmonicKernel_odd (k : ℕ) (x y : E) :
    AnalyticAt ℝ (fun z ↦ (RadialBasis.polyharmonicKernel (2 * k + 1) z y) ^ 2) x := by
  have hsub : AnalyticAt ℝ (fun z : E ↦ z - y) x := analyticAt_id.sub analyticAt_const
  have hinner : AnalyticAt ℝ (fun z : E ↦ ⟪z - y, z - y⟫_ℝ) x :=
    ((innerSL ℝ (E := E)).analyticAt_bilinear (x - y, x - y)).comp_of_eq (hsub.prod hsub) rfl
  refine (hinner.pow (2 * k + 1)).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.pow_apply]
  rw [real_inner_self_eq_norm_sq, RadialBasis.polyharmonicKernel_def,
    RadialBasis.polyharmonicProfile_of_odd ⟨k, rfl⟩, pow_right_comm]

end OffDiagonalAnalytic

/-! ### 2. One-Dimensional Odd-Power Singularity -/

section OddPowerSingularity

/-- If $\alpha$ is real-analytic on `Metric.ball 0 r` ($r > 0$) and does not vanish identically
there, then $t \mapsto \alpha(t) |t|^{2k+1}$ is not real-analytic at $0$. -/
theorem not_analyticAt_mul_abs_pow_odd {α : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hα : AnalyticOnNhd ℝ α (Metric.ball 0 r)) (hne : ∃ t ∈ Metric.ball 0 r, α t ≠ 0) (k : ℕ) :
    ¬ AnalyticAt ℝ (fun t ↦ α t * |t| ^ (2 * k + 1)) 0 := by
  intro hg
  let g : ℝ → ℝ := fun t ↦ α t * |t| ^ (2 * k + 1)
  let h : ℝ → ℝ := fun t ↦ α t * t ^ (2 * k + 1)
  have hh_on : AnalyticOnNhd ℝ h (Metric.ball 0 r) :=
    fun t ht ↦ (hα t ht).mul (analyticAt_id.pow (2 * k + 1))
  obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℝ g) 0 hg
  let δ : ℝ := min ε r
  have hδ : 0 < δ := lt_min hε hr
  have hg_δ : AnalyticOnNhd ℝ g (Metric.ball 0 δ) :=
    fun t ht ↦ hε_sub (Metric.ball_subset_ball (min_le_left ε r) ht)
  have hh_δ : AnalyticOnNhd ℝ h (Metric.ball 0 δ) :=
    hh_on.mono (Metric.ball_subset_ball (min_le_right ε r))
  have hsub_zero : EqOn (g - h) 0 (Metric.ball 0 δ) := by
    refine (hg_δ.sub hh_δ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℝ) δ).isPreconnected
      (show δ / 2 ∈ Metric.ball (0 : ℝ) δ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ) ?_
    filter_upwards [isOpen_Ioo.mem_nhds ⟨half_pos hδ, half_lt_self hδ⟩] with t ht
    simp [g, h, abs_of_pos ht.1]
  have hadd_zero : EqOn (g + h) 0 (Metric.ball 0 δ) := by
    refine (hg_δ.add hh_δ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℝ) δ).isPreconnected
      (show -(δ / 2) ∈ Metric.ball (0 : ℝ) δ by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]
        exact half_lt_self hδ) ?_
    have hIoo : Set.Ioo (-δ) 0 ∈ 𝓝 (-(δ / 2)) :=
      isOpen_Ioo.mem_nhds ⟨neg_lt_neg (half_lt_self hδ), neg_lt_zero.mpr (half_pos hδ)⟩
    filter_upwards [hIoo] with t ht
    have hodd : (-t) ^ (2 * k + 1) = -(t ^ (2 * k + 1)) := Odd.neg_pow ⟨k, rfl⟩ t
    simp [g, h, abs_of_neg ht.2, hodd]
  have hh_ev : h =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    have h1 : g t - h t = 0 := hsub_zero ht
    have h2 : g t + h t = 0 := hadd_zero ht
    change h t = 0
    linarith
  have hh_zero : EqOn h 0 (Metric.ball 0 r) :=
    hh_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℝ) r).isPreconnected
      (Metric.mem_ball_self hr) hh_ev
  have hα_ne_zero : ∀ t ∈ Metric.ball 0 r, t ≠ 0 → α t = 0 := fun t ht htnz ↦
    (mul_eq_zero.mp (hh_zero ht)).resolve_right (pow_ne_zero _ htnz)
  obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ := hne
  by_cases ht₀_z : t₀ = 0
  · subst ht₀_z
    have hcont : ContinuousAt α 0 := (hα 0 (Metric.mem_ball_self hr)).continuousAt
    have hev : {t : ℝ | α t ≠ 0 ∧ t ∈ Metric.ball 0 r} ∈ 𝓝 (0 : ℝ) :=
      Filter.inter_mem (hcont.eventually_ne ht₀_ne) (Metric.ball_mem_nhds 0 hr)
    obtain ⟨η, hη, hη_sub⟩ := Metric.mem_nhds_iff.mp hev
    have ht₁_mem : η / 2 ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hη)]
      exact half_lt_self hη
    have ht₁ := hη_sub ht₁_mem
    exact ht₁.1 (hα_ne_zero (η / 2) ht₁.2 (half_pos hη).ne')
  · exact ht₀_ne (hα_ne_zero t₀ ht₀_mem ht₀_z)

/-- In a nontrivial real inner product space, the odd-order polyharmonic kernel
$z \mapsto \Phi_{2k+1}(z, y)$ is not real-analytic at its own center $y$. -/
theorem not_analyticAt_polyharmonicKernel_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] (k : ℕ) (y : E) :
    ¬ AnalyticAt ℝ (fun z ↦ RadialBasis.polyharmonicKernel (2 * k + 1) z y) y := by
  intro hf
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
  let γ : ℝ → E := fun t ↦ y + t • u
  have hγ : AnalyticAt ℝ γ 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hcomp : AnalyticAt ℝ (fun t : ℝ ↦ (1 : ℝ) * |t| ^ (2 * k + 1)) 0 := by
    refine (hf.comp_of_eq hγ (by simp [γ])).congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_def, γ]
    rw [RadialBasis.polyharmonicKernel_def, RadialBasis.polyharmonicProfile_of_odd ⟨k, rfl⟩,
      add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hu, mul_one, one_mul]
  exact not_analyticAt_mul_abs_pow_odd zero_lt_one (fun _ _ ↦ analyticAt_const)
    ⟨0, Metric.mem_ball_self zero_lt_one, one_ne_zero⟩ k hcomp

end OddPowerSingularity

/-! ### 3. Linear Independence on Open Sets -/

section LinearIndependence

variable {E : Type*} [Nontrivial E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Odd-order polyharmonic kernel translates with pairwise distinct centers in an open set $\Omega$
are linearly independent on $\Omega$. -/
theorem linearIndependent_polyharmonicKernel_of_injective {Ω : Set E} (hΩ : IsOpen Ω)
    {m : ℕ} {c : Fin m → E} (hc_mem : ∀ j, c j ∈ Ω) (hc_inj : Function.Injective c) (k : ℕ) :
    LinearIndependent ℝ
      (fun j : Fin m ↦
        Ω.domRestrict (fun x ↦ RadialBasis.polyharmonicKernel (2 * k + 1) x (c j))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  by_contra hai
  have hsum_zero : ∀ x ∈ Ω,
      ∑ j : Fin m, a j * RadialBasis.polyharmonicKernel (2 * k + 1) x (c j) = 0 := by
    intro x hx
    have hx_eval := congrFun ha ⟨x, hx⟩
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.domRestrict_apply] using hx_eval
  let rhs : E → ℝ := fun x ↦
    (a i)⁻¹ * -(∑ j ∈ Finset.univ.erase i,
      a j * RadialBasis.polyharmonicKernel (2 * k + 1) x (c j))
  have hrhs_an : AnalyticAt ℝ rhs (c i) := by
    refine analyticAt_const.mul (Finset.analyticAt_fun_sum (Finset.univ.erase i) fun j hj ↦ ?_).neg
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    exact analyticAt_const.mul (analyticAt_polyharmonicKernel (2 * k + 1) (hc_inj.ne hji.symm))
  have hev : rhs =ᶠ[𝓝 (c i)] fun x ↦ RadialBasis.polyharmonicKernel (2 * k + 1) x (c i) := by
    filter_upwards [hΩ.mem_nhds (hc_mem i)] with x hx
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j : Fin m ↦ a j * RadialBasis.polyharmonicKernel (2 * k + 1) x (c j))
      (Finset.mem_univ i)
    rw [hsum_zero x hx] at hsplit
    have hmul : a i * RadialBasis.polyharmonicKernel (2 * k + 1) x (c i) =
        -(∑ j ∈ Finset.univ.erase i,
          a j * RadialBasis.polyharmonicKernel (2 * k + 1) x (c j)) :=
      eq_neg_of_add_eq_zero_left hsplit
    dsimp only [rhs]
    rw [← hmul, inv_mul_cancel_left₀ hai]
  exact not_analyticAt_polyharmonicKernel_self k (c i) (hrhs_an.congr hev)

/-- Odd-order polyharmonic kernel translates with centers in an open set $\Omega$ are linearly
independent on $\Omega$ if and only if the center map is injective. -/
theorem linearIndependent_polyharmonicKernel_iff_injective {Ω : Set E} (hΩ : IsOpen Ω)
    {m : ℕ} {c : Fin m → E} (hc_mem : ∀ j, c j ∈ Ω) (k : ℕ) :
    LinearIndependent ℝ
      (fun j : Fin m ↦
        Ω.domRestrict (fun x ↦ RadialBasis.polyharmonicKernel (2 * k + 1) x (c j))) ↔
      Function.Injective c := by
  refine ⟨fun hli i j hij ↦ ?_, fun hc_inj ↦
    linearIndependent_polyharmonicKernel_of_injective hΩ hc_mem hc_inj k⟩
  have heq : Ω.domRestrict (fun x ↦ RadialBasis.polyharmonicKernel (2 * k + 1) x (c i)) =
      Ω.domRestrict (fun x ↦ RadialBasis.polyharmonicKernel (2 * k + 1) x (c j)) := by
    rw [hij]
  exact hli.injective heq

/-- Any nonzero linear combination of odd-order polyharmonic kernel translates with pairwise
distinct centers in an open set $\Omega$ attains a nonzero value at some point of $\Omega$. -/
theorem exists_mem_sum_mul_polyharmonicKernel_ne_zero {Ω : Set E} (hΩ : IsOpen Ω)
    {m : ℕ} {c : Fin m → E} (hc_mem : ∀ j, c j ∈ Ω) (hc_inj : Function.Injective c)
    (k : ℕ) {a : Fin m → ℝ} (ha : a ≠ 0) :
    ∃ x ∈ Ω, (∑ j : Fin m, a j * RadialBasis.polyharmonicKernel (2 * k + 1) x (c j)) ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have hsum_zero :
      ∑ j : Fin m,
        a j • Ω.domRestrict (fun x ↦ RadialBasis.polyharmonicKernel (2 * k + 1) x (c j)) = 0 := by
    ext ⟨x, hx⟩
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Set.domRestrict_apply] using hzero x hx
  have hli := linearIndependent_polyharmonicKernel_of_injective hΩ hc_mem hc_inj k
  exact ha (funext (Fintype.linearIndependent_iff.mp hli a hsum_zero))

end LinearIndependence

/-! ### 4. Punctured Domain Connectedness, Density, and Mityagin Zero-Set Corollary -/

section PuncturedZeroSet

/-- Deleting a finite set $S$ from an open preconnected subset $\Omega \subseteq \mathbb{R}^d$
($d \ge 2$) preserves preconnectedness. -/
theorem isPreconnected_sdiff_finite {d : ℕ} (hd : 2 ≤ d)
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsPreconnected Ω) (hS : S.Finite) :
    IsPreconnected (Ω \ S) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < d)
  exact TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank hrank hΩ_open hΩ_conn
    hS.isClosed hS.isDiscrete

/-- A continuous function on an open subset $\Omega \subseteq \mathbb{R}^d$ ($d \ge 2$) that does
not vanish identically on $\Omega$ cannot vanish identically on $\Omega \setminus S$ for any finite
set $S$. -/
theorem exists_mem_sdiff_ne_zero_of_continuousOn {d : ℕ} (hd : 2 ≤ d)
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hS : S.Finite)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ContinuousOn f Ω)
    (hf_ne : ∃ x ∈ Ω, f x ≠ 0) :
    ∃ x ∈ Ω \ S, f x ≠ 0 := by
  obtain ⟨x₀, hx₀Ω, hfx₀⟩ := hf_ne
  let U : Set (EuclideanSpace ℝ (Fin d)) := Ω ∩ f ⁻¹' ({0}ᶜ)
  have hU_open : IsOpen U := hf_cont.isOpen_inter_preimage hΩ_open isOpen_compl_singleton
  have hx₀U : x₀ ∈ U := ⟨hx₀Ω, by simpa using hfx₀⟩
  have hfin_ne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hne_bot : NeBot (𝓝[≠] x₀) := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin d)) x₀
  have hU_inf : U.Infinite := infinite_of_mem_nhds x₀ (hU_open.mem_nhds hx₀U)
  obtain ⟨x, hxU, hxS⟩ := (hU_inf.sdiff hS).nonempty
  exact ⟨x, ⟨hxU.1, hxS⟩, by simpa using hxU.2⟩

/-- If $f$ is continuous on an open preconnected subset $\Omega \subseteq \mathbb{R}^d$ ($d \ge 2$),
real-analytic on $\Omega \setminus S$ for a finite set $S$, and not identically zero on $\Omega$,
then its zero locus $\{x \in \Omega \mid f(x) = 0\}$ has Lebesgue measure zero. -/
theorem volume_zeroLocus_eq_zero_of_continuousOn_analyticOnNhd {d : ℕ} (hd : 2 ≤ d)
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsPreconnected Ω) (hS : S.Finite) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ContinuousOn f Ω) (hf_an : AnalyticOnNhd ℝ f (Ω \ S))
    (hf_ne : ∃ x ∈ Ω, f x ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {x ∈ Ω | f x = 0} = 0 := by
  have hfin_ne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hsub : {x ∈ Ω | f x = 0} ⊆ S ∪ {x ∈ Ω \ S | f x = 0} := by
    intro x ⟨hxΩ, hfx⟩
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · exact Or.inr ⟨⟨hxΩ, hxS⟩, hfx⟩
  have hS_null : (volume : Measure (EuclideanSpace ℝ (Fin d))) S = 0 :=
    hS.countable.measure_zero volume
  have hAn_null : (volume : Measure (EuclideanSpace ℝ (Fin d))) {x ∈ Ω \ S | f x = 0} = 0 :=
    hf_an.measure_setOf_eq_zero (isPreconnected_sdiff_finite hd hΩ_open hΩ_conn hS)
      (exists_mem_sdiff_ne_zero_of_continuousOn hd hΩ_open hS hf_cont hf_ne)
  exact measure_mono_null hsub (measure_union_null hS_null hAn_null)

end PuncturedZeroSet

end Papers.arxiv_2401_13322
