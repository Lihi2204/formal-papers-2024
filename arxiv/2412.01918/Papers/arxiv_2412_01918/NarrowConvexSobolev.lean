module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Jerome, "Linear Reduction and
   Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains",
   arXiv:2412.01918 (v1), https://arxiv.org/abs/2412.01918. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import PaperLib.Analysis.EllipticPDE.DirichletOperator
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import PaperLib.Analysis.EllipticBoundarySystems.SobolevEmbeddingTools
import PaperLib.Analysis.LipschitzMaxwellRegularity.ConvexDirichletShift
import PaperLib.Analysis.Sobolev.Duality.Riesz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Narrow Convex Domain Geometry, Sharp Poincaré, and Elliptic Regularity

This module formalizes the domain-geometry, Sobolev-embedding, and elliptic-regularity toolkit
from Section 3 of Joseph W. Jerome, *Linear Reduction and Homotopy Control for Steady
Drift-Diffusion Systems in Narrow Convex Domains*:

* `HasDomainWidth`: the narrow-slab width condition (`Remark 3.1`, Leoni p. 359), requiring
  `0 < d` and a unit normal `ν` such that `⟪x, ν⟫_ℝ ∈ [a, a + d]` for all `x ∈ Ω`.
* `poincare_l2_le_width_div_sqrt_two`: the sharp $L^2$ Poincaré inequality on $H^1_0(\Omega)$ for a
  domain of width $d$, namely $\|u\|_{L^2(\Omega)} \le (d / \sqrt{2}) \|\nabla u\|_{L^2(\Omega)}$,
  obtained by orthogonal rotation of $\nu$ to $e_0$, Fubini slicing, and the one-dimensional
  Cauchy–Schwarz bound $\int_a^{a+d} |g(t)|^2\,dt \le \frac{d^2}{2} \int_a^{a+d} |g'(t)|^2\,dt$.
* `exists_isLipschitzDomainWith_of_convex`, `exists_h1_l6_bound`, `exists_h1_l4_bound`,
  `exists_h10_l6_bound`, `exists_h10_l4_bound`, `exists_h2_linfty_bound`: uniform Lipschitz
  regularity of bounded open convex domains in $\mathbb{R}^N$ and the resulting embeddings
  $H^1(\Omega) \hookrightarrow L^6(\Omega) \cap L^4(\Omega)$,
  $H^1_0(\Omega) \hookrightarrow L^6(\Omega) \cap L^4(\Omega)$, and
  $W^{2,2}(\Omega) \hookrightarrow L^\infty(\Omega)$ for $N \in \{2, 3\}$.
* `exists_convex_dirichlet_poisson_h2`: Grisvard's global $W^{2,2}(\Omega) \cap H^1_0(\Omega)$
  existence, uniqueness, and a priori estimate $\|u\|_{W^{2,2}(\Omega)} \le C_{\mathrm{reg}}
  \|f\|_{L^2(\Omega)}$ for $\Delta u = f$ on bounded open convex domains $\Omega \subset
  \mathbb{R}^N$ ($N \in \{2, 3\}$), proved in $N = 3$ via `TauCeti.W1p0.dirichletLaplacianCLE`
  and `MeasureTheory.exists_convex_dirichlet_poisson_wkp_two_shift`, and in $N = 2$ via cylinder
  lifting to $\Omega \times (0, \pi) \subset \mathbb{R}^3$.

All declarations are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_01918

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Real Topology

/-! ### Section 1: Domain Width and Sharp $L^2$ Poincaré Inequality -/

/-- A domain `Omega ⊆ EuclideanSpace ℝ (Fin N)` has width `d > 0` (`Remark 3.1`, Leoni p. 359) if
there exist a unit vector `ν` and `a ∈ ℝ` such that `Omega` lies between the parallel hyperplanes
`⟪x, ν⟫_ℝ = a` and `⟪x, ν⟫_ℝ = a + d`. -/
def HasDomainWidth {N : ℕ} (Omega : Set (EuclideanSpace ℝ (Fin N))) (d : ℝ) : Prop :=
  0 < d ∧ ∃ (ν : EuclideanSpace ℝ (Fin N)) (a : ℝ),
    ‖ν‖ = 1 ∧ ∀ x ∈ Omega, inner ℝ x ν ∈ Icc a (a + d)

/-- Unfolded definition of `HasDomainWidth`. -/
theorem hasDomainWidth_def {N : ℕ} (Omega : Set (EuclideanSpace ℝ (Fin N))) (d : ℝ) :
    HasDomainWidth Omega d ↔
      0 < d ∧ ∃ (ν : EuclideanSpace ℝ (Fin N)) (a : ℝ),
        ‖ν‖ = 1 ∧ ∀ x ∈ Omega, inner ℝ x ν ∈ Icc a (a + d) :=
  Iff.rfl

/-- Characterisation of `HasDomainWidth`. -/
@[simp]
theorem hasDomainWidth_iff {N : ℕ} (Omega : Set (EuclideanSpace ℝ (Fin N))) (d : ℝ) :
    HasDomainWidth Omega d ↔
      0 < d ∧ ∃ (ν : EuclideanSpace ℝ (Fin N)) (a : ℝ),
        ‖ν‖ = 1 ∧ ∀ x ∈ Omega, inner ℝ x ν ∈ Icc a (a + d) :=
  Iff.rfl

/-- Any set contained in a ball of radius `R > 0` in `ℝ^N` (`N ≥ 1`) has domain width `2 * R`. -/
theorem hasDomainWidth_of_subset_ball {N : ℕ} [NeZero N]
    {Omega : Set (EuclideanSpace ℝ (Fin N))} {c : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    (hR : 0 < R) (hsub : Omega ⊆ Metric.ball c R) :
    HasDomainWidth Omega (2 * R) := by
  let e₀ : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨by positivity, e₀, c 0 - R, he₀, fun x hx ↦ ?_⟩
  have hinner : inner ℝ x e₀ = x 0 := by
    simp [e₀, EuclideanSpace.inner_single_right]
  rw [hinner, show c 0 - R + 2 * R = c 0 + R by ring, ← Real.closedBall_eq_Icc,
    Metric.mem_closedBall]
  exact (PiLp.dist_apply_le x c 0).trans (Metric.mem_ball.1 (hsub hx)).le

/-- A continuous function supported in `Icc a b` vanishes at `a`. -/
private lemma eq_zero_of_support_subset_Icc {g : ℝ → ℝ} {a b : ℝ}
    (hg : Continuous g) (hsupp : Function.support g ⊆ Icc a b) : g a = 0 := by
  refine tendsto_nhds_unique (f := g) (l := 𝓝[<] a)
    hg.continuousAt.continuousWithinAt.tendsto ?_
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht
  by_contra h
  exact absurd (hsupp (Function.mem_support.2 fun h' ↦ h h'.symm)).1 (not_le.2 ht)

/-- One-dimensional $L^2$ Cauchy–Schwarz inequality on `Ioc a t`. -/
private lemma sq_setIntegral_Ioc_le_mul_setIntegral_sq {f : ℝ → ℝ} {a t : ℝ}
    (hat : a ≤ t) (hf : Continuous f) :
    (∫ s in Ioc a t, f s) ^ 2 ≤ (t - a) * ∫ s in Ioc a t, (f s) ^ 2 := by
  rcases eq_or_lt_of_le hat with rfl | hlt
  · simp
  have hlen : (0 : ℝ) < t - a := sub_pos.2 hlt
  let c : ℝ := (∫ s in Ioc a t, f s) / (t - a)
  have hint1 : IntegrableOn f (Ioc a t) := hf.integrableOn_Ioc
  have hint2 : IntegrableOn (fun s ↦ (f s) ^ 2) (Ioc a t) := (hf.pow 2).integrableOn_Ioc
  have hintc : IntegrableOn (fun _ : ℝ ↦ c ^ 2) (Ioc a t) := integrableOn_const (by simp)
  have hnonneg : 0 ≤ ∫ s in Ioc a t, (f s - c) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hcongr : ∫ s in Ioc a t, (f s - c) ^ 2 =
      ∫ s in Ioc a t, ((f s ^ 2 - 2 * c * f s) + c ^ 2) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hadd1 := integral_add (hint2.sub (hint1.const_mul (2 * c))) hintc
  dsimp only [Pi.sub_apply] at hadd1
  have hsub1 := integral_sub hint2 (hint1.const_mul (2 * c))
  have hmul1 := integral_const_mul (2 * c) f (μ := volume.restrict (Ioc a t))
  have hconst1 : ∫ _s in Ioc a t, c ^ 2 = c ^ 2 * (t - a) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal hlen.le, smul_eq_mul, mul_comm]
  have hexp : ∫ s in Ioc a t, (f s - c) ^ 2 =
      (∫ s in Ioc a t, (f s) ^ 2) - 2 * c * (∫ s in Ioc a t, f s) +
        c ^ 2 * (t - a) := by
    linarith
  rw [hexp] at hnonneg
  have hcancel : 2 * c * (∫ s in Ioc a t, f s) - c ^ 2 * (t - a) =
      (∫ s in Ioc a t, f s) ^ 2 / (t - a) := by
    dsimp only [c]
    field_simp [hlen.ne']
    ring
  have hdiv : (∫ s in Ioc a t, f s) ^ 2 / (t - a) ≤ ∫ s in Ioc a t, (f s) ^ 2 := by linarith
  exact (div_le_iff₀' hlen).1 hdiv

/-- Sharp 1D $L^2$ Poincaré inequality on `[a, a + d]` with constant `d^2 / 2`. -/
private lemma integral_sq_le_width_sq_div_two_of_support_subset_Icc
    {g g' : ℝ → ℝ} {a d : ℝ} (hd : 0 < d)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g')
    (hsupp : Function.support g ⊆ Icc a (a + d)) :
    ∫ t, (g t) ^ 2 ≤ (d ^ 2 / 2) * ∫ t, (g' t) ^ 2 := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hg t).continuousAt
  have hga : g a = 0 := eq_zero_of_support_subset_Icc hgc hsupp
  have hsupp_sq : Function.support (fun t ↦ (g t) ^ 2) ⊆ Ioc a (a + d) := by
    intro t ht
    have hgt : g t ≠ 0 := fun h ↦ ht (by simp [h])
    have htm := hsupp (Function.mem_support.2 hgt)
    exact ⟨htm.1.lt_of_ne fun h ↦ hgt (h ▸ hga), htm.2⟩
  have hsupp_g' : Function.support g' ⊆ Icc a (a + d) := by
    intro t ht
    by_contra hnot
    have hopen : IsOpen ((Icc a (a + d))ᶜ) := isClosed_Icc.isOpen_compl
    have hev : g =ᶠ[𝓝 t] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with s hs
      by_contra hgs
      exact hs (hsupp (Function.mem_support.2 hgs))
    have hderiv0 : deriv g t = 0 := by
      rw [hev.deriv_eq]
      exact deriv_const t (0 : ℝ)
    exact ht ((hg t).deriv.symm.trans hderiv0)
  have hint_g' : Integrable (fun t ↦ (g' t) ^ 2) volume :=
    (hg'.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht ↦
        hsupp_g' (by simpa using ht))
  have hpt : ∀ t ∈ Ioc a (a + d),
      (g t) ^ 2 ≤ (t - a) * ∫ s, (g' s) ^ 2 := by
    intro t ht
    have hftc : ∫ s in Ioc a t, g' s = g t := by
      rw [← intervalIntegral.integral_of_le ht.1.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg s)
          (hg'.intervalIntegrable a t), hga, sub_zero]
    have hcs := sq_setIntegral_Ioc_le_mul_setIntegral_sq ht.1.le hg'
    rw [hftc] at hcs
    calc (g t) ^ 2 ≤ (t - a) * ∫ s in Ioc a t, (g' s) ^ 2 := hcs
      _ ≤ (t - a) * ∫ s, (g' s) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 ht.1.le)
          exact setIntegral_le_integral hint_g' (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hint_lin : ∫ t in a..(a + d), (t - a) = d ^ 2 / 2 := by
    have hd_lin : ∀ t ∈ uIcc a (a + d),
        HasDerivAt (fun s ↦ (s - a) ^ 2 / 2) (t - a) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - a) 1 t := (hasDerivAt_id t).sub_const a
      convert (h1.pow 2).div_const 2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_lin
      ((continuous_id.sub continuous_const).intervalIntegrable a (a + d))]
    ring
  have hrestrict : ∫ t, (g t) ^ 2 = ∫ t in Ioc a (a + d), (g t) ^ 2 := by
    rw [← setIntegral_univ]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
      (subset_univ (Ioc a (a + d))) fun t ht ↦ by
        by_contra hne
        exact ht.2 (hsupp_sq (Function.mem_support.2 hne))
  calc ∫ t, (g t) ^ 2
      = ∫ t in Ioc a (a + d), (g t) ^ 2 := hrestrict
    _ ≤ ∫ t in Ioc a (a + d), (t - a) * ∫ s, (g' s) ^ 2 := by
        refine setIntegral_mono_on ((hgc.pow 2).integrableOn_Ioc)
          (((continuous_id.sub continuous_const).mul continuous_const).integrableOn_Ioc)
          measurableSet_Ioc hpt
    _ = (∫ t in a..(a + d), (t - a)) * ∫ s, (g' s) ^ 2 := by
        rw [integral_mul_const, intervalIntegral.integral_of_le (by linarith)]
    _ = (d ^ 2 / 2) * ∫ s, (g' s) ^ 2 := by rw [hint_lin]

/-- Coordinate chart isolating the `0`-th coordinate of `EuclideanSpace ℝ (Fin (n + 1))`. -/
private def slabChart0 (n : ℕ) (z : ℝ × (Fin n → ℝ)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons z.1 z.2)

private lemma slabChart0_eq_add_smul (n : ℕ) (y : Fin n → ℝ) (t : ℝ) :
    slabChart0 n (t, y) =
      WithLp.toLp 2 (Fin.cons (0 : ℝ) y) + t • EuclideanSpace.single 0 (1 : ℝ) := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [slabChart0]

private lemma measurableEmbedding_slabChart0 (n : ℕ) :
    MeasurableEmbedding (slabChart0 n) := by
  have h1 : MeasurableEmbedding
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm.measurableEmbedding
  have h2 : MeasurableEmbedding
      (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin (n + 1) ↦ ℝ)).symm.toHomeomorph.measurableEmbedding
  have hcomp : (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm = slabChart0 n := by
    ext z j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [slabChart0]
  rw [← hcomp]
  exact h2.comp h1

private lemma measurePreserving_slabChart0 (n : ℕ) :
    MeasurePreserving (slabChart0 n) (volume.prod volume) volume := by
  have h1 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin (n + 1) → ℝ)) := by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0).symm
  have h2 := (PiLp.volume_preserving_toLp (Fin (n + 1))).comp h1
  convert h2 using 1
  ext z j
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [slabChart0]

/-- Sharp $L^2$ slab inequality for a `C¹` compactly supported function on `ℝ^{n+1}` supported in
`{x | x 0 ∈ [a, a + d]}`. -/
private lemma integral_sq_le_width_sq_div_two_of_support_subset_slab0 {n : ℕ}
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {a d : ℝ} (hd : 0 < d)
    (hu : ContDiff ℝ 1 u) (hsupp_cpt : HasCompactSupport u)
    (hslab : ∀ x ∈ Function.support u, x 0 ∈ Icc a (a + d)) :
    ∫ x, (u x) ^ 2 ≤ (d ^ 2 / 2) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  have hfc : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hint_u2 : Integrable (fun x ↦ (u x) ^ 2) volume :=
    (hu.continuous.pow 2).integrable_of_hasCompactSupport
      (hsupp_cpt.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_df2 : Integrable (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) volume :=
    (hfc.norm.pow 2).integrable_of_hasCompactSupport
      ((hsupp_cpt.fderiv ℝ).mono fun x hx h0 ↦ hx (by simp [h0]))
  have hint_dir2 : Integrable (fun x ↦ (fderiv ℝ u x e₀) ^ 2) volume :=
    ((hfc.clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
      ((hsupp_cpt.fderiv ℝ).mono fun x hx h0 ↦ hx (by simp [h0]))
  have hmp : MeasurePreserving (slabChart0 n) (volume.prod volume) volume :=
    measurePreserving_slabChart0 n
  have hemb : MeasurableEmbedding (slabChart0 n) := measurableEmbedding_slabChart0 n
  have hline : ∀ y : Fin n → ℝ,
      ∫ t, (u (slabChart0 n (t, y))) ^ 2 ≤
        (d ^ 2 / 2) * ∫ t, (fderiv ℝ u (slabChart0 n (t, y)) e₀) ^ 2 := by
    intro y
    refine @integral_sq_le_width_sq_div_two_of_support_subset_Icc
      (fun t ↦ u (slabChart0 n (t, y))) (fun t ↦ fderiv ℝ u (slabChart0 n (t, y)) e₀)
      a d hd (fun t ↦ ?_) ?_ (fun t ht ↦ ?_)
    · have hl : HasDerivAt (fun s : ℝ ↦ slabChart0 n (s, y)) e₀ t := by
        simp only [slabChart0_eq_add_smul]
        simpa using ((hasDerivAt_id t).smul_const e₀).const_add
          (WithLp.toLp 2 (Fin.cons (0 : ℝ) y))
      exact (hu.differentiable one_ne_zero).differentiableAt.hasFDerivAt.comp_hasDerivAt t hl
    · have hcont_chart : Continuous (fun t : ℝ ↦ slabChart0 n (t, y)) := by
        simp only [slabChart0_eq_add_smul]; fun_prop
      exact (hfc.comp hcont_chart).clm_apply continuous_const
    · simpa [slabChart0] using hslab _ (Function.mem_support.2 ht)
  have hprod_u2 : Integrable (fun z : ℝ × (Fin n → ℝ) ↦ (u (slabChart0 n z)) ^ 2)
      (volume.prod volume) := (hmp.integrable_comp_emb hemb).2 hint_u2
  have hprod_dir2 : Integrable
      (fun z : ℝ × (Fin n → ℝ) ↦ (fderiv ℝ u (slabChart0 n z) e₀) ^ 2)
      (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).2 hint_dir2
  calc ∫ x, (u x) ^ 2
      = ∫ z, (u (slabChart0 n z)) ^ 2 ∂(volume.prod volume) :=
        (hmp.integral_comp hemb (fun x ↦ (u x) ^ 2)).symm
    _ = ∫ y, ∫ t, (u (slabChart0 n (t, y))) ^ 2 := integral_prod_symm _ hprod_u2
    _ ≤ ∫ y, (d ^ 2 / 2) * ∫ t, (fderiv ℝ u (slabChart0 n (t, y)) e₀) ^ 2 := by
        refine integral_mono (hprod_u2.integral_prod_right)
          ((hprod_dir2.integral_prod_right).const_mul _) hline
    _ = (d ^ 2 / 2) * ∫ y, ∫ t, (fderiv ℝ u (slabChart0 n (t, y)) e₀) ^ 2 :=
        integral_const_mul _ _
    _ = (d ^ 2 / 2) * ∫ z, (fderiv ℝ u (slabChart0 n z) e₀) ^ 2 ∂(volume.prod volume) := by
        rw [integral_prod_symm _ hprod_dir2]
    _ = (d ^ 2 / 2) * ∫ x, (fderiv ℝ u x e₀) ^ 2 := by
        rw [hmp.integral_comp hemb (fun x ↦ (fderiv ℝ u x e₀) ^ 2)]
    _ ≤ (d ^ 2 / 2) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (integral_mono hint_dir2 hint_df2 fun x ↦ ?_)
          (by positivity)
        have h1 : |fderiv ℝ u x e₀| ≤ ‖fderiv ℝ u x‖ := by
          simpa [he₀_norm] using (fderiv ℝ u x).le_opNorm e₀
        nlinarith [sq_abs (fderiv ℝ u x e₀), abs_nonneg (fderiv ℝ u x e₀)]

/-- **Sharp $L^2$ Poincaré inequality on narrow domains** (`Section 3.2`, eq. `(19)` of
`arXiv:2412.01918v1`): if `Ω ⊂ ℝ^N` (`N ≥ 1`) has domain width `d > 0`, then every
`u ∈ H^1_0(Ω)` satisfies `‖u‖_{L^2(Ω)} ≤ (d / √2) ‖∇u‖_{L^2(Ω)}`. -/
theorem poincare_l2_le_width_div_sqrt_two {N : ℕ} [NeZero N]
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {d : ℝ}
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (u : TauCeti.W1p0 volume Omega 2) :
    ‖TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)‖ ≤
      (d / Real.sqrt 2) * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ := by
  rcases hwidth with ⟨hd, ν, a, hν, hslab⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (ℝ ∙ (ν - e₀))ᗮ.reflection
  have hQν : Q ν = e₀ := Submodule.reflection_sub (hν.trans he₀.symm)
  have hclosedL : IsClosed {v : TauCeti.W1p volume Omega 2 |
      ‖TauCeti.W1p.valueL v‖ ≤ (d / Real.sqrt 2) * ‖TauCeti.W1p.gradientL v‖} :=
    isClosed_le (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)).continuous.norm
      ((TauCeti.W1p.gradientL (mu := volume) (Omega := Omega) (p := 2)).continuous.norm.const_mul _)
  have hclosed : IsClosed {v : TauCeti.W1p volume Omega 2 |
      ‖TauCeti.W1p.value v‖ ≤ (d / Real.sqrt 2) * ‖TauCeti.W1p.gradient v‖} := by
    simpa only [TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply] using hclosedL
  refine TauCeti.w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) u.2
  simp only [Set.mem_ofPred_eq, TauCeti.W1p.value_ofTestFunctionₗ,
    TauCeti.W1p.gradient_ofTestFunctionₗ]
  let ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ (φ : _ → ℝ) (Q.symm y)
  have hψ_cd : ContDiff ℝ 1 ψ := (φ.contDiff.of_le (by simp)).comp Q.symm.contDiff
  have hψ_cpt : HasCompactSupport ψ :=
    φ.hasCompactSupport.comp_homeomorph Q.symm.toHomeomorph
  have hψ_slab : ∀ y ∈ Function.support ψ, y 0 ∈ Icc a (a + d) := by
    intro y hy
    have hqy : Q.symm y ∈ (Omega : Set _) :=
      φ.tsupport_subset (subset_tsupport _ (Function.mem_support.2 hy))
    have hy0 : y 0 = inner ℝ (Q.symm y) ν := by
      have h1 : y 0 = inner ℝ y e₀ := by simp [e₀, EuclideanSpace.inner_single_right]
      rw [h1, ← hQν, ← Q.inner_map_map (Q.symm y) ν, Q.apply_symm_apply]
    rw [hy0]
    exact hslab _ hqy
  have h1d := integral_sq_le_width_sq_div_two_of_support_subset_slab0 hd hψ_cd hψ_cpt hψ_slab
  have hint_val : ∫ y, (ψ y) ^ 2 = ∫ x, ((φ : _ → ℝ) x) ^ 2 :=
    Q.symm.measurePreserving.integral_comp Q.symm.toHomeomorph.measurableEmbedding
      (fun x ↦ ((φ : _ → ℝ) x) ^ 2)
  have hint_grad : ∫ y, ‖fderiv ℝ ψ y‖ ^ 2 = ∫ x, ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2 := by
    have hfd : ∀ y, ‖fderiv ℝ ψ y‖ ^ 2 = ‖fderiv ℝ (φ : _ → ℝ) (Q.symm y)‖ ^ 2 := fun y ↦ by
      have hφ_diff : DifferentiableAt ℝ (φ : _ → ℝ) (Q.symm y) :=
        (φ.contDiff.differentiable (by simp)).differentiableAt
      have hchain : fderiv ℝ ψ y =
          (fderiv ℝ (φ : _ → ℝ) (Q.symm y)).comp (Q.symm : _ →L[ℝ] _) := by
        have hc := fderiv_comp y hφ_diff Q.symm.differentiableAt
        simpa [ψ, Function.comp_def, Q.symm.hasFDerivAt.fderiv] using hc
      rw [hchain, (fderiv ℝ (φ : _ → ℝ) (Q.symm y)).opNorm_comp_linearIsometryEquiv Q.symm]
    simp_rw [hfd]
    exact Q.symm.measurePreserving.integral_comp Q.symm.toHomeomorph.measurableEmbedding
      (fun x ↦ ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2)
  rw [hint_val, hint_grad] at h1d
  have hsq_v : ‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ ^ 2 = ∫ x, ((φ : _ → ℝ) x) ^ 2 := by
    have h1 := TauCeti.enorm_testFunctionLp_eq_eLpNorm (mu := volume) 2 φ
    have h2 : ‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ =
        (eLpNorm (φ : _ → ℝ) 2 volume).toReal := by
      rw [Lp.norm_def, ← Lp.eNorm_def, h1]
    have hpow : eLpNorm (φ : _ → ℝ) 2 volume ^ (2 : ℕ) =
        eLpNorm (φ : _ → ℝ) 2 volume ^ ((2 : ℝ≥0∞).toReal) := by norm_num
    rw [h2, ← ENNReal.toReal_pow, hpow,
      ← eLpNorm_eNorm (φ : _ → ℝ) φ.contDiff.continuous.aestronglyMeasurable,
      TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) (by norm_num) (by norm_num)
        (φ.contDiff.continuous.aestronglyMeasurable.eNorm)]
    simp only [ENNReal.toReal_ofNat]
    have hlin : ∫⁻ x, ‖(φ : _ → ℝ) x‖ₑ ^ (2 : ℝ) =
        ∫⁻ x, ENNReal.ofReal (((φ : _ → ℝ) x) ^ 2) :=
      lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _),
          Real.norm_eq_abs, sq_abs]
    rw [hlin, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((φ.contDiff.continuous.pow 2).aestronglyMeasurable)]
  have hsq_g : ‖TauCeti.gradientTestFunctionLp (mu := volume) 2 φ‖ ^ 2 =
      ∫ x, ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2 := by
    have h1 := TauCeti.enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv (mu := volume) 2 φ
    have h2 : ‖TauCeti.gradientTestFunctionLp (mu := volume) 2 φ‖ =
        (eLpNorm (fderiv ℝ (φ : _ → ℝ)) 2 volume).toReal := by
      rw [Lp.norm_def, ← Lp.eNorm_def, h1]
    have hpow : eLpNorm (fderiv ℝ (φ : _ → ℝ)) 2 volume ^ (2 : ℕ) =
        eLpNorm (fderiv ℝ (φ : _ → ℝ)) 2 volume ^ ((2 : ℝ≥0∞).toReal) := by norm_num
    rw [h2, ← ENNReal.toReal_pow, hpow,
      ← eLpNorm_eNorm (fderiv ℝ (φ : _ → ℝ))
        (φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable,
      TauCeti.eLpNorm_rpow_eq_lintegral (p := 2) (by norm_num) (by norm_num)
        ((φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable.eNorm)]
    simp only [ENNReal.toReal_ofNat]
    have hlin : ∫⁻ x, ‖fderiv ℝ (φ : _ → ℝ) x‖ₑ ^ (2 : ℝ) =
        ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2) :=
      lintegral_congr fun x ↦ by
        rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [hlin, ← integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((φ.contDiff.continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)]
  have hv_eq : ‖TauCeti.testFunctionLp (mu := volume) 2 φ‖ =
      Real.sqrt (∫ x, ((φ : _ → ℝ) x) ^ 2) := by
    rw [← hsq_v, Real.sqrt_sq (norm_nonneg _)]
  have hg_eq : ‖TauCeti.gradientTestFunctionLp (mu := volume) 2 φ‖ =
      Real.sqrt (∫ x, ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2) := by
    rw [← hsq_g, Real.sqrt_sq (norm_nonneg _)]
  rw [hv_eq, hg_eq]
  calc Real.sqrt (∫ x, ((φ : _ → ℝ) x) ^ 2)
      ≤ Real.sqrt ((d ^ 2 / 2) * ∫ x, ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2) := Real.sqrt_le_sqrt h1d
    _ = Real.sqrt (d ^ 2 / 2) * Real.sqrt (∫ x, ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2) :=
        Real.sqrt_mul (by positivity) _
    _ = (d / Real.sqrt 2) * Real.sqrt (∫ x, ‖fderiv ℝ (φ : _ → ℝ) x‖ ^ 2) := by
        rw [Real.sqrt_div (sq_nonneg d), Real.sqrt_sq hd.le]

/-! ### Section 2: Bounded Convex Lipschitz Domains and Sobolev Embeddings (`N ∈ {2, 3}`) -/

/-- Standard coordinate split `EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × ℝ^m)`. -/
private def splitFirstSucc (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i ↦ x i.succ)
  invFun p := WithLp.toLp 2 (Fin.cons p.fst (WithLp.ofLp p.snd))
  map_add' _ _ := (WithLp.ext_iff 2).2 (Prod.ext rfl (by ext i; rfl))
  map_smul' _ _ := (WithLp.ext_iff 2).2 (Prod.ext rfl (by ext i; rfl))
  left_inv x := by ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  right_inv p := (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by ext i; simp))
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp

/-- Standard linear isometry equivalence identifying `EuclideanSpace ℝ (Fin N)` (`N ≥ 1`) with
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))`. -/
def euclideanSplitFirst (N : ℕ) [NeZero N] :
    EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finCongr (Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne N))).symm)).trans
    (splitFirstSucc (N - 1))

/-- Every bounded open convex set `Omega ⊆ EuclideanSpace ℝ (Fin N)` (`N ≥ 1`) maps under
`euclideanSplitFirst N` to a uniform `L`-Lipschitz domain (`Set.IsLipschitzDomainWith L`). -/
theorem exists_isLipschitzDomainWith_of_convex {N : ℕ} [NeZero N]
    {Omega : Set (EuclideanSpace ℝ (Fin N))}
    (hopen : IsOpen Omega) (hbdd : Bornology.IsBounded Omega)
    (hconv : Convex ℝ Omega) :
    ∃ L : ℝ≥0, ((euclideanSplitFirst N) '' Omega).IsLipschitzDomainWith L :=
  hconv.exists_isLipschitzDomainWith_image_of_isBounded hopen hbdd
    (euclideanSplitFirst N).toAffineIsometryEquiv

private lemma eLpNorm_value_le_of_image_bound {N : ℕ} [NeZero N]
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (q : ℝ≥0∞) (C₀ : ℝ≥0)
    (hC₀ : ∀ u' : TauCeti.W1p volume
      (⟨(euclideanSplitFirst N) '' (Omega : Set _),
        (euclideanSplitFirst N).toHomeomorph.isOpenMap _ Omega.isOpen⟩ :
        Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))) 2,
      eLpNorm (TauCeti.W1p.value u') q
        (volume.restrict ((euclideanSplitFirst N) '' (Omega : Set _))) ≤
        (C₀ : ℝ≥0∞) * ‖u'‖ₑ)
    (u : TauCeti.W1p volume Omega 2) :
    (eLpNorm (TauCeti.W1p.value u) q (volume.restrict (Omega : Set _))).toReal ≤
      max 1 (C₀ : ℝ) * ‖u‖ := by
  let e := euclideanSplitFirst N
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) :=
    ⟨e '' (Omega : Set _), e.toHomeomorph.isOpenMap _ Omega.isOpen⟩
  have hpre : (Ω' : Set _) = e.symm ⁻¹' (Omega : Set _) := by
    ext z
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ by subst hxz; simpa using hx,
      fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
  have hmp : MeasurePreserving e.symm (volume.restrict (Ω' : Set _))
      (volume.restrict (Omega : Set _)) :=
    TauCeti.PDE.measurePreserving_restrict_of_lie e.symm hpre
  let u' : TauCeti.W1p volume Ω' 2 :=
    TauCeti.W1p.compAffineIsometryEquivL e.symm.toAffineIsometryEquiv hpre u
  have hu'_norm : ‖u'‖ ≤ ‖u‖ :=
    TauCeti.W1p.norm_compAffineIsometryEquivL_le e.symm.toAffineIsometryEquiv hpre u
  have heq_norm : eLpNorm (TauCeti.W1p.value u) q (volume.restrict (Omega : Set _)) =
      eLpNorm (TauCeti.W1p.value u') q (volume.restrict (Ω' : Set _)) := by
    rw [eLpNorm_congr_ae
      (TauCeti.W1p.value_compAffineIsometryEquivL_ae e.symm.toAffineIsometryEquiv hpre u)]
    exact (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp).symm
  have hbound_enn : eLpNorm (TauCeti.W1p.value u) q (volume.restrict (Omega : Set _)) ≤
      ENNReal.ofReal (max 1 (C₀ : ℝ) * ‖u‖) := by
    rw [heq_norm, ENNReal.ofReal_mul (by positivity), ofReal_norm]
    refine (hC₀ u').trans ?_
    refine mul_le_mul' ?_ ?_
    · rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
    · rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hu'_norm
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Unified $H^1(\Omega) \hookrightarrow L^q(\Omega)$ subcritical bound on bounded open convex
domains in $\mathbb{R}^N$. -/
private lemma exists_h1_lq_bound_of_subcritical {N : ℕ} [NeZero N]
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hgain : (2 : ℝ≥0∞)⁻¹ < q⁻¹ + (N : ℝ≥0∞)⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.W1p volume Omega 2,
      (eLpNorm (TauCeti.W1p.value u) q (volume.restrict (Omega : Set _))).toReal ≤ C * ‖u‖ := by
  let e := euclideanSplitFirst N
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) :=
    ⟨e '' (Omega : Set _), e.toHomeomorph.isOpenMap _ Omega.isOpen⟩
  obtain ⟨L, hLip⟩ := exists_isLipschitzDomainWith_of_convex Omega.isOpen hbdd hconv
  have hbdd' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))) :=
    e.lipschitzWith.isBounded_image hbdd
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) = N := by
    rw [← e.finrank_eq, finrank_euclideanSpace, Fintype.card_fin]
  have hgain' : (2 : ℝ≥0∞)⁻¹ <
      q⁻¹ + (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) : ℝ≥0∞)⁻¹ := by
    rwa [hdim]
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.W1p.exists_eLpNorm_value_le_of_subcritical_gain_of_isLipschitzDomainWith
      (p := 2) (s := q) hq hgain' hLip hbdd'
  exact ⟨max 1 (C₀ : ℝ), by positivity, fun u ↦ eLpNorm_value_le_of_image_bound q C₀ hC₀ u⟩

/-- Continuous Sobolev embedding $H^1(\Omega) \hookrightarrow L^6(\Omega)$ on bounded open convex
domains in $\mathbb{R}^N$ ($N \in \{2, 3\}$). -/
theorem exists_h1_l6_bound {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.W1p volume Omega 2,
      (eLpNorm (TauCeti.W1p.value u) 6 (volume.restrict (Omega : Set _))).toReal ≤ C * ‖u‖ := by
  have : NeZero N := ⟨by omega⟩
  rcases hN with rfl | rfl
  · have hgain : (2 : ℝ≥0∞)⁻¹ < (6 : ℝ≥0∞)⁻¹ + ((2 : ℕ) : ℝ≥0∞)⁻¹ := by
      change ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ < ((6 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
      rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
        ← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      push_cast; norm_num
    exact exists_h1_lq_bound_of_subcritical hbdd hconv (by simp) hgain
  · let e := euclideanSplitFirst 3
    let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :=
      ⟨e '' (Omega : Set _), e.toHomeomorph.isOpenMap _ Omega.isOpen⟩
    obtain ⟨L, hLip⟩ := exists_isLipschitzDomainWith_of_convex Omega.isOpen hbdd hconv
    have hbdd' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))) :=
      e.lipschitzWith.isBounded_image hbdd
    have hdim : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) = 3 := by
      rw [← e.finrank_eq, finrank_euclideanSpace, Fintype.card_fin]
    have hexp : (6 : ℝ≥0∞)⁻¹ +
        (Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞)⁻¹ =
          (2 : ℝ≥0∞)⁻¹ := by
      rw [hdim]
      change ((6 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
      rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
        ← ENNReal.coe_inv (by positivity), ← ENNReal.coe_add, ENNReal.coe_inj,
        ← NNReal.coe_inj]
      push_cast; norm_num
    obtain ⟨C₀, hC₀⟩ := TauCeti.W1p.exists_eLpNorm_value_le_of_isLipschitzDomainWith
      (p := 2) (pstar := 6) (by simp) hexp hLip hbdd' le_rfl
    exact ⟨max 1 (C₀ : ℝ), by positivity, fun u ↦ eLpNorm_value_le_of_image_bound 6 C₀ hC₀ u⟩

/-- Continuous Sobolev embedding $H^1(\Omega) \hookrightarrow L^4(\Omega)$ on bounded open convex
domains in $\mathbb{R}^N$ ($N \in \{2, 3\}$). -/
theorem exists_h1_l4_bound {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.W1p volume Omega 2,
      (eLpNorm (TauCeti.W1p.value u) 4 (volume.restrict (Omega : Set _))).toReal ≤ C * ‖u‖ := by
  have : NeZero N := ⟨by omega⟩
  have hgain : (2 : ℝ≥0∞)⁻¹ < (4 : ℝ≥0∞)⁻¹ + (N : ℝ≥0∞)⁻¹ := by
    rcases hN with rfl | rfl
    · change ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ < ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
      rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
        ← ENNReal.coe_add, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      push_cast; norm_num
    · change ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ < ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0) : ℝ≥0∞)⁻¹
      rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
        ← ENNReal.coe_inv (by positivity), ← ENNReal.coe_add,
        ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
      push_cast
      have hnum : (1 : ℝ) / 2 < 1 / 4 + 1 / 3 := by norm_num
      linarith
  exact exists_h1_lq_bound_of_subcritical hbdd hconv (by simp) hgain

/-- Poincaré-controlled $H^1_0(\Omega) \hookrightarrow L^6(\Omega)$ bound in terms of
$\|\nabla u\|_{L^2(\Omega)}$ alone on bounded open convex domains in $\mathbb{R}^N$
($N \in \{2, 3\}$). -/
theorem exists_h10_l6_bound {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.W1p0 volume Omega 2,
      (eLpNorm (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)) 6
        (volume.restrict (Omega : Set _))).toReal ≤
        C * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨C₁, hC₁, hbd⟩ := exists_h1_l6_bound hN hbdd hconv
  obtain ⟨x₀, _hx₀⟩ := hne
  obtain ⟨R, hR, hsub⟩ := hbdd.subset_ball_lt 0 x₀
  have hw := hasDomainWidth_of_subset_ball hR hsub
  let cP : ℝ := 2 * R / Real.sqrt 2
  refine ⟨C₁ * Real.sqrt (cP ^ 2 + 1), by positivity, fun u ↦ ?_⟩
  let u1 : TauCeti.W1p volume Omega 2 := u
  have hp := poincare_l2_le_width_div_sqrt_two hw u
  have hnorm_sq : ‖u1‖ ^ 2 ≤ (cP ^ 2 + 1) * ‖TauCeti.W1p.gradient u1‖ ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    nlinarith [norm_nonneg (TauCeti.W1p.value u1), norm_nonneg (TauCeti.W1p.gradient u1)]
  have hnorm_le : ‖u1‖ ≤ Real.sqrt (cP ^ 2 + 1) * ‖TauCeti.W1p.gradient u1‖ := by
    calc ‖u1‖ = Real.sqrt (‖u1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg u1)).symm
      _ ≤ Real.sqrt ((cP ^ 2 + 1) * ‖TauCeti.W1p.gradient u1‖ ^ 2) := Real.sqrt_le_sqrt hnorm_sq
      _ = Real.sqrt (cP ^ 2 + 1) * ‖TauCeti.W1p.gradient u1‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  calc (eLpNorm (TauCeti.W1p.value u1) 6 (volume.restrict (Omega : Set _))).toReal
      ≤ C₁ * ‖u1‖ := hbd u1
    _ ≤ C₁ * (Real.sqrt (cP ^ 2 + 1) * ‖TauCeti.W1p.gradient u1‖) :=
        mul_le_mul_of_nonneg_left hnorm_le hC₁.le
    _ = C₁ * Real.sqrt (cP ^ 2 + 1) * ‖TauCeti.W1p.gradient u1‖ := (mul_assoc _ _ _).symm

/-- Poincaré-controlled $H^1_0(\Omega) \hookrightarrow L^4(\Omega)$ bound in terms of
$\|\nabla u\|_{L^2(\Omega)}$ alone on bounded open convex domains in $\mathbb{R}^N$
($N \in \{2, 3\}$). -/
theorem exists_h10_l4_bound {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin N))).Nonempty)
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.W1p0 volume Omega 2,
      (eLpNorm (TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)) 4
        (volume.restrict (Omega : Set _))).toReal ≤
        C * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨C₁, hC₁, hbd⟩ := exists_h1_l4_bound hN hbdd hconv
  obtain ⟨x₀, _hx₀⟩ := hne
  obtain ⟨R, hR, hsub⟩ := hbdd.subset_ball_lt 0 x₀
  have hw := hasDomainWidth_of_subset_ball hR hsub
  let cP : ℝ := 2 * R / Real.sqrt 2
  refine ⟨C₁ * Real.sqrt (cP ^ 2 + 1), by positivity, fun u ↦ ?_⟩
  let u1 : TauCeti.W1p volume Omega 2 := u
  have hp := poincare_l2_le_width_div_sqrt_two hw u
  have hnorm_sq : ‖u1‖ ^ 2 ≤ (cP ^ 2 + 1) * ‖TauCeti.W1p.gradient u1‖ ^ 2 := by
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    nlinarith [norm_nonneg (TauCeti.W1p.value u1), norm_nonneg (TauCeti.W1p.gradient u1)]
  have hnorm_le : ‖u1‖ ≤ Real.sqrt (cP ^ 2 + 1) * ‖TauCeti.W1p.gradient u1‖ := by
    calc ‖u1‖ = Real.sqrt (‖u1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg u1)).symm
      _ ≤ Real.sqrt ((cP ^ 2 + 1) * ‖TauCeti.W1p.gradient u1‖ ^ 2) := Real.sqrt_le_sqrt hnorm_sq
      _ = Real.sqrt (cP ^ 2 + 1) * ‖TauCeti.W1p.gradient u1‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  calc (eLpNorm (TauCeti.W1p.value u1) 4 (volume.restrict (Omega : Set _))).toReal
      ≤ C₁ * ‖u1‖ := hbd u1
    _ ≤ C₁ * (Real.sqrt (cP ^ 2 + 1) * ‖TauCeti.W1p.gradient u1‖) :=
        mul_le_mul_of_nonneg_left hnorm_le hC₁.le
    _ = C₁ * Real.sqrt (cP ^ 2 + 1) * ‖TauCeti.W1p.gradient u1‖ := (mul_assoc _ _ _).symm

/-- Continuous Morrey embedding $W^{2,2}(\Omega) \hookrightarrow L^\infty(\Omega)$ on bounded open
convex domains in $\mathbb{R}^N$ ($N \in \{2, 3\}$). -/
theorem exists_h2_linfty_bound {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.Wkp volume Omega 2 2,
      (eLpNorm (TauCeti.Wkp.value 2 u) ∞ (volume.restrict (Omega : Set _))).toReal ≤ C * ‖u‖ := by
  have : NeZero N := ⟨by omega⟩
  let e := euclideanSplitFirst N
  let Ω' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) :=
    ⟨e '' (Omega : Set _), e.toHomeomorph.isOpenMap _ Omega.isOpen⟩
  obtain ⟨L, hLip⟩ := exists_isLipschitzDomainWith_of_convex Omega.isOpen hbdd hconv
  have hbdd' : Bornology.IsBounded (Ω' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1))))) :=
    e.lipschitzWith.isBounded_image hbdd
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (N - 1)))) < 2 * 2 := by
    rw [← e.finrank_eq, finrank_euclideanSpace, Fintype.card_fin]
    omega
  obtain ⟨C₀, hC₀, hae, -⟩ := TauCeti.PDE.exists_morrey_bounds hLip hbdd' hdim
  have hpre : (Ω' : Set _) = e.symm ⁻¹' (Omega : Set _) := by
    ext z
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ by subst hxz; simpa using hx,
      fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩⟩
  have hmp : MeasurePreserving e.symm (volume.restrict (Ω' : Set _))
      (volume.restrict (Omega : Set _)) :=
    TauCeti.PDE.measurePreserving_restrict_of_lie e.symm hpre
  refine ⟨C₀, hC₀, fun u ↦ ?_⟩
  let u' : TauCeti.Wkp volume Ω' 2 2 := TauCeti.PDE.wkpCompLIE e.symm hpre 2 u
  have hu'_norm : ‖u'‖ = ‖u‖ := (TauCeti.PDE.wkpCompLIE e.symm hpre 2).norm_map u
  have heq_norm : eLpNorm (TauCeti.Wkp.value 2 u) ∞ (volume.restrict (Omega : Set _)) =
      eLpNorm (TauCeti.Wkp.value 2 u') ∞ (volume.restrict (Ω' : Set _)) := by
    rw [eLpNorm_congr_ae (TauCeti.PDE.value_wkpCompLIE_ae e.symm hpre 2 u)]
    exact (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable _) hmp).symm
  have hbound_enn : eLpNorm (TauCeti.Wkp.value 2 u) ∞ (volume.restrict (Omega : Set _)) ≤
      ENNReal.ofReal (C₀ * ‖u‖) := by
    rw [heq_norm, ← hu'_norm, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hae u'] with z hz
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hz
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_enn).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Papers.arxiv_2412_01918
