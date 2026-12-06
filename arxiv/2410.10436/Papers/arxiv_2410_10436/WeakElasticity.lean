module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabia Asghar, Qiyao Peng, Etelvina
   Javierre, Fred J. Vermolen, "Convergence of the Immersed Interface Method in Linear
   Elasticity", arXiv:2410.10436, https://arxiv.org/abs/2410.10436, DOI:
   https://doi.org/10.1007/s44007-026-00211-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.KornElasticity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Papers.arxiv_2410_10436.Defs

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Auxiliary Weak Elasticity Formulation `(WF_{v_p})`, Well-Posedness, and Boundary Trace Lifting

Formalization of the variational formulation `(WF_{v_p})` for the nonsingular auxiliary
displacement field `v_p ∈ H¹(Ω; ℝ^d)`, its uniqueness, Lax--Milgram existence/stability, and
`C¹ → H¹(Ω)` compactly supported cutoff lifting bound on bounded Lipschitz domains in dimensions
`1 ≤ d ≤ 3`, together with the `H^{1/2}(∂Ω) → H¹(Ω)` right-inverse lift on bounded `C^{1,0}`
domains (`sn-article.tex`, Section 3 and Appendix).

## Main declarations

* Weak formulation & Frobenius stress-strain identity:
  `Papers.arxiv_2410_10436.IsWeakAuxElasticSolution`,
  `Papers.arxiv_2410_10436.isWeakAuxElasticSolution_def`,
  `Papers.arxiv_2410_10436.frobenius_hookeStressENu_pointwiseStrain`.
* Lemma 1 (uniqueness, existence & lift stability):
  `Papers.arxiv_2410_10436.uniqueness_weakAuxElasticSolution`,
  `Papers.arxiv_2410_10436.existsUnique_weakAuxElasticSolution_of_lift`,
  `Papers.arxiv_2410_10436.lemma1_existsUnique_weakAuxElasticSolution_of_lift`.
* Smooth boundary data `C¹ → H¹(Ω)` cutoff lifting, `C^{1,0}` right-inverse lift, and Lemma 1 for
  `C¹` traces on bounded Lipschitz domains:
  `Papers.arxiv_2410_10436.cutoffExtensionH1Vec`,
  `Papers.arxiv_2410_10436.cutoffExtensionH1Vec_trace_ae`,
  `Papers.arxiv_2410_10436.exists_norm_cutoffExtensionH1Vec_le`,
  `Papers.arxiv_2410_10436.exists_rightInverseLift_of_contDiffOn`,
  `Papers.arxiv_2410_10436.lemma1_existsUnique_weakAuxElasticSolution_of_contDiffOn`.

## Source correspondence

Cites `sn-article.tex`:
* `\label{sec:3}`, `(WF_{v_p})` (lines 274--286) — `IsWeakAuxElasticSolution`,
  `frobenius_hookeStressENu_pointwiseStrain`.
* `\label{lemma: uniqueness of v_p}` / `\label{existence}` (lines 288--291) and
  `\label{Appendix}` (lines 680--710) — `uniqueness_weakAuxElasticSolution`,
  `existsUnique_weakAuxElasticSolution_of_lift`,
  `lemma1_existsUnique_weakAuxElasticSolution_of_lift`, `cutoffExtensionH1Vec`,
  `exists_rightInverseLift_of_contDiffOn`,
  `lemma1_existsUnique_weakAuxElasticSolution_of_contDiffOn`.

-/

public section

noncomputable section

namespace Papers.arxiv_2410_10436

open MeasureTheory Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Variational Formulation `(WF_{v_p})` and Frobenius Stress-Strain Pairing -/

section WeakForm

/-- Weak auxiliary elasticity formulation `(WF_{v_p})`: `v ∈ H¹(Ω; ℝ^d)` attains the prescribed
boundary trace `g ∈ L²(∂Ω; ℝ^d)` and satisfies
`a(v, φ) = 2 μ ⟪ε(v), ε(φ)⟫ + λ ⟪div v, div φ⟫ = 0` for every test field `φ ∈ H¹₀(Ω; ℝ^d)`. -/
def IsWeakAuxElasticSolution {d : ℕ} (hd : 0 < d)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (E ν : ℝ)
    (g : PiLp 2 (fun _ : Fin d ↦
      MeasureTheory.Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure
        (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (v : TauCeti.PDE.SobolevH1Vec Ω) : Prop :=
  TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ v = g ∧
    ∀ φ : TauCeti.PDE.SobolevH10Vec Ω,
      TauCeti.PDE.isotropicElasticBilin (lameMu E ν) (lameLambda E ν) v
        (TauCeti.PDE.sobolevH10VecInclL φ) = 0

/-- Definitional unfolding of `IsWeakAuxElasticSolution`. -/
theorem isWeakAuxElasticSolution_def {d : ℕ} (hd : 0 < d)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (E ν : ℝ)
    (g : PiLp 2 (fun _ : Fin d ↦
      MeasureTheory.Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure
        (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (v : TauCeti.PDE.SobolevH1Vec Ω) :
    IsWeakAuxElasticSolution hd hΩ E ν g v ↔
      TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ v = g ∧
        ∀ φ : TauCeti.PDE.SobolevH10Vec Ω,
          TauCeti.PDE.isotropicElasticBilin (lameMu E ν) (lameLambda E ν) v
            (TauCeti.PDE.sobolevH10VecInclL φ) = 0 := by
  rfl

/-- Pointwise Frobenius inner product identity between the Hooke stress tensor `σ(u)(x)` and
the linearized strain tensor `ε(φ)(x)`:
`σ(u)(x) : ε(φ)(x) = 2 μ (ε(u)(x) : ε(φ)(x)) + λ tr(ε(u)(x)) tr(ε(φ)(x))`, matching
`TauCeti.PDE.isotropicElasticBilin (lameMu E ν) (lameLambda E ν)`. -/
theorem frobenius_hookeStressENu_pointwiseStrain {d : ℕ} (E ν : ℝ)
    (u φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, ∑ j : Fin d,
      hookeStressENu E ν (pointwiseStrain u x) i j * pointwiseStrain φ x i j =
    2 * lameMu E ν *
      (∑ i : Fin d, ∑ j : Fin d, pointwiseStrain u x i j * pointwiseStrain φ x i j) +
      lameLambda E ν * Matrix.trace (pointwiseStrain u x) * Matrix.trace (pointwiseStrain φ x) := by
  have hterm : ∀ i j : Fin d,
      hookeStressENu E ν (pointwiseStrain u x) i j * pointwiseStrain φ x i j =
        2 * lameMu E ν * (pointwiseStrain u x i j * pointwiseStrain φ x i j) +
        (lameLambda E ν * Matrix.trace (pointwiseStrain u x)) *
          ((1 : Matrix (Fin d) (Fin d) ℝ) i j * pointwiseStrain φ x i j) := fun i j ↦ by
    rw [hookeStressENu_eq_hookeStressLame, hookeStressLame_apply]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrow : ∀ i : Fin d,
      (∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j * pointwiseStrain φ x i j) =
        pointwiseStrain φ x i i := fun i ↦ by
    have hite : ∀ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j * pointwiseStrain φ x i j =
        if i = j then pointwiseStrain φ x i j else 0 := fun j ↦ by
      rw [Matrix.one_apply]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ ↦ hite j, Finset.sum_ite_eq Finset.univ i]; simp
  have htr : (∑ i : Fin d, ∑ j : Fin d,
      (1 : Matrix (Fin d) (Fin d) ℝ) i j * pointwiseStrain φ x i j) =
      Matrix.trace (pointwiseStrain φ x) := by simp_rw [hrow]; rfl
  rw [htr]

end WeakForm

/-! ### 2. Lemma 1: Uniqueness, Existence, and Lift Stability on Bounded Lipschitz Domains -/

section LemmaOneHilbert

private lemma norm_sobolevSymmStrainL_le {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ‖TauCeti.PDE.sobolevSymmStrainL u‖ ≤ ‖u‖ := by
  have h1 := TauCeti.PDE.norm_sobolevSymmStrainL_le_norm_sobolevGradL u
  have h2 : ‖TauCeti.PDE.sobolevGradL u‖ ≤ ‖u‖ :=
    le_of_sq_le_sq (by
      have hsq := TauCeti.PDE.norm_sobolevH1Vec_sq_eq u
      linarith [sq_nonneg ‖TauCeti.PDE.sobolevH1VecValueL u‖]) (norm_nonneg u)
  exact h1.trans h2

private lemma norm_sobolevDivL_le {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ‖TauCeti.PDE.sobolevDivL u‖ ≤ Real.sqrt d * ‖u‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
  have h1 := TauCeti.PDE.norm_sobolevDivL_sq_le_dim_mul_norm_sobolevSymmStrainL_sq u
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sobolevSymmStrainL_le u) 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg d))

private lemma abs_isotropicElasticBilin_le {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (μ lam : ℝ) (u w : TauCeti.PDE.SobolevH1Vec Ω) :
    |TauCeti.PDE.isotropicElasticBilin μ lam u w| ≤
      (2 * |μ| + |lam| * (d : ℝ)) * ‖u‖ * ‖w‖ := by
  rw [TauCeti.PDE.isotropicElasticBilin_apply]
  have h1 : |2 * μ * ⟪TauCeti.PDE.sobolevSymmStrainL u, TauCeti.PDE.sobolevSymmStrainL w⟫_ℝ| ≤
      2 * |μ| * ‖u‖ * ‖w‖ := by
    rw [abs_mul, abs_mul, Nat.abs_ofNat]
    calc 2 * |μ| * |⟪TauCeti.PDE.sobolevSymmStrainL u, TauCeti.PDE.sobolevSymmStrainL w⟫_ℝ|
        ≤ 2 * |μ| * (‖TauCeti.PDE.sobolevSymmStrainL u‖ * ‖TauCeti.PDE.sobolevSymmStrainL w‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ ≤ 2 * |μ| * (‖u‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (norm_sobolevSymmStrainL_le u) (norm_sobolevSymmStrainL_le w)
              (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = 2 * |μ| * ‖u‖ * ‖w‖ := by ring
  have h2 : |lam * ⟪TauCeti.PDE.sobolevDivL u, TauCeti.PDE.sobolevDivL w⟫_ℝ| ≤
      |lam| * (d : ℝ) * ‖u‖ * ‖w‖ := by
    rw [abs_mul]
    calc |lam| * |⟪TauCeti.PDE.sobolevDivL u, TauCeti.PDE.sobolevDivL w⟫_ℝ|
        ≤ |lam| * (‖TauCeti.PDE.sobolevDivL u‖ * ‖TauCeti.PDE.sobolevDivL w‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ |lam| * ((Real.sqrt d * ‖u‖) * (Real.sqrt d * ‖w‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (norm_sobolevDivL_le u) (norm_sobolevDivL_le w)
              (norm_nonneg _) (by positivity)) (abs_nonneg _)
      _ = |lam| * (Real.sqrt d ^ 2) * ‖u‖ * ‖w‖ := by ring
      _ = |lam| * (d : ℝ) * ‖u‖ * ‖w‖ := by rw [Real.sq_sqrt (Nat.cast_nonneg d)]
  calc |2 * μ * ⟪TauCeti.PDE.sobolevSymmStrainL u, TauCeti.PDE.sobolevSymmStrainL w⟫_ℝ +
          lam * ⟪TauCeti.PDE.sobolevDivL u, TauCeti.PDE.sobolevDivL w⟫_ℝ|
      ≤ |2 * μ * ⟪TauCeti.PDE.sobolevSymmStrainL u, TauCeti.PDE.sobolevSymmStrainL w⟫_ℝ| +
          |lam * ⟪TauCeti.PDE.sobolevDivL u, TauCeti.PDE.sobolevDivL w⟫_ℝ| := abs_add_le _ _
    _ ≤ 2 * |μ| * ‖u‖ * ‖w‖ + |lam| * (d : ℝ) * ‖u‖ * ‖w‖ := add_le_add h1 h2
    _ = (2 * |μ| + |lam| * (d : ℝ)) * ‖u‖ * ‖w‖ := by ring

private lemma eq_zero_of_dirichletElasticBilin_eq_zero {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {μ lam : ℝ} (hμ : 0 < μ) (hbulk : 0 < 2 * μ + (d : ℝ) * lam)
    (w : TauCeti.PDE.SobolevH10Vec Ω)
    (h0 : TauCeti.PDE.dirichletElasticBilin (Ω := Ω) μ lam w w = 0) :
    w = 0 := by
  obtain ⟨α, hα, hcoerc⟩ := TauCeti.PDE.isCoercive_dirichletElasticBilin (Ω := Ω) hbdd hμ hbulk
  have hle : α * ‖w‖ * ‖w‖ ≤ 0 := h0 ▸ hcoerc w
  have hw_norm_zero : ‖w‖ = 0 := by
    by_contra hne
    have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne)
    exact not_lt_of_ge hle (mul_pos (mul_pos hα hw_pos) hw_pos)
  exact norm_le_zero_iff.mp hw_norm_zero.le

/-- **Lemma 1 (Uniqueness, `\label{lemma: uniqueness of v_p}`)**: for `1 ≤ d ≤ 3`, `E > 0`, and
`-1 < ν < 1 / 2` on a bounded Lipschitz domain `Ω ⊆ ℝ^d`, at most one weak auxiliary displacement
`v ∈ H¹(Ω; ℝ^d)` satisfies `(WF_{v_p})` for a given boundary trace `g`. -/
theorem uniqueness_weakAuxElasticSolution {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν) (hν_high : ν < 1 / 2)
    {g : PiLp 2 (fun _ : Fin d ↦
      MeasureTheory.Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure
        (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {v₁ v₂ : TauCeti.PDE.SobolevH1Vec Ω}
    (hv₁ : IsWeakAuxElasticSolution (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1) hΩ E ν g v₁)
    (hv₂ : IsWeakAuxElasticSolution (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1) hΩ E ν g v₂) :
    v₁ = v₂ := by
  have hd : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd1
  have hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  have htr_diff : TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ (v₁ - v₂) = 0 := by
    rw [(TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ).map_sub v₁ v₂, hv₁.1, hv₂.1, sub_self]
  obtain ⟨w, hw⟩ :=
    (TauCeti.PDE.mem_range_sobolevH10VecInclL_iff_vecFrontierTraceEuclidL_eq_zero hd hΩ
      (v₁ - v₂)).mpr htr_diff
  have hlin :
      TauCeti.PDE.isotropicElasticBilin (lameMu E ν) (lameLambda E ν)
        (v₁ - v₂) (TauCeti.PDE.sobolevH10VecInclL w) = 0 := by
    have hsub := DFunLike.congr_fun
      ((TauCeti.PDE.isotropicElasticBilin (Ω := Ω) (lameMu E ν) (lameLambda E ν)).map_sub v₁ v₂)
      (TauCeti.PDE.sobolevH10VecInclL w)
    rw [hsub, sub_apply
      (TauCeti.PDE.isotropicElasticBilin (Ω := Ω) (lameMu E ν) (lameLambda E ν) v₁)
      (TauCeti.PDE.isotropicElasticBilin (Ω := Ω) (lameMu E ν) (lameLambda E ν) v₂)
      (TauCeti.PDE.sobolevH10VecInclL w), hv₁.2 w, hv₂.2 w, sub_self]
  have hbil_zero :
      TauCeti.PDE.dirichletElasticBilin (Ω := Ω) (lameMu E ν) (lameLambda E ν) w w = 0 := by
    rw [TauCeti.PDE.dirichletElasticBilin_apply]
    exact (congrArg (fun u ↦
      TauCeti.PDE.isotropicElasticBilin (lameMu E ν) (lameLambda E ν) u
        (TauCeti.PDE.sobolevH10VecInclL w)) hw).trans hlin
  have hw0 : w = 0 :=
    eq_zero_of_dirichletElasticBilin_eq_zero hbdd (lameMu_pos hE hν_low)
      (two_mul_lameMu_add_dim_mul_lameLambda_pos hE hν_low hν_high hd1 hd3) w hbil_zero
  have hincl0 :
      ((TauCeti.PDE.sobolevH10VecInclL (Ω := Ω) :
        TauCeti.PDE.SobolevH10Vec Ω →L[ℝ] TauCeti.PDE.SobolevH1Vec Ω) :
        TauCeti.PDE.SobolevH10Vec Ω →ₗ[ℝ] TauCeti.PDE.SobolevH1Vec Ω) 0 = 0 :=
    map_zero _
  have hdiff0 : v₁ - v₂ = 0 := by rw [← hw, hw0, hincl0]
  exact sub_eq_zero.mp hdiff0

private lemma vecFrontierTraceEuclidL_sobolevH10VecInclL {d : ℕ} (hd : 0 < d)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (vH : TauCeti.PDE.SobolevH10Vec Ω) :
    TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ (TauCeti.PDE.sobolevH10VecInclL vH) = 0 :=
  (TauCeti.PDE.mem_range_sobolevH10VecInclL_iff_vecFrontierTraceEuclidL_eq_zero
    hd hΩ (TauCeti.PDE.sobolevH10VecInclL vH)).mp ⟨vH, rfl⟩

private lemma isotropicElasticBilin_add_left_eq_zero {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (μ lam : ℝ) (u₁ u₂ w : TauCeti.PDE.SobolevH1Vec Ω)
    (h1 : TauCeti.PDE.isotropicElasticBilin (Ω := Ω) μ lam u₁ w =
      -(TauCeti.PDE.isotropicElasticBilin (Ω := Ω) μ lam u₂ w)) :
    TauCeti.PDE.isotropicElasticBilin (Ω := Ω) μ lam (u₁ + u₂) w = 0 := by
  have hadd := DFunLike.congr_fun
    ((TauCeti.PDE.isotropicElasticBilin (Ω := Ω) μ lam).map_add u₁ u₂) w
  rw [hadd, add_apply
    (TauCeti.PDE.isotropicElasticBilin (Ω := Ω) μ lam u₁)
    (TauCeti.PDE.isotropicElasticBilin (Ω := Ω) μ lam u₂) w, h1, neg_add_cancel]

section LemmaOneExistence

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma norm_sobolevH10VecInclL_w1p0 {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (vH : TauCeti.PDE.SobolevH10Vec Ω) :
    ‖TauCeti.PDE.sobolevH10VecInclL (Ω := Ω) vH‖ = ‖vH‖ := by
  refine le_antisymm (le_of_sq_le_sq ?_ (norm_nonneg vH)) (le_of_sq_le_sq ?_ (norm_nonneg _)) <;>
  · rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [TauCeti.PDE.sobolevH10VecInclL_apply vH i, Submodule.norm_coe (vH i)]

private lemma opNorm_elasticRhs_le {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (μ lam : ℝ) (vP : TauCeti.PDE.SobolevH1Vec Ω) :
    ‖-((TauCeti.PDE.isotropicElasticBilin (Ω := Ω) μ lam vP).comp
      (TauCeti.PDE.sobolevH10VecInclL (Ω := Ω)))‖ ≤ (2 * |μ| + |lam| * (d : ℝ)) * ‖vP‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (norm_nonneg vP)) fun φ ↦ ?_
  have hval :
      ‖(-((TauCeti.PDE.isotropicElasticBilin (Ω := Ω) μ lam vP).comp
        (TauCeti.PDE.sobolevH10VecInclL (Ω := Ω)))) φ‖ =
      |TauCeti.PDE.isotropicElasticBilin μ lam vP (TauCeti.PDE.sobolevH10VecInclL φ)| := by
    rw [← Real.norm_eq_abs]; exact norm_neg _
  rw [hval]
  calc |TauCeti.PDE.isotropicElasticBilin μ lam vP (TauCeti.PDE.sobolevH10VecInclL φ)|
      ≤ (2 * |μ| + |lam| * (d : ℝ)) * ‖vP‖ * ‖TauCeti.PDE.sobolevH10VecInclL φ‖ :=
        abs_isotropicElasticBilin_le μ lam vP (TauCeti.PDE.sobolevH10VecInclL φ)
    _ = (2 * |μ| + |lam| * (d : ℝ)) * ‖vP‖ * ‖φ‖ :=
        congrArg (fun r ↦ (2 * |μ| + |lam| * (d : ℝ)) * ‖vP‖ * r)
          (norm_sobolevH10VecInclL_w1p0 (d := d) (Ω := Ω) φ)

/-- **Lemma 1 (Existence, uniqueness, and lift stability, `\label{lemma: uniqueness of v_p}`)**:
for `1 ≤ d ≤ 3`, `E > 0`, and `-1 < ν < 1 / 2` on a bounded Lipschitz domain `Ω ⊆ ℝ^d`, there
exists `C_stab > 0` depending only on `(Ω, E, ν)` such that for every boundary lift
`vP ∈ H¹(Ω; ℝ^d)`, there exists a unique weak solution `v ∈ H¹(Ω; ℝ^d)` with trace `γ(vP)` and
`‖v‖ ≤ C_stab * ‖vP‖`. -/
theorem existsUnique_weakAuxElasticSolution_of_lift {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν) (hν_high : ν < 1 / 2) :
    ∃ C_stab : ℝ, 0 < C_stab ∧
      ∀ vP : TauCeti.PDE.SobolevH1Vec Ω,
        (∃! v : TauCeti.PDE.SobolevH1Vec Ω,
          IsWeakAuxElasticSolution (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1) hΩ E ν
            (TauCeti.PDE.vecFrontierTraceEuclidL
              (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1) hΩ vP) v) ∧
        ∀ v : TauCeti.PDE.SobolevH1Vec Ω,
          IsWeakAuxElasticSolution (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1) hΩ E ν
            (TauCeti.PDE.vecFrontierTraceEuclidL
              (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1) hΩ vP) v →
          ‖v‖ ≤ C_stab * ‖vP‖ := by
  have hd : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd1
  have hbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨C_LM, hCLM, hLM⟩ :=
    TauCeti.PDE.existsUnique_weakDirichletLame_H10 (Ω := Ω) hbdd (lameMu_pos hE hν_low)
      (two_mul_lameMu_add_dim_mul_lameLambda_pos hE hν_low hν_high hd1 hd3)
  let cB : ℝ := 2 * |lameMu E ν| + |lameLambda E ν| * (d : ℝ)
  let C_stab : ℝ := 1 + C_LM * cB
  have hCstab_pos : 0 < C_stab := by
    have hnonneg : 0 ≤ C_LM * cB := mul_nonneg hCLM.le (by dsimp only [cB]; positivity)
    linarith
  refine ⟨C_stab, hCstab_pos, fun vP ↦ ?_⟩
  let ℓ : StrongDual ℝ (TauCeti.PDE.SobolevH10Vec Ω) :=
    -((TauCeti.PDE.isotropicElasticBilin (Ω := Ω) (lameMu E ν) (lameLambda E ν) vP).comp
      (TauCeti.PDE.sobolevH10VecInclL (Ω := Ω)))
  obtain ⟨⟨vH, hvH_eq, _⟩, hvH_norm⟩ := hLM ℓ
  let v : TauCeti.PDE.SobolevH1Vec Ω := TauCeti.PDE.sobolevH10VecInclL vH + vP
  have hv_sol : IsWeakAuxElasticSolution hd hΩ E ν
      (TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ vP) v := by
    refine ⟨?_, fun φ ↦ ?_⟩
    · rw [(TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ).map_add
        (TauCeti.PDE.sobolevH10VecInclL vH) vP,
        vecFrontierTraceEuclidL_sobolevH10VecInclL hd hΩ vH, zero_add]
    · exact isotropicElasticBilin_add_left_eq_zero (lameMu E ν) (lameLambda E ν)
        (TauCeti.PDE.sobolevH10VecInclL vH) vP (TauCeti.PDE.sobolevH10VecInclL φ) (hvH_eq φ)
  have hv_bound : ‖v‖ ≤ C_stab * ‖vP‖ := by
    have h1 : ‖v‖ ≤ ‖TauCeti.PDE.sobolevH10VecInclL vH‖ + ‖vP‖ :=
      norm_add_le (TauCeti.PDE.sobolevH10VecInclL vH) vP
    have h2 : ‖TauCeti.PDE.sobolevH10VecInclL vH‖ = ‖vH‖ :=
      norm_sobolevH10VecInclL_w1p0 (d := d) (Ω := Ω) vH
    have h3 : ‖vH‖ ≤ C_LM * ‖ℓ‖ := hvH_norm vH hvH_eq
    have h4 : C_LM * ‖ℓ‖ ≤ C_LM * (cB * ‖vP‖) :=
      mul_le_mul_of_nonneg_left (opNorm_elasticRhs_le (lameMu E ν) (lameLambda E ν) vP) hCLM.le
    dsimp only [C_stab]
    linarith
  refine ⟨⟨v, hv_sol, fun w hw ↦ uniqueness_weakAuxElasticSolution hd1 hd3 hΩ hE hν_low hν_high
    hw hv_sol⟩, fun w hw ↦ ?_⟩
  rwa [uniqueness_weakAuxElasticSolution hd1 hd3 hΩ hE hν_low hν_high hw hv_sol]

/-- General Hilbert-space well-posedness and stability of `(WF_{v_p})`
(`\label{lemma: uniqueness of v_p}`), synonymous with
`existsUnique_weakAuxElasticSolution_of_lift`. -/
theorem lemma1_existsUnique_weakAuxElasticSolution_of_lift {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν) (hν_high : ν < 1 / 2) :
    ∃ C_stab : ℝ, 0 < C_stab ∧
      ∀ vP : TauCeti.PDE.SobolevH1Vec Ω,
        (∃! v : TauCeti.PDE.SobolevH1Vec Ω,
          IsWeakAuxElasticSolution (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1) hΩ E ν
            (TauCeti.PDE.vecFrontierTraceEuclidL
              (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1) hΩ vP) v) ∧
        ∀ v : TauCeti.PDE.SobolevH1Vec Ω,
          IsWeakAuxElasticSolution (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1) hΩ E ν
            (TauCeti.PDE.vecFrontierTraceEuclidL
              (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1) hΩ vP) v →
          ‖v‖ ≤ C_stab * ‖vP‖ :=
  existsUnique_weakAuxElasticSolution_of_lift hd1 hd3 hΩ hE hν_low hν_high

end LemmaOneExistence

end LemmaOneHilbert

/-! ### 3. Smooth Boundary Data `C¹ → H^{1/2}(∂Ω) → H¹(Ω)` Lifting & Lemma 1 for `C¹` Traces -/

section SmoothBoundaryLifting

private lemma isCompact_frontier_of_bounded {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompact (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (MeasureTheory.isBoundedLipschitzDomain_iff.mp hLip).1.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure

private noncomputable def boundaryCutoff {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hfr_int : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K₀) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  ((isCompact_frontier_of_bounded hLip).exists_contDiff_cutoff_with_bounds
    isOpen_interior hfr_int).choose

private noncomputable def boundaryCutoffBound {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hfr_int : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K₀) : ℝ :=
  ((isCompact_frontier_of_bounded hLip).exists_contDiff_cutoff_with_bounds
    isOpen_interior hfr_int).choose_spec.choose

private lemma boundaryCutoff_spec {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {K₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hfr_int : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K₀) :
    let χ := boundaryCutoff hLip hfr_int
    let M := boundaryCutoffBound hLip hfr_int
    ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧
      frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior (χ ⁻¹' {1}) ∧
      HasCompactSupport χ ∧ tsupport χ ⊆ interior K₀ ∧
      0 ≤ M ∧ (∀ x, |χ x| ≤ M) ∧ ∀ x, ‖∇ χ x‖ ≤ M :=
  ((isCompact_frontier_of_bounded hLip).exists_contDiff_cutoff_with_bounds
    isOpen_interior hfr_int).choose_spec.choose_spec

private lemma contDiff_cutoffSmul {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {V K₀ : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hfr_int : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K₀) (hK₀V : K₀ ⊆ V)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψ : ContDiffOn ℝ 1 ψ V) :
    ContDiff ℝ 1 (fun x ↦ boundaryCutoff hLip hfr_int x • ψ x) := by
  obtain ⟨hχ_sm, _, _, _, hχ_ts, _, _, _⟩ := boundaryCutoff_spec hLip hfr_int
  exact hψ.contDiff_smul_of_tsupport_subset hV ((hχ_sm.of_le (by simp)).contDiffOn)
    (hχ_ts.trans (interior_subset.trans hK₀V))

private lemma cutoffSmul_norm_and_fderiv_le {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {V K₀ : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hfr_int : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K₀) (hK₀V : K₀ ⊆ V)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψ : ContDiffOn ℝ 1 ψ V)
    {B : ℝ} (hB : 0 ≤ B) (hψB : ∀ x ∈ K₀, ‖ψ x‖ ≤ B ∧ ‖fderiv ℝ ψ x‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖boundaryCutoff hLip hfr_int x • ψ x‖ ≤ B ∧
      ‖fderiv ℝ (fun y ↦ boundaryCutoff hLip hfr_int y • ψ y) x‖ ≤
        (1 + boundaryCutoffBound hLip hfr_int) * B := by
  obtain ⟨hχ_sm, hχ_rng, _, _, hχ_ts, hM0, _, hχ_grad⟩ := boundaryCutoff_spec hLip hfr_int
  set χ := boundaryCutoff hLip hfr_int
  set M := boundaryCutoffBound hLip hfr_int
  by_cases hxK : x ∈ K₀
  · have hχ_mem : χ x ∈ Icc (0 : ℝ) 1 := hχ_rng (mem_range_self x)
    have hχ_norm : ‖χ x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hχ_mem.1]
      exact hχ_mem.2
    have hψ_diff : DifferentiableAt ℝ ψ x :=
      (hψ.differentiableOn one_ne_zero x (hK₀V hxK)).differentiableAt (hV.mem_nhds (hK₀V hxK))
    have hχ_diff : DifferentiableAt ℝ χ x := (hχ_sm.differentiable (by simp)).differentiableAt
    have hχ_fd_norm : ‖fderiv ℝ χ x‖ ≤ M := by
      have h := hχ_grad x
      rwa [gradient, LinearIsometryEquiv.norm_map] at h
    have hsmulRight : ‖(fderiv ℝ χ x).smulRight (ψ x)‖ ≤ ‖fderiv ℝ χ x‖ * ‖ψ x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul]
      calc ‖fderiv ℝ χ x v‖ * ‖ψ x‖
          ≤ (‖fderiv ℝ χ x‖ * ‖v‖) * ‖ψ x‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ χ x).le_opNorm v) (norm_nonneg _)
        _ = ‖fderiv ℝ χ x‖ * ‖ψ x‖ * ‖v‖ := by ring
    have hfd : fderiv ℝ (fun y ↦ χ y • ψ y) x =
        χ x • fderiv ℝ ψ x + (fderiv ℝ χ x).smulRight (ψ x) :=
      fderiv_smul hχ_diff hψ_diff
    refine ⟨?_, ?_⟩
    · rw [norm_smul]
      calc ‖χ x‖ * ‖ψ x‖ ≤ 1 * B := mul_le_mul hχ_norm (hψB x hxK).1 (norm_nonneg _) zero_le_one
        _ = B := one_mul B
    · rw [hfd]
      calc ‖χ x • fderiv ℝ ψ x + (fderiv ℝ χ x).smulRight (ψ x)‖
          ≤ ‖χ x • fderiv ℝ ψ x‖ + ‖(fderiv ℝ χ x).smulRight (ψ x)‖ := norm_add_le _ _
        _ ≤ ‖χ x‖ * ‖fderiv ℝ ψ x‖ + ‖fderiv ℝ χ x‖ * ‖ψ x‖ := by
            rw [norm_smul]
            exact add_le_add_right hsmulRight _
        _ ≤ 1 * B + M * B :=
            add_le_add (mul_le_mul hχ_norm (hψB x hxK).2 (norm_nonneg _) zero_le_one)
              (mul_le_mul hχ_fd_norm (hψB x hxK).1 (norm_nonneg _) hM0)
        _ = (1 + M) * B := by ring
  · have hx_notsupp : x ∉ tsupport χ := fun h ↦ hxK (interior_subset (hχ_ts h))
    have hev : (fun y ↦ χ y • ψ y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx_notsupp] with y hy
      simp [hy]
    have h0 : χ x • ψ x = 0 := hev.eq_of_nhds
    have hfd0 : fderiv ℝ (fun y ↦ χ y • ψ y) x = 0 := by
      rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply]
    refine ⟨by rw [h0, norm_zero]; exact hB,
      by rw [hfd0, norm_zero]; exact mul_nonneg (by linarith) hB⟩

private lemma contDiff_cutoffSmul_coord {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {V K₀ : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hfr_int : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K₀) (hK₀V : K₀ ⊆ V)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψ : ContDiffOn ℝ 1 ψ V)
    (i : Fin d) :
    ContDiff ℝ 1 (fun x ↦ (boundaryCutoff hLip hfr_int x • ψ x) i) := by
  have h1 : ContDiff ℝ 1
      ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i) ∘ (fun x ↦ boundaryCutoff hLip hfr_int x • ψ x)) :=
    (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).contDiff.comp (contDiff_cutoffSmul hLip hV hfr_int hK₀V hψ)
  exact h1

/-- Canonical `H¹(Ω; ℝ^d)` extension of `χ • ψ` constructed from a smooth boundary cutoff `χ`
supported inside `K₀ ⊆ V` (`χ ≡ 1` near `∂Ω`) and a `C¹` function `ψ` on `V`. -/
def cutoffExtensionH1Vec {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {V K₀ : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hfr_int : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K₀) (hK₀V : K₀ ⊆ V)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψ : ContDiffOn ℝ 1 ψ V) :
    TauCeti.PDE.SobolevH1Vec Ω :=
  WithLp.toLp 2 fun i : Fin d ↦
    (TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ω) (p := 2) isOpen_univ
      (contDiff_cutoffSmul_coord hLip hV hfr_int hK₀V hψ i).contDiffOn
      (MeasureTheory.isBoundedLipschitzDomain_iff.mp hLip).1.isCompact_closure
      subset_closure (Set.subset_univ _)).choose

private lemma cutoffExtensionH1Vec_coord_spec {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {V K₀ : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hfr_int : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K₀) (hK₀V : K₀ ⊆ V)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψ : ContDiffOn ℝ 1 ψ V)
    (i : Fin d) :
    TauCeti.W1p.value (cutoffExtensionH1Vec hLip hV hfr_int hK₀V hψ i) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      (fun x ↦ (boundaryCutoff hLip hfr_int x • ψ x) i) ∧
    TauCeti.W1p.gradient (cutoffExtensionH1Vec hLip hV hfr_int hK₀V hψ i) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      ∇ (fun x ↦ (boundaryCutoff hLip hfr_int x • ψ x) i) :=
  (TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) isOpen_univ
    (contDiff_cutoffSmul_coord hLip hV hfr_int hK₀V hψ i).contDiffOn
    (MeasureTheory.isBoundedLipschitzDomain_iff.mp hLip).1.isCompact_closure
    subset_closure (Set.subset_univ _)).choose_spec

/-- The boundary trace of `cutoffExtensionH1Vec` agrees `σ_∂`-a.e. with `ψ` on `∂Ω`. -/
theorem cutoffExtensionH1Vec_trace_ae {d : ℕ} (hd : 0 < d)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {V K₀ : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hfr_int : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K₀) (hK₀V : K₀ ⊆ V)
    {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hψ : ContDiffOn ℝ 1 ψ V)
    (i : Fin d) :
    TauCeti.PDE.vecFrontierTraceEuclidL hd hLip
        (cutoffExtensionH1Vec hLip hV hfr_int hK₀V hψ) i =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ ψ x i := by
  have htr1 := TauCeti.PDE.frontierTraceEuclidL_ae_eq_of_continuousOn hd hLip
    (contDiff_cutoffSmul_coord hLip hV hfr_int hK₀V hψ i).continuous.continuousOn
    (cutoffExtensionH1Vec_coord_spec hLip hV hfr_int hK₀V hψ i).1
  have hfr_ae : ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact ae_restrict_mem isClosed_frontier.measurableSet
  obtain ⟨_, _, hχ_one, _, _, _, _, _⟩ := boundaryCutoff_spec hLip hfr_int
  filter_upwards [htr1, hfr_ae] with x hx1 hxfr
  rw [TauCeti.PDE.vecFrontierTraceEuclidL_apply, hx1, interior_subset (hχ_one hxfr), one_smul]

/-- Uniform `H¹(Ω; ℝ^d)` norm bound `‖cutoffExtensionH1Vec ...‖ ≤ C_cut * B` for `C¹` boundary data
bounded in value and derivative by `B` on `K₀`. -/
theorem exists_norm_cutoffExtensionH1Vec_le {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {V K₀ : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hfr_int : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K₀) (hK₀V : K₀ ⊆ V) :
    ∃ C_cut : ℝ, 0 < C_cut ∧
      ∀ {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B : ℝ},
        0 ≤ B → (hψ : ContDiffOn ℝ 1 ψ V) →
        (∀ x ∈ K₀, ‖ψ x‖ ≤ B ∧ ‖fderiv ℝ ψ x‖ ≤ B) →
        ‖cutoffExtensionH1Vec hLip hV hfr_int hK₀V hψ‖ ≤ C_cut * B := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hfin : IsFiniteMeasure μ :=
    ⟨by simpa [μ] using (MeasureTheory.isBoundedLipschitzDomain_iff.mp hLip).1.measure_lt_top⟩
  let M := boundaryCutoffBound hLip hfr_int
  have hM0 : 0 ≤ M := (boundaryCutoff_spec hLip hfr_int).2.2.2.2.2.1
  let volFac : ℝ := (measureUnivNNReal μ ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0)
  have hvol0 : 0 ≤ volFac := NNReal.coe_nonneg _
  let C_cut : ℝ := Real.sqrt ((d : ℝ) * volFac ^ 2 * (1 + (1 + M) ^ 2)) + 1
  have hCcut_pos : 0 < C_cut := by
    linarith [Real.sqrt_nonneg ((d : ℝ) * volFac ^ 2 * (1 + (1 + M) ^ 2))]
  refine ⟨C_cut, hCcut_pos, fun {ψ B} hB hψ hψB ↦ ?_⟩
  let u := cutoffExtensionH1Vec hLip hV hfr_int hK₀V hψ
  have hi_bound : ∀ i : Fin d, ‖u i‖ ^ 2 ≤ volFac ^ 2 * (1 + (1 + M) ^ 2) * B ^ 2 := fun i ↦ by
    obtain ⟨hval_ae, hgrad_ae⟩ := cutoffExtensionH1Vec_coord_spec hLip hV hfr_int hK₀V hψ i
    have hval_le : ‖TauCeti.W1p.value (u i)‖ ≤ volFac * B := by
      refine Lp.norm_le_of_ae_bound hB ?_
      filter_upwards [hval_ae] with x hx
      rw [hx, Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ i).trans
        (cutoffSmul_norm_and_fderiv_le hLip hV hfr_int hK₀V hψ hB hψB x).1
    have hgrad_le : ‖TauCeti.W1p.gradient (u i)‖ ≤ volFac * ((1 + M) * B) := by
      refine Lp.norm_le_of_ae_bound (mul_nonneg (by linarith) hB) ?_
      filter_upwards [hgrad_ae] with x hx
      rw [hx, gradient, LinearIsometryEquiv.norm_map]
      let proj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
      have hproj_norm : ‖proj‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
        simpa [proj] using PiLp.norm_apply_le y i
      have hcomp : fderiv ℝ (fun z ↦ (boundaryCutoff hLip hfr_int z • ψ z) i) x =
          proj.comp (fderiv ℝ (fun z ↦ boundaryCutoff hLip hfr_int z • ψ z) x) := by
        have hdiff : DifferentiableAt ℝ (fun z ↦ boundaryCutoff hLip hfr_int z • ψ z) x :=
          ((contDiff_cutoffSmul hLip hV hfr_int hK₀V hψ).differentiable
            one_ne_zero).differentiableAt
        exact (proj.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
      rw [hcomp]
      calc ‖proj.comp (fderiv ℝ (fun z ↦ boundaryCutoff hLip hfr_int z • ψ z) x)‖
          ≤ ‖proj‖ * ‖fderiv ℝ (fun z ↦ boundaryCutoff hLip hfr_int z • ψ z) x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ((1 + M) * B) := mul_le_mul hproj_norm
            (cutoffSmul_norm_and_fderiv_le hLip hV hfr_int hK₀V hψ hB hψB x).2 (norm_nonneg _)
            zero_le_one
        _ = (1 + M) * B := one_mul _
    rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hval_le 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2
    linarith [show (volFac * B) ^ 2 + (volFac * ((1 + M) * B)) ^ 2 =
      volFac ^ 2 * (1 + (1 + M) ^ 2) * B ^ 2 by ring]
  have hu_sq : ‖u‖ ^ 2 ≤ ((Real.sqrt ((d : ℝ) * volFac ^ 2 * (1 + (1 + M) ^ 2))) * B) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc (∑ i : Fin d, ‖u i‖ ^ 2)
        ≤ ∑ _i : Fin d, volFac ^ 2 * (1 + (1 + M) ^ 2) * B ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hi_bound i
      _ = ((d : ℝ) * volFac ^ 2 * (1 + (1 + M) ^ 2)) * B ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ = ((Real.sqrt ((d : ℝ) * volFac ^ 2 * (1 + (1 + M) ^ 2))) * B) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc ‖u‖ ≤ Real.sqrt ((d : ℝ) * volFac ^ 2 * (1 + (1 + M) ^ 2)) * B :=
        le_of_sq_le_sq hu_sq (mul_nonneg (Real.sqrt_nonneg _) hB)
    _ ≤ C_cut * B := by dsimp only [C_cut]; nlinarith

private lemma gagliardoSeminorm_lp_neg {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (f : Lp ℝ 2 μ) :
    MeasureTheory.gagliardoSeminorm (d - 1) (1 / 2) 2 Set.univ μ ((-f : Lp ℝ 2 μ) : _ → ℝ) =
      MeasureTheory.gagliardoSeminorm (d - 1) (1 / 2) 2 Set.univ μ (f : _ → ℝ) := by
  have hae : ((-f : Lp ℝ 2 μ) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ.restrict Set.univ]
      -(f : EuclideanSpace ℝ (Fin d) → ℝ) := by rw [Measure.restrict_univ]; exact Lp.coeFn_neg f
  rw [TauCeti.PDE.gagliardoSeminorm_congr_ae (d - 1) (1 / 2) 2 Set.univ μ hae,
    MeasureTheory.gagliardoSeminorm_neg]

/-- **`C¹ → H^{1/2}(∂Ω) → H¹(Ω)` right-inverse trace lifting bound**: on a bounded `C^{1,0}`
domain `Ω ⊆ ℝ^d` (`d ≥ 2`), there exists `C_lift > 0` (independent of `ψ` and `B`) such that for
every `ψ` that is `C¹` on an open neighborhood `V` of `K₀` (`∂Ω ⊆ interior K₀`) with
`‖ψ x‖ ≤ B` and `‖Dψ(x)‖ ≤ B` on `K₀`, the canonical Gagliardo--Lions--Magenes right-inverse lift
`vP ∈ H¹(Ω; ℝ^d)` of `-ψ|_{∂Ω}` satisfies `‖vP‖ ≤ C_lift * B`. -/
theorem exists_rightInverseLift_of_contDiffOn {d : ℕ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 0 (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {V K₀ : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hfr_int : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K₀) (hK₀V : K₀ ⊆ V) :
    ∃ C_lift : ℝ, 0 < C_lift ∧
      ∀ {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B : ℝ},
        0 ≤ B → (hψ : ContDiffOn ℝ 1 ψ V) →
        (∀ x ∈ K₀, ‖ψ x‖ ≤ B ∧ ‖fderiv ℝ ψ x‖ ≤ B) →
        ∃ vP : TauCeti.PDE.SobolevH1Vec Ω,
          TauCeti.PDE.vecFrontierTraceEuclidL
              (Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim)
              hΩ.isBoundedLipschitzDomain vP =
            -TauCeti.PDE.vecFrontierTraceEuclidL
              (Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim)
              hΩ.isBoundedLipschitzDomain
              (cutoffExtensionH1Vec hΩ.isBoundedLipschitzDomain hV hfr_int hK₀V hψ) ∧
          (∀ i : Fin d,
            TauCeti.PDE.vecFrontierTraceEuclidL
              (Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim)
              hΩ.isBoundedLipschitzDomain vP i =ᵐ[
                TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
              fun x ↦ -(ψ x i)) ∧
          ‖vP‖ ≤ C_lift * B := by
  have hd := Nat.lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  have hLip := hΩ.isBoundedLipschitzDomain
  obtain ⟨C_cut, hCcut, hcut_bound⟩ := exists_norm_cutoffExtensionH1Vec_le hLip hV hfr_int hK₀V
  obtain ⟨C_tr, hCtr, htr_gag⟩ := TauCeti.PDE.gagliardoSeminorm_frontierTraceEuclidL_le hΩ
  obtain ⟨C_ri, liftVec, hCri, hlift⟩ := TauCeti.PDE.exists_vec_slobodeckij_trace_rightInverse hΩ
  let trOp := TauCeti.PDE.vecFrontierTraceEuclidL hd hLip
  let C_lift : ℝ := C_ri * (‖trOp‖ + C_tr) * C_cut
  refine ⟨C_lift, mul_pos (mul_pos hCri (by linarith [norm_nonneg trOp])) hCcut,
    fun {ψ B} hB hψ hψB ↦ ?_⟩
  let u_cut := cutoffExtensionH1Vec hLip hV hfr_int hK₀V hψ
  let g := -(trOp u_cut)
  let μS := TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hg_i_gag : ∀ i : Fin d,
      MeasureTheory.gagliardoSeminorm (d - 1) (1 / 2) 2 Set.univ μS (g i) ≤
        ENNReal.ofReal (C_tr * ‖u_cut i‖) := fun i ↦ by
    have hgi : g i = -(TauCeti.PDE.frontierTraceEuclidL hd hLip (u_cut i)) := by simp [g, trOp]
    rw [hgi, gagliardoSeminorm_lp_neg]; exact htr_gag (u_cut i)
  obtain ⟨hvP_tr, hvP_norm⟩ := hlift g fun i ↦ (hg_i_gag i).trans_lt ENNReal.ofReal_lt_top
  have hg_norm : ‖g‖ ≤ ‖trOp‖ * ‖u_cut‖ := by rw [norm_neg]; exact trOp.le_opNorm u_cut
  have hgag_sq :
      (∑ i : Fin d,
        (MeasureTheory.gagliardoSeminorm (d - 1) (1 / 2) 2 Set.univ μS (g i)).toReal ^ 2) ≤
      (C_tr * ‖u_cut‖) ^ 2 := by
    have hterm : ∀ i : Fin d,
        (MeasureTheory.gagliardoSeminorm (d - 1) (1 / 2) 2 Set.univ μS (g i)).toReal ^ 2 ≤
          C_tr ^ 2 * ‖u_cut i‖ ^ 2 := fun i ↦ by
      have htoReal :
          (MeasureTheory.gagliardoSeminorm (d - 1) (1 / 2) 2 Set.univ μS (g i)).toReal ≤
            C_tr * ‖u_cut i‖ := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hg_i_gag i)
        rwa [ENNReal.toReal_ofReal (mul_nonneg hCtr.le (norm_nonneg _))] at h1
      exact (pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2).trans_eq (mul_pow _ _ 2)
    calc (∑ i : Fin d,
          (MeasureTheory.gagliardoSeminorm (d - 1) (1 / 2) 2 Set.univ μS (g i)).toReal ^ 2)
        ≤ ∑ i : Fin d, C_tr ^ 2 * ‖u_cut i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = C_tr ^ 2 * ∑ i : Fin d, ‖u_cut i‖ ^ 2 := by rw [Finset.mul_sum]
      _ = (C_tr * ‖u_cut‖) ^ 2 := by rw [← PiLp.norm_sq_eq_of_L2, mul_pow]
  have hgag_sqrt :
      Real.sqrt (∑ i : Fin d,
        (MeasureTheory.gagliardoSeminorm (d - 1) (1 / 2) 2 Set.univ μS (g i)).toReal ^ 2) ≤
      C_tr * ‖u_cut‖ :=
    (Real.sqrt_le_sqrt hgag_sq).trans_eq (Real.sqrt_sq (mul_nonneg hCtr.le (norm_nonneg _)))
  refine ⟨liftVec g, hvP_tr, fun i ↦ ?_, ?_⟩
  · have htr_i : TauCeti.PDE.vecFrontierTraceEuclidL hd hLip (liftVec g) i = g i :=
      congrArg (fun w ↦ w i) hvP_tr
    rw [htr_i, show g i = -(TauCeti.PDE.vecFrontierTraceEuclidL hd hLip u_cut i) from rfl]
    filter_upwards [Lp.coeFn_neg (TauCeti.PDE.vecFrontierTraceEuclidL hd hLip u_cut i),
      cutoffExtensionH1Vec_trace_ae hd hLip hV hfr_int hK₀V hψ i] with x hx1 hx2
    rw [hx1, Pi.neg_apply, hx2]
  · calc ‖liftVec g‖ ≤ C_ri * (‖g‖ + Real.sqrt (∑ i : Fin d,
            (MeasureTheory.gagliardoSeminorm (d - 1) (1 / 2) 2 Set.univ μS (g i)).toReal ^ 2)) :=
          hvP_norm
      _ ≤ C_ri * (‖trOp‖ * ‖u_cut‖ + C_tr * ‖u_cut‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hg_norm hgag_sqrt) hCri.le
      _ = C_ri * (‖trOp‖ + C_tr) * ‖u_cut‖ := by ring
      _ ≤ C_ri * (‖trOp‖ + C_tr) * (C_cut * B) := mul_le_mul_of_nonneg_left
          (hcut_bound hB hψ hψB) (mul_nonneg hCri.le (by linarith [norm_nonneg trOp]))
      _ = C_lift * B := by dsimp only [C_lift]; ring

/-- **Lemma 1 for smooth `C¹` boundary traces (`\label{lemma: uniqueness of v_p}`)**: on a
bounded Lipschitz domain `Ω ⊆ ℝ^d` (`1 ≤ d ≤ 3`) with `E > 0` and `-1 < ν < 1 / 2`, there exists
`C_sol > 0` (independent of `ψ` and `B`) such that for every `ψ` that is `C¹` on an open
neighborhood `V` of `K₀` (`∂Ω ⊆ interior K₀`) with `‖ψ x‖ ≤ B` and `‖Dψ(x)‖ ≤ B` on `K₀`, there
exists a unique weak auxiliary displacement `v ∈ H¹(Ω; ℝ^d)` solving `(WF_{v_p})` with boundary
trace `-ψ|_{∂Ω}` (matching `-cutoffExtensionH1Vec`), and `‖v‖ ≤ C_sol * B`. -/
theorem lemma1_existsUnique_weakAuxElasticSolution_of_contDiffOn {d : ℕ}
    (hd : 0 < d) (hd3 : d ≤ 3)
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    (hLip : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {E ν : ℝ} (hE : 0 < E) (hν_low : -1 < ν) (hν_high : ν < 1 / 2)
    {V K₀ : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    (hfr_int : frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ interior K₀) (hK₀V : K₀ ⊆ V) :
    ∃ C_sol : ℝ, 0 < C_sol ∧
      ∀ {ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {B : ℝ},
        0 ≤ B → (hψ : ContDiffOn ℝ 1 ψ V) →
        (∀ x ∈ K₀, ‖ψ x‖ ≤ B ∧ ‖fderiv ℝ ψ x‖ ≤ B) →
        (∃! v : TauCeti.PDE.SobolevH1Vec Ω,
          IsWeakAuxElasticSolution hd hLip E ν
            (-TauCeti.PDE.vecFrontierTraceEuclidL hd hLip
              (cutoffExtensionH1Vec hLip hV hfr_int hK₀V hψ)) v) ∧
        ∀ v : TauCeti.PDE.SobolevH1Vec Ω,
          IsWeakAuxElasticSolution hd hLip E ν
            (-TauCeti.PDE.vecFrontierTraceEuclidL hd hLip
              (cutoffExtensionH1Vec hLip hV hfr_int hK₀V hψ)) v →
          (∀ i : Fin d,
            TauCeti.PDE.vecFrontierTraceEuclidL hd hLip v i =ᵐ[
              TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))]
              fun x ↦ -(ψ x i)) ∧
          ‖v‖ ≤ C_sol * B := by
  obtain ⟨C_stab, hCstab, hstab⟩ :=
    lemma1_existsUnique_weakAuxElasticSolution_of_lift (Nat.succ_le_of_lt hd) hd3 hLip hE hν_low
      hν_high
  obtain ⟨C_cut, hCcut, hcut⟩ := exists_norm_cutoffExtensionH1Vec_le hLip hV hfr_int hK₀V
  refine ⟨C_stab * C_cut, mul_pos hCstab hCcut, fun {ψ B} hB hψ hψB ↦ ?_⟩
  let u_cut := cutoffExtensionH1Vec hLip hV hfr_int hK₀V hψ
  let vP := -u_cut
  have hvP_tr : TauCeti.PDE.vecFrontierTraceEuclidL hd hLip vP =
      -TauCeti.PDE.vecFrontierTraceEuclidL hd hLip u_cut :=
    (TauCeti.PDE.vecFrontierTraceEuclidL hd hLip).map_neg u_cut
  have hvP_norm : ‖vP‖ ≤ C_cut * B := by
    rw [show vP = -u_cut from rfl, norm_neg]
    exact hcut hB hψ hψB
  obtain ⟨hv_uniq, hv_bound⟩ := hstab vP
  have hv_uniq' : ∃! v : TauCeti.PDE.SobolevH1Vec Ω, IsWeakAuxElasticSolution hd hLip E ν
      (-TauCeti.PDE.vecFrontierTraceEuclidL hd hLip u_cut) v := by
    simpa only [hvP_tr] using hv_uniq
  refine ⟨hv_uniq', fun v hv ↦ ?_⟩
  have hv' : IsWeakAuxElasticSolution hd hLip E ν
      (TauCeti.PDE.vecFrontierTraceEuclidL hd hLip vP) v := by
    simpa only [hvP_tr] using hv
  refine ⟨fun i ↦ ?_, ?_⟩
  · have htr_i : TauCeti.PDE.vecFrontierTraceEuclidL hd hLip v i =
        -(TauCeti.PDE.vecFrontierTraceEuclidL hd hLip u_cut i) := by
      have h := congrArg (fun w ↦ w i) hv.1
      simpa [PiLp.neg_apply] using h
    rw [htr_i]
    filter_upwards [Lp.coeFn_neg (TauCeti.PDE.vecFrontierTraceEuclidL hd hLip u_cut i),
      cutoffExtensionH1Vec_trace_ae hd hLip hV hfr_int hK₀V hψ i] with x hx1 hx2
    rw [hx1, Pi.neg_apply, hx2]
  · exact (hv_bound v hv').trans ((mul_le_mul_of_nonneg_left hvP_norm hCstab.le).trans_eq (by ring))

end SmoothBoundaryLifting

end Papers.arxiv_2410_10436
