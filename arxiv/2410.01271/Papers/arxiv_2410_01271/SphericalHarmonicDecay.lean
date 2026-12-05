module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, B. Purtić,
   "Green function for $T_\alpha$-Laplacian in higher dimensions", arXiv:2410.01271,
   https://arxiv.org/abs/2410.01271. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Papers.arxiv_2410_01271.OperatorsAndGreenIdentity
public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Spherical-Harmonic Projections, Rapid Decay, and Derivative Bounds

This module develops under standard Lean axioms the spherical-harmonic analysis ingredients used
in `LiuPengBoundaryRegularity.lean` to prove the sharp Liu–Peng boundary-regularity
characterization for $\Delta_\gamma$ on $\mathbb{B}^n$ ($n \ge 2$).

## Main declarations

* `Papers.arxiv_2410_01271.HasFiniteHarmonicExpansionLe`: vanishing of all spherical-harmonic
  projections of degree strictly greater than $m$ on $\mathbb{S}^{n-1}$.
* `Papers.arxiv_2410_01271.continuousMap_eq_zero_of_forall_integral_harmonic_eq_zero`: density
  uniqueness criterion for continuous functions on $\mathbb{S}^{n-1}$.
* `Papers.arxiv_2410_01271.exists_harmonic_orthogonalProjection`: existence of the degree-$k$
  spherical-harmonic $L^2(\mathbb{S}^{n-1})$-orthogonal projection of a continuous function.
* `Papers.arxiv_2410_01271.hasFiniteHarmonicExpansionLe_iff_exists_sum_harmonic`: equivalence
  between `HasFiniteHarmonicExpansionLe n m f` and exact representation as a finite sum of
  harmonic polynomials of degrees $\le m$ on $\mathbb{S}^{n-1}$.
* `Papers.arxiv_2410_01271.harmonic_projection_rapid_decay`: super-polynomial $L^2$ decay of
  the spherical-harmonic projections of a smooth function on $\mathbb{S}^{n-1}$.
* `Papers.arxiv_2410_01271.norm_iteratedFDeriv_eval_harmonic_le`: polynomial-in-degree bounds
  for all Fréchet derivatives of homogeneous harmonic polynomials on $\overline{\mathbb{B}^n}$
  in terms of their $L^2(\mathbb{S}^{n-1})$ norms.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient MvPolynomial RealInnerProductSpace

namespace Papers.arxiv_2410_01271

/-! ### 1. Finite Spherical-Harmonic Expansions and Orthogonal Projections -/

section FiniteHarmonicExpansion

/-- A function $f : \mathbb{R}^n \to \mathbb{R}$ has spherical-harmonic expansion of degree at
most $m$ if it is $L^2(\mathbb{S}^{n-1})$-orthogonal to every homogeneous harmonic polynomial of
degree strictly greater than $m$. -/
def HasFiniteHarmonicExpansionLe (n m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ k > m, ∀ p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k,
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      f ζ.1 * MvPolynomial.eval ζ.1 p
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0

/-- Definitional unfolding of `HasFiniteHarmonicExpansionLe`. -/
theorem hasFiniteHarmonicExpansionLe_def (n m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasFiniteHarmonicExpansionLe n m f ↔
      ∀ k > m, ∀ p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k,
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f ζ.1 * MvPolynomial.eval ζ.1 p
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  rw [HasFiniteHarmonicExpansionLe]

/-- Simp unfolding of `HasFiniteHarmonicExpansionLe`. -/
@[simp] theorem hasFiniteHarmonicExpansionLe_iff (n m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasFiniteHarmonicExpansionLe n m f ↔
      ∀ k > m, ∀ p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k,
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f ζ.1 * MvPolynomial.eval ζ.1 p
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  rw [HasFiniteHarmonicExpansionLe]

private lemma continuous_sphere_eval_mvPolynomial {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    Continuous (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ MvPolynomial.eval ζ.1 q) := by
  have heq : (fun ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ MvPolynomial.eval ζ.1 q) =
      ⇑(MvPolynomial.sphereEval q) := by
    ext ζ
    exact (MvPolynomial.sphereEval_apply q ζ).symm
  rw [heq]
  exact (MvPolynomial.sphereEval q).continuous

private lemma inner_toLp_toSphere_eq_integral {n : ℕ}
    (f g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ f,
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ g⟫_ℝ =
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f ζ * g ζ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
    g.coeFn_toAEEqFun (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere] with ζ h1 h2
  simp [h1, h2, mul_comm]

/-- A continuous function on $\mathbb{S}^{n-1}$ ($n \ge 1$) that is $L^2(\mathbb{S}^{n-1})$-
orthogonal to every homogeneous harmonic polynomial vanishes identically. -/
theorem continuousMap_eq_zero_of_forall_integral_harmonic_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ))
    (h : ∀ k : ℕ, ∀ p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k,
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g ζ * MvPolynomial.eval ζ.1 p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0) :
    g = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μS := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  let G : Lp ℝ 2 μS := ContinuousMap.toLp 2 μS ℝ g
  have hG_orth : G ∈ (⨆ k : ℕ, MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n) k)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hle : (⨆ k : ℕ, MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n) k) ≤
        (Submodule.span ℝ {G})ᗮ := by
      refine iSup_le fun k u hu ↦ ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      obtain ⟨Y, hY, rfl⟩ := MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp hu
      obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
      rw [inner_toLp_toSphere_eq_integral]
      simpa [MvPolynomial.sphereEval_apply, mul_comm] using h k p hp
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle hw)
  rw [MvPolynomial.orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot,
    Submodule.mem_bot] at hG_orth
  have hG0 : ContinuousMap.toLp 2 μS ℝ g = ContinuousMap.toLp 2 μS ℝ 0 := by
    simpa [G] using hG_orth
  exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μS hG0

/-- Every continuous function $g$ on $\mathbb{S}^{n-1}$ admits a degree-$k$ homogeneous harmonic
polynomial representative of its $L^2(\mathbb{S}^{n-1})$-orthogonal projection onto the space of
degree-$k$ spherical harmonics. -/
theorem exists_harmonic_orthogonalProjection {n : ℕ}
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) (k : ℕ) :
    ∃ p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k,
      ∀ q ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k,
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          MvPolynomial.eval ζ.1 p * MvPolynomial.eval ζ.1 q
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          g ζ * MvPolynomial.eval ζ.1 q
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  let K := MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n) k
  let G : Lp ℝ 2 μS := ContinuousMap.toLp 2 μS ℝ g
  let P : Lp ℝ 2 μS := K.starProjection G
  obtain ⟨Y, hY, hPY⟩ :=
    MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp (K.starProjection_apply_mem G)
  obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY
  refine ⟨p, hp, fun q hq ↦ ?_⟩
  have hqK : ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval q) ∈ K :=
    MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mpr
      ⟨_, MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hq, rfl⟩
  have horth : ⟪G - P, ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval q)⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hqK (K.sub_starProjection_mem_orthogonal G)
  dsimp only [P] at horth
  rw [inner_sub_left, sub_eq_zero, ← hPY, inner_toLp_toSphere_eq_integral,
    inner_toLp_toSphere_eq_integral] at horth
  simpa [MvPolynomial.sphereEval_apply] using horth.symm

/-- For continuous boundary data $f$ on $\mathbb{S}^{n-1}$ ($n \ge 1$), vanishing of all
spherical-harmonic projections of degree strictly above $m$ is equivalent to $f$ coinciding on
$\mathbb{S}^{n-1}$ with a finite sum of homogeneous harmonic polynomials of degrees $0, \dots, m$.
-/
theorem hasFiniteHarmonicExpansionLe_iff_exists_sum_harmonic {n m : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f (sphere 0 1)) :
    HasFiniteHarmonicExpansionLe n m f ↔
      ∃ p : Fin (m + 1) → MvPolynomial (Fin n) ℝ,
        (∀ k : Fin (m + 1), p k ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k.1) ∧
        ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f ζ = ∑ k : Fin (m + 1), MvPolynomial.eval ζ (p k) := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  constructor
  · intro hfin
    let g : C(sphere (0 : X) 1, ℝ) :=
      ⟨fun ζ ↦ f ζ.1, hf.comp_continuous continuous_subtype_val fun ζ ↦ ζ.2⟩
    have hex : ∀ k : Fin (m + 1), ∃ p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k.1,
        ∀ q ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k.1,
          ∫ ζ : sphere (0 : X) 1, MvPolynomial.eval ζ.1 p * MvPolynomial.eval ζ.1 q ∂μS =
            ∫ ζ : sphere (0 : X) 1, g ζ * MvPolynomial.eval ζ.1 q ∂μS :=
      fun k ↦ exists_harmonic_orthogonalProjection g k.1
    choose p hp hproj using hex
    refine ⟨p, hp, ?_⟩
    let h : C(sphere (0 : X) 1, ℝ) := g - ∑ k : Fin (m + 1), MvPolynomial.sphereEval (p k)
    have hh_zero : h = 0 := by
      refine continuousMap_eq_zero_of_forall_integral_harmonic_eq_zero hn h fun d q hq ↦ ?_
      have hcont_g : Integrable (fun ζ : sphere (0 : X) 1 ↦ g ζ * MvPolynomial.eval ζ.1 q) μS :=
        (g.continuous.mul (continuous_sphere_eval_mvPolynomial q)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcont_p : ∀ k : Fin (m + 1), Integrable
          (fun ζ : sphere (0 : X) 1 ↦ MvPolynomial.eval ζ.1 (p k) * MvPolynomial.eval ζ.1 q) μS :=
        fun k ↦ ((continuous_sphere_eval_mvPolynomial (p k)).mul
          (continuous_sphere_eval_mvPolynomial q)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hpt : ∀ ζ : sphere (0 : X) 1, h ζ * MvPolynomial.eval ζ.1 q =
          g ζ * MvPolynomial.eval ζ.1 q -
            ∑ k : Fin (m + 1), MvPolynomial.eval ζ.1 (p k) * MvPolynomial.eval ζ.1 q := by
        intro ζ
        simp only [h, ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
          sub_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [MvPolynomial.sphereEval_apply]
      simp_rw [hpt]
      rw [integral_sub hcont_g (integrable_finsetSum _ fun k _ ↦ hcont_p k),
        integral_finsetSum _ fun k _ ↦ hcont_p k]
      by_cases hdm : d ≤ m
      · let d' : Fin (m + 1) := ⟨d, Nat.lt_succ_of_le hdm⟩
        have hsum_eq : ∑ k : Fin (m + 1),
              ∫ ζ : sphere (0 : X) 1, MvPolynomial.eval ζ.1 (p k) * MvPolynomial.eval ζ.1 q ∂μS =
            ∫ ζ : sphere (0 : X) 1, MvPolynomial.eval ζ.1 (p d') * MvPolynomial.eval ζ.1 q ∂μS := by
          refine Finset.sum_eq_single d' (fun k _ hkd ↦ ?_)
            (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
          have hne : k.1 ≠ d := fun heq ↦ hkd (Fin.ext heq)
          simpa [MvPolynomial.sphereEval_apply] using
            MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne (hp k) hq hne
        rw [hsum_eq, hproj d' q hq, sub_self]
      · have hgt : d > m := Nat.lt_of_not_ge hdm
        have hg0 : ∫ ζ : sphere (0 : X) 1, g ζ * MvPolynomial.eval ζ.1 q ∂μS = 0 :=
          (hasFiniteHarmonicExpansionLe_iff n m f).mp hfin d hgt q hq
        have hsum0 : ∑ k : Fin (m + 1),
            ∫ ζ : sphere (0 : X) 1, MvPolynomial.eval ζ.1 (p k) * MvPolynomial.eval ζ.1 q ∂μS =
              0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            have hne : k.1 ≠ d := by omega
            simpa [MvPolynomial.sphereEval_apply] using
              MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne (hp k) hq hne
        rw [hg0, hsum0, sub_self]
    intro ζ hζ
    have hval := congrArg (fun φ : C(sphere (0 : X) 1, ℝ) ↦ φ ⟨ζ, hζ⟩) hh_zero
    simp only [h, g, ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.coe_mk, ContinuousMap.zero_apply, sub_eq_zero] at hval
    rw [hval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MvPolynomial.sphereEval_apply]
  · rintro ⟨p, hp, hsum⟩
    rw [hasFiniteHarmonicExpansionLe_iff]
    intro k hkm q hq
    have hcont_pq : ∀ j : Fin (m + 1), Integrable
        (fun ζ : sphere (0 : X) 1 ↦ MvPolynomial.eval ζ.1 (p j) * MvPolynomial.eval ζ.1 q) μS :=
      fun j ↦ ((continuous_sphere_eval_mvPolynomial (p j)).mul
        (continuous_sphere_eval_mvPolynomial q)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ ζ : sphere (0 : X) 1, f ζ.1 * MvPolynomial.eval ζ.1 q =
        ∑ j : Fin (m + 1), MvPolynomial.eval ζ.1 (p j) * MvPolynomial.eval ζ.1 q := fun ζ ↦ by
      rw [hsum ζ.1 ζ.2, Finset.sum_mul]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun j _ ↦ hcont_pq j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : j.1 ≠ k := by omega
    simpa [MvPolynomial.sphereEval_apply] using
      MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne (hp j) hq hne

end FiniteHarmonicExpansion

/-! ### 2. Spherical Laplacian Integration by Parts and Rapid Decay of Modes -/

section SphericalLaplacianDecay

private def sphereLaplacian {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  Δ (fun x : EuclideanSpace ℝ (Fin n) ↦ f (‖x‖⁻¹ • x))

private lemma contDiffOn_radialExt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ ∞ f ζ) :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ f (‖x‖⁻¹ • x)) ({0}ᶜ) := by
  intro x hx
  have hx_ne : x ≠ 0 := hx
  have hnorm : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
    contDiffAt_id.norm ℝ hx_ne
  have hinv : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹) x :=
    hnorm.inv (norm_ne_zero_iff.mpr hx_ne)
  have hunit : ‖x‖⁻¹ • x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx_ne)
  have hrad : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • y) x :=
    hinv.smul contDiffAt_id
  exact ((hf _ hunit).comp (f := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹ • y) x
    hrad).contDiffWithinAt

private lemma contDiffAt_sphereLaplacian {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ ∞ f ζ) :
    ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ ∞ (sphereLaplacian f) ζ := by
  intro ζ hζ
  have hζ_ne : ζ ≠ 0 := by
    intro h0; have := mem_sphere_zero_iff_norm.mp hζ; simp [h0] at this
  have hF := contDiffOn_radialExt hf
  have hopen : IsOpen ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ) := isClosed_singleton.isOpen_compl
  have hF_at : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ f (‖x‖⁻¹ • x)) ζ :=
    hF.contDiffAt (hopen.mem_nhds hζ_ne)
  have hlap : ContDiffAt ℝ ∞ (Δ (fun x : EuclideanSpace ℝ (Fin n) ↦ f (‖x‖⁻¹ • x))) ζ := by
    have hfun : Δ (fun x : EuclideanSpace ℝ (Fin n) ↦ f (‖x‖⁻¹ • x)) =
        fun x ↦ TauCeti.traceL (fderiv ℝ (fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin n) ↦ f (‖y‖⁻¹ • y))) x) := by
      ext x; exact TauCeti.laplacian_eq_traceL _ x
    rw [hfun]
    have hd1 : ContDiffAt ℝ ∞ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ f (‖y‖⁻¹ • y))) ζ :=
      hF_at.fderiv_right (m := ∞) (by simp)
    have hd2 : ContDiffAt ℝ ∞
        (fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ f (‖y‖⁻¹ • y)))) ζ :=
      hd1.fderiv_right (m := ∞) (by simp)
    exact TauCeti.traceL.contDiff.contDiffAt.comp ζ hd2
  exact hlap

private lemma radialDeriv_radialExt_eq_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    radialDeriv (fun y ↦ f (‖y‖⁻¹ • y)) x = 0 := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖⁻¹ • y)
  have hray : (fun t : ℝ ↦ F (t • x)) =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ F x := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    have ht0 : 0 < t := ht
    dsimp only [F]
    rw [norm_smul, Real.norm_of_nonneg ht0.le, mul_inv, smul_smul]
    congr 1
    congr 1
    field_simp [ht0.ne']
  by_cases hd : DifferentiableAt ℝ F x
  · have hcomp : HasDerivAt (fun t : ℝ ↦ F (t • x)) (fderiv ℝ F x x) 1 := by
      have hFx : HasFDerivAt F (fderiv ℝ F x) ((1 : ℝ) • x) := by
        simpa using hd.hasFDerivAt
      have h1 := hFx.comp (1 : ℝ) ((hasFDerivAt_id (1 : ℝ)).smul_const x)
      simpa [Function.comp_def] using h1.hasDerivAt
    have h0 : deriv (fun t : ℝ ↦ F (t • x)) 1 = 0 := by
      rw [hray.deriv_eq, deriv_const]
    rw [radialDeriv_eq_fderiv_self, ← hcomp.deriv, h0]
  · rw [radialDeriv_eq_fderiv_self, fderiv_zero_of_not_differentiableAt hd]
    simp

private lemma sphereLaplacian_smul_pos {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {s : ℝ} (hs : 0 < s) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    sphereLaplacian f (s • x) = (s ^ 2)⁻¹ * sphereLaplacian f x := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ f (‖y‖⁻¹ • y)
  have hev : (fun y ↦ F (s • y)) =ᶠ[𝓝 x] F := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    dsimp only [F]
    congr 1
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_inv, smul_smul]
    congr 1
    field_simp [hs.ne']
  have hlap := congrFun (TauCeti.laplacian_comp_smul_right s F) x
  dsimp only [smul_eq_mul] at hlap
  have hcongr : Δ (fun y ↦ F (s • y)) x = Δ F x := by
    simp only [TauCeti.laplacian_eq_traceL, (Filter.EventuallyEq.fderiv hev).fderiv_eq]
  rw [hcongr] at hlap
  change Δ F (s • x) = (s ^ 2)⁻¹ * Δ F x
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  field_simp [hs2]
  linarith

private lemma setIntegral_annulus_polar {n : ℕ} (hn : 2 ≤ n) {ε r : ℝ}
    (hε : 0 < ε) (hεr : ε < r) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IntegrableOn g (ball 0 r)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r \ ball (0 : EuclideanSpace ℝ (Fin n)) ε, g x =
      ∫ s in ε..r, s ^ (n - 1) *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, g (s • ζ.1)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let X := EuclideanSpace ℝ (Fin n)
  have hnt : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [X]; omega)
  rw [setIntegral_sdiff measurableSet_ball hg (ball_subset_ball hεr.le),
    TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (0 : X) r hg,
    TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (0 : X) ε
      (hg.mono_set (ball_subset_ball hεr.le))]
  have hint_sph : ∀ s > 0, ∫ y in sphere (0 : X) s, g y ∂μHE[Module.finrank ℝ X - 1] =
      s ^ (n - 1) * ∫ ζ : sphere (0 : X) 1, g (s • ζ.1) ∂(volume : Measure X).toSphere := by
    intro s hs
    rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one
      (Module.finrank ℝ X - 1) (0 : X) hs,
      TauCeti.euclideanHausdorffMeasure_restrict_sphere,
      (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map,
      finrank_euclideanSpace_fin, smul_eq_mul]
    simp [zero_add]
  have hint_Ioi : IntegrableOn
      (fun s : ℝ ↦ ∫ y in sphere (0 : X) s, g y ∂μHE[Module.finrank ℝ X - 1]) (Ioo 0 r) := by
    have h1 := TauCeti.integrableOn_Ioi_setIntegral_sphere (0 : X)
      (f := (ball (0 : X) r).indicator g) (hg.integrable_indicator measurableSet_ball)
    refine (h1.mono_set Ioo_subset_Ioi_self).congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
    rw [Set.indicator_of_mem
      (mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hy).trans_lt hs.2))]
  have hsub :
      (∫ s in Ioo 0 r, ∫ y in sphere (0 : X) s, g y ∂μHE[Module.finrank ℝ X - 1]) -
        (∫ s in Ioo 0 ε, ∫ y in sphere (0 : X) s, g y ∂μHE[Module.finrank ℝ X - 1]) =
      ∫ s in Ioc ε r, ∫ y in sphere (0 : X) s, g y ∂μHE[Module.finrank ℝ X - 1] := by
    have h0ε : IntervalIntegrable
        (fun s : ℝ ↦ ∫ y in sphere (0 : X) s, g y ∂μHE[Module.finrank ℝ X - 1]) volume 0 ε :=
      intervalIntegrable_iff_integrableOn_Ioo_of_le hε.le |>.mpr
        (hint_Ioi.mono_set (Ioo_subset_Ioo_right hεr.le))
    have hεr_int : IntervalIntegrable
        (fun s : ℝ ↦ ∫ y in sphere (0 : X) s, g y ∂μHE[Module.finrank ℝ X - 1]) volume ε r :=
      intervalIntegrable_iff_integrableOn_Ioo_of_le hεr.le |>.mpr
        (hint_Ioi.mono_set (Ioo_subset_Ioo_left hε.le))
    have hadd := intervalIntegral.integral_add_adjacent_intervals h0ε hεr_int
    rw [intervalIntegral.integral_of_le hε.le, intervalIntegral.integral_of_le hεr.le,
      intervalIntegral.integral_of_le (hε.trans hεr).le,
      integral_Ioc_eq_integral_Ioo (x := 0) (y := ε),
      integral_Ioc_eq_integral_Ioo (x := 0) (y := r)] at hadd
    linarith
  rw [hsub, ← intervalIntegral.integral_of_le hεr.le]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hεr.le] at hs
  exact hint_sph s (hε.trans_le hs.1)

private lemma integral_sphereLaplacian_mul_harmonic {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ ∞ f ζ)
    {k : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k) :
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        sphereLaplacian f ζ.1 * MvPolynomial.eval ζ.1 p
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      -((k : ℝ) * ((k : ℝ) + n - 2)) *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          f ζ.1 * MvPolynomial.eval ζ.1 p
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  let F : X → ℝ := fun x ↦ f (‖x‖⁻¹ • x)
  let P : X → ℝ := fun x ↦ MvPolynomial.eval x p
  obtain ⟨hp_hom, hp_lap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
  have hF_cd : ContDiffOn ℝ 2 F (ball 0 1 \ {0}) :=
    ((contDiffOn_radialExt hf).mono (t := ball (0 : X) 1 \ {0}) fun _ hx ↦ hx.2).of_le (by simp)
  have hP_cd : ContDiff ℝ ∞ P :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap p).contDiff
  have hP_lap : ∀ x : X, Δ P x = 0 := fun x ↦ by
    have h := congrFun (MvPolynomial.laplacian_eval_euclidean p) x
    change Δ P x = MvPolynomial.eval x (MvPolynomial.laplacian p) at h
    rw [h, hp_lap, map_zero]
  have hgreen := weighted_green_annulus_identity_punctured hn 0 hF_cd
    (hP_cd.contDiffOn.of_le (by simp)) (ε := 1 / 4) (r := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hbdry_eval : ∀ s : ℝ, 0 < s →
      ∫ ζ : sphere (0 : X) 1,
          (F (s • ζ.1) * radialDeriv P (s • ζ.1) - P (s • ζ.1) * radialDeriv F (s • ζ.1)) ∂μS =
        (k : ℝ) * s ^ k * ∫ ζ : sphere (0 : X) 1, f ζ.1 * MvPolynomial.eval ζ.1 p ∂μS := by
    intro s hs
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    have hζ_ne : ζ.1 ≠ 0 := by
      intro h0; have := mem_sphere_zero_iff_norm.mp ζ.2; simp [h0] at this
    have hsζ_ne : s • ζ.1 ≠ 0 := smul_ne_zero hs.ne' hζ_ne
    have hF_val : F (s • ζ.1) = f ζ.1 := by
      dsimp only [F]
      rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hs.le,
        inv_smul_smul₀ hs.ne']
    have hP_val : MvPolynomial.eval (s • ζ.1).ofLp p = s ^ k * MvPolynomial.eval ζ.1 p := by
      have hsm : (s • ζ.1).ofLp = s • (ζ.1).ofLp := rfl
      rw [hsm]; simpa [smul_eq_mul] using hp_hom.eval_smul s (ζ.1).ofLp
    dsimp only
    rw [hF_val, radialDeriv_eval_homogeneous hp_hom, hP_val, radialDeriv_radialExt_eq_zero f hsζ_ne,
      mul_zero, sub_zero]
    ring
  have hLHS_eq : (1 / 2 : ℝ) ^ (n - 2) * (1 - (1 / 2 : ℝ) ^ 2) ^ (-(0 : ℝ)) *
          ∫ ζ : sphere (0 : X) 1,
            (F ((1 / 2 : ℝ) • ζ.1) * radialDeriv P ((1 / 2 : ℝ) • ζ.1) -
              P ((1 / 2 : ℝ) • ζ.1) * radialDeriv F ((1 / 2 : ℝ) • ζ.1)) ∂μS -
        (1 / 4 : ℝ) ^ (n - 2) * (1 - (1 / 4 : ℝ) ^ 2) ^ (-(0 : ℝ)) *
          ∫ ζ : sphere (0 : X) 1,
            (F ((1 / 4 : ℝ) • ζ.1) * radialDeriv P ((1 / 4 : ℝ) • ζ.1) -
              P ((1 / 4 : ℝ) • ζ.1) * radialDeriv F ((1 / 4 : ℝ) • ζ.1)) ∂μS =
      (k : ℝ) * ((1 / 2 : ℝ) ^ (k + n - 2) - (1 / 4 : ℝ) ^ (k + n - 2)) *
        ∫ ζ : sphere (0 : X) 1, f ζ.1 * MvPolynomial.eval ζ.1 p ∂μS := by
    rw [hbdry_eval (1 / 2) (by norm_num), hbdry_eval (1 / 4) (by norm_num)]
    simp only [neg_zero, Real.rpow_zero, mul_one]
    have h1 : (1 / 2 : ℝ) ^ (n - 2) * (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + n - 2) := by
      rw [← pow_add, show n - 2 + k = k + n - 2 by omega]
    have h2 : (1 / 4 : ℝ) ^ (n - 2) * (1 / 4 : ℝ) ^ k = (1 / 4 : ℝ) ^ (k + n - 2) := by
      rw [← pow_add, show n - 2 + k = k + n - 2 by omega]
    linear_combination ((k : ℝ) * ∫ ζ : sphere (0 : X) 1, f ζ.1 * MvPolynomial.eval ζ.1 p ∂μS) *
      (h1 - h2)
  let g_ann : X → ℝ := (ball (0 : X) (1 / 2) \ ball (0 : X) (1 / 4)).indicator
    (fun x ↦ -(P x * sphereLaplacian f x))
  have hg_cont_ann : ContinuousOn (fun x : X ↦ -(P x * sphereLaplacian f x))
      (closedBall (0 : X) (1 / 2) \ ball (0 : X) (1 / 4)) := by
    have hΔF_cont : ContinuousOn (sphereLaplacian f) (ball (0 : X) 1 \ {0}) :=
      hF_cd.continuousOn_laplacian (isOpen_ball.sdiff isClosed_singleton)
    refine (hP_cd.continuous.continuousOn.mul (hΔF_cont.mono fun x hx ↦ ?_)).neg
    exact ⟨closedBall_subset_ball (by norm_num) hx.1, fun hx0 ↦
      hx.2 (by simp [mem_singleton_iff.mp hx0])⟩
  have hg_int : IntegrableOn g_ann (ball (0 : X) (1 / 2)) := by
    have hcomp : IsCompact (closedBall (0 : X) (1 / 2) \ ball (0 : X) (1 / 4)) :=
      (isCompact_closedBall (0 : X) (1 / 2)).of_isClosed_subset
        (isClosed_closedBall.sdiff isOpen_ball) sdiff_subset
    have hint_diff : IntegrableOn (fun x : X ↦ -(P x * sphereLaplacian f x))
        (ball (0 : X) (1 / 2) \ ball (0 : X) (1 / 4)) :=
      (hg_cont_ann.integrableOn_compact hcomp).mono_set
        (sdiff_subset_sdiff_left ball_subset_closedBall)
    exact (hint_diff.integrable_indicator
      (measurableSet_ball.diff measurableSet_ball)).integrableOn
  have hRHS_eq : ∫ x in ball (0 : X) (1 / 2) \ ball (0 : X) (1 / 4),
        (F x * tAlphaOp 0 P x - P x * tAlphaOp 0 F x) * (1 - ‖x‖ ^ 2) ^ (-(0 : ℝ) - 1) =
      -(∫ s in (1 / 4 : ℝ)..(1 / 2 : ℝ), s ^ (n - 1) * (s ^ k * (s ^ 2)⁻¹)) *
        ∫ ζ : sphere (0 : X) 1, sphereLaplacian f ζ.1 * MvPolynomial.eval ζ.1 p ∂μS := by
    have hstep1 : ∫ x in ball (0 : X) (1 / 2) \ ball (0 : X) (1 / 4),
          (F x * tAlphaOp 0 P x - P x * tAlphaOp 0 F x) * (1 - ‖x‖ ^ 2) ^ (-(0 : ℝ) - 1) =
        ∫ x in ball (0 : X) (1 / 2) \ ball (0 : X) (1 / 4), g_ann x := by
      refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
      have hx1 : x ∈ ball (0 : X) 1 := ball_subset_ball (by norm_num) hx.1
      have hpos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hx1, norm_nonneg x]
      dsimp only [g_ann]
      rw [Set.indicator_of_mem hx, tAlphaOp_zero_param, tAlphaOp_zero_param, hP_lap x, mul_zero,
        mul_zero, zero_sub, show -(0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one]
      change -(P x * ((1 - ‖x‖ ^ 2) * sphereLaplacian f x)) * (1 - ‖x‖ ^ 2)⁻¹ =
        -(P x * sphereLaplacian f x)
      field_simp [hpos.ne']
    rw [hstep1, setIntegral_annulus_polar hn (by norm_num) (by norm_num) hg_int]
    have hinner : ∀ s ∈ Ioo (1 / 4 : ℝ) (1 / 2 : ℝ),
        s ^ (n - 1) * ∫ ζ : sphere (0 : X) 1, g_ann (s • ζ.1) ∂μS =
          -(s ^ (n - 1) * (s ^ k * (s ^ 2)⁻¹)) *
            ∫ ζ : sphere (0 : X) 1, sphereLaplacian f ζ.1 * MvPolynomial.eval ζ.1 p ∂μS := by
      intro s hs
      have hs0 : 0 < s := by linarith [hs.1]
      have hpt : ∀ ζ : sphere (0 : X) 1, g_ann (s • ζ.1) =
          -(s ^ k * (s ^ 2)⁻¹) * (sphereLaplacian f ζ.1 * MvPolynomial.eval ζ.1 p) := by
        intro ζ
        have hζ_ne : ζ.1 ≠ 0 := by
          intro h0; have := mem_sphere_zero_iff_norm.mp ζ.2; simp [h0] at this
        have hnorm_s : ‖s • ζ.1‖ = s := by
          rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hs0.le]
        have hmem : s • ζ.1 ∈ ball (0 : X) (1 / 2) \ ball (0 : X) (1 / 4) :=
          ⟨mem_ball_zero_iff.mpr (hnorm_s.trans_lt hs.2),
            fun hb ↦ (mem_ball_zero_iff.mp hb).not_ge (by rw [hnorm_s]; exact hs.1.le)⟩
        have hP_val : P (s • ζ.1) = s ^ k * MvPolynomial.eval ζ.1 p := by
          dsimp only [P]
          have hsm : (s • ζ.1).ofLp = s • (ζ.1).ofLp := rfl
          rw [hsm]; simpa [smul_eq_mul] using hp_hom.eval_smul s (ζ.1).ofLp
        dsimp only [g_ann]
        rw [Set.indicator_of_mem hmem, hP_val, sphereLaplacian_smul_pos f hs0 hζ_ne]
        ring
      simp_rw [hpt]
      rw [integral_const_mul]; ring
    have hcongr_int : ∫ s in (1 / 4 : ℝ)..(1 / 2 : ℝ),
          s ^ (n - 1) * ∫ ζ : sphere (0 : X) 1, g_ann (s • ζ.1) ∂μS =
        ∫ s in (1 / 4 : ℝ)..(1 / 2 : ℝ),
          -(s ^ (n - 1) * (s ^ k * (s ^ 2)⁻¹)) *
            ∫ ζ : sphere (0 : X) 1, sphereLaplacian f ζ.1 * MvPolynomial.eval ζ.1 p ∂μS := by
      rw [intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_of_le (by norm_num),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo hinner
    rw [hcongr_int, intervalIntegral.integral_mul_const, intervalIntegral.integral_neg]
  rw [hLHS_eq, hRHS_eq] at hgreen
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, zero_mul, neg_zero] at hgreen ⊢
    have hrad_pos : 0 < ∫ s in (1 / 4 : ℝ)..(1 / 2 : ℝ),
        s ^ (n - 1) * (s ^ 0 * (s ^ 2)⁻¹) := by
      refine intervalIntegral.integral_pos (by norm_num) ?_ (fun s hs ↦ ?_)
        ⟨3 / 8, ⟨by norm_num, by norm_num⟩, by positivity⟩
      · exact ((continuousOn_pow (n - 1)).mul ((continuousOn_pow 0).mul
          ((continuousOn_pow 2).inv₀ fun s hs ↦ by
            have : (1 / 4 : ℝ) ≤ s := hs.1
            positivity)))
      · have : (1 / 4 : ℝ) ≤ s := hs.1.le
        positivity
    have hprod0 : (∫ s in (1 / 4 : ℝ)..(1 / 2 : ℝ), s ^ (n - 1) * (s ^ 0 * (s ^ 2)⁻¹)) *
        ∫ ζ : sphere (0 : X) 1, sphereLaplacian f ζ.1 * MvPolynomial.eval ζ.1 p ∂μS = 0 := by
      linarith
    exact (mul_eq_zero.mp hprod0).resolve_left hrad_pos.ne'
  · have hkn1 : 1 ≤ k + n - 2 := by omega
    have hrad_val : ∫ s in (1 / 4 : ℝ)..(1 / 2 : ℝ), s ^ (n - 1) * (s ^ k * (s ^ 2)⁻¹) =
        ((1 / 2 : ℝ) ^ (k + n - 2) - (1 / 4 : ℝ) ^ (k + n - 2)) / ((k : ℝ) + n - 2) := by
      have heq_fn : EqOn (fun s : ℝ ↦ s ^ (n - 1) * (s ^ k * (s ^ 2)⁻¹))
          (fun s : ℝ ↦ s ^ (k + n - 3)) (uIcc (1 / 4 : ℝ) (1 / 2 : ℝ)) := by
        intro s hs
        rw [uIcc_of_le (by norm_num)] at hs
        have hs0 : s ≠ 0 := by linarith [hs.1]
        have hexp : n - 1 + k = (k + n - 3) + 2 := by omega
        calc s ^ (n - 1) * (s ^ k * (s ^ 2)⁻¹)
            = s ^ (n - 1 + k) * (s ^ 2)⁻¹ := by rw [pow_add]; ring
          _ = s ^ (k + n - 3) * s ^ 2 * (s ^ 2)⁻¹ := by rw [hexp, pow_add]
          _ = s ^ (k + n - 3) := by field_simp [pow_ne_zero 2 hs0]
      rw [intervalIntegral.integral_congr heq_fn, integral_pow]
      have hsucc : k + n - 3 + 1 = k + n - 2 := by omega
      have hcast : ((k + n - 3 : ℕ) : ℝ) + 1 = (k : ℝ) + (n : ℝ) - 2 := by
        have h1 : (k + n - 3 + 1 : ℕ) = k + n - 2 := hsucc
        have h2 : ((k + n - 2 : ℕ) : ℝ) = (k : ℝ) + (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega), Nat.cast_add]; norm_num
        rw [← h2, ← h1]; push_cast; rfl
      rw [hsucc, hcast]
    rw [hrad_val] at hgreen
    have hdiff_pos : 0 < (1 / 2 : ℝ) ^ (k + n - 2) - (1 / 4 : ℝ) ^ (k + n - 2) :=
      sub_pos.mpr (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
    have hkn_pos : 0 < (k : ℝ) + (n : ℝ) - 2 := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
      linarith
    have hmul := congrArg (fun z : ℝ ↦ -((k : ℝ) + n - 2) * z) hgreen
    dsimp only at hmul
    field_simp [hkn_pos.ne', hdiff_pos.ne'] at hmul
    linarith

private lemma integral_iterated_sphereLaplacian_mul_harmonic {n : ℕ} (hn : 2 ≤ n) (M : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ ∞ f ζ)
    {k : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k) :
    (∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ContDiffAt ℝ ∞ (sphereLaplacian^[M] f) ζ) ∧
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (sphereLaplacian^[M] f) ζ.1 * MvPolynomial.eval ζ.1 p
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        (-((k : ℝ) * ((k : ℝ) + n - 2))) ^ M *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            f ζ.1 * MvPolynomial.eval ζ.1 p
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  induction M with
  | zero => exact ⟨hf, by simp⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨contDiffAt_sphereLaplacian ih.1, ?_⟩
    rw [integral_sphereLaplacian_mul_harmonic hn ih.1 hp, ih.2, pow_succ]
    ring

/-- Super-polynomial $L^2(\mathbb{S}^{n-1})$ decay of the spherical-harmonic projections of a
smooth boundary function $f$ on $\mathbb{S}^{n-1}$ ($n \ge 2$): for every $M \in \mathbb{N}$,
the degree-$k$ harmonic projection $p_k$ satisfies
$\|p_k\|_{L^2(\mathbb{S}^{n-1})} \le C (k + 1)^{-2M}$. -/
theorem harmonic_projection_rapid_decay {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ ζ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ ∞ f ζ)
    (p : ℕ → MvPolynomial (Fin n) ℝ)
    (hp : ∀ k : ℕ, p k ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k)
    (hproj : ∀ k : ℕ, ∀ q ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k,
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        MvPolynomial.eval ζ.1 (p k) * MvPolynomial.eval ζ.1 q
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f ζ.1 * MvPolynomial.eval ζ.1 q
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
      ‖ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ
        (MvPolynomial.sphereEval (p k))‖ ≤ C / ((k : ℝ) + 1) ^ (2 * M) := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  have hfM_sm : ∀ ζ ∈ sphere (0 : X) 1, ContDiffAt ℝ ∞ (sphereLaplacian^[M] f) ζ := by
    have h1 : (1 : MvPolynomial (Fin n) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ 0 := by
      rw [MvPolynomial.mem_harmonicSubmodule_iff]
      exact ⟨MvPolynomial.isHomogeneous_one (Fin n) ℝ, by simp [MvPolynomial.laplacian_apply]⟩
    exact (integral_iterated_sphereLaplacian_mul_harmonic hn M hf h1).1
  have hfM_cont : ContinuousOn (sphereLaplacian^[M] f) (sphere 0 1) :=
    fun ζ hζ ↦ (hfM_sm ζ hζ).continuousAt.continuousWithinAt
  have hg0_cont : ContinuousOn f (sphere 0 1) :=
    fun ζ hζ ↦ (hf ζ hζ).continuousAt.continuousWithinAt
  let fM_cont : C(sphere (0 : X) 1, ℝ) :=
    ⟨fun ζ ↦ (sphereLaplacian^[M] f) ζ.1,
      hfM_cont.comp_continuous continuous_subtype_val fun ζ ↦ ζ.2⟩
  let g0_cont : C(sphere (0 : X) 1, ℝ) :=
    ⟨fun ζ ↦ f ζ.1, hg0_cont.comp_continuous continuous_subtype_val fun ζ ↦ ζ.2⟩
  let C : ℝ := max (‖ContinuousMap.toLp 2 μS ℝ g0_cont‖)
    ((4 : ℝ) ^ M * ‖ContinuousMap.toLp 2 μS ℝ fM_cont‖)
  refine ⟨C, le_trans (norm_nonneg _) (le_max_left _ _), fun k ↦ ?_⟩
  let Yk : Lp ℝ 2 μS := ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval (p k))
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    by_cases hY0 : ‖Yk‖ = 0
    · rw [hY0]; exact le_trans (norm_nonneg _) (le_max_left _ _)
    · have hnorm_sq : ‖Yk‖ ^ 2 = ⟪ContinuousMap.toLp 2 μS ℝ g0_cont, Yk⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, inner_toLp_toSphere_eq_integral,
          inner_toLp_toSphere_eq_integral]
        simpa [g0_cont, MvPolynomial.sphereEval_apply] using hproj 0 (p 0) (hp 0)
      have hcs : ‖Yk‖ ^ 2 ≤ ‖ContinuousMap.toLp 2 μS ℝ g0_cont‖ * ‖Yk‖ := by
        rw [hnorm_sq]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have hle : ‖Yk‖ ≤ ‖ContinuousMap.toLp 2 μS ℝ g0_cont‖ :=
        le_of_mul_le_mul_right (by simpa [sq] using hcs)
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hY0))
      exact hle.trans (le_max_left _ _)
  · by_cases hY0 : ‖Yk‖ = 0
    · rw [hY0]; exact div_nonneg (le_trans (norm_nonneg _) (le_max_left _ _)) (by positivity)
    · have hYk_pos : 0 < ‖Yk‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hY0)
      have hiter := (integral_iterated_sphereLaplacian_mul_harmonic hn M hf (hp k)).2
      have hnorm_sq : ‖Yk‖ ^ 2 =
          ∫ ζ : sphere (0 : X) 1, f ζ.1 * MvPolynomial.eval ζ.1 (p k) ∂μS := by
        rw [← real_inner_self_eq_norm_sq, inner_toLp_toSphere_eq_integral]
        simpa [MvPolynomial.sphereEval_apply] using hproj k (p k) (hp k)
      have hlam_pos : 0 < (k : ℝ) * ((k : ℝ) + n - 2) := by
        have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
        have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
        have hkn : 0 < (k : ℝ) + n - 2 := by linarith
        positivity
      have heq_abs : ((k : ℝ) * ((k : ℝ) + n - 2)) ^ M * ‖Yk‖ ^ 2 =
          |⟪ContinuousMap.toLp 2 μS ℝ fM_cont, Yk⟫_ℝ| := by
        rw [inner_toLp_toSphere_eq_integral]
        have h1 : ∫ ζ : sphere (0 : X) 1, fM_cont ζ * MvPolynomial.sphereEval (p k) ζ ∂μS =
            (-((k : ℝ) * ((k : ℝ) + n - 2))) ^ M * ‖Yk‖ ^ 2 := by
          simpa [fM_cont, MvPolynomial.sphereEval_apply, hnorm_sq] using hiter
        rw [h1, abs_mul, abs_pow, abs_neg, abs_of_pos hlam_pos, abs_of_nonneg (sq_nonneg _)]
      have hcs : ((k : ℝ) * ((k : ℝ) + n - 2)) ^ M * ‖Yk‖ ^ 2 ≤
          ‖ContinuousMap.toLp 2 μS ℝ fM_cont‖ * ‖Yk‖ :=
        heq_abs.le.trans (abs_real_inner_le_norm _ _)
      have hle1 : ((k : ℝ) * ((k : ℝ) + n - 2)) ^ M * ‖Yk‖ ≤
          ‖ContinuousMap.toLp 2 μS ℝ fM_cont‖ :=
        le_of_mul_le_mul_right (by linarith [show ((k : ℝ) * ((k : ℝ) + n - 2)) ^ M * ‖Yk‖ * ‖Yk‖ =
          ((k : ℝ) * ((k : ℝ) + n - 2)) ^ M * ‖Yk‖ ^ 2 by ring]) hYk_pos
      have hquad : (((k : ℝ) + 1) ^ 2 / 4) ^ M ≤ ((k : ℝ) * ((k : ℝ) + n - 2)) ^ M := by
        refine pow_le_pow_left₀ (by positivity) ?_ M
        have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
        have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
        nlinarith
      have hle2 : ((k : ℝ) + 1) ^ (2 * M) * ‖Yk‖ ≤
          (4 : ℝ) ^ M * ‖ContinuousMap.toLp 2 μS ℝ fM_cont‖ := by
        have hstep : (((k : ℝ) + 1) ^ 2 / 4) ^ M * ‖Yk‖ ≤
            ‖ContinuousMap.toLp 2 μS ℝ fM_cont‖ :=
          (mul_le_mul_of_nonneg_right hquad hYk_pos.le).trans hle1
        rw [div_pow, ← pow_mul] at hstep
        have h4 : (0 : ℝ) < (4 : ℝ) ^ M := by positivity
        have hmul4 := (div_le_iff₀ h4).mp (by
          simpa [div_mul_eq_mul_div] using hstep)
        linarith
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hle2.trans (le_max_right _ _)

end SphericalLaplacianDecay

/-! ### 3. Gradient $L^2$ Identity and Polynomial Derivative Bounds for Harmonic Polynomials -/

section HarmonicDerivativeBounds

private lemma pderiv_mem_harmonicSubmodule {n k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k) (i : Fin n) :
    MvPolynomial.pderiv i p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ (k - 1) := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff] at hp ⊢
  refine ⟨hp.1.pderiv, ?_⟩
  rw [MvPolynomial.laplacian_apply]
  have hcomm :
      ∑ j : Fin n, MvPolynomial.pderiv j (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) =
        MvPolynomial.pderiv i (MvPolynomial.laplacian p) := by
    rw [MvPolynomial.laplacian_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.pderiv_comm j i, MvPolynomial.pderiv_comm j i]
  rw [hcomm, hp.2, map_zero]

private lemma finrank_harmonicSubmodule_le_pow (n d : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ d) ≤ (d + 1) ^ n := by
  have hle : Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ d) ≤
      Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin n) ℝ d) :=
    Submodule.finrank_mono (MvPolynomial.harmonicSubmodule_le_homogeneousSubmodule d)
  refine hle.trans ?_
  rw [TauCeti.finrank_homogeneousSubmodule]
  let f : ↑{s : Fin n →₀ ℕ | s.degree = d} → (Fin n → Fin (d + 1)) :=
    fun s i ↦ ⟨s.1 i, Nat.lt_succ_of_le (by
      by_cases h0 : s.1 i = 0
      · omega
      · have hdeg : s.1.degree = d := s.2
        exact (Finset.single_le_sum (f := fun j ↦ s.1 j) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr h0)).trans_eq hdeg)⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    ext i
    exact congrArg Fin.val (congrFun hab i)
  have hcard : Nat.card ↑{s : Fin n →₀ ℕ | s.degree = d} ≤ Nat.card (Fin n → Fin (d + 1)) :=
    Nat.card_le_card_of_injective f hfinj
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using hcard

private lemma sum_integral_pderiv_sq_eq {n : ℕ} (hn : 2 ≤ n) {k : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k) :
    ∑ i : Fin n, ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (MvPolynomial.eval ζ.1 (MvPolynomial.pderiv i p)) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (k : ℝ) * (2 * (k : ℝ) + n - 2) *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (MvPolynomial.eval ζ.1 p) ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  obtain ⟨hp_hom, hp_lap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hpd0 : MvPolynomial.pderiv i p = 0 := by
      have hc : p = MvPolynomial.C (p.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin n)).mpr hp_hom)
      rw [hc, MvPolynomial.pderiv_C]
    simp [hpd0]
  · let u : X → ℝ := fun _ ↦ 1
    let v : X → ℝ := fun x ↦ MvPolynomial.eval x (p * p)
    have hv_cd : ContDiff ℝ ∞ v :=
      (AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap (p * p)).contDiff
    have hgreen := weighted_green_second_identity hn 0
      (contDiffOn_const (c := (1 : ℝ))) (hv_cd.contDiffOn.of_le (by simp))
      (r := 1 / 2) (by norm_num) (by norm_num)
    have hp2_hom : (p * p).IsHomogeneous (2 * k) := by
      simpa [two_mul] using hp_hom.mul hp_hom
    have hLHS : (1 / 2 : ℝ) ^ (n - 2) * (1 - (1 / 2 : ℝ) ^ 2) ^ (-(0 : ℝ)) *
          ∫ ζ : sphere (0 : X) 1,
            (u ((1 / 2 : ℝ) • ζ.1) * radialDeriv v ((1 / 2 : ℝ) • ζ.1) -
              v ((1 / 2 : ℝ) • ζ.1) * radialDeriv u ((1 / 2 : ℝ) • ζ.1)) ∂μS =
        2 * (k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + n - 2) *
          ∫ ζ : sphere (0 : X) 1, (MvPolynomial.eval ζ.1 p) ^ 2 ∂μS := by
      simp only [u, neg_zero, Real.rpow_zero, mul_one, one_mul]
      have hpt : ∀ ζ : sphere (0 : X) 1,
          radialDeriv v ((1 / 2 : ℝ) • ζ.1) -
            v ((1 / 2 : ℝ) • ζ.1) * radialDeriv (fun _ : X ↦ (1 : ℝ)) ((1 / 2 : ℝ) • ζ.1) =
          (2 * (k : ℝ) * (1 / 2 : ℝ) ^ (2 * k)) * (MvPolynomial.eval ζ.1 p) ^ 2 := by
        intro ζ
        rw [radialDeriv_const, mul_zero, sub_zero, radialDeriv_eval_homogeneous hp2_hom]
        dsimp only [v]
        have hsm : ((1 / 2 : ℝ) • ζ.1).ofLp = (1 / 2 : ℝ) • (ζ.1).ofLp := rfl
        rw [hsm]
        have hev := hp2_hom.eval_smul (1 / 2 : ℝ) (ζ.1).ofLp
        simp only [map_mul, sq] at hev ⊢
        rw [hev]; push_cast; ring
      simp_rw [hpt]
      rw [integral_const_mul]
      have hpow : (1 / 2 : ℝ) ^ (n - 2) * (1 / 2 : ℝ) ^ (2 * k) =
          (1 / 2 : ℝ) ^ (2 * k + n - 2) := by
        rw [← pow_add, show n - 2 + 2 * k = 2 * k + n - 2 by omega]
      linear_combination (2 * (k : ℝ) *
        ∫ ζ : sphere (0 : X) 1, (MvPolynomial.eval ζ.1 p) ^ 2 ∂μS) * hpow
    have hΔv : ∀ x : X,
        Δ v x = 2 * ∑ i : Fin n, (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2 := by
      intro x
      have h := congrFun (MvPolynomial.laplacian_eval_euclidean (p * p)) x
      change Δ v x = MvPolynomial.eval x (MvPolynomial.laplacian (p * p)) at h
      rw [h, MvPolynomial.laplacian_mul, hp_lap, zero_mul, mul_zero, zero_add, add_zero,
        map_mul, map_ofNat, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, sq]
    let g_ball : X → ℝ :=
      fun x ↦ 2 * ∑ i : Fin n, (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2
    have hg_cont : Continuous g_ball :=
      continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        ((AnalyticOnNhd.eval_continuousLinearMap
          (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
          (MvPolynomial.pderiv i p)).contDiff (n := ∞) |>.continuous).pow 2)
    have hg_int : IntegrableOn g_ball (ball (0 : X) (1 / 2)) :=
      (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (1 / 2))).mono_set
        ball_subset_closedBall
    have hRHS : ∫ x in ball (0 : X) (1 / 2),
          (u x * tAlphaOp 0 v x - v x * tAlphaOp 0 u x) * (1 - ‖x‖ ^ 2) ^ (-(0 : ℝ) - 1) =
        2 * ((1 / 2 : ℝ) ^ (2 * k + n - 2) / (2 * (k : ℝ) + n - 2)) *
          ∑ i : Fin n, ∫ ζ : sphere (0 : X) 1,
            (MvPolynomial.eval ζ.1 (MvPolynomial.pderiv i p)) ^ 2 ∂μS := by
      have hstep1 : ∫ x in ball (0 : X) (1 / 2),
            (u x * tAlphaOp 0 v x - v x * tAlphaOp 0 u x) * (1 - ‖x‖ ^ 2) ^ (-(0 : ℝ) - 1) =
          ∫ x in ball (0 : X) (1 / 2), g_ball x := by
        refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
        have hx1 : x ∈ ball (0 : X) 1 := ball_subset_ball (by norm_num) hx
        have hpos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hx1, norm_nonneg x]
        rw [show u x = 1 from rfl, one_mul, tAlphaOp_const, tAlphaOp_zero_param, hΔv x]
        simp only [mul_zero, sub_zero, show -(0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one]
        dsimp only [g_ball]
        field_simp [hpos.ne']
        ring
      rw [hstep1]
      have hnt : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [X]; omega)
      rw [TauCeti.setIntegral_ball_eq_integral_Ioo_setIntegral_sphere (0 : X) (1 / 2) hg_int]
      have hsph_fn : ∀ s ∈ Ioo (0 : ℝ) (1 / 2 : ℝ),
          ∫ y in sphere (0 : X) s, g_ball y ∂μHE[Module.finrank ℝ X - 1] =
            2 * s ^ (2 * k + n - 3) *
              ∑ i : Fin n, ∫ ζ : sphere (0 : X) 1,
                (MvPolynomial.eval ζ.1 (MvPolynomial.pderiv i p)) ^ 2 ∂μS := by
        intro s hs
        rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one
          (Module.finrank ℝ X - 1) (0 : X) hs.1,
          TauCeti.euclideanHausdorffMeasure_restrict_sphere,
          (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map,
          finrank_euclideanSpace_fin, smul_eq_mul]
        have hpt : ∀ ζ : sphere (0 : X) 1, g_ball (0 + s • ζ.1) =
            2 * s ^ (2 * (k - 1)) *
              ∑ i : Fin n, (MvPolynomial.eval ζ.1 (MvPolynomial.pderiv i p)) ^ 2 := by
          intro ζ
          simp only [zero_add, g_ball, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsm : (s • ζ.1).ofLp = s • (ζ.1).ofLp := rfl
          rw [hsm]
          have hev := hp_hom.pderiv (i := i) |>.eval_smul s (ζ.1).ofLp
          simp only at hev
          rw [hev, mul_pow, ← pow_mul, mul_comm (k - 1) 2]
          ring
        have hint_sq : ∀ i : Fin n, Integrable
            (fun ζ : sphere (0 : X) 1 ↦ (MvPolynomial.eval ζ.1 (MvPolynomial.pderiv i p)) ^ 2) μS :=
          fun i ↦ ((continuous_sphere_eval_mvPolynomial
            (MvPolynomial.pderiv i p)).pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        simp_rw [hpt]
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_sq i]
        have hpow : s ^ (n - 1) * (2 * s ^ (2 * (k - 1))) = 2 * s ^ (2 * k + n - 3) := by
          rw [show s ^ (n - 1) * (2 * s ^ (2 * (k - 1))) =
            2 * (s ^ (n - 1) * s ^ (2 * (k - 1))) by ring, ← pow_add,
            show n - 1 + 2 * (k - 1) = 2 * k + n - 3 by omega]
        rw [← mul_assoc, hpow]
      rw [setIntegral_congr_fun measurableSet_Ioo hsph_fn, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul, integral_pow]
      have hsucc : 2 * k + n - 3 + 1 = 2 * k + n - 2 := by omega
      have hcast : ((2 * k + n - 3 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + (n : ℝ) - 2 := by
        have h2 : ((2 * k + n - 2 : ℕ) : ℝ) = 2 * (k : ℝ) + (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul]; norm_num
        rw [← h2, ← hsucc]; push_cast; rfl
      rw [hsucc, hcast, zero_pow (by omega), sub_zero]
    rw [hLHS, hRHS] at hgreen
    have h2k_pos : 0 < 2 * (k : ℝ) + (n : ℝ) - 2 := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
      linarith
    have hmul := congrArg (fun z : ℝ ↦ (2 * (k : ℝ) + n - 2) * z) hgreen
    dsimp only at hmul
    field_simp [h2k_pos.ne'] at hmul
    exact hmul.symm

private lemma norm_toLp_pderiv_le {n : ℕ} (hn : 2 ≤ n) {k : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k)
    (i : Fin n) :
    ‖ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ
        (MvPolynomial.sphereEval (MvPolynomial.pderiv i p))‖ ≤
      (2 * (k : ℝ) + n) *
        ‖ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ
          (MvPolynomial.sphereEval p)‖ := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  have hsq : ∀ q : MvPolynomial (Fin n) ℝ,
      ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval q)‖ ^ 2 =
        ∫ ζ : sphere (0 : X) 1, (MvPolynomial.eval ζ.1 q) ^ 2 ∂μS := fun q ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_toSphere_eq_integral]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by
      simp [MvPolynomial.sphereEval_apply, sq])
  have hle_sum : ∫ ζ : sphere (0 : X) 1,
        (MvPolynomial.eval ζ.1 (MvPolynomial.pderiv i p)) ^ 2 ∂μS ≤
      ∑ j : Fin n, ∫ ζ : sphere (0 : X) 1,
        (MvPolynomial.eval ζ.1 (MvPolynomial.pderiv j p)) ^ 2 ∂μS :=
    Finset.single_le_sum
      (f := fun j : Fin n ↦
        ∫ ζ : sphere (0 : X) 1, (MvPolynomial.eval ζ.1 (MvPolynomial.pderiv j p)) ^ 2 ∂μS)
      (fun j _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
  rw [sum_integral_pderiv_sq_eq hn hp, ← hsq (MvPolynomial.pderiv i p), ← hsq p] at hle_sum
  have hcoeff : (k : ℝ) * (2 * (k : ℝ) + n - 2) ≤ (2 * (k : ℝ) + n) ^ 2 := by
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    nlinarith
  have hsq_le :
      ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval (MvPolynomial.pderiv i p))‖ ^ 2 ≤
        ((2 * (k : ℝ) + n) * ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval p)‖) ^ 2 := by
    rw [mul_pow]
    exact hle_sum.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))
  set a : ℝ := ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval (MvPolynomial.pderiv i p))‖
  set b : ℝ := (2 * (k : ℝ) + n) * ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval p)‖
  change a ≤ b
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := mul_nonneg (by positivity) (norm_nonneg _)
  nlinarith

private lemma norm_eval_harmonic_le_on_closedBall {n : ℕ} (hn : 2 ≤ n) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ k : ℕ, ∀ p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        |MvPolynomial.eval x p| ≤ C₀ * ((k : ℝ) + 1) ^ n *
          ‖ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ
            (MvPolynomial.sphereEval p)‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  have hvol_pos : 0 < μS.real univ := by
    rw [Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    have hpos : 0 < 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) :=
      div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
        (Real.Gamma_pos_of_pos (by linarith))
    rw [ENNReal.toReal_ofReal hpos.le]; exact hpos
  refine ⟨Real.sqrt (μS.real univ)⁻¹, Real.sqrt_nonneg _, fun k p hp x hx ↦ ?_⟩
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin n) k :=
    ⟨MvPolynomial.sphereEval p, MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hp⟩
  have hnik := MvPolynomial.norm_le_sqrt_finrank_mul_norm_toLp k Y
  have hnorm_unif :
      ‖ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure X) ℝ (Y : C(_, ℝ))‖ =
        Real.sqrt (μS.real univ)⁻¹ *
          ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval p)‖ := by
    have hsq_u : ‖ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure X) ℝ
          (Y : C(_, ℝ))‖ ^ 2 =
        (μS.real univ)⁻¹ * ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval p)‖ ^ 2 := by
      have h1 : ‖ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure X) ℝ
            (Y : C(_, ℝ))‖ ^ 2 =
          ∫ ζ : sphere (0 : X) 1, (MvPolynomial.eval ζ.1 p) ^ 2
            ∂TauCeti.Probability.uniformSphereMeasure X := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(MvPolynomial.sphereEval p).coeFn_toAEEqFun
          (TauCeti.Probability.uniformSphereMeasure X)] with ζ hζ
        simp only [Y, sq]
        rw [RCLike.inner_apply, conj_trivial, show (ContinuousMap.toLp 2
          (TauCeti.Probability.uniformSphereMeasure X) ℝ (MvPolynomial.sphereEval p) :
            sphere (0 : X) 1 → ℝ) ζ = MvPolynomial.sphereEval p ζ from hζ,
          MvPolynomial.sphereEval_apply]
      have h2 : ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval p)‖ ^ 2 =
          ∫ ζ : sphere (0 : X) 1, (MvPolynomial.eval ζ.1 p) ^ 2 ∂μS := by
        rw [← real_inner_self_eq_norm_sq, inner_toLp_toSphere_eq_integral]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ by
          simp [MvPolynomial.sphereEval_apply, sq])
      rw [h1, h2, TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
        ENNReal.toReal_inv, smul_eq_mul, Measure.real]
    have hnonneg : 0 ≤ Real.sqrt (μS.real univ)⁻¹ *
        ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval p)‖ := by positivity
    nlinarith [sq_nonneg (‖ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure X) ℝ
        (Y : C(_, ℝ))‖ - Real.sqrt (μS.real univ)⁻¹ *
          ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval p)‖),
      Real.sq_sqrt (inv_nonneg.mpr hvol_pos.le),
      norm_nonneg (ContinuousMap.toLp 2 (TauCeti.Probability.uniformSphereMeasure X) ℝ
        (Y : C(_, ℝ)))]
  have hfin_le : Real.sqrt (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ k)) ≤
      ((k : ℝ) + 1) ^ n := by
    have h1 : (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ k) : ℝ) ≤
        ((k : ℝ) + 1) ^ n := by exact_mod_cast finrank_harmonicSubmodule_le_pow n k
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ n := one_le_pow₀ (by linarith)
    calc Real.sqrt (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ k))
        ≤ Real.sqrt (((k : ℝ) + 1) ^ n) := Real.sqrt_le_sqrt h1
      _ ≤ ((k : ℝ) + 1) ^ n := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hsph_bound : ‖(Y : C(sphere (0 : X) 1, ℝ))‖ ≤
      Real.sqrt (μS.real univ)⁻¹ * ((k : ℝ) + 1) ^ n *
        ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval p)‖ := by
    rw [hnorm_unif] at hnik
    have h1 := hnik.trans (mul_le_mul_of_nonneg_right hfin_le (by positivity))
    linarith
  have heval_le : |MvPolynomial.eval x p| ≤ ‖(Y : C(sphere (0 : X) 1, ℝ))‖ := by
    obtain ⟨hp_hom, _⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
    by_cases hx0 : x = 0
    · subst hx0
      rcases eq_or_ne k 0 with rfl | hk0
      · have hC : p = MvPolynomial.C (p.coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
            ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin n)).mpr hp_hom)
        let e0 : sphere (0 : X) 1 := ⟨EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩,
          mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 _)⟩
        have heq : MvPolynomial.eval (0 : X) p = (Y : C(_, ℝ)) e0 := by
          conv_lhs => rw [hC]
          conv_rhs => dsimp [Y]; rw [MvPolynomial.sphereEval_apply, hC]
          simp
        rw [heq]
        rw [← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (Y : C(sphere (0 : X) 1, ℝ)) e0
      · have h0 : MvPolynomial.eval (0 : X) p = 0 := by
          have := hp_hom.eval_smul (0 : ℝ) (0 : X).ofLp
          simpa [zero_pow hk0] using this
        rw [h0, abs_zero]; exact norm_nonneg _
    · have hnorm_le : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      let ζx : sphere (0 : X) 1 :=
        ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx0)⟩
      have hev := hp_hom.eval_eq_norm_pow_mul_sphereEval hx0
      change MvPolynomial.eval x p = ‖x‖ ^ k * (Y : C(sphere (0 : X) 1, ℝ)) ζx at hev
      rw [hev, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg x) k)]
      have hpow1 : ‖x‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg x) hnorm_le
      have hYle : |(Y : C(sphere (0 : X) 1, ℝ)) ζx| ≤ ‖(Y : C(sphere (0 : X) 1, ℝ))‖ := by
        rw [← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (Y : C(sphere (0 : X) 1, ℝ)) ζx
      calc ‖x‖ ^ k * |(Y : C(sphere (0 : X) 1, ℝ)) ζx|
          ≤ 1 * ‖(Y : C(sphere (0 : X) 1, ℝ))‖ :=
            mul_le_mul hpow1 hYle (abs_nonneg _) zero_le_one
        _ = ‖(Y : C(sphere (0 : X) 1, ℝ))‖ := one_mul _
  exact heval_le.trans hsph_bound

private lemma norm_iteratedFDeriv_succ_le_sum_single {n j : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ (j + 1) g x‖ ≤
      ∑ i : Fin n, ‖iteratedFDeriv ℝ j
        (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)) x‖ := by
  let X := EuclideanSpace ℝ (Fin n)
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun m ↦ ?_
  have hlast : m (Fin.last j) =
      ∑ i : Fin n, m (Fin.last j) i • EuclideanSpace.single i (1 : ℝ) := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have hstep : iteratedFDeriv ℝ (j + 1) g x m =
      ∑ i : Fin n, m (Fin.last j) i *
        iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)) x (Fin.init m) := by
    conv_lhs => rw [iteratedFDeriv_succ_apply_right, hlast, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    let evalCLM : (X →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
    have hcomp := evalCLM.iteratedFDeriv_comp_left
      ((hg.fderiv_right (m := (j : ℕ∞)) (by simp)).contDiffAt (x := x)) (i := j) le_rfl
    have hval := congrArg (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) ℝ ↦
      L (Fin.init m)) hcomp
    simpa [evalCLM, Function.comp_def] using hval.symm
  rw [hstep]
  calc ‖∑ i : Fin n, m (Fin.last j) i *
          iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)) x (Fin.init m)‖
      ≤ ∑ i : Fin n, ‖m (Fin.last j) i *
          iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)) x (Fin.init m)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ‖m (Fin.last j)‖ *
          (‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)) x‖ *
            ∏ r : Fin j, ‖Fin.init m r‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (PiLp.norm_apply_le (m (Fin.last j)) i)
          (ContinuousMultilinearMap.le_opNorm _ _) (norm_nonneg _) (norm_nonneg _)
    _ = (∑ i : Fin n, ‖iteratedFDeriv ℝ j
          (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1)) x‖) * ∏ r : Fin (j + 1), ‖m r‖ := by
        rw [Fin.prod_univ_castSucc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.init_def]; ring

/-- Uniform polynomial-in-degree bound for the $j$-th Fréchet derivative of a degree-$k$
homogeneous harmonic polynomial $p$ on the closed unit ball $\overline{\mathbb{B}^n}$ ($n \ge 2$),
in terms of its $L^2(\mathbb{S}^{n-1})$ norm. -/
theorem norm_iteratedFDeriv_eval_harmonic_le {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖iteratedFDeriv ℝ j (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y p) x‖ ≤
          C * ((k : ℝ) + 1) ^ (n + j) *
            ‖ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ
              (MvPolynomial.sphereEval p)‖ := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  induction j with
  | zero =>
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := norm_eval_harmonic_le_on_closedBall hn
    refine ⟨C₀, hC₀_nn, fun k p hp x hx ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, add_zero]
    exact hC₀ k p hp x hx
  | succ j ih =>
    obtain ⟨C, hC_nn, hC⟩ := ih
    refine ⟨(n : ℝ) * ((n : ℝ) + 2) * C, by positivity, fun k p hp x hx ↦ ?_⟩
    have hp_cd : ContDiff ℝ ∞ (fun y : X ↦ MvPolynomial.eval y p) :=
      (AnalyticOnNhd.eval_continuousLinearMap
        (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap p).contDiff
    have hstep := norm_iteratedFDeriv_succ_le_sum_single (j := j) hp_cd x
    have hstep' : ‖iteratedFDeriv ℝ (j + 1) (fun y : X ↦ MvPolynomial.eval y p) x‖ ≤
        ∑ i : Fin n,
          ‖iteratedFDeriv ℝ j (fun y : X ↦ MvPolynomial.eval y (MvPolynomial.pderiv i p)) x‖ := by
      refine hstep.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
      congr 2
      ext y
      exact MvPolynomial.fderiv_eval_euclidean_single p y i
    refine hstep'.trans ?_
    have hterm : ∀ i : Fin n,
        ‖iteratedFDeriv ℝ j (fun y : X ↦ MvPolynomial.eval y (MvPolynomial.pderiv i p)) x‖ ≤
          (((n : ℝ) + 2) * C) * ((k : ℝ) + 1) ^ (n + (j + 1)) *
            ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval p)‖ := by
      intro i
      have h1 := hC (k - 1) (MvPolynomial.pderiv i p) (pderiv_mem_harmonicSubmodule hp i) x hx
      have h2 := norm_toLp_pderiv_le hn hp i
      have hk_le : ((k - 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by
        have : k - 1 ≤ k := Nat.sub_le k 1
        exact_mod_cast Nat.add_le_add_right this 1
      have hpow_le : (((k - 1 : ℕ) : ℝ) + 1) ^ (n + j) ≤ ((k : ℝ) + 1) ^ (n + j) :=
        pow_le_pow_left₀ (by positivity) hk_le _
      have hlin : 2 * (k : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 2) * ((k : ℝ) + 1) := by
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      calc ‖iteratedFDeriv ℝ j (fun y : X ↦ MvPolynomial.eval y (MvPolynomial.pderiv i p)) x‖
          ≤ C * (((k - 1 : ℕ) : ℝ) + 1) ^ (n + j) *
              ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval (MvPolynomial.pderiv i p))‖ := h1
        _ ≤ C * ((k : ℝ) + 1) ^ (n + j) *
              ((2 * (k : ℝ) + (n : ℝ)) *
                ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval p)‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hC_nn) h2 (norm_nonneg _) (by positivity)
        _ ≤ C * ((k : ℝ) + 1) ^ (n + j) *
              (((n : ℝ) + 2) * ((k : ℝ) + 1) *
                ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval p)‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlin (norm_nonneg _)) (by positivity)
        _ = ((n : ℝ) + 2) * C * ((k : ℝ) + 1) ^ (n + (j + 1)) *
              ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval p)‖ := by
            rw [show n + (j + 1) = (n + j) + 1 by omega, pow_succ]; ring
    calc ∑ i : Fin n,
          ‖iteratedFDeriv ℝ j (fun y : X ↦ MvPolynomial.eval y (MvPolynomial.pderiv i p)) x‖
        ≤ ∑ _i : Fin n, ((n : ℝ) + 2) * C * ((k : ℝ) + 1) ^ (n + (j + 1)) *
            ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval p)‖ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) * ((n : ℝ) + 2) * C * ((k : ℝ) + 1) ^ (n + (j + 1)) *
            ‖ContinuousMap.toLp 2 μS ℝ (MvPolynomial.sphereEval p)‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end HarmonicDerivativeBounds

end Papers.arxiv_2410_01271
