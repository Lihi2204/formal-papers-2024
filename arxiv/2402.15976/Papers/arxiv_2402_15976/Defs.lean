module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suliang Si, "Increasing stability in the
   n-dimensional inverse source problem with multi-frequencies", arXiv:2402.15976 (v1),
   https://arxiv.org/abs/2402.15976v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Sobolev.Wkp.Restriction
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Core Carriers and Definitions for the Multi-Frequency Inverse Source Problem

This module defines the geometric, Sobolev, PDE, Dirichlet-to-Neumann, Fourier, and complex-sector
carriers for the $n$-dimensional multi-frequency Helmholtz inverse source problem, together with
the Plancherel low/high-frequency energy decomposition and basic norm estimates.

## Main declarations

* `Papers.arxiv_2402_15976.ballOpens`: open Euclidean ball $B_R = \{x \in \mathbb{R}^n :
  \|x\| < R\}$ as an `Opens (EuclideanSpace ℝ (Fin n))`.
* `Papers.arxiv_2402_15976.MemSourceClass`, `Papers.arxiv_2402_15976.sourceClass`: complex
  Sobolev source class $\mathcal{C}_{M,d}$ of functions $f \in H^{2d}(\mathbb{R}^n; \mathbb{C})$
  with $\mathrm{tsupport}(f) \subseteq B_R$ and $\|f\|_{H^{2d}(B_R)} \le M$.
* `Papers.arxiv_2402_15976.radialDeriv`,
  `Papers.arxiv_2402_15976.SatisfiesSommerfeldRadiation`,
  `Papers.arxiv_2402_15976.IsRadiatedHelmholtzSolution`,
  `Papers.arxiv_2402_15976.IsExteriorHelmholtzSolution`: radial/normal derivative, uniform
  Sommerfeld radiation condition, whole-space radiated Helmholtz wave field, and exterior
  Dirichlet boundary-value problem outside $B_R$.
* `Papers.arxiv_2402_15976.helmholtzDtN`,
  `Papers.arxiv_2402_15976.boundaryObservation`,
  `Papers.arxiv_2402_15976.multiFreqDiscrepancy`: exterior Dirichlet-to-Neumann map
  $\mathcal{B}_k$, boundary functional $\|v(\cdot, k)\|_{\partial B_R}$, and multi-frequency
  data discrepancy $\epsilon$.
* `Papers.arxiv_2402_15976.angularFourier`,
  `Papers.arxiv_2402_15976.lowFreqIntegral`,
  `Papers.arxiv_2402_15976.analyticLowFreqIntegral`,
  `Papers.arxiv_2402_15976.highFreqIntegral`: angular-frequency Fourier transform
  $\widehat{f}(\xi) = \int_{\mathbb{R}^n} f(x) e^{-i \langle \xi, x\rangle}\,dx$, low-frequency
  energy $I_1(s)$ and its entire complex extension, and high-frequency tail $I_2(s)$.
* `Papers.arxiv_2402_15976.plancherel_angularFourier_split`: Plancherel splitting
  $(2\pi)^n \int_{\mathbb{R}^n} \|f(x)\|^2\,dx = I_1(s) + I_2(s)$.
* `Papers.arxiv_2402_15976.sectorS`, `Papers.arxiv_2402_15976.IsStabilityExponentBound`:
  open complex sector $S = \{z \in \mathbb{C} \setminus \{0\} : -\pi/4 < \arg z < \pi/4\}$ and
  harmonic-measure lower-bound condition for the stability exponent $\mu$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.15976v1`):
* `\label{u}` and (1.2) (`main.tex:119-128`) — `radialDeriv`, `SatisfiesSommerfeldRadiation`,
  `IsRadiatedHelmholtzSolution`.
* `\label{u2}` and DtN reformulation (`main.tex:131-146`) — `IsExteriorHelmholtzSolution`,
  `helmholtzDtN`.
* Section 2 `\label{Man}` (`main.tex:176-189`) — `MemSourceClass`, `sourceClass`,
  `boundaryObservation`, `multiFreqDiscrepancy`.
* Section 3 `\label{Inc}`, `\label{right}` (`main.tex:209-303`, `353`, `365-368`) —
  `angularFourier`, `lowFreqIntegral`, `analyticLowFreqIntegral`, `highFreqIntegral`,
  `plancherel_angularFourier_split`, `sectorS`, `IsStabilityExponentBound`.

## Formalization Notes

None in the carrier definitions; statement-level homogeneity and two-constants discrepancies in
downstream estimates are documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_15976

open Complex Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform Real Topology

/-- Open Euclidean ball $B_R = \{x \in \mathbb{R}^n : \|x\| < R\}$ centered at the origin as an
open subset of `EuclideanSpace ℝ (Fin n)`. -/
def ballOpens (n : ℕ) (R : ℝ) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Metric.ball 0 R, Metric.isOpen_ball⟩

theorem ballOpens_def (n : ℕ) (R : ℝ) :
    ballOpens n R = ⟨Metric.ball 0 R, Metric.isOpen_ball⟩ := by
  rfl

@[simp]
theorem coe_ballOpens (n : ℕ) (R : ℝ) :
    (ballOpens n R : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 R := by
  rfl

/-- Membership in the complex-valued Sobolev source class $\mathcal{C}_{M,d}$ on $B_R \subset
\mathbb{R}^n$: $f : \mathbb{R}^n \to \mathbb{C}$ has topological support contained in $B_R$, its
real and imaginary parts belong to the whole-space weak Sobolev space $W^{2d,2}(\mathbb{R}^n)$,
and the restricted $H^{2d}(B_R)$ norm satisfies $\|f\|_{H^{2d}(B_R)} \le M$. -/
def MemSourceClass {n : ℕ} (R M : ℝ) (d : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  tsupport f ⊆ Metric.ball 0 R ∧
    ∃ (wRe wIm : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 (2 * d)),
      (TauCeti.Wkp.value (2 * d) wRe : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x ↦ (f x).re) ∧
      (TauCeti.Wkp.value (2 * d) wIm : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
            ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
        (fun x ↦ (f x).im) ∧
      ‖TauCeti.Wkp.restrictL (le_top : ballOpens n R ≤ ⊤) (2 * d) wRe‖ ^ 2 +
        ‖TauCeti.Wkp.restrictL (le_top : ballOpens n R ≤ ⊤) (2 * d) wIm‖ ^ 2 ≤ M ^ 2

@[simp]
theorem memSourceClass_iff {n : ℕ} {R M : ℝ} {d : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ} :
    MemSourceClass R M d f ↔
      tsupport f ⊆ Metric.ball 0 R ∧
        ∃ (wRe wIm : TauCeti.Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 (2 * d)),
          (TauCeti.Wkp.value (2 * d) wRe : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
              (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
                ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
            (fun x ↦ (f x).re) ∧
          (TauCeti.Wkp.value (2 * d) wIm : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
              (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
                ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))]
            (fun x ↦ (f x).im) ∧
          ‖TauCeti.Wkp.restrictL (le_top : ballOpens n R ≤ ⊤) (2 * d) wRe‖ ^ 2 +
            ‖TauCeti.Wkp.restrictL (le_top : ballOpens n R ≤ ⊤) (2 * d) wIm‖ ^ 2 ≤ M ^ 2 := by
  rfl

/-- Set presentation $\mathcal{C}_{M,d}$ of complex-valued compactly supported $H^{2d}$ sources in
$B_R$ bounded in $H^{2d}(B_R)$ by $M$. -/
def sourceClass (n : ℕ) (R M : ℝ) (d : ℕ) : Set (EuclideanSpace ℝ (Fin n) → ℂ) :=
  {f | MemSourceClass R M d f}

theorem sourceClass_def (n : ℕ) (R M : ℝ) (d : ℕ) :
    sourceClass n R M d = {f | MemSourceClass R M d f} := by
  rfl

@[simp]
theorem mem_sourceClass_iff {n : ℕ} {R M : ℝ} {d : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ} :
    f ∈ sourceClass n R M d ↔ MemSourceClass R M d f := by
  rfl

/-- Radial directional derivative $\partial_r u(x) = Du(x)(\|x\|^{-1} x)$, which coincides with the
outward unit normal derivative $\partial_\nu u(x)$ on every origin-centered sphere $\partial B_r$
($r > 0$). -/
def radialDeriv {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  fderiv ℝ u x (‖x‖⁻¹ • x)

theorem radialDeriv_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℂ) :
    radialDeriv u = fun x ↦ fderiv ℝ u x (‖x‖⁻¹ • x) := by
  rfl

@[simp]
theorem radialDeriv_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    radialDeriv u x = fderiv ℝ u x (‖x‖⁻¹ • x) := by
  rfl

/-- Outgoing Sommerfeld radiation condition in $\mathbb{R}^n$ at wave number $k$:
$\|x\|^{(n-1)/2} \|\partial_r u(x) - i k u(x)\| \to 0$ uniformly in all directions as
$\|x\| \to +\infty$. -/
def SatisfiesSommerfeldRadiation {n : ℕ} (k : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  Tendsto
    (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ (((n : ℝ) - 1) / 2) * ‖radialDeriv u x - Complex.I * (k : ℂ) * u x‖)
    (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0)

@[simp]
theorem satisfiesSommerfeldRadiation_iff {n : ℕ} {k : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℂ} :
    SatisfiesSommerfeldRadiation k u ↔
      Tendsto
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖x‖ ^ (((n : ℝ) - 1) / 2) * ‖radialDeriv u x - Complex.I * (k : ℂ) * u x‖)
        (cocompact (EuclideanSpace ℝ (Fin n))) (𝓝 0) := by
  rfl

/-- Whole-space radiated wave field $u$ solving the inhomogeneous Helmholtz equation
$\Delta u(x) + k^2 u(x) = f(x)$ on $\mathbb{R}^n$ together with the outgoing Sommerfeld radiation
condition. -/
def IsRadiatedHelmholtzSolution {n : ℕ} (k : ℝ) (f u : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ContDiff ℝ 2 u ∧
    (∀ x : EuclideanSpace ℝ (Fin n), Δ u x + (k : ℂ) ^ 2 * u x = f x) ∧
    SatisfiesSommerfeldRadiation k u

@[simp]
theorem isRadiatedHelmholtzSolution_iff {n : ℕ} {k : ℝ} {f u : EuclideanSpace ℝ (Fin n) → ℂ} :
    IsRadiatedHelmholtzSolution k f u ↔
      ContDiff ℝ 2 u ∧
        (∀ x : EuclideanSpace ℝ (Fin n), Δ u x + (k : ℂ) ^ 2 * u x = f x) ∧
        SatisfiesSommerfeldRadiation k u := by
  rfl

/-- Outgoing solution $w$ to the exterior Dirichlet Helmholtz boundary-value problem outside
$B_R$: $w$ is $C^2$ at every point outside the open ball $B_R$, solves $\Delta w + k^2 w = 0$ on
$\mathbb{R}^n \setminus \overline{B_R}$, matches the Dirichlet datum $g$ on $\partial B_R$, and
satisfies the outgoing Sommerfeld radiation condition at infinity. -/
def IsExteriorHelmholtzSolution {n : ℕ} (R k : ℝ) (g w : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  (∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ContDiffAt ℝ 2 w x) ∧
    (∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      Δ w x + (k : ℂ) ^ 2 * w x = 0) ∧
    (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R, w x = g x) ∧
    SatisfiesSommerfeldRadiation k w

@[simp]
theorem isExteriorHelmholtzSolution_iff {n : ℕ} {R k : ℝ}
    {g w : EuclideanSpace ℝ (Fin n) → ℂ} :
    IsExteriorHelmholtzSolution R k g w ↔
      (∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R, ContDiffAt ℝ 2 w x) ∧
        (∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
          Δ w x + (k : ℂ) ^ 2 * w x = 0) ∧
        (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R, w x = g x) ∧
        SatisfiesSommerfeldRadiation k w := by
  rfl

/-- Exterior Helmholtz Dirichlet-to-Neumann (DtN) map $\mathcal{B}_k$ on $\partial B_R$: maps a
boundary trace $g$ admitting an outgoing exterior Helmholtz extension $w$ to its outward normal
derivative $\partial_\nu w$ (and to $0$ off the solvable domain). By Rellich exterior normal
uniqueness, the boundary values on $\partial B_R$ do not depend on the choice of outgoing
extension $w$. -/
def helmholtzDtN {n : ℕ} (R k : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ := by
  classical
  exact if h : ∃ w, IsExteriorHelmholtzSolution R k g w then radialDeriv h.choose else 0

/-- Unfolding characterization of `helmholtzDtN` when an outgoing exterior Helmholtz extension
exists. -/
theorem helmholtzDtN_of_exists {n : ℕ} {R k : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : ∃ w, IsExteriorHelmholtzSolution R k g w) :
    helmholtzDtN R k g = radialDeriv h.choose ∧
      IsExteriorHelmholtzSolution R k g h.choose := by
  refine ⟨?_, h.choose_spec⟩
  unfold helmholtzDtN
  split_ifs
  rfl

/-- Boundary observation functional $\|v(\cdot, k)\|_{\partial B_R} =
\int_{\partial B_R} (\|\mathcal{B}_k v(x)\|^2 + k^2 \|v(x)\|^2)\,ds(x)$ integrated with respect to
the $(n-1)$-dimensional Euclidean Hausdorff surface measure on $\partial B_R$. -/
def boundaryObservation {n : ℕ} (R k : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R,
    (‖helmholtzDtN R k v x‖ ^ 2 + k ^ 2 * ‖v x‖ ^ 2) ∂μHE[n - 1]

theorem boundaryObservation_def {n : ℕ} (R k : ℝ) (v : EuclideanSpace ℝ (Fin n) → ℂ) :
    boundaryObservation R k v =
      ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R,
        (‖helmholtzDtN R k v x‖ ^ 2 + k ^ 2 * ‖v x‖ ^ 2) ∂μHE[n - 1] := by
  rfl

/-- Multi-frequency boundary data discrepancy
$\epsilon = \left(\int_0^K k^{n-1} \|u(\cdot, k)\|_{\partial B_R}\,dk\right)^{1/2}$ over the
wavenumber interval $(0, K)$. -/
def multiFreqDiscrepancy {n : ℕ} (R K : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  Real.sqrt (∫ k in Set.Ioo 0 K, k ^ (n - 1) * boundaryObservation R k (u k))

theorem multiFreqDiscrepancy_def {n : ℕ} (R K : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℂ) :
    multiFreqDiscrepancy R K u =
      Real.sqrt (∫ k in Set.Ioo 0 K, k ^ (n - 1) * boundaryObservation R k (u k)) := by
  rfl

/-- Angular-frequency Fourier transform
$\widehat{f}(\xi) = \int_{\mathbb{R}^n} f(x) e^{-i \langle \xi, x\rangle_{\mathbb{R}}}\,dx$. -/
def angularFourier {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin n), f x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))

theorem angularFourier_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    angularFourier f =
      fun ξ ↦ ∫ x : EuclideanSpace ℝ (Fin n), f x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) := by
  rfl

@[simp]
theorem angularFourier_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    angularFourier f ξ =
      ∫ x : EuclideanSpace ℝ (Fin n), f x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) := by
  rfl

/-- Low-frequency Fourier energy $I_1(s) = \int_{\|\xi\| \le s} \|\widehat{f}(\xi)\|^2\,d\xi$ for
real cutoffs $s$. -/
def lowFreqIntegral {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) (s : ℝ) : ℝ :=
  ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) s, ‖angularFourier f ξ‖ ^ 2

theorem lowFreqIntegral_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) (s : ℝ) :
    lowFreqIntegral f s =
      ∫ ξ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) s, ‖angularFourier f ξ‖ ^ 2 := by
  rfl

/-- Entire complex extension of the low-frequency Fourier energy $I_1(s)$ ($s \in \mathbb{C}$)
obtained by substituting $k = s t$, $t \in (0, 1)$, in spherical polar coordinates:
$$I_1(s) = \int_{\mathbb{S}^{n-1}} \int_0^1 s^n t^{n-1}
  \left(\int_{\mathbb{R}^n} f(x) e^{-i s t \langle \theta, x\rangle}\,dx\right)
  \left(\int_{\mathbb{R}^n} \overline{f(x)} e^{i s t \langle \theta, x\rangle}\,dx\right)
  dt\,d\sigma(\theta).$$ -/
def analyticLowFreqIntegral {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) (s : ℂ) : ℂ :=
  ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    (∫ t in Set.Ioo (0 : ℝ) 1,
      s ^ n * ((t : ℂ) ^ (n - 1)) *
        (∫ x : EuclideanSpace ℝ (Fin n),
          f x * Complex.exp
            (-Complex.I * s * (t : ℂ) * (⟪(θ : EuclideanSpace ℝ (Fin n)), x⟫_ℝ : ℂ))) *
        (∫ x : EuclideanSpace ℝ (Fin n),
          starRingEnd ℂ (f x) *
            Complex.exp
              (Complex.I * s * (t : ℂ) * (⟪(θ : EuclideanSpace ℝ (Fin n)), x⟫_ℝ : ℂ))))
    ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

theorem analyticLowFreqIntegral_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) (s : ℂ) :
    analyticLowFreqIntegral f s =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (∫ t in Set.Ioo (0 : ℝ) 1,
          s ^ n * ((t : ℂ) ^ (n - 1)) *
            (∫ x : EuclideanSpace ℝ (Fin n),
              f x * Complex.exp
                (-Complex.I * s * (t : ℂ) *
                  (⟪(θ : EuclideanSpace ℝ (Fin n)), x⟫_ℝ : ℂ))) *
            (∫ x : EuclideanSpace ℝ (Fin n),
              starRingEnd ℂ (f x) *
                Complex.exp
                  (Complex.I * s * (t : ℂ) *
                    (⟪(θ : EuclideanSpace ℝ (Fin n)), x⟫_ℝ : ℂ))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rfl

/-- High-frequency Fourier tail energy
$I_2(s) = \int_{\|\xi\| > s} \|\widehat{f}(\xi)\|^2\,d\xi$. -/
def highFreqIntegral {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) (s : ℝ) : ℝ :=
  ∫ ξ in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) s)ᶜ, ‖angularFourier f ξ‖ ^ 2

theorem highFreqIntegral_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ) (s : ℝ) :
    highFreqIntegral f s =
      ∫ ξ in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) s)ᶜ, ‖angularFourier f ξ‖ ^ 2 := by
  rfl

/-- Open right complex sector $S = \{z \in \mathbb{C} \setminus \{0\} :
-\frac{\pi}{4} < \arg z < \frac{\pi}{4}\}$. -/
def sectorS : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ -(Real.pi / 4) < z.arg ∧ z.arg < Real.pi / 4}

theorem sectorS_def :
    sectorS = {z : ℂ | z ≠ 0 ∧ -(Real.pi / 4) < z.arg ∧ z.arg < Real.pi / 4} := by
  rfl

@[simp]
theorem mem_sectorS_iff {z : ℂ} :
    z ∈ sectorS ↔ z ≠ 0 ∧ -(Real.pi / 4) < z.arg ∧ z.arg < Real.pi / 4 := by
  rfl

/-- Lower-bound specification for the harmonic-measure stability exponent $\mu$ on $(L, +\infty)$:
$\mu(s) \ge \frac{1}{2}$ on $(L, 2^{1/4} L)$ and
$\mu(s) \ge \frac{1}{\pi}\left((s / L)^4 - 1\right)^{-1/2}$ on $(2^{1/4} L, +\infty)$. -/
def IsStabilityExponentBound (L : ℝ) (μ : ℝ → ℝ) : Prop :=
  (∀ s ∈ Set.Ioo L ((2 : ℝ) ^ ((1 : ℝ) / 4) * L), (1 : ℝ) / 2 ≤ μ s) ∧
    (∀ s ∈ Set.Ioi ((2 : ℝ) ^ ((1 : ℝ) / 4) * L),
      (Real.pi)⁻¹ * (((s / L) ^ 4 - 1) ^ (-(1 : ℝ) / 2)) ≤ μ s)

@[simp]
theorem isStabilityExponentBound_iff {L : ℝ} {μ : ℝ → ℝ} :
    IsStabilityExponentBound L μ ↔
      (∀ s ∈ Set.Ioo L ((2 : ℝ) ^ ((1 : ℝ) / 4) * L), (1 : ℝ) / 2 ≤ μ s) ∧
        (∀ s ∈ Set.Ioi ((2 : ℝ) ^ ((1 : ℝ) / 4) * L),
          (Real.pi)⁻¹ * (((s / L) ^ 4 - 1) ^ (-(1 : ℝ) / 2)) ≤ μ s) := by
  rfl

/-! ### Basic Properties of `MemSourceClass`, `angularFourier`, and Plancherel Splitting -/

/-- Every source $f \in \mathcal{C}_{M,d}$ belongs to $L^1(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$
and satisfies $\int_{\mathbb{R}^n} \|f(x)\|^2\,dx \le M^2$. -/
theorem memLp_and_integral_norm_sq_le_of_memSourceClass {n : ℕ} {R M : ℝ} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : MemSourceClass R M d f) :
    Integrable f ∧ MemLp f 2 volume ∧ ∫ x, ‖f x‖ ^ 2 ≤ M ^ 2 := by
  rcases hf with ⟨hsupp, wRe, wIm, hRe, hIm, hnorm⟩
  let E := EuclideanSpace ℝ (Fin n)
  let U := ballOpens n R
  have hvol_top : (volume : Measure E).restrict ((⊤ : Opens E) : Set E) = volume := by
    simp
  have hRe_vol : (TauCeti.Wkp.value (2 * d) wRe : E → ℝ) =ᵐ[volume] fun x ↦ (f x).re := by
    simpa [hvol_top] using hRe
  have hIm_vol : (TauCeti.Wkp.value (2 * d) wIm : E → ℝ) =ᵐ[volume] fun x ↦ (f x).im := by
    simpa [hvol_top] using hIm
  have hRe_lp0 : MemLp (TauCeti.Wkp.value (2 * d) wRe : E → ℝ) 2 volume := by
    simpa [hvol_top] using Lp.memLp (TauCeti.Wkp.value (2 * d) wRe)
  have hIm_lp0 : MemLp (TauCeti.Wkp.value (2 * d) wIm : E → ℝ) 2 volume := by
    simpa [hvol_top] using Lp.memLp (TauCeti.Wkp.value (2 * d) wIm)
  have hRe_lp : MemLp (fun x : E ↦ (f x).re) 2 volume := hRe_lp0.ae_eq hRe_vol
  have hIm_lp : MemLp (fun x : E ↦ (f x).im) 2 volume := hIm_lp0.ae_eq hIm_vol
  have hf_eq : f = fun x : E ↦ ((f x).re : ℂ) + ((f x).im : ℂ) * Complex.I := by
    ext x; exact (Complex.re_add_im (f x)).symm
  have hf_lp : MemLp f 2 volume := by
    rw [hf_eq]
    exact hRe_lp.ofReal.add (hIm_lp.ofReal.mul_const Complex.I)
  have hf_int : Integrable f volume := by
    have hcb : Metric.ball (0 : E) R ⊆ Metric.closedBall 0 R := Metric.ball_subset_closedBall
    have hfin_cb : volume (Metric.closedBall (0 : E) R) < ⊤ :=
      (isCompact_closedBall (0 : E) R).measure_lt_top
    have : Fact (volume (Metric.closedBall (0 : E) R) < ⊤) := ⟨hfin_cb⟩
    have hint_on : IntegrableOn f (Metric.closedBall 0 R) volume :=
      (hf_lp.restrict (Metric.closedBall 0 R)).integrable one_le_two
    have hind : (Metric.closedBall (0 : E) R).indicator f = f := by
      ext x
      by_cases hx : x ∈ Metric.closedBall (0 : E) R
      · exact Set.indicator_of_mem hx f
      · rw [Set.indicator_of_notMem hx]
        exact (image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hcb (hsupp hm))).symm
    rw [← hind, integrable_indicator_iff measurableSet_closedBall]
    exact hint_on
  refine ⟨hf_int, hf_lp, ?_⟩
  let rRe := TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) (2 * d) wRe
  let rIm := TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) (2 * d) wIm
  have hRe_U : (TauCeti.Wkp.value (2 * d) rRe : E → ℝ) =ᵐ[volume.restrict (Metric.ball 0 R)]
      fun x ↦ (f x).re :=
    (TauCeti.Wkp.value_restrictL_ae (le_top : U ≤ ⊤) (2 * d) wRe).trans
      (ae_restrict_of_ae hRe_vol)
  have hIm_U : (TauCeti.Wkp.value (2 * d) rIm : E → ℝ) =ᵐ[volume.restrict (Metric.ball 0 R)]
      fun x ↦ (f x).im :=
    (TauCeti.Wkp.value_restrictL_ae (le_top : U ≤ ⊤) (2 * d) wIm).trans
      (ae_restrict_of_ae hIm_vol)
  have hsupp_zero : ∀ x ∉ Metric.ball (0 : E) R, ‖f x‖ ^ 2 = 0 := by
    intro x hx
    have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)
    simp [h0]
  have hint_sq : ∫ x : E, ‖f x‖ ^ 2 = ∫ x in Metric.ball (0 : E) R, ‖f x‖ ^ 2 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_zero).symm
  rw [hint_sq]
  have hnorm_split : ∀ x : E, ‖f x‖ ^ 2 = (f x).re ^ 2 + (f x).im ^ 2 := fun x ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp_rw [hnorm_split]
  have hint_re : IntegrableOn (fun x : E ↦ (f x).re ^ 2) (Metric.ball 0 R) volume :=
    (hRe_lp.restrict (Metric.ball 0 R)).integrable_sq
  have hint_im : IntegrableOn (fun x : E ↦ (f x).im ^ 2) (Metric.ball 0 R) volume :=
    (hIm_lp.restrict (Metric.ball 0 R)).integrable_sq
  rw [integral_add hint_re hint_im]
  have h1 : ∫ x in Metric.ball (0 : E) R, (f x).re ^ 2 ≤ ‖rRe‖ ^ 2 := by
    have heq : ∫ x in Metric.ball (0 : E) R, (f x).re ^ 2 =
        ∫ x, ‖TauCeti.Wkp.value (2 * d) rRe x‖ ^ 2 ∂volume.restrict U := by
      refine integral_congr_ae (hRe_U.symm.mono fun x hx ↦ ?_)
      simp [hx, Real.norm_eq_abs, sq_abs]
    rw [heq, MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (TauCeti.Wkp.norm_value_le (2 * d) rRe) 2
  have h2 : ∫ x in Metric.ball (0 : E) R, (f x).im ^ 2 ≤ ‖rIm‖ ^ 2 := by
    have heq : ∫ x in Metric.ball (0 : E) R, (f x).im ^ 2 =
        ∫ x, ‖TauCeti.Wkp.value (2 * d) rIm x‖ ^ 2 ∂volume.restrict U := by
      refine integral_congr_ae (hIm_U.symm.mono fun x hx ↦ ?_)
      simp [hx, Real.norm_eq_abs, sq_abs]
    rw [heq, MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (TauCeti.Wkp.norm_value_le (2 * d) rIm) 2
  exact (add_le_add h1 h2).trans hnorm

/-- Relation between the paper's angular-frequency Fourier transform $\widehat{f}(\xi)$ and
Mathlib's unitary Fourier transform $\mathcal{F} f$:
$\widehat{f}(\xi) = (\mathcal{F} f)((2\pi)^{-1} \xi)$. -/
theorem angularFourier_eq_fourier_smul {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    angularFourier f ξ = (𝓕 f) ((2 * Real.pi)⁻¹ • ξ) := by
  rw [angularFourier_apply, Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hexp : (((-2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) =
      -Complex.I * (⟪ξ, x⟫_ℝ : ℂ) := by
    rw [real_inner_smul_right, real_inner_comm x ξ]
    push_cast
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    field_simp [hpi]
  dsimp only
  rw [hexp, smul_eq_mul, mul_comm]

/-- Plancherel identity and low/high-frequency splitting for $f \in L^1(\mathbb{R}^n) \cap
L^2(\mathbb{R}^n)$:
$$(2\pi)^n \int_{\mathbb{R}^n} \|f(x)\|^2\,dx
  = \int_{\mathbb{R}^n} \|\widehat{f}(\xi)\|^2\,d\xi
  = I_1(s) + I_2(s).$$ -/
theorem plancherel_angularFourier_split {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf_int : Integrable f volume) (hf_lp : MemLp f 2 volume) (s : ℝ) :
    Integrable (fun ξ ↦ ‖angularFourier f ξ‖ ^ 2) volume ∧
      (2 * Real.pi) ^ n * (∫ x, ‖f x‖ ^ 2) = ∫ ξ, ‖angularFourier f ξ‖ ^ 2 ∧
      (∫ ξ, ‖angularFourier f ξ‖ ^ 2) = lowFreqIntegral f s + highFreqIntegral f s := by
  let E := EuclideanSpace ℝ (Fin n)
  let v : Lp ℂ 2 (volume : Measure E) := hf_lp.toLp f
  let fv : Lp ℂ 2 (volume : Measure E) := 𝓕 v
  have hvf : (v : E → ℂ) =ᵐ[volume] f := hf_lp.coeFn_toLp
  have hL : Continuous fun p : E × E ↦ (innerₗ E) p.1 p.2 := by
    simp only [innerₗ_apply_apply]
    fun_prop
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL hf_int
  have hae_fourier : (fv : E → ℂ) =ᵐ[volume] 𝓕 f := by
    refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq fv
      hcont.locallyIntegrable fun φ ↦ ?_
    change ((𝓕 v : Lp ℂ 2 (volume : Measure E)) : TemperedDistribution E ℂ) φ = _
    rw [← MeasureTheory.Lp.fourier_toTemperedDistribution_eq,
      MeasureTheory.Lp.fourier_toTemperedDistribution_apply v hf_int hvf φ]
  have h_l2_fourier : MemLp (𝓕 f) 2 volume := (Lp.memLp fv).ae_eq hae_fourier
  have hnorm_fourier : ∫ w : E, ‖𝓕 f w‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
    have h1 : ∫ w : E, ‖𝓕 f w‖ ^ 2 = ‖fv‖ ^ 2 := by
      rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (hae_fourier.symm.mono fun w hw ↦ by simp [hw])
    have h2 : ∫ x : E, ‖f x‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (hvf.symm.mono fun x hx ↦ by simp [hx])
    rw [h1, h2]
    exact congrArg (· ^ 2) (MeasureTheory.Lp.norm_fourier_eq v)
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have h_smul_int : Integrable (fun w : E ↦ ‖𝓕 f ((2 * Real.pi)⁻¹ • w)‖ ^ 2) volume := by
    have hbase : Integrable (fun w : E ↦ ‖𝓕 f w‖ ^ 2) volume := h_l2_fourier.norm.integrable_sq
    exact hbase.comp_smul (inv_ne_zero hpi_pos.ne')
  have hang_eq : (fun ξ : E ↦ ‖angularFourier f ξ‖ ^ 2) =
      fun ξ : E ↦ ‖𝓕 f ((2 * Real.pi)⁻¹ • ξ)‖ ^ 2 := by
    ext ξ; rw [angularFourier_eq_fourier_smul]
  have hang_int : Integrable (fun ξ : E ↦ ‖angularFourier f ξ‖ ^ 2) volume := by
    rwa [hang_eq]
  have hscale : ∫ ξ : E, ‖angularFourier f ξ‖ ^ 2 =
      (2 * Real.pi) ^ n * ∫ w : E, ‖𝓕 f w‖ ^ 2 := by
    rw [hang_eq, Measure.integral_comp_smul volume (fun w : E ↦ ‖𝓕 f w‖ ^ 2) (2 * Real.pi)⁻¹,
      finrank_euclideanSpace_fin, inv_pow, inv_inv,
      abs_of_pos (pow_pos hpi_pos n), smul_eq_mul]
  refine ⟨hang_int, by rw [hscale, hnorm_fourier], ?_⟩
  rw [lowFreqIntegral_def, highFreqIntegral_def]
  exact (integral_add_compl measurableSet_closedBall hang_int).symm

/-- For every nonnegative real cutoff $s \ge 0$ in dimension $n \ge 1$ and $f \in L^1(\mathbb{R}^n)
\cap L^2(\mathbb{R}^n)$, the entire complex continuation `analyticLowFreqIntegral f s` coincides
with the real low-frequency integral `(lowFreqIntegral f s : ℂ)`. -/
theorem analyticLowFreqIntegral_ofReal {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf_int : Integrable f volume)
    (hf_lp : MemLp f 2 volume) {s : ℝ} (hs : 0 ≤ s) :
    analyticLowFreqIntegral f (s : ℂ) = (lowFreqIntegral f s : ℂ) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := by
    have hn : 0 < n := NeZero.pos n
    exact ⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
      have := congrArg (fun v : E ↦ v ⟨0, hn⟩) h
      simp at this⟩
  rcases hs.eq_or_lt with rfl | hs_pos
  · have h0_pow : ((0 : ℂ) ^ n) = 0 := zero_pow (NeZero.ne n)
    have hlhs : analyticLowFreqIntegral f ((0 : ℝ) : ℂ) = 0 := by
      rw [analyticLowFreqIntegral_def, Complex.ofReal_zero]
      simp_rw [h0_pow, zero_mul, integral_zero]
    have hrhs : lowFreqIntegral f 0 = 0 := by
      rw [lowFreqIntegral_def, Metric.closedBall_zero]
      exact setIntegral_measure_zero _ (measure_singleton (0 : E))
    rw [hlhs, hrhs, Complex.ofReal_zero]
  · obtain ⟨hint_ang, -, -⟩ := plancherel_angularFourier_split hf_int hf_lp s
    have hball_eq_cb : ∫ ξ in Metric.closedBall (0 : E) s, ‖angularFourier f ξ‖ ^ 2 =
        ∫ ξ in Metric.ball (0 : E) s, ‖angularFourier f ξ‖ ^ 2 := by
      have hunion : Metric.closedBall (0 : E) s =
          Metric.ball (0 : E) s ∪ Metric.sphere (0 : E) s :=
        Metric.ball_union_sphere.symm
      have hnull : volume (Metric.sphere (0 : E) s) = 0 :=
        Measure.addHaar_sphere volume (0 : E) s
      have hdisj : Disjoint (Metric.ball (0 : E) s) (Metric.sphere (0 : E) s) :=
        Set.disjoint_left.mpr fun x hxb hxs ↦ (Metric.mem_ball.mp hxb).ne (Metric.mem_sphere.mp hxs)
      rw [hunion, setIntegral_union hdisj Metric.isClosed_sphere.measurableSet
        hint_ang.integrableOn hint_ang.integrableOn,
        setIntegral_measure_zero _ hnull, add_zero]
    rw [lowFreqIntegral_def, hball_eq_cb]
    have hint_ball : IntegrableOn (fun ξ : E ↦ ‖angularFourier f ξ‖ ^ 2) (Metric.ball 0 s)
        volume := hint_ang.integrableOn
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball, finrank_euclideanSpace_fin]
    have hL : Continuous fun p : E × E ↦ (innerₗ E) p.1 p.2 := by
      simp only [innerₗ_apply_apply]
      fun_prop
    have hcont_ang : Continuous (angularFourier f) := by
      have heq : angularFourier f = fun ξ : E ↦ (𝓕 f) ((2 * Real.pi)⁻¹ • ξ) := by
        ext ξ; exact angularFourier_eq_fourier_smul f ξ
      rw [heq]
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL hf_int).comp
        (continuous_const_smul (2 * Real.pi)⁻¹)
    let σ := (volume : Measure E).toSphere
    have hprod_int : Integrable
        (fun p : ℝ × Metric.sphere (0 : E) 1 ↦
          p.1 ^ (n - 1) * ‖angularFourier f (p.1 • (p.2 : E))‖ ^ 2)
        ((volume.restrict (Set.Ioo 0 s)).prod σ) := by
      have hcont_p : Continuous (fun p : ℝ × Metric.sphere (0 : E) 1 ↦
          p.1 ^ (n - 1) * ‖angularFourier f (p.1 • (p.2 : E))‖ ^ 2) :=
        (continuous_fst.pow (n - 1)).mul
          ((hcont_ang.comp
            (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))).norm.pow 2)
      obtain ⟨C, hC⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := s) |>.prod isCompact_univ).bddAbove_image
          hcont_p.norm.continuousOn
      have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) s)) :=
        ⟨by simp [Real.volume_Ioo, ENNReal.ofReal_lt_top]⟩
      have : IsFiniteMeasure σ := by
        refine ⟨?_⟩
        rw [TauCeti.toSphere_volume_apply_univ]
        exact ENNReal.ofReal_lt_top
      refine Integrable.of_bound hcont_p.aestronglyMeasurable C ?_
      rw [Measure.ae_prod_iff_ae_ae]
      · refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ae_of_all _ fun θ ↦
          hC ⟨(r, θ), ⟨⟨hr.1.le, hr.2.le⟩, trivial⟩, rfl⟩
      · exact measurableSet_le hcont_p.norm.measurable measurable_const
    have hswap : (∫ r in Set.Ioo 0 s, r ^ (n - 1) •
          ∫ θ : Metric.sphere (0 : E) 1, ‖angularFourier f (r • (θ : E))‖ ^ 2 ∂σ) =
        ∫ θ : Metric.sphere (0 : E) 1,
          (∫ r in Set.Ioo 0 s, r ^ (n - 1) * ‖angularFourier f (r • (θ : E))‖ ^ 2) ∂σ := by
      have h1 : (∫ r in Set.Ioo 0 s, r ^ (n - 1) •
            ∫ θ : Metric.sphere (0 : E) 1, ‖angularFourier f (r • (θ : E))‖ ^ 2 ∂σ) =
          ∫ r in Set.Ioo 0 s,
            ∫ θ : Metric.sphere (0 : E) 1,
              r ^ (n - 1) * ‖angularFourier f (r • (θ : E))‖ ^ 2 ∂σ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
        rw [smul_eq_mul, ← integral_const_mul]
      rw [h1, MeasureTheory.integral_integral_swap hprod_int]
    rw [hswap, ← integral_complex_ofReal, analyticLowFreqIntegral_def]
    refine (integral_congr_ae (ae_of_all _ fun θ ↦ ?_)).symm
    have hsub : (∫ r in Set.Ioo (0 : ℝ) s,
          r ^ (n - 1) * ‖angularFourier f (r • (θ : E))‖ ^ 2) =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          s ^ n * t ^ (n - 1) * ‖angularFourier f ((s * t) • (θ : E))‖ ^ 2 := by
      have himg : (fun t : ℝ ↦ s * t) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 s := by
        ext r
        simp only [Set.mem_image, Set.mem_Ioo]
        constructor
        · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
          exact ⟨mul_pos hs_pos ht0, by nlinarith⟩
        · intro ⟨hr0, hrs⟩
          exact ⟨r / s, ⟨div_pos hr0 hs_pos, (div_lt_one hs_pos).mpr hrs⟩,
            mul_div_cancel₀ r hs_pos.ne'⟩
      rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun t _ ↦ ((hasDerivAt_id' t).const_mul s).hasDerivWithinAt)
        (mul_right_injective₀ hs_pos.ne').injOn]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      have hpow : s * (s * t) ^ (n - 1) = s ^ n * t ^ (n - 1) := by
        rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (NeZero.pos n)]
      simp only [mul_one, abs_of_pos hs_pos, smul_eq_mul]
      rw [← mul_assoc, hpow]
    rw [hsub, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have hf1 : (∫ x : E, f x *
          Complex.exp (-Complex.I * (s : ℂ) * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) =
        angularFourier f ((s * t) • (θ : E)) := by
      rw [angularFourier_apply]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [real_inner_smul_left]
      push_cast
      ring_nf
    have hf2 : (∫ x : E, starRingEnd ℂ (f x) *
          Complex.exp (Complex.I * (s : ℂ) * (t : ℂ) * (⟪(θ : E), x⟫_ℝ : ℂ))) =
        starRingEnd ℂ (angularFourier f ((s * t) • (θ : E))) := by
      rw [← hf1, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [map_mul, ← Complex.exp_conj]
      congr 2
      simp [mul_assoc]
    rw [hf1, hf2]
    have hmul : angularFourier f ((s * t) • (θ : E)) *
        starRingEnd ℂ (angularFourier f ((s * t) • (θ : E))) =
        ((‖angularFourier f ((s * t) • (θ : E))‖ : ℂ) ^ 2) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [mul_assoc (_ * _), hmul]
    push_cast
    ring

end Papers.arxiv_2402_15976
