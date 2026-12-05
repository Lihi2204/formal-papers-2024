module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso García-Parrado, "The
   $\mathcal{C}$-connection and the 4-dimensional Einstein spaces", arXiv:2409.17949,
   https://arxiv.org/abs/2409.17949, DOI: https://doi.org/10.1016/j.geomphys.2025.105419.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17949.GoverNurowski

import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# Conformal Einstein Spaces in Terms of the C-Connection

Formalization of the main theorem and conformal vacuum Einstein characterization in Section 4 of
Alfonso García-Parrado,
*The $\mathcal{C}$-connection and the 4-dimensional Einstein spaces* (`arXiv:2409.17949v1`):

1. **$\mathcal{C}$-Ricci curvature identities**: Section 4 identities
   relating $\nabla$ and $\mathcal{C}$, decomposition of $E_{ab}$ into symmetric trace-free and
   skew parts of $\mathcal{R}_{ab}$, and pointwise algebraic equivalence
   `goverNurowskiTensor_eq_zero_iff_cRicci`.
2. **Local and global $\mathcal{C}$-Ricci characterizations**:
   `SatisfiesCRicciEinstein`, local equivalence
   `isLocallyConformallyEinstein_iff_satisfiesCRicciEinstein`, and global equivalence
   `exists_areConformallyRelated_isEinstein_iff_satisfiesCRicciEinstein` on simply connected
   4-manifolds.
3. **Conformal vacuum Einstein equations and 4D Lorentzian witnesses**: `IsLorentzianMetric`,
   `SatisfiesConformalVacuumEinstein`, the curved non-Einstein Weyl-nondegenerate 4D Lorentzian
   positive witness `conformalAds2H2Metric` ($e^{2 x_0} g_{\mathrm{AdS}_2 \times \mathbb{H}^2}$)
   with nowhere-vanishing `lambdaForm`, and the curved Weyl-nondegenerate 4D Lorentzian negative
   witness `ads2H2Metric 2 1`.

## Main declarations

- `ricciTensor_leviCivita_eq_cConnection`, `scalarCurvature_leviCivita_eq_cConnection`,
  `schoutenTensor_leviCivita_eq_cConnection`, `hom_trivial_leviCivita_lambdaForm_eq_cConnection`,
  `cConnection_lambdaForm_sub_swap_eq_quarter_cRicci_sub_swap`,
  `goverNurowskiTensor_eq_cConnection_ricci`, `goverNurowskiTensor_eq_zero_iff_cRicci`.
- `SatisfiesCRicciEinstein`, `satisfiesCRicciEinstein_iff_sub_swap`,
  `isLocallyConformallyEinstein_iff_satisfiesCRicciEinstein`,
  `exists_areConformallyRelated_isEinstein_iff_satisfiesCRicciEinstein`.
- `IsLorentzianMetric`, `SatisfiesConformalVacuumEinstein`,
  `isLocallyConformallyEinstein_and_isLorentzianMetric_iff`, `conformalAds2H2Metric`,
  `conformalAds2H2Metric_intended_domain_witness`, `ads2H2Metric_two_one_negative_witness`.

## Source correspondence

`main.tex` (`arXiv:2409.17949v1`), Section 4:
- `\label{eq:c-ricci}`: `ricciTensor_leviCivita_eq_cConnection`,
  `scalarCurvature_leviCivita_eq_cConnection`, `schoutenTensor_leviCivita_eq_cConnection`,
  `hom_trivial_leviCivita_lambdaForm_eq_cConnection`,
  `cConnection_lambdaForm_sub_swap_eq_quarter_cRicci_sub_swap`,
  `goverNurowskiTensor_eq_cConnection_ricci`.
- `\label{eq:C-Ricci-Einstein}`: `SatisfiesCRicciEinstein`, `satisfiesCRicciEinstein_iff_sub_swap`,
  `goverNurowskiTensor_eq_zero_iff_cRicci`,
  `isLocallyConformallyEinstein_iff_satisfiesCRicciEinstein`,
  `exists_areConformallyRelated_isEinstein_iff_satisfiesCRicciEinstein`,
  `IsLorentzianMetric`, `SatisfiesConformalVacuumEinstein`.

## Formalization Notes

None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Lorentzian Manifold
open Set TauCeti.Manifold ContMDiffNondegenerateMetric TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2409_17949

noncomputable section

/-! ### 4. $\mathcal{C}$-Ricci Characterization of Conformal Einstein Spaces -/

section CConnectionEinsteinIdentities
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section UnderWeylNondegenerate
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  (hg : (IsWeylNondegenerate g)) (hdim : Module.finrank ℝ E = 4)
include hg hdim

/-- **Four-dimensional Ricci decomposition in terms of `(cConnection g)`**:
$R_{ac} = 2 \Lambda_a \Lambda_c + \mathcal{R}_{ac} - 2 |\Lambda|_g^2 g_{ac} - 3 \mathcal{C}_a
\Lambda_c + \mathcal{C}_c \Lambda_a - (\mathrm{tr}_g(\mathcal{C}\Lambda)) g_{ac}$. -/
theorem ricciTensor_leviCivita_eq_cConnection (x : M) (a c : TangentSpace I x) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    g.leviCivitaConnection.ricciTensor x a c =
      2 * (lambdaForm g) x a * (lambdaForm g) x c +
        (cConnection g).ricciTensor x a c -
        2 * g x (g.sharp x ((lambdaForm g) x)) (g.sharp x ((lambdaForm g) x)) * g x a c -
        3 * (cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x a c +
        (cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x c a -
        (g x).toBilinForm.metricTrace (g.nondegenerate x)
          (ContinuousLinearMap.toLinearMap₁₂
            ((cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x)) * g x a c := by
  intro _
  let _ := g.contMDiffCovariantDerivative_weylConnection (contMDiff_lambdaForm hg)
  have h := g.ricciTensor_weylConnection (contMDiff_lambdaForm hg) hdim x a c; dsimp only at h
  rw [← ricciTensor_cConnection_eq_weylConnection hg x,
    ← (hom_trivial_cConnection g) (lambdaForm g) x] at h
  linarith

/-- **Four-dimensional scalar curvature decomposition in terms of `(cConnection g)`**:
$R = -6 |\Lambda|_g^2 + \mathcal{R} - 6 \mathrm{tr}_g(\mathcal{C}\Lambda)$. -/
theorem scalarCurvature_leviCivita_eq_cConnection (x : M) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    g.scalarCurvature g.leviCivitaConnection x =
      -6 * g x (g.sharp x ((lambdaForm g) x)) (g.sharp x ((lambdaForm g) x)) +
        g.scalarCurvature (cConnection g) x -
        6 * (g x).toBilinForm.metricTrace (g.nondegenerate x)
          (ContinuousLinearMap.toLinearMap₁₂
            ((cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x)) := by
  intro _
  let _ := g.contMDiffCovariantDerivative_weylConnection (contMDiff_lambdaForm hg)
  have h := g.scalarCurvature_weylConnection (contMDiff_lambdaForm hg) hdim x; dsimp only at h
  rw [← scalarCurvature_cConnection_eq_weylConnection hg x,
    ← (hom_trivial_cConnection g) (lambdaForm g) x] at h
  linarith

/-- **Four-dimensional Schouten tensor decomposition in terms of `(cConnection g)`**:
$L_{ab} = \Lambda_a \Lambda_b - \frac{1}{2} |\Lambda|_g^2 g_{ab} + \frac{1}{2} \mathcal{R}_{(ab)}
- \frac{1}{12} \mathcal{R} g_{ab} - \mathcal{C}_{(a}\Lambda_{b)}$. -/
theorem schoutenTensor_leviCivita_eq_cConnection (x : M) (a b : TangentSpace I x) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    g.schoutenTensor g.leviCivitaConnection x a b =
      (lambdaForm g) x a * (lambdaForm g) x b -
        (1 / 2 : ℝ) * g x (g.sharp x ((lambdaForm g) x)) (g.sharp x ((lambdaForm g) x)) * g x a b +
        (1 / 4 : ℝ) * ((cConnection g).ricciTensor x a b + (cConnection g).ricciTensor x b a) -
        (1 / 12 : ℝ) * g.scalarCurvature (cConnection g) x * g x a b -
        (1 / 2 : ℝ) *
          ((cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x a b +
            (cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x b a) := by
  intro _
  let _ := g.contMDiffCovariantDerivative_weylConnection (contMDiff_lambdaForm hg)
  have h := g.schoutenTensor_weylConnection (contMDiff_lambdaForm hg) hdim x a b; dsimp only at h
  rw [← ricciTensor_cConnection_eq_weylConnection hg x,
    ← scalarCurvature_cConnection_eq_weylConnection hg x,
    ← (hom_trivial_cConnection g) (lambdaForm g) x] at h
  exact h

omit hdim in
/-- **Covariant derivative of `lambdaForm` under $\nabla$ vs $\mathcal{C}$**:
$\nabla_b \Lambda_a = -2 \Lambda_a \Lambda_b + |\Lambda|_g^2 g_{ab} + \mathcal{C}_b \Lambda_a$. -/
theorem hom_trivial_leviCivita_lambdaForm_eq_cConnection (x : M) (b a : TangentSpace I x) :
    g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x b a =
      -2 * (lambdaForm g) x a * (lambdaForm g) x b +
        g x (g.sharp x ((lambdaForm g) x)) (g.sharp x ((lambdaForm g) x)) * g x a b +
        (cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x b a := by
  have h := g.leviCivitaConnection_hom_trivial_self
    ((mdifferentiableAt_lambdaForm g) (weylScalar_ne_zero_of_isWeylNondegenerate hg x)) b a
  rw [← (hom_trivial_cConnection g) (lambdaForm g) x, g.apply_comm x b a] at h
  linarith

/-- **Skew-part identity between $\mathcal{C}\Lambda$ and $\mathcal{R}$ in dimension four**:
$(\mathcal{C}_a \Lambda)_b - (\mathcal{C}_b \Lambda)_a = \frac{1}{4}(\mathcal{R}_{ab} -
\mathcal{R}_{ba})$. -/
theorem cConnection_lambdaForm_sub_swap_eq_quarter_cRicci_sub_swap
    (x : M) (a b : TangentSpace I x) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    (cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x a b -
        (cConnection g).hom (CovariantDerivative.trivial ℝ) (lambdaForm g) x b a =
      (1 / 4 : ℝ) * ((cConnection g).ricciTensor x a b - (cConnection g).ricciTensor x b a) := by
  intro _
  let _ := g.contMDiffCovariantDerivative_weylConnection (contMDiff_lambdaForm hg)
  have h := g.ricciTensor_weylConnection_sub_swap (contMDiff_lambdaForm hg) hdim x a b
  dsimp only at h
  rw [← ricciTensor_cConnection_eq_weylConnection hg x,
    ← (hom_trivial_cConnection g) (lambdaForm g) x] at h
  linarith

/-- **Decomposition of `goverNurowskiTensor` in terms of `(cConnection g).ricciTensor`**:
$E_{ab} = \mathrm{TF}_g[\frac{1}{2}\mathcal{R}_{(ab)}] + \frac{1}{4}\mathcal{R}_{[ab]}$, where
$\frac{1}{2}\mathcal{R}_{(ab)} = \frac{1}{4}(\mathcal{R}_{ab} + \mathcal{R}_{ba})$ and
$\frac{1}{4}\mathcal{R}_{[ab]} = \frac{1}{8}(\mathcal{R}_{ab} - \mathcal{R}_{ba})$ (with the
transposed tensor $E_{ba}$ carrying the opposite sign on the skew term). -/
theorem goverNurowskiTensor_eq_cConnection_ricci (x : M) (a b : TangentSpace I x) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    (goverNurowskiTensor g) x a b =
      (g x).toBilinForm.traceFreePart (g.nondegenerate x)
          ((1 / 4 : ℝ) •
            ((cConnection g).ricciTensor x + ((cConnection g).ricciTensor x).flip)) a b +
        (1 / 8 : ℝ) * ((cConnection g).ricciTensor x a b - (cConnection g).ricciTensor x b a) := by
  intro _
  let R := (cConnection g).ricciTensor x
  let A : LinearMap.BilinForm ℝ (TangentSpace I x) := (1 / 8 : ℝ) • (R - R.flip)
  have hraw : (goverNurowskiRawBilin g) x =
      (1 / 4 : ℝ) • (R + R.flip) + A +
        ((1 / 2 : ℝ) * g x (g.sharp x ((lambdaForm g) x)) (g.sharp x ((lambdaForm g) x)) -
          (1 / 12 : ℝ) * g.scalarCurvature (cConnection g) x) • (g x).toBilinForm := by
    ext u v
    have hsch := schoutenTensor_leviCivita_eq_cConnection hg hdim x u v
    have hhom := hom_trivial_leviCivita_lambdaForm_eq_cConnection hg x u v
    have hskew := cConnection_lambdaForm_sub_swap_eq_quarter_cRicci_sub_swap hg hdim x u v
    dsimp only at hsch hskew
    rw [goverNurowskiRawBilin_apply, hsch, hhom, g.apply_comm x v u]
    simp only [A, R, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.flip_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
    linarith
  have hA_alt : A.IsAlt := fun u ↦ by simp [A, LinearMap.sub_apply, LinearMap.flip_apply]
  have hn : (Module.finrank ℝ (TangentSpace I x) : ℝ) ≠ 0 := by
    rw [TauCeti.finrank_tangentSpace, hdim]; norm_num
  have htf := congrArg ((g x).toBilinForm.traceFreePart (g.nondegenerate x)) hraw
  rw [← goverNurowskiTensor_def, LinearMap.BilinForm.traceFreePart_add,
    LinearMap.BilinForm.traceFreePart_add,
    LinearMap.BilinForm.traceFreePart_of_isAlt (g.symm x) (g.nondegenerate x) hA_alt,
    LinearMap.BilinForm.traceFreePart_smul _ _ ((1 / 2 : ℝ) * _ - _),
    LinearMap.BilinForm.traceFreePart_self _ _ hn, smul_zero, add_zero] at htf
  simpa only [A, R, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.flip_apply, smul_eq_mul] using congr($htf a b)

/-- Transposed Gover–Nurowski decomposition:
$E_{ba} = \mathrm{TF}_g[\frac{1}{2}\mathcal{R}_{(ab)}] - \frac{1}{4}\mathcal{R}_{[ab]}$. -/
theorem goverNurowskiTensor_swap_eq_cConnection_ricci (x : M) (a b : TangentSpace I x) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    (goverNurowskiTensor g) x b a =
      (g x).toBilinForm.traceFreePart (g.nondegenerate x)
          ((1 / 4 : ℝ) •
            ((cConnection g).ricciTensor x + ((cConnection g).ricciTensor x).flip)) a b -
        (1 / 8 : ℝ) * ((cConnection g).ricciTensor x a b - (cConnection g).ricciTensor x b a) := by
  intro _
  have h := goverNurowskiTensor_eq_cConnection_ricci hg hdim x b a; dsimp only at h
  have htf_sym : (g x).toBilinForm.traceFreePart (g.nondegenerate x)
        ((1 / 4 : ℝ) • ((cConnection g).ricciTensor x + ((cConnection g).ricciTensor x).flip)) b a =
      (g x).toBilinForm.traceFreePart (g.nondegenerate x)
        ((1 / 4 : ℝ) •
          ((cConnection g).ricciTensor x + ((cConnection g).ricciTensor x).flip)) a b := by
    simp only [LinearMap.BilinForm.traceFreePart_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.flip_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul, g.apply_comm x b a]
    ring
  linarith

/-- **Pointwise algebraic equivalence between `(goverNurowskiTensor g) x = 0` and the
$\mathcal{C}$-Ricci Einstein equations** at `x ∈ M` (`dim E = 4`). -/
theorem goverNurowskiTensor_eq_zero_iff_cRicci (x : M) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    (goverNurowskiTensor g) x = 0 ↔
      ((cConnection g).ricciTensor x).IsSymm ∧
        ∀ a b : TangentSpace I x,
          (cConnection g).ricciTensor x a b -
            (1 / 4 : ℝ) * g.scalarCurvature (cConnection g) x * g x a b = 0 := by
  intro _
  let R := (cConnection g).ricciTensor x
  have htrR : (g x).toBilinForm.metricTrace (g.nondegenerate x) R =
      g.scalarCurvature (cConnection g) x := (g.scalarCurvature_def (cConnection g) x).symm
  refine ⟨fun hE ↦ ?_, fun ⟨hsym, htf⟩ ↦ ?_⟩
  · have hskew (a b : TangentSpace I x) : R a b = R b a := by
      have h1 := goverNurowskiTensor_eq_cConnection_ricci hg hdim x a b
      have h2 := goverNurowskiTensor_swap_eq_cConnection_ricci hg hdim x a b
      dsimp only at h1 h2; simp only [hE, LinearMap.zero_apply] at h1 h2; linarith
    have hS_eq : (1 / 4 : ℝ) • (R + R.flip) = (1 / 2 : ℝ) • R := by
      ext a b
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply, smul_eq_mul,
        hskew b a]
      ring
    refine ⟨⟨fun a b ↦ by simpa only [RingHom.id_apply] using hskew a b⟩, fun a b ↦ ?_⟩
    have h1 := goverNurowskiTensor_eq_cConnection_ricci hg hdim x a b
    dsimp only at h1; simp only [hE, LinearMap.zero_apply] at h1
    change 0 = (g x).toBilinForm.traceFreePart (g.nondegenerate x)
      ((1 / 4 : ℝ) • (R + R.flip)) a b + (1 / 8 : ℝ) * (R a b - R b a) at h1
    rw [hskew a b, sub_self, mul_zero, add_zero, hS_eq, LinearMap.BilinForm.traceFreePart_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.BilinForm.traceFreePart_apply, htrR, TauCeti.finrank_tangentSpace, hdim,
      ContinuousLinearMap.toBilinForm_apply] at h1
    dsimp only [R] at h1; linarith
  · have hskew (a b : TangentSpace I x) : R a b = R b a := by
      simpa only [RingHom.id_apply] using hsym.eq a b
    have hS_eq : (1 / 4 : ℝ) • (R + R.flip) = (1 / 2 : ℝ) • R := by
      ext a b; simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.flip_apply,
        smul_eq_mul, hskew b a]; ring
    ext a b
    have h1 := goverNurowskiTensor_eq_cConnection_ricci hg hdim x a b; dsimp only at h1
    simp only [LinearMap.zero_apply]; rw [h1]
    change (g x).toBilinForm.traceFreePart (g.nondegenerate x)
      ((1 / 4 : ℝ) • (R + R.flip)) a b + (1 / 8 : ℝ) * (R a b - R b a) = 0
    rw [hskew a b, sub_self, mul_zero, add_zero, hS_eq, LinearMap.BilinForm.traceFreePart_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.BilinForm.traceFreePart_apply, htrR, TauCeti.finrank_tangentSpace, hdim,
      ContinuousLinearMap.toBilinForm_apply]
    have hab := htf a b; dsimp only [R] at hab ⊢; linarith

end UnderWeylNondegenerate

/-- A smooth nondegenerate metric `g` **satisfies the algebraic $\mathcal{C}$-Ricci Einstein
equations** if `(cConnection g)` is `C^∞` and at every `x ∈ M` its
Ricci tensor $\mathcal{R}_{ab}$ is symmetric and equals $\frac{1}{4} \mathcal{R}\, g_{ab}$. -/
def SatisfiesCRicciEinstein (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∃ (hc : ContMDiffCovariantDerivative (cConnection g) ∞), let _ := hc
    ∀ x : M, ((cConnection g).ricciTensor x).IsSymm ∧ ∀ a b : TangentSpace I x,
      (cConnection g).ricciTensor x a b -
        (1 / 4 : ℝ) * g.scalarCurvature (cConnection g) x * g x a b = 0
theorem satisfiesCRicciEinstein_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (SatisfiesCRicciEinstein g) ↔
      ∃ (hc : ContMDiffCovariantDerivative (cConnection g) ∞), let _ := hc
        ∀ x : M, ((cConnection g).ricciTensor x).IsSymm ∧ ∀ a b : TangentSpace I x,
          (cConnection g).ricciTensor x a b -
            (1 / 4 : ℝ) * g.scalarCurvature (cConnection g) x * g x a b = 0 := Iff.rfl
@[simp, grind =] theorem satisfiesCRicciEinstein_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (SatisfiesCRicciEinstein g) ↔
      ∃ (hc : ContMDiffCovariantDerivative (cConnection g) ∞), let _ := hc
        ∀ x : M, ((cConnection g).ricciTensor x).IsSymm ∧ ∀ a b : TangentSpace I x,
          (cConnection g).ricciTensor x a b -
            (1 / 4 : ℝ) * g.scalarCurvature (cConnection g) x * g x a b = 0 := Iff.rfl

/-- Unpacked characterization of `SatisfiesCRicciEinstein` under `(IsWeylNondegenerate g)`. -/
theorem satisfiesCRicciEinstein_iff_of_isWeylNondegenerate
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : (IsWeylNondegenerate g)) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    (SatisfiesCRicciEinstein g) ↔ ∀ x : M, ((cConnection g).ricciTensor x).IsSymm ∧
      ∀ a b : TangentSpace I x, (cConnection g).ricciTensor x a b -
        (1 / 4 : ℝ) * g.scalarCurvature (cConnection g) x * g x a b = 0 :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨contMDiffCovariantDerivative_cConnection hg, h⟩⟩

/-- Antisymmetrization form of `SatisfiesCRicciEinstein` matching
$\mathcal{R}_{[ab]} = 0$ and $\mathcal{R}_{ab} - \frac{1}{4} g_{ab} \mathcal{R} = 0$ under
`(IsWeylNondegenerate g)`. -/
theorem satisfiesCRicciEinstein_iff_sub_swap
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} (hg : (IsWeylNondegenerate g)) :
    let _ := contMDiffCovariantDerivative_cConnection hg
    (SatisfiesCRicciEinstein g) ↔ ∀ x : M,
      (∀ a b : TangentSpace I x,
        (cConnection g).ricciTensor x a b - (cConnection g).ricciTensor x b a = 0) ∧
      (∀ a b : TangentSpace I x,
        (cConnection g).ricciTensor x a b -
          (1 / 4 : ℝ) * g.scalarCurvature (cConnection g) x * g x a b = 0) := by
  intro _
  have hiff := satisfiesCRicciEinstein_iff_of_isWeylNondegenerate hg; dsimp only at hiff; rw [hiff]
  refine forall_congr' fun x ↦ and_congr ?_ Iff.rfl
  exact ⟨fun h a b ↦ sub_eq_zero.mpr (by simpa only [RingHom.id_apply] using h.eq a b),
    fun h ↦ ⟨fun a b ↦ by simpa only [RingHom.id_apply] using sub_eq_zero.mp (h a b)⟩⟩

/-- Conformal invariance of `SatisfiesCRicciEinstein` along `AreConformallyRelated` on
4-dimensional Weyl-nondegenerate manifolds. -/
theorem satisfiesCRicciEinstein_iff_of_areConformallyRelated
    {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : AreConformallyRelated g g₀) (hdim : Module.finrank ℝ E = 4)
    (hg₀ : (IsWeylNondegenerate g₀)) :
    (SatisfiesCRicciEinstein g) ↔ (SatisfiesCRicciEinstein g₀) := by
  have hg : IsWeylNondegenerate g :=
    (isWeylNondegenerate_iff_of_areConformallyRelated h (by omega)).mpr hg₀
  let _ := contMDiffCovariantDerivative_cConnection hg
  let _ := contMDiffCovariantDerivative_cConnection hg₀
  have hiff := satisfiesCRicciEinstein_iff_of_isWeylNondegenerate hg
  have hiff₀ := satisfiesCRicciEinstein_iff_of_isWeylNondegenerate hg₀
  dsimp only at hiff hiff₀; rw [hiff, hiff₀]
  refine forall_congr' fun x ↦ ?_
  have hc := goverNurowskiTensor_eq_zero_iff_cRicci hg hdim x
  have hc₀ := goverNurowskiTensor_eq_zero_iff_cRicci hg₀ hdim x
  dsimp only at hc hc₀
  rw [← hc, ← hc₀, congrFun (goverNurowskiTensor_eq_of_areConformallyRelated h hdim hg₀) x]

/-- **Local $\mathcal{C}$-Ricci characterization of 4-dimensional conformal-Einstein spaces**: a
4-dimensional Weyl-nondegenerate smooth Hausdorff
pseudo-Riemannian manifold `(M, g)` is locally conformally Einstein if and only if its
$\mathcal{C}$-Ricci tensor satisfies $\mathcal{R}_{[ab]} = 0$ and
$\mathcal{R}_{ab} - \frac{1}{4} g_{ab} \mathcal{R} = 0$ everywhere on `M`. -/
theorem isLocallyConformallyEinstein_iff_satisfiesCRicciEinstein
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (hg : (IsWeylNondegenerate g)) :
    (IsLocallyConformallyEinstein g) ↔ (SatisfiesCRicciEinstein g) := by
  let _ := contMDiffCovariantDerivative_cConnection hg
  have hiff := satisfiesCRicciEinstein_iff_of_isWeylNondegenerate hg; dsimp only at hiff
  rw [(isLocallyConformallyEinstein_iff_goverNurowskiTensor_eq_zero g) hdim hg, hiff]
  exact forall_congr' fun x ↦ goverNurowskiTensor_eq_zero_iff_cRicci hg hdim x

/-- **Global $\mathcal{C}$-Ricci characterization on simply connected 4-manifolds**: on any
simply connected 4-dimensional Weyl-nondegenerate smooth
Hausdorff pseudo-Riemannian manifold `(M, g)`, `g` is globally conformally related to an Einstein
metric on `M` if and only if `(SatisfiesCRicciEinstein g)`. -/
theorem exists_areConformallyRelated_isEinstein_iff_satisfiesCRicciEinstein
    [SimplyConnectedSpace M] (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (hg : (IsWeylNondegenerate g)) :
    (∃ g₀ : ContMDiffNondegenerateMetric (I := I) (M := M),
      AreConformallyRelated g g₀ ∧ g₀.IsEinstein) ↔ (SatisfiesCRicciEinstein g) := by
  let _ := contMDiffCovariantDerivative_cConnection hg
  refine ⟨?_, fun hCR ↦ ?_⟩
  · rintro ⟨g₀, hconf, heinst⟩
    exact ((isLocallyConformallyEinstein_iff_satisfiesCRicciEinstein g) hdim hg).mp
      ((isLocallyConformallyEinstein_iff_of_areConformallyRelated hconf).mpr
        (isLocallyConformallyEinstein_of_isEinstein heinst))
  · have hE : ∀ x : M, (goverNurowskiTensor g) x = 0 := fun x ↦
      (goverNurowskiTensor_eq_zero_iff_cRicci hg hdim x).mpr
        (((satisfiesCRicciEinstein_iff_of_isWeylNondegenerate hg).mp hCR) x)
    let φ : TauCeti.RoughForm I M ℝ 1 := fun y ↦
      ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) ((lambdaForm g) y)
    have hφ : TauCeti.IsSmoothForm I (⊤ : ℕ∞) φ :=
      TauCeti.isSmoothForm_ofSubsingleton_iff.mpr (contMDiff_lambdaForm hg)
    have hclosed : TauCeti.mextDeriv φ = 0 :=
      funext (mextDeriv_lambdaForm_eq_zero_of_goverNurowskiTensor_eq_zero hg hE)
    obtain ⟨ψ, hψ, hdψ⟩ :=
      TauCeti.exists_mextDeriv_eq_of_simplyConnectedSpace (r := ⊤) le_top hφ hclosed
    let f : M → ℝ := fun y ↦ ψ y 0
    have hψ_eq : ψ = TauCeti.RoughForm.ofFunction I f := TauCeti.RoughForm.eq_ofFunction ψ
    have hf : ContMDiff I 𝓘(ℝ) ∞ f := TauCeti.isSmoothForm_ofFunction_iff.mp (hψ_eq ▸ hψ)
    have hprim (y : M) (_ : y ∈ (Set.univ : Set M)) : mvfderiv I f y = (lambdaForm g) y := by
      have hy_eq := congrFun hdψ y; rw [hψ_eq, TauCeti.mextDeriv_ofFunction] at hy_eq
      exact (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1)).injective
        hy_eq
    obtain ⟨hconf₁, hric₁⟩ :=
      ricciTensor_eq_smul_of_mvfderiv_eq_lambdaForm hdim hg hE hf isOpen_univ hprim
    let g₁ := g.conformalScale (fun z ↦ Real.exp (-f z))
      (Real.contDiff_exp.comp_contMDiff hf.neg) (fun _ ↦ Real.exp_pos _)
    let _ : PathConnectedSpace M := inferInstance
    refine ⟨g₁, hconf₁, (g₁.isEinstein_iff_exists_fun (by omega)).mpr
      ⟨fun z ↦ g₁.scalarCurvature g₁.leviCivitaConnection z / 4, fun z ↦ hric₁ z trivial⟩⟩

end CConnectionEinsteinIdentities

/-! ### 5. Conformal Vacuum Einstein Equations and Lorentzian Signatures -/

section LorentzianSignatureDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A 4-dimensional smooth nondegenerate metric `g` is **Lorentzian** if at every point `x ∈ M` its
inertia signature `(sigPos, sigNeg)` is `(3, 1)` (mostly-plus `(-, +, +, +)`) or `(1, 3)`
(mostly-minus `(+, -, -, -)`). -/
def IsLorentzianMetric (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  ∀ x : M, g.signature x = (3, 1) ∨ g.signature x = (1, 3)
theorem isLorentzianMetric_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (IsLorentzianMetric g) ↔ ∀ x : M, g.signature x = (3, 1) ∨ g.signature x = (1, 3) := Iff.rfl
@[simp, grind =] theorem isLorentzianMetric_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (IsLorentzianMetric g) ↔ ∀ x : M, g.signature x = (3, 1) ∨ g.signature x = (1, 3) := Iff.rfl

/-- Positive conformal rescaling preserves `IsLorentzianMetric`. -/
theorem isLorentzianMetric_conformalScale_iff
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_pos : ∀ x, 0 < Θ x) :
    (IsLorentzianMetric (g₀.conformalScale Θ hΘ hΘ_pos)) ↔ (IsLorentzianMetric g₀) := by
  simp only [isLorentzianMetric_iff, signature_conformalScale]

/-- Equivalence transfer of `IsLorentzianMetric` along `AreConformallyRelated`. -/
theorem isLorentzianMetric_iff_of_areConformallyRelated
    {g g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)} (h : AreConformallyRelated g g₀) :
    (IsLorentzianMetric g) ↔ (IsLorentzianMetric g₀) := by
  simp only [isLorentzianMetric_iff, signature_eq_of_areConformallyRelated h]

end LorentzianSignatureDefs

section LorentzianConformalVacuum
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- A smooth metric `g` **satisfies the conformal vacuum Einstein equations** if `(M, g)` is a 4D
Lorentzian spacetime whose $\mathcal{C}$-Ricci tensor satisfies `SatisfiesCRicciEinstein`. -/
def SatisfiesConformalVacuumEinstein (g : ContMDiffNondegenerateMetric (I := I) (M := M)) : Prop :=
  (IsLorentzianMetric g) ∧ (SatisfiesCRicciEinstein g)
theorem satisfiesConformalVacuumEinstein_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (SatisfiesConformalVacuumEinstein g) ↔ (IsLorentzianMetric g) ∧ (SatisfiesCRicciEinstein g) :=
  Iff.rfl
@[simp, grind =] theorem satisfiesConformalVacuumEinstein_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    (SatisfiesConformalVacuumEinstein g) ↔ (IsLorentzianMetric g) ∧ (SatisfiesCRicciEinstein g) :=
  Iff.rfl

/-- On any 4-dimensional Weyl-nondegenerate smooth Hausdorff manifold `(M, g)`, `g` is a Lorentzian
locally conformally Einstein spacetime if and only if `(SatisfiesConformalVacuumEinstein g)`. -/
theorem isLocallyConformallyEinstein_and_isLorentzianMetric_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (hg : (IsWeylNondegenerate g)) :
    ((IsLorentzianMetric g) ∧ (IsLocallyConformallyEinstein g)) ↔
      (SatisfiesConformalVacuumEinstein g) :=
  and_congr_right' ((isLocallyConformallyEinstein_iff_satisfiesCRicciEinstein g) hdim hg)

end LorentzianConformalVacuum

/-! ### 6. Intended-Domain 4D Lorentzian Spacetime Witnesses -/


open ContMDiffNondegenerateMetric

private def fin3SumFin1EquivFin4 : Fin 3 ⊕ Fin 1 ≃ Fin 4 where
  toFun | Sum.inl 0 => 1 | Sum.inl 1 => 2 | Sum.inl 2 => 3 | Sum.inr 0 => 0
  invFun | 0 => Sum.inr 0 | 1 => Sum.inl 0 | 2 => Sum.inl 1 | 3 => Sum.inl 2
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- At every point `x ∈ ℝ⁴`, `ads2H2Metric a b` has inertia signature `(sigPos, sigNeg) = (3, 1)`
(`(-, +, +, +)`). -/
theorem signature_ads2H2Metric (a b : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (ads2H2Metric a b).signature x = (3, 1) := by
  let e : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x ≃ₗ[ℝ] (Fin 3 ⊕ Fin 1 → ℝ) :=
    (ads2H2Basis a b x).equivFun.trans (LinearEquiv.funCongrLeft ℝ ℝ fin3SumFin1EquivFin4)
  have hequiv : QuadraticMap.Equivalent
      (((ads2H2Metric a b) x).toBilinForm.toQuadraticMap)
      (QuadraticForm.realSignatureForm 3 1) := by
    refine ⟨{ toLinearEquiv := e, map_app' := fun v ↦ ?_ }⟩
    have hv : v = ∑ i : Fin 4, (ads2H2Basis a b x).repr v i • ads2H2Basis a b x i :=
      ((ads2H2Basis a b x).sum_repr v).symm
    change QuadraticForm.realSignatureForm 3 1 (e v) = ads2H2Metric a b x v v
    conv_rhs => rw [hv]
    simp only [e, LinearEquiv.trans_apply, Module.Basis.equivFun_apply,
      LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
      QuadraticForm.realSignatureForm_apply, Fin.sum_univ_three, Fin.sum_univ_one,
      fin3SumFin1EquivFin4, Equiv.coe_fn_mk, Fin.isValue, Fin.sum_univ_four,
      map_add, map_smul, _root_.add_apply, smul_apply, smul_eq_mul, ads2H2Metric_basis,
      ↓reduceIte, Fin.reduceEq, lorentzSign4_zero, lorentzSign4_one, lorentzSign4_two,
      lorentzSign4_three]
    ring
  exact Prod.ext (by rw [signature_fst, hequiv.sigPos_eq, QuadraticForm.sigPos_realSignatureForm])
    (by rw [signature_snd, hequiv.sigNeg_eq, QuadraticForm.sigNeg_realSignatureForm])

/-- Every `ads2H2Metric a b` on `ℝ⁴` is a 4-dimensional Lorentzian metric. -/
theorem isLorentzianMetric_ads2H2Metric (a b : ℝ) : (IsLorentzianMetric (ads2H2Metric a b)) :=
  isLorentzianMetric_iff _ |>.mpr fun x ↦ Or.inl (signature_ads2H2Metric a b x)

/-- **Non-Einstein conformally-Einstein 4D Lorentzian spacetime** $g_{\mathrm{conf}} = e^{2 x_0}
g_{\mathrm{AdS}_2(1) \times \mathbb{H}^2(1)}$ on $\mathbb{R}^4$. -/
def conformalAds2H2Metric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)) :=
  (ads2H2Metric 1 1).conformalScale (fun x ↦ Real.exp (EuclideanSpace.proj (0 : Fin 4) x))
    (((EuclideanSpace.proj (0 : Fin 4)).contDiff.exp).contMDiff)
    (fun x ↦ Real.exp_pos (EuclideanSpace.proj (0 : Fin 4) x))

theorem conformalAds2H2Metric_def :
    conformalAds2H2Metric =
      (ads2H2Metric 1 1).conformalScale (fun x ↦ Real.exp (EuclideanSpace.proj (0 : Fin 4) x))
        (((EuclideanSpace.proj (0 : Fin 4)).contDiff.exp).contMDiff)
        (fun x ↦ Real.exp_pos (EuclideanSpace.proj (0 : Fin 4) x)) := by rfl

@[simp, grind =] theorem conformalAds2H2Metric_apply (x u v : EuclideanSpace ℝ (Fin 4)) :
    conformalAds2H2Metric x u v = Real.exp (x 0) ^ 2 * ads2H2Metric 1 1 x u v := by
  rw [conformalAds2H2Metric_def]; exact (ads2H2Metric 1 1).conformalScale_apply _ _ _ x u v

/-- `conformalAds2H2Metric` is a 4-dimensional Lorentzian metric (`signature = (3, 1)`). -/
theorem isLorentzianMetric_conformalAds2H2Metric : (IsLorentzianMetric conformalAds2H2Metric) := by
  rw [conformalAds2H2Metric_def, isLorentzianMetric_conformalScale_iff]
  exact isLorentzianMetric_ads2H2Metric 1 1

/-- `conformalAds2H2Metric` has nowhere-vanishing quadratic Weyl scalar (`IsWeylNondegenerate`). -/
theorem isWeylNondegenerate_conformalAds2H2Metric : IsWeylNondegenerate conformalAds2H2Metric := by
  rw [conformalAds2H2Metric_def, isWeylNondegenerate_conformalScale_iff _ _ _ _ (by simp)]
  exact isWeylNondegenerate_ads2H2Metric_one_one

/-- Exact evaluation of `(lambdaForm conformalAds2H2Metric)`: it equals `dx₀`
(`EuclideanSpace.proj 0`) everywhere on `ℝ⁴`. -/
theorem lambdaForm_conformalAds2H2Metric_apply (x v : EuclideanSpace ℝ (Fin 4)) :
    (lambdaForm conformalAds2H2Metric) x v = v 0 := by
  let Θ : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦ Real.exp (EuclideanSpace.proj (0 : Fin 4) y)
  have hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ :=
    ((EuclideanSpace.proj (0 : Fin 4)).contDiff.exp).contMDiff
  have hshift := (logDerivForm_eq_lambdaForm_sub_of_base (ads2H2Metric 1 1))
    Θ hΘ (fun y ↦ Real.exp_pos (EuclideanSpace.proj (0 : Fin 4) y))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
    (weylScalar_ne_zero_of_isWeylNondegenerate isWeylNondegenerate_ads2H2Metric_one_one x)
  rw [← conformalAds2H2Metric_def, lambdaForm_ads2H2Metric_eq_zero, sub_zero,
    logDerivForm_eq_mvfderiv_log (Θ := Θ) ((hΘ x).mdifferentiableAt (by simp))
      (Real.exp_ne_zero _)] at hshift
  have hlog : (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.log (Θ y)) =
      EuclideanSpace.proj (0 : Fin 4) := funext fun y ↦ Real.log_exp (y 0)
  rw [hlog] at hshift
  let vT : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := v
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
  have hd : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) L x vT = v 0 := by
    rw [mvfderiv_apply_eq_mfderiv_apply, (L.hasFDerivAt (x := x)).hasMFDerivAt.mfderiv]; rfl
  exact (congr($hshift vT)).symm.trans hd

/-- `(lambdaForm conformalAds2H2Metric)` vanishes nowhere on `ℝ⁴`. -/
theorem lambdaForm_conformalAds2H2Metric_ne_zero (x : EuclideanSpace ℝ (Fin 4)) :
    (lambdaForm conformalAds2H2Metric) x ≠ 0 := by
  intro h0
  let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := EuclideanSpace.single (0 : Fin 4) 1
  have h1 : (lambdaForm conformalAds2H2Metric) x e₀ =
      (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 :=
    lambdaForm_conformalAds2H2Metric_apply x (EuclideanSpace.single (0 : Fin 4) 1)
  rw [h0, _root_.zero_apply] at h1; simp at h1

/-- `conformalAds2H2Metric` is **not** itself an Einstein metric on `ℝ⁴`. -/
theorem not_isEinstein_conformalAds2H2Metric : ¬ conformalAds2H2Metric.IsEinstein := fun hE ↦
  lambdaForm_conformalAds2H2Metric_ne_zero 0 (lambdaForm_eq_zero_of_isEinstein hE 0)

/-- `conformalAds2H2Metric` is globally conformally related to the curved Einstein spacetime
`ads2H2Metric 1 1`. -/
theorem exists_areConformallyRelated_isEinstein_conformalAds2H2Metric :
    ∃ g₀ : ContMDiffNondegenerateMetric
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)),
      AreConformallyRelated conformalAds2H2Metric g₀ ∧ g₀.IsEinstein :=
  ⟨ads2H2Metric 1 1, (areConformallyRelated_iff _ _).mpr
    ⟨fun x ↦ Real.exp (EuclideanSpace.proj (0 : Fin 4) x),
      ((EuclideanSpace.proj (0 : Fin 4)).contDiff.exp).contMDiff,
      fun x ↦ Real.exp_pos (EuclideanSpace.proj (0 : Fin 4) x), rfl⟩,
    isEinstein_ads2H2Metric_one_one⟩

/-- `conformalAds2H2Metric` satisfies the conformal vacuum Einstein equations on `ℝ⁴`. -/
theorem satisfiesConformalVacuumEinstein_conformalAds2H2Metric :
    (SatisfiesConformalVacuumEinstein conformalAds2H2Metric) := by
  have hconf : AreConformallyRelated conformalAds2H2Metric (ads2H2Metric 1 1) :=
    (areConformallyRelated_iff _ _).mpr
      ⟨fun x ↦ Real.exp (EuclideanSpace.proj (0 : Fin 4) x),
        ((EuclideanSpace.proj (0 : Fin 4)).contDiff.exp).contMDiff,
        fun x ↦ Real.exp_pos (EuclideanSpace.proj (0 : Fin 4) x), rfl⟩
  refine (satisfiesConformalVacuumEinstein_iff _).mpr ⟨isLorentzianMetric_conformalAds2H2Metric, ?_⟩
  exact ((isLocallyConformallyEinstein_iff_satisfiesCRicciEinstein conformalAds2H2Metric)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) isWeylNondegenerate_conformalAds2H2Metric).mp
    ((isLocallyConformallyEinstein_iff_of_areConformallyRelated hconf).mpr
      (isLocallyConformallyEinstein_of_isEinstein isEinstein_ads2H2Metric_one_one))

/-- **Joint non-degenerate intended-domain positive witness**: `conformalAds2H2Metric` on `ℝ⁴` is a
curved 4D Lorentzian Weyl-nondegenerate spacetime with nowhere-vanishing `lambdaForm` that is not
itself Einstein, satisfies the conformal vacuum Einstein equations, and is globally conformally
related to an Einstein spacetime. -/
theorem conformalAds2H2Metric_intended_domain_witness :
    (IsLorentzianMetric conformalAds2H2Metric) ∧
      (IsWeylNondegenerate conformalAds2H2Metric) ∧
      (∀ x, (lambdaForm conformalAds2H2Metric) x ≠ 0) ∧
      ¬ conformalAds2H2Metric.IsEinstein ∧
      (SatisfiesConformalVacuumEinstein conformalAds2H2Metric) ∧
      ∃ g₀, AreConformallyRelated conformalAds2H2Metric g₀ ∧ g₀.IsEinstein :=
  ⟨isLorentzianMetric_conformalAds2H2Metric,
    isWeylNondegenerate_conformalAds2H2Metric,
    lambdaForm_conformalAds2H2Metric_ne_zero,
    not_isEinstein_conformalAds2H2Metric,
    satisfiesConformalVacuumEinstein_conformalAds2H2Metric,
    exists_areConformallyRelated_isEinstein_conformalAds2H2Metric⟩

/-- `ads2H2Metric 2 1` refutes `SatisfiesCRicciEinstein`. -/
theorem not_satisfiesCRicciEinstein_ads2H2Metric_two_one :
    ¬ (SatisfiesCRicciEinstein (ads2H2Metric 2 1)) := by
  have hg : (IsWeylNondegenerate (ads2H2Metric 2 1)) := isWeylNondegenerate_ads2H2Metric_two_one
  let _ := contMDiffCovariantDerivative_cConnection hg
  intro hCR
  have h0 := ((satisfiesCRicciEinstein_iff_of_isWeylNondegenerate hg).mp hCR 0).2
  have hc_eq : (cConnection (ads2H2Metric 2 1)) = (ads2H2Metric 2 1).leviCivitaConnection :=
    (cConnection_eq_leviCivitaConnection_of_lambdaForm_eq_zero (ads2H2Metric 2 1))
      (lambdaForm_ads2H2Metric_eq_zero 2 1)
  have hric_eq :
      (cConnection (ads2H2Metric 2 1)).ricciTensor 0 =
        (ads2H2Metric 2 1).leviCivitaConnection.ricciTensor 0 := by
    ext u v
    rw [CovariantDerivative.ricciTensor_apply, CovariantDerivative.ricciTensor_apply,
      CovariantDerivative.curvatureTensor_congr (cConnection (ads2H2Metric 2 1))
        (fun σ _ y ↦ congrFun (congrFun (congrArg CovariantDerivative.toFun hc_eq) σ) y) 0]
  have hscal_eq :
      (ads2H2Metric 2 1).scalarCurvature (cConnection (ads2H2Metric 2 1)) 0 =
        (ads2H2Metric 2 1).scalarCurvature (ads2H2Metric 2 1).leviCivitaConnection 0 := by
    rw [(ads2H2Metric 2 1).scalarCurvature_def, (ads2H2Metric 2 1).scalarCurvature_def, hric_eq]
  refine traceFreePart_ricci_ads2H2Metric_two_one_ne_zero 0 ?_
  ext u v
  rw [LinearMap.BilinForm.traceFreePart_apply, ← (ads2H2Metric 2 1).scalarCurvature_def,
    TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin,
    ContinuousLinearMap.toBilinForm_apply, Nat.cast_ofNat, LinearMap.zero_apply,
    LinearMap.zero_apply]
  have huv := h0 u v; rw [hric_eq, hscal_eq] at huv; linarith

/-- `ads2H2Metric 2 1` is not locally conformally Einstein. -/
theorem not_isLocallyConformallyEinstein_ads2H2Metric_two_one :
    ¬ (IsLocallyConformallyEinstein (ads2H2Metric 2 1)) := by
  rw [(isLocallyConformallyEinstein_iff_satisfiesCRicciEinstein (ads2H2Metric 2 1))
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)) isWeylNondegenerate_ads2H2Metric_two_one]
  exact not_satisfiesCRicciEinstein_ads2H2Metric_two_one

/-- **Negative intended-domain witness**: `ads2H2Metric 2 1` is a curved 4D Lorentzian
Weyl-nondegenerate spacetime that fails `SatisfiesCRicciEinstein` and is not locally conformally
Einstein. -/
theorem ads2H2Metric_two_one_negative_witness :
    (IsLorentzianMetric (ads2H2Metric 2 1)) ∧
      (IsWeylNondegenerate (ads2H2Metric 2 1)) ∧
      ¬ (SatisfiesCRicciEinstein (ads2H2Metric 2 1)) ∧
      ¬ (IsLocallyConformallyEinstein (ads2H2Metric 2 1)) :=
  ⟨isLorentzianMetric_ads2H2Metric 2 1,
    isWeylNondegenerate_ads2H2Metric_two_one,
    not_satisfiesCRicciEinstein_ads2H2Metric_two_one,
    not_isLocallyConformallyEinstein_ads2H2Metric_two_one⟩



end

end Papers.arxiv_2409_17949
