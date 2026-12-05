module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Dare, Markus Kiderlen, Christoph
   Thäle, "A Blaschke–Petkantschin formula for linear and affine subspaces with application to
   intersection probabilities", arXiv:2404.14253, https://arxiv.org/abs/2404.14253, DOI:
   https://doi.org/10.1016/j.na.2024.113672. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.BlaschkePetkantschin.RadialAffineMeasures
public import PaperLib.Geometry.BlaschkePetkantschin.SubspaceDeterminant
public import PaperLib.Geometry.BlaschkePetkantschin.SubspaceIntersection
public import PaperLib.Geometry.BlaschkePetkantschin.RelativeGrassmannian

import PaperLib.Geometry.BlaschkePetkantschin.TupleBlaschkePetkantschin
import PaperLib.Geometry.BlaschkePetkantschin.LinearBlaschkePetkantschin
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Section 3: Rotational Reduction and Fixed-Axis Subspace Determinant Moments

Formalization of Section 3 (`\label{sec:Preliminaries}`) of Emil Dare, Markus Kiderlen, and
Christoph Thäle, *A Blaschke–Petkantschin formula for linear and affine subspaces with application
to intersection probabilities* (`arXiv:2404.14253`):

1. **Rotational action, invariance, rotational mean, and radial profile**
   (`EmilMarkusChristoph.tex:284–300`, `\eqref{eq:fI}`):
   - `rotActFun`: action `(g • f) E = f (rotAct g⁻¹ E)` of $\mathrm{SO}(n)$ on functions on
     `AffineGrassmannian n q`.
   - `IsRotationInvariant`, `isRotationInvariant_iff`: invariance under all $g \in \mathrm{SO}(n)$.
   - `rotationalMean`, `rotationalMeanENNReal`: Haar average over $\mathrm{SO}(n)$, invariance
     (`isRotationInvariant_rotationalMean`, `isRotationInvariant_rotationalMeanENNReal`), and
     measurability (`measurable_rotationalMeanENNReal`, `measurable_rotationalMean`).
   - `exists_radialProfile`, `exists_measurable_radialProfile`: radial representation
     $f(E) = f_I(\mathrm{dist}(0, E))$ (`\eqref{eq:fI}`).
2. **Lemma 3.1 (`\label{Lemma:EnoughRotational}`, `\eqref{eq:lemma21}`,
   `EmilMarkusChristoph.tex:304–333`)**:
   - `lemma_enough_rotational` and Bochner `Integrable` counterpart
     `lemma_enough_rotational_integral`: reduction of the mixed linear-affine intersection
     integral identity to $\mathrm{SO}(n)$-invariant test functions $f$.
3. **Hug–Schneider–Schuster Grassmannian moment constant (`\eqref{eq:HugEtAl}`,
   `EmilMarkusChristoph.tex:337–345`)**:
   - `hssConst` ($A(n, k, r, \alpha)$) and `hssConst_eq_integral_subspaceDet_rpow`.
4. **Rataj's hyperplane-axis factorization and Lemma 3.2 (`\label{Lemma:IntegralSubspaceDet}`,
   `\eqref{eq:roatatFixedAxisSubspDet}`, `EmilMarkusChristoph.tex:347–377`)**:
   - `ratajAxisConst` ($a(n, p, q, \alpha)$) and `ratajAxisConst_eq_hssConst`.
   - `subspaceDet_orthCompl_inter_unit_orth`: Rataj's factorization
     $[L, M] = [L^\perp, M^\perp \cap u^\perp]_{u^\perp} [u, M]$ for $u \in S^{n-1}$ and $u \in L$.
   - `lemma_integral_subspaceDet`: exact evaluation
     $\int_{G(\mathrm{span}\, u, q)} [L, M]^\alpha \, d\nu_q^{\mathrm{span}\, u}(L) =
     a(n, p, q, \alpha) [u, M]^\alpha$.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_14253

open MeasureTheory EuclideanSpace
open scoped ENNReal InnerProductSpace Matrix MeasureTheory
open scoped EuclideanSpace.AffineGrassmannian

/-! ### 1. Rotational Action, Rotational Mean, and Radial Profiles -/

section RotationalAction

/-- Left action of $\mathrm{SO}(n)$ on functions on `EuclideanSpace.AffineGrassmannian n q`,
defined by `(rotActFun g f) E = f (rotAct g⁻¹ E)`. -/
def rotActFun {n q : ℕ} {α : Type*} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (f : AffineGrassmannian n q → α) (E : AffineGrassmannian n q) : α :=
  f (AffineGrassmannian.rotAct g⁻¹ E)

/-- Definitional unfolding of `rotActFun`. -/
theorem rotActFun_def {n q : ℕ} {α : Type*} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (f : AffineGrassmannian n q → α) :
    rotActFun g f = fun E ↦ f (AffineGrassmannian.rotAct g⁻¹ E) := by
  rfl

/-- Pointwise evaluation of `rotActFun`. -/
@[simp, grind =]
theorem rotActFun_apply {n q : ℕ} {α : Type*} (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (f : AffineGrassmannian n q → α) (E : AffineGrassmannian n q) :
    rotActFun g f E = f (AffineGrassmannian.rotAct g⁻¹ E) := by
  rfl

/-- Identity action of `rotActFun`. -/
@[simp, grind =]
theorem rotActFun_one {n q : ℕ} {α : Type*} (f : AffineGrassmannian n q → α) :
    rotActFun (1 : Matrix.specialOrthogonalGroup (Fin n) ℝ) f = f := by
  funext E
  simp only [rotActFun_apply, inv_one, AffineGrassmannian.rotAct_one]

/-- Multiplicativity of `rotActFun`: `rotActFun (g₁ * g₂) f = rotActFun g₁ (rotActFun g₂ f)`. -/
theorem rotActFun_mul {n q : ℕ} {α : Type*} (g₁ g₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (f : AffineGrassmannian n q → α) :
    rotActFun (g₁ * g₂) f = rotActFun g₁ (rotActFun g₂ f) := by
  funext E
  simp only [rotActFun_apply, mul_inv_rev, AffineGrassmannian.rotAct_mul]

/-- A function `f` on `AffineGrassmannian n q` is rotation invariant if `rotActFun g f = f` for all
$g \in \mathrm{SO}(n)$. -/
def IsRotationInvariant {n q : ℕ} {α : Type*} (f : AffineGrassmannian n q → α) : Prop :=
  ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, rotActFun g f = f

/-- Definitional unfolding of `IsRotationInvariant`. -/
theorem isRotationInvariant_def {n q : ℕ} {α : Type*} (f : AffineGrassmannian n q → α) :
    IsRotationInvariant f ↔
      ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, rotActFun g f = f := by
  rfl

/-- Characterization of `IsRotationInvariant` in terms of `rotAct g E`. -/
theorem isRotationInvariant_iff {n q : ℕ} {α : Type*} (f : AffineGrassmannian n q → α) :
    IsRotationInvariant f ↔
      ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (E : AffineGrassmannian n q),
        f (AffineGrassmannian.rotAct g E) = f E := by
  rw [isRotationInvariant_def]
  refine ⟨fun h g E ↦ ?_, fun h g ↦ funext fun E ↦ h g⁻¹ E⟩
  have hg := congrArg (· E) (h g⁻¹)
  simpa only [rotActFun_apply, inv_inv] using hg

/-- Pointwise invariance of a rotation-invariant function under `rotAct`. -/
theorem IsRotationInvariant.apply_rotAct {n q : ℕ} {α : Type*}
    {f : AffineGrassmannian n q → α} (hf : IsRotationInvariant f)
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (E : AffineGrassmannian n q) :
    f (AffineGrassmannian.rotAct g E) = f E :=
  (isRotationInvariant_iff f).mp hf g E

/-- Rotational mean $f_{\mathrm{rot}}(E) = \int_{\mathrm{SO}(n)} (g f)(E)\,d\nu(g)$ of a
real-valued function `f` on `AffineGrassmannian n q`. -/
def rotationalMean {n q : ℕ} (f : AffineGrassmannian n q → ℝ)
    (E : AffineGrassmannian n q) : ℝ :=
  ∫ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
    rotActFun g f E ∂specialOrthogonalHaarProbMeasure n

/-- Definitional unfolding of `rotationalMean`. -/
theorem rotationalMean_def {n q : ℕ} (f : AffineGrassmannian n q → ℝ) :
    rotationalMean f = fun E ↦
      ∫ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        rotActFun g f E ∂specialOrthogonalHaarProbMeasure n := by
  rfl

/-- Pointwise evaluation of `rotationalMean`. -/
@[simp, grind =]
theorem rotationalMean_apply {n q : ℕ} (f : AffineGrassmannian n q → ℝ)
    (E : AffineGrassmannian n q) :
    rotationalMean f E =
      ∫ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        f (AffineGrassmannian.rotAct g⁻¹ E) ∂specialOrthogonalHaarProbMeasure n := by
  rfl

/-- Extended nonnegative rotational mean
$f_{\mathrm{rot}}(E) = \int_{\mathrm{SO}(n)} (g f)(E)\,d\nu(g)$ for `ℝ≥0∞`-valued functions. -/
def rotationalMeanENNReal {n q : ℕ} (f : AffineGrassmannian n q → ℝ≥0∞)
    (E : AffineGrassmannian n q) : ℝ≥0∞ :=
  ∫⁻ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
    rotActFun g f E ∂specialOrthogonalHaarProbMeasure n

/-- Definitional unfolding of `rotationalMeanENNReal`. -/
theorem rotationalMeanENNReal_def {n q : ℕ} (f : AffineGrassmannian n q → ℝ≥0∞) :
    rotationalMeanENNReal f = fun E ↦
      ∫⁻ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        rotActFun g f E ∂specialOrthogonalHaarProbMeasure n := by
  rfl

/-- Pointwise evaluation of `rotationalMeanENNReal`. -/
@[simp, grind =]
theorem rotationalMeanENNReal_apply {n q : ℕ} (f : AffineGrassmannian n q → ℝ≥0∞)
    (E : AffineGrassmannian n q) :
    rotationalMeanENNReal f E =
      ∫⁻ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        f (AffineGrassmannian.rotAct g⁻¹ E) ∂specialOrthogonalHaarProbMeasure n := by
  rfl

/-- The real rotational mean `rotationalMean f` is $\mathrm{SO}(n)$-invariant. -/
theorem isRotationInvariant_rotationalMean {n q : ℕ} (f : AffineGrassmannian n q → ℝ) :
    IsRotationInvariant (rotationalMean f) := by
  rw [isRotationInvariant_iff]
  intro h E
  simp only [rotationalMean_apply]
  have hrew : (fun g : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.rotAct h E))) =
      fun g : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
        f (AffineGrassmannian.rotAct (h⁻¹ * g)⁻¹ E) := by
    funext g
    rw [mul_inv_rev, inv_inv, AffineGrassmannian.rotAct_mul]
  rw [hrew]
  exact integral_mul_left_eq_self
    (fun g ↦ f (AffineGrassmannian.rotAct g⁻¹ E)) h⁻¹

/-- The `ℝ≥0∞` rotational mean `rotationalMeanENNReal f` is $\mathrm{SO}(n)$-invariant for every
measurable function `f`. -/
theorem isRotationInvariant_rotationalMeanENNReal {n q : ℕ} {f : AffineGrassmannian n q → ℝ≥0∞}
    (_hf : Measurable f) :
    IsRotationInvariant (rotationalMeanENNReal f) := by
  rw [isRotationInvariant_iff]
  intro h E
  simp only [rotationalMeanENNReal_apply]
  have hrew : (fun g : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.rotAct h E))) =
      fun g : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
        f (AffineGrassmannian.rotAct (h⁻¹ * g)⁻¹ E) := by
    funext g
    rw [mul_inv_rev, inv_inv, AffineGrassmannian.rotAct_mul]
  rw [hrew]
  exact lintegral_mul_left_eq_self
    (fun g ↦ f (AffineGrassmannian.rotAct g⁻¹ E)) h⁻¹

/-- Strong measurability of `rotationalMean f` when `f : AffineGrassmannian n q → ℝ` is Borel
measurable. -/
theorem stronglyMeasurable_rotationalMean {n q : ℕ} {f : AffineGrassmannian n q → ℝ}
    (hf : Measurable f) :
    StronglyMeasurable (rotationalMean f) := by
  simp only [rotationalMean_def, rotActFun_apply]
  have hjoint : StronglyMeasurable fun p :
      AffineGrassmannian n q × Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      f (AffineGrassmannian.rotAct p.2⁻¹ p.1) :=
    (hf.comp ((AffineGrassmannian.measurable_rotAct n q).comp
      ((measurable_inv.comp measurable_snd).prodMk measurable_fst))).stronglyMeasurable
  exact hjoint.integral_prod_right'

/-- Borel measurability of `rotationalMean f` when `f : AffineGrassmannian n q → ℝ` is Borel
measurable. -/
theorem measurable_rotationalMean {n q : ℕ} {f : AffineGrassmannian n q → ℝ}
    (hf : Measurable f) :
    Measurable (rotationalMean f) :=
  (stronglyMeasurable_rotationalMean hf).measurable

/-- Borel measurability of `rotationalMeanENNReal f` when `f` is Borel measurable. -/
theorem measurable_rotationalMeanENNReal {n q : ℕ} {f : AffineGrassmannian n q → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable (rotationalMeanENNReal f) := by
  simp only [rotationalMeanENNReal_def, rotActFun_apply]
  have hjoint : Measurable fun p :
      AffineGrassmannian n q × Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
      f (AffineGrassmannian.rotAct p.2⁻¹ p.1) :=
    hf.comp ((AffineGrassmannian.measurable_rotAct n q).comp
      ((measurable_inv.comp measurable_snd).prodMk measurable_fst))
  exact hjoint.lintegral_prod_right'

private noncomputable def stdOrthUnitVector {n q : ℕ} (hq : q < n) :
    (Grassmannian.stdCoord n q hq.le).toSubmoduleᗮ :=
  have hpos : 0 < Module.finrank ℝ (Grassmannian.stdCoord n q hq.le).toSubmoduleᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal
      (Grassmannian.stdCoord n q hq.le).toSubmodule
    rw [(Grassmannian.stdCoord n q hq.le).finrank_eq, finrank_euclideanSpace_fin] at h1
    omega
  stdOrthonormalBasis ℝ (Grassmannian.stdCoord n q hq.le).toSubmoduleᗮ ⟨0, hpos⟩

private lemma norm_stdOrthUnitVector {n q : ℕ} (hq : q < n) :
    ‖stdOrthUnitVector hq‖ = 1 :=
  (stdOrthonormalBasis ℝ (Grassmannian.stdCoord n q hq.le).toSubmoduleᗮ).orthonormal.1 _

/-- Existence of a radial profile `f_I : ℝ → α` (`\eqref{eq:fI}`) for any rotation-invariant
function on `AffineGrassmannian n q` with `2 ≤ n` and `q < n`. -/
theorem exists_radialProfile {n q : ℕ} {α : Type*} (hn : 2 ≤ n) (hq : q < n)
    {f : AffineGrassmannian n q → α} (hf : IsRotationInvariant f) :
    ∃ f_I : ℝ → α, ∀ E : AffineGrassmannian n q,
      f E = f_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        (E : Set (EuclideanSpace ℝ (Fin n)))) := by
  refine ⟨AffineGrassmannian.radialProfile hq (stdOrthUnitVector hq) f, fun E ↦ ?_⟩
  exact AffineGrassmannian.eq_radialProfile_infDist_zero hn hq (norm_stdOrthUnitVector hq)
    ((isRotationInvariant_iff f).mp hf) E

/-- Existence of a Borel-measurable radial profile `f_I : ℝ → α` (`\eqref{eq:fI}`) for any
measurable rotation-invariant function on `AffineGrassmannian n q` with `2 ≤ n` and `q < n`. -/
theorem exists_measurable_radialProfile {n q : ℕ} {α : Type*} [MeasurableSpace α]
    (hn : 2 ≤ n) (hq : q < n) {f : AffineGrassmannian n q → α}
    (hf_meas : Measurable f) (hf_inv : IsRotationInvariant f) :
    ∃ f_I : ℝ → α, Measurable f_I ∧ ∀ E : AffineGrassmannian n q,
      f E = f_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
        (E : Set (EuclideanSpace ℝ (Fin n)))) := by
  let v₀ := stdOrthUnitVector hq
  have hv₀ := norm_stdOrthUnitVector hq
  have hinv := (isRotationInvariant_iff f).mp hf_inv
  refine ⟨fun r : ℝ ↦ AffineGrassmannian.radialProfile hq v₀ f |r|, ?_, fun E ↦ ?_⟩
  · exact (AffineGrassmannian.measurable_iff_measurable_radialProfile_abs hn hq hv₀ hinv).mp
      hf_meas
  · dsimp only
    rw [abs_of_nonneg Metric.infDist_nonneg]
    exact AffineGrassmannian.eq_radialProfile_infDist_zero hn hq hv₀ hinv E

end RotationalAction

/-! ### 2. Lemma 3.1: Rotational Reduction of Mixed Linear-Affine Integrals -/

section LemmaEnoughRotational

/-- **Lemma 3.1 (`\label{Lemma:EnoughRotational}`, `\eqref{eq:lemma21}`)**:
To verify the mixed linear-affine intersection integral identity for all measurable functions
`f : AffineGrassmannian n γ → ℝ≥0∞`, it suffices to verify it for measurable,
$\mathrm{SO}(n)$-invariant functions `f`. -/
theorem lemma_enough_rotational {n q γ : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n)
    (hγq : γ < q) (tildeMu : Measure (AffineGrassmannian n (n - q + γ)))
    [SigmaFinite tildeMu]
    (htildeMu : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      tildeMu.map (AffineGrassmannian.rotAct g) = tildeMu)
    {J : AffineGrassmannian n γ → ℝ≥0∞} (hJ_meas : Measurable J)
    (hJ_inv : IsRotationInvariant J)
    (h_inv_eq : ∀ f : AffineGrassmannian n γ → ℝ≥0∞,
      Measurable f → IsRotationInvariant f →
        ∫⁻ L : Grassmannian n q,
          ∫⁻ E : AffineGrassmannian n (n - q + γ),
            f (AffineGrassmannian.interLinear (by omega) E L) ∂tildeMu
          ∂Grassmannian.probMeasure n q hqn.le =
        ∫⁻ E : AffineGrassmannian n γ,
          f E * J E ∂AffineGrassmannian.measure n γ (by omega)) :
    ∀ f : AffineGrassmannian n γ → ℝ≥0∞, Measurable f →
      ∫⁻ L : Grassmannian n q,
        ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear (by omega) E L) ∂tildeMu
        ∂Grassmannian.probMeasure n q hqn.le =
      ∫⁻ E : AffineGrassmannian n γ,
        f E * J E ∂AffineGrassmannian.measure n γ (by omega) := by
  let _ := hn; let _ := hq1
  intro f hf
  have hγn : γ ≤ n := by omega
  have hp : n - q + γ ≤ n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  have hnpq : n ≤ (n - q + γ) + q := by omega
  let νG := Grassmannian.probMeasure n q hqn.le
  let νSO := specialOrthogonalHaarProbMeasure n
  let μγ := AffineGrassmannian.measure n γ hγn
  have hinter_meas : Measurable fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
      f (AffineGrassmannian.interLinear hγn p.2 p.1) :=
    hf.comp ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q) hγn hsum).comp
      measurable_swap)
  have hmp_prod : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      MeasurePreserving
        (Prod.map (Grassmannian.rotAct g⁻¹) (AffineGrassmannian.rotAct g⁻¹))
        (νG.prod tildeMu) (νG.prod tildeMu) := fun g ↦
    (Grassmannian.measurePreserving_rotAct hqn.le g⁻¹).prod
      ⟨(AffineGrassmannian.measurable_rotAct n (n - q + γ)).comp
        (measurable_const.prodMk measurable_id), htildeMu g⁻¹⟩
  have hae_trans : ∀ᵐ p : Grassmannian n q × AffineGrassmannian n (n - q + γ)
      ∂(νG.prod tildeMu),
      p.2.toAffineSubspace.direction ⊔ p.1.toSubmodule = ⊤ := by
    have hm : MeasurableSet {x : AffineGrassmannian n (n - q + γ) × Grassmannian n q |
        x.1.toAffineSubspace.direction ⊔ x.2.toSubmodule = ⊤} :=
      (AffineGrassmannian.isOpen_transverseLinear n (n - q + γ) q hnpq).measurableSet
    have hae := AffineGrassmannian.ae_transverse_prod_probMeasure hp hqn.le hnpq tildeMu
    rw [ae_iff] at hae ⊢
    have hpre : Prod.swap ⁻¹' {x : AffineGrassmannian n (n - q + γ) × Grassmannian n q |
        x.1.toAffineSubspace.direction ⊔ x.2.toSubmodule = ⊤}ᶜ =
        {p : Grassmannian n q × AffineGrassmannian n (n - q + γ) |
          p.2.toAffineSubspace.direction ⊔ p.1.toSubmodule = ⊤}ᶜ := rfl
    change (νG.prod tildeMu)
      {p : Grassmannian n q × AffineGrassmannian n (n - q + γ) |
        p.2.toAffineSubspace.direction ⊔ p.1.toSubmodule = ⊤}ᶜ = 0
    rw [← hpre, ← Measure.map_apply measurable_swap hm.compl, Measure.prod_swap]
    exact hae
  have h_lhs_g : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      (∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu ∂νG) =
        ∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn E L)) ∂tildeMu
          ∂νG := by
    intro g
    have hprod1 : (∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu ∂νG) =
        ∫⁻ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn p.2 p.1) ∂(νG.prod tildeMu) :=
      (lintegral_prod _ hinter_meas.aemeasurable).symm
    have hprod2 : (∫⁻ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear hγn p.2 p.1) ∂(νG.prod tildeMu)) =
        ∫⁻ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn
            (AffineGrassmannian.rotAct g⁻¹ p.2) (Grassmannian.rotAct g⁻¹ p.1))
          ∂(νG.prod tildeMu) := by
      conv_lhs => rw [← (hmp_prod g).map_eq]
      exact lintegral_map hinter_meas (hmp_prod g).measurable
    have hae_eq : (fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
        f (AffineGrassmannian.interLinear hγn
          (AffineGrassmannian.rotAct g⁻¹ p.2) (Grassmannian.rotAct g⁻¹ p.1))) =ᵐ[νG.prod tildeMu]
        fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
          f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn p.2 p.1)) :=
      hae_trans.mono fun p hp_tr ↦ congrArg f
        (AffineGrassmannian.rotAct_interLinear_of_sup_eq_top hγn hsum g⁻¹ hp_tr).symm
    have hmeas_g : Measurable fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
        f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn p.2 p.1)) :=
      hf.comp (((AffineGrassmannian.measurable_rotAct n γ).comp
        (measurable_const.prodMk measurable_id)).comp
        ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q) hγn hsum).comp
          measurable_swap))
    rw [hprod1, hprod2, lintegral_congr_ae hae_eq, lintegral_prod _ hmeas_g.aemeasurable]
  have h_lhs_rot :
      (∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu ∂νG) =
        ∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
          rotationalMeanENNReal f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu ∂νG := by
    have hconst : (∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu ∂νG) =
        ∫⁻ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
          (∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
            f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu ∂νG) ∂νSO := by
      simp [νSO]
    rw [hconst, lintegral_congr h_lhs_g]
    have hmeas_triple : Measurable fun x :
        Matrix.specialOrthogonalGroup (Fin n) ℝ ×
          (Grassmannian n q × AffineGrassmannian n (n - q + γ)) ↦
        f (AffineGrassmannian.rotAct x.1⁻¹
          (AffineGrassmannian.interLinear hγn x.2.2 x.2.1)) :=
      hf.comp ((AffineGrassmannian.measurable_rotAct n γ).comp
        ((measurable_inv.comp measurable_fst).prodMk
          ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q) hγn hsum).comp
            (measurable_swap.comp measurable_snd))))
    have h_inner_meas : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        Measurable fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
          f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn p.2 p.1)) :=
      fun g ↦ hmeas_triple.comp (measurable_const.prodMk measurable_id)
    calc
      ∫⁻ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
            f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn E L)) ∂tildeMu
            ∂νG ∂νSO
        = ∫⁻ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
            ∫⁻ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
              f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn p.2 p.1))
              ∂(νG.prod tildeMu) ∂νSO := by
          refine lintegral_congr fun g ↦ (lintegral_prod _ (h_inner_meas g).aemeasurable).symm
      _ = ∫⁻ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
            ∫⁻ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
              f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn p.2 p.1))
              ∂νSO ∂(νG.prod tildeMu) :=
          lintegral_lintegral_swap hmeas_triple.aemeasurable
      _ = ∫⁻ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
            rotationalMeanENNReal f (AffineGrassmannian.interLinear hγn p.2 p.1)
            ∂(νG.prod tildeMu) := by
          refine lintegral_congr fun p ↦ (rotationalMeanENNReal_apply f _).symm
      _ = ∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
            rotationalMeanENNReal f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu ∂νG := by
          refine lintegral_prod _ ?_
          exact ((measurable_rotationalMeanENNReal hf).comp
            ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q) hγn hsum).comp
              measurable_swap)).aemeasurable
  have h_rhs_g : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      (∫⁻ E : AffineGrassmannian n γ, f E * J E ∂μγ) =
        ∫⁻ E : AffineGrassmannian n γ,
          f (AffineGrassmannian.rotAct g⁻¹ E) * J E ∂μγ := by
    intro g
    have hmpγ : MeasurePreserving (AffineGrassmannian.rotAct g⁻¹) μγ μγ :=
      AffineGrassmannian.measurePreserving_rotAct hγn g⁻¹
    have hmul : Measurable fun E : AffineGrassmannian n γ ↦ f E * J E := hf.mul hJ_meas
    conv_lhs => rw [← hmpγ.map_eq]
    rw [lintegral_map hmul hmpγ.measurable]
    refine lintegral_congr fun E ↦ ?_
    simp only [hJ_inv.apply_rotAct g⁻¹ E]
  have h_rhs_rot :
      (∫⁻ E : AffineGrassmannian n γ, f E * J E ∂μγ) =
        ∫⁻ E : AffineGrassmannian n γ, rotationalMeanENNReal f E * J E ∂μγ := by
    have hconst : (∫⁻ E : AffineGrassmannian n γ, f E * J E ∂μγ) =
        ∫⁻ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
          (∫⁻ E : AffineGrassmannian n γ, f E * J E ∂μγ) ∂νSO := by
      simp [νSO]
    rw [hconst, lintegral_congr h_rhs_g]
    have hmeas_prod : Measurable fun p :
        Matrix.specialOrthogonalGroup (Fin n) ℝ × AffineGrassmannian n γ ↦
        f (AffineGrassmannian.rotAct p.1⁻¹ p.2) * J p.2 :=
      (hf.comp ((AffineGrassmannian.measurable_rotAct n γ).comp
        ((measurable_inv.comp measurable_fst).prodMk measurable_snd))).mul
        (hJ_meas.comp measurable_snd)
    rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
    refine lintegral_congr fun E ↦ ?_
    have hmeas_g : Measurable fun g : Matrix.specialOrthogonalGroup (Fin n) ℝ ↦
        f (AffineGrassmannian.rotAct g⁻¹ E) :=
      hf.comp ((AffineGrassmannian.measurable_rotAct n γ).comp
        (measurable_inv.prodMk measurable_const))
    rw [lintegral_mul_const _ hmeas_g, rotationalMeanENNReal_apply]
  rw [h_lhs_rot, h_rhs_rot]
  exact h_inv_eq (rotationalMeanENNReal f)
    (measurable_rotationalMeanENNReal hf) (isRotationInvariant_rotationalMeanENNReal hf)

/-- Bochner `Integrable` counterpart of **Lemma 3.1 (`\label{Lemma:EnoughRotational}`)**:
for real-valued measurable functions `f : AffineGrassmannian n γ → ℝ` whose intersection
integrand and `J`-weighted integrand are integrable, the mixed linear-affine integral identity
reduces to the case of measurable, $\mathrm{SO}(n)$-invariant functions. -/
theorem lemma_enough_rotational_integral {n q γ : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n)
    (hγq : γ < q) (tildeMu : Measure (AffineGrassmannian n (n - q + γ)))
    [SigmaFinite tildeMu]
    (htildeMu : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      tildeMu.map (AffineGrassmannian.rotAct g) = tildeMu)
    {J : AffineGrassmannian n γ → ℝ} (hJ_meas : Measurable J)
    (hJ_inv : IsRotationInvariant J)
    (h_inv_eq : ∀ f : AffineGrassmannian n γ → ℝ,
      Measurable f → IsRotationInvariant f →
        Integrable (Function.uncurry fun L : Grassmannian n q ↦
          fun E : AffineGrassmannian n (n - q + γ) ↦
            f (AffineGrassmannian.interLinear (by omega) E L))
          ((Grassmannian.probMeasure n q hqn.le).prod tildeMu) →
        Integrable (fun E : AffineGrassmannian n γ ↦ f E * J E)
          (AffineGrassmannian.measure n γ (by omega)) →
        ∫ L : Grassmannian n q,
          ∫ E : AffineGrassmannian n (n - q + γ),
            f (AffineGrassmannian.interLinear (by omega) E L) ∂tildeMu
          ∂Grassmannian.probMeasure n q hqn.le =
        ∫ E : AffineGrassmannian n γ,
          f E * J E ∂AffineGrassmannian.measure n γ (by omega)) :
    ∀ f : AffineGrassmannian n γ → ℝ, Measurable f →
      Integrable (Function.uncurry fun L : Grassmannian n q ↦
        fun E : AffineGrassmannian n (n - q + γ) ↦
          f (AffineGrassmannian.interLinear (by omega) E L))
        ((Grassmannian.probMeasure n q hqn.le).prod tildeMu) →
      Integrable (fun E : AffineGrassmannian n γ ↦ f E * J E)
        (AffineGrassmannian.measure n γ (by omega)) →
      ∫ L : Grassmannian n q,
        ∫ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear (by omega) E L) ∂tildeMu
        ∂Grassmannian.probMeasure n q hqn.le =
      ∫ E : AffineGrassmannian n γ,
        f E * J E ∂AffineGrassmannian.measure n γ (by omega) := by
  let _ := hn; let _ := hq1
  intro f hf hf_int_lhs hf_int_rhs
  have hγn : γ ≤ n := by omega
  have hp : n - q + γ ≤ n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  have hnpq : n ≤ (n - q + γ) + q := by omega
  let νG := Grassmannian.probMeasure n q hqn.le
  let νSO := specialOrthogonalHaarProbMeasure n
  let μγ := AffineGrassmannian.measure n γ hγn
  have hmp_prod : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      MeasurePreserving
        (Prod.map (Grassmannian.rotAct g⁻¹) (AffineGrassmannian.rotAct g⁻¹))
        (νG.prod tildeMu) (νG.prod tildeMu) := fun g ↦
    (Grassmannian.measurePreserving_rotAct hqn.le g⁻¹).prod
      ⟨(AffineGrassmannian.measurable_rotAct n (n - q + γ)).comp
        (measurable_const.prodMk measurable_id), htildeMu g⁻¹⟩
  have hae_trans : ∀ᵐ p : Grassmannian n q × AffineGrassmannian n (n - q + γ)
      ∂(νG.prod tildeMu),
      p.2.toAffineSubspace.direction ⊔ p.1.toSubmodule = ⊤ := by
    have hm : MeasurableSet {x : AffineGrassmannian n (n - q + γ) × Grassmannian n q |
        x.1.toAffineSubspace.direction ⊔ x.2.toSubmodule = ⊤} :=
      (AffineGrassmannian.isOpen_transverseLinear n (n - q + γ) q hnpq).measurableSet
    have hae := AffineGrassmannian.ae_transverse_prod_probMeasure hp hqn.le hnpq tildeMu
    rw [ae_iff] at hae ⊢
    have hpre : Prod.swap ⁻¹' {x : AffineGrassmannian n (n - q + γ) × Grassmannian n q |
        x.1.toAffineSubspace.direction ⊔ x.2.toSubmodule = ⊤}ᶜ =
        {p : Grassmannian n q × AffineGrassmannian n (n - q + γ) |
          p.2.toAffineSubspace.direction ⊔ p.1.toSubmodule = ⊤}ᶜ := rfl
    change (νG.prod tildeMu)
      {p : Grassmannian n q × AffineGrassmannian n (n - q + γ) |
        p.2.toAffineSubspace.direction ⊔ p.1.toSubmodule = ⊤}ᶜ = 0
    rw [← hpre, ← Measure.map_apply measurable_swap hm.compl, Measure.prod_swap]
    exact hae
  have hmeas_triple : Measurable fun x :
      Matrix.specialOrthogonalGroup (Fin n) ℝ ×
        (Grassmannian n q × AffineGrassmannian n (n - q + γ)) ↦
      f (AffineGrassmannian.rotAct x.1⁻¹
        (AffineGrassmannian.interLinear hγn x.2.2 x.2.1)) :=
    hf.comp ((AffineGrassmannian.measurable_rotAct n γ).comp
      ((measurable_inv.comp measurable_fst).prodMk
        ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q) hγn hsum).comp
          (measurable_swap.comp measurable_snd))))
  have hint_triple : Integrable (fun x :
      Matrix.specialOrthogonalGroup (Fin n) ℝ ×
        (Grassmannian n q × AffineGrassmannian n (n - q + γ)) ↦
      f (AffineGrassmannian.rotAct x.1⁻¹
        (AffineGrassmannian.interLinear hγn x.2.2 x.2.1)))
      (νSO.prod (νG.prod tildeMu)) := by
    refine ⟨hmeas_triple.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmeas_triple.eNorm.aemeasurable]
    have h_each : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        (∫⁻ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
          ‖f (AffineGrassmannian.rotAct g⁻¹
            (AffineGrassmannian.interLinear hγn p.2 p.1))‖ₑ ∂(νG.prod tildeMu)) =
        ∫⁻ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
          ‖f (AffineGrassmannian.interLinear hγn p.2 p.1)‖ₑ ∂(νG.prod tildeMu) := by
      intro g
      have hae_enorm : (fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
          ‖f (AffineGrassmannian.rotAct g⁻¹
            (AffineGrassmannian.interLinear hγn p.2 p.1))‖ₑ) =ᵐ[νG.prod tildeMu]
          fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
            ‖f (AffineGrassmannian.interLinear hγn
              (AffineGrassmannian.rotAct g⁻¹ p.2) (Grassmannian.rotAct g⁻¹ p.1))‖ₑ :=
        hae_trans.mono fun p hp_tr ↦ congrArg (fun X ↦ (‖f X‖ₑ : ℝ≥0∞))
          (AffineGrassmannian.rotAct_interLinear_of_sup_eq_top hγn hsum g⁻¹ hp_tr)
      rw [lintegral_congr_ae hae_enorm]
      have hmeas_enorm : Measurable fun p :
          Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
          (‖f (AffineGrassmannian.interLinear hγn p.2 p.1)‖ₑ : ℝ≥0∞) :=
        (hf.comp ((AffineGrassmannian.measurable_interLinear
          (p := n - q + γ) (q := q) hγn hsum).comp measurable_swap)).eNorm
      conv_rhs => rw [← (hmp_prod g).map_eq]
      exact (lintegral_map hmeas_enorm (hmp_prod g).measurable).symm
    simp only [h_each, lintegral_const, measure_univ, mul_one]
    exact hf_int_lhs.2
  have hint_rot_lhs : Integrable (Function.uncurry fun L : Grassmannian n q ↦
      fun E : AffineGrassmannian n (n - q + γ) ↦
        rotationalMean f (AffineGrassmannian.interLinear hγn E L)) (νG.prod tildeMu) := by
    have heq : (Function.uncurry fun L : Grassmannian n q ↦
        fun E : AffineGrassmannian n (n - q + γ) ↦
          rotationalMean f (AffineGrassmannian.interLinear hγn E L)) =
        fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
          ∫ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
            f (AffineGrassmannian.rotAct g⁻¹
              (AffineGrassmannian.interLinear hγn p.2 p.1)) ∂νSO := by
      funext p
      exact rotationalMean_apply f (AffineGrassmannian.interLinear hγn p.2 p.1)
    rw [heq]
    exact hint_triple.integral_prod_right
  have hint_prod_rhs : Integrable (fun p :
      Matrix.specialOrthogonalGroup (Fin n) ℝ × AffineGrassmannian n γ ↦
      f (AffineGrassmannian.rotAct p.1⁻¹ p.2) * J p.2) (νSO.prod μγ) := by
    have hmeas_prod : Measurable fun p :
        Matrix.specialOrthogonalGroup (Fin n) ℝ × AffineGrassmannian n γ ↦
        f (AffineGrassmannian.rotAct p.1⁻¹ p.2) * J p.2 :=
      (hf.comp ((AffineGrassmannian.measurable_rotAct n γ).comp
        ((measurable_inv.comp measurable_fst).prodMk measurable_snd))).mul
        (hJ_meas.comp measurable_snd)
    refine ⟨hmeas_prod.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hmeas_prod.eNorm.aemeasurable]
    have h_each : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        (∫⁻ E : AffineGrassmannian n γ,
          ‖f (AffineGrassmannian.rotAct g⁻¹ E) * J E‖ₑ ∂μγ) =
        ∫⁻ E : AffineGrassmannian n γ, ‖f E * J E‖ₑ ∂μγ := by
      intro g
      have hmpγ : MeasurePreserving (AffineGrassmannian.rotAct g⁻¹) μγ μγ :=
        AffineGrassmannian.measurePreserving_rotAct hγn g⁻¹
      have hrew : (fun E : AffineGrassmannian n γ ↦
          (‖f (AffineGrassmannian.rotAct g⁻¹ E) * J E‖ₑ : ℝ≥0∞)) =
          fun E : AffineGrassmannian n γ ↦
            ‖f (AffineGrassmannian.rotAct g⁻¹ E) * J (AffineGrassmannian.rotAct g⁻¹ E)‖ₑ := by
        funext E
        rw [hJ_inv.apply_rotAct g⁻¹ E]
      rw [hrew]
      conv_rhs => rw [← hmpγ.map_eq]
      exact (lintegral_map (hf.mul hJ_meas).eNorm hmpγ.measurable).symm
    simp only [h_each, lintegral_const, measure_univ, mul_one]
    exact hf_int_rhs.2
  have hint_rot_rhs :
      Integrable (fun E : AffineGrassmannian n γ ↦ rotationalMean f E * J E) μγ := by
    have heq : (fun E : AffineGrassmannian n γ ↦ rotationalMean f E * J E) =
        fun E : AffineGrassmannian n γ ↦
          ∫ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
            f (AffineGrassmannian.rotAct g⁻¹ E) * J E ∂νSO := by
      funext E
      rw [rotationalMean_apply, ← integral_mul_const]
    rw [heq]
    exact hint_prod_rhs.integral_prod_right
  have h_lhs_g : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      (∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu ∂νG) =
        ∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn E L)) ∂tildeMu
          ∂νG := by
    intro g
    have hprod1 : (∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu ∂νG) =
        ∫ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn p.2 p.1) ∂(νG.prod tildeMu) :=
      (integral_prod _ hf_int_lhs).symm
    have hprod2 : (∫ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear hγn p.2 p.1) ∂(νG.prod tildeMu)) =
        ∫ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn
            (AffineGrassmannian.rotAct g⁻¹ p.2) (Grassmannian.rotAct g⁻¹ p.1))
          ∂(νG.prod tildeMu) := by
      conv_lhs => rw [← (hmp_prod g).map_eq]
      have hm_lhs : AEStronglyMeasurable
          (fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
            f (AffineGrassmannian.interLinear hγn p.2 p.1))
          (Measure.map (Prod.map (Grassmannian.rotAct g⁻¹) (AffineGrassmannian.rotAct g⁻¹))
            (νG.prod tildeMu)) := by
        rw [(hmp_prod g).map_eq]
        exact hf_int_lhs.aestronglyMeasurable
      exact integral_map (hmp_prod g).measurable.aemeasurable hm_lhs
    have hae_eq : (fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
        f (AffineGrassmannian.interLinear hγn
          (AffineGrassmannian.rotAct g⁻¹ p.2) (Grassmannian.rotAct g⁻¹ p.1))) =ᵐ[νG.prod tildeMu]
        fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
          f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn p.2 p.1)) :=
      hae_trans.mono fun p hp_tr ↦ congrArg f
        (AffineGrassmannian.rotAct_interLinear_of_sup_eq_top hγn hsum g⁻¹ hp_tr).symm
    have hint_g : Integrable (fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
        f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn p.2 p.1)))
        (νG.prod tildeMu) :=
      ((hmp_prod g).integrable_comp_of_integrable hf_int_lhs).congr hae_eq
    rw [hprod1, hprod2, integral_congr_ae hae_eq, integral_prod _ hint_g]
  have h_lhs_rot :
      (∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu ∂νG) =
        ∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
          rotationalMean f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu ∂νG := by
    have hconst : (∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu ∂νG) =
        ∫ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
          (∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
            f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu ∂νG) ∂νSO := by
      simp [νSO]
    rw [hconst, integral_congr_ae (Filter.Eventually.of_forall h_lhs_g)]
    have h_inner_int : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
        Integrable (fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
          f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn p.2 p.1)))
          (νG.prod tildeMu) := by
      intro g
      have hae_eq : (fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
          f (AffineGrassmannian.interLinear hγn
            (AffineGrassmannian.rotAct g⁻¹ p.2) (Grassmannian.rotAct g⁻¹ p.1))) =ᵐ[νG.prod tildeMu]
          fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
            f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn p.2 p.1)) :=
        hae_trans.mono fun p hp_tr ↦ congrArg f
          (AffineGrassmannian.rotAct_interLinear_of_sup_eq_top hγn hsum g⁻¹ hp_tr).symm
      exact ((hmp_prod g).integrable_comp_of_integrable hf_int_lhs).congr hae_eq
    calc
      ∫ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
            f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn E L)) ∂tildeMu
            ∂νG ∂νSO
        = ∫ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
            ∫ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
              f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn p.2 p.1))
              ∂(νG.prod tildeMu) ∂νSO := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
          exact (integral_prod _ (h_inner_int g)).symm
      _ = ∫ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
            ∫ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
              f (AffineGrassmannian.rotAct g⁻¹ (AffineGrassmannian.interLinear hγn p.2 p.1))
              ∂νSO ∂(νG.prod tildeMu) :=
          integral_integral_swap hint_triple
      _ = ∫ p : Grassmannian n q × AffineGrassmannian n (n - q + γ),
            rotationalMean f (AffineGrassmannian.interLinear hγn p.2 p.1)
            ∂(νG.prod tildeMu) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
          exact (rotationalMean_apply f _).symm
      _ = ∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
            rotationalMean f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu ∂νG :=
          integral_prod _ hint_rot_lhs
  have h_rhs_g : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      (∫ E : AffineGrassmannian n γ, f E * J E ∂μγ) =
        ∫ E : AffineGrassmannian n γ,
          f (AffineGrassmannian.rotAct g⁻¹ E) * J E ∂μγ := by
    intro g
    have hmpγ : MeasurePreserving (AffineGrassmannian.rotAct g⁻¹) μγ μγ :=
      AffineGrassmannian.measurePreserving_rotAct hγn g⁻¹
    have hmul : Measurable fun E : AffineGrassmannian n γ ↦ f E * J E := hf.mul hJ_meas
    conv_lhs => rw [← hmpγ.map_eq]
    rw [integral_map hmpγ.measurable.aemeasurable hmul.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun E ↦ ?_)
    dsimp only
    rw [hJ_inv.apply_rotAct g⁻¹ E]
  have h_rhs_rot :
      (∫ E : AffineGrassmannian n γ, f E * J E ∂μγ) =
        ∫ E : AffineGrassmannian n γ, rotationalMean f E * J E ∂μγ := by
    have hconst : (∫ E : AffineGrassmannian n γ, f E * J E ∂μγ) =
        ∫ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
          (∫ E : AffineGrassmannian n γ, f E * J E ∂μγ) ∂νSO := by
      simp [νSO]
    rw [hconst, integral_congr_ae (Filter.Eventually.of_forall h_rhs_g),
      integral_integral_swap hint_prod_rhs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun E ↦ ?_)
    dsimp only
    rw [rotationalMean_apply, ← integral_mul_const]
  rw [h_lhs_rot, h_rhs_rot]
  exact h_inv_eq (rotationalMean f)
    (measurable_rotationalMean hf) (isRotationInvariant_rotationalMean f)
    hint_rot_lhs hint_rot_rhs

end LemmaEnoughRotational

/-! ### 3. Hug–Schneider–Schuster Grassmannian Moment Constant -/

section HugSchneiderSchuster

/-- Hug–Schneider–Schuster Grassmannian power-moment constant $A(n, k, r, \alpha)$
(`\eqref{eq:HugEtAl}`, `EmilMarkusChristoph.tex:339–344`). When $r = n$, `Finset.range 0 = ∅`
so the product equals $1$. -/
def hssConst (n k r : ℕ) (α : ℝ) : ℝ :=
  ∏ i ∈ Finset.range (n - r),
    (Real.Gamma (((n - i : ℕ) : ℝ) / 2) * Real.Gamma ((((k - i : ℕ) : ℝ) + α) / 2)) /
      (Real.Gamma ((((n - i : ℕ) : ℝ) + α) / 2) * Real.Gamma (((k - i : ℕ) : ℝ) / 2))

/-- Definitional unfolding of `hssConst`. -/
theorem hssConst_def (n k r : ℕ) (α : ℝ) :
    hssConst n k r α =
      ∏ i ∈ Finset.range (n - r),
        (Real.Gamma (((n - i : ℕ) : ℝ) / 2) * Real.Gamma ((((k - i : ℕ) : ℝ) + α) / 2)) /
          (Real.Gamma ((((n - i : ℕ) : ℝ) + α) / 2) * Real.Gamma (((k - i : ℕ) : ℝ) / 2)) := by
  rfl

/-- At `r = n`, `hssConst n k n α = 1`. -/
@[simp, grind =]
theorem hssConst_self (n k : ℕ) (α : ℝ) : hssConst n k n α = 1 := by
  rw [hssConst_def, Nat.sub_self, Finset.prod_range_zero]

/-- Strict positivity of `hssConst n k r α` for `r ≤ n`, `n ≤ r + k`, and `0 ≤ α`. -/
theorem hssConst_pos {n k r : ℕ} (hr : r ≤ n) (hrk : n ≤ r + k) {α : ℝ} (hα : 0 ≤ α) :
    0 < hssConst n k r α := by
  rw [hssConst_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hi_lt : i < n - r := Finset.mem_range.mp hi
  have hni : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hki : (0 : ℝ) < ((k - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))

/-- Nonnegativity of `hssConst n k r α` for `r ≤ n`, `n ≤ r + k`, and `0 ≤ α`. -/
theorem hssConst_nonneg {n k r : ℕ} (hr : r ≤ n) (hrk : n ≤ r + k) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ hssConst n k r α :=
  (hssConst_pos hr hrk hα).le

/-- **Equation (3.3) (`\eqref{eq:HugEtAl}`, `EmilMarkusChristoph.tex:339–344`)**:
Evaluation of the Grassmannian power moment $\int_{G(n, k)} [F, L]^\alpha \, d\nu_k(L)$ as
`hssConst n k r α`. -/
theorem hssConst_eq_integral_subspaceDet_rpow {n k r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ n)
    (hk1 : 1 ≤ k) (hk : k ≤ n) (hrk : n ≤ r + k) {α : ℝ} (hα : 0 ≤ α)
    (F : Grassmannian n r) :
    ∫ L : Grassmannian n k, subspaceDet F.toSubmodule L.toSubmodule ^ α
        ∂Grassmannian.probMeasure n k hk = hssConst n k r α := by
  rw [integral_subspaceDet_rpow hr1 hr hk1 hk hrk hα F, hssConst_def]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hi_lt : i < n - r := Finset.mem_range.mp hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]

end HugSchneiderSchuster

/-! ### 4. Rataj's Hyperplane-Axis Factorization and Lemma 3.2 -/

section RatajAndLemmaIntegralSubspaceDet

/-- Rataj's fixed-axis subspace determinant moment constant $a(n, p, q, \alpha)$
(`EmilMarkusChristoph.tex:354–357`). -/
def ratajAxisConst (n p q : ℕ) (α : ℝ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 p,
    (Real.Gamma (((n - i : ℕ) : ℝ) / 2) *
        Real.Gamma ((((n - q - i + 1 : ℕ) : ℝ) + α) / 2)) /
      (Real.Gamma ((((n - i : ℕ) : ℝ) + α) / 2) *
        Real.Gamma (((n - q - i + 1 : ℕ) : ℝ) / 2))

/-- Definitional unfolding of `ratajAxisConst`. -/
theorem ratajAxisConst_def (n p q : ℕ) (α : ℝ) :
    ratajAxisConst n p q α =
      ∏ i ∈ Finset.Icc 1 p,
        (Real.Gamma (((n - i : ℕ) : ℝ) / 2) *
            Real.Gamma ((((n - q - i + 1 : ℕ) : ℝ) + α) / 2)) /
          (Real.Gamma ((((n - i : ℕ) : ℝ) + α) / 2) *
            Real.Gamma (((n - q - i + 1 : ℕ) : ℝ) / 2)) := by
  rfl

/-- Strict positivity of `ratajAxisConst n p q α` for `1 ≤ q`, `p + q ≤ n`, and `0 ≤ α`. -/
theorem ratajAxisConst_pos {n p q : ℕ} (hq1 : 1 ≤ q) (hpq : p + q ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    0 < ratajAxisConst n p q α := by
  rw [ratajAxisConst_def]
  refine Finset.prod_pos fun i hi ↦ ?_
  simp only [Finset.mem_Icc] at hi
  have h1 : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < ((n - q - i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))

/-- Nonnegativity of `ratajAxisConst n p q α` for `1 ≤ q`, `p + q ≤ n`, and `0 ≤ α`. -/
theorem ratajAxisConst_nonneg {n p q : ℕ} (hq1 : 1 ≤ q) (hpq : p + q ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ ratajAxisConst n p q α :=
  (ratajAxisConst_pos hq1 hpq hα).le

/-- At exponent `α = 0`, `ratajAxisConst n p q 0 = 1` for `1 ≤ q` and `p + q ≤ n`. -/
@[simp, grind =]
theorem ratajAxisConst_zero_exponent {n p q : ℕ} (hq1 : 1 ≤ q) (hpq : p + q ≤ n) :
    ratajAxisConst n p q 0 = 1 := by
  rw [ratajAxisConst_def]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  simp only [Finset.mem_Icc] at hi
  have h1 : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2 : (0 : ℝ) < ((n - q - i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg1 : Real.Gamma (((n - i : ℕ) : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg2 : Real.Gamma (((n - q - i + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  simp only [add_zero]
  exact div_self (mul_ne_zero hg1 hg2)

/-- At `q = 1`, `ratajAxisConst n p 1 α = 1` for `p + 1 ≤ n` and `0 ≤ α`. -/
theorem ratajAxisConst_one_right {n p : ℕ} (hp : p + 1 ≤ n) {α : ℝ} (hα : 0 ≤ α) :
    ratajAxisConst n p 1 α = 1 := by
  rw [ratajAxisConst_def]
  refine Finset.prod_eq_one fun i hi ↦ ?_
  simp only [Finset.mem_Icc] at hi
  have hni : n - 1 - i + 1 = n - i := by omega
  have h1 : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hg1 : Real.Gamma (((n - i : ℕ) : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg2 : Real.Gamma ((((n - i : ℕ) : ℝ) + α) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hni, mul_comm (Real.Gamma ((((n - i : ℕ) : ℝ) + α) / 2))]
  exact div_self (mul_ne_zero hg1 hg2)

/-- Identification of Rataj's constant $a(n, p, q, \alpha)$ with the hyperplane
Hug–Schneider–Schuster constant $A(n - 1, n - q, n - p - 1, \alpha)$
(`EmilMarkusChristoph.tex:375–376`). -/
theorem ratajAxisConst_eq_hssConst {n p q : ℕ} (hn : 2 ≤ n) (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hpq : p + q ≤ n) (α : ℝ) :
    ratajAxisConst n p q α = hssConst (n - 1) (n - q) (n - p - 1) α := by
  let _ := hn; let _ := hp1; let _ := hq1
  rw [ratajAxisConst_def, hssConst_def, show (n - 1) - (n - p - 1) = p by omega]
  refine Finset.prod_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    exact ⟨j + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    rw [show n - 1 - (i - 1) = n - i by omega,
      show n - q - (i - 1) = n - q - i + 1 by omega]

private lemma finrank_span_singleton_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (Submodule.span ℝ {u}) = 1 :=
  finrank_span_singleton (norm_ne_zero_iff.mp (hu ▸ one_ne_zero))

private lemma finrank_orthCompl_unit {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    Module.finrank ℝ (Submodule.span ℝ {u})ᗮ = n - 1 := by
  have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
  rw [finrank_euclideanSpace_fin, finrank_span_singleton_unit hu] at h
  omega

private lemma finrank_inf_orthCompl_unit_of_le {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hSW : Submodule.span ℝ {u} ≤ W) :
    Module.finrank ℝ ((W ⊓ (Submodule.span ℝ {u})ᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))) =
      Module.finrank ℝ W - 1 := by
  let S := Submodule.span ℝ {u}
  have hsup : S ⊔ (W ⊓ Sᗮ) = W := by
    rw [inf_comm]
    exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hSW
  have hinf : S ⊓ (W ⊓ Sᗮ) = ⊥ :=
    disjoint_iff.mp (S.orthogonal_disjoint.mono_right inf_le_right)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq S (W ⊓ Sᗮ)
  rw [hsup, hinf, finrank_bot, add_zero, finrank_span_singleton_unit hu] at hdim
  dsimp only [S] at hdim
  omega

private lemma orthogonal_comap_inf_orthCompl_unit {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hSW : Submodule.span ℝ {u} ≤ W) :
    ((W ⊓ (Submodule.span ℝ {u})ᗮ).comap (Submodule.span ℝ {u})ᗮ.subtype)ᗮ =
      Wᗮ.comap (Submodule.span ℝ {u})ᗮ.subtype := by
  let S := Submodule.span ℝ {u}
  let K := Sᗮ
  ext ⟨x, hxK⟩
  simp only [Submodule.mem_orthogonal, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mem_inf]
  refine ⟨fun h w hwW ↦ ?_, fun h y hy ↦ h y.1 hy.1⟩
  have hw_decomp : w = S.starProjection w + K.starProjection w :=
    (Submodule.starProjection_add_starProjection_orthogonal w).symm
  have h1 : ⟪S.starProjection w, x⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal S x).mp hxK _ (Submodule.starProjection_apply_mem S w)
  have h2 : K.starProjection w ∈ W ∧ K.starProjection w ∈ K := by
    refine ⟨?_, Submodule.starProjection_apply_mem K w⟩
    rw [Submodule.starProjection_orthogonal_val]
    exact W.sub_mem hwW (hSW (Submodule.starProjection_apply_mem S w))
  rw [hw_decomp, inner_add_left, h1, zero_add]
  exact h ⟨K.starProjection w, h2.2⟩ h2

private lemma subspaceDet_eq_one_of_le_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A B : Submodule ℝ E} (hAB : B ≤ Aᗮ) :
    subspaceDet A B = 1 := by
  have hdisj : Disjoint A B := A.orthogonal_disjoint.mono_right hAB
  have hdim : Module.finrank ℝ A + Module.finrank ℝ B ≤ Module.finrank ℝ E := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at h
    exact h ▸ Submodule.finrank_le (A ⊔ B)
  have hA_le : A ≤ Bᗮ := by
    rw [← Submodule.orthogonal_orthogonal A]
    exact Submodule.orthogonal_le hAB
  let bA := stdOrthonormalBasis ℝ A
  refine (sq_eq_sq₀ (subspaceDet_nonneg A B) zero_le_one).mp ?_
  rw [one_pow, subspaceDet_sq_eq_det_gram hdim bA]
  have hG : (Matrix.of fun i j ↦
      ⟪Bᗮ.starProjection (bA i : E), Bᗮ.starProjection (bA j : E)⟫_ℝ) = 1 := by
    ext i j
    have hi : Bᗮ.starProjection (bA i : E) = (bA i : E) :=
      Submodule.starProjection_eq_self_iff.mpr (hA_le (bA i).2)
    have hj : Bᗮ.starProjection (bA j : E) = (bA j : E) :=
      Submodule.starProjection_eq_self_iff.mpr (hA_le (bA j).2)
    simp only [Matrix.of_apply, Matrix.one_apply, hi, hj]
    simpa using orthonormal_iff_ite.mp bA.orthonormal i j
  rw [hG, Matrix.det_one]

private lemma tupleGramVol_cons_append_sub_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : ℕ} (u : E) (x : Fin a → E) (y : Fin b → E) (c : Fin b → ℝ) :
    tupleGramVol (Fin.append (fun _ : Fin 1 ↦ u) (Fin.append x fun j ↦ y j - c j • u)) =
      tupleGramVol (Fin.append (fun _ : Fin 1 ↦ u) (Fin.append x y)) := by
  let σ : Fin (1 + (a + b)) ≃ Fin 1 ⊕ (Fin a ⊕ Fin b) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let z : Fin 1 ⊕ (Fin a ⊕ Fin b) → E := Sum.elim (fun _ ↦ u) (Sum.elim x y)
  let z' : Fin 1 ⊕ (Fin a ⊕ Fin b) → E :=
    Sum.elim (fun _ ↦ u) (Sum.elim x fun j ↦ y j - c j • u)
  have hz : Fin.append (fun _ : Fin 1 ↦ u) (Fin.append x y) = z ∘ σ := by
    funext k
    simp only [Function.comp_apply, σ, Equiv.trans_apply, Equiv.sumCongr_apply]
    rcases h1 : finSumFinEquiv.symm k with i | m
    · have hk : k = finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp h1
      subst hk; simp [z, Fin.append_left]
    · have hk : k = finSumFinEquiv (Sum.inr m) := (Equiv.symm_apply_eq finSumFinEquiv).mp h1
      subst hk
      rcases h2 : finSumFinEquiv.symm m with i | j
      · have hm : m = finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp h2
        subst hm; simp [z, Fin.append_right, Fin.append_left]
      · have hm : m = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq finSumFinEquiv).mp h2
        subst hm; simp [z, Fin.append_right]
  have hz' : Fin.append (fun _ : Fin 1 ↦ u) (Fin.append x fun j ↦ y j - c j • u) = z' ∘ σ := by
    funext k
    simp only [Function.comp_apply, σ, Equiv.trans_apply, Equiv.sumCongr_apply]
    rcases h1 : finSumFinEquiv.symm k with i | m
    · have hk : k = finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp h1
      subst hk; simp [z', Fin.append_left]
    · have hk : k = finSumFinEquiv (Sum.inr m) := (Equiv.symm_apply_eq finSumFinEquiv).mp h1
      subst hk
      rcases h2 : finSumFinEquiv.symm m with i | j
      · have hm : m = finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp h2
        subst hm; simp [z', Fin.append_right, Fin.append_left]
      · have hm : m = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq finSumFinEquiv).mp h2
        subst hm; simp [z', Fin.append_right]
  let B : Matrix (Fin 1) (Fin a ⊕ Fin b) ℝ :=
    Matrix.of fun _ s ↦ match s with | Sum.inl _ => 0 | Sum.inr j => -c j
  let R₀ : Matrix (Fin 1 ⊕ (Fin a ⊕ Fin b)) (Fin 1 ⊕ (Fin a ⊕ Fin b)) ℝ :=
    Matrix.fromBlocks 1 B 0 1
  let R : Matrix (Fin (1 + (a + b))) (Fin (1 + (a + b))) ℝ := R₀.reindex σ.symm σ.symm
  have hR_det : R.det = 1 := by
    dsimp only [R, R₀]
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one,
      mul_one]
  have hlin : z' ∘ σ = fun k ↦ ∑ i : Fin (1 + (a + b)), R i k • (z ∘ σ) i := by
    have hR : ∀ (s t : Fin 1 ⊕ (Fin a ⊕ Fin b)),
        R (σ.symm s) (σ.symm t) =
          match s, t with
          | Sum.inl _, Sum.inl _ => 1
          | Sum.inl _, Sum.inr (Sum.inl _) => 0
          | Sum.inl _, Sum.inr (Sum.inr j) => -c j
          | Sum.inr _, Sum.inl _ => 0
          | Sum.inr (Sum.inl i₁), Sum.inr (Sum.inl i₂) => if i₁ = i₂ then 1 else 0
          | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
          | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
          | Sum.inr (Sum.inr j₁), Sum.inr (Sum.inr j₂) => if j₁ = j₂ then 1 else 0 := by
      intro s t
      have h1 : R (σ.symm s) (σ.symm t) = R₀ s t := by
        dsimp only [R]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [h1]
      have hi : ∀ a : Fin 1, a = 0 := Subsingleton.eq_zero
      rcases s with i₁ | (i₁ | j₁) <;> rcases t with i₂ | (i₂ | j₂) <;>
        simp [R₀, B, Matrix.one_apply, hi]
    funext k
    obtain ⟨t, rfl⟩ := σ.symm.surjective k
    have hsum_eq : (∑ i : Fin (1 + (a + b)), R i (σ.symm t) • (z ∘ σ) i) =
        ∑ s : Fin 1 ⊕ (Fin a ⊕ Fin b), R (σ.symm s) (σ.symm t) • z s := by
      refine Fintype.sum_equiv σ (fun i ↦ R i (σ.symm t) • (z ∘ σ) i)
        (fun s ↦ R (σ.symm s) (σ.symm t) • z s) fun i ↦ ?_
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hsum_eq]
    simp only [Function.comp_apply, Equiv.apply_symm_apply, hR, Fintype.sum_sum_type,
      Fin.sum_univ_one]
    rcases t with i | (i | j)
    · simp [z, z']
    · simp [z, z']
    · simp [z, z', sub_eq_add_neg, add_comm]
  rw [hz', hz, hlin, tupleGramVol_linearCombination, hR_det, abs_one, one_mul]

/-- **Rataj's hyperplane-axis subspace determinant factorization**
(`EmilMarkusChristoph.tex:360–370`, `\cite[Lem.~4.1]{Rataj1999}`):
for any unit vector $u \in S^{n-1}$, $M \in G(n, p)$, and $L \in G(\mathrm{span}\, u, q)$
with $p + q \le n$,
$$[L, M] = [L^\perp,\, M^\perp \cap u^\perp]_{u^\perp} \cdot [u, M],$$
where the first factor on the right-hand side is evaluated in the hyperplane $u^\perp$. -/
theorem subspaceDet_orthCompl_inter_unit_orth {n p q : ℕ} (hpq : p + q ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (M : Grassmannian n p)
    (L : Grassmannian.Containing (Submodule.span ℝ {u}) q) :
    subspaceDet L.1.toSubmodule M.toSubmodule =
      subspaceDet
        (L.1.toSubmoduleᗮ.comap (Submodule.span ℝ {u})ᗮ.subtype)
        ((M.toSubmoduleᗮ ⊓ (Submodule.span ℝ {u})ᗮ).comap (Submodule.span ℝ {u})ᗮ.subtype) *
        subspaceDet (Submodule.span ℝ {u}) M.toSubmodule := by
  let S := Submodule.span ℝ {u}
  let K := Sᗮ
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hfinS : Module.finrank ℝ S = 1 := finrank_span_singleton hu_ne
  have hq1 : 1 ≤ q := by
    have h := Submodule.finrank_mono L.2
    rw [hfinS, L.1.finrank_eq] at h
    exact h
  by_cases huM : u ∈ M.toSubmodule
  · have hdimLM : Module.finrank ℝ L.1.toSubmodule + Module.finrank ℝ M.toSubmodule ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [L.1.finrank_eq, M.finrank_eq, finrank_euclideanSpace_fin]
      omega
    have hLM_zero : subspaceDet L.1.toSubmodule M.toSubmodule = 0 := by
      rw [subspaceDet_eq_zero_iff_of_le hdimLM]
      intro hbot
      have hu_mem : u ∈ L.1.toSubmodule ⊓ M.toSubmodule :=
        ⟨L.2 (Submodule.mem_span_singleton_self u), huM⟩
      rw [hbot] at hu_mem
      exact hu_ne ((Submodule.mem_bot ℝ).mp hu_mem)
    have hdimSM : Module.finrank ℝ S + Module.finrank ℝ M.toSubmodule ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [hfinS, M.finrank_eq, finrank_euclideanSpace_fin]
      omega
    have huM_zero : subspaceDet S M.toSubmodule = 0 := by
      rw [subspaceDet_eq_zero_iff_of_le hdimSM]
      intro hbot
      have hu_mem : u ∈ S ⊓ M.toSubmodule := ⟨Submodule.mem_span_singleton_self u, huM⟩
      rw [hbot] at hu_mem
      exact hu_ne ((Submodule.mem_bot ℝ).mp hu_mem)
    rw [hLM_zero, huM_zero, mul_zero]
  · let L' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := L.1.toSubmodule ⊓ K
    have hfinL' : Module.finrank ℝ L' = q - 1 := by
      dsimp only [L', K, S]
      rw [finrank_inf_orthCompl_unit_of_le hu L.2, L.1.finrank_eq]
    have hdisjSM : Disjoint S M.toSubmodule :=
      ((Submodule.disjoint_span_singleton (K := ℝ)).mpr fun h ↦ absurd h huM).symm
    have hfinMS :
        Module.finrank ℝ ((M.toSubmodule ⊔ S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))) =
          p + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq M.toSubmodule S
      rw [inf_comm, disjoint_iff.mp hdisjSM, finrank_bot, add_zero, M.finrank_eq, hfinS] at h
      omega
    let M' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (M.toSubmodule ⊔ S) ⊓ K
    have hfinM' : Module.finrank ℝ M' = p := by
      dsimp only [M', K, S]
      dsimp only [S] at hfinMS
      rw [finrank_inf_orthCompl_unit_of_le hu le_sup_right, hfinMS]
      omega
    let bL' : OrthonormalBasis (Fin (q - 1)) ℝ L' :=
      (stdOrthonormalBasis ℝ L').reindex (finCongr hfinL')
    let bM : OrthonormalBasis (Fin p) ℝ M.toSubmodule :=
      (stdOrthonormalBasis ℝ M.toSubmodule).reindex (finCongr M.finrank_eq)
    let u₁ : Fin 1 → EuclideanSpace ℝ (Fin n) := fun _ ↦ u
    let v : Fin (q - 1) → EuclideanSpace ℝ (Fin n) :=
      fun i ↦ (bL' i : EuclideanSpace ℝ (Fin n))
    let w : Fin p → EuclideanSpace ℝ (Fin n) :=
      fun j ↦ (bM j : EuclideanSpace ℝ (Fin n))
    have hu₁_orth : Orthonormal ℝ u₁ := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [Subsingleton.elim i j]
      simp [u₁, hu]
    have hv_orth : Orthonormal ℝ v := bL'.orthonormal.comp_linearIsometry L'.subtypeₗᵢ
    have hw_orth : Orthonormal ℝ w :=
      bM.orthonormal.comp_linearIsometry M.toSubmodule.subtypeₗᵢ
    have hspan_u₁ : Submodule.span ℝ (Set.range u₁) = S := by
      have hr : Set.range u₁ = {u} := by
        ext x; simp [u₁]
      rw [hr]
    have hspan_v : Submodule.span ℝ (Set.range v) = L' := by
      have hr : Set.range v = L'.subtype '' Set.range bL' := Set.range_comp _ _
      rw [hr, ← Submodule.map_span, ← OrthonormalBasis.coe_toBasis bL', bL'.toBasis.span_eq,
        Submodule.map_top, Submodule.range_subtype]
    have hspan_w : Submodule.span ℝ (Set.range w) = M.toSubmodule := by
      have hr : Set.range w = M.toSubmodule.subtype '' Set.range bM := Set.range_comp _ _
      rw [hr, ← Submodule.map_span, ← OrthonormalBasis.coe_toBasis bM, bM.toBasis.span_eq,
        Submodule.map_top, Submodule.range_subtype]
    have hspan_u₁v : Submodule.span ℝ (Set.range (Fin.append u₁ v)) = L.1.toSubmodule := by
      have hr : Set.range (Fin.append u₁ v) = Set.range u₁ ∪ Set.range v := by
        ext x
        simp only [Set.mem_range, Set.mem_union]
        refine ⟨?_, ?_⟩
        · rintro ⟨k, rfl⟩
          obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
          rcases s with i | j
          · exact Or.inl ⟨i, by simp [Fin.append_left]⟩
          · exact Or.inr ⟨j, by simp [Fin.append_right]⟩
        · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
          · exact ⟨finSumFinEquiv (Sum.inl i), by simp [Fin.append_left]⟩
          · exact ⟨finSumFinEquiv (Sum.inr j), by simp [Fin.append_right]⟩
      rw [hr, Submodule.span_union, hspan_u₁, hspan_v]
      dsimp only [S, L', K]
      rw [inf_comm]
      exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection L.2
    have hvol_of_orth : ∀ {m : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n)),
        Orthonormal ℝ f → tupleGramVol f = 1 := fun f hf ↦ by
      rw [tupleGramVol_def, show (Matrix.of fun i j ↦ ⟪f i, f j⟫_ℝ) = 1 from by
        ext i j; simp [orthonormal_iff_ite.mp hf i j, Matrix.one_apply],
        Matrix.det_one, Real.sqrt_one]
    have hvol_u₁v : tupleGramVol (Fin.append u₁ v) = 1 := by
      rw [tupleGramVol_append (by rw [finrank_euclideanSpace_fin]; omega) u₁ v,
        hvol_of_orth _ hu₁_orth, hvol_of_orth _ hv_orth, hspan_u₁, hspan_v,
        subspaceDet_eq_one_of_le_orthogonal inf_le_right, mul_one, mul_one]
    have hvol_lhs : tupleGramVol (Fin.append (Fin.append u₁ v) w) =
        subspaceDet L.1.toSubmodule M.toSubmodule := by
      rw [tupleGramVol_append (by rw [finrank_euclideanSpace_fin]; omega) (Fin.append u₁ v) w,
        hvol_u₁v, hvol_of_orth _ hw_orth, hspan_u₁v, hspan_w, one_mul, one_mul]
    let c : Fin p → ℝ := fun j ↦ ⟪u, w j⟫_ℝ
    let w' : Fin p → EuclideanSpace ℝ (Fin n) := fun j ↦ w j - c j • u
    have hw'_memK : ∀ j : Fin p, w' j ∈ K := fun j ↦ by
      rw [Submodule.mem_orthogonal]
      intro z hz
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
      suffices h0 : ⟪w' j, u⟫_ℝ = 0 by rw [real_inner_comm, h0, mul_zero]
      dsimp only [w', c]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow,
        mul_one, real_inner_comm, sub_self]
    have hvol_w'_eq : tupleGramVol w' = subspaceDet S M.toSubmodule := by
      have h1 : tupleGramVol (Fin.append u₁ w') = tupleGramVol (Fin.append u₁ w) := by
        have h := tupleGramVol_cons_append_sub_smul u (Fin.elim0 : Fin 0 → _) w c
        let σ₀ : Fin (1 + (0 + p)) ≃ Fin (1 + p) :=
          finSumFinEquiv.symm.trans
            ((Equiv.sumCongr (Equiv.refl (Fin 1)) (finCongr (Nat.zero_add p))).trans finSumFinEquiv)
        have happ : ∀ f : Fin p → EuclideanSpace ℝ (Fin n),
            Fin.append (fun _ : Fin 1 ↦ u)
              (Fin.append (Fin.elim0 : Fin 0 → EuclideanSpace ℝ (Fin n)) f) =
              (Fin.append u₁ f) ∘ σ₀ := fun f ↦ by
          funext k
          obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
          rcases s with i | m
          · simp [σ₀, Fin.append_left, u₁]
          · obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective m
            rcases t with i | j
            · exact Fin.elim0 i
            · simp [σ₀, Fin.append_right]
        rw [happ _, happ _, tupleGramVol_reindex, tupleGramVol_reindex] at h
        exact h
      have hspan_w' : Submodule.span ℝ (Set.range w') ≤ K := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact hw'_memK j
      have h2 : tupleGramVol (Fin.append u₁ w') = tupleGramVol w' := by
        rw [tupleGramVol_append (by rw [finrank_euclideanSpace_fin]; omega) u₁ w',
          hvol_of_orth _ hu₁_orth, hspan_u₁, subspaceDet_eq_one_of_le_orthogonal hspan_w',
          one_mul, mul_one]
      have h3 : tupleGramVol (Fin.append u₁ w) = subspaceDet S M.toSubmodule := by
        rw [tupleGramVol_append (by rw [finrank_euclideanSpace_fin]; omega) u₁ w,
          hvol_of_orth _ hu₁_orth, hvol_of_orth _ hw_orth, hspan_u₁, hspan_w, one_mul, one_mul]
      rw [← h2, h1, h3]
    have hspan_w'_eq : Submodule.span ℝ (Set.range w') = M' := by
      have hle : Submodule.span ℝ (Set.range w') ≤ M' := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        refine ⟨(M.toSubmodule ⊔ S).sub_mem (Submodule.mem_sup_left (bM j).2)
          (Submodule.mem_sup_right (Submodule.smul_mem S _
            (Submodule.mem_span_singleton_self u))),
          hw'_memK j⟩
      have hdimSM : Module.finrank ℝ S + Module.finrank ℝ M.toSubmodule ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [hfinS, M.finrank_eq, finrank_euclideanSpace_fin]
        omega
      have hpos : 0 < tupleGramVol w' := by
        rw [hvol_w'_eq, subspaceDet_pos_iff_of_le hdimSM]
        exact hdisjSM
      have hli : LinearIndependent ℝ w' := (tupleGramVol_pos_iff_linearIndependent w').mp hpos
      exact Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_span_eq_card hli, Fintype.card_fin, hfinM'])
    let v_K : Fin (q - 1) → K := fun i ↦ ⟨v i, (bL' i).2.2⟩
    let w'_K : Fin p → K := fun j ↦ ⟨w' j, hw'_memK j⟩
    have hspan_vK : Submodule.span ℝ (Set.range v_K) = L'.comap K.subtype := by
      apply Submodule.map_injective_of_injective K.injective_subtype
      rw [Submodule.map_span, ← Set.range_comp,
        Submodule.map_comap_eq_of_le (inf_le_right.trans_eq K.range_subtype.symm)]
      exact hspan_v
    have hspan_w'K : Submodule.span ℝ (Set.range w'_K) = M'.comap K.subtype := by
      apply Submodule.map_injective_of_injective K.injective_subtype
      rw [Submodule.map_span, ← Set.range_comp,
        Submodule.map_comap_eq_of_le (inf_le_right.trans_eq K.range_subtype.symm)]
      exact hspan_w'_eq
    have hvol_vK : tupleGramVol v_K = 1 := by
      rw [← tupleGramVol_coe_submodule K v_K]
      exact hvol_of_orth _ hv_orth
    have hvol_w'K : tupleGramVol w'_K = subspaceDet S M.toSubmodule := by
      rw [← tupleGramVol_coe_submodule K w'_K]
      exact hvol_w'_eq
    have hvol_vw' : tupleGramVol (Fin.append v w') =
        subspaceDet
          (L.1.toSubmoduleᗮ.comap K.subtype)
          ((M.toSubmoduleᗮ ⊓ K).comap K.subtype) *
          subspaceDet S M.toSubmodule := by
      have hcoe : Fin.append v w' =
          fun idx : Fin ((q - 1) + p) ↦
            ((Fin.append v_K w'_K idx : K) : EuclideanSpace ℝ (Fin n)) := by
        funext idx
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
        rcases s with i | j <;> simp [Fin.append_left, Fin.append_right, v_K, w'_K]
      have hdimK : (q - 1) + p ≤ Module.finrank ℝ K := by
        rw [finrank_orthCompl_unit hu]; omega
      rw [hcoe, tupleGramVol_coe_submodule K (Fin.append v_K w'_K),
        tupleGramVol_append hdimK v_K w'_K, hvol_vK, hvol_w'K, one_mul, hspan_vK, hspan_w'K,
        mul_comm]
      congr 1
      dsimp only [L', M', K, S]
      rw [← subspaceDet_orthogonal (((L.1.toSubmodule ⊓ (Submodule.span ℝ {u})ᗮ)).comap
          (Submodule.span ℝ {u})ᗮ.subtype)
          ((((M.toSubmodule ⊔ Submodule.span ℝ {u}) ⊓ (Submodule.span ℝ {u})ᗮ)).comap
          (Submodule.span ℝ {u})ᗮ.subtype),
        orthogonal_comap_inf_orthCompl_unit L.2,
        orthogonal_comap_inf_orthCompl_unit
          (le_sup_right : Submodule.span ℝ {u} ≤ M.toSubmodule ⊔ Submodule.span ℝ {u}),
        Submodule.inf_orthogonal M.toSubmodule (Submodule.span ℝ {u})]
    have hspan_vw' : Submodule.span ℝ (Set.range (Fin.append v w')) ≤ K := by
      rw [Submodule.span_le]
      rintro _ ⟨idx, rfl⟩
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective idx
      rcases s with i | j
      · simpa [Fin.append_left] using (bL' i).2.2
      · simpa [Fin.append_right] using hw'_memK j
    have hassoc : tupleGramVol (Fin.append (Fin.append u₁ v) w) =
        tupleGramVol (Fin.append u₁ (Fin.append v w)) := by
      let τ : Fin ((1 + (q - 1)) + p) ≃ Fin (1 + ((q - 1) + p)) :=
        finSumFinEquiv.symm.trans
          ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin p))).trans
            ((Equiv.sumAssoc (Fin 1) (Fin (q - 1)) (Fin p)).trans
              ((Equiv.sumCongr (Equiv.refl (Fin 1)) finSumFinEquiv).trans finSumFinEquiv)))
      have h_eq : Fin.append (Fin.append u₁ v) w = (Fin.append u₁ (Fin.append v w)) ∘ τ := by
        funext k
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
        rcases s with s1 | j
        · obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective s1
          rcases t with i | r
          · simp [τ, Fin.append_left]
          · simp [τ, Fin.append_left, Fin.append_right]
        · simp [τ, Fin.append_right]
      rw [h_eq]
      exact tupleGramVol_reindex _ _
    rw [← hvol_lhs, hassoc, ← tupleGramVol_cons_append_sub_smul u v w c,
      tupleGramVol_append (by rw [finrank_euclideanSpace_fin]; omega) u₁ (Fin.append v w'),
      hvol_of_orth _ hu₁_orth, hspan_u₁, subspaceDet_eq_one_of_le_orthogonal hspan_vw',
      one_mul, mul_one, hvol_vw']

/-- **Lemma 3.2 (`\label{Lemma:IntegralSubspaceDet}`, `\eqref{eq:roatatFixedAxisSubspDet}`,
`EmilMarkusChristoph.tex:347–377`)**:
For $n \ge 2$, $\alpha \ge 0$, $p, q \in \{1, \dots, n - 1\}$ with $p + q \le n$, $u \in S^{n-1}$,
and $M \in G(n, p)$,
$$\int_{G(\mathrm{span}\, u, q)} [L, M]^\alpha \, d\nu_q^{\mathrm{span}\, u}(L)
= a(n, p, q, \alpha) [u, M]^\alpha.$$ -/
theorem lemma_integral_subspaceDet {n p q : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 ≤ α)
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) (hpq : p + q ≤ n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (M : Grassmannian n p) :
    ∫ L : Grassmannian.Containing (Submodule.span ℝ {u}) q,
        subspaceDet L.1.toSubmodule M.toSubmodule ^ α
        ∂Grassmannian.containingProbMeasure (Submodule.span ℝ {u}) q
          (by rw [finrank_span_singleton_unit hu]; exact hq1)
          (by omega) =
      ratajAxisConst n p q α * subspaceDet (Submodule.span ℝ {u}) M.toSubmodule ^ α := by
  let S := Submodule.span ℝ {u}
  let K := Sᗮ
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hfinS : Module.finrank ℝ S = 1 := finrank_span_singleton hu_ne
  have hSq : Module.finrank ℝ S ≤ q := by rw [hfinS]; exact hq1
  have hqn : q ≤ n := by omega
  have hfinK : Module.finrank ℝ K = n - 1 := finrank_orthCompl_unit hu
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simp [ratajAxisConst_zero_exponent hq1 hpq]
  · by_cases huM : u ∈ M.toSubmodule
    · have hdimSM : Module.finrank ℝ S + Module.finrank ℝ M.toSubmodule ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [hfinS, M.finrank_eq, finrank_euclideanSpace_fin]
        omega
      have huM_zero : subspaceDet (Submodule.span ℝ {u}) M.toSubmodule = 0 := by
        rw [subspaceDet_eq_zero_iff_of_le hdimSM]
        intro hbot
        have hu_mem : u ∈ S ⊓ M.toSubmodule := ⟨Submodule.mem_span_singleton_self u, huM⟩
        rw [hbot] at hu_mem
        exact hu_ne ((Submodule.mem_bot ℝ).mp hu_mem)
      have hL_zero : ∀ L : Grassmannian.Containing S q,
          subspaceDet L.1.toSubmodule M.toSubmodule ^ α = 0 := fun L ↦ by
        have hdimLM : Module.finrank ℝ L.1.toSubmodule + Module.finrank ℝ M.toSubmodule ≤
            Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
          rw [L.1.finrank_eq, M.finrank_eq, finrank_euclideanSpace_fin]
          omega
        have h0 : subspaceDet L.1.toSubmodule M.toSubmodule = 0 := by
          rw [subspaceDet_eq_zero_iff_of_le hdimLM]
          intro hbot
          have hu_mem : u ∈ L.1.toSubmodule ⊓ M.toSubmodule :=
            ⟨L.2 (Submodule.mem_span_singleton_self u), huM⟩
          rw [hbot] at hu_mem
          exact hu_ne ((Submodule.mem_bot ℝ).mp hu_mem)
        rw [h0, Real.zero_rpow hα_pos.ne']
      simp only [hL_zero, integral_zero, huM_zero, Real.zero_rpow hα_pos.ne', mul_zero]
    · rcases eq_or_lt_of_le hq1 with hq1_eq | hq2
      · subst hq1_eq
        have hL_eq : ∀ L : Grassmannian.Containing S 1, L.1.toSubmodule = S := fun L ↦
          (Submodule.eq_of_le_of_finrank_eq L.2 (by rw [hfinS, L.1.finrank_eq])).symm
        simp only [hL_eq, integral_const, probReal_univ, one_smul,
          ratajAxisConst_one_right hpq hα, one_mul]
        rfl
      · have hfactor : ∀ L : Grassmannian.Containing S q,
            subspaceDet L.1.toSubmodule M.toSubmodule ^ α =
              subspaceDet
                (L.1.toSubmoduleᗮ.comap K.subtype)
                ((M.toSubmoduleᗮ ⊓ K).comap K.subtype) ^ α *
                subspaceDet S M.toSubmodule ^ α := fun L ↦ by
          rw [subspaceDet_orthCompl_inter_unit_orth hpq hu M L,
            Real.mul_rpow (subspaceDet_nonneg _ _) (subspaceDet_nonneg _ _)]
        simp_rw [hfactor]
        rw [integral_mul_const]
        congr 1
        let e : EuclideanSpace ℝ (Fin (n - 1)) ≃ₗᵢ[ℝ] Sᗮ :=
          ((stdOrthonormalBasis ℝ K).reindex (finCongr hfinK)).repr.symm
        let φ : Grassmannian (n - 1) (n - q) ≃ₜ Grassmannian.Containing S q :=
          (Grassmannian.embedContainedIn e).trans
            (Grassmannian.orthComplContainingEquiv S hqn).symm
        have hnq_m : n - q ≤ n - 1 := by omega
        have hfinS_orth : Module.finrank ℝ Sᗮ = n - 1 := hfinK
        have hnq : n - q ≤ Module.finrank ℝ Sᗮ := by rw [hfinS_orth]; exact hnq_m
        have hmp_emb : MeasurePreserving (Grassmannian.embedContainedIn (p := n - q) e)
            (Grassmannian.probMeasure (n - 1) (n - q) hnq_m)
            (Grassmannian.containedInProbMeasure Sᗮ (n - q) hnq) :=
          ⟨(Grassmannian.embedContainedIn e).continuous.measurable,
            (Grassmannian.containedInProbMeasure_eq_map_embedContainedIn e hnq_m hnq).symm⟩
        have hmp_φ : MeasurePreserving φ.toMeasurableEquiv
            (Grassmannian.probMeasure (n - 1) (n - q) hnq_m)
            (Grassmannian.containingProbMeasure S q hSq hqn) :=
          (MeasurePreserving.symm (Grassmannian.orthComplContainingEquiv S hqn).toMeasurableEquiv
            (Grassmannian.measurePreserving_orthComplContainingEquiv S hSq hqn hnq)).comp
            hmp_emb
        have hdisjSM : Disjoint S M.toSubmodule :=
          ((Submodule.disjoint_span_singleton (K := ℝ)).mpr fun h ↦ absurd h huM).symm
        have hfinMS :
            Module.finrank ℝ ((M.toSubmodule ⊔ S : Submodule ℝ (EuclideanSpace ℝ (Fin n)))) =
              p + 1 := by
          have h := Submodule.finrank_sup_add_finrank_inf_eq M.toSubmodule S
          rw [inf_comm, disjoint_iff.mp hdisjSM, finrank_bot, add_zero, M.finrank_eq, hfinS] at h
          omega
        have hfinMK :
            Module.finrank ℝ ((M.toSubmoduleᗮ ⊓ K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))) =
              n - p - 1 := by
          rw [Submodule.inf_orthogonal M.toSubmodule S]
          have h := Submodule.finrank_add_finrank_orthogonal (M.toSubmodule ⊔ S)
          rw [finrank_euclideanSpace_fin, hfinMS] at h
          omega
        let F_sub : Submodule ℝ (EuclideanSpace ℝ (Fin (n - 1))) :=
          ((M.toSubmoduleᗮ ⊓ K).comap K.subtype).map e.symm.toLinearMap
        have hfinF : Module.finrank ℝ F_sub = n - p - 1 := by
          have hmap : ((M.toSubmoduleᗮ ⊓ K).comap K.subtype).map K.subtype =
              M.toSubmoduleᗮ ⊓ K :=
            Submodule.map_comap_eq_of_le (inf_le_right.trans_eq K.range_subtype.symm)
          have h1 := Submodule.finrank_map_subtype_eq K ((M.toSubmoduleᗮ ⊓ K).comap K.subtype)
          have h2 := LinearEquiv.finrank_map_eq e.symm.toLinearEquiv
            ((M.toSubmoduleᗮ ⊓ K).comap K.subtype)
          rw [h2, ← h1, hmap, hfinMK]
        let F : Grassmannian (n - 1) (n - p - 1) := ⟨F_sub, hfinF⟩
        have hF_map : (M.toSubmoduleᗮ ⊓ K).comap K.subtype = F.toSubmodule.map e.toLinearMap := by
          change (M.toSubmoduleᗮ ⊓ K).comap K.subtype =
            (((M.toSubmoduleᗮ ⊓ K).comap K.subtype).map e.symm.toLinearMap).map e.toLinearMap
          ext y
          simp only [Submodule.mem_map, LinearIsometryEquiv.coe_toLinearEquiv,
            LinearEquiv.coe_coe]
          refine ⟨fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩, ?_⟩
          rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          rwa [e.apply_symm_apply]
        have hφ_sub : ∀ W : Grassmannian (n - 1) (n - q),
            (φ W).1.toSubmoduleᗮ.comap K.subtype = W.toSubmodule.map e.toLinearMap := by
          intro W
          have h1 : (φ W).1.toSubmoduleᗮ =
              (Grassmannian.embedContainedIn e W).1.toSubmodule := by
            rw [← Grassmannian.toSubmodule_orthComplEquiv hqn (φ W).1,
              ← Grassmannian.coe_orthComplContainingEquiv S hqn (φ W)]
            exact congrArg (fun C : Grassmannian.ContainedIn K (n - q) ↦ C.1.toSubmodule)
              ((Grassmannian.orthComplContainingEquiv S hqn).apply_symm_apply _)
          rw [h1, Grassmannian.toSubmodule_embedContainedIn]
          ext y
          simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map,
            LinearMap.coe_comp, Function.comp_apply, LinearIsometry.coe_toLinearMap,
            LinearIsometryEquiv.coe_toLinearIsometry]
          refine ⟨?_, ?_⟩
          · rintro ⟨w, hwW, hwy⟩
            exact ⟨w, hwW, Subtype.ext hwy⟩
          · rintro ⟨w, hwW, rfl⟩
            exact ⟨w, hwW, rfl⟩
        have h_meas_eq : Grassmannian.containingProbMeasure (Submodule.span ℝ {u}) q
            (by rw [finrank_span_singleton_unit hu]; exact hq1) (by omega) =
            Grassmannian.containingProbMeasure S q hSq hqn := rfl
        rw [h_meas_eq, ← hmp_φ.integral_comp']
        simp only [Homeomorph.toMeasurableEquiv_coe]
        have h_integrand : (fun W : Grassmannian (n - 1) (n - q) ↦
            subspaceDet ((φ W).1.toSubmoduleᗮ.comap K.subtype)
              ((M.toSubmoduleᗮ ⊓ K).comap K.subtype) ^ α) =
            fun W : Grassmannian (n - 1) (n - q) ↦
              subspaceDet F.toSubmodule W.toSubmodule ^ α := by
          funext W
          rw [hφ_sub W, hF_map, subspaceDet_map_linearIsometryEquiv e W.toSubmodule F.toSubmodule,
            subspaceDet_comm W.toSubmodule F.toSubmodule]
        rw [h_integrand, hssConst_eq_integral_subspaceDet_rpow (n := n - 1) (r := n - p - 1)
          (k := n - q) (by omega) (by omega) (by omega) hnq_m (by omega) hα F,
          ratajAxisConst_eq_hssConst hn hp1 hq1 hpq α]

end RatajAndLemmaIntegralSubspaceDet

end Papers.arxiv_2404_14253

end

end
