module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Orbits of the hyperoctahedral
   group as Euclidean designs", arXiv:2406.04023, https://arxiv.org/abs/2406.04023. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Core Definitions for Euclidean Designs on Hyperoctahedral Orbits

Formalizes the foundational definitions of Béla Bajnok, *Orbits of the hyperoctahedral group
as Euclidean designs* (`arXiv:2406.04023`, Section 1):

1. **Spherical averages and Euclidean $t$-designs (`\label{DEF}`)**:
   `sphereSurfaceArea`, `sphereAverage`, `normSpectrum`, `layer`, `weightDist`,
   `IsEuclideanDesign`, `HasMaxStrength`, and `IsAntipodal`.
2. **Hyperoctahedral group $H \le O(n)$ and generalized regular hyperoctahedra $\mathcal{I}_k^n$**:
   `coordRefl`, `coordTransp`, `hyperoctahedralGroup`, `actOrtho`, `baseVec`,
   `genHyperoctahedron`, `card_genHyperoctahedron`, `hyperoctUnion`, and `orbitWeight`.
3. **Full symmetry (`\label{DEFF}`) and the arithmetic predicate $G(k_1, k_2)$**:
   `IsFullySymmetricSet`, `IsFullySymmetricDesign`, `polyG`, and `HasPropertyG`.

## Main declarations

* `Papers.«arxiv-2406.04023».sphereSurfaceArea`, `Papers.«arxiv-2406.04023».sphereAverage`
* `Papers.«arxiv-2406.04023».IsEuclideanDesign`, `Papers.«arxiv-2406.04023».HasMaxStrength`,
  `Papers.«arxiv-2406.04023».IsAntipodal`
* `Papers.«arxiv-2406.04023».hyperoctahedralGroup`, `Papers.«arxiv-2406.04023».genHyperoctahedron`,
  `Papers.«arxiv-2406.04023».card_genHyperoctahedron`, `Papers.«arxiv-2406.04023».hyperoctUnion`,
  `Papers.«arxiv-2406.04023».orbitWeight`
* `Papers.«arxiv-2406.04023».IsFullySymmetricDesign`, `Papers.«arxiv-2406.04023».polyG`,
  `Papers.«arxiv-2406.04023».HasPropertyG`

## Source correspondence

* `main.tex`:
  * Section 1 (`\label{DEF}`): `IsEuclideanDesign`, `HasMaxStrength`.
  * Section 1 (hyperoctahedral group $H$ and $\mathcal{I}_k^n$): `hyperoctahedralGroup`,
    `genHyperoctahedron`, `card_genHyperoctahedron`, `hyperoctUnion`, `orbitWeight`.
  * Section 1 (`\label{DEFF}`): `IsFullySymmetricSet`, `IsFullySymmetricDesign`.
  * Section 1 ($G(k_1, k_2)$ and property $G$): `polyG`, `HasPropertyG`,
    `not_hasPropertyG_of_mod_three_eq_zero`, `hasPropertyG_of_mod_three_eq_two`,
    `hasPropertyG_quadratic_family`.

## Formalization notes

None.
-/

@[expose] public section

open Finset MeasureTheory Metric MvPolynomial Set TauCeti TauCeti.Probability
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2406_04023

/-! ### 1. Spherical Averages and Euclidean $t$-Designs -/

/-- The $(n-1)$-dimensional surface area $\sigma^n(S_r^{n-1}) =
\frac{2 r^{n-1} \pi^{n/2}}{\Gamma(n/2)}$ of the sphere of radius $r$ in $\mathbb{R}^n$. -/
noncomputable def sphereSurfaceArea (n : ℕ) (r : ℝ) : ℝ :=
  2 * r ^ (n - 1) * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2)

/-- Definitional unfolding of `sphereSurfaceArea`. -/
theorem sphereSurfaceArea_def (n : ℕ) (r : ℝ) :
    sphereSurfaceArea n r =
      2 * r ^ (n - 1) * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := rfl

/-- The continuous average $\overline{f}_{S_r^{n-1}}$ of a polynomial $f$ on the sphere of radius
$r$ centered at the origin in $\mathbb{R}^n$, expressed via the rotation-invariant unit-sphere
probability measure `uniformSphereMeasure`. -/
noncomputable def sphereAverage {n : ℕ} (r : ℝ) (f : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    MvPolynomial.eval (fun i ↦ r * u.1 i) f
      ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

/-- Definitional unfolding of `sphereAverage`. -/
theorem sphereAverage_def {n : ℕ} (r : ℝ) (f : MvPolynomial (Fin n) ℝ) :
    sphereAverage r f =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        MvPolynomial.eval (fun i ↦ r * u.1 i) f
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := rfl

/-- Positivity of the sphere surface area $\sigma^n(S_r^{n-1})$ for $n \ge 1$ and $r > 0$. -/
theorem sphereSurfaceArea_pos {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    0 < sphereSurfaceArea n r := by
  rw [sphereSurfaceArea_def]
  have hn2 : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hΓ : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos hn2
  have hpi : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  positivity

/-- The $(n - 1)$-dimensional Euclidean Hausdorff surface measure of $S_r^{n-1} \subset
\mathbb{R}^n$ ($r > 0$) equals `sphereSurfaceArea n r`. -/
theorem euclideanHausdorffMeasure_sphere_eq_sphereSurfaceArea (n : ℕ) {r : ℝ}
    (hr : 0 < r) :
    (μHE[n - 1] : Measure (EuclideanSpace ℝ (Fin n))) (Metric.sphere 0 r) =
      ENNReal.ofReal (sphereSurfaceArea n r) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hsph := TauCeti.euclideanHausdorffMeasure_sphere (E := EuclideanSpace ℝ (Fin n)) 0 hr
  rw [← TauCeti.euclideanHausdorffMeasure_sphere_zero_one,
    TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal, hdim,
    ← ENNReal.ofReal_pow hr.le] at hsph
  have harea1_nonneg : 0 ≤ 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [Real.Gamma_zero]
    · have hΓ : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
      have hpi : 0 < Real.pi ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
      positivity
  rw [hsph, ← ENNReal.ofReal_mul harea1_nonneg, sphereSurfaceArea_def]
  congr 1
  ring

/-- Evaluation of a polynomial on `EuclideanSpace ℝ (Fin n)` via coordinate functions. -/
noncomputable def evalVec {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval (fun i ↦ x i) f

/-- Definitional unfolding of `evalVec`. -/
theorem evalVec_def {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalVec f x = MvPolynomial.eval (fun i ↦ x i) f := rfl

/-- Evaluating a constant polynomial `C c` under `evalVec` yields `c`. -/
@[simp]
theorem evalVec_C {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalVec (MvPolynomial.C c) x = c := by
  simp [evalVec]

/-- `evalVec` distributes over polynomial addition. -/
@[simp]
theorem evalVec_add {n : ℕ} (f g : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalVec (f + g) x = evalVec f x + evalVec g x := by
  simp [evalVec]

/-- `evalVec` distributes over polynomial subtraction. -/
@[simp]
theorem evalVec_sub {n : ℕ} (f g : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalVec (f - g) x = evalVec f x - evalVec g x := by
  simp [evalVec]

/-- `evalVec` distributes over polynomial multiplication. -/
@[simp]
theorem evalVec_mul {n : ℕ} (f g : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalVec (f * g) x = evalVec f x * evalVec g x := by
  simp [evalVec]

/-- `evalVec` commutes with scalar multiplication. -/
@[simp]
theorem evalVec_smul {n : ℕ} (c : ℝ) (f : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    evalVec (c • f) x = c * evalVec f x := by
  simp [evalVec]

/-- On the unit sphere (`r = 1`), `sphereAverage 1 f` is the integral of `evalVec f`. -/
theorem sphereAverage_one {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    sphereAverage 1 f =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        evalVec f u.1 ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  simp [sphereAverage_def, evalVec_def]

/-- For $n \ge 1$ and $r > 0$, `sphereAverage r f` equals the surface integral of `f` over
$S_r^{n-1}$ divided by `sphereSurfaceArea n r`:
$\overline{f}_{S_r^{n-1}} = \frac{1}{\sigma^n(S_r^{n-1})} \int_{S_r^{n-1}} f(x)\, d\sigma^n(x)$. -/
theorem sphereAverage_eq_setIntegral_div_sphereSurfaceArea {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : 0 < r) (f : MvPolynomial (Fin n) ℝ) :
    sphereAverage r f =
      (∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) r, evalVec f x ∂μHE[n - 1]) /
        sphereSurfaceArea n r := by
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  have hresc := TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one
    (E := E) (n - 1) 0 hr (evalVec f)
  simp only [zero_add, smul_eq_mul] at hresc
  have hrest : (μHE[n - 1] : Measure E).restrict (Metric.sphere 0 1) =
      (volume : Measure E).toSphere.map (↑) := by
    simpa [hdim] using TauCeti.euclideanHausdorffMeasure_restrict_sphere (E := E)
  have hunit : ∫ u in Metric.sphere (0 : E) 1, evalVec f (r • u) ∂μHE[n - 1] =
      ∫ u : Metric.sphere (0 : E) 1, evalVec f (r • u.1) ∂(volume : Measure E).toSphere := by
    rw [hrest, (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map]
  have htot : ((volume : Measure E).toSphere Set.univ) =
      ENNReal.ofReal (sphereSurfaceArea n 1) := by
    rw [TauCeti.toSphere_volume_apply_univ, hdim, sphereSurfaceArea_def, one_pow, mul_one]
  have ha1_pos : 0 < sphereSurfaceArea n 1 := sphereSurfaceArea_pos hn zero_lt_one
  have hunif : sphereAverage r f =
      (sphereSurfaceArea n 1)⁻¹ *
        ∫ u : Metric.sphere (0 : E) 1, evalVec f (r • u.1) ∂(volume : Measure E).toSphere := by
    rw [sphereAverage_def, uniformSphereMeasure_def, integral_smul_measure, htot,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal ha1_pos.le, smul_eq_mul]
    rfl
  have hscale_area : sphereSurfaceArea n r = r ^ (n - 1) * sphereSurfaceArea n 1 := by
    simp only [sphereSurfaceArea_def, one_pow, mul_one]
    ring
  have hrpow_ne : (r ^ (n - 1) : ℝ) ≠ 0 := pow_ne_zero _ hr.ne'
  rw [hresc, hunit, hunif, hscale_area]
  field_simp [hrpow_ne, ha1_pos.ne']

/-- For a homogeneous polynomial of degree `d`, `sphereAverage r f = r ^ d * sphereAverage 1 f`. -/
theorem sphereAverage_of_isHomogeneous {n d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsHomogeneous d) (r : ℝ) :
    sphereAverage r f = r ^ d * sphereAverage 1 f := by
  rw [sphereAverage_def, sphereAverage_one, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  have hsc := hf.eval_smul r (fun i ↦ u.1 i)
  simpa [evalVec_def, Pi.smul_def, smul_eq_mul] using hsc

/-- The norm spectrum $R = \{ \|x\| \mid x \in \mathcal{X} \}$ of a finite point set
$\mathcal{X} \subset \mathbb{R}^n$. -/
noncomputable def normSpectrum {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n))) : Finset ℝ :=
  X.image (fun x ↦ ‖x‖)

/-- Definitional unfolding of `normSpectrum`. -/
theorem normSpectrum_def {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n))) :
    normSpectrum X = X.image (fun x ↦ ‖x‖) := rfl

/-- The spherical layer $\mathcal{X}_r = \{ x \in \mathcal{X} \mid \|x\| = r \}$. -/
noncomputable def layer {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  X.filter (fun x ↦ ‖x‖ = r)

/-- Definitional unfolding of `layer`. -/
theorem layer_def {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n))) (r : ℝ) :
    layer X r = X.filter (fun x ↦ ‖x‖ = r) := rfl

/-- The weight distribution $W_r = \sum_{x \in \mathcal{X}_r} w(x)$ on $R$. -/
noncomputable def weightDist {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) : ℝ :=
  ∑ x ∈ layer X r, w x

/-- Definitional unfolding of `weightDist`. -/
theorem weightDist_def {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ) :
    weightDist X w r = ∑ x ∈ layer X r, w x := rfl

/-- Partitioning a sum over `X` into layers indexed by `normSpectrum X`. -/
theorem sum_eq_sum_normSpectrum_layer {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∑ x ∈ X, g x = ∑ r ∈ normSpectrum X, ∑ x ∈ layer X r, g x := by
  dsimp only [normSpectrum, layer]
  exact (Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem _ hx) g).symm

/-- **Euclidean $t$-design** (Neumaier–Seidel): a finite set
$\mathcal{X} \subset \mathbb{R}^n \setminus \{0\}$ with a positive weight function
$w : \mathcal{X} \to \mathbb{R}^+$ such that $\sum_{r \in R} W_r \overline{f}_{S_r^{n-1}} =
\sum_{x \in \mathcal{X}} w(x) f(x)$ holds for every polynomial $f$ of total degree at most $t$. -/
def IsEuclideanDesign {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℕ) : Prop :=
  (∀ x ∈ X, x ≠ 0) ∧
  (∀ x ∈ X, 0 < w x) ∧
  ∀ f : MvPolynomial (Fin n) ℝ, f.totalDegree ≤ t →
    ∑ r ∈ normSpectrum X, weightDist X w r * sphereAverage r f = ∑ x ∈ X, w x * evalVec f x

/-- Definitional unfolding of `IsEuclideanDesign`. -/
theorem isEuclideanDesign_def {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℕ) :
    IsEuclideanDesign X w t =
      ((∀ x ∈ X, x ≠ 0) ∧
        (∀ x ∈ X, 0 < w x) ∧
        ∀ f : MvPolynomial (Fin n) ℝ, f.totalDegree ≤ t →
          ∑ r ∈ normSpectrum X, weightDist X w r * sphereAverage r f =
            ∑ x ∈ X, w x * evalVec f x) := rfl

/-- Strength monotonicity: every Euclidean $t_2$-design is a Euclidean $t_1$-design for
$t_1 \le t_2$. -/
theorem IsEuclideanDesign.mono {n t₁ t₂ : ℕ} {X : Finset (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsEuclideanDesign X w t₂) (hle : t₁ ≤ t₂) :
    IsEuclideanDesign X w t₁ :=
  ⟨h.1, h.2.1, fun f hf ↦ h.2.2 f (hf.trans hle)⟩

/-- `HasMaxStrength X w t` asserts that `(X, w)` is a Euclidean $t$-design and is not a Euclidean
$t'$-design for any $t' > t$. -/
def HasMaxStrength {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℕ) : Prop :=
  IsEuclideanDesign X w t ∧ ∀ t' : ℕ, IsEuclideanDesign X w t' → t' ≤ t

/-- A weighted set `(X, w)` is **antipodal** if $x \in \mathcal{X}$ implies $-x \in \mathcal{X}$
and $w(-x) = w(x)$. -/
def IsAntipodal {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ X, -x ∈ X ∧ w (-x) = w x

/-! ### 2. Hyperoctahedral Group $H \le O(n)$ and Generalized Regular Hyperoctahedra -/

/-- The coordinate reflection $\rho_i \in O(n)$ negating the $i$-th coordinate. -/
noncomputable def coordRefl {n : ℕ} (i : Fin n) : Matrix.orthogonalGroup (Fin n) ℝ :=
  TauCeti.orthogonalDiagonalReflection ℝ i

/-- The coordinate transposition $\sigma_{i, j} \in O(n)$ swapping coordinates $i$ and $j$. -/
noncomputable def coordTransp {n : ℕ} (i j : Fin n) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨(Equiv.swap i j).permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ (Equiv.swap i j)⟩

/-- The **hyperoctahedral group** $H \le O(n)$ (Weyl group of type $B_n$), generated by all
coordinate reflections $\rho_i$ and coordinate transpositions $\sigma_{i, j}$. -/
noncomputable def hyperoctahedralGroup (n : ℕ) : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ) :=
  Subgroup.closure
    (Set.range (coordRefl (n := n)) ∪ { g | ∃ i j : Fin n, g = coordTransp i j })

/-- Restricting transposition generators to $i_1 < i_2$ generates the same hyperoctahedral group
`hyperoctahedralGroup n`. -/
theorem hyperoctahedralGroup_eq_closure_lt (n : ℕ) :
    hyperoctahedralGroup n =
      Subgroup.closure
        (Set.range (coordRefl (n := n)) ∪
          { g | ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧ g = coordTransp i₁ i₂ }) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono ?_)
  · rintro g (hg | ⟨i, j, rfl⟩)
    · exact Subgroup.subset_closure (Or.inl hg)
    · rcases lt_trichotomy i j with hij | rfl | hji
      · exact Subgroup.subset_closure (Or.inr ⟨i, j, hij, rfl⟩)
      · have h1 : coordTransp i i = 1 := by
          refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
          simp [coordTransp, Equiv.Perm.permMatrix, Matrix.one_apply]
        rw [h1]
        exact Subgroup.one_mem _
      · have hswap : coordTransp i j = coordTransp j i := by
          simp [coordTransp, Equiv.swap_comm]
        rw [hswap]
        exact Subgroup.subset_closure (Or.inr ⟨j, i, hji, rfl⟩)
  · rintro g (hg | ⟨i₁, i₂, _, rfl⟩)
    · exact Or.inl hg
    · exact Or.inr ⟨i₁, i₂, rfl⟩

/-- Left action of an orthogonal matrix $g \in O(n)$ on $\mathbb{R}^n$. -/
noncomputable def actOrtho {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp)

/-- Coordinate evaluation of `actOrtho g x` as a matrix-vector product. -/
@[simp]
theorem actOrtho_apply {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    actOrtho g x i = ∑ j : Fin n, (g : Matrix (Fin n) (Fin n) ℝ) i j * x j := rfl

/-- The identity orthogonal matrix acts trivially under `actOrtho`. -/
@[simp]
theorem actOrtho_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    actOrtho (1 : Matrix.orthogonalGroup (Fin n) ℝ) x = x := by
  ext i
  simp [actOrtho, Matrix.one_mulVec]

/-- `actOrtho` is a left action of `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem actOrtho_mul {n : ℕ} (g h : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    actOrtho (g * h) x = actOrtho g (actOrtho h x) := by
  ext i
  simp [actOrtho, Matrix.mulVec_mulVec]

/-- `actOrtho g` commutes with scalar multiplication. -/
theorem actOrtho_smul {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    actOrtho g (c • x) = c • actOrtho g x := by
  ext i
  simp [actOrtho, Matrix.mulVec_smul]

/-- `actOrtho g` commutes with negation. -/
theorem actOrtho_neg {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    actOrtho g (-x) = -actOrtho g x := by
  simpa using actOrtho_smul g (-1) x

/-- Every orthogonal matrix preserves the Euclidean norm under `actOrtho`. -/
theorem norm_actOrtho {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖actOrtho g x‖ = ‖x‖ := by
  have hsq : ‖actOrtho g x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hdot := (Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp g.2) x.ofLp x.ofLp
    simpa [dotProduct, Matrix.mulVec, sq] using hdot
  nlinarith [norm_nonneg (actOrtho g x), norm_nonneg x]

private lemma list_prod_mem_hyperoctahedralGroup {n : ℕ}
    (L : List (Matrix.orthogonalGroup (Fin n) ℝ))
    (hL : ∀ g ∈ L, g ∈ hyperoctahedralGroup n) :
    L.prod ∈ hyperoctahedralGroup n := by
  induction L with
  | nil => exact Subgroup.one_mem _
  | cons g gs ih =>
    rw [List.prod_cons]
    exact Subgroup.mul_mem _ (hL g List.mem_cons_self)
      (ih fun x hx ↦ hL x (List.mem_cons_of_mem g hx))

private lemma list_prod_diagonal_apply {n : ℕ} (L : List (Fin n → ℝ)) (a b : Fin n) :
    ((L.map Matrix.diagonal).prod) a b =
      if a = b then (L.map (fun f ↦ f a)).prod else 0 := by
  induction L generalizing a b with
  | nil =>
    simp [Matrix.one_apply]
  | cons f fs ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, List.map_cons, List.prod_cons]
    have hsum : ∑ x : Fin n, Matrix.diagonal f a x * (fs.map Matrix.diagonal).prod x b =
        ∑ x : Fin n, (if a = x then f a else 0) *
          (if x = b then (fs.map (fun g ↦ g x)).prod else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.diagonal_apply, ih x b]
    rw [hsum]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa
        simp [Ne.symm hxa]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hax : a = x
      · subst hax
        simp [hab]
      · simp [hax]

private lemma coe_list_map_prod_orthogonalGroup {n : ℕ} {α : Type*}
    (f : α → Matrix.orthogonalGroup (Fin n) ℝ) (l : List α) :
    (((l.map f).prod : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (l.map (fun x ↦ (f x : Matrix (Fin n) (Fin n) ℝ))).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- `-1` belongs to `hyperoctahedralGroup n` as the product of all coordinate reflections. -/
theorem neg_one_mem_hyperoctahedralGroup (n : ℕ) :
    (-1 : Matrix.orthogonalGroup (Fin n) ℝ) ∈ hyperoctahedralGroup n := by
  let L : List (Matrix.orthogonalGroup (Fin n) ℝ) :=
    (List.finRange n).map (fun i ↦ coordRefl i)
  have hprod : L.prod = (-1 : Matrix.orthogonalGroup (Fin n) ℝ) := by
    refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
    dsimp only [L]
    rw [coe_list_map_prod_orthogonalGroup]
    have hmap :
        ((List.finRange n).map (fun x ↦ (coordRefl x : Matrix (Fin n) (Fin n) ℝ))) =
        ((List.finRange n).map (fun i ↦ Function.update (1 : Fin n → ℝ) i (-1))).map
          Matrix.diagonal := by
      simp only [List.map_map, Function.comp_def, coordRefl,
        TauCeti.coe_orthogonalDiagonalReflection]
    rw [hmap, list_prod_diagonal_apply]
    have hneg1 : ((-1 : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) a b =
        -(1 : Matrix (Fin n) (Fin n) ℝ) a b := rfl
    rw [hneg1]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, List.map_map, Function.comp_def, Matrix.one_apply]
      have hlist : ∀ l : List (Fin n), l.Nodup →
          (l.map (fun i ↦ Function.update (1 : Fin n → ℝ) i (-1) a)).prod =
          if a ∈ l then -1 else 1 := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.nodup_cons] at hl
          rw [List.map_cons, List.prod_cons, ih hl.2]
          by_cases hax : a = x
          · subst hax
            simp [hl.1]
          · simp [hax]
      rw [hlist (List.finRange n) (List.nodup_finRange n)]
      simp
    · simp [hab]
  rw [← hprod]
  refine list_prod_mem_hyperoctahedralGroup L ?_
  intro g hg
  rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
  exact Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)

private lemma permMatrix_entry {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    (σ.permMatrix ℝ) a b = if σ a = b then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

private lemma signedPermMatrix_entry {n : ℕ} (ε : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n))
    (a b : Fin n) :
    (Matrix.diagonal (fun i ↦ ((ε i : ℤ) : ℝ)) * σ.permMatrix ℝ) a b =
      if σ a = b then ((ε a : ℤ) : ℝ) else 0 := by
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, permMatrix_entry]
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hja
    simp [Ne.symm hja]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- A matrix is a **signed permutation matrix** if each row and column has a unique nonzero
entry, and that entry lies in `{-1, 1}`. -/
def IsSignedPermMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (ε : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n)),
    M = Matrix.diagonal (fun i ↦ ((ε i : ℤ) : ℝ)) * σ.permMatrix ℝ

/-- Every signed permutation matrix is orthogonal. -/
theorem isSignedPermMatrix_mem_orthogonalGroup {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSignedPermMatrix M) : M ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rcases hM with ⟨ε, σ, rfl⟩
  have hdiag : Matrix.diagonal (fun i : Fin n ↦ ((ε i : ℤ) : ℝ)) ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1; funext i
    have hε : ((ε i : ℤ) : ℝ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    simpa [sq] using hε
  exact Submonoid.mul_mem _ hdiag (Matrix.permMatrix_mem_orthogonalGroup ℝ σ)

private lemma actOrtho_signedPermMatrix {n : ℕ} (ε : Fin n → ℤˣ) (σ : Equiv.Perm (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    actOrtho
      ⟨Matrix.diagonal (fun j ↦ ((ε j : ℤ) : ℝ)) * σ.permMatrix ℝ,
        isSignedPermMatrix_mem_orthogonalGroup ⟨ε, σ, rfl⟩⟩ x i =
      ((ε i : ℤ) : ℝ) * x (σ i) := by
  simp [actOrtho_apply]

/-- The hyperoctahedral group consists precisely of the signed permutation matrices. -/
theorem mem_hyperoctahedralGroup_iff_isSignedPermMatrix {n : ℕ}
    (g : Matrix.orthogonalGroup (Fin n) ℝ) :
    g ∈ hyperoctahedralGroup n ↔ IsSignedPermMatrix (g : Matrix (Fin n) (Fin n) ℝ) := by
  constructor
  · intro hg
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · rintro x (⟨i, rfl⟩ | ⟨i, j, rfl⟩)
      · refine ⟨Function.update 1 i (-1), 1, ?_⟩
        refine Matrix.ext fun a b ↦ ?_
        rw [signedPermMatrix_entry]
        simp only [coordRefl, TauCeti.coe_orthogonalDiagonalReflection, Matrix.diagonal_apply,
          Equiv.Perm.coe_one, id_eq]
        by_cases hab : a = b
        · subst hab
          by_cases hai : a = i <;> simp [hai]
        · simp [hab]
      · refine ⟨1, Equiv.swap i j, ?_⟩
        refine Matrix.ext fun a b ↦ ?_
        rw [signedPermMatrix_entry]
        simp [coordTransp]
    · refine ⟨1, 1, ?_⟩
      refine Matrix.ext fun a b ↦ ?_
      rw [signedPermMatrix_entry]
      simp [Matrix.one_apply]
    · rintro x y _ _ ⟨ε₁, σ₁, hx⟩ ⟨ε₂, σ₂, hy⟩
      refine ⟨fun i ↦ ε₁ i * ε₂ (σ₁ i), σ₂ * σ₁, ?_⟩
      refine Matrix.ext fun a b ↦ ?_
      rw [Submonoid.coe_mul, hx, hy, signedPermMatrix_entry, Matrix.mul_apply]
      simp_rw [signedPermMatrix_entry]
      rw [Finset.sum_eq_single (σ₁ a)]
      · simp
      · intro z _ hz
        simp [Ne.symm hz]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    · rintro x _ ⟨ε, σ, hx⟩
      refine ⟨fun i ↦ ε (σ.symm i), σ.symm, ?_⟩
      have hinv : ((x⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
          (x : Matrix (Fin n) (Fin n) ℝ)ᵀ := rfl
      refine Matrix.ext fun a b ↦ ?_
      rw [hinv, hx, Matrix.transpose_apply, signedPermMatrix_entry, signedPermMatrix_entry]
      by_cases hσ : σ.symm a = b
      · subst hσ; simp
      · have hσ' : ¬ (σ b = a) := fun h ↦ hσ (σ.symm_apply_eq.mpr h.symm)
        simp [hσ, hσ']
  · rintro ⟨ε, σ, hM⟩
    let d : Matrix.orthogonalGroup (Fin n) ℝ :=
      ⟨Matrix.diagonal (fun i ↦ ((ε i : ℤ) : ℝ)), by
        rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
          ← Matrix.diagonal_one]
        congr 1; funext i
        rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]⟩
    let p : Matrix.orthogonalGroup (Fin n) ℝ :=
      ⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩
    have hgdp : g = d * p := Subtype.ext hM
    rw [hgdp]
    refine Subgroup.mul_mem _ ?_ ?_
    · let f : Fin n → Matrix.orthogonalGroup (Fin n) ℝ :=
        fun i ↦ if ε i = -1 then coordRefl i else 1
      let L : List (Matrix.orthogonalGroup (Fin n) ℝ) := (List.finRange n).map f
      have hd_prod : d = L.prod := by
        refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
        dsimp only [L]
        rw [coe_list_map_prod_orthogonalGroup]
        have hmap :
            ((List.finRange n).map (fun x ↦ (f x : Matrix (Fin n) (Fin n) ℝ))) =
            ((List.finRange n).map (fun i ↦
              if ε i = -1 then Function.update (1 : Fin n → ℝ) i (-1) else 1)).map
              Matrix.diagonal := by
          rw [List.map_map]
          congr 1; funext i
          dsimp only [Function.comp_def, f]
          split_ifs
          · exact TauCeti.coe_orthogonalDiagonalReflection ℝ i
          · rfl
        rw [hmap, list_prod_diagonal_apply]
        simp only [d, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, List.map_map, Function.comp_def]
          have hlist : ∀ l : List (Fin n), l.Nodup →
              (l.map (fun x ↦
                (if ε x = -1 then Function.update (1 : Fin n → ℝ) x (-1) else 1) a)).prod =
              if a ∈ l ∧ ε a = -1 then -1 else 1 := by
            intro l hl
            induction l with
            | nil => simp
            | cons x xs ih =>
              rw [List.nodup_cons] at hl
              rw [List.map_cons, List.prod_cons, ih hl.2]
              by_cases hax : a = x
              · subst hax
                simp only [List.mem_cons, true_or, true_and, hl.1, false_and, ↓reduceIte, mul_one]
                split_ifs <;> simp
              · have hne_at :
                    (if ε x = -1 then Function.update (1 : Fin n → ℝ) x (-1) else 1) a = 1 := by
                  split_ifs <;> simp [hax]
                rw [hne_at, one_mul]
                simp [hax]
          rw [hlist (List.finRange n) (List.nodup_finRange n)]
          rcases Int.units_eq_one_or (ε a) with h | h <;> simp [h]
        · simp [hab]
      rw [hd_prod]
      refine list_prod_mem_hyperoctahedralGroup L ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      dsimp only [f]
      split_ifs
      · exact Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
      · exact Subgroup.one_mem _
    · have hp_mem : ∀ τ : Equiv.Perm (Fin n),
          (⟨τ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ τ⟩ :
            Matrix.orthogonalGroup (Fin n) ℝ) ∈ hyperoctahedralGroup n := by
        intro τ
        refine Equiv.Perm.swap_induction_on τ ?_ fun σ' x y _ hσ' ↦ ?_
        · have h1 : (⟨(1 : Equiv.Perm (Fin n)).permMatrix ℝ,
              Matrix.permMatrix_mem_orthogonalGroup ℝ 1⟩ :
              Matrix.orthogonalGroup (Fin n) ℝ) = 1 := by
            refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
            change ((1 : Equiv.Perm (Fin n)).permMatrix ℝ) a b = (1 : Matrix (Fin n) (Fin n) ℝ) a b
            rw [permMatrix_entry]
            rfl
          rw [h1]
          exact Subgroup.one_mem _
        · have hmul : (⟨(Equiv.swap x y * σ').permMatrix ℝ,
              Matrix.permMatrix_mem_orthogonalGroup ℝ _⟩ : Matrix.orthogonalGroup (Fin n) ℝ) =
              ⟨σ'.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ'⟩ *
                coordTransp x y := by
            refine Subtype.ext (Matrix.ext fun a b ↦ ?_)
            change ((Equiv.swap x y * σ').permMatrix ℝ) a b =
              (σ'.permMatrix ℝ * (coordTransp x y : Matrix (Fin n) (Fin n) ℝ)) a b
            rw [permMatrix_entry, Matrix.mul_apply]
            simp_rw [coordTransp, permMatrix_entry]
            rw [Finset.sum_eq_single (σ' a)]
            · simp only [↓reduceIte, one_mul, Equiv.Perm.mul_apply]
              rfl
            · intro z _ hz
              simp [Ne.symm hz]
            · intro h
              exact False.elim (h (Finset.mem_univ _))
          rw [hmul]
          exact Subgroup.mul_mem _ hσ'
            (Subgroup.subset_closure (Or.inr ⟨x, y, rfl⟩))
      exact hp_mem σ

/-- The cardinality of `hyperoctahedralGroup n` is $2^n \cdot n!$. -/
theorem card_hyperoctahedralGroup (n : ℕ) :
    Nat.card (hyperoctahedralGroup n) = 2 ^ n * n.factorial := by
  let φ : (Fin n → ℤˣ) × Equiv.Perm (Fin n) → hyperoctahedralGroup n := fun ⟨ε, σ⟩ ↦
    ⟨⟨Matrix.diagonal (fun i ↦ ((ε i : ℤ) : ℝ)) * σ.permMatrix ℝ,
      isSignedPermMatrix_mem_orthogonalGroup ⟨ε, σ, rfl⟩⟩,
      (mem_hyperoctahedralGroup_iff_isSignedPermMatrix _).mpr ⟨ε, σ, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨ε₁, σ₁⟩ ⟨ε₂, σ₂⟩ h
      have hmat : Matrix.diagonal (fun i ↦ ((ε₁ i : ℤ) : ℝ)) * σ₁.permMatrix ℝ =
          Matrix.diagonal (fun i ↦ ((ε₂ i : ℤ) : ℝ)) * σ₂.permMatrix ℝ :=
        congrArg (fun g : hyperoctahedralGroup n ↦ (g.1 : Matrix (Fin n) (Fin n) ℝ)) h
      have hentry : ∀ a b : Fin n,
          (if σ₁ a = b then ((ε₁ a : ℤ) : ℝ) else 0) =
          (if σ₂ a = b then ((ε₂ a : ℤ) : ℝ) else 0) := by
        intro a b
        have := congrFun (congrFun hmat a) b
        rwa [signedPermMatrix_entry, signedPermMatrix_entry] at this
      have hσ : σ₁ = σ₂ := by
        ext a
        have h1 := hentry a (σ₁ a)
        simp only [↓reduceIte] at h1
        have hε1 : ((ε₁ a : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero _)
        by_contra hne
        have hne' : ¬ (σ₂ a = σ₁ a) := fun h2 ↦ hne (congrArg Fin.val h2.symm)
        simp only [hne', ↓reduceIte] at h1
        exact hε1 h1
      subst hσ
      have hε : ε₁ = ε₂ := by
        ext a
        have h1 := hentry a (σ₁ a)
        simp only [↓reduceIte] at h1
        exact Int.cast_inj.mp h1
      subst hε
      rfl
    · rintro ⟨g, hg⟩
      rcases (mem_hyperoctahedralGroup_iff_isSignedPermMatrix g).mp hg with ⟨ε, σ, hM⟩
      refine ⟨⟨ε, σ⟩, ?_⟩
      change (⟨⟨Matrix.diagonal (fun i ↦ ((ε i : ℤ) : ℝ)) * σ.permMatrix ℝ, _⟩, _⟩ :
        hyperoctahedralGroup n) = ⟨g, hg⟩
      exact Subtype.ext (Subtype.ext hM.symm)
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
    Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Fintype.card_perm, Fintype.card_fin]
  have hcard_units : Nat.card ℤˣ = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hcard_units]

/-- The reference vector $x_k = e_1 + \cdots + e_k \in \mathbb{R}^n$ (`0 ≤ k ≤ n`). -/
noncomputable def baseVec (n k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i : Fin n ↦ if i.1 < k then 1 else 0)

/-- Coordinate evaluation of `baseVec n k`. -/
@[simp]
theorem baseVec_apply (n k : ℕ) (i : Fin n) :
    baseVec n k i = if i.1 < k then 1 else 0 := rfl

/-- The **generalized regular hyperoctahedron** $\mathcal{I}_k^n = x_k^H \subset \mathbb{R}^n$:
all vectors in $\{-1, 0, 1\}^n$ with exactly $k$ nonzero coordinates. -/
noncomputable def genHyperoctahedron (n k : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  ((Fintype.piFinset fun _ : Fin n ↦ ({-1, 0, 1} : Finset ℤ)).filter fun v ↦
    (Finset.univ.filter fun i ↦ v i ≠ 0).card = k).image
    (fun v ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (v i : ℝ)))

/-- Membership in `genHyperoctahedron n k`. -/
theorem mem_genHyperoctahedron_iff {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ genHyperoctahedron n k ↔
      (∀ i : Fin n, x i = -1 ∨ x i = 0 ∨ x i = 1) ∧
      (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).card = k := by
  classical
  simp only [genHyperoctahedron, Finset.mem_image, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨v, ⟨hv1, hvcard⟩, rfl⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := hv1 i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h | h <;> simp [h]
    · convert hvcard using 2
      ext i
      simp
  · rintro ⟨hx1, hxcard⟩
    let v : Fin n → ℤ := fun i ↦ if x i = 1 then 1 else if x i = -1 then -1 else 0
    refine ⟨v, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · dsimp [v]; split_ifs <;> simp
    · convert hxcard using 2
      ext i
      rcases hx1 i with h | h | h
      · simp [v, h]; norm_num
      · simp [v, h]
      · simp [v, h]
    · ext i
      rcases hx1 i with h | h | h
      · simp [v, h]; norm_num
      · simp [v, h]
      · simp [v, h]

/-- `genHyperoctahedron n k` equals the orbit of `baseVec n k` under `hyperoctahedralGroup n`. -/
theorem genHyperoctahedron_eq_orbit {n k : ℕ} (hk : k ≤ n) :
    genHyperoctahedron n k =
      ((Finset.univ : Finset ((Fin n → ℤˣ) × Equiv.Perm (Fin n))).image
        (fun p ↦
          actOrtho
            ⟨Matrix.diagonal (fun i ↦ ((p.1 i : ℤ) : ℝ)) * p.2.permMatrix ℝ,
              isSignedPermMatrix_mem_orthogonalGroup ⟨p.1, p.2, rfl⟩⟩
            (baseVec n k))) := by
  classical
  ext x
  rw [mem_genHyperoctahedron_iff, Finset.mem_image]
  constructor
  · rintro ⟨hx1, hxcard⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i ≠ 0)
    have hScard : S.card = k := hxcard
    let eS : Fin k ≃ S := (S.equivFin.trans (finCongr hScard)).symm
    have hSc_card : (Finset.univ \ S).card = n - k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin, hScard]
    let eSc : Fin (n - k) ≃ { i : Fin n // i ∉ S } :=
      (((Finset.univ \ S).equivFin.trans (finCongr hSc_card)).symm).trans
        (Equiv.subtypeEquivRight fun i ↦ by simp)
    let φ : Fin n ≃ Fin n :=
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))).symm.trans
        ((Equiv.sumCongr eS eSc).trans (Equiv.Set.sumCompl (S : Set (Fin n))))
    let ε : Fin n → ℤˣ := fun i ↦ if x i = -1 then -1 else 1
    refine ⟨⟨ε, φ.symm⟩, Finset.mem_univ _, ?_⟩
    ext i
    rw [actOrtho_signedPermMatrix, baseVec_apply]
    have hφ_lt : (φ.symm i).1 < k ↔ i ∈ S := by
      by_cases hiS : i ∈ S
      · have hsum : (Equiv.Set.sumCompl (S : Set (Fin n))).symm i = Sum.inl ⟨i, hiS⟩ :=
          Equiv.Set.sumCompl_symm_apply_of_mem hiS
        simp [φ, hiS, hsum, finSumFinEquiv_apply_left]
      · have hsum : (Equiv.Set.sumCompl (S : Set (Fin n))).symm i = Sum.inr ⟨i, hiS⟩ :=
          Equiv.Set.sumCompl_symm_apply_of_notMem hiS
        simp [φ, hiS, hsum, finSumFinEquiv_apply_right]
    by_cases hi : i ∈ S
    · have hlt : (φ.symm i).1 < k := hφ_lt.mpr hi
      have hne : x i ≠ 0 := (Finset.mem_filter.mp hi).2
      rcases hx1 i with h | h | h
      · simp [hlt, ε, h]
      · exact False.elim (hne h)
      · simp [hlt, ε, h]; norm_num
    · have hlt : ¬ (φ.symm i).1 < k := fun h ↦ hi (hφ_lt.mp h)
      have heq0 : x i = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      simp [hlt, heq0]
  · rintro ⟨⟨ε, σ⟩, _, rfl⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [actOrtho_signedPermMatrix, baseVec_apply]
      rcases Int.units_eq_one_or (ε i) with h | h <;> split_ifs <;> simp [h]
    · have hsupp : (Finset.univ.filter fun i : Fin n ↦
          actOrtho
            ⟨Matrix.diagonal (fun i ↦ ((ε i : ℤ) : ℝ)) * σ.permMatrix ℝ,
              isSignedPermMatrix_mem_orthogonalGroup ⟨ε, σ, rfl⟩⟩
            (baseVec n k) i ≠ 0) =
          Finset.univ.filter fun i : Fin n ↦ (σ i).1 < k := by
        ext i
        rw [Finset.mem_filter, Finset.mem_filter, actOrtho_signedPermMatrix, baseVec_apply]
        have hε : ((ε i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero _)
        simp [hε]
      rw [hsupp]
      have hbij : (Finset.univ.filter fun i : Fin n ↦ (σ i).1 < k).card =
          (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card :=
        Finset.card_bij (fun i _ ↦ σ i)
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun j hj ↦ ⟨σ.symm j,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
            by simp⟩)
      rw [hbij]
      have hfin : (Finset.univ.filter fun j : Fin n ↦ j.1 < k).card =
          (Finset.range k).card :=
        Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun a _ b _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hk⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
      rw [hfin, Finset.card_range]

/-- Cardinality of the generalized regular hyperoctahedron:
$|\mathcal{I}_k^n| = 2^k \binom{n}{k}$. -/
theorem card_genHyperoctahedron (n k : ℕ) :
    (genHyperoctahedron n k).card = 2 ^ k * Nat.choose n k := by
  classical
  let inj : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) :=
    fun v ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (v i : ℝ))
  have hinj : Function.Injective inj := by
    intro v₁ v₂ h
    ext i
    have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h
    simpa [inj] using hi
  rw [genHyperoctahedron, Finset.card_image_of_injective _ hinj]
  let S_supp := (Finset.univ : Finset (Fin n)).powersetCard k
  have hfiber :
      ((Fintype.piFinset fun _ : Fin n ↦ ({-1, 0, 1} : Finset ℤ)).filter fun v ↦
        (Finset.univ.filter fun i ↦ v i ≠ 0).card = k).card =
      ∑ s ∈ S_supp, 2 ^ k := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun v : Fin n → ℤ ↦ Finset.univ.filter fun i ↦ v i ≠ 0) (t := S_supp)
      (fun v hv ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hv).2⟩)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hscard : s.card = k := (Finset.mem_powersetCard.mp hs).2
    let φ : (s → Bool) → (Fin n → ℤ) := fun b i ↦
      if hi : i ∈ s then if b ⟨i, hi⟩ then 1 else -1 else 0
    have hbij : (((Fintype.piFinset fun _ : Fin n ↦ ({-1, 0, 1} : Finset ℤ)).filter fun v ↦
        (Finset.univ.filter fun i ↦ v i ≠ 0).card = k).filter
        (fun v ↦ (Finset.univ.filter fun i ↦ v i ≠ 0) = s)).card =
        (Finset.univ : Finset (s → Bool)).card := by
      refine (Finset.card_bij (fun b _ ↦ φ b) ?_ ?_ ?_).symm
      · intro b _
        simp only [Finset.mem_filter, Fintype.mem_piFinset]
        have hsupp : (Finset.univ.filter fun i : Fin n ↦ φ b i ≠ 0) = s := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
          by_cases hi : i ∈ s
          · simp only [hi, ↓reduceDIte, Int.reduceNeg, ne_eq]
            split_ifs <;> decide
          · simp [hi]
        refine ⟨⟨fun i ↦ ?_, by rw [hsupp, hscard]⟩, hsupp⟩
        dsimp [φ]; split_ifs <;> simp
      · intro b₁ _ b₂ _ h
        ext ⟨i, hi⟩
        have h1 := congrFun h i
        simp only [φ, dite_eq_left hi] at h1
        cases hb1 : b₁ ⟨i, hi⟩ <;> cases hb2 : b₂ ⟨i, hi⟩ <;> simp_all
      · intro v hv
        simp only [Finset.mem_filter, Fintype.mem_piFinset] at hv
        refine ⟨fun ⟨i, _⟩ ↦ decide (v i = 1), Finset.mem_univ _, ?_⟩
        ext i
        simp only [φ]
        by_cases hi : i ∈ s
        · rw [dite_eq_left hi]
          have hne : v i ≠ 0 := by
            have := hv.2
            rw [← this] at hi
            exact (Finset.mem_filter.mp hi).2
          have hmem := hv.1.1 i
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h
          · simp [h]
          · exact False.elim (hne h)
          · simp [h]
        · rw [dite_eq_right hi]
          by_contra hne
          apply hi
          rw [← hv.2]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Ne.symm hne⟩
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hscard, Fintype.card_bool]
  rw [hfiber]
  simp [S_supp, Finset.card_powersetCard, mul_comm]

/-- Together with the origin, the $n$ generalized regular hyperoctahedra $\mathcal{I}_1^n, \dots,
\mathcal{I}_n^n$ partition $\mathcal{I}^n = \{-1, 0, 1\}^n$. -/
theorem insert_zero_biUnion_genHyperoctahedron (n : ℕ) :
    insert (0 : EuclideanSpace ℝ (Fin n))
        ((Finset.Icc 1 n).biUnion fun k ↦ genHyperoctahedron n k) =
      (Fintype.piFinset fun _ : Fin n ↦ ({-1, 0, 1} : Finset ℤ)).image
        (fun v ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (v i : ℝ))) ∧
    (0 : EuclideanSpace ℝ (Fin n)) ∉ (Finset.Icc 1 n).biUnion (fun k ↦ genHyperoctahedron n k) ∧
    (Finset.Icc 1 n : Set ℕ).PairwiseDisjoint (fun k ↦ genHyperoctahedron n k) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc, mem_genHyperoctahedron_iff,
      Finset.mem_image, Fintype.mem_piFinset]
    constructor
    · rintro (rfl | ⟨k, _, hx1, _⟩)
      · refine ⟨0, fun _ ↦ by simp, ?_⟩
        ext i; simp
      · refine ⟨fun i ↦ if x i = 1 then 1 else if x i = -1 then -1 else 0,
          fun i ↦ by dsimp only; split_ifs <;> simp, ?_⟩
        ext i
        rcases hx1 i with h | h | h
        · simp [h]; norm_num
        · simp [h]
        · simp [h]
    · rintro ⟨v, hv, rfl⟩
      let S := Finset.univ.filter fun i : Fin n ↦
        ((EuclideanSpace.equiv (Fin n) ℝ).symm (fun j ↦ (v j : ℝ))) i ≠ 0
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · left
        have hemp : S = ∅ := Finset.card_eq_zero.mp h0
        ext i
        by_contra hne
        have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hemp] at hi
        exact Finset.notMem_empty i hi
      · right
        have hle : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
        refine ⟨S.card, ⟨hpos, hle⟩, fun i ↦ ?_, rfl⟩
        have hvi := hv i
        simp only [Finset.mem_singleton] at hvi
        rcases hvi with h | h | h <;> simp [h]
  · simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_genHyperoctahedron_iff, not_exists, not_and]
    intro k hk1 _ hcard
    simp at hcard
    omega
  · intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((mem_genHyperoctahedron_iff.mp hx1).2.symm.trans
      (mem_genHyperoctahedron_iff.mp hx2).2)

/-- Every point of $\mathcal{I}_k^n$ has squared norm $k$. -/
theorem norm_sq_of_mem_genHyperoctahedron {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ genHyperoctahedron n k) : ‖x‖ ^ 2 = k := by
  classical
  rcases mem_genHyperoctahedron_iff.mp hx with ⟨hx1, hxcard⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ i : Fin n, x i ^ 2 = if x i ≠ 0 then 1 else 0 := by
    intro i
    rcases hx1 i with h | h | h <;> simp [h]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hxcard]

/-- Every point of $\mathcal{I}_k^n$ has Euclidean norm $\sqrt{k}$. -/
theorem norm_of_mem_genHyperoctahedron {n k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ genHyperoctahedron n k) : ‖x‖ = Real.sqrt k := by
  have hsq := norm_sq_of_mem_genHyperoctahedron hx
  rw [← Real.sqrt_sq (norm_nonneg x), hsq]

/-- Union of scaled generalized regular hyperoctahedra:
$\mathcal{X}(J) = \bigcup_{k \in J} \frac{r_k}{\sqrt{k}} \mathcal{I}_k^n$. -/
noncomputable def hyperoctUnion (n : ℕ) (J : Finset ℕ) (r : ℕ → ℝ) :
    Finset (EuclideanSpace ℝ (Fin n)) :=
  J.biUnion fun k ↦ (genHyperoctahedron n k).image (fun x ↦ (r k / Real.sqrt k) • x)

/-- Definitional unfolding of `hyperoctUnion`. -/
theorem hyperoctUnion_def (n : ℕ) (J : Finset ℕ) (r : ℕ → ℝ) :
    hyperoctUnion n J r =
      J.biUnion fun k ↦ (genHyperoctahedron n k).image (fun x ↦ (r k / Real.sqrt k) • x) := rfl

/-- Membership characterization for `hyperoctUnion`. -/
@[simp]
theorem mem_hyperoctUnion_iff {n : ℕ} {J : Finset ℕ} {r : ℕ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ hyperoctUnion n J r ↔
      ∃ k ∈ J, ∃ y ∈ genHyperoctahedron n k, (r k / Real.sqrt k) • y = x := by
  simp [hyperoctUnion_def]

/-- Orbit-wise weight function $w(x) = w_k$ for $x \in \frac{r_k}{\sqrt{k}} \mathcal{I}_k^n$. -/
noncomputable def orbitWeight (n : ℕ) (J : Finset ℕ) (r w : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : ∃ k ∈ J, x ∈ (genHyperoctahedron n k).image (fun y ↦ (r k / Real.sqrt k) • y) then
    w (Classical.choose h)
  else 0

/-- Scaled orbits $\frac{r_k}{\sqrt{k}} \mathcal{I}_k^n$ for distinct $k \in \{1, \dots, n\}$ with
$r_k > 0$ are pairwise disjoint (because every vector in $\frac{r_k}{\sqrt{k}} \mathcal{I}_k^n$
has exact support size $k$). -/
theorem disjoint_scaled_genHyperoctahedron {n k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hne : k₁ ≠ k₂) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Disjoint
      ((genHyperoctahedron n k₁).image (fun x ↦ (r₁ / Real.sqrt k₁) • x))
      ((genHyperoctahedron n k₂).image (fun x ↦ (r₂ / Real.sqrt k₂) • x)) := by
  classical
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rcases Finset.mem_image.mp hz₁ with ⟨x₁, hx₁, rfl⟩
  rcases Finset.mem_image.mp hz₂ with ⟨x₂, hx₂, heq⟩
  have hsc₁ : r₁ / Real.sqrt k₁ ≠ 0 :=
    div_ne_zero hr₁.ne' (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega)))
  have hsc₂ : r₂ / Real.sqrt k₂ ≠ 0 :=
    div_ne_zero hr₂.ne' (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega)))
  have hsupp₁ :
      (Finset.univ.filter fun i : Fin n ↦ ((r₁ / Real.sqrt k₁) • x₁) i ≠ 0).card = k₁ := by
    have hset : (Finset.univ.filter fun i : Fin n ↦ ((r₁ / Real.sqrt k₁) • x₁) i ≠ 0) =
        Finset.univ.filter fun i : Fin n ↦ x₁ i ≠ 0 := by
      ext i; simp [hsc₁]
    rw [hset]
    exact (mem_genHyperoctahedron_iff.mp hx₁).2
  have hsupp₂ :
      (Finset.univ.filter fun i : Fin n ↦ ((r₂ / Real.sqrt k₂) • x₂) i ≠ 0).card = k₂ := by
    have hset : (Finset.univ.filter fun i : Fin n ↦ ((r₂ / Real.sqrt k₂) • x₂) i ≠ 0) =
        Finset.univ.filter fun i : Fin n ↦ x₂ i ≠ 0 := by
      ext i; simp [hsc₂]
    rw [hset]
    exact (mem_genHyperoctahedron_iff.mp hx₂).2
  rw [heq, hsupp₁] at hsupp₂
  exact hne hsupp₂

/-- Cardinality of `hyperoctUnion n J r` when $J \subseteq \{1, \dots, n\}$ and $r_k > 0$:
$|\mathcal{X}(J)| = \sum_{k \in J} 2^k \binom{n}{k}$. -/
theorem card_hyperoctUnion {n : ℕ} {J : Finset ℕ} (hJ : ∀ k ∈ J, 1 ≤ k)
    {r : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k) :
    (hyperoctUnion n J r).card = ∑ k ∈ J, 2 ^ k * Nat.choose n k := by
  rw [hyperoctUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsc : r k / Real.sqrt k ≠ 0 :=
      div_ne_zero (hr k hk).ne'
        (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by have := hJ k hk; omega)))
    rw [Finset.card_image_of_injective _ (smul_right_injective _ hsc), card_genHyperoctahedron]
  · intro k₁ hk₁ k₂ hk₂ hne
    exact disjoint_scaled_genHyperoctahedron (hJ k₁ hk₁) (hJ k₂ hk₂) hne (hr k₁ hk₁) (hr k₂ hk₂)

/-- `orbitWeight` evaluates to `w k` on every point of $\frac{r_k}{\sqrt{k}} \mathcal{I}_k^n$. -/
theorem orbitWeight_apply_of_mem {n : ℕ} {J : Finset ℕ} (hJ : ∀ k ∈ J, 1 ≤ k)
    {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k) {k : ℕ} (hk : k ∈ J)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ genHyperoctahedron n k) :
    orbitWeight n J r w ((r k / Real.sqrt k) • y) = w k := by
  have hex : ∃ k' ∈ J,
      (r k / Real.sqrt k) • y ∈
        (genHyperoctahedron n k').image (fun z ↦ (r k' / Real.sqrt k') • z) :=
    ⟨k, hk, Finset.mem_image_of_mem _ hy⟩
  rw [orbitWeight, dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have hk_eq : Classical.choose hex = k := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (disjoint_scaled_genHyperoctahedron (hJ _ hspec.1) (hJ k hk) hne (hr _ hspec.1) (hr k hk))
      hspec.2 (Finset.mem_image_of_mem _ hy)
  rw [hk_eq]

/-- Every point of $\frac{r_k}{\sqrt{k}} \mathcal{I}_k^n$ has norm $r_k$ when $1 \le k$ and
$r_k > 0$. -/
theorem norm_scaled_of_mem_genHyperoctahedron {n k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ genHyperoctahedron n k) :
    ‖(r / Real.sqrt k) • y‖ = r := by
  have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hsqrt_pos.le),
    norm_of_mem_genHyperoctahedron hy, div_mul_cancel₀ _ hsqrt_pos.ne']

/-! ### 3. Full Symmetry and Property $G$ -/

/-- A point set $\mathcal{X} \subset \mathbb{R}^n$ is **fully symmetric** if
$\mathcal{X}^g = \mathcal{X}$ for every $g \in H$. -/
def IsFullySymmetricSet {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ g ∈ hyperoctahedralGroup n, ∀ x ∈ X, actOrtho g x ∈ X

/-- A weighted set $(\mathcal{X}, w)$ is **fully symmetric** if $\mathcal{X}$ is
fully symmetric and $w(x^g) = w(x)$ for all $x \in \mathcal{X}$ and $g \in H$. -/
def IsFullySymmetricDesign {n : ℕ} (X : Finset (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsFullySymmetricSet X ∧ ∀ g ∈ hyperoctahedralGroup n, ∀ x ∈ X, w (actOrtho g x) = w x

/-- Every generalized hyperoctahedron is invariant under `hyperoctahedralGroup n`. -/
theorem actOrtho_mem_genHyperoctahedron {n k : ℕ} {g : Matrix.orthogonalGroup (Fin n) ℝ}
    (hg : g ∈ hyperoctahedralGroup n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ genHyperoctahedron n k) :
    actOrtho g y ∈ genHyperoctahedron n k := by
  classical
  rcases (mem_hyperoctahedralGroup_iff_isSignedPermMatrix g).mp hg with ⟨ε, σ, hM⟩
  rcases mem_genHyperoctahedron_iff.mp hy with ⟨hy1, hycard⟩
  have hcoord : ∀ i : Fin n, actOrtho g y i = ((ε i : ℤ) : ℝ) * y (σ i) := by
    intro i
    simp [actOrtho_apply, hM]
  rw [mem_genHyperoctahedron_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [hcoord i]
    rcases Int.units_eq_one_or (ε i) with hε | hε <;> rcases hy1 (σ i) with hyi | hyi | hyi <;>
      simp [hε, hyi]
  · have hsupp : (Finset.univ.filter fun i : Fin n ↦ actOrtho g y i ≠ 0) =
        Finset.univ.filter fun i : Fin n ↦ y (σ i) ≠ 0 := by
      ext i
      rw [Finset.mem_filter, Finset.mem_filter, hcoord i]
      have hε : ((ε i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero _)
      simp [hε]
    rw [hsupp]
    have hbij : (Finset.univ.filter fun i : Fin n ↦ y (σ i) ≠ 0).card =
        (Finset.univ.filter fun j : Fin n ↦ y j ≠ 0).card :=
      Finset.card_bij (fun i _ ↦ σ i)
        (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ.symm j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩,
          by simp⟩)
    rw [hbij, hycard]

/-- `(hyperoctUnion n J r, orbitWeight n J r w)` is always fully symmetric. -/
theorem isFullySymmetricDesign_hyperoctUnion {n : ℕ} {J : Finset ℕ} (hJ : ∀ k ∈ J, 1 ≤ k)
    {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k) :
    IsFullySymmetricDesign (hyperoctUnion n J r) (orbitWeight n J r w) := by
  refine ⟨fun g hg x hx ↦ ?_, fun g hg x hx ↦ ?_⟩
  · rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hx_k⟩
    rcases Finset.mem_image.mp hx_k with ⟨y, hy, rfl⟩
    rw [actOrtho_smul]
    exact Finset.mem_biUnion.mpr
      ⟨k, hk, Finset.mem_image_of_mem _ (actOrtho_mem_genHyperoctahedron hg hy)⟩
  · rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hx_k⟩
    rcases Finset.mem_image.mp hx_k with ⟨y, hy, rfl⟩
    rw [actOrtho_smul, orbitWeight_apply_of_mem hJ hr hk (actOrtho_mem_genHyperoctahedron hg hy),
      orbitWeight_apply_of_mem hJ hr hk hy]

/-- Every fully symmetric weighted set is antipodal (since $-1 \in H$). -/
theorem IsFullySymmetricDesign.isAntipodal {n : ℕ} {X : Finset (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsFullySymmetricDesign X w) :
    IsAntipodal X w := by
  intro x hx
  have hneg : actOrtho (-1 : Matrix.orthogonalGroup (Fin n) ℝ) x = -x := by
    ext i
    have hneg1 : ∀ j : Fin n,
        ((-1 : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j =
        -(1 : Matrix (Fin n) (Fin n) ℝ) i j := fun _ ↦ rfl
    simp [actOrtho_apply, hneg1, Matrix.one_apply]
  have hmem := h.1 (-1) (neg_one_mem_hyperoctahedralGroup n) x hx
  have hw := h.2 (-1) (neg_one_mem_hyperoctahedralGroup n) x hx
  rw [hneg] at hmem hw
  exact ⟨hmem, hw⟩

/-- The polynomial $G(k_1, k_2) = (n + 2 - 3k_1)(n + 2 - 3k_2) + 6(k_1 - 1)(k_2 - 1) + 2(n - 1)$
defined in Section 1. -/
def polyG (n k₁ k₂ : ℕ) : ℤ :=
  ((n : ℤ) + 2 - 3 * k₁) * ((n : ℤ) + 2 - 3 * k₂) +
    6 * ((k₁ : ℤ) - 1) * ((k₂ : ℤ) - 1) + 2 * ((n : ℤ) - 1)

/-- Definitional unfolding of `polyG`. -/
theorem polyG_def (n k₁ k₂ : ℕ) :
    polyG n k₁ k₂ =
      ((n : ℤ) + 2 - 3 * k₁) * ((n : ℤ) + 2 - 3 * k₂) +
        6 * ((k₁ : ℤ) - 1) * ((k₂ : ℤ) - 1) + 2 * ((n : ℤ) - 1) := rfl

/-- Symmetry of `polyG` in its two orbit arguments. -/
theorem polyG_comm (n k₁ k₂ : ℕ) : polyG n k₁ k₂ = polyG n k₂ k₁ := by
  simp only [polyG_def]; ring

/-- Dimension $n$ has **property $G$** ($n \in G$) if there exist integers $1 \le k_1, k_2 \le n$
with $G(k_1, k_2) = 0$. -/
def HasPropertyG (n : ℕ) : Prop :=
  ∃ k₁ k₂ : ℕ, 1 ≤ k₁ ∧ k₁ ≤ n ∧ 1 ≤ k₂ ∧ k₂ ≤ n ∧ polyG n k₁ k₂ = 0

/-- No integer $n \equiv 0 \pmod 3$ has property $G$. -/
theorem not_hasPropertyG_of_mod_three_eq_zero {n : ℕ} (hn : n % 3 = 0) : ¬ HasPropertyG n := by
  rintro ⟨k₁, k₂, _, _, _, _, hG⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
  rw [polyG_def] at hG
  push_cast at hG
  have hmod :
      (3 * (m : ℤ) + 2 - 3 * k₁) * (3 * (m : ℤ) + 2 - 3 * k₂) +
        6 * ((k₁ : ℤ) - 1) * ((k₂ : ℤ) - 1) + 2 * (3 * (m : ℤ) - 1) =
      3 * ((3 * (m : ℤ) + 2 - 3 * k₁) * ((m : ℤ) - k₂) +
        2 * ((m : ℤ) - k₁) + 2 * ((k₁ : ℤ) - 1) * ((k₂ : ℤ) - 1) + 2 * (m : ℤ)) + 2 := by
    ring
  rw [hmod] at hG
  omega

/-- Every integer $n \equiv 2 \pmod 3$ with $n \ge 2$ has property $G$ (via $k_1 = 1$,
$k_2 = (n + 4) / 3$). -/
theorem hasPropertyG_of_mod_three_eq_two {n : ℕ} (hn2 : 2 ≤ n) (hn : n % 3 = 2) :
    HasPropertyG n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m + 2 := ⟨n / 3, by omega⟩
  have hdiv : (3 * m + 2 + 4) / 3 = m + 2 := by omega
  refine ⟨1, (3 * m + 2 + 4) / 3, le_rfl, by omega, by omega, by omega, ?_⟩
  rw [hdiv, polyG_def]
  push_cast
  ring

/-- Every integer of the form $n = 90 c^2 + 45 c + 1$ ($c \ge 1$) has property $G$
(via $k_1 = 3 c + 1$, $k_2 = 30 c^2 + 17 c + 2$). -/
theorem hasPropertyG_quadratic_family {c : ℕ} (hc : 1 ≤ c) :
    HasPropertyG (90 * c ^ 2 + 45 * c + 1) := by
  refine ⟨3 * c + 1, 30 * c ^ 2 + 17 * c + 2, by omega, by nlinarith, by omega, by nlinarith, ?_⟩
  rw [polyG_def]
  push_cast
  ring

/-! ### 4. Monotone Variable Embeddings and Explicit Harmonic Basis Generators -/

/-- The set $S_{n, j}$ of strictly increasing functions `Fin j → Fin n`. -/
abbrev StrictMonoEmb (n j : ℕ) : Type :=
  { g : Fin j → Fin n // StrictMono g }

/-- Embed a $j$-variable polynomial $f \in \mathbb{R}[x_1, \dots, x_j]$ into
$\mathbb{R}[x_1, \dots, x_n]$ via $f^g(x_1, \dots, x_n) = f(x_{g(1)}, \dots, x_{g(j)})$ for
$g \in S_{n, j}$. -/
noncomputable def embedMonotone {n j : ℕ} (f : MvPolynomial (Fin j) ℝ) (g : StrictMonoEmb n j) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.rename g.1 f

/-- Pointwise evaluation of `embedMonotone f g` at `x` evaluates `f` along the coordinates
selected by `g`. -/
@[simp]
theorem evalVec_embedMonotone {n j : ℕ} (f : MvPolynomial (Fin j) ℝ) (g : StrictMonoEmb n j)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalVec (embedMonotone f g) x = MvPolynomial.eval (fun a ↦ x (g.1 a)) f := by
  rw [evalVec, embedMonotone, MvPolynomial.eval_rename]
  rfl

/-- The degree-$4$ two-variable harmonic polynomial
$f_{4,2}(x_1, x_2) = x_1^4 - 6x_1^2 x_2^2 + x_2^4$. -/
noncomputable def polyF42 : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 4 - 6 * X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4

/-- The degree-$6$ two-variable harmonic polynomial
$f_{6,2}(x_1, x_2) = x_1^6 - 15x_1^4 x_2^2 + 15x_1^2 x_2^4 - x_2^6$. -/
noncomputable def polyF62 : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 6 - 15 * X 0 ^ 4 * X 1 ^ 2 + 15 * X 0 ^ 2 * X 1 ^ 4 - X 1 ^ 6

/-- The degree-$6$ three-variable harmonic polynomial $f_{6,3}(x_1, x_2, x_3)$. -/
noncomputable def polyF63 : MvPolynomial (Fin 3) ℝ :=
  2 * (X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6) -
    15 * (X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 2 ^ 2 +
          X 0 ^ 2 * X 2 ^ 4 + X 1 ^ 4 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 4) +
    180 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2

/-- The degree-$8$ two-variable harmonic polynomial
$f_{8,2}(x_1, x_2) = x_1^8 - 28x_1^6 x_2^2 + 70x_1^4 x_2^4 - 28x_1^2 x_2^6 + x_2^8$. -/
noncomputable def polyF82 : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 8 - 28 * X 0 ^ 6 * X 1 ^ 2 + 70 * X 0 ^ 4 * X 1 ^ 4 - 28 * X 0 ^ 2 * X 1 ^ 6 + X 1 ^ 8

/-- First degree-$8$ three-variable harmonic polynomial $f_{8,3,1}(x_1, x_2, x_3)$. -/
noncomputable def polyF831 : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 8 - X 1 ^ 8 +
    14 * (X 0 ^ 2 * X 1 ^ 6 + X 1 ^ 6 * X 2 ^ 2) -
    14 * (X 0 ^ 6 * X 1 ^ 2 + X 0 ^ 6 * X 2 ^ 2) +
    210 * X 0 ^ 4 * X 1 ^ 2 * X 2 ^ 2 -
    210 * X 0 ^ 2 * X 1 ^ 4 * X 2 ^ 2

/-- Second degree-$8$ three-variable harmonic polynomial $f_{8,3,2}(x_1, x_2, x_3)$. -/
noncomputable def polyF832 : MvPolynomial (Fin 3) ℝ :=
  X 0 ^ 8 - X 2 ^ 8 +
    14 * (X 0 ^ 2 * X 2 ^ 6 + X 1 ^ 2 * X 2 ^ 6) -
    14 * (X 0 ^ 6 * X 2 ^ 2 + X 0 ^ 6 * X 1 ^ 2) +
    210 * X 0 ^ 4 * X 1 ^ 2 * X 2 ^ 2 -
    210 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 4

/-- The degree-$8$ four-variable harmonic polynomial $f_{8,4}(x_1, x_2, x_3, x_4)$. -/
noncomputable def polyF84 : MvPolynomial (Fin 4) ℝ :=
  3 * (X 0 ^ 8 + X 1 ^ 8 + X 2 ^ 8 + X 3 ^ 8) -
    28 * (X 0 ^ 6 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 6 + X 0 ^ 6 * X 2 ^ 2 + X 0 ^ 2 * X 2 ^ 6 +
          X 0 ^ 6 * X 3 ^ 2 + X 0 ^ 2 * X 3 ^ 6 + X 1 ^ 6 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 6 +
          X 1 ^ 6 * X 3 ^ 2 + X 1 ^ 2 * X 3 ^ 6 + X 2 ^ 6 * X 3 ^ 2 + X 2 ^ 2 * X 3 ^ 6) +
    210 * (X 0 ^ 4 * X 1 ^ 2 * X 2 ^ 2 + X 0 ^ 2 * X 1 ^ 4 * X 2 ^ 2 +
           X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 4 + X 0 ^ 4 * X 1 ^ 2 * X 3 ^ 2 +
           X 0 ^ 2 * X 1 ^ 4 * X 3 ^ 2 + X 0 ^ 2 * X 1 ^ 2 * X 3 ^ 4 +
           X 0 ^ 4 * X 2 ^ 2 * X 3 ^ 2 + X 0 ^ 2 * X 2 ^ 4 * X 3 ^ 2 +
           X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 4 + X 1 ^ 4 * X 2 ^ 2 * X 3 ^ 2 +
           X 1 ^ 2 * X 2 ^ 4 * X 3 ^ 2 + X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 4) -
    3780 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2

end Papers.arxiv_2406_04023
