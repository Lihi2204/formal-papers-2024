module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyan Wang, Huiting Chang, "Some Hardy
   and Rellich type inequalities for affine connections", arXiv:2402.01101 (v1),
   https://arxiv.org/abs/2402.01101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Torsion-Free Affine Connections on Riemannian Triples (`arXiv:2402.01101v1`, Section 2)

Formalizes Section 2 (preliminaries following Li and Xia, 2017) of Wang and Chang,
*Some Hardy and Rellich type inequalities for affine connections* (`arXiv:2402.01101v1`).

For an $n$-dimensional Riemannian manifold $(M, g)$ equipped with a weight $V = e^u$ and real
parameters $\lambda, \mu \in \mathbb{R}$, we define:
* `affineTau E lam mu` ($\tau = (n + 1)\lambda + \mu$),
* `affineOneForm` and `affineConnection` ($D^{\lambda,\mu}$), together with torsion-freeness
  and smoothness,
* `affineGrad` ($\nabla^D \phi = V^{\mu-\lambda}\nabla\phi$),
* `affineLaplacian` ($\Delta^D \phi = V^{\mu-\lambda}(\Delta\phi + (2\mu + n\lambda)
  \langle\nabla u, \nabla\phi\rangle)$),
* `affineDiv` ($\mathrm{div}^D X = \mathrm{div}\,X + \tau\langle\nabla u, X\rangle$),
* `affineRicci` ($\mathrm{Ric}^{D^{\lambda,\mu}}$) and its identification with the Ricci tensor
  of `affineConnection`,
* `exp_mul_affineDiv_eq_divergence` (Lemma 2.1: $V^\tau \mathrm{div}^D W = \mathrm{div}(V^\tau W)$),
* `integral_exp_mul_mul_affineLaplacian_left` and `_symm` (affine integration by parts).

## Source correspondence

- `main.tex`: Section 2 (`\label{01adsec02}`, `\label{lem2-2}` / `\label{z3lem1}`).
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold MeasureTheory
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2402_01101

/-! ### 1. Affine connection parameter `τ`, one-form, and connection `D^{λ,μ}` -/

section ConnectionDefs

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The divergence weight exponent $\tau = (n + 1)\lambda + \mu$ associated with the affine
connection $D^{\lambda,\mu}$ on an $n$-dimensional Riemannian triple $(M^n, g, e^u)$. -/
def affineTau (lam mu : ℝ) : ℝ :=
  ((Module.finrank ℝ E : ℝ) + 1) * lam + mu

/-- Definitional expansion of `affineTau`. -/
theorem affineTau_def (lam mu : ℝ) :
    affineTau E lam mu = ((Module.finrank ℝ E : ℝ) + 1) * lam + mu := by
  rw [affineTau]

/-- Notice $\tau + \mu - \lambda = 2\mu + n\lambda$. -/
theorem affineTau_add_sub (lam mu : ℝ) :
    affineTau E lam mu + mu - lam = 2 * mu + (Module.finrank ℝ E : ℝ) * lam := by
  simp only [affineTau_def]
  ring

end ConnectionDefs

section OneForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The symmetric endomorphism-valued one-form defining the $2$-parameter affine connection
$D^{\lambda,\mu} = \nabla + A$:
`A(y, v) = (λ * du(v)) • y + (λ * du(y)) • v + (μ * ⟪y, v⟫) • ∇u`. -/
def affineOneForm (lam mu : ℝ) (u : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  (ContinuousLinearMap.smulRightL ℝ (TangentSpace I x) (TangentSpace I x)
      (lam • mvfderiv I u x)).flip +
    (ContinuousLinearMap.smulRightL ℝ (TangentSpace I x) (TangentSpace I x)
      (lam • mvfderiv I u x)) +
    (ContinuousLinearMap.compL ℝ (TangentSpace I x) ℝ (TangentSpace I x)
      (ContinuousLinearMap.toSpanSingleton ℝ (TauCeti.Manifold.mgradient I u x)) ∘L
        (mu • innerSL ℝ (E := TangentSpace I x)))

/-- Pointwise evaluation of `affineOneForm`. -/
@[simp]
theorem affineOneForm_apply (lam mu : ℝ) (u : M → ℝ) (x : M) (y v : TangentSpace I x) :
    affineOneForm I lam mu u x y v =
      (lam * mvfderiv I u x v) • y + (lam * mvfderiv I u x y) • v +
        (mu * inner ℝ y v) • TauCeti.Manifold.mgradient I u x := by
  rw [affineOneForm]
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  erw [innerSL_apply_apply]
  rw [real_inner_comm v y]
  abel

/-- `affineOneForm` is symmetric in its two tangent vector arguments. -/
theorem affineOneForm_comm (lam mu : ℝ) (u : M → ℝ) (x : M) (y v : TangentSpace I x) :
    affineOneForm I lam mu u x y v = affineOneForm I lam mu u x v y := by
  simp only [affineOneForm_apply, real_inner_comm v y]
  abel

/-- `affineOneForm` vanishes when `λ = μ = 0`. -/
@[simp]
theorem affineOneForm_zero (u : M → ℝ) (x : M) :
    affineOneForm I 0 0 u x = 0 := by
  ext y v
  simp only [affineOneForm_apply, zero_apply]
  erw [zero_mul, zero_mul]
  simp

end OneForm

section AffineConnectionDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The $2$-parameter **affine connection** $D^{\lambda,\mu}$ on a Riemannian triple
$(M, g, e^u)$ (`01adsec02` in `arXiv:2402.01101v1`):
$D^{\lambda,\mu}_X Y = \nabla_X Y + \lambda\,du(X)Y + \lambda\,du(Y)X + \mu\,g(X, Y)\nabla u$. -/
def affineConnection (lam mu : ℝ) (u : M → ℝ) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  (CovariantDerivative.leviCivitaConnection I M).addOneForm
    (affineOneForm (E := E) I lam mu u)

/-- Definitional expansion of `affineConnection`. -/
theorem affineConnection_def (lam mu : ℝ) (u : M → ℝ) :
    affineConnection I M lam mu u =
      (CovariantDerivative.leviCivitaConnection I M).addOneForm
        (affineOneForm (E := E) I lam mu u) := by
  rw [affineConnection]

/-- Pointwise evaluation of `affineConnection`. -/
@[simp]
theorem affineConnection_apply (lam mu : ℝ) (u : M → ℝ)
    (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    affineConnection I M lam mu u Y x v =
      CovariantDerivative.leviCivitaConnection I M Y x v +
        (lam * mvfderiv I u x v) • Y x + (lam * mvfderiv I u x (Y x)) • v +
          (mu * inner ℝ (Y x) v) • TauCeti.Manifold.mgradient I u x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by simp)
  rw [affineConnection, CovariantDerivative.addOneForm_apply, add_apply,
    affineOneForm_apply]
  abel

/-- When `λ = μ = 0`, `affineConnection` reduces to the Levi-Civita connection. -/
@[simp]
theorem affineConnection_zero (u : M → ℝ) :
    affineConnection I M 0 0 u = CovariantDerivative.leviCivitaConnection I M := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by simp)
  ext Y x v
  simp only [affineConnection_apply]
  erw [zero_mul, zero_mul]
  simp

/-- The affine connection $D^{\lambda,\mu}$ is torsion-free (`IsTorsionFree`). -/
theorem isTorsionFree_affineConnection (lam mu : ℝ) (u : M → ℝ) :
    (affineConnection I M lam mu u).IsTorsionFree := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by simp)
  rw [affineConnection]
  exact CovariantDerivative.isTorsionFree_addOneForm
    ((CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I))
    (fun x v w ↦ affineOneForm_comm I lam mu u x v w)

/-- The bundled torsion tensor of $D^{\lambda,\mu}$ vanishes identically. -/
@[simp]
theorem torsion_affineConnection_eq_zero (lam mu : ℝ) (u : M → ℝ) :
    (affineConnection I M lam mu u).torsion = 0 :=
  (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).1
    (isTorsionFree_affineConnection I M lam mu u)

end AffineConnectionDef

section ConnectionSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- For a smooth potential `u`, the affine connection $D^{\lambda,\mu}$ is a smooth covariant
derivative. -/
theorem contMDiffCovariantDerivative_affineConnection (lam mu : ℝ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    CovariantDerivative.ContMDiffCovariantDerivative (affineConnection I M lam mu u) ∞ := by
  let _ : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgu : CMDiff ∞ (T% (TauCeti.Manifold.mgradient I u)) :=
    TauCeti.Manifold.contMDiff_mgradient (n := ∞) (by simpa using hu)
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (by simpa using hσ)
  rw [contMDiffOn_univ]
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (fun x ↦ affineConnection I M lam mu u σ x)).2 fun X hX ↦ ?_
  have hLC : CMDiff ∞ (T% (fun x ↦ CovariantDerivative.leviCivitaConnection I M σ x (X x))) :=
    (CovariantDerivative.leviCivitaConnection I M).contMDiff_apply hX (by simpa using hσ')
  have hXgu : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ lam * inner ℝ (TauCeti.Manifold.mgradient I u x) (X x)) :=
    contMDiff_const.mul (ContMDiff.inner_bundle (IB := I) (F := E)
      (E := fun x : M ↦ TangentSpace I x) (b := id) hgu hX)
  have hσgu : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ lam * inner ℝ (TauCeti.Manifold.mgradient I u x) (σ x)) :=
    contMDiff_const.mul (ContMDiff.inner_bundle (IB := I) (F := E)
      (E := fun x : M ↦ TangentSpace I x) (b := id) hgu hσ')
  have hσX : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ mu * inner ℝ (σ x) (X x)) :=
    contMDiff_const.mul (ContMDiff.inner_bundle (IB := I) (F := E)
      (E := fun x : M ↦ TangentSpace I x) (b := id) hσ' hX)
  refine (((hLC.add_section (hXgu.smul_section hσ')).add_section
    (hσgu.smul_section hX)).add_section (hσX.smul_section hgu)).congr fun x ↦ ?_
  change TotalSpace.mk' E x _ = TotalSpace.mk' E x _
  congr 1
  simp only [affineConnection_apply, TauCeti.Manifold.inner_mgradient, Pi.add_apply]
  rfl

end ConnectionSmoothness

/-! ### 2. Affine gradient, affine Laplacian, affine divergence, and Lemma 2.1 -/

section AffineGrad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The **affine gradient** $\nabla^{D^{\lambda,\mu}} \phi = V^{\mu-\lambda}\nabla\phi$
(`ad01Sec1` in `arXiv:2402.01101v1`), where $V = e^u$. -/
def affineGrad (lam mu : ℝ) (u φ : M → ℝ) (x : M) : TangentSpace I x :=
  Real.exp ((mu - lam) * u x) • TauCeti.Manifold.mgradient I φ x

/-- Definitional expansion of `affineGrad`. -/
theorem affineGrad_def (lam mu : ℝ) (u φ : M → ℝ) (x : M) :
    affineGrad I lam mu u φ x =
      Real.exp ((mu - lam) * u x) • TauCeti.Manifold.mgradient I φ x := by
  rw [affineGrad]

/-- For `λ = μ = 0`, `affineGrad` reduces to `mgradient`. -/
@[simp]
theorem affineGrad_zero_params (u φ : M → ℝ) (x : M) :
    affineGrad I 0 0 u φ x = TauCeti.Manifold.mgradient I φ x := by
  simp [affineGrad_def]

/-- Norm of `affineGrad`. -/
theorem norm_affineGrad (lam mu : ℝ) (u φ : M → ℝ) (x : M) :
    ‖affineGrad I lam mu u φ x‖ =
      Real.exp ((mu - lam) * u x) * ‖TauCeti.Manifold.mgradient I φ x‖ := by
  rw [affineGrad_def, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Squared norm of `affineGrad`. -/
theorem norm_sq_affineGrad (lam mu : ℝ) (u φ : M → ℝ) (x : M) :
    ‖affineGrad I lam mu u φ x‖ ^ 2 =
      Real.exp (2 * (mu - lam) * u x) * ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2 := by
  rw [norm_affineGrad, mul_pow, ← Real.exp_nat_mul]
  ring_nf

/-- Inner product of two affine gradients. -/
theorem inner_affineGrad (lam mu : ℝ) (u φ ψ : M → ℝ) (x : M) :
    inner ℝ (affineGrad I lam mu u φ x) (affineGrad I lam mu u ψ x) =
      Real.exp (2 * (mu - lam) * u x) *
        inner ℝ (TauCeti.Manifold.mgradient I φ x) (TauCeti.Manifold.mgradient I ψ x) := by
  simp only [affineGrad_def, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Inner product of a Riemannian gradient with an affine gradient. -/
theorem inner_mgradient_affineGrad (lam mu : ℝ) (u φ ψ : M → ℝ) (x : M) :
    inner ℝ (TauCeti.Manifold.mgradient I φ x) (affineGrad I lam mu u ψ x) =
      Real.exp ((mu - lam) * u x) *
        inner ℝ (TauCeti.Manifold.mgradient I φ x) (TauCeti.Manifold.mgradient I ψ x) := by
  rw [affineGrad_def, real_inner_smul_right]

/-- `affineGrad` of a compactly supported function is compactly supported. -/
theorem hasCompactSupport_affineGrad (lam mu : ℝ) (u : M → ℝ)
    {φ : M → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (β := E) (affineGrad I lam mu u φ) := by
  have hfun : affineGrad I lam mu u φ =
      fun x ↦ Real.exp ((mu - lam) * u x) • TauCeti.Manifold.mgradient I φ x := by
    funext x
    exact affineGrad_def I lam mu u φ x
  rw [hfun]
  exact (hφ.mgradient I).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_smul_subset_right (fun x ↦ Real.exp ((mu - lam) * u x))
      (TauCeti.Manifold.mgradient I φ))

end AffineGrad

section AffineGradSmoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Regularity of `affineGrad` on a smooth manifold for $C^{n+1}$ function and $C^n$ potential
against a $C^k$ metric ($n \le k$, $n + 1 \le \infty$). -/
theorem contMDiff_affineGrad {n k : ℕ∞ω}
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    (hm : n + 1 ≤ ∞) (hk : n ≤ k) (lam mu : ℝ) {u φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) n u) (hφ : ContMDiff I 𝓘(ℝ) (n + 1) φ) :
    ContMDiff I I.tangent n (T% (affineGrad I lam mu u φ)) := by
  let _ : IsManifold I (n + 1) M := IsManifold.of_le (n := ∞) hm
  let _ : IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := k) hk
  have hexp : ContMDiff I 𝓘(ℝ) n (fun x ↦ Real.exp ((mu - lam) * u x)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hu)
  have hfun : affineGrad I lam mu u φ =
      fun x ↦ Real.exp ((mu - lam) * u x) • TauCeti.Manifold.mgradient I φ x := by
    funext x
    exact affineGrad_def I lam mu u φ x
  rw [hfun]
  exact hexp.smul_section (TauCeti.Manifold.contMDiff_mgradient hφ)

end AffineGradSmoothness

section AffineOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Pointwise differentiability of `affineGrad` when `u` is `C¹` and `φ` is `C²`. -/
theorem mdifferentiableAt_affineGrad
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (lam mu : ℝ) {u φ : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (x : M) :
    MDiffAt (T% (affineGrad I lam mu u φ)) x := by
  let _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hexp : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ Real.exp ((mu - lam) * u y)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hu)
  have hfun : affineGrad I lam mu u φ =
      fun y ↦ Real.exp ((mu - lam) * u y) • TauCeti.Manifold.mgradient I φ y := by
    funext y
    exact affineGrad_def I lam mu u φ y
  rw [hfun]
  exact (hexp.smul_section
    (TauCeti.Manifold.contMDiff_mgradient (by rwa [one_add_one_eq_two]))).mdifferentiableAt
    one_ne_zero

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The **affine Laplacian**
$\Delta^{D^{\lambda,\mu}} \phi = V^{\mu-\lambda}(\Delta\phi + (2\mu + n\lambda)
\langle \nabla u, \nabla \phi\rangle)$ (`ad02Sec1` in `arXiv:2402.01101v1`). -/
def affineLaplacian (lam mu : ℝ) (u φ : M → ℝ) (x : M) : ℝ :=
  Real.exp ((mu - lam) * u x) *
    (TauCeti.Manifold.laplaceBeltrami I φ x +
      (2 * mu + (Module.finrank ℝ E : ℝ) * lam) *
        inner ℝ (TauCeti.Manifold.mgradient I u x) (TauCeti.Manifold.mgradient I φ x))

/-- Definitional expansion of `affineLaplacian`. -/
theorem affineLaplacian_def (lam mu : ℝ) (u φ : M → ℝ) (x : M) :
    affineLaplacian I lam mu u φ x =
      Real.exp ((mu - lam) * u x) *
        (TauCeti.Manifold.laplaceBeltrami I φ x +
          (2 * mu + (Module.finrank ℝ E : ℝ) * lam) *
            inner ℝ (TauCeti.Manifold.mgradient I u x) (TauCeti.Manifold.mgradient I φ x)) := by
  rw [affineLaplacian]

/-- For `λ = μ = 0`, `affineLaplacian` reduces to `laplaceBeltrami`. -/
@[simp]
theorem affineLaplacian_zero_params (u φ : M → ℝ) (x : M) :
    affineLaplacian I 0 0 u φ x = TauCeti.Manifold.laplaceBeltrami I φ x := by
  rw [affineLaplacian_def]
  ring_nf
  simp

/-- `affineLaplacian` is additive on $C^2$ functions. -/
theorem affineLaplacian_add (lam mu : ℝ) (u : M → ℝ) {φ ψ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hψ : ContMDiff I 𝓘(ℝ) 2 ψ) (x : M) :
    affineLaplacian I lam mu u (φ + ψ) x =
      affineLaplacian I lam mu u φ x + affineLaplacian I lam mu u ψ x := by
  have _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by simp)
  rw [affineLaplacian_def, affineLaplacian_def, affineLaplacian_def,
    TauCeti.Manifold.laplaceBeltrami_add I hφ hψ x,
    TauCeti.Manifold.mgradient_add (hφ.mdifferentiable (by simp)) (hψ.mdifferentiable (by simp)),
    Pi.add_apply, inner_add_right]
  ring

/-- `affineLaplacian` commutes with scalar multiplication on $C^2$ functions. -/
theorem affineLaplacian_smul (lam mu : ℝ) (u : M → ℝ) (c : ℝ) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (x : M) :
    affineLaplacian I lam mu u (c • φ) x = c * affineLaplacian I lam mu u φ x := by
  have _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by simp)
  rw [affineLaplacian_def, affineLaplacian_def, TauCeti.Manifold.laplaceBeltrami_smul I c hφ x,
    TauCeti.Manifold.mgradient_smul, Pi.smul_apply, real_inner_smul_right]
  ring

/-- `affineLaplacian` of a product of $C^2$ functions:
$\Delta^D(\phi\psi) = \phi\,\Delta^D\psi + \psi\,\Delta^D\phi +
2 V^{\mu-\lambda}\langle \nabla\phi, \nabla\psi\rangle$. -/
theorem affineLaplacian_mul (lam mu : ℝ) (u : M → ℝ) {φ ψ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) (hψ : ContMDiff I 𝓘(ℝ) 2 ψ) (x : M) :
    affineLaplacian I lam mu u (φ * ψ) x =
      φ x * affineLaplacian I lam mu u ψ x + ψ x * affineLaplacian I lam mu u φ x +
        2 * Real.exp ((mu - lam) * u x) *
          inner ℝ (TauCeti.Manifold.mgradient I φ x) (TauCeti.Manifold.mgradient I ψ x) := by
  have _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by simp)
  rw [affineLaplacian_def, affineLaplacian_def, affineLaplacian_def,
    TauCeti.Manifold.laplaceBeltrami_mul I hφ hψ x,
    TauCeti.Manifold.mgradient_mul (hφ.mdifferentiable (by simp)) (hψ.mdifferentiable (by simp)),
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- `affineLaplacian` of a compactly supported function is compactly supported. -/
theorem hasCompactSupport_affineLaplacian (lam mu : ℝ) (u : M → ℝ)
    {φ : M → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (affineLaplacian I lam mu u φ) := by
  have _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by simp)
  have h1 := hφ.laplaceBeltrami I
  have h2 : HasCompactSupport (fun x ↦
      inner ℝ (TauCeti.Manifold.mgradient I u x) (TauCeti.Manifold.mgradient I φ x)) := by
    simpa only [real_inner_comm] using hφ.inner_mgradient (TauCeti.Manifold.mgradient I u)
  have hfun : affineLaplacian I lam mu u φ =
      fun x ↦ Real.exp ((mu - lam) * u x) * (TauCeti.Manifold.laplaceBeltrami I φ x +
        (2 * mu + (Module.finrank ℝ E : ℝ) * lam) *
          inner ℝ (TauCeti.Manifold.mgradient I u x) (TauCeti.Manifold.mgradient I φ x)) := by
    funext x
    exact affineLaplacian_def I lam mu u φ x
  rw [hfun]
  exact (h1.add h2.mul_left).mul_left

/-- The **affine divergence** $\mathrm{div}^{D^{\lambda,\mu}} X = \mathrm{div}\,X +
\tau\langle\nabla u, X\rangle$ (`ad01ad02Sec1` and `lem2-2` in `arXiv:2402.01101v1`). -/
def affineDiv (lam mu : ℝ) (u : M → ℝ) (X : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  TauCeti.Manifold.divergence I X x +
    affineTau E lam mu * inner ℝ (TauCeti.Manifold.mgradient I u x) (X x)

/-- Definitional expansion of `affineDiv`. -/
theorem affineDiv_def (lam mu : ℝ) (u : M → ℝ) (X : Π x : M, TangentSpace I x) (x : M) :
    affineDiv I lam mu u X x =
      TauCeti.Manifold.divergence I X x +
        affineTau E lam mu * inner ℝ (TauCeti.Manifold.mgradient I u x) (X x) := by
  rw [affineDiv]

/-- `affineDiv` equals the trace $D^{\lambda,\mu}_i X^i$ of the affine covariant derivative
`affineConnection` (`ad01ad02Sec1`). -/
theorem affineDiv_eq_trace_affineConnection (lam mu : ℝ) (u : M → ℝ)
    (X : Π x : M, TangentSpace I x) (x : M) :
    affineDiv I lam mu u X x =
      LinearMap.trace ℝ (TangentSpace I x) (affineConnection I M lam mu u X x).toLinearMap := by
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by simp)
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [LinearMap.trace_eq_sum_inner _ b, affineDiv_def,
    TauCeti.Manifold.divergence_eq_sum_inner I X x b]
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      inner ℝ (b i) (affineConnection I M lam mu u X x (b i)) =
        inner ℝ (CovariantDerivative.leviCivitaConnection I M X x (b i)) (b i) +
          lam * inner ℝ (TauCeti.Manifold.mgradient I u x) (b i) * inner ℝ (X x) (b i) +
          lam * inner ℝ (TauCeti.Manifold.mgradient I u x) (X x) *
            inner ℝ (b i) (b i) +
          mu * inner ℝ (X x) (b i) * inner ℝ (TauCeti.Manifold.mgradient I u x) (b i) := by
    rw [real_inner_comm]
    simp only [affineConnection_apply, inner_add_left, real_inner_smul_left,
      ← TauCeti.Manifold.inner_mgradient]
  simp only [ContinuousLinearMap.coe_coe]
  simp_rw [hterm, Finset.sum_add_distrib, b.inner_eq_one, mul_one]
  have hconst_sum :
      (∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)),
          lam * inner ℝ (TauCeti.Manifold.mgradient I u x) (X x)) =
        (Module.finrank ℝ E : ℝ) *
          (lam * inner ℝ (TauCeti.Manifold.mgradient I u x) (X x)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      TauCeti.finrank_tangentSpace]
  have h1 :
      ∑ i, lam * inner ℝ (TauCeti.Manifold.mgradient I u x) (b i) * inner ℝ (X x) (b i) =
        lam * inner ℝ (TauCeti.Manifold.mgradient I u x) (X x) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simpa only [real_inner_comm (b _)] using b.sum_inner_mul_inner _ _
  have h2 :
      ∑ i, mu * inner ℝ (X x) (b i) * inner ℝ (TauCeti.Manifold.mgradient I u x) (b i) =
        mu * inner ℝ (TauCeti.Manifold.mgradient I u x) (X x) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    have hsum := b.sum_inner_mul_inner (X x) (TauCeti.Manifold.mgradient I u x)
    rw [real_inner_comm (TauCeti.Manifold.mgradient I u x) (X x)] at hsum
    simp_rw [real_inner_comm (TauCeti.Manifold.mgradient I u x) (b _)] at hsum
    exact hsum
  rw [hconst_sum, h1, h2, affineTau_def]
  ring

/-- `affineDiv` of `affineGrad` equals `affineLaplacian` (`ad01ad02Sec1`). -/
theorem affineDiv_affineGrad (lam mu : ℝ) {u φ : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hφ : ContMDiff I 𝓘(ℝ) 2 φ) :
    affineDiv I lam mu u (affineGrad I lam mu u φ) x = affineLaplacian I lam mu u φ x := by
  have _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by simp)
  let w : M → ℝ := Real.exp ∘ fun y ↦ (mu - lam) * u y
  have hmul : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (mu - lam) * u y) x :=
    (mdifferentiableAt_const (c := mu - lam)).mul hu
  have hw : MDifferentiableAt I 𝓘(ℝ) w x :=
    Real.differentiable_exp.comp_mdifferentiableAt (I := I) hmul
  have hwgrad : TauCeti.Manifold.mgradient I w x =
      ((mu - lam) * w x) • TauCeti.Manifold.mgradient I u x := by
    have hcomp := TauCeti.Manifold.mgradient_comp_hasDerivAt (f := fun y ↦ (mu - lam) * u y)
      (Real.hasDerivAt_exp ((mu - lam) * u x)) hmul
    have hconst : TauCeti.Manifold.mgradient I (fun y ↦ (mu - lam) * u y) x =
        (mu - lam) • TauCeti.Manifold.mgradient I u x :=
      congrFun (TauCeti.Manifold.mgradient_smul (I := I) (f := u) (mu - lam)) x
    rw [show w = Real.exp ∘ fun y ↦ (mu - lam) * u y from rfl, hcomp, hconst, smul_smul,
      mul_comm]
    rfl
  have hsmul : affineGrad I lam mu u φ = w • TauCeti.Manifold.mgradient I φ := by
    funext y
    exact affineGrad_def I lam mu u φ y
  rw [affineDiv_def, hsmul,
    TauCeti.Manifold.divergence_smul_function I w (TauCeti.Manifold.mgradient I φ) x hw
      (TauCeti.Manifold.mdifferentiable_mgradient hφ x),
    ← TauCeti.Manifold.laplaceBeltrami_def, ← TauCeti.Manifold.inner_mgradient, hwgrad,
    show (w • TauCeti.Manifold.mgradient I φ) x = w x • TauCeti.Manifold.mgradient I φ x from rfl,
    real_inner_smul_left, real_inner_smul_right, affineLaplacian_def, affineTau_def]
  dsimp only [w, Function.comp_apply]
  ring

/-- **Weighted divergence identity for `affineDiv`** (`\label{lem2-2}` / `\label{z3lem1}` in
`arXiv:2402.01101v1`):
$V^\tau\,\mathrm{div}^{D^{\lambda,\mu}} W = \mathrm{div}(V^\tau W)$ where
$\tau = (n+1)\lambda + \mu$ and $V = e^u$. -/
theorem exp_mul_affineDiv_eq_divergence (lam mu : ℝ) {u : M → ℝ}
    {W : Π x : M, TangentSpace I x} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hW : MDiffAt (T% W) x) :
    Real.exp (affineTau E lam mu * u x) * affineDiv I lam mu u W x =
      TauCeti.Manifold.divergence I
        (fun y ↦ Real.exp (affineTau E lam mu * u y) • W y) x := by
  have _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by simp)
  let w : M → ℝ := Real.exp ∘ fun y ↦ affineTau E lam mu * u y
  have hmul : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ affineTau E lam mu * u y) x :=
    (mdifferentiableAt_const (c := affineTau E lam mu)).mul hu
  have hw : MDifferentiableAt I 𝓘(ℝ) w x :=
    Real.differentiable_exp.comp_mdifferentiableAt (I := I) hmul
  have hwgrad : TauCeti.Manifold.mgradient I w x =
      (affineTau E lam mu * w x) • TauCeti.Manifold.mgradient I u x := by
    have hcomp := TauCeti.Manifold.mgradient_comp_hasDerivAt
      (f := fun y ↦ affineTau E lam mu * u y)
      (Real.hasDerivAt_exp (affineTau E lam mu * u x)) hmul
    have hconst : TauCeti.Manifold.mgradient I (fun y ↦ affineTau E lam mu * u y) x =
        affineTau E lam mu • TauCeti.Manifold.mgradient I u x :=
      congrFun (TauCeti.Manifold.mgradient_smul (I := I) (f := u) (affineTau E lam mu)) x
    rw [show w = Real.exp ∘ fun y ↦ affineTau E lam mu * u y from rfl, hcomp, hconst, smul_smul,
      mul_comm]
    rfl
  change w x * affineDiv I lam mu u W x = TauCeti.Manifold.divergence I (w • W) x
  rw [TauCeti.Manifold.divergence_smul_function I w W x hw hW,
    ← TauCeti.Manifold.inner_mgradient, hwgrad, real_inner_smul_left, affineDiv_def]
  ring

/-- Product rule for `affineDiv`:
`div^D(f • X) = f * div^D X + df(X)`. -/
theorem affineDiv_smul_function (lam mu : ℝ) (u f : M → ℝ) (X : Π x : M, TangentSpace I x)
    (x : M) (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hX : MDiffAt (T% X) x) :
    affineDiv I lam mu u (f • X) x =
      f x * affineDiv I lam mu u X x + mvfderiv I f x (X x) := by
  have _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := 2) (by simp)
  rw [affineDiv_def, affineDiv_def, TauCeti.Manifold.divergence_smul_function I f X x hf hX]
  change f x * TauCeti.Manifold.divergence I X x + mvfderiv I f x (X x) +
      affineTau E lam mu * inner ℝ (TauCeti.Manifold.mgradient I u x) (f x • X x) = _
  rw [real_inner_smul_right]
  ring

/-- `affineDiv` vanishes off the topological support of `X`. -/
theorem affineDiv_eq_zero_of_notMem_tsupport (lam mu : ℝ) (u : M → ℝ)
    {X : Π x : M, TangentSpace I x} {x : M} (hx : x ∉ tsupport (α := E) X) :
    affineDiv I lam mu u X x = 0 := by
  have hd : TauCeti.Manifold.divergence I X x = 0 :=
    TauCeti.Manifold.divergence_eq_zero_of_notMem_tsupport I hx
  have hX : X x = 0 := image_eq_zero_of_notMem_tsupport (α := E) hx
  simp [affineDiv_def, hd, hX]

end AffineOperators

/-! ### 3. Affine integration by parts (`ad03Sec1`) -/

section IntegrationByParts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Affine divergence theorem**: for $u \in C^1(M)$ and a compactly supported $C^1$ vector
field $W$, $\int_M V^\tau\,\mathrm{div}^D W\,dv_g = 0$. -/
theorem integral_exp_mul_affineDiv_eq_zero (lam mu : ℝ) {u : M → ℝ}
    {W : Π x : M, TangentSpace I x} (hu : ContMDiff I 𝓘(ℝ) 1 u)
    (hW : ContMDiff I I.tangent 1 (T% W)) (hWc : HasCompactSupport (β := E) W) :
    ∫ x, Real.exp (affineTau E lam mu * u x) * affineDiv I lam mu u W x
      ∂TauCeti.riemannianVolume I M = 0 := by
  have _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have hexp : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ Real.exp (affineTau E lam mu * u x)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hu)
  have hY : ContMDiff I I.tangent 1 (T% (fun x ↦ Real.exp (affineTau E lam mu * u x) • W x)) :=
    hexp.smul_section hW
  have hYc : HasCompactSupport (β := E) (fun x ↦ Real.exp (affineTau E lam mu * u x) • W x) :=
    hWc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
  have hpt (x : M) :
      Real.exp (affineTau E lam mu * u x) * affineDiv I lam mu u W x =
        TauCeti.Manifold.divergence I
          (fun y ↦ Real.exp (affineTau E lam mu * u y) • W y) x :=
    exp_mul_affineDiv_eq_divergence I lam mu
      ((hu x).mdifferentiableAt one_ne_zero) ((hW x).mdifferentiableAt one_ne_zero)
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)]
  exact TauCeti.Manifold.integral_divergence_eq_zero hY hYc

/-- **Affine Green's first identity** (`ad03Sec1` in `arXiv:2402.01101v1`):
$\int_M V^\tau\,\psi\,\Delta^D \phi\,dv_g =
-\int_M \langle \nabla\psi, \nabla^D\phi\rangle V^\tau\,dv_g$
when $\psi \in C^1_c(M)$ and $\phi \in C^2(M)$, $u \in C^1(M)$. -/
theorem integral_exp_mul_mul_affineLaplacian_left (lam mu : ℝ) {u ψ φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hψc : HasCompactSupport ψ)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) :
    ∫ x, Real.exp (affineTau E lam mu * u x) * ψ x * affineLaplacian I lam mu u φ x
      ∂TauCeti.riemannianVolume I M =
      -∫ x, inner ℝ (TauCeti.Manifold.mgradient I ψ x) (affineGrad I lam mu u φ x) *
        Real.exp (affineTau E lam mu * u x) ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  have hgradφ : ContMDiff I I.tangent 1 (T% (affineGrad I lam mu u φ)) :=
    contMDiff_affineGrad (n := 1) (k := 1) I (by norm_num) le_rfl
      lam mu hu (by rwa [one_add_one_eq_two])
  have hexp : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ Real.exp (affineTau E lam mu * u x)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hu)
  have hY : ContMDiff I I.tangent 1
      (T% (fun x ↦ Real.exp (affineTau E lam mu * u x) • affineGrad I lam mu u φ x)) :=
    hexp.smul_section hgradφ
  have hdiv := TauCeti.Manifold.integral_mul_divergence hψ hψc hY
  have h1 (x : M) :
      Real.exp (affineTau E lam mu * u x) * ψ x * affineLaplacian I lam mu u φ x =
        ψ x * TauCeti.Manifold.divergence I
          (fun y ↦ Real.exp (affineTau E lam mu * u y) • affineGrad I lam mu u φ y) x := by
    have had : affineDiv I lam mu u (affineGrad I lam mu u φ) x =
        affineLaplacian I lam mu u φ x :=
      affineDiv_affineGrad I lam mu ((hu x).mdifferentiableAt one_ne_zero) hφ
    rw [← exp_mul_affineDiv_eq_divergence I lam mu ((hu x).mdifferentiableAt one_ne_zero)
      ((hgradφ x).mdifferentiableAt one_ne_zero), had]
    ring
  have h2 (x : M) :
      inner ℝ (TauCeti.Manifold.mgradient I ψ x) (affineGrad I lam mu u φ x) *
          Real.exp (affineTau E lam mu * u x) =
        mvfderiv I ψ x
          (Real.exp (affineTau E lam mu * u x) • affineGrad I lam mu u φ x) := by
    rw [map_smul, smul_eq_mul, ← TauCeti.Manifold.inner_mgradient, mul_comm]
  simpa only [h1, h2] using hdiv

/-- **Affine Green's second identity** (`ad03Sec1` in `arXiv:2402.01101v1`):
$\int_M V^\tau\,\psi\,\Delta^D \phi\,dv_g = \int_M V^\tau\,\phi\,\Delta^D \psi\,dv_g$
for $u \in C^1(M)$, $\psi, \phi \in C^2(M)$, with $\psi$ compactly supported. -/
theorem integral_exp_mul_mul_affineLaplacian_symm (lam mu : ℝ) {u ψ φ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hψ : ContMDiff I 𝓘(ℝ) 2 ψ) (hψc : HasCompactSupport ψ)
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ) :
    ∫ x, Real.exp (affineTau E lam mu * u x) * ψ x * affineLaplacian I lam mu u φ x
      ∂TauCeti.riemannianVolume I M =
      ∫ x, Real.exp (affineTau E lam mu * u x) * φ x * affineLaplacian I lam mu u ψ x
        ∂TauCeti.riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have hgradψ : ContMDiff I I.tangent 1 (T% (affineGrad I lam mu u ψ)) :=
    contMDiff_affineGrad (n := 1) (k := 1) I (by norm_num) le_rfl
      lam mu hu (by rwa [one_add_one_eq_two])
  have hexp : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ Real.exp (affineTau E lam mu * u x)) :=
    Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hu)
  have hY : ContMDiff I I.tangent 1
      (T% (fun x ↦ Real.exp (affineTau E lam mu * u x) • affineGrad I lam mu u ψ x)) :=
    hexp.smul_section hgradψ
  have hYc : HasCompactSupport (β := E)
      (fun x ↦ Real.exp (affineTau E lam mu * u x) • affineGrad I lam mu u ψ x) :=
    (hasCompactSupport_affineGrad I lam mu u hψc).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_smul_subset_right _ _)
  have hdiv2 := TauCeti.Manifold.integral_mul_divergence_of_hasCompactSupport_right
    (hφ.of_le one_le_two) hY hYc
  have hL := integral_exp_mul_mul_affineLaplacian_left lam mu hu (hψ.of_le one_le_two) hψc hφ
  have hsymm (x : M) :
      inner ℝ (TauCeti.Manifold.mgradient I ψ x) (affineGrad I lam mu u φ x) =
        inner ℝ (TauCeti.Manifold.mgradient I φ x) (affineGrad I lam mu u ψ x) := by
    simp only [affineGrad_def, real_inner_smul_left, real_inner_smul_right, real_inner_comm]
  have h1 (x : M) :
      Real.exp (affineTau E lam mu * u x) * φ x * affineLaplacian I lam mu u ψ x =
        φ x * TauCeti.Manifold.divergence I
          (fun y ↦ Real.exp (affineTau E lam mu * u y) • affineGrad I lam mu u ψ y) x := by
    rw [← exp_mul_affineDiv_eq_divergence I lam mu ((hu x).mdifferentiableAt one_ne_zero)
      ((hgradψ x).mdifferentiableAt one_ne_zero),
      affineDiv_affineGrad I lam mu ((hu x).mdifferentiableAt one_ne_zero) hψ]
    ring
  have h2 (x : M) :
      inner ℝ (TauCeti.Manifold.mgradient I φ x) (affineGrad I lam mu u ψ x) *
          Real.exp (affineTau E lam mu * u x) =
        mvfderiv I φ x
          (Real.exp (affineTau E lam mu * u x) • affineGrad I lam mu u ψ x) := by
    rw [map_smul, smul_eq_mul, ← TauCeti.Manifold.inner_mgradient, mul_comm]
  rw [hL]
  simp_rw [hsymm, h2]
  rw [← hdiv2]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (h1 x).symm)

end IntegrationByParts

end Papers.arxiv_2402_01101

end
