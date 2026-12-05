module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. Pan-Collantes, J. A. Alvarez-Garcia,
   "Integration of first-order ODEs by Jacobi fields", arXiv:2404.14352,
   https://arxiv.org/abs/2404.14352. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14352.Integration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Illustrative Examples of Integration by Relative Jacobi Fields

This module formalizes Section 4 (Examples 4.1, 4.2, and 4.3) of A. J. Pan-Collantes and
J. A. Alvarez-Garcia, *Integration of first-order ODEs by Jacobi fields* (`arXiv:2404.14352`),
using only standard Lean axioms:

* **Example 4.1**: $u'(x) = 1/u$ on $U_1 = \{(x, u) \in \mathbb{R}^2 : u \neq
  0\}$, Gaussian curvature $\mathcal{K} = -3/u^4$, non-trivial relative Jacobi field
  $J = x\partial_x + \frac{x(u^2 - x + 1)}{u}\partial_u = x A + \frac{x(u^2 - x)}{u}\partial_u$,
  four-step verification ($F = A(x) = 1$, $G = x - x = 0$, $\mathfrak{S}(\delta) = u \neq 0$),
  global integrating factor $\mu = u$ with primitive $I(x, u) = -x + \frac{1}{2} u^2$,
  non-symmetry $[J, A] = -\partial_x - \frac{u^2 + 1}{u}\partial_u$, and counterexample + repair
  for the missing factor $\frac{1}{2}$ in the paper's $I_{\mathrm{paper}}(x, u) = -x + u^2$.
* **Example 4.2**: $u'(x) = e^x + \sqrt{2u e^x - e^{2x} - u^2 + 1}$ on
  $U_2 = \{(x, u) : 2u e^x - e^{2x} - u^2 + 1 > 0\}$, constant Gaussian curvature $\mathcal{K} = 1$,
  non-trivial relative Jacobi field $J = \cos(x)\partial_u$, non-symmetry of $J$, integrating
  factor $\mu = \mathfrak{S}(\cos x) = -\sin x + \frac{\cos x (u - e^x)}{\sqrt{2u e^x - e^{2x} -
  u^2 + 1}}$ with explicit primitive $-\cos(-\arcsin(e^x - u) - x)$, first integral
  $I(x, u) = -\arcsin(e^x - u) - x$, and explicit local general solution
  $u(x) = e^x + \sin(x + C)$ on the branch $\cos(x + C) > 0$.
* **Example 4.3**: general first-order linear ODE
  $u'(x) = q(x) u + p(x)$ on $\mathbb{R}^2$, curvature $\mathcal{K}(x, u) = -q'(x) - q(x)^2$,
  Schrödinger equation $\ddot{\delta} - (q' + q^2)\delta = 0$, orthogonal relative Jacobi fields
  $J = (A_1 H(x) + A_2)e^{Q(x)}\partial_u$ (and the choice $J = H(x)e^{Q(x)}\partial_u$),
  $\mathfrak{S}(H(x)e^{Q(x)}) = e^{-Q(x)} \neq 0$, global integrating factor $\mu = e^{-Q(x)}$,
  first integral $-P(x) + u e^{-Q(x)}$, and general solution $-P(x) + u e^{-Q(x)} = C$.

## Source correspondence

* `01_original.tex`, lines 418–456: Example 4.1.
* `01_original.tex`, lines 460–497: Example 4.2.
* `01_original.tex`, lines 502–556: Example 4.3.

## Formalization Notes

* `01_original.tex`, lines 448–450 (Example 4.1): the paper states the first integral
  $I(x, u) = -x + u^2$ and general solution $-x + u^2 = C$, omitting the factor $\frac{1}{2}$ on
  $u^2$. The primitive of $u(-\frac{1}{u}\,dx + du) = -dx + u\,du$ is $I(x, u) = -x + \frac{1}{2}
  u^2$ (`ex1_erratum_counterexample`, `ex1_mextDeriv_firstIntegral`,
  `ex1_isODESolutionOn_iff`).
-/

public section

namespace Papers.arxiv_2404_14352

open Bundle Set TopologicalSpace Manifold
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

/-! ### Chain-rule helpers for directional derivatives on $U \subseteq \mathbb{R}^2$ -/

private theorem dirDeriv_comp_real {U : Opens (ℝ × ℝ)}
    (X : ∀ p : U, TangentSpace 𝓘(ℝ, ℝ × ℝ) p) {f : U → ℝ} {g : ℝ → ℝ} {g' : ℝ} {p : U}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f p) (hg : HasDerivAt g g' (f p)) :
    dirDeriv X (g ∘ f) p = g' * dirDeriv X f p := by
  rw [dirDeriv_def, dirDeriv_def, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_comp p hg.hasFDerivAt.hasMFDerivAt.mdifferentiableAt hf,
    ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g (f p))).symm
    (ContinuousLinearMap.toSpanSingleton ℝ g'
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f p (X p)))) = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_symm_apply,
    mul_comm, ← mvfderiv_apply_eq_mfderiv_apply]

private theorem partialX_comp_real {U : Opens (ℝ × ℝ)} {f : U → ℝ} {g : ℝ → ℝ} {g' : ℝ} {p : U}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f p) (hg : HasDerivAt g g' (f p)) :
    partialX (g ∘ f) p = g' * partialX f p := by
  rw [partialX_def, partialX_def]
  exact dirDeriv_comp_real (partialXVec U) hf hg

private theorem partialU_comp_real {U : Opens (ℝ × ℝ)} {f : U → ℝ} {g : ℝ → ℝ} {g' : ℝ} {p : U}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f p) (hg : HasDerivAt g g' (f p)) :
    partialU (g ∘ f) p = g' * partialU f p := by
  rw [partialU_def, partialU_def]
  exact dirDeriv_comp_real (partialUVec U) hf hg

private theorem partialX_comp_coordX {U : Opens (ℝ × ℝ)} {g : ℝ → ℝ} {g' : ℝ} {p : U}
    (hg : HasDerivAt g g' (coordX U p)) :
    partialX (g ∘ coordX U) p = g' := by
  rw [partialX_comp_real ((contMDiff_coordX U (n := ∞)).mdifferentiableAt (by simp)) hg,
    partialX_coordX, mul_one]

private theorem partialU_comp_coordX {U : Opens (ℝ × ℝ)} {g : ℝ → ℝ} {g' : ℝ} {p : U}
    (hg : HasDerivAt g g' (coordX U p)) :
    partialU (g ∘ coordX U) p = 0 := by
  rw [partialU_comp_real ((contMDiff_coordX U (n := ∞)).mdifferentiableAt (by simp)) hg,
    partialU_coordX, mul_zero]

private theorem partialX_comp_coordU {U : Opens (ℝ × ℝ)} {g : ℝ → ℝ} {g' : ℝ} {p : U}
    (hg : HasDerivAt g g' (coordU U p)) :
    partialX (g ∘ coordU U) p = 0 := by
  rw [partialX_comp_real ((contMDiff_coordU U (n := ∞)).mdifferentiableAt (by simp)) hg,
    partialX_coordU, mul_zero]

private theorem partialU_comp_coordU {U : Opens (ℝ × ℝ)} {g : ℝ → ℝ} {g' : ℝ} {p : U}
    (hg : HasDerivAt g g' (coordU U p)) :
    partialU (g ∘ coordU U) p = g' := by
  rw [partialU_comp_real ((contMDiff_coordU U (n := ∞)).mdifferentiableAt (by simp)) hg,
    partialU_coordU, mul_one]

private theorem partialU_inv {U : Opens (ℝ × ℝ)} {f : U → ℝ} {p : U}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f p) (hne : f p ≠ 0) :
    partialU (fun q ↦ (f q)⁻¹) p = -(partialU f p) / (f p) ^ 2 := by
  have h := partialU_comp_real hf (hasDerivAt_inv hne)
  change partialU (Inv.inv ∘ f) p = _
  rw [h]
  ring

private theorem partialX_inv {U : Opens (ℝ × ℝ)} {f : U → ℝ} {p : U}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f p) (hne : f p ≠ 0) :
    partialX (fun q ↦ (f q)⁻¹) p = -(partialX f p) / (f p) ^ 2 := by
  have h := partialX_comp_real hf (hasDerivAt_inv hne)
  change partialX (Inv.inv ∘ f) p = _
  rw [h]
  ring

private theorem partialX_div {U : Opens (ℝ × ℝ)} {f g : U → ℝ} {p : U}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f p)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) g p) (hne : g p ≠ 0) :
    partialX (fun q ↦ f q / g q) p =
      (partialX f p * g p - f p * partialX g p) / (g p) ^ 2 := by
  have hdiv : (fun q ↦ f q / g q) = f * fun q ↦ (g q)⁻¹ := by
    funext q; simp [div_eq_mul_inv]
  have hginv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun q ↦ (g q)⁻¹) p :=
    (hasDerivAt_inv hne).hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp p hg
  rw [hdiv, partialX_def, dirDeriv_mul (partialXVec U) hf hginv, ← partialX_def, ← partialX_def,
    partialX_inv hg hne]
  field_simp
  ring

private theorem partialU_div {U : Opens (ℝ × ℝ)} {f g : U → ℝ} {p : U}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f p)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) g p) (hne : g p ≠ 0) :
    partialU (fun q ↦ f q / g q) p =
      (partialU f p * g p - f p * partialU g p) / (g p) ^ 2 := by
  have hdiv : (fun q ↦ f q / g q) = f * fun q ↦ (g q)⁻¹ := by
    funext q; simp [div_eq_mul_inv]
  have hginv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun q ↦ (g q)⁻¹) p :=
    (hasDerivAt_inv hne).hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp p hg
  rw [hdiv, partialU_def, dirDeriv_mul (partialUVec U) hf hginv, ← partialU_def, ← partialU_def,
    partialU_inv hg hne]
  field_simp
  ring

/-! ### Example 4.1: $u'(x) = 1/u$ -/

/-- Open domain $U_1 = \{(x, u) \in \mathbb{R}^2 : u \neq 0\}$ for Example 4.1 ($u' = 1/u$). -/
def ex1Domain : Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | p.2 ≠ 0}, isOpen_ne_fun continuous_snd continuous_const⟩

/-- Right-hand side $\phi_1(x, u) = 1/u$ of Example 4.1 (`\eqref{odeej1}`). -/
def ex1Phi (p : ex1Domain) : ℝ := (coordU ex1Domain p)⁻¹

/-- Normal component $\delta_1(x, u) = \frac{x(u^2 - x)}{u}$ of the relative Jacobi field in
Example 4.1. -/
def ex1Delta (p : ex1Domain) : ℝ :=
  coordX ex1Domain p * (coordU ex1Domain p ^ 2 - coordX ex1Domain p) / coordU ex1Domain p

/-- Vector field $J_1 = x \partial_x + \frac{x(u^2 - x + 1)}{u}\partial_u$ on $U_1$. -/
def ex1VecField : ∀ p : ex1Domain, TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
  vecFieldOfCoords (coordX ex1Domain) fun p ↦
    coordX ex1Domain p * (coordU ex1Domain p ^ 2 - coordX ex1Domain p + 1) / coordU ex1Domain p

/-- Repaired first integral $I_1(x, u) = -x + \frac{1}{2} u^2$ for Example 4.1. -/
def ex1FirstIntegral (p : ex1Domain) : ℝ :=
  -coordX ex1Domain p + coordU ex1Domain p ^ 2 / 2

/-- Paper's stated first integral $I_{\mathrm{paper}}(x, u) = -x + u^2$ (`01_original.tex:448`). -/
def ex1PaperFirstIntegral (p : ex1Domain) : ℝ :=
  -coordX ex1Domain p + coordU ex1Domain p ^ 2

@[simp]
theorem ex1Phi_apply (p : ex1Domain) : ex1Phi p = (coordU ex1Domain p)⁻¹ := by rfl

@[simp]
theorem ex1Delta_apply (p : ex1Domain) :
    ex1Delta p =
      coordX ex1Domain p * (coordU ex1Domain p ^ 2 - coordX ex1Domain p) / coordU ex1Domain p := by
  rfl

@[simp]
theorem ex1FirstIntegral_apply (p : ex1Domain) :
    ex1FirstIntegral p = -coordX ex1Domain p + coordU ex1Domain p ^ 2 / 2 := by rfl

@[simp]
theorem ex1PaperFirstIntegral_apply (p : ex1Domain) :
    ex1PaperFirstIntegral p = -coordX ex1Domain p + coordU ex1Domain p ^ 2 := by rfl

theorem ex1_coordU_ne_zero (p : ex1Domain) : coordU ex1Domain p ≠ 0 := by
  rw [coordU_apply]
  exact p.2

theorem contMDiff_ex1Phi : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ ex1Phi := fun p ↦
  (contDiffAt_inv ℝ (ex1_coordU_ne_zero p)).contMDiffAt.comp p (contMDiff_coordU ex1Domain p)

theorem contMDiff_ex1Delta : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ ex1Delta := by
  have hmul : ex1Delta = fun p : ex1Domain ↦
      (coordX ex1Domain p * (coordU ex1Domain p ^ 2 - coordX ex1Domain p)) * ex1Phi p := by
    funext p
    simp [ex1Delta_apply, ex1Phi_apply, div_eq_mul_inv]
  rw [hmul]
  exact ((contMDiff_coordX ex1Domain).mul
    (((contMDiff_coordU ex1Domain).pow 2).sub (contMDiff_coordX ex1Domain))).mul contMDiff_ex1Phi

theorem contMDiff_ex1FirstIntegral : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ ex1FirstIntegral :=
  (contMDiff_coordX ex1Domain).neg.add (((contMDiff_coordU ex1Domain).pow 2).div_const 2)

theorem contMDiff_ex1PaperFirstIntegral : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ ex1PaperFirstIntegral :=
  (contMDiff_coordX ex1Domain).neg.add ((contMDiff_coordU ex1Domain).pow 2)

/-- Example 4.1: frame decomposition $J_1 = x A + \frac{x(u^2 - x)}{u}\partial_u$. -/
theorem ex1VecField_eq_frame (p : ex1Domain) :
    ex1VecField p = coordX ex1Domain p • assocVecField ex1Domain ex1Phi p +
      ex1Delta p • partialUVec ex1Domain p := by
  have hu : coordU ex1Domain p ≠ 0 := ex1_coordU_ne_zero p
  apply tangentSpace_ext
  · simp [ex1VecField]
  · simp only [ex1VecField, tangentCoords_vecFieldOfCoords, tangentCoords_add, tangentCoords_smul,
      tangentCoords_assocVecField, tangentCoords_partialUVec, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, ex1Phi_apply, ex1Delta_apply, mul_one]
    field_simp
    ring

/-- Example 4.1: directional derivative $A(1/u) = -1/u^3$. -/
theorem ex1_dirDerivA_phi (p : ex1Domain) :
    dirDerivA ex1Phi ex1Phi p = -(coordU ex1Domain p ^ 3)⁻¹ := by
  have hu : coordU ex1Domain p ≠ 0 := ex1_coordU_ne_zero p
  have hX : partialX ex1Phi p = 0 := by
    change partialX (fun q ↦ (coordU ex1Domain q)⁻¹) p = 0
    rw [partialX_inv ((contMDiff_coordU ex1Domain (n := ∞)).mdifferentiableAt (by simp)) hu,
      partialX_coordU]
    simp
  have hU : partialU ex1Phi p = -(coordU ex1Domain p ^ 2)⁻¹ := by
    change partialU (fun q ↦ (coordU ex1Domain q)⁻¹) p = _
    rw [partialU_inv ((contMDiff_coordU ex1Domain (n := ∞)).mdifferentiableAt (by simp)) hu,
      partialU_coordU]
    ring
  rw [dirDerivA_eq, hX, hU, ex1Phi_apply]
  field_simp
  ring

/-- Example 4.1: Gaussian curvature $\mathcal{K}(x, u) = -\partial_u(A(1/u)) = -3/u^4$. -/
theorem ex1_curvature_coords (p : ex1Domain) :
    -partialU (dirDerivA ex1Phi ex1Phi) p = -3 / coordU ex1Domain p ^ 4 := by
  have hu : coordU ex1Domain p ≠ 0 := ex1_coordU_ne_zero p
  have hA : dirDerivA ex1Phi ex1Phi = (fun t : ℝ ↦ -(t ^ 3)⁻¹) ∘ coordU ex1Domain :=
    funext ex1_dirDerivA_phi
  have hdg : HasDerivAt (fun t : ℝ ↦ -(t ^ 3)⁻¹) (3 / coordU ex1Domain p ^ 4)
      (coordU ex1Domain p) := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * coordU ex1Domain p ^ 2)
        (coordU ex1Domain p) := by
      simpa using hasDerivAt_pow 3 (coordU ex1Domain p)
    have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 3)⁻¹)
        (-(3 * coordU ex1Domain p ^ 2) / (coordU ex1Domain p ^ 3) ^ 2) (coordU ex1Domain p) :=
      hpow.inv (pow_ne_zero 3 hu)
    refine hinv.neg.congr_deriv ?_
    field_simp
  rw [hA, partialU_comp_coordU hdg]
  ring

theorem ex1_gaussianCurvature (q : AssocSurface contMDiff_ex1Phi) :
    TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface contMDiff_ex1Phi) q =
      -3 / coordU ex1Domain q.ofWithMetric ^ 4 := by
  rw [gaussianCurvature_assocSurface contMDiff_ex1Phi, ex1_curvature_coords]

/-- Example 4.1: Step 4 computation $\mathfrak{S}\left(\frac{x(u^2 - x)}{u}\right) = u$. -/
theorem ex1_opS_delta (p : ex1Domain) :
    opS ex1Domain ex1Phi ex1Delta p = coordU ex1Domain p := by
  have hu : coordU ex1Domain p ≠ 0 := ex1_coordU_ne_zero p
  have hXmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (coordX ex1Domain) p :=
    (contMDiff_coordX ex1Domain (n := ∞)).mdifferentiableAt (by simp)
  have hUmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (coordU ex1Domain) p :=
    (contMDiff_coordU ex1Domain (n := ∞)).mdifferentiableAt (by simp)
  let u2 : ex1Domain → ℝ := coordU ex1Domain ^ 2
  let subFn : ex1Domain → ℝ := u2 - coordX ex1Domain
  let numFn : ex1Domain → ℝ := coordX ex1Domain * subFn
  have hu2_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) u2 p := hUmd.pow 2
  have hsub_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) subFn p := hu2_md.sub hXmd
  have hnum_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) numFn p := hXmd.mul hsub_md
  have hU2X : partialX u2 p = 0 :=
    partialX_comp_coordU (U := ex1Domain) (p := p) (hasDerivAt_pow 2 (coordU ex1Domain p))
  have hU2U : partialU u2 p = 2 * coordU ex1Domain p := by
    have h : partialU u2 p = ((2 : ℕ) : ℝ) * coordU ex1Domain p ^ (2 - 1) :=
      partialU_comp_coordU (U := ex1Domain) (p := p) (hasDerivAt_pow 2 (coordU ex1Domain p))
    simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using h
  have hsubX : partialX subFn p = -1 := by
    rw [partialX_def, show subFn = u2 - coordX ex1Domain from rfl,
      dirDeriv_sub _ hu2_md hXmd, ← partialX_def, ← partialX_def, hU2X, partialX_coordX]
    ring
  have hsubU : partialU subFn p = 2 * coordU ex1Domain p := by
    rw [partialU_def, show subFn = u2 - coordX ex1Domain from rfl,
      dirDeriv_sub _ hu2_md hXmd, ← partialU_def, ← partialU_def, hU2U, partialU_coordX]
    ring
  have hnumX : partialX numFn p = coordU ex1Domain p ^ 2 - 2 * coordX ex1Domain p := by
    rw [partialX_def, show numFn = coordX ex1Domain * subFn from rfl,
      dirDeriv_mul _ hXmd hsub_md, ← partialX_def, ← partialX_def, partialX_coordX, hsubX]
    simp only [subFn, u2, Pi.sub_apply, Pi.pow_apply]
    ring
  have hnumU : partialU numFn p = 2 * coordX ex1Domain p * coordU ex1Domain p := by
    rw [partialU_def, show numFn = coordX ex1Domain * subFn from rfl,
      dirDeriv_mul _ hXmd hsub_md, ← partialU_def, ← partialU_def, partialU_coordX, hsubU]
    ring
  have hδX : partialX ex1Delta p =
      (coordU ex1Domain p ^ 2 - 2 * coordX ex1Domain p) / coordU ex1Domain p := by
    change partialX (fun q ↦ numFn q / coordU ex1Domain q) p = _
    rw [partialX_div hnum_md hUmd hu, hnumX, partialX_coordU]
    field_simp
    ring
  have hδU : partialU ex1Delta p =
      coordX ex1Domain p * (coordU ex1Domain p ^ 2 + coordX ex1Domain p) /
        coordU ex1Domain p ^ 2 := by
    change partialU (fun q ↦ numFn q / coordU ex1Domain q) p = _
    rw [partialU_div hnum_md hUmd hu, hnumU, partialU_coordU]
    simp only [numFn, subFn, u2, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    field_simp
    ring
  have hφU : partialU ex1Phi p = -(coordU ex1Domain p ^ 2)⁻¹ := by
    change partialU (fun q ↦ (coordU ex1Domain q)⁻¹) p = _
    rw [partialU_inv hUmd hu, partialU_coordU]
    ring
  rw [opS_apply, dirDerivA_eq, hδX, hδU, hφU, ex1Phi_apply, ex1Delta_apply]
  field_simp
  ring

/-- Example 4.1: $(\mathfrak{T} \circ \mathfrak{S})(\delta_1) = 0$. -/
theorem ex1_opT_opS_delta (p : ex1Domain) :
    opT ex1Domain ex1Phi (opS ex1Domain ex1Phi ex1Delta) p = 0 := by
  have hu : coordU ex1Domain p ≠ 0 := ex1_coordU_ne_zero p
  have hS : opS ex1Domain ex1Phi ex1Delta = coordU ex1Domain := funext ex1_opS_delta
  have hφU : partialU ex1Phi p = -(coordU ex1Domain p ^ 2)⁻¹ := by
    change partialU (fun q ↦ (coordU ex1Domain q)⁻¹) p = _
    rw [partialU_inv ((contMDiff_coordU ex1Domain (n := ∞)).mdifferentiableAt (by simp)) hu,
      partialU_coordU]
    ring
  rw [hS, opT_apply, dirDerivA_coordU, hφU, ex1Phi_apply]
  field_simp
  ring

/-- Example 4.1: $J_1$ is a non-trivial relative Jacobi field along $A$ on $\mathcal{S}_1$. -/
theorem ex1_isRelativeJacobiField_and_nonTrivial :
    let J := liftVecField contMDiff_ex1Phi ex1VecField
    IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA contMDiff_ex1Phi) J ∧
      ¬ IsTrivialJacobiField contMDiff_ex1Phi J := by
  intro J
  have hJframe : J = fun q : AssocSurface contMDiff_ex1Phi ↦
      coordX ex1Domain q.ofWithMetric • surfA contMDiff_ex1Phi q +
        ex1Delta q.ofWithMetric • surfPartialU contMDiff_ex1Phi q := by
    funext q
    change liftVecField contMDiff_ex1Phi ex1VecField q = _
    rw [show ex1VecField = fun p ↦ coordX ex1Domain p • assocVecField ex1Domain ex1Phi p +
        ex1Delta p • partialUVec ex1Domain p from funext ex1VecField_eq_frame,
      liftVecField_add, liftVecField_smul, liftVecField_smul, ← surfA_def, ← surfPartialU_def]
  have hJ : IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA contMDiff_ex1Phi) J := by
    rw [hJframe, isRelativeJacobiField_frame_iff_opT_opS contMDiff_ex1Phi
      (contMDiff_coordX ex1Domain) contMDiff_ex1Delta]
    refine ⟨fun p ↦ ?_, ex1_opT_opS_delta⟩
    have hAx : dirDerivA ex1Phi (coordX ex1Domain) = fun _ ↦ (1 : ℝ) :=
      funext (dirDerivA_coordX ex1Phi)
    rw [hAx, dirDerivA_const]
  have hnt : ¬ IsTrivialJacobiField contMDiff_ex1Phi J := by
    intro htriv
    have hδ0 := ((isTrivialJacobiField_frame_iff contMDiff_ex1Phi J).mp htriv).2
    let p₀ : ex1Domain := ⟨(1, 2), by change (2 : ℝ) ≠ 0; norm_num⟩
    have hval := hδ0 p₀
    rw [hJframe, frameDelta_frame] at hval
    simp [ex1Delta_apply, p₀] at hval
    norm_num at hval
  exact ⟨hJ, hnt⟩

/-- Example 4.1: Steps 2 and 3 give constant $F = A(x) = 1$ and $G = x - x = 0$, while
$I_1(x, u) = -x + \frac{1}{2} u^2$ satisfies $dI_1 = u(-\frac{1}{u}\,dx + du)$ and $\mu(x, u) = u$
is a global smooth integrating factor on $U_1$. -/
theorem ex1_mextDeriv_firstIntegral (p : ex1Domain) :
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) ex1FirstIntegral) p =
      coordU ex1Domain p • pfaffianForm ex1Domain ex1Phi p := by
  have hu : coordU ex1Domain p ≠ 0 := ex1_coordU_ne_zero p
  have hXmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (coordX ex1Domain) p :=
    (contMDiff_coordX ex1Domain (n := ∞)).mdifferentiableAt (by simp)
  let halfU2 : ex1Domain → ℝ := fun q ↦ coordU ex1Domain q ^ 2 / 2
  have hhalf_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) halfU2 p :=
    (((contMDiff_coordU ex1Domain (n := ∞)).pow 2).div_const 2).mdifferentiableAt (by simp)
  have hhalfX : partialX halfU2 p = 0 := by
    have hg : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (coordU ex1Domain p) (coordU ex1Domain p) := by
      simpa using ((hasDerivAt_pow 2 (coordU ex1Domain p)).div_const 2)
    simpa [halfU2, Function.comp_def] using partialX_comp_coordU (U := ex1Domain) (p := p) hg
  have hhalfU : partialU halfU2 p = coordU ex1Domain p := by
    have hg : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (coordU ex1Domain p) (coordU ex1Domain p) := by
      simpa using ((hasDerivAt_pow 2 (coordU ex1Domain p)).div_const 2)
    simpa [halfU2, Function.comp_def] using partialU_comp_coordU (U := ex1Domain) (p := p) hg
  have hIX : partialX ex1FirstIntegral p = -1 := by
    change partialX ((-coordX ex1Domain) + halfU2) p = -1
    rw [partialX_def, dirDeriv_add _ hXmd.neg hhalf_md,
      dirDeriv_neg, ← partialX_def, ← partialX_def, partialX_coordX, hhalfX]
    ring
  have hIU : partialU ex1FirstIntegral p = coordU ex1Domain p := by
    change partialU ((-coordX ex1Domain) + halfU2) p = _
    rw [partialU_def, dirDeriv_add _ hXmd.neg hhalf_md,
      dirDeriv_neg, ← partialU_def, ← partialU_def, partialU_coordX, hhalfU]
    ring
  rw [mextDeriv_ofFunction_eq_smul_pfaffian_iff, dirDerivA_eq, hIX, hIU, ex1Phi_apply]
  exact ⟨by field_simp; ring, rfl⟩

theorem ex1_isIntegratingFactor_coordU :
    IsIntegratingFactor ex1Domain ex1Phi (coordU ex1Domain) := by
  rw [isIntegratingFactor_def]
  exact ⟨contMDiff_coordU ex1Domain, ex1_coordU_ne_zero, ex1FirstIntegral,
    contMDiff_ex1FirstIntegral, ex1_mextDeriv_firstIntegral⟩

/-- Repaired general solution characterization for Example 4.1 (`\eqref{odeej1}`):
$-x + \frac{1}{2} u(x)^2 = C$. -/
theorem ex1_isODESolutionOn_iff {u : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hconn : IsPreconnected s) (hne : s.Nonempty) (huU : ∀ x, x ∈ s → (x, u x) ∈ ex1Domain)
    (hudiff : DifferentiableOn ℝ u s) :
    IsODESolutionOn ex1Domain ex1Phi u s ↔ ∃ C : ℝ, ∀ x ∈ s, -x + u x ^ 2 / 2 = C := by
  rw [isODESolutionOn_iff_exists_const_of_mextDeriv_eq contMDiff_ex1FirstIntegral
    ex1_coordU_ne_zero ex1_mextDeriv_firstIntegral hs hconn hne huU hudiff]
  simp [ex1FirstIntegral_apply, coordX_apply, coordU_apply]

/-- Example 4.1: Lie bracket $[J_1, A] = -\partial_x - \frac{u^2 + 1}{u}\partial_u$ and proof that
$J_1$ is not a Lie point symmetry of $u' = 1/u$. -/
theorem ex1_mlieBracket_and_not_isLieSymmetry :
    (∀ p : ex1Domain,
      VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) ex1VecField (assocVecField ex1Domain ex1Phi) p =
        vecFieldOfCoords (fun _ ↦ -1)
          (fun q ↦ -(coordU ex1Domain q ^ 2 + 1) / coordU ex1Domain q) p) ∧
    ¬ IsLieSymmetry ex1Domain ex1Phi ex1VecField := by
  have hbr : ∀ p : ex1Domain,
      VectorField.mlieBracket 𝓘(ℝ, ℝ × ℝ) ex1VecField (assocVecField ex1Domain ex1Phi) p =
        vecFieldOfCoords (fun _ ↦ -1)
          (fun q ↦ -(coordU ex1Domain q ^ 2 + 1) / coordU ex1Domain q) p := by
    intro p
    have hu : coordU ex1Domain p ≠ 0 := ex1_coordU_ne_zero p
    rw [show ex1VecField = fun q ↦ coordX ex1Domain q • assocVecField ex1Domain ex1Phi q +
        ex1Delta q • partialUVec ex1Domain q from funext ex1VecField_eq_frame,
      mlieBracket_frame_assocVecField contMDiff_ex1Phi (contMDiff_coordX ex1Domain)
        contMDiff_ex1Delta p, dirDerivA_coordX, ← opS_apply, ex1_opS_delta]
    apply tangentSpace_ext
    · simp
    · simp only [tangentCoords_sub, tangentCoords_smul, tangentCoords_assocVecField,
        tangentCoords_partialUVec, tangentCoords_vecFieldOfCoords, Prod.snd_sub, Prod.smul_snd,
        smul_eq_mul, ex1Phi_apply, mul_one]
      field_simp
      ring
  refine ⟨hbr, ?_⟩
  rw [isLieSymmetry_def]
  rintro ⟨ρ, hρ⟩
  let p₀ : ex1Domain := ⟨(1, 1), by change (1 : ℝ) ≠ 0; norm_num⟩
  have heq := hρ p₀
  rw [hbr p₀] at heq
  have h1 := congrArg (fun v ↦ (tangentCoords p₀ v).1) heq
  have h2 := congrArg (fun v ↦ (tangentCoords p₀ v).2) heq
  simp [p₀, ex1Phi_apply] at h1 h2
  linarith

/-- Example 4.1 erratum (`01_original.tex`, lines 448–450): the paper's $I_{\mathrm{paper}}(x, u)
= -x + u^2$ satisfies $A(I_{\mathrm{paper}}) = 1 \neq 0$ (hence is not a first integral),
$dI_{\mathrm{paper}} \neq u(-\frac{1}{u}\,dx + du)$, and the curve $u(x) = \sqrt{x}$ on
$(0, \infty)$ satisfies $-x + u(x)^2 = 0$ yet fails $u'(x) = 1/u(x)$ (whereas $u(x) = \sqrt{2x}$
solves $u'(x) = 1/u(x)$ and satisfies $-x + \frac{1}{2} u(x)^2 = 0$). -/
theorem ex1_erratum_counterexample :
    (∀ p : ex1Domain, dirDerivA ex1Phi ex1PaperFirstIntegral p = 1) ∧
    ¬ IsFirstIntegral ex1Domain ex1Phi ex1PaperFirstIntegral ∧
    (∀ x ∈ Ioi (0 : ℝ), (x, Real.sqrt x) ∈ ex1Domain ∧ -x + Real.sqrt x ^ 2 = 0) ∧
    ¬ IsODESolutionOn ex1Domain ex1Phi Real.sqrt (Ioi 0) ∧
    IsODESolutionOn ex1Domain ex1Phi (fun x ↦ Real.sqrt (2 * x)) (Ioi 0) := by
  have hA : ∀ p : ex1Domain, dirDerivA ex1Phi ex1PaperFirstIntegral p = 1 := by
    intro p
    have hu : coordU ex1Domain p ≠ 0 := ex1_coordU_ne_zero p
    have hXmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (coordX ex1Domain) p :=
      (contMDiff_coordX ex1Domain (n := ∞)).mdifferentiableAt (by simp)
    let u2 : ex1Domain → ℝ := coordU ex1Domain ^ 2
    have hu2_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) u2 p :=
      ((contMDiff_coordU ex1Domain (n := ∞)).mdifferentiableAt (by simp)).pow 2
    have hU2X : partialX u2 p = 0 :=
      partialX_comp_coordU (U := ex1Domain) (p := p) (hasDerivAt_pow 2 (coordU ex1Domain p))
    have hU2U : partialU u2 p = 2 * coordU ex1Domain p := by
      have h : partialU u2 p = ((2 : ℕ) : ℝ) * coordU ex1Domain p ^ (2 - 1) :=
        partialU_comp_coordU (U := ex1Domain) (p := p) (hasDerivAt_pow 2 (coordU ex1Domain p))
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using h
    have hIX : partialX ex1PaperFirstIntegral p = -1 := by
      change partialX ((-coordX ex1Domain) + u2) p = -1
      rw [partialX_def, dirDeriv_add _ hXmd.neg hu2_md, dirDeriv_neg,
        ← partialX_def, ← partialX_def, partialX_coordX, hU2X]
      ring
    have hIU : partialU ex1PaperFirstIntegral p = 2 * coordU ex1Domain p := by
      change partialU ((-coordX ex1Domain) + u2) p = _
      rw [partialU_def, dirDeriv_add _ hXmd.neg hu2_md, dirDeriv_neg,
        ← partialU_def, ← partialU_def, partialU_coordX, hU2U]
      ring
    rw [dirDerivA_eq, hIX, hIU, ex1Phi_apply]
    field_simp
    ring
  have hnotFI : ¬ IsFirstIntegral ex1Domain ex1Phi ex1PaperFirstIntegral := by
    intro hfi
    have h0 := ((isFirstIntegral_iff _ _ _).mp hfi).2 ⟨(0, 1), by change (1 : ℝ) ≠ 0; norm_num⟩
    rw [hA] at h0
    norm_num at h0
  have hlevel : ∀ x ∈ Ioi (0 : ℝ), (x, Real.sqrt x) ∈ ex1Domain ∧ -x + Real.sqrt x ^ 2 = 0 := by
    intro x hx
    have hx' : 0 < x := hx
    refine ⟨?_, by rw [Real.sq_sqrt hx'.le]; ring⟩
    change Real.sqrt x ≠ 0
    exact (Real.sqrt_pos.mpr hx').ne'
  have hnotSol : ¬ IsODESolutionOn ex1Domain ex1Phi Real.sqrt (Ioi 0) := by
    intro hsol
    obtain ⟨huU, hderiv⟩ := (isODESolutionOn_iff_of_isOpen isOpen_Ioi).mp hsol
    have h1 := hderiv 1 (by norm_num : (1 : ℝ) ∈ Ioi 0)
    have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt 1)) 1 := Real.hasDerivAt_sqrt one_ne_zero
    have heq := h1.unique hsq
    simp [ex1Phi_apply, coordU_apply] at heq
  have htrueSol : IsODESolutionOn ex1Domain ex1Phi (fun x ↦ Real.sqrt (2 * x)) (Ioi 0) := by
    rw [isODESolutionOn_iff_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · change Real.sqrt (2 * x) ≠ 0
      exact (Real.sqrt_pos.mpr (by linarith [mem_Ioi.mp hx])).ne'
    · have h2x : 2 * x ≠ 0 := by linarith [mem_Ioi.mp hx]
      have hd := (Real.hasDerivAt_sqrt h2x).comp x
        (by simpa using (hasDerivAt_id x).const_mul (2 : ℝ))
      refine hd.congr_deriv ?_
      have hpos : Real.sqrt (2 * x) ≠ 0 :=
        (Real.sqrt_pos.mpr (by linarith [mem_Ioi.mp hx])).ne'
      simp only [ex1Phi_apply, coordU_apply]
      field_simp
  exact ⟨hA, hnotFI, hlevel, hnotSol, htrueSol⟩

/-! ### Example 4.2: $u'(x) = e^x + \sqrt{2u e^x - e^{2x} - u^2 + 1}$ -/

private def ex2Radicand (x u : ℝ) : ℝ := 2 * u * Real.exp x - Real.exp (2 * x) - u ^ 2 + 1

private theorem ex2Radicand_eq (x u : ℝ) :
    ex2Radicand x u = 1 - (u - Real.exp x) ^ 2 := by
  unfold ex2Radicand
  have hexp2 : Real.exp (2 * x) = Real.exp x ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [hexp2]
  ring

/-- Open strip $U_2 = \{(x, u) \in \mathbb{R}^2 : 2u e^x - e^{2x} - u^2 + 1 > 0\}$ for
Example 4.2 (`\eqref{OdeKcte}`). -/
def ex2Domain : Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | 0 < 2 * p.2 * Real.exp p.1 - Real.exp (2 * p.1) - p.2 ^ 2 + 1},
    isOpen_lt continuous_const <|
      ((((continuous_const.mul continuous_snd).mul (Real.continuous_exp.comp continuous_fst)).sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).sub
        (continuous_snd.pow 2)).add continuous_const⟩

/-- Auxiliary variable $w(x, u) = u - e^x$ on $U_2$ (satisfying $|w| < 1$ on $U_2$). -/
def ex2Shift (p : ex2Domain) : ℝ := coordU ex2Domain p - Real.exp (coordX ex2Domain p)

/-- Square-root term $r(x, u) = \sqrt{2u e^x - e^{2x} - u^2 + 1}$ on $U_2$. -/
def ex2Root (p : ex2Domain) : ℝ :=
  Real.sqrt (2 * coordU ex2Domain p * Real.exp (coordX ex2Domain p) -
    Real.exp (2 * coordX ex2Domain p) - coordU ex2Domain p ^ 2 + 1)

/-- Right-hand side $\phi_2(x, u) = e^x + \sqrt{2u e^x - e^{2x} - u^2 + 1}$ of Example 4.2. -/
def ex2Phi (p : ex2Domain) : ℝ := Real.exp (coordX ex2Domain p) + ex2Root p

/-- First integral $I_2(x, u) = -\arcsin(e^x - u) - x$ of Example 4.2 (`01_original.tex:491`). -/
def ex2FirstIntegral (p : ex2Domain) : ℝ :=
  -Real.arcsin (Real.exp (coordX ex2Domain p) - coordU ex2Domain p) - coordX ex2Domain p

/-- Explicit primitive $K_2(x, u) = -\cos(I_2(x, u))$ of $\mu_2(-\phi_2\,dx + du)$ on $U_2$. -/
def ex2MuPrimitive (p : ex2Domain) : ℝ := -Real.cos (ex2FirstIntegral p)

/-- Integrating factor $\mu_2 = \mathfrak{S}(\cos x) = -\sin x + \frac{\cos x(u - e^x)}{\sqrt{
2u e^x - e^{2x} - u^2 + 1}}$ from Example 4.2 (`01_original.tex:483`). -/
def ex2Mu (p : ex2Domain) : ℝ :=
  -Real.sin (coordX ex2Domain p) + Real.cos (coordX ex2Domain p) * ex2Shift p / ex2Root p

@[simp]
theorem ex2Shift_apply (p : ex2Domain) :
    ex2Shift p = coordU ex2Domain p - Real.exp (coordX ex2Domain p) := by rfl

@[simp]
theorem ex2Phi_apply (p : ex2Domain) :
    ex2Phi p = Real.exp (coordX ex2Domain p) + ex2Root p := by rfl

@[simp]
theorem ex2FirstIntegral_apply (p : ex2Domain) :
    ex2FirstIntegral p =
      -Real.arcsin (Real.exp (coordX ex2Domain p) - coordU ex2Domain p) - coordX ex2Domain p := by
  rfl

@[simp]
theorem ex2Mu_apply (p : ex2Domain) :
    ex2Mu p =
      -Real.sin (coordX ex2Domain p) + Real.cos (coordX ex2Domain p) * ex2Shift p / ex2Root p := by
  rfl

theorem ex2Root_eq_sqrt_one_sub_sq (p : ex2Domain) :
    ex2Root p = Real.sqrt (1 - ex2Shift p ^ 2) := by
  unfold ex2Root
  rw [show 2 * coordU ex2Domain p * Real.exp (coordX ex2Domain p) -
      Real.exp (2 * coordX ex2Domain p) - coordU ex2Domain p ^ 2 + 1 =
      ex2Radicand (coordX ex2Domain p) (coordU ex2Domain p) from rfl, ex2Radicand_eq]
  rfl

theorem ex2_one_sub_shift_sq_pos (p : ex2Domain) : 0 < 1 - ex2Shift p ^ 2 := by
  have hp : 0 < ex2Radicand (coordX ex2Domain p) (coordU ex2Domain p) := by
    rw [ex2Radicand, coordX_apply, coordU_apply]
    exact p.2
  rwa [ex2Radicand_eq] at hp

theorem ex2Root_pos (p : ex2Domain) : 0 < ex2Root p := by
  rw [ex2Root_eq_sqrt_one_sub_sq]
  exact Real.sqrt_pos.mpr (ex2_one_sub_shift_sq_pos p)

theorem ex2Root_sq (p : ex2Domain) : ex2Root p ^ 2 = 1 - ex2Shift p ^ 2 := by
  rw [ex2Root_eq_sqrt_one_sub_sq, Real.sq_sqrt (ex2_one_sub_shift_sq_pos p).le]

theorem ex2Shift_abs_lt_one (p : ex2Domain) : |ex2Shift p| < 1 := by
  have h := ex2_one_sub_shift_sq_pos p
  have hsq : ex2Shift p ^ 2 < 1 := by linarith
  exact (sq_lt_one_iff_abs_lt_one _).mp hsq

theorem contMDiff_ex2Shift : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ ex2Shift :=
  (contMDiff_coordU ex2Domain).sub (Real.contDiff_exp.contMDiff.comp (contMDiff_coordX ex2Domain))

theorem contMDiff_ex2Root : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ ex2Root := by
  have heq : ex2Root = fun p : ex2Domain ↦ Real.sqrt (1 - ex2Shift p ^ 2) :=
    funext ex2Root_eq_sqrt_one_sub_sq
  rw [heq]
  have hrad : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : ex2Domain ↦ 1 - ex2Shift p ^ 2) :=
    contMDiff_const.sub (contMDiff_ex2Shift.pow 2)
  intro p
  have hsqrt : ContDiffAt ℝ ∞ Real.sqrt (1 - ex2Shift p ^ 2) :=
    (Real.contDiffAt_sqrt (ex2_one_sub_shift_sq_pos p).ne')
  exact hsqrt.contMDiffAt.comp p (hrad p)

theorem contMDiff_ex2Phi : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ ex2Phi :=
  (Real.contDiff_exp.contMDiff.comp (contMDiff_coordX ex2Domain)).add contMDiff_ex2Root

private theorem ex2_partialX_shift (p : ex2Domain) :
    partialX ex2Shift p = -Real.exp (coordX ex2Domain p) := by
  have hexpX : partialX (Real.exp ∘ coordX ex2Domain) p = Real.exp (coordX ex2Domain p) :=
    partialX_comp_coordX (Real.hasDerivAt_exp (coordX ex2Domain p))
  have hexp_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (Real.exp ∘ coordX ex2Domain) p :=
    (Real.contDiff_exp.contMDiff.comp (contMDiff_coordX ex2Domain (n := ∞))).mdifferentiableAt
      (by simp)
  have hUmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (coordU ex2Domain) p :=
    (contMDiff_coordU ex2Domain (n := ∞)).mdifferentiableAt (by simp)
  change partialX (coordU ex2Domain - Real.exp ∘ coordX ex2Domain) p = _
  rw [partialX_def, dirDeriv_sub _ hUmd hexp_md, ← partialX_def, ← partialX_def,
    partialX_coordU, hexpX]
  ring

private theorem ex2_partialU_shift (p : ex2Domain) : partialU ex2Shift p = 1 := by
  have hexpU : partialU (Real.exp ∘ coordX ex2Domain) p = 0 :=
    partialU_comp_coordX (Real.hasDerivAt_exp (coordX ex2Domain p))
  have hexp_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (Real.exp ∘ coordX ex2Domain) p :=
    (Real.contDiff_exp.contMDiff.comp (contMDiff_coordX ex2Domain (n := ∞))).mdifferentiableAt
      (by simp)
  have hUmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (coordU ex2Domain) p :=
    (contMDiff_coordU ex2Domain (n := ∞)).mdifferentiableAt (by simp)
  change partialU (coordU ex2Domain - Real.exp ∘ coordX ex2Domain) p = _
  rw [partialU_def, dirDeriv_sub _ hUmd hexp_md, ← partialU_def, ← partialU_def,
    partialU_coordU, hexpU]
  ring

private theorem ex2_hasDerivAt_sqrt_one_sub_sq (p : ex2Domain) :
    HasDerivAt (fun w : ℝ ↦ Real.sqrt (1 - w ^ 2)) (-ex2Shift p / ex2Root p) (ex2Shift p) := by
  have hrpos : 0 < 1 - ex2Shift p ^ 2 := ex2_one_sub_shift_sq_pos p
  have hinner : HasDerivAt (fun w : ℝ ↦ 1 - w ^ 2) (0 - 2 * ex2Shift p ^ (2 - 1)) (ex2Shift p) :=
    (hasDerivAt_const (ex2Shift p) (1 : ℝ)).sub (hasDerivAt_pow 2 (ex2Shift p))
  refine ((Real.hasDerivAt_sqrt hrpos.ne').comp (ex2Shift p) hinner).congr_deriv ?_
  rw [ex2Root_eq_sqrt_one_sub_sq]
  have hne : Real.sqrt (1 - ex2Shift p ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
  field_simp
  ring

private theorem ex2_partialX_root (p : ex2Domain) :
    partialX ex2Root p = ex2Shift p * Real.exp (coordX ex2Domain p) / ex2Root p := by
  have hcomp : ex2Root = (fun w : ℝ ↦ Real.sqrt (1 - w ^ 2)) ∘ ex2Shift :=
    funext ex2Root_eq_sqrt_one_sub_sq
  have h := partialX_comp_real (contMDiff_ex2Shift.mdifferentiableAt (by simp))
    (ex2_hasDerivAt_sqrt_one_sub_sq p)
  rw [← hcomp, ex2_partialX_shift] at h
  rw [h]
  ring

private theorem ex2_partialU_root (p : ex2Domain) :
    partialU ex2Root p = -ex2Shift p / ex2Root p := by
  have hcomp : ex2Root = (fun w : ℝ ↦ Real.sqrt (1 - w ^ 2)) ∘ ex2Shift :=
    funext ex2Root_eq_sqrt_one_sub_sq
  have h := partialU_comp_real (contMDiff_ex2Shift.mdifferentiableAt (by simp))
    (ex2_hasDerivAt_sqrt_one_sub_sq p)
  rw [← hcomp, ex2_partialU_shift, mul_one] at h
  exact h

/-- Example 4.2: $\partial_u \phi_2 = -\frac{u - e^x}{\sqrt{2u e^x - e^{2x} - u^2 + 1}}$ and
$A(\phi_2) = 2e^x - u$. -/
theorem ex2_partialU_phi (p : ex2Domain) :
    partialU ex2Phi p = -ex2Shift p / ex2Root p := by
  have hexpU : partialU (Real.exp ∘ coordX ex2Domain) p = 0 :=
    partialU_comp_coordX (Real.hasDerivAt_exp (coordX ex2Domain p))
  have hexp_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (Real.exp ∘ coordX ex2Domain) p :=
    (Real.contDiff_exp.contMDiff.comp (contMDiff_coordX ex2Domain (n := ∞))).mdifferentiableAt
      (by simp)
  change partialU ((Real.exp ∘ coordX ex2Domain) + ex2Root) p = _
  rw [partialU_def, dirDeriv_add _ hexp_md (contMDiff_ex2Root.mdifferentiableAt (by simp)),
    ← partialU_def, ← partialU_def, hexpU, ex2_partialU_root, zero_add]

theorem ex2_dirDerivA_phi (p : ex2Domain) :
    dirDerivA ex2Phi ex2Phi p = 2 * Real.exp (coordX ex2Domain p) - coordU ex2Domain p := by
  have hr : ex2Root p ≠ 0 := (ex2Root_pos p).ne'
  have hexpX : partialX (Real.exp ∘ coordX ex2Domain) p = Real.exp (coordX ex2Domain p) :=
    partialX_comp_coordX (Real.hasDerivAt_exp (coordX ex2Domain p))
  have hexp_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (Real.exp ∘ coordX ex2Domain) p :=
    (Real.contDiff_exp.contMDiff.comp (contMDiff_coordX ex2Domain (n := ∞))).mdifferentiableAt
      (by simp)
  have hφX : partialX ex2Phi p =
      Real.exp (coordX ex2Domain p) + ex2Shift p * Real.exp (coordX ex2Domain p) / ex2Root p := by
    change partialX ((Real.exp ∘ coordX ex2Domain) + ex2Root) p = _
    rw [partialX_def, dirDeriv_add _ hexp_md (contMDiff_ex2Root.mdifferentiableAt (by simp)),
      ← partialX_def, ← partialX_def, hexpX, ex2_partialX_root]
  rw [dirDerivA_eq, hφX, ex2_partialU_phi, ex2Phi_apply, ex2Shift_apply]
  field_simp
  ring

/-- Example 4.2: constant Gaussian curvature $\mathcal{K} = -\partial_u(A(\phi_2)) = 1$. -/
theorem ex2_curvature_coords (p : ex2Domain) : -partialU (dirDerivA ex2Phi ex2Phi) p = 1 := by
  let f : ex2Domain → ℝ := fun q ↦ 2 * Real.exp (coordX ex2Domain q)
  have hA : dirDerivA ex2Phi ex2Phi = f - coordU ex2Domain := funext ex2_dirDerivA_phi
  have hf_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) f p :=
    (contMDiff_const.mul (Real.contDiff_exp.contMDiff.comp
      (contMDiff_coordX ex2Domain (n := ∞)))).mdifferentiableAt (by simp)
  have h2expU : partialU f p = 0 := by
    simpa [f, Function.comp_def] using
      partialU_comp_coordX (U := ex2Domain) (p := p)
        ((Real.hasDerivAt_exp (coordX ex2Domain p)).const_mul 2)
  rw [hA, partialU_def, dirDeriv_sub _ hf_md
      ((contMDiff_coordU ex2Domain (n := ∞)).mdifferentiableAt (by simp)),
    ← partialU_def, ← partialU_def, h2expU, partialU_coordU]
  ring

theorem ex2_gaussianCurvature (q : AssocSurface contMDiff_ex2Phi) :
    TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface contMDiff_ex2Phi) q = 1 := by
  rw [gaussianCurvature_assocSurface contMDiff_ex2Phi, ex2_curvature_coords]

/-- Example 4.2: $J_2 = \cos(x)\partial_u$ is a non-trivial relative Jacobi field along $A$,
and is not a Lie point symmetry of `\eqref{OdeKcte}`. -/
theorem ex2_jacobiField_and_not_isLieSymmetry :
    let J : ∀ q : AssocSurface contMDiff_ex2Phi, TangentSpace 𝓘(ℝ, ℝ × ℝ) q :=
      fun q ↦ Real.cos (coordX ex2Domain q.ofWithMetric) • surfPartialU contMDiff_ex2Phi q
    let JU : ∀ p : ex2Domain, TangentSpace 𝓘(ℝ, ℝ × ℝ) p :=
      fun p ↦ Real.cos (coordX ex2Domain p) • partialUVec ex2Domain p
    IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA contMDiff_ex2Phi) J ∧
    ¬ IsTrivialJacobiField contMDiff_ex2Phi J ∧
    ¬ IsLieSymmetry ex2Domain ex2Phi JU := by
  intro J JU
  have hJ : IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA contMDiff_ex2Phi) J := by
    rw [constCurv_jacobiField_iff contMDiff_ex2Phi ex2_gaussianCurvature Real.contDiff_cos]
    intro p
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h1 : deriv Real.cos = fun x ↦ -Real.sin x := funext fun x ↦ (Real.hasDerivAt_cos x).deriv
    have h2 : deriv (fun x ↦ -Real.sin x) (coordX ex2Domain p) = -Real.cos (coordX ex2Domain p) :=
      (Real.hasDerivAt_sin (coordX ex2Domain p)).neg.deriv
    rw [h1, h2]
    ring
  have hnt : ¬ IsTrivialJacobiField contMDiff_ex2Phi J := by
    intro htriv
    have hδ0 := ((isTrivialJacobiField_frame_iff contMDiff_ex2Phi J).mp htriv).2
    let p₀ : ex2Domain := ⟨(0, 1), by
      change 0 < ex2Radicand 0 1
      rw [ex2Radicand_eq]; norm_num⟩
    have hval := hδ0 p₀
    simp only [J, frameDelta_apply, inner_smul_left, RCLike.conj_to_real,
      inner_surfPartialU_self, mul_one, coordX_apply, p₀, Real.cos_zero] at hval
    norm_num at hval
  have hnotSym : ¬ IsLieSymmetry ex2Domain ex2Phi JU := by
    rw [isLieSymmetry_def]
    rintro ⟨ρ, hρ⟩
    have hJUeq : JU = fun p : ex2Domain ↦
        (0 : ℝ) • assocVecField ex2Domain ex2Phi p +
          (Real.cos ∘ coordX ex2Domain) p • partialUVec ex2Domain p := by
      funext p; simp [JU]
    let p₀ : ex2Domain := ⟨(Real.pi / 2, Real.exp (Real.pi / 2)), by
      change 0 < ex2Radicand (Real.pi / 2) (Real.exp (Real.pi / 2))
      rw [ex2Radicand_eq]; norm_num⟩
    have heq := hρ p₀
    rw [hJUeq, mlieBracket_frame_assocVecField contMDiff_ex2Phi contMDiff_const
      (Real.contDiff_cos.contMDiff.comp (contMDiff_coordX ex2Domain)) p₀, dirDerivA_const,
      ← opS_apply] at heq
    have h1 := congrArg (fun v ↦ (tangentCoords p₀ v).1) heq
    have h2 := congrArg (fun v ↦ (tangentCoords p₀ v).2) heq
    simp only [tangentCoords_sub, tangentCoords_smul, tangentCoords_assocVecField,
      tangentCoords_partialUVec, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, neg_zero, zero_mul, mul_zero, sub_zero, mul_one, zero_sub] at h1 h2
    have hρ0 : ρ p₀ = 0 := h1.symm
    rw [hρ0, zero_mul] at h2
    have hSp₀ : opS ex2Domain ex2Phi (Real.cos ∘ coordX ex2Domain) p₀ = -1 := by
      rw [opS_apply, dirDerivA_comp_coordX ex2Phi
        (Real.hasDerivAt_cos (coordX ex2Domain p₀)).differentiableAt,
        (Real.hasDerivAt_cos (coordX ex2Domain p₀)).deriv, Function.comp_apply]
      simp [p₀, Real.sin_pi_div_two, Real.cos_pi_div_two]
    change -opS ex2Domain ex2Phi (Real.cos ∘ coordX ex2Domain) p₀ = 0 at h2
    rw [hSp₀] at h2
    norm_num at h2
  exact ⟨hJ, hnt, hnotSym⟩

/-- Example 4.2: $\mathfrak{S}(\cos x) = -\sin x + \frac{\cos x(u - e^x)}{\sqrt{2u e^x - e^{2x}
- u^2 + 1}} = \mu_2$. -/
theorem ex2_opS_cos (p : ex2Domain) :
    opS ex2Domain ex2Phi (Real.cos ∘ coordX ex2Domain) p = ex2Mu p := by
  rw [opS_apply, dirDerivA_comp_coordX ex2Phi
    (Real.hasDerivAt_cos (coordX ex2Domain p)).differentiableAt,
    (Real.hasDerivAt_cos (coordX ex2Domain p)).deriv, ex2_partialU_phi, Function.comp_apply,
    ex2Mu_apply]
  ring

theorem contMDiff_ex2FirstIntegral : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ ex2FirstIntegral := by
  have heq : ex2FirstIntegral =
      fun p : ex2Domain ↦ Real.arcsin (ex2Shift p) - coordX ex2Domain p := by
    funext p
    rw [ex2FirstIntegral_apply, ex2Shift_apply, ← neg_sub (coordU ex2Domain p), Real.arcsin_neg,
      neg_neg]
  rw [heq]
  have harcsin : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Real.arcsin ∘ ex2Shift) := by
    intro p
    have habs := ex2Shift_abs_lt_one p
    have hlt : ex2Shift p ≠ -1 ∧ ex2Shift p ≠ 1 := by
      rw [abs_lt] at habs
      exact ⟨by linarith, by linarith⟩
    exact (Real.contDiffAt_arcsin hlt.1 hlt.2).contMDiffAt.comp p (contMDiff_ex2Shift p)
  exact harcsin.sub (contMDiff_coordX ex2Domain)

theorem contMDiff_ex2MuPrimitive : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ ex2MuPrimitive :=
  (Real.contDiff_cos.contMDiff.comp contMDiff_ex2FirstIntegral).neg

/-- Example 4.2: $I_2(x, u) = -\arcsin(e^x - u) - x$ satisfies
$dI_2 = (2u e^x - e^{2x} - u^2 + 1)^{-1/2}(-\phi_2\,dx + du)$ and is a smooth first integral of
`\eqref{OdeKcte}` on all of $U_2$. -/
theorem ex2_mextDeriv_firstIntegral (p : ex2Domain) :
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) ex2FirstIntegral) p =
      (ex2Root p)⁻¹ • pfaffianForm ex2Domain ex2Phi p := by
  have hrpos : 0 < ex2Root p := ex2Root_pos p
  have hrne : ex2Root p ≠ 0 := hrpos.ne'
  have habs := ex2Shift_abs_lt_one p
  have hlt : ex2Shift p ≠ -1 ∧ ex2Shift p ≠ 1 := by
    rw [abs_lt] at habs; exact ⟨by linarith, by linarith⟩
  have heq : ex2FirstIntegral = (Real.arcsin ∘ ex2Shift) - coordX ex2Domain := by
    funext q
    change -Real.arcsin (Real.exp (coordX ex2Domain q) - coordU ex2Domain q) - coordX ex2Domain q =
      Real.arcsin (coordU ex2Domain q - Real.exp (coordX ex2Domain q)) - coordX ex2Domain q
    rw [← neg_sub (coordU ex2Domain q), Real.arcsin_neg, neg_neg]
  have hasin : HasDerivAt Real.arcsin (ex2Root p)⁻¹ (ex2Shift p) := by
    simpa [ex2Root_eq_sqrt_one_sub_sq, one_div] using Real.hasDerivAt_arcsin hlt.1 hlt.2
  have harc_md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (Real.arcsin ∘ ex2Shift) p :=
    hasin.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp p
      (contMDiff_ex2Shift.mdifferentiableAt (by simp))
  have hXmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (coordX ex2Domain) p :=
    (contMDiff_coordX ex2Domain (n := ∞)).mdifferentiableAt (by simp)
  have hIX : partialX ex2FirstIntegral p =
      -Real.exp (coordX ex2Domain p) / ex2Root p - 1 := by
    rw [heq, partialX_def, dirDeriv_sub _ harc_md hXmd, ← partialX_def, ← partialX_def,
      partialX_comp_real (contMDiff_ex2Shift.mdifferentiableAt (by simp)) hasin,
      ex2_partialX_shift, partialX_coordX]
    ring
  have hIU : partialU ex2FirstIntegral p = (ex2Root p)⁻¹ := by
    rw [heq, partialU_def, dirDeriv_sub _ harc_md hXmd, ← partialU_def, ← partialU_def,
      partialU_comp_real (contMDiff_ex2Shift.mdifferentiableAt (by simp)) hasin,
      ex2_partialU_shift, partialU_coordX]
    ring
  rw [mextDeriv_ofFunction_eq_smul_pfaffian_iff (μ := fun q ↦ (ex2Root q)⁻¹),
    dirDerivA_eq, hIX, hIU, ex2Phi_apply]
  exact ⟨by field_simp; ring, rfl⟩

theorem ex2_isFirstIntegral : IsFirstIntegral ex2Domain ex2Phi ex2FirstIntegral := by
  rw [isFirstIntegral_iff]
  exact ⟨contMDiff_ex2FirstIntegral, fun p ↦
    ((mextDeriv_ofFunction_eq_smul_pfaffian_iff (μ := fun q ↦ (ex2Root q)⁻¹)).mp
      (ex2_mextDeriv_firstIntegral p)).1⟩

/-- Example 4.2: the integrating factor $\mu_2 = \mathfrak{S}(\cos x)$ satisfies
$d(-\cos(I_2)) = \mu_2(-\phi_2\,dx + du)$ everywhere on $U_2$, and hence is a global smooth
integrating factor on the open locus $U_2' = \{(x, u) \in U_2 : \mu_2(x, u) \neq 0\}$. -/
theorem ex2_mextDeriv_muPrimitive (p : ex2Domain) :
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) ex2MuPrimitive) p =
      ex2Mu p • pfaffianForm ex2Domain ex2Phi p := by
  have hrne : ex2Root p ≠ 0 := (ex2Root_pos p).ne'
  have hdg : HasDerivAt (fun t : ℝ ↦ -Real.cos t) (Real.sin (ex2FirstIntegral p))
      (ex2FirstIntegral p) :=
    (Real.hasDerivAt_cos (ex2FirstIntegral p)).neg.congr_deriv (neg_neg _)
  have hI_d := (mextDeriv_ofFunction_eq_smul_pfaffian_iff (μ := fun q ↦ (ex2Root q)⁻¹)).mp
    (ex2_mextDeriv_firstIntegral p)
  have hsin : Real.sin (ex2FirstIntegral p) =
      ex2Shift p * Real.cos (coordX ex2Domain p) - ex2Root p * Real.sin (coordX ex2Domain p) := by
    have hIeq : ex2FirstIntegral p = Real.arcsin (ex2Shift p) - coordX ex2Domain p := by
      rw [ex2FirstIntegral_apply, ex2Shift_apply, ← neg_sub (coordU ex2Domain p), Real.arcsin_neg,
        neg_neg]
    rw [hIeq, Real.sin_sub, Real.sin_arcsin, Real.cos_arcsin, ← ex2Root_eq_sqrt_one_sub_sq]
    · have habs := ex2Shift_abs_lt_one p
      exact (abs_lt.mp habs).1.le
    · have habs := ex2Shift_abs_lt_one p
      exact (abs_lt.mp habs).2.le
  rw [mextDeriv_ofFunction_eq_smul_pfaffian_iff]
  have hA : dirDerivA ex2Phi ex2MuPrimitive p = 0 := by
    rw [dirDerivA_def]
    change dirDeriv (assocVecField ex2Domain ex2Phi)
      ((fun t ↦ -Real.cos t) ∘ ex2FirstIntegral) p = 0
    rw [dirDeriv_comp_real _ (contMDiff_ex2FirstIntegral.mdifferentiableAt (by simp)) hdg,
      ← dirDerivA_def, hI_d.1, mul_zero]
  have hU : partialU ex2MuPrimitive p = ex2Mu p := by
    change partialU ((fun t ↦ -Real.cos t) ∘ ex2FirstIntegral) p = ex2Mu p
    rw [partialU_comp_real (contMDiff_ex2FirstIntegral.mdifferentiableAt (by simp)) hdg,
      hI_d.2, hsin, ex2Mu_apply]
    field_simp
    ring
  exact ⟨hA, hU⟩

/-- Example 4.2: explicit local general solution $u(x) = e^x + \sin(x + C)$ on any open interval
$s \subseteq \mathbb{R}$ where $\cos(x + C) > 0$, together with the converse characterization on
any nonempty preconnected open set $s$ for solutions lying in $U_2$. -/
theorem ex2_explicit_solution (C : ℝ) {s : Set ℝ} (hs : IsOpen s)
    (hcos : ∀ x ∈ s, 0 < Real.cos (x + C)) :
    IsODESolutionOn ex2Domain ex2Phi (fun x ↦ Real.exp x + Real.sin (x + C)) s := by
  rw [isODESolutionOn_iff_of_isOpen hs]
  have huU : ∀ x, x ∈ s → (x, Real.exp x + Real.sin (x + C)) ∈ ex2Domain := by
    intro x hx
    change 0 < ex2Radicand x (Real.exp x + Real.sin (x + C))
    have htrig : 1 - Real.sin (x + C) ^ 2 = Real.cos (x + C) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (x + C)]
    rw [ex2Radicand_eq, show Real.exp x + Real.sin (x + C) - Real.exp x = Real.sin (x + C) by ring,
      htrig]
    exact sq_pos_of_pos (hcos x hx)
  refine ⟨huU, fun x hx ↦ ?_⟩
  have hsin : HasDerivAt (fun t ↦ Real.sin (t + C)) (Real.cos (x + C)) x := by
    have h := (Real.hasDerivAt_sin (x + C)).comp x ((hasDerivAt_id x).add_const C)
    exact h.congr_deriv (mul_one _)
  have hd : HasDerivAt (fun t ↦ Real.exp t + Real.sin (t + C))
      (Real.exp x + Real.cos (x + C)) x :=
    (Real.hasDerivAt_exp x).add hsin
  refine hd.congr_deriv ?_
  rw [ex2Phi_apply, ex2Root_eq_sqrt_one_sub_sq, ex2Shift_apply, coordX_apply, coordU_apply]
  dsimp only
  have htrig : 1 - Real.sin (x + C) ^ 2 = Real.cos (x + C) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x + C)]
  rw [show Real.exp x + Real.sin (x + C) - Real.exp x = Real.sin (x + C) by ring,
    htrig, Real.sqrt_sq (hcos x hx).le]

theorem ex2_isODESolutionOn_imp_explicit {u : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hconn : IsPreconnected s) (hne : s.Nonempty) (huU : ∀ x, x ∈ s → (x, u x) ∈ ex2Domain)
    (hudiff : DifferentiableOn ℝ u s) (hsol : IsODESolutionOn ex2Domain ex2Phi u s) :
    ∃ C : ℝ, ∀ x ∈ s, u x = Real.exp x + Real.sin (x + C) ∧ 0 < Real.cos (x + C) := by
  have hC := (isODESolutionOn_iff_exists_const_of_mextDeriv_eq contMDiff_ex2FirstIntegral
    (fun p ↦ inv_ne_zero (ex2Root_pos p).ne') ex2_mextDeriv_firstIntegral
    hs hconn hne huU hudiff).mp hsol
  obtain ⟨C, hC⟩ := hC
  refine ⟨C, fun x hx ↦ ?_⟩
  let p : ex2Domain := ⟨(x, u x), huU x hx⟩
  have hI := hC x hx
  have hIeq : Real.arcsin (ex2Shift p) - x = C := by
    have h1 := hI
    rw [ex2FirstIntegral_apply, coordX_apply, coordU_apply] at h1
    dsimp only [p] at h1
    rw [ex2Shift_apply, coordX_apply, coordU_apply]
    dsimp only [p]
    rw [← neg_sub (u x), Real.arcsin_neg, neg_neg] at h1
    exact h1
  have harg : x + C = Real.arcsin (ex2Shift p) := by linarith
  have habs := ex2Shift_abs_lt_one p
  have hu_eq : u x = Real.exp x + Real.sin (x + C) := by
    rw [harg, Real.sin_arcsin (abs_lt.mp habs).1.le (abs_lt.mp habs).2.le, ex2Shift_apply,
      coordX_apply, coordU_apply]
    dsimp only [p]
    ring
  have hcos_pos : 0 < Real.cos (x + C) := by
    rw [harg, Real.cos_arcsin, ← ex2Root_eq_sqrt_one_sub_sq]
    exact ex2Root_pos p
  exact ⟨hu_eq, hcos_pos⟩

/-! ### Example 4.3: $u'(x) = q(x) u + p(x)$ -/

/-- Right-hand side $\phi_3(x, u) = q(x) u + p(x)$ of the linear first-order ODE `\eqref{odelineal}`
on $U = \mathbb{R}^2$. -/
def ex3Phi (p q : ℝ → ℝ) (z : (⊤ : Opens (ℝ × ℝ))) : ℝ :=
  q (coordX ⊤ z) * coordU ⊤ z + p (coordX ⊤ z)

/-- First integral $I_3(x, u) = -P(x) + u e^{-Q(x)}$ for the linear ODE `\eqref{odelineal}`. -/
def ex3FirstIntegral (P Q : ℝ → ℝ) (z : (⊤ : Opens (ℝ × ℝ))) : ℝ :=
  -P (coordX ⊤ z) + coordU ⊤ z * Real.exp (-Q (coordX ⊤ z))

@[simp]
theorem ex3Phi_apply (p q : ℝ → ℝ) (z : (⊤ : Opens (ℝ × ℝ))) :
    ex3Phi p q z = q (coordX ⊤ z) * coordU ⊤ z + p (coordX ⊤ z) := by rfl

@[simp]
theorem ex3FirstIntegral_apply (P Q : ℝ → ℝ) (z : (⊤ : Opens (ℝ × ℝ))) :
    ex3FirstIntegral P Q z = -P (coordX ⊤ z) + coordU ⊤ z * Real.exp (-Q (coordX ⊤ z)) := by rfl

theorem contMDiff_ex3Phi {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (ex3Phi p q) :=
  ((hq.contMDiff.comp (contMDiff_coordX ⊤)).mul (contMDiff_coordU ⊤)).add
    (hp.contMDiff.comp (contMDiff_coordX ⊤))

theorem contMDiff_ex3FirstIntegral {P Q : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (ex3FirstIntegral P Q) :=
  (hP.contMDiff.comp (contMDiff_coordX ⊤)).neg.add
    ((contMDiff_coordU ⊤).mul (Real.contDiff_exp.contMDiff.comp
      ((hQ.contMDiff.comp (contMDiff_coordX ⊤)).neg)))

/-- Example 4.3: $\partial_u \phi_3(x, u) = q(x)$ and Gaussian curvature
$\mathcal{K}(x, u) = -\partial_u(A(\phi_3)) = -q'(x) - q(x)^2$. -/
theorem ex3_partialU_phi {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (z : (⊤ : Opens (ℝ × ℝ))) :
    partialU (ex3Phi p q) z = q (coordX ⊤ z) := by
  have hqX : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (q ∘ coordX ⊤) z :=
    (hq.contMDiff.comp (contMDiff_coordX ⊤)).mdifferentiableAt (by simp)
  have hpX : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (p ∘ coordX ⊤) z :=
    (hp.contMDiff.comp (contMDiff_coordX ⊤)).mdifferentiableAt (by simp)
  have hU : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (coordU ⊤) z :=
    (contMDiff_coordU ⊤ (n := ∞)).mdifferentiableAt (by simp)
  have hqU : partialU (q ∘ coordX ⊤) z = 0 :=
    partialU_comp_coordX (hq.differentiable (by simp) (coordX ⊤ z)).hasDerivAt
  have hpU : partialU (p ∘ coordX ⊤) z = 0 :=
    partialU_comp_coordX (hp.differentiable (by simp) (coordX ⊤ z)).hasDerivAt
  change partialU ((q ∘ coordX ⊤) * coordU ⊤ + (p ∘ coordX ⊤)) z = _
  rw [partialU_def, dirDeriv_add _ (hqX.mul hU) hpX, dirDeriv_mul _ hqX hU,
    ← partialU_def, ← partialU_def, ← partialU_def, hqU, hpU, partialU_coordU]
  simp only [Function.comp_apply]
  ring

theorem ex3_curvature_coords {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (z : (⊤ : Opens (ℝ × ℝ))) :
    -partialU (dirDerivA (ex3Phi p q) (ex3Phi p q)) z =
      -deriv q (coordX ⊤ z) - q (coordX ⊤ z) ^ 2 := by
  have hA : dirDerivA (ex3Phi p q) (ex3Phi p q) =
      (fun w : (⊤ : Opens (ℝ × ℝ)) ↦
        (deriv q (coordX ⊤ w) + q (coordX ⊤ w) ^ 2) * coordU ⊤ w +
          (deriv p (coordX ⊤ w) + q (coordX ⊤ w) * p (coordX ⊤ w))) := by
    funext w
    have hqX : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (q ∘ coordX ⊤) w :=
      (hq.contMDiff.comp (contMDiff_coordX ⊤)).mdifferentiableAt (by simp)
    have hpX : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (p ∘ coordX ⊤) w :=
      (hp.contMDiff.comp (contMDiff_coordX ⊤)).mdifferentiableAt (by simp)
    have hU : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (coordU ⊤) w :=
      (contMDiff_coordU ⊤ (n := ∞)).mdifferentiableAt (by simp)
    have hqx : partialX (q ∘ coordX ⊤) w = deriv q (coordX ⊤ w) :=
      partialX_comp_coordX (hq.differentiable (by simp) (coordX ⊤ w)).hasDerivAt
    have hpx : partialX (p ∘ coordX ⊤) w = deriv p (coordX ⊤ w) :=
      partialX_comp_coordX (hp.differentiable (by simp) (coordX ⊤ w)).hasDerivAt
    have hφX : partialX (ex3Phi p q) w =
        deriv q (coordX ⊤ w) * coordU ⊤ w + deriv p (coordX ⊤ w) := by
      change partialX ((q ∘ coordX ⊤) * coordU ⊤ + (p ∘ coordX ⊤)) w = _
      rw [partialX_def, dirDeriv_add _ (hqX.mul hU) hpX, dirDeriv_mul _ hqX hU,
        ← partialX_def, ← partialX_def, ← partialX_def, hqx, hpx, partialX_coordU]
      ring
    rw [dirDerivA_eq, hφX, ex3_partialU_phi hp hq, ex3Phi_apply]
    ring
  let f₁ : ℝ → ℝ := fun x ↦ deriv q x + q x ^ 2
  let f₂ : ℝ → ℝ := fun x ↦ deriv p x + q x * p x
  have hf₁ : ContDiff ℝ ∞ f₁ :=
    (contDiff_infty_iff_deriv.mp hq).2.add (hq.pow 2)
  have hf₂ : ContDiff ℝ ∞ f₂ :=
    (contDiff_infty_iff_deriv.mp hp).2.add (hq.mul hp)
  have hf₁U : partialU (f₁ ∘ coordX ⊤) z = 0 :=
    partialU_comp_coordX (hf₁.differentiable (by simp) (coordX ⊤ z)).hasDerivAt
  have hf₂U : partialU (f₂ ∘ coordX ⊤) z = 0 :=
    partialU_comp_coordX (hf₂.differentiable (by simp) (coordX ⊤ z)).hasDerivAt
  have hf₁md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (f₁ ∘ coordX ⊤) z :=
    (hf₁.contMDiff.comp (contMDiff_coordX ⊤)).mdifferentiableAt (by simp)
  have hf₂md : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (f₂ ∘ coordX ⊤) z :=
    (hf₂.contMDiff.comp (contMDiff_coordX ⊤)).mdifferentiableAt (by simp)
  have hUmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (coordU ⊤) z :=
    (contMDiff_coordU ⊤ (n := ∞)).mdifferentiableAt (by simp)
  rw [hA]
  change -partialU ((f₁ ∘ coordX ⊤) * coordU ⊤ + (f₂ ∘ coordX ⊤)) z = _
  rw [partialU_def, dirDeriv_add _ (hf₁md.mul hUmd) hf₂md, dirDeriv_mul _ hf₁md hUmd,
    ← partialU_def, ← partialU_def, ← partialU_def, hf₁U, hf₂U, partialU_coordU]
  simp only [f₁, Function.comp_apply]
  ring

theorem ex3_gaussianCurvature {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (w : AssocSurface (contMDiff_ex3Phi hp hq)) :
    TauCeti.Manifold.gaussianCurvature 𝓘(ℝ, ℝ × ℝ) (AssocSurface (contMDiff_ex3Phi hp hq)) w =
      -deriv q (coordX ⊤ w.ofWithMetric) - q (coordX ⊤ w.ofWithMetric) ^ 2 := by
  rw [gaussianCurvature_assocSurface (contMDiff_ex3Phi hp hq), ex3_curvature_coords hp hq]

/-- Example 4.3: for $Q' = q$ and $H' = e^{-2Q}$, every choice $\delta(x) = (A_1 H(x) + A_2)
e^{Q(x)}$ yields a relative Jacobi field $J = \delta(x)\partial_u$ orthogonal to $A$, and
conversely every smooth relative Jacobi field of the form $\delta(x)\partial_u$ arises in this
way. -/
theorem ex3_jacobiField_iff {p q Q H δ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hQ : ∀ x, HasDerivAt Q (q x) x) (hH : ∀ x, HasDerivAt H (Real.exp (-2 * Q x)) x)
    (hδ : ContDiff ℝ ∞ δ) :
    IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA (contMDiff_ex3Phi hp hq))
      (fun w : AssocSurface (contMDiff_ex3Phi hp hq) ↦
        δ (coordX ⊤ w.ofWithMetric) • surfPartialU (contMDiff_ex3Phi hp hq) w) ↔
    ∃ A₁ A₂ : ℝ, ∀ x : ℝ, δ x = (A₁ * H x + A₂) * Real.exp (Q x) := by
  rw [schrodingerReduction_jacobiField_iff_coords (contMDiff_ex3Phi hp hq)
    (k := fun x ↦ -deriv q x - q x ^ 2) (ex3_curvature_coords hp hq) hδ]
  have hiff := schrodingerLinearODE_iff_contDiffOn isOpen_univ isPreconnected_univ (δ := δ)
    (hq.of_le (by simp)).contDiffOn (fun x _ ↦ hQ x) (fun x _ ↦ hH x)
  have hC2 : ContDiffOn ℝ 2 δ univ := (hδ.of_le (by simp)).contDiffOn
  constructor
  · intro h
    obtain ⟨A₁, A₂, hEq⟩ := hiff.mp ⟨hC2, fun x _ ↦ by
      have hz := h ⟨(x, 0), trivial⟩
      rw [coordX_apply] at hz
      dsimp only at hz
      linarith⟩
    exact ⟨A₁, A₂, fun x ↦ hEq x (mem_univ x)⟩
  · rintro ⟨A₁, A₂, hEq⟩ z
    have hz := (hiff.mpr ⟨A₁, A₂, fun x _ ↦ hEq x⟩).2 (coordX ⊤ z) (mem_univ _)
    linarith

/-- Example 4.3: for the choice $C_1 = 1, C_2 = 0$, $J = H(x)e^{Q(x)}\partial_u$ is a non-trivial
relative Jacobi field orthogonal to $A$, with $\mathfrak{S}(H(x)e^{Q(x)}) = e^{-Q(x)} \neq 0$,
global integrating factor $\mu = e^{-Q(x)}$, and primitive $I_3(x, u) = -P(x) + u e^{-Q(x)}$
giving the general solution $-P(x) + u e^{-Q(x)} = C$. -/
theorem ex3_opS_particular {p q Q H : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hQ : ∀ x, HasDerivAt Q (q x) x) (hH : ∀ x, HasDerivAt H (Real.exp (-2 * Q x)) x)
    (z : (⊤ : Opens (ℝ × ℝ))) :
    opS ⊤ (ex3Phi p q) (fun w ↦ H (coordX ⊤ w) * Real.exp (Q (coordX ⊤ w))) z =
      Real.exp (-Q (coordX ⊤ z)) := by
  let δ : ℝ → ℝ := fun x ↦ H x * Real.exp (Q x)
  have hδ : HasDerivAt δ (Real.exp (-Q (coordX ⊤ z)) + δ (coordX ⊤ z) * q (coordX ⊤ z))
      (coordX ⊤ z) := by
    refine ((hH (coordX ⊤ z)).mul (hQ (coordX ⊤ z)).exp).congr_deriv ?_
    have hexp : Real.exp (-2 * Q (coordX ⊤ z)) * Real.exp (Q (coordX ⊤ z)) =
        Real.exp (-Q (coordX ⊤ z)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [δ]
    linarith
  change opS ⊤ (ex3Phi p q) (δ ∘ coordX ⊤) z = _
  rw [opS_apply, dirDerivA_comp_coordX (ex3Phi p q) hδ.differentiableAt, hδ.deriv,
    ex3_partialU_phi hp hq, Function.comp_apply]
  ring

theorem ex3_jacobiField_particular {p q Q H : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hQ : ContDiff ℝ ∞ Q) (hH : ContDiff ℝ ∞ H)
    (hQ' : ∀ x, HasDerivAt Q (q x) x) (hH' : ∀ x, HasDerivAt H (Real.exp (-2 * Q x)) x) :
    let J : ∀ w : AssocSurface (contMDiff_ex3Phi hp hq), TangentSpace 𝓘(ℝ, ℝ × ℝ) w :=
      fun w ↦ (H (coordX ⊤ w.ofWithMetric) * Real.exp (Q (coordX ⊤ w.ofWithMetric))) •
        surfPartialU (contMDiff_ex3Phi hp hq) w
    IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA (contMDiff_ex3Phi hp hq)) J ∧
    (∀ w, ⟪J w, surfA (contMDiff_ex3Phi hp hq) w⟫_ℝ = 0) ∧
    ¬ IsTrivialJacobiField (contMDiff_ex3Phi hp hq) J := by
  intro J
  have hδs : ContDiff ℝ ∞ (fun x ↦ H x * Real.exp (Q x)) := hH.mul (Real.contDiff_exp.comp hQ)
  have hJ : IsRelativeJacobiField 𝓘(ℝ, ℝ × ℝ) (surfA (contMDiff_ex3Phi hp hq)) J :=
    (ex3_jacobiField_iff hp hq hQ' hH' hδs).mpr ⟨1, 0, fun x ↦ by ring⟩
  have horth : ∀ w, ⟪J w, surfA (contMDiff_ex3Phi hp hq) w⟫_ℝ = 0 := fun w ↦ by
    simp [J, inner_smul_left, inner_surfPartialU_surfA]
  have hnt : ¬ IsTrivialJacobiField (contMDiff_ex3Phi hp hq) J := by
    intro htriv
    have hδ0 := ((isTrivialJacobiField_frame_iff (contMDiff_ex3Phi hp hq) J).mp htriv).2
    have hH0 : ∀ x : ℝ, H x = 0 := by
      intro x
      have hval := hδ0 ⟨(x, 0), trivial⟩
      simp only [J, frameDelta_apply, inner_smul_left, RCLike.conj_to_real,
        inner_surfPartialU_self, mul_one, coordX_apply] at hval
      exact (mul_eq_zero.mp hval).resolve_right (Real.exp_ne_zero _)
    have hH0_deriv : HasDerivAt H 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hH0)
    have h0 := (hH' 0).unique hH0_deriv
    exact (Real.exp_pos (-2 * Q 0)).ne' h0
  exact ⟨hJ, horth, hnt⟩

theorem ex3_mextDeriv_firstIntegral {p q P Q : ℝ → ℝ}
    (hQ : ∀ x, HasDerivAt Q (q x) x) (hP : ∀ x, HasDerivAt P (p x * Real.exp (-Q x)) x)
    (z : (⊤ : Opens (ℝ × ℝ))) :
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, ℝ × ℝ) (ex3FirstIntegral P Q)) z =
      Real.exp (-Q (coordX ⊤ z)) • pfaffianForm ⊤ (ex3Phi p q) z := by
  have hPmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (P ∘ coordX ⊤) z :=
    (hP (coordX ⊤ z)).hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp z
      ((contMDiff_coordX ⊤ (n := ∞)).mdifferentiableAt (by simp))
  have hEmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ((fun x ↦ Real.exp (-Q x)) ∘ coordX ⊤) z :=
    ((hQ (coordX ⊤ z)).neg.exp).hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp z
      ((contMDiff_coordX ⊤ (n := ∞)).mdifferentiableAt (by simp))
  have hUmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (coordU ⊤) z :=
    (contMDiff_coordU ⊤ (n := ∞)).mdifferentiableAt (by simp)
  have hPX : partialX (P ∘ coordX ⊤) z = p (coordX ⊤ z) * Real.exp (-Q (coordX ⊤ z)) :=
    partialX_comp_coordX (hP (coordX ⊤ z))
  have hPU : partialU (P ∘ coordX ⊤) z = 0 := partialU_comp_coordX (hP (coordX ⊤ z))
  have hEX : partialX ((fun x ↦ Real.exp (-Q x)) ∘ coordX ⊤) z =
      Real.exp (-Q (coordX ⊤ z)) * (-q (coordX ⊤ z)) :=
    partialX_comp_coordX (hQ (coordX ⊤ z)).neg.exp
  have hEU : partialU ((fun x ↦ Real.exp (-Q x)) ∘ coordX ⊤) z = 0 :=
    partialU_comp_coordX (hQ (coordX ⊤ z)).neg.exp
  have hIX : partialX (ex3FirstIntegral P Q) z =
      -(p (coordX ⊤ z) + q (coordX ⊤ z) * coordU ⊤ z) * Real.exp (-Q (coordX ⊤ z)) := by
    change partialX (-(P ∘ coordX ⊤) + coordU ⊤ * ((fun x ↦ Real.exp (-Q x)) ∘ coordX ⊤)) z = _
    rw [partialX_def, dirDeriv_add _ hPmd.neg (hUmd.mul hEmd), dirDeriv_neg,
      dirDeriv_mul _ hUmd hEmd, ← partialX_def, ← partialX_def, ← partialX_def,
      hPX, hEX, partialX_coordU]
    simp only [Function.comp_apply]
    ring
  have hIU : partialU (ex3FirstIntegral P Q) z = Real.exp (-Q (coordX ⊤ z)) := by
    change partialU (-(P ∘ coordX ⊤) + coordU ⊤ * ((fun x ↦ Real.exp (-Q x)) ∘ coordX ⊤)) z = _
    rw [partialU_def, dirDeriv_add _ hPmd.neg (hUmd.mul hEmd), dirDeriv_neg,
      dirDeriv_mul _ hUmd hEmd, ← partialU_def, ← partialU_def, ← partialU_def,
      hPU, hEU, partialU_coordU]
    simp only [Function.comp_apply]
    ring
  rw [mextDeriv_ofFunction_eq_smul_pfaffian_iff (μ := fun w ↦ Real.exp (-Q (coordX ⊤ w))),
    dirDerivA_eq, hIX, hIU, ex3Phi_apply]
  exact ⟨by ring, rfl⟩

theorem ex3_isIntegratingFactor {p q P Q : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hQ' : ∀ x, HasDerivAt Q (q x) x) (hP' : ∀ x, HasDerivAt P (p x * Real.exp (-Q x)) x) :
    IsIntegratingFactor ⊤ (ex3Phi p q) (fun z ↦ Real.exp (-Q (coordX ⊤ z))) := by
  rw [isIntegratingFactor_def]
  exact ⟨Real.contDiff_exp.contMDiff.comp ((hQ.contMDiff.comp (contMDiff_coordX ⊤)).neg),
    fun z ↦ Real.exp_ne_zero _, ex3FirstIntegral P Q, contMDiff_ex3FirstIntegral hP hQ,
    ex3_mextDeriv_firstIntegral hQ' hP'⟩

/-- Example 4.3: general solution characterization $-P(x) + u(x) e^{-Q(x)} = C$ for the linear
first-order ODE $u'(x) = q(x) u + p(x)$ on any nonempty preconnected open interval
$s \subseteq \mathbb{R}$. -/
theorem ex3_isODESolutionOn_iff {p q P Q : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hQ' : ∀ x, HasDerivAt Q (q x) x) (hP' : ∀ x, HasDerivAt P (p x * Real.exp (-Q x)) x)
    {u : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s) (hne : s.Nonempty)
    (hudiff : DifferentiableOn ℝ u s) :
    IsODESolutionOn ⊤ (ex3Phi p q) u s ↔
      ∃ C : ℝ, ∀ x ∈ s, -P x + u x * Real.exp (-Q x) = C := by
  rw [isODESolutionOn_iff_exists_const_of_mextDeriv_eq (contMDiff_ex3FirstIntegral hP hQ)
    (fun z ↦ Real.exp_ne_zero _) (ex3_mextDeriv_firstIntegral hQ' hP')
    hs hconn hne (fun _ _ ↦ trivial) hudiff]
  simp [ex3FirstIntegral_apply, coordX_apply, coordU_apply]

end
end Papers.arxiv_2404_14352
