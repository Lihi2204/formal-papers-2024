module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Areias, Charles dos Santos, Rui Melicio,
   and Nuno Silvestre, "An implicit staggered algorithm for CPFEM-based analysis of aluminum",
   arXiv:2401.15962 (v2), https://arxiv.org/abs/2401.15962. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PadeLog
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2401_15962.CrystalPlasticity

/-!
# $[2/2]$ Padé Hencky Strain, Power-Conjugate Stress, and Incompressible Error Analysis

This module formalizes the finite-strain Hencky kinematic and constitutive transformation framework
in Section 3 of Pedro Areias, Charles dos Santos, Rui Melicio, and Nuno Silvestre, *An implicit
staggered algorithm for CPFEM-based analysis of aluminum*, `arXiv:2401.15962v2` (lines 477–602).

We formalize:
1. **Power-conjugate second Piola–Kirchhoff stress and material tangent modulus** (Eqs. (16) and
   (20)): Voigt stress transformation
   $\boldsymbol{S} = (d\boldsymbol{\varepsilon}/d\boldsymbol{E})^T \boldsymbol{\sigma}$,
   power equivalence along smooth strain paths, and the exact Fréchet derivative chain/product
   rule yielding $\mathbb{C}_{\mathrm{Voigt}}$.
2. **$3 \times 3$ matrix $[2/2]$ Padé Hencky strain** (Eqs. (17)–(19), (21)–(22)): explicit
   $3 \times 3$ matrix formula `matrixHenckyPade22`, algebraic bridge to
   `NormedRing.henckyPade22Alg` on $L^2$ operators, unconditional positive definiteness and
   invertibility of the denominator for physically admissible strains
   $2\boldsymbol{E} + \boldsymbol{I} > 0$, symmetry preservation, exact Fréchet derivative,
   Kenney–Laub operator-norm error bound, and exact 1D error dominance.
3. **Incompressible principal-direction analysis and global error maximum** (Eqs. (23)–(25),
   Figures 5–6): exact determinant-preserving third principal strain $E_3(E_1, E_2)$, tracelessness
   of the exact Hencky strain, diagonal Padé agreement, planar/uniaxial trace preservation of the
   $[2/2]$ Padé strain, global Frobenius error maximization on $[-0.25, 0.65]^2$ at
   $(0.65, 0.65)$, and rigorous verification of the absolute bound ($0.0257 < e_{\max} < 0.0258$)
   and relative error ($2.52\% < e_{\mathrm{rel}} < 2.53\%$).

## Main declarations

* `CrystalPlasticity.secondPiolaKirchhoff`, `CrystalPlasticity.dotProduct_secondPiolaKirchhoff`,
  `CrystalPlasticity.hasDerivAt_comp_voigtStrain`,
  `CrystalPlasticity.dotProduct_secondPiolaKirchhoff_eq_dotProduct_deriv`: power-conjugate second
  Piola–Kirchhoff stress in Voigt form and smooth-curve power equivalence.
* `CrystalPlasticity.materialTangentCLM`, `CrystalPlasticity.hasFDerivAt_secondPiolaKirchhoff`:
  material tangent modulus operator $\mathbb{C}_{\mathrm{Voigt}}$ and exact Fréchet derivative of
  $\boldsymbol{E} \mapsto (d\boldsymbol{\varepsilon}/d\boldsymbol{E})^T \boldsymbol{\sigma}$.
* `CrystalPlasticity.matrixHenckyPade22`,
  `CrystalPlasticity.matrixHenckyPade22_eq_henckyPade22Alg`,
  `CrystalPlasticity.toEuclideanCLM_matrixHenckyPade22`,
  `CrystalPlasticity.toEuclideanLin_matrixHenckyPade22`: $3 \times 3$ matrix $[2/2]$ Padé Hencky
  strain and its bridges to `NormedRing.henckyPade22Alg`.
* `CrystalPlasticity.henckyPade22Denom_posDef`,
  `CrystalPlasticity.isUnit_det_henckyPade22Denom_of_posDef`,
  `CrystalPlasticity.matrixHenckyPade22_isSymm`: unconditional positive definiteness and
  invertibility of $2\boldsymbol{E}^2 + 6\boldsymbol{E} + 3\boldsymbol{I}$ when
  $2\boldsymbol{E} + \boldsymbol{I} > 0$, and symmetry preservation.
* `CrystalPlasticity.matrixHenckyPade22FDeriv`,
  `CrystalPlasticity.hasFDerivAt_matrixHenckyPade22`,
  `CrystalPlasticity.matrixHenckyPade22FDeriv_isSymm`: exact Fréchet derivative of
  `matrixHenckyPade22` and symmetry of its first variation.
* `CrystalPlasticity.matrixPadeLog22_error_le`, `CrystalPlasticity.matrixHenckyPade22_error_le`,
  `CrystalPlasticity.error1DPade22`, `CrystalPlasticity.error1DPade22_le`: Kenney–Laub
  $L^2$-operator error bound for $3 \times 3$ strain matrices and repaired 1D error domination.
* `CrystalPlasticity.incompPrincipalE3`, `CrystalPlasticity.incompExactHencky`,
  `CrystalPlasticity.incompPadeHencky`, `CrystalPlasticity.incompPadeErrorFrob`,
  `CrystalPlasticity.det_two_smul_incompDiagonal_add_one`,
  `CrystalPlasticity.trace_incompExactHencky`,
  `CrystalPlasticity.matrixHenckyPade22_incompDiagonal`,
  `CrystalPlasticity.trace_incompPadeHencky_zero_right`: incompressible principal-direction
  identities and trace preservation.
* `CrystalPlasticity.log_sub_padeLog22AtOne_le`,
  `CrystalPlasticity.incompPadeErrorFrob_le_corner`,
  `CrystalPlasticity.incompPadeErrorFrob_corner_bounds`,
  `CrystalPlasticity.incompPadeErrorFrob_le_of_mem_domain`,
  `CrystalPlasticity.incompPadeRelError_corner_bounds`: global Frobenius error maximizer on
  $[-0.25, 0.65]^2$ and sharp absolute/relative error verification.

## Source correspondence

* Eq. (16) (`eq:ssigma`) & lines 477–485: `secondPiolaKirchhoff`,
  `dotProduct_secondPiolaKirchhoff`, `hasDerivAt_comp_voigtStrain`,
  `dotProduct_secondPiolaKirchhoff_eq_dotProduct_deriv`.
* Eqs. (17)–(19) (`eq:pade22`, `eq:approximateepxilon`, `eq:difepsilon`):
  `matrixHenckyPade22`, `toEuclideanCLM_matrixHenckyPade22`, `henckyPade22Denom_posDef`,
  `matrixHenckyPade22_isSymm`, `matrixHenckyPade22FDeriv`, `hasFDerivAt_matrixHenckyPade22`.
* Eq. (20) (`eq:tangmodulus`): `materialTangentCLM`, `hasFDerivAt_secondPiolaKirchhoff`.
* Eq. (21) (`eq:ineq`): `matrixPadeLog22_error_le`, `matrixHenckyPade22_error_le`.
* Eq. (22) (`eq:oned`) & Figure 5: `error1DPade22`, `error1DPade22_eq_abs_henckyPade22_sub`,
  `error1DPade22_le`.
* Eqs. (23)–(25) (`eq:logstrain`, `eq:e3det`, `eq:epsilon`) & Figure 6 (lines 561–601):
  `incompPrincipalE3`, `incompExactHencky`, `incompPadeHencky`, `incompPadeErrorFrob`,
  `det_two_smul_incompDiagonal_add_one`, `trace_incompExactHencky`,
  `matrixHenckyPade22_incompDiagonal`, `trace_incompPadeHencky_zero_right`,
  `incompPadeErrorFrob_le_corner`, `incompPadeErrorFrob_corner_bounds`,
  `incompPadeRelError_corner_bounds`.

## Formalization Notes

* Section 3, Eq. (22) (`eq:oned`, line 544 of `main_preprint.tex` in `arXiv:2401.15962v2`) writes
  `[m/n]_{\log}(2E) - \log[1 + 2E]` without the minus sign on `2E`, whereas Eq. (21) (`eq:ineq`)
  and Eq. (17) (`eq:pade22`) use `[m/n]_{\log}(-2E)` to approximate `\log(1 + 2E)`. Using
  `+2E` violates the Eq. (21) upper bound (see `unrepaired_error1DPade22_exceeds_bound` at
  $e = 1/4$); `error1DPade22` uses `-2 * e` consistently with Eq. (21) and Figure 5.
* Section 3, Eq. (23) (`eq:logstrain`, line 567) prints `\nicefrac{1}{2}\log[-2E]` on the
  left-hand side where `\nicefrac{1}{2}\log[2E + I]` is intended (as in Eq. (5) and line 589,
  matching the matrix entries `\log[2E_1 + 1]`, `\log[2E_2 + 1]` on lines 568–570).
-/

public section

namespace Papers.arxiv_2401_15962.CrystalPlasticity

open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Power-Conjugate Second Piola–Kirchhoff Stress & Material Tangent Modulus -/

/-- Power-conjugate second Piola–Kirchhoff stress in Voigt form:
$\boldsymbol{S} = (d\boldsymbol{\varepsilon}/d\boldsymbol{E})^T \boldsymbol{\sigma}$. -/
def secondPiolaKirchhoff (Dε : Matrix (Fin 6) (Fin 6) ℝ) (σ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  Dεᵀ.mulVec σ

/-- Definitional unfolding of `secondPiolaKirchhoff`. -/
theorem secondPiolaKirchhoff_def (Dε : Matrix (Fin 6) (Fin 6) ℝ) (σ : Fin 6 → ℝ) :
    secondPiolaKirchhoff Dε σ = Dεᵀ.mulVec σ := by
  rfl

@[simp, grind =]
theorem secondPiolaKirchhoff_zero_right (Dε : Matrix (Fin 6) (Fin 6) ℝ) :
    secondPiolaKirchhoff Dε 0 = 0 := by
  simp [secondPiolaKirchhoff]

@[simp, grind =]
theorem secondPiolaKirchhoff_add_right (Dε : Matrix (Fin 6) (Fin 6) ℝ) (σ₁ σ₂ : Fin 6 → ℝ) :
    secondPiolaKirchhoff Dε (σ₁ + σ₂) =
      secondPiolaKirchhoff Dε σ₁ + secondPiolaKirchhoff Dε σ₂ := by
  simp [secondPiolaKirchhoff, Matrix.mulVec_add]

@[simp, grind =]
theorem secondPiolaKirchhoff_smul_right (Dε : Matrix (Fin 6) (Fin 6) ℝ) (c : ℝ)
    (σ : Fin 6 → ℝ) :
    secondPiolaKirchhoff Dε (c • σ) = c • secondPiolaKirchhoff Dε σ := by
  simp [secondPiolaKirchhoff, Matrix.mulVec_smul]

/-- Algebraic power equivalence in Voigt form:
$\boldsymbol{S} \cdot \dot{\boldsymbol{E}} = \boldsymbol{\sigma} \cdot
(D\boldsymbol{\varepsilon}\,\dot{\boldsymbol{E}})$. -/
theorem dotProduct_secondPiolaKirchhoff (Dε : Matrix (Fin 6) (Fin 6) ℝ)
    (σ E_dot : Fin 6 → ℝ) :
    dotProduct (secondPiolaKirchhoff Dε σ) E_dot = dotProduct σ (Dε.mulVec E_dot) := by
  rw [secondPiolaKirchhoff, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

/-- Chain rule for a Voigt strain measure $\varepsilon(E)$ along a smooth strain path $E(t)$:
the time derivative of $s \mapsto \varepsilon(E(s))$ at $t$ equals $D\varepsilon\,\dot{E}$. -/
theorem hasDerivAt_comp_voigtStrain {E : ℝ → (Fin 6 → ℝ)} {E_dot : Fin 6 → ℝ} {t : ℝ}
    {ε : (Fin 6 → ℝ) → (Fin 6 → ℝ)} {Dε : Matrix (Fin 6) (Fin 6) ℝ}
    (hE : HasDerivAt E E_dot t)
    (hε : HasFDerivAt ε (Matrix.toLin' Dε).toContinuousLinearMap (E t)) :
    HasDerivAt (fun s ↦ ε (E s)) (Dε.mulVec E_dot) t := by
  exact hε.comp_hasDerivAt t hE

/-- Smooth-curve power equivalence: along any differentiable strain path $E(t)$ with velocity
$\dot{E}$ and Voigt strain Jacobian $D\varepsilon$,
$\boldsymbol{S} \cdot \dot{\boldsymbol{E}} =
\boldsymbol{\sigma} \cdot \frac{d}{dt}\varepsilon(E(t))$. -/
theorem dotProduct_secondPiolaKirchhoff_eq_dotProduct_deriv
    {E : ℝ → (Fin 6 → ℝ)} {E_dot : Fin 6 → ℝ} {t : ℝ}
    {ε : (Fin 6 → ℝ) → (Fin 6 → ℝ)} {Dε : Matrix (Fin 6) (Fin 6) ℝ}
    (hE : HasDerivAt E E_dot t)
    (hε : HasFDerivAt ε (Matrix.toLin' Dε).toContinuousLinearMap (E t))
    (σ : Fin 6 → ℝ) :
    dotProduct (secondPiolaKirchhoff Dε σ) E_dot =
      dotProduct σ (deriv (fun s ↦ ε (E s)) t) := by
  rw [(hasDerivAt_comp_voigtStrain hE hε).deriv]
  exact dotProduct_secondPiolaKirchhoff Dε σ E_dot

private noncomputable def transposeMulVecBilin :
    Matrix (Fin 6) (Fin 6) ℝ →L[ℝ] (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  let bilin : Matrix (Fin 6) (Fin 6) ℝ →ₗ[ℝ] (Fin 6 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ) :=
    { toFun := fun M ↦ Mᵀ.mulVecLin
      map_add' := fun M N ↦ by ext v i; simp
      map_smul' := fun c M ↦ by ext v i; simp }
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (bilin M).toContinuousLinearMap
      map_add' := fun M N ↦ by ext v; simp [bilin]
      map_smul' := fun c M ↦ by ext v; simp [bilin] }

@[simp]
private theorem transposeMulVecBilin_apply (M : Matrix (Fin 6) (Fin 6) ℝ) (v : Fin 6 → ℝ) :
    transposeMulVecBilin M v = Mᵀ.mulVec v := by
  rfl

/-- Material tangent modulus $\mathbb{C}_{\mathrm{Voigt}}$ as a continuous linear operator on
Voigt strain increments $\Delta\boldsymbol{E} \in \mathbb{R}^6$:
$\Delta\boldsymbol{E} \mapsto (D\boldsymbol{\varepsilon}^T D\boldsymbol{\sigma}\,
D\boldsymbol{\varepsilon})\Delta\boldsymbol{E} +
(D^2\boldsymbol{\varepsilon}[\Delta\boldsymbol{E}])^T \boldsymbol{\sigma}$. -/
noncomputable def materialTangentCLM
    (DεE : Matrix (Fin 6) (Fin 6) ℝ)
    (D2εE : (Fin 6 → ℝ) →L[ℝ] Matrix (Fin 6) (Fin 6) ℝ)
    (DσE : Matrix (Fin 6) (Fin 6) ℝ)
    (σE : Fin 6 → ℝ) :
    (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) :=
  (Matrix.toLin' (DεEᵀ * DσE * DεE)).toContinuousLinearMap +
    ((transposeMulVecBilin.flip σE).comp D2εE)

/-- Pointwise evaluation formula for `materialTangentCLM`, matching Eq. (20) (`eq:tangmodulus`). -/
@[simp, grind =]
theorem materialTangentCLM_apply
    (DεE : Matrix (Fin 6) (Fin 6) ℝ)
    (D2εE : (Fin 6 → ℝ) →L[ℝ] Matrix (Fin 6) (Fin 6) ℝ)
    (DσE : Matrix (Fin 6) (Fin 6) ℝ)
    (σE ΔE : Fin 6 → ℝ) :
    materialTangentCLM DεE D2εE DσE σE ΔE =
      (DεEᵀ * DσE * DεE).mulVec ΔE + (D2εE ΔE)ᵀ.mulVec σE := by
  simp [materialTangentCLM, mul_assoc]

/-- Material tangent modulus chain rule (Eq. (20) `eq:tangmodulus`): given a strain measure
$\varepsilon$ with first derivative $D\varepsilon$ and second derivative $D^2\varepsilon$ at $E$,
and stress response $\sigma$ with tangent $D\sigma$ at $\varepsilon(E)$, the power-conjugate stress
$S(X) = (D\varepsilon(X))^T \sigma(\varepsilon(X))$ is Fréchet differentiable at $E$ with
derivative `materialTangentCLM (Dε E) (D2ε E) (Dσ (ε E)) (σ (ε E))`. -/
theorem hasFDerivAt_secondPiolaKirchhoff
    {ε : (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    {Dε : (Fin 6 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ}
    {D2ε : (Fin 6 → ℝ) → (Fin 6 → ℝ) →L[ℝ] Matrix (Fin 6) (Fin 6) ℝ}
    {σ : (Fin 6 → ℝ) → (Fin 6 → ℝ)}
    {Dσ : (Fin 6 → ℝ) → Matrix (Fin 6) (Fin 6) ℝ}
    {E : Fin 6 → ℝ}
    (hε : HasFDerivAt ε (Matrix.toLin' (Dε E)).toContinuousLinearMap E)
    (hDε : HasFDerivAt Dε (D2ε E) E)
    (hσ : HasFDerivAt σ (Matrix.toLin' (Dσ (ε E))).toContinuousLinearMap (ε E)) :
    HasFDerivAt (fun X ↦ secondPiolaKirchhoff (Dε X) (σ (ε X)))
      (materialTangentCLM (Dε E) (D2ε E) (Dσ (ε E)) (σ (ε E))) E := by
  have hσε : HasFDerivAt (fun X ↦ σ (ε X))
      ((Matrix.toLin' (Dσ (ε E))).toContinuousLinearMap.comp
        (Matrix.toLin' (Dε E)).toContinuousLinearMap) E :=
    HasFDerivAt.comp E hσ hε
  have hbilin := transposeMulVecBilin.hasFDerivAt_of_bilinear hDε hσε
  refine (hbilin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun X ↦ ?_)).congr_fderiv ?_
  · simp [secondPiolaKirchhoff]
  · ext ΔE
    simp [materialTangentCLM_apply, Matrix.mulVec_mulVec, mul_assoc]

/-! ### 2. $3 \times 3$ Matrix $[2/2]$ Padé Hencky Strain, Symmetry, Derivative, and Bounds -/

/-- Matrix $[2/2]$ Padé approximant to the Hencky strain
$\frac{1}{2}\log(2\boldsymbol{E} + \boldsymbol{I})$:
$\mathrm{matrixHenckyPade22}(\boldsymbol{E}) = 3(\boldsymbol{E}^2 + \boldsymbol{E})
(2\boldsymbol{E}^2 + 6\boldsymbol{E} + 3\boldsymbol{I})^{-1}$. -/
noncomputable def matrixHenckyPade22 (E : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (3 : ℝ) • (E * E + E) *
    ((2 : ℝ) • (E * E) + (6 : ℝ) • E + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹

/-- Definitional unfolding of `matrixHenckyPade22`. -/
theorem matrixHenckyPade22_def (E : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixHenckyPade22 E = (3 : ℝ) • (E * E + E) *
      ((2 : ℝ) • (E * E) + (6 : ℝ) • E + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ := by
  rfl

@[simp, grind =]
theorem matrixHenckyPade22_zero : matrixHenckyPade22 0 = 0 := by
  simp [matrixHenckyPade22]

private lemma matrix_inv_eq_ringInverse {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : A⁻¹ = Ring.inverse A := by
  by_cases h : IsUnit A.det
  · obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det A).mpr h
    rw [← hu, Ring.inverse_unit]
    exact Matrix.inv_eq_right_inv (Units.mul_inv u)
  · have hnu : ¬IsUnit A := by rwa [Matrix.isUnit_iff_isUnit_det]
    rw [Matrix.nonsing_inv_apply_not_isUnit A h, Ring.inverse_non_unit A hnu]

private lemma starAlgEquiv_map_ringInverse {R S : Type*} [Semiring R] [Semiring S]
    [Star R] [Star S] {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R] [Algebra 𝕜 S]
    (e : R ≃⋆ₐ[𝕜] S) (x : R) : e (Ring.inverse x) = Ring.inverse (e x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [Ring.inverse_unit]
    let v : Sˣ :=
      ⟨e (u : R), e (↑u⁻¹ : R),
        by rw [← map_mul, Units.mul_inv, map_one],
        by rw [← map_mul, Units.inv_mul, map_one]⟩
    have hv : (v : S) = e (u : R) := rfl
    rw [← hv, Ring.inverse_unit]
    rfl
  · have hnx : ¬IsUnit (e x) := by
      intro ⟨v, hv⟩
      apply hx
      refine ⟨⟨x, e.symm (↑v⁻¹ : S), ?_, ?_⟩, rfl⟩
      · calc x * e.symm (↑v⁻¹ : S) = e.symm (e x * (↑v⁻¹ : S)) := by
              rw [map_mul, e.symm_apply_apply]
          _ = 1 := by rw [← hv, Units.mul_inv, map_one]
      · calc e.symm (↑v⁻¹ : S) * x = e.symm ((↑v⁻¹ : S) * e x) := by
              rw [map_mul, e.symm_apply_apply]
          _ = 1 := by rw [← hv, Units.inv_mul, map_one]
    rw [Ring.inverse_non_unit x hx, map_zero, Ring.inverse_non_unit (e x) hnx]

/-- Direct identification of `matrixHenckyPade22` with `NormedRing.henckyPade22Alg` on
$3 \times 3$ real matrices equipped with the $L^2$ operator norm. -/
theorem matrixHenckyPade22_eq_henckyPade22Alg (E : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixHenckyPade22 E = NormedRing.henckyPade22Alg E := by
  rw [matrixHenckyPade22_def, NormedRing.henckyPade22Alg_def, pow_two,
    matrix_inv_eq_ringInverse]

/-- Bridge between `matrixHenckyPade22` and `NormedRing.henckyPade22Alg` under the star algebra
equivalence `Matrix.toEuclideanCLM` onto bounded operators on `EuclideanSpace ℝ (Fin 3)`. -/
theorem toEuclideanCLM_matrixHenckyPade22 (E : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (matrixHenckyPade22 E) =
      NormedRing.henckyPade22Alg (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) E) := by
  rw [matrixHenckyPade22_def, NormedRing.henckyPade22Alg_def, matrix_inv_eq_ringInverse]
  simp only [map_mul, map_add, map_smul, pow_two]
  congr 1
  rw [starAlgEquiv_map_ringInverse]
  simp only [map_add, map_mul, map_smul, map_one]

/-- Bridge between `matrixHenckyPade22` and `NormedRing.henckyPade22Alg` via
`Matrix.toEuclideanLin` and `LinearMap.toContinuousLinearMap`. -/
theorem toEuclideanLin_matrixHenckyPade22 (E : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.toEuclideanLin (matrixHenckyPade22 E)).toContinuousLinearMap =
      NormedRing.henckyPade22Alg (Matrix.toEuclideanLin E).toContinuousLinearMap := by
  have hcoe (A : Matrix (Fin 3) (Fin 3) ℝ) :
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) A =
        (Matrix.toEuclideanLin A).toContinuousLinearMap := by
    ext x i
    rfl
  rw [← hcoe, ← hcoe]
  exact toEuclideanCLM_matrixHenckyPade22 E

/-- Algebraic factorization of the $[2/2]$ Padé denominator in terms of the right Cauchy–Green
deformation tensor $\boldsymbol{C} = 2\boldsymbol{E} + \boldsymbol{I}$:
$2\boldsymbol{E}^2 + 6\boldsymbol{E} + 3\boldsymbol{I} =
\tfrac{1}{2}(\boldsymbol{C}^2 + 4\boldsymbol{C} + \boldsymbol{I})$. -/
theorem henckyPade22Denom_eq_cauchyGreen (E : Matrix (Fin 3) (Fin 3) ℝ) :
    let C : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • E + 1
    (2 : ℝ) • (E * E) + (6 : ℝ) • E + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      (1 / 2 : ℝ) • (C ^ 2 + (4 : ℝ) • C + 1) := by
  intro C
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [C, pow_two, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma isSymm_of_two_smul_add_one_posDef {E : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : ((2 : ℝ) • E + 1).PosDef) : E.IsSymm := by
  rw [Matrix.IsSymm]
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian

/-- Unconditional positive definiteness of the $[2/2]$ Padé denominator
$2\boldsymbol{E}^2 + 6\boldsymbol{E} + 3\boldsymbol{I}$ for every physically admissible strain
tensor $\boldsymbol{E}$ satisfying $2\boldsymbol{E} + \boldsymbol{I} > 0$. -/
theorem henckyPade22Denom_posDef {E : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : ((2 : ℝ) • E + 1).PosDef) :
    ((2 : ℝ) • (E * E) + (6 : ℝ) • E + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
  rw [henckyPade22Denom_eq_cauchyGreen]
  set C : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • E + 1
  have hCsymm : C.IsSymm := by
    have hEsymm := isSymm_of_two_smul_add_one_posDef hC
    rw [Matrix.IsSymm]
    simp only [C, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hEsymm.eq]
  have hquadSymm : ((1 / 2 : ℝ) • (C ^ 2 + (4 : ℝ) • C + 1)).IsSymm := by
    rw [Matrix.IsSymm, pow_two, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_one, hCsymm.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by simpa using hquadSymm) fun v hv ↦ ?_
  rw [star_trivial]
  have hquad : v ⬝ᵥ (((1 / 2 : ℝ) • (C ^ 2 + (4 : ℝ) • C + 1)) *ᵥ v) =
      (1 / 2 : ℝ) * ((C *ᵥ v) ⬝ᵥ (C *ᵥ v) + 4 * (v ⬝ᵥ (C *ᵥ v)) + (v ⬝ᵥ v)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [pow_two, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
    have hCv : v ⬝ᵥ (C *ᵥ (C *ᵥ v)) = (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hCsymm.eq]
    rw [hCv]
  rw [hquad]
  have h1 : 0 ≤ (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have h2 : 0 < v ⬝ᵥ (C *ᵥ v) := by simpa [star_trivial] using hC.dotProduct_mulVec_pos hv
  have h3 : 0 < v ⬝ᵥ v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  linarith

/-- Unconditional invertibility of the $[2/2]$ Padé denominator determinant for every physically
admissible strain tensor $\boldsymbol{E}$ satisfying $2\boldsymbol{E} + \boldsymbol{I} > 0$. -/
theorem isUnit_det_henckyPade22Denom_of_posDef {E : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : ((2 : ℝ) • E + 1).PosDef) :
    IsUnit ((2 : ℝ) • (E * E) + (6 : ℝ) • E + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det :=
  isUnit_iff_ne_zero.mpr (henckyPade22Denom_posDef hC).det_pos.ne'

/-- Positive definiteness and invertibility of the $[2/2]$ Padé denominator directly from an
invertible deformation gradient $\boldsymbol{F}$ via $2\boldsymbol{E} + \boldsymbol{I} =
\boldsymbol{F}^T\boldsymbol{F}$. -/
theorem henckyPade22Denom_posDef_of_deformation {E F : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : IsUnit F.det) (hC : (2 : ℝ) • E + 1 = Fᵀ * F) :
    ((2 : ℝ) • (E * E) + (6 : ℝ) • E + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef := by
  refine henckyPade22Denom_posDef ?_
  rw [hC]
  have hinj : Function.Injective F.mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det F).mpr hF)
  have hsymm : (Fᵀ * F).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hFv : F *ᵥ v ≠ 0 := fun h ↦ hv (hinj (by simpa using h))
  have hdot : star v ⬝ᵥ (Fᵀ * F) *ᵥ v = (F *ᵥ v) ⬝ᵥ (F *ᵥ v) := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
  rw [hdot]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hFv
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (F.mulVec v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- Symmetry preservation: for every symmetric $3 \times 3$ matrix $\boldsymbol{E}$,
`matrixHenckyPade22 E` is symmetric. -/
theorem matrixHenckyPade22_isSymm {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.IsSymm) :
    (matrixHenckyPade22 E).IsSymm := by
  set N : Matrix (Fin 3) (Fin 3) ℝ := (3 : ℝ) • (E * E + E)
  set B : Matrix (Fin 3) (Fin 3) ℝ :=
    (2 : ℝ) • (E * E) + (6 : ℝ) • E + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hEE : (E * E).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, hE.eq]
  have hN : N.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, hEE.eq, hE.eq]
  have hB : B.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, hEE.eq, hE.eq]
  change (N * B⁻¹).IsSymm
  by_cases hdet : IsUnit B.det
  · have hcomm_EB : Commute E B := by
      simp only [Commute, SemiconjBy, B, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_one, one_mul, Matrix.mul_assoc]
    have hcomm_NB : Commute N B := by
      have hEEB : Commute (E * E) B := hcomm_EB.mul_left hcomm_EB
      exact (hEEB.add_left hcomm_EB).smul_left 3
    have hcomm_NBinv : Commute N B⁻¹ := by
      calc N * B⁻¹ = B⁻¹ * B * N * B⁻¹ := by rw [Matrix.nonsing_inv_mul B hdet, one_mul]
        _ = B⁻¹ * (B * N) * B⁻¹ := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ * (N * B) * B⁻¹ := by rw [hcomm_NB.eq]
        _ = B⁻¹ * N * (B * B⁻¹) := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ * N := by rw [Matrix.mul_nonsing_inv B hdet, mul_one]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hB.eq, hN.eq,
      ← hcomm_NBinv.eq]
  · rw [Matrix.nonsing_inv_apply_not_isUnit B hdet, mul_zero]
    exact Matrix.isSymm_zero

/-- Symmetry preservation for physically admissible strains satisfying
$2\boldsymbol{E} + \boldsymbol{I} > 0$. -/
theorem matrixHenckyPade22_isSymm_of_posDef {E : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : ((2 : ℝ) • E + 1).PosDef) :
    (matrixHenckyPade22 E).IsSymm :=
  matrixHenckyPade22_isSymm (isSymm_of_two_smul_add_one_posDef hC)

/-- Explicit Fréchet derivative of `matrixHenckyPade22` at
$\boldsymbol{E} \in \mathbb{R}^{3 \times 3}$, matching Eq. (19) (`eq:difepsilon`). -/
noncomputable def matrixHenckyPade22FDeriv (E : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  NormedRing.henckyPade22FDeriv E

/-- Pointwise evaluation formula for `matrixHenckyPade22FDeriv` matching Eq. (19)
(`eq:difepsilon`). -/
@[simp, grind =]
theorem matrixHenckyPade22FDeriv_apply (E dE : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixHenckyPade22FDeriv E dE =
      (3 : ℝ) • (dE * E + E * dE + dE) *
          ((2 : ℝ) • (E * E) + (6 : ℝ) • E + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ -
        (3 : ℝ) • (E * E + E) *
          ((2 : ℝ) • (E * E) + (6 : ℝ) • E + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ *
          ((2 : ℝ) • (dE * E) + (2 : ℝ) • (E * dE) + (6 : ℝ) • dE) *
          ((2 : ℝ) • (E * E) + (6 : ℝ) • E + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ := by
  rw [matrixHenckyPade22FDeriv, NormedRing.henckyPade22FDeriv_apply, pow_two,
    ← matrix_inv_eq_ringInverse]
  simp only [smul_add]

/-- Exact Fréchet differentiability of `matrixHenckyPade22` at every matrix $\boldsymbol{E}$ with
invertible denominator $2\boldsymbol{E}^2 + 6\boldsymbol{E} + 3\boldsymbol{I}$. -/
theorem hasFDerivAt_matrixHenckyPade22 {E : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : IsUnit
      ((2 : ℝ) • (E * E) + (6 : ℝ) • E + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det) :
    HasFDerivAt matrixHenckyPade22 (matrixHenckyPade22FDeriv E) E := by
  have hunit :
      IsUnit ((2 : ℝ) • E ^ 2 + (6 : ℝ) • E + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    rw [pow_two, Matrix.isUnit_iff_isUnit_det]
    exact hdet
  have hfd := NormedRing.hasFDerivAt_henckyPade22Alg (A := Matrix (Fin 3) (Fin 3) ℝ) hunit
  refine hfd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun X ↦ ?_)
  exact matrixHenckyPade22_eq_henckyPade22Alg X

/-- Exact Fréchet differentiability of `matrixHenckyPade22` at every physically admissible strain
tensor $\boldsymbol{E}$ satisfying $2\boldsymbol{E} + \boldsymbol{I} > 0$. -/
theorem hasFDerivAt_matrixHenckyPade22_of_posDef {E : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : ((2 : ℝ) • E + 1).PosDef) :
    HasFDerivAt matrixHenckyPade22 (matrixHenckyPade22FDeriv E) E :=
  hasFDerivAt_matrixHenckyPade22 (isUnit_det_henckyPade22Denom_of_posDef hC)

private lemma commutator_eq_for_henckyPade22FDeriv (E dE : Matrix (Fin 3) (Fin 3) ℝ) :
    let B : Matrix (Fin 3) (Fin 3) ℝ :=
      (2 : ℝ) • (E * E) + (6 : ℝ) • E + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let M : Matrix (Fin 3) (Fin 3) ℝ := (3 : ℝ) • (dE * E + E * dE + dE)
    let N : Matrix (Fin 3) (Fin 3) ℝ := (3 : ℝ) • (E * E + E)
    let D : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • (dE * E) + (2 : ℝ) • (E * dE) + (6 : ℝ) • dE
    B * M - N * D = M * B - D * N := by
  intro B M N D
  have hleft : B * M - N * D =
      (12 : ℝ) • (E * dE * E) + (9 : ℝ) • (E * dE) + (9 : ℝ) • (dE * E) + (9 : ℝ) • dE := by
    simp only [B, M, N, D, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul,
      Matrix.mul_assoc]
    module
  have hright : M * B - D * N =
      (12 : ℝ) • (E * dE * E) + (9 : ℝ) • (E * dE) + (9 : ℝ) • (dE * E) + (9 : ℝ) • dE := by
    simp only [B, M, N, D, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, mul_one,
      Matrix.mul_assoc]
    module
  rw [hleft, hright]

/-- Symmetry of the first variation `matrixHenckyPade22FDeriv E dE` whenever both
$\boldsymbol{E}$ and $\delta\boldsymbol{E}$ are symmetric. -/
theorem matrixHenckyPade22FDeriv_isSymm {E dE : Matrix (Fin 3) (Fin 3) ℝ}
    (hE : E.IsSymm) (hdE : dE.IsSymm) :
    (matrixHenckyPade22FDeriv E dE).IsSymm := by
  rw [matrixHenckyPade22FDeriv_apply]
  set B : Matrix (Fin 3) (Fin 3) ℝ :=
    (2 : ℝ) • (E * E) + (6 : ℝ) • E + (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  set M : Matrix (Fin 3) (Fin 3) ℝ := (3 : ℝ) • (dE * E + E * dE + dE)
  set N : Matrix (Fin 3) (Fin 3) ℝ := (3 : ℝ) • (E * E + E)
  set D : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • (dE * E) + (2 : ℝ) • (E * dE) + (6 : ℝ) • dE
  have hEE : (E * E).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, hE.eq]
  have hB : B.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, hEE.eq, hE.eq]
  have hBinv : B⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hB.eq]
  have hsym1 : (dE * E + E * dE).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hE.eq,
      hdE.eq, add_comm]
  have hM : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, hsym1.eq, hdE.eq]
  have hN : N.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add, hEE.eq, hE.eq]
  have hD : D.IsSymm := by
    have h2 : ((2 : ℝ) • (dE * E) + (2 : ℝ) • (E * dE)).IsSymm := by
      rw [← smul_add, Matrix.IsSymm, Matrix.transpose_smul, hsym1.eq]
    rw [Matrix.IsSymm, Matrix.transpose_add, h2.eq, Matrix.transpose_smul, hdE.eq]
  change (M * B⁻¹ - N * B⁻¹ * D * B⁻¹).IsSymm
  by_cases hdet : IsUnit B.det
  · have hcomm_EB : Commute E B := by
      simp only [Commute, SemiconjBy, B, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
        mul_one, one_mul, Matrix.mul_assoc]
    have hcomm_NB : Commute N B :=
      ((hcomm_EB.mul_left hcomm_EB).add_left hcomm_EB).smul_left 3
    have hcomm_NBinv : Commute N B⁻¹ := by
      calc N * B⁻¹ = B⁻¹ * B * N * B⁻¹ := by rw [Matrix.nonsing_inv_mul B hdet, one_mul]
        _ = B⁻¹ * (B * N) * B⁻¹ := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ * (N * B) * B⁻¹ := by rw [hcomm_NB.eq]
        _ = B⁻¹ * N * (B * B⁻¹) := by simp only [Matrix.mul_assoc]
        _ = B⁻¹ * N := by rw [Matrix.mul_nonsing_inv B hdet, mul_one]
    have hlhs : M * B⁻¹ - N * B⁻¹ * D * B⁻¹ = B⁻¹ * (B * M - N * D) * B⁻¹ := by
      rw [mul_sub, sub_mul]
      congr 1
      · simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul B hdet, one_mul]
      · simp only [← Matrix.mul_assoc, hcomm_NBinv.eq]
    have hrhs : B⁻¹ * M - B⁻¹ * D * B⁻¹ * N = B⁻¹ * (M * B - D * N) * B⁻¹ := by
      rw [mul_sub, sub_mul]
      congr 1
      · simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv B hdet, mul_one]
      · simp only [Matrix.mul_assoc, ← hcomm_NBinv.eq]
    rw [Matrix.IsSymm, Matrix.transpose_sub]
    have htr1 : (M * B⁻¹)ᵀ = B⁻¹ * M := by rw [Matrix.transpose_mul, hBinv.eq, hM.eq]
    have htr2 : (N * B⁻¹ * D * B⁻¹)ᵀ = B⁻¹ * D * B⁻¹ * N := by
      simp only [Matrix.transpose_mul, hBinv.eq, hD.eq, hN.eq, Matrix.mul_assoc]
    rw [htr1, htr2, hrhs, ← commutator_eq_for_henckyPade22FDeriv E dE, ← hlhs]
  · rw [Matrix.nonsing_inv_apply_not_isUnit B hdet]
    simp

private lemma toEuclideanCLM_logOneSub {Y : Matrix (Fin 3) (Fin 3) ℝ} (hY : ‖Y‖ < 1) :
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (NormedRing.logOneSub Y) =
      NormedRing.logOneSub (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) Y) := by
  let T := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
  have hnorm : ∀ n : ℕ, ‖(1 / ((n : ℝ) + 1)) • Y ^ (n + 1)‖ ≤ ‖Y‖ ^ (n + 1) := by
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (1 / ((n : ℝ) + 1)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc (1 / ((n : ℝ) + 1)) * ‖Y ^ (n + 1)‖
        ≤ 1 * ‖Y ^ (n + 1)‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖Y ^ (n + 1)‖ := one_mul _
      _ ≤ ‖Y‖ ^ (n + 1) := norm_pow_le Y (n + 1)
  have hgeom : Summable (fun n : ℕ ↦ ‖Y‖ ^ (n + 1)) :=
    (summable_geometric_of_lt_one (norm_nonneg Y) hY).comp_injective
      (fun a b h ↦ Nat.succ.inj h)
  have hsum : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • Y ^ (n + 1)) :=
    Summable.of_norm_bounded hgeom hnorm
  let Tclm : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ]
      (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    { toFun := T
      map_add' := map_add T
      map_smul' := map_smul T
      cont := Isometry.continuous (AddMonoidHomClass.isometry_of_norm T.toAddMonoidHom
        (Matrix.l2_opNorm_toEuclideanCLM (n := Fin 3) (𝕜 := ℝ))) }
  rw [NormedRing.logOneSub_def, NormedRing.logOneSub_def, map_neg]
  change -(Tclm (∑' n : ℕ, (1 / ((n : ℝ) + 1)) • Y ^ (n + 1))) =
    -∑' n : ℕ, (1 / ((n : ℝ) + 1)) • (T Y) ^ (n + 1)
  rw [Tclm.map_tsum hsum]
  congr 1
  refine tsum_congr fun n ↦ ?_
  change T ((1 / ((n : ℝ) + 1)) • Y ^ (n + 1)) = (1 / ((n : ℝ) + 1)) • (T Y) ^ (n + 1)
  rw [map_smul, map_pow]

/-- Kenney–Laub $[2/2]$ Padé logarithm error bound on $3 \times 3$ matrices in the $L^2$ operator
(spectral) norm (Eq. (21) `eq:ineq`): whenever $2 \|\boldsymbol{E}\|_2 < 1$,
$\|[2/2]_{\log}(-2\boldsymbol{E}) - \log(2\boldsymbol{E} + \boldsymbol{I})\|_2 \le
[2/2]_{\log}(2\|\boldsymbol{E}\|_2) - \log(1 - 2\|\boldsymbol{E}\|_2)$. -/
theorem matrixPadeLog22_error_le {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : 2 * ‖E‖ < 1) :
    ‖NormedRing.padeLog22Alg (-(2 : ℝ) • E) - NormedRing.logOneSub (-(2 : ℝ) • E)‖ ≤
      Real.padeLog22 (2 * ‖E‖) - Real.log (1 - 2 * ‖E‖) := by
  let T := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
  have hTE : 2 * ‖T E‖ < 1 := by rwa [Matrix.l2_opNorm_toEuclideanCLM]
  have hY : ‖-(2 : ℝ) • E‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact hE
  have hpade : T (NormedRing.padeLog22Alg (-(2 : ℝ) • E)) =
      NormedRing.padeLog22Alg (-(2 : ℝ) • T E) := by
    rw [NormedRing.padeLog22Alg_def, NormedRing.padeLog22Alg_def]
    simp only [map_smul, map_mul, map_sub, map_one, pow_two]
    congr 1
    rw [starAlgEquiv_map_ringInverse]
    simp only [map_add, map_sub, map_mul, map_smul, map_one]
  have hlog : T (NormedRing.logOneSub (-(2 : ℝ) • E)) =
      NormedRing.logOneSub (-(2 : ℝ) • T E) := by
    rw [toEuclideanCLM_logOneSub hY]
    simp [T]
  have hnorm_eq :
      ‖NormedRing.padeLog22Alg (-(2 : ℝ) • E) - NormedRing.logOneSub (-(2 : ℝ) • E)‖ =
        ‖NormedRing.padeLog22Alg (-(2 : ℝ) • T E) - NormedRing.logOneSub (-(2 : ℝ) • T E)‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    change ‖T (NormedRing.padeLog22Alg (-(2 : ℝ) • E) - NormedRing.logOneSub (-(2 : ℝ) • E))‖ = _
    rw [map_sub, hpade, hlog]
  rw [hnorm_eq, ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) E]
  exact NormedRing.norm_padeLog22Alg_neg_two_smul_sub_logOneSub_le hTE

/-- Kenney–Laub $[2/2]$ Padé Hencky strain error bound on $3 \times 3$ matrices in the $L^2$
operator (spectral) norm whenever $2 \|\boldsymbol{E}\|_2 < 1$. -/
theorem matrixHenckyPade22_error_le {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : 2 * ‖E‖ < 1) :
    ‖matrixHenckyPade22 E - (1 / 2 : ℝ) • NormedRing.logOneSub (-(2 : ℝ) • E)‖ ≤
      (1 / 2 : ℝ) * (Real.padeLog22 (2 * ‖E‖) - Real.log (1 - 2 * ‖E‖)) := by
  let T := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
  have hTE : 2 * ‖T E‖ < 1 := by rwa [Matrix.l2_opNorm_toEuclideanCLM]
  have hY : ‖-(2 : ℝ) • E‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact hE
  have hnorm_eq :
      ‖matrixHenckyPade22 E - (1 / 2 : ℝ) • NormedRing.logOneSub (-(2 : ℝ) • E)‖ =
        ‖NormedRing.henckyPade22Alg (T E) -
          (1 / 2 : ℝ) • NormedRing.logOneSub (-(2 : ℝ) • T E)‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    change ‖T (matrixHenckyPade22 E - (1 / 2 : ℝ) • NormedRing.logOneSub (-(2 : ℝ) • E))‖ = _
    rw [map_sub, map_smul, toEuclideanCLM_matrixHenckyPade22, toEuclideanCLM_logOneSub hY]
    simp [T]
  rw [hnorm_eq, ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) E]
  exact NormedRing.euclideanFinThree_henckyPade22_error_le (T E) hTE

/-- Repaired exact 1D $[2/2]$ Padé error formula (Eq. (22) `eq:oned` with the sign `-2 * e`
matching Eq. (21)): $E^{1D}_{[2/2]\log}(e) = \frac{1}{2}|[2/2]_{\log}(-2e) - \log(1 + 2e)|$. -/
noncomputable def error1DPade22 (e : ℝ) : ℝ :=
  (1 / 2 : ℝ) * |Real.padeLog22 (-2 * e) - Real.log (1 + 2 * e)|

/-- Definitional unfolding of `error1DPade22`. -/
theorem error1DPade22_def (e : ℝ) :
    error1DPade22 e = (1 / 2 : ℝ) * |Real.padeLog22 (-2 * e) - Real.log (1 + 2 * e)| := by
  rfl

@[simp, grind =]
theorem error1DPade22_zero : error1DPade22 0 = 0 := by
  simp [error1DPade22]

/-- Identification of `error1DPade22 e` with the scalar Hencky strain error
$|\mathrm{henckyPade22}(e) - \frac{1}{2}\log(1 + 2e)|$. -/
theorem error1DPade22_eq_abs_henckyPade22_sub (e : ℝ) :
    error1DPade22 e = |Real.henckyPade22 e - (1 / 2 : ℝ) * Real.log (1 + 2 * e)| := by
  rw [error1DPade22, ← Real.half_mul_padeLog22_neg_two_mul, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Domination of the 1D error curve by the Kenney–Laub upper bound curve (Figure 5):
for $2 |e| < 1$, $E^{1D}_{[2/2]\log}(e) \le E^{\max}_{[2/2]\log}(|e|)$. -/
theorem error1DPade22_le {e : ℝ} (he : 2 * |e| < 1) :
    error1DPade22 e ≤ (1 / 2 : ℝ) * (Real.padeLog22 (2 * |e|) - Real.log (1 - 2 * |e|)) := by
  rw [error1DPade22_eq_abs_henckyPade22_sub]
  have hE : 2 * ‖e‖ < 1 := by simpa [Real.norm_eq_abs] using he
  have hKL := NormedRing.norm_henckyPade22Alg_sub_half_logOneSub_le (A := ℝ) (E := e) hE
  have hlog : NormedRing.logOneSub (-(2 * e)) = Real.log (1 + 2 * e) := by
    have habs : |-(2 * e)| < 1 := by
      rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact he
    simpa [sub_neg_eq_add] using NormedRing.logOneSub_real habs
  simpa [NormedRing.henckyPade22Alg_real, hlog, smul_eq_mul, Real.norm_eq_abs] using hKL

/-- Erratum counterexample for the un-negated sign in Eq. (22) (`eq:oned`): at $e = 1/4$,
$\frac{1}{2}|[2/2]_{\log}(2e) - \log(1 + 2e)|$ exceeds the Kenney–Laub bound
$\frac{1}{2}([2/2]_{\log}(2|e|) - \log(1 - 2|e|))$. -/
theorem unrepaired_error1DPade22_exceeds_bound :
    let e : ℝ := 1 / 4
    (1 / 2 : ℝ) * (Real.padeLog22 (2 * |e|) - Real.log (1 - 2 * |e|)) <
      (1 / 2 : ℝ) * |Real.padeLog22 (2 * e) - Real.log (1 + 2 * e)| := by
  intro e
  have hp : Real.padeLog22 (1 / 2) = -9 / 13 := by
    rw [Real.padeLog22_def]
    norm_num
  have habs_e : |e| = 1 / 4 := by norm_num [e]
  have h2e : 2 * e = 1 / 2 := by norm_num [e]
  have h1m : 1 - 2 * |e| = 1 / 2 := by norm_num [e]
  have h1p : 1 + 2 * e = 3 / 2 := by norm_num [e]
  rw [h1m, h1p, habs_e, h2e, hp]
  have hlog2 : Real.log 2 < 1 := by
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    linarith
  have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have habs_val : |-9 / 13 - Real.log (3 / 2 : ℝ)| = 9 / 13 + Real.log (3 / 2 : ℝ) := by
    rw [abs_of_neg (by linarith)]
    ring
  rw [hlog12, habs_val]
  linarith

/-! ### 3. Incompressible Finite-Strain Principal-Direction Analysis & Global Error Bound -/

/-- Third principal Green–Lagrange strain $E_3(E_1, E_2)$ determined by the incompressibility
constraint $\det(2\boldsymbol{E} + \boldsymbol{I}) = 1$ (Eq. (24) `eq:e3det`). -/
noncomputable def incompPrincipalE3 (e1 e2 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-1 + 1 / (1 + 2 * e1 + 2 * e2 + 4 * e1 * e2))

/-- Definitional unfolding of `incompPrincipalE3`. -/
theorem incompPrincipalE3_def (e1 e2 : ℝ) :
    incompPrincipalE3 e1 e2 =
      (1 / 2 : ℝ) * (-1 + 1 / (1 + 2 * e1 + 2 * e2 + 4 * e1 * e2)) := by
  rfl

@[simp, grind =]
theorem incompPrincipalE3_zero : incompPrincipalE3 0 0 = 0 := by
  norm_num [incompPrincipalE3]

/-- Exact diagonal incompressible Hencky strain tensor in principal directions (Eq. (23)
`eq:logstrain`). -/
noncomputable def incompExactHencky (e1 e2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal
    ![(1 / 2 : ℝ) * Real.log (2 * e1 + 1),
      (1 / 2 : ℝ) * Real.log (2 * e2 + 1),
      -(1 / 2 : ℝ) * Real.log (1 + 2 * e1 + 2 * e2 + 4 * e1 * e2)]

/-- Definitional unfolding of `incompExactHencky`. -/
theorem incompExactHencky_def (e1 e2 : ℝ) :
    incompExactHencky e1 e2 =
      Matrix.diagonal
        ![(1 / 2 : ℝ) * Real.log (2 * e1 + 1),
          (1 / 2 : ℝ) * Real.log (2 * e2 + 1),
          -(1 / 2 : ℝ) * Real.log (1 + 2 * e1 + 2 * e2 + 4 * e1 * e2)] := by
  rfl

@[simp, grind =]
theorem incompExactHencky_zero : incompExactHencky 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [incompExactHencky]

/-- Diagonal $[2/2]$ Padé Hencky strain tensor in incompressible principal directions (Eq. (25)
`eq:epsilon`). -/
noncomputable def incompPadeHencky (e1 e2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal
    ![Real.henckyPade22 e1,
      Real.henckyPade22 e2,
      Real.henckyPade22 (incompPrincipalE3 e1 e2)]

/-- Definitional unfolding of `incompPadeHencky`. -/
theorem incompPadeHencky_def (e1 e2 : ℝ) :
    incompPadeHencky e1 e2 =
      Matrix.diagonal
        ![Real.henckyPade22 e1,
          Real.henckyPade22 e2,
          Real.henckyPade22 (incompPrincipalE3 e1 e2)] := by
  rfl

@[simp, grind =]
theorem incompPadeHencky_zero : incompPadeHencky 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [incompPadeHencky]

/-- Frobenius norm error $\|\boldsymbol{\varepsilon}_{\mathrm{exact}} -
\boldsymbol{\varepsilon}_{[2/2]}\|_F$ between the exact incompressible Hencky strain and its
$[2/2]$ Padé approximant. -/
noncomputable def incompPadeErrorFrob (e1 e2 : ℝ) : ℝ :=
  Real.sqrt
    (frobeniusInner (incompExactHencky e1 e2 - incompPadeHencky e1 e2)
      (incompExactHencky e1 e2 - incompPadeHencky e1 e2))

/-- Definitional unfolding of `incompPadeErrorFrob`. -/
theorem incompPadeErrorFrob_def (e1 e2 : ℝ) :
    incompPadeErrorFrob e1 e2 =
      Real.sqrt
        (frobeniusInner (incompExactHencky e1 e2 - incompPadeHencky e1 e2)
          (incompExactHencky e1 e2 - incompPadeHencky e1 e2)) := by
  rfl

@[simp, grind =]
theorem incompPadeErrorFrob_zero : incompPadeErrorFrob 0 0 = 0 := by
  simp [incompPadeErrorFrob, frobeniusInner_eq_sum]

/-- Principal stretch identity $2 E_3 + 1 = ((2 E_1 + 1)(2 E_2 + 1))^{-1}$ for
`incompPrincipalE3`. -/
theorem two_mul_incompPrincipalE3_add_one {e1 e2 : ℝ}
    (h1 : 0 < 2 * e1 + 1) (h2 : 0 < 2 * e2 + 1) :
    2 * incompPrincipalE3 e1 e2 + 1 = 1 / ((2 * e1 + 1) * (2 * e2 + 1)) := by
  have hprod : (2 * e1 + 1) * (2 * e2 + 1) = 1 + 2 * e1 + 2 * e2 + 4 * e1 * e2 := by ring
  have hpos : 0 < 1 + 2 * e1 + 2 * e2 + 4 * e1 * e2 := hprod ▸ mul_pos h1 h2
  rw [incompPrincipalE3, hprod]
  field_simp [hpos.ne']
  ring

/-- Positivity of the third principal squared stretch $2 E_3 + 1 > 0$. -/
theorem incompPrincipalE3_stretch_pos {e1 e2 : ℝ}
    (h1 : 0 < 2 * e1 + 1) (h2 : 0 < 2 * e2 + 1) :
    0 < 2 * incompPrincipalE3 e1 e2 + 1 := by
  rw [two_mul_incompPrincipalE3_add_one h1 h2]
  exact div_pos zero_lt_one (mul_pos h1 h2)

/-- Incompressibility product identity $(2E_1 + 1)(2E_2 + 1)(2E_3 + 1) = 1$. -/
theorem incompPrincipalE3_mul_eq_one {e1 e2 : ℝ}
    (h1 : 0 < 2 * e1 + 1) (h2 : 0 < 2 * e2 + 1) :
    (2 * e1 + 1) * (2 * e2 + 1) * (2 * incompPrincipalE3 e1 e2 + 1) = 1 := by
  rw [two_mul_incompPrincipalE3_add_one h1 h2]
  have hne : (2 * e1 + 1) * (2 * e2 + 1) ≠ 0 := (mul_pos h1 h2).ne'
  exact mul_one_div_cancel hne

/-- Incompressibility determinant identity
$\det(2\,\mathrm{diag}(E_1, E_2, E_3) + \boldsymbol{I}) = 1$. -/
theorem det_two_smul_incompDiagonal_add_one {e1 e2 : ℝ}
    (h1 : 0 < 2 * e1 + 1) (h2 : 0 < 2 * e2 + 1) :
    Matrix.det ((2 : ℝ) • Matrix.diagonal ![e1, e2, incompPrincipalE3 e1 e2] + 1) = 1 := by
  have hdiag : (2 : ℝ) • Matrix.diagonal ![e1, e2, incompPrincipalE3 e1 e2] + 1 =
      Matrix.diagonal ![2 * e1 + 1, 2 * e2 + 1, 2 * incompPrincipalE3 e1 e2 + 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_three]
  exact incompPrincipalE3_mul_eq_one h1 h2

/-- Logarithm consistency of the third incompressible principal strain:
$\log(2E_3 + 1) = -\log(1 + 2E_1 + 2E_2 + 4E_1 E_2)$. -/
theorem log_two_mul_incompPrincipalE3_add_one {e1 e2 : ℝ}
    (h1 : 0 < 2 * e1 + 1) (h2 : 0 < 2 * e2 + 1) :
    Real.log (2 * incompPrincipalE3 e1 e2 + 1) =
      -Real.log (1 + 2 * e1 + 2 * e2 + 4 * e1 * e2) := by
  have hprod : (2 * e1 + 1) * (2 * e2 + 1) = 1 + 2 * e1 + 2 * e2 + 4 * e1 * e2 := by ring
  rw [two_mul_incompPrincipalE3_add_one h1 h2, hprod, one_div, Real.log_inv]

/-- Exact tracelessness (isochoric Hencky strain) of `incompExactHencky e1 e2` whenever
$2 E_1 + 1 > 0$ and $2 E_2 + 1 > 0$. -/
theorem trace_incompExactHencky {e1 e2 : ℝ}
    (h1 : 0 < 2 * e1 + 1) (h2 : 0 < 2 * e2 + 1) :
    Matrix.trace (incompExactHencky e1 e2) = 0 := by
  have hprod : (2 * e1 + 1) * (2 * e2 + 1) = 1 + 2 * e1 + 2 * e2 + 4 * e1 * e2 := by ring
  rw [incompExactHencky, Matrix.trace_diagonal, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← hprod, Real.log_mul h1.ne' h2.ne']
  ring

/-- Action of `matrixHenckyPade22` on nonsingular diagonal $3 \times 3$ matrices. -/
theorem matrixHenckyPade22_diagonal {v : Fin 3 → ℝ}
    (hv : ∀ i, 2 * v i ^ 2 + 6 * v i + 3 ≠ 0) :
    matrixHenckyPade22 (Matrix.diagonal v) = Matrix.diagonal (fun i ↦ Real.henckyPade22 (v i)) := by
  have hsq : Matrix.diagonal v * Matrix.diagonal v = Matrix.diagonal (fun i ↦ v i ^ 2) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1 with i
    ring
  have hnum : (3 : ℝ) • (Matrix.diagonal v * Matrix.diagonal v + Matrix.diagonal v) =
      Matrix.diagonal (fun i ↦ 3 * (v i ^ 2 + v i)) := by
    rw [hsq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hden : (2 : ℝ) • (Matrix.diagonal v * Matrix.diagonal v) + (6 : ℝ) • Matrix.diagonal v +
      (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun i ↦ 2 * v i ^ 2 + 6 * v i + 3) := by
    rw [hsq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hden_inv : (Matrix.diagonal (fun i ↦ 2 * v i ^ 2 + 6 * v i + 3))⁻¹ =
      Matrix.diagonal (fun i ↦ (2 * v i ^ 2 + 6 * v i + 3)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1 with i
    exact mul_inv_cancel₀ (hv i)
  rw [matrixHenckyPade22_def, hnum, hden, hden_inv, Matrix.diagonal_mul_diagonal]
  congr 1 with i
  rw [Real.henckyPade22_def, div_eq_mul_inv]

/-- Agreement of `matrixHenckyPade22` on diagonal incompressible strain matrices with
`incompPadeHencky` (Eq. (25) `eq:epsilon`). -/
theorem matrixHenckyPade22_incompDiagonal {e1 e2 : ℝ}
    (h1 : 0 < 2 * e1 + 1) (h2 : 0 < 2 * e2 + 1) :
    matrixHenckyPade22 (Matrix.diagonal ![e1, e2, incompPrincipalE3 e1 e2]) =
      incompPadeHencky e1 e2 := by
  have h3 := incompPrincipalE3_stretch_pos h1 h2
  have hv : ∀ i : Fin 3,
      2 * (![e1, e2, incompPrincipalE3 e1 e2] i) ^ 2 +
        6 * (![e1, e2, incompPrincipalE3 e1 e2] i) + 3 ≠ 0 := by
    intro i
    fin_cases i
    · exact (Real.henckyPade22Denom_pos_of_gt_neg_half (by linarith : (-1 : ℝ) / 2 < e1)).ne'
    · exact (Real.henckyPade22Denom_pos_of_gt_neg_half (by linarith : (-1 : ℝ) / 2 < e2)).ne'
    · exact (Real.henckyPade22Denom_pos_of_gt_neg_half
        (by linarith : (-1 : ℝ) / 2 < incompPrincipalE3 e1 e2)).ne'
  rw [matrixHenckyPade22_diagonal hv, incompPadeHencky]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- Planar/uniaxial exact trace preservation of the $[2/2]$ Padé Hencky strain:
when $E_2 = 0$ and $2 E_1 + 1 > 0$, $\mathrm{tr}(\mathrm{incompPadeHencky}(E_1, 0)) = 0$. -/
theorem trace_incompPadeHencky_zero_right {e1 : ℝ} (h1 : 0 < 2 * e1 + 1) :
    Matrix.trace (incompPadeHencky e1 0) = 0 := by
  rw [incompPadeHencky, Matrix.trace_diagonal, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.henckyPade22_zero,
    add_zero]
  have h3 : 2 * incompPrincipalE3 e1 0 + 1 = (2 * e1 + 1)⁻¹ := by
    have h := two_mul_incompPrincipalE3_add_one h1 (by norm_num : (0 : ℝ) < 2 * 0 + 1)
    simpa [one_div] using h
  rw [Real.henckyPade22_eq_half_padeLog22AtOne, Real.henckyPade22_eq_half_padeLog22AtOne,
    h3, Real.padeLog22AtOne_inv h1]
  ring

private lemma scalarHenckyError_eq_half_abs_padeLog22AtOne {e : ℝ} (he : 0 < 2 * e + 1) :
    |(1 / 2 : ℝ) * Real.log (2 * e + 1) - Real.henckyPade22 e| =
      (1 / 2 : ℝ) * (Real.log (max (2 * e + 1) (2 * e + 1)⁻¹) -
        Real.padeLog22AtOne (max (2 * e + 1) (2 * e + 1)⁻¹)) := by
  rw [Real.henckyPade22_eq_half_padeLog22AtOne, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  set x : ℝ := 2 * e + 1
  rcases le_total 1 x with hx1 | hx1
  · have hxinv : x⁻¹ ≤ x := by
      calc x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
        _ ≤ x := hx1
    rw [max_eq_left hxinv]
    have hnonneg : 0 ≤ Real.log x - Real.padeLog22AtOne x := by
      have h := Real.strictMonoOn_log_sub_padeLog22AtOne.monotoneOn
        (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) he hx1
      simp only [Real.log_one, Real.padeLog22AtOne_one, sub_self] at h
      exact h
    exact abs_of_nonneg hnonneg
  · have hxinv : x ≤ x⁻¹ := by
      have h1inv : 1 ≤ x⁻¹ := one_le_inv₀ he |>.mpr hx1
      exact hx1.trans h1inv
    rw [max_eq_right hxinv]
    have hle : Real.log x - Real.padeLog22AtOne x ≤ 0 := by
      have h := Real.strictMonoOn_log_sub_padeLog22AtOne.monotoneOn
        he (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) hx1
      simp only [Real.log_one, Real.padeLog22AtOne_one, sub_self] at h
      exact h
    rw [abs_of_nonpos hle, Real.log_inv, Real.padeLog22AtOne_inv he]
    ring

private lemma scalarHenckyError_le_of_bounds {e y : ℝ}
    (he : 0 < 2 * e + 1) (hy : 1 ≤ y) (hle : 2 * e + 1 ≤ y) (hinv : (2 * e + 1)⁻¹ ≤ y) :
    |(1 / 2 : ℝ) * Real.log (2 * e + 1) - Real.henckyPade22 e| ≤
      (1 / 2 : ℝ) * (Real.log y - Real.padeLog22AtOne y) := by
  rw [scalarHenckyError_eq_half_abs_padeLog22AtOne he]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hmax_pos : 0 < max (2 * e + 1) (2 * e + 1)⁻¹ := lt_max_of_lt_left he
  have hmax_le : max (2 * e + 1) (2 * e + 1)⁻¹ ≤ y := max_le hle hinv
  exact Real.strictMonoOn_log_sub_padeLog22AtOne.monotoneOn hmax_pos
    (lt_of_lt_of_le zero_lt_one hy) hmax_le

/-- Explicit sum-of-squares formula for `incompPadeErrorFrob` whenever $2 E_1 + 1 > 0$ and
$2 E_2 + 1 > 0$. -/
theorem incompPadeErrorFrob_eq_sqrt {e1 e2 : ℝ}
    (h1 : 0 < 2 * e1 + 1) (h2 : 0 < 2 * e2 + 1) :
    incompPadeErrorFrob e1 e2 =
      Real.sqrt
        (((1 / 2 : ℝ) * Real.log (2 * e1 + 1) - Real.henckyPade22 e1) ^ 2 +
          ((1 / 2 : ℝ) * Real.log (2 * e2 + 1) - Real.henckyPade22 e2) ^ 2 +
          ((1 / 2 : ℝ) * Real.log (2 * incompPrincipalE3 e1 e2 + 1) -
            Real.henckyPade22 (incompPrincipalE3 e1 e2)) ^ 2) := by
  rw [incompPadeErrorFrob_def, frobeniusInner_eq_sum]
  simp only [Fin.sum_univ_three, Matrix.sub_apply, incompExactHencky, incompPadeHencky,
    Matrix.diagonal_apply, reduceIte, Fin.isValue, Fin.reduceEq, sub_zero, mul_zero, add_zero,
    zero_add]
  rw [log_two_mul_incompPrincipalE3_add_one h1 h2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  ring

/-- Global Frobenius error maximizer theorem on $[-0.25, 0.65]^2$: for all
$E_1, E_2 \in [-0.25, 0.65]$, the incompressible $[2/2]$ Padé Hencky error attains its global
maximum at the biaxial tension corner $(0.65, 0.65)$. -/
theorem incompPadeErrorFrob_le_corner {e1 e2 : ℝ}
    (he1 : e1 ∈ Set.Icc (-0.25 : ℝ) 0.65) (he2 : e2 ∈ Set.Icc (-0.25 : ℝ) 0.65) :
    incompPadeErrorFrob e1 e2 ≤ incompPadeErrorFrob (65 / 100) (65 / 100) := by
  have hx1_lo : (1 / 2 : ℝ) ≤ 2 * e1 + 1 := by linarith [he1.1]
  have hx1_hi : 2 * e1 + 1 ≤ 23 / 10 := by linarith [he1.2]
  have hx2_lo : (1 / 2 : ℝ) ≤ 2 * e2 + 1 := by linarith [he2.1]
  have hx2_hi : 2 * e2 + 1 ≤ 23 / 10 := by linarith [he2.2]
  have h1 : 0 < 2 * e1 + 1 := by linarith
  have h2 : 0 < 2 * e2 + 1 := by linarith
  have hc : 0 < 2 * (65 / 100 : ℝ) + 1 := by norm_num
  have hx1_inv : (2 * e1 + 1)⁻¹ ≤ 23 / 10 := by
    calc (2 * e1 + 1)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hx1_lo
      _ ≤ 23 / 10 := by norm_num
  have hx2_inv : (2 * e2 + 1)⁻¹ ≤ 23 / 10 := by
    calc (2 * e2 + 1)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hx2_lo
      _ ≤ 23 / 10 := by norm_num
  have hx3_pos := incompPrincipalE3_stretch_pos h1 h2
  have hx3_eq := two_mul_incompPrincipalE3_add_one h1 h2
  have hx3_hi : 2 * incompPrincipalE3 e1 e2 + 1 ≤ 529 / 100 := by
    rw [hx3_eq, one_div]
    have hprod_lo : (1 / 4 : ℝ) ≤ (2 * e1 + 1) * (2 * e2 + 1) := by nlinarith
    calc ((2 * e1 + 1) * (2 * e2 + 1))⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hprod_lo
      _ ≤ 529 / 100 := by norm_num
  have hx3_inv : (2 * incompPrincipalE3 e1 e2 + 1)⁻¹ ≤ 529 / 100 := by
    rw [hx3_eq, one_div, inv_inv]
    nlinarith
  have hd1 : |(1 / 2 : ℝ) * Real.log (2 * e1 + 1) - Real.henckyPade22 e1| ≤
      (1 / 2 : ℝ) * (Real.log (23 / 10) - Real.padeLog22AtOne (23 / 10)) :=
    scalarHenckyError_le_of_bounds h1 (by norm_num) hx1_hi hx1_inv
  have hd2 : |(1 / 2 : ℝ) * Real.log (2 * e2 + 1) - Real.henckyPade22 e2| ≤
      (1 / 2 : ℝ) * (Real.log (23 / 10) - Real.padeLog22AtOne (23 / 10)) :=
    scalarHenckyError_le_of_bounds h2 (by norm_num) hx2_hi hx2_inv
  have hd3 : |(1 / 2 : ℝ) * Real.log (2 * incompPrincipalE3 e1 e2 + 1) -
        Real.henckyPade22 (incompPrincipalE3 e1 e2)| ≤
      (1 / 2 : ℝ) * (Real.log (529 / 100) - Real.padeLog22AtOne (529 / 100)) :=
    scalarHenckyError_le_of_bounds hx3_pos (by norm_num) hx3_hi hx3_inv
  have hc_abs : |(1 / 2 : ℝ) * Real.log (2 * (65 / 100 : ℝ) + 1) -
        Real.henckyPade22 (65 / 100)| =
      (1 / 2 : ℝ) * (Real.log (23 / 10) - Real.padeLog22AtOne (23 / 10)) := by
    rw [scalarHenckyError_eq_half_abs_padeLog22AtOne hc]
    have h23 : 2 * (65 / 100 : ℝ) + 1 = 23 / 10 := by norm_num
    have hmax : max (23 / 10 : ℝ) (23 / 10)⁻¹ = 23 / 10 := max_eq_left (by norm_num)
    rw [h23, hmax]
  have hc3_abs : |(1 / 2 : ℝ) * Real.log (2 * incompPrincipalE3 (65 / 100) (65 / 100) + 1) -
        Real.henckyPade22 (incompPrincipalE3 (65 / 100) (65 / 100))| =
      (1 / 2 : ℝ) * (Real.log (529 / 100) - Real.padeLog22AtOne (529 / 100)) := by
    have hc3 := incompPrincipalE3_stretch_pos hc hc
    rw [scalarHenckyError_eq_half_abs_padeLog22AtOne hc3]
    have h529 : 2 * incompPrincipalE3 (65 / 100) (65 / 100) + 1 = (529 / 100 : ℝ)⁻¹ := by
      rw [two_mul_incompPrincipalE3_add_one hc hc]
      norm_num
    have hmax : max (529 / 100 : ℝ)⁻¹ ((529 / 100 : ℝ)⁻¹)⁻¹ = 529 / 100 := by
      rw [inv_inv]
      exact max_eq_right (by norm_num)
    rw [h529, hmax]
  rw [incompPadeErrorFrob_eq_sqrt h1 h2, incompPadeErrorFrob_eq_sqrt hc hc]
  refine Real.sqrt_le_sqrt ?_
  have hsq1 : ((1 / 2 : ℝ) * Real.log (2 * e1 + 1) - Real.henckyPade22 e1) ^ 2 ≤
      ((1 / 2 : ℝ) * Real.log (2 * (65 / 100 : ℝ) + 1) - Real.henckyPade22 (65 / 100)) ^ 2 := by
    rw [← sq_abs, ← sq_abs ((1 / 2 : ℝ) * Real.log (2 * (65 / 100 : ℝ) + 1) - _), hc_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
  have hsq2 : ((1 / 2 : ℝ) * Real.log (2 * e2 + 1) - Real.henckyPade22 e2) ^ 2 ≤
      ((1 / 2 : ℝ) * Real.log (2 * (65 / 100 : ℝ) + 1) - Real.henckyPade22 (65 / 100)) ^ 2 := by
    rw [← sq_abs, ← sq_abs ((1 / 2 : ℝ) * Real.log (2 * (65 / 100 : ℝ) + 1) - _), hc_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd2 2
  have hsq3 : ((1 / 2 : ℝ) * Real.log (2 * incompPrincipalE3 e1 e2 + 1) -
        Real.henckyPade22 (incompPrincipalE3 e1 e2)) ^ 2 ≤
      ((1 / 2 : ℝ) * Real.log (2 * incompPrincipalE3 (65 / 100) (65 / 100) + 1) -
        Real.henckyPade22 (incompPrincipalE3 (65 / 100) (65 / 100))) ^ 2 := by
    rw [← sq_abs, ← sq_abs ((1 / 2 : ℝ) * Real.log _ - _), hc3_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hd3 2
  linarith

/-- Sharp upper bound on the scalar $[2/2]$ Padé logarithm error for all $u \ge 1$:
$\log(u) - \mathrm{padeLog22AtOne}(u) \le (u - 1)^5 / 180$. -/
theorem log_sub_padeLog22AtOne_le {u : ℝ} (hu : 1 ≤ u) :
    Real.log u - Real.padeLog22AtOne u ≤ (u - 1) ^ 5 / 180 := by
  let g : ℝ → ℝ := fun t ↦ (Real.log t - Real.padeLog22AtOne t) - (t - 1) ^ 5 / 180
  have hg_diff : ∀ t ∈ Set.Ici (1 : ℝ),
      HasDerivAt g ((t - 1) ^ 4 / (t * (t ^ 2 + 4 * t + 1) ^ 2) - (t - 1) ^ 4 / 36) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hlog := Real.hasDerivAt_log_sub_padeLog22AtOne ht0
    have hpoly : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 5 / 180) ((t - 1) ^ 4 / 36) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have hpow : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 5) (5 * (t - 1) ^ 4 * 1) t :=
        hsub.pow 5
      convert hpow.div_const 180 using 1
      ring
    exact hlog.sub hpoly
  have hg_anti : AntitoneOn g (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
    · intro t ht
      exact (hg_diff t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hg_diff t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht1 : 1 ≤ t := (interior_subset ht)
      rw [(hg_diff t ht1).deriv]
      have hquad : 6 ≤ t ^ 2 + 4 * t + 1 := by nlinarith
      have hquad2 : 36 ≤ (t ^ 2 + 4 * t + 1) ^ 2 := by nlinarith
      have hden_ge : 36 ≤ t * (t ^ 2 + 4 * t + 1) ^ 2 := by nlinarith
      have hinv : (t * (t ^ 2 + 4 * t + 1) ^ 2)⁻¹ ≤ (36 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) hden_ge
      have hpow4 : 0 ≤ (t - 1) ^ 4 := by
        rw [show (t - 1) ^ 4 = ((t - 1) ^ 2) ^ 2 by ring]
        exact sq_nonneg _
      have hdiff : (t - 1) ^ 4 / (t * (t ^ 2 + 4 * t + 1) ^ 2) - (t - 1) ^ 4 / 36 =
          (t - 1) ^ 4 * ((t * (t ^ 2 + 4 * t + 1) ^ 2)⁻¹ - 36⁻¹) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_sub]
      rw [hdiff]
      exact mul_nonpos_of_nonneg_of_nonpos hpow4 (sub_nonpos.mpr hinv)
  have hle := hg_anti (show (1 : ℝ) ∈ Set.Ici 1 by norm_num) hu hu
  have hg1 : g 1 = 0 := by simp [g]
  dsimp only [g] at hle hg1
  linarith

private lemma log_23_div_10_bounds :
    (83289 / 100000 : ℝ) < Real.log (23 / 10) ∧ Real.log (23 / 10) < (83292 / 100000 : ℝ) := by
  have hdecomp : (23 / 10 : ℝ) = (23 / 20) * (5 / 4) ^ 3 * (128 / 125) := by norm_num
  have hlog : Real.log (23 / 10) =
      Real.log (23 / 20) + 3 * Real.log (5 / 4) + Real.log (128 / 125) := by
    rw [hdecomp, Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hlo1 := Real.padeLog22AtOne_lt_log (by norm_num : (1 : ℝ) < 23 / 20)
  have hlo2 := Real.padeLog22AtOne_lt_log (by norm_num : (1 : ℝ) < 5 / 4)
  have hlo3 := Real.padeLog22AtOne_lt_log (by norm_num : (1 : ℝ) < 128 / 125)
  have hhi1 := log_sub_padeLog22AtOne_le (by norm_num : (1 : ℝ) ≤ 23 / 20)
  have hhi2 := log_sub_padeLog22AtOne_le (by norm_num : (1 : ℝ) ≤ 5 / 4)
  have hhi3 := log_sub_padeLog22AtOne_le (by norm_num : (1 : ℝ) ≤ 128 / 125)
  have hp1 : Real.padeLog22AtOne (23 / 20) = 129 / 923 := by
    rw [Real.padeLog22AtOne_def]; norm_num
  have hp2 : Real.padeLog22AtOne (5 / 4) = 27 / 121 := by
    rw [Real.padeLog22AtOne_def]; norm_num
  have hp3 : Real.padeLog22AtOne (128 / 125) = 759 / 32003 := by
    rw [Real.padeLog22AtOne_def]; norm_num
  rw [hlog]
  constructor <;> linarith

private lemma corner_error_sq_eq :
    incompPadeErrorFrob (65 / 100) (65 / 100) ^ 2 =
      ((Real.log (23 / 10) - Real.padeLog22AtOne (23 / 10)) ^ 2 / 2 +
        (2 * Real.log (23 / 10) - Real.padeLog22AtOne (529 / 100)) ^ 2 / 4) ∧
    frobeniusInner (incompExactHencky (65 / 100) (65 / 100))
        (incompExactHencky (65 / 100) (65 / 100)) =
      (3 / 2 : ℝ) * (Real.log (23 / 10)) ^ 2 := by
  have hc : 0 < 2 * (65 / 100 : ℝ) + 1 := by norm_num
  have he3_eq : 2 * incompPrincipalE3 (65 / 100) (65 / 100) + 1 = (529 / 100 : ℝ)⁻¹ := by
    rw [two_mul_incompPrincipalE3_add_one hc hc]
    norm_num
  have h529 :
      1 + 2 * (65 / 100 : ℝ) + 2 * (65 / 100) + 4 * (65 / 100) * (65 / 100) = 529 / 100 := by
    norm_num
  have hlog529 : Real.log (529 / 100) = 2 * Real.log (23 / 10) := by
    rw [show (529 / 100 : ℝ) = (23 / 10) ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hd1 : (1 / 2 : ℝ) * Real.log (2 * (65 / 100 : ℝ) + 1) - Real.henckyPade22 (65 / 100) =
      (1 / 2 : ℝ) * (Real.log (23 / 10) - Real.padeLog22AtOne (23 / 10)) := by
    rw [Real.henckyPade22_eq_half_padeLog22AtOne]
    norm_num
    ring
  have hd3 : (1 / 2 : ℝ) * Real.log (2 * incompPrincipalE3 (65 / 100) (65 / 100) + 1) -
        Real.henckyPade22 (incompPrincipalE3 (65 / 100) (65 / 100)) =
      -(1 / 2 : ℝ) * (2 * Real.log (23 / 10) - Real.padeLog22AtOne (529 / 100)) := by
    rw [Real.henckyPade22_eq_half_padeLog22AtOne, he3_eq, Real.log_inv,
      Real.padeLog22AtOne_inv (by norm_num), hlog529]
    ring
  constructor
  · rw [incompPadeErrorFrob_eq_sqrt hc hc, Real.sq_sqrt (by positivity), hd1, hd3]
    ring
  · rw [frobeniusInner_eq_sum]
    simp only [Fin.sum_univ_three, incompExactHencky, Matrix.diagonal_apply, reduceIte,
      Fin.isValue, Fin.reduceEq, mul_zero, add_zero, zero_add]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show 2 * (65 / 100 : ℝ) + 1 = 23 / 10 by norm_num, h529, hlog529]
    ring

private lemma corner_error_sq_rational_bounds :
    ((83289 / 100000 : ℝ) - 1287 / 1549) ^ 2 / 2 +
        (2 * (83289 / 100000 : ℝ) - 269841 / 167147) ^ 2 / 4 <
      incompPadeErrorFrob (65 / 100) (65 / 100) ^ 2 ∧
    incompPadeErrorFrob (65 / 100) (65 / 100) ^ 2 <
      ((83292 / 100000 : ℝ) - 1287 / 1549) ^ 2 / 2 +
        (2 * (83292 / 100000 : ℝ) - 269841 / 167147) ^ 2 / 4 := by
  obtain ⟨hlo, hhi⟩ := log_23_div_10_bounds
  obtain ⟨hsq_err, _⟩ := corner_error_sq_eq
  have hp1 : Real.padeLog22AtOne (23 / 10) = 1287 / 1549 := by
    rw [Real.padeLog22AtOne_def]; norm_num
  have hp2 : Real.padeLog22AtOne (529 / 100) = 269841 / 167147 := by
    rw [Real.padeLog22AtOne_def]; norm_num
  have h1_pos : 0 < (83289 / 100000 : ℝ) - 1287 / 1549 := by norm_num
  have h2_pos : 0 < 2 * (83289 / 100000 : ℝ) - 269841 / 167147 := by norm_num
  have h1_sq_lo : ((83289 / 100000 : ℝ) - 1287 / 1549) ^ 2 <
      (Real.log (23 / 10) - Real.padeLog22AtOne (23 / 10)) ^ 2 := by
    rw [hp1]
    exact pow_lt_pow_left₀ (by linarith) h1_pos.le (by norm_num)
  have h1_sq_hi : (Real.log (23 / 10) - Real.padeLog22AtOne (23 / 10)) ^ 2 <
      ((83292 / 100000 : ℝ) - 1287 / 1549) ^ 2 := by
    rw [hp1]
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  have h2_sq_lo : (2 * (83289 / 100000 : ℝ) - 269841 / 167147) ^ 2 <
      (2 * Real.log (23 / 10) - Real.padeLog22AtOne (529 / 100)) ^ 2 := by
    rw [hp2]
    exact pow_lt_pow_left₀ (by linarith) h2_pos.le (by norm_num)
  have h2_sq_hi : (2 * Real.log (23 / 10) - Real.padeLog22AtOne (529 / 100)) ^ 2 <
      (2 * (83292 / 100000 : ℝ) - 269841 / 167147) ^ 2 := by
    rw [hp2]
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  rw [hsq_err]
  constructor <;> linarith

/-- Sharp absolute error bounds at the global maximizer $(0.65, 0.65)$, confirming the
paper's value $0.0258$ (lines 590–592):
$0.0257 < \mathrm{incompPadeErrorFrob}(0.65, 0.65) < 0.0258$. -/
theorem incompPadeErrorFrob_corner_bounds :
    (257 / 10000 : ℝ) < incompPadeErrorFrob (65 / 100) (65 / 100) ∧
      incompPadeErrorFrob (65 / 100) (65 / 100) < (258 / 10000 : ℝ) := by
  obtain ⟨hlo_sq, hhi_sq⟩ := corner_error_sq_rational_bounds
  have hrat_lo : (257 / 10000 : ℝ) ^ 2 <
      ((83289 / 100000 : ℝ) - 1287 / 1549) ^ 2 / 2 +
        (2 * (83289 / 100000 : ℝ) - 269841 / 167147) ^ 2 / 4 := by
    norm_num
  have hrat_hi :
      ((83292 / 100000 : ℝ) - 1287 / 1549) ^ 2 / 2 +
          (2 * (83292 / 100000 : ℝ) - 269841 / 167147) ^ 2 / 4 <
        (258 / 10000 : ℝ) ^ 2 := by
    norm_num
  have hnn : 0 ≤ incompPadeErrorFrob (65 / 100) (65 / 100) := Real.sqrt_nonneg _
  constructor
  · exact (sq_lt_sq₀ (by norm_num) hnn).mp (lt_trans hrat_lo hlo_sq)
  · exact (sq_lt_sq₀ hnn (by norm_num)).mp (lt_trans hhi_sq hrat_hi)

/-- Global uniform upper bound on $[-0.25, 0.65]^2$:
$\mathrm{incompPadeErrorFrob}(E_1, E_2) < 0.0258$ everywhere on $[-0.25, 0.65]^2$. -/
theorem incompPadeErrorFrob_le_of_mem_domain {e1 e2 : ℝ}
    (he1 : e1 ∈ Set.Icc (-0.25 : ℝ) 0.65) (he2 : e2 ∈ Set.Icc (-0.25 : ℝ) 0.65) :
    incompPadeErrorFrob e1 e2 < (258 / 10000 : ℝ) :=
  lt_of_le_of_lt (incompPadeErrorFrob_le_corner he1 he2) incompPadeErrorFrob_corner_bounds.2

/-- Sharp relative error bounds at the global maximizer $(0.65, 0.65)$, confirming the paper's
relative error $2.52\%$ (line 592) to three significant digits:
$2.52\% < e_{\mathrm{Frob}} / \|\boldsymbol{\varepsilon}_{\mathrm{exact}}\|_F < 2.53\%$. -/
theorem incompPadeRelError_corner_bounds :
    let err := incompPadeErrorFrob (65 / 100) (65 / 100)
    let exactNorm := Real.sqrt (frobeniusInner (incompExactHencky (65 / 100) (65 / 100))
      (incompExactHencky (65 / 100) (65 / 100)))
    (252 / 10000 : ℝ) < err / exactNorm ∧ err / exactNorm < (253 / 10000 : ℝ) := by
  intro err exactNorm
  obtain ⟨hlo, hhi⟩ := log_23_div_10_bounds
  obtain ⟨_, hsq_norm⟩ := corner_error_sq_eq
  obtain ⟨herr_lo, herr_hi⟩ := corner_error_sq_rational_bounds
  have hlog_sq_lo : (83289 / 100000 : ℝ) ^ 2 < (Real.log (23 / 10)) ^ 2 :=
    pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have hlog_sq_hi : (Real.log (23 / 10)) ^ 2 < (83292 / 100000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hhi (by linarith) (by norm_num)
  have hnorm_pos : 0 < exactNorm :=
    Real.sqrt_pos.mpr (by rw [hsq_norm]; nlinarith)
  have hnorm_eq : exactNorm ^ 2 = (3 / 2 : ℝ) * (Real.log (23 / 10)) ^ 2 := by
    have hnn : 0 ≤ frobeniusInner (incompExactHencky (65 / 100) (65 / 100))
        (incompExactHencky (65 / 100) (65 / 100)) := by
      rw [hsq_norm]; positivity
    rw [Real.sq_sqrt hnn, hsq_norm]
  have hrat_lo : (252 / 10000 : ℝ) ^ 2 * ((3 / 2 : ℝ) * (83292 / 100000 : ℝ) ^ 2) <
      ((83289 / 100000 : ℝ) - 1287 / 1549) ^ 2 / 2 +
        (2 * (83289 / 100000 : ℝ) - 269841 / 167147) ^ 2 / 4 := by
    norm_num
  have hrat_hi :
      ((83292 / 100000 : ℝ) - 1287 / 1549) ^ 2 / 2 +
          (2 * (83292 / 100000 : ℝ) - 269841 / 167147) ^ 2 / 4 <
        (253 / 10000 : ℝ) ^ 2 * ((3 / 2 : ℝ) * (83289 / 100000 : ℝ) ^ 2) := by
    norm_num
  have hnorm_sq_pos : 0 < exactNorm ^ 2 := sq_pos_of_pos hnorm_pos
  have hden_hi : (252 / 10000 : ℝ) ^ 2 * ((3 / 2 : ℝ) * (Real.log (23 / 10)) ^ 2) <
      (252 / 10000 : ℝ) ^ 2 * ((3 / 2 : ℝ) * (83292 / 100000 : ℝ) ^ 2) := by
    gcongr
  have hden_lo : (253 / 10000 : ℝ) ^ 2 * ((3 / 2 : ℝ) * (83289 / 100000 : ℝ) ^ 2) <
      (253 / 10000 : ℝ) ^ 2 * ((3 / 2 : ℝ) * (Real.log (23 / 10)) ^ 2) := by
    gcongr
  have hsq_rel_lo : (252 / 10000 : ℝ) ^ 2 < (err / exactNorm) ^ 2 := by
    rw [div_pow err exactNorm, lt_div_iff₀ hnorm_sq_pos, hnorm_eq]
    exact (hden_hi.trans hrat_lo).trans herr_lo
  have hsq_rel_hi : (err / exactNorm) ^ 2 < (253 / 10000 : ℝ) ^ 2 := by
    rw [div_pow err exactNorm, div_lt_iff₀ hnorm_sq_pos, hnorm_eq]
    exact (herr_hi.trans hrat_hi).trans hden_lo
  have hrel_nn : 0 ≤ err / exactNorm := div_nonneg (Real.sqrt_nonneg _) hnorm_pos.le
  constructor
  · exact (sq_lt_sq₀ (by norm_num) hrel_nn).mp hsq_rel_lo
  · exact (sq_lt_sq₀ hrel_nn (by norm_num)).mp hsq_rel_hi

end Papers.arxiv_2401_15962.CrystalPlasticity
