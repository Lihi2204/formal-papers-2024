module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Benzi, Daniele La Pegna, Paolo
   Maria Mariano, "Spectra and pseudospectra in the evaluation of material stability in phase
   field schemes", arXiv:2410.20570 (v1), https://arxiv.org/abs/2410.20570. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NormalityDistance
public import PaperLib.Analysis.Matrix.TransientGrowth.PseudospectrumTopology
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Papers.arxiv_2410_20570.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Pseudospectra, Departure from Normality, and Structured Perturbations

Formalization of Sections 6 and 8 of Benzi, La Pegna, and Mariano (`arXiv:2410.20570v1`) on
spectral stability versus amplified wave modes, eigenvector condition numbers, scalar measures of
departure from normality, complex $\varepsilon$-pseudospectra, scaled symmetric structured
pseudospectra of $9 \times 9$ evolution matrices, constitutive parameter perturbation splittings,
and robust stability hierarchies under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_20570.IsSpectrallyStable`, `IsSpectrallyUnstable`,
  `exists_amplified_mode_of_isSpectrallyUnstable`: spectral stability/instability criteria and
  exponential divergence of unstable eigenmodes.
- `Papers.arxiv_2410_20570.l2CondNumber_ge_one_and_eq_div_singularValues`,
  `exists_unitary_unit_eigenbasis_l2CondNumber_eq_one`,
  `mem_unitaryGroup_and_l2CondNumber_eq_one_of_normal_distinct_eigenvalues`,
  `commutatorDeparture_bounds_and_eq_zero_iff`, `henriciDeparture_schur_and_normal_sandwich`:
  eigenvector condition number $\kappa_2(V)$, normal eigenbasis conditioning, commutator and
  Henrici departures from normality, and Elsner–László bounds.
- `Papers.arxiv_2410_20570.mem_pseudospectrum_tfae`,
  `pseudospectrum_and_abscissa_of_isStarNormal`, `pseudospectrum_topology_and_components`,
  `pseudospectrum_conjTranspose_eq`, `pseudospectrum_blockDiag_eq`,
  `pseudospectrum_shift_scalar_eq`, `pseudospectrum_scale_and_double_eq`: equivalent definitions
  and topological/algebraic properties of $\sigma_\varepsilon(A)$.
- `Papers.arxiv_2410_20570.structuredPseudospectrum_of_nonpos`,
  `spectrum_subset_structuredPseudospectrum`, `structuredPseudospectrum_mono`,
  `star_image_structuredPseudospectrum`, `structuredPseudospectrum_subset_pseudospectrum`,
  `spectralAbscissa_le_structured_le_pseudospectralAbscissa`,
  `robust_stability_of_pseudospectralAbscissa_nonpos`: properties and abscissa hierarchy of
  $\sigma_\varepsilon^{\mathrm{Str}}(A)$.
- `Papers.arxiv_2410_20570.perturbationE1`, `perturbationE2`, `perturbationE3`,
  `isSymm_perturbationBlocks`, `waveMatrix9Complete_add_perturbation`,
  `l2_opNorm_structuredPerturbation_E1`, `l2_opNorm_structuredPerturbation_E2`,
  `l2_opNorm_structuredPerturbation_E3`, `l2_opNorm_chi_relative_perturbation`: constitutive
  perturbation splitting and exact Euclidean operator $2$-norm formulas.

## Source correspondence

- `MB_DLP_PMM.tex` (`arXiv:2410.20570v1`), Sections 6 & 8 (lines 715–881 & 1203–1220):
  - Section 6.1 (lines 717–729): spectral stability, amplified modes, and normal variation.
  - Section 6.2 (lines 730–774, Eqs. `\label{Commutator Departure from normality}`):
    $\kappa_2(V)$, $\mathrm{dep}^c(A)$,
    $\mathrm{dep}_{\mathrm{F}}^H(A)$, and $\mathrm{dist}_{\mathrm{F}}(A, \mathfrak{K})$ bounds.
  - Section 6.3 (lines 776–839, Eqs. `\label{prima definizione pseudospettro}`, and
    items 1–5): equivalent characterizations and five properties of $\sigma_\varepsilon(A)$.
  - Section 6.4 (lines 841–875, Eqs. `\label{A-Block matrix}`):
    $\sigma_\varepsilon^{\mathrm{Str}}(A) \subseteq
    \sigma_\varepsilon(A)$ and conjugate symmetry.
  - Section 6.5 (lines 878–881): linear splitting $A = A_0 + \tilde{A}$ and $\|\tilde{A}\|_2$.
  - Section 8 (lines 1203–1220): robust stability comparison of abscissas.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20570

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

section GeneralSquare

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Section 6.1: Spectral Stability, Instability, and Amplified Modes -/

/-- A real square matrix $A$ is spectrally stable if its spectral abscissa is nonpositive. -/
def IsSpectrallyStable (A : Matrix n n ℝ) : Prop := A.spectralAbscissa ≤ 0

theorem isSpectrallyStable_def (A : Matrix n n ℝ) :
    IsSpectrallyStable A = (A.spectralAbscissa ≤ 0) := by rfl

theorem isSpectrallyStable_iff_spectralAbscissa_nonpos {A : Matrix n n ℝ} :
    IsSpectrallyStable A ↔ A.spectralAbscissa ≤ 0 := by rfl

@[simp, grind =]
theorem isSpectrallyStable_iff [Nonempty n] {A : Matrix n n ℝ} :
    IsSpectrallyStable A ↔ ∀ z ∈ spectrum ℂ A.toComplex, z.re ≤ 0 := by
  rw [isSpectrallyStable_def, Matrix.spectralAbscissa_le_iff_forall_re_le]

theorem isSpectrallyStable_of_isHurwitzStable [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) : IsSpectrallyStable A :=
  isSpectrallyStable_iff_spectralAbscissa_nonpos.mpr
    ((Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero A).mp hA).le

/-- A real square matrix $A$ is spectrally unstable if its spectral abscissa is positive. -/
def IsSpectrallyUnstable (A : Matrix n n ℝ) : Prop := 0 < A.spectralAbscissa

theorem isSpectrallyUnstable_def (A : Matrix n n ℝ) :
    IsSpectrallyUnstable A = (0 < A.spectralAbscissa) := by rfl

theorem isSpectrallyUnstable_iff_spectralAbscissa_pos {A : Matrix n n ℝ} :
    IsSpectrallyUnstable A ↔ 0 < A.spectralAbscissa := by rfl

@[simp, grind =]
theorem isSpectrallyUnstable_iff [Nonempty n] {A : Matrix n n ℝ} :
    IsSpectrallyUnstable A ↔ ∃ z ∈ spectrum ℂ A.toComplex, 0 < z.re := by
  rw [isSpectrallyUnstable_def, ← not_le, Matrix.spectralAbscissa_le_iff_forall_re_le]
  push Not; rfl

theorem not_isSpectrallyStable_iff {A : Matrix n n ℝ} :
    ¬ IsSpectrallyStable A ↔ IsSpectrallyUnstable A := by
  rw [isSpectrallyStable_def, isSpectrallyUnstable_def, not_le]

/-- Every spectrally unstable real matrix on a nonempty index type admits an amplified mode
$q(t) = e^{z t} v$ solving $\dot{q}(t) = A q(t)$ with $\|q(t)\|_2 \to +\infty$. -/
theorem exists_amplified_mode_of_isSpectrallyUnstable [Nonempty n] {A : Matrix n n ℝ}
    (hA : IsSpectrallyUnstable A) :
    ∃ (v : EuclideanSpace ℂ n) (z : ℂ), v ≠ 0 ∧ z ∈ spectrum ℂ A.toComplex ∧ 0 < z.re ∧
      (∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)) • v)
          (A.toComplex.toEuclideanLin (Complex.exp (z * (t : ℂ)) • v)) t ∧
        deriv (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)) • v) t =
          A.toComplex.toEuclideanLin (Complex.exp (z * (t : ℂ)) • v)) ∧
      Tendsto (fun t : ℝ ↦ ‖Complex.exp (z * (t : ℂ)) • v‖) atTop atTop := by
  obtain ⟨z, hz, hz_pos⟩ := isSpectrallyUnstable_iff.mp hA
  have hdet : (z • (1 : Matrix n n ℂ) - A.toComplex).det = 0 := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero] using hz
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : EuclideanSpace ℂ n := WithLp.toLp 2 w
  have hv0 : v ≠ 0 := fun h ↦ hw0 (congrArg WithLp.ofLp h)
  have heig : A.toComplex.toEuclideanLin v = z • v := by
    apply WithLp.ofLp_injective 2
    exact (sub_eq_zero.mp (by simpa [sub_mulVec, smul_mulVec, one_mulVec] using hw)).symm
  refine ⟨v, z, hv0, hz, hz_pos, fun t ↦ ?_, ?_⟩
  · have hderiv : HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)) • v)
        (A.toComplex.toEuclideanLin (Complex.exp (z * (t : ℂ)) • v)) t := by
      have h1 := (((hasDerivAt_id t).ofReal_comp).const_mul z).cexp.smul_const v
      simpa only [id_eq, Complex.ofReal_one, mul_one, mul_smul, ← heig, ← map_smul] using h1
    exact ⟨hderiv, hderiv.deriv⟩
  · have hnorm : (fun t : ℝ ↦ ‖Complex.exp (z * (t : ℂ)) • v‖) =
        fun t : ℝ ↦ Real.exp (z.re * t) * ‖v‖ := by
      ext t
      rw [norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    rw [hnorm]
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hz_pos)).atTop_mul_const
      (norm_pos_iff.mpr hv0)

/-! ### Section 6.2: Eigenvector Condition Number and Departure from Normality -/

/-- Scale-invariant commutator departure $\mathrm{dep}^c(A)$ satisfies $0 \le \mathrm{dep}^c(A)
\le 1 \le \sqrt{2}$, is scale-invariant, and vanishes if and only if $A$ is normal. -/
theorem commutatorDeparture_bounds_and_eq_zero_iff (A : Matrix n n ℂ) :
    0 ≤ A.commutatorDeparture ∧ A.commutatorDeparture ≤ 1 ∧
      A.commutatorDeparture ≤ Real.sqrt 2 ∧ (A.commutatorDeparture = 0 ↔ IsStarNormal A) ∧
      ∀ c : ℂ, c ≠ 0 → (c • A).commutatorDeparture = A.commutatorDeparture :=
  ⟨A.commutatorDeparture_nonneg, A.commutatorDeparture_le_one, A.commutatorDeparture_le_sqrt_two,
    A.commutatorDeparture_eq_zero_iff_isStarNormal, fun _ hc ↦ A.commutatorDeparture_smul hc⟩

/-! ### Section 6.3: Equivalent Definitions and Properties of the Complex Pseudospectrum -/

/-- Equivalence of the resolvent-norm, matrix-perturbation, and minimal-singular-vector
characterizations of $\sigma_\varepsilon(A)$ for $\varepsilon > 0$. -/
theorem mem_pseudospectrum_tfae (A : Matrix n n ℂ) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    List.TFAE [
      z ∈ A.pseudospectrum ε,
      z ∈ spectrum ℂ A ∨ ε⁻¹ < ‖(z • (1 : Matrix n n ℂ) - A)⁻¹‖,
      ∃ E : Matrix n n ℂ, ‖E‖ < ε ∧ z ∈ spectrum ℂ (A + E),
      ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧
        ‖(z • (1 : Matrix n n ℂ) - A).toEuclideanLin v‖ < ε] := by
  tfae_have 1 ↔ 2 := by rw [Matrix.mem_pseudospectrum_iff]; exact and_iff_right hε
  tfae_have 1 ↔ 3 := Matrix.mem_pseudospectrum_iff_exists_add_spectrum
  tfae_have 1 ↔ 4 := by rw [Matrix.mem_pseudospectrum_iff_exists_norm_one]; exact and_iff_right hε
  tfae_finish

/-- For normal $A$ and $\varepsilon > 0$, $\sigma_\varepsilon(A)$ is the union of open
$\varepsilon$-balls around $\sigma(A)$ and $\alpha_\varepsilon(A) = \alpha(A) + \varepsilon$. -/
theorem pseudospectrum_and_abscissa_of_isStarNormal [Nonempty n] (A : Matrix n n ℂ)
    [IsStarNormal A] {ε : ℝ} (hε : 0 < ε) :
    A.pseudospectrum ε = (⋃ μ ∈ spectrum ℂ A, Metric.ball μ ε) ∧
      A.pseudospectralAbscissa ε = A.spectralAbscissa + ε := by
  have heq := A.pseudospectrum_eq_biUnion_ball_of_isStarNormal hε
  refine ⟨heq, le_antisymm ?_ (A.spectralAbscissa_add_le_pseudospectralAbscissa hε)⟩
  rw [Matrix.pseudospectralAbscissa_def]
  refine csSup_le ((A.nonempty_pseudospectrum hε).image Complex.re) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [heq, mem_iUnion₂] at hz
  obtain ⟨μ, hμ, hz_ball⟩ := hz
  rw [Metric.mem_ball, dist_eq_norm] at hz_ball
  have hre : z.re - μ.re ≤ ε :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm (z - μ)).trans hz_ball.le)
  have hμ_le : μ.re ≤ A.spectralAbscissa := by
    simpa [Matrix.toComplex_complex] using Matrix.re_le_spectralAbscissa (A := A) (by simpa)
  linarith

/-- For $\varepsilon > 0$, $\sigma_\varepsilon(A)$ is open, bounded, and nonempty, with at most
$|n|$ connected components, each containing at least one eigenvalue of $A$. -/
theorem pseudospectrum_topology_and_components [Nonempty n] (A : Matrix n n ℂ) {ε : ℝ}
    (hε : 0 < ε) :
    IsOpen (A.pseudospectrum ε) ∧ Bornology.IsBounded (A.pseudospectrum ε) ∧
      (A.pseudospectrum ε).Nonempty ∧
      (connectedComponentIn (A.pseudospectrum ε) '' A.pseudospectrum ε).ncard ≤ Fintype.card n ∧
      ∀ z ∈ A.pseudospectrum ε,
        ∃ μ ∈ spectrum ℂ A, μ ∈ connectedComponentIn (A.pseudospectrum ε) z :=
  ⟨A.isOpen_pseudospectrum ε, A.isBounded_pseudospectrum ε, A.nonempty_pseudospectrum hε,
    A.ncard_connectedComponents_pseudospectrum_le ε,
    fun _ hz ↦ A.exists_mem_spectrum_connectedComponentIn_pseudospectrum hz⟩

/-- Conjugate-transpose symmetry $\sigma_\varepsilon(A^*) = \overline{\sigma_\varepsilon(A)}$. -/
theorem pseudospectrum_conjTranspose_eq (A : Matrix n n ℂ) (ε : ℝ) :
    Aᴴ.pseudospectrum ε = star '' A.pseudospectrum ε :=
  A.pseudospectrum_conjTranspose ε

/-- Scalar shift covariance $\sigma_\varepsilon(A + h I) = h + \sigma_\varepsilon(A)$. -/
theorem pseudospectrum_shift_scalar_eq (A : Matrix n n ℂ) (h : ℂ) (ε : ℝ) :
    (A + h • 1).pseudospectrum ε = (h + ·) '' A.pseudospectrum ε :=
  A.pseudospectrum_add_smul_one h ε

/-- Nonzero scalar homogeneity $\sigma_{|h|\varepsilon}(h A) = h \sigma_\varepsilon(A)$ and
$\sigma_\varepsilon(2 A) = 2 \sigma_{\varepsilon / 2}(A)$. -/
theorem pseudospectrum_scale_and_double_eq (A : Matrix n n ℂ) (ε : ℝ) :
    (∀ h : ℂ, h ≠ 0 → (h • A).pseudospectrum (‖h‖ * ε) = (h * ·) '' A.pseudospectrum ε) ∧
      ((2 : ℂ) • A).pseudospectrum ε = ((2 : ℂ) * ·) '' A.pseudospectrum (ε / 2) :=
  ⟨fun _ hh ↦ A.pseudospectrum_smul hh ε, A.pseudospectrum_two_smul ε⟩

end GeneralSquare

/-- Block-diagonal union identity $\sigma_\varepsilon(A_1 \oplus A_2) =
\sigma_\varepsilon(A_1) \cup \sigma_\varepsilon(A_2)$. -/
theorem pseudospectrum_blockDiag_eq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A₁ : Matrix m m ℂ) (A₂ : Matrix n n ℂ) (ε : ℝ) :
    (Matrix.fromBlocks A₁ 0 0 A₂).pseudospectrum ε = A₁.pseudospectrum ε ∪ A₂.pseudospectrum ε :=
  Matrix.pseudospectrum_fromBlocks_zero A₁ A₂ ε

/-- For invertible $V \in M_d(\mathbb{C})$ ($d \neq 0$), $\kappa_2(V) \ge 1$ and
$\kappa_2(V) = s_{\max}(V) / s_{\min}(V)$. -/
theorem l2CondNumber_ge_one_and_eq_div_singularValues {d : ℕ} [NeZero d]
    {V : Matrix (Fin d) (Fin d) ℂ} (hV : IsUnit V) :
    1 ≤ V.l2CondNumber ∧
      V.l2CondNumber =
        (toEuclideanLin V).singularValues 0 / (toEuclideanLin V).singularValues (d - 1) :=
  ⟨Matrix.one_le_l2CondNumber hV, Matrix.l2CondNumber_eq_div_singularValues hV⟩

/-- Every normal matrix $A \in M_d(\mathbb{C})$ ($d \neq 0$) admits a unitary matrix $V$ of
unit-norm eigenvectors with $A = V \mathrm{diag}(\lambda) V^{-1}$ and $\kappa_2(V) = 1$. -/
theorem exists_unitary_unit_eigenbasis_l2CondNumber_eq_one {d : ℕ} [NeZero d]
    (A : Matrix (Fin d) (Fin d) ℂ) [IsStarNormal A] :
    ∃ (V : Matrix (Fin d) (Fin d) ℂ) (lam : Fin d → ℂ),
      V ∈ unitaryGroup (Fin d) ℂ ∧ IsUnit V ∧
      (∀ j : Fin d, ‖WithLp.toLp 2 (fun i ↦ V i j)‖ = 1) ∧
      A = V * diagonal lam * V⁻¹ ∧ V.l2CondNumber = 1 := by
  obtain ⟨V, hV, lam, hdiag⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star A).mp inferInstance
  have hV_unit : IsUnit V := ⟨⟨V, star V, hV.2, hV.1⟩, rfl⟩
  have hV_inv : V⁻¹ = star V := Matrix.inv_eq_right_inv hV.2
  refine ⟨V, lam, hV, hV_unit, fun j ↦ ?_, by rwa [hV_inv],
    Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup hV⟩
  have hcol : WithLp.toLp 2 (fun i ↦ V i j) =
      UnitaryGroup.toLinearIsometryEquiv ⟨V, hV⟩ (EuclideanSpace.single j 1) :=
    (UnitaryGroup.toLinearIsometryEquiv_single ⟨V, hV⟩ j).symm
  rw [hcol, LinearIsometryEquiv.norm_map]; simp [EuclideanSpace.single]

/-- If $A \in M_d(\mathbb{C})$ ($d \neq 0$) is normal with $d$ distinct eigenvalues and $V$ has
unit-norm columns satisfying $A V = V \mathrm{diag}(\lambda)$, then $V$ is unitary and
$\kappa_2(V) = 1$. -/
theorem mem_unitaryGroup_and_l2CondNumber_eq_one_of_normal_distinct_eigenvalues {d : ℕ} [NeZero d]
    {A V : Matrix (Fin d) (Fin d) ℂ} [IsStarNormal A] {lam : Fin d → ℂ}
    (hlam : Function.Injective lam) (heig : A * V = V * diagonal lam)
    (hcol : ∀ j : Fin d, ‖WithLp.toLp 2 (fun i ↦ V i j)‖ = 1) :
    V ∈ unitaryGroup (Fin d) ℂ ∧ V.l2CondNumber = 1 := by
  let v : Fin d → EuclideanSpace ℂ (Fin d) := fun j ↦ WithLp.toLp 2 (fun i ↦ V i j)
  have hv_eig : ∀ j : Fin d, A.toEuclideanLin (v j) = lam j • v j := fun j ↦ by
    apply WithLp.ofLp_injective 2; ext i
    change (A *ᵥ fun k ↦ V k j) i = lam j * V i j
    calc (A *ᵥ fun k ↦ V k j) i = (A * V) i j := by simp [mulVec, dotProduct, Matrix.mul_apply]
      _ = (V * diagonal lam) i j := by rw [heig]
      _ = lam j * V i j := by simp [mul_diagonal, mul_comm]
  have hv_adj : ∀ j : Fin d, Aᴴ.toEuclideanLin (v j) = star (lam j) • v j := fun j ↦ by
    let B : Matrix (Fin d) (Fin d) ℂ := A - lam j • 1
    have hB_norm : IsStarNormal B := by
      refine ⟨?_⟩
      have hB_star : star B = star A - algebraMap ℂ _ (star (lam j)) := by
        simp [B, Algebra.algebraMap_eq_smul_one]
      have hB_eq : B = A - algebraMap ℂ _ (lam j) := by simp [B, Algebra.algebraMap_eq_smul_one]
      rw [hB_star, hB_eq]
      exact ((IsStarNormal.star_comm_self (x := A)).sub_right
        (Algebra.commute_algebraMap_right (lam j) (star A))).sub_left
        (Algebra.commute_algebraMap_left (star (lam j)) _)
    have hBv : B.toEuclideanLin (v j) = 0 := by simp [B, LinearMap.sub_apply, hv_eig j]
    have hBstar : Bᴴ.toEuclideanLin (v j) = 0 := norm_eq_zero.mp <| by
      rw [← (Matrix.isStarNormal_iff_forall_norm_toEuclideanLin_eq B).mp hB_norm (v j), hBv,
        norm_zero]
    exact sub_eq_zero.mp <| by
      simpa [B, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, LinearMap.sub_apply]
        using hBstar
  have horth : ∀ i j : Fin d, i ≠ j → ⟪v i, v j⟫_ℂ = 0 := fun i j hij ↦ by
    have h1 : ⟪v i, toEuclideanCLM (𝕜 := ℂ) A (v j)⟫_ℂ = lam j * ⟪v i, v j⟫_ℂ := by
      rw [toEuclideanCLM_apply, hv_eig j, inner_smul_right]
    have h2 : ⟪v i, toEuclideanCLM (𝕜 := ℂ) A (v j)⟫_ℂ = lam i * ⟪v i, v j⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, Matrix.adjoint_toEuclideanCLM,
        toEuclideanCLM_apply, hv_adj i, inner_smul_left, starRingEnd_apply, star_star]
    have hsub : (lam j - lam i) * ⟪v i, v j⟫_ℂ = 0 := by rw [sub_mul, ← h1, ← h2, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr fun h ↦ hij (hlam h.symm))
  have hgram : star V * V = 1 := by
    ext i j
    have hij_inner : (star V * V) i j = ⟪v i, v j⟫_ℂ := by
      rw [star_eq_conjTranspose, Matrix.mul_apply, PiLp.inner_apply]
      simp [v, RCLike.inner_apply, mul_comm]
    rw [hij_inner]
    by_cases hij : i = j
    · subst hij; rw [inner_self_eq_norm_sq_to_K, hcol i]; simp
    · rw [horth i j hij, one_apply_ne hij]
  have hV_mem : V ∈ unitaryGroup (Fin d) ℂ := ⟨hgram, mul_eq_one_comm.mp hgram⟩
  exact ⟨hV_mem, Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup hV_mem⟩

/-- Any invertible unit-column eigenvector matrix with $A = V \mathrm{diag}(\lambda) V^{-1}$ for
normal $A$ and distinct eigenvalues is unitary and satisfies $\kappa_2(V) = 1$. -/
theorem mem_unitaryGroup_and_l2CondNumber_eq_one_of_normal_diagonalization {d : ℕ} [NeZero d]
    {A V : Matrix (Fin d) (Fin d) ℂ} [IsStarNormal A] {lam : Fin d → ℂ}
    (hV : IsUnit V) (hdiag : A = V * diagonal lam * V⁻¹) (hlam : Function.Injective lam)
    (hcol : ∀ j : Fin d, ‖WithLp.toLp 2 (fun i ↦ V i j)‖ = 1) :
    V ∈ unitaryGroup (Fin d) ℂ ∧ V.l2CondNumber = 1 := by
  have heig : A * V = V * diagonal lam := by
    rw [hdiag, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hV), Matrix.mul_one]
  exact mem_unitaryGroup_and_l2CondNumber_eq_one_of_normal_distinct_eigenvalues hlam heig hcol

/-- Henrici's Frobenius departure $\mathrm{dep}_{\mathrm{F}}^H(A)$ is Schur-independent, vanishes
iff $A$ is normal, and bounds $\mathrm{dist}_{\mathrm{F}}(A, \mathfrak{K})$ within $\sqrt{n}$. -/
theorem henriciDeparture_schur_and_normal_sandwich {n : Type*} [Fintype n] [LinearOrder n]
    [Nonempty n] (A : Matrix n n ℂ) :
    (∀ U ∈ unitaryGroup n ℂ, (star U * A * U).IsUpperTriangular →
      A.henriciDeparture =
        Real.sqrt (∑ p ∈ Finset.univ.filter (fun p : n × n ↦ p.1 < p.2),
          ‖(star U * A * U) p.1 p.2‖ ^ 2)) ∧
    (A.henriciDeparture = 0 ↔ IsStarNormal A) ∧
    (A.frobeniusDistToNormal = 0 ↔ IsStarNormal A) ∧
    A.henriciDeparture / Real.sqrt (Fintype.card n : ℝ) ≤ A.frobeniusDistToNormal ∧
    A.frobeniusDistToNormal ≤ A.henriciDeparture :=
  ⟨fun _ hU hT ↦ Matrix.henriciDeparture_eq_strictUpper_of_schur hU hT,
    A.henriciDeparture_eq_zero_iff_isStarNormal,
    A.frobeniusDistToNormal_eq_zero_iff_isStarNormal,
    A.div_sqrt_card_henriciDeparture_le_frobeniusDistToNormal,
    A.frobeniusDistToNormal_le_henriciDeparture⟩

/-! ### Section 6.4 & Section 8: Structured Pseudospectra and Robust Stability Hierarchy -/

@[simp]
theorem structuredPerturbation_zero (rho ς : ℝ) : structuredPerturbation rho ς 0 0 0 = 0 := by
  rw [structuredPerturbation_def, blockMatrix3x3_def]; ext ((i | i) | i) ((j | j) | j) <;> simp

theorem structuredPerturbation_add (rho ς : ℝ) (E₁ E₂ E₃ F₁ F₂ F₃ : Mat3) :
    structuredPerturbation rho ς (E₁ + F₁) (E₂ + F₂) (E₃ + F₃) =
      structuredPerturbation rho ς E₁ E₂ E₃ + structuredPerturbation rho ς F₁ F₂ F₃ := by
  rw [structuredPerturbation_def, structuredPerturbation_def, structuredPerturbation_def,
    blockMatrix3x3_def, blockMatrix3x3_def, blockMatrix3x3_def]
  ext ((i | i) | i) ((j | j) | j) <;> simp [smul_add]

theorem isAdmissibleStructuredPerturbation_zero {rho ς ε : ℝ} (hε : 0 < ε) :
    IsAdmissibleStructuredPerturbation rho ς ε 0 := by
  rw [isAdmissibleStructuredPerturbation_iff]
  exact ⟨by simpa using hε, 0, 0, 0, Matrix.isSymm_zero, Matrix.isSymm_zero, Matrix.isSymm_zero,
    (structuredPerturbation_zero rho ς).symm⟩

@[simp]
theorem structuredPseudospectrum_of_nonpos (rho ς : ℝ) (A : Mat9) {ε : ℝ} (hε : ε ≤ 0) :
    structuredPseudospectrum rho ς A ε = ∅ := by
  ext z; simp only [mem_structuredPseudospectrum_iff, isAdmissibleStructuredPerturbation_iff,
    mem_empty_iff_false, iff_false, not_exists, not_and]
  intro E hnorm _; linarith [norm_nonneg E]

/-- For $\varepsilon > 0$, $\sigma(A) \subseteq \sigma_\varepsilon^{\mathrm{Str}}(A)$. -/
theorem spectrum_subset_structuredPseudospectrum (rho ς : ℝ) (A : Mat9) {ε : ℝ} (hε : 0 < ε) :
    spectrum ℂ A.toComplex ⊆ structuredPseudospectrum rho ς A ε := fun _ hz ↦
  mem_structuredPseudospectrum_iff.mpr
    ⟨0, isAdmissibleStructuredPerturbation_zero hε, by simpa using hz⟩

theorem nonempty_structuredPseudospectrum (rho ς : ℝ) (A : Mat9) {ε : ℝ} (hε : 0 < ε) :
    (structuredPseudospectrum rho ς A ε).Nonempty :=
  A.nonempty_spectrum_toComplex.mono (spectrum_subset_structuredPseudospectrum rho ς A hε)

theorem structuredPseudospectrum_mono (rho ς : ℝ) (A : Mat9) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    structuredPseudospectrum rho ς A ε₁ ⊆ structuredPseudospectrum rho ς A ε₂ := by
  intro z hz
  obtain ⟨E, hE, hzE⟩ := mem_structuredPseudospectrum_iff.mp hz
  rw [isAdmissibleStructuredPerturbation_iff] at hE
  exact mem_structuredPseudospectrum_iff.mpr
    ⟨E, isAdmissibleStructuredPerturbation_iff.mpr ⟨hE.1.trans_le hε, hE.2⟩, hzE⟩

private lemma star_mem_spectrum_toComplex_iff (M : Mat9) (z : ℂ) :
    star z ∈ spectrum ℂ M.toComplex ↔ z ∈ spectrum ℂ M.toComplex := by
  rw [Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero,
    Matrix.mem_spectrum_toComplex_iff_aeval_eq_zero]
  have hconj : Polynomial.aeval (star z) M.charpoly = star (Polynomial.aeval z M.charpoly) :=
    Polynomial.aeval_algHom_apply Complex.conjAe.toAlgHom z M.charpoly
  rw [hconj, star_eq_zero]

/-- Complex-conjugate symmetry $\overline{\sigma_\varepsilon^{\mathrm{Str}}(A)} =
\sigma_\varepsilon^{\mathrm{Str}}(A)$. -/
theorem star_image_structuredPseudospectrum (rho ς : ℝ) (A : Mat9) (ε : ℝ) :
    star '' structuredPseudospectrum rho ς A ε = structuredPseudospectrum rho ς A ε := by
  ext w; simp only [mem_image, mem_structuredPseudospectrum_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨E, hE, hz⟩, rfl⟩
    exact ⟨E, hE, (star_mem_spectrum_toComplex_iff (A + E) z).mpr hz⟩
  · rintro ⟨E, hE, hw⟩
    exact ⟨star w, ⟨E, hE, (star_mem_spectrum_toComplex_iff (A + E) w).mpr hw⟩, star_star w⟩

/-- Inclusion $\sigma_\varepsilon^{\mathrm{Str}}(A) \subseteq \sigma_\varepsilon(A)$ in the
complex $\varepsilon$-pseudospectrum. -/
theorem structuredPseudospectrum_subset_pseudospectrum (rho ς : ℝ) (A : Mat9) (ε : ℝ) :
    structuredPseudospectrum rho ς A ε ⊆ A.toComplex.pseudospectrum ε := by
  intro z hz
  obtain ⟨E, hE, hzE⟩ := mem_structuredPseudospectrum_iff.mp hz
  rw [isAdmissibleStructuredPerturbation_iff] at hE
  rw [Matrix.mem_pseudospectrum_iff_exists_add_spectrum]
  exact ⟨E.toComplex, by rw [Matrix.l2_opNorm_toComplex]; exact hE.1,
    by rwa [← Matrix.toComplex_add]⟩

theorem isBounded_structuredPseudospectrum (rho ς : ℝ) (A : Mat9) (ε : ℝ) :
    Bornology.IsBounded (structuredPseudospectrum rho ς A ε) :=
  (A.toComplex.isBounded_pseudospectrum ε).subset
    (structuredPseudospectrum_subset_pseudospectrum rho ς A ε)

theorem bddAbove_re_image_structuredPseudospectrum (rho ς : ℝ) (A : Mat9) (ε : ℝ) :
    BddAbove (Complex.re '' structuredPseudospectrum rho ς A ε) :=
  (A.toComplex.bddAbove_re_image_pseudospectrum ε).mono
    (image_mono (structuredPseudospectrum_subset_pseudospectrum rho ς A ε))

@[simp]
theorem structuredPseudospectralAbscissa_of_nonpos (rho ς : ℝ) (A : Mat9) {ε : ℝ} (hε : ε ≤ 0) :
    structuredPseudospectralAbscissa rho ς A ε = 0 := by
  rw [structuredPseudospectralAbscissa_def, structuredPseudospectrum_of_nonpos rho ς A hε,
    image_empty, Real.sSup_empty]

theorem re_le_structuredPseudospectralAbscissa {rho ς : ℝ} {A : Mat9} {ε : ℝ} {z : ℂ}
    (hz : z ∈ structuredPseudospectrum rho ς A ε) :
    z.re ≤ structuredPseudospectralAbscissa rho ς A ε := by
  rw [structuredPseudospectralAbscissa_def]
  exact le_csSup (bddAbove_re_image_structuredPseudospectrum rho ς A ε) ⟨z, hz, rfl⟩

theorem structuredPseudospectralAbscissa_mono (rho ς : ℝ) (A : Mat9) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    structuredPseudospectralAbscissa rho ς A ε₁ ≤
      structuredPseudospectralAbscissa rho ς A ε₂ := by
  rw [structuredPseudospectralAbscissa_def, structuredPseudospectralAbscissa_def]
  exact csSup_le_csSup (bddAbove_re_image_structuredPseudospectrum rho ς A ε₂)
    ((nonempty_structuredPseudospectrum rho ς A hε₁).image Complex.re)
    (image_mono (structuredPseudospectrum_mono rho ς A hε))

/-- Two-sided abscissa hierarchy $\alpha(A) \le \alpha_\varepsilon^{\mathrm{Str}}(A) \le
\alpha_\varepsilon(A)$ for $\varepsilon > 0$. -/
theorem spectralAbscissa_le_structured_le_pseudospectralAbscissa (rho ς : ℝ) (A : Mat9) {ε : ℝ}
    (hε : 0 < ε) :
    A.spectralAbscissa ≤ structuredPseudospectralAbscissa rho ς A ε ∧
      structuredPseudospectralAbscissa rho ς A ε ≤ A.toComplex.pseudospectralAbscissa ε := by
  refine ⟨?_, ?_⟩
  · rw [← Matrix.spectralAbscissa_toComplex A, Matrix.spectralAbscissa_complex_eq,
      structuredPseudospectralAbscissa_def]
    exact csSup_le_csSup (bddAbove_re_image_structuredPseudospectrum rho ς A ε)
      (A.nonempty_spectrum_toComplex.image Complex.re)
      (image_mono (spectrum_subset_structuredPseudospectrum rho ς A hε))
  · rw [structuredPseudospectralAbscissa_def, Matrix.pseudospectralAbscissa_def]
    exact csSup_le_csSup (A.toComplex.bddAbove_re_image_pseudospectrum ε)
      ((nonempty_structuredPseudospectrum rho ς A hε).image Complex.re)
      (image_mono (structuredPseudospectrum_subset_pseudospectrum rho ς A ε))

/-- Robust stability implication: if $\alpha_\varepsilon(A) \le 0$, then
$\alpha_\varepsilon^{\mathrm{Str}}(A) \le 0$, all points of $\sigma_\varepsilon^{\mathrm{Str}}(A)$
have nonpositive real part, and $A + E$ is spectrally stable for every admissible $E$. -/
theorem robust_stability_of_pseudospectralAbscissa_nonpos (rho ς : ℝ) (A : Mat9) (ε : ℝ)
    (hstab : A.toComplex.pseudospectralAbscissa ε ≤ 0) :
    structuredPseudospectralAbscissa rho ς A ε ≤ 0 ∧
      (∀ z ∈ structuredPseudospectrum rho ς A ε, z.re ≤ 0) ∧
      ∀ E : Mat9, IsAdmissibleStructuredPerturbation rho ς ε E → IsSpectrallyStable (A + E) := by
  have habs : structuredPseudospectralAbscissa rho ς A ε ≤ 0 := by
    rcases le_or_gt ε 0 with hε | hε
    · rw [structuredPseudospectralAbscissa_of_nonpos rho ς A hε]
    · exact (spectralAbscissa_le_structured_le_pseudospectralAbscissa rho ς A hε).2.trans hstab
  have hmem : ∀ z ∈ structuredPseudospectrum rho ς A ε, z.re ≤ 0 := fun _ hz ↦
    (re_le_structuredPseudospectralAbscissa hz).trans habs
  exact ⟨habs, hmem, fun E hE ↦ isSpectrallyStable_iff.mpr fun z hz ↦
    hmem z (mem_structuredPseudospectrum_iff.mpr ⟨E, hE, hz⟩)⟩

/-! ### Section 6.5: Constitutive Parameter Perturbations and Exact Operator 2-Norms -/

/-- Unscaled $3 \times 3$ elastic Lamé perturbation block
$E_1 = -k^2 (\Delta\mu\, I + (\Delta\lambda + \Delta\mu)\,\mathbf{n} \otimes \mathbf{n})$. -/
def perturbationE1 (dLam dMu k : ℝ) (n : Vec3) : Mat3 :=
  (-(k ^ 2)) • (dMu • (1 : Mat3) + (dLam + dMu) • dirProj n)

theorem perturbationE1_def (dLam dMu k : ℝ) (n : Vec3) :
    perturbationE1 dLam dMu k n =
      (-(k ^ 2)) • (dMu • (1 : Mat3) + (dLam + dMu) • dirProj n) := by rfl

/-- Unscaled $3 \times 3$ phonon–phason coupling perturbation block
$E_2 = -k^2 (\Delta\chi\, I + \Delta\alpha\,\mathbf{n} \otimes \mathbf{n})$. -/
def perturbationE2 (dChi dAlpha k : ℝ) (n : Vec3) : Mat3 := waveK2 dChi dAlpha k n

theorem perturbationE2_def (dChi dAlpha k : ℝ) (n : Vec3) :
    perturbationE2 dChi dAlpha k n = waveK2 dChi dAlpha k n := by rfl

/-- Unscaled $3 \times 3$ phason self-action and diffusion perturbation block
$E_3 = -((\Delta k_0 + \Delta\zeta\, k^2) I + \Delta\gamma\, k^2\, \mathbf{n} \otimes
\mathbf{n})$. -/
def perturbationE3 (dZeta dGamma dK0 k : ℝ) (n : Vec3) : Mat3 :=
  -((dK0 + dZeta * k ^ 2) • (1 : Mat3) + (dGamma * k ^ 2) • dirProj n)

theorem perturbationE3_def (dZeta dGamma dK0 k : ℝ) (n : Vec3) :
    perturbationE3 dZeta dGamma dK0 k n =
      -((dK0 + dZeta * k ^ 2) • (1 : Mat3) + (dGamma * k ^ 2) • dirProj n) := by rfl

private lemma isSymm_dirProj_aux (n : Vec3) : (dirProj n).IsSymm := by
  ext i j; simp [dirProj_apply, mul_comm]

/-- Symmetry of the constitutive perturbation blocks $E_1$, $E_2$, and $E_3$. -/
theorem isSymm_perturbationBlocks (dLam dMu dZeta dGamma dChi dAlpha dK0 k : ℝ) (n : Vec3) :
    (perturbationE1 dLam dMu k n).IsSymm ∧
      (perturbationE2 dChi dAlpha k n).IsSymm ∧
      (perturbationE3 dZeta dGamma dK0 k n).IsSymm := by
  have hn := isSymm_dirProj_aux n
  refine ⟨?_, ?_, ?_⟩
  · rw [perturbationE1_def]
    exact ((Matrix.isSymm_one.smul dMu).add (hn.smul (dLam + dMu))).smul (-(k ^ 2))
  · rw [perturbationE2_def, waveK2_def]
    exact ((Matrix.isSymm_one.smul dChi).add (hn.smul dAlpha)).smul (-(k ^ 2))
  · rw [perturbationE3_def]
    exact (((Matrix.isSymm_one.smul (dK0 + dZeta * k ^ 2)).add
      (hn.smul (dGamma * k ^ 2)))).neg

/-- Exact linear additive decomposition $A(\theta + \Delta\theta) = A(\theta) + E(\Delta\theta)$
of the complete $9 \times 9$ evolution matrix. -/
theorem waveMatrix9Complete_add_perturbation
    (lam dLam mu dMu zeta dZeta gamma dGamma chi dChi alpha dAlpha k0 dK0 rho ς k : ℝ) (n : Vec3)
    (hrho : rho ≠ 0) (hς : ς ≠ 0) (hk : k ≠ 0) :
    waveMatrix9Complete (lam + dLam) (mu + dMu) (zeta + dZeta) (gamma + dGamma) (chi + dChi)
        (alpha + dAlpha) (k0 + dK0) rho ς k n =
      waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho ς k n +
        structuredPerturbation rho ς
          (perturbationE1 dLam dMu k n)
          (perturbationE2 dChi dAlpha k n)
          (perturbationE3 dZeta dGamma dK0 k n) := by
  simp only [waveMatrix9Complete_def, quasicrystalBlockMatrix_def, structuredPerturbation_def,
    blockMatrix3x3_def, waveK1_def, waveK2_def, waveK3Complete_def, perturbationE1_def,
    perturbationE2_def, perturbationE3_def]
  ext ((i | i) | i) ((j | j) | j) <;> simp
  · field_simp [hrho]; ring
  · field_simp [hrho]; ring
  · field_simp [hς]; ring
  · field_simp [hς, hk]; ring

private def proj1 (x : EuclideanSpace ℝ Idx9) : Vec3 := WithLp.toLp 2 fun i ↦ x (.inl (.inl i))
private def proj2 (x : EuclideanSpace ℝ Idx9) : Vec3 := WithLp.toLp 2 fun i ↦ x (.inl (.inr i))
private def proj3 (x : EuclideanSpace ℝ Idx9) : Vec3 := WithLp.toLp 2 fun i ↦ x (.inr i)
private def pack9 (x₁ x₂ x₃ : Vec3) : EuclideanSpace ℝ Idx9 :=
  WithLp.toLp 2 (Sum.elim (Sum.elim x₁.ofLp x₂.ofLp) x₃.ofLp)

private lemma norm_sq_eq_proj (x : EuclideanSpace ℝ Idx9) :
    ‖x‖ ^ 2 = ‖proj1 x‖ ^ 2 + ‖proj2 x‖ ^ 2 + ‖proj3 x‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, proj1, proj2, proj3, Fintype.sum_sum_type, add_assoc]

private lemma norm_sq_pack9 (x₁ x₂ x₃ : Vec3) :
    ‖pack9 x₁ x₂ x₃‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₃‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, pack9, Fintype.sum_sum_type, add_assoc]

private lemma norm_pack9_first (y : Vec3) : ‖pack9 y 0 0‖ = ‖y‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [norm_sq_pack9])

private lemma norm_pack9_third (y : Vec3) : ‖pack9 0 0 y‖ = ‖y‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [norm_sq_pack9])

private lemma toEuclideanCLM_structuredPerturbation_apply
    (rho ς : ℝ) (E₁ E₂ E₃ : Mat3) (x : EuclideanSpace ℝ Idx9) :
    toEuclideanCLM (𝕜 := ℝ) (structuredPerturbation rho ς E₁ E₂ E₃) x =
      pack9 0 ((1 / rho) • toEuclideanCLM (𝕜 := ℝ) E₁ (proj1 x) +
          (1 / rho) • toEuclideanCLM (𝕜 := ℝ) E₂ (proj3 x))
        ((1 / ς) • toEuclideanCLM (𝕜 := ℝ) E₂ (proj1 x) +
          (1 / ς) • toEuclideanCLM (𝕜 := ℝ) E₃ (proj3 x)) := by
  ext idx
  rw [Matrix.toEuclideanCLM_apply_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases idx with ((i | i) | i)
  · simp [structuredPerturbation_def, blockMatrix3x3_def, pack9]
  · simp [structuredPerturbation_def, blockMatrix3x3_def, pack9, proj1, proj3, mulVec, dotProduct,
      Finset.mul_sum, mul_assoc]
  · simp [structuredPerturbation_def, blockMatrix3x3_def, pack9, proj1, proj3, mulVec, dotProduct,
      Finset.mul_sum, mul_assoc]

private lemma mul_l2_opNorm_le_of_forall_le {c : ℝ} (hc : 0 ≤ c) {M : Mat3} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y : Vec3, c * ‖toEuclideanCLM (𝕜 := ℝ) M y‖ ≤ B * ‖y‖) : c * ‖M‖ ≤ B := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using hB
  · rw [← le_div_iff₀' hc_pos, ← Matrix.l2_opNorm_toEuclideanCLM]
    refine (toEuclideanCLM (𝕜 := ℝ) M).opNorm_le_bound (div_nonneg hB hc_pos.le) fun y ↦ ?_
    rw [div_mul_eq_mul_div, le_div_iff₀' hc_pos]; exact h y

private lemma norm_structuredPerturbation_pack9_first (rho ς : ℝ) (E₁ E₂ E₃ : Mat3) (y : Vec3) :
    ‖toEuclideanCLM (𝕜 := ℝ) (structuredPerturbation rho ς E₁ E₂ E₃) (pack9 y 0 0)‖ ^ 2 =
      |1 / rho| ^ 2 * ‖toEuclideanCLM (𝕜 := ℝ) E₁ y‖ ^ 2 +
        |1 / ς| ^ 2 * ‖toEuclideanCLM (𝕜 := ℝ) E₂ y‖ ^ 2 := by
  have hp1 : proj1 (pack9 y 0 0) = y := by ext i; simp [proj1, pack9]
  have hp3 : proj3 (pack9 y 0 0) = 0 := by ext i; simp [proj3, pack9]
  rw [toEuclideanCLM_structuredPerturbation_apply, hp1, hp3, norm_sq_pack9]
  simp [norm_smul, mul_pow]

private lemma norm_structuredPerturbation_pack9_third (rho ς : ℝ) (E₁ E₂ E₃ : Mat3) (y : Vec3) :
    ‖toEuclideanCLM (𝕜 := ℝ) (structuredPerturbation rho ς E₁ E₂ E₃) (pack9 0 0 y)‖ ^ 2 =
      |1 / rho| ^ 2 * ‖toEuclideanCLM (𝕜 := ℝ) E₂ y‖ ^ 2 +
        |1 / ς| ^ 2 * ‖toEuclideanCLM (𝕜 := ℝ) E₃ y‖ ^ 2 := by
  have hp1 : proj1 (pack9 0 0 y) = 0 := by ext i; simp [proj1, pack9]
  have hp3 : proj3 (pack9 0 0 y) = y := by ext i; simp [proj3, pack9]
  rw [toEuclideanCLM_structuredPerturbation_apply, hp1, hp3, norm_sq_pack9]
  simp [norm_smul, mul_pow]

/-- Exact Euclidean operator $2$-norm of a pure-$E_1$ structured perturbation:
$\|E(E_1, 0, 0)\|_2 = |1 / \rho|\,\|E_1\|_2$. -/
theorem l2_opNorm_structuredPerturbation_E1 (rho ς : ℝ) (E₁ : Mat3) :
    ‖structuredPerturbation rho ς E₁ 0 0‖ = |1 / rho| * ‖E₁‖ := by
  set E := structuredPerturbation rho ς E₁ 0 0
  refine le_antisymm ?_ (mul_l2_opNorm_le_of_forall_le (abs_nonneg _) (norm_nonneg E) fun y ↦ ?_)
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (toEuclideanCLM (𝕜 := ℝ) E).opNorm_le_bound (by positivity) fun x ↦ ?_
    have hx : ‖proj1 x‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [norm_sq_eq_proj x, sq_nonneg ‖proj2 x‖, sq_nonneg ‖proj3 x‖])
    have hact : ‖toEuclideanCLM (𝕜 := ℝ) E x‖ =
        |1 / rho| * ‖toEuclideanCLM (𝕜 := ℝ) E₁ (proj1 x)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
        rw [toEuclideanCLM_structuredPerturbation_apply, norm_sq_pack9]; simp [norm_smul, mul_pow]
    rw [hact, mul_assoc]; gcongr
    exact ((toEuclideanCLM (𝕜 := ℝ) E₁).le_opNorm (proj1 x)).trans
      (by rw [Matrix.l2_opNorm_toEuclideanCLM]; gcongr)
  · have hact : ‖toEuclideanCLM (𝕜 := ℝ) E (pack9 y 0 0)‖ =
        |1 / rho| * ‖toEuclideanCLM (𝕜 := ℝ) E₁ y‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
        (by simpa [mul_pow] using norm_structuredPerturbation_pack9_first rho ς E₁ 0 0 y)
    rw [← hact, ← Matrix.l2_opNorm_toEuclideanCLM, ← norm_pack9_first]
    exact (toEuclideanCLM (𝕜 := ℝ) E).le_opNorm (pack9 y 0 0)

/-- Exact Euclidean operator $2$-norm of a pure-$E_3$ structured perturbation:
$\|E(0, 0, E_3)\|_2 = |1 / \varsigma|\,\|E_3\|_2$. -/
theorem l2_opNorm_structuredPerturbation_E3 (rho ς : ℝ) (E₃ : Mat3) :
    ‖structuredPerturbation rho ς 0 0 E₃‖ = |1 / ς| * ‖E₃‖ := by
  set E := structuredPerturbation rho ς 0 0 E₃
  refine le_antisymm ?_ (mul_l2_opNorm_le_of_forall_le (abs_nonneg _) (norm_nonneg E) fun y ↦ ?_)
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (toEuclideanCLM (𝕜 := ℝ) E).opNorm_le_bound (by positivity) fun x ↦ ?_
    have hx : ‖proj3 x‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [norm_sq_eq_proj x, sq_nonneg ‖proj1 x‖, sq_nonneg ‖proj2 x‖])
    have hact : ‖toEuclideanCLM (𝕜 := ℝ) E x‖ =
        |1 / ς| * ‖toEuclideanCLM (𝕜 := ℝ) E₃ (proj3 x)‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp <| by
        rw [toEuclideanCLM_structuredPerturbation_apply, norm_sq_pack9]; simp [norm_smul, mul_pow]
    rw [hact, mul_assoc]; gcongr
    exact ((toEuclideanCLM (𝕜 := ℝ) E₃).le_opNorm (proj3 x)).trans
      (by rw [Matrix.l2_opNorm_toEuclideanCLM]; gcongr)
  · have hact : ‖toEuclideanCLM (𝕜 := ℝ) E (pack9 0 0 y)‖ =
        |1 / ς| * ‖toEuclideanCLM (𝕜 := ℝ) E₃ y‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
        (by simpa [mul_pow] using norm_structuredPerturbation_pack9_third rho ς 0 0 E₃ y)
    rw [← hact, ← Matrix.l2_opNorm_toEuclideanCLM, ← norm_pack9_third]
    exact (toEuclideanCLM (𝕜 := ℝ) E).le_opNorm (pack9 0 0 y)

/-- Exact Euclidean operator $2$-norm of a pure-$E_2$ coupling structured perturbation:
$\|E(0, E_2, 0)\|_2 = \max(|1 / \rho|, |1 / \varsigma|)\,\|E_2\|_2$. -/
theorem l2_opNorm_structuredPerturbation_E2 (rho ς : ℝ) (E₂ : Mat3) :
    ‖structuredPerturbation rho ς 0 E₂ 0‖ = max |1 / rho| |1 / ς| * ‖E₂‖ := by
  set E := structuredPerturbation rho ς 0 E₂ 0
  set M := max |1 / rho| |1 / ς|
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  refine le_antisymm ?_ ?_
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (toEuclideanCLM (𝕜 := ℝ) E).opNorm_le_bound (by positivity) fun x ↦ ?_
    have hact_sq : ‖toEuclideanCLM (𝕜 := ℝ) E x‖ ^ 2 =
        |1 / rho| ^ 2 * ‖toEuclideanCLM (𝕜 := ℝ) E₂ (proj3 x)‖ ^ 2 +
          |1 / ς| ^ 2 * ‖toEuclideanCLM (𝕜 := ℝ) E₂ (proj1 x)‖ ^ 2 := by
      rw [toEuclideanCLM_structuredPerturbation_apply, norm_sq_pack9]; simp [norm_smul, mul_pow]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have h1 : |1 / rho| * ‖toEuclideanCLM (𝕜 := ℝ) E₂ (proj3 x)‖ ≤ M * ‖E₂‖ * ‖proj3 x‖ := by
      rw [mul_assoc, ← Matrix.l2_opNorm_toEuclideanCLM]
      exact mul_le_mul (le_max_left _ _) ((toEuclideanCLM (𝕜 := ℝ) E₂).le_opNorm _)
        (norm_nonneg _) hM
    have h2 : |1 / ς| * ‖toEuclideanCLM (𝕜 := ℝ) E₂ (proj1 x)‖ ≤ M * ‖E₂‖ * ‖proj1 x‖ := by
      rw [mul_assoc, ← Matrix.l2_opNorm_toEuclideanCLM]
      exact mul_le_mul (le_max_right _ _) ((toEuclideanCLM (𝕜 := ℝ) E₂).le_opNorm _)
        (norm_nonneg _) hM
    have hsq1 := pow_le_pow_left₀ (by positivity) h1 2
    have hsq2 := pow_le_pow_left₀ (by positivity) h2 2
    have hx_sq : ‖proj1 x‖ ^ 2 + ‖proj3 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      linarith [norm_sq_eq_proj x, sq_nonneg ‖proj2 x‖]
    rw [hact_sq]; nlinarith [sq_nonneg (M * ‖E₂‖)]
  · rw [max_mul_of_nonneg _ _ (norm_nonneg E₂)]
    refine max_le
      (mul_l2_opNorm_le_of_forall_le (abs_nonneg _) (norm_nonneg E) fun y ↦ ?_)
      (mul_l2_opNorm_le_of_forall_le (abs_nonneg _) (norm_nonneg E) fun y ↦ ?_)
    · have hact : ‖toEuclideanCLM (𝕜 := ℝ) E (pack9 0 0 y)‖ =
          |1 / rho| * ‖toEuclideanCLM (𝕜 := ℝ) E₂ y‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
          (by simpa [mul_pow] using norm_structuredPerturbation_pack9_third rho ς 0 E₂ 0 y)
      rw [← hact, ← Matrix.l2_opNorm_toEuclideanCLM, ← norm_pack9_third]
      exact (toEuclideanCLM (𝕜 := ℝ) E).le_opNorm (pack9 0 0 y)
    · have hact : ‖toEuclideanCLM (𝕜 := ℝ) E (pack9 y 0 0)‖ =
          |1 / ς| * ‖toEuclideanCLM (𝕜 := ℝ) E₂ y‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
          (by simpa [mul_pow] using norm_structuredPerturbation_pack9_first rho ς 0 E₂ 0 y)
      rw [← hact, ← Matrix.l2_opNorm_toEuclideanCLM, ← norm_pack9_first]
      exact (toEuclideanCLM (𝕜 := ℝ) E).le_opNorm (pack9 y 0 0)

private lemma l2_opNorm_one_mat3 : ‖(1 : Mat3)‖ = 1 := by
  rw [(diagonal_one : diagonal (fun _ : Fin 3 ↦ (1 : ℝ)) = 1).symm, Matrix.l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) ?_
  simpa only [Real.norm_eq_abs, abs_one] using norm_le_pi_norm (fun _ : Fin 3 ↦ (1 : ℝ)) 0

/-- For a relative perturbation $\Delta\chi = \delta\,\chi$ of $\chi$ (other parameters fixed),
$E_2 = -(k^2 \delta \chi) I$ has $2$-norm $|\delta \chi|\, k^2$ and the $9 \times 9$ structured
perturbation has exact $2$-norm $\max(|1 / \rho|, |1 / \varsigma|)\, |\delta \chi|\, k^2$. -/
theorem l2_opNorm_chi_relative_perturbation
    (lam mu zeta gamma chi alpha k0 rho ς k δ : ℝ) (n : Vec3) :
    perturbationE2 (δ * chi) 0 k n = (-(k ^ 2 * (δ * chi))) • (1 : Mat3) ∧
      ‖perturbationE2 (δ * chi) 0 k n‖ = |δ * chi| * k ^ 2 ∧
      ‖structuredPerturbation rho ς 0 (perturbationE2 (δ * chi) 0 k n) 0‖ =
        max |1 / rho| |1 / ς| * |δ * chi| * k ^ 2 ∧
      waveMatrix9Complete lam mu zeta gamma (chi + δ * chi) alpha k0 rho ς k n -
          waveMatrix9Complete lam mu zeta gamma chi alpha k0 rho ς k n =
        structuredPerturbation rho ς 0 (perturbationE2 (δ * chi) 0 k n) 0 := by
  have hE2 : perturbationE2 (δ * chi) 0 k n = (-(k ^ 2 * (δ * chi))) • (1 : Mat3) := by
    rw [perturbationE2_def, waveK2_def, zero_smul, add_zero, smul_smul, neg_mul]
  have hnormE2 : ‖perturbationE2 (δ * chi) 0 k n‖ = |δ * chi| * k ^ 2 := by
    rw [hE2, norm_smul, Real.norm_eq_abs, l2_opNorm_one_mat3, mul_one, abs_neg, abs_mul,
      abs_of_nonneg (sq_nonneg k), mul_comm]
  refine ⟨hE2, hnormE2, by rw [l2_opNorm_structuredPerturbation_E2, hnormE2, mul_assoc], ?_⟩
  simp only [waveMatrix9Complete_def, quasicrystalBlockMatrix_def, structuredPerturbation_def,
    blockMatrix3x3_def, waveK2_def, perturbationE2_def]
  ext ((i | i) | i) ((j | j) | j) <;> simp <;> ring

end Papers.arxiv_2410_20570

end
