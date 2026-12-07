module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, "Duality of quantum
   geometries", arXiv:2401.17908 (v3), https://arxiv.org/abs/2401.17908. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17908.Basic
public import Papers.arxiv_2401_17908.QuantumConnection
public import Papers.arxiv_2401_17908.VectorPotential
public import Papers.arxiv_2401_17908.AutoparallelAndGeodesics
public import Papers.arxiv_2401_17908.QuantumExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Diagonal

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counterexamples for Statement Discrepancies on Genuine Carriers

This module constructs compiling counterexamples on genuine canonical Hilbert-space and
von Neumann algebra carriers (`EuclideanSpace ℂ (Fin 2)` and `GnsHilbert 2` with
`leftMatrixVonNeumann 2`) documenting statement discrepancies in Jan Naudts, *Duality of quantum
geometries* (`arXiv:2401.17908v3`). All results are proved under standard Lean axioms.

## Main declarations

- Cyclicity vs. non-degeneracy: `erratum_cyclic_not_nondegenerate`.
- Diagonal 1D unitary product-form family on `GnsHilbert 2`: `stdONB2`, `halfWeights`, `KOp`,
  `diagUnitary`, `diagExpManifold`, `diagExpConnection`, `diagExpConnection_transport`,
  `isUnitaryConnection_diagExpConnection`, `isSelfDual_diagExpConnection`,
  `isProductForm_diagExpConnection`, `vectorPotential_diagExpConnection`,
  `hasLinearVectorPotential_diagExpConnection`, `logGeodesic`, `isGeodesic_logGeodesic`,
  `covDerivCoord_diagExpConnection_zero`, `gramMatrix_diagExpConnection_zero`,
  `expectation_diagExpConnection_zero`, `metricTensor_diagExpConnection_zero`,
  `connCoeffLower_diagExpConnection_zero`.
- Geodesic evolution and Riemannian geodesic equation:
  `erratum_prop14_2b_geodesic_vectorPotential`, `erratum_nabla_exp_and_prop14_2c_geodesicEq`.
- Explicit density-matrix connection: `erratum_densmat_metricOp_ne_waveVec`,
  `erratum_densmat_adjoint_transport_ne_waveVec`, `erratum_densmat_dual_ne_waveVec`,
  `erratum_densmat_duality_inner_ne`, `erratum_densmat_pi0_formulas_ne`.

## Source correspondence

Counterexamples to compiled claims in `alpha_arxiv_v3.tex`
(`arXiv:2401.17908v3`):
- `sect:tanop`: cyclicity vs. non-degeneracy (`erratum_cyclic_not_nondegenerate`).
- `qvp:nabla_exp`, `geo:prop:vp`, and `geo:geoeq`: vector-potential evolution and metric-raised
  geodesic equation (`erratum_prop14_2b_geodesic_vectorPotential`,
  `erratum_nabla_exp_and_prop14_2c_geodesicEq`).
- `sect:densmat`: density-matrix metric operator, transport A4/duality, and self-dual transport
  formulas (`erratum_densmat_*`).

## Formalization Notes

See `README.md#formalization-notes` for full documentation of each discrepancy and repair.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2401_17908

/-! ### 1. Cyclicity Does Not Imply Non-Degeneracy of the Kubo–Mori Inner Product -/

section CyclicityCounterexample

private lemma isCyclicVector_top_of_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {v : H} (hv : v ≠ 0) :
    (⊤ : VonNeumannAlgebra H).IsCyclicVector v := by
  rw [VonNeumannAlgebra.isCyclicVector_iff_isSeparatingVector_commutant,
    VonNeumannAlgebra.commutant_top, VonNeumannAlgebra.isSeparatingVector_iff]
  intro y hy hy0
  obtain ⟨c, rfl⟩ := VonNeumannAlgebra.mem_bot.mp hy
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self, smul_eq_zero] at hy0
  rw [Algebra.algebraMap_eq_smul_one, hy0.resolve_right hv, zero_smul]

private lemma toEuclideanCLM_diagonal_apply {N : ℕ} (d : Fin N → ℂ)
    (x : EuclideanSpace ℂ (Fin N)) (i : Fin N) :
    Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.diagonal d) x i = d i * x i := by
  simp [Matrix.mulVec_diagonal]

/-- On a genuine 2D quantum manifold with `algebra _ = ⊤`, `waveVec _ = e₀`, and `metricOp _ = 1`,
`e₀` is cyclic for `⊤`, yet the nonzero projection `diag(0, 1) ∈ ⊤` has zero Kubo–Mori norm. -/
theorem erratum_cyclic_not_nondegenerate :
    ∃ (M : QuantumManifold (EuclideanSpace ℂ (Fin 2)) 1)
      (θ : EuclideanSpace ℝ (Fin 1))
      (X : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      θ ∈ M.domain ∧ X ∈ M.algebra θ ∧ X ≠ 0 ∧ kuboMoriInner M θ X X = 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h
    simp [e₀] at h0
  let M : QuantumManifold (EuclideanSpace ℂ (Fin 2)) 1 :=
    { domain := Set.univ, isOpen_domain := isOpen_univ, convex_domain := convex_univ
      algebra := fun _ ↦ ⊤, waveVec := fun _ ↦ e₀, metricOp := fun _ ↦ 1
      norm_waveVec := fun _ _ ↦ by simp [e₀]
      isStrictlyPositive_metricOp := fun _ _ ↦ isStrictlyPositive_one
      metricOp_waveVec := fun _ _ ↦ rfl
      isCyclic_waveVec := fun _ _ ↦ isCyclicVector_top_of_ne_zero he₀_ne }
  let X := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal ![0, 1])
  refine ⟨M, 0, X, Set.mem_univ 0, VonNeumannAlgebra.mem_top, ?_, ?_⟩
  · intro hX
    have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1)
      (DFunLike.congr_fun hX (EuclideanSpace.single 1 (1 : ℂ)))
    simp only [X, toEuclideanCLM_diagonal_apply, zero_apply, PiLp.zero_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.single_apply] at h1
    norm_num at h1
  · have hXe₀ : X e₀ = 0 := by
      ext i; rw [toEuclideanCLM_diagonal_apply]; fin_cases i <;> simp [e₀]
    rw [kuboMoriInner_def]
    change ⟪(1 : _ →L[ℂ] _) (X e₀), (1 : _ →L[ℂ] _) (X e₀)⟫_ℂ = 0
    rw [hXe₀, map_zero, inner_zero_left]

end CyclicityCounterexample

/-! ### 2. Diagonal 1D Unitary Product-Form Family on `GnsHilbert 2` -/

section DiagExpFamily

/-- Standard orthonormal basis of `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable abbrev stdONB2 : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
  EuclideanSpace.basisFun (Fin 2) ℂ

/-- Uniform strictly positive probability weights `(1/2, 1/2)` on `Fin 2`. -/
noncomputable def halfWeights : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)

private lemma halfWeights_pos (i : Fin 2) : 0 < halfWeights i := by dsimp [halfWeights]; norm_num
private lemma halfWeights_nonneg (i : Fin 2) : 0 ≤ halfWeights i := (halfWeights_pos i).le
private lemma halfWeights_sum : ∑ i : Fin 2, halfWeights i = 1 := by
  rw [Fin.sum_univ_two]; dsimp [halfWeights]; norm_num

private lemma adjoint_mul_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A B : H →L[ℂ] H) : (A * B).adjoint = B.adjoint * A.adjoint := by
  simpa only [← ContinuousLinearMap.star_eq_adjoint] using star_mul A B

private lemma leftRep_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    leftRep N (A + B) = leftRep N A + leftRep N B :=
  gns_hom_ext_basis (EuclideanSpace.basisFun (Fin N) ℂ) fun _ _ ↦ by
    simp only [add_apply, leftRep_tmul, map_add, HilbertTensor.add_tmul]

private lemma leftRep_smul {N : ℕ} (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    leftRep N (c • A) = c • leftRep N A :=
  gns_hom_ext_basis (EuclideanSpace.basisFun (Fin N) ℂ) fun _ _ ↦ by
    simp only [smul_apply, leftRep_tmul, map_smul, HilbertTensor.smul_tmul']

private lemma toEuclideanCLM_diagonal_stdONB2 (d : Fin 2 → ℂ) (i : Fin 2) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.diagonal d) (stdONB2 i) =
      d i • stdONB2 i := by
  ext k; rw [toEuclideanCLM_diagonal_apply]
  simp only [stdONB2, EuclideanSpace.basisFun_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  split_ifs with hki <;> [subst hki; skip] <;> simp

private lemma leftRep_diagonal_tmul (d : Fin 2 → ℂ) (i j : Fin 2) :
    leftRep 2 (Matrix.diagonal d) (HilbertTensor.tmul ℂ (stdONB2 i) (stdONB2 j)) =
      d i • HilbertTensor.tmul ℂ (stdONB2 i) (stdONB2 j) := by
  rw [leftRep_tmul, toEuclideanCLM_diagonal_stdONB2, HilbertTensor.smul_tmul']

private lemma gnsWaveVec_eq_fin2 (p : Fin 2 → ℝ) :
    gnsWaveVec stdONB2 p =
      (Real.sqrt (p 0) : ℂ) • HilbertTensor.tmul ℂ (stdONB2 0) (stdONB2 0) +
        (Real.sqrt (p 1) : ℂ) • HilbertTensor.tmul ℂ (stdONB2 1) (stdONB2 1) :=
  Fin.sum_univ_two fun i ↦
    (Real.sqrt (p i) : ℂ) • HilbertTensor.tmul ℂ (stdONB2 i) (stdONB2 i)

private noncomputable def proj0 : GnsHilbert 2 →L[ℂ] GnsHilbert 2 :=
  leftRep 2 (Matrix.diagonal ![(1 : ℂ), 0])

private noncomputable def proj1 : GnsHilbert 2 →L[ℂ] GnsHilbert 2 :=
  leftRep 2 (Matrix.diagonal ![0, (1 : ℂ)])

private lemma leftRep_diagonal_eq_proj (d₀ d₁ : ℂ) :
    leftRep 2 (Matrix.diagonal ![d₀, d₁]) = d₀ • proj0 + d₁ • proj1 := by
  have hmat : Matrix.diagonal ![d₀, d₁] =
      d₀ • Matrix.diagonal ![(1 : ℂ), 0] + d₁ • Matrix.diagonal ![0, (1 : ℂ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmat, leftRep_add, leftRep_smul, leftRep_smul]; rfl

/-- Diagonal self-adjoint generator operator `KOp a b = diag(a, b) ⊗ I` on `GnsHilbert 2`. -/
noncomputable def KOp (a b : ℝ) : GnsHilbert 2 →L[ℂ] GnsHilbert 2 :=
  leftRep 2 (Matrix.diagonal ![(a : ℂ), (b : ℂ)])

/-- Diagonal unitary operator field `V(a, b, θ) = diag(exp(-i e^{θ₀} a), exp(-i e^{θ₀} b)) ⊗ I`
on `GnsHilbert 2`. -/
noncomputable def diagUnitary (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    GnsHilbert 2 →L[ℂ] GnsHilbert 2 :=
  leftRep 2 (Matrix.diagonal
    ![Complex.exp (-(Complex.I * ((Real.exp (θ 0) * a : ℝ) : ℂ))),
      Complex.exp (-(Complex.I * ((Real.exp (θ 0) * b : ℝ) : ℂ)))])

private lemma diagUnitary_mem (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    diagUnitary a b θ ∈ leftMatrixVonNeumann 2 := mem_leftMatrixVonNeumann_iff.mpr ⟨_, rfl⟩

private lemma adjoint_diagUnitary (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    (diagUnitary a b θ).adjoint = leftRep 2 (Matrix.diagonal
      ![Complex.exp (Complex.I * ((Real.exp (θ 0) * a : ℝ) : ℂ)),
        Complex.exp (Complex.I * ((Real.exp (θ 0) * b : ℝ) : ℂ))]) := by
  rw [diagUnitary, adjoint_leftRep, Matrix.diagonal_conjTranspose]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, Complex.conj_I]

private lemma adjoint_diagUnitary_mul_self (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    (diagUnitary a b θ).adjoint * diagUnitary a b θ = 1 := by
  rw [adjoint_diagUnitary, diagUnitary, ← leftRep_mul, Matrix.diagonal_mul_diagonal]
  have h1 : (Matrix.diagonal fun i : Fin 2 ↦
      ![Complex.exp (Complex.I * ((Real.exp (θ 0) * a : ℝ) : ℂ)),
        Complex.exp (Complex.I * ((Real.exp (θ 0) * b : ℝ) : ℂ))] i *
      ![Complex.exp (-(Complex.I * ((Real.exp (θ 0) * a : ℝ) : ℂ))),
        Complex.exp (-(Complex.I * ((Real.exp (θ 0) * b : ℝ) : ℂ)))] i) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.exp_add]
  rw [h1, leftRep_one]

private lemma diagUnitary_mul_adjoint_self (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    diagUnitary a b θ * (diagUnitary a b θ).adjoint = 1 := by
  rw [adjoint_diagUnitary, diagUnitary, ← leftRep_mul, Matrix.diagonal_mul_diagonal]
  have h1 : (Matrix.diagonal fun i : Fin 2 ↦
      ![Complex.exp (-(Complex.I * ((Real.exp (θ 0) * a : ℝ) : ℂ))),
        Complex.exp (-(Complex.I * ((Real.exp (θ 0) * b : ℝ) : ℂ)))] i *
      ![Complex.exp (Complex.I * ((Real.exp (θ 0) * a : ℝ) : ℂ)),
        Complex.exp (Complex.I * ((Real.exp (θ 0) * b : ℝ) : ℂ))] i) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.exp_add]
  rw [h1, leftRep_one]

private lemma isUnit_diagUnitary (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    IsUnit (diagUnitary a b θ) :=
  ⟨⟨diagUnitary a b θ, (diagUnitary a b θ).adjoint,
    diagUnitary_mul_adjoint_self a b θ, adjoint_diagUnitary_mul_self a b θ⟩, rfl⟩

private lemma ringInverse_diagUnitary (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    Ring.inverse (diagUnitary a b θ) = (diagUnitary a b θ).adjoint :=
  Ring.inverse_unit ⟨diagUnitary a b θ, (diagUnitary a b θ).adjoint,
    diagUnitary_mul_adjoint_self a b θ, adjoint_diagUnitary_mul_self a b θ⟩

private lemma diagUnitary_comm_KOp (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    diagUnitary a b θ * KOp a b = KOp a b * diagUnitary a b θ := by
  rw [diagUnitary, KOp, ← leftRep_mul, ← leftRep_mul, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

private lemma adjoint_diagUnitary_comm_KOp (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    (diagUnitary a b θ).adjoint * KOp a b = KOp a b * (diagUnitary a b θ).adjoint := by
  rw [adjoint_diagUnitary, KOp, ← leftRep_mul, ← leftRep_mul, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

private lemma diagUnitary_line_eq (a b : ℝ) (t : ℝ) :
    diagUnitary a b (EuclideanSpace.single 0 t) =
      Complex.exp (-(Complex.I * ((Real.exp t * a : ℝ) : ℂ))) • proj0 +
        Complex.exp (-(Complex.I * ((Real.exp t * b : ℝ) : ℂ))) • proj1 := by
  rw [diagUnitary, leftRep_diagonal_eq_proj]; simp

private lemma hasDerivAt_diagUnitary_scalar (c : ℝ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.exp (-(Complex.I * ((Real.exp x * c : ℝ) : ℂ))))
      ((-(Complex.I * (Real.exp t : ℂ))) *
        ((c : ℂ) * Complex.exp (-(Complex.I * ((Real.exp t * c : ℝ) : ℂ))))) t := by
  have harg : HasDerivAt (fun x : ℝ ↦ -(Complex.I * (c : ℂ)) * (Real.exp x : ℂ))
      (-(Complex.I * (c : ℂ)) * (Real.exp t : ℂ)) t :=
    (Real.hasDerivAt_exp t).ofReal_comp.const_mul (-(Complex.I * (c : ℂ)))
  have hcexp := harg.cexp
  have heq : (fun x : ℝ ↦ Complex.exp (-(Complex.I * (c : ℂ)) * (Real.exp x : ℂ))) =
      (fun x : ℝ ↦ Complex.exp (-(Complex.I * ((Real.exp x * c : ℝ) : ℂ)))) := by
    funext x; congr 1; rw [Complex.ofReal_mul]; ring
  rw [heq] at hcexp; convert hcexp using 1; rw [Complex.ofReal_mul]; ring_nf

private lemma hasDerivAt_diagUnitary_coord (a b : ℝ) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ diagUnitary a b (EuclideanSpace.single 0 x))
      ((-(Complex.I * (Real.exp t : ℂ))) •
        (KOp a b * diagUnitary a b (EuclideanSpace.single 0 t))) t := by
  have hd := ((hasDerivAt_diagUnitary_scalar a t).smul_const proj0).fun_add
    ((hasDerivAt_diagUnitary_scalar b t).smul_const proj1)
  have hfun : (fun x : ℝ ↦ diagUnitary a b (EuclideanSpace.single 0 x)) =
      (fun x : ℝ ↦
        Complex.exp (-(Complex.I * ((Real.exp x * a : ℝ) : ℂ))) • proj0 +
          Complex.exp (-(Complex.I * ((Real.exp x * b : ℝ) : ℂ))) • proj1) :=
    funext (diagUnitary_line_eq a b)
  rw [← hfun] at hd; convert hd using 1
  have hmul : KOp a b * diagUnitary a b (EuclideanSpace.single 0 t) =
      ((a : ℂ) * Complex.exp (-(Complex.I * ((Real.exp t * a : ℝ) : ℂ)))) • proj0 +
        ((b : ℂ) * Complex.exp (-(Complex.I * ((Real.exp t * b : ℝ) : ℂ)))) • proj1 := by
    rw [KOp, diagUnitary, ← leftRep_mul, Matrix.diagonal_mul_diagonal, ← leftRep_diagonal_eq_proj]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hmul, smul_add, smul_smul, smul_smul]

/-- Diagonal 1D quantum manifold on `GnsHilbert 2` with `algebra _ = leftMatrixVonNeumann 2`,
`waveVec θ = diagUnitary a b θ Ω₀`, and `metricOp _ = 1`. -/
noncomputable def diagExpManifold (a b : ℝ) : QuantumManifold (GnsHilbert 2) 1 where
  domain := Set.univ
  isOpen_domain := isOpen_univ
  convex_domain := convex_univ
  algebra _ := leftMatrixVonNeumann 2
  waveVec θ := diagUnitary a b θ (gnsWaveVec stdONB2 halfWeights)
  metricOp _ := 1
  norm_waveVec θ _ := by
    have h1 : ⟪diagUnitary a b θ (gnsWaveVec stdONB2 halfWeights),
        diagUnitary a b θ (gnsWaveVec stdONB2 halfWeights)⟫_ℂ =
        ⟪gnsWaveVec stdONB2 halfWeights, gnsWaveVec stdONB2 halfWeights⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp,
        adjoint_diagUnitary_mul_self, one_apply_eq_self]
    have hnorm : ‖diagUnitary a b θ (gnsWaveVec stdONB2 halfWeights)‖ ^ 2 =
        ‖gnsWaveVec stdONB2 halfWeights‖ ^ 2 := by
      simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re] using congrArg Complex.re h1
    rw [norm_gnsWaveVec stdONB2 halfWeights_nonneg halfWeights_sum, one_pow] at hnorm
    nlinarith [norm_nonneg (diagUnitary a b θ (gnsWaveVec stdONB2 halfWeights))]
  isStrictlyPositive_metricOp _ _ := isStrictlyPositive_one
  metricOp_waveVec _ _ := rfl
  isCyclic_waveVec θ _ := by
    rw [VonNeumannAlgebra.isCyclicVector_iff, eq_top_iff]; intro v _
    obtain ⟨B, hB⟩ := gns_orbit_surjective stdONB2 halfWeights_pos v
    obtain ⟨D, hD⟩ := mem_leftMatrixVonNeumann_iff.mp (diagUnitary_mem a b θ)
    have hact : leftRep 2 (B * Dᴴ) (diagUnitary a b θ (gnsWaveVec stdONB2 halfWeights)) = v := by
      rw [leftRep_mul, ← adjoint_leftRep, ← hD, mul_apply_eq_comp,
        ← mul_apply_eq_comp (diagUnitary a b θ).adjoint,
        adjoint_diagUnitary_mul_self, one_apply_eq_self, hB]
    rw [← hact]
    exact (leftMatrixVonNeumann 2).apply_mem_cyclicSubspace
      (mem_leftMatrixVonNeumann_iff.mpr ⟨B * Dᴴ, rfl⟩) _

private lemma isSeparating_diagExpManifold (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    ((diagExpManifold a b).algebra θ).IsSeparatingVector
      ((diagExpManifold a b).waveVec θ) := by
  rw [VonNeumannAlgebra.isSeparatingVector_iff]; intro X hX hX0
  change X ∈ leftMatrixVonNeumann 2 at hX
  change X (diagUnitary a b θ (gnsWaveVec stdONB2 halfWeights)) = 0 at hX0
  rw [← mul_apply_eq_comp] at hX0
  have hprod : X * diagUnitary a b θ = 0 :=
    isSeparating_gnsWaveVec stdONB2 halfWeights_pos (mul_mem hX (diagUnitary_mem a b θ)) hX0
  have hres := congrArg (fun Z ↦ Z * (diagUnitary a b θ).adjoint) hprod
  simpa only [mul_assoc, diagUnitary_mul_adjoint_self, mul_one, zero_mul] using hres

/-- Product-form unitary quantum connection on `diagExpManifold a b`. -/
noncomputable def diagExpConnection (a b : ℝ) : QuantumConnection (diagExpManifold a b) where
  transport γ t s := diagUnitary a b (γ t) * (diagUnitary a b (γ s)).adjoint
  transport_self γ t _ := by exact diagUnitary_mul_adjoint_self a b (γ t)
  transport_mul_symm γ t s _ _ := by
    rw [mul_assoc, ← mul_assoc ((diagUnitary a b (γ s)).adjoint),
      adjoint_diagUnitary_mul_self, one_mul, diagUnitary_mul_adjoint_self]
  conj_mem_algebra γ t s _ _ X hX := by
    exact mul_mem (mul_mem (mul_mem (diagUnitary_mem a b (γ t))
      (star_mem (diagUnitary_mem a b (γ s)))) hX)
      (mul_mem (diagUnitary_mem a b (γ s)) (star_mem (diagUnitary_mem a b (γ t))))
  transport_waveVec γ t s _ _ := by
    change (diagUnitary a b (γ t) * (diagUnitary a b (γ s)).adjoint)
        (diagUnitary a b (γ s) (gnsWaveVec stdONB2 halfWeights)) =
      diagUnitary a b (γ t) (gnsWaveVec stdONB2 halfWeights)
    rw [mul_apply_eq_comp, ← mul_apply_eq_comp ((diagUnitary a b (γ s)).adjoint),
      adjoint_diagUnitary_mul_self, one_apply_eq_self]
  adjoint_transport_waveVec γ t s _ _ := by
    rw [adjoint_mul_clm, ContinuousLinearMap.adjoint_adjoint]
    change (diagUnitary a b (γ t) * (diagUnitary a b (γ s)).adjoint)
        (diagUnitary a b (γ s) (gnsWaveVec stdONB2 halfWeights)) =
      diagUnitary a b (γ t) (gnsWaveVec stdONB2 halfWeights)
    rw [mul_apply_eq_comp, ← mul_apply_eq_comp ((diagUnitary a b (γ s)).adjoint),
      adjoint_diagUnitary_mul_self, one_apply_eq_self]

/-- Definitional unfolding of `(diagExpConnection a b).transport`. -/
@[simp]
theorem diagExpConnection_transport (a b : ℝ) (γ : ParamPath (diagExpManifold a b)) (t s : ℝ) :
    (diagExpConnection a b).transport γ t s =
      diagUnitary a b (γ t) * (diagUnitary a b (γ s)).adjoint := rfl

/-- `diagExpConnection a b` is a unitary quantum connection. -/
theorem isUnitaryConnection_diagExpConnection (a b : ℝ) :
    IsUnitaryConnection (diagExpConnection a b) := by
  rw [isUnitaryConnection_def]; intro γ t s _ _
  rw [diagExpConnection_transport, diagExpConnection_transport,
    adjoint_mul_clm, ContinuousLinearMap.adjoint_adjoint]

/-- `diagExpConnection a b` is self-dual with respect to the Kubo–Mori inner product. -/
theorem isSelfDual_diagExpConnection (a b : ℝ) :
    IsDualConnection (diagExpConnection a b) (diagExpConnection a b) := by
  rw [isDualConnection_def]; intro γ t s ht hs X _ Y _
  rw [kuboMoriInner_def, kuboMoriInner_def,
    hatTransport_apply_waveVec (diagExpConnection a b) γ ht hs,
    hatTransport_apply_waveVec (diagExpConnection a b) γ ht hs]
  change ⟪(diagExpConnection a b).transport γ t s (X ((diagExpManifold a b).waveVec (γ s))),
      (diagExpConnection a b).transport γ t s (Y ((diagExpManifold a b).waveVec (γ s)))⟫_ℂ =
    ⟪X ((diagExpManifold a b).waveVec (γ s)), Y ((diagExpManifold a b).waveVec (γ s))⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp,
    isUnitaryConnection_diagExpConnection a b γ ht hs,
    (diagExpConnection a b).transport_mul_symm γ hs ht, one_apply_eq_self]

/-- `diagExpConnection a b` is of product form with `diagUnitary a b`. -/
theorem isProductForm_diagExpConnection (a b : ℝ) :
    IsProductForm (diagExpConnection a b) (diagUnitary a b) := by
  rw [isProductForm_def]
  exact ⟨fun θ _ ↦ isUnit_diagUnitary a b θ, fun γ t s _ _ ↦ by
    rw [diagExpConnection_transport, ringInverse_diagUnitary]⟩

private lemma hasDerivAt_diagExpTransport_path (a b : ℝ)
    {f : ℝ → EuclideanSpace ℝ (Fin 1)} {f' : ℝ} {t : ℝ}
    (hf : HasDerivAt (fun u ↦ f u 0) f' t) :
    HasDerivAt (fun u ↦ diagUnitary a b (f u) * (diagUnitary a b (f t)).adjoint)
      ((-(Complex.I * (Real.exp (f t 0) : ℂ)) * (f' : ℂ)) • KOp a b) t := by
  have hsingle : (fun u : ℝ ↦ diagUnitary a b (f u)) =
      (fun u : ℝ ↦ diagUnitary a b (EuclideanSpace.single 0 (f u 0))) := by
    funext u; congr 1; ext i; fin_cases i; simp
  have hcomp := (hasDerivAt_diagUnitary_coord a b (f t 0)).scomp t hf
  rw [show (fun x ↦ diagUnitary a b (EuclideanSpace.single 0 x)) ∘ (fun u ↦ f u 0) =
      fun u ↦ diagUnitary a b (f u) from hsingle.symm] at hcomp
  have hmul := hcomp.mul_const ((diagUnitary a b (f t)).adjoint)
  have hft : EuclideanSpace.single (0 : Fin 1) (f t 0) = f t := by ext i; fin_cases i; simp
  convert hmul using 1
  rw [hft, ← Complex.coe_smul, smul_mul_assoc, smul_mul_assoc, mul_assoc,
    diagUnitary_mul_adjoint_self, mul_one, smul_smul, mul_comm]

/-- Explicit quantum vector potential of `diagExpConnection a b` at `ℏ = 1`:
`A_0(θ) = exp(θ 0) • KOp a b`. -/
theorem vectorPotential_diagExpConnection (a b : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    vectorPotential (diagExpConnection a b) 1 0 θ = (Real.exp (θ 0) : ℂ) • KOp a b := by
  have hθ : θ ∈ (diagExpManifold a b).domain := Set.mem_univ θ
  rw [vectorPotential_of_mem (diagExpConnection a b) 1 0 hθ]
  have hf : HasDerivAt (fun u : ℝ ↦ (coordPath (diagExpManifold a b) hθ 0).toFun u 0) 1 0 := by
    have hfun : (fun u : ℝ ↦ (coordPath (diagExpManifold a b) hθ 0).toFun u 0) =
        fun u ↦ θ 0 + u := by funext u; simp [coordPath_apply]
    rw [hfun]; exact (hasDerivAt_id (0 : ℝ)).const_add (θ 0)
  have hder := hasDerivAt_diagExpTransport_path a b hf
  have hzero : (coordPath (diagExpManifold a b) hθ 0).toFun 0 = θ :=
    coordPath_zero (diagExpManifold a b) hθ 0
  rw [hzero] at hder
  have htrans : (fun t : ℝ ↦ (diagExpConnection a b).transport
      (coordPath (diagExpManifold a b) hθ 0) t 0) =
      fun t ↦ diagUnitary a b ((coordPath (diagExpManifold a b) hθ 0).toFun t) *
        (diagUnitary a b θ).adjoint := by funext t; rw [diagExpConnection_transport, hzero]
  rw [htrans, hder.deriv, smul_smul]
  simp only [Complex.ofReal_one, mul_one, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_mul, neg_neg,
    one_mul]

/-- `diagExpConnection a b` satisfies Assumption (A5) (`HasLinearVectorPotential`). -/
theorem hasLinearVectorPotential_diagExpConnection (a b : ℝ) :
    HasLinearVectorPotential (diagExpConnection a b) 1 := by
  rw [hasLinearVectorPotential_def]; intro γ t ht
  have hf : HasDerivAt (fun u ↦ γ u 0) (deriv γ.toFun t 0) t :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt t
      (paramPath_hasDerivAt γ ht)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hder := hasDerivAt_diagExpTransport_path a b hf
  have htrans : (fun u : ℝ ↦ (diagExpConnection a b).transport γ u t) =
      fun u ↦ diagUnitary a b (γ u) * (diagUnitary a b (γ t)).adjoint :=
    funext fun u ↦ diagExpConnection_transport a b γ u t
  rw [htrans]; convert hder using 1
  rw [Fin.sum_univ_one, vectorPotential_diagExpConnection, smul_smul, smul_smul,
    Complex.ofReal_one, div_one]; ring_nf

/-- Smooth logarithmic parameter path `γ(t) = (log t)` on `(0, ∞)`. -/
noncomputable def logGeodesic (a b : ℝ) : ParamPath (diagExpManifold a b) where
  toFun t := EuclideanSpace.single 0 (Real.log t)
  dom := Set.Ioi (0 : ℝ)
  isOpen_dom := isOpen_Ioi
  convex_dom := convex_Ioi 0
  nonempty_dom := ⟨1, zero_lt_one⟩
  mapsTo _ _ := Set.mem_univ _
  contDiffOn := by
    have hfun : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) (Real.log t)) =
        (fun r : ℝ ↦ r • coordVec 1 0) ∘ Real.log := by
      funext t; ext i; fin_cases i; simp [coordVec_apply]
    rw [hfun]
    exact (contDiff_id.smul contDiff_const).contDiffOn.comp
      ((Real.contDiffOn_log (n := ⊤)).mono fun _ ht ↦ ne_of_gt ht) (Set.mapsTo_univ _ _)

private lemma deriv_logGeodesic (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (logGeodesic a b).toFun t = t⁻¹ • coordVec 1 0 := by
  have hfun : (logGeodesic a b).toFun = fun u : ℝ ↦ Real.log u • coordVec 1 0 := by
    funext u; ext i; fin_cases i; simp [logGeodesic, coordVec_apply]
  rw [hfun]; exact ((Real.hasDerivAt_log (ne_of_gt ht)).smul_const (coordVec 1 0)).deriv

private lemma second_deriv_logGeodesic_one (a b : ℝ) :
    deriv (deriv (logGeodesic a b).toFun) 1 0 = -1 := by
  have hev : deriv (logGeodesic a b).toFun =ᶠ[𝓝 (1 : ℝ)]
      fun u : ℝ ↦ u⁻¹ • coordVec 1 0 := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with u hu; exact deriv_logGeodesic a b hu
  have hinv : HasDerivAt (fun u : ℝ ↦ u⁻¹ • coordVec 1 0)
      ((-(1 ^ 2)⁻¹ : ℝ) • coordVec 1 0) 1 :=
    (hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).smul_const (coordVec 1 0)
  rw [hev.deriv_eq, hinv.deriv]; simp [coordVec_apply]

private lemma pathHamiltonian_logGeodesic {a b : ℝ} {t : ℝ} (ht : t ∈ (logGeodesic a b).dom) :
    pathHamiltonian (diagExpConnection a b) 1 (logGeodesic a b) t = KOp a b := by
  have ht_pos : 0 < t := ht
  rw [pathHamiltonian_def, Fin.sum_univ_one, vectorPotential_diagExpConnection]
  have hderiv : deriv (logGeodesic a b).toFun t 0 = t⁻¹ := by
    rw [deriv_logGeodesic a b ht_pos]; simp [coordVec_apply]
  have hgamma : (logGeodesic a b) t 0 = Real.log t := by
    change (EuclideanSpace.single (0 : Fin 1) (Real.log t)) 0 = Real.log t; simp
  rw [hderiv, hgamma, Real.exp_log ht_pos, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ ht_pos.ne', Complex.ofReal_one, one_smul]

/-- `logGeodesic a b` is a geodesic of `diagExpConnection a b` at `ℏ = 1`. -/
theorem isGeodesic_logGeodesic (a b : ℝ) :
    IsGeodesic (diagExpConnection a b) 1 (logGeodesic a b) := by
  rw [isGeodesic_def, isAutoparallelAlong_def]; intro t s ht hs
  rw [pathHamiltonian_logGeodesic ht, pathHamiltonian_logGeodesic hs,
    diagExpConnection_transport, mul_assoc, adjoint_diagUnitary_comm_KOp, ← mul_assoc,
    diagUnitary_comm_KOp, mul_assoc]

/-- At `θ = 0`, the coordinate covariant derivative `∇_0 A_0(0)` equals `KOp a b`. -/
theorem covDerivCoord_diagExpConnection_zero (a b : ℝ) :
    covDerivCoord (diagExpConnection a b) 1 0
        (vectorPotential (diagExpConnection a b) 1 0) 0 = KOp a b := by
  rw [covDerivCoord_def, vectorPotential_diagExpConnection, commutator_self, smul_zero, add_zero,
    coordDeriv_def]
  have hfun : (fun t : ℝ ↦ vectorPotential (diagExpConnection a b) 1 0 (0 + t • coordVec 1 0)) =
      fun t : ℝ ↦ (Real.exp t : ℂ) • KOp a b := by
    funext t; rw [vectorPotential_diagExpConnection]; simp [coordVec_apply]
  rw [hfun]
  have hd : HasDerivAt (fun t : ℝ ↦ (Real.exp t : ℂ) • KOp a b)
      ((Real.exp 0 : ℂ) • KOp a b) 0 := (Real.hasDerivAt_exp 0).ofReal_comp.smul_const (KOp a b)
  rw [hd.deriv, Real.exp_zero, Complex.ofReal_one, one_smul]

private lemma kuboMoriInner_diagExp_KOp (a b a₁ b₁ a₂ b₂ : ℝ) :
    kuboMoriInner (diagExpManifold a b) 0 (KOp a₁ b₁) (KOp a₂ b₂) =
      (((a₁ * a₂ + b₁ * b₂) / 2 : ℝ) : ℂ) := by
  rw [kuboMoriInner_def]
  change ⟪KOp a₁ b₁ (diagUnitary a b 0 (gnsWaveVec stdONB2 halfWeights)),
    KOp a₂ b₂ (diagUnitary a b 0 (gnsWaveVec stdONB2 halfWeights))⟫_ℂ = _
  have hcomm (c d : ℝ) : KOp c d (diagUnitary a b 0 (gnsWaveVec stdONB2 halfWeights)) =
      diagUnitary a b 0 (KOp c d (gnsWaveVec stdONB2 halfWeights)) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, diagUnitary, KOp, ← leftRep_mul,
      ← leftRep_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  rw [hcomm a₁ b₁, hcomm a₂ b₂, ← ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp,
    adjoint_diagUnitary_mul_self, one_apply_eq_self,
    ← ContinuousLinearMap.adjoint_inner_right, KOp, adjoint_leftRep,
    Matrix.diagonal_conjTranspose]
  change ⟪gnsWaveVec stdONB2 halfWeights,
      (leftRep 2 (Matrix.diagonal (star ![(a₁ : ℂ), (b₁ : ℂ)])) *
        leftRep 2 (Matrix.diagonal ![(a₂ : ℂ), (b₂ : ℂ)]))
      (gnsWaveVec stdONB2 halfWeights)⟫_ℂ = _
  rw [← leftRep_mul, Matrix.diagonal_mul_diagonal,
    gns_expectation_eq_trace stdONB2 halfWeights_nonneg, trace_spectralDensity_mul]
  simp only [Fin.sum_univ_two, halfWeights, toEuclideanCLM_diagonal_stdONB2, inner_smul_right,
    orthonormal_iff_ite.mp stdONB2.orthonormal, ↓reduceIte, mul_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  push_cast; ring

/-- At `θ = 0`, the `(0, 0)` Gram matrix entry of `diagExpConnection a b` is `(a^2 + b^2) / 2`. -/
theorem gramMatrix_diagExpConnection_zero (a b : ℝ) :
    gramMatrix (diagExpConnection a b) 1 0 0 0 = (a ^ 2 + b ^ 2) / 2 := by
  rw [gramMatrix_apply, vectorPotential_diagExpConnection]
  simp only [PiLp.zero_apply, Real.exp_zero, Complex.ofReal_one, one_smul]
  rw [kuboMoriInner_diagExp_KOp, Complex.ofReal_re]; ring

/-- At `θ = 0`, the wave-vector expectation of `A_0(0)` is `(a + b) / 2`. -/
theorem expectation_diagExpConnection_zero (a b : ℝ) :
    ⟪vectorPotential (diagExpConnection a b) 1 0 0 ((diagExpManifold a b).waveVec 0),
      (diagExpManifold a b).waveVec 0⟫_ℂ = (((a + b) / 2 : ℝ) : ℂ) := by
  rw [vectorPotential_diagExpConnection]
  simp only [PiLp.zero_apply, Real.exp_zero, Complex.ofReal_one, one_smul]
  have h1 : (1 : GnsHilbert 2 →L[ℂ] GnsHilbert 2) = KOp 1 1 := by
    rw [KOp, ← leftRep_one]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hkm : ⟪KOp a b ((diagExpManifold a b).waveVec 0), (diagExpManifold a b).waveVec 0⟫_ℂ =
      kuboMoriInner (diagExpManifold a b) 0 (KOp a b) (KOp 1 1) := by
    rw [kuboMoriInner_def, ← h1]
    change _ = ⟪(1 : GnsHilbert 2 →L[ℂ] GnsHilbert 2) _, (1 : GnsHilbert 2 →L[ℂ] GnsHilbert 2) _⟫_ℂ
    simp only [one_apply_eq_self]
  rw [hkm, kuboMoriInner_diagExp_KOp]; simp

/-- At `θ = 0`, the `(0, 0)` metric tensor entry of `diagExpConnection a b` is `(a - b)^2 / 4`. -/
theorem metricTensor_diagExpConnection_zero (a b : ℝ) :
    metricTensor (diagExpConnection a b) 1 0 0 0 = (a - b) ^ 2 / 4 := by
  have hθ : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (diagExpManifold a b).domain := Set.mem_univ 0
  rw [metricTensor_apply, kuboMoriInner_one_right _ hθ, kuboMoriInner_one_left _ hθ,
    ← inner_conj_symm ((diagExpManifold a b).waveVec 0), expectation_diagExpConnection_zero,
    Complex.conj_ofReal, vectorPotential_diagExpConnection]
  simp only [PiLp.zero_apply, Real.exp_zero, Complex.ofReal_one, one_smul]
  rw [kuboMoriInner_diagExp_KOp, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  ring

/-- At `θ = 0`, `connCoeffLower (diagExpConnection a b) 1 0 0 0 0 = (a^2 + b^2) / 2`. -/
theorem connCoeffLower_diagExpConnection_zero (a b : ℝ) :
    connCoeffLower (diagExpConnection a b) 1 0 0 0 0 = (a ^ 2 + b ^ 2) / 2 := by
  rw [connCoeffLower_def, covDerivCoord_diagExpConnection_zero, vectorPotential_diagExpConnection]
  simp only [PiLp.zero_apply, Real.exp_zero, Complex.ofReal_one, one_smul]
  rw [kuboMoriInner_diagExp_KOp, Complex.ofReal_re]; ring

private lemma logGeodesic_one_eq_zero (a b : ℝ) : logGeodesic a b 1 = 0 := by
  change EuclideanSpace.single (0 : Fin 1) (Real.log 1) = 0; simp

private lemma matrix_fin1_inv_zero (M : Matrix (Fin 1) (Fin 1) ℝ) : M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv]

/-- Along the geodesic `logGeodesic 1 (-1)` of `diagExpConnection 1 (-1)`, all standing hypotheses
(unitarity, self-duality, Assumption A5, separating wave vector, invertible metric tensor, and
vanishing vector-potential expectations) hold at `t = 1`, yet
`d/dt A_0(γ t) |_{t=1} = KOp 1 (-1) ≠ 0 = (i/1)[A_0, H_γ]`. -/
theorem erratum_prop14_2b_geodesic_vectorPotential :
    let M := diagExpManifold 1 (-1)
    let C := diagExpConnection 1 (-1)
    let γ := logGeodesic 1 (-1)
    IsUnitaryConnection C ∧ IsDualConnection C C ∧ HasLinearVectorPotential C 1 ∧
      (M.algebra (γ 1)).IsSeparatingVector (M.waveVec (γ 1)) ∧
      IsUnit (metricTensor C 1 (γ 1)).det ∧
      ⟪vectorPotential C 1 0 (γ 1) (M.waveVec (γ 1)), M.waveVec (γ 1)⟫_ℂ = 0 ∧
      IsGeodesic C 1 γ ∧ (1 : ℝ) ∈ γ.dom ∧
      deriv (fun u ↦ vectorPotential C 1 0 (γ u)) 1 ≠
        (Complex.I / 1) •
          commutator (vectorPotential C 1 0 (γ 1)) (pathHamiltonian C 1 γ 1) := by
  refine ⟨isUnitaryConnection_diagExpConnection 1 (-1), isSelfDual_diagExpConnection 1 (-1),
    hasLinearVectorPotential_diagExpConnection 1 (-1), isSeparating_diagExpManifold 1 (-1) _,
    ?_, ?_, isGeodesic_logGeodesic 1 (-1), zero_lt_one, ?_⟩
  · rw [logGeodesic_one_eq_zero, Matrix.det_unique, Fin.default_eq_zero,
      metricTensor_diagExpConnection_zero]
    norm_num
  · rw [logGeodesic_one_eq_zero, expectation_diagExpConnection_zero]; norm_num
  · have hlhs : deriv (fun u ↦ vectorPotential (diagExpConnection 1 (-1)) 1 0
        (logGeodesic 1 (-1) u)) 1 = KOp 1 (-1) := by
      have hev : (fun u ↦ vectorPotential (diagExpConnection 1 (-1)) 1 0
          (logGeodesic 1 (-1) u)) =ᶠ[𝓝 (1 : ℝ)] fun u : ℝ ↦ (u : ℂ) • KOp 1 (-1) := by
        filter_upwards [Ioi_mem_nhds zero_lt_one] with u hu
        rw [vectorPotential_diagExpConnection]
        change (Real.exp (EuclideanSpace.single (0 : Fin 1) (Real.log u) 0) : ℂ) •
          KOp 1 (-1) = _
        rw [PiLp.single_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Real.exp_log hu]
      have hd : HasDerivAt (fun u : ℝ ↦ (u : ℂ) • KOp 1 (-1)) ((1 : ℂ) • KOp 1 (-1)) 1 :=
        ((hasDerivAt_id (1 : ℝ)).ofReal_comp).smul_const (KOp 1 (-1))
      rw [hev.deriv_eq, hd.deriv, one_smul]
    have hrhs : (Complex.I / 1) •
        commutator (vectorPotential (diagExpConnection 1 (-1)) 1 0 (logGeodesic 1 (-1) 1))
          (pathHamiltonian (diagExpConnection 1 (-1)) 1 (logGeodesic 1 (-1)) 1) = 0 := by
      rw [pathHamiltonian_logGeodesic zero_lt_one, logGeodesic_one_eq_zero,
        vectorPotential_diagExpConnection]
      simp only [PiLp.zero_apply, Real.exp_zero, Complex.ofReal_one, one_smul, commutator_self,
        smul_zero]
    rw [hlhs, hrhs]; intro hK
    rw [KOp, ← map_zero (leftRepStarAlgHom 2)] at hK
    have hmat := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (leftRep_injective hK)
    simp at hmat

/-- When vector-potential expectations are nonzero, raising `connCoeffLower` with `metricTensor⁻¹`
fails both `Re(·, ·)_θ`-orthogonality and the Riemannian geodesic equation: for `(a, b) = (2, 0)`,
all standing assumptions hold and `logGeodesic 2 0` is a geodesic, yet the `connCoeffUpper`
projection inner product and geodesic residual are nonzero (whereas `connCoeffUpperGram` gives
`0`). -/
theorem erratum_nabla_exp_and_prop14_2c_geodesicEq :
    let M := diagExpManifold 2 0
    let C := diagExpConnection 2 0
    let γ := logGeodesic 2 0
    IsUnitaryConnection C ∧ IsDualConnection C C ∧ HasLinearVectorPotential C 1 ∧
      (M.algebra (γ 1)).IsSeparatingVector (M.waveVec (γ 1)) ∧
      IsUnit (metricTensor C 1 (γ 1)).det ∧ IsGeodesic C 1 γ ∧ (1 : ℝ) ∈ γ.dom ∧
      (kuboMoriInner M 0
          (covDerivCoord C 1 0 (vectorPotential C 1 0) 0 -
            ∑ r : Fin 1, (connCoeffUpper C 1 0 r 0 0 : ℂ) • vectorPotential C 1 r 0)
          (vectorPotential C 1 0 0)).re ≠ 0 ∧
      deriv (deriv γ.toFun) 1 0 +
          ∑ p : Fin 1, ∑ q : Fin 1,
            connCoeffUpper C 1 (γ 1) 0 p q * deriv γ.toFun 1 p * deriv γ.toFun 1 q ≠ 0 ∧
      deriv (deriv γ.toFun) 1 0 +
          ∑ p : Fin 1, ∑ q : Fin 1,
            connCoeffUpperGram C 1 (γ 1) 0 p q * deriv γ.toFun 1 p * deriv γ.toFun 1 q = 0 := by
  have hGamma : connCoeffUpper (diagExpConnection 2 0) 1 0 0 0 0 = 2 := by
    rw [connCoeffUpper_def, Fin.sum_univ_one, matrix_fin1_inv_zero,
      metricTensor_diagExpConnection_zero, connCoeffLower_diagExpConnection_zero]; norm_num
  have hGammaG : connCoeffUpperGram (diagExpConnection 2 0) 1 0 0 0 0 = 1 := by
    rw [connCoeffUpperGram_def, Fin.sum_univ_one, matrix_fin1_inv_zero,
      gramMatrix_diagExpConnection_zero, connCoeffLower_diagExpConnection_zero]; norm_num
  have hderiv1 : deriv (logGeodesic 2 0).toFun 1 0 = 1 := by
    rw [deriv_logGeodesic 2 0 zero_lt_one]; simp [coordVec_apply]
  refine ⟨isUnitaryConnection_diagExpConnection 2 0, isSelfDual_diagExpConnection 2 0,
    hasLinearVectorPotential_diagExpConnection 2 0, isSeparating_diagExpManifold 2 0 _,
    ?_, isGeodesic_logGeodesic 2 0, zero_lt_one, ?_, ?_, ?_⟩
  · rw [logGeodesic_one_eq_zero, Matrix.det_unique, Fin.default_eq_zero,
      metricTensor_diagExpConnection_zero]; norm_num
  · rw [covDerivCoord_diagExpConnection_zero, Fin.sum_univ_one, hGamma,
      vectorPotential_diagExpConnection]
    simp only [PiLp.zero_apply, Real.exp_zero, Complex.ofReal_one, one_smul]
    have hsub : KOp 2 0 - ((2 : ℝ) : ℂ) • KOp 2 0 = (-1 : ℂ) • KOp 2 0 := by
      simp only [Complex.ofReal_ofNat]; module
    rw [hsub, kuboMoriInner_smul_left, kuboMoriInner_diagExp_KOp]; norm_num
  · rw [logGeodesic_one_eq_zero, second_deriv_logGeodesic_one]
    simp only [Fin.sum_univ_one, hGamma, hderiv1]; norm_num
  · rw [logGeodesic_one_eq_zero, second_deriv_logGeodesic_one]
    simp only [Fin.sum_univ_one, hGammaG, hderiv1]; norm_num

end DiagExpFamily

/-! ### 3. Explicit Density-Matrix Connection Counterexamples -/

section DensityMatrixCounterexamples

private lemma ps_pos (i : Fin 2) : 0 < ![(1 / 3 : ℝ), 2 / 3] i := by fin_cases i <;> norm_num
private lemma pt_pos (i : Fin 2) : 0 < ![(2 / 3 : ℝ), 1 / 3] i := by fin_cases i <;> norm_num

private lemma rpow_fourth_pow4 (x : ℝ) (hx : 0 ≤ x) (r : ℝ) :
    (x ^ r) ^ (4 : ℕ) = x ^ (4 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm r (4 : ℕ)]; norm_cast

private lemma rpow_neg_quarter_mul_inv_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 4 : ℝ)) * (Real.sqrt x)⁻¹ = x ^ (-(3 / 4 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]; norm_num

private lemma rpow_quarter_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 4 : ℝ) * Real.sqrt x = x ^ (3 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; norm_num

private lemma two_thirds_rpow_eq (r : ℝ) :
    (2 / 3 : ℝ) ^ r * (1 / 3 : ℝ) ^ (-r) = (2 : ℝ) ^ r := by
  rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num),
    ← Real.mul_rpow (by norm_num) (by norm_num)]
  norm_num

private lemma tmul00_inner_self :
    ⟪HilbertTensor.tmul ℂ (stdONB2 0) (stdONB2 0),
      HilbertTensor.tmul ℂ (stdONB2 0) (stdONB2 0)⟫_ℂ = 1 := by simp

private lemma tmul00_inner_tmul11 :
    ⟪HilbertTensor.tmul ℂ (stdONB2 0) (stdONB2 0),
      HilbertTensor.tmul ℂ (stdONB2 1) (stdONB2 1)⟫_ℂ = 0 := by
  rw [HilbertTensor.inner_tmul, orthonormal_iff_ite.mp stdONB2.orthonormal]; simp

private lemma tmul00_inner_gnsWaveVec (p : Fin 2 → ℝ) :
    ⟪HilbertTensor.tmul ℂ (stdONB2 0) (stdONB2 0), gnsWaveVec stdONB2 p⟫_ℂ =
      (Real.sqrt (p 0) : ℂ) := by
  rw [gnsWaveVec_eq_fin2, inner_add_right, inner_smul_right, inner_smul_right,
    tmul00_inner_self, tmul00_inner_tmul11, mul_one, mul_zero, add_zero]

/-- For non-uniform density weights `(1/3, 2/3)`, `densMatMetricOp` (`ρ^(-1/4) ⊗ I`) does not fix
the purifying GNS wave vector `gnsWaveVec`. -/
theorem erratum_densmat_metricOp_ne_waveVec :
    let ps : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
    densMatMetricOp stdONB2 ps (gnsWaveVec stdONB2 ps) ≠ gnsWaveVec stdONB2 ps := by
  intro ps h
  have h0 := congrArg
    (fun w : GnsHilbert 2 ↦ ⟪HilbertTensor.tmul ℂ (stdONB2 0) (stdONB2 0), w⟫_ℂ) h
  rw [gnsWaveVec_eq_fin2 ps, map_add, map_smul, map_smul,
    densMatMetricOp_tmul stdONB2 ps_pos 0 0, densMatMetricOp_tmul stdONB2 ps_pos 1 1,
    inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    tmul00_inner_self, tmul00_inner_tmul11, mul_one, mul_zero, mul_zero, add_zero,
    ← gnsWaveVec_eq_fin2 ps, tmul00_inner_gnsWaveVec] at h0
  have hre : Real.sqrt (ps 0) * (ps 0) ^ (-(1 / 4 : ℝ)) = Real.sqrt (ps 0) := by
    simpa only [← Complex.ofReal_mul, Complex.ofReal_re] using congrArg Complex.re h0
  have hpow : (ps 0) ^ (-(1 / 4 : ℝ)) = 1 :=
    mul_left_cancel₀ (Real.sqrt_pos.mpr (ps_pos 0)).ne' (by simpa only [mul_one] using hre)
  have hpow4 := congrArg (fun y : ℝ ↦ y ^ (4 : ℕ)) hpow
  rw [rpow_fourth_pow4 (ps 0) (ps_pos 0).le (-(1 / 4 : ℝ)), one_pow] at hpow4
  have hneg : (1 / 3 : ℝ) ^ (-1 : ℝ) = 1 := by
    simpa only [ps, Matrix.cons_val_zero, show (4 : ℝ) * -(1 / 4 : ℝ) = -1 by norm_num] using hpow4
  norm_num [Real.rpow_neg_one] at hneg

/-- For distinct diagonal density weights `(1/3, 2/3)` and `(2/3, 1/3)`, the adjoint of reverse
`densMatTransport` fails to transport `gnsWaveVec stdONB2 ps` to `gnsWaveVec stdONB2 pt`. -/
theorem erratum_densmat_adjoint_transport_ne_waveVec :
    let ps : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
    let pt : Fin 2 → ℝ := ![(2 / 3 : ℝ), 1 / 3]
    (densMatTransport stdONB2 stdONB2 pt ps).adjoint (gnsWaveVec stdONB2 ps) ≠
      gnsWaveVec stdONB2 pt := by
  intro ps pt h
  have h0 := congrArg
    (fun w : GnsHilbert 2 ↦ ⟪HilbertTensor.tmul ℂ (stdONB2 0) (stdONB2 0), w⟫_ℂ) h
  rw [ContinuousLinearMap.adjoint_inner_right, densMatTransport_tmul, inner_smul_left,
    tmul00_inner_gnsWaveVec, tmul00_inner_gnsWaveVec, Complex.conj_ofReal] at h0
  have hre : Real.sqrt (ps 0) / Real.sqrt (pt 0) * Real.sqrt (ps 0) = Real.sqrt (pt 0) := by
    simpa only [← Complex.ofReal_mul, Complex.ofReal_re] using congrArg Complex.re h0
  have hsq : Real.sqrt (ps 0) * Real.sqrt (ps 0) = Real.sqrt (pt 0) * Real.sqrt (pt 0) := by
    have hpt_ne : Real.sqrt (pt 0) ≠ 0 := (Real.sqrt_pos.mpr (pt_pos 0)).ne'
    calc Real.sqrt (ps 0) * Real.sqrt (ps 0)
        = (Real.sqrt (ps 0) / Real.sqrt (pt 0) * Real.sqrt (ps 0)) * Real.sqrt (pt 0) := by
          field_simp [hpt_ne]
      _ = Real.sqrt (pt 0) * Real.sqrt (pt 0) := by rw [hre]
  rw [Real.mul_self_sqrt (ps_pos 0).le, Real.mul_self_sqrt (pt_pos 0).le] at hsq
  norm_num [ps, pt] at hsq

/-- For distinct commuting density matrices with weights `(1/3, 2/3)` and `(2/3, 1/3)`,
`dualDensMatTransport` equals `1` and does not map `gnsWaveVec stdONB2 ps` to
`gnsWaveVec stdONB2 pt`. -/
theorem erratum_densmat_dual_ne_waveVec :
    let ps : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
    let pt : Fin 2 → ℝ := ![(2 / 3 : ℝ), 1 / 3]
    dualDensMatTransport stdONB2 stdONB2 ps pt (gnsWaveVec stdONB2 ps) ≠
      gnsWaveVec stdONB2 pt := by
  intro ps pt h
  rw [dualDensMatTransport_eq_one_of_commuting stdONB2 ps_pos pt_pos, one_apply_eq_self] at h
  have h0 := congrArg
    (fun w : GnsHilbert 2 ↦ ⟪HilbertTensor.tmul ℂ (stdONB2 0) (stdONB2 0), w⟫_ℂ) h
  rw [tmul00_inner_gnsWaveVec, tmul00_inner_gnsWaveVec] at h0
  have hre : Real.sqrt (ps 0) = Real.sqrt (pt 0) := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re h0
  have hsq := congrArg (fun y : ℝ ↦ y * y) hre
  rw [Real.mul_self_sqrt (ps_pos 0).le, Real.mul_self_sqrt (pt_pos 0).le] at hsq
  norm_num [ps, pt] at hsq

/-- For distinct commuting density matrices with weights `(1/3, 2/3)` and `(2/3, 1/3)`, the
Kubo–Mori duality inner product identity fails for `(densMatTransport, dualDensMatTransport)` on
the diagonal projection `leftRep 2 (Matrix.diagonal ![1, 0])`. -/
theorem erratum_densmat_duality_inner_ne :
    let ps : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
    let pt : Fin 2 → ℝ := ![(2 / 3 : ℝ), 1 / 3]
    let X := leftRep 2 (Matrix.diagonal ![(1 : ℂ), 0])
    X ∈ leftMatrixVonNeumann 2 ∧
      ⟪densMatMetricOp stdONB2 pt
          ((densMatTransport stdONB2 stdONB2 ps pt * X *
            densMatTransport stdONB2 stdONB2 pt ps) (gnsWaveVec stdONB2 pt)),
        densMatMetricOp stdONB2 pt
          ((dualDensMatTransport stdONB2 stdONB2 ps pt * X *
            dualDensMatTransport stdONB2 stdONB2 pt ps) (gnsWaveVec stdONB2 pt))⟫_ℂ ≠
        ⟪densMatMetricOp stdONB2 ps (X (gnsWaveVec stdONB2 ps)),
          densMatMetricOp stdONB2 ps (X (gnsWaveVec stdONB2 ps))⟫_ℂ := by
  intro ps pt X
  refine ⟨mem_leftMatrixVonNeumann_iff.mpr ⟨_, rfl⟩, fun h ↦ ?_⟩
  have hX_conj : densMatTransport stdONB2 stdONB2 ps pt * X *
      densMatTransport stdONB2 stdONB2 pt ps = X := by
    refine gns_hom_ext_basis stdONB2 fun i j ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, densMatTransport_tmul]
    simp only [map_smul, X, leftRep_diagonal_tmul]
    fin_cases i
    · have hs_ne : Real.sqrt (ps 0) ≠ 0 := (Real.sqrt_pos.mpr (ps_pos 0)).ne'
      have ht_ne : Real.sqrt (pt 0) ≠ 0 := (Real.sqrt_pos.mpr (pt_pos 0)).ne'
      change ((Real.sqrt (ps 0) / Real.sqrt (pt 0) : ℝ) : ℂ) •
          ((1 : ℂ) • densMatTransport stdONB2 stdONB2 ps pt
            (HilbertTensor.tmul ℂ (stdONB2 0) (stdONB2 j))) =
        (1 : ℂ) • HilbertTensor.tmul ℂ (stdONB2 0) (stdONB2 j)
      rw [one_smul, one_smul, densMatTransport_tmul, smul_smul, ← Complex.ofReal_mul,
        show Real.sqrt (ps 0) / Real.sqrt (pt 0) * (Real.sqrt (pt 0) / Real.sqrt (ps 0)) = 1
          by field_simp [hs_ne, ht_ne], Complex.ofReal_one, one_smul]
    · simp
  have hinner_sq (p : Fin 2 → ℝ) (hp : ∀ i, 0 < p i) :
      (⟪densMatMetricOp stdONB2 p (X (gnsWaveVec stdONB2 p)),
        densMatMetricOp stdONB2 p (X (gnsWaveVec stdONB2 p))⟫_ℂ).re = Real.sqrt (p 0) := by
    have hX_wave : X (gnsWaveVec stdONB2 p) =
        (Real.sqrt (p 0) : ℂ) • HilbertTensor.tmul ℂ (stdONB2 0) (stdONB2 0) := by
      dsimp [X]
      rw [gnsWaveVec_eq_fin2 p, map_add, map_smul, map_smul, leftRep_diagonal_tmul,
        leftRep_diagonal_tmul]
      simp
    rw [hX_wave, map_smul, densMatMetricOp_tmul stdONB2 hp 0 0, smul_smul, inner_smul_left,
      inner_smul_right, tmul00_inner_self, mul_one, ← Complex.ofReal_mul, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re,
      show (Real.sqrt (p 0) * (p 0) ^ (-(1 / 4 : ℝ))) *
          (Real.sqrt (p 0) * (p 0) ^ (-(1 / 4 : ℝ))) =
        (Real.sqrt (p 0) * Real.sqrt (p 0)) *
          ((p 0) ^ (-(1 / 4 : ℝ)) * (p 0) ^ (-(1 / 4 : ℝ))) by ring,
      Real.mul_self_sqrt (hp 0).le, ← Real.rpow_add (hp 0)]
    nth_rw 1 [← Real.rpow_one (p 0)]
    rw [← Real.rpow_add (hp 0), show (1 : ℝ) + (-(1 / 4 : ℝ) + -(1 / 4 : ℝ)) = 1 / 2 by norm_num,
      Real.sqrt_eq_rpow]
  rw [hX_conj, dualDensMatTransport_eq_one_of_commuting stdONB2 ps_pos pt_pos,
    dualDensMatTransport_eq_one_of_commuting stdONB2 pt_pos ps_pos, one_mul, mul_one] at h
  have hre := congrArg Complex.re h
  rw [hinner_sq pt pt_pos, hinner_sq ps ps_pos] at hre
  have hsq := congrArg (fun y : ℝ ↦ y * y) hre
  rw [Real.mul_self_sqrt (pt_pos 0).le, Real.mul_self_sqrt (ps_pos 0).le] at hsq
  norm_num [ps, pt] at hsq

/-- For distinct commuting density matrices with weights `(1/3, 2/3)` and `(2/3, 1/3)`, the three
operators `P1 = T_t Π★ T_s⁻¹`, `P2 = T_t⁻¹ Π★ T_s` (`selfDualDensMatTransport`), and
`P3 = (ρ_t^(1/4) ⊗ I) Π (ρ_s^(-1/4) ⊗ I)` are pairwise distinct. -/
theorem erratum_densmat_pi0_formulas_ne :
    let ps : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]
    let pt : Fin 2 → ℝ := ![(2 / 3 : ℝ), 1 / 3]
    let P1 := densMatMetricOp stdONB2 pt * dualDensMatTransport stdONB2 stdONB2 ps pt *
      leftRep 2 (matRpow (spectralDensity stdONB2 ps) (1 / 4 : ℝ))
    let P2 := selfDualDensMatTransport stdONB2 stdONB2 ps pt
    let P3 := leftRep 2 (matRpow (spectralDensity stdONB2 pt) (1 / 4 : ℝ)) *
      densMatTransport stdONB2 stdONB2 ps pt *
      leftRep 2 (matRpow (spectralDensity stdONB2 ps) (-(1 / 4 : ℝ)))
    P1 ≠ P2 ∧ P1 ≠ P3 ∧ P2 ≠ P3 := by
  intro ps pt P1 P2 P3
  let v₀ := HilbertTensor.tmul ℂ (stdONB2 0) (stdONB2 0)
  have hP1 : P1 v₀ = (((2 : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) • v₀ := by
    change densMatMetricOp stdONB2 pt (dualDensMatTransport stdONB2 stdONB2 ps pt
        (leftRep 2 (matRpow (spectralDensity stdONB2 ps) (1 / 4 : ℝ)) v₀)) = _
    rw [matRpow_spectralDensity stdONB2 ps_pos, leftRep_tmul, toEuclideanCLM_spectralDensity,
      spectralCLM_apply_basis, HilbertTensor.smul_tmul', map_smul,
      dualDensMatTransport_tmul stdONB2 stdONB2 ps_pos pt_pos 0 0, map_smul,
      densMatMetricOp_tmul stdONB2 pt_pos 0 0, smul_smul, ← Complex.ofReal_mul]
    have hval : ps 0 ^ (1 / 4 : ℝ) * pt 0 ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [mul_comm]
      simpa only [ps, pt, Matrix.cons_val_zero, neg_neg] using two_thirds_rpow_eq (-(1 / 4 : ℝ))
    rw [hval]
  have hP2 : P2 v₀ = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) • v₀ := by
    rw [selfDualDensMatTransport_tmul stdONB2 stdONB2 ps_pos pt_pos 0 0]
    have hval : pt 0 ^ (1 / 4 : ℝ) * ps 0 ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
      simpa only [ps, pt, Matrix.cons_val_zero] using two_thirds_rpow_eq (1 / 4 : ℝ)
    rw [hval]
  have hP3 : P3 v₀ = (((2 : ℝ) ^ (3 / 4 : ℝ) : ℝ) : ℂ) • v₀ := by
    change leftRep 2 (matRpow (spectralDensity stdONB2 pt) (1 / 4 : ℝ))
        (densMatTransport stdONB2 stdONB2 ps pt
          (leftRep 2 (matRpow (spectralDensity stdONB2 ps) (-(1 / 4 : ℝ))) v₀)) = _
    rw [matRpow_spectralDensity stdONB2 ps_pos, matRpow_spectralDensity stdONB2 pt_pos,
      leftRep_tmul, toEuclideanCLM_spectralDensity, spectralCLM_apply_basis,
      HilbertTensor.smul_tmul', map_smul, densMatTransport_tmul, map_smul, map_smul,
      leftRep_tmul, toEuclideanCLM_spectralDensity, spectralCLM_apply_basis,
      HilbertTensor.smul_tmul', smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have hval : ps 0 ^ (-(1 / 4 : ℝ)) * (Real.sqrt (pt 0) / Real.sqrt (ps 0)) *
        pt 0 ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (3 / 4 : ℝ) := by
      rw [show ps 0 ^ (-(1 / 4 : ℝ)) * (Real.sqrt (pt 0) / Real.sqrt (ps 0)) *
          pt 0 ^ (1 / 4 : ℝ) = (pt 0 ^ (1 / 4 : ℝ) * Real.sqrt (pt 0)) *
            (ps 0 ^ (-(1 / 4 : ℝ)) * (Real.sqrt (ps 0))⁻¹) by ring,
        rpow_quarter_mul_sqrt (pt_pos 0), rpow_neg_quarter_mul_inv_sqrt (ps_pos 0)]
      simpa only [ps, pt, Matrix.cons_val_zero] using two_thirds_rpow_eq (3 / 4 : ℝ)
    rw [hval]
  have ne_of_exp {A B : GnsHilbert 2 →L[ℂ] GnsHilbert 2} {r₁ r₂ : ℝ}
      (hA : A v₀ = (((2 : ℝ) ^ r₁ : ℝ) : ℂ) • v₀)
      (hB : B v₀ = (((2 : ℝ) ^ r₂ : ℝ) : ℂ) • v₀)
      (h4 : (2 : ℝ) ^ (4 * r₁) ≠ (2 : ℝ) ^ (4 * r₂)) : A ≠ B := fun hAB ↦ by
    have h0 := congrArg (fun w : GnsHilbert 2 ↦ (⟪v₀, w⟫_ℂ).re) (DFunLike.congr_fun hAB v₀)
    rw [hA, hB, inner_smul_right, inner_smul_right, tmul00_inner_self, mul_one, mul_one,
      Complex.ofReal_re, Complex.ofReal_re] at h0
    have hpow := congrArg (fun y : ℝ ↦ y ^ (4 : ℕ)) h0
    rw [rpow_fourth_pow4 2 (by norm_num), rpow_fourth_pow4 2 (by norm_num)] at hpow
    exact h4 hpow
  refine ⟨ne_of_exp hP1 hP2 ?_, ne_of_exp hP1 hP3 ?_, ne_of_exp hP2 hP3 ?_⟩ <;>
    norm_num [Real.rpow_neg_one, Real.rpow_one,
      show (4 : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

end DensityMatrixCounterexamples

end Papers.arxiv_2401_17908
