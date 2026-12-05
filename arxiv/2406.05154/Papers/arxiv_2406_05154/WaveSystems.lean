module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Nemeth, Kurt Nihei, Alex Loddoch,
   Anusha Sekar, Ken Bube, John Washbourne, Luke Decker, Sam Kaplan, Chunling Wu, Andrey
   Shabelansky, Milad Bader, Ovidiu Cristea, Ziyi Yin, "Superstep wavefield propagation",
   arXiv:2406.05154 (v1), https://arxiv.org/abs/2406.05154v1, DOI:
   https://doi.org/10.1016/j.wavemoti.2024.103489. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian
public import Papers.arxiv_2406_05154.FirstOrder
public import Papers.arxiv_2406_05154.SecondOrder

/-!
# First-Order Acoustic, 9×9 Elastic Voigt, and 5×5 VTI Wave Systems

Formalizes Appendices B, C, D, and the second-order acoustic wave system of Appendix E
(`eq:appFirstOrder1`–`eq:appFirstOrder4`, `eq:appFirstOrderElastic1`–`eq:appFirstOrderElastic4`,
`eq:appFirstOrderVTI1`–`eq:appFirstOrderVTI5`, `eq:appSecondOrder1`–`eq:appSecondOrder5`) of
Nemeth et al., *Superstep wavefield propagation* (`arXiv:2406.05154v1`), together with concrete
finite-difference joint non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2406_05154.acousticVelOp`, `Papers.arxiv_2406_05154.acousticPressOp`,
  `Papers.arxiv_2406_05154.acousticFirstOrderGenerator`,
  `Papers.arxiv_2406_05154.acousticFirstOrderStepMatrix`,
  `Papers.arxiv_2406_05154.acousticPress_isSecondOrderWaveTraj`: staggered first-order acoustic
  system, superstep propagator, reduction to the second-order acoustic wave scheme, and
  concrete 1D/2D Dirichlet and periodic instantiations (`eq:appFirstOrder1`–`eq:appFirstOrder4`,
  `eq:appSecondOrder1`–`eq:appSecondOrder5`).
* `Papers.arxiv_2406_05154.voigtDivBlock`, `Papers.arxiv_2406_05154.voigtStrainBlock`,
  `Papers.arxiv_2406_05154.voigtStrainBlock_eq_neg_transpose`,
  `Papers.arxiv_2406_05154.elasticVelOp`, `Papers.arxiv_2406_05154.elasticStressOp`,
  `Papers.arxiv_2406_05154.elasticFirstOrderGenerator`,
  `Papers.arxiv_2406_05154.elasticFirstOrderStepMatrix`,
  `Papers.arxiv_2406_05154.skewSymm_elasticEnergy_mul_generator`: 9-component 3D elastic Voigt
  first-order system, skew-adjointness of `∇_{6×3}` and `∇_{3×6}`, energy skew-symmetry, and
  superstep propagator (`eq:appFirstOrderElastic1`–`eq:appFirstOrderElastic4`).
* `Papers.arxiv_2406_05154.vtiVelOp`, `Papers.arxiv_2406_05154.vtiStressOp`,
  `Papers.arxiv_2406_05154.vtiFirstOrderGenerator`,
  `Papers.arxiv_2406_05154.vtiFirstOrderStepMatrix`,
  `Papers.arxiv_2406_05154.vtiVerticalCouplingMatrix`,
  `Papers.arxiv_2406_05154.det_vtiVerticalCouplingMatrix`,
  `Papers.arxiv_2406_05154.vtiStressOp_mul_vtiVelOp_const`: 5-component VTI acoustic first-order
  system, rank-1 vertical coupling matrix, and homogeneous second-order decoupling
  (`eq:appFirstOrderVTI1`–`eq:appFirstOrderVTI5`).
* `Papers.arxiv_2406_05154.acoustic1D_joint_witness`,
  `Papers.arxiv_2406_05154.acoustic2D_joint_witness`,
  `Papers.arxiv_2406_05154.vti5_joint_witness`,
  `Papers.arxiv_2406_05154.elastic9_joint_witness`: concrete finite-difference joint non-vacuity
  witnesses across 1D (`Fin 3`), 2D (`Fin 2 × Fin 2`), 5-component VTI, and 9-component elastic
  systems.

## Source correspondence

* Appendix B (`Superstepping_main.tex`, lines 1470–1543, `eq:appFirstOrder1`–`eq:appFirstOrder4`).
* Appendix C (`Superstepping_main.tex`, lines 1544–1675,
  `eq:appFirstOrderElastic1`–`eq:appFirstOrderElastic4`).
* Appendix D (`Superstepping_main.tex`, lines 1676–1784,
  `eq:appFirstOrderVTI1`–`eq:appFirstOrderVTI5`).
* Appendix E (`Superstepping_main.tex`, lines 1785–1845,
  `eq:appSecondOrder1`–`eq:appSecondOrder5`).

## Formalization Notes

None in Appendices B–D or lines 1785–1845 of Appendix E (see `Errata.lean` for
`eq:appSecondOrderB6`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2406_05154

/-! ### 1. Appendix B & E: First-Order and Second-Order Acoustic Wave Systems -/

section AcousticDefs

variable {ι_v ι_p R : Type*}

/-- Acoustic velocity spatial operator `A = -diag(1/ρ) * ∇` (`eq:appFirstOrder1`). -/
def acousticVelOp [Fintype ι_v] [DecidableEq ι_v] [CommRing R]
    (invRho : ι_v → R) (grad : Matrix ι_v ι_p R) : Matrix ι_v ι_p R :=
  -(Matrix.diagonal invRho * grad)

/-- Definitional expansion of `acousticVelOp`. -/
theorem acousticVelOp_def [Fintype ι_v] [DecidableEq ι_v] [CommRing R]
    (invRho : ι_v → R) (grad : Matrix ι_v ι_p R) :
    acousticVelOp invRho grad = -(Matrix.diagonal invRho * grad) := by rfl

/-- Entrywise evaluation of `acousticVelOp`. -/
@[simp] theorem acousticVelOp_apply [Fintype ι_v] [DecidableEq ι_v] [CommRing R]
    (invRho : ι_v → R) (grad : Matrix ι_v ι_p R) (i : ι_v) (j : ι_p) :
    acousticVelOp invRho grad i j = -(invRho i * grad i j) := by simp [acousticVelOp_def]

/-- Acoustic pressure spatial operator `B = -diag(κ) * ∇·` (`eq:appFirstOrder1`). -/
def acousticPressOp [Fintype ι_p] [DecidableEq ι_p] [CommRing R]
    (kappa : ι_p → R) (div : Matrix ι_p ι_v R) : Matrix ι_p ι_v R :=
  -(Matrix.diagonal kappa * div)

/-- Definitional expansion of `acousticPressOp`. -/
theorem acousticPressOp_def [Fintype ι_p] [DecidableEq ι_p] [CommRing R]
    (kappa : ι_p → R) (div : Matrix ι_p ι_v R) :
    acousticPressOp kappa div = -(Matrix.diagonal kappa * div) := by rfl

/-- Entrywise evaluation of `acousticPressOp`. -/
@[simp] theorem acousticPressOp_apply [Fintype ι_p] [DecidableEq ι_p] [CommRing R]
    (kappa : ι_p → R) (div : Matrix ι_p ι_v R) (i : ι_p) (j : ι_v) :
    acousticPressOp kappa div i j = -(kappa i * div i j) := by simp [acousticPressOp_def]

/-- First-order acoustic block generator `[[0, -1/ρ ∇], [-κ ∇·, 0]]` (`eq:appFirstOrder1`). -/
def acousticFirstOrderGenerator [Fintype ι_v] [Fintype ι_p] [DecidableEq ι_v] [DecidableEq ι_p]
    [CommRing R] (invRho : ι_v → R) (kappa : ι_p → R)
    (grad : Matrix ι_v ι_p R) (div : Matrix ι_p ι_v R) : Matrix (ι_v ⊕ ι_p) (ι_v ⊕ ι_p) R :=
  firstOrderGenerator (acousticVelOp invRho grad) (acousticPressOp kappa div)

/-- Definitional expansion of `acousticFirstOrderGenerator`. -/
theorem acousticFirstOrderGenerator_def [Fintype ι_v] [Fintype ι_p] [DecidableEq ι_v]
    [DecidableEq ι_p] [CommRing R] (invRho : ι_v → R) (kappa : ι_p → R)
    (grad : Matrix ι_v ι_p R) (div : Matrix ι_p ι_v R) :
    acousticFirstOrderGenerator invRho kappa grad div =
      firstOrderGenerator (acousticVelOp invRho grad) (acousticPressOp kappa div) := by rfl

/-- Single-step first-order acoustic superstep matrix (`eq:appFirstOrder3`). -/
def acousticFirstOrderStepMatrix [Fintype ι_v] [Fintype ι_p] [DecidableEq ι_v] [DecidableEq ι_p]
    [CommRing R] (dt : R) (invRho : ι_v → R) (kappa : ι_p → R)
    (grad : Matrix ι_v ι_p R) (div : Matrix ι_p ι_v R) : Matrix (ι_v ⊕ ι_p) (ι_v ⊕ ι_p) R :=
  firstOrderStepMatrix (dt • acousticVelOp invRho grad) (dt • acousticPressOp kappa div)

/-- Definitional expansion of `acousticFirstOrderStepMatrix`. -/
theorem acousticFirstOrderStepMatrix_def [Fintype ι_v] [Fintype ι_p] [DecidableEq ι_v]
    [DecidableEq ι_p] [CommRing R] (dt : R) (invRho : ι_v → R) (kappa : ι_p → R)
    (grad : Matrix ι_v ι_p R) (div : Matrix ι_p ι_v R) :
    acousticFirstOrderStepMatrix dt invRho kappa grad div = firstOrderStepMatrix
      (dt • acousticVelOp invRho grad) (dt • acousticPressOp kappa div) := by rfl

end AcousticDefs

section AcousticTheory

variable {ι_v ι_p R : Type*} [Fintype ι_v] [Fintype ι_p] [DecidableEq ι_v] [DecidableEq ι_p]
variable [CommRing R]

/-- Product `B * A = diag(κ) * div * (diag(1/ρ) * grad)` of the acoustic operators. -/
theorem acousticPressOp_mul_acousticVelOp (invRho : ι_v → R) (kappa : ι_p → R)
    (grad : Matrix ι_v ι_p R) (div : Matrix ι_p ι_v R) :
    acousticPressOp kappa div * acousticVelOp invRho grad =
      Matrix.diagonal kappa * div * (Matrix.diagonal invRho * grad) := by
  rw [acousticPressOp_def, acousticVelOp_def, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.mul_assoc]

/-- Lower-right block `I + (Δt)^2 κ ∇· (1/ρ ∇)` of the first-order acoustic propagator
(`eq:appFirstOrder3`). -/
theorem toBlocks₂₂_acousticFirstOrderStepMatrix (dt : R) (invRho : ι_v → R) (kappa : ι_p → R)
    (grad : Matrix ι_v ι_p R) (div : Matrix ι_p ι_v R) :
    (acousticFirstOrderStepMatrix dt invRho kappa grad div).toBlocks₂₂ =
      1 + (dt ^ 2) • (Matrix.diagonal kappa * div * (Matrix.diagonal invRho * grad)) := by
  rw [acousticFirstOrderStepMatrix_def, toBlocks₂₂_firstOrderStepMatrix,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, acousticPressOp_mul_acousticVelOp]

/-- `k`-step superstepping equivalence for the staggered acoustic wave system (`eq:appFirstOrder2`–
`eq:appFirstOrder4`). -/
theorem acousticFirstOrderStepMatrix_pow_mulVec_eq {dt : R} {invRho : ι_v → R} {kappa : ι_p → R}
    {grad : Matrix ι_v ι_p R} {div : Matrix ι_p ι_v R} {v : ℕ → ι_v → R} {p : ℕ → ι_p → R}
    (htraj : IsSymplecticEulerTraj
      (dt • acousticVelOp invRho grad) (dt • acousticPressOp kappa div) v p) (n k : ℕ) :
    (acousticFirstOrderStepMatrix dt invRho kappa grad div ^ k) *ᵥ Sum.elim (v n) (p n) =
      Sum.elim (v (n + k)) (p (n + k)) := by
  rw [acousticFirstOrderStepMatrix_def]; exact firstOrderStepMatrix_pow_mulVec_eq_of_traj htraj n k

/-- Eliminating particle velocity `v` from the first-order staggered acoustic system yields the
three-level second-order acoustic wave recurrence
`p_{n+2} = (2 • 1 + (Δt)^2 • diag(κ) * div * (diag(1/ρ) * grad)) *ᵥ p_{n+1} - p_n`
(`eq:appSecondOrder1`–`eq:appSecondOrder2`). -/
theorem acousticPress_isSecondOrderWaveTraj {dt : R} {invRho : ι_v → R} {kappa : ι_p → R}
    {grad : Matrix ι_v ι_p R} {div : Matrix ι_p ι_v R} {v : ℕ → ι_v → R} {p : ℕ → ι_p → R}
    (htraj : IsSymplecticEulerTraj
      (dt • acousticVelOp invRho grad) (dt • acousticPressOp kappa div) v p) :
    IsSecondOrderWaveTraj (2 • (1 : Matrix ι_p ι_p R) +
      (dt ^ 2) • (Matrix.diagonal kappa * div * (Matrix.diagonal invRho * grad))) p := by
  have h2 := isSecondOrderWaveTraj_snd_of_symplecticEuler htraj
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, acousticPressOp_mul_acousticVelOp] at h2

/-- Second-order companion superstep propagation for acoustic pressure (`eq:appSecondOrder4`–
`eq:appSecondOrder5`). -/
theorem acousticSecondOrder_pow_mulVec_eq {dt : R} {invRho : ι_v → R} {kappa : ι_p → R}
    {grad : Matrix ι_v ι_p R} {div : Matrix ι_p ι_v R} {v : ℕ → ι_v → R} {p : ℕ → ι_p → R}
    (htraj : IsSymplecticEulerTraj
      (dt • acousticVelOp invRho grad) (dt • acousticPressOp kappa div) v p) (n k : ℕ) :
    let G := 2 • (1 : Matrix ι_p ι_p R) +
      (dt ^ 2) • (Matrix.diagonal kappa * div * (Matrix.diagonal invRho * grad))
    (secondOrderStepMatrix G ^ k) *ᵥ Sum.elim (p n) (p (n + 1)) =
      Sum.elim (p (n + k)) (p (n + k + 1)) :=
  secondOrderStepMatrix_pow_mulVec_eq_of_traj (acousticPress_isSecondOrderWaveTraj htraj) n k

end AcousticTheory

section AcousticConcrete

/-- On a 1D staggered grid with `div = Matrix.diffBidiagMatrix m` and
`grad = -(Matrix.diffBidiagMatrix m)ᵀ`, `-(B * A)` equals the variable-coefficient diffusion
operator `diag(κ) * (R_m * diag(1/ρ) * R_mᵀ)`. -/
theorem neg_acousticPressOp_mul_acousticVelOp_diffBidiag (m : ℕ)
    (invRho : Fin (m + 1) → ℝ) (kappa : Fin m → ℝ) :
    -(acousticPressOp kappa (Matrix.diffBidiagMatrix m) *
        acousticVelOp invRho (-(Matrix.diffBidiagMatrix m)ᵀ)) =
      Matrix.diagonal kappa *
        (Matrix.diffBidiagMatrix m * Matrix.diagonal invRho * (Matrix.diffBidiagMatrix m)ᵀ) := by
  rw [acousticPressOp_mul_acousticVelOp, Matrix.mul_neg, Matrix.mul_neg, neg_neg]
  simp only [Matrix.mul_assoc]

/-- For positive bulk modulus `κ i > 0` and positive `invRho j > 0`, the 1D staggered acoustic
second-order companion propagator preserves the weighted symplectic form
`weightedSymplecticJ (Matrix.diagonal (fun i ↦ (κ i)⁻¹))` (`eq:fun19`). -/
theorem acoustic1D_secondOrder_weightedSymplectic (m : ℕ) (dt : ℝ)
    {invRho : Fin (m + 1) → ℝ} {kappa : Fin m → ℝ} (hkappa : ∀ i, kappa i ≠ 0) (k : ℕ) :
    let L := Matrix.diagonal kappa *
      (Matrix.diffBidiagMatrix m * Matrix.diagonal invRho * (Matrix.diffBidiagMatrix m)ᵀ)
    let G := 2 • (1 : Matrix (Fin m) (Fin m) ℝ) - (dt ^ 2) • L
    let W := Matrix.diagonal (fun i ↦ (kappa i)⁻¹)
    (secondOrderStepMatrix G ^ k)ᵀ * weightedSymplecticJ W * (secondOrderStepMatrix G ^ k) =
      weightedSymplecticJ W := by
  intro L G W; apply secondOrderStepMatrix_pow_weightedSymplectic
  have hWL : W * L =
      Matrix.diffBidiagMatrix m * Matrix.diagonal invRho * (Matrix.diffBidiagMatrix m)ᵀ := by
    dsimp [W, L]; rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun i ↦ (kappa i)⁻¹ * kappa i) = 1 := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, inv_mul_cancel₀ (hkappa i)]
    rw [h1, Matrix.one_mul]
  have hsym : (W * L)ᵀ = W * L :=
    hWL ▸ (Matrix.isSymm_diffBidiag_mul_diagonal_mul_transpose m invRho).eq
  have hWsym : Wᵀ = W := Matrix.diagonal_transpose _
  have hWG : W * G = 2 • W - (dt ^ 2) • (W * L) := by
    dsimp [G]; rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
  calc W * G = 2 • W - (dt ^ 2) • (W * L) := hWG
    _ = 2 • Wᵀ - (dt ^ 2) • (W * L)ᵀ := by rw [hWsym, hsym]
    _ = (W * G)ᵀ := by rw [hWG, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul]
    _ = Gᵀ * W := by rw [Matrix.transpose_mul, hWsym]

/-- On a 2D rectangular grid `Fin m₁ × Fin m₂` with uniform parameters `invRho₀, kappa₀` and
`grad = 1`, `div = -NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂`, `-(B * A)` equals
`(kappa₀ * invRho₀) • dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂`. -/
theorem neg_acousticPressOp_mul_acousticVelOp_dirichlet2D (m₁ m₂ : ℕ) (h₁ h₂ invRho₀ kappa₀ : ℝ) :
    -(acousticPressOp (fun _ : Fin m₁ × Fin m₂ ↦ kappa₀)
          (-NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂) *
        acousticVelOp (fun _ : Fin m₁ × Fin m₂ ↦ invRho₀) 1) =
      (kappa₀ * invRho₀) • NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ := by
  rw [acousticPressOp_mul_acousticVelOp, ← Matrix.smul_one_eq_diagonal,
    ← Matrix.smul_one_eq_diagonal]; simp [smul_smul, mul_comm]

/-- On a 1D periodic grid `ZMod N` with uniform `invRho₀, kappa₀`,
`grad = Matrix.periodicDiffMatrix N`, and `div = -(Matrix.periodicDiffMatrix N)ᵀ`, `-(B * A)`
equals `(kappa₀ * invRho₀) • Matrix.periodicLaplacian N`. -/
theorem neg_acousticPressOp_mul_acousticVelOp_periodic (N : ℕ) [NeZero N] (invRho₀ kappa₀ : ℝ) :
    -(acousticPressOp (fun _ : ZMod N ↦ kappa₀) (-(Matrix.periodicDiffMatrix N)ᵀ) *
        acousticVelOp (fun _ : ZMod N ↦ invRho₀) (Matrix.periodicDiffMatrix N)) =
      (kappa₀ * invRho₀) • Matrix.periodicLaplacian N := by
  rw [acousticPressOp_mul_acousticVelOp, Matrix.periodicLaplacian_def]; ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.neg_apply,
    Matrix.transpose_apply]
  have hterm : ∀ x : ZMod N,
      kappa₀ * -Matrix.periodicDiffMatrix N x i * (invRho₀ * Matrix.periodicDiffMatrix N x j) =
        -(kappa₀ * invRho₀ * (Matrix.periodicDiffMatrix N x i * Matrix.periodicDiffMatrix N x j)) :=
    fun x ↦ by ring
  simp_rw [hterm, Finset.sum_neg_distrib, neg_neg, ← Finset.mul_sum]

end AcousticConcrete

/-! ### 2. Appendix C: 9×9 First-Order Elastic Voigt System -/

section ElasticVoigt

variable {Ω R : Type*}

/-- Divergence differential operator `∇_{3×6}` in Voigt notation (`eq:appFirstOrderElastic2`). -/
def voigtDivBlock [Zero R] (Dx Dy Dz : Matrix Ω Ω R) :
    Matrix (Fin 3 × Ω) (Fin 6 × Ω) R :=
  Matrix.of fun p q ↦
    match p.1, q.1 with
    | 0, 0 => Dx p.2 q.2 | 0, 4 => Dz p.2 q.2 | 0, 5 => Dy p.2 q.2
    | 1, 1 => Dy p.2 q.2 | 1, 3 => Dz p.2 q.2 | 1, 5 => Dx p.2 q.2
    | 2, 2 => Dz p.2 q.2 | 2, 3 => Dy p.2 q.2 | 2, 4 => Dx p.2 q.2
    | _, _ => 0

/-- Definitional expansion of `voigtDivBlock`. -/
theorem voigtDivBlock_def [Zero R] (Dx Dy Dz : Matrix Ω Ω R) :
    voigtDivBlock Dx Dy Dz = Matrix.of fun p q ↦
      match p.1, q.1 with
      | 0, 0 => Dx p.2 q.2 | 0, 4 => Dz p.2 q.2 | 0, 5 => Dy p.2 q.2
      | 1, 1 => Dy p.2 q.2 | 1, 3 => Dz p.2 q.2 | 1, 5 => Dx p.2 q.2
      | 2, 2 => Dz p.2 q.2 | 2, 3 => Dy p.2 q.2 | 2, 4 => Dx p.2 q.2
      | _, _ => 0 := by rfl

/-- Entrywise evaluation of `voigtDivBlock`. -/
@[simp] theorem voigtDivBlock_apply [Zero R] (Dx Dy Dz : Matrix Ω Ω R)
    (a : Fin 3) (i : Ω) (b : Fin 6) (j : Ω) :
    voigtDivBlock Dx Dy Dz (a, i) (b, j) = match a, b with
      | 0, 0 => Dx i j | 0, 4 => Dz i j | 0, 5 => Dy i j
      | 1, 1 => Dy i j | 1, 3 => Dz i j | 1, 5 => Dx i j
      | 2, 2 => Dz i j | 2, 3 => Dy i j | 2, 4 => Dx i j | _, _ => 0 := by rfl

/-- Symmetric gradient / strain differential operator `∇_{6×3}` in Voigt notation
(`eq:appFirstOrderElastic2`). -/
def voigtStrainBlock [Zero R] (Dx Dy Dz : Matrix Ω Ω R) : Matrix (Fin 6 × Ω) (Fin 3 × Ω) R :=
  Matrix.of fun p q ↦ match p.1, q.1 with
    | 0, 0 => Dx p.2 q.2 | 1, 1 => Dy p.2 q.2 | 2, 2 => Dz p.2 q.2
    | 3, 1 => Dz p.2 q.2 | 3, 2 => Dy p.2 q.2 | 4, 0 => Dz p.2 q.2
    | 4, 2 => Dx p.2 q.2 | 5, 0 => Dy p.2 q.2 | 5, 1 => Dx p.2 q.2 | _, _ => 0

/-- Definitional expansion of `voigtStrainBlock`. -/
theorem voigtStrainBlock_def [Zero R] (Dx Dy Dz : Matrix Ω Ω R) :
    voigtStrainBlock Dx Dy Dz = Matrix.of fun p q ↦ match p.1, q.1 with
      | 0, 0 => Dx p.2 q.2 | 1, 1 => Dy p.2 q.2 | 2, 2 => Dz p.2 q.2
      | 3, 1 => Dz p.2 q.2 | 3, 2 => Dy p.2 q.2 | 4, 0 => Dz p.2 q.2
      | 4, 2 => Dx p.2 q.2 | 5, 0 => Dy p.2 q.2 | 5, 1 => Dx p.2 q.2 | _, _ => 0 := by rfl

/-- Entrywise evaluation of `voigtStrainBlock`. -/
@[simp] theorem voigtStrainBlock_apply [Zero R] (Dx Dy Dz : Matrix Ω Ω R)
    (b : Fin 6) (i : Ω) (a : Fin 3) (j : Ω) :
    voigtStrainBlock Dx Dy Dz (b, i) (a, j) = match b, a with
      | 0, 0 => Dx i j | 1, 1 => Dy i j | 2, 2 => Dz i j
      | 3, 1 => Dz i j | 3, 2 => Dy i j | 4, 0 => Dz i j
      | 4, 2 => Dx i j | 5, 0 => Dy i j | 5, 1 => Dx i j | _, _ => 0 := by rfl

/-- Exact transpose duality between `∇_{6×3}` and `∇_{3×6}` (`eq:appFirstOrderElastic2`). -/
theorem voigtStrainBlock_eq_transpose_voigtDivBlock [Zero R] (Dx Dy Dz : Matrix Ω Ω R) :
    voigtStrainBlock Dx Dy Dz = (voigtDivBlock Dxᵀ Dyᵀ Dzᵀ)ᵀ := by
  ext ⟨b, i⟩ ⟨a, j⟩; fin_cases b <;> fin_cases a <;> simp

/-- Skew-adjointness `∇_{6×3} = -(∇_{3×6})ᵀ` whenever `∂_x, ∂_y, ∂_z` are skew-adjoint. -/
theorem voigtStrainBlock_eq_neg_transpose [AddGroup R] {Dx Dy Dz : Matrix Ω Ω R}
    (hDx : Dxᵀ = -Dx) (hDy : Dyᵀ = -Dy) (hDz : Dzᵀ = -Dz) :
    voigtStrainBlock Dx Dy Dz = -(voigtDivBlock Dx Dy Dz)ᵀ := by
  have h1 := voigtStrainBlock_eq_transpose_voigtDivBlock Dx Dy Dz
  rw [hDx, hDy, hDz] at h1; rw [h1]; ext ⟨b, i⟩ ⟨a, j⟩; fin_cases b <;> fin_cases a <;> simp

/-- Pointwise `6 × 6` block-diagonal Voigt stiffness operator `C` on `Fin 6 × Ω`. -/
def voigtStiffnessBlock [DecidableEq Ω] [Zero R]
    (C : Ω → Matrix (Fin 6) (Fin 6) R) : Matrix (Fin 6 × Ω) (Fin 6 × Ω) R :=
  Matrix.of fun p q ↦ if p.2 = q.2 then C p.2 p.1 q.1 else 0

/-- Definitional expansion of `voigtStiffnessBlock`. -/
theorem voigtStiffnessBlock_def [DecidableEq Ω] [Zero R] (C : Ω → Matrix (Fin 6) (Fin 6) R) :
    voigtStiffnessBlock C = Matrix.of fun p q ↦ if p.2 = q.2 then C p.2 p.1 q.1 else 0 := by rfl

/-- Entrywise evaluation of `voigtStiffnessBlock`. -/
@[simp] theorem voigtStiffnessBlock_apply [DecidableEq Ω] [Zero R]
    (C : Ω → Matrix (Fin 6) (Fin 6) R) (b : Fin 6) (i : Ω) (c : Fin 6) (j : Ω) :
    voigtStiffnessBlock C (b, i) (c, j) = if i = j then C i b c else 0 := by rfl

/-- Elastic particle-velocity operator `(1/ρ) ∇_{3×6}` (`eq:appFirstOrderElastic1`). -/
def elasticVelOp [Fintype Ω] [DecidableEq Ω] [CommRing R]
    (invRho : Ω → R) (Dx Dy Dz : Matrix Ω Ω R) : Matrix (Fin 3 × Ω) (Fin 6 × Ω) R :=
  Matrix.diagonal (fun p : Fin 3 × Ω ↦ invRho p.2) * voigtDivBlock Dx Dy Dz

/-- Definitional expansion of `elasticVelOp`. -/
theorem elasticVelOp_def [Fintype Ω] [DecidableEq Ω] [CommRing R]
    (invRho : Ω → R) (Dx Dy Dz : Matrix Ω Ω R) :
    elasticVelOp invRho Dx Dy Dz =
      Matrix.diagonal (fun p : Fin 3 × Ω ↦ invRho p.2) * voigtDivBlock Dx Dy Dz := by rfl

/-- Elastic stress-rate operator `C ∇_{6×3}` (`eq:appFirstOrderElastic1`). -/
def elasticStressOp [Fintype Ω] [DecidableEq Ω] [CommRing R]
    (C : Ω → Matrix (Fin 6) (Fin 6) R) (Dx Dy Dz : Matrix Ω Ω R) :
    Matrix (Fin 6 × Ω) (Fin 3 × Ω) R :=
  voigtStiffnessBlock C * voigtStrainBlock Dx Dy Dz

/-- Definitional expansion of `elasticStressOp`. -/
theorem elasticStressOp_def [Fintype Ω] [DecidableEq Ω] [CommRing R]
    (C : Ω → Matrix (Fin 6) (Fin 6) R) (Dx Dy Dz : Matrix Ω Ω R) :
    elasticStressOp C Dx Dy Dz = voigtStiffnessBlock C * voigtStrainBlock Dx Dy Dz := by rfl

/-- First-order `9 × 9` Voigt elastic generator `[[0, (1/ρ) ∇_{3×6}], [C ∇_{6×3}, 0]]`
(`eq:appFirstOrderElastic1`). -/
def elasticFirstOrderGenerator [Fintype Ω] [DecidableEq Ω] [CommRing R]
    (invRho : Ω → R) (C : Ω → Matrix (Fin 6) (Fin 6) R) (Dx Dy Dz : Matrix Ω Ω R) :
    Matrix ((Fin 3 × Ω) ⊕ (Fin 6 × Ω)) ((Fin 3 × Ω) ⊕ (Fin 6 × Ω)) R :=
  firstOrderGenerator (elasticVelOp invRho Dx Dy Dz) (elasticStressOp C Dx Dy Dz)

/-- Definitional expansion of `elasticFirstOrderGenerator`. -/
theorem elasticFirstOrderGenerator_def [Fintype Ω] [DecidableEq Ω] [CommRing R]
    (invRho : Ω → R) (C : Ω → Matrix (Fin 6) (Fin 6) R) (Dx Dy Dz : Matrix Ω Ω R) :
    elasticFirstOrderGenerator invRho C Dx Dy Dz =
      firstOrderGenerator (elasticVelOp invRho Dx Dy Dz) (elasticStressOp C Dx Dy Dz) := by rfl

/-- Single-step first-order elastic Voigt superstep matrix (`eq:appFirstOrderElastic3`). -/
def elasticFirstOrderStepMatrix [Fintype Ω] [DecidableEq Ω] [CommRing R]
    (dt : R) (invRho : Ω → R) (C : Ω → Matrix (Fin 6) (Fin 6) R) (Dx Dy Dz : Matrix Ω Ω R) :
    Matrix ((Fin 3 × Ω) ⊕ (Fin 6 × Ω)) ((Fin 3 × Ω) ⊕ (Fin 6 × Ω)) R :=
  firstOrderStepMatrix (dt • elasticVelOp invRho Dx Dy Dz) (dt • elasticStressOp C Dx Dy Dz)

/-- Definitional expansion of `elasticFirstOrderStepMatrix`. -/
theorem elasticFirstOrderStepMatrix_def [Fintype Ω] [DecidableEq Ω] [CommRing R]
    (dt : R) (invRho : Ω → R) (C : Ω → Matrix (Fin 6) (Fin 6) R) (Dx Dy Dz : Matrix Ω Ω R) :
    elasticFirstOrderStepMatrix dt invRho C Dx Dy Dz = firstOrderStepMatrix
      (dt • elasticVelOp invRho Dx Dy Dz) (dt • elasticStressOp C Dx Dy Dz) := by rfl

/-- Lower-right block `I + (Δt)^2 C ∇_{6×3} (1/ρ ∇_{3×6})` of the elastic propagator
(`eq:appFirstOrderElastic3`). -/
theorem toBlocks₂₂_elasticFirstOrderStepMatrix [Fintype Ω] [DecidableEq Ω] [CommRing R]
    (dt : R) (invRho : Ω → R) (C : Ω → Matrix (Fin 6) (Fin 6) R) (Dx Dy Dz : Matrix Ω Ω R) :
    (elasticFirstOrderStepMatrix dt invRho C Dx Dy Dz).toBlocks₂₂ =
      1 + (dt ^ 2) • (elasticStressOp C Dx Dy Dz * elasticVelOp invRho Dx Dy Dz) := by
  rw [elasticFirstOrderStepMatrix_def, toBlocks₂₂_firstOrderStepMatrix,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]

/-- `k`-step superstepping equivalence for the `9 × 9` Voigt elastic wave system
(`eq:appFirstOrderElastic3`–`eq:appFirstOrderElastic4`). -/
theorem elasticFirstOrderStepMatrix_pow_mulVec_eq [Fintype Ω] [DecidableEq Ω] [CommRing R]
    {dt : R} {invRho : Ω → R} {C : Ω → Matrix (Fin 6) (Fin 6) R} {Dx Dy Dz : Matrix Ω Ω R}
    {v : ℕ → Fin 3 × Ω → R} {sigma : ℕ → Fin 6 × Ω → R}
    (htraj : IsSymplecticEulerTraj
      (dt • elasticVelOp invRho Dx Dy Dz) (dt • elasticStressOp C Dx Dy Dz) v sigma) (n k : ℕ) :
    (elasticFirstOrderStepMatrix dt invRho C Dx Dy Dz ^ k) *ᵥ Sum.elim (v n) (sigma n) =
      Sum.elim (v (n + k)) (sigma (n + k)) := by
  rw [elasticFirstOrderStepMatrix_def]; exact firstOrderStepMatrix_pow_mulVec_eq_of_traj htraj n k

/-- Skew-symmetry of the elastic energy-weighted generator `E * H` whenever `∂_x, ∂_y, ∂_z` are
skew-adjoint, `invRho i ≠ 0`, and `S_C i` is the pointwise compliance inverse of `C i`. -/
theorem skewSymm_elasticEnergy_mul_generator [Fintype Ω] [DecidableEq Ω] [Field R]
    {invRho : Ω → R} (hRho : ∀ i, invRho i ≠ 0)
    {C S_C : Ω → Matrix (Fin 6) (Fin 6) R} (hSC : ∀ i, S_C i * C i = 1)
    {Dx Dy Dz : Matrix Ω Ω R} (hDx : Dxᵀ = -Dx) (hDy : Dyᵀ = -Dy) (hDz : Dzᵀ = -Dz) :
    let E : Matrix ((Fin 3 × Ω) ⊕ (Fin 6 × Ω)) ((Fin 3 × Ω) ⊕ (Fin 6 × Ω)) R :=
      Matrix.fromBlocks (Matrix.diagonal (fun p : Fin 3 × Ω ↦ (invRho p.2)⁻¹)) 0 0
        (voigtStiffnessBlock S_C)
    (E * elasticFirstOrderGenerator invRho C Dx Dy Dz)ᵀ =
      -(E * elasticFirstOrderGenerator invRho C Dx Dy Dz) := by
  intro E
  have hMv : Matrix.diagonal (fun p : Fin 3 × Ω ↦ (invRho p.2)⁻¹) *
      elasticVelOp invRho Dx Dy Dz = voigtDivBlock Dx Dy Dz := by
    rw [elasticVelOp_def, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun p : Fin 3 × Ω ↦ (invRho p.2)⁻¹ * invRho p.2) = 1 := by
      ext p q; simp [Matrix.diagonal_apply, Matrix.one_apply, inv_mul_cancel₀ (hRho p.2)]
    rw [h1, Matrix.one_mul]
  have hMs : voigtStiffnessBlock S_C * elasticStressOp C Dx Dy Dz =
      voigtStrainBlock Dx Dy Dz := by
    rw [elasticStressOp_def, ← Matrix.mul_assoc]
    have h1 : voigtStiffnessBlock S_C * voigtStiffnessBlock C = 1 := by
      ext ⟨b, i⟩ ⟨c, j⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [voigtStiffnessBlock_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases hij : i = j
      · subst hij
        have hsum : (∑ x : Fin 6, ∑ y : Ω,
            (if i = y then S_C i b x else 0) * (if y = i then C y x c else 0)) =
            ∑ x : Fin 6, S_C i b x * C i x c := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hsum, ← Matrix.mul_apply, hSC i, Matrix.one_apply]; simp
      · have hsum : (∑ x : Fin 6, ∑ y : Ω,
            (if i = y then S_C i b x else 0) * (if y = j then C y x c else 0)) = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hiy : i = y
          · subst hiy; simp [hij]
          · simp [hiy]
        rw [hsum]; simp [hij]
    rw [h1, Matrix.one_mul]
  rw [elasticFirstOrderGenerator_def, firstOrderGenerator_def]; dsimp [E]
  rw [Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, hMv, hMs,
    voigtStrainBlock_eq_neg_transpose hDx hDy hDz]
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]; simp

end ElasticVoigt

/-! ### 3. Appendix D: 5×5 First-Order VTI Acoustic System -/

section VTI5

variable {Ω : Type*}

/-- Velocity operator `A` (`3 × 2` blocks) of the `5 × 5` first-order VTI acoustic wave system
(`eq:appFirstOrderVTI2`). -/
noncomputable def vtiVelOp (rho delta eta : Ω → ℝ) (Dx Dy Dz : Matrix Ω Ω ℝ) :
    Matrix (Fin 3 × Ω) (Fin 2 × Ω) ℝ :=
  Matrix.of fun p q ↦ match p.1, q.1 with
    | 0, 0 => (1 / rho p.2) * Dx p.2 q.2 | 1, 0 => (1 / rho p.2) * Dy p.2 q.2
    | 2, 0 => Dz p.2 q.2 / (rho p.2 * (1 + 2 * eta p.2) * Real.sqrt (1 + 2 * delta p.2))
    | 2, 1 => (Real.sqrt (2 * eta p.2) * Dz p.2 q.2) /
        (rho p.2 * (1 + 2 * eta p.2) * Real.sqrt (1 + 2 * delta p.2)) | _, _ => 0

/-- Definitional expansion of `vtiVelOp`. -/
theorem vtiVelOp_def (rho delta eta : Ω → ℝ) (Dx Dy Dz : Matrix Ω Ω ℝ) :
    vtiVelOp rho delta eta Dx Dy Dz = Matrix.of fun p q ↦ match p.1, q.1 with
      | 0, 0 => (1 / rho p.2) * Dx p.2 q.2 | 1, 0 => (1 / rho p.2) * Dy p.2 q.2
      | 2, 0 => Dz p.2 q.2 / (rho p.2 * (1 + 2 * eta p.2) * Real.sqrt (1 + 2 * delta p.2))
      | 2, 1 => (Real.sqrt (2 * eta p.2) * Dz p.2 q.2) /
          (rho p.2 * (1 + 2 * eta p.2) * Real.sqrt (1 + 2 * delta p.2)) | _, _ => 0 := by rfl

/-- Entrywise evaluation of `vtiVelOp`. -/
@[simp] theorem vtiVelOp_apply (rho delta eta : Ω → ℝ) (Dx Dy Dz : Matrix Ω Ω ℝ)
    (a : Fin 3) (i : Ω) (b : Fin 2) (j : Ω) :
    vtiVelOp rho delta eta Dx Dy Dz (a, i) (b, j) = match a, b with
      | 0, 0 => (1 / rho i) * Dx i j | 1, 0 => (1 / rho i) * Dy i j
      | 2, 0 => Dz i j / (rho i * (1 + 2 * eta i) * Real.sqrt (1 + 2 * delta i))
      | 2, 1 => (Real.sqrt (2 * eta i) * Dz i j) /
          (rho i * (1 + 2 * eta i) * Real.sqrt (1 + 2 * delta i)) | _, _ => 0 := by rfl

/-- Stress-rate operator `B` (`2 × 3` blocks) of the `5 × 5` first-order VTI acoustic wave system
(`eq:appFirstOrderVTI2`). -/
noncomputable def vtiStressOp (rho vPz eps delta eta : Ω → ℝ) (Dx Dy Dz : Matrix Ω Ω ℝ) :
    Matrix (Fin 2 × Ω) (Fin 3 × Ω) ℝ :=
  Matrix.of fun p q ↦ match p.1, q.1 with
    | 0, 0 => rho p.2 * vPz p.2 ^ 2 * (1 + 2 * eps p.2) * Dx p.2 q.2
    | 0, 1 => rho p.2 * vPz p.2 ^ 2 * (1 + 2 * eps p.2) * Dy p.2 q.2
    | 0, 2 => rho p.2 * vPz p.2 ^ 2 * Real.sqrt (1 + 2 * delta p.2) * Dz p.2 q.2
    | 1, 2 => rho p.2 * vPz p.2 ^ 2 * Real.sqrt (2 * eta p.2) *
        Real.sqrt (1 + 2 * delta p.2) * Dz p.2 q.2 | _, _ => 0

/-- Definitional expansion of `vtiStressOp`. -/
theorem vtiStressOp_def (rho vPz eps delta eta : Ω → ℝ) (Dx Dy Dz : Matrix Ω Ω ℝ) :
    vtiStressOp rho vPz eps delta eta Dx Dy Dz = Matrix.of fun p q ↦ match p.1, q.1 with
      | 0, 0 => rho p.2 * vPz p.2 ^ 2 * (1 + 2 * eps p.2) * Dx p.2 q.2
      | 0, 1 => rho p.2 * vPz p.2 ^ 2 * (1 + 2 * eps p.2) * Dy p.2 q.2
      | 0, 2 => rho p.2 * vPz p.2 ^ 2 * Real.sqrt (1 + 2 * delta p.2) * Dz p.2 q.2
      | 1, 2 => rho p.2 * vPz p.2 ^ 2 * Real.sqrt (2 * eta p.2) *
          Real.sqrt (1 + 2 * delta p.2) * Dz p.2 q.2 | _, _ => 0 := by rfl

/-- Entrywise evaluation of `vtiStressOp`. -/
@[simp] theorem vtiStressOp_apply (rho vPz eps delta eta : Ω → ℝ) (Dx Dy Dz : Matrix Ω Ω ℝ)
    (b : Fin 2) (i : Ω) (a : Fin 3) (j : Ω) :
    vtiStressOp rho vPz eps delta eta Dx Dy Dz (b, i) (a, j) = match b, a with
      | 0, 0 => rho i * vPz i ^ 2 * (1 + 2 * eps i) * Dx i j
      | 0, 1 => rho i * vPz i ^ 2 * (1 + 2 * eps i) * Dy i j
      | 0, 2 => rho i * vPz i ^ 2 * Real.sqrt (1 + 2 * delta i) * Dz i j
      | 1, 2 => rho i * vPz i ^ 2 * Real.sqrt (2 * eta i) *
          Real.sqrt (1 + 2 * delta i) * Dz i j | _, _ => 0 := by rfl

/-- First-order `5 × 5` VTI acoustic generator `[[0, A], [B, 0]]` (`eq:appFirstOrderVTI1`). -/
noncomputable def vtiFirstOrderGenerator (rho vPz eps delta eta : Ω → ℝ)
    (Dx Dy Dz : Matrix Ω Ω ℝ) :
    Matrix ((Fin 3 × Ω) ⊕ (Fin 2 × Ω)) ((Fin 3 × Ω) ⊕ (Fin 2 × Ω)) ℝ :=
  firstOrderGenerator (vtiVelOp rho delta eta Dx Dy Dz) (vtiStressOp rho vPz eps delta eta Dx Dy Dz)

/-- Definitional expansion of `vtiFirstOrderGenerator`. -/
theorem vtiFirstOrderGenerator_def (rho vPz eps delta eta : Ω → ℝ) (Dx Dy Dz : Matrix Ω Ω ℝ) :
    vtiFirstOrderGenerator rho vPz eps delta eta Dx Dy Dz =
      firstOrderGenerator
        (vtiVelOp rho delta eta Dx Dy Dz) (vtiStressOp rho vPz eps delta eta Dx Dy Dz) := by rfl

/-- Single-step `5 × 5` VTI acoustic superstep matrix (`eq:appFirstOrderVTI4`). -/
noncomputable def vtiFirstOrderStepMatrix [Fintype Ω] [DecidableEq Ω] (dt : ℝ)
    (rho vPz eps delta eta : Ω → ℝ) (Dx Dy Dz : Matrix Ω Ω ℝ) :
    Matrix ((Fin 3 × Ω) ⊕ (Fin 2 × Ω)) ((Fin 3 × Ω) ⊕ (Fin 2 × Ω)) ℝ :=
  firstOrderStepMatrix
    (dt • vtiVelOp rho delta eta Dx Dy Dz) (dt • vtiStressOp rho vPz eps delta eta Dx Dy Dz)

/-- Definitional expansion of `vtiFirstOrderStepMatrix`. -/
theorem vtiFirstOrderStepMatrix_def [Fintype Ω] [DecidableEq Ω] (dt : ℝ)
    (rho vPz eps delta eta : Ω → ℝ) (Dx Dy Dz : Matrix Ω Ω ℝ) :
    vtiFirstOrderStepMatrix dt rho vPz eps delta eta Dx Dy Dz = firstOrderStepMatrix
      (dt • vtiVelOp rho delta eta Dx Dy Dz)
      (dt • vtiStressOp rho vPz eps delta eta Dx Dy Dz) := by rfl

/-- `k`-step superstepping equivalence for the `5 × 5` VTI acoustic system
(`eq:appFirstOrderVTI3`–`eq:appFirstOrderVTI5`). -/
theorem vtiFirstOrderStepMatrix_pow_mulVec_eq [Fintype Ω] [DecidableEq Ω]
    {dt : ℝ} {rho vPz eps delta eta : Ω → ℝ} {Dx Dy Dz : Matrix Ω Ω ℝ}
    {v : ℕ → Fin 3 × Ω → ℝ} {sigma : ℕ → Fin 2 × Ω → ℝ}
    (htraj : IsSymplecticEulerTraj
      (dt • vtiVelOp rho delta eta Dx Dy Dz)
      (dt • vtiStressOp rho vPz eps delta eta Dx Dy Dz) v sigma) (n k : ℕ) :
    (vtiFirstOrderStepMatrix dt rho vPz eps delta eta Dx Dy Dz ^ k) *ᵥ Sum.elim (v n) (sigma n) =
      Sum.elim (v (n + k)) (sigma (n + k)) := by
  rw [vtiFirstOrderStepMatrix_def]; exact firstOrderStepMatrix_pow_mulVec_eq_of_traj htraj n k

/-- The rank-1 `2 × 2` vertical stress coupling matrix `[[1, √(2η)], [√(2η), 2η]]` arising in
`B * A` for the `5 × 5` VTI acoustic system. -/
noncomputable def vtiVerticalCouplingMatrix (η₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | 0, 0 => 1 | 0, 1 => Real.sqrt (2 * η₀) | 1, 0 => Real.sqrt (2 * η₀) | 1, 1 => 2 * η₀

/-- Definitional expansion of `vtiVerticalCouplingMatrix`. -/
theorem vtiVerticalCouplingMatrix_def (η₀ : ℝ) :
    vtiVerticalCouplingMatrix η₀ = Matrix.of fun a b ↦ match a, b with
      | 0, 0 => 1 | 0, 1 => Real.sqrt (2 * η₀)
      | 1, 0 => Real.sqrt (2 * η₀) | 1, 1 => 2 * η₀ := by rfl

/-- Entrywise evaluation of `vtiVerticalCouplingMatrix`. -/
@[simp] theorem vtiVerticalCouplingMatrix_apply (η₀ : ℝ) (a b : Fin 2) :
    vtiVerticalCouplingMatrix η₀ a b = match a, b with
      | 0, 0 => 1 | 0, 1 => Real.sqrt (2 * η₀)
      | 1, 0 => Real.sqrt (2 * η₀) | 1, 1 => 2 * η₀ := by rfl

/-- The vertical `2 × 2` VTI coupling matrix is singular (`det = 0`) whenever `0 ≤ 2 * η₀`,
reflecting zero axial S-wave propagation in the pseudo-acoustic VTI approximation. -/
theorem det_vtiVerticalCouplingMatrix {η₀ : ℝ} (hη : 0 ≤ 2 * η₀) :
    (vtiVerticalCouplingMatrix η₀).det = 0 := by
  rw [Matrix.det_fin_two]; simp only [vtiVerticalCouplingMatrix_apply]
  nlinarith [Real.mul_self_sqrt hη]

/-- Algebraic factorization of `B * A` in a homogeneous VTI medium: `δ₀` cancels identically,
leaving horizontal operator `V_{Pz}^2 (1 + 2ε₀) (∂_x^2 + ∂_y^2)` on `σ_H` plus the rank-1
vertical operator `(V_{Pz}^2 / (1 + 2η₀)) * vtiVerticalCouplingMatrix η₀ ⊗ₖ ∂_z^2`. -/
theorem vtiStressOp_mul_vtiVelOp_const [Fintype Ω] [DecidableEq Ω]
    {ρ₀ vPz₀ ε₀ δ₀ η₀ : ℝ} (hρ : ρ₀ ≠ 0) (hδ : 0 < 1 + 2 * δ₀) (hη : 0 ≤ 2 * η₀)
    (Dx Dy Dz : Matrix Ω Ω ℝ) (b₁ b₂ : Fin 2) (i j : Ω) :
    (vtiStressOp (fun _ ↦ ρ₀) (fun _ ↦ vPz₀) (fun _ ↦ ε₀) (fun _ ↦ δ₀) (fun _ ↦ η₀) Dx Dy Dz *
      vtiVelOp (fun _ ↦ ρ₀) (fun _ ↦ δ₀) (fun _ ↦ η₀) Dx Dy Dz) (b₁, i) (b₂, j) =
      (if b₁ = 0 ∧ b₂ = 0 then vPz₀ ^ 2 * (1 + 2 * ε₀) * ((Dx ^ 2 + Dy ^ 2) i j) else 0) +
        (vPz₀ ^ 2 / (1 + 2 * η₀)) * vtiVerticalCouplingMatrix η₀ b₁ b₂ * ((Dz ^ 2) i j) := by
  have hsqrtδ : Real.sqrt (1 + 2 * δ₀) ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  have hsqrtη : Real.sqrt (2 * η₀) * Real.sqrt (2 * η₀) = 2 * η₀ := Real.mul_self_sqrt hη
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases b₁ <;> fin_cases b₂
  · simp only [Fin.zero_eta, vtiStressOp_apply, vtiVelOp_apply, vtiVerticalCouplingMatrix_apply,
      and_self, ↓reduceIte, sq, Matrix.add_apply, Matrix.mul_apply, mul_one]
    have hx : ∀ k : Ω, ρ₀ * (vPz₀ * vPz₀) * (1 + 2 * ε₀) * Dx i k * ((1 / ρ₀) * Dx k j) =
        vPz₀ * vPz₀ * (1 + 2 * ε₀) * (Dx i k * Dx k j) := fun k ↦ by field_simp
    have hy : ∀ k : Ω, ρ₀ * (vPz₀ * vPz₀) * (1 + 2 * ε₀) * Dy i k * ((1 / ρ₀) * Dy k j) =
        vPz₀ * vPz₀ * (1 + 2 * ε₀) * (Dy i k * Dy k j) := fun k ↦ by field_simp
    have hz : ∀ k : Ω, ρ₀ * (vPz₀ * vPz₀) * Real.sqrt (1 + 2 * δ₀) * Dz i k *
        (Dz k j / (ρ₀ * (1 + 2 * η₀) * Real.sqrt (1 + 2 * δ₀))) =
        (vPz₀ * vPz₀ / (1 + 2 * η₀)) * (Dz i k * Dz k j) := fun k ↦ by field_simp
    simp_rw [hx, hy, hz, ← Finset.mul_sum]; ring
  · simp only [Fin.zero_eta, Fin.mk_one, vtiStressOp_apply, vtiVelOp_apply,
      vtiVerticalCouplingMatrix_apply, one_ne_zero, and_false, ↓reduceIte, zero_add, mul_zero,
      Finset.sum_const_zero, sq, Matrix.mul_apply]
    have hz : ∀ k : Ω, ρ₀ * (vPz₀ * vPz₀) * Real.sqrt (1 + 2 * δ₀) * Dz i k *
        (Real.sqrt (2 * η₀) * Dz k j / (ρ₀ * (1 + 2 * η₀) * Real.sqrt (1 + 2 * δ₀))) =
        (vPz₀ * vPz₀ / (1 + 2 * η₀) * Real.sqrt (2 * η₀)) * (Dz i k * Dz k j) := fun k ↦ by
      field_simp
    simp_rw [hz, ← Finset.mul_sum]
  · simp only [Fin.zero_eta, Fin.mk_one, vtiStressOp_apply, vtiVelOp_apply,
      vtiVerticalCouplingMatrix_apply, one_ne_zero, false_and, ↓reduceIte, zero_add, zero_mul,
      Finset.sum_const_zero, sq, Matrix.mul_apply]
    have hz : ∀ k : Ω, ρ₀ * (vPz₀ * vPz₀) * Real.sqrt (2 * η₀) * Real.sqrt (1 + 2 * δ₀) * Dz i k *
        (Dz k j / (ρ₀ * (1 + 2 * η₀) * Real.sqrt (1 + 2 * δ₀))) =
        (vPz₀ * vPz₀ / (1 + 2 * η₀) * Real.sqrt (2 * η₀)) * (Dz i k * Dz k j) := fun k ↦ by
      field_simp
    simp_rw [hz, ← Finset.mul_sum]
  · simp only [Fin.mk_one, vtiStressOp_apply, vtiVelOp_apply, vtiVerticalCouplingMatrix_apply,
      one_ne_zero, and_self, ↓reduceIte, zero_add, zero_mul, Finset.sum_const_zero, sq,
      Matrix.mul_apply]
    have hz : ∀ k : Ω, ρ₀ * (vPz₀ * vPz₀) * Real.sqrt (2 * η₀) * Real.sqrt (1 + 2 * δ₀) * Dz i k *
        (Real.sqrt (2 * η₀) * Dz k j / (ρ₀ * (1 + 2 * η₀) * Real.sqrt (1 + 2 * δ₀))) =
        (vPz₀ * vPz₀ / (1 + 2 * η₀) * (Real.sqrt (2 * η₀) * Real.sqrt (2 * η₀))) *
          (Dz i k * Dz k j) := fun k ↦ by field_simp
    simp_rw [hz, hsqrtη, ← Finset.mul_sum]

end VTI5

/-! ### 4. Joint Non-Vacuity Witnesses on Concrete Finite-Difference Grids -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness on a 1D Dirichlet grid (`Fin 3`, `h = 1 / 2`, `dt = 1 / 4`):
simultaneously verifies `PosDef`, `IsSymm`, `mem_symplecticGroup`, 2-step trajectory equivalence,
Lie–Trotter error bound, `secondOrderStepMatrix_pow`, and `waveTriangleCoeff`. -/
theorem acoustic1D_joint_witness :
    let dt : ℝ := 1 / 4
    let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.dirichletLaplacian1D 3 (1 / 2)
    let A := acousticVelOp (fun _ : Fin 4 ↦ (4 : ℝ)) (-(Matrix.diffBidiagMatrix 3)ᵀ)
    let B := acousticPressOp (fun _ : Fin 3 ↦ (1 : ℝ)) (Matrix.diffBidiagMatrix 3)
    let G : Matrix (Fin 3) (Fin 3) ℝ := 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - (dt ^ 2) • L
    let w₀ : Fin 4 ⊕ Fin 3 → ℝ := Sum.elim 0 (fun _ : Fin 3 ↦ 1)
    let traj := symplecticEulerTraj (dt • A) (dt • B) 0 (fun _ : Fin 3 ↦ 1)
    L.PosDef ∧ L.IsSymm ∧ -(B * A) = L ∧
      secondOrderStepMatrix G ∈ Matrix.symplecticGroup (Fin 3) ℝ ∧
      (firstOrderStepMatrix (dt • A) (dt • B) ^ 2) *ᵥ w₀ = Sum.elim (traj 2).1 (traj 2).2 ∧
      ‖WithLp.toLp 2 ((firstOrderStepMatrix (dt • A) (dt • B) ^ 2) *ᵥ w₀) -
          WithLp.toLp 2 (firstOrderFlow A B w₀ ((2 : ℕ) * dt))‖ ≤
        (‖TauCeti.Semigroups.clmCommutator
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (firstOrderSplitB B))
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (firstOrderSplitA A))‖ / 2) *
          ((2 : ℕ) * dt) * dt *
          Real.exp (2 * max
            (max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (firstOrderSplitB B)‖
                 ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (firstOrderSplitA A)‖)
            (max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (firstOrderSplitB B) +
                  Matrix.toEuclideanCLM (𝕜 := ℝ) (firstOrderSplitA A)‖ 0) * ((2 : ℕ) * dt)) *
          ‖(WithLp.toLp 2 w₀ : EuclideanSpace ℝ (Fin 4 ⊕ Fin 3))‖ ∧
      secondOrderStepMatrix G ^ 2 =
        Matrix.fromBlocks (-secondOrderPropOp G 0) (secondOrderPropOp G 1)
          (-secondOrderPropOp G 1) (secondOrderPropOp G 2) ∧
      waveTriangleCoeff 2 1 = 4 := by
  intro dt L A B G w₀ traj
  have hLpos : L.PosDef := Matrix.posDef_dirichletLaplacian1D 3 (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hLsym : L.IsSymm := Matrix.isSymm_dirichletLaplacian1D 3 (1 / 2)
  have hBA : -(B * A) = L := by
    dsimp [B, A, L]
    rw [neg_acousticPressOp_mul_acousticVelOp_diffBidiag, Matrix.diagonal_one, Matrix.one_mul,
      ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.diffBidiagMatrix_mul_transpose, Matrix.dirichletLaplacian1D_def]
    congr 1; norm_num
  have hGsym : G.IsSymm := (Matrix.isSymm_one.smul 2).sub (hLsym.smul _)
  have htraj := isSymplecticEulerTraj_symplecticEulerTraj (dt • A) (dt • B) 0 (fun _ : Fin 3 ↦ 1)
  refine ⟨hLpos, hLsym, hBA, (secondOrderStepMatrix_mem_symplecticGroup_iff G).2 hGsym,
    by simpa [w₀, traj] using firstOrderStepMatrix_pow_mulVec_eq_of_traj htraj 0 2,
    norm_firstOrderStepMatrix_pow_sub_flow_le A B (by norm_num : (0 : ℝ) ≤ dt) 2 w₀,
    by simpa using secondOrderStepMatrix_pow G 2, by simp [waveTriangleCoeff_def]⟩

/-- Joint non-vacuity witness on a 2D Dirichlet grid (`Fin 2 × Fin 2`, `h₁ = h₂ = 1`,
`dt = 1 / 4`). -/
theorem acoustic2D_joint_witness :
    let dt : ℝ := 1 / 4
    let L := NumericalAnalysis.dirichletLaplacian2DMatrix 2 2 1 1
    let A := acousticVelOp (fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ)) 1
    let B := acousticPressOp (fun _ : Fin 2 × Fin 2 ↦ (1 : ℝ)) (-L)
    let G := 2 • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - (dt ^ 2) • L
    L.PosDef ∧ L.IsSymm ∧ -(B * A) = L ∧
      secondOrderStepMatrix G ∈ Matrix.symplecticGroup (Fin 2 × Fin 2) ℝ ∧
      secondOrderStepMatrix G ^ 2 =
        Matrix.fromBlocks (-secondOrderPropOp G 0) (secondOrderPropOp G 1)
          (-secondOrderPropOp G 1) (secondOrderPropOp G 2) := by
  intro dt L A B G
  have hLpos : L.PosDef :=
    NumericalAnalysis.posDef_dirichletLaplacian2DMatrix 2 2 one_ne_zero one_ne_zero
  have hLsym : L.IsSymm := NumericalAnalysis.isSymm_dirichletLaplacian2DMatrix 2 2 1 1
  have hBA : -(B * A) = L := by
    simpa [B, A, L] using neg_acousticPressOp_mul_acousticVelOp_dirichlet2D 2 2 1 1 1 1
  have hGsym : G.IsSymm := (Matrix.isSymm_one.smul 2).sub (hLsym.smul _)
  exact ⟨hLpos, hLsym, hBA, (secondOrderStepMatrix_mem_symplecticGroup_iff G).2 hGsym,
    by simpa using secondOrderStepMatrix_pow G 2⟩

/-- Joint non-vacuity witness for the `5 × 5` VTI acoustic system on `ZMod 2` with
`ρ = 2, V_Pz = 3, ε = 1 / 4, δ = 3 / 2, η = 1 / 8`. -/
theorem vti5_joint_witness :
    let Dx := Matrix.periodicDiffMatrix 2
    let Dz := Matrix.periodicDiffMatrix 2
    let A := vtiVelOp (fun _ : ZMod 2 ↦ 2) (fun _ ↦ 3 / 2) (fun _ ↦ 1 / 8) Dx 0 Dz
    let B := vtiStressOp (fun _ : ZMod 2 ↦ 2) (fun _ ↦ 3)
      (fun _ ↦ 1 / 4) (fun _ ↦ 3 / 2) (fun _ ↦ 1 / 8) Dx 0 Dz
    (vtiVerticalCouplingMatrix (1 / 8)).det = 0 ∧
      (B * A) (0, 0) (1, 0) = (9 / (5 / 4)) * (1 / 2) * ((Dz ^ 2) 0 0) ∧
      (B * A) (0, 0) (0, 0) = 9 * (3 / 2) * ((Dx ^ 2) 0 0) + (9 / (5 / 4)) * ((Dz ^ 2) 0 0) := by
  intro Dx Dz A B
  have hsqrt8 : Real.sqrt (2 * (1 / 8 : ℝ)) = 1 / 2 := by
    rw [show (2 : ℝ) * (1 / 8) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h01 := vtiStressOp_mul_vtiVelOp_const (Ω := ZMod 2)
    (ρ₀ := 2) (vPz₀ := 3) (ε₀ := 1 / 4) (δ₀ := 3 / 2) (η₀ := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) Dx 0 Dz 0 1 0 0
  have h00 := vtiStressOp_mul_vtiVelOp_const (Ω := ZMod 2)
    (ρ₀ := 2) (vPz₀ := 3) (ε₀ := 1 / 4) (δ₀ := 3 / 2) (η₀ := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) Dx 0 Dz 0 0 0 0
  refine ⟨det_vtiVerticalCouplingMatrix (by norm_num), ?_, ?_⟩
  · dsimp [B, A]; rw [h01, vtiVerticalCouplingMatrix_apply, hsqrt8]; norm_num
  · dsimp [B, A]; rw [h00, vtiVerticalCouplingMatrix_apply]
    simp only [and_self, ↓reduceIte, zero_pow (by decide : 2 ≠ 0), add_zero]; norm_num

/-- Joint non-vacuity witness for the `9 × 9` elastic Voigt system on `ZMod 3` with skew-adjoint
central differences `Dx = Dy = Dz = D_3 - D_3ᵀ`, `ρ = 2`, and `C = I_6`. -/
theorem elastic9_joint_witness :
    let D : Matrix (ZMod 3) (ZMod 3) ℝ :=
      Matrix.periodicDiffMatrix 3 - (Matrix.periodicDiffMatrix 3)ᵀ
    let invRho : ZMod 3 → ℝ := fun _ ↦ 1 / 2
    let C : ZMod 3 → Matrix (Fin 6) (Fin 6) ℝ := fun _ ↦ 1
    let E : Matrix ((Fin 3 × ZMod 3) ⊕ (Fin 6 × ZMod 3))
        ((Fin 3 × ZMod 3) ⊕ (Fin 6 × ZMod 3)) ℝ :=
      Matrix.fromBlocks (Matrix.diagonal (fun p : Fin 3 × ZMod 3 ↦ (invRho p.2)⁻¹)) 0 0
        (voigtStiffnessBlock C)
    voigtStrainBlock D D D = -(voigtDivBlock D D D)ᵀ ∧
      (E * elasticFirstOrderGenerator invRho C D D D)ᵀ =
        -(E * elasticFirstOrderGenerator invRho C D D D) := by
  intro D invRho C E
  have hD : Dᵀ = -D := by dsimp [D]; rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
  exact ⟨voigtStrainBlock_eq_neg_transpose hD hD hD,
    skewSymm_elasticEnergy_mul_generator (fun _ ↦ by norm_num) (fun _ ↦ Matrix.mul_one 1) hD hD hD⟩

end NonVacuityWitnesses

end Papers.arxiv_2406_05154
