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

public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2406_05154.FirstOrder

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Second-Order Superstep Propagators, Symplecticity, Chebyshev Polynomials, and Reverse Time

Formalizes Section 2.2 (`eq:fun13`–`eq:fun20`, symplecticity, inverse) and Appendix E
(`eq:appSecondOrder1`–`eq:appSecondOrderB12`, Wave Equation Triangle `fig:AppC2`) of Nemeth et
al., *Superstep wavefield propagation* (`arXiv:2406.05154v1`).

## Main declarations

* `Papers.arxiv_2406_05154.firstOrderGenerator_sq`,
  `Papers.arxiv_2406_05154.hasDerivAt_deriv_firstOrderFlow`,
  `Papers.arxiv_2406_05154.symplecticEuler_snd_eq_sub`,
  `Papers.arxiv_2406_05154.symplecticEuler_fst_eq_sub`: reduction of first-order wave systems and
  symplectic-Euler steps to second-order schemes (`eq:fun13`–`eq:fun17`).
* `Papers.arxiv_2406_05154.secondOrderStepMatrix`, `secondOrderInvStepMatrix`,
  `blockSwapMatrix`, `weightedSymplecticJ`: companion propagator matrix `[[0, 1], [-1, G]]`, its
  exact inverse `R S(1) R`, and canonical/weighted symplectic bilinear forms (`eq:fun18`,
  `eq:appSecondOrderB9`–`eq:appSecondOrderB11`).
* `Papers.arxiv_2406_05154.secondOrderStepMatrix_mem_symplecticGroup_iff`,
  `Papers.arxiv_2406_05154.det_secondOrderStepMatrix`,
  `Papers.arxiv_2406_05154.secondOrderStepMatrix_weightedSymplectic_iff`: exact symplecticity
  characterizations and unit determinant (`eq:fun19`).
* `Papers.arxiv_2406_05154.IsSecondOrderWaveTraj`, `secondOrderTraj`, `secondOrderPropOp`,
  `secondOrderStepMatrix_pow`, `secondOrderPropOp_sq_sub_mul`, `secondOrderInvStepMatrix_pow`:
  second-order Green's propagator polynomials `G_k` via `Polynomial.Chebyshev.S`, exact block powers
  `S(k)`, commutativity, Casorati determinant identity (sharp repair of `eq:appSecondOrderB6`), and
  rotated inverse `S(k)⁻¹ = R S(k) R` (`eq:appSecondOrder2`–`eq:appSecondOrderB12`).
* `Papers.arxiv_2406_05154.waveTriangleCoeff`, `chebyshevS_comp_X_add_two`,
  `secondOrderPropOp_two_smul_one_add`: Wave Equation Triangle recurrence and closed form
  (`fig:AppC2`).

## Source correspondence

* Section 2.2 (`Superstepping_main.tex`, lines 408–595, `eq:fun13`–`eq:fun20`).
* Appendix E (`Superstepping_main.tex`, lines 1785–1981,
  `eq:appSecondOrder1`–`eq:appSecondOrderB12`, `fig:AppC2`).

## Formalization Notes

* Equation `eq:appSecondOrderB6` (`Superstepping_main.tex:1908–1911`) writes
  `G_{k+1} ^ 2 - G_{k-2} G_k = I`; the true Casorati identity proved here as
  `secondOrderPropOp_sq_sub_mul` is `G_{k-1} ^ 2 - G_{k-2} G_k = I`. See `Errata.lean`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2406_05154

/-! ### 1. Reduction from First-Order Systems to Second-Order Schemes -/

section FirstToSecondSquare

variable {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [Ring R]

/-- Squaring the first-order block generator `H = [[0, A], [B, 0]]` decouples into the block
diagonal second-order operator `[[A * B, 0], [0, B * A]]` (`eq:fun13`). -/
theorem firstOrderGenerator_sq (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    firstOrderGenerator A B ^ 2 = Matrix.fromBlocks (A * B) 0 0 (B * A) := by
  simpa using firstOrderGenerator_pow_two_mul A B 1

/-- Explicit block formula for two steps of the first-order symplectic-Euler matrix (`eq:fun14`). -/
theorem firstOrderStepMatrix_sq (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    firstOrderStepMatrix A B ^ 2 =
      Matrix.fromBlocks (1 + A * B) (A + A * (1 + B * A))
        (B + (1 + B * A) * B) (B * A + (1 + B * A) ^ 2) := by
  rw [sq, firstOrderStepMatrix_def, Matrix.fromBlocks_multiply]
  simp [sq]

end FirstToSecondSquare

section FirstToSecondTraj

variable {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [Ring R]

/-- Bottom-row step elimination for `v`: `v_{n+1} = B u_n + (1 + B * A) v_n` (`eq:fun15`). -/
theorem symplecticEuler_snd_eq_add_mulVec [DecidableEq ι₂]
    {A : Matrix ι₁ ι₂ R} {B : Matrix ι₂ ι₁ R}
    {u : ℕ → ι₁ → R} {v : ℕ → ι₂ → R} (htraj : IsSymplecticEulerTraj A B u v) (n : ℕ) :
    v (n + 1) = B *ᵥ u n + (1 + B * A) *ᵥ v n := by
  have hu := (isSymplecticEulerTraj_iff.mp htraj n).1
  have hv := (isSymplecticEulerTraj_iff.mp htraj n).2
  rw [hv, hu, Matrix.mulVec_add, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  abel

/-- Elimination of `u` gives the three-level second-order scheme for `v`:
`v_{n+2} = (2 • 1 + B * A) *ᵥ v_{n+1} - v_n` (`eq:fun16`). -/
theorem symplecticEuler_snd_eq_sub [DecidableEq ι₂]
    {A : Matrix ι₁ ι₂ R} {B : Matrix ι₂ ι₁ R}
    {u : ℕ → ι₁ → R} {v : ℕ → ι₂ → R} (htraj : IsSymplecticEulerTraj A B u v) (n : ℕ) :
    v (n + 2) = (2 • (1 : Matrix ι₂ ι₂ R) + B * A) *ᵥ v (n + 1) - v n := by
  have hv1 := (isSymplecticEulerTraj_iff.mp htraj n).2
  have hu2 := (isSymplecticEulerTraj_iff.mp htraj (n + 1)).1
  have hv2 := (isSymplecticEulerTraj_iff.mp htraj (n + 1)).2
  rw [hv2, hu2, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, two_smul]
  have hBu : B *ᵥ u (n + 1) = v (n + 1) - v n := eq_sub_of_add_eq' hv1.symm
  rw [hBu]
  abel

/-- Elimination of `v` gives the three-level second-order scheme for `u`:
`u_{n+2} = (2 • 1 + A * B) *ᵥ u_{n+1} - u_n` (`eq:fun17`). -/
theorem symplecticEuler_fst_eq_sub [DecidableEq ι₁]
    {A : Matrix ι₁ ι₂ R} {B : Matrix ι₂ ι₁ R}
    {u : ℕ → ι₁ → R} {v : ℕ → ι₂ → R} (htraj : IsSymplecticEulerTraj A B u v) (n : ℕ) :
    u (n + 2) = (2 • (1 : Matrix ι₁ ι₁ R) + A * B) *ᵥ u (n + 1) - u n := by
  have hu1 := (isSymplecticEulerTraj_iff.mp htraj n).1
  have hv1 := (isSymplecticEulerTraj_iff.mp htraj n).2
  have hu2 := (isSymplecticEulerTraj_iff.mp htraj (n + 1)).1
  rw [hu2, hv1, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, two_smul]
  have hAv : A *ᵥ v n = u (n + 1) - u n := eq_sub_of_add_eq' hu1.symm
  rw [hAv]
  abel

end FirstToSecondTraj

section ContinuousSecondOrder

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- Differentiating `H *ᵥ w(t)` along the continuous first-order ODE flow `w(t) = exp (t • H) *ᵥ w₀`
gives `d²/dt² w(t) = [[A * B, 0], [0, B * A]] *ᵥ w(t)` (`eq:fun13`). -/
theorem hasDerivAt_deriv_firstOrderFlow (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    (w₀ : ι₁ ⊕ ι₂ → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ WithLp.toLp 2 (firstOrderGenerator A B *ᵥ firstOrderFlow A B w₀ s))
      (WithLp.toLp 2 (Matrix.fromBlocks (A * B) 0 0 (B * A) *ᵥ firstOrderFlow A B w₀ t)) t := by
  let H := firstOrderGenerator A B
  let Hc := Matrix.toEuclideanCLM (𝕜 := ℝ) H
  have hfun : (fun s : ℝ ↦ WithLp.toLp 2 (H *ᵥ firstOrderFlow A B w₀ s)) =
      fun s : ℝ ↦ Hc (WithLp.toLp 2 (firstOrderFlow A B w₀ s)) := by
    ext s i
    exact congrArg (fun x : EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦ x.ofLp i)
      (Matrix.toEuclideanCLM_toLp H (firstOrderFlow A B w₀ s)).symm
  have hderiv : HasDerivAt
      (fun s : ℝ ↦ Hc (WithLp.toLp 2 (firstOrderFlow A B w₀ s)))
      (Hc (WithLp.toLp 2 (H *ᵥ firstOrderFlow A B w₀ t))) t := by
    simpa only [zero_apply, zero_add] using
      (hasDerivAt_const t Hc).clm_apply (hasDerivAt_firstOrderFlow A B w₀ t)
  have hval : Hc (WithLp.toLp 2 (H *ᵥ firstOrderFlow A B w₀ t)) =
      WithLp.toLp 2 (Matrix.fromBlocks (A * B) 0 0 (B * A) *ᵥ firstOrderFlow A B w₀ t) := by
    rw [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_mulVec, ← sq, firstOrderGenerator_sq]
  rw [hfun, ← hval]
  exact hderiv

end ContinuousSecondOrder

/-! ### 2. Companion Propagator Matrix, Symplecticity, and Rotated Inverse -/

section CompanionDefs

variable {ι R : Type*} [DecidableEq ι] [Zero R] [One R] [Neg R]

/-- Single-step companion propagator matrix `S(1) = [[0, 1], [-1, G]]` for second-order wave
systems (`eq:fun18`, `eq:appSecondOrder4`). -/
def secondOrderStepMatrix (G : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks 0 1 (-1) G

/-- Definitional expansion of `secondOrderStepMatrix`. -/
theorem secondOrderStepMatrix_def (G : Matrix ι ι R) :
    secondOrderStepMatrix G = Matrix.fromBlocks 0 1 (-1) G := by rfl

@[simp]
theorem toBlocks₁₁_secondOrderStepMatrix (G : Matrix ι ι R) :
    (secondOrderStepMatrix G).toBlocks₁₁ = 0 := by
  rw [secondOrderStepMatrix_def, Matrix.toBlocks_fromBlocks₁₁]

@[simp]
theorem toBlocks₁₂_secondOrderStepMatrix (G : Matrix ι ι R) :
    (secondOrderStepMatrix G).toBlocks₁₂ = 1 := by
  rw [secondOrderStepMatrix_def, Matrix.toBlocks_fromBlocks₁₂]

@[simp]
theorem toBlocks₂₁_secondOrderStepMatrix (G : Matrix ι ι R) :
    (secondOrderStepMatrix G).toBlocks₂₁ = -1 := by
  rw [secondOrderStepMatrix_def, Matrix.toBlocks_fromBlocks₂₁]

@[simp]
theorem toBlocks₂₂_secondOrderStepMatrix (G : Matrix ι ι R) :
    (secondOrderStepMatrix G).toBlocks₂₂ = G := by
  rw [secondOrderStepMatrix_def, Matrix.toBlocks_fromBlocks₂₂]

/-- Inverse of the single-step second-order companion matrix `[[G, -1], [1, 0]]`
(`eq:appSecondOrderB9`). -/
def secondOrderInvStepMatrix (G : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks G (-1) 1 0

/-- Definitional expansion of `secondOrderInvStepMatrix`. -/
theorem secondOrderInvStepMatrix_def (G : Matrix ι ι R) :
    secondOrderInvStepMatrix G = Matrix.fromBlocks G (-1) 1 0 := by rfl

omit [Neg R] in
/-- Symmetric block swap permutation matrix `R = [[0, 1], [1, 0]]` (`eq:appSecondOrderB10`). -/
def blockSwapMatrix : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks 0 1 1 0

omit [Neg R] in
/-- Definitional expansion of `blockSwapMatrix`. -/
theorem blockSwapMatrix_def :
    (blockSwapMatrix : Matrix (ι ⊕ ι) (ι ⊕ ι) R) = Matrix.fromBlocks 0 1 1 0 := by rfl

omit [DecidableEq ι] [One R] in
/-- Weighted skew-symmetric bilinear form matrix `[[0, W], [-W, 0]]`, generalizing `Matrix.J`
to spatially weighted inner products (e.g. `W = diag(κ⁻¹)`). -/
def weightedSymplecticJ (W : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  Matrix.fromBlocks 0 W (-W) 0

omit [DecidableEq ι] [One R] in
/-- Definitional expansion of `weightedSymplecticJ`. -/
theorem weightedSymplecticJ_def (W : Matrix ι ι R) :
    weightedSymplecticJ W = Matrix.fromBlocks 0 W (-W) 0 := by rfl

end CompanionDefs

section CompanionRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

omit [Fintype ι] in
/-- `blockSwapMatrix` is symmetric (`Rᵀ = R`, `eq:appSecondOrderB10`). -/
theorem isSymm_blockSwapMatrix : (blockSwapMatrix : Matrix (ι ⊕ ι) (ι ⊕ ι) R).IsSymm := by
  rw [Matrix.IsSymm, blockSwapMatrix_def, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.transpose_one]

/-- `blockSwapMatrix` is an involution (`R * R = 1`, `eq:appSecondOrderB10`). -/
@[simp]
theorem blockSwapMatrix_mul_self :
    (blockSwapMatrix : Matrix (ι ⊕ ι) (ι ⊕ ι) R) * blockSwapMatrix = 1 := by
  rw [blockSwapMatrix_def, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- Right inverse identity `S(1) * S(1)_inv = 1`. -/
@[simp]
theorem secondOrderStepMatrix_mul_inv (G : Matrix ι ι R) :
    secondOrderStepMatrix G * secondOrderInvStepMatrix G = 1 := by
  rw [secondOrderStepMatrix_def, secondOrderInvStepMatrix_def, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- Left inverse identity `S(1)_inv * S(1) = 1`. -/
@[simp]
theorem secondOrderInvStepMatrix_mul (G : Matrix ι ι R) :
    secondOrderInvStepMatrix G * secondOrderStepMatrix G = 1 := by
  rw [secondOrderInvStepMatrix_def, secondOrderStepMatrix_def, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- Rotated block conjugation identity `R * S(1) * R = S(1)_inv` (`eq:appSecondOrderB11`). -/
theorem blockSwapMatrix_conj_secondOrderStepMatrix (G : Matrix ι ι R) :
    blockSwapMatrix * secondOrderStepMatrix G * blockSwapMatrix =
      secondOrderInvStepMatrix G := by
  rw [blockSwapMatrix_def, secondOrderStepMatrix_def, secondOrderInvStepMatrix_def,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- General `k`-step rotated conjugation `(R * M * R) ^ k = R * M ^ k * R`
(`eq:appSecondOrderB12`). -/
theorem blockSwapMatrix_conj_pow (M : Matrix (ι ⊕ ι) (ι ⊕ ι) R) (k : ℕ) :
    (blockSwapMatrix * M * blockSwapMatrix) ^ k =
      blockSwapMatrix * (M ^ k) * blockSwapMatrix := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (blockSwapMatrix * M * blockSwapMatrix) ^ (k + 1)
          = (blockSwapMatrix * M * blockSwapMatrix) ^ k *
              (blockSwapMatrix * M * blockSwapMatrix) := pow_succ _ k
      _ = (blockSwapMatrix * M ^ k * blockSwapMatrix) *
              (blockSwapMatrix * M * blockSwapMatrix) := by rw [ih]
      _ = blockSwapMatrix * M ^ k *
              (blockSwapMatrix * blockSwapMatrix) * M * blockSwapMatrix := by
            simp only [Matrix.mul_assoc]
      _ = blockSwapMatrix * (M ^ k * M) * blockSwapMatrix := by
            rw [blockSwapMatrix_mul_self, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = blockSwapMatrix * M ^ (k + 1) * blockSwapMatrix := by rw [← pow_succ]

/-- Weighted skew-symmetry criterion: `S(1)ᵀ * J_W * S(1) = J_W ↔ W * G = Gᵀ * W`. -/
theorem secondOrderStepMatrix_weightedSymplectic_iff (W G : Matrix ι ι R) :
    (secondOrderStepMatrix G)ᵀ * weightedSymplecticJ W * secondOrderStepMatrix G =
        weightedSymplecticJ W ↔
      W * G = Gᵀ * W := by
  rw [secondOrderStepMatrix_def, weightedSymplecticJ_def, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.transpose_one, Matrix.transpose_neg, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, neg_zero]
  rw [Matrix.fromBlocks_inj]
  simp only [true_and, neg_add_eq_zero, eq_comm]

end CompanionRing

section CompanionCommRing

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Any power `S(1)^k` preserves the weighted symplectic form `weightedSymplecticJ W` whenever
`W * G = Gᵀ * W` over a commutative ring. -/
theorem secondOrderStepMatrix_pow_weightedSymplectic
    {W G : Matrix ι ι R} (hWG : W * G = Gᵀ * W) (k : ℕ) :
    (secondOrderStepMatrix G ^ k)ᵀ * weightedSymplecticJ W * (secondOrderStepMatrix G ^ k) =
      weightedSymplecticJ W := by
  have h1 := (secondOrderStepMatrix_weightedSymplectic_iff W G).2 hWG
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (secondOrderStepMatrix G ^ (k + 1))ᵀ * weightedSymplecticJ W *
          (secondOrderStepMatrix G ^ (k + 1))
          = (secondOrderStepMatrix G * secondOrderStepMatrix G ^ k)ᵀ * weightedSymplecticJ W *
              (secondOrderStepMatrix G * secondOrderStepMatrix G ^ k) := by rw [pow_succ']
      _ = ((secondOrderStepMatrix G ^ k)ᵀ * (secondOrderStepMatrix G)ᵀ) * weightedSymplecticJ W *
              (secondOrderStepMatrix G * secondOrderStepMatrix G ^ k) := by
            rw [Matrix.transpose_mul]
      _ = (secondOrderStepMatrix G ^ k)ᵀ *
              ((secondOrderStepMatrix G)ᵀ * weightedSymplecticJ W * secondOrderStepMatrix G) *
              secondOrderStepMatrix G ^ k := by simp only [Matrix.mul_assoc]
      _ = (secondOrderStepMatrix G ^ k)ᵀ * weightedSymplecticJ W * secondOrderStepMatrix G ^ k := by
            rw [h1]
      _ = weightedSymplecticJ W := ih

omit [Fintype ι] in
/-- `weightedSymplecticJ (-1)` coincides with the canonical symplectic form `Matrix.J`. -/
theorem weightedSymplecticJ_neg_one :
    (weightedSymplecticJ (-1 : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R) = Matrix.J ι R := by
  rw [weightedSymplecticJ_def, neg_neg, Matrix.J]

/-- Explicit matrix inverse of `secondOrderStepMatrix G` over a commutative ring. -/
theorem inv_secondOrderStepMatrix (G : Matrix ι ι R) :
    (secondOrderStepMatrix G)⁻¹ = secondOrderInvStepMatrix G :=
  Matrix.inv_eq_right_inv (secondOrderStepMatrix_mul_inv G)

/-- Invertibility of `secondOrderStepMatrix G` over any commutative ring. -/
theorem isUnit_secondOrderStepMatrix (G : Matrix ι ι R) : IsUnit (secondOrderStepMatrix G) :=
  ⟨⟨secondOrderStepMatrix G, secondOrderInvStepMatrix G,
    secondOrderStepMatrix_mul_inv G, secondOrderInvStepMatrix_mul G⟩, rfl⟩

/-- Symplecticity characterization (`eq:fun19`, line 553): `S(1) ∈ Sp(2n, R) ↔ G.IsSymm`. -/
theorem secondOrderStepMatrix_mem_symplecticGroup_iff (G : Matrix ι ι R) :
    secondOrderStepMatrix G ∈ Matrix.symplecticGroup ι R ↔ G.IsSymm := by
  rw [secondOrderStepMatrix_def, SymplecticGroup.fromBlocks_mem_iff]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.transpose_neg,
    Matrix.transpose_one, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, neg_mul,
    sub_neg_eq_add, zero_add, neg_zero, true_and, and_true, Matrix.IsSymm, eq_comm]

/-- For symmetric `G`, every power `S(1)^k` (in particular `S(2)` in `eq:fun19`) lies in the
symplectic group `Matrix.symplecticGroup ι R`. -/
theorem secondOrderStepMatrix_pow_mem_symplecticGroup {G : Matrix ι ι R} (hG : G.IsSymm) (k : ℕ) :
    secondOrderStepMatrix G ^ k ∈ Matrix.symplecticGroup ι R :=
  pow_mem ((secondOrderStepMatrix_mem_symplecticGroup_iff G).2 hG) k

/-- Unconditional unit determinant `det S(1) = 1` over any commutative ring (no symmetry needed). -/
@[simp]
theorem det_secondOrderStepMatrix (G : Matrix ι ι R) :
    (secondOrderStepMatrix G).det = 1 := by
  rw [secondOrderStepMatrix_def, Matrix.det_fromBlocks_of_commute_top (Commute.zero_left _)]
  simp

/-- Unconditional unit determinant `det (S(1)^k) = 1` over any commutative ring. -/
theorem det_secondOrderStepMatrix_pow (G : Matrix ι ι R) (k : ℕ) :
    (secondOrderStepMatrix G ^ k).det = 1 := by
  rw [Matrix.det_pow, det_secondOrderStepMatrix, one_pow]

end CompanionCommRing

/-! ### 3. Second-Order Trajectories, Chebyshev Propagators `G_k`, and Block Powers -/

section SecondOrderTraj

variable {ι R : Type*} [Fintype ι] [Ring R]

/-- Three-level second-order discrete wave trajectory `p_{n+2} = G *ᵥ p_{n+1} - p_n`
(`eq:fun18`, `eq:appSecondOrder2`). -/
def IsSecondOrderWaveTraj (G : Matrix ι ι R) (p : ℕ → ι → R) : Prop :=
  ∀ n : ℕ, p (n + 2) = G *ᵥ p (n + 1) - p n

/-- Definitional expansion of `IsSecondOrderWaveTraj`. -/
theorem isSecondOrderWaveTraj_def (G : Matrix ι ι R) (p : ℕ → ι → R) :
    IsSecondOrderWaveTraj G p = (∀ n : ℕ, p (n + 2) = G *ᵥ p (n + 1) - p n) := by rfl

/-- Characterization of `IsSecondOrderWaveTraj`. -/
@[simp]
theorem isSecondOrderWaveTraj_iff {G : Matrix ι ι R} {p : ℕ → ι → R} :
    IsSecondOrderWaveTraj G p ↔ ∀ n : ℕ, p (n + 2) = G *ᵥ p (n + 1) - p n := by rfl

/-- Explicit second-order trajectory generated from two adjacent initial states `(p₀, p₁)`. -/
def secondOrderTraj (G : Matrix ι ι R) (p₀ p₁ : ι → R) : ℕ → ι → R
  | 0 => p₀
  | 1 => p₁
  | n + 2 => G *ᵥ secondOrderTraj G p₀ p₁ (n + 1) - secondOrderTraj G p₀ p₁ n

@[simp]
theorem secondOrderTraj_zero (G : Matrix ι ι R) (p₀ p₁ : ι → R) :
    secondOrderTraj G p₀ p₁ 0 = p₀ := by rfl

@[simp]
theorem secondOrderTraj_one (G : Matrix ι ι R) (p₀ p₁ : ι → R) :
    secondOrderTraj G p₀ p₁ 1 = p₁ := by rfl

@[simp]
theorem secondOrderTraj_add_two (G : Matrix ι ι R) (p₀ p₁ : ι → R) (n : ℕ) :
    secondOrderTraj G p₀ p₁ (n + 2) =
      G *ᵥ secondOrderTraj G p₀ p₁ (n + 1) - secondOrderTraj G p₀ p₁ n := by rfl

/-- The recursively generated trajectory satisfies `IsSecondOrderWaveTraj`. -/
theorem isSecondOrderWaveTraj_secondOrderTraj (G : Matrix ι ι R) (p₀ p₁ : ι → R) :
    IsSecondOrderWaveTraj G (secondOrderTraj G p₀ p₁) := fun _ ↦ rfl

/-- Every symplectic-Euler trajectory yields a second-order trajectory for `v` with
`G = 2 • 1 + B * A` (`eq:fun16`, `eq:fun18`). -/
theorem isSecondOrderWaveTraj_snd_of_symplecticEuler {ι₁ : Type*} [Fintype ι₁] [DecidableEq ι]
    {A : Matrix ι₁ ι R} {B : Matrix ι ι₁ R} {u : ℕ → ι₁ → R} {v : ℕ → ι → R}
    (htraj : IsSymplecticEulerTraj A B u v) :
    IsSecondOrderWaveTraj (2 • (1 : Matrix ι ι R) + B * A) v :=
  fun n ↦ symplecticEuler_snd_eq_sub htraj n

/-- Every symplectic-Euler trajectory yields a second-order trajectory for `u` with
`G = 2 • 1 + A * B` (`eq:fun17`). -/
theorem isSecondOrderWaveTraj_fst_of_symplecticEuler {ι₂ : Type*} [Fintype ι₂] [DecidableEq ι]
    {A : Matrix ι ι₂ R} {B : Matrix ι₂ ι R} {u : ℕ → ι → R} {v : ℕ → ι₂ → R}
    (htraj : IsSymplecticEulerTraj A B u v) :
    IsSecondOrderWaveTraj (2 • (1 : Matrix ι ι R) + A * B) u :=
  fun n ↦ symplecticEuler_fst_eq_sub htraj n

end SecondOrderTraj

section CompanionTraj

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

/-- Single-step companion matrix-vector equivalence (`eq:fun18`). -/
theorem secondOrderStepMatrix_mulVec_eq_of_traj {G : Matrix ι ι R} {p : ℕ → ι → R}
    (hp : IsSecondOrderWaveTraj G p) (n : ℕ) :
    secondOrderStepMatrix G *ᵥ Sum.elim (p n) (p (n + 1)) =
      Sum.elim (p (n + 1)) (p (n + 2)) := by
  rw [secondOrderStepMatrix_def, Matrix.fromBlocks_mulVec]
  ext x
  cases x with
  | inl i => simp
  | inr j => simp [hp n, Matrix.neg_mulVec, sub_eq_add_neg, add_comm]

/-- `k`-step companion superstepping equivalence (`eq:fun20`, `eq:appSecondOrder4`). -/
theorem secondOrderStepMatrix_pow_mulVec_eq_of_traj {G : Matrix ι ι R} {p : ℕ → ι → R}
    (hp : IsSecondOrderWaveTraj G p) (n k : ℕ) :
    (secondOrderStepMatrix G ^ k) *ᵥ Sum.elim (p n) (p (n + 1)) =
      Sum.elim (p (n + k)) (p (n + k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, secondOrderStepMatrix_mulVec_eq_of_traj hp (n + k)]
    ext x
    cases x <;> simp [add_assoc]

/-- Backward `k`-step superstepping recovers `(p n, p (n + 1))` from `(p (n + k), p (n + k + 1))`
(`eq:appSecondOrderB12`). -/
theorem secondOrderInvStepMatrix_pow_mulVec_eq_of_traj {G : Matrix ι ι R} {p : ℕ → ι → R}
    (hp : IsSecondOrderWaveTraj G p) (n k : ℕ) :
    (secondOrderInvStepMatrix G ^ k) *ᵥ Sum.elim (p (n + k)) (p (n + k + 1)) =
      Sum.elim (p n) (p (n + 1)) := by
  rw [← secondOrderStepMatrix_pow_mulVec_eq_of_traj hp n k, Matrix.mulVec_mulVec]
  have hmul : secondOrderInvStepMatrix G ^ k * secondOrderStepMatrix G ^ k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc,
        ← Matrix.mul_assoc (secondOrderInvStepMatrix G), secondOrderInvStepMatrix_mul,
        Matrix.one_mul, ih]
  rw [hmul, Matrix.one_mulVec]

end CompanionTraj

section ChebyshevPropagators

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]

/-- The `k`-th second-order superstep propagator operator `G_k = q_k(G)` defined by evaluating the
canonical rescaled second-kind Chebyshev polynomial `Polynomial.Chebyshev.S ℤ k` at `G`
(`eq:appSecondOrder3`, `eq:appSecondOrderB5`, `eq:appSecondOrderB7`). -/
noncomputable def secondOrderPropOp (G : Matrix ι ι R) (k : ℤ) : Matrix ι ι R :=
  Polynomial.aeval G (Polynomial.Chebyshev.S ℤ k)

/-- Definitional expansion of `secondOrderPropOp`. -/
theorem secondOrderPropOp_def (G : Matrix ι ι R) (k : ℤ) :
    secondOrderPropOp G k = Polynomial.aeval G (Polynomial.Chebyshev.S ℤ k) := by rfl

@[simp]
theorem secondOrderPropOp_neg_two (G : Matrix ι ι R) :
    secondOrderPropOp G (-2) = -1 := by
  simp [secondOrderPropOp_def]

@[simp]
theorem secondOrderPropOp_neg_one (G : Matrix ι ι R) :
    secondOrderPropOp G (-1) = 0 := by
  simp [secondOrderPropOp_def]

@[simp]
theorem secondOrderPropOp_zero (G : Matrix ι ι R) :
    secondOrderPropOp G 0 = 1 := by
  simp [secondOrderPropOp_def]

@[simp]
theorem secondOrderPropOp_one (G : Matrix ι ι R) :
    secondOrderPropOp G 1 = G := by
  simp [secondOrderPropOp_def]

/-- Explicit degree-2 propagator `G_2 = G^2 - 1` (`eq:appSecondOrderB7`). -/
theorem secondOrderPropOp_two (G : Matrix ι ι R) :
    secondOrderPropOp G 2 = G ^ 2 - 1 := by
  rw [secondOrderPropOp_def, Polynomial.Chebyshev.S_two]
  simp

private lemma chebyshevS_three :
    Polynomial.Chebyshev.S ℤ 3 = Polynomial.X ^ 3 - 2 * Polynomial.X := by
  have h := Polynomial.Chebyshev.S_add_two ℤ 1
  rw [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num,
    Polynomial.Chebyshev.S_two, Polynomial.Chebyshev.S_one] at h
  linear_combination h

private lemma chebyshevS_four :
    Polynomial.Chebyshev.S ℤ 4 = Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
  have h := Polynomial.Chebyshev.S_add_two ℤ 2
  rw [show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num,
    chebyshevS_three, Polynomial.Chebyshev.S_two] at h
  linear_combination h

/-- Explicit degree-3 propagator `G_3 = G^3 - 2 • G`
(`eq:appSecondOrderB2`, `eq:appSecondOrderB7`). -/
theorem secondOrderPropOp_three (G : Matrix ι ι R) :
    secondOrderPropOp G 3 = G ^ 3 - 2 • G := by
  rw [secondOrderPropOp_def, chebyshevS_three, map_sub, map_pow, map_mul, Polynomial.aeval_X,
    map_ofNat, two_smul, two_mul]

/-- Explicit degree-4 propagator `G_4 = G^4 - 3 • G^2 + 1` (`eq:appSecondOrderB7`). -/
theorem secondOrderPropOp_four (G : Matrix ι ι R) :
    secondOrderPropOp G 4 = G ^ 4 - 3 • G ^ 2 + 1 := by
  simp [secondOrderPropOp_def, chebyshevS_four, nsmul_eq_mul, map_ofNat]

/-- Three-term Chebyshev recurrence `G_{k+2} = G * G_{k+1} - G_k` (`eq:appSecondOrderB5`). -/
theorem secondOrderPropOp_add_two (G : Matrix ι ι R) (k : ℤ) :
    secondOrderPropOp G (k + 2) = G * secondOrderPropOp G (k + 1) - secondOrderPropOp G k := by
  rw [secondOrderPropOp_def, Polynomial.Chebyshev.S_add_two, map_sub, map_mul,
    Polynomial.aeval_X, ← secondOrderPropOp_def, ← secondOrderPropOp_def]

/-- Shifted three-term recurrence `G_{k+1} = G * G_k - G_{k-1}` (`eq:appSecondOrderB5`). -/
theorem secondOrderPropOp_add_one (G : Matrix ι ι R) (k : ℤ) :
    secondOrderPropOp G (k + 1) = G * secondOrderPropOp G k - secondOrderPropOp G (k - 1) := by
  have h := secondOrderPropOp_add_two G (k - 1)
  rwa [show k - 1 + 2 = k + 1 by ring, show k - 1 + 1 = k by ring] at h

/-- All second-order propagators `G_k` commute with each other (`eq:appSecondOrderB8`). -/
theorem secondOrderPropOp_comm (G : Matrix ι ι R) (k m : ℤ) :
    Commute (secondOrderPropOp G k) (secondOrderPropOp G m) := by
  rw [secondOrderPropOp_def, secondOrderPropOp_def, Commute, SemiconjBy, ← map_mul, ← map_mul,
    mul_comm]

/-- Sharp repaired Casorati determinant identity (`G_{k-1} ^ 2 - G_{k-2} * G_k = 1`, repairing
`eq:appSecondOrderB6`). -/
theorem secondOrderPropOp_sq_sub_mul (G : Matrix ι ι R) (k : ℤ) :
    secondOrderPropOp G (k - 1) ^ 2 - secondOrderPropOp G (k - 2) * secondOrderPropOp G k = 1 := by
  have hpoly :
      Polynomial.Chebyshev.S ℤ (k - 1) ^ 2 -
          Polynomial.Chebyshev.S ℤ (k - 2) * Polynomial.Chebyshev.S ℤ k = 1 := by
    have h1 := Polynomial.Chebyshev.S_sq_add_S_sq ℤ (k - 2)
    have h2 := Polynomial.Chebyshev.S_add_two ℤ (k - 2)
    rw [show (k - 2) + 1 = k - 1 by ring] at h1
    rw [show (k - 2) + 2 = k by ring, show (k - 2) + 1 = k - 1 by ring] at h2
    calc
      Polynomial.Chebyshev.S ℤ (k - 1) ^ 2 -
          Polynomial.Chebyshev.S ℤ (k - 2) * Polynomial.Chebyshev.S ℤ k
          = Polynomial.Chebyshev.S ℤ (k - 1) ^ 2 -
              Polynomial.Chebyshev.S ℤ (k - 2) *
                (Polynomial.X * Polynomial.Chebyshev.S ℤ (k - 1) -
                  Polynomial.Chebyshev.S ℤ (k - 2)) := by rw [h2]
      _ = Polynomial.Chebyshev.S ℤ (k - 2) ^ 2 + Polynomial.Chebyshev.S ℤ (k - 1) ^ 2 -
            Polynomial.X * Polynomial.Chebyshev.S ℤ (k - 2) *
              Polynomial.Chebyshev.S ℤ (k - 1) := by ring
      _ = 1 := h1
  calc
    secondOrderPropOp G (k - 1) ^ 2 - secondOrderPropOp G (k - 2) * secondOrderPropOp G k
        = Polynomial.aeval G (Polynomial.Chebyshev.S ℤ (k - 1) ^ 2 -
            Polynomial.Chebyshev.S ℤ (k - 2) * Polynomial.Chebyshev.S ℤ k) := by
          simp [secondOrderPropOp_def]
    _ = 1 := by rw [hpoly, map_one]

/-- Shifted sharp Casorati determinant identity `G_k ^ 2 - G_{k-1} * G_{k+1} = 1`. -/
theorem secondOrderPropOp_sq_sub_mul_succ (G : Matrix ι ι R) (k : ℤ) :
    secondOrderPropOp G k ^ 2 - secondOrderPropOp G (k - 1) * secondOrderPropOp G (k + 1) = 1 := by
  simpa [sub_add_cancel, show k + 1 - 2 = k - 1 by ring] using
    secondOrderPropOp_sq_sub_mul G (k + 1)

/-- Exact block formula `S(k) = [[-G_{k-2}, G_{k-1}], [-G_{k-1}, G_k]]` for all `k : ℕ`
(`eq:appSecondOrderB3`, `eq:appSecondOrderB4`). -/
theorem secondOrderStepMatrix_pow (G : Matrix ι ι R) (k : ℕ) :
    secondOrderStepMatrix G ^ k =
      Matrix.fromBlocks (-secondOrderPropOp G (k - 2)) (secondOrderPropOp G (k - 1))
        (-secondOrderPropOp G (k - 1)) (secondOrderPropOp G k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    simp only [Nat.cast_zero, zero_sub, secondOrderPropOp_neg_two, neg_neg,
      secondOrderPropOp_neg_one, neg_zero, secondOrderPropOp_zero, Matrix.fromBlocks_one]
  | succ k ih =>
    rw [pow_succ', ih, secondOrderStepMatrix_def, Matrix.fromBlocks_multiply]
    have h1 : (k : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) - 2 := by push_cast; ring
    have h2 : (k : ℤ) = ((k + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    have h21 : -(1 : Matrix ι ι R) * (-secondOrderPropOp G (k - 2)) +
        G * (-secondOrderPropOp G (k - 1)) =
        -secondOrderPropOp G (↑(k + 1) - 1) := by
      have hrec := secondOrderPropOp_add_one G ((k : ℤ) - 1)
      rw [show (k : ℤ) - 1 + 1 = k by ring, show (k : ℤ) - 1 - 1 = k - 2 by ring] at hrec
      rw [← h2, hrec]
      simp only [neg_mul, Matrix.one_mul, neg_neg, Matrix.mul_neg]
      abel
    have h22 : -(1 : Matrix ι ι R) * secondOrderPropOp G (k - 1) +
        G * secondOrderPropOp G k =
        secondOrderPropOp G ↑(k + 1) := by
      rw [Nat.cast_add, Nat.cast_one, secondOrderPropOp_add_one G k]
      simp only [neg_mul, Matrix.one_mul]
      abel
    simp only [Matrix.zero_mul, Matrix.one_mul, zero_add]
    rw [h21, h22, h1, h2]

/-- Reverse-time `k`-step matrix `S(k)⁻¹ = R * S(k) * R` in block Chebyshev form
(`eq:appSecondOrderB12`). -/
theorem secondOrderInvStepMatrix_pow (G : Matrix ι ι R) (k : ℕ) :
    secondOrderInvStepMatrix G ^ k =
      Matrix.fromBlocks (secondOrderPropOp G k) (-secondOrderPropOp G (k - 1))
        (secondOrderPropOp G (k - 1)) (-secondOrderPropOp G (k - 2)) := by
  rw [← blockSwapMatrix_conj_secondOrderStepMatrix, blockSwapMatrix_conj_pow,
    secondOrderStepMatrix_pow, blockSwapMatrix_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

/-- Characterization of `G_k` on trajectories (`eq:appSecondOrder3` and general `p_n, p_{n+1}`):
`p_{n + k + 1} = G_k *ᵥ p_{n+1} - G_{k-1} *ᵥ p_n`. -/
theorem traj_add_add_one_eq_secondOrderPropOp {G : Matrix ι ι R} {p : ℕ → ι → R}
    (hp : IsSecondOrderWaveTraj G p) (n k : ℕ) :
    p (n + k + 1) =
      secondOrderPropOp G k *ᵥ p (n + 1) - secondOrderPropOp G (k - 1) *ᵥ p n := by
  have hvec := secondOrderStepMatrix_pow_mulVec_eq_of_traj hp n k
  rw [secondOrderStepMatrix_pow, Matrix.fromBlocks_mulVec] at hvec
  have hr := congrArg (fun f : ι ⊕ ι → R ↦ fun i : ι ↦ f (Sum.inr i)) hvec
  ext i
  simpa [Matrix.neg_mulVec, sub_eq_add_neg, add_comm] using (congrFun hr i).symm

/-- Exact definition of `G_k` from `eq:appSecondOrder3`: when `p₀ = 0`, `p_{k+1} = G_k *ᵥ p₁`. -/
theorem secondOrderPropOp_mulVec_eq_of_zero {G : Matrix ι ι R} {p : ℕ → ι → R}
    (hp : IsSecondOrderWaveTraj G p) (hp0 : p 0 = 0) (k : ℕ) :
    secondOrderPropOp G k *ᵥ p 1 = p (k + 1) := by
  have h := traj_add_add_one_eq_secondOrderPropOp hp 0 k
  simpa [hp0] using h.symm

end ChebyshevPropagators

/-! ### 4. Wave Equation Triangle (`fig:AppC2`) -/

section WaveTriangle

/-- Entries of the Wave Equation Triangle (`fig:AppC2`, `we_triangle.jpg`):
the coefficient of `Δ ^ j * p⁰` at step `k` equals `Nat.choose (k + j + 1) (2 * j + 1)`. -/
def waveTriangleCoeff (k j : ℕ) : ℕ :=
  Nat.choose (k + j + 1) (2 * j + 1)

/-- Definitional expansion of `waveTriangleCoeff`. -/
theorem waveTriangleCoeff_def (k j : ℕ) :
    waveTriangleCoeff k j = Nat.choose (k + j + 1) (2 * j + 1) := by rfl

@[simp]
theorem waveTriangleCoeff_zero_left (j : ℕ) :
    waveTriangleCoeff 0 j = if j = 0 then 1 else 0 := by
  rw [waveTriangleCoeff_def]
  cases j with
  | zero => simp
  | succ j => exact Nat.choose_eq_zero_of_lt (by omega)

@[simp]
theorem waveTriangleCoeff_zero_right (k : ℕ) : waveTriangleCoeff k 0 = k + 1 := by
  rw [waveTriangleCoeff_def]
  simp

@[simp]
theorem waveTriangleCoeff_self (k : ℕ) : waveTriangleCoeff k k = 1 := by
  rw [waveTriangleCoeff_def, show k + k + 1 = 2 * k + 1 by omega, Nat.choose_self]

theorem waveTriangleCoeff_eq_zero_of_lt {k j : ℕ} (hkj : k < j) :
    waveTriangleCoeff k j = 0 := by
  rw [waveTriangleCoeff_def]
  exact Nat.choose_eq_zero_of_lt (by omega)

/-- Stencil recurrence of the Wave Equation Triangle (`fig:AppC2` arrows `1, 2, -1`):
`c(k + 2, j + 1) + c(k, j + 1) = 2 * c(k + 1, j + 1) + c(k + 1, j)`. -/
theorem waveTriangleCoeff_rec (k j : ℕ) :
    waveTriangleCoeff (k + 2) (j + 1) + waveTriangleCoeff k (j + 1) =
      2 * waveTriangleCoeff (k + 1) (j + 1) + waveTriangleCoeff (k + 1) j := by
  simp only [waveTriangleCoeff_def]
  let a : ℕ := k + j + 2
  let b : ℕ := 2 * j + 1
  have hc1 : (k + 2 + (j + 1) + 1).choose (2 * (j + 1) + 1) = (a + 2).choose (b + 2) := by
    congr 1; omega
  have hc0 : (k + (j + 1) + 1).choose (2 * (j + 1) + 1) = a.choose (b + 2) := by
    congr 1
  have hm1 : (k + 1 + (j + 1) + 1).choose (2 * (j + 1) + 1) = (a + 1).choose (b + 2) := by
    congr 1; omega
  have hm0 : (k + 1 + j + 1).choose (2 * j + 1) = a.choose b := by
    congr 1; omega
  rw [hc1, hc0, hm1, hm0]
  have h1 : (a + 2).choose (b + 2) = (a + 1).choose (b + 1) + (a + 1).choose (b + 2) :=
    Nat.choose_succ_succ (a + 1) (b + 1)
  have h2 : (a + 1).choose (b + 1) = a.choose b + a.choose (b + 1) :=
    Nat.choose_succ_succ a b
  have h3 : (a + 1).choose (b + 2) = a.choose (b + 1) + a.choose (b + 2) :=
    Nat.choose_succ_succ a (b + 1)
  omega

/-- Shifted Chebyshev polynomial identity for the Wave Equation Triangle (`fig:AppC2`):
`(S k)(X + 2) = ∑ j ∈ Finset.range (k + 1), waveTriangleCoeff k j * X ^ j`. -/
theorem chebyshevS_comp_X_add_two (k : ℕ) :
    (Polynomial.Chebyshev.S ℤ (k : ℤ)).comp (Polynomial.X + 2) =
      ∑ j ∈ Finset.range (k + 1),
        Polynomial.C (waveTriangleCoeff k j : ℤ) * Polynomial.X ^ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | _ | k
    · simp
    · simp only [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.X_comp,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
        waveTriangleCoeff_def]
      norm_num
      ring
    · have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hS := Polynomial.Chebyshev.S_add_two ℤ (k : ℤ)
      rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hS
      rw [hS, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, ih1, ih0]
      let P : ℕ → Polynomial ℤ := fun m ↦
        ∑ j ∈ Finset.range (m + 1), Polynomial.C (waveTriangleCoeff m j : ℤ) * Polynomial.X ^ j
      change (Polynomial.X + 2) * P (k + 1) - P k = P (k + 2)
      ext d
      have hcoeff : ∀ m r : ℕ, (P m).coeff r = (waveTriangleCoeff m r : ℤ) := fun m r ↦ by
        dsimp [P]
        have hlin : (∑ j ∈ Finset.range (m + 1),
            Polynomial.C (waveTriangleCoeff m j : ℤ) * Polynomial.X ^ j).coeff r =
            ∑ j ∈ Finset.range (m + 1),
              (Polynomial.C (waveTriangleCoeff m j : ℤ) * Polynomial.X ^ j).coeff r := by
          clear ih ih1 ih0 hS
          induction Finset.range (m + 1) using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs => rw [Finset.sum_insert ha, Finset.sum_insert ha,
              Polynomial.coeff_add, ihs]
        rw [hlin]
        simp only [Polynomial.coeff_C_mul_X_pow]
        by_cases hr : r < m + 1
        · simp [hr]
        · have hzero : waveTriangleCoeff m r = 0 := waveTriangleCoeff_eq_zero_of_lt (by omega)
          simp [hr, hzero]
      have hcoeff_mul : ∀ m r : ℕ,
          ((Polynomial.X + 2) * P m).coeff r =
            (if r = 0 then 0 else (P m).coeff (r - 1)) + 2 * (P m).coeff r := fun m r ↦ by
        rw [add_mul, Polynomial.coeff_add,
          show (2 : Polynomial ℤ) = Polynomial.C 2 by rfl, Polynomial.coeff_C_mul]
        rcases r with _ | r
        · simp
        · simp [Polynomial.coeff_X_mul]
      rw [Polynomial.coeff_sub, hcoeff_mul, hcoeff (k + 1), hcoeff (k + 1), hcoeff k,
        hcoeff (k + 2)]
      rcases d with _ | d
      · simp [waveTriangleCoeff_zero_right]
        ring
      · have hrec := congrArg (Nat.cast : ℕ → ℤ) (waveTriangleCoeff_rec k d)
        push_cast at hrec
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        linarith

/-- Wave Equation Triangle matrix formula (`fig:AppC2`): for `G = 2 • 1 + L`, the `k`-step
propagator polynomial expands in powers of `L` with coefficients `waveTriangleCoeff k j`. -/
theorem secondOrderPropOp_two_smul_one_add {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (L : Matrix ι ι R) (k : ℕ) :
    secondOrderPropOp (2 • (1 : Matrix ι ι R) + L) (k : ℤ) =
      ∑ j ∈ Finset.range (k + 1), (waveTriangleCoeff k j : ℤ) • L ^ j := by
  have hcomp : secondOrderPropOp (2 • (1 : Matrix ι ι R) + L) (k : ℤ) =
      Polynomial.aeval L ((Polynomial.Chebyshev.S ℤ (k : ℤ)).comp (Polynomial.X + 2)) := by
    rw [secondOrderPropOp_def, Polynomial.aeval_comp]
    have hae : Polynomial.aeval L (Polynomial.X + 2 : Polynomial ℤ) =
        2 • (1 : Matrix ι ι R) + L := by
      simp [two_smul, map_ofNat, add_comm]
      norm_num
    rw [hae]
  rw [hcomp, chebyshevS_comp_X_add_two, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, eq_intCast, Algebra.smul_def]
  simp

/-- Wave Equation Triangle expansion of a second-order wave trajectory (`fig:AppC2`) with
`G = 2 • 1 + L` and initial states `(p₀, p₁)` at `t = 0, 1`. -/
theorem traj_succ_eq_waveTriangle {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    {L : Matrix ι ι R} {p : ℕ → ι → R}
    (hp : IsSecondOrderWaveTraj (2 • (1 : Matrix ι ι R) + L) p) (k : ℕ) :
    p (k + 1) =
      (∑ j ∈ Finset.range (k + 1), (waveTriangleCoeff k j : ℤ) • (L ^ j *ᵥ p 1)) -
        if k = 0 then 0
        else ∑ j ∈ Finset.range k, (waveTriangleCoeff (k - 1) j : ℤ) • (L ^ j *ᵥ p 0) := by
  have hbase := traj_add_add_one_eq_secondOrderPropOp hp 0 k
  rw [zero_add, secondOrderPropOp_two_smul_one_add] at hbase
  rw [hbase]
  have h1 : (∑ j ∈ Finset.range (k + 1), (waveTriangleCoeff k j : ℤ) • L ^ j) *ᵥ p 1 =
      ∑ j ∈ Finset.range (k + 1), (waveTriangleCoeff k j : ℤ) • (L ^ j *ᵥ p 1) := by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun j _ ↦ Matrix.smul_mulVec _ _ _
  rw [h1]
  cases k with
  | zero => simp
  | succ k =>
    have hcast : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
    rw [hcast, secondOrderPropOp_two_smul_one_add]
    have h0 : (∑ j ∈ Finset.range (k + 1), (waveTriangleCoeff k j : ℤ) • L ^ j) *ᵥ p 0 =
        ∑ j ∈ Finset.range (k + 1), (waveTriangleCoeff k j : ℤ) • (L ^ j *ᵥ p 0) := by
      rw [Matrix.sum_mulVec]
      exact Finset.sum_congr rfl fun j _ ↦ Matrix.smul_mulVec _ _ _
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    congr 1

end WaveTriangle

end Papers.arxiv_2406_05154
