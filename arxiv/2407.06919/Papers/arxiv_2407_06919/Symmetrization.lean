module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maren Hantke, Siegfried Müller, Aleksey
   Sikstel, Ferdinand Thein, "A survey on isothermal and isentropic Baer-Nunziato-type models",
   arXiv:2407.06919 (v1), https://arxiv.org/abs/2407.06919v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06919.Eigenstructure
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetrization of Barotropic Baer–Nunziato Transport Matrices

Formalizes the symmetrization theorem of Hantke, Müller, Sikstel, and Thein (`arXiv:2407.06919v1`)
under standard Lean axioms.

## Main declarations and source correspondence

* Phasic symmetrizer $\mathbf{P}_{k,n}$: `phasicFrameMatrix`, `phasicSymmetrizerDiag`,
  `phasicSymmetrizer`, `phasicSymmetrizer_eq_leftTranspose_mul_left`, `phasicSymmetrizer_isSymm`,
  `phasicSymmetrizer_posDef`, `phasicSymmetrizer_mul_rightEigenvectorMatrix`,
  `phasicSymmetrizer_mul_phasicBlockB_isSymm`.
* Coupling blocks $\mathbf{P}_{k,\alpha,n}$: `phasicWaveSpeed`, `phasicLeftCouplingBlock`,
  `couplingSymmetrizerBlock`, `couplingSymmetrizerBlock_inl`, `couplingSymmetrizerBlock_inr`,
  `couplingSymmetrizerBlock_drift_zero`, `couplingSymmetrizerBlock_eq_paper_formula`,
  `phasicBlockB_transpose_mul_couplingSymmetrizerBlock`,
  `couplingSymmetrizerBlock_transpose_mul_couplingBlockA_isSymm`.
* Full symmetrizer $\mathbf{P}_n$ and : `frobeniusNormSq`,
  `transportSymmetrizer`, `transportSymmetrizer_isSymm`,
  `transportSymmetrizer_mul_transportMatrix_isSymm`, `transportSymmetrizer_quadForm_eq`,
  `transportSymmetrizer_posDef`, `symmetrization_transportMatrix_of_acousticShift_ne_zero`,
  `symmetrization_transportMatrix`, `table3LeftPrim_symmetrization_witness`,
  `zeroDrift_symmetrization_witness`.

## Proof notes

* Defining $\mathbf{P}_{k,\alpha,n} = \mathbf{L}_{k,n}^T \mathbf{L}_{I,n}^k$ extends smoothly
  across $\delta_k^n = 0$ (where tangential modes of $\mathbf{\Lambda}_{k,n} - V_{I,n}\mathbf{I}$
  and $\mathbf{L}_{k,n} \mathbf{A}_{k,n}$ vanish together for $d \ge 2$) and agrees with the
  inverse-diagonal formula of  whenever $\delta_k^n \ne 0$.
* In , `transportSymmetrizer_quadForm_eq` sums the squared
  volume-fraction terms over all $k \in \mathrm{Fin}\,K$ (matching $(K P_{\alpha,n})\mathbf{I}$),
  and factoring $\mathbf{Q}_k = \mathbf{L}_{k,n}^T (P_{\alpha,n}\mathbf{I} -
  \mathbf{L}_{I,n}^k (\mathbf{L}_{I,n}^k)^T) \mathbf{L}_{k,n}$ yields positive definiteness for
  $P_{\alpha,n} > \max_k \|\mathbf{L}_{I,n}^k\|_F^2$.
-/

public section
noncomputable section
open Filter Matrix Set Topology
namespace Papers.arxiv_2407_06919

private theorem dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {y : ι → ℝ} (hy : y ≠ 0) :
    0 < y ⬝ᵥ y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (y j))
    ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩

section PhasicSymmetrizer

variable {d : ℕ} (n : EuclideanSpace ℝ (Fin d))
  (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (ρ c : ℝ)

/-- Frame matrix $\mathbf{T}_n = (\mathbf{n}, \mathbf{t}_1, \ldots, \mathbf{t}_{d-1})$ with normal
column $\mathbf{n}$ and tangent columns $\mathbf{t}_i$. -/
def phasicFrameMatrix : Matrix (Fin d) (Unit ⊕ Fin (d - 1)) ℝ :=
  Matrix.of fun j u ↦ match u with | Sum.inl () => n j | Sum.inr i => t i j

theorem phasicFrameMatrix_def : phasicFrameMatrix n t =
    Matrix.of fun j u ↦ match u with | Sum.inl () => n j | Sum.inr i => t i j := by rfl

@[simp, grind =] theorem phasicFrameMatrix_inl (j : Fin d) :
    phasicFrameMatrix n t j (Sum.inl ()) = n j := by rfl

@[simp, grind =] theorem phasicFrameMatrix_inr (j : Fin d) (i : Fin (d - 1)) :
    phasicFrameMatrix n t j (Sum.inr i) = t i j := by rfl

/-- Diagonal weight matrix $\mathbf{D}_{k,n} = \mathrm{diag}(\rho_k^2 / (2 c_k^2), 1, \ldots, 1)$
entering the velocity block of the single-phase symmetrizer. -/
def phasicSymmetrizerDiag {d : ℕ} (ρ c : ℝ) :
    Matrix (Unit ⊕ Fin (d - 1)) (Unit ⊕ Fin (d - 1)) ℝ :=
  Matrix.diagonal fun | Sum.inl () => ρ ^ 2 / (2 * c ^ 2) | Sum.inr _ => 1

theorem phasicSymmetrizerDiag_def {d : ℕ} (ρ c : ℝ) : phasicSymmetrizerDiag (d := d) ρ c =
    Matrix.diagonal fun | Sum.inl () => ρ ^ 2 / (2 * c ^ 2) | Sum.inr _ => 1 := by rfl

/-- Single-phase symmetrizer $\mathbf{P}_{k,n} = \mathbf{T}_n \mathbf{D}_{k,n} \mathbf{T}_n^T
\oplus [1 / (2 c_k^4)] \in \mathbb{R}^{(d+1)\times(d+1)}$. -/
def phasicSymmetrizer : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ :=
  Matrix.fromBlocks (phasicFrameMatrix n t * phasicSymmetrizerDiag ρ c * (phasicFrameMatrix n t)ᵀ)
    0 0 (Matrix.of fun _ _ ↦ 1 / (2 * c ^ 4))

theorem phasicSymmetrizer_def : phasicSymmetrizer n t ρ c =
    Matrix.fromBlocks (phasicFrameMatrix n t * phasicSymmetrizerDiag ρ c *
      (phasicFrameMatrix n t)ᵀ) 0 0 (Matrix.of fun _ _ ↦ 1 / (2 * c ^ 4)) := by rfl

@[simp, grind =] theorem phasicSymmetrizer_inl_inl (j₁ j₂ : Fin d) :
    phasicSymmetrizer n t ρ c (Sum.inl j₁) (Sum.inl j₂) =
      ρ ^ 2 / (2 * c ^ 2) * n j₁ * n j₂ + ∑ i : Fin (d - 1), t i j₁ * t i j₂ := by
  rw [phasicSymmetrizer_def, Matrix.fromBlocks_apply₁₁, phasicSymmetrizerDiag_def,
    Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), PUnit.default_eq_unit]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, phasicFrameMatrix_inl,
    phasicFrameMatrix_inr, mul_one]; ring

@[simp, grind =] theorem phasicSymmetrizer_inl_inr (j : Fin d) :
    phasicSymmetrizer n t ρ c (Sum.inl j) (Sum.inr ()) = 0 := by rfl

@[simp, grind =] theorem phasicSymmetrizer_inr_inl (j : Fin d) :
    phasicSymmetrizer n t ρ c (Sum.inr ()) (Sum.inl j) = 0 := by rfl

@[simp, grind =] theorem phasicSymmetrizer_inr_inr :
    phasicSymmetrizer n t ρ c (Sum.inr ()) (Sum.inr ()) = 1 / (2 * c ^ 4) := by rfl

/-- Gram-matrix factorization $\mathbf{P}_{k,n} = \mathbf{L}_{k,n}^T \mathbf{L}_{k,n}$. -/
theorem phasicSymmetrizer_eq_leftTranspose_mul_left : phasicSymmetrizer n t ρ c =
    (phasicLeftEigenvectorMatrix n t ρ c)ᵀ * phasicLeftEigenvectorMatrix n t ρ c := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
    Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), PUnit.default_eq_unit,
    phasicLeftEigenvectorMatrix_def]
  rcases x with j₁ | u₁ <;> rcases y with j₂ | u₂
  · simp only [phasicSymmetrizer_inl_inl, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hc : c = 0
    · subst hc; simp
    · field_simp [hc]; ring
  · cases u₂; simp only [phasicSymmetrizer_inl_inr, Matrix.transpose_apply, Matrix.of_apply,
      mul_zero, Finset.sum_const_zero, zero_add]; ring
  · cases u₁; simp only [phasicSymmetrizer_inr_inl, Matrix.transpose_apply, Matrix.of_apply,
      zero_mul, Finset.sum_const_zero, zero_add]; ring
  · cases u₁; cases u₂; simp only [phasicSymmetrizer_inr_inr, Matrix.transpose_apply,
      Matrix.of_apply, mul_zero, Finset.sum_const_zero, zero_add]
    by_cases hc : c = 0
    · subst hc; simp
    · field_simp [hc]; ring

/-- Dual single-phase biorthonormality $\mathbf{R}_{k,n} \mathbf{L}_{k,n} = \mathbf{I}$. -/
theorem phasicRightEigenvectorMatrix_mul_phasicLeftEigenvectorMatrix
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hρ : ρ ≠ 0) (hc : c ≠ 0) :
    phasicRightEigenvectorMatrix n t ρ c * phasicLeftEigenvectorMatrix n t ρ c =
      (1 : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ) :=
  (Matrix.mul_eq_one_comm_of_equiv (phaseWaveEquiv (pos_of_unit_normal hn))).mp
    (phasicLeftEigenvectorMatrix_mul_phasicRightEigenvectorMatrix n t ρ c hn ht_n ht_orth hρ hc)

/-- Symmetry of the single-phase symmetrizer $\mathbf{P}_{k,n}$. -/
theorem phasicSymmetrizer_isSymm : (phasicSymmetrizer n t ρ c).IsSymm := by
  rw [phasicSymmetrizer_eq_leftTranspose_mul_left, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Positive definiteness of the single-phase symmetrizer $\mathbf{P}_{k,n}$. -/
theorem phasicSymmetrizer_posDef (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0)
    (ht_orth : Orthonormal ℝ t) (hρ : ρ ≠ 0) (hc : c ≠ 0) :
    (phasicSymmetrizer n t ρ c).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact phasicSymmetrizer_isSymm n t ρ c) fun x hx ↦ ?_
  have hRL := phasicRightEigenvectorMatrix_mul_phasicLeftEigenvectorMatrix n t ρ c
    hn ht_n ht_orth hρ hc
  have hLx : phasicLeftEigenvectorMatrix n t ρ c *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    rw [← Matrix.one_mulVec x, ← hRL, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  rw [star_trivial, phasicSymmetrizer_eq_leftTranspose_mul_left, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact dotProduct_self_pos_of_ne_zero hLx

/-- Eigenvector compatibility $\mathbf{P}_{k,n} \mathbf{R}_{k,n} = \mathbf{L}_{k,n}^T$. -/
theorem phasicSymmetrizer_mul_rightEigenvectorMatrix
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hρ : ρ ≠ 0) (hc : c ≠ 0) :
    phasicSymmetrizer n t ρ c * phasicRightEigenvectorMatrix n t ρ c =
      (phasicLeftEigenvectorMatrix n t ρ c)ᵀ := by
  rw [phasicSymmetrizer_eq_leftTranspose_mul_left, Matrix.mul_assoc,
    phasicLeftEigenvectorMatrix_mul_phasicRightEigenvectorMatrix n t ρ c hn ht_n ht_orth hρ hc,
    Matrix.mul_one]

/-- Single-phase characteristic wave speeds $v_n - c$, $v_n$, $v_n + c$ on `PhaseWaveIdx d`. -/
def phasicWaveSpeed {d : ℕ} (v n : EuclideanSpace ℝ (Fin d)) (c : ℝ) : PhaseWaveIdx d → ℝ
  | Sum.inl () => phasicNormalVel v n - c
  | Sum.inr (Sum.inl _) => phasicNormalVel v n
  | Sum.inr (Sum.inr ()) => phasicNormalVel v n + c

theorem phasicWaveSpeed_def {d : ℕ} (v n : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    phasicWaveSpeed v n c = fun
      | Sum.inl () => phasicNormalVel v n - c
      | Sum.inr (Sum.inl _) => phasicNormalVel v n
      | Sum.inr (Sum.inr ()) => phasicNormalVel v n + c := by rfl

@[simp, grind =] theorem phasicWaveSpeed_inl {d : ℕ} (v n : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    phasicWaveSpeed v n c (Sum.inl ()) = phasicNormalVel v n - c := by rfl

@[simp, grind =] theorem phasicWaveSpeed_inr_inl {d : ℕ} (v n : EuclideanSpace ℝ (Fin d))
    (c : ℝ) (i : Fin (d - 1)) :
    phasicWaveSpeed v n c (Sum.inr (Sum.inl i)) = phasicNormalVel v n := by rfl

@[simp, grind =] theorem phasicWaveSpeed_inr_inr {d : ℕ} (v n : EuclideanSpace ℝ (Fin d))
    (c : ℝ) : phasicWaveSpeed v n c (Sum.inr (Sum.inr ())) = phasicNormalVel v n + c := by rfl

/-- Left-eigenvector relation $\mathbf{L}_{k,n} \mathbf{B}_{k,n} = \mathbf{\Lambda}_{k,n}
\mathbf{L}_{k,n}$ for a single phase. -/
theorem phasicLeftEigenvectorMatrix_mul_phasicBlockB (v : EuclideanSpace ℝ (Fin d))
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hρ : ρ ≠ 0) (hc : c ≠ 0) :
    phasicLeftEigenvectorMatrix n t ρ c * phasicBlockB v n ρ c =
      Matrix.diagonal (phasicWaveSpeed v n c) * phasicLeftEigenvectorMatrix n t ρ c := by
  have hdiag := phasicLeftEigenvectorMatrix_mul_phasicBlockB_mul_phasicRightEigenvectorMatrix
    v n t ρ c hn ht_n ht_orth hρ hc
  have hRL := phasicRightEigenvectorMatrix_mul_phasicLeftEigenvectorMatrix n t ρ c
    hn ht_n ht_orth hρ hc
  calc phasicLeftEigenvectorMatrix n t ρ c * phasicBlockB v n ρ c
    _ = (phasicLeftEigenvectorMatrix n t ρ c * phasicBlockB v n ρ c *
          phasicRightEigenvectorMatrix n t ρ c) * phasicLeftEigenvectorMatrix n t ρ c := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hRL, Matrix.mul_one]
    _ = Matrix.diagonal (phasicWaveSpeed v n c) * phasicLeftEigenvectorMatrix n t ρ c := by
        rw [hdiag]; rfl

/-- Symmetry of the symmetrized phasic transport block $\mathbf{P}_{k,n} \mathbf{B}_{k,n}$. -/
theorem phasicSymmetrizer_mul_phasicBlockB_isSymm (v : EuclideanSpace ℝ (Fin d))
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hρ : ρ ≠ 0) (hc : c ≠ 0) : (phasicSymmetrizer n t ρ c * phasicBlockB v n ρ c).IsSymm := by
  rw [phasicSymmetrizer_eq_leftTranspose_mul_left, Matrix.mul_assoc,
    phasicLeftEigenvectorMatrix_mul_phasicBlockB n t ρ c v hn ht_n ht_orth hρ hc,
    Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

end PhasicSymmetrizer

section CouplingSymmetrizerBlock

variable {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
  (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
  (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)

/-- Volume-fraction coupling block $\mathbf{L}_{I,n}^k \in \mathbb{R}^{(d+1)\times(K-1)}$
consisting of the volume-fraction entries of the left eigenvectors for phase $k$. -/
def phasicLeftCouplingBlock (k : Fin K) : Matrix (PhaseWaveIdx d) (Fin (K - 1)) ℝ :=
  Matrix.of fun w l ↦ match w with
    | Sum.inl () => leftAcousticVec n v VI α ρ p c P k (-1) (Sum.inl l)
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr ()) => leftAcousticVec n v VI α ρ p c P k 1 (Sum.inl l)

theorem phasicLeftCouplingBlock_def (k : Fin K) :
    phasicLeftCouplingBlock n v VI α ρ p c P k = Matrix.of fun w l ↦ match w with
      | Sum.inl () => leftAcousticVec n v VI α ρ p c P k (-1) (Sum.inl l)
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr ()) => leftAcousticVec n v VI α ρ p c P k 1 (Sum.inl l) := by rfl

@[simp, grind =] theorem phasicLeftCouplingBlock_inl (k : Fin K) (l : Fin (K - 1)) :
    phasicLeftCouplingBlock n v VI α ρ p c P k (Sum.inl ()) l =
      leftAcousticVec n v VI α ρ p c P k (-1) (Sum.inl l) := by rfl

@[simp, grind =] theorem phasicLeftCouplingBlock_inr_inl (k : Fin K) (i : Fin (d - 1))
    (l : Fin (K - 1)) :
    phasicLeftCouplingBlock n v VI α ρ p c P k (Sum.inr (Sum.inl i)) l = 0 := by rfl

@[simp, grind =] theorem phasicLeftCouplingBlock_inr_inr (k : Fin K) (l : Fin (K - 1)) :
    phasicLeftCouplingBlock n v VI α ρ p c P k (Sum.inr (Sum.inr ())) l =
      leftAcousticVec n v VI α ρ p c P k 1 (Sum.inl l) := by rfl

/-- Wave-shift coupling identity $(\mathbf{\Lambda}_{k,n} - V_{I,n}\mathbf{I})
\mathbf{L}_{I,n}^k = \mathbf{L}_{k,n} \mathbf{A}_{k,n}$, holding even when $\delta_k^n = 0$. -/
theorem diag_phasicWaveSpeed_sub_mul_phasicLeftCouplingBlock (k : Fin K)
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (hα : α k ≠ 0) (hc : c k ≠ 0)
    (hσ : acousticShift (v k) VI n (c k) ≠ 0) :
    (Matrix.diagonal (phasicWaveSpeed (v k) n (c k)) -
        interfacialNormalVel VI n • (1 : Matrix (PhaseWaveIdx d) (PhaseWaveIdx d) ℝ)) *
        phasicLeftCouplingBlock n v VI α ρ p c P k =
      phasicLeftEigenvectorMatrix n t (ρ k) (c k) * couplingBlockA n v VI α ρ p c P k := by
  have hdiag_sub : Matrix.diagonal (phasicWaveSpeed (v k) n (c k)) -
      interfacialNormalVel VI n • (1 : Matrix (PhaseWaveIdx d) (PhaseWaveIdx d) ℝ) =
      Matrix.diagonal (fun w ↦ phasicWaveSpeed (v k) n (c k) w - interfacialNormalVel VI n) := by
    ext w₁ w₂; by_cases h : w₁ = w₂ <;> simp [h]
  have hpair (a : ℝ) (l : Fin (K - 1)) :
      (∑ j : Fin d, 1 / (2 * c k ^ 2) * (a * n j) * (n j * betaCoeff α ρ p P k l)) =
        1 / (2 * c k ^ 2) * a * betaCoeff α ρ p P k l := by
    rw [Finset.sum_congr rfl fun j _ ↦ show 1 / (2 * c k ^ 2) * (a * n j) *
        (n j * betaCoeff α ρ p P k l) = ((1 / (2 * c k ^ 2) * a) * n j) *
        (betaCoeff α ρ p P k l * n j) by ring, sum_normal_pair hn]
  rw [hdiag_sub]; ext w l
  rw [Matrix.diagonal_mul, Matrix.mul_apply, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit), PUnit.default_eq_unit, phasicLeftEigenvectorMatrix_def]
  rcases w with u | i | u
  · cases u; simp only [phasicWaveSpeed_inl, phasicLeftCouplingBlock_inl, leftAcousticVec_inl,
      acousticCouplingCoeff_def, Matrix.of_apply, couplingBlockA_inl, couplingBlockA_inr]
    rw [hpair]; field_simp [hα, hc, hσ]; rw [acousticShift_def, driftVel_def]; ring
  · simp only [phasicWaveSpeed_inr_inl, phasicLeftCouplingBlock_inr_inl, mul_zero,
      Matrix.of_apply, couplingBlockA_inl, couplingBlockA_inr, zero_mul, add_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ show t i j * (n j * betaCoeff α ρ p P k l) =
        t i j * (betaCoeff α ρ p P k l * n j) by ring, sum_tangent_normal (ht_n i)]
  · cases u; simp only [phasicWaveSpeed_inr_inr, phasicLeftCouplingBlock_inr_inr,
      leftAcousticVec_inl, acousticCouplingCoeff_def, Matrix.of_apply, couplingBlockA_inl,
      couplingBlockA_inr]
    rw [hpair]; field_simp [hα, hc, hσ]; rw [acousticShift_def, driftVel_def]; ring

/-- Off-diagonal coupling block $\mathbf{P}_{k,\alpha,n} = \mathbf{L}_{k,n}^T \mathbf{L}_{I,n}^k
\in \mathbb{R}^{(d+1)\times(K-1)}$ of the full block symmetrizer. -/
def couplingSymmetrizerBlock (k : Fin K) : Matrix (Fin d ⊕ Unit) (Fin (K - 1)) ℝ :=
  (phasicLeftEigenvectorMatrix n t (ρ k) (c k))ᵀ * phasicLeftCouplingBlock n v VI α ρ p c P k

theorem couplingSymmetrizerBlock_def (k : Fin K) : couplingSymmetrizerBlock n t v VI α ρ p c P k =
    (phasicLeftEigenvectorMatrix n t (ρ k) (c k))ᵀ *
      phasicLeftCouplingBlock n v VI α ρ p c P k := by rfl

private theorem couplingSymmetrizerBlock_apply (k : Fin K) (x : Fin d ⊕ Unit) (l : Fin (K - 1)) :
    couplingSymmetrizerBlock n t v VI α ρ p c P k x l =
      phasicLeftEigenvectorMatrix n t (ρ k) (c k) (Sum.inl ()) x *
        leftAcousticVec n v VI α ρ p c P k (-1) (Sum.inl l) +
      phasicLeftEigenvectorMatrix n t (ρ k) (c k) (Sum.inr (Sum.inr ())) x *
        leftAcousticVec n v VI α ρ p c P k 1 (Sum.inl l) := by
  rw [couplingSymmetrizerBlock_def, Matrix.mul_apply, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit), Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit),
    PUnit.default_eq_unit]
  simp only [Matrix.transpose_apply, phasicLeftCouplingBlock_inl, phasicLeftCouplingBlock_inr_inl,
    phasicLeftCouplingBlock_inr_inr, mul_zero, Finset.sum_const_zero, zero_add]

/-- Closed-form velocity entry of `couplingSymmetrizerBlock`, independent of `t` and smooth across
$\delta_k^n = 0$. -/
theorem couplingSymmetrizerBlock_inl (k : Fin K) (j : Fin d) (l : Fin (K - 1))
    (hα : α k ≠ 0) (hc : c k ≠ 0) (hσ : acousticShift (v k) VI n (c k) ≠ 0) :
    couplingSymmetrizerBlock n t v VI α ρ p c P k (Sum.inl j) l =
      ρ k ^ 2 * driftVel (v k) VI n * (α k * betaCoeff α ρ p P k l - gammaCoeff c k l) /
        (2 * c k ^ 2 * α k * acousticShift (v k) VI n (c k)) * n j := by
  rw [couplingSymmetrizerBlock_apply, phasicLeftEigenvectorMatrix_def]
  simp only [Matrix.of_apply, leftAcousticVec_inl, acousticCouplingCoeff_def]
  field_simp [hα, hc, hσ]; ring

/-- Closed-form pressure entry of `couplingSymmetrizerBlock`, independent of `t` and smooth across
$\delta_k^n = 0$. -/
theorem couplingSymmetrizerBlock_inr (k : Fin K) (l : Fin (K - 1))
    (hα : α k ≠ 0) (hc : c k ≠ 0) (hσ : acousticShift (v k) VI n (c k) ≠ 0) :
    couplingSymmetrizerBlock n t v VI α ρ p c P k (Sum.inr ()) l =
      ρ k * (driftVel (v k) VI n ^ 2 * gammaCoeff c k l -
          α k * c k ^ 2 * betaCoeff α ρ p P k l) /
        (2 * c k ^ 4 * α k * acousticShift (v k) VI n (c k)) := by
  rw [couplingSymmetrizerBlock_apply, phasicLeftEigenvectorMatrix_def]
  simp only [Matrix.of_apply, leftAcousticVec_inl, acousticCouplingCoeff_def]
  field_simp [hα, hc, hσ]; ring

/-- Specialization of `couplingSymmetrizerBlock` at vanishing drift velocity $\delta_k^n = 0$. -/
theorem couplingSymmetrizerBlock_drift_zero (k : Fin K)
    (hα : α k ≠ 0) (hc : c k ≠ 0) (hδ : driftVel (v k) VI n = 0) :
    couplingSymmetrizerBlock n t v VI α ρ p c P k = Matrix.of fun
      | Sum.inl _, _ => 0
      | Sum.inr (), l => ρ k * betaCoeff α ρ p P k l / (2 * c k ^ 4) := by
  have hσ_eq : acousticShift (v k) VI n (c k) = -(c k ^ 2) := by rw [acousticShift_def, hδ]; ring
  have hσ : acousticShift (v k) VI n (c k) ≠ 0 := hσ_eq ▸ neg_ne_zero.2 (pow_ne_zero 2 hc)
  ext x l; rcases x with j | u
  · rw [couplingSymmetrizerBlock_inl n t v VI α ρ p c P k j l hα hc hσ, hδ]; simp
  · cases u; rw [couplingSymmetrizerBlock_inr n t v VI α ρ p c P k l hα hc hσ, hδ, hσ_eq]
    simp only [Matrix.of_apply]; field_simp [hα, hc]; ring

/-- Agreement of `couplingSymmetrizerBlock` with
$\mathbf{L}_{k,n}^T (\mathbf{\Lambda}_{k,n} - V_{I,n}\mathbf{I})^{-1}
\mathbf{R}_{k,n}^T \mathbf{P}_{k,n} \mathbf{A}_{k,n}$ whenever $\delta_k^n \ne 0$. -/
theorem couplingSymmetrizerBlock_eq_paper_formula (k : Fin K)
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hα : α k ≠ 0) (hρ : ρ k ≠ 0) (hc : c k ≠ 0)
    (hσ : acousticShift (v k) VI n (c k) ≠ 0) (hδ : driftVel (v k) VI n ≠ 0) :
    couplingSymmetrizerBlock n t v VI α ρ p c P k =
      (phasicLeftEigenvectorMatrix n t (ρ k) (c k))ᵀ *
        (Matrix.diagonal (phasicWaveSpeed (v k) n (c k)) -
          interfacialNormalVel VI n • (1 : Matrix (PhaseWaveIdx d) (PhaseWaveIdx d) ℝ))⁻¹ *
        (phasicRightEigenvectorMatrix n t (ρ k) (c k))ᵀ *
        phasicSymmetrizer n t (ρ k) (c k) * couplingBlockA n v VI α ρ p c P k := by
  set L := phasicLeftEigenvectorMatrix n t (ρ k) (c k)
  set R := phasicRightEigenvectorMatrix n t (ρ k) (c k)
  set Pk := phasicSymmetrizer n t (ρ k) (c k)
  let g : PhaseWaveIdx d → ℝ :=
    fun w ↦ phasicWaveSpeed (v k) n (c k) w - interfacialNormalVel VI n
  set M : Matrix (PhaseWaveIdx d) (PhaseWaveIdx d) ℝ :=
    Matrix.diagonal (phasicWaveSpeed (v k) n (c k)) - interfacialNormalVel VI n • 1
  have hM_diag : M = Matrix.diagonal g := by ext w₁ w₂; by_cases h : w₁ = w₂ <;> simp [M, g, h]
  have hg_ne : ∀ w : PhaseWaveIdx d, g w ≠ 0 := by
    have hnr := (acousticShift_ne_zero_iff (v k) VI n (c k)).1 hσ
    rintro (u | i | u)
    · cases u; exact sub_ne_zero.2 hnr.2.symm
    · simp only [g, phasicWaveSpeed_inr_inl]; exact driftVel_def (v k) VI n ▸ hδ
    · cases u; exact sub_ne_zero.2 hnr.1.symm
  have hMinv : M⁻¹ = Matrix.diagonal (fun w ↦ (g w)⁻¹) := Matrix.inv_eq_right_inv <| by
    rw [hM_diag, Matrix.diagonal_mul_diagonal]; ext w₁ w₂
    by_cases h : w₁ = w₂
    · subst h; simp [mul_inv_cancel₀ (hg_ne w₁)]
    · simp [h]
  have hMinvM : M⁻¹ * M = 1 := by
    rw [hMinv, hM_diag, Matrix.diagonal_mul_diagonal]; ext w₁ w₂
    by_cases h : w₁ = w₂
    · subst h; simp [inv_mul_cancel₀ (hg_ne w₁)]
    · simp [h]
  have hRtP : Rᵀ * Pk = L := by
    rw [← Matrix.transpose_transpose (Rᵀ * Pk), Matrix.transpose_mul, Matrix.transpose_transpose,
      (phasicSymmetrizer_isSymm n t (ρ k) (c k)).eq,
      phasicSymmetrizer_mul_rightEigenvectorMatrix n t (ρ k) (c k) hn ht_n ht_orth hρ hc,
      Matrix.transpose_transpose]
  have hMLI := diag_phasicWaveSpeed_sub_mul_phasicLeftCouplingBlock n t v VI α ρ p c P k
    hn ht_n hα hc hσ
  calc couplingSymmetrizerBlock n t v VI α ρ p c P k
    _ = Lᵀ * ((M⁻¹ * M) * phasicLeftCouplingBlock n v VI α ρ p c P k) := by
        rw [hMinvM, Matrix.one_mul]; rfl
    _ = Lᵀ * (M⁻¹ * ((Rᵀ * Pk) * couplingBlockA n v VI α ρ p c P k)) := by
        rw [Matrix.mul_assoc M⁻¹ M, hMLI, hRtP]
    _ = Lᵀ * M⁻¹ * Rᵀ * Pk * couplingBlockA n v VI α ρ p c P k := by simp only [Matrix.mul_assoc]

/-- Off-diagonal block symmetry equation $\mathbf{B}_{k,n}^T \mathbf{P}_{k,\alpha,n} =
V_{I,n} \mathbf{P}_{k,\alpha,n} + \mathbf{P}_{k,n} \mathbf{A}_{k,n}$. -/
theorem phasicBlockB_transpose_mul_couplingSymmetrizerBlock (k : Fin K)
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hα : α k ≠ 0) (hρ : ρ k ≠ 0) (hc : c k ≠ 0) (hσ : acousticShift (v k) VI n (c k) ≠ 0) :
    (phasicBlockB (v k) n (ρ k) (c k))ᵀ * couplingSymmetrizerBlock n t v VI α ρ p c P k =
      interfacialNormalVel VI n • couplingSymmetrizerBlock n t v VI α ρ p c P k +
        phasicSymmetrizer n t (ρ k) (c k) * couplingBlockA n v VI α ρ p c P k := by
  set L := phasicLeftEigenvectorMatrix n t (ρ k) (c k)
  set Λ := Matrix.diagonal (phasicWaveSpeed (v k) n (c k))
  set LI := phasicLeftCouplingBlock n v VI α ρ p c P k
  have hBtLt : (phasicBlockB (v k) n (ρ k) (c k))ᵀ * Lᵀ = Lᵀ * Λ := by
    rw [← Matrix.transpose_mul, phasicLeftEigenvectorMatrix_mul_phasicBlockB n t (ρ k) (c k) (v k)
      hn ht_n ht_orth hρ hc, Matrix.transpose_mul, Matrix.diagonal_transpose]
  have hΛLI :
      Λ * LI = interfacialNormalVel VI n • LI + L * couplingBlockA n v VI α ρ p c P k := by
    have hsub := diag_phasicWaveSpeed_sub_mul_phasicLeftCouplingBlock n t v VI α ρ p c P k
      hn ht_n hα hc hσ
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hsub
    exact eq_add_of_sub_eq' hsub
  rw [couplingSymmetrizerBlock_def, phasicSymmetrizer_eq_leftTranspose_mul_left,
    ← Matrix.mul_assoc, hBtLt, Matrix.mul_assoc, hΛLI, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_assoc]

/-- Symmetry of the $(0, 0)$ coupling product $\mathbf{P}_{k,\alpha,n}^T \mathbf{A}_{k,n}$. -/
theorem couplingSymmetrizerBlock_transpose_mul_couplingBlockA_isSymm (k : Fin K)
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0)
    (hα : α k ≠ 0) (hc : c k ≠ 0) (hσ : acousticShift (v k) VI n (c k) ≠ 0) :
    ((couplingSymmetrizerBlock n t v VI α ρ p c P k)ᵀ *
      couplingBlockA n v VI α ρ p c P k).IsSymm := by
  set M : Matrix (PhaseWaveIdx d) (PhaseWaveIdx d) ℝ :=
    Matrix.diagonal (phasicWaveSpeed (v k) n (c k)) - interfacialNormalVel VI n • 1
  have hMsym : Mᵀ = M := by
    simp [M, Matrix.transpose_sub, Matrix.diagonal_transpose, Matrix.transpose_smul,
      Matrix.transpose_one]
  have hMLI := diag_phasicWaveSpeed_sub_mul_phasicLeftCouplingBlock n t v VI α ρ p c P k
    hn ht_n hα hc hσ
  rw [couplingSymmetrizerBlock_def, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← hMLI, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hMsym, Matrix.mul_assoc]

end CouplingSymmetrizerBlock

section FullSymmetrizer

/-- Squared Frobenius norm $\|M\|_F^2 = \sum_{i,j} M_{i,j}^2$ of a real matrix. -/
def frobeniusNormSq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) : ℝ :=
  ∑ i : m, ∑ j : n, M i j ^ 2

theorem frobeniusNormSq_def {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    frobeniusNormSq M = ∑ i : m, ∑ j : n, M i j ^ 2 := by rfl

/-- Nonnegativity of `frobeniusNormSq`. -/
theorem frobeniusNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    0 ≤ frobeniusNormSq M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem dotProduct_transpose_mulVec_le_frobeniusNormSq {m n : Type*} [Fintype m]
    [Fintype n] (M : Matrix m n ℝ) (y : m → ℝ) :
    (Mᵀ *ᵥ y) ⬝ᵥ (Mᵀ *ᵥ y) ≤ frobeniusNormSq M * (y ⬝ᵥ y) := by
  have hsum : (∑ j : n, ((Mᵀ *ᵥ y) j) ^ 2) ≤ ∑ j : n, (∑ i : m, M i j ^ 2) * (∑ i : m, y i ^ 2) :=
    Finset.sum_le_sum fun j _ ↦ by
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : m ↦ M i j) y
  calc (Mᵀ *ᵥ y) ⬝ᵥ (Mᵀ *ᵥ y) = ∑ j : n, ((Mᵀ *ᵥ y) j) ^ 2 := by simp only [dotProduct, sq]
    _ ≤ (∑ j : n, ∑ i : m, M i j ^ 2) * (∑ i : m, y i ^ 2) := by simpa [Finset.sum_mul] using hsum
    _ = frobeniusNormSq M * (y ⬝ᵥ y) := by
        rw [frobeniusNormSq_def, Finset.sum_comm]; simp only [dotProduct, sq]

variable {K d : ℕ} (n : EuclideanSpace ℝ (Fin d))
  (t : Fin (d - 1) → EuclideanSpace ℝ (Fin d)) (v : Fin K → EuclideanSpace ℝ (Fin d))
  (VI : EuclideanSpace ℝ (Fin d)) (α ρ p c : Fin K → ℝ) (P : Fin K → Fin K → ℝ)

/-- Full coupled block symmetrizer $\mathbf{P}_n$ for `transportMatrix`, with $(0,0)$-block
$(K P_{\alpha,n}) \mathbf{I}_{K-1}$, coupling blocks $\mathbf{P}_{k,\alpha,n}$, and phasic
diagonal blocks $\mathbf{P}_{k,n}$. -/
def transportSymmetrizer (Pα : ℝ) : Matrix (TransportIdx K d) (TransportIdx K d) ℝ :=
  Matrix.fromBlocks (((K : ℝ) * Pα) • (1 : Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ))
    (Matrix.of fun l ⟨k, x⟩ ↦ couplingSymmetrizerBlock n t v VI α ρ p c P k x l)
    (Matrix.of fun ⟨k, x⟩ l ↦ couplingSymmetrizerBlock n t v VI α ρ p c P k x l)
    (Matrix.of fun ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ ↦
      if k₁ = k₂ then phasicSymmetrizer n t (ρ k₁) (c k₁) x₁ x₂ else 0)

theorem transportSymmetrizer_def (Pα : ℝ) : transportSymmetrizer n t v VI α ρ p c P Pα =
    Matrix.fromBlocks (((K : ℝ) * Pα) • (1 : Matrix (Fin (K - 1)) (Fin (K - 1)) ℝ))
      (Matrix.of fun l ⟨k, x⟩ ↦ couplingSymmetrizerBlock n t v VI α ρ p c P k x l)
      (Matrix.of fun ⟨k, x⟩ l ↦ couplingSymmetrizerBlock n t v VI α ρ p c P k x l)
      (Matrix.of fun ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ ↦
        if k₁ = k₂ then phasicSymmetrizer n t (ρ k₁) (c k₁) x₁ x₂ else 0) := by rfl

@[simp, grind =] theorem transportSymmetrizer_inl_inl (Pα : ℝ) (l₁ l₂ : Fin (K - 1)) :
    transportSymmetrizer n t v VI α ρ p c P Pα (Sum.inl l₁) (Sum.inl l₂) =
      if l₁ = l₂ then (K : ℝ) * Pα else 0 := by
  rw [transportSymmetrizer_def, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]; split_ifs <;> simp

@[simp, grind =] theorem transportSymmetrizer_inl_inr (Pα : ℝ) (l : Fin (K - 1)) (k : Fin K)
    (x : Fin d ⊕ Unit) : transportSymmetrizer n t v VI α ρ p c P Pα (Sum.inl l) (Sum.inr ⟨k, x⟩) =
      couplingSymmetrizerBlock n t v VI α ρ p c P k x l := by rfl

@[simp, grind =] theorem transportSymmetrizer_inr_inl (Pα : ℝ) (k : Fin K) (x : Fin d ⊕ Unit)
    (l : Fin (K - 1)) : transportSymmetrizer n t v VI α ρ p c P Pα (Sum.inr ⟨k, x⟩) (Sum.inl l) =
      couplingSymmetrizerBlock n t v VI α ρ p c P k x l := by rfl

@[simp, grind =] theorem transportSymmetrizer_inr_inr (Pα : ℝ) (k₁ k₂ : Fin K)
    (x₁ x₂ : Fin d ⊕ Unit) :
    transportSymmetrizer n t v VI α ρ p c P Pα (Sum.inr ⟨k₁, x₁⟩) (Sum.inr ⟨k₂, x₂⟩) =
      if k₁ = k₂ then phasicSymmetrizer n t (ρ k₁) (c k₁) x₁ x₂ else 0 := by rfl

/-- Symmetry of the full coupled block symmetrizer $\mathbf{P}_n$ for every $P_{\alpha,n}$. -/
theorem transportSymmetrizer_isSymm (Pα : ℝ) :
    (transportSymmetrizer n t v VI α ρ p c P Pα).IsSymm := by
  refine Matrix.IsSymm.ext fun x y ↦ ?_
  rcases x with l₁ | ⟨k₁, x₁⟩ <;> rcases y with l₂ | ⟨k₂, x₂⟩
  · by_cases h : l₁ = l₂ <;> simp [h, Ne.symm]
  · simp
  · simp
  · by_cases hk : k₁ = k₂
    · subst hk; simp [(phasicSymmetrizer_isSymm n t (ρ k₁) (c k₁)).apply x₁ x₂]
    · simp [hk, Ne.symm hk]

/-- Symmetry of $\mathbf{P}_n \mathbf{B}_n$ under non-resonance for every $P_{\alpha,n}$. -/
theorem transportSymmetrizer_mul_transportMatrix_isSymm (Pα : ℝ)
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hα : ∀ k, α k ≠ 0) (hρ : ∀ k, ρ k ≠ 0) (hc : ∀ k, c k ≠ 0)
    (hσ : ∀ k, acousticShift (v k) VI n (c k) ≠ 0) :
    (transportSymmetrizer n t v VI α ρ p c P Pα *
      transportMatrix n v VI α ρ p c P).IsSymm := by
  rw [transportSymmetrizer_def, transportMatrix_def, Matrix.fromBlocks_multiply]
  refine Matrix.IsSymm.fromBlocks (Matrix.IsSymm.ext fun l₁ l₂ ↦ ?_) ?_
    (Matrix.IsSymm.ext fun ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ ↦ ?_)
  · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.of_apply, Fintype.sum_prod_type]; congr 1
    · by_cases h : l₁ = l₂ <;> [subst h; skip] <;> simp [*, Ne.symm]
    · exact Finset.sum_congr rfl fun k _ ↦ by
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using
          (couplingSymmetrizerBlock_transpose_mul_couplingBlockA_isSymm n t v VI α ρ p c P k
            hn ht_n (hα k) (hc k) (hσ k)).apply l₁ l₂
  · ext ⟨k, x⟩ l
    simp only [Matrix.mul_zero, zero_add, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply,
      Fintype.sum_prod_type]
    have h1 : (∑ m : Fin K, ∑ y : Fin d ⊕ Unit,
        couplingSymmetrizerBlock n t v VI α ρ p c P m y l *
          if m = k then phasicBlockB (v m) n (ρ m) (c m) y x else 0) =
        ((phasicBlockB (v k) n (ρ k) (c k))ᵀ *
          couplingSymmetrizerBlock n t v VI α ρ p c P k) x l := by
      rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hm]) (by simp)]
      exact Finset.sum_congr rfl fun y _ ↦ by simp [mul_comm]
    have h2 : (∑ m : Fin (K - 1), couplingSymmetrizerBlock n t v VI α ρ p c P k x m *
        (interfacialNormalVel VI n * if m = l then 1 else 0)) =
        interfacialNormalVel VI n * couplingSymmetrizerBlock n t v VI α ρ p c P k x l := by
      rw [Finset.sum_eq_single l (fun m _ hm ↦ by simp [hm]) (by simp)]; simp [mul_comm]
    have h3 : (∑ m : Fin K, ∑ y : Fin d ⊕ Unit, (if k = m then
          phasicSymmetrizer n t (ρ k) (c k) x y else 0) * couplingBlockA n v VI α ρ p c P m y l) =
        (phasicSymmetrizer n t (ρ k) (c k) * couplingBlockA n v VI α ρ p c P k) x l := by
      rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [Ne.symm hm]) (by simp)]
      simp [Matrix.mul_apply]
    rw [h1, h2, h3, phasicBlockB_transpose_mul_couplingSymmetrizerBlock n t v VI α ρ p c P k
      hn ht_n ht_orth (hα k) (hρ k) (hc k) (hσ k)]; rfl
  · simp only [Matrix.mul_zero, zero_add, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    by_cases hk : k₁ = k₂
    · subst hk
      have hterm (y₁ y₂ : Fin d ⊕ Unit) : (∑ m : Fin K, ∑ y : Fin d ⊕ Unit,
          (if k₁ = m then phasicSymmetrizer n t (ρ k₁) (c k₁) y₁ y else 0) *
            if m = k₁ then phasicBlockB (v m) n (ρ m) (c m) y y₂ else 0) =
          (phasicSymmetrizer n t (ρ k₁) (c k₁) * phasicBlockB (v k₁) n (ρ k₁) (c k₁)) y₁ y₂ := by
        rw [Finset.sum_eq_single k₁ (fun m _ hm ↦ by simp [hm]) (by simp)]
        simp [Matrix.mul_apply]
      rw [hterm x₂ x₁, hterm x₁ x₂]
      exact (phasicSymmetrizer_mul_phasicBlockB_isSymm n t (ρ k₁) (c k₁) (v k₁)
        hn ht_n ht_orth (hρ k₁) (hc k₁)).apply x₁ x₂
    · have hz (a b : Fin K) (u w : Fin d ⊕ Unit) (hab : a ≠ b) : (∑ m : Fin K, ∑ y : Fin d ⊕ Unit,
          (if a = m then phasicSymmetrizer n t (ρ a) (c a) u y else 0) *
            if m = b then phasicBlockB (v m) n (ρ m) (c m) y w else 0) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun y _ ↦ by
          by_cases hm : m = b <;> simp [hm, hab]
      rw [hz k₂ k₁ x₂ x₁ (Ne.symm hk), hz k₁ k₂ x₁ x₂ hk]

/-- Completing-the-square identity for the quadratic form of `transportSymmetrizer`, summing over
all $k \in \mathrm{Fin}\,K$ for any nonzero scalar weight $P_{\alpha,n}$. -/
theorem transportSymmetrizer_quadForm_eq {Pα : ℝ} (hPα : Pα ≠ 0) (a : TransportIdx K d → ℝ) :
    let Pk := fun k ↦ phasicSymmetrizer n t (ρ k) (c k)
    let Pkα := fun k ↦ couplingSymmetrizerBlock n t v VI α ρ p c P k
    a ⬝ᵥ (transportSymmetrizer n t v VI α ρ p c P Pα *ᵥ a) =
      (∑ k : Fin K, Pα * ∑ i : Fin (K - 1),
          (a (Sum.inl i) + ((Pkα k)ᵀ *ᵥ fun x ↦ a (Sum.inr (k, x))) i / Pα) ^ 2) +
        ∑ k : Fin K, Pα⁻¹ * ((fun x ↦ a (Sum.inr (k, x))) ⬝ᵥ
          ((Pα • Pk k - Pkα k * (Pkα k)ᵀ) *ᵥ fun x ↦ a (Sum.inr (k, x)))) := by
  intro Pk Pkα
  let aα : Fin (K - 1) → ℝ := fun i ↦ a (Sum.inl i)
  let ak : Fin K → (Fin d ⊕ Unit → ℝ) := fun k x ↦ a (Sum.inr (k, x))
  have hlhs : a ⬝ᵥ (transportSymmetrizer n t v VI α ρ p c P Pα *ᵥ a) =
      (K : ℝ) * Pα * (∑ i : Fin (K - 1), aα i ^ 2) +
        2 * (∑ k : Fin K, aα ⬝ᵥ ((Pkα k)ᵀ *ᵥ ak k)) + ∑ k : Fin K, ak k ⬝ᵥ (Pk k *ᵥ ak k) := by
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : (∑ l : Fin (K - 1), a (Sum.inl l) *
        (transportSymmetrizer n t v VI α ρ p c P Pα *ᵥ a) (Sum.inl l)) =
        (K : ℝ) * Pα * (∑ i : Fin (K - 1), aα i ^ 2) + ∑ k : Fin K, aα ⬝ᵥ ((Pkα k)ᵀ *ᵥ ak k) := by
      have hrow (l : Fin (K - 1)) : a (Sum.inl l) *
          (transportSymmetrizer n t v VI α ρ p c P Pα *ᵥ a) (Sum.inl l) =
          (K : ℝ) * Pα * aα l ^ 2 + ∑ k : Fin K, aα l * ((Pkα k)ᵀ *ᵥ ak k) l := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [transportSymmetrizer_inl_inl, transportSymmetrizer_inl_inr, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_add]
        rw [Finset.mul_sum]; congr 1; dsimp only [aα]; ring
      simp_rw [hrow]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]; rfl
    have h2 : (∑ k : Fin K, ∑ x : Fin d ⊕ Unit, a (Sum.inr (k, x)) *
        (transportSymmetrizer n t v VI α ρ p c P Pα *ᵥ a) (Sum.inr (k, x))) =
        (∑ k : Fin K, aα ⬝ᵥ ((Pkα k)ᵀ *ᵥ ak k)) + ∑ k : Fin K, ak k ⬝ᵥ (Pk k *ᵥ ak k) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrow (x : Fin d ⊕ Unit) : a (Sum.inr (k, x)) *
          (transportSymmetrizer n t v VI α ρ p c P Pα *ᵥ a) (Sum.inr (k, x)) =
          (∑ l : Fin (K - 1), aα l * (Pkα k x l * ak k x)) + ak k x * (Pk k *ᵥ ak k) x := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
        simp only [transportSymmetrizer_inr_inl, transportSymmetrizer_inr_inr]
        have hdiag : (∑ k' : Fin K, ∑ y : Fin d ⊕ Unit,
            (if k = k' then phasicSymmetrizer n t (ρ k) (c k) x y else 0) * a (Sum.inr (k', y))) =
            (Pk k *ᵥ ak k) x := by
          rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by simp [Ne.symm hk']) (by simp)]
          simp [Matrix.mulVec, dotProduct, Pk, ak]
        rw [hdiag, mul_add, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [aα, ak, Pkα]; ring
      simp_rw [hrow, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    rw [h1, h2]; ring
  have hrhs_k (k : Fin K) : Pα * (∑ i : Fin (K - 1), (aα i + ((Pkα k)ᵀ *ᵥ ak k) i / Pα) ^ 2) +
      Pα⁻¹ * (ak k ⬝ᵥ ((Pα • Pk k - Pkα k * (Pkα k)ᵀ) *ᵥ ak k)) =
      Pα * (∑ i : Fin (K - 1), aα i ^ 2) +
        2 * (aα ⬝ᵥ ((Pkα k)ᵀ *ᵥ ak k)) + ak k ⬝ᵥ (Pk k *ᵥ ak k) := by
    let u := (Pkα k)ᵀ *ᵥ ak k
    have hsq : Pα * (∑ i : Fin (K - 1), (aα i + u i / Pα) ^ 2) =
        Pα * (∑ i : Fin (K - 1), aα i ^ 2) + 2 * (aα ⬝ᵥ u) + Pα⁻¹ * (u ⬝ᵥ u) := by
      have hexp (i : Fin (K - 1)) : Pα * (aα i + u i / Pα) ^ 2 =
          Pα * aα i ^ 2 + 2 * (aα i * u i) + Pα⁻¹ * (u i * u i) := by field_simp [hPα]; ring
      rw [Finset.mul_sum]; simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have hQ : Pα⁻¹ * (ak k ⬝ᵥ ((Pα • Pk k - Pkα k * (Pkα k)ᵀ) *ᵥ ak k)) =
        ak k ⬝ᵥ (Pk k *ᵥ ak k) - Pα⁻¹ * (u ⬝ᵥ u) := by
      have huu : ak k ⬝ᵥ ((Pkα k * (Pkα k)ᵀ) *ᵥ ak k) = u ⬝ᵥ u := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        huu, mul_sub, inv_mul_cancel_left₀ hPα]
    rw [show Pα * (∑ i : Fin (K - 1), (aα i + ((Pkα k)ᵀ *ᵥ ak k) i / Pα) ^ 2) =
        Pα * (∑ i : Fin (K - 1), aα i ^ 2) + 2 * (aα ⬝ᵥ u) + Pα⁻¹ * (u ⬝ᵥ u) from hsq, hQ]; ring
  rw [hlhs, ← Finset.sum_add_distrib]
  change _ = ∑ k : Fin K, (Pα * (∑ i : Fin (K - 1), (aα i + ((Pkα k)ᵀ *ᵥ ak k) i / Pα) ^ 2) +
    Pα⁻¹ * (ak k ⬝ᵥ ((Pα • Pk k - Pkα k * (Pkα k)ᵀ) *ᵥ ak k)))
  simp_rw [hrhs_k, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]; ring

/-- Positive definiteness of `transportSymmetrizer` whenever $P_{\alpha,n} > 0$ strictly exceeds
$\|\mathbf{L}_{I,n}^k\|_F^2$ for every phase $k$. -/
theorem transportSymmetrizer_posDef (Pα : ℝ)
    (hn : ‖n‖ = 1) (ht_n : ∀ i, inner ℝ (t i) n = 0) (ht_orth : Orthonormal ℝ t)
    (hρ : ∀ k, ρ k ≠ 0) (hc : ∀ k, c k ≠ 0) (hPα_pos : 0 < Pα)
    (hPα_gt : ∀ k : Fin K, frobeniusNormSq (phasicLeftCouplingBlock n v VI α ρ p c P k) < Pα) :
    (transportSymmetrizer n t v VI α ρ p c P Pα).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact transportSymmetrizer_isSymm n t v VI α ρ p c P Pα) fun a ha ↦ ?_
  rw [star_trivial, transportSymmetrizer_quadForm_eq n t v VI α ρ p c P hPα_pos.ne' a]
  set Pk := fun k ↦ phasicSymmetrizer n t (ρ k) (c k)
  set Pkα := fun k ↦ couplingSymmetrizerBlock n t v VI α ρ p c P k
  let ak : Fin K → (Fin d ⊕ Unit → ℝ) := fun k x ↦ a (Sum.inr (k, x))
  let yk : Fin K → (PhaseWaveIdx d → ℝ) := fun k ↦
    phasicLeftEigenvectorMatrix n t (ρ k) (c k) *ᵥ ak k
  have hQ_lb (k : Fin K) :
      (Pα - frobeniusNormSq (phasicLeftCouplingBlock n v VI α ρ p c P k)) * (yk k ⬝ᵥ yk k) ≤
        ak k ⬝ᵥ ((Pα • Pk k - Pkα k * (Pkα k)ᵀ) *ᵥ ak k) := by
    set LIk := phasicLeftCouplingBlock n v VI α ρ p c P k
    have h1 : ak k ⬝ᵥ ((Pα • Pk k) *ᵥ ak k) = Pα * (yk k ⬝ᵥ yk k) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1; dsimp only [Pk, yk]
      rw [phasicSymmetrizer_eq_leftTranspose_mul_left, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have h2 : ak k ⬝ᵥ ((Pkα k * (Pkα k)ᵀ) *ᵥ ak k) = (LIkᵀ *ᵥ yk k) ⬝ᵥ (LIkᵀ *ᵥ yk k) := by
      have h3 : (Pkα k)ᵀ *ᵥ ak k = LIkᵀ *ᵥ yk k := by
        dsimp only [Pkα, yk]
        rw [couplingSymmetrizerBlock_def, Matrix.transpose_mul, Matrix.transpose_transpose,
          ← Matrix.mulVec_mulVec]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h3]
    have hcs := dotProduct_transpose_mulVec_le_frobeniusNormSq LIk (yk k)
    rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2]; linarith
  have hterm1_nn (k : Fin K) : 0 ≤ Pα * ∑ i : Fin (K - 1),
      (a (Sum.inl i) + ((Pkα k)ᵀ *ᵥ ak k) i / Pα) ^ 2 :=
    mul_nonneg hPα_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hterm2_nn (k : Fin K) :
      0 ≤ Pα⁻¹ * (ak k ⬝ᵥ ((Pα • Pk k - Pkα k * (Pkα k)ᵀ) *ᵥ ak k)) :=
    mul_nonneg (inv_nonneg.2 hPα_pos.le) (le_trans (mul_nonneg (sub_nonneg.2 (hPα_gt k).le)
      (Finset.sum_nonneg fun w _ ↦ mul_self_nonneg (yk k w))) (hQ_lb k))
  have hS1_nn := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hterm1_nn k
  have hS2_nn := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hterm2_nn k
  by_cases hphase : ∃ k : Fin K, ak k ≠ 0
  · obtain ⟨k₀, hk₀⟩ := hphase
    have hyk₀_ne : yk k₀ ≠ 0 := fun hy0 ↦ hk₀ <| by
      rw [← Matrix.one_mulVec (ak k₀),
        ← phasicRightEigenvectorMatrix_mul_phasicLeftEigenvectorMatrix n t (ρ k₀) (c k₀)
          hn ht_n ht_orth (hρ k₀) (hc k₀),
        ← Matrix.mulVec_mulVec,
        show phasicLeftEigenvectorMatrix n t (ρ k₀) (c k₀) *ᵥ ak k₀ = yk k₀ from rfl,
        hy0, Matrix.mulVec_zero]
    have hQ₀_pos := mul_pos (inv_pos.2 hPα_pos) (lt_of_lt_of_le
      (mul_pos (sub_pos.2 (hPα_gt k₀)) (dotProduct_self_pos_of_ne_zero hyk₀_ne)) (hQ_lb k₀))
    have hS2_pos := Finset.sum_pos' (fun k _ ↦ hterm2_nn k) ⟨k₀, Finset.mem_univ k₀, hQ₀_pos⟩
    linarith
  · push Not at hphase
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (K - 1), a (Sum.inl i) ≠ 0 := by
      by_contra h; push Not at h
      exact ha <| funext fun | Sum.inl i => h i | Sum.inr ⟨k, y⟩ => congr_fun (hphase k) y
    let k₀ : Fin K := ⟨0, by have := i₀.isLt; omega⟩
    have hterm_pos : 0 < Pα * ∑ i : Fin (K - 1),
        (a (Sum.inl i) + ((Pkα k₀)ᵀ *ᵥ ak k₀) i / Pα) ^ 2 :=
      mul_pos hPα_pos (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, by
        rw [hphase k₀, Matrix.mulVec_zero, Pi.zero_apply, zero_div, add_zero]
        exact sq_pos_of_ne_zero hi₀⟩)
    have hS1_pos := Finset.sum_pos' (fun k _ ↦ hterm1_nn k) ⟨k₀, Finset.mem_univ k₀, hterm_pos⟩
    linarith

/-- Symmetrization of `transportMatrix` formulated via non-vanishing `acousticShift`. -/
theorem symmetrization_transportMatrix_of_acousticShift_ne_zero
    (hn : ‖n‖ = 1) (hα : ∀ k, α k ≠ 0) (hρ : ∀ k, ρ k ≠ 0) (hc : ∀ k, c k ≠ 0)
    (hσ : ∀ k, acousticShift (v k) VI n (c k) ≠ 0) :
    ∃ Pn : Matrix (TransportIdx K d) (TransportIdx K d) ℝ,
      Pn.PosDef ∧ (Pn * transportMatrix n v VI α ρ p c P).IsSymm := by
  let t := orthogonalTangentFrame n hn
  have ht_n := orthogonalTangentFrame_inner_normal n hn
  have ht_orth := orthonormal_orthogonalTangentFrame n hn
  let Pα : ℝ := 1 + ∑ k : Fin K, frobeniusNormSq (phasicLeftCouplingBlock n v VI α ρ p c P k)
  have hsum_nn := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
    frobeniusNormSq_nonneg (phasicLeftCouplingBlock n v VI α ρ p c P k)
  have hPα_pos : 0 < Pα := by dsimp only [Pα]; linarith
  have hPα_gt (k : Fin K) :
      frobeniusNormSq (phasicLeftCouplingBlock n v VI α ρ p c P k) < Pα := by
    have hle := Finset.single_le_sum (f := fun m : Fin K ↦
      frobeniusNormSq (phasicLeftCouplingBlock n v VI α ρ p c P m))
      (fun m _ ↦ frobeniusNormSq_nonneg _) (Finset.mem_univ k)
    dsimp only [Pα]; linarith
  exact ⟨transportSymmetrizer n t v VI α ρ p c P Pα,
    transportSymmetrizer_posDef n t v VI α ρ p c P Pα hn ht_n ht_orth hρ hc hPα_pos hPα_gt,
    transportSymmetrizer_mul_transportMatrix_isSymm n t v VI α ρ p c P Pα
      hn ht_n ht_orth hα hρ hc hσ⟩

/-- Symmetrization of `transportMatrix` under the non-resonance condition
$V_{I,n} \neq v_{k,n} \pm c_k$: for a unit normal `n` and nonzero `α`, `ρ`, `c`, there exists a
symmetric positive definite matrix $\mathbf{P}_n$ such that $\mathbf{P}_n \mathbf{B}_n$ is
symmetric. -/
theorem symmetrization_transportMatrix
    (hn : ‖n‖ = 1) (hα : ∀ k, α k ≠ 0) (hρ : ∀ k, ρ k ≠ 0) (hc : ∀ k, c k ≠ 0)
    (hnonres : ∀ k, interfacialNormalVel VI n ≠ phasicNormalVel (v k) n + c k ∧
      interfacialNormalVel VI n ≠ phasicNormalVel (v k) n - c k) :
    ∃ Pn : Matrix (TransportIdx K d) (TransportIdx K d) ℝ,
      Pn.PosDef ∧ (Pn * transportMatrix n v VI α ρ p c P).IsSymm :=
  symmetrization_transportMatrix_of_acousticShift_ne_zero n v VI α ρ p c P hn hα hρ hc
    (fun k ↦ (acousticShift_ne_zero_iff (v k) VI n (c k)).2 (hnonres k))

end FullSymmetrizer

section Witnesses

/-- Intended-domain symmetrization instantiation at the four-component isothermal benchmark left
state `table3LeftPrim` with unit normal $n = 1$ and vanishing interfacial velocity. -/
theorem table3LeftPrim_symmetrization_witness :
    let n : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 1)
    let w := table3LeftPrim
    let eos := table3IsothermalEos
    let VI : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ 0)
    let p : Fin 4 → ℝ := fun k ↦ (eos k).pressure (w.rho k)
    let c : Fin 4 → ℝ := fun k ↦ (eos k).soundSpeed (w.rho k)
    let P : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 100000
    ∃ Pn : Matrix (TransportIdx 4 1) (TransportIdx 4 1) ℝ,
      Pn.PosDef ∧ (Pn * transportMatrix n w.vel VI w.alpha w.rho p c P).IsSymm := by
  intro n w eos VI p c P
  have hn : ‖n‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [n]
  have hnonres (k : Fin 4) : interfacialNormalVel VI n ≠ phasicNormalVel (w.vel k) n + c k ∧
      interfacialNormalVel VI n ≠ phasicNormalVel (w.vel k) n - c k := by
    have hVI : interfacialNormalVel VI n = 0 := by
      simp [interfacialNormalVel_def, inner_eq_sum_euclidean, VI, n]
    have hv : phasicNormalVel (w.vel k) n = 60 := by
      rw [phasicNormalVel_def, inner_eq_sum_euclidean]; simp [w, table3LeftPrim_vel, n]
    have hc_eq : c k = table3SoundSpeed k := table3IsothermalEos_soundSpeed k (w.rho k)
    rw [hVI, hv, hc_eq, table3SoundSpeed_def]; fin_cases k <;> norm_num
  exact symmetrization_transportMatrix n w.vel VI w.alpha w.rho p c P hn
    (fun k ↦ isSaturated_ne_zero isSaturated_table3LeftPrim k)
    (fun k ↦ (table3LeftPrim_rho_pos k).ne')
    (fun k ↦ ((eos k).soundSpeed_pos (table3LeftPrim_rho_pos k)).ne') hnonres

/-- Quasi-1D two-dimensional two-phase witness at vanishing relative drift velocity
$\delta_k^n = 0$, confirming regularity when $\mathbf{\Lambda}_{k,n} - V_{I,n}\mathbf{I}$ is
singular on tangential modes. -/
theorem zeroDrift_symmetrization_witness :
    let n : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1], (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -1]]
    let VI : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let ρ : Fin 2 → ℝ := ![1, 1000]
    let p : Fin 2 → ℝ := ![100000, 100000]
    let c : Fin 2 → ℝ := ![300, 1500]
    let P : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 100000
    (∀ k, driftVel (v k) VI n = 0) ∧
      ∃ Pn : Matrix (TransportIdx 2 2) (TransportIdx 2 2) ℝ,
        Pn.PosDef ∧ (Pn * transportMatrix n v VI α ρ p c P).IsSymm := by
  intro n v VI α ρ p c P
  have hn : ‖n‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [n, Fin.sum_univ_two]
  have hVI : interfacialNormalVel VI n = 0 := by
    simp [interfacialNormalVel_def, inner_eq_sum_euclidean, VI, n, Fin.sum_univ_two]
  have hv (k : Fin 2) : phasicNormalVel (v k) n = 0 := by
    fin_cases k <;> simp [phasicNormalVel_def, inner_eq_sum_euclidean, v, n, Fin.sum_univ_two]
  refine ⟨fun k ↦ by rw [driftVel_def, hv k, hVI, sub_self],
    symmetrization_transportMatrix n v VI α ρ p c P hn
      (fun k ↦ by fin_cases k <;> simp [α]) (fun k ↦ by fin_cases k <;> simp [ρ])
      (fun k ↦ by fin_cases k <;> simp [c])
      (fun k ↦ by rw [hVI, hv k]; fin_cases k <;> simp [c])⟩

end Witnesses

end Papers.arxiv_2407_06919
