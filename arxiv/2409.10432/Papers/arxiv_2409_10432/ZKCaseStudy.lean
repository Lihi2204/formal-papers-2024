module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Süleyman Yıldız, Pawan Goyal, Peter Benner,
   "Structure-preserving learning for multi-symplectic PDEs", arXiv:2409.10432 (v1),
   https://arxiv.org/abs/2409.10432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10432.Defs
public import Papers.arxiv_2409_10432.FullOrderModel
public import Papers.arxiv_2409_10432.ReducedOrderModel
public import Papers.arxiv_2409_10432.KahanHelpers
public import Papers.arxiv_2409_10432.WaveCaseStudy

/-!
# Case Study III: Zakharov--Kuznetsov (ZK) Equation and Joint Non-Vacuity Witness

This module formalizes Section 4.3 (`subsec:zk`) of Yıldız, Goyal, and Benner
(`arXiv:2409.10432v1`), establishing the 2D multi-symplectic formulation of the
Zakharov--Kuznetsov equation, exact conservation of the discrete polarized energy for both the
full-order and Galerkin-projected reduced-order LIGEP / Kahan schemes, the ZK Operator Inference
objective, and a joint intended-domain non-vacuity witness.

## Main declarations

- `IsMultiSymplecticPDE2D`, `zkKMat`, `zkL1Mat`, `zkL2Mat`, `zkHamiltonian`, `zkGradS`,
  `zkKMat_isSkewSymm`, `zkL1Mat_isSkewSymm`, `zkL2Mat_isSkewSymm`, `zk_multisymplectic_equiv`:
  2D multi-symplectic representation of `u_t + u u_x + u_{xxx} + u_{xyy} = 0` (`eq:ZKsystem`,
  `eqn:ZK_2d_ms`).
- `zkPolarizedEnergy`, `zk_polarized_energy_conserved`, `zkRomPolarizedEnergy`,
  `zk_rom_polarized_energy_conserved`:
  exact conservation of the full-order and Galerkin-projected reduced-order polarized discrete
  energies (`eq:ZK_LIGEP`, `eqn:zk-pol-ener-fom`, `eqn:ZK-LIGEP-ROM`, `eqn:zk-pol-ener-rom`).
- `zkOpInfObjective`:
  Operator Inference residual objective (`eqn:ZK-OpInf-opt`).
- `intended_domain_multisymplectic_rom_witness`:
  joint non-vacuity witness verifying simultaneous consistency of skew-symmetry, POD
  orthonormality, non-degeneracy, and Kronecker symmetry hypotheses on a concrete system.

## Source correspondence

- `num.tex` (`\label{subsec:zk}`, lines 310–389).
-/

public section

namespace Papers.arxiv_2409_10432

open Matrix

noncomputable section

section ZakharovKuznetsovEquation

/-- Two-dimensional multi-symplectic PDE `K zₜ + L¹ zₓ + L² zᵧ = ∇_z S(z)` with skew-symmetric
structure matrices `K, L¹, L²` (`num.tex`). -/
@[expose] def IsMultiSymplecticPDE2D {d : ℕ} (K L1 L2 : Matrix (Fin d) (Fin d) ℝ)
    (gradS : (Fin d → ℝ) → Fin d → ℝ) (z zt zx zy : ℝ → ℝ → ℝ → Fin d → ℝ) : Prop :=
  IsSkewSymm K ∧ IsSkewSymm L1 ∧ IsSkewSymm L2 ∧
    ∀ x y t, K *ᵥ zt x y t + L1 *ᵥ zx x y t + L2 *ᵥ zy x y t = gradS (z x y t)

@[simp]
theorem isMultiSymplecticPDE2D_iff {d : ℕ} (K L1 L2 : Matrix (Fin d) (Fin d) ℝ)
    (gradS : (Fin d → ℝ) → Fin d → ℝ) (z zt zx zy : ℝ → ℝ → ℝ → Fin d → ℝ) :
    IsMultiSymplecticPDE2D K L1 L2 gradS z zt zx zy ↔
      IsSkewSymm K ∧ IsSkewSymm L1 ∧ IsSkewSymm L2 ∧
        ∀ x y t, K *ᵥ zt x y t + L1 *ᵥ zx x y t + L2 *ᵥ zy x y t = gradS (z x y t) := Iff.rfl

/-- Temporal structure matrix `K` for the multi-symplectic Zakharov--Kuznetsov equation
with state ordering `z = (p, u, q, φ, v, w)ᵀ`. -/
@[expose] def zkKMat : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of (![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1 / 2, 0, 0], ![0, 0, 0, 0, 0, 0],
    ![0, -(1 / 2), 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]] : Fin 6 → Fin 6 → ℝ)

theorem zkKMat_def :
    zkKMat = Matrix.of (![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1 / 2, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, -(1 / 2), 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]] :
        Fin 6 → Fin 6 → ℝ) := rfl

@[simp]
theorem zkKMat_apply (i j : Fin 6) :
    zkKMat i j = (![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1 / 2, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, -(1 / 2), 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]] :
        Fin 6 → Fin 6 → ℝ) i j := rfl

/-- First spatial structure matrix `L¹` for the multi-symplectic Zakharov--Kuznetsov equation. -/
@[expose] def zkL1Mat : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of (![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
    ![-1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0]] : Fin 6 → Fin 6 → ℝ)

theorem zkL1Mat_def :
    zkL1Mat = Matrix.of (![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
      ![-1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0]] :
        Fin 6 → Fin 6 → ℝ) := rfl

@[simp]
theorem zkL1Mat_apply (i j : Fin 6) :
    zkL1Mat i j = (![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
      ![-1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0]] :
        Fin 6 → Fin 6 → ℝ) i j := rfl

/-- Second spatial structure matrix `L²` for the multi-symplectic Zakharov--Kuznetsov equation. -/
@[expose] def zkL2Mat : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of (![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 0, 0]] : Fin 6 → Fin 6 → ℝ)

theorem zkL2Mat_def :
    zkL2Mat = Matrix.of (![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 0, 0]] :
        Fin 6 → Fin 6 → ℝ) := rfl

@[simp]
theorem zkL2Mat_apply (i j : Fin 6) :
    zkL2Mat i j = (![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, -1, 0, 0, 0, 0]] :
        Fin 6 → Fin 6 → ℝ) i j := rfl

/-- Hamiltonian `S(p, u, q, φ, v, w) = u p - (1 / 2)(v² + w²) - (1 / 6) u³` for the ZK equation. -/
@[expose] def zkHamiltonian (z : Fin 6 → ℝ) : ℝ :=
  z 1 * z 0 - (1 / 2 : ℝ) * ((z 4) ^ 2 + (z 5) ^ 2) - (1 / 6 : ℝ) * (z 1) ^ 3

theorem zkHamiltonian_def :
    zkHamiltonian =
      fun z ↦ z 1 * z 0 - (1 / 2 : ℝ) * ((z 4) ^ 2 + (z 5) ^ 2) - (1 / 6 : ℝ) * (z 1) ^ 3 := rfl

@[simp]
theorem zkHamiltonian_apply (z : Fin 6 → ℝ) :
    zkHamiltonian z =
      z 1 * z 0 - (1 / 2 : ℝ) * ((z 4) ^ 2 + (z 5) ^ 2) - (1 / 6 : ℝ) * (z 1) ^ 3 := rfl

/-- Gradient `∇_z S(p, u, q, φ, v, w) = (u, p - (1 / 2) u², 0, 0, -v, -w)ᵀ` of the ZK
Hamiltonian. -/
@[expose] def zkGradS (z : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![z 1, z 0 - (1 / 2 : ℝ) * (z 1) ^ 2, 0, 0, -z 4, -z 5]

theorem zkGradS_def :
    zkGradS = fun z ↦ (![z 1, z 0 - (1 / 2 : ℝ) * (z 1) ^ 2, 0, 0, -z 4, -z 5] : Fin 6 → ℝ) := rfl

@[simp]
theorem zkGradS_apply (z : Fin 6 → ℝ) (i : Fin 6) :
    zkGradS z i = (![z 1, z 0 - (1 / 2 : ℝ) * (z 1) ^ 2, 0, 0, -z 4, -z 5] : Fin 6 → ℝ) i := rfl

/-- Skew-symmetry of the ZK temporal structure matrix `K`. -/
theorem zkKMat_isSkewSymm : IsSkewSymm zkKMat := by
  rw [isSkewSymm_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Skew-symmetry of the ZK first spatial structure matrix `L¹`. -/
theorem zkL1Mat_isSkewSymm : IsSkewSymm zkL1Mat := by
  rw [isSkewSymm_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Skew-symmetry of the ZK second spatial structure matrix `L²`. -/
theorem zkL2Mat_isSkewSymm : IsSkewSymm zkL2Mat := by
  rw [isSkewSymm_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Equivalence between `K zₜ + L¹ zₓ + L² zᵧ = ∇ S(z)` and the six first-order ZK equations
(`num.tex`). -/
theorem zk_multisymplectic_equiv (z zt zx zy : ℝ → ℝ → ℝ → Fin 6 → ℝ) :
    IsMultiSymplecticPDE2D zkKMat zkL1Mat zkL2Mat zkGradS z zt zx zy ↔
      ∀ x y t,
        zx x y t 3 = z x y t 1 ∧
        (1 / 2 : ℝ) * zt x y t 3 + zx x y t 4 + zy x y t 5 =
          z x y t 0 - (1 / 2 : ℝ) * (z x y t 1) ^ 2 ∧
        zx x y t 5 - zy x y t 4 = 0 ∧
        -(1 / 2 : ℝ) * zt x y t 1 - zx x y t 0 = 0 ∧
        -(zx x y t 1) + zy x y t 2 = -z x y t 4 ∧
        -(zx x y t 2) - zy x y t 1 = -z x y t 5 := by
  rw [isMultiSymplecticPDE2D_iff]
  have hrow : ∀ x y t (i : Fin 6),
      (zkKMat *ᵥ zt x y t + zkL1Mat *ᵥ zx x y t + zkL2Mat *ᵥ zy x y t) i =
        zkGradS (z x y t) i ↔
      match i with
      | 0 => zx x y t 3 = z x y t 1
      | 1 => (1 / 2 : ℝ) * zt x y t 3 + zx x y t 4 + zy x y t 5 =
          z x y t 0 - (1 / 2 : ℝ) * (z x y t 1) ^ 2
      | 2 => zx x y t 5 - zy x y t 4 = 0
      | 3 => -(1 / 2 : ℝ) * zt x y t 1 - zx x y t 0 = 0
      | 4 => -(zx x y t 1) + zy x y t 2 = -z x y t 4
      | 5 => -(zx x y t 2) - zy x y t 1 = -z x y t 5 := by
    intro x y t i
    fin_cases i
    · simp only [mulVec, dotProduct, Fin.sum_univ_six, Fin.reduceFinMk, Fin.isValue, Pi.add_apply,
        zkKMat_apply, zkL1Mat_apply, zkL2Mat_apply, zkGradS_apply, cons_val]
      constructor <;> intro hh <;> linear_combination hh
    · simp only [mulVec, dotProduct, Fin.sum_univ_six, Fin.reduceFinMk, Fin.isValue, Pi.add_apply,
        zkKMat_apply, zkL1Mat_apply, zkL2Mat_apply, zkGradS_apply, cons_val]
      constructor <;> intro hh <;> linear_combination hh
    · simp only [mulVec, dotProduct, Fin.sum_univ_six, Fin.reduceFinMk, Fin.isValue, Pi.add_apply,
        zkKMat_apply, zkL1Mat_apply, zkL2Mat_apply, zkGradS_apply, cons_val]
      constructor <;> intro hh <;> linear_combination hh
    · simp only [mulVec, dotProduct, Fin.sum_univ_six, Fin.reduceFinMk, Fin.isValue, Pi.add_apply,
        zkKMat_apply, zkL1Mat_apply, zkL2Mat_apply, zkGradS_apply, cons_val]
      constructor <;> intro hh <;> linear_combination hh
    · simp only [mulVec, dotProduct, Fin.sum_univ_six, Fin.reduceFinMk, Fin.isValue, Pi.add_apply,
        zkKMat_apply, zkL1Mat_apply, zkL2Mat_apply, zkGradS_apply, cons_val]
      constructor <;> intro hh <;> linear_combination hh
    · simp only [mulVec, dotProduct, Fin.sum_univ_six, Fin.reduceFinMk, Fin.isValue, Pi.add_apply,
        zkKMat_apply, zkL1Mat_apply, zkL2Mat_apply, zkGradS_apply, cons_val]
      constructor <;> intro hh <;> linear_combination hh
  refine ⟨fun ⟨_, _, _, h⟩ x y t ↦
      ⟨(hrow x y t 0).mp (congrFun (h x y t) 0),
       (hrow x y t 1).mp (congrFun (h x y t) 1),
       (hrow x y t 2).mp (congrFun (h x y t) 2),
       (hrow x y t 3).mp (congrFun (h x y t) 3),
       (hrow x y t 4).mp (congrFun (h x y t) 4),
       (hrow x y t 5).mp (congrFun (h x y t) 5)⟩,
    fun h ↦ ⟨zkKMat_isSkewSymm, zkL1Mat_isSkewSymm, zkL2Mat_isSkewSymm, fun x y t ↦ ?_⟩⟩
  rcases h x y t with ⟨h0, h1, h2, h3, h4, h5⟩
  ext i
  fin_cases i
  · exact (hrow x y t 0).mpr h0
  · exact (hrow x y t 1).mpr h1
  · exact (hrow x y t 2).mpr h2
  · exact (hrow x y t 3).mpr h3
  · exact (hrow x y t 4).mpr h4
  · exact (hrow x y t 5).mpr h5

/-- Discrete polarized energy functional for the full-order LIGEP / Kahan Zakharov--Kuznetsov
scheme (`num.tex`). -/
@[expose] def zkPolarizedEnergy {m : ℕ} (dx dy : ℝ) (Dx Dy : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (n : ℕ) : ℝ :=
  (dx * dy / 6) *
    (2 * ∑ j, (Dx *ᵥ u n) j * (Dx *ᵥ u (n + 1)) j + ∑ j, (Dx *ᵥ u n) j ^ 2 +
      2 * ∑ j, (Dy *ᵥ u n) j * (Dy *ᵥ u (n + 1)) j + ∑ j, (Dy *ᵥ u n) j ^ 2 -
      ∑ j, (u n j) ^ 2 * u (n + 1) j)

theorem zkPolarizedEnergy_def {m : ℕ} (dx dy : ℝ) (Dx Dy : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) :
    zkPolarizedEnergy dx dy Dx Dy u = fun n ↦
      (dx * dy / 6) *
        (2 * ∑ j, (Dx *ᵥ u n) j * (Dx *ᵥ u (n + 1)) j + ∑ j, (Dx *ᵥ u n) j ^ 2 +
          2 * ∑ j, (Dy *ᵥ u n) j * (Dy *ᵥ u (n + 1)) j + ∑ j, (Dy *ᵥ u n) j ^ 2 -
          ∑ j, (u n j) ^ 2 * u (n + 1) j) := rfl

@[simp]
theorem zkPolarizedEnergy_apply {m : ℕ} (dx dy : ℝ) (Dx Dy : Matrix (Fin m) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (n : ℕ) :
    zkPolarizedEnergy dx dy Dx Dy u n =
      (dx * dy / 6) *
        (2 * ∑ j, (Dx *ᵥ u n) j * (Dx *ᵥ u (n + 1)) j + ∑ j, (Dx *ᵥ u n) j ^ 2 +
          2 * ∑ j, (Dy *ᵥ u n) j * (Dy *ᵥ u (n + 1)) j + ∑ j, (Dy *ᵥ u n) j ^ 2 -
          ∑ j, (u n j) ^ 2 * u (n + 1) j) := rfl

/-- Exact conservation of `zkPolarizedEnergy` along any solution of the full-order LIGEP / Kahan
Zakharov--Kuznetsov scheme for any skew-symmetric `Dx, Dy`. -/
theorem zk_polarized_energy_conserved {m : ℕ} {Dx Dy : Matrix (Fin m) (Fin m) ℝ}
    (hDx : IsSkewSymm Dx) (hDy : IsSkewSymm Dy) {dt dx dy : ℝ} (hdt : dt ≠ 0)
    {u : ℕ → Fin m → ℝ}
    (hu : ∀ k,
      seqDeltaT dt u k + (1 / 2 : ℝ) • (Dx *ᵥ fun j ↦ u k j * u (k + 1) j) +
        ((Dx * Dx * Dx + Dx * Dy * Dy) *ᵥ seqMuT u k) = 0)
    (n : ℕ) :
    zkPolarizedEnergy dx dy Dx Dy u (n + 1) = zkPolarizedEnergy dx dy Dx Dy u n := by
  let M : Matrix (Fin m) (Fin m) ℝ := -(Dx * Dx) + -(Dy * Dy)
  have hM : M.IsSymm :=
    (isSymm_neg_mul_self_of_isSkewSymm hDx).add (isSymm_neg_mul_self_of_isSkewSymm hDy)
  have hu' : ∀ k,
      seqDeltaT dt u k + (1 / 2 : ℝ) • (Dx *ᵥ fun j ↦ u k j * u (k + 1) j) -
        (Dx *ᵥ (M *ᵥ seqMuT u k)) = 0 := fun k ↦ by
    ext j
    have hj := congrFun (hu k) j
    have hmat : Dx * M = -(Dx * Dx * Dx + Dx * Dy * Dy) := by
      simp only [M, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, neg_add]
    have hD3 : (Dx *ᵥ (M *ᵥ seqMuT u k)) j = -((Dx * Dx * Dx + Dx * Dy * Dy) *ᵥ seqMuT u k) j := by
      rw [Matrix.mulVec_mulVec, hmat, Matrix.neg_mulVec, Pi.neg_apply]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    rw [hD3]
    linarith
  have hcons := kahan_polarized_bracket_conserved hDx hM hdt (hu' n) (hu' (n + 1))
  have hpart : ∀ (D : Matrix (Fin m) (Fin m) ℝ), IsSkewSymm D → ∀ a b : Fin m → ℝ,
      symplecticForm (-(D * D)) a b = ∑ j, (D *ᵥ a) j * (D *ᵥ b) j := fun D hD a b ↦ by
    have ha := dot_mulVec_skewSymm_add hD a (D *ᵥ b)
    have hb : D *ᵥ (D *ᵥ b) = (D * D) *ᵥ b := Matrix.mulVec_mulVec b D D
    have hc : ∑ j, (D *ᵥ b) j * (D *ᵥ a) j = ∑ j, (D *ᵥ a) j * (D *ᵥ b) j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [symplecticForm_apply, Matrix.neg_mulVec, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib]
    rw [← hb]
    linarith
  have hform : ∀ a b : Fin m → ℝ, symplecticForm M a b =
      (∑ j, (Dx *ᵥ a) j * (Dx *ᵥ b) j) + (∑ j, (Dy *ᵥ a) j * (Dy *ᵥ b) j) := fun a b ↦ by
    have hsplit : symplecticForm M a b =
        symplecticForm (-(Dx * Dx)) a b + symplecticForm (-(Dy * Dy)) a b := by
      simp only [M, symplecticForm_apply, Matrix.add_mulVec, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]
    rw [hsplit, hpart Dx hDx a b, hpart Dy hDy a b]
  simp only [kahanPolarizedBracket_apply, hform, sq, one_mul] at hcons
  simp only [zkPolarizedEnergy_apply, sq]
  change (dx * dy / 6) *
      (2 * ∑ j, (Dx *ᵥ u (n + 1)) j * (Dx *ᵥ u (n + 2)) j +
          ∑ j, (Dx *ᵥ u (n + 1)) j * (Dx *ᵥ u (n + 1)) j +
        2 * ∑ j, (Dy *ᵥ u (n + 1)) j * (Dy *ᵥ u (n + 2)) j +
          ∑ j, (Dy *ᵥ u (n + 1)) j * (Dy *ᵥ u (n + 1)) j -
        ∑ j, u (n + 1) j * u (n + 1) j * u (n + 2) j) =
    (dx * dy / 6) *
      (2 * ∑ j, (Dx *ᵥ u n) j * (Dx *ᵥ u (n + 1)) j + ∑ j, (Dx *ᵥ u n) j * (Dx *ᵥ u n) j +
        2 * ∑ j, (Dy *ᵥ u n) j * (Dy *ᵥ u (n + 1)) j + ∑ j, (Dy *ᵥ u n) j * (Dy *ᵥ u n) j -
        ∑ j, u n j * u n j * u (n + 1) j)
  congr 1
  linarith

/-- Discrete polarized energy functional for the Galerkin-projected reduced-order
Zakharov--Kuznetsov scheme (`num.tex`). -/
@[expose] def zkRomPolarizedEnergy {N r : ℕ} (dx dy : ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (DxTilde DyTilde : Matrix (Fin r) (Fin r) ℝ)
    (uTilde : ℕ → Fin r → ℝ) (n : ℕ) : ℝ :=
  (dx * dy / 6) *
    (2 * ∑ j, (V *ᵥ (DxTilde *ᵥ uTilde n)) j * (V *ᵥ (DxTilde *ᵥ uTilde (n + 1))) j +
      ∑ j, (V *ᵥ (DxTilde *ᵥ uTilde n)) j ^ 2 +
      2 * ∑ j, (V *ᵥ (DyTilde *ᵥ uTilde n)) j * (V *ᵥ (DyTilde *ᵥ uTilde (n + 1))) j +
      ∑ j, (V *ᵥ (DyTilde *ᵥ uTilde n)) j ^ 2 -
      ∑ j, (V *ᵥ uTilde n) j ^ 2 * (V *ᵥ uTilde (n + 1)) j)

theorem zkRomPolarizedEnergy_def {N r : ℕ} (dx dy : ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (DxTilde DyTilde : Matrix (Fin r) (Fin r) ℝ)
    (uTilde : ℕ → Fin r → ℝ) :
    zkRomPolarizedEnergy dx dy V DxTilde DyTilde uTilde = fun n ↦
      (dx * dy / 6) *
        (2 * ∑ j, (V *ᵥ (DxTilde *ᵥ uTilde n)) j * (V *ᵥ (DxTilde *ᵥ uTilde (n + 1))) j +
          ∑ j, (V *ᵥ (DxTilde *ᵥ uTilde n)) j ^ 2 +
          2 * ∑ j, (V *ᵥ (DyTilde *ᵥ uTilde n)) j * (V *ᵥ (DyTilde *ᵥ uTilde (n + 1))) j +
          ∑ j, (V *ᵥ (DyTilde *ᵥ uTilde n)) j ^ 2 -
          ∑ j, (V *ᵥ uTilde n) j ^ 2 * (V *ᵥ uTilde (n + 1)) j) := rfl

@[simp]
theorem zkRomPolarizedEnergy_apply {N r : ℕ} (dx dy : ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (DxTilde DyTilde : Matrix (Fin r) (Fin r) ℝ)
    (uTilde : ℕ → Fin r → ℝ) (n : ℕ) :
    zkRomPolarizedEnergy dx dy V DxTilde DyTilde uTilde n =
      (dx * dy / 6) *
        (2 * ∑ j, (V *ᵥ (DxTilde *ᵥ uTilde n)) j * (V *ᵥ (DxTilde *ᵥ uTilde (n + 1))) j +
          ∑ j, (V *ᵥ (DxTilde *ᵥ uTilde n)) j ^ 2 +
          2 * ∑ j, (V *ᵥ (DyTilde *ᵥ uTilde n)) j * (V *ᵥ (DyTilde *ᵥ uTilde (n + 1))) j +
          ∑ j, (V *ᵥ (DyTilde *ᵥ uTilde n)) j ^ 2 -
          ∑ j, (V *ᵥ uTilde n) j ^ 2 * (V *ᵥ uTilde (n + 1)) j) := rfl

/-- Exact conservation of `zkRomPolarizedEnergy` along any solution of the Galerkin-projected
reduced-order Zakharov--Kuznetsov scheme when `Vᵀ V = I` and
`D̃ₓ, D̃ᵧ` are skew-symmetric. -/
theorem zk_rom_polarized_energy_conserved {N r : ℕ}
    {V : Matrix (Fin N) (Fin r) ℝ} (hV : Vᵀ * V = 1)
    {DxTilde DyTilde : Matrix (Fin r) (Fin r) ℝ}
    (hDx : IsSkewSymm DxTilde) (hDy : IsSkewSymm DyTilde)
    {dt dx dy : ℝ} (hdt : dt ≠ 0) {uTilde : ℕ → Fin r → ℝ}
    (hu : ∀ k,
      seqDeltaT dt uTilde k +
        (1 / 2 : ℝ) • (DxTilde *ᵥ (Vᵀ *ᵥ fun j ↦ (V *ᵥ uTilde k) j * (V *ᵥ uTilde (k + 1)) j)) +
        ((DxTilde * DxTilde * DxTilde + DxTilde * DyTilde * DyTilde) *ᵥ seqMuT uTilde k) = 0)
    (n : ℕ) :
    zkRomPolarizedEnergy dx dy V DxTilde DyTilde uTilde (n + 1) =
      zkRomPolarizedEnergy dx dy V DxTilde DyTilde uTilde n := by
  let M : Matrix (Fin r) (Fin r) ℝ := -(DxTilde * DxTilde) + -(DyTilde * DyTilde)
  have hM : M.IsSymm :=
    (isSymm_neg_mul_self_of_isSkewSymm hDx).add (isSymm_neg_mul_self_of_isSkewSymm hDy)
  have hu' : ∀ k,
      seqDeltaT dt uTilde k +
        (1 / 2 : ℝ) • (DxTilde *ᵥ (Vᵀ *ᵥ fun j ↦ (V *ᵥ uTilde k) j * (V *ᵥ uTilde (k + 1)) j)) -
        (DxTilde *ᵥ (M *ᵥ seqMuT uTilde k)) = 0 := fun k ↦ by
    ext j
    have hj := congrFun (hu k) j
    have hmat : DxTilde * M = -(DxTilde * DxTilde * DxTilde + DxTilde * DyTilde * DyTilde) := by
      simp only [M, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, neg_add]
    have hD3 : (DxTilde *ᵥ (M *ᵥ seqMuT uTilde k)) j =
        -((DxTilde * DxTilde * DxTilde + DxTilde * DyTilde * DyTilde) *ᵥ seqMuT uTilde k) j := by
      rw [Matrix.mulVec_mulVec, hmat, Matrix.neg_mulVec, Pi.neg_apply]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hj ⊢
    rw [hD3]
    linarith
  have hcons := kahan_projected_polarized_bracket_conserved hDx hM V hdt (hu' n) (hu' (n + 1))
  have horth : ∀ x y : Fin r → ℝ, ∑ j, (V *ᵥ x) j * (V *ᵥ y) j = ∑ i, x i * y i := fun x y ↦ by
    have hadj : ∑ j, (V *ᵥ x) j * (V *ᵥ y) j = ∑ i, (Vᵀ *ᵥ (V *ᵥ x)) i * y i := by
      simp only [mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun i' _ ↦ ?_
      ring
    rw [hadj, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  have hpart : ∀ (D : Matrix (Fin r) (Fin r) ℝ), IsSkewSymm D → ∀ a b : Fin r → ℝ,
      symplecticForm (-(D * D)) a b = ∑ i, (D *ᵥ a) i * (D *ᵥ b) i := fun D hD a b ↦ by
    have ha := dot_mulVec_skewSymm_add hD a (D *ᵥ b)
    have hb : D *ᵥ (D *ᵥ b) = (D * D) *ᵥ b := Matrix.mulVec_mulVec b D D
    have hc : ∑ i, (D *ᵥ b) i * (D *ᵥ a) i = ∑ i, (D *ᵥ a) i * (D *ᵥ b) i :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [symplecticForm_apply, Matrix.neg_mulVec, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib]
    rw [← hb]
    linarith
  have hform : ∀ a b : Fin r → ℝ, symplecticForm M a b =
      (∑ j, (V *ᵥ (DxTilde *ᵥ a)) j * (V *ᵥ (DxTilde *ᵥ b)) j) +
        (∑ j, (V *ᵥ (DyTilde *ᵥ a)) j * (V *ᵥ (DyTilde *ᵥ b)) j) := fun a b ↦ by
    rw [horth, horth]
    have hsplit : symplecticForm M a b =
        symplecticForm (-(DxTilde * DxTilde)) a b + symplecticForm (-(DyTilde * DyTilde)) a b := by
      simp only [M, symplecticForm_apply, Matrix.add_mulVec, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]
    rw [hsplit, hpart DxTilde hDx a b, hpart DyTilde hDy a b]
  simp only [kahanProjectedPolarizedBracket_apply, hform, sq, one_mul] at hcons
  simp only [zkRomPolarizedEnergy_apply, sq]
  change (dx * dy / 6) *
      (2 * ∑ j, (V *ᵥ (DxTilde *ᵥ uTilde (n + 1))) j * (V *ᵥ (DxTilde *ᵥ uTilde (n + 2))) j +
          ∑ j, (V *ᵥ (DxTilde *ᵥ uTilde (n + 1))) j * (V *ᵥ (DxTilde *ᵥ uTilde (n + 1))) j +
        2 * ∑ j, (V *ᵥ (DyTilde *ᵥ uTilde (n + 1))) j * (V *ᵥ (DyTilde *ᵥ uTilde (n + 2))) j +
          ∑ j, (V *ᵥ (DyTilde *ᵥ uTilde (n + 1))) j * (V *ᵥ (DyTilde *ᵥ uTilde (n + 1))) j -
        ∑ j, (V *ᵥ uTilde (n + 1)) j * (V *ᵥ uTilde (n + 1)) j * (V *ᵥ uTilde (n + 2)) j) =
    (dx * dy / 6) *
      (2 * ∑ j, (V *ᵥ (DxTilde *ᵥ uTilde n)) j * (V *ᵥ (DxTilde *ᵥ uTilde (n + 1))) j +
          ∑ j, (V *ᵥ (DxTilde *ᵥ uTilde n)) j * (V *ᵥ (DxTilde *ᵥ uTilde n)) j +
        2 * ∑ j, (V *ᵥ (DyTilde *ᵥ uTilde n)) j * (V *ᵥ (DyTilde *ᵥ uTilde (n + 1))) j +
          ∑ j, (V *ᵥ (DyTilde *ᵥ uTilde n)) j * (V *ᵥ (DyTilde *ᵥ uTilde n)) j -
        ∑ j, (V *ᵥ uTilde n) j * (V *ᵥ uTilde n) j * (V *ᵥ uTilde (n + 1)) j)
  congr 1
  linarith

/-- Squared Frobenius residual objective for the Zakharov--Kuznetsov Operator Inference problem
(`num.tex`). -/
@[expose] def zkOpInfObjective {N r Nt : ℕ} (dt : ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (uFull : ℕ → Fin N → ℝ) (uTilde : ℕ → Fin r → ℝ)
    (DxTilde DyTilde : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  ∑ n : Fin Nt, ∑ i : Fin r,
    (seqDeltaT dt uTilde n.val i +
      (1 / 2 : ℝ) * (DxTilde *ᵥ (Vᵀ *ᵥ fun j ↦ uFull n.val j * uFull n.val j)) i +
      ((DxTilde * DxTilde * DxTilde + DxTilde * DyTilde * DyTilde) *ᵥ seqMuT uTilde n.val) i) ^ 2

theorem zkOpInfObjective_def {N r Nt : ℕ} (dt : ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (uFull : ℕ → Fin N → ℝ) (uTilde : ℕ → Fin r → ℝ)
    (DxTilde DyTilde : Matrix (Fin r) (Fin r) ℝ) :
    zkOpInfObjective (Nt := Nt) dt V uFull uTilde DxTilde DyTilde =
      ∑ n : Fin Nt, ∑ i : Fin r,
        (seqDeltaT dt uTilde n.val i +
          (1 / 2 : ℝ) * (DxTilde *ᵥ (Vᵀ *ᵥ fun j ↦ uFull n.val j * uFull n.val j)) i +
          ((DxTilde * DxTilde * DxTilde + DxTilde * DyTilde * DyTilde) *ᵥ seqMuT uTilde n.val) i) ^
          2 :=
  rfl

@[simp]
theorem zkOpInfObjective_apply {N r Nt : ℕ} (dt : ℝ)
    (V : Matrix (Fin N) (Fin r) ℝ) (uFull : ℕ → Fin N → ℝ) (uTilde : ℕ → Fin r → ℝ)
    (DxTilde DyTilde : Matrix (Fin r) (Fin r) ℝ) :
    zkOpInfObjective (Nt := Nt) dt V uFull uTilde DxTilde DyTilde =
      ∑ n : Fin Nt, ∑ i : Fin r,
        (seqDeltaT dt uTilde n.val i +
          (1 / 2 : ℝ) * (DxTilde *ᵥ (Vᵀ *ᵥ fun j ↦ uFull n.val j * uFull n.val j)) i +
          ((DxTilde * DxTilde * DxTilde + DxTilde * DyTilde * DyTilde) *ᵥ seqMuT uTilde n.val) i) ^
          2 :=
  rfl

end ZakharovKuznetsovEquation

section NonVacuityWitness

/-- Joint non-vacuity witness on `d = 3, N = 3, r = 2` with `K = waveKMat`, `L = waveLMat`,
`D = periodicCentralDiffMat 3 1`, and orthonormal projection `V : Matrix (Fin 3) (Fin 2) ℝ`:
all skew-symmetry, non-degeneracy, orthonormality, and Kronecker symmetry hypotheses hold
jointly without contradiction. -/
theorem intended_domain_multisymplectic_rom_witness :
    ∃ (K L : Matrix (Fin 3) (Fin 3) ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ)
      (V : Matrix (Fin 3) (Fin 2) ℝ),
      IsSkewSymm K ∧ IsSkewSymm L ∧ IsSkewSymm D ∧ D ≠ 0 ∧ Vᵀ * V = 1 ∧
      IsSkewSymm (reducedDiffOp V D) ∧ reducedDiffOp V D ≠ 0 ∧
      (kronStateMat L 2 * kronSpaceMat 3 (reducedDiffOp V D)).IsSymm := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := periodicCentralDiffMat 3 1
  let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of (![![1, 0], ![0, 1], ![0, 0]] : Fin 3 → Fin 2 → ℝ)
  have h1 : ((1 : Fin 3) = -1) ↔ False := by decide
  have hD_ne : D ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [D, periodicCentralDiffMat_apply] at h01
    simp [h1] at h01
  have hV_orth : Vᵀ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
  have hDtilde_skew : IsSkewSymm (reducedDiffOp V D) :=
    reducedDiffOp_isSkewSymm V (periodicCentralDiffMat_isSkewSymm 3 1)
  have hDtilde_ne : reducedDiffOp V D ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [reducedDiffOp_apply, D, V, Matrix.mul_apply, Fin.sum_univ_three,
      periodicCentralDiffMat_apply] at h01
    simp [h1] at h01
  exact ⟨waveKMat, waveLMat, D, V, waveKMat_isSkewSymm, waveLMat_isSkewSymm,
    periodicCentralDiffMat_isSkewSymm 3 1, hD_ne, hV_orth, hDtilde_skew, hDtilde_ne,
    mul_kronSpaceMat_isSymm waveLMat_isSkewSymm hDtilde_skew⟩

end NonVacuityWitness

end

end Papers.arxiv_2409_10432

end
