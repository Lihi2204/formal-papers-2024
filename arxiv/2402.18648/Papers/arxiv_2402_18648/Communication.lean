module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Asadi, Richard Cleve, Eric Culf, Alex
   May, "Linear gate bounds against natural functions for position-verification",
   arXiv:2402.18648, https://arxiv.org/abs/2402.18648, DOI:
   https://doi.org/10.22331/q-2025-01-21-1604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.POVM.Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entanglement-assisted communication complexity and inner-product lower bounds

This module formalizes Section 2.2 ("Communication complexity") and the inner-product lower
bounds of Section 5.2 of `arXiv:2402.18648` ("Linear gate bounds against natural functions
for position-verification" by Vahid Asadi, Richard Cleve, Eric Culf, and Alex May),
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2402_18648.QuantumInstrument`: finite-outcome Kraus quantum instrument.
* `Papers.arxiv_2402_18648.EntangledSMPProtocol` / `smpStarComplexity`: entanglement-assisted
  simultaneous message passing (`def:SMP`).
* `Papers.arxiv_2402_18648.EntangledOneWayProtocol` / `oneWayStarComplexity`: entanglement-
  assisted one-way communication complexity (`def:onewaycc`).
* `Papers.arxiv_2402_18648.TwoWayTree` / `EntangledTwoWayProtocol` / `twoWayStarComplexity` /
  `twoWayStarWorstComplexity`: interactive entanglement-assisted classical communication
  complexity.
* `Papers.arxiv_2402_18648.ipFunc`: inner product mod 2 on `BitString n`.

## Main results

* `Papers.arxiv_2402_18648.oneWayStarComplexity_le_smpStarComplexity` and
  `Papers.arxiv_2402_18648.twoWayStarComplexity_le_oneWayStarComplexity` (`eq:smpandoneway`
  and Section 2.2 Remark).
* `Papers.arxiv_2402_18648.twoWay_testMatrix_bound`: general spectral/factorization-norm
  correlation bound for arbitrary interactive entanglement-assisted classical protocols.
* `Papers.arxiv_2402_18648.twoWay_ip_lower_bound`: sharp lower bound
  `n + 2 log₂(1 - 2 ε) ≤ C*_ε(IP_n)`.
* `Papers.arxiv_2402_18648.cleve_ip_lower_bound` (Cleve–van Dam–Nielsen–Tapp 1998, L1126-1131),
  `Papers.arxiv_2402_18648.nayak_salzman_ip_lower_bound` (Nayak–Salzman 2002, L1133-1138), and
  `Papers.arxiv_2402_18648.smpStar_ip_lower_bound` (`cor:smpbound`, L1140-1145).
-/

public section

namespace Papers.arxiv_2402_18648

open Matrix Cslib Cslib.Quantum Cslib.BitString
open scoped MatrixOrder ComplexOrder Kronecker

/-- Trace of the product of two positive semidefinite complex matrices is nonnegative. -/
theorem posSemidef_mul_trace_nonneg {α : Type*} [Fintype α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  classical
  let S := CFC.sqrt A
  have hSh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hSsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have htr : (A * B).trace = (S * B * Sᴴ).trace := by
    rw [hSh, ← hSsq, Matrix.mul_assoc, trace_mul_comm]
  rw [htr, Matrix.trace]
  refine Finset.sum_nonneg fun i _ => ?_
  have hpsd : (S * B * Sᴴ).PosSemidef := hB.mul_mul_conjTranspose_same S
  exact hpsd.diag_nonneg

private theorem star_dotProduct_self_re {α : Type*} [Fintype α] (v : α → ℂ) :
    (star v ⬝ᵥ v).re = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ α)‖ ^ 2 := by
  have h1 : inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ α) (WithLp.toLp 2 v) = star v ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have h2 := congrArg Complex.re h1
  rw [show (inner ℂ (WithLp.toLp 2 v : EuclideanSpace ℂ α) (WithLp.toLp 2 v)).re =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ α)‖ ^ 2 from
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm] at h2
  exact h2.symm

/-! ### Quantum instruments and Heisenberg-picture Kadison–Schwarz bound -/

/-- A finite-outcome Kraus quantum instrument on `ℂ^ι`. -/
structure QuantumInstrument (A ι : Type*) [Fintype A] [Fintype ι] [DecidableEq ι] where
  /-- Number of Kraus operators for each classical outcome `a : A`. -/
  numKraus : A → ℕ
  /-- Kraus operators `K_{a, j}` for outcome `a`. -/
  kraus : (a : A) → Fin (numKraus a) → Matrix ι ι ℂ
  /-- Completeness `∑_a ∑_j K_{a,j}ᴴ K_{a,j} = 1`. -/
  tracePreserving : ∑ a : A, ∑ j : Fin (numKraus a), (kraus a j)ᴴ * kraus a j = 1

namespace QuantumInstrument

variable {A ι κ : Type*} [Fintype A] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Schrödinger-picture action for outcome `a`: `ℰ_a(ρ) = ∑_j K_{a,j} ρ K_{a,j}ᴴ`. -/
noncomputable def apply (I : QuantumInstrument A ι) (a : A) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ j : Fin (I.numKraus a), I.kraus a j * ρ * (I.kraus a j)ᴴ

/-- Heisenberg-picture dual map for outcome `a`: `ℰ_a*(X) = ∑_j K_{a,j}ᴴ X K_{a,j}`. -/
noncomputable def dual (I : QuantumInstrument A ι) (a : A) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ j : Fin (I.numKraus a), (I.kraus a j)ᴴ * X * I.kraus a j

/-- Schrödinger action on the left subsystem of `ι × κ`. -/
noncomputable def applyLeft (I : QuantumInstrument A ι) (a : A)
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  ∑ j : Fin (I.numKraus a),
    (I.kraus a j ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ * (I.kraus a j ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ

/-- Schrödinger action on the right subsystem of `κ × ι`. -/
noncomputable def applyRight (I : QuantumInstrument A ι) (a : A)
    (ρ : Matrix (κ × ι) (κ × ι) ℂ) : Matrix (κ × ι) (κ × ι) ℂ :=
  ∑ j : Fin (I.numKraus a),
    ((1 : Matrix κ κ ℂ) ⊗ₖ I.kraus a j) * ρ * ((1 : Matrix κ κ ℂ) ⊗ₖ I.kraus a j)ᴴ

/-- Sum of dual images of `1` over all outcomes equals `1`. -/
theorem sum_dual_one (I : QuantumInstrument A ι) : ∑ a : A, I.dual a 1 = 1 := by
  simpa only [dual, Matrix.mul_one] using I.tracePreserving

/-- Dual map is linear (additive). -/
theorem dual_add (I : QuantumInstrument A ι) (a : A) (X Y : Matrix ι ι ℂ) :
    I.dual a (X + Y) = I.dual a X + I.dual a Y := by
  unfold dual
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_add, Matrix.add_mul]

/-- Dual map preserves subtraction. -/
theorem dual_sub (I : QuantumInstrument A ι) (a : A) (X Y : Matrix ι ι ℂ) :
    I.dual a (X - Y) = I.dual a X - I.dual a Y := by
  unfold dual
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_sub, Matrix.sub_mul]

/-- Dual map preserves scalar multiplication. -/
theorem dual_smul (I : QuantumInstrument A ι) (a : A) (c : ℂ) (X : Matrix ι ι ℂ) :
    I.dual a (c • X) = c • I.dual a X := by
  unfold dual
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Dual map preserves finite sums. -/
theorem dual_sum {α : Type*} (I : QuantumInstrument A ι) (a : A) (s : Finset α)
    (X : α → Matrix ι ι ℂ) :
    I.dual a (∑ x ∈ s, X x) = ∑ x ∈ s, I.dual a (X x) := by
  unfold dual
  simp_rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

/-- Dual map preserves positive semidefiniteness. -/
theorem dual_posSemidef (I : QuantumInstrument A ι) (a : A) {X : Matrix ι ι ℂ}
    (hX : X.PosSemidef) : (I.dual a X).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun j _ => hX.conjTranspose_mul_mul_same (I.kraus a j)

/-- Dual map preserves Hermitian matrices. -/
theorem dual_isHermitian (I : QuantumInstrument A ι) (a : A) {X : Matrix ι ι ℂ}
    (hX : X.IsHermitian) : (I.dual a X).IsHermitian := by
  unfold dual
  rw [Matrix.IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hX.eq, Matrix.mul_assoc]

/-- Dual map is sub-unital: `ℰ_a*(1) ≤ 1`. -/
theorem dual_one_le_one (I : QuantumInstrument A ι) (a : A) : I.dual a 1 ≤ 1 := by
  classical
  rw [Matrix.le_iff]
  have hdiff : (1 : Matrix ι ι ℂ) - I.dual a 1 = ∑ b ∈ Finset.univ.erase a, I.dual b 1 := by
    calc
      (1 : Matrix ι ι ℂ) - I.dual a 1 = (∑ b : A, I.dual b 1) - I.dual a 1 := by
        rw [I.sum_dual_one]
      _ = ∑ b ∈ Finset.univ.erase a, I.dual b 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_left]
  rw [hdiff]
  exact Matrix.posSemidef_sum _ fun b _ => I.dual_posSemidef b Matrix.PosSemidef.one

/-- Dual map preserves the bound `X ≤ 1`. -/
theorem dual_le_one (I : QuantumInstrument A ι) (a : A) {X : Matrix ι ι ℂ} (hX : X ≤ 1) :
    I.dual a X ≤ 1 := by
  have h1 : I.dual a X ≤ I.dual a 1 := by
    rw [Matrix.le_iff, ← I.dual_sub]
    exact I.dual_posSemidef a (Matrix.le_iff.mp hX)
  exact h1.trans (I.dual_one_le_one a)

/-- Operator Kadison–Schwarz inequality for sub-unital CP maps:
if `B` is Hermitian and `B² ≤ T`, then `(ℰ_a*(B))² ≤ ℰ_a*(T)`. -/
theorem dual_sq_le_dual (I : QuantumInstrument A ι) (a : A) {B T : Matrix ι ι ℂ}
    (hB : B.IsHermitian) (hBT : B * B ≤ T) :
    I.dual a B * I.dual a B ≤ I.dual a T := by
  rw [Matrix.le_iff]
  have hDB_herm : (I.dual a B).IsHermitian := I.dual_isHermitian a hB
  have hB2_herm : (B * B).IsHermitian := by
    simp [Matrix.IsHermitian, conjTranspose_mul, hB.eq]
  have hDT_herm : (I.dual a T).IsHermitian :=
    I.dual_isHermitian a
      (by simpa [sub_add_cancel] using (Matrix.le_iff.mp hBT).isHermitian.add hB2_herm)
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hDT_herm.sub
    (by simp [Matrix.IsHermitian, conjTranspose_mul, hDB_herm.eq]), fun x => ?_⟩
  -- Block column matrix `V : (Fin r × ι) → ι` with `Vᴴ * V = I.dual a 1 ≤ 1`.
  let r := I.numKraus a
  let V : Matrix (Fin r × ι) ι ℂ := Matrix.of fun p j => I.kraus a p.1 p.2 j
  have hVV : Vᴴ * V = I.dual a 1 := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Fintype.sum_prod_type, dual, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [V, Matrix.mul_apply]
  have hV_contr (u : ι → ℂ) :
      ‖(WithLp.toLp 2 (V *ᵥ u) : EuclideanSpace ℂ (Fin r × ι))‖ ^ 2 ≤
        ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ ^ 2 := by
    have hle := (Matrix.le_iff.mp (I.dual_one_le_one a)).dotProduct_mulVec_nonneg u
    rw [← hVV, sub_mulVec, dotProduct_sub, one_mulVec] at hle
    have hre := (Complex.nonneg_iff.mp hle).1
    rw [Complex.sub_re] at hre
    have h1 := star_dotProduct_self_re u
    have h2 : (star u ⬝ᵥ ((Vᴴ * V) *ᵥ u)).re =
        ‖(WithLp.toLp 2 (V *ᵥ u) : EuclideanSpace ℂ (Fin r × ι))‖ ^ 2 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, star_dotProduct_self_re]
    linarith
  have hVstar_contr (z : Fin r × ι → ℂ) :
      ‖(WithLp.toLp 2 (Vᴴ *ᵥ z) : EuclideanSpace ℂ ι)‖ ≤
        ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin r × ι))‖ := by
    let u := Vᴴ *ᵥ z
    let uE : EuclideanSpace ℂ ι := WithLp.toLp 2 u
    let zE : EuclideanSpace ℂ (Fin r × ι) := WithLp.toLp 2 z
    let VuE : EuclideanSpace ℂ (Fin r × ι) := WithLp.toLp 2 (V *ᵥ u)
    have hnorm_sq : (‖uE‖ ^ 2 : ℝ) = (inner ℂ VuE zE).re := by
      rw [← star_dotProduct_self_re u]
      congr 1
      change star u ⬝ᵥ (Vᴴ *ᵥ z) = inner ℂ VuE zE
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_mulVec, ← star_mulVec,
        dotProduct_comm]
    have hcs : (inner ℂ VuE zE).re ≤ ‖VuE‖ * ‖zE‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) VuE zE)
    have hVu_le : ‖VuE‖ ≤ ‖uE‖ := by
      have hsq := hV_contr u
      nlinarith [norm_nonneg VuE, norm_nonneg uE]
    have h2 : ‖uE‖ ^ 2 ≤ ‖uE‖ * ‖zE‖ := hnorm_sq ▸ hcs.trans
      (mul_le_mul_of_nonneg_right hVu_le (norm_nonneg zE))
    by_cases hu0 : ‖uE‖ = 0
    · rw [hu0]; exact norm_nonneg zE
    · have hu_pos : 0 < ‖uE‖ := lt_of_le_of_ne (norm_nonneg uE) (Ne.symm hu0)
      nlinarith
  -- Apply `hVstar_contr` to `z (j, i) = (B *ᵥ (K_j *ᵥ x)) i`.
  let z : Fin r × ι → ℂ := fun p => (B *ᵥ (I.kraus a p.1 *ᵥ x)) p.2
  have hVz : Vᴴ *ᵥ z = I.dual a B *ᵥ x := by
    ext i
    rw [dual, Matrix.sum_mulVec, Finset.sum_apply]
    have hstep (j : Fin r) : (((I.kraus a j)ᴴ * B * I.kraus a j) *ᵥ x) i =
        ((I.kraus a j)ᴴ *ᵥ (B *ᵥ (I.kraus a j *ᵥ x))) i := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    simp_rw [hstep]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, conjTranspose_apply, V, of_apply, z]
    rfl
  have h1 : (star x ⬝ᵥ ((I.dual a B * I.dual a B) *ᵥ x)).re =
      ‖(WithLp.toLp 2 (Vᴴ *ᵥ z) : EuclideanSpace ℂ ι)‖ ^ 2 := by
    calc
      (star x ⬝ᵥ ((I.dual a B * I.dual a B) *ᵥ x)).re
          = (star x ⬝ᵥ ((I.dual a B)ᴴ *ᵥ (I.dual a B *ᵥ x))).re := by
            rw [hDB_herm.eq, mulVec_mulVec]
      _ = (star (I.dual a B *ᵥ x) ⬝ᵥ (I.dual a B *ᵥ x)).re := by
            rw [dotProduct_mulVec, ← star_mulVec]
      _ = ‖(WithLp.toLp 2 (Vᴴ *ᵥ z) : EuclideanSpace ℂ ι)‖ ^ 2 := by
            rw [star_dotProduct_self_re, hVz]
  have h2 : ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin r × ι))‖ ^ 2 =
      ∑ j : Fin r, (star (I.kraus a j *ᵥ x) ⬝ᵥ ((B * B) *ᵥ (I.kraus a j *ᵥ x))).re := by
    rw [← star_dotProduct_self_re z, dotProduct, Fintype.sum_prod_type, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : ∑ i : ι, star (z (j, i)) * z (j, i) =
        star (I.kraus a j *ᵥ x) ⬝ᵥ ((B * B) *ᵥ (I.kraus a j *ᵥ x)) := by
      change star (B *ᵥ (I.kraus a j *ᵥ x)) ⬝ᵥ (B *ᵥ (I.kraus a j *ᵥ x)) = _
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hB.eq, ← dotProduct_mulVec]
    simpa only [Pi.star_apply] using congrArg Complex.re hinner
  have h3 : ∑ j : Fin r, (star (I.kraus a j *ᵥ x) ⬝ᵥ ((B * B) *ᵥ (I.kraus a j *ᵥ x))).re ≤
      (star x ⬝ᵥ (I.dual a T *ᵥ x)).re := by
    have hT_eq : (star x ⬝ᵥ (I.dual a T *ᵥ x)).re =
        ∑ j : Fin r, (star (I.kraus a j *ᵥ x) ⬝ᵥ (T *ᵥ (I.kraus a j *ᵥ x))).re := by
      unfold dual
      rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    rw [hT_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    have hge := (Matrix.le_iff.mp hBT).dotProduct_mulVec_nonneg (I.kraus a j *ᵥ x)
    rw [sub_mulVec, dotProduct_sub] at hge
    have hre := (Complex.nonneg_iff.mp hge).1
    rw [Complex.sub_re] at hre
    linarith
  have hsq_le : ‖(WithLp.toLp 2 (Vᴴ *ᵥ z) : EuclideanSpace ℂ ι)‖ ^ 2 ≤
      ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin r × ι))‖ ^ 2 := by
    have h := hVstar_contr z
    nlinarith [norm_nonneg (WithLp.toLp 2 (Vᴴ *ᵥ z) : EuclideanSpace ℂ ι),
      norm_nonneg (WithLp.toLp 2 z : EuclideanSpace ℂ (Fin r × ι))]
  rw [sub_mulVec, dotProduct_sub]
  refine Complex.nonneg_iff.mpr ⟨?_, ?_⟩
  · rw [Complex.sub_re]
    linarith
  · have hDB2_herm : (I.dual a B * I.dual a B).IsHermitian := by
      simp [Matrix.IsHermitian, conjTranspose_mul, hDB_herm.eq]
    have hsub_herm : (I.dual a T - I.dual a B * I.dual a B).IsHermitian :=
      hDT_herm.sub hDB2_herm
    have him : (star x ⬝ᵥ ((I.dual a T - I.dual a B * I.dual a B) *ᵥ x)).im = 0 := by
      have hconj : star (star x ⬝ᵥ ((I.dual a T - I.dual a B * I.dual a B) *ᵥ x)) =
          star x ⬝ᵥ ((I.dual a T - I.dual a B * I.dual a B) *ᵥ x) := by
        rw [← star_dotProduct, star_mulVec, hsub_herm.eq, ← dotProduct_mulVec]
      exact Complex.conj_eq_iff_im.mp hconj
    simpa only [sub_mulVec, dotProduct_sub] using him.symm

/-- Trace duality for `applyLeft`: `tr((X ⊗ Y) · (ℰ_a ⊗ id)(ρ)) = tr((ℰ_a*(X) ⊗ Y) · ρ)`. -/
theorem trace_kronecker_applyLeft (I : QuantumInstrument A ι) (a : A)
    (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    ((X ⊗ₖ Y) * I.applyLeft a ρ).trace = ((I.dual a X ⊗ₖ Y) * ρ).trace := by
  unfold applyLeft dual
  rw [Matrix.mul_sum, trace_sum]
  have hlhs : ∑ j : Fin (I.numKraus a),
      ((X ⊗ₖ Y) * ((I.kraus a j ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ *
        (I.kraus a j ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ)).trace =
      ∑ j : Fin (I.numKraus a),
      ((((I.kraus a j)ᴴ * X * I.kraus a j) ⊗ₖ Y) * ρ).trace := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mul_assoc, trace_mul_cycle, conjTranspose_kronecker, conjTranspose_one,
      ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [hlhs, ← trace_sum, ← Finset.sum_mul]
  congr 2
  ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
  rw [Matrix.sum_apply]
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Trace duality for `applyRight`: `tr((X ⊗ Y) · (id ⊗ ℰ_a)(ρ)) = tr((X ⊗ ℰ_a*(Y)) · ρ)`. -/
theorem trace_kronecker_applyRight (I : QuantumInstrument A ι) (a : A)
    (X : Matrix κ κ ℂ) (Y : Matrix ι ι ℂ) (ρ : Matrix (κ × ι) (κ × ι) ℂ) :
    ((X ⊗ₖ Y) * I.applyRight a ρ).trace = ((X ⊗ₖ I.dual a Y) * ρ).trace := by
  unfold applyRight dual
  rw [Matrix.mul_sum, trace_sum]
  have hlhs : ∑ j : Fin (I.numKraus a),
      ((X ⊗ₖ Y) * (((1 : Matrix κ κ ℂ) ⊗ₖ I.kraus a j) * ρ *
        ((1 : Matrix κ κ ℂ) ⊗ₖ I.kraus a j)ᴴ)).trace =
      ∑ j : Fin (I.numKraus a),
      ((X ⊗ₖ ((I.kraus a j)ᴴ * Y * I.kraus a j)) * ρ).trace := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Matrix.mul_assoc, trace_mul_cycle, conjTranspose_kronecker, conjTranspose_one,
      ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [hlhs, ← trace_sum, ← Finset.sum_mul]
  congr 2
  ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
  rw [Matrix.sum_apply]
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Build a 1-Kraus-per-outcome instrument from a POVM via positive square roots `√(E_a)`. -/
noncomputable def ofPOVM (M : POVM A ι) : QuantumInstrument A ι where
  numKraus := fun _ => 1
  kraus := fun a _ => CFC.sqrt (M.effect a)
  tracePreserving := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hterm (a : A) : (CFC.sqrt (M.effect a))ᴴ * CFC.sqrt (M.effect a) = M.effect a := by
      have hH : (CFC.sqrt (M.effect a))ᴴ = CFC.sqrt (M.effect a) :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
      rw [hH]
      exact CFC.sqrt_mul_sqrt_self _ (M.posSemidef a).nonneg
    simp_rw [hterm]
    exact M.sum_effect

/-- Dual of `ofPOVM M` at `1` equals `M.effect a`. -/
@[simp] theorem dual_ofPOVM_one (M : POVM A ι) (a : A) :
    (ofPOVM M).dual a 1 = M.effect a := by
  unfold dual ofPOVM
  simp only [Matrix.mul_one, Fin.sum_univ_one]
  have hH : (CFC.sqrt (M.effect a))ᴴ = CFC.sqrt (M.effect a) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  rw [hH]
  exact CFC.sqrt_mul_sqrt_self _ (M.posSemidef a).nonneg

end QuantumInstrument

/-! ### Entanglement-assisted SMP*, one-way, and two-way communication complexity -/

/-- An entanglement-assisted simultaneous message passing (`SMP*`) protocol for `n`-bit inputs
(Definition `def:SMP`, L500-511). -/
structure EntangledSMPProtocol (n : ℕ) where
  /-- Dimension of Alice's share of the entangled state. -/
  dA : ℕ
  /-- Dimension of Bob's share of the entangled state. -/
  dB : ℕ
  /-- Shared entangled resource state `ρ_{AB}`. -/
  state : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ
  /-- `state` is a valid density matrix. -/
  isDensity : IsDensityMatrix state
  /-- Size of Alice's classical message alphabet. -/
  msgA : ℕ
  /-- Size of Bob's classical message alphabet. -/
  msgB : ℕ
  /-- Alice's message alphabet is nonempty. -/
  msgA_pos : 0 < msgA
  /-- Bob's message alphabet is nonempty. -/
  msgB_pos : 0 < msgB
  /-- Alice's local measurement producing `m_A` given `x`. -/
  alicePOVM : BitString n → POVM (Fin msgA) (Fin dA)
  /-- Bob's local measurement producing `m_B` given `y`. -/
  bobPOVM : BitString n → POVM (Fin msgB) (Fin dB)
  /-- Referee's (possibly randomized) output distribution given `(m_A, m_B)`. -/
  referee : Fin msgA → Fin msgB → PMF Bool

namespace EntangledSMPProtocol

variable {n : ℕ}

/-- Message cost `max(log₂ |M_A|, log₂ |M_B|)` of an `SMP*` protocol (in bits). -/
@[expose] noncomputable def cost (P : EntangledSMPProtocol n) : ℝ :=
  max (Real.logb 2 P.msgA) (Real.logb 2 P.msgB)

/-- Cost of an `SMP*` protocol is nonnegative. -/
theorem cost_nonneg (P : EntangledSMPProtocol n) : 0 ≤ P.cost := by
  unfold cost
  refine le_max_of_le_left (Real.logb_nonneg (by norm_num) ?_)
  exact_mod_cast P.msgA_pos

/-- Joint probability `Pr[m_A, m_B | x, y]` of Alice and Bob's messages. -/
@[expose] noncomputable def jointProb (P : EntangledSMPProtocol n) (x y : BitString n)
    (mA : Fin P.msgA) (mB : Fin P.msgB) : ℝ :=
  (((P.alicePOVM x).effect mA ⊗ₖ (P.bobPOVM y).effect mB) * P.state).trace.re

/-- Output probability `Pr[P(x, y) = b]`. -/
@[expose] noncomputable def outputProb (P : EntangledSMPProtocol n) (x y : BitString n)
    (b : Bool) : ℝ :=
  ∑ mA : Fin P.msgA, ∑ mB : Fin P.msgB, P.jointProb x y mA mB * (P.referee mA mB b).toReal

/-- `(ε, δ)`-correctness of an `SMP*` protocol for `f` (Definition `def:SMP`, L501-505). -/
@[expose] def IsCorrect (P : EntangledSMPProtocol n) (f : BitString n → BitString n → Bool)
    (ε δ : ℝ) : Prop :=
  ∃ S : Finset (BitString n × BitString n),
    (1 - δ) * (2 : ℝ) ^ (2 * n) ≤ S.card ∧
    ∀ p ∈ S, 1 - ε ≤ P.outputProb p.1 p.2 (f p.1 p.2)

/-- Communication cost `max (log₂ |M_A|, log₂ |M_B|)` of an `SMP*` protocol. -/
theorem cost_eq (P : EntangledSMPProtocol n) :
    P.cost = max (Real.logb 2 P.msgA) (Real.logb 2 P.msgB) := rfl

/-- Joint message distribution formula for `EntangledSMPProtocol`. -/
theorem jointProb_eq (P : EntangledSMPProtocol n) (x y : BitString n)
    (mA : Fin P.msgA) (mB : Fin P.msgB) :
    P.jointProb x y mA mB =
      (((P.alicePOVM x).effect mA ⊗ₖ (P.bobPOVM y).effect mB) * P.state).trace.re := rfl

/-- Output probability formula for `EntangledSMPProtocol`. -/
theorem outputProb_eq (P : EntangledSMPProtocol n) (x y : BitString n) (b : Bool) :
    P.outputProb x y b =
      ∑ mA : Fin P.msgA, ∑ mB : Fin P.msgB,
        P.jointProb x y mA mB * (P.referee mA mB b).toReal := rfl

/-- Characterization of `(ε, δ)`-correctness for an `EntangledSMPProtocol`. -/
theorem isCorrect_iff (P : EntangledSMPProtocol n) (f : BitString n → BitString n → Bool)
    (ε δ : ℝ) :
    P.IsCorrect f ε δ ↔
      ∃ S : Finset (BitString n × BitString n),
        (1 - δ) * (2 : ℝ) ^ (2 * n) ≤ S.card ∧
        ∀ p ∈ S, 1 - ε ≤ P.outputProb p.1 p.2 (f p.1 p.2) := Iff.rfl

end EntangledSMPProtocol

/-- The `(ε, δ)`-`SMP*` complexity of `f` (Definition `def:SMP`, L508-510). -/
@[expose] noncomputable def smpStarComplexity {n : ℕ} (f : BitString n → BitString n → Bool)
    (ε δ : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ P : EntangledSMPProtocol n, P.IsCorrect f ε δ ∧ P.cost ≤ c }

/-- Any `(ε, δ)`-correct `SMP*` protocol upper-bounds `smpStarComplexity`. -/
theorem smpStarComplexity_le_of_isCorrect {n : ℕ} {f : BitString n → BitString n → Bool}
    {ε δ : ℝ} {P : EntangledSMPProtocol n} (hP : P.IsCorrect f ε δ) :
    smpStarComplexity f ε δ ≤ P.cost :=
  csInf_le ⟨0, fun _ ⟨Q, _, hQ⟩ => Q.cost_nonneg.trans hQ⟩ ⟨P, hP, le_rfl⟩

/-- `smpStarComplexity` is always nonnegative. -/
theorem smpStarComplexity_nonneg {n : ℕ} (f : BitString n → BitString n → Bool) (ε δ : ℝ) :
    0 ≤ smpStarComplexity f ε δ :=
  Real.sInf_nonneg fun _ ⟨P, _, hP⟩ => P.cost_nonneg.trans hP

/-- An entanglement-assisted one-way classical communication protocol
(Definition `def:onewaycc`, L517-525). -/
structure EntangledOneWayProtocol (n : ℕ) where
  /-- Dimension of Alice's share of the entangled state. -/
  dA : ℕ
  /-- Dimension of Bob's share of the entangled state. -/
  dB : ℕ
  /-- Shared entangled resource state `ρ_{AB}`. -/
  state : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ
  /-- `state` is a valid density matrix. -/
  isDensity : IsDensityMatrix state
  /-- Size of Alice's classical message alphabet. -/
  msgA : ℕ
  /-- Alice's message alphabet is nonempty. -/
  msgA_pos : 0 < msgA
  /-- Alice's local measurement producing `m_A` given `x`. -/
  alicePOVM : BitString n → POVM (Fin msgA) (Fin dA)
  /-- Bob's local measurement producing output bit `b` given `y` and `m_A`. -/
  bobPOVM : BitString n → Fin msgA → POVM Bool (Fin dB)

namespace EntangledOneWayProtocol

variable {n : ℕ}

/-- Message cost `log₂ |M_A|` of a one-way protocol. -/
noncomputable def cost (P : EntangledOneWayProtocol n) : ℝ :=
  Real.logb 2 P.msgA

/-- Cost of a one-way protocol is nonnegative. -/
theorem cost_nonneg (P : EntangledOneWayProtocol n) : 0 ≤ P.cost := by
  refine Real.logb_nonneg (by norm_num) ?_
  exact_mod_cast P.msgA_pos

/-- Output probability `Pr[P(x, y) = b]`. -/
noncomputable def outputProb (P : EntangledOneWayProtocol n) (x y : BitString n) (b : Bool) : ℝ :=
  ∑ mA : Fin P.msgA,
    (((P.alicePOVM x).effect mA ⊗ₖ (P.bobPOVM y mA).effect b) * P.state).trace.re

/-- `(ε, δ)`-correctness of a one-way protocol for `f` (Definition `def:onewaycc`, L518). -/
@[expose] def IsCorrect (P : EntangledOneWayProtocol n) (f : BitString n → BitString n → Bool)
    (ε δ : ℝ) : Prop :=
  ∃ S : Finset (BitString n × BitString n),
    (1 - δ) * (2 : ℝ) ^ (2 * n) ≤ S.card ∧
    ∀ p ∈ S, 1 - ε ≤ P.outputProb p.1 p.2 (f p.1 p.2)

end EntangledOneWayProtocol

/-- The `(ε, δ)`-one-way entanglement-assisted classical communication complexity
`C*_{→,(ε,δ)}(f)` (Definition `def:onewaycc`, L522-524). -/
noncomputable def oneWayStarComplexity {n : ℕ} (f : BitString n → BitString n → Bool)
    (ε δ : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ P : EntangledOneWayProtocol n, P.IsCorrect f ε δ ∧ P.cost ≤ c }

/-- Convert any `SMP*` protocol into a one-way protocol of no greater cost
(Section 2.2, first inequality of `eq:smpandoneway`, L536). -/
noncomputable def EntangledSMPProtocol.toOneWay {n : ℕ} (P : EntangledSMPProtocol n) :
    EntangledOneWayProtocol n where
  dA := P.dA
  dB := P.dB
  state := P.state
  isDensity := P.isDensity
  msgA := P.msgA
  msgA_pos := P.msgA_pos
  alicePOVM := P.alicePOVM
  bobPOVM := fun y mA =>
    { effect := fun b =>
        ∑ mB : Fin P.msgB, ((P.referee mA mB b).toReal : ℂ) • (P.bobPOVM y).effect mB
      posSemidef := fun b =>
        Matrix.posSemidef_sum Finset.univ fun mB _ => by
          have heq : ((P.referee mA mB b).toReal : ℂ) • (P.bobPOVM y).effect mB =
              (P.referee mA mB b).toReal • (P.bobPOVM y).effect mB := by
            ext i j; simp [Complex.real_smul]
          rw [heq]
          exact ((P.bobPOVM y).posSemidef mB).smul ENNReal.toReal_nonneg
      sum_effect := by
        rw [Finset.sum_comm]
        calc
          ∑ mB : Fin P.msgB, ∑ b : Bool,
              ((P.referee mA mB b).toReal : ℂ) • (P.bobPOVM y).effect mB
              = ∑ mB : Fin P.msgB,
                  (∑ b : Bool, ((P.referee mA mB b).toReal : ℂ)) • (P.bobPOVM y).effect mB := by
                refine Finset.sum_congr rfl fun mB _ => ?_
                rw [Finset.sum_smul]
          _ = ∑ mB : Fin P.msgB, (P.bobPOVM y).effect mB := by
                refine Finset.sum_congr rfl fun mB _ => ?_
                have hsum : ∑ b : Bool, (P.referee mA mB b).toReal = 1 := by
                  have h1 := (P.referee mA mB).tsum_coe
                  rw [tsum_fintype] at h1
                  have h2 := congrArg ENNReal.toReal h1
                  rw [ENNReal.toReal_sum (fun b _ => (P.referee mA mB).apply_ne_top b),
                    ENNReal.toReal_one] at h2
                  exact h2
                have hsumC : (∑ b : Bool, ((P.referee mA mB b).toReal : ℂ)) = 1 := by
                  exact_mod_cast hsum
                rw [hsumC, one_smul]
          _ = 1 := (P.bobPOVM y).sum_effect }

/-- `P.toOneWay` achieves the exact same output probabilities as `P`. -/
theorem EntangledSMPProtocol.toOneWay_outputProb {n : ℕ} (P : EntangledSMPProtocol n)
    (x y : BitString n) (b : Bool) :
    P.toOneWay.outputProb x y b = P.outputProb x y b := by
  change ∑ mA : Fin P.msgA,
      (((P.alicePOVM x).effect mA ⊗ₖ
          ∑ mB : Fin P.msgB, ((P.referee mA mB b).toReal : ℂ) • (P.bobPOVM y).effect mB) *
        P.state).trace.re =
    ∑ mA : Fin P.msgA, ∑ mB : Fin P.msgB,
      (((P.alicePOVM x).effect mA ⊗ₖ (P.bobPOVM y).effect mB) * P.state).trace.re *
        (P.referee mA mB b).toReal
  refine Finset.sum_congr rfl fun mA _ => ?_
  have hkron : (P.alicePOVM x).effect mA ⊗ₖ
      (∑ mB : Fin P.msgB, ((P.referee mA mB b).toReal : ℂ) • (P.bobPOVM y).effect mB) =
      ∑ mB : Fin P.msgB,
        ((P.referee mA mB b).toReal : ℂ) •
          ((P.alicePOVM x).effect mA ⊗ₖ (P.bobPOVM y).effect mB) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun mB _ => by ring
  rw [hkron, Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun mB _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_comm]

/-- Cost of `P.toOneWay` is at most `P.cost`. -/
theorem EntangledSMPProtocol.toOneWay_cost_le {n : ℕ} (P : EntangledSMPProtocol n) :
    P.toOneWay.cost ≤ P.cost :=
  le_max_left _ _

/-- Trivial `SMP*` protocol where Alice sends `x` and Bob sends `y` (`2^n` messages each). -/
noncomputable def trivialSMPProtocol {n : ℕ}
    (f : BitString n → BitString n → Bool) : EntangledSMPProtocol n where
  dA := 1
  dB := 1
  state := 1
  isDensity := ⟨Matrix.PosSemidef.one, by simp⟩
  msgA := 2 ^ n
  msgB := 2 ^ n
  msgA_pos := Nat.two_pow_pos n
  msgB_pos := Nat.two_pow_pos n
  alicePOVM := fun x => POVM.const (BitString.equivFin n x)
  bobPOVM := fun y => POVM.const (BitString.equivFin n y)
  referee := fun mA mB => PMF.pure (f ((BitString.equivFin n).symm mA)
    ((BitString.equivFin n).symm mB))

/-- The trivial `SMP*` protocol is `(ε, δ)`-correct for all `ε, δ ≥ 0`. -/
theorem trivialSMPProtocol_isCorrect {n : ℕ}
    (f : BitString n → BitString n → Bool) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    (trivialSMPProtocol f).IsCorrect f ε δ := by
  refine ⟨Finset.univ, ?_, ?_⟩
  · have hcard : (Finset.univ : Finset (BitString n × BitString n)).card = 2 ^ (2 * n) := by
      simp [Fintype.card_prod, two_mul, pow_add]
    rw [hcard]
    push_cast
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 * n)]
  · intro ⟨x, y⟩ _
    have hprob : (trivialSMPProtocol f).outputProb x y (f x y) = 1 := by
      unfold EntangledSMPProtocol.outputProb EntangledSMPProtocol.jointProb trivialSMPProtocol
      rw [Finset.sum_eq_single (BitString.equivFin n x)]
      · rw [Finset.sum_eq_single (BitString.equivFin n y)]
        · simp [POVM.const]
        · intro mB _ hmB; simp [POVM.const, hmB]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro mA _ hmA
        refine Finset.sum_eq_zero fun mB _ => ?_
        simp [POVM.const, hmA]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith

/-- **First inequality of Equation (`eq:smpandoneway`)**:
`C*_{→,(ε,δ)}(f) ≤ SMP*_{(ε,δ)}(f)` for all `ε, δ ≥ 0`. -/
theorem oneWayStarComplexity_le_smpStarComplexity {n : ℕ}
    (f : BitString n → BitString n → Bool) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    oneWayStarComplexity f ε δ ≤ smpStarComplexity f ε δ := by
  unfold oneWayStarComplexity smpStarComplexity
  refine csInf_le_csInf ?_ ?_ ?_
  · exact ⟨0, by rintro c ⟨P, _, hc⟩; exact P.cost_nonneg.trans hc⟩
  · exact ⟨(trivialSMPProtocol f).cost, trivialSMPProtocol f,
      trivialSMPProtocol_isCorrect f hε hδ, le_rfl⟩
  · rintro c ⟨P, ⟨S, hS_card, hS_corr⟩, hc⟩
    refine ⟨P.toOneWay, ⟨S, hS_card, fun p hp => ?_⟩, P.toOneWay_cost_le.trans hc⟩
    rw [P.toOneWay_outputProb]
    exact hS_corr p hp

/-! ### Interactive two-way entanglement-assisted classical communication protocols -/

/-- An interactive protocol tree for classical communication with shared entanglement on
Hilbert spaces `ℂ^{dA} ⊗ ℂ^{dB}` (Section 2.2, L529-531). -/
inductive TwoWayTree (n dA dB : ℕ) : Type
  | leaf (bobFinal : BitString n → POVM Bool (Fin dB))
  | aliceNode (k : ℕ) (hk : 0 < k)
      (instr : BitString n → QuantumInstrument (Fin k) (Fin dA))
      (next : Fin k → TwoWayTree n dA dB)
  | bobNode (k : ℕ) (hk : 0 < k)
      (instr : BitString n → QuantumInstrument (Fin k) (Fin dB))
      (next : Fin k → TwoWayTree n dA dB)

namespace TwoWayTree

variable {n dA dB : ℕ}

/-- Multiplicative transcript branching factor (`2^c` for a `c`-bit binary protocol). -/
noncomputable def treeFactor : TwoWayTree n dA dB → ℕ
  | leaf _ => 1
  | aliceNode k _ _ next => k * Finset.univ.sup (fun m => treeFactor (next m))
  | bobNode k _ _ next => k * Finset.univ.sup (fun m => treeFactor (next m))

/-- `treeFactor` is always at least `1`. -/
theorem one_le_treeFactor : ∀ t : TwoWayTree n dA dB, 1 ≤ t.treeFactor
  | leaf _ => le_rfl
  | aliceNode k hk _ next => by
      unfold treeFactor
      have hsub : 1 ≤ Finset.univ.sup (fun m : Fin k => treeFactor (next m)) :=
        (one_le_treeFactor (next ⟨0, hk⟩)).trans
          (Finset.le_sup (f := fun m : Fin k => treeFactor (next m)) (Finset.mem_univ _))
      exact Nat.mul_pos hk hsub
  | bobNode k hk _ next => by
      unfold treeFactor
      have hsub : 1 ≤ Finset.univ.sup (fun m : Fin k => treeFactor (next m)) :=
        (one_le_treeFactor (next ⟨0, hk⟩)).trans
          (Finset.le_sup (f := fun m : Fin k => treeFactor (next m)) (Finset.mem_univ _))
      exact Nat.mul_pos hk hsub

/-- Output probability `Pr[output = b | x, y]` starting from bipartite state `ρ`. -/
noncomputable def evalProb :
    TwoWayTree n dA dB → Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ →
      BitString n → BitString n → Bool → ℝ
  | leaf bobFinal, ρ, _, y, b =>
      (((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ (bobFinal y).effect b) * ρ).trace.re
  | aliceNode _ _ instr next, ρ, x, y, b =>
      ∑ m, evalProb (next m) ((instr x).applyLeft m ρ) x y b
  | bobNode _ _ instr next, ρ, x, y, b =>
      ∑ m, evalProb (next m) ((instr y).applyRight m ρ) x y b

/-- Signed bias `E(x, y) = Pr[output = false] - Pr[output = true]`. -/
noncomputable def evalBias (t : TwoWayTree n dA dB)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (x y : BitString n) : ℝ :=
  t.evalProb ρ x y false - t.evalProb ρ x y true

/-- Total probability `Pr[false] + Pr[true] = tr(ρ).re`. -/
theorem evalProb_add (t : TwoWayTree n dA dB) :
    ∀ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (x y : BitString n),
      t.evalProb ρ x y false + t.evalProb ρ x y true = ρ.trace.re := by
  induction t with
  | leaf bobFinal =>
    intro ρ x y
    unfold evalProb
    rw [← Complex.add_re, ← trace_add, ← add_mul, ← kronecker_add]
    have hsum : (bobFinal y).effect false + (bobFinal y).effect true = 1 := by
      have h := (bobFinal y).sum_effect
      rw [Fintype.sum_bool, add_comm] at h
      exact h
    rw [hsum, one_kronecker_one, Matrix.one_mul]
  | aliceNode k hk instr next ih =>
    intro ρ x y
    unfold evalProb
    rw [← Finset.sum_add_distrib]
    simp_rw [ih]
    have htr : ∑ m : Fin k, ((instr x).applyLeft m ρ).trace.re = ρ.trace.re := by
      have h1 (m : Fin k) : ((instr x).applyLeft m ρ).trace =
          (((instr x).dual m 1 ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) * ρ).trace := by
        simpa only [one_kronecker_one, Matrix.one_mul] using
          (instr x).trace_kronecker_applyLeft m 1 1 ρ
      rw [← Complex.re_sum]
      simp_rw [h1]
      rw [← trace_sum, ← Finset.sum_mul]
      have hsum : ∑ m : Fin k, (instr x).dual m 1 ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ) = 1 := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        rw [Matrix.sum_apply]
        simp only [kroneckerMap_apply, ← Finset.sum_mul, ← Matrix.sum_apply,
          (instr x).sum_dual_one, Matrix.one_apply]
        by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
      rw [hsum, Matrix.one_mul]
    exact htr
  | bobNode k hk instr next ih =>
    intro ρ x y
    unfold evalProb
    rw [← Finset.sum_add_distrib]
    simp_rw [ih]
    have htr : ∑ m : Fin k, ((instr y).applyRight m ρ).trace.re = ρ.trace.re := by
      have h1 (m : Fin k) : ((instr y).applyRight m ρ).trace =
          (((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ (instr y).dual m 1) * ρ).trace := by
        simpa only [one_kronecker_one, Matrix.one_mul] using
          (instr y).trace_kronecker_applyRight m 1 1 ρ
      rw [← Complex.re_sum]
      simp_rw [h1]
      rw [← trace_sum, ← Finset.sum_mul]
      have hsum : ∑ m : Fin k, (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ (instr y).dual m 1 = 1 := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        rw [Matrix.sum_apply]
        simp only [kroneckerMap_apply, ← Finset.mul_sum, ← Matrix.sum_apply,
          (instr y).sum_dual_one, Matrix.one_apply]
        by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;> simp [h1, h2]
      rw [hsum, Matrix.one_mul]
    exact htr

/-- Every `evalProb` on a positive semidefinite state is nonnegative. -/
theorem evalProb_nonneg (t : TwoWayTree n dA dB) :
    ∀ {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ}, ρ.PosSemidef →
      ∀ (x y : BitString n) (b : Bool), 0 ≤ t.evalProb ρ x y b := by
  induction t with
  | leaf bobFinal =>
    intro ρ hρ x y b
    unfold evalProb
    have hE : ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ (bobFinal y).effect b).PosSemidef :=
      Matrix.PosSemidef.one.kronecker ((bobFinal y).posSemidef b)
    exact (Complex.nonneg_iff.mp (posSemidef_mul_trace_nonneg hE hρ)).1
  | aliceNode k hk instr next ih =>
    intro ρ hρ x y b
    unfold evalProb
    refine Finset.sum_nonneg fun m _ => ih m ?_ x y b
    exact Matrix.posSemidef_sum Finset.univ fun j _ => hρ.mul_mul_conjTranspose_same _
  | bobNode k hk instr next ih =>
    intro ρ hρ x y b
    unfold evalProb
    refine Finset.sum_nonneg fun m _ => ih m ?_ x y b
    exact Matrix.posSemidef_sum Finset.univ fun j _ => hρ.mul_mul_conjTranspose_same _

/-- Exact relation between signed bias and success probability on a density matrix:
`signVal (f x y) * evalBias t ρ x y = 2 * evalProb t ρ x y (f x y) - 1`. -/
theorem signVal_mul_evalBias (t : TwoWayTree n dA dB)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : IsDensityMatrix ρ)
    (x y : BitString n) (b : Bool) :
    signVal b * t.evalBias ρ x y = 2 * t.evalProb ρ x y b - 1 := by
  have hsum := t.evalProb_add ρ x y
  rw [hρ.trace_eq_one, Complex.one_re] at hsum
  unfold evalBias
  cases b <;> simp [signVal] <;> linarith

/-! #### Leaf-decomposition factorization of interactive protocols -/

/-- Type of leaves (transcripts) of a `TwoWayTree`. -/
@[expose] def Leaf : TwoWayTree n dA dB → Type
  | leaf _ => Unit
  | aliceNode k _ _ next => Σ m : Fin k, Leaf (next m)
  | bobNode k _ _ next => Σ m : Fin k, Leaf (next m)

/-- `Fintype` instance for `Leaf t`. -/
noncomputable instance instFintypeLeaf : (t : TwoWayTree n dA dB) → Fintype (Leaf t)
  | leaf _ => inferInstanceAs (Fintype Unit)
  | aliceNode k _ _ next =>
      let _ : ∀ m, Fintype (Leaf (next m)) := fun m => instFintypeLeaf (next m)
      inferInstanceAs (Fintype (Σ m : Fin k, Leaf (next m)))
  | bobNode k _ _ next =>
      let _ : ∀ m, Fintype (Leaf (next m)) := fun m => instFintypeLeaf (next m)
      inferInstanceAs (Fintype (Σ m : Fin k, Leaf (next m)))

private theorem sum_leaf_leaf {α : Type*} [AddCommMonoid α]
    (bobFinal : BitString n → POVM Bool (Fin dB))
    (f : Leaf (leaf (dA := dA) bobFinal) → α) :
    ∑ ℓ : Leaf (leaf (dA := dA) bobFinal), f ℓ = f () := by
  have heq : instFintypeLeaf (leaf (dA := dA) bobFinal) = inferInstanceAs (Fintype Unit) :=
    Subsingleton.elim _ _
  change @Finset.sum Unit α _ (@Finset.univ Unit (instFintypeLeaf (leaf (dA := dA) bobFinal))) f =
    f ()
  rw [heq]
  exact Fintype.sum_unique (fun u : Unit => f u)

private theorem sum_leaf_aliceNode {α : Type*} [AddCommMonoid α]
    (k : ℕ) (hk : 0 < k) (instr : BitString n → QuantumInstrument (Fin k) (Fin dA))
    (next : Fin k → TwoWayTree n dA dB)
    (f : Leaf (aliceNode k hk instr next) → α) :
    ∑ ℓ : Leaf (aliceNode k hk instr next), f ℓ =
      ∑ m : Fin k, ∑ ℓ : Leaf (next m), f ⟨m, ℓ⟩ := by
  let _ : ∀ m, Fintype (Leaf (next m)) := fun m => instFintypeLeaf (next m)
  have heq : instFintypeLeaf (aliceNode k hk instr next) =
      inferInstanceAs (Fintype (Σ m : Fin k, Leaf (next m))) :=
    Subsingleton.elim _ _
  change @Finset.sum (Σ m : Fin k, Leaf (next m)) α _
    (@Finset.univ _ (instFintypeLeaf (aliceNode k hk instr next))) f = _
  rw [heq]
  exact Fintype.sum_sigma (fun p : Σ m : Fin k, Leaf (next m) => f p)

private theorem sum_leaf_bobNode {α : Type*} [AddCommMonoid α]
    (k : ℕ) (hk : 0 < k) (instr : BitString n → QuantumInstrument (Fin k) (Fin dB))
    (next : Fin k → TwoWayTree n dA dB)
    (f : Leaf (bobNode k hk instr next) → α) :
    ∑ ℓ : Leaf (bobNode k hk instr next), f ℓ =
      ∑ m : Fin k, ∑ ℓ : Leaf (next m), f ⟨m, ℓ⟩ := by
  let _ : ∀ m, Fintype (Leaf (next m)) := fun m => instFintypeLeaf (next m)
  have heq : instFintypeLeaf (bobNode k hk instr next) =
      inferInstanceAs (Fintype (Σ m : Fin k, Leaf (next m))) :=
    Subsingleton.elim _ _
  change @Finset.sum (Σ m : Fin k, Leaf (next m)) α _
    (@Finset.univ _ (instFintypeLeaf (bobNode k hk instr next))) f = _
  rw [heq]
  exact Fintype.sum_sigma (fun p : Σ m : Fin k, Leaf (next m) => f p)

/-- Alice's Heisenberg-picture PSD operator `E_{x, ℓ}` along leaf `ℓ`. -/
noncomputable def aliceOp : (t : TwoWayTree n dA dB) → BitString n → Leaf t →
    Matrix (Fin dA) (Fin dA) ℂ
  | leaf _, _, _ => 1
  | aliceNode _ _ instr next, x, ⟨m, ℓ⟩ => (instr x).dual m (aliceOp (next m) x ℓ)
  | bobNode _ _ _ next, x, ⟨m, ℓ⟩ => aliceOp (next m) x ℓ

/-- Bob's Heisenberg-picture signed bias operator `F_{y, ℓ}` along leaf `ℓ`. -/
noncomputable def bobBiasOp : (t : TwoWayTree n dA dB) → BitString n → Leaf t →
    Matrix (Fin dB) (Fin dB) ℂ
  | leaf bobFinal, y, _ => (bobFinal y).effect false - (bobFinal y).effect true
  | aliceNode _ _ _ next, y, ⟨m, ℓ⟩ => bobBiasOp (next m) y ℓ
  | bobNode _ _ instr next, y, ⟨m, ℓ⟩ => (instr y).dual m (bobBiasOp (next m) y ℓ)

/-- Bob's Heisenberg-picture total operator `T_{y, ℓ}` along leaf `ℓ`. -/
noncomputable def bobTotalOp : (t : TwoWayTree n dA dB) → BitString n → Leaf t →
    Matrix (Fin dB) (Fin dB) ℂ
  | leaf _, _, _ => 1
  | aliceNode _ _ _ next, y, ⟨m, ℓ⟩ => bobTotalOp (next m) y ℓ
  | bobNode _ _ instr next, y, ⟨m, ℓ⟩ => (instr y).dual m (bobTotalOp (next m) y ℓ)

/-- Product of Alice's branching factors along leaf `ℓ`. -/
def weightA : (t : TwoWayTree n dA dB) → Leaf t → ℕ
  | leaf _, _ => 1
  | aliceNode k _ _ next, ⟨m, ℓ⟩ => k * weightA (next m) ℓ
  | bobNode _ _ _ next, ⟨m, ℓ⟩ => weightA (next m) ℓ

/-- Product of Bob's branching factors along leaf `ℓ`. -/
def weightB : (t : TwoWayTree n dA dB) → Leaf t → ℕ
  | leaf _, _ => 1
  | aliceNode _ _ _ next, ⟨m, ℓ⟩ => weightB (next m) ℓ
  | bobNode k _ _ next, ⟨m, ℓ⟩ => k * weightB (next m) ℓ

theorem weightA_pos : ∀ (t : TwoWayTree n dA dB) (ℓ : Leaf t), 0 < weightA t ℓ
  | leaf _, _ => Nat.one_pos
  | aliceNode _ hk _ next, ⟨m, ℓ⟩ => Nat.mul_pos hk (weightA_pos (next m) ℓ)
  | bobNode _ _ _ next, ⟨m, ℓ⟩ => weightA_pos (next m) ℓ

theorem weightB_pos : ∀ (t : TwoWayTree n dA dB) (ℓ : Leaf t), 0 < weightB t ℓ
  | leaf _, _ => Nat.one_pos
  | aliceNode _ _ _ next, ⟨m, ℓ⟩ => weightB_pos (next m) ℓ
  | bobNode _ hk _ next, ⟨m, ℓ⟩ => Nat.mul_pos hk (weightB_pos (next m) ℓ)

theorem weightA_mul_weightB_le :
    ∀ (t : TwoWayTree n dA dB) (ℓ : Leaf t), weightA t ℓ * weightB t ℓ ≤ t.treeFactor
  | leaf _, _ => le_rfl
  | aliceNode k _ _ next, ⟨m, ℓ⟩ => by
      simp only [weightA, weightB, treeFactor, mul_assoc]
      exact Nat.mul_le_mul_left k ((weightA_mul_weightB_le (next m) ℓ).trans
        (Finset.le_sup (f := fun m' : Fin k => treeFactor (next m')) (Finset.mem_univ m)))
  | bobNode k _ _ next, ⟨m, ℓ⟩ => by
      simp only [weightA, weightB, treeFactor]
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left k ((weightA_mul_weightB_le (next m) ℓ).trans
        (Finset.le_sup (f := fun m' : Fin k => treeFactor (next m')) (Finset.mem_univ m)))

theorem aliceOp_posSemidef :
    ∀ (t : TwoWayTree n dA dB) (x : BitString n) (ℓ : Leaf t), (aliceOp t x ℓ).PosSemidef
  | leaf _, _, _ => Matrix.PosSemidef.one
  | aliceNode _ _ instr next, x, ⟨m, ℓ⟩ =>
      (instr x).dual_posSemidef m (aliceOp_posSemidef (next m) x ℓ)
  | bobNode _ _ _ next, x, ⟨m, ℓ⟩ => aliceOp_posSemidef (next m) x ℓ

theorem aliceOp_le_one :
    ∀ (t : TwoWayTree n dA dB) (x : BitString n) (ℓ : Leaf t), aliceOp t x ℓ ≤ 1
  | leaf _, _, _ => le_rfl
  | aliceNode _ _ instr next, x, ⟨m, ℓ⟩ =>
      (instr x).dual_le_one m (aliceOp_le_one (next m) x ℓ)
  | bobNode _ _ _ next, x, ⟨m, ℓ⟩ => aliceOp_le_one (next m) x ℓ

theorem aliceOp_sq_le :
    ∀ (t : TwoWayTree n dA dB) (x : BitString n) (ℓ : Leaf t),
      aliceOp t x ℓ * aliceOp t x ℓ ≤ aliceOp t x ℓ := by
  intro t x ℓ
  have hpsd := aliceOp_posSemidef t x ℓ
  have hle := aliceOp_le_one t x ℓ
  -- `0 ≤ A ≤ 1` implies `A² ≤ A` via `A - A² = √A (1 - A) √A ≥ 0`.
  let S := CFC.sqrt (aliceOp t x ℓ)
  have hS_h : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
  have hS_sq : S * S = aliceOp t x ℓ := CFC.sqrt_mul_sqrt_self _ hpsd.nonneg
  rw [Matrix.le_iff]
  have hfact : aliceOp t x ℓ - aliceOp t x ℓ * aliceOp t x ℓ =
      Sᴴ * (1 - aliceOp t x ℓ) * S := by
    rw [hS_h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hS_sq]
    simp only [Matrix.mul_assoc]
  rw [hfact]
  exact (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same S

theorem bobBiasOp_isHermitian :
    ∀ (t : TwoWayTree n dA dB) (y : BitString n) (ℓ : Leaf t), (bobBiasOp t y ℓ).IsHermitian
  | leaf bobFinal, y, _ =>
      ((bobFinal y).posSemidef false).isHermitian.sub ((bobFinal y).posSemidef true).isHermitian
  | aliceNode _ _ _ next, y, ⟨m, ℓ⟩ => bobBiasOp_isHermitian (next m) y ℓ
  | bobNode _ _ instr next, y, ⟨m, ℓ⟩ =>
      (instr y).dual_isHermitian m (bobBiasOp_isHermitian (next m) y ℓ)

theorem bobBiasOp_sq_le_bobTotalOp :
    ∀ (t : TwoWayTree n dA dB) (y : BitString n) (ℓ : Leaf t),
      bobBiasOp t y ℓ * bobBiasOp t y ℓ ≤ bobTotalOp t y ℓ
  | leaf bobFinal, y, _ => by
      simp only [bobBiasOp, bobTotalOp]
      have h0 := (bobFinal y).posSemidef false
      have h1 := (bobFinal y).posSemidef true
      have hsum : (bobFinal y).effect false + (bobFinal y).effect true = 1 := by
        have h := (bobFinal y).sum_effect
        rw [Fintype.sum_bool, add_comm] at h
        exact h
      -- Let `E = effect false`. Then `effect false - effect true = 2 E - 1`,
      -- and `1 - (2 E - 1)² = 4 E (1 - E) = 4 √E (1 - E) √E ≥ 0`.
      have hdiff : (bobFinal y).effect false - (bobFinal y).effect true =
          (2 : ℂ) • (bobFinal y).effect false - 1 := by
        rw [← hsum]
        ext i j; simp; ring
      have hE_le : (bobFinal y).effect false ≤ 1 := by
        rw [Matrix.le_iff, ← hsum, add_sub_cancel_left]; exact h1
      let S := CFC.sqrt ((bobFinal y).effect false)
      have hS_h : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
      have hS_sq : S * S = (bobFinal y).effect false := CFC.sqrt_mul_sqrt_self _ h0.nonneg
      rw [hdiff, Matrix.le_iff]
      have hfact : (1 : Matrix (Fin dB) (Fin dB) ℂ) -
          ((2 : ℂ) • (bobFinal y).effect false - 1) * ((2 : ℂ) • (bobFinal y).effect false - 1) =
          (4 : ℝ) • (Sᴴ * (1 - (bobFinal y).effect false) * S) := by
        have hSfact : Sᴴ * (1 - (bobFinal y).effect false) * S =
            (bobFinal y).effect false - (bobFinal y).effect false * (bobFinal y).effect false := by
          rw [hS_h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← hS_sq]
          simp only [Matrix.mul_assoc]
        rw [hSfact]
        ext i j
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply, Complex.real_smul]
        have hsum1 : ∑ x : Fin dB, (if i = x then (1 : ℂ) else 0) *
            ((bobFinal y).effect false x j) = (bobFinal y).effect false i j := by simp
        have hsum2 : ∑ x : Fin dB, (bobFinal y).effect false i x *
            (if x = j then (1 : ℂ) else 0) = (bobFinal y).effect false i j := by simp
        have hsum3 : ∑ x : Fin dB, (if i = x then (1 : ℂ) else 0) *
            (if x = j then (1 : ℂ) else 0) = if i = j then 1 else 0 := by simp
        have hEij : ∑ x : Fin dB,
            ((2 : ℂ) • (bobFinal y).effect false - 1) i x *
              ((2 : ℂ) • (bobFinal y).effect false - 1) x j =
            4 * ∑ x : Fin dB, (bobFinal y).effect false i x * (bobFinal y).effect false x j -
              4 * (bobFinal y).effect false i j + (if i = j then 1 else 0) := by
          have hexp : ∀ x : Fin dB,
              ((2 : ℂ) • (bobFinal y).effect false - 1) i x *
                ((2 : ℂ) • (bobFinal y).effect false - 1) x j =
              4 * ((bobFinal y).effect false i x * (bobFinal y).effect false x j) -
                2 * ((bobFinal y).effect false i x * (if x = j then 1 else 0)) -
                2 * ((if i = x then 1 else 0) * (bobFinal y).effect false x j) +
                ((if i = x then 1 else 0) * (if x = j then 1 else 0)) := fun x => by
            simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hsum1, hsum2, hsum3]
          ring
        rw [hEij]
        push_cast
        ring
      rw [hfact]
      exact ((Matrix.le_iff.mp hE_le).conjTranspose_mul_mul_same S).smul (by norm_num)
  | aliceNode _ _ _ next, y, ⟨m, ℓ⟩ => bobBiasOp_sq_le_bobTotalOp (next m) y ℓ
  | bobNode _ _ instr next, y, ⟨m, ℓ⟩ =>
      (instr y).dual_sq_le_dual m (bobBiasOp_isHermitian (next m) y ℓ)
        (bobBiasOp_sq_le_bobTotalOp (next m) y ℓ)

theorem sum_aliceOp_weighted :
    ∀ (t : TwoWayTree n dA dB) (x : BitString n),
      ∑ ℓ : Leaf t, ((weightB t ℓ : ℝ)⁻¹ : ℂ) • aliceOp t x ℓ = 1
  | leaf bobFinal, x => by
      rw [sum_leaf_leaf (dA := dA) bobFinal]
      simp [weightB, aliceOp]
  | aliceNode k hk instr next, x => by
      rw [sum_leaf_aliceNode k hk instr next]
      simp only [weightB, aliceOp]
      have hinner (m : Fin k) :
          ∑ ℓ : Leaf (next m), ((weightB (next m) ℓ : ℝ)⁻¹ : ℂ) •
            (instr x).dual m (aliceOp (next m) x ℓ) = (instr x).dual m 1 := by
        simp_rw [← (instr x).dual_smul, ← (instr x).dual_sum, sum_aliceOp_weighted (next m) x]
      simp_rw [hinner]
      exact (instr x).sum_dual_one
  | bobNode k hk instr next, x => by
      rw [sum_leaf_bobNode k hk instr next]
      simp only [weightB, aliceOp]
      have hinner (m : Fin k) :
          ∑ ℓ : Leaf (next m), (((k * weightB (next m) ℓ : ℕ) : ℝ)⁻¹ : ℂ) •
            aliceOp (next m) x ℓ = ((k : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ) := by
        have hfac (ℓ : Leaf (next m)) :
            (((k * weightB (next m) ℓ : ℕ) : ℝ)⁻¹ : ℂ) • aliceOp (next m) x ℓ =
              ((k : ℝ)⁻¹ : ℂ) • (((weightB (next m) ℓ : ℝ)⁻¹ : ℂ) • aliceOp (next m) x ℓ) := by
          simp only [Nat.cast_mul, mul_inv, Complex.ofReal_mul, smul_smul]
        simp_rw [hfac, ← Finset.smul_sum, sum_aliceOp_weighted (next m) x]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul]
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      rw [Complex.ofReal_natCast, mul_inv_cancel₀ hk0, one_smul]

theorem sum_bobTotalOp_weighted :
    ∀ (t : TwoWayTree n dA dB) (y : BitString n),
      ∑ ℓ : Leaf t, ((weightA t ℓ : ℝ)⁻¹ : ℂ) • bobTotalOp t y ℓ = 1
  | leaf bobFinal, y => by
      rw [sum_leaf_leaf (dA := dA) bobFinal]
      simp [weightA, bobTotalOp]
  | aliceNode k hk instr next, y => by
      rw [sum_leaf_aliceNode k hk instr next]
      simp only [weightA, bobTotalOp]
      have hinner (m : Fin k) :
          ∑ ℓ : Leaf (next m), (((k * weightA (next m) ℓ : ℕ) : ℝ)⁻¹ : ℂ) •
            bobTotalOp (next m) y ℓ = ((k : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin dB) (Fin dB) ℂ) := by
        have hfac (ℓ : Leaf (next m)) :
            (((k * weightA (next m) ℓ : ℕ) : ℝ)⁻¹ : ℂ) • bobTotalOp (next m) y ℓ =
              ((k : ℝ)⁻¹ : ℂ) • (((weightA (next m) ℓ : ℝ)⁻¹ : ℂ) • bobTotalOp (next m) y ℓ) := by
          simp only [Nat.cast_mul, mul_inv, Complex.ofReal_mul, smul_smul]
        simp_rw [hfac, ← Finset.smul_sum, sum_bobTotalOp_weighted (next m) y]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
        smul_smul]
      have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      rw [Complex.ofReal_natCast, mul_inv_cancel₀ hk0, one_smul]
  | bobNode k hk instr next, y => by
      rw [sum_leaf_bobNode k hk instr next]
      simp only [weightA, bobTotalOp]
      have hinner (m : Fin k) :
          ∑ ℓ : Leaf (next m), ((weightA (next m) ℓ : ℝ)⁻¹ : ℂ) •
            (instr y).dual m (bobTotalOp (next m) y ℓ) = (instr y).dual m 1 := by
        simp_rw [← (instr y).dual_smul, ← (instr y).dual_sum, sum_bobTotalOp_weighted (next m) y]
      simp_rw [hinner]
      exact (instr y).sum_dual_one

theorem evalBias_eq_sum_leaves (t : TwoWayTree n dA dB) :
    ∀ (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (x y : BitString n),
      t.evalBias ρ x y =
        ∑ ℓ : Leaf t, ((aliceOp t x ℓ ⊗ₖ bobBiasOp t y ℓ) * ρ).trace.re := by
  induction t with
  | leaf bobFinal =>
    intro ρ x y
    rw [sum_leaf_leaf (dA := dA) bobFinal]
    simp only [evalBias, evalProb, aliceOp, bobBiasOp]
    have hsub : (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ
        ((bobFinal y).effect false - (bobFinal y).effect true) =
        (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ (bobFinal y).effect false -
        (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ (bobFinal y).effect true := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [mul_sub]
    rw [hsub, Matrix.sub_mul, trace_sub, Complex.sub_re]
  | aliceNode k hk instr next ih =>
    intro ρ x y
    unfold evalBias evalProb
    rw [← Finset.sum_sub_distrib]
    simp_rw [show ∀ m, evalProb (next m) ((instr x).applyLeft m ρ) x y false -
      evalProb (next m) ((instr x).applyLeft m ρ) x y true =
      evalBias (next m) ((instr x).applyLeft m ρ) x y from fun _ => rfl, ih]
    rw [sum_leaf_aliceNode k hk instr next]
    simp only [aliceOp, bobBiasOp]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ℓ _ => ?_
    rw [(instr x).trace_kronecker_applyLeft]
  | bobNode k hk instr next ih =>
    intro ρ x y
    unfold evalBias evalProb
    rw [← Finset.sum_sub_distrib]
    simp_rw [show ∀ m, evalProb (next m) ((instr y).applyRight m ρ) x y false -
      evalProb (next m) ((instr y).applyRight m ρ) x y true =
      evalBias (next m) ((instr y).applyRight m ρ) x y from fun _ => rfl, ih]
    rw [sum_leaf_bobNode k hk instr next]
    simp only [aliceOp, bobBiasOp]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ℓ _ => ?_
    rw [(instr y).trace_kronecker_applyRight]

end TwoWayTree

/-- An entanglement-assisted interactive two-way classical communication protocol
(Section 2.2, L529-531). -/
structure EntangledTwoWayProtocol (n : ℕ) where
  /-- Dimension of Alice's share of the entangled state. -/
  dA : ℕ
  /-- Dimension of Bob's share of the entangled state. -/
  dB : ℕ
  /-- Shared entangled resource state `ρ_{AB}`. -/
  state : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ
  /-- `state` is a valid density matrix. -/
  isDensity : IsDensityMatrix state
  /-- Interactive protocol tree. -/
  tree : TwoWayTree n dA dB

namespace EntangledTwoWayProtocol

variable {n : ℕ}

/-- Communication cost `log₂(treeFactor)` of a two-way protocol (in bits). -/
@[expose] noncomputable def cost (P : EntangledTwoWayProtocol n) : ℝ :=
  Real.logb 2 P.tree.treeFactor

/-- Cost of a two-way protocol is nonnegative. -/
theorem cost_nonneg (P : EntangledTwoWayProtocol n) : 0 ≤ P.cost := by
  refine Real.logb_nonneg (by norm_num) ?_
  exact_mod_cast P.tree.one_le_treeFactor

/-- Output probability `Pr[P(x, y) = b]`. -/
@[expose] noncomputable def outputProb (P : EntangledTwoWayProtocol n) (x y : BitString n)
    (b : Bool) : ℝ :=
  P.tree.evalProb P.state x y b

/-- Average-case `ε`-correctness under the uniform distribution on `{0,1}^n × {0,1}^n`
(Section 2.2, L530). -/
@[expose] def IsAvgCorrect (P : EntangledTwoWayProtocol n) (f : BitString n → BitString n → Bool)
    (ε : ℝ) : Prop :=
  1 - ε ≤ (∑ x : BitString n, ∑ y : BitString n, P.outputProb x y (f x y)) / (2 : ℝ) ^ (2 * n)

/-- Worst-case `ε`-correctness on every input `(x, y) ∈ {0,1}^n × {0,1}^n`. -/
@[expose] def IsWorstCorrect (P : EntangledTwoWayProtocol n) (f : BitString n → BitString n → Bool)
    (ε : ℝ) : Prop :=
  ∀ x y : BitString n, 1 - ε ≤ P.outputProb x y (f x y)

/-- Communication cost formula `log₂(treeFactor)` for an `EntangledTwoWayProtocol`. -/
theorem cost_eq (P : EntangledTwoWayProtocol n) :
    P.cost = Real.logb 2 P.tree.treeFactor := rfl

/-- Output probability formula for an `EntangledTwoWayProtocol`. -/
theorem outputProb_eq (P : EntangledTwoWayProtocol n) (x y : BitString n) (b : Bool) :
    P.outputProb x y b = P.tree.evalProb P.state x y b := rfl

/-- Characterization of average-case correctness for an `EntangledTwoWayProtocol`. -/
theorem isAvgCorrect_iff (P : EntangledTwoWayProtocol n) (f : BitString n → BitString n → Bool)
    (ε : ℝ) :
    P.IsAvgCorrect f ε ↔
      1 - ε ≤
        (∑ x : BitString n, ∑ y : BitString n, P.outputProb x y (f x y)) / (2 : ℝ) ^ (2 * n) :=
  Iff.rfl

end EntangledTwoWayProtocol

/-- Average-case two-way entanglement-assisted classical communication complexity `C*_ε(f)`
(Section 2.2, L530). -/
@[expose] noncomputable def twoWayStarComplexity {n : ℕ} (f : BitString n → BitString n → Bool)
    (ε : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ P : EntangledTwoWayProtocol n, P.IsAvgCorrect f ε ∧ P.cost ≤ c }

/-- `twoWayStarComplexity` is always nonnegative. -/
theorem twoWayStarComplexity_nonneg {n : ℕ} (f : BitString n → BitString n → Bool) (ε : ℝ) :
    0 ≤ twoWayStarComplexity f ε :=
  Real.sInf_nonneg fun _ ⟨P, _, hP⟩ => P.cost_nonneg.trans hP

/-- Any `ε`-average-case-correct two-way protocol upper-bounds `twoWayStarComplexity`. -/
theorem twoWayStarComplexity_le_of_isAvgCorrect {n : ℕ} {f : BitString n → BitString n → Bool}
    {ε : ℝ} {P : EntangledTwoWayProtocol n} (hP : P.IsAvgCorrect f ε) :
    twoWayStarComplexity f ε ≤ P.cost :=
  csInf_le ⟨0, fun _ ⟨Q, _, hQ⟩ => Q.cost_nonneg.trans hQ⟩ ⟨P, hP, le_rfl⟩

/-- Lower-bound principle for `twoWayStarComplexity`: if some average-case-correct protocol exists
and every such protocol has cost `≥ B`, then `B ≤ twoWayStarComplexity f ε`. -/
theorem le_twoWayStarComplexity_of_forall {n : ℕ} {f : BitString n → BitString n → Bool}
    {ε B : ℝ} (hne : ∃ P : EntangledTwoWayProtocol n, P.IsAvgCorrect f ε)
    (hB : ∀ P : EntangledTwoWayProtocol n, P.IsAvgCorrect f ε → B ≤ P.cost) :
    B ≤ twoWayStarComplexity f ε := by
  obtain ⟨P₀, hP₀⟩ := hne
  exact le_csInf ⟨P₀.cost, P₀, hP₀, le_rfl⟩ fun _ ⟨P, hP, hc⟩ => (hB P hP).trans hc

/-- Worst-case two-way entanglement-assisted classical communication complexity
`C*_{ε, worst}(f)`. -/
@[expose] noncomputable def twoWayStarWorstComplexity {n : ℕ} (f : BitString n → BitString n → Bool)
    (ε : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ P : EntangledTwoWayProtocol n, P.IsWorstCorrect f ε ∧ P.cost ≤ c }

/-- Lower-bound principle for `twoWayStarWorstComplexity`. -/
theorem le_twoWayStarWorstComplexity_of_forall {n : ℕ} {f : BitString n → BitString n → Bool}
    {ε B : ℝ} (hne : ∃ P : EntangledTwoWayProtocol n, P.IsWorstCorrect f ε)
    (hB : ∀ P : EntangledTwoWayProtocol n, P.IsWorstCorrect f ε → B ≤ P.cost) :
    B ≤ twoWayStarWorstComplexity f ε := by
  obtain ⟨P₀, hP₀⟩ := hne
  exact le_csInf ⟨P₀.cost, P₀, hP₀, le_rfl⟩ fun _ ⟨P, hP, hc⟩ => (hB P hP).trans hc

/-- Embed any one-way protocol as a depth-1 two-way protocol of equal cost. -/
noncomputable def EntangledOneWayProtocol.toTwoWay {n : ℕ} (P : EntangledOneWayProtocol n) :
    EntangledTwoWayProtocol n where
  dA := P.dA
  dB := P.dB
  state := P.state
  isDensity := P.isDensity
  tree := TwoWayTree.aliceNode P.msgA P.msgA_pos
    (fun x => QuantumInstrument.ofPOVM (P.alicePOVM x))
    (fun mA => TwoWayTree.leaf (fun y => P.bobPOVM y mA))

theorem EntangledOneWayProtocol.toTwoWay_outputProb {n : ℕ} (P : EntangledOneWayProtocol n)
    (x y : BitString n) (b : Bool) :
    P.toTwoWay.outputProb x y b = P.outputProb x y b := by
  unfold EntangledTwoWayProtocol.outputProb EntangledOneWayProtocol.outputProb toTwoWay
  simp only [TwoWayTree.evalProb]
  refine Finset.sum_congr rfl fun mA _ => ?_
  rw [QuantumInstrument.trace_kronecker_applyLeft, QuantumInstrument.dual_ofPOVM_one]

theorem EntangledOneWayProtocol.toTwoWay_cost {n : ℕ} (P : EntangledOneWayProtocol n) :
    P.toTwoWay.cost = P.cost := by
  unfold EntangledTwoWayProtocol.cost EntangledOneWayProtocol.cost toTwoWay TwoWayTree.treeFactor
  have hsup : Finset.univ.sup (fun m : Fin P.msgA =>
      (@TwoWayTree.leaf n P.dA P.dB (fun y => P.bobPOVM y m)).treeFactor) = 1 := by
    apply le_antisymm
    · exact Finset.sup_le fun _ _ => le_rfl
    · exact Finset.le_sup (f := fun m : Fin P.msgA =>
        (@TwoWayTree.leaf n P.dA P.dB (fun y => P.bobPOVM y m)).treeFactor)
        (Finset.mem_univ ⟨0, P.msgA_pos⟩)
  simp [hsup]

/-- **Second inequality of Equation (`eq:smpandoneway`) and Section 2.2 Remark (L539-541)**:
If `P` is `(ε, δ)`-correct in the one-way model (with `0 ≤ ε ≤ 1`, `0 ≤ δ ≤ 1`), then `P.toTwoWay`
is average-case `ε'`-correct for `ε' = δ + (1 - δ) * ε`. -/
theorem EntangledOneWayProtocol.toTwoWay_isAvgCorrect {n : ℕ}
    {P : EntangledOneWayProtocol n} {f : BitString n → BitString n → Bool} {ε δ : ℝ}
    (hε1 : ε ≤ 1) (hP : P.IsCorrect f ε δ) :
    P.toTwoWay.IsAvgCorrect f (δ + (1 - δ) * ε) := by
  obtain ⟨S, hS_card, hS_corr⟩ := hP
  unfold EntangledTwoWayProtocol.IsAvgCorrect
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  rw [le_div_iff₀ hpow]
  have hnn (p : BitString n × BitString n) : 0 ≤ P.toTwoWay.outputProb p.1 p.2 (f p.1 p.2) :=
    P.toTwoWay.tree.evalProb_nonneg P.isDensity.posSemidef p.1 p.2 (f p.1 p.2)
  have hsum_ge : (S.card : ℝ) * (1 - ε) ≤
      ∑ x : BitString n, ∑ y : BitString n, P.toTwoWay.outputProb x y (f x y) := by
    rw [← Fintype.sum_prod_type (f := fun p : BitString n × BitString n =>
      P.toTwoWay.outputProb p.1 p.2 (f p.1 p.2))]
    calc
      (S.card : ℝ) * (1 - ε) = ∑ _p ∈ S, (1 - ε) := by simp [nsmul_eq_mul]; ring
      _ ≤ ∑ p ∈ S, P.toTwoWay.outputProb p.1 p.2 (f p.1 p.2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [P.toTwoWay_outputProb]
            exact hS_corr p hp
      _ ≤ ∑ p : BitString n × BitString n, P.toTwoWay.outputProb p.1 p.2 (f p.1 p.2) :=
            Finset.sum_le_univ_sum_of_nonneg hnn
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε1
  have hmul := mul_le_mul_of_nonneg_right hS_card h1ε
  have halg : (1 - (δ + (1 - δ) * ε)) * (2 : ℝ) ^ (2 * n) =
      (1 - δ) * (2 : ℝ) ^ (2 * n) * (1 - ε) := by ring
  linarith

/-- **Second inequality of Equation (`eq:smpandoneway`)**:
`C*_{δ + (1 - δ) ε}(f) ≤ C*_{→,(ε,δ)}(f)`. -/
theorem twoWayStarComplexity_le_oneWayStarComplexity {n : ℕ}
    (f : BitString n → BitString n → Bool) {ε δ : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hδ0 : 0 ≤ δ) :
    twoWayStarComplexity f (δ + (1 - δ) * ε) ≤ oneWayStarComplexity f ε δ := by
  unfold twoWayStarComplexity oneWayStarComplexity
  refine csInf_le_csInf ?_ ?_ ?_
  · exact ⟨0, by rintro c ⟨P, _, hc⟩; exact P.cost_nonneg.trans hc⟩
  · exact ⟨(trivialSMPProtocol f).toOneWay.cost, (trivialSMPProtocol f).toOneWay,
      by
        obtain ⟨S, hSc, hSp⟩ := trivialSMPProtocol_isCorrect f hε0 hδ0
        exact ⟨S, hSc, fun p hp => by
          rw [EntangledSMPProtocol.toOneWay_outputProb]; exact hSp p hp⟩, le_rfl⟩
  · rintro c ⟨P, hP, hc⟩
    exact ⟨P.toTwoWay, P.toTwoWay_isAvgCorrect hε1 hP, P.toTwoWay_cost.le.trans hc⟩

/-- Worst-case reduction (`δ = 0`): `C*_{ε, worst}(f) ≤ C*_{→,(ε,0)}(f)`. -/
theorem twoWayStarWorstComplexity_le_oneWayStarComplexity {n : ℕ}
    (f : BitString n → BitString n → Bool) {ε : ℝ} (hε0 : 0 ≤ ε) :
    twoWayStarWorstComplexity f ε ≤ oneWayStarComplexity f ε 0 := by
  unfold twoWayStarWorstComplexity oneWayStarComplexity
  refine csInf_le_csInf ?_ ?_ ?_
  · exact ⟨0, by rintro c ⟨P, _, hc⟩; exact P.cost_nonneg.trans hc⟩
  · exact ⟨(trivialSMPProtocol f).toOneWay.cost, (trivialSMPProtocol f).toOneWay,
      by
        obtain ⟨S, hSc, hSp⟩ := trivialSMPProtocol_isCorrect f hε0 le_rfl
        exact ⟨S, hSc, fun p hp => by
          rw [EntangledSMPProtocol.toOneWay_outputProb]; exact hSp p hp⟩, le_rfl⟩
  · rintro c ⟨P, ⟨S, hSc, hSp⟩, hc⟩
    have hSuniv : S = Finset.univ := by
      have hcard_univ : (Finset.univ : Finset (BitString n × BitString n)).card = 2 ^ (2 * n) := by
        simp [Fintype.card_prod, two_mul, pow_add]
      have hle : (2 ^ (2 * n) : ℕ) ≤ S.card := by
        have h1 : ((2 ^ (2 * n) : ℕ) : ℝ) ≤ (S.card : ℝ) := by
          simpa using hSc
        exact_mod_cast h1
      exact Finset.eq_univ_of_card S (le_antisymm (hcard_univ ▸ Finset.card_le_univ S) hle |>.trans
        hcard_univ.symm)
    refine ⟨P.toTwoWay, fun x y => ?_, P.toTwoWay_cost.le.trans hc⟩
    rw [P.toTwoWay_outputProb]
    exact hSp (x, y) (hSuniv ▸ Finset.mem_univ _)


end Papers.arxiv_2402_18648
