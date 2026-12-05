module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Gilad Gour, Xin Wang, Lei
   Zhang, Chenghong Zhu, "Physical Implementability for Reversible Magic State Manipulation",
   arXiv:2405.17356, https://arxiv.org/abs/2405.17356. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17356.ChoiAndMaps
public import Papers.arxiv_2405_17356.DiscreteWigner

import CslibFrontier.Foundations.Quantum.Bell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stochastic Wigner Formalism, Lemma 1, and Proposition 1

Formalization of Section 3 (`sec:sto_form`, `main.tex:597-658`) and the stochastic
characterization of `PWPq` operations in Section 4 (`prop:stochastic formalism`,
`main.tex:661-679`, Fig. 1 `main.tex:693-695`) of Yu-Ao Chen, Gilad Gour, Xin Wang, Lei Zhang,
and Chenghong Zhu, *Physical Implementability for Reversible Magic State Manipulation*
(`arXiv:2405.17356`).

## Main definitions

* `stochasticWignerVec`, `stochasticWignerMatrix`, `ofStochasticWignerMatrix`: single-qudit
  stochastic Wigner vector `W_X`, stochastic Wigner transition matrix `W_𝒩` (Definition 1,
  `main.tex:602-608`), and inverse reconstruction `W ↦ 𝒩`.
* `tensorStochasticWignerVec`, `tensorStochasticWignerMatrix`, `ofTensorStochasticWignerMatrix`:
  composite odd-dimensional versions on `⨂_i ℋ_{d_i}`.
* `IsCompletelyPWP`, `IsPWPq`, `IsCPTPPWP` (and composite `TensorIsCompletelyPWP`,
  `TensorIsPWPq`): operations completely preserving positive Wigner functions.
* `IsColStochastic`, `IsRealColStochastic`: rectangular column-stochastic matrices over `ℂ` and `ℝ`.

## Main results

* `stochasticWignerMatrix_eq_choi`: Choi representation (`main.tex:606`),
  `(W_𝒩)_{v, u} = (1 / d_B) Tr[((A_A^u)ᵀ ⊗ A_B^v) 𝒥_𝒩]`.
* **Lemma 1 (`lem:sto Wigner properties`, `main.tex:610-618`)**, for both single odd-dimensional
  qudits and composite odd-dimensional systems:
  1. `stochasticWignerMatrix_mulVec`: `W_𝒩 *ᵥ W_X = W_{𝒩(X)}`.
  2. `stochasticWignerVec_real_iff_isHermitian`: `W_X` is real iff `X` is Hermitian.
  3. `stochasticWignerMatrix_real_iff_isHermitianPreserving`: `W_𝒩` is real iff `𝒩` is HP.
  4. `posSemidef_iff_inner_stochasticWignerVec_nonneg`: `X ⪰ 0` iff
     `⟨W_X, W_{|ψ⟩⟨ψ|}⟩ ≥ 0` for every unit vector `ψ` (via the exact Hilbert–Schmidt identity
     `Tr[Xᴴ Y] = d · ⟨W_X, W_Y⟩`).
* `isCompletelyPWP_iff_stochasticWignerMatrix_nonneg`: complete positivity-preservation of Wigner
  functions on quantum states is equivalent to entrywise non-negativity `W_𝒩 ≥ 0` (using the
  maximally entangled state `Cslib.Quantum.maxEntangled`).
* **Proposition 1 (`prop:stochastic formalism`, `main.tex:666-679`)**: `isPWPq_iff_colStochastic`
  and `tensorIsPWPq_iff_colStochastic` — `𝒩` is `PWPq` iff `W_𝒩` is column stochastic.
* `magicMana_le_of_isPWPq`: monotonicity of magic mana under `PWPq` operations (`main.tex:585`).
-/

public section

namespace Papers.arxiv_2405_17356

open Matrix Finset ZMod Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Column-stochastic matrices (rectangular) -/

/-- A complex matrix `W` is **column stochastic** if every entry is real and non-negative
(`0 ≤ W v u` in `ComplexOrder`) and every column sums to `1` (`main.tex:667`, `main.tex:678`). -/
structure IsColStochastic {m n : Type*} [Fintype m] (W : Matrix m n ℂ) : Prop where
  /-- Every entry is real and non-negative. -/
  nonneg : ∀ v u, (0 : ℂ) ≤ W v u
  /-- Every column sums to `1`. -/
  colSum : ∀ u, ∑ v : m, W v u = 1

/-- A real matrix `W` is **column stochastic** if every entry is non-negative and every column
sums to `1`. -/
structure IsRealColStochastic {m n : Type*} [Fintype m] (W : Matrix m n ℝ) : Prop where
  /-- Every entry is non-negative. -/
  nonneg : ∀ v u, 0 ≤ W v u
  /-- Every column sums to `1`. -/
  colSum : ∀ u, ∑ v : m, W v u = 1

/-- Lifting a real matrix into `ℂ` preserves column stochasticity. -/
theorem isColStochastic_map_ofReal_iff {m n : Type*} [Fintype m] (W : Matrix m n ℝ) :
    IsColStochastic (W.map Complex.ofReal) ↔ IsRealColStochastic W := by
  constructor
  · rintro ⟨hnn, hsum⟩
    refine ⟨fun v u => Complex.zero_le_real.mp (hnn v u), fun u => ?_⟩
    have h := congrArg Complex.re (hsum u)
    simpa [Matrix.map_apply] using h
  · rintro ⟨hnn, hsum⟩
    refine ⟨fun v u => Complex.zero_le_real.mpr (hnn v u), fun u => ?_⟩
    simp only [Matrix.map_apply, ← Complex.ofReal_sum, hsum u, Complex.ofReal_one]

/-- Extracting the real part of a complex column-stochastic matrix yields a real column-stochastic
matrix whose complex lift equals the original matrix. -/
theorem IsColStochastic.eq_map_ofReal_re {m n : Type*} [Fintype m] {W : Matrix m n ℂ}
    (hW : IsColStochastic W) :
    W = (W.map Complex.re).map Complex.ofReal ∧ IsRealColStochastic (W.map Complex.re) := by
  have heq : W = (W.map Complex.re).map Complex.ofReal := by
    ext v u
    have h := Complex.le_def.mp (hW.nonneg v u)
    exact Complex.ext rfl (by simp [h.2.symm])
  refine ⟨heq, (isColStochastic_map_ofReal_iff _).mp (heq ▸ hW)⟩

/-! ### Single-qudit Definition 1 and Lemma 1 -/

/-- **Definition 1 (`main.tex:603`)**: the stochastic Wigner representation vector `W_X` of a
single odd-dimensional operator `X ∈ ℂ^{d × d}`. -/
noncomputable def stochasticWignerVec (d : ℕ) [NeZero d] (X : Matrix (ZMod d) (ZMod d) ℂ) :
    (ZMod d × ZMod d) → ℂ :=
  wignerFunc d X

/-- Entry evaluation of `stochasticWignerVec`. -/
theorem stochasticWignerVec_apply (d : ℕ) [NeZero d] (X : Matrix (ZMod d) (ZMod d) ℂ)
    (u : ZMod d × ZMod d) :
    stochasticWignerVec d X u = wignerFunc d X u := by rfl

/-- **Definition 1 (`main.tex:606`)**: the stochastic Wigner representation matrix `W_𝒩` of a
linear map `𝒩 : ℂ^{d_A × d_A} →ₗ[ℂ] ℂ^{d_B × d_B}`. -/
noncomputable def stochasticWignerMatrix (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) :
    Matrix (ZMod dB × ZMod dB) (ZMod dA × ZMod dA) ℂ :=
  Matrix.of fun v u => wignerFunc dB (N (phaseSpacePoint dA u)) v

/-- Entry evaluation of `stochasticWignerMatrix` (`main.tex:571`). -/
theorem stochasticWignerMatrix_apply (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ)
    (v : ZMod dB × ZMod dB) (u : ZMod dA × ZMod dA) :
    stochasticWignerMatrix dA dB N v u = wignerFunc dB (N (phaseSpacePoint dA u)) v := by rfl

/-- Choi formula for the stochastic Wigner matrix (`main.tex:606`, Eq. `eqn:sto Wigner function`):
`(W_𝒩)_{v, u} = (1 / d_B) Tr[((A_A^u)ᵀ ⊗ A_B^v) 𝒥_𝒩]`. -/
theorem stochasticWignerMatrix_eq_choi (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ)
    (v : ZMod dB × ZMod dB) (u : ZMod dA × ZMod dA) :
    stochasticWignerMatrix dA dB N v u =
      ((dB : ℂ)⁻¹) * (((phaseSpacePoint dA u)ᵀ ⊗ₖ phaseSpacePoint dB v) * choiMatrix N).trace := by
  rw [stochasticWignerMatrix_apply, wignerFunc_eq_trace, trace_kronecker_transpose_choiMatrix]

/-- Linearity of `stochasticWignerMatrix` (addition). -/
theorem stochasticWignerMatrix_add (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (N₁ N₂ : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) :
    stochasticWignerMatrix dA dB (N₁ + N₂) =
      stochasticWignerMatrix dA dB N₁ + stochasticWignerMatrix dA dB N₂ := by
  ext v u
  simp [stochasticWignerMatrix_apply, wignerFunc_add]

/-- Linearity of `stochasticWignerMatrix` (subtraction). -/
theorem stochasticWignerMatrix_sub (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (N₁ N₂ : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) :
    stochasticWignerMatrix dA dB (N₁ - N₂) =
      stochasticWignerMatrix dA dB N₁ - stochasticWignerMatrix dA dB N₂ := by
  ext v u
  simp [stochasticWignerMatrix_apply, wignerFunc_sub]

/-- Linearity of `stochasticWignerMatrix` (scalar multiplication). -/
theorem stochasticWignerMatrix_smul (dA dB : ℕ) [NeZero dA] [NeZero dB] (c : ℂ)
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) :
    stochasticWignerMatrix dA dB (c • N) = c • stochasticWignerMatrix dA dB N := by
  ext v u
  simp [stochasticWignerMatrix_apply, wignerFunc_smul]

/-- Linearity of `stochasticWignerMatrix` (finite sum). -/
theorem stochasticWignerMatrix_sum (dA dB : ℕ) [NeZero dA] [NeZero dB] {α : Type*} (s : Finset α)
    (N : α → Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) :
    stochasticWignerMatrix dA dB (∑ a ∈ s, N a) =
      ∑ a ∈ s, stochasticWignerMatrix dA dB (N a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext v u
    simp [stochasticWignerMatrix_apply, wignerFunc_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, stochasticWignerMatrix_add, ih, Finset.sum_insert ha]

/-- Inverse of `stochasticWignerMatrix`: reconstructs the linear map `𝒩` from a transition matrix
`W` on phase space. -/
noncomputable def ofStochasticWignerMatrix (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (W : Matrix (ZMod dB × ZMod dB) (ZMod dA × ZMod dA) ℂ) :
    Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ where
  toFun X := ∑ v : ZMod dB × ZMod dB, (W *ᵥ stochasticWignerVec dA X) v • phaseSpacePoint dB v
  map_add' X Y := by
    have hvec : stochasticWignerVec dA (X + Y) =
        stochasticWignerVec dA X + stochasticWignerVec dA Y := by
      ext u; exact wignerFunc_add dA X Y u
    rw [hvec, mulVec_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by rw [Pi.add_apply, add_smul]
  map_smul' c X := by
    have hvec : stochasticWignerVec dA (c • X) = c • stochasticWignerVec dA X := by
      ext u; exact wignerFunc_smul dA c X u
    rw [hvec, mulVec_smul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- Applying `stochasticWignerMatrix` after `ofStochasticWignerMatrix` recovers `W`. -/
theorem stochasticWignerMatrix_ofStochasticWignerMatrix {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB) (W : Matrix (ZMod dB × ZMod dB) (ZMod dA × ZMod dA) ℂ) :
    stochasticWignerMatrix dA dB (ofStochasticWignerMatrix dA dB W) = W := by
  ext v u
  rw [stochasticWignerMatrix_apply]
  change wignerFunc dB
      (∑ v' : ZMod dB × ZMod dB,
        (W *ᵥ stochasticWignerVec dA (phaseSpacePoint dA u)) v' • phaseSpacePoint dB v') v = W v u
  rw [wignerFunc_sum]
  simp_rw [wignerFunc_smul, wignerFunc_phaseSpacePoint hdB v]
  rw [Finset.sum_eq_single v (fun v' _ hv' => by simp [Ne.symm hv']) (by simp)]
  simp only [ite_true, mul_one, mulVec, dotProduct, stochasticWignerVec_apply,
    wignerFunc_phaseSpacePoint hdA _ u]
  rw [Finset.sum_eq_single u (fun u' _ hu' => by simp [hu']) (by simp)]
  simp

/-- **Lemma 1, Part 1 (`lem:sto Wigner properties`, `main.tex:613`)**: `W_𝒩 W_X = W_{𝒩(X)}`. -/
theorem stochasticWignerMatrix_mulVec {dA dB : ℕ} [NeZero dA] [NeZero dB] (hdA : Odd dA)
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ)
    (X : Matrix (ZMod dA) (ZMod dA) ℂ) :
    stochasticWignerMatrix dA dB N *ᵥ stochasticWignerVec dA X =
      stochasticWignerVec dB (N X) := by
  ext v
  simp only [mulVec, dotProduct, stochasticWignerMatrix_apply, stochasticWignerVec_apply]
  conv_rhs => rw [eq_sum_wignerFunc_smul_phaseSpacePoint hdA X]
  rw [map_sum, wignerFunc_sum]
  refine Finset.sum_congr rfl fun u _ => by rw [map_smul, wignerFunc_smul, mul_comm]

/-- Recovering `𝒩` from `W_𝒩`. -/
theorem ofStochasticWignerMatrix_stochasticWignerMatrix {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) :
    ofStochasticWignerMatrix dA dB (stochasticWignerMatrix dA dB N) = N := by
  ext X j k
  change (∑ v : ZMod dB × ZMod dB,
    (stochasticWignerMatrix dA dB N *ᵥ stochasticWignerVec dA X) v • phaseSpacePoint dB v) j k =
    N X j k
  rw [stochasticWignerMatrix_mulVec hdA N X]
  exact congr_fun (congr_fun (eq_sum_wignerFunc_smul_phaseSpacePoint hdB (N X)).symm j) k

/-- **Lemma 1, Part 2 (`lem:sto Wigner properties`, `main.tex:614`)**: `W_X` is real iff `X` is
Hermitian. -/
theorem stochasticWignerVec_real_iff_isHermitian {d : ℕ} [NeZero d] (hd : Odd d)
    (X : Matrix (ZMod d) (ZMod d) ℂ) :
    (∀ u : ZMod d × ZMod d, (stochasticWignerVec d X u).im = 0) ↔ X.IsHermitian := by
  constructor
  · intro hreal
    rw [eq_sum_wignerFunc_smul_phaseSpacePoint hd X]
    change (∑ u : ZMod d × ZMod d, wignerFunc d X u • phaseSpacePoint d u)ᴴ =
      ∑ u : ZMod d × ZMod d, wignerFunc d X u • phaseSpacePoint d u
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [conjTranspose_smul, (phaseSpacePoint_isHermitian hd u).eq]
    congr 1
    have him : (wignerFunc d X u).im = 0 := hreal u
    exact Complex.ext rfl (by simp [him])
  · intro hH u
    rw [stochasticWignerVec_apply]
    have hconj : star (wignerFunc d X u) = wignerFunc d X u := by
      rw [wignerFunc_eq_trace, star_mul']
      congr 1
      · simp
      · rw [← trace_conjTranspose, conjTranspose_mul, hH.eq,
          (phaseSpacePoint_isHermitian hd u).eq, trace_mul_comm]
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith

/-- **Lemma 1, Part 3 (`lem:sto Wigner properties`, `main.tex:615`)**: `W_𝒩` is real iff `𝒩` is
Hermitian-preserving. -/
theorem stochasticWignerMatrix_real_iff_isHermitianPreserving {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) :
    (∀ v u, (stochasticWignerMatrix dA dB N v u).im = 0) ↔ IsHermitianPreserving N := by
  rw [isHermitianPreserving_iff]
  constructor
  · intro hreal X hX
    rw [← stochasticWignerVec_real_iff_isHermitian hdB, ← stochasticWignerMatrix_mulVec hdA N X]
    intro v
    have hXreal : ∀ u, (stochasticWignerVec dA X u).im = 0 :=
      (stochasticWignerVec_real_iff_isHermitian hdA X).mpr hX
    simp only [mulVec, dotProduct, Complex.im_sum, Complex.mul_im]
    exact Finset.sum_eq_zero fun u _ => by rw [hreal v u, hXreal u]; ring
  · intro hHP v u
    exact (stochasticWignerVec_real_iff_isHermitian hdB (N (phaseSpacePoint dA u))).mpr
      (hHP _ (phaseSpacePoint_isHermitian hdA u)) v

/-- Exact Hilbert–Schmidt trace identity in the discrete Wigner basis:
`Tr[Xᴴ Y] = d · ⟨W_X, W_Y⟩` (clarifying the factor `d` omitted at `main.tex:650`). -/
theorem trace_conjTranspose_mul_eq_dim_mul_dotProduct {d : ℕ} [NeZero d] (hd : Odd d)
    (X Y : Matrix (ZMod d) (ZMod d) ℂ) :
    (Xᴴ * Y).trace =
      (d : ℂ) * (star (stochasticWignerVec d X) ⬝ᵥ stochasticWignerVec d Y) := by
  conv_lhs =>
    rw [eq_sum_wignerFunc_smul_phaseSpacePoint hd X, eq_sum_wignerFunc_smul_phaseSpacePoint hd Y]
  rw [conjTranspose_sum, Matrix.sum_mul, trace_sum, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [conjTranspose_smul, (phaseSpacePoint_isHermitian hd u).eq, Matrix.smul_mul, trace_smul,
    Matrix.mul_sum, trace_sum]
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, trace_phaseSpacePoint_mul hd u]
  rw [Finset.sum_eq_single u (fun v _ hv => by rw [ite_eq_right (Ne.symm hv), mul_zero]) (by simp)]
  rw [ite_eq_left rfl, Pi.star_apply, stochasticWignerVec_apply, stochasticWignerVec_apply]
  ring

/-- **Lemma 1, Part 4 (`lem:sto Wigner properties`, `main.tex:616`)**: `X` is positive semidefinite
iff `⟨W_X, W_{|ψ⟩⟨ψ|}⟩ ≥ 0` (in `ComplexOrder`) for every quantum state `|ψ⟩`. -/
theorem posSemidef_iff_inner_stochasticWignerVec_nonneg {d : ℕ} [NeZero d] (hd : Odd d)
    (X : Matrix (ZMod d) (ZMod d) ℂ) :
    X.PosSemidef ↔
      ∀ ψ : EuclideanSpace ℂ (ZMod d), ‖ψ‖ = 1 →
        (0 : ℂ) ≤ star (stochasticWignerVec d X) ⬝ᵥ stochasticWignerVec d (pureState ψ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_inv_pos : (0 : ℂ) ≤ (((d : ℝ)⁻¹ : ℝ) : ℂ) :=
    Complex.zero_le_real.mpr (inv_nonneg.mpr (le_of_lt hd_pos))
  have hd_nonneg : (0 : ℂ) ≤ (d : ℂ) := Complex.zero_le_real.mpr (le_of_lt hd_pos)
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hrel (ψ : EuclideanSpace ℂ (ZMod d)) :
      (0 : ℂ) ≤ star (stochasticWignerVec d X) ⬝ᵥ stochasticWignerVec d (pureState ψ) ↔
        (0 : ℂ) ≤ (X * pureState ψ).trace := by
    have htr := trace_conjTranspose_mul_eq_dim_mul_dotProduct hd X (pureState ψ)
    have hstar_tr : star (Xᴴ * pureState ψ).trace = (X * pureState ψ).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
        (posSemidef_pureState ψ).isHermitian.eq, trace_mul_comm]
    have hnonneg_star {z : ℂ} : (0 : ℂ) ≤ star z ↔ (0 : ℂ) ≤ z := by
      simp only [Complex.le_def, Complex.zero_re, Complex.zero_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im, zero_eq_neg]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.symm⟩⟩
    constructor
    · intro h
      rw [← hstar_tr, hnonneg_star, htr]
      exact mul_nonneg hd_nonneg h
    · intro h
      have h1 : (0 : ℂ) ≤ (Xᴴ * pureState ψ).trace := by
        rwa [← hnonneg_star, hstar_tr]
      rw [htr] at h1
      have h2 := mul_nonneg hd_inv_pos h1
      simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_assoc,
        inv_mul_cancel₀ hd0, one_mul] using h2
  rw [posSemidef_iff_forall_unit_pureState]
  exact ⟨fun h ψ hψ => (hrel ψ).mpr (h ψ hψ), fun h ψ hψ => (hrel ψ).mp (h ψ hψ)⟩

/-! ### Bipartite Wigner function, `IsCompletelyPWP`, `IsPWPq`, and Proposition 1 -/

/-- Bipartite discrete Wigner function on `ℋ_{d_R} ⊗ ℋ_{d_A}`. -/
noncomputable def bipartiteWignerFunc (dR dA : ℕ) [NeZero dR] [NeZero dA]
    (ρ : Matrix (ZMod dR × ZMod dA) (ZMod dR × ZMod dA) ℂ)
    (uR : ZMod dR × ZMod dR) (uA : ZMod dA × ZMod dA) : ℂ :=
  (((dR * dA : ℕ) : ℂ)⁻¹) * ((phaseSpacePoint dR uR ⊗ₖ phaseSpacePoint dA uA) * ρ).trace

/-- Bipartite Wigner function factors on Kronecker products. -/
private theorem bipartiteWignerFunc_kronecker (dR dA : ℕ) [NeZero dR] [NeZero dA]
    (X : Matrix (ZMod dR) (ZMod dR) ℂ) (Y : Matrix (ZMod dA) (ZMod dA) ℂ)
    (uR : ZMod dR × ZMod dR) (uA : ZMod dA × ZMod dA) :
    bipartiteWignerFunc dR dA (X ⊗ₖ Y) uR uA = wignerFunc dR X uR * wignerFunc dA Y uA := by
  rw [bipartiteWignerFunc, ← mul_kronecker_mul, trace_kronecker, wignerFunc_eq_trace,
    wignerFunc_eq_trace, Nat.cast_mul, mul_inv]
  ring

/-- Operator expansion on a bipartite odd-dimensional system `ℋ_{d_R} ⊗ ℋ_{d_A}`:
`ρ = ∑ uR, ∑ uA, 𝒲_ρ(uR, uA) • (A_R^{uR} ⊗ A_A^{uA})`. -/
theorem eq_sum_bipartiteWignerFunc {dR dA : ℕ} [NeZero dR] [NeZero dA] (hdR : Odd dR) (hdA : Odd dA)
    (ρ : Matrix (ZMod dR × ZMod dA) (ZMod dR × ZMod dA) ℂ) :
    ρ = ∑ uR : ZMod dR × ZMod dR, ∑ uA : ZMod dA × ZMod dA,
      bipartiteWignerFunc dR dA ρ uR uA • (phaseSpacePoint dR uR ⊗ₖ phaseSpacePoint dA uA) := by
  have hsingle (aR bR : ZMod dR) (aA bA : ZMod dA) :
      Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ) =
        ∑ uR : ZMod dR × ZMod dR, ∑ uA : ZMod dA × ZMod dA,
          bipartiteWignerFunc dR dA
            (Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ)) uR uA •
            (phaseSpacePoint dR uR ⊗ₖ phaseSpacePoint dA uA) := by
    conv_lhs =>
      rw [eq_sum_wignerFunc_smul_phaseSpacePoint hdR (Matrix.single aR bR 1),
        eq_sum_wignerFunc_smul_phaseSpacePoint hdA (Matrix.single aA bA 1)]
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, bipartiteWignerFunc_kronecker]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun uR _ => Finset.sum_congr rfl fun uA _ => by ring
  have hdecomp : ρ = ∑ aR : ZMod dR, ∑ bR : ZMod dR, ∑ aA : ZMod dA, ∑ bA : ZMod dA,
      ρ (aR, aA) (bR, bA) • (Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ)) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, Matrix.single_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i (fun aR _ haR => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [haR]) (by simp)]
    rw [Finset.sum_eq_single j (fun bR _ hbR => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [hbR]) (by simp)]
    rw [Finset.sum_eq_single k (fun aA _ haA => Finset.sum_eq_zero fun _ _ => by simp [haA])
      (by simp)]
    rw [Finset.sum_eq_single l (fun bA _ hbA => by simp [hbA]) (by simp)]
    simp
  have hlin (uR : ZMod dR × ZMod dR) (uA : ZMod dA × ZMod dA) :
      bipartiteWignerFunc dR dA ρ uR uA =
        ∑ aR : ZMod dR, ∑ bR : ZMod dR, ∑ aA : ZMod dA, ∑ bA : ZMod dA,
          ρ (aR, aA) (bR, bA) *
            bipartiteWignerFunc dR dA
              (Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ)) uR uA := by
    conv_lhs => rw [hdecomp]
    simp only [bipartiteWignerFunc, trace_sum, Finset.mul_sum, Matrix.mul_smul,
      trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun aR _ => Finset.sum_congr rfl fun bR _ =>
      Finset.sum_congr rfl fun aA _ => Finset.sum_congr rfl fun bA _ => by ring
  ext p q
  conv_lhs => rw [hdecomp]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hlin, Finset.sum_mul]
  calc ∑ aR : ZMod dR, ∑ bR : ZMod dR, ∑ aA : ZMod dA, ∑ bA : ZMod dA,
        ρ (aR, aA) (bR, bA) * (Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ)) p q
      = ∑ aR : ZMod dR, ∑ bR : ZMod dR, ∑ aA : ZMod dA, ∑ bA : ZMod dA,
          ∑ uR : ZMod dR × ZMod dR, ∑ uA : ZMod dA × ZMod dA,
            ρ (aR, aA) (bR, bA) *
              bipartiteWignerFunc dR dA
                (Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ)) uR uA *
              (phaseSpacePoint dR uR ⊗ₖ phaseSpacePoint dA uA) p q := by
          refine Finset.sum_congr rfl fun aR _ => Finset.sum_congr rfl fun bR _ =>
            Finset.sum_congr rfl fun aA _ => Finset.sum_congr rfl fun bA _ => ?_
          conv_lhs => rw [hsingle aR bR aA bA]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun uR _ => Finset.sum_congr rfl fun uA _ => by ring
    _ = ∑ uR : ZMod dR × ZMod dR, ∑ uA : ZMod dA × ZMod dA,
          ∑ aR : ZMod dR, ∑ bR : ZMod dR, ∑ aA : ZMod dA, ∑ bA : ZMod dA,
            ρ (aR, aA) (bR, bA) *
              bipartiteWignerFunc dR dA
                (Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ)) uR uA *
              (phaseSpacePoint dR uR ⊗ₖ phaseSpacePoint dA uA) p q := by
          let f (aR bR : ZMod dR) (aA bA : ZMod dA)
              (uR : ZMod dR × ZMod dR) (uA : ZMod dA × ZMod dA) : ℂ :=
            ρ (aR, aA) (bR, bA) *
              bipartiteWignerFunc dR dA
                (Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ)) uR uA *
              (phaseSpacePoint dR uR ⊗ₖ phaseSpacePoint dA uA) p q
          change ∑ aR, ∑ bR, ∑ aA, ∑ bA, ∑ uR, ∑ uA, f aR bR aA bA uR uA =
            ∑ uR, ∑ uA, ∑ aR, ∑ bR, ∑ aA, ∑ bA, f aR bR aA bA uR uA
          have hswap1 (g : ZMod dR → ZMod dR → ZMod dA → ZMod dA → (ZMod dR × ZMod dR) → ℂ) :
              (∑ aR, ∑ bR, ∑ aA, ∑ bA, ∑ uR, g aR bR aA bA uR) =
                ∑ uR, ∑ aR, ∑ bR, ∑ aA, ∑ bA, g aR bR aA bA uR := by
            conv_lhs =>
              arg 2; ext aR; arg 2; ext bR; arg 2; ext aA
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext aR; arg 2; ext bR
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext aR
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          rw [hswap1 (fun aR bR aA bA uR => ∑ uA, f aR bR aA bA uR uA)]
          refine Finset.sum_congr rfl fun uR _ => ?_
          conv_lhs =>
            arg 2; ext aR; arg 2; ext bR; arg 2; ext aA
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext aR; arg 2; ext bR
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext aR
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]

/-- Action of `id_R ⊗ 𝒩` on bipartite Wigner functions:
`𝒲_{(id_R ⊗ 𝒩)(ρ)}(uR, v) = ∑ uA, (W_𝒩)_{v, uA} · 𝒲_ρ(uR, uA)`. -/
theorem bipartiteWignerFunc_tensorIdMap {dR dA dB : ℕ} [NeZero dR] [NeZero dA] [NeZero dB]
    (hdR : Odd dR) (hdA : Odd dA)
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ)
    (ρ : Matrix (ZMod dR × ZMod dA) (ZMod dR × ZMod dA) ℂ)
    (uR : ZMod dR × ZMod dR) (v : ZMod dB × ZMod dB) :
    bipartiteWignerFunc dR dB (tensorIdMap (ZMod dR) N ρ) uR v =
      ∑ uA : ZMod dA × ZMod dA,
        stochasticWignerMatrix dA dB N v uA * bipartiteWignerFunc dR dA ρ uR uA := by
  conv_lhs =>
    rw [bipartiteWignerFunc, eq_sum_bipartiteWignerFunc hdR hdA ρ, map_sum]
    simp only [Matrix.mul_sum, trace_sum, Finset.mul_sum, map_sum, map_smul,
      tensorIdMap_kronecker, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have htr (uR' : ZMod dR × ZMod dR) (uA : ZMod dA × ZMod dA) :
      (((dR * dB : ℕ) : ℂ)⁻¹) * (bipartiteWignerFunc dR dA ρ uR' uA *
        ((phaseSpacePoint dR uR ⊗ₖ phaseSpacePoint dB v) *
          (phaseSpacePoint dR uR' ⊗ₖ N (phaseSpacePoint dA uA))).trace) =
      if uR = uR' then
        stochasticWignerMatrix dA dB N v uA * bipartiteWignerFunc dR dA ρ uR' uA
      else 0 := by
    rw [← mul_kronecker_mul, trace_kronecker, trace_phaseSpacePoint_mul hdR uR uR']
    have hdR0 : (dR : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne dR)
    by_cases h : uR = uR'
    · rw [ite_eq_left h, ite_eq_left h, stochasticWignerMatrix_apply, wignerFunc_eq_trace]
      push_cast
      field_simp [hdR0]
    · simp [h]
  conv_lhs => simp only [htr]
  rw [Finset.sum_eq_single uR (fun uR' _ huR' => by
    exact Finset.sum_eq_zero fun uA _ => by rw [ite_eq_right (Ne.symm huR')]) (by simp)]
  refine Finset.sum_congr rfl fun uA _ => by rw [ite_eq_left rfl]

/-- The maximally entangled state `|Φ_{d}⟩⟨Φ_{d}|` has a non-negative bipartite discrete Wigner
function `𝒲_Φ(uR, uA) = (1 / d²) δ_{uA, (-uR.1, uR.2)}`. -/
theorem bipartiteWignerFunc_pureState_maxEntangled {d : ℕ} [NeZero d] (hd : Odd d)
    (uR uA : ZMod d × ZMod d) :
    bipartiteWignerFunc d d (pureState (maxEntangled (ZMod d))) uR uA =
      if uA = phaseTransposeEquiv d uR then (((d * d : ℕ) : ℂ)⁻¹) else 0 := by
  rw [bipartiteWignerFunc, trace_mul_pureState,
    star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace, ZMod.card,
    transpose_phaseSpacePoint hd uR, ← phaseTransposeEquiv_apply d uR,
    trace_phaseSpacePoint_mul hd (phaseTransposeEquiv d uR) uA]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  by_cases h : uA = phaseTransposeEquiv d uR
  · rw [ite_eq_left h.symm, ite_eq_left h, div_self hd0, mul_one]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_div, mul_zero]

/-- A linear map `𝒩 : ℒ(ℋ_{d_A}) → ℒ(ℋ_{d_B})` **completely preserves positive Wigner functions**
(`IsCompletelyPWP`) if `id_R ⊗ 𝒩` maps every bipartite PWF quantum state on `ℋ_{d_R} ⊗ ℋ_{d_A}`
to an operator with non-negative bipartite Wigner function (`main.tex:575`, `main.tex:664`). -/
def IsCompletelyPWP (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) : Prop :=
  ∀ (dR : ℕ) [NeZero dR], Odd dR →
    ∀ ρ : Matrix (ZMod dR × ZMod dA) (ZMod dR × ZMod dA) ℂ,
      IsDensityMatrix ρ →
      (∀ uR uA, (0 : ℂ) ≤ bipartiteWignerFunc dR dA ρ uR uA) →
      ∀ uR v, (0 : ℂ) ≤ bipartiteWignerFunc dR dB (tensorIdMap (ZMod dR) N ρ) uR v

/-- Complete PWF preservation on quantum states is equivalent to entrywise non-negativity of the
stochastic Wigner matrix `W_𝒩 ≥ 0` (`main.tex:670`). -/
theorem isCompletelyPWP_iff_stochasticWignerMatrix_nonneg {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA)
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) :
    IsCompletelyPWP dA dB N ↔
      ∀ v u, (0 : ℂ) ≤ stochasticWignerMatrix dA dB N v u := by
  constructor
  · intro hPWP v u
    have hΦ_dm : IsDensityMatrix (pureState (maxEntangled (ZMod dA))) :=
      isDensityMatrix_pureState norm_maxEntangled
    have hΦ_pwf : ∀ uR uA,
        (0 : ℂ) ≤ bipartiteWignerFunc dA dA (pureState (maxEntangled (ZMod dA))) uR uA := by
      intro uR uA
      rw [bipartiteWignerFunc_pureState_maxEntangled hdA uR uA]
      by_cases h : uA = phaseTransposeEquiv dA uR
      · rw [ite_eq_left h]
        have hc : (0 : ℂ) ≤ ((((dA * dA : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) :=
          Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
        simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using hc
      · rw [ite_eq_right h]
    have hout := hPWP dA hdA (pureState (maxEntangled (ZMod dA))) hΦ_dm hΦ_pwf
      (phaseTransposeEquiv dA u) v
    rw [bipartiteWignerFunc_tensorIdMap hdA hdA N _ (phaseTransposeEquiv dA u) v] at hout
    have hsum :
        (∑ uA : ZMod dA × ZMod dA,
          stochasticWignerMatrix dA dB N v uA *
            bipartiteWignerFunc dA dA (pureState (maxEntangled (ZMod dA)))
              (phaseTransposeEquiv dA u) uA) =
        stochasticWignerMatrix dA dB N v u * (((dA * dA : ℕ) : ℂ)⁻¹) := by
      rw [Finset.sum_eq_single u (fun u' _ hu' => by
        rw [bipartiteWignerFunc_pureState_maxEntangled hdA, phaseTransposeEquiv_involutive,
          ite_eq_right hu', mul_zero]) (by simp)]
      rw [bipartiteWignerFunc_pureState_maxEntangled hdA, phaseTransposeEquiv_involutive,
        ite_eq_left rfl]
    rw [hsum] at hout
    have hpos : (0 : ℂ) ≤ ((dA * dA : ℕ) : ℂ) := Complex.zero_le_real.mpr (Nat.cast_nonneg _)
    have hmul := mul_nonneg hout hpos
    have hne : ((dA * dA : ℕ) : ℂ) ≠ 0 := by
      have h1 : dA ≠ 0 := NeZero.ne dA
      exact Nat.cast_ne_zero.mpr (mul_ne_zero h1 h1)
    rwa [mul_assoc, inv_mul_cancel₀ hne, mul_one] at hmul
  · intro hnn dR _ hdR ρ _ hpwf uR v
    rw [bipartiteWignerFunc_tensorIdMap hdR hdA N ρ uR v]
    exact Finset.sum_nonneg fun uA _ => mul_nonneg (hnn v uA) (hpwf uR uA)

/-- Complete PWF preservation on quantum states is also equivalent to preserving positive Wigner
functions on all Hermitian operators. -/
theorem isCompletelyPWP_iff_forall_hermitian_hasPositiveWigner {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA)
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) :
    IsCompletelyPWP dA dB N ↔
      ∀ X : Matrix (ZMod dA) (ZMod dA) ℂ,
        X.IsHermitian → HasPositiveWigner dA X → HasPositiveWigner dB (N X) := by
  rw [isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA N]
  constructor
  · intro hnn X _ hX
    rw [hasPositiveWigner_iff] at hX ⊢
    intro v
    have hmul := congr_fun (stochasticWignerMatrix_mulVec hdA N X) v
    rw [← stochasticWignerVec_apply, ← hmul]
    exact Finset.sum_nonneg fun u _ => mul_nonneg (hnn v u) (hX u)
  · intro h v u
    have hpwf : HasPositiveWigner dA (phaseSpacePoint dA u) := by
      rw [hasPositiveWigner_iff]
      intro u'
      rw [wignerFunc_phaseSpacePoint hdA u' u]
      by_cases h' : u' = u <;> simp [h']
    exact (hasPositiveWigner_iff dB _).mp
      (h (phaseSpacePoint dA u) (phaseSpacePoint_isHermitian hdA u) hpwf) v

/-- A **`PWPq` operation** is a Hermitian-preserving, trace-preserving, completely
positive-Wigner-preserving linear map (`main.tex:664`, `main.tex:694`). -/
structure IsPWPq (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) : Prop where
  /-- The map is Hermitian-preserving. -/
  isHermitianPreserving : IsHermitianPreserving N
  /-- The map is trace-preserving. -/
  isTracePreserving : IsTracePreserving N
  /-- The map completely preserves positive Wigner functions. -/
  isCompletelyPWP : IsCompletelyPWP dA dB N

/-- A **`CPTP-PWP` operation** is a completely positive, trace-preserving, completely
positive-Wigner-preserving quantum channel (`main.tex:575`, `main.tex:693`). -/
structure IsCPTPPWP (dA dB : ℕ) [NeZero dA] [NeZero dB]
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) : Prop where
  /-- The map is completely positive and trace-preserving. -/
  isCPTP : IsCPTP N
  /-- The map completely preserves positive Wigner functions. -/
  isCompletelyPWP : IsCompletelyPWP dA dB N

/-- Hierarchy inclusion (`main.tex:693-694`, Fig. 1): `CPTP-PWP ⊆ PWPq`. -/
theorem IsCPTPPWP.isPWPq {dA dB : ℕ} [NeZero dA] [NeZero dB]
    {N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ}
    (hN : IsCPTPPWP dA dB N) : IsPWPq dA dB N :=
  ⟨hN.isCPTP.isHPTP.isHermitianPreserving, hN.isCPTP.isTracePreserving, hN.isCompletelyPWP⟩

/-- Hierarchy inclusion (`main.tex:694-695`, Fig. 1): `PWPq ⊆ HPTP`. -/
theorem IsPWPq.isHPTP {dA dB : ℕ} [NeZero dA] [NeZero dB]
    {N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ}
    (hN : IsPWPq dA dB N) : IsHPTP N :=
  ⟨hN.isHermitianPreserving, hN.isTracePreserving⟩

/-- Column-sum characterization of trace-preserving maps (`main.tex:670-677`):
`𝒩` is trace-preserving iff every column of `W_𝒩` sums to `1`. -/
theorem isTracePreserving_iff_sum_stochasticWignerMatrix {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB)
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) :
    IsTracePreserving N ↔ ∀ u, ∑ v : ZMod dB × ZMod dB, stochasticWignerMatrix dA dB N v u = 1 := by
  rw [isTracePreserving_iff]
  have hcol (u : ZMod dA × ZMod dA) :
      ∑ v : ZMod dB × ZMod dB, stochasticWignerMatrix dA dB N v u =
        (N (phaseSpacePoint dA u)).trace := by
    simp only [stochasticWignerMatrix_apply]
    exact sum_wignerFunc hdB (N (phaseSpacePoint dA u))
  constructor
  · intro hTP u
    rw [hcol u, hTP (phaseSpacePoint dA u), trace_phaseSpacePoint hdA u]
  · intro hsum X
    conv_lhs => rw [eq_sum_wignerFunc_smul_phaseSpacePoint hdA X]
    rw [map_sum, trace_sum]
    calc ∑ u : ZMod dA × ZMod dA, (N (wignerFunc dA X u • phaseSpacePoint dA u)).trace
        = ∑ u : ZMod dA × ZMod dA, wignerFunc dA X u * (N (phaseSpacePoint dA u)).trace := by
            refine Finset.sum_congr rfl fun u _ => by rw [map_smul, trace_smul, smul_eq_mul]
      _ = ∑ u : ZMod dA × ZMod dA, wignerFunc dA X u := by
            refine Finset.sum_congr rfl fun u _ => by rw [← hcol u, hsum u, mul_one]
      _ = X.trace := sum_wignerFunc hdA X

/-- **Proposition 1 (`prop:stochastic formalism`, `main.tex:666-679`)**:
`𝒩_{A → B}` is a `PWPq` operation if and only if `W_𝒩` is a column-stochastic matrix. -/
theorem isPWPq_iff_colStochastic {dA dB : ℕ} [NeZero dA] [NeZero dB] (hdA : Odd dA) (hdB : Odd dB)
    (N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ) :
    IsPWPq dA dB N ↔ IsColStochastic (stochasticWignerMatrix dA dB N) := by
  constructor
  · intro hN
    exact ⟨(isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA N).mp hN.isCompletelyPWP,
      (isTracePreserving_iff_sum_stochasticWignerMatrix hdA hdB N).mp hN.isTracePreserving⟩
  · intro hW
    refine ⟨?_, ?_, ?_⟩
    · exact (stochasticWignerMatrix_real_iff_isHermitianPreserving hdA hdB N).mp fun v u =>
        ((Complex.le_def.mp (hW.nonneg v u)).2).symm
    · exact (isTracePreserving_iff_sum_stochasticWignerMatrix hdA hdB N).mpr hW.colSum
    · exact (isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA N).mpr hW.nonneg

/-- The completely depolarizing channel has constant stochastic Wigner matrix `(1 / d_B²)`. -/
theorem stochasticWignerMatrix_depolarizingMap {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB) (v : ZMod dB × ZMod dB) (u : ZMod dA × ZMod dA) :
    stochasticWignerMatrix dA dB (depolarizingMap (ZMod dA) (ZMod dB)) v u =
      ((dB : ℂ)⁻¹) * ((dB : ℂ)⁻¹) := by
  rw [stochasticWignerMatrix_apply, wignerFunc_eq_trace, depolarizingMap_apply,
    trace_phaseSpacePoint hdA u, one_mul, ZMod.card, Matrix.mul_smul, Matrix.mul_one, trace_smul,
    smul_eq_mul, trace_phaseSpacePoint hdB, mul_one]

/-- The completely depolarizing channel is `CPTP-PWP`. -/
theorem isCPTPPWP_depolarizingMap {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (hdA : Odd dA) (hdB : Odd dB) :
    IsCPTPPWP dA dB (depolarizingMap (ZMod dA) (ZMod dB)) := by
  refine ⟨isCPTP_depolarizingMap, ?_⟩
  rw [isCompletelyPWP_iff_stochasticWignerMatrix_nonneg hdA]
  intro v u
  rw [stochasticWignerMatrix_depolarizingMap hdA hdB v u]
  have h1 : (0 : ℂ) ≤ ((((dB : ℝ)⁻¹ : ℝ)) : ℂ) :=
    Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  have h2 : (0 : ℂ) ≤ ((dB : ℂ)⁻¹) := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using h1
  exact mul_nonneg h2 h2

/-- **Monotonicity of the Wigner `ℓ₁`-norm under `PWPq` operations** (`main.tex:585`). -/
theorem wignerL1Norm_le_of_isPWPq {dA dB : ℕ} [NeZero dA] [NeZero dB] (hdA : Odd dA) (hdB : Odd dB)
    {N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ}
    (hN : IsPWPq dA dB N) (X : Matrix (ZMod dA) (ZMod dA) ℂ) :
    wignerL1Norm dB (N X) ≤ wignerL1Norm dA X := by
  have hW : IsColStochastic (stochasticWignerMatrix dA dB N) :=
    (isPWPq_iff_colStochastic hdA hdB N).mp hN
  rw [wignerL1Norm_eq_sum, wignerL1Norm_eq_sum]
  calc ∑ v : ZMod dB × ZMod dB, ‖wignerFunc dB (N X) v‖
      = ∑ v : ZMod dB × ZMod dB,
          ‖(stochasticWignerMatrix dA dB N *ᵥ stochasticWignerVec dA X) v‖ := by
          refine Finset.sum_congr rfl fun v _ => by
            rw [stochasticWignerMatrix_mulVec hdA N X, stochasticWignerVec_apply]
    _ ≤ ∑ v : ZMod dB × ZMod dB, ∑ u : ZMod dA × ZMod dA,
          ‖stochasticWignerMatrix dA dB N v u‖ * ‖wignerFunc dA X u‖ := by
          refine Finset.sum_le_sum fun v _ => ?_
          calc ‖∑ u : ZMod dA × ZMod dA,
                  stochasticWignerMatrix dA dB N v u * wignerFunc dA X u‖
              ≤ ∑ u : ZMod dA × ZMod dA,
                  ‖stochasticWignerMatrix dA dB N v u * wignerFunc dA X u‖ := norm_sum_le _ _
            _ = ∑ u : ZMod dA × ZMod dA,
                  ‖stochasticWignerMatrix dA dB N v u‖ * ‖wignerFunc dA X u‖ := by
                  refine Finset.sum_congr rfl fun u _ => norm_mul _ _
    _ = ∑ u : ZMod dA × ZMod dA,
          (∑ v : ZMod dB × ZMod dB, ‖stochasticWignerMatrix dA dB N v u‖) *
            ‖wignerFunc dA X u‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ u : ZMod dA × ZMod dA, ‖wignerFunc dA X u‖ := by
          refine Finset.sum_congr rfl fun u _ => ?_
          have hcol : ∑ v : ZMod dB × ZMod dB, ‖stochasticWignerMatrix dA dB N v u‖ = 1 := by
            have hnorm (v : ZMod dB × ZMod dB) :
                ‖stochasticWignerMatrix dA dB N v u‖ =
                  (stochasticWignerMatrix dA dB N v u).re := by
              have h := Complex.le_def.mp (hW.nonneg v u)
              have heq : stochasticWignerMatrix dA dB N v u =
                  ((stochasticWignerMatrix dA dB N v u).re : ℂ) :=
                Complex.ext rfl (by simp [h.2.symm])
              conv_lhs => rw [heq]
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h.1]
            simp_rw [hnorm]
            have hre := congrArg Complex.re (hW.colSum u)
            simpa using hre
          rw [hcol, one_mul]

/-- Monotonicity of magic mana `ℳ(𝒩(ρ)) ≤ ℳ(ρ)` under `PWPq` operations (`main.tex:585`). -/
theorem magicMana_le_of_isPWPq {dA dB : ℕ} [NeZero dA] [NeZero dB] (hdA : Odd dA) (hdB : Odd dB)
    {N : Matrix (ZMod dA) (ZMod dA) ℂ →ₗ[ℂ] Matrix (ZMod dB) (ZMod dB) ℂ}
    (hN : IsPWPq dA dB N) {ρ : Matrix (ZMod dA) (ZMod dA) ℂ} (htr : ρ.trace = 1) :
    magicMana dB (N ρ) ≤ magicMana dA ρ := by
  have htr' : (N ρ).trace = 1 := by
    rw [(isTracePreserving_iff.mp hN.isTracePreserving) ρ, htr]
  have hpos : 0 < wignerL1Norm dB (N ρ) :=
    lt_of_lt_of_le zero_lt_one (one_le_wignerL1Norm hdB htr')
  rw [magicMana_eq_logb, magicMana_eq_logb]
  exact Real.logb_le_logb_of_le (by norm_num) hpos (wignerL1Norm_le_of_isPWPq hdA hdB hN ρ)

/-! ### Composite odd-dimensional stochastic formalism (for `ρ^{⊗ n}` and non-prime odd systems) -/

/-- Stochastic Wigner vector on a composite odd-dimensional system `⨂_i ℋ_{d_i}`. -/
noncomputable def tensorStochasticWignerVec {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (X : Matrix (OddBasis ds) (OddBasis ds) ℂ) : OddPhase ds → ℂ :=
  tensorWignerFunc ds X

/-- Entry evaluation of `tensorStochasticWignerVec`. -/
theorem tensorStochasticWignerVec_apply {k : ℕ} (ds : Fin k → ℕ) [∀ i, NeZero (ds i)]
    (X : Matrix (OddBasis ds) (OddBasis ds) ℂ) (u : OddPhase ds) :
    tensorStochasticWignerVec ds X u = tensorWignerFunc ds X u := by rfl

/-- Stochastic Wigner transition matrix on composite odd-dimensional systems. -/
noncomputable def tensorStochasticWignerMatrix {kA kB : ℕ} (dsA : Fin kA → ℕ) (dsB : Fin kB → ℕ)
    [∀ i, NeZero (dsA i)] [∀ i, NeZero (dsB i)]
    (N : Matrix (OddBasis dsA) (OddBasis dsA) ℂ →ₗ[ℂ]
      Matrix (OddBasis dsB) (OddBasis dsB) ℂ) :
    Matrix (OddPhase dsB) (OddPhase dsA) ℂ :=
  Matrix.of fun v u => tensorWignerFunc dsB (N (tensorPhaseSpacePoint dsA u)) v

/-- Entry evaluation of `tensorStochasticWignerMatrix`. -/
theorem tensorStochasticWignerMatrix_apply {kA kB : ℕ} (dsA : Fin kA → ℕ) (dsB : Fin kB → ℕ)
    [∀ i, NeZero (dsA i)] [∀ i, NeZero (dsB i)]
    (N : Matrix (OddBasis dsA) (OddBasis dsA) ℂ →ₗ[ℂ]
      Matrix (OddBasis dsB) (OddBasis dsB) ℂ)
    (v : OddPhase dsB) (u : OddPhase dsA) :
    tensorStochasticWignerMatrix dsA dsB N v u =
      tensorWignerFunc dsB (N (tensorPhaseSpacePoint dsA u)) v := by rfl

/-- Choi formula for `tensorStochasticWignerMatrix`. -/
theorem tensorStochasticWignerMatrix_eq_choi {kA kB : ℕ} (dsA : Fin kA → ℕ) (dsB : Fin kB → ℕ)
    [∀ i, NeZero (dsA i)] [∀ i, NeZero (dsB i)]
    (N : Matrix (OddBasis dsA) (OddBasis dsA) ℂ →ₗ[ℂ]
      Matrix (OddBasis dsB) (OddBasis dsB) ℂ)
    (v : OddPhase dsB) (u : OddPhase dsA) :
    tensorStochasticWignerMatrix dsA dsB N v u =
      ((oddDim dsB : ℂ)⁻¹) *
        (((tensorPhaseSpacePoint dsA u)ᵀ ⊗ₖ tensorPhaseSpacePoint dsB v) * choiMatrix N).trace := by
  rw [tensorStochasticWignerMatrix_apply, tensorWignerFunc_eq_trace,
    trace_kronecker_transpose_choiMatrix]

/-- Inverse reconstruction from a composite stochastic Wigner matrix. -/
noncomputable def ofTensorStochasticWignerMatrix {kA kB : ℕ} (dsA : Fin kA → ℕ) (dsB : Fin kB → ℕ)
    [∀ i, NeZero (dsA i)] [∀ i, NeZero (dsB i)]
    (W : Matrix (OddPhase dsB) (OddPhase dsA) ℂ) :
    Matrix (OddBasis dsA) (OddBasis dsA) ℂ →ₗ[ℂ] Matrix (OddBasis dsB) (OddBasis dsB) ℂ where
  toFun X :=
    ∑ v : OddPhase dsB, (W *ᵥ tensorStochasticWignerVec dsA X) v • tensorPhaseSpacePoint dsB v
  map_add' X Y := by
    have hvec : tensorStochasticWignerVec dsA (X + Y) =
        tensorStochasticWignerVec dsA X + tensorStochasticWignerVec dsA Y := by
      ext u; exact tensorWignerFunc_add dsA X Y u
    rw [hvec, mulVec_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by rw [Pi.add_apply, add_smul]
  map_smul' c X := by
    have hvec : tensorStochasticWignerVec dsA (c • X) = c • tensorStochasticWignerVec dsA X := by
      ext u; exact tensorWignerFunc_smul dsA c X u
    rw [hvec, mulVec_smul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- Applying `tensorStochasticWignerMatrix` after `ofTensorStochasticWignerMatrix` recovers `W`. -/
theorem tensorStochasticWignerMatrix_ofTensorStochasticWignerMatrix {kA kB : ℕ}
    {dsA : Fin kA → ℕ} {dsB : Fin kB → ℕ} [∀ i, NeZero (dsA i)] [∀ i, NeZero (dsB i)]
    (hdsA : ∀ i, Odd (dsA i)) (hdsB : ∀ i, Odd (dsB i))
    (W : Matrix (OddPhase dsB) (OddPhase dsA) ℂ) :
    tensorStochasticWignerMatrix dsA dsB (ofTensorStochasticWignerMatrix dsA dsB W) = W := by
  ext v u
  rw [tensorStochasticWignerMatrix_apply]
  change tensorWignerFunc dsB
      (∑ v' : OddPhase dsB,
        (W *ᵥ tensorStochasticWignerVec dsA (tensorPhaseSpacePoint dsA u)) v' •
          tensorPhaseSpacePoint dsB v') v = W v u
  rw [tensorWignerFunc_sum]
  simp_rw [tensorWignerFunc_smul, tensorWignerFunc_tensorPhaseSpacePoint hdsB v]
  rw [Finset.sum_eq_single v (fun v' _ hv' => by simp [Ne.symm hv']) (by simp)]
  simp only [ite_true, mul_one, mulVec, dotProduct, tensorStochasticWignerVec_apply,
    tensorWignerFunc_tensorPhaseSpacePoint hdsA _ u]
  rw [Finset.sum_eq_single u (fun u' _ hu' => by simp [hu']) (by simp)]
  simp

/-- **Lemma 1, Part 1** for composite odd-dimensional systems: `W_𝒩 W_X = W_{𝒩(X)}`. -/
theorem tensorStochasticWignerMatrix_mulVec {kA kB : ℕ} {dsA : Fin kA → ℕ} {dsB : Fin kB → ℕ}
    [∀ i, NeZero (dsA i)] [∀ i, NeZero (dsB i)] (hdsA : ∀ i, Odd (dsA i))
    (N : Matrix (OddBasis dsA) (OddBasis dsA) ℂ →ₗ[ℂ]
      Matrix (OddBasis dsB) (OddBasis dsB) ℂ)
    (X : Matrix (OddBasis dsA) (OddBasis dsA) ℂ) :
    tensorStochasticWignerMatrix dsA dsB N *ᵥ tensorStochasticWignerVec dsA X =
      tensorStochasticWignerVec dsB (N X) := by
  ext v
  simp only [mulVec, dotProduct, tensorStochasticWignerMatrix_apply,
    tensorStochasticWignerVec_apply]
  conv_rhs => rw [eq_sum_tensorWignerFunc_smul_tensorPhaseSpacePoint hdsA X]
  rw [map_sum, tensorWignerFunc_sum]
  refine Finset.sum_congr rfl fun u _ => by rw [map_smul, tensorWignerFunc_smul, mul_comm]

/-- **Lemma 1, Part 2** for composite odd-dimensional systems:
`W_X` is real iff `X` is Hermitian. -/
theorem tensorStochasticWignerVec_real_iff_isHermitian {k : ℕ} {ds : Fin k → ℕ}
    [∀ i, NeZero (ds i)] (hds : ∀ i, Odd (ds i))
    (X : Matrix (OddBasis ds) (OddBasis ds) ℂ) :
    (∀ u : OddPhase ds, (tensorStochasticWignerVec ds X u).im = 0) ↔ X.IsHermitian := by
  constructor
  · intro hreal
    rw [eq_sum_tensorWignerFunc_smul_tensorPhaseSpacePoint hds X]
    change (∑ u : OddPhase ds, tensorWignerFunc ds X u • tensorPhaseSpacePoint ds u)ᴴ =
      ∑ u : OddPhase ds, tensorWignerFunc ds X u • tensorPhaseSpacePoint ds u
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [conjTranspose_smul, (tensorPhaseSpacePoint_isHermitian hds u).eq]
    congr 1
    have him : (tensorWignerFunc ds X u).im = 0 := hreal u
    exact Complex.ext rfl (by simp [him])
  · intro hH u
    rw [tensorStochasticWignerVec_apply]
    have hconj : star (tensorWignerFunc ds X u) = tensorWignerFunc ds X u := by
      rw [tensorWignerFunc_eq_trace, star_mul']
      congr 1
      · simp
      · rw [← trace_conjTranspose, conjTranspose_mul, hH.eq,
          (tensorPhaseSpacePoint_isHermitian hds u).eq, trace_mul_comm]
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith

/-- **Lemma 1, Part 3** for composite odd-dimensional systems: `W_𝒩` is real iff `𝒩` is HP. -/
theorem tensorStochasticWignerMatrix_real_iff_isHermitianPreserving {kA kB : ℕ}
    {dsA : Fin kA → ℕ} {dsB : Fin kB → ℕ} [∀ i, NeZero (dsA i)] [∀ i, NeZero (dsB i)]
    (hdsA : ∀ i, Odd (dsA i)) (hdsB : ∀ i, Odd (dsB i))
    (N : Matrix (OddBasis dsA) (OddBasis dsA) ℂ →ₗ[ℂ]
      Matrix (OddBasis dsB) (OddBasis dsB) ℂ) :
    (∀ v u, (tensorStochasticWignerMatrix dsA dsB N v u).im = 0) ↔ IsHermitianPreserving N := by
  rw [isHermitianPreserving_iff]
  constructor
  · intro hreal X hX
    rw [← tensorStochasticWignerVec_real_iff_isHermitian hdsB,
      ← tensorStochasticWignerMatrix_mulVec hdsA N X]
    intro v
    have hXreal : ∀ u, (tensorStochasticWignerVec dsA X u).im = 0 :=
      (tensorStochasticWignerVec_real_iff_isHermitian hdsA X).mpr hX
    simp only [mulVec, dotProduct, Complex.im_sum, Complex.mul_im]
    exact Finset.sum_eq_zero fun u _ => by rw [hreal v u, hXreal u]; ring
  · intro hHP v u
    exact (tensorStochasticWignerVec_real_iff_isHermitian hdsB
      (N (tensorPhaseSpacePoint dsA u))).mpr (hHP _ (tensorPhaseSpacePoint_isHermitian hdsA u)) v

/-- Bipartite discrete Wigner function for composite odd systems `R ⊗ A`. -/
noncomputable def tensorBipartiteWignerFunc {kR kA : ℕ} (dsR : Fin kR → ℕ) (dsA : Fin kA → ℕ)
    [∀ i, NeZero (dsR i)] [∀ i, NeZero (dsA i)]
    (ρ : Matrix (OddBasis dsR × OddBasis dsA) (OddBasis dsR × OddBasis dsA) ℂ)
    (uR : OddPhase dsR) (uA : OddPhase dsA) : ℂ :=
  (((oddDim dsR * oddDim dsA : ℕ) : ℂ)⁻¹) *
    ((tensorPhaseSpacePoint dsR uR ⊗ₖ tensorPhaseSpacePoint dsA uA) * ρ).trace

/-- Composite bipartite Wigner function factors on Kronecker products. -/
private theorem tensorBipartiteWignerFunc_kronecker {kR kA : ℕ}
    (dsR : Fin kR → ℕ) (dsA : Fin kA → ℕ) [∀ i, NeZero (dsR i)] [∀ i, NeZero (dsA i)]
    (X : Matrix (OddBasis dsR) (OddBasis dsR) ℂ) (Y : Matrix (OddBasis dsA) (OddBasis dsA) ℂ)
    (uR : OddPhase dsR) (uA : OddPhase dsA) :
    tensorBipartiteWignerFunc dsR dsA (X ⊗ₖ Y) uR uA =
      tensorWignerFunc dsR X uR * tensorWignerFunc dsA Y uA := by
  rw [tensorBipartiteWignerFunc, ← mul_kronecker_mul, trace_kronecker, tensorWignerFunc_eq_trace,
    tensorWignerFunc_eq_trace, Nat.cast_mul, mul_inv]
  ring

/-- Operator expansion on a bipartite composite odd-dimensional system `R ⊗ A`. -/
theorem eq_sum_tensorBipartiteWignerFunc {kR kA : ℕ} {dsR : Fin kR → ℕ} {dsA : Fin kA → ℕ}
    [∀ i, NeZero (dsR i)] [∀ i, NeZero (dsA i)]
    (hdsR : ∀ i, Odd (dsR i)) (hdsA : ∀ i, Odd (dsA i))
    (ρ : Matrix (OddBasis dsR × OddBasis dsA) (OddBasis dsR × OddBasis dsA) ℂ) :
    ρ = ∑ uR : OddPhase dsR, ∑ uA : OddPhase dsA,
      tensorBipartiteWignerFunc dsR dsA ρ uR uA •
        (tensorPhaseSpacePoint dsR uR ⊗ₖ tensorPhaseSpacePoint dsA uA) := by
  have hsingle (aR bR : OddBasis dsR) (aA bA : OddBasis dsA) :
      Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ) =
        ∑ uR : OddPhase dsR, ∑ uA : OddPhase dsA,
          tensorBipartiteWignerFunc dsR dsA
            (Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ)) uR uA •
            (tensorPhaseSpacePoint dsR uR ⊗ₖ tensorPhaseSpacePoint dsA uA) := by
    conv_lhs =>
      rw [eq_sum_tensorWignerFunc_smul_tensorPhaseSpacePoint hdsR (Matrix.single aR bR 1),
        eq_sum_tensorWignerFunc_smul_tensorPhaseSpacePoint hdsA (Matrix.single aA bA 1)]
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, tensorBipartiteWignerFunc_kronecker]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun uR _ => Finset.sum_congr rfl fun uA _ => by ring
  have hdecomp : ρ = ∑ aR : OddBasis dsR, ∑ bR : OddBasis dsR,
      ∑ aA : OddBasis dsA, ∑ bA : OddBasis dsA,
      ρ (aR, aA) (bR, bA) • (Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ)) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, Matrix.single_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i (fun aR _ haR => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [haR]) (by simp)]
    rw [Finset.sum_eq_single j (fun bR _ hbR => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => by simp [hbR]) (by simp)]
    rw [Finset.sum_eq_single k (fun aA _ haA => Finset.sum_eq_zero fun _ _ => by simp [haA])
      (by simp)]
    rw [Finset.sum_eq_single l (fun bA _ hbA => by simp [hbA]) (by simp)]
    simp
  have hlin (uR : OddPhase dsR) (uA : OddPhase dsA) :
      tensorBipartiteWignerFunc dsR dsA ρ uR uA =
        ∑ aR : OddBasis dsR, ∑ bR : OddBasis dsR, ∑ aA : OddBasis dsA, ∑ bA : OddBasis dsA,
          ρ (aR, aA) (bR, bA) *
            tensorBipartiteWignerFunc dsR dsA
              (Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ)) uR uA := by
    conv_lhs => rw [hdecomp]
    simp only [tensorBipartiteWignerFunc, trace_sum, Finset.mul_sum,
      Matrix.mul_smul, trace_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun aR _ => Finset.sum_congr rfl fun bR _ =>
      Finset.sum_congr rfl fun aA _ => Finset.sum_congr rfl fun bA _ => by ring
  ext p q
  conv_lhs => rw [hdecomp]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hlin, Finset.sum_mul]
  calc ∑ aR : OddBasis dsR, ∑ bR : OddBasis dsR, ∑ aA : OddBasis dsA, ∑ bA : OddBasis dsA,
        ρ (aR, aA) (bR, bA) * (Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ)) p q
      = ∑ aR : OddBasis dsR, ∑ bR : OddBasis dsR, ∑ aA : OddBasis dsA, ∑ bA : OddBasis dsA,
          ∑ uR : OddPhase dsR, ∑ uA : OddPhase dsA,
            ρ (aR, aA) (bR, bA) *
              tensorBipartiteWignerFunc dsR dsA
                (Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ)) uR uA *
              (tensorPhaseSpacePoint dsR uR ⊗ₖ tensorPhaseSpacePoint dsA uA) p q := by
          refine Finset.sum_congr rfl fun aR _ => Finset.sum_congr rfl fun bR _ =>
            Finset.sum_congr rfl fun aA _ => Finset.sum_congr rfl fun bA _ => ?_
          conv_lhs => rw [hsingle aR bR aA bA]
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun uR _ => Finset.sum_congr rfl fun uA _ => by ring
    _ = ∑ uR : OddPhase dsR, ∑ uA : OddPhase dsA,
          ∑ aR : OddBasis dsR, ∑ bR : OddBasis dsR, ∑ aA : OddBasis dsA, ∑ bA : OddBasis dsA,
            ρ (aR, aA) (bR, bA) *
              tensorBipartiteWignerFunc dsR dsA
                (Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ)) uR uA *
              (tensorPhaseSpacePoint dsR uR ⊗ₖ tensorPhaseSpacePoint dsA uA) p q := by
          let f (aR bR : OddBasis dsR) (aA bA : OddBasis dsA)
              (uR : OddPhase dsR) (uA : OddPhase dsA) : ℂ :=
            ρ (aR, aA) (bR, bA) *
              tensorBipartiteWignerFunc dsR dsA
                (Matrix.single aR bR (1 : ℂ) ⊗ₖ Matrix.single aA bA (1 : ℂ)) uR uA *
              (tensorPhaseSpacePoint dsR uR ⊗ₖ tensorPhaseSpacePoint dsA uA) p q
          change ∑ aR, ∑ bR, ∑ aA, ∑ bA, ∑ uR, ∑ uA, f aR bR aA bA uR uA =
            ∑ uR, ∑ uA, ∑ aR, ∑ bR, ∑ aA, ∑ bA, f aR bR aA bA uR uA
          have hswap1 (g : OddBasis dsR → OddBasis dsR → OddBasis dsA → OddBasis dsA →
              OddPhase dsR → ℂ) :
              (∑ aR, ∑ bR, ∑ aA, ∑ bA, ∑ uR, g aR bR aA bA uR) =
                ∑ uR, ∑ aR, ∑ bR, ∑ aA, ∑ bA, g aR bR aA bA uR := by
            conv_lhs =>
              arg 2; ext aR; arg 2; ext bR; arg 2; ext aA
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext aR; arg 2; ext bR
              rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext aR
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
          rw [hswap1 (fun aR bR aA bA uR => ∑ uA, f aR bR aA bA uR uA)]
          refine Finset.sum_congr rfl fun uR _ => ?_
          conv_lhs =>
            arg 2; ext aR; arg 2; ext bR; arg 2; ext aA
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext aR; arg 2; ext bR
            rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext aR
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]

/-- Action of `id_R ⊗ 𝒩` on composite bipartite Wigner functions. -/
theorem tensorBipartiteWignerFunc_tensorIdMap {kR kA kB : ℕ}
    {dsR : Fin kR → ℕ} {dsA : Fin kA → ℕ} {dsB : Fin kB → ℕ}
    [∀ i, NeZero (dsR i)] [∀ i, NeZero (dsA i)] [∀ i, NeZero (dsB i)]
    (hdsR : ∀ i, Odd (dsR i)) (hdsA : ∀ i, Odd (dsA i))
    (N : Matrix (OddBasis dsA) (OddBasis dsA) ℂ →ₗ[ℂ]
      Matrix (OddBasis dsB) (OddBasis dsB) ℂ)
    (ρ : Matrix (OddBasis dsR × OddBasis dsA) (OddBasis dsR × OddBasis dsA) ℂ)
    (uR : OddPhase dsR) (v : OddPhase dsB) :
    tensorBipartiteWignerFunc dsR dsB (tensorIdMap (OddBasis dsR) N ρ) uR v =
      ∑ uA : OddPhase dsA,
        tensorStochasticWignerMatrix dsA dsB N v uA *
          tensorBipartiteWignerFunc dsR dsA ρ uR uA := by
  conv_lhs =>
    rw [tensorBipartiteWignerFunc, eq_sum_tensorBipartiteWignerFunc hdsR hdsA ρ, map_sum]
    simp only [Matrix.mul_sum, trace_sum, Finset.mul_sum, map_sum,
      map_smul, tensorIdMap_kronecker, Matrix.mul_smul, trace_smul, smul_eq_mul]
  have htr (uR' : OddPhase dsR) (uA : OddPhase dsA) :
      (((oddDim dsR * oddDim dsB : ℕ) : ℂ)⁻¹) * (tensorBipartiteWignerFunc dsR dsA ρ uR' uA *
        ((tensorPhaseSpacePoint dsR uR ⊗ₖ tensorPhaseSpacePoint dsB v) *
          (tensorPhaseSpacePoint dsR uR' ⊗ₖ N (tensorPhaseSpacePoint dsA uA))).trace) =
      if uR = uR' then
        tensorStochasticWignerMatrix dsA dsB N v uA * tensorBipartiteWignerFunc dsR dsA ρ uR' uA
      else 0 := by
    rw [← mul_kronecker_mul, trace_kronecker, trace_tensorPhaseSpacePoint_mul hdsR uR uR']
    have hDR0 : (oddDim dsR : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (oddDim_ne_zero dsR)
    by_cases h : uR = uR'
    · rw [ite_eq_left h, ite_eq_left h, tensorStochasticWignerMatrix_apply,
        tensorWignerFunc_eq_trace]
      push_cast
      field_simp [hDR0]
    · simp [h]
  conv_lhs => simp only [htr]
  rw [Finset.sum_eq_single uR (fun uR' _ huR' => by
    exact Finset.sum_eq_zero fun uA _ => by rw [ite_eq_right (Ne.symm huR')]) (by simp)]
  refine Finset.sum_congr rfl fun uA _ => by rw [ite_eq_left rfl]

/-- Maximally entangled state bipartite Wigner function on a composite odd system. -/
theorem tensorBipartiteWignerFunc_pureState_maxEntangled {k : ℕ} {ds : Fin k → ℕ}
    [∀ i, NeZero (ds i)] (hds : ∀ i, Odd (ds i)) (uR uA : OddPhase ds) :
    tensorBipartiteWignerFunc ds ds (pureState (maxEntangled (OddBasis ds))) uR uA =
      if uA = tensorPhaseTransposeEquiv ds uR then
        (((oddDim ds * oddDim ds : ℕ) : ℂ)⁻¹)
      else 0 := by
  rw [tensorBipartiteWignerFunc, trace_mul_pureState,
    star_maxEntangled_dotProduct_kronecker_mulVec_eq_trace, card_oddBasis,
    transpose_tensorPhaseSpacePoint hds uR, trace_tensorPhaseSpacePoint_mul hds]
  have hD0 : (oddDim ds : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (oddDim_ne_zero ds)
  by_cases h : uA = tensorPhaseTransposeEquiv ds uR
  · rw [ite_eq_left h.symm, ite_eq_left h, div_self hD0, mul_one]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_div, mul_zero]

/-- Complete PWF preservation on composite odd-dimensional systems. -/
def TensorIsCompletelyPWP {kA kB : ℕ} (dsA : Fin kA → ℕ) (dsB : Fin kB → ℕ)
    [∀ i, NeZero (dsA i)] [∀ i, NeZero (dsB i)]
    (N : Matrix (OddBasis dsA) (OddBasis dsA) ℂ →ₗ[ℂ]
      Matrix (OddBasis dsB) (OddBasis dsB) ℂ) : Prop :=
  ∀ (kR : ℕ) (dsR : Fin kR → ℕ) [∀ i, NeZero (dsR i)], (∀ i, Odd (dsR i)) →
    ∀ ρ : Matrix (OddBasis dsR × OddBasis dsA) (OddBasis dsR × OddBasis dsA) ℂ,
      IsDensityMatrix ρ →
      (∀ uR uA, (0 : ℂ) ≤ tensorBipartiteWignerFunc dsR dsA ρ uR uA) →
      ∀ uR v, (0 : ℂ) ≤ tensorBipartiteWignerFunc dsR dsB (tensorIdMap (OddBasis dsR) N ρ) uR v

/-- `TensorIsCompletelyPWP` is equivalent to entrywise non-negativity of `W_𝒩`. -/
theorem tensorIsCompletelyPWP_iff_nonneg {kA kB : ℕ} {dsA : Fin kA → ℕ} {dsB : Fin kB → ℕ}
    [∀ i, NeZero (dsA i)] [∀ i, NeZero (dsB i)] (hdsA : ∀ i, Odd (dsA i))
    (N : Matrix (OddBasis dsA) (OddBasis dsA) ℂ →ₗ[ℂ]
      Matrix (OddBasis dsB) (OddBasis dsB) ℂ) :
    TensorIsCompletelyPWP dsA dsB N ↔
      ∀ v u, (0 : ℂ) ≤ tensorStochasticWignerMatrix dsA dsB N v u := by
  constructor
  · intro hPWP v u
    have hΦ_dm : IsDensityMatrix (pureState (maxEntangled (OddBasis dsA))) :=
      isDensityMatrix_pureState norm_maxEntangled
    have hΦ_pwf : ∀ uR uA,
        (0 : ℂ) ≤ tensorBipartiteWignerFunc dsA dsA
          (pureState (maxEntangled (OddBasis dsA))) uR uA := by
      intro uR uA
      rw [tensorBipartiteWignerFunc_pureState_maxEntangled hdsA uR uA]
      by_cases h : uA = tensorPhaseTransposeEquiv dsA uR
      · rw [ite_eq_left h]
        have hc : (0 : ℂ) ≤ ((((oddDim dsA * oddDim dsA : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) :=
          Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
        simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using hc
      · rw [ite_eq_right h]
    have hout := hPWP kA dsA hdsA (pureState (maxEntangled (OddBasis dsA))) hΦ_dm hΦ_pwf
      (tensorPhaseTransposeEquiv dsA u) v
    rw [tensorBipartiteWignerFunc_tensorIdMap hdsA hdsA N _
      (tensorPhaseTransposeEquiv dsA u) v] at hout
    have hsum :
        (∑ uA : OddPhase dsA,
          tensorStochasticWignerMatrix dsA dsB N v uA *
            tensorBipartiteWignerFunc dsA dsA (pureState (maxEntangled (OddBasis dsA)))
              (tensorPhaseTransposeEquiv dsA u) uA) =
        tensorStochasticWignerMatrix dsA dsB N v u * (((oddDim dsA * oddDim dsA : ℕ) : ℂ)⁻¹) := by
      rw [Finset.sum_eq_single u (fun u' _ hu' => by
        rw [tensorBipartiteWignerFunc_pureState_maxEntangled hdsA,
          tensorPhaseTransposeEquiv_involutive, ite_eq_right hu', mul_zero]) (by simp)]
      rw [tensorBipartiteWignerFunc_pureState_maxEntangled hdsA,
        tensorPhaseTransposeEquiv_involutive, ite_eq_left rfl]
    rw [hsum] at hout
    have hpos : (0 : ℂ) ≤ ((oddDim dsA * oddDim dsA : ℕ) : ℂ) :=
      Complex.zero_le_real.mpr (Nat.cast_nonneg _)
    have hmul := mul_nonneg hout hpos
    have hne : ((oddDim dsA * oddDim dsA : ℕ) : ℂ) ≠ 0 := by
      have h1 : oddDim dsA ≠ 0 := oddDim_ne_zero dsA
      exact Nat.cast_ne_zero.mpr (mul_ne_zero h1 h1)
    rwa [mul_assoc, inv_mul_cancel₀ hne, mul_one] at hmul
  · intro hnn kR dsR _ hdsR ρ _ hpwf uR v
    rw [tensorBipartiteWignerFunc_tensorIdMap hdsR hdsA N ρ uR v]
    exact Finset.sum_nonneg fun uA _ => mul_nonneg (hnn v uA) (hpwf uR uA)

/-- `PWPq` operations on composite odd-dimensional systems. -/
structure TensorIsPWPq {kA kB : ℕ} (dsA : Fin kA → ℕ) (dsB : Fin kB → ℕ)
    [∀ i, NeZero (dsA i)] [∀ i, NeZero (dsB i)]
    (N : Matrix (OddBasis dsA) (OddBasis dsA) ℂ →ₗ[ℂ]
      Matrix (OddBasis dsB) (OddBasis dsB) ℂ) : Prop where
  /-- The map is Hermitian-preserving. -/
  isHermitianPreserving : IsHermitianPreserving N
  /-- The map is trace-preserving. -/
  isTracePreserving : IsTracePreserving N
  /-- The map completely preserves positive Wigner functions. -/
  isCompletelyPWP : TensorIsCompletelyPWP dsA dsB N

/-- **Proposition 1 (`prop:stochastic formalism`, `main.tex:666-679`)** for composite
odd-dimensional systems: `𝒩` is `PWPq` iff `W_𝒩` is column stochastic. -/
theorem tensorIsPWPq_iff_colStochastic {kA kB : ℕ} {dsA : Fin kA → ℕ} {dsB : Fin kB → ℕ}
    [∀ i, NeZero (dsA i)] [∀ i, NeZero (dsB i)]
    (hdsA : ∀ i, Odd (dsA i)) (hdsB : ∀ i, Odd (dsB i))
    (N : Matrix (OddBasis dsA) (OddBasis dsA) ℂ →ₗ[ℂ]
      Matrix (OddBasis dsB) (OddBasis dsB) ℂ) :
    TensorIsPWPq dsA dsB N ↔ IsColStochastic (tensorStochasticWignerMatrix dsA dsB N) := by
  have hTP : IsTracePreserving N ↔
      ∀ u, ∑ v : OddPhase dsB, tensorStochasticWignerMatrix dsA dsB N v u = 1 := by
    rw [isTracePreserving_iff]
    have hcol (u : OddPhase dsA) :
        ∑ v : OddPhase dsB, tensorStochasticWignerMatrix dsA dsB N v u =
          (N (tensorPhaseSpacePoint dsA u)).trace := by
      simp only [tensorStochasticWignerMatrix_apply]
      exact sum_tensorWignerFunc hdsB (N (tensorPhaseSpacePoint dsA u))
    constructor
    · intro htp u
      rw [hcol u, htp (tensorPhaseSpacePoint dsA u), trace_tensorPhaseSpacePoint hdsA u]
    · intro hsum X
      conv_lhs => rw [eq_sum_tensorWignerFunc_smul_tensorPhaseSpacePoint hdsA X]
      rw [map_sum, trace_sum]
      calc ∑ u : OddPhase dsA, (N (tensorWignerFunc dsA X u • tensorPhaseSpacePoint dsA u)).trace
          = ∑ u : OddPhase dsA, tensorWignerFunc dsA X u *
              (N (tensorPhaseSpacePoint dsA u)).trace := by
              refine Finset.sum_congr rfl fun u _ => by rw [map_smul, trace_smul, smul_eq_mul]
        _ = ∑ u : OddPhase dsA, tensorWignerFunc dsA X u := by
              refine Finset.sum_congr rfl fun u _ => by rw [← hcol u, hsum u, mul_one]
        _ = X.trace := sum_tensorWignerFunc hdsA X
  constructor
  · intro hN
    exact ⟨(tensorIsCompletelyPWP_iff_nonneg hdsA N).mp hN.isCompletelyPWP,
      hTP.mp hN.isTracePreserving⟩
  · intro hW
    refine ⟨?_, hTP.mpr hW.colSum, (tensorIsCompletelyPWP_iff_nonneg hdsA N).mpr hW.nonneg⟩
    exact (tensorStochasticWignerMatrix_real_iff_isHermitianPreserving hdsA hdsB N).mp fun v u =>
      ((Complex.le_def.mp (hW.nonneg v u)).2).symm

end Papers.arxiv_2405_17356
