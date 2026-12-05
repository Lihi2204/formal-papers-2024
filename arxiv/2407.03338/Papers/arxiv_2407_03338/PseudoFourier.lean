module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adi Ditkowski, Anne Le Blanc, Chi-Wang Shu,
   "Error Inhibiting Methods for Finite Elements", arXiv:2407.03338 (v1),
   https://arxiv.org/abs/2407.03338v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2407_03338.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pseudo-Fourier Eigenanalysis and Von Neumann Stability (`arXiv:2407.03338v1`)

Pseudo-Fourier spectral decomposition, coupled $2 \times 2$ block eigenvalue system, normalized
eigenvectors, Von Neumann stability (`bfdSymbol1_nonpos`, `bfdSymbol2_nonpos`), global $2N$-mode
eigenbasis completeness (`pseudoFourier_complete_eigenbasis`), and Appendix A source-errata
counterexamples (`exp_bfdPartnerFreq_zero_leftNode_ne_neg_I_mul`,
`bfdSymbol1_violates_second_eigenvalue_system_four_one`,
`pseudoFourierAlpha2Literal_counterexample_four_one`) for Ditkowski, Le Blanc, and Shu
(`arXiv:2407.03338v1`, Appendix A, lines 1778–1965).
-/

public section
noncomputable section
open Matrix
open Real (cos sin pi sqrt)
open Complex (I exp)

namespace Papers.arxiv_2407_03338

/-! ### 1. Partner Frequency Split, Grid Coordinates & Phase Shifts -/
/-- High-frequency partner $\nu(\omega)$: $\omega - N$ for $\omega > 0$, else $\omega + N$. -/
def bfdPartnerFreq (N : ℕ) (ω : ℤ) : ℤ := if 0 < ω then ω - N else ω + N
theorem bfdPartnerFreq_def (N : ℕ) (ω : ℤ) :
    bfdPartnerFreq N ω = if 0 < ω then ω - (N : ℤ) else ω + N := by rfl
@[simp, grind =] theorem bfdPartnerFreq_of_pos (N : ℕ) {ω : ℤ} (hω : 0 < ω) :
    bfdPartnerFreq N ω = ω - N := by simp [bfdPartnerFreq, hω]
@[simp, grind =] theorem bfdPartnerFreq_of_nonpos (N : ℕ) {ω : ℤ} (hω : ω ≤ 0) :
    bfdPartnerFreq N ω = ω + N := by simp [bfdPartnerFreq, not_lt.mpr hω]
/-- On $-N < \omega < 0$, $\omega' = \nu(\omega)$ has $0 < \omega' < N$, $\nu(\omega') = \omega$. -/
theorem bfdPartnerFreq_involutive_of_neg {N : ℕ} {ω : ℤ} (hωN : -(N : ℤ) < ω) (hω0 : ω < 0) :
    0 < bfdPartnerFreq N ω ∧ bfdPartnerFreq N ω < N ∧ bfdPartnerFreq N (bfdPartnerFreq N ω) = ω :=
  by rw [bfdPartnerFreq_of_nonpos N hω0.le]
     exact ⟨by omega, by omega, by rw [bfdPartnerFreq_of_pos N (by omega)]; ring⟩
/-- Physical coordinate on $(0, 2\pi)$ of periodic block node `p = (j, s) : ZMod N × Fin 2`. -/
def pseudoFourierNodeCoord (N : ℕ) (p : ZMod N × Fin 2) : ℝ := bfdBlockNode (bfdStep N) p.1.val p.2
@[simp, grind =] theorem pseudoFourierNodeCoord_apply (N : ℕ) (j : ZMod N) (s : Fin 2) :
    pseudoFourierNodeCoord N (j, s) = bfdBlockNode (bfdStep N) j.val s := by rfl
/-- Unnormalized discrete exponential mode $p \mapsto e^{i k x_p}$ on `ZMod N × Fin 2`. -/
def pseudoFourierRawMode (N : ℕ) (k : ℤ) (p : ZMod N × Fin 2) : ℂ :=
  exp (I * (k : ℂ) * (pseudoFourierNodeCoord N p : ℂ))
@[simp, grind =] theorem pseudoFourierRawMode_apply (N : ℕ) (k : ℤ) (p : ZMod N × Fin 2) :
    pseudoFourierRawMode N k p = exp (I * (k : ℂ) * (pseudoFourierNodeCoord N p : ℂ)) := by rfl
/-- Normalized discrete Fourier mode $p \mapsto e^{i k x_p} / \sqrt{2\pi}$ on `ZMod N × Fin 2`. -/
def pseudoFourierMode (N : ℕ) (k : ℤ) (p : ZMod N × Fin 2) : ℂ :=
  pseudoFourierRawMode N k p / sqrt (2 * pi)
theorem pseudoFourierMode_def (N : ℕ) (k : ℤ) :
    pseudoFourierMode N k = fun p ↦ pseudoFourierRawMode N k p / sqrt (2 * pi) := by rfl
@[simp, grind =] theorem pseudoFourierMode_apply (N : ℕ) (k : ℤ) (p : ZMod N × Fin 2) :
    pseudoFourierMode N k p = pseudoFourierRawMode N k p / sqrt (2 * pi) := by rfl
private lemma mode_eq_inv_sqrt_smul (N : ℕ) (k : ℤ) :
    pseudoFourierMode N k = ((sqrt (2 * pi) : ℂ)⁻¹) • pseudoFourierRawMode N k := by
  ext q; simp [div_eq_inv_mul]
private lemma bfdBlockNode_formula (h : ℝ) (j : ℕ) (b : Fin 2) :
    bfdBlockNode h j b = h * (j : ℝ) + (2 * (b.val : ℝ) + 1) * h / 4 := by
  fin_cases b <;> simp [bfdBlockNode_zero, bfdBlockNode_one, bfdCellCenter_def] <;> ring
private lemma exp_neg_pi_div_two_I : exp (-(pi / 2 : ℂ) * I) = -I := by
  rw [show -(pi / 2 : ℂ) * I = -((pi / 2 : ℂ) * I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
private lemma exp_partner_blockNode {N : ℕ} (hN : 0 < N) (ω : ℤ) (j : ℕ) {s : ℤ}
    (hs : s = -1 ∨ s = 1) (b : Fin 2) :
    exp (I * ((ω + s * (N : ℤ) : ℤ) : ℂ) * (bfdBlockNode (bfdStep N) j b : ℂ)) =
      (s : ℂ) * (-1 : ℂ) ^ b.val * I * exp (I * (ω : ℂ) * (bfdBlockNode (bfdStep N) j b : ℂ)) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [show I * ((ω + s * (N : ℤ) : ℤ) : ℂ) * (bfdBlockNode (bfdStep N) j b : ℂ) =
      ((s * (j : ℤ) : ℤ) : ℂ) * (2 * pi * I) + ((s : ℂ) * (2 * (b.val : ℂ) + 1) * (pi / 2 : ℂ) * I +
        I * (ω : ℂ) * (bfdBlockNode (bfdStep N) j b : ℂ)) by
    rw [bfdBlockNode_formula, bfdStep_def]; push_cast; field_simp [hNc]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_add]
  congr 1; set q : ℂ := (pi / 2 : ℂ) * I
  rcases hs with rfl | rfl <;> rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Int.cast_neg, Int.cast_one,
      pow_zero, pow_one]
  · rw [show (-1 : ℂ) * (2 * 0 + 1) * (pi / 2 : ℂ) * I = -(pi / 2 : ℂ) * I by ring,
      exp_neg_pi_div_two_I]; ring
  · rw [show (-1 : ℂ) * (2 * 1 + 1) * (pi / 2 : ℂ) * I = ((-1 : ℤ) : ℂ) * (2 * pi * I) + q by
      dsimp [q]; push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    dsimp [q]; rw [Complex.exp_pi_div_two_mul_I]; ring
  · rw [show (1 : ℂ) * (2 * 0 + 1) * (pi / 2 : ℂ) * I = q by dsimp [q]; ring]
    dsimp [q]; rw [Complex.exp_pi_div_two_mul_I]; ring
  · rw [show (1 : ℂ) * (2 * 1 + 1) * (pi / 2 : ℂ) * I = ((1 : ℤ) : ℂ) * (2 * pi * I) +
      (-(pi / 2 : ℂ) * I) by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      exp_neg_pi_div_two_I]; ring
/-- For $\omega > 0$ and $N > 0$, $e^{i \nu x_{j-1/4}} = -i e^{i \omega x_{j-1/4}}$. -/
theorem exp_bfdPartnerFreq_leftNode_of_pos {N : ℕ} (hN : 0 < N) {ω : ℤ} (hω : 0 < ω) (j : ℕ) :
    exp (I * (bfdPartnerFreq N ω : ℂ) * (bfdBlockNode (bfdStep N) j 0 : ℂ)) =
      -I * exp (I * (ω : ℂ) * (bfdBlockNode (bfdStep N) j 0 : ℂ)) := by
  simpa [show bfdPartnerFreq N ω = ω + (-1 : ℤ) * N by rw [bfdPartnerFreq_of_pos N hω]; ring]
    using exp_partner_blockNode hN ω j (Or.inl rfl) 0
/-- For $\omega > 0$ and $N > 0$, $e^{i \nu x_{j+1/4}} = i e^{i \omega x_{j+1/4}}$. -/
theorem exp_bfdPartnerFreq_rightNode_of_pos {N : ℕ} (hN : 0 < N) {ω : ℤ} (hω : 0 < ω) (j : ℕ) :
    exp (I * (bfdPartnerFreq N ω : ℂ) * (bfdBlockNode (bfdStep N) j 1 : ℂ)) =
      I * exp (I * (ω : ℂ) * (bfdBlockNode (bfdStep N) j 1 : ℂ)) := by
  simpa [show bfdPartnerFreq N ω = ω + (-1 : ℤ) * N by rw [bfdPartnerFreq_of_pos N hω]; ring]
    using exp_partner_blockNode hN ω j (Or.inl rfl) 1
/-- For $\omega \le 0$ and $N > 0$, $e^{i \nu x_{j-1/4}} = i e^{i \omega x_{j-1/4}}$. -/
theorem exp_bfdPartnerFreq_leftNode_of_nonpos {N : ℕ} (hN : 0 < N) {ω : ℤ} (hω : ω ≤ 0) (j : ℕ) :
    exp (I * (bfdPartnerFreq N ω : ℂ) * (bfdBlockNode (bfdStep N) j 0 : ℂ)) =
      I * exp (I * (ω : ℂ) * (bfdBlockNode (bfdStep N) j 0 : ℂ)) := by
  simpa [show bfdPartnerFreq N ω = ω + (1 : ℤ) * N by rw [bfdPartnerFreq_of_nonpos N hω]; ring]
    using exp_partner_blockNode hN ω j (Or.inr rfl) 0
/-- For $\omega \le 0$ and $N > 0$, $e^{i \nu x_{j+1/4}} = -i e^{i \omega x_{j+1/4}}$. -/
theorem exp_bfdPartnerFreq_rightNode_of_nonpos {N : ℕ} (hN : 0 < N) {ω : ℤ} (hω : ω ≤ 0) (j : ℕ) :
    exp (I * (bfdPartnerFreq N ω : ℂ) * (bfdBlockNode (bfdStep N) j 1 : ℂ)) =
      -I * exp (I * (ω : ℂ) * (bfdBlockNode (bfdStep N) j 1 : ℂ)) := by
  simpa [show bfdPartnerFreq N ω = ω + (1 : ℤ) * N by rw [bfdPartnerFreq_of_nonpos N hω]; ring]
    using exp_partner_blockNode hN ω j (Or.inr rfl) 1
/-- Boundary check at $\omega = 0$ ($N > 0$): $e^{i \nu(0) x_{j-1/4}} = +i \ne -i e^0$. -/
theorem exp_bfdPartnerFreq_zero_leftNode_ne_neg_I_mul {N : ℕ} (hN : 0 < N) (j : ℕ) :
    exp (I * (bfdPartnerFreq N 0 : ℂ) * (bfdBlockNode (bfdStep N) j 0 : ℂ)) = I ∧
      exp (I * (bfdPartnerFreq N 0 : ℂ) * (bfdBlockNode (bfdStep N) j 0 : ℂ)) ≠
        -I * exp (I * ((0 : ℤ) : ℂ) * (bfdBlockNode (bfdStep N) j 0 : ℂ)) := by
  have hI := exp_bfdPartnerFreq_leftNode_of_nonpos hN (ω := 0) le_rfl j
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at hI ⊢
  exact ⟨hI, fun hEq ↦ by have h := congrArg Complex.im (hI.symm.trans hEq); norm_num at h⟩

/-! ### 2. Complexified Periodic BFD Operator & Exact Mode Multipliers -/
/-- Complex-linear periodic two-point BFD Laplacian operator $Q$ on `ZMod N × Fin 2 → ℂ`. -/
def pseudoFourierStencil (N : ℕ) (c : ℝ) : (ZMod N × Fin 2 → ℂ) →ₗ[ℂ] (ZMod N × Fin 2 → ℂ) where
  toFun u p := ∑ r : Fin 2, ((bfdBlockA (bfdStep N) c p.2 r : ℂ) * u (p.1 - 1, r) +
    (bfdBlockB (bfdStep N) c p.2 r : ℂ) * u (p.1, r) +
    (bfdBlockC (bfdStep N) c p.2 r : ℂ) * u (p.1 + 1, r))
  map_add' u v := by ext; simp [Fin.sum_univ_two]; ring
  map_smul' α u := by ext; simp [Fin.sum_univ_two]; ring
@[simp, grind =] theorem pseudoFourierStencil_apply_zero (N : ℕ) (c : ℝ) (u : ZMod N × Fin 2 → ℂ)
    (j : ZMod N) : pseudoFourierStencil N c u (j, 0) = (1 / (3 * (bfdStep N : ℂ) ^ 2)) *
      ((-u (j - 1, 0) + 16 * u (j - 1, 1) - 30 * u (j, 0) + 16 * u (j, 1) - u (j + 1, 0)) +
        (c : ℂ) * (u (j - 1, 0) - 5 * u (j - 1, 1) + 10 * u (j, 0) - 10 * u (j, 1) +
          5 * u (j + 1, 0) - u (j + 1, 1))) := by
  simp only [pseudoFourierStencil, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
    bfdBlockA_zero_zero, bfdBlockA_zero_one, bfdBlockB_zero_zero, bfdBlockB_zero_one,
    bfdBlockC_zero_zero, bfdBlockC_zero_one]; push_cast; ring
@[simp, grind =] theorem pseudoFourierStencil_apply_one (N : ℕ) (c : ℝ) (u : ZMod N × Fin 2 → ℂ)
    (j : ZMod N) : pseudoFourierStencil N c u (j, 1) = (1 / (3 * (bfdStep N : ℂ) ^ 2)) *
      ((-u (j - 1, 1) + 16 * u (j, 0) - 30 * u (j, 1) + 16 * u (j + 1, 0) - u (j + 1, 1)) +
        (c : ℂ) * (-u (j - 1, 0) + 5 * u (j - 1, 1) - 10 * u (j, 0) + 10 * u (j, 1) -
          5 * u (j + 1, 0) + u (j + 1, 1))) := by
  simp only [pseudoFourierStencil, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_two,
    bfdBlockA_one_zero, bfdBlockA_one_one, bfdBlockB_one_zero, bfdBlockB_one_one,
    bfdBlockC_one_zero, bfdBlockC_one_one]; push_cast; ring
/-- Agreement of `pseudoFourierStencil N c` with `(bfdPeriodicMatrix N h c).map ofReal *ᵥ u`. -/
theorem pseudoFourierStencil_eq_bfdPeriodicMatrix_map {N : ℕ} [NeZero N] (c : ℝ)
    (u : ZMod N × Fin 2 → ℂ) :
    pseudoFourierStencil N c u = (bfdPeriodicMatrix N (bfdStep N) c).map Complex.ofReal *ᵥ u := by
  ext ⟨j, s⟩; have hite (k₀ : ZMod N) (M : Matrix (Fin 2) (Fin 2) ℝ) :
      (∑ k : ZMod N, ∑ r : Fin 2, ((if k = k₀ then M s r else 0 : ℝ) : ℂ) * u (k, r)) =
        ∑ r : Fin 2, (M s r : ℂ) * u (k₀, r) := by
    rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [hk])
      (fun hk₀ ↦ absurd (Finset.mem_univ _) hk₀)]; simp
  simp only [pseudoFourierStencil, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct,
    Matrix.map_apply, bfdPeriodicMatrix_apply, Fintype.sum_prod_type, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, hite]
/-- Linear-map form of `pseudoFourierStencil_eq_bfdPeriodicMatrix_map`. -/
theorem pseudoFourierStencil_eq_bfdPeriodicMatrix_toLin' {N : ℕ} [NeZero N] (c : ℝ) :
    pseudoFourierStencil N c = ((bfdPeriodicMatrix N (bfdStep N) c).map Complex.ofReal).toLin' :=
  LinearMap.ext fun u ↦ (pseudoFourierStencil_eq_bfdPeriodicMatrix_map c u).trans
    (Matrix.toLin'_apply _ u).symm
/-- Left-node low-frequency multiplier $\mu_1(h, c, \omega)$. -/
def bfdMu1 (h c ω : ℝ) : ℂ := (8 / (3 * (h : ℂ) ^ 2)) * (-(sin (h * ω / 4) : ℂ) ^ 2 *
  (7 - (cos (h * ω / 2) : ℂ)) - 4 * I * (c : ℂ) * exp (I * h * ω / 4) * (sin (h * ω / 4) : ℂ) ^ 5)
/-- Right-node low-frequency multiplier $\mu_2(h, c, \omega)$. -/
def bfdMu2 (h c ω : ℝ) : ℂ := (8 / (3 * (h : ℂ) ^ 2)) * (-(sin (h * ω / 4) : ℂ) ^ 2 *
  (7 - (cos (h * ω / 2) : ℂ)) + 4 * I * (c : ℂ) * exp (-I * h * ω / 4) * (sin (h * ω / 4) : ℂ) ^ 5)
/-- Left-node high-frequency multiplier $\sigma_1(h, c, \omega)$. -/
def bfdSigma1 (h c ω : ℝ) : ℂ := (8 / (3 * (h : ℂ) ^ 2)) * (-(cos (h * ω / 4) : ℂ) ^ 2 *
  (7 + (cos (h * ω / 2) : ℂ)) + 4 * (c : ℂ) * exp (I * h * ω / 4) * (cos (h * ω / 4) : ℂ) ^ 5)
/-- Right-node high-frequency multiplier $\sigma_2(h, c, \omega)$. -/
def bfdSigma2 (h c ω : ℝ) : ℂ := (8 / (3 * (h : ℂ) ^ 2)) * (-(cos (h * ω / 4) : ℂ) ^ 2 *
  (7 + (cos (h * ω / 2) : ℂ)) + 4 * (c : ℂ) * exp (-I * h * ω / 4) * (cos (h * ω / 4) : ℂ) ^ 5)
private lemma conj_bfdMu1_Sigma1 (h c ω : ℝ) : (starRingEnd ℂ) (bfdMu1 h c ω) = bfdMu2 h c ω ∧
    (starRingEnd ℂ) (bfdSigma1 h c ω) = bfdSigma2 h c ω := by
  have hexp : (starRingEnd ℂ) (exp (I * (h : ℂ) * (ω : ℂ) / 4)) =
      exp (-I * (h : ℂ) * (ω : ℂ) / 4) := by rw [← Complex.exp_conj]; congr 1; simp [map_ofNat]
  exact ⟨by dsimp [bfdMu1, bfdMu2]; simp only [map_mul, map_div₀, map_sub, map_neg, map_pow,
      map_ofNat, Complex.conj_ofReal, Complex.conj_I, hexp]; ring,
    by dsimp [bfdSigma1, bfdSigma2]; simp only [map_mul, map_div₀, map_add, map_neg, map_pow,
      map_ofNat, Complex.conj_ofReal, hexp]⟩
private lemma exp_quarter_cos_sin (θ : ℝ) : exp (I * (θ : ℂ)) = (cos θ : ℂ) + (sin θ : ℂ) * I ∧
    exp (-I * (θ : ℂ)) = (cos θ : ℂ) - (sin θ : ℂ) * I := by
  refine ⟨by rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin], ?_⟩
  rw [show -I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring
private lemma rawMode_from_prev {N : ℕ} [NeZero N] (ω : ℤ) (j : ZMod N) (m : ℕ) (b : Fin 2) :
    pseudoFourierRawMode N ω (j - 1 + (m : ZMod N), b) =
      ((cos (bfdStep N * ω / 4) : ℂ) + (sin (bfdStep N * ω / 4) : ℂ) * I) ^ (4 * m + 2 * b.val) *
        pseudoFourierRawMode N ω (j - 1, 0) := by
  set h := bfdStep N; have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨q, hq⟩ := (show ((j - 1 + (m : ZMod N)).val : ℤ) ≡ ((j - 1).val : ℤ) + m [ZMOD (N : ℤ)] by
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp).symm.dvd
  have hval : ((j - 1 + (m : ZMod N)).val : ℝ) = ((j - 1).val : ℝ) + m + (N : ℝ) * (q : ℝ) := by
    exact_mod_cast (show ((j - 1 + (m : ZMod N)).val : ℤ) =
      ((j - 1).val : ℤ) + m + (N : ℤ) * q by linarith)
  rw [← (exp_quarter_cos_sin (h * ω / 4)).1, ← Complex.exp_nat_mul]
  simp only [pseudoFourierRawMode_apply, pseudoFourierNodeCoord_apply, bfdBlockNode_formula,
    Fin.val_zero, Nat.cast_zero, mul_zero, zero_add, one_mul, hval, ← Complex.exp_add]; dsimp [h]
  rw [show I * (ω : ℂ) * ((bfdStep N * (((j - 1).val : ℝ) + m + (N : ℝ) * (q : ℝ)) +
        (2 * (b.val : ℝ) + 1) * bfdStep N / 4 : ℝ) : ℂ) = ((ω * q : ℤ) : ℂ) * (2 * pi * I) +
      (((4 * m + 2 * b.val : ℕ) : ℂ) * (I * ((bfdStep N * ω / 4 : ℝ) : ℂ)) +
        I * (ω : ℂ) * ((bfdStep N * ((j - 1).val : ℝ) + bfdStep N / 4 : ℝ) : ℂ)) by
      rw [bfdStep_def]; push_cast; field_simp [hNc]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
private lemma stencil_rawMode_both {N : ℕ} [NeZero N] (c : ℝ) (ω : ℤ) (j : ZMod N) :
    pseudoFourierStencil N c (pseudoFourierRawMode N ω) (j, 0) =
      bfdMu1 (bfdStep N) c ω * pseudoFourierRawMode N ω (j, 0) ∧
    pseudoFourierStencil N c (pseudoFourierRawMode N ω) (j, 1) =
      bfdMu2 (bfdStep N) c ω * pseudoFourierRawMode N ω (j, 1) := by
  set h := bfdStep N; set θ := h * ω / 4; have hI : I ^ 2 = -1 := Complex.I_sq
  have hCS : (cos θ : ℂ) ^ 2 + (sin θ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hexp_pos : exp (I * (h : ℂ) * (ω : ℂ) / 4) = (cos θ : ℂ) + (sin θ : ℂ) * I := by
    rw [show I * (h : ℂ) * (ω : ℂ) / 4 = I * (θ : ℂ) by dsimp [θ]; push_cast; ring]
    exact (exp_quarter_cos_sin θ).1
  have hexp_neg : exp (-I * (h : ℂ) * (ω : ℂ) / 4) = (cos θ : ℂ) - (sin θ : ℂ) * I := by
    rw [show -I * (h : ℂ) * (ω : ℂ) / 4 = -I * (θ : ℂ) by dsimp [θ]; push_cast; ring]
    exact (exp_quarter_cos_sin θ).2
  have hc2 : (cos (h * ω / 2) : ℂ) = (cos θ : ℂ) ^ 2 - (sin θ : ℂ) ^ 2 := by
    rw [show h * (ω : ℝ) / 2 = 2 * θ by dsimp [θ]; ring, Real.cos_two_mul',
      Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
  have h_11 := rawMode_from_prev ω j 0 1; have h00 := rawMode_from_prev ω j 1 0
  have h01 := rawMode_from_prev ω j 1 1; have h10 := rawMode_from_prev ω j 2 0
  have h11 := rawMode_from_prev ω j 2 1
  simp only [Nat.cast_zero, Nat.cast_one, Fin.val_zero, Fin.val_one, mul_zero, mul_one, add_zero,
    sub_add_cancel] at h_11 h00 h01 h10 h11
  rw [show j - 1 + ((2 : ℕ) : ZMod N) = j + 1 by push_cast; ring] at h10 h11
  dsimp only [θ, h] at hCS hexp_pos hexp_neg hc2 h_11 h00 h01 h10 h11
  exact ⟨by rw [pseudoFourierStencil_apply_zero, bfdMu1, h_11, h00, h01, h10, h11,
      Complex.ofReal_intCast, hexp_pos, hc2]; grind,
    by rw [pseudoFourierStencil_apply_one, bfdMu2, h_11, h00, h01, h10, h11,
      Complex.ofReal_intCast, hexp_neg, hc2]; grind⟩
/-- Exact left-node action $(Q e^{i \omega \mathbf{x}})_{(j, 0)} = \mu_1 e^{i \omega x_{j-1/4}}$. -/
theorem pseudoFourierStencil_rawMode_zero {N : ℕ} [NeZero N] (c : ℝ) (ω : ℤ) (j : ZMod N) :
    pseudoFourierStencil N c (pseudoFourierRawMode N ω) (j, 0) =
      bfdMu1 (bfdStep N) c ω * pseudoFourierRawMode N ω (j, 0) := (stencil_rawMode_both c ω j).1
/-- Exact right-node action $(Q e^{i \omega \mathbf{x}})_{(j,1)} = \mu_2 e^{i \omega x_{j+1/4}}$. -/
theorem pseudoFourierStencil_rawMode_one {N : ℕ} [NeZero N] (c : ℝ) (ω : ℤ) (j : ZMod N) :
    pseudoFourierStencil N c (pseudoFourierRawMode N ω) (j, 1) =
      bfdMu2 (bfdStep N) c ω * pseudoFourierRawMode N ω (j, 1) := (stencil_rawMode_both c ω j).2
private lemma bfdMu_partner_eq_bfdSigma {N : ℕ} [NeZero N] (c : ℝ) (ω : ℤ) :
    bfdMu1 (bfdStep N) c (bfdPartnerFreq N ω) = bfdSigma1 (bfdStep N) c ω ∧
      bfdMu2 (bfdStep N) c (bfdPartnerFreq N ω) = bfdSigma2 (bfdStep N) c ω := by
  set h := bfdStep N; set s : ℤ := if 0 < ω then -1 else 1; set ν : ℝ := (bfdPartnerFreq N ω : ℝ)
  have hpart : bfdPartnerFreq N ω = ω + s * N := by
    dsimp only [s]; split_ifs with hω <;>
      [rw [bfdPartnerFreq_of_pos N hω]; rw [bfdPartnerFreq_of_nonpos N (not_lt.mp hω)]] <;> ring
  have hν : h * ν = h * ω + (s : ℝ) * (2 * pi) := by
    dsimp only [ν]; rw [hpart]; push_cast; linear_combination (s : ℝ) * bfdStep_mul_natCast N
  have hs_or : s = -1 ∨ s = 1 := by dsimp only [s]; split_ifs <;> simp
  have hs : (s : ℂ) ^ 2 = 1 := by rcases hs_or with hs1 | hs1 <;> rw [hs1] <;> norm_num
  have hcos : cos (h * ν / 2) = -cos (h * ω / 2) := by
    rcases hs_or with hs1 | hs1 <;> (have hν' := hν; rw [hs1] at hν'; push_cast at hν')
    · rw [show h * ν / 2 = h * ω / 2 - pi by linarith, Real.cos_sub_pi]
    · rw [show h * ν / 2 = h * ω / 2 + pi by linarith, Real.cos_add_pi]
  have hsin : sin (h * ν / 4) = (s : ℝ) * cos (h * ω / 4) := by
    rcases hs_or with hs1 | hs1 <;> rw [hs1] at hν ⊢ <;> push_cast at hν ⊢
    · rw [show h * ν / 4 = h * ω / 4 - pi / 2 by linarith, Real.sin_sub_pi_div_two]; ring
    · rw [show h * ν / 4 = h * ω / 4 + pi / 2 by linarith, Real.sin_add_pi_div_two]; ring
  have he1 : exp (I * (h : ℂ) * (ν : ℂ) / 4) = (s : ℂ) * I * exp (I * (h : ℂ) * (ω : ℂ) / 4) := by
    have hνc : (h : ℂ) * (ν : ℂ) = (h : ℂ) * (ω : ℂ) + (s : ℂ) * (2 * pi) := by exact_mod_cast hν
    rw [show I * (h : ℂ) * (ν : ℂ) / 4 = (s : ℂ) * (pi / 2 : ℂ) * I + I * (h : ℂ) * (ω : ℂ) / 4 by
      linear_combination (I / 4) * hνc, Complex.exp_add]
    rcases hs_or with hs1 | hs1 <;> rw [hs1] <;> push_cast
    · rw [neg_one_mul, exp_neg_pi_div_two_I]; ring
    · rw [one_mul, Complex.exp_pi_div_two_mul_I, one_mul]
  have hI : I ^ 2 = -1 := Complex.I_sq
  have h1 : bfdMu1 h c ν = bfdSigma1 h c ω := by
    dsimp only [bfdMu1, bfdSigma1]; rw [hsin, hcos, he1]; push_cast; grind
  exact ⟨h1, by rw [← (conj_bfdMu1_Sigma1 h c ν).1, ← (conj_bfdMu1_Sigma1 h c ω).2, h1]⟩
/-- Left-node partner action $(Q e^{i\nu\mathbf{x}})_{(j,0)} = \sigma_1 e^{i\nu x_{j-1/4}}$. -/
theorem pseudoFourierStencil_partnerRawMode_zero {N : ℕ} [NeZero N] (c : ℝ) (ω : ℤ) (j : ZMod N) :
    pseudoFourierStencil N c (pseudoFourierRawMode N (bfdPartnerFreq N ω)) (j, 0) =
      bfdSigma1 (bfdStep N) c ω * pseudoFourierRawMode N (bfdPartnerFreq N ω) (j, 0) := by
  rw [pseudoFourierStencil_rawMode_zero, (bfdMu_partner_eq_bfdSigma c ω).1]
/-- Right-node partner action $(Q e^{i\nu\mathbf{x}})_{(j,1)} = \sigma_2 e^{i\nu x_{j+1/4}}$. -/
theorem pseudoFourierStencil_partnerRawMode_one {N : ℕ} [NeZero N] (c : ℝ) (ω : ℤ) (j : ZMod N) :
    pseudoFourierStencil N c (pseudoFourierRawMode N (bfdPartnerFreq N ω)) (j, 1) =
      bfdSigma2 (bfdStep N) c ω * pseudoFourierRawMode N (bfdPartnerFreq N ω) (j, 1) := by
  rw [pseudoFourierStencil_rawMode_one, (bfdMu_partner_eq_bfdSigma c ω).2]

/-! ### 3. Coupled Eigenvalue System, Symbols, Normalized Eigenvectors & Errata -/
/-- Auxiliary trigonometric polynomial $\Omega(h, c, \omega)$. -/
def bfdOmega (h c ω : ℝ) : ℝ := -cos (h * ω / 2) * (16 - (7 + cos (h * ω)) * c)
theorem bfdOmega_def (h c ω : ℝ) :
    bfdOmega h c ω = -cos (h * ω / 2) * (16 - (7 + cos (h * ω)) * c) := by rfl
/-- Discriminant root $\Delta(h, c, \omega) = \sqrt{\Omega^2 + 4 c^2 \sin^6(h \omega / 2)}$. -/
def bfdDelta (h c ω : ℝ) : ℝ := sqrt (bfdOmega h c ω ^ 2 + 4 * c ^ 2 * sin (h * ω / 2) ^ 6)
theorem bfdDelta_def (h c ω : ℝ) :
    bfdDelta h c ω = sqrt (bfdOmega h c ω ^ 2 + 4 * c ^ 2 * sin (h * ω / 2) ^ 6) := by rfl
/-- Principal BFD eigenvalue symbol $\hat{Q}_1(h, c, \omega)$ with $+\Delta$. -/
def bfdSymbol1 (h c ω : ℝ) : ℝ :=
  (2 / (3 * h ^ 2)) * (-(15 + cos (h * ω)) + (5 + 3 * cos (h * ω)) * c + bfdDelta h c ω)
theorem bfdSymbol1_def (h c ω : ℝ) : bfdSymbol1 h c ω =
    (2 / (3 * h ^ 2)) * (-(15 + cos (h * ω)) + (5 + 3 * cos (h * ω)) * c + bfdDelta h c ω) := by rfl
/-- Parasitic BFD eigenvalue symbol $\hat{Q}_2(h, c, \omega)$ with $-\Delta$. -/
def bfdSymbol2 (h c ω : ℝ) : ℝ :=
  (2 / (3 * h ^ 2)) * (-(15 + cos (h * ω)) + (5 + 3 * cos (h * ω)) * c - bfdDelta h c ω)
theorem bfdSymbol2_def (h c ω : ℝ) : bfdSymbol2 h c ω =
    (2 / (3 * h ^ 2)) * (-(15 + cos (h * ω)) + (5 + 3 * cos (h * ω)) * c - bfdDelta h c ω) := by rfl
/-- First mode ratio $r_1 = i (\Omega + \Delta) / (16 c \sin(h\omega/4)\cos^5(h\omega/4))$. -/
def bfdRatio1 (h c ω : ℝ) : ℂ := (((bfdOmega h c ω + bfdDelta h c ω) /
  (16 * c * sin (h * ω / 4) * cos (h * ω / 4) ^ 5) : ℝ) : ℂ) * I
theorem bfdRatio1_def (h c ω : ℝ) : bfdRatio1 h c ω = (((bfdOmega h c ω + bfdDelta h c ω) /
    (16 * c * sin (h * ω / 4) * cos (h * ω / 4) ^ 5) : ℝ) : ℂ) * I := by rfl
/-- Second mode ratio $r_2 = i (\Omega - \Delta) / (16 c \sin(h\omega/4)\cos^5(h\omega/4))$. -/
def bfdRatio2 (h c ω : ℝ) : ℂ := (((bfdOmega h c ω - bfdDelta h c ω) /
  (16 * c * sin (h * ω / 4) * cos (h * ω / 4) ^ 5) : ℝ) : ℂ) * I
theorem bfdRatio2_def (h c ω : ℝ) : bfdRatio2 h c ω = (((bfdOmega h c ω - bfdDelta h c ω) /
    (16 * c * sin (h * ω / 4) * cos (h * ω / 4) ^ 5) : ℝ) : ℂ) * I := by rfl
private lemma bfdRatio_sign_system {h c ω s : ℝ} (hs : s ^ 2 = 1) (hc : c ≠ 0)
    (hsin : sin (h * ω / 4) ≠ 0) (hcos : cos (h * ω / 4) ≠ 0) :
    let r : ℂ := (((bfdOmega h c ω + s * bfdDelta h c ω) /
      (16 * c * sin (h * ω / 4) * cos (h * ω / 4) ^ 5) : ℝ) : ℂ) * I
    let Qhat : ℂ := (((2 / (3 * h ^ 2)) *
      (-(15 + cos (h * ω)) + (5 + 3 * cos (h * ω)) * c + s * bfdDelta h c ω) : ℝ) : ℂ)
    bfdMu1 h c ω - bfdSigma1 h c ω * r = Qhat * (1 - r) ∧
      bfdMu2 h c ω + bfdSigma2 h c ω * r = Qhat * (1 + r) := by
  intro r Qhat; set θ := h * ω / 4; set cr := cos θ; set sr := sin θ
  set Ω := bfdOmega h c ω; set Δ := bfdDelta h c ω; set κ : ℂ := 2 / (3 * (h : ℂ) ^ 2)
  set m12 := 16 * c * sr * cr ^ 5; set m21 := 16 * c * sr ^ 5 * cr
  set mid := -(15 + cos (h * ω)) + (5 + 3 * cos (h * ω)) * c
  have hc2 : cr ^ 2 = (1 + cos (h * ω / 2)) / 2 := by
    rw [show h * ω / 2 = 2 * θ by dsimp [θ]; ring, Real.cos_two_mul]; ring
  have hs2 : sr ^ 2 = (1 - cos (h * ω / 2)) / 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hc4 : cos (h * ω) = 2 * cos (h * ω / 2) ^ 2 - 1 := by
    nth_rw 1 [show h * ω = 2 * (h * ω / 2) by ring]; exact Real.cos_two_mul _
  have hm11 : 4 * (-sr ^ 2 * (7 - cos (h * ω / 2)) + 4 * c * (sr ^ 2) ^ 3) = mid - Ω := by
    simp only [mid, Ω, bfdOmega_def, hs2, hc4]; ring
  have hm22 : 4 * (-cr ^ 2 * (7 + cos (h * ω / 2)) + 4 * c * (cr ^ 2) ^ 3) = mid + Ω := by
    simp only [mid, Ω, bfdOmega_def, hc2, hc4]; ring
  have hm12_21 : m12 * m21 = Δ ^ 2 - Ω ^ 2 := by
    dsimp only [Ω, Δ]; rw [bfdDelta_def, Real.sq_sqrt (by positivity),
      show h * ω / 2 = 2 * θ by dsimp [θ]; ring, Real.sin_two_mul]; simp only [m12, m21]; ring
  have hm12_ne : m12 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) hsin) (pow_ne_zero 5 hcos)
  set u := (Ω + s * Δ) / m12; set q := mid + s * Δ
  have hu : m12 * u = Ω + s * Δ := mul_div_cancel₀ _ hm12_ne
  have h1c : ((mid - Ω : ℝ) : ℂ) + (m12 : ℂ) * (u : ℂ) = (q : ℂ) := by
    exact_mod_cast (show (mid - Ω) + m12 * u = q by rw [hu]; dsimp [q]; ring)
  have h2c : (m21 : ℂ) + ((mid + Ω : ℝ) : ℂ) * (u : ℂ) = (q : ℂ) * (u : ℂ) := by
    exact_mod_cast (mul_left_cancel₀ hm12_ne (by
      dsimp only [q]; linear_combination (hm12_21 + (mid + Ω - (mid + s * Δ)) * hu - Δ ^ 2 * hs)))
  have hexp1 : exp (I * (h : ℂ) * (ω : ℂ) / 4) = (cr : ℂ) + (sr : ℂ) * I := by
    rw [show I * (h : ℂ) * (ω : ℂ) / 4 = I * (θ : ℂ) by dsimp [θ]; push_cast; ring]
    exact (exp_quarter_cos_sin θ).1
  have hmu1 : bfdMu1 h c ω = κ * (((mid - Ω : ℝ) : ℂ) - I * (m21 : ℂ)) := by
    dsimp only [bfdMu1]; rw [← hm11]; dsimp only [θ, cr, sr, m21, κ] at hexp1 ⊢; rw [hexp1]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    linear_combination (-(32 / (3 * (h : ℂ) ^ 2)) * (c : ℂ) * (sin (h * ω / 4) : ℂ) ^ 6 *
      Complex.I_sq)
  have hsig1 : bfdSigma1 h c ω = κ * (((mid + Ω : ℝ) : ℂ) + I * (m12 : ℂ)) := by
    dsimp only [bfdSigma1]; rw [← hm22]; dsimp only [θ, cr, sr, m12, κ] at hexp1 ⊢; rw [hexp1]
    push_cast; ring
  have eq1 : bfdMu1 h c ω - bfdSigma1 h c ω * r = Qhat * (1 - r) := by
    rw [hmu1, hsig1, show r = (u : ℂ) * I from rfl,
      show Qhat = κ * (q : ℂ) by dsimp [Qhat, q, mid, κ, Δ]; push_cast; ring]
    linear_combination (κ * h1c - κ * I * h2c - κ * (m12 : ℂ) * (u : ℂ) * Complex.I_sq)
  refine ⟨eq1, ?_⟩; have hconj := congrArg (starRingEnd ℂ) eq1
  simp only [map_sub, map_mul, map_one, (conj_bfdMu1_Sigma1 h c ω).1, (conj_bfdMu1_Sigma1 h c ω).2,
    show (starRingEnd ℂ) r = -r by change (starRingEnd ℂ) ((u : ℂ) * I) = -((u : ℂ) * I); rw [
      map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg],
    show (starRingEnd ℂ) Qhat = Qhat by dsimp [Qhat]; exact Complex.conj_ofReal _] at hconj
  linear_combination hconj
private lemma quarter_angle_sin_cos_pos {N : ℕ} {ω : ℤ} (hω0 : 0 < ω) (hωN : ω < N) :
    0 < sin (bfdStep N * ω / 4) ∧ 0 < cos (bfdStep N * ω / 4) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (hω0.trans hωN)
  have hωr : 0 < (ω : ℝ) := by exact_mod_cast hω0
  have hωNr : (ω : ℝ) < (N : ℝ) := by exact_mod_cast hωN
  rw [bfdStep_def]; have hθ_pos : 0 < (2 * pi / (N : ℝ)) * ω / 4 := by positivity
  have hθ_lt : (2 * pi / (N : ℝ)) * ω / 4 < pi / 2 := by
    rw [show (2 * pi / (N : ℝ)) * (ω : ℝ) / 4 = (pi / 2) * ((ω : ℝ) / (N : ℝ)) by ring]
    nlinarith [Real.pi_pos, (div_lt_one hN).mpr hωNr]
  exact ⟨Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_lt⟩⟩
/-- Coupled $2 \times 2$ BFD eigenvalue system for $(r_1, \hat{Q}_1)$ and $(r_2, \hat{Q}_2)$. -/
theorem bfdRatio_bfdSymbol_eigenvalue_system {N : ℕ} {ω : ℤ} (hω0 : 0 < ω) (hωN : ω < N)
    {c : ℝ} (hc : c ≠ 0) :
    let h := bfdStep N
    (bfdMu1 h c ω - bfdSigma1 h c ω * bfdRatio1 h c ω =
        (bfdSymbol1 h c ω : ℂ) * (1 - bfdRatio1 h c ω) ∧
      bfdMu2 h c ω + bfdSigma2 h c ω * bfdRatio1 h c ω =
        (bfdSymbol1 h c ω : ℂ) * (1 + bfdRatio1 h c ω)) ∧
    (bfdMu1 h c ω - bfdSigma1 h c ω * bfdRatio2 h c ω =
        (bfdSymbol2 h c ω : ℂ) * (1 - bfdRatio2 h c ω) ∧
      bfdMu2 h c ω + bfdSigma2 h c ω * bfdRatio2 h c ω =
        (bfdSymbol2 h c ω : ℂ) * (1 + bfdRatio2 h c ω)) :=
  let ⟨hs, hcs⟩ := quarter_angle_sin_cos_pos hω0 hωN
  ⟨by simpa only [one_mul, bfdRatio1_def, bfdSymbol1_def] using
      bfdRatio_sign_system (s := 1) (by norm_num) hc hs.ne' hcs.ne',
    by simpa only [neg_one_mul, ← sub_eq_add_neg, bfdRatio2_def, bfdSymbol2_def] using
      bfdRatio_sign_system (s := -1) (by norm_num) hc hs.ne' hcs.ne'⟩
private lemma abs_bfdOmega_lt_bfdDelta {N : ℕ} {ω : ℤ} (hω0 : 0 < ω) (hωN : ω < N) {c : ℝ}
    (hc : c ≠ 0) : |bfdOmega (bfdStep N) c ω| < bfdDelta (bfdStep N) c ω := by
  obtain ⟨hs, hcs⟩ := quarter_angle_sin_cos_pos hω0 hωN
  have hsin2 : 0 < sin (bfdStep N * ω / 2) := by
    rw [show bfdStep N * (ω : ℝ) / 2 = 2 * (bfdStep N * ω / 4) by ring, Real.sin_two_mul]
    positivity
  rw [bfdDelta_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _)
    (by linarith [show 0 < 4 * c ^ 2 * sin (bfdStep N * ω / 2) ^ 6 by positivity])
/-- Strict positivity of $\Delta(h, c, \omega)$ on $0 < \omega < N$ when $c \ne 0$. -/
theorem bfdDelta_pos_of_mode {N : ℕ} {ω : ℤ} (hω0 : 0 < ω) (hωN : ω < N) {c : ℝ} (hc : c ≠ 0) :
    0 < bfdDelta (bfdStep N) c ω :=
  (abs_nonneg _).trans_lt (abs_bfdOmega_lt_bfdDelta hω0 hωN hc)
/-- Non-vanishing of $r_2$ and distinctness $r_1 \ne r_2$ on $0 < \omega < N$ when $c \ne 0$. -/
theorem bfdRatio2_ne_zero_and_bfdRatio1_ne_bfdRatio2 {N : ℕ} {ω : ℤ} (hω0 : 0 < ω) (hωN : ω < N)
    {c : ℝ} (hc : c ≠ 0) :
    bfdRatio2 (bfdStep N) c ω ≠ 0 ∧ bfdRatio1 (bfdStep N) c ω ≠ bfdRatio2 (bfdStep N) c ω := by
  set h := bfdStep N; obtain ⟨hs, hcs⟩ := quarter_angle_sin_cos_pos hω0 hωN
  have hden : 16 * c * sin (h * ω / 4) * cos (h * ω / 4) ^ 5 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc) hs.ne') (pow_ne_zero 5 hcs.ne')
  have hnum : bfdOmega h c ω - bfdDelta h c ω < 0 := by
    linarith [le_abs_self (bfdOmega h c ω), abs_bfdOmega_lt_bfdDelta hω0 hωN hc]
  refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hnum.ne hden)) Complex.I_ne_zero,
    fun heq ↦ ?_⟩; rw [bfdRatio1_def, bfdRatio2_def] at heq
  linarith [bfdDelta_pos_of_mode hω0 hωN hc,
    (div_left_inj₀ hden).mp (Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero heq))]
/-- Counterexample on $(N, \omega, c) = (4, 1, -4/13)$: $\hat{Q}_2$ solves the second eigenvalue
system whereas substituting $\hat{Q}_1$ ($+\Delta$) violates it. -/
theorem bfdSymbol1_violates_second_eigenvalue_system_four_one :
    let h := bfdStep 4; let c : ℝ := -4 / 13; let ω : ℤ := 1
    0 < bfdDelta h c ω ∧
      (bfdMu1 h c ω - bfdSigma1 h c ω * bfdRatio2 h c ω =
          (bfdSymbol2 h c ω : ℂ) * (1 - bfdRatio2 h c ω) ∧
        bfdMu2 h c ω + bfdSigma2 h c ω * bfdRatio2 h c ω =
          (bfdSymbol2 h c ω : ℂ) * (1 + bfdRatio2 h c ω)) ∧
      ¬(bfdMu1 h c ω - bfdSigma1 h c ω * bfdRatio2 h c ω =
          (bfdSymbol1 h c ω : ℂ) * (1 - bfdRatio2 h c ω) ∧
        bfdMu2 h c ω + bfdSigma2 h c ω * bfdRatio2 h c ω =
          (bfdSymbol1 h c ω : ℂ) * (1 + bfdRatio2 h c ω)) := by
  intro h c ω; have hc : c ≠ 0 := by dsimp [c]; norm_num
  have hΔ := bfdDelta_pos_of_mode (N := 4) (ω := 1) (by norm_num) (by norm_num) hc
  have hsys := (bfdRatio_bfdSymbol_eigenvalue_system (N := 4) (ω := 1) (by norm_num)
    (by norm_num) hc).2; refine ⟨hΔ, hsys, fun ⟨heq1, heq2⟩ ↦ ?_⟩
  have h0c : ((bfdSymbol2 h c ω - bfdSymbol1 h c ω : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sub]
    linear_combination (-(heq1.symm.trans hsys.1 + heq2.symm.trans hsys.2) / 2)
  have hfac : (0 : ℝ) < 2 / (3 * h ^ 2) := by
    have := bfdStep_pos (N := 4) (by norm_num); dsimp [h]; positivity
  have hd := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h0c)
  rw [bfdSymbol1_def, bfdSymbol2_def] at hd; linarith [(mul_right_inj' hfac.ne').mp hd]
/-- First normalized eigenvector coefficient $\alpha_1 = 1 / \sqrt{1 + \|r_1\|^2}$. -/
def pseudoFourierAlpha1 (h c ω : ℝ) : ℂ := (1 / sqrt (1 + ‖bfdRatio1 h c ω‖ ^ 2) : ℝ)
theorem pseudoFourierAlpha1_def (h c ω : ℝ) :
    pseudoFourierAlpha1 h c ω = ((1 / sqrt (1 + ‖bfdRatio1 h c ω‖ ^ 2) : ℝ) : ℂ) := by rfl
/-- First normalized eigenvector coefficient $\beta_1 = -i r_1 / \sqrt{1 + \|r_1\|^2}$. -/
def pseudoFourierBeta1 (h c ω : ℝ) : ℂ :=
  -I * bfdRatio1 h c ω / (sqrt (1 + ‖bfdRatio1 h c ω‖ ^ 2) : ℝ)
theorem pseudoFourierBeta1_def (h c ω : ℝ) : pseudoFourierBeta1 h c ω =
    -I * bfdRatio1 h c ω / (sqrt (1 + ‖bfdRatio1 h c ω‖ ^ 2) : ℝ) := by rfl
/-- Repaired second coefficient $\alpha_2 = -i (r_2 / \|r_2\|) / \sqrt{1 + \|r_2\|^2}$. -/
def pseudoFourierAlpha2 (h c ω : ℝ) : ℂ :=
  -I * (bfdRatio2 h c ω / (‖bfdRatio2 h c ω‖ : ℝ)) / (sqrt (1 + ‖bfdRatio2 h c ω‖ ^ 2) : ℝ)
theorem pseudoFourierAlpha2_def (h c ω : ℝ) : pseudoFourierAlpha2 h c ω = -I *
    (bfdRatio2 h c ω / (‖bfdRatio2 h c ω‖ : ℝ)) / (sqrt (1 + ‖bfdRatio2 h c ω‖ ^ 2) : ℝ) := by rfl
/-- Literal printed coefficient $\alpha_{2,\mathrm{lit}} = +i(r_2/\|r_2\|)/\sqrt{1+\|r_2\|^2}$. -/
def pseudoFourierAlpha2Literal (h c ω : ℝ) : ℂ :=
  I * (bfdRatio2 h c ω / (‖bfdRatio2 h c ω‖ : ℝ)) / (sqrt (1 + ‖bfdRatio2 h c ω‖ ^ 2) : ℝ)
/-- Second normalized eigenvector coefficient $\beta_2 = \|r_2\| / \sqrt{1 + \|r_2\|^2}$. -/
def pseudoFourierBeta2 (h c ω : ℝ) : ℂ := (‖bfdRatio2 h c ω‖ / sqrt (1 + ‖bfdRatio2 h c ω‖ ^ 2) : ℝ)
theorem pseudoFourierBeta2_def (h c ω : ℝ) : pseudoFourierBeta2 h c ω =
    ((‖bfdRatio2 h c ω‖ / sqrt (1 + ‖bfdRatio2 h c ω‖ ^ 2) : ℝ) : ℂ) := by rfl
/-- Normalization $\|\alpha_1\|^2 + \|\beta_1\|^2 = 1$ and ratio $i \beta_1 / \alpha_1 = r_1$. -/
theorem pseudoFourierAlpha1_beta1_norm_and_ratio (h c ω : ℝ) :
    ‖pseudoFourierAlpha1 h c ω‖ ^ 2 + ‖pseudoFourierBeta1 h c ω‖ ^ 2 = 1 ∧
      I * pseudoFourierBeta1 h c ω / pseudoFourierAlpha1 h c ω = bfdRatio1 h c ω := by
  set S : ℝ := sqrt (1 + ‖bfdRatio1 h c ω‖ ^ 2)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = 1 + ‖bfdRatio1 h c ω‖ ^ 2 := Real.sq_sqrt (by positivity)
  have ha : pseudoFourierAlpha1 h c ω = ((1 / S : ℝ) : ℂ) := rfl
  have hb : pseudoFourierBeta1 h c ω = -I * bfdRatio1 h c ω / (S : ℂ) := rfl; refine ⟨?_, ?_⟩
  · rw [ha, hb, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hS_pos), norm_div,
      norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hS_pos]; field_simp [hS_pos.ne']; linarith [hS_sq]
  · rw [ha, hb]; have hSc : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
    push_cast; field_simp [hSc]; linear_combination (-bfdRatio1 h c ω * Complex.I_sq)
/-- Normalization $\|\alpha_2\|^2 + \|\beta_2\|^2 = 1$ and ratio $i \beta_2 / \alpha_2 = r_2$. -/
theorem pseudoFourierAlpha2_beta2_norm_and_ratio {h c ω : ℝ} (hr2 : bfdRatio2 h c ω ≠ 0) :
    ‖pseudoFourierAlpha2 h c ω‖ ^ 2 + ‖pseudoFourierBeta2 h c ω‖ ^ 2 = 1 ∧
      I * pseudoFourierBeta2 h c ω / pseudoFourierAlpha2 h c ω = bfdRatio2 h c ω := by
  set y : ℝ := (bfdOmega h c ω - bfdDelta h c ω) / (16 * c * sin (h * ω / 4) * cos (h * ω / 4) ^ 5)
  have hr_eq : bfdRatio2 h c ω = (y : ℂ) * I := rfl
  have hy_ne : y ≠ 0 := fun hy0 ↦ hr2 (by rw [hr_eq, hy0, Complex.ofReal_zero, zero_mul])
  set ay : ℝ := |y|; have hay_pos : 0 < ay := abs_pos.mpr hy_ne
  have hn_eq : ‖bfdRatio2 h c ω‖ = ay := by
    rw [hr_eq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  set S : ℝ := sqrt (1 + ay ^ 2); have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_sq : S ^ 2 = 1 + ay ^ 2 := Real.sq_sqrt (by positivity)
  have hayc : (ay : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hay_pos.ne'
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_ne
  have hSc : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
  have hα_real : pseudoFourierAlpha2 h c ω = ((y / (ay * S) : ℝ) : ℂ) := by
    rw [show pseudoFourierAlpha2 h c ω = -I * (((y : ℂ) * I) / (ay : ℂ)) / S by
      rw [pseudoFourierAlpha2_def, hn_eq, hr_eq]]
    push_cast; field_simp [hayc, hSc]; rw [Complex.I_sq]; norm_num
  have hβ_eq : pseudoFourierBeta2 h c ω = ((ay / S : ℝ) : ℂ) := by
    rw [pseudoFourierBeta2_def, hn_eq]
  refine ⟨by rw [hα_real, hβ_eq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]; field_simp [hay_pos.ne', hS_pos.ne']
             nlinarith [hS_sq, sq_abs y], ?_⟩
  rw [hα_real, hβ_eq, hr_eq]; have hysq_c : (ay : ℂ) ^ 2 = (y : ℂ) ^ 2 := by exact_mod_cast sq_abs y
  push_cast; field_simp [hayc, hyc, hSc]; rw [hysq_c]
/-- Counterexample on $(N, \omega, c) = (4, 1, -4/13)$: $\alpha_{2,\mathrm{lit}}$ gives
$i \beta_2 / \alpha_{2,\mathrm{lit}} = -r_2 \ne r_2$, whereas `pseudoFourierAlpha2` gives $r_2$. -/
theorem pseudoFourierAlpha2Literal_counterexample_four_one :
    let h := bfdStep 4; let c : ℝ := -4 / 13; let ω : ℤ := 1
    I * pseudoFourierBeta2 h c ω / pseudoFourierAlpha2Literal h c ω = -bfdRatio2 h c ω ∧
      I * pseudoFourierBeta2 h c ω / pseudoFourierAlpha2Literal h c ω ≠ bfdRatio2 h c ω ∧
      I * pseudoFourierBeta2 h c ω / pseudoFourierAlpha2 h c ω = bfdRatio2 h c ω := by
  intro h c ω; have hr2 := (bfdRatio2_ne_zero_and_bfdRatio1_ne_bfdRatio2 (N := 4) (ω := 1)
    (by norm_num) (by norm_num) (by dsimp [c]; norm_num : c ≠ 0)).1
  have hrep := (pseudoFourierAlpha2_beta2_norm_and_ratio hr2).2
  have hlit : I * pseudoFourierBeta2 h c ω / pseudoFourierAlpha2Literal h c ω =
      -bfdRatio2 h c ω := by
    rw [show pseudoFourierAlpha2Literal h c ω = -pseudoFourierAlpha2 h c ω by
      dsimp [pseudoFourierAlpha2Literal, pseudoFourierAlpha2]; ring, div_neg, hrep]
  exact ⟨hlit, by rw [hlit]; exact fun hEq ↦ hr2 (by linear_combination (-hEq / 2)), hrep⟩
/-- First normalized global eigenvector $\psi_1(\omega) = \alpha_1 E_\omega + \beta_1 E_\nu$. -/
def pseudoFourierEigenvec1 (N : ℕ) (c : ℝ) (ω : ℤ) : ZMod N × Fin 2 → ℂ :=
  pseudoFourierAlpha1 (bfdStep N) c ω • pseudoFourierMode N ω +
    pseudoFourierBeta1 (bfdStep N) c ω • pseudoFourierMode N (bfdPartnerFreq N ω)
theorem pseudoFourierEigenvec1_def (N : ℕ) (c : ℝ) (ω : ℤ) : pseudoFourierEigenvec1 N c ω =
    pseudoFourierAlpha1 (bfdStep N) c ω • pseudoFourierMode N ω +
      pseudoFourierBeta1 (bfdStep N) c ω • pseudoFourierMode N (bfdPartnerFreq N ω) := by rfl
/-- Second normalized global eigenvector $\psi_2(\omega) = \alpha_2 E_\omega + \beta_2 E_\nu$. -/
def pseudoFourierEigenvec2 (N : ℕ) (c : ℝ) (ω : ℤ) : ZMod N × Fin 2 → ℂ :=
  pseudoFourierAlpha2 (bfdStep N) c ω • pseudoFourierMode N ω +
    pseudoFourierBeta2 (bfdStep N) c ω • pseudoFourierMode N (bfdPartnerFreq N ω)
theorem pseudoFourierEigenvec2_def (N : ℕ) (c : ℝ) (ω : ℤ) : pseudoFourierEigenvec2 N c ω =
    pseudoFourierAlpha2 (bfdStep N) c ω • pseudoFourierMode N ω +
      pseudoFourierBeta2 (bfdStep N) c ω • pseudoFourierMode N (bfdPartnerFreq N ω) := by rfl
private lemma stencil_linear_comb_eig {N : ℕ} [NeZero N] {ω : ℤ} (hω0 : 0 < ω) (c : ℝ)
    (α β r Qhat : ℂ) (hr : β = -I * r * α)
    (heq1 : bfdMu1 (bfdStep N) c ω - bfdSigma1 (bfdStep N) c ω * r = Qhat * (1 - r))
    (heq2 : bfdMu2 (bfdStep N) c ω + bfdSigma2 (bfdStep N) c ω * r = Qhat * (1 + r)) :
    pseudoFourierStencil N c
        (α • pseudoFourierMode N ω + β • pseudoFourierMode N (bfdPartnerFreq N ω)) =
      Qhat • (α • pseudoFourierMode N ω + β • pseudoFourierMode N (bfdPartnerFreq N ω)) := by
  have hNpos : 0 < N := NeZero.pos N
  rw [mode_eq_inv_sqrt_smul N ω, mode_eq_inv_sqrt_smul N (bfdPartnerFreq N ω)]
  ext ⟨j, b⟩; rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl
  · simp only [LinearMap.map_add, LinearMap.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      pseudoFourierStencil_rawMode_zero, pseudoFourierRawMode_apply, pseudoFourierNodeCoord_apply]
    rw [(bfdMu_partner_eq_bfdSigma c ω).1, exp_bfdPartnerFreq_leftNode_of_pos hNpos hω0 j.val, hr]
    linear_combination (α * (sqrt (2 * pi) : ℂ)⁻¹ *
      exp (I * (ω : ℂ) * (bfdBlockNode (bfdStep N) j.val 0 : ℂ)) *
      (heq1 + r * (bfdSigma1 (bfdStep N) c ω - Qhat) * Complex.I_sq))
  · simp only [LinearMap.map_add, LinearMap.map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      pseudoFourierStencil_rawMode_one, pseudoFourierRawMode_apply, pseudoFourierNodeCoord_apply]
    rw [(bfdMu_partner_eq_bfdSigma c ω).2, exp_bfdPartnerFreq_rightNode_of_pos hNpos hω0 j.val, hr]
    linear_combination (α * (sqrt (2 * pi) : ℂ)⁻¹ *
      exp (I * (ω : ℂ) * (bfdBlockNode (bfdStep N) j.val 1 : ℂ)) *
      (heq2 - r * (bfdSigma2 (bfdStep N) c ω - Qhat) * Complex.I_sq))
private lemma beta_of_ratio_div {α β r : ℂ} (hα : α ≠ 0) (hrat : I * β / α = r) : β = -I * r * α :=
  by linear_combination (-I * ((div_eq_iff hα).mp hrat) + β * Complex.I_sq)
private lemma alpha12_ne_zero (h c ω : ℝ) {hr2 : bfdRatio2 h c ω ≠ 0} :
    pseudoFourierAlpha1 h c ω ≠ 0 ∧ pseudoFourierAlpha2 h c ω ≠ 0 :=
  ⟨Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'),
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (div_ne_zero hr2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr2))))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')⟩
/-- For $0 < \omega < N$ and $c \ne 0$, $Q \psi_1(\omega) = \hat{Q}_1 \psi_1(\omega)$. -/
theorem pseudoFourierStencil_eigenvec1 {N : ℕ} [NeZero N] {ω : ℤ} (hω0 : 0 < ω) (hωN : ω < N)
    {c : ℝ} (hc : c ≠ 0) : pseudoFourierStencil N c (pseudoFourierEigenvec1 N c ω) =
      (bfdSymbol1 (bfdStep N) c ω : ℂ) • pseudoFourierEigenvec1 N c ω := by
  obtain ⟨⟨heq1, heq2⟩, -⟩ := bfdRatio_bfdSymbol_eigenvalue_system hω0 hωN hc
  have hr2 := (bfdRatio2_ne_zero_and_bfdRatio1_ne_bfdRatio2 hω0 hωN hc).1
  exact stencil_linear_comb_eig hω0 c _ _ _ _ (beta_of_ratio_div
    (alpha12_ne_zero (bfdStep N) c ω (hr2 := hr2)).1
    (pseudoFourierAlpha1_beta1_norm_and_ratio _ c ω).2) heq1 heq2
/-- For $0 < \omega < N$ and $c \ne 0$, $Q \psi_2(\omega) = \hat{Q}_2 \psi_2(\omega)$. -/
theorem pseudoFourierStencil_eigenvec2 {N : ℕ} [NeZero N] {ω : ℤ} (hω0 : 0 < ω) (hωN : ω < N)
    {c : ℝ} (hc : c ≠ 0) : pseudoFourierStencil N c (pseudoFourierEigenvec2 N c ω) =
      (bfdSymbol2 (bfdStep N) c ω : ℂ) • pseudoFourierEigenvec2 N c ω := by
  obtain ⟨-, ⟨heq1, heq2⟩⟩ := bfdRatio_bfdSymbol_eigenvalue_system hω0 hωN hc
  have hr2 := (bfdRatio2_ne_zero_and_bfdRatio1_ne_bfdRatio2 hω0 hωN hc).1
  exact stencil_linear_comb_eig hω0 c _ _ _ _ (beta_of_ratio_div
    (alpha12_ne_zero (bfdStep N) c ω (hr2 := hr2)).2
    (pseudoFourierAlpha2_beta2_norm_and_ratio hr2).2) heq1 heq2
private lemma bfdSymbol_zero_freq (h : ℝ) {c : ℝ} (hc : c ≤ 2) :
    bfdSymbol1 h c 0 = 0 ∧ bfdSymbol2 h c 0 = -32 * (2 - c) / (3 * h ^ 2) := by
  have hΔ : bfdDelta h c 0 = 16 - 8 * c := by
    rw [bfdDelta_def, bfdOmega_def]; simp only [mul_zero, zero_div, Real.cos_zero, Real.sin_zero]
    rw [show (-(1 : ℝ) * (16 - (7 + 1) * c)) ^ 2 + 4 * c ^ 2 * 0 ^ 6 = (16 - 8 * c) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  rw [bfdSymbol1_def, bfdSymbol2_def, hΔ]; simp only [mul_zero, Real.cos_zero]
  exact ⟨by ring, by ring⟩
/-- At $\omega = 0$, $E_0$ lies in $\ker Q$ with eigenvalue $0 = \hat{Q}_1(h, c, 0)$ ($c \le 2$). -/
theorem pseudoFourierStencil_mode_zero {N : ℕ} [NeZero N] {c : ℝ} (hc : c ≤ 2) :
    pseudoFourierStencil N c (pseudoFourierMode N 0) = 0 ∧
      pseudoFourierStencil N c (pseudoFourierMode N 0) =
        (bfdSymbol1 (bfdStep N) c 0 : ℂ) • pseudoFourierMode N 0 := by
  have h0 : pseudoFourierStencil N c (pseudoFourierMode N 0) = 0 := by
    rw [mode_eq_inv_sqrt_smul, map_smul]; ext ⟨j, b⟩; fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        pseudoFourierStencil_rawMode_zero, pseudoFourierStencil_rawMode_one, bfdMu1, bfdMu2,
        Int.cast_zero, mul_zero, zero_div, Real.sin_zero, Complex.ofReal_zero] <;> ring
  exact ⟨h0, by rw [h0, (bfdSymbol_zero_freq (bfdStep N) hc).1, Complex.ofReal_zero, zero_smul]⟩
/-- At $\omega = 0$, $E_{\nu(0)} = E_N$ has eigenvalue $-32(2 - c)/(3 h^2) = \hat{Q}_2(h, c, 0)$. -/
theorem pseudoFourierStencil_partnerMode_zero {N : ℕ} [NeZero N] {c : ℝ} (hc : c ≤ 2) :
    pseudoFourierStencil N c (pseudoFourierMode N (bfdPartnerFreq N 0)) =
      ((-32 * (2 - c) / (3 * bfdStep N ^ 2) : ℝ) : ℂ) •
        pseudoFourierMode N (bfdPartnerFreq N 0) ∧
      pseudoFourierStencil N c (pseudoFourierMode N (bfdPartnerFreq N 0)) =
        (bfdSymbol2 (bfdStep N) c 0 : ℂ) • pseudoFourierMode N (bfdPartnerFreq N 0) := by
  have h1 : pseudoFourierStencil N c (pseudoFourierMode N (bfdPartnerFreq N 0)) =
      ((-32 * (2 - c) / (3 * bfdStep N ^ 2) : ℝ) : ℂ) •
        pseudoFourierMode N (bfdPartnerFreq N 0) := by
    rw [mode_eq_inv_sqrt_smul, map_smul]; ext ⟨j, b⟩; fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul,
        pseudoFourierStencil_partnerRawMode_zero, pseudoFourierStencil_partnerRawMode_one,
        bfdSigma1, bfdSigma2, Int.cast_zero, Complex.ofReal_zero, mul_zero, zero_div,
        Real.cos_zero, Complex.ofReal_one, Complex.exp_zero] <;> push_cast <;> ring
  exact ⟨h1, by rw [h1, (bfdSymbol_zero_freq (bfdStep N) hc).2]⟩

/-! ### 4. Von Neumann Stability & Global $2N$-Dimensional Eigenbasis Completeness -/
/-- Ordering $\hat{Q}_2(h, c, \omega) \le \hat{Q}_1(h, c, \omega)$ for all $h, c, \omega$. -/
theorem bfdSymbol2_le_bfdSymbol1 (h c ω : ℝ) : bfdSymbol2 h c ω ≤ bfdSymbol1 h c ω := by
  rw [bfdSymbol1_def, bfdSymbol2_def]
  nlinarith [Real.sqrt_nonneg (bfdOmega h c ω ^ 2 + 4 * c ^ 2 * sin (h * ω / 2) ^ 6),
    show 0 ≤ 2 / (3 * h ^ 2) by positivity, bfdDelta_def h c ω]
/-- Von Neumann stability for $\hat{Q}_1$: for $h > 0$ and $|c| \le 1$, $\hat{Q}_1 \le 0$. -/
theorem bfdSymbol1_nonpos {h c : ℝ} (hh : 0 < h) (hc : |c| ≤ 1) (ω : ℝ) :
    bfdSymbol1 h c ω ≤ 0 := by
  obtain ⟨hc_lo, hc_hi⟩ := abs_le.mp hc; rw [bfdSymbol1_def]; set s := sin (h * ω / 2) ^ 2
  have hs0 : 0 ≤ s := sq_nonneg _; have hs1 : s ≤ 1 := Real.sin_sq_le_one _
  have hcos_sq : cos (h * ω / 2) ^ 2 = 1 - s := Real.cos_sq' _
  have hcos_hw : cos (h * ω) = 1 - 2 * s := by
    rw [show h * ω = 2 * (h * ω / 2) by ring, Real.cos_two_mul, hcos_sq]; ring
  set R := (15 + cos (h * ω)) - (5 + 3 * cos (h * ω)) * c
  have hR_eq : R = (16 - 8 * c) * (1 - s) + (14 - 2 * c) * s := by simp only [R, hcos_hw]; ring
  have hΔ_sq : bfdOmega h c ω ^ 2 + 4 * c ^ 2 * sin (h * ω / 2) ^ 6 ≤ R ^ 2 := by
    have hid : R ^ 2 - (bfdOmega h c ω ^ 2 + 4 * c ^ 2 * sin (h * ω / 2) ^ 6) =
        4 * s * ((48 - 24 * c) * (1 - s) + (49 - 14 * c) * s) := by
      rw [bfdOmega_def, mul_pow, neg_sq, hcos_sq,
        show sin (h * ω / 2) ^ 6 = s ^ 3 by dsimp [s]; ring, hR_eq, hcos_hw]; ring
    nlinarith [show 0 ≤ (48 - 24 * c) * (1 - s) + (49 - 14 * c) * s by nlinarith]
  have hΔ_le : bfdDelta h c ω ≤ R := by
    rw [bfdDelta_def, ← Real.sqrt_sq (by nlinarith : 0 ≤ R)]; exact Real.sqrt_le_sqrt hΔ_sq
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by dsimp only [R] at hΔ_le; linarith)
/-- Von Neumann stability for $\hat{Q}_2$: for $h > 0$ and $|c| \le 1$, $\hat{Q}_2 \le 0$. -/
theorem bfdSymbol2_nonpos {h c : ℝ} (hh : 0 < h) (hc : |c| ≤ 1) (ω : ℝ) :
    bfdSymbol2 h c ω ≤ 0 := (bfdSymbol2_le_bfdSymbol1 h c ω).trans (bfdSymbol1_nonpos hh hc ω)
private def modeFreq (N : ℕ) (i : Fin (2 * N)) : ℤ :=
  if i.val % 2 = 0 then (i.val / 2 : ℕ) else bfdPartnerFreq N (i.val / 2 : ℕ)
private lemma li_modeFreq {N : ℕ} [NeZero N] :
    LinearIndependent ℂ (fun i : Fin (2 * N) ↦ pseudoFourierMode N (modeFreq N i)) := by
  have hNpos : 0 < N := NeZero.pos N; have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi : (pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'; set f := modeFreq N
  let node : Fin (2 * N) → ℂ := fun i ↦ exp (I * (f i : ℂ) * pi / (N : ℂ))
  let phase : Fin (2 * N) → ℂ := fun i ↦
    exp (I * (f i : ℂ) * pi / (2 * (N : ℂ))) / (sqrt (2 * pi) : ℂ)
  let pt : Fin (2 * N) → ZMod N × Fin 2 := fun m ↦
    ((m.val / 2 : ℕ), ⟨m.val % 2, Nat.mod_lt _ (by positivity)⟩)
  have hpt_coord (m : Fin (2 * N)) :
      pseudoFourierNodeCoord N (pt m) = (2 * (m.val : ℝ) + 1) * (pi / (2 * (N : ℝ))) := by
    have hdiv : 2 * ((m.val / 2 : ℕ) : ℝ) + ((m.val % 2 : ℕ) : ℝ) = (m.val : ℝ) := by
      exact_mod_cast Nat.div_add_mod m.val 2
    rw [pseudoFourierNodeCoord_apply, bfdBlockNode_formula,
      ZMod.val_natCast_of_lt (by omega : m.val / 2 < N), bfdStep_def]
    dsimp only [pt]; rw [← hdiv]; ring
  have hpt_val (i m : Fin (2 * N)) :
      pseudoFourierMode N (f i) (pt m) = phase i * Matrix.vandermonde node i m := by
    rw [Matrix.vandermonde_apply, pseudoFourierMode_apply, pseudoFourierRawMode_apply, hpt_coord m,
      show I * (f i : ℂ) * (((2 * (m.val : ℝ) + 1) * (pi / (2 * (N : ℝ))) : ℝ) : ℂ) =
        I * (f i : ℂ) * pi / (2 * (N : ℂ)) + (m.val : ℂ) * (I * (f i : ℂ) * pi / (N : ℂ)) by
        push_cast; ring, Complex.exp_add, Complex.exp_nat_mul]; dsimp only [phase, node]; ring
  have hbnd (i : Fin (2 * N)) : -(N : ℤ) < f i ∧ f i ≤ N := by
    dsimp only [f, modeFreq]; split_ifs with h0
    · exact ⟨by omega, by omega⟩
    · by_cases hm : i.val / 2 = 0 <;> [simp [hm]; rw [bfdPartnerFreq_of_pos N (by omega)]] <;> omega
  have hnode_inj : Function.Injective node := fun i₁ i₂ hEq ↦ by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hEq
    have hfeq : f i₁ = f i₂ + n * (2 * (N : ℤ)) := Int.cast_inj.mp
      (mul_right_cancel₀ (div_ne_zero (mul_ne_zero Complex.I_ne_zero hpi) hNc) (by
        push_cast; field_simp [hNc] at hn ⊢; linear_combination hn))
    have hn0 : n = 0 := by
      rcases lt_trichotomy n 0 with _ | rfl | _ <;> [exfalso; rfl; exfalso] <;>
        nlinarith [hbnd i₁, hbnd i₂]
    rw [hn0, zero_mul, add_zero] at hfeq
    dsimp only [f, modeFreq, bfdPartnerFreq] at hfeq; split_ifs at hfeq <;> exact Fin.ext (by omega)
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hvm : (fun i ↦ g i * phase i) ᵥ* Matrix.vandermonde node = 0 := by
    ext m; have hm := congrFun hg (pt m)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hpt_val] at hm
    simpa [vecMul, dotProduct, mul_assoc] using hm
  have hgp := congrFun
    (Matrix.eq_zero_of_vecMul_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hnode_inj) hvm)
  exact fun i ↦ (mul_eq_zero.mp (hgp i)).resolve_right (div_ne_zero (Complex.exp_ne_zero _)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'))
/-- Linear independence and 2D span completeness of $(\psi_1(\omega), \psi_2(\omega))$ on
$\mathrm{span}\{E_\omega, E_{\nu(\omega)}\}$ for $0 < \omega < N$ and $c \ne 0$. -/
theorem linearIndependent_pseudoFourierEigenvec {N : ℕ} [NeZero N] {ω : ℤ}
    (hω0 : 0 < ω) (hωN : ω < N) {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℂ ![pseudoFourierEigenvec1 N c ω, pseudoFourierEigenvec2 N c ω] ∧
      Submodule.span ℂ {pseudoFourierEigenvec1 N c ω, pseudoFourierEigenvec2 N c ω} =
        Submodule.span ℂ {pseudoFourierMode N ω, pseudoFourierMode N (bfdPartnerFreq N ω)} := by
  let h := bfdStep N; let e₁ := pseudoFourierMode N ω
  let e₂ := pseudoFourierMode N (bfdPartnerFreq N ω)
  let α₁ := pseudoFourierAlpha1 h c ω; let β₁ := pseudoFourierBeta1 h c ω
  let α₂ := pseudoFourierAlpha2 h c ω; let β₂ := pseudoFourierBeta2 h c ω
  let v₁ := pseudoFourierEigenvec1 N c ω; let v₂ := pseudoFourierEigenvec2 N c ω
  obtain ⟨hr2_ne, hr_diff⟩ := bfdRatio2_ne_zero_and_bfdRatio1_ne_bfdRatio2 hω0 hωN hc
  obtain ⟨hα1, hα2⟩ := alpha12_ne_zero h c ω (hr2 := hr2_ne)
  have hβ1 := beta_of_ratio_div hα1 (pseudoFourierAlpha1_beta1_norm_and_ratio h c ω).2
  have hβ2 := beta_of_ratio_div hα2 (pseudoFourierAlpha2_beta2_norm_and_ratio hr2_ne).2
  have hdet : α₁ * β₂ - α₂ * β₁ ≠ 0 := by
    dsimp only [α₁, β₁, α₂, β₂]; rw [hβ1, hβ2, show pseudoFourierAlpha1 h c ω *
        (-I * bfdRatio2 h c ω * pseudoFourierAlpha2 h c ω) -
        pseudoFourierAlpha2 h c ω * (-I * bfdRatio1 h c ω * pseudoFourierAlpha1 h c ω) =
        I * pseudoFourierAlpha1 h c ω * pseudoFourierAlpha2 h c ω *
          (bfdRatio1 h c ω - bfdRatio2 h c ω) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hα1) hα2)
      (sub_ne_zero.mpr hr_diff)
  have hpair : LinearIndependent ℂ ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]; intro g hg; have hNpos : 0 < N := NeZero.pos N
    have hnz (b : Fin 2) : e₁ (0, b) ≠ 0 := div_ne_zero (Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    have hp0 := congrFun hg (0, 0); have hp1 := congrFun hg (0, 1)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, e₁, e₂, pseudoFourierMode_apply,
      pseudoFourierRawMode_apply, pseudoFourierNodeCoord_apply] at hp0 hp1
    rw [exp_bfdPartnerFreq_leftNode_of_pos hNpos hω0, mul_div_assoc] at hp0
    rw [exp_bfdPartnerFreq_rightNode_of_pos hNpos hω0, mul_div_assoc] at hp1
    have h0 := (mul_eq_zero.mp (show (g 0 - I * g 1) * e₁ (0, 0) = 0 by
      simp only [e₁, pseudoFourierMode_apply, pseudoFourierRawMode_apply,
        pseudoFourierNodeCoord_apply]; linear_combination hp0)).resolve_right (hnz 0)
    have h1 := (mul_eq_zero.mp (show (g 0 + I * g 1) * e₁ (0, 1) = 0 by
      simp only [e₁, pseudoFourierMode_apply, pseudoFourierRawMode_apply,
        pseudoFourierNodeCoord_apply]; linear_combination hp1)).resolve_right (hnz 1)
    exact Fin.forall_fin_two.mpr ⟨by linear_combination (h0 + h1) / 2,
      by linear_combination (I * (h0 - h1) + 2 * g 1 * Complex.I_sq) / 2⟩
  have hmem {a b : ZMod N × Fin 2 → ℂ} (c₁ c₂ : ℂ) :
      c₁ • a + c₂ • b ∈ Submodule.span ℂ {a, b} :=
    add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have he₁ : e₁ = (β₂ / (α₁ * β₂ - α₂ * β₁)) • v₁ + (-β₁ / (α₁ * β₂ - α₂ * β₁)) • v₂ := by
    ext p; dsimp only [v₁, v₂, pseudoFourierEigenvec1_def, pseudoFourierEigenvec2_def]
    change e₁ p = (β₂ / (α₁ * β₂ - α₂ * β₁)) * (α₁ * e₁ p + β₁ * e₂ p) +
      (-β₁ / (α₁ * β₂ - α₂ * β₁)) * (α₂ * e₁ p + β₂ * e₂ p)
    rw [show (β₂ / (α₁ * β₂ - α₂ * β₁)) * (α₁ * e₁ p + β₁ * e₂ p) +
        (-β₁ / (α₁ * β₂ - α₂ * β₁)) * (α₂ * e₁ p + β₂ * e₂ p) =
        ((α₁ * β₂ - α₂ * β₁) * e₁ p) / (α₁ * β₂ - α₂ * β₁) by ring,
      mul_div_cancel_left₀ _ hdet]
  have he₂ : e₂ = (-α₂ / (α₁ * β₂ - α₂ * β₁)) • v₁ + (α₁ / (α₁ * β₂ - α₂ * β₁)) • v₂ := by
    ext p; dsimp only [v₁, v₂, pseudoFourierEigenvec1_def, pseudoFourierEigenvec2_def]
    change e₂ p = (-α₂ / (α₁ * β₂ - α₂ * β₁)) * (α₁ * e₁ p + β₁ * e₂ p) +
      (α₁ / (α₁ * β₂ - α₂ * β₁)) * (α₂ * e₁ p + β₂ * e₂ p)
    rw [show (-α₂ / (α₁ * β₂ - α₂ * β₁)) * (α₁ * e₁ p + β₁ * e₂ p) +
        (α₁ / (α₁ * β₂ - α₂ * β₁)) * (α₂ * e₁ p + β₂ * e₂ p) =
        ((α₁ * β₂ - α₂ * β₁) * e₂ p) / (α₁ * β₂ - α₂ * β₁) by ring,
      mul_div_cancel_left₀ _ hdet]
  refine ⟨Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_, le_antisymm
    (Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨hmem α₁ β₁, hmem α₂ β₂⟩))
    (Submodule.span_le.mpr (Set.pair_subset_iff.mpr ⟨by
      change e₁ ∈ _; rw [he₁]; exact hmem _ _, by
      change e₂ ∈ _; rw [he₂]; exact hmem _ _⟩))⟩
  have hm := Fintype.linearIndependent_iff.mp hpair ![g 0 * α₁ + g 1 * α₂, g 0 * β₁ + g 1 * β₂]
    (by simpa [Fin.sum_univ_two, v₁, v₂, pseudoFourierEigenvec1_def, pseudoFourierEigenvec2_def,
      h, e₁, e₂, α₁, β₁, α₂, β₂, smul_add, mul_smul, add_smul, add_assoc, add_left_comm, add_comm]
      using hg)
  have hm0 : g 0 * α₁ + g 1 * α₂ = 0 := hm 0; have hm1 : g 0 * β₁ + g 1 * β₂ = 0 := hm 1
  exact Fin.forall_fin_two.mpr
    ⟨mul_right_cancel₀ hdet (by linear_combination (β₂ * hm0 - α₂ * hm1)),
      mul_right_cancel₀ hdet (by linear_combination (-β₁ * hm0 + α₁ * hm1))⟩
/-- Negative-frequency eigenpair theorem on $-N < \omega < 0$ ($c \ne 0$). -/
theorem pseudoFourierStencil_eigenvec_of_neg {N : ℕ} [NeZero N] {ω : ℤ}
    (hωN : -(N : ℤ) < ω) (hω0 : ω < 0) {c : ℝ} (hc : c ≠ 0) :
    let ω' := bfdPartnerFreq N ω
    LinearIndependent ℂ ![pseudoFourierEigenvec1 N c ω', pseudoFourierEigenvec2 N c ω'] ∧
      Submodule.span ℂ {pseudoFourierEigenvec1 N c ω', pseudoFourierEigenvec2 N c ω'} =
        Submodule.span ℂ {pseudoFourierMode N ω, pseudoFourierMode N ω'} ∧
      pseudoFourierStencil N c (pseudoFourierEigenvec1 N c ω') =
        (bfdSymbol1 (bfdStep N) c ω' : ℂ) • pseudoFourierEigenvec1 N c ω' ∧
      pseudoFourierStencil N c (pseudoFourierEigenvec2 N c ω') =
        (bfdSymbol2 (bfdStep N) c ω' : ℂ) • pseudoFourierEigenvec2 N c ω' := by
  obtain ⟨hω'0, hω'N, hinv⟩ := bfdPartnerFreq_involutive_of_neg hωN hω0
  obtain ⟨hli, hspan⟩ := linearIndependent_pseudoFourierEigenvec hω'0 hω'N hc
  rw [hinv, Set.pair_comm (pseudoFourierMode N (bfdPartnerFreq N ω))] at hspan
  exact ⟨hli, hspan, pseudoFourierStencil_eigenvec1 hω'0 hω'N hc,
    pseudoFourierStencil_eigenvec2 hω'0 hω'N hc⟩
/-- Explicit $2N$-element periodic BFD eigenbasis on `ZMod N × Fin 2 → ℂ`. -/
def pseudoFourierBasisVec (N : ℕ) (c : ℝ) (i : Fin (2 * N)) : ZMod N × Fin 2 → ℂ :=
  if i.val / 2 = 0 then if i.val % 2 = 0 then pseudoFourierMode N 0 else pseudoFourierMode N N
  else if i.val % 2 = 0 then pseudoFourierEigenvec1 N c (i.val / 2 : ℕ)
    else pseudoFourierEigenvec2 N c (i.val / 2 : ℕ)
/-- Real eigenvalue $\hat{Q}_1$ or $\hat{Q}_2$ for `pseudoFourierBasisVec N c i`. -/
def pseudoFourierBasisEigenval (N : ℕ) (c : ℝ) (i : Fin (2 * N)) : ℝ :=
  if i.val % 2 = 0 then bfdSymbol1 (bfdStep N) c (i.val / 2 : ℕ)
  else bfdSymbol2 (bfdStep N) c (i.val / 2 : ℕ)
/-- Global $2N$-dimensional periodic BFD eigenbasis completeness and dissipativity: for `[NeZero N]`
and $c \in [-1, 1]$ with $c \ne 0$, `pseudoFourierBasisVec N c` forms a complete linearly
independent eigenbasis of `ZMod N × Fin 2 → ℂ` for `pseudoFourierStencil N c` with real
non-positive eigenvalues. -/
theorem pseudoFourier_complete_eigenbasis {N : ℕ} [NeZero N] {c : ℝ} (hc_abs : |c| ≤ 1)
    (hc : c ≠ 0) :
    (∀ i : Fin (2 * N), pseudoFourierStencil N c (pseudoFourierBasisVec N c i) =
        (pseudoFourierBasisEigenval N c i : ℂ) • pseudoFourierBasisVec N c i) ∧
      (∀ i : Fin (2 * N), pseudoFourierBasisEigenval N c i ≤ 0) ∧
      LinearIndependent ℂ (pseudoFourierBasisVec N c) ∧
      Submodule.span ℂ (Set.range (pseudoFourierBasisVec N c)) = ⊤ := by
  have hNpos : 0 < N := NeZero.pos N; have hh_pos : 0 < bfdStep N := bfdStep_pos hNpos
  have hc2 : c ≤ 2 := by linarith [(abs_le.mp hc_abs).2]
  have hcard : Fintype.card (Fin (2 * N)) = Module.finrank ℂ (ZMod N × Fin 2 → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_prod, ZMod.card,
      Fintype.card_fin, mul_comm]
  have heig (i : Fin (2 * N)) : pseudoFourierStencil N c (pseudoFourierBasisVec N c i) =
      (pseudoFourierBasisEigenval N c i : ℂ) • pseudoFourierBasisVec N c i := by
    dsimp only [pseudoFourierBasisVec, pseudoFourierBasisEigenval]
    by_cases hm0 : i.val / 2 = 0 <;> simp only [hm0, ↓reduceIte, Nat.cast_zero] <;> split_ifs
    · exact (pseudoFourierStencil_mode_zero hc2).2
    · rw [← show bfdPartnerFreq N 0 = (N : ℤ) by simp]
      exact (pseudoFourierStencil_partnerMode_zero hc2).2
    · exact pseudoFourierStencil_eigenvec1 (by omega) (by omega) hc
    · exact pseudoFourierStencil_eigenvec2 (by omega) (by omega) hc
  have hnonpos (i : Fin (2 * N)) : pseudoFourierBasisEigenval N c i ≤ 0 := by
    dsimp only [pseudoFourierBasisEigenval]; split_ifs
    exacts [bfdSymbol1_nonpos hh_pos hc_abs _, bfdSymbol2_nonpos hh_pos hc_abs _]
  have hwin : Submodule.span ℂ (Set.range fun i : Fin (2 * N) ↦
      pseudoFourierMode N (modeFreq N i)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card li_modeFreq).trans hcard)
  set S := Submodule.span ℂ (Set.range (pseudoFourierBasisVec N c))
  have hspan : S = ⊤ := by
    refine le_antisymm le_top ?_; rw [← hwin, Submodule.span_le, Set.range_subset_iff]; intro i
    by_cases hm0 : i.val / 2 = 0
    · refine Submodule.subset_span ⟨i, ?_⟩
      dsimp only [pseudoFourierBasisVec, modeFreq]; simp [hm0]; split_ifs <;> simp
    · have hblk : Submodule.span ℂ {pseudoFourierMode N (i.val / 2 : ℕ),
          pseudoFourierMode N (bfdPartnerFreq N (i.val / 2 : ℕ))} ≤ S := by
        rw [← (linearIndependent_pseudoFourierEigenvec (by omega : 0 < ((i.val / 2 : ℕ) : ℤ))
            (by omega : ((i.val / 2 : ℕ) : ℤ) < N) hc).2, Submodule.span_le, Set.pair_subset_iff]
        exact ⟨Submodule.subset_span ⟨⟨2 * (i.val / 2), by omega⟩, by
            simp [pseudoFourierBasisVec, show 2 * (i.val / 2) / 2 = i.val / 2 by omega, hm0]⟩,
          Submodule.subset_span ⟨⟨2 * (i.val / 2) + 1, by omega⟩, by simp [
            pseudoFourierBasisVec, show (2 * (i.val / 2) + 1) / 2 = i.val / 2 by omega,
            show (2 * (i.val / 2) + 1) % 2 = 1 by omega, hm0]⟩⟩
      dsimp only [modeFreq]; split_ifs <;> exact hblk (Submodule.subset_span (by simp))
  exact ⟨heig, hnonpos, linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge hcard, hspan⟩

end Papers.arxiv_2407_03338
