module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Alternative Method for
   Estimating Betti Numbers", arXiv:2403.04686, https://arxiv.org/abs/2403.04686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Fourier
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2403_04686.BlockEncoding
public import Papers.arxiv_2403_04686.HadamardTest

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Brassard–Høyer–Mosca–Tapp Quantum Amplitude Estimation and Trace Estimation (Lemma 2)

This module proves **Lemma 2** (`\label{lemma: rall}`, `main.tex:130–137`, citing Rall 2020)
unconditionally under standard Lean axioms using the Hadamard test and Dirichlet-kernel bounds
from `HadamardTest.lean`:

* The BHMT Quantum Amplitude Estimation unitary `qaeUnitary W i₀ good M` built on
  `Cslib.Quantum.qft M` and the Grover amplitude-amplification operator `groverOp W i₀ good`,
  proving `qae_success_prob_ge` (`≥ 8 / π²` accuracy `π / M`).
* **Lemma 2** (`lemma_rall`, `lemma_rall_hermitian`): estimating `Tr(A ρ)` to additive error
  `ε > 0` with probability `≥ 8 / π²` and circuit cost `O((T_U + T_ρ) / ε)`.
-/

public section

namespace Papers.arxiv_2403_04686

open Matrix Finset
open scoped Kronecker ComplexOrder

private theorem toEuclideanLin_mul_apply {l m p : Type*}
    [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (A : Matrix l m ℂ) (B : Matrix m p ℂ) (v : EuclideanSpace ℂ p) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  change ((A * B) *ᵥ v.ofLp) i = (A *ᵥ (B *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-! ### Brassard–Høyer–Mosca–Tapp (BHMT) Quantum Amplitude Estimation -/

/-- Phase reflection `S_good` negating basis states satisfying `good i = true`. -/
def reflectGood {ι : Type*} [DecidableEq ι] (good : ι → Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i ↦ if good i then (-1 : ℂ) else 1

/-- Reflection `2 |Ψ⟩⟨Ψ| - I` about `|Ψ⟩ = W |i₀⟩`. -/
noncomputable def reflectInit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (i₀ : ι) : Matrix ι ι ℂ :=
  (2 : ℂ) • Cslib.Quantum.pureState (W.toEuclideanLin (Cslib.Quantum.ket i₀)) - 1

/-- The Grover / BHMT amplitude-amplification operator `Q = (2 |Ψ⟩⟨Ψ| - I) · S_good`. -/
noncomputable def groverOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (i₀ : ι) (good : ι → Bool) : Matrix ι ι ℂ :=
  reflectInit W i₀ * reflectGood good

/-- `reflectGood good` is unitary. -/
theorem reflectGood_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] (good : ι → Bool) :
    reflectGood good ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [reflectGood, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; cases hg : good i <;> simp [hg]
  · simp [hij]

/-- `reflectInit W i₀` is unitary whenever `W` is unitary. -/
theorem reflectInit_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι) :
    reflectInit W i₀ ∈ Matrix.unitaryGroup ι ℂ := by
  let Ψ : EuclideanSpace ℂ ι := W.toEuclideanLin (Cslib.Quantum.ket i₀)
  let Wu : Matrix.unitaryGroup ι ℂ := ⟨W, hW⟩
  have hΨ_norm : ‖Ψ‖ = 1 := by
    have : Ψ = Cslib.Quantum.unitaryEquiv Wu (Cslib.Quantum.ket i₀) := by
      ext p; rw [Cslib.Quantum.unitaryEquiv_apply]; rfl
    rw [this, (Cslib.Quantum.unitaryEquiv Wu).norm_map, Cslib.Quantum.norm_ket]
  have hP_herm : (Cslib.Quantum.pureState Ψ).IsHermitian :=
    (Cslib.Quantum.posSemidef_pureState Ψ).isHermitian
  have hP_idem : Cslib.Quantum.pureState Ψ * Cslib.Quantum.pureState Ψ =
      Cslib.Quantum.pureState Ψ := by
    ext i j
    simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply]
    have hnorm_sum : ∑ k : ι, star (Ψ.ofLp k) * Ψ.ofLp k = 1 := by
      have htr := Cslib.Quantum.trace_pureState Ψ
      rw [hΨ_norm] at htr
      simp only [one_pow, Complex.ofReal_one, Matrix.trace, Matrix.diag_apply,
        Cslib.Quantum.pureState_apply] at htr
      simpa only [mul_comm] using htr
    calc ∑ k : ι, Ψ.ofLp i * star (Ψ.ofLp k) * (Ψ.ofLp k * star (Ψ.ofLp j))
        = (Ψ.ofLp i * star (Ψ.ofLp j)) * ∑ k : ι, star (Ψ.ofLp k) * Ψ.ofLp k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = Ψ.ofLp i * star (Ψ.ofLp j) := by rw [hnorm_sum, mul_one]
  rw [Matrix.mem_unitaryGroup_iff]
  unfold reflectInit
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, star_ofNat, hP_herm.eq]
  change ((2 : ℂ) • Cslib.Quantum.pureState Ψ - 1) * ((2 : ℂ) • Cslib.Quantum.pureState Ψ - 1) = 1
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one, smul_mul_smul_comm, hP_idem]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `groverOp W i₀ good` is unitary whenever `W` is unitary. -/
theorem groverOp_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι) (good : ι → Bool) :
    groverOp W i₀ good ∈ Matrix.unitaryGroup ι ℂ :=
  Submonoid.mul_mem _ (reflectInit_mem_unitaryGroup hW i₀) (reflectGood_mem_unitaryGroup good)

/-- Controlled-powers operator `∑_{k ∈ ZMod M} |k⟩⟨k| ⊗ Q^{k.val}` on `ZMod M × ι`. -/
def ctrlPow {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℂ) (M : ℕ) :
    Matrix (ZMod M × ι) (ZMod M × ι) ℂ :=
  Matrix.of fun (k', x) (k, y) ↦ if k' = k then (Q ^ k.val) x y else 0

/-- `ctrlPow Q M` is unitary whenever `Q` is unitary. -/
theorem ctrlPow_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (hQ : Q ∈ Matrix.unitaryGroup ι ℂ) (M : ℕ) [NeZero M] :
    ctrlPow Q M ∈ Matrix.unitaryGroup (ZMod M × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨k₁, x₁⟩ ⟨k₂, x₂⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    ctrlPow, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  by_cases hk : k₁ = k₂
  · subst hk
    simp only [Prod.mk.injEq, true_and]
    have hinner : ∀ k : ZMod M,
        (∑ y : ι, (if k₁ = k then (Q ^ k.val) x₁ y else 0) *
          star (if k₁ = k then (Q ^ k.val) x₂ y else 0)) =
        if k = k₁ then ((Q ^ k₁.val) * (Q ^ k₁.val)ᴴ) x₁ x₂ else 0 := by
      intro k
      by_cases h : k = k₁
      · subst h
        simp only [↓reduceIte, Matrix.mul_apply, Matrix.conjTranspose_apply]
      · have h' : k₁ ≠ k := Ne.symm h
        simp [h, h']
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpow : Q ^ k₁.val ∈ Matrix.unitaryGroup ι ℂ := Submonoid.pow_mem _ hQ k₁.val
    have hu := Matrix.mem_unitaryGroup_iff.mp hpow
    rw [Matrix.star_eq_conjTranspose] at hu
    rw [hu, Matrix.one_apply]
  · have hne : (k₁, x₁) ≠ (k₂, x₂) := fun h ↦ hk (congrArg Prod.fst h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases h1 : k₁ = k
    · subst h1; simp [Ne.symm hk]
    · simp [h1]

/-- The **BHMT Quantum Amplitude Estimation unitary** on `ZMod M × ι`, using `Cslib.Quantum.qft M`
and controlled powers of `groverOp W i₀ good`. -/
noncomputable def qaeUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (i₀ : ι) (good : ι → Bool) (M : ℕ) [NeZero M] :
    Matrix (ZMod M × ι) (ZMod M × ι) ℂ :=
  ((Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ)ᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) *
    ctrlPow (groverOp W i₀ good) M *
    ((Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) ⊗ₖ W)

/-- `qaeUnitary W i₀ good M` is unitary whenever `W` is unitary. -/
theorem qaeUnitary_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι) (good : ι → Bool)
    (M : ℕ) [NeZero M] :
    qaeUnitary W i₀ good M ∈ Matrix.unitaryGroup (ZMod M × ι) ℂ := by
  unfold qaeUnitary
  have hqft_dag : (Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ)ᴴ ∈
      Matrix.unitaryGroup (ZMod M) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (Cslib.Quantum.qft M).2
  refine Submonoid.mul_mem _ (Submonoid.mul_mem _ ?_ ?_) ?_
  · exact kronecker_mem_unitaryGroup hqft_dag (Submonoid.one_mem _)
  · exact ctrlPow_mem_unitaryGroup (groverOp_mem_unitaryGroup hW i₀ good) M
  · exact kronecker_mem_unitaryGroup (Cslib.Quantum.qft M).2 hW

/-- The output quantum state of BHMT QAE starting from `|0⟩ ⊗ |i₀⟩`. -/
noncomputable def qaeState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (i₀ : ι) (good : ι → Bool) (M : ℕ) [NeZero M] :
    EuclideanSpace ℂ (ZMod M × ι) :=
  (qaeUnitary W i₀ good M).toEuclideanLin (Cslib.Quantum.ket (0, i₀))

/-- The BHMT QAE output state has unit norm whenever `W` is unitary. -/
theorem norm_qaeState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι) (good : ι → Bool)
    (M : ℕ) [NeZero M] :
    ‖qaeState W i₀ good M‖ = 1 := by
  let Qu : Matrix.unitaryGroup (ZMod M × ι) ℂ :=
    ⟨qaeUnitary W i₀ good M, qaeUnitary_mem_unitaryGroup hW i₀ good M⟩
  have h : qaeState W i₀ good M = Cslib.Quantum.unitaryEquiv Qu (Cslib.Quantum.ket (0, i₀)) := by
    ext p; rw [Cslib.Quantum.unitaryEquiv_apply]; rfl
  rw [h, (Cslib.Quantum.unitaryEquiv Qu).norm_map, Cslib.Quantum.norm_ket]

/-- The BHMT classical post-processing estimate `sin²(π y / M)` from phase outcome `y : ZMod M`. -/
noncomputable def qaeEstimate (M : ℕ) (y : ZMod M) : ℝ :=
  Real.sin (Real.pi * (y.val : ℝ) / (M : ℝ)) ^ 2

private theorem zmod_val_neg_eq {M : ℕ} [NeZero M] {y : ZMod M} (hy : y ≠ 0) :
    (-y).val = M - y.val := by
  have hpos : 0 < y.val := Nat.pos_of_ne_zero (fun h ↦ hy ((ZMod.val_eq_zero y).mp h))
  have hlt : y.val < M := y.val_lt
  have hcast : ((M - y.val : ℕ) : ZMod M) = -y := by
    rw [Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

/-- Negating the outcome in `ZMod M` yields the same BHMT estimate `sin²(π y / M)`. -/
theorem qaeEstimate_neg (M : ℕ) [NeZero M] (y : ZMod M) :
    qaeEstimate M (-y) = qaeEstimate M y := by
  unfold qaeEstimate
  by_cases hy : y = 0
  · subst hy; simp
  · have hlt : y.val < M := y.val_lt
    have hneg_val : (-y).val = M - y.val := zmod_val_neg_eq hy
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    rw [hneg_val, Nat.cast_sub (le_of_lt hlt)]
    have harg : Real.pi * ((M : ℝ) - (y.val : ℝ)) / (M : ℝ) =
        Real.pi - Real.pi * (y.val : ℝ) / (M : ℝ) := by field_simp [hM_ne]
    rw [harg, Real.sin_pi_sub]

/-- Explicit amplitude formula for `qaeState W i₀ good M` at `(y, x)`:
`M⁻¹ ∑_{k : ZMod M} exp(-2π i y k / M) · ((Q^k) Ψ)_x`. -/
private theorem qaeState_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (i₀ : ι) (good : ι → Bool) (M : ℕ) [NeZero M]
    (y : ZMod M) (x : ι) :
    (qaeState W i₀ good M).ofLp (y, x) =
      ((M : ℂ)⁻¹) * ∑ k : ZMod M,
        Complex.exp (-(2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ))) *
          ((groverOp W i₀ good ^ k.val).toEuclideanLin
            (W.toEuclideanLin (Cslib.Quantum.ket i₀))).ofLp x := by
  change (qaeUnitary W i₀ good M *ᵥ (Cslib.Quantum.ket (0, i₀)).ofLp) (y, x) = _
  unfold qaeUnitary
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  let Ψ : EuclideanSpace ℂ ι := W.toEuclideanLin (Cslib.Quantum.ket i₀)
  have h1 : ∀ p : ZMod M × ι,
      (((Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) ⊗ₖ W) *ᵥ
        (Cslib.Quantum.ket (0, i₀)).ofLp) p =
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * Ψ.ofLp p.2 := by
    intro ⟨k, z⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Cslib.Quantum.ket_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Cslib.Quantum.qft_apply_eq_exp k 0]
    have h0 : (0 : ZMod M).val = 0 := ZMod.val_zero
    rw [h0, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_div, ← Complex.ofReal_inv]
    congr 1
    change W z i₀ = (W *ᵥ (Cslib.Quantum.ket i₀).ofLp) z
    simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h1_fun := funext h1
  have h2 : ∀ p : ZMod M × ι,
      (ctrlPow (groverOp W i₀ good) M *ᵥ
        (((Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) ⊗ₖ W) *ᵥ
          (Cslib.Quantum.ket (0, i₀)).ofLp)) p =
      (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ((groverOp W i₀ good ^ p.1.val).toEuclideanLin Ψ).ofLp p.2 := by
    intro ⟨k, z⟩
    rw [h1_fun]
    simp only [Matrix.mulVec, dotProduct, ctrlPow, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ k' : ZMod M,
        (∑ z' : ι, (if k = k' then (groverOp W i₀ good ^ k'.val) z z' else 0) *
          ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * Ψ.ofLp z')) =
        if k' = k then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
          ((groverOp W i₀ good ^ k.val).toEuclideanLin Ψ).ofLp z else 0 := by
      intro k'
      by_cases h : k' = k
      · subst h
        simp only [↓reduceIte]
        change ∑ z' : ι, (groverOp W i₀ good ^ k'.val) z z' *
            ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * Ψ.ofLp z') =
          (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * ∑ z' : ι, (groverOp W i₀ good ^ k'.val) z z' * Ψ.ofLp z'
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z' _ ↦ by ring
      · have h' : k ≠ k' := Ne.symm h
        simp [h, h']
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2_fun := funext h2
  rw [h2_fun]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : (∑ z : ι,
      (star ((Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) k y) *
        (if x = z then (1 : ℂ) else 0)) *
      ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
        ((groverOp W i₀ good ^ k.val).toEuclideanLin Ψ).ofLp z)) =
      star ((Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) k y) *
        (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
        ((groverOp W i₀ good ^ k.val).toEuclideanLin Ψ).ofLp x := by
    have hterm : ∀ z : ι,
        (star ((Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) k y) *
          (if x = z then (1 : ℂ) else 0)) *
        ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
          ((groverOp W i₀ good ^ k.val).toEuclideanLin Ψ).ofLp z) =
        if z = x then
          star ((Cslib.Quantum.qft M : Matrix (ZMod M) (ZMod M) ℂ) k y) *
            (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
            ((groverOp W i₀ good ^ k.val).toEuclideanLin Ψ).ofLp x
        else 0 := by
      intro z
      by_cases hzx : z = x
      · subst hzx; simp [mul_assoc]
      · have hxz : x ≠ z := Ne.symm hzx
        simp [hzx, hxz]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hinner, Cslib.Quantum.qft_apply_eq_exp k y]
  rw [Complex.star_def, map_div₀, ← Complex.exp_conj, Complex.conj_ofReal]
  have hconj_arg :
      (starRingEnd ℂ) (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (y.val : ℂ) / (M : ℂ)) =
      -(2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ)) := by
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
    ring
  rw [hconj_arg]
  have hsq := Cslib.Quantum.sqrt_inv_mul_sqrt_inv M
  rw [div_eq_mul_inv, ← Complex.ofReal_inv]
  calc Complex.exp (-(2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ))) *
        (((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (((Real.sqrt M)⁻¹ : ℝ) : ℂ) *
        ((groverOp W i₀ good ^ k.val).toEuclideanLin Ψ).ofLp x
      = ((((Real.sqrt M)⁻¹ : ℝ) : ℂ) * (((Real.sqrt M)⁻¹ : ℝ) : ℂ)) *
        (Complex.exp (-(2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ))) *
          ((groverOp W i₀ good ^ k.val).toEuclideanLin Ψ).ofLp x) := by ring
    _ = ((M : ℂ)⁻¹) *
        (Complex.exp (-(2 * Real.pi * Complex.I * (y.val : ℂ) * (k.val : ℂ) / (M : ℂ))) *
          ((groverOp W i₀ good ^ k.val).toEuclideanLin Ψ).ofLp x) := by rw [hsq]

/-- Action of `groverOp W i₀ good` on any vector `φ`:
`Q φ = (2 ⟨Ψ, S_good φ⟩) Ψ - S_good φ`. -/
private theorem groverOp_apply_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (i₀ : ι) (good : ι → Bool) (φ : EuclideanSpace ℂ ι) :
    (groverOp W i₀ good).toEuclideanLin φ =
      (2 * inner ℂ (W.toEuclideanLin (Cslib.Quantum.ket i₀))
        ((reflectGood good).toEuclideanLin φ)) • (W.toEuclideanLin (Cslib.Quantum.ket i₀)) -
      (reflectGood good).toEuclideanLin φ := by
  set Ψ := W.toEuclideanLin (Cslib.Quantum.ket i₀)
  set φ' := (reflectGood good).toEuclideanLin φ
  ext x
  have hmul : (groverOp W i₀ good).toEuclideanLin φ =
      (reflectInit W i₀).toEuclideanLin φ' := by
    unfold groverOp
    exact toEuclideanLin_mul_apply _ _ φ
  rw [hmul]
  change ((reflectInit W i₀) *ᵥ φ'.ofLp) x = _
  simp only [reflectInit, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.pureState_apply, PiLp.inner_apply,
    RCLike.inner_apply, ← Complex.star_def]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

/-- **Brassard–Høyer–Mosca–Tapp (BHMT) Quantum Amplitude Estimation Theorem**:
For any unitary `W` preparing `|Ψ⟩ = W |i₀⟩` with good-outcome probability
`a = measureProb Ψ {i | good i = true}` and any even `M = 2 * m` (`0 < m`), measuring the phase
register of `qaeState W i₀ good M` outputs an estimate `qaeEstimate M y = sin²(π y / M)` within
additive error `π / M` of `a` with probability at least `8 / π²`. -/
theorem qae_success_prob_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (i₀ : ι) (good : ι → Bool)
    {m : ℕ} (hm : 0 < m) :
    let M := 2 * m
    have : NeZero M := ⟨by omega⟩
    (8 : ℝ) / Real.pi ^ 2 ≤
      Cslib.Quantum.measureProb (qaeState W i₀ good M)
        (Finset.univ.filter fun p : ZMod M × ι ↦
          |qaeEstimate M p.1 -
            Cslib.Quantum.measureProb (W.toEuclideanLin (Cslib.Quantum.ket i₀))
              (Finset.univ.filter fun i ↦ good i = true)| ≤ Real.pi / (M : ℝ)) := by
  intro M hNeZ
  have hM_pos : 0 < M := by omega
  have hM_rpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM_pos)
  set Ψ : EuclideanSpace ℂ ι := W.toEuclideanLin (Cslib.Quantum.ket i₀)
  set goodSet : Finset ι := Finset.univ.filter fun i ↦ good i = true
  set a : ℝ := Cslib.Quantum.measureProb Ψ goodSet
  have hΨ_norm : ‖Ψ‖ = 1 := by
    let Wu : Matrix.unitaryGroup ι ℂ := ⟨W, hW⟩
    have : Ψ = Cslib.Quantum.unitaryEquiv Wu (Cslib.Quantum.ket i₀) := by
      ext p; rw [Cslib.Quantum.unitaryEquiv_apply]; rfl
    rw [this, (Cslib.Quantum.unitaryEquiv Wu).norm_map, Cslib.Quantum.norm_ket]
  have ha0 : 0 ≤ a := Cslib.Quantum.measureProb_nonneg Ψ goodSet
  have ha1 : a ≤ 1 := by
    calc a ≤ Cslib.Quantum.measureProb Ψ Finset.univ :=
          Cslib.Quantum.measureProb_le_measureProb_univ Ψ goodSet
      _ = ‖Ψ‖ ^ 2 := Cslib.Quantum.measureProb_univ Ψ
      _ = 1 := by rw [hΨ_norm, one_pow]
  have h8pi_le_one : (8 : ℝ) / Real.pi ^ 2 ≤ 1 := by
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    rw [div_le_one (by positivity)]
    nlinarith
  -- Decompose `Ψ = Ψ_g + Ψ_b` into good and bad components
  let Ψg : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ if good i then Ψ.ofLp i else 0
  let Ψb : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ if good i then 0 else Ψ.ofLp i
  have hΨ_split : Ψ = Ψb + Ψg := by
    ext i; simp only [PiLp.add_apply, Ψb, Ψg]; cases good i <;> simp
  have hΨg_sq : ‖Ψg‖ ^ 2 = a := by
    dsimp only [a, goodSet]
    rw [EuclideanSpace.norm_sq_eq, Cslib.Quantum.measureProb, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Ψg]
    cases good i <;> simp
  have hΨb_sq : ‖Ψb‖ ^ 2 = 1 - a := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcompl := Cslib.Quantum.measureProb_compl Ψ goodSet
    rw [hΨ_norm, one_pow] at hcompl
    rw [← hcompl, Cslib.Quantum.measureProb]
    have hfilt : goodSetᶜ = Finset.univ.filter fun i ↦ good i = false := by
      ext i; simp [goodSet]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Ψb]
    cases good i <;> simp
  have hS_Ψg : (reflectGood good).toEuclideanLin Ψg = -Ψg := by
    ext i
    change (reflectGood good *ᵥ Ψg.ofLp) i = -Ψg.ofLp i
    simp only [reflectGood, Matrix.mulVec_diagonal, Ψg]
    cases good i <;> simp
  have hS_Ψb : (reflectGood good).toEuclideanLin Ψb = Ψb := by
    ext i
    change (reflectGood good *ᵥ Ψb.ofLp) i = Ψb.ofLp i
    simp only [reflectGood, Matrix.mulVec_diagonal, Ψb]
    cases good i <;> simp
  have hinner_bg : inner ℂ Ψb Ψg = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [Ψb, Ψg, RCLike.inner_apply, ← Complex.star_def]
    cases good i <;> simp
  -- Case 1: `a = 0` (`Ψ_g = 0`, `Q Ψ = Ψ`, outcome `y = 0` with probability `1`)
  by_cases ha_zero : a = 0
  · have hΨg_zero : Ψg = 0 := by
      have h0 : ‖Ψg‖ ^ 2 = 0 := by rw [hΨg_sq, ha_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hQΨ : (groverOp W i₀ good).toEuclideanLin Ψ = Ψ := by
      rw [groverOp_apply_vec, show W.toEuclideanLin (Cslib.Quantum.ket i₀) = Ψ from rfl]
      have hSΨ : (reflectGood good).toEuclideanLin Ψ = Ψ := by
        rw [hΨ_split, hΨg_zero, add_zero, hS_Ψb]
      rw [hSΨ, inner_self_eq_norm_sq_to_K, hΨ_norm]
      simp only [one_pow, map_one, mul_one]
      module
    have hQk : ∀ k : ℕ, (groverOp W i₀ good ^ k).toEuclideanLin Ψ = Ψ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', toEuclideanLin_mul_apply, ih, hQΨ]
    have hqae_zero : ∀ x : ι, (qaeState W i₀ good M).ofLp (0, x) = Ψ.ofLp x := by
      intro x
      rw [qaeState_apply, show W.toEuclideanLin (Cslib.Quantum.ket i₀) = Ψ from rfl]
      have h0v : (0 : ZMod M).val = 0 := ZMod.val_zero
      simp only [h0v, Nat.cast_zero, mul_zero, zero_mul, zero_div, neg_zero, Complex.exp_zero,
        one_mul, hQk]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hM_ne, one_mul]
    have hsub : (Finset.univ.filter fun p : ZMod M × ι ↦ p.1 = 0) ⊆
        (Finset.univ.filter fun p : ZMod M × ι ↦ |qaeEstimate M p.1 - a| ≤ Real.pi / (M : ℝ)) := by
      intro ⟨y, x⟩ hy
      have hy0 : y = 0 := (Finset.mem_filter.mp hy).2
      subst hy0
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ha_zero, qaeEstimate, ZMod.val_zero]
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, zero_pow two_ne_zero, sub_zero,
        abs_zero]
      positivity
    calc (8 : ℝ) / Real.pi ^ 2 ≤ 1 := h8pi_le_one
      _ = ‖Ψ‖ ^ 2 := by rw [hΨ_norm, one_pow]
      _ = Cslib.Quantum.measureProb (qaeState W i₀ good M)
            (Finset.univ.filter fun p : ZMod M × ι ↦ p.1 = 0) := by
          rw [EuclideanSpace.norm_sq_eq, Cslib.Quantum.measureProb]
          symm
          refine Finset.sum_nbij (fun p ↦ p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
          · intro ⟨y₁, x₁⟩ h₁ ⟨y₂, x₂⟩ h₂ hx
            exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hx
          · intro x _
            exact ⟨(0, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          · intro ⟨y, x⟩ hy
            have hy0 : y = 0 := (Finset.mem_filter.mp hy).2
            subst hy0; rw [hqae_zero]
      _ ≤ _ := Cslib.Quantum.measureProb_mono _ hsub
  -- Case 2: `a = 1` (`Ψ_b = 0`, `Q Ψ = -Ψ`, outcome `y = m` with probability `1`)
  by_cases ha_one : a = 1
  · have hΨb_zero : Ψb = 0 := by
      have h0 : ‖Ψb‖ ^ 2 = 0 := by rw [hΨb_sq, ha_one, sub_self]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hWΨ : W.toEuclideanLin (Cslib.Quantum.ket i₀) = Ψ := rfl
    have hQΨ : (groverOp W i₀ good).toEuclideanLin Ψ = -Ψ := by
      rw [groverOp_apply_vec, hWΨ]
      have hSΨ : (reflectGood good).toEuclideanLin Ψ = -Ψ := by
        rw [hΨ_split, hΨb_zero, zero_add, hS_Ψg]
      rw [hSΨ, inner_neg_right, inner_self_eq_norm_sq_to_K, hΨ_norm]
      simp only [one_pow, map_one, mul_neg, mul_one, neg_smul, sub_neg_eq_add]
      module
    have hQk : ∀ k : ℕ, (groverOp W i₀ good ^ k).toEuclideanLin Ψ = ((-1 : ℂ) ^ k) • Ψ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', toEuclideanLin_mul_apply, ih, map_smul, hQΨ,
          smul_neg, pow_succ]
        module
    let ym : ZMod M := (m : ZMod M)
    have hym_val : ym.val = m := ZMod.val_natCast_of_lt (by omega)
    have hqae_m : ∀ x : ι, (qaeState W i₀ good M).ofLp (ym, x) = Ψ.ofLp x := by
      intro x
      rw [qaeState_apply]
      simp_rw [hWΨ]
      have hterm : ∀ k : ZMod M,
          Complex.exp (-(2 * Real.pi * Complex.I * (ym.val : ℂ) * (k.val : ℂ) / (M : ℂ))) *
            ((groverOp W i₀ good ^ k.val).toEuclideanLin Ψ).ofLp x = Ψ.ofLp x := by
        intro k
        rw [hQk, PiLp.smul_apply, smul_eq_mul, hym_val]
        have hM2m : (M : ℂ) = 2 * (m : ℂ) := by exact_mod_cast rfl
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
        have harg : -(2 * Real.pi * Complex.I * (m : ℂ) * (k.val : ℂ) / (M : ℂ)) =
            (k.val : ℂ) * (-(Real.pi * Complex.I)) := by
          rw [hM2m]; field_simp [hm_ne]
        rw [harg, Complex.exp_nat_mul]
        have hexp_neg : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
          rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        rw [hexp_neg, ← mul_assoc, ← mul_pow, show (-1 : ℂ) * -1 = 1 by norm_num, one_pow, one_mul]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card M, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hM_ne, one_mul]
    have hsub : (Finset.univ.filter fun p : ZMod M × ι ↦ p.1 = ym) ⊆
        (Finset.univ.filter fun p : ZMod M × ι ↦ |qaeEstimate M p.1 - a| ≤ Real.pi / (M : ℝ)) := by
      intro ⟨y, x⟩ hy
      have hy_eq : y = ym := (Finset.mem_filter.mp hy).2
      subst hy_eq
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ha_one, qaeEstimate, hym_val]
      have harg : Real.pi * (m : ℝ) / (M : ℝ) = Real.pi / 2 := by
        have hM2m : (M : ℝ) = 2 * (m : ℝ) := by exact_mod_cast rfl
        have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
        rw [hM2m]; field_simp [hm_ne]
      rw [harg, Real.sin_pi_div_two, one_pow, sub_self, abs_zero]
      positivity
    calc (8 : ℝ) / Real.pi ^ 2 ≤ 1 := h8pi_le_one
      _ = ‖Ψ‖ ^ 2 := by rw [hΨ_norm, one_pow]
      _ = Cslib.Quantum.measureProb (qaeState W i₀ good M)
            (Finset.univ.filter fun p : ZMod M × ι ↦ p.1 = ym) := by
          rw [EuclideanSpace.norm_sq_eq, Cslib.Quantum.measureProb]
          symm
          refine Finset.sum_nbij (fun p ↦ p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
          · intro ⟨y₁, x₁⟩ h₁ ⟨y₂, x₂⟩ h₂ hx
            exact Prod.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) hx
          · intro x _
            exact ⟨(ym, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          · intro ⟨y, x⟩ hy
            have hy_eq : y = ym := (Finset.mem_filter.mp hy).2
            subst hy_eq; rw [hqae_m]
      _ ≤ _ := Cslib.Quantum.measureProb_mono _ hsub
  -- Case 3: `0 < a < 1` (the generic BHMT 2D eigenbasis decomposition)
  have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
  have ha_lt_one : a < 1 := lt_of_le_of_ne ha1 ha_one
  set θ : ℝ := Real.arcsin (Real.sqrt a)
  have hsin_θ : Real.sin θ = Real.sqrt a := Real.sin_arcsin (by linarith [Real.sqrt_nonneg a])
    (by rw [Real.sqrt_le_one]; exact ha1)
  have hcos_θ : Real.cos θ = Real.sqrt (1 - a) := by
    rw [Real.cos_arcsin, Real.sq_sqrt ha0]
  have hsin_pos : 0 < Real.sin θ := by rw [hsin_θ]; exact Real.sqrt_pos.mpr ha_pos
  have hcos_pos : 0 < Real.cos θ := by rw [hcos_θ]; exact Real.sqrt_pos.mpr (by linarith)
  have hθ_pos : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr ha_pos)
  have hθ_lt : θ < Real.pi / 2 := by
    have hlt1 : Real.sqrt a < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith
    have hle := Real.arcsin_lt_pi_div_two.mpr hlt1
    exact hle
  -- Orthonormal good/bad basis vectors `e_g`, `e_b`
  let eg : EuclideanSpace ℂ ι := (((Real.sin θ)⁻¹ : ℝ) : ℂ) • Ψg
  let eb : EuclideanSpace ℂ ι := (((Real.cos θ)⁻¹ : ℝ) : ℂ) • Ψb
  have heg_norm : ‖eg‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hsin_pos))]
    have hΨg_n : ‖Ψg‖ = Real.sin θ := by
      rw [hsin_θ]; exact (Real.sqrt_eq_iff_eq_sq ha0 (norm_nonneg Ψg)).mpr hΨg_sq.symm |>.symm
    rw [hΨg_n, inv_mul_cancel₀ (ne_of_gt hsin_pos)]
  have heb_norm : ‖eb‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hcos_pos))]
    have hΨb_n : ‖Ψb‖ = Real.cos θ := by
      rw [hcos_θ]
      exact ((Real.sqrt_eq_iff_eq_sq (by linarith) (norm_nonneg Ψb)).mpr hΨb_sq.symm).symm
    rw [hΨb_n, inv_mul_cancel₀ (ne_of_gt hcos_pos)]
  have hinner_eb_eg : inner ℂ eb eg = 0 := by
    simp only [eb, eg, inner_smul_left, inner_smul_right, hinner_bg, mul_zero]
  have hΨ_eb_eg : Ψ = (Real.cos θ : ℂ) • eb + (Real.sin θ : ℂ) • eg := by
    rw [hΨ_split]
    have h1 : (Real.cos θ : ℂ) • eb = Ψb := by
      simp only [eb, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hcos_pos),
        Complex.ofReal_one, one_smul]
    have h2 : (Real.sin θ : ℂ) • eg = Ψg := by
      simp only [eg, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hsin_pos),
        Complex.ofReal_one, one_smul]
    rw [h1, h2]
  have hS_eb : (reflectGood good).toEuclideanLin eb = eb := by
    simp only [eb, map_smul, hS_Ψb]
  have hS_eg : (reflectGood good).toEuclideanLin eg = -eg := by
    simp only [eg, map_smul, hS_Ψg, smul_neg]
  have hinner_Ψ_eb : inner ℂ Ψ eb = (Real.cos θ : ℂ) := by
    rw [hΨ_eb_eg, inner_add_left, inner_smul_left (x := eb), inner_smul_left (x := eg),
      inner_self_eq_norm_sq_to_K, heb_norm,
      show inner ℂ eg eb = 0 by rw [← inner_conj_symm, hinner_eb_eg, map_zero]]
    simp only [RCLike.ofReal_one, one_pow, mul_one, mul_zero, add_zero, Complex.conj_ofReal]
  have hinner_Ψ_eg : inner ℂ Ψ eg = (Real.sin θ : ℂ) := by
    rw [hΨ_eb_eg, inner_add_left, inner_smul_left (x := eb), inner_smul_left (x := eg),
      inner_self_eq_norm_sq_to_K, heg_norm, hinner_eb_eg]
    simp only [RCLike.ofReal_one, one_pow, mul_one, mul_zero, zero_add, Complex.conj_ofReal]
  have hWΨ : W.toEuclideanLin (Cslib.Quantum.ket i₀) = Ψ := rfl
  -- Action of `Q` on `eb` and `eg`: rotation by `2 θ`
  have hQ_eb : (groverOp W i₀ good).toEuclideanLin eb =
      (Real.cos (2 * θ) : ℂ) • eb + (Real.sin (2 * θ) : ℂ) • eg := by
    rw [groverOp_apply_vec, hWΨ, hS_eb, hinner_Ψ_eb, hΨ_eb_eg]
    rw [Real.cos_two_mul, Real.sin_two_mul]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    module
  have hQ_eg : (groverOp W i₀ good).toEuclideanLin eg =
      (-(Real.sin (2 * θ) : ℂ)) • eb + (Real.cos (2 * θ) : ℂ) • eg := by
    rw [groverOp_apply_vec, hWΨ, hS_eg, inner_neg_right, hinner_Ψ_eg, hΨ_eb_eg]
    rw [Real.cos_two_mul, Real.sin_two_mul]
    have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      norm_cast; exact Real.cos_sq_add_sin_sq θ
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
      Complex.ofReal_one]
    have hcoeff : (1 : ℂ) - 2 * (Real.sin θ : ℂ) * (Real.sin θ : ℂ) =
        2 * (Real.cos θ : ℂ) ^ 2 - 1 := by linear_combination -2 * hcs
    calc (2 * -(Real.sin θ : ℂ)) • ((Real.cos θ : ℂ) • eb + (Real.sin θ : ℂ) • eg) - -eg
        = (-(2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ))) • eb +
            (1 - 2 * (Real.sin θ : ℂ) * (Real.sin θ : ℂ)) • eg := by module
      _ = (-(2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ))) • eb +
            (2 * (Real.cos θ : ℂ) ^ 2 - 1) • eg := by rw [hcoeff]
  -- Orthonormal eigenvectors `ψ₊, ψ₋` of `Q` with eigenvalues `exp(± 2i θ)`
  let s2i : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let ψp : EuclideanSpace ℂ ι := s2i • (eb - Complex.I • eg)
  let ψm : EuclideanSpace ℂ ι := s2i • (eb + Complex.I • eg)
  have hψp_eig : (groverOp W i₀ good).toEuclideanLin ψp =
      Complex.exp (2 * Complex.I * (θ : ℂ)) • ψp := by
    simp only [ψp, map_smul, map_sub, hQ_eb, hQ_eg]
    have hexp : Complex.exp (2 * Complex.I * (θ : ℂ)) =
        (Real.cos (2 * θ) : ℂ) + Complex.I * (Real.sin (2 * θ) : ℂ) := by
      have : 2 * Complex.I * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    rw [hexp]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h1 : -Complex.I * (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) =
        -(((Real.cos (2 * θ) : ℂ) + Complex.I * (Real.sin (2 * θ) : ℂ)) * Complex.I) := by
      linear_combination (Real.sin (2 * θ) : ℂ) * hI2
    calc s2i • ((Real.cos (2 * θ) : ℂ) • eb + (Real.sin (2 * θ) : ℂ) • eg -
            Complex.I • ((-(Real.sin (2 * θ) : ℂ)) • eb + (Real.cos (2 * θ) : ℂ) • eg))
        = (s2i * ((Real.cos (2 * θ) : ℂ) + Complex.I * (Real.sin (2 * θ) : ℂ))) • eb +
          (s2i * (-Complex.I * (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ))) • eg := by
            module
      _ = ((Real.cos (2 * θ) : ℂ) + Complex.I * (Real.sin (2 * θ) : ℂ)) •
            (s2i • (eb - Complex.I • eg)) := by
            rw [h1]; module
  have hψm_eig : (groverOp W i₀ good).toEuclideanLin ψm =
      Complex.exp (-(2 * Complex.I * (θ : ℂ))) • ψm := by
    simp only [ψm, map_smul, map_add, hQ_eb, hQ_eg]
    have hexp : Complex.exp (-(2 * Complex.I * (θ : ℂ))) =
        (Real.cos (2 * θ) : ℂ) - Complex.I * (Real.sin (2 * θ) : ℂ) := by
      have : -(2 * Complex.I * (θ : ℂ)) = ((-(2 * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [hexp]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h1 : Complex.I * (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) =
        ((Real.cos (2 * θ) : ℂ) - Complex.I * (Real.sin (2 * θ) : ℂ)) * Complex.I := by
      linear_combination (Real.sin (2 * θ) : ℂ) * hI2
    calc s2i • ((Real.cos (2 * θ) : ℂ) • eb + (Real.sin (2 * θ) : ℂ) • eg +
            Complex.I • ((-(Real.sin (2 * θ) : ℂ)) • eb + (Real.cos (2 * θ) : ℂ) • eg))
        = (s2i * ((Real.cos (2 * θ) : ℂ) - Complex.I * (Real.sin (2 * θ) : ℂ))) • eb +
          (s2i * (Complex.I * (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ))) • eg := by module
      _ = ((Real.cos (2 * θ) : ℂ) - Complex.I * (Real.sin (2 * θ) : ℂ)) •
            (s2i • (eb + Complex.I • eg)) := by
            rw [h1]; module
  -- Express `Ψ` in the orthonormal eigenbasis `ψp, ψm`
  have hΨ_eigen : Ψ =
      (s2i * Complex.exp (Complex.I * (θ : ℂ))) • ψp +
      (s2i * Complex.exp (-(Complex.I * (θ : ℂ)))) • ψm := by
    have hexp_p : Complex.exp (Complex.I * (θ : ℂ)) =
        (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    have hexp_m : Complex.exp (-(Complex.I * (θ : ℂ))) =
        (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
      have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hs2 : s2i * s2i = (2 : ℂ)⁻¹ := by
      simpa [s2i] using Cslib.Quantum.sqrt_inv_mul_sqrt_inv 2
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    rw [hΨ_eb_eg]
    simp only [ψp, ψm, hexp_p, hexp_m, smul_sub, smul_add, smul_smul]
    have hcb : (s2i * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) * s2i +
        (s2i * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) * s2i = (Real.cos θ : ℂ) := by
      calc _ = 2 * (s2i * s2i) * (Real.cos θ : ℂ) := by ring
        _ = (Real.cos θ : ℂ) := by rw [hs2]; ring
    have hcg : -((s2i * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) * (s2i * Complex.I)) +
        (s2i * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) * (s2i * Complex.I) =
        (Real.sin θ : ℂ) := by
      calc _ = -(2 * (s2i * s2i) * (Complex.I * Complex.I) * (Real.sin θ : ℂ)) := by ring
        _ = (Real.sin θ : ℂ) := by rw [hs2, hI2]; ring
    calc (Real.cos θ : ℂ) • eb + (Real.sin θ : ℂ) • eg
        = ((s2i * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) * s2i +
            (s2i * ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) * s2i) • eb +
          (-((s2i * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) * (s2i * Complex.I)) +
            (s2i * ((Real.cos θ : ℂ) -
              Complex.I * (Real.sin θ : ℂ))) * (s2i * Complex.I)) • eg := by
              rw [hcb, hcg]
      _ = _ := by module
  -- Orthonormality of `ψp` and `ψm`
  have hψp_norm : ‖ψp‖ ^ 2 = 1 := by
    have hsq : ‖eb - Complex.I • eg‖ ^ 2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), heb_norm, norm_smul, Complex.norm_I, heg_norm, one_mul,
        inner_smul_right, hinner_eb_eg, mul_zero, map_zero]
      norm_num
    rw [norm_smul, mul_pow, hsq]
    have hs : ‖s2i‖ ^ 2 = (1 / 2 : ℝ) := by
      simp only [s2i, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hs]; norm_num
  have hψm_norm : ‖ψm‖ ^ 2 = 1 := by
    have hsq : ‖eb + Complex.I • eg‖ ^ 2 = 2 := by
      rw [norm_add_sq (𝕜 := ℂ), heb_norm, norm_smul, Complex.norm_I, heg_norm, one_mul,
        inner_smul_right, hinner_eb_eg, mul_zero, map_zero]
      norm_num
    rw [norm_smul, mul_pow, hsq]
    have hs : ‖s2i‖ ^ 2 = (1 / 2 : ℝ) := by
      simp only [s2i, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hs]; norm_num
  have hψpm_orth : inner ℂ ψp ψm = 0 := by
    simp only [ψp, ψm, inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right,
      hinner_eb_eg,
      show inner ℂ eg eb = 0 by rw [← inner_conj_symm, hinner_eb_eg, map_zero],
      inner_self_eq_norm_sq_to_K, heb_norm, heg_norm]
    simp only [one_pow, map_one, Complex.conj_I, mul_zero, zero_add, mul_one, sub_neg_eq_add]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination s2i * (starRingEnd ℂ s2i) * hI2
  -- Powers `Q^k Ψ`
  have hQk_eig : ∀ k : ℕ, (groverOp W i₀ good ^ k).toEuclideanLin Ψ =
      (s2i * Complex.exp (Complex.I * (θ : ℂ)) *
        Complex.exp (2 * Complex.I * (k : ℂ) * (θ : ℂ))) • ψp +
      (s2i * Complex.exp (-(Complex.I * (θ : ℂ))) *
        Complex.exp (-(2 * Complex.I * (k : ℂ) * (θ : ℂ)))) • ψm := by
    have hpow_p : ∀ k : ℕ, (groverOp W i₀ good ^ k).toEuclideanLin ψp =
        Complex.exp (2 * Complex.I * (k : ℂ) * (θ : ℂ)) • ψp := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', toEuclideanLin_mul_apply, ih, map_smul, hψp_eig,
          smul_smul, ← Complex.exp_add]
        congr 2; push_cast; ring
    have hpow_m : ∀ k : ℕ, (groverOp W i₀ good ^ k).toEuclideanLin ψm =
        Complex.exp (-(2 * Complex.I * (k : ℂ) * (θ : ℂ))) • ψm := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', toEuclideanLin_mul_apply, ih, map_smul, hψm_eig,
          smul_smul, ← Complex.exp_add]
        congr 2; push_cast; ring
    intro k
    rw [hΨ_eigen, map_add, map_smul (x := ψp), map_smul (x := ψm), hpow_p, hpow_m,
      smul_smul (b := ψp), smul_smul (b := ψm)]
  -- Exact marginal probability of measuring outcome `y : ZMod M`
  have hprob_y : ∀ y : ZMod M,
      (∑ x : ι, ‖(qaeState W i₀ good M).ofLp (y, x)‖ ^ 2) =
      (1 / 2 : ℝ) * ‖dirichletKernel M (θ / Real.pi - (y.val : ℝ) / (M : ℝ))‖ ^ 2 +
      (1 / 2 : ℝ) * ‖dirichletKernel M (-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ))‖ ^ 2 := by
    intro y
    set αp : ℂ := s2i * Complex.exp (Complex.I * (θ : ℂ)) *
      dirichletKernel M (θ / Real.pi - (y.val : ℝ) / (M : ℝ))
    set αm : ℂ := s2i * Complex.exp (-(Complex.I * (θ : ℂ))) *
      dirichletKernel M (-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ))
    have hvec : (WithLp.toLp 2 fun x : ι ↦ (qaeState W i₀ good M).ofLp (y, x)) =
        αp • ψp + αm • ψm := by
      ext x
      change (qaeState W i₀ good M).ofLp (y, x) = αp * ψp.ofLp x + αm * ψm.ofLp x
      rw [qaeState_apply]
      simp_rw [hWΨ, hQk_eig, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib, mul_add]
      have hsum_cast : ∀ (f : ℕ → ℂ), (∑ k : ZMod M, f k.val) = ∑ k : Fin M, f k.val := by
        intro f
        refine Finset.sum_nbij (fun k : ZMod M ↦ (⟨k.val, k.val_lt⟩ : Fin M))
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
        · intro k₁ _ k₂ _ h
          exact (ZMod.val_injective M) (congrArg Fin.val h)
        · intro k _
          exact ⟨(k.val : ZMod M), Finset.mem_univ _, Fin.ext (ZMod.val_natCast_of_lt k.isLt)⟩
      congr 1
      · simp only [αp, dirichletKernel_eq_sum]
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
        have hterm : ∀ k : ℕ,
            Complex.exp (-(2 * Real.pi * Complex.I * (y.val : ℂ) * (k : ℂ) / (M : ℂ))) *
              (s2i * Complex.exp (Complex.I * (θ : ℂ)) *
                Complex.exp (2 * Complex.I * (k : ℂ) * (θ : ℂ)) * ψp.ofLp x) =
            (s2i * Complex.exp (Complex.I * (θ : ℂ)) * ψp.ofLp x) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
                ((θ / Real.pi - (y.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) := by
          intro k
          have hexp : Complex.exp (-(2 * Real.pi * Complex.I * (y.val : ℂ) * (k : ℂ) / (M : ℂ))) *
              Complex.exp (2 * Complex.I * (k : ℂ) * (θ : ℂ)) =
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
                ((θ / Real.pi - (y.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]
            congr 1; push_cast; field_simp [hpi_ne, hM_ne]; ring
          calc _ = (s2i * Complex.exp (Complex.I * (θ : ℂ)) * ψp.ofLp x) *
                (Complex.exp (-(2 * Real.pi * Complex.I * (y.val : ℂ) * (k : ℂ) / (M : ℂ))) *
                  Complex.exp (2 * Complex.I * (k : ℂ) * (θ : ℂ))) := by ring
            _ = _ := by rw [hexp]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [hsum_cast (fun k : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
          ((θ / Real.pi - (y.val : ℝ) / (M : ℝ) : ℝ) : ℂ)))]
        ring
      · simp only [αm, dirichletKernel_eq_sum]
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
        have hterm : ∀ k : ℕ,
            Complex.exp (-(2 * Real.pi * Complex.I * (y.val : ℂ) * (k : ℂ) / (M : ℂ))) *
              (s2i * Complex.exp (-(Complex.I * (θ : ℂ))) *
                Complex.exp (-(2 * Complex.I * (k : ℂ) * (θ : ℂ))) * ψm.ofLp x) =
            (s2i * Complex.exp (-(Complex.I * (θ : ℂ))) * ψm.ofLp x) *
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
                ((-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) := by
          intro k
          have hexp : Complex.exp (-(2 * Real.pi * Complex.I * (y.val : ℂ) * (k : ℂ) / (M : ℂ))) *
              Complex.exp (-(2 * Complex.I * (k : ℂ) * (θ : ℂ))) =
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
                ((-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]
            congr 1; push_cast; field_simp [hpi_ne, hM_ne]; ring
          calc _ = (s2i * Complex.exp (-(Complex.I * (θ : ℂ))) * ψm.ofLp x) *
                (Complex.exp (-(2 * Real.pi * Complex.I * (y.val : ℂ) * (k : ℂ) / (M : ℂ))) *
                  Complex.exp (-(2 * Complex.I * (k : ℂ) * (θ : ℂ)))) := by ring
            _ = _ := by rw [hexp]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [hsum_cast (fun k : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) *
          ((-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ) : ℝ) : ℂ)))]
        ring
    have hnorm_sq : (∑ x : ι, ‖(qaeState W i₀ good M).ofLp (y, x)‖ ^ 2) =
      ‖αp • ψp + αm • ψm‖ ^ 2 := by
      rw [← hvec, EuclideanSpace.norm_sq_eq]
    rw [hnorm_sq, norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right,
      hψpm_orth, mul_zero, mul_zero, map_zero, mul_zero, add_zero,
      norm_smul αp ψp, norm_smul αm ψm, mul_pow, mul_pow, hψp_norm, hψm_norm, mul_one, mul_one]
    have hs2n : ‖s2i‖ ^ 2 = (1 / 2 : ℝ) := by
      simp only [s2i, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hexp_p_n : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
    have hexp_m_n : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
      have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; exact Complex.norm_exp_ofReal_mul_I (-θ)
    simp only [αp, αm, norm_mul, hexp_p_n, hexp_m_n, mul_one, mul_pow, hs2n]
  -- Pick the two straddling integer grid points `y₁ = ⌊M θ / π⌋₊` and `y₂ = y₁ + 1`, plus mirrors
  set x : ℝ := (M : ℝ) * θ / Real.pi
  have hx_pos : 0 < x := by positivity
  have hx_lt_m : x < (m : ℝ) := by
    have hM2m : (M : ℝ) = 2 * (m : ℝ) := by exact_mod_cast rfl
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [show x = (M : ℝ) * θ / Real.pi from rfl, hM2m, div_lt_iff₀ hpi]
    nlinarith
  let y1n : ℕ := ⌊x⌋₊
  let y2n : ℕ := y1n + 1
  have hy1_le : (y1n : ℝ) ≤ x := Nat.floor_le (le_of_lt hx_pos)
  have hx_lt_y2 : x < (y2n : ℝ) := by
    simpa [y2n] using Nat.lt_floor_add_one x
  have hy1_lt_m : y1n < m := by
    have : (y1n : ℝ) < (m : ℝ) := lt_of_le_of_lt hy1_le hx_lt_m
    exact_mod_cast this
  have hy2_le_m : y2n ≤ m := by omega
  have hy1_lt_M : y1n < M := by omega
  have hy2_lt_M : y2n < M := by omega
  let z1 : ZMod M := (y1n : ZMod M)
  let z2 : ZMod M := (y2n : ZMod M)
  have hz1_val : z1.val = y1n := ZMod.val_natCast_of_lt hy1_lt_M
  have hz2_val : z2.val = y2n := ZMod.val_natCast_of_lt hy2_lt_M
  have hz12_ne : z1 ≠ z2 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [hz1_val, hz2_val] at hv
    omega
  let S : Finset (ZMod M) := {z1, z2, -z1, -z2}
  -- Show every `y ∈ S` satisfies `|qaeEstimate M y - a| ≤ π / M`
  have hS_good : ∀ y ∈ S, |qaeEstimate M y - a| ≤ Real.pi / (M : ℝ) := by
    have ha_sin : a = Real.sin θ ^ 2 := by rw [hsin_θ, Real.sq_sqrt ha0]
    have herr1 : |qaeEstimate M z1 - a| ≤ Real.pi / (M : ℝ) := by
      rw [ha_sin, qaeEstimate, hz1_val]
      refine (abs_sin_sq_sub_sin_sq_le _ _).trans ?_
      rw [abs_le]
      have h1 : Real.pi * (y1n : ℝ) / (M : ℝ) ≤ θ := by
        rw [div_le_iff₀ hM_rpos]
        have := (le_div_iff₀ Real.pi_pos).mp hy1_le
        linarith
      have h2 : θ - Real.pi / (M : ℝ) ≤ Real.pi * (y1n : ℝ) / (M : ℝ) := by
        have hlt : x - 1 < (y1n : ℝ) := by
          have : x < (y1n : ℝ) + 1 := by exact_mod_cast hx_lt_y2
          linarith
        have hmul : (M : ℝ) * θ - Real.pi < Real.pi * (y1n : ℝ) := by
          have := (div_lt_iff₀ Real.pi_pos).mp (show (M : ℝ) * θ / Real.pi < (y1n : ℝ) +
            1 by linarith)
          linarith
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hM_rpos]
        linarith
      constructor <;> linarith
    have herr2 : |qaeEstimate M z2 - a| ≤ Real.pi / (M : ℝ) := by
      rw [ha_sin, qaeEstimate, hz2_val]
      refine (abs_sin_sq_sub_sin_sq_le _ _).trans ?_
      rw [abs_le]
      have h1 : θ ≤ Real.pi * (y2n : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hM_rpos]
        have := (div_lt_iff₀ Real.pi_pos).mp hx_lt_y2
        linarith
      have h2 : Real.pi * (y2n : ℝ) / (M : ℝ) - θ ≤ Real.pi / (M : ℝ) := by
        have hle2 : (y2n : ℝ) ≤ x + 1 := by
          have : (y2n : ℝ) = (y1n : ℝ) + 1 := by exact_mod_cast rfl
          linarith
        have hmul : Real.pi * (y2n : ℝ) ≤ (M : ℝ) * θ + Real.pi := by
          have := (le_div_iff₀ Real.pi_pos).mp (show (y2n : ℝ) - 1 ≤
            (M : ℝ) * θ / Real.pi by linarith)
          linarith
        rw [sub_le_iff_le_add]
        have hdiv : Real.pi * (y2n : ℝ) / (M : ℝ) ≤ ((M : ℝ) * θ + Real.pi) / (M : ℝ) :=
          div_le_div_of_nonneg_right hmul (le_of_lt hM_rpos)
        have hrhs : ((M : ℝ) * θ + Real.pi) / (M : ℝ) = θ + Real.pi / (M : ℝ) := by
          field_simp [ne_of_gt hM_rpos]
        linarith
      constructor <;> linarith
    intro y hy
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact herr1
    · exact herr2
    · rw [qaeEstimate_neg]; exact herr1
    · rw [qaeEstimate_neg]; exact herr2
  -- Show `∑ y ∈ S, Pr[y] ≥ 8 / π²` using the `+` and `-` Dirichlet sums on `{z1, z2}` and `{-z1,
  -- -z2}`
  have hD_pair : (8 : ℝ) / Real.pi ^ 2 ≤
      ‖dirichletKernel M (θ / Real.pi - (z1.val : ℝ) / (M : ℝ))‖ ^ 2 +
      ‖dirichletKernel M (θ / Real.pi - (z2.val : ℝ) / (M : ℝ))‖ ^ 2 := by
    set u : ℝ := x - (y1n : ℝ)
    have hu0 : 0 ≤ u := sub_nonneg.mpr hy1_le
    have hu1 : u < 1 := by
      have : (y2n : ℝ) = (y1n : ℝ) + 1 := by exact_mod_cast rfl
      linarith
    have harg1 : θ / Real.pi - (z1.val : ℝ) / (M : ℝ) = u / (M : ℝ) := by
      rw [hz1_val]; simp only [u, x]; field_simp [ne_of_gt hM_rpos, ne_of_gt Real.pi_pos]
    have harg2 : θ / Real.pi - (z2.val : ℝ) / (M : ℝ) = -((1 - u) / (M : ℝ)) := by
      rw [hz2_val]
      have hy2r : (y2n : ℝ) = (y1n : ℝ) + 1 := by exact_mod_cast rfl
      rw [hy2r]; simp only [u, x]; field_simp [ne_of_gt hM_rpos, ne_of_gt Real.pi_pos]; ring
    rw [harg1, harg2, norm_dirichletKernel_neg]
    by_cases hu_zero : u = 0
    · rw [hu_zero, zero_div, dirichletKernel_zero hM_pos, norm_one, one_pow]
      linarith [h8pi_le_one, sq_nonneg ‖dirichletKernel M ((1 - 0) / (M : ℝ))‖]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_zero)
      have h1 := norm_dirichletKernel_sq_ge_sinc hM_pos hu_pos hu1
      have h2 := norm_dirichletKernel_sq_ge_sinc hM_pos (by linarith : 0 < 1 - u) (by linarith : 1 -
        u < 1)
      have h3 := sinc_pair_ge_eight_div_pi_sq hu_pos hu1
      linarith
  have hD_neg_eq : ∀ z : ZMod M,
      ‖dirichletKernel M (-(θ / Real.pi) - ((-z).val : ℝ) / (M : ℝ))‖ =
      ‖dirichletKernel M (θ / Real.pi - (z.val : ℝ) / (M : ℝ))‖ := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp only [neg_zero, ZMod.val_zero, Nat.cast_zero, zero_div, sub_zero]
      exact norm_dirichletKernel_neg M (θ / Real.pi)
    · have hval : (-z).val = M - z.val := zmod_val_neg_eq hz
      rw [hval, Nat.cast_sub (le_of_lt z.val_lt)]
      have harg : -(θ / Real.pi) - ((M : ℝ) - (z.val : ℝ)) / (M : ℝ) =
          -(θ / Real.pi - (z.val : ℝ) / (M : ℝ)) + (-1 : ℤ) := by
        field_simp [ne_of_gt hM_rpos]; ring
      rw [harg, dirichletKernel_add_int, norm_dirichletKernel_neg]
  have hsum_S : (8 : ℝ) / Real.pi ^ 2 ≤
      ∑ y ∈ S, ∑ x : ι, ‖(qaeState W i₀ good M).ofLp (y, x)‖ ^ 2 := by
    simp_rw [hprob_y]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hpos_ge : ‖dirichletKernel M (θ / Real.pi - (z1.val : ℝ) / (M : ℝ))‖ ^ 2 +
        ‖dirichletKernel M (θ / Real.pi - (z2.val : ℝ) / (M : ℝ))‖ ^ 2 ≤
        ∑ y ∈ S, ‖dirichletKernel M (θ / Real.pi - (y.val : ℝ) / (M : ℝ))‖ ^ 2 := by
      have hsub2 : ({z1, z2} : Finset (ZMod M)) ⊆ S := by
        intro y hy
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy with rfl | rfl <;> simp
      calc _ = ∑ y ∈ ({z1, z2} : Finset (ZMod M)),
                ‖dirichletKernel M (θ / Real.pi - (y.val : ℝ) / (M : ℝ))‖ ^ 2 := by
              rw [Finset.sum_pair hz12_ne]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ ↦ sq_nonneg _)
    have hneg_ge : ‖dirichletKernel M (θ / Real.pi - (z1.val : ℝ) / (M : ℝ))‖ ^ 2 +
        ‖dirichletKernel M (θ / Real.pi - (z2.val : ℝ) / (M : ℝ))‖ ^ 2 ≤
        ∑ y ∈ S, ‖dirichletKernel M (-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ))‖ ^ 2 := by
      have hne_neg : (-z1 : ZMod M) ≠ -z2 := fun h ↦ hz12_ne (neg_inj.mp h)
      have hsub2 : ({-z1, -z2} : Finset (ZMod M)) ⊆ S := by
        intro y hy
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
        rcases hy with rfl | rfl <;> simp
      calc _ = ‖dirichletKernel M (-(θ / Real.pi) - ((-z1).val : ℝ) / (M : ℝ))‖ ^ 2 +
                ‖dirichletKernel M (-(θ / Real.pi) - ((-z2).val : ℝ) / (M : ℝ))‖ ^ 2 := by
              rw [hD_neg_eq z1, hD_neg_eq z2]
        _ = ∑ y ∈ ({-z1, -z2} : Finset (ZMod M)),
                ‖dirichletKernel M (-(θ / Real.pi) - (y.val : ℝ) / (M : ℝ))‖ ^ 2 := by
              rw [Finset.sum_pair hne_neg]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ ↦ sq_nonneg _)
    linarith
  -- Compare `S ×ˢ univ` to the good-outcome filter
  have hsub_prod : S ×ˢ (Finset.univ : Finset ι) ⊆
      Finset.univ.filter fun p : ZMod M × ι ↦ |qaeEstimate M p.1 - a| ≤ Real.pi / (M : ℝ) := by
    intro ⟨y, x⟩ hp
    rw [Finset.mem_product] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_good y hp.1⟩
  calc (8 : ℝ) / Real.pi ^ 2
      ≤ ∑ y ∈ S, ∑ x : ι, ‖(qaeState W i₀ good M).ofLp (y, x)‖ ^ 2 := hsum_S
    _ = Cslib.Quantum.measureProb (qaeState W i₀ good M) (S ×ˢ (Finset.univ : Finset ι)) := by
        rw [Cslib.Quantum.measureProb, Finset.sum_product]
    _ ≤ _ := Cslib.Quantum.measureProb_mono _ hsub_prod

/-! ### Lemma 2 (`lemma: rall`, Rall 2020): Estimating `Tr(A ρ)` via Block Encoding & QAE -/

/-- Even QAE grid size `M(ε) = 2 * ⌈π / ε⌉` chosen for additive trace accuracy `ε > 0`. -/
noncomputable def rallGridSize (ε : ℝ) : ℕ :=
  2 * Nat.ceil (Real.pi / ε)

/-- For every `ε > 0`, `rallGridSize ε` is positive and even (`≥ 2`). -/
theorem rallGridSize_pos {ε : ℝ} (hε : 0 < ε) : 0 < rallGridSize ε := by
  unfold rallGridSize
  have hceil : 0 < Nat.ceil (Real.pi / ε) := Nat.ceil_pos.mpr (div_pos Real.pi_pos hε)
  omega

/-- Classical trace estimator `2 * sin²(π y / M) - 1` inverting the Hadamard-test probability
`(1 + Re(Tr(A ρ))) / 2`. -/
noncomputable def rallEstimate (M : ℕ) (y : ZMod M) : ℝ :=
  2 * qaeEstimate M y - 1

/-- Circuit-size cost model for Lemma 2: `M - 1` controlled Grover iterates each invoke `W` and
`Wᴴ` once (plus one initial `W`), totaling at most `2 M` calls of cost `T_U + T_ρ`. -/
def rallCircuitCost (T_U T_ρ : ℝ) (M : ℕ) : ℝ :=
  (2 * (M : ℝ)) * (T_U + T_ρ)

/-- The BHMT QAE quantum state for Rall's trace-estimation procedure on block encoding `U` and
purification unitary `U_ρ`. -/
noncomputable def rallQaeState {α μ σ : Type*}
    [Fintype α] [Fintype μ] [Fintype σ] [DecidableEq α] [DecidableEq μ] [DecidableEq σ]
    (U : Matrix (α × σ) (α × σ) ℂ) (U_ρ : Matrix (μ × σ) (μ × σ) ℂ)
    (a₀ : α) (m₀ : μ) (s₀ : σ) (M : ℕ) [NeZero M] :
    EuclideanSpace ℂ (ZMod M × (Bool × (α × (μ × σ)))) :=
  qaeState (hadamardTestUnitary U U_ρ) (false, (a₀, (m₀, s₀))) (fun p ↦ !p.1) M

/-- **Lemma 2** (`\label{lemma: rall}`, `main.tex:130–137`, citing Rall 2020):
Given an exact unitary block encoding `U` of `A` (implying `‖A‖ ≤ 1`), a purification unitary
`U_ρ` preparing `ρ = Tr_μ |Φ⟩⟨Φ|`, and additive accuracy `ε > 0`, running BHMT QAE on the
Hadamard-test unitary with grid size `M = rallGridSize ε = 2 ⌈π / ε⌉` estimates `Re(Tr(A ρ))`
within additive error `ε` with probability at least `8 / π²`, using circuit size
`rallCircuitCost T_U T_ρ M ≤ 4 π (T_U + T_ρ) / ε + 4 (T_U + T_ρ)` (and `≤ (4 π + 4)(T_U + T_ρ)/ε`
for `0 < ε ≤ 1`). -/
theorem lemma_rall {α μ σ : Type*}
    [Fintype α] [Fintype μ] [Fintype σ] [DecidableEq α] [DecidableEq μ] [DecidableEq σ]
    {U : Matrix (α × σ) (α × σ) ℂ} {a₀ : α} {A : Matrix σ σ ℂ}
    (hU : IsBlockEncoding U a₀ A)
    {U_ρ : Matrix (μ × σ) (μ × σ) ℂ} (hU_ρ : U_ρ ∈ Matrix.unitaryGroup (μ × σ) ℂ)
    (m₀ : μ) (s₀ : σ) {ε T_U T_ρ : ℝ} (hε : 0 < ε) (hTU : 0 ≤ T_U) (hTρ : 0 ≤ T_ρ) :
    let M := rallGridSize ε
    have : NeZero M := ⟨Nat.ne_of_gt (rallGridSize_pos hε)⟩
    let ρ := Cslib.Quantum.partialTraceLeft
      (Cslib.Quantum.pureState (U_ρ.toEuclideanLin (Cslib.Quantum.ket (m₀, s₀))))
    (8 : ℝ) / Real.pi ^ 2 ≤
      Cslib.Quantum.measureProb (rallQaeState U U_ρ a₀ m₀ s₀ M)
        (Finset.univ.filter fun p ↦ |rallEstimate M p.1 - (A * ρ).trace.re| ≤ ε) ∧
    rallCircuitCost T_U T_ρ M ≤ 4 * Real.pi * ((T_U + T_ρ) / ε) + 4 * (T_U + T_ρ) := by
  intro M hNeZ ρ
  have hm_pos : 0 < Nat.ceil (Real.pi / ε) := Nat.ceil_pos.mpr (div_pos Real.pi_pos hε)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (rallGridSize_pos hε)
  have hW_unit : hadamardTestUnitary U U_ρ ∈ Matrix.unitaryGroup _ ℂ :=
    hadamardTestUnitary_mem_unitaryGroup hU.unitary hU_ρ
  have hprob := qae_success_prob_ge hW_unit (false, (a₀, (m₀, s₀))) (fun p ↦ !p.1) hm_pos
  have hfilt_eq : (Finset.univ.filter fun p : Bool × (α × (μ × σ)) ↦ (!p.1) = true) =
      (Finset.univ.filter fun p : Bool × (α × (μ × σ)) ↦ p.1 = false) := by
    ext p; cases p.1 <;> simp
  have hhad := hadamardTest_prob_false hU hU_ρ m₀ s₀
  refine ⟨?_, ?_⟩
  · unfold rallQaeState
    change (8 : ℝ) / Real.pi ^ 2 ≤
      Cslib.Quantum.measureProb
        (qaeState (hadamardTestUnitary U U_ρ) (false, (a₀, (m₀, s₀))) (fun p ↦ !p.1) M)
        (Finset.univ.filter fun p ↦
          |qaeEstimate M p.1 -
            Cslib.Quantum.measureProb
              ((hadamardTestUnitary U U_ρ).toEuclideanLin
                (Cslib.Quantum.ket (false, (a₀, (m₀, s₀)))))
              (Finset.univ.filter fun q ↦ (!q.1) = true)| ≤
            Real.pi / (M : ℝ)) at hprob
    refine hprob.trans (Cslib.Quantum.measureProb_mono _ ?_)
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hinner : |qaeEstimate M p.1 - (1 + (A * ρ).trace.re) / 2| ≤ Real.pi / (M : ℝ) := by
      simpa only [hfilt_eq, hhad] using hp.2
    have h2pi_le : 2 * Real.pi / (M : ℝ) ≤ ε := by
      have hceil_ge : Real.pi / ε ≤ (Nat.ceil (Real.pi / ε) : ℝ) := Nat.le_ceil _
      have hM_ge : 2 * (Real.pi / ε) ≤ (M : ℝ) := by
        simp only [M, rallGridSize, Nat.cast_mul, Nat.cast_ofNat]
        linarith
      rw [div_le_iff₀ hM_pos]
      have hmul := (div_le_iff₀ hε).mp (show Real.pi / ε ≤ (M : ℝ) / 2 by linarith)
      linarith
    have hdiff : rallEstimate M p.1 - (A * ρ).trace.re =
        2 * (qaeEstimate M p.1 - (1 + (A * ρ).trace.re) / 2) := by
      unfold rallEstimate; ring
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |qaeEstimate M p.1 - (1 + (A * ρ).trace.re) / 2|
        ≤ 2 * (Real.pi / (M : ℝ)) := by gcongr
      _ = 2 * Real.pi / (M : ℝ) := by ring
      _ ≤ ε := h2pi_le
  · unfold rallCircuitCost
    have hceil_lt : (Nat.ceil (Real.pi / ε) : ℝ) < Real.pi / ε + 1 :=
      Nat.ceil_lt_add_one (le_of_lt (div_pos Real.pi_pos hε))
    have hM_le : (M : ℝ) ≤ 2 * (Real.pi / ε) + 2 := by
      simp only [M, rallGridSize, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    have hTnn : 0 ≤ T_U + T_ρ := add_nonneg hTU hTρ
    calc 2 * (M : ℝ) * (T_U + T_ρ)
        ≤ 2 * (2 * (Real.pi / ε) + 2) * (T_U + T_ρ) := by gcongr
      _ = 4 * Real.pi * ((T_U + T_ρ) / ε) + 4 * (T_U + T_ρ) := by ring

/-- Hermitian specialization of **Lemma 2**: when `A` is Hermitian,
`Tr(A ρ)` is real and the same BHMT QAE estimator achieves complex norm error
`‖(rallEstimate M p.1 : ℂ) - (A * ρ).trace‖ ≤ ε` with probability at least `8 / π²` and
complexity `≤ (4 π + 4) (T_U + T_ρ) / ε` for `0 < ε ≤ 1`. -/
theorem lemma_rall_hermitian {α μ σ : Type*}
    [Fintype α] [Fintype μ] [Fintype σ] [DecidableEq α] [DecidableEq μ] [DecidableEq σ]
    {U : Matrix (α × σ) (α × σ) ℂ} {a₀ : α} {A : Matrix σ σ ℂ}
    (hU : IsBlockEncoding U a₀ A) (hA : A.IsHermitian)
    {U_ρ : Matrix (μ × σ) (μ × σ) ℂ} (hU_ρ : U_ρ ∈ Matrix.unitaryGroup (μ × σ) ℂ)
    (m₀ : μ) (s₀ : σ) {ε T_U T_ρ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hTU : 0 ≤ T_U) (hTρ : 0 ≤ T_ρ) :
    let M := rallGridSize ε
    have : NeZero M := ⟨Nat.ne_of_gt (rallGridSize_pos hε)⟩
    let ρ := Cslib.Quantum.partialTraceLeft
      (Cslib.Quantum.pureState (U_ρ.toEuclideanLin (Cslib.Quantum.ket (m₀, s₀))))
    (8 : ℝ) / Real.pi ^ 2 ≤
      Cslib.Quantum.measureProb (rallQaeState U U_ρ a₀ m₀ s₀ M)
        (Finset.univ.filter fun p ↦ ‖(rallEstimate M p.1 : ℂ) - (A * ρ).trace‖ ≤ ε) ∧
    rallCircuitCost T_U T_ρ M ≤ (4 * Real.pi + 4) * ((T_U + T_ρ) / ε) := by
  intro M hNeZ ρ
  have ⟨hprob, hcost⟩ := lemma_rall hU hU_ρ m₀ s₀ hε hTU hTρ
  have hρ_herm : ρ.IsHermitian :=
    (Cslib.Quantum.posSemidef_partialTraceLeft (Cslib.Quantum.posSemidef_pureState _)).isHermitian
  have him : (A * ρ).trace.im = 0 := trace_mul_im_eq_zero_of_isHermitian hA hρ_herm
  have hreal : (A * ρ).trace = ((A * ρ).trace.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  refine ⟨?_, ?_⟩
  · refine hprob.trans (Cslib.Quantum.measureProb_mono _ ?_)
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hreal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hp.2
  · have hTnn : 0 ≤ T_U + T_ρ := add_nonneg hTU hTρ
    have hdiv : T_U + T_ρ ≤ (T_U + T_ρ) / ε := by
      rw [le_div_iff₀ hε]
      nlinarith
    linarith

end Papers.arxiv_2403_04686
