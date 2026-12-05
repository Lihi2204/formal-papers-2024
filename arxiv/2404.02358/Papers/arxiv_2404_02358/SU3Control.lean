module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elija Perrier, Christopher S. Jackson,
   "Solving the $KP$ problem with the Global Cartan Decomposition", arXiv:2404.02358 (v1),
   https://arxiv.org/abs/2404.02358v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2404_02358.ConstantThetaControl
public import Papers.arxiv_2404_02358.SU3BasisAndTable

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# $SU(3)$ Cartan Decompositions, Optimal Targets, and Hadamard Gate Synthesis

Formalizes Section 3.2 (including 3.2.1 and 3.2.2) of `arXiv:2404.02358v1`
(`main.tex`): cube-idempotent matrix exponentials
(`exp_smul_I_of_cube_eq_self`, `exp_two_pi_smul_I_of_cube_eq_self`), the $A\mathrm{III}(3,1)$
decomposition `(su3K, su3P)`, adjoint trigonometry and general $SU(3)$ targets
(`su3_general_target_and_norm`), non-vacuity of `ConstantThetaOptimalityConjecture` at $n = 3$,
and the D'Alessandro--Albertini decomposition `(su3DalK, su3DalP)` with constant-$\Theta$
Hadamard synthesis (`su3_hadamard_constTheta_spec`, `su3_hadamard_dal_realizes_cost`).

## Main declarations

* `Papers.arxiv_2404_02358.exp_smul_I_of_cube_eq_self`, `exp_I_smul_of_cube_eq_self`,
  `exp_two_pi_smul_I_of_cube_eq_self`
* `Papers.arxiv_2404_02358.su3CartanS`, `su3K`, `su3P`, `su3_isSymmetricDecomposition`,
  `su3_bracketSpan_eq_top`, `su3_kak_cartanProj`, `su3_commutant_m_iff`
* `Papers.arxiv_2404_02358.su3_general_target_and_norm`,
  `nonvacuous_constantThetaOptimalityConjecture_su3`
* `Papers.arxiv_2404_02358.su3DalK`, `su3DalP`, `su3Dal_isSymmetricDecomposition`,
  `su3Dal_bracketSpan_eq_top`, `hadamardGateSU3`, `dal_hamiltonian_conj`,
  `su3_hadamard_constTheta_spec`, `su3_hadamard_dal_realizes_cost`

## Source correspondence

Formalizes `main.tex` lines 805–868 and 1154–1432.

## Formalization Notes

* `L1162`, `L1168`, `L1218`: `cos(ad_Θ)` on `H_III^{⊥''}` couples `H_III` and `H_III^⊥`.
* `L1290`: `hadamardGateSU3 = exp (I * (π / 4) • λ₆)` (printed with `-iπ/4`).
* `L1429`: `exp (t A) P exp (-t A) = cos(ωt) iλ₁ - sin(ωt) iλ₅` (printed `±iλ₆`).
-/

public section

open Complex NormedSpace Topology
open scoped Matrix BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02358

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma fin3_cases {P : Fin 3 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

private lemma sqrt3_ne_zero_C' : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (by positivity)

private lemma rsmul_mat (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ) : r • A = (r : ℂ) • A := by
  ext i j; simp [Complex.real_smul]

private lemma mem_span_four {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (v₀ v₁ v₂ v₃ x : M) :
    x ∈ Submodule.span R {v₀, v₁, v₂, v₃} ↔
      ∃ c₀ c₁ c₂ c₃ : R, c₀ • v₀ + c₁ • v₁ + c₂ • v₂ + c₃ • v₃ = x := by
  simp only [Submodule.mem_span_insert, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c₀, z₀, ⟨c₁, z₁, ⟨c₂, z₂, ⟨c₃, hc₃⟩, hc₂⟩, hc₁⟩, hc₀⟩ ↦
    ⟨c₀, c₁, c₂, c₃, ?_⟩, fun ⟨c₀, c₁, c₂, c₃, h⟩ ↦ ?_⟩
  · subst hc₃; subst hc₂; subst hc₁; subst hc₀; abel
  · refine ⟨c₀, c₁ • v₁ + (c₂ • v₂ + c₃ • v₃),
      ⟨c₁, c₂ • v₂ + c₃ • v₃, ⟨c₂, c₃ • v₃, ⟨c₃, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rw [← h]; abel

private lemma su_incl_mem_iff {L : LieSubalgebra ℝ (LieAlgebra.Unitary.su (Fin 3))}
    {X : Matrix (Fin 3) (Fin 3) ℂ} :
    X ∈ L.map (LieAlgebra.Unitary.su (Fin 3)).incl ↔
      ∃ hX : X ∈ LieAlgebra.Unitary.su (Fin 3),
        (⟨X, hX⟩ : LieAlgebra.Unitary.su (Fin 3)) ∈ L := by
  rw [LieSubalgebra.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨hyx ▸ y.2, by rcases y with ⟨y, _⟩; subst hyx; exact hy⟩,
    fun ⟨hX, hx⟩ ↦ ⟨⟨X, hX⟩, hx, rfl⟩⟩

private lemma submod_incl_mem_iff {P : Submodule ℝ (LieAlgebra.Unitary.su (Fin 3))}
    {X : Matrix (Fin 3) (Fin 3) ℂ} :
    X ∈ P.map (LieAlgebra.Unitary.su (Fin 3)).incl.toLinearMap ↔
      ∃ hX : X ∈ LieAlgebra.Unitary.su (Fin 3),
        (⟨X, hX⟩ : LieAlgebra.Unitary.su (Fin 3)) ∈ P := by
  rw [Submodule.mem_map]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨hyx ▸ y.2, by rcases y with ⟨y, _⟩; subst hyx; exact hy⟩,
    fun ⟨hX, hx⟩ ↦ ⟨⟨X, hX⟩, hx, rfl⟩⟩

private lemma diag_pm1_sq {d : Fin 3 → ℂ} (hd : ∀ i, d i = 1 ∨ d i = -1) :
    Matrix.diagonal d * Matrix.diagonal d = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases h : i = j
  · subst h; rcases hd i with hi | hi <;> simp [hi]
  · simp [h]

private lemma diag_pm1_conj {d : Fin 3 → ℂ} (hd : ∀ i, d i = 1 ∨ d i = -1) :
    (Matrix.diagonal d)ᴴ = Matrix.diagonal d := by
  rw [Matrix.diagonal_conjTranspose]; congr 1; ext i
  rcases hd i with hi | hi <;> simp [hi]

private lemma diag_pm1_fixed_iff {d : Fin 3 → ℂ} (hd : ∀ i, d i = 1 ∨ d i = -1)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.diagonal d * M * (Matrix.diagonal d)ᴴ = M ↔ ∀ i j, d i ≠ d j → M i j = 0 := by
  rw [diag_pm1_conj hd]
  refine ⟨fun h i j hne ↦ ?_, fun h ↦ ?_⟩
  · have e := congrFun (congrFun h i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at e
    rcases hd i with hi | hi <;> rcases hd j with hj | hj
    · exact absurd (hi.trans hj.symm) hne
    · rw [hi, hj, one_mul, mul_neg_one] at e; exact CharZero.eq_neg_self_iff.mp e.symm
    · rw [hi, hj, neg_one_mul, mul_one] at e; exact CharZero.eq_neg_self_iff.mp e.symm
    · exact absurd (hi.trans hj.symm) hne
  · ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : d i = d j
    · rcases hd i with hi | hi <;> rw [← hij, hi] <;> ring
    · rw [h i j hij, mul_zero, zero_mul]

private lemma diag_pm1_anti_iff {d : Fin 3 → ℂ} (hd : ∀ i, d i = 1 ∨ d i = -1)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.diagonal d * M * (Matrix.diagonal d)ᴴ = -M ↔ ∀ i j, d i = d j → M i j = 0 := by
  rw [diag_pm1_conj hd]
  refine ⟨fun h i j heq ↦ ?_, fun h ↦ ?_⟩
  · have e := congrFun (congrFun h i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply] at e
    rcases hd i with hi | hi <;> rw [← heq, hi] at e
    · rw [one_mul, mul_one] at e; exact CharZero.eq_neg_self_iff.mp e
    · rw [neg_one_mul, mul_neg_one, neg_neg] at e; exact CharZero.eq_neg_self_iff.mp e
  · ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply]
    by_cases hij : d i = d j
    · rw [h i j hij, mul_zero, zero_mul, neg_zero]
    · rcases hd i with hi | hi <;> rcases hd j with hj | hj
      · exact absurd (hi.trans hj.symm) hij
      · rw [hi, hj]; ring
      · rw [hi, hj]; ring
      · exact absurd (hi.trans hj.symm) hij

private noncomputable def conjInvolution (S : Matrix (Fin 3) (Fin 3) ℂ)
    (hSu : S ∈ Matrix.unitaryGroup (Fin 3) ℂ) (hSsq : S * S = 1) (hSH : Sᴴ = S) :
    LieAlgebra.Unitary.su (Fin 3) ≃ₗ⁅ℝ⁆ LieAlgebra.Unitary.su (Fin 3) where
  toFun X := ⟨S * (X : Matrix (Fin 3) (Fin 3) ℂ) * Sᴴ, Matrix.unitary_conj_mem_su ⟨S, hSu⟩ X.2⟩
  invFun X := ⟨S * (X : Matrix (Fin 3) (Fin 3) ℂ) * Sᴴ, Matrix.unitary_conj_mem_su ⟨S, hSu⟩ X.2⟩
  left_inv X := Subtype.ext <| by
    change S * (S * (X : Matrix (Fin 3) (Fin 3) ℂ) * Sᴴ) * Sᴴ = X
    rw [hSH, ← mul_assoc S, ← mul_assoc S S, hSsq, one_mul, mul_assoc, hSsq, mul_one]
  right_inv X := Subtype.ext <| by
    change S * (S * (X : Matrix (Fin 3) (Fin 3) ℂ) * Sᴴ) * Sᴴ = X
    rw [hSH, ← mul_assoc S, ← mul_assoc S S, hSsq, one_mul, mul_assoc, hSsq, mul_one]
  map_add' _ _ := Subtype.ext <| by simp [mul_add, add_mul]
  map_smul' _ _ := Subtype.ext <| by simp
  map_lie' {X Y} := Subtype.ext <| by
    change S * ((X : Matrix (Fin 3) (Fin 3) ℂ) * Y - Y * X) * Sᴴ =
      (S * X * Sᴴ) * (S * Y * Sᴴ) - (S * Y * Sᴴ) * (S * X * Sᴴ)
    rw [hSH]
    calc S * ((X : Matrix (Fin 3) (Fin 3) ℂ) * Y - Y * X) * S
        = S * (X * (S * S) * Y - Y * (S * S) * X) * S := by rw [hSsq, mul_one, mul_one]
      _ = (S * X * S) * (S * Y * S) - (S * Y * S) * (S * X * S) := by noncomm_ring

/-- Skew-Hermitian Gell-Mann basis generators `-iλ_k ∈ su(3)` (`k : Fin 8`). -/
noncomputable def negILam (k : Fin 8) : LieAlgebra.Unitary.su (Fin 3) :=
  ⟨(-I) • su3Lam k, neg_I_smul_su3Lam_mem_su k⟩

/-- Definitional unfolding of `negILam`. -/
theorem negILam_def (k : Fin 8) :
    negILam k = ⟨(-I) • su3Lam k, neg_I_smul_su3Lam_mem_su k⟩ := by rfl

@[simp]
theorem coe_negILam (k : Fin 8) :
    (negILam k : Matrix (Fin 3) (Fin 3) ℂ) = (-I) • su3Lam k := by rfl

private noncomputable def su3Comb (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ) :
    LieAlgebra.Unitary.su (Fin 3) :=
  c₀ • negILam 0 + c₁ • negILam 1 + c₂ • negILam 2 + c₃ • negILam 3 +
  c₄ • negILam 4 + c₅ • negILam 5 + c₆ • negILam 6 + c₇ • negILam 7

private lemma su3Comb_entry (c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ) (i j : Fin 3) :
    (su3Comb c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : Matrix (Fin 3) (Fin 3) ℂ) i j =
      if i = 0 then
        if j = 0 then -(((c₂ : ℂ) + (c₇ : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * I)
        else if j = 1 then -(c₁ : ℂ) - (c₀ : ℂ) * I else -(c₄ : ℂ) - (c₃ : ℂ) * I
      else if i = 1 then
        if j = 0 then (c₁ : ℂ) - (c₀ : ℂ) * I
        else if j = 1 then ((c₂ : ℂ) - (c₇ : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * I
        else -(c₆ : ℂ) - (c₅ : ℂ) * I
      else
        if j = 0 then (c₄ : ℂ) - (c₃ : ℂ) * I
        else if j = 1 then (c₆ : ℂ) - (c₅ : ℂ) * I
        else (2 * (c₇ : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) * I := by
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [su3Comb, AddMemClass.coe_add, SetLike.val_smul, coe_negILam, Complex.real_smul,
      Complex.I_mul_I] <;>
    ring

private lemma su3_eq_comb_mat (M : Matrix (Fin 3) (Fin 3) ℂ)
    (hre : ∀ i : Fin 3, (M i i).re = 0)
    (htr : M 0 0 + M 1 1 + M 2 2 = 0)
    (hskew : ∀ i j : Fin 3, M j i = -star (M i j)) :
    M = (su3Comb (-(M 0 1).im) (-(M 0 1).re) (((M 1 1).im - (M 0 0).im) / 2)
      (-(M 0 2).im) (-(M 0 2).re) (-(M 1 2).im) (-(M 1 2).re)
      (-(Real.sqrt 3 * ((M 0 0).im + (M 1 1).im) / 2)) : Matrix (Fin 3) (Fin 3) ℂ) := by
  have him2 : (M 2 2).im = -((M 0 0).im + (M 1 1).im) := by
    have h := congrArg Complex.im htr; simp at h; linarith
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i j; rw [su3Comb_entry]
  induction i using fin3_cases <;> induction j using fin3_cases
  · apply Complex.ext <;> simp [hre 0]; ring_nf; rw [hsq]; ring
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp
  · rw [hskew 0 1]; apply Complex.ext <;> simp
  · apply Complex.ext <;> simp [hre 1]; ring_nf; rw [hsq]; ring
  · apply Complex.ext <;> simp
  · rw [hskew 0 2]; apply Complex.ext <;> simp
  · rw [hskew 1 2]; apply Complex.ext <;> simp
  · apply Complex.ext <;> simp [hre 2, him2]; ring_nf; rw [hsq]; ring

private lemma su3_eq_comb (X : LieAlgebra.Unitary.su (Fin 3)) :
    let M : Matrix (Fin 3) (Fin 3) ℂ := (X : Matrix (Fin 3) (Fin 3) ℂ)
    X = su3Comb (-(M 0 1).im) (-(M 0 1).re) (((M 1 1).im - (M 0 0).im) / 2)
      (-(M 0 2).im) (-(M 0 2).re) (-(M 1 2).im) (-(M 1 2).re)
      (-(Real.sqrt 3 * ((M 0 0).im + (M 1 1).im) / 2)) :=
  Subtype.ext <| su3_eq_comb_mat (X : Matrix (Fin 3) (Fin 3) ℂ)
    (LieAlgebra.Unitary.diag_re_eq_zero_of_mem_u (LieAlgebra.Unitary.su_le_u _ X.2))
    (by simpa [Matrix.trace, Fin.sum_univ_three, add_assoc] using
      LieAlgebra.Unitary.trace_eq_zero_of_mem_su X.2)
    (fun i j ↦ neg_eq_iff_eq_neg.mp
      ((LieAlgebra.Unitary.mem_u_iff_entry.mp (LieAlgebra.Unitary.su_le_u _ X.2)) j i).symm)

/-! ### 1. Rodrigues Exponential Formula for `M ^ 3 = M` -/

section CubeIdempotentExp

/-- For any `M` in a complete normed complex algebra satisfying `M ^ 3 = M`,
`exp (θ • (I • M)) = 1 + (cos θ - 1) • M ^ 2 + (I * sin θ) • M`. -/
theorem exp_smul_I_of_cube_eq_self {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {M : R} (hM : M ^ 3 = M) (θ : ℝ) :
    exp (θ • (I • M)) =
      1 + ((Real.cos θ : ℂ) - 1) • M ^ 2 + (I * (Real.sin θ : ℂ)) • M := by
  let _ : NormedAlgebra ℚ R := TauCeti.normedAlgebraRatOfReal
  let g : ℝ → R := fun s ↦ 1 + ((Real.cos s : ℂ) - 1) • M ^ 2 + (I * (Real.sin s : ℂ)) • M
  have hg : ∀ s : ℝ,
      HasDerivAt g ((-(Real.sin s : ℂ)) • M ^ 2 + (I * (Real.cos s : ℂ)) • M) s := fun s ↦ by
    have hc : HasDerivAt (fun u : ℝ ↦ ((Real.cos u : ℂ) - 1)) ((-Real.sin s : ℝ) : ℂ) s := by
      simpa using ((Real.hasDerivAt_cos s).ofReal_comp).sub_const (1 : ℂ)
    have hs : HasDerivAt (fun u : ℝ ↦ I * (Real.sin u : ℂ)) (I * ((Real.cos s : ℝ) : ℂ)) s := by
      simpa using ((Real.hasDerivAt_sin s).ofReal_comp).const_mul I
    refine (((hasDerivAt_const s (1 : R)).add (hc.smul_const (M ^ 2))).add
      (hs.smul_const M)).congr_deriv ?_
    simp only [Complex.ofReal_neg, zero_add]
  have hmul : ∀ s : ℝ,
      (-(Real.sin s : ℂ)) • M ^ 2 + (I * (Real.cos s : ℂ)) • M = (I • M) * g s := fun s ↦ by
    dsimp only [g]; simp only [mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hM2 : M * M ^ 2 = M := by rw [← pow_succ', hM]
    have hI2 : I * (Real.sin s : ℂ) * I = -(Real.sin s : ℂ) := by
      linear_combination (Real.sin s : ℂ) * Complex.I_sq
    rw [hM2, ← pow_two M, hI2]; module
  let f : ℝ → R := fun s ↦ exp ((-s) • (I • M)) * g s
  have hf : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ exp ((-u) • (I • M)))
        (exp ((-s) • (I • M)) * (-(I • M))) s := by
      refine hasDerivAt_exp_of_commute ?_ ((Commute.refl (I • M)).smul_left (-s) |>.neg_right)
      simpa using (hasDerivAt_id s).neg.smul_const (I • M)
    refine (hexp.mul (hg s)).congr_deriv ?_; rw [hmul s]; noncomm_ring
  have hfθ : exp ((-θ) • (I • M)) * g θ = 1 :=
    (is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) θ 0).trans
      (by simp [f, g, NormedSpace.exp_zero])
  have hinv : exp (θ • (I • M)) * exp ((-θ) • (I • M)) = 1 := by
    rw [← exp_add_of_commute ((Commute.refl (I • M)).smul_left θ |>.smul_right (-θ)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  calc exp (θ • (I • M)) = exp (θ • (I • M)) * (exp ((-θ) • (I • M)) * g θ) := by rw [hfθ, mul_one]
    _ = g θ := by rw [← mul_assoc, hinv, one_mul]

/-- Complex-scalar variant of `exp_smul_I_of_cube_eq_self`. -/
theorem exp_I_smul_of_cube_eq_self {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {M : R} (hM : M ^ 3 = M) (θ : ℝ) :
    exp ((I * (θ : ℂ)) • M) =
      1 + ((Real.cos θ : ℂ) - 1) • M ^ 2 + (I * (Real.sin θ : ℂ)) • M := by
  rw [show (I * (θ : ℂ)) • M = θ • (I • M) by rw [mul_comm, ← smul_smul, Complex.coe_smul],
    exp_smul_I_of_cube_eq_self hM θ]

/-- Periodicity `exp ((2 * π) • (I • M)) = 1` whenever `M ^ 3 = M`. -/
theorem exp_two_pi_smul_I_of_cube_eq_self {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {M : R} (hM : M ^ 3 = M) : exp ((2 * Real.pi) • (I • M)) = 1 := by
  rw [exp_smul_I_of_cube_eq_self hM (2 * Real.pi), Real.cos_two_pi, Real.sin_two_pi]; simp

/-- Cube idempotence `su3HIIIPerp ^ 3 = su3HIIIPerp`. -/
theorem su3HIIIPerp_cube_eq_self : su3HIIIPerp ^ 3 = su3HIIIPerp := by
  rw [su3HIIIPerp_eq_diagonal]
  ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

/-- Periodicity `exp ((2 * π) • (I • su3Lam k)) = 1` for every `k ≠ 7` (`λ₁ .. λ₇`). -/
theorem exp_two_pi_smul_I_su3Lam {k : Fin 8} (hk : k ≠ 7) :
    exp ((2 * Real.pi) • (I • su3Lam k)) = 1 :=
  exp_two_pi_smul_I_of_cube_eq_self (su3Lam_cube_eq_self hk)

/-- Periodicity `exp ((±2 * π) • (I • su3HIIIPerp)) = 1`. -/
theorem exp_two_pi_smul_I_su3HIIIPerp :
    exp ((2 * Real.pi) • (I • su3HIIIPerp)) = 1 ∧
    exp ((-2 * Real.pi) • (I • su3HIIIPerp)) = 1 := by
  refine ⟨exp_two_pi_smul_I_of_cube_eq_self su3HIIIPerp_cube_eq_self, ?_⟩
  rw [exp_smul_I_of_cube_eq_self su3HIIIPerp_cube_eq_self (-2 * Real.pi),
    show (-2 * Real.pi : ℝ) = -(2 * Real.pi) by ring, Real.cos_neg, Real.sin_neg,
    Real.cos_two_pi, Real.sin_two_pi]; simp

end CubeIdempotentExp

/-! ### 2. AIII(3,1) Symmetric Decomposition `(su3K, su3P)` (L806–L839) -/

section AIII31Decomposition

private lemma su3Cartan_d_pm1 : ∀ i : Fin 3, (![1, 1, -1] : Fin 3 → ℂ) i = 1 ∨
    (![1, 1, -1] : Fin 3 → ℂ) i = -1
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inl rfl | ⟨2, _⟩ => Or.inr rfl

/-- Cartan conjugation matrix $S = \mathrm{diag}(1, 1, -1)$ for $SU(3)/S(U(1) \times U(2))$. -/
noncomputable def su3CartanS : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, -1]
theorem su3CartanS_def : su3CartanS = Matrix.diagonal ![1, 1, -1] := by rfl

@[simp]
theorem su3CartanS_apply (i j : Fin 3) :
    su3CartanS i j = if i = j then (if i = 2 then -1 else 1) else 0 := by
  by_cases h : i = j
  · subst h; induction i using fin3_cases <;> simp [su3CartanS_def]
  · simp [su3CartanS_def, Matrix.diagonal_apply_ne, h]

/-- Involution property `su3CartanS * su3CartanS = 1`. -/
theorem su3CartanS_sq : su3CartanS * su3CartanS = 1 := diag_pm1_sq su3Cartan_d_pm1

@[simp]
theorem su3CartanS_conjTranspose : su3CartanSᴴ = su3CartanS := diag_pm1_conj su3Cartan_d_pm1

/-- `su3CartanS` belongs to `Matrix.unitaryGroup (Fin 3) ℂ`. -/
theorem su3CartanS_mem_unitaryGroup : su3CartanS ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    su3CartanS_conjTranspose, su3CartanS_sq]

/-- `su3CartanS` packaged as a matrix unit for `matrixCartanChi`. -/
noncomputable def su3CartanSUnit : (Matrix (Fin 3) (Fin 3) ℂ)ˣ :=
  Unitary.toUnits ⟨su3CartanS, su3CartanS_mem_unitaryGroup⟩
theorem su3CartanSUnit_def :
    su3CartanSUnit = Unitary.toUnits ⟨su3CartanS, su3CartanS_mem_unitaryGroup⟩ := by rfl

@[simp]
theorem coe_su3CartanSUnit : (su3CartanSUnit : Matrix (Fin 3) (Fin 3) ℂ) = su3CartanS := by rfl

theorem coe_su3CartanSUnit_inv :
    ((su3CartanSUnit⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ) =
      su3CartanS := by
  rw [su3CartanSUnit_def, ← map_inv, Unitary.val_toUnits_apply, ← Unitary.star_eq_inv,
    Unitary.coe_star, Matrix.star_eq_conjTranspose, su3CartanS_conjTranspose]

/-- Involutive Lie automorphism `X ↦ su3CartanS * X * su3CartanSᴴ` on `su (Fin 3)`. -/
noncomputable def su3CartanInvolution :
    LieAlgebra.Unitary.su (Fin 3) ≃ₗ⁅ℝ⁆ LieAlgebra.Unitary.su (Fin 3) :=
  conjInvolution su3CartanS su3CartanS_mem_unitaryGroup su3CartanS_sq su3CartanS_conjTranspose

theorem su3CartanInvolution_def (X : LieAlgebra.Unitary.su (Fin 3)) :
    (su3CartanInvolution X : Matrix (Fin 3) (Fin 3) ℂ) =
      su3CartanS * (X : Matrix (Fin 3) (Fin 3) ℂ) * su3CartanSᴴ := by rfl

@[simp]
theorem coe_su3CartanInvolution_apply (X : LieAlgebra.Unitary.su (Fin 3)) :
    (su3CartanInvolution X : Matrix (Fin 3) (Fin 3) ℂ) =
      su3CartanS * (X : Matrix (Fin 3) (Fin 3) ℂ) * su3CartanSᴴ := by rfl

/-- `su3CartanInvolution` is involutive. -/
theorem su3CartanInvolution_isInvolutive : su3CartanInvolution.IsInvolutive :=
  fun X ↦ su3CartanInvolution.left_inv X

/-- Vertical Cartan subalgebra $\mathfrak{k} \le \mathfrak{su}(3)$ for $A\mathrm{III}(3,1)$
(`L807`, `L826`). -/
noncomputable def su3K : LieSubalgebra ℝ (LieAlgebra.Unitary.su (Fin 3)) :=
  su3CartanInvolution.toLieHom.fixedSubalgebra

/-- Horizontal Cartan subspace $\mathfrak{p} \le \mathfrak{su}(3)$ for $A\mathrm{III}(3,1)$
(`L808`, `L827`). -/
noncomputable def su3P : Submodule ℝ (LieAlgebra.Unitary.su (Fin 3)) :=
  su3CartanInvolution.antiFixedSubmodule

/-- Embedded matrix Lie subalgebra of `su3K` inside `Matrix (Fin 3) (Fin 3) ℂ`. -/
noncomputable def su3K_mat : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) :=
  su3K.map (LieAlgebra.Unitary.su (Fin 3)).incl

/-- Embedded matrix submodule of `su3P` inside `Matrix (Fin 3) (Fin 3) ℂ`. -/
noncomputable def su3P_mat : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ) :=
  su3P.map (LieAlgebra.Unitary.su (Fin 3)).incl.toLinearMap

theorem su3K_def : su3K = su3CartanInvolution.toLieHom.fixedSubalgebra := by rfl
theorem su3P_def : su3P = su3CartanInvolution.antiFixedSubmodule := by rfl
theorem su3K_mat_def : su3K_mat = su3K.map (LieAlgebra.Unitary.su (Fin 3)).incl := by rfl
theorem su3P_mat_def :
    su3P_mat = su3P.map (LieAlgebra.Unitary.su (Fin 3)).incl.toLinearMap := by rfl

/-- `(su3K, su3P)` is a symmetric decomposition of `LieAlgebra.Unitary.su (Fin 3)` (`L800`). -/
theorem su3_isSymmetricDecomposition : LieAlgebra.IsSymmetricDecomposition su3K su3P :=
  su3CartanInvolution_isInvolutive.isSymmetricDecomposition (isUnit_iff_ne_zero.mpr two_ne_zero)

/-- Entrywise characterization of `su3K`. -/
theorem mem_su3K_iff_entries {X : LieAlgebra.Unitary.su (Fin 3)} :
    X ∈ su3K ↔
      (X : Matrix (Fin 3) (Fin 3) ℂ) 0 2 = 0 ∧ (X : Matrix (Fin 3) (Fin 3) ℂ) 1 2 = 0 ∧
      (X : Matrix (Fin 3) (Fin 3) ℂ) 2 0 = 0 ∧ (X : Matrix (Fin 3) (Fin 3) ℂ) 2 1 = 0 := by
  rw [su3K_def, LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom, Subtype.ext_iff,
    coe_su3CartanInvolution_apply, su3CartanS_def, diag_pm1_fixed_iff su3Cartan_d_pm1]
  refine ⟨fun h ↦ ⟨h 0 2 (by norm_num), h 1 2 (by norm_num),
    h 2 0 (by norm_num), h 2 1 (by norm_num)⟩, fun ⟨h02, h12, h20, h21⟩ i j hij ↦ ?_⟩
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- Entrywise characterization of `su3P`. -/
theorem mem_su3P_iff_entries {X : LieAlgebra.Unitary.su (Fin 3)} :
    X ∈ su3P ↔
      (X : Matrix (Fin 3) (Fin 3) ℂ) 0 0 = 0 ∧ (X : Matrix (Fin 3) (Fin 3) ℂ) 0 1 = 0 ∧
      (X : Matrix (Fin 3) (Fin 3) ℂ) 1 0 = 0 ∧ (X : Matrix (Fin 3) (Fin 3) ℂ) 1 1 = 0 ∧
      (X : Matrix (Fin 3) (Fin 3) ℂ) 2 2 = 0 := by
  rw [su3P_def, LieEquiv.mem_antiFixedSubmodule_iff, Subtype.ext_iff,
    coe_su3CartanInvolution_apply, su3CartanS_def, NegMemClass.coe_neg,
    diag_pm1_anti_iff su3Cartan_d_pm1]
  refine ⟨fun h ↦ ⟨h 0 0 rfl, h 0 1 (by norm_num), h 1 0 (by norm_num), h 1 1 rfl, h 2 2 rfl⟩,
    fun ⟨h00, h01, h10, h11, h22⟩ i j heq ↦ ?_⟩
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
    norm_num at heq

/-- Gell-Mann spanning characterization of `su3K` (`L807`). -/
theorem su3K_eq_span_lam :
    su3K.toSubmodule = Submodule.span ℝ
      {negILam 0, negILam 1, negILam 2, negILam 7} := by
  ext X; rw [LieSubalgebra.mem_toSubmodule, mem_su3K_iff_entries, mem_span_four]
  refine ⟨fun ⟨h02, h12, _, _⟩ ↦ ?_, fun ⟨_, _, _, _, h⟩ ↦ h ▸ ⟨?_, ?_, ?_, ?_⟩⟩
  · have hx := su3_eq_comb X; dsimp only at hx; rw [h02, h12] at hx
    simp only [Complex.zero_im, Complex.zero_re, neg_zero, zero_smul, add_zero, su3Comb] at hx
    exact ⟨_, _, _, _, hx.symm⟩
  all_goals simp [coe_negILam, su3Lam_apply]

private lemma neg_I_HIII_comb :
    (-(Real.sqrt 3 / 2 : ℝ)) • (⟨(-I) • su3HIII, neg_I_smul_su3HIII_mem_su⟩ :
        LieAlgebra.Unitary.su (Fin 3)) +
      (1 / 2 : ℝ) • ⟨(-I) • su3HIIIPerp, neg_I_smul_su3HIIIPerp_mem_su⟩ = negILam 2 ∧
    (1 / 2 : ℝ) • (⟨(-I) • su3HIII, neg_I_smul_su3HIII_mem_su⟩ :
        LieAlgebra.Unitary.su (Fin 3)) +
      (Real.sqrt 3 / 2 : ℝ) • ⟨(-I) • su3HIIIPerp, neg_I_smul_su3HIIIPerp_mem_su⟩ = negILam 7 ∧
    (-(Real.sqrt 3 / 2 : ℝ)) • negILam 2 + (1 / 2 : ℝ) • negILam 7 =
      ⟨(-I) • su3HIII, neg_I_smul_su3HIII_mem_su⟩ ∧
    (1 / 2 : ℝ) • negILam 2 + (Real.sqrt 3 / 2 : ℝ) • negILam 7 =
      ⟨(-I) • su3HIIIPerp, neg_I_smul_su3HIIIPerp_mem_su⟩ := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · simp only [AddMemClass.coe_add, SetLike.val_smul, coe_negILam, rsmul_mat]
    rw [su3Lam_two_eq_HIII]; push_cast; module
  · simp only [AddMemClass.coe_add, SetLike.val_smul, coe_negILam, rsmul_mat]
    rw [su3Lam_seven_eq_HIII]; push_cast; module
  · simp only [AddMemClass.coe_add, SetLike.val_smul, coe_negILam, rsmul_mat]
    rw [su3HIII_def]; push_cast; module
  · simp only [AddMemClass.coe_add, SetLike.val_smul, coe_negILam, rsmul_mat]
    rw [su3HIIIPerp_def]; push_cast; module

/-- Adapted $H_{\mathrm{III}}$ / $H_{\mathrm{III}}^\perp$ spanning characterization of `su3K`
(`L826`). -/
theorem su3K_eq_span_HIII :
    su3K.toSubmodule = Submodule.span ℝ
      {negILam 0, negILam 1,
       ⟨(-I) • su3HIII, neg_I_smul_su3HIII_mem_su⟩,
       ⟨(-I) • su3HIIIPerp, neg_I_smul_su3HIIIPerp_mem_su⟩} := by
  rw [su3K_eq_span_lam]
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le] <;> rintro x (rfl | rfl | rfl | rfl)
  · exact Submodule.subset_span (Or.inl rfl)
  · exact Submodule.subset_span (Or.inr (Or.inl rfl))
  · rw [SetLike.mem_coe, mem_span_four]
    exact ⟨0, 0, -(Real.sqrt 3 / 2), 1 / 2, by simpa using neg_I_HIII_comb.1⟩
  · rw [SetLike.mem_coe, mem_span_four]
    exact ⟨0, 0, 1 / 2, Real.sqrt 3 / 2, by simpa using neg_I_HIII_comb.2.1⟩
  · exact Submodule.subset_span (Or.inl rfl)
  · exact Submodule.subset_span (Or.inr (Or.inl rfl))
  · rw [SetLike.mem_coe, mem_span_four]
    exact ⟨0, 0, -(Real.sqrt 3 / 2), 1 / 2, by simpa using neg_I_HIII_comb.2.2.1⟩
  · rw [SetLike.mem_coe, mem_span_four]
    exact ⟨0, 0, 1 / 2, Real.sqrt 3 / 2, by simpa using neg_I_HIII_comb.2.2.2⟩

/-- Gell-Mann spanning characterization of `su3P` (`L808`, `L827`). -/
theorem su3P_eq_span :
    su3P = Submodule.span ℝ {negILam 3, negILam 4, negILam 5, negILam 6} := by
  ext X; rw [mem_su3P_iff_entries, mem_span_four]
  refine ⟨fun ⟨h00, h01, _, h11, _⟩ ↦ ?_, fun ⟨_, _, _, _, h⟩ ↦ h ▸ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have hx := su3_eq_comb X; dsimp only at hx; rw [h00, h01, h11] at hx
    simp only [Complex.zero_im, Complex.zero_re, neg_zero, sub_zero, zero_div, add_zero,
      mul_zero, zero_smul, zero_add, su3Comb] at hx
    exact ⟨_, _, _, _, hx.symm⟩
  all_goals simp [coe_negILam, su3Lam_apply]

/-- `I • su3Lam k ∈ su3K_mat` for `k ∈ {0, 1, 2, 7}`. -/
theorem I_smul_su3Lam_mem_su3K {k : Fin 8} (hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 7) :
    I • su3Lam k ∈ su3K_mat := by
  rw [su3K_mat_def, su_incl_mem_iff]
  refine ⟨I_smul_su3Lam_mem_su k, mem_su3K_iff_entries.mpr ?_⟩
  rcases hk with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [su3Lam_apply]

/-- `I • su3Lam k ∈ su3P_mat` for `k ∈ {3, 4, 5, 6}`. -/
theorem I_smul_su3Lam_mem_su3P {k : Fin 8} (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) :
    I • su3Lam k ∈ su3P_mat := by
  rw [su3P_mat_def, submod_incl_mem_iff]
  refine ⟨I_smul_su3Lam_mem_su k, mem_su3P_iff_entries.mpr ?_⟩
  rcases hk with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [su3Lam_apply]

/-- `I • su3HIII ∈ su3K_mat`. -/
theorem I_smul_su3HIII_mem_su3K : I • su3HIII ∈ su3K_mat := by
  rw [su3K_mat_def, su_incl_mem_iff]
  refine ⟨I_smul_su3HIII_mem_su, mem_su3K_iff_entries.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp [su3HIII_eq_diagonal]

/-- `I • su3HIIIPerp ∈ su3K_mat`. -/
theorem I_smul_su3HIIIPerp_mem_su3K : I • su3HIIIPerp ∈ su3K_mat := by
  rw [su3K_mat_def, su_incl_mem_iff]
  refine ⟨I_smul_su3HIIIPerp_mem_su, mem_su3K_iff_entries.mpr ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp [su3HIIIPerp_eq_diagonal]

private lemma su3HIIIPerpPP_I_smul :
    I • su3HIIIPerpPP =
      (-(Real.sqrt 3 / 2 : ℝ)) • (I • su3HIII) + (-(1 / 2 : ℝ)) • (I • su3HIIIPerp) := by
  rw [su3HIIIPerpPP_def]
  simp only [rsmul_mat, smul_add, smul_smul]; push_cast
  congr 1 <;> congr 1 <;> ring

/-- `I • su3HIIIPerpPP ∈ su3K_mat`. -/
theorem I_smul_su3HIIIPerpPP_mem_su3K : I • su3HIIIPerpPP ∈ su3K_mat := by
  rw [su3HIIIPerpPP_I_smul]
  exact su3K_mat.add_mem (su3K_mat.smul_mem _ I_smul_su3HIII_mem_su3K)
    (su3K_mat.smul_mem _ I_smul_su3HIIIPerp_mem_su3K)

private lemma neg_I_HIIIPerp_of_t5_t4 :
    (-(1 / 2 : ℝ)) • ⁅(⟨su3TableGen 5, su3TableGen_mem_su 5⟩ : LieAlgebra.Unitary.su (Fin 3)),
      (⟨su3TableGen 4, su3TableGen_mem_su 4⟩ : LieAlgebra.Unitary.su (Fin 3))⁆ =
      (⟨(-I) • su3HIIIPerp, neg_I_smul_su3HIIIPerp_mem_su⟩ : LieAlgebra.Unitary.su (Fin 3)) :=
  Subtype.ext <| by
  change (-(1 / 2 : ℝ)) • ⁅su3TableGen 5, su3TableGen 4⁆ = (-I) • su3HIIIPerp
  rw [bracket_su3TableGen, su3TableEntry_def]; simp only [Fin.reduceEq, ↓reduceIte]
  rw [rsmul_mat, smul_smul]; congr 1; push_cast; ring

/-- Bracket generation `[su3P, su3P] = su3K` (`L800`, Table 1). -/
theorem su3_bracketSpan_eq_top : su3_isSymmetricDecomposition.bracketSpanLieIdeal = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [LieAlgebra.IsSymmetricDecomposition.mem_bracketSpanLieIdeal_iff]
  let S : Submodule ℝ (LieAlgebra.Unitary.su (Fin 3)) :=
    Submodule.span ℝ {z | ∃ u ∈ su3P, ∃ v ∈ su3P, ⁅u, v⁆ = z}
  have hx : (x : LieAlgebra.Unitary.su (Fin 3)) ∈ su3K.toSubmodule := x.2
  rw [su3K_eq_span_HIII] at hx; refine Submodule.span_le.mpr ?_ hx
  let t : Fin 8 → LieAlgebra.Unitary.su (Fin 3) := fun a ↦ ⟨su3TableGen a, su3TableGen_mem_su a⟩
  have ht4 : t 4 ∈ su3P := by rw [mem_su3P_iff_entries]; simp [t, su3Lam_apply]
  have ht5 : t 5 ∈ su3P := by rw [mem_su3P_iff_entries]; simp [t, su3Lam_apply]
  have ht6 : t 6 ∈ su3P := by rw [mem_su3P_iff_entries]; simp [t, su3Lam_apply]
  have ht7 : t 7 ∈ su3P := by rw [mem_su3P_iff_entries]; simp [t, su3Lam_apply]
  have hk0 : negILam 0 ∈ S := Submodule.subset_span ⟨t 4, ht4, t 7, ht7, Subtype.ext <| by
    change ⁅su3TableGen 4, su3TableGen 7⁆ = (-I) • su3Lam 0
    rw [bracket_su3TableGen, su3TableEntry_def]; simp only [Fin.reduceEq, ↓reduceIte]⟩
  have hk1 : negILam 1 ∈ S := Submodule.subset_span ⟨t 4, ht4, t 6, ht6, Subtype.ext <| by
    change ⁅su3TableGen 4, su3TableGen 6⁆ = (-I) • su3Lam 1
    rw [bracket_su3TableGen, su3TableEntry_def]; simp only [Fin.reduceEq, ↓reduceIte]⟩
  have hk3 : (⟨(-I) • su3HIIIPerp, neg_I_smul_su3HIIIPerp_mem_su⟩ :
      LieAlgebra.Unitary.su (Fin 3)) ∈ S :=
    neg_I_HIIIPerp_of_t5_t4 ▸ S.smul_mem _ (Submodule.subset_span ⟨t 5, ht5, t 4, ht4, rfl⟩)
  have hk2 : (⟨(-I) • su3HIII, neg_I_smul_su3HIII_mem_su⟩ :
      LieAlgebra.Unitary.su (Fin 3)) ∈ S := by
    have hcomb : (Real.sqrt 3)⁻¹ •
        (⁅t 6, t 7⁆ - ⟨(-I) • su3HIIIPerp, neg_I_smul_su3HIIIPerp_mem_su⟩) =
        ⟨(-I) • su3HIII, neg_I_smul_su3HIII_mem_su⟩ := Subtype.ext <| by
      change (Real.sqrt 3)⁻¹ • (⁅su3TableGen 6, su3TableGen 7⁆ - (-I) • su3HIIIPerp) =
        (-I) • su3HIII
      rw [bracket_su3TableGen, su3TableEntry_def]; simp only [Fin.reduceEq, ↓reduceIte]
      rw [show (-I) • ((Real.sqrt 3 : ℂ) • su3HIII + su3HIIIPerp) - (-I) • su3HIIIPerp =
          ((-I) * (Real.sqrt 3 : ℂ)) • su3HIII by module, rsmul_mat, smul_smul]
      congr 1; push_cast; field_simp [sqrt3_ne_zero_C']
    exact hcomb ▸ S.smul_mem _ (S.sub_mem (Submodule.subset_span ⟨t 6, ht6, t 7, ht7, rfl⟩) hk3)
  rintro y (rfl | rfl | rfl | rfl) <;> assumption

/-- `SU(3)` Cartan projection `π(k exp(Y) c) = exp (2 • (c⁻¹ * Y * c))` (`L806–L839`). -/
theorem su3_kak_cartanProj {X_k X_c Y : Matrix (Fin 3) (Fin 3) ℂ}
    (hk : X_k ∈ su3K_mat) (hc : X_c ∈ su3K_mat) (hY : Y ∈ su3P_mat) :
    let k := exp X_k
    let c := exp X_c
    let cInv := exp (-X_c)
    cartanProj (matrixCartanChi su3CartanSUnit) (k * exp Y * c) =
      exp ((2 : ℝ) • (cInv * Y * c)) := by
  intro k c cInv
  let _ : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℂ) := TauCeti.normedAlgebraRatOfReal
  obtain ⟨hk_su, _⟩ := su_incl_mem_iff.mp hk
  obtain ⟨hc_su, _⟩ := su_incl_mem_iff.mp hc
  obtain ⟨hY_su, hYP⟩ := submod_incl_mem_iff.mp hY
  have hk_u := Matrix.exp_mem_unitaryGroup_of_mem_u (LieAlgebra.Unitary.su_le_u _ hk_su)
  have hc_u := Matrix.exp_mem_unitaryGroup_of_mem_u (LieAlgebra.Unitary.su_le_u _ hc_su)
  let ku : (Matrix (Fin 3) (Fin 3) ℂ)ˣ := Unitary.toUnits ⟨k, hk_u⟩
  let cu : (Matrix (Fin 3) (Fin 3) ℂ)ˣ := Unitary.toUnits ⟨c, hc_u⟩
  have hcomm_of_K : ∀ Z ∈ su3K_mat, Commute su3CartanS Z := fun Z hZ ↦ by
    obtain ⟨_, hZK⟩ := su_incl_mem_iff.mp hZ
    have hfix : su3CartanS * Z * su3CartanS = Z := by
      simpa [coe_su3CartanInvolution_apply, su3CartanS_conjTranspose] using
        congrArg Subtype.val (LieHom.mem_fixedSubalgebra.mp hZK)
    calc su3CartanS * Z = su3CartanS * (su3CartanS * Z * su3CartanS) := by rw [hfix]
      _ = (su3CartanS * su3CartanS) * (Z * su3CartanS) := by noncomm_ring
      _ = Z * su3CartanS := by rw [su3CartanS_sq, one_mul]
  have hchi_k :=
    matrixCartanChi_eq_star_of_commute su3CartanSUnit (hcomm_of_K X_k hk).exp_right hk_u
  have hchi_c :=
    matrixCartanChi_eq_star_of_commute su3CartanSUnit (hcomm_of_K X_c hc).exp_right hc_u
  have hchi_a : matrixCartanChi su3CartanSUnit (exp Y) = exp Y := by
    have hanti : su3CartanS * (-Y) * su3CartanS = Y := by
      have ha : su3CartanS * Y * su3CartanSᴴ = -Y :=
        congrArg Subtype.val (LieEquiv.mem_antiFixedSubmodule_iff.mp hYP)
      rw [su3CartanS_conjTranspose] at ha
      calc su3CartanS * (-Y) * su3CartanS = -(su3CartanS * Y * su3CartanS) := by noncomm_ring
        _ = Y := by rw [ha, neg_neg]
    rw [matrixCartanChi_def, ← Matrix.exp_conjTranspose,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hY_su,
      coe_su3CartanSUnit_inv, coe_su3CartanSUnit]
    have hconj := Matrix.exp_units_conj su3CartanSUnit (-Y)
    rw [coe_su3CartanSUnit, coe_su3CartanSUnit_inv, hanti] at hconj; exact hconj.symm
  have hcInv_eq : cInv = ((cu⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ) := by
    change exp (-X_c) = star (exp X_c)
    rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hc_su]
  simpa [ku, cu, hcInv_eq] using cartanProj_kak_exp (matrixCartanChi su3CartanSUnit)
    (matrixCartanChi_mul su3CartanSUnit) ku cu Y hchi_k hchi_c hchi_a

/-- Commutant Lie subalgebra $\mathfrak{m} = \{X \in \mathfrak{k} : [i\lambda_5, X] = 0\}$
equals $\mathrm{span}_{\mathbb{R}}\{i H_{\mathrm{III}}\}$ (`L833–L839`). -/
theorem su3_commutant_m_iff {X : Matrix (Fin 3) (Fin 3) ℂ} (hX : X ∈ su3K_mat) :
    ⁅I • su3Lam 4, X⁆ = 0 ↔ ∃ r : ℝ, X = r • (I • su3HIII) := by
  have b2 : ⁅I • su3Lam 4, I • su3HIII⁆ = 0 := by
    rw [bracket_I_smul_eq_neg_I_smul, ← su3TableGen_five, ← su3TableGen_two,
      bracket_su3TableGen, su3TableEntry_def]; simp only [Fin.reduceEq, ↓reduceIte]
  constructor
  · intro hcomm
    obtain ⟨hX_su, hXK⟩ := su_incl_mem_iff.mp hX
    have hx_sub : (⟨X, hX_su⟩ : LieAlgebra.Unitary.su (Fin 3)) ∈ su3K.toSubmodule := hXK
    rw [su3K_eq_span_HIII, mem_span_four] at hx_sub
    obtain ⟨c₀, c₁, c₂, c₃, hsum⟩ := hx_sub
    have hX_eq : X = c₀ • ((-I) • su3Lam 0) + c₁ • ((-I) • su3Lam 1) +
        c₂ • ((-I) • su3HIII) + c₃ • ((-I) • su3HIIIPerp) := by
      simpa only [AddMemClass.coe_add, SetLike.val_smul, coe_negILam] using
        (congrArg Subtype.val hsum).symm
    have hr : ∀ (r : ℝ) (A : Matrix (Fin 3) (Fin 3) ℂ),
        ⁅I • su3Lam 4, r • A⁆ = r • ⁅I • su3Lam 4, A⁆ := fun r A ↦ lie_smul r _ _
    have b0 : ⁅I • su3Lam 4, (-I) • su3Lam 0⁆ = I • su3Lam 5 := by
      rw [neg_smul, lie_neg, bracket_I_smul_su3Lam_root.1, neg_smul, neg_neg]
    have b1 : ⁅I • su3Lam 4, (-I) • su3Lam 1⁆ = (-I) • su3Lam 6 := by
      rw [neg_smul, lie_neg, bracket_I_smul_su3Lam_root.2.2.1, neg_smul]
    have b2' : ⁅I • su3Lam 4, (-I) • su3HIII⁆ = 0 := by
      rw [neg_smul, lie_neg, b2, neg_zero]
    have b3 : ⁅I • su3Lam 4, (-I) • su3HIIIPerp⁆ = (2 * I) • su3Lam 3 := by
      rw [neg_smul, lie_neg, bracket_I_smul_eq_neg_I_smul, ← su3TableGen_five,
        ← su3TableGen_three, bracket_su3TableGen, su3TableEntry_def]
      simp only [Fin.reduceEq, ↓reduceIte]; rw [neg_mul, neg_smul, neg_neg]
    rw [hX_eq, lie_add, lie_add, lie_add, hr, hr, hr, hr, b0, b1, b2', b3, smul_zero, add_zero]
      at hcomm
    have hc0 : c₀ = 0 := by
      simpa [su3Lam_apply, Complex.real_smul] using
        congrArg Complex.im (congrFun (congrFun hcomm 1) 2)
    have hc1 : c₁ = 0 := neg_eq_zero.mp <| by
      simpa [hc0, su3Lam_apply, Complex.real_smul] using
        congrArg Complex.re (congrFun (congrFun hcomm 1) 2)
    have hc3 : c₃ = 0 := by
      have him : 2 * c₃ = 0 := by
        simpa [hc0, hc1, su3Lam_apply, Complex.real_smul] using
          congrArg Complex.im (congrFun (congrFun hcomm 0) 2)
      linarith
    exact ⟨-c₂, by
      rw [hX_eq, hc0, hc1, hc3, zero_smul, zero_smul, zero_smul, zero_add, zero_add, add_zero,
        neg_smul, smul_neg, neg_smul]⟩
  · rintro ⟨r, rfl⟩; rw [lie_smul, b2, smul_zero]

end AIII31Decomposition

/-! ### 3. Adjoint Trigonometry on `su(3)` and General Target Unitaries (L822, L1155–L1242) -/

section AdjointTrigAndTargetsSU3

private lemma comm_of_bracket_neg_I {A B C : Matrix (Fin 3) (Fin 3) ℂ}
    (h : ⁅(-I) • A, (-I) • B⁆ = C) : TauCeti.Lie.continuousCommutator ℂ A B = -C := by
  rw [TauCeti.Lie.continuousCommutator_apply, ← neg_eq_iff_eq_neg]
  change ((-I) • A) * ((-I) • B) - ((-I) • B) * ((-I) • A) = C at h
  calc -(A * B - B * A) = ((-I) • A) * ((-I) • B) - ((-I) • B) * ((-I) • A) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul_neg,
          Complex.I_mul_I, neg_one_smul]; abel
    _ = C := h

private lemma comm_of_bracket_I {A B C : Matrix (Fin 3) (Fin 3) ℂ}
    (h : ⁅I • A, I • B⁆ = C) : TauCeti.Lie.continuousCommutator ℂ A B = -C :=
  comm_of_bracket_neg_I ((bracket_I_smul_eq_neg_I_smul A B).symm.trans h)

private lemma continuousCommutator_smul_left (c : ℂ) (A X : Matrix (Fin 3) (Fin 3) ℂ) :
    TauCeti.Lie.continuousCommutator ℂ (c • A) X =
      c • TauCeti.Lie.continuousCommutator ℂ A X := by
  simp only [TauCeti.Lie.continuousCommutator_apply, smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma ad_pair_sq {A X Y : Matrix (Fin 3) (Fin 3) ℂ} {k : ℝ} (c : ℂ)
    (h1 : TauCeti.Lie.continuousCommutator ℂ A X = c • Y)
    (h2 : TauCeti.Lie.continuousCommutator ℂ A (c • Y) = ((k : ℂ) ^ 2) • X) (θ : ℝ) :
    (TauCeti.Lie.continuousCommutator ℂ ((θ : ℂ) • A) ^ 2) X =
      (((k * θ : ℝ) : ℂ) ^ 2) • X := by
  have hsqA : (TauCeti.Lie.continuousCommutator ℂ A ^ 2) X = ((k : ℂ) ^ 2) • X := by
    rw [pow_two, mul_apply_eq_comp, h1, h2]
  have hL : TauCeti.Lie.continuousCommutator ℂ ((θ : ℂ) • A) =
      (θ : ℂ) • TauCeti.Lie.continuousCommutator ℂ A :=
    ContinuousLinearMap.ext fun M ↦ continuousCommutator_smul_left _ _ M
  rw [hL, pow_two, mul_apply_eq_comp, smul_apply, smul_apply, map_smul, smul_smul,
    ← mul_apply_eq_comp, ← pow_two (TauCeti.Lie.continuousCommutator ℂ A), hsqA, smul_smul]
  congr 1; push_cast; ring

private lemma adCos_of_ad_pair {A X Y : Matrix (Fin 3) (Fin 3) ℂ} {k : ℝ} (c : ℂ)
    (h1 : TauCeti.Lie.continuousCommutator ℂ A X = c • Y)
    (h2 : TauCeti.Lie.continuousCommutator ℂ A (c • Y) = ((k : ℂ) ^ 2) • X) (θ : ℝ) :
    adCos ((θ : ℂ) • A) X = Real.cos (k * θ) • X := by
  rw [adCos_of_commutator_sq_real (ad_pair_sq c h1 h2 θ), rsmul_mat]

private lemma I_smul_adSin_of_ad_pair {A X Y : Matrix (Fin 3) (Fin 3) ℂ} {k : ℝ}
    (hk : k ≠ 0) (c : ℂ)
    (h1 : TauCeti.Lie.continuousCommutator ℂ A X = c • Y)
    (h2 : TauCeti.Lie.continuousCommutator ℂ A (c • Y) = ((k : ℂ) ^ 2) • X) (θ : ℝ) :
    I • adSin ((θ : ℂ) • A) X = ((Real.sin (k * θ) / k : ℝ) : ℂ) • (I • c • Y) := by
  by_cases hθ : k * θ = 0
  · have hθ0 : θ = 0 := (mul_eq_zero.mp hθ).resolve_left hk
    rw [adSin_of_commutator_eq_zero (by simp [hθ0]), hθ, Real.sin_zero, zero_div,
      Complex.ofReal_zero, zero_smul, smul_zero]
  · rw [adSin_of_commutator_sq_real hθ (ad_pair_sq c h1 h2 θ), continuousCommutator_smul_left, h1]
    simp only [smul_smul]; congr 1
    have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    have hθc : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr fun h ↦ hθ (mul_eq_zero.mpr (Or.inr h))
    push_cast; field_simp [hkc, hθc]

private lemma adCos_smul_real (r : ℝ) (Θ X : Matrix (Fin 3) (Fin 3) ℂ) :
    adCos Θ (r • X) = r • adCos Θ X := by rw [rsmul_mat, map_smul, rsmul_mat]

private lemma adSin_smul_real (r : ℝ) (Θ X : Matrix (Fin 3) (Fin 3) ℂ) :
    adSin Θ (r • X) = r • adSin Θ X := by rw [rsmul_mat, map_smul, rsmul_mat]

private lemma ad_lam4_lam0 :
    TauCeti.Lie.continuousCommutator ℂ (su3Lam 4) (I • su3Lam 0) = (-1 : ℂ) • su3Lam 5 ∧
    TauCeti.Lie.continuousCommutator ℂ (su3Lam 4) ((-1 : ℂ) • su3Lam 5) =
      ((1 : ℝ) : ℂ) ^ 2 • (I • su3Lam 0) :=
  ⟨by rw [map_smul, comm_of_bracket_I bracket_I_smul_su3Lam_root.1, neg_smul, neg_neg,
    smul_smul, Complex.I_mul_I, neg_one_smul],
   by rw [neg_one_smul, map_neg, comm_of_bracket_I bracket_I_smul_su3Lam_root.2.1, neg_neg,
    Complex.ofReal_one, one_pow, one_smul]⟩

private lemma ad_lam4_lam1 :
    TauCeti.Lie.continuousCommutator ℂ (su3Lam 4) (I • su3Lam 1) = (1 : ℂ) • su3Lam 6 ∧
    TauCeti.Lie.continuousCommutator ℂ (su3Lam 4) ((1 : ℂ) • su3Lam 6) =
      ((1 : ℝ) : ℂ) ^ 2 • (I • su3Lam 1) :=
  ⟨by rw [map_smul, comm_of_bracket_I bracket_I_smul_su3Lam_root.2.2.1, smul_neg, smul_smul,
    Complex.I_mul_I, neg_one_smul, neg_neg, one_smul],
   by rw [one_smul, comm_of_bracket_I bracket_I_smul_su3Lam_root.2.2.2.1, neg_smul, neg_neg,
    Complex.ofReal_one, one_pow, one_smul]⟩

private lemma ad_lam4_HIII : TauCeti.Lie.continuousCommutator ℂ (su3Lam 4) (I • su3HIII) = 0 := by
  have h0 : ⁅(-I) • su3Lam 4, (-I) • su3HIII⁆ = 0 := by
    rw [← su3TableGen_five, ← su3TableGen_two, bracket_su3TableGen, su3TableEntry_def]
    simp only [Fin.reduceEq, ↓reduceIte]
  rw [map_smul, comm_of_bracket_neg_I h0, neg_zero, smul_zero]

private lemma ad_lam4_HIIIPerp :
    TauCeti.Lie.continuousCommutator ℂ (su3Lam 4) (I • su3HIIIPerp) = (-2 : ℂ) • su3Lam 3 ∧
    TauCeti.Lie.continuousCommutator ℂ (su3Lam 4) ((-2 : ℂ) • su3Lam 3) =
      ((2 : ℝ) : ℂ) ^ 2 • (I • su3HIIIPerp) := by
  refine ⟨?_, ?_⟩
  · have h0 : ⁅(-I) • su3Lam 4, (-I) • su3HIIIPerp⁆ = (-2 * I) • su3Lam 3 := by
      rw [← su3TableGen_five, ← su3TableGen_three, bracket_su3TableGen, su3TableEntry_def]
      simp only [Fin.reduceEq, ↓reduceIte]
    rw [map_smul, comm_of_bracket_neg_I h0, smul_neg, smul_smul,
      show I * (-2 * I) = 2 by linear_combination -2 * Complex.I_sq, ← neg_smul]
  · rw [map_smul, comm_of_bracket_I bracket_I_smul_su3Lam_root.2.2.2.2.1, smul_neg, smul_smul,
      ← neg_smul, smul_smul]
    congr 1; push_cast; ring

/-- `adCos (θ • λ₅) (iλ₁) = cos θ • (iλ₁)`. -/
theorem su3_adCos_lam0 (θ : ℝ) :
    adCos ((θ : ℂ) • su3Lam 4) (I • su3Lam 0) = Real.cos θ • (I • su3Lam 0) := by
  simpa using adCos_of_ad_pair (-1 : ℂ) ad_lam4_lam0.1 ad_lam4_lam0.2 θ

/-- `adCos (θ • λ₅) (iλ₂) = cos θ • (iλ₂)`. -/
theorem su3_adCos_lam1 (θ : ℝ) :
    adCos ((θ : ℂ) • su3Lam 4) (I • su3Lam 1) = Real.cos θ • (I • su3Lam 1) := by
  simpa using adCos_of_ad_pair (1 : ℂ) ad_lam4_lam1.1 ad_lam4_lam1.2 θ

/-- `adCos (θ • λ₅) (i H_III) = i H_III`. -/
theorem su3_adCos_HIII (θ : ℝ) : adCos ((θ : ℂ) • su3Lam 4) (I • su3HIII) = I • su3HIII :=
  adCos_of_commutator_eq_zero <| by
    rw [continuousCommutator_smul_left, ad_lam4_HIII, smul_zero]

/-- `adCos (θ • λ₅) (i H_III^⊥) = cos(2θ) • (i H_III^⊥)`. -/
theorem su3_adCos_HIIIPerp (θ : ℝ) :
    adCos ((θ : ℂ) • su3Lam 4) (I • su3HIIIPerp) = Real.cos (2 * θ) • (I • su3HIIIPerp) :=
  adCos_of_ad_pair (-2 : ℂ) ad_lam4_HIIIPerp.1 ad_lam4_HIIIPerp.2 θ

/-- Repaired action of `cos(ad_Θ)` on `I • su3HIIIPerpPP` (`L1162`). -/
theorem su3_adCos_HIIIPerpPP (θ : ℝ) :
    adCos ((θ : ℂ) • su3Lam 4) (I • su3HIIIPerpPP) =
      -(1 / 2 : ℝ) • ((Real.sqrt 3 : ℝ) • (I • su3HIII) +
        Real.cos (2 * θ) • (I • su3HIIIPerp)) := by
  rw [su3HIIIPerpPP_I_smul, map_add, adCos_smul_real, adCos_smul_real, su3_adCos_HIII,
    su3_adCos_HIIIPerp]
  simp only [rsmul_mat, smul_add, smul_smul]; push_cast; module

/-- `I • adSin (θ • λ₅) (iλ₁) = -sin θ • (iλ₆)`. -/
theorem su3_I_smul_adSin_lam0 (θ : ℝ) :
    I • adSin ((θ : ℂ) • su3Lam 4) (I • su3Lam 0) = -(Real.sin θ • (I • su3Lam 5)) := by
  rw [I_smul_adSin_of_ad_pair one_ne_zero (-1 : ℂ) ad_lam4_lam0.1 ad_lam4_lam0.2 θ,
    one_mul, div_one, rsmul_mat, smul_comm I (-1 : ℂ), smul_smul, ← neg_smul]
  congr 1; ring

/-- `I • adSin (θ • λ₅) (iλ₂) = sin θ • (iλ₇)`. -/
theorem su3_I_smul_adSin_lam1 (θ : ℝ) :
    I • adSin ((θ : ℂ) • su3Lam 4) (I • su3Lam 1) = Real.sin θ • (I • su3Lam 6) := by
  rw [I_smul_adSin_of_ad_pair one_ne_zero (1 : ℂ) ad_lam4_lam1.1 ad_lam4_lam1.2 θ,
    one_mul, div_one, one_smul, rsmul_mat, smul_smul, mul_comm]

/-- `I • adSin (θ • λ₅) (i H_III) = 0`. -/
theorem su3_I_smul_adSin_HIII (θ : ℝ) : I • adSin ((θ : ℂ) • su3Lam 4) (I • su3HIII) = 0 := by
  rw [adSin_of_commutator_eq_zero (by
    rw [continuousCommutator_smul_left, ad_lam4_HIII, smul_zero]), smul_zero]

/-- `I • adSin (θ • λ₅) (i H_III^⊥) = -sin(2θ) • (iλ₄)`. -/
theorem su3_I_smul_adSin_HIIIPerp (θ : ℝ) :
    I • adSin ((θ : ℂ) • su3Lam 4) (I • su3HIIIPerp) =
      -(Real.sin (2 * θ) • (I • su3Lam 3)) := by
  have h := I_smul_adSin_of_ad_pair two_ne_zero (-2 : ℂ)
    ad_lam4_HIIIPerp.1 ad_lam4_HIIIPerp.2 θ
  rw [h, rsmul_mat, smul_comm I (-2 : ℂ), smul_smul, ← neg_smul]
  congr 1; push_cast; ring

/-- **General $SU(3)$ target and optimal-time trace norm (`L1157`, `L1168`, `L1218` repaired)**. -/
theorem su3_general_target_and_norm (θ φ₁ φ₂ φ₃ φ₄ : ℝ) :
    let Θ := (θ : ℂ) • su3Lam 4
    let Φ := -(φ₁ • (I • su3Lam 0) + φ₂ • (I • su3Lam 1) +
      φ₃ • (I • su3HIIIPerp) + φ₄ • (I • su3HIII))
    Φ - adCos Θ Φ = -(((1 - Real.cos θ) * φ₁) • (I • su3Lam 0) +
      ((1 - Real.cos θ) * φ₂) • (I • su3Lam 1) +
      ((1 - Real.cos (2 * θ)) * φ₃) • (I • su3HIIIPerp)) ∧
    LieAlgebra.Unitary.traceBilinForm (Fin 3) (I • adSin Θ Φ) (I • adSin Θ Φ) / 2 =
      φ₁ ^ 2 * Real.sin θ ^ 2 + φ₂ ^ 2 * Real.sin θ ^ 2 + φ₃ ^ 2 * Real.sin (2 * θ) ^ 2 := by
  intro Θ Φ
  have hcos : adCos Θ Φ = -(
      (φ₁ * Real.cos θ) • (I • su3Lam 0) + (φ₂ * Real.cos θ) • (I • su3Lam 1) +
      (φ₃ * Real.cos (2 * θ)) • (I • su3HIIIPerp) + φ₄ • (I • su3HIII)) := by
    dsimp only [Φ]
    rw [map_neg, map_add, map_add, map_add, adCos_smul_real, adCos_smul_real,
      adCos_smul_real, adCos_smul_real, su3_adCos_lam0, su3_adCos_lam1,
      su3_adCos_HIIIPerp, su3_adCos_HIII]
    simp only [smul_smul, mul_comm φ₁, mul_comm φ₂, mul_comm φ₃]
  have hsin : I • adSin Θ Φ =
      (φ₁ * Real.sin θ) • (I • su3Lam 5) + (-φ₂ * Real.sin θ) • (I • su3Lam 6) +
      (φ₃ * Real.sin (2 * θ)) • (I • su3Lam 3) := by
    dsimp only [Φ]
    rw [map_neg, smul_neg, map_add, map_add, map_add, smul_add, smul_add, smul_add,
      adSin_smul_real, adSin_smul_real, adSin_smul_real, adSin_smul_real,
      smul_comm I φ₁, smul_comm I φ₂, smul_comm I φ₃, smul_comm I φ₄,
      su3_I_smul_adSin_lam0, su3_I_smul_adSin_lam1, su3_I_smul_adSin_HIIIPerp,
      su3_I_smul_adSin_HIII, smul_zero, add_zero]
    simp only [smul_neg, neg_add_rev, smul_smul, neg_neg]; module
  refine ⟨by rw [hcos]; dsimp only [Φ]; simp only [neg_add_rev, add_assoc]; module, ?_⟩
  rw [hsin]
  have horth := traceBilinForm_I_smul_su3Lam
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, horth]
  norm_num; ring

/-- Non-vacuity of `ConstantThetaOptimalityConjecture` at $n = 3$ with `(su3K, su3P)`. -/
theorem nonvacuous_constantThetaOptimalityConjecture_su3 :
    ∃ (K : LieSubalgebra ℝ (LieAlgebra.Unitary.su (Fin 3)))
      (P : Submodule ℝ (LieAlgebra.Unitary.su (Fin 3)))
      (hKP : LieAlgebra.IsSymmetricDecomposition K P)
      (X_K : Matrix (Fin 3) (Fin 3) ℂ) (Ω : ℝ),
      hKP.bracketSpanLieIdeal = ⊤ ∧
      X_K ∈ K.map (LieAlgebra.Unitary.su (Fin 3)).incl ∧ 0 < Ω ∧
      (let KMat := K.map (LieAlgebra.Unitary.su (Fin 3)).incl
       let PMat := P.map (LieAlgebra.Unitary.su (Fin 3)).incl.toLinearMap
       let normSq := fun A : Matrix (Fin 3) (Fin 3) ℂ ↦
         LieAlgebra.Unitary.traceBilinForm (Fin 3) A A
       let constSet := {L : ℝ | ∃ Θ Φ : Matrix (Fin 3) (Fin 3) ℂ,
         I • Θ ∈ PMat ∧ Φ ∈ KMat ∧ Commute (exp Φ) (exp (I • Θ)) ∧
         exp (-(adCos Θ Φ)) * exp Φ = exp X_K ∧ L = Real.sqrt (normSq (I • adSin Θ Φ))}
       let ctrlSet := {L : ℝ | ∃ (T : ℝ) (U H : ℝ → Matrix (Fin 3) (Fin 3) ℂ),
         0 < T ∧ U 0 ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
         (∀ t ∈ Set.Icc (0 : ℝ) T, H t ∈ PMat ∧ normSq (H t) ≤ Ω ^ 2 ∧
           HasDerivAt U (H t * U t) t) ∧
         U T * (U 0)ᴴ = exp X_K ∧ L = Ω * T}
       constSet.Nonempty ∧ BddBelow constSet ∧ ctrlSet.Nonempty ∧ BddBelow ctrlSet) := by
  let θ : ℝ := Real.pi / 2
  let Θ : Matrix (Fin 3) (Fin 3) ℂ := (θ : ℂ) • su3Lam 4
  let Φ : Matrix (Fin 3) (Fin 3) ℂ := (2 * Real.pi : ℝ) • (I • su3Lam 0)
  have hΘ : I • Θ ∈ su3P_mat := by
    rw [show I • Θ = θ • (I • su3Lam 4) by rw [rsmul_mat, smul_comm]]
    exact su3P_mat.smul_mem θ (I_smul_su3Lam_mem_su3P (Or.inr (Or.inl rfl)))
  have hΦ : Φ ∈ su3K_mat := su3K_mat.smul_mem (2 * Real.pi) (I_smul_su3Lam_mem_su3K (Or.inl rfl))
  have hcomm : Commute (exp Φ) (exp (I • Θ)) := by
    rw [exp_two_pi_smul_I_su3Lam (by decide : (0 : Fin 8) ≠ 7)]; exact Commute.one_left _
  have hhol : exp (-(adCos Θ Φ)) * exp Φ = exp Φ := by
    have hadCos : adCos Θ Φ = 0 := by
      dsimp only [Θ, Φ]; rw [adCos_smul_real, su3_adCos_lam0, Real.cos_pi_div_two, zero_smul,
        smul_zero]
    rw [hadCos, neg_zero, NormedSpace.exp_zero, one_mul]
  have hsin_ne : I • adSin Θ Φ ≠ 0 := by
    have hval : I • adSin Θ Φ = -((2 * Real.pi : ℝ) • (I • su3Lam 5)) := by
      dsimp only [Θ, Φ]
      rw [adSin_smul_real, smul_comm I, su3_I_smul_adSin_lam0, Real.sin_pi_div_two, one_smul,
        smul_neg]
    intro h0; rw [hval, neg_eq_zero] at h0
    have h12 := congrFun (congrFun h0 1) 2
    simp [su3Lam_apply, Complex.real_smul, Real.pi_ne_zero] at h12
  obtain ⟨hT, hU0, hCtrl, hHol, hCost⟩ :=
    constTheta_control_realizes_cost su3_isSymmetricDecomposition hΘ hΦ hcomm hhol hsin_ne one_pos
  refine ⟨su3K, su3P, su3_isSymmetricDecomposition, Φ, 1, su3_bracketSpan_eq_top, hΦ, one_pos,
    ⟨_, Θ, Φ, hΘ, hΦ, hcomm, hhol, rfl⟩,
    ⟨0, fun _ hL ↦ by obtain ⟨_, _, _, _, _, _, rfl⟩ := hL; exact Real.sqrt_nonneg _⟩,
    ⟨_, _, _, _, hT, hU0, hCtrl, hHol, hCost.symm⟩,
    ⟨0, fun _ hL ↦ by obtain ⟨T, _, _, hT', _, _, _, rfl⟩ := hL; exact (mul_pos one_pos hT').le⟩⟩

end AdjointTrigAndTargetsSU3

/-! ### 4. D'Alessandro--Albertini Decomposition and Hadamard Gate (L1245–L1432) -/

section DalessandroAlbertiniAndHadamard

private lemma su3Dal_d_pm1 : ∀ i : Fin 3, (![-1, 1, 1] : Fin 3 → ℂ) i = 1 ∨
    (![-1, 1, 1] : Fin 3 → ℂ) i = -1
  | ⟨0, _⟩ => Or.inr rfl | ⟨1, _⟩ => Or.inl rfl | ⟨2, _⟩ => Or.inl rfl

/-- Cartan conjugation matrix $S_{\mathrm{Dal}} = \mathrm{diag}(-1, 1, 1)$ (`L1246–L1271`). -/
noncomputable def su3DalS : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![-1, 1, 1]
theorem su3DalS_def : su3DalS = Matrix.diagonal ![-1, 1, 1] := by rfl

@[simp]
theorem su3DalS_apply (i j : Fin 3) :
    su3DalS i j = if i = j then (if i = 0 then -1 else 1) else 0 := by
  by_cases h : i = j
  · subst h; induction i using fin3_cases <;> simp [su3DalS_def]
  · simp [su3DalS_def, Matrix.diagonal_apply_ne, h]

/-- Involution property `su3DalS * su3DalS = 1`. -/
theorem su3DalS_sq : su3DalS * su3DalS = 1 := diag_pm1_sq su3Dal_d_pm1

@[simp]
theorem su3DalS_conjTranspose : su3DalSᴴ = su3DalS := diag_pm1_conj su3Dal_d_pm1

/-- `su3DalS` belongs to `Matrix.unitaryGroup (Fin 3) ℂ`. -/
theorem su3DalS_mem_unitaryGroup : su3DalS ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    su3DalS_conjTranspose, su3DalS_sq]

/-- Involutive Lie automorphism `X ↦ su3DalS * X * su3DalSᴴ` on `su (Fin 3)`. -/
noncomputable def su3DalInvolution :
    LieAlgebra.Unitary.su (Fin 3) ≃ₗ⁅ℝ⁆ LieAlgebra.Unitary.su (Fin 3) :=
  conjInvolution su3DalS su3DalS_mem_unitaryGroup su3DalS_sq su3DalS_conjTranspose

theorem su3DalInvolution_def (X : LieAlgebra.Unitary.su (Fin 3)) :
    (su3DalInvolution X : Matrix (Fin 3) (Fin 3) ℂ) =
      su3DalS * (X : Matrix (Fin 3) (Fin 3) ℂ) * su3DalSᴴ := by rfl

@[simp]
theorem coe_su3DalInvolution_apply (X : LieAlgebra.Unitary.su (Fin 3)) :
    (su3DalInvolution X : Matrix (Fin 3) (Fin 3) ℂ) =
      su3DalS * (X : Matrix (Fin 3) (Fin 3) ℂ) * su3DalSᴴ := by rfl

/-- `su3DalInvolution` is involutive. -/
theorem su3DalInvolution_isInvolutive : su3DalInvolution.IsInvolutive :=
  fun X ↦ su3DalInvolution.left_inv X

/-- D'Alessandro--Albertini vertical subalgebra `su3DalK`
(`span {iλ₃, iλ₆, iλ₇, iλ₈}`, `L1249`). -/
noncomputable def su3DalK : LieSubalgebra ℝ (LieAlgebra.Unitary.su (Fin 3)) :=
  su3DalInvolution.toLieHom.fixedSubalgebra

/-- D'Alessandro--Albertini horizontal subspace `su3DalP`
(`span {iλ₁, iλ₂, iλ₄, iλ₅}`, `L1248`). -/
noncomputable def su3DalP : Submodule ℝ (LieAlgebra.Unitary.su (Fin 3)) :=
  su3DalInvolution.antiFixedSubmodule

/-- Embedded matrix Lie subalgebra of `su3DalK` inside `Matrix (Fin 3) (Fin 3) ℂ`. -/
noncomputable def su3DalK_mat : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) :=
  su3DalK.map (LieAlgebra.Unitary.su (Fin 3)).incl

/-- Embedded matrix submodule of `su3DalP` inside `Matrix (Fin 3) (Fin 3) ℂ`. -/
noncomputable def su3DalP_mat : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℂ) :=
  su3DalP.map (LieAlgebra.Unitary.su (Fin 3)).incl.toLinearMap

theorem su3DalK_def : su3DalK = su3DalInvolution.toLieHom.fixedSubalgebra := by rfl
theorem su3DalP_def : su3DalP = su3DalInvolution.antiFixedSubmodule := by rfl
theorem su3DalK_mat_def : su3DalK_mat = su3DalK.map (LieAlgebra.Unitary.su (Fin 3)).incl := by rfl
theorem su3DalP_mat_def :
    su3DalP_mat = su3DalP.map (LieAlgebra.Unitary.su (Fin 3)).incl.toLinearMap := by rfl

/-- `(su3DalK, su3DalP)` is a symmetric decomposition of `su (Fin 3)` (`L1248–L1250`). -/
theorem su3Dal_isSymmetricDecomposition : LieAlgebra.IsSymmetricDecomposition su3DalK su3DalP :=
  su3DalInvolution_isInvolutive.isSymmetricDecomposition (isUnit_iff_ne_zero.mpr two_ne_zero)

/-- Block-diagonal characterization of `su3DalK` (`L1260–L1264`). -/
theorem mem_su3DalK_iff_entries {X : LieAlgebra.Unitary.su (Fin 3)} :
    X ∈ su3DalK ↔
      (X : Matrix (Fin 3) (Fin 3) ℂ) 0 1 = 0 ∧ (X : Matrix (Fin 3) (Fin 3) ℂ) 0 2 = 0 ∧
      (X : Matrix (Fin 3) (Fin 3) ℂ) 1 0 = 0 ∧ (X : Matrix (Fin 3) (Fin 3) ℂ) 2 0 = 0 := by
  rw [su3DalK_def, LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom, Subtype.ext_iff,
    coe_su3DalInvolution_apply, su3DalS_def, diag_pm1_fixed_iff su3Dal_d_pm1]
  refine ⟨fun h ↦ ⟨h 0 1 (by norm_num), h 0 2 (by norm_num),
    h 1 0 (by norm_num), h 2 0 (by norm_num)⟩, fun ⟨h01, h02, h10, h20⟩ i j hij ↦ ?_⟩
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

/-- Block anti-diagonal characterization of `su3DalP` (`L1266–L1270`). -/
theorem mem_su3DalP_iff_entries {X : LieAlgebra.Unitary.su (Fin 3)} :
    X ∈ su3DalP ↔
      (X : Matrix (Fin 3) (Fin 3) ℂ) 0 0 = 0 ∧ (X : Matrix (Fin 3) (Fin 3) ℂ) 1 1 = 0 ∧
      (X : Matrix (Fin 3) (Fin 3) ℂ) 1 2 = 0 ∧ (X : Matrix (Fin 3) (Fin 3) ℂ) 2 1 = 0 ∧
      (X : Matrix (Fin 3) (Fin 3) ℂ) 2 2 = 0 := by
  rw [su3DalP_def, LieEquiv.mem_antiFixedSubmodule_iff, Subtype.ext_iff,
    coe_su3DalInvolution_apply, su3DalS_def, NegMemClass.coe_neg,
    diag_pm1_anti_iff su3Dal_d_pm1]
  refine ⟨fun h ↦ ⟨h 0 0 rfl, h 1 1 rfl, h 1 2 rfl, h 2 1 rfl, h 2 2 rfl⟩,
    fun ⟨h00, h11, h12, h21, h22⟩ i j heq ↦ ?_⟩
  induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp_all [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;>
    norm_num at heq

/-- `I • su3Lam k ∈ su3DalK_mat` for `k ∈ {2, 5, 6, 7}`. -/
theorem I_smul_su3Lam_mem_su3DalK {k : Fin 8} (hk : k = 2 ∨ k = 5 ∨ k = 6 ∨ k = 7) :
    I • su3Lam k ∈ su3DalK_mat := by
  rw [su3DalK_mat_def, su_incl_mem_iff]
  refine ⟨I_smul_su3Lam_mem_su k, mem_su3DalK_iff_entries.mpr ?_⟩
  rcases hk with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [su3Lam_apply]

/-- `I • su3Lam k ∈ su3DalP_mat` for `k ∈ {0, 1, 3, 4}`. -/
theorem I_smul_su3Lam_mem_su3DalP {k : Fin 8} (hk : k = 0 ∨ k = 1 ∨ k = 3 ∨ k = 4) :
    I • su3Lam k ∈ su3DalP_mat := by
  rw [su3DalP_mat_def, submod_incl_mem_iff]
  refine ⟨I_smul_su3Lam_mem_su k, mem_su3DalP_iff_entries.mpr ?_⟩
  rcases hk with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [su3Lam_apply]

/-- Spanning characterization of `su3DalK` (`L1249`). -/
theorem su3DalK_eq_span :
    su3DalK.toSubmodule = Submodule.span ℝ
      {negILam 2, negILam 5, negILam 6, negILam 7} := by
  ext X; rw [LieSubalgebra.mem_toSubmodule, mem_su3DalK_iff_entries, mem_span_four]
  refine ⟨fun ⟨h01, h02, _, _⟩ ↦ ?_, fun ⟨_, _, _, _, h⟩ ↦ h ▸ ⟨?_, ?_, ?_, ?_⟩⟩
  · have hx := su3_eq_comb X; dsimp only at hx; rw [h01, h02] at hx
    simp only [Complex.zero_im, Complex.zero_re, neg_zero, zero_smul, zero_add, add_zero,
      su3Comb] at hx
    exact ⟨_, _, _, _, hx.symm⟩
  all_goals simp [coe_negILam, su3Lam_apply]

/-- Spanning characterization of `su3DalP` (`L1248`). -/
theorem su3DalP_eq_span :
    su3DalP = Submodule.span ℝ {negILam 0, negILam 1, negILam 3, negILam 4} := by
  ext X; rw [mem_su3DalP_iff_entries, mem_span_four]
  refine ⟨fun ⟨h00, h11, h12, _, _⟩ ↦ ?_, fun ⟨_, _, _, _, h⟩ ↦ h ▸ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have hx := su3_eq_comb X; dsimp only at hx; rw [h00, h11, h12] at hx
    simp only [Complex.zero_im, Complex.zero_re, neg_zero, sub_zero, zero_div, add_zero,
      mul_zero, zero_smul, su3Comb] at hx
    exact ⟨_, _, _, _, hx.symm⟩
  all_goals simp [coe_negILam, su3Lam_apply]

/-- Bracket generation `[su3DalP, su3DalP] = su3DalK` (`L1248–L1250`). -/
theorem su3Dal_bracketSpan_eq_top : su3Dal_isSymmetricDecomposition.bracketSpanLieIdeal = ⊤ := by
  rw [eq_top_iff]; intro x _; rw [LieAlgebra.IsSymmetricDecomposition.mem_bracketSpanLieIdeal_iff]
  let S : Submodule ℝ (LieAlgebra.Unitary.su (Fin 3)) :=
    Submodule.span ℝ {z | ∃ u ∈ su3DalP, ∃ v ∈ su3DalP, ⁅u, v⁆ = z}
  have hx : (x : LieAlgebra.Unitary.su (Fin 3)) ∈ su3DalK.toSubmodule := x.2
  rw [su3DalK_eq_span] at hx; refine Submodule.span_le.mpr ?_ hx
  let t : Fin 8 → LieAlgebra.Unitary.su (Fin 3) := fun a ↦ ⟨su3TableGen a, su3TableGen_mem_su a⟩
  have ht0 : t 0 ∈ su3DalP := by rw [mem_su3DalP_iff_entries]; simp [t, su3Lam_apply]
  have ht1 : t 1 ∈ su3DalP := by rw [mem_su3DalP_iff_entries]; simp [t, su3Lam_apply]
  have ht4 : t 4 ∈ su3DalP := by rw [mem_su3DalP_iff_entries]; simp [t, su3Lam_apply]
  have ht5 : t 5 ∈ su3DalP := by rw [mem_su3DalP_iff_entries]; simp [t, su3Lam_apply]
  have hk5 : negILam 5 ∈ S := Submodule.subset_span ⟨t 5, ht5, t 0, ht0, Subtype.ext <| by
    change ⁅su3TableGen 5, su3TableGen 0⁆ = (-I) • su3Lam 5
    rw [bracket_su3TableGen, su3TableEntry_def]; simp only [Fin.reduceEq, ↓reduceIte]⟩
  have hk6 : negILam 6 ∈ S := Submodule.subset_span ⟨t 0, ht0, t 4, ht4, Subtype.ext <| by
    change ⁅su3TableGen 0, su3TableGen 4⁆ = (-I) • su3Lam 6
    rw [bracket_su3TableGen, su3TableEntry_def]; simp only [Fin.reduceEq, ↓reduceIte]⟩
  have hkP : (⟨(-I) • su3HIIIPerp, neg_I_smul_su3HIIIPerp_mem_su⟩ :
      LieAlgebra.Unitary.su (Fin 3)) ∈ S :=
    neg_I_HIIIPerp_of_t5_t4 ▸ S.smul_mem _ (Submodule.subset_span ⟨t 5, ht5, t 4, ht4, rfl⟩)
  have hkH : (⟨(-I) • su3HIII, neg_I_smul_su3HIII_mem_su⟩ :
      LieAlgebra.Unitary.su (Fin 3)) ∈ S := by
    have hcomb : (-(Real.sqrt 3)⁻¹) •
        (⁅t 0, t 1⁆ - ⟨(-I) • su3HIIIPerp, neg_I_smul_su3HIIIPerp_mem_su⟩) =
        ⟨(-I) • su3HIII, neg_I_smul_su3HIII_mem_su⟩ := Subtype.ext <| by
      change (-(Real.sqrt 3)⁻¹) • (⁅su3TableGen 0, su3TableGen 1⁆ - (-I) • su3HIIIPerp) =
        (-I) • su3HIII
      rw [bracket_su3TableGen, su3TableEntry_def]; simp only [↓reduceIte]
      rw [show (I * (Real.sqrt 3 : ℂ)) • su3HIII - I • su3HIIIPerp - (-I) • su3HIIIPerp =
          (I * (Real.sqrt 3 : ℂ)) • su3HIII by module, rsmul_mat, smul_smul]
      congr 1; push_cast; field_simp [sqrt3_ne_zero_C']
    exact hcomb ▸ S.smul_mem _ (S.sub_mem (Submodule.subset_span ⟨t 0, ht0, t 1, ht1, rfl⟩) hkP)
  have hk2 : negILam 2 ∈ S :=
    neg_I_HIII_comb.1 ▸ S.add_mem (S.smul_mem _ hkH) (S.smul_mem _ hkP)
  have hk7 : negILam 7 ∈ S :=
    neg_I_HIII_comb.2.1 ▸ S.add_mem (S.smul_mem _ hkH) (S.smul_mem _ hkP)
  rintro y (rfl | rfl | rfl | rfl) <;> assumption

/-- Explicit $SU(3)$ Hadamard target gate (`L1286–L1290`). -/
noncomputable def hadamardGateSU3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0;
     0, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹;
     0, I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹]

theorem hadamardGateSU3_def :
    hadamardGateSU3 =
      !![1, 0, 0;
         0, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹;
         0, I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹] := by rfl

/-- Repaired Hadamard exponential (`L1290` uses `+i(π/4)λ₆`):
`hadamardGateSU3 = exp ((I * (Real.pi / 4 : ℂ)) • su3Lam 5)`. -/
theorem hadamardGateSU3_eq_exp :
    hadamardGateSU3 = exp ((I * (Real.pi / 4 : ℂ)) • su3Lam 5) := by
  have hpi4 : (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [hpi4, exp_I_smul_of_cube_eq_self (su3Lam_cube_eq_self (by decide : (5 : Fin 8) ≠ 7))
    (Real.pi / 4), Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := by positivity
    exact_mod_cast (by field_simp [hne]; linarith : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹)
  rw [hsq2]; ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
    simp [hadamardGateSU3_def, pow_two, Matrix.mul_apply, su3Lam_apply]

/-- `hadamardGateSU3` belongs to `Matrix.specialUnitaryGroup (Fin 3) ℂ`. -/
theorem hadamardGateSU3_mem_specialUnitaryGroup :
    hadamardGateSU3 ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  rw [hadamardGateSU3_eq_exp, show (I * (Real.pi / 4 : ℂ)) • su3Lam 5 =
      (Real.pi / 4 : ℝ) • (I • su3Lam 5) by
    rw [rsmul_mat, smul_smul]; push_cast; rw [mul_comm]]
  exact Matrix.exp_mem_specialUnitaryGroup_of_mem_su
    ((LieAlgebra.Unitary.su (Fin 3)).smul_mem _ (I_smul_su3Lam_mem_su 5))

/-- D'Alessandro--Albertini optimal frequency $\omega = 7 / \sqrt{15}$ (`L1296`, `L1407`). -/
noncomputable def dalOmega : ℝ := 7 / Real.sqrt 15
/-- D'Alessandro--Albertini turning generator $A = -\frac{7}{\sqrt{15}} i\lambda_6$ (`L1294`). -/
noncomputable def dalA : Matrix (Fin 3) (Fin 3) ℂ := -(dalOmega : ℂ) • (I • su3Lam 5)
/-- D'Alessandro--Albertini drift generator $P = i\lambda_1$ (`L1298`). -/
noncomputable def dalP : Matrix (Fin 3) (Fin 3) ℂ := I • su3Lam 0
/-- D'Alessandro--Albertini optimal synthesis time $T = \frac{\sqrt{15}\pi}{4}$ (`L1310`). -/
noncomputable def dalT : ℝ := Real.sqrt 15 * Real.pi / 4

theorem dalOmega_def : dalOmega = 7 / Real.sqrt 15 := by rfl
theorem dalA_def : dalA = -(dalOmega : ℂ) • (I • su3Lam 5) := by rfl
theorem dalP_def : dalP = I • su3Lam 0 := by rfl
theorem dalT_def : dalT = Real.sqrt 15 * Real.pi / 4 := by rfl

/-- `dalA ∈ su3DalK_mat`. -/
theorem dalA_mem_su3DalK : dalA ∈ su3DalK_mat := by
  rw [dalA_def, neg_smul, ← rsmul_mat]
  exact su3DalK_mat.neg_mem (su3DalK_mat.smul_mem dalOmega (I_smul_su3Lam_mem_su3DalK
    (Or.inr (Or.inl rfl))))

/-- `dalP ∈ su3DalP_mat`. -/
theorem dalP_mem_su3DalP : dalP ∈ su3DalP_mat := I_smul_su3Lam_mem_su3DalP (Or.inl rfl)

/-- `exp (dalT • dalA) = hadamardGateSU3` (`L1312–L1328`). -/
theorem exp_dalT_dalA_eq_hadamard : exp (dalT • dalA) = hadamardGateSU3 := by
  have hne : Real.sqrt 15 ≠ 0 := by positivity
  have harg : dalT • dalA = (I * ((-7 * Real.pi / 4 : ℝ) : ℂ)) • su3Lam 5 := by
    rw [dalT_def, dalA_def, dalOmega_def, rsmul_mat, neg_smul, smul_neg, smul_smul, smul_smul,
      ← neg_smul, mul_comm _ I, ← mul_assoc]
    congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hne]
  have hcos : Real.cos (-7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show -7 * Real.pi / 4 = Real.pi / 4 - 2 * Real.pi by ring,
      Real.cos_sub_two_pi, Real.cos_pi_div_four]
  have hsin : Real.sin (-7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [show -7 * Real.pi / 4 = Real.pi / 4 - 2 * Real.pi by ring,
      Real.sin_sub_two_pi, Real.sin_pi_div_four]
  rw [harg, exp_I_smul_of_cube_eq_self (su3Lam_cube_eq_self (by decide : (5 : Fin 8) ≠ 7)),
    hcos, hsin, hadamardGateSU3_eq_exp, show (I * (Real.pi / 4 : ℂ)) • su3Lam 5 =
      (I * ((Real.pi / 4 : ℝ) : ℂ)) • su3Lam 5 by push_cast; rfl,
    exp_I_smul_of_cube_eq_self (su3Lam_cube_eq_self (by decide : (5 : Fin 8) ≠ 7)),
    Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Jurdjevic holonomy constraint `exp (dalT • (-dalA + dalP)) = 1` (`L1310`). -/
theorem exp_dalT_jurdjevic_eq_one : exp (dalT • (-dalA + dalP)) = 1 := by
  have hcomb_cube : ∀ a b : ℂ,
      (a • su3Lam 5 + b • su3Lam 0) ^ 3 = (a ^ 2 + b ^ 2) • (a • su3Lam 5 + b • su3Lam 0) := by
    intro a b; ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp only [pow_succ, pow_zero, one_mul, Matrix.mul_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, su3Lam_apply, Fin.reduceEq,
        ↓reduceIte, Fin.isValue, true_and, and_true, or_true, false_and, and_false, or_false,
        false_or, one_ne_zero, zero_ne_one, mul_one, mul_zero, zero_mul, add_zero, zero_add] <;>
      ring
  let a : ℂ := (7 / 8 : ℝ)
  let b : ℂ := (Real.sqrt 15 / 8 : ℝ)
  let M : Matrix (Fin 3) (Fin 3) ℂ := a • su3Lam 5 + b • su3Lam 0
  have hsq15 : ((Real.sqrt 15 : ℝ) : ℂ) ^ 2 = 15 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hM3 : M ^ 3 = M := by
    have hab : a ^ 2 + b ^ 2 = 1 := by dsimp [a, b]; push_cast; ring_nf; rw [hsq15]; norm_num
    rw [hcomb_cube, hab, one_smul]
  have hne : Real.sqrt 15 ≠ 0 := by positivity
  have harg : dalT • (-dalA + dalP) = (2 * Real.pi) • (I • M) := by
    rw [dalT_def, dalA_def, dalP_def, dalOmega_def, neg_smul, neg_neg, rsmul_mat, rsmul_mat]
    simp only [M, smul_add, smul_smul]
    congr 1 <;> congr 1 <;> dsimp only [a, b] <;> push_cast <;>
      field_simp [Complex.ofReal_ne_zero.mpr hne] <;> ring
  rw [harg]; exact exp_two_pi_smul_I_of_cube_eq_self hM3

/-- Jurdjevic product recovers `hadamardGateSU3` (`L1307`). -/
theorem dal_jurdjevic_eq_hadamard :
    exp (dalT • dalA) * exp (dalT • (-dalA + dalP)) = hadamardGateSU3 := by
  rw [exp_dalT_jurdjevic_eq_one, mul_one, exp_dalT_dalA_eq_hadamard]

private lemma ad_lam5_lam0 :
    TauCeti.Lie.continuousCommutator ℂ (su3Lam 5) (I • su3Lam 0) = (1 : ℂ) • su3Lam 4 ∧
    TauCeti.Lie.continuousCommutator ℂ (su3Lam 5) ((1 : ℂ) • su3Lam 4) =
      ((1 : ℝ) : ℂ) ^ 2 • (I • su3Lam 0) := by
  refine ⟨?_, ?_⟩
  · have h0 : ⁅(-I) • su3Lam 5, (-I) • su3Lam 0⁆ = I • su3Lam 4 := by
      rw [← su3TableGen_six, ← su3TableGen_zero, bracket_su3TableGen, su3TableEntry_def]
      simp only [Fin.reduceEq, ↓reduceIte]
    rw [map_smul, comm_of_bracket_neg_I h0, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
      neg_neg, one_smul]
  · have h0 : ⁅(-I) • su3Lam 5, (-I) • su3Lam 4⁆ = (-I) • su3Lam 0 := by
      rw [← su3TableGen_six, ← su3TableGen_five, bracket_su3TableGen, su3TableEntry_def]
      simp only [Fin.reduceEq, ↓reduceIte]
    rw [one_smul, comm_of_bracket_neg_I h0, neg_smul, neg_neg, Complex.ofReal_one, one_pow,
      one_smul]

/-- **D'Alessandro--Albertini optimal Hamiltonian conjugation (`L1429` repaired)**. -/
theorem dal_hamiltonian_conj (t : ℝ) :
    exp (t • dalA) * dalP * exp ((-t) • dalA) =
      Real.cos (dalOmega * t) • (I • su3Lam 0) - Real.sin (dalOmega * t) • (I • su3Lam 4) := by
  let α : ℝ := -(dalOmega * t)
  have hargL : t • dalA = I • ((α : ℂ) • su3Lam 5) := by
    rw [dalA_def, rsmul_mat, neg_smul, smul_neg, smul_smul, ← neg_smul, smul_comm I]
    congr 1; simp only [α]; push_cast; ring
  have hcos : adCos ((α : ℂ) • su3Lam 5) (I • su3Lam 0) =
      Real.cos (dalOmega * t) • (I • su3Lam 0) := by
    simpa [α, Real.cos_neg] using
      adCos_of_ad_pair (1 : ℂ) ad_lam5_lam0.1 ad_lam5_lam0.2 α
  have hsin : I • adSin ((α : ℂ) • su3Lam 5) (I • su3Lam 0) =
      -(Real.sin (dalOmega * t) • (I • su3Lam 4)) := by
    have hs := I_smul_adSin_of_ad_pair one_ne_zero (1 : ℂ) ad_lam5_lam0.1 ad_lam5_lam0.2 α
    simpa [α, Real.sin_neg, rsmul_mat, neg_smul] using hs
  rw [hargL, neg_smul, hargL, dalP_def, exp_I_smul_conj, hcos, hsin, sub_eq_add_neg]

private lemma ad_lam4_lam5 :
    TauCeti.Lie.continuousCommutator ℂ (su3Lam 4) (I • su3Lam 5) = (1 : ℂ) • su3Lam 0 ∧
    TauCeti.Lie.continuousCommutator ℂ (su3Lam 4) ((1 : ℂ) • su3Lam 0) =
      ((1 : ℝ) : ℂ) ^ 2 • (I • su3Lam 5) := by
  refine ⟨?_, ?_⟩
  · have h := comm_of_bracket_I bracket_I_smul_su3Lam_root.2.1
    rw [map_smul, h, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, one_smul]
  · have h := comm_of_bracket_I bracket_I_smul_su3Lam_root.1
    rw [one_smul, h, neg_smul, neg_neg, Complex.ofReal_one, one_pow, one_smul]

/-- **Constant-$\Theta$ Hadamard synthesis (`L1354–L1431`)**. -/
theorem su3_hadamard_constTheta_spec :
    let θ := Real.arccos (7 / 8 : ℝ)
    let Θ₀ := (θ : ℂ) • su3Lam 4
    let Φ := (2 * Real.pi : ℝ) • (I • su3Lam 5)
    let X_K := (I * (Real.pi / 4 : ℂ)) • su3Lam 5
    let U := constThetaKAKTraj dalT Θ₀ Φ
    let H := constThetaHamGen dalT Θ₀ Φ
    I • Θ₀ ∈ su3DalP_mat ∧ Φ ∈ su3DalK_mat ∧
    adCos Θ₀ Φ = ((7 * Real.pi / 4 : ℝ)) • (I • su3Lam 5) ∧
    I • adSin Θ₀ Φ = dalT • dalP ∧
    constThetaTurnRate dalT Θ₀ Φ = -dalA ∧ constThetaDriftP dalT Θ₀ Φ = dalP ∧
    (∀ t : ℝ, H t = Real.cos (dalOmega * t) • (I • su3Lam 0) -
      Real.sin (dalOmega * t) • (I • su3Lam 4)) ∧
    (∀ t : ℝ, U t ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ) ∧
    (∀ t : ℝ, HasDerivAt U (H t * U t) t) ∧
    (∀ t : ℝ, LieAlgebra.Unitary.traceBilinForm (Fin 3) (H t) (H t) / 2 = 1) ∧
    U dalT * (U 0)ᴴ = hadamardGateSU3 ∧ exp (-(adCos Θ₀ Φ)) * exp Φ = exp X_K := by
  intro θ Θ₀ Φ X_K U H
  have hcos : Real.cos θ = 7 / 8 := Real.cos_arccos (by norm_num) (by norm_num)
  have hsin : Real.sin θ = Real.sqrt 15 / 8 := by
    dsimp only [θ]
    rw [Real.sin_arccos, show (1 - (7 / 8 : ℝ) ^ 2) = 15 / 64 by norm_num,
      Real.sqrt_div (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hΘ : I • Θ₀ ∈ su3DalP_mat := by
    rw [show I • Θ₀ = θ • (I • su3Lam 4) by rw [rsmul_mat, smul_comm]]
    exact su3DalP_mat.smul_mem θ (I_smul_su3Lam_mem_su3DalP (Or.inr (Or.inr (Or.inr rfl))))
  have hΦ : Φ ∈ su3DalK_mat :=
    su3DalK_mat.smul_mem (2 * Real.pi) (I_smul_su3Lam_mem_su3DalK (Or.inr (Or.inl rfl)))
  have hadCos : adCos Θ₀ Φ = ((7 * Real.pi / 4 : ℝ)) • (I • su3Lam 5) := by
    have h0 := adCos_of_ad_pair (1 : ℂ) ad_lam4_lam5.1 ad_lam4_lam5.2 θ
    dsimp only [Φ]
    rw [adCos_smul_real, h0, one_mul, hcos, rsmul_mat, rsmul_mat, smul_smul, rsmul_mat]
    congr 1; push_cast; ring
  have hIadSin : I • adSin Θ₀ Φ = dalT • dalP := by
    have h0 := I_smul_adSin_of_ad_pair one_ne_zero (1 : ℂ) ad_lam4_lam5.1 ad_lam4_lam5.2 θ
    dsimp only [Φ]
    rw [adSin_smul_real, smul_comm I (2 * Real.pi), h0, one_mul, div_one, one_smul, hsin,
      dalT_def, dalP_def, rsmul_mat, rsmul_mat, smul_smul]
    congr 1; push_cast; ring
  have hneT : dalT ≠ 0 := by rw [dalT_def]; positivity
  have hΛ : constThetaTurnRate dalT Θ₀ Φ = -dalA := by
    rw [constThetaTurnRate_def, hadCos, dalA_def, dalOmega_def, dalT_def, neg_smul, neg_neg,
      smul_smul, rsmul_mat]
    congr 1; have h15 : Real.sqrt 15 ≠ 0 := by positivity
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr h15,
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hP0 : constThetaDriftP dalT Θ₀ Φ = dalP := by
    rw [constThetaDriftP_def, hIadSin, smul_smul, inv_mul_cancel₀ hneT, one_smul]
  have hH_eq : ∀ t : ℝ, H t =
      Real.cos (dalOmega * t) • (I • su3Lam 0) - Real.sin (dalOmega * t) • (I • su3Lam 4) :=
    fun t ↦ by
      dsimp only [H]
      rw [constThetaHamGen_def, hΛ, hP0, neg_smul, smul_neg, neg_neg, ← neg_smul,
        dal_hamiltonian_conj]
  have hNorm : ∀ t : ℝ, LieAlgebra.Unitary.traceBilinForm (Fin 3) (H t) (H t) / 2 = 1 :=
    fun t ↦ by
      rw [hH_eq t, sub_eq_add_neg, ← neg_smul]
      have horth := traceBilinForm_I_smul_su3Lam
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, horth]
      norm_num; linear_combination Real.cos_sq_add_sin_sq (dalOmega * t)
  have hcomm : Commute (exp Φ) (exp (I • Θ₀)) := by
    rw [exp_two_pi_smul_I_su3Lam (by decide : (5 : Fin 8) ≠ 7)]; exact Commute.one_left _
  have hhol_eq : exp (-(adCos Θ₀ Φ)) * exp Φ = exp X_K := by
    let _ : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℂ) := TauCeti.normedAlgebraRatOfReal
    have hca : Commute (adCos Θ₀ Φ) Φ := by
      rw [hadCos]; exact ((Commute.refl (I • su3Lam 5)).smul_left _).smul_right _
    rw [← exp_add_of_commute hca.neg_left, hadCos]
    congr 1; dsimp only [Φ, X_K]
    rw [rsmul_mat, rsmul_mat, smul_smul, smul_smul, ← neg_smul, ← add_smul]
    congr 1; push_cast; ring
  have hU0_conj : (U 0)ᴴ = exp (-(I • Θ₀)) := by
    obtain ⟨hΘ_su, _⟩ := submod_incl_mem_iff.mp hΘ
    dsimp only [U]
    rw [constThetaKAKTraj_def, neg_zero, zero_smul, zero_div, zero_smul, NormedSpace.exp_zero,
      one_mul, mul_one, ← Matrix.exp_conjTranspose,
      LieAlgebra.Unitary.conjTranspose_eq_neg_of_mem_su hΘ_su]
  exact ⟨hΘ, hΦ, hadCos, hIadSin, hΛ, hP0, hH_eq,
    fun t ↦ (constThetaTraj_mem_specialUnitary su3Dal_isSymmetricDecomposition dalT hΘ hΦ t).2.2.2,
    fun t ↦ hasDerivAt_constThetaKAK dalT Θ₀ Φ t, hNorm,
    by rw [hU0_conj, (constThetaTraj_commutant_holonomy hneT hcomm).1, hhol_eq,
      hadamardGateSU3_eq_exp], hhol_eq⟩

/-- Direct application of `constTheta_control_realizes_cost` to the Hadamard gate on
`(su3DalK, su3DalP)` with `Ω = √2` realizing optimal duration `T = dalT = √15 π / 4`. -/
theorem su3_hadamard_dal_realizes_cost :
    let θ := Real.arccos (7 / 8 : ℝ)
    let Θ₀ := (θ : ℂ) • su3Lam 4
    let Φ := (2 * Real.pi : ℝ) • (I • su3Lam 5)
    let Ω := Real.sqrt 2
    let normSq := fun A : Matrix (Fin 3) (Fin 3) ℂ ↦
      LieAlgebra.Unitary.traceBilinForm (Fin 3) A A
    let L := Real.sqrt (normSq (I • adSin Θ₀ Φ))
    let T := L / Ω
    let U := constThetaKAKTraj T Θ₀ Φ
    let H := constThetaHamGen T Θ₀ Φ
    0 < T ∧ T = dalT ∧
    U 0 ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, H t ∈ su3DalP_mat ∧ normSq (H t) ≤ Ω ^ 2 ∧
      HasDerivAt U (H t * U t) t) ∧
    U T * (U 0)ᴴ = hadamardGateSU3 ∧ Ω * T = L := by
  intro θ Θ₀ Φ Ω normSq L T U H
  rcases su3_hadamard_constTheta_spec with ⟨hΘ, hΦ, _, hIadSin, _, _, _, _, _, _, _, hhol_eq⟩
  have hcomm : Commute (exp Φ) (exp (I • Θ₀)) := by
    rw [exp_two_pi_smul_I_su3Lam (by decide : (5 : Fin 8) ≠ 7)]; exact Commute.one_left _
  have hsin_ne : I • adSin Θ₀ Φ ≠ 0 := by
    rw [hIadSin]; intro h0
    have h01 := congrFun (congrFun h0 0) 1
    have hdalT_ne : dalT ≠ 0 := by rw [dalT_def]; positivity
    simp [dalP_def, su3Lam_apply, Complex.real_smul, hdalT_ne] at h01
  have hT_eq : T = dalT := by
    have hL_eq : L = Real.sqrt 2 * dalT := by
      have hdalT_nn : 0 ≤ dalT := by rw [dalT_def]; positivity
      calc L = Real.sqrt (dalT * (dalT * 2)) := by
              dsimp only [L, normSq]
              rw [hIadSin, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
                dalP_def, traceBilinForm_I_smul_su3Lam]; simp only [↓reduceIte]
        _ = Real.sqrt (2 * dalT ^ 2) := by ring_nf
        _ = Real.sqrt 2 * dalT := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hdalT_nn]
    dsimp only [T, Ω]; rw [hL_eq]; exact mul_div_cancel_left₀ dalT (by positivity)
  obtain ⟨hT, hU0, hCtrl, hHol, hCost⟩ :=
    constTheta_control_realizes_cost su3Dal_isSymmetricDecomposition
      hΘ hΦ hcomm hhol_eq hsin_ne (Ω := Ω) (by positivity)
  exact ⟨hT, hT_eq, hU0, hCtrl, hHol.trans hadamardGateSU3_eq_exp.symm, hCost⟩

end DalessandroAlbertiniAndHadamard

end Papers.arxiv_2404_02358
