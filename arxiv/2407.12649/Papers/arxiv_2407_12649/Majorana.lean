module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cudby, Sergii Strelchuk, "Learning
   Gaussian Operations and the Matchgate Hierarchy", arXiv:2407.12649,
   https://arxiv.org/abs/2407.12649. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jordan–Wigner Majorana Operators, Monomials, Matchgates, and Correlation Matrices

This module formalizes the fermionic operator foundations in Section 1 of Cudby and Strelchuk,
*Learning Gaussian Operations and the Matchgate Hierarchy* (`arXiv:2407.12649`, `main.tex:93-172`).

## Main definitions

* `Papers.arxiv_2407_12649.pauliY`: single-qubit Pauli `Y` operator complementing
  `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`.
* `Papers.arxiv_2407_12649.tensorOp`: `n`-qubit tensor product of single-qubit operators.
* `Papers.arxiv_2407_12649.qubitX`, `qubitY`, `qubitZ`: single-qubit Paulis embedded on qubit `l`.
* `Papers.arxiv_2407_12649.majorana`: Jordan–Wigner Majorana operators `γ_μ` for `μ : Fin (2 * n)`
  (`main.tex:104-106`).
* `Papers.arxiv_2407_12649.majoranaMonomial` and `Papers.arxiv_2407_12649.hermMajorana`:
  ordered Majorana monomials `γ_S` (`main.tex:99`) and Hermitian Majorana monomials `γ̄_S`
  (`main.tex:469`).
* `Papers.arxiv_2407_12649.majoranaCoeff`: normalized basis coefficient `2^{-n} Tr(γ̄_S A)`.
* `Papers.arxiv_2407_12649.matchgate` and `Papers.arxiv_2407_12649.IsMatchgate`: 2-qubit
  matchgates `G(A, B)` (`main.tex:135-153`).
* `Papers.arxiv_2407_12649.correlationMatrix`: fermionic correlation matrix `Γ(ρ)`
  (`main.tex:166-168`).

## Main results

* `majorana_isHermitian`, `majorana_mul_self`, `majorana_anticomm`: canonical Clifford relations.
* `majoranaMonomial_conj_majorana`: `γ_R γ_μ γ_R† = (-1)^{|R| - 1_{μ ∈ R}} γ_μ` (`main.tex:340`).
* `exists_sign_majoranaMonomial_mul`: `γ_S γ_T = ± γ_{S Δ T}` (`main.tex:100`).
* `trace_majoranaMonomial`, `trace_majoranaMonomial_conjTranspose_mul`, `trace_hermMajorana_mul`,
  `matrix_eq_sum_hermMajorana`, `trace_conjTranspose_mul_eq_sum_majoranaCoeff`: Hilbert–Schmidt
  orthogonality, basis expansion, and Parseval identity.
* `correlationMatrix_transpose`, `correlationMatrix_star_of_isHermitian`: skew-symmetry and
  reality of `Γ(ρ)` (`main.tex:170`).
-/

public section

namespace Papers.arxiv_2407_12649

open Matrix Finset Cslib.Quantum

/-- Single-qubit Pauli `Y = [[0, -i], [i, 0]]` on `Bool`. -/
noncomputable def pauliY : Matrix Bool Bool ℂ :=
  fun b c => if b = !c then (if b then Complex.I else -Complex.I) else 0

@[simp] theorem pauliY_apply (b c : Bool) :
    pauliY b c = if b = !c then (if b then Complex.I else -Complex.I) else 0 := by rfl

/-- Pauli `Y` is Hermitian. -/
theorem pauliY_isHermitian : Matrix.IsHermitian pauliY := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply]

/-- Pauli `Y` squares to the identity. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Pauli `Y` is unitary. -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliY_isHermitian.eq,
      pauliY_mul_self]

/-- Pauli `X * Y = i Z`. -/
theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Pauli `Y * X = - (X * Y)`. -/
theorem pauliY_mul_pauliX : pauliY * pauliX = -(pauliX * pauliY) := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- Pauli `Z * Y = - (Y * Z)`. -/
theorem pauliZ_mul_pauliY : pauliZ * pauliY = -(pauliY * pauliZ) := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `n`-qubit tensor product of single-qubit operators acting on `Fin n → Bool`. -/
noncomputable def tensorOp {n : ℕ} (f : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun x y => ∏ j : Fin n, f j (x j) (y j)

@[simp] theorem tensorOp_apply {n : ℕ} (f : Fin n → Matrix Bool Bool ℂ)
    (x y : Fin n → Bool) :
    tensorOp f x y = ∏ j : Fin n, f j (x j) (y j) := by rfl

/-- Tensor product of identities is the `n`-qubit identity matrix. -/
theorem tensorOp_one (n : ℕ) : tensorOp (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst h
    simp [tensorOp]
  · have hne : ∃ j : Fin n, x j ≠ y j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hne with ⟨j, hj⟩
    simp only [tensorOp, Matrix.one_apply, h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Matrix multiplication distributes componentwise across `tensorOp`. -/
theorem tensorOp_mul {n : ℕ} (f g : Fin n → Matrix Bool Bool ℂ) :
    tensorOp f * tensorOp g = tensorOp (fun j => f j * g j) := by
  ext x y
  simp only [Matrix.mul_apply, tensorOp_apply]
  have hsum :
      (∑ z : Fin n → Bool, (∏ j : Fin n, f j (x j) (z j)) * ∏ j : Fin n, g j (z j) (y j)) =
      ∑ z : Fin n → Bool, ∏ j : Fin n, f j (x j) (z j) * g j (z j) (y j) := by
    refine Finset.sum_congr rfl fun z _ => (Finset.prod_mul_distrib).symm
  rw [hsum]
  exact (Fintype.prod_sum (fun j b => f j (x j) b * g j b (y j))).symm

/-- Conjugate transpose distributes componentwise across `tensorOp`. -/
theorem tensorOp_conjTranspose {n : ℕ} (f : Fin n → Matrix Bool Bool ℂ) :
    (tensorOp f)ᴴ = tensorOp (fun j => (f j)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply, tensorOp_apply, star_prod]

/-- Scalar multiplication on a single tensor factor pulls out of `tensorOp`. -/
theorem tensorOp_update_smul {n : ℕ} (f : Fin n → Matrix Bool Bool ℂ)
    (i : Fin n) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    tensorOp (Function.update f i (c • A)) = c • tensorOp (Function.update f i A) := by
  ext x y
  simp only [tensorOp_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp [Function.update_of_ne hji]

/-- A `tensorOp` of unitary single-qubit matrices is unitary. -/
theorem tensorOp_mem_unitaryGroup {n : ℕ} (f : Fin n → Matrix Bool Bool ℂ)
    (hf : ∀ j, f j ∈ Matrix.unitaryGroup Bool ℂ) :
    tensorOp f ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tensorOp_conjTranspose,
      tensorOp_mul]
  have h1 : (fun j => f j * (f j)ᴴ) = fun _ => (1 : Matrix Bool Bool ℂ) := by
    funext j
    have hj := Matrix.mem_unitaryGroup_iff.mp (hf j)
    rwa [Matrix.star_eq_conjTranspose] at hj
  rw [h1, tensorOp_one]

/-- Single-qubit Pauli `X_l` embedded in an `n`-qubit system. -/
noncomputable def qubitX {n : ℕ} (l : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorOp (Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) l pauliX)

/-- Single-qubit Pauli `Y_l` embedded in an `n`-qubit system. -/
noncomputable def qubitY {n : ℕ} (l : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorOp (Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) l pauliY)

/-- Single-qubit Pauli `Z_l` embedded in an `n`-qubit system. -/
noncomputable def qubitZ {n : ℕ} (l : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorOp (Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) l pauliZ)

/-- Conditional tensor-product representation of `X_l`. -/
theorem qubitX_eq_tensorOp {n : ℕ} (l : Fin n) :
    qubitX l = tensorOp (fun j : Fin n => if j = l then pauliX else 1) := by
  rw [qubitX]; congr 1; funext j; by_cases h : j = l <;> simp [h]

/-- Conditional tensor-product representation of `Y_l`. -/
theorem qubitY_eq_tensorOp {n : ℕ} (l : Fin n) :
    qubitY l = tensorOp (fun j : Fin n => if j = l then pauliY else 1) := by
  rw [qubitY]; congr 1; funext j; by_cases h : j = l <;> simp [h]

/-- Conditional tensor-product representation of `Z_l`. -/
theorem qubitZ_eq_tensorOp {n : ℕ} (l : Fin n) :
    qubitZ l = tensorOp (fun j : Fin n => if j = l then pauliZ else 1) := by
  rw [qubitZ]; congr 1; funext j; by_cases h : j = l <;> simp [h]

/-- Left multiplication of a tensor-product operator by `Z_l`. -/
theorem qubitZ_mul_tensorOp {n : ℕ} (l : Fin n) (f : Fin n → Matrix Bool Bool ℂ) :
    qubitZ l * tensorOp f = tensorOp (fun j => if j = l then pauliZ * f j else f j) := by
  rw [qubitZ_eq_tensorOp, tensorOp_mul]
  congr 1; funext j; by_cases h : j = l <;> simp [h]

/-- Bit-flip matrix-entry characterization of single-qubit Pauli `X_l`. -/
theorem qubitX_apply_eq {n : ℕ} (l : Fin n) (x y : Fin n → Bool) :
    qubitX l x y = if x = Function.update y l (!y l) then 1 else 0 := by
  rw [qubitX_eq_tensorOp, tensorOp_apply]
  by_cases hxy : x = Function.update y l (!y l)
  · rw [ite_eq_left hxy]
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hjl : j = l
    · subst hjl
      rw [ite_eq_left rfl, hxy, Function.update_self]
      cases y j <;> simp
    · rw [ite_eq_right hjl, hxy, Function.update_of_ne hjl, Matrix.one_apply_eq]
  · rw [ite_eq_right hxy]
    have hne : ∃ j : Fin n, x j ≠ Function.update y l (!y l) j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hne with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hjl : j = l
    · subst hjl
      rw [ite_eq_left rfl]
      rw [Function.update_self] at hj
      cases hx : x j <;> cases hy : y j <;> simp_all
    · rw [ite_eq_right hjl]
      rw [Function.update_of_ne hjl] at hj
      exact Matrix.one_apply_ne hj

/-- Diagonal matrix-entry characterization of single-qubit Pauli `Z_l`. -/
theorem qubitZ_apply_eq {n : ℕ} (l : Fin n) (x y : Fin n → Bool) :
    qubitZ l x y = if x = y then (if x l then (-1 : ℂ) else 1) else 0 := by
  rw [qubitZ_eq_tensorOp, tensorOp_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, Finset.prod_eq_single l]
    · rw [ite_eq_left rfl]; cases x l <;> simp
    · intro j _ hjl; rw [ite_eq_right hjl, Matrix.one_apply_eq]
    · intro h; exact absurd (Finset.mem_univ l) h
  · rw [ite_eq_right hxy]
    have hne : ∃ j : Fin n, x j ≠ y j := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    rcases hne with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    by_cases hjl : j = l
    · subst hjl; rw [ite_eq_left rfl]; cases hx : x j <;> cases hy : y j <;> simp_all
    · rw [ite_eq_right hjl]; exact Matrix.one_apply_ne hj

/-- `qubitX l` is Hermitian. -/
theorem qubitX_isHermitian {n : ℕ} (l : Fin n) : Matrix.IsHermitian (qubitX l) := by
  rw [Matrix.IsHermitian, qubitX, tensorOp_conjTranspose]
  congr 1; funext j
  by_cases h : j = l
  · subst h; simp [pauliX_isHermitian.eq]
  · simp [h]

/-- `qubitZ l` is Hermitian. -/
theorem qubitZ_isHermitian {n : ℕ} (l : Fin n) : Matrix.IsHermitian (qubitZ l) := by
  rw [Matrix.IsHermitian, qubitZ, tensorOp_conjTranspose]
  congr 1; funext j
  by_cases h : j = l
  · subst h; simp [pauliZ_isHermitian.eq]
  · simp [h]

/-- `qubitX l` squares to the identity. -/
theorem qubitX_mul_self {n : ℕ} (l : Fin n) : qubitX l * qubitX l = 1 := by
  rw [qubitX, tensorOp_mul]
  have h1 : (fun j => Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) l pauliX j *
      Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) l pauliX j) = fun _ => 1 := by
    funext j
    by_cases h : j = l
    · subst h; simp [pauliX_mul_self]
    · simp [h]
  rw [h1, tensorOp_one]

/-- `qubitX l` is unitary. -/
theorem qubitX_mem_unitaryGroup {n : ℕ} (l : Fin n) :
    qubitX l ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (qubitX_isHermitian l).eq,
      qubitX_mul_self]

/-- Single-qubit tensor factor of the Jordan–Wigner Majorana operator `γ_μ` at qubit `j`. -/
noncomputable def majoranaFactor {n : ℕ} (μ : Fin (2 * n)) (j : Fin n) :
    Matrix Bool Bool ℂ :=
  if j.val < μ.val / 2 then pauliZ
  else if j.val = μ.val / 2 then (if μ.val % 2 = 0 then pauliX else pauliY)
  else 1

/-- Jordan–Wigner Majorana operator `γ_μ` (`main.tex:104-106`), 0-indexed by `μ : Fin (2 * n)`:
`γ_{2l} = (∏_{i < l} Z_i) X_l` and `γ_{2l+1} = (∏_{i < l} Z_i) Y_l`. -/
noncomputable def majorana {n : ℕ} (μ : Fin (2 * n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  tensorOp (majoranaFactor μ)

/-- Every Majorana operator `γ_μ` is a tensor product of single-qubit Paulis `{I, X, Y, Z}`
(`main.tex:104-106`). -/
theorem majorana_eq_tensorOp_pauli {n : ℕ} (μ : Fin (2 * n)) :
    ∃ f : Fin n → Matrix Bool Bool ℂ,
      (∀ j, f j = 1 ∨ f j = pauliX ∨ f j = pauliY ∨ f j = pauliZ) ∧
      majorana μ = tensorOp f := by
  refine ⟨majoranaFactor μ, fun j => ?_, rfl⟩
  dsimp only [majoranaFactor]
  split_ifs
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inl rfl

/-- Explicit Jordan–Wigner tensor formula for even Majorana generators `γ_{2l}` (`main.tex:104`). -/
theorem majorana_even_eq {n : ℕ} (l : Fin n) :
    majorana ⟨2 * l.val, by omega⟩ =
      tensorOp (fun j : Fin n =>
        if j.val < l.val then pauliZ else if j = l then pauliX else 1) := by
  rw [majorana]; congr 1; funext j; dsimp only [majoranaFactor]
  have hdiv : (2 * l.val) / 2 = l.val := by omega
  have hmod : (2 * l.val) % 2 = 0 := by omega
  simp only [hdiv, hmod, ↓reduceIte]
  by_cases hlt : j.val < l.val
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    by_cases hjl : j = l
    · subst hjl; simp
    · have hjne : j.val ≠ l.val := fun h => hjl (Fin.ext h)
      simp [hjl, hjne]

/-- Jordan–Wigner inversion for `X_l`: `(∏_{j < l} Z_j) γ_{2l} = X_l` (`main.tex:104`). -/
theorem prod_pauliZ_lt_mul_majorana_even {n : ℕ} (l : Fin n) :
    tensorOp (fun j : Fin n => if j.val < l.val then pauliZ else 1) *
      majorana ⟨2 * l.val, by omega⟩ = qubitX l := by
  rw [majorana_even_eq, tensorOp_mul, qubitX_eq_tensorOp]
  congr 1; funext j
  by_cases hjl : j = l
  · subst hjl; simp
  · by_cases hlt : j.val < l.val
    · simp [hlt, hjl, pauliZ_mul_self]
    · simp [hlt, hjl]

/-- Jordan–Wigner inversion for `Y_l`: `(∏_{j < l} Z_j) γ_{2l+1} = Y_l` (`main.tex:105`). -/
theorem prod_pauliZ_lt_mul_majorana_odd {n : ℕ} (l : Fin n) :
    tensorOp (fun j : Fin n => if j.val < l.val then pauliZ else 1) *
      majorana ⟨2 * l.val + 1, by omega⟩ = qubitY l := by
  rw [majorana, tensorOp_mul, qubitY]
  congr 1; funext j; dsimp only [majoranaFactor]
  have hdiv : (2 * l.val + 1) / 2 = l.val := by omega
  have hmod : (2 * l.val + 1) % 2 ≠ 0 := by omega
  simp only [hdiv, hmod, ↓reduceIte]
  by_cases hjl : j = l
  · subst hjl; simp
  · have hjne : j.val ≠ l.val := fun h => hjl (Fin.ext h)
    simp only [hjne, ↓reduceIte, Function.update_of_ne hjl]
    split_ifs
    · exact pauliZ_mul_self
    · simp

/-- Diagonal entries of ordered Majorana products `γ_a γ_b` (`a < b`): nonzero iff `a` and `b`
belong to the same fermionic mode `⌊a/2⌋ = ⌊b/2⌋`, in which case
`(γ_a γ_b)_{x,x} = i (-1)^{x_{⌊a/2⌋}}`. -/
theorem majorana_mul_diag_of_lt {n : ℕ} {a b : Fin (2 * n)} (hab : a < b)
    (x : Fin n → Bool) :
    (majorana a * majorana b) x x =
      if a.val / 2 = b.val / 2 then
        Complex.I * (if x ⟨a.val / 2, by omega⟩ then (-1 : ℂ) else 1)
      else 0 := by
  rw [majorana, majorana, tensorOp_mul, tensorOp_apply]
  by_cases hq : a.val / 2 = b.val / 2
  · rw [ite_eq_left hq]
    have ha_even : a.val % 2 = 0 := by have := Fin.lt_def.mp hab; omega
    have hb_odd : b.val % 2 ≠ 0 := by have := Fin.lt_def.mp hab; omega
    let l : Fin n := ⟨a.val / 2, by omega⟩
    rw [Finset.prod_eq_single l]
    · have hf_a : majoranaFactor a l = pauliX := by
        dsimp only [majoranaFactor, l]
        have hlt : ¬(a.val / 2 < a.val / 2) := Nat.lt_irrefl _
        rw [ite_eq_right hlt, ite_eq_left rfl, ite_eq_left ha_even]
      have hf_b : majoranaFactor b l = pauliY := by
        dsimp only [majoranaFactor, l]
        have hlt : ¬(a.val / 2 < b.val / 2) := by omega
        rw [ite_eq_right hlt, ite_eq_left hq, ite_eq_right hb_odd]
      rw [hf_a, hf_b, pauliX_mul_pauliY, Matrix.smul_apply, smul_eq_mul]
      cases hxl : x l <;> simp
    · intro j _ hjl
      have hjne : j.val ≠ a.val / 2 := fun h => hjl (Fin.ext h)
      have hjb : j.val ≠ b.val / 2 := by omega
      by_cases hjlt : j.val < a.val / 2
      · have hjltb : j.val < b.val / 2 := by omega
        have hfa : majoranaFactor a j = pauliZ := by
          dsimp only [majoranaFactor]; rw [ite_eq_left hjlt]
        have hfb : majoranaFactor b j = pauliZ := by
          dsimp only [majoranaFactor]; rw [ite_eq_left hjltb]
        rw [hfa, hfb, pauliZ_mul_self, Matrix.one_apply_eq]
      · have hjltb : ¬(j.val < b.val / 2) := by omega
        have hfa : majoranaFactor a j = 1 := by
          dsimp only [majoranaFactor]; rw [ite_eq_right hjlt, ite_eq_right hjne]
        have hfb : majoranaFactor b j = 1 := by
          dsimp only [majoranaFactor]; rw [ite_eq_right hjltb, ite_eq_right hjb]
        rw [hfa, hfb, mul_one, Matrix.one_apply_eq]
    · intro h; exact absurd (Finset.mem_univ l) h
  · rw [ite_eq_right hq]
    have hlt_q : a.val / 2 < b.val / 2 := by have := Fin.lt_def.mp hab; omega
    let q : Fin n := ⟨b.val / 2, by omega⟩
    refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
    have hfa : majoranaFactor a q = 1 := by
      dsimp only [majoranaFactor, q]
      have h1 : ¬(b.val / 2 < a.val / 2) := by omega
      have h2 : b.val / 2 ≠ a.val / 2 := by omega
      rw [ite_eq_right h1, ite_eq_right h2]
    have hfb : majoranaFactor b q = if b.val % 2 = 0 then pauliX else pauliY := by
      dsimp only [majoranaFactor, q]
      have h1 : ¬(b.val / 2 < b.val / 2) := Nat.lt_irrefl _
      rw [ite_eq_right h1, ite_eq_left rfl]
    rw [hfa, hfb, one_mul]
    split_ifs <;> cases x q <;> simp

/-- Every Majorana operator is Hermitian (`main.tex:98`). -/
theorem majorana_isHermitian {n : ℕ} (μ : Fin (2 * n)) :
    Matrix.IsHermitian (majorana μ) := by
  rw [Matrix.IsHermitian, majorana, tensorOp_conjTranspose]
  congr 1; funext j
  dsimp only [majoranaFactor]
  split_ifs
  · exact pauliZ_isHermitian.eq
  · exact pauliX_isHermitian.eq
  · exact pauliY_isHermitian.eq
  · simp

/-- Conjugate transpose of a Majorana operator is itself. -/
@[simp] theorem majorana_conjTranspose {n : ℕ} (μ : Fin (2 * n)) :
    (majorana μ)ᴴ = majorana μ :=
  (majorana_isHermitian μ).eq

/-- Every Majorana operator squares to the identity (`main.tex:98`). -/
@[simp] theorem majorana_mul_self {n : ℕ} (μ : Fin (2 * n)) :
    majorana μ * majorana μ = 1 := by
  rw [majorana, tensorOp_mul]
  have h1 : (fun j => majoranaFactor μ j * majoranaFactor μ j) = fun _ => 1 := by
    funext j
    dsimp only [majoranaFactor]
    split_ifs
    · exact pauliZ_mul_self
    · exact pauliX_mul_self
    · exact pauliY_mul_self
    · simp
  rw [h1, tensorOp_one]

/-- Every Majorana operator is unitary. -/
theorem majorana_mem_unitaryGroup {n : ℕ} (μ : Fin (2 * n)) :
    majorana μ ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, majorana_conjTranspose,
      majorana_mul_self]

/-- Distinct Majorana operators anticommute: `γ_μ γ_ν = - γ_ν γ_μ` (`main.tex:98`). -/
theorem majorana_anticomm {n : ℕ} {μ ν : Fin (2 * n)} (h : μ ≠ ν) :
    majorana μ * majorana ν = -(majorana ν * majorana μ) := by
  suffices hlt : ∀ {a b : Fin (2 * n)}, a < b →
      majorana a * majorana b = -(majorana b * majorana a) by
    rcases lt_or_gt_of_ne h with h1 | h2
    · exact hlt h1
    · rw [hlt h2, neg_neg]
  intro a b hab
  have ha_lt : a.val / 2 < n := by omega
  let l : Fin n := ⟨a.val / 2, ha_lt⟩
  rw [majorana, majorana, tensorOp_mul, tensorOp_mul]
  have hfactor : (fun j => majoranaFactor a j * majoranaFactor b j) =
      Function.update (fun j => majoranaFactor b j * majoranaFactor a j) l
        ((-1 : ℂ) • (majoranaFactor b l * majoranaFactor a l)) := by
    funext j
    by_cases hjl : j = l
    · subst hjl
      simp only [Function.update_self, neg_smul, one_smul]
      dsimp only [majoranaFactor, l]
      have hdiv_le : a.val / 2 ≤ b.val / 2 := Nat.div_le_div_right (le_of_lt hab)
      rcases lt_or_eq_of_le hdiv_le with hdiv_lt | hdiv_eq
      · simp only [lt_irrefl, ↓reduceIte, hdiv_lt]
        split_ifs
        · rw [pauliZ_mul_pauliX, neg_neg]
        · rw [pauliZ_mul_pauliY, neg_neg]
      · have hamod : a.val % 2 = 0 := by omega
        have hbmod : b.val % 2 ≠ 0 := by omega
        simp only [lt_irrefl, ↓reduceIte, hdiv_eq, hamod, hbmod]
        rw [pauliY_mul_pauliX, neg_neg]
    · simp only [Function.update_of_ne hjl]
      have hjne : j.val ≠ a.val / 2 := fun heq => hjl (Fin.ext heq)
      dsimp only [majoranaFactor]
      have hdiv_le : a.val / 2 ≤ b.val / 2 := Nat.div_le_div_right (le_of_lt hab)
      by_cases h1 : j.val < a.val / 2
      · have h2 : j.val < b.val / 2 := lt_of_lt_of_le h1 hdiv_le
        simp [h1, h2]
      · simp [h1, hjne]
  rw [hfactor, tensorOp_update_smul, Function.update_eq_self]
  simp

/-- Anticommutator relation `γ_μ γ_ν + γ_ν γ_μ = 2 δ_{μν} I`. -/
theorem majorana_anticommutator {n : ℕ} (μ ν : Fin (2 * n)) :
    majorana μ * majorana ν + majorana ν * majorana μ =
      (if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  by_cases h : μ = ν
  · subst h
    simp [two_smul]
  · simp [h, majorana_anticomm h]

/-- Adjacent Majorana pairs yield Pauli `Z`: `γ_{2l} γ_{2l+1} = i Z_l` (`main.tex:268`). -/
theorem majorana_pair_mul {n : ℕ} (l : Fin n) :
    majorana ⟨2 * l.val, by omega⟩ * majorana ⟨2 * l.val + 1, by omega⟩ =
      Complex.I • qubitZ l := by
  rw [majorana, majorana, tensorOp_mul, qubitZ]
  have hf :
      (fun j => majoranaFactor ⟨2 * l.val, by omega⟩ j *
        majoranaFactor ⟨2 * l.val + 1, by omega⟩ j) =
      Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) l (Complex.I • pauliZ) := by
    funext j
    by_cases hjl : j = l
    · subst hjl
      simp only [Function.update_self, majoranaFactor]
      have h1 : (2 * j.val) / 2 = j.val := by omega
      have h2 : (2 * j.val + 1) / 2 = j.val := by omega
      have h3 : (2 * j.val) % 2 = 0 := by omega
      simp [h1, h2, h3, pauliX_mul_pauliY]
    · simp only [Function.update_of_ne hjl, majoranaFactor]
      have h1 : (2 * l.val) / 2 = l.val := by omega
      have h2 : (2 * l.val + 1) / 2 = l.val := by omega
      have hjne : j.val ≠ l.val := fun heq => hjl (Fin.ext heq)
      simp only [h1, h2, hjne, ↓reduceIte]
      split_ifs
      · exact pauliZ_mul_self
      · simp
  rw [hf, tensorOp_update_smul]

/-- Product of Majorana operators along a list of indices. -/
noncomputable def majoranaListProd {n : ℕ} (L : List (Fin (2 * n))) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (L.map majorana).prod

@[simp] theorem majoranaListProd_nil (n : ℕ) :
    majoranaListProd ([] : List (Fin (2 * n))) = 1 := by rfl

@[simp] theorem majoranaListProd_cons {n : ℕ} (μ : Fin (2 * n)) (L : List (Fin (2 * n))) :
    majoranaListProd (μ :: L) = majorana μ * majoranaListProd L := by rfl

theorem majoranaListProd_append {n : ℕ} (L₁ L₂ : List (Fin (2 * n))) :
    majoranaListProd (L₁ ++ L₂) = majoranaListProd L₁ * majoranaListProd L₂ := by
  simp [majoranaListProd]

theorem majoranaListProd_mem_unitaryGroup {n : ℕ} (L : List (Fin (2 * n))) :
    majoranaListProd L ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  induction L with
  | nil => exact one_mem _
  | cons μ L ih =>
    rw [majoranaListProd_cons]
    exact mul_mem (majorana_mem_unitaryGroup μ) ih

/-- Permuting a list of Majorana indices multiplies the product by `±1`. -/
theorem exists_sign_majoranaListProd_perm {n : ℕ} {L₁ L₂ : List (Fin (2 * n))}
    (h : List.Perm L₁ L₂) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ majoranaListProd L₁ = (s : ℂ) • majoranaListProd L₂ := by
  induction h with
  | nil => exact ⟨1, Or.inl rfl, by simp⟩
  | cons x _ ih =>
    rcases ih with ⟨s, hs, heq⟩
    exact ⟨s, hs, by simp [heq]⟩
  | swap x y l =>
    by_cases hxy : x = y
    · subst hxy
      exact ⟨1, Or.inl rfl, by simp⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      simp only [majoranaListProd_cons, Int.cast_neg, Int.cast_one, neg_one_smul, ← mul_assoc]
      rw [majorana_anticomm (Ne.symm hxy), neg_mul]
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨s₁, hs₁, h₁⟩
    rcases ih₂ with ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, ?_, ?_⟩
    · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp
    · rw [h₁, h₂, smul_smul, Int.cast_mul]

/-- Ordered Majorana monomial `γ_S` (`main.tex:99`), multiplying `γ_μ` for `μ ∈ S` in increasing
order. -/
noncomputable def majoranaMonomial {n : ℕ} (S : Finset (Fin (2 * n))) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  majoranaListProd (S.sort (· ≤ ·))

/-- `majoranaMonomial S` equals the list product along `S.sort (· ≤ ·)`. -/
theorem majoranaMonomial_eq_listProd {n : ℕ} (S : Finset (Fin (2 * n))) :
    majoranaMonomial S = majoranaListProd (S.sort (· ≤ ·)) := by rfl

@[simp] theorem majoranaMonomial_empty (n : ℕ) :
    majoranaMonomial (∅ : Finset (Fin (2 * n))) = 1 := by
  simp [majoranaMonomial]

@[simp] theorem majoranaMonomial_singleton {n : ℕ} (μ : Fin (2 * n)) :
    majoranaMonomial ({μ} : Finset (Fin (2 * n))) = majorana μ := by
  simp [majoranaMonomial]

/-- Every Majorana monomial is unitary. -/
theorem majoranaMonomial_mem_unitaryGroup {n : ℕ} (S : Finset (Fin (2 * n))) :
    majoranaMonomial S ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  majoranaListProd_mem_unitaryGroup _

/-- Pairwise product `γ_a γ_b` for `a < b` equals `γ_{a,b}`. -/
theorem majoranaMonomial_pair {n : ℕ} {a b : Fin (2 * n)} (hab : a < b) :
    majoranaMonomial ({a, b} : Finset (Fin (2 * n))) = majorana a * majorana b := by
  have hsort : ({a, b} : Finset (Fin (2 * n))).sort (· ≤ ·) = [a, b] := by
    have hperm : List.Perm (({a, b} : Finset (Fin (2 * n))).sort (· ≤ ·)) [a, b] := by
      have hnd : ([a, b] : List (Fin (2 * n))).Nodup := by simp [ne_of_lt hab]
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr fun x => ?_
      simp
    exact hperm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) (Finset.pairwise_sort _ _)
      (by simp [le_of_lt hab])
  simp [majoranaMonomial, hsort]

private theorem majorana_mul_listProd_nodup {n : ℕ} (μ : Fin (2 * n)) :
    ∀ (L : List (Fin (2 * n))), L.Nodup →
      majorana μ * majoranaListProd L =
        ((-1 : ℂ) ^ (L.length - if μ ∈ L then 1 else 0)) • (majoranaListProd L * majorana μ)
  | [], _ => by simp
  | a :: L, hnd => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨haL, hndL⟩
    rw [majoranaListProd_cons]
    by_cases hμa : μ = a
    · subst hμa
      have hnotmem : μ ∉ L := haL
      have ih := majorana_mul_listProd_nodup μ L hndL
      simp only [hnotmem, ↓reduceIte, Nat.sub_zero] at ih
      calc
        majorana μ * (majorana μ * majoranaListProd L)
            = majorana μ * ((-1 : ℂ) ^ L.length • (majoranaListProd L * majorana μ)) := by
              rw [ih]
        _ = (-1 : ℂ) ^ L.length • (majorana μ * majoranaListProd L * majorana μ) := by
          simp [mul_assoc]
        _ = (-1 : ℂ) ^ ((μ :: L).length - if μ ∈ μ :: L then 1 else 0) •
            (majorana μ * majoranaListProd L * majorana μ) := by simp
    · have ih := majorana_mul_listProd_nodup μ L hndL
      have hlen : (a :: L).length - (if μ ∈ a :: L then 1 else 0) =
          (L.length - if μ ∈ L then 1 else 0) + 1 := by
        simp only [List.length_cons, List.mem_cons, hμa, false_or]
        by_cases hμL : μ ∈ L
        · have hpos : 0 < L.length := List.length_pos_of_mem hμL
          simp [hμL]; omega
        · simp [hμL]
      rw [hlen, pow_succ, ← mul_assoc, majorana_anticomm hμa, neg_mul, mul_assoc, ih]
      simp [mul_assoc]

/-- Commutation sign of `γ_μ` past `γ_S`:
`γ_μ γ_S γ_μ = (-1)^{|S| - 1_{μ ∈ S}} γ_S`. -/
theorem majorana_conj_majoranaMonomial {n : ℕ} (μ : Fin (2 * n)) (S : Finset (Fin (2 * n))) :
    majorana μ * majoranaMonomial S * majorana μ =
      ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) • majoranaMonomial S := by
  have hnd := Finset.sort_nodup S (· ≤ ·)
  have h := majorana_mul_listProd_nodup μ (S.sort (· ≤ ·)) hnd
  have hlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort _
  have hmem : μ ∈ S.sort (· ≤ ·) ↔ μ ∈ S := Finset.mem_sort _
  simp only [hlen, hmem] at h
  rw [majoranaMonomial, h, Matrix.smul_mul, mul_assoc, majorana_mul_self, mul_one]

/-- Conjugating `γ_μ` by `γ_R` flips the sign according to `|R|` and `μ ∈ R` (`main.tex:340`):
`γ_R γ_μ γ_R† = (-1)^{|R| - 1_{μ ∈ R}} γ_μ`. -/
theorem majoranaMonomial_conj_majorana {n : ℕ} (R : Finset (Fin (2 * n))) (μ : Fin (2 * n)) :
    majoranaMonomial R * majorana μ * (majoranaMonomial R)ᴴ =
      ((-1 : ℂ) ^ (R.card - if μ ∈ R then 1 else 0)) • majorana μ := by
  have hnd := Finset.sort_nodup R (· ≤ ·)
  have h := majorana_mul_listProd_nodup μ (R.sort (· ≤ ·)) hnd
  have hlen : (R.sort (· ≤ ·)).length = R.card := Finset.length_sort _
  have hmem : μ ∈ R.sort (· ≤ ·) ↔ μ ∈ R := Finset.mem_sort _
  simp only [hlen, hmem] at h
  have hunit : majoranaMonomial R * (majoranaMonomial R)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (majoranaMonomial_mem_unitaryGroup R)
  have hmul : majoranaMonomial R * majorana μ =
      ((-1 : ℂ) ^ (R.card - if μ ∈ R then 1 else 0)) • (majorana μ * majoranaMonomial R) := by
    have hsq : ((-1 : ℂ) ^ (R.card - if μ ∈ R then 1 else 0)) *
        ((-1 : ℂ) ^ (R.card - if μ ∈ R then 1 else 0)) = 1 := by
      rw [← mul_pow]; norm_num
    rw [majoranaMonomial, h, smul_smul, hsq, one_smul]
  rw [hmul, Matrix.smul_mul, mul_assoc, hunit, mul_one]

private theorem majoranaListProd_reverse_nodup {n : ℕ} :
    ∀ (L : List (Fin (2 * n))), L.Nodup →
      majoranaListProd L.reverse =
        ((-1 : ℂ) ^ (L.length * (L.length - 1) / 2)) • majoranaListProd L
  | [], _ => by simp
  | a :: L, hnd => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨haL, hndL⟩
    rw [List.reverse_cons, majoranaListProd_append, majoranaListProd_cons, majoranaListProd_nil,
        mul_one, majoranaListProd_reverse_nodup L hndL, Matrix.smul_mul, majoranaListProd_cons]
    have hcomm := majorana_mul_listProd_nodup a L hndL
    simp only [haL, ↓reduceIte, Nat.sub_zero] at hcomm
    have hswap : majoranaListProd L * majorana a =
        ((-1 : ℂ) ^ L.length) • (majorana a * majoranaListProd L) := by
      have hsq : (-1 : ℂ) ^ L.length * (-1 : ℂ) ^ L.length = 1 := by
        rw [← mul_pow]; norm_num
      rw [hcomm, smul_smul, hsq, one_smul]
    rw [hswap, smul_smul, ← pow_add]
    congr 2
    cases L with
    | nil => simp
    | cons b L' =>
      simp only [List.length_cons, Nat.add_sub_cancel]
      have h1 : (L'.length + 1 + 1) * (L'.length + 1) =
          (L'.length + 1) * L'.length + 2 * (L'.length + 1) := by ring
      rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

private theorem majoranaListProd_conjTranspose {n : ℕ} :
    ∀ (L : List (Fin (2 * n))), (majoranaListProd L)ᴴ = majoranaListProd L.reverse
  | [] => by simp
  | a :: L => by
    rw [majoranaListProd_cons, Matrix.conjTranspose_mul, majorana_conjTranspose,
        List.reverse_cons, majoranaListProd_append, majoranaListProd_cons, majoranaListProd_nil,
        mul_one, majoranaListProd_conjTranspose L]

/-- Conjugate transpose of a Majorana monomial: `γ_S† = (-1)^{|S|(|S|-1)/2} γ_S`. -/
theorem majoranaMonomial_conjTranspose {n : ℕ} (S : Finset (Fin (2 * n))) :
    (majoranaMonomial S)ᴴ =
      ((-1 : ℂ) ^ (S.card * (S.card - 1) / 2)) • majoranaMonomial S := by
  rw [majoranaMonomial, majoranaListProd_conjTranspose,
      majoranaListProd_reverse_nodup _ (Finset.sort_nodup S (· ≤ ·)), Finset.length_sort]

/-- Hermitian Majorana monomial `γ̄_S = i^{|S|(|S|-1)/2} γ_S` (`main.tex:469`). -/
noncomputable def hermMajorana {n : ℕ} (S : Finset (Fin (2 * n))) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (Complex.I ^ (S.card * (S.card - 1) / 2)) • majoranaMonomial S

@[simp] theorem hermMajorana_empty (n : ℕ) :
    hermMajorana (∅ : Finset (Fin (2 * n))) = 1 := by
  simp [hermMajorana]

@[simp] theorem hermMajorana_singleton {n : ℕ} (μ : Fin (2 * n)) :
    hermMajorana ({μ} : Finset (Fin (2 * n))) = majorana μ := by
  simp [hermMajorana]

/-- Every `γ̄_S` is Hermitian (`main.tex:469`). -/
theorem hermMajorana_isHermitian {n : ℕ} (S : Finset (Fin (2 * n))) :
    Matrix.IsHermitian (hermMajorana S) := by
  rw [Matrix.IsHermitian, hermMajorana, Matrix.conjTranspose_smul,
      majoranaMonomial_conjTranspose, smul_smul]
  congr 1
  have hstar : star (Complex.I ^ (S.card * (S.card - 1) / 2)) =
      (-Complex.I) ^ (S.card * (S.card - 1) / 2) := by
    rw [star_pow, Complex.star_def, Complex.conj_I]
  rw [hstar, ← mul_pow]
  have hneg : (-Complex.I) * (-1 : ℂ) = Complex.I := by ring
  rw [hneg]

@[simp] theorem hermMajorana_conjTranspose {n : ℕ} (S : Finset (Fin (2 * n))) :
    (hermMajorana S)ᴴ = hermMajorana S :=
  (hermMajorana_isHermitian S).eq

/-- Every `γ̄_S` is unitary. -/
theorem hermMajorana_mem_unitaryGroup {n : ℕ} (S : Finset (Fin (2 * n))) :
    hermMajorana S ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hermMajorana,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h1 : Complex.I ^ (S.card * (S.card - 1) / 2) *
      star (Complex.I ^ (S.card * (S.card - 1) / 2)) = 1 := by
    rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I]
    simp
  rw [h1, one_smul]
  have hu := Matrix.mem_unitaryGroup_iff.mp (majoranaMonomial_mem_unitaryGroup S)
  rwa [Matrix.star_eq_conjTranspose] at hu

/-- Every `γ̄_S` squares to the identity. -/
@[simp] theorem hermMajorana_mul_self {n : ℕ} (S : Finset (Fin (2 * n))) :
    hermMajorana S * hermMajorana S = 1 := by
  have hu := Matrix.mem_unitaryGroup_iff.mp (hermMajorana_mem_unitaryGroup S)
  rw [Matrix.star_eq_conjTranspose, hermMajorana_conjTranspose] at hu
  exact hu

/-- Commutation sign of `γ_μ` with `γ̄_S`. -/
theorem majorana_conj_hermMajorana {n : ℕ} (μ : Fin (2 * n)) (S : Finset (Fin (2 * n))) :
    majorana μ * hermMajorana S * majorana μ =
      ((-1 : ℂ) ^ (S.card - if μ ∈ S then 1 else 0)) • hermMajorana S := by
  rw [hermMajorana, Matrix.mul_smul, Matrix.smul_mul, majorana_conj_majoranaMonomial,
      smul_comm]

/-- For every nonempty `S ⊆ [2n]`, there exists a Majorana generator `γ_μ` anticommuting
with `γ_S`. -/
theorem exists_majorana_anticomm_monomial {n : ℕ} {S : Finset (Fin (2 * n))}
    (hS : S.Nonempty) :
    ∃ μ : Fin (2 * n), majorana μ * majoranaMonomial S * majorana μ = -(majoranaMonomial S) := by
  by_cases heven : Even S.card
  · rcases hS with ⟨μ, hμ⟩
    refine ⟨μ, ?_⟩
    rw [majorana_conj_majoranaMonomial, ite_eq_left hμ]
    rcases heven with ⟨k, hk⟩
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨μ, hμ⟩
    have hodd : Odd (S.card - 1) := ⟨k - 1, by omega⟩
    rw [hodd.neg_one_pow, neg_one_smul]
  · have hodd : Odd S.card := Nat.not_even_iff_odd.mp heven
    have hcard_lt : S.card < Fintype.card (Fin (2 * n)) := by
      have hle : S.card ≤ 2 * n := by
        simpa using Finset.card_le_univ S
      have hne : S.card ≠ 2 * n := fun heq => heven ⟨n, by omega⟩
      simp only [Fintype.card_fin]
      omega
    have hne_univ : S ≠ Finset.univ := by
      intro huniv
      rw [huniv, Finset.card_univ] at hcard_lt
      exact lt_irrefl _ hcard_lt
    have hcompl : Sᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
      exact hne_univ
    rcases hcompl with ⟨μ, hμ⟩
    have hμS : μ ∉ S := Finset.mem_compl.mp hμ
    refine ⟨μ, ?_⟩
    rw [majorana_conj_majoranaMonomial, ite_eq_right hμS, Nat.sub_zero, hodd.neg_one_pow,
        neg_one_smul]

/-- Trace of any Majorana monomial (`main.tex:225`): `Tr(γ_S) = 2^n` if `S = ∅` and `0`
otherwise. -/
theorem trace_majoranaMonomial {n : ℕ} (S : Finset (Fin (2 * n))) :
    Matrix.trace (majoranaMonomial S) = if S = ∅ then (2 ^ n : ℂ) else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp [Matrix.trace_one, Fintype.card_pi]
  · simp only [hS, ↓reduceIte]
    rcases exists_majorana_anticomm_monomial (Finset.nonempty_iff_ne_empty.mpr hS) with ⟨μ, hμ⟩
    have htr : Matrix.trace (majorana μ * majoranaMonomial S * majorana μ) =
        Matrix.trace (majoranaMonomial S) := by
      rw [Matrix.trace_mul_cycle, majorana_mul_self, one_mul]
    rw [hμ, Matrix.trace_neg] at htr
    have h2 : (2 : ℂ) * Matrix.trace (majoranaMonomial S) = 0 := by
      calc
        (2 : ℂ) * Matrix.trace (majoranaMonomial S)
            = Matrix.trace (majoranaMonomial S) + Matrix.trace (majoranaMonomial S) := by ring
        _ = -(Matrix.trace (majoranaMonomial S)) + Matrix.trace (majoranaMonomial S) := by
            rw [htr]
        _ = 0 := neg_add_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Trace of any Hermitian Majorana monomial `γ̄_S`. -/
theorem trace_hermMajorana {n : ℕ} (S : Finset (Fin (2 * n))) :
    Matrix.trace (hermMajorana S) = if S = ∅ then (2 ^ n : ℂ) else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp [Matrix.trace_one, Fintype.card_pi]
  · simp [hermMajorana, Matrix.trace_smul, trace_majoranaMonomial, hS]

private theorem exists_sign_majoranaMonomial_mul_majorana {n : ℕ}
    (S : Finset (Fin (2 * n))) (μ : Fin (2 * n)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      majoranaMonomial S * majorana μ = (s : ℂ) • majoranaMonomial (symmDiff S {μ}) := by
  by_cases hμ : μ ∈ S
  · have hsymm : symmDiff S {μ} = S.erase μ := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hx : x = μ
      · subst hx; simp [hμ]
      · simp [hx]
    rw [hsymm]
    have hperm : List.Perm (S.sort (· ≤ ·)) ((S.erase μ).sort (· ≤ ·) ++ [μ]) := by
      have hnd : ((S.erase μ).sort (· ≤ ·) ++ [μ]).Nodup := by
        rw [List.nodup_append]
        refine ⟨Finset.sort_nodup _ _, List.nodup_singleton _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        rw [Finset.mem_sort, Finset.mem_erase] at ha
        exact ha.1
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).mpr fun x => ?_
      simp only [Finset.mem_sort, List.mem_append, List.mem_singleton, Finset.mem_erase]
      by_cases hx : x = μ
      · subst hx; simp [hμ]
      · simp [hx]
    rcases exists_sign_majoranaListProd_perm hperm with ⟨s, hs, heq⟩
    refine ⟨s, hs, ?_⟩
    rw [majoranaMonomial, heq, majoranaListProd_append, majoranaListProd_cons,
        majoranaListProd_nil, mul_one, Matrix.smul_mul, mul_assoc, majorana_mul_self, mul_one]
    rfl
  · have hsymm : symmDiff S {μ} = insert μ S := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hx : x = μ
      · subst hx; simp [hμ]
      · simp [hx]
    rw [hsymm]
    have hperm : List.Perm (S.sort (· ≤ ·) ++ [μ]) ((insert μ S).sort (· ≤ ·)) := by
      have hnd : (S.sort (· ≤ ·) ++ [μ]).Nodup := by
        rw [List.nodup_append]
        refine ⟨Finset.sort_nodup _ _, List.nodup_singleton _, fun a ha b hb => ?_⟩
        rw [List.mem_singleton.mp hb]
        rw [Finset.mem_sort] at ha
        exact fun h => hμ (h ▸ ha)
      refine (List.perm_ext_iff_of_nodup hnd (Finset.sort_nodup _ _)).mpr fun x => ?_
      simp only [List.mem_append, Finset.mem_sort, List.mem_singleton, Finset.mem_insert, or_comm]
    rcases exists_sign_majoranaListProd_perm hperm with ⟨s, hs, heq⟩
    refine ⟨s, hs, ?_⟩
    rw [majoranaMonomial, majoranaMonomial, ← heq, majoranaListProd_append,
        majoranaListProd_cons, majoranaListProd_nil, mul_one]

/-- Product of two Majorana monomials equals `± γ_{S Δ T}` (`main.tex:100`). -/
theorem exists_sign_majoranaMonomial_mul {n : ℕ} (S T : Finset (Fin (2 * n))) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      majoranaMonomial S * majoranaMonomial T = (s : ℂ) • majoranaMonomial (symmDiff S T) := by
  suffices hlist : ∀ (L : List (Fin (2 * n))) (S : Finset (Fin (2 * n))),
      L.Nodup →
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        majoranaMonomial S * majoranaListProd L =
          (s : ℂ) • majoranaMonomial (symmDiff S L.toFinset) by
    have h := hlist (T.sort (· ≤ ·)) S (Finset.sort_nodup T (· ≤ ·))
    have hfin : (T.sort (· ≤ ·)).toFinset = T := by
      ext x; simp
    simpa [majoranaMonomial, hfin] using h
  intro L
  induction L with
  | nil =>
    intro S _
    have hsd : symmDiff S (∅ : Finset (Fin (2 * n))) = S := by
      ext x; simp [Finset.mem_symmDiff]
    exact ⟨1, Or.inl rfl, by simp [hsd]⟩
  | cons μ L ih =>
    intro S hnd
    rw [List.nodup_cons] at hnd
    rcases exists_sign_majoranaMonomial_mul_majorana S μ with ⟨s₁, hs₁, h₁⟩
    rcases ih (symmDiff S {μ}) hnd.2 with ⟨s₂, hs₂, h₂⟩
    refine ⟨s₁ * s₂, ?_, ?_⟩
    · rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp
    · rw [majoranaListProd_cons, ← mul_assoc, h₁, Matrix.smul_mul, h₂, smul_smul, Int.cast_mul]
      have hsymm : symmDiff (symmDiff S {μ}) L.toFinset = symmDiff S (μ :: L).toFinset := by
        rw [symmDiff_assoc]
        congr 1
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_singleton, List.toFinset_cons,
          Finset.mem_insert, List.mem_toFinset]
        by_cases hx : x = μ
        · subst hx; simp [hnd.1]
        · simp [hx]
      rw [hsymm]

/-- Hilbert–Schmidt orthogonality of Majorana monomials (`main.tex:223`):
`Tr(γ_S† γ_T) = 2^n δ_{S, T}`. -/
theorem trace_majoranaMonomial_conjTranspose_mul {n : ℕ} (S T : Finset (Fin (2 * n))) :
    Matrix.trace ((majoranaMonomial S)ᴴ * majoranaMonomial T) =
      if S = T then (2 ^ n : ℂ) else 0 := by
  by_cases hST : S = T
  · subst hST
    have hu : (majoranaMonomial S)ᴴ * majoranaMonomial S = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (majoranaMonomial_mem_unitaryGroup S)
    simp [hu, Matrix.trace_one, Fintype.card_pi]
  · simp only [hST, ↓reduceIte]
    rw [majoranaMonomial_conjTranspose, Matrix.smul_mul]
    rcases exists_sign_majoranaMonomial_mul S T with ⟨s, _, hmul⟩
    rw [hmul, smul_smul, Matrix.trace_smul, trace_majoranaMonomial]
    have hne : symmDiff S T ≠ ∅ := by
      intro hemp
      exact hST (symmDiff_eq_bot.mp hemp)
    simp [hne]

/-- Hilbert–Schmidt orthogonality of Hermitian Majorana monomials:
`Tr(γ̄_S γ̄_T) = 2^n δ_{S, T}`. -/
theorem trace_hermMajorana_mul {n : ℕ} (S T : Finset (Fin (2 * n))) :
    Matrix.trace (hermMajorana S * hermMajorana T) = if S = T then (2 ^ n : ℂ) else 0 := by
  by_cases hST : S = T
  · subst hST
    simp [hermMajorana_mul_self, Matrix.trace_one, Fintype.card_pi]
  · rw [← hermMajorana_conjTranspose S, hermMajorana, hermMajorana, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
        trace_majoranaMonomial_conjTranspose_mul]
    simp [hST]

/-- Normalized Majorana expansion coefficient `c_S(A) = 2^{-n} Tr(γ̄_S A)`. -/
noncomputable def majoranaCoeff {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (S : Finset (Fin (2 * n))) : ℂ :=
  (2 ^ n : ℂ)⁻¹ * Matrix.trace (hermMajorana S * A)

/-- The empty-set Majorana coefficient is the normalized trace `2^{-n} Tr(A)`. -/
@[simp] theorem majoranaCoeff_empty {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    majoranaCoeff A ∅ = (2 ^ n : ℂ)⁻¹ * Matrix.trace A := by
  simp [majoranaCoeff]

/-- Hermitian Majorana monomials are linearly independent over `ℂ`. -/
theorem linearIndependent_hermMajorana (n : ℕ) :
    LinearIndependent ℂ (hermMajorana (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc S
  have htr : Matrix.trace (hermMajorana S * ∑ T, c T • hermMajorana T) = 0 := by
    rw [hc, Matrix.mul_zero, Matrix.trace_zero]
  rw [Finset.mul_sum, Matrix.trace_sum] at htr
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_hermMajorana_mul, smul_eq_mul] at htr
  rw [Finset.sum_eq_single S (fun T _ hTS => by simp [Ne.symm hTS]) (by simp)] at htr
  simp only [↓reduceIte] at htr
  exact (mul_eq_zero.mp htr).resolve_right (pow_ne_zero n (by norm_num))

/-- Every `n`-qubit matrix expands uniquely in the Hermitian Majorana basis (`main.tex:128,470`). -/
theorem matrix_eq_sum_hermMajorana {n : ℕ} (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    A = ∑ S : Finset (Fin (2 * n)), majoranaCoeff A S • hermMajorana S := by
  have hli := linearIndependent_hermMajorana n
  have hcard : Fintype.card (Finset (Fin (2 * n))) =
      Module.finrank ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    rw [Module.finrank_matrix, Fintype.card_finset, Fintype.card_fin, Fintype.card_pi]
    simp [← pow_add, two_mul]
  let b : Module.Basis (Finset (Fin (2 * n))) ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hexp : A = ∑ S, b.repr A S • hermMajorana S := by
    have h := (b.sum_repr A).symm
    simpa [b] using h
  have hcoeff : ∀ S, b.repr A S = majoranaCoeff A S := by
    intro S
    have htr : Matrix.trace (hermMajorana S * A) = b.repr A S * (2 ^ n : ℂ) := by
      conv_lhs => rw [hexp]
      rw [Finset.mul_sum, Matrix.trace_sum]
      simp only [Matrix.mul_smul, Matrix.trace_smul, trace_hermMajorana_mul, smul_eq_mul]
      rw [Finset.sum_eq_single S (fun T _ hTS => by simp [Ne.symm hTS]) (by simp)]
      simp
    rw [majoranaCoeff, htr]
    have h2 : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [h2]
  conv_lhs => rw [hexp]
  refine Finset.sum_congr rfl fun S _ => by rw [hcoeff S]

/-- Parseval / Plancherel identity in the Hermitian Majorana basis:
`2^{-n} Tr(A† B) = ∑_S conj(c_S(A)) * c_S(B)`. -/
theorem trace_conjTranspose_mul_eq_sum_majoranaCoeff {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (2 ^ n : ℂ)⁻¹ * Matrix.trace (Aᴴ * B) =
      ∑ S : Finset (Fin (2 * n)), star (majoranaCoeff A S) * majoranaCoeff B S := by
  conv_lhs =>
    rw [matrix_eq_sum_hermMajorana A, matrix_eq_sum_hermMajorana B,
        Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Matrix.conjTranspose_smul, hermMajorana_conjTranspose, Finset.mul_sum, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, trace_hermMajorana_mul,
    smul_eq_mul]
  rw [Finset.sum_eq_single S (fun T _ hTS => by simp [Ne.symm hTS]) (by simp)]
  simp only [↓reduceIte]
  have h2 : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2]

/-- Trace of a product of two matrices in the Hermitian Majorana basis:
`2^{-n} Tr(A * B) = ∑_S c_S(A) * c_S(B)`. -/
theorem trace_mul_eq_sum_majoranaCoeff {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (2 ^ n : ℂ)⁻¹ * Matrix.trace (A * B) =
      ∑ S : Finset (Fin (2 * n)), majoranaCoeff A S * majoranaCoeff B S := by
  have h := trace_conjTranspose_mul_eq_sum_majoranaCoeff Aᴴ B
  rw [Matrix.conjTranspose_conjTranspose] at h
  rw [h]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1
  rw [majoranaCoeff, majoranaCoeff, star_mul', star_inv₀,
      show star ((2 ^ n : ℂ)) = (2 ^ n : ℂ) by simp,
      ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hermMajorana_conjTranspose, Matrix.trace_mul_comm]

/-- A Hermitian matrix has real coefficients in the Hermitian Majorana basis (`main.tex:471`). -/
theorem majoranaCoeff_conj_of_isHermitian {n : ℕ}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : Matrix.IsHermitian A)
    (S : Finset (Fin (2 * n))) :
    star (majoranaCoeff A S) = majoranaCoeff A S := by
  rw [majoranaCoeff, star_mul', star_inv₀, show star (2 ^ n : ℂ) = 2 ^ n by simp,
      ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hermMajorana_conjTranspose,
      Matrix.trace_mul_comm]

/-- A 2-qubit matchgate matrix `G(A, B)` (`main.tex:135-153`). -/
noncomputable def matchgate (A B : Matrix Bool Bool ℂ) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun p q =>
    if p.1 = p.2 ∧ q.1 = q.2 then A p.1 q.1
    else if p.1 ≠ p.2 ∧ q.1 ≠ q.2 then B p.1 q.1
    else 0

/-- Parity-preserving matchgate determinant condition `det A = det B` (`main.tex:153`). -/
def IsMatchgate (A B : Matrix Bool Bool ℂ) : Prop :=
  A.det = B.det

/-- Fermionic correlation matrix `Γ(ρ)_{jk} = (i / 2) Tr([γ_j, γ_k] ρ)` (`main.tex:166-168`). -/
noncomputable def correlationMatrix {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  fun j k =>
    (Complex.I / 2) * Matrix.trace ((majorana j * majorana k - majorana k * majorana j) * ρ)

/-- Diagonal entries of the correlation matrix vanish: `Γ(ρ)_{jj} = 0`. -/
theorem correlationMatrix_diag {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (j : Fin (2 * n)) : correlationMatrix ρ j j = 0 := by
  simp [correlationMatrix]

/-- Off-diagonal correlation matrix formula (`main.tex:168`): for `j ≠ k`,
`Γ(ρ)_{jk} = i Tr(γ_j γ_k ρ)`. -/
theorem correlationMatrix_of_ne {n : ℕ} (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    {j k : Fin (2 * n)} (hjk : j ≠ k) :
    correlationMatrix ρ j k = Complex.I * Matrix.trace (majorana j * majorana k * ρ) := by
  have hcomm : majorana j * majorana k - majorana k * majorana j =
      (2 : ℂ) • (majorana j * majorana k) := by
    rw [majorana_anticomm (Ne.symm hjk), sub_neg_eq_add, two_smul]
  rw [correlationMatrix, hcomm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- The correlation matrix `Γ(ρ)` is skew-symmetric (`main.tex:170`). -/
theorem correlationMatrix_transpose {n : ℕ}
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (correlationMatrix ρ)ᵀ = -correlationMatrix ρ := by
  ext j k
  simp only [Matrix.transpose_apply, Matrix.neg_apply, correlationMatrix]
  have hsub : (majorana k * majorana j - majorana j * majorana k) * ρ =
      -((majorana j * majorana k - majorana k * majorana j) * ρ) := by
    rw [← Matrix.neg_mul, neg_sub]
  rw [hsub, Matrix.trace_neg, mul_neg]

/-- For Hermitian `ρ`, the correlation matrix `Γ(ρ)` has real entries (`main.tex:170`). -/
theorem correlationMatrix_star_of_isHermitian {n : ℕ}
    {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hρ : Matrix.IsHermitian ρ)
    (j k : Fin (2 * n)) :
    star (correlationMatrix ρ j k) = correlationMatrix ρ j k := by
  rw [correlationMatrix, star_mul', show star (Complex.I / 2) = -(Complex.I / 2) by
    simp [div_eq_mul_inv], ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, hρ.eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, majorana_conjTranspose, majorana_conjTranspose,
    Matrix.trace_mul_comm]
  have hsub : (majorana k * majorana j - majorana j * majorana k) * ρ =
      -((majorana j * majorana k - majorana k * majorana j) * ρ) := by
    rw [← Matrix.neg_mul, neg_sub]
  rw [hsub, Matrix.trace_neg, neg_mul, mul_neg, neg_neg]

end Papers.arxiv_2407_12649
