module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Guseynov, Nana Liu, "Efficient
   explicit circuit for quantum state preparation of piecewise continuous functions",
   arXiv:2411.01131, https://arxiv.org/abs/2411.01131, DOI: https://doi.org/10.1103/plc3-2jyx.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01131.ElementaryGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rattew–Koczor Diagonal Block-Encoding Operator Theory (Eq. (6) & Lemma 5)

Formalizes the Eq. (6) block-encoding operators (`main.tex:544-568`) and Rattew–Koczor Lemma 5:

- `ctrlLGate`, `zTilde`, `hTilde`, `sTilde`, `reflAB`, `uCtrlS`, `uCopy`, `rattewWGen`,
  `rattewW`, `rattewGGen`, `rattewG`, `rattewBlockEncGen`, `rattewBlockEnc`.
- `rattewBlockEncGen_inv_eq_self`: exact Hermitian-involution identity `U⁻¹ = U`.
- `eigensystem_diagBlockEncoding_gen` & `eigensystem_diagBlockEncoding` (Lemma 5,
  `main.tex:563-565`).
- `isPostSelectedBlockEncoding_rattewBlockEncGen`: exact `(α, 1, 0)` post-selected
  block-encoding of `diag(Re((-i)^p ψ_k^S))`.
- `not_strict_pure_ancilla_U_p`: Formalization Note #1 counterexample (`h = 1, |ψ^S⟩ = |+⟩`).
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Matrix Finset Complex

private theorem unitaryEquiv_ket_apply {n : ℕ} (U : Gate n) (x y : Fin n → Bool) :
    (unitaryEquiv U (ket x)).ofLp y = (U : Matrix _ _ ℂ) y x := by
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  simp [ket_apply]

private def joinEquiv (m n : ℕ) : (Fin m → Bool) × (Fin n → Bool) ≃ (Fin (m + n) → Bool) where
  toFun p := joinBits p.1 p.2
  invFun z := splitBits z
  left_inv p := splitBits_joinBits p.1 p.2
  right_inv z := joinBits_splitBits z

@[simp]
private theorem joinEquiv_apply (m n : ℕ) (p : (Fin m → Bool) × (Fin n → Bool)) :
    joinEquiv m n p = joinBits p.1 p.2 := rfl

private theorem joinBits_zero_apply {m : ℕ} (b : Fin 1 → Bool) (w : Fin m → Bool) :
    joinBits b w 0 = b 0 := by
  change joinBits b w (Fin.castAdd m 0) = b 0
  simp

private theorem placeOne_matrix_mul {N : ℕ} (U V : Gate 1) (w : Fin N) :
    (placeOne U w).matrix * (placeOne V w).matrix = (placeOne (U * V) w).matrix := by
  apply Subtype.ext; ext y x
  have hv := congrArg (fun φ : Qubits N ↦ φ.ofLp y) (eval_placeOne_mul U V w (ket x))
  change (unitaryEquiv (placeOne (U * V) w).matrix (ket x)).ofLp y =
    (unitaryEquiv (placeOne U w).matrix (unitaryEquiv (placeOne V w).matrix (ket x))).ofLp y at hv
  rw [← unitaryEquiv_mul, unitaryEquiv_ket_apply, unitaryEquiv_ket_apply] at hv
  exact hv.symm

private theorem placeOne_matrix_one {N : ℕ} (w : Fin N) :
    (placeOne 1 w).matrix = 1 := by
  apply Subtype.ext; ext y x
  have hv := congrArg (fun φ : Qubits N ↦ φ.ofLp y) (eval_placeOne_one w (ket x))
  change (unitaryEquiv (placeOne 1 w).matrix (ket x)).ofLp y = (ket x).ofLp y at hv
  rw [unitaryEquiv_ket_apply] at hv
  simpa [ket_apply, Matrix.one_apply] using hv

private theorem eval_placeXZX_ket {N : ℕ} (w : Fin N) (x : Fin N → Bool) :
    (placeOne (Gate.not * Gate.pauliZ * Gate.not) w).eval (ket x) =
      (if x w then (1 : ℂ) else -1) • ket x := by
  rw [eval_placeOne_mul, eval_placeOne_mul, eval_placeNot_ket, eval_placePauliZ_ket,
    map_smul, eval_placeNot_ket, Function.update_self, Function.update_idem, Bool.not_not,
    Function.update_eq_self]
  cases x w <;> simp

/-! ### Eq. (6) Operators and Rattew–Koczor Lemma 5 (`main.tex:544-568`) -/

/-- `L`-controlled pair operator `|0⟩⟨0| ⊗ G₀ + |1⟩⟨1| ⊗ G₁` on `1 + m` qubits. -/
noncomputable def ctrlLGate {m : ℕ} (G₀ G₁ : Gate m) : Gate (1 + m) :=
  ⟨Matrix.of fun y x ↦
    if y 0 = x 0 then
      if x 0 then (G₁ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (splitBits y).2 (splitBits x).2
      else (G₀ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (splitBits y).2 (splitBits x).2
    else 0, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    by_cases hyx0 : y 0 = x 0
    · have hsum :
          (∑ z : Fin (1 + m) → Bool,
            (star (if z 0 = y 0 then
                if y 0 then
                  (G₁ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (splitBits z).2 (splitBits y).2
                else
                  (G₀ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (splitBits z).2 (splitBits y).2
                else 0)) *
            (if z 0 = x 0 then
                if x 0 then
                  (G₁ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (splitBits z).2 (splitBits x).2
                else
                  (G₀ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (splitBits z).2 (splitBits x).2
                else 0)) =
          ∑ w : Fin m → Bool,
            (if x 0 then
                star ((G₁ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) w (splitBits y).2) *
                  (G₁ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) w (splitBits x).2
              else
                star ((G₀ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) w (splitBits y).2) *
                  (G₀ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) w (splitBits x).2) := by
        rw [← (joinEquiv 1 m).sum_comp, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ x 0)]
        · refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hj0 : (joinEquiv 1 m (fun _ ↦ x 0, w)) 0 = x 0 := by
            rw [joinEquiv_apply, joinBits_zero_apply]
          have hjs : (splitBits (joinEquiv 1 m (fun _ ↦ x 0, w))).2 = w := by
            simp [splitBits_joinBits]
          rw [hj0, hjs, hyx0, ite_eq_left rfl, ite_eq_left rfl]
          cases x 0 <;> simp
        · intro b _ hb
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          have hne : b 0 ≠ x 0 := fun h ↦ hb (funext fun i ↦ by rw [Fin.eq_zero i, h])
          have hj0 : (joinEquiv 1 m (b, w)) 0 = b 0 := by
            rw [joinEquiv_apply, joinBits_zero_apply]
          rw [hj0, ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]
      have hunit (G : Gate m) :
          (∑ w : Fin m → Bool,
            star ((G : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) w (splitBits y).2) *
              (G : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) w (splitBits x).2) =
          if (splitBits y).2 = (splitBits x).2 then 1 else 0 := by
        have hm := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp G.2) (splitBits y).2)
          (splitBits x).2
        simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hm
      have heq_iff : (y = x) ↔ (splitBits y).2 = (splitBits x).2 := by
        constructor
        · intro h; rw [h]
        · intro h
          rw [← joinBits_splitBits y, ← joinBits_splitBits x, h]
          congr 1; funext i; rw [Fin.eq_zero i]; exact hyx0
      rw [if_congr heq_iff rfl rfl]
      cases hx0 : x 0
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hunit G₀
      · simp only [↓reduceIte]; exact hunit G₁
    · have hne : y ≠ x := fun h ↦ hyx0 (congrFun h 0)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases h1 : z 0 = y 0
      · have h2 : z 0 ≠ x 0 := fun h ↦ hyx0 (h1.symm.trans h)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, star_zero, zero_mul]⟩

theorem ctrlLGate_apply {m : ℕ} (G₀ G₁ : Gate m) (y x : Fin (1 + m) → Bool) :
    (ctrlLGate G₀ G₁ : Matrix (Fin (1 + m) → Bool) (Fin (1 + m) → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then (G₁ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (splitBits y).2 (splitBits x).2
        else (G₀ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (splitBits y).2 (splitBits x).2
      else 0 := by rfl

theorem ctrlLGate_mul {m : ℕ} (G₀ G₁ H₀ H₁ : Gate m) :
    ctrlLGate G₀ G₁ * ctrlLGate H₀ H₁ = ctrlLGate (G₀ * H₀) (G₁ * H₁) := by
  apply Subtype.ext; ext y x
  change (((ctrlLGate G₀ G₁ : Matrix (Fin (1 + m) → Bool) (Fin (1 + m) → Bool) ℂ) *
      (ctrlLGate H₀ H₁ : Matrix (Fin (1 + m) → Bool) (Fin (1 + m) → Bool) ℂ)) y x) =
    (ctrlLGate (G₀ * H₀) (G₁ * H₁) : Matrix (Fin (1 + m) → Bool) (Fin (1 + m) → Bool) ℂ) y x
  rw [Matrix.mul_apply, ctrlLGate_apply]
  simp only [ctrlLGate_apply]
  by_cases hyx0 : y 0 = x 0
  · rw [ite_eq_left hyx0]
    rw [← (joinEquiv 1 m).sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ x 0)]
    · cases hx0 : x 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change _ = ((G₀ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
          (H₀ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)) (splitBits y).2 (splitBits x).2
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hj0 : (joinEquiv 1 m (fun _ ↦ false, w)) 0 = false := by
          rw [joinEquiv_apply, joinBits_zero_apply]
        have hjs : (splitBits (joinEquiv 1 m (fun _ ↦ false, w))).2 = w := by
          simp [splitBits_joinBits]
        rw [hj0, hjs, hyx0, hx0]; simp
      · simp only [↓reduceIte]
        change _ = ((G₁ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) *
          (H₁ : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)) (splitBits y).2 (splitBits x).2
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hj0 : (joinEquiv 1 m (fun _ ↦ true, w)) 0 = true := by
          rw [joinEquiv_apply, joinBits_zero_apply]
        have hjs : (splitBits (joinEquiv 1 m (fun _ ↦ true, w))).2 = w := by
          simp [splitBits_joinBits]
        rw [hj0, hjs, hyx0, hx0]; simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hne : b 0 ≠ x 0 := fun h ↦ hb (funext fun i ↦ by rw [Fin.eq_zero i, h])
      have hj0 : (joinEquiv 1 m (b, w)) 0 = b 0 := by
        rw [joinEquiv_apply, joinBits_zero_apply]
      rw [hj0, ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hyx0]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases h1 : y 0 = z 0
    · have h2 : z 0 ≠ x 0 := fun h ↦ hyx0 (h1.trans h)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem ctrlLGate_inv {m : ℕ} (G₀ G₁ : Gate m) :
    (ctrlLGate G₀ G₁)⁻¹ = ctrlLGate G₀⁻¹ G₁⁻¹ := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [ctrlLGate_mul, inv_mul_cancel, inv_mul_cancel]
  apply Subtype.ext; ext y x
  rw [ctrlLGate_apply]
  change _ = (1 : Matrix (Fin (1 + m) → Bool) (Fin (1 + m) → Bool) ℂ) y x
  rw [Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx
    rw [ite_eq_left rfl, ite_eq_left rfl]
    cases y 0 <;> simp
  · rw [ite_eq_right hyx]
    by_cases h0 : y 0 = x 0
    · have h2 : (splitBits y).2 ≠ (splitBits x).2 := fun h ↦ hyx (by
        rw [← joinBits_splitBits y, ← joinBits_splitBits x, h]
        congr 1; funext i; rw [Fin.eq_zero i]; exact h0)
      rw [ite_eq_left h0]
      cases x 0 <;> simp [h2]
    · rw [ite_eq_right h0]

theorem eval_ctrlLGate_tensor {m : ℕ} (G₀ G₁ : Gate m) (b : Bool) (φ : Qubits m) :
    unitaryEquiv (ctrlLGate G₀ G₁) (tensorState (ket (fun _ : Fin 1 ↦ b)) φ) =
      tensorState (ket (fun _ : Fin 1 ↦ b)) (unitaryEquiv (if b then G₁ else G₀) φ) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct, tensorState_apply, ket_apply]
  rw [← (joinEquiv 1 m).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ b)]
  · by_cases hyb : y 0 = b
    · have h1 : (splitBits y).1 = fun _ : Fin 1 ↦ b :=
        funext fun i ↦ by rw [Fin.eq_zero i]; exact hyb
      rw [ite_eq_left h1, one_mul, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hj0 : (joinEquiv 1 m (fun _ ↦ b, w)) 0 = b := by
        rw [joinEquiv_apply, joinBits_zero_apply]
      have hjs : (splitBits (joinEquiv 1 m (fun _ ↦ b, w))).2 = w := by simp [splitBits_joinBits]
      have hjs1 : (splitBits (joinEquiv 1 m (fun _ ↦ b, w))).1 = fun _ : Fin 1 ↦ b := by
        simp [splitBits_joinBits]
      rw [ctrlLGate_apply, hj0, hjs, hyb, ite_eq_left rfl, tensorState_apply, hjs1, hjs,
        ket_apply, ite_eq_left rfl, one_mul]
      cases b <;> rfl
    · have h1 : (splitBits y).1 ≠ fun _ : Fin 1 ↦ b := fun h ↦ hyb (congrFun h 0)
      rw [ite_eq_right h1, zero_mul]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hj0 : (joinEquiv 1 m (fun _ ↦ b, w)) 0 = b := by
        rw [joinEquiv_apply, joinBits_zero_apply]
      rw [ctrlLGate_apply, hj0, ite_eq_right hyb, zero_mul]
  · intro c _ hc
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hjs1 : (splitBits (joinEquiv 1 m (c, w))).1 = c := by simp [splitBits_joinBits]
    rw [tensorState_apply, hjs1, ket_apply, ite_eq_right hc, zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `Z̃ = I^h ⊗ Z ⊗ I^h` on `(A : h, B : 1, C : h)` (`main.tex:547`). -/
noncomputable def zTilde (h : ℕ) : Gate ((h + 1) + h) :=
  (placeOne Gate.pauliZ ⟨h, by omega⟩).matrix

theorem zTilde_eq (h : ℕ) : zTilde h = (placeOne Gate.pauliZ ⟨h, by omega⟩).matrix := by rfl

/-- `H̃_W = I^h ⊗ H_W ⊗ I^h` on `(A : h, B : 1, C : h)` (`main.tex:547`). -/
noncomputable def hTilde (h : ℕ) : Gate ((h + 1) + h) :=
  (placeOne Gate.hadamard ⟨h, by omega⟩).matrix

theorem hTilde_eq (h : ℕ) : hTilde h = (placeOne Gate.hadamard ⟨h, by omega⟩).matrix := by rfl

/-- `S̃ = I^h ⊗ S ⊗ I^h` on `(A : h, B : 1, C : h)` (`main.tex:547`). -/
noncomputable def sTilde (h : ℕ) : Gate ((h + 1) + h) :=
  (placeOne phaseS ⟨h, by omega⟩).matrix

theorem sTilde_eq (h : ℕ) : sTilde h = (placeOne phaseS ⟨h, by omega⟩).matrix := by rfl

/-- Reflection `R = (I^{h+1} - 2 |0⟩^{h+1}⟨0|^{h+1}) ⊗ I^h` (`main.tex:548`). -/
noncomputable def reflAB (h : ℕ) : Gate ((h + 1) + h) :=
  ⟨Matrix.diagonal fun z ↦ if (splitBits z).1 = zeroBits (h + 1) then (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx; split_ifs <;> simp
      · simp [Ne.symm hyx, hyx]
    · intro z _ hz; simp [hz.symm]
    · intro h; exact absurd (Finset.mem_univ _) h⟩

theorem reflAB_apply (h : ℕ) (y x : Fin ((h + 1) + h) → Bool) :
    (reflAB h : Matrix (Fin ((h + 1) + h) → Bool) (Fin ((h + 1) + h) → Bool) ℂ) y x =
      if y = x then (if (splitBits y).1 = zeroBits (h + 1) then (-1 : ℂ) else 1) else 0 := by
  simp [reflAB, Matrix.diagonal_apply]

theorem reflAB_inv_eq_self (h : ℕ) : (reflAB h)⁻¹ = reflAB h := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  apply Subtype.ext; ext y x
  change ((reflAB h : Matrix (Fin ((h + 1) + h) → Bool) (Fin ((h + 1) + h) → Bool) ℂ) *
      (reflAB h : Matrix (Fin ((h + 1) + h) → Bool) (Fin ((h + 1) + h) → Bool) ℂ)) y x =
    (1 : Matrix (Fin ((h + 1) + h) → Bool) (Fin ((h + 1) + h) → Bool) ℂ) y x
  simp only [reflAB, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx; split_ifs <;> simp
  · simp [hyx]

theorem zTilde_inv_eq_self (h : ℕ) : (zTilde h)⁻¹ = zTilde h := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  apply Subtype.ext; ext y x
  have hv := congrArg (fun φ : Qubits ((h + 1) + h) ↦ φ.ofLp y)
    (by
      rw [unitaryEquiv_mul]
      change (placeOne Gate.pauliZ ⟨h, by omega⟩).eval
        ((placeOne Gate.pauliZ ⟨h, by omega⟩).eval (ket x)) = ket x
      rw [eval_placePauliZ_ket, map_smul, eval_placePauliZ_ket, smul_smul]
      split_ifs <;> simp :
      unitaryEquiv (zTilde h * zTilde h) (ket x) = ket x)
  rw [unitaryEquiv_ket_apply, ket_apply] at hv
  simpa [Matrix.one_apply] using hv

/-- Wire embedding placing `(B, A)` into `(A, B, C)` for `U_C^S`. -/
def uCtrlSEmb (h : ℕ) : Fin (1 + h) ↪ Fin ((h + 1) + h) where
  toFun i := if i.1 = 0 then ⟨h, by omega⟩ else ⟨i.1 - 1, by have := i.2; omega⟩
  inj' i j hij := by
    have := i.2; have := j.2; dsimp only at hij
    split_ifs at hij
    · exact Fin.ext (by omega)
    · have hv := congrArg Fin.val hij; dsimp only at hv; omega
    · have hv := congrArg Fin.val hij; dsimp only at hv; omega
    · have hv := congrArg Fin.val hij; dsimp only at hv; exact Fin.ext (by omega)

@[simp]
theorem uCtrlSEmb_apply (h : ℕ) (i : Fin (1 + h)) :
    uCtrlSEmb h i = if i.1 = 0 then ⟨h, by omega⟩ else ⟨i.1 - 1, by have := i.2; omega⟩ := by rfl

private theorem uCtrlSEmb_zero (h : ℕ) :
    uCtrlSEmb h (Fin.castAdd h 0) = Fin.castAdd h (Fin.natAdd h 0) :=
  Fin.ext rfl

private theorem uCtrlSEmb_succ (h : ℕ) (a : Fin h) :
    uCtrlSEmb h (Fin.natAdd 1 a) = Fin.castAdd h (Fin.castAdd 1 a) := by
  apply Fin.ext
  have hne : (Fin.natAdd 1 a).1 ≠ 0 := by simp
  rw [uCtrlSEmb_apply, ite_eq_right hne]
  simp

/-- `U_C^S = (U_S ⊗ |0⟩⟨0|_B + I^h ⊗ |1⟩⟨1|_B) ⊗ I^h` (`main.tex:549`). -/
noncomputable def uCtrlS {h : ℕ} (U_S : Gate h) : Gate ((h + 1) + h) :=
  place (uCtrlSEmb h) (multiControlOp (fun _ : Fin 1 ↦ false) U_S)

theorem uCtrlS_eq {h : ℕ} (U_S : Gate h) :
    uCtrlS U_S = place (uCtrlSEmb h) (multiControlOp (fun _ : Fin 1 ↦ false) U_S) := by rfl

private def uCopyPerm (h : ℕ) (z : Fin ((h + 1) + h) → Bool) : Fin ((h + 1) + h) → Bool :=
  fun w ↦
    if hw : w.1 < h then
      if z ⟨h, by omega⟩ then z w ^^ z ⟨h + 1 + w.1, by omega⟩ else z w
    else z w

private theorem uCopyPerm_involutive (h : ℕ) : Function.Involutive (uCopyPerm h) := by
  intro z; funext w
  have hB : ¬(h < h) := Nat.lt_irrefl h
  have hC : ∀ i : ℕ, i < h → ¬(h + 1 + i < h) := fun i _ ↦ by omega
  dsimp only [uCopyPerm]
  by_cases hw : w.1 < h
  · simp only [hw, ↓reduceDIte, hB, hC w.1 hw]
    cases hzb : z ⟨h, by omega⟩ <;> simp
  · simp only [hw, ↓reduceDIte]

/-- `U_Copy` (`main.tex:550`): flips `A_i` by `C_i` whenever `B = 1` (`h` Toffolis). -/
noncomputable def uCopy (h : ℕ) : Gate ((h + 1) + h) :=
  Gate.ofInvolutive (uCopyPerm h) (uCopyPerm_involutive h)

theorem uCopy_apply (h : ℕ) (y x : Fin ((h + 1) + h) → Bool) :
    (uCopy h : Matrix (Fin ((h + 1) + h) → Bool) (Fin ((h + 1) + h) → Bool) ℂ) y x =
      if y = (fun w ↦ if hw : w.1 < h then
          if x ⟨h, by omega⟩ then x w ^^ x ⟨h + 1 + w.1, by omega⟩ else x w
        else x w) then 1 else 0 := by
  simp only [uCopy, Gate.ofInvolutive, Gate.ofPerm_apply]; rfl

/-- Generalized `W_p(initB) = H̃_W · S̃^p · U_Copy · U_C^S · (I^h ⊗ initB ⊗ I^h)`.
With `initB = Gate.hadamard`, this is literally `W_p` in Eq. (6) (`main.tex:551`). -/
noncomputable def rattewWGen {h : ℕ} (initB : Gate 1) (U_S : Gate h) (p : Bool) :
    Gate ((h + 1) + h) :=
  hTilde h * (if p then sTilde h else 1) * uCopy h * uCtrlS U_S *
    (placeOne initB ⟨h, by omega⟩).matrix

theorem rattewWGen_eq {h : ℕ} (initB : Gate 1) (U_S : Gate h) (p : Bool) :
    rattewWGen initB U_S p =
      hTilde h * (if p then sTilde h else 1) * uCopy h * uCtrlS U_S *
        (placeOne initB ⟨h, by omega⟩).matrix := by rfl

/-- Literal Eq. (6) `W_p = H̃_W S̃^p U_Copy U_C^S H̃_W` (`main.tex:551`). -/
noncomputable def rattewW {h : ℕ} (U_S : Gate h) (p : Bool) : Gate ((h + 1) + h) :=
  rattewWGen Gate.hadamard U_S p

/-- Generalized `G_p(initB) = W_p(initB) R W_p(initB)† Z̃` (`main.tex:551`). -/
noncomputable def rattewGGen {h : ℕ} (initB : Gate 1) (U_S : Gate h) (p : Bool) :
    Gate ((h + 1) + h) :=
  rattewWGen initB U_S p * reflAB h * (rattewWGen initB U_S p)⁻¹ * zTilde h

/-- Literal Eq. (6) `G_p = W_p R W_p† Z̃` (`main.tex:551`). -/
noncomputable def rattewG {h : ℕ} (U_S : Gate h) (p : Bool) : Gate ((h + 1) + h) :=
  rattewGGen Gate.hadamard U_S p

/-- Generalized Eq. (6) block-encoding unitary `U_{(p)}^{(S)}(initB)` on `1 + ((h + 1) + h)`
qubits (`main.tex:546`):
`(X Z X ⊗ I) (H_W ⊗ W_p†) (|0⟩⟨0| ⊗ G_p + |1⟩⟨1| ⊗ G_p†) (H_W ⊗ W_p)`. -/
noncomputable def rattewBlockEncGen {h : ℕ} (initB : Gate 1) (U_S : Gate h) (p : Bool) :
    Gate (1 + ((h + 1) + h)) :=
  let xzxL := (placeOne (Gate.not * Gate.pauliZ * Gate.not) ⟨0, by omega⟩).matrix
  let hL := (placeOne Gate.hadamard ⟨0, by omega⟩).matrix
  let W := rattewWGen initB U_S p
  let G := rattewGGen initB U_S p
  xzxL * hL * ctrlLGate W⁻¹ W⁻¹ * ctrlLGate G G⁻¹ * ctrlLGate W W * hL

/-- Literal Eq. (6) block-encoding unitary `U_{(p)}^{(S)}` (`main.tex:546`). -/
noncomputable def rattewBlockEnc {h : ℕ} (U_S : Gate h) (p : Bool) :
    Gate (1 + ((h + 1) + h)) :=
  rattewBlockEncGen Gate.hadamard U_S p

theorem rattewBlockEnc_eq {h : ℕ} (U_S : Gate h) (p : Bool) :
    rattewBlockEnc U_S p = rattewBlockEncGen Gate.hadamard U_S p := by rfl

theorem rattewBlockEncGen_factored {h : ℕ} (initB : Gate 1) (U_S : Gate h) (p : Bool) :
    let xzxL := (placeOne (Gate.not * Gate.pauliZ * Gate.not) ⟨0, by omega⟩).matrix
    let hL := (placeOne Gate.hadamard ⟨0, by omega⟩).matrix
    let W := rattewWGen initB U_S p
    rattewBlockEncGen initB U_S p =
      xzxL * hL * ctrlLGate (reflAB h) 1 * ctrlLGate (W⁻¹ * zTilde h * W) (W⁻¹ * zTilde h * W) *
        ctrlLGate 1 (reflAB h) * hL := by
  intro xzxL hL W
  let G := rattewGGen initB U_S p
  have hmid :
      ctrlLGate W⁻¹ W⁻¹ * ctrlLGate G G⁻¹ * ctrlLGate W W =
        ctrlLGate (reflAB h) 1 * ctrlLGate (W⁻¹ * zTilde h * W) (W⁻¹ * zTilde h * W) *
          ctrlLGate 1 (reflAB h) := by
    rw [ctrlLGate_mul, ctrlLGate_mul, ctrlLGate_mul, ctrlLGate_mul]
    congr 1
    · simp only [G, rattewGGen, W, mul_assoc, inv_mul_cancel_left, mul_one]
    · simp only [G, rattewGGen, W, _root_.mul_inv_rev, inv_inv, reflAB_inv_eq_self,
        zTilde_inv_eq_self, mul_assoc, inv_mul_cancel, mul_one, one_mul]
  change xzxL * hL * ctrlLGate W⁻¹ W⁻¹ * ctrlLGate G G⁻¹ * ctrlLGate W W * hL = _
  have h1 : xzxL * hL * ctrlLGate W⁻¹ W⁻¹ * ctrlLGate G G⁻¹ * ctrlLGate W W * hL =
      (xzxL * hL) * (ctrlLGate W⁻¹ W⁻¹ * ctrlLGate G G⁻¹ * ctrlLGate W W) * hL := by
    simp only [mul_assoc]
  have h2 : xzxL * hL * ctrlLGate (reflAB h) 1 *
        ctrlLGate (W⁻¹ * zTilde h * W) (W⁻¹ * zTilde h * W) * ctrlLGate 1 (reflAB h) * hL =
      (xzxL * hL) * (ctrlLGate (reflAB h) 1 *
        ctrlLGate (W⁻¹ * zTilde h * W) (W⁻¹ * zTilde h * W) * ctrlLGate 1 (reflAB h)) * hL := by
    simp only [mul_assoc]
  rw [h1, h2, hmid]

theorem rattewBlockEncGen_inv_eq_self {h : ℕ} (initB : Gate 1) (U_S : Gate h) (p : Bool) :
    (rattewBlockEncGen initB U_S p)⁻¹ = rattewBlockEncGen initB U_S p := by
  let xzxL : Gate (1 + ((h + 1) + h)) :=
    (placeOne (Gate.not * Gate.pauliZ * Gate.not) ⟨0, by omega⟩).matrix
  let hL : Gate (1 + ((h + 1) + h)) := (placeOne Gate.hadamard ⟨0, by omega⟩).matrix
  let M : Gate (1 + ((h + 1) + h)) :=
    ctrlLGate (rattewWGen initB U_S p)⁻¹ (rattewWGen initB U_S p)⁻¹ *
      ctrlLGate (rattewGGen initB U_S p) (rattewGGen initB U_S p)⁻¹ *
      ctrlLGate (rattewWGen initB U_S p) (rattewWGen initB U_S p)
  have hU_eq : rattewBlockEncGen initB U_S p = xzxL * (hL * M * hL) := by
    unfold rattewBlockEncGen; simp only [xzxL, hL, M, mul_assoc]
  have hh2 : hL * hL = 1 := by
    dsimp only [hL]
    rw [placeOne_matrix_mul, Gate.hadamard_mul_self, placeOne_matrix_one]
  -- `hL * xzxL * hL = -X_L` conjugates `ctrlLGate A B` to `ctrlLGate B A`, so `xzxL * (hL*M*hL)`
  -- squares to `1`!
  have hconj : xzxL * (hL * M * hL) * xzxL = hL * M⁻¹ * hL := by
    have hM_eq : M = ctrlLGate
        ((rattewWGen initB U_S p)⁻¹ * rattewGGen initB U_S p * rattewWGen initB U_S p)
        ((rattewWGen initB U_S p)⁻¹ * (rattewGGen initB U_S p)⁻¹ * rattewWGen initB U_S p) := by
      simp only [M, ctrlLGate_mul, mul_assoc]
    have hMinv : M⁻¹ = ctrlLGate
        ((rattewWGen initB U_S p)⁻¹ * (rattewGGen initB U_S p)⁻¹ * rattewWGen initB U_S p)
        ((rattewWGen initB U_S p)⁻¹ * rattewGGen initB U_S p * rattewWGen initB U_S p) := by
      rw [hM_eq, ctrlLGate_inv]
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]
    have hact (z : Fin (1 + ((h + 1) + h)) → Bool) :
        unitaryEquiv (hL * xzxL * hL) (ket z) =
          (-1 : ℂ) • ket (Function.update z ⟨0, by omega⟩ (!z ⟨0, by omega⟩)) := by
      rw [unitaryEquiv_mul, unitaryEquiv_mul]
      change (placeOne Gate.hadamard ⟨0, by omega⟩).eval
        ((placeOne (Gate.not * Gate.pauliZ * Gate.not) ⟨0, by omega⟩).eval
          ((placeOne Gate.hadamard ⟨0, by omega⟩).eval (ket z))) = _
      rw [eval_placeHadamard_ket, map_add, map_smul, map_smul, eval_placeXZX_ket,
        eval_placeXZX_ket, Function.update_self, Function.update_self, map_add, map_smul,
        map_smul, map_smul, map_smul, eval_placeHadamard_ket, eval_placeHadamard_ket,
        Function.update_self, Function.update_self]
      have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
      cases hz0 : z ⟨0, by omega⟩ <;> (
        ext v
        simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
          Function.update_idem, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]
        first
        | linear_combination -(ket (Function.update z ⟨0, by omega⟩ true)).ofLp v * (2 * hsq)
        | linear_combination -(ket (Function.update z ⟨0, by omega⟩ false)).ofLp v * (2 * hsq))
    have hswap (A B : Gate ((h + 1) + h)) :
        (hL * xzxL * hL) * ctrlLGate A B * (hL * xzxL * hL) = ctrlLGate B A := by
      apply Subtype.ext; ext y x
      have hket := congrArg (fun φ : Qubits (1 + ((h + 1) + h)) ↦ φ.ofLp y)
        (by
          rw [unitaryEquiv_mul, unitaryEquiv_mul, hact, map_smul, map_smul]
          have hfx : Function.update x ⟨0, by omega⟩ (!x ⟨0, by omega⟩) =
              joinBits (fun _ : Fin 1 ↦ !x 0) (splitBits x).2 := by
            funext i
            refine Fin.addCases (fun i0 ↦ ?_) (fun j ↦ ?_) i
            · rw [Fin.eq_zero i0]
              have h0 : Fin.castAdd ((h + 1) + h) (0 : Fin 1) = ⟨0, by omega⟩ := Fin.ext rfl
              rw [h0, Function.update_self]; simp [← h0]; congr 1
            · have hne : Fin.natAdd 1 j ≠ ⟨0, by omega⟩ := fun h ↦ by
                have := congrArg Fin.val h; simp at this
              rw [Function.update_of_ne hne]; simp
          rw [hfx, ← tensorState_ket, eval_ctrlLGate_tensor]
          have hstep : ∀ φ : Qubits ((h + 1) + h),
              unitaryEquiv (hL * xzxL * hL)
                (tensorState (ket (fun _ : Fin 1 ↦ !x 0)) φ) =
              (-1 : ℂ) • tensorState (ket (fun _ : Fin 1 ↦ x 0)) φ := by
            intro φ
            have hd : φ = ∑ w, φ.ofLp w • ket w := by ext z; simp [WithLp.ofLp_sum, ket_apply]
            conv_lhs => rw [hd]
            conv_rhs => rw [hd]
            rw [tensorState_sum_right, map_sum, tensorState_sum_right, Finset.smul_sum]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [tensorState_smul_right, map_smul, tensorState_ket, hact, smul_smul,
              tensorState_smul_right, tensorState_ket]
            rw [show Function.update (joinBits (fun _ : Fin 1 ↦ !x 0) w) ⟨0, by omega⟩
                (!(joinBits (fun _ : Fin 1 ↦ !x 0) w ⟨0, by omega⟩)) =
                joinBits (fun _ : Fin 1 ↦ x 0) w by
              funext i
              refine Fin.addCases (fun i0 ↦ ?_) (fun j ↦ ?_) i
              · rw [Fin.eq_zero i0]
                have h0 : Fin.castAdd ((h + 1) + h) (0 : Fin 1) = ⟨0, by omega⟩ := Fin.ext rfl
                rw [h0, Function.update_self, ← h0]; simp
              · have hne : Fin.natAdd 1 j ≠ ⟨0, by omega⟩ := fun h ↦ by
                  have := congrArg Fin.val h; simp at this
                rw [Function.update_of_ne hne]; simp]
            rw [mul_comm, ← smul_smul]
          rw [hstep, smul_smul, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_smul]
          have hx_t : ket x = tensorState (ket (fun _ : Fin 1 ↦ x 0)) (ket (splitBits x).2) := by
            rw [tensorState_ket]; congr 1
            have h1 : (splitBits x).1 = fun _ : Fin 1 ↦ x 0 :=
              funext fun i ↦ by rw [Fin.eq_zero i]; rfl
            rw [← h1, joinBits_splitBits]
          rw [hx_t, eval_ctrlLGate_tensor]
          cases x 0 <;> rfl :
          unitaryEquiv ((hL * xzxL * hL) * ctrlLGate A B * (hL * xzxL * hL)) (ket x) =
          unitaryEquiv (ctrlLGate B A) (ket x))
      simpa [unitaryEquiv_ket_apply] using hket
    have hmid_conj : (hL * xzxL * hL) * M * (hL * xzxL * hL) = M⁻¹ := by
      rw [hMinv]
      conv_lhs => rw [hM_eq]
      exact hswap _ _
    calc xzxL * (hL * M * hL) * xzxL
        = hL * ((hL * xzxL * hL) * M * (hL * xzxL * hL)) * hL := by
          simp only [mul_assoc, hh2, mul_one]
          rw [← mul_assoc hL hL, hh2, one_mul]
      _ = hL * M⁻¹ * hL := by rw [hmid_conj]
  have hsq : rattewBlockEncGen initB U_S p * rattewBlockEncGen initB U_S p = 1 := by
    rw [hU_eq]
    calc xzxL * (hL * M * hL) * (xzxL * (hL * M * hL))
        = (xzxL * (hL * M * hL) * xzxL) * (hL * M * hL) := by simp only [mul_assoc]
      _ = (hL * M⁻¹ * hL) * (hL * M * hL) := by rw [hconj]
      _ = hL * (M⁻¹ * ((hL * hL) * M)) * hL := by simp only [mul_assoc]
      _ = 1 := by rw [hh2, one_mul, inv_mul_cancel, mul_one, hh2]
  exact (eq_inv_of_mul_eq_one_left hsq).symm

/-- Action of `W_p(initB)` on `|0⟩_A |0⟩_B |k⟩_C` for any real first-column `initB : Gate 1`. -/
private theorem eval_rattewWGen_ket {h : ℕ} (initB : Gate 1) (c₀ c₁ : ℝ)
    (hc0 : (initB : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false) =
      (c₀ : ℂ))
    (hc1 : (initB : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ false) =
      (c₁ : ℂ))
    (U_S : Gate h) (p : Bool) (k : Fin h → Bool) :
    let ψS := unitaryEquiv U_S (ketZero h)
    let ip : ℂ := if p then Complex.I else 1
    unitaryEquiv (rattewWGen initB U_S p) (tensorState (ketZero (h + 1)) (ket k)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (∑ j : Fin h → Bool,
          ((c₀ : ℂ) * ψS.ofLp j + (if j = k then (c₁ : ℂ) * ip else 0)) •
            ket (joinBits (joinBits j (fun _ : Fin 1 ↦ false)) k) +
         ∑ j : Fin h → Bool,
          ((c₀ : ℂ) * ψS.ofLp j - (if j = k then (c₁ : ℂ) * ip else 0)) •
            ket (joinBits (joinBits j (fun _ : Fin 1 ↦ true)) k)) := by
  intro ψS ip
  unfold rattewWGen
  simp only [unitaryEquiv_mul]
  -- Step 1: `initB` on wire `B = h`.
  have h1 : unitaryEquiv (placeOne initB ⟨h, by omega⟩).matrix
      (tensorState (ketZero (h + 1)) (ket k)) =
      (c₀ : ℂ) • ket (joinBits (joinBits (zeroBits h) (fun _ : Fin 1 ↦ false)) k) +
      (c₁ : ℂ) • ket (joinBits (joinBits (zeroBits h) (fun _ : Fin 1 ↦ true)) k) := by
    change (placeOne initB ⟨h, by omega⟩).eval (tensorState (ketZero (h + 1)) (ket k)) = _
    rw [ketZero_eq, tensorState_ket, eval_placeOne_ket]
    have hB0 : joinBits (zeroBits (h + 1)) k ⟨h, by omega⟩ = false := by
      change joinBits (zeroBits (h + 1)) k (Fin.castAdd h ⟨h, by omega⟩) = false
      simp only [joinBits_castAdd]; rfl
    have hfun : (fun _ : Fin 1 ↦ joinBits (zeroBits (h + 1)) k ⟨h, by omega⟩) =
        fun _ ↦ false := funext fun _ ↦ hB0
    rw [hfun, hc0, hc1]
    have hupd (b : Bool) :
        Function.update (joinBits (zeroBits (h + 1)) k) ⟨h, by omega⟩ b =
          joinBits (joinBits (zeroBits h) (fun _ : Fin 1 ↦ b)) k := by
      funext w
      refine Fin.addCases (fun ab ↦ ?_) (fun c ↦ ?_) w
      · refine Fin.addCases (fun a ↦ ?_) (fun b1 ↦ ?_) ab
        · have hne : Fin.castAdd h (Fin.castAdd 1 a) ≠ ⟨h, by omega⟩ := fun heq ↦ by
            have := congrArg Fin.val heq; simp at this; omega
          rw [Function.update_of_ne hne]; simp [zeroBits_apply]
        · have heq : Fin.castAdd h (Fin.natAdd h b1) = ⟨h, by omega⟩ := by
            ext; simp [Fin.eq_zero b1]
          rw [heq, Function.update_self, ← heq]; simp
      · have hne : Fin.natAdd (h + 1) c ≠ ⟨h, by omega⟩ := fun heq ↦ by
          have := congrArg Fin.val heq; simp at this; omega
        rw [Function.update_of_ne hne]; simp
    rw [hupd false, hupd true]
  rw [h1, map_add, map_smul, map_smul]
  -- Step 2: `uCtrlS U_S` on `|0⟩_A |0⟩_B |k⟩_C` and `|0⟩_A |1⟩_B |k⟩_C`.
  have h2_0 : unitaryEquiv (uCtrlS U_S)
      (ket (joinBits (joinBits (zeroBits h) (fun _ : Fin 1 ↦ false)) k)) =
      ∑ j : Fin h → Bool, ψS.ofLp j • ket (joinBits (joinBits j (fun _ : Fin 1 ↦ false)) k) := by
    ext z
    rw [unitaryEquiv_ket_apply, uCtrlS, place_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one, mul_zero]
    have hcomp_in :
        (joinBits (joinBits (zeroBits h) (fun _ : Fin 1 ↦ false)) k) ∘ uCtrlSEmb h =
          joinBits (fun _ : Fin 1 ↦ false) (zeroBits h) := by
      funext i
      refine Fin.addCases (fun i0 ↦ ?_) (fun a ↦ ?_) i
      · rw [Fin.eq_zero i0]
        simp only [Function.comp_apply, uCtrlSEmb_zero, joinBits_castAdd, joinBits_natAdd]
      · simp only [Function.comp_apply, uCtrlSEmb_succ, joinBits_castAdd, joinBits_natAdd,
        zeroBits_apply]
    have hcomp_z : z ∘ uCtrlSEmb h = joinBits (fun _ : Fin 1 ↦ z ⟨h, by omega⟩)
        (fun a : Fin h ↦ z ⟨a.1, by omega⟩) := by
      funext i
      refine Fin.addCases (fun i0 ↦ ?_) (fun a ↦ ?_) i
      · rw [Fin.eq_zero i0]; simp only [Function.comp_apply, uCtrlSEmb_zero,
        joinBits_castAdd]; congr 1
      · simp only [Function.comp_apply, uCtrlSEmb_succ, joinBits_natAdd]; congr 1
    have hoff_iff :
        (∀ w, (¬∃ i : Fin (1 + h), uCtrlSEmb h i = w) →
          z w = joinBits (joinBits (zeroBits h) (fun _ : Fin 1 ↦ false)) k w) ↔
        (splitBits z).2 = k := by
      constructor
      · intro hz; funext c
        have hno : ¬∃ i : Fin (1 + h), uCtrlSEmb h i = Fin.natAdd (h + 1) c := by
          rintro ⟨i, hi⟩; have hv := congrArg Fin.val hi; have := i.2
          rw [uCtrlSEmb_apply] at hv
          split_ifs at hv <;> simp at hv <;> omega
        simpa using hz (Fin.natAdd (h + 1) c) hno
      · intro hz w hw
        have hge : h + 1 ≤ w.1 := by
          by_contra hlt
          by_cases hwh : w.1 = h
          · exact hw ⟨Fin.castAdd h 0, Fin.ext (by rw [uCtrlSEmb_zero]; simp [hwh])⟩
          · exact hw ⟨Fin.natAdd 1 ⟨w.1, by omega⟩, Fin.ext (by rw [uCtrlSEmb_succ]; simp)⟩
        have hw_eq : w = Fin.natAdd (h + 1) ⟨w.1 - (h + 1), by have := w.2; omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hw_eq]; simp only [joinBits_natAdd]
        exact congrFun hz ⟨w.1 - (h + 1), by have := w.2; omega⟩
    rw [if_congr hoff_iff rfl rfl]
    by_cases hzc : (splitBits z).2 = k
    · rw [ite_eq_left hzc, hcomp_in, hcomp_z, multiControlOp_apply]
      simp only [splitBits_joinBits, ↓reduceIte]
      by_cases hzb : z ⟨h, by omega⟩ = false
      · have h1 : (fun _ : Fin 1 ↦ z ⟨h, by omega⟩) = fun _ : Fin 1 ↦ false :=
          funext fun _ ↦ hzb
        rw [ite_eq_left h1]
        let j0 : Fin h → Bool := fun a ↦ z ⟨a.1, by omega⟩
        rw [Finset.sum_eq_single j0]
        · have hz_eq : z = joinBits (joinBits j0 (fun _ : Fin 1 ↦ false)) k := by
            funext w
            refine Fin.addCases (fun ab ↦ ?_) (fun c ↦ ?_) w
            · refine Fin.addCases (fun a ↦ ?_) (fun b1 ↦ ?_) ab
              · simp only [joinBits_castAdd, j0]; congr 1
              · have heq : Fin.castAdd h (Fin.natAdd h b1) = ⟨h, by omega⟩ :=
                  Fin.ext (by simp [Fin.eq_zero b1])
                rw [heq, hzb]; simp [← heq]
            · simp only [joinBits_natAdd]
              simpa using congrFun hzc c
          rw [ite_eq_left hz_eq]
          have hpsi :
              ψS.ofLp j0 = (U_S : Matrix (Fin h → Bool) (Fin h → Bool) ℂ) j0 (zeroBits h) := by
            dsimp only [ψS]; rw [ketZero_eq, unitaryEquiv_ket_apply]
          exact hpsi.symm
        · intro j _ hj
          have hne : z ≠ joinBits (joinBits j (fun _ : Fin 1 ↦ false)) k := fun heq ↦ hj (by
            funext a
            have ha := congrFun heq (Fin.castAdd h (Fin.castAdd 1 a))
            have hidx : Fin.castAdd h (Fin.castAdd 1 a) = ⟨a.1, by omega⟩ := Fin.ext rfl
            rw [hidx] at ha
            simpa [j0, ← hidx] using ha.symm)
          rw [ite_eq_right hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · have h1 : (fun _ : Fin 1 ↦ z ⟨h, by omega⟩) ≠ fun _ : Fin 1 ↦ false :=
          fun h ↦ hzb (congrFun h 0)
        rw [ite_eq_right h1]
        symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : z ≠ joinBits (joinBits j (fun _ : Fin 1 ↦ false)) k := fun heq ↦ hzb (by
          have hb := congrFun heq (Fin.castAdd h (Fin.natAdd h 0))
          have hidx : Fin.castAdd h (Fin.natAdd h (0 : Fin 1)) = ⟨h, by omega⟩ := Fin.ext rfl
          rw [hidx] at hb
          simpa [← hidx] using hb)
        rw [ite_eq_right hne]
    · rw [ite_eq_right hzc]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : z ≠ joinBits (joinBits j (fun _ : Fin 1 ↦ false)) k := fun heq ↦ hzc (by
        have hc := congrArg (fun u ↦ (splitBits u).2) heq
        simpa [splitBits_joinBits] using hc)
      rw [ite_eq_right hne]
  have h2_1 : unitaryEquiv (uCtrlS U_S)
      (ket (joinBits (joinBits (zeroBits h) (fun _ : Fin 1 ↦ true)) k)) =
      ket (joinBits (joinBits (zeroBits h) (fun _ : Fin 1 ↦ true)) k) := by
    ext z
    rw [unitaryEquiv_ket_apply, uCtrlS, place_apply, ket_apply]
    set x1 := joinBits (joinBits (zeroBits h) (fun _ : Fin 1 ↦ true)) k
    have hnot_ctrl : (splitBits (x1 ∘ uCtrlSEmb h)).1 ≠ fun _ : Fin 1 ↦ false := by
      intro heq
      have h0 := congrFun heq 0
      simp only [splitBits_fst, Function.comp_apply, uCtrlSEmb_zero, x1, joinBits_castAdd,
        joinBits_natAdd] at h0
      exact Bool.false_ne_true h0.symm
    by_cases hzx : z = x1
    · subst hzx; simp [multiControlOp_apply, hnot_ctrl]
    · rw [ite_eq_right hzx]
      by_cases hoff : ∀ w, (¬∃ i : Fin (1 + h), uCtrlSEmb h i = w) → z w = x1 w
      · rw [ite_eq_left hoff, multiControlOp_apply, ite_eq_right hnot_ctrl]
        split_ifs with h1 h2
        · exfalso; apply hzx; funext w
          by_cases hex : ∃ i : Fin (1 + h), uCtrlSEmb h i = w
          · rcases hex with ⟨i, rfl⟩
            have heq_comp : z ∘ uCtrlSEmb h = x1 ∘ uCtrlSEmb h := by
              rw [← joinBits_splitBits (z ∘ uCtrlSEmb h), ← joinBits_splitBits (x1 ∘ uCtrlSEmb h),
                h1, h2]
            exact congrFun heq_comp i
          · exact hoff w hex
        · rfl
        · rfl
      · rw [ite_eq_right hoff]
  rw [h2_0, h2_1]
  -- Step 3: `uCopy h` fixes `B = false` and maps `|0⟩_A |1⟩_B |k⟩_C ↦ |k⟩_A |1⟩_B |k⟩_C`.
  have hcopy_ket (a : Fin h → Bool) (b : Bool) :
      unitaryEquiv (uCopy h) (ket (joinBits (joinBits a (fun _ : Fin 1 ↦ b)) k)) =
        ket (joinBits (joinBits (if b then fun i ↦ a i ^^ k i else a) (fun _ : Fin 1 ↦ b)) k) := by
    ext z
    rw [unitaryEquiv_ket_apply, ket_apply]
    simp only [uCopy, Gate.ofInvolutive, Gate.ofPerm_apply]
    have hperm :
        uCopyPerm h (joinBits (joinBits a (fun _ : Fin 1 ↦ b)) k) =
        joinBits (joinBits (if b then fun i ↦ a i ^^ k i else a) (fun _ : Fin 1 ↦ b)) k := by
      funext w
      dsimp only [uCopyPerm]
      have hB : joinBits (joinBits a (fun _ : Fin 1 ↦ b)) k ⟨h, by omega⟩ = b := by
        have heq : (⟨h, by omega⟩ : Fin ((h + 1) + h)) = Fin.castAdd h (Fin.natAdd h 0) := rfl
        rw [heq]; simp
      refine Fin.addCases (fun ab ↦ ?_) (fun c ↦ ?_) w
      · refine Fin.addCases (fun i ↦ ?_) (fun b1 ↦ ?_) ab
        · have hlt : (Fin.castAdd h (Fin.castAdd 1 i)).1 < h := by simp
          rw [dite_eq_left hlt, hB]
          have hci : (⟨h + 1 + (Fin.castAdd h (Fin.castAdd 1 i)).1, by omega⟩ : Fin ((h + 1) + h)) =
              Fin.natAdd (h + 1) i := Fin.ext (by simp)
          rw [hci]; cases b <;> simp
        · have hge : ¬((Fin.castAdd h (Fin.natAdd h b1)).1 < h) := by simp
          rw [dite_eq_right hge]; simp
      · have hge : ¬((Fin.natAdd (h + 1) c).1 < h) := by simp; omega
        rw [dite_eq_right hge]; simp
    change (if z = uCopyPerm h (joinBits (joinBits a (fun _ : Fin 1 ↦ b)) k) then 1 else 0) = _
    rw [hperm]
  simp only [map_add, map_smul, map_sum, hcopy_ket]
  simp only [Bool.false_eq_true, ↓reduceIte, zeroBits_apply, Bool.false_xor]
  -- Step 4: `S̃^p` fixes `B = false` and multiplies `B = true` by `ip`.
  have hs_ket (a : Fin h → Bool) (b : Bool) :
      unitaryEquiv (if p then sTilde h else 1)
        (ket (joinBits (joinBits a (fun _ : Fin 1 ↦ b)) k)) =
      (if b then ip else 1) • ket (joinBits (joinBits a (fun _ : Fin 1 ↦ b)) k) := by
    have hB : joinBits (joinBits a (fun _ : Fin 1 ↦ b)) k ⟨h, by omega⟩ = b := by
      have heq : (⟨h, by omega⟩ : Fin ((h + 1) + h)) = Fin.castAdd h (Fin.natAdd h 0) := rfl
      rw [heq]; simp
    cases p
    · simp only [Bool.false_eq_true, ↓reduceIte, unitaryEquiv_one, ip]; cases b <;> simp
    · simp only [↓reduceIte, ip]
      change (placeOne phaseS ⟨h, by omega⟩).eval _ = _
      rw [eval_placePhaseS_ket, hB]
  simp only [map_smul, hs_ket, Bool.false_eq_true, ↓reduceIte, one_smul]
  -- Step 5: `H̃_W` on wire `B = h`.
  have hh_ket (a : Fin h → Bool) (b : Bool) :
      unitaryEquiv (hTilde h) (ket (joinBits (joinBits a (fun _ : Fin 1 ↦ b)) k)) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (joinBits (joinBits a (fun _ : Fin 1 ↦ false)) k) +
         (if b then (-1 : ℂ) else 1) • ket (joinBits (joinBits a (fun _ : Fin 1 ↦ true)) k)) := by
    change (placeOne Gate.hadamard ⟨h, by omega⟩).eval _ = _
    rw [eval_placeHadamard_ket]
    have hB : joinBits (joinBits a (fun _ : Fin 1 ↦ b)) k ⟨h, by omega⟩ = b := by
      have heq : (⟨h, by omega⟩ : Fin ((h + 1) + h)) = Fin.castAdd h (Fin.natAdd h 0) := rfl
      rw [heq]; simp
    have hupd (b' : Bool) :
        Function.update (joinBits (joinBits a (fun _ : Fin 1 ↦ b)) k) ⟨h, by omega⟩ b' =
          joinBits (joinBits a (fun _ : Fin 1 ↦ b')) k := by
      funext w
      refine Fin.addCases (fun ab ↦ ?_) (fun c ↦ ?_) w
      · refine Fin.addCases (fun i ↦ ?_) (fun b1 ↦ ?_) ab
        · have hne : Fin.castAdd h (Fin.castAdd 1 i) ≠ ⟨h, by omega⟩ := fun heq ↦ by
            have := congrArg Fin.val heq; simp at this; omega
          rw [Function.update_of_ne hne]; simp
        · have heq : Fin.castAdd h (Fin.natAdd h b1) = ⟨h, by omega⟩ :=
            Fin.ext (by simp [Fin.eq_zero b1])
          rw [heq, Function.update_self, ← heq]; simp
      · have hne : Fin.natAdd (h + 1) c ≠ ⟨h, by omega⟩ := fun heq ↦ by
          have := congrArg Fin.val heq; simp at this; omega
        rw [Function.update_of_ne hne]; simp
    rw [hB, hupd false, hupd true, smul_add, smul_smul, mul_comm (if b then (-1 : ℂ) else 1)]
  simp only [hh_ket, Bool.false_eq_true, ↓reduceIte, one_smul]
  -- Collapse the `if j = k` Kronecker sums on the RHS before taking components!
  simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_add, smul_sub,
    Finset.smul_sum, smul_smul]
  ext z
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hsum_f :
      (∑ x : Fin h → Bool,
        (c₀ : ℂ) * (ψS.ofLp x * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (ket (joinBits (joinBits x (fun _ : Fin 1 ↦ false)) k)).ofLp z) =
      ∑ x : Fin h → Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((c₀ : ℂ) * ψS.ofLp x) *
          (ket (joinBits (joinBits x (fun _ : Fin 1 ↦ false)) k)).ofLp z :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  have hsum_t :
      (∑ x : Fin h → Bool,
        (c₀ : ℂ) * (ψS.ofLp x * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          (ket (joinBits (joinBits x (fun _ : Fin 1 ↦ true)) k)).ofLp z) =
      ∑ x : Fin h → Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((c₀ : ℂ) * ψS.ofLp x) *
          (ket (joinBits (joinBits x (fun _ : Fin 1 ↦ true)) k)).ofLp z :=
    Finset.sum_congr rfl fun x _ ↦ by ring
  have heta : (fun i : Fin h ↦ k i) = k := rfl
  rw [hsum_f, hsum_t, heta]
  ring

/-- Generalized Rattew–Koczor Lemma 5 (`main.tex:563-565`):
for any real-first-column `initB : Gate 1`, `-½ W_p† (G_p + G_p†) W_p |0⟩^h |0⟩^1 |k⟩^h`
has eigenvalue `2 * c₀ * c₁ * Re((-i)^p ψ_k^S)`. -/
theorem eigensystem_diagBlockEncoding_gen {h : ℕ} (initB : Gate 1) (c₀ c₁ : ℝ)
    (hc0 : (initB : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false) =
      (c₀ : ℂ))
    (hc1 : (initB : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ false) =
      (c₁ : ℂ))
    (U_S : Gate h) (p : Bool) (k : Fin h → Bool) :
    let W := rattewWGen initB U_S p
    let G := rattewGGen initB U_S p
    let ψk := (unitaryEquiv U_S (ketZero h)).ofLp k
    let eig : ℝ := 2 * c₀ * c₁ * if p then ψk.im else ψk.re
    (-(2 : ℂ)⁻¹) •
      (unitaryEquiv (W⁻¹ * G * W) (tensorState (ketZero (h + 1)) (ket k)) +
       unitaryEquiv (W⁻¹ * G⁻¹ * W) (tensorState (ketZero (h + 1)) (ket k))) =
      (eig : ℂ) • tensorState (ketZero (h + 1)) (ket k) := by
  intro W G ψk eig
  have hWGW : W⁻¹ * G * W = reflAB h * (W⁻¹ * zTilde h * W) := by
    simp only [G, rattewGGen, W, mul_assoc, inv_mul_cancel_left]
  have hWGinvW : W⁻¹ * G⁻¹ * W = (W⁻¹ * zTilde h * W) * reflAB h := by
    simp only [G, rattewGGen, W, _root_.mul_inv_rev, inv_inv, reflAB_inv_eq_self,
      zTilde_inv_eq_self, mul_assoc, inv_mul_cancel, mul_one]
  set vk := tensorState (ketZero (h + 1)) (ket k)
  have hRvk : unitaryEquiv (reflAB h) vk = -vk := by
    ext z
    rw [unitaryEquiv_apply]; unfold reflAB
    rw [Matrix.mulVec_diagonal]
    simp only [vk, ketZero_eq, tensorState_ket, ket_apply]
    by_cases hz : z = joinBits (zeroBits (h + 1)) k
    · subst hz; simp [splitBits_joinBits]
    · simp [hz]
  set φ := unitaryEquiv (W⁻¹ * zTilde h * W) vk
  rw [hWGW, hWGinvW, unitaryEquiv_mul (reflAB h), unitaryEquiv_mul (W⁻¹ * zTilde h * W),
    hRvk, map_neg]
  ext z
  simp only [WithLp.ofLp_smul, WithLp.ofLp_add, WithLp.ofLp_neg, Pi.smul_apply, Pi.add_apply,
    Pi.neg_apply, smul_eq_mul]
  have hRφ : (unitaryEquiv (reflAB h) φ).ofLp z =
      (if (splitBits z).1 = zeroBits (h + 1) then (-1 : ℂ) else 1) * φ.ofLp z := by
    rw [unitaryEquiv_apply]; unfold reflAB; rw [Matrix.mulVec_diagonal]
  rw [hRφ]
  by_cases hz0 : (splitBits z).1 = zeroBits (h + 1)
  · rw [ite_eq_left hz0]
    have hcoeff : (-(2 : ℂ)⁻¹) * ((-1 : ℂ) * φ.ofLp z + -φ.ofLp z) = φ.ofLp z := by ring
    rw [hcoeff]
    -- Compute `φ.ofLp z = ⟪W |0^{h+1}, k'⟩, Z̃ (W |0^{h+1}, k⟩)⟫` where `k' = (splitBits z).2`!
    set k' := (splitBits z).2
    have hz_eq : z = joinBits (zeroBits (h + 1)) k' := by
      rw [← joinBits_splitBits z, hz0]
    have hφz : φ.ofLp z =
        ∑ w : Fin ((h + 1) + h) → Bool,
          star ((unitaryEquiv W (tensorState (ketZero (h + 1)) (ket k'))).ofLp w) *
            (unitaryEquiv (zTilde h) (unitaryEquiv W vk)).ofLp w := by
      have h1 : φ.ofLp z =
          (unitaryEquiv W⁻¹ (unitaryEquiv (zTilde h) (unitaryEquiv W vk))).ofLp z := by
        simp only [φ, unitaryEquiv_mul]
      rw [h1, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hW_inv : ((W⁻¹ : Gate ((h + 1) + h)) : Matrix _ _ ℂ) z w =
          star ((W : Matrix _ _ ℂ) w z) := by
        have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp W.2) z) w
        -- `W⁻¹ = star W` in `unitaryGroup`!
        rfl
      rw [hW_inv, ketZero_eq, tensorState_ket, ← hz_eq, unitaryEquiv_ket_apply]
    rw [hφz]
    have hWk := eval_rattewWGen_ket initB c₀ c₁ hc0 hc1 U_S p k
    have hWk' := eval_rattewWGen_ket initB c₀ c₁ hc0 hc1 U_S p k'
    have hZWk : unitaryEquiv (zTilde h) (unitaryEquiv W vk) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (∑ j : Fin h → Bool,
            ((c₀ : ℂ) * (unitaryEquiv U_S (ketZero h)).ofLp j +
              (if j = k then (c₁ : ℂ) * (if p then Complex.I else 1) else 0)) •
              ket (joinBits (joinBits j (fun _ : Fin 1 ↦ false)) k) -
           ∑ j : Fin h → Bool,
            ((c₀ : ℂ) * (unitaryEquiv U_S (ketZero h)).ofLp j -
              (if j = k then (c₁ : ℂ) * (if p then Complex.I else 1) else 0)) •
              ket (joinBits (joinBits j (fun _ : Fin 1 ↦ true)) k)) := by
      dsimp only [W, vk]; rw [hWk, map_smul, map_add, map_sum, map_sum, sub_eq_add_neg]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]; change _ • (placeOne Gate.pauliZ ⟨h, by omega⟩).eval _ = _
        rw [eval_placePauliZ_ket]
        have hB : joinBits (joinBits j (fun _ : Fin 1 ↦ false)) k ⟨h, by omega⟩ = false := by
          have : (⟨h, by omega⟩ : Fin ((h + 1) + h)) = Fin.castAdd h (Fin.natAdd h 0) := rfl
          rw [this]; simp
        rw [hB]; simp
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]; change _ • (placeOne Gate.pauliZ ⟨h, by omega⟩).eval _ = _
        rw [eval_placePauliZ_ket]
        have hB : joinBits (joinBits j (fun _ : Fin 1 ↦ true)) k ⟨h, by omega⟩ = true := by
          have : (⟨h, by omega⟩ : Fin ((h + 1) + h)) = Fin.castAdd h (Fin.natAdd h 0) := rfl
          rw [this]; simp
        rw [hB]; simp
    rw [hZWk, hWk']
    by_cases hkk' : k' = k
    · subst hkk'
      dsimp only [vk]
      rw [ketZero_eq (h + 1), tensorState_ket, ket_apply, ite_eq_left hz_eq, mul_one]
      set s2 := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      set ψS := unitaryEquiv U_S (ketZero h)
      set ip : ℂ := if p then Complex.I else 1
      have hsum_w :
          (∑ w : Fin ((h + 1) + h) → Bool,
            star ((s2 • (∑ j, ((c₀ : ℂ) * ψS.ofLp j + if j = k' then (c₁ : ℂ) * ip else 0) •
                  ket (joinBits (joinBits j (fun _ : Fin 1 ↦ false)) k') +
                ∑ j, ((c₀ : ℂ) * ψS.ofLp j - if j = k' then (c₁ : ℂ) * ip else 0) •
                  ket (joinBits (joinBits j (fun _ : Fin 1 ↦ true)) k'))).ofLp w) *
            (s2 • (∑ j, ((c₀ : ℂ) * ψS.ofLp j + if j = k' then (c₁ : ℂ) * ip else 0) •
                  ket (joinBits (joinBits j (fun _ : Fin 1 ↦ false)) k') -
                ∑ j, ((c₀ : ℂ) * ψS.ofLp j - if j = k' then (c₁ : ℂ) * ip else 0) •
                  ket (joinBits (joinBits j (fun _ : Fin 1 ↦ true)) k'))).ofLp w) =
          (2 : ℂ)⁻¹ *
            ∑ j : Fin h → Bool,
              (star ((c₀ : ℂ) * ψS.ofLp j + if j = k' then (c₁ : ℂ) * ip else 0) *
                ((c₀ : ℂ) * ψS.ofLp j + if j = k' then (c₁ : ℂ) * ip else 0) -
               star ((c₀ : ℂ) * ψS.ofLp j - if j = k' then (c₁ : ℂ) * ip else 0) *
                ((c₀ : ℂ) * ψS.ofLp j - if j = k' then (c₁ : ℂ) * ip else 0)) := by
        rw [← (joinEquiv (h + 1) h).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single k']
        · rw [← (joinEquiv h 1).sum_comp, Fintype.sum_prod_type]
          have hsq2 : star s2 * s2 = (2 : ℂ)⁻¹ := by
            simp only [s2, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
              Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hfin1 : (Finset.univ : Finset (Fin 1 → Bool)) =
              {fun _ ↦ false, fun _ ↦ true} := by
            ext f; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            cases hf : f 0
            · left; funext i; rw [Fin.eq_zero i]; exact hf
            · right; funext i; rw [Fin.eq_zero i]; exact hf
          rw [hfin1, Finset.sum_pair (fun h ↦ Bool.false_ne_true (congrFun h 0))]
          have heval_entry (b : Bool) :
              (∑ j' : Fin h → Bool,
                ((c₀ : ℂ) * ψS.ofLp j' + if j' = k' then (c₁ : ℂ) * ip else 0) •
                  ket (joinBits (joinBits j' (fun _ : Fin 1 ↦ false)) k')).ofLp
                (joinBits (joinBits j (fun _ : Fin 1 ↦ b)) k') =
              if b = false then
                (c₀ : ℂ) * ψS.ofLp j + if j = k' then (c₁ : ℂ) * ip else 0
              else 0 := by
            rw [WithLp.ofLp_sum, Finset.sum_apply]
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one,
              mul_zero]
            cases b
            · rw [ite_eq_left rfl, Finset.sum_eq_single j]
              · simp
              · intro j' _ hj'
                have hne : joinBits (joinBits j (fun _ : Fin 1 ↦ false)) k' ≠
                    joinBits (joinBits j' (fun _ : Fin 1 ↦ false)) k' := fun heq ↦ hj' (by
                  have := congrArg (fun u ↦ (splitBits (splitBits u).1).1) heq
                  simpa [splitBits_joinBits] using this.symm)
                rw [ite_eq_right hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [ite_eq_right Bool.false_ne_true.symm]
              refine Finset.sum_eq_zero fun j' _ ↦ ?_
              have hne : joinBits (joinBits j (fun _ : Fin 1 ↦ true)) k' ≠
                  joinBits (joinBits j' (fun _ : Fin 1 ↦ false)) k' := fun heq ↦ by
                have := congrFun (congrArg (fun u ↦ (splitBits (splitBits u).1).2) heq) 0
                simp [splitBits_joinBits] at this
              rw [ite_eq_right hne]
          have heval_entry2 (b : Bool) :
              (∑ j' : Fin h → Bool,
                ((c₀ : ℂ) * ψS.ofLp j' - if j' = k' then (c₁ : ℂ) * ip else 0) •
                  ket (joinBits (joinBits j' (fun _ : Fin 1 ↦ true)) k')).ofLp
                (joinBits (joinBits j (fun _ : Fin 1 ↦ b)) k') =
              if b = true then
                (c₀ : ℂ) * ψS.ofLp j - if j = k' then (c₁ : ℂ) * ip else 0
              else 0 := by
            rw [WithLp.ofLp_sum, Finset.sum_apply]
            simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply, mul_ite, mul_one,
              mul_zero]
            cases b
            · rw [ite_eq_right Bool.false_ne_true]
              refine Finset.sum_eq_zero fun j' _ ↦ ?_
              have hne : joinBits (joinBits j (fun _ : Fin 1 ↦ false)) k' ≠
                  joinBits (joinBits j' (fun _ : Fin 1 ↦ true)) k' := fun heq ↦ by
                have := congrFun (congrArg (fun u ↦ (splitBits (splitBits u).1).2) heq) 0
                simp [splitBits_joinBits] at this
              rw [ite_eq_right hne]
            · rw [ite_eq_left rfl, Finset.sum_eq_single j]
              · simp
              · intro j' _ hj'
                have hne : joinBits (joinBits j (fun _ : Fin 1 ↦ true)) k' ≠
                    joinBits (joinBits j' (fun _ : Fin 1 ↦ true)) k' := fun heq ↦ hj' (by
                  have := congrArg (fun u ↦ (splitBits (splitBits u).1).1) heq
                  simpa [splitBits_joinBits] using this.symm)
                rw [ite_eq_right hne]
              · intro h; exact absurd (Finset.mem_univ _) h
          simp only [joinEquiv_apply, WithLp.ofLp_smul, WithLp.ofLp_add,
            WithLp.ofLp_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, heval_entry,
            heval_entry2, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, add_zero, zero_add,
            sub_zero, zero_sub, star_mul']
          linear_combination
            (star ((c₀ : ℂ) * ψS.ofLp j + if j = k' then (c₁ : ℂ) * ip else 0) *
              ((c₀ : ℂ) * ψS.ofLp j + if j = k' then (c₁ : ℂ) * ip else 0) -
             star ((c₀ : ℂ) * ψS.ofLp j - if j = k' then (c₁ : ℂ) * ip else 0) *
              ((c₀ : ℂ) * ψS.ofLp j - if j = k' then (c₁ : ℂ) * ip else 0)) * hsq2
        · intro c _ hc
          refine Finset.sum_eq_zero fun ab _ ↦ ?_
          have h0 : ∀ (j : Fin h → Bool) (b : Bool),
              joinBits ab c ≠ joinBits (joinBits j (fun _ : Fin 1 ↦ b)) k' := fun j b heq ↦ hc (by
            have := congrArg (fun u ↦ (splitBits u).2) heq
            simpa [splitBits_joinBits] using this)
          simp [joinEquiv_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, ket_apply, h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum_w, Finset.sum_eq_single k']
      · simp only [↓reduceIte, eig, ψk, ψS, ip, RCLike.star_def, map_add, map_sub, map_mul,
          Complex.conj_ofReal]
        cases p
        · simp only [Bool.false_eq_true, ↓reduceIte, map_one, mul_one, Complex.ofReal_mul,
            Complex.ofReal_ofNat]
          have hre : (2 : ℂ) * (((unitaryEquiv U_S (ketZero h)).ofLp k').re : ℂ) =
              (unitaryEquiv U_S (ketZero h)).ofLp k' +
                (starRingEnd ℂ) ((unitaryEquiv U_S (ketZero h)).ofLp k') := by
            rw [Complex.add_conj]; push_cast; ring
          linear_combination -((c₀ : ℂ) * (c₁ : ℂ)) * hre
        · simp only [↓reduceIte, Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_ofNat]
          have him : (2 : ℂ) * Complex.I * (((unitaryEquiv U_S (ketZero h)).ofLp k').im : ℂ) =
              (unitaryEquiv U_S (ketZero h)).ofLp k' -
                (starRingEnd ℂ) ((unitaryEquiv U_S (ketZero h)).ofLp k') := by
            rw [Complex.sub_conj]; push_cast; ring
          linear_combination ((c₀ : ℂ) * (c₁ : ℂ) * Complex.I) * him -
            2 * (c₀ : ℂ) * (c₁ : ℂ) * (((unitaryEquiv U_S (ketZero h)).ofLp k').im : ℂ) *
              Complex.I_sq
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hne : z ≠ joinBits (zeroBits (h + 1)) k := fun heq ↦ hkk' (by
        have := congrArg (fun u ↦ (splitBits u).2) heq
        simpa [splitBits_joinBits, k'] using this)
      dsimp only [vk]
      rw [ketZero_eq (h + 1), tensorState_ket, ket_apply, ite_eq_right hne, mul_zero]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hwc : (splitBits w).2 = k
      · have hzero1 : ∀ (j : Fin h → Bool) (b : Bool),
            w ≠ joinBits (joinBits j (fun _ : Fin 1 ↦ b)) k' := fun j b heq ↦ hkk' (by
          have := congrArg (fun u ↦ (splitBits u).2) heq
          simpa [splitBits_joinBits, hwc] using this.symm)
        simp [WithLp.ofLp_smul, WithLp.ofLp_sum, ket_apply, hzero1]
      · have hzero2 : ∀ (j : Fin h → Bool) (b : Bool),
            w ≠ joinBits (joinBits j (fun _ : Fin 1 ↦ b)) k := fun j b heq ↦ hwc (by
          have := congrArg (fun u ↦ (splitBits u).2) heq
          simpa [splitBits_joinBits] using this)
        simp [WithLp.ofLp_smul, WithLp.ofLp_sum, ket_apply, hzero2]
  · rw [ite_eq_right hz0]
    have hne : z ≠ joinBits (zeroBits (h + 1)) k := fun heq ↦ hz0 (by
      rw [heq, splitBits_joinBits])
    have hvkz : vk.ofLp z = 0 := by
      dsimp only [vk]; rw [ketZero_eq (h + 1), tensorState_ket, ket_apply, ite_eq_right hne]
    rw [hvkz]
    ring

/-- Lemma 5 of Rattew–Koczor (`main.tex:563-565`):
`-½ W_p† (G_p + G_p†) W_p` has eigenvectors `|0⟩^h |0⟩^1 |k⟩^h` with eigenvalue
`Re(ψ_k^S)` for `p = false` (`0`) and `Im(ψ_k^S)` for `p = true` (`1`). -/
theorem eigensystem_diagBlockEncoding {h : ℕ} (U_S : Gate h) (p : Bool) (k : Fin h → Bool) :
    let W := rattewW U_S p
    let G := rattewG U_S p
    let ψk := (unitaryEquiv U_S (ketZero h)).ofLp k
    (-(2 : ℂ)⁻¹) •
      (unitaryEquiv (W⁻¹ * G * W) (tensorState (ketZero (h + 1)) (ket k)) +
       unitaryEquiv (W⁻¹ * G⁻¹ * W) (tensorState (ketZero (h + 1)) (ket k))) =
      ((if p then ψk.im else ψk.re : ℝ) : ℂ) • tensorState (ketZero (h + 1)) (ket k) := by
  have hc0 : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ false) (fun _ ↦ false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [Gate.hadamard_apply]
  have hc1 : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ true) (fun _ ↦ false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [Gate.hadamard_apply]
  have hgen := eigensystem_diagBlockEncoding_gen Gate.hadamard (Real.sqrt 2)⁻¹ (Real.sqrt 2)⁻¹
    hc0 hc1 U_S p k
  have h2 : 2 * (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 := by
    rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  simpa only [rattewW, rattewG, h2, one_mul] using hgen

/-- `rattewBlockEncGen initB U_S p` is an exact post-selected `(α, 1, 0)` block-encoding of
`diag(Re((-i)^p ψ_k^S))` whenever `2 * c₀ * c₁ = α⁻¹` (`α > 0`). -/
theorem isPostSelectedBlockEncoding_rattewBlockEncGen {h : ℕ} (initB : Gate 1) (c₀ c₁ α : ℝ)
    (hα : 0 < α) (hscale : 2 * c₀ * c₁ = α⁻¹)
    (hc0 : (initB : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ false) (fun _ ↦ false) =
      (c₀ : ℂ))
    (hc1 : (initB : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ true) (fun _ ↦ false) =
      (c₁ : ℂ))
    (U_S : Gate h) (p : Bool) :
    let ψS := unitaryEquiv U_S (ketZero h)
    IsPostSelectedBlockEncoding 1 (h + 1) h α 0
      (Matrix.diagonal fun k ↦ ((if p then (ψS.ofLp k).im else (ψS.ofLp k).re : ℝ) : ℂ))
      (rattewBlockEncGen initB U_S p) := by
  intro ψS
  set A : Matrix (Fin h → Bool) (Fin h → Bool) ℂ :=
    Matrix.diagonal fun k ↦ ((if p then (ψS.ofLp k).im else (ψS.ofLp k).re : ℝ) : ℂ)
  rw [isPostSelectedBlockEncoding_exact_iff 1 (h + 1) h α hα.le]
  refine ⟨((α⁻¹ : ℝ) : ℂ) • A, fun φ ↦ ?_, ?_⟩
  · have hket_action (k : Fin h → Bool) :
        postSelectZero 1 ((h + 1) + h)
          (unitaryEquiv (rattewBlockEncGen initB U_S p)
            (tensorState (ketZero 1) (tensorState (ketZero (h + 1)) (ket k)))) =
        ((α⁻¹ : ℂ) * ((if p then (ψS.ofLp k).im else (ψS.ofLp k).re : ℝ) : ℂ)) •
          tensorState (ketZero (h + 1)) (ket k) := by
      let W := rattewWGen initB U_S p
      let G := rattewGGen initB U_S p
      let hL : Gate (1 + ((h + 1) + h)) := (placeOne Gate.hadamard ⟨0, by omega⟩).matrix
      let xzxL : Gate (1 + ((h + 1) + h)) :=
        (placeOne (Gate.not * Gate.pauliZ * Gate.not) ⟨0, by omega⟩).matrix
      set vk := tensorState (ketZero (h + 1)) (ket k)
      have hhL_tensor (b : Bool) (u : Qubits ((h + 1) + h)) :
          unitaryEquiv hL (tensorState (ket (fun _ : Fin 1 ↦ b)) u) =
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
              (tensorState (ket (fun _ : Fin 1 ↦ false)) u +
               (if b then (-1 : ℂ) else 1) • tensorState (ket (fun _ : Fin 1 ↦ true)) u) := by
        have hd : u = ∑ w, u.ofLp w • ket w := by ext z; simp [WithLp.ofLp_sum, ket_apply]
        conv_lhs => rw [hd]
        conv_rhs => rw [hd]
        rw [tensorState_sum_right, tensorState_sum_right, tensorState_sum_right, map_sum,
          Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [tensorState_smul_right, tensorState_smul_right, tensorState_smul_right, map_smul,
          tensorState_ket, tensorState_ket, tensorState_ket]
        change _ • (placeOne Gate.hadamard ⟨0, by omega⟩).eval _ = _
        rw [eval_placeHadamard_ket]
        have h0 : joinBits (fun _ : Fin 1 ↦ b) w ⟨0, by omega⟩ = b := by
          have : (⟨0, by omega⟩ : Fin (1 + ((h + 1) + h))) = Fin.castAdd _ 0 := rfl
          rw [this]; simp
        have hupd (b' : Bool) :
            Function.update (joinBits (fun _ : Fin 1 ↦ b) w) ⟨0, by omega⟩ b' =
              joinBits (fun _ : Fin 1 ↦ b') w := by
          funext i
          refine Fin.addCases (fun i0 ↦ ?_) (fun j ↦ ?_) i
          · rw [Fin.eq_zero i0]
            have h0' : Fin.castAdd ((h + 1) + h) (0 : Fin 1) = ⟨0, by omega⟩ := Fin.ext rfl
            rw [h0', Function.update_self, ← h0']; simp
          · have hne : Fin.natAdd 1 j ≠ ⟨0, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this
            rw [Function.update_of_ne hne]; simp
        rw [h0, hupd false, hupd true]
        ext z; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]; ring
      have hxzxL_post (u : Qubits (1 + ((h + 1) + h))) :
          postSelectZero 1 ((h + 1) + h) (unitaryEquiv xzxL u) =
            (-1 : ℂ) • postSelectZero 1 ((h + 1) + h) u := by
        ext z
        rw [postSelectZero_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          postSelectZero_apply]
        have hd : u = ∑ w, u.ofLp w • ket w := by ext v; simp [WithLp.ofLp_sum, ket_apply]
        conv_lhs => rw [hd]
        rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        have hact (w : Fin (1 + ((h + 1) + h)) → Bool) :
            unitaryEquiv xzxL (ket w) = (if w ⟨0, by omega⟩ then (1 : ℂ) else -1) • ket w :=
          eval_placeXZX_ket ⟨0, by omega⟩ w
        rw [Finset.sum_eq_single (joinBits (zeroBits 1) z)]
        · rw [map_smul, hact, WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul, ket_apply, ite_eq_left rfl, mul_one]
          have h0 : joinBits (zeroBits 1) z ⟨0, by omega⟩ = false := by
            have : (⟨0, by omega⟩ : Fin (1 + ((h + 1) + h))) = Fin.castAdd _ 0 := rfl
            rw [this]; simp; rfl
          rw [h0]; simp [mul_comm]
        · intro w _ hw
          rw [map_smul, hact, WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul, ket_apply, ite_eq_right hw.symm, mul_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hstep :
          unitaryEquiv (rattewBlockEncGen initB U_S p) (tensorState (ketZero 1) vk) =
            unitaryEquiv xzxL (unitaryEquiv hL
              (unitaryEquiv (ctrlLGate (W⁻¹ * G * W) (W⁻¹ * G⁻¹ * W))
                (unitaryEquiv hL (tensorState (ket (fun _ : Fin 1 ↦ false)) vk)))) := by
        have hG : ctrlLGate W⁻¹ W⁻¹ * ctrlLGate G G⁻¹ * ctrlLGate W W =
            ctrlLGate (W⁻¹ * G * W) (W⁻¹ * G⁻¹ * W) := by
          rw [ctrlLGate_mul, ctrlLGate_mul]
        have hU : rattewBlockEncGen initB U_S p =
            xzxL * hL * ctrlLGate (W⁻¹ * G * W) (W⁻¹ * G⁻¹ * W) * hL := by
          unfold rattewBlockEncGen
          change xzxL * hL * ctrlLGate W⁻¹ W⁻¹ * ctrlLGate G G⁻¹ * ctrlLGate W W * hL = _
          have h1 : xzxL * hL * ctrlLGate W⁻¹ W⁻¹ * ctrlLGate G G⁻¹ * ctrlLGate W W * hL =
              (xzxL * hL) * (ctrlLGate W⁻¹ W⁻¹ * ctrlLGate G G⁻¹ * ctrlLGate W W) * hL := by
            simp only [mul_assoc]
          rw [h1, hG]
        have hzb : zeroBits 1 = fun _ : Fin 1 ↦ false := funext fun _ ↦ rfl
        rw [hU, ketZero_eq, hzb]
        simp only [unitaryEquiv_mul]
      rw [hstep, hxzxL_post, hhL_tensor false vk]
      simp only [Bool.false_eq_true, ↓reduceIte, one_smul, map_smul, map_add,
        eval_ctrlLGate_tensor, hhL_tensor]
      ext z
      simp only [postSelectZero_apply, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul, tensorState_apply, splitBits_joinBits, ket_apply]
      have h0f : (zeroBits 1 = fun _ : Fin 1 ↦ false) := funext fun _ ↦ rfl
      have h0t : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) :=
        fun h ↦ Bool.false_ne_true (congrFun h 0)
      simp only [h0f, h0t, ↓reduceIte, one_mul, zero_mul, add_zero, mul_zero]
      have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
      have heig := congrArg (fun u : Qubits ((h + 1) + h) ↦ u.ofLp z)
        (eigensystem_diagBlockEncoding_gen initB c₀ c₁ hc0 hc1 U_S p k)
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        hscale, Complex.ofReal_mul, Complex.ofReal_inv] at heig
      calc (-1 : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (unitaryEquiv (W⁻¹ * G * W) vk).ofLp z +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (unitaryEquiv (W⁻¹ * G⁻¹ * W) vk).ofLp z))
          = (-(2 : ℂ)⁻¹) *
              ((unitaryEquiv (W⁻¹ * G * W) vk).ofLp z +
                (unitaryEquiv (W⁻¹ * G⁻¹ * W) vk).ofLp z) := by
            linear_combination -((unitaryEquiv (W⁻¹ * G * W) vk).ofLp z +
              (unitaryEquiv (W⁻¹ * G⁻¹ * W) vk).ofLp z) * hsq2
        _ = _ := heig
    have hdec : φ = ∑ k : Fin h → Bool, φ.ofLp k • ket k := by
      ext z; simp [WithLp.ofLp_sum, ket_apply]
    have hps_sum : ∀ (f : (Fin h → Bool) → Qubits (1 + ((h + 1) + h))),
        postSelectZero 1 ((h + 1) + h) (∑ i, f i) =
          ∑ i, postSelectZero 1 ((h + 1) + h) (f i) := by
      intro f; ext z; simp [postSelectZero_apply, WithLp.ofLp_sum]
    conv_lhs => rw [hdec]
    rw [tensorState_sum_right, tensorState_sum_right, map_sum, hps_sum]
    ext z
    simp only [tensorState_smul_right, map_smul, postSelectZero_smul, hket_action, smul_smul,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      tensorState_apply, ket_apply, smul_apply]
    change (∑ i : Fin h → Bool,
        φ.ofLp i * ((α⁻¹ : ℂ) * ((if p then (ψS.ofLp i).im else (ψS.ofLp i).re : ℝ) : ℂ)) *
          ((ketZero (h + 1)).ofLp (splitBits z).1 * if (splitBits z).2 = i then 1 else 0)) =
      ((α⁻¹ : ℝ) : ℂ) *
        ((ketZero (h + 1)).ofLp (splitBits z).1 * (A *ᵥ φ.ofLp) (splitBits z).2)
    rw [Finset.sum_eq_single (splitBits z).2]
    · simp only [↓reduceIte, mul_one, A, Matrix.mulVec_diagonal, Complex.ofReal_inv]
      ring
    · intro i _ hi; simp [Ne.symm hi]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hα.ne', Complex.ofReal_one, one_smul]

/-- Formalization Note #1 disproof (`main.tex:170-176, 546, 567`):
the `(h + 1)`-qubit register `(A, B)` of `U_{(p)}^{(S)}` is NOT a strict unconditional Definition 2
pure ancilla — at `h = 1, U_S = Gate.hadamard (|ψ^S⟩ = |+⟩), p = false`, the output on
`|0⟩_L |0⟩_A |0⟩_B |0⟩_C` has nonzero amplitude (`‖·‖² = 1/2`) in the `(A, B) ≠ (0, 0)` subspace
on the `L = 1` branch. -/
theorem not_strict_pure_ancilla_U_p :
    let φ := unitaryEquiv (rattewBlockEnc Gate.hadamard false)
      (tensorState (ketZero 1) (tensorState (ketZero (1 + 1)) (ketZero 1)))
    ∃ z : Fin (1 + ((1 + 1) + 1)) → Bool,
      (splitBits (splitBits z).2).1 ≠ zeroBits (1 + 1) ∧ φ.ofLp z ≠ 0 := by
  intro φ
  by_contra hno
  push Not at hno
  have hnorm : ‖φ‖ ^ 2 = 1 := by
    dsimp only [φ]
    rw [LinearIsometryEquiv.norm_map, norm_sq_tensorState, norm_sq_tensorState]
    simp [ketZero_eq]
  rw [EuclideanSpace.norm_sq_eq] at hnorm
  -- On `(A, B) = 0` and `L = 0`, `postSelectZero` gives `(1/√2) |0⟩^{1+1} |0⟩^1` (norm² = 1/2).
  -- On `(A, B) = 0` and `L = 1`, `φ` vanishes identically!
  have hbe := isPostSelectedBlockEncoding_rattewBlockEncGen Gate.hadamard (Real.sqrt 2)⁻¹
    (Real.sqrt 2)⁻¹ 1 (by norm_num)
    (by rw [mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num)
    (by simp [Gate.hadamard_apply]) (by simp [Gate.hadamard_apply]) Gate.hadamard false
  obtain ⟨A_tilde, hact_post, hA_eq⟩ :=
    (isPostSelectedBlockEncoding_exact_iff 1 (1 + 1) 1 1 (by norm_num) _ _).mp hbe
  have hAt : A_tilde = Matrix.diagonal fun k ↦
      (((unitaryEquiv Gate.hadamard (ketZero 1)).ofLp k).re : ℂ) := by
    simpa [Bool.false_eq_true] using hA_eq.symm
  have hpost : postSelectZero 1 ((1 + 1) + 1) φ =
      tensorState (ketZero (1 + 1))
        (toEuclideanCLM (𝕜 := ℂ)
          (Matrix.diagonal fun k ↦ (((unitaryEquiv Gate.hadamard (ketZero 1)).ofLp k).re : ℂ))
          (ketZero 1)) := by
    simpa only [φ, rattewBlockEnc, hAt] using hact_post (ketZero 1)
  -- Show `φ.ofLp z = 0` when `L ≠ 0` and `(A, B) = (0, 0)`.
  have hL1_zero : ∀ z : Fin (1 + ((1 + 1) + 1)) → Bool,
      (splitBits z).1 ≠ zeroBits 1 → (splitBits (splitBits z).2).1 = zeroBits (1 + 1) →
        φ.ofLp z = 0 := by
    intro z hzL hzAB
    let W := rattewW Gate.hadamard false
    let G := rattewG Gate.hadamard false
    let v0 := tensorState (ketZero (1 + 1)) (ketZero 1)
    have hWGW : W⁻¹ * G * W = reflAB 1 * (W⁻¹ * zTilde 1 * W) := by
      simp only [W, G, rattewW, rattewG, rattewGGen, mul_assoc, inv_mul_cancel_left]
    have hWGinvW : W⁻¹ * G⁻¹ * W = (W⁻¹ * zTilde 1 * W) * reflAB 1 := by
      simp only [W, G, rattewW, rattewG, rattewGGen, _root_.mul_inv_rev, inv_inv,
        reflAB_inv_eq_self, zTilde_inv_eq_self, mul_assoc, inv_mul_cancel, mul_one]
    have hRv0 : unitaryEquiv (reflAB 1) v0 = -v0 := by
      ext u; rw [unitaryEquiv_apply]; unfold reflAB; rw [Matrix.mulVec_diagonal]
      simp only [v0, ketZero_eq, tensorState_ket, ket_apply]
      by_cases hu : u = joinBits (zeroBits (1 + 1)) (zeroBits 1)
      · subst hu
        rw [splitBits_joinBits, ite_eq_left rfl, ite_eq_left rfl]
        simp
      · rw [ite_eq_right hu, mul_zero, WithLp.ofLp_neg, Pi.neg_apply, ket_apply, ite_eq_right hu,
          neg_zero]
    -- On `L = 1`, `φ` has component `½ (W⁻¹ G W - W⁻¹ G⁻¹ W) v0 = ½ (R ψ - (-ψ)) = ½ (R + I) ψ`,
    -- which vanishes identically on `(splitBits u).1 = zeroBits (1 + 1)` since `R = -1` there!
    have hL1_eq : (splitBits z).1 = fun _ : Fin 1 ↦ true := by
      funext i; rw [Fin.eq_zero i]
      cases h0 : (splitBits z).1 0
      · exfalso; exact hzL (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0)
      · rfl
    have hstep : φ.ofLp z =
        (2 : ℂ)⁻¹ * ((unitaryEquiv (W⁻¹ * G * W) v0).ofLp (splitBits z).2 -
          (unitaryEquiv (W⁻¹ * G⁻¹ * W) v0).ofLp (splitBits z).2) := by
      set hL : Gate (1 + ((1 + 1) + 1)) := (placeOne Gate.hadamard ⟨0, by omega⟩).matrix
      set xzxL : Gate (1 + ((1 + 1) + 1)) :=
        (placeOne (Gate.not * Gate.pauliZ * Gate.not) ⟨0, by omega⟩).matrix
      have hU : rattewBlockEnc Gate.hadamard false =
          xzxL * hL * ctrlLGate (W⁻¹ * G * W) (W⁻¹ * G⁻¹ * W) * hL := by
        unfold rattewBlockEnc rattewBlockEncGen
        have hG : ctrlLGate W⁻¹ W⁻¹ * ctrlLGate G G⁻¹ * ctrlLGate W W =
            ctrlLGate (W⁻¹ * G * W) (W⁻¹ * G⁻¹ * W) := by
          rw [ctrlLGate_mul, ctrlLGate_mul]
        change xzxL * hL * ctrlLGate W⁻¹ W⁻¹ * ctrlLGate G G⁻¹ * ctrlLGate W W * hL = _
        have h1 : xzxL * hL * ctrlLGate W⁻¹ W⁻¹ * ctrlLGate G G⁻¹ * ctrlLGate W W * hL =
            (xzxL * hL) * (ctrlLGate W⁻¹ W⁻¹ * ctrlLGate G G⁻¹ * ctrlLGate W W) * hL := by
          simp only [mul_assoc]
        rw [h1, hG]
      dsimp only [φ]
      have hzb : zeroBits 1 = fun _ : Fin 1 ↦ false := funext fun _ ↦ rfl
      rw [hU, ketZero_eq 1, hzb]
      simp only [unitaryEquiv_mul]
      have hact_xzx (u : Qubits (1 + ((1 + 1) + 1))) :
          (unitaryEquiv xzxL u).ofLp z = u.ofLp z := by
        have h1 : ∀ w, unitaryEquiv xzxL (ket w) =
            (if w ⟨0, by omega⟩ then (1 : ℂ) else -1) • ket w :=
          eval_placeXZX_ket ⟨0, by omega⟩
        have hd : u = ∑ w, u.ofLp w • ket w := by ext v; simp [WithLp.ofLp_sum, ket_apply]
        conv_lhs => rw [hd]
        rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single z]
        · rw [map_smul, h1, WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul, ket_apply, ite_eq_left rfl, mul_one]
          have hz0 : z ⟨0, by omega⟩ = true := congrFun hL1_eq 0
          rw [hz0]; simp
        · intro w _ hw
          rw [map_smul, h1, WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.smul_apply, Pi.smul_apply,
            smul_eq_mul, smul_eq_mul, ket_apply, ite_eq_right hw.symm, mul_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hact_xzx]
      have hhL_t (b : Bool) (u : Qubits ((1 + 1) + 1)) :
          unitaryEquiv hL (tensorState (ket (fun _ : Fin 1 ↦ b)) u) =
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
              (tensorState (ket (fun _ : Fin 1 ↦ false)) u +
               (if b then (-1 : ℂ) else 1) • tensorState (ket (fun _ : Fin 1 ↦ true)) u) := by
        have hd : u = ∑ w, u.ofLp w • ket w := by ext v; simp [WithLp.ofLp_sum, ket_apply]
        conv_lhs => rw [hd]
        conv_rhs => rw [hd]
        rw [tensorState_sum_right, tensorState_sum_right, tensorState_sum_right, map_sum,
          Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [tensorState_smul_right, tensorState_smul_right, tensorState_smul_right, map_smul,
          tensorState_ket, tensorState_ket, tensorState_ket]
        change _ • (placeOne Gate.hadamard ⟨0, by omega⟩).eval _ = _
        rw [eval_placeHadamard_ket]
        have h0 : joinBits (fun _ : Fin 1 ↦ b) w ⟨0, by omega⟩ = b :=
          joinBits_zero_apply (fun _ ↦ b) w
        have hupd (b' : Bool) :
            Function.update (joinBits (fun _ : Fin 1 ↦ b) w) ⟨0, by omega⟩ b' =
              joinBits (fun _ : Fin 1 ↦ b') w := by
          funext i
          refine Fin.addCases (fun i0 ↦ ?_) (fun j ↦ ?_) i
          · rw [Fin.eq_zero i0]
            have h0' : Fin.castAdd ((1 + 1) + 1) (0 : Fin 1) = ⟨0, by omega⟩ := Fin.ext rfl
            rw [h0', Function.update_self, ← h0']
            exact (joinBits_zero_apply (fun _ ↦ b') w).symm
          · have hne : Fin.natAdd 1 j ≠ ⟨0, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this
            rw [Function.update_of_ne hne]; simp
        rw [h0, hupd false, hupd true]
        ext v; simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul]; ring
      rw [hhL_t false]
      simp only [Bool.false_eq_true, ↓reduceIte, one_smul, map_smul, map_add,
        eval_ctrlLGate_tensor, hhL_t]
      simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        tensorState_apply, hL1_eq, ket_apply]
      have hne_ft : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) :=
        fun h ↦ Bool.false_ne_true (congrFun h 0).symm
      simp only [hne_ft, ↓reduceIte, zero_mul, one_mul, zero_add]
      have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hv0_eq : tensorState (ketZero (1 + 1)) (ket (fun _ : Fin 1 ↦ false)) = v0 := by
        simp [v0, ketZero_eq, hzb]
      rw [hv0_eq]
      simp only [← unitaryEquiv_mul, ← mul_assoc]
      linear_combination ((unitaryEquiv (W⁻¹ * G * W) v0).ofLp (splitBits z).2 -
        (unitaryEquiv (W⁻¹ * G⁻¹ * W) v0).ofLp (splitBits z).2) * hsq2
    rw [hstep, hWGW, hWGinvW, unitaryEquiv_mul (reflAB 1), unitaryEquiv_mul (W⁻¹ * zTilde 1 * W),
      hRv0, map_neg]
    set ψ := unitaryEquiv (W⁻¹ * zTilde 1 * W) v0
    have hRψ : (unitaryEquiv (reflAB 1) ψ).ofLp (splitBits z).2 = -ψ.ofLp (splitBits z).2 := by
      rw [unitaryEquiv_apply]; unfold reflAB; rw [Matrix.mulVec_diagonal, ite_eq_left hzAB]
      simp
    simp only [hRψ, WithLp.ofLp_neg, Pi.neg_apply, sub_neg_eq_add, neg_add_cancel, mul_zero]
  -- Now every `z ≠ 0` has `φ.ofLp z = 0`!
  have hsum_single :
      (∑ z : Fin (1 + ((1 + 1) + 1)) → Bool, ‖φ.ofLp z‖ ^ 2) =
        ‖φ.ofLp (zeroBits (1 + ((1 + 1) + 1)))‖ ^ 2 := by
    rw [Finset.sum_eq_single (zeroBits (1 + ((1 + 1) + 1)))]
    · intro z _ hz
      by_cases hzAB : (splitBits (splitBits z).2).1 = zeroBits (1 + 1)
      · by_cases hzL : (splitBits z).1 = zeroBits 1
        · -- `L = 0` and `(A, B) = 0`, so `C ≠ 0`, where `hpost` says amplitude is `0`!
          have hz_eq : z = joinBits (zeroBits 1) (splitBits z).2 := by
            rw [← hzL, joinBits_splitBits]
          have hval : φ.ofLp z = (postSelectZero 1 ((1 + 1) + 1) φ).ofLp (splitBits z).2 := by
            rw [postSelectZero_apply, ← hz_eq]
          have h0_val : φ.ofLp z = 0 := by
            rw [hval, hpost]
            have hCne : (splitBits (splitBits z).2).2 ≠ zeroBits 1 := fun hC ↦ hz (by
              rw [hz_eq, ← joinBits_splitBits (splitBits z).2, hzAB, hC,
                joinBits_zeroBits, joinBits_zeroBits])
            simp only [tensorState_apply, ketZero_eq, ket_apply]
            change _ * ((Matrix.diagonal fun k ↦
                (((unitaryEquiv Gate.hadamard (ket (zeroBits 1))).ofLp k).re : ℂ)) *ᵥ
                (ket (zeroBits 1)).ofLp) (splitBits (splitBits z).2).2 = 0
            simp [Matrix.mulVec_diagonal, ket_apply, hCne]
          rw [h0_val]; norm_num
        · rw [hL1_zero z hzL hzAB]; norm_num
      · rw [hno z hzAB]; norm_num
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum_single] at hnorm
  have hval0 : φ.ofLp (zeroBits (1 + ((1 + 1) + 1))) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have hz0 : zeroBits (1 + ((1 + 1) + 1)) = joinBits (zeroBits 1) (zeroBits ((1 + 1) + 1)) :=
      (joinBits_zeroBits 1 ((1 + 1) + 1)).symm
    have hz1 : zeroBits ((1 + 1) + 1) = joinBits (zeroBits (1 + 1)) (zeroBits 1) :=
      (joinBits_zeroBits (1 + 1) 1).symm
    rw [hz0, ← postSelectZero_apply, hpost, hz1]
    simp only [tensorState_apply, splitBits_joinBits, ketZero_eq, ket_apply, ↓reduceIte, one_mul]
    change ((Matrix.diagonal fun k ↦
        (((unitaryEquiv Gate.hadamard (ket (zeroBits 1))).ofLp k).re : ℂ)) *ᵥ
        (ket (zeroBits 1)).ofLp) (zeroBits 1) = _
    simp only [Matrix.mulVec_diagonal, ket_apply, ↓reduceIte, mul_one]
    have hH0 : (unitaryEquiv Gate.hadamard (ket (zeroBits 1))).ofLp (zeroBits 1) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [unitaryEquiv_ket_apply, Gate.hadamard_apply]; simp [zeroBits_apply]
    rw [hH0, Complex.ofReal_re]
  rw [hval0, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
    inv_pow, Real.sq_sqrt (by norm_num)] at hnorm
  norm_num at hnorm


end Papers.arxiv_2411_01131
