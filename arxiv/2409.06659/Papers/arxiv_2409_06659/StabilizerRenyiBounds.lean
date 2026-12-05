module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Yu-Ao Chen, Zhiping Liu, Zhan
   Yu, Zanqiu Shen, Xin Wang, "Amortized Stabilizer Rényi Entropy of Quantum Dynamics",
   arXiv:2409.06659, https://arxiv.org/abs/2409.06659. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2409_06659.StabilizerRenyi

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal SRE Increment Bound and Single-Qubit `√T` Nonstabilizerness Boost

Establishes the universal `2n` increment upper bound `M_α((U ⊗ I_{2^m}) |ψ⟩) - M_α(|ψ⟩) ≤ 2n`
for all `α ≥ 0` (ensuring boundedness of amortized stabilizer Rényi entropy) and proves the
single-qubit `√T` nonstabilizerness-boost phenomenon (`main.tex:519-530`) together with the exact
value `M_2(T |+⟩) = 2 - log_2 3`.

## Main results

* `Papers.arxiv_2409_06659.sum_sq_pauliExpect_actGate_tensor_one`: partial-trace Parseval
  invariance of squared Pauli expectations under `U ⊗ I_{2^m}`.
* `Papers.arxiv_2409_06659.stabilizerRenyiEntropy_actGate_tensor_one_sub_le`: universal bound
  `M_α((U ⊗ I_{2^m}) |ψ⟩) - M_α(|ψ⟩) ≤ 2n` for all `α ≥ 0`.
* `Papers.arxiv_2409_06659.stabilizerRenyiEntropy_two_equatorialState`: closed form
  `M_2(|φ_θ⟩) = 3 - log_2(7 + cos(4θ))`.
* `Papers.arxiv_2409_06659.stabilizerRenyiEntropy_two_phaseT_plusState`:
  `M_2(T |+⟩) = 2 - log_2 3`.
* `Papers.arxiv_2409_06659.stabilizerRenyiEntropy_two_sqrtT_le_of_isStabilizerState` and
  `Papers.arxiv_2409_06659.stabilizerRenyiEntropy_two_sqrtT_magic_boost`: `√T` boost example
  (`main.tex:519-530`).
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators ComplexConjugate

private theorem bool_mul_eq4 (a b : Bool) : a * b = (a && b) := rfl

private theorem rpow_sub_one_mul_self' {x α : ℝ} (hx : 0 < x) :
    x ^ (α - 1) * x = x ^ α := by
  calc x ^ (α - 1) * x = x ^ (α - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ ((α - 1) + 1) := (Real.rpow_add hx (α - 1) 1).symm
    _ = x ^ α := by rw [sub_add_cancel]

private theorem logb_two_two' : Real.logb 2 2 = 1 :=
  Real.logb_self_eq_one (by norm_num)

/-! ### Universal `2n` increment upper bound for `M_α((U ⊗ I_m)|ψ⟩) - M_α(|ψ⟩)` -/

/-- Partial-trace Parseval invariance: for any `n`-qubit unitary `U` and any fixed `m`-qubit Pauli
string `P_{c, d}`, acting by `U ⊗ I_{2^m}` preserves the squared-norm sum
`∑_{a, b} ⟨ψ| P_{a, b} ⊗ P_{c, d} |ψ⟩^2`. -/
theorem sum_sq_pauliExpect_actGate_tensor_one {n m : ℕ} (U : Gate n)
    (ψ : PureState (n + m)) (c d : Fin m → Bool) :
    (∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (pauliExpect (actGate (tensorGate U (1 : Gate m)) ψ)
          (Fin.append a c) (Fin.append b d)) ^ 2) =
    (∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
        (pauliExpect ψ (Fin.append a c) (Fin.append b d)) ^ 2) := by
  let B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    Matrix.of fun y₁ x₁ =>
      ∑ y₂ : Fin m → Bool, ∑ x₂ : Fin m → Bool,
        pureState ψ.vec (Fin.append y₁ y₂) (Fin.append x₁ x₂) * hermPauli c d x₂ y₂
  have htrB : ∀ (χ : PureState (n + m)) (a b : Fin n → Bool),
      ((Matrix.of fun y₁ x₁ =>
          ∑ y₂ : Fin m → Bool, ∑ x₂ : Fin m → Bool,
            pureState χ.vec (Fin.append y₁ y₂) (Fin.append x₁ x₂) * hermPauli c d x₂ y₂) *
        hermPauli a b).trace =
      (pureState χ.vec * hermPauli (Fin.append a c) (Fin.append b d)).trace := by
    intro χ a b
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
    have houter := Fintype.sum_equiv (Fin.appendEquiv n m)
      (fun p : (Fin n → Bool) × (Fin m → Bool) =>
        ∑ x : Fin (n + m) → Bool,
          pureState χ.vec (Fin.append p.1 p.2) x *
            hermPauli (Fin.append a c) (Fin.append b d) x (Fin.append p.1 p.2))
      (fun y : Fin (n + m) → Bool =>
        ∑ x : Fin (n + m) → Bool,
          pureState χ.vec y x * hermPauli (Fin.append a c) (Fin.append b d) x y)
      (fun _ => rfl)
    rw [← houter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    have hinner := Fintype.sum_equiv (Fin.appendEquiv n m)
      (fun q : (Fin n → Bool) × (Fin m → Bool) =>
        pureState χ.vec (Fin.append y₁ y₂) (Fin.append q.1 q.2) *
          hermPauli (Fin.append a c) (Fin.append b d) (Fin.append q.1 q.2) (Fin.append y₁ y₂))
      (fun x : Fin (n + m) → Bool =>
        pureState χ.vec (Fin.append y₁ y₂) x *
          hermPauli (Fin.append a c) (Fin.append b d) x (Fin.append y₁ y₂))
      (fun _ => rfl)
    rw [← hinner, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
    rw [hermPauli_append, tensorMat_apply, fstBits_append, fstBits_append, sndBits_append,
      sndBits_append]
    ring
  have hBact : (Matrix.of fun y₁ x₁ =>
      ∑ y₂ : Fin m → Bool, ∑ x₂ : Fin m → Bool,
        pureState (actGate (tensorGate U (1 : Gate m)) ψ).vec
          (Fin.append y₁ y₂) (Fin.append x₁ x₂) * hermPauli c d x₂ y₂) =
      U.1 * B * U.1ᴴ := by
    let Umat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U.1
    have hpure : pureState (actGate (tensorGate U (1 : Gate m)) ψ).vec =
        tensorMat Umat (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) * pureState ψ.vec *
          tensorMat Umatᴴ (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) := by
      ext y x
      simp only [pureState_apply, actGate_vec, unitaryEquiv_apply, tensorGate_coe,
        OneMemClass.coe_one, Matrix.mul_apply, tensorMat_apply, mulVec, dotProduct,
        conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul', Umat]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.one_apply]
      by_cases h1 : sndBits y = sndBits i <;> by_cases h2 : sndBits x = sndBits j
      · simp [h1, h2]; ring
      · simp [h1, h2, Ne.symm h2]
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
    ext y₁ x₁
    change (∑ y₂ : Fin m → Bool, ∑ x₂ : Fin m → Bool,
        pureState (actGate (tensorGate U (1 : Gate m)) ψ).vec
          (Fin.append y₁ y₂) (Fin.append x₁ x₂) * hermPauli c d x₂ y₂) =
      (Umat * B * Umatᴴ) y₁ x₁
    simp only [Matrix.mul_apply, hpure, tensorMat_apply, B, Matrix.of_apply]
    have hsum1 : ∀ y₂ x₂ : Fin m → Bool,
        (∑ j : Fin (n + m) → Bool,
          (∑ i : Fin (n + m) → Bool,
            Umat (fstBits (Fin.append y₁ y₂)) (fstBits i) *
              (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (sndBits (Fin.append y₁ y₂))
                (sndBits i) *
              pureState ψ.vec i j) *
            (Umatᴴ (fstBits j) (fstBits (Fin.append x₁ x₂)) *
              (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (sndBits j)
                (sndBits (Fin.append x₁ x₂)))) =
        ∑ u₁ : Fin n → Bool, ∑ v₁ : Fin n → Bool,
          Umat y₁ u₁ * pureState ψ.vec (Fin.append u₁ y₂) (Fin.append v₁ x₂) * Umatᴴ v₁ x₁ := by
      intro y₂ x₂
      rw [fstBits_append, sndBits_append, fstBits_append, sndBits_append]
      have h1 := Fintype.sum_equiv (Fin.appendEquiv n m)
        (fun q : (Fin n → Bool) × (Fin m → Bool) =>
          (∑ i : Fin (n + m) → Bool,
            Umat y₁ (fstBits i) * (1 : Matrix _ _ ℂ) y₂ (sndBits i) *
              pureState ψ.vec i (Fin.append q.1 q.2)) *
            (Umatᴴ q.1 x₁ * (1 : Matrix _ _ ℂ) q.2 x₂))
        (fun j : Fin (n + m) → Bool =>
          (∑ i : Fin (n + m) → Bool,
            Umat y₁ (fstBits i) * (1 : Matrix _ _ ℂ) y₂ (sndBits i) *
              pureState ψ.vec i j) *
            (Umatᴴ (fstBits j) x₁ * (1 : Matrix _ _ ℂ) (sndBits j) x₂))
        (fun q => by
          rw [show (Fin.appendEquiv n m) q = Fin.append q.1 q.2 from rfl,
            fstBits_append, sndBits_append])
      rw [← h1, Fintype.sum_prod_type]
      have hcoll_j : ∀ v₁ : Fin n → Bool,
          (∑ v₂ : Fin m → Bool,
            (∑ i : Fin (n + m) → Bool,
              Umat y₁ (fstBits i) * (1 : Matrix _ _ ℂ) y₂ (sndBits i) *
                pureState ψ.vec i (Fin.append v₁ v₂)) *
              (Umatᴴ v₁ x₁ * (1 : Matrix _ _ ℂ) v₂ x₂)) =
          (∑ i : Fin (n + m) → Bool,
            Umat y₁ (fstBits i) * (1 : Matrix _ _ ℂ) y₂ (sndBits i) *
              pureState ψ.vec i (Fin.append v₁ x₂)) * Umatᴴ v₁ x₁ := by
        intro v₁
        rw [Finset.sum_eq_single x₂ (fun v₂ _ hv₂ => by
          rw [Matrix.one_apply, ite_eq_right hv₂, mul_zero, mul_zero]) (by simp)]
        rw [Matrix.one_apply, ite_eq_left rfl, mul_one]
      simp_rw [hcoll_j]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      have h2 := Fintype.sum_equiv (Fin.appendEquiv n m)
        (fun p : (Fin n → Bool) × (Fin m → Bool) =>
          Umat y₁ p.1 * (1 : Matrix _ _ ℂ) y₂ p.2 *
            pureState ψ.vec (Fin.append p.1 p.2) (Fin.append v₁ x₂))
        (fun i : Fin (n + m) → Bool =>
          Umat y₁ (fstBits i) * (1 : Matrix _ _ ℂ) y₂ (sndBits i) *
            pureState ψ.vec i (Fin.append v₁ x₂))
        (fun p => by
          rw [show (Fin.appendEquiv n m) p = Fin.append p.1 p.2 from rfl,
            fstBits_append, sndBits_append])
      rw [← h2, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.sum_eq_single y₂ (fun u₂ _ hu₂ => by
        rw [Matrix.one_apply, ite_eq_right hu₂.symm, mul_zero, zero_mul]) (by simp)]
      rw [Matrix.one_apply, ite_eq_left rfl, mul_one]
    have hstep1 :
        (∑ y₂, ∑ x₂,
          (∑ j,
            (∑ i,
              Umat (fstBits (Fin.append y₁ y₂)) (fstBits i) *
                (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (sndBits (Fin.append y₁ y₂))
                  (sndBits i) *
                pureState ψ.vec i j) *
              (Umatᴴ (fstBits j) (fstBits (Fin.append x₁ x₂)) *
                (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (sndBits j)
                  (sndBits (Fin.append x₁ x₂)))) *
            hermPauli c d x₂ y₂) =
        ∑ y₂, ∑ x₂, ∑ u₁, ∑ v₁,
          Umat y₁ u₁ * pureState ψ.vec (Fin.append u₁ y₂) (Fin.append v₁ x₂) * Umatᴴ v₁ x₁ *
            hermPauli c d x₂ y₂ :=
      Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun x₂ _ => by
        rw [hsum1 y₂ x₂, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u₁ _ => by rw [Finset.sum_mul]
    rw [hstep1]
    calc ∑ y₂, ∑ x₂, ∑ u₁, ∑ v₁,
          Umat y₁ u₁ * pureState ψ.vec (Fin.append u₁ y₂) (Fin.append v₁ x₂) * Umatᴴ v₁ x₁ *
            hermPauli c d x₂ y₂
        = ∑ v₁, ∑ u₁, ∑ y₂, ∑ x₂,
          Umat y₁ u₁ * (pureState ψ.vec (Fin.append u₁ y₂) (Fin.append v₁ x₂) *
            hermPauli c d x₂ y₂) * Umatᴴ v₁ x₁ := by
            trans ∑ y₂, ∑ u₁, ∑ v₁, ∑ x₂,
                Umat y₁ u₁ * (pureState ψ.vec (Fin.append u₁ y₂) (Fin.append v₁ x₂) *
                  hermPauli c d x₂ y₂) * Umatᴴ v₁ x₁
            · refine Finset.sum_congr rfl fun y₂ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
            · rw [Finset.sum_comm]
              trans ∑ u₁, ∑ v₁, ∑ y₂, ∑ x₂,
                  Umat y₁ u₁ * (pureState ψ.vec (Fin.append u₁ y₂) (Fin.append v₁ x₂) *
                    hermPauli c d x₂ y₂) * Umatᴴ v₁ x₁
              · refine Finset.sum_congr rfl fun u₁ _ => ?_
                rw [Finset.sum_comm]
              · rw [Finset.sum_comm]
      _ = ∑ v₁, (∑ u₁, Umat y₁ u₁ *
            (∑ y₂, ∑ x₂, pureState ψ.vec (Fin.append u₁ y₂) (Fin.append v₁ x₂) *
              hermPauli c d x₂ y₂)) * Umatᴴ v₁ x₁ := by
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u₁ _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
  have hnorm_eq : ∀ (χ : PureState (n + m)) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      (∀ a b, (A * hermPauli a b).trace =
        (pureState χ.vec * hermPauli (Fin.append a c) (Fin.append b d)).trace) →
      (∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          (pauliExpect χ (Fin.append a c) (Fin.append b d)) ^ 2) =
      ((2 ^ n : ℝ) * (Aᴴ * A).trace.re) := by
    intro χ A hA
    have hparse := sum_norm_sq_trace_mul_hermPauli A
    have h1 : (∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
          (pauliExpect χ (Fin.append a c) (Fin.append b d)) ^ 2) =
        ∑ a : Fin n → Bool, ∑ b : Fin n → Bool, ‖(A * hermPauli a b).trace‖ ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hA a b, norm_trace_pureState_mul_hermPauli, sq_abs]
    rw [h1, hparse]
  rw [hnorm_eq (actGate (tensorGate U (1 : Gate m)) ψ) (U.1 * B * U.1ᴴ)
        (fun a b => by rw [← hBact]; exact htrB _ a b),
      hnorm_eq ψ B (htrB ψ)]
  congr 2
  have hU1 : U.1ᴴ * U.1 = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have htr_eq : ((U.1 * B * U.1ᴴ)ᴴ * (U.1 * B * U.1ᴴ)).trace = (Bᴴ * B).trace := by
    calc ((U.1 * B * U.1ᴴ)ᴴ * (U.1 * B * U.1ᴴ)).trace
        = (U.1 * (Bᴴ * (U.1ᴴ * U.1) * B) * U.1ᴴ).trace := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (U.1 * (Bᴴ * B) * U.1ᴴ).trace := by rw [hU1, Matrix.mul_one]
      _ = (Bᴴ * B).trace := by rw [Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
  rw [htr_eq]

/-- **Universal `2n` increment bound**: for all `α ≥ 0`, any `n`-qubit unitary `U`, any `m : ℕ`,
and any `(n + m)`-qubit pure state `|ψ⟩`, `M_α((U ⊗ I_{2^m}) |ψ⟩) - M_α(|ψ⟩) ≤ 2n`. This
guarantees boundedness of the amortized `α`-stabilizer Rényi entropy for all `α ≥ 0`. -/
theorem stabilizerRenyiEntropy_actGate_tensor_one_sub_le {α : ℝ} (hα : 0 ≤ α) {n m : ℕ}
    (U : Gate n) (ψ : PureState (n + m)) :
    stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) ψ) -
      stabilizerRenyiEntropy α ψ ≤ 2 * (n : ℝ) := by
  classical
  let φ := actGate (tensorGate U (1 : Gate m)) ψ
  let I := (Fin n → Bool) × (Fin n → Bool)
  let N : ℝ := (4 ^ n : ℝ)
  have hcardI : (Fintype.card I : ℝ) = N := by
    simp only [I, N, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_pow]; norm_num
  have hNpos : 0 < N := by positivity
  have hsum_eq : ∀ c d : Fin m → Bool,
      (∑ p : I, pauliProb φ (Fin.append p.1 c) (Fin.append p.2 d)) =
      (∑ p : I, pauliProb ψ (Fin.append p.1 c) (Fin.append p.2 d)) := by
    intro c d
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [pauliProb_eq, ← Finset.sum_div]
    congr 1
    exact sum_sq_pauliExpect_actGate_tensor_one U ψ c d
  let e : ((Fin (n + m) → Bool) × (Fin (n + m) → Bool)) ≃
      (I × ((Fin m → Bool) × (Fin m → Bool))) :=
    { toFun := fun p => ((fstBits p.1, fstBits p.2), (sndBits p.1, sndBits p.2))
      invFun := fun q => (Fin.append q.1.1 q.2.1, Fin.append q.1.2 q.2.2)
      left_inv := fun p => Prod.ext (append_fstBits_sndBits _) (append_fstBits_sndBits _)
      right_inv := fun q => Prod.ext (Prod.ext (fstBits_append _ _) (fstBits_append _ _))
        (Prod.ext (sndBits_append _ _) (sndBits_append _ _)) }
  have hlogN : Real.logb 2 N = 2 * (n : ℝ) := by
    rw [show N = (2 : ℝ) ^ (2 * n) by simp only [N, pow_mul]; norm_num, Real.logb_pow,
      logb_two_two', mul_one, Nat.cast_mul, Nat.cast_ofNat]
  by_cases h0 : α = 0
  · subst h0
    rw [stabilizerRenyiEntropy_zero, stabilizerRenyiEntropy_zero]
    let Sφ := Finset.univ.filter fun p : (Fin (n + m) → Bool) × (Fin (n + m) → Bool) =>
      pauliProb φ p.1 p.2 ≠ 0
    let Sψ := Finset.univ.filter fun p : (Fin (n + m) → Bool) × (Fin (n + m) → Bool) =>
      pauliProb ψ p.1 p.2 ≠ 0
    have hcard_le : (Sφ.card : ℝ) ≤ N * (Sψ.card : ℝ) := by
      have hnat : Sφ.card ≤ Fintype.card I * Sψ.card := by
        let fiber : ((Fin m → Bool) × (Fin m → Bool)) →
            (PureState (n + m)) → Finset I := fun q χ =>
          Finset.univ.filter fun p : I => pauliProb χ (Fin.append p.1 q.1) (Fin.append p.2 q.2) ≠ 0
        have hdecomp : ∀ χ : PureState (n + m),
            (Finset.univ.filter fun p : (Fin (n + m) → Bool) × (Fin (n + m) → Bool) =>
              pauliProb χ p.1 p.2 ≠ 0).card =
            ∑ q : (Fin m → Bool) × (Fin m → Bool), (fiber q χ).card := by
          intro χ
          rw [← Finset.card_sigma]
          refine Finset.card_bij
            (fun p _ => ⟨(sndBits p.1, sndBits p.2), (fstBits p.1, fstBits p.2)⟩)
            ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_sigma, Finset.mem_univ, true_and, fiber, Finset.mem_filter,
              append_fstBits_sndBits] at hp ⊢
            exact hp
          · intro p _ r _ hpr
            have h1 := congrArg Sigma.fst hpr
            have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hpr).2
            exact Prod.ext
              (by rw [← append_fstBits_sndBits p.1, ← append_fstBits_sndBits r.1,
                (Prod.mk.inj h2).1, (Prod.mk.inj h1).1])
              (by rw [← append_fstBits_sndBits p.2, ← append_fstBits_sndBits r.2,
                (Prod.mk.inj h2).2, (Prod.mk.inj h1).2])
          · intro ⟨q, p⟩ hqp
            refine ⟨(Fin.append p.1 q.1, Fin.append p.2 q.2), ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
                at hqp
              simpa [Finset.mem_filter] using hqp
            · refine Sigma.ext (Prod.ext (sndBits_append _ _) (sndBits_append _ _)) ?_
              exact heq_of_eq (Prod.ext (fstBits_append _ _) (fstBits_append _ _))
        rw [hdecomp φ, hdecomp ψ, Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        by_cases hne : (fiber q ψ).Nonempty
        · have hge1 : 1 ≤ (fiber q ψ).card := Finset.card_pos.mpr hne
          calc (fiber q φ).card ≤ Fintype.card I := Finset.card_le_univ _
            _ = Fintype.card I * 1 := (mul_one _).symm
            _ ≤ Fintype.card I * (fiber q ψ).card := Nat.mul_le_mul_left _ hge1
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          have hsumψ0 : ∑ p : I, pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) = 0 := by
            refine Finset.sum_eq_zero fun p _ => ?_
            by_contra hp
            have : p ∈ fiber q ψ := by simp [fiber, hp]
            rw [hne] at this; exact Finset.notMem_empty p this
          have hsumφ0 : ∑ p : I, pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2) = 0 := by
            rw [hsum_eq q.1 q.2, hsumψ0]
          have hφemp : fiber q φ = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro p hp
            simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact hp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => pauliProb_nonneg _ _ _).mp
              hsumφ0 p (Finset.mem_univ p))
          rw [hφemp]; simp
      have hcast : (Sφ.card : ℝ) ≤ ((Fintype.card I * Sψ.card : ℕ) : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_mul, hcardI] at hcast
    have hposψ : (0 : ℝ) < (Sψ.card : ℝ) := by
      have hmem : ((0 : Fin (n + m) → Bool), (0 : Fin (n + m) → Bool)) ∈ Sψ := by
        simp [Sψ, pauliProb_zero_zero]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
    have hposφ : (0 : ℝ) < (Sφ.card : ℝ) := by
      have hmem : ((0 : Fin (n + m) → Bool), (0 : Fin (n + m) → Bool)) ∈ Sφ := by
        simp [Sφ, pauliProb_zero_zero]
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, hmem⟩)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hposφ hcard_le
    rw [Real.logb_mul (ne_of_gt hNpos) (ne_of_gt hposψ), hlogN] at hlog
    change (Real.logb 2 (Sφ.card : ℝ) - ((n + m : ℕ) : ℝ)) -
      (Real.logb 2 (Sψ.card : ℝ) - ((n + m : ℕ) : ℝ)) ≤ 2 * (n : ℝ)
    linarith
  · by_cases h1 : α = 1
    · subst h1
      rw [stabilizerRenyiEntropy_one, stabilizerRenyiEntropy_one]
      have hfiber : ∀ q : (Fin m → Bool) × (Fin m → Bool),
          (- ∑ p : I, pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2) *
              Real.logb 2 (pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2))) ≤
          (- ∑ p : I, pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) *
              Real.logb 2 (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2))) +
          (∑ p : I, pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) * Real.logb 2 N := by
        intro q
        let T := ∑ p : I, pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)
        have hTφ : ∑ p : I, pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2) = T :=
          hsum_eq q.1 q.2
        have hTnn : 0 ≤ T := Finset.sum_nonneg fun _ _ => pauliProb_nonneg _ _ _
        by_cases hT0 : T = 0
        · have hψ0 : ∀ p : I, pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) = 0 :=
            fun p => (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => pauliProb_nonneg _ _ _).mp
              hT0 p (Finset.mem_univ p)
          have hφ0 : ∀ p : I, pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2) = 0 :=
            fun p => (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => pauliProb_nonneg _ _ _).mp
              (hTφ.trans hT0) p (Finset.mem_univ p)
          simp [hψ0, hφ0]
        · have hTpos : 0 < T := lt_of_le_of_ne hTnn (Ne.symm hT0)
          have hlow : -T * Real.logb 2 T ≤
              - ∑ p : I, pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) *
                Real.logb 2 (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) := by
            have hle_sum : (∑ p : I, pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) *
                  Real.logb 2 (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2))) ≤
                T * Real.logb 2 T := by
              calc ∑ p : I, pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) *
                      Real.logb 2 (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2))
                  ≤ ∑ p : I, pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) *
                      Real.logb 2 T := by
                    refine Finset.sum_le_sum fun p _ => ?_
                    by_cases hp : pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) = 0
                    · simp [hp]
                    · have hppos : 0 < pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) :=
                        lt_of_le_of_ne (pauliProb_nonneg _ _ _) (Ne.symm hp)
                      have hple : pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) ≤ T :=
                        Finset.single_le_sum
                          (f := fun r : I => pauliProb ψ (Fin.append r.1 q.1) (Fin.append r.2 q.2))
                          (fun _ _ => pauliProb_nonneg _ _ _) (Finset.mem_univ p)
                      exact mul_le_mul_of_nonneg_left
                        (Real.logb_le_logb_of_le (by norm_num) hppos hple) (le_of_lt hppos)
                _ = T * Real.logb 2 T := by rw [← Finset.sum_mul]
            linarith
          have hgibbs : ∀ p : I,
              -(pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2) *
                Real.log (pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2))) ≤
              -(pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2) * Real.log (T / N)) +
                T / N - pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2) := by
            intro p
            let x := pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2)
            by_cases hx : x = 0
            · change -(x * Real.log x) ≤ -(x * Real.log (T / N)) + T / N - x
              rw [hx]
              simp only [Real.log_zero, mul_zero, neg_zero, zero_mul, zero_add, sub_zero]
              positivity
            · have hxpos : 0 < x := lt_of_le_of_ne (pauliProb_nonneg _ _ _) (Ne.symm hx)
              have hlog_le := Real.log_le_sub_one_of_pos (div_pos (div_pos hTpos hNpos) hxpos)
              rw [Real.log_div (ne_of_gt (div_pos hTpos hNpos)) (ne_of_gt hxpos)] at hlog_le
              have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hxpos)
              have hsimp : x * ((T / N) / x - 1) = T / N - x := by
                field_simp [ne_of_gt hxpos]
              rw [hsimp] at hmul
              change -(x * Real.log x) ≤ -(x * Real.log (T / N)) + T / N - x
              linarith
          have hsum_gibbs :
              (- ∑ p : I, pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2) *
                  Real.log (pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2))) ≤
              -T * Real.log (T / N) := by
            have h1 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hgibbs p
            simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hTφ, hcardI,
              mul_div_cancel₀ _ (ne_of_gt hNpos)] at h1
            linarith
          have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hup : (- ∑ p : I, pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2) *
                Real.logb 2 (pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2))) ≤
              -T * Real.logb 2 T + T * Real.logb 2 N := by
            have hdiv := div_le_div_of_nonneg_right hsum_gibbs (le_of_lt hlog2pos)
            simp only [Real.logb, mul_div_assoc, neg_div, Finset.sum_div] at hdiv ⊢
            rw [Real.log_div (ne_of_gt hTpos) (ne_of_gt hNpos), sub_div] at hdiv
            linarith
          linarith
      have hdecomp_ent : ∀ χ : PureState (n + m),
          (- ∑ a : Fin (n + m) → Bool, ∑ b : Fin (n + m) → Bool,
              pauliProb χ a b * Real.logb 2 (pauliProb χ a b)) =
          ∑ q : (Fin m → Bool) × (Fin m → Bool),
            (- ∑ p : I, pauliProb χ (Fin.append p.1 q.1) (Fin.append p.2 q.2) *
                Real.logb 2 (pauliProb χ (Fin.append p.1 q.1) (Fin.append p.2 q.2))) := by
        intro χ
        rw [Finset.sum_neg_distrib]
        congr 1
        rw [← Fintype.sum_prod_type',
          Fintype.sum_equiv e _
            (fun r => pauliProb χ (Fin.append r.1.1 r.2.1) (Fin.append r.1.2 r.2.2) *
              Real.logb 2 (pauliProb χ (Fin.append r.1.1 r.2.1) (Fin.append r.1.2 r.2.2)))
            (fun r => by simp only [e, Equiv.coe_fn_mk, append_fstBits_sndBits]),
          Fintype.sum_prod_type, Finset.sum_comm]
      have hsum_all := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) => hfiber q
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hdecomp_ent φ, ← hdecomp_ent ψ] at hsum_all
      have hsum1 : (∑ q : (Fin m → Bool) × (Fin m → Bool),
          ∑ p : I, pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) = 1 := by
        rw [Finset.sum_comm, ← Fintype.sum_prod_type']
        rw [← Fintype.sum_equiv e
          (fun r => pauliProb ψ r.1 r.2)
          (fun s => pauliProb ψ (Fin.append s.1.1 s.2.1) (Fin.append s.1.2 s.2.2))
          (fun r => by simp only [e, Equiv.coe_fn_mk, append_fstBits_sndBits])]
        rw [Fintype.sum_prod_type]; exact sum_pauliProb_eq_one ψ
      rw [hsum1, one_mul, hlogN] at hsum_all
      change ((- ∑ a, ∑ b, pauliProb φ a b * Real.logb 2 (pauliProb φ a b)) - ((n + m : ℕ) : ℝ)) -
        ((- ∑ a, ∑ b, pauliProb ψ a b * Real.logb 2 (pauliProb ψ a b)) - ((n + m : ℕ) : ℝ)) ≤
        2 * (n : ℝ)
      linarith
    · have hαpos : 0 < α := lt_of_le_of_ne hα (Ne.symm h0)
      rw [stabilizerRenyiEntropy_eq_of_ne h0 h1, stabilizerRenyiEntropy_eq_of_ne h0 h1]
      have hdecomp_rpow : ∀ χ : PureState (n + m),
          (∑ a : Fin (n + m) → Bool, ∑ b : Fin (n + m) → Bool, (pauliProb χ a b) ^ α) =
          ∑ q : (Fin m → Bool) × (Fin m → Bool),
            ∑ p : I, (pauliProb χ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ α := by
        intro χ
        rw [← Fintype.sum_prod_type',
          Fintype.sum_equiv e _
            (fun r => (pauliProb χ (Fin.append r.1.1 r.2.1) (Fin.append r.1.2 r.2.2)) ^ α)
            (fun r => by simp only [e, Equiv.coe_fn_mk, append_fstBits_sndBits]),
          Fintype.sum_prod_type, Finset.sum_comm]
      have hw_sum : (∑ _p : I, N⁻¹) = 1 := by
        simp [hcardI, mul_inv_cancel₀ (ne_of_gt hNpos)]
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · have hfiber : ∀ q : (Fin m → Bool) × (Fin m → Bool),
            (∑ p : I, (pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ α) ≤
            N ^ (1 - α) * ∑ p : I, (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ α := by
          intro q
          let T := ∑ p : I, pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)
          have hTφ : ∑ p : I, pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2) = T :=
            hsum_eq q.1 q.2
          have hTnn : 0 ≤ T := Finset.sum_nonneg fun _ _ => pauliProb_nonneg _ _ _
          by_cases hT0 : T = 0
          · have hφ0 : ∀ p : I, pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2) = 0 :=
              fun p => (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => pauliProb_nonneg _ _ _).mp
                (hTφ.trans hT0) p (Finset.mem_univ p)
            simp only [hφ0, Real.zero_rpow (ne_of_gt hαpos), Finset.sum_const_zero]
            exact mul_nonneg (Real.rpow_nonneg (le_of_lt hNpos) _)
              (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (pauliProb_nonneg _ _ _) _)
          · have hTpos : 0 < T := lt_of_le_of_ne hTnn (Ne.symm hT0)
            have hlow : T ^ α ≤
                ∑ p : I, (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ α := by
              calc T ^ α = T ^ (α - 1) * T := (rpow_sub_one_mul_self' hTpos).symm
                _ = ∑ p : I, T ^ (α - 1) *
                      pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) := by
                    rw [Finset.mul_sum]
                _ ≤ ∑ p : I, (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ α := by
                    refine Finset.sum_le_sum fun p _ => ?_
                    by_cases hp : pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) = 0
                    · rw [hp, mul_zero, Real.zero_rpow (ne_of_gt hαpos)]
                    · have hppos : 0 < pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) :=
                        lt_of_le_of_ne (pauliProb_nonneg _ _ _) (Ne.symm hp)
                      have hple : pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) ≤ T :=
                        Finset.single_le_sum
                          (f := fun r : I => pauliProb ψ (Fin.append r.1 q.1) (Fin.append r.2 q.2))
                          (fun _ _ => pauliProb_nonneg _ _ _) (Finset.mem_univ p)
                      have hpow : T ^ (α - 1) ≤
                          (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ (α - 1) := by
                        rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (le_of_lt hTpos),
                          Real.rpow_neg (le_of_lt hppos)]
                        exact (inv_le_inv₀ (Real.rpow_pos_of_pos hTpos _)
                          (Real.rpow_pos_of_pos hppos _)).mpr
                          (Real.rpow_le_rpow (le_of_lt hppos) hple (by linarith))
                      calc T ^ (α - 1) * pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)
                          ≤ (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ (α - 1) *
                              pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) :=
                            mul_le_mul_of_nonneg_right hpow (le_of_lt hppos)
                        _ = (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ α :=
                            rpow_sub_one_mul_self' hppos
            have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
              (fun _ : I => N⁻¹)
              (fun p : I => (pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ α)
              (fun _ _ => by positivity) hw_sum
              (fun _ _ => Real.rpow_nonneg (pauliProb_nonneg _ _ _) _)
              (show (1 : ℝ) ≤ 1 / α by rw [one_le_div hαpos]; linarith)
            simp_rw [← Real.rpow_mul (pauliProb_nonneg _ _ _), mul_one_div_cancel (ne_of_gt hαpos),
              Real.rpow_one, ← Finset.mul_sum, hTφ] at hjensen
            have hup : (∑ p : I, (pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ α) ≤
                N ^ (1 - α) * T ^ α := by
              have hpowα := Real.rpow_le_rpow
                (Real.rpow_nonneg (mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (pauliProb_nonneg _ _ _) _)) _)
                hjensen (le_of_lt hαpos)
              rw [← Real.rpow_mul (mul_nonneg (by positivity)
                    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (pauliProb_nonneg _ _ _) _)),
                  one_div_mul_cancel (ne_of_gt hαpos), Real.rpow_one,
                  Real.mul_rpow (by positivity) (le_of_lt hTpos),
                  Real.inv_rpow (le_of_lt hNpos)] at hpowα
              have hmulN := mul_le_mul_of_nonneg_left hpowα (le_of_lt hNpos)
              rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hNpos), one_mul, ← mul_assoc] at hmulN
              have hNpow : N * (N ^ α)⁻¹ = N ^ (1 - α) := by
                rw [Real.rpow_sub hNpos, Real.rpow_one, div_eq_mul_inv]
              rwa [hNpow] at hmulN
            exact hup.trans (mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg (le_of_lt hNpos) _))
        have hsum_le : (∑ a, ∑ b, (pauliProb φ a b) ^ α) ≤
            N ^ (1 - α) * (∑ a, ∑ b, (pauliProb ψ a b) ^ α) := by
          rw [hdecomp_rpow φ, hdecomp_rpow ψ, Finset.mul_sum]
          exact Finset.sum_le_sum fun q _ => hfiber q
        have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (sum_pauliProb_rpow_pos α φ) hsum_le
        rw [Real.logb_mul (ne_of_gt (Real.rpow_pos_of_pos hNpos _))
          (ne_of_gt (sum_pauliProb_rpow_pos α ψ)),
          Real.logb_rpow_eq_mul_logb_of_pos hNpos, hlogN] at hlog
        have hpos1 : 0 < 1 - α := by linarith
        have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 1 / (1 - α) by positivity)
        rw [mul_add, ← mul_assoc, one_div_mul_cancel (ne_of_gt hpos1), one_mul] at hmul
        change (1 / (1 - α) * Real.logb 2 (∑ a, ∑ b, (pauliProb φ a b) ^ α) - ((n + m : ℕ) : ℝ)) -
          (1 / (1 - α) * Real.logb 2 (∑ a, ∑ b, (pauliProb ψ a b) ^ α) - ((n + m : ℕ) : ℝ)) ≤
          2 * (n : ℝ)
        linarith
      · have hfiber : ∀ q : (Fin m → Bool) × (Fin m → Bool),
            N ^ (1 - α) * ∑ p : I, (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ α ≤
            ∑ p : I, (pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ α := by
          intro q
          let T := ∑ p : I, pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)
          have hTφ : ∑ p : I, pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2) = T :=
            hsum_eq q.1 q.2
          have hTnn : 0 ≤ T := Finset.sum_nonneg fun _ _ => pauliProb_nonneg _ _ _
          by_cases hT0 : T = 0
          · have hψ0 : ∀ p : I, pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) = 0 :=
              fun p => (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => pauliProb_nonneg _ _ _).mp
                hT0 p (Finset.mem_univ p)
            simp only [hψ0, Real.zero_rpow (ne_of_gt hαpos), Finset.sum_const_zero, mul_zero]
            exact Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (pauliProb_nonneg _ _ _) _
          · have hTpos : 0 < T := lt_of_le_of_ne hTnn (Ne.symm hT0)
            have hup : (∑ p : I, (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ α) ≤
                T ^ α := by
              calc ∑ p : I, (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ α
                  ≤ ∑ p : I, T ^ (α - 1) *
                      pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) := by
                    refine Finset.sum_le_sum fun p _ => ?_
                    by_cases hp : pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) = 0
                    · rw [hp, mul_zero, Real.zero_rpow (ne_of_gt hαpos)]
                    · have hppos : 0 < pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) :=
                        lt_of_le_of_ne (pauliProb_nonneg _ _ _) (Ne.symm hp)
                      have hple : pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) ≤ T :=
                        Finset.single_le_sum
                          (f := fun r : I => pauliProb ψ (Fin.append r.1 q.1) (Fin.append r.2 q.2))
                          (fun _ _ => pauliProb_nonneg _ _ _) (Finset.mem_univ p)
                      have hpow := Real.rpow_le_rpow (le_of_lt hppos) hple (by linarith : 0 ≤ α - 1)
                      calc (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ α
                          = (pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2)) ^ (α - 1) *
                              pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) :=
                            (rpow_sub_one_mul_self' hppos).symm
                        _ ≤ T ^ (α - 1) *
                              pauliProb ψ (Fin.append p.1 q.1) (Fin.append p.2 q.2) :=
                            mul_le_mul_of_nonneg_right hpow (le_of_lt hppos)
                _ = T ^ (α - 1) * T := by rw [← Finset.mul_sum]
                _ = T ^ α := rpow_sub_one_mul_self' hTpos
            have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
              (fun _ : I => N⁻¹)
              (fun p : I => pauliProb φ (Fin.append p.1 q.1) (Fin.append p.2 q.2))
              (fun _ _ => by positivity) hw_sum (fun _ _ => pauliProb_nonneg _ _ _) (le_of_lt hgt)
            simp_rw [← Finset.mul_sum, hTφ] at hjensen
            rw [Real.mul_rpow (by positivity) (le_of_lt hTpos),
              Real.inv_rpow (le_of_lt hNpos)] at hjensen
            have hmulN := mul_le_mul_of_nonneg_left hjensen (le_of_lt hNpos)
            rw [← mul_assoc N (N ^ α)⁻¹, ← mul_assoc N N⁻¹, mul_inv_cancel₀ (ne_of_gt hNpos),
              one_mul] at hmulN
            have hNpow : N * (N ^ α)⁻¹ = N ^ (1 - α) := by
              rw [Real.rpow_sub hNpos, Real.rpow_one, div_eq_mul_inv]
            rw [hNpow] at hmulN
            exact (mul_le_mul_of_nonneg_left hup (Real.rpow_nonneg (le_of_lt hNpos) _)).trans hmulN
        have hsum_ge : N ^ (1 - α) * (∑ a, ∑ b, (pauliProb ψ a b) ^ α) ≤
            (∑ a, ∑ b, (pauliProb φ a b) ^ α) := by
          rw [hdecomp_rpow φ, hdecomp_rpow ψ, Finset.mul_sum]
          exact Finset.sum_le_sum fun q _ => hfiber q
        have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (mul_pos (Real.rpow_pos_of_pos hNpos _) (sum_pauliProb_rpow_pos α ψ)) hsum_ge
        rw [Real.logb_mul (ne_of_gt (Real.rpow_pos_of_pos hNpos _))
          (ne_of_gt (sum_pauliProb_rpow_pos α ψ)),
          Real.logb_rpow_eq_mul_logb_of_pos hNpos, hlogN] at hlog
        have hneg1 : 1 - α < 0 := by linarith
        have hmul := mul_le_mul_of_nonpos_left hlog (show 1 / (1 - α) ≤ 0 by
          rw [one_div]; exact inv_nonpos.mpr (le_of_lt hneg1))
        rw [mul_add, ← mul_assoc, one_div_mul_cancel (ne_of_lt hneg1), one_mul] at hmul
        change (1 / (1 - α) * Real.logb 2 (∑ a, ∑ b, (pauliProb φ a b) ^ α) - ((n + m : ℕ) : ℝ)) -
          (1 / (1 - α) * Real.logb 2 (∑ a, ∑ b, (pauliProb ψ a b) ^ α) - ((n + m : ℕ) : ℝ)) ≤
          2 * (n : ℝ)
        linarith

/-! ### Single-qubit phase-gate Pauli action and the `√T` boost example (`main.tex:519-530`) -/

private theorem sum_fin1_bool' {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    (∑ z : Fin 1 → Bool, f z) = f (fun _ => false) + f (fun _ => true) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b)) (fun z => by
    congr 1; funext i; rw [Fin.eq_zero i]; rfl), Fintype.sum_bool, add_comm]

private theorem hermPauli_fin1_apply' (a b y x : Fin 1 → Bool) :
    hermPauli a b y x =
      if x 0 = (y 0 ^^ a 0) then
        Complex.I ^ (if a 0 && b 0 then 1 else 0) * (signVal (b 0 && x 0) : ℂ)
      else 0 := by
  rw [hermPauli_apply]
  have hiff : (x = y + a) ↔ x 0 = (y 0 ^^ a 0) :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i]; exact h⟩
  have hcnt : bitOverlapCount a b = if a 0 && b 0 then 1 else 0 := by
    rw [bitOverlapCount_eq_card, Finset.card_filter, Fin.sum_univ_one]
  have hdot : b ⬝ᵥ x = (b 0 && x 0) := by
    simp [dotProduct, bool_mul_eq4]
  rw [if_congr hiff rfl rfl, hcnt, hdot]

/-- Exact Pauli conjugation under a single-qubit diagonal phase gate
`phaseGate θ = diag(1, e^{i θ})`. -/
theorem pauliExpect_actGate_phaseGate (θ : ℝ) (ψ : PureState 1) :
    pauliExpect (actGate (phaseGate θ) ψ) (fun _ => false) (fun _ => true) =
      pauliExpect ψ (fun _ => false) (fun _ => true) ∧
    pauliExpect (actGate (phaseGate θ) ψ) (fun _ => true) (fun _ => false) =
      Real.cos θ * pauliExpect ψ (fun _ => true) (fun _ => false) -
        Real.sin θ * pauliExpect ψ (fun _ => true) (fun _ => true) ∧
    pauliExpect (actGate (phaseGate θ) ψ) (fun _ => true) (fun _ => true) =
      Real.sin θ * pauliExpect ψ (fun _ => true) (fun _ => false) +
        Real.cos θ * pauliExpect ψ (fun _ => true) (fun _ => true) := by
  have hexp1 : Complex.exp (Complex.I * θ) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hexp2 : Complex.exp (-(Complex.I * θ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    rw [show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hPh : ∀ u v : Fin 1 → Bool,
      (phaseGate θ).1ᴴ u v =
        if v 0 = u 0 then (if u 0 then Complex.exp (-(Complex.I * θ)) else 1) else 0 := by
    intro u v
    rw [conjTranspose_apply, phaseGate_apply]
    split_ifs with h1 h2
    · rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul]
    · simp
    · simp
  have hconjZ : (phaseGate θ).1ᴴ * hermPauli (fun _ => false) (fun _ => true) * (phaseGate θ).1 =
      hermPauli (fun _ => false) (fun _ => true) := by
    ext y x
    have hnorm : Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    simp only [Matrix.mul_apply, sum_fin1_bool', hPh, phaseGate_apply, hermPauli_fin1_apply']
    cases hy : y 0 <;> cases hx : x 0 <;> simp [hnorm]
  have hconjX : (phaseGate θ).1ᴴ * hermPauli (fun _ => true) (fun _ => false) * (phaseGate θ).1 =
      (Real.cos θ : ℂ) • hermPauli (fun _ => true) (fun _ => false) -
        (Real.sin θ : ℂ) • hermPauli (fun _ => true) (fun _ => true) := by
    ext y x
    simp only [Matrix.mul_apply, sum_fin1_bool', hPh, phaseGate_apply, hermPauli_fin1_apply',
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    cases hy : y 0 <;> cases hx : x 0 <;> simp [hexp1, hexp2] <;> ring
  have hconjY : (phaseGate θ).1ᴴ * hermPauli (fun _ => true) (fun _ => true) * (phaseGate θ).1 =
      (Real.sin θ : ℂ) • hermPauli (fun _ => true) (fun _ => false) +
        (Real.cos θ : ℂ) • hermPauli (fun _ => true) (fun _ => true) := by
    ext y x
    simp only [Matrix.mul_apply, sum_fin1_bool', hPh, phaseGate_apply, hermPauli_fin1_apply',
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    cases hy : y 0 <;> cases hx : x 0 <;>
      simp [hexp1, hexp2] <;> ring_nf <;> simp [Complex.I_sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [pauliExpect_actGate, hconjZ, pauliExpect_eq_re_trace]
  · rw [pauliExpect_actGate, hconjX, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      trace_pureState_mul_hermPauli_eq_ofReal, trace_pureState_mul_hermPauli_eq_ofReal]
    norm_cast
  · rw [pauliExpect_actGate, hconjY, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      trace_pureState_mul_hermPauli_eq_ofReal, trace_pureState_mul_hermPauli_eq_ofReal]
    norm_cast

theorem pauliExpect_plusState :
    pauliExpect plusState (fun _ => false) (fun _ => true) = 0 ∧
    pauliExpect plusState (fun _ => true) (fun _ => false) = 1 ∧
    pauliExpect plusState (fun _ => true) (fun _ => true) = 0 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by norm_num)
  have hne_tf : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) :=
    fun h => by simpa using congrFun h 0
  have hvec : ∀ y : Fin 1 → Bool,
      plusState.vec.ofLp y = ((Real.sqrt 2 : ℂ)⁻¹) := by
    intro y
    rw [plusState_eq_actGate, actGate_vec, zeroState_vec, unitaryEquiv_apply, mulVec, dotProduct,
      sum_fin1_bool']
    simp [ket_apply, Gate.hadamard_apply, hne_tf]
  have hcompute : ∀ a b : Fin 1 → Bool,
      pauliExpect plusState a b =
        ((∑ y : Fin 1 → Bool, ∑ x : Fin 1 → Bool,
            ((Real.sqrt 2 : ℂ)⁻¹) * (hermPauli a b y x * ((Real.sqrt 2 : ℂ)⁻¹)))).re := by
    intro a b
    rw [pauliExpect_eq_re_trace, trace_pureState_mul_eq_inner]
    simp only [dotProduct, mulVec, Pi.star_apply, hvec, Complex.star_def, map_inv₀,
      Complex.conj_ofReal, Finset.mul_sum]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcompute, sum_fin1_bool', sum_fin1_bool', sum_fin1_bool']
    simp only [hermPauli_fin1_apply', Bool.and_false, Bool.and_true, Bool.false_xor, Bool.true_xor,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, signVal_false, signVal_true,
      Complex.ofReal_one, Complex.ofReal_neg, pow_zero]
    ring_nf; simp
  · rw [hcompute, sum_fin1_bool', sum_fin1_bool', sum_fin1_bool']
    simp only [hermPauli_fin1_apply', Bool.and_false, Bool.and_true, Bool.false_xor, Bool.true_xor,
      Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      signVal_false, Complex.ofReal_one, pow_zero, zero_mul, mul_zero, add_zero, zero_add, one_mul]
    have hval : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) +
        ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 := by
      have : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← sq, h2]
      rw [this]; norm_num
    rw [hval, Complex.one_re]
  · rw [hcompute, sum_fin1_bool', sum_fin1_bool', sum_fin1_bool']
    simp only [hermPauli_fin1_apply', Bool.and_false, Bool.and_true, Bool.false_xor, Bool.true_xor,
      Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      signVal_false, signVal_true, Complex.ofReal_one, Complex.ofReal_neg, pow_one]
    ring_nf; simp

theorem pauliMoment_two_equatorialState (θ : ℝ) :
    pauliMoment 2 (equatorialState θ) = (7 + Real.cos (4 * θ)) / 8 := by
  rw [pauliMoment_two_eq, sum_fin1_bool', sum_fin1_bool', sum_fin1_bool']
  have hI : pauliExpect (equatorialState θ) (fun _ => false) (fun _ => false) = 1 :=
    pauliExpect_zero_zero _
  have hP := pauliExpect_actGate_phaseGate θ plusState
  have hplus := pauliExpect_plusState
  rw [← equatorialState_eq_actGate] at hP
  simp only [hplus.1, hplus.2.1, hplus.2.2, mul_one, mul_zero, sub_zero, add_zero] at hP
  rw [hI, hP.1, hP.2.1, hP.2.2]
  have htrig : Real.cos θ ^ 4 + Real.sin θ ^ 4 = (3 + Real.cos (4 * θ)) / 4 := by
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 : Real.cos (4 * θ) = 2 * (Real.cos (2 * θ)) ^ 2 - 1 := by
      rw [show 4 * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    have h3 : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
    nlinarith [sq_nonneg (Real.cos θ ^ 2 + Real.sin θ ^ 2)]
  norm_num; linarith

/-- Exact closed form `M_2(|φ_θ⟩) = 3 - log_2(7 + cos(4θ))` for every single-qubit equatorial
state `|φ_θ⟩ = (|0⟩ + e^{i θ}|1⟩)/√2`. -/
theorem stabilizerRenyiEntropy_two_equatorialState (θ : ℝ) :
    stabilizerRenyiEntropy 2 (equatorialState θ) = 3 - Real.logb 2 (7 + Real.cos (4 * θ)) := by
  rw [stabilizerRenyiEntropy_two_eq, pauliMoment_two_equatorialState]
  have hpos : 0 < 7 + Real.cos (4 * θ) := by linarith [Real.neg_one_le_cos (4 * θ)]
  rw [Real.logb_div (ne_of_gt hpos) (by norm_num),
    show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, logb_two_two', mul_one]
  norm_num

/-- Exact value `M_2(T |+⟩) = 2 - log_2 3` (lower bound in Theorem `thm:amor_magic_T`,
`main.tex:598`). -/
theorem stabilizerRenyiEntropy_two_phaseT_plusState :
    stabilizerRenyiEntropy 2 (actGate Gate.phaseT plusState) = 2 - Real.logb 2 3 := by
  have heq : actGate Gate.phaseT plusState = equatorialState (Real.pi / 4) := by
    rw [equatorialState_eq_actGate, phaseGate_pi_div_four]
  rw [heq, stabilizerRenyiEntropy_two_equatorialState,
    show 4 * (Real.pi / 4) = Real.pi by ring, Real.cos_pi,
    show (7 + (-1 : ℝ)) = 2 * 3 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
    logb_two_two']
  ring

/-- Exact value `M_2(√T |+⟩) = 3 - log_2 7` (`main.tex:521`). -/
theorem stabilizerRenyiEntropy_two_sqrtT_plusState :
    stabilizerRenyiEntropy 2 (actGate sqrtTGate plusState) = 3 - Real.logb 2 7 := by
  have heq : actGate sqrtTGate plusState = equatorialState (Real.pi / 8) := by
    rw [equatorialState_eq_actGate, sqrtTGate_eq_phaseGate]
  rw [heq, stabilizerRenyiEntropy_two_equatorialState,
    show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.cos_pi_div_two, add_zero]

/-- Exhaustion over all single-qubit pure stabilizer states (`main.tex:521`):
`max_{|φ⟩ ∈ Stab_1} M_2(√T |φ⟩) = M_2(√T |+⟩) = 3 - log_2 7`. -/
theorem stabilizerRenyiEntropy_two_sqrtT_le_of_isStabilizerState {φ : PureState 1}
    (hφ : IsStabilizerState φ) :
    stabilizerRenyiEntropy 2 (actGate sqrtTGate φ) ≤
      stabilizerRenyiEntropy 2 (actGate sqrtTGate plusState) := by
  rw [stabilizerRenyiEntropy_two_sqrtT_plusState, stabilizerRenyiEntropy_two_eq,
    sqrtTGate_eq_phaseGate]
  have hIφ : pauliExpect φ (fun _ => false) (fun _ => false) = 1 := pauliExpect_zero_zero φ
  have hsum := sum_sq_pauliExpect φ
  rw [sum_fin1_bool', sum_fin1_bool', sum_fin1_bool', hIφ] at hsum
  set x := pauliExpect φ (fun _ => true) (fun _ => false)
  set y := pauliExpect φ (fun _ => true) (fun _ => true)
  set z := pauliExpect φ (fun _ => false) (fun _ => true)
  have hx : x = -1 ∨ x = 0 ∨ x = 1 :=
    pauliExpect_mem_of_isStabilizerState hφ (fun _ => true) (fun _ => false)
  have hy : y = -1 ∨ y = 0 ∨ y = 1 :=
    pauliExpect_mem_of_isStabilizerState hφ (fun _ => true) (fun _ => true)
  have hz : z = -1 ∨ z = 0 ∨ z = 1 :=
    pauliExpect_mem_of_isStabilizerState hφ (fun _ => false) (fun _ => true)
  have hP := pauliExpect_actGate_phaseGate (Real.pi / 8) φ
  have hIact : pauliExpect (actGate (phaseGate (Real.pi / 8)) φ)
      (fun _ => false) (fun _ => false) = 1 := pauliExpect_zero_zero _
  have hmom : pauliMoment 2 (actGate (phaseGate (Real.pi / 8)) φ) =
      (1 + z ^ 4 + (Real.cos (Real.pi / 8) * x - Real.sin (Real.pi / 8) * y) ^ 4 +
        (Real.sin (Real.pi / 8) * x + Real.cos (Real.pi / 8) * y) ^ 4) / 2 := by
    rw [pauliMoment_two_eq, sum_fin1_bool', sum_fin1_bool', sum_fin1_bool',
      hIact, hP.1, hP.2.1, hP.2.2]
    norm_num; ring
  have htrig : Real.cos (Real.pi / 8) ^ 4 + Real.sin (Real.pi / 8) ^ 4 = 3 / 4 := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / 8)
    have h2 : Real.cos (4 * (Real.pi / 8)) = 2 * (Real.cos (2 * (Real.pi / 8))) ^ 2 - 1 := by
      rw [show 4 * (Real.pi / 8) = 2 * (2 * (Real.pi / 8)) by ring, Real.cos_two_mul]
    have h3 : Real.cos (2 * (Real.pi / 8)) = 2 * (Real.cos (Real.pi / 8)) ^ 2 - 1 :=
      Real.cos_two_mul _
    rw [show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.cos_pi_div_two] at h2
    nlinarith [sq_nonneg (Real.cos (Real.pi / 8) ^ 2 + Real.sin (Real.pi / 8) ^ 2)]
  have hge : (7 / 8 : ℝ) ≤ pauliMoment 2 (actGate (phaseGate (Real.pi / 8)) φ) := by
    rw [hmom]
    set c := Real.cos (Real.pi / 8)
    set s := Real.sin (Real.pi / 8)
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
      rcases hz with hz | hz | hz <;>
      rw [hx, hy, hz] at hsum ⊢ <;>
      norm_num at hsum <;>
      (ring_nf; linarith)
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 7 / 8) hge
  rw [Real.logb_div (by norm_num) (by norm_num),
    show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, logb_two_two', mul_one] at hlog
  norm_num at hlog; linarith

/-- **Nonstabilizerness boost for `√T`** (`main.tex:523-530`): for the magic state
`|ψ⟩ = (|0⟩ + e^{i π / 10} |1⟩)/√2 = equatorialState (π / 10)`, we have the exact formulas
`M_2(|ψ⟩) = 3 - log_2(7 + cos(2π/5))`, `M_2(√T |ψ⟩) = 3 - log_2(7 + cos(9π/10))`, and the strict
boost `M_2(√T |ψ⟩) - M_2(|ψ⟩) > 3 - log_2 7 = max_{|φ⟩ ∈ Stab_1} M_2(√T |φ⟩)`. -/
theorem stabilizerRenyiEntropy_two_sqrtT_magic_boost :
    let ψ := equatorialState (Real.pi / 10)
    stabilizerRenyiEntropy 2 ψ = 3 - Real.logb 2 (7 + Real.cos (2 * Real.pi / 5)) ∧
    stabilizerRenyiEntropy 2 (actGate sqrtTGate ψ) =
      3 - Real.logb 2 (7 + Real.cos (9 * Real.pi / 10)) ∧
    3 - Real.logb 2 7 <
      stabilizerRenyiEntropy 2 (actGate sqrtTGate ψ) - stabilizerRenyiEntropy 2 ψ := by
  intro ψ
  have hact : actGate sqrtTGate ψ = equatorialState (9 * Real.pi / 40) := by
    rw [show ψ = equatorialState (Real.pi / 10) from rfl, equatorialState_eq_actGate,
      equatorialState_eq_actGate, sqrtTGate_eq_phaseGate, ← actGate_mul]
    congr 1
    apply Subtype.ext; ext y x
    simp only [Submonoid.coe_mul, Matrix.mul_apply, sum_fin1_bool', phaseGate_apply]
    cases hy : y 0 <;> cases hx : x 0 <;> simp [← Complex.exp_add]
    congr 1; ring
  have h1 : stabilizerRenyiEntropy 2 ψ = 3 - Real.logb 2 (7 + Real.cos (2 * Real.pi / 5)) := by
    rw [show ψ = equatorialState (Real.pi / 10) from rfl,
      stabilizerRenyiEntropy_two_equatorialState,
      show 4 * (Real.pi / 10) = 2 * Real.pi / 5 by ring]
  have h2 : stabilizerRenyiEntropy 2 (actGate sqrtTGate ψ) =
      3 - Real.logb 2 (7 + Real.cos (9 * Real.pi / 10)) := by
    rw [hact, stabilizerRenyiEntropy_two_equatorialState,
      show 4 * (9 * Real.pi / 40) = 9 * Real.pi / 10 by ring]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  have hcos1_pos : 0 < Real.cos (2 * Real.pi / 5) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos2_eq : Real.cos (9 * Real.pi / 10) = -Real.cos (Real.pi / 10) := by
    rw [show 9 * Real.pi / 10 = Real.pi - Real.pi / 10 by ring, Real.cos_pi_sub]
  have hcos2_bound : 9 / 10 < Real.cos (Real.pi / 10) := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi0 : 0 < Real.pi := Real.pi_pos
    have hsq : (Real.pi / 10) ^ 2 < 4 / 25 := by nlinarith
    have hlb := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 10)
    linarith
  have hposA : 0 < 7 + Real.cos (9 * Real.pi / 10) := by
    linarith [Real.neg_one_le_cos (9 * Real.pi / 10)]
  have hposB : 0 < 7 + Real.cos (2 * Real.pi / 5) := by linarith
  have hineq : 8 * (7 + Real.cos (9 * Real.pi / 10)) < 7 * (7 + Real.cos (2 * Real.pi / 5)) := by
    rw [hcos2_eq]; linarith
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (mul_pos (by norm_num) hposA) hineq
  rw [Real.logb_mul (by norm_num) (ne_of_gt hposA),
    Real.logb_mul (by norm_num) (ne_of_gt hposB),
    show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, logb_two_two', mul_one] at hlog
  norm_num at hlog; linarith

end Papers.arxiv_2409_06659
