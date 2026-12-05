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

public import Papers.arxiv_2409_06659.AmortizedMagic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four-Copy Pauli PSD Theory and `M_2^A(T) = 2 - log_2 3` (Appendix C)

Formalizes Appendix C of `arXiv:2409.06659`:
* General `k`-qubit 4-copy signed Pauli positive semidefiniteness
  (`matPow4_pauli_sign_posSemidef`), proved by an explicit rank-1 sum-of-squares factorization.
* Lemma `lem:P4>=0` (`main.tex:940-946`): positive semidefiniteness of `∑_{P ∈ P_1} P^{⊗ 4}` and
  `∑_{P ∈ P_1} (-1)^{δ_{P ∈ {X, Y}}} P^{⊗ 4}`.
* Lemma `lem:IZgeXY` (`main.tex:963-972`): both the expanded Pauli 4th-moment inequality and the
  equivalent matrix form `R_2(ρ + (Z ⊗ I) ρ (Z ⊗ I)) ≥ R_2(ρ - (Z ⊗ I) ρ (Z ⊗ I))`.
* Theorem `thm:amor_magic_T` (`main.tex:597-599, 992-1053`): `M_2^A(T) = 2 - log_2 3`.

## Main results

* `Papers.arxiv_2409_06659.matPow4_pauli_sign_posSemidef`: general `k`-qubit PSD theorem.
* `Papers.arxiv_2409_06659.lem_P4_posSemidef_plus` and
  `Papers.arxiv_2409_06659.lem_P4_posSemidef_signed`: Lemma `lem:P4>=0`.
* `Papers.arxiv_2409_06659.lem_IZgeXY` and
  `Papers.arxiv_2409_06659.lem_IZgeXY_matrix_form`: Lemma `lem:IZgeXY`.
* `Papers.arxiv_2409_06659.thm_amor_magic_T`: `amortizedSRE 2 Gate.phaseT = 2 - Real.logb 2 3`.
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators ComplexConjugate ComplexOrder

private theorem bool_zero_eq5 : (0 : Bool) = false := rfl
private theorem bool_add_eq5 (a b : Bool) : a + b = (a ^^ b) := rfl
private theorem bool_mul_eq5 (a b : Bool) : a * b = (a && b) := rfl

/-! ### Four-copy tensor powers and general `k`-qubit Pauli PSD identity -/

/-- The 4-fold tensor power `A^{⊗ 4}` of a `k`-qubit operator `A`, indexed by
`Fin 4 → (Fin k → Bool)`. -/
def matPow4 {k : ℕ} (A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    Matrix (Fin 4 → Fin k → Bool) (Fin 4 → Fin k → Bool) ℂ :=
  Matrix.of fun y x => ∏ r : Fin 4, A (y r) (x r)

@[simp] theorem matPow4_apply {k : ℕ} (A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (y x : Fin 4 → Fin k → Bool) :
    matPow4 A y x = ∏ r : Fin 4, A (y r) (x r) := by rfl

theorem matPow4_isHermitian {k : ℕ} {A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hA : A.IsHermitian) : (matPow4 A).IsHermitian := by
  ext y x
  simp only [conjTranspose_apply, matPow4_apply, star_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h := congrFun (congrFun hA.eq (y r)) (x r)
  simpa [conjTranspose_apply] using h

theorem dotProduct_matPow4_mulVec {k : ℕ} (A : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
    (v : (Fin k → Bool) → ℂ) :
    star (fun y : Fin 4 → Fin k → Bool => ∏ r : Fin 4, v (y r)) ⬝ᵥ
      (matPow4 A *ᵥ fun x : Fin 4 → Fin k → Bool => ∏ r : Fin 4, v (x r)) =
    (star v ⬝ᵥ (A *ᵥ v)) ^ 4 := by
  let f : (Fin k → Bool) → ℂ := fun y => ∑ x : Fin k → Bool, star (v y) * (A y x * v x)
  have hLHS : star (fun y : Fin 4 → Fin k → Bool => ∏ r : Fin 4, v (y r)) ⬝ᵥ
      (matPow4 A *ᵥ fun x : Fin 4 → Fin k → Bool => ∏ r : Fin 4, v (x r)) =
      ∑ y : Fin 4 → Fin k → Bool, ∏ r : Fin 4, f (y r) := by
    simp only [dotProduct, mulVec, Pi.star_apply, matPow4_apply, star_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hRHS : (star v ⬝ᵥ (A *ᵥ v)) ^ 4 = (∑ y : Fin k → Bool, f y) ^ 4 := by
    congr 1
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, f]
  rw [hLHS, hRHS, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private def singlePauliEntry (a b y x : Bool) : ℂ :=
  if x = (y ^^ a) then
    Complex.I ^ (if a && b then 1 else 0) * (signVal (b && x) : ℂ)
  else 0

private theorem hermPauli_eq_prod_singlePauli {k : ℕ} (a b y x : Fin k → Bool) :
    hermPauli a b y x = ∏ j : Fin k, singlePauliEntry (a j) (b j) (y j) (x j) := by
  rw [hermPauli_apply]
  by_cases h : x = y + a
  · rw [ite_eq_left h]
    have hxj : ∀ j : Fin k, x j = (y j ^^ a j) := fun j => congrFun h j
    have hprod : (∏ j : Fin k, singlePauliEntry (a j) (b j) (y j) (x j)) =
        (∏ j : Fin k, Complex.I ^ (if a j && b j then 1 else 0)) *
          (∏ j : Fin k, (signVal (b j && x j) : ℂ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [singlePauliEntry, hxj j]
    rw [hprod]
    congr 1
    · rw [Finset.prod_pow_eq_pow_sum, bitOverlapCount_eq_card, Finset.card_filter]
    · have hsign : ∀ s : Finset (Fin k),
          (∏ j ∈ s, (signVal (b j && x j) : ℂ)) =
            (signVal (∑ j ∈ s, b j * x j) : ℂ) := by
        intro s
        classical
        induction s using Finset.induction with
        | empty => simp [bool_zero_eq5]
        | insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, bool_add_eq5, bool_mul_eq5]
          exact_mod_cast (signVal_xor _ _).symm
      simpa [dotProduct] using (hsign Finset.univ).symm
  · rw [ite_eq_right h]
    have hex : ∃ j : Fin k, x j ≠ (y j ^^ a j) := by
      by_contra hall; push Not at hall
      exact h (funext hall)
    rcases hex with ⟨j, hj⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [singlePauliEntry, hj])).symm

private def evenFour : Finset (Fin 4 → Bool) :=
  Finset.univ.filter fun u => u 0 = false ∧ (u 0 ^^ u 1 ^^ u 2 ^^ u 3) = false

private noncomputable def eVec4 (s : Bool) (u z : Fin 4 → Bool) : ℂ :=
  if z = u then 1 else if z = (fun r => !(u r)) then (signVal s : ℂ) else 0

private theorem star_eVec4 (s : Bool) (u z : Fin 4 → Bool) :
    star (eVec4 s u z) = eVec4 s u z := by
  simp only [eVec4]
  split_ifs <;> simp

private theorem singleQubit_pow4_decomp (s : Bool) (y x : Fin 4 → Bool) :
    (∑ a : Bool, ∑ b : Bool, (signVal (s && a) : ℂ) *
        ∏ r : Fin 4, singlePauliEntry a b (y r) (x r)) =
      2 * ∑ u ∈ evenFour, eVec4 s u y * star (eVec4 s u x) := by
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  have hsign_prod : ∀ z : Fin 4 → Bool,
      (∏ r : Fin 4, (signVal (z r) : ℂ)) = (signVal (z 0 ^^ z 1 ^^ z 2 ^^ z 3) : ℂ) := by
    intro z
    rw [Fin.prod_univ_four]
    have h1 := signVal_xor (z 0) (z 1)
    have h2 := signVal_xor (z 0 ^^ z 1) (z 2)
    have h3 := signVal_xor (z 0 ^^ z 1 ^^ z 2) (z 3)
    exact_mod_cast (by rw [h3, h2, h1] :
      signVal (z 0) * signVal (z 1) * signVal (z 2) * signVal (z 3) =
        signVal (z 0 ^^ z 1 ^^ z 2 ^^ z 3))
  have hpar_not_fn : ∀ z : Fin 4 → Bool,
      ((!z 0) ^^ (!z 1) ^^ (!z 2) ^^ (!z 3)) = (z 0 ^^ z 1 ^^ z 2 ^^ z 3) := fun z => by
    cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> rfl
  have hLHS : (∑ a : Bool, ∑ b : Bool, (signVal (s && a) : ℂ) *
        ∏ r : Fin 4, singlePauliEntry a b (y r) (x r)) =
      if (y 0 ^^ y 1 ^^ y 2 ^^ y 3) = false then
        if x = y then 2 else if x = (fun r => !(y r)) then 2 * (signVal s : ℂ) else 0
      else 0 := by
    have hprod_eq : ∀ (f : Fin 4 → Bool) (g : Fin 4 → ℂ),
        (∏ r : Fin 4, if x r = f r then g r else 0) =
          if x = f then ∏ r : Fin 4, g r else 0 := by
      intro f g
      by_cases h : x = f
      · subst h; simp
      · rw [ite_eq_right h]
        have hex : ∃ r, x r ≠ f r := by
          by_contra hall; push Not at hall; exact h (funext hall)
        rcases hex with ⟨r, hr⟩
        exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right hr)
    have hterm_ff : (∏ r : Fin 4, singlePauliEntry false false (y r) (x r)) =
        if x = y then 1 else 0 := by
      have h := hprod_eq y (fun _ => (1 : ℂ))
      simpa [singlePauliEntry] using h
    have hterm_ft : (∏ r : Fin 4, singlePauliEntry false true (y r) (x r)) =
        if x = y then (signVal (x 0 ^^ x 1 ^^ x 2 ^^ x 3) : ℂ) else 0 := by
      have h := hprod_eq y (fun r => (signVal (x r) : ℂ))
      rw [hsign_prod] at h
      simpa [singlePauliEntry] using h
    have hterm_tf : (∏ r : Fin 4, singlePauliEntry true false (y r) (x r)) =
        if x = (fun r => !(y r)) then 1 else 0 := by
      have h := hprod_eq (fun r => !(y r)) (fun _ => (1 : ℂ))
      simpa [singlePauliEntry] using h
    have hterm_tt : (∏ r : Fin 4, singlePauliEntry true true (y r) (x r)) =
        if x = (fun r => !(y r)) then (signVal (x 0 ^^ x 1 ^^ x 2 ^^ x 3) : ℂ) else 0 := by
      have h := hprod_eq (fun r => !(y r)) (fun r => Complex.I * (signVal (x r) : ℂ))
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hI4,
        one_mul, hsign_prod] at h
      simpa [singlePauliEntry] using h
    simp only [Fintype.sum_bool, Bool.and_false, Bool.and_true, signVal_false, Complex.ofReal_one,
      one_mul, hterm_ff, hterm_ft, hterm_tf, hterm_tt]
    have hne : y ≠ (fun r => !(y r)) := fun h => by
      have := congrFun h 0; cases y 0 <;> simp at this
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_eq_right hne]
      cases hpar : (x 0 ^^ x 1 ^^ x 2 ^^ x 3)
      · simp; ring
      · simp
    · by_cases hxny : x = (fun r => !(y r))
      · subst hxny
        simp only [ite_eq_right hxy, hpar_not_fn y]
        cases hpar : (y 0 ^^ y 1 ^^ y 2 ^^ y 3)
        · simp; ring
        · simp
      · simp only [ite_eq_right hxy, ite_eq_right hxny]
        cases hpar : (y 0 ^^ y 1 ^^ y 2 ^^ y 3) <;> simp
  rw [hLHS]
  by_cases hpar : (y 0 ^^ y 1 ^^ y 2 ^^ y 3) = false
  · rw [ite_eq_left hpar]
    let u₀ : Fin 4 → Bool := if y 0 then (fun r => !(y r)) else y
    have hu₀_mem : u₀ ∈ evenFour := by
      simp only [evenFour, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hy0 : y 0
      · have hu : u₀ = y := by simp [u₀, hy0]
        rw [hu]; exact ⟨hy0, hpar⟩
      · have hu : u₀ = (fun r => !(y r)) := by simp [u₀, hy0]
        rw [hu]
        exact ⟨by simp [hy0], by rw [hpar_not_fn y, hpar]⟩
    have hsum : (∑ u ∈ evenFour, eVec4 s u y * star (eVec4 s u x)) =
        eVec4 s u₀ y * star (eVec4 s u₀ x) := by
      refine Finset.sum_eq_single u₀ (fun u hu hune => ?_) (fun h => (h hu₀_mem).elim)
      have hu0 : u 0 = false := (Finset.mem_filter.mp hu).2.1
      have h1 : y ≠ u := by
        intro h; apply hune; subst h; simp [u₀, hu0]
      have h2 : y ≠ (fun r => !(u r)) := by
        intro h; apply hune
        have hy0 : y 0 = true := by rw [h]; simp [hu0]
        funext r
        simp only [u₀, hy0, ↓reduceIte]
        rw [h]; simp
      simp [eVec4, h1, h2]
    rw [hsum, star_eVec4]
    have hs2 : (signVal s : ℂ) * (signVal s : ℂ) = 1 := by exact_mod_cast signVal_mul_self s
    have hnot_inv : (fun r => !(!(y r))) = y := funext fun r => Bool.not_not _
    have hne : y ≠ (fun r => !(y r)) := fun h => by
      have := congrFun h 0; cases y 0 <;> simp at this
    cases hy0 : y 0
    · have hu₀ : u₀ = y := by simp [u₀, hy0]
      rw [hu₀]
      by_cases hxy : x = y
      · subst hxy; simp [eVec4]
      · by_cases hxny : x = (fun r => !(y r))
        · subst hxny; simp [eVec4, hne.symm]
        · simp [eVec4, hxy, hxny]
    · have hu₀ : u₀ = (fun r => !(y r)) := by simp [u₀, hy0]
      rw [hu₀]
      have he_y : eVec4 s (fun r => !(y r)) y = (signVal s : ℂ) := by
        simp only [eVec4, ite_eq_right hne, hnot_inv, ↓reduceIte]
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left rfl, he_y, hs2, mul_one]
      · by_cases hxny : x = (fun r => !(y r))
        · subst hxny
          rw [ite_eq_right hne.symm, ite_eq_left rfl, he_y]
          simp [eVec4]
        · rw [ite_eq_right hxy, ite_eq_right hxny, he_y]
          have he_x : eVec4 s (fun r => !(y r)) x = 0 := by
            simp only [eVec4, ite_eq_right hxny, hnot_inv, ite_eq_right hxy]
          rw [he_x, mul_zero, mul_zero]
  · rw [ite_eq_right hpar]
    symm; rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun u hu => ?_
    have hup := (Finset.mem_filter.mp hu).2.2
    have h1 : y ≠ u := fun h => hpar (h ▸ hup)
    have h2 : y ≠ (fun r => !(u r)) := fun h => hpar (by rw [h, hpar_not_fn u, hup])
    simp [eVec4, h1, h2]

/-- **General `k`-qubit 4-copy signed Pauli PSD theorem**: for every `k : ℕ` and every sign mask
`c : Fin k → Bool`, the operator
`∑_{a, b} (∏_j (-1)^{c_j ∧ a_j}) P_{a, b}^{⊗ 4}` is positive semidefinite.
Specializing `k = 1` gives Lemma `lem:P4>=0`, `k = 1 + m` gives Lemma `lem:IZgeXY`, and summing
over the 7 nonzero masks `c : Fin 3 → Bool` gives Lemmas `lem:P4096>=0` and `lem:IZgeXY4096`. -/
theorem matPow4_pauli_sign_posSemidef {k : ℕ} (c : Fin k → Bool) :
    (∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
      (∏ j : Fin k, (signVal (c j && a j) : ℂ)) • matPow4 (hermPauli a b)).PosSemidef := by
  let M : Matrix (Fin 4 → Fin k → Bool) (Fin 4 → Fin k → Bool) ℂ :=
    ∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
      (∏ j : Fin k, (signVal (c j && a j) : ℂ)) • matPow4 (hermPauli a b)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · -- Hermiticity: real linear combination of Hermitian matrices
    ext y x
    change Mᴴ y x = M y x
    simp only [M, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      star_sum, star_mul', star_prod, Complex.star_def, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    exact congrFun (congrFun (matPow4_isHermitian (hermPauli_isHermitian a b)).eq y) x
  · -- Explicit sum-of-squares factorization `M_{y, x} = 2^k ∑_u w_u(y) w_u(x)*`
    have hM_entry : ∀ y x : Fin 4 → Fin k → Bool,
        M y x = (2 ^ k : ℂ) * ∑ u : Fin k → {u // u ∈ evenFour},
          (∏ j : Fin k, eVec4 (c j) (u j).1 (fun r => y r j)) *
            star (∏ j : Fin k, eVec4 (c j) (u j).1 (fun r => x r j)) := by
      intro y x
      have hfactor : M y x = ∏ j : Fin k,
          (∑ a : Bool, ∑ b : Bool, (signVal (c j && a) : ℂ) *
            ∏ r : Fin 4, singlePauliEntry a b (y r j) (x r j)) := by
        have hM_sum : M y x = ∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
            ∏ j : Fin k, ((signVal (c j && a j) : ℂ) *
              ∏ r : Fin 4, singlePauliEntry (a j) (b j) (y r j) (x r j)) := by
          simp only [M, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, matPow4_apply,
            hermPauli_eq_prod_singlePauli]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
        rw [hM_sum, ← Fintype.sum_prod_type']
        let eAB : ((Fin k → Bool) × (Fin k → Bool)) ≃ (Fin k → Bool × Bool) :=
          { toFun := fun p j => (p.1 j, p.2 j)
            invFun := fun f => (fun j => (f j).1, fun j => (f j).2)
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun _ => rfl }
        trans ∑ f : Fin k → Bool × Bool,
            ∏ j : Fin k, ((signVal (c j && (f j).1) : ℂ) *
              ∏ r : Fin 4, singlePauliEntry (f j).1 (f j).2 (y r j) (x r j))
        · exact Fintype.sum_equiv eAB _ _ (fun _ => rfl)
        · have hps := Fintype.prod_sum (fun (j : Fin k) (ab : Bool × Bool) =>
              (signVal (c j && ab.1) : ℂ) *
                ∏ r : Fin 4, singlePauliEntry ab.1 ab.2 (y r j) (x r j))
          rw [← hps]
          refine Finset.prod_congr rfl fun j _ => Fintype.sum_prod_type _
      rw [hfactor]
      simp_rw [singleQubit_pow4_decomp, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      congr 1
      have hsub : ∀ j : Fin k,
          (∑ u ∈ evenFour, eVec4 (c j) u (fun r => y r j) * star (eVec4 (c j) u (fun r => x r j))) =
          ∑ u : {u // u ∈ evenFour},
            eVec4 (c j) u.1 (fun r => y r j) * star (eVec4 (c j) u.1 (fun r => x r j)) :=
        fun j => (Finset.sum_coe_sort evenFour _).symm
      simp_rw [hsub]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun u _ => by rw [star_prod, ← Finset.prod_mul_distrib]
    intro v
    let W : (Fin k → {u // u ∈ evenFour}) → (Fin 4 → Fin k → Bool) → ℂ :=
      fun u z => ∏ j : Fin k, eVec4 (c j) (u j).1 (fun r => z r j)
    have hquad : star v ⬝ᵥ (M *ᵥ v) =
        (2 ^ k : ℂ) * ∑ u : Fin k → {u // u ∈ evenFour},
          star (∑ x : Fin 4 → Fin k → Bool, star (W u x) * v x) *
            (∑ x : Fin 4 → Fin k → Bool, star (W u x) * v x) := by
      calc star v ⬝ᵥ (M *ᵥ v)
          = ∑ y : Fin 4 → Fin k → Bool, ∑ x : Fin 4 → Fin k → Bool,
              ∑ u : Fin k → {u // u ∈ evenFour},
                (2 ^ k : ℂ) * (star (v y) * (W u y * star (W u x) * v x)) := by
            simp only [dotProduct, mulVec, Pi.star_apply, hM_entry, W, Finset.mul_sum,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun u _ => by ring
        _ = ∑ y : Fin 4 → Fin k → Bool, ∑ u : Fin k → {u // u ∈ evenFour},
              ∑ x : Fin 4 → Fin k → Bool,
                (2 ^ k : ℂ) * (star (v y) * (W u y * star (W u x) * v x)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u : Fin k → {u // u ∈ evenFour}, ∑ y : Fin 4 → Fin k → Bool,
              ∑ x : Fin 4 → Fin k → Bool,
                (2 ^ k : ℂ) * (star (v y) * (W u y * star (W u x) * v x)) :=
            Finset.sum_comm
        _ = (2 ^ k : ℂ) * ∑ u : Fin k → {u // u ∈ evenFour},
              star (∑ y : Fin 4 → Fin k → Bool, star (W u y) * v y) *
                (∑ x : Fin 4 → Fin k → Bool, star (W u x) * v x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [star_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by
              rw [star_mul', star_star]; ring
    rw [hquad]
    have h2pos : (0 : ℂ) ≤ (2 ^ k : ℂ) := by
      rw [show (2 ^ k : ℂ) = (((2 : ℝ) ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.le_def,
        Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by positivity, rfl⟩
    refine mul_nonneg h2pos (Finset.sum_nonneg fun u _ => ?_)
    exact star_mul_self_nonneg _

/-- **Lemma `lem:P4>=0` (first matrix)** (`main.tex:940-946`):
`∑_{P ∈ P_1} P^{⊗ 4} ⪰ 0`. -/
theorem lem_P4_posSemidef_plus :
    (∑ a : Fin 1 → Bool, ∑ b : Fin 1 → Bool, matPow4 (hermPauli a b)).PosSemidef := by
  have h := matPow4_pauli_sign_posSemidef (k := 1) (fun _ => false)
  simpa using h

/-- **Lemma `lem:P4>=0` (second matrix)** (`main.tex:940-946`):
`∑_{P ∈ P_1} (-1)^{δ_{P ∈ {X, Y}}} P^{⊗ 4} ⪰ 0`. -/
theorem lem_P4_posSemidef_signed :
    (∑ a : Fin 1 → Bool, ∑ b : Fin 1 → Bool,
      (signVal (a 0) : ℂ) • matPow4 (hermPauli a b)).PosSemidef := by
  have h := matPow4_pauli_sign_posSemidef (k := 1) (fun _ => true)
  simpa using h

/-- **Lemma `lem:IZgeXY`** (`main.tex:963-972`): for any `(1 + m)`-qubit pure state `|ψ⟩`,
`∑_{P ∈ P_1} (-1)^{δ_{P ∈ {X, Y}}} ∑_{P' ∈ P_m} ⟨ψ| P ⊗ P' |ψ⟩^4 ≥ 0`. -/
theorem lem_IZgeXY {m : ℕ} (ψ : PureState (1 + m)) :
    0 ≤ ∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool, (signVal (a₁ 0) : ℝ) *
      ∑ a₂ : Fin m → Bool, ∑ b₂ : Fin m → Bool,
        (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4 := by
  let c : Fin (1 + m) → Bool := Fin.append (fun _ : Fin 1 => true) (fun _ : Fin m => false)
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (matPow4_pauli_sign_posSemidef c)).2 (fun x : Fin 4 → Fin (1 + m) → Bool =>
      ∏ r : Fin 4, ψ.vec.ofLp (x r))
  have hval :
      (star (fun x : Fin 4 → Fin (1 + m) → Bool => ∏ r : Fin 4, ψ.vec.ofLp (x r)) ⬝ᵥ
        ((∑ a : Fin (1 + m) → Bool, ∑ b : Fin (1 + m) → Bool,
          (∏ j : Fin (1 + m), (signVal (c j && a j) : ℂ)) • matPow4 (hermPauli a b)) *ᵥ
          fun x : Fin 4 → Fin (1 + m) → Bool => ∏ r : Fin 4, ψ.vec.ofLp (x r))) =
      ((∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool, (signVal (a₁ 0) : ℝ) *
        ∑ a₂ : Fin m → Bool, ∑ b₂ : Fin m → Bool,
          (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4 : ℝ) : ℂ) := by
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, dotProduct_matPow4_mulVec]
    have hprod_c : ∀ a : Fin (1 + m) → Bool,
        (∏ j : Fin (1 + m), (signVal (c j && a j) : ℂ)) = (signVal (fstBits a 0) : ℂ) := by
      intro a
      rw [Fin.prod_univ_add, Fin.prod_univ_one]
      have h1 : c (Fin.castAdd m 0) = true := by simp [c]
      have h2 : ∀ j : Fin m, c (Fin.natAdd 1 j) = false := fun j => by simp [c]
      simp only [h1, h2, Bool.true_and, Bool.false_and, signVal_false, Complex.ofReal_one,
        Finset.prod_const_one, mul_one, fstBits_apply]
    simp_rw [hprod_c]
    have hinner : ∀ a b : Fin (1 + m) → Bool,
        (star ψ.vec.ofLp ⬝ᵥ (hermPauli a b *ᵥ ψ.vec.ofLp)) ^ 4 =
          ((pauliExpect ψ a b : ℝ) ^ 4 : ℂ) := by
      intro a b
      rw [← trace_pureState_mul_eq_inner, trace_pureState_mul_hermPauli_eq_ofReal]
    simp_rw [hinner]
    push_cast
    rw [← Fintype.sum_equiv (Fin.appendEquiv 1 m) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    trans ∑ a₂ : Fin m → Bool, ∑ b₁ : Fin 1 → Bool, ∑ b₂ : Fin m → Bool,
        (signVal (a₁ 0) : ℂ) * ((pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂) : ℂ) ^ 4)
    · refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [← Fintype.sum_equiv (Fin.appendEquiv 1 m) _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      change (signVal (fstBits (Fin.append a₁ a₂) 0) : ℂ) * _ = _
      rw [fstBits_append]; rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => by rw [Finset.mul_sum]
  rw [hval, Complex.le_def] at hpsd
  simpa only [Complex.zero_re, Complex.ofReal_re] using hpsd.1

/-- Unnormalized fourth Pauli moment `R_2(ρ) = ∑_P |Tr(ρ P)|^4` for a general matrix `ρ`
(`main.tex:960`). -/
noncomputable def matrixPauliMoment2 {k : ℕ} (ρ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) : ℝ :=
  ∑ a : Fin k → Bool, ∑ b : Fin k → Bool, ‖(ρ * hermPauli a b).trace‖ ^ 4

/-- **Lemma `lem:IZgeXY` (equivalent matrix form)** (`main.tex:970`):
`R_2(|ψ⟩⟨ψ| + (Z ⊗ I)|ψ⟩⟨ψ|(Z ⊗ I)) ≥ R_2(|ψ⟩⟨ψ| - (Z ⊗ I)|ψ⟩⟨ψ|(Z ⊗ I))`. -/
theorem lem_IZgeXY_matrix_form {m : ℕ} (ψ : PureState (1 + m)) :
    matrixPauliMoment2 (pureState ψ.vec -
        hermPauli (0 : Fin (1 + m) → Bool) (Fin.append (fun _ : Fin 1 => true) 0) *
          pureState ψ.vec *
          hermPauli (0 : Fin (1 + m) → Bool) (Fin.append (fun _ : Fin 1 => true) 0)) ≤
    matrixPauliMoment2 (pureState ψ.vec +
        hermPauli (0 : Fin (1 + m) → Bool) (Fin.append (fun _ : Fin 1 => true) 0) *
          pureState ψ.vec *
          hermPauli (0 : Fin (1 + m) → Bool) (Fin.append (fun _ : Fin 1 => true) 0)) := by
  let Z0 := hermPauli (0 : Fin (1 + m) → Bool) (Fin.append (fun _ : Fin 1 => true) 0)
  have htr_Z : ∀ a b : Fin (1 + m) → Bool,
      ((Z0 * pureState ψ.vec * Z0) * hermPauli a b).trace =
        (signVal (fstBits a 0) : ℂ) * (pureState ψ.vec * hermPauli a b).trace := by
    intro a b
    have hcomm : Z0 * hermPauli a b * Z0 = (signVal (fstBits a 0) : ℂ) • hermPauli a b := by
      have hdot : (0 : Fin (1 + m) → Bool) ⬝ᵥ b +
          Fin.append (fun _ : Fin 1 => true) (0 : Fin m → Bool) ⬝ᵥ a = fstBits a 0 := by
        have h0 : (0 : Fin (1 + m) → Bool) ⬝ᵥ b = 0 := by
          simp [dotProduct]
        have h1 : Fin.append (fun _ : Fin 1 => true) (0 : Fin m → Bool) ⬝ᵥ a = fstBits a 0 := by
          simp only [dotProduct, Fin.sum_univ_add, Fin.sum_univ_one, Fin.append_left,
            Fin.append_right, Pi.zero_apply, bool_mul_eq5, bool_zero_eq5, Bool.true_and,
            Bool.false_and, fstBits_apply]
          rw [show (∑ _ : Fin m, false) = (0 : Bool) from Finset.sum_const_zero, add_zero]
        rw [h0, zero_add, h1]
      rw [hermPauli_comm, hdot, Matrix.smul_mul, Matrix.mul_assoc, hermPauli_mul_self,
        Matrix.mul_one]
    calc ((Z0 * pureState ψ.vec * Z0) * hermPauli a b).trace
        = (pureState ψ.vec * (Z0 * hermPauli a b * Z0)).trace := by
          rw [Matrix.mul_assoc Z0, Matrix.mul_assoc Z0, Matrix.trace_mul_comm Z0]
          simp only [Matrix.mul_assoc]
      _ = (signVal (fstBits a 0) : ℂ) * (pureState ψ.vec * hermPauli a b).trace := by
          rw [hcomm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hplus : matrixPauliMoment2 (pureState ψ.vec + Z0 * pureState ψ.vec * Z0) =
      16 * ∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool,
        (if a₁ 0 = false then (1 : ℝ) else 0) *
          ∑ a₂ : Fin m → Bool, ∑ b₂ : Fin m → Bool,
            (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4 := by
    rw [matrixPauliMoment2]
    have hterm : ∀ a b : Fin (1 + m) → Bool,
        ‖((pureState ψ.vec + Z0 * pureState ψ.vec * Z0) * hermPauli a b).trace‖ ^ 4 =
          16 * ((if fstBits a 0 = false then (1 : ℝ) else 0) * (pauliExpect ψ a b) ^ 4) := by
      intro a b
      rw [Matrix.add_mul, Matrix.trace_add, htr_Z a b]
      set t := (pureState ψ.vec * hermPauli a b).trace
      rw [show t + (signVal (fstBits a 0) : ℂ) * t = (1 + (signVal (fstBits a 0) : ℂ)) * t by ring,
        norm_mul, mul_pow, norm_trace_pureState_mul_hermPauli,
        show |pauliExpect ψ a b| ^ 4 = (pauliExpect ψ a b) ^ 4 by
          rw [show |pauliExpect ψ a b| ^ 4 = (|pauliExpect ψ a b| ^ 2) ^ 2 by ring, sq_abs]; ring]
      cases h : fstBits a 0 <;> norm_num
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [← Fintype.sum_equiv (Fin.appendEquiv 1 m) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    trans ∑ a₂ : Fin m → Bool, ∑ b₁ : Fin 1 → Bool, ∑ b₂ : Fin m → Bool,
        (if a₁ 0 = false then (1 : ℝ) else 0) *
          (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4
    · refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.mul_sum, ← Fintype.sum_equiv (Fin.appendEquiv 1 m) _ _ (fun _ => rfl),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      change (if fstBits (Fin.append a₁ a₂) 0 = false then (1 : ℝ) else 0) * _ = _
      rw [fstBits_append]; rfl
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => by rw [Finset.mul_sum]
  have hminus : matrixPauliMoment2 (pureState ψ.vec - Z0 * pureState ψ.vec * Z0) =
      16 * ∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool,
        (if a₁ 0 = true then (1 : ℝ) else 0) *
          ∑ a₂ : Fin m → Bool, ∑ b₂ : Fin m → Bool,
            (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4 := by
    rw [matrixPauliMoment2]
    have hterm : ∀ a b : Fin (1 + m) → Bool,
        ‖((pureState ψ.vec - Z0 * pureState ψ.vec * Z0) * hermPauli a b).trace‖ ^ 4 =
          16 * ((if fstBits a 0 = true then (1 : ℝ) else 0) * (pauliExpect ψ a b) ^ 4) := by
      intro a b
      rw [Matrix.sub_mul, Matrix.trace_sub, htr_Z a b]
      set t := (pureState ψ.vec * hermPauli a b).trace
      rw [show t - (signVal (fstBits a 0) : ℂ) * t = (1 - (signVal (fstBits a 0) : ℂ)) * t by ring,
        norm_mul, mul_pow, norm_trace_pureState_mul_hermPauli,
        show |pauliExpect ψ a b| ^ 4 = (pauliExpect ψ a b) ^ 4 by
          rw [show |pauliExpect ψ a b| ^ 4 = (|pauliExpect ψ a b| ^ 2) ^ 2 by ring, sq_abs]; ring]
      cases h : fstBits a 0 <;> norm_num
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [← Fintype.sum_equiv (Fin.appendEquiv 1 m) _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    trans ∑ a₂ : Fin m → Bool, ∑ b₁ : Fin 1 → Bool, ∑ b₂ : Fin m → Bool,
        (if a₁ 0 = true then (1 : ℝ) else 0) *
          (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4
    · refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.mul_sum, ← Fintype.sum_equiv (Fin.appendEquiv 1 m) _ _ (fun _ => rfl),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      change (if fstBits (Fin.append a₁ a₂) 0 = true then (1 : ℝ) else 0) * _ = _
      rw [fstBits_append]; rfl
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => by rw [Finset.mul_sum]
  rw [hplus, hminus]
  have hdiff :
      (∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool, (if a₁ 0 = false then (1 : ℝ) else 0) *
        ∑ a₂ : Fin m → Bool, ∑ b₂ : Fin m → Bool,
          (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4) -
      (∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool, (if a₁ 0 = true then (1 : ℝ) else 0) *
        ∑ a₂ : Fin m → Bool, ∑ b₂ : Fin m → Bool,
          (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4) =
      ∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool, (signVal (a₁ 0) : ℝ) *
        ∑ a₂ : Fin m → Bool, ∑ b₂ : Fin m → Bool,
          (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [← sub_mul]
    cases a₁ 0 <;> simp
  linarith [lem_IZgeXY ψ]

/-! ### Theorem `thm:amor_magic_T`: `M_2^A(T) = 2 - log_2 3` -/

private theorem sum_fin1_bool5 {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    (∑ z : Fin 1 → Bool, f z) = f (fun _ => false) + f (fun _ => true) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b)) (fun z => by
    congr 1; funext i; rw [Fin.eq_zero i]; rfl), Fintype.sum_bool, add_comm]

private theorem phaseT_conj_hermPauli :
    Gate.phaseT.1ᴴ * hermPauli (fun _ => false) (fun _ => false) * Gate.phaseT.1 =
      hermPauli (fun _ => false) (fun _ => false) ∧
    Gate.phaseT.1ᴴ * hermPauli (fun _ => false) (fun _ => true) * Gate.phaseT.1 =
      hermPauli (fun _ => false) (fun _ => true) ∧
    Gate.phaseT.1ᴴ * hermPauli (fun _ => true) (fun _ => false) * Gate.phaseT.1 =
      ((Real.sqrt 2)⁻¹ : ℂ) • hermPauli (fun _ => true) (fun _ => false) -
        ((Real.sqrt 2)⁻¹ : ℂ) • hermPauli (fun _ => true) (fun _ => true) ∧
    Gate.phaseT.1ᴴ * hermPauli (fun _ => true) (fun _ => true) * Gate.phaseT.1 =
      ((Real.sqrt 2)⁻¹ : ℂ) • hermPauli (fun _ => true) (fun _ => false) +
        ((Real.sqrt 2)⁻¹ : ℂ) • hermPauli (fun _ => true) (fun _ => true) := by
  have hT : Gate.phaseT = phaseGate (Real.pi / 4) := phaseGate_pi_div_four.symm
  rw [hT]
  have hcos : Real.cos (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.cos_pi_div_four, inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsin : Real.sin (Real.pi / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sin_pi_div_four, inv_eq_one_div, div_eq_div_iff (by positivity) (by positivity)]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hexp1 : Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) =
      ((Real.sqrt 2)⁻¹ : ℂ) + Complex.I * ((Real.sqrt 2)⁻¹ : ℂ) := by
    rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    push_cast; ring
  have hexp2 : Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4))) =
      ((Real.sqrt 2)⁻¹ : ℂ) - Complex.I * ((Real.sqrt 2)⁻¹ : ℂ) := by
    rw [show -(Complex.I * ((Real.pi : ℂ) / 4)) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, hcos, hsin]
    push_cast; ring
  have hPh_apply : ∀ u v : Fin 1 → Bool,
      (phaseGate (Real.pi / 4)).1 u v =
        if u 0 = v 0 then (if u 0 then Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) else 1)
        else 0 := by
    intro u v
    rw [phaseGate_apply]
    by_cases h : u 0 = v 0
    · rw [ite_eq_left h, ite_eq_left h, h]; push_cast; rfl
    · rw [ite_eq_right h, ite_eq_right h]
  have hPh : ∀ u v : Fin 1 → Bool,
      (phaseGate (Real.pi / 4)).1ᴴ u v =
        if v 0 = u 0 then (if u 0 then Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4))) else 1)
        else 0 := by
    intro u v
    rw [conjTranspose_apply, hPh_apply]
    by_cases h1 : v 0 = u 0
    · rw [ite_eq_left h1, ite_eq_left h1, h1]
      cases u 0
      · simp
      · simp only [↓reduceIte]
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, map_div₀,
          Complex.conj_ofReal, map_ofNat, neg_mul]
    · rw [ite_eq_right h1, ite_eq_right h1, star_zero]
  have hnorm : Complex.exp (-(Complex.I * ((Real.pi : ℂ) / 4))) *
      Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hPauli : ∀ a b y x : Fin 1 → Bool,
      hermPauli a b y x =
        if x 0 = (y 0 ^^ a 0) then
          Complex.I ^ (if a 0 && b 0 then 1 else 0) * (signVal (b 0 && x 0) : ℂ)
        else 0 := by
    intro a b y x
    rw [hermPauli_eq_prod_singlePauli, Fin.prod_univ_one]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext y x
    simp only [Matrix.mul_apply, sum_fin1_bool5, hPh, hPh_apply, hPauli]
    cases hy : y 0 <;> cases hx : x 0
    · simp
    · simp
    · simp
    · simp [hnorm]
  · ext y x
    simp only [Matrix.mul_apply, sum_fin1_bool5, hPh, hPh_apply, hPauli]
    cases hy : y 0 <;> cases hx : x 0
    · simp
    · simp
    · simp
    · simp [hnorm]
  · ext y x
    simp only [Matrix.mul_apply, sum_fin1_bool5, hPh, hPh_apply, hPauli,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    cases hy : y 0 <;> cases hx : x 0
    · simp
    · simp [hexp1]; ring
    · simp [hexp2]; ring
    · simp
  · ext y x
    simp only [Matrix.mul_apply, sum_fin1_bool5, hPh, hPh_apply, hPauli,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    cases hy : y 0 <;> cases hx : x 0
    · simp
    · simp [hexp1]; ring_nf; simp [Complex.I_sq]
    · simp [hexp2]; ring_nf; simp [Complex.I_sq]; ring
    · simp

/-- **Theorem `thm:amor_magic_T`** (`main.tex:597-599, 992-1053`):
for the single-qubit `T` gate, `M_2^A(T) = 2 - log_2 3`. -/
theorem thm_amor_magic_T :
    amortizedSRE 2 Gate.phaseT = 2 - Real.logb 2 3 := by
  refine le_antisymm ?_ ?_
  · rw [amortizedSRE_le_iff (by norm_num)]
    intro m ψ
    rw [stabilizerRenyiEntropy_two_eq, stabilizerRenyiEntropy_two_eq]
    have hT := phaseT_conj_hermPauli
    have hexp_fiber : ∀ (c d : Fin m → Bool),
        let p0 := pauliExpect ψ (Fin.append (fun _ => false) c) (Fin.append (fun _ => false) d)
        let p3 := pauliExpect ψ (Fin.append (fun _ => false) c) (Fin.append (fun _ => true) d)
        let p1 := pauliExpect ψ (Fin.append (fun _ => true) c) (Fin.append (fun _ => false) d)
        let p2 := pauliExpect ψ (Fin.append (fun _ => true) c) (Fin.append (fun _ => true) d)
        let φ := actGate (tensorGate Gate.phaseT (1 : Gate m)) ψ
        pauliExpect φ (Fin.append (fun _ => false) c) (Fin.append (fun _ => false) d) = p0 ∧
        pauliExpect φ (Fin.append (fun _ => false) c) (Fin.append (fun _ => true) d) = p3 ∧
        pauliExpect φ (Fin.append (fun _ => true) c) (Fin.append (fun _ => false) d) =
          (Real.sqrt 2)⁻¹ * (p1 - p2) ∧
        pauliExpect φ (Fin.append (fun _ => true) c) (Fin.append (fun _ => true) d) =
          (Real.sqrt 2)⁻¹ * (p1 + p2) := by
      intro c d
      have hconj : ∀ a₁ b₁ : Fin 1 → Bool,
          (tensorGate Gate.phaseT (1 : Gate m)).1ᴴ *
            hermPauli (Fin.append a₁ c) (Fin.append b₁ d) *
            (tensorGate Gate.phaseT (1 : Gate m)).1 =
          tensorMat (Gate.phaseT.1ᴴ * hermPauli a₁ b₁ * Gate.phaseT.1) (hermPauli c d) := by
        intro a₁ b₁
        rw [tensorGate_coe, tensorMat_conjTranspose, hermPauli_append, tensorMat_mul,
          tensorMat_mul, OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.one_mul,
          Matrix.mul_one]
      have hsub_t : ∀ (A B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (C : Matrix (Fin m → Bool) (Fin m → Bool) ℂ),
          tensorMat (A - B) C = tensorMat A C - tensorMat B C := fun A B C => by
        ext y x; simp [sub_mul]
      have hadd_t : ∀ (A B : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (C : Matrix (Fin m → Bool) (Fin m → Bool) ℂ),
          tensorMat (A + B) C = tensorMat A C + tensorMat B C := fun A B C => by
        ext y x; simp [add_mul]
      let p1 := pauliExpect ψ (Fin.append (fun _ => true) c) (Fin.append (fun _ => false) d)
      let p2 := pauliExpect ψ (Fin.append (fun _ => true) c) (Fin.append (fun _ => true) d)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [pauliExpect_actGate, hconj, hT.1, ← hermPauli_append, pauliExpect_eq_re_trace]
      · rw [pauliExpect_actGate, hconj, hT.2.1, ← hermPauli_append, pauliExpect_eq_re_trace]
      · rw [pauliExpect_actGate, hconj, hT.2.2.1, hsub_t, tensorMat_smul_left, tensorMat_smul_left,
          ← hermPauli_append, ← hermPauli_append, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
          trace_pureState_mul_hermPauli_eq_ofReal, trace_pureState_mul_hermPauli_eq_ofReal]
        change (((Real.sqrt 2 : ℂ)⁻¹ * (p1 : ℂ) - (Real.sqrt 2 : ℂ)⁻¹ * (p2 : ℂ))).re =
          (Real.sqrt 2)⁻¹ * (p1 - p2)
        have hC : ((Real.sqrt 2 : ℂ)⁻¹ * (p1 : ℂ) - (Real.sqrt 2 : ℂ)⁻¹ * (p2 : ℂ)) =
            (((Real.sqrt 2)⁻¹ * (p1 - p2) : ℝ) : ℂ) := by push_cast; ring
        rw [hC, Complex.ofReal_re]
      · rw [pauliExpect_actGate, hconj, hT.2.2.2, hadd_t, tensorMat_smul_left, tensorMat_smul_left,
          ← hermPauli_append, ← hermPauli_append, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
          trace_pureState_mul_hermPauli_eq_ofReal, trace_pureState_mul_hermPauli_eq_ofReal]
        change (((Real.sqrt 2 : ℂ)⁻¹ * (p1 : ℂ) + (Real.sqrt 2 : ℂ)⁻¹ * (p2 : ℂ))).re =
          (Real.sqrt 2)⁻¹ * (p1 + p2)
        have hC : ((Real.sqrt 2 : ℂ)⁻¹ * (p1 : ℂ) + (Real.sqrt 2 : ℂ)⁻¹ * (p2 : ℂ)) =
            (((Real.sqrt 2)⁻¹ * (p1 + p2) : ℝ) : ℂ) := by push_cast; ring
        rw [hC, Complex.ofReal_re]
    have hmom_decomp : ∀ χ : PureState (1 + m),
        pauliMoment 2 χ = (2 ^ (1 + m) : ℝ)⁻¹ *
          ∑ c : Fin m → Bool, ∑ d : Fin m → Bool,
            ∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool,
              (pauliExpect χ (Fin.append a₁ c) (Fin.append b₁ d)) ^ 4 := by
      intro χ
      rw [pauliMoment_two_eq]
      congr 1
      rw [← Fintype.sum_equiv (Fin.appendEquiv 1 m) _ _ (fun _ => rfl), Fintype.sum_prod_type]
      trans ∑ a₁ : Fin 1 → Bool, ∑ c : Fin m → Bool, ∑ b₁ : Fin 1 → Bool, ∑ d : Fin m → Bool,
          (pauliExpect χ (Fin.append a₁ c) (Fin.append b₁ d)) ^ 4
      · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun c _ => ?_
        rw [← Fintype.sum_equiv (Fin.appendEquiv 1 m) _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rfl
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        trans ∑ a₁ : Fin 1 → Bool, ∑ d : Fin m → Bool, ∑ b₁ : Fin 1 → Bool,
            (pauliExpect χ (Fin.append a₁ c) (Fin.append b₁ d)) ^ 4
        · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
    have h4ge3 : 3 * pauliMoment 2 ψ ≤
        4 * pauliMoment 2 (actGate (tensorGate Gate.phaseT (1 : Gate m)) ψ) := by
      rw [hmom_decomp, hmom_decomp]
      have hpos : (0 : ℝ) ≤ (2 ^ (1 + m) : ℝ)⁻¹ := by positivity
      suffices hsum :
          0 ≤ ∑ c : Fin m → Bool, ∑ d : Fin m → Bool,
            (4 * (∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool,
                (pauliExpect (actGate (tensorGate Gate.phaseT (1 : Gate m)) ψ)
                  (Fin.append a₁ c) (Fin.append b₁ d)) ^ 4) -
              3 * (∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool,
                (pauliExpect ψ (Fin.append a₁ c) (Fin.append b₁ d)) ^ 4)) by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
        nlinarith
      have h2sq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 4 = 1 / 4 := by
        rw [inv_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by norm_num)]
        norm_num
      have hterm_ge : ∀ c d : Fin m → Bool,
          (∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool, (signVal (a₁ 0) : ℝ) *
              (pauliExpect ψ (Fin.append a₁ c) (Fin.append b₁ d)) ^ 4) ≤
          4 * (∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool,
              (pauliExpect (actGate (tensorGate Gate.phaseT (1 : Gate m)) ψ)
                (Fin.append a₁ c) (Fin.append b₁ d)) ^ 4) -
            3 * (∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool,
              (pauliExpect ψ (Fin.append a₁ c) (Fin.append b₁ d)) ^ 4) := by
        intro c d
        have hf := hexp_fiber c d
        simp only [sum_fin1_bool5, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2, mul_pow, h2sq,
          signVal_false, signVal_true]
        set p1 := pauliExpect ψ (Fin.append (fun _ => true) c) (Fin.append (fun _ => false) d)
        set p2 := pauliExpect ψ (Fin.append (fun _ => true) c) (Fin.append (fun _ => true) d)
        nlinarith [sq_nonneg (p1 * p2)]
      have hIZ := lem_IZgeXY ψ
      have hIZ_swap :
          (∑ c : Fin m → Bool, ∑ d : Fin m → Bool,
            ∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool, (signVal (a₁ 0) : ℝ) *
              (pauliExpect ψ (Fin.append a₁ c) (Fin.append b₁ d)) ^ 4) =
          ∑ a₁ : Fin 1 → Bool, ∑ b₁ : Fin 1 → Bool, (signVal (a₁ 0) : ℝ) *
            ∑ c : Fin m → Bool, ∑ d : Fin m → Bool,
              (pauliExpect ψ (Fin.append a₁ c) (Fin.append b₁ d)) ^ 4 := by
        trans ∑ c : Fin m → Bool, ∑ a₁ : Fin 1 → Bool, ∑ d : Fin m → Bool, ∑ b₁ : Fin 1 → Bool,
            (signVal (a₁ 0) : ℝ) * (pauliExpect ψ (Fin.append a₁ c) (Fin.append b₁ d)) ^ 4
        · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          trans ∑ c : Fin m → Bool, ∑ b₁ : Fin 1 → Bool, ∑ d : Fin m → Bool,
              (signVal (a₁ 0) : ℝ) * (pauliExpect ψ (Fin.append a₁ c) (Fin.append b₁ d)) ^ 4
          · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b₁ _ => by
              simp_rw [← Finset.mul_sum]
      calc (0 : ℝ) ≤ ∑ c, ∑ d, ∑ a₁, ∑ b₁, (signVal (a₁ 0) : ℝ) *
              (pauliExpect ψ (Fin.append a₁ c) (Fin.append b₁ d)) ^ 4 := by rw [hIZ_swap]; exact hIZ
        _ ≤ _ := Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hterm_ge c d
    have hratio : (3 / 4 : ℝ) * pauliMoment 2 ψ ≤
        pauliMoment 2 (actGate (tensorGate Gate.phaseT (1 : Gate m)) ψ) := by linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (mul_pos (by norm_num) (pauliMoment_pos 2 ψ)) hratio
    rw [Real.logb_mul (by norm_num) (ne_of_gt (pauliMoment_pos 2 ψ)),
      Real.logb_div (by norm_num) (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    norm_num at hlog; linarith
  · -- Lower bound: `m = 0`, `|+⟩`
    have h0 : stabilizerRenyiEntropy 2 (tensorState plusState (zeroState 0)) = 0 := by
      have hplus : IsStabilizerState plusState := by
        rw [plusState_eq_actGate]
        exact isStabilizerState_actGate_clifford hadamard_mem_cliffordGroup
          (isStabilizerState_zeroState 1)
      exact (stabilizerRenyiEntropy_eq_zero_iff (by norm_num) _).mpr
        (isStabilizerState_tensorState hplus (isStabilizerState_zeroState 0))
    have hlb := sre_sub_le_amortizedSRE (by norm_num : (0 : ℝ) ≤ 2) Gate.phaseT
      (tensorState plusState (zeroState 0))
    rw [actGate_tensor, actGate_one, stabilizerRenyiEntropy_tensorState (by norm_num),
      stabilizerRenyiEntropy_two_phaseT_plusState,
      (stabilizerRenyiEntropy_eq_zero_iff (by norm_num) _).mpr (isStabilizerState_zeroState 0),
      add_zero, h0, sub_zero] at hlb
    exact hlb

end Papers.arxiv_2409_06659
