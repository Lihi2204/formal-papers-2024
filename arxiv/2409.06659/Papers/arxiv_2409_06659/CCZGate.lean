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

public import Papers.arxiv_2409_06659.TGate

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amortized 2-Stabilizer Rényi Entropy of `CCZ` and `CCR_z(θ)` Moment (Appendix D)

Formalizes Appendix D of `arXiv:2409.06659`:
* Lemma `lem:P4096>=0` (`main.tex:1067-1073`): positive semidefiniteness of the 3-qubit 4-copy
  operator `8 ∑_{P, Q, R ∈ {I, Z}} (P ⊗ Q ⊗ R)^{⊗ 4} - ∑_{P' ∈ P_3} P'^{⊗ 4}`.
* Lemma `lem:IZgeXY4096` (`main.tex:1075-1094`): the 3-qubit Pauli 4th-moment inequality for all
  `(3 + m)`-qubit pure states.
* Closed-form Pauli 4th moment `R_2(CCR_z(θ) |+⟩^{⊗ 3})` for all `θ : ℝ` and its specialization
  `M_2(CCZ |+⟩^{⊗ 3}) = 5 - log_2 11`.
* Appendix D Theorem (`main.tex:602, 1098-1175`): `M_2^A(CCZ) = 5 - log_2 11`, proved via the
  14-orbit symmetry decomposition of real-diagonal `CCZ` conjugation plus Cauchy-Schwarz.

## Main results

* `Papers.arxiv_2409_06659.lem_P4096_posSemidef` and
  `Papers.arxiv_2409_06659.lem_IZgeXY4096`: Lemmas `lem:P4096>=0` and `lem:IZgeXY4096`.
* `Papers.arxiv_2409_06659.pauliMoment_two_ccRz_plus3State`: exact 4th moment for `CCR_z(θ)`.
* `Papers.arxiv_2409_06659.stabilizerRenyiEntropy_two_ccz_plus3State`: `M_2(CCZ |+⟩^{⊗3})`.
* `Papers.arxiv_2409_06659.thm_amor_magic_CCZ`: `amortizedSRE 2 cczGate = 5 - Real.logb 2 11`.
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators ComplexConjugate ComplexOrder

private theorem bool_zero_eq6 : (0 : Bool) = false := rfl
private theorem bool_add_eq6 (a b : Bool) : a + b = (a ^^ b) := rfl
private theorem bool_mul_eq6 (a b : Bool) : a * b = (a && b) := rfl

private theorem sum_fin1_bool6 {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    (∑ z : Fin 1 → Bool, f z) = f (fun _ => false) + f (fun _ => true) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b)) (fun z => by
    congr 1; funext i; rw [Fin.eq_zero i]; rfl), Fintype.sum_bool, add_comm]

/-! ### Lemmas `lem:P4096>=0` and `lem:IZgeXY4096` -/

private theorem sum_nonzero_mask_fin3 (a : Fin 3 → Bool) :
    (∑ c ∈ Finset.univ.erase (0 : Fin 3 → Bool),
      ∏ j : Fin 3, (signVal (c j && a j) : ℂ)) =
    if a = 0 then (7 : ℂ) else -1 := by
  have hall : (∑ c : Fin 3 → Bool, ∏ j : Fin 3, (signVal (c j && a j) : ℂ)) =
      if a = 0 then (8 : ℂ) else 0 := by
    have hps := Fintype.prod_sum (fun (j : Fin 3) (b : Bool) => (signVal (b && a j) : ℂ))
    rw [← hps]
    simp only [Fintype.sum_bool, Bool.false_and, Bool.true_and, signVal_false, Complex.ofReal_one]
    by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte, Pi.zero_apply, bool_zero_eq6, signVal_false, Complex.ofReal_one]
      norm_num
    · rw [ite_eq_right ha]
      have hex : ∃ j : Fin 3, a j = true := by
        by_contra h; push Not at h
        apply ha; funext j; cases hj : a j <;> simp_all [bool_zero_eq6]
      rcases hex with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun c : Fin 3 → Bool => ∏ j : Fin 3, (signVal (c j && a j) : ℂ)) (Finset.mem_univ 0)
  have h0term : (∏ j : Fin 3, (signVal ((0 : Fin 3 → Bool) j && a j) : ℂ)) = 1 := by
    simp [bool_zero_eq6]
  rw [h0term, hall] at hsplit
  by_cases ha : a = 0
  · subst ha; simp only [↓reduceIte] at hsplit ⊢
    linear_combination hsplit
  · rw [ite_eq_right ha] at hsplit ⊢
    linear_combination hsplit

/-- **Lemma `lem:P4096>=0`** (`main.tex:1067-1073`): the `4096 × 4096` operator
`8 ∑_{P, Q, R ∈ {I, Z}} (P ⊗ Q ⊗ R)^{⊗ 4} - ∑_{P' ∈ P_3} P'^{⊗ 4}` is positive semidefinite
(proved by decomposing it as the sum of the 7 PSD operators `matPow4_pauli_sign_posSemidef c`
for `c ∈ {0, 1}³ \ {0}`). -/
theorem lem_P4096_posSemidef :
    (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
      ((if a = 0 then (7 : ℂ) else -1) • matPow4 (hermPauli a b))).PosSemidef := by
  have heq :
      (∑ c ∈ Finset.univ.erase (0 : Fin 3 → Bool),
        ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
          (∏ j : Fin 3, (signVal (c j && a j) : ℂ)) • matPow4 (hermPauli a b)) =
      ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
        ((if a = 0 then (7 : ℂ) else -1) • matPow4 (hermPauli a b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul, sum_nonzero_mask_fin3 a]
  rw [← heq]
  have hsum_psd : ∀ s : Finset (Fin 3 → Bool),
      (∑ c ∈ s, ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
        (∏ j : Fin 3, (signVal (c j && a j) : ℂ)) • matPow4 (hermPauli a b)).PosSemidef := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]
      exact Matrix.PosSemidef.zero
    | insert c s hc ih =>
      rw [Finset.sum_insert hc]
      exact (matPow4_pauli_sign_posSemidef c).add ih
  exact hsum_psd _

/-- **Lemma `lem:IZgeXY4096`** (`main.tex:1075-1094`): for any `(3 + m)`-qubit pure state `|ψ⟩`,
`∑_{P_3 ∈ P_3} (8 δ_{P_3 ∈ {I, Z}^{⊗3}} - 1) ∑_{P ∈ P_m} ⟨ψ| P_3 ⊗ P |ψ⟩^4 ≥ 0`. -/
theorem lem_IZgeXY4096 {m : ℕ} (ψ : PureState (3 + m)) :
    0 ≤ ∑ a₁ : Fin 3 → Bool, ∑ b₁ : Fin 3 → Bool,
      (if a₁ = 0 then (7 : ℝ) else -1) *
        ∑ a₂ : Fin m → Bool, ∑ b₂ : Fin m → Bool,
          (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4 := by
  have hmask : ∀ c : Fin 3 → Bool,
      0 ≤ ∑ a₁ : Fin 3 → Bool, ∑ b₁ : Fin 3 → Bool,
        (∏ j : Fin 3, (signVal (c j && a₁ j) : ℝ)) *
          ∑ a₂ : Fin m → Bool, ∑ b₂ : Fin m → Bool,
            (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4 := by
    intro c
    let c' : Fin (3 + m) → Bool := Fin.append c (fun _ : Fin m => false)
    have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (matPow4_pauli_sign_posSemidef c')).2 (fun x : Fin 4 → Fin (3 + m) → Bool =>
        ∏ r : Fin 4, ψ.vec.ofLp (x r))
    have hval :
        (star (fun x : Fin 4 → Fin (3 + m) → Bool => ∏ r : Fin 4, ψ.vec.ofLp (x r)) ⬝ᵥ
          ((∑ a : Fin (3 + m) → Bool, ∑ b : Fin (3 + m) → Bool,
            (∏ j : Fin (3 + m), (signVal (c' j && a j) : ℂ)) • matPow4 (hermPauli a b)) *ᵥ
            fun x : Fin 4 → Fin (3 + m) → Bool => ∏ r : Fin 4, ψ.vec.ofLp (x r))) =
        ((∑ a₁ : Fin 3 → Bool, ∑ b₁ : Fin 3 → Bool,
          (∏ j : Fin 3, (signVal (c j && a₁ j) : ℝ)) *
            ∑ a₂ : Fin m → Bool, ∑ b₂ : Fin m → Bool,
              (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4 : ℝ) : ℂ) := by
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
        smul_eq_mul, dotProduct_matPow4_mulVec]
      have hprod_c : ∀ a : Fin (3 + m) → Bool,
          (∏ j : Fin (3 + m), (signVal (c' j && a j) : ℂ)) =
            ∏ j : Fin 3, (signVal (c j && fstBits a j) : ℂ) := by
        intro a
        rw [Fin.prod_univ_add]
        have h2 : ∀ j : Fin m, c' (Fin.natAdd 3 j) = false := fun j => by simp [c']
        simp only [h2, Bool.false_and, signVal_false, Complex.ofReal_one, Finset.prod_const_one,
          mul_one]
        refine Finset.prod_congr rfl fun j _ => by simp [c', fstBits_apply]
      simp_rw [hprod_c]
      have hinner : ∀ a b : Fin (3 + m) → Bool,
          (star ψ.vec.ofLp ⬝ᵥ (hermPauli a b *ᵥ ψ.vec.ofLp)) ^ 4 =
            ((pauliExpect ψ a b : ℝ) ^ 4 : ℂ) := by
        intro a b
        rw [← trace_pureState_mul_eq_inner, trace_pureState_mul_hermPauli_eq_ofReal]
      simp_rw [hinner]
      push_cast
      rw [← Fintype.sum_equiv (Fin.appendEquiv 3 m) _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      trans ∑ a₂ : Fin m → Bool, ∑ b₁ : Fin 3 → Bool, ∑ b₂ : Fin m → Bool,
          (∏ j : Fin 3, (signVal (c j && a₁ j) : ℂ)) *
            ((pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂) : ℂ) ^ 4)
      · refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [← Fintype.sum_equiv (Fin.appendEquiv 3 m) _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        change (∏ j : Fin 3, (signVal (c j && fstBits (Fin.append a₁ a₂) j) : ℂ)) * _ = _
        simp_rw [fstBits_append]; rfl
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => by rw [Finset.mul_sum]
    rw [hval, Complex.le_def] at hpsd
    simpa only [Complex.zero_re, Complex.ofReal_re] using hpsd.1
  have hsum_nn : 0 ≤ ∑ c ∈ Finset.univ.erase (0 : Fin 3 → Bool),
      ∑ a₁ : Fin 3 → Bool, ∑ b₁ : Fin 3 → Bool,
        (∏ j : Fin 3, (signVal (c j && a₁ j) : ℝ)) *
          ∑ a₂ : Fin m → Bool, ∑ b₂ : Fin m → Bool,
            (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4 :=
    Finset.sum_nonneg fun c _ => hmask c
  have hrew :
      (∑ c ∈ Finset.univ.erase (0 : Fin 3 → Bool),
        ∑ a₁ : Fin 3 → Bool, ∑ b₁ : Fin 3 → Bool,
          (∏ j : Fin 3, (signVal (c j && a₁ j) : ℝ)) *
            ∑ a₂ : Fin m → Bool, ∑ b₂ : Fin m → Bool,
              (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4) =
      ∑ a₁ : Fin 3 → Bool, ∑ b₁ : Fin 3 → Bool,
        (if a₁ = 0 then (7 : ℝ) else -1) *
          ∑ a₂ : Fin m → Bool, ∑ b₂ : Fin m → Bool,
            (pauliExpect ψ (Fin.append a₁ a₂) (Fin.append b₁ b₂)) ^ 4 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have hC := sum_nonzero_mask_fin3 a₁
    have hre := congrArg Complex.re hC
    simp only [Complex.re_sum] at hre
    have hre_prod : ∀ c : Fin 3 → Bool,
        (∏ j : Fin 3, (signVal (c j && a₁ j) : ℂ)).re =
          ∏ j : Fin 3, (signVal (c j && a₁ j) : ℝ) := by
      intro c
      rw [← Complex.ofReal_prod, Complex.ofReal_re]
    simp_rw [hre_prod] at hre
    rw [hre]
    split_ifs <;> simp
  rwa [hrew] at hsum_nn

/-! ### Exact `CCR_z(θ) |+⟩^{⊗ 3}` fourth moment and `M_2^A(CCZ) = 5 - log_2 11` -/

/-- The 3-qubit uniform superposition stabilizer state `|+⟩^{⊗ 3}`. -/
noncomputable def plus3State : PureState 3 :=
  actGate (tensorGate Gate.hadamard (tensorGate Gate.hadamard Gate.hadamard)) (zeroState 3)

theorem isStabilizerState_plus3State : IsStabilizerState plus3State := by
  rw [plus3State]
  exact isStabilizerState_actGate_clifford
    (tensorGate_mem_cliffordGroup hadamard_mem_cliffordGroup
      (tensorGate_mem_cliffordGroup hadamard_mem_cliffordGroup hadamard_mem_cliffordGroup))
    (isStabilizerState_zeroState 3)

theorem plus3State_apply (x : Fin 3 → Bool) :
    plus3State.vec.ofLp x = ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 := by
  have hplus_vec : ∀ y : Fin 1 → Bool,
      (actGate Gate.hadamard (zeroState 1)).vec.ofLp y = ((Real.sqrt 2 : ℂ)⁻¹) := by
    intro y
    rw [actGate_vec, zeroState_vec, unitaryEquiv_apply, mulVec, dotProduct, sum_fin1_bool6]
    have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) :=
      fun h => by simpa using congrFun h 0
    simp [ket_apply, Gate.hadamard_apply, hne]
  have hzero3 : zeroState 3 =
      tensorState (zeroState 1) (tensorState (zeroState 1) (zeroState 1)) := by
    ext y
    simp only [zeroState_vec, tensorState_vec, tensorVec_apply, ket_apply]
    let y1 : Fin 1 → Bool := fstBits (a := 1) (b := 2) y
    let y23 : Fin 2 → Bool := sndBits (a := 1) (b := 2) y
    let y2 : Fin 1 → Bool := fstBits (a := 1) (b := 1) y23
    let y3 : Fin 1 → Bool := sndBits (a := 1) (b := 1) y23
    change (if y = fun _ => false then (1 : ℂ) else 0) =
      (if y1 = fun _ => false then 1 else 0) *
        ((if y2 = fun _ => false then 1 else 0) * (if y3 = fun _ => false then 1 else 0))
    have hiff : (y = fun _ => false) ↔
        (y1 = (fun _ => false) ∧ y2 = (fun _ => false) ∧ y3 = (fun _ => false)) := by
      constructor
      · intro hy; subst hy; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨h1, h2, h3⟩
        funext i; fin_cases i
        · exact congrFun h1 0
        · exact congrFun h2 0
        · exact congrFun h3 0
    rw [if_congr hiff rfl rfl]
    by_cases h1 : y1 = fun _ => false <;>
      by_cases h2 : y2 = fun _ => false <;>
      by_cases h3 : y3 = fun _ => false <;>
      simp [h1, h2, h3]
  rw [plus3State, hzero3, actGate_tensor, actGate_tensor]
  simp only [tensorState_vec, tensorVec_apply, hplus_vec]
  ring

/-- Exact closed form for the Pauli fourth moment `R_2(CCR_z(θ) |+⟩^{⊗ 3})` for all `θ : ℝ`:
`R_2(CCR_z(θ) |+⟩^{⊗ 3}) = (1 + (7 / 256) (88 + 96 cos θ + 64 cos^2 θ + 8 cos^4 θ)) / 8`.
At `θ = π` (`CCZ`), this equals `11 / 32`, giving `M_2(CCZ |+⟩^{⊗ 3}) = 5 - log_2 11`. -/
theorem pauliMoment_two_ccRz_plus3State (θ : ℝ) :
    pauliMoment 2 (actGate (ccRzGate θ) plus3State) =
      (1 + (7 / 256 : ℝ) *
        (88 + 96 * Real.cos θ + 64 * (Real.cos θ) ^ 2 + 8 * (Real.cos θ) ^ 4)) / 8 := by
  let ψ := actGate (ccRzGate θ) plus3State
  let all1 : Fin 3 → Bool := fun _ => true
  have hall1_iff : ∀ x : Fin 3 → Bool, (x 0 && x 1 && x 2) = true ↔ x = all1 := by
    intro x
    constructor
    · intro h; funext i; fin_cases i <;>
        cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;> simp_all [all1]
    · intro h; subst h; rfl
  have hvec : ∀ x : Fin 3 → Bool,
      ψ.vec.ofLp x = ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 *
        (if x = all1 then Complex.exp (Complex.I * θ) else 1) := by
    intro x
    rw [show ψ = actGate (ccRzGate θ) plus3State from rfl, actGate_vec, unitaryEquiv_apply,
      mulVec, dotProduct, Finset.sum_eq_single x (fun z _ hz => by
        rw [ccRzGate_apply, ite_eq_right hz.symm, zero_mul]) (by simp)]
    rw [ccRzGate_apply, ite_eq_left rfl, plus3State_apply]
    by_cases hx : x = all1
    · rw [ite_eq_left hx, ite_eq_left ((hall1_iff x).mpr hx)]; ring
    · rw [ite_eq_right hx, ite_eq_right (mt (hall1_iff x).mp hx)]; ring
  have hsq8 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 * ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 = (8 : ℂ)⁻¹ := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      norm_cast; exact Real.sq_sqrt (by norm_num)
    rw [← mul_pow, ← mul_inv, ← sq, h2]; norm_num
  have hstar_s2 : star (((Real.sqrt 2 : ℂ)⁻¹) ^ 3) = ((Real.sqrt 2 : ℂ)⁻¹) ^ 3 := by
    simp [Complex.conj_ofReal]
  have hsum_sign : ∀ b : Fin 3 → Bool,
      (∑ x : Fin 3 → Bool, (signVal (b ⬝ᵥ x) : ℂ)) = if b = 0 then (8 : ℂ) else 0 := by
    intro b
    have hprod : (∑ x : Fin 3 → Bool, (signVal (b ⬝ᵥ x) : ℂ)) =
        ∏ j : Fin 3, ∑ bx : Bool, (signVal (b j && bx) : ℂ) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hs : ∀ s : Finset (Fin 3),
          (∏ j ∈ s, (signVal (b j && x j) : ℂ)) = (signVal (∑ j ∈ s, b j * x j) : ℂ) := by
        intro s; classical
        induction s using Finset.induction with
        | empty => simp [bool_zero_eq6]
        | insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, bool_add_eq6, bool_mul_eq6]
          exact_mod_cast (signVal_xor _ _).symm
      simpa [dotProduct] using (hs Finset.univ).symm
    rw [hprod]
    simp only [Fintype.sum_bool, Bool.and_false, Bool.and_true, signVal_false, Complex.ofReal_one]
    by_cases hb : b = 0
    · subst hb; simp [bool_zero_eq6]; norm_num
    · rw [ite_eq_right hb]
      have hex : ∃ j : Fin 3, b j = true := by
        by_contra h; push Not at h
        apply hb; funext j; cases hj : b j <;> simp_all [bool_zero_eq6]
      rcases hex with ⟨j, hj⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  have hphase_exp : Complex.exp (Complex.I * θ) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hphase_conj : star (Complex.exp (Complex.I * θ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hphase_norm : star (Complex.exp (Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
    rw [hphase_conj, hphase_exp]
    have h1 : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast (by rw [add_comm]; exact Real.sin_sq_add_cos_sq θ)
    calc ((Real.cos θ : ℂ) - Complex.I * Real.sin θ) * (Real.cos θ + Complex.I * Real.sin θ)
        = (Real.cos θ : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin θ : ℂ) ^ 2 := by ring
      _ = (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = 1 := h1
  -- Compute `(pauliExpect ψ a b)^4` in closed form for every `(a, b)`!
  have hexp4 : ∀ a b : Fin 3 → Bool,
      (pauliExpect ψ a b) ^ 4 =
        if a = 0 then (if b = 0 then 1 else 0)
        else if b = 0 then ((3 + Real.cos θ) / 4) ^ 4
        else if a ⬝ᵥ b = false then ((1 - Real.cos θ) / 4) ^ 4
        else (Real.sin θ / 4) ^ 4 := by
    intro a b
    have htrC : (pauliExpect ψ a b : ℂ) =
        (8 : ℂ)⁻¹ * Complex.I ^ bitOverlapCount a b *
          ∑ x : Fin 3 → Bool, (signVal (b ⬝ᵥ x) : ℂ) *
            (star (if x + a = all1 then Complex.exp (Complex.I * θ) else 1) *
              (if x = all1 then Complex.exp (Complex.I * θ) else 1)) := by
      rw [← trace_pureState_mul_hermPauli_eq_ofReal, trace_pureState_mul_eq_inner]
      simp only [dotProduct, mulVec, Pi.star_apply]
      have hrow : ∀ y : Fin 3 → Bool,
          (∑ x : Fin 3 → Bool, hermPauli a b y x * ψ.vec.ofLp x) =
            Complex.I ^ bitOverlapCount a b * (signVal (b ⬝ᵥ (y + a)) : ℂ) *
              ψ.vec.ofLp (y + a) := by
        intro y
        rw [Finset.sum_eq_single (y + a) (fun x _ hx => by
          rw [hermPauli_apply, ite_eq_right hx, zero_mul]) (by simp)]
        rw [hermPauli_apply, ite_eq_left rfl]
      simp_rw [hrow]
      let eAdd : (Fin 3 → Bool) ≃ (Fin 3 → Bool) := Equiv.addRight a
      rw [Fintype.sum_equiv eAdd _
        (fun x : Fin 3 → Bool =>
          star (ψ.vec.ofLp (x + a)) *
            (Complex.I ^ bitOverlapCount a b * (signVal (b ⬝ᵥ x) : ℂ) * ψ.vec.ofLp x))
        (fun y => by simp [eAdd])]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hvec (x + a), hvec x, star_mul', hstar_s2]
      calc ((Real.sqrt 2 : ℂ)⁻¹ ^ 3 *
            star (if x + a = all1 then Complex.exp (Complex.I * θ) else 1)) *
            (Complex.I ^ bitOverlapCount a b * (signVal (b ⬝ᵥ x) : ℂ) *
              ((Real.sqrt 2 : ℂ)⁻¹ ^ 3 *
                if x = all1 then Complex.exp (Complex.I * θ) else 1))
          = (((Real.sqrt 2 : ℂ)⁻¹ ^ 3 * (Real.sqrt 2 : ℂ)⁻¹ ^ 3) *
              Complex.I ^ bitOverlapCount a b) *
            ((signVal (b ⬝ᵥ x) : ℂ) *
              (star (if x + a = all1 then Complex.exp (Complex.I * θ) else 1) *
                if x = all1 then Complex.exp (Complex.I * θ) else 1)) := by ring
        _ = (8 : ℂ)⁻¹ * Complex.I ^ bitOverlapCount a b *
            ((signVal (b ⬝ᵥ x) : ℂ) *
              (star (if x + a = all1 then Complex.exp (Complex.I * θ) else 1) *
                if x = all1 then Complex.exp (Complex.I * θ) else 1)) := by rw [hsq8]
    by_cases ha : a = 0
    · subst ha
      rw [ite_eq_left rfl]
      have hsimp : ∀ x : Fin 3 → Bool,
          star (if x + (0 : Fin 3 → Bool) = all1 then Complex.exp (Complex.I * θ) else 1) *
            (if x = all1 then Complex.exp (Complex.I * θ) else 1) = 1 := by
        intro x
        rw [add_zero]
        by_cases hx : x = all1
        · rw [ite_eq_left hx]; exact hphase_norm
        · rw [ite_eq_right hx]; simp
      simp_rw [hsimp, mul_one, hsum_sign, bitOverlapCount_zero_left, pow_zero, mul_one] at htrC
      by_cases hb : b = 0
      · rw [ite_eq_left hb] at htrC ⊢
        have h1 : (pauliExpect ψ 0 b : ℂ) = 1 := by rw [htrC]; norm_num
        have h1r : pauliExpect ψ 0 b = 1 := by exact_mod_cast h1
        rw [h1r]; norm_num
      · rw [ite_eq_right hb] at htrC ⊢
        have h0 : (pauliExpect ψ 0 b : ℂ) = 0 := by rw [htrC]; simp
        have h0r : pauliExpect ψ 0 b = 0 := by exact_mod_cast h0
        rw [h0r]; norm_num
    · rw [ite_eq_right ha]
      have hne_pair : all1 ≠ all1 + a := fun h => ha (by
        have := congrArg (all1 + ·) h; simpa using this.symm)
      have hsum_split :
          (∑ x : Fin 3 → Bool, (signVal (b ⬝ᵥ x) : ℂ) *
            (star (if x + a = all1 then Complex.exp (Complex.I * θ) else 1) *
              (if x = all1 then Complex.exp (Complex.I * θ) else 1))) =
          (∑ x : Fin 3 → Bool, (signVal (b ⬝ᵥ x) : ℂ)) +
            (signVal (b ⬝ᵥ all1) : ℂ) * (Complex.exp (Complex.I * θ) - 1) +
            (signVal (b ⬝ᵥ (all1 + a)) : ℂ) * (star (Complex.exp (Complex.I * θ)) - 1) := by
        have hdiff : ∀ x : Fin 3 → Bool,
            (signVal (b ⬝ᵥ x) : ℂ) *
              (star (if x + a = all1 then Complex.exp (Complex.I * θ) else 1) *
                (if x = all1 then Complex.exp (Complex.I * θ) else 1)) -
            (signVal (b ⬝ᵥ x) : ℂ) =
            (if x = all1 then (signVal (b ⬝ᵥ all1) : ℂ) * (Complex.exp (Complex.I * θ) - 1)
              else 0) +
            (if x = all1 + a then
                (signVal (b ⬝ᵥ (all1 + a)) : ℂ) * (star (Complex.exp (Complex.I * θ)) - 1)
              else 0) := by
          intro x
          by_cases h1 : x = all1
          · subst h1
            have hxa : all1 + a ≠ all1 := hne_pair.symm
            rw [ite_eq_right hxa, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne_pair]
            simp; ring
          · by_cases h2 : x = all1 + a
            · subst h2
              have hxa : (all1 + a) + a = all1 := by simp
              rw [ite_eq_left hxa, ite_eq_right h1, ite_eq_right h1, ite_eq_left rfl]
              simp; ring
            · have hxa : x + a ≠ all1 := fun h => h2 (by
                have := congrArg (· + a) h; simpa using this)
              rw [ite_eq_right hxa, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]
              simp
        have hsum_d := Finset.sum_congr (s₁ := Finset.univ) rfl fun x _ => hdiff x
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_d
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_d
        linear_combination hsum_d
      rw [hsum_split, hsum_sign] at htrC
      have hdot_add : b ⬝ᵥ (all1 + a) = ((b ⬝ᵥ all1) ^^ (a ⬝ᵥ b)) := by
        rw [dotProduct_add, dotProduct_comm a b, bool_add_eq6]
      rw [hdot_add, show (signVal ((b ⬝ᵥ all1) ^^ (a ⬝ᵥ b)) : ℂ) =
          (signVal (b ⬝ᵥ all1) : ℂ) * (signVal (a ⬝ᵥ b) : ℂ) by
        exact_mod_cast signVal_xor _ _] at htrC
      have hI_pow4 : ∀ k : ℕ, ‖(Complex.I : ℂ) ^ k‖ ^ 4 = 1 := by
        intro k; rw [norm_pow, Complex.norm_I, one_pow, one_pow]
      have hpow4_eq : (pauliExpect ψ a b) ^ 4 = ‖(pauliExpect ψ a b : ℂ)‖ ^ 4 := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          show |pauliExpect ψ a b| ^ 4 = (|pauliExpect ψ a b| ^ 2) ^ 2 by ring, sq_abs]; ring
      rw [hpow4_eq, htrC, norm_mul, norm_mul, norm_inv, Complex.norm_ofNat, mul_pow, mul_pow,
        hI_pow4, mul_one]
      by_cases hb : b = 0
      · subst hb
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have hd1 : (0 : Fin 3 → Bool) ⬝ᵥ all1 = false := by
          simp [dotProduct, bool_mul_eq6, bool_zero_eq6]
        have hd2 : a ⬝ᵥ (0 : Fin 3 → Bool) = false := by
          simp [dotProduct, bool_mul_eq6, bool_zero_eq6]
        rw [hd1, hd2, signVal_false, Complex.ofReal_one, one_mul, one_mul, one_mul,
          hphase_conj, hphase_exp]
        have hsimp : (8 : ℂ) + ((Real.cos θ : ℂ) + Complex.I * Real.sin θ - 1) +
            ((Real.cos θ : ℂ) - Complex.I * Real.sin θ - 1) =
            ((2 * (3 + Real.cos θ) : ℝ) : ℂ) := by push_cast; ring
        rw [hsimp, Complex.norm_real, Real.norm_eq_abs,
          show |2 * (3 + Real.cos θ)| ^ 4 = (2 * (3 + Real.cos θ)) ^ 4 by
            rw [show |2 * (3 + Real.cos θ)| ^ 4 = (|2 * (3 + Real.cos θ)| ^ 2) ^ 2 by ring,
              sq_abs]; ring]
        ring
      · rw [ite_eq_right hb, ite_eq_right hb, zero_add]
        by_cases hab : a ⬝ᵥ b = false
        · rw [ite_eq_left hab, hab, signVal_false, Complex.ofReal_one, mul_one,
            ← mul_add, hphase_conj, hphase_exp]
          have hsimp : ((Real.cos θ : ℂ) + Complex.I * Real.sin θ - 1) +
              ((Real.cos θ : ℂ) - Complex.I * Real.sin θ - 1) =
              ((-2 * (1 - Real.cos θ) : ℝ) : ℂ) := by push_cast; ring
          rw [hsimp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul,
            Complex.norm_real, Real.norm_eq_abs,
            show |-2 * (1 - Real.cos θ)| ^ 4 = (-2 * (1 - Real.cos θ)) ^ 4 by
              rw [show |-2 * (1 - Real.cos θ)| ^ 4 = (|-2 * (1 - Real.cos θ)| ^ 2) ^ 2 by ring,
                sq_abs]; ring]
          ring
        · have hab_t : a ⬝ᵥ b = true := by cases h : a ⬝ᵥ b <;> simp_all
          rw [ite_eq_right hab, hab_t, signVal_true, Complex.ofReal_neg, Complex.ofReal_one,
            mul_neg_one, hphase_conj, hphase_exp]
          have hsimp : (signVal (b ⬝ᵥ all1) : ℂ) *
                ((Real.cos θ : ℂ) + Complex.I * Real.sin θ - 1) +
              -(signVal (b ⬝ᵥ all1) : ℂ) *
                ((Real.cos θ : ℂ) - Complex.I * Real.sin θ - 1) =
              (signVal (b ⬝ᵥ all1) : ℂ) * (Complex.I * ((2 * Real.sin θ : ℝ) : ℂ)) := by
            push_cast; ring
          rw [hsimp, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul,
            Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            show |2 * Real.sin θ| ^ 4 = (2 * Real.sin θ) ^ 4 by
              rw [show |2 * Real.sin θ| ^ 4 = (|2 * Real.sin θ| ^ 2) ^ 2 by ring, sq_abs]; ring]
          ring
  change pauliMoment 2 ψ = _
  rw [pauliMoment_two_eq]
  simp_rw [hexp4]
  -- Evaluate the finite sum over `(a, b) : (Fin 3 → Bool) × (Fin 3 → Bool)`!
  have ha0_sum : (∑ b : Fin 3 → Bool, if b = 0 then (1 : ℝ) else 0) = 1 := by simp
  have hane_sum : ∀ a : Fin 3 → Bool, a ≠ 0 →
      (∑ b : Fin 3 → Bool,
        if b = 0 then ((3 + Real.cos θ) / 4) ^ 4
        else if a ⬝ᵥ b = false then ((1 - Real.cos θ) / 4) ^ 4
        else (Real.sin θ / 4) ^ 4) =
      ((3 + Real.cos θ) / 4) ^ 4 + 3 * ((1 - Real.cos θ) / 4) ^ 4 +
        4 * (Real.sin θ / 4) ^ 4 := by
    intro a ha
    have hcard_even : (Finset.univ.filter fun b : Fin 3 → Bool => a ⬝ᵥ b = false).card = 4 := by
      have hex : ∃ i₀ : Fin 3, a i₀ = true := by
        by_contra h; push Not at h
        apply ha; funext i; cases hi : a i <;> simp_all [bool_zero_eq6]
      rcases hex with ⟨i₀, hi₀⟩
      let eFlip : (Fin 3 → Bool) ≃ (Fin 3 → Bool) := Equiv.addRight (Pi.single i₀ true)
      have hdot_flip : ∀ b : Fin 3 → Bool, a ⬝ᵥ eFlip b = !(a ⬝ᵥ b) := by
        intro b
        have h1 : a ⬝ᵥ (b + Pi.single i₀ true) = a ⬝ᵥ b + a ⬝ᵥ Pi.single i₀ true :=
          dotProduct_add a b _
        have h2 : a ⬝ᵥ Pi.single i₀ true = true := by
          rw [dotProduct_comm, pi_single_dotProduct, hi₀]
        change a ⬝ᵥ (b + Pi.single i₀ true) = _
        rw [h1, h2, bool_add_eq6, Bool.xor_true]
      let E := Finset.univ.filter fun b : Fin 3 → Bool => a ⬝ᵥ b = false
      let O := Finset.univ.filter fun b : Fin 3 → Bool => a ⬝ᵥ b = true
      have hEO : E.card = O.card :=
        Finset.card_bij (fun b _ => eFlip b)
          (fun b hb => by
            simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            rw [hdot_flip, hb]; rfl)
          (fun _ _ _ _ h => eFlip.injective h)
          (fun b hb => ⟨eFlip.symm b, (by
            simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            have hflip := hdot_flip (eFlip.symm b)
            rw [Equiv.apply_symm_apply, hb] at hflip
            cases h : a ⬝ᵥ eFlip.symm b
            · rfl
            · rw [h] at hflip; cases hflip), Equiv.apply_symm_apply _ _⟩)
      have hunion : E.card + O.card = 8 := by
        rw [← Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_left]; intro b h1 h2
          simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rw [h1] at h2; cases h2)]
        have hu : E ∪ O = Finset.univ := by
          ext b; simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          cases a ⬝ᵥ b <;> simp
        rw [hu, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        norm_num
      change E.card = 4
      omega
    have hsplit0 := Finset.add_sum_erase Finset.univ (fun b : Fin 3 → Bool =>
      if b = 0 then ((3 + Real.cos θ) / 4) ^ 4
      else if a ⬝ᵥ b = false then ((1 - Real.cos θ) / 4) ^ 4
      else (Real.sin θ / 4) ^ 4) (Finset.mem_univ 0)
    rw [← hsplit0, ite_eq_left rfl]
    have herase : (∑ b ∈ Finset.univ.erase (0 : Fin 3 → Bool),
        if b = 0 then ((3 + Real.cos θ) / 4) ^ 4
        else if a ⬝ᵥ b = false then ((1 - Real.cos θ) / 4) ^ 4
        else (Real.sin θ / 4) ^ 4) =
        ∑ b ∈ Finset.univ.erase (0 : Fin 3 → Bool),
          if a ⬝ᵥ b = false then ((1 - Real.cos θ) / 4) ^ 4 else (Real.sin θ / 4) ^ 4 :=
      Finset.sum_congr rfl fun b hb => by rw [ite_eq_right (Finset.ne_of_mem_erase hb)]
    rw [herase, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h0even : a ⬝ᵥ (0 : Fin 3 → Bool) = false := by
      simp [dotProduct, bool_mul_eq6, bool_zero_eq6]
    have hc1 :
        ((Finset.univ.erase (0 : Fin 3 → Bool)).filter fun b => a ⬝ᵥ b = false).card = 3 := by
      have heq : ((Finset.univ.erase (0 : Fin 3 → Bool)).filter fun b => a ⬝ᵥ b = false) =
          (Finset.univ.filter fun b : Fin 3 → Bool => a ⬝ᵥ b = false).erase 0 := by
        ext b; simp [and_comm]
      rw [heq, Finset.card_erase_of_mem (by simp [h0even]), hcard_even]
    have hc2 :
        ((Finset.univ.erase (0 : Fin 3 → Bool)).filter fun b => ¬a ⬝ᵥ b = false).card = 4 := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := Finset.univ.erase (0 : Fin 3 → Bool)) (p := fun b => a ⬝ᵥ b = false)
      have hcard_er : (Finset.univ.erase (0 : Fin 3 → Bool)).card = 7 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi,
          Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        norm_num
      omega
    rw [hc1, hc2]; norm_num; ring
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0)]
  simp only [↓reduceIte]
  rw [ha0_sum]
  have hsum_nz : (∑ a ∈ Finset.univ.erase (0 : Fin 3 → Bool), ∑ b : Fin 3 → Bool,
      if a = 0 then (if b = 0 then (1 : ℝ) else 0)
      else if b = 0 then ((3 + Real.cos θ) / 4) ^ 4
      else if a ⬝ᵥ b = false then ((1 - Real.cos θ) / 4) ^ 4
      else (Real.sin θ / 4) ^ 4) =
      7 * (((3 + Real.cos θ) / 4) ^ 4 + 3 * ((1 - Real.cos θ) / 4) ^ 4 +
        4 * (Real.sin θ / 4) ^ 4) := by
    have hcongr : ∀ a ∈ Finset.univ.erase (0 : Fin 3 → Bool),
        (∑ b : Fin 3 → Bool,
          if a = 0 then (if b = 0 then (1 : ℝ) else 0)
          else if b = 0 then ((3 + Real.cos θ) / 4) ^ 4
          else if a ⬝ᵥ b = false then ((1 - Real.cos θ) / 4) ^ 4
          else (Real.sin θ / 4) ^ 4) =
        ((3 + Real.cos θ) / 4) ^ 4 + 3 * ((1 - Real.cos θ) / 4) ^ 4 +
          4 * (Real.sin θ / 4) ^ 4 := by
      intro a ha
      have hne := Finset.ne_of_mem_erase ha
      simp_rw [ite_eq_right hne]
      exact hane_sum a hne
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard7 : (Finset.univ.erase (0 : Fin 3 → Bool)).card = 7 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [hcard7]; norm_num
  rw [hsum_nz]
  have hsin2 : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := Real.sin_sq θ
  have hsin4 : (Real.sin θ) ^ 4 = (1 - (Real.cos θ) ^ 2) ^ 2 := by
    rw [show (Real.sin θ) ^ 4 = ((Real.sin θ) ^ 2) ^ 2 by ring, hsin2]
  have hpoly :
      ((3 + Real.cos θ) / 4) ^ 4 + 3 * ((1 - Real.cos θ) / 4) ^ 4 + 4 * (Real.sin θ / 4) ^ 4 =
      (1 / 256 : ℝ) * (88 + 96 * Real.cos θ + 64 * (Real.cos θ) ^ 2 + 8 * (Real.cos θ) ^ 4) := by
    rw [div_pow, div_pow, div_pow, hsin4]; ring
  rw [hpoly]; norm_num; ring

/-- Exact value `M_2(CCZ |+⟩^{⊗ 3}) = 5 - log_2 11` (`main.tex:1111`). -/
theorem stabilizerRenyiEntropy_two_ccz_plus3State :
    stabilizerRenyiEntropy 2 (actGate cczGate plus3State) = 5 - Real.logb 2 11 := by
  rw [← ccRzGate_pi, stabilizerRenyiEntropy_two_eq, pauliMoment_two_ccRz_plus3State, Real.cos_pi]
  have hval : (1 + (7 / 256 : ℝ) * (88 + 96 * (-1) + 64 * (-1) ^ 2 + 8 * (-1) ^ 4)) / 8 =
      11 / 32 := by norm_num
  rw [hval, Real.logb_div (by norm_num) (by norm_num),
    show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]
  norm_num

/-- **Appendix D Theorem** (`main.tex:602, 1098-1175`):
for the 3-qubit `CCZ` gate, `M_2^A(CCZ) = 5 - log_2 11`. -/
theorem thm_amor_magic_CCZ :
    amortizedSRE 2 cczGate = 5 - Real.logb 2 11 := by
  refine le_antisymm ?_ ?_
  · rw [amortizedSRE_le_iff (by norm_num)]
    intro m ψ
    rw [stabilizerRenyiEntropy_two_eq, stabilizerRenyiEntropy_two_eq]
    have hccz_herm : cczGate.1ᴴ = cczGate.1 := by
      ext y x; simp only [conjTranspose_apply, cczGate_apply]
      by_cases h : x = y
      · subst h; simp; cases x 0 <;> cases x 1 <;> cases x 2 <;> simp
      · simp [h, Ne.symm h]
    have hccz_trans : cczGate.1ᵀ = cczGate.1 := by
      ext y x; simp only [transpose_apply, cczGate_apply]
      by_cases h : x = y
      · subst h; simp
      · simp [h, Ne.symm h]
    have hccz_sq : cczGate.1 * cczGate.1 = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp cczGate.2
      simpa [star_eq_conjTranspose, hccz_herm] using h
    let O : (Fin 3 → Bool) → (Fin 3 → Bool) → (Fin 3 → Bool) → (Fin 3 → Bool) → ℂ :=
      fun a b a' b' => (8 : ℂ)⁻¹ * (cczGate.1 * hermPauli a b * cczGate.1 * hermPauli a' b').trace
    have hO_a : ∀ a b a' b' : Fin 3 → Bool, a' ≠ a → O a b a' b' = 0 := by
      intro a b a' b' hne
      simp only [O, mul_eq_zero]; right
      rw [Matrix.trace]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hxa : x = y + a
      · have hxa' : y ≠ x + a' := by
          intro h; apply hne
          have h1 := congrArg (y + ·) h
          rw [hxa] at h1
          have h0 : a + a' = 0 := by simpa [add_assoc] using h1.symm
          funext i
          have hi : (a i ^^ a' i) = false := congrFun h0 i
          cases ha : a i <;> cases ha' : a' i
          · rfl
          · rw [ha, ha'] at hi; cases hi
          · rw [ha, ha'] at hi; cases hi
          · rfl
        rw [hermPauli_apply, ite_eq_right hxa', mul_zero]
      · have hterm0 : (∑ j, (∑ k, cczGate.1 y k * hermPauli a b k j) * cczGate.1 j x) = 0 := by
          rw [Finset.sum_eq_single x (fun j _ hj => by
            rw [cczGate_apply, ite_eq_right hj, mul_zero]) (by simp)]
          rw [Finset.sum_eq_single y (fun k _ hk => by
            rw [cczGate_apply, ite_eq_right hk.symm, zero_mul]) (by simp)]
          rw [hermPauli_apply, ite_eq_right hxa, mul_zero, zero_mul]
        rw [hterm0, zero_mul]
    have hO_par : ∀ a b b' : Fin 3 → Bool, a ⬝ᵥ b' ≠ a ⬝ᵥ b → O a b a b' = 0 := by
      intro a b b' hne
      simp only [O, mul_eq_zero]; right
      have hT : (cczGate.1 * hermPauli a b * cczGate.1 * hermPauli a b').trace =
          -(cczGate.1 * hermPauli a b * cczGate.1 * hermPauli a b').trace := by
        have htr := Matrix.trace_transpose (cczGate.1 * hermPauli a b * cczGate.1 * hermPauli a b')
        conv_lhs => rw [← htr]
        simp only [transpose_mul, hccz_trans, hermPauli_transpose, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        have hcyc : (hermPauli a b' * (cczGate.1 * (hermPauli a b * cczGate.1))).trace =
            (cczGate.1 * hermPauli a b * cczGate.1 * hermPauli a b').trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        rw [hcyc, ← mul_assoc]
        have hneg : (signVal (a ⬝ᵥ b) : ℂ) * (signVal (a ⬝ᵥ b') : ℂ) = -1 := by
          cases h1 : a ⬝ᵥ b' <;> cases h2 : a ⬝ᵥ b <;> simp_all
        rw [hneg, neg_one_mul]
      linear_combination hT / 2
    have hO_real : ∀ a b b' : Fin 3 → Bool, star (O a b a b') = O a b a b' := by
      intro a b b'
      simp only [O, star_mul', Complex.star_def, map_inv₀, map_ofNat]
      congr 1
      rw [← Complex.star_def, ← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_mul, hccz_herm, (hermPauli_isHermitian a b).eq,
        (hermPauli_isHermitian a b').eq, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have hO_diag : ∀ b : Fin 3 → Bool,
        cczGate.1 * hermPauli 0 b * cczGate.1 = hermPauli 0 b := by
      intro b; ext y x
      simp only [Matrix.mul_apply]
      rw [Finset.sum_eq_single x (fun j _ hj => by
        rw [cczGate_apply, ite_eq_right hj, mul_zero]) (by simp)]
      rw [Finset.sum_eq_single y (fun k _ hk => by
        rw [cczGate_apply, ite_eq_right hk.symm, zero_mul]) (by simp)]
      rw [hermPauli_apply, add_zero]
      by_cases h : x = y
      · subst h; rw [ite_eq_left rfl, cczGate_apply, ite_eq_left rfl]
        cases x 0 <;> cases x 1 <;> cases x 2 <;> simp
      · rw [ite_eq_right h, mul_zero, zero_mul]
    let Orbit : (Fin 3 → Bool) → Bool → Finset (Fin 3 → Bool) :=
      fun a s => Finset.univ.filter fun b => a ⬝ᵥ b = s
    have hOrbit_card : ∀ (a : Fin 3 → Bool) (s : Bool), a ≠ 0 → (Orbit a s).card = 4 := by
      intro a s ha
      have hex : ∃ i₀ : Fin 3, a i₀ = true := by
        by_contra h; push Not at h
        apply ha; funext i; cases hi : a i <;> simp_all [bool_zero_eq6]
      rcases hex with ⟨i₀, hi₀⟩
      let eFlip : (Fin 3 → Bool) ≃ (Fin 3 → Bool) := Equiv.addRight (Pi.single i₀ true)
      have hdot_flip : ∀ b : Fin 3 → Bool, a ⬝ᵥ eFlip b = !(a ⬝ᵥ b) := by
        intro b
        have h1 : a ⬝ᵥ (b + Pi.single i₀ true) = a ⬝ᵥ b + a ⬝ᵥ Pi.single i₀ true :=
          dotProduct_add a b _
        have h2 : a ⬝ᵥ Pi.single i₀ true = true := by
          rw [dotProduct_comm, pi_single_dotProduct, hi₀]
        change a ⬝ᵥ (b + Pi.single i₀ true) = _
        rw [h1, h2, bool_add_eq6, Bool.xor_true]
      have hbi : (Orbit a s).card = (Orbit a (!s)).card :=
        Finset.card_bij (fun b _ => eFlip b)
          (fun b hb => by
            simp only [Orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            rw [hdot_flip, hb])
          (fun _ _ _ _ h => eFlip.injective h)
          (fun b hb => ⟨eFlip.symm b, by
            simp only [Orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            have := hdot_flip (eFlip.symm b)
            rw [Equiv.apply_symm_apply, hb] at this
            cases h : a ⬝ᵥ eFlip.symm b <;> cases s <;> simp_all, Equiv.apply_symm_apply _ _⟩)
      have hunion : (Orbit a s).card + (Orbit a (!s)).card = 8 := by
        rw [← Finset.card_union_of_disjoint (by
          rw [Finset.disjoint_left]; intro b h1 h2
          simp only [Orbit, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rw [h1] at h2; cases s <;> cases h2)]
        have hu : Orbit a s ∪ Orbit a (!s) = Finset.univ := by
          ext b; simp only [Orbit, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          cases a ⬝ᵥ b <;> cases s <;> simp
        rw [hu, Finset.card_univ, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        norm_num
      omega
    have hconj_orbit : ∀ (a : Fin 3 → Bool) (s : Bool) (b : Fin 3 → Bool), b ∈ Orbit a s →
        cczGate.1 * hermPauli a b * cczGate.1 =
          ∑ b' ∈ Orbit a s, O a b a b' • hermPauli a b' := by
      intro a s b hb
      have hbs : a ⬝ᵥ b = s := (Finset.mem_filter.mp hb).2
      have hexp := matrix_eq_pauli_expansion (cczGate.1 * hermPauli a b * cczGate.1)
      rw [hexp, Finset.smul_sum, Finset.sum_eq_single a (fun a' _ ha' => by
        rw [Finset.smul_sum]
        refine Finset.sum_eq_zero fun b' _ => ?_
        have h0 := hO_a a b a' b' ha'
        simp only [O, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at h0
        rw [h0, zero_smul, smul_zero]) (by simp), Finset.smul_sum]
      have hterm : ∀ b' : Fin 3 → Bool,
          ((2 ^ 3 : ℂ)⁻¹ • ((cczGate.1 * hermPauli a b * cczGate.1 * hermPauli a b').trace •
            hermPauli a b')) = O a b a b' • hermPauli a b' := by
        intro b'; rw [smul_smul]; congr 1; simp [O]; norm_num
      simp_rw [hterm]
      refine (Finset.sum_subset (Finset.subset_univ _) fun b' _ hb' => ?_).symm
      have hne : a ⬝ᵥ b' ≠ a ⬝ᵥ b := by rw [hbs]; intro h; apply hb'; simp [Orbit, h]
      rw [hO_par a b b' hne, zero_smul]
    have hO_ortho : ∀ (a : Fin 3 → Bool) (s : Bool) (b₁ b₂ : Fin 3 → Bool),
        b₁ ∈ Orbit a s → b₂ ∈ Orbit a s →
        (∑ b ∈ Orbit a s, (O a b a b₁).re * (O a b a b₂).re) = if b₁ = b₂ then 1 else 0 := by
      intro a s b₁ b₂ hb₁ hb₂
      have hsym : ∀ b b' : Fin 3 → Bool, O a b a b' = O a b' a b := by
        intro b b'; simp only [O]; congr 1
        calc (cczGate.1 * hermPauli a b * cczGate.1 * hermPauli a b').trace
            = ((cczGate.1 * hermPauli a b) * (cczGate.1 * hermPauli a b')).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((cczGate.1 * hermPauli a b') * (cczGate.1 * hermPauli a b)).trace :=
              Matrix.trace_mul_comm _ _
          _ = (cczGate.1 * hermPauli a b' * cczGate.1 * hermPauli a b).trace := by
              simp only [Matrix.mul_assoc]
      have htr : (cczGate.1 * hermPauli a b₁ * cczGate.1 *
          (cczGate.1 * hermPauli a b₂ * cczGate.1)).trace =
          if b₁ = b₂ then (8 : ℂ) else 0 := by
        have hmul : cczGate.1 * hermPauli a b₁ * cczGate.1 *
            (cczGate.1 * hermPauli a b₂ * cczGate.1) =
            cczGate.1 * (hermPauli a b₁ * hermPauli a b₂) * cczGate.1 := by
          calc cczGate.1 * hermPauli a b₁ * cczGate.1 * (cczGate.1 * hermPauli a b₂ * cczGate.1)
              = cczGate.1 * hermPauli a b₁ * (cczGate.1 * cczGate.1) *
                  hermPauli a b₂ * cczGate.1 := by simp only [Matrix.mul_assoc]
            _ = cczGate.1 * (hermPauli a b₁ * hermPauli a b₂) * cczGate.1 := by
                  rw [hccz_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [hmul, Matrix.trace_mul_cycle, hccz_sq, Matrix.one_mul, hermPauli_trace_mul]
        by_cases h : b₁ = b₂
        · subst h; simp; norm_num
        · rw [ite_eq_right (fun hp => h hp.2), ite_eq_right h]
      rw [hconj_orbit a s b₁ hb₁, hconj_orbit a s b₂ hb₂, Finset.sum_mul, Matrix.trace_sum] at htr
      have hrow : ∀ b ∈ Orbit a s,
          ((O a b₁ a b • hermPauli a b) * ∑ b' ∈ Orbit a s, O a b₂ a b' • hermPauli a b').trace =
            (8 : ℂ) * (O a b a b₁ * O a b a b₂) := by
        intro b hb
        rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single b (fun b' _ hb' => by
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
            hermPauli_trace_mul, ite_eq_right (fun hp => hb' hp.2.symm), smul_zero, smul_zero])
          (fun h => (h hb).elim)]
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          hermPauli_trace_mul, ite_eq_left ⟨rfl, rfl⟩, smul_eq_mul, smul_eq_mul, hsym b b₁,
          hsym b b₂]
        norm_num; ring
      rw [Finset.sum_congr rfl hrow, ← Finset.mul_sum] at htr
      have hO_eq_re : ∀ b b' : Fin 3 → Bool, O a b a b' = ((O a b a b').re : ℂ) := by
        intro b b'
        have him := congrArg Complex.im (hO_real a b b')
        simp only [Complex.star_def, Complex.conj_im] at him
        exact Complex.ext rfl (by simp; linarith)
      have hC : (∑ b ∈ Orbit a s, ((O a b a b₁).re * (O a b a b₂).re : ℂ)) =
          if b₁ = b₂ then (1 : ℂ) else 0 := by
        have h1 : (8 : ℂ) * (∑ b ∈ Orbit a s, ((O a b a b₁).re * (O a b a b₂).re : ℂ)) =
            (8 : ℂ) * (if b₁ = b₂ then (1 : ℂ) else 0) := by
          calc (8 : ℂ) * (∑ b ∈ Orbit a s, ((O a b a b₁).re * (O a b a b₂).re : ℂ))
              = (8 : ℂ) * (∑ b ∈ Orbit a s, O a b a b₁ * O a b a b₂) := by
                congr 1; refine Finset.sum_congr rfl fun b _ => by
                  rw [← hO_eq_re b b₁, ← hO_eq_re b b₂]
            _ = if b₁ = b₂ then (8 : ℂ) else 0 := htr
            _ = (8 : ℂ) * (if b₁ = b₂ then (1 : ℂ) else 0) := by split_ifs <;> ring
        exact mul_left_cancel₀ (by norm_num : (8 : ℂ) ≠ 0) h1
      have hre := congrArg Complex.re hC
      simp only [Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
      rw [hre]; split_ifs <;> simp
    let φ := actGate (tensorGate cczGate (1 : Gate m)) ψ
    have hfiber_bound : ∀ c d : Fin m → Bool,
        3 * (∑ a : Fin 3 → Bool, (if a = 0 then (7 : ℝ) else -1) *
            ∑ b : Fin 3 → Bool, (pauliExpect ψ (Fin.append a c) (Fin.append b d)) ^ 4) ≤
        32 * (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
          (pauliExpect φ (Fin.append a c) (Fin.append b d)) ^ 4) -
        11 * (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
          (pauliExpect ψ (Fin.append a c) (Fin.append b d)) ^ 4) := by
      intro c d
      let p : (Fin 3 → Bool) → (Fin 3 → Bool) → ℝ :=
        fun a b => pauliExpect ψ (Fin.append a c) (Fin.append b d)
      let p' : (Fin 3 → Bool) → (Fin 3 → Bool) → ℝ :=
        fun a b => pauliExpect φ (Fin.append a c) (Fin.append b d)
      have hp'_diag : ∀ b : Fin 3 → Bool, p' 0 b = p 0 b := by
        intro b
        simp only [p', p, φ, pauliExpect_actGate]
        rw [tensorGate_coe, tensorMat_conjTranspose, hermPauli_append, tensorMat_mul,
          tensorMat_mul, OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.one_mul,
          Matrix.mul_one, hccz_herm, hO_diag b, ← hermPauli_append, pauliExpect_eq_re_trace]
      have hp'_orbit : ∀ (a : Fin 3 → Bool) (s : Bool) (b : Fin 3 → Bool), b ∈ Orbit a s →
          p' a b = ∑ b' ∈ Orbit a s, (O a b a b').re * p a b' := by
        intro a s b hb
        simp only [p', p, φ, pauliExpect_actGate]
        rw [tensorGate_coe, tensorMat_conjTranspose, hermPauli_append, tensorMat_mul,
          tensorMat_mul, OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.one_mul,
          Matrix.mul_one, hccz_herm, hconj_orbit a s b hb]
        have htsum : tensorMat (∑ b' ∈ Orbit a s, O a b a b' • hermPauli a b') (hermPauli c d) =
            ∑ b' ∈ Orbit a s, O a b a b' • hermPauli (Fin.append a c) (Fin.append b' d) := by
          ext y x
          simp only [tensorMat_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            hermPauli_append, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b' _ => by ring
        rw [htsum, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          trace_pureState_mul_hermPauli_eq_ofReal, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
      have horbit_sq : ∀ (a : Fin 3 → Bool) (s : Bool),
          (∑ b ∈ Orbit a s, (p' a b) ^ 2) = ∑ b ∈ Orbit a s, (p a b) ^ 2 := by
        intro a s
        have hstep1 : (∑ b ∈ Orbit a s, (p' a b) ^ 2) =
            ∑ b₁ ∈ Orbit a s, ∑ b₂ ∈ Orbit a s,
              (∑ b ∈ Orbit a s, (O a b a b₁).re * (O a b a b₂).re) * (p a b₁ * p a b₂) := by
          calc ∑ b ∈ Orbit a s, (p' a b) ^ 2
              = ∑ b ∈ Orbit a s, (∑ b₁ ∈ Orbit a s, (O a b a b₁).re * p a b₁) *
                  (∑ b₂ ∈ Orbit a s, (O a b a b₂).re * p a b₂) :=
                Finset.sum_congr rfl fun b hb => by rw [sq, hp'_orbit a s b hb]
            _ = ∑ b ∈ Orbit a s, ∑ b₁ ∈ Orbit a s, ∑ b₂ ∈ Orbit a s,
                  ((O a b a b₁).re * (O a b a b₂).re) * (p a b₁ * p a b₂) := by
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b₂ _ => by ring
            _ = _ := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b₁ _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b₂ _ => by rw [Finset.sum_mul]
        rw [hstep1]
        refine Finset.sum_congr rfl fun b₁ hb₁ => ?_
        rw [Finset.sum_eq_single b₁ (fun b₂ hb₂ hne => by
          rw [hO_ortho a s b₁ b₂ hb₁ hb₂, ite_eq_right hne.symm, zero_mul])
          (fun h => (h hb₁).elim)]
        rw [hO_ortho a s b₁ b₁ hb₁ hb₁, ite_eq_left rfl, one_mul, sq]
      have horbit_4 : ∀ (a : Fin 3 → Bool) (s : Bool), a ≠ 0 →
          (∑ b ∈ Orbit a s, (p a b) ^ 4) ≤ 4 * (∑ b ∈ Orbit a s, (p' a b) ^ 4) := by
        intro a s ha
        have hcs := sq_sum_le_card_mul_sum_sq (s := Orbit a s) (f := fun b => (p' a b) ^ 2)
        rw [hOrbit_card a s ha, horbit_sq a s] at hcs
        have hpow4 : ∀ b, ((p' a b) ^ 2) ^ 2 = (p' a b) ^ 4 := fun b => by ring
        simp_rw [hpow4] at hcs
        have hsum4_le_sq : (∑ b ∈ Orbit a s, (p a b) ^ 4) ≤ (∑ b ∈ Orbit a s, (p a b) ^ 2) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_le_sum fun b hb => ?_
          have hsingle : (p a b) ^ 2 ≤ ∑ b' ∈ Orbit a s, (p a b') ^ 2 :=
            Finset.single_le_sum (fun _ _ => sq_nonneg _) hb
          have := mul_le_mul_of_nonneg_left hsingle (sq_nonneg (p a b))
          linarith [show (p a b) ^ 2 * (p a b) ^ 2 = (p a b) ^ 4 by ring]
        norm_num at hcs
        linarith
      have hnz_a : ∀ a : Fin 3 → Bool, a ≠ 0 →
          (∑ b : Fin 3 → Bool, (p a b) ^ 4) ≤ 4 * (∑ b : Fin 3 → Bool, (p' a b) ^ 4) := by
        intro a ha
        have hsplit : ∀ f : (Fin 3 → Bool) → ℝ,
            (∑ b : Fin 3 → Bool, f b) =
              (∑ b ∈ Orbit a false, f b) + (∑ b ∈ Orbit a true, f b) := by
          intro f
          rw [← Finset.sum_union (by
            rw [Finset.disjoint_left]; intro b h1 h2
            simp only [Orbit, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            rw [h1] at h2; cases h2)]
          have hu : Orbit a false ∪ Orbit a true = Finset.univ := by
            ext b; simp only [Orbit, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]
            cases a ⬝ᵥ b <;> simp
          rw [hu]
        rw [hsplit (fun b => (p a b) ^ 4), hsplit (fun b => (p' a b) ^ 4)]
        linarith [horbit_4 a false ha, horbit_4 a true ha]
      have ha_comb : ∀ a : Fin 3 → Bool,
          3 * ((if a = 0 then (7 : ℝ) else -1) * ∑ b : Fin 3 → Bool, (p a b) ^ 4) ≤
          32 * (∑ b : Fin 3 → Bool, (p' a b) ^ 4) - 11 * (∑ b : Fin 3 → Bool, (p a b) ^ 4) := by
        intro a
        by_cases ha : a = 0
        · subst ha
          simp only [↓reduceIte, hp'_diag]
          linarith
        · simp only [ite_eq_right ha]
          linarith [hnz_a a ha]
      have htot := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => ha_comb a
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at htot
      exact htot
    have hmom_decomp : ∀ χ : PureState (3 + m),
        pauliMoment 2 χ = (2 ^ (3 + m) : ℝ)⁻¹ *
          ∑ c : Fin m → Bool, ∑ d : Fin m → Bool,
            ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
              (pauliExpect χ (Fin.append a c) (Fin.append b d)) ^ 4 := by
      intro χ
      rw [pauliMoment_two_eq]
      congr 1
      rw [← Fintype.sum_equiv (Fin.appendEquiv 3 m) _ _ (fun _ => rfl), Fintype.sum_prod_type]
      trans ∑ a : Fin 3 → Bool, ∑ c : Fin m → Bool, ∑ b : Fin 3 → Bool, ∑ d : Fin m → Bool,
          (pauliExpect χ (Fin.append a c) (Fin.append b d)) ^ 4
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
        rw [← Fintype.sum_equiv (Fin.appendEquiv 3 m) _ _ (fun _ => rfl), Fintype.sum_prod_type]
        rfl
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        trans ∑ a : Fin 3 → Bool, ∑ d : Fin m → Bool, ∑ b : Fin 3 → Bool,
            (pauliExpect χ (Fin.append a c) (Fin.append b d)) ^ 4
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · rw [Finset.sum_comm]
    have h32ge11 : 11 * pauliMoment 2 ψ ≤ 32 * pauliMoment 2 φ := by
      rw [hmom_decomp, hmom_decomp]
      have hpos : (0 : ℝ) ≤ (2 ^ (3 + m) : ℝ)⁻¹ := by positivity
      have hsum_all := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) =>
        Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hfiber_bound c d
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_all
      have hIZ_swap :
          (∑ c : Fin m → Bool, ∑ d : Fin m → Bool,
            ∑ a : Fin 3 → Bool, (if a = 0 then (7 : ℝ) else -1) *
              ∑ b : Fin 3 → Bool, (pauliExpect ψ (Fin.append a c) (Fin.append b d)) ^ 4) =
          ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
            (if a = 0 then (7 : ℝ) else -1) *
              ∑ c : Fin m → Bool, ∑ d : Fin m → Bool,
                (pauliExpect ψ (Fin.append a c) (Fin.append b d)) ^ 4 := by
        simp_rw [Finset.mul_sum]
        trans ∑ c : Fin m → Bool, ∑ a : Fin 3 → Bool, ∑ d : Fin m → Bool, ∑ b : Fin 3 → Bool,
            (if a = 0 then (7 : ℝ) else -1) * (pauliExpect ψ (Fin.append a c) (Fin.append b d)) ^ 4
        · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          trans ∑ c : Fin m → Bool, ∑ b : Fin 3 → Bool, ∑ d : Fin m → Bool,
              (if a = 0 then (7 : ℝ) else -1) *
                (pauliExpect ψ (Fin.append a c) (Fin.append b d)) ^ 4
          · refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
          · rw [Finset.sum_comm]
      have hIZ := lem_IZgeXY4096 ψ
      rw [hIZ_swap] at hsum_all
      nlinarith
    have hratio : (11 / 32 : ℝ) * pauliMoment 2 ψ ≤ pauliMoment 2 φ := by linarith
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (mul_pos (by norm_num) (pauliMoment_pos 2 ψ)) hratio
    rw [Real.logb_mul (by norm_num) (ne_of_gt (pauliMoment_pos 2 ψ)),
      Real.logb_div (by norm_num) (by norm_num),
      show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    norm_num at hlog; linarith
  · -- Lower bound: `m = 0`, `|+⟩^{⊗ 3}`
    have h0 : stabilizerRenyiEntropy 2 (tensorState plus3State (zeroState 0)) = 0 :=
      (stabilizerRenyiEntropy_eq_zero_iff (by norm_num) _).mpr
        (isStabilizerState_tensorState isStabilizerState_plus3State
          (isStabilizerState_zeroState 0))
    have hlb := sre_sub_le_amortizedSRE (by norm_num : (0 : ℝ) ≤ 2) cczGate
      (tensorState plus3State (zeroState 0))
    rw [actGate_tensor, actGate_one, stabilizerRenyiEntropy_tensorState (by norm_num),
      stabilizerRenyiEntropy_two_ccz_plus3State,
      (stabilizerRenyiEntropy_eq_zero_iff (by norm_num) _).mpr (isStabilizerState_zeroState 0),
      add_zero, h0, sub_zero] at hlb
    exact hlb

end Papers.arxiv_2409_06659
