module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Chehade, Andrea Delgado, Shuzhou
   Wang, Zhenhua Wang, "Error estimates and higher order Trotter product formulas in
   Jordan-Banach algebras", arXiv:2412.20604v3, https://arxiv.org/abs/2412.20604, DOI:
   https://doi.org/10.1016/j.laa.2025.10.032. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.JordanBanach.JBStar

/-!
# Definitions, Operator Bounds, and Algebraic Identities for Jordan–Trotter Formulas

Foundational operator norm bounds, second-order, third-order, and recursive higher-order
Jordan–Trotter product definitions, algebraic Taylor polynomial relations, and Jordan-inverse /
Jordan-unitary preservation laws for Chehade, Delgado, S. Wang, and Z. Wang (`arXiv:2412.20604v3`):

1. **Preliminary operator norm bounds**: operator norm bounds
   `‖jordanTripleMidCLM 𝕜 a c‖ ≤ 3 * ‖a‖ * ‖c‖`, `‖quadOpCLM 𝕜 a‖ ≤ 3 * ‖a‖ ^ 2`, and
   `‖mulLeftCLM 𝕜 a‖ ≤ ‖a‖` (`uopMop_norm_bounds`), plus the special Jordan triple formula.
2. **Second-order Jordan–Trotter operators**: `trotterTarget` ($G$), `trotterJ2` ($J_2$),
   `trotterS2` ($S_2$), `trotterT2` ($T_2$), `trotterQS2Prefix` ($W_j$), `trotterQS2` ($Q_{S_2}$),
   `trotterWTilde` ($\widetilde{T}_j$), and the odd-tuple reduction `trotterS2_eq_trotterQS2`.
3. **Third-order binary formulas**: `trotterJ2Pair`, `trotterS2Pair`, `trotterS2Tilde`,
   `trotterQ3` ($Q_3$), Taylor polynomials `trotterT3O` ($T_3^o$), `trotterT3S` ($T_3^s$),
   `trotterT3STilde` ($\widetilde{T}_3^s$), `trotterT3J` ($T_3^j$), and the exact cancellation
   identity `trotterT3O_eq`.
4. **Higher-order recursive approximants and time-reversal invertibility**: `leftMulFold`,
   `nonsymmTrotterStep`, `nonsymmTrotter` ($Q_n$), `quadChainFold`, `symmTrotterStep`,
   `symmTrotter` ($\widetilde{Q}_n$), Jordan-unitary closure `isJordanUnitary_trotterS2_I_smul`,
   and Jordan-inverse symmetry `isJordanInverse_trotterS2_neg` and
   `isJordanInverse_symmTrotter_neg`.

## Main declarations

* `Papers.arxiv_2412_20604.norm_jordanTripleMidCLM_le`,
  `Papers.arxiv_2412_20604.uopMop_norm_bounds`,
  `Papers.arxiv_2412_20604.ofNormSym_jordanTriple`
* `Papers.arxiv_2412_20604.trotterTarget`, `Papers.arxiv_2412_20604.trotterJ2`,
  `Papers.arxiv_2412_20604.trotterS2`, `Papers.arxiv_2412_20604.trotterT2`,
  `Papers.arxiv_2412_20604.trotterQS2Prefix`, `Papers.arxiv_2412_20604.trotterQS2`,
  `Papers.arxiv_2412_20604.trotterWTilde`, `Papers.arxiv_2412_20604.trotterS2_eq_trotterQS2`
* `Papers.arxiv_2412_20604.trotterJ2Pair`, `Papers.arxiv_2412_20604.trotterS2Pair`,
  `Papers.arxiv_2412_20604.trotterS2Tilde`, `Papers.arxiv_2412_20604.trotterQ3`,
  `Papers.arxiv_2412_20604.trotterT3O`, `Papers.arxiv_2412_20604.trotterT3S`,
  `Papers.arxiv_2412_20604.trotterT3STilde`, `Papers.arxiv_2412_20604.trotterT3J`,
  `Papers.arxiv_2412_20604.trotterT3O_eq`
* `Papers.arxiv_2412_20604.leftMulFold`, `Papers.arxiv_2412_20604.nonsymmTrotterStep`,
  `Papers.arxiv_2412_20604.nonsymmTrotter`, `Papers.arxiv_2412_20604.quadChainFold`,
  `Papers.arxiv_2412_20604.symmTrotterStep`, `Papers.arxiv_2412_20604.symmTrotter`,
  `Papers.arxiv_2412_20604.isJordanInverse_trotterS2_neg`,
  `Papers.arxiv_2412_20604.isJordanInverse_symmTrotter_neg`,
  `Papers.arxiv_2412_20604.isJordanUnitary_trotterS2_I_smul`

## Source correspondence

* `main_20251030.tex` (`arXiv:2412.20604v3`):
  - Proposition 2.5, Eq. (2.1) — `norm_jordanTripleMidCLM_le`,
    `uopMop_norm_bounds`, `ofNormSym_jordanTriple`
  - Eqs. (3.1)–(3.5), Eqs. (3.10)–(3.11) — `trotterTarget`,
    `trotterJ2`, `trotterS2`, `trotterT2`, `trotterQS2Prefix`, `trotterQS2`, `trotterWTilde`,
    `trotterS2_eq_trotterQS2`
  - Eq. (4.1), Eq. (4.4) — `trotterQ3`, `trotterT3O_eq`
  - Eq. (4.13), Remark 4.5 — `nonsymmTrotter`, `symmTrotter`,
    `isJordanInverse_trotterS2_neg`, `isJordanInverse_symmTrotter_neg`

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Finset PaperLib PaperLib.JordanBanach PaperLib.CommJordan JordanBanach CommJordan
open scoped Nat

namespace Papers.arxiv_2412_20604

/-! ### 1. Preliminary Operator Norm Bounds and Special Jordan Triple Formula -/

/-- Operator norm bound `‖jordanTripleMidCLM 𝕜 a c‖ ≤ 3 * ‖a‖ * ‖c‖` for $U_{A, C}$ in any
non-unital Jordan–Banach algebra. -/
theorem norm_jordanTripleMidCLM_le (𝕜 : Type*) {A : Type*} [RCLike 𝕜]
    [NonUnitalJordanBanachAlgebra 𝕜 A] (a c : A) :
    ‖JordanBanach.jordanTripleMidCLM 𝕜 a c‖ ≤ 3 * ‖a‖ * ‖c‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦
    JordanBanach.norm_jordanTriple_le 𝕜 a b c

/-- Norm bounds `‖U_{a, c}‖ ≤ 3 ‖a‖ ‖c‖`, `‖U_a‖ ≤ 3 ‖a‖ ^ 2`, and `‖M_a‖ ≤ ‖a‖` in a
Jordan–Banach algebra. -/
theorem uopMop_norm_bounds (𝕜 : Type*) {A : Type*} [RCLike 𝕜]
    [NonUnitalJordanBanachAlgebra 𝕜 A] (a c : A) :
    ‖JordanBanach.jordanTripleMidCLM 𝕜 a c‖ ≤ 3 * ‖a‖ * ‖c‖ ∧
      ‖JordanBanach.quadOpCLM 𝕜 a‖ ≤ 3 * ‖a‖ ^ 2 ∧
      ‖JordanBanach.mulLeftCLM 𝕜 a‖ ≤ ‖a‖ :=
  ⟨norm_jordanTripleMidCLM_le 𝕜 a c, JordanBanach.norm_quadOpCLM_le 𝕜 a,
    JordanBanach.norm_mulLeftCLM_le 𝕜 a⟩

/-- In the special Jordan algebra `NormSymAlg R B` of an associative ring `B`, the Jordan triple
product acts as `{x, y, z} = ⅟2 • (x y z + z y x)`. -/
theorem ofNormSym_jordanTriple {R B : Type*} [CommRing R] [Invertible (2 : R)] [Ring B]
    [Module R B] [IsScalarTower R B B] [SMulCommClass R B B] (x y z : NormSymAlg R B) :
    NormSymAlg.ofNormSym (CommJordan.jordanTriple x y z) =
      ⅟(2 : R) • (NormSymAlg.ofNormSym x * NormSymAlg.ofNormSym y * NormSymAlg.ofNormSym z +
        NormSymAlg.ofNormSym z * NormSymAlg.ofNormSym y * NormSymAlg.ofNormSym x) := by
  set a := NormSymAlg.ofNormSym x
  set b := NormSymAlg.ofNormSym y
  set c := NormSymAlg.ofNormSym z
  rw [CommJordan.jordanTriple_apply, NormSymAlg.ofNormSym_sub, NormSymAlg.ofNormSym_add]
  simp only [NormSymAlg.ofNormSym_mul]
  change ⅟(2 : R) • ((⅟(2 : R) • (a * b + b * a)) * c + c * (⅟(2 : R) • (a * b + b * a))) +
      ⅟(2 : R) • ((⅟(2 : R) • (b * c + c * b)) * a + a * (⅟(2 : R) • (b * c + c * b))) -
      ⅟(2 : R) • ((⅟(2 : R) • (a * c + c * a)) * b + b * (⅟(2 : R) • (a * c + c * a))) =
    ⅟(2 : R) • (a * b * c + c * b * a)
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_add, ← smul_sub, mul_add, add_mul,
    mul_assoc]
  have hid : (a * (b * c) + b * (a * c) + (c * (a * b) + c * (b * a)) +
        (b * (c * a) + c * (b * a) + (a * (b * c) + a * (c * b))) -
        (a * (c * b) + c * (a * b) + (b * (a * c) + b * (c * a)))) =
      (2 : R) • (a * (b * c) + c * (b * a)) := by
    rw [two_smul]
    abel
  rw [hid, smul_smul, mul_assoc, invOf_mul_self, mul_one]

/-! ### 2. Second-Order Jordan–Trotter Operators -/

section SecondOrderDefs

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- Target exponential `G(z) = exp(z • ∑ k, a k)` for a finite tuple `a : Fin m → A`. -/
@[expose] def trotterTarget {m : ℕ} (a : Fin m → A) (z : 𝕜) : A :=
  JordanBanach.exp 𝕜 (z • ∑ k, a k)

/-- Definitional formula for `trotterTarget`. -/
theorem trotterTarget_def {m : ℕ} (a : Fin m → A) (z : 𝕜) :
    trotterTarget 𝕜 a z = JordanBanach.exp 𝕜 (z • ∑ k, a k) := rfl

@[simp]
theorem trotterTarget_zero (a : Fin 0 → A) (z : 𝕜) : trotterTarget 𝕜 a z = 1 := by
  simp [trotterTarget_def]

@[simp]
theorem trotterTarget_one (a : Fin 1 → A) (z : 𝕜) :
    trotterTarget 𝕜 a z = JordanBanach.exp 𝕜 (z • a 0) := by
  simp [trotterTarget_def]

@[simp]
theorem trotterTarget_two (a : Fin 2 → A) (z : 𝕜) :
    trotterTarget 𝕜 a z = JordanBanach.exp 𝕜 (z • (a 0 + a 1)) := by
  simp [trotterTarget_def, Fin.sum_univ_two]

@[simp]
theorem trotterTarget_at_zero {m : ℕ} (a : Fin m → A) : trotterTarget 𝕜 a 0 = 1 := by
  simp [trotterTarget_def]

/-- Non-symmetric second-order Jordan–Trotter product approximant
`J_2(z) = M_{exp(z a_m)} ⋯ M_{exp(z a_2)}(exp(z a_1))`. -/
@[expose] def trotterJ2 : {m : ℕ} → (Fin m → A) → 𝕜 → A
  | 0, _, _ => 1
  | 1, a, z => JordanBanach.exp 𝕜 (z • a 0)
  | k + 2, a, z =>
    JordanBanach.exp 𝕜 (z • a (Fin.last (k + 1))) *
      trotterJ2 (fun i : Fin (k + 1) ↦ a i.castSucc) z

/-- Definitional recursion for `trotterJ2`. -/
theorem trotterJ2_def : ∀ {m : ℕ} (a : Fin m → A) (z : 𝕜), trotterJ2 𝕜 a z = match m with
    | 0 => 1
    | 1 => JordanBanach.exp 𝕜 (z • a 0)
    | k + 2 => JordanBanach.exp 𝕜 (z • a (Fin.last (k + 1))) *
        trotterJ2 𝕜 (fun i : Fin (k + 1) ↦ a i.castSucc) z
  | 0, _, _ => rfl | 1, _, _ => rfl | _ + 2, _, _ => rfl

@[simp]
theorem trotterJ2_zero (a : Fin 0 → A) (z : 𝕜) : trotterJ2 𝕜 a z = 1 := rfl

@[simp]
theorem trotterJ2_one (a : Fin 1 → A) (z : 𝕜) :
    trotterJ2 𝕜 a z = JordanBanach.exp 𝕜 (z • a 0) := rfl

@[simp]
theorem trotterJ2_two (a : Fin 2 → A) (z : 𝕜) :
    trotterJ2 𝕜 a z = JordanBanach.exp 𝕜 (z • a 1) * JordanBanach.exp 𝕜 (z • a 0) := rfl

/-- Step equation for `trotterJ2` on `k + 2` elements. -/
theorem trotterJ2_add_two {k : ℕ} (a : Fin (k + 2) → A) (z : 𝕜) :
    trotterJ2 𝕜 a z = JordanBanach.exp 𝕜 (z • a (Fin.last (k + 1))) *
      trotterJ2 𝕜 (fun i : Fin (k + 1) ↦ a i.castSucc) z := rfl

@[simp]
theorem trotterJ2_at_zero {m : ℕ} (a : Fin m → A) : trotterJ2 𝕜 a 0 = 1 := by
  induction m with
  | zero => rfl
  | succ k ih => cases k with
    | zero => simp
    | succ n => rw [trotterJ2_add_two, zero_smul, JordanBanach.exp_zero, ih, one_mul]

/-- Symmetric second-order Jordan–Trotter product approximant
`S_2(z) = U_{exp((z/2) a_m)} ⋯ U_{exp((z/2) a_2)}(exp(z a_1))`. -/
@[expose] def trotterS2 : {m : ℕ} → (Fin m → A) → 𝕜 → A
  | 0, _, _ => 1
  | 1, a, z => JordanBanach.exp 𝕜 (z • a 0)
  | k + 2, a, z =>
    CommJordan.quadOp 𝕜 (JordanBanach.exp 𝕜 ((z / 2) • a (Fin.last (k + 1))))
      (trotterS2 (fun i : Fin (k + 1) ↦ a i.castSucc) z)

/-- Definitional recursion for `trotterS2`. -/
theorem trotterS2_def : ∀ {m : ℕ} (a : Fin m → A) (z : 𝕜), trotterS2 𝕜 a z = match m with
    | 0 => 1
    | 1 => JordanBanach.exp 𝕜 (z • a 0)
    | k + 2 => CommJordan.quadOp 𝕜 (JordanBanach.exp 𝕜 ((z / 2) • a (Fin.last (k + 1))))
        (trotterS2 𝕜 (fun i : Fin (k + 1) ↦ a i.castSucc) z)
  | 0, _, _ => rfl | 1, _, _ => rfl | _ + 2, _, _ => rfl

@[simp]
theorem trotterS2_zero (a : Fin 0 → A) (z : 𝕜) : trotterS2 𝕜 a z = 1 := rfl

@[simp]
theorem trotterS2_one (a : Fin 1 → A) (z : 𝕜) :
    trotterS2 𝕜 a z = JordanBanach.exp 𝕜 (z • a 0) := rfl

@[simp]
theorem trotterS2_two (a : Fin 2 → A) (z : 𝕜) :
    trotterS2 𝕜 a z =
      CommJordan.quadOp 𝕜 (JordanBanach.exp 𝕜 ((z / 2) • a 1)) (JordanBanach.exp 𝕜 (z • a 0)) :=
  rfl

/-- Step equation for `trotterS2` on `k + 2` elements. -/
theorem trotterS2_add_two {k : ℕ} (a : Fin (k + 2) → A) (z : 𝕜) :
    trotterS2 𝕜 a z = CommJordan.quadOp 𝕜 (JordanBanach.exp 𝕜 ((z / 2) • a (Fin.last (k + 1))))
      (trotterS2 𝕜 (fun i : Fin (k + 1) ↦ a i.castSucc) z) := rfl

@[simp]
theorem trotterS2_at_zero {m : ℕ} (a : Fin m → A) : trotterS2 𝕜 a 0 = 1 := by
  induction m with
  | zero => rfl
  | succ k ih => cases k with
    | zero => simp
    | succ n =>
      rw [trotterS2_add_two, zero_div, zero_smul, JordanBanach.exp_zero, ih,
        CommJordan.quadOp_one, one_apply_eq_self]

/-- Second-order Taylor polynomial `T_2(z) = 1 + z B + (z^2 / 2) B^2` where `B = ∑ k, a k`. -/
@[expose] def trotterT2 {m : ℕ} (a : Fin m → A) (z : 𝕜) : A :=
  let B := ∑ k, a k
  1 + z • B + ((2⁻¹ : 𝕜) * z ^ 2) • (B * B)

/-- Definitional formula for `trotterT2`. -/
theorem trotterT2_def {m : ℕ} (a : Fin m → A) (z : 𝕜) :
    trotterT2 𝕜 a z =
      let B := ∑ k, a k
      1 + z • B + ((2⁻¹ : 𝕜) * z ^ 2) • (B * B) := rfl

@[simp]
theorem trotterT2_zero (a : Fin 0 → A) (z : 𝕜) : trotterT2 𝕜 a z = 1 := by
  simp [trotterT2_def]

@[simp]
theorem trotterT2_at_zero {m : ℕ} (a : Fin m → A) : trotterT2 𝕜 a 0 = 1 := by
  simp [trotterT2_def]

/-- Prefix quasi-symmetric Jordan–Trotter approximant
`W_j(z) = U_{exp(z a_{2j}), exp(z a_{2j+1})} ⋯ U_{exp(z a_2), exp(z a_3)}(exp(z a_1))`
for `0 ≤ j ≤ p`. -/
@[expose] def trotterQS2Prefix {p : ℕ} (a : Fin (2 * p + 1) → A) (z : 𝕜) : (j : ℕ) → j ≤ p → A
  | 0, _ => JordanBanach.exp 𝕜 (z • a ⟨0, by omega⟩)
  | j + 1, hj =>
    CommJordan.jordanTriple
      (JordanBanach.exp 𝕜 (z • a ⟨2 * j + 1, by omega⟩))
      (trotterQS2Prefix a z j (Nat.le_of_succ_le hj))
      (JordanBanach.exp 𝕜 (z • a ⟨2 * j + 2, by omega⟩))

/-- Definitional recursion for `trotterQS2Prefix`. -/
theorem trotterQS2Prefix_def {p : ℕ} (a : Fin (2 * p + 1) → A) (z : 𝕜) :
    ∀ (j : ℕ) (hj : j ≤ p), trotterQS2Prefix 𝕜 a z j hj = match j with
      | 0 => JordanBanach.exp 𝕜 (z • a ⟨0, by omega⟩)
      | k + 1 => CommJordan.jordanTriple
          (JordanBanach.exp 𝕜 (z • a ⟨2 * k + 1, by omega⟩))
          (trotterQS2Prefix 𝕜 a z k (Nat.le_of_succ_le hj))
          (JordanBanach.exp 𝕜 (z • a ⟨2 * k + 2, by omega⟩))
  | 0, _ => rfl | _ + 1, _ => rfl

@[simp]
theorem trotterQS2Prefix_zero {p : ℕ} (a : Fin (2 * p + 1) → A) (z : 𝕜) (h0 : 0 ≤ p) :
    trotterQS2Prefix 𝕜 a z 0 h0 = JordanBanach.exp 𝕜 (z • a 0) := rfl

/-- Step equation for `trotterQS2Prefix`. -/
theorem trotterQS2Prefix_succ {p : ℕ} (a : Fin (2 * p + 1) → A) (z : 𝕜) (j : ℕ)
    (hj : j + 1 ≤ p) :
    trotterQS2Prefix 𝕜 a z (j + 1) hj =
      CommJordan.jordanTriple
        (JordanBanach.exp 𝕜 (z • a ⟨2 * j + 1, by omega⟩))
        (trotterQS2Prefix 𝕜 a z j (Nat.le_of_succ_le hj))
        (JordanBanach.exp 𝕜 (z • a ⟨2 * j + 2, by omega⟩)) := rfl

@[simp]
theorem trotterQS2Prefix_at_zero {p : ℕ} (a : Fin (2 * p + 1) → A) (j : ℕ) (hj : j ≤ p) :
    trotterQS2Prefix 𝕜 a 0 j hj = 1 := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [trotterQS2Prefix_succ, zero_smul, zero_smul, JordanBanach.exp_zero,
      ih (Nat.le_of_succ_le hj), CommJordan.jordanTriple_one_one]

/-- Quasi-symmetric second-order Jordan–Trotter product formula `Q_{S_2}(z)` for odd tuple
length `2 * p + 1`. -/
@[expose] def trotterQS2 {p : ℕ} (a : Fin (2 * p + 1) → A) (z : 𝕜) : A :=
  trotterQS2Prefix 𝕜 a z p le_rfl

/-- Definitional formula for `trotterQS2`. -/
theorem trotterQS2_def {p : ℕ} (a : Fin (2 * p + 1) → A) (z : 𝕜) :
    trotterQS2 𝕜 a z = trotterQS2Prefix 𝕜 a z p le_rfl := rfl

@[simp]
theorem trotterQS2_zero (a : Fin 1 → A) (z : 𝕜) :
    trotterQS2 𝕜 (p := 0) a z = JordanBanach.exp 𝕜 (z • a 0) := rfl

@[simp]
theorem trotterQS2_one (a : Fin 3 → A) (z : 𝕜) :
    trotterQS2 𝕜 (p := 1) a z =
      CommJordan.jordanTriple (JordanBanach.exp 𝕜 (z • a 1)) (JordanBanach.exp 𝕜 (z • a 0))
        (JordanBanach.exp 𝕜 (z • a 2)) := rfl

@[simp]
theorem trotterQS2_at_zero {p : ℕ} (a : Fin (2 * p + 1) → A) : trotterQS2 𝕜 a 0 = 1 :=
  trotterQS2Prefix_at_zero 𝕜 a p le_rfl

private lemma trotterQS2Prefix_castLE {p k : ℕ} (hk : k ≤ p) (b : Fin (2 * p + 1) → A) (z : 𝕜)
    (j : ℕ) (hj : j ≤ k) :
    trotterQS2Prefix 𝕜 b z j (hj.trans hk) =
      trotterQS2Prefix 𝕜 (fun i : Fin (2 * k + 1) ↦ b (Fin.castLE (by omega) i)) z j hj := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [trotterQS2Prefix_succ, trotterQS2Prefix_succ, ih (Nat.le_of_succ_le hj)]
    rfl

/-- Prefix second-order Taylor polynomial `\widetilde{T}_j(z)` (`0 ≤ j ≤ p`). -/
@[expose] def trotterWTilde {p : ℕ} (a : Fin (2 * p + 1) → A) (z : 𝕜) (j : ℕ) (hj : j ≤ p) : A :=
  let B := ∑ k : Fin (2 * j + 1), a ⟨k.1, by omega⟩
  1 + z • B + ((2⁻¹ : 𝕜) * z ^ 2) • (B * B)

/-- Definitional formula for `trotterWTilde`. -/
theorem trotterWTilde_def {p : ℕ} (a : Fin (2 * p + 1) → A) (z : 𝕜) (j : ℕ) (hj : j ≤ p) :
    trotterWTilde 𝕜 a z j hj =
      let B := ∑ k : Fin (2 * j + 1), a ⟨k.1, by omega⟩
      1 + z • B + ((2⁻¹ : 𝕜) * z ^ 2) • (B * B) := rfl

@[simp]
theorem trotterWTilde_self {p : ℕ} (a : Fin (2 * p + 1) → A) (z : 𝕜) (hp : p ≤ p) :
    trotterWTilde 𝕜 a z p hp = trotterT2 𝕜 a z := rfl

/-- Reduction of `trotterS2` on a `(p + 1)`-tuple `a` to `trotterQS2` on the `(2 * p + 1)`-tuple
`b` with `b 0 = a 0` and `b (2 * j + 1) = b (2 * j + 2) = (2⁻¹ : 𝕜) • a (j + 1)`. -/
theorem trotterS2_eq_trotterQS2 {p : ℕ} (a : Fin (p + 1) → A) (b : Fin (2 * p + 1) → A) (z : 𝕜)
    (h0 : b 0 = a 0)
    (hodd : ∀ j : Fin p, b ⟨2 * j.1 + 1, by omega⟩ = (2⁻¹ : 𝕜) • a j.succ)
    (heven : ∀ j : Fin p, b ⟨2 * j.1 + 2, by omega⟩ = (2⁻¹ : 𝕜) • a j.succ) :
    trotterS2 𝕜 a z = trotterQS2 𝕜 b z := by
  induction p with
  | zero => rw [trotterS2_one, trotterQS2_zero, h0]
  | succ k ih =>
    let a' : Fin (k + 1) → A := fun i ↦ a i.castSucc
    let b' : Fin (2 * k + 1) → A := fun i ↦ b (Fin.castLE (by omega) i)
    have hih := ih a' b' h0 (fun j ↦ hodd j.castSucc) (fun j ↦ heven j.castSucc)
    have hpre : trotterQS2Prefix 𝕜 b z k (Nat.le_succ k) = trotterQS2 𝕜 b' z :=
      trotterQS2Prefix_castLE 𝕜 (Nat.le_succ k) b z k le_rfl
    have hk1 : b ⟨2 * k + 1, by omega⟩ = (2⁻¹ : 𝕜) • a (Fin.last (k + 1)) :=
      hodd ⟨k, Nat.lt_succ_self k⟩
    have hk2 : b ⟨2 * k + 2, by omega⟩ = (2⁻¹ : 𝕜) • a (Fin.last (k + 1)) :=
      heven ⟨k, Nat.lt_succ_self k⟩
    have hsm : z • ((2⁻¹ : 𝕜) • a (Fin.last (k + 1))) = (z / 2) • a (Fin.last (k + 1)) := by
      rw [smul_smul, div_eq_mul_inv]
    rw [trotterS2_add_two, trotterQS2_def, trotterQS2Prefix_succ, hpre, ← hih, hk1, hk2, hsm,
      CommJordan.jordanTriple_self 𝕜]

end SecondOrderDefs

/-! ### 3. Third-Order Pair Definitions and Exact Taylor Cancellation -/

section ThirdOrderDefs

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- Binary non-symmetric second-order approximant `J_2(z) = exp(z a) * exp(z b)`. -/
@[expose] def trotterJ2Pair (a b : A) (z : 𝕜) : A :=
  JordanBanach.exp 𝕜 (z • a) * JordanBanach.exp 𝕜 (z • b)

/-- Definitional formula for `trotterJ2Pair`. -/
theorem trotterJ2Pair_def (a b : A) (z : 𝕜) :
    trotterJ2Pair 𝕜 a b z = JordanBanach.exp 𝕜 (z • a) * JordanBanach.exp 𝕜 (z • b) := rfl

@[simp]
theorem trotterJ2Pair_at_zero (a b : A) : trotterJ2Pair 𝕜 a b 0 = 1 := by
  simp [trotterJ2Pair_def]

/-- Coincidence `trotterJ2Pair 𝕜 a b z = trotterJ2 𝕜 ![a, b] z`. -/
theorem trotterJ2Pair_eq_trotterJ2 (a b : A) (z : 𝕜) :
    trotterJ2Pair 𝕜 a b z = trotterJ2 𝕜 ![a, b] z := by
  rw [trotterJ2Pair_def, trotterJ2_two, mul_comm]
  rfl

/-- Binary symmetric approximant `S_2(z) = U_{exp((z/2) a)}(exp(z b))`. -/
@[expose] def trotterS2Pair (a b : A) (z : 𝕜) : A :=
  CommJordan.quadOp 𝕜 (JordanBanach.exp 𝕜 ((z / 2) • a)) (JordanBanach.exp 𝕜 (z • b))

/-- Definitional formula for `trotterS2Pair`. -/
theorem trotterS2Pair_def (a b : A) (z : 𝕜) :
    trotterS2Pair 𝕜 a b z =
      CommJordan.quadOp 𝕜 (JordanBanach.exp 𝕜 ((z / 2) • a)) (JordanBanach.exp 𝕜 (z • b)) := rfl

@[simp]
theorem trotterS2Pair_at_zero (a b : A) : trotterS2Pair 𝕜 a b 0 = 1 := by
  simp [trotterS2Pair_def]

/-- Swapped binary symmetric approximant `\widetilde{S}_2(z) = U_{exp((z/2) b)}(exp(z a))`. -/
@[expose] def trotterS2Tilde (a b : A) (z : 𝕜) : A :=
  CommJordan.quadOp 𝕜 (JordanBanach.exp 𝕜 ((z / 2) • b)) (JordanBanach.exp 𝕜 (z • a))

/-- Definitional formula for `trotterS2Tilde`. -/
theorem trotterS2Tilde_def (a b : A) (z : 𝕜) :
    trotterS2Tilde 𝕜 a b z =
      CommJordan.quadOp 𝕜 (JordanBanach.exp 𝕜 ((z / 2) • b)) (JordanBanach.exp 𝕜 (z • a)) := rfl

@[simp]
theorem trotterS2Tilde_at_zero (a b : A) : trotterS2Tilde 𝕜 a b 0 = 1 := by
  simp [trotterS2Tilde_def]

/-- Symmetry relation `trotterS2Tilde 𝕜 a b z = trotterS2Pair 𝕜 b a z`. -/
theorem trotterS2Tilde_eq_swap (a b : A) (z : 𝕜) :
    trotterS2Tilde 𝕜 a b z = trotterS2Pair 𝕜 b a z := rfl

/-- Third-order Jordan–Trotter linear combination
`Q_3(z) = (2/3) S_2(z) + (2/3) \widetilde{S}_2(z) - (1/3) J_2(z)`. -/
@[expose] def trotterQ3 (a b : A) (z : 𝕜) : A :=
  (2 / 3 : 𝕜) • trotterS2Pair 𝕜 a b z + (2 / 3 : 𝕜) • trotterS2Tilde 𝕜 a b z -
    (1 / 3 : 𝕜) • trotterJ2Pair 𝕜 a b z

/-- Definitional formula for `trotterQ3`. -/
theorem trotterQ3_def (a b : A) (z : 𝕜) :
    trotterQ3 𝕜 a b z =
      (2 / 3 : 𝕜) • trotterS2Pair 𝕜 a b z + (2 / 3 : 𝕜) • trotterS2Tilde 𝕜 a b z -
        (1 / 3 : 𝕜) • trotterJ2Pair 𝕜 a b z := rfl

@[simp]
theorem trotterQ3_at_zero (a b : A) : trotterQ3 𝕜 a b 0 = 1 := by
  have h3 : (3 : 𝕜) ≠ 0 := by norm_num
  rw [trotterQ3_def, trotterS2Pair_at_zero, trotterS2Tilde_at_zero, trotterJ2Pair_at_zero,
    ← add_smul, ← sub_smul, show (2 / 3 : 𝕜) + 2 / 3 - 1 / 3 = 1 by field_simp [h3]; ring,
    one_smul]

/-- Third-order Taylor polynomial `T_3^o(z)` of `exp(z(a + b))`. -/
@[expose] def trotterT3O (a b : A) (z : 𝕜) : A :=
  1 + z • (a + b) + ((2⁻¹ : 𝕜) * z ^ 2) • ((a + b) * (a + b)) +
    ((6⁻¹ : 𝕜) * z ^ 3) • ((a + b) * ((a + b) * (a + b)))

/-- Definitional formula for `trotterT3O`. -/
theorem trotterT3O_def (a b : A) (z : 𝕜) :
    trotterT3O 𝕜 a b z =
      1 + z • (a + b) + ((2⁻¹ : 𝕜) * z ^ 2) • ((a + b) * (a + b)) +
        ((6⁻¹ : 𝕜) * z ^ 3) • ((a + b) * ((a + b) * (a + b))) := rfl

/-- Third-order Taylor polynomial `T_3^s(z)` of `trotterS2Pair 𝕜 a b z`. -/
@[expose] def trotterT3S (a b : A) (z : 𝕜) : A :=
  1 + z • (a + b) + ((2⁻¹ : 𝕜) * z ^ 2) • ((a + b) * (a + b)) +
    z ^ 3 • ((6⁻¹ : 𝕜) • (a * (a * a) + b * (b * b)) + (2⁻¹ : 𝕜) • (a * (b * b) + (a * b) * a))

/-- Definitional formula for `trotterT3S`. -/
theorem trotterT3S_def (a b : A) (z : 𝕜) :
    trotterT3S 𝕜 a b z =
      1 + z • (a + b) + ((2⁻¹ : 𝕜) * z ^ 2) • ((a + b) * (a + b)) +
        z ^ 3 • ((6⁻¹ : 𝕜) • (a * (a * a) + b * (b * b)) +
          (2⁻¹ : 𝕜) • (a * (b * b) + (a * b) * a)) := rfl

/-- Third-order Taylor polynomial `\widetilde{T}_3^s(z)` of `trotterS2Tilde 𝕜 a b z`. -/
@[expose] def trotterT3STilde (a b : A) (z : 𝕜) : A :=
  1 + z • (a + b) + ((2⁻¹ : 𝕜) * z ^ 2) • ((a + b) * (a + b)) +
    z ^ 3 • ((6⁻¹ : 𝕜) • (a * (a * a) + b * (b * b)) + (2⁻¹ : 𝕜) • (b * (a * a) + (b * a) * b))

/-- Definitional formula for `trotterT3STilde`. -/
theorem trotterT3STilde_def (a b : A) (z : 𝕜) :
    trotterT3STilde 𝕜 a b z =
      1 + z • (a + b) + ((2⁻¹ : 𝕜) * z ^ 2) • ((a + b) * (a + b)) +
        z ^ 3 • ((6⁻¹ : 𝕜) • (a * (a * a) + b * (b * b)) +
          (2⁻¹ : 𝕜) • (b * (a * a) + (b * a) * b)) := rfl

/-- Third-order Taylor polynomial `T_3^j(z)` of `trotterJ2Pair 𝕜 a b z`. -/
@[expose] def trotterT3J (a b : A) (z : 𝕜) : A :=
  1 + z • (a + b) + ((2⁻¹ : 𝕜) * z ^ 2) • ((a + b) * (a + b)) +
    z ^ 3 • ((6⁻¹ : 𝕜) • (a * (a * a) + b * (b * b)) + (2⁻¹ : 𝕜) • (a * (b * b) + (a * a) * b))

/-- Definitional formula for `trotterT3J`. -/
theorem trotterT3J_def (a b : A) (z : 𝕜) :
    trotterT3J 𝕜 a b z =
      1 + z • (a + b) + ((2⁻¹ : 𝕜) * z ^ 2) • ((a + b) * (a + b)) +
        z ^ 3 • ((6⁻¹ : 𝕜) • (a * (a * a) + b * (b * b)) +
          (2⁻¹ : 𝕜) • (a * (b * b) + (a * a) * b)) := rfl

/-- Swap identity `trotterT3STilde 𝕜 a b z = trotterT3S 𝕜 b a z`. -/
theorem trotterT3STilde_eq_swap (a b : A) (z : 𝕜) :
    trotterT3STilde 𝕜 a b z = trotterT3S 𝕜 b a z := by
  rw [trotterT3STilde_def, trotterT3S_def, add_comm a b, add_comm (a * (a * a)) (b * (b * b))]

/-- Exact third-order Taylor polynomial cancellation
`T_3^o(z) = (2/3) T_3^s(z) + (2/3) \widetilde{T}_3^s(z) - (1/3) T_3^j(z)`. -/
theorem trotterT3O_eq (a b : A) (z : 𝕜) :
    trotterT3O 𝕜 a b z =
      (2 / 3 : 𝕜) • trotterT3S 𝕜 a b z + (2 / 3 : 𝕜) • trotterT3STilde 𝕜 a b z -
        (1 / 3 : 𝕜) • trotterT3J 𝕜 a b z := by
  have h2 : (2 : 𝕜) ≠ 0 := by norm_num
  have h3 : (3 : 𝕜) ≠ 0 := by norm_num
  have h6 : (6 : 𝕜) ≠ 0 := by norm_num
  let T2 : A := 1 + z • (a + b) + ((2⁻¹ : 𝕜) * z ^ 2) • ((a + b) * (a + b))
  let C3 : A := (6⁻¹ : 𝕜) • ((a + b) * ((a + b) * (a + b)))
  let S3 : A := (6⁻¹ : 𝕜) • (a * (a * a) + b * (b * b)) + (2⁻¹ : 𝕜) • (a * (b * b) + (a * b) * a)
  let ST3 : A :=
    (6⁻¹ : 𝕜) • (a * (a * a) + b * (b * b)) + (2⁻¹ : 𝕜) • (b * (a * a) + (b * a) * b)
  let J3 : A := (6⁻¹ : 𝕜) • (a * (a * a) + b * (b * b)) + (2⁻¹ : 𝕜) • (a * (b * b) + (a * a) * b)
  have hcube : (a + b) * ((a + b) * (a + b)) =
      (a * (a * a) + b * (b * b)) + (a * (b * b) + b * (a * a)) +
        ((a * b) * a + (a * b) * a + ((b * a) * b + (b * a) * b)) := by
    have hsq : (a + b) * (a + b) = a * a + (a * b + a * b) + b * b := by
      simp only [add_mul, mul_add, mul_comm b a]
      abel
    have h1 : a * (a * b) = (a * b) * a := mul_comm _ _
    have h2' : b * (a * b) = (b * a) * b := by rw [mul_comm a b, mul_comm b (b * a)]
    rw [hsq, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add, h1, h2',
      mul_comm b (a * a)]
    abel
  have e0 : (2 / 3 : 𝕜) + 2 / 3 - 1 / 3 = 1 := by field_simp [h3]; ring
  have e1 : (2 / 3 : 𝕜) * 6⁻¹ + (2 / 3 : 𝕜) * 6⁻¹ - (1 / 3 : 𝕜) * 6⁻¹ = 6⁻¹ := by
    field_simp [h2, h3, h6]; ring
  have e2 : (2 / 3 : 𝕜) * 2⁻¹ - (1 / 3 : 𝕜) * 2⁻¹ = 6⁻¹ := by field_simp [h2, h3, h6]; ring
  have e3 : (2 / 3 : 𝕜) * 2⁻¹ = (6⁻¹ : 𝕜) + 6⁻¹ := by field_simp [h2, h3, h6]; ring
  have hC3 : C3 = (2 / 3 : 𝕜) • S3 + (2 / 3 : 𝕜) • ST3 - (1 / 3 : 𝕜) • J3 := by
    simp only [C3, S3, ST3, J3, hcube, mul_comm (a * a) b, smul_add, smul_smul]
    calc
      (6⁻¹ : 𝕜) • (a * (a * a)) + (6⁻¹ : 𝕜) • (b * (b * b)) +
          ((6⁻¹ : 𝕜) • (a * (b * b)) + (6⁻¹ : 𝕜) • (b * (a * a))) +
          ((6⁻¹ : 𝕜) • ((a * b) * a) + (6⁻¹ : 𝕜) • ((a * b) * a) +
            ((6⁻¹ : 𝕜) • ((b * a) * b) + (6⁻¹ : 𝕜) • ((b * a) * b)))
          = ((2 / 3 : 𝕜) * 6⁻¹ + (2 / 3 : 𝕜) * 6⁻¹ - (1 / 3 : 𝕜) * 6⁻¹) • (a * (a * a)) +
              ((2 / 3 : 𝕜) * 6⁻¹ + (2 / 3 : 𝕜) * 6⁻¹ - (1 / 3 : 𝕜) * 6⁻¹) • (b * (b * b)) +
              ((2 / 3 : 𝕜) * 2⁻¹ - (1 / 3 : 𝕜) * 2⁻¹) • (a * (b * b)) +
              ((2 / 3 : 𝕜) * 2⁻¹ - (1 / 3 : 𝕜) * 2⁻¹) • (b * (a * a)) +
              ((2 / 3 : 𝕜) * 2⁻¹) • ((a * b) * a) + ((2 / 3 : 𝕜) * 2⁻¹) • ((b * a) * b) := by
            rw [e1, e2, e3]; simp only [add_smul]; abel
      _ = _ := by simp only [add_smul, sub_smul]; abel
  have hT2 : (2 / 3 : 𝕜) • T2 + (2 / 3 : 𝕜) • T2 - (1 / 3 : 𝕜) • T2 = T2 := by
    rw [← add_smul, ← sub_smul, e0, one_smul]
  have hO : trotterT3O 𝕜 a b z = T2 + z ^ 3 • C3 := by
    rw [trotterT3O_def]
    change T2 + ((6⁻¹ : 𝕜) * z ^ 3) • _ = T2 + z ^ 3 • C3
    dsimp only [C3]
    rw [smul_smul, mul_comm (z ^ 3)]
  rw [hO, hC3, smul_sub, smul_add, smul_comm (z ^ 3) (2 / 3 : 𝕜),
    smul_comm (z ^ 3) (2 / 3 : 𝕜), smul_comm (z ^ 3) (1 / 3 : 𝕜),
    trotterT3S_def, trotterT3STilde_def, trotterT3J_def]
  change T2 + _ = (2 / 3 : 𝕜) • (T2 + z ^ 3 • S3) + (2 / 3 : 𝕜) • (T2 + z ^ 3 • ST3) -
    (1 / 3 : 𝕜) • (T2 + z ^ 3 • J3)
  simp only [smul_add]
  nth_rw 1 [← hT2]
  abel

end ThirdOrderDefs

/-! ### 4. Higher-Order Recursive Approximants and Time-Reversal Invertibility -/

section HigherOrderDefs

/-- Left-nested product `((f 0 * f 1) * ⋯) * f (r - 1)` in a magma with `1`, returning `1` at
`r = 0` and `f 0` at `r = 1`. -/
@[expose] def leftMulFold {J : Type*} [Mul J] [One J] : {r : ℕ} → (Fin r → J) → J
  | 0, _ => 1
  | 1, f => f 0
  | k + 2, f => leftMulFold (fun i : Fin (k + 1) ↦ f i.castSucc) * f (Fin.last (k + 1))

/-- Definitional recursion for `leftMulFold`. -/
theorem leftMulFold_def {J : Type*} [Mul J] [One J] :
    ∀ {r : ℕ} (f : Fin r → J), leftMulFold f = match r with
      | 0 => 1
      | 1 => f 0
      | k + 2 => leftMulFold (fun i : Fin (k + 1) ↦ f i.castSucc) * f (Fin.last (k + 1))
  | 0, _ => rfl | 1, _ => rfl | _ + 2, _ => rfl

@[simp]
theorem leftMulFold_zero {J : Type*} [Mul J] [One J] (f : Fin 0 → J) : leftMulFold f = 1 := rfl

@[simp]
theorem leftMulFold_one {J : Type*} [Mul J] [One J] (f : Fin 1 → J) : leftMulFold f = f 0 := rfl

@[simp]
theorem leftMulFold_two {J : Type*} [Mul J] [One J] (f : Fin 2 → J) :
    leftMulFold f = f 0 * f 1 := rfl

/-- Step equation for `leftMulFold` on `k + 2` factors. -/
theorem leftMulFold_add_two {J : Type*} [Mul J] [One J] {k : ℕ} (f : Fin (k + 2) → J) :
    leftMulFold f = leftMulFold (fun i : Fin (k + 1) ↦ f i.castSucc) * f (Fin.last (k + 1)) := rfl

@[simp]
theorem leftMulFold_const_one {J : Type*} [MulOneClass J] (r : ℕ) :
    leftMulFold (fun _ : Fin r ↦ (1 : J)) = 1 := by
  induction r with
  | zero => rfl
  | succ k ih => cases k with
    | zero => rfl
    | succ n => rw [leftMulFold_add_two, ih, one_mul]

/-- Single recursive non-symmetric higher-order step `t ↦ leftMulFold (fun j ↦ Q (c j * t))`. -/
@[expose] def nonsymmTrotterStep (𝕜 : Type*) {J : Type*} [Mul 𝕜] [Mul J] [One J] {r : ℕ}
    (c : Fin r → 𝕜) (Q : 𝕜 → J) (t : 𝕜) : J :=
  leftMulFold (fun j ↦ Q (c j * t))

/-- Definitional formula for `nonsymmTrotterStep`. -/
theorem nonsymmTrotterStep_def (𝕜 : Type*) {J : Type*} [Mul 𝕜] [Mul J] [One J] {r : ℕ}
    (c : Fin r → 𝕜) (Q : 𝕜 → J) (t : 𝕜) :
    nonsymmTrotterStep 𝕜 c Q t = leftMulFold (fun j ↦ Q (c j * t)) := rfl

@[simp]
theorem nonsymmTrotterStep_at_zero (𝕜 : Type*) {J : Type*} [MulZeroClass 𝕜] [MulOneClass J]
    {r : ℕ} (c : Fin r → 𝕜) {Q : 𝕜 → J} (hQ : Q 0 = 1) :
    nonsymmTrotterStep 𝕜 c Q 0 = 1 := by
  simp [nonsymmTrotterStep_def, hQ]

/-- Non-symmetric higher-order Jordan–Trotter approximant `Q_n(t)`, equal to `Q₂` for `n ≤ 2` and
constructed recursively by `nonsymmTrotterStep 𝕜 (c (k + 3))` for `n = k + 3`. -/
@[expose] def nonsymmTrotter {𝕜 J : Type*} [Mul 𝕜] [Mul J] [One J]
    (Q₂ : 𝕜 → J) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜) : ℕ → 𝕜 → J
  | 0 => Q₂
  | 1 => Q₂
  | 2 => Q₂
  | k + 3 => nonsymmTrotterStep 𝕜 (c (k + 3)) (nonsymmTrotter Q₂ r c (k + 2))

@[simp]
theorem nonsymmTrotter_zero {𝕜 J : Type*} [Mul 𝕜] [Mul J] [One J]
    (Q₂ : 𝕜 → J) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜) :
    nonsymmTrotter Q₂ r c 0 = Q₂ := rfl

@[simp]
theorem nonsymmTrotter_one {𝕜 J : Type*} [Mul 𝕜] [Mul J] [One J]
    (Q₂ : 𝕜 → J) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜) :
    nonsymmTrotter Q₂ r c 1 = Q₂ := rfl

@[simp]
theorem nonsymmTrotter_two {𝕜 J : Type*} [Mul 𝕜] [Mul J] [One J]
    (Q₂ : 𝕜 → J) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜) :
    nonsymmTrotter Q₂ r c 2 = Q₂ := rfl

/-- Base-case collapse `nonsymmTrotter Q₂ r c n = Q₂` for `n ≤ 2`. -/
theorem nonsymmTrotter_of_le_two {𝕜 J : Type*} [Mul 𝕜] [Mul J] [One J]
    (Q₂ : 𝕜 → J) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜) {n : ℕ} (hn : n ≤ 2) :
    nonsymmTrotter Q₂ r c n = Q₂ := by
  rcases Nat.le_iff_lt_or_eq.mp hn with hlt | rfl
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with rfl | rfl <;> rfl
  · rfl

/-- Recursive step equation for `nonsymmTrotter` at `k + 3`. -/
theorem nonsymmTrotter_add_three {𝕜 J : Type*} [Mul 𝕜] [Mul J] [One J]
    (Q₂ : 𝕜 → J) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜) (k : ℕ) :
    nonsymmTrotter Q₂ r c (k + 3) =
      nonsymmTrotterStep 𝕜 (c (k + 3)) (nonsymmTrotter Q₂ r c (k + 2)) := rfl

@[simp]
theorem nonsymmTrotter_at_zero {𝕜 J : Type*} [MulZeroClass 𝕜] [MulOneClass J]
    {Q₂ : 𝕜 → J} (hQ₂ : Q₂ 0 = 1) (r : ℕ → ℕ) (c : ∀ k, Fin (r k) → 𝕜) (n : ℕ) :
    nonsymmTrotter Q₂ r c n 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 2 with hn | hn
    · rw [nonsymmTrotter_of_le_two Q₂ r c hn, hQ₂]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [nonsymmTrotter_add_three, nonsymmTrotterStep_at_zero _ _ (ih (k + 2) (by omega))]

/-- Right-nested quadratic chain `quadOp 𝕜 (f (l - 1)) (⋯ (quadOp 𝕜 (f 1) (f 0)))`, returning `1`
at `l = 0` and `f 0` at `l = 1`. -/
@[expose] def quadChainFold (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J] [Module 𝕜 J]
    [SMulCommClass 𝕜 J J] : {l : ℕ} → (Fin l → J) → J
  | 0, _ => 1
  | 1, f => f 0
  | k + 2, f =>
    CommJordan.quadOp 𝕜 (f (Fin.last (k + 1)))
      (quadChainFold 𝕜 (fun i : Fin (k + 1) ↦ f i.castSucc))

@[simp]
theorem quadChainFold_zero (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J] [Module 𝕜 J]
    [SMulCommClass 𝕜 J J] (f : Fin 0 → J) : quadChainFold 𝕜 f = 1 := rfl

@[simp]
theorem quadChainFold_one (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J] [Module 𝕜 J]
    [SMulCommClass 𝕜 J J] (f : Fin 1 → J) : quadChainFold 𝕜 f = f 0 := rfl

@[simp]
theorem quadChainFold_two (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J] [Module 𝕜 J]
    [SMulCommClass 𝕜 J J] (f : Fin 2 → J) :
    quadChainFold 𝕜 f = CommJordan.quadOp 𝕜 (f 1) (f 0) := rfl

/-- Step equation for `quadChainFold` on `k + 2` factors. -/
theorem quadChainFold_add_two (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J]
    [Module 𝕜 J] [SMulCommClass 𝕜 J J] {k : ℕ} (f : Fin (k + 2) → J) :
    quadChainFold 𝕜 f = CommJordan.quadOp 𝕜 (f (Fin.last (k + 1)))
      (quadChainFold 𝕜 (fun i : Fin (k + 1) ↦ f i.castSucc)) := rfl

@[simp]
theorem quadChainFold_const_one (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J]
    [Module 𝕜 J] [SMulCommClass 𝕜 J J] (l : ℕ) :
    quadChainFold 𝕜 (fun _ : Fin l ↦ (1 : J)) = 1 := by
  induction l with
  | zero => rfl
  | succ k ih => cases k with
    | zero => rfl
    | succ n => rw [quadChainFold_add_two, ih, CommJordan.quadOp_one, one_apply_eq_self]

/-- Single recursive symmetric higher-order step `t ↦ quadChainFold 𝕜 (fun j ↦ Q (d j * t))`. -/
@[expose] def symmTrotterStep (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J] [Module 𝕜 J]
    [SMulCommClass 𝕜 J J] {l : ℕ} (d : Fin l → 𝕜) (Q : 𝕜 → J) (t : 𝕜) : J :=
  quadChainFold 𝕜 (fun j ↦ Q (d j * t))

/-- Definitional formula for `symmTrotterStep`. -/
theorem symmTrotterStep_def (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J] [Module 𝕜 J]
    [SMulCommClass 𝕜 J J] {l : ℕ} (d : Fin l → 𝕜) (Q : 𝕜 → J) (t : 𝕜) :
    symmTrotterStep 𝕜 d Q t = quadChainFold 𝕜 (fun j ↦ Q (d j * t)) := rfl

@[simp]
theorem symmTrotterStep_at_zero (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J]
    [Module 𝕜 J] [SMulCommClass 𝕜 J J] {l : ℕ} (d : Fin l → 𝕜) {Q : 𝕜 → J} (hQ : Q 0 = 1) :
    symmTrotterStep 𝕜 d Q 0 = 1 := by
  simp [symmTrotterStep_def, hQ]

/-- Symmetric higher-order Jordan–Trotter approximant `\widetilde{Q}_n(t)`, equal to `Q₂` for
`n ≤ 2` and constructed recursively by `symmTrotterStep 𝕜 (d (k + 3))` for `n = k + 3`. -/
@[expose] def symmTrotter (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J] [Module 𝕜 J]
    [SMulCommClass 𝕜 J J] (Q₂ : 𝕜 → J) (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜) : ℕ → 𝕜 → J
  | 0 => Q₂
  | 1 => Q₂
  | 2 => Q₂
  | k + 3 => symmTrotterStep 𝕜 (d (k + 3)) (symmTrotter 𝕜 Q₂ l d (k + 2))

@[simp]
theorem symmTrotter_zero (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J] [Module 𝕜 J]
    [SMulCommClass 𝕜 J J] (Q₂ : 𝕜 → J) (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜) :
    symmTrotter 𝕜 Q₂ l d 0 = Q₂ := rfl

@[simp]
theorem symmTrotter_one (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J] [Module 𝕜 J]
    [SMulCommClass 𝕜 J J] (Q₂ : 𝕜 → J) (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜) :
    symmTrotter 𝕜 Q₂ l d 1 = Q₂ := rfl

@[simp]
theorem symmTrotter_two (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J] [Module 𝕜 J]
    [SMulCommClass 𝕜 J J] (Q₂ : 𝕜 → J) (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜) :
    symmTrotter 𝕜 Q₂ l d 2 = Q₂ := rfl

/-- Base-case collapse `symmTrotter 𝕜 Q₂ l d n = Q₂` for `n ≤ 2`. -/
theorem symmTrotter_of_le_two (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J]
    [Module 𝕜 J] [SMulCommClass 𝕜 J J] (Q₂ : 𝕜 → J) (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜)
    {n : ℕ} (hn : n ≤ 2) : symmTrotter 𝕜 Q₂ l d n = Q₂ := by
  rcases Nat.le_iff_lt_or_eq.mp hn with hlt | rfl
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt) with rfl | rfl <;> rfl
  · rfl

/-- Recursive step equation for `symmTrotter` at `k + 3`. -/
theorem symmTrotter_add_three (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J]
    [Module 𝕜 J] [SMulCommClass 𝕜 J J] (Q₂ : 𝕜 → J) (l : ℕ → ℕ) (d : ∀ k, Fin (l k) → 𝕜)
    (k : ℕ) :
    symmTrotter 𝕜 Q₂ l d (k + 3) =
      symmTrotterStep 𝕜 (d (k + 3)) (symmTrotter 𝕜 Q₂ l d (k + 2)) := rfl

@[simp]
theorem symmTrotter_at_zero (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [NonAssocCommRing J]
    [Module 𝕜 J] [SMulCommClass 𝕜 J J] {Q₂ : 𝕜 → J} (hQ₂ : Q₂ 0 = 1) (l : ℕ → ℕ)
    (d : ∀ k, Fin (l k) → 𝕜) (n : ℕ) : symmTrotter 𝕜 Q₂ l d n 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n 2 with hn | hn
    · rw [symmTrotter_of_le_two 𝕜 Q₂ l d hn, hQ₂]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [symmTrotter_add_three, symmTrotterStep_at_zero 𝕜 _ (ih (k + 2) (by omega))]

/-- Propagation of `CommJordan.IsJordanInverse` along `quadChainFold`. -/
theorem isJordanInverse_quadChainFold (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [Invertible (2 : 𝕜)]
    [NonAssocCommRing J] [Module 𝕜 J] [SMulCommClass 𝕜 J J] [IsCommJordan J] {m : ℕ}
    {f g : Fin m → J} (hinv : ∀ j : Fin m, CommJordan.IsJordanInverse 𝕜 (f j) (g j)) :
    CommJordan.IsJordanInverse 𝕜 (quadChainFold 𝕜 f) (quadChainFold 𝕜 g) := by
  induction m with
  | zero => exact CommJordan.isJordanInverse_one 𝕜
  | succ k ih => cases k with
    | zero => exact hinv 0
    | succ n =>
      rw [quadChainFold_add_two, quadChainFold_add_two]
      exact (hinv (Fin.last (n + 1))).quadOp (ih fun i ↦ hinv i.castSucc)

/-- Propagation of time-reversal Jordan invertibility `Q (-t)` under `symmTrotterStep`. -/
theorem isJordanInverse_symmTrotterStep_neg (𝕜 : Type*) {J : Type*} [CommRing 𝕜]
    [Invertible (2 : 𝕜)] [NonAssocCommRing J] [Module 𝕜 J] [SMulCommClass 𝕜 J J] [IsCommJordan J]
    {m : ℕ} (d : Fin m → 𝕜) {Q : 𝕜 → J}
    (hinv : ∀ t : 𝕜, CommJordan.IsJordanInverse 𝕜 (Q t) (Q (-t))) (t : 𝕜) :
    CommJordan.IsJordanInverse 𝕜 (symmTrotterStep 𝕜 d Q t) (symmTrotterStep 𝕜 d Q (-t)) := by
  rw [symmTrotterStep_def, symmTrotterStep_def]
  exact isJordanInverse_quadChainFold 𝕜 fun j ↦ by rw [mul_neg]; exact hinv (d j * t)

/-- Time-reversal Jordan invertibility of `symmTrotter`:
whenever `Q₂ (-t)` is the Jordan inverse of `Q₂ t`, `symmTrotter 𝕜 Q₂ l d n (-t)` is the Jordan
inverse of `symmTrotter 𝕜 Q₂ l d n t` for all `n` and `t`. -/
theorem isJordanInverse_symmTrotter_neg (𝕜 : Type*) {J : Type*} [CommRing 𝕜] [Invertible (2 : 𝕜)]
    [NonAssocCommRing J] [Module 𝕜 J] [SMulCommClass 𝕜 J J] [IsCommJordan J] {Q₂ : 𝕜 → J}
    (hinv : ∀ t : 𝕜, CommJordan.IsJordanInverse 𝕜 (Q₂ t) (Q₂ (-t))) (l : ℕ → ℕ)
    (d : ∀ k, Fin (l k) → 𝕜) (n : ℕ) (t : 𝕜) :
    CommJordan.IsJordanInverse 𝕜 (symmTrotter 𝕜 Q₂ l d n t) (symmTrotter 𝕜 Q₂ l d n (-t)) := by
  induction n using Nat.strong_induction_on generalizing t with
  | ind n ih =>
    rcases le_or_gt n 2 with hn | hn
    · rw [symmTrotter_of_le_two 𝕜 Q₂ l d hn]
      exact hinv t
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [symmTrotter_add_three]
      exact isJordanInverse_symmTrotterStep_neg 𝕜 (d (k + 3))
        (fun s ↦ ih (k + 2) (by omega) s) t

/-- `trotterS2 𝕜 a (-z)` is the Jordan inverse of `trotterS2 𝕜 a z` in any unital Jordan–Banach
algebra. -/
theorem isJordanInverse_trotterS2_neg (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    {m : ℕ} (a : Fin m → A) (z : 𝕜) :
    CommJordan.IsJordanInverse 𝕜 (trotterS2 𝕜 a z) (trotterS2 𝕜 a (-z)) := by
  let _inst2 : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  induction m with
  | zero => simp
  | succ k ih => cases k with
    | zero =>
      rw [trotterS2_one, trotterS2_one, neg_smul]
      exact JordanBanach.isJordanInverse_exp_neg 𝕜 (z • a 0)
    | succ n =>
      rw [trotterS2_add_two, trotterS2_add_two, neg_div, neg_smul]
      exact (JordanBanach.isJordanInverse_exp_neg 𝕜 ((z / 2) • a (Fin.last (n + 1)))).quadOp
        (ih fun i ↦ a i.castSucc)

/-- For self-adjoint elements `a : Fin m → A` in a complex Jordan–Banach $*$-algebra with
continuous involution and any real parameter `r : ℝ`, `trotterS2 ℂ a (r * Complex.I)` is a Jordan
unitary. -/
theorem isJordanUnitary_trotterS2_I_smul {A : Type*} [JordanBanachAlgebra ℂ A] [StarRing A]
    [StarModule ℂ A] [ContinuousStar A] {m : ℕ} {a : Fin m → A}
    (ha : ∀ k, IsSelfAdjoint (a k)) (r : ℝ) :
    CommJordan.IsJordanUnitary (trotterS2 ℂ a ((r : ℂ) * Complex.I)) := by
  let _inst2 : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  induction m with
  | zero => simp
  | succ k ih => cases k with
    | zero =>
      rw [trotterS2_one]
      exact JordanBanach.isJordanUnitary_exp_real_I_smul (ha 0) r
    | succ n =>
      rw [trotterS2_add_two]
      have hdiv : ((r : ℂ) * Complex.I) / 2 = (((r / 2 : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hdiv]
      exact (JordanBanach.isJordanUnitary_exp_real_I_smul (ha (Fin.last (n + 1))) (r / 2)).quadOp ℂ
        (ih fun i ↦ ha i.castSucc)

end HigherOrderDefs

end Papers.arxiv_2412_20604

end
