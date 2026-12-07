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

public import Mathlib.Basic.ENNReal.Operations
public import Papers.arxiv_2409_06659.StabilizerRenyiBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Amortized Magic Measures, Appendix A Properties, and Proposition `prop:SMA_meqn`

Formalizes Definitions 1 and 2 (`main.tex:534-570`), all Appendix A dynamical resource-theory
properties of amortized magic (`main.tex:549-554, 702-780`), the disproof and sharp
repair of Lemma `lem:equal_dim` (`main.tex:787-810`), and Proposition `prop:SMA_meqn`
(`main.tex:576-581`) showing that `n` ancillary qubits suffice to attain the strict amortized
`α`-stabilizer Rényi entropy `M̃_α^A(U)` for all `α ≥ 0`.

## Main definitions

* `Papers.arxiv_2409_06659.MagicMeasure`: faithful, Clifford-monotone pure-state magic measure.
* `Papers.arxiv_2409_06659.amortizedMagic` and `Papers.arxiv_2409_06659.strictAmortizedMagic`:
  abstract amortized and strict amortized magic of a unitary gate `U : Gate n` in `ℝ≥0∞`.
* `Papers.arxiv_2409_06659.amortizedSRE` and `Papers.arxiv_2409_06659.strictAmortizedSRE`:
  real-valued amortized `M_α^A(U)` and strict amortized `M̃_α^A(U)` stabilizer Rényi entropies.

## Main results

* `Papers.arxiv_2409_06659.amortizedMagic_eq_zero_iff`: Faithfulness (Appendix A, Lemma 1).
* `Papers.arxiv_2409_06659.amortizedMagic_mul_le`: Subadditivity under composition
  (Lemma `lem:subadd_comp`).
* `Papers.arxiv_2409_06659.amortizedMagic_clifford_mul` and
  `Papers.arxiv_2409_06659.amortizedMagic_mul_clifford`: Clifford invariance
  (Lemma `lem:inv_clif`).
* `Papers.arxiv_2409_06659.amortizedMagic_tensor_le`: Subadditivity under tensor product
  (Appendix A, Lemma 4).
* `Papers.arxiv_2409_06659.lem_equal_dim_literal_swapped_false` and
  `Papers.arxiv_2409_06659.lem_equal_dim_repaired`: Disproof of the quantifier-swapped
  literal statement of Lemma `lem:equal_dim` and proof of its sharp repair.
* `Papers.arxiv_2409_06659.strictAmortizedSRE_eq_iSup_2n` and
  `Papers.arxiv_2409_06659.strictAmortizedSRE_attained`: Proposition `prop:SMA_meqn`.
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators ENNReal

local instance instNonemptyPureState {n : ℕ} : Nonempty (PureState n) :=
  ⟨zeroState n⟩

local instance instNonemptyStabilizerState {n : ℕ} :
    Nonempty {φ : PureState n // IsStabilizerState φ} :=
  ⟨⟨zeroState n, isStabilizerState_zeroState n⟩⟩

/-! ### Abstract pure-state magic measures and amortized magic (Definition 1 & Appendix A) -/

/-- A pure-state magic measure `M(·)` on multi-qubit pure states (`main.tex:532, 708`):
nonnegative, faithful (`M(|ψ⟩) = 0 ↔ |ψ⟩ ∈ Stab_n`), and monotone under Clifford unitaries. -/
structure MagicMeasure where
  /-- The real value of the magic measure on an `n`-qubit pure state. -/
  val : ∀ {n : ℕ}, PureState n → ℝ
  /-- Nonnegativity: `M(|ψ⟩) ≥ 0`. -/
  nonneg : ∀ {n : ℕ} (ψ : PureState n), 0 ≤ val ψ
  /-- Faithfulness: `M(|ψ⟩) = 0` iff `|ψ⟩` is a pure stabilizer state (`main.tex:532, 708`). -/
  eq_zero_iff : ∀ {n : ℕ} (ψ : PureState n), val ψ = 0 ↔ IsStabilizerState ψ
  /-- Clifford monotonicity: `M(C |ψ⟩) ≤ M(|ψ⟩)` for all `C ∈ CliffordGroup n`. -/
  clifford_mono : ∀ {n : ℕ} {C : Gate n}, C ∈ CliffordGroup n →
    ∀ ψ : PureState n, val (actGate C ψ) ≤ val ψ

theorem MagicMeasure.val_clifford (M : MagicMeasure) {n : ℕ} {C : Gate n}
    (hC : C ∈ CliffordGroup n) (ψ : PureState n) :
    M.val (actGate C ψ) = M.val ψ := by
  refine le_antisymm (M.clifford_mono hC ψ) ?_
  have h := M.clifford_mono (inv_mem hC) (actGate C ψ)
  rwa [← actGate_mul, inv_mul_cancel, actGate_one] at h

theorem MagicMeasure.val_castState (M : MagicMeasure) {n m : ℕ} (h : n = m) (ψ : PureState n) :
    M.val (castState h ψ) = M.val ψ := by
  subst h
  have heq : castState rfl ψ = ψ := by ext x; exact castState_apply rfl ψ x
  exact congrArg M.val heq

/-- The **amortized magic** `M^A(U)` of an `n`-qubit unitary `U` with respect to a pure-state
magic measure `M` (Definition 1, `main.tex:534-538`), valued in `ℝ≥0∞` so all Appendix A
properties hold without extra boundedness assumptions on `M`. -/
noncomputable def amortizedMagic (M : MagicMeasure) {n : ℕ} (U : Gate n) : ℝ≥0∞ :=
  ⨆ m : ℕ, ⨆ φ : PureState (n + m),
    ENNReal.ofReal (M.val (actGate (tensorGate U (1 : Gate m)) φ) - M.val φ)

/-- The **strict amortized magic** `M̃^A(U)` of an `n`-qubit unitary `U` with respect to `M`
(Definition 1, `main.tex:539-543`), optimizing over pure stabilizer inputs. -/
noncomputable def strictAmortizedMagic (M : MagicMeasure) {n : ℕ} (U : Gate n) : ℝ≥0∞ :=
  ⨆ m : ℕ, ⨆ φ : {φ : PureState (n + m) // IsStabilizerState φ},
    ENNReal.ofReal (M.val (actGate (tensorGate U (1 : Gate m)) φ.1))

theorem amortizedMagic_eq_iSup (M : MagicMeasure) {n : ℕ} (U : Gate n) :
    amortizedMagic M U =
      ⨆ m : ℕ, ⨆ φ : PureState (n + m),
        ENNReal.ofReal (M.val (actGate (tensorGate U (1 : Gate m)) φ) - M.val φ) := by rfl

theorem strictAmortizedMagic_le_amortizedMagic (M : MagicMeasure) {n : ℕ} (U : Gate n) :
    strictAmortizedMagic M U ≤ amortizedMagic M U := by
  refine iSup_le fun m => iSup_le fun φ => ?_
  have h0 : M.val φ.1 = 0 := (M.eq_zero_iff φ.1).mpr φ.2
  rw [← sub_zero (M.val (actGate (tensorGate U (1 : Gate m)) φ.1)), ← h0]
  exact le_iSup_of_le m (le_iSup_of_le φ.1 le_rfl)

theorem ofReal_choi_le_amortizedMagic (M : MagicMeasure) {n : ℕ} (U : Gate n) :
    ENNReal.ofReal (M.val (choiState U)) ≤ amortizedMagic M U := by
  have h0 : M.val (maxEntangledState n) = 0 :=
    (M.eq_zero_iff _).mpr (isStabilizerState_maxEntangledState n)
  rw [choiState_eq_actGate, ← sub_zero (M.val _), ← h0]
  exact le_iSup_of_le n (le_iSup_of_le (maxEntangledState n) le_rfl)

/-- **Appendix A, Lemma 1 (Faithfulness)** (`main.tex:550, 702-709`):
`M^A(U) = 0 ↔ U ∈ CliffordGroup n`. -/
theorem amortizedMagic_eq_zero_iff (M : MagicMeasure) {n : ℕ} (U : Gate n) :
    amortizedMagic M U = 0 ↔ U ∈ CliffordGroup n := by
  constructor
  · intro h0
    have hle := ofReal_choi_le_amortizedMagic M U
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    have hval0 : M.val (choiState U) = 0 := le_antisymm hle (M.nonneg _)
    exact (isStabilizerState_choi_iff_clifford U).mp ((M.eq_zero_iff _).mp hval0)
  · intro hU
    rw [amortizedMagic_eq_iSup, ← nonpos_iff_eq_zero]
    refine iSup_le fun m => iSup_le fun φ => ?_
    rw [M.val_clifford (tensorGate_mem_cliffordGroup hU (one_mem _)) φ, sub_self,
      ENNReal.ofReal_zero]

/-- Positive branch of **Faithfulness** (`main.tex:550`):
`0 < M^A(U) ↔ U ∉ CliffordGroup n`. -/
theorem amortizedMagic_pos_iff (M : MagicMeasure) {n : ℕ} (U : Gate n) :
    0 < amortizedMagic M U ↔ U ∉ CliffordGroup n := by
  rw [pos_iff_ne_zero, not_iff_not, amortizedMagic_eq_zero_iff]

/-- **Appendix A, Lemma 2 (`lem:subadd_comp`, Subadditivity under composition)**
(`main.tex:551, 711-739`): `M^A(U V) ≤ M^A(U) + M^A(V)`. -/
theorem amortizedMagic_mul_le (M : MagicMeasure) {n : ℕ} (U V : Gate n) :
    amortizedMagic M (U * V) ≤ amortizedMagic M U + amortizedMagic M V := by
  refine iSup_le fun m => iSup_le fun ψ => ?_
  let φ : PureState (n + m) := actGate (tensorGate V (1 : Gate m)) ψ
  have hcomp : actGate (tensorGate (U * V) (1 : Gate m)) ψ =
      actGate (tensorGate U (1 : Gate m)) φ := by
    rw [← actGate_mul, tensorGate_mul, mul_one]
  have hsplit : M.val (actGate (tensorGate (U * V) (1 : Gate m)) ψ) - M.val ψ =
      (M.val (actGate (tensorGate U (1 : Gate m)) φ) - M.val φ) + (M.val φ - M.val ψ) := by
    rw [hcomp]; ring
  rw [hsplit]
  calc ENNReal.ofReal ((M.val (actGate (tensorGate U (1 : Gate m)) φ) - M.val φ) +
        (M.val φ - M.val ψ))
      ≤ ENNReal.ofReal (M.val (actGate (tensorGate U (1 : Gate m)) φ) - M.val φ) +
        ENNReal.ofReal (M.val φ - M.val ψ) := ENNReal.ofReal_add_le
    _ ≤ amortizedMagic M U + amortizedMagic M V :=
        add_le_add (le_iSup_of_le m (le_iSup_of_le φ le_rfl))
          (le_iSup_of_le m (le_iSup_of_le ψ le_rfl))

/-- **Appendix A, Lemma 3 (`lem:inv_clif`, Left Clifford invariance)** (`main.tex:741-758`):
`M^A(C U) = M^A(U)` for any Clifford gate `C`. -/
theorem amortizedMagic_clifford_mul (M : MagicMeasure) {n : ℕ} {C : Gate n}
    (hC : C ∈ CliffordGroup n) (U : Gate n) :
    amortizedMagic M (C * U) = amortizedMagic M U := by
  refine le_antisymm ?_ ?_
  · calc amortizedMagic M (C * U) ≤ amortizedMagic M C + amortizedMagic M U :=
          amortizedMagic_mul_le M C U
      _ = amortizedMagic M U := by rw [(amortizedMagic_eq_zero_iff M C).mpr hC, zero_add]
  · calc amortizedMagic M U = amortizedMagic M (C⁻¹ * (C * U)) := by
          rw [← mul_assoc, inv_mul_cancel, one_mul]
      _ ≤ amortizedMagic M C⁻¹ + amortizedMagic M (C * U) :=
          amortizedMagic_mul_le M C⁻¹ (C * U)
      _ = amortizedMagic M (C * U) := by
          rw [(amortizedMagic_eq_zero_iff M C⁻¹).mpr (inv_mem hC), zero_add]

/-- Right Clifford invariance (`main.tex:554`): `M^A(U C) = M^A(U)`. -/
theorem amortizedMagic_mul_clifford (M : MagicMeasure) {n : ℕ} (U : Gate n) {C : Gate n}
    (hC : C ∈ CliffordGroup n) :
    amortizedMagic M (U * C) = amortizedMagic M U := by
  refine le_antisymm ?_ ?_
  · calc amortizedMagic M (U * C) ≤ amortizedMagic M U + amortizedMagic M C :=
          amortizedMagic_mul_le M U C
      _ = amortizedMagic M U := by rw [(amortizedMagic_eq_zero_iff M C).mpr hC, add_zero]
  · calc amortizedMagic M U = amortizedMagic M ((U * C) * C⁻¹) := by
          rw [mul_assoc, mul_inv_cancel, mul_one]
      _ ≤ amortizedMagic M (U * C) + amortizedMagic M C⁻¹ :=
          amortizedMagic_mul_le M (U * C) C⁻¹
      _ = amortizedMagic M (U * C) := by
          rw [(amortizedMagic_eq_zero_iff M C⁻¹).mpr (inv_mem hC), add_zero]

/-- Two-sided Clifford invariance (`main.tex:554`): `M^A(C₁ U C₂) = M^A(U)`. -/
theorem amortizedMagic_clifford_mul_clifford (M : MagicMeasure) {n : ℕ} {C₁ C₂ : Gate n}
    (hC₁ : C₁ ∈ CliffordGroup n) (hC₂ : C₂ ∈ CliffordGroup n) (U : Gate n) :
    amortizedMagic M (C₁ * U * C₂) = amortizedMagic M U := by
  rw [amortizedMagic_mul_clifford M _ hC₂, amortizedMagic_clifford_mul M hC₁]

private theorem actGate_tensorGate_assoc {n k m : ℕ} (U : Gate n) (φ : PureState ((n + k) + m)) :
    actGate (tensorGate (tensorGate U (1 : Gate k)) (1 : Gate m)) φ =
      castState (Nat.add_assoc n k m).symm
        (actGate (tensorGate U (1 : Gate (k + m))) (castState (Nat.add_assoc n k m) φ)) := by
  ext x
  simp only [actGate_vec, unitaryEquiv_apply, castState_apply, mulVec, dotProduct]
  let e : (Fin ((n + k) + m) → Bool) ≃ (Fin (n + (k + m)) → Bool) :=
    Equiv.arrowCongr (finCongr (Nat.add_assoc n k m)) (Equiv.refl Bool)
  refine Fintype.sum_equiv e _ _ fun w => ?_
  have hw : φ.vec.ofLp w = φ.vec.ofLp (e w ∘ Fin.cast (Nat.add_assoc n k m)) :=
    congrArg φ.vec.ofLp (funext fun i => by
      change w i = w (Fin.cast (Nat.add_assoc n k m).symm (Fin.cast (Nat.add_assoc n k m) i))
      congr 1)
  rw [hw]; congr 1
  simp only [tensorGate_coe, tensorMat_apply, OneMemClass.coe_one, Matrix.one_apply]
  have hf1 : fstBits (x ∘ Fin.cast (Nat.add_assoc n k m).symm) = fstBits (fstBits x) :=
    funext fun i => rfl
  have hf2 : fstBits (e w) = fstBits (fstBits w) :=
    funext fun i => by
      change w (Fin.cast (Nat.add_assoc n k m).symm (Fin.castAdd (k + m) i)) =
        w (Fin.castAdd m (Fin.castAdd k i))
      congr 1
  have hsnd : (sndBits (x ∘ Fin.cast (Nat.add_assoc n k m).symm) = sndBits (e w)) ↔
      (sndBits (fstBits x) = sndBits (fstBits w) ∧ sndBits x = sndBits w) := by
    constructor
    · intro h
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · have hi := congrFun h (Fin.castAdd m i)
        simp only [sndBits_apply, fstBits_apply, Function.comp_apply, e, Equiv.arrowCongr_apply,
          Equiv.refl_apply, finCongr_symm, finCongr_apply] at hi ⊢
        convert hi using 2 <;> exact Fin.ext (by simp)
      · have hi := congrFun h (Fin.natAdd k i)
        simp only [sndBits_apply, Function.comp_apply, e, Equiv.arrowCongr_apply,
          Equiv.refl_apply, finCongr_symm, finCongr_apply] at hi ⊢
        convert hi using 2 <;> exact Fin.ext (by simp; omega)
    · rintro ⟨h1, h2⟩
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have hj := congrFun h1 j
        simp only [sndBits_apply, fstBits_apply, Function.comp_apply, e, Equiv.arrowCongr_apply,
          Equiv.refl_apply, finCongr_symm, finCongr_apply] at hj ⊢
        convert hj using 2 <;> exact Fin.ext (by simp)
      · have hj := congrFun h2 j
        simp only [sndBits_apply, Function.comp_apply, e, Equiv.arrowCongr_apply,
          Equiv.refl_apply, finCongr_symm, finCongr_apply] at hj ⊢
        convert hj using 2 <;> exact Fin.ext (by simp; omega)
  rw [hf1, hf2, if_congr hsnd rfl rfl]
  by_cases h1 : sndBits (fstBits x) = sndBits (fstBits w) <;>
    by_cases h2 : sndBits x = sndBits w <;> simp [h1, h2]

theorem amortizedMagic_tensor_one_le (M : MagicMeasure) {n : ℕ} (U : Gate n) (k : ℕ) :
    amortizedMagic M (tensorGate U (1 : Gate k)) ≤ amortizedMagic M U := by
  refine iSup_le fun m => iSup_le fun φ => ?_
  let φ' : PureState (n + (k + m)) := castState (Nat.add_assoc n k m) φ
  rw [actGate_tensorGate_assoc, M.val_castState, ← M.val_castState (Nat.add_assoc n k m) φ]
  exact le_iSup_of_le (k + m) (le_iSup_of_le φ' le_rfl)

private def swapPerm (n m : ℕ) : Equiv.Perm (Fin (n + m)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin n) (Fin m))).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm m n)))

private theorem wirePermGate_swap_conj_tensorGate {n m : ℕ} (U : Gate n) (V : Gate m) :
    wirePermGate (swapPerm n m) * tensorGate U V * (wirePermGate (swapPerm n m))⁻¹ =
      castGate (Nat.add_comm m n) (tensorGate V U) := by
  apply Subtype.ext
  ext y x
  let σ := swapPerm n m
  have hW : ∀ u v : Fin (n + m) → Bool,
      (wirePermGate σ).1 u v = if u = v ∘ σ.symm then 1 else 0 :=
    fun u v => wirePermGate_apply σ u v
  have hWinv : ∀ u v : Fin (n + m) → Bool,
      (wirePermGate σ)⁻¹.1 u v = if v = u ∘ σ.symm then 1 else 0 := by
    intro u v
    change (wirePermGate σ).1ᴴ u v = _
    rw [conjTranspose_apply, hW]; split_ifs <;> simp
  simp only [Submonoid.coe_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single (x ∘ σ) (fun w _ hw => by
    rw [hWinv, ite_eq_right (fun heq => hw (by rw [heq]; funext i; simp)), mul_zero]) (by simp)]
  rw [hWinv, ite_eq_left (by funext i; simp), mul_one]
  rw [Finset.sum_eq_single (y ∘ σ) (fun w _ hw => by
    rw [hW, ite_eq_right (fun heq => hw (by rw [heq]; funext i; simp)), zero_mul]) (by simp)]
  rw [hW, ite_eq_left (by funext i; simp), one_mul]
  simp only [tensorGate_coe, castGate_coe, castMat_apply, tensorMat_apply]
  have hσ_fst : ∀ u : Fin (n + m) → Bool,
      fstBits (u ∘ σ) = sndBits (u ∘ Fin.cast (Nat.add_comm m n)) := by
    intro u; funext i
    simp only [fstBits_apply, sndBits_apply, Function.comp_apply, σ, swapPerm, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_castAdd, Equiv.sumComm_apply, Sum.swap_inl,
      finSumFinEquiv_apply_right, finCongr_apply]
  have hσ_snd : ∀ u : Fin (n + m) → Bool,
      sndBits (u ∘ σ) = fstBits (u ∘ Fin.cast (Nat.add_comm m n)) := by
    intro u; funext i
    simp only [fstBits_apply, sndBits_apply, Function.comp_apply, σ, swapPerm, Equiv.trans_apply,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumComm_apply, Sum.swap_inr,
      finSumFinEquiv_apply_left, finCongr_apply]
  rw [hσ_fst y, hσ_fst x, hσ_snd y, hσ_snd x, mul_comm]

theorem amortizedMagic_castGate (M : MagicMeasure) {n m : ℕ} (h : n = m) (U : Gate n) :
    amortizedMagic M (castGate h U) = amortizedMagic M U := by
  subst h
  have heq : castGate rfl U = U := by
    apply Subtype.ext; ext y x; rw [castGate_coe, castMat_apply]; rfl
  exact congrArg (amortizedMagic M) heq

theorem amortizedMagic_one_tensor_le (M : MagicMeasure) (k : ℕ) {n : ℕ} (V : Gate n) :
    amortizedMagic M (tensorGate (1 : Gate k) V) ≤ amortizedMagic M V := by
  have hswap := wirePermGate_swap_conj_tensorGate (1 : Gate k) V
  have hclif := wirePermGate_mem_cliffordGroup (swapPerm k n)
  calc amortizedMagic M (tensorGate (1 : Gate k) V)
      = amortizedMagic M (wirePermGate (swapPerm k n) * tensorGate (1 : Gate k) V *
          (wirePermGate (swapPerm k n))⁻¹) :=
        (amortizedMagic_clifford_mul_clifford M hclif (inv_mem hclif) _).symm
    _ = amortizedMagic M (castGate (Nat.add_comm n k) (tensorGate V (1 : Gate k))) := by
        rw [hswap]
    _ = amortizedMagic M (tensorGate V (1 : Gate k)) :=
        amortizedMagic_castGate M _ _
    _ ≤ amortizedMagic M V := amortizedMagic_tensor_one_le M V k

/-- **Appendix A, Lemma 4 (Subadditivity under tensor product)** (`main.tex:552, 761-780`):
`M^A(U ⊗ V) ≤ M^A(U) + M^A(V)`. -/
theorem amortizedMagic_tensor_le (M : MagicMeasure) {n₁ n₂ : ℕ} (U : Gate n₁) (V : Gate n₂) :
    amortizedMagic M (tensorGate U V) ≤ amortizedMagic M U + amortizedMagic M V := by
  have hdecomp : tensorGate U V = tensorGate U (1 : Gate n₂) * tensorGate (1 : Gate n₁) V := by
    rw [tensorGate_mul, mul_one, one_mul]
  rw [hdecomp]
  calc amortizedMagic M (tensorGate U (1 : Gate n₂) * tensorGate (1 : Gate n₁) V)
      ≤ amortizedMagic M (tensorGate U (1 : Gate n₂)) +
          amortizedMagic M (tensorGate (1 : Gate n₁) V) :=
        amortizedMagic_mul_le M _ _
    _ ≤ amortizedMagic M U + amortizedMagic M V :=
        add_le_add (amortizedMagic_tensor_one_le M U n₂) (amortizedMagic_one_tensor_le M n₁ V)

/-- Monotonicity under tensoring with a Clifford gate (`main.tex:554`):
`M^A(C ⊗ U) ≤ M^A(U)`. -/
theorem amortizedMagic_clifford_tensor_le (M : MagicMeasure) {n₁ n₂ : ℕ} {C : Gate n₁}
    (hC : C ∈ CliffordGroup n₁) (U : Gate n₂) :
    amortizedMagic M (tensorGate C U) ≤ amortizedMagic M U := by
  calc amortizedMagic M (tensorGate C U)
      ≤ amortizedMagic M C + amortizedMagic M U := amortizedMagic_tensor_le M C U
    _ = amortizedMagic M U := by rw [(amortizedMagic_eq_zero_iff M C).mpr hC, zero_add]

/-! ### Amortized and strict amortized `α`-stabilizer Rényi entropy (Definition 2) -/

/-- The `α`-stabilizer Rényi entropy packaged as a `MagicMeasure` for any `α ≥ 0`. -/
noncomputable def sreMagicMeasure {α : ℝ} (hα : 0 ≤ α) : MagicMeasure where
  val ψ := stabilizerRenyiEntropy α ψ
  nonneg ψ := stabilizerRenyiEntropy_nonneg hα ψ
  eq_zero_iff ψ := stabilizerRenyiEntropy_eq_zero_iff hα ψ
  clifford_mono hC ψ := le_of_eq (stabilizerRenyiEntropy_actGate_clifford α hC ψ)

/-- The **amortized `α`-stabilizer Rényi entropy** `M_α^A(U)` of an `n`-qubit unitary `U`
(Definition 2, `main.tex:561-565`). -/
noncomputable def amortizedSRE (α : ℝ) {n : ℕ} (U : Gate n) : ℝ :=
  ⨆ m : ℕ, ⨆ φ : PureState (n + m),
    (stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) φ) -
      stabilizerRenyiEntropy α φ)

/-- The **strict amortized `α`-stabilizer Rényi entropy** `M̃_α^A(U)` of an `n`-qubit unitary `U`
(Definition 2, `main.tex:566-569`). -/
noncomputable def strictAmortizedSRE (α : ℝ) {n : ℕ} (U : Gate n) : ℝ :=
  ⨆ m : ℕ, ⨆ φ : {φ : PureState (n + m) // IsStabilizerState φ},
    stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) φ.1)

private theorem bddAbove_sre_inner {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (U : Gate n) (m : ℕ) :
    BddAbove (Set.range fun φ : PureState (n + m) =>
      stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) φ) -
        stabilizerRenyiEntropy α φ) :=
  ⟨2 * (n : ℝ), by
    rintro _ ⟨φ, rfl⟩
    exact stabilizerRenyiEntropy_actGate_tensor_one_sub_le hα U φ⟩

private theorem bddAbove_sre_outer {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (U : Gate n) :
    BddAbove (Set.range fun m : ℕ =>
      ⨆ φ : PureState (n + m),
        (stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) φ) -
          stabilizerRenyiEntropy α φ)) :=
  ⟨2 * (n : ℝ), by
    rintro _ ⟨m, rfl⟩
    refine ciSup_le fun φ => stabilizerRenyiEntropy_actGate_tensor_one_sub_le hα U φ⟩

theorem sre_sub_le_amortizedSRE {α : ℝ} (hα : 0 ≤ α) {n m : ℕ} (U : Gate n)
    (φ : PureState (n + m)) :
    stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) φ) -
      stabilizerRenyiEntropy α φ ≤ amortizedSRE α U := by
  exact le_trans (le_ciSup (bddAbove_sre_inner hα U m) φ)
    (le_ciSup (bddAbove_sre_outer hα U) m)

theorem amortizedSRE_le_iff {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (U : Gate n) (B : ℝ) :
    amortizedSRE α U ≤ B ↔
      ∀ (m : ℕ) (φ : PureState (n + m)),
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) φ) -
          stabilizerRenyiEntropy α φ ≤ B := by
  constructor
  · intro hB m φ; exact (sre_sub_le_amortizedSRE hα U φ).trans hB
  · intro hB; exact ciSup_le fun m => ciSup_le fun φ => hB m φ

theorem amortizedSRE_nonneg {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (U : Gate n) :
    0 ≤ amortizedSRE α U := by
  have h0 : stabilizerRenyiEntropy α (zeroState (n + 0)) = 0 :=
    (stabilizerRenyiEntropy_eq_zero_iff hα _).mpr (isStabilizerState_zeroState _)
  have h1 := sre_sub_le_amortizedSRE hα U (zeroState (n + 0))
  have h2 := stabilizerRenyiEntropy_nonneg hα
    (actGate (tensorGate U (1 : Gate 0)) (zeroState (n + 0)))
  linarith

theorem amortizedSRE_le_two_mul {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (U : Gate n) :
    amortizedSRE α U ≤ 2 * (n : ℝ) :=
  (amortizedSRE_le_iff hα U _).mpr fun _ φ =>
    stabilizerRenyiEntropy_actGate_tensor_one_sub_le hα U φ

theorem ofReal_amortizedSRE_eq_amortizedMagic {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (U : Gate n) :
    ENNReal.ofReal (amortizedSRE α U) = amortizedMagic (sreMagicMeasure hα) U := by
  refine le_antisymm ?_ ?_
  · rw [ENNReal.ofReal_le_iff_le_toReal]
    · rw [amortizedSRE_le_iff hα]
      intro m φ
      have hle : ENNReal.ofReal (stabilizerRenyiEntropy α
            (actGate (tensorGate U (1 : Gate m)) φ) - stabilizerRenyiEntropy α φ) ≤
          amortizedMagic (sreMagicMeasure hα) U :=
        le_iSup_of_le m (le_iSup_of_le φ le_rfl)
      have hfin : amortizedMagic (sreMagicMeasure hα) U ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 2 * (n : ℝ))))
        exact iSup_le fun m' => iSup_le fun φ' =>
          ENNReal.ofReal_le_ofReal (stabilizerRenyiEntropy_actGate_tensor_one_sub_le hα U φ')
      exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
    · refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 2 * (n : ℝ))))
      exact iSup_le fun m' => iSup_le fun φ' =>
        ENNReal.ofReal_le_ofReal (stabilizerRenyiEntropy_actGate_tensor_one_sub_le hα U φ')
  · exact iSup_le fun m => iSup_le fun φ =>
      ENNReal.ofReal_le_ofReal (sre_sub_le_amortizedSRE hα U φ)

/-- Faithfulness of `M_α^A` for all `α ≥ 0` (`main.tex:572`). -/
theorem amortizedSRE_eq_zero_iff {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (U : Gate n) :
    amortizedSRE α U = 0 ↔ U ∈ CliffordGroup n := by
  rw [← amortizedMagic_eq_zero_iff (sreMagicMeasure hα) U,
    ← ofReal_amortizedSRE_eq_amortizedMagic hα U, ENNReal.ofReal_eq_zero]
  exact ⟨fun h => le_of_eq h, fun h => le_antisymm h (amortizedSRE_nonneg hα U)⟩

/-- Subadditivity of `M_α^A` under composition for all `α ≥ 0`. -/
theorem amortizedSRE_mul_le {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (U V : Gate n) :
    amortizedSRE α (U * V) ≤ amortizedSRE α U + amortizedSRE α V := by
  have h := amortizedMagic_mul_le (sreMagicMeasure hα) U V
  rw [← ofReal_amortizedSRE_eq_amortizedMagic hα, ← ofReal_amortizedSRE_eq_amortizedMagic hα,
    ← ofReal_amortizedSRE_eq_amortizedMagic hα,
    ← ENNReal.ofReal_add (amortizedSRE_nonneg hα U) (amortizedSRE_nonneg hα V)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (amortizedSRE_nonneg hα U) (amortizedSRE_nonneg hα V))).mp h

/-- Left Clifford invariance of `M_α^A` for all `α ≥ 0`. -/
theorem amortizedSRE_clifford_mul {α : ℝ} (hα : 0 ≤ α) {n : ℕ} {C : Gate n}
    (hC : C ∈ CliffordGroup n) (U : Gate n) :
    amortizedSRE α (C * U) = amortizedSRE α U := by
  have h := amortizedMagic_clifford_mul (sreMagicMeasure hα) hC U
  rw [← ofReal_amortizedSRE_eq_amortizedMagic hα, ← ofReal_amortizedSRE_eq_amortizedMagic hα] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (amortizedSRE_nonneg hα _) (amortizedSRE_nonneg hα _)).mp h

/-- Right Clifford invariance of `M_α^A` for all `α ≥ 0`. -/
theorem amortizedSRE_mul_clifford {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (U : Gate n) {C : Gate n}
    (hC : C ∈ CliffordGroup n) :
    amortizedSRE α (U * C) = amortizedSRE α U := by
  have h := amortizedMagic_mul_clifford (sreMagicMeasure hα) U hC
  rw [← ofReal_amortizedSRE_eq_amortizedMagic hα, ← ofReal_amortizedSRE_eq_amortizedMagic hα] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (amortizedSRE_nonneg hα _) (amortizedSRE_nonneg hα _)).mp h

/-- Subadditivity of `M_α^A` under tensor products for all `α ≥ 0`. -/
theorem amortizedSRE_tensor_le {α : ℝ} (hα : 0 ≤ α) {n₁ n₂ : ℕ} (U : Gate n₁) (V : Gate n₂) :
    amortizedSRE α (tensorGate U V) ≤ amortizedSRE α U + amortizedSRE α V := by
  have h := amortizedMagic_tensor_le (sreMagicMeasure hα) U V
  rw [← ofReal_amortizedSRE_eq_amortizedMagic hα, ← ofReal_amortizedSRE_eq_amortizedMagic hα,
    ← ofReal_amortizedSRE_eq_amortizedMagic hα,
    ← ENNReal.ofReal_add (amortizedSRE_nonneg hα U) (amortizedSRE_nonneg hα V)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (amortizedSRE_nonneg hα U) (amortizedSRE_nonneg hα V))).mp h

/-- Exact tensor-identity invariance `M_α^A(U ⊗ I_{2^k}) = M_α^A(U)` for all `α ≥ 0`. -/
theorem amortizedSRE_tensor_one {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (U : Gate n) (k : ℕ) :
    amortizedSRE α (tensorGate U (1 : Gate k)) = amortizedSRE α U := by
  refine le_antisymm ?_ ?_
  · have h := amortizedMagic_tensor_one_le (sreMagicMeasure hα) U k
    rw [← ofReal_amortizedSRE_eq_amortizedMagic hα, ← ofReal_amortizedSRE_eq_amortizedMagic hα] at h
    exact (ENNReal.ofReal_le_ofReal_iff (amortizedSRE_nonneg hα U)).mp h
  · rw [amortizedSRE_le_iff hα]
    intro m φ
    let hdim : (n + m) + k = (n + k) + m := by omega
    let χ : PureState ((n + k) + m) := castState hdim (tensorState φ (zeroState k))
    have hact_chi : actGate (tensorGate (tensorGate U (1 : Gate k)) (1 : Gate m)) χ =
        castState hdim (tensorState (actGate (tensorGate U (1 : Gate m)) φ) (zeroState k)) := by
      have h1 := actGate_tensorGate_assoc (n := n) (k := m) (m := k) U (tensorState φ (zeroState k))
      rw [actGate_tensor, actGate_one] at h1
      have hUeq : tensorGate U (1 : Gate (k + m)) =
          castGate (congrArg (n + ·) (Nat.add_comm m k)) (tensorGate U (1 : Gate (m + k))) := by
        apply Subtype.ext; ext y x
        simp only [tensorGate_coe, castGate_coe, castMat_apply, tensorMat_apply,
          OneMemClass.coe_one, Matrix.one_apply]
        have hf : ∀ u : Fin (n + (k + m)) → Bool,
            fstBits (u ∘ Fin.cast (congrArg (n + ·) (Nat.add_comm m k))) = fstBits u :=
          fun _ => funext fun _ => rfl
        have hs : (sndBits (y ∘ Fin.cast (congrArg (n + ·) (Nat.add_comm m k))) =
            sndBits (x ∘ Fin.cast (congrArg (n + ·) (Nat.add_comm m k)))) ↔
            sndBits y = sndBits x := by
          constructor
          · intro h; funext i
            have hi := congrFun h (Fin.cast (Nat.add_comm k m) i)
            simp only [sndBits_apply, Function.comp_apply] at hi ⊢
            convert hi using 2 <;> exact Fin.ext (by simp)
          · intro h; funext i
            have hi := congrFun h (Fin.cast (Nat.add_comm m k) i)
            simp only [sndBits_apply, Function.comp_apply] at hi ⊢
            convert hi using 2 <;> exact Fin.ext (by simp)
        rw [hf y, hf x, if_congr hs rfl rfl]
      have hcast_act : ∀ {a b : ℕ} (h : a = b) (G : Gate a) (ψ₀ : PureState a),
          actGate (castGate h G) (castState h ψ₀) = castState h (actGate G ψ₀) := by
        intro a b h G ψ₀; subst h
        have hG : castGate rfl G = G := by
          apply Subtype.ext; ext y x; rw [castGate_coe, castMat_apply]; rfl
        have hψ : ∀ χ₀ : PureState a, castState rfl χ₀ = χ₀ := fun χ₀ => by
          ext x; exact castState_apply rfl χ₀ x
        rw [hG, hψ, hψ]
      have hχ' : castState (Nat.add_assoc n k m) χ =
          castState (congrArg (n + ·) (Nat.add_comm m k))
            (castState (Nat.add_assoc n m k) (tensorState φ (zeroState k))) := by
        ext x; simp only [χ, castState_apply]
        exact congrArg (tensorState φ (zeroState k)).vec.ofLp (funext fun i => by
          simp only [Function.comp_apply]; congr 1)
      rw [actGate_tensorGate_assoc, hUeq, hχ', hcast_act]
      ext x
      have hx := congrArg (fun ψ₀ : PureState ((n + m) + k) =>
        ψ₀.vec.ofLp (x ∘ Fin.cast hdim)) h1
      simp only [castState_apply] at hx ⊢
      convert hx.symm using 2
      funext i; simp only [Function.comp_apply]; congr 1
    have hval :
        stabilizerRenyiEntropy α (actGate (tensorGate (tensorGate U (1 : Gate k)) (1 : Gate m)) χ) -
          stabilizerRenyiEntropy α χ =
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) φ) -
          stabilizerRenyiEntropy α φ := by
      rw [hact_chi, show χ = castState hdim (tensorState φ (zeroState k)) from rfl,
        stabilizerRenyiEntropy_castState, stabilizerRenyiEntropy_castState,
        stabilizerRenyiEntropy_tensorState hα, stabilizerRenyiEntropy_tensorState hα,
        (stabilizerRenyiEntropy_eq_zero_iff hα _).mpr (isStabilizerState_zeroState k),
        add_zero, add_zero]
    rw [← hval]
    exact sre_sub_le_amortizedSRE hα (tensorGate U (1 : Gate k)) χ

/-- Lower bound of `M_α^A(U)` by the Choi state (`main.tex:631`):
`M_α(|Φ_U⟩) ≤ M_α^A(U)` for all `α ≥ 0`. -/
theorem choi_le_amortizedSRE {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (U : Gate n) :
    stabilizerRenyiEntropy α (choiState U) ≤ amortizedSRE α U := by
  have h0 : stabilizerRenyiEntropy α (maxEntangledState n) = 0 :=
    (stabilizerRenyiEntropy_eq_zero_iff hα _).mpr (isStabilizerState_maxEntangledState n)
  have h := sre_sub_le_amortizedSRE hα U (maxEntangledState n)
  rw [← choiState_eq_actGate, h0, sub_zero] at h
  exact h

/-- `m = 0` is absorbed into `m ≥ 1` (`ℕ⁺`): taking the supremum over positive ancilla counts
`m ≥ 1` yields the exact same amortized `α`-stabilizer Rényi entropy `M_α^A(U)`. -/
theorem amortizedSRE_eq_iSup_pos {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (U : Gate n) :
    amortizedSRE α U =
      ⨆ m : ℕ+, ⨆ φ : PureState (n + m.1),
        (stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m.1)) φ) -
          stabilizerRenyiEntropy α φ) := by
  refine le_antisymm ?_ ?_
  · rw [amortizedSRE_le_iff hα]
    intro m φ
    let m' : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
    let φ' : PureState (n + m'.1) :=
      castState (Nat.add_assoc n m 1) (tensorState φ (zeroState 1))
    have hval :
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m'.1)) φ') -
          stabilizerRenyiEntropy α φ' =
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) φ) -
          stabilizerRenyiEntropy α φ := by
      have hact : actGate (tensorGate U (1 : Gate (m + 1))) φ' =
          castState (Nat.add_assoc n m 1)
            (tensorState (actGate (tensorGate U (1 : Gate m)) φ) (zeroState 1)) := by
        have h1 := actGate_tensorGate_assoc (n := n) (k := m) (m := 1) U
          (tensorState φ (zeroState 1))
        rw [actGate_tensor, actGate_one] at h1
        ext x
        have hx := congrArg (fun χ : PureState ((n + m) + 1) =>
          χ.vec.ofLp (x ∘ Fin.cast (Nat.add_assoc n m 1))) h1
        simp only [castState_apply] at hx ⊢
        simpa [φ'] using hx.symm
      rw [hact, stabilizerRenyiEntropy_castState, stabilizerRenyiEntropy_castState,
        stabilizerRenyiEntropy_tensorState hα, stabilizerRenyiEntropy_tensorState hα,
        (stabilizerRenyiEntropy_eq_zero_iff hα _).mpr (isStabilizerState_zeroState 1),
        add_zero, add_zero]
    rw [← hval]
    have hbdd_out : BddAbove (Set.range fun k : ℕ+ =>
        ⨆ ψ : PureState (n + k.1),
          (stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate k.1)) ψ) -
            stabilizerRenyiEntropy α ψ)) :=
      ⟨2 * (n : ℝ), by
        rintro _ ⟨k, rfl⟩
        exact ciSup_le fun ψ => stabilizerRenyiEntropy_actGate_tensor_one_sub_le hα U ψ⟩
    exact le_trans (le_ciSup (bddAbove_sre_inner hα U m'.1) φ') (le_ciSup hbdd_out m')
  · exact ciSup_le fun m => ciSup_le fun φ => sre_sub_le_amortizedSRE hα U φ

/-! ### Lemma `lem:equal_dim` (disproof & sharp repair) and Proposition `prop:SMA_meqn` -/

/-- **Disproof of the literal statement of Lemma `lem:equal_dim`** (`main.tex:787-792`):
the source statement swaps the quantifiers (`∃ |ψ⟩ ∈ Stab_{2n}, ∀ m > n, ∀ |φ⟩ ∈ Stab_{n+m}, ...`),
claiming a single `2n`-qubit stabilizer state `|ψ⟩` matches *all* `(n + m)`-qubit stabilizer inputs
`|φ⟩` simultaneously. Witnessed by `n = 1`, `U = T`, `m = 2`, comparing `|000⟩` (`M_2 = 0`) against
`|+00⟩` (`M_2 = 2 - log_2 3 > 0`). -/
theorem lem_equal_dim_literal_swapped_false :
    ¬ (∀ (n : ℕ) (U : Gate n),
        ∃ ψ : PureState (n + n), IsStabilizerState ψ ∧
          ∀ (m : ℕ), n < m → ∀ (φ : PureState (n + m)), IsStabilizerState φ →
            stabilizerRenyiEntropy 2 (actGate (tensorGate U (1 : Gate m)) φ) =
              stabilizerRenyiEntropy 2 (actGate (tensorGate U (1 : Gate n)) ψ)) := by
  intro hlit
  rcases hlit 1 Gate.phaseT with ⟨ψ, _, hψ⟩
  have h1 := hψ 2 (by norm_num) (zeroState (1 + 2)) (isStabilizerState_zeroState 3)
  have hplus_stab : IsStabilizerState plusState := by
    rw [plusState_eq_actGate]
    exact isStabilizerState_actGate_clifford hadamard_mem_cliffordGroup
      (isStabilizerState_zeroState 1)
  have h2 := hψ 2 (by norm_num) (tensorState plusState (zeroState 2))
    (isStabilizerState_tensorState hplus_stab (isStabilizerState_zeroState 2))
  have hT0 : actGate Gate.phaseT (zeroState 1) = zeroState 1 := by
    ext y
    rw [actGate_vec, zeroState_vec, unitaryEquiv_apply, mulVec, dotProduct]
    rw [Finset.sum_eq_single (fun _ => false) (fun z _ hz => by
      rw [ket_apply, ite_eq_right hz, mul_zero]) (by simp)]
    rw [ket_apply, ite_eq_left rfl, mul_one, Gate.phaseT_apply, ket_apply]
    have hiff : (y = fun _ => false) ↔ y 0 = false :=
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i]; exact h⟩
    rw [if_congr hiff rfl rfl]
    cases y 0 <;> simp
  have hm1 : stabilizerRenyiEntropy 2 (actGate (tensorGate Gate.phaseT (1 : Gate 2))
      (zeroState (1 + 2))) = 0 := by
    have hzs : zeroState (1 + 2) = tensorState (zeroState 1) (zeroState 2) := by
      ext x
      simp only [zeroState_vec, tensorState_vec, tensorVec_apply, ket_apply]
      have hiff : (x = fun _ => false) ↔
          (fstBits x = (fun _ => false) ∧ sndBits x = (fun _ => false)) := by
        constructor
        · intro hx; subst hx; exact ⟨rfl, rfl⟩
        · rintro ⟨ha, hb⟩; rw [← append_fstBits_sndBits x, ha, hb]
          funext i; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) i
      rw [if_congr hiff rfl rfl]
      by_cases ha : fstBits x = fun _ => false <;> by_cases hb : sndBits x = fun _ => false <;>
        simp [ha, hb]
    rw [hzs, actGate_tensor, hT0, actGate_one, ← hzs,
      (stabilizerRenyiEntropy_eq_zero_iff (by norm_num) _).mpr (isStabilizerState_zeroState 3)]
  have hm2 : stabilizerRenyiEntropy 2 (actGate (tensorGate Gate.phaseT (1 : Gate 2))
      (tensorState plusState (zeroState 2))) = 2 - Real.logb 2 3 := by
    rw [actGate_tensor, actGate_one, stabilizerRenyiEntropy_tensorState (by norm_num),
      stabilizerRenyiEntropy_two_phaseT_plusState,
      (stabilizerRenyiEntropy_eq_zero_iff (by norm_num) _).mpr (isStabilizerState_zeroState 2),
      add_zero]
  have heq : (0 : ℝ) = 2 - Real.logb 2 3 := by linarith
  have hlt : Real.logb 2 3 < 2 := by
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (3 : ℝ) < 2 ^ (2 : ℕ))
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    norm_num at hlog; exact hlog
  linarith

/-- **Repaired Lemma `lem:equal_dim`** (`main.tex:787-810`): for every `α ≥ 0`, `n ≤ m`,
`U : Gate n`, and `(n + m)`-qubit stabilizer state `|φ⟩_{AB} ∈ Stab_{n+m}`, there exists a
`2n`-qubit stabilizer state `|ψ⟩_{AB'} ∈ Stab_{2n}` such that
`M_α[(U ⊗ I_{2^m}) |φ⟩_{AB}] = M_α[(U ⊗ I_{2^n}) |ψ⟩_{AB'}]`. -/
theorem lem_equal_dim_repaired {α : ℝ} (hα : 0 ≤ α) {n m : ℕ} (hnm : n ≤ m) (U : Gate n)
    {φ : PureState (n + m)} (hφ : IsStabilizerState φ) :
    ∃ ψ : PureState (n + n), IsStabilizerState ψ ∧
      stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) φ) =
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate n)) ψ) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rcases bipartite_stabilizer_factor n t φ hφ with ⟨V, hV, ψ, hψ, hVeq⟩
  refine ⟨ψ, hψ, ?_⟩
  have hclif : tensorGate (1 : Gate n) V ∈ CliffordGroup (n + (n + t)) :=
    tensorGate_mem_cliffordGroup (one_mem _) hV
  have hcomm : tensorGate (1 : Gate n) V * tensorGate U (1 : Gate (n + t)) =
      tensorGate U (1 : Gate (n + t)) * tensorGate (1 : Gate n) V := by
    rw [tensorGate_mul, tensorGate_mul, one_mul, mul_one, mul_one, one_mul]
  have hact_cast : actGate (tensorGate U (1 : Gate (n + t)))
      (castState (Nat.add_assoc n n t) (tensorState ψ (zeroState t))) =
      castState (Nat.add_assoc n n t)
        (tensorState (actGate (tensorGate U (1 : Gate n)) ψ) (zeroState t)) := by
    have h1 := actGate_tensorGate_assoc (n := n) (k := n) (m := t) U (tensorState ψ (zeroState t))
    rw [actGate_tensor, actGate_one] at h1
    ext x
    have hx := congrArg (fun χ : PureState ((n + n) + t) =>
      χ.vec.ofLp (x ∘ Fin.cast (Nat.add_assoc n n t))) h1
    simp only [castState_apply] at hx ⊢
    exact hx.symm
  calc stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate (n + t))) φ)
      = stabilizerRenyiEntropy α (actGate (tensorGate (1 : Gate n) V)
          (actGate (tensorGate U (1 : Gate (n + t))) φ)) :=
        (stabilizerRenyiEntropy_actGate_clifford α hclif _).symm
    _ = stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate (n + t)))
          (actGate (tensorGate (1 : Gate n) V) φ)) := by
        rw [← actGate_mul, hcomm, actGate_mul]
    _ = stabilizerRenyiEntropy α (castState (Nat.add_assoc n n t)
          (tensorState (actGate (tensorGate U (1 : Gate n)) ψ) (zeroState t))) := by
        rw [hVeq, hact_cast]
    _ = stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate n)) ψ) := by
        rw [stabilizerRenyiEntropy_castState, stabilizerRenyiEntropy_tensorState hα,
          (stabilizerRenyiEntropy_eq_zero_iff hα _).mpr (isStabilizerState_zeroState t), add_zero]

/-- Companion padding lemma for `m ≤ n`: any `(n + m)`-qubit stabilizer state pads to a
`2n`-qubit stabilizer state with identical `M_α[(U ⊗ I) |φ⟩]`. -/
theorem lem_equal_dim_pad {α : ℝ} (hα : 0 ≤ α) {n m : ℕ} (hmn : m ≤ n) (U : Gate n)
    {φ : PureState (n + m)} (hφ : IsStabilizerState φ) :
    ∃ ψ : PureState (n + n), IsStabilizerState ψ ∧
      stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) φ) =
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate n)) ψ) := by
  let t : ℕ := n - m
  have hn : m + t = n := Nat.add_sub_of_le hmn
  let hdim : (n + m) + t = n + n := by omega
  let ψ : PureState (n + n) := castState hdim (tensorState φ (zeroState t))
  have hψ : IsStabilizerState ψ := by
    have hcast_stab : ∀ {a b : ℕ} (h : a = b) {χ : PureState a},
        IsStabilizerState χ → IsStabilizerState (castState h χ) := by
      intro a b h χ hχ; subst h
      have heq : castState rfl χ = χ := by ext x; exact castState_apply rfl χ x
      rwa [heq]
    exact hcast_stab hdim (isStabilizerState_tensorState hφ (isStabilizerState_zeroState t))
  refine ⟨ψ, hψ, ?_⟩
  have hact : actGate (tensorGate U (1 : Gate n)) ψ =
      castState hdim (tensorState (actGate (tensorGate U (1 : Gate m)) φ) (zeroState t)) := by
    have h1 := actGate_tensorGate_assoc (n := n) (k := m) (m := t) U (tensorState φ (zeroState t))
    rw [actGate_tensor, actGate_one] at h1
    have hUeq : tensorGate U (1 : Gate n) =
        castGate (congrArg (n + ·) hn) (tensorGate U (1 : Gate (m + t))) := by
      apply Subtype.ext; ext y x
      simp only [tensorGate_coe, castGate_coe, castMat_apply, tensorMat_apply, OneMemClass.coe_one,
        Matrix.one_apply]
      have hf : ∀ u : Fin (n + n) → Bool,
          fstBits (u ∘ Fin.cast (congrArg (n + ·) hn)) = fstBits u :=
        fun _ => funext fun _ => rfl
      have hs : (sndBits (y ∘ Fin.cast (congrArg (n + ·) hn)) =
          sndBits (x ∘ Fin.cast (congrArg (n + ·) hn))) ↔ sndBits y = sndBits x := by
        constructor
        · intro h; funext i
          have hi := congrFun h (Fin.cast hn.symm i)
          simp only [sndBits_apply, Function.comp_apply] at hi ⊢
          convert hi using 2 <;> exact Fin.ext (by simp; omega)
        · intro h; funext i
          have hi := congrFun h (Fin.cast hn i)
          simp only [sndBits_apply, Function.comp_apply] at hi ⊢
          convert hi using 2 <;> exact Fin.ext (by simp; omega)
      rw [hf y, hf x, if_congr hs rfl rfl]
    have hψ' : ψ = castState (congrArg (n + ·) hn)
        (castState (Nat.add_assoc n m t) (tensorState φ (zeroState t))) := by
      ext x; simp only [ψ, castState_apply]
      exact congrArg (tensorState φ (zeroState t)).vec.ofLp (funext fun i => by
        simp only [Function.comp_apply]; congr 1)
    have hcast_act : ∀ {a b : ℕ} (h : a = b) (G : Gate a) (χ : PureState a),
        actGate (castGate h G) (castState h χ) = castState h (actGate G χ) := by
      intro a b h G χ; subst h
      have hG : castGate rfl G = G := by
        apply Subtype.ext; ext y x; rw [castGate_coe, castMat_apply]; rfl
      have hχ : ∀ χ₀ : PureState a, castState rfl χ₀ = χ₀ := fun χ₀ => by
        ext x; exact castState_apply rfl χ₀ x
      rw [hG, hχ, hχ]
    rw [hUeq, hψ', hcast_act]
    ext x
    have hx := congrArg (fun χ : PureState ((n + m) + t) =>
      χ.vec.ofLp (x ∘ Fin.cast hdim)) h1
    simp only [castState_apply] at hx ⊢
    convert hx.symm using 2
    funext i; simp only [Function.comp_apply]; congr 1
  rw [hact, stabilizerRenyiEntropy_castState, stabilizerRenyiEntropy_tensorState hα,
    (stabilizerRenyiEntropy_eq_zero_iff hα _).mpr (isStabilizerState_zeroState t), add_zero]

/-- For ANY `m : ℕ` and any `(n + m)`-qubit stabilizer state `φ`, there is a `2n`-qubit stabilizer
state `ψ` matching `M_α[(U ⊗ I_{2^m}) |φ⟩] = M_α[(U ⊗ I_{2^n}) |ψ⟩]`. -/
theorem exists_stabilizer_2n_eq {α : ℝ} (hα : 0 ≤ α) {n m : ℕ} (U : Gate n)
    {φ : PureState (n + m)} (hφ : IsStabilizerState φ) :
    ∃ ψ : PureState (n + n), IsStabilizerState ψ ∧
      stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) φ) =
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate n)) ψ) := by
  rcases le_total n m with hnm | hmn
  · exact lem_equal_dim_repaired hα hnm U hφ
  · exact lem_equal_dim_pad hα hmn U hφ

/-- **Proposition `prop:SMA_meqn` (supremum form)** (`main.tex:576-581`):
`M̃_α^A(U) = sup_{|φ⟩ ∈ Stab_{2n}} M_α[(U ⊗ I_{2^n}) |φ⟩]` for all `α ≥ 0`. -/
theorem strictAmortizedSRE_eq_iSup_2n {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (U : Gate n) :
    strictAmortizedSRE α U =
      ⨆ φ : {φ : PureState (n + n) // IsStabilizerState φ},
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate n)) φ.1) := by
  have hbdd_m : ∀ m : ℕ,
      BddAbove (Set.range fun φ : {φ : PureState (n + m) // IsStabilizerState φ} =>
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) φ.1)) := fun m =>
    ⟨2 * (n : ℝ), by
      rintro _ ⟨φ, rfl⟩
      have h := stabilizerRenyiEntropy_actGate_tensor_one_sub_le hα U φ.1
      rw [(stabilizerRenyiEntropy_eq_zero_iff hα _).mpr φ.2, sub_zero] at h
      exact h⟩
  have hbdd_out : BddAbove (Set.range fun m : ℕ =>
      ⨆ φ : {φ : PureState (n + m) // IsStabilizerState φ},
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) φ.1)) :=
    ⟨2 * (n : ℝ), by
      rintro _ ⟨m, rfl⟩
      exact ciSup_le fun φ => by
        have h := stabilizerRenyiEntropy_actGate_tensor_one_sub_le hα U φ.1
        rw [(stabilizerRenyiEntropy_eq_zero_iff hα _).mpr φ.2, sub_zero] at h
        exact h⟩
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun m => ciSup_le fun φ => ?_
    rcases exists_stabilizer_2n_eq hα U φ.2 with ⟨ψ, hψ, heq⟩
    rw [heq]
    exact le_ciSup (hbdd_m n) ⟨ψ, hψ⟩
  · exact le_ciSup hbdd_out n

/-- **Proposition `prop:SMA_meqn` (attained maximum form)** (`main.tex:576-581`):
the strict amortized `α`-stabilizer Rényi entropy `M̃_α^A(U)` is attained at a `2n`-qubit pure
stabilizer state `|φ*⟩ ∈ Stab_{2n}`. -/
theorem strictAmortizedSRE_attained {α : ℝ} (hα : 0 ≤ α) {n : ℕ} (U : Gate n) :
    ∃ φ : PureState (n + n), IsStabilizerState φ ∧
      strictAmortizedSRE α U =
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate n)) φ) ∧
      ∀ (m : ℕ) (ψ : PureState (n + m)), IsStabilizerState ψ →
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate m)) ψ) ≤
          stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate n)) φ) := by
  classical
  -- `M_α((U ⊗ I_n) φ)` depends only on the projector `pureState φ.vec`, and the set of stabilizer
  -- projectors is finite (`finite_stabilizerProjectors`), so the range of values is finite!
  let vals : Set ℝ := Set.range fun φ : {φ : PureState (n + n) // IsStabilizerState φ} =>
    stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate n)) φ.1)
  have hval_dep : ∀ φ₁ φ₂ : PureState (n + n), pureState φ₁.vec = pureState φ₂.vec →
      stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate n)) φ₁) =
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate n)) φ₂) := by
    intro φ₁ φ₂ hp
    have hprob : ∀ a b : Fin (n + n) → Bool,
        pauliProb (actGate (tensorGate U (1 : Gate n)) φ₁) a b =
          pauliProb (actGate (tensorGate U (1 : Gate n)) φ₂) a b := by
      intro a b
      simp only [pauliProb_eq, pauliExpect_actGate, hp]
    by_cases h0 : α = 0
    · subst h0; simp only [stabilizerRenyiEntropy_zero, hprob]
    · by_cases h1 : α = 1
      · subst h1; simp only [stabilizerRenyiEntropy_one, hprob]
      · simp only [stabilizerRenyiEntropy_eq_of_ne h0 h1, hprob]
  have hfin_vals : vals.Finite := by
    let Pset := { ρ : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ |
      ∃ ψ : PureState (n + n), IsStabilizerState ψ ∧ ρ = pureState ψ.vec }
    have hPfin : Pset.Finite := finite_stabilizerProjectors (n + n)
    let g : Pset → ℝ := fun ρ =>
      stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate n)) ρ.2.choose)
    have hsub : vals ⊆ Set.range g := by
      rintro y ⟨⟨φ, hφ⟩, rfl⟩
      let ρ : Pset := ⟨pureState φ.vec, ⟨φ, hφ, rfl⟩⟩
      refine ⟨ρ, ?_⟩
      exact hval_dep _ _ ρ.2.choose_spec.2.symm
    have : Finite Pset := hPfin.to_subtype
    exact (Set.finite_range g).subset hsub
  have hne : hfin_vals.toFinset.Nonempty := by
    rw [Set.Finite.toFinset_nonempty]
    exact ⟨_, ⟨⟨zeroState (n + n), isStabilizerState_zeroState _⟩, rfl⟩⟩
  rcases Finset.exists_max_image hfin_vals.toFinset id hne with ⟨y, hy, hmax⟩
  rw [Set.Finite.mem_toFinset] at hy
  rcases hy with ⟨⟨φ, hφ⟩, rfl⟩
  have hge_2n : ∀ ψ : PureState (n + n), IsStabilizerState ψ →
      stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate n)) ψ) ≤
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate n)) φ) := by
    intro ψ hψ
    exact hmax _ ((Set.Finite.mem_toFinset hfin_vals).mpr ⟨⟨ψ, hψ⟩, rfl⟩)
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [strictAmortizedSRE_eq_iSup_2n hα U]
    refine le_antisymm (ciSup_le fun ψ => hge_2n ψ.1 ψ.2) ?_
    have hbdd : BddAbove (Set.range fun ψ : {ψ : PureState (n + n) // IsStabilizerState ψ} =>
        stabilizerRenyiEntropy α (actGate (tensorGate U (1 : Gate n)) ψ.1)) :=
      ⟨_, by rintro _ ⟨ψ, rfl⟩; exact hge_2n ψ.1 ψ.2⟩
    exact le_ciSup hbdd ⟨φ, hφ⟩
  · intro m ψ hψ
    rcases exists_stabilizer_2n_eq hα U hψ with ⟨ψ', hψ', heq⟩
    rw [heq]; exact hge_2n ψ' hψ'

end Papers.arxiv_2409_06659
