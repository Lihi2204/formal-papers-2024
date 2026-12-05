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

public import Papers.arxiv_2409_06659.CCZGate

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# T-Count Lower Bounds and Concrete Applications

Formalizes the `T`-count lower bounds and concrete circuit applications of `arXiv:2409.06659`:
* Clifford+`T` circuit decompositions without ancillas or measurements (`HasTCountDecomp`) and
  the `T`-count `tCount : Gate n → ℕ∞` (`main.tex:609`).
* Theorem `thm:Tcount_lowbound` (`main.tex:613-621`): for any magic measure `M` and any `n`-qubit
  unitary `U`, `M^A(U) / M^A(T) ≤ t(U)`.
* Corollary `cor:M2U_Tlowerbound` (`main.tex:630-632`):
  `M_2(|Φ_U⟩) / (2 - log_2 3) ≤ M_2^A(U) / (2 - log_2 3) ≤ t(U)`.
* Concrete lower bounds (`main.tex:636`): `t(CCZ) ≥ 4` and `t(CCR_z(θ)) ≥ 4` for all
  `θ ∈ [2π/3, 4π/3]`.
* Complete classification of single-qubit stabilizer states (`pureState_fin1_stabilizer_cases`),
  reused both for the single-qubit counterexamples (`Counterexamples.lean`) and for Appendix B
  (`RobustnessOfMagic.lean`, `StabilizerExtent.lean`).

## Main definitions

* `Papers.arxiv_2409_06659.singleQubitWire`: embedding of a single wire `j : Fin n`.
* `Papers.arxiv_2409_06659.HasTCountDecomp`: inductive Clifford+`T` decomposition with `k` `T`
  gates.
* `Papers.arxiv_2409_06659.tCount`: minimum `T`-count in `ℕ∞`.
* `Papers.arxiv_2409_06659.one1State`, `minus1State`, `plusI1State`, `minusI1State`: canonical
  single-qubit stabilizer states.

## Main results

* `Papers.arxiv_2409_06659.thm_Tcount_lowbound`: Theorem `thm:Tcount_lowbound`.
* `Papers.arxiv_2409_06659.cor_M2U_Tlowerbound`: Corollary `cor:M2U_Tlowerbound`.
* `Papers.arxiv_2409_06659.tCount_cczGate_ge_four` and
  `Papers.arxiv_2409_06659.tCount_ccRzGate_ge_four`: `t(CCZ) ≥ 4` and `t(CCR_z(θ)) ≥ 4`.
* `Papers.arxiv_2409_06659.pureState_fin1_stabilizer_cases`: exact classification of `STAB_1`.
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped BigOperators ComplexConjugate ENNReal

private theorem bool_add_eq7 (a b : Bool) : a + b = (a ^^ b) := rfl
private theorem bool_mul_eq7 (a b : Bool) : a * b = (a && b) := rfl

private theorem sum_fin1_bool7 {M : Type*} [AddCommMonoid M] (f : (Fin 1 → Bool) → M) :
    (∑ z : Fin 1 → Bool, f z) = f (fun _ => false) + f (fun _ => true) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b)) (fun z => by
    congr 1; funext i; rw [Fin.eq_zero i]; rfl), Fintype.sum_bool, add_comm]

/-! ### Clifford+`T` decompositions and `T`-count -/

/-- Embedding selecting a single wire `j : Fin n` inside an `n`-qubit register. -/
def singleQubitWire {n : ℕ} (j : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩

@[simp] theorem singleQubitWire_apply {n : ℕ} (j : Fin n) (i : Fin 1) :
    singleQubitWire j i = j := by rfl

/-- `HasTCountDecomp U k` holds when the `n`-qubit unitary `U` decomposes as an alternating
sequence of `n`-qubit Clifford gates and exactly `k` single-qubit `T` gates placed on arbitrary
wires, without ancillary qubits or measurements (`main.tex:609`). -/
inductive HasTCountDecomp {n : ℕ} : Gate n → ℕ → Prop
  | clifford (C : Gate n) (hC : C ∈ CliffordGroup n) : HasTCountDecomp C 0
  | cons_phaseT (C : Gate n) (hC : C ∈ CliffordGroup n) (j : Fin n) (V : Gate n) {k : ℕ}
      (hV : HasTCountDecomp V k) :
      HasTCountDecomp (C * place (singleQubitWire j) Gate.phaseT * V) (k + 1)

theorem hasTCountDecomp_zero_iff {n : ℕ} {U : Gate n} :
    HasTCountDecomp U 0 ↔ U ∈ CliffordGroup n := by
  constructor
  · intro h; cases h; assumption
  · exact HasTCountDecomp.clifford U

theorem hasTCountDecomp_clifford_mul {n : ℕ} {C U : Gate n} {k : ℕ}
    (hC : C ∈ CliffordGroup n) (hU : HasTCountDecomp U k) :
    HasTCountDecomp (C * U) k := by
  cases hU with
  | clifford _ hU' => exact HasTCountDecomp.clifford (C * U) (mul_mem hC hU')
  | cons_phaseT C' hC' j V hV =>
    have hassoc : C * (C' * place (singleQubitWire j) Gate.phaseT * V) =
        (C * C') * place (singleQubitWire j) Gate.phaseT * V := by group
    rw [hassoc]
    exact HasTCountDecomp.cons_phaseT (C * C') (mul_mem hC hC') j V hV

theorem hasTCountDecomp_mul_clifford {n : ℕ} {U C : Gate n} {k : ℕ}
    (hU : HasTCountDecomp U k) (hC : C ∈ CliffordGroup n) :
    HasTCountDecomp (U * C) k := by
  induction hU with
  | clifford C' hC' => exact HasTCountDecomp.clifford (C' * C) (mul_mem hC' hC)
  | cons_phaseT C' hC' j V _ ih =>
    have hassoc : C' * place (singleQubitWire j) Gate.phaseT * V * C =
        C' * place (singleQubitWire j) Gate.phaseT * (V * C) := by group
    rw [hassoc]
    exact HasTCountDecomp.cons_phaseT C' hC' j (V * C) ih

theorem hasTCountDecomp_mul {n : ℕ} {U V : Gate n} {k₁ k₂ : ℕ}
    (hU : HasTCountDecomp U k₁) (hV : HasTCountDecomp V k₂) :
    HasTCountDecomp (U * V) (k₁ + k₂) := by
  induction hU with
  | clifford C hC =>
    rw [Nat.zero_add]
    exact hasTCountDecomp_clifford_mul hC hV
  | cons_phaseT C hC j W _ ih =>
    rw [Nat.succ_add]
    have hassoc : C * place (singleQubitWire j) Gate.phaseT * W * V =
        C * place (singleQubitWire j) Gate.phaseT * (W * V) := by group
    rw [hassoc]
    exact HasTCountDecomp.cons_phaseT C hC j (W * V) ih

theorem hasTCountDecomp_place_phaseT {n : ℕ} (j : Fin n) :
    HasTCountDecomp (place (singleQubitWire j) Gate.phaseT) 1 := by
  have h := HasTCountDecomp.cons_phaseT (1 : Gate n) (one_mem _) j (1 : Gate n)
    (HasTCountDecomp.clifford 1 (one_mem _))
  simpa using h

theorem place_singleQubitWire_fin1 (U : Gate 1) :
    place (singleQubitWire (0 : Fin 1)) U = U := by
  apply Subtype.ext
  ext y x
  rw [place_apply]
  have hcond : ∀ j : Fin 1, (¬∃ i : Fin 1, singleQubitWire (0 : Fin 1) i = j) → y j = x j := by
    intro j hj
    exfalso; apply hj; refine ⟨0, ?_⟩; rw [singleQubitWire_apply]; exact (Fin.eq_zero j).symm
  rw [ite_eq_left hcond]
  have hy : y ∘ singleQubitWire (0 : Fin 1) = y := funext fun i => by
    simp [Fin.eq_zero i]
  have hx : x ∘ singleQubitWire (0 : Fin 1) = x := funext fun i => by
    simp [Fin.eq_zero i]
  rw [hy, hx]

theorem hasTCountDecomp_phaseT : HasTCountDecomp Gate.phaseT 1 := by
  rw [← place_singleQubitWire_fin1 Gate.phaseT]
  exact hasTCountDecomp_place_phaseT 0

/-- The `T`-count `t(U) ∈ ℕ∞` of an `n`-qubit unitary `U` (`main.tex:609`): the minimum number
of `T` gates over all Clifford+`T` decompositions of `U` without ancillas or measurements
(`⊤` if `U` does not belong to the Clifford+`T` group). -/
noncomputable def tCount {n : ℕ} (U : Gate n) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : HasTCountDecomp U k), (k : ℕ∞)

theorem tCount_le_of_decomp {n : ℕ} {U : Gate n} {k : ℕ} (hU : HasTCountDecomp U k) :
    tCount U ≤ (k : ℕ∞) :=
  iInf₂_le k hU

theorem le_tCount_iff {n : ℕ} {U : Gate n} {r : ℕ∞} :
    r ≤ tCount U ↔ ∀ k : ℕ, HasTCountDecomp U k → r ≤ (k : ℕ∞) := by
  simp only [tCount, le_iInf_iff]

theorem tCount_eq_zero_iff {n : ℕ} {U : Gate n} :
    tCount U = 0 ↔ U ∈ CliffordGroup n := by
  constructor
  · intro h
    by_contra hnot
    have hge : (1 : ℕ∞) ≤ tCount U := by
      rw [le_tCount_iff]
      intro k hk
      cases k with
      | zero => exact (hnot (hasTCountDecomp_zero_iff.mp hk)).elim
      | succ k' => exact_mod_cast Nat.succ_le_succ (Nat.zero_le k')
    rw [h] at hge
    exact not_lt_of_ge hge (by exact_mod_cast Nat.zero_lt_one)
  · intro hU
    exact le_antisymm (tCount_le_of_decomp (HasTCountDecomp.clifford U hU)) bot_le

/-- Every single-qubit gate placed on wire `j : Fin n` is Clifford-conjugate to `U ⊗ I_{n-1}`. -/
theorem place_singleQubitWire_eq_conj {n : ℕ} (j : Fin n) (U : Gate 1) :
    let hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 j)
    let h1n : 1 + (n - 1) = n := by omega
    let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ j
    place (singleQubitWire j) U =
      (wirePermGate σ)⁻¹ * castGate h1n (tensorGate U (1 : Gate (n - 1))) * wirePermGate σ := by
  intro hn h1n σ
  apply Subtype.ext
  ext y x
  have hW : ∀ u v : Fin n → Bool,
      (wirePermGate σ).1 u v = if u = v ∘ σ.symm then 1 else 0 :=
    fun u v => wirePermGate_apply σ u v
  have hWinv : ∀ u v : Fin n → Bool,
      (wirePermGate σ)⁻¹.1 u v = if v = u ∘ σ.symm then 1 else 0 := by
    intro u v
    change (wirePermGate σ).1ᴴ u v = _
    rw [conjTranspose_apply, hW]; split_ifs <;> simp
  simp only [Submonoid.coe_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single (x ∘ σ.symm) (fun w _ hw => by
    rw [hW, ite_eq_right (fun heq => hw heq), mul_zero]) (by simp)]
  rw [hW, ite_eq_left rfl, mul_one]
  rw [Finset.sum_eq_single (y ∘ σ.symm) (fun w _ hw => by
    rw [hWinv, ite_eq_right (fun heq => hw heq), zero_mul]) (by simp)]
  rw [hWinv, ite_eq_left rfl, one_mul, place_apply, castGate_coe, castMat_apply, tensorGate_coe,
    tensorMat_apply, OneMemClass.coe_one, Matrix.one_apply]
  have hσ_symm : σ.symm = σ := Equiv.symm_swap _ _
  have hσ0 : σ.symm (Fin.cast h1n (Fin.castAdd (n - 1) 0)) = j := by
    rw [hσ_symm]
    have h0 : Fin.cast h1n (Fin.castAdd (n - 1) (0 : Fin 1)) = ⟨0, hn⟩ := Fin.ext rfl
    rw [h0]; exact Equiv.swap_apply_left _ _
  have hfst : ∀ u : Fin n → Bool,
      fstBits ((u ∘ σ.symm) ∘ Fin.cast h1n) = u ∘ singleQubitWire j := by
    intro u; funext i
    rw [Fin.eq_zero i]
    simp only [fstBits_apply, Function.comp_apply, singleQubitWire_apply, hσ0]
  have hsnd : (sndBits ((y ∘ σ.symm) ∘ Fin.cast h1n) = sndBits ((x ∘ σ.symm) ∘ Fin.cast h1n)) ↔
      (∀ k, (¬∃ i : Fin 1, singleQubitWire j i = k) → y k = x k) := by
    constructor
    · intro h k hk
      have hne : k ≠ j := fun heq => hk ⟨0, heq.symm⟩
      have hpos_val : 0 < (σ k).val := by
        by_contra h0
        have hval0 : (σ k).val = 0 := by omega
        have heq0 : σ k = ⟨0, hn⟩ := Fin.ext hval0
        have : k = j := by
          have := congrArg σ heq0
          rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
          exact this
        exact hne this
      let t : Fin (n - 1) := ⟨(σ k).val - 1, by omega⟩
      have ht := congrFun h t
      simp only [sndBits_apply, Function.comp_apply] at ht
      have hcast : Fin.cast h1n (Fin.natAdd 1 t) = σ k := Fin.ext (by simp [t]; omega)
      rw [hcast, Equiv.symm_apply_apply] at ht
      exact ht
    · intro h; funext t
      simp only [sndBits_apply, Function.comp_apply]
      apply h
      rintro ⟨i, hi⟩
      rw [singleQubitWire_apply] at hi
      have h0 : Fin.cast h1n (Fin.natAdd 1 t) = σ j := by
        have := congrArg σ hi
        simpa using this.symm
      rw [Equiv.swap_apply_right] at h0
      have hval := congrArg Fin.val h0
      simp at hval
  rw [hfst y, hfst x, if_congr hsnd rfl rfl]
  split_ifs <;> simp

theorem amortizedMagic_place_singleQubitWire_le (M : MagicMeasure) {n : ℕ} (j : Fin n)
    (U : Gate 1) :
    amortizedMagic M (place (singleQubitWire j) U) ≤ amortizedMagic M U := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 j)
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ j
  have hconj := place_singleQubitWire_eq_conj j U
  rw [hconj]
  have hclif : wirePermGate σ ∈ CliffordGroup n := wirePermGate_mem_cliffordGroup σ
  rw [amortizedMagic_clifford_mul_clifford M (inv_mem hclif) hclif, amortizedMagic_castGate]
  exact amortizedMagic_tensor_one_le M U (n - 1)

/-! ### Theorem `thm:Tcount_lowbound` and Corollary `cor:M2U_Tlowerbound` -/

theorem two_sub_logb_two_three_pos : (0 : ℝ) < 2 - Real.logb 2 3 := by
  have hlt : Real.logb 2 3 < Real.logb 2 4 :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
  linarith

theorem phaseT_not_mem_cliffordGroup : Gate.phaseT ∉ CliffordGroup 1 := by
  intro hC
  have h0 := (amortizedSRE_eq_zero_iff (by norm_num : (0 : ℝ) ≤ 2) Gate.phaseT).mpr hC
  rw [thm_amor_magic_T] at h0
  linarith [two_sub_logb_two_three_pos]

/-- Exact `T`-count of a single `T` gate (`tCount Gate.phaseT = 1`). -/
theorem tCount_phaseT : tCount Gate.phaseT = 1 := by
  refine le_antisymm (tCount_le_of_decomp hasTCountDecomp_phaseT) ?_
  rw [le_tCount_iff]
  intro k hk
  cases k with
  | zero => exact (phaseT_not_mem_cliffordGroup (hasTCountDecomp_zero_iff.mp hk)).elim
  | succ k' => exact_mod_cast Nat.succ_le_succ (Nat.zero_le k')

/-- **Theorem `thm:Tcount_lowbound` (decomposition form)** (`main.tex:613-621`):
if `U` admits a Clifford+`T` decomposition with `k` `T` gates, then
`M^A(U) ≤ k · M^A(T)` for every magic measure `M`. -/
theorem thm_Tcount_lowbound_decomp (M : MagicMeasure) {n : ℕ} {U : Gate n} {k : ℕ}
    (hU : HasTCountDecomp U k) :
    amortizedMagic M U ≤ (k : ℝ≥0∞) * amortizedMagic M Gate.phaseT := by
  induction hU with
  | clifford C hC =>
    rw [(amortizedMagic_eq_zero_iff M C).mpr hC, Nat.cast_zero, zero_mul]
  | @cons_phaseT C hC j V k' _ ih =>
    calc amortizedMagic M (C * place (singleQubitWire j) Gate.phaseT * V)
        ≤ amortizedMagic M (C * place (singleQubitWire j) Gate.phaseT) + amortizedMagic M V :=
          amortizedMagic_mul_le M _ _
      _ = amortizedMagic M (place (singleQubitWire j) Gate.phaseT) + amortizedMagic M V := by
          rw [amortizedMagic_clifford_mul M hC]
      _ ≤ amortizedMagic M Gate.phaseT + (k' : ℝ≥0∞) * amortizedMagic M Gate.phaseT :=
          add_le_add (amortizedMagic_place_singleQubitWire_le M j Gate.phaseT) ih
      _ = ((k' + 1 : ℕ) : ℝ≥0∞) * amortizedMagic M Gate.phaseT := by
          push_cast; ring

/-- **Theorem `thm:Tcount_lowbound`** (`main.tex:613-621`):
for any magic measure `M` and any `n`-qubit unitary `U`,
`M^A(U) / M^A(T) ≤ t(U)`. -/
theorem thm_Tcount_lowbound (M : MagicMeasure) {n : ℕ} (U : Gate n) :
    amortizedMagic M U / amortizedMagic M Gate.phaseT ≤ (tCount U).toENNReal := by
  have hTpos : 0 < amortizedMagic M Gate.phaseT :=
    (amortizedMagic_pos_iff M Gate.phaseT).mpr phaseT_not_mem_cliffordGroup
  have hTne0 : amortizedMagic M Gate.phaseT ≠ 0 := ne_of_gt hTpos
  by_cases hTtop : amortizedMagic M Gate.phaseT = ⊤
  · rw [hTtop, ENNReal.div_top]; exact bot_le
  · cases ht : tCount U with
    | top => simp
    | coe k =>
      have hk_mem : ∃ m ≤ k, HasTCountDecomp U m := by
        by_contra hnone
        push Not at hnone
        have hgt : ((k + 1 : ℕ) : ℕ∞) ≤ tCount U := by
          rw [le_tCount_iff]
          intro m hm
          have : k < m := not_le.mp fun hle => hnone m hle hm
          exact_mod_cast this
        rw [ht] at hgt
        have : k + 1 ≤ k := by exact_mod_cast hgt
        omega
      rcases hk_mem with ⟨m, hmle, hm⟩
      rw [ENat.toENNReal_coe, ENNReal.div_le_iff_le_mul (Or.inl hTne0) (Or.inl hTtop)]
      calc amortizedMagic M U
          ≤ (m : ℝ≥0∞) * amortizedMagic M Gate.phaseT := thm_Tcount_lowbound_decomp M hm
        _ ≤ (k : ℝ≥0∞) * amortizedMagic M Gate.phaseT :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hmle) bot_le

/-- **Corollary `cor:M2U_Tlowerbound` (real-valued decomposition form)** (`main.tex:630-632`):
if `U` has a Clifford+`T` decomposition with `k` `T` gates, then
`M_2(|Φ_U⟩) / (2 - log_2 3) ≤ M_2^A(U) / (2 - log_2 3) ≤ k`. -/
theorem cor_M2U_Tlowerbound_of_decomp {n : ℕ} {U : Gate n} {k : ℕ}
    (hU : HasTCountDecomp U k) :
    stabilizerRenyiEntropy 2 (choiState U) / (2 - Real.logb 2 3) ≤
      amortizedSRE 2 U / (2 - Real.logb 2 3) ∧
    amortizedSRE 2 U / (2 - Real.logb 2 3) ≤ (k : ℝ) := by
  have hpos := two_sub_logb_two_three_pos
  refine ⟨div_le_div_of_nonneg_right (choi_le_amortizedSRE (by norm_num) U) (le_of_lt hpos), ?_⟩
  rw [div_le_iff₀ hpos]
  have hM := thm_Tcount_lowbound_decomp (sreMagicMeasure (α := 2) (by norm_num)) hU
  rw [← ofReal_amortizedSRE_eq_amortizedMagic (α := 2) (by norm_num),
    ← ofReal_amortizedSRE_eq_amortizedMagic (α := 2) (by norm_num), thm_amor_magic_T] at hM
  have hcast : ((k : ℝ≥0∞) * ENNReal.ofReal (2 - Real.logb 2 3)) =
      ENNReal.ofReal ((k : ℝ) * (2 - Real.logb 2 3)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
  rw [hcast] at hM
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg k) (le_of_lt hpos))).mp hM

/-- **Corollary `cor:M2U_Tlowerbound`** (`main.tex:630-632`):
for any `n`-qubit unitary `U`,
`M_2(|Φ_U⟩) / (2 - log_2 3) ≤ M_2^A(U) / (2 - log_2 3) ≤ t(U)`. -/
theorem cor_M2U_Tlowerbound {n : ℕ} (U : Gate n) :
    ENNReal.ofReal (stabilizerRenyiEntropy 2 (choiState U) / (2 - Real.logb 2 3)) ≤
      ENNReal.ofReal (amortizedSRE 2 U / (2 - Real.logb 2 3)) ∧
    ENNReal.ofReal (amortizedSRE 2 U / (2 - Real.logb 2 3)) ≤ (tCount U).toENNReal := by
  have hpos := two_sub_logb_two_three_pos
  refine ⟨ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (choi_le_amortizedSRE (by norm_num) U) (le_of_lt hpos)), ?_⟩
  have hM := thm_Tcount_lowbound (sreMagicMeasure (α := 2) (by norm_num)) U
  rw [← ofReal_amortizedSRE_eq_amortizedMagic (α := 2) (by norm_num),
    ← ofReal_amortizedSRE_eq_amortizedMagic (α := 2) (by norm_num), thm_amor_magic_T] at hM
  rwa [← ENNReal.ofReal_div_of_pos hpos] at hM

/-- Ceiling form of Corollary `cor:M2U_Tlowerbound` (`main.tex:636`). -/
theorem cor_M2U_Tlowerbound_natCeil {n : ℕ} {U : Gate n} {k : ℕ}
    (hU : HasTCountDecomp U k) :
    Nat.ceil (amortizedSRE 2 U / (2 - Real.logb 2 3)) ≤ k :=
  Nat.ceil_le.mpr (cor_M2U_Tlowerbound_of_decomp hU).2

/-! ### Applications: `t(CCZ) ≥ 4` and `t(CCR_z(θ)) ≥ 4` for `θ ∈ [2π/3, 4π/3]` -/

private theorem three_mul_T_lt_ccz :
    3 * (2 - Real.logb 2 3) < 5 - Real.logb 2 11 := by
  have h22_lt_27 : Real.logb 2 22 < Real.logb 2 27 :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have h22 : Real.logb 2 22 = 1 + Real.logb 2 11 := by
    rw [show (22 : ℝ) = 2 * 11 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_self_eq_one (by norm_num)]
  have h27 : Real.logb 2 27 = 3 * Real.logb 2 3 := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow]; norm_num
  linarith

/-- Application (`main.tex:636`): `t(CCZ) ≥ 4`. -/
theorem tCount_cczGate_ge_four : (4 : ℕ∞) ≤ tCount cczGate := by
  rw [le_tCount_iff]
  intro k hk
  have hbd := (cor_M2U_Tlowerbound_of_decomp hk).2
  rw [thm_amor_magic_CCZ, div_le_iff₀ two_sub_logb_two_three_pos] at hbd
  have h3 : (3 : ℝ) < (k : ℝ) := by
    by_contra hle; push Not at hle
    have hmul : (k : ℝ) * (2 - Real.logb 2 3) ≤ 3 * (2 - Real.logb 2 3) :=
      mul_le_mul_of_nonneg_right hle (le_of_lt two_sub_logb_two_three_pos)
    linarith [three_mul_T_lt_ccz]
  have hk4 : 4 ≤ k := by
    have : 3 < k := by exact_mod_cast h3
    omega
  exact_mod_cast hk4

/-- Application (`main.tex:636`): for every `θ ∈ [2π/3, 4π/3]`, `t(CCR_z(θ)) ≥ 4`. -/
theorem tCount_ccRzGate_ge_four {θ : ℝ}
    (hlo : 2 * Real.pi / 3 ≤ θ) (hhi : θ ≤ 4 * Real.pi / 3) :
    (4 : ℕ∞) ≤ tCount (ccRzGate θ) := by
  have hcos_le : Real.cos θ ≤ -(1 / 2 : ℝ) := by
    have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    by_cases hle : θ ≤ Real.pi
    · rw [← hcos_2pi3]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hle⟩ hlo
    · push Not at hle
      have hsym : Real.cos θ = Real.cos (2 * Real.pi - θ) := by
        rw [Real.cos_two_pi_sub]
      rw [hsym, ← hcos_2pi3]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
  have hcos_ge : (-1 : ℝ) ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hpoly_le : 88 + 96 * Real.cos θ + 64 * (Real.cos θ) ^ 2 + 8 * (Real.cos θ) ^ 4 ≤ 64 := by
    set c := Real.cos θ
    have hfac : 64 - (88 + 96 * c + 64 * c ^ 2 + 8 * c ^ 4) =
        -8 * (c + 1) * (c ^ 2 * (c - 1) + 9 * c + 3) := by ring
    have hc1 : 0 ≤ c + 1 := by linarith
    have hc_neg : c ^ 2 * (c - 1) + 9 * c + 3 ≤ 0 := by
      have hsq : 0 ≤ c ^ 2 := sq_nonneg c
      nlinarith
    nlinarith
  have hmom_le : pauliMoment 2 (actGate (ccRzGate θ) plus3State) ≤ 11 / 32 := by
    rw [pauliMoment_two_ccRz_plus3State]
    linarith
  have hm2_ge : 5 - Real.logb 2 11 ≤
      stabilizerRenyiEntropy 2 (actGate (ccRzGate θ) plus3State) := by
    rw [stabilizerRenyiEntropy_two_eq]
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (pauliMoment_pos 2 _) hmom_le
    rw [Real.logb_div (by norm_num) (by norm_num),
      show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    norm_num at hlog; linarith
  have hamor_ge : 5 - Real.logb 2 11 ≤ amortizedSRE 2 (ccRzGate θ) := by
    have h0 : stabilizerRenyiEntropy 2 (tensorState plus3State (zeroState 0)) = 0 :=
      (stabilizerRenyiEntropy_eq_zero_iff (by norm_num) _).mpr
        (isStabilizerState_tensorState isStabilizerState_plus3State
          (isStabilizerState_zeroState 0))
    have hlb := sre_sub_le_amortizedSRE (by norm_num : (0 : ℝ) ≤ 2) (ccRzGate θ)
      (tensorState plus3State (zeroState 0))
    rw [actGate_tensor, actGate_one, stabilizerRenyiEntropy_tensorState (by norm_num),
      (stabilizerRenyiEntropy_eq_zero_iff (by norm_num) _).mpr (isStabilizerState_zeroState 0),
      add_zero, h0, sub_zero] at hlb
    linarith
  rw [le_tCount_iff]
  intro k hk
  have hbd := (cor_M2U_Tlowerbound_of_decomp hk).2
  rw [div_le_iff₀ two_sub_logb_two_three_pos] at hbd
  have h3 : (3 : ℝ) < (k : ℝ) := by
    by_contra hle; push Not at hle
    have hmul : (k : ℝ) * (2 - Real.logb 2 3) ≤ 3 * (2 - Real.logb 2 3) :=
      mul_le_mul_of_nonneg_right hle (le_of_lt two_sub_logb_two_three_pos)
    linarith [three_mul_T_lt_ccz]
  have hk4 : 4 ≤ k := by
    have : 3 < k := by exact_mod_cast h3
    omega
  exact_mod_cast hk4

/-! ### Complete classification of single-qubit stabilizer states -/

/-- The single-qubit computational basis state `|1⟩ = X |0⟩`. -/
noncomputable def one1State : PureState 1 :=
  actGate (hermPauliGate (fun _ => true) (fun _ => false)) (zeroState 1)

/-- The single-qubit stabilizer state `|-⟩ = Z |+⟩`. -/
noncomputable def minus1State : PureState 1 :=
  actGate (hermPauliGate (fun _ => false) (fun _ => true)) plusState

theorem minus1State_eq :
    minus1State = actGate (hermPauliGate (fun _ => false) (fun _ => true)) plusState := by rfl

/-- The single-qubit stabilizer state `|+i⟩ = S |+⟩`. -/
noncomputable def plusI1State : PureState 1 :=
  actGate phaseS plusState

theorem plusI1State_eq : plusI1State = actGate phaseS plusState := by rfl

/-- The single-qubit stabilizer state `|-i⟩ = Z |+i⟩`. -/
noncomputable def minusI1State : PureState 1 :=
  actGate (hermPauliGate (fun _ => false) (fun _ => true)) plusI1State

theorem minusI1State_eq :
    minusI1State = actGate (hermPauliGate (fun _ => false) (fun _ => true)) plusI1State := by rfl

theorem isStabilizerState_plusState : IsStabilizerState plusState := by
  rw [plusState_eq_actGate]
  exact isStabilizerState_actGate_clifford hadamard_mem_cliffordGroup
    (isStabilizerState_zeroState 1)

theorem isStabilizerState_one1State : IsStabilizerState one1State :=
  isStabilizerState_actGate_clifford (hermPauliGate_mem_cliffordGroup _ _)
    (isStabilizerState_zeroState 1)

theorem isStabilizerState_minus1State : IsStabilizerState minus1State :=
  isStabilizerState_actGate_clifford (hermPauliGate_mem_cliffordGroup _ _)
    isStabilizerState_plusState

theorem isStabilizerState_plusI1State : IsStabilizerState plusI1State :=
  isStabilizerState_actGate_clifford phaseS_mem_cliffordGroup isStabilizerState_plusState

theorem isStabilizerState_minusI1State : IsStabilizerState minusI1State :=
  isStabilizerState_actGate_clifford (hermPauliGate_mem_cliffordGroup _ _)
    isStabilizerState_plusI1State

theorem phaseS_eq_phaseGate : phaseS = phaseGate (Real.pi / 2) := by
  apply Subtype.ext; ext y x
  rw [phaseS_apply, phaseGate_apply]
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  rw [hexp]

theorem pauliExpect_zero1 :
    pauliExpect (zeroState 1) (fun _ => false) (fun _ => true) = 1 ∧
    pauliExpect (zeroState 1) (fun _ => true) (fun _ => false) = 0 ∧
    pauliExpect (zeroState 1) (fun _ => true) (fun _ => true) = 0 := by
  have h1 : ∀ a b : Fin 1 → Bool,
      pauliExpect (zeroState 1) a b = if a 0 = false then 1 else 0 := by
    intro a b
    rw [pauliExpect_eq_re_trace, trace_pureState_mul_eq_inner]
    simp only [zeroState_vec, dotProduct, mulVec, Pi.star_apply, sum_fin1_bool7, ket_apply]
    have hne : (fun _ : Fin 1 => true) ≠ (fun _ : Fin 1 => false) :=
      fun h => by simpa using congrFun h 0
    have h0add : (fun _ : Fin 1 => false) + a = a := funext fun i => by
      simp [bool_add_eq7]
    simp only [hne, ↓reduceIte, mul_zero, add_zero, star_one, star_zero, zero_mul, one_mul,
      mul_one, hermPauli_apply, h0add]
    cases ha : a 0
    · have heq : (fun _ : Fin 1 => false) = a :=
        funext fun i => by rw [Fin.eq_zero i, ha]
      rw [ite_eq_left heq]
      have hdot : b ⬝ᵥ (fun _ : Fin 1 => false) = false := by
        simp [dotProduct, bool_mul_eq7]
      have hov : bitOverlapCount a b = 0 := by
        rw [bitOverlapCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; rw [Fin.eq_zero i, ha]; simp
      rw [hdot, hov]; simp
    · have hne' : (fun _ : Fin 1 => false) ≠ a := fun h => by
        have := congrFun h 0; simp [ha] at this
      rw [ite_eq_right hne']; simp
  exact ⟨by rw [h1]; simp, by rw [h1]; simp, by rw [h1]; simp⟩

theorem pauliExpect_one1State :
    pauliExpect one1State (fun _ => false) (fun _ => true) = -1 ∧
    pauliExpect one1State (fun _ => true) (fun _ => false) = 0 ∧
    pauliExpect one1State (fun _ => true) (fun _ => true) = 0 := by
  have hconj : ∀ a b : Fin 1 → Bool,
      pauliExpect one1State a b =
        signVal ((fun _ : Fin 1 => true) ⬝ᵥ b + (fun _ : Fin 1 => false) ⬝ᵥ a) *
          pauliExpect (zeroState 1) a b := by
    intro a b
    rw [one1State, pauliExpect_actGate, hermPauliGate_coe, (hermPauli_isHermitian _ _).eq,
      hermPauli_comm, Matrix.smul_mul, Matrix.mul_assoc, hermPauli_mul_self, Matrix.mul_one,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pureState_mul_hermPauli_eq_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨?_, ?_, ?_⟩
  · rw [hconj, pauliExpect_zero1.1]; simp [dotProduct, bool_mul_eq7, bool_add_eq7]
  · rw [hconj, pauliExpect_zero1.2.1]; simp
  · rw [hconj, pauliExpect_zero1.2.2]; simp

theorem pauliExpect_minus1State :
    pauliExpect minus1State (fun _ => false) (fun _ => true) = 0 ∧
    pauliExpect minus1State (fun _ => true) (fun _ => false) = -1 ∧
    pauliExpect minus1State (fun _ => true) (fun _ => true) = 0 := by
  have hconj : ∀ a b : Fin 1 → Bool,
      pauliExpect minus1State a b =
        signVal ((fun _ : Fin 1 => false) ⬝ᵥ b + (fun _ : Fin 1 => true) ⬝ᵥ a) *
          pauliExpect plusState a b := by
    intro a b
    rw [minus1State, pauliExpect_actGate, hermPauliGate_coe, (hermPauli_isHermitian _ _).eq,
      hermPauli_comm, Matrix.smul_mul, Matrix.mul_assoc, hermPauli_mul_self, Matrix.mul_one,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pureState_mul_hermPauli_eq_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨?_, ?_, ?_⟩
  · rw [hconj, pauliExpect_plusState.1]; simp
  · rw [hconj, pauliExpect_plusState.2.1]; simp [dotProduct, bool_mul_eq7, bool_add_eq7]
  · rw [hconj, pauliExpect_plusState.2.2]; simp

theorem pauliExpect_plusI1State :
    pauliExpect plusI1State (fun _ => false) (fun _ => true) = 0 ∧
    pauliExpect plusI1State (fun _ => true) (fun _ => false) = 0 ∧
    pauliExpect plusI1State (fun _ => true) (fun _ => true) = 1 := by
  have h1 := pauliExpect_actGate_phaseGate (Real.pi / 2) plusState
  rw [plusI1State, phaseS_eq_phaseGate]
  refine ⟨by rw [h1.1, pauliExpect_plusState.1],
    by rw [h1.2.1, Real.cos_pi_div_two, Real.sin_pi_div_two, pauliExpect_plusState.2.1,
      pauliExpect_plusState.2.2]; ring,
    by rw [h1.2.2, Real.cos_pi_div_two, Real.sin_pi_div_two, pauliExpect_plusState.2.1,
      pauliExpect_plusState.2.2]; ring⟩

theorem pauliExpect_minusI1State :
    pauliExpect minusI1State (fun _ => false) (fun _ => true) = 0 ∧
    pauliExpect minusI1State (fun _ => true) (fun _ => false) = 0 ∧
    pauliExpect minusI1State (fun _ => true) (fun _ => true) = -1 := by
  have hconj : ∀ a b : Fin 1 → Bool,
      pauliExpect minusI1State a b =
        signVal ((fun _ : Fin 1 => false) ⬝ᵥ b + (fun _ : Fin 1 => true) ⬝ᵥ a) *
          pauliExpect plusI1State a b := by
    intro a b
    rw [minusI1State, pauliExpect_actGate, hermPauliGate_coe, (hermPauli_isHermitian _ _).eq,
      hermPauli_comm, Matrix.smul_mul, Matrix.mul_assoc, hermPauli_mul_self, Matrix.mul_one,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_pureState_mul_hermPauli_eq_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨?_, ?_, ?_⟩
  · rw [hconj, pauliExpect_plusI1State.1]; simp
  · rw [hconj, pauliExpect_plusI1State.2.1]; simp
  · rw [hconj, pauliExpect_plusI1State.2.2]; simp [dotProduct, bool_mul_eq7, bool_add_eq7]

/-- Every single-qubit pure stabilizer state has density matrix `|φ⟩⟨φ|` equal to one of the
6 canonical stabilizer states `|0⟩, |1⟩, |+⟩, |-⟩, |+i⟩, |-i⟩`. -/
theorem pureState_fin1_stabilizer_cases {φ : PureState 1} (hφ : IsStabilizerState φ) :
    pureState φ.vec = pureState (zeroState 1).vec ∨
    pureState φ.vec = pureState one1State.vec ∨
    pureState φ.vec = pureState plusState.vec ∨
    pureState φ.vec = pureState minus1State.vec ∨
    pureState φ.vec = pureState plusI1State.vec ∨
    pureState φ.vec = pureState minusI1State.vec := by
  have h00 : ∀ χ : PureState 1,
      pauliExpect χ (fun _ => false) (fun _ => false) = 1 := fun χ => pauliExpect_zero_zero χ
  have hmem := fun a b => pauliExpect_mem_of_isStabilizerState hφ a b
  have hparseval := sum_sq_pauliExpect φ
  simp only [sum_fin1_bool7, h00 φ, one_pow] at hparseval
  have hpZ := hmem (fun _ => false) (fun _ => true)
  have hpX := hmem (fun _ => true) (fun _ => false)
  have hpY := hmem (fun _ => true) (fun _ => true)
  have hfrom_exp : ∀ (ψ : PureState 1),
      pauliExpect φ (fun _ => false) (fun _ => true) =
        pauliExpect ψ (fun _ => false) (fun _ => true) →
      pauliExpect φ (fun _ => true) (fun _ => false) =
        pauliExpect ψ (fun _ => true) (fun _ => false) →
      pauliExpect φ (fun _ => true) (fun _ => true) =
        pauliExpect ψ (fun _ => true) (fun _ => true) →
      pureState φ.vec = pureState ψ.vec := by
    intro ψ hZ hX hY
    rw [matrix_eq_pauli_expansion (pureState φ.vec), matrix_eq_pauli_expansion (pureState ψ.vec)]
    congr 1
    simp only [sum_fin1_bool7, trace_pureState_mul_hermPauli_eq_ofReal, h00, hZ, hX, hY]
  rcases hpZ with hZ | hZ | hZ <;> rcases hpX with hX | hX | hX <;> rcases hpY with hY | hY | hY
  all_goals
    first
    | (exfalso; rw [hZ, hX, hY] at hparseval; norm_num at hparseval; done)
    | (left; apply hfrom_exp (zeroState 1)
       · rw [hZ, pauliExpect_zero1.1]
       · rw [hX, pauliExpect_zero1.2.1]
       · rw [hY, pauliExpect_zero1.2.2])
    | (right; left; apply hfrom_exp one1State
       · rw [hZ, pauliExpect_one1State.1]
       · rw [hX, pauliExpect_one1State.2.1]
       · rw [hY, pauliExpect_one1State.2.2])
    | (right; right; left; apply hfrom_exp plusState
       · rw [hZ, pauliExpect_plusState.1]
       · rw [hX, pauliExpect_plusState.2.1]
       · rw [hY, pauliExpect_plusState.2.2])
    | (right; right; right; left; apply hfrom_exp minus1State
       · rw [hZ, pauliExpect_minus1State.1]
       · rw [hX, pauliExpect_minus1State.2.1]
       · rw [hY, pauliExpect_minus1State.2.2])
    | (right; right; right; right; left; apply hfrom_exp plusI1State
       · rw [hZ, pauliExpect_plusI1State.1]
       · rw [hX, pauliExpect_plusI1State.2.1]
       · rw [hY, pauliExpect_plusI1State.2.2])
    | (right; right; right; right; right; apply hfrom_exp minusI1State
       · rw [hZ, pauliExpect_minusI1State.1]
       · rw [hX, pauliExpect_minusI1State.2.1]
       · rw [hY, pauliExpect_minusI1State.2.2])

end Papers.arxiv_2409_06659
