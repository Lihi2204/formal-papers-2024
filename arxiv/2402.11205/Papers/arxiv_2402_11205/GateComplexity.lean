module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyi Liu, Weijie Du, Lin Lin, James P.
   Vary, Chao Yang, "An Efficient Quantum Circuit for Block Encoding a Pairing Hamiltonian",
   arXiv:2402.11205 (v3), https://arxiv.org/abs/2402.11205. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2402_11205.CircuitSynthesis

/-!
# Four-CNOT Pair Swap, Gate-Count Synthesis, and Asymptotic Complexity (`arXiv:2402.11205v3`)

This module formalizes the four-CNOT fermion-pair controlled-swap decomposition of Section 5.2.1
(`examples.tex:253`) and the elementary CNOT / $T$-gate count synthesis and asymptotic complexity
scaling of Section 4.4 (`circuit.tex:588-595`) and Section 6 (`conclusion.tex:4-8`) of D. Liu,
W. Du, L. Lin, J. P. Vary, and C. Yang, *"An Efficient Quantum Circuit for Block Encoding a
Pairing Hamiltonian"* (`arXiv:2402.11205v3`) under standard Lean axioms:

1. **Four-CNOT Fermion-Pair Swap (`examples.tex:253`)**:
   `four_cnotAToFock_eq_fermionPairSwap` proves that on any $2n$-spin-orbital Fock state where
   orbital pair `p` is doubly vacant and pair `q` (`p ≠ q`) is doubly occupied, four standard CNOTs
   controlled on `a = true` act identically to the controlled two-pair swap `twoQubitPairSwap p q`.
2. **Per-Block, Complete-Circuit, and Syntactic Gate Counts (`circuit.tex:592`)**:
   `mcxToffoliCount`, `toffoliCNOTCount`, `toffoliTGateCount`, `uBlockPaper_gate_counts`
   (`12 * m + 22` CNOTs and `14 * m + 21` $T$-gates per $U_\ell$ block),
   `completeCircuitPaper_gate_counts` (`12 * L * m + 23 * L` two-qubit gates and
   `14 * L * m + 21 * L` $T$-gates), `completeCircuitRepaired_gate_counts`, and syntactic bridges
   tying these closed forms directly to `twoQubitCount`, `cnotCount`, `mcryCount`, and `tGateCount`
   of the verified Clifford+$T$+$CR_y$ compilations in `CircuitSynthesis.lean`.
3. **Logarithmic Ancilla Count and $\mathcal{O}(\mathrm{poly}(n)\log n)$ Complexity
   (`circuit.tex:592-594`, `conclusion.tex:4-8`)**:
   `uhCompleteCircuit_clog_isExactQubitBlockEncoding`, `completeCircuit_gate_complexity_isBigO`,
   `completeCircuit_syntactic_gate_complexity_isBigO`, and
   `pairingModel_quadratic_gate_complexity_isBigO`.
-/

public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator
open QuantumInformation

namespace Papers.arxiv_2402_11205

/-! ### 1. Four-CNOT Decomposition of Controlled Two-Qubit Pair Swap (`examples.tex:253`) -/

/-- On any $2n$-spin-orbital Fock basis ket `J` where pair `p` is vacant and pair `q` (`p ≠ q`) is
doubly occupied, the product of **four standard CNOT gates** controlled on `a = true` targeting
`(2p, 2q, 2p+1, 2q+1)` acts identically to the controlled two-orbital pair swap (`examples.tex:253`:
*"The swap operation in the formalism is the swap between the state $|j_0, j_1\rangle$ and
$|j_2, j_3\rangle$ and it could be implemented as four CNOT gate in practice"*). -/
theorem four_cnotAToFock_eq_fermionPairSwap (m n : ℕ) {p q : Fin n} (hpq : p ≠ q)
    (v a : Bool) (ℓ : Fin m → Bool) (J : Fin (2 * n) → Bool)
    (hp : J (pairModeEven p) = false ∧ J (pairModeOdd p) = false)
    (hq : J (pairModeEven q) = true ∧ J (pairModeOdd q) = true) :
    (cnotAToFock m (2 * n) (pairModeOdd q) * cnotAToFock m (2 * n) (pairModeOdd p) *
      cnotAToFock m (2 * n) (pairModeEven q) * cnotAToFock m (2 * n) (pairModeEven p)) *ᵥ
        Pi.single (v, a, ℓ, J) 1 =
      Pi.single (v, a, ℓ,
        if a = true then
          J ∘ Equiv.swap (pairModeOdd p) (pairModeOdd q) ∘
            Equiv.swap (pairModeEven p) (pairModeEven q)
        else J) 1 := by
  have hee : pairModeEven p ≠ pairModeEven q := pairModeEven_injective.ne hpq
  have hoo : pairModeOdd p ≠ pairModeOdd q := pairModeOdd_injective.ne hpq
  have he_occ : J (pairModeEven p) ≠ J (pairModeEven q) := by rw [hp.1, hq.1]; decide
  have h1 :
      (cnotAToFock m (2 * n) (pairModeOdd q) * cnotAToFock m (2 * n) (pairModeOdd p) *
        cnotAToFock m (2 * n) (pairModeEven q) * cnotAToFock m (2 * n) (pairModeEven p)) *ᵥ
        Pi.single (v, a, ℓ, J) 1 =
      (cnotAToFock m (2 * n) (pairModeOdd q) * cnotAToFock m (2 * n) (pairModeOdd p)) *ᵥ
        ((cnotAToFock m (2 * n) (pairModeEven q) * cnotAToFock m (2 * n) (pairModeEven p)) *ᵥ
          Pi.single (v, a, ℓ, J) 1) := by
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [h1, two_cnotAToFock_eq_swap_of_ne m (2 * n) hee v a ℓ J he_occ, uOffGate2_mulVec_single]
  set J₁ : Fin (2 * n) → Bool :=
    if a = true then J ∘ Equiv.swap (pairModeEven p) (pairModeEven q) else J
  have ho_occ : J₁ (pairModeOdd p) ≠ J₁ (pairModeOdd q) := by
    by_cases ha : a = true
    · simp only [J₁, ha, ↓reduceIte, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne (pairModeEven_ne_pairModeOdd p p).symm
          (pairModeEven_ne_pairModeOdd q p).symm,
        Equiv.swap_apply_of_ne_of_ne (pairModeEven_ne_pairModeOdd p q).symm
          (pairModeEven_ne_pairModeOdd q q).symm, hp.2, hq.2]
      decide
    · simp only [J₁, ha, Bool.false_eq_true, ↓reduceIte, hp.2, hq.2]; decide
  rw [two_cnotAToFock_eq_swap_of_ne m (2 * n) hoo v a ℓ J₁ ho_occ, uOffGate2_mulVec_single]
  by_cases ha : a = true
  · subst ha
    simp only [J₁, ↓reduceIte]
    suffices hfun :
        (J ∘ Equiv.swap (pairModeEven p) (pairModeEven q)) ∘
          Equiv.swap (pairModeOdd p) (pairModeOdd q) =
        J ∘ Equiv.swap (pairModeOdd p) (pairModeOdd q) ∘
          Equiv.swap (pairModeEven p) (pairModeEven q) by
      rw [hfun]
    ext k
    simp only [Function.comp_apply]
    by_cases hko : k = pairModeOdd p
    · subst hko
      rw [Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (pairModeEven_ne_pairModeOdd p q).symm
          (pairModeEven_ne_pairModeOdd q q).symm,
        Equiv.swap_apply_of_ne_of_ne (pairModeEven_ne_pairModeOdd p _).symm
          (pairModeEven_ne_pairModeOdd q _).symm,
        Equiv.swap_apply_left]
    · by_cases hkq : k = pairModeOdd q
      · subst hkq
        rw [Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne (pairModeEven_ne_pairModeOdd p p).symm
            (pairModeEven_ne_pairModeOdd q p).symm,
          Equiv.swap_apply_of_ne_of_ne (pairModeEven_ne_pairModeOdd p _).symm
            (pairModeEven_ne_pairModeOdd q _).symm,
          Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hko hkq]
        have hke : Equiv.swap (pairModeEven p) (pairModeEven q) k ≠ pairModeOdd p ∧
            Equiv.swap (pairModeEven p) (pairModeEven q) k ≠ pairModeOdd q := by
          by_cases h1' : k = pairModeEven p
          · subst h1'
            simp [pairModeEven_ne_pairModeOdd]
          · by_cases h2' : k = pairModeEven q
            · subst h2'
              simp [pairModeEven_ne_pairModeOdd]
            · rw [Equiv.swap_apply_of_ne_of_ne h1' h2']
              exact ⟨hko, hkq⟩
        rw [Equiv.swap_apply_of_ne_of_ne hke.1 hke.2]
  · simp [J₁, ha]

/-! ### 2. Gate-Count Decomposition Arithmetic and Asymptotic Scaling (`circuit.tex:592-594`) -/

/-- Three-qubit Toffoli count `2 * controls - 3` for a `controls`-controlled NOT (`controls ≥ 2`,
and `0` for `controls ≤ 1`; `circuit.tex:592`, Vale et al. 2023). -/
def mcxToffoliCount (controls : ℕ) : ℕ :=
  if controls ≤ 1 then 0 else 2 * controls - 3

/-- Two-qubit CNOT count `6 * numToffoli` for `numToffoli` Toffolis (`circuit.tex:592`). -/
def toffoliCNOTCount (numToffoli : ℕ) : ℕ := 6 * numToffoli

/-- Single-qubit $T$-gate count `7 * numToffoli` for `numToffoli` Toffolis (`circuit.tex:592`). -/
def toffoliTGateCount (numToffoli : ℕ) : ℕ := 7 * numToffoli

/-- Per-block CNOT upper bound for $U_\ell$ under literal Figure 6 Slice 4 (`circuit.tex:592`). -/
def uBlockPaperCNOTCount (m : ℕ) : ℕ := toffoliCNOTCount (mcxToffoliCount (m + 3)) + 2 + 1 + 1

/-- Per-block $T$-gate upper bound for $U_\ell$ (`circuit.tex:592`). -/
def uBlockPaperTGateCount (m : ℕ) : ℕ := toffoliTGateCount (mcxToffoliCount (m + 3))

/-- Total two-qubit gate estimate across `L` $U_\ell$ blocks plus `L` controlled rotations. -/
def completeCircuitPaperTwoQubitCount (L m : ℕ) : ℕ :=
  (∑ _k : Fin L, uBlockPaperCNOTCount m) + L

/-- Total $T$-gate estimate across `L` $U_\ell$ blocks (`circuit.tex:592`). -/
def completeCircuitPaperTGateCount (L m : ℕ) : ℕ := ∑ _k : Fin L, uBlockPaperTGateCount m

/-- Per-block CNOT count for $U_\ell$ with selection control $C_\ell$ restored on Slice 4 (`1`
CNOT on Slice 4 when `m = 0`; multi-controlled decomposition when `1 ≤ m`). -/
def uBlockRepairedCNOTCount (m : ℕ) : ℕ :=
  toffoliCNOTCount (mcxToffoliCount (m + 3)) + 2 + 1 +
    (if m = 0 then 1 else toffoliCNOTCount (mcxToffoliCount (m + 1)))

/-- Per-block $T$-gate count for $U_\ell$ with selection control $C_\ell$ restored on Slice 4 (`0`
$T$-gates on Slice 4 when `m = 0`). -/
def uBlockRepairedTGateCount (m : ℕ) : ℕ :=
  toffoliTGateCount (mcxToffoliCount (m + 3)) +
    (if m = 0 then 0 else toffoliTGateCount (mcxToffoliCount (m + 1)))

/-- Total two-qubit gate count across `L` repaired $U_\ell$ blocks plus `L` controlled rotations. -/
def completeCircuitRepairedTwoQubitCount (L m : ℕ) : ℕ :=
  (∑ _k : Fin L, uBlockRepairedCNOTCount m) + L

/-- Total $T$-gate count across `L` repaired $U_\ell$ blocks. -/
def completeCircuitRepairedTGateCount (L m : ℕ) : ℕ := ∑ _k : Fin L, uBlockRepairedTGateCount m

/-- Per-block gate-count synthesis (`circuit.tex:592`): `12 * m + 22` CNOTs and `14 * m + 21`
$T$-gates per $U_\ell$ block, dominating `uBlockDiag` for `1 ≤ m`. -/
theorem uBlockPaper_gate_counts (m : ℕ) :
    mcxToffoliCount 2 = 1 ∧
      mcxToffoliCount (m + 3) = 2 * m + 3 ∧
      uBlockPaperCNOTCount m = 12 * m + 22 ∧
      uBlockPaperTGateCount m = 14 * m + 21 ∧
      (1 ≤ m → toffoliCNOTCount (mcxToffoliCount (m + 1)) ≤ uBlockPaperCNOTCount m) := by
  simp only [mcxToffoliCount, uBlockPaperCNOTCount, uBlockPaperTGateCount, toffoliCNOTCount,
    toffoliTGateCount]
  refine ⟨by decide, ?_, ?_, ?_, fun hm ↦ ?_⟩ <;> split_ifs <;> omega

/-- Complete-circuit gate-count synthesis (`circuit.tex:592`): `12 * L * m + 23 * L` two-qubit
gates and `14 * L * m + 21 * L` $T$-gates. -/
theorem completeCircuitPaper_gate_counts (L m : ℕ) :
    completeCircuitPaperTwoQubitCount L m = 12 * L * m + 23 * L ∧
      completeCircuitPaperTGateCount L m = 14 * L * m + 21 * L := by
  have hb := uBlockPaper_gate_counts m
  simp only [completeCircuitPaperTwoQubitCount, completeCircuitPaperTGateCount, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, hb.2.2.1, hb.2.2.2.1]
  constructor <;> ring

/-- Degenerate `m = 0` (`L ≤ 1`) repaired Slice-4 gate counts: Slice 4 reduces to a single-control
CNOT, matching `uBlockPaperCNOTCount 0 = 22` and `uBlockPaperTGateCount 0 = 21`. -/
theorem completeCircuitRepaired_zero_gate_counts (L : ℕ) :
    uBlockRepairedCNOTCount 0 = 22 ∧
      uBlockRepairedTGateCount 0 = 21 ∧
      completeCircuitRepairedTwoQubitCount L 0 = 23 * L ∧
      completeCircuitRepairedTGateCount L 0 = 21 * L := by
  have h0 : uBlockRepairedCNOTCount 0 = 22 := by decide
  have ht : uBlockRepairedTGateCount 0 = 21 := by decide
  refine ⟨h0, ht, ?_, ?_⟩ <;>
    (simp only [completeCircuitRepairedTwoQubitCount, completeCircuitRepairedTGateCount,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h0, ht]; ring)

/-- Repaired Slice-4 gate-count synthesis (`1 ≤ m`): `24 * L * m + 16 * L` two-qubit gates and
`28 * L * m + 14 * L` $T$-gates across `L` repaired $U_\ell$ blocks. -/
theorem completeCircuitRepaired_gate_counts (L : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    mcxToffoliCount (m + 1) = 2 * m - 1 ∧
      uBlockRepairedCNOTCount m = 24 * m + 15 ∧
      uBlockRepairedTGateCount m = 28 * m + 14 ∧
      completeCircuitRepairedTwoQubitCount L m = 24 * L * m + 16 * L ∧
      completeCircuitRepairedTGateCount L m = 28 * L * m + 14 * L := by
  have h1 : mcxToffoliCount (m + 1) = 2 * m - 1 := by
    simp only [mcxToffoliCount]; split_ifs <;> omega
  have h2 : uBlockRepairedCNOTCount m = 24 * m + 15 := by
    simp only [uBlockRepairedCNOTCount, toffoliCNOTCount, mcxToffoliCount]
    split_ifs <;> omega
  have h3 : uBlockRepairedTGateCount m = 28 * m + 14 := by
    simp only [uBlockRepairedTGateCount, toffoliTGateCount, mcxToffoliCount]
    split_ifs <;> omega
  refine ⟨h1, h2, h3, ?_, ?_⟩ <;>
    (simp only [completeCircuitRepairedTwoQubitCount, completeCircuitRepairedTGateCount,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h2, h3]; ring)

/-- Canonical `m = Nat.clog 2 L` specialization of `uhCompleteCircuit_isExactQubitBlockEncoding`
using `⌈log₂ L⌉ + 3` ancilla qubits (`circuit.tex:592`, `conclusion.tex:4`). -/
theorem uhCompleteCircuit_clog_isExactQubitBlockEncoding {L : ℕ} (n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) (hv : ∀ k : Fin L, -1 ≤ v k ∧ v k ≤ 1) :
    IsExactQubitBlockEncoding (Nat.clog 2 L + 3) n (2 ^ Nat.clog 2 L)
      ((uhCompleteCircuit (Nat.clog 2 L) n terms v).reindex
        (uhAncillaEquiv (Nat.clog 2 L) n) (uhAncillaEquiv (Nat.clog 2 L) n))
      (quasiPairingHamiltonian terms v) :=
  uhCompleteCircuit_isExactQubitBlockEncoding (Nat.clog 2 L) n (Nat.le_pow_clog (by decide) L)
    terms v hv

private lemma clog_add_three_le_const_mul_log {C d : ℕ} {L : ℕ → ℕ}
    (hL : ∀ n, L n ≤ C * n ^ d) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ n : ℕ, 2 ≤ n →
      ((Nat.clog 2 (L n) + 3 : ℕ) : ℝ) ≤ c₀ * Real.log (n : ℝ) := by
  let C' : ℕ := max C 1
  have hC'_pos : (0 : ℝ) < (C' : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right C 1)
  have hC'_one : (1 : ℝ) ≤ (C' : ℝ) := by exact_mod_cast le_max_right C 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₀ : ℝ := (Real.log (C' : ℝ) / Real.log 2 + (d : ℝ) + 4) / Real.log 2
  have hc₀_nonneg : 0 ≤ c₀ := by
    have := Real.log_nonneg hC'_one; positivity
  refine ⟨c₀, hc₀_nonneg, fun n hn ↦ ?_⟩
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hn_real
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlog2_le
  have hC'_term : Real.log (C' : ℝ) ≤ (Real.log (C' : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
    calc Real.log (C' : ℝ) = (Real.log (C' : ℝ) / Real.log 2) * Real.log 2 :=
        (div_mul_cancel₀ _ hlog2_pos.ne').symm
      _ ≤ (Real.log (C' : ℝ) / Real.log 2) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left hlog2_le (div_nonneg (Real.log_nonneg hC'_one) hlog2_pos.le)
  have hrhs_eq : c₀ * Real.log (n : ℝ) =
      ((Real.log (C' : ℝ) / Real.log 2 + (d : ℝ) + 4) * Real.log (n : ℝ)) / Real.log 2 := by
    dsimp [c₀]; ring
  rw [hrhs_eq, le_div_iff₀ hlog2_pos]
  by_cases hLn : L n ≤ 1
  · rw [Nat.clog_of_right_le_one hLn 2, zero_add, Nat.cast_ofNat]
    have : 0 ≤ (Real.log (C' : ℝ) / Real.log 2 + (d : ℝ) + 1) * Real.log (n : ℝ) := by
      have := div_nonneg (Real.log_nonneg hC'_one) hlog2_pos.le; positivity
    linarith
  · have h1lt : 1 < L n := Nat.lt_of_not_ge hLn
    have hm_pos : 1 ≤ Nat.clog 2 (L n) := Nat.clog_pos (by decide) h1lt
    have hpow_nat : 2 ^ (Nat.clog 2 (L n) - 1) ≤ C' * n ^ d := by
      have hlt : 2 ^ (Nat.clog 2 (L n) - 1) < L n := by
        by_contra hle
        have hclog : Nat.clog 2 (L n) ≤ Nat.clog 2 (L n) - 1 :=
          (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.le_of_not_lt hle)
        omega
      exact hlt.le.trans ((hL n).trans (Nat.mul_le_mul_right (n ^ d) (le_max_left C 1)))
    have hpow_real : (2 : ℝ) ^ (Nat.clog 2 (L n) - 1) ≤ (C' : ℝ) * (n : ℝ) ^ d := by
      exact_mod_cast hpow_nat
    have hle1 := (Real.log_pow 2 (Nat.clog 2 (L n) - 1)).symm
    have hle2 := Real.log_le_log (by positivity) hpow_real
    have hle3 : Real.log ((C' : ℝ) * (n : ℝ) ^ d) =
        Real.log (C' : ℝ) + (d : ℝ) * Real.log (n : ℝ) := by
      rw [Real.log_mul hC'_pos.ne' (by positivity), Real.log_pow]
    have hcast_m : ((Nat.clog 2 (L n) + 3 : ℕ) : ℝ) = ((Nat.clog 2 (L n) - 1 : ℕ) : ℝ) + 4 := by
      rw [Nat.cast_add, Nat.cast_sub hm_pos]; ring
    rw [hcast_m, add_mul]; linarith

private lemma gateSeq_isBigO_pow_mul_log {C d A : ℕ} {L G : ℕ → ℕ}
    (hL : ∀ n, L n ≤ C * n ^ d) (hG : ∀ n, G n ≤ A * L n * (Nat.clog 2 (L n) + 3)) :
    (fun n : ℕ ↦ (G n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ d * Real.log (n : ℝ) := by
  obtain ⟨c₀, _, hclog⟩ := clog_add_three_le_const_mul_log hL
  rw [Asymptotics.isBigO_iff]
  refine ⟨(A : ℝ) * (C : ℝ) * c₀, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans (Real.log_le_log (by norm_num) hn_real)
  have hG_real : (G n : ℝ) ≤ (A : ℝ) * (L n : ℝ) * ((Nat.clog 2 (L n) + 3 : ℕ) : ℝ) := by
    exact_mod_cast hG n
  have hL_real : (L n : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ d := by exact_mod_cast hL n
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (by positivity) hlog_nonneg)]
  calc (G n : ℝ) ≤ (A : ℝ) * (L n : ℝ) * ((Nat.clog 2 (L n) + 3 : ℕ) : ℝ) := hG_real
    _ ≤ (A : ℝ) * ((C : ℝ) * (n : ℝ) ^ d) * (c₀ * Real.log (n : ℝ)) := by
      have hm := hclog n hn; gcongr
    _ = (A : ℝ) * (C : ℝ) * c₀ * ((n : ℝ) ^ d * Real.log (n : ℝ)) := by ring

/-- **Asymptotic Ancilla and Gate-Complexity Theorem (`circuit.tex:592-594`)**:
When `L n ≤ C * n ^ d` and `m n = Nat.clog 2 (L n)`, the ancilla count `m n + 3` is
$\mathcal{O}(\log n)$ and the two-qubit and $T$-gate counts (literal and repaired Slice 4) are
$\mathcal{O}(n^d \log n)$ as $n \to \infty$. -/
theorem completeCircuit_gate_complexity_isBigO {C d : ℕ} {L : ℕ → ℕ}
    (hL : ∀ n, L n ≤ C * n ^ d) :
    ((fun n : ℕ ↦ ((Nat.clog 2 (L n) + 3 : ℕ) : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.log (n : ℝ)) ∧
    ((fun n : ℕ ↦ (completeCircuitPaperTwoQubitCount (L n) (Nat.clog 2 (L n)) : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ d * Real.log (n : ℝ)) ∧
    ((fun n : ℕ ↦ (completeCircuitPaperTGateCount (L n) (Nat.clog 2 (L n)) : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ d * Real.log (n : ℝ)) ∧
    ((fun n : ℕ ↦ (completeCircuitRepairedTwoQubitCount (L n) (Nat.clog 2 (L n)) : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ d * Real.log (n : ℝ)) ∧
    ((fun n : ℕ ↦ (completeCircuitRepairedTGateCount (L n) (Nat.clog 2 (L n)) : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ d * Real.log (n : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c₀, _, hclog⟩ := clog_add_three_le_const_mul_log hL
    rw [Asymptotics.isBigO_iff]
    refine ⟨c₀, Filter.eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩⟩
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le.trans (Real.log_le_log (by norm_num) hn_real)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nonneg]
    exact hclog n hn
  · refine gateSeq_isBigO_pow_mul_log (A := 23) hL fun n ↦ ?_
    rw [(completeCircuitPaper_gate_counts (L n) (Nat.clog 2 (L n))).1]; nlinarith
  · refine gateSeq_isBigO_pow_mul_log (A := 14) hL fun n ↦ ?_
    rw [(completeCircuitPaper_gate_counts (L n) (Nat.clog 2 (L n))).2]; nlinarith
  · refine gateSeq_isBigO_pow_mul_log (A := 25) hL fun n ↦ ?_
    by_cases hm : Nat.clog 2 (L n) = 0
    · rw [hm, (completeCircuitRepaired_zero_gate_counts (L n)).2.2.1]; nlinarith
    · rw [(completeCircuitRepaired_gate_counts (L n) (Nat.pos_of_ne_zero hm)).2.2.2.1]
      nlinarith
  · refine gateSeq_isBigO_pow_mul_log (A := 28) hL fun n ↦ ?_
    by_cases hm : Nat.clog 2 (L n) = 0
    · rw [hm, (completeCircuitRepaired_zero_gate_counts (L n)).2.2.2]; nlinarith
    · rw [(completeCircuitRepaired_gate_counts (L n) (Nat.pos_of_ne_zero hm)).2.2.2.2]
      nlinarith

/-- Concrete quadratic specialization (`L n = n ^ 2`): $\mathcal{O}(\log n)$ ancillas and
$\mathcal{O}(n^2 \log n)$ two-qubit and $T$-gates. -/
theorem pairingModel_quadratic_gate_complexity_isBigO :
    ((fun n : ℕ ↦ ((Nat.clog 2 (n ^ 2) + 3 : ℕ) : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ Real.log (n : ℝ)) ∧
    ((fun n : ℕ ↦ (completeCircuitPaperTwoQubitCount (n ^ 2) (Nat.clog 2 (n ^ 2)) : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) ∧
    ((fun n : ℕ ↦ (completeCircuitPaperTGateCount (n ^ 2) (Nat.clog 2 (n ^ 2)) : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log (n : ℝ)) := by
  have h := completeCircuit_gate_complexity_isBigO (C := 1) (d := 2) (L := fun n ↦ n ^ 2)
    (fun _ ↦ by simp)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Exact Syntactic Bridge for Literal Figure 6 Gate Counts (`circuit.tex:592`)**:
for any off-diagonal term tuple `terms`, the syntactic counters `twoQubitCount`, `cnotCount`,
`mcryCount`, and `tGateCount` of the compiled Clifford+$T$+$CR_y$ circuit
`completeCircuitTwoCNOTLiteralGates m n terms v` equal `completeCircuitPaperTwoQubitCount L m`
(`12 * L * m + 23 * L`), `12 * L * m + 22 * L`, `L`, and `completeCircuitPaperTGateCount L m`
(`14 * L * m + 21 * L`). -/
theorem completeCircuitPaper_counts_eq_syntactic_offDiag {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (hoff : ∀ k : Fin L, (terms k).1 ≠ (terms k).2)
    (v : Fin L → ℝ) :
    twoQubitCount (completeCircuitTwoCNOTLiteralGates m n terms v) =
        completeCircuitPaperTwoQubitCount L m ∧
      cnotCount (completeCircuitTwoCNOTLiteralGates m n terms v) = 12 * L * m + 22 * L ∧
      mcryCount (completeCircuitTwoCNOTLiteralGates m n terms v) = L ∧
      tGateCount (completeCircuitTwoCNOTLiteralGates m n terms v) =
        completeCircuitPaperTGateCount L m := by
  have hs := completeCircuitTwoCNOTLiteralGates_counts_of_offDiag m n terms hoff v
  have hp := completeCircuitPaper_gate_counts L m
  exact ⟨hs.1.trans hp.1.symm, hs.2.1, hs.2.2.1, hs.2.2.2.trans hp.2.symm⟩

/-- **General Syntactic Dominance for Literal Figure 6 Gate Counts**:
for every `terms : Fin L → Fin n × Fin n` (including diagonal terms `p = q`), the syntactic gate
counts of `completeCircuitTwoCNOTLiteralGates m n terms v` are bounded above by
`completeCircuitPaperTwoQubitCount L m` and `completeCircuitPaperTGateCount L m`. -/
theorem completeCircuitPaper_counts_le_syntactic {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    twoQubitCount (completeCircuitTwoCNOTLiteralGates m n terms v) ≤
        completeCircuitPaperTwoQubitCount L m ∧
      cnotCount (completeCircuitTwoCNOTLiteralGates m n terms v) ≤ 12 * L * m + 22 * L ∧
      mcryCount (completeCircuitTwoCNOTLiteralGates m n terms v) = L ∧
      tGateCount (completeCircuitTwoCNOTLiteralGates m n terms v) ≤
        completeCircuitPaperTGateCount L m := by
  have hs := completeCircuitTwoCNOTLiteralGates_counts_le m n terms v
  have hp := completeCircuitPaper_gate_counts L m
  exact ⟨hs.1.trans_eq hp.1.symm, hs.2.1, hs.2.2.1, hs.2.2.2.trans_eq hp.2.symm⟩

/-- **Exact Syntactic Bridge for Repaired Slice-4 Gate Counts**:
links the verified V-chain compilation `completeCircuitTwoCNOTGates m n terms v` (for off-diagonal
`terms`) directly to `completeCircuitRepairedTwoQubitCount L m` and
`completeCircuitRepairedTGateCount L m` for both `m = 0` and `1 ≤ m`. -/
theorem completeCircuitRepaired_counts_eq_syntactic_offDiag {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (hoff : ∀ k : Fin L, (terms k).1 ≠ (terms k).2)
    (v : Fin L → ℝ) :
    twoQubitCount (completeCircuitTwoCNOTGates m n terms v) =
        completeCircuitRepairedTwoQubitCount L m ∧
      mcryCount (completeCircuitTwoCNOTGates m n terms v) = L ∧
      tGateCount (completeCircuitTwoCNOTGates m n terms v) =
        completeCircuitRepairedTGateCount L m := by
  by_cases hm : m = 0
  · subst hm
    have hs := completeCircuitTwoCNOTGates_zero_counts_of_offDiag n terms hoff v
    have hr := completeCircuitRepaired_zero_gate_counts L
    exact ⟨hs.1.trans hr.2.2.1.symm, hs.2.2.1, hs.2.2.2.trans hr.2.2.2.symm⟩
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hs := completeCircuitTwoCNOTGates_counts_of_offDiag hm1 n terms hoff v
    have hr := completeCircuitRepaired_gate_counts L hm1
    exact ⟨hs.1.trans hr.2.2.2.1.symm, hs.2.2.1, hs.2.2.2.trans hr.2.2.2.2.symm⟩

/-- **General Syntactic Dominance for Repaired Slice-4 Gate Counts**:
for every `terms : Fin L → Fin n × Fin n` (including diagonal terms), the syntactic gate counts
of `completeCircuitTwoCNOTGates m n terms v` are bounded above by
`completeCircuitRepairedTwoQubitCount L m` and `completeCircuitRepairedTGateCount L m`. -/
theorem completeCircuitRepaired_counts_le_syntactic {L : ℕ} (m n : ℕ)
    (terms : Fin L → Fin n × Fin n) (v : Fin L → ℝ) :
    twoQubitCount (completeCircuitTwoCNOTGates m n terms v) ≤
        completeCircuitRepairedTwoQubitCount L m ∧
      mcryCount (completeCircuitTwoCNOTGates m n terms v) = L ∧
      tGateCount (completeCircuitTwoCNOTGates m n terms v) ≤
        completeCircuitRepairedTGateCount L m := by
  have hs := completeCircuitTwoCNOTGates_counts_le m n terms v
  by_cases hm : m = 0
  · subst hm
    have hr := completeCircuitRepaired_zero_gate_counts L
    have hs0 := hs.1 rfl
    exact ⟨hs0.1.trans_eq hr.2.2.1.symm, hs0.2.2.1, hs0.2.2.2.trans_eq hr.2.2.2.symm⟩
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    have hr := completeCircuitRepaired_gate_counts L hm1
    have hs1 := hs.2 hm1
    exact ⟨hs1.1.trans_eq hr.2.2.2.1.symm, hs1.2.2.1, hs1.2.2.2.trans_eq hr.2.2.2.2.symm⟩

/-- **Asymptotic Complexity of Compiled Syntactic Gate Lists (`circuit.tex:592-594`)**:
when `L n ≤ C * n ^ d` and `m n = Nat.clog 2 (L n)`, the actual syntactic `twoQubitCount` and
`tGateCount` of BOTH `completeCircuitTwoCNOTLiteralGates (m n) n (terms n) (v n)` and the
repaired `completeCircuitTwoCNOTGates (m n) n (terms n) (v n)` scale as
$\mathcal{O}(n^d \log n)$. -/
theorem completeCircuit_syntactic_gate_complexity_isBigO {C d : ℕ} {L : ℕ → ℕ}
    (hL : ∀ n, L n ≤ C * n ^ d)
    (terms : ∀ n : ℕ, Fin (L n) → Fin n × Fin n) (v : ∀ n : ℕ, Fin (L n) → ℝ) :
    ((fun n : ℕ ↦
        (twoQubitCount (completeCircuitTwoCNOTLiteralGates
          (Nat.clog 2 (L n)) n (terms n) (v n)) : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ d * Real.log (n : ℝ)) ∧
    ((fun n : ℕ ↦
        (tGateCount (completeCircuitTwoCNOTLiteralGates
          (Nat.clog 2 (L n)) n (terms n) (v n)) : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ d * Real.log (n : ℝ)) ∧
    ((fun n : ℕ ↦
        (twoQubitCount (completeCircuitTwoCNOTGates
          (Nat.clog 2 (L n)) n (terms n) (v n)) : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ d * Real.log (n : ℝ)) ∧
    ((fun n : ℕ ↦
        (tGateCount (completeCircuitTwoCNOTGates
          (Nat.clog 2 (L n)) n (terms n) (v n)) : ℝ))
      =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ d * Real.log (n : ℝ)) := by
  have hbig := completeCircuit_gate_complexity_isBigO hL
  have hlit_le : ∀ n : ℕ,
      twoQubitCount (completeCircuitTwoCNOTLiteralGates
          (Nat.clog 2 (L n)) n (terms n) (v n)) ≤
        completeCircuitPaperTwoQubitCount (L n) (Nat.clog 2 (L n)) ∧
      tGateCount (completeCircuitTwoCNOTLiteralGates
          (Nat.clog 2 (L n)) n (terms n) (v n)) ≤
        completeCircuitPaperTGateCount (L n) (Nat.clog 2 (L n)) := fun n ↦
    let h := completeCircuitPaper_counts_le_syntactic (Nat.clog 2 (L n)) n (terms n) (v n)
    ⟨h.1, h.2.2.2⟩
  have hrep_le : ∀ n : ℕ,
      twoQubitCount (completeCircuitTwoCNOTGates
          (Nat.clog 2 (L n)) n (terms n) (v n)) ≤
        completeCircuitRepairedTwoQubitCount (L n) (Nat.clog 2 (L n)) ∧
      tGateCount (completeCircuitTwoCNOTGates
          (Nat.clog 2 (L n)) n (terms n) (v n)) ≤
        completeCircuitRepairedTGateCount (L n) (Nat.clog 2 (L n)) := fun n ↦
    let h := completeCircuitRepaired_counts_le_syntactic (Nat.clog 2 (L n)) n (terms n) (v n)
    ⟨h.1, h.2.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Asymptotics.isBigO_of_le Filter.atTop fun n ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (hlit_le n).1).trans hbig.2.1
  · exact (Asymptotics.isBigO_of_le Filter.atTop fun n ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (hlit_le n).2).trans hbig.2.2.1
  · exact (Asymptotics.isBigO_of_le Filter.atTop fun n ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (hrep_le n).1).trans hbig.2.2.2.1
  · exact (Asymptotics.isBigO_of_le Filter.atTop fun n ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (hrep_le n).2).trans hbig.2.2.2.2

end Papers.arxiv_2402_11205
