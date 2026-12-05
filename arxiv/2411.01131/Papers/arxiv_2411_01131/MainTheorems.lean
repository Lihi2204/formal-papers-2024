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

public import Papers.arxiv_2411_01131.Comparator
public import Papers.arxiv_2411_01131.LinearCombPoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Piecewise Polynomial State Preparation — Theorems 2 & 8

Unconditional formalization (under standard Lean axioms) of the piecewise polynomial quantum
state-preparation algorithm of `arXiv:2411.01131` (Section 3 & Appendix E,
`main.tex:247-267`, `664-726`):

- `piecewiseAncCount`: ancilla count `≤ 2n - 1` for all `n ≥ 1`.
- `intervalIndicatorClean`, `intervalIndicatorCompact`: explicit interval-membership indicator
  circuits flipping indicator qubit `c` iff `L ≤ bitsToNat (x ∘ reg) < R`.
- `piecewise_polynomial_statePrep`: Theorem 2 (`main.tex:247-267`) & Theorem 8
  (`main.tex:703-726`), preparing `discreteFunctionState n a b f` for any `G`-piece piecewise
  polynomial `f` on a normalized `n`-qubit coordinate grid with `≤ 2n - 1` ancillas,
  `≤ 16400 * (∑ g, Q g) * n ^ 2` single-qubit gates, `≤ 10500 * (∑ g, Q g) * n ^ 2` CNOTs,
  and exact success probability `‖unnormFunctionState n a b f‖² / (2^n * Λ²)`.
-/

public section

namespace Papers.arxiv_2411_01131

open Cslib.Quantum Polynomial Complex Finset Matrix

/-! ### Part 1: Interval Indicator Circuits (`L ≤ k < R`) -/

private theorem xor_decide_interval {L R : ℕ} (hLR : L ≤ R) (k : ℕ) (b : Bool) :
    ((b ^^ decide (L ≤ k)) ^^ decide (R ≤ k)) = (b ^^ decide (L ≤ k ∧ k < R)) := by
  by_cases h1 : L ≤ k
  · by_cases h2 : R ≤ k
    · have hlt : ¬(k < R) := by omega
      simp [h1, h2, hlt]
    · have hlt : k < R := by omega
      simp [h1, h2, hlt]
  · have h2 : ¬(R ≤ k) := by omega
    simp [h1, h2]

/-- Clean-ancilla interval indicator circuit for `n ≥ 1`: XORs `L ≤ bitsToNat (x ∘ reg) < R`
into indicator wire `c` using `n - 1` clean ancillas (`≤ 32n + 68` 1q gates, `≤ 24n` CNOTs). -/
noncomputable def intervalIndicatorClean {N n : ℕ} (hn : 1 ≤ n) (L R : ℕ)
    (reg : Fin n ↪ Fin N) (c : Fin N) (ancs : Fin (n - 1) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) : Circuit N :=
  comparatorCircuit hn L reg c ancs hc hdisj hca ++
    comparatorCircuit hn R reg c ancs hc hdisj hca

theorem isOver_elementary_intervalIndicatorClean {N n : ℕ} (hn : 1 ≤ n) (L R : ℕ)
    (reg : Fin n ↪ Fin N) (c : Fin N) (ancs : Fin (n - 1) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) :
    (intervalIndicatorClean hn L R reg c ancs hc hdisj hca).IsOver elementaryGateSet :=
  isOver_append (isOver_elementary_comparatorCircuit hn L reg c ancs hc hdisj hca)
    (isOver_elementary_comparatorCircuit hn R reg c ancs hc hdisj hca)

theorem oneQubitCount_intervalIndicatorClean_le {N n : ℕ} (hn : 1 ≤ n) (L R : ℕ)
    (reg : Fin n ↪ Fin N) (c : Fin N) (ancs : Fin (n - 1) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) :
    oneQubitCount (intervalIndicatorClean hn L R reg c ancs hc hdisj hca) ≤ 32 * n + 68 := by
  unfold intervalIndicatorClean
  rw [oneQubitCount_append]
  have h1 := oneQubitCount_comparatorCircuit_le hn L reg c ancs hc hdisj hca
  have h2 := oneQubitCount_comparatorCircuit_le hn R reg c ancs hc hdisj hca
  omega

theorem cnotCount_intervalIndicatorClean_le {N n : ℕ} (hn : 1 ≤ n) (L R : ℕ)
    (reg : Fin n ↪ Fin N) (c : Fin N) (ancs : Fin (n - 1) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) :
    cnotCount (intervalIndicatorClean hn L R reg c ancs hc hdisj hca) ≤ 24 * n := by
  unfold intervalIndicatorClean
  rw [cnotCount_append]
  have h1 := cnotCount_comparatorCircuit_le hn L reg c ancs hc hdisj hca
  have h2 := cnotCount_comparatorCircuit_le hn R reg c ancs hc hdisj hca
  omega

theorem eval_intervalIndicatorClean_ket {N n : ℕ} (hn : 1 ≤ n) {L R : ℕ} (hLR : L ≤ R)
    (reg : Fin n ↪ Fin N) (c : Fin N) (ancs : Fin (n - 1) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c)
    (x : Fin N → Bool) (hanc : ∀ j : Fin (n - 1), x (ancs j) = false) :
    Circuit.eval (intervalIndicatorClean hn L R reg c ancs hc hdisj hca) (ket x) =
      ket (Function.update x c
        (x c ^^ decide (L ≤ bitsToNat (x ∘ reg) ∧ bitsToNat (x ∘ reg) < R))) := by
  unfold intervalIndicatorClean
  rw [Circuit.eval_append, eval_comparatorCircuit_ket hn L reg c ancs hc hdisj hca x hanc]
  have hanc' : ∀ j : Fin (n - 1),
      Function.update x c (x c ^^ decide (L ≤ bitsToNat (x ∘ reg))) (ancs j) = false := fun j ↦ by
    rw [Function.update_of_ne (hca j)]; exact hanc j
  rw [eval_comparatorCircuit_ket hn R reg c ancs hc hdisj hca _ hanc']
  have hreg : Function.update x c (x c ^^ decide (L ≤ bitsToNat (x ∘ reg))) ∘ reg = x ∘ reg := by
    funext i; exact Function.update_of_ne (hc i) _ _
  rw [hreg, Function.update_self, Function.update_idem, xor_decide_interval hLR]

/-- Compact interval indicator circuit for `n ≥ 3`: XORs `decide (L ≤ bitsToNat (x ∘ reg) < R)`
into indicator wire `c` using `n - 3` clean ancillas and `1` dirty ancilla `d` (restored
identically from any arbitrary state), in `≤ 32n + 20` 1q gates and `≤ 24n + 16` CNOTs. -/
noncomputable def intervalIndicatorCompact {N n : ℕ} (hn : 3 ≤ n) (L R : ℕ)
    (reg : Fin n ↪ Fin N) (c d : Fin N) (ancs : Fin (n - 3) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hd : ∀ i, reg i ≠ d) (hcd : d ≠ c)
    (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) (hda : ∀ j, d ≠ ancs j) : Circuit N :=
  compactComparatorCircuit hn L reg c d ancs hc hd hcd hdisj hca hda ++
    compactComparatorCircuit hn R reg c d ancs hc hd hcd hdisj hca hda

theorem isOver_elementary_intervalIndicatorCompact {N n : ℕ} (hn : 3 ≤ n) (L R : ℕ)
    (reg : Fin n ↪ Fin N) (c d : Fin N) (ancs : Fin (n - 3) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hd : ∀ i, reg i ≠ d) (hcd : d ≠ c)
    (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) (hda : ∀ j, d ≠ ancs j) :
    (intervalIndicatorCompact hn L R reg c d ancs hc hd hcd hdisj hca hda).IsOver
      elementaryGateSet :=
  isOver_append
    (isOver_elementary_compactComparatorCircuit hn L reg c d ancs hc hd hcd hdisj hca hda)
    (isOver_elementary_compactComparatorCircuit hn R reg c d ancs hc hd hcd hdisj hca hda)

theorem oneQubitCount_intervalIndicatorCompact_le {N n : ℕ} (hn : 3 ≤ n) (L R : ℕ)
    (reg : Fin n ↪ Fin N) (c d : Fin N) (ancs : Fin (n - 3) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hd : ∀ i, reg i ≠ d) (hcd : d ≠ c)
    (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) (hda : ∀ j, d ≠ ancs j) :
    oneQubitCount (intervalIndicatorCompact hn L R reg c d ancs hc hd hcd hdisj hca hda) ≤
      32 * n + 20 := by
  unfold intervalIndicatorCompact
  rw [oneQubitCount_append]
  have h1 := oneQubitCount_compactComparatorCircuit_le hn L reg c d ancs hc hd hcd hdisj hca hda
  have h2 := oneQubitCount_compactComparatorCircuit_le hn R reg c d ancs hc hd hcd hdisj hca hda
  omega

theorem cnotCount_intervalIndicatorCompact_le {N n : ℕ} (hn : 3 ≤ n) (L R : ℕ)
    (reg : Fin n ↪ Fin N) (c d : Fin N) (ancs : Fin (n - 3) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hd : ∀ i, reg i ≠ d) (hcd : d ≠ c)
    (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) (hda : ∀ j, d ≠ ancs j) :
    cnotCount (intervalIndicatorCompact hn L R reg c d ancs hc hd hcd hdisj hca hda) ≤
      24 * n + 16 := by
  unfold intervalIndicatorCompact
  rw [cnotCount_append]
  have h1 := cnotCount_compactComparatorCircuit_le hn L reg c d ancs hc hd hcd hdisj hca hda
  have h2 := cnotCount_compactComparatorCircuit_le hn R reg c d ancs hc hd hcd hdisj hca hda
  omega

theorem eval_intervalIndicatorCompact_ket {N n : ℕ} (hn : 3 ≤ n) {L R : ℕ} (hLR : L ≤ R)
    (reg : Fin n ↪ Fin N) (c d : Fin N) (ancs : Fin (n - 3) ↪ Fin N)
    (hc : ∀ i, reg i ≠ c) (hd : ∀ i, reg i ≠ d) (hcd : d ≠ c)
    (hdisj : ∀ i j, reg i ≠ ancs j) (hca : ∀ j, ancs j ≠ c) (hda : ∀ j, d ≠ ancs j)
    (x : Fin N → Bool) (hanc : ∀ j : Fin (n - 3), x (ancs j) = false) :
    Circuit.eval (intervalIndicatorCompact hn L R reg c d ancs hc hd hcd hdisj hca hda) (ket x) =
      ket (Function.update x c
        (x c ^^ decide (L ≤ bitsToNat (x ∘ reg) ∧ bitsToNat (x ∘ reg) < R))) := by
  unfold intervalIndicatorCompact
  rw [Circuit.eval_append,
    eval_compactComparatorCircuit_ket hn L reg c d ancs hc hd hcd hdisj hca hda x hanc]
  have hanc' : ∀ j : Fin (n - 3),
      Function.update x c (x c ^^ decide (L ≤ bitsToNat (x ∘ reg))) (ancs j) = false := fun j ↦ by
    rw [Function.update_of_ne (hca j)]; exact hanc j
  rw [eval_compactComparatorCircuit_ket hn R reg c d ancs hc hd hcd hdisj hca hda _ hanc']
  have hreg : Function.update x c (x c ^^ decide (L ≤ bitsToNat (x ∘ reg))) ∘ reg = x ∘ reg := by
    funext i; exact Function.update_of_ne (hc i) _ _
  rw [hreg, Function.update_self, Function.update_idem, xor_decide_interval hLR]

/-! ### Part 2: Wire-Embedding & Zero-Interference Piecewise Loop -/

/-- Pure ancilla count for Theorem 2 / Theorem 8 (`≤ 2n - 1` for all `n ≥ 1`):
`1` for `n = 1` (indicator only), `2` for `n = 2` (indicator + 1 clean comparator ancilla),
and `2n - 1` for `n ≥ 3` (`n + 1` oracle ancillas with wire 0 reused as dirty comparator ancilla,
`1` indicator qubit, and `n - 3` clean comparator ancillas). -/
def piecewiseAncCount (n : ℕ) : ℕ :=
  if n = 1 then 1 else if n = 2 then 2 else 2 * n - 1

theorem piecewiseAncCount_le (n : ℕ) : piecewiseAncCount n ≤ 2 * n - 1 := by
  unfold piecewiseAncCount
  split_ifs <;> omega

private def pwOraEmb {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount) :
    Fin (4 + (oA + n)) ↪ Fin (4 + (ancCount + n)) where
  toFun i :=
    if i.1 < 4 + oA then ⟨i.1, by omega⟩
    else ⟨i.1 + (ancCount - oA), by have := i.2; omega⟩
  inj' i j h := Fin.ext (by
    have hv := congrArg Fin.val h
    dsimp only at hv
    by_cases hi : i.1 < 4 + oA <;> by_cases hj : j.1 < 4 + oA <;>
      simp only [hi, hj, ↓reduceIte] at hv <;> omega)

@[simp]
private theorem pwOraEmb_apply {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount)
    (i : Fin (4 + (oA + n))) :
    pwOraEmb (n := n) hoA i =
      if i.1 < 4 + oA then ⟨i.1, by omega⟩
      else ⟨i.1 + (ancCount - oA), by have := i.2; omega⟩ := rfl

private def pwGapEmb {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount) :
    Fin (ancCount - oA) ↪ Fin (4 + (ancCount + n)) where
  toFun j := ⟨4 + oA + j.1, by have := j.2; omega⟩
  inj' _ _ h := Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)

@[simp]
private theorem pwGapEmb_apply {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount)
    (j : Fin (ancCount - oA)) :
    pwGapEmb (n := n) hoA j = ⟨4 + oA + j.1, by have := j.2; omega⟩ := rfl

private theorem pwOraEmb_ne_gap {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount)
    (i : Fin (4 + (oA + n))) (j : Fin (ancCount - oA)) :
    pwOraEmb hoA i ≠ pwGapEmb hoA j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [pwOraEmb_apply, pwGapEmb_apply] at hv
  have := j.2
  by_cases hi : i.1 < 4 + oA <;> simp only [hi, ↓reduceIte] at hv <;> omega

private def pwSplitEquiv {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount) :
    (Fin (ancCount - oA) → Bool) × (Fin (4 + (oA + n)) → Bool) ≃
      (Fin (4 + (ancCount + n)) → Bool) where
  toFun p i :=
    if h1 : i.1 < 4 + oA then p.2 ⟨i.1, by omega⟩
    else if h2 : i.1 < 4 + ancCount then p.1 ⟨i.1 - (4 + oA), by omega⟩
    else p.2 ⟨i.1 - (ancCount - oA), by have := i.2; omega⟩
  invFun z := (z ∘ pwGapEmb hoA, z ∘ pwOraEmb hoA)
  left_inv := fun ⟨g, y⟩ ↦ by
    ext i
    · dsimp only [Function.comp_apply, pwGapEmb_apply]
      have h1 : ¬(4 + oA + i.1 < 4 + oA) := by omega
      have h2 : 4 + oA + i.1 < 4 + ancCount := by have := i.2; omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg g (Fin.ext (by dsimp only; omega))
    · dsimp only [Function.comp_apply, pwOraEmb_apply]
      by_cases hi : i.1 < 4 + oA
      · simp only [hi, ↓reduceIte, ↓reduceDIte]
      · simp only [hi, ↓reduceIte]
        have h1 : ¬(i.1 + (ancCount - oA) < 4 + oA) := by omega
        have h2 : ¬(i.1 + (ancCount - oA) < 4 + ancCount) := by omega
        simp only [h1, h2, ↓reduceDIte]
        exact congrArg y (Fin.ext (by dsimp only; omega))
  right_inv z := by
    funext i
    by_cases h1 : i.1 < 4 + oA
    · dsimp only; rw [dite_eq_left h1]
      exact congrArg z (Fin.ext (by simp [pwOraEmb_apply, h1]))
    · by_cases h2 : i.1 < 4 + ancCount
      · dsimp only; rw [dite_eq_right h1, dite_eq_left h2]
        exact congrArg z (Fin.ext (by simp [pwGapEmb_apply]; omega))
      · dsimp only; rw [dite_eq_right h1, dite_eq_right h2]
        have hlt : ¬(i.1 - (ancCount - oA) < 4 + oA) := by omega
        exact congrArg z (Fin.ext (by simp [pwOraEmb_apply, hlt]; omega))

private noncomputable def pwLiftState {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount)
    (gap : Fin (ancCount - oA) → Bool) (φ : Qubits (4 + (oA + n))) :
    Qubits (4 + (ancCount + n)) :=
  WithLp.toLp 2 fun z ↦
    if z ∘ pwGapEmb hoA = gap then φ.ofLp (z ∘ pwOraEmb hoA) else 0

private theorem pwLiftState_zero {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount)
    (gap : Fin (ancCount - oA) → Bool) :
    pwLiftState (n := n) hoA gap 0 = 0 := by
  ext z; simp [pwLiftState]

private theorem pwLiftState_ket {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount)
    (gap : Fin (ancCount - oA) → Bool) (x : Fin (4 + (oA + n)) → Bool) :
    pwLiftState hoA gap (ket x) = ket (pwSplitEquiv hoA (gap, x)) := by
  ext z
  simp only [pwLiftState, ket_apply]
  have hiff : (z ∘ pwGapEmb hoA = gap ∧ z ∘ pwOraEmb hoA = x) ↔
      z = pwSplitEquiv hoA (gap, x) := by
    rw [← (pwSplitEquiv hoA).symm.injective.eq_iff, Equiv.symm_apply_apply, Prod.ext_iff]
    rfl
  by_cases hg : z ∘ pwGapEmb hoA = gap
  · rw [ite_eq_left hg]
    refine if_congr ⟨fun hx ↦ hiff.mp ⟨hg, hx⟩, fun hz ↦ (hiff.mpr hz).2⟩ rfl rfl
  · rw [ite_eq_right hg, ite_eq_right (fun hz ↦ hg (hiff.mpr hz).1)]

private theorem pwLiftState_smul {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount)
    (gap : Fin (ancCount - oA) → Bool) (c : ℂ) (φ : Qubits (4 + (oA + n))) :
    pwLiftState hoA gap (c • φ) = c • pwLiftState hoA gap φ := by
  ext z; simp only [pwLiftState, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

private theorem pwLiftState_sum {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount) {ι : Type*}
    (s : Finset ι) (gap : Fin (ancCount - oA) → Bool) (f : ι → Qubits (4 + (oA + n))) :
    pwLiftState hoA gap (∑ i ∈ s, f i) = ∑ i ∈ s, pwLiftState hoA gap (f i) := by
  ext z; simp only [pwLiftState, WithLp.ofLp_sum, Finset.sum_apply]; split_ifs <;> simp

private theorem mapWires_pwOraEmb_matrix_eq {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount)
    (C : Circuit (4 + (oA + n))) :
    (Circuit.mapWires (pwOraEmb hoA) C).matrix = place (pwOraEmb hoA) C.matrix := by
  induction C with
  | nil => simp [Circuit.mapWires, Circuit.matrix, map_one]
  | cons g rest ih =>
    rw [Circuit.mapWires_cons, Circuit.matrix_cons, Circuit.matrix_cons, ih, map_mul]
    congr 1
    apply Subtype.ext
    ext y x
    simp only [PlacedGate.mapWires, PlacedGate.matrix_apply, place_apply]
    have hmem_or (j : Fin (4 + (ancCount + n))) :
        (∃ i : Fin (ancCount - oA), pwGapEmb hoA i = j) ∨
          ∃ i : Fin (4 + (oA + n)), pwOraEmb hoA i = j := by
      by_cases h1 : j.1 < 4 + oA
      · exact Or.inr ⟨⟨j.1, by omega⟩, Fin.ext (by simp [pwOraEmb_apply, h1])⟩
      · by_cases h2 : j.1 < 4 + ancCount
        · exact Or.inl ⟨⟨j.1 - (4 + oA), by omega⟩, Fin.ext (by simp [pwGapEmb_apply]; omega)⟩
        · have hlt : ¬(j.1 - (ancCount - oA) < 4 + oA) := by omega
          exact Or.inr ⟨⟨j.1 - (ancCount - oA), by have := j.2; omega⟩,
            Fin.ext (by simp [pwOraEmb_apply, hlt]; omega)⟩
    by_cases h0 : ∀ i : Fin (ancCount - oA), y (pwGapEmb hoA i) = x (pwGapEmb hoA i)
    · have houter : ∀ j : Fin (4 + (ancCount + n)),
          (¬∃ i : Fin (4 + (oA + n)), pwOraEmb hoA i = j) → y j = x j := by
        intro j hj
        rcases hmem_or j with ⟨i, rfl⟩ | hex
        · exact h0 i
        · exact absurd hex hj
      have hiff :
          (∀ j : Fin (4 + (ancCount + n)),
            (¬∃ i : Fin g.arity, (g.wires.trans (pwOraEmb hoA)) i = j) → y j = x j) ↔
          (∀ j : Fin (4 + (oA + n)), (¬∃ i : Fin g.arity, g.wires i = j) →
            (y ∘ pwOraEmb hoA) j = (x ∘ pwOraEmb hoA) j) := by
        constructor
        · intro hall j hj
          exact hall (pwOraEmb hoA j) fun ⟨i, hi⟩ ↦ hj ⟨i, (pwOraEmb hoA).injective hi⟩
        · intro hall j hj
          rcases hmem_or j with ⟨i, rfl⟩ | ⟨j', rfl⟩
          · exact h0 i
          · exact hall j' fun ⟨i, hi⟩ ↦
              hj ⟨i, by simp only [Function.Embedding.trans_apply]; rw [hi]⟩
      rw [ite_eq_left houter, if_congr hiff rfl rfl]
      rfl
    · push Not at h0
      obtain ⟨i₀, hi₀⟩ := h0
      have h1 : ¬∀ j : Fin (4 + (ancCount + n)),
          (¬∃ i : Fin g.arity, (g.wires.trans (pwOraEmb hoA)) i = j) → y j = x j := by
        intro hall; apply hi₀
        exact hall (pwGapEmb hoA i₀) fun ⟨i, hi⟩ ↦ pwOraEmb_ne_gap hoA (g.wires i) i₀ hi
      have h2 : ¬∀ j : Fin (4 + (ancCount + n)),
          (¬∃ i : Fin (4 + (oA + n)), pwOraEmb hoA i = j) → y j = x j := by
        intro hall; apply hi₀
        exact hall (pwGapEmb hoA i₀) fun ⟨i, hi⟩ ↦ pwOraEmb_ne_gap hoA i i₀ hi
      rw [ite_eq_right h1, ite_eq_right h2]

private theorem eval_mapWires_pwOraEmb {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount)
    (C : Circuit (4 + (oA + n))) (gap : Fin (ancCount - oA) → Bool)
    (φ : Qubits (4 + (oA + n))) :
    Circuit.eval (Circuit.mapWires (pwOraEmb hoA) C) (pwLiftState hoA gap φ) =
      pwLiftState hoA gap (Circuit.eval C φ) := by
  rw [Circuit.eval, Circuit.eval, mapWires_pwOraEmb_matrix_eq]
  ext z
  simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, place_apply, pwLiftState]
  rw [← (pwSplitEquiv hoA).sum_comp, Fintype.sum_prod_type]
  have houter (a : Fin (ancCount - oA) → Bool) (x : Fin (4 + (oA + n)) → Bool) :
      (∀ j : Fin (4 + (ancCount + n)),
        (¬∃ i : Fin (4 + (oA + n)), pwOraEmb hoA i = j) →
          z j = pwSplitEquiv hoA (a, x) j) ↔ z ∘ pwGapEmb hoA = a := by
    have hgap_eq : pwSplitEquiv hoA (a, x) ∘ pwGapEmb hoA = a :=
      congrArg Prod.fst ((pwSplitEquiv hoA).left_inv (a, x))
    constructor
    · intro h; funext i
      have hi := h (pwGapEmb hoA i) fun ⟨j, hj⟩ ↦ pwOraEmb_ne_gap hoA j i hj
      have hgi : pwSplitEquiv hoA (a, x) (pwGapEmb hoA i) = a i := congrFun hgap_eq i
      exact hi.trans hgi
    · intro h j hj
      by_cases h1 : j.1 < 4 + oA
      · exact absurd ⟨⟨j.1, by omega⟩, Fin.ext (by simp [pwOraEmb_apply, h1])⟩ hj
      · by_cases h2 : j.1 < 4 + ancCount
        · have hj_eq : j = pwGapEmb hoA ⟨j.1 - (4 + oA), by omega⟩ :=
            Fin.ext (by simp [pwGapEmb_apply]; omega)
          rw [hj_eq]
          have hl := congrFun h ⟨j.1 - (4 + oA), by omega⟩
          have hr := congrFun hgap_eq ⟨j.1 - (4 + oA), by omega⟩
          simpa only [Function.comp_apply] using hl.trans hr.symm
        · have hlt : ¬(j.1 - (ancCount - oA) < 4 + oA) := by omega
          exact absurd ⟨⟨j.1 - (ancCount - oA), by have := j.2; omega⟩,
            Fin.ext (by simp [pwOraEmb_apply, hlt]; omega)⟩ hj
  rw [Finset.sum_eq_single gap]
  · by_cases hzg : z ∘ pwGapEmb hoA = gap
    · rw [ite_eq_left hzg]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h1 : pwSplitEquiv hoA (gap, x) ∘ pwGapEmb hoA = gap :=
        congrArg Prod.fst ((pwSplitEquiv hoA).left_inv (gap, x))
      have h2 : pwSplitEquiv hoA (gap, x) ∘ pwOraEmb hoA = x :=
        congrArg Prod.snd ((pwSplitEquiv hoA).left_inv (gap, x))
      rw [ite_eq_left ((houter gap x).mpr hzg), h1, ite_eq_left rfl, h2]
    · rw [ite_eq_right hzg]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [ite_eq_right (fun h ↦ hzg ((houter gap x).mp h)), zero_mul]
  · intro a _ ha
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have h1 : pwSplitEquiv hoA (a, x) ∘ pwGapEmb hoA = a :=
      congrArg Prod.fst ((pwSplitEquiv hoA).left_inv (a, x))
    rw [h1, ite_eq_right ha, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pwLiftState_init {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount) (k : Fin n → Bool) :
    tensorState (ketZero 4) (tensorState (ketZero ancCount) (ket k)) =
      pwLiftState hoA (zeroBits (ancCount - oA))
        (tensorState (ketZero 4) (tensorState (ketZero oA) (ket k))) := by
  rw [ketZero_eq, ketZero_eq, ketZero_eq, tensorState_ket, tensorState_ket, tensorState_ket,
    tensorState_ket, pwLiftState_ket]
  congr 1; funext i
  by_cases h1 : i.1 < 4
  · have hi : i = Fin.castAdd (ancCount + n) ⟨i.1, h1⟩ := Fin.ext rfl
    have h1' : i.1 < 4 + oA := by omega
    have hi' : (⟨i.1, by omega⟩ : Fin (4 + (oA + n))) = Fin.castAdd (oA + n) ⟨i.1, h1⟩ :=
      Fin.ext rfl
    simp only [pwSplitEquiv, Equiv.coe_fn_mk, h1', ↓reduceDIte]
    conv_lhs => rw [hi]
    conv_rhs => rw [hi']
    rw [joinBits_castAdd, joinBits_castAdd]
  · by_cases h2 : i.1 < 4 + oA
    · have hi : i = Fin.natAdd 4 (Fin.castAdd n ⟨i.1 - 4, by omega⟩) := Fin.ext (by simp; omega)
      have hi' : (⟨i.1, by omega⟩ : Fin (4 + (oA + n))) =
          Fin.natAdd 4 (Fin.castAdd n ⟨i.1 - 4, by omega⟩) := Fin.ext (by simp; omega)
      simp only [pwSplitEquiv, Equiv.coe_fn_mk, h2, ↓reduceDIte]
      conv_lhs => rw [hi]
      conv_rhs => rw [hi']
      rw [joinBits_natAdd, joinBits_castAdd,
        joinBits_natAdd, joinBits_castAdd]
      rfl
    · by_cases h3 : i.1 < 4 + ancCount
      · have hi : i = Fin.natAdd 4 (Fin.castAdd n ⟨i.1 - 4, by omega⟩) := Fin.ext (by simp; omega)
        simp only [pwSplitEquiv, Equiv.coe_fn_mk, h2, h3, ↓reduceDIte]
        conv_lhs => rw [hi]
        rw [joinBits_natAdd, joinBits_castAdd]; rfl
      · have hi : i =
            Fin.natAdd 4 (Fin.natAdd ancCount ⟨i.1 - (4 + ancCount), by have := i.2; omega⟩) :=
          Fin.ext (by simp; omega)
        have hi' : (⟨i.1 - (ancCount - oA), by have := i.2; omega⟩ : Fin (4 + (oA + n))) =
            Fin.natAdd 4 (Fin.natAdd oA ⟨i.1 - (4 + ancCount), by have := i.2; omega⟩) :=
          Fin.ext (by simp; omega)
        simp only [pwSplitEquiv, Equiv.coe_fn_mk, h2, h3, ↓reduceDIte]
        conv_lhs => rw [hi]
        conv_rhs => rw [hi']
        rw [joinBits_natAdd, joinBits_natAdd,
          joinBits_natAdd, joinBits_natAdd]

private theorem postSelectZero_pwLiftState_of_eq {oA ancCount n : ℕ} (hoA : oA + 1 ≤ ancCount)
    (φ : Qubits (4 + (oA + n))) (c : ℂ) (k : Fin n → Bool)
    (hφ : postSelectZero 4 (oA + n) φ = c • tensorState (ketZero oA) (ket k)) :
    postSelectZero 4 (ancCount + n) (pwLiftState hoA (zeroBits (ancCount - oA)) φ) =
      c • tensorState (ketZero ancCount) (ket k) := by
  ext w
  rw [postSelectZero_apply]
  dsimp only [pwLiftState]
  have h1 := congrArg (fun v : Qubits (oA + n) ↦
    v.ofLp (joinBits (fun j : Fin oA ↦ (splitBits w).1 ⟨j.1, by have := j.2; omega⟩)
      (splitBits w).2)) hφ
  simp only [postSelectZero_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    tensorState_apply, splitBits_joinBits, ketZero_eq, ket_apply] at h1 ⊢
  have hcomp : joinBits (zeroBits 4) w ∘ pwOraEmb hoA =
      joinBits (zeroBits 4)
        (joinBits (fun j : Fin oA ↦ (splitBits w).1 ⟨j.1, by have := j.2; omega⟩)
          (splitBits w).2) := by
    funext i
    by_cases hi4 : i.1 < 4
    · have hi : i = Fin.castAdd (oA + n) ⟨i.1, hi4⟩ := Fin.ext rfl
      have h4o : i.1 < 4 + oA := by omega
      have hp : pwOraEmb hoA i = Fin.castAdd (ancCount + n) ⟨i.1, hi4⟩ :=
        Fin.ext (by simp [pwOraEmb_apply, h4o])
      rw [Function.comp_apply]
      conv_lhs => rw [hp]
      conv_rhs => rw [hi]
      rw [joinBits_castAdd, joinBits_castAdd]
    · by_cases h4o : i.1 < 4 + oA
      · have hi : i = Fin.natAdd 4 (Fin.castAdd n ⟨i.1 - 4, by omega⟩) :=
          Fin.ext (by simp; omega)
        have hp : pwOraEmb hoA i = Fin.natAdd 4 (Fin.castAdd n ⟨i.1 - 4, by omega⟩) :=
          Fin.ext (by simp [pwOraEmb_apply, h4o]; omega)
        rw [Function.comp_apply]
        conv_lhs => rw [hp]
        conv_rhs => rw [hi]
        rw [joinBits_natAdd, joinBits_natAdd, joinBits_castAdd]
        rfl
      · have hi : i = Fin.natAdd 4 (Fin.natAdd oA ⟨i.1 - (4 + oA), by have := i.2; omega⟩) :=
          Fin.ext (by simp; omega)
        have hp : pwOraEmb hoA i =
            Fin.natAdd 4 (Fin.natAdd ancCount ⟨i.1 - (4 + oA), by have := i.2; omega⟩) :=
          Fin.ext (by simp [pwOraEmb_apply, h4o]; omega)
        rw [Function.comp_apply]
        conv_lhs => rw [hp]
        conv_rhs => rw [hi]
        rw [joinBits_natAdd, joinBits_natAdd, joinBits_natAdd]
        rfl
  rw [hcomp, h1]
  have hzero_iff : ((splitBits w).1 = zeroBits ancCount) ↔
      (joinBits (zeroBits 4) w ∘ pwGapEmb hoA = zeroBits (ancCount - oA) ∧
        (fun j : Fin oA ↦ (splitBits w).1 ⟨j.1, by have := j.2; omega⟩) = zeroBits oA) := by
    constructor
    · intro hw
      refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩
      · have hp : pwGapEmb hoA j =
            Fin.natAdd 4 (Fin.castAdd n ⟨oA + j.1, by have := j.2; omega⟩) :=
          Fin.ext (by simp [pwGapEmb_apply]; omega)
        rw [Function.comp_apply, hp, joinBits_natAdd]
        have := congrFun hw ⟨oA + j.1, by have := j.2; omega⟩
        simpa [zeroBits_apply] using this
      · have := congrFun hw ⟨j.1, by have := j.2; omega⟩
        simpa [zeroBits_apply] using this
    · rintro ⟨hg, ho⟩
      funext j
      by_cases hj : j.1 < oA
      · have := congrFun ho ⟨j.1, hj⟩
        simpa [zeroBits_apply] using this
      · have := congrFun hg ⟨j.1 - oA, by have := j.2; omega⟩
        have hp : pwGapEmb hoA ⟨j.1 - oA, by have := j.2; omega⟩ =
            Fin.natAdd 4 (Fin.castAdd n j) :=
          Fin.ext (by simp [pwGapEmb_apply]; omega)
        rw [Function.comp_apply, hp, joinBits_natAdd] at this
        simpa [zeroBits_apply] using this
  by_cases hg : joinBits (zeroBits 4) w ∘ pwGapEmb hoA = zeroBits (ancCount - oA)
  · by_cases ho : (fun j : Fin oA ↦ (splitBits w).1 ⟨j.1, by have := j.2; omega⟩) = zeroBits oA
    · rw [ite_eq_left hg, ite_eq_left ho, ite_eq_left (hzero_iff.mpr ⟨hg, ho⟩)]
    · rw [ite_eq_left hg, ite_eq_right ho, ite_eq_right (fun h ↦ ho (hzero_iff.mp h).2)]
  · rw [ite_eq_right hg, ite_eq_right (fun h ↦ hg (hzero_iff.mp h).1)]; simp

/-! ### Part 3: Breakpoint Indexing & Theorem 2 / Theorem 8 (`piecewise_polynomial_statePrep`) -/

private noncomputable def seqCircuits {N G : ℕ} (f : Fin G → Circuit N) :
    ∀ m : ℕ, m ≤ G → Circuit N
  | 0, _ => []
  | m + 1, hm => seqCircuits f m (by omega) ++ f ⟨m, hm⟩

private theorem piecewiseBreakIndex_min_mono {n : ℕ} (hn : 1 ≤ n) {a b K₁ K₂ : ℝ}
    (hab : a < b) (ha1 : a ≤ K₁) (h12 : K₁ ≤ K₂) :
    min (piecewiseBreakIndex n a b K₁) (2 ^ n) ≤ min (piecewiseBreakIndex n a b K₂) (2 ^ n) := by
  by_contra hlt
  push Not at hlt
  set m₂ := piecewiseBreakIndex n a b K₂
  have hm₂_lt : m₂ < 2 ^ n := by omega
  have hm₂_lt₁ : m₂ < piecewiseBreakIndex n a b K₁ := by omega
  have hbits : bitsToNat (natToBits n m₂) = m₂ := bitsToNat_natToBits hm₂_lt
  have hK₂ : K₂ < coordGrid n a b (natToBits n m₂) :=
    (bitsToNat_ge_piecewiseBreakIndex_iff (by omega) hab (ha1.trans h12) _).mp (by omega)
  have hle₁ : piecewiseBreakIndex n a b K₁ ≤ bitsToNat (natToBits n m₂) :=
    (bitsToNat_ge_piecewiseBreakIndex_iff (by omega) hab ha1 _).mpr (lt_of_le_of_lt h12 hK₂)
  omega

private theorem pieceIndex_bounds {G : ℕ} (hG : 0 < G) (K : Fin (G - 1) → ℝ)
    (hK : Monotone K) (x : ℝ) :
    let g := pieceIndex hG K x
    (∀ h : 0 < g.1, K ⟨g.1 - 1, by omega⟩ < x) ∧
    (∀ h : g.1 < G - 1, x ≤ K ⟨g.1, h⟩) := by
  set S := Finset.univ.filter fun j : Fin (G - 1) ↦ K j < x
  have hle : S.card ≤ G - 1 := by simpa using Finset.card_le_univ S
  let g0 : Fin G := ⟨S.card, by omega⟩
  have hg0 : g0.1 = S.card := rfl
  have hlo : ∀ h : 0 < g0.1, K ⟨g0.1 - 1, by omega⟩ < x := by
    intro hpos
    by_contra hnot
    push Not at hnot
    have hsub : S ⊆ Finset.univ.filter fun j : Fin (G - 1) ↦ j.1 < g0.1 - 1 := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge
      have hle' : K ⟨g0.1 - 1, by omega⟩ ≤ K j := hK (show g0.1 - 1 ≤ j.1 by omega)
      linarith
    have hlt_card :
        (Finset.univ.filter fun j : Fin (G - 1) ↦ j.1 < g0.1 - 1).card = g0.1 - 1 := by
      refine (Finset.card_bij (fun (i : Fin (g0.1 - 1)) _ ↦ (⟨i.1, by omega⟩ : Fin (G - 1)))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj ↦
          ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm.trans
        (by simp)
    have := Finset.card_le_card hsub
    omega
  have hhi : ∀ h : g0.1 < G - 1, x ≤ K ⟨g0.1, h⟩ := by
    intro hlt
    by_contra hnot
    push Not at hnot
    have hsub : (Finset.univ.filter fun j : Fin (G - 1) ↦ j.1 ≤ g0.1) ⊆ S := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hle' : K j ≤ K ⟨g0.1, hlt⟩ := hK hj
      linarith
    have hle_card :
        (Finset.univ.filter fun j : Fin (G - 1) ↦ j.1 ≤ g0.1).card = g0.1 + 1 := by
      refine (Finset.card_bij (fun (i : Fin (g0.1 + 1)) _ ↦ (⟨i.1, by omega⟩ : Fin (G - 1)))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change i.1 ≤ g0.1; have := i.2; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj ↦ ⟨⟨j.1, by have := (Finset.mem_filter.mp hj).2; omega⟩,
          Finset.mem_univ _, Fin.ext rfl⟩)).symm.trans (by simp)
    have := Finset.card_le_card hsub
    omega
  have heq : pieceIndex hG K x = g0 := pieceIndex_of_mem_interval hG K hK g0 x hlo hhi
  have hv : (pieceIndex hG K x).1 = g0.1 := congrArg Fin.val heq
  intro g
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hidx : (⟨g.1 - 1, by omega⟩ : Fin (G - 1)) = ⟨g0.1 - 1, by omega⟩ :=
      Fin.ext (by change g.1 - 1 = g0.1 - 1; omega)
    rw [hidx]; exact hlo (by omega)
  · have hidx : (⟨g.1, h⟩ : Fin (G - 1)) = ⟨g0.1, by omega⟩ :=
      Fin.ext (by change g.1 = g0.1; omega)
    rw [hidx]; exact hhi (by omega)

private theorem pw_piece_gate_1q {n q c1 c2 ind : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hc1 : c1 ≤ 64 * n ^ 2 + 114 - 100 * n) (hc2 : c2 ≤ 48 * n ^ 2 + 80 - 80 * n)
    (hind : ind ≤ 32 * n + 68) :
    ind + (4 * ((q - 1) * c1 + (4 * c1 + 8 * c2) + 8 * q + 14) +
      8 * ((q - 1) * c2 + (2 * c1 + 6 * c2) + 14 * q + 4)) + ind ≤ 16399 * q * n ^ 2 := by
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have hc1' : c1 ≤ 64 * n ^ 2 + 114 := hc1.trans (Nat.sub_le _ _)
  have hc2' : c2 ≤ 48 * n ^ 2 + 80 := hc2.trans (Nat.sub_le _ _)
  have h1 : c1 ≤ 178 * n ^ 2 := by nlinarith
  have h2 : c2 ≤ 128 * n ^ 2 := by nlinarith
  have hi : ind ≤ 100 * n ^ 2 := by nlinarith
  have hq1 : (q - 1) * c1 + 4 * c1 = (q + 3) * c1 := by
    rw [← add_mul, show q - 1 + 4 = q + 3 by omega]
  have hq2 : (q - 1) * c2 + 6 * c2 = (q + 5) * c2 := by
    rw [← add_mul, show q - 1 + 6 = q + 5 by omega]
  have hA : (q + 3) * c1 ≤ 4 * q * (178 * n ^ 2) := by
    have : q + 3 ≤ 4 * q := by omega
    exact Nat.mul_le_mul this h1
  have hB : 8 * c2 ≤ 8 * q * (128 * n ^ 2) := by
    have : 8 ≤ 8 * q := by omega
    exact Nat.mul_le_mul this h2
  have hC : (q + 5) * c2 ≤ 6 * q * (128 * n ^ 2) := by
    have : q + 5 ≤ 6 * q := by omega
    exact Nat.mul_le_mul this h2
  have hD : 2 * c1 ≤ 2 * q * (178 * n ^ 2) := by
    have : 2 ≤ 2 * q := by omega
    exact Nat.mul_le_mul this h1
  have hE : 8 * q + 14 ≤ 22 * q * n ^ 2 := by nlinarith
  have hF : 14 * q + 4 ≤ 18 * q * n ^ 2 := by nlinarith
  have hI : 2 * ind ≤ 200 * q * n ^ 2 := by nlinarith
  nlinarith

private theorem pw_piece_gate_cn {n q c1 c2 ind : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hc1 : c1 ≤ 64 * n ^ 2 + 114 - 100 * n) (hc2 : c2 ≤ 48 * n ^ 2 + 80 - 80 * n)
    (hind : ind ≤ 24 * n + 16) :
    ind + (2 * ((q - 1) * c1 + (4 * c1 + 8 * c2) + 8 * q + 14) +
      6 * ((q - 1) * c2 + (2 * c1 + 6 * c2) + 14 * q + 4)) + ind ≤ 10500 * q * n ^ 2 := by
  have hn2 : 1 ≤ n ^ 2 := by nlinarith
  have hc1' : c1 ≤ 64 * n ^ 2 + 114 := hc1.trans (Nat.sub_le _ _)
  have hc2' : c2 ≤ 48 * n ^ 2 + 80 := hc2.trans (Nat.sub_le _ _)
  have h1 : c1 ≤ 178 * n ^ 2 := by nlinarith
  have h2 : c2 ≤ 128 * n ^ 2 := by nlinarith
  have hi : ind ≤ 40 * n ^ 2 := by nlinarith
  have hq1 : (q - 1) * c1 + 4 * c1 = (q + 3) * c1 := by
    rw [← add_mul, show q - 1 + 4 = q + 3 by omega]
  have hq2 : (q - 1) * c2 + 6 * c2 = (q + 5) * c2 := by
    rw [← add_mul, show q - 1 + 6 = q + 5 by omega]
  have hA : (q + 3) * c1 ≤ 4 * q * (178 * n ^ 2) := by
    have : q + 3 ≤ 4 * q := by omega
    exact Nat.mul_le_mul this h1
  have hB : 8 * c2 ≤ 8 * q * (128 * n ^ 2) := by
    have : 8 ≤ 8 * q := by omega
    exact Nat.mul_le_mul this h2
  have hC : (q + 5) * c2 ≤ 6 * q * (128 * n ^ 2) := by
    have : q + 5 ≤ 6 * q := by omega
    exact Nat.mul_le_mul this h2
  have hD : 2 * c1 ≤ 2 * q * (178 * n ^ 2) := by
    have : 2 ≤ 2 * q := by omega
    exact Nat.mul_le_mul this h1
  have hE : 8 * q + 14 ≤ 22 * q * n ^ 2 := by nlinarith
  have hF : 14 * q + 4 ≤ 18 * q * n ^ 2 := by nlinarith
  have hI : 2 * ind ≤ 80 * q * n ^ 2 := by nlinarith
  nlinarith

/-- Theorem 2 (`main.tex:247-267`) & Theorem 8 (`main.tex:703-726`, "Piece-wise polynomial
function"):
for any `n ≥ 1`, `G ≥ 1` pieces with monotone internal breakpoints `K : Fin (G - 1) → ℝ` in
`[a, b]` (`a < b`), normalized coordinate grid `∑_k (coordGrid n a b k)² = 1`, per-piece degrees
`Q g ≥ 1`, weights `α g : Fin 4 → ℂ`, valid parity-definite polynomials `P g : Fin 4 → ℝ[X]`,
and common LCU bound `Λ > 0` with `∀ g, ∑ s, ‖α g s‖ ≤ Λ`, there exists an explicit elementary
circuit `C : Circuit (4 + (piecewiseAncCount n + n))` over `{1-qubit, CNOT}` using
`piecewiseAncCount n ≤ 2n - 1` pure ancillas that prepares `discreteFunctionState n a b f`
upon post-selecting the leading `4` signal qubits in `|0⟩^4`:
1. `piecewiseAncCount n ≤ 2 * n - 1`,
2. `oneQubitCount C ≤ 16400 * (∑ g : Fin G, Q g) * n ^ 2`,
3. `cnotCount C ≤ 10500 * (∑ g : Fin G, Q g) * n ^ 2`,
4. Exact unnormalized post-selected state
   `(((Real.sqrt 2)⁻¹ : ℝ) ^ n * Λ⁻¹) • (|0⟩^(piecewiseAncCount n) ⊗ unnormFunctionState n a b f)`,
5. Exact success probability `P = ‖unnormFunctionState n a b f‖² / (2^n * Λ²)`, with
   `0 < P ≤ 1` and normalized post-selected state
   `|0⟩^(piecewiseAncCount n) ⊗ discreteFunctionState n a b f`
   whenever `unnormFunctionState n a b f ≠ 0`. -/
theorem piecewise_polynomial_statePrep {n G : ℕ} (hn : 1 ≤ n) (hG : 0 < G)
    (a b : ℝ) (hab : a < b) (hnorm : ∑ k : Fin n → Bool, (coordGrid n a b k) ^ 2 = 1)
    (K : Fin (G - 1) → ℝ) (hK_mono : Monotone K)
    (hK_mem : ∀ j : Fin (G - 1), a ≤ K j ∧ K j ≤ b)
    (Q : Fin G → ℕ) (hQ : ∀ g : Fin G, 1 ≤ Q g)
    (α : Fin G → Fin 4 → ℂ) (P : Fin G → Fin 4 → Polynomial ℝ)
    (hP0 : ∀ g, IsValidPolyComponent (Q g) 1 (P g 0))
    (hP1 : ∀ g, IsValidPolyComponent (Q g) 0 (P g 1))
    (hP2 : ∀ g, IsValidPolyComponent (Q g) 1 (P g 2))
    (hP3 : ∀ g, IsValidPolyComponent (Q g) 0 (P g 3))
    (Λ : ℝ) (hΛ_pos : 0 < Λ) (hΛ_ge : ∀ g : Fin G, ∑ s : Fin 4, ‖α g s‖ ≤ Λ) :
    let f_piece : Fin G → ℝ → ℂ := fun g x ↦
      α g 0 * (((P g 0).eval x : ℝ) : ℂ) + α g 1 * (((P g 1).eval x : ℝ) : ℂ) +
      Complex.I * α g 2 * (((P g 2).eval x : ℝ) : ℂ) +
      Complex.I * α g 3 * (((P g 3).eval x : ℝ) : ℂ)
    let f : ℝ → ℂ := evalPiecewisePoly hG K f_piece
    let ancCount : ℕ := piecewiseAncCount n
    ∃ C : Circuit (4 + (ancCount + n)),
      ancCount ≤ 2 * n - 1 ∧
      C.IsOver elementaryGateSet ∧
      oneQubitCount C ≤ 16400 * (∑ g : Fin G, Q g) * n ^ 2 ∧
      cnotCount C ≤ 10500 * (∑ g : Fin G, Q g) * n ^ 2 ∧
      postSelectZero 4 (ancCount + n) (Circuit.eval C (ketZero (4 + (ancCount + n)))) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (Λ⁻¹ : ℂ)) •
          tensorState (ketZero ancCount) (unnormFunctionState n a b f) ∧
      postSelectZeroProb 4 (ancCount + n) (Circuit.eval C (ketZero (4 + (ancCount + n)))) =
        ‖unnormFunctionState n a b f‖ ^ 2 / ((2 : ℝ) ^ n * Λ ^ 2) ∧
      (unnormFunctionState n a b f ≠ 0 →
        let prob := postSelectZeroProb 4 (ancCount + n)
          (Circuit.eval C (ketZero (4 + (ancCount + n))))
        0 < prob ∧ prob ≤ 1 ∧
        (((Real.sqrt prob)⁻¹ : ℝ) : ℂ) •
            postSelectZero 4 (ancCount + n) (Circuit.eval C (ketZero (4 + (ancCount + n)))) =
          tensorState (ketZero ancCount) (discreteFunctionState n a b f)) := by
  intro f_piece f ancCount
  have hanc_le : ancCount ≤ 2 * n - 1 := piecewiseAncCount_le n
  let oA : ℕ := if n ≤ 2 then 0 else n + 1
  have hoA_le : oA + 1 ≤ ancCount := by
    dsimp only [oA, ancCount, piecewiseAncCount]; split_ifs <;> omega
  let Δx : ℝ := (b - a) / ((2 ^ n - 1 : ℕ) : ℝ)
  have hnorm' : ∑ k : Fin n → Bool, (a + (bitsToNat k : ℝ) * Δx) ^ 2 = 1 := by
    simpa only [coordGrid_eq, Δx] using hnorm
  obtain ⟨⟨C_x, _, hCx_over, hCx_1q, _, hCx_cn, _, hCx_inv, hCx_be, hCx_pres⟩, _⟩ :=
    amplitudeOracle_x hn a Δx hnorm'
  -- Build per-piece polynomial combination oracles `C_ora g` (all with common LCU norm `Λ`).
  have hpiece_ora : ∀ g : Fin G,
      ∃ C_ora : Circuit (4 + (oA + n)),
        C_ora.IsOver elementaryGateSet ∧
        oneQubitCount C_ora =
          (Q g - 1) * oneQubitCount C_x + (4 * oneQubitCount C_x + 8 * cnotCount C_x) +
            8 * Q g + 14 ∧
        cnotCount C_ora =
          (Q g - 1) * cnotCount C_x + (2 * oneQubitCount C_x + 6 * cnotCount C_x) +
            14 * Q g + 4 ∧
        IsPostSelectedBlockEncoding 4 oA n Λ 0
          (Matrix.diagonal fun k ↦ f_piece g (coordGrid n a b k)) C_ora.matrix ∧
        ∀ y x : Fin (4 + (oA + n)) → Bool,
          (splitBits (splitBits y).2).2 ≠ (splitBits (splitBits x).2).2 →
            (C_ora.matrix : Matrix _ _ ℂ) y x = 0 := by
    intro g
    let P2 : (Fin 2 → Bool) → Polynomial ℝ := fun s ↦
      if s 0 then (if s 1 then P g 3 else P g 2) else (if s 1 then P g 1 else P g 0)
    let c2 : (Fin 2 → Bool) → ℂ := fun s ↦
      if s 0 then (if s 1 then Complex.I * α g 3 else Complex.I * α g 2)
      else (if s 1 then α g 1 else α g 0)
    have hP2_valid :
        ∀ s : Fin 2 → Bool, IsValidPolyComponent (Q g) (if s 1 then 0 else 1) (P2 s) := by
      intro s; cases h0 : s 0 <;> cases h1 : s 1 <;> simp [P2, h0, h1, hP0 g, hP1 g, hP2 g, hP3 g]
    have hc2_norm : ∑ s : Fin 2 → Bool, ‖c2 s‖ ≤ Λ := by
      have heq : ∑ s : Fin 2 → Bool, ‖c2 s‖ = ∑ s : Fin 4, ‖α g s‖ := by
        rw [← Fintype.sum_equiv boolPairEquiv (fun p ↦ ‖c2 (boolPairEquiv p)‖)
          (fun s ↦ ‖c2 s‖) (fun _ ↦ rfl), Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, boolPairEquiv_apply, c2, Matrix.cons_val_zero,
          Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte, norm_mul, Complex.norm_I, one_mul,
          Fin.sum_univ_four]
        ring
      rw [heq]; exact hΛ_ge g
    have hf_sum (x : ℝ) : ∑ s : Fin 2 → Bool, c2 s * (((P2 s).eval x : ℝ) : ℂ) = f_piece g x := by
      rw [← Fintype.sum_equiv boolPairEquiv
        (fun p ↦ c2 (boolPairEquiv p) * (((P2 (boolPairEquiv p)).eval x : ℝ) : ℂ)) _ (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, boolPairEquiv_apply, c2, P2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte, f_piece]
      ring
    obtain ⟨C_ora, h1, h2, h3, h4, h5⟩ :=
      exists_polyCombOracleCircuit (hQ g) C_x hCx_over hCx_inv hCx_be P2 hP2_valid c2 Λ hΛ_pos
        hc2_norm
    have hdiag : (Matrix.diagonal fun k : Fin n → Bool ↦
        ∑ s : Fin 2 → Bool, c2 s * (((P2 s).eval (a + (bitsToNat k : ℝ) * Δx) : ℝ) : ℂ)) =
        Matrix.diagonal fun k ↦ f_piece g (coordGrid n a b k) := by
      ext i j; simp only [Matrix.diagonal_apply]
      split_ifs
      · rw [show a + (bitsToNat i : ℝ) * Δx = coordGrid n a b i from (coordGrid_eq n a b i).symm]
        exact hf_sum _
      · rfl
    rw [hdiag] at h4
    exact ⟨C_ora, h1, h2, h3, h4, h5 hCx_pres⟩
  choose C_ora hCora_over hCora_1q hCora_cn hCora_be hCora_pres using hpiece_ora
  -- Discrete interval endpoints `[L g, R g)` matching `pieceIndex hG K (coordGrid n a b k) = g`.
  let L : Fin G → ℕ := fun g ↦
    if hg : 0 < g.1 then min (piecewiseBreakIndex n a b (K ⟨g.1 - 1, by omega⟩)) (2 ^ n) else 0
  let R : Fin G → ℕ := fun g ↦
    if hg : g.1 < G - 1 then min (piecewiseBreakIndex n a b (K ⟨g.1, hg⟩)) (2 ^ n) else 2 ^ n
  have hLR (g : Fin G) : L g ≤ R g := by
    dsimp only [L, R]
    by_cases hg0 : 0 < g.1
    · rw [dite_eq_left hg0]
      by_cases hg1 : g.1 < G - 1
      · rw [dite_eq_left hg1]
        exact piecewiseBreakIndex_min_mono hn hab (hK_mem ⟨g.1 - 1, by omega⟩).1
          (hK_mono (show (⟨g.1 - 1, by omega⟩ : Fin (G - 1)) ≤ ⟨g.1, hg1⟩ by
            change g.1 - 1 ≤ g.1; omega))
      · rw [dite_eq_right hg1]
        exact Nat.min_le_right _ _
    · rw [dite_eq_right hg0]; exact Nat.zero_le _
  have hmin_ge_iff (m : ℕ) (k : Fin n → Bool) :
      min m (2 ^ n) ≤ bitsToNat k ↔ m ≤ bitsToNat k := by
    have hk := bitsToNat_lt k
    omega
  have hmem_iff (g : Fin G) (k : Fin n → Bool) :
      (L g ≤ bitsToNat k ∧ bitsToNat k < R g) ↔ pieceIndex hG K (coordGrid n a b k) = g := by
    have hfwd : L g ≤ bitsToNat k ∧ bitsToNat k < R g →
        pieceIndex hG K (coordGrid n a b k) = g := by
      rintro ⟨hL, hR⟩
      refine pieceIndex_of_mem_interval hG K hK_mono g (coordGrid n a b k) ?_ ?_
      · intro hg0
        dsimp only [L] at hL; rw [dite_eq_left hg0, hmin_ge_iff] at hL
        exact (bitsToNat_ge_piecewiseBreakIndex_iff (by omega) hab (hK_mem _).1 k).mp hL
      · intro hg1
        dsimp only [R] at hR; rw [dite_eq_left hg1] at hR
        by_contra hlt; push Not at hlt
        have hge := (bitsToNat_ge_piecewiseBreakIndex_iff (by omega) hab (hK_mem _).1 k).mpr hlt
        have := (hmin_ge_iff _ k).mpr hge
        omega
    refine ⟨hfwd, fun hEq ↦ ?_⟩
    subst hEq
    obtain ⟨hlo, hhi⟩ := pieceIndex_bounds hG K hK_mono (coordGrid n a b k)
    constructor
    · dsimp only [L]
      by_cases hg0 : 0 < (pieceIndex hG K (coordGrid n a b k)).1
      · rw [dite_eq_left hg0, hmin_ge_iff]
        exact (bitsToNat_ge_piecewiseBreakIndex_iff (by omega) hab (hK_mem _).1 k).mpr (hlo hg0)
      · rw [dite_eq_right hg0]; exact Nat.zero_le _
    · dsimp only [R]
      by_cases hg1 : (pieceIndex hG K (coordGrid n a b k)).1 < G - 1
      · rw [dite_eq_left hg1]
        by_contra hge; push Not at hge
        have hge' := (hmin_ge_iff _ k).mp hge
        have hlt := (bitsToNat_ge_piecewiseBreakIndex_iff (by omega) hab (hK_mem _).1 k).mp hge'
        linarith [hhi hg1]
      · rw [dite_eq_right hg1]; exact bitsToNat_lt k
  -- Wire embeddings inside `Fin (4 + (ancCount + n))`.
  let dataReg : Fin n ↪ Fin (4 + (ancCount + n)) :=
    ⟨fun i ↦ ⟨4 + ancCount + i.1, by omega⟩, fun _ _ h ↦
      Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
  have hdataReg_val (i : Fin n) : (dataReg i).1 = 4 + ancCount + i.1 := rfl
  let cWire : Fin (4 + (ancCount + n)) := pwGapEmb hoA_le ⟨0, by omega⟩
  have hcWire_val : cWire.1 = 4 + oA := by simp [cWire, pwGapEmb_apply]
  have hdata_ne_c : ∀ i : Fin n, dataReg i ≠ cWire := fun i h ↦ by
    have hv := congrArg Fin.val h; rw [hdataReg_val, hcWire_val] at hv; omega
  -- Per-piece interval indicator circuit `C_ind g` (uniformly covering `n ≤ 2` and `n ≥ 3`).
  have hpiece_ind : ∀ g : Fin G,
      ∃ C_ind : Circuit (4 + (ancCount + n)),
        C_ind.IsOver elementaryGateSet ∧
        oneQubitCount C_ind ≤ 32 * n + 68 ∧
        cnotCount C_ind ≤ 24 * n + 16 ∧
        ∀ (gap : Fin (ancCount - oA) → Bool) (y : Fin (4 + (oA + n)) → Bool),
          (∀ j : Fin (ancCount - oA), 0 < j.1 → gap j = false) →
          Circuit.eval C_ind (ket (pwSplitEquiv hoA_le (gap, y))) =
            ket (pwSplitEquiv hoA_le
              (Function.update gap ⟨0, by omega⟩
                (gap ⟨0, by omega⟩ ^^
                  decide (pieceIndex hG K (coordGrid n a b (splitBits (splitBits y).2).2) = g)),
              y)) := by
    intro g
    have hdata_split (gap : Fin (ancCount - oA) → Bool) (y : Fin (4 + (oA + n)) → Bool) :
        pwSplitEquiv hoA_le (gap, y) ∘ dataReg = (splitBits (splitBits y).2).2 := by
      funext i
      have h1 : ¬((dataReg i).1 < 4 + oA) := by rw [hdataReg_val]; omega
      have h2 : ¬((dataReg i).1 < 4 + ancCount) := by rw [hdataReg_val]; omega
      dsimp only [Function.comp_apply, pwSplitEquiv, Equiv.coe_fn_mk]
      rw [dite_eq_right h1, dite_eq_right h2]
      simp only [splitBits_snd]
      exact congrArg y (Fin.ext (by
        change (dataReg i).1 - (ancCount - oA) = (Fin.natAdd 4 (Fin.natAdd oA i)).1
        rw [hdataReg_val, Fin.val_natAdd, Fin.val_natAdd]; omega))
    have hupd_c (gap : Fin (ancCount - oA) → Bool) (y : Fin (4 + (oA + n)) → Bool) (b' : Bool) :
        Function.update (pwSplitEquiv hoA_le (gap, y)) cWire b' =
          pwSplitEquiv hoA_le (Function.update gap ⟨0, by omega⟩ b', y) := by
      funext i
      by_cases hic : i = cWire
      · rw [hic, Function.update_self]
        have h1 : ¬(cWire.1 < 4 + oA) := by omega
        have h2 : cWire.1 < 4 + ancCount := by omega
        simp only [pwSplitEquiv, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
        have h0 : (⟨cWire.1 - (4 + oA), by omega⟩ : Fin (ancCount - oA)) = ⟨0, by omega⟩ :=
          Fin.ext (by simp [hcWire_val])
        rw [h0, Function.update_self]
      · rw [Function.update_of_ne hic]
        by_cases h1 : i.1 < 4 + oA
        · simp only [pwSplitEquiv, Equiv.coe_fn_mk, h1, ↓reduceDIte]
        · by_cases h2 : i.1 < 4 + ancCount
          · simp only [pwSplitEquiv, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
            have hne0 : (⟨i.1 - (4 + oA), by omega⟩ : Fin (ancCount - oA)) ≠ ⟨0, by omega⟩ := by
              intro h0; apply hic; apply Fin.ext
              have hv := congrArg Fin.val h0; dsimp only at hv; omega
            rw [Function.update_of_ne hne0]
          · simp only [pwSplitEquiv, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
    have hc_val (gap : Fin (ancCount - oA) → Bool) (y : Fin (4 + (oA + n)) → Bool) :
        pwSplitEquiv hoA_le (gap, y) cWire = gap ⟨0, by omega⟩ :=
      congrFun (congrArg Prod.fst ((pwSplitEquiv hoA_le).left_inv (gap, y))) ⟨0, by omega⟩
    by_cases hn2 : n ≤ 2
    · have hclean_eq : ancCount - oA - 1 = n - 1 := by
        dsimp only [ancCount, oA, piecewiseAncCount]; split_ifs <;> omega
      let ancs : Fin (n - 1) ↪ Fin (4 + (ancCount + n)) :=
        ⟨fun j ↦ pwGapEmb hoA_le ⟨j.1 + 1, by have := j.2; omega⟩, fun _ _ h ↦
          Fin.ext (by
            have hv := congrArg Fin.val ((pwGapEmb hoA_le).injective h); simp at hv; omega)⟩
      have hancs_val (j : Fin (n - 1)) : (ancs j).1 = 4 + oA + (j.1 + 1) := rfl
      have hdisj : ∀ i j, dataReg i ≠ ancs j := fun i j h ↦ by
        have hv := congrArg Fin.val h; rw [hdataReg_val, hancs_val] at hv; have := j.2; omega
      have hca : ∀ j, ancs j ≠ cWire := fun j h ↦ by
        have hv := congrArg Fin.val h; rw [hancs_val, hcWire_val] at hv; omega
      let C_ind := intervalIndicatorClean hn (L g) (R g) dataReg cWire ancs hdata_ne_c hdisj hca
      refine ⟨C_ind, isOver_elementary_intervalIndicatorClean _ _ _ _ _ _ _ _ _,
        oneQubitCount_intervalIndicatorClean_le _ _ _ _ _ _ _ _ _,
        (cnotCount_intervalIndicatorClean_le _ _ _ _ _ _ _ _ _).trans (by omega),
        fun gap y hgap ↦ ?_⟩
      have hanc0 : ∀ j : Fin (n - 1), pwSplitEquiv hoA_le (gap, y) (ancs j) = false := fun j ↦ by
        have hv : pwSplitEquiv hoA_le (gap, y) (ancs j) = gap ⟨j.1 + 1, by have := j.2; omega⟩ :=
          congrFun (congrArg Prod.fst ((pwSplitEquiv hoA_le).left_inv (gap, y)))
            ⟨j.1 + 1, by have := j.2; omega⟩
        exact hv.trans (hgap ⟨j.1 + 1, by have := j.2; omega⟩ (by simp))
      rw [eval_intervalIndicatorClean_ket hn (hLR g) dataReg cWire ancs
          hdata_ne_c hdisj hca _ hanc0,
        hdata_split, hc_val, decide_eq_decide.mpr (hmem_iff g _), hupd_c]
    · have hn3 : 3 ≤ n := by omega
      have hclean_eq : ancCount - oA - 1 = n - 3 := by
        dsimp only [ancCount, oA, piecewiseAncCount]; split_ifs <;> omega
      let dWire : Fin (4 + (ancCount + n)) := ⟨4, by omega⟩
      let ancs : Fin (n - 3) ↪ Fin (4 + (ancCount + n)) :=
        ⟨fun j ↦ pwGapEmb hoA_le ⟨j.1 + 1, by have := j.2; omega⟩, fun _ _ h ↦
          Fin.ext (by
            have hv := congrArg Fin.val ((pwGapEmb hoA_le).injective h); simp at hv; omega)⟩
      have hancs_val (j : Fin (n - 3)) : (ancs j).1 = 4 + oA + (j.1 + 1) := rfl
      have hd : ∀ i, dataReg i ≠ dWire := fun i h ↦ by
        have hv := congrArg Fin.val h; rw [hdataReg_val] at hv; dsimp only [dWire] at hv; omega
      have hcd : dWire ≠ cWire := fun h ↦ by
        have hv := congrArg Fin.val h
        have hoA_pos : 0 < oA := by dsimp only [oA]; split_ifs; omega
        rw [hcWire_val] at hv; dsimp only [dWire] at hv; omega
      have hdisj : ∀ i j, dataReg i ≠ ancs j := fun i j h ↦ by
        have hv := congrArg Fin.val h; rw [hdataReg_val, hancs_val] at hv; have := j.2; omega
      have hca : ∀ j, ancs j ≠ cWire := fun j h ↦ by
        have hv := congrArg Fin.val h; rw [hancs_val, hcWire_val] at hv; omega
      have hda : ∀ j, dWire ≠ ancs j := fun j h ↦ by
        have hv := congrArg Fin.val h; rw [hancs_val] at hv; dsimp only [dWire] at hv; omega
      let C_ind := intervalIndicatorCompact hn3 (L g) (R g) dataReg cWire dWire ancs
        hdata_ne_c hd hcd hdisj hca hda
      refine ⟨C_ind, isOver_elementary_intervalIndicatorCompact _ _ _ _ _ _ _ _ _ _ _ _ _,
        (oneQubitCount_intervalIndicatorCompact_le _ _ _ _ _ _ _ _ _ _ _ _ _).trans (by omega),
        cnotCount_intervalIndicatorCompact_le _ _ _ _ _ _ _ _ _ _ _ _ _,
        fun gap y hgap ↦ ?_⟩
      have hanc0 : ∀ j : Fin (n - 3), pwSplitEquiv hoA_le (gap, y) (ancs j) = false := fun j ↦ by
        have hv : pwSplitEquiv hoA_le (gap, y) (ancs j) = gap ⟨j.1 + 1, by have := j.2; omega⟩ :=
          congrFun (congrArg Prod.fst ((pwSplitEquiv hoA_le).left_inv (gap, y)))
            ⟨j.1 + 1, by have := j.2; omega⟩
        exact hv.trans (hgap ⟨j.1 + 1, by have := j.2; omega⟩ (by simp))
      rw [eval_intervalIndicatorCompact_ket hn3 (hLR g) dataReg cWire dWire ancs
        hdata_ne_c hd hcd hdisj hca hda _ hanc0,
        hdata_split, hc_val, decide_eq_decide.mpr (hmem_iff g _), hupd_c]
  choose C_ind hCind_over hCind_1q hCind_cn hCind_eval using hpiece_ind
  -- Build per-piece circuit `pieceCircuit g` and fold over `Fin G`.
  have hCora_shift_ne_c (g : Fin G) :
      ∀ gate ∈ Circuit.mapWires (pwOraEmb hoA_le) (C_ora g), ∀ i, gate.wires i ≠ cWire := by
    intro gate hgate i
    obtain ⟨g', _, rfl⟩ := List.mem_map.mp hgate
    exact pwOraEmb_ne_gap hoA_le (g'.wires i) ⟨0, by omega⟩
  let pieceCircuit (g : Fin G) : Circuit (4 + (ancCount + n)) :=
    C_ind g ++
      controlCircuit true cWire (Circuit.mapWires (pwOraEmb hoA_le) (C_ora g))
        (isOver_mapWires _ (hCora_over g)) (hCora_shift_ne_c g) ++
      adjointCircuit (C_ind g)
  let C_seq : Circuit (4 + (ancCount + n)) := seqCircuits pieceCircuit G le_rfl
  let C : Circuit (4 + (ancCount + n)) := hadamardLayerCircuit dataReg ++ C_seq
  -- Subspace action of `pieceCircuit g` on any state `pwLiftState gap0 φ` supported on data `= k`.
  let gap0 : Fin (ancCount - oA) → Bool := zeroBits (ancCount - oA)
  let gap1 : Fin (ancCount - oA) → Bool := Function.update gap0 ⟨0, by omega⟩ true
  have hgap0_clean : ∀ j : Fin (ancCount - oA), 0 < j.1 → gap0 j = false := fun _ _ ↦ rfl
  have hgap1_clean : ∀ j : Fin (ancCount - oA), 0 < j.1 → gap1 j = false := fun j hj ↦ by
    have hne : j ≠ ⟨0, by omega⟩ := fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
    dsimp only [gap1]; rw [Function.update_of_ne hne]; rfl
  have hInd_lift (g : Fin G) (k : Fin n → Bool) (φ : Qubits (4 + (oA + n)))
      (hsupp : ∀ y, φ.ofLp y ≠ 0 → (splitBits (splitBits y).2).2 = k) :
      Circuit.eval (C_ind g) (pwLiftState hoA_le gap0 φ) =
        pwLiftState hoA_le (if pieceIndex hG K (coordGrid n a b k) = g then gap1 else gap0) φ := by
    rw [← sum_smul_ket φ, pwLiftState_sum, map_sum, pwLiftState_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : φ.ofLp y = 0
    · rw [hy, zero_smul, pwLiftState_zero, pwLiftState_zero, map_zero]
    · rw [pwLiftState_smul, pwLiftState_smul, map_smul, pwLiftState_ket, pwLiftState_ket,
        hCind_eval g gap0 y hgap0_clean, hsupp y hy]
      congr 2
      have h0 : gap0 ⟨0, by omega⟩ = false := rfl
      rw [h0, Bool.false_xor]
      by_cases hpg : pieceIndex hG K (coordGrid n a b k) = g
      · simp only [hpg, decide_true, ↓reduceIte]; rfl
      · simp only [hpg, decide_false, ↓reduceIte]
        have hself : Function.update gap0 ⟨0, by omega⟩ false = gap0 :=
          Function.update_eq_self_iff.mpr rfl
        rw [hself]
  have hCtrl_lift (g : Fin G) (b : Bool) (φ : Qubits (4 + (oA + n))) :
      Circuit.eval
        (controlCircuit true cWire (Circuit.mapWires (pwOraEmb hoA_le) (C_ora g))
          (isOver_mapWires _ (hCora_over g)) (hCora_shift_ne_c g))
        (pwLiftState hoA_le (if b then gap1 else gap0) φ) =
      pwLiftState hoA_le (if b then gap1 else gap0)
        (if b then Circuit.eval (C_ora g) φ else φ) := by
    rw [← sum_smul_ket φ, pwLiftState_sum, map_sum]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, pwLiftState_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [pwLiftState_smul, map_smul, pwLiftState_ket, eval_controlCircuit_ket]
      have hc0 : pwSplitEquiv hoA_le (gap0, y) cWire = false :=
        congrFun (congrArg Prod.fst ((pwSplitEquiv hoA_le).left_inv (gap0, y))) ⟨0, by omega⟩
      rw [hc0, ite_eq_right Bool.false_ne_true, ← pwLiftState_ket]
    · simp only [↓reduceIte, map_sum, pwLiftState_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [pwLiftState_smul, map_smul, map_smul, pwLiftState_smul, pwLiftState_ket,
        eval_controlCircuit_ket]
      have hc1 : pwSplitEquiv hoA_le (gap1, y) cWire = true := by
        have h1 : ¬(cWire.1 < 4 + oA) := by omega
        have h2 : cWire.1 < 4 + ancCount := by omega
        simp only [pwSplitEquiv, Equiv.coe_fn_mk, h1, h2, ↓reduceDIte]
        have h0 : (⟨cWire.1 - (4 + oA), by omega⟩ : Fin (ancCount - oA)) = ⟨0, by omega⟩ :=
          Fin.ext (by simp [hcWire_val])
        rw [h0]; dsimp only [gap1]; rw [Function.update_self]
      rw [hc1, ite_eq_left rfl, ← pwLiftState_ket, eval_mapWires_pwOraEmb]
  have hpiece_eval (g : Fin G) (k : Fin n → Bool) (φ : Qubits (4 + (oA + n)))
      (hsupp : ∀ y, φ.ofLp y ≠ 0 → (splitBits (splitBits y).2).2 = k) :
      Circuit.eval (pieceCircuit g) (pwLiftState hoA_le gap0 φ) =
        pwLiftState hoA_le gap0
          (if pieceIndex hG K (coordGrid n a b k) = g then Circuit.eval (C_ora g) φ else φ) := by
    dsimp only [pieceCircuit]
    rw [Circuit.eval_append, Circuit.eval_append, hInd_lift g k φ hsupp]
    by_cases hpg : pieceIndex hG K (coordGrid n a b k) = g
    · rw [ite_eq_left hpg, ite_eq_left hpg]
      have h1 := hCtrl_lift g true φ
      simp only [↓reduceIte] at h1
      rw [h1]
      have hsupp' : ∀ y, (Circuit.eval (C_ora g) φ).ofLp y ≠ 0 →
          (splitBits (splitBits y).2).2 = k := by
        intro y hy
        by_contra hne
        apply hy
        rw [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hx : φ.ofLp x = 0
        · rw [hx, mul_zero]
        · rw [hCora_pres g y x (by rw [hsupp x hx]; exact hne), zero_mul]
      have hind' := hInd_lift g k (Circuit.eval (C_ora g) φ) hsupp'
      rw [ite_eq_left hpg] at hind'
      conv_lhs => rw [← hind']
      rw [eval_adjointCircuit_eval]
    · rw [ite_eq_right hpg, ite_eq_right hpg]
      have h0 := hCtrl_lift g false φ
      simp only [Bool.false_eq_true, ↓reduceIte] at h0
      rw [h0]
      have hind' := hInd_lift g k φ hsupp
      rw [ite_eq_right hpg] at hind'
      conv_lhs => rw [← hind']
      rw [eval_adjointCircuit_eval]
  -- Evaluate `seqCircuits pieceCircuit m hm` on `|0⟩^4 |0⟩^ancCount |k⟩^n` by induction on `m ≤ G`.
  have hseq_eval (k : Fin n → Bool) :
      ∀ (m : ℕ) (hm : m ≤ G),
        let gstar := pieceIndex hG K (coordGrid n a b k)
        let e0 := tensorState (ketZero 4) (tensorState (ketZero oA) (ket k))
        Circuit.eval (seqCircuits pieceCircuit m hm) (pwLiftState hoA_le gap0 e0) =
          pwLiftState hoA_le gap0 (if gstar.1 < m then Circuit.eval (C_ora gstar) e0 else e0) := by
    intro m hm gstar e0
    have he0_supp : ∀ y, e0.ofLp y ≠ 0 → (splitBits (splitBits y).2).2 = k := by
      intro y hy
      dsimp only [e0] at hy
      rw [tensorState_apply, tensorState_apply, ket_apply] at hy
      by_contra hne; apply hy; simp [hne]
    have hora_supp : ∀ y, (Circuit.eval (C_ora gstar) e0).ofLp y ≠ 0 →
        (splitBits (splitBits y).2).2 = k := by
      intro y hy
      by_contra hne; apply hy
      rw [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : e0.ofLp x = 0
      · rw [hx, mul_zero]
      · rw [hCora_pres gstar y x (by rw [he0_supp x hx]; exact hne), zero_mul]
    induction m with
    | zero => simp [seqCircuits]
    | succ m ih =>
      dsimp only [seqCircuits]
      rw [Circuit.eval_append, ih (by omega)]
      by_cases hlt : gstar.1 < m
      · rw [ite_eq_left hlt, ite_eq_left (by omega : gstar.1 < m + 1),
          hpiece_eval ⟨m, hm⟩ k _ hora_supp]
        have hne : gstar ≠ ⟨m, hm⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        rw [ite_eq_right hne]
      · rw [ite_eq_right hlt, hpiece_eval ⟨m, hm⟩ k _ he0_supp]
        by_cases heq : gstar.1 = m
        · have hg : gstar = ⟨m, hm⟩ := Fin.ext heq
          rw [ite_eq_left hg, ite_eq_left (by omega : gstar.1 < m + 1), hg]
        · have hne : gstar ≠ ⟨m, hm⟩ := fun h ↦ heq (congrArg Fin.val h)
          rw [ite_eq_right hne, ite_eq_right (by omega : ¬(gstar.1 < m + 1))]
  -- Assemble full circuit evaluation, post-selection, probability, and gate counts.
  have hH_zero :
      Circuit.eval (hadamardLayerCircuit dataReg) (ketZero (4 + (ancCount + n))) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) •
          ∑ k : Fin n → Bool, tensorState (ketZero 4) (tensorState (ketZero ancCount) (ket k)) := by
    rw [ketZero_eq, eval_hadamardLayerCircuit_ket]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp0 :
        (∑ i : Fin n, if zeroBits (4 + (ancCount + n)) (dataReg i) && k i then (1 : ℕ) else 0) =
          0 := by
      simp [zeroBits_apply]
    rw [hexp0, pow_zero, one_smul, ketZero_eq, ketZero_eq, tensorState_ket, tensorState_ket]
    congr 1; funext w
    by_cases hw : ∃ i : Fin n, dataReg i = w
    · rw [dite_eq_left hw]
      set idx : Fin n := hw.choose
      have hidx : dataReg idx = w := hw.choose_spec
      have hi : w = Fin.natAdd 4 (Fin.natAdd ancCount idx) :=
        hidx.symm.trans (Fin.ext (by
          rw [hdataReg_val, Fin.val_natAdd, Fin.val_natAdd]; omega))
      conv_rhs => rw [hi]
      rw [joinBits_natAdd, joinBits_natAdd]
    · rw [dite_eq_right hw]
      have hwlt : w.1 < 4 + ancCount := by
        by_contra hge
        exact hw ⟨⟨w.1 - (4 + ancCount), by have := w.2; omega⟩,
          Fin.ext (by change 4 + ancCount + (w.1 - (4 + ancCount)) = w.1; omega)⟩
      by_cases hw4 : w.1 < 4
      · have h1 : w = Fin.castAdd (ancCount + n) ⟨w.1, hw4⟩ := Fin.ext rfl
        conv_rhs => rw [h1]
        rw [joinBits_castAdd]; rfl
      · have h1 : w = Fin.natAdd 4 (Fin.castAdd n ⟨w.1 - 4, by omega⟩) :=
          Fin.ext (by simp; omega)
        conv_rhs => rw [h1]
        rw [joinBits_natAdd, joinBits_castAdd]; rfl
  have hpost_ket (k : Fin n → Bool) :
      postSelectZero 4 (ancCount + n)
        (Circuit.eval C_seq (tensorState (ketZero 4) (tensorState (ketZero ancCount) (ket k)))) =
      ((Λ⁻¹ : ℂ) * f (coordGrid n a b k)) • tensorState (ketZero ancCount) (ket k) := by
    rw [pwLiftState_init hoA_le k]
    have hs := hseq_eval k G le_rfl
    dsimp only at hs
    rw [ite_eq_left (pieceIndex hG K (coordGrid n a b k)).2] at hs
    dsimp only [C_seq]
    rw [hs]
    set gstar := pieceIndex hG K (coordGrid n a b k)
    obtain ⟨A_tilde, hact, hAeq⟩ :=
      (isPostSelectedBlockEncoding_exact_iff 4 oA n Λ hΛ_pos.le _ _).mp (hCora_be gstar)
    have hAt : A_tilde = (Λ⁻¹ : ℂ) • Matrix.diagonal fun j ↦ f_piece gstar (coordGrid n a b j) := by
      ext i j
      have hij := congrFun (congrFun hAeq i) j
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      have hΛC : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ_pos.ne'
      split_ifs with h
      · subst h; simp only [↓reduceIte] at hij
        exact mul_left_cancel₀ hΛC (by rw [← hij, ← mul_assoc, mul_inv_cancel₀ hΛC, one_mul])
      · simp only [h, ↓reduceIte] at hij; rw [mul_zero]
        exact (mul_eq_zero.mp hij.symm).resolve_left hΛC
    refine postSelectZero_pwLiftState_of_eq hoA_le _ _ k ?_
    rw [Circuit.eval, hact (ket k), hAt, map_smul, smul_apply, tensorState_smul_right]
    have hmul : toEuclideanCLM (𝕜 := ℂ)
        (Matrix.diagonal fun j ↦ f_piece gstar (coordGrid n a b j)) (ket k) =
        f_piece gstar (coordGrid n a b k) • ket k := by
      ext j
      change ((Matrix.diagonal fun i ↦ f_piece gstar (coordGrid n a b i)) *ᵥ (ket k).ofLp) j = _
      simp only [Matrix.mulVec_diagonal, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      by_cases hjk : j = k <;> simp [hjk]
    rw [hmul, tensorState_smul_right, smul_smul]
    dsimp only [f]
    rw [evalPiecewisePoly_eq]
  have hps_sum : ∀ f' : (Fin n → Bool) → Qubits (4 + (ancCount + n)),
      postSelectZero 4 (ancCount + n) (∑ k, f' k) =
        ∑ k, postSelectZero 4 (ancCount + n) (f' k) := by
    intro f'; ext w; simp [postSelectZero_apply, WithLp.ofLp_sum]
  have hpost :
      postSelectZero 4 (ancCount + n) (Circuit.eval C (ketZero (4 + (ancCount + n)))) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (Λ⁻¹ : ℂ)) •
          tensorState (ketZero ancCount) (unnormFunctionState n a b f) := by
    dsimp only [C]
    rw [Circuit.eval_append, hH_zero, map_smul, map_sum, postSelectZero_smul, hps_sum]
    simp_rw [hpost_ket]
    ext w
    simp only [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      tensorState_apply, unnormFunctionState_apply, ket_apply]
    rw [Finset.sum_eq_single (splitBits w).2]
    · simp only [↓reduceIte, mul_one]; ring
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hprob :
      postSelectZeroProb 4 (ancCount + n) (Circuit.eval C (ketZero (4 + (ancCount + n)))) =
        ‖unnormFunctionState n a b f‖ ^ 2 / ((2 : ℝ) ^ n * Λ ^ 2) := by
    rw [postSelectZeroProb_eq_norm_sq, hpost, norm_smul, mul_pow, norm_sq_tensorState,
      ketZero_eq, norm_ket, one_pow, one_mul]
    have hcoeff : ‖((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (Λ⁻¹ : ℂ))‖ ^ 2 =
        ((2 : ℝ) ^ n * Λ ^ 2)⁻¹ := by
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        Real.norm_of_nonneg hΛ_pos.le, mul_pow, inv_pow, inv_pow, inv_pow,
        ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← mul_inv]
    rw [hcoeff, div_eq_inv_mul]
  have hseq_over : ∀ (m : ℕ) (hm : m ≤ G),
      (seqCircuits pieceCircuit m hm).IsOver elementaryGateSet := by
    intro m; induction m with
    | zero => intro _ g hg; cases hg
    | succ m ih =>
      intro hm; dsimp only [seqCircuits]
      refine isOver_append (ih (by omega)) ?_
      dsimp only [pieceCircuit]
      exact isOver_append (isOver_append (hCind_over _)
        (isOver_elementary_controlCircuit _ _ _ _ _))
        (isOver_elementary_adjointCircuit (hCind_over _))
  have hseq_1q : ∀ (m : ℕ) (hm : m ≤ G),
      oneQubitCount (seqCircuits pieceCircuit m hm) ≤
        16399 * (∑ g ∈ Finset.univ.filter (fun g : Fin G ↦ g.1 < m), Q g) * n ^ 2 := by
    intro m; induction m with
    | zero => intro _; simp [seqCircuits]
    | succ m ih =>
      intro hm; dsimp only [seqCircuits]
      rw [oneQubitCount_append]
      have hstep : oneQubitCount (pieceCircuit ⟨m, hm⟩) ≤ 16399 * Q ⟨m, hm⟩ * n ^ 2 := by
        dsimp only [pieceCircuit]
        rw [oneQubitCount_append, oneQubitCount_append, oneQubitCount_adjointCircuit,
          oneQubitCount_controlCircuit, oneQubitCount_mapWires, cnotCount_mapWires,
          hCora_1q ⟨m, hm⟩, hCora_cn ⟨m, hm⟩]
        exact pw_piece_gate_1q hn (hQ ⟨m, hm⟩) hCx_1q hCx_cn (hCind_1q ⟨m, hm⟩)
      have hfilt : (Finset.univ.filter fun g : Fin G ↦ g.1 < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter fun g : Fin G ↦ g.1 < m) := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : (⟨m, hm⟩ : Fin G) ∉ Finset.univ.filter (fun g : Fin G ↦ g.1 < m) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem, mul_add, add_mul]
      have hprev := ih (by omega)
      omega
  have hseq_cn : ∀ (m : ℕ) (hm : m ≤ G),
      cnotCount (seqCircuits pieceCircuit m hm) ≤
        10500 * (∑ g ∈ Finset.univ.filter (fun g : Fin G ↦ g.1 < m), Q g) * n ^ 2 := by
    intro m; induction m with
    | zero => intro _; simp [seqCircuits]
    | succ m ih =>
      intro hm; dsimp only [seqCircuits]
      rw [cnotCount_append]
      have hstep : cnotCount (pieceCircuit ⟨m, hm⟩) ≤ 10500 * Q ⟨m, hm⟩ * n ^ 2 := by
        dsimp only [pieceCircuit]
        rw [cnotCount_append, cnotCount_append, cnotCount_adjointCircuit,
          cnotCount_controlCircuit, oneQubitCount_mapWires, cnotCount_mapWires,
          hCora_1q ⟨m, hm⟩, hCora_cn ⟨m, hm⟩]
        exact pw_piece_gate_cn hn (hQ ⟨m, hm⟩) hCx_1q hCx_cn (hCind_cn ⟨m, hm⟩)
      have hfilt : (Finset.univ.filter fun g : Fin G ↦ g.1 < m + 1) =
          insert ⟨m, hm⟩ (Finset.univ.filter fun g : Fin G ↦ g.1 < m) := by
        ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnotmem : (⟨m, hm⟩ : Fin G) ∉ Finset.univ.filter (fun g : Fin G ↦ g.1 < m) := by
        simp
      rw [hfilt, Finset.sum_insert hnotmem, mul_add, add_mul]
      have hprev := ih (by omega)
      omega
  have hall_filt : (Finset.univ.filter fun g : Fin G ↦ g.1 < G) = Finset.univ := by
    ext g; simp
  refine ⟨C, hanc_le, isOver_append (isOver_elementary_hadamardLayerCircuit _) (hseq_over G le_rfl),
    ?_, ?_, hpost, hprob, ?_⟩
  · dsimp only [C, C_seq]
    rw [oneQubitCount_append, oneQubitCount_hadamardLayerCircuit]
    have h1 := hseq_1q G le_rfl; rw [hall_filt] at h1
    have hQsum : 1 ≤ ∑ g : Fin G, Q g :=
      (hQ ⟨0, hG⟩).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
    have hn_le : n ≤ (∑ g : Fin G, Q g) * n ^ 2 := by nlinarith
    calc n + oneQubitCount (seqCircuits pieceCircuit G le_rfl)
        ≤ (∑ g : Fin G, Q g) * n ^ 2 + 16399 * (∑ g : Fin G, Q g) * n ^ 2 := by omega
      _ = 16400 * (∑ g : Fin G, Q g) * n ^ 2 := by ring
  · dsimp only [C, C_seq]
    rw [cnotCount_append, cnotCount_hadamardLayerCircuit, zero_add]
    have h1 := hseq_cn G le_rfl; rw [hall_filt] at h1
    exact h1
  · intro hne prob
    have hnorm_pos : 0 < ‖unnormFunctionState n a b f‖ := norm_pos_iff.mpr hne
    have hprob_eq : prob = ‖unnormFunctionState n a b f‖ ^ 2 / ((2 : ℝ) ^ n * Λ ^ 2) := hprob
    have hprob_pos : 0 < prob := by rw [hprob_eq]; positivity
    have hprob_le : prob ≤ 1 := by
      have hle : ‖postSelectZero 4 (ancCount + n)
          (Circuit.eval C (ketZero (4 + (ancCount + n))))‖ ^ 2 ≤
          ‖Circuit.eval C (ketZero (4 + (ancCount + n)))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hsum_sub :
            (∑ z : Fin (ancCount + n) → Bool,
              ‖(postSelectZero 4 (ancCount + n)
                (Circuit.eval C (ketZero (4 + (ancCount + n))))).ofLp z‖ ^ 2) =
            ∑ w ∈ Finset.univ.filter (fun w : Fin (4 + (ancCount + n)) → Bool ↦
                (splitBits w).1 = zeroBits 4),
              ‖(Circuit.eval C (ketZero (4 + (ancCount + n)))).ofLp w‖ ^ 2 := by
          refine Finset.sum_nbij' (fun z ↦ joinBits (zeroBits 4) z) (fun w ↦ (splitBits w).2)
            (fun z _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun z _ ↦ by simp)
            (fun w hw ↦ by rw [← (Finset.mem_filter.mp hw).2, joinBits_splitBits])
            (fun z _ ↦ by simp [postSelectZero_apply])
        rw [hsum_sub]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have hunit : ‖Circuit.eval C (ketZero (4 + (ancCount + n)))‖ ^ 2 = 1 := by
        rw [Circuit.eval, LinearIsometryEquiv.norm_map, ketZero_eq, norm_ket, one_pow]
      rw [← postSelectZeroProb_eq_norm_sq] at hle
      linarith
    refine ⟨hprob_pos, hprob_le, ?_⟩
    rw [hpost, smul_smul, discreteFunctionState_eq, tensorState_smul_right]
    congr 1
    have hsqrt2n : Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt 2 ^ n), ← pow_mul, mul_comm n 2,
        pow_mul, Real.sq_sqrt (by norm_num)]
    have hsqrt : Real.sqrt prob = ‖unnormFunctionState n a b f‖ / (Real.sqrt 2 ^ n * Λ) := by
      rw [hprob_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnorm_pos.le,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hΛ_pos.le, hsqrt2n]
    rw [hsqrt]
    have hne_s2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hne_s2n : ((Real.sqrt 2 : ℝ) : ℂ) ^ n ≠ 0 := pow_ne_zero n hne_s2
    have hne_Λ : (Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΛ_pos.ne'
    have hne_u : (‖unnormFunctionState n a b f‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    push_cast
    field_simp [hne_s2n, hne_Λ, hne_u]
    rw [← mul_pow, mul_one_div_cancel hne_s2, one_pow]


end Papers.arxiv_2411_01131
