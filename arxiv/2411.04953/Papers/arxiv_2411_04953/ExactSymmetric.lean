module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, "Quantum
   Threshold is Powerful", arXiv:2411.04953, https://arxiv.org/abs/2411.04953. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04953.Substitution
public import Papers.arxiv_2411_04953.Amplification
public import Papers.arxiv_2411_04953.ExactWeightEq
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Constant-Depth Symmetric Functions in `QNC^0_{wf}`

Unconditional exact depth-27, size-`O(n^3)` `QNC^0_{wf}` circuits for arbitrary symmetric
Boolean functions `f(|x|)` (Høyer–Špalek 2005; Takahashi–Tani 2016; `main.tex:122, 453-456, 542`)
and resulting complexity-class inclusions into `QNC^i_{wf}` and `BQNC^i_{wf}`.

## Main definitions

* `symmetricFuncCircuit`, `symmetricFuncCircuitRight`: exact depth-27, size-`O(n^3)` circuits for
  arbitrary symmetric Boolean functions `f(|x|)` over `qncWfGates`.

## Main results

* `exact_thresholdGate_over_qncWf`, `exact_genToffoli_over_qncWf`, `exact_modGate_over_qncWf`:
  exact constant-depth polynomial-size simulations of `Th_{n, k}`, `∧_n`, and `MOD_{n, m}`.
* `hasMaj9_qncWfGates`: `HasMaj9 qncWfGates`.
* `qtc_subset_qncWf`, `bqtc_subset_bqncWf`, `qac_subset_qncWf`, `qacWf_eq_qncWf`,
  `qtcWf_eq_qncWf`, `qncMod_subset_qncWf`, `qacMod_subset_qncWf`: exact and bounded-error
  inclusions into `QNC^i_{wf}` / `BQNC^i_{wf}`.
-/

public section

namespace Papers.arxiv_2411_04953

open Cslib.Quantum Matrix

/-! ### Exact Arbitrary Symmetric Boolean Functions in `QNC^0_{wf}` (Depth 27, Size `O(n^3)`) -/

/-- Ancilla qubit count `(n + 1) + n(n + 1) + (n + 1) * eqAnc n` for `symmetricFuncCircuit`. -/
def symAnc (n : ℕ) : ℕ :=
  (n + 1) + n * (n + 1) + (n + 1) * eqAnc n

private theorem symAnc_le (n : ℕ) : symAnc n ≤ 14 * (n + 1) ^ 3 := by
  have heq := eqAnc_le n
  dsimp only [symAnc]
  nlinarith

private def symXEmb (n : ℕ) : Fin n ↪ Fin ((n + 1) + symAnc n) :=
  ⟨fun i => ⟨i.1 + 1, by omega⟩, fun i j h => Fin.ext (by
    have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩

private theorem symXEmb_val (n : ℕ) (i : Fin n) : (symXEmb n i).1 = i.1 + 1 := rfl

private def symEEmb (n : ℕ) : Fin (n + 1) ↪ Fin ((n + 1) + symAnc n) :=
  ⟨fun a => ⟨n + 1 + a.1, by dsimp [symAnc]; omega⟩, fun a b h => Fin.ext (by
    have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩

private theorem symEEmb_val (n : ℕ) (a : Fin (n + 1)) : (symEEmb n a).1 = n + 1 + a.1 := rfl

private def symXCEmb (n : ℕ) (i : Fin n) (a : Fin (n + 1)) : Fin ((n + 1) + symAnc n) :=
  ⟨n + 1 + (n + 1) + i.1 * (n + 1) + a.1, by
    dsimp [symAnc]
    have hmul : (i.1 + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ i.isLt
    nlinarith [a.isLt]⟩

private theorem symXCEmb_val (n : ℕ) (i : Fin n) (a : Fin (n + 1)) :
    (symXCEmb n i a).1 = n + 1 + (n + 1) + i.1 * (n + 1) + a.1 := rfl

private theorem symXCEmb_inj (n : ℕ) {i₁ i₂ : Fin n} {a₁ a₂ : Fin (n + 1)}
    (h : symXCEmb n i₁ a₁ = symXCEmb n i₂ a₂) : i₁ = i₂ ∧ a₁ = a₂ := by
  have hv := congrArg Fin.val h
  rw [symXCEmb_val, symXCEmb_val] at hv
  have h1 : i₁.1 * (n + 1) + a₁.1 = i₂.1 * (n + 1) + a₂.1 := by omega
  have hi : i₁.1 = i₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁.1 + 1) * (n + 1) ≤ i₂.1 * (n + 1) := Nat.mul_le_mul_right _ hlt
      nlinarith [a₁.isLt, a₂.isLt]
    · have : (i₂.1 + 1) * (n + 1) ≤ i₁.1 * (n + 1) := Nat.mul_le_mul_right _ hgt
      nlinarith [a₁.isLt, a₂.isLt]
  exact ⟨Fin.ext hi, Fin.ext (by nlinarith)⟩

private def symEqAncEmb (n : ℕ) (a : Fin (n + 1)) (j : Fin (eqAnc n)) : Fin ((n + 1) + symAnc n) :=
  ⟨n + 1 + (n + 1) + n * (n + 1) + a.1 * eqAnc n + j.1, by
    dsimp [symAnc]
    have hmul : (a.1 + 1) * eqAnc n ≤ (n + 1) * eqAnc n := Nat.mul_le_mul_right _ a.isLt
    nlinarith [j.isLt]⟩

private theorem symEqAncEmb_val (n : ℕ) (a : Fin (n + 1)) (j : Fin (eqAnc n)) :
    (symEqAncEmb n a j).1 = n + 1 + (n + 1) + n * (n + 1) + a.1 * eqAnc n + j.1 := rfl

private theorem symEqAncEmb_inj (n : ℕ) {a₁ a₂ : Fin (n + 1)} {j₁ j₂ : Fin (eqAnc n)}
    (h : symEqAncEmb n a₁ j₁ = symEqAncEmb n a₂ j₂) : a₁ = a₂ ∧ j₁ = j₂ := by
  have hv := congrArg Fin.val h
  rw [symEqAncEmb_val, symEqAncEmb_val] at hv
  have h1 : a₁.1 * eqAnc n + j₁.1 = a₂.1 * eqAnc n + j₂.1 := by omega
  have ha : a₁.1 = a₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (a₁.1 + 1) * eqAnc n ≤ a₂.1 * eqAnc n := Nat.mul_le_mul_right _ hlt
      nlinarith [j₁.isLt, j₂.isLt]
    · have : (a₂.1 + 1) * eqAnc n ≤ a₁.1 * eqAnc n := Nat.mul_le_mul_right _ hgt
      nlinarith [j₁.isLt, j₂.isLt]
  exact ⟨Fin.ext ha, Fin.ext (by nlinarith)⟩

private def symFanXEmb (n : ℕ) (i : Fin n) : Fin ((n + 1) + 1) ↪ Fin ((n + 1) + symAnc n) :=
  ⟨fun k => if hk : k.1 = 0 then symXEmb n i else symXCEmb n i ⟨k.1 - 1, by omega⟩,
    fun k₁ k₂ h => by
      dsimp only at h
      by_cases h1 : k₁.1 = 0 <;> by_cases h2 : k₂.1 = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val h; rw [symXEmb_val, symXCEmb_val] at hv; omega
      · rw [dite_eq_right h1, dite_eq_left h2] at h
        have hv := congrArg Fin.val h; rw [symXEmb_val, symXCEmb_val] at hv; omega
      · rw [dite_eq_right h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val (symXCEmb_inj n h).2
        dsimp only at hv; exact Fin.ext (by omega)⟩

private theorem symFanXEmb_apply (n : ℕ) (i : Fin n) (k : Fin ((n + 1) + 1)) :
    symFanXEmb n i k =
      if _ : k.1 = 0 then symXEmb n i else symXCEmb n i ⟨k.1 - 1, by omega⟩ := rfl

private noncomputable def symFanX (n : ℕ) : LayeredCircuit ((n + 1) + symAnc n) :=
  LayeredCircuit.parallelCopies
    (LayeredCircuit.singleGate ⟨(n + 1) + 1, fanoutGate (n + 1), Function.Embedding.refl _⟩)
    ((List.finRange n).map (symFanXEmb n))
    ((List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).map _ fun {i j} hij a b h => by
      rw [symFanXEmb_apply, symFanXEmb_apply] at h
      by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
      · rw [dite_eq_left ha, dite_eq_left hb] at h; exact hij ((symXEmb n).injective h)
      · rw [dite_eq_left ha, dite_eq_right hb] at h
        have hv := congrArg Fin.val h; rw [symXEmb_val, symXCEmb_val] at hv; omega
      · rw [dite_eq_right ha, dite_eq_left hb] at h
        have hv := congrArg Fin.val h; rw [symXEmb_val, symXCEmb_val] at hv; omega
      · rw [dite_eq_right ha, dite_eq_right hb] at h; exact hij (symXCEmb_inj n h).1)

private def symEqBlockEmb (n : ℕ) (a : Fin (n + 1)) :
    Fin ((n + 1) + eqAnc n) ↪ Fin ((n + 1) + symAnc n) :=
  ⟨fun k =>
    if hk0 : k.1 = 0 then symEEmb n a
    else if hkx : k.1 < n + 1 then symXCEmb n ⟨k.1 - 1, by omega⟩ a
    else symEqAncEmb n a ⟨k.1 - (n + 1), by omega⟩,
    fun k₁ k₂ h => by
      dsimp only at h
      by_cases h10 : k₁.1 = 0 <;> by_cases h20 : k₂.1 = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left h10, dite_eq_right h20] at h
        have hv := congrArg Fin.val h; rw [symEEmb_val] at hv
        split_ifs at hv <;> simp only [symXCEmb_val, symEqAncEmb_val] at hv <;> omega
      · rw [dite_eq_right h10, dite_eq_left h20] at h
        have hv := congrArg Fin.val h; rw [symEEmb_val] at hv
        split_ifs at hv <;> simp only [symXCEmb_val, symEqAncEmb_val] at hv <;> omega
      · rw [dite_eq_right h10, dite_eq_right h20] at h
        by_cases h1x : k₁.1 < n + 1 <;> by_cases h2x : k₂.1 < n + 1
        · rw [dite_eq_left h1x, dite_eq_left h2x] at h
          have hv := congrArg Fin.val (symXCEmb_inj n h).1
          dsimp only at hv; exact Fin.ext (by omega)
        · rw [dite_eq_left h1x, dite_eq_right h2x] at h
          have hv := congrArg Fin.val h; rw [symXCEmb_val, symEqAncEmb_val] at hv
          dsimp only at hv
          have hmul : (k₁.1 - 1 + 1) * (n + 1) ≤ n * (n + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith [a.isLt]
        · rw [dite_eq_right h1x, dite_eq_left h2x] at h
          have hv := congrArg Fin.val h; rw [symXCEmb_val, symEqAncEmb_val] at hv
          dsimp only at hv
          have hmul : (k₂.1 - 1 + 1) * (n + 1) ≤ n * (n + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith [a.isLt]
        · rw [dite_eq_right h1x, dite_eq_right h2x] at h
          have hv := congrArg Fin.val (symEqAncEmb_inj n h).2; dsimp only at hv
          exact Fin.ext (by omega)⟩

private theorem symEqBlockEmb_apply (n : ℕ) (a : Fin (n + 1)) (k : Fin ((n + 1) + eqAnc n)) :
    symEqBlockEmb n a k =
      if _ : k.1 = 0 then symEEmb n a
      else if _ : k.1 < n + 1 then symXCEmb n ⟨k.1 - 1, by omega⟩ a
      else symEqAncEmb n a ⟨k.1 - (n + 1), by omega⟩ := rfl

private noncomputable def symEqBlocks (n : ℕ) (f : ℕ → Bool) :
    LayeredCircuit ((n + 1) + symAnc n) :=
  LayeredCircuit.parallelList
    ((List.finRange (n + 1)).map fun a =>
      ((if f a.1 then exactWeightEqCircuit n a.1 else LayeredCircuit.empty _).mapWires
        (symEqBlockEmb n a), Finset.univ.map (symEqBlockEmb n a)))
    (by
      intro p hp
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      exact LayeredCircuit.supportedOn_mapWires _ _)
    ((List.nodup_iff_pairwise_ne.mp (List.nodup_finRange (n + 1))).map _ fun {a b} hab => by
      refine Finset.disjoint_left.mpr fun q hqa hqb => ?_
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_map.mp hqa
      obtain ⟨k₂, _, h⟩ := Finset.mem_map.mp hqb
      have h' : symEqBlockEmb n a k₁ = symEqBlockEmb n b k₂ := h.symm
      rw [symEqBlockEmb_apply, symEqBlockEmb_apply] at h'
      by_cases h10 : k₁.1 = 0 <;> by_cases h20 : k₂.1 = 0
      · rw [dite_eq_left h10, dite_eq_left h20] at h'; exact hab ((symEEmb n).injective h')
      · rw [dite_eq_left h10, dite_eq_right h20] at h'
        have hv := congrArg Fin.val h'; rw [symEEmb_val] at hv
        split_ifs at hv <;> simp only [symXCEmb_val, symEqAncEmb_val] at hv <;> omega
      · rw [dite_eq_right h10, dite_eq_left h20] at h'
        have hv := congrArg Fin.val h'; rw [symEEmb_val] at hv
        split_ifs at hv <;> simp only [symXCEmb_val, symEqAncEmb_val] at hv <;> omega
      · rw [dite_eq_right h10, dite_eq_right h20] at h'
        by_cases h1x : k₁.1 < n + 1 <;> by_cases h2x : k₂.1 < n + 1
        · rw [dite_eq_left h1x, dite_eq_left h2x] at h'; exact hab (symXCEmb_inj n h').2
        · rw [dite_eq_left h1x, dite_eq_right h2x] at h'
          have hv := congrArg Fin.val h'; rw [symXCEmb_val, symEqAncEmb_val] at hv
          dsimp only at hv
          have hmul : (k₁.1 - 1 + 1) * (n + 1) ≤ n * (n + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith [a.isLt]
        · rw [dite_eq_right h1x, dite_eq_left h2x] at h'
          have hv := congrArg Fin.val h'; rw [symXCEmb_val, symEqAncEmb_val] at hv
          dsimp only at hv
          have hmul : (k₂.1 - 1 + 1) * (n + 1) ≤ n * (n + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          nlinarith [b.isLt]
        · rw [dite_eq_right h1x, dite_eq_right h2x] at h'; exact hab (symEqAncEmb_inj n h').1)

private def symParEmb (n : ℕ) : Fin ((n + 1) + 1) ↪ Fin ((n + 1) + symAnc n) :=
  ⟨fun k => if hk : k.1 = 0 then ⟨0, by omega⟩ else symEEmb n ⟨k.1 - 1, by omega⟩,
    fun k₁ k₂ h => by
      dsimp only at h
      by_cases h1 : k₁.1 = 0 <;> by_cases h2 : k₂.1 = 0
      · exact Fin.ext (by omega)
      · rw [dite_eq_left h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val h; rw [symEEmb_val] at hv; dsimp only at hv; omega
      · rw [dite_eq_right h1, dite_eq_left h2] at h
        have hv := congrArg Fin.val h; rw [symEEmb_val] at hv; dsimp only at hv; omega
      · rw [dite_eq_right h1, dite_eq_right h2] at h
        have hv := congrArg Fin.val ((symEEmb n).injective h); dsimp only at hv
        exact Fin.ext (by omega)⟩

private theorem symParEmb_apply (n : ℕ) (k : Fin ((n + 1) + 1)) :
    symParEmb n k =
      if _ : k.1 = 0 then ⟨0, by omega⟩ else symEEmb n ⟨k.1 - 1, by omega⟩ := rfl

/-- Exact depth-`≤ 27`, size-`O(n^3)` circuit over `qncWfGates` implementing
`boolFuncGateLeft (fun x => f (hammingWeight x))` for any `f : ℕ → Bool`. -/
noncomputable def symmetricFuncCircuit (n : ℕ) (f : ℕ → Bool) :
    LayeredCircuit ((n + 1) + symAnc n) :=
  let prep := (symFanX n).append (symEqBlocks n f)
  LayeredCircuit.seq [prep, (parityCircuit (n + 1)).mapWires (symParEmb n), prep.dagger]

theorem depth_symmetricFuncCircuit_le (n : ℕ) (f : ℕ → Bool) :
    (symmetricFuncCircuit n f).depth ≤ 27 := by
  have hF : (symFanX n).depth ≤ 1 :=
    (LayeredCircuit.depth_parallelCopies_le _ _ _).trans (by simp)
  have hE : (symEqBlocks n f).depth ≤ 12 := by
    refine LayeredCircuit.depth_parallelList_le _ _ _ fun p hp => ?_
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    rw [LayeredCircuit.depth_mapWires]
    split_ifs
    · exact depth_exactWeightEqCircuit_le n a.1
    · simp
  simp only [symmetricFuncCircuit, LayeredCircuit.depth_seq, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.depth_append,
    LayeredCircuit.depth_mapWires, depth_parityCircuit, LayeredCircuit.depth_dagger]
  omega

theorem size_symmetricFuncCircuit_le (n : ℕ) (f : ℕ → Bool) :
    (symmetricFuncCircuit n f).size ≤ 44 * (n + 1) ^ 3 := by
  have hF : (symFanX n).size = n := by
    rw [symFanX, LayeredCircuit.size_parallelCopies, List.length_map, List.length_finRange,
      LayeredCircuit.size_singleGate, mul_one]
  have hE : (symEqBlocks n f).size ≤ (n + 1) * (20 * (n + 1) ^ 2) := by
    rw [symEqBlocks, LayeredCircuit.size_parallelList, List.map_map]
    have hle : ∀ a ∈ List.finRange (n + 1),
        ((if f a.1 then exactWeightEqCircuit n a.1 else LayeredCircuit.empty _).mapWires
          (symEqBlockEmb n a)).size ≤ 20 * (n + 1) ^ 2 := fun a _ => by
      rw [LayeredCircuit.size_mapWires]
      split_ifs
      · exact size_exactWeightEqCircuit_le n a.1
      · simp
    calc
      ((List.finRange (n + 1)).map _).sum ≤
          ((List.finRange (n + 1)).map (fun _ => 20 * (n + 1) ^ 2)).sum :=
        List.sum_le_sum hle
      _ = (n + 1) * (20 * (n + 1) ^ 2) := by
        rw [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  simp only [symmetricFuncCircuit, LayeredCircuit.size_seq, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, LayeredCircuit.size_append,
    LayeredCircuit.size_mapWires, size_parityCircuit, LayeredCircuit.size_dagger, hF]
  nlinarith

theorem isOver_symmetricFuncCircuit (n : ℕ) (f : ℕ → Bool) :
    (symmetricFuncCircuit n f).IsOver qncWfGates := by
  have hF : (symFanX n).IsOver qncWfGates :=
    LayeredCircuit.isOver_parallelCopies
      (LayeredCircuit.isOver_singleGate (fanoutGate_mem_qncWfGates _)) _ _
  have hE : (symEqBlocks n f).IsOver qncWfGates :=
    LayeredCircuit.isOver_parallelList _ _ _ fun p hp => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
      refine LayeredCircuit.isOver_mapWires _ ?_
      split_ifs
      · exact isOver_exactWeightEqCircuit n a.1
      · exact LayeredCircuit.isOver_empty _ _
  have hprep : ((symFanX n).append (symEqBlocks n f)).IsOver qncWfGates :=
    LayeredCircuit.isOver_append hF hE
  refine LayeredCircuit.isOver_seq fun E hE' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE'
  rcases hE' with rfl | rfl | rfl
  · exact hprep
  · exact LayeredCircuit.isOver_mapWires _ (isOver_parityCircuit _)
  · exact LayeredCircuit.isOver_dagger starClosed_qncWfGates hprep

theorem exactImplements_symmetricFuncCircuit (n : ℕ) (f : ℕ → Bool) :
    ExactImplements (boolFuncGateLeft (fun x : Fin n → Bool => f (hammingWeight x)))
      (symmetricFuncCircuit n f) := by
  classical
  rw [exactImplements_iff]
  intro ψ
  rw [← sum_smul_ket ψ, embedZero_eq_embedState, embedZero_eq_embedState]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun w _ => congrArg (ψ.ofLp w • ·) ?_
  rw [← embedZero_eq_embedState, ← embedZero_eq_embedState, ← consBit_zero_tailBits w,
    eval_boolFuncGateLeft_ket, embedZero_ket, embedZero_ket]
  set b := w 0
  set x := tailBits w
  let N := (n + 1) + symAnc n
  let s0 (c : Bool) : Fin N → Bool := inputPad (n + 1) (symAnc n) (consBit c x)
  let s1 (c : Bool) : Fin N → Bool := fun q =>
    if hq : ∃ (i : Fin n) (a : Fin (n + 1)), symXCEmb n i a = q then x hq.choose else s0 c q
  let s2 (c : Bool) : Fin N → Bool := fun q =>
    if hq : ∃ a : Fin (n + 1), symEEmb n a = q then
      f hq.choose.1 && decide (hammingWeight x = hq.choose.1)
    else s1 c q
  have hs0_x (c : Bool) (i : Fin n) : s0 c (symXEmb n i) = x i := by
    dsimp only [s0]
    rw [inputPad_apply, symXEmb_val, dite_eq_left (by omega : i.1 + 1 < n + 1)]
    have hs : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)) = i.succ := Fin.ext rfl
    rw [hs, consBit_apply, Fin.cons_succ]
  have hs0_e (c : Bool) (a : Fin (n + 1)) : s0 c (symEEmb n a) = false := by
    simp [s0, inputPad_apply, symEEmb_val, show ¬(n + 1 + a.1 < n + 1) by omega]
  have hs0_xc (c : Bool) (i : Fin n) (a : Fin (n + 1)) : s0 c (symXCEmb n i a) = false := by
    simp [s0, inputPad_apply, symXCEmb_val,
      show ¬(n + 1 + (n + 1) + i.1 * (n + 1) + a.1 < n + 1) by omega]
  have hs0_anc (c : Bool) (a : Fin (n + 1)) (j : Fin (eqAnc n)) :
      s0 c (symEqAncEmb n a j) = false := by
    simp [s0, inputPad_apply, symEqAncEmb_val,
      show ¬(n + 1 + (n + 1) + n * (n + 1) + a.1 * eqAnc n + j.1 < n + 1) by omega]
  -- Step 1: `symFanX n` maps `ket (s0 c)` to `ket (s1 c)`.
  have hfan (c : Bool) : (symFanX n).eval (ket (s0 c)) = ket (s1 c) := by
    rw [symFanX, LayeredCircuit.eval_parallelCopies_eq_seq]
    have hstep : ∀ (ls : List (Fin n)) (hnd : ls.Nodup) (u : Fin N → Bool),
        (∀ i : Fin n, u (symXEmb n i) = x i) →
        (∀ i ∈ ls, ∀ a : Fin (n + 1), u (symXCEmb n i a) = false) →
        (LayeredCircuit.seq (ls.map fun i =>
          (LayeredCircuit.singleGate ⟨(n + 1) + 1, fanoutGate (n + 1),
            Function.Embedding.refl _⟩).mapWires (symFanXEmb n i))).eval (ket u) =
          ket (fun q => if hq : ∃ i ∈ ls, ∃ a : Fin (n + 1), symXCEmb n i a = q then
            x hq.choose else u q) := by
      intro ls
      induction ls with
      | nil => intro _ u _ _; simp
      | cons i rest ih =>
        intro hnd u hux huxc
        obtain ⟨hinot, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, LayeredCircuit.eval_seq_cons]
        have hu_emb : ket u = embedState (symFanXEmb n i) u
            (ket (consBit (x i) (fun _ : Fin (n + 1) => false))) := by
          rw [embedState_ket]; congr 1; funext q
          by_cases hq : ∃ k, symFanXEmb n i k = q
          · obtain ⟨k, rfl⟩ := hq; rw [glue_apply_emb, symFanXEmb_apply]
            by_cases hk0 : k.1 = 0
            · rw [dite_eq_left hk0, show k = 0 from Fin.ext hk0, consBit_zero, hux]
            · rw [dite_eq_right hk0]
              have hs : k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
              rw [hs, consBit_apply, Fin.cons_succ, huxc i List.mem_cons_self]
          · exact (glue_of_not _ _ _ (forall_not_of_not_exists hq)).symm
        have hfg :
            (LayeredCircuit.singleGate ⟨(n + 1) + 1, fanoutGate (n + 1),
              Function.Embedding.refl _⟩).eval
              (ket (consBit (x i) (fun _ : Fin (n + 1) => false))) =
            ket (consBit (x i) (fun _ : Fin (n + 1) => false ^^ x i)) := by
          rw [LayeredCircuit.eval_eq_unitaryEquiv]
          have hm : (LayeredCircuit.singleGate ⟨(n + 1) + 1, fanoutGate (n + 1),
              Function.Embedding.refl _⟩).matrix = fanoutGate (n + 1) := by
            apply Subtype.ext; ext y z
            rw [LayeredCircuit.matrix_singleGate, PlacedGate.matrix_apply]
            have hA : ∀ j : Fin ((n + 1) + 1),
                (¬∃ k, Function.Embedding.refl (Fin ((n + 1) + 1)) k = j) → y j = z j :=
              fun j hj => absurd ⟨j, rfl⟩ hj
            rw [ite_eq_left hA]; rfl
          rw [hm, eval_fanoutGate_ket]
        rw [hu_emb, LayeredCircuit.eval_mapWires_embedState, hfg, embedState_ket]
        set u1 : Fin N → Bool := fun q =>
          if ∃ a : Fin (n + 1), symXCEmb n i a = q then x i else u q
        have hgeq : glue (symFanXEmb n i) (consBit (x i) (fun _ => false ^^ x i)) u = u1 := by
          funext q
          by_cases hq : ∃ k, symFanXEmb n i k = q
          · obtain ⟨k, rfl⟩ := hq; rw [glue_apply_emb, symFanXEmb_apply]
            by_cases hk0 : k.1 = 0
            · rw [dite_eq_left hk0, show k = 0 from Fin.ext hk0, consBit_zero]
              have hnot : ¬∃ a : Fin (n + 1), symXCEmb n i a = symXEmb n i := by
                rintro ⟨a, h⟩; have hv :=
                  congrArg Fin.val h; rw [symXCEmb_val, symXEmb_val] at hv; omega
              dsimp only [u1]; rw [ite_eq_right hnot, hux]
            · rw [dite_eq_right hk0]
              have hs : k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
              rw [hs, consBit_apply, Fin.cons_succ, Bool.false_xor]
              dsimp only [u1]; rw [ite_eq_left ⟨⟨k.1 - 1, by omega⟩, rfl⟩]
          · rw [glue_of_not _ _ _ (forall_not_of_not_exists hq)]
            have hnot : ¬∃ a : Fin (n + 1), symXCEmb n i a = q := by
              rintro ⟨a, rfl⟩
              refine hq ⟨⟨a.1 + 1, by omega⟩, ?_⟩
              rw [symFanXEmb_apply, dite_eq_right (by simp)]
              rfl
            dsimp only [u1]; rw [ite_eq_right hnot]
        rw [hgeq]
        have hu1x (j : Fin n) : u1 (symXEmb n j) = x j := by
          have hnot : ¬∃ a : Fin (n + 1), symXCEmb n i a = symXEmb n j := by
            rintro ⟨a, h⟩; have hv :=
              congrArg Fin.val h; rw [symXCEmb_val, symXEmb_val] at hv; omega
          dsimp only [u1]; rw [ite_eq_right hnot, hux]
        have hu1xc (j : Fin n) (hj : j ∈ rest) (a : Fin (n + 1)) : u1 (symXCEmb n j a) = false := by
          have hnot : ¬∃ a' : Fin (n + 1), symXCEmb n i a' = symXCEmb n j a := by
            rintro ⟨a', h⟩; exact hinot ((symXCEmb_inj n h).1 ▸ hj)
          dsimp only [u1]; rw [ite_eq_right hnot, huxc j (List.mem_cons_of_mem _ hj) a]
        rw [ih hnd' u1 hu1x hu1xc]
        congr 1; funext q
        by_cases hqi : ∃ a : Fin (n + 1), symXCEmb n i a = q
        · have hnotR : ¬∃ j ∈ rest, ∃ a : Fin (n + 1), symXCEmb n j a = q := by
            rintro ⟨j, hj, a', ha'⟩; obtain ⟨a, ha⟩ := hqi
            exact hinot ((symXCEmb_inj n (ha.trans ha'.symm)).1 ▸ hj)
          have hexC : ∃ j ∈ i :: rest, ∃ a : Fin (n + 1), symXCEmb n j a = q :=
            ⟨i, List.mem_cons_self, hqi⟩
          have hch : hexC.choose = i := by
            obtain ⟨_, a', ha'⟩ := hexC.choose_spec; obtain ⟨a, ha⟩ := hqi
            exact (symXCEmb_inj n (ha'.trans ha.symm)).1
          rw [dite_eq_right hnotR, dite_eq_left hexC, hch]
          dsimp only [u1]; rw [ite_eq_left hqi]
        · have hiff : (∃ j ∈ rest, ∃ a : Fin (n + 1), symXCEmb n j a = q) ↔
              (∃ j ∈ i :: rest, ∃ a : Fin (n + 1), symXCEmb n j a = q) :=
            ⟨fun ⟨j, hj, h⟩ => ⟨j, List.mem_cons_of_mem _ hj, h⟩, fun ⟨j, hj, h⟩ =>
              (List.mem_cons.mp hj).elim (fun hji => absurd (hji ▸ h) hqi) fun hr => ⟨j, hr, h⟩⟩
          by_cases hR : ∃ j ∈ rest, ∃ a : Fin (n + 1), symXCEmb n j a = q
          · have hC := hiff.mp hR
            have hch : hR.choose = hC.choose := by
              obtain ⟨_, a₁, h₁⟩ := hR.choose_spec; obtain ⟨_, a₂, h₂⟩ := hC.choose_spec
              exact (symXCEmb_inj n (h₁.trans h₂.symm)).1
            rw [dite_eq_left hR, dite_eq_left hC, hch]
          · rw [dite_eq_right hR, dite_eq_right (fun h => hR (hiff.mpr h))]
            dsimp only [u1]; rw [ite_eq_right hqi]
    rw [List.map_map]
    have hmap_eq : (List.finRange n).map
        ((fun e => (LayeredCircuit.singleGate ⟨(n + 1) + 1, fanoutGate (n + 1),
          Function.Embedding.refl _⟩).mapWires e) ∘ symFanXEmb n) =
        (List.finRange n).map (fun i => (LayeredCircuit.singleGate ⟨(n + 1) + 1,
          fanoutGate (n + 1), Function.Embedding.refl _⟩).mapWires (symFanXEmb n i)) := rfl
    rw [hmap_eq, hstep (List.finRange n) (List.nodup_finRange n) (s0 c) (hs0_x c)
      (fun i _ a => hs0_xc c i a)]
    congr 1; funext q
    have hiff : (∃ i ∈ List.finRange n, ∃ a : Fin (n + 1), symXCEmb n i a = q) ↔
        (∃ (i : Fin n) (a : Fin (n + 1)), symXCEmb n i a = q) :=
      ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, List.mem_finRange i, h⟩⟩
    by_cases h1 : ∃ i ∈ List.finRange n, ∃ a : Fin (n + 1), symXCEmb n i a = q
    · have h2 := hiff.mp h1
      have hch : h1.choose = h2.choose := by
        obtain ⟨_, a₁, h₁⟩ := h1.choose_spec; obtain ⟨a₂, h₂⟩ := h2.choose_spec
        exact (symXCEmb_inj n (h₁.trans h₂.symm)).1
      dsimp only [s1]; rw [dite_eq_left h1, dite_eq_left h2, hch]
    · dsimp only [s1]; rw [dite_eq_right h1, dite_eq_right (fun h => h1 (hiff.mpr h))]
  -- Step 2: `symEqBlocks n f` maps `ket (s1 c)` to `ket (s2 c)`.
  have heq_blocks (c : Bool) : (symEqBlocks n f).eval (ket (s1 c)) = ket (s2 c) := by
    have heq_seq : (symEqBlocks n f).eval (ket (s1 c)) =
        (LayeredCircuit.seq ((List.finRange (n + 1)).map fun a =>
          (if f a.1 then exactWeightEqCircuit n a.1 else LayeredCircuit.empty _).mapWires
            (symEqBlockEmb n a))).eval (ket (s1 c)) := by
      rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.eval_eq_unitaryEquiv]
      congr 2
      rw [symEqBlocks, LayeredCircuit.matrix_parallelList, LayeredCircuit.matrix_eq,
        LayeredCircuit.toCircuit_seq, List.flatMap_map, List.flatMap_map]
    rw [heq_seq]
    have hs1_e (a : Fin (n + 1)) : s1 c (symEEmb n a) = false := by
      have hnot : ¬∃ (i : Fin n) (a' : Fin (n + 1)), symXCEmb n i a' = symEEmb n a := by
        rintro ⟨i, a', h⟩; have hv :=
          congrArg Fin.val h; rw [symXCEmb_val, symEEmb_val] at hv; omega
      dsimp only [s1]; rw [dite_eq_right hnot, hs0_e]
    have hs1_xc (i : Fin n) (a : Fin (n + 1)) : s1 c (symXCEmb n i a) = x i := by
      have hex : ∃ (i' : Fin n) (a' : Fin (n + 1)), symXCEmb n i' a' = symXCEmb n i a := ⟨i, a, rfl⟩
      have hch : hex.choose = i := by
        obtain ⟨a', ha'⟩ := hex.choose_spec; exact (symXCEmb_inj n ha').1
      dsimp only [s1]; rw [dite_eq_left hex, hch]
    have hs1_anc (a : Fin (n + 1)) (j : Fin (eqAnc n)) : s1 c (symEqAncEmb n a j) = false := by
      have hnot : ¬∃ (i : Fin n) (a' : Fin (n + 1)), symXCEmb n i a' = symEqAncEmb n a j := by
        rintro ⟨i, a', h⟩; have hv := congrArg Fin.val h; rw [symXCEmb_val, symEqAncEmb_val] at hv
        have hmul : (i.1 + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ i.isLt
        nlinarith [a'.isLt]
      dsimp only [s1]; rw [dite_eq_right hnot, hs0_anc]
    have hstep : ∀ (ls : List (Fin (n + 1))) (hnd : ls.Nodup) (u : Fin N → Bool),
        (∀ a ∈ ls, u (symEEmb n a) = false) →
        (∀ a ∈ ls, ∀ i : Fin n, u (symXCEmb n i a) = x i) →
        (∀ a ∈ ls, ∀ j : Fin (eqAnc n), u (symEqAncEmb n a j) = false) →
        (LayeredCircuit.seq (ls.map fun a =>
          (if f a.1 then exactWeightEqCircuit n a.1 else LayeredCircuit.empty _).mapWires
            (symEqBlockEmb n a))).eval (ket u) =
          ket (fun q => if hq : ∃ a ∈ ls, symEEmb n a = q then
            f hq.choose.1 && decide (hammingWeight x = hq.choose.1) else u q) := by
      intro ls
      induction ls with
      | nil => intro _ u _ _ _; simp
      | cons a rest ih =>
        intro hnd u hue huxc huanc
        obtain ⟨hanot, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, LayeredCircuit.eval_seq_cons]
        have hu_emb : ket u = embedState (symEqBlockEmb n a) u
            (ket (inputPad (n + 1) (eqAnc n) (consBit false x))) := by
          rw [embedState_ket]; congr 1; funext q
          by_cases hq : ∃ k, symEqBlockEmb n a k = q
          · obtain ⟨k, rfl⟩ := hq; rw [glue_apply_emb, symEqBlockEmb_apply]
            by_cases hk0 : k.1 = 0
            · rw [dite_eq_left hk0, inputPad_apply, dite_eq_left (by omega : k.1 < n + 1)]
              have h0 : (⟨k.1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext hk0
              rw [h0, consBit_zero, hue a List.mem_cons_self]
            · rw [dite_eq_right hk0]
              by_cases hkx : k.1 < n + 1
              · rw [dite_eq_left hkx, inputPad_apply, dite_eq_left hkx]
                have hs : (⟨k.1, hkx⟩ : Fin (n + 1)) = Fin.succ ⟨k.1 - 1, by omega⟩ :=
                  Fin.ext (by simp; omega)
                rw [hs, consBit_apply, Fin.cons_succ, huxc a List.mem_cons_self]
              · rw [dite_eq_right hkx, inputPad_apply, dite_eq_right hkx,
                  huanc a List.mem_cons_self]
          · exact (glue_of_not _ _ _ (forall_not_of_not_exists hq)).symm
        let u1 : Fin N → Bool := Function.update u (symEEmb n a)
          (f a.1 && decide (hammingWeight x = a.1))
        have hblock :
            ((if f a.1 then exactWeightEqCircuit n a.1 else LayeredCircuit.empty _).mapWires
              (symEqBlockEmb n a)).eval (ket u) = ket u1 := by
          rw [hu_emb, LayeredCircuit.eval_mapWires_embedState]
          cases hfa : f a.1
          · simp only [Bool.false_eq_true, ↓reduceIte, LayeredCircuit.eval_empty, embedState_ket]
            rw [← embedState_ket, ← hu_emb]
            congr 1; funext q
            by_cases hq : q = symEEmb n a
            · subst hq; dsimp only [u1]
              rw [Function.update_self, hue a List.mem_cons_self, hfa, Bool.false_and]
            · dsimp only [u1]; rw [Function.update_of_ne hq]
          · simp only [↓reduceIte]
            rw [← embedZero_ket]
            have hew := (exactImplements_iff.mp (exactImplements_exactWeightEqCircuit n a.1))
              (ket (consBit false x))
            rw [eval_boolFuncGateLeft_ket, Bool.false_xor] at hew
            rw [hew, embedZero_ket, embedState_ket]
            congr 1; funext q
            by_cases hq : ∃ k, symEqBlockEmb n a k = q
            · obtain ⟨k, rfl⟩ := hq; rw [glue_apply_emb, symEqBlockEmb_apply]
              by_cases hk0 : k.1 = 0
              · rw [dite_eq_left hk0, inputPad_apply, dite_eq_left (by omega : k.1 < n + 1)]
                have h0 : (⟨k.1, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext hk0
                rw [h0, consBit_zero]
                dsimp only [u1]; rw [Function.update_self, hfa, Bool.true_and]
              · rw [dite_eq_right hk0]
                by_cases hkx : k.1 < n + 1
                · rw [dite_eq_left hkx, inputPad_apply, dite_eq_left hkx]
                  have hs : (⟨k.1, hkx⟩ : Fin (n + 1)) = Fin.succ ⟨k.1 - 1, by omega⟩ :=
                    Fin.ext (by simp; omega)
                  rw [hs, consBit_apply, Fin.cons_succ]
                  have hne : symXCEmb n ⟨k.1 - 1, by omega⟩ a ≠ symEEmb n a := fun h => by
                    have hv := congrArg Fin.val h; rw [symXCEmb_val, symEEmb_val] at hv; omega
                  dsimp only [u1]; rw [Function.update_of_ne hne, huxc a List.mem_cons_self]
                · rw [dite_eq_right hkx, inputPad_apply, dite_eq_right hkx]
                  have hne : symEqAncEmb n a ⟨k.1 - (n + 1), by omega⟩ ≠ symEEmb n a := fun h => by
                    have hv := congrArg Fin.val h; rw [symEqAncEmb_val, symEEmb_val] at hv; omega
                  dsimp only [u1]; rw [Function.update_of_ne hne, huanc a List.mem_cons_self]
            · rw [glue_of_not _ _ _ (forall_not_of_not_exists hq)]
              have hne : q ≠ symEEmb n a := fun h =>
                hq ⟨0, by simp [symEqBlockEmb_apply, h]⟩
              dsimp only [u1]; rw [Function.update_of_ne hne]
        rw [hblock]
        have hu1e (b' : Fin (n + 1)) (hb' : b' ∈ rest) : u1 (symEEmb n b') = false := by
          have hne : symEEmb n b' ≠ symEEmb n a := fun h => hanot ((symEEmb n).injective h ▸ hb')
          dsimp only [u1]; rw [Function.update_of_ne hne, hue b' (List.mem_cons_of_mem _ hb')]
        have hu1xc (b' : Fin (n + 1)) (hb' : b' ∈ rest) (i : Fin n) : u1 (symXCEmb n i b') =
          x i := by
          have hne : symXCEmb n i b' ≠ symEEmb n a := fun h => by
            have hv := congrArg Fin.val h; rw [symXCEmb_val, symEEmb_val] at hv; omega
          dsimp only [u1]; rw [Function.update_of_ne hne, huxc b' (List.mem_cons_of_mem _ hb') i]
        have hu1anc (b' : Fin (n + 1)) (hb' : b' ∈ rest) (j : Fin (eqAnc n)) :
            u1 (symEqAncEmb n b' j) = false := by
          have hne : symEqAncEmb n b' j ≠ symEEmb n a := fun h => by
            have hv := congrArg Fin.val h; rw [symEqAncEmb_val, symEEmb_val] at hv; omega
          dsimp only [u1]; rw [Function.update_of_ne hne, huanc b' (List.mem_cons_of_mem _ hb') j]
        rw [ih hnd' u1 hu1e hu1xc hu1anc]
        congr 1; funext q
        by_cases hqa : q = symEEmb n a
        · subst hqa
          have hnotR : ¬∃ b' ∈ rest, symEEmb n b' = symEEmb n a := by
            rintro ⟨b', hb', h⟩; exact hanot ((symEEmb n).injective h ▸ hb')
          have hexC : ∃ b' ∈ a :: rest, symEEmb n b' = symEEmb n a := ⟨a, List.mem_cons_self, rfl⟩
          have hch : hexC.choose = a := (symEEmb n).injective hexC.choose_spec.2
          rw [dite_eq_right hnotR, dite_eq_left hexC, hch]
          dsimp only [u1]; rw [Function.update_self]
        · have hiff : (∃ b' ∈ rest, symEEmb n b' = q) ↔ (∃ b' ∈ a :: rest, symEEmb n b' = q) :=
            ⟨fun ⟨b', hb', h⟩ => ⟨b', List.mem_cons_of_mem _ hb', h⟩, fun ⟨b', hb', h⟩ =>
              (List.mem_cons.mp hb').elim (fun hba => absurd (hba ▸ h).symm hqa) fun hr => ⟨b', hr,
                h⟩⟩
          by_cases hR : ∃ b' ∈ rest, symEEmb n b' = q
          · have hC := hiff.mp hR
            have hch : hR.choose = hC.choose :=
              (symEEmb n).injective (hR.choose_spec.2.trans hC.choose_spec.2.symm)
            rw [dite_eq_left hR, dite_eq_left hC, hch]
          · rw [dite_eq_right hR, dite_eq_right (fun h => hR (hiff.mpr h))]
            dsimp only [u1]; rw [Function.update_of_ne hqa]
    rw [hstep (List.finRange (n + 1)) (List.nodup_finRange _) (s1 c)
      (fun a _ => hs1_e a) (fun a _ i => hs1_xc i a) (fun a _ j => hs1_anc a j)]
    congr 1; funext q
    have hiff : (∃ a ∈ List.finRange (n + 1), symEEmb n a = q) ↔
        (∃ a : Fin (n + 1), symEEmb n a = q) :=
      ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, List.mem_finRange a, h⟩⟩
    by_cases h1 : ∃ a ∈ List.finRange (n + 1), symEEmb n a = q
    · have h2 := hiff.mp h1
      have hch : h1.choose = h2.choose :=
        (symEEmb n).injective (h1.choose_spec.2.trans h2.choose_spec.symm)
      dsimp only [s2]; rw [dite_eq_left h1, dite_eq_left h2, hch]
    · dsimp only [s2]; rw [dite_eq_right h1, dite_eq_right (fun h => h1 (hiff.mpr h))]
  -- Step 3: `parityCircuit (n + 1)` on `(0, symEEmb)` maps `ket (s2 b)` to `ket (s2 (b ^^ f |x|))`!
  let prep := (symFanX n).append (symEqBlocks n f)
  have hprep (c : Bool) : prep.eval (ket (s0 c)) = ket (s2 c) := by
    rw [LayeredCircuit.eval_append, hfan c, heq_blocks c]
  have hpar : ((parityCircuit (n + 1)).mapWires (symParEmb n)).eval (ket (s2 b)) =
      ket (s2 (b ^^ f (hammingWeight x))) := by
    let eVec : Fin (n + 1) → Bool := fun a => f a.1 && decide (hammingWeight x = a.1)
    have hhw : decide (hammingWeight eVec % 2 = 1) = f (hammingWeight x) := by
      let a₀ : Fin (n + 1) := ⟨hammingWeight x, Nat.lt_succ_of_le (hammingWeight_le x)⟩
      cases hfx : f (hammingWeight x)
      · have hzero : eVec = fun _ => false := funext fun a => by
          by_cases ha : hammingWeight x = a.1
          · simp [eVec, ← ha, hfx]
          · simp [eVec, ha]
        rw [hzero, hammingWeight_false]; decide
      · have hfilt : (Finset.univ.filter fun a : Fin (n + 1) => eVec a = true) = {a₀} := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, eVec,
            Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨_, ha⟩; exact Fin.ext ha.symm
          · rintro rfl; exact ⟨hfx, rfl⟩
        rw [hammingWeight_eq, hfilt, Finset.card_singleton]; decide
    have hs2_0 (c : Bool) : s2 c ⟨0, by omega⟩ = c := by
      have hnotE : ¬∃ a : Fin (n + 1), symEEmb n a = ⟨0, by omega⟩ := by
        rintro ⟨a, h⟩; have hv :=
          congrArg Fin.val h; rw [symEEmb_val] at hv; dsimp only at hv; omega
      have hnotXC : ¬∃ (i : Fin n) (a : Fin (n + 1)), symXCEmb n i a = ⟨0, by omega⟩ := by
        rintro ⟨i, a, h⟩; have hv := congrArg Fin.val h; rw [symXCEmb_val] at hv
        dsimp only at hv; omega
      dsimp only [s2, s1, s0]; rw [dite_eq_right hnotE, dite_eq_right hnotXC]
      simp [inputPad_apply, consBit_zero]
    have hs2_e (c : Bool) (a : Fin (n + 1)) : s2 c (symEEmb n a) = eVec a := by
      have hex : ∃ a' : Fin (n + 1), symEEmb n a' = symEEmb n a := ⟨a, rfl⟩
      have hch : hex.choose = a := (symEEmb n).injective hex.choose_spec
      dsimp only [s2]; rw [dite_eq_left hex, hch]
    have hs2_emb : ket (s2 b) = embedState (symParEmb n) (s2 b) (ket (consBit b eVec)) := by
      rw [embedState_ket]; congr 1; funext q
      by_cases hq : ∃ k, symParEmb n k = q
      · obtain ⟨k, rfl⟩ := hq; rw [glue_apply_emb, symParEmb_apply]
        by_cases hk0 : k.1 = 0
        · rw [dite_eq_left hk0, show k = 0 from Fin.ext hk0, consBit_zero, hs2_0]
        · rw [dite_eq_right hk0, hs2_e]
          have hs : k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
          conv_rhs => rw [hs, consBit_apply, Fin.cons_succ]
      · exact (glue_of_not _ _ _ (forall_not_of_not_exists hq)).symm
    rw [hs2_emb, LayeredCircuit.eval_mapWires_embedState, eval_parityCircuit_ket, hhw,
      embedState_ket]
    congr 1; funext q
    by_cases hq : ∃ k, symParEmb n k = q
    · obtain ⟨k, rfl⟩ := hq; rw [glue_apply_emb, symParEmb_apply]
      by_cases hk0 : k.1 = 0
      · rw [dite_eq_left hk0, show k = 0 from Fin.ext hk0, consBit_zero, hs2_0]
      · rw [dite_eq_right hk0, hs2_e]
        have hs : k = Fin.succ ⟨k.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
        conv_lhs => rw [hs, consBit_apply, Fin.cons_succ]
    · rw [glue_of_not _ _ _ (forall_not_of_not_exists hq)]
      have hq0 : q ≠ ⟨0, by omega⟩ := fun h =>
        hq ⟨0, by simp [symParEmb_apply, h]⟩
      dsimp only [s2]
      by_cases hE : ∃ a : Fin (n + 1), symEEmb n a = q
      · rw [dite_eq_left hE, dite_eq_left hE]
      · rw [dite_eq_right hE, dite_eq_right hE]
        dsimp only [s1]
        by_cases hXC : ∃ (i : Fin n) (a : Fin (n + 1)), symXCEmb n i a = q
        · rw [dite_eq_left hXC, dite_eq_left hXC]
        · rw [dite_eq_right hXC, dite_eq_right hXC]
          dsimp only [s0]; simp only [inputPad_apply]
          by_cases hlt : q.1 < n + 1
          · rw [dite_eq_left hlt, dite_eq_left hlt]
            have hpos : q.1 ≠ 0 := fun h0 => hq0 (Fin.ext h0)
            have hs : (⟨q.1, hlt⟩ : Fin (n + 1)) = Fin.succ ⟨q.1 - 1, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [hs, consBit_apply, consBit_apply, Fin.cons_succ, Fin.cons_succ]
          · rw [dite_eq_right hlt, dite_eq_right hlt]
  -- Assemble `prep`, `parity`, `prep.dagger`!
  simp only [symmetricFuncCircuit, LayeredCircuit.eval_seq_cons, LayeredCircuit.eval_seq_nil]
  change prep.dagger.eval (((parityCircuit (n + 1)).mapWires (symParEmb n)).eval
    (prep.eval (ket (s0 b)))) = ket (s0 (b ^^ f (hammingWeight x)))
  rw [hprep b, hpar, ← hprep (b ^^ f (hammingWeight x)), prep.eval_dagger_eval]

/-! ### Right-Target Symmetric Functions (`boolFuncGateRight`) and Gate Simulations -/

/-- Wire rotation permutation sending `0 ↦ n` and `i + 1 ↦ i` (on `n + 1` qubits + `a` ancillas). -/
private def leftToRightPerm (n a : ℕ) : Fin ((n + 1) + a) ≃ Fin ((n + 1) + a) :=
  { toFun := fun k =>
      if hk0 : k.1 = 0 then ⟨n, by omega⟩
      else if hkn : k.1 < n + 1 then ⟨k.1 - 1, by omega⟩
      else k
    invFun := fun k =>
      if hkn : k.1 < n then ⟨k.1 + 1, by omega⟩
      else if hkeq : k.1 = n then ⟨0, by omega⟩
      else k
    left_inv := fun k => by
      dsimp only
      by_cases hk0 : k.1 = 0
      · rw [dite_eq_left hk0, dite_eq_right (by simp), dite_eq_left (by simp)]
        exact Fin.ext hk0.symm
      · rw [dite_eq_right hk0]
        by_cases hkn : k.1 < n + 1
        · rw [dite_eq_left hkn, dite_eq_left (by simp; omega)]; exact Fin.ext (by simp; omega)
        · rw [dite_eq_right hkn, dite_eq_right (by omega), dite_eq_right (by omega)]
    right_inv := fun k => by
      dsimp only
      by_cases hkn : k.1 < n
      · rw [dite_eq_left hkn, dite_eq_right (by simp), dite_eq_left (by simp; omega)]
        exact Fin.ext (by simp)
      · rw [dite_eq_right hkn]
        by_cases hkeq : k.1 = n
        · rw [dite_eq_left hkeq, dite_eq_left (by simp)]; exact Fin.ext hkeq.symm
        · rw [dite_eq_right hkeq, dite_eq_right (by omega), dite_eq_right (by omega)] }

private theorem leftToRightPerm_apply (n a : ℕ) (k : Fin ((n + 1) + a)) :
    leftToRightPerm n a k =
      if _ : k.1 = 0 then ⟨n, by omega⟩
      else if _ : k.1 < n + 1 then ⟨k.1 - 1, by omega⟩
      else k := rfl

/-- Exact depth-`≤ 27`, size-`O(n^3)` circuit over `qncWfGates` implementing
`boolFuncGateRight (fun x => f (hammingWeight x))` for any `f : ℕ → Bool`. -/
noncomputable def symmetricFuncCircuitRight (n : ℕ) (f : ℕ → Bool) :
    LayeredCircuit ((n + 1) + symAnc n) :=
  (symmetricFuncCircuit n f).mapWires (leftToRightPerm n (symAnc n)).toEmbedding

theorem depth_symmetricFuncCircuitRight_le (n : ℕ) (f : ℕ → Bool) :
    (symmetricFuncCircuitRight n f).depth ≤ 27 := by
  rw [symmetricFuncCircuitRight, LayeredCircuit.depth_mapWires]
  exact depth_symmetricFuncCircuit_le n f

theorem size_symmetricFuncCircuitRight_le (n : ℕ) (f : ℕ → Bool) :
    (symmetricFuncCircuitRight n f).size ≤ 44 * (n + 1) ^ 3 := by
  rw [symmetricFuncCircuitRight, LayeredCircuit.size_mapWires]
  exact size_symmetricFuncCircuit_le n f

theorem isOver_symmetricFuncCircuitRight (n : ℕ) (f : ℕ → Bool) :
    (symmetricFuncCircuitRight n f).IsOver qncWfGates :=
  LayeredCircuit.isOver_mapWires _ (isOver_symmetricFuncCircuit n f)

theorem exactImplements_symmetricFuncCircuitRight (n : ℕ) (f : ℕ → Bool) :
    ExactImplements (boolFuncGateRight (fun x : Fin n → Bool => f (hammingWeight x)))
      (symmetricFuncCircuitRight n f) := by
  rw [exactImplements_iff]
  intro ψ
  rw [← sum_smul_ket ψ, embedZero_eq_embedState, embedZero_eq_embedState]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun w _ => congrArg (ψ.ofLp w • ·) ?_
  rw [← embedZero_eq_embedState, ← embedZero_eq_embedState, ← snocBit_initBits_last w,
    eval_boolFuncGateRight_ket, embedZero_ket, embedZero_ket]
  set x := initBits w
  set b := w (Fin.last n)
  let e := (leftToRightPerm n (symAnc n)).toEmbedding
  have hpad (c : Bool) : ket (inputPad (n + 1) (symAnc n) (snocBit x c)) =
      embedState e (fun _ => false) (ket (inputPad (n + 1) (symAnc n) (consBit c x))) := by
    rw [embedState_ket]; congr 1; funext q
    have hqe : q = e ((leftToRightPerm n (symAnc n)).symm q) :=
      ((leftToRightPerm n (symAnc n)).apply_symm_apply q).symm
    conv_rhs => rw [hqe, glue_apply_emb]
    simp only [leftToRightPerm, Equiv.coe_fn_symm_mk, inputPad_apply]
    by_cases hkn : q.1 < n
    · rw [dite_eq_left hkn, dite_eq_left (by omega : q.1 < n + 1),
        dite_eq_left (by omega : q.1 + 1 < n + 1)]
      have h1 : (⟨q.1, by omega⟩ : Fin (n + 1)) = (⟨q.1, hkn⟩ : Fin n).castSucc := Fin.ext rfl
      have h2 : (⟨q.1 + 1, by omega⟩ : Fin (n + 1)) = (⟨q.1, hkn⟩ : Fin n).succ := Fin.ext rfl
      rw [h1, h2, snocBit_apply, Fin.snoc_castSucc, consBit_apply, Fin.cons_succ]
    · rw [dite_eq_right hkn]
      by_cases hkeq : q.1 = n
      · rw [dite_eq_left hkeq, dite_eq_left (by omega : q.1 < n + 1),
          dite_eq_left (by omega : 0 < n + 1)]
        have h1 : (⟨q.1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hkeq
        have h2 : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
        rw [h1, h2, snocBit_last, consBit_zero]
      · rw [dite_eq_right hkeq, dite_eq_right (by omega : ¬(q.1 < n + 1)),
          dite_eq_right (by omega : ¬(q.1 < n + 1))]
  rw [hpad b, symmetricFuncCircuitRight, LayeredCircuit.eval_mapWires_embedState, ← embedZero_ket]
  have hsym := (exactImplements_iff.mp (exactImplements_symmetricFuncCircuit n f))
    (ket (consBit b x))
  rw [eval_boolFuncGateLeft_ket] at hsym
  rw [hsym, embedZero_ket, ← hpad]

/-! ### Exact Simulations of Threshold, Toffoli, and `MOD` Gates over `qncWfGates` -/

/-- Exact depth-`≤ 27`, size-`O(n^3)` implementation of `Th_{n, k}` over `qncWfGates`. -/
theorem exact_thresholdGate_over_qncWf (n k : ℕ) :
    ∃ (a : ℕ) (C : LayeredCircuit ((n + 1) + a)),
      a ≤ 14 * (n + 1) ^ 3 ∧ C.depth ≤ 27 ∧ C.size ≤ 44 * (n + 1) ^ 3 ∧
      C.IsOver qncWfGates ∧ ExactImplements (thresholdGate n k) C := by
  refine ⟨symAnc n, symmetricFuncCircuit n (fun w => decide (k ≤ w)), symAnc_le n,
    depth_symmetricFuncCircuit_le n _, size_symmetricFuncCircuit_le n _,
    isOver_symmetricFuncCircuit n _, ?_⟩
  have hth : thresholdGate n k =
      boolFuncGateLeft (fun x : Fin n → Bool => decide (k ≤ hammingWeight x)) := by
    apply Subtype.ext; ext y w
    have hact : (unitaryEquiv (thresholdGate n k)) (ket w) =
        (unitaryEquiv (boolFuncGateLeft (fun x : Fin n → Bool =>
          decide (k ≤ hammingWeight x)))) (ket w) := by
      rw [← consBit_zero_tailBits w, eval_thresholdGate_ket, eval_boolFuncGateLeft_ket]
    have hval := congrArg (fun φ : Qubits (n + 1) => φ.ofLp y) hact
    simp only [unitaryEquiv_apply, mulVec, dotProduct] at hval
    rw [Finset.sum_eq_single w, Finset.sum_eq_single w] at hval
    · simpa [ket_apply] using hval
    · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hth]
  exact exactImplements_symmetricFuncCircuit n (fun w => decide (k ≤ w))

/-- Exact depth-`≤ 27`, size-`O(n^3)` implementation of `∧_n` over `qncWfGates`. -/
theorem exact_genToffoli_over_qncWf (n : ℕ) :
    ∃ (a : ℕ) (C : LayeredCircuit ((n + 1) + a)),
      a ≤ 14 * (n + 1) ^ 3 ∧ C.depth ≤ 27 ∧ C.size ≤ 44 * (n + 1) ^ 3 ∧
      C.IsOver qncWfGates ∧ ExactImplements (genToffoli n) C := by
  refine ⟨symAnc n, symmetricFuncCircuitRight n (fun w => decide (n ≤ w)), symAnc_le n,
    depth_symmetricFuncCircuitRight_le n _, size_symmetricFuncCircuitRight_le n _,
    isOver_symmetricFuncCircuitRight n _, ?_⟩
  have htof : genToffoli n =
      boolFuncGateRight (fun x : Fin n → Bool => decide (n ≤ hammingWeight x)) := by
    apply Subtype.ext; ext y w
    have hact : (unitaryEquiv (genToffoli n)) (ket w) =
        (unitaryEquiv (boolFuncGateRight (fun x : Fin n → Bool =>
          decide (n ≤ hammingWeight x)))) (ket w) := by
      rw [← snocBit_initBits_last w, eval_genToffoli_ket, eval_boolFuncGateRight_ket,
        threshold_top_eq_and]
    have hval := congrArg (fun φ : Qubits (n + 1) => φ.ofLp y) hact
    simp only [unitaryEquiv_apply, mulVec, dotProduct] at hval
    rw [Finset.sum_eq_single w, Finset.sum_eq_single w] at hval
    · simpa [ket_apply] using hval
    · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [htof]
  exact exactImplements_symmetricFuncCircuitRight n (fun w => decide (n ≤ w))

/-- Exact depth-`≤ 27`, size-`O(n^3)` implementation of `MOD_{n, m}` over `qncWfGates`. -/
theorem exact_modGate_over_qncWf (n m : ℕ) :
    ∃ (a : ℕ) (C : LayeredCircuit ((n + 1) + a)),
      a ≤ 14 * (n + 1) ^ 3 ∧ C.depth ≤ 27 ∧ C.size ≤ 44 * (n + 1) ^ 3 ∧
      C.IsOver qncWfGates ∧ ExactImplements (modGate n m) C := by
  refine ⟨symAnc n, symmetricFuncCircuitRight n (fun w => decide (m ∣ w)), symAnc_le n,
    depth_symmetricFuncCircuitRight_le n _, size_symmetricFuncCircuitRight_le n _,
    isOver_symmetricFuncCircuitRight n _, ?_⟩
  have hmod : modGate n m =
      boolFuncGateRight (fun x : Fin n → Bool => decide (m ∣ hammingWeight x)) := by
    apply Subtype.ext; ext y w
    have hact : (unitaryEquiv (modGate n m)) (ket w) =
        (unitaryEquiv (boolFuncGateRight (fun x : Fin n → Bool =>
          decide (m ∣ hammingWeight x)))) (ket w) := by
      rw [← snocBit_initBits_last w, eval_modGate_ket, eval_boolFuncGateRight_ket]
    have hval := congrArg (fun φ : Qubits (n + 1) => φ.ofLp y) hact
    simp only [unitaryEquiv_apply, mulVec, dotProduct] at hval
    rw [Finset.sum_eq_single w, Finset.sum_eq_single w] at hval
    · simpa [ket_apply] using hval
    · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz; rw [ket_apply, ite_eq_right hz, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hmod]
  exact exactImplements_symmetricFuncCircuitRight n (fun w => decide (m ∣ w))

/-- `qncWfGates` supports exact `Th_{9, 5}` (9-bit majority) for error amplification. -/
theorem hasMaj9_qncWfGates : HasMaj9 qncWfGates := by
  obtain ⟨a, C, _, _, _, hB, hEx⟩ := exact_thresholdGate_over_qncWf 9 5
  exact hasMaj9_iff.mpr ⟨a, C, hB, hEx⟩

theorem hasCNOT_qncWfGates : HasCNOT qncWfGates :=
  hasCNOT_of_qncGates_subset qncGates_subset_qncWfGates

/-! ### Exact and Bounded-Error Complexity-Class Collapses into `QNC_{wf}` -/

private theorem exact_sim_single_in_qncWf {k : ℕ} (U : Gate k)
    (h : (⟨k, U⟩ : Σ m, Gate m) ∈ qncWfGates) :
    ∃ (a : ℕ) (C : LayeredCircuit (k + a)),
      a ≤ 14 * (k + 1) ^ 3 ∧ C.depth ≤ 27 ∧ C.size ≤ 44 * (k + 1) ^ 3 ∧
      C.IsOver qncWfGates ∧ ExactImplements U C := by
  refine ⟨0, LayeredCircuit.singleGate ⟨k, U, Function.Embedding.refl _⟩, by positivity, by simp,
    by simp; have : 1 ≤ (k + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _); omega,
    LayeredCircuit.isOver_singleGate h, exactImplements_iff.mpr fun ψ => ?_⟩
  rw [LayeredCircuit.eval_eq_unitaryEquiv]
  have hm : (LayeredCircuit.singleGate ⟨k, U, Function.Embedding.refl _⟩).matrix = U := by
    apply Subtype.ext; ext y z
    rw [LayeredCircuit.matrix_singleGate, PlacedGate.matrix_apply]
    have hA : ∀ j : Fin k, (¬∃ i : Fin k, Function.Embedding.refl (Fin k) i = j) → y j = z j :=
      fun j hj => absurd ⟨j, rfl⟩ hj
    rw [ite_eq_left hA]; rfl
  rw [hm]
  have hemb (v : Qubits k) : embedZero (a := 0) v = v := by
    ext z; rw [embedZero_apply]
    have hAz : AgreeOff (firstEmb k 0) z (fun _ => false) := fun j hj =>
      absurd (hj j) (not_not.mpr (Fin.ext (by rw [firstEmb_apply]; rfl)))
    rw [ite_eq_left hAz]
    have hcz : z ∘ firstEmb k 0 = z := funext fun j =>
      congrArg z (Fin.ext (by rw [firstEmb_apply]; rfl))
    rw [hcz]
  rw [hemb, hemb]

private theorem exactClass_subset_qncWf_of_cubic_sim {B : Set ((m : ℕ) × Gate m)}
    (hsim : ∀ {k : ℕ} (U : Gate k), (⟨k, U⟩ : Σ m, Gate m) ∈ B →
      ∃ (a : ℕ) (C : LayeredCircuit (k + a)),
        a ≤ 14 * (k + 1) ^ 3 ∧ C.depth ≤ 27 ∧ C.size ≤ 44 * (k + 1) ^ 3 ∧
        C.IsOver qncWfGates ∧ ExactImplements U C)
    (i : ℕ) : ExactClass B i ⊆ QNCwf i :=
  exactClass_subset_of_exact_gate_sim hasCNOT_qncWfGates 27
    (fun k => 44 * (k + 1) ^ 3) (fun k => 14 * (k + 1) ^ 3)
    (isPolyBounded_iff.mpr ⟨44, 3, fun _ => le_rfl⟩)
    (isPolyBounded_iff.mpr ⟨14, 3, fun _ => le_rfl⟩) hsim i

private theorem lift_cubic_sim {k : ℕ} {U : Gate k}
    (h : ∃ (a : ℕ) (C : LayeredCircuit (k + a)),
      a ≤ 14 * k ^ 3 ∧ C.depth ≤ 27 ∧ C.size ≤ 44 * k ^ 3 ∧
      C.IsOver qncWfGates ∧ ExactImplements U C) :
    ∃ (a : ℕ) (C : LayeredCircuit (k + a)),
      a ≤ 14 * (k + 1) ^ 3 ∧ C.depth ≤ 27 ∧ C.size ≤ 44 * (k + 1) ^ 3 ∧
      C.IsOver qncWfGates ∧ ExactImplements U C := by
  obtain ⟨a, C, ha, hd, hs, hB, hEx⟩ := h
  exact ⟨a, C, ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) 3)),
    hd, hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) 3)), hB, hEx⟩

/-- `QTC^i ⊆ QNC^i_{wf}` (Høyer–Špalek 2005 / Takahashi–Tani 2016, `main.tex:122, 455`). -/
theorem qtc_subset_qncWf (i : ℕ) : QTC i ⊆ QNCwf i :=
  exactClass_subset_qncWf_of_cubic_sim (fun U hU => by
    rcases hU with h1 | ⟨n, m, _, hEq⟩
    · exact exact_sim_single_in_qncWf U
        (qncGates_subset_qncWfGates (singleQubitGates_subset_qncGates h1))
    · cases hEq; exact lift_cubic_sim (exact_thresholdGate_over_qncWf n m)) i

/-- `BQTC^i ⊆ BQNC^i_{wf}` (`main.tex:401`). -/
theorem bqtc_subset_bqncWf (i : ℕ) : BQTC i ⊆ BQNCwf i := by
  refine boundedErrorClass_subset_of_approx_gate_sim hasCNOT_qncWfGates hasMaj9_qncWfGates
    27 44 3 0 14 3 0 ?_ i
  intro k U hU prec
  have hpos : (0 : ℝ) ≤ 1 / ((prec : ℝ) + 1) := by positivity
  rcases hU with h1 | ⟨n, m, _, hEq⟩
  · obtain ⟨a, C, ha, hd, hs, hB, hEx⟩ :=
      exact_sim_single_in_qncWf U (qncGates_subset_qncWfGates (singleQubitGates_subset_qncGates h1))
    exact ⟨a, C, by simpa using ha, hd, by simpa using hs, hB, hEx.toApprox hpos⟩
  · cases hEq
    obtain ⟨a, C, ha, hd, hs, hB, hEx⟩ := lift_cubic_sim (exact_thresholdGate_over_qncWf n m)
    exact ⟨a, C, by simpa using ha, hd, by simpa using hs, hB, hEx.toApprox hpos⟩

/-- `QAC^i ⊆ QNC^i_{wf}`. -/
theorem qac_subset_qncWf (i : ℕ) : QAC i ⊆ QNCwf i :=
  exactClass_subset_qncWf_of_cubic_sim (fun U hU => by
    rcases hU with h1 | ⟨n, hEq⟩
    · exact exact_sim_single_in_qncWf U
        (qncGates_subset_qncWfGates (singleQubitGates_subset_qncGates h1))
    · cases hEq; exact lift_cubic_sim (exact_genToffoli_over_qncWf n)) i

/-- `QAC^i_{wf} = QNC^i_{wf}` (`main.tex:455`). -/
theorem qacWf_eq_qncWf (i : ℕ) : QACwf i = QNCwf i :=
  Set.Subset.antisymm
    (exactClass_subset_qncWf_of_cubic_sim (fun U hU => by
      rcases hU with hwf | hqac
      · exact exact_sim_single_in_qncWf U hwf
      · rcases hqac with h1 | ⟨n, hEq⟩
        · exact exact_sim_single_in_qncWf U
            (qncGates_subset_qncWfGates (singleQubitGates_subset_qncGates h1))
        · cases hEq; exact lift_cubic_sim (exact_genToffoli_over_qncWf n)) i)
    (ExactClass.mono qncWfGates_subset_qacWfGates i)

/-- `QTC^i_{wf} = QNC^i_{wf}` (`main.tex:455`). -/
theorem qtcWf_eq_qncWf (i : ℕ) : QTCwf i = QNCwf i :=
  Set.Subset.antisymm
    (exactClass_subset_qncWf_of_cubic_sim (fun U hU => by
      rcases hU with hwf | hqtc
      · exact exact_sim_single_in_qncWf U hwf
      · rcases hqtc with h1 | ⟨n, m, _, hEq⟩
        · exact exact_sim_single_in_qncWf U
            (qncGates_subset_qncWfGates (singleQubitGates_subset_qncGates h1))
        · cases hEq; exact lift_cubic_sim (exact_thresholdGate_over_qncWf n m)) i)
    (ExactClass.mono qncWfGates_subset_qtcWfGates i)

/-- `QNC^i[m] ⊆ QNC^i_{wf}` (`main.tex:455, 542`). -/
theorem qncMod_subset_qncWf (m i : ℕ) : QNCMod m i ⊆ QNCwf i :=
  exactClass_subset_qncWf_of_cubic_sim (fun U hU => by
    rcases hU with hqnc | ⟨n, hEq⟩
    · exact exact_sim_single_in_qncWf U (qncGates_subset_qncWfGates hqnc)
    · cases hEq; exact lift_cubic_sim (exact_modGate_over_qncWf n m)) i

/-- `QAC^i[m] ⊆ QNC^i_{wf}` (`main.tex:447, 455`). -/
theorem qacMod_subset_qncWf (m i : ℕ) : QACMod m i ⊆ QNCwf i :=
  exactClass_subset_qncWf_of_cubic_sim (fun U hU => by
    rcases hU with hmod | hqac
    · rcases hmod with hqnc | ⟨n, hEq⟩
      · exact exact_sim_single_in_qncWf U (qncGates_subset_qncWfGates hqnc)
      · cases hEq; exact lift_cubic_sim (exact_modGate_over_qncWf n m)
    · rcases hqac with h1 | ⟨n, hEq⟩
      · exact exact_sim_single_in_qncWf U
          (qncGates_subset_qncWfGates (singleQubitGates_subset_qncGates h1))
      · cases hEq; exact lift_cubic_sim (exact_genToffoli_over_qncWf n)) i

end Papers.arxiv_2411_04953
