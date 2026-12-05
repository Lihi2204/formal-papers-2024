module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonjun Lee, Hyukjoon Kwon, Gil Young Cho,
   "Fast pseudothermalization", arXiv:2411.03974, https://arxiv.org/abs/2411.03974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Papers.arxiv_2411_03974.ConjunctionMGF
public import Papers.arxiv_2411_03974.ConjunctionRank
public import Papers.arxiv_2411_03974.Defs
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit Action Semantics and Statistical-Distance Coupling Engine (`arXiv:2411.03974`)

This module provides the shared unitary circuit semantics and `Cslib.Probability.CloseTo`
coupling lemmas used by both `SubsetThermalization` (Algorithms 1–4, Theorems 1–4) and
`SignThermalization` (Algorithm 5, Theorems 5–6):

* `circuit_eval_subsetPhaseState_of_perm` & `circuit_eval_subsetPhaseState_of_phase`: exact
  evolution of `subsetPhaseState` under permutation and diagonal-phase circuits.
* `rmcBlockCircuit` & `prmcBlockCircuit`: genuine `LayeredCircuit n` blocks of `placedMCX` gates
  with exact basis-state permutations, `DisjointLayer` proofs, gate counts, and CCX depths.
* `closeTo_bind_of_good_event`, `resampleRegion`, `blockUpdate_eq_resampleRegion_of_full_rank`:
  statistical-distance coupling from full-rank `\mathbb{F}_2` activation matrices to exact
  uniform resampling of target registers.
* `initialTCopyPMF`, `partialUniformPMF`, `stage2IdealPMF`, `closeTo_uniform_iid_distinct`:
  exact multi-stage distributions for Algorithms 2 and 4 and reduction from i.i.d. uniform to
  distinct `t`-tuples.
-/

public section

namespace Papers.arxiv_2411_03974

open scoped BigOperators NNReal ENNReal
open Filter Cslib.Probability

/-! ### Circuit Semantics on Subset Phase States -/

/-- A circuit permuting computational basis kets via `π` maps `subsetPhaseState S f` to
`subsetPhaseState (S.map π.toEmbedding) (f ∘ π.symm)`. -/
theorem circuit_eval_subsetPhaseState_of_perm {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (π : Equiv.Perm (Fin n → Bool))
    (hC : ∀ x : Fin n → Bool, C.eval (Cslib.Quantum.ket x) = Cslib.Quantum.ket (π x))
    (S : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Bool) :
    C.eval (subsetPhaseState S f) =
      subsetPhaseState (S.map π.toEmbedding) (fun y => f (π.symm y)) := by
  rw [subsetPhaseState_eq_sum_ket, subsetPhaseState_eq_sum_ket, Finset.card_map, map_smul,
    map_sum]
  congr 1
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, hC x, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]

/-- A diagonal phase circuit multiplying `|x⟩` by `(-1)^{φ x}` maps `subsetPhaseState S f` to
`subsetPhaseState S (fun x => f x ^^ φ x)`. -/
theorem circuit_eval_subsetPhaseState_of_phase {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (φ : (Fin n → Bool) → Bool)
    (hC : ∀ x : Fin n → Bool,
      C.eval (Cslib.Quantum.ket x) = boolSign (φ x) • Cslib.Quantum.ket x)
    (S : Finset (Fin n → Bool)) (f : (Fin n → Bool) → Bool) :
    C.eval (subsetPhaseState S f) = subsetPhaseState S (fun x => f x ^^ φ x) := by
  rw [subsetPhaseState_eq_sum_ket, subsetPhaseState_eq_sum_ket, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, hC x, smul_smul, boolSign_xor, mul_comm]

/-! ### Control Embeddings, Index Embeddings, and Disjoint-Region Bit-Flip Circuits -/

/-- Lift a control condition on `s` qubits into an `n`-qubit register along `e : Fin s ↪ Fin n`. -/
def ControlCond.mapEmb {n s m : ℕ} (e : Fin s ↪ Fin n) (c : ControlCond s m) : ControlCond n m :=
  ⟨c.wires.trans e, c.pat⟩

@[simp] theorem ControlCond.matches_mapEmb {n s m : ℕ} (e : Fin s ↪ Fin n) (c : ControlCond s m)
    (x : Fin n → Bool) :
    (c.mapEmb e).matches x = c.matches (x ∘ e) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ControlCond.matches_eq_true_iff, ControlCond.mapEmb, Function.Embedding.trans_apply,
    Function.comp_apply]

/-- Wrap a single placed gate into a depth-1 parallel layer. -/
def DisjointLayer.singleton {n : ℕ} (g : Cslib.Quantum.PlacedGate n) : DisjointLayer n :=
  ⟨[g], List.pairwise_singleton _ _⟩

/-- Parity (XOR sum over `Fin M`) of a Boolean family. -/
def xorSum {M : ℕ} (f : Fin M → Bool) : Bool :=
  zmod2ToBool (∑ q : Fin M, boolToZMod2 (f q))

@[simp] theorem boolToZMod2_xorSum {M : ℕ} (f : Fin M → Bool) :
    boolToZMod2 (xorSum f) = ∑ q : Fin M, boolToZMod2 (f q) := by
  simp [xorSum]

/-- Standard embedding of the prefix `[0, k)` into `Fin n`. -/
def prefixEmb {n k : ℕ} (hk : k ≤ n) : Fin k ↪ Fin n :=
  Fin.castLEEmb hk

/-- Standard embedding of the contiguous interval `[a, a + d)` into `Fin n`. -/
def intervalEmb {n : ℕ} (a d : ℕ) (h : a + d ≤ n) : Fin d ↪ Fin n where
  toFun j := ⟨a + j.val, by omega⟩
  inj' j₁ j₂ heq := Fin.ext (by
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega)

@[simp] theorem prefixEmb_apply {n k : ℕ} (hk : k ≤ n) (i : Fin k) :
    (prefixEmb hk i).val = i.val := by
  rfl

@[simp] theorem intervalEmb_apply {n : ℕ} (a d : ℕ) (h : a + d ≤ n) (j : Fin d) :
    (intervalEmb a d h j).val = a + j.val := by
  rfl

/-- General disjoint-region basis-string update: leaves all wires outside `range tgt` fixed and
XORs wire `tgt j` by `parity_{q : Fin M} (act j q matches (x ∘ ctrl) ∧ Ts q j)`. -/
noncomputable def blockUpdateFun {n s d m M : ℕ} (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n)
    (act : Fin d → Fin M → ControlCond s m) (Ts : Fin M → Fin d → Bool)
    (x : Fin n → Bool) : Fin n → Bool :=
  fun w =>
    if h : ∃ j : Fin d, tgt j = w then
      x w ^^ xorSum (fun q => (act h.choose q).matches (x ∘ ctrl) && Ts q h.choose)
    else x w

/-- `blockUpdateFun` preserves `x ∘ ctrl` whenever `ctrl` and `tgt` are disjoint. -/
theorem blockUpdateFun_comp_ctrl {n s d m M : ℕ} (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n)
    (hdisj : ∀ a b, ctrl a ≠ tgt b) (act : Fin d → Fin M → ControlCond s m)
    (Ts : Fin M → Fin d → Bool) (x : Fin n → Bool) :
    blockUpdateFun ctrl tgt act Ts x ∘ ctrl = x ∘ ctrl := by
  funext a
  have hnot : ¬∃ j : Fin d, tgt j = ctrl a := fun ⟨j, hj⟩ => hdisj a j hj.symm
  simp [blockUpdateFun, hnot]

/-- `blockUpdateFun` is an involution (hence a bijection `Equiv.Perm`) whenever `ctrl` and `tgt`
are disjoint. -/
noncomputable def blockUpdatePerm {n s d m M : ℕ} (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n)
    (hdisj : ∀ a b, ctrl a ≠ tgt b) (act : Fin d → Fin M → ControlCond s m)
    (Ts : Fin M → Fin d → Bool) : Equiv.Perm (Fin n → Bool) where
  toFun := blockUpdateFun ctrl tgt act Ts
  invFun := blockUpdateFun ctrl tgt act Ts
  left_inv x := by
    funext w
    rw [blockUpdateFun, blockUpdateFun_comp_ctrl ctrl tgt hdisj]
    by_cases h : ∃ j : Fin d, tgt j = w
    · simp only [h, ↓reduceDIte, blockUpdateFun, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · simp only [h, ↓reduceDIte, blockUpdateFun]
  right_inv x := by
    funext w
    rw [blockUpdateFun, blockUpdateFun_comp_ctrl ctrl tgt hdisj]
    by_cases h : ∃ j : Fin d, tgt j = w
    · simp only [h, ↓reduceDIte, blockUpdateFun, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · simp only [h, ↓reduceDIte, blockUpdateFun]

@[simp] theorem blockUpdatePerm_apply_tgt {n s d m M : ℕ} (ctrl : Fin s ↪ Fin n)
    (tgt : Fin d ↪ Fin n) (hdisj : ∀ a b, ctrl a ≠ tgt b)
    (act : Fin d → Fin M → ControlCond s m) (Ts : Fin M → Fin d → Bool)
    (x : Fin n → Bool) (j : Fin d) :
    blockUpdatePerm ctrl tgt hdisj act Ts x (tgt j) =
      (x (tgt j) ^^ xorSum (fun q => (act j q).matches (x ∘ ctrl) && Ts q j)) := by
  change blockUpdateFun ctrl tgt act Ts x (tgt j) = _
  have hex : ∃ j' : Fin d, tgt j' = tgt j := ⟨j, rfl⟩
  simp only [blockUpdateFun, hex, ↓reduceDIte]
  have hch : hex.choose = j := tgt.injective hex.choose_spec
  rw [hch]

@[simp] theorem blockUpdatePerm_apply_other {n s d m M : ℕ} (ctrl : Fin s ↪ Fin n)
    (tgt : Fin d ↪ Fin n) (hdisj : ∀ a b, ctrl a ≠ tgt b)
    (act : Fin d → Fin M → ControlCond s m) (Ts : Fin M → Fin d → Bool)
    (x : Fin n → Bool) {w : Fin n} (hw : ∀ j : Fin d, tgt j ≠ w) :
    blockUpdatePerm ctrl tgt hdisj act Ts x w = x w := by
  change blockUpdateFun ctrl tgt act Ts x w = x w
  have hnot : ¬∃ j : Fin d, tgt j = w := fun ⟨j, hj⟩ => hw j hj
  simp [blockUpdateFun, hnot]

/-- Placed `m`-MCX gate for a `(cond, target_idx)` pair on disjoint `ctrl` and `tgt`. -/
private noncomputable def placedMCXOfPair {n s d m : ℕ} (ctrl : Fin s ↪ Fin n)
    (tgt : Fin d ↪ Fin n) (hdisj : ∀ a b, ctrl a ≠ tgt b)
    (p : ControlCond s m × Fin d) : Cslib.Quantum.PlacedGate n :=
  placedMCX (p.1.mapEmb ctrl) (tgt p.2)
    (show ∀ i : Fin m, (p.1.mapEmb ctrl).wires i ≠ tgt p.2 from fun i => hdisj (p.1.wires i) p.2)

private theorem placedMCXOfPair_arity {n s d m : ℕ} (ctrl : Fin s ↪ Fin n)
    (tgt : Fin d ↪ Fin n) (hdisj : ∀ a b, ctrl a ≠ tgt b)
    (p : ControlCond s m × Fin d) :
    (placedMCXOfPair ctrl tgt hdisj p).arity = m + 1 := by
  exact placedMCX_arity (p.1.mapEmb ctrl) (tgt p.2) _

private theorem placedMCXOfPair_eval_ket {n s d m : ℕ} (ctrl : Fin s ↪ Fin n)
    (tgt : Fin d ↪ Fin n) (hdisj : ∀ a b, ctrl a ≠ tgt b)
    (p : ControlCond s m × Fin d) (x : Fin n → Bool) :
    (placedMCXOfPair ctrl tgt hdisj p).eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x (tgt p.2) (x (tgt p.2) ^^ p.1.matches (x ∘ ctrl))) := by
  rw [placedMCXOfPair, placedMCX_eval_ket, ControlCond.matches_mapEmb]

private theorem eval_placedMCXOfPair_list_ket {n s d m : ℕ} (ctrl : Fin s ↪ Fin n)
    (tgt : Fin d ↪ Fin n) (hdisj : ∀ a b, ctrl a ≠ tgt b)
    (gs : List (ControlCond s m × Fin d)) (x : Fin n → Bool) :
    Cslib.Quantum.Circuit.eval (gs.map (placedMCXOfPair ctrl tgt hdisj)) (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (fun q => x q ^^
        zmod2ToBool (gs.map fun p =>
          if tgt p.2 = q ∧ p.1.matches (x ∘ ctrl) then (1 : ZMod 2) else 0).sum) := by
  induction gs generalizing x with
  | nil =>
    rw [List.map_nil, Cslib.Quantum.Circuit.eval_nil]
    congr 1
    funext q
    simp only [List.map_nil, List.sum_nil, zmod2ToBool_zero, Bool.xor_false]
  | cons p gs ih =>
    rcases p with ⟨c, j⟩
    rw [List.map_cons, Cslib.Quantum.Circuit.eval_cons, placedMCXOfPair_eval_ket]
    let x' : Fin n → Bool := Function.update x (tgt j) (x (tgt j) ^^ c.matches (x ∘ ctrl))
    have hx'_ctrl : x' ∘ ctrl = x ∘ ctrl := by
      funext a
      exact Function.update_of_ne (hdisj a j) _ _
    rw [ih x']
    congr 1
    funext q
    rw [hx'_ctrl, List.map_cons, List.sum_cons, zmod2ToBool_add]
    by_cases hq : tgt j = q
    · subst hq
      have hbit : zmod2ToBool (if True ∧ c.matches (x ∘ ctrl) = true then (1 : ZMod 2)
          else 0) = c.matches (x ∘ ctrl) := by
        cases c.matches (x ∘ ctrl) <;> simp
      simp only [x', Function.update_self, Bool.xor_assoc, hbit]
    · simp only [x', Function.update_of_ne (Ne.symm hq), hq, false_and, ↓reduceIte,
        zmod2ToBool_zero, Bool.false_xor]

private def roundGatePairs {s d m : ℕ} (act_r : Fin d → ControlCond s m)
    (T_r : Fin d → Bool) : List (ControlCond s m × Fin d) :=
  (List.finRange d).filterMap fun j => if T_r j then some (act_r j, j) else none

private def blockGatePairs {s d m M : ℕ} (act : Fin d → Fin M → ControlCond s m)
    (Ts : Fin M → Fin d → Bool) : List (ControlCond s m × Fin d) :=
  (List.finRange M).flatMap fun q => roundGatePairs (fun j => act j q) (Ts q)

private theorem list_sum_roundGatePairs {n s d m : ℕ} (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n)
    (act_r : Fin d → ControlCond s m) (T_r : Fin d → Bool) (x : Fin n → Bool) (w : Fin n) :
    ((roundGatePairs act_r T_r).map fun p =>
      if tgt p.2 = w ∧ p.1.matches (x ∘ ctrl) then (1 : ZMod 2) else 0).sum =
      if h : ∃ j : Fin d, tgt j = w then
        boolToZMod2 ((act_r h.choose).matches (x ∘ ctrl) && T_r h.choose)
      else 0 := by
  have h1 : ∀ l : List (Fin d), l.Nodup →
      ((l.filterMap fun j => if T_r j then some (act_r j, j) else none).map fun p =>
        if tgt p.2 = w ∧ p.1.matches (x ∘ ctrl) then (1 : ZMod 2) else 0).sum =
        if h : ∃ j ∈ l, tgt j = w then
          boolToZMod2 ((act_r h.choose).matches (x ∘ ctrl) && T_r h.choose)
        else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons j₀ l ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hj0_not, hnd_l⟩
      rw [List.filterMap_cons]
      by_cases hT : T_r j₀ = true
      · simp only [hT, ↓reduceIte, List.map_cons, List.sum_cons, ih hnd_l]
        by_cases hw : tgt j₀ = w
        · have hnot_l : ¬∃ j ∈ l, tgt j = w := by
            rintro ⟨j, hj, hjeq⟩; exact hj0_not (tgt.injective (hw.trans hjeq.symm) ▸ hj)
          have hex : ∃ j ∈ j₀ :: l, tgt j = w := ⟨j₀, by simp, hw⟩
          have hch : hex.choose = j₀ := tgt.injective (hex.choose_spec.2.trans hw.symm)
          simp only [hw, true_and, hnot_l, ↓reduceDIte, add_zero, hex, hch, hT, Bool.and_true]
          cases (act_r j₀).matches (x ∘ ctrl) <;> simp
        · by_cases hex_l : ∃ j ∈ l, tgt j = w
          · have hex : ∃ j ∈ j₀ :: l, tgt j = w :=
              ⟨hex_l.choose, List.mem_cons_of_mem _ hex_l.choose_spec.1, hex_l.choose_spec.2⟩
            have hch : hex.choose = hex_l.choose :=
              tgt.injective (hex.choose_spec.2.trans hex_l.choose_spec.2.symm)
            simp only [hw, false_and, ↓reduceIte, zero_add, hex_l, hex, hch, ↓reduceDIte]
          · have hnot : ¬∃ j ∈ j₀ :: l, tgt j = w := by
              rintro ⟨j, hj, hjeq⟩
              rcases List.mem_cons.mp hj with rfl | hj'
              · exact hw hjeq
              · exact hex_l ⟨j, hj', hjeq⟩
            simp only [hw, false_and, ↓reduceIte, zero_add, hex_l, hnot, ↓reduceDIte]
      · have hTf : T_r j₀ = false := Bool.eq_false_iff.mpr hT
        simp only [hTf, Bool.false_eq_true, ↓reduceIte, ih hnd_l]
        by_cases hw : tgt j₀ = w
        · have hnot_l : ¬∃ j ∈ l, tgt j = w := by
            rintro ⟨j, hj, hjeq⟩; exact hj0_not (tgt.injective (hw.trans hjeq.symm) ▸ hj)
          have hex : ∃ j ∈ j₀ :: l, tgt j = w := ⟨j₀, by simp, hw⟩
          have hch : hex.choose = j₀ := tgt.injective (hex.choose_spec.2.trans hw.symm)
          simp only [hnot_l, ↓reduceDIte, hex, hch, hTf, Bool.and_false, boolToZMod2_false]
        · by_cases hex_l : ∃ j ∈ l, tgt j = w
          · have hex : ∃ j ∈ j₀ :: l, tgt j = w :=
              ⟨hex_l.choose, List.mem_cons_of_mem _ hex_l.choose_spec.1, hex_l.choose_spec.2⟩
            have hch : hex.choose = hex_l.choose :=
              tgt.injective (hex.choose_spec.2.trans hex_l.choose_spec.2.symm)
            simp only [hex_l, hex, hch, ↓reduceDIte]
          · have hnot : ¬∃ j ∈ j₀ :: l, tgt j = w := by
              rintro ⟨j, hj, hjeq⟩
              rcases List.mem_cons.mp hj with rfl | hj'
              · exact hw hjeq
              · exact hex_l ⟨j, hj', hjeq⟩
            simp only [hex_l, hnot, ↓reduceDIte]
  rw [roundGatePairs, h1 (List.finRange d) (List.nodup_finRange d)]
  by_cases h : ∃ j : Fin d, tgt j = w
  · have h' : ∃ j ∈ List.finRange d, tgt j = w := ⟨h.choose, List.mem_finRange _, h.choose_spec⟩
    have hch : h'.choose = h.choose := tgt.injective (h'.choose_spec.2.trans h.choose_spec.symm)
    simp only [h, h', hch, ↓reduceDIte]
  · have h' : ¬∃ j ∈ List.finRange d, tgt j = w := fun ⟨j, _, hj⟩ => h ⟨j, hj⟩
    simp only [h, h', ↓reduceDIte]

private theorem eval_blockGatePairs_ket {n s d m M : ℕ} (ctrl : Fin s ↪ Fin n)
    (tgt : Fin d ↪ Fin n) (hdisj : ∀ a b, ctrl a ≠ tgt b)
    (act : Fin d → Fin M → ControlCond s m) (Ts : Fin M → Fin d → Bool) (x : Fin n → Bool) :
    Cslib.Quantum.Circuit.eval ((blockGatePairs act Ts).map (placedMCXOfPair ctrl tgt hdisj))
        (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (blockUpdatePerm ctrl tgt hdisj act Ts x) := by
  rw [eval_placedMCXOfPair_list_ket ctrl tgt hdisj (blockGatePairs act Ts) x]
  congr 1
  funext w
  change (x w ^^ zmod2ToBool (((blockGatePairs act Ts).map fun p =>
      if tgt p.2 = w ∧ p.1.matches (x ∘ ctrl) then (1 : ZMod 2) else 0).sum)) =
    blockUpdateFun ctrl tgt act Ts x w
  have hsum_fm : ∀ (l : List (Fin M)) (f : Fin M → List (ZMod 2)),
      (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := fun l f => by
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
  rw [blockGatePairs, List.map_flatMap, hsum_fm]
  have hround : ∀ q : Fin M,
      ((roundGatePairs (fun j => act j q) (Ts q)).map fun p =>
        if tgt p.2 = w ∧ p.1.matches (x ∘ ctrl) then (1 : ZMod 2) else 0).sum =
      if h : ∃ j : Fin d, tgt j = w then
        boolToZMod2 ((act h.choose q).matches (x ∘ ctrl) && Ts q h.choose)
      else 0 := fun q => list_sum_roundGatePairs ctrl tgt (fun j => act j q) (Ts q) x w
  simp_rw [hround]
  by_cases h : ∃ j : Fin d, tgt j = w
  · simp only [h, ↓reduceDIte, blockUpdateFun, xorSum]
    congr 2
  · simp only [h, ↓reduceDIte, blockUpdateFun]
    have h0 : ((List.finRange M).map fun _ => (0 : ZMod 2)).sum = 0 := by simp
    rw [h0, zmod2ToBool_zero, Bool.xor_false]

/-- Sequential `RMC` block circuit (Algorithms 1 & 2): `M` rounds, each applying `placedMCX` gates
controlled on `cs q` to target qubits `tgt j` where `Ts q j = true`. -/
noncomputable def rmcBlockCircuit {n s d m M : ℕ} (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n)
    (hdisj : ∀ a b, ctrl a ≠ tgt b) (cs : Fin M → ControlCond s m)
    (Ts : Fin M → Fin d → Bool) : LayeredCircuit n :=
  (blockGatePairs (fun _ q => cs q) Ts).map fun p =>
    DisjointLayer.singleton (placedMCXOfPair ctrl tgt hdisj p)

theorem rmcBlockCircuit_eval_ket {n s d m M : ℕ} (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n)
    (hdisj : ∀ a b, ctrl a ≠ tgt b) (cs : Fin M → ControlCond s m)
    (Ts : Fin M → Fin d → Bool) (x : Fin n → Bool) :
    (rmcBlockCircuit ctrl tgt hdisj cs Ts).toCircuit.eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (blockUpdatePerm ctrl tgt hdisj (fun _ q => cs q) Ts x) := by
  have hfm_s : ∀ (l : List (ControlCond s m × Fin d)),
      l.flatMap (fun a => [placedMCXOfPair ctrl tgt hdisj a]) =
        l.map (placedMCXOfPair ctrl tgt hdisj) := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, ih]
  have hflat : (rmcBlockCircuit ctrl tgt hdisj cs Ts).toCircuit =
      (blockGatePairs (fun _ q => cs q) Ts).map (placedMCXOfPair ctrl tgt hdisj) := by
    rw [LayeredCircuit.toCircuit_eq_flatMap, rmcBlockCircuit, List.flatMap_map]
    exact hfm_s _
  rw [hflat]
  exact eval_blockGatePairs_ket ctrl tgt hdisj (fun _ q => cs q) Ts x

theorem rmcBlockCircuit_gateCount_le {n s d m M : ℕ} (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n)
    (hdisj : ∀ a b, ctrl a ≠ tgt b) (cs : Fin M → ControlCond s m)
    (Ts : Fin M → Fin d → Bool) :
    (rmcBlockCircuit ctrl tgt hdisj cs Ts).gateCount ≤ M * d := by
  have hlen : (rmcBlockCircuit ctrl tgt hdisj cs Ts).gateCount =
      (blockGatePairs (fun _ q => cs q) Ts).length := by
    rw [LayeredCircuit.gateCount_eq_length, LayeredCircuit.toCircuit_eq_flatMap]
    simp [rmcBlockCircuit, DisjointLayer.singleton, List.flatMap_map]
  rw [hlen, blockGatePairs, List.length_flatMap]
  have hle : ∀ q ∈ List.finRange M, (roundGatePairs (fun _ => cs q) (Ts q)).length ≤ d := by
    intro q _
    calc
      (roundGatePairs (fun _ => cs q) (Ts q)).length
        ≤ (List.finRange d).length := List.length_filterMap_le _ _
      _ = d := List.length_finRange
  calc
    ((List.finRange M).map fun q => (roundGatePairs (fun _ => cs q) (Ts q)).length).sum
      ≤ ((List.finRange M).map fun _ => d).sum := List.sum_le_sum hle
    _ = M * d := by simp [List.sum_replicate]

theorem rmcBlockCircuit_ccxGateCount_le {n s d m M : ℕ} (ctrl : Fin s ↪ Fin n)
    (tgt : Fin d ↪ Fin n) (hdisj : ∀ a b, ctrl a ≠ tgt b) (cs : Fin M → ControlCond s m)
    (Ts : Fin M → Fin d → Bool) :
    (rmcBlockCircuit ctrl tgt hdisj cs Ts).ccxGateCount ≤ M * d * max 1 (m - 1) := by
  have hfm_s : ∀ (l : List (ControlCond s m × Fin d)),
      l.flatMap (fun a => [placedMCXOfPair ctrl tgt hdisj a]) =
        l.map (placedMCXOfPair ctrl tgt hdisj) := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_cons, ih]
  have hflat : (rmcBlockCircuit ctrl tgt hdisj cs Ts).toCircuit =
      (blockGatePairs (fun _ q => cs q) Ts).map (placedMCXOfPair ctrl tgt hdisj) := by
    rw [LayeredCircuit.toCircuit_eq_flatMap, rmcBlockCircuit, List.flatMap_map]
    exact hfm_s _
  have heq : (rmcBlockCircuit ctrl tgt hdisj cs Ts).ccxGateCount =
      (rmcBlockCircuit ctrl tgt hdisj cs Ts).gateCount * max 1 (m - 1) := by
    rw [LayeredCircuit.ccxGateCount_eq_sum, LayeredCircuit.gateCount_eq_length, hflat]
    simp only [List.map_map, Function.comp_def]
    have har : ∀ x : ControlCond s m × Fin d,
        max 1 ((placedMCXOfPair ctrl tgt hdisj x).arity - 2) = max 1 (m - 1) := fun x => by
      rw [placedMCXOfPair_arity]; omega
    simp_rw [har]
    simp [List.sum_replicate]
  rw [heq]
  exact Nat.mul_le_mul_right _ (rmcBlockCircuit_gateCount_le ctrl tgt hdisj cs Ts)

/-- Single depth-1 parallel layer for Algorithms 3 & 4 (`pRMC`): applies up to `d ≤ p` disjoint
`placedMCX` gates simultaneously. -/
noncomputable def prmcRoundLayer {n s d p m : ℕ} (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n)
    (hdisj : ∀ a b, ctrl a ≠ tgt b) (hd : d ≤ p)
    (L : ParallelControlLayer s p m) (T : Fin d → Bool) : DisjointLayer n where
  gates :=
    (roundGatePairs (fun j : Fin d => L.cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩) T).map
      (placedMCXOfPair ctrl tgt hdisj)
  pairwise_disjoint := by
    have hfm : ∀ (f : Fin d → Option (Cslib.Quantum.PlacedGate n)) (l : List (Fin d)),
        (∀ a₁ a₂, a₁ ≠ a₂ → ∀ b₁ b₂, f a₁ = some b₁ → f a₂ = some b₂ →
          Disjoint (placedGateWires b₁) (placedGateWires b₂)) →
        l.Pairwise (· ≠ ·) →
        (l.filterMap f).Pairwise fun g₁ g₂ =>
          Disjoint (placedGateWires g₁) (placedGateWires g₂) := by
      intro f l hRS hP
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.pairwise_cons] at hP
        rw [List.filterMap_cons]
        cases hfa : f a with
        | none => exact ih hP.2
        | some b =>
          rw [List.pairwise_cons]
          refine ⟨fun b' hb' => ?_, ih hP.2⟩
          rcases List.mem_filterMap.mp hb' with ⟨a', ha', hfa'⟩
          exact hRS a a' (hP.1 a' ha') b b' hfa hfa'
    have hnd : (List.finRange d).Pairwise (· ≠ ·) := List.nodup_finRange d
    rw [roundGatePairs, List.map_filterMap]
    refine hfm _ (List.finRange d) (fun j₁ j₂ hj g₁ g₂ hg₁ hg₂ => ?_) hnd
    rw [Option.map_eq_some_iff] at hg₁ hg₂
    rcases hg₁ with ⟨p₁, hp₁, rfl⟩
    rcases hg₂ with ⟨p₂, hp₂, rfl⟩
    split_ifs at hp₁ with hT₁
    injection hp₁ with hp₁'
    split_ifs at hp₂ with hT₂
    injection hp₂ with hp₂'
    rw [← hp₁', ← hp₂', Finset.disjoint_left]
    intro q hq₁ hq₂
    rw [placedMCXOfPair, mem_placedGateWires_placedMCX] at hq₁ hq₂
    rcases hq₁ with ⟨i₁, hi₁⟩ | rfl
    · rcases hq₂ with ⟨i₂, hi₂⟩ | rfl
      · have hctrl : (L.cond ⟨j₁.val, lt_of_lt_of_le j₁.isLt hd⟩).wires i₁ =
            (L.cond ⟨j₂.val, lt_of_lt_of_le j₂.isLt hd⟩).wires i₂ :=
          ctrl.injective (hi₁.trans hi₂.symm)
        rw [ParallelControlLayer.cond_wires, ParallelControlLayer.cond_wires] at hctrl
        have hprod := L.wires.injective hctrl
        exact hj (Fin.ext (congrArg (Fin.val (n := p)) (Prod.mk.inj hprod).1))
      · exact hdisj _ j₂ hi₁
    · rcases hq₂ with ⟨i₂, hi₂⟩ | hEq
      · exact hdisj _ j₁ hi₂
      · exact hj (tgt.injective hEq)

/-- Parallel `pRMC` block circuit (Algorithms 3 & 4): `M` consecutive depth-1 `prmcRoundLayer`s. -/
noncomputable def prmcBlockCircuit {n s d p m M : ℕ} (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n)
    (hdisj : ∀ a b, ctrl a ≠ tgt b) (hd : d ≤ p)
    (Ls : Fin M → ParallelControlLayer s p m) (Ts : Fin M → Fin d → Bool) : LayeredCircuit n :=
  (List.finRange M).map fun r => prmcRoundLayer ctrl tgt hdisj hd (Ls r) (Ts r)

theorem prmcBlockCircuit_depth {n s d p m M : ℕ} (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n)
    (hdisj : ∀ a b, ctrl a ≠ tgt b) (hd : d ≤ p)
    (Ls : Fin M → ParallelControlLayer s p m) (Ts : Fin M → Fin d → Bool) :
    (prmcBlockCircuit ctrl tgt hdisj hd Ls Ts).depth = M := by
  rw [LayeredCircuit.depth_eq_length, prmcBlockCircuit]
  simp

theorem prmcBlockCircuit_ccxDepth_le {n s d p m M : ℕ} (ctrl : Fin s ↪ Fin n)
    (tgt : Fin d ↪ Fin n) (hdisj : ∀ a b, ctrl a ≠ tgt b) (hd : d ≤ p)
    (Ls : Fin M → ParallelControlLayer s p m) (Ts : Fin M → Fin d → Bool) :
    (prmcBlockCircuit ctrl tgt hdisj hd Ls Ts).ccxDepth ≤ M * max 1 (m - 1) := by
  have hlayer : ∀ r : Fin M,
      (((prmcRoundLayer ctrl tgt hdisj hd (Ls r) (Ts r)).gates.map
        fun g => max 1 (g.arity - 2)).foldr max 0) ≤ max 1 (m - 1) := by
    intro r
    have hfold : ∀ l : List (Cslib.Quantum.PlacedGate n),
        (∀ g ∈ l, max 1 (g.arity - 2) ≤ max 1 (m - 1)) →
        (l.map fun g => max 1 (g.arity - 2)).foldr max 0 ≤ max 1 (m - 1) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons g l ih =>
        intro hall
        simp only [List.map_cons, List.foldr_cons]
        exact max_le (hall g (by simp)) (ih fun g' hg' => hall g' (List.mem_cons_of_mem _ hg'))
    refine hfold _ fun g hg => ?_
    simp only [prmcRoundLayer, List.mem_map] at hg
    rcases hg with ⟨pair, _, rfl⟩
    rw [placedMCXOfPair_arity]; omega
  rw [LayeredCircuit.ccxDepth_eq_sum, prmcBlockCircuit, List.map_map]
  calc
    ((List.finRange M).map fun r =>
        ((prmcRoundLayer ctrl tgt hdisj hd (Ls r) (Ts r)).gates.map
          fun g => max 1 (g.arity - 2)).foldr max 0).sum
      ≤ ((List.finRange M).map fun _ => max 1 (m - 1)).sum :=
        List.sum_le_sum fun r _ => hlayer r
    _ = M * max 1 (m - 1) := by simp [List.sum_replicate]

theorem prmcBlockCircuit_eval_ket {n s d p m M : ℕ} (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n)
    (hdisj : ∀ a b, ctrl a ≠ tgt b) (hd : d ≤ p)
    (Ls : Fin M → ParallelControlLayer s p m) (Ts : Fin M → Fin d → Bool) (x : Fin n → Bool) :
    (prmcBlockCircuit ctrl tgt hdisj hd Ls Ts).toCircuit.eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (blockUpdatePerm ctrl tgt hdisj
        (fun j r => (Ls r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩) Ts x) := by
  let act : Fin d → Fin M → ControlCond s m :=
    fun j r => (Ls r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩
  have hflat : (prmcBlockCircuit ctrl tgt hdisj hd Ls Ts).toCircuit =
      (blockGatePairs act Ts).map (placedMCXOfPair ctrl tgt hdisj) := by
    rw [LayeredCircuit.toCircuit_eq_flatMap]
    simp [prmcBlockCircuit, prmcRoundLayer, blockGatePairs, List.flatMap_map, List.map_flatMap, act]
  rw [hflat]
  exact eval_blockGatePairs_ket ctrl tgt hdisj act Ts x

/-! ### Statistical-Distance Coupling Engine -/

/-- Generalized good-event coupling for `Cslib.Probability.CloseTo`: if `F a = H a` whenever
`G a` holds, then `μ.bind F` is `CloseTo (μ.bind H)` within `μ.toOuterMeasure {a | ¬G a}`. -/
theorem closeTo_bind_of_good_event {α β : Type*} (μ : PMF α) (G : α → Prop)
    (F H : α → PMF β) (hG : ∀ a, G a → F a = H a) :
    CloseTo (μ.bind F) (μ.bind H) (μ.toOuterMeasure {a | ¬G a}) := by
  intro event
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply,
    ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : G a
  · have hnot : a ∉ {a | ¬G a} := by simp [ha]
    simp [Set.indicator_of_notMem hnot, hG a ha]
  · have hmem : a ∈ {a | ¬G a} := ha
    simp only [Set.indicator_of_mem hmem]
    have hle1 : (F a).toOuterMeasure event ≤ 1 := by
      calc (F a).toOuterMeasure event
          ≤ (F a).toOuterMeasure Set.univ := (F a).toOuterMeasure.mono (Set.subset_univ _)
        _ = 1 := by rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
    exact (mul_le_of_le_one_right bot_le hle1).trans le_add_self

/-- Ideal resampling kernel on target region `tgt : Fin d ↪ Fin n`: keeps all coordinates outside
`range tgt` fixed and replaces the `d` target coordinates across all `t` copies by fresh i.i.d.
uniform bits. -/
noncomputable def resampleRegion {n d t : ℕ} (tgt : Fin d ↪ Fin n)
    (xs : Fin t → Fin n → Bool) : PMF (Fin t → Fin n → Bool) :=
  (PMF.uniformOfFintype (Fin t → Fin d → Bool)).map fun ys i w =>
    if h : ∃ j : Fin d, tgt j = w then ys i h.choose else xs i w

/-- **Core Linear-Algebraic Resampling Theorem**: whenever every target coordinate `j : Fin d` has
a full-row-rank `t × M` binary activation matrix `activationMatrix (xs ∘ ctrl) (act j)`, applying
`blockUpdatePerm` with uniformly random target masks `Ts : Fin M → Fin d → Bool` produces the exact
`resampleRegion tgt xs` distribution. -/
theorem blockUpdate_eq_resampleRegion_of_full_rank {n s d m t M : ℕ} (ctrl : Fin s ↪ Fin n)
    (tgt : Fin d ↪ Fin n) (hdisj : ∀ a b, ctrl a ≠ tgt b)
    (act : Fin d → Fin M → ControlCond s m) (xs : Fin t → Fin n → Bool)
    (hrank : ∀ j : Fin d, (activationMatrix (fun i => xs i ∘ ctrl) (act j)).rank = t) :
    (PMF.uniformOfFintype (Fin M → Fin d → Bool)).map
      (fun Ts i => blockUpdatePerm ctrl tgt hdisj act Ts (xs i)) =
      resampleRegion tgt xs := by
  let eIn : (Fin M → Fin d → Bool) ≃ (Fin d → Fin M → ZMod 2) :=
    { toFun := fun Ts j q => boolToZMod2 (Ts q j)
      invFun := fun cols q j => zmod2ToBool (cols j q)
      left_inv := fun Ts => by funext q j; simp
      right_inv := fun cols => by funext j q; simp }
  let eOut : (Fin d → Fin t → ZMod 2) ≃ (Fin t → Fin d → Bool) :=
    { toFun := fun cols i j => zmod2ToBool (cols j i)
      invFun := fun ys j i => boolToZMod2 (ys i j)
      left_inv := fun cols => by funext j i; simp
      right_inv := fun ys => by funext i j; simp }
  let gCols : (Fin d → Fin M → ZMod 2) → (Fin d → Fin t → ZMod 2) :=
    fun cols j => (fun i => boolToZMod2 (xs i (tgt j))) +
      (activationMatrix (fun i => xs i ∘ ctrl) (act j)).mulVec (cols j)
  let combine : (Fin t → Fin d → Bool) → (Fin t → Fin n → Bool) :=
    fun ys i w => if h : ∃ j : Fin d, tgt j = w then ys i h.choose else xs i w
  have hcomp : (fun Ts : Fin M → Fin d → Bool => fun i =>
        blockUpdatePerm ctrl tgt hdisj act Ts (xs i)) =
      combine ∘ (eOut ∘ (gCols ∘ eIn)) := by
    funext Ts i w
    change blockUpdatePerm ctrl tgt hdisj act Ts (xs i) w = combine (eOut (gCols (eIn Ts))) i w
    by_cases h : ∃ j : Fin d, tgt j = w
    · have hj : tgt h.choose = w := h.choose_spec
      rw [← hj, blockUpdatePerm_apply_tgt]
      have h' : ∃ j : Fin d, tgt j = tgt h.choose := ⟨h.choose, rfl⟩
      have hch' : h'.choose = h.choose := tgt.injective h'.choose_spec
      simp only [combine, h', ↓reduceDIte, hch', eOut, gCols, eIn, Equiv.coe_fn_mk, Pi.add_apply,
        Matrix.mulVec, dotProduct, activationMatrix_apply, zmod2ToBool_add,
        zmod2ToBool_boolToZMod2, xorSum]
      congr 2
      refine Finset.sum_congr rfl fun q _ => ?_
      cases h1 : (act h.choose q).matches (xs i ∘ ctrl) <;> cases h2 : Ts q h.choose <;> simp
    · have hnot : ∀ j : Fin d, tgt j ≠ w := fun j hj => h ⟨j, hj⟩
      rw [blockUpdatePerm_apply_other ctrl tgt hdisj act Ts (xs i) hnot]
      simp [combine, h]
  rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv eIn,
    ← Cslib.Probability.PMF.pi_uniformOfFintype]
  have hpi_map : (Cslib.Probability.PMF.pi fun _ : Fin d =>
        PMF.uniformOfFintype (Fin M → ZMod 2)).map gCols =
      Cslib.Probability.PMF.pi fun j : Fin d =>
        (PMF.uniformOfFintype (Fin M → ZMod 2)).map fun col =>
          (fun i => boolToZMod2 (xs i (tgt j))) +
            (activationMatrix (fun i => xs i ∘ ctrl) (act j)).mulVec col := by
    exact (Cslib.Probability.PMF.pi_map
      (fun _ : Fin d => PMF.uniformOfFintype (Fin M → ZMod 2))
      (fun j col => (fun i => boolToZMod2 (xs i (tgt j))) +
        (activationMatrix (fun i => xs i ∘ ctrl) (act j)).mulVec col)).symm
  rw [hpi_map]
  have hcol : (fun j : Fin d =>
      (PMF.uniformOfFintype (Fin M → ZMod 2)).map (fun col =>
        (fun i => boolToZMod2 (xs i (tgt j))) +
          (activationMatrix (fun i => xs i ∘ ctrl) (act j)).mulVec col)) =
      fun _ => PMF.uniformOfFintype (Fin t → ZMod 2) :=
    funext fun j => uniform_mulVec_of_rank_eq (hrank j) _
  rw [hcol, Cslib.Probability.PMF.pi_uniformOfFintype,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv eOut]
  rfl

/-- Applying `rmcBlockCircuit` with random `(cs, Ts)` is `CloseTo` resampling `tgt` within the
expected rank-failure probability on the control marginal `μ_in ∘ ctrl`. -/
theorem rmcBlock_closeTo_resampleRegion {n s d m t M : ℕ} (hm : m ≤ s)
    (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n) (hdisj : ∀ a b, ctrl a ≠ tgt b)
    (μ_in : PMF (Fin t → Fin n → Bool)) :
    CloseTo
      (μ_in.bind fun xs => (rmcControlsPMF hm M).bind fun cs =>
        (PMF.uniformOfFintype (Fin M → Fin d → Bool)).map fun Ts i =>
          blockUpdatePerm ctrl tgt hdisj (fun _ q => cs q) Ts (xs i))
      (μ_in.bind (resampleRegion tgt))
      ((μ_in.bind fun xs => (rmcControlsPMF hm M).map fun cs => (xs, cs)).toOuterMeasure
        { p | (activationMatrix (fun i => p.1 i ∘ ctrl) p.2).rank ≠ t }) := by
  let μ_pair := μ_in.bind fun xs => (rmcControlsPMF hm M).map fun cs => (xs, cs)
  have hLHS : (μ_in.bind fun xs => (rmcControlsPMF hm M).bind fun cs =>
      (PMF.uniformOfFintype (Fin M → Fin d → Bool)).map fun Ts i =>
        blockUpdatePerm ctrl tgt hdisj (fun _ q => cs q) Ts (xs i)) =
      μ_pair.bind fun p =>
        (PMF.uniformOfFintype (Fin M → Fin d → Bool)).map fun Ts i =>
          blockUpdatePerm ctrl tgt hdisj (fun _ q => p.2 q) Ts (p.1 i) := by
    simp [μ_pair, PMF.bind_bind, Function.comp_def]
  have hRHS : μ_in.bind (resampleRegion tgt) = μ_pair.bind fun p => resampleRegion tgt p.1 := by
    simp [μ_pair, PMF.bind_bind, Function.comp_def, PMF.bind_const]
  rw [hLHS, hRHS]
  refine (closeTo_bind_of_good_event μ_pair
    (fun p => (activationMatrix (fun i => p.1 i ∘ ctrl) p.2).rank = t)
    _ _ (fun p hp => blockUpdate_eq_resampleRegion_of_full_rank ctrl tgt hdisj
      (fun _ q => p.2 q) p.1 (fun _ => hp))).mono ?_
  exact le_refl _

/-- Applying `prmcBlockCircuit` with random `(Ls, Ts)` is `CloseTo` resampling `tgt` within `d`
times the single-target `RMC` rank-failure probability on `μ_in ∘ ctrl` (by union bound over
`j : Fin d` and `prmc_marginal_eq_rmc`). -/
theorem prmcBlock_closeTo_resampleRegion {n s d p m t M : ℕ} (hpm : p * m ≤ s) (hd : d ≤ p)
    (hm : m ≤ s) (ctrl : Fin s ↪ Fin n) (tgt : Fin d ↪ Fin n) (hdisj : ∀ a b, ctrl a ≠ tgt b)
    (μ_in : PMF (Fin t → Fin n → Bool)) :
    CloseTo
      (μ_in.bind fun xs => (prmcLayersPMF hpm M).bind fun Ls =>
        (PMF.uniformOfFintype (Fin M → Fin d → Bool)).map fun Ts i =>
          blockUpdatePerm ctrl tgt hdisj
            (fun j r => (Ls r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩) Ts (xs i))
      (μ_in.bind (resampleRegion tgt))
      ((d : ℝ≥0∞) * (μ_in.bind fun xs => (rmcControlsPMF hm M).map fun cs =>
        (xs, cs)).toOuterMeasure
          { q | (activationMatrix (fun i => q.1 i ∘ ctrl) q.2).rank ≠ t }) := by
  let μ_pair := μ_in.bind fun xs => (prmcLayersPMF hpm M).map fun Ls => (xs, Ls)
  have hLHS : (μ_in.bind fun xs => (prmcLayersPMF hpm M).bind fun Ls =>
      (PMF.uniformOfFintype (Fin M → Fin d → Bool)).map fun Ts i =>
        blockUpdatePerm ctrl tgt hdisj
          (fun j r => (Ls r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩) Ts (xs i)) =
      μ_pair.bind fun q =>
        (PMF.uniformOfFintype (Fin M → Fin d → Bool)).map fun Ts i =>
          blockUpdatePerm ctrl tgt hdisj
            (fun j r => (q.2 r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩) Ts (q.1 i) := by
    simp [μ_pair, PMF.bind_bind, Function.comp_def]
  have hRHS : μ_in.bind (resampleRegion tgt) = μ_pair.bind fun q => resampleRegion tgt q.1 := by
    simp [μ_pair, PMF.bind_bind, Function.comp_def, PMF.bind_const]
  rw [hLHS, hRHS]
  refine (closeTo_bind_of_good_event μ_pair
    (fun q => ∀ j : Fin d, (activationMatrix (fun i => q.1 i ∘ ctrl)
      (fun r => (q.2 r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)).rank = t)
    _ _ (fun q hq => blockUpdate_eq_resampleRegion_of_full_rank ctrl tgt hdisj _ q.1 hq)).mono ?_
  -- Union bound over `j : Fin d` + exact marginal identity `prmc_marginal_eq_rmc`.
  have hunion : { q : (Fin t → Fin n → Bool) × (Fin M → ParallelControlLayer s p m) |
      ¬∀ j : Fin d, (activationMatrix (fun i => q.1 i ∘ ctrl)
        (fun r => (q.2 r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)).rank = t } ⊆
      ⋃ j : Fin d, { q | (activationMatrix (fun i => q.1 i ∘ ctrl)
        (fun r => (q.2 r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)).rank ≠ t } := by
    intro q hq
    simp only [Set.mem_ofPred_eq, not_forall] at hq
    rcases hq with ⟨j, hj⟩
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  have hper_j : ∀ j : Fin d,
      μ_pair.toOuterMeasure { q | (activationMatrix (fun i => q.1 i ∘ ctrl)
        (fun r => (q.2 r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)).rank ≠ t } =
      (μ_in.bind fun xs => (rmcControlsPMF hm M).map fun cs => (xs, cs)).toOuterMeasure
        { q | (activationMatrix (fun i => q.1 i ∘ ctrl) q.2).rank ≠ t } := by
    intro j
    let proj : (Fin t → Fin n → Bool) × (Fin M → ParallelControlLayer s p m) →
        (Fin t → Fin n → Bool) × (Fin M → ControlCond s m) :=
      fun q => (q.1, fun r => (q.2 r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)
    have hmap : μ_pair.map proj =
        μ_in.bind fun xs => (rmcControlsPMF hm M).map fun cs => (xs, cs) := by
      have hm_pi : (prmcLayersPMF hpm M).map
          (fun Ls r => (Ls r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩) =
          rmcControlsPMF hm M := by
        have hprmc : prmcLayersPMF hpm M =
            Cslib.Probability.PMF.pi (fun _ : Fin M => parallelLayerPMF hpm) := by
          ext Ls; rw [prmcLayersPMF_apply, Cslib.Probability.PMF.pi_apply]
        have hrmc : rmcControlsPMF hm M =
            Cslib.Probability.PMF.pi (fun _ : Fin M => controlCondPMF hm) := by
          ext cs; rw [rmcControlsPMF_apply, Cslib.Probability.PMF.pi_apply]
        rw [hprmc, hrmc]
        have hpm_map := (Cslib.Probability.PMF.pi_map (fun _ : Fin M => parallelLayerPMF hpm)
          (fun _ L => L.cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)).symm
        rw [hpm_map]
        congr 1
        funext _
        exact prmc_marginal_eq_rmc hpm ⟨j.val, lt_of_lt_of_le j.isLt hd⟩
      simp only [μ_pair, PMF.map_bind, PMF.map_comp]
      refine congrArg (PMF.bind μ_in) (funext fun xs => ?_)
      have hcomm : (proj ∘ fun Ls => (xs, Ls)) =
          (fun cs => (xs, cs)) ∘ (fun Ls r => (Ls r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩) :=
        rfl
      rw [hcomm, ← PMF.map_comp, hm_pi]
    have hpre := PMF.toOuterMeasure_map_apply proj μ_pair
      { q | (activationMatrix (fun i => q.1 i ∘ ctrl) q.2).rank ≠ t }
    rw [hmap] at hpre
    exact hpre.symm
  calc
    μ_pair.toOuterMeasure { q | ¬∀ j : Fin d, (activationMatrix (fun i => q.1 i ∘ ctrl)
        (fun r => (q.2 r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)).rank = t }
      ≤ μ_pair.toOuterMeasure (⋃ j : Fin d, { q | (activationMatrix (fun i => q.1 i ∘ ctrl)
          (fun r => (q.2 r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)).rank ≠ t }) :=
        μ_pair.toOuterMeasure.mono hunion
    _ ≤ ∑' j : Fin d, μ_pair.toOuterMeasure { q | (activationMatrix (fun i => q.1 i ∘ ctrl)
          (fun r => (q.2 r).cond ⟨j.val, lt_of_lt_of_le j.isLt hd⟩)).rank ≠ t } :=
        MeasureTheory.measure_iUnion_le _
    _ = ∑ _j : Fin d, (μ_in.bind fun xs => (rmcControlsPMF hm M).map fun cs =>
          (xs, cs)).toOuterMeasure
          { q | (activationMatrix (fun i => q.1 i ∘ ctrl) q.2).rank ≠ t } := by
        rw [tsum_fintype]; exact Finset.sum_congr rfl fun j _ => hper_j j
    _ = (d : ℝ≥0∞) * (μ_in.bind fun xs => (rmcControlsPMF hm M).map fun cs =>
          (xs, cs)).toOuterMeasure
          { q | (activationMatrix (fun i => q.1 i ∘ ctrl) q.2).rank ≠ t } := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Multi-Stage Partial Uniform Distributions & Distinct-Copy Reduction -/

/-- Nonemptiness of `Fin t ↪ (Fin k → Bool)` whenever `t ≤ 2 ^ k`. -/
theorem nonempty_emb_bitStrings {k t : ℕ} (htk : t ≤ 2 ^ k) :
    Nonempty (Fin t ↪ (Fin k → Bool)) := by
  have hle : Fintype.card (Fin t) ≤ Fintype.card (Fin k → Bool) := by
    simpa [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] using htk
  exact Function.Embedding.nonempty_of_card_le hle

/-- Embed `a : Fin k → Bool` into `initialSubset n k` by zero-padding coordinates `≥ k`. -/
def padZeros {n k : ℕ} (hk : k ≤ n) : (Fin k → Bool) ↪ (Fin n → Bool) where
  toFun a w := if h : w.val < k then a ⟨w.val, h⟩ else false
  inj' a₁ a₂ heq := by
    funext i
    have hi := congrFun heq ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
    simpa [i.isLt] using hi

@[simp] theorem padZeros_apply {n k : ℕ} (hk : k ≤ n) (a : Fin k → Bool) (w : Fin n) :
    padZeros hk a w = if h : w.val < k then a ⟨w.val, h⟩ else false := by
  rfl

/-- The initial `t`-copy distribution: `t` uniformly random distinct elements of
`initialSubset n k = {0,1}^k × {0}^{n-k}`. -/
noncomputable def initialTCopyPMF {n k t : ℕ} (hk : k ≤ n) (htk : t ≤ 2 ^ k) :
    PMF (Fin t → Fin n → Bool) :=
  (@PMF.uniformOfFintype (Fin t ↪ (Fin k → Bool)) _ (nonempty_emb_bitStrings htk)).map
    fun xs i => padZeros hk (xs i)

theorem initialTCopyPMF_eq_map {n k t : ℕ} (hk : k ≤ n) (htk : t ≤ 2 ^ k) :
    initialTCopyPMF hk htk =
      (@PMF.uniformOfFintype (Fin t ↪ (Fin k → Bool)) _ (nonempty_emb_bitStrings htk)).map
        fun xs i => padZeros hk (xs i) := by
  rfl

/-- Auxiliary map constructing `t` bit-strings with distinct prefix `[0, k)`, i.i.d. middle
`[k, s)`, and zero suffix `[s, n)`. -/
def partialUniformFun {n k s t : ℕ} (hs : k ≤ s)
    (a : Fin t ↪ (Fin k → Bool)) (b : Fin t → Fin (s - k) → Bool) :
    Fin t → Fin n → Bool :=
  fun i w =>
    if h1 : w.val < k then a i ⟨w.val, h1⟩
    else if h2 : w.val < s then b i ⟨w.val - k, by omega⟩
    else false

/-- Intermediate distribution after thermalizing `[k, s)` while `[0, k)` remains distinct uniform
and `[s, n)` remains zero. -/
noncomputable def partialUniformPMF {n k s t : ℕ} (htk : t ≤ 2 ^ k)
    (hs : k ≤ s) : PMF (Fin t → Fin n → Bool) :=
  let _ : Nonempty (Fin t ↪ (Fin k → Bool)) := nonempty_emb_bitStrings htk
  (PMF.uniformOfFintype ((Fin t ↪ (Fin k → Bool)) × (Fin t → Fin (s - k) → Bool))).map
    fun p => partialUniformFun hs p.1 p.2

theorem partialUniformPMF_k_eq_initial {n k t : ℕ} (hk : k ≤ n) (htk : t ≤ 2 ^ k) :
    partialUniformPMF (n := n) htk le_rfl = initialTCopyPMF hk htk := by
  let _ : Nonempty (Fin t ↪ (Fin k → Bool)) := nonempty_emb_bitStrings htk
  let e : ((Fin t ↪ (Fin k → Bool)) × (Fin t → Fin (k - k) → Bool)) ≃
      (Fin t ↪ (Fin k → Bool)) :=
    { toFun := Prod.fst
      invFun := fun a => (a, fun _ j => Fin.elim0 (j.cast (Nat.sub_self k)))
      left_inv := fun ⟨a, b⟩ => Prod.ext rfl (funext fun i => funext fun j =>
        (by have := j.isLt; omega : False).elim)
      right_inv := fun _ => rfl }
  have hcomp : (fun p : (Fin t ↪ (Fin k → Bool)) × (Fin t → Fin (k - k) → Bool) =>
      partialUniformFun (n := n) le_rfl p.1 p.2) =
      (fun a i => padZeros hk (a i)) ∘ e := by
    funext ⟨a, b⟩ i w
    change partialUniformFun (n := n) le_rfl a b i w =
      (if h : w.val < k then a i ⟨w.val, h⟩ else false)
    by_cases hw : w.val < k <;> simp [partialUniformFun, hw]
  rw [partialUniformPMF, hcomp, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv e]
  rfl

/-- Resampling `[s, s + d)` advances `partialUniformPMF s` to `partialUniformPMF (s + d)`. -/
theorem partialUniformPMF_bind_resampleRegion_interval {n k s d t : ℕ}
    (htk : t ≤ 2 ^ k) (hs : k ≤ s) (hsd : s + d ≤ n) :
    (partialUniformPMF (n := n) htk hs).bind (resampleRegion (intervalEmb s d hsd)) =
      partialUniformPMF (n := n) htk (by omega : k ≤ s + d) := by
  let _ : Nonempty (Fin t ↪ (Fin k → Bool)) := nonempty_emb_bitStrings htk
  let A := Fin t ↪ (Fin k → Bool)
  let B := Fin t → Fin (s - k) → Bool
  let C := Fin t → Fin d → Bool
  let D := Fin t → Fin (s + d - k) → Bool
  let eBC : (B × C) ≃ D :=
    { toFun := fun ⟨b, c⟩ i j =>
        if h : j.val < s - k then b i ⟨j.val, h⟩ else c i ⟨j.val - (s - k), by omega⟩
      invFun := fun f =>
        (fun i j => f i ⟨j.val, by omega⟩, fun i j => f i ⟨(s - k) + j.val, by omega⟩)
      left_inv := fun ⟨b, c⟩ => by
        refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_)
        · simp [j.isLt]
        · have hnot : ¬(s - k + j.val < s - k) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun f => by
        funext i j
        by_cases h : j.val < s - k
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  let eTot : ((A × B) × C) ≃ (A × D) :=
    (Equiv.prodAssoc A B C).trans (Equiv.prodCongrRight fun _ => eBC)
  have hprod : (PMF.uniformOfFintype (A × B)).bind (fun ab =>
      (PMF.uniformOfFintype C).map fun c => (ab, c)) = PMF.uniformOfFintype ((A × B) × C) := by
    ext ⟨ab, c⟩
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single ab]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single c]
      · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.mul_inv]
      · intro c' _ hc'; simp [hc'.symm]
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro ab' _ hab'
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
      · simp
      · intro c' _; simp [hab'.symm]
    · intro h; exact absurd (Finset.mem_univ ab) h
  have hLHS : (partialUniformPMF (n := n) htk hs).bind
      (resampleRegion (intervalEmb s d hsd)) =
      (PMF.uniformOfFintype ((A × B) × C)).map fun p =>
        partialUniformFun (by omega : k ≤ s + d) (eTot p).1 (eTot p).2 := by
    rw [partialUniformPMF, PMF.bind_map, ← hprod, PMF.map_bind]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (A × B))) (funext fun ⟨a, b⟩ => ?_)
    simp only [Function.comp_apply]
    rw [resampleRegion, PMF.map_comp]
    refine congrArg (PMF.map · (PMF.uniformOfFintype C)) (funext fun c => ?_)
    funext i w
    change (if h : ∃ j : Fin d, intervalEmb s d hsd j = w then c i h.choose
      else partialUniformFun hs a b i w) =
      partialUniformFun (by omega : k ≤ s + d) a (eBC (b, c)) i w
    by_cases hw1 : w.val < k
    · have hnot : ¬∃ j : Fin d, intervalEmb s d hsd j = w := by
        rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
      simp [hnot, partialUniformFun, hw1]
    · by_cases hw2 : w.val < s
      · have hnot : ¬∃ j : Fin d, intervalEmb s d hsd j = w := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
        have hw3 : w.val < s + d := by omega
        have hlt : w.val - k < s - k := by omega
        simp [hnot, partialUniformFun, hw1, hw2, hw3, eBC, hlt]
      · by_cases hw3 : w.val < s + d
        · have hex : ∃ j : Fin d, intervalEmb s d hsd j = w :=
            ⟨⟨w.val - s, by omega⟩, Fin.ext (by simp; omega)⟩
          have hch : hex.choose.val = w.val - s := by
            have := congrArg Fin.val hex.choose_spec; simp at this; omega
          have hnotlt : ¬(w.val - k < s - k) := by omega
          simp only [hex, ↓reduceDIte, partialUniformFun, hw1, hw3, eBC, hnotlt, Equiv.coe_fn_mk]
          congr 1; ext; dsimp; omega
        · have hnot : ¬∃ j : Fin d, intervalEmb s d hsd j = w := by
            rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
          simp [hnot, partialUniformFun, hw1, hw2, hw3]
  rw [hLHS]
  change ((PMF.uniformOfFintype ((A × B) × C)).map
    ((fun p : A × D => partialUniformFun (by omega : k ≤ s + d) p.1 p.2) ∘ eTot)) = _
  rw [← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv eTot, partialUniformPMF]

/-- Resampling the prefix `[0, k)` of `partialUniformPMF n` yields exact `uniformOfFintype`. -/
theorem partialUniformPMF_n_bind_resampleRegion_prefix {n k t : ℕ}
    (hk : k ≤ n) (htk : t ≤ 2 ^ k) :
    (partialUniformPMF (n := n) htk hk).bind (resampleRegion (prefixEmb hk)) =
      PMF.uniformOfFintype (Fin t → Fin n → Bool) := by
  let _ : Nonempty (Fin t ↪ (Fin k → Bool)) := nonempty_emb_bitStrings htk
  let A := Fin t ↪ (Fin k → Bool)
  let B := Fin t → Fin (n - k) → Bool
  let A' := Fin t → Fin k → Bool
  let eAB : (A' × B) ≃ (Fin t → Fin n → Bool) :=
    { toFun := fun ⟨a', b⟩ i w =>
        if h : w.val < k then a' i ⟨w.val, h⟩ else b i ⟨w.val - k, by omega⟩
      invFun := fun xs =>
        (fun i j => xs i ⟨j.val, lt_of_lt_of_le j.isLt hk⟩,
         fun i j => xs i ⟨k + j.val, by omega⟩)
      left_inv := fun ⟨a', b⟩ => by
        refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_)
        · simp [j.isLt]
        · have hnot : ¬(k + j.val < k) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun xs => by
        funext i w
        by_cases h : w.val < k
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  have hstep : ∀ (a : A) (b : B),
      resampleRegion (prefixEmb hk) (partialUniformFun hk a b) =
        (PMF.uniformOfFintype A').map fun a' => eAB (a', b) := by
    intro a b
    rw [resampleRegion]
    refine congrArg (PMF.map · (PMF.uniformOfFintype A')) (funext fun a' => ?_)
    funext i w
    by_cases hw : w.val < k
    · have hex : ∃ j : Fin k, prefixEmb hk j = w := ⟨⟨w.val, hw⟩, Fin.ext rfl⟩
      have hch : hex.choose = ⟨w.val, hw⟩ := (prefixEmb hk).injective hex.choose_spec
      simp [hex, hch, eAB, hw]
    · have hnot : ¬∃ j : Fin k, prefixEmb hk j = w := by
        rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
      simp [hnot, partialUniformFun, eAB, hw, w.isLt]
  have hprod : (PMF.uniformOfFintype (A × B)).map Prod.snd = PMF.uniformOfFintype B := by
    ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    trans (∑ _a : A, (Fintype.card (A × B) : ℝ≥0∞)⁻¹)
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b]
      · simp [PMF.uniformOfFintype_apply]
      · intro b' _ hb'; simp [hb'.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul, PMF.uniformOfFintype_apply]
  have hpair : (PMF.uniformOfFintype B).bind (fun b =>
      (PMF.uniformOfFintype A').map fun a' => (a', b)) = PMF.uniformOfFintype (A' × B) := by
    ext ⟨a', b⟩
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single b]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single a']
      · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.mul_inv, mul_comm]
      · intro a'' _ ha''; simp [ha''.symm]
      · intro h; exact absurd (Finset.mem_univ a') h
    · intro b' _ hb'
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
      · simp
      · intro a'' _; simp [hb'.symm]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [partialUniformPMF, PMF.bind_map]
  have hrew : (fun p : A × B => resampleRegion (prefixEmb hk) (partialUniformFun hk p.1 p.2)) =
      (fun b : B => (PMF.uniformOfFintype A').map fun a' => eAB (a', b)) ∘ Prod.snd := by
    funext ⟨a, b⟩; exact hstep a b
  change (PMF.uniformOfFintype (A × B)).bind
      (fun p : A × B => resampleRegion (prefixEmb hk) (partialUniformFun hk p.1 p.2)) = _
  rw [hrew, ← PMF.bind_map, hprod]
  have hmap2 : ((PMF.uniformOfFintype B).bind fun b =>
      (PMF.uniformOfFintype A').map fun a' => eAB (a', b)) =
      ((PMF.uniformOfFintype B).bind fun b =>
        (PMF.uniformOfFintype A').map fun a' => (a', b)).map eAB := by
    rw [PMF.map_bind]; simp [PMF.map_comp, Function.comp_def]
  rw [hmap2, hpair, Cslib.Probability.PMF.uniformOfFintype_map_equiv eAB]

/-- Sequential composition of `resampleRegion` on `[0, pos)` followed by `[pos, pos + d)` equals
`resampleRegion` on `[0, pos + d)`. -/
theorem resampleRegion_prefix_bind_interval {n pos d t : ℕ} (h : pos + d ≤ n)
    (xs : Fin t → Fin n → Bool) :
    (resampleRegion (prefixEmb (by omega : pos ≤ n)) xs).bind
      (resampleRegion (intervalEmb pos d h)) =
      resampleRegion (prefixEmb h) xs := by
  let A := Fin t → Fin pos → Bool
  let B := Fin t → Fin d → Bool
  let C := Fin t → Fin (pos + d) → Bool
  let eAB : (A × B) ≃ C :=
    { toFun := fun ⟨a, b⟩ i j =>
        if hlt : j.val < pos then a i ⟨j.val, hlt⟩ else b i ⟨j.val - pos, by omega⟩
      invFun := fun c =>
        (fun i j => c i ⟨j.val, by omega⟩, fun i j => c i ⟨pos + j.val, by omega⟩)
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_)
        · simp [j.isLt]
        · have hnot : ¬(pos + j.val < pos) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun c => by
        funext i j
        by_cases hlt : j.val < pos
        · simp [hlt]
        · simp only [hlt, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  have hprod : (PMF.uniformOfFintype A).bind (fun a =>
      (PMF.uniformOfFintype B).map fun b => (a, b)) = PMF.uniformOfFintype (A × B) := by
    ext ⟨a, b⟩
    rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
    · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
      · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.mul_inv]
      · intro b' _ hb'; simp [hb'.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro a' _ ha'
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
      · simp
      · intro b' _; simp [ha'.symm]
    · intro h; exact absurd (Finset.mem_univ a) h
  let f : C → (Fin t → Fin n → Bool) := fun c i w =>
    if hw : ∃ j : Fin (pos + d), prefixEmb h j = w then c i hw.choose else xs i w
  have hstep : (resampleRegion (prefixEmb (by omega : pos ≤ n)) xs).bind
      (resampleRegion (intervalEmb pos d h)) =
      (PMF.uniformOfFintype (A × B)).map (f ∘ eAB) := by
    rw [resampleRegion, PMF.bind_map, ← hprod, PMF.map_bind]
    refine congrArg (PMF.bind (PMF.uniformOfFintype A)) (funext fun a => ?_)
    simp only [Function.comp_apply]
    rw [resampleRegion, PMF.map_comp]
    refine congrArg (PMF.map · (PMF.uniformOfFintype B)) (funext fun b => ?_)
    funext i w
    change (if h2 : ∃ j : Fin d, intervalEmb pos d h j = w then b i h2.choose
      else if h1 : ∃ j : Fin pos, prefixEmb (by omega : pos ≤ n) j = w then a i h1.choose
      else xs i w) = f (eAB (a, b)) i w
    by_cases hw1 : w.val < pos
    · have hnot2 : ¬∃ j : Fin d, intervalEmb pos d h j = w := by
        rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
      have hex1 : ∃ j : Fin pos, prefixEmb (by omega : pos ≤ n) j = w :=
        ⟨⟨w.val, hw1⟩, Fin.ext rfl⟩
      have hex3 : ∃ j : Fin (pos + d), prefixEmb h j = w :=
        ⟨⟨w.val, by omega⟩, Fin.ext rfl⟩
      have hch1 : hex1.choose = ⟨w.val, hw1⟩ := (prefixEmb _).injective hex1.choose_spec
      have hch3 : hex3.choose = ⟨w.val, by omega⟩ := (prefixEmb h).injective hex3.choose_spec
      simp [hnot2, hex1, hex3, hch1, hch3, f, eAB, hw1]
    · by_cases hw2 : w.val < pos + d
      · have hex2 : ∃ j : Fin d, intervalEmb pos d h j = w :=
          ⟨⟨w.val - pos, by omega⟩, Fin.ext (by simp; omega)⟩
        have hex3 : ∃ j : Fin (pos + d), prefixEmb h j = w :=
          ⟨⟨w.val, hw2⟩, Fin.ext rfl⟩
        have hch2 : hex2.choose = ⟨w.val - pos, by omega⟩ :=
          (intervalEmb pos d h).injective (hex2.choose_spec.trans (Fin.ext (by simp; omega)))
        have hch3 : hex3.choose = ⟨w.val, hw2⟩ := (prefixEmb h).injective hex3.choose_spec
        simp [hex2, hex3, hch2, hch3, f, eAB, hw1]
      · have hnot1 : ¬∃ j : Fin pos, prefixEmb (by omega : pos ≤ n) j = w := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
        have hnot2 : ¬∃ j : Fin d, intervalEmb pos d h j = w := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
        have hnot3 : ¬∃ j : Fin (pos + d), prefixEmb h j = w := by
          rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
        simp [hnot1, hnot2, hnot3, f]
  rw [hstep, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv eAB]
  rfl

/-- Ideal Stage-2 intermediate distribution: `[0, pos)` has been resampled to i.i.d. uniform while
`[k, n)` remains i.i.d. uniform. -/
noncomputable def stage2IdealPMF {n k pos t : ℕ} (hk : k ≤ n) (htk : t ≤ 2 ^ k)
    (hpos : pos ≤ k) : PMF (Fin t → Fin n → Bool) :=
  (partialUniformPMF (n := n) htk hk).bind (resampleRegion (prefixEmb (hpos.trans hk)))

theorem stage2IdealPMF_zero {n k t : ℕ} (hk : k ≤ n) (htk : t ≤ 2 ^ k) :
    stage2IdealPMF hk htk (Nat.zero_le k) = partialUniformPMF (n := n) htk hk := by
  rw [stage2IdealPMF]
  have hid : ∀ xs : Fin t → Fin n → Bool,
      resampleRegion (prefixEmb ((Nat.zero_le k).trans hk)) xs = PMF.pure xs := fun xs => by
    rw [resampleRegion]
    have hconst' : (fun ys : Fin t → Fin 0 → Bool => fun i w =>
        if h : ∃ j : Fin 0, prefixEmb ((Nat.zero_le k).trans hk) j = w then
          ys i h.choose else xs i w) = Function.const _ xs := by
      funext ys i w
      simp only [Function.const_apply]
      exact dite_eq_right (fun h => Fin.elim0 h.choose)
    rw [hconst', PMF.map_const]
  trans (partialUniformPMF (n := n) htk hk).bind PMF.pure
  · exact congrArg (PMF.bind _) (funext hid)
  · exact PMF.bind_pure _

theorem stage2IdealPMF_k {n k t : ℕ} (hk : k ≤ n) (htk : t ≤ 2 ^ k) :
    stage2IdealPMF hk htk le_rfl = PMF.uniformOfFintype (Fin t → Fin n → Bool) :=
  partialUniformPMF_n_bind_resampleRegion_prefix hk htk

theorem stage2IdealPMF_bind_interval {n k pos d t : ℕ} (hk : k ≤ n) (htk : t ≤ 2 ^ k)
    (hpd : pos + d ≤ k) :
    (stage2IdealPMF hk htk (by omega : pos ≤ k)).bind
      (resampleRegion (intervalEmb pos d (by omega))) =
      stage2IdealPMF hk htk hpd := by
  rw [stage2IdealPMF, stage2IdealPMF, PMF.bind_bind]
  refine congrArg (PMF.bind (partialUniformPMF (n := n) htk hk)) (funext fun xs => ?_)
  exact resampleRegion_prefix_bind_interval (by omega) xs

/-! ### Exact Control-Region Rank Failure Probabilities on `partialUniformPMF` & `stage2IdealPMF` -/

/-- The `RMC` rank-failure outer-measure on `initialTCopyPMF` (prefix `[0, k)`) equals
`ENNReal.ofReal (rmcRankFailProbDistinct k m t M hm)`. -/
theorem initialTCopyPMF_rmc_fail_prob {n k m t M : ℕ} (hk : k ≤ n) (htk : t ≤ 2 ^ k)
    (hm : m ≤ k) :
    ((initialTCopyPMF hk htk).bind fun xs => (rmcControlsPMF hm M).map fun cs =>
        (xs, cs)).toOuterMeasure
      { p | (activationMatrix (fun i => p.1 i ∘ prefixEmb hk) p.2).rank ≠ t } =
      ENNReal.ofReal (rmcRankFailProbDistinct k m t M hm) := by
  let _ : Nonempty (Fin t ↪ (Fin k → Bool)) := nonempty_emb_bitStrings htk
  have hcomp : ∀ xs : Fin t ↪ (Fin k → Bool),
      (fun i => padZeros hk (xs i) ∘ prefixEmb hk) = fun i => xs i := fun xs => by
    funext i j
    change (if h : j.val < k then xs i ⟨j.val, h⟩ else false) = xs i j
    simp [j.isLt]
  rw [initialTCopyPMF, PMF.bind_map, PMF.toOuterMeasure_bind_apply, tsum_fintype,
    rmcRankFailProbDistinct_eq_sum]
  dsimp only [Function.comp_apply]
  have hterm : ∀ xs : Fin t ↪ (Fin k → Bool),
      (PMF.uniformOfFintype (Fin t ↪ (Fin k → Bool)) xs) *
        ((rmcControlsPMF hm M).map fun cs => (fun i => padZeros hk (xs i), cs)).toOuterMeasure
          { p | (activationMatrix (fun i => p.1 i ∘ prefixEmb hk) p.2).rank ≠ t } =
      ENNReal.ofReal (((Fintype.card (Fin t ↪ (Fin k → Bool)) : ℝ))⁻¹ *
        ∑ cs : Fin M → ControlCond k m,
          if (activationMatrix xs cs).rank ≠ t then (rmcControlsPMF hm M cs).toReal else 0) := by
    intro xs
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
      PMF.uniformOfFintype_apply, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun cs _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])]
    congr 1
    refine Finset.sum_congr rfl fun cs _ => ?_
    simp only [Set.preimage_ofPred_eq, hcomp xs]
    by_cases h : (activationMatrix xs cs).rank ≠ t
    · simp [Set.indicator, h, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    · simp [Set.indicator, h]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun xs _ => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun cs _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])),
    Finset.mul_sum]

/-- For any `k ≤ s ≤ n` with `2 * t ^ 2 ≤ 2 ^ k`, the `RMC` rank-failure outer-measure on
`partialUniformPMF s` (control region `[0, s)`) is at most `2 * rmcRankFailProbIID s m t M hm`. -/
theorem partialUniformPMF_rmc_fail_prob_le {n k s m t M : ℕ} (htk : t ≤ 2 ^ k)
    (hs : k ≤ s) (hsn : s ≤ n) (hm : m ≤ s) (ht_inj : 2 * t ^ 2 ≤ 2 ^ k) :
    ((partialUniformPMF (n := n) htk hs).bind fun xs => (rmcControlsPMF hm M).map fun cs =>
        (xs, cs)).toOuterMeasure
      { p | (activationMatrix (fun i => p.1 i ∘ prefixEmb hsn) p.2).rank ≠ t } ≤
      ENNReal.ofReal (2 * rmcRankFailProbIID s m t M hm) := by
  let _ : Nonempty (Fin t ↪ (Fin k → Bool)) := nonempty_emb_bitStrings htk
  let A := Fin t ↪ (Fin k → Bool)
  let A_iid := Fin t → Fin k → Bool
  let B := Fin t → Fin (s - k) → Bool
  let eS : (A_iid × B) ≃ (Fin t → Fin s → Bool) :=
    { toFun := fun ⟨a, b⟩ i j =>
        if h : j.val < k then a i ⟨j.val, h⟩ else b i ⟨j.val - k, by omega⟩
      invFun := fun ys =>
        (fun i j => ys i ⟨j.val, lt_of_lt_of_le j.isLt hs⟩,
         fun i j => ys i ⟨k + j.val, by omega⟩)
      left_inv := fun ⟨a, b⟩ => by
        refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_)
        · simp [j.isLt]
        · have hnot : ¬(k + j.val < k) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun ys => by
        funext i j
        by_cases h : j.val < k
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  let g : A_iid → ℝ := fun a =>
    ∑ b : B, (PMF.uniformOfFintype B b).toReal *
      ∑ cs : Fin M → ControlCond s m,
        if (activationMatrix (eS (a, b)) cs).rank ≠ t then (rmcControlsPMF hm M cs).toReal else 0
  have hg_nn : ∀ a : A_iid, 0 ≤ g a := fun a =>
    Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun cs _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
  have hcomp : ∀ (a : A) (b : B),
      (fun i => partialUniformFun hs a b i ∘ prefixEmb hsn) = eS ((a : A_iid), b) := by
    intro a b; funext i j
    by_cases h1 : j.val < k <;> simp [partialUniformFun, prefixEmb, eS, h1, j.isLt]
  have hLHS_eq : ((partialUniformPMF (n := n) htk hs).bind fun xs =>
      (rmcControlsPMF hm M).map fun cs => (xs, cs)).toOuterMeasure
        { p | (activationMatrix (fun i => p.1 i ∘ prefixEmb hsn) p.2).rank ≠ t } =
      ENNReal.ofReal (((Fintype.card A : ℝ))⁻¹ * ∑ a : A, g a) := by
    rw [partialUniformPMF, PMF.bind_map, PMF.toOuterMeasure_bind_apply, tsum_fintype,
      Fintype.sum_prod_type]
    dsimp only [Function.comp_apply]
    have hinner : ∀ a : A,
        (∑ b : B, (PMF.uniformOfFintype (A × B) (a, b)) *
          ((rmcControlsPMF hm M).map fun cs => (partialUniformFun hs a b, cs)).toOuterMeasure
            { p | (activationMatrix (fun i => p.1 i ∘ prefixEmb hsn) p.2).rank ≠ t }) =
        ENNReal.ofReal (((Fintype.card A : ℝ))⁻¹ * g a) := by
      intro a
      dsimp only [g]
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (by positivity)
        (mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun cs _ => by
          split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
        PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos),
        ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
        PMF.uniformOfFintype_apply, mul_assoc]
      congr 2
      rw [ENNReal.ofReal_sum_of_nonneg (fun cs _ => by
        split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])]
      refine Finset.sum_congr rfl fun cs _ => ?_
      simp only [Set.preimage_ofPred_eq, hcomp a b]
      by_cases h : (activationMatrix (eS (a, b)) cs).rank ≠ t
      · simp [Set.indicator, h, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
      · simp [Set.indicator, h]
    trans (∑ a : A, ENNReal.ofReal (((Fintype.card A : ℝ))⁻¹ * g a))
    · exact Finset.sum_congr rfl fun a _ => hinner a
    · rw [← ENNReal.ofReal_sum_of_nonneg (f := fun a : A => ((Fintype.card A : ℝ))⁻¹ * g a)
          (fun a _ => mul_nonneg (by positivity) (hg_nn a)),
        ← Finset.mul_sum]
  have hIID_eq : ∑ a : A_iid, (PMF.uniformOfFintype A_iid a).toReal * g a =
      rmcRankFailProbIID s m t M hm := by
    rw [rmcRankFailProbIID_eq_sum]
    have hprod_sum : (∑ a : A_iid, (PMF.uniformOfFintype A_iid a).toReal * g a) =
        ∑ p : A_iid × B, (PMF.uniformOfFintype (A_iid × B) p).toReal *
          ∑ cs : Fin M → ControlCond s m,
            if (activationMatrix (eS p) cs).rank ≠ t then
              (rmcControlsPMF hm M cs).toReal else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [g]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← mul_assoc]
      congr 1
      simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, ENNReal.toReal_inv,
        Nat.cast_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_inv]
    rw [hprod_sum]
    exact Fintype.sum_equiv eS _ _ fun p => by
      simp [PMF.uniformOfFintype_apply, Fintype.card_congr eS]
  rw [hLHS_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hbound := expect_injective_le_two_mul_iid (α := Fin k → Bool) (hcard ▸ ht_inj) g hg_nn
  rwa [hIID_eq] at hbound

/-- Under `stage2IdealPMF hk htk hpos`, the marginal on `[k, n)` is exact `uniformOfFintype`, so
the `RMC` rank-failure outer-measure on `[k, n)` equals
`ENNReal.ofReal (rmcRankFailProbIID (n - k) m t M hm)`. -/
theorem stage2IdealPMF_suffix_rmc_fail_prob {n k pos m t M : ℕ} (hk : k ≤ n) (htk : t ≤ 2 ^ k)
    (hpos : pos ≤ k) (hm : m ≤ n - k) :
    ((stage2IdealPMF hk htk hpos).bind fun xs => (rmcControlsPMF hm M).map fun cs =>
        (xs, cs)).toOuterMeasure
      { p | (activationMatrix (fun i => p.1 i ∘ intervalEmb k (n - k) (by omega)) p.2).rank ≠ t } =
      ENNReal.ofReal (rmcRankFailProbIID (n - k) m t M hm) := by
  let _ : Nonempty (Fin t ↪ (Fin k → Bool)) := nonempty_emb_bitStrings htk
  let suff : (Fin t → Fin n → Bool) → (Fin t → Fin (n - k) → Bool) :=
    fun xs i j => xs i (intervalEmb k (n - k) (by omega) j)
  have hsuff_marg : (stage2IdealPMF hk htk hpos).map suff =
      PMF.uniformOfFintype (Fin t → Fin (n - k) → Bool) := by
    have hres_inv : ∀ xs : Fin t → Fin n → Bool,
        (resampleRegion (prefixEmb (hpos.trans hk)) xs).map suff = PMF.pure (suff xs) := by
      intro xs
      rw [resampleRegion, PMF.map_comp]
      have hconst : (suff ∘ fun (ys : Fin t → Fin pos → Bool) i w =>
          if h : ∃ j : Fin pos, prefixEmb (hpos.trans hk) j = w then ys i h.choose else xs i w) =
          Function.const _ (suff xs) := by
        funext ys i j
        have hnot : ¬∃ j' : Fin pos, prefixEmb (hpos.trans hk) j' =
            intervalEmb k (n - k) (by omega) j := by
          rintro ⟨j', hj'⟩; have := congrArg Fin.val hj'; simp at this; omega
        simp [suff, hnot]
      rw [hconst, PMF.map_const]
    rw [stage2IdealPMF, PMF.map_bind]
    simp_rw [hres_inv]
    change (partialUniformPMF (n := n) htk hk).bind (PMF.pure ∘ suff) = _
    rw [PMF.bind_pure_comp, partialUniformPMF, PMF.map_comp]
    have hproj : (suff ∘ fun p : (Fin t ↪ (Fin k → Bool)) × (Fin t → Fin (n - k) → Bool) =>
        partialUniformFun hk p.1 p.2) = Prod.snd := by
      funext ⟨a, b⟩ i j
      have hnot : ¬(k + j.val < k) := by omega
      have hlt : k + j.val < n := by omega
      simp only [Function.comp_apply, suff, partialUniformFun, intervalEmb_apply, hnot, hlt,
        ↓reduceDIte]
      congr 1; ext; dsimp; omega
    rw [hproj]
    ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    trans (∑ _a : Fin t ↪ (Fin k → Bool),
      (Fintype.card ((Fin t ↪ (Fin k → Bool)) × (Fin t → Fin (n - k) → Bool)) : ℝ≥0∞)⁻¹)
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b]
      · simp [PMF.uniformOfFintype_apply]
      · intro b' _ hb'; simp [hb'.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _)),
        ← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul, PMF.uniformOfFintype_apply]
  let proj : (Fin t → Fin n → Bool) × (Fin M → ControlCond (n - k) m) →
      (Fin t → Fin (n - k) → Bool) × (Fin M → ControlCond (n - k) m) :=
    fun p => (suff p.1, p.2)
  have hmap : ((stage2IdealPMF hk htk hpos).bind fun xs =>
      (rmcControlsPMF hm M).map fun cs => (xs, cs)).map proj =
      (PMF.uniformOfFintype (Fin t → Fin (n - k) → Bool)).bind fun ys =>
        (rmcControlsPMF hm M).map fun cs => (ys, cs) := by
    rw [PMF.map_bind, ← hsuff_marg, PMF.bind_map]
    refine congrArg (PMF.bind (stage2IdealPMF hk htk hpos)) (funext fun xs => ?_)
    simp [proj, PMF.map_comp, Function.comp_def]
  have hpre := PMF.toOuterMeasure_map_apply proj
    ((stage2IdealPMF hk htk hpos).bind fun xs => (rmcControlsPMF hm M).map fun cs => (xs, cs))
    { q | (activationMatrix q.1 q.2).rank ≠ t }
  rw [hmap] at hpre
  change ((stage2IdealPMF hk htk hpos).bind fun xs => (rmcControlsPMF hm M).map fun cs =>
      (xs, cs)).toOuterMeasure (proj ⁻¹' { q | (activationMatrix q.1 q.2).rank ≠ t }) = _
  rw [← hpre, PMF.toOuterMeasure_bind_apply, tsum_fintype, rmcRankFailProbIID_eq_sum]
  rw [ENNReal.ofReal_sum_of_nonneg (fun ys _ => mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun cs _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]))]
  refine Finset.sum_congr rfl fun ys _ => ?_
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    ENNReal.ofReal_sum_of_nonneg (fun cs _ => by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])]
  congr 1
  refine Finset.sum_congr rfl fun cs _ => ?_
  by_cases h : (activationMatrix ys cs).rank ≠ t
  · simp [Set.indicator, h, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  · simp [Set.indicator, h]

/-- Statistical distance between `t` i.i.d. uniform `n`-bit strings and `t` distinct uniform
`n`-bit strings is at most `t^2 / 2^n`. -/
theorem closeTo_uniform_iid_distinct {n t : ℕ} (htn : t ≤ 2 ^ n) :
    CloseTo
      (PMF.uniformOfFintype (Fin t → Fin n → Bool))
      ((@PMF.uniformOfFintype (Fin t ↪ (Fin n → Bool)) _ (nonempty_emb_bitStrings htn)).map
        (fun e : Fin t ↪ (Fin n → Bool) => (e : Fin t → Fin n → Bool)))
      (ENNReal.ofReal ((t : ℝ) ^ 2 / (2 : ℝ) ^ n)) := by
  let _ : Nonempty (Fin t ↪ (Fin n → Bool)) := nonempty_emb_bitStrings htn
  let N : ℕ := 2 ^ n
  have hcardB : Fintype.card (Fin n → Bool) = N := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcardFun : Fintype.card (Fin t → Fin n → Bool) = N ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin, hcardB]
  have hcardEmb : Fintype.card (Fin t ↪ (Fin n → Bool)) = Nat.descFactorial N t := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, hcardB]
  have hNpos : 0 < N := Nat.two_pow_pos n
  have hratio : 1 - (t : ℝ) ^ 2 / (N : ℝ) ≤ (Nat.descFactorial N t : ℝ) / (N : ℝ) ^ t := by
    have hprod : (Nat.descFactorial N t : ℝ) / (N : ℝ) ^ t =
        ∏ r ∈ Finset.range t, (1 - (r : ℝ) / (N : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      have hpow : (N : ℝ) ^ t = ∏ _r ∈ Finset.range t, (N : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hpow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrN : r ≤ N := (Finset.mem_range.mp hr).le.trans htn
      rw [Nat.cast_sub hrN]
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
      field_simp [hNne]
    rw [hprod]
    have h1sub : ∀ k ≤ t, 1 - ∏ r ∈ Finset.range k, (1 - (r : ℝ) / (N : ℝ)) ≤
        ∑ r ∈ Finset.range k, (r : ℝ) / (N : ℝ) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        have hih := ih (Nat.le_of_succ_le hk)
        have hle1 : ∏ r ∈ Finset.range k, (1 - (r : ℝ) / (N : ℝ)) ≤ 1 :=
          Finset.prod_le_one₀
            (fun r hr => by
              have hle : (r : ℝ) / (N : ℝ) ≤ 1 :=
                (div_le_one (by exact_mod_cast hNpos)).mpr
                  (by exact_mod_cast (Finset.mem_range.mp hr).le.trans (by omega : k ≤ N))
              linarith)
            (fun r _ => by linarith [show (0 : ℝ) ≤ (r : ℝ) / (N : ℝ) by positivity])
        have hk0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
        nlinarith
    have hsum_le : ∑ r ∈ Finset.range t, (r : ℝ) / (N : ℝ) ≤ (t : ℝ) ^ 2 / (N : ℝ) := by
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc
        ∑ r ∈ Finset.range t, (r : ℝ) ≤ ∑ _r ∈ Finset.range t, (t : ℝ) :=
          Finset.sum_le_sum fun r hr => by exact_mod_cast (Finset.mem_range.mp hr).le
        _ = (t : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sq]
    linarith [h1sub t le_rfl]
  refine CloseTo.of_le_apply (by positivity) fun xs => ?_
  by_cases hinj : Function.Injective xs
  · let e : Fin t ↪ (Fin n → Bool) := ⟨xs, hinj⟩
    have hmap_apply : ((PMF.uniformOfFintype (Fin t ↪ (Fin n → Bool))).map
        (fun f : Fin t ↪ (Fin n → Bool) => (f : Fin t → Fin n → Bool))) xs =
        (Nat.descFactorial N t : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single e]
      · simp [e, PMF.uniformOfFintype_apply, hcardEmb]
      · intro f _ hfe
        have hne : xs ≠ (f : Fin t → Fin n → Bool) := fun h =>
          hfe (DFunLike.coe_injective h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ e) h
    rw [hmap_apply, PMF.uniformOfFintype_apply, hcardFun]
    have hpos_desc : 0 < (Nat.descFactorial N t : ℝ) := by
      have : 0 < Fintype.card (Fin t ↪ (Fin n → Bool)) := Fintype.card_pos
      rw [hcardEmb] at this; exact_mod_cast this
    have hpos_pow : 0 < ((N : ℝ) ^ t) := by positivity
    have hle_real : (1 - (t : ℝ) ^ 2 / (2 : ℝ) ^ n) * ((Nat.descFactorial N t : ℝ))⁻¹ ≤
        ((N : ℝ) ^ t)⁻¹ := by
      have hratio' : 1 - (t : ℝ) ^ 2 / (2 : ℝ) ^ n ≤
          (Nat.descFactorial N t : ℝ) / (N : ℝ) ^ t := by simpa [N] using hratio
      rw [mul_inv_le_iff₀ hpos_desc, ← div_eq_inv_mul]
      exact hratio'
    calc
      ENNReal.ofReal (1 - (t : ℝ) ^ 2 / (2 : ℝ) ^ n) * (Nat.descFactorial N t : ℝ≥0∞)⁻¹
        = ENNReal.ofReal ((1 - (t : ℝ) ^ 2 / (2 : ℝ) ^ n) * ((Nat.descFactorial N t : ℝ))⁻¹) := by
            rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_inv_of_pos hpos_desc,
              ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((N : ℝ) ^ t)⁻¹) := ENNReal.ofReal_le_ofReal hle_real
      _ = ((N ^ t : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.ofReal_inv_of_pos hpos_pow, ENNReal.ofReal_pow (Nat.cast_nonneg N),
              ENNReal.ofReal_natCast, Nat.cast_pow]
            simp [N]
  · have hzero : ((PMF.uniformOfFintype (Fin t ↪ (Fin n → Bool))).map
        (fun f : Fin t ↪ (Fin n → Bool) => (f : Fin t → Fin n → Bool))) xs = 0 := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
      intro f _
      have hne : xs ≠ (f : Fin t → Fin n → Bool) := fun h => hinj (h ▸ f.injective)
      simp [hne]
    rw [hzero, mul_zero]; exact bot_le

end Papers.arxiv_2411_03974

end
