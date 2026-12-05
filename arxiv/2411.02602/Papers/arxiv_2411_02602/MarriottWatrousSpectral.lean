module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason L. Rhodes, Sam Slezak, Anirban
   Chowdhury, Yiğit Subaşı, "Quantum Approximate Counting with Additive Error: Hardness and
   Optimality", arXiv:2411.02602, https://arxiv.org/abs/2411.02602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2411_02602.AvgAcceptAndHardness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Marriott–Watrous Agreement Bijection and Jordan-Block Spectral Analysis

Operator-level combinatorics and Jordan-block alternating projective measurement analysis for
witness-preserving Marriott–Watrous strong QMA amplification (`[Marriott, Watrous, 2005]`,
Theorem 3.3; used in `arXiv:2411.02602`, Theorem 1 and Lemma 1).

## Main definitions

* `Papers.arxiv_2411_02602.mwMatchCount`: agreement count `#{t < L | b_t == b_{t-1}}`.
* `Papers.arxiv_2411_02602.mwMatchEquiv`: bijection between outcome strings and agreement strings.
* `Papers.arxiv_2411_02602.mwBranch`: operator-level alternating projective measurement branch.

## Main results

* `Papers.arxiv_2411_02602.sum_mwMatchCount_gt_eq_binomial_tail`: exact binomial-tail identity.
* `Papers.arxiv_2411_02602.norm_sq_mwBranch_eigenvector`:
  `‖mwBranch V x L b ψ‖^2 = λ^m (1 - λ)^{L - m}` for eigenvectors of `V.acceptOp x`.
* `Papers.arxiv_2411_02602.inner_mwBranch_eigenvector_of_orth`: branch orthogonality for
  orthogonal eigenvectors of `V.acceptOp x`.

## References

* Chris Marriott and John Watrous, *Quantum Arthur–Merlin games*, Computational Complexity 14(2),
  122–152 (2005).
* Mason L. Rhodes, Sam Slezak, Anirban Chowdhury, Yiğit Subaşı,
  *Quantum Approximate Counting with Additive Error: Hardness and Optimality*, `arXiv:2411.02602`.
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity
open Finset Module
open scoped InnerProductSpace

/-! ### Part 1: Agreement counts and bijection on bit strings -/

section MatchCount

/-- The previous bit `b_{t-1}` in a Marriott–Watrous outcome sequence, with `b_{-1} = true`. -/
@[expose] def mwPrevBit {L : ℕ} (b : Fin L → Bool) (t : Fin L) : Bool :=
  if h : 0 < (t : ℕ) then b ⟨(t : ℕ) - 1, by omega⟩ else true

/-- Agreement bit `e_t = (b_t == b_{t-1})` at step `t`. -/
@[expose] def mwMatchBit {L : ℕ} (b : Fin L → Bool) (t : Fin L) : Bool :=
  b t == mwPrevBit b t

/-- Number of consecutive agreements `#{t < L | b_t == b_{t-1}}` (with `b_{-1} = true`). -/
@[expose] def mwMatchCount (L : ℕ) (b : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin L => mwMatchBit b t = true).card

theorem mwMatchBit_zero {L : ℕ} (b : Fin L → Bool) (h : 0 < L) :
    mwMatchBit b ⟨0, h⟩ = b ⟨0, h⟩ := by
  simp [mwMatchBit, mwPrevBit]

theorem mwMatchBit_of_pos {L : ℕ} (b : Fin L → Bool) (t : Fin L) (ht : 0 < (t : ℕ)) :
    mwMatchBit b t = (b t == b ⟨(t : ℕ) - 1, by omega⟩) := by
  simp [mwMatchBit, mwPrevBit, ht]

theorem mwMatchCount_eq_card (L : ℕ) (b : Fin L → Bool) :
    mwMatchCount L b = (Finset.univ.filter fun t : Fin L => mwMatchBit b t = true).card := rfl

/-- The last outcome bit `b_{L-1}`, defaulting to `true` when `L = 0`. -/
@[expose] def mwLastBit (L : ℕ) (b : Fin L → Bool) : Bool :=
  if h : 0 < L then b ⟨L - 1, by omega⟩ else true

theorem mwMatchCount_zero (b : Fin 0 → Bool) : mwMatchCount 0 b = 0 := by
  simp [mwMatchCount]

theorem mwLastBit_zero (b : Fin 0 → Bool) : mwLastBit 0 b = true := by
  simp [mwLastBit]

theorem mwLastBit_snoc (L : ℕ) (b : Fin L → Bool) (c : Bool) :
    mwLastBit (L + 1) (Fin.snoc b c) = c := by
  simp [mwLastBit, Fin.snoc]

theorem mwMatchCount_snoc (L : ℕ) (b : Fin L → Bool) (c : Bool) :
    mwMatchCount (L + 1) (Fin.snoc b c) =
      mwMatchCount L b + if (c == mwLastBit L b) = true then 1 else 0 := by
  have hlast : mwMatchBit (Fin.snoc b c) (Fin.last L) = (c == mwLastBit L b) := by
    simp only [mwMatchBit, mwPrevBit, mwLastBit, Fin.val_last, Fin.snoc_last]
    cases L with
    | zero => simp
    | succ L' =>
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
      have hcast : (⟨L', by omega⟩ : Fin (L' + 1 + 1)) = Fin.castSucc ⟨L', by omega⟩ := rfl
      rw [hcast, Fin.snoc_castSucc]
  have hinit : ∀ t : Fin L, mwMatchBit (Fin.snoc b c) t.castSucc = mwMatchBit b t := by
    intro t
    simp only [mwMatchBit, mwPrevBit, Fin.val_castSucc, Fin.snoc_castSucc]
    by_cases ht : 0 < (t : ℕ)
    · rw [dite_eq_left ht, dite_eq_left ht]
      have hcast : (⟨(t : ℕ) - 1, by omega⟩ : Fin (L + 1)) =
          Fin.castSucc ⟨(t : ℕ) - 1, by omega⟩ := rfl
      rw [hcast, Fin.snoc_castSucc]
    · rw [dite_eq_right ht, dite_eq_right ht]
  unfold mwMatchCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc, hlast]
  simp_rw [hinit]

/-- Reconstructing `b` from its agreement bits `e` (running XNOR prefix from `true`). -/
private def mwDecodeMatch : ∀ (L : ℕ), (Fin L → Bool) → (Fin L → Bool)
  | 0, _ => Fin.elim0
  | L + 1, e =>
    let b' := mwDecodeMatch L (fun i => e i.castSucc)
    Fin.snoc b' (e (Fin.last L) == mwLastBit L b')

/-- Bijection between outcome strings `b` and agreement strings `e : Fin L → Bool`. -/
def mwMatchEquiv (L : ℕ) : (Fin L → Bool) ≃ (Fin L → Bool) where
  toFun := mwMatchBit
  invFun := mwDecodeMatch L
  left_inv b := by
    induction L with
    | zero => funext i; exact Fin.elim0 i
    | succ L ih =>
      have hsnoc : b = Fin.snoc (Fin.init b) (b (Fin.last L)) := (Fin.snoc_init_self b).symm
      conv_rhs => rw [hsnoc]
      simp only [mwDecodeMatch]
      have hinit : (fun i : Fin L => mwMatchBit b i.castSucc) = mwMatchBit (Fin.init b) := by
        funext i
        conv_lhs => rw [hsnoc]
        simp only [mwMatchBit, mwPrevBit, Fin.val_castSucc, Fin.snoc_castSucc]
        by_cases hi : 0 < (i : ℕ)
        · rw [dite_eq_left hi, dite_eq_left hi]
          have hcast : (⟨(i : ℕ) - 1, by omega⟩ : Fin (L + 1)) =
              Fin.castSucc ⟨(i : ℕ) - 1, by omega⟩ := rfl
          rw [hcast, Fin.snoc_castSucc]
        · rw [dite_eq_right hi, dite_eq_right hi]
      rw [hinit, ih (Fin.init b)]
      congr 1
      have hlast : mwMatchBit b (Fin.last L) =
          (b (Fin.last L) == mwLastBit L (Fin.init b)) := by
        conv_lhs => rw [hsnoc]
        simp only [mwMatchBit, mwPrevBit, mwLastBit, Fin.val_last, Fin.snoc_last]
        cases L with
        | zero => simp
        | succ L' =>
          simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
          have hcast : (⟨L', by omega⟩ : Fin (L' + 1 + 1)) = Fin.castSucc ⟨L', by omega⟩ := rfl
          rw [hcast, Fin.snoc_castSucc]
      rw [hlast]
      cases b (Fin.last L) <;> cases mwLastBit L (Fin.init b) <;> rfl
  right_inv e := by
    induction L with
    | zero => funext i; exact Fin.elim0 i
    | succ L ih =>
      funext t
      refine Fin.lastCases ?_ (fun i => ?_) t
      · simp only [mwDecodeMatch]
        set b' := mwDecodeMatch L (fun i => e i.castSucc)
        have hlast : mwMatchBit (Fin.snoc b' (e (Fin.last L) == mwLastBit L b')) (Fin.last L) =
            ((e (Fin.last L) == mwLastBit L b') == mwLastBit L b') := by
          simp only [mwMatchBit, mwPrevBit, mwLastBit, Fin.val_last, Fin.snoc_last]
          cases L with
          | zero => simp
          | succ L' =>
            simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
            have hcast : (⟨L', by omega⟩ : Fin (L' + 1 + 1)) = Fin.castSucc ⟨L', by omega⟩ := rfl
            rw [hcast, Fin.snoc_castSucc]
        rw [hlast]
        cases e (Fin.last L) <;> cases mwLastBit L b' <;> rfl
      · simp only [mwDecodeMatch]
        set b' := mwDecodeMatch L (fun j => e j.castSucc)
        have hinit : mwMatchBit (Fin.snoc b' (e (Fin.last L) == mwLastBit L b')) i.castSucc =
            mwMatchBit b' i := by
          simp only [mwMatchBit, mwPrevBit, Fin.val_castSucc, Fin.snoc_castSucc]
          by_cases hi : 0 < (i : ℕ)
          · rw [dite_eq_left hi, dite_eq_left hi]
            have hcast : (⟨(i : ℕ) - 1, by omega⟩ : Fin (L + 1)) =
                Fin.castSucc ⟨(i : ℕ) - 1, by omega⟩ := rfl
            rw [hcast, Fin.snoc_castSucc]
          · rw [dite_eq_right hi, dite_eq_right hi]
        rw [hinit]
        exact congrFun (ih (fun j => e j.castSucc)) i

/-- Summing `λ^{mwMatchCount L b} (1 - λ)^{L - mwMatchCount L b}` over all `b` with
`T < mwMatchCount L b` equals the exact binomial tail `∑_{j > T} C(L, j) λ^j (1 - λ)^{L - j}`. -/
theorem sum_mwMatchCount_gt_eq_binomial_tail (L T : ℕ) (lam : ℝ) :
    ∑ b ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun b => T < mwMatchCount L b),
      lam ^ mwMatchCount L b * (1 - lam) ^ (L - mwMatchCount L b) =
    ∑ j ∈ (Finset.range (L + 1)).filter (fun j : ℕ => T < j),
      (L.choose j : ℝ) * lam ^ j * (1 - lam) ^ (L - j) := by
  have hreidx :
      ∑ b ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun b => T < mwMatchCount L b),
        lam ^ mwMatchCount L b * (1 - lam) ^ (L - mwMatchCount L b) =
      ∑ e ∈ (Finset.univ : Finset (Fin L → Bool)).filter
          (fun e => T < (Finset.univ.filter fun t => e t = true).card),
        lam ^ (Finset.univ.filter fun t => e t = true).card *
          (1 - lam) ^ (L - (Finset.univ.filter fun t => e t = true).card) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_equiv (mwMatchEquiv L) _ _ fun b => by
      simp only [mwMatchEquiv, Equiv.coe_fn_mk, mwMatchCount]
      rfl
  rw [hreidx]
  -- Group e : Fin L → Bool by weight j = #{t | e t = true}
  have hgroup :
      ∑ e ∈ (Finset.univ : Finset (Fin L → Bool)).filter
          (fun e => T < (Finset.univ.filter fun t => e t = true).card),
        lam ^ (Finset.univ.filter fun t => e t = true).card *
          (1 - lam) ^ (L - (Finset.univ.filter fun t => e t = true).card) =
      ∑ j ∈ (Finset.range (L + 1)).filter (fun j : ℕ => T < j),
        ∑ e ∈ (Finset.univ : Finset (Fin L → Bool)).filter
            (fun e => (Finset.univ.filter fun t => e t = true).card = j),
          lam ^ j * (1 - lam) ^ (L - j) := by
    have hinner :
        ∑ j ∈ (Finset.range (L + 1)).filter (fun j : ℕ => T < j),
          ∑ e ∈ (Finset.univ : Finset (Fin L → Bool)).filter
              (fun e => (Finset.univ.filter fun t => e t = true).card = j),
            lam ^ j * (1 - lam) ^ (L - j) =
        ∑ j ∈ (Finset.range (L + 1)).filter (fun j : ℕ => T < j),
          ∑ e ∈ (Finset.univ : Finset (Fin L → Bool)).filter
              (fun e => (Finset.univ.filter fun t => e t = true).card = j),
            lam ^ (Finset.univ.filter fun t => e t = true).card *
              (1 - lam) ^ (L - (Finset.univ.filter fun t => e t = true).card) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun e he => ?_
      rw [(Finset.mem_filter.mp he).2]
    rw [hinner, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun e _ => rfl)
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · intro he
        refine ⟨(Finset.univ.filter fun t => e t = true).card, ⟨?_, he⟩, rfl⟩
        have hle := Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun t => e t = true)
        rw [Finset.card_univ, Fintype.card_fin] at hle
        omega
      · rintro ⟨j, ⟨_, hTj⟩, rfl⟩
        exact hTj
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.2 fun e h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hgroup]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  congr 1
  -- Number of e : Fin L → Bool with weight j is L.choose j
  have hcard : ((Finset.univ : Finset (Fin L → Bool)).filter
      (fun e => (Finset.univ.filter fun t => e t = true).card = j)).card = L.choose j := by
    have hbij : ((Finset.univ : Finset (Fin L → Bool)).filter
        (fun e => (Finset.univ.filter fun t => e t = true).card = j)).card =
      ((Finset.univ : Finset (Fin L)).powersetCard j).card := by
      refine Finset.card_nbij' (fun e => Finset.univ.filter fun t => e t = true)
        (fun s t => decide (t ∈ s)) ?_ ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_powersetCard] at he ⊢
        exact ⟨Finset.subset_univ _, he⟩
      · intro s hs
        simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ,
          true_and] at hs ⊢
        have heq : (Finset.univ.filter fun t : Fin L => decide (t ∈ s) = true) = s := by
          ext t; simp
        rw [heq]
        exact hs.2
      · intro e _
        funext t; simp
      · intro s _
        ext t; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hcard

end MatchCount

/-! ### Part 2: Operator-level Jordan-block alternating projective measurement (`mwBranch`) -/

section JordanBlock

/-- Operator-level Marriott–Watrous alternating projective measurement branch for verifier `V` on
input `x`, outcome sequence `b : Fin L → Bool`, and witness state `ψ`. -/
noncomputable def mwBranch (V : UniformVerifierFamily) (x : List Bool) :
    (L : ℕ) → (Fin L → Bool) → Qubits (V.witnessLength x.length) → Qubits (V.width x.length)
  | 0, _, ψ => embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ
  | L + 1, b, ψ =>
    let prev := mwBranch V x L (Fin.init b) ψ
    let c := b (Fin.last L)
    if L % 2 = 0 then
      projOutcomes (fun y : Fin (V.width x.length) → Bool => y ⟨0, V.width_pos x.length⟩ = c)
        (Circuit.eval (Circuit.ofCodes (V.width x.length) (V.gates x.length)) prev)
    else
      projOutcomes (fun y : Fin (V.width x.length) → Bool =>
          decide (AgreeOff (V.witnessQubits x.length) y (inputState (V.width x.length) x)) = c)
        (Circuit.eval (Circuit.ofCodes (V.width x.length) (V.gates x.length).reverse) prev)

theorem mwBranch_zero (V : UniformVerifierFamily) (x : List Bool) (b : Fin 0 → Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    mwBranch V x 0 b ψ =
      embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ := by
  rfl

theorem mwBranch_succ (V : UniformVerifierFamily) (x : List Bool) (L : ℕ)
    (b : Fin (L + 1) → Bool) (ψ : Qubits (V.witnessLength x.length)) :
    mwBranch V x (L + 1) b ψ =
      if L % 2 = 0 then
        projOutcomes (fun y : Fin (V.width x.length) → Bool =>
            y ⟨0, V.width_pos x.length⟩ = b (Fin.last L))
          (Circuit.eval (Circuit.ofCodes (V.width x.length) (V.gates x.length))
            (mwBranch V x L (Fin.init b) ψ))
      else
        projOutcomes (fun y : Fin (V.width x.length) → Bool =>
            decide (AgreeOff (V.witnessQubits x.length) y (inputState (V.width x.length) x)) =
              b (Fin.last L))
          (Circuit.eval (Circuit.ofCodes (V.width x.length) (V.gates x.length).reverse)
            (mwBranch V x L (Fin.init b) ψ)) := by
  rfl

/-- Every gate code in `{NOT, CNOT, Toffoli, H}` denotes a self-inverse unitary. -/
private theorem eval_toPlacedGate_involutive {m : ℕ} {g : GateCode} {pg : PlacedGate m}
    (hg : GateCode.toPlacedGate? m g = some pg) (φ : Qubits m) :
    pg.eval (pg.eval φ) = φ := by
  rw [← sum_smul_ket φ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, map_smul]
  congr 1
  have hwf : g.WellFormed m := GateCode.isSome_toPlacedGate?_iff.mp (by rw [hg]; rfl)
  rcases g with ⟨isH, t, cs⟩
  cases isH with
  | false =>
    have ht : t < m := hwf.2.2 t (List.mem_cons_self ..)
    have hnot : t ∉ cs := (List.nodup_cons.mp hwf.2.1).1
    rw [GateCode.eval_toPlacedGate_ket hg ht x, GateCode.eval_toPlacedGate_ket hg ht]
    congr 1
    funext q
    by_cases hq : q = ⟨t, ht⟩
    · subst hq
      rw [Function.update_self, Function.update_self]
      have hall : (cs.all fun c => (List.ofFn (Function.update x ⟨t, ht⟩
          (x ⟨t, ht⟩ ^^ cs.all fun c => (List.ofFn x).getD c false))).getD c false) =
          cs.all fun c => (List.ofFn x).getD c false := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall_congr' fun c => imp_congr_right fun hc => ?_
        have hct : c ≠ t := fun h => hnot (h ▸ hc)
        have hcm : c < m := hwf.2.2 c (List.mem_cons_of_mem _ hc)
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hcm, ↓reduceDIte,
          Option.getD_some, Function.update_of_ne (show (⟨c, hcm⟩ : Fin m) ≠ ⟨t, ht⟩ from
            fun h => hct (congrArg Fin.val h))]
      rw [hall, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [Function.update_of_ne hq, Function.update_of_ne hq]
  | true =>
    rcases hwf with ⟨ht, rfl⟩
    rw [GateCode.eval_toPlacedGate_hadamard_ket hg ht x, map_sum]
    simp_rw [map_smul, GateCode.eval_toPlacedGate_hadamard_ket hg ht, Finset.smul_sum, smul_smul,
      Function.update_idem]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    rw [Finset.sum_eq_single (x ⟨t, ht⟩)]
    · rw [Function.update_eq_self, Fintype.sum_bool]
      have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 * 2 = 1 := by
        rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      cases x ⟨t, ht⟩ <;> simp <;> ring_nf <;> rw [h2, one_smul]
    · intro d _ hd
      rw [Fintype.sum_bool]
      cases hx : x ⟨t, ht⟩ <;> cases d <;> simp_all
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Reversing a `GateCode` circuit yields its exact unitary inverse (`U† U = I`). -/
theorem eval_ofCodes_reverse_eval {m : ℕ} (gs : List GateCode) (φ : Qubits m) :
    Circuit.eval (Circuit.ofCodes m gs.reverse) (Circuit.eval (Circuit.ofCodes m gs) φ) = φ := by
  induction gs generalizing φ with
  | nil => simp [Circuit.eval]
  | cons g gs ih =>
    rw [List.reverse_cons, Circuit.ofCodes_append, Circuit.eval_append]
    change Circuit.eval (Circuit.ofCodes m [g])
      (Circuit.eval (Circuit.ofCodes m gs.reverse)
        (Circuit.eval (Circuit.ofCodes m ([g] ++ gs)) φ)) = φ
    rw [Circuit.ofCodes_append, Circuit.eval_append, ih]
    unfold Circuit.ofCodes
    cases hg : GateCode.toPlacedGate? m g with
    | none => simp only [List.filterMap_cons, hg, List.filterMap_nil, Circuit.eval_nil]
    | some pg =>
      simp only [List.filterMap_cons, hg, List.filterMap_nil, Circuit.eval_cons, Circuit.eval_nil]
      exact eval_toPlacedGate_involutive hg φ

/-- Applying a `GateCode` circuit after its reverse yields the identity (`U U† = I`). -/
theorem eval_ofCodes_eval_reverse {m : ℕ} (gs : List GateCode) (φ : Qubits m) :
    Circuit.eval (Circuit.ofCodes m gs) (Circuit.eval (Circuit.ofCodes m gs.reverse) φ) = φ := by
  have h := eval_ofCodes_reverse_eval (m := m) gs.reverse φ
  rwa [List.reverse_reverse] at h

private theorem projOutcomes_embedState_true (V : UniformVerifierFamily) (x : List Bool)
    (φ : Qubits (V.width x.length)) :
    projOutcomes (fun y : Fin (V.width x.length) → Bool =>
        decide (AgreeOff (V.witnessQubits x.length) y (inputState (V.width x.length) x)) = true) φ =
      embedState (V.witnessQubits x.length) (inputState (V.width x.length) x)
        ((embedState (V.witnessQubits x.length)
          (inputState (V.width x.length) x)).toLinearMap.adjoint φ) := by
  ext y
  rw [projOutcomes_apply, embedState_apply]
  simp only [decide_eq_true_eq]
  by_cases hy : AgreeOff (V.witnessQubits x.length) y (inputState (V.width x.length) x)
  · rw [ite_eq_left hy, ite_eq_left hy]
    set z := y ∘ V.witnessQubits x.length
    have hket : ((embedState (V.witnessQubits x.length)
          (inputState (V.width x.length) x)).toLinearMap.adjoint φ).ofLp z =
        inner ℂ (ket z) ((embedState (V.witnessQubits x.length)
          (inputState (V.width x.length) x)).toLinearMap.adjoint φ) :=
      (inner_ket_left _ _).symm
    rw [hket, LinearMap.adjoint_inner_right]
    change φ.ofLp y = inner ℂ
      (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) (ket z)) φ
    rw [embedState_ket, glue_comp_of_agreeOff hy, inner_ket_left]
  · rw [ite_eq_right hy, ite_eq_right hy]

private theorem inner_projOutcomes_eq_inner_acceptOp (V : UniformVerifierFamily) (x : List Bool)
    (ψ φ : Qubits (V.witnessLength x.length)) :
    inner ℂ (Circuit.eval (Circuit.ofCodes (V.width x.length) (V.gates x.length))
        (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ))
      (projOutcomes (fun y : Fin (V.width x.length) → Bool => y ⟨0, V.width_pos x.length⟩ = true)
        (Circuit.eval (Circuit.ofCodes (V.width x.length) (V.gates x.length))
          (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) φ))) =
      inner ℂ ψ (V.acceptOp x φ) := by
  set Uψ := Circuit.eval (Circuit.ofCodes (V.width x.length) (V.gates x.length))
      (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ)
  set Uφ := Circuit.eval (Circuit.ofCodes (V.width x.length) (V.gates x.length))
      (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) φ)
  rw [acceptOp_eq_adjoint_comp_acceptMap, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    acceptMap_eq, acceptMap_eq, inner_restrictOutcomes, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct]
  have hacc : ∀ y : Fin (V.width x.length) → Bool,
      y ∈ accepting (V.width x.length) ↔ y ⟨0, V.width_pos x.length⟩ = true :=
    fun y => mem_accepting (V.width_pos x.length)
  rw [← Finset.univ_inter (accepting (V.width x.length)),
    ← Finset.sum_ite_mem Finset.univ (accepting (V.width x.length))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [projOutcomes_apply, Pi.star_apply, hacc y]
  split_ifs
  · exact mul_comm _ _
  · simp

/-- Exact 4-vector Jordan-block invariant for an eigenvector `ψ` of `V.acceptOp x` with
eigenvalue `λ ∈ [0, 1]`. -/
private theorem mwBranch_jordan_invariant (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) {lam : ℝ}
    (heig : V.acceptOp x ψ = (lam : ℂ) • ψ) (L : ℕ) (b : Fin L → Bool) :
    let m := V.width x.length
    let U := Circuit.eval (Circuit.ofCodes m (V.gates x.length))
    let Udag := Circuit.eval (Circuit.ofCodes m (V.gates x.length).reverse)
    let Pacc := projOutcomes (fun y : Fin m → Bool => y ⟨0, V.width_pos x.length⟩ = true)
    let v0 := embedState (V.witnessQubits x.length) (inputState m x) ψ
    let w1 := Pacc (U v0)
    let w0 := projOutcomes (fun y : Fin m → Bool => y ⟨0, V.width_pos x.length⟩ = false) (U v0)
    let vperp := projOutcomes (fun y : Fin m → Bool =>
        decide (AgreeOff (V.witnessQubits x.length) y (inputState m x)) = false) (Udag w1)
    let mc := mwMatchCount L b
    let uc := L - mc
    (L % 2 = 0 ∧ mwLastBit L b = true →
      ∃ α : ℝ, mwBranch V x L b ψ = (α : ℂ) • v0 ∧ α ^ 2 = lam ^ mc * (1 - lam) ^ uc) ∧
    (L % 2 = 0 ∧ mwLastBit L b = false →
      ∃ α : ℝ, mwBranch V x L b ψ = (α : ℂ) • vperp ∧ 1 ≤ mc ∧ 1 ≤ uc ∧
        α ^ 2 = lam ^ (mc - 1) * (1 - lam) ^ (uc - 1)) ∧
    (L % 2 = 1 ∧ mwLastBit L b = true →
      ∃ α : ℝ, mwBranch V x L b ψ = (α : ℂ) • w1 ∧ 1 ≤ mc ∧
        α ^ 2 = lam ^ (mc - 1) * (1 - lam) ^ uc) ∧
    (L % 2 = 1 ∧ mwLastBit L b = false →
      ∃ α : ℝ, mwBranch V x L b ψ = (α : ℂ) • w0 ∧ 1 ≤ uc ∧
        α ^ 2 = lam ^ mc * (1 - lam) ^ (uc - 1)) := by
  set m := V.width x.length
  set U := Circuit.eval (Circuit.ofCodes m (V.gates x.length))
  set Udag := Circuit.eval (Circuit.ofCodes m (V.gates x.length).reverse)
  set Pacc := projOutcomes (fun y : Fin m → Bool => y ⟨0, V.width_pos x.length⟩ = true)
  set Pacc0 := projOutcomes (fun y : Fin m → Bool => y ⟨0, V.width_pos x.length⟩ = false)
  set P0 := projOutcomes (fun y : Fin m → Bool =>
      decide (AgreeOff (V.witnessQubits x.length) y (inputState m x)) = true)
  set P00 := projOutcomes (fun y : Fin m → Bool =>
      decide (AgreeOff (V.witnessQubits x.length) y (inputState m x)) = false)
  set v0 := embedState (V.witnessQubits x.length) (inputState m x) ψ
  set w1 := Pacc (U v0)
  set w0 := Pacc0 (U v0)
  set vperp := P00 (Udag w1)
  -- Key 4 algebraic identities of the 2D Jordan block
  have hUdagU : ∀ φ : Qubits m, Udag (U φ) = φ :=
    eval_ofCodes_reverse_eval (V.gates x.length)
  have hUUdag : ∀ φ : Qubits m, U (Udag φ) = φ :=
    eval_ofCodes_eval_reverse (V.gates x.length)
  have hw_sum : w1 + w0 = U v0 := by
    ext y
    simp only [w1, w0, Pacc, Pacc0, WithLp.ofLp_add, Pi.add_apply, projOutcomes_apply]
    cases y ⟨0, V.width_pos x.length⟩ <;> simp
  have hP0_v0 : P0 v0 = v0 := by
    ext y
    simp only [P0, v0, projOutcomes_apply, embedState_apply, decide_eq_true_eq]
    split_ifs <;> rfl
  have hP00_v0 : P00 v0 = 0 := by
    ext y
    simp only [P00, v0, projOutcomes_apply, embedState_apply, decide_eq_false_iff_not,
      WithLp.ofLp_zero, Pi.zero_apply]
    split_ifs <;> simp_all
  have hP0_sum : ∀ φ : Qubits m, P0 φ + P00 φ = φ := fun φ => by
    ext y
    simp only [P0, P00, WithLp.ofLp_add, Pi.add_apply, projOutcomes_apply]
    cases decide (AgreeOff (V.witnessQubits x.length) y (inputState m x)) <;> simp
  have hPacc_sum : ∀ φ : Qubits m, Pacc φ + Pacc0 φ = φ := fun φ => by
    ext y
    simp only [Pacc, Pacc0, WithLp.ofLp_add, Pi.add_apply, projOutcomes_apply]
    cases y ⟨0, V.width_pos x.length⟩ <;> simp
  have hP0_Udag_w1 : P0 (Udag w1) = (lam : ℂ) • v0 := by
    rw [projOutcomes_embedState_true]
    have h1 : (embedState (V.witnessQubits x.length) (inputState m x)).toLinearMap.adjoint
        (Udag w1) = (lam : ℂ) • ψ := by
      refine ext_inner_left ℂ fun φ => ?_
      rw [LinearMap.adjoint_inner_right]
      have hUadj : inner ℂ (embedState (V.witnessQubits x.length) (inputState m x) φ) (Udag w1) =
          inner ℂ (U (embedState (V.witnessQubits x.length) (inputState m x) φ)) w1 := by
        rw [← U.inner_map_map, hUUdag]
      change inner ℂ (embedState (V.witnessQubits x.length) (inputState m x) φ) (Udag w1) =
        inner ℂ φ ((lam : ℂ) • ψ)
      rw [hUadj, ← heig]
      exact inner_projOutcomes_eq_inner_acceptOp V x φ ψ
    rw [h1, map_smul]
  have hP0_Udag_w0 : P0 (Udag w0) = ((1 - lam : ℝ) : ℂ) • v0 := by
    have hadd : P0 (Udag w1) + P0 (Udag w0) = v0 := by
      rw [← map_add, ← map_add, hw_sum, hUdagU, hP0_v0]
    rw [hP0_Udag_w1] at hadd
    have : P0 (Udag w0) = v0 - (lam : ℂ) • v0 := eq_sub_of_add_eq' hadd
    rw [this, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hP00_Udag_w0 : P00 (Udag w0) = -vperp := by
    have hadd : P00 (Udag w1) + P00 (Udag w0) = 0 := by
      rw [← map_add, ← map_add, hw_sum, hUdagU, hP00_v0]
    exact eq_neg_of_add_eq_zero_right hadd
  have hU_vperp : U vperp = ((1 - lam : ℝ) : ℂ) • w1 + (-(lam : ℝ) : ℂ) • w0 := by
    have hdecomp : (lam : ℂ) • v0 + vperp = Udag w1 := by
      rw [← hP0_Udag_w1]
      exact hP0_sum (Udag w1)
    have hU : U ((lam : ℂ) • v0 + vperp) = w1 := by
      rw [hdecomp, hUUdag]
    rw [map_add, map_smul, ← hw_sum, smul_add] at hU
    have : U vperp = w1 - ((lam : ℂ) • w1 + (lam : ℂ) • w0) := eq_sub_of_add_eq' hU
    rw [this, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul, neg_smul]
    abel
  have hPacc_w1 : Pacc w1 = w1 := by
    ext y; simp only [w1, Pacc, projOutcomes_apply]; split_ifs <;> simp_all
  have hPacc_w0 : Pacc w0 = 0 := by
    ext y; simp only [w0, Pacc, Pacc0, projOutcomes_apply, WithLp.ofLp_zero, Pi.zero_apply]
    cases y ⟨0, V.width_pos x.length⟩ <;> simp
  have hPacc0_w1 : Pacc0 w1 = 0 := by
    ext y; simp only [w1, Pacc, Pacc0, projOutcomes_apply, WithLp.ofLp_zero, Pi.zero_apply]
    cases y ⟨0, V.width_pos x.length⟩ <;> simp
  have hPacc0_w0 : Pacc0 w0 = w0 := by
    ext y; simp only [w0, Pacc0, projOutcomes_apply]; split_ifs <;> simp_all
  have hPacc_U_vperp : Pacc (U vperp) = ((1 - lam : ℝ) : ℂ) • w1 := by
    rw [hU_vperp, map_add, map_smul, map_smul, hPacc_w1, hPacc_w0, smul_zero, add_zero]
  have hPacc0_U_vperp : Pacc0 (U vperp) = (-(lam : ℝ) : ℂ) • w0 := by
    rw [hU_vperp, map_add, map_smul, map_smul, hPacc0_w1, hPacc0_w0, smul_zero, zero_add]
  -- Induction on L
  induction L with
  | zero =>
    refine ⟨fun _ => ⟨1, ?_, ?_⟩, fun ⟨_, h⟩ => by simp [mwLastBit] at h,
      fun ⟨h, _⟩ => by omega, fun ⟨h, _⟩ => by omega⟩
    · simp [mwBranch]
    · simp [mwMatchCount_zero]
  | succ L ih =>
    set b0 := Fin.init b
    set c := b (Fin.last L)
    have hsnoc : b = Fin.snoc b0 c := (Fin.snoc_init_self b).symm
    have hmc : mwMatchCount (L + 1) b =
        mwMatchCount L b0 + if (c == mwLastBit L b0) = true then 1 else 0 := by
      conv_lhs => rw [hsnoc]
      exact mwMatchCount_snoc L b0 c
    have hlast : mwLastBit (L + 1) b = c := by
      conv_lhs => rw [hsnoc]
      exact mwLastBit_snoc L b0 c
    have hmc_le : mwMatchCount L b0 ≤ L := by
      unfold mwMatchCount
      exact (Finset.card_filter_le _ _).trans (by simp)
    obtain ⟨ih0t, ih0f, ih1t, ih1f⟩ := ih b0
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- L + 1 even (so L odd) and c = true
      rintro ⟨hpar, hc⟩
      have hLodd : L % 2 = 1 := by omega
      have hct : c = true := by rwa [hlast] at hc
      have hbr : mwBranch V x (L + 1) b ψ = P0 (Udag (mwBranch V x L b0 ψ)) := by
        simp only [mwBranch, hLodd, hct, P0, Udag, b0, c]
        rfl
      rw [hbr]
      cases hlb : mwLastBit L b0
      · -- prev was false (w0): mismatch (c = true, prev = false)
        obtain ⟨α, hprev, hu, hα2⟩ := ih1f ⟨hLodd, hlb⟩
        refine ⟨α * (1 - lam), ?_, ?_⟩
        · rw [hprev, map_smul, map_smul, hP0_Udag_w0, smul_smul, Complex.ofReal_mul]
        · have hmc' : mwMatchCount (L + 1) b = mwMatchCount L b0 := by simp [hmc, hct, hlb]
          have huc' : L + 1 - mwMatchCount (L + 1) b = (L - mwMatchCount L b0 - 1) + 2 := by omega
          rw [huc', hmc', pow_add, mul_pow, hα2]
          ring
      · -- prev was true (w1): match (c = true, prev = true)
        obtain ⟨α, hprev, hm1, hα2⟩ := ih1t ⟨hLodd, hlb⟩
        refine ⟨α * lam, ?_, ?_⟩
        · rw [hprev, map_smul, map_smul, hP0_Udag_w1, smul_smul, Complex.ofReal_mul]
        · have hmc' : mwMatchCount (L + 1) b = mwMatchCount L b0 + 1 := by simp [hmc, hct, hlb]
          have hmc1 : mwMatchCount L b0 + 1 = (mwMatchCount L b0 - 1) + 2 := by omega
          have huc' : L + 1 - mwMatchCount (L + 1) b = L - mwMatchCount L b0 := by omega
          rw [huc', hmc', hmc1, pow_add, mul_pow, hα2]
          ring
    · -- L + 1 even (so L odd) and c = false
      rintro ⟨hpar, hc⟩
      have hLodd : L % 2 = 1 := by omega
      have hcf : c = false := by rwa [hlast] at hc
      have hbr : mwBranch V x (L + 1) b ψ = P00 (Udag (mwBranch V x L b0 ψ)) := by
        simp only [mwBranch, hLodd, hcf, P00, Udag, b0, c]
        rfl
      rw [hbr]
      cases hlb : mwLastBit L b0
      · -- prev was false (w0): match (c = false, prev = false)
        obtain ⟨α, hprev, hu, hα2⟩ := ih1f ⟨hLodd, hlb⟩
        refine ⟨-α, ?_, ?_, ?_, ?_⟩
        · rw [hprev, map_smul, map_smul, hP00_Udag_w0, Complex.ofReal_neg, neg_smul, smul_neg]
        · simp [hmc, hcf, hlb]
        · have hmc' : mwMatchCount (L + 1) b = mwMatchCount L b0 + 1 := by simp [hmc, hcf, hlb]
          omega
        · have hmc' : mwMatchCount (L + 1) b = mwMatchCount L b0 + 1 := by simp [hmc, hcf, hlb]
          have huc' : L + 1 - mwMatchCount (L + 1) b - 1 = L - mwMatchCount L b0 - 1 := by omega
          rw [huc', hmc', Nat.add_sub_cancel, neg_sq, hα2]
      · -- prev was true (w1): mismatch (c = false, prev = true)
        obtain ⟨α, hprev, hm1, hα2⟩ := ih1t ⟨hLodd, hlb⟩
        refine ⟨α, ?_, ?_, ?_, ?_⟩
        · rw [hprev, map_smul, map_smul]
        · have hmc' : mwMatchCount (L + 1) b = mwMatchCount L b0 := by simp [hmc, hcf, hlb]
          omega
        · have hmc' : mwMatchCount (L + 1) b = mwMatchCount L b0 := by simp [hmc, hcf, hlb]
          omega
        · have hmc' : mwMatchCount (L + 1) b = mwMatchCount L b0 := by simp [hmc, hcf, hlb]
          have huc' : L + 1 - mwMatchCount (L + 1) b - 1 = L - mwMatchCount L b0 := by omega
          rw [huc', hmc', hα2]
    · -- L + 1 odd (so L even) and c = true
      rintro ⟨hpar, hc⟩
      have hLeven : L % 2 = 0 := by omega
      have hct : c = true := by rwa [hlast] at hc
      have hbr : mwBranch V x (L + 1) b ψ = Pacc (U (mwBranch V x L b0 ψ)) := by
        simp only [mwBranch, hLeven, hct, Pacc, U, b0, c]
        rfl
      rw [hbr]
      cases hlb : mwLastBit L b0
      · -- prev was false (vperp): mismatch (c = true, prev = false)
        obtain ⟨α, hprev, hm1, hu1, hα2⟩ := ih0f ⟨hLeven, hlb⟩
        refine ⟨α * (1 - lam), ?_, ?_, ?_⟩
        · rw [hprev, map_smul, map_smul, hPacc_U_vperp, smul_smul, Complex.ofReal_mul]
        · have hmc' : mwMatchCount (L + 1) b = mwMatchCount L b0 := by simp [hmc, hct, hlb]
          omega
        · have hmc' : mwMatchCount (L + 1) b = mwMatchCount L b0 := by simp [hmc, hct, hlb]
          have huc' : L + 1 - mwMatchCount (L + 1) b = (L - mwMatchCount L b0 - 1) + 2 := by omega
          rw [huc', hmc', pow_add, mul_pow, hα2]
          ring
      · -- prev was true (v0): match (c = true, prev = true)
        obtain ⟨α, hprev, hα2⟩ := ih0t ⟨hLeven, hlb⟩
        refine ⟨α, ?_, ?_, ?_⟩
        · rw [hprev, map_smul, map_smul]
        · simp [hmc, hct, hlb]
        · have hmc' : mwMatchCount (L + 1) b = mwMatchCount L b0 + 1 := by simp [hmc, hct, hlb]
          have huc' : L + 1 - mwMatchCount (L + 1) b = L - mwMatchCount L b0 := by omega
          rw [huc', hmc', Nat.add_sub_cancel, hα2]
    · -- L + 1 odd (so L even) and c = false
      rintro ⟨hpar, hc⟩
      have hLeven : L % 2 = 0 := by omega
      have hcf : c = false := by rwa [hlast] at hc
      have hbr : mwBranch V x (L + 1) b ψ = Pacc0 (U (mwBranch V x L b0 ψ)) := by
        simp only [mwBranch, hLeven, hcf, Pacc0, U, b0, c]
        rfl
      rw [hbr]
      cases hlb : mwLastBit L b0
      · -- prev was false (vperp): match (c = false, prev = false)
        obtain ⟨α, hprev, hm1, hu1, hα2⟩ := ih0f ⟨hLeven, hlb⟩
        refine ⟨-α * lam, ?_, ?_, ?_⟩
        · rw [hprev, map_smul, map_smul, hPacc0_U_vperp, smul_smul]
          congr 1; push_cast; ring
        · have hmc' : mwMatchCount (L + 1) b = mwMatchCount L b0 + 1 := by simp [hmc, hcf, hlb]
          omega
        · have hmc' : mwMatchCount (L + 1) b = mwMatchCount L b0 + 1 := by simp [hmc, hcf, hlb]
          have hmc1 : mwMatchCount L b0 + 1 = (mwMatchCount L b0 - 1) + 2 := by omega
          have huc' : L + 1 - mwMatchCount (L + 1) b - 1 = L - mwMatchCount L b0 - 1 := by omega
          rw [huc', hmc', hmc1, pow_add, mul_pow, neg_sq, hα2]
          ring
      · -- prev was true (v0): mismatch (c = false, prev = true)
        obtain ⟨α, hprev, hα2⟩ := ih0t ⟨hLeven, hlb⟩
        refine ⟨α, ?_, ?_, ?_⟩
        · rw [hprev, map_smul, map_smul]
        · have hmc' : mwMatchCount (L + 1) b = mwMatchCount L b0 := by simp [hmc, hcf, hlb]
          omega
        · have hmc' : mwMatchCount (L + 1) b = mwMatchCount L b0 := by simp [hmc, hcf, hlb]
          have huc' : L + 1 - mwMatchCount (L + 1) b - 1 = L - mwMatchCount L b0 := by omega
          rw [huc', hmc', hα2]

private noncomputable abbrev mwAccProj (V : UniformVerifierFamily) (x : List Bool) (flag : Bool) :
    Qubits (V.width x.length) →ₗ[ℂ] Qubits (V.width x.length) :=
  projOutcomes (fun y : Fin (V.width x.length) → Bool => y ⟨0, V.width_pos x.length⟩ = flag)

private noncomputable abbrev mwOffProj (V : UniformVerifierFamily) (x : List Bool) (flag : Bool) :
    Qubits (V.width x.length) →ₗ[ℂ] Qubits (V.width x.length) :=
  projOutcomes (fun y : Fin (V.width x.length) → Bool =>
    decide (AgreeOff (V.witnessQubits x.length) y (inputState (V.width x.length) x)) = flag)

/-- **Exact branch squared norm on an eigenvector**:
`‖mwBranch V x L b ψ‖^2 = λ^{mwMatchCount L b} * (1 - λ)^{L - mwMatchCount L b}`. -/
theorem norm_sq_mwBranch_eigenvector (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) (hψ : ‖ψ‖ = 1) {lam : ℝ}
    (heig : V.acceptOp x ψ = (lam : ℂ) • ψ) (L : ℕ) (b : Fin L → Bool) :
    ‖mwBranch V x L b ψ‖ ^ 2 = lam ^ mwMatchCount L b * (1 - lam) ^ (L - mwMatchCount L b) := by
  let m := V.width x.length
  let U := Circuit.eval (Circuit.ofCodes m (V.gates x.length))
  let Udag := Circuit.eval (Circuit.ofCodes m (V.gates x.length).reverse)
  let Pacc := mwAccProj V x true
  let Pacc0 := mwAccProj V x false
  let P0 := mwOffProj V x true
  let P00 := mwOffProj V x false
  set v0 := embedState (V.witnessQubits x.length) (inputState m x) ψ
  set w1 := Pacc (U v0)
  set w0 := Pacc0 (U v0)
  set vperp := P00 (Udag w1)
  have hv0_norm : ‖v0‖ ^ 2 = 1 := by
    rw [LinearIsometry.norm_map, hψ, one_pow]
  have hw1_norm : ‖w1‖ ^ 2 = lam := by
    have hre : RCLike.re (inner ℂ ψ (V.acceptOp x ψ)) = lam := by
      rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
      simp
    rw [← hre, V.re_inner_acceptOp, ← V.norm_acceptMap_sq, acceptMap_eq]
    rw [EuclideanSpace.norm_sq_eq, norm_restrictOutcomes_sq, measureProb,
      ← Finset.univ_inter (accepting m), ← Finset.sum_ite_mem Finset.univ (accepting m)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hacc : y ∈ accepting m ↔ y ⟨0, V.width_pos x.length⟩ = true :=
      mem_accepting (V.width_pos x.length)
    simp only [w1, Pacc, projOutcomes_apply, hacc]
    split_ifs <;> simp [U, v0, m]
  have hw0_norm : ‖w0‖ ^ 2 = 1 - lam := by
    have hsum : ‖w1‖ ^ 2 + ‖w0‖ ^ 2 = ‖U v0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [w1, w0, Pacc, Pacc0, projOutcomes_apply]
      cases y ⟨0, V.width_pos x.length⟩ <;> simp
    have hU_norm : ‖U v0‖ ^ 2 = 1 := by
      rw [LinearIsometryEquiv.norm_map, hv0_norm]
    linarith
  have hvperp_norm : ‖vperp‖ ^ 2 = lam * (1 - lam) := by
    have hP0_Udag_w1 : P0 (Udag w1) = (lam : ℂ) • v0 := by
      rw [projOutcomes_embedState_true]
      have h1 : (embedState (V.witnessQubits x.length) (inputState m x)).toLinearMap.adjoint
          (Udag w1) = (lam : ℂ) • ψ := by
        refine ext_inner_left ℂ fun φ => ?_
        rw [LinearMap.adjoint_inner_right]
        have hUadj : inner ℂ (embedState (V.witnessQubits x.length) (inputState m x) φ) (Udag w1) =
            inner ℂ (U (embedState (V.witnessQubits x.length) (inputState m x) φ)) w1 := by
          rw [← U.inner_map_map, eval_ofCodes_eval_reverse]
        change inner ℂ (embedState (V.witnessQubits x.length) (inputState m x) φ) (Udag w1) =
          inner ℂ φ ((lam : ℂ) • ψ)
        rw [hUadj, ← heig]
        exact inner_projOutcomes_eq_inner_acceptOp V x φ ψ
      rw [h1, map_smul]
    have hsum : ‖P0 (Udag w1)‖ ^ 2 + ‖vperp‖ ^ 2 = ‖Udag w1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [vperp, P0, P00, projOutcomes_apply]
      cases decide (AgreeOff (V.witnessQubits x.length) y (inputState m x)) <;> simp
    have hUdag_norm : ‖Udag w1‖ ^ 2 = lam := by
      rw [LinearIsometryEquiv.norm_map, hw1_norm]
    have hP0_norm : ‖P0 (Udag w1)‖ ^ 2 = lam ^ 2 := by
      rw [hP0_Udag_w1, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hv0_norm,
        mul_one]
    linarith
  obtain ⟨h0t, h0f, h1t, h1f⟩ := mwBranch_jordan_invariant V x ψ heig L b
  rcases Nat.mod_two_eq_zero_or_one L with hpar | hpar <;> cases hlb : mwLastBit L b
  · obtain ⟨α, hbr, hm1, hu1, hα2⟩ := h0f ⟨hpar, hlb⟩
    rw [hbr, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hvperp_norm, hα2]
    have hm' : mwMatchCount L b = (mwMatchCount L b - 1) + 1 := by omega
    have hu' : L - mwMatchCount L b = (L - mwMatchCount L b - 1) + 1 := by omega
    have hlm : lam ^ mwMatchCount L b = lam ^ (mwMatchCount L b - 1) * lam := by
      conv_lhs => rw [hm']
      exact pow_succ _ _
    have hlu : (1 - lam) ^ (L - mwMatchCount L b) =
        (1 - lam) ^ (L - mwMatchCount L b - 1) * (1 - lam) := by
      conv_lhs => rw [hu']
      exact pow_succ _ _
    rw [hlm, hlu]
    ring
  · obtain ⟨α, hbr, hα2⟩ := h0t ⟨hpar, hlb⟩
    rw [hbr, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hv0_norm, mul_one,
      hα2]
  · obtain ⟨α, hbr, hu1, hα2⟩ := h1f ⟨hpar, hlb⟩
    rw [hbr, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hw0_norm, hα2]
    have hu' : L - mwMatchCount L b = (L - mwMatchCount L b - 1) + 1 := by omega
    have hlu : (1 - lam) ^ (L - mwMatchCount L b) =
        (1 - lam) ^ (L - mwMatchCount L b - 1) * (1 - lam) := by
      conv_lhs => rw [hu']
      exact pow_succ _ _
    rw [hlu]
    ring
  · obtain ⟨α, hbr, hm1, hα2⟩ := h1t ⟨hpar, hlb⟩
    rw [hbr, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hw1_norm, hα2]
    have hm' : mwMatchCount L b = (mwMatchCount L b - 1) + 1 := by omega
    have hlm : lam ^ mwMatchCount L b = lam ^ (mwMatchCount L b - 1) * lam := by
      conv_lhs => rw [hm']
      exact pow_succ _ _
    rw [hlm]
    ring

/-- **Branch orthogonality for orthogonal eigenvectors**: if `ψ₁ ⊥ ψ₂` are eigenvectors of
`V.acceptOp x`, then `mwBranch V x L b ψ₁ ⊥ mwBranch V x L b ψ₂` for every `L` and `b`. -/
theorem inner_mwBranch_eigenvector_of_orth (V : UniformVerifierFamily) (x : List Bool)
    (ψ₁ ψ₂ : Qubits (V.witnessLength x.length))
    {lam₁ lam₂ : ℝ} (heig₁ : V.acceptOp x ψ₁ = (lam₁ : ℂ) • ψ₁)
    (heig₂ : V.acceptOp x ψ₂ = (lam₂ : ℂ) • ψ₂)
    (horth : inner ℂ ψ₁ ψ₂ = 0) (L : ℕ) (b : Fin L → Bool) :
    inner ℂ (mwBranch V x L b ψ₁) (mwBranch V x L b ψ₂) = 0 := by
  let m := V.width x.length
  let U := Circuit.eval (Circuit.ofCodes m (V.gates x.length))
  let Udag := Circuit.eval (Circuit.ofCodes m (V.gates x.length).reverse)
  let Pacc := mwAccProj V x true
  let Pacc0 := mwAccProj V x false
  let P00 := mwOffProj V x false
  set v0₁ := embedState (V.witnessQubits x.length) (inputState m x) ψ₁
  set v0₂ := embedState (V.witnessQubits x.length) (inputState m x) ψ₂
  set w1₁ := Pacc (U v0₁)
  set w1₂ := Pacc (U v0₂)
  set w0₁ := Pacc0 (U v0₁)
  set w0₂ := Pacc0 (U v0₂)
  set vp₁ := P00 (Udag w1₁)
  set vp₂ := P00 (Udag w1₂)
  have hv0_orth : inner ℂ v0₁ v0₂ = 0 := by
    rw [LinearIsometry.inner_map_map, horth]
  have hw1_orth : inner ℂ w1₁ w1₂ = 0 := by
    have hproj : inner ℂ w1₁ w1₂ = inner ℂ (U v0₁) w1₂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [w1₁, w1₂, Pacc, projOutcomes_apply, Pi.star_apply]
      split_ifs <;> simp
    rw [hproj, inner_projOutcomes_eq_inner_acceptOp V x ψ₁ ψ₂, heig₂, inner_smul_right, horth,
      mul_zero]
  have hw0_orth : inner ℂ w0₁ w0₂ = 0 := by
    have hsum : inner ℂ w1₁ w1₂ + inner ℂ w0₁ w0₂ = inner ℂ (U v0₁) (U v0₂) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, dotProduct,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [w1₁, w1₂, w0₁, w0₂, Pacc, Pacc0, projOutcomes_apply, Pi.star_apply]
      cases y ⟨0, V.width_pos x.length⟩ <;> simp
    rw [U.inner_map_map, hv0_orth, hw1_orth, zero_add] at hsum
    exact hsum
  have hvp_orth : inner ℂ vp₁ vp₂ = 0 := by
    set P0 := projOutcomes (fun y : Fin m → Bool =>
        decide (AgreeOff (V.witnessQubits x.length) y (inputState m x)) = true)
    have hP0₁ : P0 (Udag w1₁) = (lam₁ : ℂ) • v0₁ := by
      rw [projOutcomes_embedState_true]
      have h1 : (embedState (V.witnessQubits x.length) (inputState m x)).toLinearMap.adjoint
          (Udag w1₁) = (lam₁ : ℂ) • ψ₁ := by
        refine ext_inner_left ℂ fun φ => ?_
        rw [LinearMap.adjoint_inner_right]
        have hUadj : inner ℂ (embedState (V.witnessQubits x.length) (inputState m x) φ)
            (Udag w1₁) = inner ℂ (U (embedState (V.witnessQubits x.length) (inputState m x) φ))
              w1₁ := by
          rw [← U.inner_map_map, eval_ofCodes_eval_reverse]
        change inner ℂ (embedState (V.witnessQubits x.length) (inputState m x) φ) (Udag w1₁) =
          inner ℂ φ ((lam₁ : ℂ) • ψ₁)
        rw [hUadj, ← heig₁]
        exact inner_projOutcomes_eq_inner_acceptOp V x φ ψ₁
      rw [h1, map_smul]
    have hP0₂ : P0 (Udag w1₂) = (lam₂ : ℂ) • v0₂ := by
      rw [projOutcomes_embedState_true]
      have h2 : (embedState (V.witnessQubits x.length) (inputState m x)).toLinearMap.adjoint
          (Udag w1₂) = (lam₂ : ℂ) • ψ₂ := by
        refine ext_inner_left ℂ fun φ => ?_
        rw [LinearMap.adjoint_inner_right]
        have hUadj : inner ℂ (embedState (V.witnessQubits x.length) (inputState m x) φ)
            (Udag w1₂) = inner ℂ (U (embedState (V.witnessQubits x.length) (inputState m x) φ))
              w1₂ := by
          rw [← U.inner_map_map, eval_ofCodes_eval_reverse]
        change inner ℂ (embedState (V.witnessQubits x.length) (inputState m x) φ) (Udag w1₂) =
          inner ℂ φ ((lam₂ : ℂ) • ψ₂)
        rw [hUadj, ← heig₂]
        exact inner_projOutcomes_eq_inner_acceptOp V x φ ψ₂
      rw [h2, map_smul]
    have hsum : inner ℂ (P0 (Udag w1₁)) (P0 (Udag w1₂)) + inner ℂ vp₁ vp₂ =
        inner ℂ (Udag w1₁) (Udag w1₂) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, dotProduct, dotProduct,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [vp₁, vp₂, P0, P00, projOutcomes_apply, Pi.star_apply]
      cases decide (AgreeOff (V.witnessQubits x.length) y (inputState m x)) <;> simp
    rw [hP0₁, hP0₂, inner_smul_left, inner_smul_right, hv0_orth, mul_zero, mul_zero, zero_add,
      Udag.inner_map_map, hw1_orth] at hsum
    exact hsum
  obtain ⟨h1_0t, h1_0f, h1_1t, h1_1f⟩ := mwBranch_jordan_invariant V x ψ₁ heig₁ L b
  obtain ⟨h2_0t, h2_0f, h2_1t, h2_1f⟩ := mwBranch_jordan_invariant V x ψ₂ heig₂ L b
  rcases Nat.mod_two_eq_zero_or_one L with hpar | hpar <;> cases hlb : mwLastBit L b
  · obtain ⟨α₁, hb₁, _⟩ := h1_0f ⟨hpar, hlb⟩
    obtain ⟨α₂, hb₂, _⟩ := h2_0f ⟨hpar, hlb⟩
    rw [hb₁, hb₂, inner_smul_left, inner_smul_right, hvp_orth, mul_zero, mul_zero]
  · obtain ⟨α₁, hb₁, _⟩ := h1_0t ⟨hpar, hlb⟩
    obtain ⟨α₂, hb₂, _⟩ := h2_0t ⟨hpar, hlb⟩
    rw [hb₁, hb₂, inner_smul_left, inner_smul_right, hv0_orth, mul_zero, mul_zero]
  · obtain ⟨α₁, hb₁, _⟩ := h1_1f ⟨hpar, hlb⟩
    obtain ⟨α₂, hb₂, _⟩ := h2_1f ⟨hpar, hlb⟩
    rw [hb₁, hb₂, inner_smul_left, inner_smul_right, hw0_orth, mul_zero, mul_zero]
  · obtain ⟨α₁, hb₁, _⟩ := h1_1t ⟨hpar, hlb⟩
    obtain ⟨α₂, hb₂, _⟩ := h2_1t ⟨hpar, hlb⟩
    rw [hb₁, hb₂, inner_smul_left, inner_smul_right, hw1_orth, mul_zero, mul_zero]

end JordanBlock

end Papers.arxiv_2411_02602
