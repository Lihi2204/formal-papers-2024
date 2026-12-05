module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import Papers.arxiv_2403_02543.Defs

import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.BitString.Enumeration
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Upper Bounds and Small-Soundness Refutation for General-Alphabet PCPs

This module proves the two complexity-class bounds surrounding Theorem `mipnexp` of
`arXiv:2403.02543`:

1. **Disproof of literal Theorem `mipnexp` for `s < 1 / 64`**: any language in
   `PCPAlphaPoly 1 s 2 (encFin K) encBits` with `1 ≤ K` and `s < 1 / K ^ 2` belongs to
   `coNP encBits`. Combined with `NP ⊆ NEXP` and `¬ (NEXP ⊆ NP)`, this refutes
   `PCPAlphaPoly 1 s 2 (encFin 8) encBits = NEXP encBits` for all `s < 1 / 64`.
2. **Upper bound `PCPAlphaPoly 1 s q (encFin K) encBits ⊆ NEXP encBits`**: for every alphabet
   size `K`, query count `q`, and soundness `s < 1`, via exponential padding
   (`preimage_pad_mem_NEXP`) and consistency-checked transcripts.

## Main results

* `Papers.arxiv_2403_02543.acceptCount_eq_card_fin`:
  `V.acceptCount a pf` expressed as a `Finset` cardinality over `Fin (V.coins a) → Bool`.
* `Papers.arxiv_2403_02543.PCPAlphaPoly_subset_coNP_of_lt`:
  for `1 ≤ K` and `s < 1 / K ^ 2`, `PCPAlphaPoly 1 s 2 (encFin K) encBits ⊆ coNP encBits`.
* `Papers.arxiv_2403_02543.mipnexp_disproof_small_soundness`,
  `Papers.arxiv_2403_02543.mipnexp_ne_of_lt_inv_64`:
  unconditional disproof of `PCPAlphaPoly 1 s 2 (encFin 8) encBits = NEXP encBits` for `s < 1/64`.
* `Papers.arxiv_2403_02543.PCPAlphaPoly_subset_NEXP`:
  `PCPAlphaPoly 1 s q (encFin K) encBits ⊆ NEXP encBits` for all `K, q` and `s < 1`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Complexity Turing.MultiTapeTM
open scoped BigOperators

/-! ### Helper: `acceptCount` as a `Finset` cardinality over `Fin r → Bool` -/

theorem acceptCount_eq_card_fin {α Γ : Type} (V : PCPAlphaVerifier α Γ) (a : α) (pf : ℕ → Γ) :
    V.acceptCount a pf =
      ((Finset.univ : Finset (Fin (V.coins a) → Bool)).filter fun r =>
        V.accepts a pf (List.ofFn r) = true).card := by
  rw [PCPAlphaVerifier.acceptCount_eq]; unfold Cslib.Complexity.acceptCount
  rw [← BitString.countP_enumList (V.coins a) (fun ρ => V.accepts a pf ρ)]

private theorem nodup_enumList (k : ℕ) : (BitString.enumList k).Nodup := by
  rw [BitString.enumList_eq_ofFn, List.nodup_ofFn]
  intro i j h
  exact (BitString.equivFin k).symm.injective (List.ofFn_injective h)

/-! ### Part 1: Disproof of literal `mipnexp` for `s < 1 / 64` -/

/-- Canonical oracle-answer tuple for a query list of length at most `2` using values `c₀, c₁`. -/
def evalTwo {K : ℕ} (qs : List ℕ) (c₀ c₁ : Fin K) : List (Fin K) :=
  if qs.length == 0 then []
  else if qs.length == 1 then [c₀]
  else if qs.length == 2 then
    if qs.getD 0 0 == qs.getD 1 0 then [c₀, c₀] else [c₀, c₁]
  else []

private theorem computableInPolyTime_evalTwo {K : ℕ} (c₀ c₁ : Fin K) :
    ComputableInPolyTime (fun qs : List ℕ => evalTwo qs c₀ c₁)
      (encList encNat) (encList (encFin K)) := by
  have hlen : ComputableInPolyTime (fun qs : List ℕ => qs.length) (encList encNat) encUnary := by
    fun_prop
  have h0 : ComputableInPolyTime (fun qs : List ℕ => qs.length == 0) (encList encNat) encBool :=
    ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 0)
  have h1 : ComputableInPolyTime (fun qs : List ℕ => qs.length == 1) (encList encNat) encBool :=
    ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 1)
  have h2 : ComputableInPolyTime (fun qs : List ℕ => qs.length == 2) (encList encNat) encBool :=
    ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 2)
  have hg0 : ComputableInPolyTime (fun qs : List ℕ => qs.getD 0 0) (encList encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput ComputableInPolyTime.id' (ComputableInPolyTime.const 0) 0
  have hg1 : ComputableInPolyTime (fun qs : List ℕ => qs.getD 1 0) (encList encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput ComputableInPolyTime.id' (ComputableInPolyTime.const 1) 0
  have heq01 : ComputableInPolyTime (fun qs : List ℕ => qs.getD 0 0 == qs.getD 1 0)
      (encList encNat) encBool :=
    ComputableInPolyTime.beq hg0 hg1
  unfold evalTwo
  exact h0.ite' (ComputableInPolyTime.const [])
    (h1.ite' (ComputableInPolyTime.const [c₀])
      (h2.ite' (heq01.ite' (ComputableInPolyTime.const [c₀, c₀])
        (ComputableInPolyTime.const [c₀, c₁]))
        (ComputableInPolyTime.const [])))

private theorem card_filter_fixed_one {M : Finset ℕ} {K : ℕ} (i : M) (c₀ : Fin K) :
    ((Finset.univ : Finset (M → Fin K)).filter fun φ => φ i = c₀).card * K = K ^ M.card := by
  let e : (M → Fin K) ≃ Fin K × ({j : M // j ≠ i} → Fin K) :=
    Equiv.piSplitAt i (fun _ => Fin K)
  have hcard : ((Finset.univ : Finset (M → Fin K)).filter fun φ => φ i = c₀).card =
      Fintype.card ({j : M // j ≠ i} → Fin K) := by
    refine Finset.card_bij (fun φ _ => fun j : {j : M // j ≠ i} => φ j.val)
      (fun _ _ => Finset.mem_univ _)
      (fun φ₁ h₁ φ₂ h₂ heq => by
        funext x
        by_cases hx : x = i
        · subst hx
          exact (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
        · exact congrFun heq ⟨x, hx⟩)
      (fun g _ => ⟨fun x => if h : x = i then c₀ else g ⟨x, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        by funext ⟨x, hx⟩; simp [hx]⟩)
  calc ((Finset.univ : Finset (M → Fin K)).filter fun φ => φ i = c₀).card * K
      = Fintype.card (Fin K) * Fintype.card ({j : M // j ≠ i} → Fin K) := by
          rw [hcard, Fintype.card_fin, mul_comm]
    _ = Fintype.card (Fin K × ({j : M // j ≠ i} → Fin K)) := (Fintype.card_prod _ _).symm
    _ = Fintype.card (M → Fin K) := (Fintype.card_congr e).symm
    _ = K ^ M.card := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

private theorem card_filter_fixed_two {M : Finset ℕ} {K : ℕ} {i j : M} (hij : i ≠ j)
    (c₀ c₁ : Fin K) :
    ((Finset.univ : Finset (M → Fin K)).filter fun φ => φ i = c₀ ∧ φ j = c₁).card * K ^ 2 =
      K ^ M.card := by
  let S := {x : M // x ≠ i ∧ x ≠ j}
  let e : (M → Fin K) ≃ (Fin K × Fin K) × (S → Fin K) :=
    { toFun := fun φ => ((φ i, φ j), fun x => φ x.val)
      invFun := fun p x =>
        if h₁ : x = i then p.1.1
        else if h₂ : x = j then p.1.2
        else p.2 ⟨x, h₁, h₂⟩
      left_inv := fun φ => by
        funext x
        by_cases h₁ : x = i
        · subst h₁; simp
        · by_cases h₂ : x = j
          · subst h₂; simp [h₁]
          · simp [h₁, h₂]
      right_inv := fun p => by
        refine Prod.ext (Prod.ext (by simp) (by simp [hij.symm])) ?_
        funext ⟨x, hx₁, hx₂⟩
        simp [hx₁, hx₂] }
  have hcard : ((Finset.univ : Finset (M → Fin K)).filter fun φ => φ i = c₀ ∧ φ j = c₁).card =
      Fintype.card (S → Fin K) := by
    refine Finset.card_bij (fun φ _ => fun x : S => φ x.val)
      (fun _ _ => Finset.mem_univ _)
      (fun φ₁ h₁ φ₂ h₂ heq => by
        funext x
        by_cases hx₁ : x = i
        · subst hx₁
          exact (Finset.mem_filter.mp h₁).2.1.trans (Finset.mem_filter.mp h₂).2.1.symm
        · by_cases hx₂ : x = j
          · subst hx₂
            exact (Finset.mem_filter.mp h₁).2.2.trans (Finset.mem_filter.mp h₂).2.2.symm
          · exact congrFun heq ⟨x, hx₁, hx₂⟩)
      (fun g _ => ⟨fun x => if h₁ : x = i then c₀ else if h₂ : x = j then c₁ else g ⟨x, h₁, h₂⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hij.symm]⟩,
        by funext ⟨x, hx₁, hx₂⟩; simp [hx₁, hx₂]⟩)
  calc ((Finset.univ : Finset (M → Fin K)).filter fun φ => φ i = c₀ ∧ φ j = c₁).card * K ^ 2
      = Fintype.card (Fin K × Fin K) * Fintype.card (S → Fin K) := by
          rw [hcard, Fintype.card_prod, Fintype.card_fin, sq, mul_comm]
    _ = Fintype.card ((Fin K × Fin K) × (S → Fin K)) := (Fintype.card_prod _ _).symm
    _ = Fintype.card (M → Fin K) := (Fintype.card_congr e).symm
    _ = K ^ M.card := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-- Any language in `PCP_{1, s}[poly(n), 2]_{Fin K}` with `s < 1 / K ^ 2` lies in `coNP`:
if every random string has some locally consistent accepting pair of answers, a uniformly random
oracle is accepted with probability at least `1 / K ^ 2 > s`. -/
theorem PCPAlphaPoly_subset_coNP_of_lt {K : ℕ} (hK : 1 ≤ K) {s : ℝ} (hs : s < 1 / (K : ℝ) ^ 2) :
    PCPAlphaPoly 1 s 2 (encFin K) encBits ⊆ coNP encBits := by
  rintro A ⟨V, k, d, hpt, hV⟩
  rw [mem_coNP, mem_NP]
  let p : Polynomial ℕ := Polynomial.C k * (Polynomial.X + 1) ^ d
  have hp_eval (a : List Bool) : p.eval a.length = k * (a.length + 1) ^ d := by
    simp [p]
  let check : List Bool × List Bool → Bool := fun x =>
    let r := min (k * (x.1.length + 1) ^ d) (V.coins x.1)
    let ρ := x.2.take r
    decide (r ≤ x.2.length) &&
      (List.finRange K).all fun c₀ =>
        (List.finRange K).all fun c₁ =>
          !(V.verdict ((x.1, ρ), evalTwo (V.queries (x.1, ρ)) c₀ c₁))
  have hcheck_pt : ComputableInPolyTime check (encPair encBits encBits) encBool := by
    have ha : ComputableInPolyTime (fun x : List Bool × List Bool => x.1)
        (encPair encBits encBits) encBits := ComputableInPolyTime.fst _ _
    have hw : ComputableInPolyTime (fun x : List Bool × List Bool => x.2)
        (encPair encBits encBits) encBits := ComputableInPolyTime.snd _ _
    have halen : ComputableInPolyTime (fun x : List Bool × List Bool => x.1.length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp ha
    have hpoly : ComputableInPolyTime (fun x : List Bool × List Bool => k * (x.1.length + 1) ^ d)
        (encPair encBits encBits) encUnary := by
      have h1 := ComputableInPolyTime.unary_add' halen (ComputableInPolyTime.const 1)
      have h2 := (ComputableInPolyTime.unary_pow d).comp h1
      exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) h2
    have hcoins : ComputableInPolyTime (fun x : List Bool × List Bool => V.coins x.1)
        (encPair encBits encBits) encNat := hpt.coins.comp ha
    have hr : ComputableInPolyTime
        (fun x : List Bool × List Bool => min (k * (x.1.length + 1) ^ d) (V.coins x.1))
        (encPair encBits encBits) encUnary :=
      ComputableInPolyTime.binary_min_unary.comp (hpoly.prod hcoins)
    have hρ : ComputableInPolyTime
        (fun x : List Bool × List Bool => x.2.take (min (k * (x.1.length + 1) ^ d) (V.coins x.1)))
        (encPair encBits encBits) encBits :=
      ComputableInPolyTime.bitsTakeWithInput hw hr
    have hwlen : ComputableInPolyTime (fun x : List Bool × List Bool => x.2.length)
        (encPair encBits encBits) encUnary :=
      (ComputableInPolyTime.encoding_length encBits).comp hw
    have hle : ComputableInPolyTime
        (fun x : List Bool × List Bool =>
          decide (min (k * (x.1.length + 1) ^ d) (V.coins x.1) ≤ x.2.length))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.unary_le' hr hwlen
    have hqs : ComputableInPolyTime
        (fun x : List Bool × List Bool =>
          V.queries (x.1, x.2.take (min (k * (x.1.length + 1) ^ d) (V.coins x.1))))
        (encPair encBits encBits) (encList encNat) :=
      hpt.queries.comp (ha.prod hρ)
    have hall : ComputableInPolyTime
        (fun x : List Bool × List Bool =>
          (List.finRange K).all fun c₀ =>
            (List.finRange K).all fun c₁ =>
              !(V.verdict ((x.1, x.2.take (min (k * (x.1.length + 1) ^ d) (V.coins x.1))),
                evalTwo (V.queries (x.1, x.2.take (min (k * (x.1.length + 1) ^ d) (V.coins x.1))))
                  c₀ c₁)))
        (encPair encBits encBits) encBool := by
      refine ComputableInPolyTime.allConst (List.finRange K) fun c₀ _ => ?_
      refine ComputableInPolyTime.allConst (List.finRange K) fun c₁ _ => ?_
      have hev := (computableInPolyTime_evalTwo c₀ c₁).comp hqs
      exact ComputableInPolyTime.bool_not.comp (hpt.verdict.comp ((ha.prod hρ).prod hev))
    exact ComputableInPolyTime.bool_and' hle hall
  refine ⟨p, check, hcheck_pt, IsVerifier.of_padding ?_ ?_⟩
  · intro a w _ hchk
    have hr_eq : min (k * (a.length + 1) ^ d) (V.coins a) = V.coins a :=
      Nat.min_eq_right (hV.coins_le a)
    simp only [check, hr_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.not_eq_true'] at hchk
    intro haA
    obtain ⟨pf, hpf⟩ := hV.complete a haA
    have hall_acc := (V.one_le_acceptProb_iff a pf).mp hpf
    let ρ := w.take (V.coins a)
    have hρ_len : ρ.length = V.coins a := by
      simp [ρ, List.length_take, Nat.min_eq_left hchk.1]
    have hacc := hall_acc ρ hρ_len
    have hq_le := hV.length_queries_le a ρ hρ_len
    let qs := V.queries (a, ρ)
    let c₀ : Fin K := pf (qs.getD 0 0)
    let c₁ : Fin K := pf (qs.getD 1 0)
    have hans : PCPAlphaVerifier.answers pf qs = evalTwo qs c₀ c₁ := by
      rcases hqs : qs with _ | ⟨i, _ | ⟨j, _ | ⟨_, _⟩⟩⟩
      · simp [PCPAlphaVerifier.answers_eq, evalTwo]
      · simp [PCPAlphaVerifier.answers_eq, evalTwo, c₀, hqs]
      · simp only [PCPAlphaVerifier.answers_eq, List.map_cons, List.map_nil, evalTwo,
        List.length_cons,
          List.length_nil, Nat.reduceAdd, beq_iff_eq, OfNat.ofNat_ne_zero, ↓reduceIte,
          Nat.reduceEqDiff, List.getD_cons_zero, List.getD_cons_succ, c₀, c₁, hqs]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij]
      · simp [qs, hqs] at hq_le
    have hfalse := hchk.2 c₀ (List.mem_finRange c₀) c₁ (List.mem_finRange c₁)
    simp only [PCPAlphaVerifier.accepts_eq, qs, hans] at hacc
    exact Bool.false_ne_true (hfalse.symm.trans hacc)
  · intro a haNotA
    have hr_eq : min (k * (a.length + 1) ^ d) (V.coins a) = V.coins a :=
      Nat.min_eq_right (hV.coins_le a)
    have hex : ∃ ρ : List Bool, ρ.length = V.coins a ∧
        ∀ c₀ c₁ : Fin K, V.verdict ((a, ρ), evalTwo (V.queries (a, ρ)) c₀ c₁) = false := by
      by_contra hno
      push Not at hno
      let M : Finset ℕ := Finset.univ.biUnion fun r : Fin (V.coins a) → Bool =>
        (V.queries (a, List.ofFn r)).toFinset
      let pfOf : (M → Fin K) → ℕ → Fin K := fun φ i =>
        if h : i ∈ M then φ ⟨i, h⟩ else ⟨0, hK⟩
      have hne_fun : Nonempty (M → Fin K) := ⟨fun _ => ⟨0, hK⟩⟩
      have hrow (r : Fin (V.coins a) → Bool) :
          K ^ M.card ≤
            ((Finset.univ : Finset (M → Fin K)).filter fun φ =>
              V.accepts a (pfOf φ) (List.ofFn r) = true).card * K ^ 2 := by
        obtain ⟨c₀, c₁, hc⟩ := hno (List.ofFn r) List.length_ofFn
        have hc' : V.verdict ((a, List.ofFn r), evalTwo (V.queries (a, List.ofFn r)) c₀ c₁) =
            true := by
          cases hval : V.verdict ((a, List.ofFn r),
              evalTwo (V.queries (a, List.ofFn r)) c₀ c₁)
          · exact absurd hval hc
          · rfl
        have hq_le := hV.length_queries_le a (List.ofFn r) List.length_ofFn
        have hmem_M : ∀ x ∈ V.queries (a, List.ofFn r), x ∈ M := fun x hx =>
          Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, List.mem_toFinset.mpr hx⟩
        generalize hqs : V.queries (a, List.ofFn r) = qs at hc' hq_le hmem_M
        rcases qs with _ | ⟨i, _ | ⟨j, _ | ⟨_, _⟩⟩⟩
        · have hall : (Finset.univ.filter fun φ : M → Fin K =>
              V.accepts a (pfOf φ) (List.ofFn r) = true) = Finset.univ := by
            ext φ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
              PCPAlphaVerifier.accepts_eq, PCPAlphaVerifier.answers_eq, hqs, List.map_nil]
            simpa [evalTwo] using hc'
          rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          have hK2 : 1 ≤ K ^ 2 := by nlinarith
          exact Nat.le_mul_of_pos_right _ (by omega)
        · have hi : i ∈ M := hmem_M i (by simp)
          let i' : M := ⟨i, hi⟩
          have hsub : (Finset.univ.filter fun φ : M → Fin K => φ i' = c₀) ⊆
              (Finset.univ.filter fun φ : M → Fin K =>
                V.accepts a (pfOf φ) (List.ofFn r) = true) := by
            intro φ hφ
            rw [Finset.mem_filter] at hφ ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            simp only [PCPAlphaVerifier.accepts_eq, PCPAlphaVerifier.answers_eq, hqs, List.map_cons,
              List.map_nil, pfOf, hi, ↓reduceDIte]
            rw [hφ.2]
            simpa [evalTwo] using hc'
          calc K ^ M.card
              = (Finset.univ.filter fun φ : M → Fin K => φ i' = c₀).card * K :=
                (card_filter_fixed_one i' c₀).symm
            _ ≤ (Finset.univ.filter fun φ : M → Fin K => φ i' = c₀).card * K ^ 2 :=
                Nat.mul_le_mul_left _ (by nlinarith)
            _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        · have hi : i ∈ M := hmem_M i (by simp)
          have hj : j ∈ M := hmem_M j (by simp)
          let i' : M := ⟨i, hi⟩
          let j' : M := ⟨j, hj⟩
          by_cases hij : i = j
          · subst hij
            have hsub : (Finset.univ.filter fun φ : M → Fin K => φ i' = c₀) ⊆
                (Finset.univ.filter fun φ : M → Fin K =>
                  V.accepts a (pfOf φ) (List.ofFn r) = true) := by
              intro φ hφ
              rw [Finset.mem_filter] at hφ ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              simp only [PCPAlphaVerifier.accepts_eq, PCPAlphaVerifier.answers_eq, hqs,
                List.map_cons,
                List.map_nil, pfOf, hi, ↓reduceDIte]
              rw [hφ.2]
              simpa [evalTwo] using hc'
            calc K ^ M.card
                = (Finset.univ.filter fun φ : M → Fin K => φ i' = c₀).card * K :=
                  (card_filter_fixed_one i' c₀).symm
              _ ≤ (Finset.univ.filter fun φ : M → Fin K => φ i' = c₀).card * K ^ 2 :=
                  Nat.mul_le_mul_left _ (by nlinarith)
              _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
          · have hij' : i' ≠ j' := fun h => hij (congrArg Subtype.val h)
            have hsub : (Finset.univ.filter fun φ : M → Fin K => φ i' = c₀ ∧ φ j' = c₁) ⊆
                (Finset.univ.filter fun φ : M → Fin K =>
                  V.accepts a (pfOf φ) (List.ofFn r) = true) := by
              intro φ hφ
              rw [Finset.mem_filter] at hφ ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              simp only [PCPAlphaVerifier.accepts_eq, PCPAlphaVerifier.answers_eq, hqs,
                List.map_cons,
                List.map_nil, pfOf, hi, hj, ↓reduceDIte]
              rw [hφ.2.1, hφ.2.2]
              simpa [evalTwo, hij] using hc'
            calc K ^ M.card
                = (Finset.univ.filter fun φ : M → Fin K => φ i' = c₀ ∧ φ j' = c₁).card * K ^ 2 :=
                  (card_filter_fixed_two hij' c₀ c₁).symm
              _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        · simp at hq_le
      have htot : 2 ^ V.coins a * K ^ M.card ≤
          (∑ φ : M → Fin K, V.acceptCount a (pfOf φ)) * K ^ 2 := by
        calc 2 ^ V.coins a * K ^ M.card
            = ∑ _r : Fin (V.coins a) → Bool, K ^ M.card := by simp
          _ ≤ ∑ r : Fin (V.coins a) → Bool,
                ((Finset.univ : Finset (M → Fin K)).filter fun φ =>
                  V.accepts a (pfOf φ) (List.ofFn r) = true).card * K ^ 2 :=
                Finset.sum_le_sum fun r _ => hrow r
          _ = (∑ r : Fin (V.coins a) → Bool,
                ((Finset.univ : Finset (M → Fin K)).filter fun φ =>
                  V.accepts a (pfOf φ) (List.ofFn r) = true).card) * K ^ 2 := by
                rw [← Finset.sum_mul]
          _ = (∑ φ : M → Fin K, V.acceptCount a (pfOf φ)) * K ^ 2 := by
                congr 1
                simp_rw [acceptCount_eq_card_fin, Finset.card_filter]
                rw [Finset.sum_comm]
      have hexφ : ∃ φ : M → Fin K, 2 ^ V.coins a ≤ V.acceptCount a (pfOf φ) * K ^ 2 := by
        by_contra hall_lt
        push Not at hall_lt
        have hlt_sum : (∑ φ : M → Fin K, V.acceptCount a (pfOf φ)) * K ^ 2 <
            2 ^ V.coins a * K ^ M.card := by
          rw [Finset.sum_mul]
          calc ∑ φ : M → Fin K, V.acceptCount a (pfOf φ) * K ^ 2
              < ∑ _φ : M → Fin K, 2 ^ V.coins a :=
                Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun φ _ => hall_lt φ
            _ = 2 ^ V.coins a * K ^ M.card := by simp [Nat.mul_comm]
        omega
      obtain ⟨φ, hφ⟩ := hexφ
      have hacc_ge : 1 / (K : ℝ) ^ 2 ≤ V.acceptProb a (pfOf φ) := by
        rw [PCPAlphaVerifier.acceptProb_eq]
        have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
        have h2_pos : (0 : ℝ) < (2 : ℝ) ^ V.coins a := by positivity
        rw [div_le_div_iff₀ hK2_pos h2_pos, one_mul]
        exact_mod_cast hφ
      have hsound := hV.sound a haNotA (pfOf φ)
      linarith
    obtain ⟨ρ, hρ_len, hρ_false⟩ := hex
    refine ⟨ρ, by rw [hp_eval, hρ_len]; exact hV.coins_le a, fun m => ?_⟩
    simp only [check, hr_eq, List.take_left' hρ_len, List.length_append, List.length_replicate,
      hρ_len, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
    exact ⟨Nat.le_add_right _ _, fun c₀ _ c₁ _ => hρ_false c₀ c₁⟩

/-- **Refutation of literal Theorem `mipnexp` for `s < 1 / 64`**: for every soundness parameter
`s < 1 / 64`, `NEXP` is not contained in `PCP_{1, s}[poly(n), 2]_{Fin 8}`. -/
theorem mipnexp_disproof_small_soundness {s : ℝ} (hs : s < 1 / 64) :
    ¬ (NEXP encBits ⊆ PCPAlphaPoly 1 s 2 (encFin 8) encBits) := by
  intro hsub
  have hcoNP : NEXP encBits ⊆ coNP encBits :=
    hsub.trans (PCPAlphaPoly_subset_coNP_of_lt (K := 8) (by norm_num) (by norm_num; linarith))
  have hNP_coNP : NP encBits ⊆ coNP encBits := NP_subset_NEXP.trans hcoNP
  have hcoNP_NP : coNP encBits ⊆ NP encBits := by
    intro B hB
    have hBc : Bᶜ ∈ coNP encBits := hNP_coNP (mem_coNP.mp hB)
    simpa [mem_coNP] using hBc
  exact not_NEXP_subset_NP (hcoNP.trans hcoNP_NP)

/-- Corollary: for every `s < 1 / 64`, `PCP_{1, s}[poly(n), 2]_{Fin 8} ≠ NEXP`. -/
theorem mipnexp_ne_of_lt_inv_64 {s : ℝ} (hs : s < 1 / 64) :
    PCPAlphaPoly 1 s 2 (encFin 8) encBits ≠ NEXP encBits :=
  fun heq => mipnexp_disproof_small_soundness hs heq.symm.subset

/-! ### Part 2: Upper bound `PCPAlphaPoly 1 s q (encFin K) encBits ⊆ NEXP encBits` -/

private def toFinList (K : ℕ) (hK : 1 ≤ K) (ns : List ℕ) : List (Fin K) :=
  ns.map fun v => if h : v < K then ⟨v, h⟩ else ⟨0, hK⟩

private theorem computableInPolyTime_toFinList (K : ℕ) (hK : 1 ≤ K) :
    ComputableInPolyTime (toFinList K hK) (encList encNat) (encList (encFin K)) := by
  have helem : ComputableInPolyTime
      (fun v : ℕ => (if h : v < K then ⟨v, h⟩ else ⟨0, hK⟩ : Fin K)) encNat (encFin K) := by
    have htrunc : ComputableInPolyTime
        (fun v : ℕ => if decide (v < K) = true then v else 0) encNat encNat :=
      (ComputableInPolyTime.binary_lt' ComputableInPolyTime.id'
        (ComputableInPolyTime.const K)).ite' ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
    refine htrunc.of_enc_eq fun v => ?_
    by_cases hv : v < K <;> simp [encFin_apply, hv]
  exact ComputableInPolyTime.map helem

/-- **Unconditional upper bound**: for every finite alphabet `Fin K`, every constant query count
`q`, and every soundness threshold `s < 1`, `PCP_{1, s}[poly(n), q]_{Fin K} ⊆ NEXP`. -/
theorem PCPAlphaPoly_subset_NEXP (K q : ℕ) {s : ℝ} (hs : s < 1) :
    PCPAlphaPoly 1 s q (encFin K) encBits ⊆ NEXP encBits := by
  by_cases hK0 : K = 0
  · subst hK0
    rintro A ⟨V, k, d, -, hV⟩
    have hAempty : A = ∅ := by
      ext a
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ha
      obtain ⟨pf, -⟩ := hV.complete a ha
      exact Fin.elim0 (pf 0)
    rw [hAempty]
    exact NP_subset_NEXP empty_mem_NP
  · have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
    rintro A ⟨V, k, d, hpt, hV⟩
    let Cert := List (List Bool × List ℕ)
    let encCert : Cert ↪ List Bool := encList (encPair encBits (encList encNat))
    let certDecoder : Decoder encCert :=
      Decoder.list (Decoder.pair Decoder.bits (Decoder.list Decoder.nat))
    let checkPadded : List Bool × Cert → Bool := fun p =>
      let a := unframe p.1
      let cert := p.2
      let r := min (k * (a.length + 1) ^ d) (V.coins a)
      decide (V.coins a ≤ k * (a.length + 1) ^ d) &&
        (cert.length == 2 ^ r) &&
        cert.all (fun e =>
          (e.1.length == r) &&
            (e.2.length == (V.queries (a, e.1)).length) &&
            e.2.all (fun v => decide (v < K)) &&
            V.verdict ((a, e.1), toFinList K hK e.2)) &&
        cert.all (fun e => cert.countP (fun e' => e.1 == e'.1) == 1) &&
        cert.all (fun e₁ => cert.all fun e₂ =>
          ((V.queries (a, e₁.1)).zip e₁.2).all fun qv₁ =>
            ((V.queries (a, e₂.1)).zip e₂.2).all fun qv₂ =>
              !(qv₁.1 == qv₂.1) || (qv₁.2 == qv₂.2))
    have hcheck_pt : ComputableInPolyTime checkPadded (encPair encBits encCert) encBool := by
      have ha : ComputableInPolyTime (fun p : List Bool × Cert => unframe p.1)
          (encPair encBits encCert) encBits :=
        ComputableInPolyTime.unframe.comp (ComputableInPolyTime.fst _ _)
      have hcert : ComputableInPolyTime (fun p : List Bool × Cert => p.2)
          (encPair encBits encCert) encCert :=
        ComputableInPolyTime.snd _ _
      have halen : ComputableInPolyTime (fun p : List Bool × Cert => (unframe p.1).length)
          (encPair encBits encCert) encUnary :=
        (ComputableInPolyTime.encoding_length encBits).comp ha
      have hpoly : ComputableInPolyTime
          (fun p : List Bool × Cert => k * ((unframe p.1).length + 1) ^ d)
          (encPair encBits encCert) encUnary := by
        have h1 := ComputableInPolyTime.unary_add' halen (ComputableInPolyTime.const 1)
        have h2 := (ComputableInPolyTime.unary_pow d).comp h1
        exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k) h2
      have hcoins : ComputableInPolyTime (fun p : List Bool × Cert => V.coins (unframe p.1))
          (encPair encBits encCert) encNat := hpt.coins.comp ha
      have hr : ComputableInPolyTime
          (fun p : List Bool × Cert => min (k * ((unframe p.1).length + 1) ^ d)
            (V.coins (unframe p.1)))
          (encPair encBits encCert) encUnary :=
        ComputableInPolyTime.binary_min_unary.comp (hpoly.prod hcoins)
      have hc1 : ComputableInPolyTime
          (fun p : List Bool × Cert => decide (V.coins (unframe p.1) ≤
            k * ((unframe p.1).length + 1) ^ d))
          (encPair encBits encCert) encBool :=
        ComputableInPolyTime.binary_le.comp
          (hcoins.prod (ComputableInPolyTime.unary_to_binary.comp hpoly))
      have hclen : ComputableInPolyTime (fun p : List Bool × Cert => p.2.length)
          (encPair encBits encCert) encNat :=
        (ComputableInPolyTime.length_list_binary (encPair encBits (encList encNat))).comp hcert
      have h2r : ComputableInPolyTime
          (fun p : List Bool × Cert =>
            2 ^ min (k * ((unframe p.1).length + 1) ^ d) (V.coins (unframe p.1)))
          (encPair encBits encCert) encNat :=
        ComputableInPolyTime.binary_two_pow.comp hr
      have hc2 : ComputableInPolyTime
          (fun p : List Bool × Cert =>
            p.2.length == 2 ^ min (k * ((unframe p.1).length + 1) ^ d) (V.coins (unframe p.1)))
          (encPair encBits encCert) encBool :=
        ComputableInPolyTime.beq hclen h2r
      have hc3 : ComputableInPolyTime
          (fun p : List Bool × Cert =>
            p.2.all fun e =>
              (e.1.length == min (k * ((unframe p.1).length + 1) ^ d) (V.coins (unframe p.1))) &&
                (e.2.length == (V.queries (unframe p.1, e.1)).length) &&
                e.2.all (fun v => decide (v < K)) &&
                V.verdict ((unframe p.1, e.1), toFinList K hK e.2))
          (encPair encBits encCert) encBool := by
        let encEntry := encPair encBits (encList encNat)
        refine ComputableInPolyTime.allWithInput hcert ?_
        have hp : ComputableInPolyTime (fun z : (List Bool × Cert) × (List Bool × List ℕ) => z.1)
            (encPair (encPair encBits encCert) encEntry) (encPair encBits encCert) :=
          ComputableInPolyTime.fst _ _
        have he : ComputableInPolyTime (fun z : (List Bool × Cert) × (List Bool × List ℕ) => z.2)
            (encPair (encPair encBits encCert) encEntry) encEntry :=
          ComputableInPolyTime.snd _ _
        have he1 : ComputableInPolyTime (fun z : (List Bool × Cert) × (List Bool × List ℕ) => z.2.1)
            (encPair (encPair encBits encCert) encEntry) encBits :=
          (ComputableInPolyTime.fst _ _).comp he
        have he2 : ComputableInPolyTime (fun z : (List Bool × Cert) × (List Bool × List ℕ) => z.2.2)
            (encPair (encPair encBits encCert) encEntry) (encList encNat) :=
          (ComputableInPolyTime.snd _ _).comp he
        have ha' := ha.comp hp
        have hr' := hr.comp hp
        have hqs' := hpt.queries.comp (ha'.prod he1)
        have h1 := ComputableInPolyTime.unary_beq
          ((ComputableInPolyTime.encoding_length encBits).comp he1) hr'
        have hlenNat : ComputableInPolyTime (fun l : List ℕ => l.length)
            (encList encNat) encUnary := by fun_prop
        have h2 := ComputableInPolyTime.unary_beq (hlenNat.comp he2) (hlenNat.comp hqs')
        have h3 := ComputableInPolyTime.allWithInput (test := fun _ v => decide (v < K)) he2
          (ComputableInPolyTime.binary_lt' (ComputableInPolyTime.snd _ _)
            (ComputableInPolyTime.const K))
        have h4 := hpt.verdict.comp
          ((ha'.prod he1).prod ((computableInPolyTime_toFinList K hK).comp he2))
        exact ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4
      have hc4 : ComputableInPolyTime
          (fun p : List Bool × Cert =>
            p.2.all fun e => p.2.countP (fun e' => e.1 == e'.1) == 1)
          (encPair encBits encCert) encBool := by
        let encEntry := encPair encBits (encList encNat)
        refine ComputableInPolyTime.allWithInput hcert ?_
        have hcert' := hcert.comp (ComputableInPolyTime.fst (encPair encBits encCert) encEntry)
        have htest : ComputableInPolyTime
            (fun q : ((List Bool × Cert) × (List Bool × List ℕ)) × (List Bool × List ℕ) =>
              q.1.2.1 == q.2.1)
            (encPair (encPair (encPair encBits encCert) encEntry) encEntry) encBool := by
          have hl : ComputableInPolyTime
              (fun q : ((List Bool × Cert) × (List Bool × List ℕ)) × (List Bool × List ℕ) =>
                q.1.2.1)
              (encPair (encPair (encPair encBits encCert) encEntry) encEntry) encBits :=
            (ComputableInPolyTime.fst encBits (encList encNat)).comp
              ((ComputableInPolyTime.snd (encPair encBits encCert) encEntry).comp
                (ComputableInPolyTime.fst _ _))
          have hr_q : ComputableInPolyTime
              (fun q : ((List Bool × Cert) × (List Bool × List ℕ)) × (List Bool × List ℕ) =>
                q.2.1)
              (encPair (encPair (encPair encBits encCert) encEntry) encEntry) encBits :=
            (ComputableInPolyTime.fst encBits (encList encNat)).comp
              (ComputableInPolyTime.snd _ _)
          exact ComputableInPolyTime.beq hl hr_q
        have hcnt := ComputableInPolyTime.countPWithInput
          (test := fun (q : (List Bool × Cert) × (List Bool × List ℕ))
            (e' : List Bool × List ℕ) => q.2.1 == e'.1) hcert' htest
        exact ComputableInPolyTime.unary_beq hcnt (ComputableInPolyTime.const 1)
      have hc5 : ComputableInPolyTime
          (fun p : List Bool × Cert =>
            p.2.all fun e₁ => p.2.all fun e₂ =>
              ((V.queries (unframe p.1, e₁.1)).zip e₁.2).all fun qv₁ =>
                ((V.queries (unframe p.1, e₂.1)).zip e₂.2).all fun qv₂ =>
                  !(qv₁.1 == qv₂.1) || (qv₁.2 == qv₂.2))
          (encPair encBits encCert) encBool := by
        let encEntry := encPair encBits (encList encNat)
        let encQV := encPair encNat encNat
        have hpairCheck : ComputableInPolyTime
            (fun z : List (ℕ × ℕ) × List (ℕ × ℕ) =>
              z.1.all fun qv₁ => z.2.all fun qv₂ => !(qv₁.1 == qv₂.1) || (qv₁.2 == qv₂.2))
            (encPair (encList encQV) (encList encQV)) encBool := by
          let encLQV := encList encQV
          refine ComputableInPolyTime.allWithInput
            (ComputableInPolyTime.fst encLQV encLQV) ?_
          refine ComputableInPolyTime.allWithInput
            ((ComputableInPolyTime.snd encLQV encLQV).comp
              (ComputableInPolyTime.fst (encPair encLQV encLQV) encQV)) ?_
          have hqv1 : ComputableInPolyTime
              (fun q : ((List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.1.2)
              (encPair (encPair (encPair encLQV encLQV) encQV) encQV) encQV :=
            (ComputableInPolyTime.snd (encPair encLQV encLQV) encQV).comp
              (ComputableInPolyTime.fst (encPair (encPair encLQV encLQV) encQV) encQV)
          have hqv2 : ComputableInPolyTime
              (fun q : ((List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) => q.2)
              (encPair (encPair (encPair encLQV encLQV) encQV) encQV) encQV :=
            ComputableInPolyTime.snd (encPair (encPair encLQV encLQV) encQV) encQV
          have heq1 := ComputableInPolyTime.beq
            ((ComputableInPolyTime.fst encNat encNat).comp hqv1)
            ((ComputableInPolyTime.fst encNat encNat).comp hqv2)
          have heq2 := ComputableInPolyTime.beq
            ((ComputableInPolyTime.snd encNat encNat).comp hqv1)
            ((ComputableInPolyTime.snd encNat encNat).comp hqv2)
          exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp heq1) heq2
        refine ComputableInPolyTime.allWithInput hcert ?_
        have hcert1 := hcert.comp (ComputableInPolyTime.fst (encPair encBits encCert) encEntry)
        refine ComputableInPolyTime.allWithInput hcert1 ?_
        let encPair1 := encPair (encPair encBits encCert) encEntry
        have hp2 := (ComputableInPolyTime.fst (encPair encBits encCert) encEntry).comp
          (ComputableInPolyTime.fst encPair1 encEntry)
        have ha2 := ha.comp hp2
        have he1 := (ComputableInPolyTime.snd (encPair encBits encCert) encEntry).comp
          (ComputableInPolyTime.fst encPair1 encEntry)
        have he2 := ComputableInPolyTime.snd encPair1 encEntry
        have hz1 := (ComputableInPolyTime.zip encNat encNat).comp
          ((hpt.queries.comp (ha2.prod ((ComputableInPolyTime.fst encBits (encList encNat)).comp
            he1))).prod ((ComputableInPolyTime.snd encBits (encList encNat)).comp he1))
        have hz2 := (ComputableInPolyTime.zip encNat encNat).comp
          ((hpt.queries.comp (ha2.prod ((ComputableInPolyTime.fst encBits (encList encNat)).comp
            he2))).prod ((ComputableInPolyTime.snd encBits (encList encNat)).comp he2))
        exact hpairCheck.comp (hz1.prod hz2)
      exact ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3) hc4) hc5
    let B : Set (List Bool) := {x | ∃ cert : Cert, (encCert cert).length ≤ x.length ∧
      checkPadded (x, cert) = true}
    have hB_NP : B ∈ NP encBits := by
      let checkB : List Bool × Cert → Bool := fun p =>
        decide ((encCert p.2).length ≤ p.1.length) && checkPadded p
      have hcheckB_pt : ComputableInPolyTime checkB (encPair encBits encCert) encBool := by
        have hl1 := (ComputableInPolyTime.encoding_length encCert).comp
          (ComputableInPolyTime.snd encBits encCert)
        have hl2 := (ComputableInPolyTime.encoding_length encBits).comp
          (ComputableInPolyTime.fst encBits encCert)
        exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.unary_le' hl1 hl2) hcheck_pt
      refine mem_NP_of_check certDecoder (p := Polynomial.X) hcheckB_pt ?_ ?_
      · intro x cert hchk
        simp only [checkB, Bool.and_eq_true, decide_eq_true_eq] at hchk
        exact ⟨cert, hchk.1, hchk.2⟩
      · rintro x ⟨cert, hlen, hchk⟩
        refine ⟨cert, ?_, by simpa using hlen⟩
        simp only [checkB, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hlen, hchk⟩
    let entryBound (n : ℕ) : ℕ := 2 * (k * (n + 1) ^ d) + 1 + q * (2 * K.size + 1)
    let f (n : ℕ) : ℕ := k * (n + 1) ^ d + (2 * entryBound n + 1) + n
    have hf : ComputableInPolyTime f encUnary encUnary := by
      have h1 : ComputableInPolyTime (fun n : ℕ => k * (n + 1) ^ d) encUnary encUnary := by
        have ha1 := ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
          (ComputableInPolyTime.const 1)
        exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const k)
          ((ComputableInPolyTime.unary_pow d).comp ha1)
      have h2 : ComputableInPolyTime entryBound encUnary encUnary := by
        unfold entryBound
        exact ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) h1)
            (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.const (q * (2 * K.size + 1)))
      unfold f
      exact ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add' h1
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) h2)
            (ComputableInPolyTime.const 1)))
        ComputableInPolyTime.id'
    have hnf : ∀ n, n ≤ f n := fun n => by simp [f]
    let g (a : List Bool) : List Bool := frame a ++ List.replicate (2 ^ f a.length) true
    have hpre : A = g ⁻¹' B := by
      ext a
      simp only [Set.mem_preimage, B, Set.mem_ofPred_eq]
      have hunf : unframe (g a) = a := by simp [g, unframe_frame_append]
      have hmin : min (k * (a.length + 1) ^ d) (V.coins a) = V.coins a :=
        Nat.min_eq_right (hV.coins_le a)
      constructor
      · intro haA
        obtain ⟨pf, hpf⟩ := hV.complete a haA
        have hall_acc := (V.one_le_acceptProb_iff a pf).mp hpf
        let cert : Cert := (BitString.enumList (V.coins a)).map fun ρ =>
          (ρ, (V.queries (a, ρ)).map fun i => (pf i).val)
        have hcert_len : cert.length = 2 ^ V.coins a := by
          simp [cert, BitString.length_enumList]
        have hnodup_fst : (cert.map Prod.fst).Nodup := by
          have hfst : cert.map Prod.fst = BitString.enumList (V.coins a) := by
            simp [cert, List.map_map, Function.comp_def]
          rw [hfst]
          exact nodup_enumList _
        have hlen_bound : (encCert cert).length ≤ (g a).length := by
          have hentry : ∀ e ∈ cert, (encPair encBits (encList encNat) e).length ≤
              entryBound a.length := by
            intro e he
            obtain ⟨ρ, hρ_mem, rfl⟩ := List.mem_map.mp he
            have hρ_len : ρ.length = V.coins a := (BitString.mem_enumList.mp hρ_mem)
            have hq_le := hV.length_queries_le a ρ hρ_len
            have hans_len :
                (encList encNat ((V.queries (a, ρ)).map fun i => (pf i).val)).length ≤
                  q * (2 * K.size + 1) := by
              refine (length_encList_le encNat _ (b := K.size) fun v hv => ?_).trans ?_
              · simp only [List.mem_map] at hv
                obtain ⟨i, -, rfl⟩ := hv
                rw [length_encNat_eq_size]
                exact Nat.size_le_size (pf i).isLt.le
              · rw [List.length_map]
                exact Nat.mul_le_mul_right _ hq_le
            simp only [length_encPair, encBits_apply, hρ_len, entryBound]
            have hcr := hV.coins_le a
            omega
          have htot := length_encList_le (encPair encBits (encList encNat)) cert hentry
          have hm_le : 2 * entryBound a.length + 1 ≤ 2 ^ (2 * entryBound a.length + 1) :=
            (Nat.lt_two_pow_self (n := 2 * entryBound a.length + 1)).le
          have hcr := hV.coins_le a
          calc (encCert cert).length
              ≤ cert.length * (2 * entryBound a.length + 1) := htot
            _ = 2 ^ V.coins a * (2 * entryBound a.length + 1) := by rw [hcert_len]
            _ ≤ 2 ^ (k * (a.length + 1) ^ d) * 2 ^ (2 * entryBound a.length + 1) :=
                Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hcr) hm_le
            _ = 2 ^ (k * (a.length + 1) ^ d + (2 * entryBound a.length + 1)) :=
                (Nat.pow_add 2 _ _).symm
            _ ≤ 2 ^ f a.length := Nat.pow_le_pow_right (by norm_num) (by simp [f])
            _ ≤ (g a).length := by simp [g]
        refine ⟨cert, hlen_bound, ?_⟩
        simp only [checkPadded, hunf, hmin, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
          List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        refine ⟨⟨⟨⟨hV.coins_le a, hcert_len⟩, ?_⟩, ?_⟩, ?_⟩
        · intro e he
          obtain ⟨ρ, hρ_mem, rfl⟩ := List.mem_map.mp he
          have hρ_len : ρ.length = V.coins a := BitString.mem_enumList.mp hρ_mem
          refine ⟨⟨⟨hρ_len, by simp⟩, ?_⟩, ?_⟩
          · intro v hv
            simp only [List.mem_map] at hv
            obtain ⟨i, -, rfl⟩ := hv
            exact (pf i).isLt
          · have htf : toFinList K hK ((V.queries (a, ρ)).map fun i => (pf i).val) =
                PCPAlphaVerifier.answers pf (V.queries (a, ρ)) := by
              simp only [toFinList, PCPAlphaVerifier.answers_eq, List.map_map]
              refine List.map_congr_left fun i _ => ?_
              simp [(pf i).isLt]
            rw [htf]
            exact hall_acc ρ hρ_len
        · intro e he
          have hcomm : (fun e' : List Bool × List ℕ => e.1 == e'.1) =
              (fun r : List Bool => r == e.1) ∘ Prod.fst := by
            funext e'; simp only [Function.comp_def]
            rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
          rw [hcomm, ← List.countP_map, ← List.count_eq_countP]
          exact List.count_eq_one_of_mem hnodup_fst (List.mem_map_of_mem he)
        · intro e₁ he₁ e₂ he₂ qv₁ hqv₁ qv₂ hqv₂
          obtain ⟨ρ₁, -, rfl⟩ := List.mem_map.mp he₁
          obtain ⟨ρ₂, -, rfl⟩ := List.mem_map.mp he₂
          have hget₁ : qv₁.2 = (pf qv₁.1).val := by
            obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hqv₁
            simp only [List.length_zip, List.length_map, Nat.min_self] at hi
            simp only [List.getElem_zip, List.getElem_map] at heq
            rw [← heq]
          have hget₂ : qv₂.2 = (pf qv₂.1).val := by
            obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hqv₂
            simp only [List.length_zip, List.length_map, Nat.min_self] at hi
            simp only [List.getElem_zip, List.getElem_map] at heq
            rw [← heq]
          by_cases hqeq : qv₁.1 = qv₂.1
          · exact Or.inr (by rw [hget₁, hget₂, hqeq])
          · exact Or.inl (beq_eq_false_iff_ne.mpr hqeq)
      · rintro ⟨cert, -, hchk⟩
        simp only [checkPadded, hunf, hmin, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
          List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
        obtain ⟨⟨⟨⟨_, hclen⟩, hentry⟩, huniq⟩, hcons⟩ := hchk
        classical
        let pf : ℕ → Fin K := fun idx =>
          if h : ∃ e ∈ cert, ∃ p ∈ (V.queries (a, e.1)).zip e.2, p.1 = idx then
            let e := Classical.choose h
            let he := (Classical.choose_spec h).1
            let p := Classical.choose (Classical.choose_spec h).2
            let hp := (Classical.choose_spec (Classical.choose_spec h).2).1
            have hp2_lt : p.2 < K :=
              (hentry e he).1.2 p.2 (List.of_mem_zip hp).2
            ⟨p.2, hp2_lt⟩
          else ⟨0, hK⟩
        have hpf_agree : ∀ e ∈ cert, ∀ p ∈ (V.queries (a, e.1)).zip e.2,
            (pf p.1).val = p.2 := by
          intro e he p hp
          have hex : ∃ e' ∈ cert, ∃ p' ∈ (V.queries (a, e'.1)).zip e'.2, p'.1 = p.1 :=
            ⟨e, he, p, hp, rfl⟩
          simp only [pf, hex, ↓reduceDIte]
          set e' := Classical.choose hex
          have he' : e' ∈ cert := (Classical.choose_spec hex).1
          set p' := Classical.choose (Classical.choose_spec hex).2
          have hp' : p' ∈ (V.queries (a, e'.1)).zip e'.2 :=
            (Classical.choose_spec (Classical.choose_spec hex).2).1
          have hp'_eq : p'.1 = p.1 := (Classical.choose_spec (Classical.choose_spec hex).2).2
          rcases hcons e' he' e he p' hp' p hp with hne | heqv
          · exact absurd hp'_eq (beq_eq_false_iff_ne.mp hne)
          · exact heqv
        have hacc_entry : ∀ e ∈ cert, V.accepts a pf e.1 = true := by
          intro e he
          have hans : PCPAlphaVerifier.answers pf (V.queries (a, e.1)) = toFinList K hK e.2 := by
            have hlen_eq : (V.queries (a, e.1)).length = e.2.length := (hentry e he).1.1.2.symm
            refine List.ext_getElem (by simp [PCPAlphaVerifier.answers_eq, toFinList, hlen_eq])
              fun j hj₁ hj₂ => ?_
            have hjq : j < (V.queries (a, e.1)).length := by
              simpa [PCPAlphaVerifier.answers_eq] using hj₁
            have hje : j < e.2.length := by omega
            have hmem_zip : ((V.queries (a, e.1))[j], e.2[j]) ∈ (V.queries (a, e.1)).zip e.2 := by
              rw [List.mem_iff_getElem]
              exact ⟨j, by simp [hjq, hje], by simp⟩
            have hag := hpf_agree e he _ hmem_zip
            have hlt : e.2[j] < K := (hentry e he).1.2 _ (List.getElem_mem hje)
            apply Fin.ext
            simpa [PCPAlphaVerifier.answers_eq, toFinList, hlt] using hag
          rw [PCPAlphaVerifier.accepts_eq, hans]
          exact (hentry e he).2
        have hnodup_fst : (cert.map Prod.fst).Nodup := by
          refine List.nodup_iff_count_eq_one.mpr fun ρ hρ => ?_
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp hρ
          have hcomm : (fun e' : List Bool × List ℕ => e'.1 == e.1) =
              fun e' => e.1 == e'.1 := by
            funext e'; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
          rw [List.count_eq_countP, List.countP_map]
          have h1 := huniq e he
          simpa only [Function.comp_def, hcomm] using h1
        have hsub_enum : (cert.map Prod.fst).toFinset ⊆
            (BitString.enumList (V.coins a)).toFinset := by
          intro ρ hρ
          rw [List.mem_toFinset, List.mem_map] at hρ
          obtain ⟨e, he, rfl⟩ := hρ
          rw [List.mem_toFinset, BitString.mem_enumList]
          exact (hentry e he).1.1.1
        have hcard_eq : (cert.map Prod.fst).toFinset.card =
            (BitString.enumList (V.coins a)).toFinset.card := by
          rw [List.toFinset_card_of_nodup hnodup_fst, List.length_map, hclen,
            List.toFinset_card_of_nodup (nodup_enumList _), BitString.length_enumList]
        have hset_eq : (cert.map Prod.fst).toFinset = (BitString.enumList (V.coins a)).toFinset :=
          Finset.eq_of_subset_of_card_le hsub_enum hcard_eq.ge
        have hall_acc : ∀ ρ : List Bool, ρ.length = V.coins a → V.accepts a pf ρ = true := by
          intro ρ hρ
          have hmem : ρ ∈ (cert.map Prod.fst).toFinset := by
            rw [hset_eq, List.mem_toFinset, BitString.mem_enumList]
            exact hρ
          rw [List.mem_toFinset, List.mem_map] at hmem
          obtain ⟨e, he, rfl⟩ := hmem
          exact hacc_entry e he
        have hone : 1 ≤ V.acceptProb a pf := (V.one_le_acceptProb_iff a pf).mpr hall_acc
        by_contra haNotA
        linarith [hV.sound a haNotA pf]
    rw [hpre]
    exact preimage_pad_mem_NEXP hB_NP hf hnf

end Papers.arxiv_2403_02543
