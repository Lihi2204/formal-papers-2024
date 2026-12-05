module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10338.TreePolyFormulaDefs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredBind
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredLoop
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import Mathlib.Tactic.Linarith

/-!
# LogSpace Certificates for Bounded Primes and Arbitrary-Color Rank Compression (§3–§4)

This module proves deterministic logarithmic-space computability for:

1. `nthPrimeSmall_inSpace`: computing the `k`-th prime `nthPrimeSmall k` in work space `O(|k|)`.
2. `colorLtIdx_inSpace`, `colorEqIdx_inSpace`, `isFirstColorIdx_inSpace`, `colorRankIdx_inSpace`,
   `numDistinctColors_inSpace`, `colorIdxOfRank_inSpace`, and
   `sortedDistinctColors_computableInLogSpace`: bit-lexicographic rank compression of arbitrary `ℕ`
   vertex colors on `encColoredGraph` in deterministic logarithmic space.
3. `flatMapRange_list_computableInLogSpace`: streaming `flatMap` over a LogSpace range producing
   an `encList`-encoded list.
-/

public section

namespace Papers.arxiv_2408_10338

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.Complexity

private theorem budget_and {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  budget_finite (encC := encBool) (fun p : Bool × Bool => p.1 && p.2) (budget_prod ha hb)

/-- Streaming `flatMap` over a logspace range producing an `encList`-encoded list. -/
theorem flatMapRange_list_computableInLogSpace {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {m : α → ℕ} {g : ℕ × α → List β}
    (hm : ComputableInSpace m encA encNat fun a => Nat.log2 (encA a).length)
    (hg : ComputableInLogSpace g (encPair encNat encA) (encList encB)) :
    ComputableInLogSpace (fun a => (List.range (m a)).flatMap fun i => g (i, a))
      encA (encList encB) := by
  have hflat := flatMapRange_computableInLogSpace hm hg.encoding_comp
  refine hflat.congr fun a => ?_
  have hrec : ∀ l : List ℕ,
      encList encB (l.flatMap fun i => g (i, a)) =
        l.flatMap fun i => encList encB (g (i, a)) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simp [encList_append, ih]
  exact hrec (List.range (m a))

/-! ### Part 1: Bounded `k`-th Prime in Linear Space `O(|k|)` -/

private def nthPrimeStep (q : ((ℕ × ℕ) × ℕ) × ℕ) : Option ((ℕ × ℕ) × ℕ) :=
  if 0 < q.1.1.1 then
    if PrimeSearch.isPrime q.1.1.2 then
      if q.1.2 = q.2 then none
      else some ((q.1.1.1 - 1, q.1.1.2 + 1), q.1.2 + 1)
    else some ((q.1.1.1 - 1, q.1.1.2 + 1), q.1.2)
  else none

private theorem nthPrimeStep_inSpace :
    ComputableInSpace nthPrimeStep
      (encPair (encPair (encPair encNat encNat) encNat) encNat)
      (encOption (encPair (encPair encNat encNat) encNat))
      fun q => (encPair (encPair encNat encNat) encNat q.1).length + (encNat q.2).length := by
  let encSt := encPair (encPair encNat encNat) encNat
  let S : ((ℕ × ℕ) × ℕ) × ℕ → ℕ := fun q => (encSt q.1).length + (encNat q.2).length
  have hlogQ : (fun q : ((ℕ × ℕ) × ℕ) × ℕ => Nat.log2 (encPair encSt encNat q).length) ≼ S :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encSt encNat q
      have h2 := Nat.log2_le_self (encNat q.2).length
      dsimp only [S] at *; omega⟩
  have hreg : ComputableInSpace (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1) (encPair encSt encNat) encSt S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hk : ComputableInSpace (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2) (encPair encSt encNat) encNat S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.snd _ _) hlogQ
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hfuel := fst' (fst' hreg)
  have hp := snd' (fst' hreg)
  have hcnt := snd' hreg
  have hprime := budget_comp_linear PrimeSearch.isPrime_inSpace hp
  refine (budget_ite (budget_natLt (budget_const 0) hfuel)
    (budget_ite hprime
      (budget_ite (budget_natEq hcnt hk)
        (budget_const (encB := encOption encSt) none)
        (budget_optionSome
          (budget_prod (budget_prod (budget_natPred hfuel) (budget_natSucc hp))
            (budget_natSucc hcnt))))
      (budget_optionSome
        (budget_prod (budget_prod (budget_natPred hfuel) (budget_natSucc hp)) hcnt)))
    (budget_const (encB := encOption encSt) none)).of_enc_eq fun q => ?_
  unfold nthPrimeStep
  by_cases h1 : 0 < q.1.1.1
  · simp only [h1, decide_true, ↓reduceIte]
    cases h2 : PrimeSearch.isPrime q.1.1.2
    · simp [encSt]
    · simp only [↓reduceIte]
      by_cases h3 : q.1.2 = q.2 <;> simp [h3, encSt]
  · simp [h1]

/-- Computing `nthPrimeSmall k` uses space `O(|k|)`. -/
theorem nthPrimeSmall_inSpace :
    ComputableInSpace nthPrimeSmall encNat encNat fun k => (encNat k).length := by
  let encSt := encPair (encPair encNat encNat) encNat
  let S : ℕ → ℕ := fun k => (encNat k).length
  have hid : ComputableInSpace (fun k : ℕ => k) encNat encNat S :=
    of_inO (ComputableInO.of_eq fun _ => rfl)
  have hk2 := budget_natAdd hid (budget_const 2)
  have hfuelInit := budget_natSucc (budget_natMul (budget_const 16) (budget_natMul hk2 hk2))
  have hinit : ComputableInSpace (fun k : ℕ => ((16 * (k + 2) ^ 2 + 1, 2), 0)) encNat encSt S :=
    (budget_prod (budget_prod hfuelInit (budget_const 2)) (budget_const 0)).of_enc_eq fun k => by
      congr 1; simp [sq]
  have htraj : ∀ k : ℕ,
      ∃ (N : ℕ) (tr : ℕ → (ℕ × ℕ) × ℕ),
        tr 0 = ((16 * (k + 2) ^ 2 + 1, 2), 0) ∧
        (∀ j < N, nthPrimeStep (tr j, k) = some (tr (j + 1))) ∧
        nthPrimeStep (tr N, k) = none ∧
        (tr N).1.2 = nthPrimeSmall k ∧
        (∀ j ≤ N, (encSt (tr j)).length + S k ≤ 80 * (S k + 1)) := by
    intro k
    have hgo : ∀ fuel p cnt,
        fuel + p ≤ 16 * (k + 2) ^ 2 + 3 →
        cnt ≤ p →
        ∃ (N : ℕ) (tr : ℕ → (ℕ × ℕ) × ℕ),
          tr 0 = ((fuel, p), cnt) ∧
          (∀ j < N, nthPrimeStep (tr j, k) = some (tr (j + 1))) ∧
          nthPrimeStep (tr N, k) = none ∧
          (tr N).1.2 = nthPrimeSmall.go k fuel p cnt ∧
          (∀ j ≤ N, (tr j).1.1 ≤ 16 * (k + 2) ^ 2 + 3 ∧
            (tr j).1.2 ≤ 16 * (k + 2) ^ 2 + 3 ∧
            (tr j).2 ≤ 16 * (k + 2) ^ 2 + 3) := by
      intro fuel
      induction fuel with
      | zero =>
        intro p cnt hfp hcp
        refine ⟨0, fun _ => ((0, p), cnt), rfl, fun _ h => by omega, by simp [nthPrimeStep],
          by simp [nthPrimeSmall_go_zero], fun _ _ => ⟨by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega⟩⟩
      | succ fuel ih =>
        intro p cnt hfp hcp
        rw [nthPrimeSmall_go_succ]
        cases hp : PrimeSearch.isPrime p with
        | true =>
          by_cases hck : cnt = k
          · refine ⟨0, fun _ => ((fuel + 1, p), cnt), rfl, fun _ h => by omega,
              by simp [nthPrimeStep, hp, hck], by simp [hck],
              fun _ _ => ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩⟩
          · obtain ⟨N', tr', h0', hst', hstop', hval', hbd'⟩ :=
              ih (p + 1) (cnt + 1) (by omega) (by omega)
            let tr (j : ℕ) := if j = 0 then ((fuel + 1, p), cnt) else tr' (j - 1)
            refine ⟨N' + 1, tr, rfl, ?_, ?_, ?_, ?_⟩
            · intro j hj
              rcases Nat.eq_zero_or_pos j with rfl | hjpos
              · simp [tr, nthPrimeStep, hp, hck, h0']
              · simp only [tr, hjpos.ne', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                have hj1 : j - 1 + 1 = j := by omega
                exact hj1 ▸ hst' (j - 1) (by omega)
            · simp only [tr, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hstop'
            · simp only [tr, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hck, ↓reduceIte]
              exact hval'
            · intro j hj
              rcases Nat.eq_zero_or_pos j with rfl | hjpos
              · simp only [tr, ↓reduceIte]; omega
              · simp only [tr, hjpos.ne', ↓reduceIte]; exact hbd' (j - 1) (by omega)
        | false =>
          obtain ⟨N', tr', h0', hst', hstop', hval', hbd'⟩ := ih (p + 1) cnt (by omega) (by omega)
          let tr (j : ℕ) := if j = 0 then ((fuel + 1, p), cnt) else tr' (j - 1)
          refine ⟨N' + 1, tr, rfl, ?_, ?_, ?_, ?_⟩
          · intro j hj
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · simp [tr, nthPrimeStep, hp, h0']
            · simp only [tr, hjpos.ne', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              have hj1 : j - 1 + 1 = j := by omega
              exact hj1 ▸ hst' (j - 1) (by omega)
          · simp only [tr, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact hstop'
          · simp only [tr, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
              Bool.false_eq_true, ↓reduceIte]
            exact hval'
          · intro j hj
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · simp only [tr, ↓reduceIte]; omega
            · simp only [tr, hjpos.ne', ↓reduceIte]; exact hbd' (j - 1) (by omega)
    obtain ⟨N, tr, h0, hst, hstop, hval, hbd⟩ :=
      hgo (16 * (k + 2) ^ 2 + 1) 2 0 (by omega) (by omega)
    refine ⟨N, tr, h0, hst, hstop, hval, fun j hj => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hbd j hj
    have hpoly_len : (encNat (16 * (k + 2) ^ 2 + 3)).length ≤ 2 * (encNat k).length + 10 := by
      have hk_lt : k < 2 ^ k.size := Nat.lt_size_self k
      have hpow1 : k + 2 < 2 ^ (k.size + 2) := by
        have : 1 ≤ 2 ^ k.size := Nat.one_le_two_pow
        rw [pow_succ, pow_succ]; omega
      have hpow2 : (k + 2) ^ 2 < 2 ^ (2 * k.size + 4) := by
        have hsq := Nat.mul_lt_mul'' hpow1 hpow1
        have hexp : 2 ^ (k.size + 2) * 2 ^ (k.size + 2) = 2 ^ (2 * k.size + 4) := by
          rw [← pow_add]; congr 1; omega
        rw [sq]; omega
      have hpow3 : 16 * (k + 2) ^ 2 + 3 < 2 ^ (2 * k.size + 10) := by
        have h64 : 2 ^ (2 * k.size + 10) = 64 * 2 ^ (2 * k.size + 4) := by
          rw [show 2 * k.size + 10 = 6 + (2 * k.size + 4) by omega, pow_add]; norm_num
        have hpos : 1 ≤ 2 ^ (2 * k.size + 4) := Nat.one_le_two_pow
        omega
      simpa [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le.mpr hpow3
    have hb1 := (length_encNat_mono h1).trans hpoly_len
    have hb2 := (length_encNat_mono h2).trans hpoly_len
    have hb3 := (length_encNat_mono h3).trans hpoly_len
    dsimp only [encSt, S]
    simp only [length_encPair]
    omega
  choose N tr h0 hst hstop hval hbd using htraj
  have hloop := ComputableInSpace.loopWith (encA := encNat) (encR := encSt) (S := S)
    tr N hinit nthPrimeStep_inSpace h0 hst hstop (B := fun k => 80 * (S k + 1)) hbd
  exact ((snd' (fst' hloop)).of_enc_eq fun k => congrArg encNat (hval k).symm).weaken
    ⟨86, fun k => by
      have := Nat.log2_le_self (encNat k).length
      dsimp only [S]; omega⟩

/-! ### Part 2: Arbitrary-Color Rank Compression in Deterministic Logarithmic Space -/

/-- Reading `colorAtIdx G cs i` is computable in deterministic logarithmic space on
`encPair encNat encColoredGraph`. -/
theorem colorAtIdx_computableInLogSpace :
    ComputableInLogSpace (fun p : ℕ × (Graph × List ℕ) => colorAtIdx p.2.1 p.2.2 p.1)
      (encPair encNat encColoredGraph) encNat :=
  coloredGraphColorAtIdx_computableInLogSpace

/-- Comparing two vertex colors in `(G, cs)` under `natBitsLt` uses space
`O(|(i, j)| + log |(G, cs)|)`. -/
theorem colorLtIdx_inSpace :
    ComputableInSpace
      (fun p : (ℕ × ℕ) × (Graph × List ℕ) =>
        natBitsLt (colorAtIdx p.2.1 p.2.2 p.1.1) (colorAtIdx p.2.1 p.2.2 p.1.2))
      (encPair (encPair encNat encNat) encColoredGraph) encBool
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encColoredGraph p.2).length :=
  lexLtBits_inSpace colorAtIdx_computableInLogSpace.encoding_comp

/-- Testing equality of two vertex colors in `(G, cs)` uses space
`O(|(i, j)| + log |(G, cs)|)`. -/
theorem colorEqIdx_inSpace :
    ComputableInSpace
      (fun p : (ℕ × ℕ) × (Graph × List ℕ) =>
        decide (colorAtIdx p.2.1 p.2.2 p.1.1 = colorAtIdx p.2.1 p.2.2 p.1.2))
      (encPair (encPair encNat encNat) encColoredGraph) encBool
      fun p => (encPair encNat encNat p.1).length + Nat.log2 (encColoredGraph p.2).length := by
  have hg₁ : ComputableInLogSpace
      (fun p : (ℕ × ℕ) × (Graph × List ℕ) => encNat (colorAtIdx p.2.1 p.2.2 p.1.1))
      (encPair (encPair encNat encNat) encColoredGraph) encBits :=
    colorAtIdx_computableInLogSpace.encoding_comp.comp'
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst encNat encNat).comp' (ComputableInLogSpace.fst _ _))
        (ComputableInLogSpace.snd _ _))
  have hg₂ : ComputableInLogSpace
      (fun p : (ℕ × ℕ) × (Graph × List ℕ) => encNat (colorAtIdx p.2.1 p.2.2 p.1.2))
      (encPair (encPair encNat encNat) encColoredGraph) encBits :=
    colorAtIdx_computableInLogSpace.encoding_comp.comp'
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.snd encNat encNat).comp' (ComputableInLogSpace.fst _ _))
        (ComputableInLogSpace.snd _ _))
  have heq : ComputableInLogSpace
      (fun p : (ℕ × ℕ) × (Graph × List ℕ) =>
        decide (colorAtIdx p.2.1 p.2.2 p.1.1 = colorAtIdx p.2.1 p.2.2 p.1.2))
      (encPair (encPair encNat encNat) encColoredGraph) encBool :=
    (eqBits_computableInLogSpace hg₁ hg₂).congr_fun fun p => by
      simp only [encNat.injective.eq_iff]
  exact heq.inSpace_context ⟨1, fun _ => by simp⟩

private theorem coloredGraph_log2_le (c : Graph × List ℕ) :
    Nat.log2 (encGraph c.1).length ≤ Nat.log2 (encColoredGraph c).length :=
  nat_log2_mono (by simp [encColoredGraph]; omega)

private theorem coloredGraph_pair_log2_le :
    (fun p : ℕ × (Graph × List ℕ) => Nat.log2 (encPair encNat encColoredGraph p).length) ≼
      fun p => (encNat p.1).length + Nat.log2 (encColoredGraph p.2).length :=
  ⟨4, fun p => by have := log2_encPair_le encNat encColoredGraph p; dsimp only; omega⟩

private theorem coloredGraph_vertsLen_inSpace :
    ComputableInSpace (fun p : ℕ × (Graph × List ℕ) => p.2.1.vertices.length)
      (encPair encNat encColoredGraph) encNat
      fun p => (encNat p.1).length + Nat.log2 (encColoredGraph p.2).length := by
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  exact computableInLogSpace_to_inSpace
    (graphVertsLen_inSpace.computableInLogSpace.comp'
      ((ComputableInLogSpace.fst encGraph (encList encNat)).comp'
        (ComputableInLogSpace.snd _ _))) coloredGraph_pair_log2_le
    ⟨cv, fun p => by
      have := hcv p.2.1; have := coloredGraph_log2_le p.2; dsimp only; nlinarith⟩

/-- Testing `isFirstColorIdx G cs j` uses space `O(|j| + log |(G, cs)|)`. -/
theorem isFirstColorIdx_inSpace :
    ComputableInSpace (fun p : ℕ × (Graph × List ℕ) => isFirstColorIdx p.2.1 p.2.2 p.1)
      (encPair encNat encColoredGraph) encBool
      fun p => (encNat p.1).length + Nat.log2 (encColoredGraph p.2).length := by
  let encP := encPair encNat encColoredGraph
  let S : ℕ × (Graph × List ℕ) → ℕ :=
    fun p => (encNat p.1).length + Nat.log2 (encColoredGraph p.2).length
  have hj : ComputableInSpace (fun p : ℕ × (Graph × List ℕ) => p.1) encP encNat S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) coloredGraph_pair_log2_le
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hfirstJ : ComputableInSpace (fun p : ℕ × (Graph × List ℕ) => graphIsFirstVert p.2.1 p.1)
      encP encBool S :=
    (graphIsFirstVert_inSpace.comp_logSpace_context
      (f := fun p : ℕ × (Graph × List ℕ) => (p.1, p.2.1))
      (S := fun c => Nat.log2 (encColoredGraph c).length)
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        ((ComputableInLogSpace.fst encGraph (encList encNat)).comp'
          (ComputableInLogSpace.snd _ _)))
      ⟨1, fun p => by have := coloredGraph_log2_le p.2; dsimp only; omega⟩
      (fun _ => le_rfl)).weaken ⟨2, fun _ => by dsimp only [S]; omega⟩
  have hpred : ComputableInSpace
      (fun q : ℕ × (ℕ × (Graph × List ℕ)) =>
        graphIsFirstVert q.2.2.1 q.1 &&
          decide (colorAtIdx q.2.2.1 q.2.2.2 q.1 = colorAtIdx q.2.2.1 q.2.2.2 q.2.1))
      (encPair encNat encP) encBool fun q => (encNat q.1).length + S q.2 := by
    have hfirstK : ComputableInSpace
        (fun q : ℕ × (ℕ × (Graph × List ℕ)) => graphIsFirstVert q.2.2.1 q.1)
        (encPair encNat encP) encBool fun q => (encNat q.1).length + S q.2 :=
      (graphIsFirstVert_inSpace.comp_logSpace_context
        (f := fun q : ℕ × (ℕ × (Graph × List ℕ)) => (q.1, q.2.2.1))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.fst encGraph (encList encNat)).comp'
            ((ComputableInLogSpace.snd encNat encColoredGraph).comp'
              (ComputableInLogSpace.snd _ _))))
        ⟨1, fun q => by have := coloredGraph_log2_le q.2.2; dsimp only [S]; omega⟩
        (fun p => by
          have := log2_encPair_le encNat encColoredGraph p
          dsimp only [encP, S]; omega)).weaken ⟨4, fun _ => by dsimp only [S]; omega⟩
    have hcolEq : ComputableInSpace
        (fun q : ℕ × (ℕ × (Graph × List ℕ)) =>
          decide (colorAtIdx q.2.2.1 q.2.2.2 q.1 = colorAtIdx q.2.2.1 q.2.2.2 q.2.1))
        (encPair encNat encP) encBool fun q => (encNat q.1).length + S q.2 :=
      (colorEqIdx_inSpace.comp_logSpace_context
        (f := fun q : ℕ × (ℕ × (Graph × List ℕ)) => ((q.1, q.2.1), q.2.2))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.fst encNat encColoredGraph).comp'
              (ComputableInLogSpace.snd _ _)))
          ((ComputableInLogSpace.snd encNat encColoredGraph).comp'
            (ComputableInLogSpace.snd _ _)))
        ⟨4, fun q => by dsimp only [S]; simp only [length_encPair]; omega⟩
        (fun p => by
          have := log2_encPair_le encNat encColoredGraph p
          dsimp only [encP, S]; omega)).weaken ⟨6, fun _ => by dsimp only [S]; omega⟩
    exact budget_and hfirstK hcolEq
  have hany : ComputableInSpace
      (fun p : ℕ × (Graph × List ℕ) =>
        (List.range p.1).any fun k =>
          graphIsFirstVert p.2.1 k &&
            decide (colorAtIdx p.2.1 p.2.2 k = colorAtIdx p.2.1 p.2.2 p.1))
      encP encBool S :=
    (ComputableInSpace.anyWith hj hpred).weaken ⟨6, fun p => by
      have := log2_encPair_le encNat encColoredGraph p
      dsimp only [encP, S]; omega⟩
  exact budget_and hfirstJ (budget_finite (encC := encBool) Bool.not hany)

/-- Computing `colorRankIdx G cs i` uses space `O(|i| + log |(G, cs)|)`. -/
theorem colorRankIdx_inSpace :
    ComputableInSpace (fun p : ℕ × (Graph × List ℕ) => colorRankIdx p.2.1 p.2.2 p.1)
      (encPair encNat encColoredGraph) encNat
      fun p => (encNat p.1).length + Nat.log2 (encColoredGraph p.2).length := by
  let encP := encPair encNat encColoredGraph
  let S : ℕ × (Graph × List ℕ) → ℕ :=
    fun p => (encNat p.1).length + Nat.log2 (encColoredGraph p.2).length
  have hn : ComputableInSpace (fun p : ℕ × (Graph × List ℕ) => p.2.1.vertices.length)
      encP encNat S := coloredGraph_vertsLen_inSpace
  have hpred : ComputableInSpace
      (fun q : ℕ × (ℕ × (Graph × List ℕ)) =>
        isFirstColorIdx q.2.2.1 q.2.2.2 q.1 &&
          natBitsLt (colorAtIdx q.2.2.1 q.2.2.2 q.1) (colorAtIdx q.2.2.1 q.2.2.2 q.2.1))
      (encPair encNat encP) encBool fun q => (encNat q.1).length + S q.2 := by
    have hfc : ComputableInSpace
        (fun q : ℕ × (ℕ × (Graph × List ℕ)) => isFirstColorIdx q.2.2.1 q.2.2.2 q.1)
        (encPair encNat encP) encBool fun q => (encNat q.1).length + S q.2 :=
      (isFirstColorIdx_inSpace.comp_logSpace_context
        (f := fun q : ℕ × (ℕ × (Graph × List ℕ)) => (q.1, q.2.2))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
          ((ComputableInLogSpace.snd encNat encColoredGraph).comp'
            (ComputableInLogSpace.snd _ _)))
        ⟨1, fun _ => by dsimp only [S]; omega⟩
        (fun p => by
          have := log2_encPair_le encNat encColoredGraph p
          dsimp only [encP, S]; omega)).weaken ⟨4, fun _ => by dsimp only [S]; omega⟩
    have hlt : ComputableInSpace
        (fun q : ℕ × (ℕ × (Graph × List ℕ)) =>
          natBitsLt (colorAtIdx q.2.2.1 q.2.2.2 q.1) (colorAtIdx q.2.2.1 q.2.2.2 q.2.1))
        (encPair encNat encP) encBool fun q => (encNat q.1).length + S q.2 :=
      (colorLtIdx_inSpace.comp_logSpace_context
        (f := fun q : ℕ × (ℕ × (Graph × List ℕ)) => ((q.1, q.2.1), q.2.2))
        (S := fun p => 2 * S p + 4)
        (ComputableInLogSpace.pair
          (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
            ((ComputableInLogSpace.fst encNat encColoredGraph).comp'
              (ComputableInLogSpace.snd _ _)))
          ((ComputableInLogSpace.snd encNat encColoredGraph).comp'
            (ComputableInLogSpace.snd _ _)))
        ⟨4, fun q => by dsimp only [S]; simp only [length_encPair]; omega⟩
        (fun p => by
          have := log2_encPair_le encNat encColoredGraph p
          dsimp only [encP, S]; omega)).weaken ⟨6, fun _ => by dsimp only [S]; omega⟩
    exact budget_and hfc hlt
  exact (ComputableInSpace.countWith hn hpred).weaken ⟨6, fun p => by
    have := log2_encPair_le encNat encColoredGraph p
    dsimp only [encP, S]; omega⟩

/-- Computing `numDistinctColors G cs` uses space `O(log |(G, cs)|)`. -/
theorem numDistinctColors_inSpace :
    ComputableInSpace (fun c : Graph × List ℕ => numDistinctColors c.1 c.2)
      encColoredGraph encNat fun c => Nat.log2 (encColoredGraph c).length := by
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogG (c : Graph × List ℕ) :
      Nat.log2 (encGraph c.1).length ≤ Nat.log2 (encColoredGraph c).length :=
    nat_log2_mono (by simp [encColoredGraph]; omega)
  have hn : ComputableInSpace (fun c : Graph × List ℕ => c.1.vertices.length)
      encColoredGraph encNat fun c => Nat.log2 (encColoredGraph c).length :=
    (graphVertsLen_inSpace.computableInLogSpace.comp'
      (ComputableInLogSpace.fst encGraph (encList encNat))).inSpace_of_length_log
      ⟨cv, fun c => by have := hcv c.1; have := hlogG c; nlinarith⟩
  exact (ComputableInSpace.countWith hn isFirstColorIdx_inSpace).weaken
    ⟨2, fun _ => by dsimp only; omega⟩

private def colorIdxOfRankStep (q : ℕ × (ℕ × (Graph × List ℕ))) : Option ℕ :=
  if q.1 < q.2.2.1.vertices.length then
    if isFirstColorIdx q.2.2.1 q.2.2.2 q.1 &&
        decide (colorRankIdx q.2.2.1 q.2.2.2 q.1 = q.2.1) then none
    else some (q.1 + 1)
  else none

private theorem colorIdxOfRankStep_inSpace :
    ComputableInSpace colorIdxOfRankStep
      (encPair encNat (encPair encNat encColoredGraph)) (encOption encNat)
      fun q => (encNat q.1).length +
        ((encNat q.2.1).length + Nat.log2 (encColoredGraph q.2.2).length) := by
  let encP := encPair encNat encColoredGraph
  let S : ℕ × (ℕ × (Graph × List ℕ)) → ℕ :=
    fun q => (encNat q.1).length + ((encNat q.2.1).length + Nat.log2 (encColoredGraph q.2.2).length)
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hlogG (c : Graph × List ℕ) :
      Nat.log2 (encGraph c.1).length ≤ Nat.log2 (encColoredGraph c).length :=
    nat_log2_mono (by simp [encColoredGraph]; omega)
  have hlogQ :
      (fun q : ℕ × (ℕ × (Graph × List ℕ)) => Nat.log2 (encPair encNat encP q).length) ≼ S :=
    ⟨4, fun q => by
      have h1 := log2_encPair_le encNat encP q
      have h2 := log2_encPair_le encNat encColoredGraph q.2
      dsimp only [encP, S] at h1 h2 ⊢; omega⟩
  have hj : ComputableInSpace (fun q : ℕ × (ℕ × (Graph × List ℕ)) => q.1)
      (encPair encNat encP) encNat S :=
    computableInLogSpace_to_inSpace (ComputableInLogSpace.fst _ _) hlogQ
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hk : ComputableInSpace (fun q : ℕ × (ℕ × (Graph × List ℕ)) => q.2.1)
      (encPair encNat encP) encNat S :=
    computableInLogSpace_to_inSpace
      ((ComputableInLogSpace.fst encNat encColoredGraph).comp' (ComputableInLogSpace.snd _ _)) hlogQ
      ⟨1, fun _ => by dsimp only [S]; omega⟩
  have hn : ComputableInSpace (fun q : ℕ × (ℕ × (Graph × List ℕ)) => q.2.2.1.vertices.length)
      (encPair encNat encP) encNat S :=
    computableInLogSpace_to_inSpace
      (graphVertsLen_inSpace.computableInLogSpace.comp'
        ((ComputableInLogSpace.fst encGraph (encList encNat)).comp'
          ((ComputableInLogSpace.snd encNat encColoredGraph).comp'
            (ComputableInLogSpace.snd _ _)))) hlogQ
      ⟨cv, fun q => by have := hcv q.2.2.1; have := hlogG q.2.2; dsimp only [S]; nlinarith⟩
  have hfc : ComputableInSpace
      (fun q : ℕ × (ℕ × (Graph × List ℕ)) => isFirstColorIdx q.2.2.1 q.2.2.2 q.1)
      (encPair encNat encP) encBool S :=
    (isFirstColorIdx_inSpace.comp_logSpace_context
      (f := fun q : ℕ × (ℕ × (Graph × List ℕ)) => (q.1, q.2.2))
      (S := fun p => 2 * ((encNat p.1).length + Nat.log2 (encColoredGraph p.2).length) + 4)
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        ((ComputableInLogSpace.snd encNat encColoredGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨1, fun _ => by dsimp only; omega⟩
      (fun p => by have := log2_encPair_le encNat encColoredGraph p; omega)).weaken
      ⟨4, fun _ => by dsimp only [S]; omega⟩
  have hrk : ComputableInSpace
      (fun q : ℕ × (ℕ × (Graph × List ℕ)) => colorRankIdx q.2.2.1 q.2.2.2 q.1)
      (encPair encNat encP) encNat S :=
    (colorRankIdx_inSpace.comp_logSpace_context
      (f := fun q : ℕ × (ℕ × (Graph × List ℕ)) => (q.1, q.2.2))
      (S := fun p => 2 * ((encNat p.1).length + Nat.log2 (encColoredGraph p.2).length) + 4)
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        ((ComputableInLogSpace.snd encNat encColoredGraph).comp' (ComputableInLogSpace.snd _ _)))
      ⟨1, fun _ => by dsimp only; omega⟩
      (fun p => by have := log2_encPair_le encNat encColoredGraph p; omega)).weaken
      ⟨4, fun _ => by dsimp only [S]; omega⟩
  refine (budget_ite (budget_natLt hj hn)
    (budget_ite (budget_and hfc (budget_natEq hrk hk))
      (budget_const (encB := encOption encNat) none)
      (budget_optionSome (budget_natSucc hj)))
    (budget_const (encB := encOption encNat) none)).of_enc_eq fun q => ?_
  unfold colorIdxOfRankStep
  by_cases h : q.1 < q.2.2.1.vertices.length <;> simp [h]

/-- Computing `colorIdxOfRank G cs k` uses space `O(|k| + log |(G, cs)|)`. -/
theorem colorIdxOfRank_inSpace :
    ComputableInSpace (fun p : ℕ × (Graph × List ℕ) => colorIdxOfRank p.2.1 p.2.2 p.1)
      (encPair encNat encColoredGraph) encNat
      fun p => (encNat p.1).length + Nat.log2 (encColoredGraph p.2).length := by
  let encP := encPair encNat encColoredGraph
  let S : ℕ × (Graph × List ℕ) → ℕ :=
    fun p => (encNat p.1).length + Nat.log2 (encColoredGraph p.2).length
  obtain ⟨cv, hcv⟩ := graphVertsLen_inSpace.length_le
  have hn : ComputableInSpace (fun p : ℕ × (Graph × List ℕ) => p.2.1.vertices.length)
      encP encNat S := coloredGraph_vertsLen_inSpace
  let nsteps (p : ℕ × (Graph × List ℕ)) : ℕ :=
    ((List.range p.2.1.vertices.length).find? fun j =>
      isFirstColorIdx p.2.1 p.2.2 j && decide (colorRankIdx p.2.1 p.2.2 j = p.1)).getD
        p.2.1.vertices.length
  have hinit : ComputableInSpace (fun _ : ℕ × (Graph × List ℕ) => (0 : ℕ)) encP encNat S :=
    budget_const 0
  have hloop := ComputableInSpace.loopWith (encA := encP) (encR := encNat) (S := S)
    (fun (_ : ℕ × (Graph × List ℕ)) j => j) nsteps hinit colorIdxOfRankStep_inSpace (fun _ => rfl)
    (fun p j hj => by
      dsimp only [nsteps] at hj
      unfold colorIdxOfRankStep
      cases hfind : (List.range p.2.1.vertices.length).find? (fun j =>
          isFirstColorIdx p.2.1 p.2.2 j && decide (colorRankIdx p.2.1 p.2.2 j = p.1)) with
      | none =>
        rw [hfind, Option.getD_none] at hj
        have hfalse := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
        simp only [hj, ↓reduceIte, Bool.eq_false_iff.mpr hfalse, Bool.false_eq_true]
      | some k =>
        rw [hfind, Option.getD_some] at hj
        obtain ⟨_, idx, hidx, hget, hmin⟩ := List.find?_eq_some_iff_getElem.mp hfind
        simp only [List.length_range, List.getElem_range] at hidx hget hmin
        subst hget
        have hlt : j < p.2.1.vertices.length := lt_trans hj hidx
        have hfalse : (isFirstColorIdx p.2.1 p.2.2 j &&
            decide (colorRankIdx p.2.1 p.2.2 j = p.1)) = false := by
          have hm := hmin j hj
          cases hb : (isFirstColorIdx p.2.1 p.2.2 j &&
              decide (colorRankIdx p.2.1 p.2.2 j = p.1)) <;> simp_all
        simp only [hlt, ↓reduceIte, hfalse, Bool.false_eq_true])
    (fun p => by
      dsimp only [nsteps]
      unfold colorIdxOfRankStep
      cases hfind : (List.range p.2.1.vertices.length).find? (fun j =>
          isFirstColorIdx p.2.1 p.2.2 j && decide (colorRankIdx p.2.1 p.2.2 j = p.1)) with
      | none => simp
      | some k =>
        obtain ⟨hpred, idx, hidx, hget, _⟩ := List.find?_eq_some_iff_getElem.mp hfind
        simp only [List.length_range, List.getElem_range] at hidx hget
        subst hget
        simp [hidx, hpred])
    (B := fun p => (cv + 4) * (S p + 1))
    (fun p j hj => by
      have hle : j ≤ p.2.1.vertices.length := by
        dsimp only [nsteps] at hj
        cases hfind : (List.range p.2.1.vertices.length).find? (fun j =>
            isFirstColorIdx p.2.1 p.2.2 j && decide (colorRankIdx p.2.1 p.2.2 j = p.1)) with
        | none => rw [hfind, Option.getD_none] at hj; exact hj
        | some k =>
          rw [hfind, Option.getD_some] at hj
          obtain ⟨_, idx, hidx, hget, _⟩ := List.find?_eq_some_iff_getElem.mp hfind
          simp only [List.length_range, List.getElem_range] at hidx hget
          omega
      have h1 := (length_encNat_mono hle).trans (hcv p.2.1)
      have h2 := coloredGraph_log2_le p.2
      dsimp only [S]; nlinarith)
  have hj : ComputableInSpace nsteps encP encNat S := hloop.weaken ⟨cv + 10, fun p => by
    have hlog := log2_encPair_le encNat encColoredGraph p
    dsimp only [encP, S] at hlog ⊢; nlinarith⟩
  refine (budget_ite (budget_natLt hj hn) hj (budget_const 0)).of_enc_eq fun p => ?_
  rw [colorIdxOfRank_eq]
  dsimp only [nsteps]
  congr 1
  by_cases hex : ∃ k, (List.range p.2.1.vertices.length).find? (fun j =>
      isFirstColorIdx p.2.1 p.2.2 j && decide (colorRankIdx p.2.1 p.2.2 j = p.1)) = some k
  · obtain ⟨k, hfind⟩ := hex
    obtain ⟨_, idx, hidx, hget, _⟩ := List.find?_eq_some_iff_getElem.mp hfind
    simp only [List.length_range, List.getElem_range] at hidx hget
    subst hget
    simp [hfind, hidx]
  · have hnone : (List.range p.2.1.vertices.length).find? (fun j =>
        isFirstColorIdx p.2.1 p.2.2 j && decide (colorRankIdx p.2.1 p.2.2 j = p.1)) = none :=
      Option.eq_none_iff_forall_ne_some.mpr fun k hk => hex ⟨k, hk⟩
    simp [hnone]

/-- Streaming the sorted distinct color palette `sortedDistinctColors G cs` is computable in
deterministic logarithmic space. -/
theorem sortedDistinctColors_computableInLogSpace :
    ComputableInLogSpace (fun c : Graph × List ℕ => sortedDistinctColors c.1 c.2)
      encColoredGraph (encList encNat) := by
  let P : ℕ × (Graph × List ℕ) → Bool := fun p => decide (p.1 < numDistinctColors p.2.1 p.2.2)
  have hP : ComputableInLogSpace P (encPair encNat encColoredGraph) encBool :=
    natLt_bound_computableInLogSpace numDistinctColors_inSpace
  have hidxSub : ComputableInLogSpace
      ((fun p : ℕ × (Graph × List ℕ) => colorIdxOfRank p.2.1 p.2.2 p.1) ∘ Subtype.val)
      ((Function.Embedding.subtype (fun p => P p = true)).trans (encPair encNat encColoredGraph))
      encNat :=
    (inSpace_restrict_of_encNat_le numDistinctColors_inSpace colorIdxOfRank_inSpace
      (pred := fun p => P p = true)
      fun p hp => length_encNat_mono (of_decide_eq_true hp).le).computableInLogSpace
  have htrue : ComputableInLogSpace
      ((fun p : ℕ × (Graph × List ℕ) => colorAtIdx p.2.1 p.2.2 (colorIdxOfRank p.2.1 p.2.2 p.1)) ∘
        Subtype.val)
      ((Function.Embedding.subtype (fun p => P p = true)).trans (encPair encNat encColoredGraph))
      encNat :=
    colorAtIdx_computableInLogSpace.comp'
      (ComputableInLogSpace.pair hidxSub
        ((ComputableInLogSpace.snd encNat encColoredGraph).restrict _))
  have hg : ComputableInLogSpace
      (fun p : ℕ × (Graph × List ℕ) =>
        if P p then colorAtIdx p.2.1 p.2.2 (colorIdxOfRank p.2.1 p.2.2 p.1) else 0)
      (encPair encNat encColoredGraph) encNat :=
    ComputableInLogSpace.ite_subtype hP htrue ((ComputableInLogSpace.const 0).restrict _)
  refine (mapRange_computableInLogSpace numDistinctColors_inSpace hg).congr_fun fun c => ?_
  rw [sortedDistinctColors_eq]
  refine List.map_congr_left fun k hk => ?_
  have hlt : k < numDistinctColors c.1 c.2 := List.mem_range.mp hk
  simp [P, hlt]

end Papers.arxiv_2408_10338
