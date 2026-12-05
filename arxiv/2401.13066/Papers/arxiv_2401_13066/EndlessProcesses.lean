module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lenhart K. Schubert, "Predictability and
   Randomness", arXiv:2401.13066 (v1), https://arxiv.org/abs/2401.13066v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13066.Solomonoff

import PaperLib.Computability.AlgorithmicRandomness.Basic
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 5 (Part II): Universal Processes, Endless Processes, and Reduced Encodings

Formalizes universal process existence, the reduced-encoding Solomonoff probability identity, and
the backward direction of Theorem 13 of Lenhart K. Schubert, *Predictability and Randomness*
(`arXiv:2401.13066v1`):

- **Universal Process Existence** (`exists_universalProcess`): there exists a universal process
  `f : List Bool →. List Bool`, providing a non-vacuity witness for the Corollary of Theorem 12.
- **Reduced-Encoding Identity** (`solomonoffPredictor_eq_tsum_reducedEncoding`): replacing process
  encodings by reduced encodings leaves `solomonoffPredictor f y` unchanged.
- **Endless Process Distribution Property**
  (`solomonoffPredictor_isSeqDistribution_of_isEndlessProcess`,
  `isBinaryComputableDist_solomonoffPredictor_of_isEndlessProcess`): for every endless process `f`,
  `solomonoffPredictor f` is a binary-computable sequential probability distribution.

## Source correspondence

- `main.tex`:
  - Existence of universal processes (`main.tex:1719-1723`)
  - Binary-computable distributions and endless processes (`main.tex:1751-1767`)
  - Theorem 13 (`main.tex:1769-1816`)
  - Corollary 1 (`main.tex:1819-1835`)
  - Reduced encodings and identity (`main.tex:1865-1882`)
  - Corollary 2 (`main.tex:1888-1905`)
-/

public section

namespace Papers.arxiv_2401_13066

open Filter Topology
open scoped ENNReal

/-! ### Part 1: Existence of a Universal Process -/

private def isMonoCompatPair (w u : List Bool) (pairs : List (List Bool × List Bool)) : Bool :=
  !(pairs.any fun p ↦ decide (p.1 = w)) &&
    pairs.all fun p ↦ (!decide (p.1 <+: w) || decide (p.2 <+: u)) &&
      (!decide (w <+: p.1) || decide (u <+: p.2))

private lemma isMonoCompatPair_eq_true_iff {w u : List Bool}
    {pairs : List (List Bool × List Bool)} :
    isMonoCompatPair w u pairs = true ↔
      (∀ p ∈ pairs, p.1 ≠ w) ∧
      ∀ p ∈ pairs, (p.1 <+: w → p.2 <+: u) ∧ (w <+: p.1 → u <+: p.2) := by
  simp only [isMonoCompatPair, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    List.all_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp ↦ h1 p hp, fun p hp ↦ ?_⟩
    have h2p := h2 p hp
    exact ⟨fun hw ↦ h2p.1.resolve_left (by simp [hw]),
      fun hw ↦ h2p.2.resolve_left (by simp [hw])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp ↦ h1 p hp, fun p hp ↦ ?_⟩
    constructor
    · by_cases hw : p.1 <+: w <;> [exact Or.inr ((h2 p hp).1 hw); simp [hw]]
    · by_cases hw : w <+: p.1 <;> [exact Or.inr ((h2 p hp).2 hw); simp [hw]]

private def committedStep (i k : ℕ) (prev : List (List Bool × List Bool)) :
    List (List Bool × List Bool) :=
  let ws := Nat.unpair k
  let w := Computability.binaryWordEquiv ws.1
  match Nat.Partrec.Code.evaln ws.2 (Denumerable.ofNat Nat.Partrec.Code i)
      (Encodable.encode w) with
  | none => prev
  | some outCode =>
    let u := (Encodable.decode (α := List Bool) outCode).getD []
    if isMonoCompatPair w u prev then (w, u) :: prev else prev

private def committedPairs (i : ℕ) : ℕ → List (List Bool × List Bool)
  | 0 => []
  | k + 1 => committedStep i k (committedPairs i k)

private lemma committedPairs_mono_list {i m n : ℕ} (hmn : m ≤ n) :
    ∀ {p}, p ∈ committedPairs i m → p ∈ committedPairs i n := by
  induction hmn with
  | refl => intro p hp; exact hp
  | step _ ih =>
    intro p hp
    have hp' := ih hp
    dsimp only [committedPairs, committedStep]
    cases h : Nat.Partrec.Code.evaln _ _ _ with
    | none => exact hp'
    | some _ =>
      dsimp only
      split_ifs <;> [exact List.mem_cons_of_mem _ hp'; exact hp']

private lemma committedPairs_monotone {i k : ℕ} :
    ∀ p ∈ committedPairs i k, ∀ q ∈ committedPairs i k, p.1 <+: q.1 → p.2 <+: q.2 := by
  induction k with
  | zero => intro p hp; simp [committedPairs] at hp
  | succ k ih =>
    dsimp only [committedPairs, committedStep]
    cases h : Nat.Partrec.Code.evaln _ _ _ with
    | none => exact ih
    | some outCode =>
      dsimp only
      split_ifs with hcompat
      · have hcompat' := isMonoCompatPair_eq_true_iff.mp hcompat
        intro p hp q hq hpref
        rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
        · exact List.prefix_refl _
        · exact (hcompat'.2 q hq).2 hpref
        · exact (hcompat'.2 p hp).1 hpref
        · exact ih p hp q hq hpref
      · exact ih

private lemma committedPairs_func {i k : ℕ} :
    ∀ p ∈ committedPairs i k, ∀ q ∈ committedPairs i k, p.1 = q.1 → p.2 = q.2 := by
  intro p hp q hq heq
  have h1 := committedPairs_monotone p hp q hq (heq ▸ List.prefix_refl _)
  have h2 := committedPairs_monotone q hq p hp (heq.symm ▸ List.prefix_refl _)
  exact h1.eq_of_length (le_antisymm h1.length_le h2.length_le)

private lemma primrec_isMonoCompatPair :
    Primrec fun p : (List Bool × List Bool) × List (List Bool × List Bool) ↦
      isMonoCompatPair p.1.1 p.1.2 p.2 := by
  have hp : PrimrecRel (fun a b : List Bool ↦ a <+: b) :=
    ((Primrec.eq.comp Primrec.fst (Primrec.list_take.comp
      (Primrec.list_length.comp Primrec.fst) Primrec.snd)).of_eq
      fun _ ↦ List.prefix_iff_eq_take.symm).primrecRel
  have hneq : PrimrecRel (fun (p : List Bool × List Bool) (w : List Bool) ↦ p.1 ≠ w) :=
    ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).not).primrecRel
  have hnot_any : PrimrecPred fun a : (List Bool × List Bool) × List (List Bool × List Bool) ↦
      ∀ q ∈ a.2, q.1 ≠ a.1.1 :=
    hneq.forall_mem_list.comp Primrec.snd (Primrec.fst.comp Primrec.fst)
  have hcompat : PrimrecPred fun a : (List Bool × List Bool) × List (List Bool × List Bool) ↦
      ∀ q ∈ a.2, (¬ q.1 <+: a.1.1 ∨ q.2 <+: a.1.2) ∧ (¬ a.1.1 <+: q.1 ∨ a.1.2 <+: q.2) := by
    let P : List Bool × List Bool → (List Bool × List Bool) → Prop := fun q wu ↦
      (¬ q.1 <+: wu.1 ∨ q.2 <+: wu.2) ∧ (¬ wu.1 <+: q.1 ∨ wu.2 <+: q.2)
    have hP : PrimrecRel P :=
      ((hp.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).not.or
        (hp.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).and
        ((hp.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).not.or
          (hp.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
    exact hP.forall_mem_list.comp Primrec.snd Primrec.fst
  exact (hnot_any.and hcompat).decide.of_eq fun a ↦ by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, isMonoCompatPair_eq_true_iff, imp_iff_not_or]

private lemma primrec_committedStep :
    Primrec₂ (fun (i : ℕ) (kp : ℕ × List (List Bool × List Bool)) ↦ committedStep i kp.1 kp.2) := by
  refine Primrec₂.mk ?_
  let S := List (List Bool × List Bool)
  let P := ℕ × ℕ × S
  have hfk : Primrec fun p : P ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have hfp : Primrec fun p : P ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hw : Primrec fun p : P ↦ Computability.binaryWordEquiv (Nat.unpair p.2.1).1 :=
    Computability.primrec_binaryWordEquiv.comp (Primrec.fst.comp (Primrec.unpair.comp hfk))
  have hev : Primrec fun p : P ↦
      Nat.Partrec.Code.evaln (Nat.unpair p.2.1).2 (Denumerable.ofNat Nat.Partrec.Code p.1)
        (Encodable.encode (Computability.binaryWordEquiv (Nat.unpair p.2.1).1)) :=
    Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.snd.comp (Primrec.unpair.comp hfk)).pair
        ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)).pair (Primrec.encode.comp hw))
  have hsome : Primrec₂ fun (p : P) (outCode : ℕ) ↦
      let w := Computability.binaryWordEquiv (Nat.unpair p.2.1).1
      let u := (Encodable.decode (α := List Bool) outCode).getD []
      if isMonoCompatPair w u p.2.2 then (w, u) :: p.2.2 else p.2.2 := by
    refine Primrec₂.mk ?_
    have hwp : Primrec fun q : P × ℕ ↦
        Computability.binaryWordEquiv (Nat.unpair q.1.2.1).1 := hw.comp Primrec.fst
    have hup : Primrec fun q : P × ℕ ↦ (Encodable.decode (α := List Bool) q.2).getD [] :=
      Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd) (Primrec.const [])
    have hpp : Primrec fun q : P × ℕ ↦ q.1.2.2 := hfp.comp Primrec.fst
    exact (Primrec.cond (primrec_isMonoCompatPair.comp ((hwp.pair hup).pair hpp))
      (Primrec.list_cons.comp (hwp.pair hup) hpp) hpp).of_eq fun _ ↦ Bool.cond_eq_ite _ _ _
  exact (Primrec.option_casesOn hev hfp hsome).of_eq fun p ↦ by
    dsimp only [committedStep]
    cases Nat.Partrec.Code.evaln _ _ _ <;> rfl

private lemma primrec₂_committedPairs : Primrec₂ committedPairs := by
  let S := List (List Bool × List Bool)
  refine (Primrec.nat_rec (Primrec.const ([] : S)) primrec_committedStep).of_eq fun i k ↦ ?_
  induction k with
  | zero => rfl
  | succ k ih =>
    change Nat.rec [] (fun n IH ↦ committedStep i n IH) (k + 1) = committedPairs i (k + 1)
    dsimp only
    rw [ih]
    rfl

private lemma committedPairs_zero (i : ℕ) : committedPairs i 0 = [] := rfl
private lemma committedPairs_succ (i k : ℕ) :
    committedPairs i (k + 1) = committedStep i k (committedPairs i k) := rfl

private lemma committedStep_def (i k : ℕ) (prev : List (List Bool × List Bool)) :
    committedStep i k prev =
      match Nat.Partrec.Code.evaln (Nat.unpair k).2 (Denumerable.ofNat Nat.Partrec.Code i)
          (Encodable.encode (Computability.binaryWordEquiv (Nat.unpair k).1)) with
      | none => prev
      | some outCode =>
        let w := Computability.binaryWordEquiv (Nat.unpair k).1
        let u := (Encodable.decode (α := List Bool) outCode).getD []
        if isMonoCompatPair w u prev then (w, u) :: prev else prev := rfl

attribute [local irreducible] isMonoCompatPair committedStep committedPairs

private def univLookup (i : ℕ) (w : List Bool) (k : ℕ) : Option (List Bool) :=
  ((committedPairs i k).find? fun p ↦ decide (p.1 = w)).map Prod.snd

private lemma univLookup_eq_some_iff {i : ℕ} {w u : List Bool} {k : ℕ} :
    univLookup i w k = some u ↔ (w, u) ∈ committedPairs i k := by
  dsimp only [univLookup]
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨a, b⟩, hfind, rfl⟩
    have hm := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [decide_eq_true_eq] at hp
    exact hp ▸ hm
  · intro hw
    have hex : ∃ p ∈ committedPairs i k, decide (p.1 = w) = true := ⟨(w, u), hw, by simp⟩
    obtain ⟨⟨a, b⟩, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
    have hm := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [decide_eq_true_eq] at hp
    exact ⟨(a, b), hfind, committedPairs_func (a, b) hm (w, u) hw hp⟩

private lemma primrec_univLookup :
    Primrec fun p : (ℕ × List Bool) × ℕ ↦ univLookup p.1.1 p.1.2 p.2 := by
  dsimp only [univLookup]
  have hcp : Primrec fun p : (ℕ × List Bool) × ℕ ↦ committedPairs p.1.1 p.2 :=
    primrec₂_committedPairs.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  let step : (ℕ × List Bool) × ℕ → (List Bool × List Bool) × Option (List Bool × List Bool) →
      Option (List Bool × List Bool) := fun p qa ↦
    if qa.1.1 = p.1.2 then some qa.1 else qa.2
  have hstep : Primrec₂ step := Primrec₂.mk <| Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)
  have hfind : Primrec fun p : (ℕ × List Bool) × ℕ ↦
      (committedPairs p.1.1 p.2).find? fun q ↦ decide (q.1 = p.1.2) := by
    refine (Primrec.list_foldr hcp (Primrec.const none) hstep).of_eq fun p ↦ ?_
    induction committedPairs p.1.1 p.2 with
    | nil => rfl
    | cons a l ih =>
      dsimp only [List.foldr_cons, step]
      rw [List.find?_cons]
      by_cases h : a.1 = p.1.2
      · simp only [ite_eq_left_iff.mpr (fun hc ↦ absurd h hc), decide_eq_true_eq.mpr h]
      · simp only [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h), decide_eq_false_iff_not.mpr h]
        exact ih
  exact Primrec.option_map hfind (Primrec.snd.comp Primrec.snd).to₂

attribute [local irreducible] univLookup

private def univSimProc (x : List Bool) : Part (List Bool) :=
  match Computability.decodeWithIndex x with
  | none => Part.some []
  | some (i, y) => Nat.rfindOpt fun k ↦ univLookup i y k

private lemma univSimProc_encodeWithIndex (i : ℕ) (y : List Bool) :
    univSimProc (Computability.encodeWithIndex i y) = Nat.rfindOpt fun k ↦ univLookup i y k := by
  simp [univSimProc, Computability.decodeWithIndex_encodeWithIndex]

private lemma isProcess_univSimProc : IsProcess univSimProc := by
  refine isProcess_iff.mpr ⟨?_, ?_⟩
  · have hcomp : Computable Computability.decodeWithIndex :=
      Computability.primrec_decodeWithIndex.to_comp
    have hsearch : Partrec₂ fun (_ : List Bool) (iy : ℕ × List Bool) ↦
        Nat.rfindOpt fun k ↦ univLookup iy.1 iy.2 k :=
      Partrec.to₂ <| Partrec.rfindOpt <|
        (primrec_univLookup.to_comp.comp
          ((Computable.snd.comp Computable.fst).pair Computable.snd)).to₂
    exact (Partrec.optionCasesOn_right hcomp (Computable.const []) hsearch).of_eq fun x ↦ by
      dsimp only [univSimProc]
      cases Computability.decodeWithIndex x <;> rfl
  · intro x y u v hu hv
    cases hdx : Computability.decodeWithIndex x with
    | none =>
      simp only [univSimProc, hdx, Part.mem_some_iff] at hu
      subst hu
      exact List.nil_prefix
    | some iy =>
      obtain ⟨i, px⟩ := iy
      obtain rfl : x = Computability.encodeWithIndex i px :=
        Computability.decodeWithIndex_eq_some_iff.mp hdx
      have hv' : v ∈ Nat.rfindOpt fun k ↦ univLookup i (px ++ y) k := by
        rw [← Computability.encodeWithIndex_nil_append i px, List.append_assoc,
          Computability.encodeWithIndex_nil_append, univSimProc_encodeWithIndex] at hv
        exact hv
      have hu' : u ∈ Nat.rfindOpt fun k ↦ univLookup i px k := by
        simpa [univSimProc, hdx] using hu
      obtain ⟨m, hm⟩ := Nat.rfindOpt_spec hu'
      obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hv'
      rw [Option.mem_def, univLookup_eq_some_iff] at hm hn
      exact committedPairs_monotone (px, u)
        (committedPairs_mono_list (le_max_left m n) hm)
        (px ++ y, v) (committedPairs_mono_list (le_max_right m n) hn)
        (List.prefix_append px y)

private lemma exists_universalProcess_aux : IsUniversalProcess univSimProc := by
  refine isUniversalProcess_iff.mpr ⟨isProcess_univSimProc, fun f hf ↦ ?_⟩
  obtain ⟨hf_rec, hf_mono⟩ := isProcess_iff.mp hf
  let g : ℕ →. ℕ := fun n ↦
    (f ((Encodable.decode (α := List Bool) n).getD [])).map Encodable.encode
  have hg : Nat.Partrec g := by
    rw [← Partrec.nat_iff]
    exact (hf_rec.comp (Primrec.option_getD.comp (Primrec.decode (α := List Bool))
      (Primrec.const [])).to_comp).map (Computable.encode.comp Computable.snd)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hg
  let i := Encodable.encode c
  have hic : Denumerable.ofNat Nat.Partrec.Code i = c := Denumerable.ofNat_encode c
  refine ⟨Computability.encodeWithIndex i [], fun y ↦ ?_⟩
  rw [Computability.encodeWithIndex_nil_append, univSimProc_encodeWithIndex]
  have hcode_mem (w u : List Bool) :
      u ∈ f w ↔ Encodable.encode u ∈ c.eval (Encodable.encode w) := by
    rw [hc]
    simp only [g, Encodable.encodek, Option.getD_some, Part.mem_map_iff]
    exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨u', hu', heq⟩ ↦ Encodable.encode_inj.mp heq ▸ hu'⟩
  have hsound_cp : ∀ k p, p ∈ committedPairs i k → p.2 ∈ f p.1 := by
    intro k
    induction k with
    | zero => intro p hp; simp [committedPairs_zero] at hp
    | succ k ih =>
      rw [committedPairs_succ, committedStep_def]
      cases hev : Nat.Partrec.Code.evaln (Nat.unpair k).2 (Denumerable.ofNat Nat.Partrec.Code i)
          (Encodable.encode (Computability.binaryWordEquiv (Nat.unpair k).1)) with
      | none => exact ih
      | some outCode =>
        dsimp only
        split_ifs
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · have hev' := hic ▸ Nat.Partrec.Code.evaln_sound hev
            rw [hc] at hev'
            simp only [g, Encodable.encodek, Option.getD_some, Part.mem_map_iff] at hev'
            obtain ⟨u', hu', hequ⟩ := hev'
            have hdec : (Encodable.decode (α := List Bool) outCode).getD [] = u' := by
              rw [← hequ, Encodable.encodek]; rfl
            simpa [hdec] using hu'
          · exact ih p hp
        · exact ih
  have hm : ∀ {a m n}, m ≤ n → a ∈ univLookup i y m → a ∈ univLookup i y n := by
    intro a m n hmn ha
    rw [Option.mem_def, univLookup_eq_some_iff] at ha ⊢
    exact committedPairs_mono_list hmn ha
  refine Part.ext' ?_ ?_
  · constructor
    · intro hdom
      obtain ⟨k, u, hu⟩ := Nat.rfindOpt_dom.mp hdom
      rw [Option.mem_def, univLookup_eq_some_iff] at hu
      exact Part.dom_iff_mem.mpr ⟨u, hsound_cp k (y, u) hu⟩
    · intro hdom
      obtain ⟨u, hu⟩ := Part.dom_iff_mem.mp hdom
      have hev := (hcode_mem y u).mp hu
      obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hev
      let k := Nat.pair (Computability.binaryWordEquiv.symm y) s
      have hk : Nat.unpair k = (Computability.binaryWordEquiv.symm y, s) := Nat.unpair_pair _ _
      have hcomm : (y, u) ∈ committedPairs i (k + 1) := by
        by_cases h_already : ∃ u', (y, u') ∈ committedPairs i k
        · obtain ⟨u', hu'⟩ := h_already
          obtain rfl : u' = u := Part.mem_unique (hsound_cp k (y, u') hu') hu
          exact committedPairs_mono_list (Nat.le_succ k) hu'
        · rw [committedPairs_succ, committedStep_def, hk, Equiv.apply_symm_apply, hic]
          rw [Option.mem_def] at hs
          rw [hs]
          have hdec : (Encodable.decode (α := List Bool) (Encodable.encode u)).getD [] = u := by
            rw [Encodable.encodek]; rfl
          have hcompat : isMonoCompatPair y u (committedPairs i k) = true := by
            rw [isMonoCompatPair_eq_true_iff]
            refine ⟨fun p hp hpeq ↦ h_already ⟨p.2, hpeq ▸ hp⟩,
              fun p hp ↦ ⟨fun hpw ↦ ?_, fun hwp ↦ ?_⟩⟩
            · obtain ⟨t, ht⟩ := hpw
              have hfu := ht ▸ hu
              exact hf_mono p.1 t p.2 u (hsound_cp k p hp) hfu
            · obtain ⟨t, ht⟩ := hwp
              have hfp := ht ▸ hsound_cp k p hp
              exact hf_mono y t u p.2 hu hfp
          simp only [hdec, hcompat, ↓reduceIte, List.mem_cons, true_or]
      exact Nat.rfindOpt_dom.mpr ⟨k + 1, u, univLookup_eq_some_iff.mpr hcomm⟩
  · intro h1 h2
    have hu1 : (Nat.rfindOpt fun k ↦ univLookup i y k).get h1 ∈
        Nat.rfindOpt fun k ↦ univLookup i y k := Part.get_mem h1
    rw [Nat.rfindOpt_mono hm] at hu1
    obtain ⟨k, hk⟩ := hu1
    rw [Option.mem_def, univLookup_eq_some_iff] at hk
    exact Part.mem_unique (hsound_cp k (y, _) hk) (Part.get_mem h2)

/-- **Existence of a Universal Process** (`main.tex:1720-1723`, Levin 1970, Schnorr 1973):
there exists a universal process `f : List Bool →. List Bool`. -/
theorem exists_universalProcess : ∃ f : List Bool →. List Bool, IsUniversalProcess f :=
  ⟨univSimProc, exists_universalProcess_aux⟩

/-! ### Part 2: Reduced-Encoding Identity -/

private lemma isPrefixFree_isReducedEncoding (f : List Bool →. List Bool) (y : List Bool) :
    InformationTheory.IsPrefixFree {x : List Bool | IsReducedEncoding f x y} := by
  intro x₁ hx₁ x₂ hx₂ hpref
  by_contra hne
  exact (isReducedEncoding_iff.mp hx₂).2 x₁ hpref hne (isReducedEncoding_iff.mp hx₁).1

private lemma wordCylinder_biUnion_eq_univ_of_sum_eq_one {S : Finset (List Bool)}
    (hSpf : InformationTheory.IsPrefixFree (S : Set (List Bool)))
    (hSsum : (∑ s ∈ S, (2 : ℝ)⁻¹ ^ s.length) = 1) :
    (⋃ s ∈ S, PiNat.wordCylinder s) = Set.univ := by
  have hmeas : Computability.fairCoinMeasure
      (⋃ s ∈ (S : Set (List Bool)), PiNat.wordCylinder s) = 1 := by
    rw [Computability.fairCoinMeasure_biUnion_of_isPrefixFree hSpf,
      Finset.tsum_subtype' S fun s : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ s.length]
    have hsum_enn : ∑ s ∈ S, (2 : ℝ≥0∞)⁻¹ ^ s.length =
        ENNReal.ofReal (∑ s ∈ S, (2 : ℝ)⁻¹ ^ s.length) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
      simp
    rw [hsum_enn, hSsum, ENNReal.ofReal_one]
  by_contra hne
  have hopen : IsOpen (Set.univ \ ⋃ s ∈ S, PiNat.wordCylinder s) :=
    isOpen_univ.sdiff (isClosed_biUnion_finset fun s _ ↦ PiNat.isClosed_wordCylinder s)
  have hnonempty : (Set.univ \ ⋃ s ∈ S, PiNat.wordCylinder s).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    exact hne (Set.eq_univ_iff_forall.mpr fun w ↦ by
      by_contra hnw
      have : w ∈ Set.univ \ ⋃ s ∈ S, PiNat.wordCylinder s := ⟨Set.mem_univ _, hnw⟩
      rw [h0] at this
      exact this)
  obtain ⟨w, hw⟩ := hnonempty
  obtain ⟨n, hn⟩ := Computability.exists_prefixWord_wordCylinder_subset hopen hw
  have hpos : 0 < Computability.fairCoinMeasure (Set.univ \ ⋃ s ∈ S, PiNat.wordCylinder s) := by
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono hn)
    rw [Computability.fairCoinMeasure_wordCylinder]
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
  have hzero : Computability.fairCoinMeasure (Set.univ \ ⋃ s ∈ S, PiNat.wordCylinder s) = 0 := by
    have hmeas' : Computability.fairCoinMeasure (⋃ s ∈ S, PiNat.wordCylinder s) = 1 := by
      simpa using hmeas
    have hcomp : Set.univ \ (⋃ s ∈ S, PiNat.wordCylinder s) =
        (⋃ s ∈ S, PiNat.wordCylinder s)ᶜ := by ext; simp
    have hms : MeasurableSet (⋃ s ∈ S, PiNat.wordCylinder s) :=
      Finset.measurableSet_biUnion S fun s _ ↦ PiNat.measurableSet_wordCylinder s
    rw [hcomp, MeasureTheory.measure_compl hms (by rw [hmeas']; exact by simp),
      Computability.fairCoinMeasure_univ, hmeas', tsub_self]
  exact hpos.ne' hzero

private lemma cylinder_covered_of_isReducedEncoding {f : List Bool →. List Bool} {x y : List Bool}
    (hx : IsReducedEncoding f x y) :
    PiNat.wordCylinder x ⊆ ⋃ w ∈ {w | IsProcessEncoding f w y}, PiNat.wordCylinder w := by
  obtain ⟨⟨S, hSpf, hSsum, hSmap⟩, _⟩ := isReducedEncoding_iff.mp hx
  intro z hz
  have hS_univ : (⋃ s ∈ S, PiNat.wordCylinder s) = Set.univ :=
    wordCylinder_biUnion_eq_univ_of_sum_eq_one hSpf hSsum
  have hz_drop : (fun k ↦ z (x.length + k)) ∈ Set.univ := Set.mem_univ _
  rw [← hS_univ] at hz_drop
  rcases Set.mem_iUnion₂.mp hz_drop with ⟨s, hs, hzs⟩
  have hzxs : z ∈ PiNat.wordCylinder (x ++ s) := by
    rw [PiNat.mem_wordCylinder_iff] at hz hzs ⊢
    intro i hi
    by_cases hix : i < x.length
    · rw [List.getElem_append_left hix]
      exact hz i hix
    · have hge : x.length ≤ i := Nat.le_of_not_lt hix
      rw [List.getElem_append_right hge]
      have hlen : i - x.length < s.length := by
        rw [List.length_append] at hi
        omega
      have := hzs (i - x.length) hlen
      rwa [Nat.add_sub_cancel' hge] at this
  obtain ⟨u, hu, hyu⟩ := hSmap s hs
  obtain ⟨w, hw, hwx⟩ := Computability.exists_mem_minimalPrefixes_isPrefix
    (S := {v | ∃ u ∈ f v, y <+: u}) ⟨u, hu, hyu⟩
  refine Set.mem_iUnion₂.mpr ⟨w, ?_, hwx.wordCylinder_subset hzxs⟩
  exact isProcessEncoding_iff.mpr ⟨hw.1, fun w' hw' hne hS' ↦ hne (hw.2 w' hS' hw')⟩

private lemma exists_reducedEncoding_prefix_of_processEncoding {f : List Bool →. List Bool}
    {w y : List Bool} (hw : IsProcessEncoding f w y) :
    ∃ x : List Bool, IsReducedEncoding f x y ∧ x <+: w := by
  let P (n : ℕ) : Prop := n ≤ w.length ∧ ∃ S : Finset (List Bool),
    InformationTheory.IsPrefixFree (S : Set (List Bool)) ∧
    (∑ s ∈ S, (2 : ℝ)⁻¹ ^ s.length) = 1 ∧
    ∀ s ∈ S, ∃ u : List Bool, u ∈ f (w.take n ++ s) ∧ y <+: u
  have hw_cov : P w.length := by
    refine ⟨le_rfl, {[]}, ?_, by simp, fun s hs ↦ ?_⟩
    · simp [InformationTheory.isPrefixFree_singleton]
    · simp only [Finset.mem_singleton] at hs
      subst hs
      rw [List.take_length, List.append_nil]
      exact (isProcessEncoding_iff.mp hw).1
  classical
  let m := Nat.find ⟨w.length, hw_cov⟩
  have hm := Nat.find_spec ⟨w.length, hw_cov⟩
  refine ⟨w.take m, isReducedEncoding_iff.mpr ⟨hm.2, fun x' hx' hne hS' ↦ ?_⟩, List.take_prefix m w⟩
  obtain ⟨t, ht⟩ := hx'
  have hlt : x'.length < m := by
    cases t with
    | nil => simp [← ht] at hne
    | cons _ _ =>
      have := congr_arg List.length ht
      rw [List.length_append, List.length_cons, List.length_take, Nat.min_eq_left hm.1] at this
      omega
  have hx'eq : w.take x'.length = x' := by
    have htake := congr_arg (List.take x'.length) ht
    rw [List.take_append_of_le_length le_rfl, List.take_length, List.take_take,
      Nat.min_eq_left hlt.le] at htake
    exact htake.symm
  rw [← hx'eq] at hS'
  exact Nat.find_min ⟨w.length, hw_cov⟩ hlt ⟨hlt.le.trans hm.1, hS'⟩

/-- **Reduced-Encoding Identity** (`main.tex:1881-1882`): for any process `f` and target word `y`,
the Solomonoff probability equals the Kraft sum over all reduced encodings of `y`:
`∑' x with f(x) ↦>> y, 2 ^ (-|x|) = p_f(y)`. -/
theorem solomonoffPredictor_eq_tsum_reducedEncoding {f : List Bool →. List Bool}
    (_hf : IsProcess f) (y : List Bool) :
    (∑' x : {x : List Bool // IsReducedEncoding f x y}, (2 : ℝ)⁻¹ ^ x.1.length) =
      solomonoffPredictor f y := by
  let R : Set (List Bool) := {x | IsReducedEncoding f x y}
  let E : Set (List Bool) := {x | IsProcessEncoding f x y}
  have hR_pf : InformationTheory.IsPrefixFree R := isPrefixFree_isReducedEncoding f y
  have hE_pf : InformationTheory.IsPrefixFree E := isPrefixFree_isProcessEncoding f y
  have hUnion : (⋃ x ∈ R, PiNat.wordCylinder x) = ⋃ w ∈ E, PiNat.wordCylinder w := by
    apply Set.Subset.antisymm
    · exact Set.iUnion₂_subset fun x hx ↦ cylinder_covered_of_isReducedEncoding hx
    · refine Set.iUnion₂_subset fun w hw z hz ↦ ?_
      obtain ⟨x, hxR, hxw⟩ := exists_reducedEncoding_prefix_of_processEncoding hw
      exact Set.mem_iUnion₂.mpr ⟨x, hxR, hxw.wordCylinder_subset hz⟩
  have hm := congr_arg Computability.fairCoinMeasure hUnion
  rw [Computability.fairCoinMeasure_biUnion_of_isPrefixFree hR_pf,
    Computability.fairCoinMeasure_biUnion_of_isPrefixFree hE_pf] at hm
  have hconv (S : Set (List Bool)) :
      (∑' s : S, (2 : ℝ≥0∞)⁻¹ ^ s.1.length).toReal = ∑' s : S, (2 : ℝ)⁻¹ ^ s.1.length := by
    rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)]
    exact tsum_congr fun s ↦ by rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [solomonoffPredictor_def]
  have hr := congr_arg ENNReal.toReal hm
  rwa [hconv R, hconv E] at hr

/-! ### Part 3: Backward Direction of Theorem 13 (Endless Process → Binary-Computable) -/

private lemma finite_preimage_of_isEndlessProcess {f : List Bool →. List Bool}
    (hf : IsEndlessProcess f) (n : ℕ) :
    (Computability.minimalPrefixes {x : List Bool | ∃ u ∈ f x, n ≤ u.length}).Finite := by
  have h_all : ∀ z : ℕ → Bool, ∃ k, ∃ u ∈ f (Computability.prefixWord z k), n ≤ u.length := by
    intro z
    have hinf := (isEndlessProcess_iff.mp hf).2 z
    have hfin : {u : List Bool | u.length < n}.Finite := Computability.finite_length_lt n
    obtain ⟨u, ⟨k, hk⟩, hlen⟩ := (hinf.sdiff hfin).nonempty
    exact ⟨k, u, hk, not_lt.mp hlen⟩
  let S := {x : List Bool | ∃ u ∈ f x, n ≤ u.length}
  let E := Computability.minimalPrefixes S
  have hcov : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ x ∈ E, PiNat.wordCylinder x := by
    intro z _
    obtain ⟨k, u, hu, hlen⟩ := h_all z
    obtain ⟨x, hxE, hxk⟩ := Computability.exists_mem_minimalPrefixes_isPrefix (S := S) ⟨u, hu, hlen⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hxE, hxk.wordCylinder_subset
      (Computability.prefixWord_self_mem_wordCylinder z k)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (U := fun x : E ↦ PiNat.wordCylinder x.1)
    (fun x ↦ PiNat.isOpen_wordCylinder x.1)
    (by
      intro z hz
      rcases Set.mem_iUnion₂.mp (hcov hz) with ⟨x, hx, hzx⟩
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hzx⟩)
  have hE_pf := Computability.isPrefixFree_minimalPrefixes S
  have h_sub : E ⊆ (t.image Subtype.val : Finset (List Bool)) := fun x hx ↦ by
    obtain ⟨z, hzx⟩ := PiNat.wordCylinder_nonempty (α := Bool) x
    have hz_cov : z ∈ ⋃ i ∈ t, PiNat.wordCylinder i.1 := ht (Set.mem_univ z)
    rcases Set.mem_iUnion₂.mp hz_cov with ⟨y, hy, hzy⟩
    rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hzy hzx with hyx | hxy
    · obtain rfl := hE_pf y.1 y.2 x hx hyx
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)
    · obtain rfl := hE_pf x hx y.1 y.2 hxy
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)
  exact (t.image Subtype.val).finite_toSet.subset h_sub

private noncomputable def endlessMinimalCover {f : List Bool →. List Bool}
    (hf : IsEndlessProcess f) (n : ℕ) : Finset (List Bool) :=
  (finite_preimage_of_isEndlessProcess hf n).toFinset

private lemma mem_endlessMinimalCover_iff {f : List Bool →. List Bool}
    (hf : IsEndlessProcess f) {n : ℕ} {x : List Bool} :
    x ∈ endlessMinimalCover hf n ↔
      x ∈ Computability.minimalPrefixes {w : List Bool | ∃ u ∈ f w, n ≤ u.length} :=
  Set.Finite.mem_toFinset _

private lemma endlessMinimalCover_prefixFree {f : List Bool →. List Bool}
    (hf : IsEndlessProcess f) (n : ℕ) :
    InformationTheory.IsPrefixFree (endlessMinimalCover hf n : Set (List Bool)) := by
  intro x hx y hy hpref
  rw [Finset.mem_coe, mem_endlessMinimalCover_iff] at hx hy
  exact Computability.isPrefixFree_minimalPrefixes _ x hx y hy hpref

private lemma endlessMinimalCover_univ {f : List Bool →. List Bool}
    (hf : IsEndlessProcess f) (n : ℕ) :
    (⋃ x ∈ endlessMinimalCover hf n, PiNat.wordCylinder x) = Set.univ := by
  let S := {w : List Bool | ∃ u ∈ f w, n ≤ u.length}
  apply Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  have hinf := (isEndlessProcess_iff.mp hf).2 z
  obtain ⟨u, ⟨k, hk⟩, hlen⟩ := (hinf.sdiff (Computability.finite_length_lt n)).nonempty
  obtain ⟨x, hx, hxk⟩ := Computability.exists_mem_minimalPrefixes_isPrefix (S := S)
    ⟨u, hk, not_lt.mp hlen⟩
  exact Set.mem_iUnion₂.mpr ⟨x, (mem_endlessMinimalCover_iff hf).mpr hx,
    hxk.wordCylinder_subset (Computability.prefixWord_self_mem_wordCylinder z k)⟩

private lemma endlessMinimalCover_sum_eq_one {f : List Bool →. List Bool}
    (hf : IsEndlessProcess f) (n : ℕ) :
    (∑ x ∈ endlessMinimalCover hf n, (2 : ℝ)⁻¹ ^ x.length) = 1 := by
  have hm := congr_arg Computability.fairCoinMeasure (endlessMinimalCover_univ hf n)
  rw [show (⋃ x ∈ endlessMinimalCover hf n, PiNat.wordCylinder x) =
      ⋃ x ∈ (endlessMinimalCover hf n : Set (List Bool)), PiNat.wordCylinder x from rfl,
    Computability.fairCoinMeasure_biUnion_of_isPrefixFree (endlessMinimalCover_prefixFree hf n),
    Computability.fairCoinMeasure_univ,
    Finset.tsum_subtype' (endlessMinimalCover hf n)
      fun s : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ s.length] at hm
  have hnonneg : 0 ≤ ∑ x ∈ endlessMinimalCover hf n, (2 : ℝ)⁻¹ ^ x.length :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsum_enn : ∑ x ∈ endlessMinimalCover hf n, (2 : ℝ≥0∞)⁻¹ ^ x.length =
      ENNReal.ofReal (∑ x ∈ endlessMinimalCover hf n, (2 : ℝ)⁻¹ ^ x.length) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    simp
  rw [hsum_enn] at hm
  have hr := congr_arg ENNReal.toReal hm
  rw [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_one] at hr
  exact hr

private lemma isProcessEncoding_iff_mem_endlessMinimalCover {f : List Bool →. List Bool}
    (hf : IsEndlessProcess f) {x y : List Bool} :
    IsProcessEncoding f x y ↔
      x ∈ endlessMinimalCover hf y.length ∧ ∃ u ∈ f x, y <+: u := by
  have hf_mono := (isProcess_iff.mp (isEndlessProcess_iff.mp hf).1).2
  constructor
  · intro hx
    obtain ⟨⟨u, hu, hyu⟩, hmin⟩ := isProcessEncoding_iff.mp hx
    refine ⟨(mem_endlessMinimalCover_iff hf).mpr ⟨⟨u, hu, hyu.length_le⟩, ?_⟩, u, hu, hyu⟩
    rintro x' ⟨u', hu', hlen'⟩ hx'
    by_contra hne
    have hxt : ∃ t, x' ++ t = x := hx'
    obtain ⟨t, ht⟩ := hxt
    have hpref : u' <+: u := hf_mono x' t u' u hu' (ht ▸ hu)
    have hyu' : y <+: u' := by
      rw [List.prefix_iff_eq_take] at hyu hpref ⊢
      have h1 : u'.take y.length = (u.take u'.length).take y.length :=
        congr_arg (List.take y.length) hpref
      rw [List.take_take, Nat.min_eq_left hlen', ← hyu] at h1
      exact h1.symm
    exact hmin x' hx' hne ⟨u', hu', hyu'⟩
  · rintro ⟨hx, u, hu, hyu⟩
    rw [mem_endlessMinimalCover_iff] at hx
    refine isProcessEncoding_iff.mpr ⟨⟨u, hu, hyu⟩, fun x' hpref hne ⟨u', hu', hyu'⟩ ↦ ?_⟩
    exact hne (hx.2 x' ⟨u', hu', hyu'.length_le⟩ hpref)

private lemma solomonoffPredictor_eq_sum_endlessMinimalCover {f : List Bool →. List Bool}
    (hf : IsEndlessProcess f) (y : List Bool) {S : Finset (List Bool)}
    (hS_spec : ∀ x, x ∈ S ↔ x ∈ endlessMinimalCover hf y.length ∧ ∃ u ∈ f x, y <+: u) :
    solomonoffPredictor f y = ∑ x ∈ S, (2 : ℝ)⁻¹ ^ x.length := by
  classical
  have hS : {x : List Bool | IsProcessEncoding f x y} = (S : Set (List Bool)) := by
    ext x
    rw [Set.mem_ofPred_eq, isProcessEncoding_iff_mem_endlessMinimalCover hf,
      Finset.mem_coe, hS_spec]
  rw [solomonoffPredictor_def]
  have hconv : (∑' x : {x | IsProcessEncoding f x y}, (2 : ℝ)⁻¹ ^ x.1.length) =
      ∑' x : (S : Set (List Bool)), (2 : ℝ)⁻¹ ^ x.1.length :=
    tsum_congr_set_coe (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length) hS
  change (∑' x : {x | IsProcessEncoding f x y}, (2 : ℝ)⁻¹ ^ x.1.length) =
    ∑ x ∈ S, (2 : ℝ)⁻¹ ^ x.length
  rw [hconv, Finset.tsum_subtype' S fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length]

private lemma solomonoffPredictor_isSeqDistribution_of_isEndlessProcess
    {f : List Bool →. List Bool} (hf : IsEndlessProcess f) :
    IsSeqDistribution (solomonoffPredictor f) := by
  classical
  refine isSeqDistribution_iff.mpr ⟨isAdditivePredictor_iff.mpr ⟨
    isPredictor_solomonoffPredictor (isEndlessProcess_iff.mp hf).1, fun y ↦ ?_⟩, ?_⟩
  · let E1 := endlessMinimalCover hf (y.length + 1)
    let S1 : Set (List Bool) := {x | x ∈ E1 ∧ ∃ u ∈ f x, y <+: u}
    let S2 : Set (List Bool) := {x | IsProcessEncoding f x y}
    have hS1_pf : InformationTheory.IsPrefixFree S1 := by
      intro a ha b hb hab
      exact endlessMinimalCover_prefixFree hf (y.length + 1) a ha.1 b hb.1 hab
    have hS2_pf : InformationTheory.IsPrefixFree S2 := isPrefixFree_isProcessEncoding f y
    have hU : (⋃ x ∈ S1, PiNat.wordCylinder x) = ⋃ w ∈ S2, PiNat.wordCylinder w := by
      apply Set.Subset.antisymm
      · refine Set.iUnion₂_subset fun x hx ↦ ?_
        obtain ⟨u, hu, hyu⟩ := hx.2
        obtain ⟨w, hw, hwx⟩ := Computability.exists_mem_minimalPrefixes_isPrefix
          (S := {v | ∃ u ∈ f v, y <+: u}) ⟨u, hu, hyu⟩
        exact fun z hz ↦ Set.mem_iUnion₂.mpr ⟨w,
          isProcessEncoding_iff.mpr ⟨hw.1, fun w' hw' hne hS' ↦ hne (hw.2 w' hS' hw')⟩,
          hwx.wordCylinder_subset hz⟩
      · refine Set.iUnion₂_subset fun w hw z hz ↦ ?_
        have hz_cov : z ∈ Set.univ := Set.mem_univ _
        rw [← endlessMinimalCover_univ hf (y.length + 1)] at hz_cov
        rcases Set.mem_iUnion₂.mp hz_cov with ⟨x, hx, hzx⟩
        obtain ⟨u1, hu1, hl1⟩ := ((mem_endlessMinimalCover_iff hf).mp hx).1
        obtain ⟨u2, hu2, hyu2⟩ := (isProcessEncoding_iff.mp hw).1
        have hf_mono := (isProcess_iff.mp (isEndlessProcess_iff.mp hf).1).2
        rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hz hzx with hwx | hxw
        · obtain ⟨t, ht⟩ := hwx
          exact Set.mem_iUnion₂.mpr ⟨x, ⟨hx, u1, hu1, hyu2.trans
            (hf_mono w t u2 u1 hu2 (ht ▸ hu1))⟩, hzx⟩
        · obtain ⟨t, ht⟩ := hxw
          have hu12 : u1 <+: u2 := hf_mono x t u1 u2 hu1 (ht ▸ hu2)
          have hyu1 : y <+: u1 := by
            rw [List.prefix_iff_eq_take] at hyu2 hu12 ⊢
            have h1 : u1.take y.length = (u2.take u1.length).take y.length :=
              congr_arg (List.take y.length) hu12
            rw [List.take_take, Nat.min_eq_left (by omega), ← hyu2] at h1
            exact h1.symm
          exact Set.mem_iUnion₂.mpr ⟨x, ⟨hx, u1, hu1, hyu1⟩, hzx⟩
    have hm := congr_arg Computability.fairCoinMeasure hU
    rw [Computability.fairCoinMeasure_biUnion_of_isPrefixFree hS1_pf,
      Computability.fairCoinMeasure_biUnion_of_isPrefixFree hS2_pf] at hm
    have hconv (S : Set (List Bool)) :
        (∑' s : S, (2 : ℝ≥0∞)⁻¹ ^ s.1.length).toReal = ∑' s : S, (2 : ℝ)⁻¹ ^ s.1.length := by
      rw [ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)]
      exact tsum_congr fun s ↦ by rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hS1_eq_S2 : (∑' s : S1, (2 : ℝ)⁻¹ ^ s.1.length) = solomonoffPredictor f y := by
      have hr := congr_arg ENNReal.toReal hm
      rw [hconv S1, hconv S2] at hr
      rw [solomonoffPredictor_def]
      exact hr
    let F0 := E1.filter fun x ↦ ∃ u ∈ f x, y ++ [false] <+: u
    let F1 := E1.filter fun x ↦ ∃ u ∈ f x, y ++ [true] <+: u
    let F := E1.filter fun x ↦ ∃ u ∈ f x, y <+: u
    have hdisj : Disjoint F0 F1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [F0, F1, Finset.mem_filter] at hx0 hx1
      obtain ⟨_, u0, hu0, hp0⟩ := hx0
      obtain ⟨_, u1, hu1, hp1⟩ := hx1
      obtain rfl := Part.mem_unique hu0 hu1
      obtain ⟨t0, ht0⟩ := hp0
      obtain ⟨t1, ht1⟩ := hp1
      have hbit := congr_arg (fun l : List Bool ↦ l[y.length]?) ht0
      rw [← ht1] at hbit
      simp at hbit
    have hunion : F0 ∪ F1 = F := by
      ext x
      simp only [F0, F1, F, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, u, hu, hyu⟩ | ⟨hx, u, hu, hyu⟩)
        exacts [⟨hx, u, hu, (List.prefix_append y [false]).trans hyu⟩,
          ⟨hx, u, hu, (List.prefix_append y [true]).trans hyu⟩]
      · rintro ⟨hx, u, hu, hyu⟩
        obtain ⟨u', hu', hlen'⟩ := ((mem_endlessMinimalCover_iff hf).mp hx).1
        have hlen : y.length + 1 ≤ u.length := (Part.mem_unique hu hu') ▸ hlen'
        obtain ⟨t, ht⟩ := hyu
        cases t with
        | nil => simp [← ht] at hlen
        | cons b t' =>
          cases b
          · exact Or.inl ⟨hx, u, hu, ⟨t', by simpa [List.append_assoc] using ht⟩⟩
          · exact Or.inr ⟨hx, u, hu, ⟨t', by simpa [List.append_assoc] using ht⟩⟩
    have hF0 : solomonoffPredictor f (y ++ [false]) = ∑ x ∈ F0, (2 : ℝ)⁻¹ ^ x.length :=
      solomonoffPredictor_eq_sum_endlessMinimalCover hf (y ++ [false]) fun x ↦ by
        simp [F0, E1, List.length_append]
    have hF1 : solomonoffPredictor f (y ++ [true]) = ∑ x ∈ F1, (2 : ℝ)⁻¹ ^ x.length :=
      solomonoffPredictor_eq_sum_endlessMinimalCover hf (y ++ [true]) fun x ↦ by
        simp [F1, E1, List.length_append]
    rw [hF0, hF1, ← Finset.sum_union hdisj, hunion, ← hS1_eq_S2]
    have hFS1 : (F : Set (List Bool)) = S1 := by ext x; simp [F, S1]
    rw [← Finset.tsum_subtype' F fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length]
    exact tsum_congr_set_coe (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length) hFS1
  · rw [solomonoffPredictor_eq_sum_endlessMinimalCover hf [] (S := endlessMinimalCover hf 0)
      fun x ↦ by
        refine ⟨fun hx ↦ ⟨hx, ?_⟩, fun h ↦ h.1⟩
        obtain ⟨u, hu, _⟩ := ((mem_endlessMinimalCover_iff hf).mp hx).1
        exact ⟨u, hu, List.nil_prefix⟩]
    exact endlessMinimalCover_sum_eq_one hf 0

private def stageOutMin (c : Nat.Partrec.Code) (m : ℕ) (x : List Bool) : Option (List Bool) :=
  if Computability.binaryWordEquiv.symm x < m then
    match Nat.Partrec.Code.evaln m c (Encodable.encode x) with
    | none => none
    | some outCode => Encodable.decode₂ (List Bool) outCode
  else none

private def isCoverAtStage (c : Nat.Partrec.Code) (n m : ℕ) (x : List Bool) : Bool :=
  match stageOutMin c m x with
  | none => false
  | some u => decide (n ≤ u.length)

private def stageMinCover (c : Nat.Partrec.Code) (n m : ℕ) : List (List Bool) :=
  let pool := ((List.range m).map Computability.binaryWordEquiv).filter (isCoverAtStage c n m)
  pool.filter fun x ↦ !(List.range x.length).any fun i ↦ isCoverAtStage c n m (x.take i)

private def stageMinCoverMatch (c : Nat.Partrec.Code) (y : List Bool) (m : ℕ) : Option ℚ :=
  let E := stageMinCover c y.length m
  if ((E.map fun x ↦ (2 : ℚ)⁻¹ ^ x.length).sum = 1) then
    some (((E.filter fun x ↦
      match stageOutMin c m x with
      | none => false
      | some u => decide (y <+: u)).map fun x ↦ (2 : ℚ)⁻¹ ^ x.length).sum)
  else none

private lemma stageOutMin_sound {f : List Bool →. List Bool} {c : Nat.Partrec.Code}
    (hc : ∀ w u : List Bool, u ∈ f w ↔ Encodable.encode u ∈ c.eval (Encodable.encode w))
    {m : ℕ} {x u : List Bool} (h : stageOutMin c m x = some u) : u ∈ f x := by
  simp only [stageOutMin] at h
  split_ifs at h
  cases hev : Nat.Partrec.Code.evaln m c (Encodable.encode x) with
  | none => simp [hev] at h
  | some outCode =>
    simp only [hev, Encodable.decode₂_eq_some] at h
    exact (hc x u).mpr (h ▸ Nat.Partrec.Code.evaln_sound hev)

private lemma stageOutMin_complete {f : List Bool →. List Bool} {c : Nat.Partrec.Code}
    (hc : ∀ w u : List Bool, u ∈ f w ↔ Encodable.encode u ∈ c.eval (Encodable.encode w))
    {x u : List Bool} (hu : u ∈ f x) : ∃ M, ∀ m ≥ M, stageOutMin c m x = some u := by
  obtain ⟨M0, hM0⟩ := Nat.Partrec.Code.evaln_complete.mp ((hc x u).mp hu)
  refine ⟨max M0 (Computability.binaryWordEquiv.symm x + 1), fun m hm ↦ ?_⟩
  have h1 := Nat.Partrec.Code.evaln_mono ((le_max_left _ _).trans hm) hM0
  rw [Option.mem_def] at h1
  have hlt : Computability.binaryWordEquiv.symm x < m :=
    lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hm)
  simp [stageOutMin, hlt, h1, Encodable.decode₂_encode]

private lemma primrec_stageOutMin (c : Nat.Partrec.Code) :
    Primrec fun mx : ℕ × List Bool ↦ stageOutMin c mx.1 mx.2 := by
  have hk : Primrec fun mx : ℕ × List Bool ↦ Computability.binaryWordEquiv.symm mx.2 :=
    Computability.primrec_binaryWordEquiv_symm.comp Primrec.snd
  have hev : Primrec fun mx : ℕ × List Bool ↦
      Nat.Partrec.Code.evaln mx.1 c (Encodable.encode mx.2) :=
    Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.fst.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.snd))
  have hbind := Primrec.option_bind hev ((Primrec.decode₂ (α := List Bool)).comp Primrec.snd).to₂
  exact (Primrec.ite (Primrec.nat_lt.comp hk Primrec.fst) hbind
    (Primrec.const none)).of_eq fun mx ↦ by
    dsimp only [stageOutMin]
    split_ifs <;> [cases Nat.Partrec.Code.evaln mx.1 c (Encodable.encode mx.2) <;> rfl; rfl]

private lemma primrec_isCoverAtStage (c : Nat.Partrec.Code) :
    Primrec fun nmx : (ℕ × ℕ) × List Bool ↦ isCoverAtStage c nmx.1.1 nmx.1.2 nmx.2 := by
  have hout : Primrec fun nmx : (ℕ × ℕ) × List Bool ↦ stageOutMin c nmx.1.2 nmx.2 :=
    (primrec_stageOutMin c).comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
  have hsome : Primrec₂ fun (nmx : (ℕ × ℕ) × List Bool) (u : List Bool) ↦
      decide (nmx.1.1 ≤ u.length) :=
    Primrec₂.mk <| Primrec.nat_le.decide.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.list_length.comp Primrec.snd)
  exact (Primrec.option_casesOn hout (Primrec.const false) hsome).of_eq fun nmx ↦ by
    dsimp only [isCoverAtStage]
    cases stageOutMin c nmx.1.2 nmx.2 <;> rfl

private lemma primrec_stageMinCover (c : Nat.Partrec.Code) :
    Primrec fun nm : ℕ × ℕ ↦ stageMinCover c nm.1 nm.2 := by
  have hcov := primrec_isCoverAtStage c
  have hpool : Primrec fun nm : ℕ × ℕ ↦
      ((List.range nm.2).map Computability.binaryWordEquiv).filter
        (isCoverAtStage c nm.1 nm.2) := by
    have hR : PrimrecRel fun (x : List Bool) (nm : ℕ × ℕ) ↦ isCoverAtStage c nm.1 nm.2 x = true :=
      Primrec.primrecPred <| Primrec.eq.decide.comp
        (hcov.comp (Primrec.snd.pair Primrec.fst)) (Primrec.const true)
    exact (hR.listFilter.comp (Primrec.list_map (Primrec.list_range.comp Primrec.snd)
      (Computability.primrec_binaryWordEquiv.comp Primrec.snd).to₂) Primrec.id).of_eq fun nm ↦
        List.filter_congr fun x _ ↦ by cases h : isCoverAtStage c nm.1 nm.2 x <;> simp [h]
  have hR_pref : PrimrecRel fun (i : ℕ) (nmx : (ℕ × ℕ) × List Bool) ↦
      isCoverAtStage c nmx.1.1 nmx.1.2 (nmx.2.take i) = true :=
    Primrec.primrecPred <| Primrec.eq.decide.comp
      (hcov.comp ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.list_take.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))) (Primrec.const true)
  have hany : PrimrecPred fun nmx : (ℕ × ℕ) × List Bool ↦
      ∃ i ∈ List.range nmx.2.length, isCoverAtStage c nmx.1.1 nmx.1.2 (nmx.2.take i) = true :=
    hR_pref.exists_mem_list.comp (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
      Primrec.id
  have hR_min : PrimrecRel fun (x : List Bool) (nm : ℕ × ℕ) ↦
      ¬ ∃ i ∈ List.range x.length, isCoverAtStage c nm.1 nm.2 (x.take i) = true :=
    (hany.not.comp (Primrec.snd.pair Primrec.fst)).primrecRel
  exact (hR_min.listFilter.comp hpool Primrec.id).of_eq fun nm ↦ by
    dsimp only [stageMinCover]
    exact List.filter_congr fun x _ ↦ by
      rw [Bool.eq_iff_iff]
      simp

private lemma list_foldl_add_rat' (acc : ℚ) (l : List ℚ) : l.foldl (· + ·) acc = acc + l.sum := by
  induction l generalizing acc <;> simp [*, add_assoc]

private lemma computable_list_foldl' {α β σ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable σ] {f : α → List β} {g : α → σ} {h : α → σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a ↦ (f a).foldl (fun s b ↦ h a (s, b)) (g a) := by
  have hstep : Computable₂ fun (a : α) (q : ℕ × σ) ↦
      Option.elim (f a)[q.1]? q.2 fun b ↦ h a (q.2, b) := Computable₂.mk <|
    (Computable.option_casesOn ((Primrec.list_getElem? (α := β)).to_comp.comp
        (hf.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd) (Computable₂.mk <| hh.comp
        (Computable.fst.comp Computable.fst)
        ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))).of_eq
      fun p ↦ by cases (f p.1)[p.2.1]? <;> rfl
  refine (Computable.nat_rec (Primrec.list_length.to_comp.comp hf) hg hstep).of_eq fun a ↦ ?_
  suffices ∀ k, @Nat.rec (fun _ ↦ σ) (g a)
      (fun i acc ↦ Option.elim (f a)[i]? acc fun b ↦ h a (acc, b)) k =
      ((f a).take k).foldl (fun s b ↦ h a (s, b)) (g a) by simpa using this (f a).length
  intro k; induction k with | zero => rfl | succ i ih =>
    dsimp only; rw [ih]; by_cases hi : i < (f a).length
    · rw [List.getElem?_eq_getElem hi, List.take_succ_eq_append_getElem hi, List.foldl_append]
      rfl
    · have hle := not_lt.mp hi; rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
        List.take_of_length_le (hle.trans (Nat.le_succ i))]; rfl

private lemma computable_rat_list_sum' : Computable fun l : List ℚ ↦ l.sum :=
  (computable_list_foldl' Computable.id (Computable.const (0 : ℚ))
    (Computability.computable_rat_add.comp (Computable.fst.comp Computable.snd)
      (Computable.snd.comp Computable.snd)).to₂).of_eq
    fun l ↦ by dsimp only [id_eq]; rw [list_foldl_add_rat', zero_add]

private lemma stageOutMin_eq (c : Nat.Partrec.Code) (m : ℕ) (x : List Bool) :
    stageOutMin c m x = if Computability.binaryWordEquiv.symm x < m then
      match Nat.Partrec.Code.evaln m c (Encodable.encode x) with
      | none => none
      | some outCode => Encodable.decode₂ (List Bool) outCode
    else none := rfl

private lemma isCoverAtStage_eq (c : Nat.Partrec.Code) (n m : ℕ) (x : List Bool) :
    isCoverAtStage c n m x = match stageOutMin c m x with
      | none => false
      | some u => decide (n ≤ u.length) := rfl

private lemma stageMinCover_eq (c : Nat.Partrec.Code) (n m : ℕ) :
    stageMinCover c n m =
      (((List.range m).map Computability.binaryWordEquiv).filter
        (isCoverAtStage c n m)).filter
          fun x ↦ !(List.range x.length).any fun i ↦ isCoverAtStage c n m (x.take i) := rfl

private lemma stageMinCoverMatch_eq (c : Nat.Partrec.Code) (y : List Bool) (m : ℕ) :
    stageMinCoverMatch c y m =
      if (((stageMinCover c y.length m).map fun x ↦ (2 : ℚ)⁻¹ ^ x.length).sum = 1) then
        some ((((stageMinCover c y.length m).filter fun x ↦
          match stageOutMin c m x with
          | none => false
          | some u => decide (y <+: u)).map fun x ↦ (2 : ℚ)⁻¹ ^ x.length).sum)
      else none := rfl

attribute [local irreducible] stageOutMin isCoverAtStage stageMinCover stageMinCoverMatch

private lemma computable_stageMinCoverMatch (c : Nat.Partrec.Code) :
    Computable₂ (stageMinCoverMatch c) := by
  refine Computable₂.mk ?_
  have hE_pr : Primrec fun ym : List Bool × ℕ ↦ stageMinCover c ym.1.length ym.2 :=
    (primrec_stageMinCover c).comp ((Primrec.list_length.comp Primrec.fst).pair Primrec.snd)
  have hE : Computable fun ym : List Bool × ℕ ↦ stageMinCover c ym.1.length ym.2 := hE_pr.to_comp
  have hp_prefix : PrimrecRel fun a b : List Bool ↦ a <+: b :=
    ((Primrec.eq.comp Primrec.fst (Primrec.list_take.comp
      (Primrec.list_length.comp Primrec.fst) Primrec.snd)).of_eq
      fun _ ↦ List.prefix_iff_eq_take.symm).primrecRel
  have hmatch_pr : Primrec fun p : (List Bool × ℕ) × List Bool ↦
      match stageOutMin c p.1.2 p.2 with
      | none => false
      | some u => decide (p.1.1 <+: u) := by
    have hout : Primrec fun p : (List Bool × ℕ) × List Bool ↦ stageOutMin c p.1.2 p.2 :=
      (primrec_stageOutMin c).comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
    have hsome : Primrec₂ fun (p : (List Bool × ℕ) × List Bool) (u : List Bool) ↦
        decide (p.1.1 <+: u) :=
      Primrec₂.mk <| hp_prefix.decide.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        Primrec.snd
    exact (Primrec.option_casesOn hout (Primrec.const false) hsome).of_eq fun p ↦ by
      cases stageOutMin c p.1.2 p.2 <;> rfl
  have hfilt_pr : Primrec fun ym : List Bool × ℕ ↦
      (stageMinCover c ym.1.length ym.2).filter fun x ↦
        match stageOutMin c ym.2 x with
        | none => false
        | some u => decide (ym.1 <+: u) := by
    have hR : PrimrecRel fun (x : List Bool) (ym : List Bool × ℕ) ↦
        (match stageOutMin c ym.2 x with
        | none => false
        | some u => decide (ym.1 <+: u)) = true :=
      Primrec.primrecPred <| Primrec.eq.decide.comp
        (hmatch_pr.comp (Primrec.snd.pair Primrec.fst)) (Primrec.const true)
    exact (hR.listFilter.comp hE_pr Primrec.id).of_eq fun ym ↦
      List.filter_congr fun x _ ↦ by
        cases h : stageOutMin c ym.2 x <;> simp [h]
  have hpow_el : Computable₂ (fun (_ : List Bool × ℕ) (x : List Bool) ↦ (2 : ℚ)⁻¹ ^ x.length) :=
    Computable₂.mk <|
      (Computability.computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
        (Primrec.list_length.to_comp.comp Computable.snd) :
        Computable fun p : (List Bool × ℕ) × List Bool ↦ (2 : ℚ)⁻¹ ^ p.2.length)
  have hpow : ∀ {L : List Bool × ℕ → List (List Bool)}, Computable L →
      Computable fun ym ↦ ((L ym).map fun x ↦ (2 : ℚ)⁻¹ ^ x.length).sum := fun {L} hL ↦
    computable_rat_list_sum'.comp <| Computable.list_map hL hpow_el
  let s1 : List Bool × ℕ → ℚ := fun ym ↦
    ((stageMinCover c ym.1.length ym.2).map fun x ↦ (2 : ℚ)⁻¹ ^ x.length).sum
  let s2 : List Bool × ℕ → ℚ := fun ym ↦
    (((stageMinCover c ym.1.length ym.2).filter fun x ↦
      match stageOutMin c ym.2 x with
      | none => false
      | some u => decide (ym.1 <+: u)).map fun x ↦ (2 : ℚ)⁻¹ ^ x.length).sum
  have hs1 : Computable s1 := hpow hE
  have hs2 : Computable s2 := hpow hfilt_pr.to_comp
  obtain ⟨fle, hfle, hfle_eq⟩ :=
    ComputablePred.computable_iff.mp Computability.computablePred_rat_le
  have hfle_iff : ∀ a b : ℚ, fle (a, b) = true ↔ a ≤ b := fun a b ↦
    (by simpa using congr_fun hfle_eq (a, b) : a ≤ b ↔ fle (a, b) = true).symm
  have hcond : Computable fun ym : List Bool × ℕ ↦
      fle (s1 ym, 1) && fle (1, s1 ym) :=
    Primrec.and.to_comp.comp
      (hfle.comp (hs1.pair (Computable.const (1 : ℚ))))
      (hfle.comp ((Computable.const (1 : ℚ)).pair hs1))
  exact (Computable.cond hcond (Computable.option_some.comp hs2) (Computable.const none)).of_eq
    fun ym ↦ by
      rw [stageMinCoverMatch_eq]
      change (bif fle (s1 ym, 1) && fle (1, s1 ym) then some (s2 ym) else none) =
        if s1 ym = 1 then some (s2 ym) else none
      by_cases h1 : s1 ym = 1
      · have hle1 : fle (s1 ym, 1) = true := (hfle_iff _ _).mpr h1.le
        rw [h1] at hle1
        simp [h1, hle1]
      · have hnot : ¬(fle (s1 ym, 1) = true ∧ fle (1, s1 ym) = true) := fun ⟨a, b⟩ ↦
          h1 (le_antisymm ((hfle_iff _ _).mp a) ((hfle_iff _ _).mp b))
        cases hc1 : fle (s1 ym, 1) <;> cases hc2 : fle (1, s1 ym) <;> simp_all

private lemma stageMinCover_nodup (c : Nat.Partrec.Code) (n m : ℕ) :
    (stageMinCover c n m).Nodup := by
  rw [stageMinCover_eq]
  exact ((List.nodup_range.map Computability.binaryWordEquiv.injective).filter _).filter _

private lemma stageMinCover_prefixFree (c : Nat.Partrec.Code) (n m : ℕ) :
    InformationTheory.IsPrefixFree {x | x ∈ stageMinCover c n m} := by
  intro x1 hx1 x2 hx2 hpref
  by_contra hne
  simp only [Set.mem_ofPred_eq, stageMinCover_eq, List.mem_filter,
    Bool.not_eq_true', List.any_eq_false] at hx1 hx2
  obtain ⟨t, ht⟩ := hpref
  have hlt : x1.length < x2.length := by
    cases t with
    | nil => simp [← ht] at hne
    | cons _ _ => simp [← ht]
  have hf := hx2.2 x1.length (List.mem_range.mpr hlt)
  rw [← ht, List.take_left] at hf
  exact hf hx1.1.2

private lemma stageMinCover_sound {f : List Bool →. List Bool} {c : Nat.Partrec.Code}
    (hc : ∀ w u : List Bool, u ∈ f w ↔ Encodable.encode u ∈ c.eval (Encodable.encode w))
    {n m : ℕ} {x : List Bool} (hx : x ∈ stageMinCover c n m) :
    ∃ u ∈ f x, n ≤ u.length := by
  simp only [stageMinCover_eq, List.mem_filter] at hx
  have hcov := hx.1.2
  rw [isCoverAtStage_eq] at hcov
  cases hout : stageOutMin c m x with
  | none => simp [hout] at hcov
  | some u =>
    simp only [hout, decide_eq_true_eq] at hcov
    exact ⟨u, stageOutMin_sound hc hout, hcov⟩

private lemma stageMinCover_complete {f : List Bool →. List Bool} {c : Nat.Partrec.Code}
    (hc : ∀ w u : List Bool, u ∈ f w ↔ Encodable.encode u ∈ c.eval (Encodable.encode w))
    (hf : IsEndlessProcess f) (n : ℕ) :
    ∃ M, ∀ m ≥ M, (stageMinCover c n m).toFinset = endlessMinimalCover hf n := by
  let E := endlessMinimalCover hf n
  have h_exists (x : E) : ∃ Mx, ∀ m ≥ Mx,
      stageOutMin c m x.1 =
        some (Classical.choose ((mem_endlessMinimalCover_iff hf).mp x.2).1) := by
    have hmem := ((mem_endlessMinimalCover_iff hf).mp x.2).1
    exact stageOutMin_complete hc (Classical.choose_spec hmem).1
  classical
  choose Mx hMx using h_exists
  let M1 := E.attach.sup Mx
  refine ⟨M1, fun m hm ↦ ?_⟩
  have hsub_E : E ⊆ (stageMinCover c n m).toFinset := by
    intro x hx
    rw [List.mem_toFinset, stageMinCover_eq, List.mem_filter, List.mem_filter, List.mem_map]
    have hx_out := hMx ⟨x, hx⟩ m (le_trans (Finset.le_sup (Finset.mem_attach E ⟨x, hx⟩)) hm)
    have hx_spec := Classical.choose_spec ((mem_endlessMinimalCover_iff hf).mp hx).1
    have hlt_m : Computability.binaryWordEquiv.symm x < m := by
      have hxout' := hx_out
      rw [stageOutMin_eq] at hxout'
      split_ifs at hxout' with hlt
      exact hlt
    refine ⟨⟨⟨Computability.binaryWordEquiv.symm x, List.mem_range.mpr hlt_m,
        Equiv.apply_symm_apply _ _⟩, by
          rw [isCoverAtStage_eq, hx_out]
          simp [hx_spec.2]⟩, ?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range]
    intro i hi hcov_i
    rw [isCoverAtStage_eq] at hcov_i
    cases hout_i : stageOutMin c m (x.take i) with
    | none => simp [hout_i] at hcov_i
    | some ui =>
      simp only [hout_i, decide_eq_true_eq] at hcov_i
      have hmin := ((mem_endlessMinimalCover_iff hf).mp hx).2 (x.take i)
        ⟨ui, stageOutMin_sound hc hout_i, hcov_i⟩ (List.take_prefix i x)
      have hlen := congr_arg List.length hmin
      rw [List.length_take, Nat.min_eq_left hi.le] at hlen
      omega
  have h_eq : (stageMinCover c n m).toFinset = E := by
    refine (Finset.eq_of_subset_of_card_le hsub_E ?_).symm
    suffices h_sub2 : (stageMinCover c n m).toFinset ⊆ E by exact Finset.card_le_card h_sub2
    intro x' hx'
    obtain ⟨z, hzx'⟩ := PiNat.wordCylinder_nonempty (α := Bool) x'
    have hz_cov : z ∈ Set.univ := Set.mem_univ _
    rw [← endlessMinimalCover_univ hf n] at hz_cov
    rcases Set.mem_iUnion₂.mp hz_cov with ⟨x, hx, hzx⟩
    have hxx' : x = x' := by
      rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hzx hzx' with h1 | h2
      · exact stageMinCover_prefixFree c n m x (List.mem_toFinset.mp (hsub_E hx))
          x' (List.mem_toFinset.mp hx') h1
      · exact (stageMinCover_prefixFree c n m x' (List.mem_toFinset.mp hx')
          x (List.mem_toFinset.mp (hsub_E hx)) h2).symm
    exact hxx' ▸ hx
  exact h_eq

private lemma isDyadicRat_sum_two_inv_pow {L : List ℕ} :
    IsDyadicRat (L.map fun k ↦ (2 : ℚ)⁻¹ ^ k).sum := by
  let M := L.foldr max 0
  have hle : ∀ k ∈ L, k ≤ M := by
    intro k hk
    dsimp only [M]
    induction L with
    | nil => simp at hk
    | cons a t ih =>
      rcases List.mem_cons.mp hk with rfl | hk
      · exact le_max_left _ _
      · exact (ih hk).trans (le_max_right _ _)
  have hpow (k : ℕ) (hk : k ≤ M) : ((2 : ℚ)⁻¹ ^ k) = ((2 ^ (M - k) : ℕ) : ℚ) / 2 ^ M := by
    have h1 : (2 : ℚ) ^ M = 2 ^ k * 2 ^ (M - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [inv_pow, eq_div_iff (by positivity)]
    push_cast
    rw [h1]
    field_simp
  refine isDyadicRat_iff.mpr ⟨((L.map fun k ↦ (2 ^ (M - k) : ℤ)).sum), M, ?_⟩
  have hind : ∀ L' : List ℕ, (∀ k ∈ L', k ≤ M) →
      (L'.map fun k ↦ (2 : ℚ)⁻¹ ^ k).sum =
        ((L'.map fun k ↦ (2 ^ (M - k) : ℤ)).sum : ℚ) / 2 ^ M := by
    intro L'
    induction L' with
    | nil => intro _; simp
    | cons a t ih =>
      intro hL'
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div]
      rw [ih fun k hk ↦ hL' k (List.mem_cons_of_mem _ hk),
        hpow a (hL' a (List.mem_cons_self))]
      push_cast
      rfl
  exact hind L hle

private lemma stageMinCoverMatch_eq_solomonoffPredictor {f : List Bool →. List Bool}
    {c : Nat.Partrec.Code}
    (hc : ∀ w u : List Bool, u ∈ f w ↔ Encodable.encode u ∈ c.eval (Encodable.encode w))
    (hf : IsEndlessProcess f) (y : List Bool) {m : ℕ} {q : ℚ}
    (hq : stageMinCoverMatch c y m = some q) :
    (q : ℝ) = solomonoffPredictor f y ∧ IsDyadicRat q := by
  classical
  rw [stageMinCoverMatch_eq] at hq
  split_ifs at hq with hsum1
  · obtain rfl := Option.some.inj hq
    let E' := (stageMinCover c y.length m).toFinset
    have hE'_pf : InformationTheory.IsPrefixFree (E' : Set (List Bool)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, List.mem_toFinset] at ha hb
      exact stageMinCover_prefixFree c y.length m a ha b hb hab
    have hsum_map : ∀ {L : List (List Bool)}, L.Nodup →
        ((L.map fun x ↦ (2 : ℚ)⁻¹ ^ x.length).sum : ℝ) =
          ∑ x ∈ L.toFinset, (2 : ℝ)⁻¹ ^ x.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hL
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (mt List.mem_toFinset.mp hL.1), Rat.cast_add,
          ih hL.2, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
    have hE'_sum : (∑ x ∈ E', (2 : ℝ)⁻¹ ^ x.length) = 1 := by
      have hr := congr_arg ((↑) : ℚ → ℝ) hsum1
      rw [hsum_map (stageMinCover_nodup c y.length m)] at hr
      simpa using hr
    have hE'_univ : (⋃ x ∈ E', PiNat.wordCylinder x) = Set.univ :=
      wordCylinder_biUnion_eq_univ_of_sum_eq_one hE'_pf hE'_sum
    let F' := (stageMinCover c y.length m).filter fun x ↦
      match stageOutMin c m x with
      | none => false
      | some u => decide (y <+: u)
    have hF'_nodup : F'.Nodup := (stageMinCover_nodup c y.length m).filter _
    have hF'_sum : (((F'.map fun x ↦ (2 : ℚ)⁻¹ ^ x.length).sum : ℚ) : ℝ) =
        ∑ x ∈ F'.toFinset, (2 : ℝ)⁻¹ ^ x.length := hsum_map hF'_nodup
    have hF'_dyad : IsDyadicRat (F'.map fun x ↦ (2 : ℚ)⁻¹ ^ x.length).sum := by
      have hdy := isDyadicRat_sum_two_inv_pow (L := F'.map List.length)
      rwa [List.map_map] at hdy
    refine ⟨?_, hF'_dyad⟩
    have hE'_spec : ∀ x' ∈ E', ∃ u' ∈ f x', y.length ≤ u'.length := fun x' hx' ↦
      stageMinCover_sound hc (List.mem_toFinset.mp hx')
    have hF'_pf : InformationTheory.IsPrefixFree (F'.toFinset : Set (List Bool)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, List.mem_toFinset] at ha hb
      exact hE'_pf a (List.mem_toFinset.mpr (List.mem_of_mem_filter ha))
        b (List.mem_toFinset.mpr (List.mem_of_mem_filter hb)) hab
    let E := endlessMinimalCover hf y.length
    let F := E.filter fun x ↦ ∃ u ∈ f x, y <+: u
    have hF_pf : InformationTheory.IsPrefixFree (F : Set (List Bool)) := by
      intro a ha b hb hab
      exact endlessMinimalCover_prefixFree hf y.length a (Finset.mem_filter.mp ha).1
        b (Finset.mem_filter.mp hb).1 hab
    have hF_eq : solomonoffPredictor f y = ∑ x ∈ F, (2 : ℝ)⁻¹ ^ x.length :=
      solomonoffPredictor_eq_sum_endlessMinimalCover hf y fun x ↦ by simp [F, E]
    have hU : (⋃ x ∈ F'.toFinset, PiNat.wordCylinder x) = ⋃ x ∈ F, PiNat.wordCylinder x := by
      have hf_mono := (isProcess_iff.mp (isEndlessProcess_iff.mp hf).1).2
      apply Set.Subset.antisymm
      · refine Set.iUnion₂_subset fun x' hx' z hz ↦ ?_
        have hx'F : x' ∈ F' := List.mem_toFinset.mp hx'
        have hx'E : x' ∈ stageMinCover c y.length m := List.mem_of_mem_filter hx'F
        have hpred := List.of_mem_filter hx'F
        cases hout : stageOutMin c m x' with
        | none => simp [hout] at hpred
        | some u' =>
          simp only [hout, decide_eq_true_eq] at hpred
          have hu' : u' ∈ f x' := stageOutMin_sound hc hout
          obtain ⟨x, hxE, hxx'⟩ := Computability.exists_mem_minimalPrefixes_isPrefix
            (S := {w | ∃ u ∈ f w, y.length ≤ u.length}) ⟨u', hu', hpred.length_le⟩
          obtain ⟨u, hu, hlen⟩ := hxE.1
          have huu' : u <+: u' := by
            obtain ⟨t, ht⟩ := hxx'
            exact hf_mono x t u u' hu (ht ▸ hu')
          have hyu : y <+: u := by
            rw [List.prefix_iff_eq_take] at hpred huu' ⊢
            have h1 : u.take y.length = (u'.take u.length).take y.length :=
              congr_arg (List.take y.length) huu'
            rw [List.take_take, Nat.min_eq_left hlen, ← hpred] at h1
            exact h1.symm
          exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr
            ⟨(mem_endlessMinimalCover_iff hf).mpr hxE, u, hu, hyu⟩,
            PiNat.wordCylinder_subset_wordCylinder_iff.mpr hxx' hz⟩
      · refine Set.iUnion₂_subset fun x hx z hz ↦ ?_
        have hz_cov : z ∈ Set.univ := Set.mem_univ _
        rw [← hE'_univ] at hz_cov
        rcases Set.mem_iUnion₂.mp hz_cov with ⟨x', hx', hzx'⟩
        obtain ⟨u, hu, hyu⟩ := (Finset.mem_filter.mp hx).2
        have hxE := (Finset.mem_filter.mp hx).1
        have hE_cov : (⋃ w ∈ E, PiNat.wordCylinder w) = Set.univ :=
          endlessMinimalCover_univ hf y.length
        have hxx' : x <+: x' := by
          rcases PiNat.prefix_or_prefix_of_mem_wordCylinder hz hzx' with h1 | h2
          · exact h1
          · obtain ⟨u', hu', hlen'⟩ := hE'_spec x' hx'
            exact (((mem_endlessMinimalCover_iff hf).mp hxE).2 x' ⟨u', hu', hlen'⟩ h2) ▸
              List.prefix_refl _
        obtain ⟨t, ht⟩ := hxx'
        have hx'_cov : x' ∈ stageMinCover c y.length m := List.mem_toFinset.mp hx'
        have hx'_filt := hx'_cov
        rw [stageMinCover_eq, List.mem_filter] at hx'_filt
        have hcov := (List.mem_filter.mp hx'_filt.1).2
        rw [isCoverAtStage_eq] at hcov
        cases hout : stageOutMin c m x' with
        | none => simp [hout] at hcov
        | some u' =>
          have hu' : u' ∈ f x' := stageOutMin_sound hc hout
          have huu' : u <+: u' := hf_mono x t u u' hu (ht ▸ hu')
          have hyu' : y <+: u' := hyu.trans huu'
          refine Set.mem_iUnion₂.mpr ⟨x', List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨hx'_cov, by simp [hout, hyu']⟩), hzx'⟩
    have hm := congr_arg Computability.fairCoinMeasure hU
    rw [show (⋃ x ∈ F'.toFinset, PiNat.wordCylinder x) =
        ⋃ x ∈ (F'.toFinset : Set (List Bool)), PiNat.wordCylinder x from rfl,
      show (⋃ x ∈ F, PiNat.wordCylinder x) =
        ⋃ x ∈ (F : Set (List Bool)), PiNat.wordCylinder x from rfl,
      Computability.fairCoinMeasure_biUnion_of_isPrefixFree hF'_pf,
      Computability.fairCoinMeasure_biUnion_of_isPrefixFree hF_pf,
      Finset.tsum_subtype' F'.toFinset fun s : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ s.length,
      Finset.tsum_subtype' F fun s : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ s.length] at hm
    have hconv (S : Finset (List Bool)) :
        (∑ s ∈ S, (2 : ℝ≥0∞)⁻¹ ^ s.length).toReal = ∑ s ∈ S, (2 : ℝ)⁻¹ ^ s.length := by
      have hne : ∑ s ∈ S, (2 : ℝ≥0∞)⁻¹ ^ s.length ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun s _ ↦ ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
      rw [ENNReal.toReal_sum fun s _ ↦ ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hr := congr_arg ENNReal.toReal hm
    rw [hconv F'.toFinset, hconv F] at hr
    rw [hF'_sum, hr, ← hF_eq]

private lemma stageMinCoverMatch_exists {f : List Bool →. List Bool} {c : Nat.Partrec.Code}
    (hc : ∀ w u : List Bool, u ∈ f w ↔ Encodable.encode u ∈ c.eval (Encodable.encode w))
    (hf : IsEndlessProcess f) (y : List Bool) :
    ∃ m, (stageMinCoverMatch c y m).isSome := by
  obtain ⟨M, hM⟩ := stageMinCover_complete hc hf y.length
  refine ⟨M, ?_⟩
  rw [stageMinCoverMatch_eq]
  have hsum : ((stageMinCover c y.length M).map fun x ↦ (2 : ℚ)⁻¹ ^ x.length).sum = 1 := by
    have hnodup := stageMinCover_nodup c y.length M
    have hr : (((stageMinCover c y.length M).map
        fun x ↦ (2 : ℚ)⁻¹ ^ x.length).sum : ℝ) = 1 := by
      have hmap : ∀ {L : List (List Bool)}, L.Nodup →
          ((L.map fun x ↦ (2 : ℚ)⁻¹ ^ x.length).sum : ℝ) =
            ∑ x ∈ L.toFinset, (2 : ℝ)⁻¹ ^ x.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons a t ih =>
          rw [List.nodup_cons] at hL
          rw [List.map_cons, List.sum_cons, List.toFinset_cons,
            Finset.sum_insert (mt List.mem_toFinset.mp hL.1), Rat.cast_add,
            ih hL.2, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
      rw [hmap hnodup, hM M le_rfl, endlessMinimalCover_sum_eq_one hf y.length]
    exact Rat.cast_injective (hr.trans Rat.cast_one.symm)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hsum h]
  rfl

/-- Backward direction of **Theorem 13** (`main.tex:1785-1816`): if `f` is an endless process,
then `solomonoffPredictor f` is a binary-computable sequential distribution. -/
lemma isBinaryComputableDist_solomonoffPredictor_of_isEndlessProcess
    {f : List Bool →. List Bool} (hf : IsEndlessProcess f) :
    IsBinaryComputableDist (solomonoffPredictor f) := by
  refine isBinaryComputableDist_iff.mpr
    ⟨solomonoffPredictor_isSeqDistribution_of_isEndlessProcess hf, ?_⟩
  have hf_rec : Partrec f := (isProcess_iff.mp (isEndlessProcess_iff.mp hf).1).1
  let g : ℕ →. ℕ := fun n ↦
    (f ((Encodable.decode (α := List Bool) n).getD [])).map Encodable.encode
  have hg : Nat.Partrec g := by
    rw [← Partrec.nat_iff]
    exact (hf_rec.comp (Primrec.option_getD.comp (Primrec.decode (α := List Bool))
      (Primrec.const [])).to_comp).map (Computable.encode.comp Computable.snd)
  obtain ⟨c, hc0⟩ := Nat.Partrec.Code.exists_code.mp hg
  have hc : ∀ w u : List Bool, u ∈ f w ↔ Encodable.encode u ∈ c.eval (Encodable.encode w) := by
    intro w u
    rw [hc0]
    simp only [g, Encodable.encodek, Option.getD_some, Part.mem_map_iff]
    exact ⟨fun hu ↦ ⟨u, hu, rfl⟩, fun ⟨u', hu', heq⟩ ↦ Encodable.encode_inj.mp heq ▸ hu'⟩
  let qPart : List Bool →. ℚ := fun y ↦ Nat.rfindOpt fun m ↦ stageMinCoverMatch c y m
  have hdom : ∀ y, (qPart y).Dom := fun y ↦ by
    obtain ⟨m, hm⟩ := stageMinCoverMatch_exists hc hf y
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hm
    exact Nat.rfindOpt_dom.mpr ⟨m, q, hq⟩
  let q : List Bool → ℚ := fun y ↦ (qPart y).get (hdom y)
  have hq_comp : Computable q := by
    have hq_part : Partrec qPart := Partrec.rfindOpt (computable_stageMinCoverMatch c).partrec₂
    exact Partrec.of_eq_tot hq_part (fun y ↦ Part.get_mem (hdom y))
  have hq_spec (y : List Bool) :
      ((q y : ℚ) : ℝ) = solomonoffPredictor f y ∧ IsDyadicRat (q y) := by
    obtain ⟨m, hm⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom y))
    exact stageMinCoverMatch_eq_solomonoffPredictor hc hf y hm
  exact ⟨q, hq_comp, fun y ↦ (hq_spec y).2, fun y ↦ (hq_spec y).1.symm⟩

end Papers.arxiv_2401_13066
