module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fox, Chaitanya Karamchedu, "A
   Refinement of the McCreight-Meyer Union Theorem", arXiv:2406.08600,
   https://arxiv.org/abs/2406.08600, DOI: https://doi.org/10.1007/s00153-026-01036-0. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Nondeterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Space
public import PaperLib.Computability.Complexity.WordBlumMeasure

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Hardwire
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import CslibFrontier.Computability.Machines.Turing.TM2.Encoding
import CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2
import CslibFrontier.Computability.Machines.Turing.TM2.PolyTime
import CslibFrontier.Computability.Machines.Turing.TM2.Simulation
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Computability.PartrecBasis
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import TauCeti.Computability.Primrec.List

/-!
# Multi-Tape Turing-Machine Acceptable Numbering and Blum Time/Space Measures

Genuine deterministic multi-tape Turing-machine instantiations of `AcceptableNumbering Bool` and
`WordBlumMeasure` backed by upstream `CslibFrontier` multi-tape Turing-machine descriptions
(`Turing.MultiTapeTM.Universal.Desc`), together with primitive-recursive / computable resource
predicates for deterministic step count, deterministic visited work-tape cells, and nondeterministic
all-branches halting time:

- `Papers.arxiv_2406_08600.tmWordNumbering`: acceptable Gödel numbering of partial computable
  binary-word functions `List Bool →. List Bool` given by executing multi-tape Turing-machine
  descriptions `Turing.MultiTapeTM.Universal.Desc` (with Rogers admissibility proved by compiling
  any `Partrec₂` family via `Turing.PartrecToTM2.finProgram` +
  `Turing.MultiTapeTM.exists_partial_iterateWhile` and specializing the index parameter via the
  native s-m-n construction `Turing.MultiTapeTM.Universal.hardwire`).
- `Papers.arxiv_2406_08600.tmTimeMeasure`: the Blum time complexity measure `DTIME` counting the
  exact halting step of a multi-tape Turing machine.
- `Papers.arxiv_2406_08600.tmSpaceMeasure`: the Blum space complexity measure `DSPACE` counting
  the exact number of work-tape cells visited (`Universal.simSpace`, `simSpace_mono`,
  `simSpace_eq_of_halted`) by a halting multi-tape Turing machine, with Blum's decidability axiom
  proved by configuration counting via `Universal.length_eCfg_le_space` and
  `Universal.eCfg.injective`.
- `Papers.arxiv_2406_08600.haltsInSpaceBool` and
  `Papers.arxiv_2406_08600.ntmRunsInTimeBool`: computable monotone bounded-resource deciders for
  deterministic space and nondeterministic all-branches halting time (covering `NTIME`, `BPTIME`,
  `PPTIME`, `RTIME`, `SharpTIME`, `UTIME`, `ParityTIME`, `ModTIME`, and `ATIME`).

## References

* Matthew Fox and Chaitanya Karamchedu, *A Refinement of the McCreight-Meyer Union Theorem*,
  Archive for Mathematical Logic (2026), `arXiv:2406.08600`,
  DOI `10.1007/s00153-026-01036-0`.
-/

public section

namespace Papers.arxiv_2406_08600

open PaperLib PaperLib.Computability Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-! ### Decoding `ℕ` codes into multi-tape Turing-machine descriptions -/

/-- Total primitive recursive surjection from program indices `e : ℕ` onto multi-tape Turing-machine
descriptions `Turing.MultiTapeTM.Universal.Desc`. -/
def descOfCode (e : ℕ) : Desc :=
  (Encodable.decode (α := Desc) e).getD default

/-- `descOfCode` is primitive recursive. -/
theorem primrec_descOfCode : Primrec descOfCode :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const default)

@[simp]
theorem descOfCode_encode (d : Desc) : descOfCode (Encodable.encode d) = d := by
  simp [descOfCode]

private lemma primrec_map_eBit : Primrec fun x : List Bool ↦ x.map eBit :=
  Primrec.list_map Primrec.id ((Primrec.dom_finite eBit).comp Primrec.snd).to₂

private lemma primrec_neZero : Primrec fun n : ℕ ↦ n != 0 :=
  (Primrec.not.comp (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide).of_eq fun n ↦ by
    cases n <;> rfl

private lemma primrec_map_neZero : Primrec fun l : List ℕ ↦ l.map (· != 0) :=
  Primrec.list_map Primrec.id (primrec_neZero.comp Primrec.snd).to₂

private lemma map_neZero_map_eBit (y : List Bool) : (y.map eBit).map (· != 0) = y := by
  rw [List.map_map]
  exact List.map_id'' (fun b ↦ by cases b <;> rfl) y

/-! ### Sentinel bit-packing between `List Bool` and positive natural numbers -/

private def packBits : List Bool → ℕ
  | [] => 1
  | b :: bs => Nat.bit b (packBits bs)

private lemma packBits_pos : ∀ y : List Bool, 0 < packBits y
  | [] => Nat.one_pos
  | false :: bs => by
    have := packBits_pos bs
    change 0 < 2 * packBits bs
    omega
  | true :: bs => by
    have := packBits_pos bs
    change 0 < 2 * packBits bs + 1
    omega

private lemma bits_packBits : ∀ y : List Bool, (packBits y).bits = y ++ [true]
  | [] => rfl
  | b :: bs => by
    have hne : packBits bs ≠ 0 := (packBits_pos bs).ne'
    change (Nat.bit b (packBits bs)).bits = b :: (bs ++ [true])
    rw [Nat.bits_append_bit (packBits bs) b (fun h ↦ absurd h hne), bits_packBits bs]

private lemma dropLast_bits_packBits (y : List Bool) : (packBits y).bits.dropLast = y := by
  rw [bits_packBits, List.dropLast_concat]

private lemma list_reverse_tail_reverse {β : Type*} (l : List β) :
    l.reverse.tail.reverse = l.dropLast := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a _ => simp

private lemma primrec_packBits : Primrec packBits := by
  have hstep : Primrec₂ fun (_ : List Bool) (p : Bool × ℕ) ↦ Nat.bit p.1 p.2 :=
    (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))).to₂.of_eq
      fun _ (b, _) ↦ by cases b <;> rfl
  refine (Primrec.list_foldr Primrec.id (Primrec.const 1) hstep).of_eq fun y ↦ ?_
  induction y with
  | nil => rfl
  | cons b bs ih =>
    dsimp only [id_eq] at ih ⊢
    rw [List.foldr_cons, ih]
    rfl

private lemma primrec_dropLast_bool : Primrec (List.dropLast : List Bool → List Bool) :=
  (Primrec.list_reverse.comp (Primrec.list_tail.comp Primrec.list_reverse)).of_eq
    list_reverse_tail_reverse

/-! ### Primitive recursiveness of `Universal.hardwire d₀` for a fixed description `d₀` -/

private lemma primrec_key_mk {β : Type*} [Primcodable β]
    {s : β → ℕ} {inp : β → Option ℕ} {w : β → List (Option ℕ)}
    (hs : Primrec s) (hi : Primrec inp) (hw : Primrec w) :
    Primrec fun b ↦ (⟨s b, inp b, w b⟩ : Key) :=
  (Primrec.of_equiv_symm (e := Key.equivTuple)).comp (Primrec.pair hs (Primrec.pair hi hw))

private lemma primrec_hardwire_const (d₀ : Desc) : Primrec fun p : List Bool ↦ hardwire d₀ p := by
  let bSyms : List (Option ℕ) := [none, some 0, some 1]
  let noneWork : List (Option ℕ) := none :: List.replicate d₀.tapes none
  let tailEntries : List (Key × Act) :=
    Hardwire.copyEntries d₀.tapes ++
      Redirect.rewindEntries 2 none (List.replicate d₀.tapes none) (2 * d₀.q₀ + 1) ++
      Redirect.redirect (fun q ↦ 2 * q + 1) none [] 0 id d₀.table
  have hact0 : Primrec fun p : List Bool ↦
      (⟨.zero, [(some (some Redirect.marker), .pos)], none, some (2 * p.length + 4)⟩ : Act) :=
    (Primrec.of_equiv_symm (e := Act.equivTuple)).comp
      (Primrec.pair (Primrec.const SignType.zero)
        (Primrec.pair
          (Primrec.const ([(some (some Redirect.marker), SignType.pos)] :
            List (Option (Option ℕ) × SignType)))
          (Primrec.pair (Primrec.const none)
            (Primrec.option_some.comp
              (Primrec.nat_add.comp
                (Primrec.nat_mul.comp (Primrec.const 2) Primrec.list_length)
                (Primrec.const 4))))))
  have hfirst : Primrec fun p : List Bool ↦
      bSyms.map fun r ↦
        ((⟨0, r, noneWork⟩ : Key),
          (⟨.zero, [(some (some Redirect.marker), .pos)], none, some (2 * p.length + 4)⟩ : Act)) :=
    Primrec.list_map (Primrec.const bSyms)
      (Primrec.pair
        (primrec_key_mk (Primrec.const 0) Primrec.snd (Primrec.const noneWork))
        (hact0.comp Primrec.fst)).to₂
  have hactBit : Primrec fun bi : Bool × ℕ ↦
      (⟨.zero, [(some (some (eBit bi.1)), .pos)], none, some (2 * bi.2 + 4)⟩ : Act) := by
    have hwt : Primrec fun bi : Bool × ℕ ↦
        ([(some (some (eBit bi.1)), SignType.pos)] : List (Option (Option ℕ) × SignType)) :=
      Primrec.list_cons.comp
        (Primrec.pair
          (Primrec.option_some.comp (Primrec.option_some.comp
            ((Primrec.dom_finite eBit).comp Primrec.fst)))
          (Primrec.const SignType.pos))
        (Primrec.const [])
    have hst : Primrec fun bi : Bool × ℕ ↦ some (2 * bi.2 + 4) :=
      Primrec.option_some.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 4))
    exact (Primrec.of_equiv_symm (e := Act.equivTuple)).comp
      (Primrec.pair (Primrec.const SignType.zero)
        (Primrec.pair hwt (Primrec.pair (Primrec.const none) hst)))
  have hbiList : Primrec fun bi : Bool × ℕ ↦
      bSyms.map fun r ↦
        ((⟨2 * bi.2 + 6, r, noneWork⟩ : Key),
          (⟨.zero, [(some (some (eBit bi.1)), .pos)], none, some (2 * bi.2 + 4)⟩ : Act)) :=
    Primrec.list_map (Primrec.const bSyms)
      (Primrec.pair
        (primrec_key_mk
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst))
            (Primrec.const 6))
          Primrec.snd
          (Primrec.const noneWork))
        (hactBit.comp Primrec.fst)).to₂
  have hrevGet : Primrec₂ fun (p : List Bool) (idx : ℕ) ↦
      match p.reverse[idx]? with
      | none => ([] : List (Key × Act))
      | some b =>
        bSyms.map fun r ↦
          ((⟨2 * idx + 6, r, noneWork⟩ : Key),
            (⟨.zero, [(some (some (eBit b)), .pos)], none, some (2 * idx + 4)⟩ : Act)) :=
    (Primrec.option_casesOn
      (Primrec.list_getElem?.comp (Primrec.list_reverse.comp Primrec.fst) Primrec.snd)
      (Primrec.const [])
      (hbiList.comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂).to₂.of_eq
      fun p idx ↦ by cases p.reverse[idx]? <;> rfl
  have hsecond : Primrec fun p : List Bool ↦
      p.reverse.zipIdx.flatMap fun bi ↦
        bSyms.map fun r ↦
          ((⟨2 * bi.2 + 6, r, noneWork⟩ : Key),
            (⟨.zero, [(some (some (eBit bi.1)), .pos)], none, some (2 * bi.2 + 4)⟩ : Act)) := by
    refine (Primrec.list_foldr (Primrec.list_range.comp Primrec.list_length) (Primrec.const [])
      (Primrec.list_append.comp
        (hrevGet.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun p ↦ ?_
    have hgen : ∀ (l : List Bool) (k : ℕ),
        (List.range l.length).foldr
          (fun idx acc ↦
            (match l[idx]? with
              | none => []
              | some b =>
                bSyms.map fun r ↦
                  ((⟨2 * (idx + k) + 6, r, noneWork⟩ : Key),
                    (⟨.zero, [(some (some (eBit b)), .pos)], none,
                      some (2 * (idx + k) + 4)⟩ : Act))) ++ acc)
          [] =
        (l.zipIdx k).flatMap fun bi ↦
          bSyms.map fun r ↦
            ((⟨2 * bi.2 + 6, r, noneWork⟩ : Key),
              (⟨.zero, [(some (some (eBit bi.1)), .pos)], none, some (2 * bi.2 + 4)⟩ : Act)) := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons b bs ih =>
        intro k
        rw [List.length_cons, List.range_succ_eq_map, List.foldr_cons, List.foldr_map,
          List.zipIdx_cons, List.flatMap_cons]
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, zero_add]
        congr 1
        simpa only [show ∀ idx, idx + 1 + k = idx + (k + 1) from fun _ ↦ by omega] using ih (k + 1)
    simpa [List.length_reverse] using hgen p.reverse 0
  have htable : Primrec fun p : List Bool ↦ (hardwire d₀ p).table :=
    (Primrec.list_append.comp (Primrec.list_append.comp hfirst hsecond)
      (Primrec.const tailEntries)).of_eq fun p ↦ by
      change (_ ++ _) ++ tailEntries =
        (bSyms.map _ ++ p.reverse.zipIdx.flatMap _) ++ _ ++ _ ++ _
      simp only [Redirect.bitSyms, bSyms, tailEntries, noneWork, List.append_assoc]
  exact ((Primrec.of_equiv_symm (e := Desc.equivTuple)).comp
    (g := fun p : List Bool ↦ (d₀.tapes + 1, 0, (hardwire d₀ p).table))
    (Primrec.pair (Primrec.const (d₀.tapes + 1))
      (Primrec.pair (Primrec.const 0) htable))).of_eq fun _ ↦ rfl

/-! ### Compiling any `Partrec₂` family `ℕ → List Bool →. List Bool` to a multi-tape TM -/

private def tm2Round {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) (o : Option (TM2.Cfg Γ Λ σ)) : Option (TM2.Cfg Γ Λ σ) :=
  o.elim none fun c ↦ if c.l.isSome then some (TM2.stepTotal M c) else none

private lemma tm2Round_polyTime {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    {Λ σ : Type} [Finite Λ] [Finite σ] [∀ k, Finite (Γ k)] (M : Λ → TM2.Stmt Γ Λ σ) :
    ComputableInPolyTime (tm2Round M) (encOption TM2.encCfg) (encOption TM2.encCfg) := by
  open ComputableInPolyTime in
  refine optionElimWithInput
    (body := fun _ c ↦ if c.l.isSome then some (TM2.stepTotal M c) else none)
    id' (const none) ?_
  have hc := snd (encOption (TM2.encCfg (Γ := Γ) (Λ := Λ) (σ := σ)))
    (TM2.encCfg (Γ := Γ) (Λ := Λ) (σ := σ))
  exact ite' (encC := encBool) ((of_finite Option.isSome).comp (TM2.cfg_label.comp hc))
    ((optionSome TM2.encCfg).comp ((TM2.stepTotal_polyTime M).comp hc)) (const none)

private lemma exists_iterate_stepTotal_of_reaches {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} {M : Λ → TM2.Stmt Γ Λ σ} {a b : TM2.Cfg Γ Λ σ}
    (h : StateTransition.Reaches (TM2.step M) a b) :
    ∃ T, (TM2.stepTotal M)^[T] a = b ∧ ∀ n < T, ((TM2.stepTotal M)^[n] a).l.isSome := by
  induction h with
  | refl => exact ⟨0, rfl, fun n hn ↦ absurd hn (Nat.not_lt_zero n)⟩
  | @tail c d _ hcd ih =>
    obtain ⟨T, hT, hlt⟩ := ih
    have hc : c.l.isSome := by
      rcases c with ⟨_ | _, _, _⟩
      · exact absurd hcd (by simp [TM2.step])
      · rfl
    refine ⟨T + 1, ?_, fun n hn ↦ ?_⟩
    · rw [Function.iterate_succ_apply', hT, TM2.stepTotal_of_step, Option.mem_def.1 hcd,
        Option.getD_some]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · exact hlt n hn
      · rwa [hT]

private lemma reaches_iterate_stepTotal {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} {M : Λ → TM2.Stmt Γ Λ σ} (a : TM2.Cfg Γ Λ σ) :
    ∀ n : ℕ, StateTransition.Reaches (TM2.step M) a ((TM2.stepTotal M)^[n] a)
  | 0 => .refl
  | n + 1 => by
    let c := (TM2.stepTotal M)^[n] a
    have ih := reaches_iterate_stepTotal (M := M) a n
    rw [Function.iterate_succ_apply', TM2.stepTotal_of_step]
    cases hs : TM2.step M c with
    | none => simpa [c] using ih
    | some d => exact ih.tail (Option.mem_def.mpr hs)

private lemma iterate_tm2Round {K : Type} [DecidableEq K] {Γ : K → Type}
    {Λ σ : Type} {M : Λ → TM2.Stmt Γ Λ σ} {a : TM2.Cfg Γ Λ σ} {T : ℕ}
    (hlt : ∀ n < T, ((TM2.stepTotal M)^[n] a).l.isSome) :
    ∀ n ≤ T, (tm2Round M)^[n] (some a) = some ((TM2.stepTotal M)^[n] a) := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
    simp [tm2Round, hlt n (by omega)]

private def readPackedBits (c : ToPartrec.Code)
    (cfg : TM2.Cfg (fun _ : PartrecToTM2.K' ↦ PartrecToTM2.Γ')
      (PartrecToTM2.Label c) (Option PartrecToTM2.Γ')) : List Bool :=
  (((cfg.stk PartrecToTM2.K'.main).filter fun x ↦ x != PartrecToTM2.Γ'.cons).map
    fun x ↦ x == PartrecToTM2.Γ'.bit1).dropLast

private lemma readPackedBits_halt (c : ToPartrec.Code) (y : List Bool)
    (cfg : TM2.Cfg (fun _ : PartrecToTM2.K' ↦ PartrecToTM2.Γ')
      (PartrecToTM2.Label c) (Option PartrecToTM2.Γ'))
    (h : cfg.mapLabel Subtype.val = PartrecToTM2.halt [packBits y]) :
    readPackedBits c cfg = y := by
  have hstk : cfg.stk PartrecToTM2.K'.main = PartrecToTM2.trList [packBits y] := by
    simpa [PartrecToTM2.halt, TM2.Cfg.mapLabel] using
      congrFun (congrArg TM2.Cfg.stk h) PartrecToTM2.K'.main
  have hdig : (((cfg.stk PartrecToTM2.K'.main).filter fun x ↦ x != PartrecToTM2.Γ'.cons).map
      fun x ↦ x == PartrecToTM2.Γ'.bit1) = (packBits y).bits := by
    rw [hstk, PartrecToTM2.trList, PartrecToTM2.trList, PartrecToTM2.trNat_eq_map_bits]
    simp only [List.filter_append, List.map_append, List.filter_map, List.map_map]
    rw [List.filter_eq_self.2 fun b _ ↦ by cases b <;> rfl,
      List.map_congr_left (g := id) fun b _ ↦ by cases b <;> rfl]
    simp
  rw [readPackedBits, hdig, dropLast_bits_packBits]

private lemma exists_desc_for_partrec₂ {ψ : ℕ → List Bool →. List Bool} (hψ : Partrec₂ ψ) :
    ∃ d₀ : Desc, ∀ (i : ℕ) (x : List Bool),
      ((d₀.eval ((encPair encNat encBits (i, x)).map eBit)).map (List.map (· != 0))) = ψ i x := by
  open ComputableInPolyTime PartrecToTM2 in
  let g₂ : ℕ → ℕ →. ℕ := fun i m ↦ (ψ i m.bits.dropLast).map packBits
  have hg₂ : Partrec₂ g₂ :=
    Partrec.map
      (hψ.comp Computable.fst
        (primrec_dropLast_bool.comp (primrec_bits.comp Primrec.snd)).to_comp)
      (primrec_packBits.comp Primrec.snd).to_comp.to₂
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₂.mpr hg₂)
  have heval : ∀ (i : ℕ) (x : List Bool),
      c.eval [i, packBits x] = (ψ i x).map fun y ↦ [packBits y] := fun i x ↦ by
    have hv := hc ⟨[i, packBits x], rfl⟩
    simp only [g₂, List.Vector.head, List.Vector.tail, dropLast_bits_packBits] at hv
    exact hv
  let M := finProgram c
  let start : ℕ × List Bool → TM2.Cfg (fun _ : K' ↦ Γ') (Label c) (Option Γ') :=
    fun p ↦ finInit c [p.1, packBits p.2]
  have hstart : ComputableInPolyTime start (encPair encNat encBits) TM2.encCfg := by
    let digit : Bool → Γ' := fun b ↦ if b then Γ'.bit1 else Γ'.bit0
    have hdigit : ComputableInPolyTime digit encBool (encFinite Γ') := of_finite _
    have hiBits : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1.bits)
        (encPair encNat encBits) encBits :=
      (of_eq (f := fun n : ℕ ↦ n.bits) (encIn := encNat) (encOut := encBits) fun _ ↦ rfl).comp
        (fst encNat encBits)
    have hiTr := (ComputableInPolyTime.map hdigit).comp (bitsToList.comp hiBits)
    have hxTr := (ComputableInPolyTime.map hdigit).comp (bitsToList.comp (snd encNat encBits))
    have hmain := listAppend' hiTr
      (listAppend' (const [Γ'.cons])
        (listAppend' hxTr (const [Γ'.bit1, Γ'.cons])))
    refine TM2.cfg_mk (const _) (const none) (dpi fun k ↦ ?_)
    cases k
    · have hstk_eq : (fun p : ℕ × List Bool ↦
          p.1.bits.map digit ++ ([Γ'.cons] ++ (p.2.map digit ++ [Γ'.bit1, Γ'.cons]))) =
          (fun p : ℕ × List Bool ↦ (start p).stk K'.main) :=
        funext fun (i, x) ↦ by
          simp [start, finInit, PartrecToTM2.init, TM2.Cfg.mapLabel, trList, trNat_eq_map_bits,
            bits_packBits, digit, List.append_assoc]
      exact hstk_eq ▸ hmain
    all_goals exact const []
  have hread : ComputableInPolyTime (readPackedBits c) TM2.encCfg encBits := by
    have hstack := (dpi_apply _ K'.main).comp
      (TM2.cfg_stacks (Γ := fun _ : K' ↦ Γ') (Λ := Label c) (σ := Option Γ'))
    have hkeep : ComputableInPolyTime (fun x : Γ' ↦ x != Γ'.cons) (encFinite Γ') encBool :=
      of_finite _
    have hbit : ComputableInPolyTime (fun x : Γ' ↦ x == Γ'.bit1) (encFinite Γ') encBool :=
      of_finite _
    have hraw : ComputableInPolyTime
        (fun cfg : TM2.Cfg (fun _ : K' ↦ Γ') (Label c) (Option Γ') ↦
          ((cfg.stk K'.main).filter fun x ↦ x != Γ'.cons).map fun x ↦ x == Γ'.bit1)
        TM2.encCfg encBits :=
      listToBits.comp ((ComputableInPolyTime.map hbit).comp
        ((ComputableInPolyTime.filter hkeep).comp hstack))
    have hdrop : ComputableInPolyTime (List.dropLast : List Bool → List Bool) encBits encBits :=
      (funext list_reverse_tail_reverse) ▸ (bitsReverse.comp (bitsTail.comp bitsReverse))
    exact hdrop.comp hraw
  let finFn : Option (TM2.Cfg (fun _ : K' ↦ Γ') (Label c) (Option Γ')) → List Bool :=
    fun o ↦ (o.map (readPackedBits c)).getD []
  have hfin : ComputableInPolyTime finFn (encOption TM2.encCfg) encBits :=
    optionGetDWithInput (optionMapWithInput (f := fun _ cfg ↦ readPackedBits c cfg) id'
      (hread.comp (snd _ _))) (const [])
  obtain ⟨k, State, hStateFin, tm, C, D, hterm, hdiv⟩ :=
    exists_partial_iterateWhile
      (init := fun p : ℕ × List Bool ↦ some (start p))
      (step := tm2Round M)
      (fin := finFn)
      ((optionSome TM2.encCfg).comp hstart)
      (tm2Round_polyTime M)
      hfin
  cases nonempty_fintype State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d₀ : Desc := desc eS eBit tm
  refine ⟨d₀, fun i x ↦ ?_⟩
  have hfinEv := eval_finProgram c [i, packBits x]
  rw [heval i x] at hfinEv
  by_cases hdom : (ψ i x).Dom
  · let y : List Bool := (ψ i x).get hdom
    have hy : y ∈ ψ i x := Part.get_mem hdom
    have hmem : halt [packBits y] ∈
        TM2.Cfg.mapLabel Subtype.val <$> StateTransition.eval (TM2.step M) (start (i, x)) := by
      rw [hfinEv]
      exact Part.mem_map halt (Part.mem_map (fun z ↦ [packBits z]) hy)
    obtain ⟨b, hb, hbhalt⟩ := (Part.mem_map_iff _).mp hmem
    obtain ⟨hreach, hstepNone⟩ := StateTransition.mem_eval.mp hb
    obtain ⟨T, hT, hlt⟩ := exists_iterate_stepTotal_of_reaches hreach
    have hiter := iterate_tm2Round (M := M) hlt
    have hbl : b.l = none := by
      rcases hba : b with ⟨_ | _, _, _⟩
      · rfl
      · rw [hba] at hstepNone; simp [TM2.step] at hstepNone
    let l : ℕ := (Finset.range (T + 1)).sup fun n ↦
      (encOption TM2.encCfg ((tm2Round M)^[n] (some (start (i, x))))).length
    have hcompTS := hterm (i, x) T l
      (fun n hn ↦ Finset.le_sup
        (f := fun n ↦ (encOption TM2.encCfg ((tm2Round M)^[n] (some (start (i, x))))).length)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
      (fun n hn ↦ by rw [hiter (n + 1) hn]; simp)
      (by rw [Function.iterate_succ_apply', hiter T le_rfl, hT]; simp [tm2Round, hbl])
    have hfinEq : finFn ((tm2Round M)^[T] (some (start (i, x)))) = y := by
      simp [finFn, hiter T le_rfl, hT, readPackedBits_halt c y b hbhalt]
    have htmComp : tm.Computes (encPair encNat encBits (i, x)) y := by
      simpa [encBits, hfinEq] using hcompTS.1
    have hdComp : d₀.Computes ((encPair encNat encBits (i, x)).map eBit) (y.map eBit) :=
      (Desc.computes_desc eS eBit tm _ y).mpr htmComp
    ext w
    rw [Part.mem_map_iff]
    constructor
    · rintro ⟨o, ho, rfl⟩
      have ho' : d₀.Computes ((encPair encNat encBits (i, x)).map eBit) o :=
        Desc.mem_eval_iff_computes.mp ho
      have heqo : o = y.map eBit := by
        obtain ⟨t₁, ht₁⟩ := ho'
        obtain ⟨t₂, ht₂⟩ := hdComp
        have h1 := simulate_eq_of_halted (Nat.le_max_left t₁ t₂) ht₁
        have h2 := simulate_eq_of_halted (Nat.le_max_right t₁ t₂) ht₂
        exact (Prod.mk.inj (h1.symm.trans h2)).1
      rw [heqo, map_neZero_map_eBit]
      exact hy
    · intro hw
      have hwy : w = y := Part.mem_unique hw hy
      exact ⟨y.map eBit, Desc.mem_eval_iff_computes.mpr hdComp, by rw [hwy, map_neZero_map_eBit]⟩
  · have hnoEval : ∀ b, b ∉ StateTransition.eval (TM2.step M) (start (i, x)) := by
      intro b hb
      have hmap : b.mapLabel Subtype.val ∈ halt <$> Part.map (fun y ↦ [packBits y]) (ψ i x) :=
        hfinEv ▸ Part.mem_map _ hb
      obtain ⟨_, h1, -⟩ := (Part.mem_map_iff halt).mp hmap
      obtain ⟨y, hy, -⟩ := (Part.mem_map_iff _).mp h1
      exact hdom (Part.dom_iff_mem.mpr ⟨y, hy⟩)
    have hallSome : ∀ n : ℕ, ((TM2.stepTotal M)^[n] (start (i, x))).l.isSome = true := by
      intro n
      rcases hl : ((TM2.stepTotal M)^[n] (start (i, x))).l with _ | lbl
      · exfalso
        refine hnoEval ((TM2.stepTotal M)^[n] (start (i, x))) (StateTransition.mem_eval.mpr ?_)
        refine ⟨reaches_iterate_stepTotal (start (i, x)) n, ?_⟩
        rcases hcfg : (TM2.stepTotal M)^[n] (start (i, x)) with ⟨_ | _, _, _⟩
        · rfl
        · rw [hcfg] at hl; simp at hl
      · rfl
    have hiterAll : ∀ n : ℕ,
        (tm2Round M)^[n] (some (start (i, x))) =
          some ((TM2.stepTotal M)^[n] (start (i, x))) := fun n ↦
      iterate_tm2Round (M := M) (T := n) (fun m _ ↦ hallSome m) n le_rfl
    have hnotHalts : ¬ tm.Halts (encPair encNat encBits (i, x)) :=
      hdiv (i, x) fun n ↦ by rw [hiterAll (n + 1)]; simp
    have hdNotHalts : ¬ d₀.Halts ((encPair encNat encBits (i, x)).map eBit) := by
      rwa [Desc.halts_desc]
    ext w
    simp only [Part.mem_map_iff, Desc.mem_eval_iff_computes]
    constructor
    · rintro ⟨o, ho, -⟩
      exact absurd (Desc.halts_iff_exists_computes.mpr ⟨o, ho⟩) hdNotHalts
    · intro hw
      exact absurd (Part.dom_iff_mem.mpr ⟨w, hw⟩) hdom

/-- Acceptable Gödel numbering of partial computable binary-word functions `List Bool →. List Bool`
given by executing multi-tape Turing-machine descriptions `Turing.MultiTapeTM.Universal.Desc`. -/
noncomputable def tmWordNumbering : AcceptableNumbering Bool where
  eval e x := ((descOfCode e).eval (x.map eBit)).map (List.map (· != 0))
  partrec_eval := by
    have hpair : Computable fun p : ℕ × List Bool ↦ (descOfCode p.1, p.2.map eBit) :=
      Computable.pair (primrec_descOfCode.to_comp.comp Computable.fst)
        (primrec_map_eBit.to_comp.comp Computable.snd)
    have hev : Partrec fun p : ℕ × List Bool ↦ (descOfCode p.1).eval (p.2.map eBit) :=
      Desc.partrec_eval.comp (g := fun p : ℕ × List Bool ↦ (descOfCode p.1, p.2.map eBit)) hpair
    exact Partrec.map hev (primrec_map_neZero.to_comp.comp Computable.snd).to₂
  exists_comp_index {_} hψ := by
    obtain ⟨d₀, hd₀⟩ := exists_desc_for_partrec₂ hψ
    let s : ℕ → ℕ := fun i ↦ Encodable.encode (hardwire d₀ (frame (encNat i)))
    have hs : Computable s :=
      Primrec.encode.to_comp.comp ((primrec_hardwire_const d₀).to_comp.comp
        (computable_frame.comp PartrecToTM2.primrec_bits.to_comp))
    refine ⟨s, hs, fun i x ↦ ?_⟩
    simp only [s, descOfCode_encode]
    rw [← hd₀ i x]
    ext w
    simp only [Part.mem_map_iff, Desc.mem_eval_iff_computes, Desc.computes_hardwire]
    rfl

@[simp]
theorem tmWordNumbering_eval_encode (d : Desc) (x : List Bool) :
    tmWordNumbering.eval (Encodable.encode d) x =
      (d.eval (x.map eBit)).map (List.map (· != 0)) := by
  simp [tmWordNumbering]

/-- For every finite-state binary multi-tape Turing machine `tm`, the encoded description
`Encodable.encode (desc eS eBit tm)` evaluates in `tmWordNumbering` to `tm`'s exact partial word
function. -/
theorem mem_tmWordNumbering_desc_iff {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) (x y : List Bool) :
    y ∈ tmWordNumbering.eval (Encodable.encode (desc eS eBit tm)) x ↔ tm.Computes x y := by
  rw [tmWordNumbering_eval_encode, Part.mem_map_iff]
  constructor
  · rintro ⟨o, ho, rfl⟩
    obtain ⟨t, ht⟩ := Desc.mem_eval_iff_computes.mp ho
    rw [simulate_desc, Prod.mk.injEq, Option.isNone_iff_eq_none] at ht
    exact ⟨t, ht.2, by rw [← ht.1, map_neZero_map_eBit]⟩
  · intro hc
    exact ⟨y.map eBit,
      Desc.mem_eval_iff_computes.mpr ((Desc.computes_desc eS eBit tm x y).mpr hc),
      map_neZero_map_eBit y⟩

/-! ### Genuine Multi-Tape Turing-Machine Blum Time Measure (`DTIME`) -/

private lemma simulate_snd_mono {d : Desc} {x : List ℕ} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (h : (simulate d x t₁).2 = true) : (simulate d x t₂).2 = true := by
  have h1 : simulate d x t₁ = ((simulate d x t₁).1, true) := Prod.ext rfl h
  exact congrArg Prod.snd (simulate_eq_of_halted ht h1)

/-- Exact halting step count of a universal multi-tape TM description `d` on input `x`. -/
noncomputable def tmHaltingSteps (d : Desc) (x : List ℕ) : Part ℕ :=
  Nat.rfind fun m ↦ Part.some (simulate d x m).2

/-- `m ∈ tmHaltingSteps d x` iff `d` is halted at step `m` and was still running at step `m - 1`
(or `m = 0`). -/
theorem mem_tmHaltingSteps_iff {d : Desc} {x : List ℕ} {m : ℕ} :
    m ∈ tmHaltingSteps d x ↔
      (simulate d x m).2 = true ∧ (m = 0 ∨ (simulate d x (m - 1)).2 = false) := by
  refine (Nat.mem_rfind (p := fun k ↦ Part.some (simulate d x k).2)).trans ?_
  simp only [Part.mem_some_iff, eq_comm (a := true), eq_comm (a := false)]
  refine ⟨fun ⟨hm, hlt⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, hprev⟩ ↦ ⟨hm, fun {j} hj ↦ ?_⟩⟩
  · rcases m with _ | m'
    · exact Or.inl rfl
    · exact Or.inr (hlt (Nat.lt_succ_self m'))
  · rcases hprev with rfl | hprev
    · omega
    · rw [Bool.eq_false_iff]
      intro hjt
      have := simulate_snd_mono (show j ≤ m - 1 by omega) hjt
      exact Bool.false_ne_true (hprev.symm.trans this)

/-- `∃ m ∈ tmHaltingSteps d x, m ≤ B` iff `(simulate d x B).2 = true`. -/
theorem exists_tmHaltingSteps_le_iff {d : Desc} {x : List ℕ} {B : ℕ} :
    (∃ m ∈ tmHaltingSteps d x, m ≤ B) ↔ (simulate d x B).2 = true := by
  constructor
  · rintro ⟨m, hm, hmB⟩
    exact simulate_snd_mono hmB (mem_tmHaltingSteps_iff.mp hm).1
  · intro hB
    classical
    have hex : ∃ k : ℕ, (simulate d x k).2 = true := ⟨B, hB⟩
    refine ⟨Nat.find hex, Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec hex).symm,
      fun {_} hj ↦ Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min hex hj)).symm⟩,
      Nat.find_min' hex hB⟩

/-- `(tmHaltingSteps d x).Dom` iff `d.Halts x`. -/
theorem dom_tmHaltingSteps_iff {d : Desc} {x : List ℕ} :
    (tmHaltingSteps d x).Dom ↔ d.Halts x := by
  rw [Part.dom_iff_mem, Desc.Halts]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, (mem_tmHaltingSteps_iff.mp hm).1⟩,
    fun ⟨B, hB⟩ ↦ let ⟨m, hm, _⟩ := exists_tmHaltingSteps_le_iff.mpr hB; ⟨m, hm⟩⟩

private def tmHaltsExactStepBool (p : ℕ × List Bool × ℕ) : Bool :=
  let d := descOfCode p.1
  let xm := p.2.1.map eBit
  (simulate d xm p.2.2).2 && (decide (p.2.2 = 0) || !(simulate d xm (p.2.2 - 1)).2)

private lemma computablePred_tmTimeMeasure :
    ComputablePred fun p : ℕ × List Bool × ℕ ↦
      p.2.2 ∈ tmHaltingSteps (descOfCode p.1) (p.2.1.map eBit) := by
  have h1 : Computable fun p : ℕ × List Bool × ℕ ↦
      (simulate (descOfCode p.1) (p.2.1.map eBit) p.2.2).2 :=
    (Primrec.snd.comp primrec_simulate).to_comp.comp
      (g := fun p : ℕ × List Bool × ℕ ↦ (descOfCode p.1, p.2.1.map eBit, p.2.2))
      (Computable.pair (primrec_descOfCode.to_comp.comp Computable.fst)
        (Computable.pair
          (primrec_map_eBit.to_comp.comp (Computable.fst.comp Computable.snd))
          (Computable.snd.comp Computable.snd)))
  have h2 : Computable fun p : ℕ × List Bool × ℕ ↦
      (simulate (descOfCode p.1) (p.2.1.map eBit) (p.2.2 - 1)).2 :=
    (Primrec.snd.comp primrec_simulate).to_comp.comp
      (g := fun p : ℕ × List Bool × ℕ ↦ (descOfCode p.1, p.2.1.map eBit, p.2.2 - 1))
      (Computable.pair (primrec_descOfCode.to_comp.comp Computable.fst)
        (Computable.pair
          (primrec_map_eBit.to_comp.comp (Computable.fst.comp Computable.snd))
          (Primrec.pred.to_comp.comp (Computable.snd.comp Computable.snd))))
  have hcomp : Computable tmHaltsExactStepBool :=
    Primrec.and.to_comp.comp h1
      (Primrec.or.to_comp.comp
        (Primrec.eq.decide.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 0))
        (Primrec.not.to_comp.comp h2))
  refine ComputablePred.computable_iff.mpr ⟨tmHaltsExactStepBool, hcomp, funext fun p ↦ propext ?_⟩
  simp [tmHaltsExactStepBool, mem_tmHaltingSteps_iff]

private lemma dom_tmWordNumbering_eval (e : ℕ) (x : List Bool) :
    (tmWordNumbering.eval e x).Dom ↔ (descOfCode e).Halts (x.map eBit) := by
  change (((descOfCode e).eval (x.map eBit)).map _).Dom ↔ _
  rw [Part.map_Dom, Part.dom_iff_mem, Desc.halts_iff_exists_computes]
  exact exists_congr fun _ ↦ Desc.mem_eval_iff_computes

/-- Genuine deterministic multi-tape Turing-machine Blum **time** complexity measure (`DTIME`) over
`tmWordNumbering`, assigning to `(e, x)` the exact halting step count of `descOfCode e` on `x`. -/
noncomputable def tmTimeMeasure : WordBlumMeasure tmWordNumbering :=
  WordBlumMeasure.ofComputablePred
    (fun e x ↦ tmHaltingSteps (descOfCode e) (x.map eBit))
    (fun e x ↦ dom_tmHaltingSteps_iff.trans (dom_tmWordNumbering_eval e x).symm)
    computablePred_tmTimeMeasure

/-- Bounded cost characterization for `tmTimeMeasure`. -/
theorem exists_cost_tmTimeMeasure_le_iff {e B : ℕ} {x : List Bool} :
    (∃ m ∈ tmTimeMeasure.cost e x, m ≤ B) ↔
      (simulate (descOfCode e) (x.map eBit) B).2 = true := by
  have hc : tmTimeMeasure.cost e x = tmHaltingSteps (descOfCode e) (x.map eBit) :=
    congrFun (congrFun (WordBlumMeasure.cost_ofComputablePred ..) e) x
  rw [hc, exists_tmHaltingSteps_le_iff]

/-! ### Genuine Multi-Tape Turing-Machine Blum Space Measure (`DSPACE`) -/

private lemma run_eq_of_halted {d : Desc} {x : List ℕ} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (h : (simulate d x t₁).2 = true) : run d x t₂ = run d x t₁ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hst : ((stepOut d x)^[t₁] (init d, [])).1.state = none := by
    simpa [simulate] using h
  unfold run
  rw [Nat.add_comm, Function.iterate_add_apply]
  rcases hiter : (stepOut d x)^[t₁] (init d, []) with ⟨c, o⟩
  rw [hiter] at hst
  rw [stepOut_iterate_of_state_none d x c o hst]

/-- `Universal.simSpace d x j` is monotone in the step count `j`. -/
theorem simSpace_mono (d : Desc) (x : List ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    simSpace d x j₁ ≤ simSpace d x j₂ :=
  Finset.sum_le_sum fun i _ ↦ Finset.card_le_card (visited_mono d x h i)

/-- Once `d` has halted at step `t₁`, its visited work-tape cell count `simSpace d x` remains
constant for all `t₂ ≥ t₁`. -/
theorem simSpace_eq_of_halted {d : Desc} {x : List ℕ} {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (h : (simulate d x t₁).2 = true) : simSpace d x t₂ = simSpace d x t₁ := by
  refine le_antisymm ?_ (simSpace_mono d x ht)
  refine Finset.sum_le_sum fun i _ ↦ Finset.card_le_card fun z hz ↦ ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  rcases le_or_gt j t₁ with hle | hgt
  · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), rfl⟩
  · have hrun : headAt d x j i = headAt d x t₁ i := by
      simp only [headAt, run_eq_of_halted hgt.le h]
    rw [hrun]
    exact headAt_mem d x t₁ i

private lemma card_words_le_lt_two_pow (K : ℕ) :
    ((Finset.range (K + 1)).biUnion fun l ↦
      (Finset.univ : Finset (Fin l → Bool)).image List.ofFn).card < 2 ^ (K + 1) := by
  have hsum : ∀ n : ℕ, ∑ l ∈ Finset.range (n + 1), (2 : ℕ) ^ l < 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  refine (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun l _ ↦ ?_)).trans_lt (hsum K)
  exact Finset.card_image_le.trans (by simp)

/-- Pigeonhole configuration-counting bound: if `d` halts at least step `m` on input `x` while
visiting at most `S` work-tape cells, then `m ≤ 2 ^ (cfgSpaceBound (descLen d) x.length d.tapes S +
1)`. -/
theorem haltingSteps_le_of_simSpace_le {d : Desc} {x : List ℕ} {m S : ℕ}
    (hm : m ∈ tmHaltingSteps d x) (hS : simSpace d x m ≤ S) :
    m ≤ 2 ^ (cfgSpaceBound (descLen d) x.length d.tapes S + 1) := by
  classical
  let K := cfgSpaceBound (descLen d) x.length d.tapes S
  let B := 2 ^ (K + 1)
  change m ≤ B
  by_contra hgt
  push Not at hgt
  let pool : Finset (List Bool) :=
    (Finset.range (K + 1)).biUnion fun l ↦
      (Finset.univ : Finset (Fin l → Bool)).image List.ofFn
  have hmem_pool : ∀ bs : List Bool, bs.length ≤ K → bs ∈ pool := fun bs hbs ↦ by
    refine Finset.mem_biUnion.mpr ⟨bs.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hbs), ?_⟩
    refine Finset.mem_image.mpr ⟨fun i ↦ bs.get i, Finset.mem_univ _, ?_⟩
    exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  have hfit : ∀ j : Fin B, eCfg (run d x j.1) ∈ pool := fun j ↦ by
    refine hmem_pool _ ((length_eCfg_le_space d x j.1).trans ?_)
    have hsp : simSpace d x j.1 ≤ S := (simSpace_mono d x (by omega : j.1 ≤ m)).trans hS
    have := Nat.mul_le_mul_left (3 * (2 * descLen d + 5) * 2) hsp
    dsimp only [K, cfgSpaceBound]
    omega
  let f : Fin B → {bs : List Bool // bs ∈ pool} := fun j ↦ ⟨eCfg (run d x j.1), hfit j⟩
  have hcard : Fintype.card {bs : List Bool // bs ∈ pool} < Fintype.card (Fin B) := by
    rw [Fintype.card_coe, Fintype.card_fin]
    exact card_words_le_lt_two_pow K
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hrun_eq : run d x a.1 = run d x b.1 := eCfg.injective (congrArg Subtype.val hfab)
  have hex : ∃ j₁ j₂ : ℕ, j₁ < j₂ ∧ j₂ < m ∧ run d x j₁ = run d x j₂ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt'
    · exact ⟨a.1, b.1, hlt, by omega, hrun_eq⟩
    · exact ⟨b.1, a.1, hgt', by omega, hrun_eq.symm⟩
  obtain ⟨j₁, j₂, hj12, hj2m, hloop⟩ := hex
  let p := j₂ - j₁
  have hp : 0 < p := by omega
  have hadd : ∀ t : ℕ, run d x (j₁ + t) = run d x (j₂ + t) := by
    intro t
    induction t with
    | zero => simpa using hloop
    | succ t ih => rw [← add_assoc, ← add_assoc, run_succ, run_succ, ih]
  have hmod : ∀ q : ℕ, run d x (j₁ + q) = run d x (j₁ + q % p) := by
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ih =>
      rcases lt_or_ge q p with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : j₁ + q = j₂ + (q - p) := by omega
        rw [heq, ← hadd (q - p), ih (q - p) (by omega), Nat.mod_eq_sub_mod hge]
  have hm_eq : run d x m = run d x (j₁ + (m - j₁) % p) := by
    have : m = j₁ + (m - j₁) := by omega
    conv_lhs => rw [this]
    exact hmod (m - j₁)
  have hsmall : j₁ + (m - j₁) % p < m := by
    have := Nat.mod_lt (m - j₁) hp
    omega
  have hhalt_m : (run d x m).state.isNone = true := (mem_tmHaltingSteps_iff.mp hm).1
  have hhalt_s : (simulate d x (j₁ + (m - j₁) % p)).2 = true := by
    change (run d x (j₁ + (m - j₁) % p)).state.isNone = true
    rwa [← hm_eq]
  have hnot_s : (simulate d x (j₁ + (m - j₁) % p)).2 = false := by
    have hprev := ((Nat.mem_rfind.mp hm).2 hsmall)
    exact (Part.mem_some_iff.mp hprev).symm
  exact Bool.false_ne_true (hnot_s.symm.trans hhalt_s)

/-- Upper bound `2 ^ (cfgSpaceBound (descLen d) x.length d.tapes S + 1)` on the halting step count
of any run of `d` on `x` visiting at most `S` work-tape cells. -/
def spaceTimeCutoff (d : Desc) (n S : ℕ) : ℕ :=
  2 ^ (cfgSpaceBound (descLen d) n d.tapes S + 1)

/-- Boolean decider for whether a deterministic multi-tape TM description `d` halts on `x` visiting
at most `S` work-tape cells. -/
def haltsInSpaceBool (d : Desc) (x : List ℕ) (S : ℕ) : Bool :=
  let B := spaceTimeCutoff d x.length S
  (simulate d x B).2 && decide (simSpace d x B ≤ S)

/-- Boolean decider for whether `d` halts on `x` visiting *exactly* `S` work-tape cells. -/
def haltsInExactSpaceBool (d : Desc) (x : List ℕ) (S : ℕ) : Bool :=
  let B := spaceTimeCutoff d x.length S
  (simulate d x B).2 && decide (simSpace d x B = S)

/-- Exact characterization of `haltsInSpaceBool`. -/
theorem haltsInSpaceBool_eq_true_iff {d : Desc} {x : List ℕ} {S : ℕ} :
    haltsInSpaceBool d x S = true ↔
      ∃ m ∈ tmHaltingSteps d x, simSpace d x m ≤ S := by
  simp only [haltsInSpaceBool, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hhalt, hsp⟩
    obtain ⟨m, hm, hmB⟩ := exists_tmHaltingSteps_le_iff.mpr hhalt
    refine ⟨m, hm, ?_⟩
    rwa [simSpace_eq_of_halted hmB (mem_tmHaltingSteps_iff.mp hm).1] at hsp
  · rintro ⟨m, hm, hsp⟩
    have hmB : m ≤ spaceTimeCutoff d x.length S := haltingSteps_le_of_simSpace_le hm hsp
    have hhalt := (mem_tmHaltingSteps_iff.mp hm).1
    exact ⟨simulate_snd_mono hmB hhalt, by rwa [simSpace_eq_of_halted hmB hhalt]⟩

/-- `haltsInSpaceBool` is monotone in the space budget `S`. -/
theorem haltsInSpaceBool_mono {d : Desc} {x : List ℕ} {S₁ S₂ : ℕ} (h : S₁ ≤ S₂)
    (hs : haltsInSpaceBool d x S₁ = true) : haltsInSpaceBool d x S₂ = true := by
  obtain ⟨m, hm, hle⟩ := haltsInSpaceBool_eq_true_iff.mp hs
  exact haltsInSpaceBool_eq_true_iff.mpr ⟨m, hm, hle.trans h⟩

/-- Exact characterization of `haltsInExactSpaceBool`. -/
theorem haltsInExactSpaceBool_eq_true_iff {d : Desc} {x : List ℕ} {S : ℕ} :
    haltsInExactSpaceBool d x S = true ↔
      S ∈ (tmHaltingSteps d x).map (simSpace d x) := by
  simp only [haltsInExactSpaceBool, Bool.and_eq_true, decide_eq_true_eq, Part.mem_map_iff]
  constructor
  · rintro ⟨hhalt, hsp⟩
    obtain ⟨m, hm, hmB⟩ := exists_tmHaltingSteps_le_iff.mpr hhalt
    refine ⟨m, hm, ?_⟩
    rwa [simSpace_eq_of_halted hmB (mem_tmHaltingSteps_iff.mp hm).1] at hsp
  · rintro ⟨m, hm, rfl⟩
    have hmB : m ≤ spaceTimeCutoff d x.length (simSpace d x m) :=
      haltingSteps_le_of_simSpace_le hm le_rfl
    have hhalt := (mem_tmHaltingSteps_iff.mp hm).1
    exact ⟨simulate_snd_mono hmB hhalt, simSpace_eq_of_halted hmB hhalt⟩

private lemma primrec₂_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_iterate Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).to₂).to₂.of_eq
    fun a b ↦ ?_
  induction b with
  | zero => rfl
  | succ b ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply', ih, pow_succ]

private def insertNatDedup (a : ℕ) (acc : List ℕ) : List ℕ :=
  cond (acc.any (· == a)) acc (a :: acc)

private lemma primrec_listInsertNat : Primrec₂ insertNatDedup := by
  have hany : Primrec fun p : ℕ × List ℕ ↦ p.2.any (· == p.1) := by
    refine (Primrec.list_foldr Primrec.snd (Primrec.const false)
      (Primrec.or.comp
        (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun (a, l) ↦ ?_
    induction l with
    | nil => rfl
    | cons x xs ih => simp [List.any_cons, ih]
  exact (Primrec.cond hany Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)).to₂

private lemma length_dedupNat_eq_card_toFinset (l : List ℕ) :
    (l.foldr insertNatDedup []).length = l.toFinset.card := by
  have hmem : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs.foldr insertNatDedup [] ↔ x ∈ xs := fun xs ↦ by
    induction xs with
    | nil => intro x; simp
    | cons a as ih =>
      intro x
      rw [List.foldr_cons, insertNatDedup]
      cases h : (as.foldr insertNatDedup []).any (· == a)
      · rw [Bool.cond_false, List.mem_cons, ih x, List.mem_cons]
      · rw [Bool.cond_true, ih x, List.mem_cons]
        obtain ⟨y, hy, hya⟩ := List.any_eq_true.mp h
        have ha : a ∈ as := (beq_iff_eq.mp hya) ▸ (ih y).mp hy
        exact ⟨Or.inr, fun h' ↦ h'.elim (fun hx ↦ hx ▸ ha) id⟩
  have hnodup : ∀ xs : List ℕ, (xs.foldr insertNatDedup []).Nodup := fun xs ↦ by
    induction xs with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.foldr_cons, insertNatDedup]
      cases h : (as.foldr insertNatDedup []).any (· == a)
      · refine List.nodup_cons.mpr ⟨fun ha ↦ ?_, ih⟩
        exact Bool.false_ne_true (h.symm.trans (List.any_eq_true.mpr ⟨a, ha, beq_self_eq_true a⟩))
      · exact ih
  have hfeq : (l.foldr insertNatDedup []).toFinset = l.toFinset := by ext x; simp [hmem]
  rw [← hfeq, List.toFinset_card_of_nodup (hnodup l)]

private lemma primrec_simSpace : Primrec fun p : Desc × List ℕ × ℕ ↦
    simSpace p.1 p.2.1 p.2.2 := by
  have hrun : Primrec fun p : Desc × List ℕ × ℕ ↦ run p.1 p.2.1 p.2.2 := by
    refine (Primrec.nat_iterate (Primrec.snd.comp Primrec.snd)
      (primrec_init.comp Primrec.fst)
      (Primrec.fst.comp (primrec_step.comp (Primrec.pair
        (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))).to₂).of_eq
      fun ⟨d, x, j⟩ ↦ ?_
    induction j with
    | zero => rfl
    | succ j ih => dsimp only at ih ⊢; rw [Function.iterate_succ_apply', run_succ, ih]
  have hheadCode : Primrec fun q : (Desc × List ℕ × ℕ) × ℕ × ℕ ↦
      Encodable.encode (intEquivNatSumNat (headAt q.1.1 q.1.2.1 q.2.1 q.2.2)) := by
    have hcfg : Primrec fun q : (Desc × List ℕ × ℕ) × ℕ × ℕ ↦ run q.1.1 q.1.2.1 q.2.1 :=
      hrun.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)))
    have htape : Primrec fun q : (Desc × List ℕ × ℕ) × ℕ × ℕ ↦
        (run q.1.1 q.1.2.1 q.2.1).workTapes.getD q.2.2 Tape.blank :=
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (primrec_scfg_workTapes.comp hcfg)
          (Primrec.snd.comp Primrec.snd))
        (Primrec.const Tape.blank)).of_eq fun _ ↦ (List.getD_eq_getElem?_getD ..).symm
    exact Primrec.encode.comp (primrec_tape_head.comp htape)
  have hcardTape : Primrec fun r : (Desc × List ℕ × ℕ) × ℕ ↦
      (visited r.1.1 r.1.2.1 r.1.2.2 r.2).card := by
    have hcodes : Primrec fun r : (Desc × List ℕ × ℕ) × ℕ ↦
        (List.range (r.1.2.2 + 1)).map fun j ↦
          Encodable.encode (intEquivNatSumNat (headAt r.1.1 r.1.2.1 j r.2)) :=
      Primrec.list_map
        (Primrec.list_range.comp (Primrec.succ.comp
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
        (hheadCode.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))).to₂
    have hdedup : Primrec fun r : (Desc × List ℕ × ℕ) × ℕ ↦
        ((List.range (r.1.2.2 + 1)).map fun j ↦
          Encodable.encode (intEquivNatSumNat (headAt r.1.1 r.1.2.1 j r.2))).foldr
            insertNatDedup [] :=
      Primrec.list_foldr hcodes (Primrec.const [])
        (primrec_listInsertNat.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)).to₂
    refine (Primrec.list_length.comp hdedup).of_eq fun ((d, x, B), i) ↦ ?_
    dsimp only
    rw [length_dedupNat_eq_card_toFinset]
    let emb : ℤ ↪ ℕ := intEquivNatSumNat.toEmbedding.trans
      ⟨Encodable.encode, Encodable.encode_injective⟩
    have hto : ((List.range (B + 1)).map fun j ↦ emb (headAt d x j i)).toFinset =
        (visited d x B i).map emb := by
      ext m; simp [visited, Finset.mem_map, Finset.mem_image]
    change ((List.range (B + 1)).map fun j ↦ emb (headAt d x j i)).toFinset.card = _
    rw [hto, Finset.card_map]
  refine (Primrec.list_foldr (Primrec.list_range.comp (primrec_desc_tapes.comp Primrec.fst))
    (Primrec.const 0)
    (Primrec.nat_add.comp
      (hcardTape.comp (g := fun q : (Desc × List ℕ × ℕ) × ℕ × ℕ ↦ (q.1, q.2.1))
        (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun (d, x, B) ↦ ?_
  dsimp only [simSpace]
  have hadd : ∀ (l : List ℕ) (a : ℕ),
      l.foldr (fun i acc ↦ (visited d x B i).card + acc) a =
        l.foldr (fun i acc ↦ (visited d x B i).card + acc) 0 + a := fun l a ↦ by
    induction l with
    | nil => simp
    | cons k ks ih => rw [List.foldr_cons, List.foldr_cons, ih, add_assoc]
  have hsum : ∀ n : ℕ,
      (List.range n).foldr (fun i acc ↦ (visited d x B i).card + acc) 0 =
        ∑ i ∈ Finset.range n, (visited d x B i).card := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil, add_zero, hadd, ih,
        Finset.sum_range_succ]
  exact hsum d.tapes

private lemma primrec_len_eSym : Primrec fun o : Option ℕ ↦ (eSym o).length :=
  (Primrec.option_casesOn Primrec.id (Primrec.const 0) (Primrec.succ.comp Primrec.snd).to₂).of_eq
    fun o ↦ by cases o <;> simp

private lemma primrec_len_encList {β : Type} [Primcodable β] (enc : β ↪ List Bool)
    (h : Primrec fun b : β ↦ (enc b).length) :
    Primrec fun l : List β ↦ (encList enc l).length :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (h.comp (Primrec.fst.comp Primrec.snd))))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun l ↦ by
    induction l with
    | nil => simp
    | cons a as ih =>
      dsimp only [id_eq] at ih ⊢
      rw [List.foldr_cons, ih, encList_cons, List.length_append, length_frame]

private lemma primrec_descLen : Primrec descLen := by
  have hkeyLen : Primrec fun k : Key ↦ (eKey k).length := by
    have htup := Primrec.of_equiv (e := Key.equivTuple)
    have hs := Primrec.fst.comp htup
    have hi := primrec_len_eSym.comp (Primrec.fst.comp (Primrec.snd.comp htup))
    have hw := (primrec_len_encList eSym primrec_len_eSym).comp
      (Primrec.snd.comp (Primrec.snd.comp htup))
    exact (Primrec.nat_add.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hs))
      (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) hi))
        hw)).of_eq fun k ↦ by
      simp only [eKey_apply, length_encPair, encUnary_apply, List.length_replicate, Key.equivTuple,
        Equiv.coe_fn_mk]
  have hsignLen : Primrec fun s : SignType ↦ (encSign s).length := Primrec.dom_finite _
  have htaLen : Primrec fun ta : Option (Option ℕ) × SignType ↦ (eTA ta).length := by
    have ho : Primrec fun o : Option (Option ℕ) ↦ (encOption eSym o).length :=
      (Primrec.option_casesOn Primrec.id (Primrec.const 0)
        (Primrec.succ.comp (primrec_len_eSym.comp Primrec.snd)).to₂).of_eq
        fun o ↦ by cases o <;> simp
    exact (Primrec.nat_add.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (ho.comp Primrec.fst)))
      (hsignLen.comp Primrec.snd)).of_eq fun ta ↦ by
      simp only [eTA, length_encPair]
  have hactLen : Primrec fun a : Act ↦ (eAct a).length := by
    have h1 := hsignLen.comp primrec_act_inputTape
    have h2 := (primrec_len_encList eTA htaLen).comp primrec_act_workTapes
    have h3 := primrec_len_eSym.comp primrec_act_output
    have h4 := primrec_len_eSym.comp primrec_act_state
    exact (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) h1))
      (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) h2))
        (Primrec.nat_add.comp (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) h3))
          h4))).of_eq fun a ↦ by
      simp only [eAct_apply, length_encPair]
  have hentryLen : Primrec fun e : Key × Act ↦ (encPair eKey eAct e).length :=
    (Primrec.nat_add.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (hkeyLen.comp Primrec.fst)))
      (hactLen.comp Primrec.snd)).of_eq fun e ↦ by
      simp only [length_encPair]
  have htabLen := (primrec_len_encList (encPair eKey eAct) hentryLen).comp primrec_desc_table
  exact (Primrec.nat_add.comp
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_desc_tapes))
    (Primrec.nat_add.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_desc_q₀))
      htabLen)).of_eq fun d ↦ by
    simp only [descLen, eDesc_apply, length_encPair, encUnary_apply, List.length_replicate]

/-- `spaceTimeCutoff` is primitive recursive. -/
theorem primrec_spaceTimeCutoff :
    Primrec fun p : Desc × ℕ × ℕ ↦ spaceTimeCutoff p.1 p.2.1 p.2.2 := by
  have hD : Primrec fun p : Desc × ℕ × ℕ ↦ descLen p.1 := primrec_descLen.comp Primrec.fst
  have hX : Primrec fun p : Desc × ℕ × ℕ ↦ (encNat (p.2.1 + 1)).length :=
    Primrec.list_length.comp (PartrecToTM2.primrec_bits.comp
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
  have hk : Primrec fun p : Desc × ℕ × ℕ ↦ p.1.tapes := primrec_desc_tapes.comp Primrec.fst
  have hS : Primrec fun p : Desc × ℕ × ℕ ↦ p.2.2 := Primrec.snd.comp Primrec.snd
  have hterm1 : Primrec fun p : Desc × ℕ × ℕ ↦
      2 * descLen p.1 + 3 + 2 * (encNat (p.2.1 + 1)).length + 1 :=
    Primrec.succ.comp (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hD) (Primrec.const 3))
      (Primrec.nat_mul.comp (Primrec.const 2) hX))
  have hterm2 : Primrec fun p : Desc × ℕ × ℕ ↦
      3 * (2 * descLen p.1 + 5) * 2 * p.2.2 + p.1.tapes :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_mul.comp (Primrec.const 3)
            (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hD) (Primrec.const 5)))
          (Primrec.const 2))
        hS)
      hk
  exact (primrec₂_pow.comp (Primrec.const 2)
    (Primrec.succ.comp (Primrec.nat_add.comp hterm1 hterm2))).of_eq fun (d, n, S) ↦ by
    dsimp only [spaceTimeCutoff, cfgSpaceBound, encNat_apply]
    congr 2; omega

/-- `haltsInSpaceBool` is primitive recursive. -/
theorem primrec_haltsInSpaceBool :
    Primrec fun p : Desc × List ℕ × ℕ ↦ haltsInSpaceBool p.1 p.2.1 p.2.2 := by
  have hB : Primrec fun p : Desc × List ℕ × ℕ ↦ spaceTimeCutoff p.1 p.2.1.length p.2.2 :=
    primrec_spaceTimeCutoff.comp
      (g := fun p : Desc × List ℕ × ℕ ↦ (p.1, p.2.1.length, p.2.2))
      (Primrec.pair Primrec.fst
        (Primrec.pair (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd)))
  have htriple : Primrec fun p : Desc × List ℕ × ℕ ↦
      (p.1, p.2.1, spaceTimeCutoff p.1 p.2.1.length p.2.2) :=
    Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd) hB)
  exact Primrec.and.comp
    (Primrec.snd.comp (primrec_simulate.comp
      (g := fun p : Desc × List ℕ × ℕ ↦ (p.1, p.2.1, spaceTimeCutoff p.1 p.2.1.length p.2.2))
      htriple))
    (Primrec.nat_le.comp
      (primrec_simSpace.comp
        (g := fun p : Desc × List ℕ × ℕ ↦ (p.1, p.2.1, spaceTimeCutoff p.1 p.2.1.length p.2.2))
        htriple)
      (Primrec.snd.comp Primrec.snd)).decide

private lemma primrec_haltsInExactSpaceBool :
    Primrec fun p : Desc × List ℕ × ℕ ↦ haltsInExactSpaceBool p.1 p.2.1 p.2.2 := by
  have hB : Primrec fun p : Desc × List ℕ × ℕ ↦ spaceTimeCutoff p.1 p.2.1.length p.2.2 :=
    primrec_spaceTimeCutoff.comp
      (g := fun p : Desc × List ℕ × ℕ ↦ (p.1, p.2.1.length, p.2.2))
      (Primrec.pair Primrec.fst
        (Primrec.pair (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd)))
  have htriple : Primrec fun p : Desc × List ℕ × ℕ ↦
      (p.1, p.2.1, spaceTimeCutoff p.1 p.2.1.length p.2.2) :=
    Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd) hB)
  exact Primrec.and.comp
    (Primrec.snd.comp (primrec_simulate.comp
      (g := fun p : Desc × List ℕ × ℕ ↦ (p.1, p.2.1, spaceTimeCutoff p.1 p.2.1.length p.2.2))
      htriple))
    (Primrec.eq.comp
      (primrec_simSpace.comp
        (g := fun p : Desc × List ℕ × ℕ ↦ (p.1, p.2.1, spaceTimeCutoff p.1 p.2.1.length p.2.2))
        htriple)
      (Primrec.snd.comp Primrec.snd)).decide

private lemma computablePred_tmSpaceMeasure :
    ComputablePred fun p : ℕ × List Bool × ℕ ↦
      p.2.2 ∈ (tmHaltingSteps (descOfCode p.1) (p.2.1.map eBit)).map
        (simSpace (descOfCode p.1) (p.2.1.map eBit)) := by
  have hdec : Computable fun p : ℕ × List Bool × ℕ ↦
      haltsInExactSpaceBool (descOfCode p.1) (p.2.1.map eBit) p.2.2 :=
    primrec_haltsInExactSpaceBool.to_comp.comp
      (g := fun p : ℕ × List Bool × ℕ ↦ (descOfCode p.1, p.2.1.map eBit, p.2.2))
      (Computable.pair (primrec_descOfCode.to_comp.comp Computable.fst)
        (Computable.pair
          (primrec_map_eBit.to_comp.comp (Computable.fst.comp Computable.snd))
          (Computable.snd.comp Computable.snd)))
  exact ComputablePred.computable_iff.mpr
    ⟨_, hdec, funext fun p ↦ propext haltsInExactSpaceBool_eq_true_iff.symm⟩

/-- Genuine deterministic multi-tape Turing-machine Blum **space** complexity measure (`DSPACE`)
over `tmWordNumbering`, assigning to `(e, x)` the exact number of work-tape cells visited by the
halting run of `descOfCode e` on `x`. -/
noncomputable def tmSpaceMeasure : WordBlumMeasure tmWordNumbering :=
  WordBlumMeasure.ofComputablePred
    (fun e x ↦
      (tmHaltingSteps (descOfCode e) (x.map eBit)).map (simSpace (descOfCode e) (x.map eBit)))
    (fun e x ↦ (Iff.of_eq (Part.map_Dom _ _)).trans
      (dom_tmHaltingSteps_iff.trans (dom_tmWordNumbering_eval e x).symm))
    computablePred_tmSpaceMeasure

/-- Bounded cost characterization for `tmSpaceMeasure`. -/
theorem exists_cost_tmSpaceMeasure_le_iff {e S : ℕ} {x : List Bool} :
    (∃ m ∈ tmSpaceMeasure.cost e x, m ≤ S) ↔
      haltsInSpaceBool (descOfCode e) (x.map eBit) S = true := by
  have hc : tmSpaceMeasure.cost e x =
      (tmHaltingSteps (descOfCode e) (x.map eBit)).map (simSpace (descOfCode e) (x.map eBit)) :=
    congrFun (congrFun (WordBlumMeasure.cost_ofComputablePred ..) e) x
  rw [hc, haltsInSpaceBool_eq_true_iff]
  simp only [Part.mem_map_iff]
  exact ⟨fun ⟨_, ⟨m, hm, rfl⟩, hle⟩ ↦ ⟨m, hm, hle⟩, fun ⟨m, hm, hle⟩ ↦ ⟨_, ⟨m, hm, rfl⟩, hle⟩⟩

/-! ### Primitive recursive decider for nondeterministic all-branches halting time -/

private def insertSCfg (c : SCfg) (l : List SCfg) : List SCfg :=
  cond (l.any fun c' ↦ decide (Encodable.encode c' = Encodable.encode c)) l (c :: l)

private lemma mem_insertSCfg_iff {c x : SCfg} {l : List SCfg} :
    x ∈ insertSCfg c l ↔ x = c ∨ x ∈ l := by
  dsimp only [insertSCfg]
  cases h : l.any fun c' ↦ decide (Encodable.encode c' = Encodable.encode c)
  · simp
  · simp only [Bool.cond_true]
    obtain ⟨c', hc', heq⟩ := List.any_eq_true.mp h
    have hcc : c = c' := Encodable.encode_injective (of_decide_eq_true heq).symm
    exact ⟨Or.inr, fun hx ↦ hx.elim (fun hxc ↦ hxc ▸ hcc ▸ hc') id⟩

private def nStepSuccs (d : Desc) (x : List ℕ) (s : SCfg) : List SCfg :=
  match s.state with
  | none => []
  | some q =>
    d.table.foldr (fun e acc ↦ cond (decide (e.1 = s.key x q)) (e.2.apply x s :: acc) acc) []

private lemma mem_nStepSuccs_iff {d : Desc} {x : List ℕ} {s s' : SCfg} :
    s' ∈ nStepSuccs d x s ↔ ∃ out' : List ℕ, NStep d x (s, []) (s', out') := by
  dsimp only [nStepSuccs, NStep]
  cases hs : s.state with
  | none => simp
  | some q =>
    simp only [Option.some.injEq, exists_eq_left', List.nil_append]
    have hfold : ∀ tbl : List (Key × Act),
        s' ∈ tbl.foldr (fun e acc ↦ cond (decide (e.1 = s.key x q)) (e.2.apply x s :: acc) acc)
            [] ↔
          ∃ e ∈ tbl, e.1 = s.key x q ∧ s' = e.2.apply x s := by
      intro tbl
      induction tbl with
      | nil => simp
      | cons e es ih =>
        dsimp only [List.foldr_cons]
        by_cases hk : e.1 = s.key x q
        · simp only [decide_eq_true hk, Bool.cond_true, List.mem_cons, ih]
          exact ⟨fun h ↦ h.elim (fun h1 ↦ ⟨e, Or.inl rfl, hk, h1⟩)
              fun ⟨e', he', hk', hs'⟩ ↦ ⟨e', Or.inr he', hk', hs'⟩,
            fun ⟨e', he', hk', hs'⟩ ↦ he'.elim
              (fun h1 ↦ Or.inl (h1 ▸ hs')) fun h2 ↦ Or.inr ⟨e', h2, hk', hs'⟩⟩
        · simp only [decide_eq_false hk, Bool.cond_false, ih, List.mem_cons]
          exact ⟨fun ⟨e', he', hk', hs'⟩ ↦ ⟨e', Or.inr he', hk', hs'⟩,
            fun ⟨e', he', hk', hs'⟩ ↦ he'.elim (fun h1 ↦ absurd (h1 ▸ hk') hk)
              fun h2 ↦ ⟨e', h2, hk', hs'⟩⟩
    rw [hfold]
    exact ⟨fun ⟨e, he, hk, hs'⟩ ↦ ⟨e.2.output.toList, e, he, hk, Prod.ext hs' rfl⟩,
      fun ⟨_, e, he, hk, hp⟩ ↦ ⟨e, he, hk, (Prod.mk.inj hp).1⟩⟩

private def advanceFrontier (d : Desc) (x : List ℕ) (fs : List SCfg) : List SCfg :=
  fs.foldr (fun s acc ↦ (nStepSuccs d x s).foldr insertSCfg acc) []

private lemma mem_advanceFrontier_iff {d : Desc} {x : List ℕ} {fs : List SCfg} {s' : SCfg} :
    s' ∈ advanceFrontier d x fs ↔ ∃ s ∈ fs, s' ∈ nStepSuccs d x s := by
  have hins : ∀ (l acc : List SCfg), s' ∈ l.foldr insertSCfg acc ↔ s' ∈ l ∨ s' ∈ acc := by
    intro l acc
    induction l with
    | nil => simp
    | cons a as ih => simp [ih, mem_insertSCfg_iff, or_assoc]
  dsimp only [advanceFrontier]
  induction fs with
  | nil => simp
  | cons s ss ih => simp [hins, ih]

/-- Primitive recursive Boolean decider for whether every nondeterministic branch of description `d`
on input `x` has halted within `B` steps. -/
def ntmRunsInTimeBool (d : Desc) (x : List ℕ) (B : ℕ) : Bool :=
  ((advanceFrontier d x)^[B] [init d]).foldr (fun s acc ↦ s.state.isNone && acc) true

private lemma listAllHalted_iff {fs : List SCfg} :
    fs.foldr (fun s acc ↦ s.state.isNone && acc) true = true ↔
      ∀ s ∈ fs, s.state = none := by
  induction fs with
  | nil => simp
  | cons s ss ih =>
    simp only [List.foldr_cons, Bool.and_eq_true, Option.isNone_iff_eq_none, List.mem_cons,
      forall_eq_or_imp]
    exact and_congr_right fun _ ↦ ih

/-- `ntmRunsInTimeBool` is monotone in the step clock `B`. -/
theorem ntmRunsInTimeBool_mono {d : Desc} {x : List ℕ} {B₁ B₂ : ℕ} (h : B₁ ≤ B₂)
    (ht : ntmRunsInTimeBool d x B₁ = true) : ntmRunsInTimeBool d x B₂ = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact ht
  | succ k ih =>
    have hall := listAllHalted_iff.mp (ih (Nat.le_add_right B₁ k))
    rw [ntmRunsInTimeBool, listAllHalted_iff, ← add_assoc, Function.iterate_succ_apply']
    intro s' hs'
    obtain ⟨s, hs, hsucc⟩ := mem_advanceFrontier_iff.mp hs'
    simp [nStepSuccs, hall s hs] at hsucc

private lemma primrec₂_insertSCfg : Primrec₂ insertSCfg := by
  have hany : Primrec fun p : SCfg × List SCfg ↦
      p.2.any fun c' ↦ decide (Encodable.encode c' = Encodable.encode p.1) := by
    refine (Primrec.list_foldr Primrec.snd (Primrec.const false)
      (Primrec.or.comp
        (Primrec.eq.comp
          (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))).decide
        (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun (c, l) ↦ ?_
    induction l with | nil => rfl | cons a as ih => simp [List.any_cons, ih]
  exact (Primrec.cond hany Primrec.snd (Primrec.list_cons.comp Primrec.fst Primrec.snd)).to₂

private lemma primrec_nStepSuccs : Primrec fun p : Desc × List ℕ × SCfg ↦
    nStepSuccs p.1 p.2.1 p.2.2 := by
  have hkey : Primrec fun pq : (Desc × List ℕ × SCfg) × ℕ ↦ pq.1.2.2.key pq.1.2.1 pq.2 :=
    primrec_scfg_key.comp
      (g := fun pq : (Desc × List ℕ × SCfg) × ℕ ↦ (pq.1.2.2, pq.1.2.1, pq.2))
      (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
  have hcond : Primrec fun r : ((Desc × List ℕ × SCfg) × ℕ) × (Key × Act) × List SCfg ↦
      decide (r.2.1.1 = r.1.1.2.2.key r.1.1.2.1 r.1.2) :=
    (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (hkey.comp Primrec.fst)).decide
  have happ : Primrec fun r : ((Desc × List ℕ × SCfg) × ℕ) × (Key × Act) × List SCfg ↦
      r.2.1.2.apply r.1.1.2.1 r.1.1.2.2 :=
    primrec_act_apply.comp
      (g := fun r : ((Desc × List ℕ × SCfg) × ℕ) × (Key × Act) × List SCfg ↦
        (r.2.1.2, r.1.1.2.1, r.1.1.2.2))
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
  have hsome : Primrec₂ fun (p : Desc × List ℕ × SCfg) (q : ℕ) ↦
      p.1.table.foldr
        (fun e acc ↦ cond (decide (e.1 = p.2.2.key p.2.1 q)) (e.2.apply p.2.1 p.2.2 :: acc) acc)
        [] :=
    (Primrec.list_foldr (primrec_desc_table.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const [])
      (Primrec.cond hcond
        (Primrec.list_cons.comp happ (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂).to₂
  exact (Primrec.option_casesOn
    (primrec_scfg_state.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.const []) hsome).of_eq fun (d, x,
      s) ↦ by dsimp only [nStepSuccs]; cases s.state <;> rfl

private lemma primrec₂_mergeSCfg : Primrec₂ fun l acc : List SCfg ↦ l.foldr insertSCfg acc :=
  (Primrec.list_foldr Primrec.fst Primrec.snd
    (primrec₂_insertSCfg.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).to₂

private lemma primrec_advanceFrontier :
    Primrec fun p : (Desc × List ℕ) × List SCfg ↦ advanceFrontier p.1.1 p.1.2 p.2 := by
  have hsub : Primrec fun q : ((Desc × List ℕ) × List SCfg) × SCfg × List SCfg ↦
      nStepSuccs q.1.1.1 q.1.1.2 q.2.1 :=
    primrec_nStepSuccs.comp
      (g := fun q : ((Desc × List ℕ) × List SCfg) × SCfg × List SCfg ↦
        (q.1.1.1, q.1.1.2, q.2.1))
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)))
  exact Primrec.list_foldr Primrec.snd (Primrec.const [])
    (primrec₂_mergeSCfg.comp hsub (Primrec.snd.comp Primrec.snd)).to₂

/-- `ntmRunsInTimeBool` is primitive recursive in `(d, x, B)`. -/
theorem primrec_ntmRunsInTimeBool :
    Primrec fun p : Desc × List ℕ × ℕ ↦ ntmRunsInTimeBool p.1 p.2.1 p.2.2 := by
  have hstep : Primrec₂ fun (p : Desc × List ℕ × ℕ) (fs : List SCfg) ↦
      advanceFrontier p.1 p.2.1 fs :=
    (primrec_advanceFrontier.comp
      (g := fun q : (Desc × List ℕ × ℕ) × List SCfg ↦ ((q.1.1, q.1.2.1), q.2))
      (Primrec.pair
        (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        Primrec.snd)).to₂
  have hiter : Primrec fun p : Desc × List ℕ × ℕ ↦
      (advanceFrontier p.1 p.2.1)^[p.2.2] [init p.1] :=
    Primrec.nat_iterate (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (primrec_init.comp Primrec.fst) (Primrec.const [])) hstep
  have hisNone : Primrec fun s : SCfg ↦ s.state.isNone :=
    (Primrec.not.comp (Primrec.option_isSome.comp primrec_scfg_state)).of_eq fun s ↦ by
      cases s.state <;> rfl
  exact Primrec.list_foldr hiter (Primrec.const true)
    (Primrec.and.comp (hisNone.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

/-- On the canonical nondeterministic description `descN eS eBit ntm`, `ntmRunsInTimeBool` decides
`ntm.RunsInTime x B` exactly. -/
theorem ntmRunsInTimeBool_descN_iff {k : ℕ} {State : Type} [Finite State]
    (eS : State ↪ ℕ) (ntm : MultiTapeNTM k Bool State) (x : List Bool) (B : ℕ) :
    ntmRunsInTimeBool (descN eS eBit ntm) (x.map eBit) B = true ↔ ntm.RunsInTime x B := by
  let d := descN eS eBit ntm
  have hreach_of_mem : ∀ (j : ℕ) {s : SCfg}, s ∈ (advanceFrontier d (x.map eBit))^[j] [init d] →
      ∃ π : ntm.RunPath x, π.head = ntm.initCfg x ∧ π.length = j ∧
        s.WellShaped k (x.map eBit) ∧
        ∃ out : List ℕ, s.toCfg k (x.map eBit) out = π.last.map eS eBit := by
    intro j
    induction j with
    | zero =>
      intro s hs
      simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hs
      subst hs
      obtain ⟨hinit, hshape⟩ := toCfg_init (x := x.map eBit) (descN_tapes eS eBit ntm)
      exact ⟨RelSeries.singleton _ (ntm.initCfg x), rfl, rfl, hshape, [],
        hinit.trans (descN_q₀ eS eBit ntm ▸ (Cfg.map_init eS eBit ntm.q₀).symm)⟩
    | succ j ih =>
      intro s' hs'
      rw [Function.iterate_succ_apply'] at hs'
      obtain ⟨s, hs, hsucc⟩ := mem_advanceFrontier_iff.mp hs'
      obtain ⟨π, hhead, hlen, hshape, out, hsc⟩ := ih hs
      obtain ⟨_, q, hq, e, he, hk, hp⟩ := mem_nStepSuccs_iff.mp hsucc
      have hnstep : NStep d (x.map eBit) (s, out) (s', out ++ e.2.output.toList) :=
        ⟨q, hq, e, he, hk, Prod.ext (Prod.mk.inj hp).1 rfl⟩
      obtain ⟨c', hstep, hshape', hsc'⟩ := exists_step_of_nStep eS eBit ntm hshape hsc hnstep
      refine ⟨π.snoc c' hstep, by simpa using hhead, by simp [hlen], hshape',
        out ++ e.2.output.toList, by simpa using hsc'⟩
  have hmem_of_live : ∀ (π : ntm.RunPath x), π.head = ntm.initCfg x → ¬ π.last.Halted →
      ∃ s ∈ (advanceFrontier d (x.map eBit))^[π.length] [init d],
        s.WellShaped k (x.map eBit) ∧
        s.toCfg k (x.map eBit) (π.last.map eS eBit).output = π.last.map eS eBit := by
    intro π
    induction π using RelSeries.inductionOn' with
    | singleton c =>
      intro hhead _
      simp only [RelSeries.head_singleton] at hhead
      subst hhead
      obtain ⟨hinit, hshape⟩ := toCfg_init (x := x.map eBit) (descN_tapes eS eBit ntm)
      exact ⟨init d, by simp, hshape,
        hinit.trans (descN_q₀ eS eBit ntm ▸ (Cfg.map_init eS eBit ntm.q₀).symm)⟩
    | snoc π c hc ih =>
      intro hhead hlive
      simp only [RelSeries.head_snoc, RelSeries.last_snoc] at hhead hlive ⊢
      have hprevLive : ¬ π.last.Halted := fun hh ↦
        hlive (((MultiTapeNTM.step_of_halt hh).mp hc) ▸ hh)
      obtain ⟨s, hs, hshape, hsc⟩ := ih hhead hprevLive
      obtain ⟨s', hnstep, hshape', hsc'⟩ := exists_nStep_of_step eS eBit ntm hprevLive hc hshape hsc
      obtain ⟨q, hq, e, he, hk, hp⟩ := hnstep
      have hsucc : s' ∈ nStepSuccs d (x.map eBit) s :=
        mem_nStepSuccs_iff.mpr ⟨e.2.output.toList, q, hq, e, he, hk,
          Prod.ext (Prod.mk.inj hp).1 rfl⟩
      refine ⟨s', ?_, hshape', hsc'⟩
      rw [RelSeries.snoc_length, Function.iterate_succ_apply']
      exact mem_advanceFrontier_iff.mpr ⟨s, hs, hsucc⟩
  rw [ntmRunsInTimeBool, listAllHalted_iff]
  constructor
  · intro hall ⟨π, hhead⟩ hB
    by_contra hlive
    have hprefix : ∀ (ρ : ntm.RunPath x), ρ.head = ntm.initCfg x → B ≤ ρ.length →
        ¬ ρ.last.Halted →
        ∃ (ρ' : ntm.RunPath x), ρ'.head = ntm.initCfg x ∧ ρ'.length = B ∧ ¬ ρ'.last.Halted := by
      intro ρ
      induction ρ using RelSeries.inductionOn' with
      | singleton c =>
        intro hh hle hl
        have hB0 : B = 0 := by simpa using hle
        exact ⟨RelSeries.singleton _ c, hh, hB0.symm, hl⟩
      | snoc ρ c hc ih =>
        intro hh hle hl
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact ⟨ρ.snoc c hc, hh, heq.symm, hl⟩
        · simp only [RelSeries.head_snoc, RelSeries.last_snoc, RelSeries.snoc_length] at hh hl hlt
          exact ih hh (by omega) fun hrh ↦ hl (((MultiTapeNTM.step_of_halt hrh).mp hc) ▸ hrh)
    obtain ⟨πB, hheadB, hlenB, hliveB⟩ := hprefix π hhead hB hlive
    obtain ⟨s, hs, -, hsc⟩ := hmem_of_live πB hheadB hliveB
    rw [hlenB] at hs
    have hnone := hall s hs
    have hst : (πB.last.map eS eBit).state = none := by
      simpa [SCfg.toCfg, hnone] using (congrArg Cfg.state hsc).symm
    exact hliveB (Option.map_eq_none_iff.mp hst)
  · intro hruns s hs
    obtain ⟨π, hhead, hlen, -, out, hsc⟩ := hreach_of_mem B hs
    have hhalt : π.last.Halted := hruns ⟨π, hhead⟩ hlen.ge
    simpa [SCfg.toCfg, Cfg.Halted, hhalt] using congrArg Cfg.state hsc

end Papers.arxiv_2406_08600
