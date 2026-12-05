module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.Preliminaries
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ForwardWork
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindWork
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelOnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputFromTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ReadInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
import CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import CslibFrontier.Computability.Probabilistic.CoinTape

/-!
# Binary-Parameter Bounded-Prefix & PPT Simulation Bridge for `condRandRunFor`

This helper module extends the bounded-prefix simulation bridge of `Preliminaries.lean` to machines
that receive a natural-number parameter `n` encoded in **binary** (`encNat`, taking `O(log n)`
bits of description length) while executing in time **polynomial in the value `n`** (independent of
the coin-tape length `|r| = t`).

This single bridge serves:
* `rk_success_amplification` (`l:success_amp`),
* `pk_coding_theorem` and `random_string_computationally_shallow` (`ShallowAndCoding.lean`),
* `Dec_q` in the arithmetic coding meta-theorem (`ArithmeticCoding.lean`), and
* the universal shallow distribution `Q_{n, t}` (`SymmetryOfInfo.lean`).
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Probability
  Cslib.Probability.PMF Cslib.BitString Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

section BoundedPrefixInO

private def bpFrameStopReader : InputReader Bool Bool where
  q₀ := false
  step
    | false, true => (some true, some true)
    | false, false => (none, some false)
    | true, bit => (some false, some bit)

private lemma read_bpFrameStopReader (word rest : List Bool) :
    bpFrameStopReader.read false (frame word ++ rest) = (frame word, (frame word).length) := by
  induction word with
  | nil => rfl
  | cons bit word ih =>
    rw [frame_cons, List.cons_append, List.cons_append,
      bpFrameStopReader.read_cons_of_some (q' := true) _ rfl,
      bpFrameStopReader.read_cons_of_some (q' := false) _ rfl, ih]
    simp [bpFrameStopReader, Nat.add_assoc]

private def bpCopyCappedCore : MultiTapeTM 2 Bool Unit :=
  ofTr () fun _ inp work =>
    match work 0, inp with
    | some _, some b => ⟨1, ![(none, 1), (some (some b), 1)], none, some ()⟩
    | _, _ => ⟨0, fun _ => (none, 0), none, none⟩

private lemma bpCopyCappedCore_runFrom_walk
    {u₀ raw out : List Bool} {N : ℕ} (m : ℕ) (hm : m ≤ min N raw.length) :
    bpCopyCappedCore.runFrom (input := u₀ ++ raw)
      ⟨some (), ⟨1 + u₀.length, by rw [List.length_append]; omega⟩,
        ![tapeOfList (List.replicate N true), tapeOfList u₀],
        ![0, (u₀.length : ℤ)], out⟩ m =
      ⟨some (), ⟨1 + u₀.length + m, by rw [List.length_append]; omega⟩,
        ![tapeOfList (List.replicate N true), tapeOfList (u₀ ++ raw.take m)],
        ![(m : ℤ), ((u₀.length + m : ℕ) : ℤ)], out⟩ := by
  induction m with
  | zero => simp [runFrom]
  | succ m ih =>
    have hltN : m < N := by omega
    have hltRaw : m < raw.length := by omega
    have hlen : (u₀ ++ raw.take m).length = u₀.length + m := by
      simp [List.length_take, Nat.min_eq_left hltRaw.le]
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, ih (by omega), step_of_state rfl]
    let cur : Cfg 2 Bool Unit (u₀ ++ raw) :=
      ⟨some (), ⟨1 + u₀.length + m, by rw [List.length_append]; omega⟩,
        ![tapeOfList (List.replicate N true), tapeOfList (u₀ ++ raw.take m)],
        ![(m : ℤ), ((u₀.length + m : ℕ) : ℤ)], out⟩
    have hinp : cur.inputSymbol = some raw[m] := by
      rw [inputSymbolInner (cfg := cur) (u₀.length + m) (by simp [cur, Nat.add_assoc])
        (by rw [List.length_append]; omega)]
      simp [List.getElem_append_right]
    have hwork0 : cur.workTapeSymbols 0 = some true := by
      simp [cur, Cfg.workTapeSymbols, tapeOfList_ofNat, hltN]
    change (bpCopyCappedCore.tr () cur.inputSymbol cur.workTapeSymbols).apply cur = _
    rw [bpCopyCappedCore, tr_ofTr, hinp, hwork0]
    refine Cfg.ext rfl (Fin.ext ?_) (funext fun i => ?_) (funext fun i => ?_) (by simp [cur])
    · have hlenApp : (u₀ ++ raw).length = u₀.length + raw.length := List.length_append
      have hinpPos : (↑(1 + u₀.length + m) + (1 : ℤ)).toNat = 1 + u₀.length + (m + 1) := by omega
      change (moveInputPos cur.inputPos 1).val = 1 + u₀.length + (m + 1)
      simp only [moveInputPos, cur, SignType.cast, hinpPos]
      split_ifs
      · rfl
      · dsimp; omega
    · fin_cases i
      · simp [cur, Action.apply]
      · change Function.update (tapeOfList (u₀ ++ raw.take m))
            ((u₀.length + m : ℕ) : ℤ) (some raw[m]) =
          tapeOfList (u₀ ++ raw.take (m + 1))
        rw [← hlen, ← tapeOfList_append_single, List.append_assoc,
          List.take_add_one, List.getElem?_eq_getElem hltRaw, Option.toList_some]
    · fin_cases i
      · simp [cur, Action.apply]
      · simp [cur, Action.apply]; omega

private lemma bpCopyCappedCore_runFrom_halt
    {u₀ raw out : List Bool} {N : ℕ} :
    let m := min N raw.length
    bpCopyCappedCore.runFrom (input := u₀ ++ raw)
      ⟨some (), ⟨1 + u₀.length, by rw [List.length_append]; omega⟩,
        ![tapeOfList (List.replicate N true), tapeOfList u₀],
        ![0, (u₀.length : ℤ)], out⟩ (m + 1) =
      ⟨none, ⟨1 + u₀.length + m, by rw [List.length_append]; omega⟩,
        ![tapeOfList (List.replicate N true), tapeOfList (u₀ ++ raw.take N)],
        ![(m : ℤ), ((u₀.length + m : ℕ) : ℤ)], out⟩ := by
  intro m
  have htake : raw.take m = raw.take N := by
    rcases le_total N raw.length with h | h <;> simp [m, h, List.take_of_length_le]
  rw [runFrom, Function.iterate_succ_apply', ← runFrom,
    bpCopyCappedCore_runFrom_walk m le_rfl, step_of_state rfl]
  rcases min_cases N raw.length with ⟨hm, _⟩ | ⟨hm, _⟩
  · have hwork0 : tapeOfList (List.replicate N true) (m : ℤ) = none :=
      (tapeOfList_eq_none_iff _ _).mpr (Or.inr (by simp [m, hm]))
    simp only [bpCopyCappedCore, tr_ofTr, Action.apply, Cfg.workTapeSymbols, Matrix.cons_val_zero,
      hwork0, htake]
    refine Cfg.ext rfl (Fin.ext (by simp)) ?_ ?_ (by simp) <;> funext i <;> fin_cases i <;> simp
  · have hinp : Cfg.inputSymbol (k := 2) (Symbol := Bool) (State := Unit) (input := u₀ ++ raw)
        ⟨some (), ⟨1 + u₀.length + m, by rw [List.length_append]; omega⟩,
          ![tapeOfList (List.replicate N true), tapeOfList (u₀ ++ raw.take m)],
          ![(m : ℤ), ((u₀.length + m : ℕ) : ℤ)], out⟩ = none :=
      inputSymbol_eq_none_of_boundary (Or.inr (by simp [m, hm]; omega))
    simp only [bpCopyCappedCore, tr_ofTr]
    rcases hwork0 : tapeOfList (List.replicate N true) (m : ℤ) with _ | b <;>
      simp only [Action.apply, Cfg.workTapeSymbols, Matrix.cons_val_zero, hwork0, hinp] <;>
      refine Cfg.ext rfl (Fin.ext (by simp)) ?_ ?_ (by simp) <;>
      funext i <;> fin_cases i <;> simp [htake]

private noncomputable def bpRewindBothTM :
    MultiTapeTM 2 Bool (RewindWorkState ⊕ RewindWorkState) :=
  ((rewindWork Bool).extendTapes (tapeEmb 1)).seq ((rewindWork Bool).extendTapes (tapeEmb 0))

private noncomputable def bpAppendPrefixTM :
    MultiTapeTM 2 Bool ((Unit ⊕ Unit) ⊕ (RewindWorkState ⊕ RewindWorkState)) :=
  (((forwardWork Bool).extendTapes (tapeEmb 1)).seq bpCopyCappedCore).seq bpRewindBothTM

private lemma transformsWordsAt_bpAppendPrefixTM (u₀ raw : List Bool) (N : ℕ) :
    TransformsWordsAt bpAppendPrefixTM (u₀ ++ raw)
      (1 + u₀.length) (1 + u₀.length + min N raw.length)
      ![List.replicate N true, u₀]
      ![List.replicate N true, u₀ ++ raw.take N]
      []
      ((u₀.length + 1) + (min N raw.length + 1) +
        ((u₀.length + min N raw.length + 2) + (min N raw.length + 2)))
      ((2 * (u₀.length + 1 + 1)) + (2 * (min N raw.length + 1 + 1)) +
        ((2 * (u₀.length + min N raw.length + 2 + 1)) + (2 * (min N raw.length + 2 + 1)))) := by
  rintro input p ws out ⟨rfl, hp, rfl⟩
  let p₀ : Fin ((u₀ ++ raw).length + 2) := ⟨1 + u₀.length, by rw [List.length_append]; omega⟩
  rw [show p = p₀ from Fin.ext hp]
  let pEnd : Fin ((u₀ ++ raw).length + 2) :=
    ⟨1 + u₀.length + min N raw.length, by rw [List.length_append]; omega⟩
  let cfg₀ : Cfg 2 Bool Unit (u₀ ++ raw) :=
    wordsCfgAt (u₀ ++ raw) p₀ (some ()) ![List.replicate N true, u₀] out
  let cfg₁ : Cfg 2 Bool Unit (u₀ ++ raw) :=
    ⟨none, p₀, ![tapeOfList (List.replicate N true), tapeOfList u₀], ![0, (u₀.length : ℤ)], out⟩
  let cfg₂ : Cfg 2 Bool Unit (u₀ ++ raw) :=
    ⟨none, pEnd, ![tapeOfList (List.replicate N true), tapeOfList (u₀ ++ raw.take N)],
      ![(min N raw.length : ℤ), ((u₀.length + min N raw.length : ℕ) : ℤ)], out⟩
  let cfg₃ : Cfg 2 Bool RewindWorkState (u₀ ++ raw) :=
    ⟨none, pEnd, ![tapeOfList (List.replicate N true), tapeOfList (u₀ ++ raw.take N)],
      ![(min N raw.length : ℤ), 0], out⟩
  let cfg₄ : Cfg 2 Bool RewindWorkState (u₀ ++ raw) :=
    wordsCfgAt (u₀ ++ raw) pEnd none ![List.replicate N true, u₀ ++ raw.take N] out
  have hrun₁ : ((forwardWork Bool).extendTapes (tapeEmb 1)).runFrom cfg₀ (u₀.length + 1) =
      cfg₁ := by
    have h1 : oneTapeCfg 1 cfg₀ = ⟨some (forwardWork Bool).q₀, p₀,
        fun _ => tapeOfList u₀, fun _ => ((0 : ℕ) : ℤ), out⟩ := by
      simp [oneTapeCfg, cfg₀, wordsCfgAt]
    rw [runFrom_tapeEmb, h1,
      runFrom_forwardWork p₀ u₀ out (p := 0) (n := u₀.length) (by simp), embed_tapeEmb]
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;>
      simp [cfg₀, cfg₁, wordsCfgAt]
  have hrun₂ : bpCopyCappedCore.runFrom (cfg₁.withState (some bpCopyCappedCore.q₀))
      (min N raw.length + 1) = cfg₂ := by
    simpa [cfg₁, cfg₂, Cfg.withState] using
      bpCopyCappedCore_runFrom_halt (u₀ := u₀) (raw := raw) (out := out) (N := N)
  have hlenOut : (u₀ ++ raw.take N).length = u₀.length + min N raw.length := by
    simp [List.length_take]
  have hrun₃ : ((rewindWork Bool).extendTapes (tapeEmb 1)).runFrom
      (cfg₂.withState (some (rewindWork Bool).q₀)) (u₀.length + min N raw.length + 2) = cfg₃ := by
    have h1 : oneTapeCfg 1 (cfg₂.withState (some (rewindWork Bool).q₀)) =
        ⟨some (rewindWork Bool).q₀, pEnd, fun _ => tapeOfList (u₀ ++ raw.take N),
          fun _ => ((u₀ ++ raw.take N).length : ℤ), out⟩ :=
      Cfg.ext rfl rfl (funext fun _ => rfl)
        (funext fun _ => by simp [oneTapeCfg, cfg₂, hlenOut]) rfl
    rw [runFrom_tapeEmb, ← hlenOut, h1,
      runFrom_rewindWork_none pEnd (tapeOfList (u₀ ++ raw.take N)) out rfl le_rfl, embed_tapeEmb]
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;>
      simp [cfg₂, cfg₃, Cfg.withState]
  have hrun₄ : ((rewindWork Bool).extendTapes (tapeEmb 0)).runFrom
      (cfg₃.withState (some (rewindWork Bool).q₀)) (min N raw.length + 2) = cfg₄ := by
    have h1 : oneTapeCfg 0 (cfg₃.withState (some (rewindWork Bool).q₀)) =
        ⟨some (rewindWork Bool).q₀, pEnd, fun _ => tapeOfList (List.replicate N true),
          fun _ => ((min N raw.length : ℕ) : ℤ), out⟩ :=
      Cfg.ext rfl rfl (funext fun _ => rfl)
        (funext fun _ => by simp [oneTapeCfg, cfg₃]) rfl
    rw [runFrom_tapeEmb, h1,
      runFrom_rewindWork_none (w := List.replicate N true) pEnd
        (tapeOfList (List.replicate N true)) out rfl (by simp),
      embed_tapeEmb]
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;>
      simp [cfg₃, cfg₄, wordsCfgAt, Cfg.withState]
  have hrun₁₂ := runFrom_seq hrun₁ rfl hrun₂ rfl
  have hmap₃₄ : (cfg₂.mapState (Option.map (Sum.inr : Unit → Unit ⊕ Unit))).withState
        (some bpRewindBothTM.q₀) =
      (cfg₂.withState (some ((rewindWork Bool).extendTapes (tapeEmb (k := 2) 1)).q₀)).mapState
        (handOver ((rewindWork Bool).extendTapes (tapeEmb (k := 2) 0)).q₀) := by
    simp [bpRewindBothTM, Cfg.withState, Cfg.mapState, handOver, MultiTapeTM.seq,
      MultiTapeTM.combine]
  have hrun₃₄ : bpRewindBothTM.runFrom
      ((cfg₂.mapState (Option.map (Sum.inr : Unit → Unit ⊕ Unit))).withState
        (some bpRewindBothTM.q₀))
      ((u₀.length + min N raw.length + 2) + (min N raw.length + 2)) =
      cfg₄.mapState (Option.map .inr) :=
    hmap₃₄ ▸ runFrom_seq hrun₃ rfl hrun₄ rfl
  have hstart : wordsCfgAt (u₀ ++ raw) p₀
      (some bpAppendPrefixTM.q₀) ![List.replicate N true, u₀] out =
      (cfg₀.mapState (handOver bpCopyCappedCore.q₀)).mapState (handOver bpRewindBothTM.q₀) :=
    Cfg.ext (by simp [bpAppendPrefixTM, bpRewindBothTM, cfg₀, wordsCfgAt, MultiTapeTM.seq,
      MultiTapeTM.combine, MultiTapeTM.extendTapes, MultiTapeTM.adapt, handOver, Cfg.mapState])
      rfl rfl rfl rfl
  have hrunAll : bpAppendPrefixTM.runFrom (wordsCfgAt (u₀ ++ raw) p₀
      (some bpAppendPrefixTM.q₀) ![List.replicate N true, u₀] out)
      ((u₀.length + 1) + (min N raw.length + 1) +
        ((u₀.length + min N raw.length + 2) + (min N raw.length + 2))) =
      wordsCfgAt (u₀ ++ raw) pEnd none ![List.replicate N true, u₀ ++ raw.take N] (out ++ []) := by
    change ((((forwardWork Bool).extendTapes (tapeEmb 1)).seq bpCopyCappedCore).seq
      bpRewindBothTM).runFrom _ _ = _
    rw [hstart, runFrom_seq hrun₁₂ rfl hrun₃₄ rfl]
    simp [cfg₄, wordsCfgAt, Cfg.mapState]
  refine ⟨pEnd, ![List.replicate N true, u₀ ++ raw.take N], [], hrunAll,
    ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  have hs₁₂ := (space_seq_le hrun₁ rfl (by rw [hrun₂])).trans (Nat.add_le_add
    (MultiTapeNTM.RunPath.ofDeterministic _ _ _).space_le_mul_time_add_one
    (MultiTapeNTM.RunPath.ofDeterministic _ _ _).space_le_mul_time_add_one)
  have hs₃₄ : (MultiTapeNTM.RunPath.ofDeterministic bpRewindBothTM
      ((cfg₂.mapState (Option.map (Sum.inr : Unit → Unit ⊕ Unit))).withState
        (some bpRewindBothTM.q₀))
      ((u₀.length + min N raw.length + 2) + (min N raw.length + 2))).space ≤
      ((2 * (u₀.length + min N raw.length + 2 + 1)) + (2 * (min N raw.length + 2 + 1))) := by
    rw [hmap₃₄]
    refine (space_seq_le hrun₃ rfl ?_).trans
      (Nat.add_le_add (MultiTapeNTM.RunPath.ofDeterministic _ _ _).space_le_mul_time_add_one
        (MultiTapeNTM.RunPath.ofDeterministic _ _ _).space_le_mul_time_add_one)
    erw [hrun₄]
    simp [cfg₄, wordsCfgAt, Cfg.Halted]
  change (MultiTapeNTM.RunPath.ofDeterministic
    ((((forwardWork Bool).extendTapes (tapeEmb 1)).seq bpCopyCappedCore).seq bpRewindBothTM)
    _ _).space ≤ _
  rw [hstart]
  refine (space_seq_le hrun₁₂ rfl ?_).trans (Nat.add_le_add hs₁₂ hs₃₄)
  rw [hrun₃₄]
  simp [cfg₄, wordsCfgAt, Cfg.Halted, Cfg.mapState]

private lemma bpOnWords_onSlice {k K : ℕ} {Symbol State : Type*}
    {tm : MultiTapeTM k Symbol State} (mark : Symbol)
    {input output : List Symbol} {t s : ℕ}
    (h : tm.ComputesTidilyInTimeAndSpace input output t s)
    (e : Fin (k + 1 + 2) ↪ Fin K)
    {ws : Fin K → List Symbol}
    (hclean : ∀ j : Fin (k + 1 + 2), j ≠ Fin.natAdd (k + 1) 0 → ws (e j) = [])
    (hin : ws (e (Fin.natAdd (k + 1) 0)) = input) :
    TransformsTapes ((tm.onWords mark).extendTapes e)
      (fun _ v => v = ws)
      (fun _ _ v' em => v' = Function.update ws (e ((Fin.last k).castAdd 2)) output ∧ em = [])
      (t + output.length + 6)
      (s + 2 * input.length + 2 * output.length + 3 * k + 18 + (K - (k + 1 + 2))) := by
  refine ((h.onWords mark).extendTapes e).imp ?_ ?_ le_rfl le_rfl
  · rintro _ _ rfl
    funext j
    by_cases hj : j = Fin.natAdd (k + 1) 0 <;> simp [hj, hin, hclean j]
  · rintro _ _ v' em rfl ⟨⟨hv, rfl⟩, hx⟩
    refine ⟨funext fun l => ?_, rfl⟩
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      have hvj := congrFun hv j
      by_cases hj : j = (Fin.last k).castAdd 2
      · subst hj
        simpa [e.injective.eq_iff] using hvj
      · rw [Function.update_of_ne (fun h => hj (e.injective h))]
        by_cases hj2 : j = Fin.natAdd (k + 1) 0
        · subst hj2
          simpa [Function.update_apply, (Fin.castAdd_ne_natAdd _ _).symm, ← hin] using hvj
        · simpa [Function.update_apply, hj, hclean j hj2] using hvj
    · rw [hx l hl, Function.update_of_ne (fun h => hl ⟨_, h.symm⟩)]

private lemma bpInputFromWord_onSlice {k K : ℕ} {Symbol State : Type*}
    {tm : MultiTapeTM k Symbol State} (mark : Symbol)
    {input output : List Symbol} {t s : ℕ}
    (h : tm.ComputesTidilyInTimeAndSpace input output t s)
    (e : Fin (k + 2) ↪ Fin K)
    {ws : Fin K → List Symbol}
    (hclean : ∀ j : Fin (k + 2), j ≠ Fin.natAdd k 0 → ws (e j) = [])
    (hin : ws (e (Fin.natAdd k 0)) = input) :
    TransformsTapes ((tm.inputFromWord mark).extendTapes e)
      (fun _ v => v = ws)
      (fun _ _ v' em => v' = ws ∧ em = output)
      (t + 4)
      (s + 2 * (input.length + 2) + 2 * k + 8 + (K - (k + 2))) := by
  refine ((h.inputFromWord mark).extendTapes e).imp ?_ ?_ le_rfl le_rfl
  · rintro _ _ rfl
    refine ⟨trivial, funext fun j => ?_⟩
    by_cases hj : j = Fin.natAdd k 0 <;> simp [hj, hin, hclean j]
  · rintro _ _ v' em rfl ⟨⟨hv, rfl⟩, hx⟩
    refine ⟨funext fun l => ?_, rfl⟩
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      have hvj := congrFun hv j
      by_cases hj : j = Fin.natAdd k 0 <;> simpa [hj, hin, hclean j] using hvj
    · exact hx l hl

private lemma bpEmbed_wordsCfgAt {k k' : ℕ} {Symbol State : Type*} {input : List Symbol}
    (e : Fin k ↪ Fin k') (p : Fin (input.length + 2)) (q : Option State)
    (v : Fin k → List Symbol) {ws ws' : Fin k' → List Symbol} (out : List Symbol)
    (h : ∀ j, ws' (e j) = v j) (hx : ∀ l ∉ Set.range e, ws' l = ws l) :
    embed e (wordsCfgAt input p q v out) (fun l => tapeOfList (ws l)) (fun _ => 0) =
      wordsCfgAt input p q ws' out := by
  refine Cfg.ext rfl rfl (funext fun l => ?_) (funext fun l => ?_) rfl
  · rcases hl : partialInv e l with _ | j
    · simp [embed, hl, wordsCfgAt, hx l fun ⟨j, hj⟩ => by simp [← hj] at hl]
    · simp [embed, wordsCfgAt, ← partialInv_eq_some e hl, h]
  · simp only [embed]
    cases partialInv e l <;> rfl

private theorem bpTransformsTapesAt_extendTapes {k k' : ℕ} {Symbol State : Type*}
    {tm : MultiTapeTM k Symbol State}
    {P : (input : List Symbol) → Fin (input.length + 2) → (Fin k → List Symbol) → Prop}
    {Q : (input : List Symbol) → Fin (input.length + 2) → (Fin k → List Symbol) →
      Fin (input.length + 2) → (Fin k → List Symbol) → List Symbol → Prop} {t s : ℕ}
    (h : TransformsTapesAt tm P Q t s) (e : Fin k ↪ Fin k') :
    TransformsTapesAt (tm.extendTapes e)
      (fun input p ws => P input p fun j => ws (e j))
      (fun input p ws p' ws' emitted =>
        Q input p (fun j => ws (e j)) p' (fun j => ws' (e j)) emitted ∧
        ∀ l ∉ Set.range e, ws' l = ws l)
      t (s + (k' - k)) := by
  intro input p ws out hP
  obtain ⟨p', v, emitted, hrun, hQ, hspace⟩ := h input p (fun j => ws (e j)) out hP
  let ws' : Fin k' → List Symbol := fun l => (partialInv e l).elim (ws l) v
  have hv : ∀ j, ws' (e j) = v j := by simp [ws']
  have hx : ∀ l ∉ Set.range e, ws' l = ws l := fun l hl => by simp [ws', partialInv_eq_none e hl]
  let rp := MultiTapeNTM.RunPath.ofDeterministic tm
    (wordsCfgAt input p (some tm.q₀) (fun j => ws (e j)) out) t
  let rq := rp.map (embedHom tm e (fun l => tapeOfList (ws l)) (fun _ => 0))
  have hrqHead : rq.head = wordsCfgAt input p (some (tm.extendTapes e).q₀) ws out := by
    simp only [rq, RelSeries.head_map, rp, embedHom_apply, extendTapes_q₀]
    exact bpEmbed_wordsCfgAt e p (some tm.q₀) (fun j => ws (e j)) out
      (fun _ => rfl) fun _ _ => rfl
  have hrqLast : rq.last = wordsCfgAt input p' none ws' (out ++ emitted) := by
    have hrpLast : rp.last = wordsCfgAt input p' none v (out ++ emitted) :=
      (runPath_last_eq_runFrom rp).trans hrun
    simp only [rq, RelSeries.last_map, hrpLast, embedHom_apply]
    exact bpEmbed_wordsCfgAt e p' none v (out ++ emitted) hv hx
  have hrunQ : (tm.extendTapes e).runFrom (wordsCfgAt input p (some (tm.extendTapes e).q₀) ws out)
      t = wordsCfgAt input p' none ws' (out ++ emitted) := by
    rw [← hrqHead, show t = rq.length from rfl, ← runPath_last_eq_runFrom rq, hrqLast]
  have hspQ : rq.space ≤ s + (k' - k) :=
    (space_map_embedHom_le ..).trans (Nat.add_le_add_right hspace _)
  refine ⟨p', ws', emitted, hrunQ, ⟨by simpa only [hv] using hQ, hx⟩,
    (MultiTapeNTM.RunPath.space_le_of_subset ?_).trans hspQ⟩
  rintro _ ⟨n, rfl⟩
  rw [runPath_apply_eq_runFrom,
    show (MultiTapeNTM.RunPath.ofDeterministic _ _ _).head = rq.head by rw [hrqHead]; rfl]
  exact ⟨⟨n.val, n.isLt⟩, runPath_apply_eq_runFrom rq ⟨n.val, n.isLt⟩⟩

private def bpEmbUIdx (kU j : ℕ) : ℕ :=
  if j < kU then 3 + j
  else if j = kU then 1
  else if j = kU + 1 then 0
  else 3 + kU

private lemma bpEmbUIdx_lt (kU kC kV j : ℕ) :
    bpEmbUIdx kU j < 3 + (kU + 1) + (kC + 1) + (kV + 1) := by
  unfold bpEmbUIdx; split_ifs <;> omega

private lemma bpEmbUIdx_inj (kU : ℕ) {a b : ℕ} (ha : a < kU + 1 + 2) (hb : b < kU + 1 + 2)
    (h : bpEmbUIdx kU a = bpEmbUIdx kU b) : a = b := by
  unfold bpEmbUIdx at h; split_ifs at h <;> omega

private def bpEmbCIdx (kU kC j : ℕ) : ℕ :=
  if j < kC then 3 + (kU + 1) + j
  else if j = kC then 2
  else if j = kC + 1 then 1
  else 3 + (kU + 1) + kC

private lemma bpEmbCIdx_lt (kU kC kV j : ℕ) :
    bpEmbCIdx kU kC j < 3 + (kU + 1) + (kC + 1) + (kV + 1) := by
  unfold bpEmbCIdx; split_ifs <;> omega

private lemma bpEmbCIdx_inj (kU kC : ℕ) {a b : ℕ} (ha : a < kC + 1 + 2) (hb : b < kC + 1 + 2)
    (h : bpEmbCIdx kU kC a = bpEmbCIdx kU kC b) : a = b := by
  unfold bpEmbCIdx at h; split_ifs at h <;> omega

private def bpEmbVIdx (kU kC kV j : ℕ) : ℕ :=
  if j < kV then 3 + (kU + 1) + (kC + 1) + j
  else if j = kV then 0
  else 3 + (kU + 1) + (kC + 1) + kV

private lemma bpEmbVIdx_lt (kU kC kV j : ℕ) :
    bpEmbVIdx kU kC kV j < 3 + (kU + 1) + (kC + 1) + (kV + 1) := by
  unfold bpEmbVIdx; split_ifs <;> omega

private lemma bpEmbVIdx_inj (kU kC kV : ℕ) {a b : ℕ} (ha : a < kV + 2) (hb : b < kV + 2)
    (h : bpEmbVIdx kU kC kV a = bpEmbVIdx kU kC kV b) : a = b := by
  unfold bpEmbVIdx at h; split_ifs at h <;> omega

private def bpEmbU (kU kC kV : ℕ) :
    Fin (kU + 1 + 2) ↪ Fin (3 + (kU + 1) + (kC + 1) + (kV + 1)) where
  toFun j := ⟨bpEmbUIdx kU j.val, bpEmbUIdx_lt kU kC kV j.val⟩
  inj' a b h := Fin.ext (bpEmbUIdx_inj kU a.isLt b.isLt (congrArg Fin.val h))

private def bpEmbC (kU kC kV : ℕ) :
    Fin (kC + 1 + 2) ↪ Fin (3 + (kU + 1) + (kC + 1) + (kV + 1)) where
  toFun j := ⟨bpEmbCIdx kU kC j.val, bpEmbCIdx_lt kU kC kV j.val⟩
  inj' a b h := Fin.ext (bpEmbCIdx_inj kU kC a.isLt b.isLt (congrArg Fin.val h))

private def bpEmbCopy (kU kC kV : ℕ) :
    Fin 2 ↪ Fin (3 + (kU + 1) + (kC + 1) + (kV + 1)) where
  toFun j := if j.val = 0 then ⟨2, by omega⟩ else ⟨0, by omega⟩
  inj' a b h := by
    have hval := congrArg Fin.val h
    fin_cases a <;> fin_cases b <;> simp_all

private def bpEmbV (kU kC kV : ℕ) :
    Fin (kV + 2) ↪ Fin (3 + (kU + 1) + (kC + 1) + (kV + 1)) where
  toFun j := ⟨bpEmbVIdx kU kC kV j.val, bpEmbVIdx_lt kU kC kV j.val⟩
  inj' a b h := Fin.ext (bpEmbVIdx_inj kU kC kV a.isLt b.isLt (congrArg Fin.val h))

private lemma bpEmbU_input (kU kC kV : ℕ) :
    bpEmbU kU kC kV (Fin.natAdd (kU + 1) 0) = ⟨0, by omega⟩ :=
  Fin.ext (by simp [bpEmbU, bpEmbUIdx])

private lemma bpEmbU_output (kU kC kV : ℕ) :
    bpEmbU kU kC kV ((Fin.last kU).castAdd 2) = ⟨1, by omega⟩ :=
  Fin.ext (by simp [bpEmbU, bpEmbUIdx])

private lemma bpEmbC_input (kU kC kV : ℕ) :
    bpEmbC kU kC kV (Fin.natAdd (kC + 1) 0) = ⟨1, by omega⟩ :=
  Fin.ext (by simp [bpEmbC, bpEmbCIdx])

private lemma bpEmbC_output (kU kC kV : ℕ) :
    bpEmbC kU kC kV ((Fin.last kC).castAdd 2) = ⟨2, by omega⟩ :=
  Fin.ext (by simp [bpEmbC, bpEmbCIdx])

private lemma bpEmbV_input (kU kC kV : ℕ) :
    bpEmbV kU kC kV (Fin.natAdd kV 0) = ⟨0, by omega⟩ :=
  Fin.ext (by simp [bpEmbV, bpEmbVIdx])

private lemma bpEmbU_val_ne_zero (kU kC kV : ℕ) (j : Fin (kU + 1 + 2))
    (hj : j ≠ Fin.natAdd (kU + 1) 0) :
    (bpEmbU kU kC kV j).val ≠ 0 := by
  simp only [bpEmbU, bpEmbUIdx, Function.Embedding.coeFn_mk]
  split_ifs with h0 h1 h2 <;> first | omega | exact absurd (Fin.ext (by simp [h2])) hj

private lemma bpEmbC_val_ge_two (kU kC kV : ℕ) (j : Fin (kC + 1 + 2))
    (hj : j ≠ Fin.natAdd (kC + 1) 0) :
    2 ≤ (bpEmbC kU kC kV j).val := by
  simp only [bpEmbC, bpEmbCIdx, Function.Embedding.coeFn_mk]
  split_ifs with h0 h1 h2 <;> first | omega | exact absurd (Fin.ext (by simp [h2])) hj

private lemma bpEmbV_val_ge_three (kU kC kV : ℕ) (j : Fin (kV + 2))
    (hj : j ≠ Fin.natAdd kV 0) :
    3 ≤ (bpEmbV kU kC kV j).val := by
  simp only [bpEmbV, bpEmbVIdx, Function.Embedding.coeFn_mk]
  split_ifs with h0 h1 <;> first | omega | exact absurd (Fin.ext (by simp [h1])) hj

/-- **Bounded-prefix compilation for `ComputableInO` functions**: if `cap` and `f` have explicit
`ComputableInO` time/space bounds `tC, sC, tV, sV` (which may depend polynomially on binary-encoded
parameters in `a`, not merely on `(encA a).length`) and `f (a, raw) = f (a, raw.take (cap a + 1))`,
then one multi-tape TM computes `f` in time independent of `raw.length`. -/
private theorem computableInTimeAndSpace_boundedPrefix_inO
    {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {cap : α → ℕ} {f : α × List Bool → β}
    {tC sC : α → ℕ} {tV sV : α × List Bool → ℕ}
    (hcap : ComputableInO (fun a => cap a + 1) encA encUnary tC sC)
    (hf : ComputableInO f (encPair encA encBits) encB tV sV)
    (hagree : ∀ a (raw : List Bool), f (a, raw) = f (a, raw.take (cap a + 1))) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State)
      (cU dU cC cV : ℕ),
      ∀ (a : α) (raw : List Bool),
        let L := (encA a).length
        let N := cap a + 1
        let tB :=
          (2 * (2 * L + 1) + 4) +
          ((cU * ((2 * L + 1) + 1) ^ dU + L + 6) +
          ((cC * (tC a + 1) + N + 6) +
          ((((2 * L + 1) + 1) + (N + 1) + (((2 * L + 1) + N + 2) + (N + 2))) +
          (cV * (tV (a, raw.take N) + 1) + 4))))
        tm.ComputesInTimeAndSpace (encPair encA encBits (a, raw)) (encB (f (a, raw)))
          tB
          (((2 * L + 1) + 2 + (3 + (k + 1))) +
          ((cU * ((2 * L + 1) + 1) ^ dU + 2 * (2 * L + 1) + 2 * L + 3 * k + 18 + k) +
          ((cC * (sC a + 1) + 2 * L + 2 * N + 3 * k + 18 + k) +
          (((2 * ((2 * L + 1) + 1 + 1)) + (2 * (N + 1 + 1)) +
            ((2 * ((2 * L + 1) + N + 2 + 1)) + (2 * (N + 2 + 1))) + k) +
          (cV * (sV (a, raw.take N) + 1) + 2 * ((2 * L + 1 + N) + 2) + 2 * k + 8 + k))))) := by
  have hunframe : ComputableInPolyTime unframe encBits encBits :=
    Internal.DecoderWords.unframe_degree.computableInPolyTime
  obtain ⟨cU, dU, kU, SU, hfinU, tmU, htmU⟩ := Internal.NormalForm.polyTime hunframe
  obtain ⟨cC, ⟨kC, SC, hfinC, tmC, htmC⟩, _⟩ := Internal.NormalForm.inO hcap
  obtain ⟨cV, ⟨kV, SV, hfinV, tmV, htmV⟩, _⟩ := Internal.NormalForm.inO hf
  let K : ℕ := 3 + (kU + 1) + (kC + 1) + (kV + 1)
  let tV_tape : Fin K := ⟨0, by omega⟩
  let tU : Fin K := ⟨1, by omega⟩
  let tCap : Fin K := ⟨2, by omega⟩
  let m1 := appendRead bpFrameStopReader tV_tape
  let m2 := ((tmU.onWords true).extendTapes (bpEmbU kU kC kV)).freezeInput
  let m3 := ((tmC.onWords true).extendTapes (bpEmbC kU kC kV)).freezeInput
  let m4 := bpAppendPrefixTM.extendTapes (bpEmbCopy kU kC kV)
  let m5 := ((tmV.inputFromWord true).extendTapes (bpEmbV kU kC kV)).freezeInput
  let M := m1.seq (m2.seq (m3.seq (m4.seq m5)))
  refine ⟨K, _, inferInstance, M, cU, dU, cC, cV, fun a raw => ?_⟩
  dsimp only
  set u := encA a
  set L := u.length
  set N := cap a + 1
  have hlenFrame : (frame u).length = 2 * L + 1 := by simp [L]
  let inp := encPair encA encBits (a, raw)
  have hinp : inp = frame u ++ raw := by simp [inp, encPair_apply, u]
  let ws₀ : Fin K → List Bool := fun _ => []
  let ws₁ : Fin K → List Bool := Function.update ws₀ tV_tape (frame u)
  let ws₂ : Fin K → List Bool := Function.update ws₁ tU u
  let ws₃ : Fin K → List Bool := Function.update ws₂ tCap (encUnary N)
  let ws₄ : Fin K → List Bool := Function.update ws₃ tV_tape (frame u ++ raw.take N)
  let p₁ : ℕ := 1 + (frame u).length
  let p₂ : ℕ := p₁ + min N raw.length
  have hspec1 : TransformsWordsAt m1 inp 1 p₁ ws₀ ws₁ []
      (2 * (frame u).length + 4) ((frame u).length + 2 + (K - 1)) := by
    have hread : bpFrameStopReader.read bpFrameStopReader.q₀ (inp.drop (1 - 1)) =
        (frame u, (frame u).length) := by
      simpa [bpFrameStopReader, hinp] using read_bpFrameStopReader u raw
    have hwords := (transformsTapesAt_appendRead bpFrameStopReader tV_tape inp ⟨1, by simp⟩
      (by simp) []).wordsAt (p := 1)
      (p' := 1 + (bpFrameStopReader.read bpFrameStopReader.q₀ (inp.drop (1 - 1))).2) (ws := ws₀)
      (ws' := Function.update ws₀ tV_tape
        ([] ++ (bpFrameStopReader.read bpFrameStopReader.q₀ (inp.drop (1 - 1))).1))
      (e := []) (fun q hq => ⟨rfl, hq, by simp [ws₀]⟩) (fun _ _ _ _ _ hQ => hQ)
    refine (hwords.congr rfl (by rw [hread]) rfl (by rw [hread, List.nil_append]) rfl).mono ?_ ?_
    · simp only [hread, List.nil_append, List.length_nil, Nat.zero_add]; omega
    · simp only [hread, List.nil_append, le_rfl]
  have hspec2 : TransformsWordsAt m2 inp p₁ p₁ ws₁ ws₂ []
      (cU * ((frame u).length + 1) ^ dU + L + 6)
      (cU * ((frame u).length + 1) ^ dU + 2 * (frame u).length + 2 * L + 3 * kU + 18 +
        (K - (kU + 1 + 2))) := by
    have hslice := bpOnWords_onSlice true (tm := tmU) (input := frame u) (output := u)
      (by simpa [unframe_frame] using htmU (frame u)) (bpEmbU kU kC kV) (ws := ws₁)
      (fun j hj => by simp [ws₁, ws₀,
        Function.update_of_ne (Fin.ne_of_val_ne (bpEmbU_val_ne_zero kU kC kV j hj) : _ ≠ tV_tape)])
      (by simp [bpEmbU_input, ws₁, tV_tape])
    have hW := hslice.words (fun _ => rfl) (fun _ _ _ ⟨hv, he⟩ =>
      ⟨by simpa [ws₂, tU, bpEmbU_output] using hv, he⟩)
    exact (by simpa [hlenFrame, L] using hW : TransformsWords _ ws₁ ws₂ [] _ _).freezeInput inp p₁
  have hspec3 : TransformsWordsAt m3 inp p₁ p₁ ws₂ ws₃ []
      (cC * (tC a + 1) + (encUnary N).length + 6)
      (cC * (sC a + 1) + 2 * L + 2 * (encUnary N).length + 3 * kC + 18 +
        (K - (kC + 1 + 2))) := by
    have hslice := bpOnWords_onSlice true (tm := tmC) (input := u) (output := encUnary N)
      (htmC a) (bpEmbC kU kC kV) (ws := ws₂)
      (fun j hj => by
        have hge := bpEmbC_val_ge_two kU kC kV j hj
        have hneU : bpEmbC kU kC kV j ≠ tU := Fin.ne_of_val_ne (by dsimp [tU]; omega)
        have hneV : bpEmbC kU kC kV j ≠ tV_tape := Fin.ne_of_val_ne (by dsimp [tV_tape]; omega)
        simp [ws₂, ws₁, ws₀, Function.update_of_ne hneU, Function.update_of_ne hneV])
      (by simp [bpEmbC_input, ws₂, tU])
    have hW := hslice.words (fun _ => rfl) (fun _ _ _ ⟨hv, he⟩ =>
      ⟨by simpa [ws₃, tCap, bpEmbC_output] using hv, he⟩)
    exact (by simpa [L, u, N, ws₃, tCap, K] using hW :
      TransformsWords _ ws₂ ws₃ [] _ _).freezeInput inp p₁
  have hspec4 : TransformsWordsAt m4 inp p₁ p₂ ws₃ ws₄ []
      (((frame u).length + 1) + (min N raw.length + 1) +
        (((frame u).length + min N raw.length + 2) + (min N raw.length + 2)))
      ((2 * ((frame u).length + 1 + 1)) + (2 * (min N raw.length + 1 + 1)) +
        ((2 * ((frame u).length + min N raw.length + 2 + 1)) +
          (2 * (min N raw.length + 2 + 1))) + (K - 2)) := by
    refine (bpTransformsTapesAt_extendTapes
      (transformsWordsAt_bpAppendPrefixTM (frame u) raw N) (bpEmbCopy kU kC kV)).wordsAt
      (fun _ hq => ⟨hinp, hq, funext fun j => by
        fin_cases j
        · simp [bpEmbCopy, ws₃, tCap]
        · simp [bpEmbCopy, ws₃, ws₂, ws₁, tCap, tU, tV_tape]⟩)
      (fun _ _ _ _ _ ⟨⟨_, hq', hv, he⟩, hx⟩ =>
        ⟨by simpa [p₂, p₁] using hq', funext fun l => ?_, he⟩)
    by_cases hl : l ∈ Set.range (bpEmbCopy kU kC kV)
    · obtain ⟨j, rfl⟩ := hl
      have hj := congrFun hv j
      fin_cases j
      · simpa [bpEmbCopy, ws₄, ws₃, tCap, tV_tape, Function.update_apply, encUnary_apply] using hj
      · simpa [bpEmbCopy, ws₄, tV_tape, Function.update_apply] using hj
    · have hneV : l ≠ tV_tape := fun h => hl ⟨1, by simp [bpEmbCopy, h, tV_tape]⟩
      simp [ws₄, Function.update_of_ne hneV, hx l hl]
  have hspec5 : TransformsWordsAt m5 inp p₂ p₂ ws₄ ws₄
      (encB (f (a, raw.take N)))
      (cV * (tV (a, raw.take N) + 1) + 4)
      (cV * (sV (a, raw.take N) + 1) +
        2 * ((frame u ++ raw.take N).length + 2) + 2 * kV + 8 + (K - (kV + 2))) := by
    have hslice := bpInputFromWord_onSlice true (tm := tmV)
      (input := encPair encA encBits (a, raw.take N)) (output := encB (f (a, raw.take N)))
      (htmV (a, raw.take N)) (bpEmbV kU kC kV) (ws := ws₄)
      (fun j hj => by
        have hge := bpEmbV_val_ge_three kU kC kV j hj
        have hneV : bpEmbV kU kC kV j ≠ tV_tape := Fin.ne_of_val_ne (by dsimp [tV_tape]; omega)
        have hneCap : bpEmbV kU kC kV j ≠ tCap := Fin.ne_of_val_ne (by dsimp [tCap]; omega)
        have hneU : bpEmbV kU kC kV j ≠ tU := Fin.ne_of_val_ne (by dsimp [tU]; omega)
        simp [ws₄, ws₃, ws₂, ws₁, ws₀, Function.update_of_ne hneV, Function.update_of_ne hneCap,
          Function.update_of_ne hneU])
      (by simp [bpEmbV_input, ws₄, tV_tape, encPair_apply, encBits_apply, u])
    simpa [encPair_apply, encBits_apply, u] using
      (hslice.words (fun _ => rfl) fun _ _ _ h => h).freezeInput inp p₂
  have hcomp := (hspec1.seq (hspec2.seq (hspec3.seq (hspec4.seq hspec5)))).congr
    (e₂ := encB (f (a, raw))) rfl rfl rfl rfl (by simp [N, ← hagree a raw])
  have hmin : min N raw.length ≤ N := min_le_left _ _
  have hW : (frame u ++ raw.take N).length ≤ 2 * L + 1 + N := by
    simp only [List.length_append, hlenFrame, List.length_take]; omega
  have ht_le : (2 * (frame u).length + 4) +
      ((cU * ((frame u).length + 1) ^ dU + L + 6) +
      ((cC * (tC a + 1) + (encUnary N).length + 6) +
      ((((frame u).length + 1) + (min N raw.length + 1) +
        (((frame u).length + min N raw.length + 2) + (min N raw.length + 2))) +
      (cV * (tV (a, raw.take N) + 1) + 4)))) ≤
      (2 * (2 * L + 1) + 4) +
      ((cU * ((2 * L + 1) + 1) ^ dU + L + 6) +
      ((cC * (tC a + 1) + N + 6) +
      ((((2 * L + 1) + 1) + (N + 1) + (((2 * L + 1) + N + 2) + (N + 2))) +
      (cV * (tV (a, raw.take N) + 1) + 4)))) := by
    simp only [hlenFrame, encUnary_apply, List.length_replicate] at hmin ⊢; omega
  have hs_le : ((frame u).length + 2 + (K - 1)) +
      ((cU * ((frame u).length + 1) ^ dU + 2 * (frame u).length + 2 * L + 3 * kU + 18 +
        (K - (kU + 1 + 2))) +
      ((cC * (sC a + 1) + 2 * L + 2 * (encUnary N).length + 3 * kC + 18 +
        (K - (kC + 1 + 2))) +
      (((2 * ((frame u).length + 1 + 1)) + (2 * (min N raw.length + 1 + 1)) +
        ((2 * ((frame u).length + min N raw.length + 2 + 1)) +
          (2 * (min N raw.length + 2 + 1))) + (K - 2)) +
      (cV * (sV (a, raw.take N) + 1) +
        2 * ((frame u ++ raw.take N).length + 2) + 2 * kV + 8 + (K - (kV + 2)))))) ≤
      (((2 * L + 1) + 2 + (3 + (K + 1))) +
      ((cU * ((2 * L + 1) + 1) ^ dU + 2 * (2 * L + 1) + 2 * L + 3 * K + 18 + K) +
      ((cC * (sC a + 1) + 2 * L + 2 * N + 3 * K + 18 + K) +
      (((2 * ((2 * L + 1) + 1 + 1)) + (2 * (N + 1 + 1)) +
        ((2 * ((2 * L + 1) + N + 2 + 1)) + (2 * (N + 2 + 1))) + K) +
      (cV * (sV (a, raw.take N) + 1) + 2 * ((2 * L + 1 + N) + 2) + 2 * K + 8 + K))))) := by
    have hkU : kU ≤ K := by dsimp [K]; omega
    have hkC : kC ≤ K := by dsimp [K]; omega
    have hkV : kV ≤ K := by dsimp [K]; omega
    simp only [hlenFrame, encUnary_apply, List.length_replicate] at hmin hW ⊢; omega
  obtain ⟨p', ws', _, hrun, ⟨_, _, _, rfl⟩, hspace⟩ :=
    (hcomp.mono ht_le hs_le) inp 1 ws₀ [] ⟨rfl, rfl, rfl⟩
  obtain ⟨rp, hrpHead, hrpLast, hrpLen, hrpSpace⟩ := (exists_runPath_iff_runFrom rfl).mpr
    ⟨by simpa [M, wordsCfgAt, Cfg.init_eq_wordsCfg, ws₀] using hrun,
     by simpa [M, wordsCfgAt, Cfg.init_eq_wordsCfg, ws₀] using hspace⟩
  exact computesInTimeAndSpace_iff_exists_runPath.mpr
    ⟨rp, hrpHead, by rw [hrpLast], by rw [hrpLast], hrpLen, hrpSpace⟩

end BoundedPrefixInO

/-! ### Length bound on `encPair encNat encBits` -/

private lemma pow_length_bits_le {n : ℕ} (hn : 0 < n) : 2 ^ n.bits.length ≤ 2 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1; decide
    · have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_lt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
      have hrec : n.bits.length = (n / 2).bits.length + 1 := by
        rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
        · have hm : m ≠ 0 := by omega
          rw [Nat.bit0_bits m hm]
          simp [Nat.mul_div_right m (by norm_num : 0 < 2)]
        · rw [Nat.bit1_bits]
          have : (2 * m + 1) / 2 = m := by omega
          simp [this]
      rw [hrec, pow_succ]
      have := ih (n / 2) hhalf_lt hhalf_pos
      omega

theorem length_encNat_le_clog (n : ℕ) : (encNat n).length ≤ Nat.clog 2 (n + 2) := by
  simp only [encNat_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos_n : 0 < n := Nat.pos_of_ne_zero hn
    have hpow : 2 ^ (n.bits.length - 1) ≤ n := by
      have h1 := pow_length_bits_le hpos_n
      have hpos : 0 < n.bits.length := by
        cases h : n.bits with
        | nil => exact absurd (Nat.bits_eq_nil_iff.mp h) hn
        | cons _ _ => simp
      have h2 : 2 ^ n.bits.length = 2 * 2 ^ (n.bits.length - 1) := by
        conv_lhs => rw [show n.bits.length = (n.bits.length - 1) + 1 by omega, pow_succ']
      omega
    have hlt : n.bits.length - 1 < Nat.clog 2 (n + 2) := by
      rw [Nat.lt_clog_iff_pow_lt (by norm_num)]
      omega
    omega

private lemma two_mul_le_two_pow (k : ℕ) (hk : 1 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hne
    · decide
    · have := ih (by omega)
      rw [pow_succ']
      omega

private lemma length_encNat_le_succ (n : ℕ) : (encNat n).length ≤ n + 1 := by
  simp only [encNat_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos_n : 0 < n := Nat.pos_of_ne_zero hn
    have h1 := pow_length_bits_le hpos_n
    have hpos : 1 ≤ n.bits.length := by
      cases h : n.bits with
      | nil => exact absurd (Nat.bits_eq_nil_iff.mp h) hn
      | cons _ _ => simp
    have h2 := two_mul_le_two_pow n.bits.length hpos
    omega

theorem length_encPair_encNat_bits (n : ℕ) (w : List Bool) :
    (encPair encNat encBits (n, w)).length ≤ w.length + 2 * Nat.clog 2 (n + 2) + 1 := by
  have h := length_encNat_le_clog n
  simp only [encPair_apply, encBits_apply, List.length_append, length_frame]
  omega

private lemma output_length_runFrom_le {k : ℕ} {Symbol State : Type*}
    (tm : MultiTapeTM k Symbol State) {inp : List Symbol}
    (cfg : Cfg k Symbol State inp) (t : ℕ) :
    (tm.runFrom cfg t).output.length ≤ cfg.output.length + t := by
  induction t generalizing cfg with
  | zero => simp [runFrom]
  | succ t ih =>
    rw [runFrom, Function.iterate_succ_apply, ← runFrom]
    refine (ih (tm.step cfg)).trans ?_
    have hstep : (tm.step cfg).output.length ≤ cfg.output.length + 1 := by
      cases hq : cfg.state with
      | none =>
        rw [step_of_halt hq]
        omega
      | some q =>
        rw [step_of_state hq]
        dsimp only [Action.apply]
        cases (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).output <;> simp
    omega

private lemma polyTime_to_inO {α β : Type} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : ComputableInPolyTime f encIn encOut) :
    ∃ d : ℕ, ComputableInO f encIn encOut
      (fun a => ((encIn a).length + 1) ^ d)
      (fun a => ((encIn a).length + 1) ^ d) := by
  obtain ⟨c, d, k, S, hfin, tm, htm⟩ := Internal.NormalForm.polyTime h
  refine ⟨d, c, ⟨k, S, hfin, tm, fun a => ?_⟩, fun a => ?_⟩
  · obtain ⟨ws', emitted, ⟨hws', rfl⟩, rp, hhead, hlast, htime, hspace⟩ :=
      htm a (encIn a) (fun _ => []) [] ⟨rfl, rfl⟩
    refine computesInTimeAndSpace_iff_exists_runPath.mpr
      ⟨rp, hhead.trans (Cfg.init_eq_wordsCfg tm.q₀ (encIn a)).symm, ?_, ?_, ?_, ?_⟩
    · simp [hlast, wordsCfg]
    · simp [hlast, wordsCfg]
    · exact htime.trans (Nat.mul_le_mul_left c (Nat.le_succ _))
    · exact hspace.trans (Nat.mul_le_mul_left c (Nat.le_succ _))
  · obtain ⟨ws', emitted, ⟨_, rfl⟩, rp, hhead, hlast, htime, _⟩ :=
      htm a (encIn a) (fun _ => []) [] ⟨rfl, rfl⟩
    have hrun := output_length_runFrom_le tm rp.head rp.length
    rw [← runPath_last_eq_runFrom rp, hlast, hhead] at hrun
    simp only [wordsCfg, List.nil_append, List.length_nil, Nat.zero_add] at hrun
    exact (hrun.trans htime).trans (Nat.mul_le_mul_left c (Nat.le_succ _))

/-! ### Main binary-parameter bridges for `condRandRunFor` -/

private theorem computableInO_expandBinaryParam :
    ComputableInO (fun a : (ℕ × List Bool) × List Bool => a)
      (encPair (encPair encNat encBits) encBits)
      (encPair (encPair encUnary encBits) encBits)
      (fun a => (a.1.1 + a.1.2.length + a.2.length + 1) ^ 2)
      (fun a => (a.1.1 + a.1.2.length + a.2.length + 1) ^ 2) := by
  let encBin := encPair (encPair encNat encBits) encBits
  have hlen_bin : ∀ a : (ℕ × List Bool) × List Bool,
      (encBin a).length ≤ 4 * a.1.1 + 2 * a.1.2.length + a.2.length + 7 := by
    intro ⟨⟨n, w⟩, y⟩
    have hn := length_encNat_le_succ n
    simp only [encBin, encPair_apply, encBits_apply, List.length_append, length_frame]
    omega
  have hn_un : ComputableInO (fun a : (ℕ × List Bool) × List Bool => a.1.1)
      encBin encUnary
      (fun a => (a.1.1 + a.1.2.length + a.2.length + 1) ^ 2)
      (fun a => (a.1.1 + a.1.2.length + a.2.length + 1) ^ 2) := by
    have hfstO : ComputableInO (fun a : (ℕ × List Bool) × List Bool => a.1)
        encBin (encPair encNat encBits)
        (fun a => (encBin a).length) (fun a => (encBin a).length) :=
      ComputableInO.fst (encPair encNat encBits) encBits
    have hnO : ComputableInO (fun a : (ℕ × List Bool) × List Bool => a.1.1)
        encBin encNat
        (fun a => (encBin a).length + (encPair encNat encBits a.1).length)
        (fun a => (encBin a).length + (encPair encNat encBits a.1).length) :=
      (ComputableInO.fst encNat encBits).comp hfstO
    have hcomp := ComputableInO.natToUnary.comp hnO
    refine hcomp.mono 24 (fun a => ?_) (fun a => ?_)
    · have hl := hlen_bin a
      have h1 : (encPair encNat encBits a.1).length ≤ (encBin a).length := by
        simp only [encBin, encPair_apply, List.length_append, length_frame]; omega
      nlinarith
    · have hl := hlen_bin a
      have h1 : (encPair encNat encBits a.1).length ≤ (encBin a).length := by
        simp only [encBin, encPair_apply, List.length_append, length_frame]; omega
      nlinarith
  have hwO : ComputableInO (fun a : (ℕ × List Bool) × List Bool => a.1.2)
      encBin encBits
      (fun a => (a.1.1 + a.1.2.length + a.2.length + 1) ^ 2)
      (fun a => (a.1.1 + a.1.2.length + a.2.length + 1) ^ 2) := by
    have hcomp := (ComputableInO.snd encNat encBits).comp
      (ComputableInO.fst (encPair encNat encBits) encBits)
    refine hcomp.mono 24 (fun a => ?_) (fun a => ?_)
    · have hl := hlen_bin a
      have h1 : (encPair encNat encBits a.1).length ≤ (encBin a).length := by
        simp only [encBin, encPair_apply, List.length_append, length_frame]; omega
      nlinarith
    · have hl := hlen_bin a
      have h1 : (encPair encNat encBits a.1).length ≤ (encBin a).length := by
        simp only [encBin, encPair_apply, List.length_append, length_frame]; omega
      nlinarith
  have hyO : ComputableInO (fun a : (ℕ × List Bool) × List Bool => a.2)
      encBin encBits
      (fun a => (a.1.1 + a.1.2.length + a.2.length + 1) ^ 2)
      (fun a => (a.1.1 + a.1.2.length + a.2.length + 1) ^ 2) := by
    refine (ComputableInO.snd (encPair encNat encBits) encBits).mono 24 (fun a => ?_) (fun a => ?_)
    · have hl := hlen_bin a; nlinarith
    · have hl := hlen_bin a; nlinarith
  have hprod1 := hn_un.prod hwO
  have hprod2 := hprod1.prod hyO
  refine hprod2.mono 16 (fun a => ?_) (fun a => ?_)
  · nlinarith
  · nlinarith

/-- **Binary-parameter bounded-prefix simulation bridge**: given `F (((n, w), y), r)` computable in
polynomial time when `n` is supplied in unary (`encUnary`), depending only on
`r.take (cap ((n, w), y) + 1)` with unary-polytime `cap`, there exist a fixed header `hdr` and
polynomial `pF` such that `condRandRunFor (hdr ++ encPair encNat encBits (n, w)) y r t` outputs
`some (F (((n, w), y), r))` whenever `pF.eval (n + |w| + |y|) ≤ t`, completely independent of `|r|`.
Notice `n` occupies only `O(log n)` bits in the program description! -/
theorem exists_condRandRunFor_of_binaryParam_boundedPrefix
    {F : ((ℕ × List Bool) × List Bool) × List Bool → List Bool}
    {cap : (ℕ × List Bool) × List Bool → ℕ}
    (hcap : ComputableInPolyTime cap (encPair (encPair encUnary encBits) encBits) encUnary)
    (hF : ComputableInPolyTime F
      (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits)
    (hagree : ∀ nwy (r : List Bool), F (nwy, r) = F (nwy, r.take (cap nwy + 1))) :
    ∃ (pF : Polynomial ℕ) (hdr : List Bool),
      (∀ m, m + 1 ≤ pF.eval m) ∧ Monotone pF.eval ∧
      ∀ (n : ℕ) (w y r : List Bool) (t : ℕ),
        pF.eval (n + w.length + y.length) ≤ t →
        condRandRunFor (hdr ++ encPair encNat encBits (n, w)) y r t =
          some (F (((n, w), y), r)) := by
  let encBin := encPair (encPair encNat encBits) encBits
  let encUn := encPair (encPair encUnary encBits) encBits
  have hcapSucc : ComputableInPolyTime (fun a => cap a + 1) encUn encUnary :=
    ComputableInPolyTime.unary_add' hcap (ComputableInPolyTime.const 1)
  obtain ⟨dC0, hC0⟩ := polyTime_to_inO hcapSucc
  have hcapO : ComputableInO (fun a => cap a + 1) encBin encUnary
      (fun a => ((encUn a).length + 1) ^ dC0 + (a.1.1 + a.1.2.length + a.2.length + 1) ^ 2)
      (fun a => ((encUn a).length + 1) ^ dC0 + (a.1.1 + a.1.2.length + a.2.length + 1) ^ 2) :=
    (hC0.comp computableInO_expandBinaryParam).mono 2 (fun a => by omega) (fun a => by omega)
  have hexpandPair : ComputableInO (fun p : ((ℕ × List Bool) × List Bool) × List Bool => p)
      (encPair encBin encBits) (encPair encUn encBits)
      (fun p => (p.1.1.1 + p.1.1.2.length + p.1.2.length + 1) ^ 2 +
        (encPair encBin encBits p).length)
      (fun p => (p.1.1.1 + p.1.1.2.length + p.1.2.length + 1) ^ 2 +
        (encPair encBin encBits p).length) := by
    have h1 := computableInO_expandBinaryParam.comp (ComputableInO.fst encBin encBits)
    have h2 := ComputableInO.snd encBin encBits
    refine (h1.prod h2).mono 4 (fun p => by omega) (fun p => by omega)
  obtain ⟨dV0, hV0⟩ := polyTime_to_inO hF
  have hFO : ComputableInO F (encPair encBin encBits) encBits
      (fun p => ((encPair encUn encBits p).length + 1) ^ dV0 +
        (p.1.1.1 + p.1.1.2.length + p.1.2.length + 1) ^ 2 + (encPair encBin encBits p).length)
      (fun p => ((encPair encUn encBits p).length + 1) ^ dV0 +
        (p.1.1.1 + p.1.1.2.length + p.1.2.length + 1) ^ 2 + (encPair encBin encBits p).length) :=
    (hV0.comp hexpandPair).mono 2
      (fun p => by dsimp only [encUn]; omega)
      (fun p => by dsimp only [encUn]; omega)
  obtain ⟨k, State, hfin, tm, cU, dU, cC, cV, htm⟩ :=
    computableInTimeAndSpace_boundedPrefix_inO hcapO hFO hagree
  have hlen_un : ∀ a : (ℕ × List Bool) × List Bool,
      (encUn a).length ≤ 4 * (a.1.1 + a.1.2.length + a.2.length) + 4 := by
    intro ⟨⟨n, w⟩, y⟩
    simp only [encUn, encPair_apply, encUnary_apply, encBits_apply, List.length_append,
      length_frame, List.length_replicate]
    omega
  have hlen_bin : ∀ a : (ℕ × List Bool) × List Bool,
      (encBin a).length ≤ 4 * (a.1.1 + a.1.2.length + a.2.length) + 7 := by
    intro ⟨⟨n, w⟩, y⟩
    have hn := length_encNat_le_succ n
    simp only [encBin, encPair_apply, encBits_apply, List.length_append, length_frame]
    omega
  have hcap_le : ∃ B D : ℕ, ∀ a : (ℕ × List Bool) × List Bool,
      cap a + 1 ≤ B * (a.1.1 + a.1.2.length + a.2.length + 2) ^ D := by
    obtain ⟨cOut, _, hOut⟩ := Internal.NormalForm.inO hC0
    refine ⟨cOut * (5 ^ dC0 + 1), dC0, fun a => ?_⟩
    have h1 : cap a + 1 ≤ cOut * (((encUn a).length + 1) ^ dC0 + 1) := by
      simpa [encUnary_apply] using hOut a
    have h2 : (encUn a).length + 1 ≤ 5 * (a.1.1 + a.1.2.length + a.2.length + 2) := by
      have := hlen_un a; omega
    have h3 : ((encUn a).length + 1) ^ dC0 ≤
        5 ^ dC0 * (a.1.1 + a.1.2.length + a.2.length + 2) ^ dC0 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left h2 dC0
    have h4 : 1 ≤ (a.1.1 + a.1.2.length + a.2.length + 2) ^ dC0 := Nat.one_le_pow _ _ (by omega)
    calc cap a + 1 ≤ cOut * (((encUn a).length + 1) ^ dC0 + 1) := h1
      _ ≤ cOut * (5 ^ dC0 * (a.1.1 + a.1.2.length + a.2.length + 2) ^ dC0 +
            (a.1.1 + a.1.2.length + a.2.length + 2) ^ dC0) :=
          Nat.mul_le_mul_left cOut (Nat.add_le_add h3 h4)
      _ = cOut * (5 ^ dC0 + 1) * (a.1.1 + a.1.2.length + a.2.length + 2) ^ dC0 := by ring
  obtain ⟨B, D, hcap_poly⟩ := hcap_le
  let Dmax := max (max dU dC0) (max (D + 2) (D * dV0 + dV0 + 2))
  let Cbig :=
    (2 * (2 * 5 + 1) + 4) +
    (cU * (10 + 1) ^ dU + 5 + 6) +
    (cC * (5 ^ dC0 + 2) + B + 6) +
    (4 * (10 + B + 6)) +
    (cV * ((10 + B + 4) ^ dV0 + 14 + B) + 20) + 100
  let pF : Polynomial ℕ :=
    Polynomial.C Cbig * (Polynomial.X + Polynomial.C 2) ^ Dmax + Polynomial.X + Polynomial.C 1
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let hdr : List Bool := frame (eDesc (desc eS eBit tm))
  refine ⟨pF, hdr, fun m => ?_, fun a b hab => ?_, fun n w y r t ht => ?_⟩
  · simp [pF, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  · exact pF.monotone_eval hab
  · set a : (ℕ × List Bool) × List Bool := ((n, w), y)
    set m : ℕ := n + w.length + y.length
    set M := (m + 2) ^ Dmax
    have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
    have hMpow : ∀ j ≤ Dmax, (m + 2) ^ j ≤ M := fun j hj => Nat.pow_le_pow_right (by omega) hj
    have hm_le_M : m + 2 ≤ M := by simpa using hMpow 1 (by omega)
    have hL : (encBin a).length ≤ 5 * (m + 2) := by
      have := hlen_bin ((n, w), y)
      dsimp only at this
      change (encBin ((n, w), y)).length ≤ 5 * (m + 2)
      omega
    have hLu : (encUn a).length + 1 ≤ 5 * (m + 2) := by
      have := hlen_un ((n, w), y)
      dsimp only at this
      change (encUn ((n, w), y)).length + 1 ≤ 5 * (m + 2)
      omega
    have hN : cap a + 1 ≤ B * (m + 2) ^ D := hcap_poly a
    have htake : (r.take (cap a + 1)).length ≤ B * (m + 2) ^ D :=
      (List.length_take_le _ _).trans hN
    have hpow2 : (m + 2) ^ 2 ≤ M := hMpow 2 (by omega)
    have hpowU : (m + 2) ^ dU ≤ M := hMpow dU (by omega)
    have hpowC : (m + 2) ^ dC0 ≤ M := hMpow dC0 (by omega)
    have hpowD : (m + 2) ^ D ≤ M := hMpow D (by omega)
    have hN_M : cap a + 1 ≤ B * M := hN.trans (Nat.mul_le_mul_left B hpowD)
    have hL_M : (encBin a).length ≤ 5 * M := hL.trans (Nat.mul_le_mul_left 5 hm_le_M)
    have hVlen : (encPair encUn encBits (a, r.take (cap a + 1))).length + 1 ≤
        (10 + B + 4) * (m + 2) ^ (D + 1) := by
      have h1 : (encPair encUn encBits (a, r.take (cap a + 1))).length =
          2 * (encUn a).length + 1 + (r.take (cap a + 1)).length := by
        simp [encPair_apply, length_frame]
      have h2 : m + 2 ≤ (m + 2) ^ (D + 1) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ m + 2) (by omega : 1 ≤ D + 1)
      have h3 : (m + 2) ^ D ≤ (m + 2) ^ (D + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ D)
      have h4 : 1 ≤ (m + 2) ^ (D + 1) := Nat.one_le_pow _ _ (by omega)
      have h5 : (r.take (cap a + 1)).length ≤ B * (m + 2) ^ (D + 1) :=
        htake.trans (Nat.mul_le_mul_left B h3)
      have h6 : 2 * (encUn a).length ≤ 10 * (m + 2) ^ (D + 1) := by
        calc 2 * (encUn a).length ≤ 10 * (m + 2) := by omega
          _ ≤ 10 * (m + 2) ^ (D + 1) := Nat.mul_le_mul_left 10 h2
      have hsplit : (10 + B + 4) * (m + 2) ^ (D + 1) =
          10 * (m + 2) ^ (D + 1) + B * (m + 2) ^ (D + 1) + 4 * (m + 2) ^ (D + 1) := by ring
      omega
    have hVpow : ((encPair encUn encBits (a, r.take (cap a + 1))).length + 1) ^ dV0 ≤
        (10 + B + 4) ^ dV0 * M := by
      calc ((encPair encUn encBits (a, r.take (cap a + 1))).length + 1) ^ dV0
          ≤ ((10 + B + 4) * (m + 2) ^ (D + 1)) ^ dV0 := Nat.pow_le_pow_left hVlen dV0
        _ = (10 + B + 4) ^ dV0 * (m + 2) ^ ((D + 1) * dV0) := by rw [mul_pow, ← pow_mul]
        _ ≤ (10 + B + 4) ^ dV0 * M := by
            refine Nat.mul_le_mul_left _ (hMpow ((D + 1) * dV0) ?_)
            have : (D + 1) * dV0 = D * dV0 + dV0 := by ring
            omega
    have hBlen : (encPair encBin encBits (a, r.take (cap a + 1))).length ≤
        (10 + B + 2) * M := by
      have h1 : (encPair encBin encBits (a, r.take (cap a + 1))).length =
          2 * (encBin a).length + 1 + (r.take (cap a + 1)).length := by
        simp [encPair_apply, length_frame]
      have h2 : (r.take (cap a + 1)).length ≤ B * M :=
        (List.length_take_le _ _).trans hN_M
      have : (10 + B + 2) * M = 10 * M + B * M + 2 * M := by ring
      omega
    have hterm1 : 2 * (2 * (encBin a).length + 1) + 4 ≤ (2 * (2 * 5 + 1) + 4) * M := by
      have : (2 * (2 * 5 + 1) + 4) * M = 20 * M + 6 * M := by ring
      omega
    have hterm2 : cU * ((2 * (encBin a).length + 1) + 1) ^ dU + (encBin a).length + 6 ≤
        (cU * (10 + 1) ^ dU + 5 + 6) * M := by
      have h1 : 2 * (encBin a).length + 1 + 1 ≤ (10 + 1) * (m + 2) := by omega
      have h2 : (2 * (encBin a).length + 1 + 1) ^ dU ≤ (10 + 1) ^ dU * M := by
        calc (2 * (encBin a).length + 1 + 1) ^ dU
            ≤ ((10 + 1) * (m + 2)) ^ dU := Nat.pow_le_pow_left h1 dU
          _ = (10 + 1) ^ dU * (m + 2) ^ dU := mul_pow _ _ _
          _ ≤ (10 + 1) ^ dU * M := Nat.mul_le_mul_left _ hpowU
      have h3 : cU * ((2 * (encBin a).length + 1) + 1) ^ dU ≤ cU * (10 + 1) ^ dU * M := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left cU h2
      have : (cU * (10 + 1) ^ dU + 5 + 6) * M = cU * (10 + 1) ^ dU * M + 5 * M + 6 * M := by ring
      omega
    have hterm3 : cC * (((encUn a).length + 1) ^ dC0 + (m + 1) ^ 2 + 1) + (cap a + 1) + 6 ≤
        (cC * (5 ^ dC0 + 2) + B + 6) * M := by
      have h2 : ((encUn a).length + 1) ^ dC0 ≤ 5 ^ dC0 * M := by
        calc ((encUn a).length + 1) ^ dC0
            ≤ (5 * (m + 2)) ^ dC0 := Nat.pow_le_pow_left hLu dC0
          _ = 5 ^ dC0 * (m + 2) ^ dC0 := mul_pow _ _ _
          _ ≤ 5 ^ dC0 * M := Nat.mul_le_mul_left _ hpowC
      have h3 : (m + 1) ^ 2 + 1 ≤ 2 * M := by
        have : (m + 1) ^ 2 + 1 ≤ 2 * (m + 2) ^ 2 := by nlinarith
        omega
      have h4 : cC * (((encUn a).length + 1) ^ dC0 + (m + 1) ^ 2 + 1) ≤
          cC * (5 ^ dC0 + 2) * M := by
        calc cC * (((encUn a).length + 1) ^ dC0 + (m + 1) ^ 2 + 1)
            ≤ cC * (5 ^ dC0 * M + 2 * M) := Nat.mul_le_mul_left cC (by omega)
          _ = cC * (5 ^ dC0 + 2) * M := by ring
      have : (cC * (5 ^ dC0 + 2) + B + 6) * M = cC * (5 ^ dC0 + 2) * M + B * M + 6 * M := by ring
      omega
    have hterm4 : (((2 * (encBin a).length + 1) + 1) + ((cap a + 1) + 1) +
        (((2 * (encBin a).length + 1) + (cap a + 1) + 2) + ((cap a + 1) + 2))) ≤
        4 * (10 + B + 6) * M := by
      have : 4 * (10 + B + 6) * M = 40 * M + 4 * (B * M) + 24 * M := by ring
      omega
    have hterm5 : cV * (((encPair encUn encBits (a, r.take (cap a + 1))).length + 1) ^ dV0 +
        (m + 1) ^ 2 + (encPair encBin encBits (a, r.take (cap a + 1))).length + 1) + 4 ≤
        (cV * ((10 + B + 4) ^ dV0 + 14 + B) + 20) * M := by
      have h1 : (m + 1) ^ 2 + 1 ≤ 2 * M := by
        have : (m + 1) ^ 2 + 1 ≤ 2 * (m + 2) ^ 2 := by nlinarith
        omega
      have h2 : cV * (((encPair encUn encBits (a, r.take (cap a + 1))).length + 1) ^ dV0 +
          (m + 1) ^ 2 + (encPair encBin encBits (a, r.take (cap a + 1))).length + 1) ≤
          cV * ((10 + B + 4) ^ dV0 + 14 + B) * M := by
        calc cV * (((encPair encUn encBits (a, r.take (cap a + 1))).length + 1) ^ dV0 +
              (m + 1) ^ 2 + (encPair encBin encBits (a, r.take (cap a + 1))).length + 1)
            ≤ cV * ((10 + B + 4) ^ dV0 * M + 2 * M + (10 + B + 2) * M) :=
              Nat.mul_le_mul_left cV (by omega)
          _ = cV * ((10 + B + 4) ^ dV0 + 14 + B) * M := by ring
      have : (cV * ((10 + B + 4) ^ dV0 + 14 + B) + 20) * M =
          cV * ((10 + B + 4) ^ dV0 + 14 + B) * M + 20 * M := by ring
      omega
    have hstep : (2 * (2 * (encBin a).length + 1) + 4) +
        ((cU * ((2 * (encBin a).length + 1) + 1) ^ dU + (encBin a).length + 6) +
        ((cC * (((encUn a).length + 1) ^ dC0 + (m + 1) ^ 2 + 1) + (cap a + 1) + 6) +
        ((((2 * (encBin a).length + 1) + 1) + ((cap a + 1) + 1) +
          (((2 * (encBin a).length + 1) + (cap a + 1) + 2) + ((cap a + 1) + 2))) +
        (cV * (((encPair encUn encBits (a, r.take (cap a + 1))).length + 1) ^ dV0 +
          (m + 1) ^ 2 + (encPair encBin encBits (a, r.take (cap a + 1))).length + 1) + 4)))) ≤
            t := by
      have hpF : pF.eval m = Cbig * M + m + 1 := by
        simp [pF, M, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X]
      have hCbig : Cbig * M =
          (2 * (2 * 5 + 1) + 4) * M +
          (cU * (10 + 1) ^ dU + 5 + 6) * M +
          (cC * (5 ^ dC0 + 2) + B + 6) * M +
          4 * (10 + B + 6) * M +
          (cV * ((10 + B + 4) ^ dV0 + 14 + B) + 20) * M + 100 * M := by
        dsimp only [Cbig]; ring
      omega
    have hcomp := htm a r
    have hmem : F (a, r) ∈
        ((ofMultiTapeTM tm).run (encPair encBin encBits (a, r))).runFor t :=
      mem_ofMultiTapeTM_runFor_iff.mpr ⟨hcomp.2.1.mono hstep, hcomp.1⟩
    have hpair_eq : encPair (encPair encBits encBits) encBits
        ((encPair encNat encBits (n, w), y), r) = encPair encBin encBits (a, r) := rfl
    have hrun : condRandRunFor (hdr ++ encPair encNat encBits (n, w)) y r t =
        ((ofMultiTapeTM tm).run (encPair encBin encBits (a, r))).runFor t := by
      rw [condRandRunFor_eq]
      have hunf : unframe (hdr ++ encPair encNat encBits (n, w)) = eDesc (desc eS eBit tm) := by
        simp [hdr]
      have hdrop : dropFrame (hdr ++ encPair encNat encBits (n, w)) =
        encPair encNat encBits (n, w) := by
        simp [hdr]
      rw [hunf, hdrop, hpair_eq]
      change universalTMRunFor (hdr ++ encPair encBin encBits (a, r)) t = _
      rw [universalTMRunFor_frame_eDesc_append]
      rfl
    rw [hrun]
    exact Option.mem_def.mp hmem

/-- **Binary-parameter PPT simulation bridge for `condRandRunFor`**: any uniform strict PPT
algorithm `A : (ℕ × List Bool) × List Bool → ProbComp (List Bool)` whose first argument `n` is
encoded in unary (`encUnary`) is realized with exact output distribution by a single fixed header
`hdr` on `hdr ++ encPair encNat encBits (n, w)` (so `n` uses only `O(log n)` bits!) for all
`t ≥ pA(n + |w| + |y|)`. -/
theorem exists_condRandRunFor_of_binaryParam_ppt
    {A : (ℕ × List Bool) × List Bool → ProbComp (List Bool)}
    (hA : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits A) :
    ∃ (pA : Polynomial ℕ) (hdr : List Bool),
      (∀ m, m + 1 ≤ pA.eval m) ∧ Monotone pA.eval ∧
      ∀ (n : ℕ) (w y : List Bool) (t : ℕ),
        pA.eval (n + w.length + y.length) ≤ t →
        ∀ x : List Bool,
          randProb (hdr ++ encPair encNat encBits (n, w)) y t x =
            ((ProbComp.eval (A ((n, w), y))) x).toReal := by
  let encUn := encPair (encPair encUnary encBits) encBits
  obtain ⟨c, d, evalA, hevalA, _, hlaw⟩ := hA.exists_total_seeded_evaluator
  let cap : (ℕ × List Bool) × List Bool → ℕ :=
    fun a => c * ((encUn a).length + 1) ^ d
  have hcap : ComputableInPolyTime cap encUn encUnary := by
    dsimp only [cap, encUn]
    fun_prop
  let F : ((ℕ × List Bool) × List Bool) × List Bool → List Bool :=
    fun ar => evalA ar.1 (ar.2.take (cap ar.1))
  have hF : ComputableInPolyTime F (encPair encUn encBits) encBits := by
    have h1 : ComputableInPolyTime (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => ar.1)
        (encPair encUn encBits) encUn :=
      ComputableInPolyTime.fst encUn encBits
    have h2 : ComputableInPolyTime (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => ar.2)
        (encPair encUn encBits) encBits :=
      ComputableInPolyTime.snd encUn encBits
    have htake : ComputableInPolyTime
        (fun ar : ((ℕ × List Bool) × List Bool) × List Bool => ar.2.take (cap ar.1))
        (encPair encUn encBits) encBits :=
      ComputableInPolyTime.bitsTake.comp (ComputableInPolyTime.pair h2 (hcap.comp h1))
    exact hevalA.comp (ComputableInPolyTime.pair h1 htake)
  have hagree : ∀ a (r : List Bool), F (a, r) = F (a, r.take (cap a + 1)) := by
    intro a r
    dsimp only [F]
    rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
  obtain ⟨pF, hdr, hpF_ge, hpF_mono, hpF_run⟩ :=
    exists_condRandRunFor_of_binaryParam_boundedPrefix hcap hF hagree
  let pCap : Polynomial ℕ :=
    Polynomial.C c * (Polynomial.C 4 * Polynomial.X + Polynomial.C 5) ^ d
  let pA : Polynomial ℕ := pF + pCap
  refine ⟨pA, hdr, fun m => ?_, fun a b hab => ?_, fun n w y t ht x => ?_⟩
  · have h1 := hpF_ge m
    simp only [pA, Polynomial.eval_add]
    omega
  · exact pA.monotone_eval hab
  · have htF : pF.eval (n + w.length + y.length) ≤ t := by
      have : pF.eval (n + w.length + y.length) ≤ pA.eval (n + w.length + y.length) := by
        simp [pA]
      exact this.trans ht
    have hlen_un : (encUn ((n, w), y)).length ≤ 4 * (n + w.length + y.length) + 4 := by
      simp only [encUn, encPair_apply, encUnary_apply, encBits_apply, List.length_append,
        length_frame, List.length_replicate]
      omega
    have hcap_le : cap ((n, w), y) ≤ t := by
      have h1 : cap ((n, w), y) ≤ pCap.eval (n + w.length + y.length) := by
        simp only [cap, pCap, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X]
        exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
      have h2 : pCap.eval (n + w.length + y.length) ≤ pA.eval (n + w.length + y.length) := by
        simp [pA]
      exact h1.trans (h2.trans ht)
    rw [randProb_eq]
    have hrun_eq : (BitString.uniformList t).map
        (fun r => decide (condRandRunFor (hdr ++ encPair encNat encBits (n, w)) y r t = some x)) =
        (BitString.uniformList t).map
          (fun r => decide (evalA ((n, w), y) (r.take (cap ((n, w), y))) = x)) := by
      congr 1
      funext r
      rw [hpF_run n w y r t htF]
      simp [F]
    rw [hrun_eq]
    have htake_dist : (BitString.uniformList t).map (fun r => r.take (cap ((n, w), y))) =
        BitString.uniformList (cap ((n, w), y)) :=
      BitString.uniformList_take hcap_le
    have heval_dist : (BitString.uniformList t).map
        (fun r => evalA ((n, w), y) (r.take (cap ((n, w), y)))) =
        ProbComp.eval (A ((n, w), y)) := by
      have hcomp : (fun r : List Bool => evalA ((n, w), y) (r.take (cap ((n, w), y)))) =
          (evalA ((n, w), y)) ∘ (fun r => r.take (cap ((n, w), y))) := rfl
      rw [hcomp, ← PMF.map_comp, htake_dist, ← hlaw ((n, w), y) (cap ((n, w), y)) le_rfl]
    have hmap_eq : (BitString.uniformList t).map
        (fun r => decide (evalA ((n, w), y) (r.take (cap ((n, w), y))) = x)) =
        (ProbComp.eval (A ((n, w), y))).map (fun z => decide (z = x)) := by
      rw [← heval_dist, PMF.map_comp]
      rfl
    rw [hmap_eq]
    simp only [PMF.map_apply]
    congr 1
    rw [tsum_eq_single x]
    · simp
    · intro z hz
      simp [hz]

end Papers.arxiv_2409_12744
