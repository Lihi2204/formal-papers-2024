module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Buss, Emre Yolcu, "Regular resolution
   effectively simulates resolution", arXiv:2402.15871, https://arxiv.org/abs/2402.15871.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.ProofSystem
public import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
public import Papers.arxiv_2402_15871.ProofSystems
public import Papers.arxiv_2402_15871.Substitutions
public import Papers.arxiv_2402_15871.SubstitutionClosure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Automatability, Weak Automatability, and Reductions from Effective Simulation

This module formalizes Section 4.2 of Sam Buss and Emre Yolcu, "Regular resolution effectively
simulates resolution" (`arXiv:2402.15871`), together with concrete non-degenerate witnesses
establishing joint non-vacuity of the main definitions and theorems.

## Main definitions

* `Papers.arxiv_2402_15871.AutomatesVia`: a fixed binary multi-tape Turing machine automating
  proof system `P` via proof system `R` in polynomial time.
* `Papers.arxiv_2402_15871.Automatable`: automatability of a Cook–Reckhow proof system
  (Definition 4.3, `def:automatability`).
* `Papers.arxiv_2402_15871.WeaklyAutomatable`: weak automatability of a Cook–Reckhow proof
  system (Definition 4.3, `def:automatability`).
* `Papers.arxiv_2402_15871.projectBussYolcuProof`: polynomial-time projection from regular
  resolution proofs of `bussYolcuFormula φ r` to general resolution proofs of `φ`.

## Main results

* `Papers.arxiv_2402_15871.WeaklyAutomatable.of_effectivelySimulates`: Proposition 4.4
  (`prop:effective-simulations-reduce-weak-automatability`; Pitassi–Santhanam 2010,
  Proposition 2.7) — effective simulations reduce weak automatability.
* `Papers.arxiv_2402_15871.resolution_weaklyAutomatable_of_regularResolution`: Corollary 4.5
  (`cor:regular-weak-automatability`) — if regular resolution is weakly automatable, then so is
  resolution.
* `Papers.arxiv_2402_15871.resolution_automatable_of_regularResolution`: Corollary 4.6
  (`cor:regular-automatability`) — if regular resolution is automatable, then so is resolution.
-/

public section

namespace Papers.arxiv_2402_15871

open Cslib.Logic.PL Cslib.Complexity Turing Turing.MultiTapeTM ComputableInPolyTime

/-! ### Automatability and weak automatability (Definition 4.3) -/

/-- `P` is **automatable via `R`** if there exists a deterministic binary multi-tape Turing machine
with finitely many states and a polynomial `p` such that, for every formula `φ` and every `P`-proof
`π` of `φ`, the machine halts on `encCNF φ` with an `R`-proof `π'` of `φ` within time
`p(|encCNF φ| + |π|)`. -/
@[expose] def AutomatesVia (P R : ProofSystem encCNF UNSAT) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State)
    (p : Polynomial ℕ),
    ∀ (φ : CNF ℕ) (π : List Bool), P π = φ →
      ∃ π' : List Bool, R π' = φ ∧
        tm.Computes (encCNF φ) π' ∧
        tm.RunsInTime (encCNF φ) (p.eval ((encCNF φ).length + π.length))

/-- **Automatability** (Definition 4.3, `def:automatability`): `P` is automatable if `P` is
automatable via `P` itself. -/
@[expose] def Automatable (P : ProofSystem encCNF UNSAT) : Prop :=
  AutomatesVia P P

/-- **Weak automatability** (Definition 4.3, `def:automatability`): `P` is weakly automatable if
there exists some Cook–Reckhow proof system `R` for `UNSAT` via which `P` is automatable. -/
@[expose] def WeaklyAutomatable (P : ProofSystem encCNF UNSAT) : Prop :=
  ∃ R : ProofSystem encCNF UNSAT, AutomatesVia P R

/-- Every automatable proof system is weakly automatable. -/
theorem Automatable.weaklyAutomatable {P : ProofSystem encCNF UNSAT} (h : Automatable P) :
    WeaklyAutomatable P :=
  ⟨P, h⟩

/-! ### Shared dovetailing search machine -/

private theorem poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial d c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)

private theorem halted_and_output_of_computes_runsInTime {k : ℕ} {State : Type}
    {tm : MultiTapeTM k Bool State} {w out : List Bool} {t : ℕ}
    (hcomp : tm.Computes w out) (htime : tm.RunsInTime w t) :
    (tm.runFrom (tm.initCfg w) t).Halted ∧ (tm.runFrom (tm.initCfg w) t).output = out := by
  let p := MultiTapeNTM.ComputationPath.ofDeterministic tm w t
  have hhalt : (tm.runFrom (tm.initCfg w) t).Halted := htime p le_rfl
  obtain ⟨u, hu, hout⟩ := hcomp
  have heq : tm.runFrom (tm.initCfg w) t = tm.runFrom (tm.initCfg w) u :=
    (le_total t u).elim (fun h => (runFrom_eq_of_halt tm _ h hhalt).symm)
      (fun h => runFrom_eq_of_halt tm _ h hu)
  exact ⟨hhalt, heq ▸ hout⟩

/-- Core dovetailing reduction: if `f` effectively reduces `Q`-proofs to polynomial-size `P`-proofs,
`P` is automatable via `R`, and `proj` converts any `R`-proof of `f (φ, r)` into an `S`-proof of
`φ` in polynomial time, then `Q` is automatable via `S`. -/
private theorem automatesVia_of_effective_projection
    {P Q R S : ProofSystem encCNF UNSAT}
    {f : CNF ℕ × ℕ → CNF ℕ}
    (hf_poly : ComputableInPolyTime f (encPair encCNF encUnary) encCNF)
    {p_sim : Polynomial ℕ}
    (hsim : ∀ (φ : CNF ℕ) (s : ℕ) (π : List Bool),
      Q π = φ → π.length ≤ s →
      ∃ π_P : List Bool, P π_P = f (φ, s) ∧ π_P.length ≤ p_sim.eval ((encCNF φ).length + s))
    (hauto : AutomatesVia P R)
    {proj : (CNF ℕ × ℕ) × List Bool → List Bool}
    (hproj_poly : ComputableInPolyTime proj (encPair (encPair encCNF encUnary) encBits) encBits)
    (hproj_ok : ∀ (φ : CNF ℕ) (r : ℕ) (π_R : List Bool),
      R π_R = f (φ, r) → S (proj ((φ, r), π_R)) = φ) :
    AutomatesVia Q S := by
  classical
  obtain ⟨kA, StateA, hFinA, tmA, pA, htmA⟩ := hauto
  have : Fintype StateA := Fintype.ofFinite StateA
  let eS : StateA ↪ ℕ := (Fintype.equivFin StateA).toEmbedding.trans Fin.valEmbedding
  let dA : Universal.Desc := Universal.desc eS Universal.eBit tmA
  obtain ⟨c_f, d_f, hf_len⟩ := hf_poly.polyBounded_length.exists_le
  -- Budget polynomial `T(X) = pA(c_f * (2 * X + 2)^d_f + p_sim(X))`.
  let q_f : Polynomial ℕ := .C c_f * (2 * .X + 2) ^ d_f
  let T : Polynomial ℕ := pA.comp (q_f + p_sim)
  -- Loop state `Option ((CNF ℕ × ℕ) × Option (List Bool))` with `none` encoding `[]` (halt).
  let St := Option ((CNF ℕ × ℕ) × Option (List Bool))
  let encSt := encOption (encPair (encPair encCNF encUnary) (encOption encBits))
  let init : CNF ℕ → St := fun φ => some ((φ, 0), none)
  let step : St → St := fun st =>
    st.elim none fun pair =>
      pair.2.elim
        (let φ := pair.1.1
         let r := pair.1.2
         let budget := T.eval ((encCNF φ).length + r)
         (Universal.runWord dA (encCNF (f (φ, r))) budget).elim
           (some ((φ, r + 1), none))
           fun π_R =>
             if decide (R π_R = f (φ, r)) then some ((φ, r), some π_R)
             else some ((φ, r + 1), none))
        fun _ => none
  let fin : St → List Bool := fun st =>
    st.elim [] fun pair =>
      pair.2.elim [] fun π_R => proj (pair.1, π_R)
  have hinit_poly : ComputableInPolyTime init encCNF encSt :=
    (optionSome _).comp ((id'.prod (const 0)).prod (const none))
  have hfin_poly : ComputableInPolyTime fin encSt encBits :=
    optionElimWithInput id' (const [])
      (optionElimWithInput (snd _ _).snd' (const [])
        (hproj_poly.comp ((fst _ _).snd'.fst'.prod (snd _ _))))
  have hstep_poly : ComputableInPolyTime step encSt encSt := by
    refine optionElimWithInput id' (const none) ?_
    let encA1 := encPair encSt (encPair (encPair encCNF encUnary) (encOption encBits))
    have h1 := id' (encIn := encA1)
    refine optionElimWithInput h1.snd'.snd' ?_ (const none)
    have hφr := h1.snd'.fst'
    have hφ := hφr.fst'
    have hr := hφr.snd'
    have hbudget : ComputableInPolyTime
        (fun a : St × ((CNF ℕ × ℕ) × Option (List Bool)) =>
          T.eval ((encCNF a.2.1.1).length + a.2.1.2)) encA1 encUnary :=
      (unary_eval T).comp (unary_add' ((encoding_length encCNF).comp hφ) hr)
    have hf_word : ComputableInPolyTime
        (fun a : St × ((CNF ℕ × ℕ) × Option (List Bool)) => encCNF (f a.2.1)) encA1 encBits :=
      (of_eq (f := encCNF) (encOut := encBits) fun _ => rfl).comp (hf_poly.comp hφr)
    have hrun : ComputableInPolyTime
        (fun a : St × ((CNF ℕ × ℕ) × Option (List Bool)) =>
          Universal.runWord dA (encCNF (f a.2.1)) (T.eval ((encCNF a.2.1.1).length + a.2.1.2)))
        encA1 (encOption encBits) :=
      Universal.computableInPolyTime_runWord (const dA) hf_word hbudget
    have hnext1 : ComputableInPolyTime
        (fun a : St × ((CNF ℕ × ℕ) × Option (List Bool)) =>
          (some ((a.2.1.1, a.2.1.2 + 1), none) : St)) encA1 encSt :=
      (optionSome _).comp ((hφ.prod (unary_add' hr (const 1))).prod (const none))
    refine optionElimWithInput hrun hnext1 ?_
    let encA2 := encPair encA1 encBits
    have h2 := id' (encIn := encA2)
    have hchk := decide_eq' (R.computable.comp h2.snd') (hf_poly.comp (hφr.comp h2.fst'))
    have hfound : ComputableInPolyTime
        (fun b : (St × ((CNF ℕ × ℕ) × Option (List Bool))) × List Bool =>
          (some (b.1.2.1, some b.2) : St)) encA2 encSt :=
      (optionSome _).comp ((hφr.comp h2.fst').prod ((optionSome encBits).comp h2.snd'))
    exact hchk.ite' hfound (hnext1.comp h2.fst')
  obtain ⟨k, State, hFin, tm, c, d, hterm, -⟩ :=
    exists_partial_iterateWhile hinit_poly hstep_poly hfin_poly
  -- Upper bound polynomial `p_out(X) = c * (X + 2) * (5 * X + T(X) + 6) ^ d`.
  let p_out : Polynomial ℕ := .C c * (.X + 2) * (5 * .X + T + 6) ^ d
  refine ⟨k, State, hFin, tm, p_out, fun φ π hQ => ?_⟩
  set s := π.length
  set X := (encCNF φ).length + s
  let Good : ℕ → Prop := fun r =>
    ∃ π_R : List Bool,
      Universal.runWord dA (encCNF (f (φ, r))) (T.eval ((encCNF φ).length + r)) = some π_R ∧
      R π_R = f (φ, r)
  have hGood_s : Good s := by
    obtain ⟨π_P, hP, hπP_le⟩ := hsim φ s π hQ le_rfl
    obtain ⟨π_R, hR, hcomp, htime⟩ := htmA (f (φ, s)) π_P hP
    obtain ⟨hhalt, hout⟩ := halted_and_output_of_computes_runsInTime hcomp htime
    have hf_s : (encCNF (f (φ, s))).length ≤ q_f.eval X := by
      have h1 := hf_len (φ, s)
      have hpair : (encPair encCNF encUnary (φ, s)).length + 1 ≤ 2 * X + 2 := by
        simp only [length_encPair, encUnary_apply, List.length_replicate, X]; omega
      have h2 := Nat.mul_le_mul_left c_f (Nat.pow_le_pow_left hpair d_f)
      simpa [q_f] using h1.trans h2
    have htime_le : pA.eval ((encCNF (f (φ, s))).length + π_P.length) ≤ T.eval X := by
      have harg : (encCNF (f (φ, s))).length + π_P.length ≤ (q_f + p_sim).eval X := by
        simp only [Polynomial.eval_add]
        exact Nat.add_le_add hf_s hπP_le
      simpa [T, Polynomial.eval_comp] using poly_eval_mono pA harg
    have hrun := Universal.runWord_desc_of_halted eS tmA hhalt htime_le
    rw [hout] at hrun
    exact ⟨π_R, hrun, hR⟩
  let r₀ := Nat.find (⟨s, hGood_s⟩ : ∃ r, Good r)
  have hr₀_le : r₀ ≤ s := Nat.find_min' ⟨s, hGood_s⟩ hGood_s
  have hr₀_good : Good r₀ := Nat.find_spec (⟨s, hGood_s⟩ : ∃ r, Good r)
  have hr₀_min : ∀ n < r₀, ¬ Good n := fun n hn => Nat.find_min (⟨s, hGood_s⟩ : ∃ r, Good r) hn
  obtain ⟨π_R, hrun_r₀, hR_r₀⟩ := hr₀_good
  -- Trace `step^[n] (init φ)` for `n ≤ r₀`.
  have htrace : ∀ n ≤ r₀, step^[n] (init φ) = some ((φ, n), none) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      rw [Function.iterate_succ_apply', hprev]
      have hbad : ¬ Good m := hr₀_min m (by omega)
      dsimp only [step, Option.elim_some, Option.elim_none]
      cases hrm : Universal.runWord dA (encCNF (f (φ, m))) (T.eval ((encCNF φ).length + m)) with
      | none => rfl
      | some w =>
        have hne : R w ≠ f (φ, m) := fun heq => hbad ⟨w, hrm, heq⟩
        simp [hne]
  have hstep_r₀ : step^[r₀ + 1] (init φ) = some ((φ, r₀), some π_R) := by
    rw [Function.iterate_succ_apply', htrace r₀ le_rfl]
    dsimp only [step, Option.elim_some, Option.elim_none]
    rw [hrun_r₀]
    simp [hR_r₀]
  have hstep_halt : step^[r₀ + 2] (init φ) = none := by
    rw [Function.iterate_succ_apply', hstep_r₀]
    rfl
  -- Bound the encoded length of all states up to round `r = r₀ + 1`.
  let l := 4 * X + T.eval X + 5
  have hlen_bound : ∀ n ≤ r₀ + 1, (encSt (step^[n] (init φ))).length ≤ l := by
    intro n hn
    rcases lt_or_eq_of_le hn with hlt | rfl
    · rw [htrace n (Nat.le_of_lt_succ hlt)]
      simp only [encSt, encOption_some, encOption_none, List.length_cons, List.length_nil,
        length_encPair, encUnary_apply, List.length_replicate]
      omega
    · rw [hstep_r₀]
      have hpiR_len : π_R.length ≤ T.eval X := by
        have h1 := Universal.length_le_of_runWord_eq_some hrun_r₀
        have h2 := poly_eval_mono T (show (encCNF φ).length + r₀ ≤ X by omega)
        exact h1.trans h2
      simp only [encSt, encOption_some, List.length_cons, length_encPair, encUnary_apply,
        List.length_replicate, encBits_apply]
      omega
  have hne_before : ∀ n < r₀ + 1, encSt (step^[n + 1] (init φ)) ≠ [] := by
    intro n hn
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
    · rw [htrace (n + 1) (by omega)]
      simp [encSt]
    · rw [hstep_r₀]
      simp [encSt]
  have hnil_end : encSt (step^[r₀ + 1 + 1] (init φ)) = [] := by
    rw [show r₀ + 1 + 1 = r₀ + 2 from rfl, hstep_halt]
    rfl
  have hrun_tm := hterm φ (r₀ + 1) l hlen_bound hne_before hnil_end
  have hfin_eq : fin (step^[r₀ + 1] (init φ)) = proj ((φ, r₀), π_R) := by
    rw [hstep_r₀]; rfl
  rw [hfin_eq, encBits_apply] at hrun_tm
  refine ⟨proj ((φ, r₀), π_R), hproj_ok φ r₀ π_R hR_r₀, hrun_tm.1, ?_⟩
  refine hrun_tm.2.1.mono ?_
  have hr_le : r₀ + 1 + 1 ≤ X + 2 := by omega
  have hl_le : l + (encCNF φ).length + 1 ≤ (5 * .X + T + 6).eval X := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_X, l]
    omega
  have hpow : (l + (encCNF φ).length + 1) ^ d ≤ ((5 * .X + T + 6).eval X) ^ d :=
    Nat.pow_le_pow_left hl_le d
  have hmul : c * (r₀ + 1 + 1) * (l + (encCNF φ).length + 1) ^ d ≤
      c * (X + 2) * ((5 * .X + T + 6).eval X) ^ d :=
    Nat.mul_le_mul (Nat.mul_le_mul_left c hr_le) hpow
  simpa only [p_out, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] using hmul

/-! ### Proposition 4.4, Corollary 4.5, and Corollary 4.6 -/

/-- Companion proof system `R'` constructed in the proof of Proposition 4.4: a certificate
`((φ, r), π_R)` proves `φ` when `R π_R = f (φ, r)`. -/
private def effectiveCompanionProofSystem
    (f : CNF ℕ × ℕ → CNF ℕ)
    (hf_poly : ComputableInPolyTime f (encPair encCNF encUnary) encCNF)
    (hf_unsat : ∀ φ s, φ ∈ UNSAT ↔ f (φ, s) ∈ UNSAT)
    (R : ProofSystem encCNF UNSAT) : ProofSystem encCNF UNSAT where
  toFun π :=
    let dec : Decoder (encPair (encPair encCNF encUnary) encBits) :=
      .pair (.pair cnfDecoder .unary) .bits
    let cert := dec.decode π
    if decide (R cert.2 = f cert.1) then cert.1.1 else [[]]
  computable := by
    let dec : Decoder (encPair (encPair encCNF encUnary) encBits) :=
      .pair (.pair cnfDecoder .unary) .bits
    obtain ⟨_, _, hD⟩ := dec.computable
    have hdec : ComputableInPolyTime dec.decode encBits
        (encPair (encPair encCNF encUnary) encBits) := hD.computableInPolyTime
    have hchk := decide_eq' (R.computable.comp hdec.snd') (hf_poly.comp hdec.fst')
    exact hchk.ite' hdec.fst'.fst' (const [[]])
  range_eq := by
    let dec : Decoder (encPair (encPair encCNF encUnary) encBits) :=
      .pair (.pair cnfDecoder .unary) .bits
    refine Set.Subset.antisymm ?_ fun φ hφ => ?_
    · rintro _ ⟨π, rfl⟩
      dsimp only
      split_ifs with h
      · have heq : R (dec.decode π).2 = f (dec.decode π).1 := of_decide_eq_true h
        have hmem : f (dec.decode π).1 ∈ UNSAT := heq ▸ R.mem (dec.decode π).2
        exact (hf_unsat (dec.decode π).1.1 (dec.decode π).1.2).2 hmem
      · rintro ⟨σ, hσ⟩; simp at hσ
    · have hf0 : f (φ, 0) ∈ UNSAT := (hf_unsat φ 0).1 hφ
      obtain ⟨π_R, hπR⟩ := R.exists_eq hf0
      refine ⟨encPair (encPair encCNF encUnary) encBits ((φ, 0), π_R), ?_⟩
      dsimp only
      rw [dec.decode_enc]
      simp [hπR]

/-- **Proposition 4.4 (`prop:effective-simulations-reduce-weak-automatability`; Pitassi–Santhanam
2010, Proposition 2.7)**: if `P` effectively simulates `Q` and `P` is weakly automatable, then `Q`
is weakly automatable. -/
theorem WeaklyAutomatable.of_effectivelySimulates {P Q : ProofSystem encCNF UNSAT}
    (hsim : EffectivelySimulates P Q) (hP : WeaklyAutomatable P) : WeaklyAutomatable Q := by
  obtain ⟨f, hf_poly, hf_unsat, p_sim, hp_sim⟩ := hsim
  obtain ⟨R, hauto⟩ := hP
  let S := effectiveCompanionProofSystem f hf_poly hf_unsat R
  refine ⟨S, automatesVia_of_effective_projection hf_poly hp_sim hauto
    (of_eq (f := encPair (encPair encCNF encUnary) encBits) (encOut := encBits) fun _ => rfl)
    fun φ r π_R hR => ?_⟩
  let dec : Decoder (encPair (encPair encCNF encUnary) encBits) :=
    .pair (.pair cnfDecoder .unary) .bits
  change (if decide (R (dec.decode (encPair (encPair encCNF encUnary) encBits ((φ, r), π_R))).2 =
      f (dec.decode (encPair (encPair encCNF encUnary) encBits ((φ, r), π_R))).1) then
      (dec.decode (encPair (encPair encCNF encUnary) encBits ((φ, r), π_R))).1.1 else [[]]) = φ
  rw [dec.decode_enc]
  simp [hR]

/-- **Corollary 4.5 (`cor:regular-weak-automatability`, Buss–Yolcu)**: if regular resolution is
weakly automatable, then general resolution is weakly automatable. -/
theorem resolution_weaklyAutomatable_of_regularResolution
    (h : WeaklyAutomatable regularResolutionProofSystem) :
    WeaklyAutomatable resolutionProofSystem :=
  h.of_effectivelySimulates regularResolution_effectivelySimulates_resolution

/-- Polynomial-time projection converting a regular resolution proof of `bussYolcuFormula φ r`
into a general resolution proof of `φ` (used in Corollary 4.6). -/
@[expose] def projectBussYolcuProof (p : (CNF ℕ × ℕ) × List Bool) : List Bool :=
  let φ := p.1.1
  let r := p.1.2
  let reg := regCertDecoder.decode p.2
  if checkRegCert reg then
    let σ := bussYolcuFiniteSubst φ r
    let raw' := substResRaw (bussYolcuFormula φ r) reg.1.2 σ
    encResCert (φ, raw')
  else
    encResCert (φ, [([], none)])

/-- `projectBussYolcuProof` is computable in polynomial time. -/
theorem computableInPolyTime_projectBussYolcuProof :
    ComputableInPolyTime projectBussYolcuProof
      (encPair (encPair encCNF encUnary) encBits) encBits := by
  unfold projectBussYolcuProof
  obtain ⟨_, _, hD⟩ := regCertDecoder.computable
  have hdec : ComputableInPolyTime regCertDecoder.decode encBits encRegCert :=
    hD.computableInPolyTime
  have hp := id' (encIn := encPair (encPair encCNF encUnary) encBits)
  have hφ := hp.fst'.fst'
  have hreg := hdec.comp hp.snd'
  have hchk := computableInPolyTime_checkRegCert.comp hreg
  have hσ := computableInPolyTime_bussYolcuFiniteSubst.comp hp.fst'
  have hby := computableInPolyTime_bussYolcuFormula.comp hp.fst'
  have hraw' := computableInPolyTime_substResRaw.comp ((hby.prod hreg.fst'.snd').prod hσ)
  have henc : ComputableInPolyTime encResCert encResCert encBits := of_eq fun _ => rfl
  exact (hchk.ite'
    (henc.comp (hφ.prod hraw'))
    (henc.comp (hφ.prod (const [([], none)])))).of_enc_eq fun _ => rfl

/-- If `π_R` is a regular resolution proof of `bussYolcuFormula φ r`, then
`projectBussYolcuProof ((φ, r), π_R)` is a general resolution proof of `φ`. -/
theorem resolutionProofSystem_projectBussYolcuProof {φ : CNF ℕ} {r : ℕ} {π_R : List Bool}
    (hπ : regularResolutionProofSystem π_R = bussYolcuFormula φ r) :
    resolutionProofSystem (projectBussYolcuProof ((φ, r), π_R)) = φ := by
  rw [regularResolutionProofSystem_apply] at hπ
  rw [resolutionProofSystem_apply]
  unfold projectBussYolcuProof
  dsimp only
  split_ifs at hπ with hchk
  · simp only [hchk, ↓reduceIte]
    rw [resCertDecoder.decode_enc]
    rw [checkRegCert_eq_true_iff] at hchk
    have hcert_by :
        checkResCert (bussYolcuFormula φ r, (regCertDecoder.decode π_R).1.2) = true := by
      rw [← hπ]; exact hchk.1
    have hsub_chk := checkResCert_substResRaw (bussYolcuFiniteSubst φ r) hcert_by
    rw [show (bussYolcuFiniteSubst φ r).toSubst = bussYolcuSubst φ r from rfl,
      applySubstCNF_bussYolcuFormula] at hsub_chk
    have href_filt : IsResRefutation (φ.filter fun c => !isTautologyBool c)
        ((substResRaw (bussYolcuFormula φ r) (regCertDecoder.decode π_R).1.2
          (bussYolcuFiniteSubst φ r)).map toResStep) :=
      checkResCert_eq_true_iff.1 hsub_chk
    have href_phi : IsResRefutation φ
        ((substResRaw (bussYolcuFormula φ r) (regCertDecoder.decode π_R).1.2
          (bussYolcuFiniteSubst φ r)).map toResStep) := by
      refine ⟨⟨fun k hk => ?_, href_filt.1.2⟩, href_filt.2⟩
      obtain ⟨_, hval⟩ := href_filt.1.1 k hk
      refine ⟨hk, ?_⟩
      cases hj : ((substResRaw (bussYolcuFormula φ r) (regCertDecoder.decode π_R).1.2
          (bussYolcuFiniteSubst φ r)).map toResStep)[k].just with
      | init =>
        rw [hj] at hval
        obtain ⟨c, hc, hse⟩ := hval
        exact ⟨c, (List.mem_filter.1 hc).1, hse⟩
      | resolve a b y =>
        rw [hj] at hval; exact hval
    have hchk_phi : checkResCert (φ, substResRaw (bussYolcuFormula φ r)
        (regCertDecoder.decode π_R).1.2 (bussYolcuFiniteSubst φ r)) = true :=
      checkResCert_eq_true_iff.2 href_phi
    simp only [hchk_phi, ↓reduceIte]
  · simp only [hchk, Bool.false_eq_true, ↓reduceIte]
    rw [resCertDecoder.decode_enc]
    have hnil_mem : [] ∈ φ := by
      have hmem : [] ∈ bussYolcuFormula φ r := by rw [← hπ]; simp
      rw [bussYolcuFormula_eq_append, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · exact h1
      · rw [mem_addedTwoClauses] at h2
        obtain ⟨_, _, _, _, hbad | hbad⟩ := h2 <;> simp at hbad
    have hchk_nil : checkResCert (φ, [([], none)]) = true := by
      rw [checkResCert_eq_true_iff]
      refine ⟨⟨fun k hk => ?_, fun i j hi hj _ => by simp at hi hj; omega⟩, by simp, rfl⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      exact ⟨hk, ⟨[], hnil_mem, Clause.SetEq.refl []⟩⟩
    simp only [hchk_nil, ↓reduceIte]

/-- **Corollary 4.6 (`cor:regular-automatability`, Buss–Yolcu)**: if regular resolution is
automatable, then general resolution is automatable. -/
theorem resolution_automatable_of_regularResolution
    (h : Automatable regularResolutionProofSystem) :
    Automatable resolutionProofSystem := by
  obtain ⟨c_f, d_f, hf_len⟩ :=
    computableInPolyTime_bussYolcuFormula.polyBounded_length.exists_le
  let q_f : Polynomial ℕ := .C c_f * (3 * .X + 4) ^ d_f
  let p_step : Polynomial ℕ := 6 * (.X + 1) ^ 3 + 1
  let p_sim : Polynomial ℕ := .C 300 * (q_f + p_step + 1) ^ 3
  have hsim : ∀ (φ : CNF ℕ) (s : ℕ) (π : List Bool),
      resolutionProofSystem π = φ → π.length ≤ s →
      ∃ π_P : List Bool,
        regularResolutionProofSystem π_P = bussYolcuFormula φ s ∧
        π_P.length ≤ p_sim.eval ((encCNF φ).length + s) := by
    intro φ s π hQ hπs
    obtain ⟨steps, href, hlen_s, hdh_s⟩ := exists_isResRefutation_of_resolutionProof hQ
    obtain ⟨steps', hreg', hsize', -⟩ :=
      exists_regular_refutation_bussYolcuFormula href (hdh_s.trans hπs)
    obtain ⟨π', hP', hlen'⟩ :=
      exists_regularResolutionProof_of_isRegularResRefutation hreg'
    refine ⟨π', hP', ?_⟩
    set X := (encCNF φ).length + s
    have henc_f : (encCNF (bussYolcuFormula φ s)).length ≤ q_f.eval X := by
      have h1 := hf_len (φ, s)
      have hpair : (encPair encCNF encUnary (φ, s)).length + 1 ≤ 3 * X + 4 := by
        simp only [length_encPair, encUnary_apply, List.length_replicate, X]; omega
      have h2 := Nat.mul_le_mul_left c_f (Nat.pow_le_pow_left hpair d_f)
      simpa [q_f] using h1.trans h2
    have hnv : φ.numVars ≤ X := by
      rw [← CNF.length_distinctVars]
      have h1 : φ.distinctVars.length ≤ φ.vars.length := by
        rw [← List.toFinset_card_of_nodup (CNF.nodup_distinctVars φ)]
        calc φ.distinctVars.toFinset.card = φ.vars.toFinset.card := by
              congr 1; ext v; simp [CNF.mem_distinctVars]
          _ ≤ φ.vars.length := List.toFinset_card_le _
      have h2 := SAT.length_vars_le φ
      omega
    have hs_le : steps.length ≤ X + 1 := by omega
    have hsteps'_le : steps'.length ≤ p_step.eval X := by
      have h6 : 6 * s * φ.numVars * steps.length ≤ 6 * (X + 1) ^ 3 := by
        have h1 : s ≤ X + 1 := by omega
        have h2 : φ.numVars ≤ X + 1 := by omega
        calc 6 * s * φ.numVars * steps.length
            = 6 * (s * (φ.numVars * steps.length)) := by ring
          _ ≤ 6 * ((X + 1) * ((X + 1) * (X + 1))) :=
            Nat.mul_le_mul_left 6 (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 hs_le))
          _ = 6 * (X + 1) ^ 3 := by ring
      have hmax : max 1 (6 * s * φ.numVars * steps.length) ≤ 6 * (X + 1) ^ 3 + 1 := by omega
      simpa [p_step] using hsize'.trans hmax
    have hsum : (encCNF (bussYolcuFormula φ s)).length + steps'.length + 1 ≤
        (q_f + p_step + 1).eval X := by
      simp only [Polynomial.eval_add, Polynomial.eval_one]
      omega
    exact hlen'.trans (by
      simpa only [p_sim, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] using
        Nat.mul_le_mul_left 300 (Nat.pow_le_pow_left hsum 3))
  exact automatesVia_of_effective_projection computableInPolyTime_bussYolcuFormula hsim h
    computableInPolyTime_projectBussYolcuProof
    fun φ r π_R hR => resolutionProofSystem_projectBussYolcuProof hR

/-! ### Non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- A concrete non-degenerate unsatisfiable 2-variable CNF formula
`(x₀ ∨ x₁) ∧ ¬x₀ ∧ ¬x₁` (neither empty nor containing an empty clause). -/
@[expose] def sampleUnsatCNF : CNF ℕ :=
  [[(0, true), (1, true)], [(0, false)], [(1, false)]]

/-- Concrete regular resolution refutation of `sampleUnsatCNF` of size `5` and height `2`. -/
@[expose] def sampleRegularRefutation : List (ResStep ℕ) :=
  [⟨[(0, true), (1, true)], .init⟩,
   ⟨[(0, false)], .init⟩,
   ⟨[(1, true)], .resolve 0 1 0⟩,
   ⟨[(1, false)], .init⟩,
   ⟨[], .resolve 2 3 1⟩]

/-- Concrete non-vacuity witness for `IsRegularResRefutation`, `theorem_3_1`, and
`applySubstCNF_bussYolcuFormula_of_not_isTautology` on the non-degenerate 2-variable formula
`sampleUnsatCNF`. -/
theorem witness_sampleUnsatCNF :
    sampleUnsatCNF ∈ UNSAT ∧
    IsRegularResRefutation sampleUnsatCNF sampleRegularRefutation ∧
    derivationHeight sampleRegularRefutation = 2 ∧
    applySubstCNF (bussYolcuSubst sampleUnsatCNF 2) (bussYolcuFormula sampleUnsatCNF 2) =
      sampleUnsatCNF := by
  have href : IsResRefutation sampleUnsatCNF sampleRegularRefutation := by
    have hchk : checkResCert (sampleUnsatCNF, sampleRegularRefutation.map ofResStep) = true := by
      decide
    have h1 := checkResCert_eq_true_iff.1 hchk
    rw [List.map_map] at h1
    have hid : toResStep ∘ ofResStep = id := funext toResStep_ofResStep
    simpa [hid] using h1
  have hreg : IsRegular sampleRegularRefutation := by
    have hmat : checkReachMatrix (sampleRegularRefutation.map ofResStep)
        [[true, false, false, false, false],
         [false, true, false, false, false],
         [true, true, true, false, false],
         [false, false, false, true, false],
         [true, true, true, true, true]] = true := by decide
    have h1 := isRegular_of_checkReachMatrix hmat
    rw [List.map_map] at h1
    have hid : toResStep ∘ ofResStep = id := funext toResStep_ofResStep
    simpa [hid] using h1
  have hdh : derivationHeight sampleRegularRefutation = 2 := by
    have h0 : nodeHeight sampleRegularRefutation 0 = 0 :=
      nodeHeight_init (by decide) rfl
    have h1 : nodeHeight sampleRegularRefutation 1 = 0 :=
      nodeHeight_init (by decide) rfl
    have h2 : nodeHeight sampleRegularRefutation 2 = 1 := by
      rw [nodeHeight_resolve (by decide) rfl (by decide) (by decide), h0, h1]; rfl
    have h3 : nodeHeight sampleRegularRefutation 3 = 0 :=
      nodeHeight_init (by decide) rfl
    have h4 : nodeHeight sampleRegularRefutation 4 = 2 := by
      rw [nodeHeight_resolve (by decide) rfl (by decide) (by decide), h2, h3]; rfl
    apply le_antisymm
    · refine derivationHeight_le_iff.2 fun k hk => ?_
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
        simp [sampleRegularRefutation] at hk; omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [← h4]
      exact nodeHeight_le_derivationHeight (by decide)
  have hnt : ∀ c ∈ sampleUnsatCNF, ¬ Clause.IsTautology c := by
    intro c hc
    rw [← isTautologyBool_eq_true_iff]
    simp only [sampleUnsatCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  exact ⟨href.not_satisfiable, ⟨href, hreg⟩, hdh,
    applySubstCNF_bussYolcuFormula_of_not_isTautology hnt 2⟩

/-- Concrete non-vacuity witness for the `spoiledGT` separation family at `q = 5` (`M = 1`):
`spoiledGT 5` is unsatisfiable, tautology-free, and admits both a general resolution refutation
and a regular resolution refutation of size at least `2`. -/
theorem witness_spoiledGT_nonvacuous :
    spoiledGT 5 ∈ UNSAT ∧
    (∀ c ∈ spoiledGT 5, ¬ Clause.IsTautology c) ∧
    ∃ steps : List (ResStep ℕ), IsRegularResRefutation (spoiledGT 5) steps ∧ 2 ≤ steps.length := by
  obtain ⟨steps, href, -⟩ := exists_refutation_spoiledGT (q := 5) (by omega)
  have hunsat : spoiledGT 5 ∈ UNSAT := href.not_satisfiable
  obtain ⟨rsteps, hreg⟩ := exists_regular_refutation_iff_not_satisfiable.2 hunsat
  have hlb := regular_refutation_spoiledGT_lower_bound (M := 1) le_rfl hreg
  exact ⟨hunsat, spoiledGT_not_isTautology 5, rsteps, hreg, by simpa using hlb⟩

end Papers.arxiv_2402_15871
