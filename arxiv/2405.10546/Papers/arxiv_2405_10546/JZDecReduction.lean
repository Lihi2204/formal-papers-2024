module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MIT Hardness Group, Erik D. Demaine, Lilly
   Hall, Hayashi Layers, Ricardo Ruiz, Naveen Venkat, "You Can't Solve These Super Mario Bros.
   Levels: Undecidable Mario Games", arXiv:2405.10546, https://arxiv.org/abs/2405.10546, DOI:
   https://doi.org/10.1016/j.tcs.2025.115549. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10546.JZDecCompleteness
import Mathlib.Tactic.FinCases

/-!
# `Inc-JZDec` Soundness & RE-Completeness (Theorem 2.2, Part 2)

This module formalizes soundness and computability for `compileCounterToIncJZDec`, yielding
**Theorem 2.2** (`incJZDecReach_reComplete`): reachability with `Inc-JZDec` counter gadgets is
RE-complete.
-/

public section

namespace Papers.arxiv_2405_10546

section IncJZDecSoundness

/-- Register state vector during `Inc-JZDec` simulation, optionally holding a decremented counter
`c` prior to restoration at the end of a non-zero `JZ`. -/
@[expose] def jzdActiveVec (N M : ℕ) (cfg : CounterConfig) (pdec : Option ℕ) : List ℕ :=
  match pdec with
  | none => jzdStateVec N M cfg.regs
  | some c => (jzdStateVec N M cfg.regs).set c (cfg.regs.getD c 0 - 1)

private theorem jzdActiveVec_length (N M : ℕ) (cfg : CounterConfig) (pdec : Option ℕ) :
    (jzdActiveVec N M cfg pdec).length = N + 4 * M := by
  cases pdec <;> simp [jzdActiveVec, jzdStateVec_length]

private theorem jzdActiveVec_getElem?_instr {N M : ℕ} (cfg : CounterConfig)
    (pdec : Option ℕ) (hp : ∀ c ∈ pdec, c < N) {k : ℕ} (hk : k < 4 * M) :
    (jzdActiveVec N M cfg pdec)[N + k]? = some 0 := by
  cases pdec with
  | none => exact jzdStateVec_getElem?_instr _ hk
  | some c =>
    have hc := hp c rfl
    dsimp [jzdActiveVec]
    rw [List.getElem?_set_ne (by omega)]
    exact jzdStateVec_getElem?_instr _ hk

/-- Soundness invariant linking reachable `Inc-JZDec` states to counter-machine
configurations. -/
private inductive JZDSimInv (P : CounterProblem) : SysConfig ℕ → Prop
  | atInstr (cfg : CounterConfig)
      (hr : CounterReaches P.machine.instrs P.initConfig cfg)
      (hlen : cfg.regs.length = P.machine.numCounters) :
      JZDSimInv P ⟨jzdStateVec P.machine.numCounters P.machine.instrs.length cfg.regs,
        jzdEntry P.machine.instrs cfg.pc⟩
  | afterF (cfg : CounterConfig) (c : ℕ) (isJZD : Bool) (hcN : c < P.machine.numCounters)
      (hr : CounterReaches P.machine.instrs P.initConfig cfg)
      (hlen : cfg.regs.length = P.machine.numCounters)
      (hpc : (isJZD = false ∧ P.machine.instrs[cfg.pc]? = some (.inc c)) ∨
             (isJZD = true ∧ (P.machine.instrs[cfg.pc]? = some (.dec c) ∨
               ∃ tgt, P.machine.instrs[cfg.pc]? = some (.jz c tgt)))) :
      JZDSimInv P ⟨(jzdStateVec P.machine.numCounters P.machine.instrs.length cfg.regs).set
        (P.machine.numCounters + 4 * cfg.pc) 1,
        10 + 10 * P.machine.instrs.length + 2 * c + (if isJZD then 1 else 0)⟩
  | atBus (cfg cfg' : CounterConfig) (bus : Fin 3) (fromRestore : Bool) (pdec : Option ℕ)
      (hr : CounterReaches P.machine.instrs P.initConfig cfg)
      (hlen : cfg.regs.length = P.machine.numCounters)
      (hstep : stepCounter P.machine.instrs cfg = some cfg')
      (hpdec : ∀ c ∈ pdec,
        c < P.machine.numCounters ∧ cfg'.regs.getD c 0 > 0 ∧
        ∃ tgt, P.machine.instrs[cfg.pc]? = some (.jz c tgt))
      (hb0 : bus = 0 → fromRestore = false →
        pdec = none ∧ ∃ c, P.machine.instrs[cfg.pc]? = some (.inc c))
      (hb0r : bus = 0 → fromRestore = true →
        pdec = none ∧ cfg'.pc = cfg.pc + 1 ∧ ∃ c tgt, P.machine.instrs[cfg.pc]? = some (.jz c tgt))
      (hb1 : bus = 1 → fromRestore = false ∧ pdec = none ∧
        ((∃ c, P.machine.instrs[cfg.pc]? = some (.dec c)) ∨
         (∃ c tgt, P.machine.instrs[cfg.pc]? = some (.jz c tgt) ∧ cfg'.pc = tgt)))
      (hb2 : bus = 2 → fromRestore = false ∧
        ((pdec = none ∧ ∃ c, P.machine.instrs[cfg.pc]? = some (.dec c)) ∨
         (∃ c tgt, pdec = some c ∧ P.machine.instrs[cfg.pc]? = some (.jz c tgt)))) :
      JZDSimInv P ⟨(jzdActiveVec P.machine.numCounters P.machine.instrs.length cfg' pdec).set
        (P.machine.numCounters + 4 * cfg.pc + (if fromRestore then 3 else 0)) 1,
        if bus.1 = 0 then jzdDec0 else if bus.1 = 1 then jzdDec1 else jzdNZ⟩
  | afterGate (cfg cfg' : CounterConfig) (tag : Fin 3) (pdec : Option ℕ)
      (hr : CounterReaches P.machine.instrs P.initConfig cfg)
      (hlen : cfg.regs.length = P.machine.numCounters)
      (hstep : stepCounter P.machine.instrs cfg = some cfg')
      (hpdec : ∀ c ∈ pdec,
        c < P.machine.numCounters ∧ cfg'.regs.getD c 0 > 0 ∧
        ∃ tgt, P.machine.instrs[cfg.pc]? = some (.jz c tgt))
      (htag0 : tag = 0 → pdec = none ∧ ∃ c, P.machine.instrs[cfg.pc]? = some (.inc c))
      (htag1 : tag = 1 → pdec = none ∧
        ((∃ c, P.machine.instrs[cfg.pc]? = some (.dec c)) ∨
         (∃ c tgt, P.machine.instrs[cfg.pc]? = some (.jz c tgt) ∧ cfg'.pc = tgt)))
      (htag2 : tag = 2 →
        (pdec = none ∧ ∃ c, P.machine.instrs[cfg.pc]? = some (.dec c)) ∨
        (∃ c tgt, pdec = some c ∧ P.machine.instrs[cfg.pc]? = some (.jz c tgt))) :
      JZDSimInv P ⟨((jzdActiveVec P.machine.numCounters P.machine.instrs.length cfg' pdec).set
        (P.machine.numCounters + 4 * cfg.pc) 1).set
        (P.machine.numCounters + 4 * cfg.pc + (tag.1 + 1)) 1,
        10 + 10 * cfg.pc + 1⟩
  | atG2 (cfg cfg' : CounterConfig)
      (hr : CounterReaches P.machine.instrs P.initConfig cfg)
      (hlen : cfg.regs.length = P.machine.numCounters)
      (hstep : stepCounter P.machine.instrs cfg = some cfg')
      (hpcc : cfg'.pc = cfg.pc + 1) :
      JZDSimInv P ⟨(jzdStateVec P.machine.numCounters P.machine.instrs.length cfg'.regs).set
        (P.machine.numCounters + 4 * cfg.pc + 1) 1,
        10 + 10 * cfg.pc + 2⟩
  | atH3 (cfg cfg' : CounterConfig) (isK : Bool) (pdec : Option ℕ)
      (hr : CounterReaches P.machine.instrs P.initConfig cfg)
      (hlen : cfg.regs.length = P.machine.numCounters)
      (hstep : stepCounter P.machine.instrs cfg = some cfg')
      (hpdec : ∀ c ∈ pdec,
        c < P.machine.numCounters ∧ cfg'.regs.getD c 0 > 0 ∧
        ∃ tgt, P.machine.instrs[cfg.pc]? = some (.jz c tgt))
      (hok0 : isK = false → pdec = none ∧
        ((∃ c, P.machine.instrs[cfg.pc]? = some (.dec c)) ∨
         (∃ c tgt, P.machine.instrs[cfg.pc]? = some (.jz c tgt) ∧ cfg'.pc = tgt)))
      (hok1 : isK = true →
        (pdec = none ∧ ∃ c, P.machine.instrs[cfg.pc]? = some (.dec c)) ∨
        (∃ c tgt, pdec = some c ∧ P.machine.instrs[cfg.pc]? = some (.jz c tgt))) :
      JZDSimInv P ⟨(jzdActiveVec P.machine.numCounters P.machine.instrs.length cfg' pdec).set
        (P.machine.numCounters + 4 * cfg.pc + (if isK then 3 else 2)) 1,
        10 + 10 * cfg.pc + 3⟩
  | atK4 (cfg cfg' : CounterConfig) (isJZ : Bool)
      (hr : CounterReaches P.machine.instrs P.initConfig cfg)
      (hlen : cfg.regs.length = P.machine.numCounters)
      (hstep : stepCounter P.machine.instrs cfg = some cfg')
      (hok0 : isJZ = false → ∃ c, P.machine.instrs[cfg.pc]? = some (.dec c))
      (hok1 : isJZ = true →
        cfg'.pc = cfg.pc + 1 ∧ ∃ c tgt, P.machine.instrs[cfg.pc]? = some (.jz c tgt)) :
      JZDSimInv P ⟨(if isJZ then
          ((jzdStateVec P.machine.numCounters P.machine.instrs.length cfg'.regs).set
            (P.machine.numCounters + 4 * cfg.pc + 1) 1).set
            (P.machine.numCounters + 4 * cfg.pc + 3) 1
        else
          (jzdStateVec P.machine.numCounters P.machine.instrs.length cfg'.regs).set
            (P.machine.numCounters + 4 * cfg.pc + 3) 1),
        10 + 10 * cfg.pc + 4⟩
  | atRestoreC (cfg cfg' : CounterConfig) (c tgt : ℕ) (hcN : c < P.machine.numCounters)
      (hr : CounterReaches P.machine.instrs P.initConfig cfg)
      (hlen : cfg.regs.length = P.machine.numCounters)
      (hstep : stepCounter P.machine.instrs cfg = some cfg')
      (hpc : P.machine.instrs[cfg.pc]? = some (.jz c tgt))
      (hcnz : cfg'.regs.getD c 0 > 0) :
      JZDSimInv P ⟨(jzdActiveVec P.machine.numCounters P.machine.instrs.length cfg' (some c)).set
        (P.machine.numCounters + 4 * cfg.pc + 3) 1,
        10 + 10 * P.machine.instrs.length + 2 * c⟩
  | aboutToTrapF (s : List ℕ) (i : ℕ) (hi : i < P.machine.instrs.length)
      (hzero : s[P.machine.numCounters + 4 * i]? = some 0) :
      JZDSimInv P ⟨s, 10 + 10 * i + 1⟩
  | aboutToTrapK (s : List ℕ) (i : ℕ) (hi : i < P.machine.instrs.length)
      (hzero : s[P.machine.numCounters + 4 * i + 3]? = some 0) :
      JZDSimInv P ⟨s, 10 + 10 * i + 4⟩
  | trap (s : List ℕ) : JZDSimInv P ⟨s, jzdTrap⟩

private theorem compileCounterToIncJZDec_gadget_at (P : CounterProblem)
    {k : ℕ} {g : GadgetInst ℕ IncJZDecLoc}
    (hgk : (compileCounterToIncJZDec P).system.gadgets[k]? = some g) :
    (k < P.machine.numCounters ∧ g = mkCounterJZD P.machine.instrs.length (P.init.getD k 0) k) ∨
    (∃ i < P.machine.instrs.length,
      (k = P.machine.numCounters + 4 * i ∧
        g = mkJZD_F P.machine.numCounters P.machine.instrs.length i
          (P.machine.instrs[i]?.getD .halt)) ∨
      (k = P.machine.numCounters + 4 * i + 1 ∧
        g = mkJZD_G P.machine.instrs i (P.machine.instrs[i]?.getD .halt)) ∨
      (k = P.machine.numCounters + 4 * i + 2 ∧
        g = mkJZD_H P.machine.instrs P.machine.numCounters i (P.machine.instrs[i]?.getD .halt)) ∨
      (k = P.machine.numCounters + 4 * i + 3 ∧
        g = mkJZD_K P.machine.instrs i (P.machine.instrs[i]?.getD .halt))) := by
  rw [compileCounterToIncJZDec_eq] at hgk; dsimp only at hgk
  let N := P.machine.numCounters
  let M := P.machine.instrs.length
  by_cases hkN : k < N
  · left
    refine ⟨hkN, ?_⟩
    rw [List.getElem?_append_left (by rw [List.length_map, List.length_range]; exact hkN),
      List.getElem?_map, List.getElem?_range hkN] at hgk
    exact (Option.some.inj hgk).symm
  · right
    rw [List.getElem?_append_right
      (by rw [List.length_map, List.length_range]; exact Nat.le_of_not_lt hkN)] at hgk
    simp only [List.length_map, List.length_range] at hgk
    have hlt : k - N < 4 * M := by
      by_contra hge
      have hlen : ((List.range M).map fun i =>
          mkInstrBlockJZD P.machine.instrs N i (P.machine.instrs[i]?.getD .halt)).flatten.length =
          4 * M := by
        have aux : ∀ n, ((List.range n).map fun i =>
            mkInstrBlockJZD P.machine.instrs N i
              (P.machine.instrs[i]?.getD .halt)).flatten.length = 4 * n := by
          intro n; induction n with
          | zero => rfl
          | succ n ih =>
            rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
              List.map_singleton, List.flatten_singleton, mkInstrBlockJZD_length]; omega
        exact aux M
      rw [List.getElem?_eq_none (by rw [hlen]; omega)] at hgk
      cases hgk
    let i := (k - N) / 4
    have hiM : i < M := Nat.div_lt_of_lt_mul (by omega)
    refine ⟨i, hiM, ?_⟩
    obtain ⟨hF, hG, hH, hK⟩ := jzdInstrGads_getElem? P.machine.instrs N i hiM
    have hdiv : k - N = 4 * i + (k - N) % 4 := (Nat.div_add_mod (k - N) 4).symm
    by_cases hm0 : (k - N) % 4 = 0
    · left
      rw [hm0, Nat.add_zero] at hdiv
      refine ⟨by omega, ?_⟩
      rw [hdiv, hF] at hgk
      exact (Option.some.inj hgk).symm
    · by_cases hm1 : (k - N) % 4 = 1
      · right; left
        rw [hm1] at hdiv
        refine ⟨by omega, ?_⟩
        rw [hdiv, hG] at hgk
        exact (Option.some.inj hgk).symm
      · by_cases hm2 : (k - N) % 4 = 2
        · right; right; left
          rw [hm2] at hdiv
          refine ⟨by omega, ?_⟩
          rw [hdiv, hH] at hgk
          exact (Option.some.inj hgk).symm
        · right; right; right
          have hm3 : (k - N) % 4 = 3 := by omega
          rw [hm3] at hdiv
          refine ⟨by omega, ?_⟩
          rw [hdiv, hK] at hgk
          exact (Option.some.inj hgk).symm

private def JZDHideEq (a b : ℕ) : Prop := a = b

private theorem stepCounter_len_eq {instrs : List CounterInstr} {a b : CounterConfig}
    (h : stepCounter instrs a = some b) : b.regs.length = a.regs.length := by
  cases hi : instrs[a.pc]? with
  | none => simp [stepCounter_eq, hi] at h
  | some ins =>
    cases ins with
    | inc c => rw [stepCounter_inc hi, Option.some.injEq] at h; subst h; simp
    | dec c => rw [stepCounter_dec hi, Option.some.injEq] at h; subst h; simp
    | jz c tgt => rw [stepCounter_jz hi] at h; split_ifs at h <;> cases h <;> rfl
    | halt => simp [stepCounter_eq, hi] at h

theorem compileCounterToIncJZDec_sound (P : CounterProblem) :
    GadgetReach incJZDec (compileCounterToIncJZDec P) → CounterHalts P := by
  rintro ⟨sfin, hreach⟩
  let prob := compileCounterToIncJZDec P
  let sys := prob.system
  let N := P.machine.numCounters
  let M := P.machine.instrs.length
  have hpcLt_of_step : ∀ {cfg cfg' : CounterConfig},
      stepCounter P.machine.instrs cfg = some cfg' → cfg.pc < M := by
    intro cfg cfg' hst
    by_contra hge
    rw [stepCounter_eq, List.getElem?_eq_none (Nat.not_lt.1 hge)] at hst
    cases hst
  have hinitInv : JZDSimInv P (prob.system.initConfig prob.start) := by
    dsimp only [prob]; simp only [System.initConfig_eq]
    rw [jzdStateVec_init P]
    exact JZDSimInv.atInstr P.initConfig Relation.ReflTransGen.refl
      (by simp [CounterProblem.initConfig_eq])
  have hstep_pres : ∀ a b : SysConfig ℕ,
      JZDSimInv P a → SystemStep incJZDec sys a b → JZDSimInv P b := by
    intro a b ha hstep
    cases hstep with
    | wireFwd hmem => cases hmem
    | wireBwd hmem => cases hmem
    | @gadget s k g x y q r hgk hsk hG =>
      obtain ⟨v, hv, ha'⟩ : ∃ v, JZDHideEq v (g.port x) ∧ JZDSimInv P ⟨s, v⟩ := ⟨_, rfl, ha⟩
      rcases compileCounterToIncJZDec_gadget_at P hgk with
        ⟨hkN, rfl⟩ | ⟨i, hiM, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · -- Counter gadget `k < N`
        cases ha' with
        | trap =>
          cases hG <;>
            (simp only [JZDHideEq, mkCounterJZD_eq, jzdTrap_eq] at hv) <;>
            omega
        | aboutToTrapF =>
          cases hG <;>
            (simp only [JZDHideEq, mkCounterJZD_eq] at hv) <;> omega
        | aboutToTrapK =>
          cases hG <;>
            (simp only [JZDHideEq, mkCounterJZD_eq] at hv) <;> omega
        | afterGate cfg _ tag _ _ _ hst _ _ _ _ =>
          have := hpcLt_of_step hst
          cases hG <;>
            (simp only [JZDHideEq, mkCounterJZD_eq] at hv) <;> omega
        | atG2 cfg _ _ _ hst _ =>
          have := hpcLt_of_step hst
          cases hG <;>
            (simp only [JZDHideEq, mkCounterJZD_eq] at hv) <;> omega
        | atH3 cfg _ _ _ _ _ hst _ _ _ =>
          have := hpcLt_of_step hst
          cases hG <;>
            (simp only [JZDHideEq, mkCounterJZD_eq] at hv) <;> omega
        | atK4 cfg _ isJZ _ _ hst _ _ =>
          have := hpcLt_of_step hst
          cases isJZ <;> cases hG <;>
            (simp only [JZDHideEq, mkCounterJZD_eq] at hv) <;> omega
        | atBus =>
          rename_i bus _ _ _ _ _ _ _ _ _ _
          fin_cases bus <;> cases hG <;>
            (simp only [JZDHideEq, mkCounterJZD_eq, jzdDec0_eq, jzdDec1_eq, jzdNZ_eq] at hv;
              dsimp at hv) <;> omega
        | atInstr cfg _ _ =>
          cases hG <;> (simp only [JZDHideEq, mkCounterJZD_eq] at hv) <;>
            · rcases jzdEntry_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
        | atRestoreC cfg cfg' c tgt hcN hr hlen hst hpc hcnz =>
          have hkc : k = c := by
            cases hG <;> (simp only [JZDHideEq, mkCounterJZD_eq] at hv) <;> omega
          subst hkc
          cases hG with
          | jzZero => simp only [JZDHideEq, mkCounterJZD_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkCounterJZD_eq] at hv; omega
          | inc =>
            simp only [JZDHideEq, mkCounterJZD_eq,
              jzdActiveVec] at hv hsk ⊢
            rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_self (by rw [jzdStateVec_length]; omega)] at hsk
            cases hsk
            have hqeq : cfg'.regs.getD k 0 - 1 + 1 = cfg'.regs.getD k 0 := by omega
            rw [hqeq, List.set_comm _ _ (by omega : N + 4 * cfg.pc + 3 ≠ k),
              list_set_restore1 _ (cfg'.regs.getD k 0 - 1) (cfg'.regs.getD k 0)
                (by rw [jzdStateVec_getElem?_counter _ hcN])]
            have hpcc : cfg'.pc = cfg.pc + 1 := by
              simp only [stepCounter_jz hpc] at hst
              split_ifs at hst with hz
              · cases hst; simp_all
              · cases hst; rfl
            exact JZDSimInv.atBus cfg cfg' 0 true none hr hlen hst
              (fun _ hc => by cases hc) (fun _ ht => by cases ht)
              (fun _ _ => ⟨rfl, hpcc, k, tgt, hpc⟩) (fun h => by simp at h)
              (fun h => by simp at h)
        | afterF cfg c isJZD hcN hr hlen hpc =>
          have hq_val : q = cfg.regs.getD k 0 := by
            rw [List.getElem?_set_ne (by omega), jzdStateVec_getElem?_counter _ hkN] at hsk
            cases hsk; rfl
          cases hG with
          | inc =>
            subst hq_val
            simp only [JZDHideEq, mkCounterJZD_eq, jzdDec0_eq] at hv hsk ⊢
            rcases hpc with ⟨rfl, hpc⟩ | ⟨rfl, _⟩
            · dsimp at hv
              have hkc : k = c := by omega
              subst hkc
              rw [List.set_comm _ _ (by omega : N + 4 * cfg.pc ≠ k),
                jzdStateVec_set_counter _ hlen hkN]
              let cfg' : CounterConfig :=
                ⟨cfg.pc + 1, cfg.regs.set k (cfg.regs.getD k 0 + 1)⟩
              exact JZDSimInv.atBus cfg cfg' 0 false none hr hlen
                (by simp [stepCounter_eq, hpc, cfg']) (fun _ hc => by cases hc)
                (fun _ _ => ⟨rfl, k, hpc⟩) (fun _ ht => by cases ht)
                (fun h => by simp at h) (fun h => by simp at h)
            · dsimp at hv; omega
          | jzZero =>
            simp only [JZDHideEq, mkCounterJZD_eq, jzdDec1_eq] at hv hsk ⊢
            rcases hpc with ⟨rfl, _⟩ | ⟨rfl, hdec | ⟨tgt, hpc⟩⟩
            · dsimp at hv; omega
            · dsimp at hv
              have hkc : k = c := by omega
              subst hkc
              have hcz : cfg.regs.getD k 0 = 0 := hq_val.symm
              have hnoop : cfg.regs.set k (cfg.regs.getD k 0 - 1) = cfg.regs := by
                rw [hcz, Nat.zero_sub]
                exact list_set_getD_eq (by rw [hlen]; exact hkN) hcz
              have hsetC : ((jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1).set k 0 =
                  (jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1 :=
                list_set_getD_eq (by rw [List.length_set, jzdStateVec_length]; omega)
                  (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                    jzdStateVec_getElem?_counter _ hkN, hcz]; rfl)
              rw [hsetC]
              let cfg' : CounterConfig :=
                ⟨cfg.pc + 1, cfg.regs.set k (cfg.regs.getD k 0 - 1)⟩
              have hst : stepCounter P.machine.instrs cfg = some cfg' := by
                simp [stepCounter_eq, hdec, cfg']
              have hreg' : cfg'.regs = cfg.regs := hnoop
              simpa [jzdActiveVec, hreg'] using
                JZDSimInv.atBus cfg cfg' 1 false none hr hlen hst
                  (fun _ hc => by cases hc) (fun h => by simp at h) (fun h => by simp at h)
                  (fun _ => ⟨rfl, rfl, Or.inl ⟨k, hdec⟩⟩) (fun h => by simp at h)
            · dsimp at hv
              have hkc : k = c := by omega
              subst hkc
              have hcz : cfg.regs.getD k 0 = 0 := hq_val.symm
              have hsetC : ((jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1).set k 0 =
                  (jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1 :=
                list_set_getD_eq (by rw [List.length_set, jzdStateVec_length]; omega)
                  (by rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                    jzdStateVec_getElem?_counter _ hkN, hcz]; rfl)
              rw [hsetC]
              exact JZDSimInv.atBus cfg ⟨tgt, cfg.regs⟩ 1 false none hr hlen
                (by rw [stepCounter_jz hpc, hcz]; rfl)
                (fun _ hc => by cases hc) (fun h => by simp at h) (fun h => by simp at h)
                (fun _ => ⟨rfl, rfl, Or.inr ⟨k, tgt, hpc, rfl⟩⟩) (fun h => by simp at h)
          | decNZ =>
            simp only [JZDHideEq, mkCounterJZD_eq, jzdNZ_eq] at hv hsk ⊢
            rcases hpc with ⟨rfl, _⟩ | ⟨rfl, hdec | ⟨tgt, hpc⟩⟩
            · dsimp at hv; omega
            · dsimp at hv
              have hkc : k = c := by omega
              subst hkc
              have hm1 : cfg.regs.getD k 0 - 1 = r := by rw [← hq_val]; simp
              have hst : stepCounter P.machine.instrs cfg =
                  some ⟨cfg.pc + 1, cfg.regs.set k r⟩ := by
                rw [stepCounter_dec hdec, hm1]
              rw [List.set_comm _ _ (by omega : N + 4 * cfg.pc ≠ k),
                jzdStateVec_set_counter _ hlen hkN]
              exact JZDSimInv.atBus cfg ⟨cfg.pc + 1, cfg.regs.set k r⟩ 2 false none hr hlen hst
                (fun _ hc => by cases hc) (fun h => by simp at h) (fun h => by simp at h)
                (fun h => by simp at h) (fun _ => ⟨rfl, Or.inl ⟨rfl, k, hdec⟩⟩)
            · dsimp at hv
              have hkc : k = c := by omega
              subst hkc
              have hcnz : cfg.regs.getD k 0 ≠ 0 := by omega
              have hst : stepCounter P.machine.instrs cfg = some ⟨cfg.pc + 1, cfg.regs⟩ := by
                rw [stepCounter_jz hpc]
                split_ifs with h0
                · exact absurd h0 hcnz
                · rfl
              have hm1 : cfg.regs.getD k 0 - 1 = r := by rw [← hq_val]; simp
              have hcnz_pos : cfg.regs.getD k 0 > 0 := by rw [← hq_val]; omega
              have hcomm : ((jzdStateVec N M cfg.regs).set (N + 4 * cfg.pc) 1).set k r =
                  ((jzdStateVec N M cfg.regs).set k (cfg.regs.getD k 0 - 1)).set
                    (N + 4 * cfg.pc) 1 := by
                rw [hm1, List.set_comm _ _ (by omega : N + 4 * cfg.pc ≠ k)]
              rw [hcomm]
              exact JZDSimInv.atBus cfg ⟨cfg.pc + 1, cfg.regs⟩ 2 false (some k) hr hlen hst
                (fun c' hc' => by cases hc'; exact ⟨hkN, hcnz_pos, tgt, hpc⟩)
                (fun h => by simp at h) (fun h => by simp at h) (fun h => by simp at h)
                (fun _ => ⟨rfl, Or.inr ⟨k, tgt, rfl, hpc⟩⟩)
      · -- `F_i`
        cases ha' with
        | trap =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_F_eq, jzdFIn_eq, jzdTrap_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv
            · omega
            · omega
            · omega
            · exact JZDSimInv.trap _
          | jzZero => exact JZDSimInv.trap _
          | decNZ => simp only [JZDHideEq, mkJZD_F_eq, jzdTrap_eq] at hv; omega
        | aboutToTrapF s' j hj hz =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_F_eq, jzdFIn_eq, jzdTrap_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => exact JZDSimInv.trap _
          | decNZ =>
            simp only [JZDHideEq, mkJZD_F_eq] at hv
            have hij : i = j := by omega
            subst hij; rw [hz] at hsk; cases hsk
        | aboutToTrapK =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_F_eq, jzdFIn_eq, jzdTrap_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_F_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_F_eq] at hv; omega
        | afterF =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_F_eq, jzdFIn_eq, jzdTrap_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_F_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_F_eq] at hv; omega
        | atBus =>
          rename_i bus _ _ _ _ _ _ _ _ _ _
          fin_cases bus <;> cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_F_eq, jzdFIn_eq, jzdDec0_eq, jzdDec1_eq, jzdNZ_eq,
              jzdTrap_eq] at hv; dsimp at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero =>
            simp only [JZDHideEq, mkJZD_F_eq, jzdDec0_eq, jzdDec1_eq,
              jzdNZ_eq] at hv; dsimp at hv; omega
          | decNZ =>
            simp only [JZDHideEq, mkJZD_F_eq, jzdDec0_eq, jzdDec1_eq,
              jzdNZ_eq] at hv; dsimp at hv; omega
        | atG2 cfg _ _ _ hst _ =>
          have := hpcLt_of_step hst
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_F_eq, jzdFIn_eq, jzdTrap_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_F_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_F_eq] at hv; omega
        | atH3 cfg _ isK _ _ _ hst _ _ _ =>
          have := hpcLt_of_step hst
          cases isK <;> cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_F_eq, jzdFIn_eq, jzdTrap_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_F_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_F_eq] at hv; omega
        | atK4 cfg _ isJZ _ _ hst _ _ =>
          have := hpcLt_of_step hst
          cases isJZ <;> cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_F_eq, jzdFIn_eq, jzdTrap_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_F_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_F_eq] at hv; omega
        | atRestoreC =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_F_eq, jzdFIn_eq, jzdTrap_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_F_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_F_eq] at hv; omega
        | atInstr cfg hr hlen =>
          have hq0 : q = 0 := by
            rw [jzdStateVec_getElem?_instr _ (by omega : 4 * i < 4 * M)] at hsk
            cases hsk; rfl
          subst hq0
          cases hG with
          | jzZero =>
            simp only [JZDHideEq, mkJZD_F_eq] at hv
            rcases jzdEntry_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
          | inc =>
            simp only [JZDHideEq, mkJZD_F_eq, jzdFIn_eq,
              jzdFOut_eq] at hv hsk ⊢
            rcases hins : P.machine.instrs[i]? with _ | ins
            · exact False.elim (Nat.not_le.2 hiM (List.getElem?_eq_none_iff.1 hins))
            · rw [hins] at hv
              cases ins with
              | halt => exact JZDSimInv.trap _
              | inc c =>
                dsimp at hv ⊢
                have hic : i = cfg.pc := by
                  rcases jzdEntry_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
                subst hic
                by_cases hcN : c < P.machine.numCounters
                · simp only [hcN, ↓reduceIte]
                  exact JZDSimInv.afterF cfg c false hcN hr hlen (Or.inl ⟨rfl, hins⟩)
                · have hnoop : cfg.regs.set c (cfg.regs.getD c 0 + 1) = cfg.regs := by
                    apply List.ext_getElem
                    · simp
                    · intro j hj1 hj2
                      rw [List.getElem_set_ne (by rw [hlen] at hj2; omega)]
                  have hst : stepCounter P.machine.instrs cfg = some ⟨cfg.pc + 1, cfg.regs⟩ := by
                    rw [stepCounter_eq, hins]; dsimp only; rw [hnoop]
                  simp only [hcN, ↓reduceIte]
                  exact JZDSimInv.atBus cfg ⟨cfg.pc + 1, cfg.regs⟩ 0 false none hr hlen hst
                    (fun _ hc => by cases hc) (fun _ _ => ⟨rfl, c, hins⟩)
                    (fun _ ht => by cases ht) (fun h => by simp at h) (fun h => by simp at h)
              | dec c =>
                dsimp at hv ⊢
                have hic : i = cfg.pc := by
                  rcases jzdEntry_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
                subst hic
                by_cases hcN : c < P.machine.numCounters
                · simp only [hcN, ↓reduceIte]
                  exact JZDSimInv.afterF cfg c true hcN hr hlen (Or.inr ⟨rfl, Or.inl hins⟩)
                · have hnoop : cfg.regs.set c (cfg.regs.getD c 0 - 1) = cfg.regs := by
                    apply List.ext_getElem
                    · simp
                    · intro j hj1 hj2
                      rw [List.getElem_set_ne (by rw [hlen] at hj2; omega)]
                  have hst : stepCounter P.machine.instrs cfg = some ⟨cfg.pc + 1, cfg.regs⟩ := by
                    rw [stepCounter_eq, hins]; dsimp only; rw [hnoop]
                  simp only [hcN, ↓reduceIte]
                  exact JZDSimInv.atBus cfg ⟨cfg.pc + 1, cfg.regs⟩ 1 false none hr hlen hst
                    (fun _ hc => by cases hc) (fun h => by simp at h) (fun h => by simp at h)
                    (fun _ => ⟨rfl, rfl, Or.inl ⟨c, hins⟩⟩) (fun h => by simp at h)
              | jz c tgt =>
                dsimp at hv ⊢
                have hic : i = cfg.pc := by
                  rcases jzdEntry_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
                subst hic
                by_cases hcN : c < P.machine.numCounters
                · simp only [hcN, ↓reduceIte]
                  exact JZDSimInv.afterF cfg c true hcN hr hlen
                    (Or.inr ⟨rfl, Or.inr ⟨tgt, hins⟩⟩)
                · have hcz : cfg.regs.getD c 0 = 0 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen]; omega)]
                    rfl
                  have hst : stepCounter P.machine.instrs cfg = some ⟨tgt, cfg.regs⟩ := by
                    rw [stepCounter_jz hins, hcz]; rfl
                  simp only [hcN, ↓reduceIte]
                  exact JZDSimInv.atBus cfg ⟨tgt, cfg.regs⟩ 1 false none hr hlen hst
                    (fun _ hc => by cases hc) (fun h => by simp at h) (fun h => by simp at h)
                    (fun _ => ⟨rfl, rfl, Or.inr ⟨c, tgt, hins, rfl⟩⟩) (fun h => by simp at h)
        | afterGate cfg cfg' tag pdec hr hlen hst hpdec ht0 ht1 ht2 =>
          have hpc_lt := hpcLt_of_step hst
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_F_eq, jzdFIn_eq, jzdTrap_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => exact JZDSimInv.trap _
          | decNZ =>
            simp only [JZDHideEq, mkJZD_F_eq, jzdFJZNZ_eq] at hv hsk ⊢
            have hic : i = cfg.pc := by omega
            subst hic
            rw [List.getElem?_set_ne (by omega),
              List.getElem?_set_self (by rw [jzdActiveVec_length]; omega)] at hsk
            cases hsk
            have hzero : (jzdActiveVec P.machine.numCounters P.machine.instrs.length
                cfg' pdec)[P.machine.numCounters + 4 * cfg.pc]? = some 0 :=
              jzdActiveVec_getElem?_instr cfg' pdec (fun c hc => (hpdec c hc).1) (by omega)
            rw [List.set_comm _ _ (by omega : N + 4 * cfg.pc + (tag.1 + 1) ≠ N + 4 * cfg.pc),
              list_set_restore1 _ 1 0 hzero]
            fin_cases tag
            · obtain ⟨rfl, c, hins⟩ := ht0 rfl
              have hpcc : cfg'.pc = cfg.pc + 1 := by
                simp only [stepCounter_inc hins, Option.some.injEq] at hst; subst hst; rfl
              simpa [hins, jzdActiveVec] using JZDSimInv.atG2 cfg cfg' hr hlen hst hpcc
            · obtain ⟨rfl, hdec | ⟨c, tgt, hins, hpctgt⟩⟩ := ht1 rfl
              · obtain ⟨c, hins⟩ := hdec
                simpa [hins] using JZDSimInv.atH3 cfg cfg' false none hr hlen hst
                  (fun _ hc => by cases hc) (fun _ => ⟨rfl, Or.inl ⟨c, hins⟩⟩)
                  (fun h => by cases h)
              · simpa [hins] using JZDSimInv.atH3 cfg cfg' false none hr hlen hst
                  (fun _ hc => by cases hc) (fun _ => ⟨rfl, Or.inr ⟨c, tgt, hins, hpctgt⟩⟩)
                  (fun h => by cases h)
            · rcases ht2 rfl with ⟨rfl, c, hins⟩ | ⟨c, tgt, rfl, hins⟩
              · simpa [hins] using JZDSimInv.atH3 cfg cfg' true none hr hlen hst
                  (fun _ hc => by cases hc) (fun h => by cases h)
                  (fun _ => Or.inl ⟨rfl, c, hins⟩)
              · simpa [hins] using JZDSimInv.atH3 cfg cfg' true (some c) hr hlen hst
                  hpdec (fun h => by cases h) (fun _ => Or.inr ⟨c, tgt, rfl, hins⟩)
      · -- `G_i`
        cases ha' with
        | trap =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_G_eq, jzdGIn_eq, jzdDec0_eq, jzdUnused_eq,
              jzdTrap_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_G_eq, jzdTrap_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_G_eq, jzdTrap_eq] at hv; omega
        | aboutToTrapF =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_G_eq, jzdGIn_eq, jzdDec0_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_G_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_G_eq] at hv; omega
        | aboutToTrapK =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_G_eq, jzdGIn_eq, jzdDec0_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_G_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_G_eq] at hv; omega
        | afterF =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_G_eq, jzdGIn_eq, jzdDec0_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_G_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_G_eq] at hv; omega
        | atRestoreC =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_G_eq, jzdGIn_eq, jzdDec0_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_G_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_G_eq] at hv; omega
        | afterGate cfg _ _ _ _ _ hst _ _ _ _ =>
          have := hpcLt_of_step hst
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_G_eq, jzdGIn_eq, jzdDec0_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_G_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_G_eq] at hv; omega
        | atH3 cfg _ isK _ _ _ hst _ _ _ =>
          have := hpcLt_of_step hst
          cases isK <;> cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_G_eq, jzdGIn_eq, jzdDec0_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_G_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_G_eq] at hv; omega
        | atK4 cfg _ isJZ _ _ hst _ _ =>
          have := hpcLt_of_step hst
          cases isJZ <;> cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_G_eq, jzdGIn_eq, jzdDec0_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_G_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_G_eq] at hv; omega
        | atInstr cfg _ _ =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_G_eq, jzdGIn_eq, jzdDec0_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;>
              · rcases jzdEntry_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
          | jzZero =>
            simp only [JZDHideEq, mkJZD_G_eq] at hv
            rcases jzdEntry_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
          | decNZ =>
            simp only [JZDHideEq, mkJZD_G_eq] at hv
            rcases jzdEntry_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
        | atBus cfg cfg' bus fromRestore pdec hr hlen hst hpdec hb0 hb0r _ _ =>
          fin_cases bus
          · cases hG with
            | jzZero => simp only [JZDHideEq, mkJZD_G_eq,
              jzdDec0_eq] at hv; dsimp at hv; omega
            | decNZ => simp only [JZDHideEq, mkJZD_G_eq, jzdDec0_eq] at hv; dsimp at hv; omega
            | inc =>
              simp only [JZDHideEq, mkJZD_G_eq, jzdGIn_eq, jzdGOut_eq, jzdDec0_eq, jzdUnused_eq,
                jzdTrap_eq] at hv hsk ⊢
              cases hdi : P.machine.instrs[i]?.getD .halt with
              | dec _ => simp [hdi] at hv
              | halt => simp [hdi] at hv
              | inc c =>
                by_cases hic : i = cfg.pc
                · subst hic
                  cases fromRestore with
                  | true =>
                    obtain ⟨_, _, _, _, hpc⟩ := hb0r rfl rfl
                    rw [hpc] at hdi; cases hdi
                  | false =>
                    obtain ⟨rfl, c', hpc⟩ := hb0 rfl rfl
                    rw [hpc] at hdi; cases hdi
                    dsimp [jzdActiveVec] at hsk
                    rw [List.getElem?_set_ne (by omega), Nat.add_assoc,
                      jzdStateVec_getElem?_instr _ (by omega)] at hsk
                    cases hsk
                    simpa [jzdActiveVec] using
                      JZDSimInv.afterGate cfg cfg' 0 none hr hlen hst (fun _ hc => by cases hc)
                        (fun _ => ⟨rfl, c, hpc⟩) (fun h => by cases h) (fun h => by cases h)
                · refine JZDSimInv.aboutToTrapF _ i hiM ?_
                  cases fromRestore <;> dsimp
                  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    refine jzdActiveVec_getElem?_instr cfg' pdec
                      (fun c' hc => (hpdec c' hc).1) ?_
                    omega
                  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    refine jzdActiveVec_getElem?_instr cfg' pdec
                      (fun c' hc => (hpdec c' hc).1) ?_
                    omega
              | jz c tgt =>
                by_cases hic : i = cfg.pc
                · subst hic
                  cases fromRestore with
                  | false =>
                    obtain ⟨_, c', hpc⟩ := hb0 rfl rfl
                    rw [hpc] at hdi; cases hdi
                  | true =>
                    obtain ⟨rfl, hpcc, c', tgt', hpc⟩ := hb0r rfl rfl
                    dsimp [jzdActiveVec] at hsk
                    rw [List.getElem?_set_ne (by omega), Nat.add_assoc,
                      jzdStateVec_getElem?_instr _ (by omega)] at hsk
                    cases hsk
                    dsimp [jzdActiveVec]
                    rw [List.set_comm _ _ (by omega : N + 4 * cfg.pc + 3 ≠ N + 4 * cfg.pc + 1)]
                    exact JZDSimInv.atK4 cfg cfg' true hr hlen hst (fun h => by cases h)
                      (fun _ => ⟨hpcc, c', tgt', hpc⟩)
                · refine JZDSimInv.aboutToTrapK _ i hiM ?_
                  cases fromRestore <;> dsimp
                  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                      Nat.add_assoc]
                    refine jzdActiveVec_getElem?_instr cfg' pdec
                      (fun c' hc => (hpdec c' hc).1) ?_
                    omega
                  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
                      Nat.add_assoc]
                    refine jzdActiveVec_getElem?_instr cfg' pdec
                      (fun c' hc => (hpdec c' hc).1) ?_
                    omega
          · cases hG with
            | inc =>
              simp only [JZDHideEq, mkJZD_G_eq, jzdGIn_eq, jzdDec0_eq, jzdDec1_eq,
                jzdUnused_eq] at hv; dsimp at hv
              cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
            | jzZero => simp only [JZDHideEq, mkJZD_G_eq,
              jzdDec1_eq] at hv; dsimp at hv; omega
            | decNZ => simp only [JZDHideEq, mkJZD_G_eq, jzdDec1_eq] at hv; dsimp at hv; omega
          · cases hG with
            | inc =>
              simp only [JZDHideEq, mkJZD_G_eq, jzdGIn_eq, jzdDec0_eq, jzdNZ_eq,
                jzdUnused_eq] at hv; dsimp at hv
              cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
            | jzZero => simp only [JZDHideEq, mkJZD_G_eq, jzdNZ_eq] at hv; dsimp at hv; omega
            | decNZ => simp only [JZDHideEq, mkJZD_G_eq, jzdNZ_eq] at hv; dsimp at hv; omega
        | atG2 cfg cfg' hr hlen hst hpcc =>
          have hpc_lt := hpcLt_of_step hst
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_G_eq, jzdGIn_eq, jzdDec0_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => exact JZDSimInv.trap _
          | decNZ =>
            simp only [JZDHideEq, mkJZD_G_eq] at hv hsk ⊢
            have hic : i = cfg.pc := by omega
            subst hic
            rw [List.getElem?_set_self (by rw [jzdStateVec_length]; omega)] at hsk
            cases hsk
            have hzero : (jzdStateVec P.machine.numCounters P.machine.instrs.length
                cfg'.regs)[P.machine.numCounters + 4 * cfg.pc + 1]? = some 0 := by
              rw [Nat.add_assoc]; exact jzdStateVec_getElem?_instr _ (by omega)
            rw [list_set_restore1 _ 1 0 hzero, ← hpcc]
            exact JZDSimInv.atInstr cfg' (Relation.ReflTransGen.tail hr hst)
              (hlen ▸ stepCounter_len_eq hst)
      · -- `H_i`
        cases ha' with
        | trap =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_H_eq, jzdHKIn_eq, jzdDec1_eq, jzdUnused_eq,
              jzdTrap_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_H_eq, jzdTrap_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_H_eq, jzdTrap_eq] at hv; omega
        | aboutToTrapF =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_H_eq, jzdHKIn_eq, jzdDec1_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_H_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_H_eq] at hv; omega
        | aboutToTrapK =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_H_eq, jzdHKIn_eq, jzdDec1_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_H_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_H_eq] at hv; omega
        | afterF =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_H_eq, jzdHKIn_eq, jzdDec1_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_H_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_H_eq] at hv; omega
        | atRestoreC =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_H_eq, jzdHKIn_eq, jzdDec1_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_H_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_H_eq] at hv; omega
        | afterGate cfg _ _ _ _ _ hst _ _ _ _ =>
          have := hpcLt_of_step hst
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_H_eq, jzdHKIn_eq, jzdDec1_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_H_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_H_eq] at hv; omega
        | atG2 cfg _ _ _ hst _ =>
          have := hpcLt_of_step hst
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_H_eq, jzdHKIn_eq, jzdDec1_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_H_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_H_eq] at hv; omega
        | atK4 cfg _ isJZ _ _ hst _ _ =>
          have := hpcLt_of_step hst
          cases isJZ <;> cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_H_eq, jzdHKIn_eq, jzdDec1_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_H_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_H_eq] at hv; omega
        | atInstr cfg _ _ =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_H_eq, jzdHKIn_eq, jzdDec1_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;>
              · rcases jzdEntry_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
          | jzZero =>
            simp only [JZDHideEq, mkJZD_H_eq] at hv
            rcases jzdEntry_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
          | decNZ =>
            simp only [JZDHideEq, mkJZD_H_eq] at hv
            rcases jzdEntry_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
        | atBus cfg cfg' bus fromRestore pdec hr hlen hst hpdec _ _ hb1 _ =>
          fin_cases bus
          · cases hG with
            | inc =>
              simp only [JZDHideEq, mkJZD_H_eq, jzdHKIn_eq, jzdDec0_eq, jzdDec1_eq,
                jzdUnused_eq] at hv; dsimp at hv
              cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
            | jzZero => simp only [JZDHideEq, mkJZD_H_eq,
              jzdDec0_eq] at hv; dsimp at hv; omega
            | decNZ => simp only [JZDHideEq, mkJZD_H_eq, jzdDec0_eq] at hv; dsimp at hv; omega
          · cases hG with
            | jzZero => simp only [JZDHideEq, mkJZD_H_eq,
              jzdDec1_eq] at hv; dsimp at hv; omega
            | decNZ => simp only [JZDHideEq, mkJZD_H_eq, jzdDec1_eq] at hv; dsimp at hv; omega
            | inc =>
              simp only [JZDHideEq, mkJZD_H_eq, jzdHKIn_eq, jzdDec1_eq,
                jzdUnused_eq] at hv hsk ⊢
              cases hdi : P.machine.instrs[i]?.getD .halt with
              | inc _ => simp [hdi] at hv
              | halt => simp [hdi] at hv
              | _ =>
                by_cases hic : i = cfg.pc
                · subst hic
                  obtain ⟨rfl, rfl, hdj⟩ := hb1 rfl
                  dsimp [jzdActiveVec] at hsk
                  rw [List.getElem?_set_ne (by omega), Nat.add_assoc,
                    jzdStateVec_getElem?_instr _ (by omega)] at hsk
                  cases hsk
                  simpa [jzdActiveVec] using
                    JZDSimInv.afterGate cfg cfg' 1 none hr hlen hst (fun _ hc => by cases hc)
                      (fun h => by cases h) (fun _ => ⟨rfl, hdj⟩) (fun h => by cases h)
                · refine JZDSimInv.aboutToTrapF _ i hiM ?_
                  cases fromRestore <;> dsimp
                  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    refine jzdActiveVec_getElem?_instr cfg' pdec
                      (fun c' hc => (hpdec c' hc).1) ?_
                    omega
                  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    refine jzdActiveVec_getElem?_instr cfg' pdec
                      (fun c' hc => (hpdec c' hc).1) ?_
                    omega
          · cases hG with
            | inc =>
              simp only [JZDHideEq, mkJZD_H_eq, jzdHKIn_eq, jzdNZ_eq, jzdDec1_eq,
                jzdUnused_eq] at hv; dsimp at hv
              cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
            | jzZero => simp only [JZDHideEq, mkJZD_H_eq, jzdNZ_eq] at hv; dsimp at hv; omega
            | decNZ => simp only [JZDHideEq, mkJZD_H_eq, jzdNZ_eq] at hv; dsimp at hv; omega
        | atH3 cfg cfg' isK pdec hr hlen hst hpdec hok0 hok1 =>
          have hpc_lt := hpcLt_of_step hst
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_H_eq, jzdHKIn_eq, jzdDec1_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero =>
            simp only [JZDHideEq, mkJZD_H_eq, jzdHJZZero_eq] at hv hsk ⊢
            have hic : i = cfg.pc := by omega
            subst hic
            cases isK with
            | false =>
              obtain ⟨rfl, _⟩ := hok0 rfl
              dsimp at hsk
              rw [List.getElem?_set_self (by rw [jzdActiveVec_length]; omega)] at hsk
              cases hsk
            | true =>
              rcases hok1 rfl with ⟨rfl, c, hdec⟩ | ⟨c, tgt, rfl, hpc⟩
              · rw [hdec]; dsimp [jzdActiveVec]
                have hzero : ((jzdStateVec P.machine.numCounters P.machine.instrs.length
                    cfg'.regs).set (P.machine.numCounters + 4 * cfg.pc + 3)
                      1)[P.machine.numCounters + 4 * cfg.pc + 2]? = some 0 := by
                  rw [List.getElem?_set_ne (by omega), Nat.add_assoc]
                  exact jzdStateVec_getElem?_instr _ (by omega)
                rw [list_set_getD_eq (by rw [List.length_set, jzdStateVec_length]; omega)
                  (by rw [List.getD_eq_getElem?_getD, hzero]; rfl)]
                exact JZDSimInv.atK4 cfg cfg' false hr hlen hst (fun _ => ⟨c, hdec⟩)
                  (fun h => by cases h)
              · obtain ⟨hcN, hcnz, _, _⟩ := hpdec c rfl
                rw [hpc]; dsimp; simp only [hcN, ↓reduceIte]
                have hzero : ((jzdActiveVec P.machine.numCounters P.machine.instrs.length cfg'
                    (some c)).set (P.machine.numCounters + 4 * cfg.pc + 3)
                      1)[P.machine.numCounters + 4 * cfg.pc + 2]? = some 0 := by
                  rw [List.getElem?_set_ne (by omega), Nat.add_assoc]
                  exact jzdActiveVec_getElem?_instr cfg' (some c)
                    (fun c' hc => by cases hc; exact hcN) (by omega)
                rw [list_set_getD_eq (by rw [List.length_set, jzdActiveVec_length]; omega)
                  (by rw [List.getD_eq_getElem?_getD, hzero]; rfl)]
                exact JZDSimInv.atRestoreC cfg cfg' c tgt hcN hr hlen hst hpc hcnz
          | decNZ =>
            simp only [JZDHideEq, mkJZD_H_eq, jzdHJZNZ_eq] at hv hsk ⊢
            have hic : i = cfg.pc := by omega
            subst hic
            cases isK with
            | true =>
              dsimp at hsk
              rw [List.getElem?_set_ne (by omega), Nat.add_assoc,
                jzdActiveVec_getElem?_instr cfg' pdec (fun c hc => (hpdec c hc).1) (by omega)]
                at hsk
              cases hsk
            | false =>
              obtain ⟨rfl, ⟨c, hdec⟩ | ⟨c, tgt, hjz, hpctgt⟩⟩ := hok0 rfl
              · dsimp [jzdActiveVec] at hsk ⊢
                rw [List.getElem?_set_self (by rw [jzdStateVec_length]; omega)] at hsk
                cases hsk
                rw [hdec]; dsimp
                have hpcc : cfg'.pc = cfg.pc + 1 := by
                  simp only [stepCounter_dec hdec, Option.some.injEq] at hst; subst hst; rfl
                have hzero : (jzdStateVec P.machine.numCounters P.machine.instrs.length
                    cfg'.regs)[P.machine.numCounters + 4 * cfg.pc + 2]? = some 0 := by
                  rw [Nat.add_assoc]; exact jzdStateVec_getElem?_instr _ (by omega)
                rw [list_set_restore1 _ 1 0 hzero, ← hpcc]
                exact JZDSimInv.atInstr cfg' (Relation.ReflTransGen.tail hr hst)
                  (hlen ▸ stepCounter_len_eq hst)
              · dsimp [jzdActiveVec] at hsk ⊢
                rw [List.getElem?_set_self (by rw [jzdStateVec_length]; omega)] at hsk
                cases hsk
                rw [hjz]; dsimp
                have hzero : (jzdStateVec P.machine.numCounters P.machine.instrs.length
                    cfg'.regs)[P.machine.numCounters + 4 * cfg.pc + 2]? = some 0 := by
                  rw [Nat.add_assoc]; exact jzdStateVec_getElem?_instr _ (by omega)
                rw [list_set_restore1 _ 1 0 hzero, ← hpctgt]
                exact JZDSimInv.atInstr cfg' (Relation.ReflTransGen.tail hr hst)
                  (hlen ▸ stepCounter_len_eq hst)
      · -- `K_i`
        cases ha' with
        | trap =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_K_eq, jzdHKIn_eq, jzdNZ_eq, jzdUnused_eq,
              jzdTrap_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_K_eq, jzdTrap_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_K_eq, jzdTrap_eq] at hv; omega
        | aboutToTrapF =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_K_eq, jzdHKIn_eq, jzdNZ_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_K_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_K_eq] at hv; omega
        | aboutToTrapK s' j hj hz =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_K_eq, jzdHKIn_eq, jzdNZ_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => exact JZDSimInv.trap _
          | decNZ =>
            simp only [JZDHideEq, mkJZD_K_eq] at hv
            have hij : i = j := by omega
            subst hij; rw [hz] at hsk; cases hsk
        | afterF =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_K_eq, jzdHKIn_eq, jzdNZ_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_K_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_K_eq] at hv; omega
        | atRestoreC =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_K_eq, jzdHKIn_eq, jzdNZ_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_K_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_K_eq] at hv; omega
        | afterGate cfg _ _ _ _ _ hst _ _ _ _ =>
          have := hpcLt_of_step hst
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_K_eq, jzdHKIn_eq, jzdNZ_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_K_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_K_eq] at hv; omega
        | atG2 cfg _ _ _ hst _ =>
          have := hpcLt_of_step hst
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_K_eq, jzdHKIn_eq, jzdNZ_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_K_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_K_eq] at hv; omega
        | atH3 cfg _ isK _ _ _ hst _ _ _ =>
          have := hpcLt_of_step hst
          cases isK <;> cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_K_eq, jzdHKIn_eq, jzdNZ_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => simp only [JZDHideEq, mkJZD_K_eq] at hv; omega
          | decNZ => simp only [JZDHideEq, mkJZD_K_eq] at hv; omega
        | atInstr cfg _ _ =>
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_K_eq, jzdHKIn_eq, jzdNZ_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;>
              · rcases jzdEntry_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
          | jzZero =>
            simp only [JZDHideEq, mkJZD_K_eq] at hv
            rcases jzdEntry_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
          | decNZ =>
            simp only [JZDHideEq, mkJZD_K_eq] at hv
            rcases jzdEntry_cases hv with ⟨_, hv0⟩ | ⟨_, hv1⟩ | ⟨_, hvpc⟩ <;> omega
        | atBus cfg cfg' bus fromRestore pdec hr hlen hst hpdec _ _ _ hb2 =>
          fin_cases bus
          · cases hG with
            | inc =>
              simp only [JZDHideEq, mkJZD_K_eq, jzdHKIn_eq, jzdDec0_eq, jzdNZ_eq,
                jzdUnused_eq] at hv; dsimp at hv
              cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
            | jzZero => simp only [JZDHideEq, mkJZD_K_eq,
              jzdDec0_eq] at hv; dsimp at hv; omega
            | decNZ => simp only [JZDHideEq, mkJZD_K_eq, jzdDec0_eq] at hv; dsimp at hv; omega
          · cases hG with
            | inc =>
              simp only [JZDHideEq, mkJZD_K_eq, jzdHKIn_eq, jzdDec1_eq, jzdNZ_eq,
                jzdUnused_eq] at hv; dsimp at hv
              cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
            | jzZero => simp only [JZDHideEq, mkJZD_K_eq,
              jzdDec1_eq] at hv; dsimp at hv; omega
            | decNZ => simp only [JZDHideEq, mkJZD_K_eq, jzdDec1_eq] at hv; dsimp at hv; omega
          · cases hG with
            | jzZero => simp only [JZDHideEq, mkJZD_K_eq, jzdNZ_eq] at hv; dsimp at hv; omega
            | decNZ => simp only [JZDHideEq, mkJZD_K_eq, jzdNZ_eq] at hv; dsimp at hv; omega
            | inc =>
              simp only [JZDHideEq, mkJZD_K_eq, jzdHKIn_eq, jzdNZ_eq,
                jzdUnused_eq] at hv hsk ⊢
              cases hdi : P.machine.instrs[i]?.getD .halt with
              | inc _ => simp [hdi] at hv
              | halt => simp [hdi] at hv
              | _ =>
                by_cases hic : i = cfg.pc
                · subst hic
                  obtain ⟨rfl, hbr⟩ := hb2 rfl
                  dsimp at hsk ⊢
                  rw [List.getElem?_set_ne (by omega), Nat.add_assoc,
                    jzdActiveVec_getElem?_instr cfg' pdec
                      (fun c' hc => (hpdec c' hc).1) (by omega)] at hsk
                  cases hsk
                  simpa using JZDSimInv.afterGate cfg cfg' 2 pdec hr hlen hst hpdec
                    (fun h => by cases h) (fun h => by cases h) (fun _ => hbr)
                · refine JZDSimInv.aboutToTrapF _ i hiM ?_
                  cases fromRestore <;> dsimp
                  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    refine jzdActiveVec_getElem?_instr cfg' pdec
                      (fun c' hc => (hpdec c' hc).1) ?_
                    omega
                  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
                    refine jzdActiveVec_getElem?_instr cfg' pdec
                      (fun c' hc => (hpdec c' hc).1) ?_
                    omega
        | atK4 cfg cfg' isJZ hr hlen hst hok0 hok1 =>
          have hpc_lt := hpcLt_of_step hst
          cases hG with
          | inc =>
            simp only [JZDHideEq, mkJZD_K_eq, jzdHKIn_eq, jzdNZ_eq,
              jzdUnused_eq] at hv
            cases hdi : P.machine.instrs[i]?.getD .halt <;> simp only [hdi] at hv <;> omega
          | jzZero => exact JZDSimInv.trap _
          | decNZ =>
            simp only [JZDHideEq, mkJZD_K_eq, jzdKJZNZ_eq] at hv hsk ⊢
            have hic : i = cfg.pc := by omega
            subst hic
            cases isJZ with
            | false =>
              obtain ⟨c, hdec⟩ := hok0 rfl
              dsimp at hsk
              rw [List.getElem?_set_self (by rw [jzdStateVec_length]; omega)] at hsk
              cases hsk
              rw [hdec]; dsimp
              have hpcc : cfg'.pc = cfg.pc + 1 := by
                simp only [stepCounter_dec hdec, Option.some.injEq] at hst; subst hst; rfl
              have hzero : (jzdStateVec P.machine.numCounters P.machine.instrs.length
                  cfg'.regs)[P.machine.numCounters + 4 * cfg.pc + 3]? = some 0 := by
                rw [Nat.add_assoc]; exact jzdStateVec_getElem?_instr _ (by omega)
              rw [list_set_restore1 _ 1 0 hzero, ← hpcc]
              exact JZDSimInv.atInstr cfg' (Relation.ReflTransGen.tail hr hst)
                (hlen ▸ stepCounter_len_eq hst)
            | true =>
              obtain ⟨hpcc, c, tgt, hpc⟩ := hok1 rfl
              dsimp at hsk
              rw [List.getElem?_set_self
                  (by rw [List.length_set, jzdStateVec_length]; omega)] at hsk
              cases hsk
              rw [hpc]; dsimp
              have hzero : ((jzdStateVec P.machine.numCounters P.machine.instrs.length
                  cfg'.regs).set (P.machine.numCounters + 4 * cfg.pc + 1)
                    1)[P.machine.numCounters + 4 * cfg.pc + 3]? = some 0 := by
                rw [List.getElem?_set_ne (by omega), Nat.add_assoc]
                exact jzdStateVec_getElem?_instr _ (by omega)
              rw [list_set_restore1 _ 1 0 hzero]
              exact JZDSimInv.atG2 cfg cfg' hr hlen hst hpcc
  have hfinInv : JZDSimInv P ⟨sfin, jzdGoal⟩ := by
    suffices h : ∀ cfg : SysConfig ℕ,
        SysReaches incJZDec prob.system (prob.system.initConfig prob.start) cfg →
          JZDSimInv P cfg from
      h ⟨sfin, jzdGoal⟩ hreach
    intro cfg hrc
    induction hrc with
    | refl => exact hinitInv
    | @tail a b _ hab ih => exact hstep_pres a b ih hab
  obtain ⟨v, hv, hinv⟩ : ∃ v, JZDHideEq v jzdGoal ∧ JZDSimInv P ⟨sfin, v⟩ := ⟨_, rfl, hfinInv⟩
  simp only [JZDHideEq, jzdGoal_eq] at hv
  cases hinv with
  | atInstr cfg hr _ =>
    rcases jzdEntry_cases hv with ⟨hh, _⟩ | ⟨_, h1⟩ | ⟨_, hpc⟩
    · exact ⟨cfg, hr, hh⟩
    · simp at h1
    · omega
  | trap => contradiction
  | aboutToTrapF => omega
  | aboutToTrapK => omega
  | afterF => omega
  | afterGate => omega
  | atG2 => omega
  | atH3 => omega
  | atK4 => omega
  | atRestoreC => omega
  | atBus =>
    rename_i bus _ _ _ _ _ _ _ _ _ _
    fin_cases bus <;> contradiction

private theorem primrec_jzdEntry : Primrec₂ jzdEntry := by
  have hget : Primrec fun p : List CounterInstr × ℕ => p.1[p.2]? :=
    Primrec.list_getElem?.comp Primrec.fst Primrec.snd
  have hf : Primrec₂ fun (p : List CounterInstr × ℕ) (ins : CounterInstr) =>
      match ins with
      | .halt => jzdGoal
      | _ => 10 + 10 * p.2 := by
    have hbase : Primrec fun x : (List CounterInstr × ℕ) × CounterInstr => 10 + 10 * x.1.2 :=
      Primrec.nat_add.comp (Primrec.const 10)
        (Primrec.nat_mul.comp (Primrec.const 10) (Primrec.snd.comp Primrec.fst))
    have h1 : Primrec₂ fun (x : (List CounterInstr × ℕ) × CounterInstr) (_ : ℕ) =>
        10 + 10 * x.1.2 := (hbase.comp Primrec.fst).to₂
    have h2 : Primrec₂ fun (x : (List CounterInstr × ℕ) × CounterInstr) (_ : ℕ × ℕ) =>
        10 + 10 * x.1.2 := (hbase.comp Primrec.fst).to₂
    have hmatch : Primrec fun x : (List CounterInstr × ℕ) × CounterInstr =>
        match x.2 with
        | .inc _ => 10 + 10 * x.1.2
        | .dec _ => 10 + 10 * x.1.2
        | .jz _ _ => 10 + 10 * x.1.2
        | .halt => jzdGoal :=
      primrec_counterInstrCases Prod.snd
        (fun (x : (List CounterInstr × ℕ) × CounterInstr) (_ : ℕ) => 10 + 10 * x.1.2)
        (fun (x : (List CounterInstr × ℕ) × CounterInstr) (_ : ℕ) => 10 + 10 * x.1.2)
        (fun (x : (List CounterInstr × ℕ) × CounterInstr) (_ : ℕ × ℕ) => 10 + 10 * x.1.2)
        (fun _ => jzdGoal) Primrec.snd h1 h1 h2 (Primrec.const jzdGoal)
    exact hmatch.to₂.of_eq fun p ins => by cases ins <;> rfl
  refine (Primrec.option_casesOn hget (Primrec.const jzdTrap) hf).to₂.of_eq fun instrs pc => ?_
  rw [jzdEntry_eq]
  cases instrs[pc]? with
  | none => rfl
  | some ins => cases ins <;> rfl

private theorem primrec_compileCounterToIncJZDec : Primrec compileCounterToIncJZDec := by
  have hm : Primrec CounterProblem.machine :=
    Primrec.fst.comp (Primrec.of_equiv (e := counterProblemEquiv))
  have hinit : Primrec CounterProblem.init :=
    Primrec.snd.comp (Primrec.of_equiv (e := counterProblemEquiv))
  have hinstrs : Primrec fun P : CounterProblem => P.machine.instrs :=
    Primrec.fst.comp ((Primrec.of_equiv (e := counterMachineEquiv)).comp hm)
  have hN : Primrec fun P : CounterProblem => P.machine.numCounters :=
    Primrec.snd.comp ((Primrec.of_equiv (e := counterMachineEquiv)).comp hm)
  have hM : Primrec fun P : CounterProblem => P.machine.instrs.length :=
    Primrec.list_length.comp hinstrs
  have hmkC : Primrec fun x : ℕ × ℕ × ℕ => mkCounterJZD x.1 x.2.1 x.2.2 := by
    have hbase : Primrec fun x : ℕ × ℕ × ℕ => 10 + 10 * x.1 + 2 * x.2.2 :=
      Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 10)
          (Primrec.nat_mul.comp (Primrec.const 10) Primrec.fst))
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
    have hfn : Primrec fun x : ℕ × ℕ × ℕ =>
        (fun i : Fin 5 => (mkCounterJZD x.1 x.2.1 x.2.2).port (incJZDecLocEquiv.symm i)) := by
      refine primrec_fin_fun _ fun j => ?_
      fin_cases j <;> simp only [incJZDecLocEquiv_symm_apply, mkCounterJZD_eq]
      · exact hbase
      · exact Primrec.const jzdDec0
      · exact Primrec.succ.comp hbase
      · exact Primrec.const jzdDec1
      · exact Primrec.const jzdNZ
    exact ((Primrec.of_equiv_symm (e := gadgetInstEquiv incJZDecLocEquiv)).comp
      (Primrec.pair (Primrec.fst.comp Primrec.snd) hfn)).of_eq fun x => by
        rw [gadgetInstEquiv_symm_apply]; ext1; { rfl }; funext loc; simp [mkCounterJZD_eq]
  have hcGads : Primrec fun P : CounterProblem =>
      (List.range P.machine.numCounters).map fun c =>
        mkCounterJZD P.machine.instrs.length (P.init.getD c 0) c := by
    refine Primrec.list_map (Primrec.list_range.comp hN) ?_
    have hval : Primrec fun p : CounterProblem × ℕ => p.1.init.getD p.2 0 :=
      (Primrec.list_getD 0).comp (hinit.comp Primrec.fst) Primrec.snd
    exact (hmkC.comp (Primrec.pair (hM.comp Primrec.fst) (Primrec.pair hval Primrec.snd))).to₂
  let T := List CounterInstr × ℕ × ℕ × CounterInstr
  have hBaseI : Primrec fun x : T => 10 + 10 * x.2.2.1 :=
    Primrec.nat_add.comp (Primrec.const 10)
      (Primrec.nat_mul.comp (Primrec.const 10) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hNextI : Primrec fun x : T => jzdEntry x.1 (x.2.2.1 + 1) :=
    primrec_jzdEntry.comp Primrec.fst
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hFOut : Primrec fun x : T => jzdFOut x.2.1 x.1.length x.2.2.2 := by
    have hpInc : Primrec₂ fun (x : T) (c : ℕ) =>
        if c < x.2.1 then 10 + 10 * x.1.length + 2 * c else jzdDec0 :=
      (Primrec.ite
        (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.const 10)
            (Primrec.nat_mul.comp (Primrec.const 10)
              (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd))
        (Primrec.const jzdDec0)).to₂
    have hpDJ : Primrec₂ fun (x : T) (c : ℕ) =>
        if c < x.2.1 then 10 + 10 * x.1.length + 2 * c + 1 else jzdDec1 :=
      (Primrec.ite
        (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.succ.comp (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.const 10)
            (Primrec.nat_mul.comp (Primrec.const 10)
              (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)))
        (Primrec.const jzdDec1)).to₂
    have hpJZ : Primrec₂ fun (x : T) (ct : ℕ × ℕ) =>
        if ct.1 < x.2.1 then 10 + 10 * x.1.length + 2 * ct.1 + 1 else jzdDec1 :=
      (hpDJ.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).to₂
    refine (primrec_counterInstrCases (fun x : T => x.2.2.2)
      (fun (x : T) c => if c < x.2.1 then 10 + 10 * x.1.length + 2 * c else jzdDec0)
      (fun (x : T) c => if c < x.2.1 then 10 + 10 * x.1.length + 2 * c + 1 else jzdDec1)
      (fun (x : T) ct => if ct.1 < x.2.1 then 10 + 10 * x.1.length + 2 * ct.1 + 1 else jzdDec1)
      (fun _ => jzdTrap)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) hpInc hpDJ hpJZ
      (Primrec.const jzdTrap)).of_eq fun x => by cases x.2.2.2 <;> rfl
  have hmkBlock : Primrec fun x : T => mkInstrBlockJZD x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    have hConstNat : ∀ (k : ℕ) (h1 h2 h3 h4 : T → ℕ),
        Primrec (fun x : T => h1 x) → Primrec (fun x : T => h2 x) →
        Primrec (fun x : T => h3 x) → Primrec (fun x : T => h4 x) →
        Primrec fun x : T => match x.2.2.2 with
          | .inc _ => h1 x | .dec _ => h2 x | .jz _ _ => h3 x | .halt => h4 x := by
      intro _ h1 h2 h3 h4 p1 p2 p3 p4
      exact (primrec_counterInstrCases (fun x : T => x.2.2.2)
        (fun x _ => h1 x) (fun x _ => h2 x) (fun x _ => h3 x) h4
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (p1.comp Primrec.fst).to₂ (p2.comp Primrec.fst).to₂ (p3.comp Primrec.fst).to₂ p4).of_eq
          fun x => by cases x.2.2.2 <;> rfl
    have hF : Primrec fun x : T => mkJZD_F x.2.1 x.1.length x.2.2.1 x.2.2.2 := by
      have hf1 := hConstNat 0 (fun x => 10 + 10 * x.2.2.1) (fun x => 10 + 10 * x.2.2.1)
        (fun x => 10 + 10 * x.2.2.1) (fun _ => jzdTrap) hBaseI hBaseI hBaseI (Primrec.const jzdTrap)
      have hf4 := hConstNat 0 (fun x => 10 + 10 * x.2.2.1 + 2) (fun x => 10 + 10 * x.2.2.1 + 3)
        (fun x => 10 + 10 * x.2.2.1 + 3) (fun _ => jzdTrap)
        (Primrec.nat_add.comp hBaseI (Primrec.const 2))
        (Primrec.nat_add.comp hBaseI (Primrec.const 3))
        (Primrec.nat_add.comp hBaseI (Primrec.const 3)) (Primrec.const jzdTrap)
      have hfn : Primrec fun x : T =>
          (fun j : Fin 5 => (mkJZD_F x.2.1 x.1.length x.2.2.1 x.2.2.2).port
            (incJZDecLocEquiv.symm j)) := by
        refine primrec_fin_fun _ fun j => ?_
        fin_cases j <;> simp only [incJZDecLocEquiv_symm_apply, mkJZD_F_eq]
        · exact hf1.of_eq fun x => by cases x.2.2.2 <;> rfl
        · exact hFOut
        · exact Primrec.succ.comp hBaseI
        · exact Primrec.const jzdTrap
        · exact hf4.of_eq fun x => by cases x.2.2.2 <;> rfl
      exact ((Primrec.of_equiv_symm (e := gadgetInstEquiv incJZDecLocEquiv)).comp
        (Primrec.pair (Primrec.const 0) hfn)).of_eq fun x => by
          rw [gadgetInstEquiv_symm_apply]; ext1; { rfl }; funext loc; simp [mkJZD_F_eq]
    have hG : Primrec fun x : T => mkJZD_G x.1 x.2.2.1 x.2.2.2 := by
      have hg0 := hConstNat 0 (fun _ => jzdDec0) (fun _ => jzdUnused)
        (fun _ => jzdDec0) (fun _ => jzdUnused)
        (Primrec.const jzdDec0) (Primrec.const jzdUnused)
        (Primrec.const jzdDec0) (Primrec.const jzdUnused)
      have hg1 := hConstNat 0 (fun x => 10 + 10 * x.2.2.1 + 1) (fun _ => jzdTrap)
        (fun x => 10 + 10 * x.2.2.1 + 4) (fun _ => jzdTrap)
        (Primrec.succ.comp hBaseI) (Primrec.const jzdTrap)
        (Primrec.nat_add.comp hBaseI (Primrec.const 4)) (Primrec.const jzdTrap)
      have hfn : Primrec fun x : T =>
          (fun j : Fin 5 => (mkJZD_G x.1 x.2.2.1 x.2.2.2).port (incJZDecLocEquiv.symm j)) := by
        refine primrec_fin_fun _ fun j => ?_
        fin_cases j <;> simp only [incJZDecLocEquiv_symm_apply, mkJZD_G_eq]
        · exact hg0.of_eq fun x => by cases x.2.2.2 <;> rfl
        · exact hg1.of_eq fun x => by cases x.2.2.2 <;> rfl
        · exact Primrec.nat_add.comp hBaseI (Primrec.const 2)
        · exact Primrec.const jzdTrap
        · exact hNextI
      exact ((Primrec.of_equiv_symm (e := gadgetInstEquiv incJZDecLocEquiv)).comp
        (Primrec.pair (Primrec.const 0) hfn)).of_eq fun x => by
          rw [gadgetInstEquiv_symm_apply]; ext1; { rfl }; funext loc; simp [mkJZD_G_eq]
    have hH : Primrec fun x : T => mkJZD_H x.1 x.2.1 x.2.2.1 x.2.2.2 := by
      have hh0 := hConstNat 0 (fun _ => jzdUnused) (fun _ => jzdDec1)
        (fun _ => jzdDec1) (fun _ => jzdUnused)
        (Primrec.const jzdUnused) (Primrec.const jzdDec1)
        (Primrec.const jzdDec1) (Primrec.const jzdUnused)
      have hh3 : Primrec fun x : T => jzdHJZZero x.2.1 x.1.length x.2.2.1 x.2.2.2 := by
        have hlt : PrimrecPred fun p : T × (ℕ × ℕ) => p.2.1 < p.1.2.1 :=
          Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        have hjz : Primrec₂ fun (x : T) (ct : ℕ × ℕ) =>
            if ct.1 < x.2.1 then 10 + 10 * x.1.length + 2 * ct.1 else jzdTrap :=
          (Primrec.ite hlt (Primrec.nat_add.comp
            (Primrec.nat_add.comp (Primrec.const 10)
              (Primrec.nat_mul.comp (Primrec.const 10)
                (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))))
            (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd)))
            (Primrec.const jzdTrap)).to₂
        have hd : Primrec₂ fun (x : T) (_ : ℕ) => 10 + 10 * x.2.2.1 + 4 :=
          ((Primrec.nat_add.comp hBaseI (Primrec.const 4)).comp Primrec.fst).to₂
        exact (primrec_counterInstrCases (fun x : T => x.2.2.2)
          (fun _ _ => jzdTrap) (fun (x : T) _ => 10 + 10 * x.2.2.1 + 4)
          (fun (x : T) ct => if ct.1 < x.2.1 then 10 + 10 * x.1.length + 2 * ct.1 else jzdTrap)
          (fun _ => jzdTrap) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.const jzdTrap).to₂ hd hjz (Primrec.const jzdTrap)).of_eq fun x => by
            cases x.2.2.2 <;> rfl
      have hh4 : Primrec fun x : T => jzdHJZNZ x.1 x.2.2.1 x.2.2.2 := by
        have hjz : Primrec₂ fun (x : T) (ct : ℕ × ℕ) => jzdEntry x.1 ct.2 :=
          (primrec_jzdEntry.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.snd.comp Primrec.snd)).to₂
        exact (primrec_counterInstrCases (fun x : T => x.2.2.2)
          (fun _ _ => jzdTrap) (fun x _ => jzdEntry x.1 (x.2.2.1 + 1))
          (fun x ct => jzdEntry x.1 ct.2) (fun _ => jzdTrap)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.const jzdTrap).to₂ (hNextI.comp Primrec.fst).to₂ hjz
          (Primrec.const jzdTrap)).of_eq fun x => by cases x.2.2.2 <;> rfl
      have hfn : Primrec fun x : T =>
          (fun j : Fin 5 => (mkJZD_H x.1 x.2.1 x.2.2.1 x.2.2.2).port
            (incJZDecLocEquiv.symm j)) := by
        refine primrec_fin_fun _ fun j => ?_
        fin_cases j <;> simp only [incJZDecLocEquiv_symm_apply, mkJZD_H_eq]
        · exact hh0.of_eq fun x => by cases x.2.2.2 <;> rfl
        · exact Primrec.succ.comp hBaseI
        · exact Primrec.nat_add.comp hBaseI (Primrec.const 3)
        · exact hh3
        · exact hh4
      exact ((Primrec.of_equiv_symm (e := gadgetInstEquiv incJZDecLocEquiv)).comp
        (Primrec.pair (Primrec.const 0) hfn)).of_eq fun x => by
          rw [gadgetInstEquiv_symm_apply]; ext1; { rfl }; funext loc; simp [mkJZD_H_eq]
    have hK : Primrec fun x : T => mkJZD_K x.1 x.2.2.1 x.2.2.2 := by
      have hk0 := hConstNat 0 (fun _ => jzdUnused) (fun _ => jzdNZ)
        (fun _ => jzdNZ) (fun _ => jzdUnused)
        (Primrec.const jzdUnused) (Primrec.const jzdNZ)
        (Primrec.const jzdNZ) (Primrec.const jzdUnused)
      have hk4 := hConstNat 0 (fun _ => jzdTrap) (fun x => jzdEntry x.1 (x.2.2.1 + 1))
        (fun x => 10 + 10 * x.2.2.1 + 2) (fun _ => jzdTrap)
        (Primrec.const jzdTrap) hNextI (Primrec.nat_add.comp hBaseI (Primrec.const 2))
        (Primrec.const jzdTrap)
      have hfn : Primrec fun x : T =>
          (fun j : Fin 5 => (mkJZD_K x.1 x.2.2.1 x.2.2.2).port (incJZDecLocEquiv.symm j)) := by
        refine primrec_fin_fun _ fun j => ?_
        fin_cases j <;> simp only [incJZDecLocEquiv_symm_apply, mkJZD_K_eq]
        · exact hk0.of_eq fun x => by cases x.2.2.2 <;> rfl
        · exact Primrec.succ.comp hBaseI
        · exact Primrec.nat_add.comp hBaseI (Primrec.const 4)
        · exact Primrec.const jzdTrap
        · exact hk4.of_eq fun x => by cases x.2.2.2 <;> rfl
      exact ((Primrec.of_equiv_symm (e := gadgetInstEquiv incJZDecLocEquiv)).comp
        (Primrec.pair (Primrec.const 0) hfn)).of_eq fun x => by
          rw [gadgetInstEquiv_symm_apply]; ext1; { rfl }; funext loc; simp [mkJZD_K_eq]
    exact (Primrec.list_cons.comp hF (Primrec.list_cons.comp hG
      (Primrec.list_cons.comp hH (Primrec.list_cons.comp hK (Primrec.const []))))).of_eq
        fun _ => rfl
  have hiGads : Primrec fun P : CounterProblem =>
      ((List.range P.machine.instrs.length).map fun i =>
        mkInstrBlockJZD P.machine.instrs P.machine.numCounters i
          (P.machine.instrs[i]?.getD .halt)).flatten := by
    have hflatMap : Primrec fun P : CounterProblem =>
        (List.range P.machine.instrs.length).flatMap fun i =>
          mkInstrBlockJZD P.machine.instrs P.machine.numCounters i
            (P.machine.instrs[i]?.getD .halt) := by
      refine Primrec.list_flatMap (Primrec.list_range.comp hM) ?_
      have hget : Primrec fun p : CounterProblem × ℕ =>
          (p.1.machine.instrs[p.2]?).getD CounterInstr.halt :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (hinstrs.comp Primrec.fst) Primrec.snd)
          (Primrec.const CounterInstr.halt)
      exact (hmkBlock.comp (Primrec.pair (hinstrs.comp Primrec.fst)
        (Primrec.pair (hN.comp Primrec.fst) (Primrec.pair Primrec.snd hget)))).to₂
    exact hflatMap.of_eq fun P => by rw [List.flatten_eq_flatMap, List.flatMap_map]; rfl
  have hsys : Primrec fun P : CounterProblem => (compileCounterToIncJZDec P).system :=
    ((Primrec.of_equiv_symm (e := (systemEquiv :
        System ℕ IncJZDecLoc ≃ List (GadgetInst ℕ IncJZDecLoc) × List (ℕ × ℕ)))).comp
      (Primrec.pair (Primrec.list_append.comp hcGads hiGads) (Primrec.const []))).of_eq
        fun _ => rfl
  have hstart : Primrec fun P : CounterProblem => jzdEntry P.machine.instrs 0 :=
    primrec_jzdEntry.comp hinstrs (Primrec.const 0)
  exact ((Primrec.of_equiv_symm (e := (reachProblemEquiv :
      ReachProblem ℕ IncJZDecLoc ≃ System ℕ IncJZDecLoc × ℕ × ℕ))).comp
    (Primrec.pair hsys (Primrec.pair hstart (Primrec.const jzdGoal)))).of_eq fun _ => rfl

/-- Counter-machine halting many-one reduces to `Inc-JZDec` reachability (`REHard`). -/
theorem incJZDecReach_reHard : REHard (GadgetReach incJZDec) := by
  have hred : CounterHalts ≤₀ GadgetReach incJZDec :=
    ⟨compileCounterToIncJZDec, primrec_compileCounterToIncJZDec.to_comp, fun P =>
      ⟨compileCounterToIncJZDec_complete P, compileCounterToIncJZDec_sound P⟩⟩
  intro β _ q hq
  exact (counterHalts_reHard q hq).trans hred

/-- **Theorem 2.2 (`arXiv:2405.10546`)**: Reachability with `Inc-JZDec` counter gadgets is
RE-complete. -/
theorem incJZDecReach_reComplete : REComplete (GadgetReach incJZDec) :=
  ⟨incJZDecReach_rePred, incJZDecReach_reHard⟩

end IncJZDecSoundness

end Papers.arxiv_2405_10546
