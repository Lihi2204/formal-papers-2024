module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Hao Chen, Chun-I Fan, Yi-Fan Tseng,
   "CCA-Secure Key-Aggregate Proxy Re-Encryption for Secure Cloud Storage", arXiv:2410.08120,
   https://arxiv.org/abs/2410.08120. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_08120/README.md.
-/

public import Papers.arxiv_2410_08120.CCARefutation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform

/-!
# Oracle Simulation for Direct Master Secret Security Reduction (Theorem 4.3)

Constructs the zero-`O_rk`-abort 3-wDBDHI reduction distinguisher `mssToWdbdhi3Distinguisher` for
the proposed Chen–Fan–Tseng KA-PRE scheme (`main.tex:727-732`) and proves the two stateful oracle
simulation steps:

1. **Abort-until-flag equivalence (`runWith_sim_eq_flag_of_not_aborted`)**: the executable
   reduction oracle `mssSimOraclePMF` agrees with the intermediate flagging oracle
   `mssFlagOraclePMF` on every event that vanishes on aborted states.
2. **Exact probabilistic state simulation (`mssOracle_step_simulation`)**: on every invariant
   state `ValidMSSState P st`, running real `mssOracle` followed by independent Coron coin
   assignment `relateState` has the exact same joint distribution as `relateState` followed by
   `mssFlagOraclePMF`.

## Main definitions

* `Papers.arxiv_2410_08120.SimEntry`, `MSSSimState`
* `Papers.arxiv_2410_08120.simReKeyGen`, `mssSimOracleComp`
* `Papers.arxiv_2410_08120.mssToWdbdhi3Distinguisher`
* `Papers.arxiv_2410_08120.simGoodPred`, `mssSimOraclePMF`, `mssFlagOraclePMF`
* `Papers.arxiv_2410_08120.relateEntries`, `relateState`, `ValidMSSState`

## Main results

* `Papers.arxiv_2410_08120.runWith_sim_eq_flag_of_not_aborted`
* `Papers.arxiv_2410_08120.mssOracle_step_simulation`
-/

public section

namespace Papers.arxiv_2410_08120

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Reduction State, Zero-Abort `O_rk` Handler, and Distinguisher -/

/-- Simulated user-key table entry storing the public key `pk`, Coron coin `c ∈ Fin (qSk + 1)`,
blinding scalar `x₁ ∈ (ZMod p)ˣ`, and known secret components `(a₂, a₃)`. -/
structure SimEntry (P : KAPREParams) (qSk : ℕ) : Type where
  /-- Generated public key. -/
  pk : PublicKey P
  /-- Coron coin (`coin.val = 0` embeds `A₁ = a • g` into `pk₁`). -/
  coin : Fin (qSk + 1)
  /-- Blinding unit scalar `x₁ ∈ (ZMod p)ˣ`. -/
  x1 : (ZMod P.B.p)ˣ
  /-- Second secret scalar `a₂ ∈ ZMod p`. -/
  a2 : ZMod P.B.p
  /-- Third secret scalar `a₃ ∈ ZMod p`. -/
  a3 : ZMod P.B.p

/-- The real secret key represented by a `SimEntry` under hidden challenge exponent `a`. -/
@[expose, simps] def SimEntry.realSk {P : KAPREParams} {qSk : ℕ} (a : (ZMod P.B.p)ˣ)
    (e : SimEntry P qSk) : SecretKey P where
  a1 := if e.coin.val = 0 then a * e.x1 else e.x1
  a2 := e.a2
  a3 := e.a3

/-- Stateful challenger state of the direct MSS-PRE → 3-wDBDHI reduction. -/
structure MSSSimState (P : KAPREParams) (qSk : ℕ) : Type where
  /-- Generated user entries in creation order. -/
  entries : List (SimEntry P qSk)
  /-- Public keys queried to `O_sk`. -/
  corrupted : List (PublicKey P)
  /-- Whether an unsimulatable `O_sk` query on a `coin = 0` key occurred. -/
  aborted : Bool

namespace MSSSimState

variable {P : KAPREParams} {qSk : ℕ}

/-- Initial empty simulation state. -/
@[expose, simps] def empty : MSSSimState P qSk where
  entries := []
  corrupted := []
  aborted := false

/-- Look up the first simulated entry associated with public key `pk`. -/
@[expose] def findEntry (st : MSSSimState P qSk) (pk : PublicKey P) : Option (SimEntry P qSk) :=
  st.entries.find? fun e => decide (e.pk = pk)

end MSSSimState

/-- Zero-abort simulated re-encryption key generator using only `(P.B.g, A_neg1)`:
* if `e_i.coin ≠ 0`, uses known `e_i.x1⁻¹ • e_j.pk.pk1`;
* if `e_i.coin = 0` and `e_j.coin = 0`, `a` cancels so `r₁ = (e_i.x1⁻¹ * e_j.x1) • g`;
* if `e_i.coin = 0` and `e_j.coin ≠ 0`, uses `A_neg1 = a⁻¹ • g` via
  `r₁ = (e_i.x1⁻¹ * e_j.x1) • A_neg1`. -/
@[expose] def simReKeyGen (P : KAPREParams) (A_neg1 : P.B.G) (S : Finset (Fin P.n))
    {qSk : ℕ} (e_i e_j : SimEntry P qSk) : ReKey P where
  r1 :=
    if e_i.coin.val = 0 then
      let coeff : ZMod P.B.p :=
        ((e_i.x1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (e_j.x1 : ZMod P.B.p)
      if e_j.coin.val = 0 then coeff • P.B.g else coeff • A_neg1
    else
      ((e_i.x1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • e_j.pk.pk1
  r2 := e_i.a2 • ∑ ν ∈ S, (DeltaVec.ofScalar P.B P.n e_i.a3).complement ν

/-- Executable `ProbComp`-valued stateful oracle handler for the MSS-PRE → 3-wDBDHI reduction
(uses only the public challenge elements `A_neg1 = a⁻¹ • g` and `A1 = a • g`). -/
@[expose] noncomputable def mssSimOracleComp (P : KAPREParams) (qSk : ℕ)
    (A_neg1 A1 : P.B.G) :
    (q : MSSQuery (kapreScheme P)) →
      StateT (MSSSimState P qSk) ProbComp (mssSpec (kapreScheme P) q)
  | .pk _i => fun st => do
      let c ← $ᵗ Fin (qSk + 1)
      let x1 ← $ᵗ (ZMod P.B.p)ˣ
      let a2 ← $ᵗ ZMod P.B.p
      let a3 ← $ᵗ ZMod P.B.p
      let pk1 : P.B.G :=
        if c.val = 0 then (x1 : ZMod P.B.p) • A1 else (x1 : ZMod P.B.p) • P.B.g
      let pk : PublicKey P := ⟨pk1, a2 • P.B.g, DeltaVec.ofScalar P.B P.n a3⟩
      let e : SimEntry P qSk := ⟨pk, c, x1, a2, a3⟩
      let ab : Bool := st.aborted ||
        ((st.findEntry pk).isNone && decide (pk ∈ st.corrupted) && decide (c.val = 0))
      pure (pk, { st with entries := st.entries ++ [e], aborted := ab })
  | .sk pk => fun st =>
      match st.findEntry pk with
      | none =>
          pure (none, { st with corrupted := pk :: st.corrupted })
      | some e =>
          if e.coin.val = 0 then
            pure (none, { st with corrupted := pk :: st.corrupted, aborted := true })
          else
            pure (some ⟨e.x1, e.a2, e.a3⟩, { st with corrupted := pk :: st.corrupted })
  | .rk S pk_i pk_j => fun st =>
      match st.findEntry pk_i, st.findEntry pk_j with
      | some e_i, some e_j =>
          pure (some (simReKeyGen P A_neg1 S e_i e_j), st)
      | _, _ =>
          pure (none, st)

/-- Explicit 3-wDBDHI distinguisher built from any MSS-PRE adversary `A`:
simulates `(O_pk, O_sk, O_rk)` using `(A_neg1, A1)`, extracts `a = skStar.a1 · (x₁*)⁻¹` when `A`
recovers a valid secret key for an uncorrupted `coin = 0` target without aborting, and tests
`Q = (a⁻¹ · a⁻¹) • e(B_elem, g)`. -/
@[expose] noncomputable def mssToWdbdhi3Distinguisher (P : KAPREParams) (qSk : ℕ)
    (A : MSSAdversary (kapreScheme P)) : WDBDHI3Distinguisher P.B :=
  fun _g A_neg1 A1 _A2 B_elem Q => do
    let ((pkStar, skStar), st) ←
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          (mssSimOracleComp P qSk A_neg1 A1))
        (A ())).run MSSSimState.empty
    if st.aborted || decide (pkStar ∈ st.corrupted) || decide (pkStar ≠ pkOfSk P skStar) then
      pure false
    else
      match st.findEntry pkStar with
      | none => pure false
      | some e =>
          if e.coin.val ≠ 0 then
            pure false
          else
            let aRec : (ZMod P.B.p)ˣ := skStar.a1 * e.x1⁻¹
            let aRecInv : ZMod P.B.p := (aRec⁻¹ : (ZMod P.B.p)ˣ)
            let qExpected : P.B.GT := (aRecInv * aRecInv) • P.B.e B_elem P.B.g
            pure (decide (Q = qExpected))

/-! ### Step A: Abort-Until-Flag Oracle Equivalence -/

/-- Event predicate characterizing a non-aborting successful MSS-PRE extraction on a `coin = 0`
target key. -/
@[expose] def simGoodPred (P : KAPREParams) (qSk : ℕ) :
    (PublicKey P × SecretKey P) × MSSSimState P qSk → Bool
  | ((pkStar, skStar), st) =>
      if st.aborted || decide (pkStar ∈ st.corrupted) || decide (pkStar ≠ pkOfSk P skStar) then
        false
      else
        match st.findEntry pkStar with
        | none => false
        | some e => decide (e.coin.val = 0)

/-- `simGoodPred` always returns `false` on aborted states. -/
theorem simGoodPred_of_aborted (P : KAPREParams) (qSk : ℕ)
    (res : PublicKey P × SecretKey P) (st : MSSSimState P qSk) (hab : st.aborted = true) :
    simGoodPred P qSk (res, st) = false := by
  simp [simGoodPred, hab]

/-- Semantic expansion of `simGoodPred` on a pair `((pkStar, skStar), st)`. -/
theorem simGoodPred_eq (P : KAPREParams) (qSk : ℕ)
    (pkStar : PublicKey P) (skStar : SecretKey P) (st : MSSSimState P qSk) :
    simGoodPred P qSk ((pkStar, skStar), st) =
      if st.aborted || decide (pkStar ∈ st.corrupted) || decide (pkStar ≠ pkOfSk P skStar) then
        false
      else
        match st.findEntry pkStar with
        | none => false
        | some e => decide (e.coin.val = 0) := rfl

/-- Evaluated PMF oracle corresponding to `mssSimOracleComp`. -/
@[expose] noncomputable def mssSimOraclePMF (P : KAPREParams) (qSk : ℕ)
    (A_neg1 A1 : P.B.G) :
    (q : MSSQuery (kapreScheme P)) →
      MSSSimState P qSk → PMF (mssSpec (kapreScheme P) q × MSSSimState P qSk) :=
  fun q st => ProbComp.eval (mssSimOracleComp P qSk A_neg1 A1 q st)

/-- Evaluation of `mssToWdbdhi3Distinguisher` via `ProbOracleComp.runWith` on `mssSimOraclePMF`. -/
theorem mssToWdbdhi3Distinguisher_eval (P : KAPREParams) (qSk : ℕ)
    (A : MSSAdversary (kapreScheme P)) (g A_neg1 A1 A2 B_elem : P.B.G) (Q : P.B.GT) :
    ProbComp.eval (mssToWdbdhi3Distinguisher P qSk A g A_neg1 A1 A2 B_elem Q) =
      (ProbOracleComp.runWith (mssSimOraclePMF P qSk A_neg1 A1) (A ()) MSSSimState.empty).bind
        fun ((pkStar, skStar), st) =>
          if st.aborted || decide (pkStar ∈ st.corrupted) || decide (pkStar ≠ pkOfSk P skStar) then
            PMF.pure false
          else
            match st.findEntry pkStar with
            | none => PMF.pure false
            | some e =>
                if e.coin.val ≠ 0 then
                  PMF.pure false
                else
                  let aRec : (ZMod P.B.p)ˣ := skStar.a1 * e.x1⁻¹
                  let aRecInv : ZMod P.B.p := (aRec⁻¹ : (ZMod P.B.p)ˣ)
                  let qExpected : P.B.GT := (aRecInv * aRecInv) • P.B.e B_elem P.B.g
                  PMF.pure (decide (Q = qExpected)) := by
  dsimp only [mssToWdbdhi3Distinguisher]
  rw [ProbComp.eval_bind, ProbOracleComp.eval_run_interpret_eq_runWith]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨pkStar, skStar⟩, st⟩ => ?_)
  dsimp only
  split_ifs
  · exact ProbComp.eval_pure _
  · cases st.findEntry pkStar with
    | none => exact ProbComp.eval_pure _
    | some e =>
        dsimp only
        split_ifs <;> exact ProbComp.eval_pure _

/-- `mssSimOraclePMF` preserves the invariant that every recorded entry satisfies
`e.pk = pkOfSk P (e.realSk a)` when `A1 = a • g`. -/
theorem mssSimOraclePMF_entries_valid (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ)
    (A_neg1 : P.B.G) :
    ∀ (q : MSSQuery (kapreScheme P)) (st : MSSSimState P qSk),
      (∀ e ∈ st.entries, e.pk = pkOfSk P (e.realSk a)) →
      ∀ r st', (r, st') ∈ (mssSimOraclePMF P qSk A_neg1 ((a : ZMod P.B.p) • P.B.g) q st).support →
        ∀ e ∈ st'.entries, e.pk = pkOfSk P (e.realSk a) := by
  intro q st hval r st' hmem
  cases q with
  | pk i =>
      dsimp only [mssSimOraclePMF, mssSimOracleComp] at hmem
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure] at hmem
      obtain ⟨c, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      obtain ⟨x1, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      obtain ⟨a2, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      obtain ⟨a3, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      have hst' := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hmem)
      dsimp only at hst'
      rw [hst']
      intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hval e he
      · refine PublicKey.ext ?_ (by simp) (by simp)
        by_cases hc : c.val = 0
        · simp [hc, Units.val_mul, smul_smul, mul_comm]
        · simp [hc]
  | sk pk =>
      dsimp only [mssSimOraclePMF, mssSimOracleComp] at hmem
      cases hf : st.findEntry pk with
      | none =>
          rw [hf, ProbComp.eval_pure] at hmem
          have hst' := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hmem)
          dsimp only at hst'; rw [hst']; exact hval
      | some e =>
          rw [hf] at hmem
          by_cases hc : e.coin.val = 0 <;>
            · simp only [hc, ↓reduceIte, ProbComp.eval_pure] at hmem
              have hst' := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hmem)
              dsimp only at hst'; rw [hst']; exact hval
  | rk S pk_i pk_j =>
      dsimp only [mssSimOraclePMF, mssSimOracleComp] at hmem
      cases h1 : st.findEntry pk_i <;> cases h2 : st.findEntry pk_j <;>
        rw [h1, h2, ProbComp.eval_pure] at hmem <;>
        · have hst' := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hmem)
          dsimp only at hst'; rw [hst']; exact hval

/-- Intermediate oracle identical to `mssSimOraclePMF` except that when `O_sk` hits a `coin = 0`
key it still sets `aborted := true` while returning the true secret key `e.realSk a`. -/
@[expose] noncomputable def mssFlagOraclePMF (P : KAPREParams) (qSk : ℕ)
    (a : (ZMod P.B.p)ˣ) :
    (q : MSSQuery (kapreScheme P)) →
      MSSSimState P qSk → PMF (mssSpec (kapreScheme P) q × MSSSimState P qSk)
  | .pk i, st =>
      mssSimOraclePMF P qSk (((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • P.B.g)
        ((a : ZMod P.B.p) • P.B.g) (.pk i) st
  | .sk pk, st =>
      match st.findEntry pk with
      | none =>
          PMF.pure (none, { st with corrupted := pk :: st.corrupted })
      | some e =>
          if e.coin.val = 0 then
            PMF.pure (some (e.realSk a),
              { st with corrupted := pk :: st.corrupted, aborted := true })
          else
            PMF.pure (some (e.realSk a), { st with corrupted := pk :: st.corrupted })
  | .rk S pk_i pk_j, st =>
      mssSimOraclePMF P qSk (((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • P.B.g)
        ((a : ZMod P.B.p) • P.B.g) (.rk S pk_i pk_j) st

private lemma mssSimOraclePMF_aborted_mono (P : KAPREParams) (qSk : ℕ) (A_neg1 A1 : P.B.G) :
    ∀ (q : MSSQuery (kapreScheme P)) (st : MSSSimState P qSk), st.aborted = true →
      ∀ r st', (r, st') ∈ (mssSimOraclePMF P qSk A_neg1 A1 q st).support →
        st'.aborted = true := by
  intro q st hab r st' hmem
  cases q with
  | pk i =>
      dsimp only [mssSimOraclePMF, mssSimOracleComp] at hmem
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure] at hmem
      obtain ⟨c, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      obtain ⟨x1, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      obtain ⟨a2, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      obtain ⟨a3, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      have heq := (PMF.mem_support_pure_iff _ _).mp hmem
      have hst' := congrArg Prod.snd heq
      dsimp only at hst'
      rw [hst', hab]
      rfl
  | sk pk =>
      dsimp only [mssSimOraclePMF, mssSimOracleComp] at hmem
      cases hfind : st.findEntry pk with
      | none =>
          rw [hfind, ProbComp.eval_pure] at hmem
          have hst' := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hmem)
          dsimp only at hst'
          rw [hst', hab]
      | some e =>
          rw [hfind] at hmem
          by_cases hc : e.coin.val = 0
          · simp only [hc, ↓reduceIte, ProbComp.eval_pure] at hmem
            have hst' := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hmem)
            dsimp only at hst'
            rw [hst']
          · simp only [hc, ↓reduceIte, ProbComp.eval_pure] at hmem
            have hst' := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hmem)
            dsimp only at hst'
            rw [hst', hab]
  | rk S pk_i pk_j =>
      dsimp only [mssSimOraclePMF, mssSimOracleComp] at hmem
      cases h1 : st.findEntry pk_i <;> cases h2 : st.findEntry pk_j <;>
        rw [h1, h2, ProbComp.eval_pure] at hmem <;>
        · have hst' := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hmem)
          dsimp only at hst'
          rw [hst', hab]

private lemma mssFlagOraclePMF_aborted_mono (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ) :
    ∀ (q : MSSQuery (kapreScheme P)) (st : MSSSimState P qSk), st.aborted = true →
      ∀ r st', (r, st') ∈ (mssFlagOraclePMF P qSk a q st).support → st'.aborted = true := by
  intro q st hab r st' hmem
  cases q with
  | pk i => exact mssSimOraclePMF_aborted_mono P qSk _ _ (.pk i) st hab r st' hmem
  | rk S pk_i pk_j =>
      exact mssSimOraclePMF_aborted_mono P qSk _ _ (.rk S pk_i pk_j) st hab r st' hmem
  | sk pk =>
      dsimp only [mssFlagOraclePMF] at hmem
      cases hfind : st.findEntry pk with
      | none =>
          rw [hfind] at hmem
          have hst' := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hmem)
          dsimp only at hst'
          rw [hst', hab]
      | some e =>
          rw [hfind] at hmem
          by_cases hc : e.coin.val = 0
          · simp only [hc, ↓reduceIte] at hmem
            have hst' := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hmem)
            dsimp only at hst'
            rw [hst']
          · simp only [hc, ↓reduceIte] at hmem
            have hst' := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hmem)
            dsimp only at hst'
            rw [hst', hab]

private lemma map_eq_zero_of_aborted_invariant {P : KAPREParams} {qSk : ℕ} {α : Type}
    (oracle : (q : MSSQuery (kapreScheme P)) →
      MSSSimState P qSk → PMF (mssSpec (kapreScheme P) q × MSSSimState P qSk))
    (hmono : ∀ q st, st.aborted = true → ∀ r st', (r, st') ∈ (oracle q st).support →
      st'.aborted = true)
    (f : α × MSSSimState P qSk → Bool)
    (hf : ∀ a st, st.aborted = true → f (a, st) = false)
    (prog : ProbOracleComp (mssSpec (kapreScheme P)) α)
    (st : MSSSimState P qSk) (hab : st.aborted = true) :
    (ProbOracleComp.runWith oracle prog st).map f true = 0 := by
  rw [PMF.map_apply]
  refine tsum_eq_zero_iff.mpr fun x => ?_
  by_cases hmem : x ∈ (ProbOracleComp.runWith oracle prog st).support
  · have hab' : x.2.aborted = true :=
      ProbOracleComp.runWith_invariant oracle (fun s => s.aborted = true) hmono prog st hab
        x.1 x.2 hmem
    simp [hf x.1 x.2 hab']
  · have hz : ProbOracleComp.runWith oracle prog st x = 0 := by
      simpa [PMF.mem_support_iff] using hmem
    simp [hz]

/-- **Step A**: `mssSimOraclePMF` and `mssFlagOraclePMF` induce identical probability on any
event `f` that vanishes on aborted states (since the two oracles agree until abort). -/
theorem runWith_sim_eq_flag_of_not_aborted (P : KAPREParams) (qSk : ℕ)
    (a : (ZMod P.B.p)ˣ) {α : Type} (f : α × MSSSimState P qSk → Bool)
    (hf : ∀ x st, st.aborted = true → f (x, st) = false)
    (prog : ProbOracleComp (mssSpec (kapreScheme P)) α) :
    ∀ st : MSSSimState P qSk,
      (ProbOracleComp.runWith
        (mssSimOraclePMF P qSk (((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • P.B.g)
          ((a : ZMod P.B.p) • P.B.g)) prog st).map f true =
      (ProbOracleComp.runWith (mssFlagOraclePMF P qSk a) prog st).map f true := by
  induction prog using ProbOracleComp.induction with
  | pure x =>
      intro st
      simp only [ProbOracleComp.runWith_pure]
  | sample_bind n cont ih =>
      intro st
      simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind, PMF.bind_apply]
      refine tsum_congr fun i => ?_
      rw [ih i st]
  | query_bind q cont ih =>
      intro st
      by_cases hab : st.aborted = true
      · rw [map_eq_zero_of_aborted_invariant _ (mssSimOraclePMF_aborted_mono P qSk _ _) f hf _ st
          hab, map_eq_zero_of_aborted_invariant _ (mssFlagOraclePMF_aborted_mono P qSk a) f hf _ st
          hab]
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind,
          PMF.bind_apply]
        cases q with
        | pk i =>
            dsimp only [mssFlagOraclePMF]
            refine tsum_congr fun x => ?_
            rw [ih x.1 x.2]
        | rk S pk_i pk_j =>
            dsimp only [mssFlagOraclePMF]
            refine tsum_congr fun x => ?_
            rw [ih x.1 x.2]
        | sk pk =>
            dsimp only [mssSimOraclePMF, mssSimOracleComp, mssFlagOraclePMF]
            cases hfind : st.findEntry pk with
            | none =>
                simp only [ProbComp.eval_pure, PMF.pure_apply]
                refine tsum_congr fun x => ?_
                by_cases hx : x = (none, { st with corrupted := pk :: st.corrupted })
                · subst hx; simp [ih]
                · simp [hx]
            | some e =>
                by_cases hc : e.coin.val = 0
                · simp only [hc, ↓reduceIte, ProbComp.eval_pure]
                  let stAb : MSSSimState P qSk :=
                    { st with corrupted := pk :: st.corrupted, aborted := true }
                  have hlhs :
                      ∑' x : Option (SecretKey P) × MSSSimState P qSk,
                        PMF.pure (none, stAb) x *
                        (ProbOracleComp.runWith
                          (mssSimOraclePMF P qSk (((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • P.B.g)
                            ((a : ZMod P.B.p) • P.B.g)) (cont x.1) x.2).map f true = 0 := by
                    rw [tsum_eq_single (none, stAb)]
                    · rw [map_eq_zero_of_aborted_invariant _
                        (mssSimOraclePMF_aborted_mono P qSk _ _) f hf _ _ rfl, mul_zero]
                    · intro x hx
                      simp [PMF.pure_apply, hx]
                  have hrhs :
                      ∑' x : Option (SecretKey P) × MSSSimState P qSk,
                        PMF.pure (some (e.realSk a), stAb) x *
                        (ProbOracleComp.runWith (mssFlagOraclePMF P qSk a) (cont x.1) x.2).map f
                          true = 0 := by
                    rw [tsum_eq_single (some (e.realSk a), stAb)]
                    · rw [map_eq_zero_of_aborted_invariant _
                        (mssFlagOraclePMF_aborted_mono P qSk a) f hf _ _ rfl, mul_zero]
                    · intro x hx
                      simp [PMF.pure_apply, hx]
                  exact hlhs.trans hrhs.symm
                · have hsk : (⟨e.x1, e.a2, e.a3⟩ : SecretKey P) = e.realSk a := by
                    simp [SimEntry.realSk, hc]
                  simp only [hc, ↓reduceIte, ProbComp.eval_pure, hsk]
                  refine tsum_congr fun x => ?_
                  rw [ih x.1 x.2]

/-! ### Step B: Exact State-Simulation Coupling (`mssOracle` ↔ `mssFlagOraclePMF`) -/

/-- Build a `SimEntry` from a real key pair `(pk, sk)` and Coron coin `c`. -/
@[expose, simps] def mkSimEntry (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ)
    (pk : PublicKey P) (sk : SecretKey P) (c : Fin (qSk + 1)) : SimEntry P qSk where
  pk := pk
  coin := c
  x1 := if c.val = 0 then a⁻¹ * sk.a1 else sk.a1
  a2 := sk.a2
  a3 := sk.a3

private lemma mkSimEntry_realSk (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ)
    (pk : PublicKey P) (sk : SecretKey P) (c : Fin (qSk + 1)) :
    (mkSimEntry P qSk a pk sk c).realSk a = sk := by
  cases sk with
  | mk a1 a2 a3 =>
      dsimp only [mkSimEntry, SimEntry.realSk]
      by_cases hc : c.val = 0
      · simp [hc, mul_inv_cancel_left]
      · simp [hc]

/-- Look up the first entry with public key `pk` in a list of `SimEntry` records. -/
@[expose] def findEntryList {P : KAPREParams} {qSk : ℕ}
    (entries : List (SimEntry P qSk)) (pk : PublicKey P) : Option (SimEntry P qSk) :=
  entries.find? fun e => decide (e.pk = pk)

/-- Looking up an entry in `MSSSimState` coincides with `findEntryList st.entries`. -/
theorem MSSSimState.findEntry_eq {P : KAPREParams} {qSk : ℕ}
    (st : MSSSimState P qSk) (pk : PublicKey P) :
    st.findEntry pk = findEntryList st.entries pk := rfl

/-- Looking up any key in the empty entry list returns `none`. -/
@[simp] theorem findEntryList_nil {P : KAPREParams} {qSk : ℕ} (pk : PublicKey P) :
    findEntryList ([] : List (SimEntry P qSk)) pk = none := rfl

/-- Looking up a matching head entry returns `some e`. -/
theorem findEntryList_cons_eq {P : KAPREParams} {qSk : ℕ}
    (e : SimEntry P qSk) (es : List (SimEntry P qSk)) :
    findEntryList (e :: es) e.pk = some e := by
  simp [findEntryList]

/-- Looking up a key distinct from the head entry delegates to the tail. -/
theorem findEntryList_cons_ne {P : KAPREParams} {qSk : ℕ}
    (e : SimEntry P qSk) (es : List (SimEntry P qSk)) {pk : PublicKey P} (h : e.pk ≠ pk) :
    findEntryList (e :: es) pk = findEntryList es pk := by
  simp [findEntryList, h]

/-- Whether any corrupted public key has `coin = 0` at its first occurrence in `entries`. -/
@[expose] def isAbortedList {P : KAPREParams} {qSk : ℕ}
    (corrupted : List (PublicKey P)) (entries : List (SimEntry P qSk)) : Bool :=
  corrupted.any fun pk =>
    match findEntryList entries pk with
    | none => false
    | some e => decide (e.coin.val = 0)

/-- An empty corrupted list never aborts. -/
@[simp] theorem isAbortedList_nil {P : KAPREParams} {qSk : ℕ} (entries : List (SimEntry P qSk)) :
    isAbortedList [] entries = false := rfl

/-- An empty entry list never aborts for any corrupted list. -/
@[simp] theorem isAbortedList_entries_nil {P : KAPREParams} {qSk : ℕ}
    (corrupted : List (PublicKey P)) :
    isAbortedList corrupted ([] : List (SimEntry P qSk)) = false := by
  induction corrupted with
  | nil => rfl
  | cons _ _ ih => simp [isAbortedList, findEntryList] at ih ⊢

/-- Expanding `isAbortedList` on a cons list of corrupted keys. -/
theorem isAbortedList_cons {P : KAPREParams} {qSk : ℕ}
    (pk : PublicKey P) (corrupted : List (PublicKey P)) (entries : List (SimEntry P qSk)) :
    isAbortedList (pk :: corrupted) entries =
      ((match findEntryList entries pk with
        | none => false
        | some e => decide (e.coin.val = 0)) || isAbortedList corrupted entries) := rfl

private lemma findEntryList_append_singleton {P : KAPREParams} {qSk : ℕ}
    (entries : List (SimEntry P qSk)) (e : SimEntry P qSk) (pk : PublicKey P) :
    findEntryList (entries ++ [e]) pk =
      match findEntryList entries pk with
      | some e0 => some e0
      | none => if e.pk = pk then some e else none := by
  induction entries with
  | nil =>
      simp only [List.nil_append, findEntryList, List.find?_nil, List.find?_cons]
      by_cases h : e.pk = pk <;> simp [h]
  | cons hd tl ih =>
      simp only [List.cons_append, findEntryList, List.find?_cons] at ih ⊢
      by_cases h : hd.pk = pk
      · simp [h]
      · simp only [h, decide_false]
        exact ih

private lemma isAbortedList_append_singleton {P : KAPREParams} {qSk : ℕ}
    (corrupted : List (PublicKey P)) (entries : List (SimEntry P qSk)) (e : SimEntry P qSk) :
    isAbortedList corrupted (entries ++ [e]) =
      (isAbortedList corrupted entries ||
        ((findEntryList entries e.pk).isNone && decide (e.pk ∈ corrupted) &&
          decide (e.coin.val = 0))) := by
  induction corrupted with
  | nil => simp [isAbortedList]
  | cons hd tl ih =>
      rw [isAbortedList_cons, isAbortedList_cons, ih, findEntryList_append_singleton]
      cases hfind : findEntryList entries hd with
      | some e0 =>
          by_cases hhd : e.pk = hd
          · subst hhd
            simp only [hfind, Option.isNone_some, Bool.false_and, Bool.or_false]
          · have hmem : decide (e.pk ∈ hd :: tl) = decide (e.pk ∈ tl) := by simp [hhd]
            rw [hmem, Bool.or_assoc]
      | none =>
          by_cases hhd : e.pk = hd
          · subst hhd
            simp only [hfind, Option.isNone_none, Bool.true_and, List.mem_cons, true_or,
              decide_true, ↓reduceIte]
            cases decide (e.coin.val = 0) <;> cases isAbortedList tl entries <;> simp
          · have hmem : decide (e.pk ∈ hd :: tl) = decide (e.pk ∈ tl) := by simp [hhd]
            simp only [hhd, ↓reduceIte, Bool.false_or, hmem]

/-- Assign independent uniform Coron coins `Fin (qSk + 1)` to a real key table. -/
@[expose] noncomputable def relateEntries (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ) :
    List (PublicKey P × SecretKey P) → PMF (List (SimEntry P qSk))
  | [] => PMF.pure []
  | (pk, sk) :: rest =>
      (PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
        (relateEntries P qSk a rest).map fun es => mkSimEntry P qSk a pk sk c :: es

/-- `relateEntries` on the empty list is `PMF.pure []`. -/
@[simp] theorem relateEntries_nil (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ) :
    relateEntries P qSk a [] = PMF.pure [] := rfl

/-- `relateEntries` on a cons list samples an independent uniform coin for the head key. -/
theorem relateEntries_cons (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ)
    (pk : PublicKey P) (sk : SecretKey P) (rest : List (PublicKey P × SecretKey P)) :
    relateEntries P qSk a ((pk, sk) :: rest) =
      (PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
        (relateEntries P qSk a rest).map fun es => mkSimEntry P qSk a pk sk c :: es := rfl

private lemma relateEntries_append (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ)
    (L1 L2 : List (PublicKey P × SecretKey P)) :
    relateEntries P qSk a (L1 ++ L2) =
      (relateEntries P qSk a L1).bind fun es1 =>
        (relateEntries P qSk a L2).map fun es2 => es1 ++ es2 := by
  induction L1 with
  | nil =>
      simp only [List.nil_append, relateEntries, PMF.pure_bind]
      change relateEntries P qSk a L2 = (relateEntries P qSk a L2).map id
      exact (PMF.map_id _).symm
  | cons hd tl ih =>
      rcases hd with ⟨pk, sk⟩
      simp only [List.cons_append, relateEntries, ih, PMF.bind_map, PMF.map_bind,
        PMF.bind_bind, Function.comp_def]
      congr 1; funext c
      congr 1; funext es1
      rw [PMF.map_comp]
      rfl

/-- Probabilistic state coupling from a real `PREOracleState` to a simulated `MSSSimState`. -/
@[expose] noncomputable def relateState (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ)
    (st : PREOracleState (kapreScheme P)) : PMF (MSSSimState P qSk) :=
  (relateEntries P qSk a st.keys).map fun entries =>
    { entries := entries, corrupted := st.corrupted, aborted := isAbortedList st.corrupted entries }

/-- `relateState` on `PREOracleState.empty` is `PMF.pure MSSSimState.empty`. -/
@[simp] theorem relateState_empty (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ) :
    relateState P qSk a PREOracleState.empty = PMF.pure MSSSimState.empty := by
  simp [relateState, MSSSimState.empty, isAbortedList]

/-- Mapping a function over `relateState P qSk a st` reduces to mapping over `relateEntries`. -/
theorem relateState_map {α : Type} (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ)
    (st : PREOracleState (kapreScheme P)) (f : MSSSimState P qSk → α) :
    (relateState P qSk a st).map f =
      (relateEntries P qSk a st.keys).map fun entries =>
        f { entries := entries, corrupted := st.corrupted,
            aborted := isAbortedList st.corrupted entries } := by
  rw [relateState, PMF.map_comp]
  rfl

private lemma relateEntries_support_map (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ)
    (L : List (PublicKey P × SecretKey P)) (es : List (SimEntry P qSk))
    (h : es ∈ (relateEntries P qSk a L).support) :
    es.map (fun e => (e.pk, e.realSk a)) = L := by
  induction L generalizing es with
  | nil =>
      dsimp only [relateEntries] at h
      have heq := (PMF.mem_support_pure_iff _ _).mp h
      subst heq; rfl
  | cons hd tl ih =>
      rcases hd with ⟨pk, sk⟩
      dsimp only [relateEntries] at h
      obtain ⟨c, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).mp h
      obtain ⟨es', hes', heq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      subst heq
      simp only [List.map_cons, mkSimEntry_realSk, ih es' hes']
      rfl

private lemma findEntryList_eq_of_map {P : KAPREParams} {qSk : ℕ} {a : (ZMod P.B.p)ˣ}
    {es : List (SimEntry P qSk)} {L : List (PublicKey P × SecretKey P)}
    (hmap : es.map (fun e => (e.pk, e.realSk a)) = L) (pk : PublicKey P) :
    (findEntryList es pk).map (SimEntry.realSk a) =
      (L.find? fun x => decide (x.1 = pk)).map Prod.snd := by
  induction es generalizing L with
  | nil =>
      subst hmap; rfl
  | cons hd tl ih =>
      subst hmap
      simp only [List.map_cons, findEntryList, List.find?_cons]
      by_cases h : hd.pk = pk
      · simp [h]
      · simp only [h, decide_false]
        exact ih rfl

/-- Any entry returned by `findEntryList` belongs to the list and matches the queried key. -/
theorem findEntryList_mem_of_some {P : KAPREParams} {qSk : ℕ}
    {es : List (SimEntry P qSk)} {pk : PublicKey P} {e : SimEntry P qSk}
    (h : findEntryList es pk = some e) : e ∈ es ∧ e.pk = pk := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨h1, of_decide_eq_true h2⟩

private lemma simReKeyGen_eq_reKeyGenDet (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ)
    (S : Finset (Fin P.n)) (e_i e_j : SimEntry P qSk)
    (hpk_j : e_j.pk = pkOfSk P (e_j.realSk a)) :
    simReKeyGen P (((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • P.B.g) S e_i e_j =
      reKeyGenDet P S (e_i.realSk a) e_j.pk := by
  refine ReKey.ext ?_ (by simp [simReKeyGen])
  simp only [simReKeyGen, reKeyGenDet_r1]
  rw [hpk_j, pkOfSk_pk1]
  dsimp only [SimEntry.realSk]
  by_cases hi : e_i.coin.val = 0
  · simp only [hi, ↓reduceIte]
    by_cases hj : e_j.coin.val = 0
    · simp only [hj, ↓reduceIte, mul_inv_rev, Units.val_mul, smul_smul]
      congr 1
      have hinv : ((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (a : ZMod P.B.p) = 1 := by
        exact_mod_cast a.inv_mul
      calc
        ((e_i.x1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (e_j.x1 : ZMod P.B.p)
            = ((e_i.x1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (e_j.x1 : ZMod P.B.p) *
                (((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (a : ZMod P.B.p)) := by rw [hinv, mul_one]
        _ = ((e_i.x1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * ((a⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) *
              ((a : ZMod P.B.p) * (e_j.x1 : ZMod P.B.p)) := by ring
    · simp only [hj, ↓reduceIte, mul_inv_rev, Units.val_mul, smul_smul]
      congr 1; ring
  · simp only [hi, ↓reduceIte]

/-- Invariant on `PREOracleState` during an MSS-PRE run: every stored key pair satisfies
`pk = pkOfSk P sk`, `corrupted.length = qSk`, and `challenge = none`. -/
@[expose] def ValidMSSState (P : KAPREParams) (st : PREOracleState (kapreScheme P)) : Prop :=
  (∀ e ∈ st.keys, e.1 = pkOfSk P e.2) ∧ st.corrupted.length = st.qSk ∧ st.challenge = none

/-- The initial empty oracle state satisfies `ValidMSSState`. -/
theorem validMSSState_empty (P : KAPREParams) :
    ValidMSSState P PREOracleState.empty := by
  simp [ValidMSSState]

/-- Every transition of `mssOracle` preserves `ValidMSSState`. -/
theorem validMSSState_preserve (P : KAPREParams) :
    ∀ (q : MSSQuery (kapreScheme P)) (st : PREOracleState (kapreScheme P)),
      ValidMSSState P st →
      ∀ r st', (r, st') ∈ (mssOracle (kapreScheme P) () q st).support → ValidMSSState P st' := by
  intro q st ⟨hkeys, hlen, hch⟩ r st' hmem
  cases q with
  | pk i =>
      rw [mssOracle_pk] at hmem
      obtain ⟨⟨pk, sk⟩, hks, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      have hst' := congrArg Prod.snd heq
      dsimp only at hst'
      subst hst'
      have hval : pk = pkOfSk P sk :=
        (kapreScheme_isCorrect P).keyGen_valid () (by simp) i pk sk hks
      refine ⟨fun e he => ?_, hlen, hch⟩
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hkeys e he
      · exact hval
  | sk pk =>
      rw [mssOracle_sk_of_none _ _ _ _ hch] at hmem
      have heq := (PMF.mem_support_pure_iff _ _).mp hmem
      have hst' := congrArg Prod.snd heq
      dsimp only at hst'
      subst hst'
      exact ⟨hkeys, by simp [hlen], hch⟩
  | rk S pk_i pk_j =>
      rw [mssOracle_rk_of_none _ _ _ _ _ _ hch] at hmem
      cases h1 : st.findSk pk_i with
      | none =>
          rw [h1] at hmem
          have hst' := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hmem)
          dsimp only at hst'
          subst hst'
          exact ⟨hkeys, hlen, hch⟩
      | some sk_i =>
          rw [h1] at hmem
          by_cases h2 : st.hasPk pk_j = true
          · simp only [h2, ↓reduceIte, ProbComp.eval_pure] at hmem
            obtain ⟨_, _, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
            have hst' := congrArg Prod.snd heq
            dsimp only at hst'
            subst hst'
            exact ⟨hkeys, hlen, hch⟩
          · have h2f : st.hasPk pk_j = false := Bool.eq_false_iff.mpr h2
            simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hmem
            have hst' := congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).mp hmem)
            dsimp only at hst'
            subst hst'
            exact ⟨hkeys, hlen, hch⟩

/-- **Step B (Single-step simulation lemma)**: for every MSS query and invariant state `st`,
running real `mssOracle` then `relateState` has the exact same joint distribution as running
`relateState` then `mssFlagOraclePMF`. -/
theorem mssOracle_step_simulation (P : KAPREParams) (qSk : ℕ) (a : (ZMod P.B.p)ˣ) :
    ∀ (q : MSSQuery (kapreScheme P)) (st : PREOracleState (kapreScheme P)),
      ValidMSSState P st →
      (mssOracle (kapreScheme P) () q st).bind
          (fun x => (relateState P qSk a x.2).map (x.1, ·)) =
        (relateState P qSk a st).bind (mssFlagOraclePMF P qSk a q) := by
  intro q st ⟨hkeys, _, hch⟩
  cases q with
  | pk i =>
      rw [mssOracle_pk]
      dsimp only [relateState, mssFlagOraclePMF, mssSimOraclePMF, mssSimOracleComp]
      simp only [PMF.bind_map, PMF.map_bind, Function.comp_def, relateEntries_append,
        relateEntries, PMF.pure_map]
      rw [keyGenAlgo_eval]
      simp only [PMF.bind_bind, PMF.pure_bind]
      have hlhs :
          ((PMF.uniformOfFintype (ZMod P.B.p)ˣ).bind fun a1 =>
            (PMF.uniformOfFintype (ZMod P.B.p)).bind fun a2 =>
              (PMF.uniformOfFintype (ZMod P.B.p)).bind fun a3 =>
                (relateEntries P qSk a st.keys).bind fun es =>
                  (PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
                    PMF.pure ((pkOfSk P ⟨a1, a2, a3⟩),
                      ({ entries := es ++
                           [mkSimEntry P qSk a (pkOfSk P ⟨a1, a2, a3⟩) ⟨a1, a2, a3⟩ c],
                         corrupted := st.corrupted,
                         aborted := isAbortedList st.corrupted
                           (es ++ [mkSimEntry P qSk a (pkOfSk P ⟨a1, a2, a3⟩) ⟨a1, a2, a3⟩ c]) } :
                        MSSSimState P qSk))) =
          ((relateEntries P qSk a st.keys).bind fun es =>
            (PMF.uniformOfFintype (Fin (qSk + 1))).bind fun c =>
              (PMF.uniformOfFintype (ZMod P.B.p)ˣ).bind fun a1 =>
                (PMF.uniformOfFintype (ZMod P.B.p)).bind fun a2 =>
                  (PMF.uniformOfFintype (ZMod P.B.p)).bind fun a3 =>
                    PMF.pure ((pkOfSk P ⟨a1, a2, a3⟩),
                      ({ entries := es ++
                           [mkSimEntry P qSk a (pkOfSk P ⟨a1, a2, a3⟩) ⟨a1, a2, a3⟩ c],
                         corrupted := st.corrupted,
                         aborted := isAbortedList st.corrupted
                           (es ++ [mkSimEntry P qSk a (pkOfSk P ⟨a1, a2, a3⟩) ⟨a1, a2, a3⟩ c]) } :
                        MSSSimState P qSk))) := by
        conv_lhs => arg 2; ext a1; arg 2; ext a2; rw [PMF.bind_comm]
        conv_lhs => arg 2; ext a1; rw [PMF.bind_comm]
        rw [PMF.bind_comm]
        congr 1; funext es
        conv_lhs => arg 2; ext a1; arg 2; ext a2; rw [PMF.bind_comm]
        conv_lhs => arg 2; ext a1; rw [PMF.bind_comm]
        rw [PMF.bind_comm]
      rw [hlhs]
      refine congrArg (PMF.bind _) (funext fun es => ?_)
      dsimp only [mssFlagOraclePMF, mssSimOraclePMF, mssSimOracleComp]
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
      refine congrArg (PMF.bind _) (funext fun c => ?_)
      by_cases hc : c.val = 0
      · have hbij : Function.Bijective (fun x1 : (ZMod P.B.p)ˣ => a * x1) :=
          (Equiv.mulLeft a).bijective
        refine (Cslib.Probability.PMF.uniformOfFintype_bind_bijective hbij fun x1 => ?_).symm
        refine congrArg (PMF.bind _) (funext fun a2 => ?_)
        refine congrArg (PMF.bind _) (funext fun a3 => ?_)
        have hpk : pkOfSk P ⟨a * x1, a2, a3⟩ =
            ⟨(x1 : ZMod P.B.p) • ((a : ZMod P.B.p) • P.B.g), a2 • P.B.g,
              DeltaVec.ofScalar P.B P.n a3⟩ := by
          refine PublicKey.ext ?_ (pkOfSk_pk2 P _) (pkOfSk_delta P _)
          simp only [pkOfSk_pk1, Units.val_mul, smul_smul, mul_comm]
        have hent : mkSimEntry P qSk a (pkOfSk P ⟨a * x1, a2, a3⟩) ⟨a * x1, a2, a3⟩ c =
            ⟨⟨(x1 : ZMod P.B.p) • ((a : ZMod P.B.p) • P.B.g), a2 • P.B.g,
              DeltaVec.ofScalar P.B P.n a3⟩, c, x1, a2, a3⟩ := by
          simp only [mkSimEntry, hc, ↓reduceIte, inv_mul_cancel_left, hpk]
        rw [isAbortedList_append_singleton, hent, hpk]
        simp only [hc, ↓reduceIte, MSSSimState.findEntry, findEntryList]
      · refine congrArg (PMF.bind _) (funext fun x1 => ?_)
        refine congrArg (PMF.bind _) (funext fun a2 => ?_)
        refine congrArg (PMF.bind _) (funext fun a3 => ?_)
        have hpk : pkOfSk P ⟨x1, a2, a3⟩ =
            ⟨(x1 : ZMod P.B.p) • P.B.g, a2 • P.B.g, DeltaVec.ofScalar P.B P.n a3⟩ := rfl
        have hent : mkSimEntry P qSk a (pkOfSk P ⟨x1, a2, a3⟩) ⟨x1, a2, a3⟩ c =
            ⟨⟨(x1 : ZMod P.B.p) • P.B.g, a2 • P.B.g, DeltaVec.ofScalar P.B P.n a3⟩,
              c, x1, a2, a3⟩ := by
          simp only [mkSimEntry, hc, ↓reduceIte, hpk]
        rw [isAbortedList_append_singleton, hent, hpk]
        simp only [hc, ↓reduceIte, MSSSimState.findEntry, findEntryList]
  | sk pk =>
      rw [mssOracle_sk_of_none _ _ _ _ hch]
      dsimp only [relateState, mssFlagOraclePMF]
      simp only [PMF.pure_bind, PMF.map, Function.comp_def, PMF.bind_bind]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun es hes => ?_
      have hmap := relateEntries_support_map P qSk a st.keys es hes
      have hfind := findEntryList_eq_of_map hmap pk
      have hfind_st : (findEntryList es pk).map (SimEntry.realSk a) = st.findSk pk := hfind
      dsimp only [mssFlagOraclePMF, MSSSimState.findEntry]
      let stNoAb : MSSSimState P qSk :=
        { entries := es, corrupted := pk :: st.corrupted,
          aborted := isAbortedList st.corrupted es }
      let stAb : MSSSimState P qSk :=
        { entries := es, corrupted := pk :: st.corrupted, aborted := true }
      change PMF.pure (st.findSk pk,
        ({ entries := es, corrupted := pk :: st.corrupted,
           aborted := isAbortedList (pk :: st.corrupted) es } : MSSSimState P qSk)) =
        match findEntryList es pk with
        | none => PMF.pure (none, stNoAb)
        | some e => if e.coin.val = 0 then
            PMF.pure (some (e.realSk a), stAb)
          else PMF.pure (some (e.realSk a), stNoAb)
      cases hfe : findEntryList es pk with
      | none =>
          rw [hfe] at hfind_st
          have hsk : st.findSk pk = none := hfind_st.symm
          rw [hsk, isAbortedList_cons, hfe]
          rfl
      | some e =>
          rw [hfe] at hfind_st
          have hsk : st.findSk pk = some (e.realSk a) := hfind_st.symm
          rw [hsk, isAbortedList_cons, hfe]
          by_cases hc : e.coin.val = 0 <;> simp [hc, stAb, stNoAb]
  | rk S pk_i pk_j =>
      rw [mssOracle_rk_of_none _ _ _ _ _ _ hch]
      dsimp only [relateState, mssFlagOraclePMF, mssSimOraclePMF, mssSimOracleComp]
      cases hskI : st.findSk pk_i with
      | none =>
          simp only [PMF.pure_bind, PMF.map, Function.comp_def, PMF.bind_bind]
          refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun es hes => ?_
          have hmap := relateEntries_support_map P qSk a st.keys es hes
          have hfindI : (findEntryList es pk_i).map (SimEntry.realSk a) = st.findSk pk_i :=
            findEntryList_eq_of_map hmap pk_i
          rw [hskI] at hfindI
          have hfeI : findEntryList es pk_i = none := by
            cases h : findEntryList es pk_i with
            | none => rfl
            | some _ => rw [h] at hfindI; simp at hfindI
          change _ = ProbComp.eval (match findEntryList es pk_i, findEntryList es pk_j with
            | some e_i, some e_j => _
            | _, _ => _)
          rw [hfeI, ProbComp.eval_pure]
      | some sk_i =>
          by_cases hhasJ : st.hasPk pk_j = true
          · simp only [hhasJ, ↓reduceIte, ProbComp.eval_pure, PMF.pure_bind,
              PMF.map, Function.comp_def, PMF.bind_bind]
            refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun es hes => ?_
            have hmap := relateEntries_support_map P qSk a st.keys es hes
            have hfindI : (findEntryList es pk_i).map (SimEntry.realSk a) = st.findSk pk_i :=
              findEntryList_eq_of_map hmap pk_i
            have hfindJ : (findEntryList es pk_j).map (SimEntry.realSk a) = st.findSk pk_j :=
              findEntryList_eq_of_map hmap pk_j
            rw [hskI] at hfindI
            obtain ⟨e_i, he_i, hski_eq⟩ : ∃ e_i, findEntryList es pk_i = some e_i ∧
                e_i.realSk a = sk_i := by
              cases h : findEntryList es pk_i with
              | none => rw [h] at hfindI; simp at hfindI
              | some e => rw [h] at hfindI; exact ⟨e, rfl, Option.some.inj hfindI⟩
            obtain ⟨sk_j, hskJ⟩ : ∃ sk_j, st.findSk pk_j = some sk_j :=
              Option.isSome_iff_exists.mp hhasJ
            rw [hskJ] at hfindJ
            obtain ⟨e_j, he_j, _⟩ : ∃ e_j, findEntryList es pk_j = some e_j ∧
                e_j.realSk a = sk_j := by
              cases h : findEntryList es pk_j with
              | none => rw [h] at hfindJ; simp at hfindJ
              | some e => rw [h] at hfindJ; exact ⟨e, rfl, Option.some.inj hfindJ⟩
            have he_j_mem := findEntryList_mem_of_some he_j
            have hpkj_mem : (e_j.pk, e_j.realSk a) ∈ st.keys := by
              rw [← hmap]
              exact List.mem_map_of_mem he_j_mem.1
            have hpk_j_val : e_j.pk = pkOfSk P (e_j.realSk a) := hkeys _ hpkj_mem
            change _ = ProbComp.eval (match findEntryList es pk_i, findEntryList es pk_j with
              | some e_i, some e_j => _
              | _, _ => _)
            rw [he_i, he_j, ProbComp.eval_pure,
              simReKeyGen_eq_reKeyGenDet P qSk a S e_i e_j hpk_j_val, hski_eq, he_j_mem.2]
          · have hhasJf : st.hasPk pk_j = false := Bool.eq_false_iff.mpr hhasJ
            simp only [hhasJf, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.map,
              Function.comp_def, PMF.bind_bind]
            refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun es hes => ?_
            have hmap := relateEntries_support_map P qSk a st.keys es hes
            have hfindJ : (findEntryList es pk_j).map (SimEntry.realSk a) = st.findSk pk_j :=
              findEntryList_eq_of_map hmap pk_j
            have hskJ : st.findSk pk_j = none := by
              cases h : st.findSk pk_j with
              | none => rfl
              | some _ =>
                  exfalso
                  exact hhasJ (by rw [PREOracleState.hasPk_eq_isSome_findSk, h]; rfl)
            rw [hskJ] at hfindJ
            have hfeJ : findEntryList es pk_j = none := by
              cases h : findEntryList es pk_j with
              | none => rfl
              | some _ => rw [h] at hfindJ; simp at hfindJ
            change _ = ProbComp.eval (match findEntryList es pk_i, findEntryList es pk_j with
              | some e_i, some e_j => _
              | _, _ => _)
            cases findEntryList es pk_i <;> rw [hfeJ, ProbComp.eval_pure]

end Papers.arxiv_2410_08120
