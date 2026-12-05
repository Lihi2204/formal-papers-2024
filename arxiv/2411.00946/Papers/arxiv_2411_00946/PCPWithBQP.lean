module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.OracleSimulation
public import Papers.arxiv_2411_00946.QCPCPEquiv
public import Papers.arxiv_2411_00946.QCPCPToPCPWithBQP
public import CslibFrontier.Computability.Complexity.Classes.PCP.Robustness

import Papers.arxiv_2411_00946.BQOperator
import Papers.arxiv_2411_00946.BQOracleContainment
import Papers.arxiv_2411_00946.ClassicalToQuantumQuery
import Papers.arxiv_2411_00946.QCPCPReduction
import Papers.arxiv_2411_00946.RoundedMLPTP
import CslibFrontier.Computability.PCP.Completeness
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternative Characterization `QCPCP_Q[O(1)] = PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP}`

Formalizes Direction 2 (`PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP} ⊆ QCPCP[O(1)]`),
`prop:alt_charac` (`main.tex:787`), and `cor:QCPCP_ULB` (`main.tex:839`):

```
QCPCP_Q[O(1)] = PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP}
PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP} ⊆ QCPCP[O(1)] ⊆ BQP^{PCP_{2/3, 1/3}[O(log n), O(1)]}
```

## Main results

* `Papers.arxiv_2411_00946.PCPWithBQPOracle_subset_QCPCP_const`:
  `PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP} ⊆ QCPCP[O(1)]`.
* `Papers.arxiv_2411_00946.prop_alt_charac`: `prop:alt_charac` (`main.tex:787`).
* `Papers.arxiv_2411_00946.cor_QCPCP_ULB`: `cor:QCPCP_ULB` (`main.tex:839`).
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators

/-! ### Direction 2: `PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP} ⊆ QCPCP[O(1)]` -/

/-- Helper: `((l.map f).getD (l.idxOf a) d) = f a` whenever `a ∈ l`. -/
private theorem getD_map_idxOf {α β : Type*} [BEq α] [LawfulBEq α] (l : List α) (f : α → β)
    (d : β) {a : α} (ha : a ∈ l) : (l.map f).getD (l.idxOf a) d = f a := by
  have hlt : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr ha
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_idxOf hlt]

/-- **Direction 2 of `prop:alt_charac`**:
`PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP} ⊆ QCPCP[O(1)]`. -/
theorem PCPWithBQPOracle_subset_QCPCP_const :
    PCPWithBQPOracle ⊆ ⋃ q : ℕ, QCPCP (fun _ => q) (fun _ => 2 / 3) (fun _ => 1 / 3) := by
  rintro A ⟨P, hP, V, p_proof, c_r, c_q, hVpt, hV⟩
  let rCap (n : ℕ) : ℕ := c_r * (n + 1)
  have hrCap_pt : ComputableInPolyTime rCap encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (.const c_r)
      (ComputableInPolyTime.unary_add' .id' (.const 1))
  have hrCap_mono : Monotone rCap := fun a b hab =>
    Nat.mul_le_mul_left c_r (Nat.add_le_add_right hab 1)
  have hcoins_le_rCap (x : List Bool) : V.coins x ≤ rCap x.length :=
    (hV.coins_le x).trans (Nat.mul_le_mul_left c_r
      (Nat.add_le_add_right (Nat.log_le_self 2 x.length) 1))
  have hr_u : ComputableInPolyTime V.coins encBits encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hVpt.coins
      (hrCap_pt.comp ComputableInPolyTime.length_bits) hcoins_le_rCap
  have htwo_pow_bd : PolyBounded (fun x : List Bool => (encBits x).length)
      (fun x => 2 ^ V.coins x) := by
    refine PolyBounded.of_forall_le (2 ^ c_r) c_r fun x => ?_
    have h1 : V.coins x ≤ c_r * (Nat.log 2 x.length + 1) := hV.coins_le x
    have h2 : 2 ^ (Nat.log 2 x.length + 1) ≤ 2 * (x.length + 1) := by
      have := Nat.pow_log_le_self 2 (Nat.succ_ne_zero x.length)
      have hmono : Nat.log 2 x.length ≤ Nat.log 2 (x.length + 1) :=
        Nat.log_mono_right (Nat.le_succ _)
      calc 2 ^ (Nat.log 2 x.length + 1) = 2 * 2 ^ Nat.log 2 x.length := by rw [pow_succ']
        _ ≤ 2 * 2 ^ Nat.log 2 (x.length + 1) :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hmono)
        _ ≤ 2 * (x.length + 1) := Nat.mul_le_mul_left 2 this
    calc 2 ^ V.coins x ≤ 2 ^ (c_r * (Nat.log 2 x.length + 1)) := Nat.pow_le_pow_right (by omega) h1
      _ = (2 ^ (Nat.log 2 x.length + 1)) ^ c_r := by rw [pow_mul']
      _ ≤ (2 * (x.length + 1)) ^ c_r := Nat.pow_le_pow_left h2 c_r
      _ = 2 ^ c_r * (x.length + 1) ^ c_r := mul_pow _ _ _
  have henum_pt : ComputableInPolyTime (fun x : List Bool => enumList (V.coins x))
      encBits (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hr_u htwo_pow_bd
  -- Build a deterministic oracle program `buildTable : List Bool → WordQueryComp Unit (List Bool)`
  -- computing the entire query+verdict table across all `ρ ∈ enumList (V.coins x)` and
  -- `a ∈ enumList c_q`, capping `ρ` to `rCap x.length` so `mapM_with_of_bounded_output` applies.
  let encRow := encPair (encList encNat) encBits
  let encTab := encList encRow
  let buildRowCore (p : List Bool × List Bool) : WordQueryComp Unit (List ℕ × List Bool) := do
    let is ← V.queries p
    let is' := is.take c_q
    let verds ← (enumList c_q).mapM fun a => V.verdict (p, a.take is'.length)
    pure (is', verds)
  let buildRow (x ρ : List Bool) : WordQueryComp Unit (List ℕ × List Bool) :=
    buildRowCore (x, ρ.take (rCap x.length))
  let buildTable (x : List Bool) : WordQueryComp Unit (List Bool) :=
    encTab <$> (enumList (V.coins x)).mapM (buildRow x)
  have hbuild_ppt : IsOraclePPTOn encBits encBits
      (fun x => OracleComp.interpret ProbOracleComp.query (buildTable x)) := by
    have hrowCore_ppt : IsOraclePPTOn (encPair encBits encBits) encRow
        (fun p => OracleComp.interpret ProbOracleComp.query (buildRowCore p)) := by
      have hq_take : IsOraclePPTOn (encPair encBits encBits) (encList encNat)
          (fun p => List.take c_q <$> OracleComp.interpret ProbOracleComp.query (V.queries p)) :=
        hVpt.queries.map (ComputableInPolyTime.listTakeWithInput .id' (.const c_q))
      have hverds_ppt : IsOraclePPTOn (encPair (encPair encBits encBits) (encList encNat)) encBits
          (fun q => (enumList c_q).mapM fun a =>
            OracleComp.interpret ProbOracleComp.query (V.verdict (q.1, a.take q.2.length))) := by
        have hlist_pt : ComputableInPolyTime
            (fun _ : (List Bool × List Bool) × List ℕ => enumList c_q)
            (encPair (encPair encBits encBits) (encList encNat)) (encList encBits) :=
          .const (enumList c_q)
        have hbody_ppt : IsOraclePPTOn
            (encPair (encPair (encPair encBits encBits) (encList encNat)) encBits) encBool
            (Function.uncurry fun q a => OracleComp.interpret ProbOracleComp.query
              (V.verdict (q.1, a.take q.2.length))) :=
          hVpt.verdict.preprocess
            (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
              (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _)
                ((ComputableInPolyTime.length_list encNat).comp
                  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))))
        have hm := IsOraclePPTOn.mapM_with_of_bounded_output [] hlist_pt hbody_ppt (.const 1)
          fun _ _ b _ => by cases b <;> decide
        exact (hm.map ComputableInPolyTime.listToBits).congr fun _ _ _ _ => by simp
      have hbind := hq_take.bind_with
        (second := fun p is' => (fun verds => (is', verds)) <$>
          (enumList c_q).mapM fun a =>
            OracleComp.interpret ProbOracleComp.query (V.verdict (p, a.take is'.length)))
        (hverds_ppt.map_with (((ComputableInPolyTime.snd _ _).comp (.fst _ _)).prod (.snd _ _)))
      refine hbind.congr fun p State oracle s => ?_
      dsimp only [buildRowCore]
      simp only [OracleComp.interpret_bind, OracleComp.interpret_pure, interpret_prob_mapM,
        map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
      rfl
    have hrow_ppt : IsOraclePPTOn (encPair encBits encBits) encRow
        (fun p => OracleComp.interpret ProbOracleComp.query (buildRow p.1 p.2)) :=
      hrowCore_ppt.preprocess
        ((ComputableInPolyTime.fst _ _).prod
          (ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _)
            (hrCap_pt.comp (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst _ _)))))
    obtain ⟨Cr, Dr, hCr⟩ := hrowCore_ppt.length_le
    let rowBound (x : List Bool) : ℕ := Cr * (2 * x.length + 1 + rCap x.length + 1) ^ Dr
    have hbase_pt : ComputableInPolyTime (fun x : List Bool => 2 * x.length + 1 + rCap x.length + 1)
        encBits encUnary := by
      have hn := ComputableInPolyTime.length_bits
      have hr := hrCap_pt.comp hn
      fun_prop
    have hpow_pt (k : ℕ) : ComputableInPolyTime
        (fun x : List Bool => (2 * x.length + 1 + rCap x.length + 1) ^ k) encBits encUnary := by
      induction k with
      | zero => simpa using ComputableInPolyTime.const (encIn := encBits) (encOut := encUnary) 1
      | succ k ih =>
        exact (ComputableInPolyTime.unary_mul' ih hbase_pt).of_enc_eq fun x =>
          congrArg encUnary (pow_succ _ _)
    have hrowBound_pt : ComputableInPolyTime rowBound encBits encUnary :=
      ComputableInPolyTime.unary_mul' (.const Cr) (hpow_pt Dr)
    have htab_ppt := IsOraclePPTOn.mapM_with_of_bounded_output [] henum_pt hrow_ppt hrowBound_pt
      fun x ρ r hr => by
        obtain ⟨State, oracle, s, s', hrun⟩ :=
          (ProbOracleComp.mem_support_iff_exists (hne := fun _ => ⟨[]⟩)).mp hr
        rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
        have hle := hCr (x, ρ.take (rCap x.length)) State oracle s s' r hrun
        have hlen_in : (encPair encBits encBits (x, ρ.take (rCap x.length))).length + 1 ≤
            2 * x.length + 1 + rCap x.length + 1 := by
          rw [length_encPair, encBits_apply, encBits_apply]
          dsimp only
          have := List.length_take_le (rCap x.length) ρ
          omega
        exact hle.trans (Nat.mul_le_mul_left Cr (Nat.pow_le_pow_left hlen_in Dr))
    refine (htab_ppt.map (ComputableInPolyTime.of_eq (f := encTab) (encOut := encBits)
      fun _ => rfl)).congr fun x State oracle s => ?_
    dsimp only [buildTable]
    rw [OracleComp.interpret_map, interpret_prob_mapM]
  -- Simulate `buildTable` against `P` with error `ε = 1 / 10`.
  obtain ⟨Sim, dec, hSimo, hSimp, hdec_pt, hSim_good⟩ :=
    exists_sim_polyTimeOracleProgram hbuild_ppt hP (ε := 1 / 10) (by norm_num)
  -- Build the non-adaptive `c_q`-query `QCPCP_{3/5, 13/30}` verifier `W` for `A`.
  let S_samp := Sim.bindPair (UniformDualOracleCircuit.ofUniformBits rCap hrCap_pt)
  let decTab (z : List Bool) : List (List ℕ × List Bool) :=
    (Decoder.list (Decoder.pair (Decoder.list Decoder.nat) Decoder.bits)).decode (dec z)
  have hdecTab_pt : ComputableInPolyTime decTab encBits encTab :=
    (Decoder.list (Decoder.pair (Decoder.list Decoder.nat) Decoder.bits)).computableInPolyTime.comp
      hdec_pt
  let decRow (u : List Bool × List Bool) : List ℕ × List Bool :=
    let p := (Decoder.pair Decoder.bits Decoder.bits).decode u.2
    let tab := decTab p.1
    let ρ := p.2.take (V.coins u.1)
    tab.getD ((enumList (V.coins u.1)).idxOf ρ) ([], [])
  have hdecRow_pt : ComputableInPolyTime decRow (encPair encBits encBits) encRow := by
    have hx := ComputableInPolyTime.fst encBits encBits
    have hs := ComputableInPolyTime.snd encBits encBits
    have hp := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp hs
    have htab := hdecTab_pt.comp ((ComputableInPolyTime.fst _ _).comp hp)
    have hρ := ComputableInPolyTime.bitsTakeWithInput
      ((ComputableInPolyTime.snd _ _).comp hp) (hr_u.comp hx)
    have hidx := (ComputableInPolyTime.idxOf encBits).comp ((henum_pt.comp hx).prod hρ)
    exact (ComputableInPolyTime.listGetDWithInput htab hidx ([], [])).of_enc_eq fun u => by
      dsimp only [decRow, Function.comp_apply]
      congr 2; simp only [List.idxOf]; congr 1; funext _; simp
  let decIdx (u : List Bool × List Bool) : List ℕ := (decRow u).1.take c_q
  have hdecIdx_pt : ComputableInPolyTime decIdx (encPair encBits encBits) (encList encNat) :=
    ComputableInPolyTime.listTakeWithInput
      ((ComputableInPolyTime.fst _ _).comp hdecRow_pt) (.const c_q)
  let verFn (v : List Bool) : Bool :=
    let q := (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode v
    let verds := (decRow q.1).2
    let a := (q.2 ++ List.replicate c_q false).take c_q
    verds.getD ((enumList c_q).idxOf a) false
  have hverFn_pt : ComputableInPolyTime verFn encBits encBool := by
    have hq := (Decoder.pair (Decoder.pair Decoder.bits Decoder.bits)
      Decoder.bits).computableInPolyTime
    have hverds := (ComputableInPolyTime.snd _ _).comp
      (hdecRow_pt.comp ((ComputableInPolyTime.fst _ _).comp hq))
    have ha := ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsAppend ((ComputableInPolyTime.snd _ _).comp hq)
        (.const (List.replicate c_q false)))
      (.const c_q)
    have hidx := (ComputableInPolyTime.idxOf encBits).comp
      ((ComputableInPolyTime.const (enumList c_q)).prod ha)
    exact (ComputableInPolyTime.bitsGetDWithInput hverds hidx false).of_enc_eq fun v => by
      dsimp only [verFn, Function.comp_apply]
      congr 2; simp only [List.idxOf]; congr 1; funext _; simp
  obtain ⟨verCirc, hVero, hVerp, hVerOut, hVerAcc⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeBool hverFn_pt
  let W : NonAdaptiveQCPCPVerifier (fun n => p_proof.eval n) (fun _ => c_q) := {
    sampler := S_samp
    sampler_proofFree := UniformDualOracleCircuit.isProofFree_bindPair hSimp
      (UniformDualOracleCircuit.isProofFree_ofUniformBits rCap hrCap_pt)
    decodeIndices := decIdx
    computableInPolyTime_decodeIndices := hdecIdx_pt
    indices_length_le := fun x r => List.length_take_le c_q _
    verifier := verCirc
    verifier_proofFree := hVerp
    verifier_outLen_pos := fun n => by rw [(hVerOut n).2]; omega
  }
  have hW_samp_of : W.sampler.IsOracleFree :=
    UniformDualOracleCircuit.isOracleFree_bindPair hSimo
      (UniformDualOracleCircuit.isOracleFree_ofUniformBits rCap hrCap_pt)
  classical
  -- Express `W.acceptProb ∅ y x` as a finite expectation over `z ∈ {0, 1}^{Sim.outLen |x|}`
  -- and `ρ_pad ∈ enumList R_u`.
  have hW_accept (x y : List Bool) :
      let m := Sim.outLen x.length
      let R_u := rCap (2 * x.length + 1 + m)
      let innerAvg (z : List Bool) : ℝ :=
        ((2 : ℝ) ^ R_u)⁻¹ * ((enumList R_u).map fun ρ_pad =>
          if verFn (encPair (encPair encBits encBits) encBits
              ((x, encPair encBits encBits (z, ρ_pad)),
                (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false))
          then (1 : ℝ) else 0).sum
      W.acceptProb ∅ y x =
        ∑ z ∈ Finset.univ.image (fun f : Fin m → Bool => List.ofFn f),
          (Sim.outputDist ∅ [] x z).toReal * innerAvg z := by
    let m := Sim.outLen x.length
    let uLen := 2 * x.length + 1 + m
    let R_u := rCap uLen
    let innerAvg (z : List Bool) : ℝ :=
      ((2 : ℝ) ^ R_u)⁻¹ * ((enumList R_u).map fun ρ_pad =>
        if verFn (encPair (encPair encBits encBits) encBits
            ((x, encPair encBits encBits (z, ρ_pad)),
              (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false))
        then (1 : ℝ) else 0).sum
    let zImg : Finset (List Bool) := Finset.univ.image (fun f : Fin m → Bool => List.ofFn f)
    let rImg : Finset (List Bool) := Finset.univ.image (fun f : Fin R_u → Bool => List.ofFn f)
    let pairImg : Finset (List Bool) :=
      (zImg ×ˢ rImg).image fun p => encPair encBits encBits p
    have hz_mem (z : List Bool) : z ∈ zImg ↔ z.length = m := by
      simp only [zImg, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f, rfl⟩; simp
      · intro hl; exact ⟨fun i => z[i.1]'(by omega),
          List.ext_getElem (by simp [hl]) fun i _ _ => by simp⟩
    have hr_mem (ρ : List Bool) : ρ ∈ rImg ↔ ρ.length = R_u := by
      simp only [rImg, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨f, rfl⟩; simp
      · intro hl; exact ⟨fun i => ρ[i.1]'(by omega),
          List.ext_getElem (by simp [hl]) fun i _ _ => by simp⟩
    have hdist_val (r : List Bool) :
        S_samp.outputDist ∅ [] x r =
          if ∃ p ∈ zImg ×ˢ rImg, encPair encBits encBits p = r then
            let p := (Decoder.pair Decoder.bits Decoder.bits).decode r
            Sim.outputDist ∅ [] x p.1 * ((2 : ENNReal) ^ R_u)⁻¹
          else 0 := by
      dsimp only [S_samp]
      rw [UniformDualOracleCircuit.outputDist_bindPair, PMF.bind_apply]
      by_cases hex : ∃ p ∈ zImg ×ˢ rImg, encPair encBits encBits p = r
      · obtain ⟨⟨z₀, ρ₀⟩, hp, rfl⟩ := hex
        have hz₀ : z₀.length = m := (hz_mem z₀).mp (Finset.mem_product.mp hp).1
        have hρ₀ : ρ₀.length = R_u := (hr_mem ρ₀).mp (Finset.mem_product.mp hp).2
        rw [ite_eq_left ⟨(z₀, ρ₀), hp, rfl⟩,
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
        rw [tsum_eq_single z₀]
        · rw [PMF.map_apply, tsum_eq_single ρ₀]
          · rw [ite_eq_left rfl, UniformDualOracleCircuit.outputDist_ofUniformBits]
            have hulen : (encPair encBits encBits (x, z₀)).length = uLen := by
              simp [encBits_apply, hz₀, uLen]
            rw [hulen, ite_eq_left hρ₀]
          · intro ρ' hρ'
            exact ite_eq_right fun heq =>
              hρ' (congrArg Prod.snd ((encPair encBits encBits).injective heq.symm))
        · intro z' hz'
          by_cases hzs : z' ∈ (Sim.outputDist ∅ [] x).support
          · rw [PMF.map_apply]
            have hzero : (∑' ρ' : List Bool,
                @ite ENNReal (encPair encBits encBits (z₀, ρ₀) = encPair encBits encBits (z', ρ'))
                  (Classical.propDecidable _)
                  ((UniformDualOracleCircuit.ofUniformBits rCap hrCap_pt).outputDist ∅ []
                    (encPair encBits encBits (x, z')) ρ') 0) = 0 := by
              rw [tsum_eq_zero_iff]
              intro ρ'
              exact ite_eq_right fun heq =>
                hz' (congrArg Prod.fst ((encPair encBits encBits).injective heq.symm))
            rw [hzero, mul_zero]
          · rw [(PMF.apply_eq_zero_iff _ _).mpr hzs, zero_mul]
      · rw [ite_eq_right hex, tsum_eq_zero_iff]
        intro z'
        by_cases hzs : z' ∈ (Sim.outputDist ∅ [] x).support
        · have hz'len : z'.length = m := Sim.length_of_mem_support_outputDist ∅ [] x hzs
          rw [PMF.map_apply]
          have hzero : (∑' ρ' : List Bool,
              @ite ENNReal (r = encPair encBits encBits (z', ρ')) (Classical.propDecidable _)
                ((UniformDualOracleCircuit.ofUniformBits rCap hrCap_pt).outputDist ∅ []
                  (encPair encBits encBits (x, z')) ρ') 0) = 0 := by
            rw [tsum_eq_zero_iff]
            intro ρ'
            split_ifs with heq
            · rw [UniformDualOracleCircuit.outputDist_ofUniformBits]
              have hulen : (encPair encBits encBits (x, z')).length = uLen := by
                simp [encBits_apply, hz'len, uLen]
              rw [hulen]
              split_ifs with hρ'len
              · exact absurd ⟨(z', ρ'), Finset.mem_product.mpr
                  ⟨(hz_mem z').mpr hz'len, (hr_mem ρ').mpr hρ'len⟩, heq.symm⟩ hex
              · rfl
            · rfl
          rw [hzero, mul_zero]
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hzs, zero_mul]
    rw [NonAdaptiveQCPCPVerifier.acceptProb_eq_tsum]
    dsimp only [W]
    rw [tsum_eq_sum (s := pairImg)]
    · rw [Finset.sum_image fun p₁ _ p₂ _ h => (encPair encBits encBits).injective h,
        Finset.sum_product]
      refine Finset.sum_congr rfl fun z hz => ?_
      have hsum_r : (∑ ρ_pad ∈ rImg,
          (S_samp.outputDist ∅ [] x (encPair encBits encBits (z, ρ_pad))).toReal *
            verCirc.acceptProb ∅ [] (encPair (encPair encBits encBits) encBits
              ((x, encPair encBits encBits (z, ρ_pad)),
                (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false))) =
          (Sim.outputDist ∅ [] x z).toReal * ((2 : ℝ) ^ R_u)⁻¹ *
            ∑ ρ_pad ∈ rImg,
              if verFn (encPair (encPair encBits encBits) encBits
                  ((x, encPair encBits encBits (z, ρ_pad)),
                    (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false))
              then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ_pad hρ_pad => ?_
        rw [hdist_val (encPair encBits encBits (z, ρ_pad)),
          ite_eq_left ⟨(z, ρ_pad), Finset.mem_product.mpr ⟨hz, hρ_pad⟩, rfl⟩,
          (Decoder.pair Decoder.bits Decoder.bits).decode_enc,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
          hVerAcc]
      rw [hsum_r, mul_assoc]
      congr 1; congr 1
      have hlist_sum : ((enumList R_u).map fun ρ_pad =>
            if verFn (encPair (encPair encBits encBits) encBits
                ((x, encPair encBits encBits (z, ρ_pad)),
                  (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false))
            then (1 : ℝ) else 0).sum =
          ∑ ρ_pad ∈ (enumList R_u).toFinset,
            if verFn (encPair (encPair encBits encBits) encBits
                ((x, encPair encBits encBits (z, ρ_pad)),
                  (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false))
            then (1 : ℝ) else 0 := by
        have hnd : (enumList R_u).Nodup := by
          rw [enumList_eq_ofFn]
          exact List.nodup_ofFn.mpr fun _ _ h =>
            (equivFin R_u).symm.injective (List.ofFn_injective h)
        rw [← List.sum_toFinset _ hnd]
      rw [hlist_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ρ; rw [List.mem_toFinset, mem_enumList, hr_mem]
    · intro r hr
      have h0 : S_samp.outputDist ∅ [] x r = 0 := by
        rw [hdist_val r, ite_eq_right]
        rintro ⟨p, hp, rfl⟩
        exact hr (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      rw [h0, ENNReal.toReal_zero, zero_mul]
  -- On every good `z` matching admissible oracle `O`, `innerAvg z = V.acceptProb O x y`.
  have hinner_good (x y z : List Bool) (O : Set (List Bool))
      (hO : P.yes ⊆ O ∧ Disjoint O P.no)
      (hdec_z : dec z = OracleComp.interpret (m := Id) (languageOracle O) (buildTable x)) :
      let m := Sim.outLen x.length
      let R_u := rCap (2 * x.length + 1 + m)
      ((2 : ℝ) ^ R_u)⁻¹ * ((enumList R_u).map fun ρ_pad =>
        if verFn (encPair (encPair encBits encBits) encBits
            ((x, encPair encBits encBits (z, ρ_pad)),
              (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false))
        then (1 : ℝ) else 0).sum = V.acceptProb O x y := by
    intro m R_u
    have hcoins_le_Ru : V.coins x ≤ R_u :=
      (hcoins_le_rCap x).trans (hrCap_mono (by omega))
    have htab_eq : decTab z =
        (enumList (V.coins x)).map fun ρ =>
          OracleComp.interpret (m := Id) (languageOracle O) (buildRow x ρ) := by
      dsimp only [decTab]
      rw [hdec_z]
      dsimp only [buildTable]
      rw [OracleComp.interpret_map, interpret_id_mapM]
      exact (Decoder.list (Decoder.pair (Decoder.list Decoder.nat) Decoder.bits)).decode_enc _
    have hpt (ρ_pad : List Bool) (hρ_pad : ρ_pad ∈ enumList R_u) :
        verFn (encPair (encPair encBits encBits) encBits
            ((x, encPair encBits encBits (z, ρ_pad)),
              (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false)) =
          V.accepts O x y (ρ_pad.take (V.coins x)) := by
      set ρ := ρ_pad.take (V.coins x)
      have hρ_len : ρ.length = V.coins x := by
        rw [List.length_take, mem_enumList.mp hρ_pad, Nat.min_eq_left hcoins_le_Ru]
      have hρ_mem : ρ ∈ enumList (V.coins x) := mem_enumList.mpr hρ_len
      have hρ_take_cap : ρ.take (rCap x.length) = ρ :=
        List.take_of_length_le (hρ_len.le.trans (hcoins_le_rCap x))
      have hrow_eq : decRow (x, encPair encBits encBits (z, ρ_pad)) =
          OracleComp.interpret (m := Id) (languageOracle O) (buildRowCore (x, ρ)) := by
        dsimp only [decRow]
        rw [(Decoder.pair Decoder.bits Decoder.bits).decode_enc]
        dsimp only
        rw [htab_eq, getD_map_idxOf (enumList (V.coins x)) _ ([], []) hρ_mem]
        dsimp only [buildRow]; rw [hρ_take_cap]
      set is_O := OracleComp.interpret (m := Id) (languageOracle O) (V.queries (x, ρ))
      have his_le : is_O.length ≤ c_q := by
        simpa using hV.length_queries_le O hO x ρ hρ_len
      have his_take : is_O.take c_q = is_O := List.take_of_length_le his_le
      have hcore_eq : OracleComp.interpret (m := Id) (languageOracle O) (buildRowCore (x, ρ)) =
          (is_O, (enumList c_q).map fun a =>
            OracleComp.interpret (m := Id) (languageOracle O)
              (V.verdict ((x, ρ), a.take is_O.length))) := by
        dsimp only [buildRowCore]
        rw [OracleComp.interpret_bind]
        change OracleComp.interpret (m := Id) (languageOracle O)
          (do let verds ← (enumList c_q).mapM fun a =>
                V.verdict ((x, ρ), a.take (is_O.take c_q).length)
              pure (is_O.take c_q, verds)) = _
        rw [his_take, OracleComp.interpret_bind, interpret_id_mapM]
        simp only [OracleComp.interpret_pure]; rfl
      have hidx_eq : decIdx (x, encPair encBits encBits (z, ρ_pad)) = is_O := by
        dsimp only [decIdx]; rw [hrow_eq, hcore_eq, his_take]
      dsimp only [verFn]
      rw [(Decoder.pair (Decoder.pair Decoder.bits Decoder.bits) Decoder.bits).decode_enc,
        hrow_eq, hcore_eq, hidx_eq]
      dsimp only
      set ans := is_O.map fun i => y.getD i false
      have hans_len : ans.length = is_O.length := List.length_map _
      set a := (ans ++ List.replicate c_q false).take c_q
      have ha_mem : a ∈ enumList c_q := mem_enumList.mpr (by simp [a])
      have ha_take : a.take is_O.length = ans := by
        dsimp only [a]
        rw [List.take_take, Nat.min_eq_left his_le,
          List.take_append_of_le_length hans_len.symm.le, ← hans_len, List.take_length]
      rw [getD_map_idxOf (enumList c_q) _ false ha_mem, ha_take]
      rfl
    have hmap : ((enumList R_u).map fun ρ_pad =>
          if verFn (encPair (encPair encBits encBits) encBits
              ((x, encPair encBits encBits (z, ρ_pad)),
                (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false))
          then (1 : ℝ) else 0) =
        (enumList R_u).map fun ρ_pad =>
          if V.accepts O x y (ρ_pad.take (V.coins x)) then (1 : ℝ) else 0 :=
      List.map_congr_left fun ρ_pad hρ_pad => by rw [hpt ρ_pad hρ_pad]
    rw [hmap, avg_enumList_take hcoins_le_Ru (fun ρ => if V.accepts O x y ρ then (1 : ℝ) else 0)]
    rw [OraclePCPVerifier.acceptProb_eq_div]
    rw [div_eq_inv_mul, countP_eq_sum_ite]
  -- Prove `A ∈ QCPCP (fun _ => c_q) (fun _ => 3 / 5) (fun _ => 13 / 30)` using `W`.
  have hA_weak : A ∈ QCPCP (fun _ => c_q) (fun _ => 3 / 5) (fun _ => 13 / 30) := by
    refine Set.mem_iUnion.mpr ⟨p_proof, W, hW_samp_of, hVero, ?_, ?_⟩
    · -- Completeness: `≥ (9 / 10) * (2 / 3) = 3 / 5`.
      intro x hx
      obtain ⟨y, hylen, hy_acc⟩ := hV.complete x hx
      refine ⟨y, hylen, ?_⟩
      rw [hW_accept x y]
      let m := Sim.outLen x.length
      let R_u := rCap (2 * x.length + 1 + m)
      let zImg : Finset (List Bool) := Finset.univ.image (fun f : Fin m → Bool => List.ofFn f)
      let GoodZ : Set (List Bool) :=
        {z | ∃ O : Set (List Bool), P.yes ⊆ O ∧ Disjoint O P.no ∧
          dec z = OracleComp.interpret (m := Id) (languageOracle O) (buildTable x)}
      have hgood_sum : ((Sim.outputDist ∅ [] x).toOuterMeasure GoodZ).toReal =
          ∑ z ∈ zImg.filter (· ∈ GoodZ), (Sim.outputDist ∅ [] x z).toReal := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_sum (s := zImg)]
        · rw [ENNReal.toReal_sum fun z _ => by
              by_cases h : z ∈ GoodZ <;> simp [Set.indicator, h, PMF.apply_ne_top],
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => by
            by_cases h : z ∈ GoodZ <;> simp [Set.indicator, h]
        · intro z hz
          have h0 : Sim.outputDist ∅ [] x z = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hsupp => by
            have hl := Sim.length_of_mem_support_outputDist ∅ [] x hsupp
            exact hz (Finset.mem_image.mpr ⟨fun i => z[i.1]'(by omega), Finset.mem_univ _,
              List.ext_getElem (by simp [hl, m]) fun i _ _ => by simp⟩)
          simp [Set.indicator, h0]
      have hge910 :
          (9 : ℝ) / 10 ≤ ∑ z ∈ zImg.filter (· ∈ GoodZ), (Sim.outputDist ∅ [] x z).toReal := by
        rw [← hgood_sum]; linarith [hSim_good x]
      have hlb : (∑ z ∈ zImg.filter (· ∈ GoodZ), (Sim.outputDist ∅ [] x z).toReal) * (2 / 3) ≤
          ∑ z ∈ zImg, (Sim.outputDist ∅ [] x z).toReal *
            (((2 : ℝ) ^ R_u)⁻¹ * ((enumList R_u).map fun ρ_pad =>
              if verFn (encPair (encPair encBits encBits) encBits
                  ((x, encPair encBits encBits (z, ρ_pad)),
                    (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false))
              then (1 : ℝ) else 0).sum) := calc
        _ = ∑ z ∈ zImg.filter (· ∈ GoodZ), (Sim.outputDist ∅ [] x z).toReal * (2 / 3) :=
              Finset.sum_mul ..
        _ ≤ ∑ z ∈ zImg.filter (· ∈ GoodZ), (Sim.outputDist ∅ [] x z).toReal *
              (((2 : ℝ) ^ R_u)⁻¹ * ((enumList R_u).map fun ρ_pad =>
                if verFn (encPair (encPair encBits encBits) encBits
                    ((x, encPair encBits encBits (z, ρ_pad)),
                      (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false))
                then (1 : ℝ) else 0).sum) := by
              refine Finset.sum_le_sum fun z hz =>
                mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              obtain ⟨O, hyO, hnoO, hdec_z⟩ := (Finset.mem_filter.mp hz).2
              rw [hinner_good x y z O ⟨hyO, hnoO⟩ hdec_z]
              exact hy_acc O ⟨hyO, hnoO⟩
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (by positivity)
                (List.sum_nonneg fun _ hv => by
                  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; split_ifs <;> norm_num))
      linarith
    · -- Soundness: `≤ 1 / 3 + 1 / 10 = 13 / 30`.
      intro x hx y hylen
      rw [hW_accept x y]
      let m := Sim.outLen x.length
      let R_u := rCap (2 * x.length + 1 + m)
      let zImg : Finset (List Bool) := Finset.univ.image (fun f : Fin m → Bool => List.ofFn f)
      let GoodZ : Set (List Bool) :=
        {z | ∃ O : Set (List Bool), P.yes ⊆ O ∧ Disjoint O P.no ∧
          dec z = OracleComp.interpret (m := Id) (languageOracle O) (buildTable x)}
      have hsum_all : (∑ z ∈ zImg, (Sim.outputDist ∅ [] x z).toReal) = 1 := by
        have h1 : (∑' z : List Bool, Sim.outputDist ∅ [] x z) = 1 :=
          (Sim.outputDist ∅ [] x).tsum_coe
        rw [tsum_eq_sum (s := zImg)] at h1
        · have h2 := congrArg ENNReal.toReal h1
          rw [ENNReal.toReal_sum fun z _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h2
          exact h2
        · intro z hz
          exact (PMF.apply_eq_zero_iff _ _).mpr fun hsupp => by
            have hl := Sim.length_of_mem_support_outputDist ∅ [] x hsupp
            exact hz (Finset.mem_image.mpr ⟨fun i => z[i.1]'(by omega), Finset.mem_univ _,
              List.ext_getElem (by simp [hl, m]) fun i _ _ => by simp⟩)
      have hgood_sum : ((Sim.outputDist ∅ [] x).toOuterMeasure GoodZ).toReal =
          ∑ z ∈ zImg.filter (· ∈ GoodZ), (Sim.outputDist ∅ [] x z).toReal := by
        rw [PMF.toOuterMeasure_apply, tsum_eq_sum (s := zImg)]
        · rw [ENNReal.toReal_sum fun z _ => by
              by_cases h : z ∈ GoodZ <;> simp [Set.indicator, h, PMF.apply_ne_top],
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun z _ => by
            by_cases h : z ∈ GoodZ <;> simp [Set.indicator, h]
        · intro z hz
          have h0 : Sim.outputDist ∅ [] x z = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hsupp => by
            have hl := Sim.length_of_mem_support_outputDist ∅ [] x hsupp
            exact hz (Finset.mem_image.mpr ⟨fun i => z[i.1]'(by omega), Finset.mem_univ _,
              List.ext_getElem (by simp [hl, m]) fun i _ _ => by simp⟩)
          simp [Set.indicator, h0]
      have hbad_sum :
          (∑ z ∈ zImg.filter (· ∉ GoodZ), (Sim.outputDist ∅ [] x z).toReal) ≤ 1 / 10 := by
        have hsplit := Finset.sum_filter_add_sum_filter_not zImg (· ∈ GoodZ)
          (fun z => (Sim.outputDist ∅ [] x z).toReal)
        rw [hsum_all, ← hgood_sum] at hsplit
        linarith [hSim_good x]
      have hinner_le1 (z : List Bool) :
          ((2 : ℝ) ^ R_u)⁻¹ * ((enumList R_u).map fun ρ_pad =>
            if verFn (encPair (encPair encBits encBits) encBits
                ((x, encPair encBits encBits (z, ρ_pad)),
                  (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false))
            then (1 : ℝ) else 0).sum ≤ 1 := by
        have hs := List.sum_le_length_nsmul
          ((enumList R_u).map fun ρ_pad =>
            if verFn (encPair (encPair encBits encBits) encBits
                ((x, encPair encBits encBits (z, ρ_pad)),
                  (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false))
            then (1 : ℝ) else 0) (1 : ℝ)
          fun v hv => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; split_ifs <;> norm_num
        simp only [List.length_map, length_enumList, nsmul_eq_mul, mul_one, Nat.cast_pow,
          Nat.cast_ofNat] at hs
        rw [inv_mul_le_iff₀ (by positivity), mul_one]; exact hs
      rw [← Finset.sum_filter_add_sum_filter_not zImg (· ∈ GoodZ)]
      have h1 : (∑ z ∈ zImg.filter (· ∈ GoodZ), (Sim.outputDist ∅ [] x z).toReal *
            (((2 : ℝ) ^ R_u)⁻¹ * ((enumList R_u).map fun ρ_pad =>
              if verFn (encPair (encPair encBits encBits) encBits
                  ((x, encPair encBits encBits (z, ρ_pad)),
                    (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false))
              then (1 : ℝ) else 0).sum)) ≤ 1 / 3 := calc
        _ ≤ ∑ z ∈ zImg.filter (· ∈ GoodZ), (Sim.outputDist ∅ [] x z).toReal * (1 / 3) := by
              refine Finset.sum_le_sum fun z hz =>
                mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
              obtain ⟨O, hyO, hnoO, hdec_z⟩ := (Finset.mem_filter.mp hz).2
              rw [hinner_good x y z O ⟨hyO, hnoO⟩ hdec_z]
              exact hV.sound x hx y hylen O ⟨hyO, hnoO⟩
        _ ≤ ∑ z ∈ zImg, (Sim.outputDist ∅ [] x z).toReal * (1 / 3) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                mul_nonneg ENNReal.toReal_nonneg (by norm_num)
        _ = 1 / 3 := by rw [← Finset.sum_mul, hsum_all, one_mul]
      have h2 : (∑ z ∈ zImg.filter (· ∉ GoodZ), (Sim.outputDist ∅ [] x z).toReal *
            (((2 : ℝ) ^ R_u)⁻¹ * ((enumList R_u).map fun ρ_pad =>
              if verFn (encPair (encPair encBits encBits) encBits
                  ((x, encPair encBits encBits (z, ρ_pad)),
                    (decIdx (x, encPair encBits encBits (z, ρ_pad))).map fun i => y.getD i false))
              then (1 : ℝ) else 0).sum)) ≤ 1 / 10 := calc
        _ ≤ ∑ z ∈ zImg.filter (· ∉ GoodZ), (Sim.outputDist ∅ [] x z).toReal * 1 :=
              Finset.sum_le_sum fun z _ =>
                mul_le_mul_of_nonneg_left (hinner_le1 z) ENNReal.toReal_nonneg
        _ ≤ 1 / 10 := by simpa only [mul_one] using hbad_sum
      linarith
  -- Amplify from `(3/5, 13/30)` to `(2/3, 1/3)` in 6 queries via `prop_QCPCP_equiv_relativized`
  -- + `nonAdaptiveQCPCP_and2`.
  have hA_q : A ∈ QCPCP_Q (fun _ => c_q) (fun _ => 3 / 5) (fun _ => 13 / 30) :=
    QCPCP_subset_QCPCP_Q (.const c_q) (fun _ => 3 / 5) (fun _ => 13 / 30) hA_weak
  obtain ⟨_, ⟨p_q, rfl⟩, Vq, hVqo, hVqpq, hVqout, hq_yes, hq_no⟩ := hA_q
  obtain ⟨P_total, W₃, hW3of, ⟨verFun₃, hver3_pt, hvacc₃⟩, hW3yes, hW3no⟩ :=
    prop_QCPCP_equiv_relativized (c := fun _ => 3 / 5) (s := fun _ => 13 / 30)
      hVqpq hVqout hq_yes hq_no
      (g := fun _ => 4) (.const 4) (fun _ => by omega)
      (mNum := fun _ => 1) (.const 1)
      (mDen := fun _ => 2) (.const 2) (fun _ => by omega)
      (fun _ => by norm_num) (fun _ => by norm_num)
      (δ := 1 / 20) (by norm_num)
  obtain ⟨W₆, hW6of, hW6_sq⟩ := nonAdaptiveQCPCP_and2 W₃ hver3_pt hvacc₃
  obtain ⟨hS6o, hVer6o⟩ := hW6of (hW3of hVqo).1
  refine Set.mem_iUnion.mpr ⟨6, Set.mem_iUnion.mpr ⟨P_total, W₆, hS6o, hVer6o, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨y, hylen, hacc⟩ := hW3yes x hx
    refine ⟨y, hylen, ?_⟩
    rw [hW6_sq ∅ y x]
    have h1 : (19 / 20 : ℝ) ≤ W₃.acceptProb ∅ y x := by linarith
    nlinarith
  · intro x hx y hylen
    rw [hW6_sq ∅ y x]
    have h0 : 0 ≤ W₃.acceptProb ∅ y x := by
      rw [NonAdaptiveQCPCPVerifier.acceptProb_eq_tsum]
      exact tsum_nonneg fun r =>
        mul_nonneg ENNReal.toReal_nonneg (W₃.verifier.acceptProb_nonneg ∅ [] _)
    have h1 : W₃.acceptProb ∅ y x ≤ 11 / 20 := by linarith [hW3no x hx y hylen]
    nlinarith

/-! ### `prop:alt_charac` and `cor:QCPCP_ULB` -/

/-- **`prop:alt_charac`** (`main.tex:787`):
`QCPCP_Q[O(1)] = PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP}`. -/
theorem prop_alt_charac :
    (⋃ q : ℕ, QCPCP_Q (fun _ => q) (fun _ => 2 / 3) (fun _ => 1 / 3)) = PCPWithBQPOracle := by
  refine Set.Subset.antisymm QCPCP_Q_const_subset_PCPWithBQPOracle ?_
  rw [QCPCP_Q_const_eq_QCPCP_const]
  exact PCPWithBQPOracle_subset_QCPCP_const

/-- **`cor:QCPCP_ULB`** (`main.tex:839`):
`PCP_{2/3, 1/3}[O(log n), O(1)]^{BQP} ⊆ QCPCP[O(1)] ⊆ BQP^{PCP_{2/3, 1/3}[O(log n), O(1)]}`. -/
theorem cor_QCPCP_ULB :
    PCPWithBQPOracle ⊆ (⋃ q : ℕ, QCPCP (fun _ => q) (fun _ => 2 / 3) (fun _ => 1 / 3)) ∧
    (⋃ q : ℕ, QCPCP (fun _ => q) (fun _ => 2 / 3) (fun _ => 1 / 3)) ⊆
      BQPWithPromiseOracle (promiseClass
        (PCPWith (2 / 3) (1 / 3) (fun n => Nat.log 2 n + 1) (fun _ => 1) encBits)) := by
  refine ⟨PCPWithBQPOracle_subset_QCPCP_const, ?_⟩
  have hNP_sub : NP encBits ⊆
      PCPWith (2 / 3) (1 / 3) (fun n => Nat.log 2 n + 1) (fun _ => 1) encBits := by
    rw [NP_eq_PCP_log, ← PCPWith_one (s := 1 / 3) (by norm_num) (by norm_num)]
    exact PCPWith_mono_thresholds (by norm_num) le_rfl
  refine Set.iUnion_subset fun q => ?_
  calc QCPCP (fun _ => q) (fun _ => 2 / 3) (fun _ => 1 / 3)
      ⊆ QCPCP_Q (fun _ => q) (fun _ => 2 / 3) (fun _ => 1 / 3) :=
        QCPCP_subset_QCPCP_Q (.const q) (fun _ => 2 / 3) (fun _ => 1 / 3)
    _ ⊆ BQOp (promiseClass (NP encBits)) := cor_containment_BQNP q
    _ ⊆ BQOp (promiseClass
          (PCPWith (2 / 3) (1 / 3) (fun n => Nat.log 2 n + 1) (fun _ => 1) encBits)) :=
        BQOp_mono fun B ⟨L, hL, h1, h2⟩ => ⟨L, hNP_sub hL, h1, h2⟩
    _ ⊆ BQPWithPromiseOracle (promiseClass
          (PCPWith (2 / 3) (1 / 3) (fun n => Nat.log 2 n + 1) (fun _ => 1) encBits)) :=
        BQOp_subset_BQPWithPromiseOracle _

end Papers.arxiv_2411_00946
