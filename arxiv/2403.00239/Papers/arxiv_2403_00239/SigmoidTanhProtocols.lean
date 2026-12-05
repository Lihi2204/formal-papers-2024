module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Feng, Zhihua Xia, Zhifeng Xu, Jiasi
   Weng, Jian Weng, "OPAF: Optimized Secure Two-Party Computation Protocols for Nonlinear
   Activation Functions in Recurrent Neural Network", arXiv:2403.00239,
   https://arxiv.org/abs/2403.00239. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.MPC.Advantage
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import Papers.arxiv_2403_00239.ExpProtocols
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secure 2PC Sigmoid and Tanh Protocols, Parity Disproof, and Refresh Repair (OPAF §4.3 & §4.4)

This module formalizes Algorithms 3 and 4 of Feng, Xia, Xu, Weng, and Weng,
*OPAF: Optimized Secure Two-Party Computation Protocols for Nonlinear Activation Functions in
Recurrent Neural Network* (`arXiv:2403.00239`), inside `CslibFrontier.Crypto.Protocols.MPC`:

1. **Algorithm 3 (`sigmoidProtocol`, §4.3, `main.tex:668-698`)**: 5-call protocol in the
   `(F_msb, F_Mux, F_expn, F_Rec)`-hybrid model, with exact output correctness
   (`sigmoidProtocol_correct`) and exact `PerfectSemiHonestPrivateProper`
   (`perfectSemiHonestPrivateProper_sigmoidProtocol`).
2. **Algorithm 4 (`tanhProtocol`, §4.4, `main.tex:710-729`)**: 1-call protocol in the
   `F_sigmoid`-hybrid model, with exact output correctness (`tanhProtocol_correct`), exact
   marginal view independence (`tanhProtocol_view_indep`), and exact
   `PerfectSemiHonestPrivateProper` against the doubled-share functionality
   (`perfectSemiHonestPrivateProper_tanhDoubled`).
3. **Formalization Note — Disproof of Output-Share Uniformity (`main.tex:724-725, 729`) and
   Sharp Repair (`tanhProtocolRefreshed`)**:
   - In Algorithm 4 Step 3, party 2 computes `[y]_2 = 2 * [z]_2` in `ZMod (2 ^ bw)`. For every
     `1 ≤ bw`, `[y]_2` is always even (`tanhProtocol_party1_output_even`), refuting the literal
     claim *"the `[y]_i` is randomly uniform"* (`tanhProtocol_output_not_uniform`) and giving an
     explicit parity distinguisher with exact advantage `1 / 2` against `tanhUniformFunctionality`
     for every simulator (`tanhProtocol_parity_advantage`, `tanhProtocol_not_private_uniform`).
   - Adding a single additive zero-share refresh call yields `tanhProtocolRefreshed`, which
     satisfies exact `PerfectSemiHonestPrivateProper` against `tanhUniformFunctionality`
     (`perfectSemiHonestPrivateProper_tanhProtocolRefreshed`).

## Main definitions

* `SigmoidOp`, `sigmoidSpec`, `sigmoidWorld`, `sigmoidSchedule`, `sigmoidProtocol`,
  `sigmoidFunctionality`, `sigmoidSim`.
* `TanhOp`, `tanhSpec`, `tanhWorld`, `tanhSchedule`, `tanhProtocol`, `tanhUniformFunctionality`,
  `tanhDoubledFunctionality`, `tanhDoubledSim`, `tanhParityDistinguisher`.
* `TanhRefreshedOp`, `tanhRefreshedSpec`, `tanhRefreshedWorld`, `tanhRefreshedSchedule`,
  `tanhProtocolRefreshed`, `tanhRefreshedSim`.

## Main results

* `sigmoidProtocol_correct`, `perfectSemiHonestPrivateProper_sigmoidProtocol`,
  `sigmoidProtocol_semiHonestAdvantage_eq_zero`.
* `tanhProtocol_correct`, `tanhProtocol_view_indep`,
  `perfectSemiHonestPrivateProper_tanhDoubled`.
* `tanhProtocol_party1_output_even`, `tanhProtocol_output_not_uniform`,
  `tanhProtocol_parity_advantage`, `tanhProtocol_not_private_uniform`.
* `tanhProtocolRefreshed_correct`, `perfectSemiHonestPrivateProper_tanhProtocolRefreshed`.
-/

public section

namespace Papers.arxiv_2403_00239

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability
open scoped ENNReal NNReal

/-! ### Section 4.3: Sigmoid Protocol `F_sigmoid` (Algorithm 3, `main.tex:668-698`) -/

/-- The 4 ideal building-block functionalities invoked by Algorithm 3 (`main.tex:668-698`,
Table 6 `tab:BuildingBlocks`), with `mux` parameterized by input (`false`) vs output (`true`)
bitwidth. -/
inductive SigmoidOp : Type where
  | msb
  | mux (isOut : Bool)
  | expn
  | recip
  deriving DecidableEq, Repr

/-- Multi-oracle specification for the `(F_msb, F_Mux, F_expn, F_Rec)`-hybrid model of
Algorithm 3 (`main.tex:698`). -/
@[expose, reducible] def sigmoidSpec (l bw : ℕ) : MultiOracleSpec where
  Op := SigmoidOp
  arity _ := 2
  Query
    | .msb, _ => ZMod (2 ^ l)
    | .mux false, _ => ZMod (2 ^ l) × ZMod 2
    | .mux true, _ => ZMod (2 ^ bw) × ZMod 2
    | .expn, _ => ZMod (2 ^ l)
    | .recip, _ => ZMod (2 ^ bw)
  Answer
    | .msb, _ => ZMod 2
    | .mux false, _ => ZMod (2 ^ l)
    | .mux true, _ => ZMod (2 ^ bw)
    | .expn, _ => ZMod (2 ^ bw)
    | .recip, _ => ZMod (2 ^ bw)

/-- Ideal memoryless world realizing `sigmoidSpec` (`main.tex:334-352, 685-687`). -/
noncomputable def sigmoidWorld (l bw : ℕ) (s : ℤ) : MultiOracleWorld (sigmoidSpec l bw)
  | .msb, q => ProbComp.sampleAdditiveShares 2 (G := ZMod 2) (msb (reconstAdd (q 0) (q 1)))
  | .mux false, q =>
      ProbComp.sampleAdditiveShares 2 (G := ZMod (2 ^ l))
        (if reconstBool (q 0).2 (q 1).2 = 1 then reconstAdd (q 0).1 (q 1).1 else (0 : ZMod (2 ^ l)))
  | .mux true, q =>
      ProbComp.sampleAdditiveShares 2 (G := ZMod (2 ^ bw))
        (if reconstBool (q 0).2 (q 1).2 = 1 then
          reconstAdd (q 0).1 (q 1).1 else (0 : ZMod (2 ^ bw)))
  | .expn, q =>
      ProbComp.sampleAdditiveShares 2 (G := ZMod (2 ^ bw))
        (fix bw (Real.exp (rev (reconstAdd (q 0) (q 1)) s)) s)
  | .recip, q =>
      ProbComp.sampleAdditiveShares 2 (G := ZMod (2 ^ bw))
        (fix bw (rev (reconstAdd (q 0) (q 1)) s)⁻¹ s)

/-- Exact 5-call synchronous schedule of Algorithm 3 (`main.tex:681-691`):
1 `F_msb`, 2 `F_Mux`, 1 `F_expn`, 1 `F_Rec`. -/
@[expose, reducible] def sigmoidSchedule (l bw : ℕ) : Schedule 2 (sigmoidSpec l bw) :=
  [ .oracle SigmoidOp.msb twoPartyEmb,
    .oracle (SigmoidOp.mux false) twoPartyEmb,
    .oracle SigmoidOp.expn twoPartyEmb,
    .oracle SigmoidOp.recip twoPartyEmb,
    .oracle (SigmoidOp.mux true) twoPartyEmb ]

/-- Deterministic fixed-point target computed by Algorithm 3 (`main.tex:668-695`):
for `x ∈ ZMod (2 ^ l)`, computes `e = Fix(e^{rev(negx x)}, s)`, `r = Fix(1 / rev(1 + e), s)`,
and outputs `r` if `msb x = 0` and `Fix(1, s) - r` if `msb x = 1`. -/
noncomputable def sigmoidProtocolTarget (l bw : ℕ) (s : ℤ) (x : ZMod (2 ^ l)) : ZMod (2 ^ bw) :=
  let e := fix bw (Real.exp (rev (negx x) s)) s
  let r := fix bw (rev (fix bw 1 s + e) s)⁻¹ s
  if msb x = 0 then r else fix bw 1 s - r

/-- Ideal 2PC functionality realized by Algorithm 3 (`main.tex:668-698`). -/
noncomputable def sigmoidFunctionality (l bw : ℕ) (s : ℤ) :
    Functionality 2 (fun _ => ZMod (2 ^ l)) (fun _ => ZMod (2 ^ bw)) :=
  fun x => ProbComp.sampleAdditiveShares 2 (sigmoidProtocolTarget l bw s (reconstAdd (x 0) (x 1)))

/-- Formal 2-party protocol for Algorithm 3 (`F_sigmoid`, `main.tex:668-696`) in `sigmoidSpec`. -/
noncomputable def sigmoidProtocol (l bw : ℕ) (s : ℤ) :
    Protocol 2 (sigmoidSpec l bw) (sigmoidSchedule l bw)
      (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (fun _ => ZMod (2 ^ bw)) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (spec := sigmoidSpec l bw) (op := SigmoidOp.msb) (parties := twoPartyEmb)
      (fun _ st => st.1) <|
    Steps.oracle (spec := sigmoidSpec l bw) (op := SigmoidOp.mux false) (parties := twoPartyEmb)
      (fun p st => (if p = 0 then 2 * st.1.1 + 1 else 2 * st.1.1, st.2 p rfl)) <|
    Steps.oracle (spec := sigmoidSpec l bw) (op := SigmoidOp.expn) (parties := twoPartyEmb)
      (fun p st => st.2 p rfl - st.1.1.1 - if p = 0 then (1 : ZMod (2 ^ l)) else 0) <|
    Steps.oracle (spec := sigmoidSpec l bw) (op := SigmoidOp.recip) (parties := twoPartyEmb)
      (fun p st => (if p = 0 then fix bw 1 s else (0 : ZMod (2 ^ bw))) + st.2 p rfl) <|
    Steps.oracle (spec := sigmoidSpec l bw) (op := SigmoidOp.mux true) (parties := twoPartyEmb)
      (fun p st =>
        ((if p = 0 then fix bw 1 s else (0 : ZMod (2 ^ bw))) - 2 * st.2 p rfl,
          st.1.1.1.2 p rfl)) <|
    Steps.done (fun p st => st.1.2 p rfl + st.2 p rfl)

private def sigmoidViewOf {l bw : ℕ} (i : Fin 2) (xi : ZMod (2 ^ l))
    (m : ZMod 2) (u : ZMod (2 ^ l)) (e r muxOut : ZMod (2 ^ bw)) :
    PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (sigmoidSchedule l bw) i where
  input := xi
  coins := ()
  received := (fun _ _ => m, fun _ _ => u, fun _ _ => e, fun _ _ => r, fun _ _ => muxOut, ())

private theorem evalWith_sigmoidProtocol (l bw : ℕ) (s : ℤ) (x : Fin 2 → ZMod (2 ^ l)) :
    (sigmoidProtocol l bw s).evalWith (sigmoidWorld l bw s) x =
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (msb (reconstAdd (x 0) (x 1))))).bind
        fun m =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (if reconstBool (m 0) (m 1) = 1 then
            reconstAdd (2 * x 0 + 1) (2 * x 1)
          else 0))).bind
        fun u =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (fix bw (Real.exp (rev (reconstAdd (u 0 - x 0 - 1) (u 1 - x 1)) s)) s))).bind
        fun e =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (fix bw (rev (reconstAdd (fix bw 1 s + e 0) (e 1)) s)⁻¹ s))).bind
        fun r =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (if reconstBool (m 0) (m 1) = 1 then
            reconstAdd (fix bw 1 s - 2 * r 0) (-(2 * r 1))
          else 0))).map
        fun muxOut =>
          (fun i => sigmoidViewOf i (x i) (m i) (u i) (e i) (r i) (muxOut i),
            fun i => r i + muxOut i) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin 2 => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [sigmoidProtocol, sigmoidWorld, Steps.evalWith_oracle, Steps.evalWith_done,
    Protocol.outputOfView, Steps.outputAt, Round.deliverOracle_apply, twoPartyEmb_apply,
    PMF.map_bind, PMF.pure_map, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide, sub_zero, zero_add, zero_sub]
  refine congrArg _ (funext fun m => congrArg _ (funext fun u =>
    congrArg _ (funext fun e => congrArg _ (funext fun r =>
    congrArg _ (funext fun muxOut => congrArg PMF.pure ?_)))))
  refine Prod.ext (funext fun i => ?_) rfl
  refine PartyView.ext rfl rfl ?_
  refine Prod.ext (Round.received_oracle_ext fun _ hs => congrArg m hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg u hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg e hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg r hs)
    (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg muxOut hs) rfl))))

/-- Exact output correctness of Algorithm 3 (`main.tex:668-696`): on every execution in the
support of `sigmoidWorld`, the parties' outputs reconstruct to `sigmoidProtocolTarget`. -/
theorem sigmoidProtocol_correct (l bw : ℕ) (s : ℤ) (x : Fin 2 → ZMod (2 ^ l))
    {res : ((i : Fin 2) → PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit)
        (sigmoidSchedule l bw) i) × (Fin 2 → ZMod (2 ^ bw))}
    (hres : res ∈ ((sigmoidProtocol l bw s).evalWith (sigmoidWorld l bw s) x).support) :
    reconstAdd (res.2 0) (res.2 1) = sigmoidProtocolTarget l bw s (reconstAdd (x 0) (x 1)) := by
  rw [evalWith_sigmoidProtocol] at hres
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
  rcases hres with ⟨m, hm, u, hu, e, he, r, hr, muxOut, hmuxOut, rfl⟩
  have hms : m 0 + m 1 = msb (reconstAdd (x 0) (x 1)) := by
    simpa [Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares _ hm
  have hus : u 0 + u 1 = if msb (reconstAdd (x 0) (x 1)) = 1 then
      2 * reconstAdd (x 0) (x 1) + 1 else 0 := by
    have h := ProbComp.sum_sampleAdditiveShares _ hu
    have h2 : reconstAdd (2 * x 0 + 1) (2 * x 1) = 2 * reconstAdd (x 0) (x 1) + 1 := by
      rw [reconstAdd_eq_add, reconstAdd_eq_add]; ring
    simpa [Fin.sum_univ_two, reconstBool_eq_add, hms, h2] using h
  have hnegx : reconstAdd (u 0 - x 0 - 1) (u 1 - x 1) = negx (reconstAdd (x 0) (x 1)) := by
    have hsum : reconstAdd (u 0 - x 0 - 1) (u 1 - x 1) =
        (u 0 + u 1) - reconstAdd (x 0) (x 1) - 1 := by
      rw [reconstAdd_eq_add, reconstAdd_eq_add]; ring
    rw [hsum, hus, ← negx_eq_mux_formula]
  have hes : e 0 + e 1 = fix bw (Real.exp (rev (negx (reconstAdd (x 0) (x 1))) s)) s := by
    have h := ProbComp.sum_sampleAdditiveShares _ he
    simpa [Fin.sum_univ_two, hnegx] using h
  have hv : reconstAdd (fix bw 1 s + e 0) (e 1) =
      fix bw 1 s + fix bw (Real.exp (rev (negx (reconstAdd (x 0) (x 1))) s)) s := by
    rw [reconstAdd_eq_add, add_assoc, hes]
  have hrs : r 0 + r 1 =
      fix bw (rev (fix bw 1 s +
        fix bw (Real.exp (rev (negx (reconstAdd (x 0) (x 1))) s)) s) s)⁻¹ s := by
    have h := ProbComp.sum_sampleAdditiveShares _ hr
    simpa [Fin.sum_univ_two, hv] using h
  have hmuxs : muxOut 0 + muxOut 1 =
      if msb (reconstAdd (x 0) (x 1)) = 1 then fix bw 1 s - 2 * (r 0 + r 1) else 0 := by
    have h := ProbComp.sum_sampleAdditiveShares _ hmuxOut
    have h2 : reconstAdd (fix bw 1 s - 2 * r 0) (-(2 * r 1)) = fix bw 1 s - 2 * (r 0 + r 1) := by
      rw [reconstAdd_eq_add]; ring
    simpa [Fin.sum_univ_two, reconstBool_eq_add, hms, h2] using h
  have hfinal : reconstAdd (r 0 + muxOut 0) (r 1 + muxOut 1) =
      (r 0 + r 1) + (muxOut 0 + muxOut 1) := by rw [reconstAdd_eq_add]; ring
  rw [hfinal, hmuxs, sigmoid_output_mux_formula, hrs]
  rfl

/-- Proper-coalition simulator for Algorithm 3 (`main.tex:698`): samples independent uniform
intermediate shares `(mI, uI, eI, rI)` and sets the final Mux share to `muxOutI := yI - rI`. -/
noncomputable def sigmoidSim (l bw : ℕ) (I : Finset (Fin 2)) :
    CoalitionSimulator (sigmoidSchedule l bw)
      (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (fun _ => ZMod (2 ^ bw)) I :=
  fun xI yI => do
    let mI ← ProbComp.uniform ((i : I) → ZMod 2)
    let uI ← ProbComp.uniform ((i : I) → ZMod (2 ^ l))
    let eI ← ProbComp.uniform ((i : I) → ZMod (2 ^ bw))
    let rI ← ProbComp.uniform ((i : I) → ZMod (2 ^ bw))
    return fun i => sigmoidViewOf i.1 (xI i) (mI i) (uI i) (eI i) (rI i) (yI i - rI i)

/-- **Security of Algorithm 3 (`main.tex:698`)**: `sigmoidProtocol` satisfies exact
`PerfectSemiHonestPrivateProper` in the `(F_msb, F_Mux, F_expn, F_Rec)`-hybrid model realizing
`sigmoidFunctionality`. -/
theorem perfectSemiHonestPrivateProper_sigmoidProtocol (l bw : ℕ) (s : ℤ) :
    PerfectSemiHonestPrivateProper (sigmoidProtocol l bw s) (sigmoidWorld l bw s)
      (sigmoidFunctionality l bw s) (sigmoidSim l bw) := by
  intro I hI x
  symm
  rw [Protocol.realJoint, evalWith_sigmoidProtocol]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
  set xVal : ZMod (2 ^ l) := reconstAdd (x 0) (x 1)
  set eVal : ZMod (2 ^ bw) := fix bw (Real.exp (rev (negx xVal) s)) s
  set rVal : ZMod (2 ^ bw) := fix bw (rev (fix bw 1 s + eVal) s)⁻¹ s
  set mVal : ZMod (2 ^ bw) := if msb xVal = 1 then fix bw 1 s - 2 * rVal else 0
  have htarget : rVal + mVal = sigmoidProtocolTarget l bw s (reconstAdd (x 0) (x 1)) :=
    sigmoid_output_mux_formula (msb xVal) (fix bw 1 s) rVal
  let tail : ((i : I) → ZMod 2) → ((i : I) → ZMod (2 ^ l)) → ((i : I) → ZMod (2 ^ bw)) →
      PMF (((i : I) → PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit)
        (sigmoidSchedule l bw) i) × (Fin 2 → ZMod (2 ^ bw))) :=
    fun mI uI eI =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (rVal + mVal))).bind fun y =>
        (PMF.uniformOfFintype ((i : I) → ZMod (2 ^ bw))).map fun rI =>
          (fun i : I => sigmoidViewOf i.1 (x i.1) (mI i) (uI i) (eI i) (rI i)
            ((I.restrict y - rI) i), y)
  have hred :
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (msb xVal))).bind (fun m =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
        (if reconstBool (m 0) (m 1) = 1 then reconstAdd (2 * x 0 + 1) (2 * x 1) else 0))).bind
        (fun u =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
        (fix bw (Real.exp (rev (reconstAdd (u 0 - x 0 - 1) (u 1 - x 1)) s)) s))).bind (fun e =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
        (fix bw (rev (reconstAdd (fix bw 1 s + e 0) (e 1)) s)⁻¹ s))).bind (fun r =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
        (if reconstBool (m 0) (m 1) = 1 then
          reconstAdd (fix bw 1 s - 2 * r 0) (-(2 * r 1)) else 0))).map fun muxOut =>
        (I.restrict fun i => sigmoidViewOf i (x i) (m i) (u i) (e i) (r i) (muxOut i),
          fun i => r i + muxOut i))))) =
      (PMF.uniformOfFintype ((i : I) → ZMod 2)).bind (fun mI =>
      (PMF.uniformOfFintype ((i : I) → ZMod (2 ^ l))).bind (fun uI =>
      (PMF.uniformOfFintype ((i : I) → ZMod (2 ^ bw))).bind (fun eI => tail mI uI eI))) := by
    refine bind_sampleAdditiveShares_of_restrict hI (msb xVal) _ _ fun m hm => ?_
    have hm' : reconstBool (m 0) (m 1) = msb xVal := by rw [reconstBool_eq_add]; exact hm
    have h2x : reconstAdd (2 * x 0 + 1) (2 * x 1) = 2 * xVal + 1 := by
      dsimp only [xVal]; rw [reconstAdd_eq_add, reconstAdd_eq_add]; ring
    rw [hm', h2x]
    refine bind_sampleAdditiveShares_of_restrict hI _ _ _ fun u hu => ?_
    have hneg : reconstAdd (u 0 - x 0 - 1) (u 1 - x 1) = negx xVal := by
      have hsum : reconstAdd (u 0 - x 0 - 1) (u 1 - x 1) = (u 0 + u 1) - xVal - 1 := by
        dsimp only [xVal]; rw [reconstAdd_eq_add, reconstAdd_eq_add]; ring
      rw [hsum, hu, ← negx_eq_mux_formula]
    rw [hneg]
    refine bind_sampleAdditiveShares_of_restrict hI eVal _ _ fun e he => ?_
    have hv : reconstAdd (fix bw 1 s + e 0) (e 1) = fix bw 1 s + eVal := by
      rw [reconstAdd_eq_add, add_assoc, he]
    rw [hv]
    have hstep :
        (ProbComp.eval (ProbComp.sampleAdditiveShares 2 rVal)).bind (fun r =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares 2
              (if msb xVal = 1 then
                reconstAdd (fix bw 1 s - 2 * r 0) (-(2 * r 1)) else 0))).map
            fun muxOut =>
              (I.restrict fun i =>
                sigmoidViewOf i (x i) (m i) (u i) (e i) (r i) (muxOut i),
                fun i => r i + muxOut i)) =
        (ProbComp.eval (ProbComp.sampleAdditiveShares 2 rVal)).bind (fun r =>
          (ProbComp.eval (ProbComp.sampleAdditiveShares 2 mVal)).map
            fun muxOut =>
              (fun i : I =>
                sigmoidViewOf i.1 (x i.1) (I.restrict m i) (I.restrict u i) (I.restrict e i)
                  (I.restrict r i) (I.restrict muxOut i),
                r + muxOut)) := by
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
      have hrs : r 0 + r 1 = rVal := by
        simpa [Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares rVal hr
      have h2r : reconstAdd (fix bw 1 s - 2 * r 0) (-(2 * r 1)) = fix bw 1 s - 2 * rVal := by
        rw [reconstAdd_eq_add, ← hrs]; ring
      rw [h2r]
      rfl
    rw [hstep, bind_two_sampleAdditiveShares_sum hI rVal mVal
      (fun rI muxOutI y =>
        (fun i : I =>
          sigmoidViewOf i.1 (x i.1) (I.restrict m i) (I.restrict u i) (I.restrict e i)
            (rI i) (muxOutI i), y))]
  rw [hred, eval_idealJoint]
  simp only [sigmoidFunctionality, sigmoidSim, bind_pure_comp, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_uniform, Function.comp_def, Finset.restrict_def,
    ← htarget, tail, PMF.map, PMF.bind_bind, PMF.pure_bind]
  symm
  rw [PMF.bind_comm]; refine congrArg _ (funext fun mI => ?_)
  rw [PMF.bind_comm]; refine congrArg _ (funext fun uI => ?_)
  rw [PMF.bind_comm]
  rfl

/-- Zero distinguishing advantage against every distinguisher for Algorithm 3. -/
theorem sigmoidProtocol_semiHonestAdvantage_eq_zero (l bw : ℕ) (s : ℤ) {I : Finset (Fin 2)}
    (hI : I ≠ Finset.univ) (x : Fin 2 → ZMod (2 ^ l))
    (D : (((i : I) → PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit)
        (sigmoidSchedule l bw) i) × (Fin 2 → ZMod (2 ^ bw))) → ProbComp Bool) :
    semiHonestAdvantage (sigmoidProtocol l bw s) (sigmoidWorld l bw s)
      (sigmoidFunctionality l bw s) I (sigmoidSim l bw I) x D = 0 :=
  (semiHonestAdvantage_eq_zero_iff _ _ _ _ _ _).mpr
    (perfectSemiHonestPrivateProper_sigmoidProtocol l bw s I hI x) D

/-! ### Section 4.4: Tanh Protocol `F_Tanh` (Algorithm 4), Parity Disproof & Refresh Repair -/

/-- Single oracle operation `F_sigmoid` invoked by Algorithm 4 (`main.tex:723`). -/
inductive TanhOp : Type where
  | sigmoid
  deriving DecidableEq, Repr

/-- Multi-oracle specification for the `F_sigmoid`-hybrid model of Algorithm 4 (`main.tex:729`). -/
@[expose, reducible] def tanhSpec (l bw : ℕ) : MultiOracleSpec where
  Op := TanhOp
  arity _ := 2
  Query | .sigmoid, _ => ZMod (2 ^ l)
  Answer | .sigmoid, _ => ZMod (2 ^ bw)

/-- Ideal memoryless world for `tanhSpec` backed by `sigmoidFunctionality`. -/
noncomputable def tanhWorld (l bw : ℕ) (s : ℤ) : MultiOracleWorld (tanhSpec l bw)
  | .sigmoid, q => sigmoidFunctionality l bw s q

/-- Exact 1-call synchronous schedule of Algorithm 4 (`main.tex:723`). -/
@[expose, reducible] def tanhSchedule (l bw : ℕ) : Schedule 2 (tanhSpec l bw) :=
  [.oracle TanhOp.sigmoid twoPartyEmb]

/-- Deterministic fixed-point target computed by Algorithm 4 (`main.tex:719-725`):
`2 * sigmoidTarget(2 * x) - Fix(1, s)`. -/
noncomputable def tanhProtocolTarget (l bw : ℕ) (s : ℤ) (x : ZMod (2 ^ l)) : ZMod (2 ^ bw) :=
  2 * sigmoidProtocolTarget l bw s (2 * x) - fix bw 1 s

/-- Standard uniform-share ideal functionality for `F_Tanh`: returns fresh uniform additive shares
in `ZMod (2 ^ bw)` summing to `tanhProtocolTarget`. -/
noncomputable def tanhUniformFunctionality (l bw : ℕ) (s : ℤ) :
    Functionality 2 (fun _ => ZMod (2 ^ l)) (fun _ => ZMod (2 ^ bw)) :=
  fun x => ProbComp.sampleAdditiveShares 2 (tanhProtocolTarget l bw s (reconstAdd (x 0) (x 1)))

/-- Local post-processing map in Algorithm 4 Step 3 (`main.tex:724-725`):
party 0 outputs `2 * z_0 - Fix(1, s)` and party 1 outputs `2 * z_1`. -/
noncomputable def tanhLocalPost (bw : ℕ) (s : ℤ) (z : Fin 2 → ZMod (2 ^ bw)) (i : Fin 2) :
    ZMod (2 ^ bw) :=
  if i = 0 then 2 * z 0 - fix bw 1 s else 2 * z 1

/-- Doubled-share ideal functionality actually realized by Algorithm 4 as written: samples uniform
shares `z` of `sigmoidProtocolTarget l bw s (2 * x)` and applies `tanhLocalPost`. -/
noncomputable def tanhDoubledFunctionality (l bw : ℕ) (s : ℤ) :
    Functionality 2 (fun _ => ZMod (2 ^ l)) (fun _ => ZMod (2 ^ bw)) :=
  fun x =>
    tanhLocalPost bw s <$>
      ProbComp.sampleAdditiveShares 2 (sigmoidProtocolTarget l bw s (2 * reconstAdd (x 0) (x 1)))

/-- Formal 2-party protocol for Algorithm 4 (`F_Tanh`, `main.tex:710-727`) in `tanhSpec`. -/
noncomputable def tanhProtocol (l bw : ℕ) (s : ℤ) :
    Protocol 2 (tanhSpec l bw) (tanhSchedule l bw)
      (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (fun _ => ZMod (2 ^ bw)) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (spec := tanhSpec l bw) (op := TanhOp.sigmoid) (parties := twoPartyEmb)
      (fun _ st => 2 * st.1) <|
    Steps.done (fun p st => if p = 0 then 2 * st.2 p rfl - fix bw 1 s else 2 * st.2 p rfl)

/-- Canonical party view constructor for Algorithm 4 (`tanhSchedule`). -/
def tanhViewOf {l bw : ℕ} (i : Fin 2) (xi : ZMod (2 ^ l)) (zi : ZMod (2 ^ bw)) :
    PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (tanhSchedule l bw) i where
  input := xi
  coins := ()
  received := (fun _ _ => zi, ())

private theorem evalWith_tanhProtocol (l bw : ℕ) (s : ℤ) (x : Fin 2 → ZMod (2 ^ l)) :
    (tanhProtocol l bw s).evalWith (tanhWorld l bw s) x =
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (sigmoidProtocolTarget l bw s (2 * reconstAdd (x 0) (x 1))))).map fun z =>
        (fun i => tanhViewOf i (x i) (z i), tanhLocalPost bw s z) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin 2 => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  have h2x : reconstAdd (2 * x 0) (2 * x 1) = 2 * reconstAdd (x 0) (x 1) := by
    rw [reconstAdd_eq_add, reconstAdd_eq_add]; ring
  simp only [tanhProtocol, tanhWorld, sigmoidFunctionality, Steps.evalWith_oracle,
    Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt,
    twoPartyEmb_apply, PMF.map_bind, PMF.pure_map, h2x]
  rw [PMF.map]
  refine congrArg _ (funext fun z => congrArg PMF.pure ?_)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine PartyView.ext rfl rfl ?_
    exact Prod.ext (Round.received_oracle_ext fun _ hs => congrArg z hs) rfl
  · fin_cases i <;> simp [tanhLocalPost]

/-- Exact output correctness of Algorithm 4 (`main.tex:710-727`): on every execution in the
support of `tanhWorld`, the two output shares sum to `tanhProtocolTarget`. -/
theorem tanhProtocol_correct (l bw : ℕ) (s : ℤ) (x : Fin 2 → ZMod (2 ^ l))
    {res : ((i : Fin 2) → PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit)
        (tanhSchedule l bw) i) × (Fin 2 → ZMod (2 ^ bw))}
    (hres : res ∈ ((tanhProtocol l bw s).evalWith (tanhWorld l bw s) x).support) :
    reconstAdd (res.2 0) (res.2 1) = tanhProtocolTarget l bw s (reconstAdd (x 0) (x 1)) := by
  rw [evalWith_tanhProtocol, PMF.mem_support_map_iff] at hres
  rcases hres with ⟨z, hz, rfl⟩
  have hzs : z 0 + z 1 = sigmoidProtocolTarget l bw s (2 * reconstAdd (x 0) (x 1)) := by
    simpa [Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares _ hz
  rw [reconstAdd_eq_add]
  unfold tanhLocalPost tanhProtocolTarget
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  rw [← hzs]
  ring

/-- Exact marginal view independence for Algorithm 4: for every proper coalition `I ≠ univ`,
the coalition's real view distribution is uniform on `I → ZMod (2 ^ bw)` and completely
independent of the honest party's input. -/
theorem tanhProtocol_view_indep (l bw : ℕ) (s : ℤ) {I : Finset (Fin 2)} (hI : I ≠ Finset.univ)
    (x : Fin 2 → ZMod (2 ^ l)) :
    ((tanhProtocol l bw s).evalWith (tanhWorld l bw s) x).map (fun r => I.restrict r.1) =
      (PMF.uniformOfFintype ((i : I) → ZMod (2 ^ bw))).map
        (fun zI i => tanhViewOf i.1 (x i.1) (zI i)) := by
  rw [evalWith_tanhProtocol, PMF.map_comp]
  have hfn : ((fun r => I.restrict r.1) ∘
      fun z : Fin 2 → ZMod (2 ^ bw) => (fun i => tanhViewOf i (x i) (z i), tanhLocalPost bw s z)) =
      (fun zI (i : I) => tanhViewOf i.1 (x i.1) (zI i)) ∘ I.restrict := rfl
  rw [hfn, ← PMF.map_comp, ProbComp.eval_restrict_sampleAdditiveShares I hI]

/-- Proper-coalition simulator for Algorithm 4 against `tanhDoubledFunctionality`: given `yI`,
samples a uniform bit `bI` to recover a uniform preimage `zI` under doubling in `ZMod (2 ^ bw)`.
-/
noncomputable def tanhDoubledSim (l bw : ℕ) (s : ℤ) (I : Finset (Fin 2)) :
    CoalitionSimulator (tanhSchedule l bw)
      (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (fun _ => ZMod (2 ^ bw)) I :=
  fun xI yI => do
    let bI ← ProbComp.uniform ((i : I) → ZMod 2)
    let zI : (i : I) → ZMod (2 ^ bw) := fun i =>
      let evenVal : ZMod (2 ^ bw) := if i.1 = 0 then yI i + fix bw 1 s else yI i
      ((evenVal.val / 2 : ℕ) : ZMod (2 ^ bw)) +
        if bI i = 1 then ((2 ^ (bw - 1) : ℕ) : ZMod (2 ^ bw)) else 0
    return fun i => tanhViewOf i.1 (xI i) (zI i)

/-- Preimage decomposition under doubling in `ZMod (2 ^ bw)` (`1 ≤ bw`): for every
`a : ZMod (2 ^ bw)`, `(2 * a).val / 2 + (if msb a = 1 then 2^(bw - 1) else 0) = a`. -/
private theorem double_val_div_two_add_msb {bw : ℕ} (hbw : 1 ≤ bw) (a : ZMod (2 ^ bw)) :
    (((2 * a : ZMod (2 ^ bw)).val / 2 : ℕ) : ZMod (2 ^ bw)) +
      (if msb a = 1 then ((2 ^ (bw - 1) : ℕ) : ZMod (2 ^ bw)) else 0) = a := by
  have ha : a.val < 2 ^ bw := a.val_lt
  have hpow : 2 ^ bw = 2 * 2 ^ (bw - 1) := by
    have : bw = (bw - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have h2a : (2 * a : ZMod (2 ^ bw)).val = (2 * a.val) % 2 ^ bw := by
    have h := ZMod.val_add a a
    rw [← two_mul, ← two_mul] at h
    exact h
  rcases msb_eq_zero_or_one a with h0 | h1
  · have hlt : a.val < 2 ^ (bw - 1) := (msb_eq_zero_iff a).mp h0
    have hmod : (2 * a.val) % 2 ^ bw = 2 * a.val := Nat.mod_eq_of_lt (by omega)
    rw [h2a, hmod, h0]
    simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, add_zero,
      Nat.mul_div_right _ (by norm_num : 0 < 2), ZMod.natCast_zmod_val]
  · have hge : 2 ^ (bw - 1) ≤ a.val := (msb_eq_one_iff a).mp h1
    have hmod : (2 * a.val) % 2 ^ bw = 2 * a.val - 2 ^ bw := by
      have hsub : 2 * a.val = (2 * a.val - 2 ^ bw) + 2 ^ bw := by omega
      conv_lhs => rw [hsub, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hdiv : (2 * a.val - 2 ^ bw) / 2 = a.val - 2 ^ (bw - 1) := by omega
    rw [h2a, hmod, hdiv, h1]
    simp only [↓reduceIte, ← Nat.cast_add]
    rw [Nat.sub_add_cancel hge, ZMod.natCast_zmod_val]

/-- **Exact Doubled-Share Privacy of Algorithm 4 (`main.tex:729`, clarified)**: for `1 ≤ bw`,
Algorithm 4 satisfies exact `PerfectSemiHonestPrivateProper` with respect to
`tanhDoubledFunctionality`. -/
theorem perfectSemiHonestPrivateProper_tanhDoubled (l bw : ℕ) (hbw : 1 ≤ bw) (s : ℤ) :
    PerfectSemiHonestPrivateProper (tanhProtocol l bw s) (tanhWorld l bw s)
      (tanhDoubledFunctionality l bw s) (tanhDoubledSim l bw s) := by
  classical
  intro I hI x
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, j₀ ∉ I := by
    by_contra! h
    exact hI (Finset.eq_univ_iff_forall.mpr h)
  let E : Finset (Fin 2) := Finset.univ.erase j₀
  have hIE : I ⊆ E := fun i hi =>
    Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ hi), Finset.mem_univ i⟩
  set zVal : ZMod (2 ^ bw) := sigmoidProtocolTarget l bw s (2 * reconstAdd (x 0) (x 1))
  rw [Protocol.realJoint, evalWith_tanhProtocol, eval_idealJoint]
  simp only [tanhDoubledFunctionality, tanhDoubledSim, bind_pure_comp, ProbComp.eval_map,
    ProbComp.eval_uniform, PMF.bind_map, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
  rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀ zVal]
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
  have hpow : 2 ^ bw = 2 * 2 ^ (bw - 1) := by
    have : bw = (bw - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  let half : ZMod (2 ^ bw) := ((2 ^ (bw - 1) : ℕ) : ZMod (2 ^ bw))
  have h2half : (2 : ZMod (2 ^ bw)) * half = 0 := by
    have h : ((2 * 2 ^ (bw - 1) : ℕ) : ZMod (2 ^ bw)) = 0 := by
      rw [← hpow, ZMod.natCast_self]
    simpa [Nat.cast_mul, half] using h
  have hhalf_add : half + half = 0 := by
    rw [← two_mul]
    exact h2half
  let delta (cI : (i : I) → ZMod 2) : (k : E) → ZMod (2 ^ bw) := fun k =>
    if hk : k.1 ∈ I then if cI ⟨k.1, hk⟩ = 1 then half else 0 else 0
  have hdelta_add : ∀ (cI : (i : I) → ZMod 2), delta cI + delta cI = 0 := by
    intro cI
    ext k
    simp only [Pi.add_apply, Pi.zero_apply, delta]
    split_ifs <;> simp [hhalf_add]
  have hzmod2_add_self : ∀ a : ZMod 2, a + a = 0 := by decide
  have hzmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hshift_post : ∀ (cI : (i : I) → ZMod 2) (zE : (k : E) → ZMod (2 ^ bw)),
      tanhLocalPost bw s (ProbComp.completeSharesErase j₀ zVal (zE + delta cI)) =
        tanhLocalPost bw s (ProbComp.completeSharesErase j₀ zVal zE) := by
    intro cI zE
    ext i
    have hmul2 : ∀ k : E, 2 * delta cI k = 0 := by
      intro k; dsimp only [delta]; split_ifs <;> simp [h2half]
    have hmul2_sum : 2 * ∑ k : E, delta cI k = 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun k _ => hmul2 k
    have hdiff : ∀ p : Fin 2,
        2 * ProbComp.completeSharesErase j₀ zVal (zE + delta cI) p =
        2 * ProbComp.completeSharesErase j₀ zVal zE p := by
      intro p
      by_cases hp : p = j₀
      · subst hp
        simp only [ProbComp.completeSharesErase, ↓reduceDIte, Pi.add_apply,
          Finset.sum_add_distrib, mul_sub, mul_add]
        rw [hmul2_sum, add_zero]
      · simp only [ProbComp.completeSharesErase, hp, ↓reduceDIte, Pi.add_apply, mul_add]
        rw [hmul2 ⟨p, Finset.mem_erase.mpr ⟨hp, Finset.mem_univ p⟩⟩, add_zero]
    unfold tanhLocalPost
    split_ifs
    · rw [hdiff 0]
    · rw [hdiff 1]
  let msbI (zE : (k : E) → ZMod (2 ^ bw)) : (i : I) → ZMod 2 :=
    fun i => msb (zE ⟨i.1, hIE i.2⟩)
  let e : (((k : E) → ZMod (2 ^ bw)) × ((i : I) → ZMod 2)) ≃
      (((k : E) → ZMod (2 ^ bw)) × ((i : I) → ZMod 2)) :=
    { toFun := fun ⟨zE, bI⟩ => (zE + delta (bI + msbI zE), bI + msbI zE)
      invFun := fun ⟨zE', cI⟩ => (zE' + delta cI, cI + msbI (zE' + delta cI))
      left_inv := fun ⟨zE, bI⟩ => by
        dsimp only
        have hz : zE + delta (bI + msbI zE) + delta (bI + msbI zE) = zE := by
          rw [add_assoc, hdelta_add, add_zero]
        refine Prod.ext hz ?_
        rw [hz]
        ext i
        simp only [Pi.add_apply, add_assoc, hzmod2_add_self, add_zero]
      right_inv := fun ⟨zE', cI⟩ => by
        dsimp only
        have hc : cI + msbI (zE' + delta cI) + msbI (zE' + delta cI) = cI := by
          ext i
          simp only [Pi.add_apply, add_assoc, hzmod2_add_self, add_zero]
        refine Prod.ext ?_ hc
        rw [hc, add_assoc, hdelta_add, add_zero] }
  rw [Cslib.Probability.PMF.uniformOfFintype_bind_map]
  have hrhs_prod :
      (PMF.uniformOfFintype ((k : E) → ZMod (2 ^ bw))).map (fun zE =>
        (I.restrict (fun i => tanhViewOf i (x i) (ProbComp.completeSharesErase j₀ zVal zE i)),
          tanhLocalPost bw s (ProbComp.completeSharesErase j₀ zVal zE))) =
      (PMF.uniformOfFintype (((k : E) → ZMod (2 ^ bw)) × ((i : I) → ZMod 2))).map (fun p =>
        (I.restrict (fun i => tanhViewOf i (x i) (ProbComp.completeSharesErase j₀ zVal p.1 i)),
          tanhLocalPost bw s (ProbComp.completeSharesErase j₀ zVal p.1))) := by
    rw [← Cslib.Probability.PMF.uniformOfFintype_prod_map_fst
      (α := (k : E) → ZMod (2 ^ bw)) (β := (i : I) → ZMod 2), PMF.map_comp]
    rfl
  change _ = (PMF.uniformOfFintype ((k : E) → ZMod (2 ^ bw))).map _
  conv_rhs => rw [hrhs_prod, ← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  refine congrArg (PMF.uniformOfFintype _).map (funext fun ⟨zE, bI⟩ => ?_)
  dsimp only [Function.comp_def, e]
  refine Prod.ext (funext fun i => ?_) (hshift_post (bI + msbI zE) zE).symm
  have hi_ne : i.1 ≠ j₀ := fun h => hj₀ (h ▸ i.2)
  have hci : ProbComp.completeSharesErase j₀ zVal zE i.1 = zE ⟨i.1, hIE i.2⟩ := by
    simp [ProbComp.completeSharesErase, hi_ne]
  have hci' : ProbComp.completeSharesErase j₀ zVal (zE + delta (bI + msbI zE)) i.1 =
      zE ⟨i.1, hIE i.2⟩ + (if bI i + msb (zE ⟨i.1, hIE i.2⟩) = 1 then half else 0) := by
    simp [ProbComp.completeSharesErase, hi_ne, delta, i.2, msbI]
  have heven : (if i.1 = 0 then
        tanhLocalPost bw s (ProbComp.completeSharesErase j₀ zVal zE) i.1 + fix bw 1 s
      else tanhLocalPost bw s (ProbComp.completeSharesErase j₀ zVal zE) i.1) =
      2 * zE ⟨i.1, hIE i.2⟩ := by
    rw [← hci]
    unfold tanhLocalPost
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceIte, sub_add_cancel]
    · have h1 : i.1 = 1 := by omega
      simp only [h1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  have hsim_eq :
      ((((if i.1 = 0 then
          tanhLocalPost bw s (ProbComp.completeSharesErase j₀ zVal zE) i.1 + fix bw 1 s
        else tanhLocalPost bw s (ProbComp.completeSharesErase j₀ zVal zE) i.1).val / 2 : ℕ) :
        ZMod (2 ^ bw)) + if bI i = 1 then half else 0) =
      zE ⟨i.1, hIE i.2⟩ + (if bI i + msb (zE ⟨i.1, hIE i.2⟩) = 1 then half else 0) := by
    rw [heven]
    have hpre : (((2 * zE ⟨i.1, hIE i.2⟩ : ZMod (2 ^ bw)).val / 2 : ℕ) : ZMod (2 ^ bw)) +
        (if msb (zE ⟨i.1, hIE i.2⟩) = 1 then half else 0) = zE ⟨i.1, hIE i.2⟩ :=
      double_val_div_two_add_msb hbw (zE ⟨i.1, hIE i.2⟩)
    rcases msb_eq_zero_or_one (zE ⟨i.1, hIE i.2⟩) with hm | hm
    · rcases hzmod2_cases (bI i) with hb0 | hb1
      · simp only [hm, hb0, add_zero, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte] at hpre ⊢
        exact hpre
      · simp only [hm, hb1, add_zero, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte] at hpre ⊢
        exact congrArg (· + half) hpre
    · rcases hzmod2_cases (bI i) with hb0 | hb1
      · simp only [hm, hb0, zero_add, add_zero,
          show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte] at hpre ⊢
        calc
          (((2 * zE ⟨i.1, hIE i.2⟩ : ZMod (2 ^ bw)).val / 2 : ℕ) : ZMod (2 ^ bw)) =
              (((2 * zE ⟨i.1, hIE i.2⟩ : ZMod (2 ^ bw)).val / 2 : ℕ) : ZMod (2 ^ bw)) +
                (half + half) := by rw [hhalf_add, add_zero]
          _ = zE ⟨i.1, hIE i.2⟩ + half := by rw [← add_assoc, hpre]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp only [hm, hb1, h11, add_zero,
          show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte] at hpre ⊢
        exact hpre
  simp only [Finset.restrict_def, Equiv.coe_fn_mk]
  exact congrArg (tanhViewOf i.1 (x i.1)) (hsim_eq.trans hci'.symm)

/-- **Disproof Step 1 (`main.tex:724-725, 729`)**: for every `1 ≤ bw`, every execution of
Algorithm 4 produces an EVEN output share `[y]_2` (`Even (res.2 1).val`). -/
theorem tanhProtocol_party1_output_even {l bw : ℕ} (hbw : 1 ≤ bw) (s : ℤ)
    (x : Fin 2 → ZMod (2 ^ l))
    {res : ((i : Fin 2) → PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit)
        (tanhSchedule l bw) i) × (Fin 2 → ZMod (2 ^ bw))}
    (hres : res ∈ ((tanhProtocol l bw s).evalWith (tanhWorld l bw s) x).support) :
    Even (res.2 1).val := by
  rw [evalWith_tanhProtocol, PMF.mem_support_map_iff] at hres
  rcases hres with ⟨z, _, rfl⟩
  simp only [tanhLocalPost, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  have h2z : (2 * z 1 : ZMod (2 ^ bw)).val = (2 * (z 1).val) % 2 ^ bw := by
    have h := ZMod.val_add (z 1) (z 1)
    rw [← two_mul, ← two_mul] at h
    exact h
  rw [h2z]
  have hpow : 2 ∣ 2 ^ bw := dvd_pow_self 2 (by omega)
  have hdvd : 2 ∣ (2 * (z 1).val) % 2 ^ bw :=
    (Nat.dvd_mod_iff hpow).mpr (dvd_mul_right 2 _)
  exact even_iff_two_dvd.mpr hdvd

/-- **Disproof Step 2 (`main.tex:729`)**: for every `1 ≤ bw`, party 2's output share `[y]_2`
in Algorithm 4 is NOT uniformly distributed over `ZMod (2 ^ bw)` (it assigns probability `0`
to `1 : ZMod (2 ^ bw)` whereas the uniform distribution assigns `(2 ^ bw)⁻¹ ≠ 0`). -/
theorem tanhProtocol_output_not_uniform {l bw : ℕ} (hbw : 1 ≤ bw) (s : ℤ)
    (x : Fin 2 → ZMod (2 ^ l)) :
    ((tanhProtocol l bw s).evalWith (tanhWorld l bw s) x).map (fun r => r.2 1) ≠
      PMF.uniformOfFintype (ZMod (2 ^ bw)) := by
  intro heq
  have h1 := congrFun (congrArg DFunLike.coe heq) (1 : ZMod (2 ^ bw))
  have hlhs : (((tanhProtocol l bw s).evalWith (tanhWorld l bw s) x).map (fun r => r.2 1))
      (1 : ZMod (2 ^ bw)) = 0 := by
    by_contra hne
    have hmem : (1 : ZMod (2 ^ bw)) ∈
        (((tanhProtocol l bw s).evalWith (tanhWorld l bw s) x).map (fun r => r.2 1)).support := by
      rwa [PMF.mem_support_iff]
    rw [PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨res, hres, hval⟩
    have heven := tanhProtocol_party1_output_even hbw s x hres
    rw [hval] at heven
    have hgt : 1 < 2 ^ bw := Nat.one_lt_pow (by omega) (by norm_num)
    have h1val : (1 : ZMod (2 ^ bw)).val = 1 := by
      have hcast : ((1 : ℕ) : ZMod (2 ^ bw)) = 1 := Nat.cast_one
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hgt]
    rw [h1val] at heven
    exact Nat.not_even_one heven
  have hrhs : (PMF.uniformOfFintype (ZMod (2 ^ bw))) (1 : ZMod (2 ^ bw)) ≠ 0 := by
    rw [PMF.uniformOfFintype_apply, ZMod.card]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  exact hrhs (hlhs ▸ h1.symm)

/-- Explicit 1-line parity distinguisher testing whether party 2's output share `[y]_2` is even. -/
def tanhParityDistinguisher {l bw : ℕ} (I : Finset (Fin 2)) :
    (((i : I) → PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit)
        (tanhSchedule l bw) i) × (Fin 2 → ZMod (2 ^ bw))) → ProbComp Bool :=
  fun p => pure (decide (Even (p.2 1).val))

private theorem card_even_zmod_pow {bw : ℕ} (hbw : 1 ≤ bw) :
    (Finset.univ.filter (fun a : ZMod (2 ^ bw) => Even a.val)).card = 2 ^ (bw - 1) := by
  have hpow : 2 ^ bw = 2 * 2 ^ (bw - 1) := by
    have : bw = (bw - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  let f : Fin (2 ^ (bw - 1)) → ZMod (2 ^ bw) := fun k => ((2 * k.val : ℕ) : ZMod (2 ^ bw))
  have hcard : (Finset.univ.filter (fun a : ZMod (2 ^ bw) => Even a.val)).card =
      (Finset.univ : Finset (Fin (2 ^ (bw - 1)))).card := by
    symm
    apply Finset.card_bij (fun k _ => f k)
    · intro k _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hlt : 2 * k.val < 2 ^ bw := by omega
      have hval : (f k).val = 2 * k.val := by
        dsimp only [f]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hval]
      exact even_two_mul k.val
    · intro k₁ _ k₂ _ heq
      have h1 : (f k₁).val = 2 * k₁.val := by
        dsimp only [f]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have h2 : (f k₂).val = 2 * k₂.val := by
        dsimp only [f]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hval := congrArg ZMod.val heq
      rw [h1, h2] at hval
      exact Fin.ext (by omega)
    · intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨k, hk⟩ := even_iff_two_dvd.mp ha.2
      have ha_lt : a.val < 2 ^ bw := a.val_lt
      refine ⟨⟨k, by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only [f]
      rw [← hk, ZMod.natCast_zmod_val]
  simpa using hcard

/-- **Disproof Step 3 (`main.tex:729`)**: for every `1 ≤ bw`, every coalition `I`, every
simulator `S`, and every input `x`, `tanhParityDistinguisher` achieves exact distinguishing
advantage `1 / 2` between Algorithm 4 and `tanhUniformFunctionality`. -/
theorem tanhProtocol_parity_advantage {l bw : ℕ} (hbw : 1 ≤ bw) (s : ℤ)
    (I : Finset (Fin 2))
    (S : CoalitionSimulator (tanhSchedule l bw)
      (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (fun _ => ZMod (2 ^ bw)) I)
    (x : Fin 2 → ZMod (2 ^ l)) :
    semiHonestAdvantage (tanhProtocol l bw s) (tanhWorld l bw s)
      (tanhUniformFunctionality l bw s) I S x (tanhParityDistinguisher I) = 1 / 2 := by
  have hreal :
      (((tanhProtocol l bw s).realJoint (tanhWorld l bw s) I x).bind
        fun r => ProbComp.eval (tanhParityDistinguisher I r)) = PMF.pure true := by
    rw [Protocol.realJoint, PMF.bind_map]
    have hsupp : ∀ r ∈ ((tanhProtocol l bw s).evalWith (tanhWorld l bw s) x).support,
        ((fun r => ProbComp.eval (tanhParityDistinguisher I r)) ∘
          Prod.map I.restrict id) r = PMF.pure true := by
      intro r hr
      have hev := tanhProtocol_party1_output_even hbw s x hr
      simp [tanhParityDistinguisher, hev]
    rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ hsupp, PMF.bind_const]
  have hideal :
      (ProbComp.eval (idealJoint (tanhUniformFunctionality l bw s) I S x >>=
        tanhParityDistinguisher I)) true = (1 / 2 : ℝ≥0∞) := by
    rw [ProbComp.eval_bind, eval_idealJoint]
    have hinner : ∀ y : Fin 2 → ZMod (2 ^ bw),
        ((ProbComp.eval (S (I.restrict x) (I.restrict y))).map (·, y)).bind
          (fun r => ProbComp.eval (tanhParityDistinguisher I r)) =
        PMF.pure (decide (Even (y 1).val)) := by
      intro y
      rw [PMF.bind_map]
      have hconst : ((fun r => ProbComp.eval (tanhParityDistinguisher (l := l) I r)) ∘ (·, y)) =
          fun _ => PMF.pure (decide (Even (y 1).val)) := by
        funext v
        simp [tanhParityDistinguisher]
      rw [hconst, PMF.bind_const]
    simp only [tanhUniformFunctionality, PMF.bind_bind, hinner]
    have hproj :
        (ProbComp.eval (ProbComp.sampleAdditiveShares 2
            (tanhProtocolTarget l bw s (reconstAdd (x 0) (x 1))))).bind
          (fun y => PMF.pure (decide (Even (y 1).val))) =
        (PMF.uniformOfFintype (ZMod (2 ^ bw))).bind
          (fun a => PMF.pure (decide (Even a.val))) := by
      have h1 : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
      have hm := ProbComp.eval_restrict_sampleAdditiveShares ({1} : Finset (Fin 2)) h1
        (tanhProtocolTarget l bw s (reconstAdd (x 0) (x 1)))
      let e : ((i : ({1} : Finset (Fin 2))) → ZMod (2 ^ bw)) ≃ ZMod (2 ^ bw) :=
        { toFun := fun f => f ⟨1, Finset.mem_singleton_self 1⟩
          invFun := fun a _ => a
          left_inv := fun f => funext fun ⟨i, hi⟩ => by
            obtain rfl := Finset.mem_singleton.mp hi; rfl
          right_inv := fun _ => rfl }
      have hmarg :
          (ProbComp.eval (ProbComp.sampleAdditiveShares 2
            (tanhProtocolTarget l bw s (reconstAdd (x 0) (x 1))))).map (fun y => y 1) =
          PMF.uniformOfFintype (ZMod (2 ^ bw)) := by
        have hcomp : (fun y : Fin 2 → ZMod (2 ^ bw) => y 1) = e ∘ ({1} : Finset (Fin 2)).restrict :=
          rfl
        rw [hcomp, ← PMF.map_comp, hm, PMF.uniformOfFintype_map_equiv e]
      rw [← hmarg, PMF.bind_map]
      rfl
    rw [hproj, PMF.bind_apply]
    have htsum :
        (∑' a : ZMod (2 ^ bw),
          PMF.uniformOfFintype (ZMod (2 ^ bw)) a * PMF.pure (decide (Even a.val)) true) =
        ∑ a ∈ Finset.univ.filter (fun a : ZMod (2 ^ bw) => Even a.val),
          ((2 ^ bw : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [tsum_fintype, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [PMF.uniformOfFintype_apply, ZMod.card, PMF.pure_apply]
      by_cases hev : Even a.val
      · simp [hev]
      · simp [hev]
    rw [htsum, Finset.sum_const, card_even_zmod_pow hbw, nsmul_eq_mul]
    have hpow : (2 : ℕ) ^ bw = 2 * 2 ^ (bw - 1) := by
      have : bw = (bw - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [hpow, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have hne0 : ((2 ^ (bw - 1) : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hnet : ((2 ^ (bw - 1) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [mul_left_comm, ENNReal.mul_inv_cancel hne0 hnet, mul_one, Nat.cast_ofNat, one_div]
  apply NNReal.coe_injective
  rw [semiHonestAdvantage, hreal, Game.coe_advantage, Game.coe_succProbability,
    Game.coe_succProbability, hideal, PMF.pure_apply_self]
  norm_num

/-- **Disproof Corollary (`main.tex:729`)**: for every `1 ≤ bw`, Algorithm 4 as written cannot
realize the standard uniform-share ideal functionality `tanhUniformFunctionality` under
`PerfectSemiHonestPrivateProper` (for any simulator `S`). -/
theorem tanhProtocol_not_private_uniform {l bw : ℕ} (hbw : 1 ≤ bw) (s : ℤ) :
    ¬ ∃ S, PerfectSemiHonestPrivateProper (tanhProtocol l bw s) (tanhWorld l bw s)
      (tanhUniformFunctionality l bw s) S := by
  rintro ⟨S, hS⟩
  have hI : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hzero := (semiHonestAdvantage_eq_zero_iff _ _ _ _ _ _).mpr
    (hS {1} hI (fun _ => 0)) (tanhParityDistinguisher {1})
  have hhalf := tanhProtocol_parity_advantage hbw s {1} (S {1}) (fun _ => 0)
  rw [hzero] at hhalf
  norm_num at hhalf

/-! ### Sharp Repair of Algorithm 4: Zero-Share Refresh Restores Uniform-Share Privacy -/

/-- Oracle operations for the repaired Tanh protocol: `F_sigmoid` plus a zero-share refresh
`F_Reshare`. -/
inductive TanhRefreshedOp : Type where
  | sigmoid
  | reshare
  deriving DecidableEq, Repr

/-- Multi-oracle specification for the repaired Tanh protocol. -/
@[expose, reducible] def tanhRefreshedSpec (l bw : ℕ) : MultiOracleSpec where
  Op := TanhRefreshedOp
  arity _ := 2
  Query
    | .sigmoid, _ => ZMod (2 ^ l)
    | .reshare, _ => Unit
  Answer
    | .sigmoid, _ => ZMod (2 ^ bw)
    | .reshare, _ => ZMod (2 ^ bw)

/-- Ideal memoryless world for `tanhRefreshedSpec`: `F_sigmoid` and uniform zero-share
`sampleAdditiveShares 2 0`. -/
noncomputable def tanhRefreshedWorld (l bw : ℕ) (s : ℤ) :
    MultiOracleWorld (tanhRefreshedSpec l bw)
  | .sigmoid, q => sigmoidFunctionality l bw s q
  | .reshare, _ => ProbComp.sampleAdditiveShares 2 (G := ZMod (2 ^ bw)) 0

/-- 2-call synchronous schedule of the repaired Tanh protocol. -/
@[expose, reducible] def tanhRefreshedSchedule (l bw : ℕ) : Schedule 2 (tanhRefreshedSpec l bw) :=
  [.oracle TanhRefreshedOp.sigmoid twoPartyEmb, .oracle TanhRefreshedOp.reshare twoPartyEmb]

/-- Repaired Algorithm 4: adds a fresh additive zero-share `[r]_i` (with `[r]_0 + [r]_1 = 0`)
after the local doubling step so the output shares `[y]_i` are genuinely uniform over
`ZMod (2 ^ bw)`. -/
noncomputable def tanhProtocolRefreshed (l bw : ℕ) (s : ℤ) :
    Protocol 2 (tanhRefreshedSpec l bw) (tanhRefreshedSchedule l bw)
      (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (fun _ => ZMod (2 ^ bw)) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (spec := tanhRefreshedSpec l bw) (op := TanhRefreshedOp.sigmoid)
      (parties := twoPartyEmb) (fun _ st => 2 * st.1) <|
    Steps.oracle (spec := tanhRefreshedSpec l bw) (op := TanhRefreshedOp.reshare)
      (parties := twoPartyEmb) (fun _ _ => ()) <|
    Steps.done (fun p st =>
      (if p = 0 then 2 * st.1.2 p rfl - fix bw 1 s else 2 * st.1.2 p rfl) + st.2 p rfl)

private def tanhRefreshedViewOf {l bw : ℕ} (i : Fin 2) (xi : ZMod (2 ^ l))
    (zi ri : ZMod (2 ^ bw)) :
    PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (tanhRefreshedSchedule l bw) i where
  input := xi
  coins := ()
  received := (fun _ _ => zi, fun _ _ => ri, ())

private theorem evalWith_tanhProtocolRefreshed (l bw : ℕ) (s : ℤ) (x : Fin 2 → ZMod (2 ^ l)) :
    (tanhProtocolRefreshed l bw s).evalWith (tanhRefreshedWorld l bw s) x =
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2
          (sigmoidProtocolTarget l bw s (2 * reconstAdd (x 0) (x 1))))).bind fun z =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (0 : ZMod (2 ^ bw)))).map fun r =>
        (fun i => tanhRefreshedViewOf i (x i) (z i) (r i), tanhLocalPost bw s z + r) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin 2 => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  have h2x : reconstAdd (2 * x 0) (2 * x 1) = 2 * reconstAdd (x 0) (x 1) := by
    rw [reconstAdd_eq_add, reconstAdd_eq_add]; ring
  simp only [tanhProtocolRefreshed, tanhRefreshedWorld, sigmoidFunctionality, Steps.evalWith_oracle,
    Steps.evalWith_done, Protocol.outputOfView, Steps.outputAt,
    twoPartyEmb_apply, PMF.map_bind, PMF.pure_map, h2x]
  refine congrArg _ (funext fun z => congrArg _ (funext fun r => congrArg PMF.pure ?_))
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine PartyView.ext rfl rfl ?_
    exact Prod.ext (Round.received_oracle_ext fun _ hs => congrArg z hs)
      (Prod.ext (Round.received_oracle_ext fun _ hs => congrArg r hs) rfl)
  · fin_cases i <;> simp [tanhLocalPost]

/-- Exact output correctness of the repaired Tanh protocol. -/
theorem tanhProtocolRefreshed_correct (l bw : ℕ) (s : ℤ) (x : Fin 2 → ZMod (2 ^ l))
    {res : ((i : Fin 2) → PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit)
        (tanhRefreshedSchedule l bw) i) × (Fin 2 → ZMod (2 ^ bw))}
    (hres : res ∈ ((tanhProtocolRefreshed l bw s).evalWith (tanhRefreshedWorld l bw s) x).support) :
    reconstAdd (res.2 0) (res.2 1) = tanhProtocolTarget l bw s (reconstAdd (x 0) (x 1)) := by
  rw [evalWith_tanhProtocolRefreshed] at hres
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hres
  rcases hres with ⟨z, hz, r, hr, rfl⟩
  have hzs : z 0 + z 1 = sigmoidProtocolTarget l bw s (2 * reconstAdd (x 0) (x 1)) := by
    simpa [Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares _ hz
  have hrs : r 0 + r 1 = 0 := by
    simpa [Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares _ hr
  rw [reconstAdd_eq_add]
  unfold tanhLocalPost tanhProtocolTarget
  simp only [Pi.add_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  have hsum : 2 * z 0 - fix bw 1 s + r 0 + (2 * z 1 + r 1) =
      2 * (z 0 + z 1) - fix bw 1 s + (r 0 + r 1) := by ring
  rw [hsum, hzs, hrs, add_zero]

/-- Proper-coalition simulator for `tanhProtocolRefreshed`: samples uniform `zI` and sets
`rI := yI - tanhLocalPost(zI)`. -/
noncomputable def tanhRefreshedSim (l bw : ℕ) (s : ℤ) (I : Finset (Fin 2)) :
    CoalitionSimulator (tanhRefreshedSchedule l bw)
      (fun _ => ZMod (2 ^ l)) (fun _ => Unit) (fun _ => ZMod (2 ^ bw)) I :=
  fun xI yI => do
    let zI ← ProbComp.uniform ((i : I) → ZMod (2 ^ bw))
    let rI : (i : I) → ZMod (2 ^ bw) := fun i =>
      yI i - (if i.1 = 0 then 2 * zI i - fix bw 1 s else 2 * zI i)
    return fun i => tanhRefreshedViewOf i.1 (xI i) (zI i) (rI i)

/-- **Repaired Uniform-Share Security of Algorithm 4**: `tanhProtocolRefreshed` satisfies exact
`PerfectSemiHonestPrivateProper` against the standard uniform-share ideal functionality
`tanhUniformFunctionality`. -/
theorem perfectSemiHonestPrivateProper_tanhProtocolRefreshed (l bw : ℕ) (s : ℤ) :
    PerfectSemiHonestPrivateProper (tanhProtocolRefreshed l bw s) (tanhRefreshedWorld l bw s)
      (tanhUniformFunctionality l bw s) (tanhRefreshedSim l bw s) := by
  intro I hI x
  symm
  rw [Protocol.realJoint, evalWith_tanhProtocolRefreshed]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
  set zVal : ZMod (2 ^ bw) := sigmoidProtocolTarget l bw s (2 * reconstAdd (x 0) (x 1))
  set target : ZMod (2 ^ bw) := tanhProtocolTarget l bw s (reconstAdd (x 0) (x 1))
  let tail : ((i : I) → ZMod (2 ^ bw)) →
      PMF (((i : I) → PartyView (fun _ => ZMod (2 ^ l)) (fun _ => Unit)
        (tanhRefreshedSchedule l bw) i) × (Fin 2 → ZMod (2 ^ bw))) :=
    fun zI =>
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 target)).map fun y' =>
        (fun i : I => tanhRefreshedViewOf i.1 (x i.1) (zI i)
          (y' i.1 - (if i.1 = 0 then 2 * zI i - fix bw 1 s else 2 * zI i)), y')
  have hred :
      (ProbComp.eval (ProbComp.sampleAdditiveShares 2 zVal)).bind (fun z =>
        (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (0 : ZMod (2 ^ bw)))).map fun r =>
          (I.restrict fun i => tanhRefreshedViewOf i (x i) (z i) (r i),
            tanhLocalPost bw s z + r)) =
      (PMF.uniformOfFintype ((i : I) → ZMod (2 ^ bw))).bind tail := by
    refine bind_sampleAdditiveShares_of_restrict hI zVal _ tail fun z hz => ?_
    have hy_sum : tanhLocalPost bw s z 0 + tanhLocalPost bw s z 1 = target := by
      unfold tanhLocalPost target tanhProtocolTarget
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      dsimp only [zVal] at hz
      rw [← hz]
      ring
    have hres_post : I.restrict (tanhLocalPost bw s z) =
        fun i : I => if i.1 = 0 then 2 * I.restrict z i - fix bw 1 s else 2 * I.restrict z i := by
      ext ⟨i, hi⟩
      fin_cases i <;> simp [tanhLocalPost]
    change (ProbComp.eval (ProbComp.sampleAdditiveShares 2 (0 : ZMod (2 ^ bw)))).map
      (fun r => (fun i : I => tanhRefreshedViewOf i.1 (x i.1) (I.restrict z i) (I.restrict r i),
        tanhLocalPost bw s z + r)) = _
    rw [bind_add_zeroShares_refresh hI target (tanhLocalPost bw s z) hy_sum
      (fun rI y' => (fun i : I => tanhRefreshedViewOf i.1 (x i.1) (I.restrict z i) (rI i), y')),
      hres_post]
    rfl
  rw [hred, eval_idealJoint]
  simp only [tanhUniformFunctionality, tanhRefreshedSim, bind_pure_comp,
    ProbComp.eval_map, ProbComp.eval_uniform, Function.comp_def, Finset.restrict_def,
    tail, PMF.map, PMF.bind_bind, PMF.pure_bind]
  symm
  rw [PMF.bind_comm]

end Papers.arxiv_2403_00239
