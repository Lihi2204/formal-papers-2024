module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Yin Mo, Yingjian Liu, Lei
   Zhang, Xin Wang, "Quantum Algorithm for Reversing Unknown Unitary Evolutions",
   arXiv:2403.04704, https://arxiv.org/abs/2403.04704. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2403_04704.OracleCircuit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Unitary Reversal Algorithm (QURA), Theorem 1, Remark 1, and Algorithm 1

This module constructs the explicit, $U$-independent Quantum Unitary Reversal Algorithm (QURA)
circuit `quraCircuit` in the parallel-oracle model (`OracleCircuit`), combining the duality-based
amplitude amplifier (`Amplifier`) with Miyazaki's parallel complex conjugation subcircuit
(`ComplexConjugation`), and proves:

* **Theorem 1 (`\label{thm:unitary inv cir exist}`, `main.tex:591-593`)**:
  `thm_unitary_inv_cir_exist` — for every dimension $d \ge 1$, there exists a fixed
  ($U$-independent) quantum oracle circuit using $d \lceil \pi / (2 \Delta_d) \rceil - 1$ calls to
  $U$ that deterministically implements $U^\dagger$ on arbitrary $U \in U(d)$ (exact quantum
  channel $\rho \mapsto U^\dagger \rho U$ via `Cslib.Quantum.partialTraceLeft`, exact state
  $U^\dagger \ket{\varphi}$ on $U \in SU(d)$, and exact up to global phase $(\det U)^{m+1}$ on
  $U \in U(d)$).
* **Remark 1 (`main.tex:595-598`, `634`, `645`)**: exact query count $5$ at $d = 2$ and upper
  bound $< \frac{\pi}{2} d^2 + d - 1$, parallel oracle depth
  $2\lceil\pi/(2\Delta_d)\rceil - 1 < \pi d + 1 = O(d)$, ancilla dimension $2 d^d$
  (`rem_qura_ancilla_card`), and the $(U, U^*)$ query count conversion of Theorem S7
  (`main.tex:1166`).
* **Algorithm 1 (`\label{alg:qura}`, `main.tex:647-660`)**: step-by-step verification
  (`alg_qura_init`, `alg_qura_loop_invariant`, `alg_qura_correct`).

## Main definitions

* `Papers.arxiv_2403_04704.encoderCircuit`, `xDecoderCircuit`, `ampGeneralCircuit`,
  `ampModCircuit`: explicit $U$-independent QURA subcircuits.
* `Papers.arxiv_2403_04704.quraCircuit`: full QURA circuit for every dimension $d \ge 1$.

## Main results

* `Papers.arxiv_2403_04704.thm_unitary_inv_cir_exist`: Theorem 1.
* `Papers.arxiv_2403_04704.rem_qura_queryCount_two`, `rem_qura_queryCount_bound`,
  `rem_qura_oracleDepth_eq`, `rem_qura_oracleDepth_bound`, `rem_thm_s7_query_conversion`:
  Remark 1 resource bounds.
* `Papers.arxiv_2403_04704.alg_qura_init`, `alg_qura_loop_invariant`, `alg_qura_correct`:
  Algorithm 1.
-/

public section

namespace Papers.arxiv_2403_04704

open Matrix Finset
open scoped Kronecker

section QuraCircuitConstruction

/-- Pre-oracle fixed unitary of `encoder U`:
`(ctrlClockLeft d)ᴴ * ctrlShiftRight d * ((FT† ⊗ FT†) ⊗ 1)`. -/
noncomputable def encoderPreMatrix (d : ℕ) [NeZero d] :
    Matrix ((ZMod d × ZMod d) × ZMod d) ((ZMod d × ZMod d) × ZMod d) ℂ :=
  (ctrlClockLeft d)ᴴ * ctrlShiftRight d *
    (((Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ ⊗ₖ
      (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ) ⊗ₖ
      (1 : Matrix (ZMod d) (ZMod d) ℂ))

/-- Post-oracle fixed unitary of `encoder U`:
`((FT† ⊗ FT†) ⊗ 1) * ctrlClockLeft d * ctrlShiftRight d`. -/
noncomputable def encoderPostMatrix (d : ℕ) [NeZero d] :
    Matrix ((ZMod d × ZMod d) × ZMod d) ((ZMod d × ZMod d) × ZMod d) ℂ :=
  (((Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ ⊗ₖ
    (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ) ⊗ₖ
    (1 : Matrix (ZMod d) (ZMod d) ℂ)) *
    ctrlClockLeft d * ctrlShiftRight d

/-- Pre-oracle fixed unitary of `selectDecoder U`: `ctrlShiftLeftInv d * ctrlClockRight d`. -/
noncomputable def decoderPreMatrix (d : ℕ) [NeZero d] :
    Matrix ((ZMod d × ZMod d) × ZMod d) ((ZMod d × ZMod d) × ZMod d) ℂ :=
  ctrlShiftLeftInv d * ctrlClockRight d

/-- Post-oracle fixed unitary of `selectDecoder U`:
`ctrlShiftLeftInv d * (ctrlClockRight d)ᴴ`. -/
noncomputable def decoderPostMatrix (d : ℕ) [NeZero d] :
    Matrix ((ZMod d × ZMod d) × ZMod d) ((ZMod d × ZMod d) × ZMod d) ℂ :=
  ctrlShiftLeftInv d * (ctrlClockRight d)ᴴ

private theorem conjTranspose_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A ∈ unitaryGroup ι ℂ) :
    Aᴴ ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp hA

theorem encoderPreMatrix_mem_unitaryGroup (d : ℕ) [NeZero d] :
    encoderPreMatrix d ∈ unitaryGroup ((ZMod d × ZMod d) × ZMod d) ℂ := by
  unfold encoderPreMatrix
  have hQ : (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ ∈ unitaryGroup (ZMod d) ℂ :=
    conjTranspose_mem_unitaryGroup (Cslib.Quantum.qft d).2
  exact mul_mem (mul_mem (conjTranspose_mem_unitaryGroup ctrlClockLeft_mem_unitaryGroup)
    ctrlShiftRight_mem_unitaryGroup)
    (kronecker_mem_unitaryGroup (kronecker_mem_unitaryGroup hQ hQ) (one_mem _))

theorem encoderPostMatrix_mem_unitaryGroup (d : ℕ) [NeZero d] :
    encoderPostMatrix d ∈ unitaryGroup ((ZMod d × ZMod d) × ZMod d) ℂ := by
  unfold encoderPostMatrix
  have hQ : (Cslib.Quantum.qft d : Matrix (ZMod d) (ZMod d) ℂ)ᴴ ∈ unitaryGroup (ZMod d) ℂ :=
    conjTranspose_mem_unitaryGroup (Cslib.Quantum.qft d).2
  exact mul_mem (mul_mem
    (kronecker_mem_unitaryGroup (kronecker_mem_unitaryGroup hQ hQ) (one_mem _))
    ctrlClockLeft_mem_unitaryGroup)
    ctrlShiftRight_mem_unitaryGroup

theorem decoderPreMatrix_mem_unitaryGroup (d : ℕ) [NeZero d] :
    decoderPreMatrix d ∈ unitaryGroup ((ZMod d × ZMod d) × ZMod d) ℂ :=
  mul_mem ctrlShiftLeftInv_mem_unitaryGroup ctrlClockRight_mem_unitaryGroup

theorem decoderPostMatrix_mem_unitaryGroup (d : ℕ) [NeZero d] :
    decoderPostMatrix d ∈ unitaryGroup ((ZMod d × ZMod d) × ZMod d) ℂ :=
  mul_mem ctrlShiftLeftInv_mem_unitaryGroup
    (conjTranspose_mem_unitaryGroup ctrlClockRight_mem_unitaryGroup)

theorem encoder_eq_post_mul_pre {d : ℕ} [NeZero d] (U : Matrix (ZMod d) (ZMod d) ℂ) :
    encoder U =
      encoderPostMatrix d *
        ((1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ U.map star) *
        encoderPreMatrix d := by
  rw [encoder_eq_qft_mul, selectEncoderFT_eq_gate_prod]
  unfold encoderPostMatrix encoderPreMatrix
  simp only [Matrix.mul_assoc]

theorem selectDecoder_eq_post_mul_pre {d : ℕ} [NeZero d] (U : Matrix (ZMod d) (ZMod d) ℂ) :
    selectDecoder U =
      decoderPostMatrix d *
        ((1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ U) *
        decoderPreMatrix d := by
  rw [selectDecoder_eq_gate_prod]
  unfold decoderPostMatrix decoderPreMatrix
  simp only [Matrix.mul_assoc]

/-- Explicit `d - 1`-query, depth-`1` oracle subcircuit realizing `𝟙_2 ⊗ E(U)` (up to global phase
`det U`) using Miyazaki's parallel complex conjugation unitary `W`. -/
noncomputable def encoderCircuit {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ) :
    QuditOracleCircuit (QuraCtrlAnc d) d (d - 1) :=
  let hk : 0 < d - 1 := by omega
  let preU : unitaryGroup (QuraCtrlAnc d × (Fin (d - 1) → ZMod d)) ℂ :=
    ⟨liftAmpToWire0 hk ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoderPreMatrix d),
      liftAmpToWire0_mem_unitaryGroup hk
        (kronecker_mem_unitaryGroup (one_mem _) (encoderPreMatrix_mem_unitaryGroup d))⟩
  let postU : unitaryGroup (QuraCtrlAnc d × (Fin (d - 1) → ZMod d)) ℂ :=
    ⟨liftAmpToWire0 hk ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoderPostMatrix d),
      liftAmpToWire0_mem_unitaryGroup hk
        (kronecker_mem_unitaryGroup (one_mem _) (encoderPostMatrix_mem_unitaryGroup d))⟩
  let liftW : unitaryGroup (QuraCtrlAnc d × (Fin (d - 1) → ZMod d)) ℂ :=
    ⟨(1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ
        (W : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ),
      kronecker_mem_unitaryGroup (one_mem _) W.2⟩
  let liftWstar : unitaryGroup (QuraCtrlAnc d × (Fin (d - 1) → ZMod d)) ℂ :=
    ⟨(1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ
        (W : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ)ᴴ,
      kronecker_mem_unitaryGroup (one_mem _) (conjTranspose_mem_unitaryGroup W.2)⟩
  [.fixed preU, .fixed liftW, .parallelOracle Finset.univ, .fixed liftWstar, .fixed postU]

/-- Explicit `1`-query, depth-`1` oracle subcircuit realizing `X ⊗ D(U)`. -/
noncomputable def xDecoderCircuit {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    QuditOracleCircuit (QuraCtrlAnc d) d (d - 1) :=
  let hk : 0 < d - 1 := by omega
  let preU : unitaryGroup (QuraCtrlAnc d × (Fin (d - 1) → ZMod d)) ℂ :=
    ⟨liftAmpToWire0 hk ((1 : Matrix Bool Bool ℂ) ⊗ₖ decoderPreMatrix d),
      liftAmpToWire0_mem_unitaryGroup hk
        (kronecker_mem_unitaryGroup (one_mem _) (decoderPreMatrix_mem_unitaryGroup d))⟩
  let postU : unitaryGroup (QuraCtrlAnc d × (Fin (d - 1) → ZMod d)) ℂ :=
    ⟨liftAmpToWire0 hk (Cslib.Quantum.pauliX ⊗ₖ decoderPostMatrix d),
      liftAmpToWire0_mem_unitaryGroup hk
        (kronecker_mem_unitaryGroup Cslib.Quantum.pauliX_mem_unitaryGroup
          (decoderPostMatrix_mem_unitaryGroup d))⟩
  [.fixed preU, .parallelOracle {⟨0, hk⟩}, .fixed postU]

/-- Explicit `d`-query, depth-`2` oracle subcircuit realizing the constant amplifier `A(U)` (up to
global phase `det U`). -/
noncomputable def ampGeneralCircuit {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ)
    (F : unitaryGroup (ZMod d × ZMod d) ℂ) :
    QuditOracleCircuit (QuraCtrlAnc d) d (d - 1) :=
  let hk : 0 < d - 1 := by omega
  let gGate : unitaryGroup (QuraCtrlAnc d × (Fin (d - 1) → ZMod d)) ℂ :=
    ⟨liftAmpToWire0 hk (liftLeft (gateG (F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ))),
      liftAmpToWire0_mem_unitaryGroup hk (liftLeft_mem_unitaryGroup (gateG_mem_unitaryGroup F.2))⟩
  let gStarGate : unitaryGroup (QuraCtrlAnc d × (Fin (d - 1) → ZMod d)) ℂ :=
    ⟨liftAmpToWire0 hk (liftLeft (gateG (F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ))ᴴ),
      liftAmpToWire0_mem_unitaryGroup hk
        (liftLeft_mem_unitaryGroup (conjTranspose_mem_unitaryGroup (gateG_mem_unitaryGroup F.2)))⟩
  [.fixed gGate] ++ xDecoderCircuit hd ++ [.fixed gStarGate] ++ encoderCircuit hd W

/-- Explicit `d`-query, depth-`2` oracle subcircuit realizing the tunable amplifier `A_{α,θ}(U)`
(up to global phase `det U`). -/
noncomputable def ampModCircuit {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ)
    (F Fα : unitaryGroup (ZMod d × ZMod d) ℂ) (α θ : ℝ) :
    QuditOracleCircuit (QuraCtrlAnc d) d (d - 1) :=
  let hk : 0 < d - 1 := by omega
  let gpGate : unitaryGroup (QuraCtrlAnc d × (Fin (d - 1) → ZMod d)) ℂ :=
    ⟨liftAmpToWire0 hk (liftLeft (gateGPrime (Fα : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ))),
      liftAmpToWire0_mem_unitaryGroup hk
        (liftLeft_mem_unitaryGroup (gateGPrime_mem_unitaryGroup Fα.2))⟩
  let gppGate : unitaryGroup (QuraCtrlAnc d × (Fin (d - 1) → ZMod d)) ℂ :=
    ⟨liftAmpToWire0 hk
        (liftLeft (gateGDoublePrime (F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ)
          (modAngle α θ))),
      liftAmpToWire0_mem_unitaryGroup hk
        (liftLeft_mem_unitaryGroup (gateGDoublePrime_mem_unitaryGroup F.2 (modAngle α θ)))⟩
  [.fixed gpGate] ++ xDecoderCircuit hd ++ [.fixed gppGate] ++ encoderCircuit hd W

theorem queryCount_encoderCircuit {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ) :
    queryCount (encoderCircuit hd W) = d - 1 := by
  simp [encoderCircuit]

theorem oracleDepth_encoderCircuit {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ) :
    oracleDepth (encoderCircuit hd W) = 1 := by
  have hne : (Finset.univ : Finset (Fin (d - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  simp [encoderCircuit, hne]

theorem queryCount_xDecoderCircuit {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    queryCount (xDecoderCircuit hd) = 1 := by
  simp [xDecoderCircuit]

theorem oracleDepth_xDecoderCircuit {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    oracleDepth (xDecoderCircuit hd) = 1 := by
  simp [xDecoderCircuit]

theorem queryCount_ampGeneralCircuit {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ)
    (F : unitaryGroup (ZMod d × ZMod d) ℂ) :
    queryCount (ampGeneralCircuit hd W F) = d := by
  unfold ampGeneralCircuit
  simp only [queryCount_append, queryCount_cons, queryCount_nil, layerQueries_fixed,
    queryCount_xDecoderCircuit, queryCount_encoderCircuit]
  omega

theorem oracleDepth_ampGeneralCircuit {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ)
    (F : unitaryGroup (ZMod d × ZMod d) ℂ) :
    oracleDepth (ampGeneralCircuit hd W F) = 2 := by
  unfold ampGeneralCircuit
  simp only [oracleDepth_append, oracleDepth_cons, oracleDepth_nil, layerOracleDepth_fixed,
    oracleDepth_xDecoderCircuit, oracleDepth_encoderCircuit]

theorem queryCount_ampModCircuit {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ)
    (F Fα : unitaryGroup (ZMod d × ZMod d) ℂ) (α θ : ℝ) :
    queryCount (ampModCircuit hd W F Fα α θ) = d := by
  unfold ampModCircuit
  simp only [queryCount_append, queryCount_cons, queryCount_nil, layerQueries_fixed,
    queryCount_xDecoderCircuit, queryCount_encoderCircuit]
  omega

theorem oracleDepth_ampModCircuit {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ)
    (F Fα : unitaryGroup (ZMod d × ZMod d) ℂ) (α θ : ℝ) :
    oracleDepth (ampModCircuit hd W F Fα α θ) = 2 := by
  unfold ampModCircuit
  simp only [oracleDepth_append, oracleDepth_cons, oracleDepth_nil, layerOracleDepth_fixed,
    oracleDepth_xDecoderCircuit, oracleDepth_encoderCircuit]

/-- `encoderCircuit` intertwines `embedAmp d` with `U.det • (1_Bool ⊗ E(U))`. -/
theorem evalCircuit_encoderCircuit_mul_embedAmp {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ}
    {U : Matrix (ZMod d) (ZMod d) ℂ}
    (hW : (W : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ)ᴴ *
        tensorPowMatrix (d - 1) U *
        (W : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ) *
        embedFirstQudit d =
      U.det • (embedFirstQudit d * U.map star)) :
    evalCircuit (encoderCircuit hd W) U * embedAmp d =
      U.det • (embedAmp d * ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U)) := by
  let Wmat : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ := W
  have hmid :
      ((1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ Wmatᴴ) *
        ((1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ tensorPowMatrix (d - 1) U) *
        ((1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ Wmat) * embedAmp d =
      U.det • (embedAmp d *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ
          ((1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ U.map star))) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
    exact kronecker_one_mul_embedAmp hW
  unfold encoderCircuit
  simp only [evalCircuit_cons, evalCircuit_nil, Matrix.one_mul, evalLayer_fixed,
    evalLayer_parallelOracle, parallelWireOp_univ]
  calc
    liftAmpToWire0 (by omega) ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoderPostMatrix d) *
        ((1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ Wmatᴴ) *
        ((1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ tensorPowMatrix (d - 1) U) *
        ((1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ Wmat) *
        liftAmpToWire0 (by omega) ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoderPreMatrix d) *
        embedAmp d
        = liftAmpToWire0 (by omega) ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoderPostMatrix d) *
            ((((1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ Wmatᴴ) *
              ((1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ tensorPowMatrix (d - 1) U) *
              ((1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ Wmat) * embedAmp d) *
              ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoderPreMatrix d)) := by
          simp only [Matrix.mul_assoc, liftAmpToWire0_mul_embedAmp hd]
    _ = U.det • (embedAmp d *
          (((1 : Matrix Bool Bool ℂ) ⊗ₖ encoderPostMatrix d) *
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ
              ((1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ U.map star)) *
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoderPreMatrix d))) := by
          rw [hmid, Matrix.smul_mul, Matrix.mul_smul]
          simp only [← Matrix.mul_assoc, liftAmpToWire0_mul_embedAmp hd]
    _ = U.det • (embedAmp d * ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U)) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
            Matrix.mul_one, ← encoder_eq_post_mul_pre]

/-- `xDecoderCircuit` intertwines `embedAmp d` with `X ⊗ D(U)`. -/
theorem evalCircuit_xDecoderCircuit_mul_embedAmp {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (U : Matrix (ZMod d) (ZMod d) ℂ) :
    evalCircuit (xDecoderCircuit hd) U * embedAmp d =
      embedAmp d * (Cslib.Quantum.pauliX ⊗ₖ selectDecoder U) := by
  have hwire :
      ((1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ
        parallelWireOp ({⟨0, by omega⟩} : Finset (Fin (d - 1))) U) * embedAmp d =
      embedAmp d *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ
          ((1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ U)) := by
    have h := kronecker_one_mul_embedAmp (c := 1)
      (by simpa only [one_smul] using parallelWireOp_singleton_zero_mul_embed hd U)
    simpa only [one_smul] using h
  unfold xDecoderCircuit
  simp only [evalCircuit_cons, evalCircuit_nil, Matrix.one_mul, evalLayer_fixed,
    evalLayer_parallelOracle]
  calc
    liftAmpToWire0 (by omega) (Cslib.Quantum.pauliX ⊗ₖ decoderPostMatrix d) *
        ((1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ
          parallelWireOp ({⟨0, by omega⟩} : Finset (Fin (d - 1))) U) *
        liftAmpToWire0 (by omega) ((1 : Matrix Bool Bool ℂ) ⊗ₖ decoderPreMatrix d) *
        embedAmp d
        = liftAmpToWire0 (by omega) (Cslib.Quantum.pauliX ⊗ₖ decoderPostMatrix d) *
            ((((1 : Matrix (QuraCtrlAnc d) (QuraCtrlAnc d) ℂ) ⊗ₖ
              parallelWireOp ({⟨0, by omega⟩} : Finset (Fin (d - 1))) U) * embedAmp d) *
              ((1 : Matrix Bool Bool ℂ) ⊗ₖ decoderPreMatrix d)) := by
          simp only [Matrix.mul_assoc, liftAmpToWire0_mul_embedAmp hd]
    _ = embedAmp d *
          ((Cslib.Quantum.pauliX ⊗ₖ decoderPostMatrix d) *
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ
              ((1 : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) ⊗ₖ U)) *
            ((1 : Matrix Bool Bool ℂ) ⊗ₖ decoderPreMatrix d)) := by
          rw [hwire]
          simp only [← Matrix.mul_assoc, liftAmpToWire0_mul_embedAmp hd]
    _ = embedAmp d * (Cslib.Quantum.pauliX ⊗ₖ selectDecoder U) := by
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
            Matrix.mul_one, ← selectDecoder_eq_post_mul_pre]

/-- `ampGeneralCircuit` intertwines `embedAmp d` with `U.det • amp F U`. -/
theorem evalCircuit_ampGeneralCircuit_mul_embedAmp {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ}
    (F : unitaryGroup (ZMod d × ZMod d) ℂ)
    {U : Matrix (ZMod d) (ZMod d) ℂ}
    (hW : (W : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ)ᴴ *
        tensorPowMatrix (d - 1) U *
        (W : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ) *
        embedFirstQudit d =
      U.det • (embedFirstQudit d * U.map star)) :
    evalCircuit (ampGeneralCircuit hd W F) U * embedAmp d =
      U.det • (embedAmp d * amp (F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) U) := by
  unfold ampGeneralCircuit
  simp only [evalCircuit_append, evalCircuit_singleton, evalLayer_fixed, Matrix.mul_assoc]
  rw [liftAmpToWire0_mul_embedAmp hd,
    ← Matrix.mul_assoc (evalCircuit (xDecoderCircuit hd) U),
    evalCircuit_xDecoderCircuit_mul_embedAmp hd,
    Matrix.mul_assoc (embedAmp d),
    ← Matrix.mul_assoc (liftAmpToWire0 _ _),
    liftAmpToWire0_mul_embedAmp hd,
    Matrix.mul_assoc (embedAmp d),
    ← Matrix.mul_assoc (evalCircuit (encoderCircuit hd W) U),
    evalCircuit_encoderCircuit_mul_embedAmp hd hW,
    Matrix.smul_mul, amp_eq_ampGeneralOp, ampGeneralOp_eq_mul]
  simp only [Matrix.mul_assoc]

/-- `n` iterations of `ampGeneralCircuit` intertwine `embedAmp d` with
`(U.det ^ n) • (amp F U) ^ n`. -/
theorem evalCircuit_ampGeneralCircuit_pow_mul_embedAmp {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ}
    (F : unitaryGroup (ZMod d × ZMod d) ℂ)
    {U : Matrix (ZMod d) (ZMod d) ℂ}
    (hW : (W : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ)ᴴ *
        tensorPowMatrix (d - 1) U *
        (W : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ) *
        embedFirstQudit d =
      U.det • (embedFirstQudit d * U.map star))
    (n : ℕ) :
    evalCircuit (List.replicate n (ampGeneralCircuit hd W F)).flatten U * embedAmp d =
      (U.det ^ n) •
        (embedAmp d * (amp (F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) U) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, evalCircuit_append, Matrix.mul_assoc,
      evalCircuit_ampGeneralCircuit_mul_embedAmp hd F hW, Matrix.mul_smul, ← Matrix.mul_assoc,
      ih, Matrix.smul_mul, smul_smul, Matrix.mul_assoc, ← pow_succ, ← pow_succ']

/-- `ampModCircuit` intertwines `embedAmp d` with `U.det • ampMod F Fα α θ U`. -/
theorem evalCircuit_ampModCircuit_mul_embedAmp {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {W : unitaryGroup (Fin (d - 1) → ZMod d) ℂ}
    (F Fα : unitaryGroup (ZMod d × ZMod d) ℂ) (α θ : ℝ)
    {U : Matrix (ZMod d) (ZMod d) ℂ}
    (hW : (W : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ)ᴴ *
        tensorPowMatrix (d - 1) U *
        (W : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ) *
        embedFirstQudit d =
      U.det • (embedFirstQudit d * U.map star)) :
    evalCircuit (ampModCircuit hd W F Fα α θ) U * embedAmp d =
      U.det • (embedAmp d * ampMod
        (F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ)
        (Fα : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) α θ U) := by
  unfold ampModCircuit
  simp only [evalCircuit_append, evalCircuit_singleton, evalLayer_fixed, Matrix.mul_assoc]
  rw [liftAmpToWire0_mul_embedAmp hd,
    ← Matrix.mul_assoc (evalCircuit (xDecoderCircuit hd) U),
    evalCircuit_xDecoderCircuit_mul_embedAmp hd,
    Matrix.mul_assoc (embedAmp d),
    ← Matrix.mul_assoc (liftAmpToWire0 _ _),
    liftAmpToWire0_mul_embedAmp hd,
    Matrix.mul_assoc (embedAmp d),
    ← Matrix.mul_assoc (evalCircuit (encoderCircuit hd W) U),
    evalCircuit_encoderCircuit_mul_embedAmp hd hW,
    Matrix.smul_mul, ampMod_eq_ampModOp, ampModOp_eq_mul]
  simp only [Matrix.mul_assoc]

/-- Chosen $U$-independent Miyazaki conjugation unitary for dimension `d ≥ 2`. -/
noncomputable def miyazakiUnitary {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    unitaryGroup (Fin (d - 1) → ZMod d) ℂ :=
  (exists_miyazaki_conj_unitary (d := d) hd).choose

theorem miyazakiUnitary_spec {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {U : Matrix (ZMod d) (ZMod d) ℂ} (hU : U ∈ unitaryGroup (ZMod d) ℂ) :
    (miyazakiUnitary hd : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ)ᴴ *
        tensorPowMatrix (d - 1) U *
        (miyazakiUnitary hd : Matrix (Fin (d - 1) → ZMod d) (Fin (d - 1) → ZMod d) ℂ) *
        embedFirstQudit d =
      U.det • (embedFirstQudit d * U.map star) :=
  (exists_miyazaki_conj_unitary (d := d) hd).choose_spec hU

/-- The explicit, $U$-independent Quantum Unitary Reversal Algorithm (QURA) circuit for any
dimension `d ≥ 1` (`[NeZero d]`). -/
noncomputable def quraCircuit (d : ℕ) [NeZero d] :
    QuditOracleCircuit (QuraCtrlAnc d) d (d - 1) :=
  if hd : 2 ≤ d then
    have hcard : 2 ≤ Fintype.card (ZMod d) := by simpa [ZMod.card] using hd
    have hα := quraAlpha_bounds hd
    let F : unitaryGroup (ZMod d × ZMod d) ℂ :=
      statePrepUnitary (G := ZMod d) hcard (α := 1) (by norm_num) (by norm_num)
    let Fα : unitaryGroup (ZMod d × ZMod d) ℂ :=
      statePrepUnitary (G := ZMod d) hcard (α := quraAlpha d) hα.1.le hα.2
    let W := miyazakiUnitary hd
    encoderCircuit hd W ++
      (List.replicate (quraSteps d - 1) (ampGeneralCircuit hd W F)).flatten ++
      ampModCircuit hd W F Fα (quraAlpha d) ((quraSteps d : ℝ) * deltaAngle d)
  else []

/-- Exact query count of QURA for all `d ≥ 1`:
`queryCount (quraCircuit d) = d * ⌈π / (2 Δ_d)⌉ - 1`. -/
theorem queryCount_quraCircuit (d : ℕ) [NeZero d] :
    queryCount (quraCircuit d) = d * Nat.ceil (Real.pi / (2 * deltaAngle d)) - 1 := by
  by_cases hd : 2 ≤ d
  · unfold quraCircuit
    simp only [hd, ↓reduceDIte, queryCount_append, queryCount_replicate_flatten,
      queryCount_encoderCircuit, queryCount_ampGeneralCircuit, queryCount_ampModCircuit]
    have hm : 2 ≤ quraSteps d := two_le_quraSteps hd
    have hc : 3 ≤ Nat.ceil (Real.pi / (2 * deltaAngle d)) := three_le_ceil_pi_div_two_delta hd
    have hstep : quraSteps d = Nat.ceil (Real.pi / (2 * deltaAngle d)) - 1 := quraSteps_eq d
    zify [show 1 ≤ d by omega, show 1 ≤ quraSteps d by omega,
      show 1 ≤ d * Nat.ceil (Real.pi / (2 * deltaAngle d)) by nlinarith]
    rw [hstep]
    zify [show 1 ≤ Nat.ceil (Real.pi / (2 * deltaAngle d)) by omega]
    ring
  · have hd1 : d = 1 := by
      have hpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
      omega
    subst hd1
    have hnot : ¬ (2 ≤ (1 : ℕ)) := by omega
    unfold quraCircuit
    simp only [hnot, ↓reduceDIte, queryCount_nil]
    have hval : Real.pi / (2 * deltaAngle 1) = 1 := by
      rw [deltaAngle_one]
      have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp
    rw [hval]
    norm_num

/-- **Remark 1 / Theorem S7 (`main.tex:645`)**: for qubits (`d = 2`), QURA uses exactly `5` calls
to `U`. -/
theorem rem_qura_queryCount_two : queryCount (quraCircuit 2) = 5 := by
  rw [queryCount_quraCircuit]
  have hval : Real.pi / (2 * deltaAngle 2) = 3 := by
    rw [deltaAngle_two]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp
    ring
  rw [hval]
  norm_num

/-- For `d = 1`, QURA uses `0` calls to `U`. -/
theorem rem_qura_queryCount_one : queryCount (quraCircuit 1) = 0 := by
  rw [queryCount_quraCircuit]
  have hval : Real.pi / (2 * deltaAngle 1) = 1 := by
    rw [deltaAngle_one]
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp
  rw [hval]
  norm_num

/-- **Remark 1 (`main.tex:595-598, 634`)**: asymptotic query bound
`queryCount (quraCircuit d) < (π / 2) * d^2 + d - 1` for all `d ≥ 2`. -/
theorem rem_qura_queryCount_bound {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (queryCount (quraCircuit d) : ℝ) < (Real.pi / 2) * (d : ℝ) ^ 2 + (d : ℝ) - 1 := by
  rw [queryCount_quraCircuit]
  have hd_pos : (0 : ℝ) < d := by positivity
  have hΔpos : 0 < deltaAngle d := deltaAngle_pos (by omega)
  have hinv_le : (d : ℝ)⁻¹ ≤ deltaAngle d := by
    rw [← sin_deltaAngle (by omega)]
    exact Real.sin_le hΔpos.le
  have hfrac_le : Real.pi / (2 * deltaAngle d) ≤ Real.pi * (d : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul : 1 ≤ (d : ℝ) * deltaAngle d := by
      have h := mul_le_mul_of_nonneg_left hinv_le hd_pos.le
      rwa [mul_inv_cancel₀ hd_pos.ne'] at h
    nlinarith [Real.pi_pos]
  have hceil_lt : (Nat.ceil (Real.pi / (2 * deltaAngle d)) : ℝ) <
      Real.pi * (d : ℝ) / 2 + 1 :=
    lt_of_lt_of_le (Nat.ceil_lt_add_one (by positivity)) (by linarith)
  have hge1 : 1 ≤ d * Nat.ceil (Real.pi / (2 * deltaAngle d)) := by
    have hc := three_le_ceil_pi_div_two_delta hd
    nlinarith
  rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_one]
  nlinarith

/-- **Remark 1 (`main.tex:597`)**: exact parallel oracle depth of QURA for `d ≥ 2`,
`oracleDepth (quraCircuit d) = 2 * ⌈π / (2 Δ_d)⌉ - 1`. -/
theorem rem_qura_oracleDepth_eq {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    oracleDepth (quraCircuit d) = 2 * Nat.ceil (Real.pi / (2 * deltaAngle d)) - 1 := by
  unfold quraCircuit
  simp only [hd, ↓reduceDIte, oracleDepth_append, oracleDepth_replicate_flatten,
    oracleDepth_encoderCircuit, oracleDepth_ampGeneralCircuit, oracleDepth_ampModCircuit]
  have hm : 2 ≤ quraSteps d := two_le_quraSteps hd
  have hc : 3 ≤ Nat.ceil (Real.pi / (2 * deltaAngle d)) := three_le_ceil_pi_div_two_delta hd
  have hstep : quraSteps d = Nat.ceil (Real.pi / (2 * deltaAngle d)) - 1 := quraSteps_eq d
  omega

/-- **Remark 1 (`main.tex:597`)**: the parallel oracle depth (time cost) of QURA is `O(d)`:
`oracleDepth (quraCircuit d) < π * d + 1` for all `d ≥ 2`. -/
theorem rem_qura_oracleDepth_bound {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    (oracleDepth (quraCircuit d) : ℝ) < Real.pi * (d : ℝ) + 1 := by
  rw [rem_qura_oracleDepth_eq hd]
  have hd_pos : (0 : ℝ) < d := by positivity
  have hΔpos : 0 < deltaAngle d := deltaAngle_pos (by omega)
  have hinv_le : (d : ℝ)⁻¹ ≤ deltaAngle d := by
    rw [← sin_deltaAngle (by omega)]
    exact Real.sin_le hΔpos.le
  have hfrac_le : Real.pi / (2 * deltaAngle d) ≤ Real.pi * (d : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul : 1 ≤ (d : ℝ) * deltaAngle d := by
      have h := mul_le_mul_of_nonneg_left hinv_le hd_pos.le
      rwa [mul_inv_cancel₀ hd_pos.ne'] at h
    nlinarith [Real.pi_pos]
  have hceil_lt : (Nat.ceil (Real.pi / (2 * deltaAngle d)) : ℝ) <
      Real.pi * (d : ℝ) / 2 + 1 :=
    lt_of_lt_of_le (Nat.ceil_lt_add_one (by positivity)) (by linarith)
  have hc := three_le_ceil_pi_div_two_delta hd
  have hge1 : 1 ≤ 2 * Nat.ceil (Real.pi / (2 * deltaAngle d)) := by omega
  rw [Nat.cast_sub hge1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linarith

/-- **Theorem S7 query conversion (`main.tex:1166`)**: replacing each of the `m + 1` calls to `U*`
by Miyazaki's `d - 1` parallel calls to `U` converts `(m, m + 1)` queries to `(U, U*)` into
`d * ⌈π / (2 Δ_d)⌉ - 1` queries to `U`. -/
theorem rem_thm_s7_query_conversion {d : ℕ} (hd : 2 ≤ d) :
    quraSteps d + (quraSteps d + 1) * (d - 1) =
      d * Nat.ceil (Real.pi / (2 * deltaAngle d)) - 1 := by
  have hc := three_le_ceil_pi_div_two_delta hd
  have hstep : quraSteps d = Nat.ceil (Real.pi / (2 * deltaAngle d)) - 1 := quraSteps_eq d
  zify [show 1 ≤ d by omega, show 1 ≤ d * Nat.ceil (Real.pi / (2 * deltaAngle d)) by nlinarith]
  rw [hstep]
  zify [show 1 ≤ Nat.ceil (Real.pi / (2 * deltaAngle d)) by omega]
  ring

/-! ### Helper lemmas for density-matrix channel inversion via `Cslib.Quantum.partialTraceLeft` -/

private theorem ketBra_kronecker_eq_ketTensorId_mul {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : α → ℂ) (ρ : Matrix ι ι ℂ) :
    ketBra u u ⊗ₖ ρ = ketTensorId (ι := ι) u * ρ * (ketTensorId (ι := ι) u)ᴴ := by
  ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
  rw [Matrix.kroneckerMap_apply, ketBra_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single i₂]
  · simp [ketTensorId_mul_apply, ketTensorId_apply, Matrix.conjTranspose_apply]
    ring
  · intro k _ hk
    have hne : i₂ ≠ k := Ne.symm hk
    simp [ketTensorId_apply, Matrix.conjTranspose_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem trace_ketBra_quraInitAnc (d : ℕ) [NeZero d] :
    (ketBra (quraInitAnc d) (quraInitAnc d)).trace = 1 := by
  rw [Matrix.trace, Finset.sum_eq_single ((false, (0, 0)), (0 : Fin (d - 2) → ZMod d))]
  · simp [Matrix.diag_apply, ketBra_apply]
  · intro a _ ha
    simp [Matrix.diag_apply, ketBra_apply, ha]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem unitary_det_mul_star_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    U.det * star U.det = 1 := by
  have h1 : (U * Uᴴ).det = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_conjTranspose] at h1
  exact h1

/-- Operator-level exact action of `quraCircuit d` on `ketTensorId (quraInitAnc d)` for all
`d ≥ 1` and all `U ∈ unitaryGroup (ZMod d) ℂ`. -/
theorem evalCircuit_quraCircuit_mul_init (d : ℕ) [NeZero d]
    {U : Matrix (ZMod d) (ZMod d) ℂ} (hU : U ∈ unitaryGroup (ZMod d) ℂ) :
    (evalCircuit (quraCircuit d) U).submatrix (quraSplitEquiv d).symm (quraSplitEquiv d).symm *
        ketTensorId (ι := ZMod d) (quraInitAnc d) =
      (U.det ^ (quraSteps d + 1)) • (ketTensorId (ι := ZMod d) (quraInitAnc d) * Uᴴ) := by
  by_cases hd : 2 ≤ d
  · have hcard : 2 ≤ Fintype.card (ZMod d) := by simpa [ZMod.card] using hd
    have hα := quraAlpha_bounds hd
    set F : unitaryGroup (ZMod d × ZMod d) ℂ :=
      statePrepUnitary (G := ZMod d) hcard (α := 1) (by norm_num) (by norm_num)
    set Fα : unitaryGroup (ZMod d × ZMod d) ℂ :=
      statePrepUnitary (G := ZMod d) hcard (α := quraAlpha d) hα.1.le hα.2
    set W := miyazakiUnitary hd
    have hW := miyazakiUnitary_spec hd hU
    have hF0 : (F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) *ᵥ zeroVec (ZMod d × ZMod d) =
        zeroPerpVec (ZMod d) := by
      simpa only [F, coe_statePrepUnitary] using statePrepMatrix_one_mulVec_zero hcard
    have hFα0 : (Fα : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) *ᵥ zeroVec (ZMod d × ZMod d) =
        (Real.sqrt (1 - quraAlpha d ^ 2) : ℂ) • zeroVec (ZMod d × ZMod d) +
          (quraAlpha d : ℂ) • zeroPerpVec (ZMod d) := by
      simpa only [Fα, coe_statePrepUnitary] using statePrepMatrix_mulVec_zero hcard (quraAlpha d)
    have hmain_raw :
        evalCircuit (quraCircuit d) U *
          (embedAmp d *
            (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
              ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)))) =
        (U.det ^ (quraSteps d + 1)) •
          (embedAmp d *
            (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
              (ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)) * Uᴴ))) := by
      have hcirc :
          quraCircuit d =
            encoderCircuit hd W ++
              (List.replicate (quraSteps d - 1) (ampGeneralCircuit hd W F)).flatten ++
              ampModCircuit hd W F Fα (quraAlpha d) ((quraSteps d : ℝ) * deltaAngle d) := by
        unfold quraCircuit
        simp only [hd, ↓reduceDIte]
        rfl
      rw [hcirc, evalCircuit_append, evalCircuit_append]
      set initOp : Matrix (Bool × ((ZMod d × ZMod d) × ZMod d)) (ZMod d) ℂ :=
        ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
          ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d))
      have hpow_exp : U.det * (U.det ^ (quraSteps d - 1) * U.det) = U.det ^ (quraSteps d + 1) := by
        have hm := two_le_quraSteps hd
        calc
          U.det * (U.det ^ (quraSteps d - 1) * U.det)
              = U.det ^ (quraSteps d - 1) * U.det ^ 2 := by ring
          _ = U.det ^ ((quraSteps d - 1) + 2) := (pow_add U.det _ 2).symm
          _ = U.det ^ (quraSteps d + 1) := by congr 1; omega
      calc
        evalCircuit (ampModCircuit hd W F Fα (quraAlpha d) ((quraSteps d : ℝ) * deltaAngle d)) U *
            (evalCircuit (List.replicate (quraSteps d - 1) (ampGeneralCircuit hd W F)).flatten U *
              evalCircuit (encoderCircuit hd W) U) *
            (embedAmp d * initOp)
            = evalCircuit (ampModCircuit hd W F Fα (quraAlpha d)
                ((quraSteps d : ℝ) * deltaAngle d)) U *
              (evalCircuit (List.replicate (quraSteps d - 1) (ampGeneralCircuit hd W F)).flatten U *
                ((evalCircuit (encoderCircuit hd W) U * embedAmp d) * initOp)) := by
              simp only [Matrix.mul_assoc]
        _ = U.det •
              (evalCircuit (ampModCircuit hd W F Fα (quraAlpha d)
                ((quraSteps d : ℝ) * deltaAngle d)) U *
                ((evalCircuit (List.replicate (quraSteps d - 1)
                    (ampGeneralCircuit hd W F)).flatten U * embedAmp d) *
                  (((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) * initOp))) := by
              rw [evalCircuit_encoderCircuit_mul_embedAmp hd hW]
              simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
        _ = (U.det * U.det ^ (quraSteps d - 1)) •
              ((evalCircuit (ampModCircuit hd W F Fα (quraAlpha d)
                ((quraSteps d : ℝ) * deltaAngle d)) U * embedAmp d) *
                ((amp (F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) U) ^ (quraSteps d - 1) *
                  (((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) * initOp))) := by
              rw [evalCircuit_ampGeneralCircuit_pow_mul_embedAmp hd F hW]
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = (U.det ^ (quraSteps d + 1)) •
              (embedAmp d *
                (ampMod (F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ)
                    (Fα : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ)
                    (quraAlpha d) ((quraSteps d : ℝ) * deltaAngle d) U *
                  (amp (F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) U) ^ (quraSteps d - 1) *
                  ((1 : Matrix Bool Bool ℂ) ⊗ₖ encoder U) * initOp)) := by
              rw [evalCircuit_ampModCircuit_mul_embedAmp hd F Fα _ _ hW]
              simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
              rw [show U.det * U.det ^ (quraSteps d - 1) * U.det =
                    U.det * (U.det ^ (quraSteps d - 1) * U.det) by ring, hpow_exp]
        _ = (U.det ^ (quraSteps d + 1)) •
              (embedAmp d *
                (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
                  (ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)) * Uᴴ))) := by
              rw [thm_conclusion hd hU F.2 hF0 hFα0]
    have hmul_sub :
        (evalCircuit (quraCircuit d) U).submatrix (quraSplitEquiv d).symm (quraSplitEquiv d).symm *
            ketTensorId (ι := ZMod d) (quraInitAnc d) =
          (evalCircuit (quraCircuit d) U *
            (embedAmp d *
              (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
                ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d))))).submatrix
            (quraSplitEquiv d).symm id := by
      rw [← embedAmp_mul_init_eq_quraInitAnc hd]
      exact Matrix.submatrix_mul_equiv (evalCircuit (quraCircuit d) U) _ (quraSplitEquiv d).symm
        (quraSplitEquiv d).symm (Equiv.refl _)
    have hmul_rhs :
        ((embedAmp d *
            (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
              ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)))) * Uᴴ).submatrix
          (quraSplitEquiv d).symm id =
        ketTensorId (ι := ZMod d) (quraInitAnc d) * Uᴴ := by
      have h := (Matrix.submatrix_mul_equiv
        (embedAmp d *
          (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
            ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d))))
        Uᴴ (quraSplitEquiv d).symm (Equiv.refl _) (Equiv.refl _)).symm
      change _ =
        (embedAmp d *
          (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
            ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)))).submatrix
          (quraSplitEquiv d).symm id * Uᴴ at h
      rw [embedAmp_mul_init_eq_quraInitAnc hd] at h
      exact h
    have hsmul : ∀ (c : ℂ) (M : Matrix (QuraCtrlAnc d × (Fin (d - 1) → ZMod d)) (ZMod d) ℂ),
        (c • M).submatrix (quraSplitEquiv d).symm id =
          c • M.submatrix (quraSplitEquiv d).symm id := fun _ _ ↦ rfl
    rw [hmul_sub, hmain_raw, hsmul, ← Matrix.mul_assoc (embedAmp d),
      ← Matrix.mul_assoc (embedAmp d * _), Matrix.mul_assoc (embedAmp d), hmul_rhs]
  · have hd1 : d = 1 := by
      have hpos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
      omega
    subst hd1
    have hnot : ¬ (2 ≤ (1 : ℕ)) := by omega
    have hcirc : quraCircuit 1 = [] := by unfold quraCircuit; simp only [hnot, ↓reduceDIte]
    rw [hcirc, evalCircuit_nil, Matrix.submatrix_one_equiv, Matrix.one_mul, quraSteps_one,
      zero_add, pow_one]
    have hdetU : U.det • Uᴴ = 1 := by
      ext i j
      have hi : i = 0 := Subsingleton.elim i 0
      have hj : j = 0 := Subsingleton.elim j 0
      subst hi; subst hj
      have hdet : U.det = U 0 0 := Matrix.det_unique U
      have hUU := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp hU) 0) 0
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply_eq, Finset.univ_unique, Finset.sum_singleton] at hUU
      simp only [Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, hdet,
        Matrix.one_apply_eq]
      exact hUU
    rw [← Matrix.mul_smul, hdetU, Matrix.mul_one]

/-- **Theorem 1 (`\label{thm:unitary inv cir exist}`, `main.tex:591-593`)**:
For every dimension $d \ge 1$, there exists a fixed ($U$-independent) quantum oracle circuit `C`
using $d \lceil \pi / (2 \Delta_d) \rceil - 1$ calls to $U$ that deterministically implements
$U^\dagger$ for every $d$-dimensional unitary operator $U \in U(d)$:
1. On arbitrary $U \in U(d)$ and pure state $\ket{\varphi}$, it outputs
   $(\det U)^{m+1} \ket{\mathrm{anc}_0} \otimes U^\dagger \ket{\varphi}$.
2. On arbitrary $U \in U(d)$ and any density matrix (or operator) $\rho$, tracing out the ancilla
   register via `Cslib.Quantum.partialTraceLeft` yields exact channel inversion
   $U^\dagger \rho U$ with zero error and probability $1$.
3. On arbitrary $U \in SU(d)$ and pure state $\ket{\varphi}$, the global phase vanishes and it
   outputs $\ket{\mathrm{anc}_0} \otimes U^\dagger \ket{\varphi}$ identically. -/
theorem thm_unitary_inv_cir_exist (d : ℕ) [NeZero d] :
    ∃ C : QuditOracleCircuit (QuraCtrlAnc d) d (d - 1),
      queryCount C = d * Nat.ceil (Real.pi / (2 * deltaAngle d)) - 1 ∧
      queryCount C ≤ d * Nat.ceil (Real.pi / (2 * deltaAngle d)) - 1 ∧
      (∀ {U : Matrix (ZMod d) (ZMod d) ℂ}, U ∈ unitaryGroup (ZMod d) ℂ →
        let V := (evalCircuit C U).submatrix (quraSplitEquiv d).symm (quraSplitEquiv d).symm
        (∀ φ : ZMod d → ℂ,
          V *ᵥ tensorVec (quraInitAnc d) φ =
            (U.det ^ (quraSteps d + 1)) • tensorVec (quraInitAnc d) (Uᴴ *ᵥ φ)) ∧
        (∀ ρ : Matrix (ZMod d) (ZMod d) ℂ,
          Cslib.Quantum.partialTraceLeft
            (V * (ketBra (quraInitAnc d) (quraInitAnc d) ⊗ₖ ρ) * Vᴴ) = Uᴴ * ρ * U)) ∧
      (∀ {U : Matrix (ZMod d) (ZMod d) ℂ}, U ∈ Matrix.specialUnitaryGroup (ZMod d) ℂ →
        let V := (evalCircuit C U).submatrix (quraSplitEquiv d).symm (quraSplitEquiv d).symm
        ∀ φ : ZMod d → ℂ,
          V *ᵥ tensorVec (quraInitAnc d) φ = tensorVec (quraInitAnc d) (Uᴴ *ᵥ φ)) := by
  refine ⟨quraCircuit d, queryCount_quraCircuit d, le_of_eq (queryCount_quraCircuit d), ?_, ?_⟩
  · intro U hU
    dsimp only
    set V := (evalCircuit (quraCircuit d) U).submatrix
      (quraSplitEquiv d).symm (quraSplitEquiv d).symm
    have hV : V * ketTensorId (ι := ZMod d) (quraInitAnc d) =
        (U.det ^ (quraSteps d + 1)) • (ketTensorId (ι := ZMod d) (quraInitAnc d) * Uᴴ) :=
      evalCircuit_quraCircuit_mul_init d hU
    constructor
    · intro φ
      rw [← ketTensorId_mulVec, Matrix.mulVec_mulVec, hV, Matrix.smul_mulVec,
        ← Matrix.mulVec_mulVec, ketTensorId_mulVec]
    · intro ρ
      have hphase : U.det ^ (quraSteps d + 1) * star (U.det ^ (quraSteps d + 1)) = 1 := by
        rw [star_pow, ← mul_pow, unitary_det_mul_star_det hU, one_pow]
      have hconj :
          V * (ketBra (quraInitAnc d) (quraInitAnc d) ⊗ₖ ρ) * Vᴴ =
          ketBra (quraInitAnc d) (quraInitAnc d) ⊗ₖ (Uᴴ * ρ * U) := by
        rw [ketBra_kronecker_eq_ketTensorId_mul, ketBra_kronecker_eq_ketTensorId_mul]
        calc
          V * (ketTensorId (ι := ZMod d) (quraInitAnc d) * ρ *
                (ketTensorId (ι := ZMod d) (quraInitAnc d))ᴴ) * Vᴴ
              = (V * ketTensorId (ι := ZMod d) (quraInitAnc d)) * ρ *
                  (V * ketTensorId (ι := ZMod d) (quraInitAnc d))ᴴ := by
                rw [Matrix.conjTranspose_mul]
                simp only [Matrix.mul_assoc]
          _ = ((U.det ^ (quraSteps d + 1)) • (ketTensorId (ι := ZMod d) (quraInitAnc d) * Uᴴ)) *
                ρ *
                ((U.det ^ (quraSteps d + 1)) •
                  (ketTensorId (ι := ZMod d) (quraInitAnc d) * Uᴴ))ᴴ := by
                rw [hV]
          _ = (U.det ^ (quraSteps d + 1) * star (U.det ^ (quraSteps d + 1))) •
                (ketTensorId (ι := ZMod d) (quraInitAnc d) * (Uᴴ * ρ * U) *
                  (ketTensorId (ι := ZMod d) (quraInitAnc d))ᴴ) := by
                rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
                  Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.smul_mul,
                  Matrix.mul_smul, smul_smul]
                simp only [Matrix.mul_assoc]
          _ = ketTensorId (ι := ZMod d) (quraInitAnc d) * (Uᴴ * ρ * U) *
                (ketTensorId (ι := ZMod d) (quraInitAnc d))ᴴ := by
                rw [hphase, one_smul]
      rw [hconj, Cslib.Quantum.partialTraceLeft_kronecker, trace_ketBra_quraInitAnc, one_smul]
  · intro U hU
    dsimp only
    set V := (evalCircuit (quraCircuit d) U).submatrix
      (quraSplitEquiv d).symm (quraSplitEquiv d).symm
    have hV : V * ketTensorId (ι := ZMod d) (quraInitAnc d) =
        (U.det ^ (quraSteps d + 1)) • (ketTensorId (ι := ZMod d) (quraInitAnc d) * Uᴴ) :=
      evalCircuit_quraCircuit_mul_init d hU.1
    have hdet : U.det = 1 := hU.2
    intro φ
    rw [← ketTensorId_mulVec, Matrix.mulVec_mulVec, hV, hdet, one_pow, one_smul,
      ← Matrix.mulVec_mulVec, ketTensorId_mulVec]

/-! ### Algorithm 1 (`\label{alg:qura}`, `main.tex:647-660`) step-by-step verification -/

/-- **Algorithm 1, Step 2 (`\label{alg:qura}`, `main.tex:654`)**:
Applying the intrinsic encoder subcircuit to the prepared input state yields
`U.det • (sin Δ_d |Ψ_0⟩ + cos Δ_d |Ψ_⊥⟩)` (embedded in the full QURA register). -/
theorem alg_qura_init {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {U : Matrix (ZMod d) (ZMod d) ℂ} (hU : U ∈ unitaryGroup (ZMod d) ℂ)
    (φ : ZMod d → ℂ) :
    evalCircuit (encoderCircuit hd (miyazakiUnitary hd)) U *ᵥ
        ((embedAmp d *
          (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
            ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)))) *ᵥ φ) =
      U.det •
        (embedAmp d *ᵥ
          (((Real.sin (deltaAngle d) : ℂ) • psiZero U +
            (Real.cos (deltaAngle d) : ℂ) • psiPerp U) *ᵥ φ)) := by
  have hcard : 2 ≤ Fintype.card (ZMod d) := by simpa [ZMod.card] using hd
  have hF : statePrepMatrix (ZMod d) 1 ∈ unitaryGroup (ZMod d × ZMod d) ℂ :=
    statePrepMatrix_mem_unitaryGroup hcard (by norm_num) (by norm_num)
  have hF0 : statePrepMatrix (ZMod d) 1 *ᵥ zeroVec (ZMod d × ZMod d) = zeroPerpVec (ZMod d) :=
    statePrepMatrix_one_mulVec_zero hcard
  have h1 := cor_amp_pow hd hU hF hF0 (m := 1) le_rfl
  simp only [Nat.sub_self, pow_zero, Matrix.one_mul, Nat.cast_one, one_mul] at h1
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    evalCircuit_encoderCircuit_mul_embedAmp hd (miyazakiUnitary_spec hd hU),
    Matrix.smul_mul, Matrix.mul_assoc, h1, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- **Algorithm 1, Loop Invariant (Steps 3–5, `main.tex:655-657`)**:
After initialization and `n` applications of the constant amplifier subcircuit `A_{α=1}`, the
register state equals
`U.det ^ (n + 1) • (sin((n + 1) Δ_d) |Ψ_0⟩ + cos((n + 1) Δ_d) |Ψ_⊥⟩)`. -/
theorem alg_qura_loop_invariant {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {U : Matrix (ZMod d) (ZMod d) ℂ} (hU : U ∈ unitaryGroup (ZMod d) ℂ)
    (n : ℕ) (φ : ZMod d → ℂ) :
    let hcard : 2 ≤ Fintype.card (ZMod d) := by simpa [ZMod.card] using hd
    let F := statePrepUnitary (G := ZMod d) hcard (α := 1) (by norm_num) (by norm_num)
    let W := miyazakiUnitary hd
    evalCircuit (encoderCircuit hd W ++ (List.replicate n (ampGeneralCircuit hd W F)).flatten) U *ᵥ
        ((embedAmp d *
          (ketTensorId (ι := (ZMod d × ZMod d) × ZMod d) (ketBool false) *
            ketTensorId (ι := ZMod d) (zeroVec (ZMod d × ZMod d)))) *ᵥ φ) =
      (U.det ^ (n + 1)) •
        (embedAmp d *ᵥ
          (((Real.sin (((n + 1 : ℕ) : ℝ) * deltaAngle d) : ℂ) • psiZero U +
            (Real.cos (((n + 1 : ℕ) : ℝ) * deltaAngle d) : ℂ) • psiPerp U) *ᵥ φ)) := by
  intro hcard F W
  have hF0 : (F : Matrix (ZMod d × ZMod d) (ZMod d × ZMod d) ℂ) *ᵥ zeroVec (ZMod d × ZMod d) =
      zeroPerpVec (ZMod d) := by
    simpa only [F, coe_statePrepUnitary] using statePrepMatrix_one_mulVec_zero hcard
  have hcor := cor_amp_pow hd hU F.2 hF0 (m := n + 1) (Nat.succ_pos n)
  simp only [Nat.add_sub_cancel] at hcor
  have hWspec := miyazakiUnitary_spec hd hU
  rw [evalCircuit_append, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    ← Matrix.mul_assoc (evalCircuit (encoderCircuit hd W) U),
    evalCircuit_encoderCircuit_mul_embedAmp hd (W := W) hWspec,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc (evalCircuit (List.replicate n (ampGeneralCircuit hd W F)).flatten U),
    evalCircuit_ampGeneralCircuit_pow_mul_embedAmp hd (W := W) F hWspec n,
    Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← pow_succ', Matrix.mul_assoc,
    Matrix.mul_assoc, hcor, Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- **Algorithm 1, Step 6 (`\label{alg:qura}`, `main.tex:658`)**:
Setting `n = ⌈π / (2 Δ_d)⌉ - 2` and `δ = cos Δ_d / sin((n + 1) Δ_d) = quraAlpha d`, the final
tunable amplifier step outputs `(det U)^{n+2} |0⟩_anc ⊗ U† |φ⟩` (and exact `|0⟩_anc ⊗ U† |φ⟩`
for `U ∈ SU(d)`). -/
theorem alg_qura_correct {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {U : Matrix (ZMod d) (ZMod d) ℂ} (hU : U ∈ unitaryGroup (ZMod d) ℂ)
    (φ : ZMod d → ℂ) :
    let n : ℕ := Nat.ceil (Real.pi / (2 * deltaAngle d)) - 2
    let δ : ℝ := Real.cos (deltaAngle d) / Real.sin (((n + 1 : ℕ) : ℝ) * deltaAngle d)
    δ = quraAlpha d ∧
      ((evalCircuit (quraCircuit d) U).submatrix (quraSplitEquiv d).symm (quraSplitEquiv d).symm *ᵥ
        tensorVec (quraInitAnc d) φ =
        (U.det ^ (n + 2)) • tensorVec (quraInitAnc d) (Uᴴ *ᵥ φ)) := by
  have hc := three_le_ceil_pi_div_two_delta hd
  have hn1 : Nat.ceil (Real.pi / (2 * deltaAngle d)) - 2 + 1 = quraSteps d := by
    rw [quraSteps_eq]; omega
  have hn2 : Nat.ceil (Real.pi / (2 * deltaAngle d)) - 2 + 2 = quraSteps d + 1 := by
    rw [quraSteps_eq]; omega
  refine ⟨?_, ?_⟩
  · rw [hn1, quraAlpha_eq]
  · rw [hn2, ← ketTensorId_mulVec, Matrix.mulVec_mulVec,
      evalCircuit_quraCircuit_mul_init d hU, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      ketTensorId_mulVec]

end QuraCircuitConstruction

end Papers.arxiv_2403_04704
