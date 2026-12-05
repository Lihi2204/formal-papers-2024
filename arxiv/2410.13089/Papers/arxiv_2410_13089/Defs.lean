module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided Systems",
   arXiv:2410.13089 (v1), https://arxiv.org/abs/2410.13089v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockBidiagonal
public import PaperLib.LinearAlgebra.Matrix.CayleyTransform
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

import Mathlib.Tactic.Ring

/-!
# Core Definitions for Multi-RIS Multiport Modeling and Scaling Laws

This module defines the canonical multiport network carriers, structural assumptions, impedance-
and scattering-domain channel functions, line-of-sight (LoS) phase arrays, phase-shift
configurations, and closed-form scaling-law quantities for Matteo Nerini, Gabriele Gradoni, and
Bruno Clerckx, *"Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided Systems"*,
`arXiv:2410.13089v1`, under standard Lean axioms.

## Main declarations

* `PortIdx`, `card_portIdx`, `MultiportNetwork`, `MultiportNetwork.toMatrix`,
  `MultiportNetwork.ofMatrix`, `MultiportNetwork.equivMatrix`, `MultiportNetwork.txToRisBlock`,
  `MultiportNetwork.risToRxBlock`, `MultiportNetwork.risToTxBlock`,
  `MultiportNetwork.rxToRisBlock`, `MultiportNetwork.risSubBlock`: `(2 + L * N_I)`-port impedance
  network partition and sub-block projections.
* `risBlockDiagonal`, `IsUnilateralTxRx`, `IsMatchedTxRx`, `channelOfImpedance`,
  `IsSingleHopBlocked`, `IsUnilateralRIS`, `IsNearestNeighborRIS`, `IsMatchedUncoupledRIS`:
  RIS block-diagonal load, six multiport simplifying assumptions, and impedance-domain channel.
* `scatteringMatrix`, `normalizedTxToRis`, `normalizedRisToRx`, `normalizedInterRis`,
  `physicsCompliantChannel`, `widelyUsedChannel`: RIS scattering Cayley transform, normalized
  channel blocks, physics-compliant channel model, and widely used channel model.
* `unitRowVec`, `unitColVec`, `diagPhaseMatrix`, `losRisToRx`, `losTxToRis`, `losInterRis`,
  `totalPathGain`, `losOutPhase`, `losInPhase`, `physicsHopFactor`, `widelyUsedHopFactor`,
  `optimalPhysicsPhase`, `paperPrintedPhysicsPhase`, `optimalWidelyUsedPhase`: LoS channel blocks,
  per-RIS scalar hop factors, globally optimal RIS phase shifts, and printed phase formula.
* `physicsAvgChannelGain`, `widelyUsedAvgChannelGain`, `relativeGainDiff`,
  `theoreticalRelativeDiff`: closed-form expected channel gains and relative gain difference.

## Source correspondence

* `main.tex`, Section II (lines 90–149, Eq. (2)): `PortIdx`, `MultiportNetwork`,
  block projections.
* `main.tex`, Section III (lines 151–310, Assumptions 1–6): `risBlockDiagonal`,
  `IsUnilateralTxRx`, `IsMatchedTxRx`,
  `channelOfImpedance`, `IsSingleHopBlocked`, `IsUnilateralRIS`, `IsNearestNeighborRIS`,
  `IsMatchedUncoupledRIS`, `scatteringMatrix`, `normalizedTxToRis`, `normalizedRisToRx`,
  `normalizedInterRis`, `physicsCompliantChannel`, `widelyUsedChannel`.
* `main.tex`, Section IV (lines 319–406):
  `unitRowVec`, `unitColVec`, `diagPhaseMatrix`, `losRisToRx`, `losTxToRis`, `losInterRis`,
  `totalPathGain`, `physicsHopFactor`, `widelyUsedHopFactor`, `optimalPhysicsPhase`,
  `paperPrintedPhysicsPhase`, `optimalWidelyUsedPhase`, `physicsAvgChannelGain`,
  `widelyUsedAvgChannelGain`.
* `main.tex`, Section V (lines 415–436):
  `relativeGainDiff`, `theoreticalRelativeDiff`.

## Formalization Notes

See `README.md#formalization-notes` and `LoSOptimization.lean` regarding the sign and $\pi$-offset
in the printed phase
formulas of Section IV-A (`paperPrintedPhysicsPhase` vs. `optimalPhysicsPhase`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_13089

/-! ### 1. Multiport Network Partition -/

/-- Port index type `Unit ⊕ (Fin L × Fin N_I) ⊕ Unit` for a `(2 + L * N_I)`-port network
comprising one transmitter port (`Sum.inl ()`), `L` RISs of `N_I` elements each
(`Sum.inr (Sum.inl (ℓ, n))`), and one receiver port (`Sum.inr (Sum.inr ())`). -/
abbrev PortIdx (L N_I : ℕ) : Type :=
  Unit ⊕ (Fin L × Fin N_I) ⊕ Unit

/-- The port index type `PortIdx L N_I` has cardinality `2 + L * N_I`. -/
theorem card_portIdx (L N_I : ℕ) : Fintype.card (PortIdx L N_I) = 2 + L * N_I := by
  simp [PortIdx]
  ring

/-- Partitioned impedance matrix `Z ∈ ℂ^{(2 + L * N_I) × (2 + L * N_I)}` of a multi-RIS aided
communication system with single-antenna transmitter and receiver. -/
@[ext]
structure MultiportNetwork (L N_I : ℕ) where
  /-- Transmitter antenna self-impedance `z_TT`. -/
  zTT : ℂ
  /-- Transmission impedance matrix `z_TI` from the RISs to the transmitter. -/
  zTI : Matrix Unit (Fin L × Fin N_I) ℂ
  /-- Transmission impedance `z_TR` from the receiver to the transmitter. -/
  zTR : ℂ
  /-- Transmission impedance matrix `z_IT` from the transmitter to the RISs. -/
  zIT : Matrix (Fin L × Fin N_I) Unit ℂ
  /-- Inter- and intra-RIS impedance matrix `Z_II`. -/
  ZII : Matrix (Fin L × Fin N_I) (Fin L × Fin N_I) ℂ
  /-- Transmission impedance matrix `z_IR` from the receiver to the RISs. -/
  zIR : Matrix (Fin L × Fin N_I) Unit ℂ
  /-- Transmission impedance `z_RT` from the transmitter to the receiver. -/
  zRT : ℂ
  /-- Transmission impedance matrix `z_RI` from the RISs to the receiver. -/
  zRI : Matrix Unit (Fin L × Fin N_I) ℂ
  /-- Receiver antenna self-impedance `z_RR`. -/
  zRR : ℂ

namespace MultiportNetwork

variable {L N_I : ℕ}

/-- Assemble the full `(2 + L * N_I) × (2 + L * N_I)` impedance matrix from its 9 blocks. -/
def toMatrix (net : MultiportNetwork L N_I) :
    Matrix (PortIdx L N_I) (PortIdx L N_I) ℂ :=
  Matrix.of fun p q ↦ match p, q with
    | Sum.inl (), Sum.inl () => net.zTT
    | Sum.inl (), Sum.inr (Sum.inl q') => net.zTI () q'
    | Sum.inl (), Sum.inr (Sum.inr ()) => net.zTR
    | Sum.inr (Sum.inl p'), Sum.inl () => net.zIT p' ()
    | Sum.inr (Sum.inl p'), Sum.inr (Sum.inl q') => net.ZII p' q'
    | Sum.inr (Sum.inl p'), Sum.inr (Sum.inr ()) => net.zIR p' ()
    | Sum.inr (Sum.inr ()), Sum.inl () => net.zRT
    | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl q') => net.zRI () q'
    | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => net.zRR

/-- Partition a `(2 + L * N_I) × (2 + L * N_I)` matrix into a `MultiportNetwork`. -/
def ofMatrix (Z : Matrix (PortIdx L N_I) (PortIdx L N_I) ℂ) :
    MultiportNetwork L N_I where
  zTT := Z (Sum.inl ()) (Sum.inl ())
  zTI := Matrix.of fun _ q ↦ Z (Sum.inl ()) (Sum.inr (Sum.inl q))
  zTR := Z (Sum.inl ()) (Sum.inr (Sum.inr ()))
  zIT := Matrix.of fun p _ ↦ Z (Sum.inr (Sum.inl p)) (Sum.inl ())
  ZII := Matrix.of fun p q ↦ Z (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl q))
  zIR := Matrix.of fun p _ ↦ Z (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr ()))
  zRT := Z (Sum.inr (Sum.inr ())) (Sum.inl ())
  zRI := Matrix.of fun _ q ↦ Z (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl q))
  zRR := Z (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ()))

theorem toMatrix_def (net : MultiportNetwork L N_I) :
    net.toMatrix = Matrix.of fun p q ↦ match p, q with
      | Sum.inl (), Sum.inl () => net.zTT
      | Sum.inl (), Sum.inr (Sum.inl q') => net.zTI () q'
      | Sum.inl (), Sum.inr (Sum.inr ()) => net.zTR
      | Sum.inr (Sum.inl p'), Sum.inl () => net.zIT p' ()
      | Sum.inr (Sum.inl p'), Sum.inr (Sum.inl q') => net.ZII p' q'
      | Sum.inr (Sum.inl p'), Sum.inr (Sum.inr ()) => net.zIR p' ()
      | Sum.inr (Sum.inr ()), Sum.inl () => net.zRT
      | Sum.inr (Sum.inr ()), Sum.inr (Sum.inl q') => net.zRI () q'
      | Sum.inr (Sum.inr ()), Sum.inr (Sum.inr ()) => net.zRR := by
  rfl

theorem ofMatrix_def (Z : Matrix (PortIdx L N_I) (PortIdx L N_I) ℂ) :
    ofMatrix Z =
      { zTT := Z (Sum.inl ()) (Sum.inl ())
        zTI := Matrix.of fun _ q ↦ Z (Sum.inl ()) (Sum.inr (Sum.inl q))
        zTR := Z (Sum.inl ()) (Sum.inr (Sum.inr ()))
        zIT := Matrix.of fun p _ ↦ Z (Sum.inr (Sum.inl p)) (Sum.inl ())
        ZII := Matrix.of fun p q ↦ Z (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl q))
        zIR := Matrix.of fun p _ ↦ Z (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr ()))
        zRT := Z (Sum.inr (Sum.inr ())) (Sum.inl ())
        zRI := Matrix.of fun _ q ↦ Z (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inl q))
        zRR := Z (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) } := by
  rfl

@[simp, grind =]
theorem toMatrix_inl_inl (net : MultiportNetwork L N_I) (u v : Unit) :
    net.toMatrix (Sum.inl u) (Sum.inl v) = net.zTT := by
  rfl

@[simp, grind =]
theorem toMatrix_inl_inr_inl (net : MultiportNetwork L N_I)
    (u : Unit) (q : Fin L × Fin N_I) :
    net.toMatrix (Sum.inl u) (Sum.inr (Sum.inl q)) = net.zTI () q := by
  rfl

@[simp, grind =]
theorem toMatrix_inl_inr_inr (net : MultiportNetwork L N_I) (u v : Unit) :
    net.toMatrix (Sum.inl u) (Sum.inr (Sum.inr v)) = net.zTR := by
  rfl

@[simp, grind =]
theorem toMatrix_inr_inl_inl (net : MultiportNetwork L N_I)
    (p : Fin L × Fin N_I) (v : Unit) :
    net.toMatrix (Sum.inr (Sum.inl p)) (Sum.inl v) = net.zIT p () := by
  rfl

@[simp, grind =]
theorem toMatrix_inr_inl_inr_inl (net : MultiportNetwork L N_I)
    (p q : Fin L × Fin N_I) :
    net.toMatrix (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inl q)) = net.ZII p q := by
  rfl

@[simp, grind =]
theorem toMatrix_inr_inl_inr_inr (net : MultiportNetwork L N_I)
    (p : Fin L × Fin N_I) (v : Unit) :
    net.toMatrix (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr v)) = net.zIR p () := by
  rfl

@[simp, grind =]
theorem toMatrix_inr_inr_inl (net : MultiportNetwork L N_I) (u v : Unit) :
    net.toMatrix (Sum.inr (Sum.inr u)) (Sum.inl v) = net.zRT := by
  rfl

@[simp, grind =]
theorem toMatrix_inr_inr_inr_inl (net : MultiportNetwork L N_I)
    (u : Unit) (q : Fin L × Fin N_I) :
    net.toMatrix (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inl q)) = net.zRI () q := by
  rfl

@[simp, grind =]
theorem toMatrix_inr_inr_inr_inr (net : MultiportNetwork L N_I) (u v : Unit) :
    net.toMatrix (Sum.inr (Sum.inr u)) (Sum.inr (Sum.inr v)) = net.zRR := by
  rfl

@[simp]
theorem ofMatrix_toMatrix (net : MultiportNetwork L N_I) :
    ofMatrix net.toMatrix = net := by
  ext <;> rfl

@[simp]
theorem toMatrix_ofMatrix (Z : Matrix (PortIdx L N_I) (PortIdx L N_I) ℂ) :
    (ofMatrix Z).toMatrix = Z := by
  ext p q
  rcases p with ⟨⟩ | ⟨p | ⟨⟩⟩ <;> rcases q with ⟨⟩ | ⟨q | ⟨⟩⟩ <;> rfl

/-- Equivalence between partitioned `MultiportNetwork L N_I` records and square matrices on
`PortIdx L N_I`. -/
def equivMatrix (L N_I : ℕ) :
    MultiportNetwork L N_I ≃ Matrix (PortIdx L N_I) (PortIdx L N_I) ℂ where
  toFun := toMatrix
  invFun := ofMatrix
  left_inv := ofMatrix_toMatrix
  right_inv := toMatrix_ofMatrix

@[simp]
theorem equivMatrix_apply (net : MultiportNetwork L N_I) :
    equivMatrix L N_I net = net.toMatrix := by
  rfl

@[simp]
theorem equivMatrix_symm_apply (Z : Matrix (PortIdx L N_I) (PortIdx L N_I) ℂ) :
    (equivMatrix L N_I).symm Z = ofMatrix Z := by
  rfl

/-- Transmission impedance vector `z_{IT,ℓ} ∈ ℂ^{N_I × 1}` from the transmitter to the
`ℓ`-th RIS. -/
def txToRisBlock (net : MultiportNetwork L N_I) (ℓ : Fin L) :
    Matrix (Fin N_I) Unit ℂ :=
  net.zIT.submatrix (fun n ↦ (ℓ, n)) id

/-- Transmission impedance vector `z_{RI,ℓ} ∈ ℂ^{1 × N_I}` from the `ℓ`-th RIS to the
receiver. -/
def risToRxBlock (net : MultiportNetwork L N_I) (ℓ : Fin L) :
    Matrix Unit (Fin N_I) ℂ :=
  net.zRI.submatrix id (fun n ↦ (ℓ, n))

/-- Transmission impedance vector `z_{TI,ℓ} ∈ ℂ^{1 × N_I}` from the `ℓ`-th RIS to the
transmitter. -/
def risToTxBlock (net : MultiportNetwork L N_I) (ℓ : Fin L) :
    Matrix Unit (Fin N_I) ℂ :=
  net.zTI.submatrix id (fun n ↦ (ℓ, n))

/-- Transmission impedance vector `z_{IR,ℓ} ∈ ℂ^{N_I × 1}` from the receiver to the `ℓ`-th RIS. -/
def rxToRisBlock (net : MultiportNetwork L N_I) (ℓ : Fin L) :
    Matrix (Fin N_I) Unit ℂ :=
  net.zIR.submatrix (fun n ↦ (ℓ, n)) id

/-- Impedance sub-block `(Z_II)_{i,j} ∈ ℂ^{N_I × N_I}`, representing the array impedance
`Z_{II,ℓ}` when `i = j` and the inter-RIS transmission impedance `Z_{i,j}` from RIS `j` to
RIS `i` when `i ≠ j`. -/
def risSubBlock (net : MultiportNetwork L N_I) (i j : Fin L) :
    Matrix (Fin N_I) (Fin N_I) ℂ :=
  net.ZII.prodBlock i j

theorem txToRisBlock_def (net : MultiportNetwork L N_I) (ℓ : Fin L) :
    net.txToRisBlock ℓ = net.zIT.submatrix (fun n ↦ (ℓ, n)) id := by
  rfl

theorem risToRxBlock_def (net : MultiportNetwork L N_I) (ℓ : Fin L) :
    net.risToRxBlock ℓ = net.zRI.submatrix id (fun n ↦ (ℓ, n)) := by
  rfl

theorem risToTxBlock_def (net : MultiportNetwork L N_I) (ℓ : Fin L) :
    net.risToTxBlock ℓ = net.zTI.submatrix id (fun n ↦ (ℓ, n)) := by
  rfl

theorem rxToRisBlock_def (net : MultiportNetwork L N_I) (ℓ : Fin L) :
    net.rxToRisBlock ℓ = net.zIR.submatrix (fun n ↦ (ℓ, n)) id := by
  rfl

theorem risSubBlock_def (net : MultiportNetwork L N_I) (i j : Fin L) :
    net.risSubBlock i j = net.ZII.prodBlock i j := by
  rfl

@[simp, grind =]
theorem txToRisBlock_apply (net : MultiportNetwork L N_I)
    (ℓ : Fin L) (n : Fin N_I) (u : Unit) :
    net.txToRisBlock ℓ n u = net.zIT (ℓ, n) u := by
  rfl

@[simp, grind =]
theorem risToRxBlock_apply (net : MultiportNetwork L N_I)
    (ℓ : Fin L) (u : Unit) (n : Fin N_I) :
    net.risToRxBlock ℓ u n = net.zRI u (ℓ, n) := by
  rfl

@[simp, grind =]
theorem risToTxBlock_apply (net : MultiportNetwork L N_I)
    (ℓ : Fin L) (u : Unit) (n : Fin N_I) :
    net.risToTxBlock ℓ u n = net.zTI u (ℓ, n) := by
  rfl

@[simp, grind =]
theorem rxToRisBlock_apply (net : MultiportNetwork L N_I)
    (ℓ : Fin L) (n : Fin N_I) (u : Unit) :
    net.rxToRisBlock ℓ n u = net.zIR (ℓ, n) u := by
  rfl

@[simp, grind =]
theorem risSubBlock_apply (net : MultiportNetwork L N_I)
    (i j : Fin L) (a b : Fin N_I) :
    net.risSubBlock i j a b = net.ZII (i, a) (j, b) := by
  simp [risSubBlock_def]

end MultiportNetwork

/-! ### 2. Multiport Assumptions and Channel Models -/

/-- Block-diagonal RIS reconfigurable impedance matrix `Z_I = diag(Z_{I,1}, ..., Z_{I,L})`
on `Fin L × Fin N_I`. -/
def risBlockDiagonal {L N_I : ℕ} (ZI : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    Matrix (Fin L × Fin N_I) (Fin L × Fin N_I) ℂ :=
  Matrix.ofBlocks fun i j ↦ if i = j then ZI i else 0

theorem risBlockDiagonal_def {L N_I : ℕ} (ZI : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) :
    risBlockDiagonal ZI = Matrix.ofBlocks fun i j ↦ if i = j then ZI i else 0 := by
  rfl

@[simp, grind =]
theorem prodBlock_risBlockDiagonal {L N_I : ℕ}
    (ZI : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (i j : Fin L) :
    (risBlockDiagonal ZI).prodBlock i j = if i = j then ZI i else 0 := by
  simp [risBlockDiagonal_def]

@[simp, grind =]
theorem risBlockDiagonal_apply {L N_I : ℕ}
    (ZI : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (p q : Fin L × Fin N_I) :
    risBlockDiagonal ZI p q = (if p.1 = q.1 then ZI p.1 else 0) p.2 q.2 := by
  simp [risBlockDiagonal_def]

/-- Unilateral transmitter and receiver propagation: reverse transmission blocks from the RISs
and receiver to the transmitter, and from the receiver to the RISs, vanish. -/
def IsUnilateralTxRx {L N_I : ℕ} (net : MultiportNetwork L N_I) : Prop :=
  net.zTI = 0 ∧ net.zTR = 0 ∧ net.zIR = 0

@[simp, grind =]
theorem isUnilateralTxRx_iff {L N_I : ℕ} (net : MultiportNetwork L N_I) :
    IsUnilateralTxRx net ↔ net.zTI = 0 ∧ net.zTR = 0 ∧ net.zIR = 0 :=
  Iff.rfl

/-- Perfect impedance matching of the transmitting and receiving antennas to `Z₀`. -/
def IsMatchedTxRx {L N_I : ℕ} (net : MultiportNetwork L N_I) (Z₀ : ℂ) : Prop :=
  net.zTT = Z₀ ∧ net.zRR = Z₀

@[simp, grind =]
theorem isMatchedTxRx_iff {L N_I : ℕ} (net : MultiportNetwork L N_I) (Z₀ : ℂ) :
    IsMatchedTxRx net Z₀ ↔ net.zTT = Z₀ ∧ net.zRR = Z₀ :=
  Iff.rfl

/-- Multiport wireless channel `h = (2 * Z₀)⁻¹ * (z_RT - (z_RI * (Z_I + Z_II)⁻¹ * z_IT) () ())`
in terms of the network impedance blocks, RIS load `Z_I`, and reference impedance `Z₀`. -/
noncomputable def channelOfImpedance {L N_I : ℕ} (net : MultiportNetwork L N_I)
    (ZI : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ : ℂ) : ℂ :=
  (2 * Z₀)⁻¹ * (net.zRT - (net.zRI * (risBlockDiagonal ZI + net.ZII)⁻¹ * net.zIT) () ())

theorem channelOfImpedance_def {L N_I : ℕ} (net : MultiportNetwork L N_I)
    (ZI : Fin L → Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ : ℂ) :
    channelOfImpedance net ZI Z₀ =
      (2 * Z₀)⁻¹ * (net.zRT - (net.zRI * (risBlockDiagonal ZI + net.ZII)⁻¹ * net.zIT) () ()) := by
  rfl

/-- Single-hop link blocking in an `(m + 1)`-RIS network: the transmitter couples only to the
first RIS (`ℓ = 0`), the receiver couples only to the last RIS (`ℓ = Fin.last m`), and the direct
transmitter-to-receiver path is obstructed (`z_RT = 0`). -/
def IsSingleHopBlocked {m N_I : ℕ} (net : MultiportNetwork (m + 1) N_I) : Prop :=
  (∀ ℓ : Fin (m + 1), ℓ ≠ 0 → net.txToRisBlock ℓ = 0) ∧
  (∀ ℓ : Fin (m + 1), ℓ ≠ Fin.last m → net.risToRxBlock ℓ = 0) ∧
  net.zRT = 0

@[simp, grind =]
theorem isSingleHopBlocked_iff {m N_I : ℕ} (net : MultiportNetwork (m + 1) N_I) :
    IsSingleHopBlocked net ↔
      (∀ ℓ : Fin (m + 1), ℓ ≠ 0 → net.txToRisBlock ℓ = 0) ∧
      (∀ ℓ : Fin (m + 1), ℓ ≠ Fin.last m → net.risToRxBlock ℓ = 0) ∧
      net.zRT = 0 :=
  Iff.rfl

/-- Unilateral inter-RIS propagation: feedback impedance blocks `Z_{i,j}` vanish whenever
`i < j`. -/
def IsUnilateralRIS {L N_I : ℕ} (net : MultiportNetwork L N_I) : Prop :=
  ∀ i j : Fin L, i < j → net.risSubBlock i j = 0

/-- Nearest-neighbor inter-RIS connectivity: non-adjacent forward blocks `Z_{i,j}` vanish whenever
`j.1 + 1 < i.1`. -/
def IsNearestNeighborRIS {L N_I : ℕ} (net : MultiportNetwork L N_I) : Prop :=
  ∀ i j : Fin L, j.1 + 1 < i.1 → net.risSubBlock i j = 0

/-- Matched and uncoupled RIS antenna arrays: every diagonal array block equals `Z₀ • 1`. -/
def IsMatchedUncoupledRIS {L N_I : ℕ} (net : MultiportNetwork L N_I) (Z₀ : ℂ) : Prop :=
  ∀ ℓ : Fin L, net.risSubBlock ℓ ℓ = Z₀ • 1

@[simp, grind =]
theorem isUnilateralRIS_iff {L N_I : ℕ} (net : MultiportNetwork L N_I) :
    IsUnilateralRIS net ↔ ∀ i j : Fin L, i < j → net.risSubBlock i j = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isNearestNeighborRIS_iff {L N_I : ℕ} (net : MultiportNetwork L N_I) :
    IsNearestNeighborRIS net ↔ ∀ i j : Fin L, j.1 + 1 < i.1 → net.risSubBlock i j = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isMatchedUncoupledRIS_iff {L N_I : ℕ} (net : MultiportNetwork L N_I) (Z₀ : ℂ) :
    IsMatchedUncoupledRIS net Z₀ ↔ ∀ ℓ : Fin L, net.risSubBlock ℓ ℓ = Z₀ • 1 :=
  Iff.rfl

/-- Scattering matrix `Θ = (Z_I + Z₀ • 1)⁻¹ * (Z_I - Z₀ • 1)` of an `N_I`-port RIS reconfigurable
impedance network at reference impedance `Z₀`. -/
noncomputable def scatteringMatrix {N_I : ℕ}
    (ZI : Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ : ℂ) : Matrix (Fin N_I) (Fin N_I) ℂ :=
  Matrix.cayleyTransform ZI Z₀

theorem scatteringMatrix_def {N_I : ℕ}
    (ZI : Matrix (Fin N_I) (Fin N_I) ℂ) (Z₀ : ℂ) :
    scatteringMatrix ZI Z₀ = Matrix.cayleyTransform ZI Z₀ := by
  rfl

/-- Normalized transmitter-to-first-RIS channel vector `h_{IT,1} = (2 * Z₀)⁻¹ • z_{IT,1}`. -/
noncomputable def normalizedTxToRis {m N_I : ℕ}
    (net : MultiportNetwork (m + 1) N_I) (Z₀ : ℂ) : Matrix (Fin N_I) Unit ℂ :=
  (2 * Z₀)⁻¹ • net.txToRisBlock 0

/-- Normalized last-RIS-to-receiver channel vector `h_{RI,L} = (2 * Z₀)⁻¹ • z_{RI,L}`. -/
noncomputable def normalizedRisToRx {m N_I : ℕ}
    (net : MultiportNetwork (m + 1) N_I) (Z₀ : ℂ) : Matrix Unit (Fin N_I) ℂ :=
  (2 * Z₀)⁻¹ • net.risToRxBlock (Fin.last m)

/-- Normalized inter-RIS channel matrix `H_{ℓ,ℓ-1} = (2 * Z₀)⁻¹ • Z_{ℓ,ℓ-1}` indexed in
descending hop order `k : Fin m` (`ℓ = m + 1 - k` down to `2`). -/
noncomputable def normalizedInterRis {m N_I : ℕ}
    (net : MultiportNetwork (m + 1) N_I) (Z₀ : ℂ) (k : Fin m) :
    Matrix (Fin N_I) (Fin N_I) ℂ :=
  (2 * Z₀)⁻¹ • net.risSubBlock ⟨m - k, by omega⟩ ⟨m - k - 1, by omega⟩

theorem normalizedTxToRis_def {m N_I : ℕ}
    (net : MultiportNetwork (m + 1) N_I) (Z₀ : ℂ) :
    normalizedTxToRis net Z₀ = (2 * Z₀)⁻¹ • net.txToRisBlock 0 := by
  rfl

theorem normalizedRisToRx_def {m N_I : ℕ}
    (net : MultiportNetwork (m + 1) N_I) (Z₀ : ℂ) :
    normalizedRisToRx net Z₀ = (2 * Z₀)⁻¹ • net.risToRxBlock (Fin.last m) := by
  rfl

theorem normalizedInterRis_def {m N_I : ℕ}
    (net : MultiportNetwork (m + 1) N_I) (Z₀ : ℂ) (k : Fin m) :
    normalizedInterRis net Z₀ k =
      (2 * Z₀)⁻¹ • net.risSubBlock ⟨m - k, by omega⟩ ⟨m - k - 1, by omega⟩ := by
  rfl

/-- Physics-compliant cascaded multi-RIS channel model
`h = h_{RI,L} (Θ_L - I) (∏_{ℓ=L}^2 H_{ℓ,ℓ-1} (Θ_{ℓ-1} - I)) h_{IT,1}`, retaining the structural
scattering term `- 1` at each RIS. -/
def physicsCompliantChannel {m N_I : ℕ}
    (hRL : Matrix Unit (Fin N_I) ℂ)
    (hIT : Matrix (Fin N_I) Unit ℂ)
    (HInter : Fin m → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin (m + 1) → Matrix (Fin N_I) (Fin N_I) ℂ) : ℂ :=
  ((hRL * (Θ (Fin.last m) - 1) *
    (List.ofFn fun k : Fin m ↦ HInter k * (Θ ⟨m - k - 1, by omega⟩ - 1)).prod * hIT :
    Matrix Unit Unit ℂ) () ())

theorem physicsCompliantChannel_def {m N_I : ℕ}
    (hRL : Matrix Unit (Fin N_I) ℂ)
    (hIT : Matrix (Fin N_I) Unit ℂ)
    (HInter : Fin m → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin (m + 1) → Matrix (Fin N_I) (Fin N_I) ℂ) :
    physicsCompliantChannel hRL hIT HInter Θ =
      ((hRL * (Θ (Fin.last m) - 1) *
        (List.ofFn fun k : Fin m ↦ HInter k * (Θ ⟨m - k - 1, by omega⟩ - 1)).prod * hIT :
        Matrix Unit Unit ℂ) () ()) := by
  rfl

/-- Widely used cascaded multi-RIS channel model
`h' = h_{RI,L} Θ_L (∏_{ℓ=L}^2 H_{ℓ,ℓ-1} Θ_{ℓ-1}) h_{IT,1}`, omitting the structural scattering
term `- 1` at each RIS. -/
def widelyUsedChannel {m N_I : ℕ}
    (hRL : Matrix Unit (Fin N_I) ℂ)
    (hIT : Matrix (Fin N_I) Unit ℂ)
    (HInter : Fin m → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin (m + 1) → Matrix (Fin N_I) (Fin N_I) ℂ) : ℂ :=
  ((hRL * Θ (Fin.last m) *
    (List.ofFn fun k : Fin m ↦ HInter k * Θ ⟨m - k - 1, by omega⟩).prod * hIT :
    Matrix Unit Unit ℂ) () ())

theorem widelyUsedChannel_def {m N_I : ℕ}
    (hRL : Matrix Unit (Fin N_I) ℂ)
    (hIT : Matrix (Fin N_I) Unit ℂ)
    (HInter : Fin m → Matrix (Fin N_I) (Fin N_I) ℂ)
    (Θ : Fin (m + 1) → Matrix (Fin N_I) (Fin N_I) ℂ) :
    widelyUsedChannel hRL hIT HInter Θ =
      ((hRL * Θ (Fin.last m) *
        (List.ofFn fun k : Fin m ↦ HInter k * Θ ⟨m - k - 1, by omega⟩).prod * hIT :
        Matrix Unit Unit ℂ) () ()) := by
  rfl

/-! ### 3. Line-of-Sight Channel Arrays, Phase Shifts, and Scaling-Law Quantities -/

/-- Unit-modulus row vector `[e^{j φ_1}, ..., e^{j φ_{N_I}}] ∈ ℂ^{1 × N_I}`. -/
noncomputable def unitRowVec {N_I : ℕ} (φ : Fin N_I → ℝ) : Matrix Unit (Fin N_I) ℂ :=
  Matrix.of fun _ n ↦ Complex.exp ((φ n : ℂ) * Complex.I)

/-- Unit-modulus column vector `[e^{j φ_1}, ..., e^{j φ_{N_I}}]ᵀ ∈ ℂ^{N_I × 1}`. -/
noncomputable def unitColVec {N_I : ℕ} (φ : Fin N_I → ℝ) : Matrix (Fin N_I) Unit ℂ :=
  Matrix.of fun n _ ↦ Complex.exp ((φ n : ℂ) * Complex.I)

/-- Diagonal RIS phase-shift scattering matrix `diag(e^{j θ_1}, ..., e^{j θ_{N_I}})`. -/
noncomputable def diagPhaseMatrix {N_I : ℕ} (θ : Fin N_I → ℝ) :
    Matrix (Fin N_I) (Fin N_I) ℂ :=
  Matrix.diagonal fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I)

@[simp, grind =]
theorem unitRowVec_apply {N_I : ℕ} (φ : Fin N_I → ℝ) (u : Unit) (n : Fin N_I) :
    unitRowVec φ u n = Complex.exp ((φ n : ℂ) * Complex.I) := by
  rfl

@[simp, grind =]
theorem unitColVec_apply {N_I : ℕ} (φ : Fin N_I → ℝ) (n : Fin N_I) (u : Unit) :
    unitColVec φ n u = Complex.exp ((φ n : ℂ) * Complex.I) := by
  rfl

theorem diagPhaseMatrix_def {N_I : ℕ} (θ : Fin N_I → ℝ) :
    diagPhaseMatrix θ = Matrix.diagonal fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I) := by
  rfl

/-- Line-of-sight channel row vector `h_{RI,L} = Λ_{RI,L} • h̃_{RI,L}` from the last RIS to the
receiver. -/
noncomputable def losRisToRx {N_I : ℕ} (ΛRL : ℝ) (φRL : Fin N_I → ℝ) :
    Matrix Unit (Fin N_I) ℂ :=
  (ΛRL : ℂ) • unitRowVec φRL

/-- Line-of-sight channel column vector `h_{IT,1} = Λ_{IT,1} • h̃_{IT,1}` from the transmitter to
the first RIS. -/
noncomputable def losTxToRis {N_I : ℕ} (ΛIT : ℝ) (φIT : Fin N_I → ℝ) :
    Matrix (Fin N_I) Unit ℂ :=
  (ΛIT : ℂ) • unitColVec φIT

/-- Rank-one line-of-sight inter-RIS channel matrix
`H_{ℓ,ℓ-1} = Λ_{ℓ,ℓ-1} • (ã_{ℓ,ℓ-1} * b̃_{ℓ,ℓ-1})` indexed in descending hop order `k : Fin m`
from ascending hop arrays `ΛInter, α, β : Fin m → ...` (where `r : Fin m` represents hop
`r.castSucc → r.succ`). -/
noncomputable def losInterRis {m N_I : ℕ}
    (ΛInter : Fin m → ℝ) (α β : Fin m → Fin N_I → ℝ) (k : Fin m) :
    Matrix (Fin N_I) (Fin N_I) ℂ :=
  let r : Fin m := ⟨m - 1 - k, by omega⟩
  (ΛInter r : ℂ) • (unitColVec (α r) * unitRowVec (β r))

theorem losRisToRx_def {N_I : ℕ} (ΛRL : ℝ) (φRL : Fin N_I → ℝ) :
    losRisToRx ΛRL φRL = (ΛRL : ℂ) • unitRowVec φRL := by
  rfl

theorem losTxToRis_def {N_I : ℕ} (ΛIT : ℝ) (φIT : Fin N_I → ℝ) :
    losTxToRis ΛIT φIT = (ΛIT : ℂ) • unitColVec φIT := by
  rfl

theorem losInterRis_def {m N_I : ℕ}
    (ΛInter : Fin m → ℝ) (α β : Fin m → Fin N_I → ℝ) (k : Fin m) :
    losInterRis ΛInter α β k =
      (ΛInter ⟨m - 1 - k, by omega⟩ : ℂ) •
        (unitColVec (α ⟨m - 1 - k, by omega⟩) * unitRowVec (β ⟨m - 1 - k, by omega⟩)) := by
  rfl

/-- Total multi-hop path gain `Λ = Λ_{RI,L} * (∏_{r : Fin m} ΛInter r) * Λ_{IT,1}`. -/
def totalPathGain {m : ℕ} (ΛRL : ℝ) (ΛInter : Fin m → ℝ) (ΛIT : ℝ) : ℝ :=
  ΛRL * (∏ r : Fin m, ΛInter r) * ΛIT

theorem totalPathGain_def {m : ℕ} (ΛRL : ℝ) (ΛInter : Fin m → ℝ) (ΛIT : ℝ) :
    totalPathGain ΛRL ΛInter ΛIT = ΛRL * (∏ r : Fin m, ΛInter r) * ΛIT := by
  rfl

/-- Outgoing LoS phase profile at RIS `ℓ : Fin (m + 1)`: `β ⟨ℓ, _⟩` for `ℓ < m` and `φRL` at
`ℓ = Fin.last m`. -/
def losOutPhase {m N_I : ℕ} (φRL : Fin N_I → ℝ) (β : Fin m → Fin N_I → ℝ)
    (ℓ : Fin (m + 1)) : Fin N_I → ℝ :=
  if h : ℓ.1 < m then β ⟨ℓ.1, h⟩ else φRL

/-- Incoming LoS phase profile at RIS `ℓ : Fin (m + 1)`: `φIT` at `ℓ = 0` and `α ⟨ℓ - 1, _⟩` for
`0 < ℓ`. -/
def losInPhase {m N_I : ℕ} (φIT : Fin N_I → ℝ) (α : Fin m → Fin N_I → ℝ)
    (ℓ : Fin (m + 1)) : Fin N_I → ℝ :=
  if h : 0 < ℓ.1 then α ⟨ℓ.1 - 1, by omega⟩ else φIT

theorem losOutPhase_def {m N_I : ℕ} (φRL : Fin N_I → ℝ) (β : Fin m → Fin N_I → ℝ)
    (ℓ : Fin (m + 1)) :
    losOutPhase φRL β ℓ = if h : ℓ.1 < m then β ⟨ℓ.1, h⟩ else φRL := by
  rfl

theorem losInPhase_def {m N_I : ℕ} (φIT : Fin N_I → ℝ) (α : Fin m → Fin N_I → ℝ)
    (ℓ : Fin (m + 1)) :
    losInPhase φIT α ℓ = if h : 0 < ℓ.1 then α ⟨ℓ.1 - 1, by omega⟩ else φIT := by
  rfl

/-- Per-RIS scalar factor `K = (w * (Θ - 1) * u) () ()` for the physics-compliant channel model. -/
def physicsHopFactor {N_I : ℕ}
    (w : Matrix Unit (Fin N_I) ℂ) (u : Matrix (Fin N_I) Unit ℂ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) : ℂ :=
  ((w * (Θ - 1) * u : Matrix Unit Unit ℂ) () ())

/-- Per-RIS scalar factor `K' = (w * Θ * u) () ()` for the widely used channel model. -/
def widelyUsedHopFactor {N_I : ℕ}
    (w : Matrix Unit (Fin N_I) ℂ) (u : Matrix (Fin N_I) Unit ℂ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) : ℂ :=
  ((w * Θ * u : Matrix Unit Unit ℂ) () ())

theorem physicsHopFactor_def {N_I : ℕ}
    (w : Matrix Unit (Fin N_I) ℂ) (u : Matrix (Fin N_I) Unit ℂ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) :
    physicsHopFactor w u Θ = ((w * (Θ - 1) * u : Matrix Unit Unit ℂ) () ()) := by
  rfl

theorem widelyUsedHopFactor_def {N_I : ℕ}
    (w : Matrix Unit (Fin N_I) ℂ) (u : Matrix (Fin N_I) Unit ℂ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) :
    widelyUsedHopFactor w u Θ = ((w * Θ * u : Matrix Unit Unit ℂ) () ()) := by
  rfl

/-- Globally optimal RIS phase shift `θ_n = π + arg((w * u) () ()) - arg(w () n) - arg(u n ())`
maximizing `‖physicsHopFactor w u (diagPhaseMatrix θ)‖ ^ 2` by aligning `w * Θ * u` with
`-(w * u)`. -/
noncomputable def optimalPhysicsPhase {N_I : ℕ}
    (w : Matrix Unit (Fin N_I) ℂ) (u : Matrix (Fin N_I) Unit ℂ) (n : Fin N_I) : ℝ :=
  Real.pi + Complex.arg ((w * u) () ()) - Complex.arg (w () n) - Complex.arg (u n ())

/-- Literally transcribed phase shift `θ_n = -arg((w * u) () ()) - arg(w () n) - arg(u n ())`
printed in Section IV-A of the source text (which omits the `π` shift from `-I` and flips the sign
on `arg((w * u) () ())`). -/
noncomputable def paperPrintedPhysicsPhase {N_I : ℕ}
    (w : Matrix Unit (Fin N_I) ℂ) (u : Matrix (Fin N_I) Unit ℂ) (n : Fin N_I) : ℝ :=
  -Complex.arg ((w * u) () ()) - Complex.arg (w () n) - Complex.arg (u n ())

/-- Globally optimal RIS phase shift `θ_n = -arg(w () n) - arg(u n ())` maximizing
`‖widelyUsedHopFactor w u (diagPhaseMatrix θ)‖ ^ 2`. -/
noncomputable def optimalWidelyUsedPhase {N_I : ℕ}
    (w : Matrix Unit (Fin N_I) ℂ) (u : Matrix (Fin N_I) Unit ℂ) (n : Fin N_I) : ℝ :=
  -Complex.arg (w () n) - Complex.arg (u n ())

theorem optimalPhysicsPhase_def {N_I : ℕ}
    (w : Matrix Unit (Fin N_I) ℂ) (u : Matrix (Fin N_I) Unit ℂ) (n : Fin N_I) :
    optimalPhysicsPhase w u n =
      Real.pi + Complex.arg ((w * u) () ()) - Complex.arg (w () n) - Complex.arg (u n ()) := by
  rfl

theorem paperPrintedPhysicsPhase_def {N_I : ℕ}
    (w : Matrix Unit (Fin N_I) ℂ) (u : Matrix (Fin N_I) Unit ℂ) (n : Fin N_I) :
    paperPrintedPhysicsPhase w u n =
      -Complex.arg ((w * u) () ()) - Complex.arg (w () n) - Complex.arg (u n ()) := by
  rfl

theorem optimalWidelyUsedPhase_def {N_I : ℕ}
    (w : Matrix Unit (Fin N_I) ℂ) (u : Matrix (Fin N_I) Unit ℂ) (n : Fin N_I) :
    optimalWidelyUsedPhase w u n = -Complex.arg (w () n) - Complex.arg (u n ()) := by
  rfl

/-- Closed-form physics-compliant average maximum channel gain scaling law
`Λ ^ 2 * (N_I ^ 2 + √(π * N_I) * N_I + N_I) ^ L`. -/
noncomputable def physicsAvgChannelGain (Λ : ℝ) (L N_I : ℕ) : ℝ :=
  Λ ^ 2 * ((N_I : ℝ) ^ 2 + Real.sqrt (Real.pi * N_I) * N_I + N_I) ^ L

/-- Closed-form widely used average maximum channel gain scaling law
`Λ ^ 2 * (N_I : ℝ) ^ (2 * L)`. -/
def widelyUsedAvgChannelGain (Λ : ℝ) (L N_I : ℕ) : ℝ :=
  Λ ^ 2 * (N_I : ℝ) ^ (2 * L)

/-- Relative difference `(gPhys - gWide) / gWide` between physics-compliant and widely used
average channel gains. -/
noncomputable def relativeGainDiff (gPhys gWide : ℝ) : ℝ :=
  (gPhys - gWide) / gWide

/-- Closed-form theoretical relative channel-gain difference
`((N_I + √(π * N_I) + 1) ^ L - N_I ^ L) / N_I ^ L`. -/
noncomputable def theoreticalRelativeDiff (L N_I : ℕ) : ℝ :=
  (((N_I : ℝ) + Real.sqrt (Real.pi * N_I) + 1) ^ L - (N_I : ℝ) ^ L) / (N_I : ℝ) ^ L

theorem physicsAvgChannelGain_def (Λ : ℝ) (L N_I : ℕ) :
    physicsAvgChannelGain Λ L N_I =
      Λ ^ 2 * ((N_I : ℝ) ^ 2 + Real.sqrt (Real.pi * N_I) * N_I + N_I) ^ L := by
  rfl

theorem widelyUsedAvgChannelGain_def (Λ : ℝ) (L N_I : ℕ) :
    widelyUsedAvgChannelGain Λ L N_I = Λ ^ 2 * (N_I : ℝ) ^ (2 * L) := by
  rfl

theorem relativeGainDiff_def (gPhys gWide : ℝ) :
    relativeGainDiff gPhys gWide = (gPhys - gWide) / gWide := by
  rfl

theorem theoreticalRelativeDiff_def (L N_I : ℕ) :
    theoreticalRelativeDiff L N_I =
      (((N_I : ℝ) + Real.sqrt (Real.pi * N_I) + 1) ^ L - (N_I : ℝ) ^ L) / (N_I : ℝ) ^ L := by
  rfl

end Papers.arxiv_2410_13089
