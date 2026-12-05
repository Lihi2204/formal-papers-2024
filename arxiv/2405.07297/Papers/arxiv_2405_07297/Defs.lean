/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Li, Matteo Nerini, Shanpu Shen,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces in Wideband OFDM
   Communications: Circuit-Based Modeling and Optimization", arXiv:2405.07297 (v1),
   https://arxiv.org/abs/2405.07297v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockToeplitzDFT.Basic
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Block

/-!
# Core Definitions for Circuit-Based Wideband BD-RIS OFDM Modeling and Optimization

This module defines the mathematical objects of Li, Nerini, Shen, and Clerckx
(`arXiv:2405.07297v1`), built on canonical `Mathlib` matrices (`Matrix.circulant`,
`Matrix.blockDiagonal`) and `PaperLib` carriers (`Matrix.dftMatrix`, `Matrix.blockCirculant`).

## Main declarations

- **Wideband SISO-OFDM Signal and Channel Model**:
  `stridePerm`, `zeroPadSeq`, `tapBlockCirculant`, `extractCirculant`, `timeDomainSymbol`,
  `timeDomainReceived`, `freqDomainReceived`, `sisoOfdmFreqChannel`, `subcarrierChannel`,
  `scatteringOfAdmittance`.
- **Circuit-Based Wideband Admittance Models**:
  `groupLaplacian`, `IsGroupConnectedSusceptance`, `IsForestConnectedSusceptance`,
  `groupConnectedComplexity`, `forestConnectedComplexity`, `lumpedAdmittance`,
  `invCapacitance`, `exactSusceptance`, `linearSusceptance`, `widebandGroupComponent`,
  `widebandGroupSusceptanceBlock`, `widebandGroupAdmittance`, `discreteCodebook`,
  `widebandForestComponent`, `widebandForestSusceptanceBlock`, `widebandForestAdmittance`.
- **Optimization and Benchmark Formulations**:
  `admittanceChannelRT`, `admittanceChannelRI`, `admittanceChannelIT`, `admittanceSisoChannel`,
  `averageRate`, `blockSumChannelGain`, `waterFillingPower`, `triIdx`, `duplicationMatrix`,
  `unvec`, `groupContinuousObj`, `squashMap`, `tridiagMap`, `forestContinuousObj`,
  `subVectorCodebook`, `greedyUpdate`, `greedySweep`, `greedyIter`, `freqIndepChannel`.

## Source correspondence

- `FINAL_VERSION.tex` (`arXiv:2405.07297v1`):
  - Section I (`\label{eq:circulant_mtx}`, eq. (1)): `Matrix.dftMatrix`, `Matrix.blockCirculant`.
  - Section II (`\label{sc:System}`, eqs. (2)–(8)) and Appendix
    (eqs. (39)–(46)): `timeDomainSymbol`, `timeDomainReceived`, `tapBlockCirculant`,
    `freqDomainReceived`, `sisoOfdmFreqChannel`, `subcarrierChannel`, `extractCirculant`,
    `stridePerm`, `scatteringOfAdmittance`.
  - Section III (`\label{sc:Modeling}`, eqs. (9)–(19)):
    `groupLaplacian`, `IsGroupConnectedSusceptance`, `IsForestConnectedSusceptance`,
    `groupConnectedComplexity`, `forestConnectedComplexity`, `lumpedAdmittance`,
    `invCapacitance`, `exactSusceptance`, `linearSusceptance`, `widebandGroupAdmittance`,
    `discreteCodebook`, `widebandForestAdmittance`.
  - Sections IV–V (`\label{sc:Optimization_SISO}`, eqs. (20)–(38)): `admittanceChannelRT`,
    `admittanceChannelRI`,
    `admittanceChannelIT`, `admittanceSisoChannel`, `averageRate`, `blockSumChannelGain`,
    `waterFillingPower`, `triIdx`, `duplicationMatrix`, `unvec`, `groupContinuousObj`,
    `squashMap`, `tridiagMap`, `forestContinuousObj`, `subVectorCodebook`, `greedyUpdate`,
    `greedySweep`, `greedyIter`, `freqIndepChannel`.

## Formalization Notes

See `README.md#formalization-notes` regarding the open-interval range `(Bmin, Bmax)` of
`squashMap` versus the closed-box constraint `[Bmin, Bmax]`.
-/

public section

open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2405_07297

/-! ### Block-Circulant Channels, Stride Permutation, and OFDM Signal Model -/

/-- The `(N · M) × (M · N)` stride permutation matrix mapping `(Fin N × Fin M)` indices to
`(Fin M × Fin N)` indices by swapping the outer subcarrier/time index and inner port index. -/
def stridePerm (N M : ℕ) : Matrix (Fin N × Fin M) (Fin M × Fin N) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

theorem stridePerm_def (N M : ℕ) :
    stridePerm N M = Matrix.of fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by rfl

@[simp]
theorem stridePerm_apply (N M : ℕ) (p : Fin N × Fin M) (q : Fin M × Fin N) :
    stridePerm N M p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by rfl

/-- Zero-pad a `D`-tap finite-duration impulse response sequence to length `N`. -/
def zeroPadSeq {D : ℕ} (N : ℕ) {R : Type*} [Zero R] (h : Fin D → R) : Fin N → R :=
  fun k : Fin N ↦ if hk : (k : ℕ) < D then h ⟨k, hk⟩ else 0

theorem zeroPadSeq_def {D : ℕ} (N : ℕ) {R : Type*} [Zero R] (h : Fin D → R) :
    zeroPadSeq N h = fun k : Fin N ↦ if hk : (k : ℕ) < D then h ⟨k, hk⟩ else 0 := by rfl

@[simp]
theorem zeroPadSeq_apply_of_lt {D N : ℕ} {R : Type*} [Zero R] (h : Fin D → R)
    {k : Fin N} (hk : (k : ℕ) < D) :
    zeroPadSeq N h k = h ⟨k, hk⟩ := by
  rw [zeroPadSeq_def]; dsimp only; split_ifs; rfl

@[simp]
theorem zeroPadSeq_apply_of_ge {D N : ℕ} {R : Type*} [Zero R] (h : Fin D → R)
    {k : Fin N} (hk : D ≤ (k : ℕ)) :
    zeroPadSeq N h k = 0 := by
  rw [zeroPadSeq_def]; dsimp only; split_ifs with hlt
  · exfalso; omega
  · rfl

/-- Construct an `N`-block-circulant matrix from a `D`-tap matrix impulse response by zero-padding
to length `N` and applying `Matrix.blockCirculant`. -/
def tapBlockCirculant {D : ℕ} (N : ℕ) {α β R : Type*} [Zero R]
    (h : Fin D → Matrix α β R) : Matrix (Fin N × α) (Fin N × β) R :=
  Matrix.blockCirculant (zeroPadSeq N h)

theorem tapBlockCirculant_def {D : ℕ} (N : ℕ) {α β R : Type*} [Zero R]
    (h : Fin D → Matrix α β R) :
    tapBlockCirculant N h = Matrix.blockCirculant (zeroPadSeq N h) := by rfl

@[simp]
theorem tapBlockCirculant_apply {D : ℕ} (N : ℕ) {α β R : Type*} [Zero R]
    (h : Fin D → Matrix α β R) (p q : Fin N) (a : α) (b : β) :
    tapBlockCirculant N h (p, a) (q, b) = zeroPadSeq N h (p - q) a b := by
  rw [tapBlockCirculant_def, Matrix.blockCirculant_apply]

/-- Extract the `(i, j)` scalar `N × N` matrix from an `(N × α) × (N × β)` block matrix by fixing
inner indices `(i, j)` and varying the `Fin N` indices. -/
def extractCirculant {N : ℕ} {α β R : Type*} (A : Matrix (Fin N × α) (Fin N × β) R)
    (i : α) (j : β) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun p q : Fin N ↦ A (p, i) (q, j)

theorem extractCirculant_def {N : ℕ} {α β R : Type*} (A : Matrix (Fin N × α) (Fin N × β) R)
    (i : α) (j : β) :
    extractCirculant A i j = Matrix.of fun p q : Fin N ↦ A (p, i) (q, j) := by rfl

@[simp]
theorem extractCirculant_apply {N : ℕ} {α β R : Type*} (A : Matrix (Fin N × α) (Fin N × β) R)
    (i : α) (j : β) (p q : Fin N) :
    extractCirculant A i j p q = A (p, i) (q, j) := by rfl

/-- Discrete-time transmit signal `(Matrix.dftMatrix N)ᴴ *ᵥ s` obtained by applying the inverse
normalized DFT to the frequency-domain symbol vector `s : Fin N → ℂ`. -/
noncomputable def timeDomainSymbol {N : ℕ} (s : Fin N → ℂ) : Fin N → ℂ :=
  (Matrix.dftMatrix N)ᴴ *ᵥ s

theorem timeDomainSymbol_def {N : ℕ} (s : Fin N → ℂ) :
    timeDomainSymbol s = (Matrix.dftMatrix N)ᴴ *ᵥ s := by rfl

/-- Discrete-time baseband received signal
`(HbarRT + HbarRI * Thetabar * HbarIT) *ᵥ sbar + zbar` after cyclic-prefix removal. -/
def timeDomainReceived {N M : ℕ}
    (HbarRT : Matrix (Fin N × Unit) (Fin N × Unit) ℂ)
    (HbarRI : Matrix (Fin N × Unit) (Fin N × Fin M) ℂ)
    (Thetabar : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (HbarIT : Matrix (Fin N × Fin M) (Fin N × Unit) ℂ)
    (sbar zbar : Fin N × Unit → ℂ) : Fin N × Unit → ℂ :=
  (HbarRT + HbarRI * Thetabar * HbarIT) *ᵥ sbar + zbar

theorem timeDomainReceived_def {N M : ℕ}
    (HbarRT : Matrix (Fin N × Unit) (Fin N × Unit) ℂ)
    (HbarRI : Matrix (Fin N × Unit) (Fin N × Fin M) ℂ)
    (Thetabar : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (HbarIT : Matrix (Fin N × Fin M) (Fin N × Unit) ℂ)
    (sbar zbar : Fin N × Unit → ℂ) :
    timeDomainReceived HbarRT HbarRI Thetabar HbarIT sbar zbar =
      (HbarRT + HbarRI * Thetabar * HbarIT) *ᵥ sbar + zbar := by rfl

/-- Frequency-domain received vector `Matrix.dftMatrix N *ᵥ (fun p ↦ ybar (p, ()))` obtained by
applying the normalized `N`-point DFT to a single-antenna time-domain vector `ybar`. -/
noncomputable def freqDomainReceived {N : ℕ} (ybar : Fin N × Unit → ℂ) : Fin N → ℂ :=
  Matrix.dftMatrix N *ᵥ fun p : Fin N ↦ ybar (p, ())

theorem freqDomainReceived_def {N : ℕ} (ybar : Fin N × Unit → ℂ) :
    freqDomainReceived ybar = Matrix.dftMatrix N *ᵥ fun p : Fin N ↦ ybar (p, ()) := by rfl

/-- Frequency-domain BD-RIS-aided SISO-OFDM channel matrix
`Matrix.dftMatrix N * Htime * (Matrix.dftMatrix N)ᴴ`, where `Htime` is the `N × N` composite
time-domain channel `HbarRT + HbarRI * Thetabar * HbarIT`. -/
noncomputable def sisoOfdmFreqChannel {N M : ℕ}
    (HbarRT : Matrix (Fin N × Unit) (Fin N × Unit) ℂ)
    (HbarRI : Matrix (Fin N × Unit) (Fin N × Fin M) ℂ)
    (Thetabar : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (HbarIT : Matrix (Fin N × Fin M) (Fin N × Unit) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.dftMatrix N * extractCirculant (HbarRT + HbarRI * Thetabar * HbarIT) () () *
    (Matrix.dftMatrix N)ᴴ

theorem sisoOfdmFreqChannel_def {N M : ℕ}
    (HbarRT : Matrix (Fin N × Unit) (Fin N × Unit) ℂ)
    (HbarRI : Matrix (Fin N × Unit) (Fin N × Fin M) ℂ)
    (Thetabar : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (HbarIT : Matrix (Fin N × Fin M) (Fin N × Unit) ℂ) :
    sisoOfdmFreqChannel HbarRT HbarRI Thetabar HbarIT =
      Matrix.dftMatrix N * extractCirculant (HbarRT + HbarRI * Thetabar * HbarIT) () () *
        (Matrix.dftMatrix N)ᴴ := by rfl

/-- Effective narrowband scalar SISO channel `hRT + hRI ⬝ᵥ (Theta *ᵥ hIT)` at a single OFDM
subcarrier. -/
def subcarrierChannel {M : ℕ} (hRT : ℂ) (hRI : Fin M → ℂ)
    (Theta : Matrix (Fin M) (Fin M) ℂ) (hIT : Fin M → ℂ) : ℂ :=
  hRT + dotProduct hRI (Theta *ᵥ hIT)

theorem subcarrierChannel_def {M : ℕ} (hRT : ℂ) (hRI : Fin M → ℂ)
    (Theta : Matrix (Fin M) (Fin M) ℂ) (hIT : Fin M → ℂ) :
    subcarrierChannel hRT hRI Theta hIT = hRT + dotProduct hRI (Theta *ᵥ hIT) := by rfl

/-- Multi-port scattering matrix `(Y0 • 1 + Y)⁻¹ * (Y0 • 1 - Y)` associated with admittance matrix
`Y` and reference characteristic admittance `Y0`. -/
noncomputable def scatteringOfAdmittance {n : Type*} [Fintype n] [DecidableEq n] (Y0 : ℂ)
    (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  (Y0 • (1 : Matrix n n ℂ) + Y)⁻¹ * (Y0 • (1 : Matrix n n ℂ) - Y)

theorem scatteringOfAdmittance_def {n : Type*} [Fintype n] [DecidableEq n]
    (Y0 : ℂ) (Y : Matrix n n ℂ) :
    scatteringOfAdmittance Y0 Y =
      (Y0 • (1 : Matrix n n ℂ) + Y)⁻¹ * (Y0 • (1 : Matrix n n ℂ) - Y) := by rfl

/-! ### Circuit-Based Wideband Modeling of BD-RIS -/

/-- Linear nodal mapping converting a component admittance/susceptance matrix `Bbar` into the nodal
block matrix with diagonal row sums `∑ k, Bbar m k` and negated off-diagonal entries `-Bbar m m'`.
-/
def groupLaplacian {Mbar : ℕ} {R : Type*} [AddCommGroup R]
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) R) : Matrix (Fin Mbar) (Fin Mbar) R :=
  Matrix.of fun m m' : Fin Mbar ↦ if m = m' then ∑ k : Fin Mbar, Bbar m k else -Bbar m m'

theorem groupLaplacian_def {Mbar : ℕ} {R : Type*} [AddCommGroup R]
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) R) :
    groupLaplacian Bbar =
      Matrix.of fun m m' : Fin Mbar ↦ if m = m' then ∑ k : Fin Mbar, Bbar m k else -Bbar m m' := by
  rfl

@[simp]
theorem groupLaplacian_apply {Mbar : ℕ} {R : Type*} [AddCommGroup R]
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) R) (m m' : Fin Mbar) :
    groupLaplacian Bbar m m' = if m = m' then ∑ k : Fin Mbar, Bbar m k else -Bbar m m' := by rfl

/-- Predicate that a group-level susceptance component matrix `Bbar` is symmetric with all entries
in the tunable interval `[Bmin, Bmax]`. -/
def IsGroupConnectedSusceptance {Mbar : ℕ} (Bmin Bmax : ℝ)
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ) : Prop :=
  Bbar.IsSymm ∧ ∀ m m' : Fin Mbar, Bbar m m' ∈ Set.Icc Bmin Bmax

theorem isGroupConnectedSusceptance_def {Mbar : ℕ} (Bmin Bmax : ℝ)
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    IsGroupConnectedSusceptance Bmin Bmax Bbar =
      (Bbar.IsSymm ∧ ∀ m m' : Fin Mbar, Bbar m m' ∈ Set.Icc Bmin Bmax) := by rfl

@[simp]
theorem isGroupConnectedSusceptance_iff {Mbar : ℕ} (Bmin Bmax : ℝ)
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    IsGroupConnectedSusceptance Bmin Bmax Bbar ↔
      Bbar.IsSymm ∧ ∀ m m' : Fin Mbar, Bbar m m' ∈ Set.Icc Bmin Bmax := by rfl

/-- Predicate that a group-level susceptance component matrix `Bbar` satisfies the tridiagonal
forest-connected architecture: symmetric, zero whenever `|(m.1 : ℤ) - (m'.1 : ℤ)| > 1`, and in
`[Bmin, Bmax]` on diagonal and adjacent entries `|(m.1 : ℤ) - (m'.1 : ℤ)| ≤ 1`. -/
def IsForestConnectedSusceptance {Mbar : ℕ} (Bmin Bmax : ℝ)
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ) : Prop :=
  Bbar.IsSymm ∧
    (∀ m m' : Fin Mbar, 1 < Int.natAbs ((m.1 : ℤ) - (m'.1 : ℤ)) → Bbar m m' = 0) ∧
    (∀ m m' : Fin Mbar, Int.natAbs ((m.1 : ℤ) - (m'.1 : ℤ)) ≤ 1 →
      Bbar m m' ∈ Set.Icc Bmin Bmax)

theorem isForestConnectedSusceptance_def {Mbar : ℕ} (Bmin Bmax : ℝ)
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    IsForestConnectedSusceptance Bmin Bmax Bbar =
      (Bbar.IsSymm ∧
        (∀ m m' : Fin Mbar, 1 < Int.natAbs ((m.1 : ℤ) - (m'.1 : ℤ)) → Bbar m m' = 0) ∧
        (∀ m m' : Fin Mbar, Int.natAbs ((m.1 : ℤ) - (m'.1 : ℤ)) ≤ 1 →
          Bbar m m' ∈ Set.Icc Bmin Bmax)) := by rfl

@[simp]
theorem isForestConnectedSusceptance_iff {Mbar : ℕ} (Bmin Bmax : ℝ)
    (Bbar : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    IsForestConnectedSusceptance Bmin Bmax Bbar ↔
      Bbar.IsSymm ∧
        (∀ m m' : Fin Mbar, 1 < Int.natAbs ((m.1 : ℤ) - (m'.1 : ℤ)) → Bbar m m' = 0) ∧
        (∀ m m' : Fin Mbar, Int.natAbs ((m.1 : ℤ) - (m'.1 : ℤ)) ≤ 1 →
          Bbar m m' ∈ Set.Icc Bmin Bmax) := by rfl

/-- Circuit complexity (number of tunable admittance components) `(Mbar * (Mbar + 1) / 2) * G`
of a `G`-group group-connected BD-RIS of group size `Mbar`. -/
def groupConnectedComplexity (G Mbar : ℕ) : ℕ :=
  Mbar * (Mbar + 1) / 2 * G

theorem groupConnectedComplexity_def (G Mbar : ℕ) :
    groupConnectedComplexity G Mbar = Mbar * (Mbar + 1) / 2 * G := by rfl

/-- Circuit complexity `(2 * Mbar - 1) * G` of a `G`-group tridiagonal forest-connected BD-RIS
of positive group size `Mbar`. -/
def forestConnectedComplexity (G Mbar : ℕ) : ℕ :=
  (2 * Mbar - 1) * G

theorem forestConnectedComplexity_def (G Mbar : ℕ) :
    forestConnectedComplexity G Mbar = (2 * Mbar - 1) * G := by rfl

/-- Lossless lumped LC-varactor branch admittance
`(I * omega * L1)⁻¹ + (I * omega * L2 + (I * omega * C)⁻¹)⁻¹` at angular frequency `omega` and
tunable capacitance `C`. -/
noncomputable def lumpedAdmittance (L1 L2 omega C : ℝ) : ℂ :=
  1 / (Complex.I * (omega : ℂ) * (L1 : ℂ)) +
    1 / (Complex.I * (omega : ℂ) * (L2 : ℂ) + 1 / (Complex.I * (omega : ℂ) * (C : ℂ)))

theorem lumpedAdmittance_def (L1 L2 omega C : ℝ) :
    lumpedAdmittance L1 L2 omega C =
      1 / (Complex.I * (omega : ℂ) * (L1 : ℂ)) +
        1 / (Complex.I * (omega : ℂ) * (L2 : ℂ) +
          1 / (Complex.I * (omega : ℂ) * (C : ℂ))) := by rfl

/-- Tunable capacitance `(omegac ^ 2 * L2 + omegac / (Bc + 1 / (omegac * L1)))⁻¹` realizing
center-frequency susceptance `Bc` at angular frequency `omegac`. -/
noncomputable def invCapacitance (L1 L2 omegac Bc : ℝ) : ℝ :=
  (omegac ^ 2 * L2 + omegac / (Bc + 1 / (omegac * L1)))⁻¹

theorem invCapacitance_def (L1 L2 omegac Bc : ℝ) :
    invCapacitance L1 L2 omegac Bc =
      (omegac ^ 2 * L2 + omegac / (Bc + 1 / (omegac * L1)))⁻¹ := by rfl

/-- Exact frequency-dependent susceptance `B(Bc, omega)` of the lumped LC-varactor circuit
parameterized by its center-frequency susceptance `Bc` at `omegac`. -/
noncomputable def exactSusceptance (L1 L2 omegac Bc omega : ℝ) : ℝ :=
  (((omega ^ 2 - omegac ^ 2) * L2 + omega ^ 2 * L1) * (Bc + 1 / (omegac * L1)) - omegac) /
    (omega * L1 * (omegac - (omega ^ 2 - omegac ^ 2) * L2 * (Bc + 1 / (omegac * L1))))

theorem exactSusceptance_def (L1 L2 omegac Bc omega : ℝ) :
    exactSusceptance L1 L2 omegac Bc omega =
      (((omega ^ 2 - omegac ^ 2) * L2 + omega ^ 2 * L1) * (Bc + 1 / (omegac * L1)) - omegac) /
        (omega * L1 * (omegac - (omega ^ 2 - omegac ^ 2) * L2 *
          (Bc + 1 / (omegac * L1)))) := by rfl

/-- Linearized wideband susceptance model `(alpha1 * omega + beta1) * Bc + (alpha2 * omega + beta2)`
expressing susceptance at angular frequency `omega` as an affine function of `Bc` and `omega`. -/
def linearSusceptance (alpha1 beta1 alpha2 beta2 Bc omega : ℝ) : ℝ :=
  (alpha1 * omega + beta1) * Bc + (alpha2 * omega + beta2)

theorem linearSusceptance_def (alpha1 beta1 alpha2 beta2 Bc omega : ℝ) :
    linearSusceptance alpha1 beta1 alpha2 beta2 Bc omega =
      (alpha1 * omega + beta1) * Bc + (alpha2 * omega + beta2) := by rfl

@[simp]
theorem linearSusceptance_apply (alpha1 beta1 alpha2 beta2 Bc omega : ℝ) :
    linearSusceptance alpha1 beta1 alpha2 beta2 Bc omega =
      (alpha1 * omega + beta1) * Bc + (alpha2 * omega + beta2) := by rfl

/-- Group-connected component susceptance matrix at angular frequency `omega`, obtained entrywise
by applying `linearSusceptance` to a center-frequency component matrix `Bc`. -/
def widebandGroupComponent {Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ) : Matrix (Fin Mbar) (Fin Mbar) ℝ :=
  Matrix.of fun m m' ↦ linearSusceptance alpha1 beta1 alpha2 beta2 (Bc m m') omega

theorem widebandGroupComponent_def {Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    widebandGroupComponent alpha1 beta1 alpha2 beta2 omega Bc =
      Matrix.of fun m m' ↦ linearSusceptance alpha1 beta1 alpha2 beta2 (Bc m m') omega := by rfl

@[simp]
theorem widebandGroupComponent_apply {Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ) (m m' : Fin Mbar) :
    widebandGroupComponent alpha1 beta1 alpha2 beta2 omega Bc m m' =
      (alpha1 * omega + beta1) * Bc m m' + (alpha2 * omega + beta2) := by rfl

/-- Nodal susceptance block `groupLaplacian (widebandGroupComponent ...)` of one group of a
group-connected wideband BD-RIS at angular frequency `omega`. -/
def widebandGroupSusceptanceBlock {Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ) : Matrix (Fin Mbar) (Fin Mbar) ℝ :=
  groupLaplacian (widebandGroupComponent alpha1 beta1 alpha2 beta2 omega Bc)

theorem widebandGroupSusceptanceBlock_def {Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    widebandGroupSusceptanceBlock alpha1 beta1 alpha2 beta2 omega Bc =
      groupLaplacian (widebandGroupComponent alpha1 beta1 alpha2 beta2 omega Bc) := by rfl

/-- Full `G`-group block-diagonal purely imaginary admittance matrix of a group-connected wideband
BD-RIS at angular frequency `omega`. -/
def widebandGroupAdmittance {G Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    Matrix (Fin Mbar × Fin G) (Fin Mbar × Fin G) ℂ :=
  Matrix.blockDiagonal fun g ↦
    Complex.I • (widebandGroupSusceptanceBlock alpha1 beta1 alpha2 beta2 omega (Bc g)).map
      Complex.ofReal

theorem widebandGroupAdmittance_def {G Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    widebandGroupAdmittance alpha1 beta1 alpha2 beta2 omega Bc =
      Matrix.blockDiagonal fun g ↦
        Complex.I • (widebandGroupSusceptanceBlock alpha1 beta1 alpha2 beta2 omega (Bc g)).map
          Complex.ofReal := by rfl

/-- Discrete `b`-bit uniform susceptance codebook on `[Bmin, Bmax]` with `2 ^ b` quantization
levels `Bmin + (Bmax - Bmin) / (2 ^ b - 1) * x` for `x ∈ {0, ..., 2 ^ b - 1}`. -/
noncomputable def discreteCodebook (Bmin Bmax : ℝ) (b : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ b)).image fun x : ℕ ↦
    Bmin + (Bmax - Bmin) / ((2 ^ b : ℝ) - 1) * (x : ℝ)

theorem discreteCodebook_def (Bmin Bmax : ℝ) (b : ℕ) :
    discreteCodebook Bmin Bmax b =
      (Finset.range (2 ^ b)).image fun x : ℕ ↦
        Bmin + (Bmax - Bmin) / ((2 ^ b : ℝ) - 1) * (x : ℝ) := by rfl

/-- Forest-connected component susceptance matrix at angular frequency `omega`, applying
`linearSusceptance` on diagonal/adjacent pairs `|(m.1 : ℤ) - (m'.1 : ℤ)| ≤ 1` and setting `0` on
disconnected pairs `|(m.1 : ℤ) - (m'.1 : ℤ)| > 1`. -/
def widebandForestComponent {Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ) : Matrix (Fin Mbar) (Fin Mbar) ℝ :=
  Matrix.of fun m m' ↦
    if 1 < Int.natAbs ((m.1 : ℤ) - (m'.1 : ℤ)) then 0
    else linearSusceptance alpha1 beta1 alpha2 beta2 (Bc m m') omega

theorem widebandForestComponent_def {Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    widebandForestComponent alpha1 beta1 alpha2 beta2 omega Bc =
      Matrix.of fun m m' ↦
        if 1 < Int.natAbs ((m.1 : ℤ) - (m'.1 : ℤ)) then 0
        else linearSusceptance alpha1 beta1 alpha2 beta2 (Bc m m') omega := by rfl

@[simp]
theorem widebandForestComponent_apply {Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ) (m m' : Fin Mbar) :
    widebandForestComponent alpha1 beta1 alpha2 beta2 omega Bc m m' =
      if 1 < Int.natAbs ((m.1 : ℤ) - (m'.1 : ℤ)) then 0
      else (alpha1 * omega + beta1) * Bc m m' + (alpha2 * omega + beta2) := by rfl

/-- Nodal susceptance block `groupLaplacian (widebandForestComponent ...)` of one group of a
forest-connected wideband BD-RIS at angular frequency `omega`. -/
def widebandForestSusceptanceBlock {Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ) : Matrix (Fin Mbar) (Fin Mbar) ℝ :=
  groupLaplacian (widebandForestComponent alpha1 beta1 alpha2 beta2 omega Bc)

theorem widebandForestSusceptanceBlock_def {Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    widebandForestSusceptanceBlock alpha1 beta1 alpha2 beta2 omega Bc =
      groupLaplacian (widebandForestComponent alpha1 beta1 alpha2 beta2 omega Bc) := by rfl

/-- Full `G`-group block-diagonal purely imaginary admittance matrix of a forest-connected wideband
BD-RIS at angular frequency `omega`. -/
def widebandForestAdmittance {G Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    Matrix (Fin Mbar × Fin G) (Fin Mbar × Fin G) ℂ :=
  Matrix.blockDiagonal fun g ↦
    Complex.I • (widebandForestSusceptanceBlock alpha1 beta1 alpha2 beta2 omega (Bc g)).map
      Complex.ofReal

theorem widebandForestAdmittance_def {G Mbar : ℕ} (alpha1 beta1 alpha2 beta2 omega : ℝ)
    (Bc : Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    widebandForestAdmittance alpha1 beta1 alpha2 beta2 omega Bc =
      Matrix.blockDiagonal fun g ↦
        Complex.I • (widebandForestSusceptanceBlock alpha1 beta1 alpha2 beta2 omega (Bc g)).map
          Complex.ofReal := by rfl

/-! ### Admittance-Parameter Channel, Rate Objective, and Optimization Transformations -/

/-- Admittance-parameter direct transmitter-to-receiver channel
`-2 * Y0 * (hRT - hRI ⬝ᵥ hIT)` associated with scattering-parameter channels `(hRT, hRI, hIT)`. -/
def admittanceChannelRT {n : Type*} [Fintype n] (Y0 : ℂ) (hRT : ℂ) (hRI hIT : n → ℂ) : ℂ :=
  -2 * Y0 * (hRT - dotProduct hRI hIT)

theorem admittanceChannelRT_def {n : Type*} [Fintype n] (Y0 : ℂ) (hRT : ℂ) (hRI hIT : n → ℂ) :
    admittanceChannelRT Y0 hRT hRI hIT = -2 * Y0 * (hRT - dotProduct hRI hIT) := by rfl

/-- Admittance-parameter RIS-to-receiver channel `-2 * Y0 * hRI i`. -/
def admittanceChannelRI {n : Type*} (Y0 : ℂ) (hRI : n → ℂ) : n → ℂ :=
  fun i ↦ -2 * Y0 * hRI i

theorem admittanceChannelRI_def {n : Type*} (Y0 : ℂ) (hRI : n → ℂ) :
    admittanceChannelRI Y0 hRI = fun i ↦ -2 * Y0 * hRI i := by rfl

@[simp]
theorem admittanceChannelRI_apply {n : Type*} (Y0 : ℂ) (hRI : n → ℂ) (i : n) :
    admittanceChannelRI Y0 hRI i = -2 * Y0 * hRI i := by rfl

/-- Admittance-parameter transmitter-to-RIS channel `-2 * Y0 * hIT j`. -/
def admittanceChannelIT {n : Type*} (Y0 : ℂ) (hIT : n → ℂ) : n → ℂ :=
  fun j ↦ -2 * Y0 * hIT j

theorem admittanceChannelIT_def {n : Type*} (Y0 : ℂ) (hIT : n → ℂ) :
    admittanceChannelIT Y0 hIT = fun j ↦ -2 * Y0 * hIT j := by rfl

@[simp]
theorem admittanceChannelIT_apply {n : Type*} (Y0 : ℂ) (hIT : n → ℂ) (j : n) :
    admittanceChannelIT Y0 hIT j = -2 * Y0 * hIT j := by rfl

/-- Effective narrowband SISO channel `(2 * Y0)⁻¹ * (-yRT + yRI ⬝ᵥ ((Y + Y0 • 1)⁻¹ *ᵥ yIT))`
expressed in the multi-port admittance-parameter representation. -/
noncomputable def admittanceSisoChannel {n : Type*} [Fintype n] [DecidableEq n]
    (Y0 : ℂ) (yRT : ℂ) (yRI : n → ℂ) (Y : Matrix n n ℂ) (yIT : n → ℂ) : ℂ :=
  (2 * Y0)⁻¹ * (-yRT + dotProduct yRI ((Y + Y0 • (1 : Matrix n n ℂ))⁻¹ *ᵥ yIT))

theorem admittanceSisoChannel_def {n : Type*} [Fintype n] [DecidableEq n]
    (Y0 : ℂ) (yRT : ℂ) (yRI : n → ℂ) (Y : Matrix n n ℂ) (yIT : n → ℂ) :
    admittanceSisoChannel Y0 yRT yRI Y yIT =
      (2 * Y0)⁻¹ * (-yRT + dotProduct yRI ((Y + Y0 • (1 : Matrix n n ℂ))⁻¹ *ᵥ yIT)) := by rfl

/-- Average achievable rate `(N : ℝ)⁻¹ * ∑ n, log₂(1 + p n * ‖h n‖ ^ 2 / sigmaSq)` across `N`
OFDM subcarriers under noise variance `sigmaSq` and power allocation `p`. -/
noncomputable def averageRate {N : ℕ} (sigmaSq : ℝ) (p : Fin N → ℝ) (h : Fin N → ℂ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, Real.logb 2 (1 + p n * ‖h n‖ ^ 2 / sigmaSq)

theorem averageRate_def {N : ℕ} (sigmaSq : ℝ) (p : Fin N → ℝ) (h : Fin N → ℂ) :
    averageRate sigmaSq p h =
      (N : ℝ)⁻¹ * ∑ n : Fin N, Real.logb 2 (1 + p n * ‖h n‖ ^ 2 / sigmaSq) := by rfl

/-- Block-decomposed sum channel gain across `N` subcarriers and `G` BD-RIS groups:
`∑ n, ‖-yRT n + ∑ g, yRI n g ⬝ᵥ ((I • B n g + Y0 • 1)⁻¹ *ᵥ yIT n g)‖ ^ 2`. -/
noncomputable def blockSumChannelGain {N G Mbar : ℕ} (Y0 : ℂ)
    (yRT : Fin N → ℂ)
    (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    (B : Fin N → Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) : ℝ :=
  ∑ n : Fin N,
    ‖-yRT n + ∑ g : Fin G,
      dotProduct (yRI n g)
        (((Complex.I • (B n g).map Complex.ofReal +
          Y0 • (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ))⁻¹) *ᵥ (yIT n g))‖ ^ 2

theorem blockSumChannelGain_def {N G Mbar : ℕ} (Y0 : ℂ)
    (yRT : Fin N → ℂ)
    (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    (B : Fin N → Fin G → Matrix (Fin Mbar) (Fin Mbar) ℝ) :
    blockSumChannelGain Y0 yRT yRI yIT B =
      ∑ n : Fin N,
        ‖-yRT n + ∑ g : Fin G,
          dotProduct (yRI n g)
            (((Complex.I • (B n g).map Complex.ofReal +
              Y0 • (1 : Matrix (Fin Mbar) (Fin Mbar) ℂ))⁻¹) *ᵥ (yIT n g))‖ ^ 2 := by rfl

/-- Water-filling power allocation `max 0 (mu - sigmaSq / ‖h‖ ^ 2)` on active subcarriers `h ≠ 0`
(and `0` when `h = 0`) at water level `mu` and noise variance `sigmaSq`. -/
noncomputable def waterFillingPower (sigmaSq mu : ℝ) (h : ℂ) : ℝ :=
  if h = 0 then 0 else max 0 (mu - sigmaSq / ‖h‖ ^ 2)

theorem waterFillingPower_def (sigmaSq mu : ℝ) (h : ℂ) :
    waterFillingPower sigmaSq mu h =
      if h = 0 then 0 else max 0 (mu - sigmaSq / ‖h‖ ^ 2) := by rfl

private lemma triIdx_lt {Mbar : ℕ} (i i' : Fin Mbar) :
    max (i : ℕ) (i' : ℕ) * (max (i : ℕ) (i' : ℕ) + 1) / 2 + min (i : ℕ) (i' : ℕ) <
      Mbar * (Mbar + 1) / 2 := by
  set m := max (i : ℕ) (i' : ℕ)
  have hm : m < Mbar := max_lt i.isLt i'.isLt
  have hmin : min (i : ℕ) (i' : ℕ) ≤ m := min_le_max
  have h1 : m * (m + 1) + 2 * (m + 1) = (m + 1) * (m + 2) := by ring
  have h2 : (m + 1) * (m + 2) ≤ Mbar * (Mbar + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Symmetric lower-triangular packed index
`max i i' * (max i i' + 1) / 2 + min i i'` mapping `(i, i') : Fin Mbar × Fin Mbar` into
`Fin (Mbar * (Mbar + 1) / 2)`. -/
def triIdx {Mbar : ℕ} (i i' : Fin Mbar) : Fin (Mbar * (Mbar + 1) / 2) :=
  ⟨max (i : ℕ) (i' : ℕ) * (max (i : ℕ) (i' : ℕ) + 1) / 2 + min (i : ℕ) (i' : ℕ),
    triIdx_lt i i'⟩

theorem triIdx_def {Mbar : ℕ} (i i' : Fin Mbar) :
    (triIdx i i' : ℕ) =
      max (i : ℕ) (i' : ℕ) * (max (i : ℕ) (i' : ℕ) + 1) / 2 + min (i : ℕ) (i' : ℕ) := by rfl

/-- Binary duplication matrix mapping packed lower-triangular coordinates in
`Fin (Mbar * (Mbar + 1) / 2)` to vectorized symmetric `Mbar × Mbar` matrix coordinates. -/
def duplicationMatrix (Mbar : ℕ) {R : Type*} [Zero R] [One R] :
    Matrix (Fin Mbar × Fin Mbar) (Fin (Mbar * (Mbar + 1) / 2)) R :=
  Matrix.of fun p l ↦ if triIdx p.1 p.2 = l then 1 else 0

theorem duplicationMatrix_def (Mbar : ℕ) {R : Type*} [Zero R] [One R] :
    duplicationMatrix (R := R) Mbar =
      Matrix.of fun p l ↦ if triIdx p.1 p.2 = l then 1 else 0 := by rfl

@[simp]
theorem duplicationMatrix_apply (Mbar : ℕ) {R : Type*} [Zero R] [One R]
    (i i' : Fin Mbar) (l : Fin (Mbar * (Mbar + 1) / 2)) :
    duplicationMatrix (R := R) Mbar (i, i') l = if triIdx i i' = l then 1 else 0 := by rfl

/-- Reverse vectorization reshaping `(α × β → R)` into `Matrix α β R`. -/
def unvec {α β R : Type*} (v : α × β → R) : Matrix α β R :=
  Matrix.of fun i j ↦ v (i, j)

theorem unvec_def {α β R : Type*} (v : α × β → R) :
    unvec v = Matrix.of fun i j ↦ v (i, j) := by rfl

@[simp]
theorem unvec_apply {α β R : Type*} (v : α × β → R) (i : α) (j : β) :
    unvec v i j = v (i, j) := by rfl

/-- Reduced sum-channel-gain objective `F(bc)` for group-connected wideband BD-RIS as a function of
packed lower-triangular center-frequency susceptance vectors
`bc : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ`. -/
noncomputable def groupContinuousObj {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin N → ℝ) (Y0 : ℂ)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    (bc : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ) : ℝ :=
  blockSumChannelGain Y0 yRT yRI yIT fun n g ↦
    groupLaplacian (unvec (duplicationMatrix (R := ℝ) Mbar *ᵥ
      fun l ↦ linearSusceptance alpha1 beta1 alpha2 beta2 (bc g l) (omega n)))

theorem groupContinuousObj_def {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin N → ℝ) (Y0 : ℂ)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    (bc : Fin G → Fin (Mbar * (Mbar + 1) / 2) → ℝ) :
    groupContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT bc =
      blockSumChannelGain Y0 yRT yRI yIT fun n g ↦
        groupLaplacian (unvec (duplicationMatrix (R := ℝ) Mbar *ᵥ
          fun l ↦ linearSusceptance alpha1 beta1 alpha2 beta2 (bc g l) (omega n))) := by rfl

/-- Smooth strictly increasing sigmoidal map
`x / sqrt(x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2 + 1) + (Bmax + Bmin) / 2` mapping `ℝ` onto the open
interval `(Bmin, Bmax)` when `Bmin < Bmax`. -/
noncomputable def squashMap (Bmin Bmax x : ℝ) : ℝ :=
  let Bminus := (Bmax - Bmin) / 2
  let Bplus := (Bmax + Bmin) / 2
  x / Real.sqrt (x ^ 2 * Bminus⁻¹ ^ 2 + 1) + Bplus

theorem squashMap_def (Bmin Bmax x : ℝ) :
    squashMap Bmin Bmax x =
      x / Real.sqrt (x ^ 2 * ((Bmax - Bmin) / 2)⁻¹ ^ 2 + 1) + (Bmax + Bmin) / 2 := by rfl

/-- Linear tridiagonal packing map reconstructing a symmetric tridiagonal `Mbar × Mbar` matrix from
its `Mbar` diagonal entries and `Mbar - 1` super/sub-diagonal entries. -/
def tridiagMap (Mbar : ℕ) {R : Type*} [Zero R] (b : Fin (2 * Mbar - 1) → R) :
    Matrix (Fin Mbar) (Fin Mbar) R :=
  Matrix.of fun m m' : Fin Mbar ↦
    if _h0 : (m : ℕ) = (m' : ℕ) then
      b ⟨(m : ℕ), by have := m.isLt; omega⟩
    else if h1 : (m' : ℕ) = (m : ℕ) + 1 then
      b ⟨Mbar + (m : ℕ), by have := m'.isLt; omega⟩
    else if h2 : (m : ℕ) = (m' : ℕ) + 1 then
      b ⟨Mbar + (m' : ℕ), by have := m.isLt; omega⟩
    else 0

theorem tridiagMap_def (Mbar : ℕ) {R : Type*} [Zero R] (b : Fin (2 * Mbar - 1) → R) :
    tridiagMap Mbar b = Matrix.of fun m m' : Fin Mbar ↦
      if _h0 : (m : ℕ) = (m' : ℕ) then
        b ⟨(m : ℕ), by have := m.isLt; omega⟩
      else if h1 : (m' : ℕ) = (m : ℕ) + 1 then
        b ⟨Mbar + (m : ℕ), by have := m'.isLt; omega⟩
      else if h2 : (m : ℕ) = (m' : ℕ) + 1 then
        b ⟨Mbar + (m' : ℕ), by have := m.isLt; omega⟩
      else 0 := by rfl

@[simp]
theorem tridiagMap_apply (Mbar : ℕ) {R : Type*} [Zero R] (b : Fin (2 * Mbar - 1) → R)
    (m m' : Fin Mbar) :
    tridiagMap Mbar b m m' =
      if _h0 : (m : ℕ) = (m' : ℕ) then
        b ⟨(m : ℕ), by have := m.isLt; omega⟩
      else if h1 : (m' : ℕ) = (m : ℕ) + 1 then
        b ⟨Mbar + (m : ℕ), by have := m'.isLt; omega⟩
      else if h2 : (m : ℕ) = (m' : ℕ) + 1 then
        b ⟨Mbar + (m' : ℕ), by have := m.isLt; omega⟩
      else 0 := by rfl

/-- Reduced sum-channel-gain objective `F̆(b̆c)` for forest-connected wideband BD-RIS as a function
of packed tridiagonal center-frequency susceptance vectors `bc : Fin G → Fin (2 * Mbar - 1) → ℝ`.
-/
noncomputable def forestContinuousObj {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin N → ℝ) (Y0 : ℂ)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    (bc : Fin G → Fin (2 * Mbar - 1) → ℝ) : ℝ :=
  blockSumChannelGain Y0 yRT yRI yIT fun n g ↦
    groupLaplacian (tridiagMap Mbar fun l ↦
      linearSusceptance alpha1 beta1 alpha2 beta2 (bc g l) (omega n))

theorem forestContinuousObj_def {N G Mbar : ℕ}
    (alpha1 beta1 alpha2 beta2 : ℝ) (omega : Fin N → ℝ) (Y0 : ℂ)
    (yRT : Fin N → ℂ) (yRI yIT : Fin N → Fin G → Fin Mbar → ℂ)
    (bc : Fin G → Fin (2 * Mbar - 1) → ℝ) :
    forestContinuousObj alpha1 beta1 alpha2 beta2 omega Y0 yRT yRI yIT bc =
      blockSumChannelGain Y0 yRT yRI yIT fun n g ↦
        groupLaplacian (tridiagMap Mbar fun l ↦
          linearSusceptance alpha1 beta1 alpha2 beta2 (bc g l) (omega n)) := by rfl

/-- Cartesian product sub-vector codebook `(discreteCodebook Bmin Bmax b) ^ Ubar` of length-`Ubar`
discrete susceptance blocks. -/
noncomputable def subVectorCodebook (Bmin Bmax : ℝ) (b Ubar : ℕ) : Finset (Fin Ubar → ℝ) :=
  Fintype.piFinset fun _ : Fin Ubar ↦ discreteCodebook Bmin Bmax b

theorem subVectorCodebook_def (Bmin Bmax : ℝ) (b Ubar : ℕ) :
    subVectorCodebook Bmin Bmax b Ubar =
      Fintype.piFinset fun _ : Fin Ubar ↦ discreteCodebook Bmin Bmax b := by rfl

/-- Single block-coordinate greedy update of block `u : Fin U` over a finite sub-vector codebook
`C`, retaining `x u` when `x u ∈ C` already attains the block maximum and otherwise updating `x u`
to a maximizer of `v ↦ F (Function.update x u v)` over `C`. -/
noncomputable def greedyUpdate {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) (C : Finset (Fin Ubar → ℝ))
    (x : Fin U → Fin Ubar → ℝ) (u : Fin U) : Fin U → Fin Ubar → ℝ :=
  if hC : C.Nonempty then
    let vstar := (Finset.exists_max_image C (fun v ↦ F (Function.update x u v)) hC).choose
    @ite _ (x u ∈ C ∧ F (Function.update x u vstar) ≤ F x) (Classical.dec _)
      x (Function.update x u vstar)
  else x

theorem greedyUpdate_def {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) (C : Finset (Fin Ubar → ℝ))
    (x : Fin U → Fin Ubar → ℝ) (u : Fin U) :
    greedyUpdate F C x u =
      if hC : C.Nonempty then
        let vstar := (Finset.exists_max_image C (fun v ↦ F (Function.update x u v)) hC).choose
        @ite _ (x u ∈ C ∧ F (Function.update x u vstar) ≤ F x) (Classical.dec _)
          x (Function.update x u vstar)
      else x := by rfl

/-- One full sweep of the block-coordinate greedy search across `u = 0, ..., U - 1`. -/
noncomputable def greedySweep {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) (C : Finset (Fin Ubar → ℝ))
    (x : Fin U → Fin Ubar → ℝ) : Fin U → Fin Ubar → ℝ :=
  (List.finRange U).foldl (greedyUpdate F C) x

theorem greedySweep_def {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) (C : Finset (Fin Ubar → ℝ))
    (x : Fin U → Fin Ubar → ℝ) :
    greedySweep F C x = (List.finRange U).foldl (greedyUpdate F C) x := by rfl

/-- Multi-sweep iterate `(greedySweep F C)^[o] x0` after `o` outer greedy iterations. -/
noncomputable def greedyIter {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) (C : Finset (Fin Ubar → ℝ))
    (x0 : Fin U → Fin Ubar → ℝ) (o : ℕ) : Fin U → Fin Ubar → ℝ :=
  (greedySweep F C)^[o] x0

theorem greedyIter_def {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) (C : Finset (Fin Ubar → ℝ))
    (x0 : Fin U → Fin Ubar → ℝ) (o : ℕ) :
    greedyIter F C x0 o = (greedySweep F C)^[o] x0 := by rfl

@[simp]
theorem greedyIter_zero {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) (C : Finset (Fin Ubar → ℝ))
    (x0 : Fin U → Fin Ubar → ℝ) :
    greedyIter F C x0 0 = x0 := by rfl

@[simp]
theorem greedyIter_succ {U Ubar : ℕ}
    (F : (Fin U → Fin Ubar → ℝ) → ℝ) (C : Finset (Fin Ubar → ℝ))
    (x0 : Fin U → Fin Ubar → ℝ) (o : ℕ) :
    greedyIter F C x0 (o + 1) = greedySweep F C (greedyIter F C x0 o) := by
  rw [greedyIter_def, Function.iterate_succ_apply', ← greedyIter_def]

/-- Surrogate narrowband-designed channel vector evaluating a single frequency-independent
admittance matrix `Y` across all `N` subcarriers. -/
noncomputable def freqIndepChannel {N : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (Y0 : ℂ) (yRT : Fin N → ℂ) (yRI yIT : Fin N → n → ℂ)
    (Y : Matrix n n ℂ) : Fin N → ℂ :=
  fun k ↦ admittanceSisoChannel Y0 (yRT k) (yRI k) Y (yIT k)

theorem freqIndepChannel_def {N : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (Y0 : ℂ) (yRT : Fin N → ℂ) (yRI yIT : Fin N → n → ℂ)
    (Y : Matrix n n ℂ) :
    freqIndepChannel Y0 yRT yRI yIT Y =
      fun k ↦ admittanceSisoChannel Y0 (yRT k) (yRI k) Y (yIT k) := by rfl

@[simp]
theorem freqIndepChannel_apply {N : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (Y0 : ℂ) (yRT : Fin N → ℂ) (yRI yIT : Fin N → n → ℂ)
    (Y : Matrix n n ℂ) (k : Fin N) :
    freqIndepChannel Y0 yRT yRI yIT Y k =
      admittanceSisoChannel Y0 (yRT k) (yRI k) Y (yIT k) := by rfl

end Papers.arxiv_2405_07297
