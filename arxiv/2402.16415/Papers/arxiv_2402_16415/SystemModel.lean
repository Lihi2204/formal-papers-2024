module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Jiancheng An,
   Pandelis Kourtessis, Tharmalingam Ratnarajah, Symeon Chatzinotas, "Achievable Rate
   Optimization for Stacked Intelligent Metasurface-Assisted Holographic MIMO Communications",
   arXiv:2402.16415 (v2), https://arxiv.org/abs/2402.16415. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProjectedAscent
public import PaperLib.Optimization.Conic.TraceCapProjection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import PaperLib.Analysis.Matrix.ComplexLogDetExt
import PaperLib.Analysis.SpecialFunctions.Sinc

/-!
# System Model and Problem Formulation for SIM-Assisted HMIMO Communications

This module formalizes the physical geometry, Rayleigh–Sommerfeld diffraction cascades,
isotropic spatial correlation channels, achievable-rate objective, and feasible constraint sets
from Section II of Anastasios Papazafeiropoulos, Jiancheng An, Pandelis Kourtessis, Tharmalingam
Ratnarajah, and Symeon Chatzinotas, *"Achievable Rate Optimization for Stacked Intelligent
Metasurface-Assisted Holographic MIMO Communications"*, arXiv:2402.16415v2.

## Main declarations

- **Configuration and well-posedness**: `SimConfig`, `SimConfig.txAtoms`, `SimConfig.rxAtoms`,
  `SimConfig.WellPosed`, `SimConfig.wellPosed_def`, `SimConfig.wellPosed_iff`, and positivity
  accessors.
- **UPA lattice coordinates and distances**: `txAtomX`, `txAtomZ`, `rxAtomX`, `rxAtomZ`,
  `txAtomZ_eq_natCeil`, `rxAtomZ_eq_natCeil`, `txIntraDist`, `rxIntraDist`, `txLayerDist`,
  `rxLayerDist`, `txFirstLayerDist`, `rxFirstLayerDist`, with nonnegativity, symmetry, and strict
  layer-spacing lower bounds.
- **Rayleigh–Sommerfeld diffraction and SIM cascades**: `rayleighSommerfeldCoeff`,
  `txInputDiffMat`, `txInterDiffMat`, `rxOutputDiffMat`, `rxInterDiffMat`, `CovSpace`,
  `TxPhaseSpace`, `RxPhaseSpace`, `SimState`, `txPrefixAux`, `txSuffixAbove`, `txPrefix`,
  `txSuffix`, `txSimMat`, `rxPrefixAux`, `rxSuffixAbove`, `rxPrefix`, `rxSuffix`, `rxSimMat`, and
  the layerwise factorizations `txSimMat_eq_suffix_mul_diagonal_mul_prefix` and
  `rxSimMat_eq_prefix_mul_diagonal_mul_suffix`.
- **Spatial correlation, channel, objective, and feasible sets**: `txCorrMat`, `rxCorrMat`,
  `hmimoChannel`, `endToEndChannel`, `normalizedChannel`, `gramKernel`, `objFn`,
  `achievableRate`, `objFnState`, `achievableRateState`, `covFeasibleSet`, `txPhaseSet`,
  `rxPhaseSet`, `simFeasibleSet`, convexity/compactness/nonemptiness, shifted-Gram positive
  definiteness `posDef_one_add_gram`, and nonnegativity of the objective and rate.
- **Intended-domain benchmark configurations**: `unitSimConfig` (`1×1`) and `twoByTwoSimConfig`
  (`2×2` UPA with half-wavelength inter-atom spacing), with well-posedness, explicit diffraction
  and channel evaluations, and positive definiteness of the `4×4` spatial correlation matrices.

## Source correspondence

Corresponds to Section II of `StackedMIMOCapacity.tex` (with
system schematic `SIM_MIMO_Tassos1.pdf`), equations `(1)`–`(20)`:
- Equations `(1)`–`(4)`: `txIntraDist`, `txAtomX`, `txAtomZ`, `rxIntraDist`, `rxAtomX`, `rxAtomZ`.
- Equations `(5)`–`(8)`: `txLayerDist`, `rxLayerDist`, `txFirstLayerDist`, `rxFirstLayerDist`.
- Equations `(9)`–`(12)`: `rayleighSommerfeldCoeff`, `txInputDiffMat`, `txInterDiffMat`,
  `txSimMat`, `rxOutputDiffMat`, `rxInterDiffMat`, `rxSimMat`.
- Equations `(13)`–`(18)`: `hmimoChannel`, `txCorrMat`, `rxCorrMat`, `endToEndChannel`.
- Equations `(19)`–`(20)`: `achievableRate`, `objFn`, `normalizedChannel`, `covFeasibleSet`,
  `txPhaseSet`, `rxPhaseSet`, `simFeasibleSet`.

## Source notes

In the source text of Section II (`arXiv:2402.16415v2`), three minor typographical slips appear:
(i) the receive layer spacing prints `d_r = D_r / L` instead of `D_r / K`, (ii) the receive phase
matrix dimension prints `ℂ^{M × N}` and vector `ℂ^{M × 1}` instead of `ℂ^{N × N}` and
`ℂ^{N × 1}`, and (iii) the first midpoint term in `r^1_{m,s}` and `t^1_{s,n}` places `+1` inside
the subscript braces `m_{max+1}` / `n_{max+1}` rather than `(m_max + 1)/2` / `(n_max + 1)/2` as in
the second term of each formula. This formalization models `d_r` directly as `rxLayerSpacing`, uses
`N × N` receive phase matrices, and uses exact array midpoints `(txSide + 1)/2` and
`(rxSide + 1)/2`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2402_16415

/-! ### 1. System Configuration and Well-Posedness -/

/-- Numeric configuration of a SIM-assisted holographic MIMO communication system with square
uniform planar arrays at the transmitter and receiver SIMs and uniform linear antenna arrays. -/
@[ext]
structure SimConfig where
  /-- Number of metasurface layers at the transmitter SIM (`L`). -/
  txLayers : ℕ
  /-- Number of metasurface layers at the receiver SIM (`K`). -/
  rxLayers : ℕ
  /-- Number of meta-atoms per row/column on each square transmit surface (`m_max`). -/
  txSide : ℕ
  /-- Number of meta-atoms per row/column on each square receive surface (`n_max`). -/
  rxSide : ℕ
  /-- Number of transmit antennas (`N_t`). -/
  txAntennas : ℕ
  /-- Number of receive antennas (`N_r`). -/
  rxAntennas : ℕ
  /-- Adjacent meta-atom spacing on each transmit metasurface layer (`r_{e,t}`). -/
  txSpacing : ℝ
  /-- Adjacent meta-atom spacing on each receive metasurface layer (`t_{e,r}`). -/
  rxSpacing : ℝ
  /-- Parallel spacing between adjacent layers at the transmitter SIM (`d_t`). -/
  txLayerSpacing : ℝ
  /-- Parallel spacing between adjacent layers at the receiver SIM (`d_r`). -/
  rxLayerSpacing : ℝ
  /-- Physical area of each meta-atom on the transmitter SIM (`A_t`). -/
  txAtomArea : ℝ
  /-- Physical area of each meta-atom on the receiver SIM (`A_r`). -/
  rxAtomArea : ℝ
  /-- Carrier wavelength (`λ`). -/
  wavelength : ℝ
  /-- Maximum average transmit power budget (`P`). -/
  maxPower : ℝ
  /-- Additive white Gaussian noise variance at each receive antenna (`N_0`). -/
  noiseVar : ℝ

namespace SimConfig

/-- Total number of meta-atoms on each square transmit metasurface layer. -/
abbrev txAtoms (cfg : SimConfig) : ℕ := cfg.txSide ^ 2

/-- Total number of meta-atoms on each square receive metasurface layer. -/
abbrev rxAtoms (cfg : SimConfig) : ℕ := cfg.rxSide ^ 2

/-- Definitional unfolding of `SimConfig.txAtoms`. -/
theorem txAtoms_def (cfg : SimConfig) : cfg.txAtoms = cfg.txSide ^ 2 := rfl

/-- Definitional unfolding of `SimConfig.rxAtoms`. -/
theorem rxAtoms_def (cfg : SimConfig) : cfg.rxAtoms = cfg.rxSide ^ 2 := rfl

/-- Physical well-posedness predicate: all counts, spacings, meta-atom areas, wavelength, and
noise variance are strictly positive, and the transmit power budget is nonnegative. -/
def WellPosed (cfg : SimConfig) : Prop :=
  0 < cfg.txLayers ∧ 0 < cfg.rxLayers ∧ 0 < cfg.txSide ∧ 0 < cfg.rxSide ∧
  0 < cfg.txAntennas ∧ 0 < cfg.rxAntennas ∧
  0 < cfg.txSpacing ∧ 0 < cfg.rxSpacing ∧
  0 < cfg.txLayerSpacing ∧ 0 < cfg.rxLayerSpacing ∧
  0 < cfg.txAtomArea ∧ 0 < cfg.rxAtomArea ∧
  0 < cfg.wavelength ∧ 0 ≤ cfg.maxPower ∧ 0 < cfg.noiseVar

/-- Definitional unfolding of `SimConfig.WellPosed`. -/
theorem wellPosed_def (cfg : SimConfig) :
    cfg.WellPosed =
      (0 < cfg.txLayers ∧ 0 < cfg.rxLayers ∧ 0 < cfg.txSide ∧ 0 < cfg.rxSide ∧
        0 < cfg.txAntennas ∧ 0 < cfg.rxAntennas ∧
        0 < cfg.txSpacing ∧ 0 < cfg.rxSpacing ∧
        0 < cfg.txLayerSpacing ∧ 0 < cfg.rxLayerSpacing ∧
        0 < cfg.txAtomArea ∧ 0 < cfg.rxAtomArea ∧
        0 < cfg.wavelength ∧ 0 ≤ cfg.maxPower ∧ 0 < cfg.noiseVar) := rfl

/-- Equivalence characterizing `SimConfig.WellPosed`. -/
@[simp, grind =]
theorem wellPosed_iff {cfg : SimConfig} :
    cfg.WellPosed ↔
      0 < cfg.txLayers ∧ 0 < cfg.rxLayers ∧ 0 < cfg.txSide ∧ 0 < cfg.rxSide ∧
      0 < cfg.txAntennas ∧ 0 < cfg.rxAntennas ∧
      0 < cfg.txSpacing ∧ 0 < cfg.rxSpacing ∧
      0 < cfg.txLayerSpacing ∧ 0 < cfg.rxLayerSpacing ∧
      0 < cfg.txAtomArea ∧ 0 < cfg.rxAtomArea ∧
      0 < cfg.wavelength ∧ 0 ≤ cfg.maxPower ∧ 0 < cfg.noiseVar := Iff.rfl

namespace WellPosed
/-- Positivity of `txLayers`. -/
theorem txLayers_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.txLayers := h.1
/-- Positivity of `rxLayers`. -/
theorem rxLayers_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.rxLayers := h.2.1
/-- Positivity of `txSide`. -/
theorem txSide_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.txSide := h.2.2.1
/-- Positivity of `rxSide`. -/
theorem rxSide_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.rxSide := h.2.2.2.1
/-- Positivity of `txAntennas`. -/
theorem txAntennas_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.txAntennas := h.2.2.2.2.1
/-- Positivity of `rxAntennas`. -/
theorem rxAntennas_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.rxAntennas := h.2.2.2.2.2.1
/-- Positivity of `txAtoms`. -/
theorem txAtoms_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.txAtoms :=
  pow_pos h.txSide_pos 2
/-- Positivity of `rxAtoms`. -/
theorem rxAtoms_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.rxAtoms :=
  pow_pos h.rxSide_pos 2
/-- Positivity of `txSpacing`. -/
theorem txSpacing_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.txSpacing :=
  h.2.2.2.2.2.2.1
/-- Positivity of `rxSpacing`. -/
theorem rxSpacing_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.rxSpacing :=
  h.2.2.2.2.2.2.2.1
/-- Positivity of `txLayerSpacing`. -/
theorem txLayerSpacing_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.txLayerSpacing :=
  h.2.2.2.2.2.2.2.2.1
/-- Positivity of `rxLayerSpacing`. -/
theorem rxLayerSpacing_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.rxLayerSpacing :=
  h.2.2.2.2.2.2.2.2.2.1
/-- Positivity of `txAtomArea`. -/
theorem txAtomArea_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.txAtomArea :=
  h.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of `rxAtomArea`. -/
theorem rxAtomArea_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.rxAtomArea :=
  h.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of `wavelength`. -/
theorem wavelength_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.wavelength :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Nonnegativity of `maxPower`. -/
theorem maxPower_nonneg {cfg : SimConfig} (h : cfg.WellPosed) : 0 ≤ cfg.maxPower :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Positivity of `noiseVar`. -/
theorem noiseVar_pos {cfg : SimConfig} (h : cfg.WellPosed) : 0 < cfg.noiseVar :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2
end WellPosed

end SimConfig

/-! ### 2. Uniform Planar Array Geometry and Propagation Distances -/

section Geometry

private lemma txSide_pos_of_fin {cfg : SimConfig} (m : Fin cfg.txAtoms) : 0 < cfg.txSide := by
  by_contra! h0
  have hm : m.val < cfg.txSide ^ 2 := m.isLt
  rw [Nat.le_zero.mp h0, zero_pow two_ne_zero] at hm
  exact Nat.not_lt_zero _ hm

private lemma rxSide_pos_of_fin {cfg : SimConfig} (n : Fin cfg.rxAtoms) : 0 < cfg.rxSide := by
  by_contra! h0
  have hn : n.val < cfg.rxSide ^ 2 := n.isLt
  rw [Nat.le_zero.mp h0, zero_pow two_ne_zero] at hn
  exact Nat.not_lt_zero _ hn

/-- 1-based column index (`x`-axis) of transmit meta-atom `m` on the square UPA. -/
def txAtomX (cfg : SimConfig) (m : Fin cfg.txAtoms) : ℕ := m.val % cfg.txSide + 1

/-- 1-based row index (`z`-axis) of transmit meta-atom `m` on the square UPA. -/
def txAtomZ (cfg : SimConfig) (m : Fin cfg.txAtoms) : ℕ := m.val / cfg.txSide + 1

/-- 1-based column index (`x`-axis) of receive meta-atom `n` on the square UPA. -/
def rxAtomX (cfg : SimConfig) (n : Fin cfg.rxAtoms) : ℕ := n.val % cfg.rxSide + 1

/-- 1-based row index (`z`-axis) of receive meta-atom `n` on the square UPA. -/
def rxAtomZ (cfg : SimConfig) (n : Fin cfg.rxAtoms) : ℕ := n.val / cfg.rxSide + 1

/-- Definitional unfolding of `txAtomX`. -/
theorem txAtomX_def (cfg : SimConfig) (m : Fin cfg.txAtoms) :
    txAtomX cfg m = m.val % cfg.txSide + 1 := rfl
/-- Definitional unfolding of `txAtomZ`. -/
theorem txAtomZ_def (cfg : SimConfig) (m : Fin cfg.txAtoms) :
    txAtomZ cfg m = m.val / cfg.txSide + 1 := rfl
/-- Definitional unfolding of `rxAtomX`. -/
theorem rxAtomX_def (cfg : SimConfig) (n : Fin cfg.rxAtoms) :
    rxAtomX cfg n = n.val % cfg.rxSide + 1 := rfl
/-- Definitional unfolding of `rxAtomZ`. -/
theorem rxAtomZ_def (cfg : SimConfig) (n : Fin cfg.rxAtoms) :
    rxAtomZ cfg n = n.val / cfg.rxSide + 1 := rfl

/-- Bounds `1 ≤ txAtomX cfg m ≤ cfg.txSide`. -/
theorem txAtomX_mem_Icc (cfg : SimConfig) (m : Fin cfg.txAtoms) :
    1 ≤ txAtomX cfg m ∧ txAtomX cfg m ≤ cfg.txSide :=
  ⟨Nat.le_add_left 1 _, Nat.mod_lt m.val (txSide_pos_of_fin m)⟩

/-- Bounds `1 ≤ txAtomZ cfg m ≤ cfg.txSide`. -/
theorem txAtomZ_mem_Icc (cfg : SimConfig) (m : Fin cfg.txAtoms) :
    1 ≤ txAtomZ cfg m ∧ txAtomZ cfg m ≤ cfg.txSide :=
  ⟨Nat.le_add_left 1 _,
    Nat.div_lt_of_lt_mul (by simpa [SimConfig.txAtoms_def, sq] using m.isLt)⟩

/-- Bounds `1 ≤ rxAtomX cfg n ≤ cfg.rxSide`. -/
theorem rxAtomX_mem_Icc (cfg : SimConfig) (n : Fin cfg.rxAtoms) :
    1 ≤ rxAtomX cfg n ∧ rxAtomX cfg n ≤ cfg.rxSide :=
  ⟨Nat.le_add_left 1 _, Nat.mod_lt n.val (rxSide_pos_of_fin n)⟩

/-- Bounds `1 ≤ rxAtomZ cfg n ≤ cfg.rxSide`. -/
theorem rxAtomZ_mem_Icc (cfg : SimConfig) (n : Fin cfg.rxAtoms) :
    1 ≤ rxAtomZ cfg n ∧ rxAtomZ cfg n ≤ cfg.rxSide :=
  ⟨Nat.le_add_left 1 _,
    Nat.div_lt_of_lt_mul (by simpa [SimConfig.rxAtoms_def, sq] using n.isLt)⟩

private lemma div_add_one_eq_natCeil {k s : ℕ} (hs : 0 < s) :
    k / s + 1 = Nat.ceil (((k + 1 : ℕ) : ℝ) / (s : ℝ)) := by
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  symm
  rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _), Nat.succ_sub_one]
  have hdiv : (k / s) * s + k % s = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k s
  have hmod : k % s < s := Nat.mod_lt k hs
  constructor
  · rw [lt_div_iff₀ hsR]
    exact_mod_cast (show (k / s) * s < k + 1 by omega)
  · rw [div_le_iff₀ hsR]
    exact_mod_cast (show k + 1 ≤ (k / s).succ * s by rw [Nat.succ_mul]; omega)

/-- Agreement between `txAtomZ` and `Nat.ceil (((m.val + 1 : ℕ) : ℝ) / cfg.txSide)` when
`0 < cfg.txSide`. -/
theorem txAtomZ_eq_natCeil (cfg : SimConfig) (_ : 0 < cfg.txSide) (m : Fin cfg.txAtoms) :
    txAtomZ cfg m = Nat.ceil (((m.val + 1 : ℕ) : ℝ) / (cfg.txSide : ℝ)) :=
  div_add_one_eq_natCeil (txSide_pos_of_fin m)

/-- Agreement between `rxAtomZ` and `Nat.ceil (((n.val + 1 : ℕ) : ℝ) / cfg.rxSide)` when
`0 < cfg.rxSide`. -/
theorem rxAtomZ_eq_natCeil (cfg : SimConfig) (_ : 0 < cfg.rxSide) (n : Fin cfg.rxAtoms) :
    rxAtomZ cfg n = Nat.ceil (((n.val + 1 : ℕ) : ℝ) / (cfg.rxSide : ℝ)) :=
  div_add_one_eq_natCeil (rxSide_pos_of_fin n)

/-- Euclidean distance between meta-atoms `m` and `m'` on the same transmit metasurface layer. -/
def txIntraDist (cfg : SimConfig) (m m' : Fin cfg.txAtoms) : ℝ :=
  cfg.txSpacing * Real.sqrt
    (((txAtomZ cfg m : ℝ) - (txAtomZ cfg m' : ℝ)) ^ 2 +
      ((txAtomX cfg m : ℝ) - (txAtomX cfg m' : ℝ)) ^ 2)

/-- Euclidean distance between meta-atoms `n'` and `n` on the same receive metasurface layer. -/
def rxIntraDist (cfg : SimConfig) (n' n : Fin cfg.rxAtoms) : ℝ :=
  cfg.rxSpacing * Real.sqrt
    (((rxAtomX cfg n' : ℝ) - (rxAtomX cfg n : ℝ)) ^ 2 +
      ((rxAtomZ cfg n' : ℝ) - (rxAtomZ cfg n : ℝ)) ^ 2)

/-- Propagation distance from meta-atom `m'` on transmit layer `l - 1` to `m` on layer `l`. -/
def txLayerDist (cfg : SimConfig) (m m' : Fin cfg.txAtoms) : ℝ :=
  Real.sqrt ((txIntraDist cfg m m') ^ 2 + cfg.txLayerSpacing ^ 2)

/-- Propagation distance from meta-atom `n` on receive layer `k` to `n'` on layer `k - 1`. -/
def rxLayerDist (cfg : SimConfig) (n' n : Fin cfg.rxAtoms) : ℝ :=
  Real.sqrt (cfg.rxLayerSpacing ^ 2 + (rxIntraDist cfg n' n) ^ 2)

/-- Propagation distance from transmit antenna `s` to meta-atom `m` on the first transmit layer,
using the exact UPA midpoint `(cfg.txSide + 1) / 2`. -/
def txFirstLayerDist (cfg : SimConfig) (m : Fin cfg.txAtoms) (s : Fin cfg.txAntennas) : ℝ :=
  let txMid : ℝ := ((cfg.txSide : ℝ) + 1) / 2
  let antMid : ℝ := ((cfg.txAntennas : ℝ) + 1) / 2
  Real.sqrt
    ((((txAtomZ cfg m : ℝ) - txMid) * cfg.txSpacing -
        (((s.val + 1 : ℕ) : ℝ) - antMid) * (cfg.wavelength / 2)) ^ 2 +
      ((txAtomX cfg m : ℝ) - txMid) ^ 2 * cfg.txSpacing ^ 2 +
      cfg.txLayerSpacing ^ 2)

/-- Propagation distance from meta-atom `n` on the output receive layer to receive antenna `s`,
using the exact UPA midpoint `(cfg.rxSide + 1) / 2`. -/
def rxFirstLayerDist (cfg : SimConfig) (s : Fin cfg.rxAntennas) (n : Fin cfg.rxAtoms) : ℝ :=
  let rxMid : ℝ := ((cfg.rxSide : ℝ) + 1) / 2
  let antMid : ℝ := ((cfg.rxAntennas : ℝ) + 1) / 2
  Real.sqrt
    ((((rxAtomZ cfg n : ℝ) - rxMid) * cfg.rxSpacing -
        (((s.val + 1 : ℕ) : ℝ) - antMid) * (cfg.wavelength / 2)) ^ 2 +
      (rxMid - (rxAtomX cfg n : ℝ)) ^ 2 * cfg.rxSpacing ^ 2 +
      cfg.rxLayerSpacing ^ 2)

/-- Definitional unfolding of `txIntraDist`. -/
theorem txIntraDist_def (cfg : SimConfig) (m m' : Fin cfg.txAtoms) :
    txIntraDist cfg m m' = cfg.txSpacing * Real.sqrt
      (((txAtomZ cfg m : ℝ) - (txAtomZ cfg m' : ℝ)) ^ 2 +
        ((txAtomX cfg m : ℝ) - (txAtomX cfg m' : ℝ)) ^ 2) := rfl

/-- Definitional unfolding of `rxIntraDist`. -/
theorem rxIntraDist_def (cfg : SimConfig) (n' n : Fin cfg.rxAtoms) :
    rxIntraDist cfg n' n = cfg.rxSpacing * Real.sqrt
      (((rxAtomX cfg n' : ℝ) - (rxAtomX cfg n : ℝ)) ^ 2 +
        ((rxAtomZ cfg n' : ℝ) - (rxAtomZ cfg n : ℝ)) ^ 2) := rfl

/-- Definitional unfolding of `txLayerDist`. -/
theorem txLayerDist_def (cfg : SimConfig) (m m' : Fin cfg.txAtoms) :
    txLayerDist cfg m m' = Real.sqrt ((txIntraDist cfg m m') ^ 2 + cfg.txLayerSpacing ^ 2) := rfl

/-- Definitional unfolding of `rxLayerDist`. -/
theorem rxLayerDist_def (cfg : SimConfig) (n' n : Fin cfg.rxAtoms) :
    rxLayerDist cfg n' n = Real.sqrt (cfg.rxLayerSpacing ^ 2 + (rxIntraDist cfg n' n) ^ 2) := rfl

/-- Definitional unfolding of `txFirstLayerDist`. -/
theorem txFirstLayerDist_def (cfg : SimConfig) (m : Fin cfg.txAtoms) (s : Fin cfg.txAntennas) :
    txFirstLayerDist cfg m s =
      let txMid : ℝ := ((cfg.txSide : ℝ) + 1) / 2
      let antMid : ℝ := ((cfg.txAntennas : ℝ) + 1) / 2
      Real.sqrt
        ((((txAtomZ cfg m : ℝ) - txMid) * cfg.txSpacing -
            (((s.val + 1 : ℕ) : ℝ) - antMid) * (cfg.wavelength / 2)) ^ 2 +
          ((txAtomX cfg m : ℝ) - txMid) ^ 2 * cfg.txSpacing ^ 2 +
          cfg.txLayerSpacing ^ 2) := rfl

/-- Definitional unfolding of `rxFirstLayerDist`. -/
theorem rxFirstLayerDist_def (cfg : SimConfig) (s : Fin cfg.rxAntennas) (n : Fin cfg.rxAtoms) :
    rxFirstLayerDist cfg s n =
      let rxMid : ℝ := ((cfg.rxSide : ℝ) + 1) / 2
      let antMid : ℝ := ((cfg.rxAntennas : ℝ) + 1) / 2
      Real.sqrt
        ((((rxAtomZ cfg n : ℝ) - rxMid) * cfg.rxSpacing -
            (((s.val + 1 : ℕ) : ℝ) - antMid) * (cfg.wavelength / 2)) ^ 2 +
          (rxMid - (rxAtomX cfg n : ℝ)) ^ 2 * cfg.rxSpacing ^ 2 +
          cfg.rxLayerSpacing ^ 2) := rfl

/-- Zero self-distance on a transmit metasurface layer. -/
@[simp] theorem txIntraDist_self (cfg : SimConfig) (m : Fin cfg.txAtoms) :
    txIntraDist cfg m m = 0 := by simp [txIntraDist_def]
/-- Zero self-distance on a receive metasurface layer. -/
@[simp] theorem rxIntraDist_self (cfg : SimConfig) (n : Fin cfg.rxAtoms) :
    rxIntraDist cfg n n = 0 := by simp [rxIntraDist_def]
/-- Symmetry of `txIntraDist`. -/
theorem txIntraDist_comm (cfg : SimConfig) (m m' : Fin cfg.txAtoms) :
    txIntraDist cfg m m' = txIntraDist cfg m' m := by simp only [txIntraDist_def, sub_sq_comm]
/-- Symmetry of `rxIntraDist`. -/
theorem rxIntraDist_comm (cfg : SimConfig) (n' n : Fin cfg.rxAtoms) :
    rxIntraDist cfg n' n = rxIntraDist cfg n n' := by simp only [rxIntraDist_def, sub_sq_comm]
/-- Symmetry of `txLayerDist`. -/
theorem txLayerDist_comm (cfg : SimConfig) (m m' : Fin cfg.txAtoms) :
    txLayerDist cfg m m' = txLayerDist cfg m' m := by simp only [txLayerDist_def, txIntraDist_comm]
/-- Symmetry of `rxLayerDist`. -/
theorem rxLayerDist_comm (cfg : SimConfig) (n' n : Fin cfg.rxAtoms) :
    rxLayerDist cfg n' n = rxLayerDist cfg n n' := by simp only [rxLayerDist_def, rxIntraDist_comm]
/-- Nonnegativity of `txIntraDist` under nonnegative spacing. -/
theorem txIntraDist_nonneg {cfg : SimConfig} (h : 0 ≤ cfg.txSpacing) (m m' : Fin cfg.txAtoms) :
    0 ≤ txIntraDist cfg m m' := mul_nonneg h (Real.sqrt_nonneg _)
/-- Nonnegativity of `rxIntraDist` under nonnegative spacing. -/
theorem rxIntraDist_nonneg {cfg : SimConfig} (h : 0 ≤ cfg.rxSpacing) (n' n : Fin cfg.rxAtoms) :
    0 ≤ rxIntraDist cfg n' n := mul_nonneg h (Real.sqrt_nonneg _)
/-- Nonnegativity of `txLayerDist`. -/
theorem txLayerDist_nonneg (cfg : SimConfig) (m m' : Fin cfg.txAtoms) :
    0 ≤ txLayerDist cfg m m' := Real.sqrt_nonneg _
/-- Nonnegativity of `rxLayerDist`. -/
theorem rxLayerDist_nonneg (cfg : SimConfig) (n' n : Fin cfg.rxAtoms) :
    0 ≤ rxLayerDist cfg n' n := Real.sqrt_nonneg _
/-- Nonnegativity of `txFirstLayerDist`. -/
theorem txFirstLayerDist_nonneg (cfg : SimConfig) (m : Fin cfg.txAtoms) (s : Fin cfg.txAntennas) :
    0 ≤ txFirstLayerDist cfg m s := Real.sqrt_nonneg _
/-- Nonnegativity of `rxFirstLayerDist`. -/
theorem rxFirstLayerDist_nonneg (cfg : SimConfig) (s : Fin cfg.rxAntennas) (n : Fin cfg.rxAtoms) :
    0 ≤ rxFirstLayerDist cfg s n := Real.sqrt_nonneg _
/-- Lower bound `cfg.txLayerSpacing ≤ txLayerDist cfg m m'` for nonnegative layer spacing. -/
theorem txLayerSpacing_le_txLayerDist {cfg : SimConfig} (hd : 0 ≤ cfg.txLayerSpacing)
    (m m' : Fin cfg.txAtoms) : cfg.txLayerSpacing ≤ txLayerDist cfg m m' := by
  calc cfg.txLayerSpacing = Real.sqrt (cfg.txLayerSpacing ^ 2) := (Real.sqrt_sq hd).symm
    _ ≤ txLayerDist cfg m m' := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
/-- Lower bound `cfg.rxLayerSpacing ≤ rxLayerDist cfg n' n` for nonnegative layer spacing. -/
theorem rxLayerSpacing_le_rxLayerDist {cfg : SimConfig} (hd : 0 ≤ cfg.rxLayerSpacing)
    (n' n : Fin cfg.rxAtoms) : cfg.rxLayerSpacing ≤ rxLayerDist cfg n' n := by
  calc cfg.rxLayerSpacing = Real.sqrt (cfg.rxLayerSpacing ^ 2) := (Real.sqrt_sq hd).symm
    _ ≤ rxLayerDist cfg n' n := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
/-- Lower bound `cfg.txLayerSpacing ≤ txFirstLayerDist cfg m s` for nonnegative layer spacing. -/
theorem txLayerSpacing_le_txFirstLayerDist {cfg : SimConfig} (hd : 0 ≤ cfg.txLayerSpacing)
    (m : Fin cfg.txAtoms) (s : Fin cfg.txAntennas) :
    cfg.txLayerSpacing ≤ txFirstLayerDist cfg m s := by
  calc cfg.txLayerSpacing = Real.sqrt (cfg.txLayerSpacing ^ 2) := (Real.sqrt_sq hd).symm
    _ ≤ txFirstLayerDist cfg m s := Real.sqrt_le_sqrt
        (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
/-- Lower bound `cfg.rxLayerSpacing ≤ rxFirstLayerDist cfg s n` for nonnegative layer spacing. -/
theorem rxLayerSpacing_le_rxFirstLayerDist {cfg : SimConfig} (hd : 0 ≤ cfg.rxLayerSpacing)
    (s : Fin cfg.rxAntennas) (n : Fin cfg.rxAtoms) :
    cfg.rxLayerSpacing ≤ rxFirstLayerDist cfg s n := by
  calc cfg.rxLayerSpacing = Real.sqrt (cfg.rxLayerSpacing ^ 2) := (Real.sqrt_sq hd).symm
    _ ≤ rxFirstLayerDist cfg s n := Real.sqrt_le_sqrt
        (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
/-- Strict positivity of `txLayerDist` when `0 < cfg.txLayerSpacing`. -/
theorem txLayerDist_pos {cfg : SimConfig} (hd : 0 < cfg.txLayerSpacing)
    (m m' : Fin cfg.txAtoms) : 0 < txLayerDist cfg m m' :=
  lt_of_lt_of_le hd (txLayerSpacing_le_txLayerDist hd.le m m')
/-- Strict positivity of `rxLayerDist` when `0 < cfg.rxLayerSpacing`. -/
theorem rxLayerDist_pos {cfg : SimConfig} (hd : 0 < cfg.rxLayerSpacing)
    (n' n : Fin cfg.rxAtoms) : 0 < rxLayerDist cfg n' n :=
  lt_of_lt_of_le hd (rxLayerSpacing_le_rxLayerDist hd.le n' n)
/-- Strict positivity of `txFirstLayerDist` when `0 < cfg.txLayerSpacing`. -/
theorem txFirstLayerDist_pos {cfg : SimConfig} (hd : 0 < cfg.txLayerSpacing)
    (m : Fin cfg.txAtoms) (s : Fin cfg.txAntennas) : 0 < txFirstLayerDist cfg m s :=
  lt_of_lt_of_le hd (txLayerSpacing_le_txFirstLayerDist hd.le m s)
/-- Strict positivity of `rxFirstLayerDist` when `0 < cfg.rxLayerSpacing`. -/
theorem rxFirstLayerDist_pos {cfg : SimConfig} (hd : 0 < cfg.rxLayerSpacing)
    (s : Fin cfg.rxAntennas) (n : Fin cfg.rxAtoms) : 0 < rxFirstLayerDist cfg s n :=
  lt_of_lt_of_le hd (rxLayerSpacing_le_rxFirstLayerDist hd.le s n)

end Geometry

/-! ### 3. Rayleigh–Sommerfeld Diffraction and SIM Cascades -/

section DiffractionAndCascades

/-- Rayleigh–Sommerfeld diffraction coefficient with meta-atom area `area`, normal separation
`normalDist`, Euclidean distance `dist` (`cos = normalDist / dist`), and `wavelength`. -/
def rayleighSommerfeldCoeff (area normalDist dist wavelength : ℝ) : ℂ :=
  ((area * (normalDist / dist) / dist : ℝ) : ℂ) *
    (((1 / (2 * Real.pi * dist) : ℝ) : ℂ) - ((1 / wavelength : ℝ) : ℂ) * Complex.I) *
    Complex.exp (((2 * Real.pi * dist / wavelength : ℝ) : ℂ) * Complex.I)

/-- Definitional unfolding of `rayleighSommerfeldCoeff`. -/
theorem rayleighSommerfeldCoeff_def (area normalDist dist wavelength : ℝ) :
    rayleighSommerfeldCoeff area normalDist dist wavelength =
      ((area * (normalDist / dist) / dist : ℝ) : ℂ) *
        (((1 / (2 * Real.pi * dist) : ℝ) : ℂ) - ((1 / wavelength : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((2 * Real.pi * dist / wavelength : ℝ) : ℂ) * Complex.I) := rfl

/-- Transmission coefficient matrix `W¹` from transmit antennas to input transmit SIM layer. -/
def txInputDiffMat (cfg : SimConfig) : Matrix (Fin cfg.txAtoms) (Fin cfg.txAntennas) ℂ :=
  Matrix.of fun m s ↦
    rayleighSommerfeldCoeff cfg.txAtomArea cfg.txLayerSpacing (txFirstLayerDist cfg m s)
      cfg.wavelength

/-- Inter-layer transmission coefficient matrix `Wˡ` (`l ≥ 2`) on the transmitter SIM. -/
def txInterDiffMat (cfg : SimConfig) : Matrix (Fin cfg.txAtoms) (Fin cfg.txAtoms) ℂ :=
  Matrix.of fun m m' ↦
    rayleighSommerfeldCoeff cfg.txAtomArea cfg.txLayerSpacing (txLayerDist cfg m m') cfg.wavelength

/-- Transmission coefficient matrix `U¹` from output receive SIM layer to receive antennas. -/
def rxOutputDiffMat (cfg : SimConfig) : Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAtoms) ℂ :=
  Matrix.of fun s n ↦
    rayleighSommerfeldCoeff cfg.rxAtomArea cfg.rxLayerSpacing (rxFirstLayerDist cfg s n)
      cfg.wavelength

/-- Inter-layer transmission coefficient matrix `Uᵏ` (`k ≥ 2`) on the receiver SIM. -/
def rxInterDiffMat (cfg : SimConfig) : Matrix (Fin cfg.rxAtoms) (Fin cfg.rxAtoms) ℂ :=
  Matrix.of fun n' n ↦
    rayleighSommerfeldCoeff cfg.rxAtomArea cfg.rxLayerSpacing (rxLayerDist cfg n' n) cfg.wavelength

/-- Definitional unfolding of `txInputDiffMat`. -/
theorem txInputDiffMat_def (cfg : SimConfig) :
    txInputDiffMat cfg = Matrix.of fun m s ↦
      rayleighSommerfeldCoeff cfg.txAtomArea cfg.txLayerSpacing (txFirstLayerDist cfg m s)
        cfg.wavelength := rfl
/-- Entrywise evaluation of `txInputDiffMat`. -/
@[simp, grind =]
theorem txInputDiffMat_apply (cfg : SimConfig) (m : Fin cfg.txAtoms) (s : Fin cfg.txAntennas) :
    txInputDiffMat cfg m s =
      rayleighSommerfeldCoeff cfg.txAtomArea cfg.txLayerSpacing (txFirstLayerDist cfg m s)
        cfg.wavelength := rfl
/-- Definitional unfolding of `txInterDiffMat`. -/
theorem txInterDiffMat_def (cfg : SimConfig) :
    txInterDiffMat cfg = Matrix.of fun m m' ↦
      rayleighSommerfeldCoeff cfg.txAtomArea cfg.txLayerSpacing (txLayerDist cfg m m')
        cfg.wavelength := rfl
/-- Entrywise evaluation of `txInterDiffMat`. -/
@[simp, grind =]
theorem txInterDiffMat_apply (cfg : SimConfig) (m m' : Fin cfg.txAtoms) :
    txInterDiffMat cfg m m' =
      rayleighSommerfeldCoeff cfg.txAtomArea cfg.txLayerSpacing (txLayerDist cfg m m')
        cfg.wavelength := rfl
/-- Definitional unfolding of `rxOutputDiffMat`. -/
theorem rxOutputDiffMat_def (cfg : SimConfig) :
    rxOutputDiffMat cfg = Matrix.of fun s n ↦
      rayleighSommerfeldCoeff cfg.rxAtomArea cfg.rxLayerSpacing (rxFirstLayerDist cfg s n)
        cfg.wavelength := rfl
/-- Entrywise evaluation of `rxOutputDiffMat`. -/
@[simp, grind =]
theorem rxOutputDiffMat_apply (cfg : SimConfig) (s : Fin cfg.rxAntennas) (n : Fin cfg.rxAtoms) :
    rxOutputDiffMat cfg s n =
      rayleighSommerfeldCoeff cfg.rxAtomArea cfg.rxLayerSpacing (rxFirstLayerDist cfg s n)
        cfg.wavelength := rfl
/-- Definitional unfolding of `rxInterDiffMat`. -/
theorem rxInterDiffMat_def (cfg : SimConfig) :
    rxInterDiffMat cfg = Matrix.of fun n' n ↦
      rayleighSommerfeldCoeff cfg.rxAtomArea cfg.rxLayerSpacing (rxLayerDist cfg n' n)
        cfg.wavelength := rfl
/-- Entrywise evaluation of `rxInterDiffMat`. -/
@[simp, grind =]
theorem rxInterDiffMat_apply (cfg : SimConfig) (n' n : Fin cfg.rxAtoms) :
    rxInterDiffMat cfg n' n =
      rayleighSommerfeldCoeff cfg.rxAtomArea cfg.rxLayerSpacing (rxLayerDist cfg n' n)
        cfg.wavelength := rfl

/-- Real Hilbert space of transmit covariance matrices `Q ∈ ℍ^{N_t}`. -/
abbrev CovSpace (cfg : SimConfig) := Matrix.HermFrobenius (Fin cfg.txAntennas)

/-- Layered complex vector space for transmitter SIM phase vectors `φ`. -/
abbrev TxPhaseSpace (cfg : SimConfig) :=
  PiLp 2 fun _ : Fin cfg.txLayers ↦ EuclideanSpace ℂ (Fin cfg.txAtoms)

/-- Layered complex vector space for receiver SIM phase vectors `ψ`. -/
abbrev RxPhaseSpace (cfg : SimConfig) :=
  PiLp 2 fun _ : Fin cfg.rxLayers ↦ EuclideanSpace ℂ (Fin cfg.rxAtoms)

/-- Joint three-block real Hilbert state `(Q, φ, ψ)` for SIM-assisted HMIMO optimization. -/
abbrev SimState (cfg : SimConfig) :=
  Optimization.BlockState (CovSpace cfg) (TxPhaseSpace cfg) (RxPhaseSpace cfg)

/-- Auxiliary recursive transmit prefix `W^{k+1} Φ^k W^k ⋯ Φ^1 W^1` on `k : ℕ`. -/
def txPrefixAux (cfg : SimConfig) (φ : TxPhaseSpace cfg) :
    ℕ → Matrix (Fin cfg.txAtoms) (Fin cfg.txAntennas) ℂ
  | 0 => txInputDiffMat cfg
  | k + 1 =>
    if h : k < cfg.txLayers then
      txInterDiffMat cfg * Matrix.diagonal (φ ⟨k, h⟩).ofLp * txPrefixAux cfg φ k
    else
      txPrefixAux cfg φ k

/-- Base case `txPrefixAux cfg φ 0 = txInputDiffMat cfg`. -/
@[simp] theorem txPrefixAux_zero (cfg : SimConfig) (φ : TxPhaseSpace cfg) :
    txPrefixAux cfg φ 0 = txInputDiffMat cfg := rfl

/-- Step formula for `txPrefixAux` when `k < cfg.txLayers`. -/
theorem txPrefixAux_succ_of_lt (cfg : SimConfig) (φ : TxPhaseSpace cfg) {k : ℕ}
    (hk : k < cfg.txLayers) :
    txPrefixAux cfg φ (k + 1) =
      txInterDiffMat cfg * Matrix.diagonal (φ ⟨k, hk⟩).ofLp * txPrefixAux cfg φ k := by
  rw [txPrefixAux, dite_eq_left hk]

/-- Stabilization of `txPrefixAux` once `cfg.txLayers ≤ k`. -/
theorem txPrefixAux_succ_of_le (cfg : SimConfig) (φ : TxPhaseSpace cfg) {k : ℕ}
    (hk : cfg.txLayers ≤ k) :
    txPrefixAux cfg φ (k + 1) = txPrefixAux cfg φ k := by
  rw [txPrefixAux, dite_eq_right (not_lt.mpr hk)]

/-- Auxiliary transmit suffix `Φ^L W^L ⋯ Φ^{m+1} W^{m+1}` covering layers `≥ m`. -/
def txSuffixAbove (cfg : SimConfig) (φ : TxPhaseSpace cfg) (m : ℕ) :
    Matrix (Fin cfg.txAtoms) (Fin cfg.txAtoms) ℂ :=
  if h : m < cfg.txLayers then
    txSuffixAbove cfg φ (m + 1) * Matrix.diagonal (φ ⟨m, h⟩).ofLp * txInterDiffMat cfg
  else 1
termination_by cfg.txLayers - m

/-- Base case `txSuffixAbove cfg φ m = 1` when `cfg.txLayers ≤ m`. -/
theorem txSuffixAbove_eq_one_of_le (cfg : SimConfig) (φ : TxPhaseSpace cfg) {m : ℕ}
    (hm : cfg.txLayers ≤ m) : txSuffixAbove cfg φ m = 1 := by
  rw [txSuffixAbove, dite_eq_right (not_lt.mpr hm)]

/-- Step formula for `txSuffixAbove` when `m < cfg.txLayers`. -/
theorem txSuffixAbove_of_lt (cfg : SimConfig) (φ : TxPhaseSpace cfg) {m : ℕ}
    (hm : m < cfg.txLayers) :
    txSuffixAbove cfg φ m =
      txSuffixAbove cfg φ (m + 1) * Matrix.diagonal (φ ⟨m, hm⟩).ofLp * txInterDiffMat cfg := by
  rw [txSuffixAbove, dite_eq_left hm]

/-- Transmit SIM prefix strictly preceding phase layer `l`. -/
def txPrefix (cfg : SimConfig) (φ : TxPhaseSpace cfg) (l : Fin cfg.txLayers) :
    Matrix (Fin cfg.txAtoms) (Fin cfg.txAntennas) ℂ :=
  txPrefixAux cfg φ l.val

/-- Transmit SIM suffix strictly following phase layer `l`. -/
def txSuffix (cfg : SimConfig) (φ : TxPhaseSpace cfg) (l : Fin cfg.txLayers) :
    Matrix (Fin cfg.txAtoms) (Fin cfg.txAtoms) ℂ :=
  txSuffixAbove cfg φ (l.val + 1)

/-- Definitional unfolding of `txPrefix`. -/
theorem txPrefix_def (cfg : SimConfig) (φ : TxPhaseSpace cfg) (l : Fin cfg.txLayers) :
    txPrefix cfg φ l = txPrefixAux cfg φ l.val := rfl
/-- Definitional unfolding of `txSuffix`. -/
theorem txSuffix_def (cfg : SimConfig) (φ : TxPhaseSpace cfg) (l : Fin cfg.txLayers) :
    txSuffix cfg φ l = txSuffixAbove cfg φ (l.val + 1) := rfl
/-- First-layer transmit prefix equals `txInputDiffMat cfg`. -/
theorem txPrefix_zero (cfg : SimConfig) (φ : TxPhaseSpace cfg) (hL : 0 < cfg.txLayers) :
    txPrefix cfg φ ⟨0, hL⟩ = txInputDiffMat cfg := rfl
/-- Step recurrence for `txPrefix`. -/
theorem txPrefix_succ (cfg : SimConfig) (φ : TxPhaseSpace cfg) {l : ℕ}
    (hl : l + 1 < cfg.txLayers) :
    txPrefix cfg φ ⟨l + 1, hl⟩ =
      txInterDiffMat cfg * Matrix.diagonal (φ ⟨l, Nat.lt_of_succ_lt hl⟩).ofLp *
        txPrefix cfg φ ⟨l, Nat.lt_of_succ_lt hl⟩ :=
  txPrefixAux_succ_of_lt cfg φ (Nat.lt_of_succ_lt hl)
/-- Last-layer transmit suffix equals `1`. -/
theorem txSuffix_last (cfg : SimConfig) (φ : TxPhaseSpace cfg) (hL : 0 < cfg.txLayers) :
    txSuffix cfg φ ⟨cfg.txLayers - 1, Nat.sub_lt hL Nat.zero_lt_one⟩ = 1 := by
  simp only [txSuffix_def]
  exact txSuffixAbove_eq_one_of_le cfg φ (by omega)
/-- Step recurrence for `txSuffix`. -/
theorem txSuffix_of_lt (cfg : SimConfig) (φ : TxPhaseSpace cfg) {l : ℕ}
    (hl : l + 1 < cfg.txLayers) :
    txSuffix cfg φ ⟨l, Nat.lt_of_succ_lt hl⟩ =
      txSuffix cfg φ ⟨l + 1, hl⟩ * Matrix.diagonal (φ ⟨l + 1, hl⟩).ofLp * txInterDiffMat cfg :=
  txSuffixAbove_of_lt cfg φ hl
/-- End-to-end transmitter SIM precoding matrix `P = Φ^L W^L ⋯ Φ^1 W^1` (`0` if `L = 0`). -/
def txSimMat (cfg : SimConfig) (φ : TxPhaseSpace cfg) :
    Matrix (Fin cfg.txAtoms) (Fin cfg.txAntennas) ℂ :=
  if h : 0 < cfg.txLayers then
    Matrix.diagonal (φ ⟨cfg.txLayers - 1, Nat.sub_lt h Nat.zero_lt_one⟩).ofLp *
      txPrefixAux cfg φ (cfg.txLayers - 1)
  else 0
/-- Definitional unfolding of `txSimMat`. -/
theorem txSimMat_def (cfg : SimConfig) (φ : TxPhaseSpace cfg) :
    txSimMat cfg φ =
      if h : 0 < cfg.txLayers then
        Matrix.diagonal (φ ⟨cfg.txLayers - 1, Nat.sub_lt h Nat.zero_lt_one⟩).ofLp *
          txPrefixAux cfg φ (cfg.txLayers - 1)
      else 0 := rfl
/-- Evaluation of `txSimMat` when `0 < cfg.txLayers`. -/
theorem txSimMat_of_pos (cfg : SimConfig) (φ : TxPhaseSpace cfg) (hL : 0 < cfg.txLayers) :
    txSimMat cfg φ =
      Matrix.diagonal (φ ⟨cfg.txLayers - 1, Nat.sub_lt hL Nat.zero_lt_one⟩).ofLp *
        txPrefixAux cfg φ (cfg.txLayers - 1) := by
  rw [txSimMat_def, dite_eq_left hL]
/-- Degenerate evaluation `txSimMat cfg φ = 0` when `cfg.txLayers = 0`. -/
theorem txSimMat_eq_zero_of_txLayers_eq_zero (cfg : SimConfig) (φ : TxPhaseSpace cfg)
    (hL : cfg.txLayers = 0) : txSimMat cfg φ = 0 := by
  rw [txSimMat_def, dite_eq_right (by omega)]
private lemma txSuffixAbove_mul_diag_mul_txPrefixAux (cfg : SimConfig) (φ : TxPhaseSpace cfg)
    {k : ℕ} (hk : k < cfg.txLayers) :
    txSuffixAbove cfg φ (k + 1) * Matrix.diagonal (φ ⟨k, hk⟩).ofLp * txPrefixAux cfg φ k =
      txSimMat cfg φ := by
  have hL : 0 < cfg.txLayers := Nat.zero_lt_of_lt hk
  by_cases htop : k = cfg.txLayers - 1
  · subst htop
    rw [txSuffixAbove_eq_one_of_le cfg φ (by omega), Matrix.one_mul, txSimMat_of_pos cfg φ hL]
  · have hk1 : k + 1 < cfg.txLayers := by omega
    have ih := txSuffixAbove_mul_diag_mul_txPrefixAux cfg φ hk1
    rw [← ih, txPrefixAux_succ_of_lt cfg φ hk, txSuffixAbove_of_lt cfg φ hk1]
    simp only [Matrix.mul_assoc]
termination_by cfg.txLayers - 1 - k
/-- Exact factorization of `txSimMat` around any layer `l`. -/
theorem txSimMat_eq_suffix_mul_diagonal_mul_prefix (cfg : SimConfig) (φ : TxPhaseSpace cfg)
    (l : Fin cfg.txLayers) :
    txSimMat cfg φ =
      txSuffix cfg φ l * Matrix.diagonal (φ l).ofLp * txPrefix cfg φ l := by
  simpa [txSuffix_def, txPrefix_def] using
    (txSuffixAbove_mul_diag_mul_txPrefixAux cfg φ l.isLt).symm

/-- Auxiliary recursive receive prefix `U^1 Ψ^1 ⋯ Ψ^k U^{k+1}` on `k : ℕ`. -/
def rxPrefixAux (cfg : SimConfig) (ψ : RxPhaseSpace cfg) :
    ℕ → Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAtoms) ℂ
  | 0 => rxOutputDiffMat cfg
  | k + 1 =>
    if h : k < cfg.rxLayers then
      rxPrefixAux cfg ψ k * Matrix.diagonal (ψ ⟨k, h⟩).ofLp * rxInterDiffMat cfg
    else
      rxPrefixAux cfg ψ k
/-- Base case `rxPrefixAux cfg ψ 0 = rxOutputDiffMat cfg`. -/
@[simp] theorem rxPrefixAux_zero (cfg : SimConfig) (ψ : RxPhaseSpace cfg) :
    rxPrefixAux cfg ψ 0 = rxOutputDiffMat cfg := rfl
/-- Step formula for `rxPrefixAux` when `k < cfg.rxLayers`. -/
theorem rxPrefixAux_succ_of_lt (cfg : SimConfig) (ψ : RxPhaseSpace cfg) {k : ℕ}
    (hk : k < cfg.rxLayers) :
    rxPrefixAux cfg ψ (k + 1) =
      rxPrefixAux cfg ψ k * Matrix.diagonal (ψ ⟨k, hk⟩).ofLp * rxInterDiffMat cfg := by
  rw [rxPrefixAux, dite_eq_left hk]
/-- Stabilization of `rxPrefixAux` once `cfg.rxLayers ≤ k`. -/
theorem rxPrefixAux_succ_of_le (cfg : SimConfig) (ψ : RxPhaseSpace cfg) {k : ℕ}
    (hk : cfg.rxLayers ≤ k) :
    rxPrefixAux cfg ψ (k + 1) = rxPrefixAux cfg ψ k := by
  rw [rxPrefixAux, dite_eq_right (not_lt.mpr hk)]
/-- Auxiliary receive suffix `U^{m+1} Ψ^{m+1} ⋯ U^K Ψ^K` covering layers `≥ m`. -/
def rxSuffixAbove (cfg : SimConfig) (ψ : RxPhaseSpace cfg) (m : ℕ) :
    Matrix (Fin cfg.rxAtoms) (Fin cfg.rxAtoms) ℂ :=
  if h : m < cfg.rxLayers then
    rxInterDiffMat cfg * Matrix.diagonal (ψ ⟨m, h⟩).ofLp * rxSuffixAbove cfg ψ (m + 1)
  else 1
termination_by cfg.rxLayers - m
/-- Base case `rxSuffixAbove cfg ψ m = 1` when `cfg.rxLayers ≤ m`. -/
theorem rxSuffixAbove_eq_one_of_le (cfg : SimConfig) (ψ : RxPhaseSpace cfg) {m : ℕ}
    (hm : cfg.rxLayers ≤ m) : rxSuffixAbove cfg ψ m = 1 := by
  rw [rxSuffixAbove, dite_eq_right (not_lt.mpr hm)]
/-- Step formula for `rxSuffixAbove` when `m < cfg.rxLayers`. -/
theorem rxSuffixAbove_of_lt (cfg : SimConfig) (ψ : RxPhaseSpace cfg) {m : ℕ}
    (hm : m < cfg.rxLayers) :
    rxSuffixAbove cfg ψ m =
      rxInterDiffMat cfg * Matrix.diagonal (ψ ⟨m, hm⟩).ofLp * rxSuffixAbove cfg ψ (m + 1) := by
  rw [rxSuffixAbove, dite_eq_left hm]
/-- Receive SIM prefix strictly preceding phase layer `k`. -/
def rxPrefix (cfg : SimConfig) (ψ : RxPhaseSpace cfg) (k : Fin cfg.rxLayers) :
    Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAtoms) ℂ :=
  rxPrefixAux cfg ψ k.val
/-- Receive SIM suffix strictly following phase layer `k`. -/
def rxSuffix (cfg : SimConfig) (ψ : RxPhaseSpace cfg) (k : Fin cfg.rxLayers) :
    Matrix (Fin cfg.rxAtoms) (Fin cfg.rxAtoms) ℂ :=
  rxSuffixAbove cfg ψ (k.val + 1)
/-- Definitional unfolding of `rxPrefix`. -/
theorem rxPrefix_def (cfg : SimConfig) (ψ : RxPhaseSpace cfg) (k : Fin cfg.rxLayers) :
    rxPrefix cfg ψ k = rxPrefixAux cfg ψ k.val := rfl
/-- Definitional unfolding of `rxSuffix`. -/
theorem rxSuffix_def (cfg : SimConfig) (ψ : RxPhaseSpace cfg) (k : Fin cfg.rxLayers) :
    rxSuffix cfg ψ k = rxSuffixAbove cfg ψ (k.val + 1) := rfl
/-- First-layer receive prefix equals `rxOutputDiffMat cfg`. -/
theorem rxPrefix_zero (cfg : SimConfig) (ψ : RxPhaseSpace cfg) (hK : 0 < cfg.rxLayers) :
    rxPrefix cfg ψ ⟨0, hK⟩ = rxOutputDiffMat cfg := rfl
/-- Step recurrence for `rxPrefix`. -/
theorem rxPrefix_succ (cfg : SimConfig) (ψ : RxPhaseSpace cfg) {k : ℕ}
    (hk : k + 1 < cfg.rxLayers) :
    rxPrefix cfg ψ ⟨k + 1, hk⟩ =
      rxPrefix cfg ψ ⟨k, Nat.lt_of_succ_lt hk⟩ *
        Matrix.diagonal (ψ ⟨k, Nat.lt_of_succ_lt hk⟩).ofLp * rxInterDiffMat cfg :=
  rxPrefixAux_succ_of_lt cfg ψ (Nat.lt_of_succ_lt hk)
/-- Last-layer receive suffix equals `1`. -/
theorem rxSuffix_last (cfg : SimConfig) (ψ : RxPhaseSpace cfg) (hK : 0 < cfg.rxLayers) :
    rxSuffix cfg ψ ⟨cfg.rxLayers - 1, Nat.sub_lt hK Nat.zero_lt_one⟩ = 1 := by
  simp only [rxSuffix_def]
  exact rxSuffixAbove_eq_one_of_le cfg ψ (by omega)
/-- Step recurrence for `rxSuffix`. -/
theorem rxSuffix_of_lt (cfg : SimConfig) (ψ : RxPhaseSpace cfg) {k : ℕ}
    (hk : k + 1 < cfg.rxLayers) :
    rxSuffix cfg ψ ⟨k, Nat.lt_of_succ_lt hk⟩ =
      rxInterDiffMat cfg * Matrix.diagonal (ψ ⟨k + 1, hk⟩).ofLp *
        rxSuffix cfg ψ ⟨k + 1, hk⟩ :=
  rxSuffixAbove_of_lt cfg ψ hk
/-- End-to-end receiver SIM combining matrix `Z = U^1 Ψ^1 ⋯ U^K Ψ^K` (`0` if `K = 0`). -/
def rxSimMat (cfg : SimConfig) (ψ : RxPhaseSpace cfg) :
    Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAtoms) ℂ :=
  if h : 0 < cfg.rxLayers then
    rxPrefixAux cfg ψ (cfg.rxLayers - 1) *
      Matrix.diagonal (ψ ⟨cfg.rxLayers - 1, Nat.sub_lt h Nat.zero_lt_one⟩).ofLp
  else 0
/-- Definitional unfolding of `rxSimMat`. -/
theorem rxSimMat_def (cfg : SimConfig) (ψ : RxPhaseSpace cfg) :
    rxSimMat cfg ψ =
      if h : 0 < cfg.rxLayers then
        rxPrefixAux cfg ψ (cfg.rxLayers - 1) *
          Matrix.diagonal (ψ ⟨cfg.rxLayers - 1, Nat.sub_lt h Nat.zero_lt_one⟩).ofLp
      else 0 := rfl
/-- Evaluation of `rxSimMat` when `0 < cfg.rxLayers`. -/
theorem rxSimMat_of_pos (cfg : SimConfig) (ψ : RxPhaseSpace cfg) (hK : 0 < cfg.rxLayers) :
    rxSimMat cfg ψ =
      rxPrefixAux cfg ψ (cfg.rxLayers - 1) *
        Matrix.diagonal (ψ ⟨cfg.rxLayers - 1, Nat.sub_lt hK Nat.zero_lt_one⟩).ofLp := by
  rw [rxSimMat_def, dite_eq_left hK]
/-- Degenerate evaluation `rxSimMat cfg ψ = 0` when `cfg.rxLayers = 0`. -/
theorem rxSimMat_eq_zero_of_rxLayers_eq_zero (cfg : SimConfig) (ψ : RxPhaseSpace cfg)
    (hK : cfg.rxLayers = 0) : rxSimMat cfg ψ = 0 := by
  rw [rxSimMat_def, dite_eq_right (by omega)]
private lemma rxPrefixAux_mul_diag_mul_rxSuffixAbove (cfg : SimConfig) (ψ : RxPhaseSpace cfg)
    {k : ℕ} (hk : k < cfg.rxLayers) :
    rxPrefixAux cfg ψ k * Matrix.diagonal (ψ ⟨k, hk⟩).ofLp * rxSuffixAbove cfg ψ (k + 1) =
      rxSimMat cfg ψ := by
  have hK : 0 < cfg.rxLayers := Nat.zero_lt_of_lt hk
  by_cases htop : k = cfg.rxLayers - 1
  · subst htop
    rw [rxSuffixAbove_eq_one_of_le cfg ψ (by omega), Matrix.mul_one, rxSimMat_of_pos cfg ψ hK]
  · have hk1 : k + 1 < cfg.rxLayers := by omega
    have ih := rxPrefixAux_mul_diag_mul_rxSuffixAbove cfg ψ hk1
    rw [← ih, rxPrefixAux_succ_of_lt cfg ψ hk, rxSuffixAbove_of_lt cfg ψ hk1]
    simp only [Matrix.mul_assoc]
termination_by cfg.rxLayers - 1 - k
/-- Exact factorization of `rxSimMat` around any layer `k`. -/
theorem rxSimMat_eq_prefix_mul_diagonal_mul_suffix (cfg : SimConfig) (ψ : RxPhaseSpace cfg)
    (k : Fin cfg.rxLayers) :
    rxSimMat cfg ψ =
      rxPrefix cfg ψ k * Matrix.diagonal (ψ k).ofLp * rxSuffix cfg ψ k := by
  simpa [rxPrefix_def, rxSuffix_def] using
    (rxPrefixAux_mul_diag_mul_rxSuffixAbove cfg ψ k.isLt).symm

end DiffractionAndCascades

/-! ### 4. Spatial Correlation Matrices, Channel, Objective, and Feasible Sets -/

section ChannelAndOptimization

/-- Transmit spatial correlation matrix `R_T` with entries `Real.sinc (2 π r_{m,m'} / λ)`. -/
def txCorrMat (cfg : SimConfig) : Matrix (Fin cfg.txAtoms) (Fin cfg.txAtoms) ℂ :=
  Matrix.of fun m m' ↦ (Real.sinc (2 * Real.pi * txIntraDist cfg m m' / cfg.wavelength) : ℂ)
/-- Receive spatial correlation matrix `R_R` with entries `Real.sinc (2 π t_{n',n} / λ)`. -/
def rxCorrMat (cfg : SimConfig) : Matrix (Fin cfg.rxAtoms) (Fin cfg.rxAtoms) ℂ :=
  Matrix.of fun n' n ↦ (Real.sinc (2 * Real.pi * rxIntraDist cfg n' n / cfg.wavelength) : ℂ)
/-- Definitional unfolding of `txCorrMat`. -/
theorem txCorrMat_def (cfg : SimConfig) :
    txCorrMat cfg = Matrix.of fun m m' ↦
      (Real.sinc (2 * Real.pi * txIntraDist cfg m m' / cfg.wavelength) : ℂ) := rfl
/-- Entrywise formula for `txCorrMat`. -/
@[simp, grind =] theorem txCorrMat_apply (cfg : SimConfig) (m m' : Fin cfg.txAtoms) :
    txCorrMat cfg m m' =
      (Real.sinc (2 * Real.pi * txIntraDist cfg m m' / cfg.wavelength) : ℂ) := rfl
/-- Definitional unfolding of `rxCorrMat`. -/
theorem rxCorrMat_def (cfg : SimConfig) :
    rxCorrMat cfg = Matrix.of fun n' n ↦
      (Real.sinc (2 * Real.pi * rxIntraDist cfg n' n / cfg.wavelength) : ℂ) := rfl
/-- Entrywise formula for `rxCorrMat`. -/
@[simp, grind =] theorem rxCorrMat_apply (cfg : SimConfig) (n' n : Fin cfg.rxAtoms) :
    rxCorrMat cfg n' n =
      (Real.sinc (2 * Real.pi * rxIntraDist cfg n' n / cfg.wavelength) : ℂ) := rfl
/-- Hermiticity of `txCorrMat cfg`. -/
theorem txCorrMat_isHermitian (cfg : SimConfig) : (txCorrMat cfg).IsHermitian := by
  ext m m'; simp [Matrix.conjTranspose_apply, txIntraDist_comm cfg m' m]
/-- Hermiticity of `rxCorrMat cfg`. -/
theorem rxCorrMat_isHermitian (cfg : SimConfig) : (rxCorrMat cfg).IsHermitian := by
  ext n' n; simp [Matrix.conjTranspose_apply, rxIntraDist_comm cfg n n']
/-- Unit diagonal entries of `txCorrMat`. -/
theorem txCorrMat_diag (cfg : SimConfig) (m : Fin cfg.txAtoms) :
    txCorrMat cfg m m = 1 := by simp
/-- Unit diagonal entries of `rxCorrMat`. -/
theorem rxCorrMat_diag (cfg : SimConfig) (n : Fin cfg.rxAtoms) :
    rxCorrMat cfg n n = 1 := by simp

/-- Vanishing of `txCorrMat cfg m m'` when `txIntraDist cfg m m' = cfg.wavelength / 2`. -/
theorem txCorrMat_eq_zero_of_intraDist_eq {cfg : SimConfig} (hwl : cfg.wavelength ≠ 0)
    {m m' : Fin cfg.txAtoms} (hd : txIntraDist cfg m m' = cfg.wavelength / 2) :
    txCorrMat cfg m m' = 0 := by
  rw [txCorrMat_apply, hd]
  have harg : 2 * Real.pi * (cfg.wavelength / 2) / cfg.wavelength = Real.pi := by field_simp [hwl]
  rw [harg, Real.sinc_pi, Complex.ofReal_zero]

/-- Vanishing of `rxCorrMat cfg n' n` when `rxIntraDist cfg n' n = cfg.wavelength / 2`. -/
theorem rxCorrMat_eq_zero_of_intraDist_eq {cfg : SimConfig} (hwl : cfg.wavelength ≠ 0)
    {n' n : Fin cfg.rxAtoms} (hd : rxIntraDist cfg n' n = cfg.wavelength / 2) :
    rxCorrMat cfg n' n = 0 := by
  rw [rxCorrMat_apply, hd]
  have harg : 2 * Real.pi * (cfg.wavelength / 2) / cfg.wavelength = Real.pi := by field_simp [hwl]
  rw [harg, Real.sinc_pi, Complex.ofReal_zero]

/-- Vanishing of `txCorrMat` between adjacent transmit meta-atoms at half-wavelength spacing. -/
theorem txCorrMat_eq_zero_of_half_wavelength {cfg : SimConfig} (hwl : cfg.wavelength ≠ 0)
    (hs : cfg.txSpacing = cfg.wavelength / 2) {m m' : Fin cfg.txAtoms}
    (hadj : ((txAtomZ cfg m : ℝ) - (txAtomZ cfg m' : ℝ)) ^ 2 +
      ((txAtomX cfg m : ℝ) - (txAtomX cfg m' : ℝ)) ^ 2 = 1) :
    txCorrMat cfg m m' = 0 := by
  refine txCorrMat_eq_zero_of_intraDist_eq hwl ?_
  rw [txIntraDist_def, hadj, Real.sqrt_one, mul_one, hs]

/-- Vanishing of `rxCorrMat` between adjacent receive meta-atoms at half-wavelength spacing. -/
theorem rxCorrMat_eq_zero_of_half_wavelength {cfg : SimConfig} (hwl : cfg.wavelength ≠ 0)
    (hs : cfg.rxSpacing = cfg.wavelength / 2) {n' n : Fin cfg.rxAtoms}
    (hadj : ((rxAtomX cfg n' : ℝ) - (rxAtomX cfg n : ℝ)) ^ 2 +
      ((rxAtomZ cfg n' : ℝ) - (rxAtomZ cfg n : ℝ)) ^ 2 = 1) :
    rxCorrMat cfg n' n = 0 := by
  refine rxCorrMat_eq_zero_of_intraDist_eq hwl ?_
  rw [rxIntraDist_def, hadj, Real.sqrt_one, mul_one, hs]

/-- Kronecker-correlated HMIMO channel `G = R_R^{1/2} * G̃ * R_T^{1/2}`. -/
def hmimoChannel (cfg : SimConfig) (Gtilde : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) :
    Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ :=
  CFC.sqrt (rxCorrMat cfg) * Gtilde * CFC.sqrt (txCorrMat cfg)

/-- Definitional unfolding of `hmimoChannel`. -/
theorem hmimoChannel_def (cfg : SimConfig)
    (Gtilde : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) :
    hmimoChannel cfg Gtilde = CFC.sqrt (rxCorrMat cfg) * Gtilde * CFC.sqrt (txCorrMat cfg) := rfl

/-- Hermiticity of `CFC.sqrt (txCorrMat cfg)`. -/
theorem isHermitian_cfcSqrt_txCorrMat (cfg : SimConfig) :
    (CFC.sqrt (txCorrMat cfg)).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (txCorrMat cfg))).isHermitian

/-- Hermiticity of `CFC.sqrt (rxCorrMat cfg)`. -/
theorem isHermitian_cfcSqrt_rxCorrMat (cfg : SimConfig) :
    (CFC.sqrt (rxCorrMat cfg)).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (rxCorrMat cfg))).isHermitian

/-- Square-root recovery `CFC.sqrt (txCorrMat cfg) * CFC.sqrt (txCorrMat cfg) = txCorrMat cfg`. -/
theorem cfcSqrt_txCorrMat_mul_self {cfg : SimConfig} (hR : (txCorrMat cfg).PosSemidef) :
    CFC.sqrt (txCorrMat cfg) * CFC.sqrt (txCorrMat cfg) = txCorrMat cfg :=
  CFC.sqrt_mul_sqrt_self (txCorrMat cfg) hR.nonneg

/-- Square-root recovery `CFC.sqrt (rxCorrMat cfg) * CFC.sqrt (rxCorrMat cfg) = rxCorrMat cfg`. -/
theorem cfcSqrt_rxCorrMat_mul_self {cfg : SimConfig} (hR : (rxCorrMat cfg).PosSemidef) :
    CFC.sqrt (rxCorrMat cfg) * CFC.sqrt (rxCorrMat cfg) = rxCorrMat cfg :=
  CFC.sqrt_mul_sqrt_self (rxCorrMat cfg) hR.nonneg

/-- Transmit-side square-root recovery for `hmimoChannel cfg Gtilde * (hmimoChannel cfg
Gtilde)ᴴ`. -/
theorem hmimoChannel_mul_conjTranspose_eq {cfg : SimConfig} (hT : (txCorrMat cfg).PosSemidef)
    (Gtilde : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) :
    hmimoChannel cfg Gtilde * (hmimoChannel cfg Gtilde)ᴴ =
      CFC.sqrt (rxCorrMat cfg) * Gtilde * txCorrMat cfg * Gtildeᴴ * CFC.sqrt (rxCorrMat cfg) := by
  rw [hmimoChannel_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (isHermitian_cfcSqrt_txCorrMat cfg).eq, (isHermitian_cfcSqrt_rxCorrMat cfg).eq]
  have hassoc :
      CFC.sqrt (rxCorrMat cfg) * Gtilde * CFC.sqrt (txCorrMat cfg) *
          (CFC.sqrt (txCorrMat cfg) * (Gtildeᴴ * CFC.sqrt (rxCorrMat cfg))) =
        CFC.sqrt (rxCorrMat cfg) * Gtilde *
          (CFC.sqrt (txCorrMat cfg) * CFC.sqrt (txCorrMat cfg)) *
          Gtildeᴴ * CFC.sqrt (rxCorrMat cfg) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, cfcSqrt_txCorrMat_mul_self hT]

/-- Receive-side square-root recovery for `(hmimoChannel cfg Gtilde)ᴴ * hmimoChannel cfg Gtilde`. -/
theorem conjTranspose_hmimoChannel_mul_eq {cfg : SimConfig} (hR : (rxCorrMat cfg).PosSemidef)
    (Gtilde : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) :
    (hmimoChannel cfg Gtilde)ᴴ * hmimoChannel cfg Gtilde =
      CFC.sqrt (txCorrMat cfg) * Gtildeᴴ * rxCorrMat cfg * Gtilde * CFC.sqrt (txCorrMat cfg) := by
  rw [hmimoChannel_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (isHermitian_cfcSqrt_txCorrMat cfg).eq, (isHermitian_cfcSqrt_rxCorrMat cfg).eq]
  have hassoc :
      CFC.sqrt (txCorrMat cfg) * (Gtildeᴴ * CFC.sqrt (rxCorrMat cfg)) *
          (CFC.sqrt (rxCorrMat cfg) * Gtilde * CFC.sqrt (txCorrMat cfg)) =
        CFC.sqrt (txCorrMat cfg) * Gtildeᴴ *
          (CFC.sqrt (rxCorrMat cfg) * CFC.sqrt (rxCorrMat cfg)) *
          Gtilde * CFC.sqrt (txCorrMat cfg) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, cfcSqrt_rxCorrMat_mul_self hR]

/-- End-to-end effective MIMO channel `H = Z * G * P`. -/
def endToEndChannel (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    Matrix (Fin cfg.rxAntennas) (Fin cfg.txAntennas) ℂ :=
  rxSimMat cfg ψ * G * txSimMat cfg φ
/-- Noise-normalized end-to-end channel `Hbar = N_0^{-1/2} H`. -/
def normalizedChannel (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    Matrix (Fin cfg.rxAntennas) (Fin cfg.txAntennas) ℂ :=
  ((Real.sqrt cfg.noiseVar)⁻¹ : ℂ) • endToEndChannel cfg G φ ψ
/-- Shifted-Gram resolvent kernel `K = (I + Hbar * Q * Hbarᴴ)⁻¹`. -/
def gramKernel (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    Matrix (Fin cfg.rxAntennas) (Fin cfg.rxAntennas) ℂ :=
  (1 + normalizedChannel cfg G φ ψ * Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ)⁻¹
/-- Natural-logarithm optimization objective `f(Q, φ, ψ) = ln Re det (I + Hbar * Q * Hbarᴴ)`. -/
def objFn (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) : ℝ :=
  Real.log (Complex.re
    (1 + normalizedChannel cfg G φ ψ * Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ).det)
/-- Base-2 achievable rate `R(Q, φ, ψ) = f(Q, φ, ψ) / ln 2` in bit/s/Hz. -/
def achievableRate (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) : ℝ :=
  objFn cfg G Q φ ψ / Real.log 2
/-- Optimization objective `objFn` evaluated on a bundled three-block state `x : SimState cfg`. -/
def objFnState (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (x : SimState cfg) : ℝ :=
  objFn cfg G (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x)
/-- Achievable rate `achievableRate` evaluated on a bundled state `x : SimState cfg`. -/
def achievableRateState (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (x : SimState cfg) : ℝ :=
  achievableRate cfg G (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x)
/-- Definitional unfolding of `endToEndChannel`. -/
theorem endToEndChannel_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    endToEndChannel cfg G φ ψ = rxSimMat cfg ψ * G * txSimMat cfg φ := rfl
/-- Definitional unfolding of `normalizedChannel`. -/
theorem normalizedChannel_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    normalizedChannel cfg G φ ψ =
      ((Real.sqrt cfg.noiseVar)⁻¹ : ℂ) • endToEndChannel cfg G φ ψ := rfl
/-- Definitional unfolding of `gramKernel`. -/
theorem gramKernel_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    gramKernel cfg G Q φ ψ =
      (1 + normalizedChannel cfg G φ ψ * Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ)⁻¹ := rfl
/-- Definitional unfolding of `objFn`. -/
theorem objFn_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    objFn cfg G Q φ ψ = Real.log (Complex.re
      (1 + normalizedChannel cfg G φ ψ * Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ).det) :=
  rfl
/-- Definitional unfolding of `achievableRate`. -/
theorem achievableRate_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (Q : CovSpace cfg) (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    achievableRate cfg G Q φ ψ = objFn cfg G Q φ ψ / Real.log 2 := rfl
/-- Definitional unfolding of `objFnState`. -/
theorem objFnState_def (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    (x : SimState cfg) :
    objFnState cfg G x =
      objFn cfg G (Optimization.block₁ x) (Optimization.block₂ x) (Optimization.block₃ x) := rfl
/-- Definitional unfolding of `achievableRateState`. -/
theorem achievableRateState_def (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (x : SimState cfg) :
    achievableRateState cfg G x =
      achievableRate cfg G (Optimization.block₁ x) (Optimization.block₂ x)
        (Optimization.block₃ x) := rfl
/-- Evaluation of `objFnState` at `Optimization.mkBlock Q φ ψ`. -/
@[simp] theorem objFnState_mkBlock (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (Q : CovSpace cfg)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    objFnState cfg G (Optimization.mkBlock Q φ ψ) = objFn cfg G Q φ ψ := rfl
/-- Evaluation of `achievableRateState` at `Optimization.mkBlock Q φ ψ`. -/
@[simp] theorem achievableRateState_mkBlock (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (Q : CovSpace cfg)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    achievableRateState cfg G (Optimization.mkBlock Q φ ψ) = achievableRate cfg G Q φ ψ := rfl

/-- Relating `normalizedChannel` Gram product to `(1 / N_0) • H * Q * Hᴴ` for `0 ≤ N_0`. -/
theorem normalizedChannel_mul_conjTranspose_eq {cfg : SimConfig} (hN : 0 ≤ cfg.noiseVar)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) (Q : CovSpace cfg)
    (φ : TxPhaseSpace cfg) (ψ : RxPhaseSpace cfg) :
    normalizedChannel cfg G φ ψ * Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ =
      ((cfg.noiseVar⁻¹ : ℝ) : ℂ) •
        (endToEndChannel cfg G φ ψ * Q.toMatrix * (endToEndChannel cfg G φ ψ)ᴴ) := by
  rw [normalizedChannel_def, Matrix.conjTranspose_smul, Complex.star_def, ← Complex.ofReal_inv,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  norm_cast
  rw [← mul_inv, Real.mul_self_sqrt hN]

/-- Feasible set `𝒬 = {Q ∈ ℍ^{N_t} | Q ⪰ 0 ∧ Re tr(Q) ≤ P}` for transmit covariance. -/
def covFeasibleSet (cfg : SimConfig) : Set (CovSpace cfg) :=
  Optimization.hermTraceBallCone (Fin cfg.txAntennas) cfg.maxPower
/-- Feasible set `Φ` of unit-modulus transmit SIM phase-shift vectors across all `L` layers. -/
def txPhaseSet (cfg : SimConfig) : Set (TxPhaseSpace cfg) :=
  Optimization.layeredTorusSet (Fin cfg.txLayers) (Fin cfg.txAtoms)
/-- Feasible set `Ψ` of unit-modulus receive SIM phase-shift vectors across all `K` layers. -/
def rxPhaseSet (cfg : SimConfig) : Set (RxPhaseSpace cfg) :=
  Optimization.layeredTorusSet (Fin cfg.rxLayers) (Fin cfg.rxAtoms)
/-- Joint three-block feasible set `𝒬 × Φ × Ψ` inside `SimState cfg`. -/
def simFeasibleSet (cfg : SimConfig) : Set (SimState cfg) :=
  Optimization.blockProdSet (covFeasibleSet cfg) (txPhaseSet cfg) (rxPhaseSet cfg)

/-- Definitional unfolding of `covFeasibleSet`. -/
theorem covFeasibleSet_def (cfg : SimConfig) :
    covFeasibleSet cfg = Optimization.hermTraceBallCone (Fin cfg.txAntennas) cfg.maxPower := rfl
/-- Definitional unfolding of `txPhaseSet`. -/
theorem txPhaseSet_def (cfg : SimConfig) :
    txPhaseSet cfg = Optimization.layeredTorusSet (Fin cfg.txLayers) (Fin cfg.txAtoms) := rfl
/-- Definitional unfolding of `rxPhaseSet`. -/
theorem rxPhaseSet_def (cfg : SimConfig) :
    rxPhaseSet cfg = Optimization.layeredTorusSet (Fin cfg.rxLayers) (Fin cfg.rxAtoms) := rfl
/-- Definitional unfolding of `simFeasibleSet`. -/
theorem simFeasibleSet_def (cfg : SimConfig) :
    simFeasibleSet cfg =
      Optimization.blockProdSet (covFeasibleSet cfg) (txPhaseSet cfg) (rxPhaseSet cfg) := rfl

/-- Membership characterization for `covFeasibleSet`. -/
@[simp, grind =] theorem mem_covFeasibleSet_iff {cfg : SimConfig} {Q : CovSpace cfg} :
    Q ∈ covFeasibleSet cfg ↔ Q.toMatrix.PosSemidef ∧ (Q.toMatrix.trace).re ≤ cfg.maxPower :=
  Iff.rfl
/-- Membership characterization for `txPhaseSet`. -/
@[simp, grind =] theorem mem_txPhaseSet_iff {cfg : SimConfig} {φ : TxPhaseSpace cfg} :
    φ ∈ txPhaseSet cfg ↔ ∀ l m, ‖φ l m‖ = 1 := Iff.rfl
/-- Membership characterization for `rxPhaseSet`. -/
@[simp, grind =] theorem mem_rxPhaseSet_iff {cfg : SimConfig} {ψ : RxPhaseSpace cfg} :
    ψ ∈ rxPhaseSet cfg ↔ ∀ k n, ‖ψ k n‖ = 1 := Iff.rfl
/-- Membership characterization for `simFeasibleSet`. -/
@[simp, grind =] theorem mem_simFeasibleSet_iff {cfg : SimConfig} {x : SimState cfg} :
    x ∈ simFeasibleSet cfg ↔
      Optimization.block₁ x ∈ covFeasibleSet cfg ∧
      Optimization.block₂ x ∈ txPhaseSet cfg ∧
      Optimization.block₃ x ∈ rxPhaseSet cfg := Iff.rfl

/-- Convexity of `covFeasibleSet cfg`. -/
theorem convex_covFeasibleSet (cfg : SimConfig) : Convex ℝ (covFeasibleSet cfg) :=
  Optimization.convex_hermTraceBallCone (Fin cfg.txAntennas) cfg.maxPower
/-- Closedness of `covFeasibleSet cfg`. -/
theorem isClosed_covFeasibleSet (cfg : SimConfig) : IsClosed (covFeasibleSet cfg) :=
  Optimization.isClosed_hermTraceBallCone (Fin cfg.txAntennas) cfg.maxPower
/-- Compactness of `covFeasibleSet cfg`. -/
theorem isCompact_covFeasibleSet (cfg : SimConfig) : IsCompact (covFeasibleSet cfg) :=
  Optimization.isCompact_hermTraceBallCone (Fin cfg.txAntennas) cfg.maxPower
/-- Compactness of `txPhaseSet cfg`. -/
theorem isCompact_txPhaseSet (cfg : SimConfig) : IsCompact (txPhaseSet cfg) :=
  Optimization.isCompact_layeredTorusSet (Fin cfg.txLayers) (Fin cfg.txAtoms)
/-- Compactness of `rxPhaseSet cfg`. -/
theorem isCompact_rxPhaseSet (cfg : SimConfig) : IsCompact (rxPhaseSet cfg) :=
  Optimization.isCompact_layeredTorusSet (Fin cfg.rxLayers) (Fin cfg.rxAtoms)
/-- Compactness of `simFeasibleSet cfg`. -/
theorem isCompact_simFeasibleSet (cfg : SimConfig) : IsCompact (simFeasibleSet cfg) :=
  Optimization.isCompact_blockProdSet
    (isCompact_covFeasibleSet cfg) (isCompact_txPhaseSet cfg) (isCompact_rxPhaseSet cfg)
/-- Closedness of `simFeasibleSet cfg`. -/
theorem isClosed_simFeasibleSet (cfg : SimConfig) : IsClosed (simFeasibleSet cfg) :=
  (isCompact_simFeasibleSet cfg).isClosed
/-- Nonemptiness of `covFeasibleSet cfg` whenever `0 ≤ cfg.maxPower`. -/
theorem nonempty_covFeasibleSet {cfg : SimConfig} (hP : 0 ≤ cfg.maxPower) :
    (covFeasibleSet cfg).Nonempty :=
  (Optimization.hermTraceBallCone_nonempty_iff (Fin cfg.txAntennas) cfg.maxPower).mpr hP
/-- Nonemptiness of `txPhaseSet cfg`. -/
theorem nonempty_txPhaseSet (cfg : SimConfig) : (txPhaseSet cfg).Nonempty :=
  Optimization.nonempty_layeredTorusSet (Fin cfg.txLayers) (Fin cfg.txAtoms)
/-- Nonemptiness of `rxPhaseSet cfg`. -/
theorem nonempty_rxPhaseSet (cfg : SimConfig) : (rxPhaseSet cfg).Nonempty :=
  Optimization.nonempty_layeredTorusSet (Fin cfg.rxLayers) (Fin cfg.rxAtoms)
/-- Nonemptiness of `simFeasibleSet cfg` whenever `0 ≤ cfg.maxPower`. -/
theorem nonempty_simFeasibleSet {cfg : SimConfig} (hP : 0 ≤ cfg.maxPower) :
    (simFeasibleSet cfg).Nonempty := by
  obtain ⟨Q, hQ⟩ := nonempty_covFeasibleSet hP
  obtain ⟨φ, hφ⟩ := nonempty_txPhaseSet cfg
  obtain ⟨ψ, hψ⟩ := nonempty_rxPhaseSet cfg
  exact ⟨Optimization.mkBlock Q φ ψ, ⟨hQ, hφ, hψ⟩⟩

/-- Positive definiteness of `1 + Hbar * Q * Hbarᴴ` whenever `Q.toMatrix.PosSemidef`. -/
theorem posDef_one_add_gram (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    {Q : CovSpace cfg} (hQ : Q.toMatrix.PosSemidef) (φ : TxPhaseSpace cfg)
    (ψ : RxPhaseSpace cfg) :
    (1 + normalizedChannel cfg G φ ψ * Q.toMatrix * (normalizedChannel cfg G φ ψ)ᴴ).PosDef :=
  Matrix.posDef_one_add_mul_mul_conjTranspose (normalizedChannel cfg G φ ψ) hQ

/-- Positive definiteness of `gramKernel cfg G Q φ ψ` whenever `Q.toMatrix.PosSemidef`. -/
theorem posDef_gramKernel (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    {Q : CovSpace cfg} (hQ : Q.toMatrix.PosSemidef) (φ : TxPhaseSpace cfg)
    (ψ : RxPhaseSpace cfg) :
    (gramKernel cfg G Q φ ψ).PosDef :=
  (posDef_one_add_gram cfg G hQ φ ψ).inv

/-- Nonnegativity of `objFn cfg G Q φ ψ` whenever `Q.toMatrix.PosSemidef`. -/
theorem objFn_nonneg (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    {Q : CovSpace cfg} (hQ : Q.toMatrix.PosSemidef) (φ : TxPhaseSpace cfg)
    (ψ : RxPhaseSpace cfg) :
    0 ≤ objFn cfg G Q φ ψ :=
  Real.log_nonneg
    (Matrix.one_le_re_det_one_add_mul_mul_conjTranspose (normalizedChannel cfg G φ ψ) hQ)

/-- Nonnegativity of `achievableRate cfg G Q φ ψ` whenever `Q.toMatrix.PosSemidef`. -/
theorem achievableRate_nonneg (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    {Q : CovSpace cfg} (hQ : Q.toMatrix.PosSemidef) (φ : TxPhaseSpace cfg)
    (ψ : RxPhaseSpace cfg) :
    0 ≤ achievableRate cfg G Q φ ψ :=
  div_nonneg (objFn_nonneg cfg G hQ φ ψ) (Real.log_pos one_lt_two).le

/-- Nonnegativity of `objFnState cfg G x` for every feasible `x ∈ simFeasibleSet cfg`. -/
theorem objFnState_nonneg (cfg : SimConfig) (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ)
    {x : SimState cfg} (hx : x ∈ simFeasibleSet cfg) : 0 ≤ objFnState cfg G x :=
  objFn_nonneg cfg G hx.1.1 (Optimization.block₂ x) (Optimization.block₃ x)

/-- Nonnegativity of `achievableRateState cfg G x` for every feasible `x ∈ simFeasibleSet cfg`. -/
theorem achievableRateState_nonneg (cfg : SimConfig)
    (G : Matrix (Fin cfg.rxAtoms) (Fin cfg.txAtoms) ℂ) {x : SimState cfg}
    (hx : x ∈ simFeasibleSet cfg) : 0 ≤ achievableRateState cfg G x :=
  achievableRate_nonneg cfg G hx.1.1 (Optimization.block₂ x) (Optimization.block₃ x)

end ChannelAndOptimization

/-! ### 5. Intended-Domain Benchmark Configurations (`1×1` and `2×2` UPA) -/

section Benchmarks

/-- Minimal `1×1` single-layer, single-atom, single-antenna SIM configuration with unit
parameters. -/
def unitSimConfig : SimConfig where
  txLayers := 1; rxLayers := 1; txSide := 1; rxSide := 1; txAntennas := 1; rxAntennas := 1
  txSpacing := 1; rxSpacing := 1; txLayerSpacing := 1; rxLayerSpacing := 1
  txAtomArea := 1; rxAtomArea := 1; wavelength := 1; maxPower := 1; noiseVar := 1

/-- Well-posedness of `unitSimConfig`. -/
theorem unitSimConfig_wellPosed : unitSimConfig.WellPosed := by
  rw [SimConfig.wellPosed_iff]; dsimp [unitSimConfig]; norm_num

/-- Explicit unit-parameter evaluation of `rayleighSommerfeldCoeff` at `(1, 1, 1, 1)`:
`((1 / (2 * π) : ℝ) : ℂ) - I`. -/
theorem rayleighSommerfeldCoeff_one_one_one_one :
    rayleighSommerfeldCoeff 1 1 1 1 = ((1 / (2 * Real.pi) : ℝ) : ℂ) - Complex.I := by
  rw [rayleighSommerfeldCoeff_def]
  have hexp : Complex.exp (((2 * Real.pi * 1 / 1 : ℝ) : ℂ) * Complex.I) = 1 := by
    have h2pi : ((2 * Real.pi * 1 / 1 : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [h2pi]; exact Complex.exp_two_pi_mul_I
  rw [hexp, mul_one]; norm_num

private lemma unit_fin_val_zero {n : ℕ} (hn : n = 1) (i : Fin n) : i.val = 0 := by
  have hi := i.isLt; omega

/-- Explicit unit-distance evaluation for `txFirstLayerDist unitSimConfig`. -/
@[simp] theorem txFirstLayerDist_unitSimConfig (m : Fin unitSimConfig.txAtoms)
    (s : Fin unitSimConfig.txAntennas) : txFirstLayerDist unitSimConfig m s = 1 := by
  have hm := unit_fin_val_zero (rfl : unitSimConfig.txAtoms = 1) m
  have hs := unit_fin_val_zero (rfl : unitSimConfig.txAntennas = 1) s
  rw [txFirstLayerDist_def, txAtomZ_def, txAtomX_def, hm, hs]
  simp [unitSimConfig]

/-- Explicit unit-distance evaluation for `rxFirstLayerDist unitSimConfig`. -/
@[simp] theorem rxFirstLayerDist_unitSimConfig (s : Fin unitSimConfig.rxAntennas)
    (n : Fin unitSimConfig.rxAtoms) : rxFirstLayerDist unitSimConfig s n = 1 := by
  have hs := unit_fin_val_zero (rfl : unitSimConfig.rxAntennas = 1) s
  have hn := unit_fin_val_zero (rfl : unitSimConfig.rxAtoms = 1) n
  rw [rxFirstLayerDist_def, rxAtomZ_def, rxAtomX_def, hs, hn]
  simp [unitSimConfig]

/-- Explicit `1×1` input diffraction matrix for `unitSimConfig`. -/
theorem txInputDiffMat_unitSimConfig :
    txInputDiffMat unitSimConfig =
      Matrix.of fun _ _ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) - Complex.I := by
  ext m s
  rw [txInputDiffMat_apply, txFirstLayerDist_unitSimConfig]
  simp [unitSimConfig, rayleighSommerfeldCoeff_one_one_one_one]
  rfl

/-- Explicit `1×1` output diffraction matrix for `unitSimConfig`. -/
theorem rxOutputDiffMat_unitSimConfig :
    rxOutputDiffMat unitSimConfig =
      Matrix.of fun _ _ ↦ ((1 / (2 * Real.pi) : ℝ) : ℂ) - Complex.I := by
  ext s n
  rw [rxOutputDiffMat_apply, rxFirstLayerDist_unitSimConfig]
  simp [unitSimConfig, rayleighSommerfeldCoeff_one_one_one_one]
  rfl

/-- On `unitSimConfig`, `txCorrMat unitSimConfig = 1`. -/
@[simp] theorem txCorrMat_unitSimConfig : txCorrMat unitSimConfig = 1 := by
  ext m m'
  have hm := unit_fin_val_zero (rfl : unitSimConfig.txAtoms = 1) m
  have hm' := unit_fin_val_zero (rfl : unitSimConfig.txAtoms = 1) m'
  have hmm' : m = m' := Fin.ext (hm.trans hm'.symm)
  subst hmm'; simp

/-- On `unitSimConfig`, `rxCorrMat unitSimConfig = 1`. -/
@[simp] theorem rxCorrMat_unitSimConfig : rxCorrMat unitSimConfig = 1 := by
  ext n' n
  have hn' := unit_fin_val_zero (rfl : unitSimConfig.rxAtoms = 1) n'
  have hn := unit_fin_val_zero (rfl : unitSimConfig.rxAtoms = 1) n
  have hnn' : n' = n := Fin.ext (hn'.trans hn.symm)
  subst hnn'; simp

/-- On `unitSimConfig`, `hmimoChannel unitSimConfig Gtilde = Gtilde`. -/
@[simp] theorem hmimoChannel_unitSimConfig
    (Gtilde : Matrix (Fin unitSimConfig.rxAtoms) (Fin unitSimConfig.txAtoms) ℂ) :
    hmimoChannel unitSimConfig Gtilde = Gtilde := by
  rw [hmimoChannel_def, txCorrMat_unitSimConfig, rxCorrMat_unitSimConfig, CFC.sqrt_one,
    CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]

/-- Explicit end-to-end channel evaluation on `unitSimConfig` with identity phases and unit
`Gtilde`. -/
theorem endToEndChannel_unitSimConfig_ones :
    let φ₁ : TxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let ψ₁ : RxPhaseSpace unitSimConfig := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    let G₁ : Matrix (Fin unitSimConfig.rxAtoms) (Fin unitSimConfig.txAtoms) ℂ :=
      Matrix.of fun _ _ ↦ 1
    ∀ (r : Fin unitSimConfig.rxAntennas) (c : Fin unitSimConfig.txAntennas),
      endToEndChannel unitSimConfig (hmimoChannel unitSimConfig G₁) φ₁ ψ₁ r c =
        (((1 / (2 * Real.pi) : ℝ) : ℂ) - Complex.I) ^ 2 := by
  intro φ₁ ψ₁ G₁ r c
  have htx : txSimMat unitSimConfig φ₁ = txInputDiffMat unitSimConfig := by
    rw [txSimMat_of_pos unitSimConfig φ₁ (by decide : 0 < unitSimConfig.txLayers)]
    have hdiag : Matrix.diagonal (φ₁ ⟨unitSimConfig.txLayers - 1,
        Nat.sub_lt (by decide : 0 < unitSimConfig.txLayers) Nat.zero_lt_one⟩).ofLp = 1 := by
      ext i j; simp [φ₁]
    have hsub : unitSimConfig.txLayers - 1 = 0 := rfl
    rw [hdiag, Matrix.one_mul, hsub, txPrefixAux_zero]
  have hrx : rxSimMat unitSimConfig ψ₁ = rxOutputDiffMat unitSimConfig := by
    rw [rxSimMat_of_pos unitSimConfig ψ₁ (by decide : 0 < unitSimConfig.rxLayers)]
    have hdiag : Matrix.diagonal (ψ₁ ⟨unitSimConfig.rxLayers - 1,
        Nat.sub_lt (by decide : 0 < unitSimConfig.rxLayers) Nat.zero_lt_one⟩).ofLp = 1 := by
      ext i j; simp [ψ₁]
    have hsub : unitSimConfig.rxLayers - 1 = 0 := rfl
    rw [hdiag, Matrix.mul_one, hsub, rxPrefixAux_zero]
  rw [endToEndChannel_def, hmimoChannel_unitSimConfig, htx, hrx,
    txInputDiffMat_unitSimConfig, rxOutputDiffMat_unitSimConfig]
  dsimp only [G₁]
  simp only [Matrix.mul_apply, Matrix.of_apply]
  have hsum : ∀ (m : Type) [Fintype m] (x0 : m), (Finset.univ : Finset m) = {x0} →
      ∀ f : m → ℂ, (∑ x : m, f x) = f x0 := fun m _ x0 hx0 f ↦ by
    rw [hx0, Finset.sum_singleton]
  have hrx_univ : (Finset.univ : Finset (Fin unitSimConfig.rxAtoms)) = {⟨0, by decide⟩} := by
    ext x; have hx := unit_fin_val_zero (rfl : unitSimConfig.rxAtoms = 1) x; simp [Fin.ext_iff, hx]
  have htx_univ : (Finset.univ : Finset (Fin unitSimConfig.txAtoms)) = {⟨0, by decide⟩} := by
    ext x; have hx := unit_fin_val_zero (rfl : unitSimConfig.txAtoms = 1) x; simp [Fin.ext_iff, hx]
  rw [hsum _ ⟨0, by decide⟩ htx_univ, hsum _ ⟨0, by decide⟩ hrx_univ, mul_one, sq]

/-- Non-degenerate `2×2` UPA multi-layer SIM configuration (`txLayers = rxLayers = txSide =
rxSide = txAntennas = rxAntennas = 2`, half-wavelength spacing `1 / 2`, unit wavelength). -/
def twoByTwoSimConfig : SimConfig where
  txLayers := 2; rxLayers := 2; txSide := 2; rxSide := 2; txAntennas := 2; rxAntennas := 2
  txSpacing := 1 / 2; rxSpacing := 1 / 2; txLayerSpacing := 1; rxLayerSpacing := 1
  txAtomArea := 1; rxAtomArea := 1; wavelength := 1; maxPower := 1; noiseVar := 1

/-- Well-posedness of `twoByTwoSimConfig`. -/
theorem twoByTwoSimConfig_wellPosed : twoByTwoSimConfig.WellPosed := by
  rw [SimConfig.wellPosed_iff]; dsimp [twoByTwoSimConfig]; norm_num

private lemma txCorrMat_twoByTwo_eq_rxCorrMat :
    txCorrMat twoByTwoSimConfig = rxCorrMat twoByTwoSimConfig := by
  ext i j
  change txCorrMat twoByTwoSimConfig i j =
    rxCorrMat twoByTwoSimConfig ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  rw [txCorrMat_apply, rxCorrMat_apply, txIntraDist_def, rxIntraDist_def]
  have hsp : twoByTwoSimConfig.txSpacing = twoByTwoSimConfig.rxSpacing := rfl
  have hz : txAtomZ twoByTwoSimConfig i = rxAtomZ twoByTwoSimConfig ⟨i.val, i.isLt⟩ := rfl
  have hz' : txAtomZ twoByTwoSimConfig j = rxAtomZ twoByTwoSimConfig ⟨j.val, j.isLt⟩ := rfl
  have hx : txAtomX twoByTwoSimConfig i = rxAtomX twoByTwoSimConfig ⟨i.val, i.isLt⟩ := rfl
  have hx' : txAtomX twoByTwoSimConfig j = rxAtomX twoByTwoSimConfig ⟨j.val, j.isLt⟩ := rfl
  rw [hsp, hz, hz', hx, hx', add_comm]

private lemma abs_sinc_sqrt_two_mul_pi_le_half :
    |Real.sinc (Real.sqrt 2 * Real.pi)| ≤ 1 / 2 := by
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2lt : 2 < Real.sqrt 2 * Real.pi := by nlinarith [Real.two_le_pi]
  have hne : Real.sqrt 2 * Real.pi ≠ 0 := by linarith
  rw [Real.sinc_of_ne_zero hne, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt 2 * Real.pi)]
  exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by linarith)).trans
    (div_le_div_of_nonneg_left zero_le_one zero_lt_two h2lt.le)

private lemma real_quad_block_lower_bound {s a1 a2 b1 b2 : ℝ} (hs : |s| ≤ 1 / 2) :
    (1 / 2) * (a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2) ≤
      a1 ^ 2 + a2 ^ 2 + b1 ^ 2 + b2 ^ 2 + 2 * s * (a1 * b1 + a2 * b2) := by
  have hs_le : s ≤ 1 / 2 := (abs_le.mp hs).2
  have hneg_le : -(1 / 2) ≤ s := (abs_le.mp hs).1
  have h1 : 0 ≤ (1 / 2 + s) * (a1 + b1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (1 / 2 - s) * (a1 - b1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h3 : 0 ≤ (1 / 2 + s) * (a2 + b2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h4 : 0 ≤ (1 / 2 - s) * (a2 - b2) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

private lemma complex_eq_zero_of_re_sq_add_im_sq_eq_zero {z : ℂ}
    (hz : z.re ^ 2 + z.im ^ 2 = 0) : z = 0 := by
  apply Complex.ext
  · rw [Complex.zero_re]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  · rw [Complex.zero_im]; nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private def twoByTwoIdx (i : Fin 4) : Fin twoByTwoSimConfig.txAtoms :=
  ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (rfl : 4 = twoByTwoSimConfig.txAtoms)⟩

private lemma twoByTwoIdx_val (i : Fin 4) : (twoByTwoIdx i).val = i.val := rfl

private lemma txCorrMat_twoByTwo_entry (i j : Fin 4) :
    txCorrMat twoByTwoSimConfig (twoByTwoIdx i) (twoByTwoIdx j) =
      ![![1, 0, 0, (Real.sinc (Real.sqrt 2 * Real.pi) : ℂ)],
        ![0, 1, (Real.sinc (Real.sqrt 2 * Real.pi) : ℂ), 0],
        ![0, (Real.sinc (Real.sqrt 2 * Real.pi) : ℂ), 1, 0],
        ![(Real.sinc (Real.sqrt 2 * Real.pi) : ℂ), 0, 0, 1]] i j := by
  rw [txCorrMat_apply, txIntraDist_def, txAtomZ_def, txAtomZ_def, txAtomX_def, txAtomX_def,
    twoByTwoIdx_val, twoByTwoIdx_val]
  have hsp : twoByTwoSimConfig.txSpacing = 1 / 2 := rfl
  have hwl : twoByTwoSimConfig.wavelength = 1 := rfl
  have hsd : twoByTwoSimConfig.txSide = 2 := rfl
  rw [hsp, hwl, hsd]
  have hpi : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  have hrt : 2 * Real.pi * (1 / 2 * Real.sqrt 2) = Real.sqrt 2 * Real.pi := by ring
  fin_cases i <;> fin_cases j <;> norm_num <;> simp only [hpi, hrt, Real.sinc_pi]

/-- Positive definiteness of the `4×4` transmit spatial correlation matrix on
`twoByTwoSimConfig`. -/
theorem txCorrMat_twoByTwo_posDef : (txCorrMat twoByTwoSimConfig).PosDef := by
  have hH : (txCorrMat twoByTwoSimConfig).IsHermitian := txCorrMat_isHermitian twoByTwoSimConfig
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
  rw [RCLike.pos_iff]
  refine ⟨?_, hH.im_star_dotProduct_mulVec_self v⟩
  let e : Fin 4 ≃ Fin twoByTwoSimConfig.txAtoms :=
    ⟨twoByTwoIdx, fun x ↦ ⟨x.val, Nat.lt_of_lt_of_eq x.isLt (rfl : twoByTwoSimConfig.txAtoms = 4)⟩,
      fun i ↦ Fin.ext rfl, fun x ↦ Fin.ext rfl⟩
  let w : Fin 4 → ℂ := v ∘ e
  have hw : w ≠ 0 := fun h ↦ hv (funext fun x ↦ by
    have hx := congrFun h (e.symm x); simpa [w] using hx)
  set s : ℝ := Real.sinc (Real.sqrt 2 * Real.pi)
  have hs : |s| ≤ 1 / 2 := abs_sinc_sqrt_two_mul_pi_le_half
  have hentry (i j : Fin 4) : txCorrMat twoByTwoSimConfig (e i) (e j) =
      ![![1, 0, 0, (s : ℂ)], ![0, 1, (s : ℂ), 0],
        ![0, (s : ℂ), 1, 0], ![(s : ℂ), 0, 0, 1]] i j := txCorrMat_twoByTwo_entry i j
  have hdot_eq : star v ⬝ᵥ txCorrMat twoByTwoSimConfig *ᵥ v =
      ∑ i : Fin 4, ∑ j : Fin 4,
        star (w i) * (txCorrMat twoByTwoSimConfig (e i) (e j) * w j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Equiv.sum_comp e]; rfl
  have hdot : (star v ⬝ᵥ txCorrMat twoByTwoSimConfig *ᵥ v).re =
      ((w 0).re ^ 2 + (w 0).im ^ 2 + (w 3).re ^ 2 + (w 3).im ^ 2 +
        2 * s * ((w 0).re * (w 3).re + (w 0).im * (w 3).im)) +
      ((w 1).re ^ 2 + (w 1).im ^ 2 + (w 2).re ^ 2 + (w 2).im ^ 2 +
        2 * s * ((w 1).re * (w 2).re + (w 1).im * (w 2).im)) := by
    rw [hdot_eq, Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, hentry, w, Function.comp_apply, Complex.star_def,
      Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    norm_num
    ring
  have hb03 := real_quad_block_lower_bound hs (a1 := (w 0).re) (a2 := (w 0).im)
    (b1 := (w 3).re) (b2 := (w 3).im)
  have hb12 := real_quad_block_lower_bound hs (a1 := (w 1).re) (a2 := (w 1).im)
    (b1 := (w 2).re) (b2 := (w 2).im)
  have hsum_pos : 0 < (w 0).re ^ 2 + (w 0).im ^ 2 + (w 3).re ^ 2 + (w 3).im ^ 2 +
      ((w 1).re ^ 2 + (w 1).im ^ 2 + (w 2).re ^ 2 + (w 2).im ^ 2) := by
    have hnn : ∀ z : ℂ, 0 ≤ z.re ^ 2 + z.im ^ 2 := fun z ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    by_contra! hle
    have h0 : (w 0).re ^ 2 + (w 0).im ^ 2 = 0 := by
      linarith [hnn (w 0), hnn (w 1), hnn (w 2), hnn (w 3)]
    have h1 : (w 1).re ^ 2 + (w 1).im ^ 2 = 0 := by
      linarith [hnn (w 0), hnn (w 1), hnn (w 2), hnn (w 3)]
    have h2 : (w 2).re ^ 2 + (w 2).im ^ 2 = 0 := by
      linarith [hnn (w 0), hnn (w 1), hnn (w 2), hnn (w 3)]
    have h3 : (w 3).re ^ 2 + (w 3).im ^ 2 = 0 := by
      linarith [hnn (w 0), hnn (w 1), hnn (w 2), hnn (w 3)]
    have hw_zero : ∀ i : Fin 4, w i = 0 := fun i ↦ by
      fin_cases i
      · exact complex_eq_zero_of_re_sq_add_im_sq_eq_zero h0
      · exact complex_eq_zero_of_re_sq_add_im_sq_eq_zero h1
      · exact complex_eq_zero_of_re_sq_add_im_sq_eq_zero h2
      · exact complex_eq_zero_of_re_sq_add_im_sq_eq_zero h3
    exact hw (funext hw_zero)
  change 0 < (star v ⬝ᵥ txCorrMat twoByTwoSimConfig *ᵥ v).re
  rw [hdot]; linarith

/-- Positive definiteness of the `4×4` receive spatial correlation matrix on
`twoByTwoSimConfig`. -/
theorem rxCorrMat_twoByTwo_posDef : (rxCorrMat twoByTwoSimConfig).PosDef :=
  txCorrMat_twoByTwo_eq_rxCorrMat ▸ txCorrMat_twoByTwo_posDef

/-- Non-vanishing diagonal-neighbor correlation on `twoByTwoSimConfig`. -/
theorem txCorrMat_twoByTwo_offDiag_ne_zero :
    txCorrMat twoByTwoSimConfig ⟨0, by decide⟩ ⟨3, by decide⟩ ≠ 0 := by
  have h : txCorrMat twoByTwoSimConfig ⟨0, by decide⟩ ⟨3, by decide⟩ =
      (Real.sinc (Real.sqrt 2 * Real.pi) : ℂ) := by
    simpa [twoByTwoIdx] using txCorrMat_twoByTwo_entry 0 3
  rw [h, ne_eq, Complex.ofReal_eq_zero]
  have h1 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hgt : Real.pi < Real.sqrt 2 * Real.pi := by nlinarith [Real.pi_pos]
  have hlt : Real.sqrt 2 * Real.pi < 2 * Real.pi := by nlinarith [Real.pi_pos]
  have hne : Real.sqrt 2 * Real.pi ≠ 0 := by linarith [Real.pi_pos]
  rw [Real.sinc_of_ne_zero hne]
  have hsin_pos : 0 < Real.sin (Real.sqrt 2 * Real.pi - Real.pi) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin_eq : Real.sin (Real.sqrt 2 * Real.pi) =
      -Real.sin (Real.sqrt 2 * Real.pi - Real.pi) := by
    rw [← Real.sin_add_pi (Real.sqrt 2 * Real.pi - Real.pi)]; ring_nf
  exact div_ne_zero (by linarith) hne

end Benchmarks

end Papers.arxiv_2402_16415
