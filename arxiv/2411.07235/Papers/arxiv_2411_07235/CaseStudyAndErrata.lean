module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taha El Hajji, Antti Lehikoinen, Anouar
   Belahcen, "Circulating Currents in Electric Machines: Positive Impact of The End Windings
   Length on Losses", arXiv:2411.07235 (v1), https://arxiv.org/abs/2411.07235v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07235.Defs
public import Papers.arxiv_2411_07235.DiagonalSystem

import Mathlib.Algebra.Order.Star.Real

/-!
# S-PMSM Case Study Instantiation and Source Discrepancy Counterexamples

Concrete surface permanent-magnet synchronous machine (S-PMSM) benchmark instantiation, joint
intended-domain non-vacuity witness, analytical validation of the end-winding ratio cases
$\alpha_w \in \{2, 2.5, 3\}$, and compiling counterexamples for the Section 4 loss-formula
discrepancies, formalized under standard Lean axioms from Section 5 (and Section 4) of El Hajji,
Lehikoinen, and Belahcen (*Circulating Currents in Electric Machines: Positive Impact of The End
Windings Length on Losses*, `arXiv:2411.07235v1`).

## Main declarations

* **S-PMSM machine parameters and winding combinatorics**: `spmsSlots`, `spmsPoles`,
  `spmsPhases`, `spmsStrands`, `spmsTurnsPerSlot`, `spmsConductorsPerSlot`, `spmsPhaseSlots`,
  `spmsParallelSlotGroups`, `spmsStrandsPerSlot`, `spms_spp_eq_two`,
  `spms_strandsInHand_eq_thirty`, `spms_conductors_eq`, `spms_phaseSlots_eq`.
* **Stator slot conductor placement and winding incidence matrix**: `spmsSlotPositions`,
  `spmsSlotPositions_mem_box`, `spmsSlotPositions_injective`, `spmsSlotPositions_dist_pos`,
  `spmsWindingMatrix`, `spmsWindingMatrix_isWindingMatrix`, `spms_slotPhaseResistance_eq`,
  `spms_phaseResistanceMatrix_eq`, `spms_phaseResistanceMatrix_posDef`.
* **Joint intended-domain inhabitation**: `spms_joint_intended_domain_inhabitation`.
* **End-winding ratio validation ($\alpha_w \in \{2, 2.5, 3\}$)**: `spms_endWindingRatio_cases`,
  `spms_inv_sq_alpha_strictAnti`, `spms_normalized_loss_collinear`,
  `spms_circulating_deviation_ratios`, `spms_circulating_deviation_norm_ratios`.
* **Source discrepancy counterexamples**: `erratum_complex_square_counterexample`,
  `erratum_resistance_scaling_counterexample`.

## Source correspondence

Corresponds to `Doc_CC_EW.tex` (`arXiv:2411.07235v1`), Section 5
(and Section 4 loss identities):

* Section 5, S-PMSM geometry and stator winding parameters (6 poles, 36 slots, 3 phases,
  $SPP = 2$, 12 phase slots, 30 parallel strands in hand, 3 turns per slot, 90 conductors per
  slot; Figures `\ref{EM}` and `\ref{SL}`): `spmsSlots`, `spmsPoles`, `spmsPhases`,
  `spmsStrands`, `spmsTurnsPerSlot`, `spmsConductorsPerSlot`, `spmsPhaseSlots`,
  `spmsParallelSlotGroups`, `spmsStrandsPerSlot`, `spms_spp_eq_two`,
  `spms_strandsInHand_eq_thirty`, `spms_conductors_eq`, `spms_phaseSlots_eq`,
  `spmsSlotPositions`, `spmsSlotPositions_injective`, `spmsSlotPositions_dist_pos`,
  `spmsWindingMatrix`, `spmsWindingMatrix_isWindingMatrix`, `spms_slotPhaseResistance_eq`,
  `spms_phaseResistanceMatrix_eq`, `spms_phaseResistanceMatrix_posDef`,
  `spms_joint_intended_domain_inhabitation`.
* Section 5, end-winding ratio sweep $\alpha_w \in \{2, 2.5, 3\}$, linear normalized loss
  dependence on $1 / \alpha_w^2$ (Figures `\ref{CCLoss_alpha}` and `\ref{CCLoss_invalpha}`), and
  monotonic reduction of strand current deviation across $\alpha_w = 2, 2.5, 3$ (Figures
  `\ref{CW_10}`, `\ref{CW_15}`, `\ref{CW_20}`, `\ref{fig:test}`): `spms_endWindingRatio_cases`,
  `spms_inv_sq_alpha_strictAnti`, `spms_normalized_loss_collinear`,
  `spms_circulating_deviation_ratios`, `spms_circulating_deviation_norm_ratios`.
* Section 4, Equations (40)–(50) and Section 2, strand impedance scaling (Eq. 10):
  `erratum_complex_square_counterexample`, `erratum_resistance_scaling_counterexample`.

## Formalization Notes

In `arXiv:2411.07235v1`, Section 4 contains two mathematical discrepancies in the derivation of the
harmonic circulating-current loss decomposition (Equations 43–50):

1. **Complex phasor squaring instead of squared modulus (Section 4, Eqs. 43–50)**: The strand RMS
   current and harmonic Joule loss are written as $I_{RMS,j} = \sqrt{\sum_{k=1}^{N_h} I_{j,k}^2}$
   and $P_{CC,j} = R_{strd} \sum_{k=1}^{N_h} I_{j,k}^2$ using the algebraic square $I_{j,k}^2$ of
   complex phasors $I_{j,k} \in \mathbb{C}$ rather than the squared modulus $|I_{j,k}|^2$, and
   $P_{CC} \ge P_{CC=0}$ is concluded from that expression. For complex phasors with nonzero
   imaginary part, $I_{j,k}^2$ need not be real or nonnegative;
   `erratum_complex_square_counterexample` constructs a 2-strand, 1-harmonic no-load machine
   configuration ($I_{bundle,1} = 0$, $P_{CC=0} = 0$) where
   $\mathrm{Re}(R_{strd} \sum_j I_{j,1}^2) = -1 < 0$, whereas using $|I_{j,1}|^2$ yields
   $R_{strd} \sum_j |I_{j,1}|^2 = 1 > 0$.
2. **End-winding resistance scaling $R_{strd} = \alpha_w R_{strd,act}$ in $P_{\delta CC,active}$ and
   unnormalized $P_{CC}$ (Section 4, Eqs. 48–49)**: The underbraced factor
   $R_{strd} \sum_{k=1}^{N_h} \sum_{j=1}^{N_{sh}} |I_{\delta,j,k}|^2$ in Equation (48) is
   identified with $P_{\delta CC,active}$ (defined in Section 2 as the additional
   circulating-current loss when $l_{EW} = 0$, i.e., $\alpha_w = 1$ and $R_{strd} = R_{strd,act}$),
   leading to $P_{CC} = P_{CC=0} + \alpha_w^{-2} P_{\delta CC,active}$ and the claim that
   unnormalized $P_{\delta CC}$ and $P_{CC}$ decrease at rate $1/\alpha_w^2$ with lower limit
   $P_{CC=0}$. Because strand resistance scales with coil length as
   $R_{strd} = \alpha_w R_{strd,act}$ (Section 2, Eq. 10), the factor actually equals
   $\alpha_w P_{\delta CC,active}$, so $P_{\delta CC} = \alpha_w^{-1} P_{\delta CC,active}$ and
   unnormalized $P_{CC}$ can increase as $l_{EW}$ grows
   (`erratum_resistance_scaling_counterexample` gives $P_{CC}(1) = 8 < 10 = P_{CC}(3)$). In
   contrast, the normalized loss ratio $P_{CC} / P_{CC=0}$ (plotted in Section 5) decreases
   strictly toward $1$ at rate $1/\alpha_w^2$ ($5 > 2 > 5/4 > 1$).
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2411_07235

/-! ### 1. S-PMSM Machine Parameters and Winding Combinatorics -/

section SpmsParameters

/-- Number of stator slots `N_slots` in the benchmark S-PMSM. -/
def spmsSlots : ℕ := 36

/-- Definitional equation for `spmsSlots`. -/
theorem spmsSlots_def : spmsSlots = 36 := rfl

/-- Number of rotor poles `p` in the benchmark S-PMSM. -/
def spmsPoles : ℕ := 6

/-- Definitional equation for `spmsPoles`. -/
theorem spmsPoles_def : spmsPoles = 6 := rfl

/-- Number of stator phases `m` in the benchmark S-PMSM. -/
def spmsPhases : ℕ := 3

/-- Definitional equation for `spmsPhases`. -/
theorem spmsPhases_def : spmsPhases = 3 := rfl

/-- Number of parallel strands in hand per phase `N_sh` in the benchmark S-PMSM. -/
def spmsStrands : ℕ := 30

/-- Definitional equation for `spmsStrands`. -/
theorem spmsStrands_def : spmsStrands = 30 := rfl

/-- Number of coil turns per stator slot in the benchmark S-PMSM. -/
def spmsTurnsPerSlot : ℕ := 3

/-- Definitional equation for `spmsTurnsPerSlot`. -/
theorem spmsTurnsPerSlot_def : spmsTurnsPerSlot = 3 := rfl

/-- Total number of conductors per stator slot `N_c = N_sh * N_turns` in the benchmark S-PMSM. -/
def spmsConductorsPerSlot : ℕ := 90

/-- Definitional equation for `spmsConductorsPerSlot`. -/
theorem spmsConductorsPerSlot_def : spmsConductorsPerSlot = 90 := rfl

/-- Number of stator slots allocated to each phase `N_{s,A}` in the benchmark S-PMSM. -/
def spmsPhaseSlots : ℕ := 12

/-- Definitional equation for `spmsPhaseSlots`. -/
theorem spmsPhaseSlots_def : spmsPhaseSlots = 12 := rfl

/-- Number of parallel-connected slot groups `N_{p-s}` per phase in the benchmark S-PMSM
(all `12` phase slots are connected in series, so `N_{p-s} = 1`). -/
def spmsParallelSlotGroups : ℕ := 1

/-- Definitional equation for `spmsParallelSlotGroups`. -/
theorem spmsParallelSlotGroups_def : spmsParallelSlotGroups = 1 := rfl

/-- Number of parallel strands per slot `N_{sh,A,i}` in the benchmark S-PMSM
(all `30` parallel strands appear in each slot). -/
def spmsStrandsPerSlot : ℕ := 30

/-- Definitional equation for `spmsStrandsPerSlot`. -/
theorem spmsStrandsPerSlot_def : spmsStrandsPerSlot = 30 := rfl

/-- The benchmark S-PMSM has `SPP = 2` slots per pole and per phase (`36 / (3 * 6) = 2`). -/
theorem spms_spp_eq_two : slotsPerPolePerPhase spmsSlots spmsPhases spmsPoles = 2 := by
  rw [slotsPerPolePerPhase_def, spmsSlots_def, spmsPhases_def, spmsPoles_def]

/-- The benchmark S-PMSM has `N_sh = 30` parallel strands in hand per phase (`1 * 30 = 30`). -/
theorem spms_strandsInHand_eq_thirty :
    strandsInHand spmsParallelSlotGroups spmsStrandsPerSlot = 30 := by
  rw [strandsInHand_def, spmsParallelSlotGroups_def, spmsStrandsPerSlot_def]

/-- Each stator slot of the benchmark S-PMSM houses `30 * 3 = 90` conductors. -/
theorem spms_conductors_eq : spmsStrands * spmsTurnsPerSlot = spmsConductorsPerSlot := by
  rw [spmsStrands_def, spmsTurnsPerSlot_def, spmsConductorsPerSlot_def]

/-- Each phase of the benchmark S-PMSM occupies `36 / 3 = 12` stator slots. -/
theorem spms_phaseSlots_eq : spmsSlots / spmsPhases = spmsPhaseSlots := by
  rw [spmsSlots_def, spmsPhases_def, spmsPhaseSlots_def]

end SpmsParameters

/-! ### 2. Stator Slot Conductor Placement and Winding Incidence Matrix -/

section SpmsSlotModel

/-- Non-degenerate 2D conductor center coordinates `(x_k, y_k)` (in meters) for the 90 conductors
in a stator slot of the S-PMSM, arranged on a `9 × 10` grid inside
`[0.062, 0.080] × [0.004, 0.018]`. -/
def spmsSlotPositions (k : Fin 90) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(62 : ℝ) / 1000 + ((k.1 / 10 : ℕ) : ℝ) * (2 / 1000),
      (4 : ℝ) / 1000 + ((k.1 % 10 : ℕ) : ℝ) * (15 / 10000)]

/-- Definitional equation for `spmsSlotPositions`. -/
theorem spmsSlotPositions_def (k : Fin 90) :
    spmsSlotPositions k =
      WithLp.toLp 2
        ![(62 : ℝ) / 1000 + ((k.1 / 10 : ℕ) : ℝ) * (2 / 1000),
          (4 : ℝ) / 1000 + ((k.1 % 10 : ℕ) : ℝ) * (15 / 10000)] := rfl

/-- Radial x-coordinate of conductor `k` in `spmsSlotPositions`. -/
@[simp] theorem spmsSlotPositions_apply_zero (k : Fin 90) :
    spmsSlotPositions k 0 = (62 : ℝ) / 1000 + ((k.1 / 10 : ℕ) : ℝ) * (2 / 1000) := rfl

/-- Tangential y-coordinate of conductor `k` in `spmsSlotPositions`. -/
@[simp] theorem spmsSlotPositions_apply_one (k : Fin 90) :
    spmsSlotPositions k 1 = (4 : ℝ) / 1000 + ((k.1 % 10 : ℕ) : ℝ) * (15 / 10000) := rfl

/-- Every conductor center in `spmsSlotPositions` lies inside the stator slot bounding rectangle
`[0.062, 0.080] × [0.004, 0.018]`. -/
theorem spmsSlotPositions_mem_box (k : Fin 90) :
    spmsSlotPositions k 0 ∈ Set.Icc ((62 : ℝ) / 1000) ((80 : ℝ) / 1000) ∧
      spmsSlotPositions k 1 ∈ Set.Icc ((4 : ℝ) / 1000) ((18 : ℝ) / 1000) := by
  have hcol : k.1 / 10 ≤ 8 := by
    have hk : k.1 < 90 := k.2
    omega
  have hrow : k.1 % 10 ≤ 9 := by
    have hk : k.1 < 90 := k.2
    omega
  have hcol_real : ((k.1 / 10 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast hcol
  have hrow_real : ((k.1 % 10 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast hrow
  have hcol_nonneg : (0 : ℝ) ≤ ((k.1 / 10 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrow_nonneg : (0 : ℝ) ≤ ((k.1 % 10 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [spmsSlotPositions_apply_zero, spmsSlotPositions_apply_one, Set.mem_Icc, Set.mem_Icc]
  constructor <;> constructor <;> linarith

/-- The 90 conductor centers `spmsSlotPositions` in a stator slot are pairwise distinct. -/
theorem spmsSlotPositions_injective : Function.Injective spmsSlotPositions := by
  intro k l hkl
  have hx : spmsSlotPositions k 0 = spmsSlotPositions l 0 :=
    congrFun (congrArg WithLp.ofLp hkl) 0
  have hy : spmsSlotPositions k 1 = spmsSlotPositions l 1 :=
    congrFun (congrArg WithLp.ofLp hkl) 1
  rw [spmsSlotPositions_apply_zero, spmsSlotPositions_apply_zero] at hx
  rw [spmsSlotPositions_apply_one, spmsSlotPositions_apply_one] at hy
  have hdiv_real : ((k.1 / 10 : ℕ) : ℝ) = ((l.1 / 10 : ℕ) : ℝ) := by linarith
  have hmod_real : ((k.1 % 10 : ℕ) : ℝ) = ((l.1 % 10 : ℕ) : ℝ) := by linarith
  have hdiv : k.1 / 10 = l.1 / 10 := Nat.cast_injective hdiv_real
  have hmod : k.1 % 10 = l.1 % 10 := Nat.cast_injective hmod_real
  exact Fin.ext (by omega)

/-- Any two distinct conductors `k ≠ l` in `spmsSlotPositions` have strictly positive Euclidean
separation, ensuring the logarithmic mutual-inductance argument is non-degenerate. -/
theorem spmsSlotPositions_dist_pos {k l : Fin 90} (hkl : k ≠ l) :
    0 < dist (spmsSlotPositions k) (spmsSlotPositions l) :=
  dist_pos.mpr (spmsSlotPositions_injective.ne hkl)

/-- Slot winding incidence matrix `M_{A-i} ∈ ℝ^{90 × 30}` for the S-PMSM (3 turns per slot,
30 parallel strands per turn): conductor `c` belongs to strand `s` when `c.1 % 30 = s.1`. -/
def spmsWindingMatrix : Matrix (Fin 90) (Fin 30) ℝ :=
  Matrix.of fun c s ↦ if c.1 % 30 = s.1 then 1 else 0

/-- Definitional equation for `spmsWindingMatrix`. -/
theorem spmsWindingMatrix_def :
    spmsWindingMatrix = Matrix.of fun c s ↦ if c.1 % 30 = s.1 then 1 else 0 := rfl

/-- Entry evaluation for `spmsWindingMatrix`. -/
@[simp, grind =] theorem spmsWindingMatrix_apply (c : Fin 90) (s : Fin 30) :
    spmsWindingMatrix c s = if c.1 % 30 = s.1 then 1 else 0 := rfl

/-- `spmsWindingMatrix` has all entries in `{-1, 0, 1}`. -/
theorem spmsWindingMatrix_isWindingMatrix : IsWindingMatrix spmsWindingMatrix := by
  rw [isWindingMatrix_def]
  intro c s
  rw [spmsWindingMatrix_apply]
  split_ifs <;> simp

/-- For a single stator slot with 3 turns of 30 parallel strands, the slot-level phase resistance
matrix `R_{A-i} = M_{A-i}ᵀ * R_i * M_{A-i}` is diagonal with entry `3 * (lCond / (σ * S))`. -/
theorem spms_slotPhaseResistance_eq (lCond σ S : ℝ) :
    slotPhaseResistance spmsWindingMatrix (slotResistanceMatrix 90 lCond σ S) =
      Matrix.diagonal (fun _ : Fin 30 ↦ 3 * (lCond / (σ * S))) := by
  rw [slotPhaseResistance_def, slotResistanceMatrix_def]
  ext s₁ s₂
  rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hrow : ∀ c : Fin 90,
      (spmsWindingMatrixᵀ * Matrix.diagonal fun _ : Fin 90 ↦ lCond / (σ * S)) s₁ c =
        spmsWindingMatrix c s₁ * (lCond / (σ * S)) := by
    intro c
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  simp_rw [hrow]
  have hfactor :
      (∑ c : Fin 90, spmsWindingMatrix c s₁ * (lCond / (σ * S)) * spmsWindingMatrix c s₂) =
        (lCond / (σ * S)) * ∑ c : Fin 90, spmsWindingMatrix c s₁ * spmsWindingMatrix c s₂ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  rw [hfactor]
  split_ifs with hs
  · subst hs
    have hs1 : s₁.1 < 30 := s₁.2
    let c₀ : Fin 90 := ⟨s₁.1, by omega⟩
    let c₁ : Fin 90 := ⟨s₁.1 + 30, by omega⟩
    let c₂ : Fin 90 := ⟨s₁.1 + 60, by omega⟩
    let T : Finset (Fin 90) := {c₀, c₁, c₂}
    have hmem : ∀ c : Fin 90, c ∈ T ↔ c.1 % 30 = s₁.1 := by
      intro c
      have hc : c.1 < 90 := c.2
      simp only [T, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, c₀, c₁, c₂]
      omega
    have h01 : c₀ ≠ c₁ := Fin.ext_iff.ne.mpr (by dsimp only [c₀, c₁]; omega)
    have h02 : c₀ ≠ c₂ := Fin.ext_iff.ne.mpr (by dsimp only [c₀, c₂]; omega)
    have h12 : c₁ ≠ c₂ := Fin.ext_iff.ne.mpr (by dsimp only [c₁, c₂]; omega)
    have hsum :
        (∑ c : Fin 90, spmsWindingMatrix c s₁ * spmsWindingMatrix c s₁) =
          ∑ _c ∈ T, (1 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ T)]
      · refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hmod : c.1 % 30 = s₁.1 := (hmem c).mp hc
        simp [spmsWindingMatrix_apply, hmod]
      · intro c _ hnot
        have hmod : c.1 % 30 ≠ s₁.1 := mt (hmem c).mpr hnot
        simp [spmsWindingMatrix_apply, hmod]
    have hcard : (∑ _c ∈ T, (1 : ℝ)) = 3 := by
      dsimp only [T]
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      norm_num
    rw [hsum, hcard]
    ring
  · have hzero :
        (∑ c : Fin 90, spmsWindingMatrix c s₁ * spmsWindingMatrix c s₂) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [spmsWindingMatrix_apply, spmsWindingMatrix_apply]
      split_ifs with h1 h2
      · exfalso
        exact hs (Fin.ext (h1.symm.trans h2))
      · ring
      · ring
      · ring
    rw [hzero, mul_zero]

/-- Summing across all 12 stator slots of a phase yields the diagonal phase resistance matrix
`R_A = diag(36 * (lCond / (σ * S)))` (36 series-connected conductor segments per strand). -/
theorem spms_phaseResistanceMatrix_eq (lCond σ S : ℝ) :
    phaseResistanceMatrix (fun _ : Fin 12 ↦ spmsWindingMatrix)
        (fun _ ↦ slotResistanceMatrix 90 lCond σ S) =
      Matrix.diagonal (fun _ : Fin 30 ↦ 36 * (lCond / (σ * S))) := by
  rw [phaseResistanceMatrix_def]
  simp_rw [spms_slotPhaseResistance_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext s₁ s₂
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, nsmul_eq_mul]
  split_ifs <;> ring

/-- For strictly positive conductor length `lCond`, electrical conductivity `σ`, and strand
cross-sectional area `S`, the S-PMSM phase resistance matrix `R_A` is strictly positive definite. -/
theorem spms_phaseResistanceMatrix_posDef {lCond σ S : ℝ} (hl : 0 < lCond) (hσ : 0 < σ)
    (hS : 0 < S) :
    (phaseResistanceMatrix (fun _ : Fin 12 ↦ spmsWindingMatrix)
      (fun _ ↦ slotResistanceMatrix 90 lCond σ S)).PosDef := by
  rw [spms_phaseResistanceMatrix_eq]
  exact Matrix.PosDef.diagonal fun _ ↦ mul_pos (by norm_num) (div_pos hl (mul_pos hσ hS))

end SpmsSlotModel

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

section JointInhabitation

/-- Concrete non-degenerate S-PMSM witness (`N_sh = 30`, `l_active = 0.1 m`, `l_EW = 0.1 m`,
`r_strd = 0.5 mm`, `R_{strd,act} = 1 Ω`, `L_{strd,act} = 1 mH`, `ω = 600π rad/s`,
`I_{bundle,1} = 15 A`, asymmetric slot flux `φ_A`) demonstrating that all standing geometric,
combinatorial, matrix-definiteness, system-invertibility, and non-trivial circulating-current
hypotheses hold simultaneously on an intended-domain electric machine. -/
theorem spms_joint_intended_domain_inhabitation :
    let lActive : ℝ := 1 / 10
    let lEW : ℝ := 1 / 10
    let rStrd : ℝ := 1 / 2000
    let σ : ℝ := 58000000
    let S : ℝ := Real.pi * rStrd ^ 2
    let μ₀ : ℝ := 4 * Real.pi * (1 / 10000000)
    let RstrdAct : ℝ := 1
    let LstrdAct : ℝ := 1 / 1000
    let ω : ℝ := 600 * Real.pi
    let αw : ℝ := endWindingRatio lActive lEW
    let Rstrd : ℝ := αw * RstrdAct
    let Lstrd : ℝ := αw * LstrdAct
    let Ibundle : ℂ := 15
    let φA : Fin spmsStrands → ℂ := fun j ↦ if j.1 = 0 then 1 else 0
    spmsStrands ≠ 0 ∧
      0 < lActive ∧
      0 ≤ lEW ∧
      0 < rStrd ∧
      0 < ω ∧
      Ibundle ≠ 0 ∧
      Function.Injective spmsSlotPositions ∧
      IsWindingMatrix spmsWindingMatrix ∧
      (phaseResistanceMatrix (fun _ : Fin spmsPhaseSlots ↦ spmsWindingMatrix)
        (fun _ ↦ slotResistanceMatrix spmsConductorsPerSlot lActive σ S)).PosDef ∧
      (phaseInductanceMatrix (fun _ : Fin spmsPhaseSlots ↦ spmsWindingMatrix)
        (fun _ ↦ slotInductanceMatrix spmsSlotPositions μ₀ lActive rStrd)).IsSymm ∧
      activeStrandImpedance RstrdAct LstrdAct ω 1 ≠ 0 ∧
      IsUnit (harmonicSystemMatrix (diagImpedanceMatrix spmsStrands
        (strandImpedance Rstrd Lstrd ω 1))).det ∧
      (∃ j : Fin spmsStrands,
        circulatingCurrentPhasor spmsStrands
          (activeStrandImpedance RstrdAct LstrdAct ω 1) (ω : ℂ) 1 φA j ≠ 0) ∧
      (∃ j : Fin spmsStrands,
        strandCurrentPhasor spmsStrands (αw : ℂ)
          (activeStrandImpedance RstrdAct LstrdAct ω 1) (ω : ℂ) 1 Ibundle φA j ≠
          Ibundle / (spmsStrands : ℂ)) := by
  dsimp only
  have hN : spmsStrands ≠ 0 := by
    rw [spmsStrands_def]
    norm_num
  have hla : (0 : ℝ) < 1 / 10 := by norm_num
  have hlew : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hα_pos : 0 < endWindingRatio (1 / 10) (1 / 10) := endWindingRatio_pos hla hlew
  have hZact : activeStrandImpedance 1 (1 / 1000) (600 * Real.pi) 1 ≠ 0 :=
    activeStrandImpedance_ne_zero_of_pos_res zero_lt_one (1 / 1000) (600 * Real.pi) 1
  let j₀ : Fin spmsStrands := ⟨0, by rw [spmsStrands_def]; norm_num⟩
  have hsumφ :
      (∑ n : Fin spmsStrands, (if n.1 = 0 then (1 : ℂ) else 0)) = 1 := by
    rw [Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro n _ hn
      have hn0 : n.1 ≠ 0 := fun h0 ↦ hn (Fin.ext h0)
      simp [hn0]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  have hcirc :
      circulatingCurrentPhasor spmsStrands
        (activeStrandImpedance 1 (1 / 1000) (600 * Real.pi) 1)
        ((600 * Real.pi : ℝ) : ℂ) 1
        (fun j : Fin spmsStrands ↦ if j.1 = 0 then 1 else 0) j₀ ≠ 0 := by
    rw [circulatingCurrentPhasor_def, hsumφ]
    have hnum : -Complex.I * ((1 : ℕ) : ℂ) * ((600 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by norm_num)) ?_
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    have hdiff :
        ((if j₀.1 = 0 then (1 : ℂ) else 0) - 1 / (spmsStrands : ℂ)) ≠ 0 := by
      have hj0 : j₀.1 = 0 := rfl
      simp only [hj0, ↓reduceIte, spmsStrands_def]
      norm_num
    exact mul_ne_zero (div_ne_zero hnum hZact) hdiff
  refine ⟨hN, hla, hlew, by norm_num, by positivity, by norm_num,
    spmsSlotPositions_injective, spmsWindingMatrix_isWindingMatrix, ?_, ?_, hZact, ?_,
    ⟨j₀, hcirc⟩, ?_⟩
  · exact spms_phaseResistanceMatrix_posDef hla (by norm_num) (by positivity)
  · exact phaseInductanceMatrix_isSymm _ fun _ ↦ slotInductanceMatrix_isSymm _ _ _ _
  · rw [diagImpedanceMatrix_strand_eq_active spmsStrands rfl rfl]
    exact isUnit_diagHarmonicSystemMatrix_det hN (Complex.ofReal_ne_zero.mpr hα_pos.ne') hZact
  · refine ⟨j₀, ?_⟩
    rw [strandCurrentPhasor_def, ne_eq, add_eq_left, mul_eq_zero, not_or]
    exact ⟨inv_ne_zero (Complex.ofReal_ne_zero.mpr hα_pos.ne'), hcirc⟩

end JointInhabitation

/-! ### 4. Analytical Validation of the End-Winding Cases $\alpha_w \in \{2, 2.5, 3\}$ -/

section SpmsSweepValidation

/-- For any nonzero active length `lActive`, end-winding overhang lengths `lActive`,
`(3 / 2) * lActive`, and `2 * lActive` produce end-winding ratios `2`, `5 / 2`, and `3`. -/
theorem spms_endWindingRatio_cases {lActive : ℝ} (hl : lActive ≠ 0) :
    endWindingRatio lActive lActive = 2 ∧
      endWindingRatio lActive ((3 / 2) * lActive) = 5 / 2 ∧
      endWindingRatio lActive (2 * lActive) = 3 := by
  rw [endWindingRatio_eq_one_add hl, endWindingRatio_eq_one_add hl,
    endWindingRatio_eq_one_add hl]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hl] <;> ring

/-- Strict antitone ordering `1 / 2 ^ 2 > 1 / (5 / 2) ^ 2 > 1 / 3 ^ 2` across the three
end-winding ratio cases. -/
theorem spms_inv_sq_alpha_strictAnti :
    (1 : ℝ) / 2 ^ 2 > 1 / (5 / 2) ^ 2 ∧ (1 : ℝ) / (5 / 2) ^ 2 > 1 / 3 ^ 2 := by
  norm_num

/-- For any positive normalized circulating-loss coefficient `c > 0`, the affine-in-`1 / α ^ 2`
normalized loss curve `f(α) = 1 + c * (1 / α ^ 2)` satisfies `f 2 > f (5 / 2) > f 3 > 1` and
exact collinearity of `(1 / α ^ 2, f α)` across `α ∈ {2, 5 / 2, 3}`. -/
theorem spms_normalized_loss_collinear {c : ℝ} (hc : 0 < c) :
    let f : ℝ → ℝ := fun α ↦ 1 + c * (1 / α ^ 2)
    f 2 > f (5 / 2) ∧
      f (5 / 2) > f 3 ∧
      f 3 > 1 ∧
      (f (5 / 2) - f 2) * (1 / 3 ^ 2 - 1 / 2 ^ 2) =
        (f 3 - f 2) * (1 / (5 / 2) ^ 2 - 1 / 2 ^ 2) := by
  dsimp only
  have h1 : (1 : ℝ) / (5 / 2) ^ 2 < 1 / 2 ^ 2 := by norm_num
  have h2 : (1 : ℝ) / 3 ^ 2 < 1 / (5 / 2) ^ 2 := by norm_num
  have h3 : (0 : ℝ) < c * (1 / 3 ^ 2) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [mul_lt_mul_of_pos_left h1 hc]
  · linarith [mul_lt_mul_of_pos_left h2 hc]
  · linarith
  · ring

/-- Exact `1 / 2 : 2 / 5 : 1 / 3` decay of the strand circulating-current deviation
`I_{j,k} - I_{bundle,k} / 30` across the three end-winding ratio cases `α_w ∈ {2, 5 / 2, 3}`. -/
theorem spms_circulating_deviation_ratios (Zact ω : ℂ) (k : ℕ) (Ibundle : ℂ)
    (φA : Fin 30 → ℂ) (j : Fin 30) :
    let dev : ℝ → ℂ := fun αw ↦
      strandCurrentPhasor 30 (αw : ℂ) Zact ω k Ibundle φA j - Ibundle / (30 : ℂ)
    dev 2 = (1 / 2 : ℂ) * circulatingCurrentPhasor 30 Zact ω k φA j ∧
      dev (5 / 2) = (2 / 5 : ℂ) * circulatingCurrentPhasor 30 Zact ω k φA j ∧
      dev 3 = (1 / 3 : ℂ) * circulatingCurrentPhasor 30 Zact ω k φA j ∧
      (2 : ℂ) * dev 2 = (5 / 2 : ℂ) * dev (5 / 2) ∧
      (5 / 2 : ℂ) * dev (5 / 2) = (3 : ℂ) * dev 3 := by
  dsimp only
  simp only [strandCurrentPhasor_def, Nat.cast_ofNat, add_sub_cancel_left]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring

/-- Norm-level corollary of `spms_circulating_deviation_ratios`: the amplitude `‖I_{j,k} -
I_{bundle,k} / 30‖` scales in exact `1 / 2 : 2 / 5 : 1 / 3` proportion across `α_w ∈ {2, 5 / 2, 3}`
and strictly decreases whenever `circulatingCurrentPhasor 30 Zact ω k φA j ≠ 0`. -/
theorem spms_circulating_deviation_norm_ratios (Zact ω : ℂ) (k : ℕ) (Ibundle : ℂ)
    (φA : Fin 30 → ℂ) (j : Fin 30) :
    let dev : ℝ → ℂ := fun αw ↦
      strandCurrentPhasor 30 (αw : ℂ) Zact ω k Ibundle φA j - Ibundle / (30 : ℂ)
    ‖dev 2‖ = (1 / 2) * ‖circulatingCurrentPhasor 30 Zact ω k φA j‖ ∧
      ‖dev (5 / 2)‖ = (2 / 5) * ‖circulatingCurrentPhasor 30 Zact ω k φA j‖ ∧
      ‖dev 3‖ = (1 / 3) * ‖circulatingCurrentPhasor 30 Zact ω k φA j‖ ∧
      (circulatingCurrentPhasor 30 Zact ω k φA j ≠ 0 →
        ‖dev 2‖ > ‖dev (5 / 2)‖ ∧ ‖dev (5 / 2)‖ > ‖dev 3‖) := by
  dsimp only
  obtain ⟨h2, h52, h3, -, -⟩ := spms_circulating_deviation_ratios Zact ω k Ibundle φA j
  dsimp only at h2 h52 h3
  have hn2 :
      ‖strandCurrentPhasor 30 ((2 : ℝ) : ℂ) Zact ω k Ibundle φA j - Ibundle / (30 : ℂ)‖ =
        (1 / 2) * ‖circulatingCurrentPhasor 30 Zact ω k φA j‖ := by
    have hc : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hn52 :
      ‖strandCurrentPhasor 30 ((5 / 2 : ℝ) : ℂ) Zact ω k Ibundle φA j - Ibundle / (30 : ℂ)‖ =
        (2 / 5) * ‖circulatingCurrentPhasor 30 Zact ω k φA j‖ := by
    have hc : (2 / 5 : ℂ) = (((2 / 5 : ℝ) : ℂ)) := by push_cast; ring
    rw [h52, hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hn3 :
      ‖strandCurrentPhasor 30 ((3 : ℝ) : ℂ) Zact ω k Ibundle φA j - Ibundle / (30 : ℂ)‖ =
        (1 / 3) * ‖circulatingCurrentPhasor 30 Zact ω k φA j‖ := by
    have hc : (1 / 3 : ℂ) = (((1 / 3 : ℝ) : ℂ)) := by push_cast; ring
    rw [h3, hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  refine ⟨hn2, hn52, hn3, fun hne ↦ ?_⟩
  have hpos : 0 < ‖circulatingCurrentPhasor 30 Zact ω k φA j‖ := norm_pos_iff.mpr hne
  rw [hn2, hn52, hn3]
  exact ⟨by linarith, by linarith⟩

end SpmsSweepValidation

/-! ### 5. Compiling Counterexamples for Source Discrepancies -/

section SourceErrataCounterexamples

private lemma eq_harmonicUnknownVec {Nsh : ℕ} (X : Fin Nsh ⊕ Unit → ℂ) :
    X = harmonicUnknownVec (fun j ↦ X (Sum.inl j)) (X (Sum.inr ())) := by
  ext (j | u)
  · rfl
  · cases u
    rfl

/-- **Erratum 1 counterexample (literal complex phasor squaring)**: on a genuine 2-strand,
1-harmonic no-load machine configuration (`N_sh = 2`, `ω = 1`, `R_{strd,act} = 1 > 0`,
`L_{strd,act} = 0 ≥ 0`, `l_{active} = 1 > 0`, `l_{EW} = 1 ≥ 0`, `α_w = 2`, `R_{strd} = 2 > 0`,
`I_{bundle,1} = 0`, `φ_{A,1} = (1, -1)`), the unique solution `(I₀, Δφ₀)` of the hybrid system
satisfies `Re(R_{strd} * ∑_j I₀(j)^2) = -1 < 0` (violating `P_{CC} ≥ P_{CC=0}` under literal
complex squaring), whereas using the squared modulus `Complex.normSq` yields
`R_{strd} * ∑_j Complex.normSq (I₀ j) = 1 > 0`. -/
theorem erratum_complex_square_counterexample :
    let lActive : ℝ := 1
    let lEW : ℝ := 1
    let RstrdAct : ℝ := 1
    let LstrdAct : ℝ := 0
    let ω : ℝ := 1
    let αw : ℝ := endWindingRatio lActive lEW
    let Rstrd : ℝ := αw * RstrdAct
    let Ibundle : ℂ := 0
    let φA : Fin 2 → ℂ := ![1, -1]
    0 < lActive ∧
      0 ≤ lEW ∧
      0 < RstrdAct ∧
      0 ≤ LstrdAct ∧
      0 < ω ∧
      αw = 2 ∧
      Rstrd = 2 ∧
      0 < Rstrd ∧
      (∃! X : Fin 2 ⊕ Unit → ℂ,
        harmonicSystemMatrix (diagImpedanceMatrix 2
          (2 * activeStrandImpedance RstrdAct LstrdAct ω 1)) *ᵥ X =
          harmonicRhsVec φA Ibundle (ω : ℂ) 1) ∧
      ∀ (I₀ : Fin 2 → ℂ) (Δφ₀ : ℂ),
        harmonicSystemMatrix (diagImpedanceMatrix 2
          (2 * activeStrandImpedance RstrdAct LstrdAct ω 1)) *ᵥ
            harmonicUnknownVec I₀ Δφ₀ =
          harmonicRhsVec φA Ibundle (ω : ℂ) 1 →
        ((Rstrd : ℂ) * ∑ j : Fin 2, (I₀ j) ^ 2).re = -1 ∧
          ((Rstrd : ℂ) * ∑ j : Fin 2, (I₀ j) ^ 2).re < 0 ∧
          Rstrd * ∑ j : Fin 2, Complex.normSq (I₀ j) = 1 ∧
          0 < Rstrd * ∑ j : Fin 2, Complex.normSq (I₀ j) := by
  dsimp only
  have hαw : endWindingRatio 1 1 = 2 := by
    rw [endWindingRatio_eq_one_add one_ne_zero]
    norm_num
  have hRstrd : endWindingRatio 1 1 * 1 = 2 := by rw [hαw, mul_one]
  have hZact : activeStrandImpedance 1 0 1 1 = 1 := by
    rw [activeStrandImpedance_def]
    simp
  have hZact_ne : activeStrandImpedance 1 0 1 1 ≠ 0 := by
    rw [hZact]
    exact one_ne_zero
  have hsumφ : (∑ n : Fin 2, (![1, -1] : Fin 2 → ℂ) n) = 0 := by
    simp [Fin.sum_univ_two]
  let I_sol : Fin 2 → ℂ :=
    strandCurrentPhasor 2 2 (activeStrandImpedance 1 0 1 1) 1 1 0 ![1, -1]
  let Δφ_sol : ℂ :=
    potentialDiffPhasor 2 2 (activeStrandImpedance 1 0 1 1) 1 1 0 ![1, -1]
  have hsol_iff :
      ∀ (I₀ : Fin 2 → ℂ) (Δφ₀ : ℂ),
        harmonicSystemMatrix (diagImpedanceMatrix 2
          (2 * activeStrandImpedance 1 0 1 1)) *ᵥ harmonicUnknownVec I₀ Δφ₀ =
          harmonicRhsVec ![1, -1] 0 ((1 : ℝ) : ℂ) 1 ↔
          I₀ = I_sol ∧ Δφ₀ = Δφ_sol := by
    intro I₀ Δφ₀
    exact harmonicSystem_diag_mulVec_eq_iff (by norm_num) (by norm_num) hZact_ne
      I₀ Δφ₀ ![1, -1] 0 ((1 : ℝ) : ℂ) 1
  have hI₀_0 : I_sol 0 = -Complex.I / 2 := by
    dsimp only [I_sol]
    rw [strandCurrentPhasor_def, circulatingCurrentPhasor_def, hZact, hsumφ]
    simp
    ring
  have hI₀_1 : I_sol 1 = Complex.I / 2 := by
    dsimp only [I_sol]
    rw [strandCurrentPhasor_def, circulatingCurrentPhasor_def, hZact, hsumφ]
    simp
    ring
  have hsq :
      (((2 : ℝ) : ℂ) * ∑ j : Fin 2, (I_sol j) ^ 2).re = -1 := by
    rw [Fin.sum_univ_two, hI₀_0, hI₀_1]
    have hcalc : ((2 : ℝ) : ℂ) * ((-Complex.I / 2) ^ 2 + (Complex.I / 2) ^ 2) = -1 := by
      calc ((2 : ℝ) : ℂ) * ((-Complex.I / 2) ^ 2 + (Complex.I / 2) ^ 2)
          = Complex.I ^ 2 := by push_cast; ring
        _ = -1 := Complex.I_sq
    rw [hcalc]
    simp
  have hnsq : (2 : ℝ) * ∑ j : Fin 2, Complex.normSq (I_sol j) = 1 := by
    rw [Fin.sum_univ_two, hI₀_0, hI₀_1]
    have h0 : Complex.normSq (-Complex.I / 2) = 1 / 4 := by
      have heq : -Complex.I / 2 = ((0 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [heq, Complex.normSq_add_mul_I]
      norm_num
    have h1 : Complex.normSq (Complex.I / 2) = 1 / 4 := by
      have heq : Complex.I / 2 = ((0 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [heq, Complex.normSq_add_mul_I]
      norm_num
    rw [h0, h1]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hαw, hRstrd, by rw [hRstrd]; norm_num, ?_, ?_⟩
  · refine ⟨harmonicUnknownVec I_sol Δφ_sol, (hsol_iff I_sol Δφ_sol).mpr ⟨rfl, rfl⟩, ?_⟩
    intro X hX
    rw [eq_harmonicUnknownVec X] at hX ⊢
    obtain ⟨hI, hΔ⟩ := (hsol_iff _ _).mp hX
    rw [hI, hΔ]
  · intro I₀ Δφ₀ hsys
    obtain ⟨hI, -⟩ := (hsol_iff I₀ Δφ₀).mp hsys
    subst hI
    rw [hRstrd]
    refine ⟨hsq, ?_, hnsq, ?_⟩
    · linarith
    · linarith

/-- **Erratum 2 counterexample (end-winding resistance scaling)**: on a genuine 2-strand,
1-harmonic on-load machine configuration (`N_sh = 2`, `ω = 1`, `R_{strd,act} = 1 > 0`,
`L_{strd,act} = 0 ≥ 0`, `l_{active} = 1 > 0`, `I_{bundle,1} = 2`, `φ_{A,1} = (2, -2)`) with
length-scaled strand resistance `R_{strd}(l_{EW}) = α_w(l_{EW}) * R_{strd,act}`:
1. At `l_{EW} = 1` (`α_w = 2`), the underbraced factor `R_{strd}(1) * ∑_j |I_{δ,j,1}|^2 = 16`
   differs from `P_{δCC,active} = R_{strd,act} * ∑_j |I_{δ,j,1}|^2 = 8`, and
   `P_{CC}(1) - P_{CC=0}(1) = 4 ≠ (1 / 2 ^ 2) * 8`.
2. Comparing `l_{EW} = 1` (`α_w = 2`) and `l_{EW} = 3` (`α_w = 4`), the unnormalized total loss
   *increases* (`P_{CC}(1) = 8 < 10 = P_{CC}(3)`), whereas the normalized loss ratio
   `P_{CC}(l_{EW}) / P_{CC=0}(l_{EW})` strictly decreases (`5 > 2 > 5 / 4 > 1`) in exact
   proportion to `1 / α_w(l_{EW}) ^ 2`. -/
theorem erratum_resistance_scaling_counterexample :
    let lActive : ℝ := 1
    let RstrdAct : ℝ := 1
    let LstrdAct : ℝ := 0
    let ω : ℝ := 1
    let Ibundle : ℂ := 2
    let φA : Fin 2 → ℂ := ![2, -2]
    let αw : ℝ → ℝ := fun lEW ↦ endWindingRatio lActive lEW
    let Rstrd : ℝ → ℝ := fun lEW ↦ αw lEW * RstrdAct
    let Zact : ℂ := activeStrandImpedance RstrdAct LstrdAct ω 1
    let Iδ : Fin 2 → ℂ := circulatingCurrentPhasor 2 Zact (ω : ℂ) 1 φA
    let I : ℝ → Fin 2 → ℂ :=
      fun lEW ↦ strandCurrentPhasor 2 (αw lEW : ℂ) Zact (ω : ℂ) 1 Ibundle φA
    let PCC : ℝ → ℝ := fun lEW ↦ Rstrd lEW * ∑ j : Fin 2, Complex.normSq (I lEW j)
    let PCC0 : ℝ → ℝ :=
      fun lEW ↦ Rstrd lEW * ∑ _j : Fin 2, Complex.normSq (Ibundle / (2 : ℂ))
    let PδCC_active : ℝ := RstrdAct * ∑ j : Fin 2, Complex.normSq (Iδ j)
    0 < lActive ∧
      0 < RstrdAct ∧
      0 ≤ LstrdAct ∧
      0 < ω ∧
      Ibundle ≠ 0 ∧
      (∀ lEW : ℝ, 0 ≤ lEW →
        harmonicSystemMatrix (diagImpedanceMatrix 2
          (strandImpedance (Rstrd lEW) (αw lEW * LstrdAct) ω 1)) *ᵥ
            harmonicUnknownVec (I lEW)
              (potentialDiffPhasor 2 (αw lEW : ℂ) Zact (ω : ℂ) 1 Ibundle φA) =
          harmonicRhsVec φA Ibundle (ω : ℂ) 1) ∧
      Rstrd 1 * ∑ j : Fin 2, Complex.normSq (Iδ j) = 16 ∧
      PδCC_active = 8 ∧
      Rstrd 1 * ∑ j : Fin 2, Complex.normSq (Iδ j) ≠ PδCC_active ∧
      PCC 1 - PCC0 1 = 4 ∧
      PCC 1 - PCC0 1 ≠ (1 / (αw 1) ^ 2) * PδCC_active ∧
      PCC 1 = 8 ∧
      PCC 3 = 10 ∧
      PCC 1 < PCC 3 ∧
      PCC 0 / PCC0 0 = 5 ∧
      PCC 1 / PCC0 1 = 2 ∧
      PCC 3 / PCC0 3 = 5 / 4 ∧
      PCC 0 / PCC0 0 > PCC 1 / PCC0 1 ∧
      PCC 1 / PCC0 1 > PCC 3 / PCC0 3 ∧
      PCC 3 / PCC0 3 > 1 ∧
      ∀ lEW : ℝ, 0 ≤ lEW → PCC lEW / PCC0 lEW = 1 + 4 * (1 / (αw lEW) ^ 2) := by
  dsimp only
  have hZact : activeStrandImpedance 1 0 1 1 = 1 := by
    rw [activeStrandImpedance_def]
    simp
  have hsumφ : (∑ n : Fin 2, (![2, -2] : Fin 2 → ℂ) n) = 0 := by
    simp [Fin.sum_univ_two]
  have hIδ_0 :
      circulatingCurrentPhasor 2 (activeStrandImpedance 1 0 1 1) ((1 : ℝ) : ℂ) 1 ![2, -2] 0 =
        -2 * Complex.I := by
    rw [circulatingCurrentPhasor_def, hZact, hsumφ]
    simp
    ring
  have hIδ_1 :
      circulatingCurrentPhasor 2 (activeStrandImpedance 1 0 1 1) ((1 : ℝ) : ℂ) 1 ![2, -2] 1 =
        2 * Complex.I := by
    rw [circulatingCurrentPhasor_def, hZact, hsumφ]
    simp
    ring
  have hsum_Iδ :
      (∑ j : Fin 2, Complex.normSq
        (circulatingCurrentPhasor 2 (activeStrandImpedance 1 0 1 1)
          ((1 : ℝ) : ℂ) 1 ![2, -2] j)) = 8 := by
    rw [Fin.sum_univ_two, hIδ_0, hIδ_1]
    have h0 : Complex.normSq (-2 * Complex.I) = 4 := by
      have heq : -2 * Complex.I = ((0 : ℝ) : ℂ) + ((-2 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [heq, Complex.normSq_add_mul_I]
      norm_num
    have h1 : Complex.normSq (2 * Complex.I) = 4 := by
      have heq : 2 * Complex.I = ((0 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [heq, Complex.normSq_add_mul_I]
      norm_num
    rw [h0, h1]
    norm_num
  have hα_0 : endWindingRatio 1 0 = 1 := endWindingRatio_zero_lEW one_ne_zero
  have hα_1 : endWindingRatio 1 1 = 2 := by
    rw [endWindingRatio_eq_one_add one_ne_zero]
    norm_num
  have hα_3 : endWindingRatio 1 3 = 4 := by
    rw [endWindingRatio_eq_one_add one_ne_zero]
    norm_num
  have hPCC_gen :
      ∀ lEW : ℝ, 0 ≤ lEW →
        (endWindingRatio 1 lEW * 1) *
          ∑ j : Fin 2, Complex.normSq (strandCurrentPhasor 2 (endWindingRatio 1 lEW : ℂ)
            (activeStrandImpedance 1 0 1 1) ((1 : ℝ) : ℂ) 1 2 ![2, -2] j) =
          endWindingRatio 1 lEW * (2 * (1 + 4 / (endWindingRatio 1 lEW) ^ 2)) := by
    intro lEW _
    rw [Fin.sum_univ_two, strandCurrentPhasor_def, strandCurrentPhasor_def, hIδ_0, hIδ_1]
    have h0 :
        Complex.normSq ((2 : ℂ) / (2 : ℕ) + (endWindingRatio 1 lEW : ℂ)⁻¹ * (-2 * Complex.I)) =
          1 + 4 / (endWindingRatio 1 lEW) ^ 2 := by
      have heq :
          (2 : ℂ) / (2 : ℕ) + (endWindingRatio 1 lEW : ℂ)⁻¹ * (-2 * Complex.I) =
            ((1 : ℝ) : ℂ) + ((-2 / endWindingRatio 1 lEW : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [heq, Complex.normSq_add_mul_I]
      ring
    have h1 :
        Complex.normSq ((2 : ℂ) / (2 : ℕ) + (endWindingRatio 1 lEW : ℂ)⁻¹ * (2 * Complex.I)) =
          1 + 4 / (endWindingRatio 1 lEW) ^ 2 := by
      have heq :
          (2 : ℂ) / (2 : ℕ) + (endWindingRatio 1 lEW : ℂ)⁻¹ * (2 * Complex.I) =
            ((1 : ℝ) : ℂ) + ((2 / endWindingRatio 1 lEW : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [heq, Complex.normSq_add_mul_I]
      ring
    rw [h0, h1]
    ring
  have hPCC0_gen :
      ∀ lEW : ℝ,
        (endWindingRatio 1 lEW * 1) *
          ∑ _j : Fin 2, Complex.normSq ((2 : ℂ) / (2 : ℂ)) =
          endWindingRatio 1 lEW * 2 := by
    intro lEW
    rw [Fin.sum_univ_two]
    have h1 : Complex.normSq ((2 : ℂ) / (2 : ℂ)) = 1 := by simp
    rw [h1]
    ring
  have hPCC_0 :
      (endWindingRatio 1 0 * 1) *
        ∑ j : Fin 2, Complex.normSq (strandCurrentPhasor 2 (endWindingRatio 1 0 : ℂ)
          (activeStrandImpedance 1 0 1 1) ((1 : ℝ) : ℂ) 1 2 ![2, -2] j) = 10 := by
    rw [hPCC_gen 0 le_rfl, hα_0]
    norm_num
  have hPCC_1 :
      (endWindingRatio 1 1 * 1) *
        ∑ j : Fin 2, Complex.normSq (strandCurrentPhasor 2 (endWindingRatio 1 1 : ℂ)
          (activeStrandImpedance 1 0 1 1) ((1 : ℝ) : ℂ) 1 2 ![2, -2] j) = 8 := by
    rw [hPCC_gen 1 zero_le_one, hα_1]
    norm_num
  have hPCC_3 :
      (endWindingRatio 1 3 * 1) *
        ∑ j : Fin 2, Complex.normSq (strandCurrentPhasor 2 (endWindingRatio 1 3 : ℂ)
          (activeStrandImpedance 1 0 1 1) ((1 : ℝ) : ℂ) 1 2 ![2, -2] j) = 10 := by
    rw [hPCC_gen 3 (by norm_num), hα_3]
    norm_num
  have hPCC0_0 :
      (endWindingRatio 1 0 * 1) * ∑ _j : Fin 2, Complex.normSq ((2 : ℂ) / (2 : ℂ)) = 2 := by
    rw [hPCC0_gen 0, hα_0]
    norm_num
  have hPCC0_1 :
      (endWindingRatio 1 1 * 1) * ∑ _j : Fin 2, Complex.normSq ((2 : ℂ) / (2 : ℂ)) = 4 := by
    rw [hPCC0_gen 1, hα_1]
    norm_num
  have hPCC0_3 :
      (endWindingRatio 1 3 * 1) * ∑ _j : Fin 2, Complex.normSq ((2 : ℂ) / (2 : ℂ)) = 8 := by
    rw [hPCC0_gen 3, hα_3]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, hPCC_1, hPCC_3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lEW hlEW
    exact (harmonicSystem_diag_strand_mulVec_eq_iff (by norm_num) zero_lt_one hlEW zero_lt_one
      rfl rfl 1 1 _ _ ![2, -2] 2).mpr ⟨rfl, rfl⟩
  · rw [hsum_Iδ, hα_1]
    norm_num
  · rw [hsum_Iδ]
    norm_num
  · rw [hsum_Iδ, hα_1]
    norm_num
  · rw [hPCC_1, hPCC0_1]
    norm_num
  · rw [hPCC_1, hPCC0_1, hsum_Iδ, hα_1]
    norm_num
  · rw [hPCC_1, hPCC_3]
    norm_num
  · rw [hPCC_0, hPCC0_0]
    norm_num
  · rw [hPCC_1, hPCC0_1]
    norm_num
  · rw [hPCC_3, hPCC0_3]
    norm_num
  · rw [hPCC_0, hPCC0_0, hPCC_1, hPCC0_1]
    norm_num
  · rw [hPCC_1, hPCC0_1, hPCC_3, hPCC0_3]
    norm_num
  · rw [hPCC_3, hPCC0_3]
    norm_num
  · intro lEW hlEW
    have hα_ne : endWindingRatio 1 lEW ≠ 0 := (endWindingRatio_pos zero_lt_one hlEW).ne'
    rw [hPCC_gen lEW hlEW, hPCC0_gen lEW]
    field_simp [hα_ne]

end SourceErrataCounterexamples

end Papers.arxiv_2411_07235
