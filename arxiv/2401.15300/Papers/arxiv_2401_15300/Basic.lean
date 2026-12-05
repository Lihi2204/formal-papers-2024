/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Tushar Parab, Raisa DSouza, "Two
   Laplacians for the resistance distance matrix of a graph", arXiv:2401.15300 (v1),
   https://arxiv.org/abs/2401.15300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TridiagonalSpectrum
public import PaperLib.Combinatorics.DistanceSpectrum.NormalizedLaplacian
public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Combinatorics.ElectricalNetwork.OneSum
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import PaperLib.Combinatorics.VertexSpan.BridgeMetric
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Positivity

/-!
# Resistance Distance Matrices, Resistance Laplacians, and Basic Identities

Core definitions and foundational properties from Sections 1–3 of
"Two Laplacians for the resistance distance matrix of a graph" (`arXiv:2401.15300v1`):
the resistance distance matrix `R(G)` (via the Moore–Penrose pseudoinverse of `L(G)` and
Thomson's unit-resistor effective resistance), vertex resistance transmission `RTr(v)`,
`k`-resistance transmission regularity, resistance Laplacian `R^L(G)` and resistance signless
Laplacian `R^Q(G)`, distance/resistance energy functionals, unique-path and tree coincidence,
all-ones kernel vector, positive semidefiniteness of `R^L(G)`, and the bound `r(i, j) ≤ d(i, j)`.

## Main declarations

* `Papers.arxiv_2401_15300.resDist`, `Papers.arxiv_2401_15300.resMatrix`:
  resistance distance `r(i, j)` via the Moore–Penrose pseudoinverse of `L(G)` and resistance
  matrix `R(G)`.
* `Papers.arxiv_2401_15300.resTransmission`,
  `Papers.arxiv_2401_15300.IsResTransmissionRegular`:
  vertex resistance transmission `RTr(v)` and `k`-resistance transmission regularity.
* `Papers.arxiv_2401_15300.resLapMatrix`, `Papers.arxiv_2401_15300.resSignlessLapMatrix`:
  resistance Laplacian `R^L(G)` and resistance signless Laplacian `R^Q(G)`.
* `Papers.arxiv_2401_15300.distLapEnergy`, `Papers.arxiv_2401_15300.resEnergy`,
  `Papers.arxiv_2401_15300.resLapEnergy`: distance Laplacian energy, resistance energy, and
  resistance Laplacian energy.
* `Papers.arxiv_2401_15300.resDist_le_dist`: `r(i, j) ≤ d(i, j)` for connected graphs.
* `Papers.arxiv_2401_15300.resDist_eq_dist_of_subsingleton_path`,
  `Papers.arxiv_2401_15300.resDist_eq_dist_of_existsUnique_path`,
  `Papers.arxiv_2401_15300.isTree_resDist_eq_dist`,
  `Papers.arxiv_2401_15300.isTree_resLapMatrix_eq_distLapMatrix`,
  `Papers.arxiv_2401_15300.isTree_resSignlessLapMatrix_eq_distSignlessLapMatrix`:
  coincidence of resistance and shortest-path distances along unique paths and on trees.
* `Papers.arxiv_2401_15300.resLapMatrix_mulVec_one`,
  `Papers.arxiv_2401_15300.resLapMatrix_posSemidef`:
  `R^L(G) *ᵥ 1 = 0` and positive semidefiniteness of `R^L(G)`.

## Source correspondence

* `arXiv:2401.15300v1`:
  - Definition 1.1: `distLapEnergy`
  - Definition 1.3: `resDist`, `resMatrix`
  - Theorem 1.4: `resDist_le_dist`
  - Theorem 1.5: `resDist_eq_dist_of_subsingleton_path`,
    `resDist_eq_dist_of_existsUnique_path`, `isTree_resDist_eq_dist`
  - Definition 2.1: `resTransmission`, `IsResTransmissionRegular`
  - Definition 2.2: `resLapMatrix`
  - Definition 2.3: `resSignlessLapMatrix`
  - Section 2 symmetry, singularity, and tree identities: `isSymm_resLapMatrix`,
    `isSymm_resSignlessLapMatrix`, `resLapMatrix_mulVec_one`, `det_resLapMatrix_eq_zero`,
    `isTree_resLapMatrix_eq_distLapMatrix`, `isTree_resSignlessLapMatrix_eq_distSignlessLapMatrix`
  - Theorem 2.23: `resLapMatrix_isRowDiagDominant`, `resLapMatrix_posSemidef`
  - Equation (3.1) and Definition 3.2: `resEnergy`, `resLapEnergy`
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2401_15300

section ResistanceDistance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The resistor network `(G.resistorNetwork 1)` has the same Laplacian matrix as
`G.lapMatrix ℝ`. -/
theorem laplacianMatrix_resistorNetwork_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.resistorNetwork 1).laplacianMatrix = G.lapMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_diag, SimpleGraph.lapMatrix,
      Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.diagonal_apply_eq,
      Matrix.of_apply, show (if G.Adj i i then (1 : ℝ) else 0) = 0 by simp,
      sub_zero, SimpleGraph.degree_eq_sum_if_adj]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hadj : G.Adj i k
    · simp [hadj]
    · simp [hadj]
  · rw [ElectricalNetwork.ResistorNetwork.laplacianMatrix_apply_ne _ hij, SimpleGraph.lapMatrix,
      Matrix.sub_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      Matrix.diagonal_apply_ne _ hij, Matrix.of_apply, zero_sub]
    by_cases hadj : G.Adj i j
    · simp [hadj]
    · simp [hadj]

/-- Moore–Penrose resistance distance `r(i, j)` between vertices `i` and `j` of a finite simple
graph `G`, defined as `L⁺_{ii} + L⁺_{jj} - 2 L⁺_{ij}` where `L⁺` is the Moore–Penrose
pseudoinverse of `G.lapMatrix ℝ`. -/
noncomputable def resDist (G : SimpleGraph V) (i j : V) : ℝ :=
  let _ := Classical.decRel G.Adj
  let Lpinv := (G.lapMatrix ℝ).hermitianPseudoInverse
  Lpinv i i + Lpinv j j - 2 * Lpinv i j

theorem resDist_def (G : SimpleGraph V) [dec : DecidableRel G.Adj] (i j : V) :
    resDist G i j =
      (G.lapMatrix ℝ).hermitianPseudoInverse i i +
        (G.lapMatrix ℝ).hermitianPseudoInverse j j -
        2 * (G.lapMatrix ℝ).hermitianPseudoInverse i j := by
  dsimp only [resDist]
  rw [Subsingleton.elim (Classical.decRel G.Adj) dec]

/-- On any finite simple graph `G`, `resDist G i j` equals the network Moore–Penrose effective
resistance of `G.resistorNetwork 1`. -/
theorem resDist_eq_mpEffectiveResistance (G : SimpleGraph V) (i j : V) :
    resDist G i j = (G.resistorNetwork 1).mpEffectiveResistance i j := by
  classical
  rw [resDist_def, ← laplacianMatrix_resistorNetwork_one,
    ElectricalNetwork.ResistorNetwork.mpEffectiveResistance_eq_entry]

/-- On any connected finite simple graph `G`, `resDist G i j` agrees with Thomson's unit-resistor
effective resistance `G.effectiveResistance 1 i j`. -/
theorem resDist_eq_effectiveResistance {G : SimpleGraph V} (hG : G.Connected)
    (i j : V) : resDist G i j = G.effectiveResistance 1 i j := by
  rw [resDist_eq_mpEffectiveResistance,
    ElectricalNetwork.ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected
      ((G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG),
    ← SimpleGraph.effectiveResistance_def]

@[simp, grind =]
theorem resDist_self (G : SimpleGraph V) (i : V) : resDist G i i = 0 := by
  rw [resDist_eq_mpEffectiveResistance,
    ElectricalNetwork.ResistorNetwork.mpEffectiveResistance_self]

theorem resDist_symm (G : SimpleGraph V) (i j : V) : resDist G i j = resDist G j i := by
  rw [resDist_eq_mpEffectiveResistance,
    ElectricalNetwork.ResistorNetwork.mpEffectiveResistance_symm,
    ← resDist_eq_mpEffectiveResistance]

theorem resDist_nonneg (G : SimpleGraph V) (i j : V) : 0 ≤ resDist G i j := by
  rw [resDist_eq_mpEffectiveResistance]
  exact ElectricalNetwork.ResistorNetwork.mpEffectiveResistance_nonneg _ i j

theorem resDist_pos_of_ne {G : SimpleGraph V} (hG : G.Connected) {i j : V}
    (hij : i ≠ j) : 0 < resDist G i j := by
  rw [resDist_eq_effectiveResistance hG, SimpleGraph.effectiveResistance_def]
  exact ElectricalNetwork.ResistorNetwork.effectiveResistance_pos_of_ne_of_reachable hij
    (by rw [G.resistorNetwork_supportGraph_of_pos one_pos]; exact hG.preconnected i j)

omit [DecidableEq V] in
/-- Maximum principle for a unit potential `φ` from `s` to `t` on a connected resistor network:
`φ t ≤ φ x ≤ φ s` for every vertex `x`. -/
private lemma isUnitPotential_bounds {N : ElectricalNetwork.ResistorNetwork V}
    (hN : N.Connected) {s t : V} {φ : V → ℝ} (hφ : N.IsUnitPotential s t φ) (x : V) :
    φ t ≤ φ x ∧ φ x ≤ φ s := by
  classical
  have : Nonempty V := hN.nonempty
  have hreach := hN.preconnected
  constructor
  · by_contra! hlt
    set m : ℝ := Finset.univ.inf' Finset.univ_nonempty φ
    have hmle : ∀ y : V, m ≤ φ y := fun y ↦ Finset.inf'_le φ (Finset.mem_univ y)
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty φ
    have hmlt : m < φ t := lt_of_le_of_lt (hmle x) hlt
    have hs_not_m : φ s ≠ m := by
      intro hsm
      have hnet : N.netCurrent φ s ≤ 0 := by
        rw [N.netCurrent_apply]
        exact Finset.sum_nonpos fun z _ ↦
          mul_nonpos_of_nonneg_of_nonpos (N.conductance_nonneg s z) (sub_nonpos.mpr (hsm ▸ hmle z))
      rw [hφ s] at hnet
      rcases eq_or_ne s t with rfl | hst
      · exact hmlt.ne hsm.symm
      · rw [ElectricalNetwork.unitDemand_apply_left hst] at hnet; linarith
    have ht_not_m : φ t ≠ m := hmlt.ne'
    have hall : ∀ y : V, φ y = m → ∀ z : V, N.supportGraph.Adj y z → φ z = m := by
      intro y hy z hadj
      have hpos : 0 < N.conductance y z := (N.supportGraph_adj y z).mp hadj
      have hzero : N.netCurrent φ y = 0 := by
        rw [hφ y]
        exact ElectricalNetwork.unitDemand_apply_of_ne (fun h ↦ hs_not_m (h ▸ hy))
          (fun h ↦ ht_not_m (h ▸ hy))
      have hsum0 : ∑ w : V, -(N.conductance y w * (φ y - φ w)) = 0 := by
        rw [Finset.sum_neg_distrib, ← N.netCurrent_apply, hzero, neg_zero]
      have hterm0 : -(N.conductance y z * (φ y - φ z)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ by
          have : N.conductance y w * (φ y - φ w) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (N.conductance_nonneg y w)
              (sub_nonpos.mpr (hy ▸ hmle w))
          linarith).mp hsum0 z (Finset.mem_univ z)
      have hdiff0 : φ y - φ z = 0 := by
        rcases mul_eq_zero.mp (neg_eq_zero.mp hterm0) with h | h
        · exact absurd h hpos.ne'
        · exact h
      linarith
    have hreach_m : ∀ {a w : V}, N.supportGraph.Walk a w → φ a = m → φ w = m := by
      intro a w pw ha
      induction pw with
      | nil => exact ha
      | @cons u v w' huv _ ih => exact ih (hall u ha v huv)
    obtain ⟨pt⟩ := hreach x₀ t
    exact ht_not_m (hreach_m pt hx₀.symm)
  · by_contra! hlt
    set M : ℝ := Finset.univ.sup' Finset.univ_nonempty φ
    have hleM : ∀ y : V, φ y ≤ M := fun y ↦ Finset.le_sup' φ (Finset.mem_univ y)
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty φ
    have hMgt : φ s < M := lt_of_lt_of_le hlt (hleM x)
    have ht_not_M : φ t ≠ M := by
      intro htM
      have hnet : 0 ≤ N.netCurrent φ t := by
        rw [N.netCurrent_apply]
        exact Finset.sum_nonneg fun z _ ↦
          mul_nonneg (N.conductance_nonneg t z) (sub_nonneg.mpr (htM.symm ▸ hleM z))
      rw [hφ t] at hnet
      rcases eq_or_ne s t with rfl | hst
      · exact hMgt.ne htM
      · rw [ElectricalNetwork.unitDemand_apply_right hst] at hnet; linarith
    have hs_not_M : φ s ≠ M := hMgt.ne
    have hall : ∀ y : V, φ y = M → ∀ z : V, N.supportGraph.Adj y z → φ z = M := by
      intro y hy z hadj
      have hpos : 0 < N.conductance y z := (N.supportGraph_adj y z).mp hadj
      have hzero : N.netCurrent φ y = 0 := by
        rw [hφ y]
        exact ElectricalNetwork.unitDemand_apply_of_ne (fun h ↦ hs_not_M (h ▸ hy))
          (fun h ↦ ht_not_M (h ▸ hy))
      have hsum0 : ∑ w : V, N.conductance y w * (φ y - φ w) = 0 := by
        rw [← N.netCurrent_apply]; exact hzero
      have hterm0 : N.conductance y z * (φ y - φ z) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
          mul_nonneg (N.conductance_nonneg y w) (sub_nonneg.mpr (hy.symm ▸ hleM w))).mp
          hsum0 z (Finset.mem_univ z)
      have hdiff0 : φ y - φ z = 0 := (mul_eq_zero.mp hterm0).resolve_left hpos.ne'
      linarith
    have hreach_M : ∀ {a w : V}, N.supportGraph.Walk a w → φ a = M → φ w = M := by
      intro a w pw ha
      induction pw with
      | nil => exact ha
      | @cons u v w' huv _ ih => exact ih (hall u ha v huv)
    obtain ⟨ps⟩ := hreach x₀ s
    exact hs_not_M (hreach_M ps hx₀.symm)

/-- Triangle inequality for resistance distance on a connected graph:
`r(i, k) ≤ r(i, j) + r(j, k)`. -/
theorem resDist_triangle {G : SimpleGraph V} (hG : G.Connected) (i j k : V) :
    resDist G i k ≤ resDist G i j + resDist G j k := by
  set N := G.resistorNetwork 1
  have hN : N.Connected := (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG
  have hreach := hN.preconnected
  obtain ⟨ψ₁, hψ₁⟩ := (N.exists_isUnitPotential_iff_reachable i j).mpr (hreach i j)
  obtain ⟨ψ₂, hψ₂⟩ := (N.exists_isUnitPotential_iff_reachable j k).mpr (hreach j k)
  have hψ : N.IsUnitPotential i k (fun x ↦ ψ₁ x + ψ₂ x) := fun x ↦ by
    have hadd := congrFun (N.laplacianLin.map_add ψ₁ ψ₂) x
    simp only [ElectricalNetwork.ResistorNetwork.laplacianLin_apply, Pi.add_apply] at hadd
    change N.netCurrent (fun y ↦ ψ₁ y + ψ₂ y) x = N.netCurrent ψ₁ x + N.netCurrent ψ₂ x at hadd
    rw [hadd, hψ₁ x, hψ₂ x]
    classical
    simp only [ElectricalNetwork.unitDemand_def]
    ring
  have hik : resDist G i k = (ψ₁ i + ψ₂ i) - (ψ₁ k + ψ₂ k) := by
    rw [resDist_eq_effectiveResistance hG, SimpleGraph.effectiveResistance_def,
      N.effectiveResistance_eq_of_isUnitPotential hψ]
  have hij : resDist G i j = ψ₁ i - ψ₁ j := by
    rw [resDist_eq_effectiveResistance hG, SimpleGraph.effectiveResistance_def,
      N.effectiveResistance_eq_of_isUnitPotential hψ₁]
  have hjk : resDist G j k = ψ₂ j - ψ₂ k := by
    rw [resDist_eq_effectiveResistance hG, SimpleGraph.effectiveResistance_def,
      N.effectiveResistance_eq_of_isUnitPotential hψ₂]
  have h1 : ψ₁ j ≤ ψ₁ k := (isUnitPotential_bounds hN hψ₁ k).1
  have h2 : ψ₂ i ≤ ψ₂ j := (isUnitPotential_bounds hN hψ₂ i).2
  linarith

/-- For adjacent vertices `u, v` in a connected graph, `r(u, v) ≤ 1`. -/
theorem resDist_le_one_of_adj {G : SimpleGraph V} (hG : G.Connected) {u v : V}
    (hadj : G.Adj u v) : resDist G u v ≤ 1 := by
  rw [resDist_eq_effectiveResistance hG, SimpleGraph.effectiveResistance_def]
  set N := G.resistorNetwork 1
  let θ : V → V → ℝ := fun x y ↦ if x = u ∧ y = v then 1 else if x = v ∧ y = u then -1 else 0
  have huv : u ≠ v := hadj.ne
  have hθ : N.IsUnitFlow u v θ := by
    refine ⟨⟨fun x y ↦ ?_, fun x y hc ↦ ?_⟩, fun x ↦ ?_⟩
    · by_cases h1 : x = u ∧ y = v
      · rcases h1 with ⟨hx, hy⟩; subst hx hy
        simp [θ, huv, huv.symm]
      · by_cases h2 : x = v ∧ y = u
        · rcases h2 with ⟨hx, hy⟩; subst hx hy
          simp [θ, huv, huv.symm]
        · have h3 : ¬ (y = u ∧ x = v) := fun ⟨a, b⟩ ↦ h2 ⟨b, a⟩
          have h4 : ¬ (y = v ∧ x = u) := fun ⟨a, b⟩ ↦ h1 ⟨b, a⟩
          simp [θ, h1, h2, h3, h4]
    · by_cases h1 : x = u ∧ y = v
      · exfalso
        have hpos : (0 : ℝ) < N.conductance x y := by
          rw [h1.1, h1.2, SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj]
          norm_num
        linarith
      · by_cases h2 : x = v ∧ y = u
        · exfalso
          have hpos : (0 : ℝ) < N.conductance x y := by
            rw [h2.1, h2.2, SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj.symm]
            norm_num
          linarith
        · simp [θ, h1, h2]
    · rw [ElectricalNetwork.flowDivergence_apply]
      by_cases hxu : x = u
      · rw [hxu, Finset.sum_eq_single v]
        · simp [θ, ElectricalNetwork.unitDemand_apply_left huv]
        · intro y _ hy
          simp [θ, huv, hy]
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · by_cases hxv : x = v
        · rw [hxv, Finset.sum_eq_single u]
          · simp [θ, huv.symm, ElectricalNetwork.unitDemand_apply_right huv]
          · intro y _ hy
            simp [θ, huv.symm, hy]
          · intro hu; exact absurd (Finset.mem_univ u) hu
        · rw [ElectricalNetwork.unitDemand_apply_of_ne hxu hxv]
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          simp [θ, hxu, hxv]
  refine (ElectricalNetwork.ResistorNetwork.effectiveResistance_le_flowEnergy hθ).trans_eq ?_
  rw [ElectricalNetwork.ResistorNetwork.flowEnergy_def]
  have hterm : ∀ x y : V, N.resistance x y * θ x y ^ 2 =
      if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then 1 else 0 := fun x y ↦ by
    by_cases h1 : x = u ∧ y = v
    · have hres : N.resistance x y = 1 := by
        rw [ElectricalNetwork.ResistorNetwork.resistance_def, h1.1, h1.2,
          SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj]
        norm_num
      rw [hres]
      simp [θ, h1]
    · by_cases h2 : x = v ∧ y = u
      · have hres : N.resistance x y = 1 := by
          rw [ElectricalNetwork.ResistorNetwork.resistance_def, h2.1, h2.2,
            SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj.symm]
          norm_num
        rw [hres]
        simp [θ, h2]
      · simp [θ, h1, h2]
  simp_rw [hterm]
  have hsum_u : ∑ y : V, (if (u = u ∧ y = v) ∨ (u = v ∧ y = u) then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro y _ hy; simp [hy, huv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hsum_v : ∑ y : V, (if (v = u ∧ y = v) ∨ (v = v ∧ y = u) then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro y _ hy; simp [hy, huv.symm]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have hsum_other : ∀ x : V, x ≠ u → x ≠ v →
      ∑ y : V, (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then (1 : ℝ) else 0) = 0 :=
    fun x hxu hxv ↦ Finset.sum_eq_zero fun y _ ↦ by simp [hxu, hxv]
  have htot :
      ∑ x : V, ∑ y : V, (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then (1 : ℝ) else 0) = 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hsum_u]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩), hsum_v]
    have hrest : ∑ x ∈ (Finset.univ.erase u).erase v,
        ∑ y : V, (if (x = u ∧ y = v) ∨ (x = v ∧ y = u) then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦
        hsum_other x (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx))
          (Finset.ne_of_mem_erase hx)
    rw [hrest]; norm_num
  rw [htot]; norm_num

private lemma resDist_le_walk_length {G : SimpleGraph V} (hG : G.Connected) :
    ∀ {u v : V} (p : G.Walk u v), resDist G u v ≤ (p.length : ℝ)
  | u, _, .nil => by simp
  | u, w, @SimpleGraph.Walk.cons _ _ _ v _ hadj p' => by
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have htri := resDist_triangle hG u v w
    have hstep := resDist_le_one_of_adj hG hadj
    have hrest := resDist_le_walk_length hG p'
    linarith

/-- For any connected graph `G` and vertices `i, j`, resistance distance never exceeds shortest-path
distance: `r(i, j) ≤ d(i, j)`. -/
theorem resDist_le_dist {G : SimpleGraph V} (hG : G.Connected) (i j : V) :
    resDist G i j ≤ (G.dist i j : ℝ) := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist i j
  rw [← hp]
  exact resDist_le_walk_length hG p

omit [DecidableEq V] in
private lemma isUnitPotential_bridge {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    (hb : G.IsBridge s(u, v)) :
    ∃ ψ : V → ℝ,
      (G.resistorNetwork 1).IsUnitPotential u v ψ ∧
        (∀ x ∈ G.bridgeReachSet u v, ψ x = 1) ∧
        (∀ x ∉ G.bridgeReachSet u v, ψ x = 0) := by
  classical
  let ψ : V → ℝ := fun x ↦ if x ∈ G.bridgeReachSet u v then 1 else 0
  have hψ_in : ∀ x ∈ G.bridgeReachSet u v, ψ x = 1 :=
    fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hψ_out : ∀ x ∉ G.bridgeReachSet u v, ψ x = 0 :=
    fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx
  refine ⟨ψ, ?_, hψ_in, hψ_out⟩
  have huv : u ≠ v := hadj.ne
  have hu_mem : u ∈ G.bridgeReachSet u v := G.self_mem_bridgeReachSet u v
  have hv_not : v ∉ G.bridgeReachSet u v := hb.notMem_bridgeReachSet
  intro x
  rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply]
  by_cases hxu : x = u
  · subst hxu
    rw [ElectricalNetwork.unitDemand_apply_left huv,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hmain : (G.resistorNetwork 1).conductance x v * (ψ x - ψ v) = 1 := by
      rw [SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj, hψ_in x hu_mem,
        hψ_out v hv_not]
      norm_num
    have hrest : ∑ y ∈ Finset.univ.erase v,
        (G.resistorNetwork 1).conductance x y * (ψ x - ψ y) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by
        have hyv : y ≠ v := Finset.ne_of_mem_erase hy
        by_cases hxy : G.Adj x y
        · have hy_mem : y ∈ G.bridgeReachSet x v := by
            by_contra hy_not
            exact hyv (SimpleGraph.eq_of_mem_bridgeReachSet_of_notMem_of_adj hu_mem hy_not hxy).2
          rw [hψ_in x hu_mem, hψ_in y hy_mem, sub_self, mul_zero]
        · rw [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 hxy, zero_mul]
    rw [hmain, hrest, add_zero]
  · by_cases hxv : x = v
    · subst hxv
      rw [ElectricalNetwork.unitDemand_apply_right huv,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hmain : (G.resistorNetwork 1).conductance x u * (ψ x - ψ u) = -1 := by
        rw [SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj.symm, hψ_out x hv_not,
          hψ_in u hu_mem]
        norm_num
      have hrest : ∑ y ∈ Finset.univ.erase u,
          (G.resistorNetwork 1).conductance x y * (ψ x - ψ y) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by
          have hyu : y ≠ u := Finset.ne_of_mem_erase hy
          by_cases hxy : G.Adj x y
          · have hy_not : y ∉ G.bridgeReachSet u x := fun hy_mem ↦
              hyu (SimpleGraph.eq_of_mem_bridgeReachSet_of_notMem_of_adj hy_mem hv_not hxy.symm).1
            rw [hψ_out x hv_not, hψ_out y hy_not, sub_self, mul_zero]
          · rw [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 hxy, zero_mul]
      rw [hmain, hrest, add_zero]
    · rw [ElectricalNetwork.unitDemand_apply_of_ne hxu hxv]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hxy : G.Adj x y
      · have heq_mem : x ∈ G.bridgeReachSet u v ↔ y ∈ G.bridgeReachSet u v := by
          constructor
          · intro hx_mem
            by_contra hy_not
            exact hxu (SimpleGraph.eq_of_mem_bridgeReachSet_of_notMem_of_adj hx_mem hy_not hxy).1
          · intro hy_mem
            by_contra hx_not
            exact hxv
              (SimpleGraph.eq_of_mem_bridgeReachSet_of_notMem_of_adj hy_mem hx_not hxy.symm).2
        by_cases hx_mem : x ∈ G.bridgeReachSet u v
        · rw [hψ_in x hx_mem, hψ_in y (heq_mem.mp hx_mem), sub_self, mul_zero]
        · have hy_not : y ∉ G.bridgeReachSet u v := fun hy ↦ hx_mem (heq_mem.mpr hy)
          rw [hψ_out x hx_mem, hψ_out y hy_not, sub_self, mul_zero]
      · rw [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 hxy, zero_mul]

private lemma resDist_eq_walk_length_of_forall_isBridge {G : SimpleGraph V} (hG : G.Connected) :
    ∀ {u w : V} (q : G.Walk u w), q.IsPath → (∀ e ∈ q.edges, G.IsBridge e) →
      resDist G u w = (q.length : ℝ)
  | u, _, .nil, _, _ => by simp
  | u, w, @SimpleGraph.Walk.cons _ _ _ v _ hadj q', hq, hbr => by
    have hq' : q'.IsPath := hq.of_cons
    have hu_not_supp : u ∉ q'.support := (SimpleGraph.Walk.cons_isPath_iff hadj q').mp hq |>.2
    have he_not_q' : s(u, v) ∉ q'.edges := fun hmem ↦
      hu_not_supp (q'.fst_mem_support_of_mem_edges hmem)
    have hbuv : G.IsBridge s(u, v) := hbr s(u, v) (by simp)
    have hbr' : ∀ e ∈ q'.edges, G.IsBridge e := fun e he ↦ hbr e (List.mem_cons_of_mem _ he)
    have ih : resDist G v w = (q'.length : ℝ) :=
      resDist_eq_walk_length_of_forall_isBridge hG q' hq' hbr'
    set N := G.resistorNetwork 1
    have hN : N.Connected := (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hG
    obtain ⟨ψ, hψ_unit, hψ_in, hψ_out⟩ := isUnitPotential_bridge hadj hbuv
    obtain ⟨Ψ', hΨ'_unit⟩ :=
      (N.exists_isUnitPotential_iff_reachable v w).mpr (hN.preconnected v w)
    have hsum_unit : N.IsUnitPotential u w (fun x ↦ ψ x + Ψ' x) := fun x ↦ by
      have hadd := congrFun (N.laplacianLin.map_add ψ Ψ') x
      simp only [ElectricalNetwork.ResistorNetwork.laplacianLin_apply, Pi.add_apply] at hadd
      change N.netCurrent (fun y ↦ ψ y + Ψ' y) x = N.netCurrent ψ x + N.netCurrent Ψ' x at hadd
      rw [hadd, hψ_unit x, hΨ'_unit x]
      classical
      simp only [ElectricalNetwork.unitDemand_def]
      ring
    have hu_mem : u ∈ G.bridgeReachSet u v := G.self_mem_bridgeReachSet u v
    have he_swap_not_q' : s(v, u) ∉ q'.edges := by rwa [Sym2.eq_swap]
    have hw_mem_vu : w ∈ G.bridgeReachSet v u :=
      q'.mem_bridgeReachSet_of_mem_support_of_notMem_edges (G.self_mem_bridgeReachSet v u)
        he_swap_not_q' q'.end_mem_support
    have hw_not_uv : w ∉ G.bridgeReachSet u v :=
      Set.disjoint_right.mp hbuv.disjoint_bridgeReachSet hw_mem_vu
    have hψu : ψ u = 1 := hψ_in u hu_mem
    have hψw : ψ w = 0 := hψ_out w hw_not_uv
    have hΨ'_uv : Ψ' u = Ψ' v := by
      have hv_not_uv : v ∉ G.bridgeReachSet u v := hbuv.notMem_bridgeReachSet
      classical
      let S : Finset V := Finset.univ.filter (· ∈ G.bridgeReachSet u v)
      have hsum0 : ∑ x ∈ S, N.netCurrent Ψ' x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx_mem : x ∈ G.bridgeReachSet u v := (Finset.mem_filter.mp hx).2
          have hxv : x ≠ v := fun h ↦ hv_not_uv (h ▸ hx_mem)
          have hxw : x ≠ w := fun h ↦ hw_not_uv (h ▸ hx_mem)
          rw [hΨ'_unit x, ElectricalNetwork.unitDemand_apply_of_ne hxv hxw]
      have hsum_eq : ∑ x ∈ S, N.netCurrent Ψ' x = Ψ' u - Ψ' v := by
        simp_rw [N.netCurrent_apply]
        have hsplit : ∀ x ∈ S,
            ∑ y : V, N.conductance x y * (Ψ' x - Ψ' y) =
              (∑ y ∈ S, N.conductance x y * (Ψ' x - Ψ' y)) +
                ∑ y ∈ Sᶜ, N.conductance x y * (Ψ' x - Ψ' y) := fun x _ ↦
          (Finset.sum_add_sum_compl S _).symm
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        have hinter : ∑ x ∈ S, ∑ y ∈ S, N.conductance x y * (Ψ' x - Ψ' y) = 0 := by
          have hswap : ∑ x ∈ S, ∑ y ∈ S, N.conductance x y * (Ψ' x - Ψ' y) =
              -(∑ x ∈ S, ∑ y ∈ S, N.conductance x y * (Ψ' x - Ψ' y)) := by
            conv_lhs => rw [Finset.sum_comm]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [N.conductance_symm y x]
            ring
          linarith
        have hcross : ∑ x ∈ S, ∑ y ∈ Sᶜ, N.conductance x y * (Ψ' x - Ψ' y) = Ψ' u - Ψ' v := by
          have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_mem⟩
          have hvSc : v ∈ Sᶜ := by
            rw [Finset.mem_compl, Finset.mem_filter]
            exact fun ⟨_, h⟩ ↦ hv_not_uv h
          rw [← Finset.add_sum_erase _ _ huS]
          have hrest_x : ∑ x ∈ S.erase u, ∑ y ∈ Sᶜ, N.conductance x y * (Ψ' x - Ψ' y) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ by
              have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
              have hx_mem : x ∈ G.bridgeReachSet u v :=
                (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
              have hy_not : y ∉ G.bridgeReachSet u v := fun h ↦
                Finset.mem_compl.mp hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
              have hnadj : ¬ G.Adj x y := fun hxy ↦
                hxu (SimpleGraph.eq_of_mem_bridgeReachSet_of_notMem_of_adj hx_mem hy_not hxy).1
              rw [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 hnadj, zero_mul]
          rw [hrest_x, add_zero, ← Finset.add_sum_erase _ _ hvSc]
          have hrest_y : ∑ y ∈ Sᶜ.erase v, N.conductance u y * (Ψ' u - Ψ' y) = 0 :=
            Finset.sum_eq_zero fun y hy ↦ by
              have hyv : y ≠ v := (Finset.mem_erase.mp hy).1
              have hy_not : y ∉ G.bridgeReachSet u v := fun h ↦
                Finset.mem_compl.mp (Finset.mem_of_mem_erase hy)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
              have hnadj : ¬ G.Adj u y := fun huy ↦
                hyv (SimpleGraph.eq_of_mem_bridgeReachSet_of_notMem_of_adj hu_mem hy_not huy).2
              rw [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 hnadj, zero_mul]
          rw [hrest_y, add_zero, SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj,
            inv_one, one_mul]
        rw [hinter, hcross, zero_add]
      linarith
    have huw : resDist G u w = (ψ u + Ψ' u) - (ψ w + Ψ' w) := by
      rw [resDist_eq_effectiveResistance hG, SimpleGraph.effectiveResistance_def,
        N.effectiveResistance_eq_of_isUnitPotential hsum_unit]
    have hvw : resDist G v w = Ψ' v - Ψ' w := by
      rw [resDist_eq_effectiveResistance hG, SimpleGraph.effectiveResistance_def,
        N.effectiveResistance_eq_of_isUnitPotential hΨ'_unit]
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

omit [Fintype V] [DecidableEq V] in
private lemma walk_forall_isBridge_of_subsingleton_path {G : SimpleGraph V} {i j : V}
    (huniq : Subsingleton (G.Path i j)) :
    ∀ {a : V} (q₁ : G.Walk i a) (q₂ : G.Walk a j),
      (q₁.append q₂).IsPath → ∀ e ∈ q₂.edges, G.IsBridge e
  | a, q₁, .nil, _, e, he => by simp at he
  | u, q₁, @SimpleGraph.Walk.cons _ _ _ v _ hadj q₂', hpath, e, he => by
    classical
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · rw [SimpleGraph.isBridge_iff]
      intro hreach
      obtain ⟨r, hr_not⟩ := SimpleGraph.reachable_deleteEdges_iff_exists_walk.mp hreach
      have hnd : (q₁.append (.cons hadj q₂')).edges.Nodup :=
        (q₁.append (.cons hadj q₂')).edges_nodup_of_support_nodup hpath.support_nodup
      rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
        List.nodup_append] at hnd
      have he_not_q₁ : s(u, v) ∉ q₁.edges := fun hmem ↦
        hnd.2.2 s(u, v) hmem s(u, v) List.mem_cons_self rfl
      have he_not_q₂' : s(u, v) ∉ q₂'.edges := (List.nodup_cons.mp hnd.2.1).1
      let w : G.Walk i j := q₁.append (r.append q₂')
      have he_not_w : s(u, v) ∉ w.edges := by
        simp only [w, SimpleGraph.Walk.edges_append, List.mem_append]
        rintro (h1 | h2 | h3)
        · exact he_not_q₁ h1
        · exact hr_not h2
        · exact he_not_q₂' h3
      have he_not_bypass : s(u, v) ∉ w.bypass.edges := fun hm ↦
        he_not_w (w.edges_bypass_subset_edges hm)
      have hp_eq : (w.toPath : G.Path i j) = ⟨q₁.append (.cons hadj q₂'), hpath⟩ :=
        huniq.elim _ _
      have he_in : s(u, v) ∈ (q₁.append (.cons hadj q₂')).edges := by
        rw [SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons]
        exact List.mem_append_right _ List.mem_cons_self
      have hwalk_eq : w.bypass = q₁.append (.cons hadj q₂') := congrArg Subtype.val hp_eq
      rw [← hwalk_eq] at he_in
      exact he_not_bypass he_in
    · have hassoc : (q₁.append (SimpleGraph.Walk.cons hadj .nil)).append q₂' =
          q₁.append (.cons hadj q₂') := by
        rw [← SimpleGraph.Walk.append_assoc]
        simp
      exact walk_forall_isBridge_of_subsingleton_path huniq
        (q₁.append (SimpleGraph.Walk.cons hadj .nil)) q₂' (hassoc.symm ▸ hpath) e he'

/-- If there is at most one simple path from `i` to `j` in a connected graph `G`, then resistance
distance equals shortest-path distance: `r(i, j) = d(i, j)`. -/
theorem resDist_eq_dist_of_subsingleton_path {G : SimpleGraph V} (hG : G.Connected) {i j : V}
    (huniq : Subsingleton (G.Path i j)) :
    resDist G i j = (G.dist i j : ℝ) := by
  obtain ⟨q, hq_len⟩ := hG.exists_walk_length_eq_dist i j
  have hq_path : q.IsPath := q.isPath_of_length_eq_dist hq_len
  have hbr : ∀ e ∈ q.edges, G.IsBridge e :=
    walk_forall_isBridge_of_subsingleton_path huniq .nil q (by simpa using hq_path)
  rw [← hq_len]
  exact resDist_eq_walk_length_of_forall_isBridge hG q hq_path hbr

/-- If there is a unique simple path from `i` to `j` in a connected graph `G`, then resistance
distance equals shortest-path distance: `r(i, j) = d(i, j)`. -/
theorem resDist_eq_dist_of_existsUnique_path {G : SimpleGraph V} (hG : G.Connected) {i j : V}
    (huniq : ∃! p : G.Walk i j, p.IsPath) :
    resDist G i j = (G.dist i j : ℝ) := by
  refine resDist_eq_dist_of_subsingleton_path hG ⟨fun p₁ p₂ ↦ ?_⟩
  rcases huniq with ⟨p, hp, hup⟩
  exact Subtype.ext ((hup p₁.1 p₁.2).trans (hup p₂.1 p₂.2).symm)

/-- If `T` is a tree, resistance distance equals shortest-path distance: `r(i, j) = d(i, j)`. -/
theorem isTree_resDist_eq_dist {T : SimpleGraph V} (hT : T.IsTree) (i j : V) :
    resDist T i j = (T.dist i j : ℝ) :=
  resDist_eq_dist_of_existsUnique_path hT.connected (hT.existsUnique_path i j)

/-- The resistance distance matrix `R(G)` whose `(i, j)`-entry is `r(i, j)`. -/
noncomputable def resMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ resDist G i j

theorem resMatrix_def (G : SimpleGraph V) :
    resMatrix G = Matrix.of fun i j ↦ resDist G i j := rfl

@[simp, grind =]
theorem resMatrix_apply (G : SimpleGraph V) (i j : V) : resMatrix G i j = resDist G i j := rfl

@[grind =]
theorem resMatrix_apply_self (G : SimpleGraph V) (i : V) : resMatrix G i i = 0 :=
  resDist_self G i

theorem isSymm_resMatrix (G : SimpleGraph V) : (resMatrix G).IsSymm := by
  ext i j; exact resDist_symm G j i

theorem isHermitian_resMatrix (G : SimpleGraph V) : (resMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_resMatrix G)

end ResistanceDistance

section MatricesAndEnergies

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The resistance transmission `RTr(v)` of a vertex `v`, defined as `∑ u, r(u, v)`. -/
noncomputable def resTransmission (G : SimpleGraph V) (v : V) : ℝ :=
  ∑ u : V, resDist G u v

theorem resTransmission_def (G : SimpleGraph V) (v : V) :
    resTransmission G v = ∑ u : V, resDist G u v := rfl

theorem resTransmission_eq_sum_row (G : SimpleGraph V) (v : V) :
    resTransmission G v = ∑ u : V, resDist G v u := by
  rw [resTransmission_def]
  exact Finset.sum_congr rfl fun u _ ↦ resDist_symm G u v

theorem resTransmission_nonneg (G : SimpleGraph V) (v : V) : 0 ≤ resTransmission G v :=
  Finset.sum_nonneg fun u _ ↦ resDist_nonneg G u v

/-- A graph `G` is `k`-resistance transmission regular if `RTr(v) = k` for every `v : V`. -/
def IsResTransmissionRegular (G : SimpleGraph V) (k : ℝ) : Prop :=
  ∀ v : V, resTransmission G v = k

theorem isResTransmissionRegular_def (G : SimpleGraph V) (k : ℝ) :
    IsResTransmissionRegular G k ↔ ∀ v : V, resTransmission G v = k := Iff.rfl

@[simp, grind =]
theorem isResTransmissionRegular_iff (G : SimpleGraph V) (k : ℝ) :
    IsResTransmissionRegular G k ↔ ∀ v : V, resTransmission G v = k := Iff.rfl

/-- The resistance Laplacian matrix `R^L(G) = Diag(RTr) - R(G)`. -/
noncomputable def resLapMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal (resTransmission G) - resMatrix G

theorem resLapMatrix_def (G : SimpleGraph V) :
    resLapMatrix G = Matrix.diagonal (resTransmission G) - resMatrix G := rfl

@[simp, grind =]
theorem resLapMatrix_apply_self (G : SimpleGraph V) (i : V) :
    resLapMatrix G i i = resTransmission G i := by
  simp [resLapMatrix_def]

@[simp, grind =]
theorem resLapMatrix_apply_of_ne (G : SimpleGraph V) {i j : V} (hij : i ≠ j) :
    resLapMatrix G i j = -resDist G i j := by
  simp [resLapMatrix_def, hij]

/-- The resistance signless Laplacian matrix `R^Q(G) = Diag(RTr) + R(G)`. -/
noncomputable def resSignlessLapMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  Matrix.diagonal (resTransmission G) + resMatrix G

theorem resSignlessLapMatrix_def (G : SimpleGraph V) :
    resSignlessLapMatrix G = Matrix.diagonal (resTransmission G) + resMatrix G := rfl

@[simp, grind =]
theorem resSignlessLapMatrix_apply_self (G : SimpleGraph V) (i : V) :
    resSignlessLapMatrix G i i = resTransmission G i := by
  simp [resSignlessLapMatrix_def]

@[simp, grind =]
theorem resSignlessLapMatrix_apply_of_ne (G : SimpleGraph V) {i j : V} (hij : i ≠ j) :
    resSignlessLapMatrix G i j = resDist G i j := by
  simp [resSignlessLapMatrix_def, hij]

theorem isSymm_resLapMatrix (G : SimpleGraph V) : (resLapMatrix G).IsSymm :=
  (Matrix.isSymm_diagonal _).sub (isSymm_resMatrix G)

theorem isHermitian_resLapMatrix (G : SimpleGraph V) : (resLapMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_resLapMatrix G)

theorem isSymm_resSignlessLapMatrix (G : SimpleGraph V) : (resSignlessLapMatrix G).IsSymm :=
  (Matrix.isSymm_diagonal _).add (isSymm_resMatrix G)

theorem isHermitian_resSignlessLapMatrix (G : SimpleGraph V) :
    (resSignlessLapMatrix G).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_resSignlessLapMatrix G)

/-- If `G` is `k`-resistance transmission regular, `R^L(G) = k • 1 - R(G)`. -/
theorem isResTransmissionRegular_resLapMatrix_eq {G : SimpleGraph V} {k : ℝ}
    (hreg : IsResTransmissionRegular G k) :
    resLapMatrix G = k • (1 : Matrix V V ℝ) - resMatrix G := by
  rw [resLapMatrix_def]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hreg i]
  · simp [hij]

/-- If `G` is `k`-resistance transmission regular, `R^Q(G) = k • 1 + R(G)`. -/
theorem isResTransmissionRegular_resSignlessLapMatrix_eq {G : SimpleGraph V} {k : ℝ}
    (hreg : IsResTransmissionRegular G k) :
    resSignlessLapMatrix G = k • (1 : Matrix V V ℝ) + resMatrix G := by
  rw [resSignlessLapMatrix_def]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hreg i]
  · simp [hij]

/-- The row sums of `R^L(G)` vanish, so `R^L(G) *ᵥ 1 = 0`. -/
theorem resLapMatrix_mulVec_one (G : SimpleGraph V) : resLapMatrix G *ᵥ (1 : V → ℝ) = 0 := by
  ext i
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hterm : ∀ j : V, resLapMatrix G i j * (1 : V → ℝ) j =
      if i = j then resTransmission G i else -resDist G i j := fun j ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrtr : resTransmission G i = ∑ x ∈ Finset.univ.erase i, resDist G i x := by
    rw [resTransmission_eq_sum_row, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      resDist_self, zero_add]
  have hsum : ∑ x ∈ Finset.univ.erase i,
      (if i = x then resTransmission G i else -resDist G i x) =
      -∑ x ∈ Finset.univ.erase i, resDist G i x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [(Finset.mem_erase.mp hx).1.symm]
  rw [ite_eq_left rfl, hsum]; linarith

/-- When `V` is nonempty, `0` is an eigenvalue of `R^L(G)` with eigenvector `1`, so `R^L(G)` is
singular (`det (R^L(G)) = 0`). -/
theorem det_resLapMatrix_eq_zero [Nonempty V] (G : SimpleGraph V) :
    (resLapMatrix G).det = 0 :=
  Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (resLapMatrix_mulVec_one G)
    (i := Classical.arbitrary V) (mem_nonZeroDivisors_iff_ne_zero.mpr one_ne_zero)

/-- On a tree, resistance transmission equals shortest-path transmission. -/
theorem isTree_resTransmission_eq_transmission {T : SimpleGraph V} (hT : T.IsTree) (v : V) :
    resTransmission T v = (T.transmission v : ℝ) := by
  rw [resTransmission_def, SimpleGraph.transmission_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [isTree_resDist_eq_dist hT u v, SimpleGraph.dist_comm]

/-- On a tree, `R(T) = D(T)`. -/
theorem isTree_resMatrix_eq_distanceMatrix {T : SimpleGraph V} (hT : T.IsTree) :
    resMatrix T = T.distanceMatrix ℝ := by
  ext i j
  rw [resMatrix_apply, SimpleGraph.distanceMatrix_apply, isTree_resDist_eq_dist hT]

/-- On a tree, `R^L(T) = D^L(T)`. -/
theorem isTree_resLapMatrix_eq_distLapMatrix {T : SimpleGraph V} (hT : T.IsTree) :
    resLapMatrix T = T.distLapMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [resLapMatrix_apply_self, SimpleGraph.distLapMatrix_apply_self,
      isTree_resTransmission_eq_transmission hT]
  · rw [resLapMatrix_apply_of_ne _ hij, SimpleGraph.distLapMatrix_apply_of_ne _ ℝ hij,
      isTree_resDist_eq_dist hT]

/-- On a tree, `R^Q(T) = D^Q(T)`. -/
theorem isTree_resSignlessLapMatrix_eq_distSignlessLapMatrix {T : SimpleGraph V} (hT : T.IsTree) :
    resSignlessLapMatrix T = T.distSignlessLapMatrix ℝ := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [resSignlessLapMatrix_apply_self, SimpleGraph.distSignlessLapMatrix_apply_eq,
      isTree_resTransmission_eq_transmission hT]
  · rw [resSignlessLapMatrix_apply_of_ne _ hij, SimpleGraph.distSignlessLapMatrix_apply_ne _ ℝ hij,
      isTree_resDist_eq_dist hT]

/-- The resistance Laplacian `R^L(G)` is row diagonally dominant for every finite graph `G`. -/
theorem resLapMatrix_isRowDiagDominant (G : SimpleGraph V) :
    Matrix.IsRowDiagDominant (resLapMatrix G) := by
  intro i
  rw [Matrix.offDiagRowSum_def, resLapMatrix_apply_self, Real.norm_eq_abs,
    abs_of_nonneg (resTransmission_nonneg G i)]
  have hsum : ∑ j ∈ Finset.univ.erase i, ‖resLapMatrix G i j‖ =
      ∑ j ∈ Finset.univ.erase i, resDist G i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [resLapMatrix_apply_of_ne _ (Finset.ne_of_mem_erase hj).symm, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg (resDist_nonneg G i j)]
  rw [hsum, resTransmission_eq_sum_row, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    resDist_self, zero_add]

/-- The resistance Laplacian matrix `R^L(G)` is positive semidefinite for every finite graph `G`. -/
theorem resLapMatrix_posSemidef (G : SimpleGraph V) : (resLapMatrix G).PosSemidef :=
  (isHermitian_resLapMatrix G).posSemidef_of_isRowDiagDominant
    (fun i ↦ by rw [RCLike.re_to_real, resLapMatrix_apply_self]; exact resTransmission_nonneg G i)
    (resLapMatrix_isRowDiagDominant G)

/-- Distance Laplacian energy `LE_D(G) = ∑ i, |δᵢ^L - (1/n) ∑ j, Tr(j)|` of a finite graph `G`. -/
noncomputable def distLapEnergy (G : SimpleGraph V) : ℝ :=
  let avgTr : ℝ := (∑ j : V, (G.transmission j : ℝ)) / (Fintype.card V : ℝ)
  ∑ i : Fin (Fintype.card V), |(G.isHermitian_distLapMatrix ℝ).eigenvalues₀ i - avgTr|

theorem distLapEnergy_def (G : SimpleGraph V) :
    distLapEnergy G =
      ∑ i : Fin (Fintype.card V),
        |(G.isHermitian_distLapMatrix ℝ).eigenvalues₀ i -
          (∑ j : V, (G.transmission j : ℝ)) / (Fintype.card V : ℝ)| := rfl

/-- Resistance distance energy `E_R(G) = ∑ i, |γᵢ|` where `γᵢ` are the eigenvalues of `R(G)`. -/
noncomputable def resEnergy (G : SimpleGraph V) : ℝ :=
  ∑ i : Fin (Fintype.card V), |(isHermitian_resMatrix G).eigenvalues₀ i|

theorem resEnergy_def (G : SimpleGraph V) :
    resEnergy G = ∑ i : Fin (Fintype.card V), |(isHermitian_resMatrix G).eigenvalues₀ i| := rfl

/-- Resistance Laplacian energy `LE_R(G) = ∑ i, |γᵢ^L - (1/n) ∑ j, U_j|` where `γᵢ^L` are the
eigenvalues of `R^L(G)` and `U_j = RTr(j)`. -/
noncomputable def resLapEnergy (G : SimpleGraph V) : ℝ :=
  let avgRTr : ℝ := (∑ j : V, resTransmission G j) / (Fintype.card V : ℝ)
  ∑ i : Fin (Fintype.card V), |(isHermitian_resLapMatrix G).eigenvalues₀ i - avgRTr|

theorem resLapEnergy_def (G : SimpleGraph V) :
    resLapEnergy G =
      ∑ i : Fin (Fintype.card V),
        |(isHermitian_resLapMatrix G).eigenvalues₀ i -
          (∑ j : V, resTransmission G j) / (Fintype.card V : ℝ)| := rfl

end MatricesAndEnergies

end Papers.arxiv_2401_15300
