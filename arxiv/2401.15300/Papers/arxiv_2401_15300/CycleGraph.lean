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

public import PaperLib.LinearAlgebra.Matrix.Diagonalizable.Circulant
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Papers.arxiv_2401_15300.Basic
public import Papers.arxiv_2401_15300.MatrixAux

import PaperLib.Analysis.Matrix.AscendingWeyl
import PaperLib.Analysis.Matrix.Interlacing
import PaperLib.Combinatorics.ElectricalNetwork.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Resistance Transmission Regularity and Cycle Graph Resistance Spectra

Formalization of Subsection 2.3 ("Cycle") of
"Two Laplacians for the resistance distance matrix of a graph" (`arXiv:2401.15300v1`):

- Spectral shift identities: for any `k`-resistance transmission regular graph
  `G`, eigenvalues and eigenvectors of `R^L(G)` and `R^Q(G)` satisfy
  `μᵢ(R^L(G)) = k - γ_{n+1-i}(R(G))` and `μᵢ(R^Q(G)) = k + γᵢ(R(G))`, with polynomial eigenvector
  lifting via `p(t) = k - t` and `q(t) = k + t`.
- Resistance distance on the cycle graph `cycleGraph n` (`3 ≤ n`): `r(i, j) = d(n - d) / n` where
  `d = (j - i).val`, proved directly from an explicit piecewise-linear unit equilibrium potential.
- Constant resistance transmission `RTr(v) = (n^2 - 1) / 6` and the circulant
  representations of `R(Cₙ)`, `R^L(Cₙ)`, and `R^Q(Cₙ)`.
- Root-of-unity spectrum of `R^L(Cₙ)` and `R^Q(Cₙ)` (`1main.tex:541-547`): `(n^2 - 1)/6 ∓ g(ω^k)`
  for `k = 0, ..., n - 1` where `g(λ) = ∑_{k=1}^{n-1} (k(n - k)/n) λ^k`.

## Main declarations

* `Papers.arxiv_2401_15300.hasEigenvector_resLapMatrix_of_resMatrix`,
  `Papers.arxiv_2401_15300.hasEigenvector_resSignlessLapMatrix_of_resMatrix`,
  `Papers.arxiv_2401_15300.eigenvalues₀_resLapMatrix_of_isResTransmissionRegular`,
  `Papers.arxiv_2401_15300.eigenvalues₀_resSignlessLapMatrix_of_isResTransmissionRegular`:
  eigenpair lifting and ordered eigenvalue formulas for `k`-resistance transmission regular graphs.
* `Papers.arxiv_2401_15300.resDist_cycleGraph`: exact resistance distance `d(n - d)/n` on
  `SimpleGraph.cycleGraph n` for `3 ≤ n`.
* `Papers.arxiv_2401_15300.resTransmission_cycleGraph`,
  `Papers.arxiv_2401_15300.isResTransmissionRegular_cycleGraph`: constant resistance
  transmission `(n^2 - 1) / 6` on `SimpleGraph.cycleGraph n`.
* `Papers.arxiv_2401_15300.resMatrix_cycleGraph_eq_circulant`,
  `Papers.arxiv_2401_15300.resLapMatrix_cycleGraph_eq_circulant`,
  `Papers.arxiv_2401_15300.resSignlessLapMatrix_cycleGraph_eq_circulant`: circulant formulas for
  `R(Cₙ)`, `R^L(Cₙ)`, and `R^Q(Cₙ)`.
* `Papers.arxiv_2401_15300.cycleResPoly`,
  `Papers.arxiv_2401_15300.roots_charpoly_resLapMatrix_cycleGraph`,
  `Papers.arxiv_2401_15300.roots_charpoly_resSignlessLapMatrix_cycleGraph`: root-of-unity
  eigenvalues `(n^2 - 1)/6 ∓ g(ω^k)`.

## Source correspondence

* `1main.tex` (`arXiv:2401.15300v1`):
  - Lemma `\label{resi}` (`1main.tex:458-483`):
    `hasEigenvector_resLapMatrix_of_resMatrix`,
    `hasEigenvector_resSignlessLapMatrix_of_resMatrix`,
    `eigenvalues₀_resLapMatrix_of_isResTransmissionRegular`,
    `eigenvalues₀_resSignlessLapMatrix_of_isResTransmissionRegular`
  - Equation `\label{circulant}` (`1main.tex:491-508`): `resDist_cycleGraph`,
    `resDist_cycleGraph_add`, `resDist_cycleGraph_nat_add`, `resMatrix_cycleGraph_eq_circulant`,
    `resMatrix_cycleGraph_eq_rowCirculant`
  - Equation `\label{tarns}` (`1main.tex:509-518`): `resTransmission_cycleGraph`,
    `isResTransmissionRegular_cycleGraph`
  - Theorem `\label{lcycle}` (`1main.tex:486-526`): `resLapMatrix_cycleGraph_eq_circulant`,
    `resLapMatrix_cycleGraph_eq_rowCirculant`
  - Theorem `\label{scycle}` (`1main.tex:528-540`): `resSignlessLapMatrix_cycleGraph_eq_circulant`,
    `resSignlessLapMatrix_cycleGraph_eq_rowCirculant`
  - Corollary (`1main.tex:541-547`): `cycleResPoly`, `roots_charpoly_resMatrix_cycleGraph`,
    `eigenvalues₀_resLapMatrix_cycleGraph`, `eigenvalues₀_resSignlessLapMatrix_cycleGraph`,
    `map_eigenvalues₀_resLapMatrix_cycleGraph`,
    `map_eigenvalues₀_resSignlessLapMatrix_cycleGraph`,
    `roots_charpoly_resLapMatrix_cycleGraph`, `roots_charpoly_resSignlessLapMatrix_cycleGraph`

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2401_15300

section ResTransRegSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Polynomial eigenpair lifting `p(t) = k - t` from `R(G)` to `R^L(G)` when `G` is
`k`-resistance transmission regular. -/
theorem hasEigenvector_resLapMatrix_of_resMatrix {G : SimpleGraph V} {k : ℝ}
    (hreg : IsResTransmissionRegular G k) {μ : ℝ} {x : V → ℝ}
    (hx : Module.End.HasEigenvector (resMatrix G).mulVecLin μ x) :
    Module.End.HasEigenvector (resLapMatrix G).mulVecLin (k - μ) x := by
  let p : ℝ[X] := Polynomial.C k - Polynomial.X
  have hlift := hasEigenvector_aeval p hx
  have hp_mat : Polynomial.aeval (resMatrix G) p = resLapMatrix G := by
    simp only [p, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one]
    exact (isResTransmissionRegular_resLapMatrix_eq hreg).symm
  have hp_val : p.eval μ = k - μ := by simp [p]
  rwa [hp_mat, hp_val] at hlift

/-- Polynomial eigenpair lifting `q(t) = k + t` from `R(G)` to `R^Q(G)` when `G` is
`k`-resistance transmission regular. -/
theorem hasEigenvector_resSignlessLapMatrix_of_resMatrix {G : SimpleGraph V} {k : ℝ}
    (hreg : IsResTransmissionRegular G k) {μ : ℝ} {x : V → ℝ}
    (hx : Module.End.HasEigenvector (resMatrix G).mulVecLin μ x) :
    Module.End.HasEigenvector (resSignlessLapMatrix G).mulVecLin (k + μ) x := by
  let q : ℝ[X] := Polynomial.C k + Polynomial.X
  have hlift := hasEigenvector_aeval q hx
  have hq_mat : Polynomial.aeval (resMatrix G) q = resSignlessLapMatrix G := by
    simp only [q, map_add, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one]
    exact (isResTransmissionRegular_resSignlessLapMatrix_eq hreg).symm
  have hq_val : q.eval μ = k + μ := by simp [q]
  rwa [hq_mat, hq_val] at hlift

/-- If `G` is `k`-resistance transmission regular and `γ₀ ≥ γ₁ ≥ ⋯ ≥ γ_{n-1}` are the eigenvalues
of `R(G)`, then the descending eigenvalues of `R^L(G)` satisfy
`γᵢ^L(G) = k - γ_{n-1-i}(R(G))`. -/
theorem eigenvalues₀_resLapMatrix_of_isResTransmissionRegular {G : SimpleGraph V} {k : ℝ}
    (hreg : IsResTransmissionRegular G k) (i : Fin (Fintype.card V)) :
    (isHermitian_resLapMatrix G).eigenvalues₀ i =
      k - (isHermitian_resMatrix G).eigenvalues₀ i.rev := by
  have hAff := (isHermitian_resMatrix G).smul_one_sub_smul_real k 1
  have heq : resLapMatrix G = k • (1 : Matrix V V ℝ) - (1 : ℝ) • resMatrix G := by
    rw [one_smul]
    exact isResTransmissionRegular_resLapMatrix_eq hreg
  rw [← (isHermitian_resLapMatrix G).eigenvaluesInc_rev_eq_eigenvalues₀ i,
    Matrix.IsHermitian.eigenvaluesInc_congr heq (isHermitian_resLapMatrix G) hAff,
    (isHermitian_resMatrix G).eigenvaluesInc_smul_one_sub_real_of_nonneg k zero_le_one hAff i.rev,
    one_mul, Fin.rev_rev, Matrix.IsHermitian.eigenvaluesInc_def]

/-- If `G` is `k`-resistance transmission regular and `γ₀ ≥ γ₁ ≥ ⋯ ≥ γ_{n-1}` are the eigenvalues
of `R(G)`, then the descending eigenvalues of `R^Q(G)` satisfy `γᵢ^Q(G) = k + γᵢ(R(G))`. -/
theorem eigenvalues₀_resSignlessLapMatrix_of_isResTransmissionRegular {G : SimpleGraph V} {k : ℝ}
    (hreg : IsResTransmissionRegular G k) (i : Fin (Fintype.card V)) :
    (isHermitian_resSignlessLapMatrix G).eigenvalues₀ i =
      k + (isHermitian_resMatrix G).eigenvalues₀ i := by
  have hAff := (isHermitian_resMatrix G).smul_one_add_smul_real k 1
  have heq : resSignlessLapMatrix G = k • (1 : Matrix V V ℝ) + (1 : ℝ) • resMatrix G := by
    rw [one_smul]
    exact isResTransmissionRegular_resSignlessLapMatrix_eq hreg
  rw [← (isHermitian_resSignlessLapMatrix G).eigenvaluesInc_rev_eq_eigenvalues₀ i,
    Matrix.IsHermitian.eigenvaluesInc_congr heq (isHermitian_resSignlessLapMatrix G) hAff,
    (isHermitian_resMatrix G).eigenvaluesInc_smul_one_add_real_of_nonneg k zero_le_one hAff i.rev,
    one_mul, Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]

end ResTransRegSpectrum

section CycleGraphResistance

private lemma connected_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one

private lemma fin_add_one_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    (a + 1).val = if a.val + 1 < n then a.val + 1 else 0 := by
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  by_cases hlt : a.val + 1 < n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), Nat.mod_eq_of_lt hlt]
  · have ha : a.val + 1 = n := by have := a.isLt; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), ha, Nat.mod_self]

private lemma fin_sub_one_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    (a - 1).val = if a.val = 0 then n - 1 else a.val - 1 := by
  have hstep := fin_add_one_val hn (a - 1)
  rw [sub_add_cancel] at hstep
  have hlt_sub := (a - 1).isLt
  by_cases ha0 : a.val = 0
  · have hnot : ¬ ((a - 1).val + 1 < n) := fun hlt ↦ by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)] at hstep; omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha0 h)]; omega
  · have hlt : (a - 1).val + 1 < n := by
      by_contra hnot
      exact ha0 (by rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hstep)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)] at hstep
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha0)]; omega

private lemma netCurrent_cycleGraph_unit {n : ℕ} [NeZero n] (hn : 3 ≤ n) (φ : Fin n → ℝ)
    (x : Fin n) :
    ((SimpleGraph.cycleGraph n).resistorNetwork 1).netCurrent φ x =
      (φ x - φ (x + 1)) + (φ x - φ (x - 1)) := by
  have hadj_succ : (SimpleGraph.cycleGraph n).Adj x (x + 1) :=
    TauCeti.cycleGraph_adj_add_one hn x
  have hadj_pred : (SimpleGraph.cycleGraph n).Adj x (x - 1) := by
    simpa only [sub_add_cancel] using (TauCeti.cycleGraph_adj_add_one hn (x - 1)).symm
  have hne : x + 1 ≠ x - 1 := fun heq ↦ by
    have h2 : (1 + 1 : Fin n) = 0 := sub_eq_zero.mp <|
      (show (1 + 1 : Fin n) - 0 = (x + 1) - (x - 1) by abel).trans (by rw [heq, sub_self])
    have hval := congrArg Fin.val h2
    have h1 : (1 : Fin n).val = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
    rw [Fin.val_add, h1, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval; omega
  rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (x + 1)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ (x - 1)⟩)]
  have hrest :
      ∑ y ∈ (Finset.univ.erase (x + 1)).erase (x - 1),
        ((SimpleGraph.cycleGraph n).resistorNetwork 1).conductance x y * (φ x - φ y) = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      have hy1 : y ≠ x - 1 := (Finset.mem_erase.mp hy).1
      have hy2 : y ≠ x + 1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy)).1
      have hnadj : ¬ (SimpleGraph.cycleGraph n).Adj x y := fun hadj ↦
        (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj).elim hy2
          fun h ↦ hy1 (eq_sub_of_add_eq h.symm)
      rw [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 hnadj, zero_mul]
  rw [hrest, add_zero,
    SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj_succ,
    SimpleGraph.resistorNetwork_conductance_of_adj one_pos hadj_pred, inv_one, one_mul, one_mul]

private lemma isUnitPotential_cycleGraph {n : ℕ} [NeZero n] (hn : 3 ≤ n) {s t : Fin n}
    (hst : s ≠ t) :
    let m : ℕ := (t - s).val
    let φ : Fin n → ℝ := fun x ↦
      let u : ℕ := (x - s).val
      if u ≤ m then -((u : ℝ) * ((n : ℝ) - (m : ℝ)) / (n : ℝ))
      else -((m : ℝ) * ((n : ℝ) - (u : ℝ)) / (n : ℝ))
    ((SimpleGraph.cycleGraph n).resistorNetwork 1).IsUnitPotential s t φ := by
  intro m φ
  have hm_lt : m < n := (t - s).isLt
  have hm_pos : 0 < m := by
    by_contra hm0; exact hst (sub_eq_zero.mp (Fin.ext (by dsimp [m]; omega))).symm
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfwd : ∀ x : Fin n, φ x - φ (x + 1) =
      if (x - s).val < m then ((n : ℝ) - (m : ℝ)) / (n : ℝ) else -((m : ℝ) / (n : ℝ)) := by
    intro x
    have hsucc : ((x + 1) - s).val = if (x - s).val + 1 < n then (x - s).val + 1 else 0 := by
      rw [add_sub_right_comm x 1 s]; exact fin_add_one_val hn (x - s)
    have hφ_ge : ∀ y : Fin n, m ≤ (y - s).val →
        φ y = -((m : ℝ) * ((n : ℝ) - ((y - s).val : ℝ)) / (n : ℝ)) := fun y hy ↦ by
      dsimp only [φ]
      by_cases hle : (y - s).val ≤ m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), show (y - s).val = m by omega]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
    by_cases hlt : (x - s).val < m
    · have hlt_n : (x - s).val + 1 < n := by omega
      have hv : ((x + 1) - s).val = (x - s).val + 1 := by
        rw [hsucc, ite_eq_left_iff.mpr (fun h ↦ absurd hlt_n h)]
      have h1 : φ x = -(((x - s).val : ℝ) * ((n : ℝ) - (m : ℝ)) / (n : ℝ)) := by
        dsimp only [φ]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt.le h)]
      have h2 : φ (x + 1) = -((((x - s).val + 1 : ℕ) : ℝ) * ((n : ℝ) - (m : ℝ)) / (n : ℝ)) := by
        dsimp only [φ]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), hv]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), h1, h2]; push_cast; ring
    · have h1 := hφ_ge x (by omega)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
      by_cases hlt_n : (x - s).val + 1 < n
      · have hv : ((x + 1) - s).val = (x - s).val + 1 := by
          rw [hsucc, ite_eq_left_iff.mpr (fun h ↦ absurd hlt_n h)]
        rw [h1, hφ_ge (x + 1) (by omega), hv]; push_cast; ring
      · have hx_n : (x - s).val + 1 = n := by have := (x - s).isLt; omega
        have hv : ((x + 1) - s).val = 0 := by
          rw [hsucc, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt_n)]
        have h2 : φ (x + 1) = 0 := by
          dsimp only [φ]; rw [hv, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h)]; simp
        rw [h1, h2, sub_zero, show (n : ℝ) = ((x - s).val : ℝ) + 1 by exact_mod_cast hx_n.symm]
        ring
  intro x
  have hnet : ((SimpleGraph.cycleGraph n).resistorNetwork 1).netCurrent φ x =
      (φ x - φ (x + 1)) - (φ (x - 1) - φ ((x - 1) + 1)) := by
    rw [netCurrent_cycleGraph_unit hn φ x, sub_add_cancel]; ring
  rw [hnet, hfwd x, hfwd (x - 1)]
  have hpred : ((x - 1) - s).val = if (x - s).val = 0 then n - 1 else (x - s).val - 1 := by
    rw [sub_right_comm x 1 s]; exact fin_sub_one_val hn (x - s)
  by_cases hxs : x = s
  · subst hxs
    have h0 : (x - x).val = 0 := by simp
    have hp : ((x - 1) - x).val = n - 1 := by
      rw [hpred, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (h0 ▸ hm_pos) h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [hp]; omega)),
      ElectricalNetwork.unitDemand_apply_left hst]
    field_simp; ring
  · by_cases hxt : x = t
    · subst hxt
      have hm_eq : (x - s).val = m := rfl
      have hp : ((x - 1) - s).val = m - 1 := by
        rw [hpred, ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [hm_eq]; omega)), hm_eq]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [hm_eq]; exact lt_irrefl m)),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [hp]; omega) h),
        ElectricalNetwork.unitDemand_apply_right hst]
      field_simp; ring
    · have hne0 : (x - s).val ≠ 0 := fun h ↦ hxs (sub_eq_zero.mp (Fin.ext h))
      have hnem : (x - s).val ≠ m := fun h ↦ hxt (sub_left_inj.mp (Fin.ext h))
      have hp : ((x - 1) - s).val = (x - s).val - 1 := by
        rw [hpred, ite_eq_right_iff.mpr (fun h ↦ absurd h hne0)]
      rw [ElectricalNetwork.unitDemand_apply_of_ne hxs hxt]
      by_cases hlt : (x - s).val < m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [hp]; omega) h), sub_self]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [hp]; omega)), sub_self]

/-- Resistance distance between vertices `i` and `j` of the cycle graph `cycleGraph n` (`3 ≤ n`):
`r(i, j) = k(n - k) / n`, where `k = (j - i).val`. -/
theorem resDist_cycleGraph {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    resDist (SimpleGraph.cycleGraph n) i j =
      ((j - i).val : ℝ) * ((n : ℝ) - ((j - i).val : ℝ)) / (n : ℝ) := by
  let _ : NeZero n := ⟨by omega⟩
  by_cases hij : i = j
  · subst hij; simp [sub_self]
  · rw [resDist_eq_effectiveResistance (connected_cycleGraph_of_three_le hn),
      SimpleGraph.effectiveResistance_def,
      ElectricalNetwork.ResistorNetwork.effectiveResistance_eq_of_isUnitPotential
        (isUnitPotential_cycleGraph hn hij)]
    have hi : (i - i).val = 0 := by simp
    have hi_le : (i - i).val ≤ (j - i).val := by rw [hi]; exact Nat.zero_le _
    have hval_i : -(((i - i).val : ℝ) * ((n : ℝ) - ((j - i).val : ℝ)) / (n : ℝ)) = 0 := by
      rw [hi]; simp
    simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hi_le h),
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), hval_i, sub_neg_eq_add, zero_add]

/-- Offset form of cycle resistance distance: `r(i, i + k) = k(n - k) / n` for `k : Fin n` and
`3 ≤ n`. -/
theorem resDist_cycleGraph_add {n : ℕ} (hn : 3 ≤ n) (i k : Fin n) :
    resDist (SimpleGraph.cycleGraph n) i (i + k) =
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
  let _ : NeZero n := ⟨by omega⟩
  rw [resDist_cycleGraph hn, add_sub_cancel_left]

/-- Natural-offset form of cycle resistance distance: `r(i, i + k) = k(n - k) / n` for `k < n` and
`3 ≤ n`. -/
theorem resDist_cycleGraph_nat_add {n : ℕ} (hn : 3 ≤ n) (i : Fin n) {k : ℕ} (hk : k < n) :
    resDist (SimpleGraph.cycleGraph n) i (i + ⟨k, hk⟩) =
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) :=
  resDist_cycleGraph_add hn i ⟨k, hk⟩

private lemma cycleResVec_neg {n : ℕ} (k : Fin n) :
    ((-k : Fin n).val : ℝ) * ((n : ℝ) - ((-k : Fin n).val : ℝ)) / (n : ℝ) =
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
  by_cases hk0 : k.val = 0
  · have hneg : (-k).val = 0 := by rw [Fin.val_neg', hk0, Nat.sub_zero, Nat.mod_self]
    rw [hk0, hneg]
  · have hneg : (-k).val = n - k.val :=
      (Fin.val_neg' k).trans (Nat.mod_eq_of_lt (by have := k.isLt; omega))
    rw [show ((-k : Fin n).val : ℝ) = (n : ℝ) - (k : ℝ) by rw [hneg, Nat.cast_sub k.isLt.le]]
    ring

/-- Circulant representation of the resistance matrix `R(Cₙ)` for `3 ≤ n`. -/
theorem resMatrix_cycleGraph_eq_circulant {n : ℕ} (hn : 3 ≤ n) :
    resMatrix (SimpleGraph.cycleGraph n) =
      Matrix.circulant (fun k : Fin n ↦ (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by
  let _ : NeZero n := ⟨by omega⟩
  ext i j
  rw [resMatrix_apply, resDist_cycleGraph hn i j, Matrix.circulant_apply, ← neg_sub j i]
  exact (cycleResVec_neg (j - i)).symm

/-- Row-circulant representation of `R(Cₙ)` for `3 ≤ n`. -/
theorem resMatrix_cycleGraph_eq_rowCirculant {n : ℕ} (hn : 3 ≤ n) :
    resMatrix (SimpleGraph.cycleGraph n) =
      Matrix.rowCirculant (fun k : Fin n ↦ (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by
  ext i j; rw [resMatrix_apply, resDist_cycleGraph hn i j, Matrix.rowCirculant_apply]

private lemma sum_range_id_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_sq_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Resistance transmission of every vertex `v` in `cycleGraph n` (`3 ≤ n`) equals
`(n^2 - 1) / 6`. -/
theorem resTransmission_cycleGraph {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    resTransmission (SimpleGraph.cycleGraph n) v = ((n : ℝ) ^ 2 - 1) / 6 := by
  let _ : NeZero n := ⟨by omega⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [resTransmission_def,
    show ∑ u : Fin n, resDist (SimpleGraph.cycleGraph n) u v =
      ∑ k : Fin n, ((k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ)) from
        Fintype.sum_equiv (Equiv.subLeft v) _ _ fun u ↦ resDist_cycleGraph hn u v,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ)),
    show ∑ k ∈ Finset.range n, (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) =
      (∑ k ∈ Finset.range n, (k : ℝ)) - (1 / (n : ℝ)) * (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by field_simp,
    sum_range_id_real, sum_range_sq_real]
  field_simp; ring

/-- `cycleGraph n` (`3 ≤ n`) is `((n^2 - 1) / 6)`-resistance transmission regular. -/
theorem isResTransmissionRegular_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    IsResTransmissionRegular (SimpleGraph.cycleGraph n) (((n : ℝ) ^ 2 - 1) / 6) :=
  fun v ↦ resTransmission_cycleGraph hn v

/-- Circulant representation of `R^L(Cₙ)` for `3 ≤ n`. -/
theorem resLapMatrix_cycleGraph_eq_circulant {n : ℕ} (hn : 3 ≤ n) :
    resLapMatrix (SimpleGraph.cycleGraph n) =
      Matrix.circulant (fun k : Fin n ↦
        if k.val = 0 then ((n : ℝ) ^ 2 - 1) / 6
        else -((k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ))) := by
  let _ : NeZero n := ⟨by omega⟩
  ext i j; rw [Matrix.circulant_apply]
  by_cases hij : i = j
  · subst hij
    rw [resLapMatrix_apply_self, resTransmission_cycleGraph hn, sub_self, Fin.val_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · have hne : (i - j).val ≠ 0 := fun h ↦ hij (sub_eq_zero.mp (Fin.ext h))
    rw [resLapMatrix_apply_of_ne _ hij, resDist_cycleGraph hn i j,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ← neg_sub j i, cycleResVec_neg]

/-- Row-circulant representation of `R^L(Cₙ)` for `3 ≤ n`. -/
theorem resLapMatrix_cycleGraph_eq_rowCirculant {n : ℕ} (hn : 3 ≤ n) :
    resLapMatrix (SimpleGraph.cycleGraph n) =
      Matrix.rowCirculant (fun k : Fin n ↦
        if k.val = 0 then ((n : ℝ) ^ 2 - 1) / 6
        else -((k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ))) := by
  rw [← (isSymm_resLapMatrix _).eq, resLapMatrix_cycleGraph_eq_circulant hn,
    Matrix.rowCirculant_def]

/-- Circulant representation of `R^Q(Cₙ)` for `3 ≤ n`. -/
theorem resSignlessLapMatrix_cycleGraph_eq_circulant {n : ℕ} (hn : 3 ≤ n) :
    resSignlessLapMatrix (SimpleGraph.cycleGraph n) =
      Matrix.circulant (fun k : Fin n ↦
        if k.val = 0 then ((n : ℝ) ^ 2 - 1) / 6
        else (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by
  let _ : NeZero n := ⟨by omega⟩
  ext i j; rw [Matrix.circulant_apply]
  by_cases hij : i = j
  · subst hij
    rw [resSignlessLapMatrix_apply_self, resTransmission_cycleGraph hn, sub_self, Fin.val_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  · have hne : (i - j).val ≠ 0 := fun h ↦ hij (sub_eq_zero.mp (Fin.ext h))
    rw [resSignlessLapMatrix_apply_of_ne _ hij, resDist_cycleGraph hn i j,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ← neg_sub j i, cycleResVec_neg]

/-- Row-circulant representation of `R^Q(Cₙ)` for `3 ≤ n`. -/
theorem resSignlessLapMatrix_cycleGraph_eq_rowCirculant {n : ℕ} (hn : 3 ≤ n) :
    resSignlessLapMatrix (SimpleGraph.cycleGraph n) =
      Matrix.rowCirculant (fun k : Fin n ↦
        if k.val = 0 then ((n : ℝ) ^ 2 - 1) / 6
        else (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ)) := by
  rw [← (isSymm_resSignlessLapMatrix _).eq, resSignlessLapMatrix_cycleGraph_eq_circulant hn,
    Matrix.rowCirculant_def]

end CycleGraphResistance

section CycleGraphSpectrum

/-- The cycle resistance polynomial `g(λ) = ∑_{k=1}^{n-1} (k(n - k)/n) λ^k`. -/
noncomputable def cycleResPoly (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.Ico 1 n,
    Polynomial.C (((k : ℂ) * ((n : ℂ) - (k : ℂ))) / (n : ℂ)) * Polynomial.X ^ k

theorem cycleResPoly_def (n : ℕ) :
    cycleResPoly n =
      ∑ k ∈ Finset.Ico 1 n,
        Polynomial.C (((k : ℂ) * ((n : ℂ) - (k : ℂ))) / (n : ℂ)) * Polynomial.X ^ k := by
  rw [cycleResPoly]

@[simp, grind =]
theorem cycleResPoly_eval (n : ℕ) (z : ℂ) :
    (cycleResPoly n).eval z =
      ∑ k ∈ Finset.Ico 1 n, ((k : ℂ) * ((n : ℂ) - (k : ℂ))) / (n : ℂ) * z ^ k := by
  rw [cycleResPoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

private lemma cycleResPoly_eq_circulantPoly {n : ℕ} (hn : 3 ≤ n) :
    cycleResPoly n =
      Matrix.circulantPoly (fun k : Fin n ↦ ((k : ℂ) * ((n : ℂ) - (k : ℂ)) / (n : ℂ))) := by
  rw [cycleResPoly_def, Matrix.circulantPoly_def,
    Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      Polynomial.C (((k : ℂ) * ((n : ℂ) - (k : ℂ)) / (n : ℂ))) * Polynomial.X ^ k)]
  have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

private lemma complex_cycleResVec_neg {n : ℕ} (k : Fin n) :
    ((-k : Fin n).val : ℂ) * ((n : ℂ) - ((-k : Fin n).val : ℂ)) / (n : ℂ) =
      (k : ℂ) * ((n : ℂ) - (k : ℂ)) / (n : ℂ) := by
  have hreal := cycleResVec_neg k
  have hc := congrArg (algebraMap ℝ ℂ) hreal
  simpa using hc

/-- Complex characteristic polynomial roots of `R(Cₙ)` for `3 ≤ n` and any primitive `n`-th root
of unity `ω : ℂ` are `g(ω^k)` (`k : Fin n`). -/
theorem roots_charpoly_resMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    ((resMatrix (SimpleGraph.cycleGraph n)).map (algebraMap ℝ ℂ)).charpoly.roots =
      Finset.univ.val.map fun k : Fin n ↦ (cycleResPoly n).eval (ω ^ (k : ℕ)) := by
  rw [resMatrix_cycleGraph_eq_circulant hn, Matrix.map_circulant]
  let c : Fin n → ℂ := fun k ↦ (k : ℂ) * ((n : ℂ) - (k : ℂ)) / (n : ℂ)
  have hmap : (fun k : Fin n ↦ algebraMap ℝ ℂ ((k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ))) = c := by
    ext k; simp [c]
  rw [hmap, roots_charpoly_circulant_complex c hω]
  refine congrArg (Multiset.map · Finset.univ.val) (funext fun k ↦ ?_)
  have hc_neg : (fun r : Fin n ↦ c (-r)) = c := funext fun r ↦ complex_cycleResVec_neg r
  rw [hc_neg, cycleResPoly_eq_circulantPoly hn]

/-- Ordered real eigenvalues of `R^L(Cₙ)` (`3 ≤ n`) in terms of the reversed ordered eigenvalues
of `R(Cₙ)`. -/
theorem eigenvalues₀_resLapMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    (i : Fin (Fintype.card (Fin n))) :
    (isHermitian_resLapMatrix (SimpleGraph.cycleGraph n)).eigenvalues₀ i =
      ((n : ℝ) ^ 2 - 1) / 6 -
        (isHermitian_resMatrix (SimpleGraph.cycleGraph n)).eigenvalues₀ i.rev :=
  eigenvalues₀_resLapMatrix_of_isResTransmissionRegular (isResTransmissionRegular_cycleGraph hn) i

/-- Ordered real eigenvalues of `R^Q(Cₙ)` (`3 ≤ n`) in terms of the ordered eigenvalues of
`R(Cₙ)`. -/
theorem eigenvalues₀_resSignlessLapMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    (i : Fin (Fintype.card (Fin n))) :
    (isHermitian_resSignlessLapMatrix (SimpleGraph.cycleGraph n)).eigenvalues₀ i =
      ((n : ℝ) ^ 2 - 1) / 6 +
        (isHermitian_resMatrix (SimpleGraph.cycleGraph n)).eigenvalues₀ i :=
  eigenvalues₀_resSignlessLapMatrix_of_isResTransmissionRegular
    (isResTransmissionRegular_cycleGraph hn) i

private lemma map_eigenvalues₀_eq_roots_charpoly_complex {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    Finset.univ.val.map (fun i : Fin (Fintype.card V) ↦ (hA.eigenvalues₀ i : ℂ)) =
      (A.map (algebraMap ℝ ℂ)).charpoly.roots := by
  have hroots := hA.roots_charpoly_eq_eigenvalues₀
  have hcard : A.charpoly.roots.card = A.charpoly.natDegree := by
    rw [hroots, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Matrix.charpoly_natDegree_eq_dim]
  rw [Matrix.charpoly_map,
    ← Polynomial.roots_map_of_injective_of_card_eq_natDegree (RingHom.injective (algebraMap ℝ ℂ))
      hcard,
    hroots, Multiset.map_map]
  rfl

/-- Multiset of complexified ordered eigenvalues of `R^L(Cₙ)` (`3 ≤ n`) expressed via primitive
`n`-th roots of unity `ω : ℂ` as `(n^2 - 1)/6 - g(ω^k)`. -/
theorem map_eigenvalues₀_resLapMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    Finset.univ.val.map
        (fun i : Fin (Fintype.card (Fin n)) ↦
          ((isHermitian_resLapMatrix (SimpleGraph.cycleGraph n)).eigenvalues₀ i : ℂ)) =
      Finset.univ.val.map fun k : Fin n ↦
        ((((n : ℝ) ^ 2 - 1) / 6 : ℝ) : ℂ) - (cycleResPoly n).eval (ω ^ (k : ℕ)) := by
  have hres :
      Finset.univ.val.map
          (fun i : Fin (Fintype.card (Fin n)) ↦
             ((isHermitian_resMatrix (SimpleGraph.cycleGraph n)).eigenvalues₀ i : ℂ)) =
        Finset.univ.val.map fun k : Fin n ↦ (cycleResPoly n).eval (ω ^ (k : ℕ)) := by
    rw [map_eigenvalues₀_eq_roots_charpoly_complex, roots_charpoly_resMatrix_cycleGraph hn hω]
  have huniv_rev :
      (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val.map Fin.rev =
        (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val := by
    have hset : (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).map
        Fin.revPerm.toEmbedding = Finset.univ := by
      ext x; simp
    exact (Finset.map_val Fin.revPerm.toEmbedding Finset.univ).symm.trans
      (congrArg Finset.val hset)
  have hrev :
      Finset.univ.val.map
          (fun i : Fin (Fintype.card (Fin n)) ↦
            ((isHermitian_resMatrix (SimpleGraph.cycleGraph n)).eigenvalues₀ i.rev : ℂ)) =
        Finset.univ.val.map
          (fun i : Fin (Fintype.card (Fin n)) ↦
            ((isHermitian_resMatrix (SimpleGraph.cycleGraph n)).eigenvalues₀ i : ℂ)) := by
    have hm := congrArg (Multiset.map fun i : Fin (Fintype.card (Fin n)) ↦
      ((isHermitian_resMatrix (SimpleGraph.cycleGraph n)).eigenvalues₀ i : ℂ)) huniv_rev
    simpa [Multiset.map_map, Function.comp_def] using hm
  have hshift := congrArg (Multiset.map fun z : ℂ ↦ ((((n : ℝ) ^ 2 - 1) / 6 : ℝ) : ℂ) - z)
    (hrev.trans hres)
  simp only [Multiset.map_map, Function.comp_def] at hshift
  refine Multiset.map_congr rfl (fun i _ ↦ ?_) |>.trans hshift
  rw [eigenvalues₀_resLapMatrix_cycleGraph hn i]
  push_cast
  rfl

/-- Multiset of complexified ordered eigenvalues of `R^Q(Cₙ)` (`3 ≤ n`) expressed via primitive
`n`-th roots of unity `ω : ℂ` as `(n^2 - 1)/6 + g(ω^k)`. -/
theorem map_eigenvalues₀_resSignlessLapMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    Finset.univ.val.map
        (fun i : Fin (Fintype.card (Fin n)) ↦
          ((isHermitian_resSignlessLapMatrix (SimpleGraph.cycleGraph n)).eigenvalues₀ i : ℂ)) =
      Finset.univ.val.map fun k : Fin n ↦
        ((((n : ℝ) ^ 2 - 1) / 6 : ℝ) : ℂ) + (cycleResPoly n).eval (ω ^ (k : ℕ)) := by
  have hres :
      Finset.univ.val.map
          (fun i : Fin (Fintype.card (Fin n)) ↦
            ((isHermitian_resMatrix (SimpleGraph.cycleGraph n)).eigenvalues₀ i : ℂ)) =
        Finset.univ.val.map fun k : Fin n ↦ (cycleResPoly n).eval (ω ^ (k : ℕ)) := by
    rw [map_eigenvalues₀_eq_roots_charpoly_complex, roots_charpoly_resMatrix_cycleGraph hn hω]
  have hshift := congrArg (Multiset.map fun z : ℂ ↦ ((((n : ℝ) ^ 2 - 1) / 6 : ℝ) : ℂ) + z) hres
  simp only [Multiset.map_map, Function.comp_def] at hshift
  refine Multiset.map_congr rfl (fun i _ ↦ ?_) |>.trans hshift
  rw [eigenvalues₀_resSignlessLapMatrix_cycleGraph hn i]
  push_cast
  rfl

/-- Complex characteristic polynomial roots of `R^L(Cₙ)` for `3 ≤ n` and any primitive `n`-th root
of unity `ω : ℂ`: `(n^2 - 1)/6 - g(ω^k)` for `k = 0, ..., n - 1`. -/
theorem roots_charpoly_resLapMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    ((resLapMatrix (SimpleGraph.cycleGraph n)).map (algebraMap ℝ ℂ)).charpoly.roots =
      Finset.univ.val.map fun k : Fin n ↦
        ((((n : ℝ) ^ 2 - 1) / 6 : ℝ) : ℂ) - (cycleResPoly n).eval (ω ^ (k : ℕ)) := by
  rw [← map_eigenvalues₀_eq_roots_charpoly_complex (isHermitian_resLapMatrix _),
    map_eigenvalues₀_resLapMatrix_cycleGraph hn hω]

/-- Complex characteristic polynomial roots of `R^Q(Cₙ)` for `3 ≤ n` and any primitive `n`-th root
of unity `ω : ℂ`: `(n^2 - 1)/6 + g(ω^k)` for `k = 0, ..., n - 1`. -/
theorem roots_charpoly_resSignlessLapMatrix_cycleGraph {n : ℕ} (hn : 3 ≤ n) {ω : ℂ}
    (hω : IsPrimitiveRoot ω n) :
    ((resSignlessLapMatrix (SimpleGraph.cycleGraph n)).map (algebraMap ℝ ℂ)).charpoly.roots =
      Finset.univ.val.map fun k : Fin n ↦
        ((((n : ℝ) ^ 2 - 1) / 6 : ℝ) : ℂ) + (cycleResPoly n).eval (ω ^ (k : ℕ)) := by
  rw [← map_eigenvalues₀_eq_roots_charpoly_complex (isHermitian_resSignlessLapMatrix _),
    map_eigenvalues₀_resSignlessLapMatrix_cycleGraph hn hω]

end CycleGraphSpectrum

end Papers.arxiv_2401_15300
