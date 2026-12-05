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

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2401_15300.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2401_15300.CompleteAndBipartite
import Papers.arxiv_2401_15300.CycleGraph
import Papers.arxiv_2401_15300.MatrixAux
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Monotonicity and Energy of the Resistance Laplacian Matrix

Formalization of the spectral radius and edge-addition monotonicity results in Subsection 2.4
(`1main.tex:586-615`) and the resistance Laplacian energy theory of Section 3 (`1main.tex:617-745`)
of "Two Laplacians for the resistance distance matrix of a graph" (`arXiv:2401.15300v1`), proved
under standard Lean axioms:

- Spectral radius identity `(resLapMatrix G).realSpectralRadius = γ₀^L(G)` for positive
  semidefinite `R^L(G)`;
- Rayleigh/Lukovits monotonicity of resistance distance under subgraph inclusion and edge
  addition;
- Monotonicity of all ordered resistance Laplacian eigenvalues `γᵢ^L(G') ≤ γᵢ^L(G)` via diagonal
  dominance of `R^L(G) - R^L(G')`, its all-ones nullvector, and Weyl's additive inequality;
- Sharp lower bound `2 ≤ γ₀^L(G) = ρ(R^L(G))` for connected nontrivial graphs;
- First and second spectral moment identities for `R(G)` and centered `R^L(G)` eigenvalues;
- Exact resistance Laplacian energy `4 * (1 - 1 / n)` of `K_n` and equality `LE_R(G) = E_R(G)` for
  `k`-resistance transmission regular graphs;
- Lower bound `2 √F ≤ LE_R(G)` and three upper bounds on `LE_R(G)` via variance / Cauchy–Schwarz
  splittings at the full spectrum, the zero eigenvalue `γ_{n-1}^L = 0`, and the largest centered
  eigenvalue `η₀ ≥ 0`.

## Main declarations

* `Papers.arxiv_2401_15300.resLapMatrix_spectralRadius_eq_maxEigenvalue`:
  `(resLapMatrix G).realSpectralRadius` equals the largest eigenvalue of `R^L(G)`.
* `Papers.arxiv_2401_15300.resDist_anti_of_le`,
  `Papers.arxiv_2401_15300.resDist_sup_edge_le`:
  monotonicity of resistance distance under subgraph inclusion and edge addition.
* `Papers.arxiv_2401_15300.resLapMatrix_eigenvalues₀_anti_of_le`,
  `Papers.arxiv_2401_15300.resLapMatrix_eigenvalues₀_sup_edge_le`:
  monotonicity of resistance Laplacian eigenvalues under subgraph inclusion and edge addition.
* `Papers.arxiv_2401_15300.two_le_maxEigenvalue_resLapMatrix`,
  `Papers.arxiv_2401_15300.two_le_spectralRadius_resLapMatrix`:
  largest eigenvalue and spectral radius of `R^L(G)` are at least `2` for connected nontrivial
  `G`.
* `Papers.arxiv_2401_15300.resLapPairSqSum`,
  `Papers.arxiv_2401_15300.resLapCentered`,
  `Papers.arxiv_2401_15300.resLapF`,
  `Papers.arxiv_2401_15300.sum_resMatrix_eigenvalues₀`,
  `Papers.arxiv_2401_15300.sum_sq_resMatrix_eigenvalues₀`,
  `Papers.arxiv_2401_15300.sum_resLapCentered`,
  `Papers.arxiv_2401_15300.sum_sq_resLapCentered`:
  resistance and centered resistance-Laplacian spectral moment identities.
* `Papers.arxiv_2401_15300.resLapEnergy_top`,
  `Papers.arxiv_2401_15300.resLapEnergy_eq_resEnergy_of_isResTransmissionRegular`:
  complete-graph evaluation `LE_R(K_n) = 4(1 - 1/n)` and coincidence `LE_R(G) = E_R(G)` on
  `k`-resistance transmission regular graphs.
* `Papers.arxiv_2401_15300.two_mul_sqrt_resLapF_le_resLapEnergy`,
  `Papers.arxiv_2401_15300.resLapEnergy_le_sqrt_two_mul_card_mul_resLapF`,
  `Papers.arxiv_2401_15300.resLapEnergy_bounds`,
  `Papers.arxiv_2401_15300.resLapEnergy_le_avgRTr_add_sqrt`,
  `Papers.arxiv_2401_15300.resLapEnergy_le_eta_zero_add_sqrt`:
  lower and upper bounds on `LE_R(G)`.

## Source correspondence

* `1main.tex` (`arXiv:2401.15300v1`):
  - Spectral radius remark (`1main.tex:586-590`): `resLapMatrix_spectralRadius_eq_maxEigenvalue`
  - Lemma `\label{addedge}` (`1main.tex:596-598`): `resDist_anti_of_le`, `resDist_sup_edge_le`
  - Theorem `\label{spectr}` (`1main.tex:600-607`): `resLapMatrix_eigenvalues₀_anti_of_le`,
    `resLapMatrix_eigenvalues₀_sup_edge_le`
  - Theorem (`1main.tex:609-615`): `two_le_maxEigenvalue_resLapMatrix`,
    `two_le_spectralRadius_resLapMatrix`
  - Equation `\label{eqenergy}` (`1main.tex:619-626`): `resLapPairSqSum`,
    `sum_resMatrix_eigenvalues₀`, `sum_sq_resMatrix_eigenvalues₀`
  - Theorem `\label{sum}` (`1main.tex:631-659`): `resLapCentered`, `resLapF`,
    `sum_resLapCentered`, `sum_sq_resLapCentered`
  - Example (`1main.tex:666-673`): `resLapEnergy_top`
  - Theorem (`1main.tex:674-682`): `resLapEnergy_eq_resEnergy_of_isResTransmissionRegular`
  - Theorem (`1main.tex:684-711`): `two_mul_sqrt_resLapF_le_resLapEnergy`,
    `resLapEnergy_le_sqrt_two_mul_card_mul_resLapF`, `resLapEnergy_bounds`
  - Theorem (`1main.tex:712-727`): `resLapMatrix_eigenvalues₀_last_eq_zero`,
    `resLapEnergy_le_avgRTr_add_sqrt`
  - Theorem (`1main.tex:731-745`): `resLapCentered_zero_nonneg`,
    `resLapEnergy_le_eta_zero_add_sqrt`

## Formalization Notes

* `1main.tex:609-615` requires `[Nontrivial V]` (`2 ≤ n`); on `K_1`, `ρ(R^L(K_1)) = 0 < 2`.
* `1main.tex:631-659, 684-745` uses the unordered-pair sum
  `f = (1 / 2) * ∑ i, ∑ j, r(i, j)^2` matching `1main.tex:625` so that `∑_{i, j} r(i, j)^2 = 2 f`;
  see `README.md#formalization-notes` and `Counterexamples.lean`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2401_15300

section SpectralMonotonicity

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma eigenvalues₀_congr {A B : Matrix V V ℝ} (hAB : A = B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst hAB; rfl

/-- Smallest descending eigenvalue `eigenvalues₀ ⟨n - 1, _⟩` of any singular positive semidefinite
real matrix is `0`. -/
private lemma posSemidef_eigenvalues₀_last_eq_zero [Nonempty V] {A : Matrix V V ℝ}
    (hPSD : A.PosSemidef) (hdet : A.det = 0) :
    hPSD.isHermitian.eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = 0 := by
  let hH := hPSD.isHermitian
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hprod : ∏ x : V, hH.eigenvalues x = 0 := by
    have hd := hH.det_eq_prod_eigenvalues
    rw [hdet] at hd
    simpa using hd.symm
  obtain ⟨x₀, _, hx₀⟩ := Finset.prod_eq_zero_iff.mp hprod
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heig₀ : hH.eigenvalues₀ (e.symm x₀) = 0 := by
    rw [← hH.eigenvalues_apply_equivOfCardEq (e.symm x₀), Equiv.apply_symm_apply]
    exact hx₀
  have hle_last : e.symm x₀ ≤ last := by
    change (e.symm x₀).val ≤ Fintype.card V - 1
    have := (e.symm x₀).isLt
    omega
  have hle0 : hH.eigenvalues₀ last ≤ 0 :=
    (hH.eigenvalues₀_antitone hle_last).trans_eq heig₀
  exact le_antisymm hle0 (hPSD.eigenvalues₀_nonneg last)

/-- Because the resistance Laplacian `R^L(G)` is symmetric and positive semidefinite, its spectral
radius equals its largest eigenvalue `γ₀^L(G)`. -/
theorem resLapMatrix_spectralRadius_eq_maxEigenvalue [Nonempty V] (G : SimpleGraph V) :
    (resLapMatrix G).realSpectralRadius =
      (isHermitian_resLapMatrix G).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hmin : 0 ≤ (isSymm_resLapMatrix G).minEigenvalue :=
    (isSymm_resLapMatrix G).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ by
      rw [zero_mul]
      simpa [star_trivial] using (resLapMatrix_posSemidef G).dotProduct_mulVec_nonneg c
  have hmax : 0 ≤ (isHermitian_resLapMatrix G).eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    (resLapMatrix_posSemidef G).eigenvalues₀_nonneg ⟨0, Fintype.card_pos⟩
  rw [(isSymm_resLapMatrix G).realSpectralRadius_eq_max_maxEigenvalue_neg_minEigenvalue,
    (isSymm_resLapMatrix G).maxEigenvalue_eq_eigenvalues₀_zero]
  exact max_eq_left (by linarith)

/-- Rayleigh/Lukovits monotonicity of resistance distance: if `G` is connected and `G ≤ G'`, then
`r_{G'}(i, j) ≤ r_G(i, j)` for all vertices `i, j`. -/
theorem resDist_anti_of_le {G G' : SimpleGraph V} (hG : G.Connected) (hle : G ≤ G')
    (i j : V) : resDist G' i j ≤ resDist G i j := by
  have hG' : G'.Connected := hG.mono hle
  rw [resDist_eq_effectiveResistance hG', resDist_eq_effectiveResistance hG]
  exact SimpleGraph.effectiveResistance_anti_of_le hle one_pos (hG.preconnected i j)

/-- Lukovits edge-addition lemma: adding an edge `s(u, v)` to a connected graph `G` never
increases resistance distance between any pair of vertices `i, j`. -/
theorem resDist_sup_edge_le {G : SimpleGraph V} (hG : G.Connected) (u v i j : V) :
    resDist (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) i j ≤ resDist G i j :=
  resDist_anti_of_le hG le_sup_left i j

/-- Ordered eigenvalue monotonicity of the resistance Laplacian: if `G` is connected and `G ≤ G'`,
then `γᵢ^L(G') ≤ γᵢ^L(G)` for every index `i`, proved via diagonal dominance and positive
semidefiniteness of `M = R^L(G) - R^L(G')`, its nullvector `1`, and Weyl's inequality. -/
theorem resLapMatrix_eigenvalues₀_anti_of_le {G G' : SimpleGraph V} (hG : G.Connected)
    (hle : G ≤ G') (i : Fin (Fintype.card V)) :
    (isHermitian_resLapMatrix G').eigenvalues₀ i ≤
      (isHermitian_resLapMatrix G).eigenvalues₀ i := by
  have : Nonempty V := hG.nonempty
  set M : Matrix V V ℝ := resLapMatrix G - resLapMatrix G'
  have hSymm : M.IsSymm := (isSymm_resLapMatrix G).sub (isSymm_resLapMatrix G')
  have hrdiff : ∀ x y : V, 0 ≤ resDist G x y - resDist G' x y := fun x y ↦
    sub_nonneg.mpr (resDist_anti_of_le hG hle x y)
  have hM_diag_eq : ∀ x : V,
      M x x = ∑ y ∈ Finset.univ.erase x, (resDist G x y - resDist G' x y) := by
    intro x
    simp only [M, Matrix.sub_apply, resLapMatrix_apply_self, resTransmission_eq_sum_row]
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      resDist_self, resDist_self, sub_self, zero_add]
  have hdiag : ∀ x : V, 0 ≤ M x x := fun x ↦ by
    rw [hM_diag_eq x]
    exact Finset.sum_nonneg fun y _ ↦ hrdiff x y
  have hdom : ∀ x : V, ∑ y ∈ Finset.univ.erase x, |M x y| ≤ |M x x| := by
    intro x
    rw [abs_of_nonneg (hdiag x), hM_diag_eq x]
    refine le_of_eq (Finset.sum_congr rfl fun y hy ↦ ?_)
    have hxy : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    simp only [M, Matrix.sub_apply, resLapMatrix_apply_of_ne _ hxy]
    rw [show -resDist G x y - -resDist G' x y = -(resDist G x y - resDist G' x y) by ring,
      abs_neg, abs_of_nonneg (hrdiff x y)]
  have hPSD : M.PosSemidef := posSemidef_of_isSymm_of_diagDom hSymm hdiag hdom
  have hM_one : M *ᵥ (1 : V → ℝ) = 0 := by
    simp only [M, Matrix.sub_mulVec, resLapMatrix_mulVec_one, sub_self]
  have hM_det : M.det = 0 :=
    Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hM_one
      (i := Classical.arbitrary V) (mem_nonZeroDivisors_iff_ne_zero.mpr one_ne_zero)
  have hM_last :
      hPSD.isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = 0 :=
    posSemidef_eigenvalues₀_last_eq_zero hPSD hM_det
  have hadd : resLapMatrix G' + M = resLapMatrix G := add_sub_cancel _ _
  have hweyl := (weyl_eigenvalues₀_add_bounds (isHermitian_resLapMatrix G') hPSD.isHermitian i).1
  rw [hM_last, add_zero] at hweyl
  have hcongr :
      ((isHermitian_resLapMatrix G').add hPSD.isHermitian).eigenvalues₀ i =
        (isHermitian_resLapMatrix G).eigenvalues₀ i :=
    congrFun (eigenvalues₀_congr hadd ((isHermitian_resLapMatrix G').add hPSD.isHermitian)
      (isHermitian_resLapMatrix G)) i
  rwa [hcongr] at hweyl

/-- Edge-addition specialization of resistance Laplacian eigenvalue monotonicity: adding an edge
`s(u, v)` to a connected graph `G` never increases any ordered eigenvalue of `R^L`. -/
theorem resLapMatrix_eigenvalues₀_sup_edge_le {G : SimpleGraph V} (hG : G.Connected)
    (u v : V) (i : Fin (Fintype.card V)) :
    (isHermitian_resLapMatrix (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)})).eigenvalues₀ i ≤
      (isHermitian_resLapMatrix G).eigenvalues₀ i :=
  resLapMatrix_eigenvalues₀_anti_of_le hG le_sup_left i

/-- For any connected graph `G` on at least two vertices, the largest eigenvalue of `R^L(G)` is at
least `2`. -/
theorem two_le_maxEigenvalue_resLapMatrix [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    2 ≤ (isHermitian_resLapMatrix G).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have hle := resLapMatrix_eigenvalues₀_anti_of_le hG (le_top : G ≤ ⊤) ⟨0, Fintype.card_pos⟩
  have hcard : 1 < Fintype.card V := Fintype.one_lt_card
  have htop : (isHermitian_resLapMatrix (⊤ : SimpleGraph V)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      2 := eigenvalues₀_resLapMatrix_top.1 ⟨0, Fintype.card_pos⟩ (by simp [hcard])
  linarith

/-- For any connected graph `G` on at least two vertices, the spectral radius of `R^L(G)` is at
least `2`. -/
theorem two_le_spectralRadius_resLapMatrix [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    2 ≤ (resLapMatrix G).realSpectralRadius := by
  rw [resLapMatrix_spectralRadius_eq_maxEigenvalue G]
  exact two_le_maxEigenvalue_resLapMatrix hG

end SpectralMonotonicity

section ResistanceLaplacianEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unordered-pair sum `f = (1 / 2) * ∑ i, ∑ j, r(i, j)^2` of squared resistance distances. -/
noncomputable def resLapPairSqSum (G : SimpleGraph V) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, resDist G i j ^ 2

theorem resLapPairSqSum_def (G : SimpleGraph V) :
    resLapPairSqSum G = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, resDist G i j ^ 2 := by rfl

theorem resLapPairSqSum_nonneg (G : SimpleGraph V) : 0 ≤ resLapPairSqSum G := by
  rw [resLapPairSqSum_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _)

/-- The eigenvalues `γᵢ` of the resistance distance matrix `R(G)` sum to zero. -/
theorem sum_resMatrix_eigenvalues₀ (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), (isHermitian_resMatrix G).eigenvalues₀ i = 0 := by
  rw [(isHermitian_resMatrix G).sum_eigenvalues₀_eq_re_trace, RCLike.re_to_real, Matrix.trace]
  exact Finset.sum_eq_zero fun i _ ↦ resMatrix_apply_self G i

/-- The squared eigenvalues `γᵢ^2` of the resistance distance matrix `R(G)` sum to `2 f`. -/
theorem sum_sq_resMatrix_eigenvalues₀ (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), (isHermitian_resMatrix G).eigenvalues₀ i ^ 2 =
      2 * resLapPairSqSum G := by
  rw [← (isHermitian_resMatrix G).trace_mul_self_eq_sum_sq_eigenvalues₀,
    (isSymm_resMatrix G).trace_mul_self_eq_sum_sq, resLapPairSqSum_def]
  simp only [resMatrix_apply]
  ring

/-- Centered eigenvalue `ηᵢ = γᵢ^L - (1 / n) ∑ j, RTr(j)` of the resistance Laplacian `R^L(G)`. -/
noncomputable def resLapCentered (G : SimpleGraph V) (i : Fin (Fintype.card V)) : ℝ :=
  (isHermitian_resLapMatrix G).eigenvalues₀ i -
    (∑ j : V, resTransmission G j) / (Fintype.card V : ℝ)

theorem resLapCentered_def (G : SimpleGraph V) :
    resLapCentered G = fun i : Fin (Fintype.card V) ↦
      (isHermitian_resLapMatrix G).eigenvalues₀ i -
        (∑ j : V, resTransmission G j) / (Fintype.card V : ℝ) := by rfl

@[simp, grind =]
theorem resLapCentered_apply (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    resLapCentered G i =
      (isHermitian_resLapMatrix G).eigenvalues₀ i -
        (∑ j : V, resTransmission G j) / (Fintype.card V : ℝ) := by rfl

/-- Second-moment auxiliary quantity `F = f + (1 / 2) ∑ i, (U_i - (1 / n) ∑ j, U_j)^2` for the
resistance Laplacian spectrum. -/
noncomputable def resLapF (G : SimpleGraph V) : ℝ :=
  let avgRTr : ℝ := (∑ j : V, resTransmission G j) / (Fintype.card V : ℝ)
  resLapPairSqSum G + (1 / 2 : ℝ) * ∑ i : V, (resTransmission G i - avgRTr) ^ 2

theorem resLapF_def (G : SimpleGraph V) :
    resLapF G =
      resLapPairSqSum G +
        (1 / 2 : ℝ) * ∑ i : V,
          (resTransmission G i -
            (∑ j : V, resTransmission G j) / (Fintype.card V : ℝ)) ^ 2 := by rfl

theorem resLapF_nonneg (G : SimpleGraph V) : 0 ≤ resLapF G := by
  rw [resLapF_def]
  exact add_nonneg (resLapPairSqSum_nonneg G)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Resistance Laplacian energy expressed directly in terms of `resLapCentered`:
`LE_R(G) = ∑ i, |ηᵢ|`. -/
theorem resLapEnergy_eq_sum_abs_resLapCentered (G : SimpleGraph V) :
    resLapEnergy G = ∑ i : Fin (Fintype.card V), |resLapCentered G i| := by
  rw [resLapEnergy_def]
  rfl

/-- Resistance Laplacian energy is always nonnegative. -/
theorem resLapEnergy_nonneg (G : SimpleGraph V) : 0 ≤ resLapEnergy G := by
  rw [resLapEnergy_eq_sum_abs_resLapCentered]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Trace identity `∑ i, γᵢ^L = ∑ i, RTr(i)` for the eigenvalues of `R^L(G)`. -/
theorem sum_resLapMatrix_eigenvalues₀ (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), (isHermitian_resLapMatrix G).eigenvalues₀ i =
      ∑ i : V, resTransmission G i := by
  rw [(isHermitian_resLapMatrix G).sum_eigenvalues₀_eq_re_trace, RCLike.re_to_real, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ resLapMatrix_apply_self G i

/-- Squared-eigenvalue trace identity `∑ i, (γᵢ^L)^2 = ∑ i, RTr(i)^2 + 2 f` for `R^L(G)`. -/
theorem sum_sq_resLapMatrix_eigenvalues₀ (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), (isHermitian_resLapMatrix G).eigenvalues₀ i ^ 2 =
      (∑ i : V, resTransmission G i ^ 2) + 2 * resLapPairSqSum G := by
  rw [← (isHermitian_resLapMatrix G).trace_mul_self_eq_sum_sq_eigenvalues₀,
    trace_sq_realSymm_lapStyle (isSymm_resLapMatrix G), resLapPairSqSum_def]
  have hdiag : ∑ i : V, resLapMatrix G i i ^ 2 = ∑ i : V, resTransmission G i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [resLapMatrix_apply_self]
  have hoff : ∑ i : V, ∑ j ∈ Finset.univ.erase i, resLapMatrix G i j ^ 2 =
      ∑ i : V, ∑ j : V, resDist G i j ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), resDist_self, zero_pow two_ne_zero,
      zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [resLapMatrix_apply_of_ne _ (Finset.ne_of_mem_erase hj).symm, neg_sq]
  rw [hdiag, hoff]
  ring

/-- The centered resistance Laplacian eigenvalues `ηᵢ` sum to zero (`∑ i, ηᵢ = 0`). -/
theorem sum_resLapCentered [Nonempty V] (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), resLapCentered G i = 0 := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [resLapCentered_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_resLapMatrix_eigenvalues₀]
  rw [mul_div_cancel₀ _ hn0, sub_self]

/-- Second moment identity for centered resistance Laplacian eigenvalues: `∑ i, ηᵢ^2 = 2 F`. -/
theorem sum_sq_resLapCentered [Nonempty V] (G : SimpleGraph V) :
    ∑ i : Fin (Fintype.card V), resLapCentered G i ^ 2 = 2 * resLapF G := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set avgRTr : ℝ := (∑ j : V, resTransmission G j) / (Fintype.card V : ℝ)
  have hsum_U : ∑ i : V, resTransmission G i = (Fintype.card V : ℝ) * avgRTr := by
    dsimp only [avgRTr]
    rw [mul_div_cancel₀ _ hn0]
  have hvar : ∑ i : V, (resTransmission G i - avgRTr) ^ 2 =
      (∑ i : V, resTransmission G i ^ 2) - (Fintype.card V : ℝ) * avgRTr ^ 2 := by
    calc ∑ i : V, (resTransmission G i - avgRTr) ^ 2
        = ∑ i : V,
            (resTransmission G i ^ 2 - 2 * avgRTr * resTransmission G i + avgRTr ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : V, resTransmission G i ^ 2) -
            2 * avgRTr * (∑ i : V, resTransmission G i) +
            (Fintype.card V : ℝ) * avgRTr ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (∑ i : V, resTransmission G i ^ 2) - (Fintype.card V : ℝ) * avgRTr ^ 2 := by
          rw [hsum_U]; ring
  calc ∑ i : Fin (Fintype.card V), resLapCentered G i ^ 2
      = ∑ i : Fin (Fintype.card V),
          ((isHermitian_resLapMatrix G).eigenvalues₀ i ^ 2 -
            2 * avgRTr * (isHermitian_resLapMatrix G).eigenvalues₀ i + avgRTr ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [resLapCentered_apply]; ring
    _ = (∑ i : Fin (Fintype.card V), (isHermitian_resLapMatrix G).eigenvalues₀ i ^ 2) -
          2 * avgRTr * (∑ i : Fin (Fintype.card V), (isHermitian_resLapMatrix G).eigenvalues₀ i) +
          (Fintype.card V : ℝ) * avgRTr ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (∑ i : V, resTransmission G i ^ 2) + 2 * resLapPairSqSum G -
          2 * avgRTr * ((Fintype.card V : ℝ) * avgRTr) +
          (Fintype.card V : ℝ) * avgRTr ^ 2 := by
        rw [sum_sq_resLapMatrix_eigenvalues₀, sum_resLapMatrix_eigenvalues₀, hsum_U]
    _ = 2 * resLapPairSqSum G +
          ((∑ i : V, resTransmission G i ^ 2) - (Fintype.card V : ℝ) * avgRTr ^ 2) := by ring
    _ = 2 * resLapF G := by
        rw [← hvar, resLapF_def]
        dsimp only [avgRTr]
        ring

/-- Resistance Laplacian energy of the complete graph `K_n`: `LE_R(K_n) = 4 * (1 - 1 / n)`. -/
theorem resLapEnergy_top [Nonempty V] :
    resLapEnergy (⊤ : SimpleGraph V) = 4 * (1 - 1 / (Fintype.card V : ℝ)) := by
  obtain ⟨heig_init, heig_last⟩ := eigenvalues₀_resLapMatrix_top (V := V)
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have havg :
      (∑ j : V, resTransmission (⊤ : SimpleGraph V) j) / (Fintype.card V : ℝ) =
        2 - 2 / (Fintype.card V : ℝ) := by
    simp_rw [resTransmission_top, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hn0
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  rw [resLapEnergy_eq_sum_abs_resLapCentered, ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
  have hlast_val : |resLapCentered (⊤ : SimpleGraph V) last| = 2 - 2 / (Fintype.card V : ℝ) := by
    rw [resLapCentered_apply, heig_last, havg, zero_sub, abs_neg, abs_of_nonneg]
    have hdiv : 2 / (Fintype.card V : ℝ) ≤ 2 := div_le_self zero_le_two hn1
    linarith
  have hrest_val :
      ∑ k ∈ Finset.univ.erase last, |resLapCentered (⊤ : SimpleGraph V) k| =
        ((Fintype.card V : ℝ) - 1) * (2 / (Fintype.card V : ℝ)) := by
    have hcongr : ∀ k ∈ Finset.univ.erase last,
        |resLapCentered (⊤ : SimpleGraph V) k| = 2 / (Fintype.card V : ℝ) := by
      intro k hk
      have hne : k ≠ last := (Finset.mem_erase.mp hk).1
      have hklt : k.val + 1 < Fintype.card V := by
        have := k.isLt
        have hkval : k.val ≠ Fintype.card V - 1 := fun h ↦ hne (Fin.ext h)
        omega
      rw [resLapCentered_apply, heig_init k hklt, havg,
        show (2 : ℝ) - (2 - 2 / (Fintype.card V : ℝ)) = 2 / (Fintype.card V : ℝ) by ring,
        abs_of_nonneg (by positivity)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [hlast_val, hrest_val]
  field_simp [hn0]
  ring

/-- For any `k`-resistance transmission regular graph `G`, the resistance Laplacian energy equals
the resistance distance energy: `LE_R(G) = E_R(G)`. -/
theorem resLapEnergy_eq_resEnergy_of_isResTransmissionRegular {G : SimpleGraph V} {k : ℝ}
    (hreg : IsResTransmissionRegular G k) :
    resLapEnergy G = resEnergy G := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · have : IsEmpty (Fin (Fintype.card V)) := by
      rw [Fintype.card_eq_zero]
      exact Fin.isEmpty
    rw [resLapEnergy_def, resEnergy_def, Fintype.sum_empty, Fintype.sum_empty]
  · have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hreg' : ∀ j : V, resTransmission G j = k := (isResTransmissionRegular_iff G k).mp hreg
    have havg : (∑ j : V, resTransmission G j) / (Fintype.card V : ℝ) = k := by
      simp_rw [hreg', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel_left₀ k hn0
    rw [resLapEnergy_def, resEnergy_def, havg]
    have hterm : ∀ i : Fin (Fintype.card V),
        |(isHermitian_resLapMatrix G).eigenvalues₀ i - k| =
          |(isHermitian_resMatrix G).eigenvalues₀ (Fin.revPerm i)| := by
      intro i
      rw [eigenvalues₀_resLapMatrix_of_isResTransmissionRegular hreg i, sub_sub_cancel_left,
        abs_neg]
      rfl
    simp_rw [hterm]
    exact Equiv.sum_comp Fin.revPerm fun j ↦ |(isHermitian_resMatrix G).eigenvalues₀ j|

/-- Double-sum variance identity
`∑_{i, j ∈ s} (x i - x j)^2 = 2 |s| ∑_{i ∈ s} x i^2 - 2 (∑ x i)^2`
used in the resistance-Laplacian energy upper bounds. -/
private lemma double_sum_sub_sq_eq {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, x i ^ 2) - 2 * (∑ i ∈ s, x i) ^ 2 := by
  have inner : ∀ i : ι,
      ∑ j ∈ s, (x i - x j) ^ 2 =
        (s.card : ℝ) * x i ^ 2 - 2 * x i * (∑ j ∈ s, x j) + ∑ j ∈ s, x j ^ 2 := fun i ↦ by
    calc ∑ j ∈ s, (x i - x j) ^ 2
        = ∑ j ∈ s, (x i ^ 2 - 2 * x i * x j + x j ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (s.card : ℝ) * x i ^ 2 - 2 * x i * (∑ j ∈ s, x j) + ∑ j ∈ s, x j ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
  calc ∑ i ∈ s, ∑ j ∈ s, (x i - x j) ^ 2
      = ∑ i ∈ s, ((s.card : ℝ) * x i ^ 2 - 2 * x i * (∑ j ∈ s, x j) + ∑ j ∈ s, x j ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ inner i
    _ = (s.card : ℝ) * (∑ i ∈ s, x i ^ 2) -
          2 * (∑ i ∈ s, x i) * (∑ j ∈ s, x j) +
          (s.card : ℝ) * (∑ j ∈ s, x j ^ 2) := by
        have hmid : ∑ i ∈ s, 2 * x i * (∑ j ∈ s, x j) =
            2 * (∑ i ∈ s, x i) * (∑ j ∈ s, x j) := by
          calc ∑ i ∈ s, 2 * x i * (∑ j ∈ s, x j)
              = ∑ i ∈ s, x i * (2 * ∑ j ∈ s, x j) :=
                Finset.sum_congr rfl fun i _ ↦ by ring
            _ = (∑ i ∈ s, x i) * (2 * ∑ j ∈ s, x j) := (Finset.sum_mul _ _ _).symm
            _ = 2 * (∑ i ∈ s, x i) * (∑ j ∈ s, x j) := by ring
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, hmid]
    _ = 2 * (s.card : ℝ) * (∑ i ∈ s, x i ^ 2) - 2 * (∑ i ∈ s, x i) ^ 2 := by ring

/-- Off-diagonal square-of-sum decomposition
`(∑ i, x i)^2 = ∑ i, x i^2 + ∑ i, ∑_{j ≠ i} x i x j`. -/
private lemma sq_sum_eq_sum_sq_add_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    (∑ i : ι, x i) ^ 2 =
      (∑ i : ι, x i ^ 2) + ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x i * x j := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]

/-- Lower bound `2 √F ≤ LE_R(G)` on the resistance Laplacian energy of any nonempty graph `G`. -/
theorem two_mul_sqrt_resLapF_le_resLapEnergy [Nonempty V] (G : SimpleGraph V) :
    2 * Real.sqrt (resLapF G) ≤ resLapEnergy G := by
  let η := resLapCentered G
  have hsum0 : ∑ i : Fin (Fintype.card V), η i = 0 := sum_resLapCentered G
  have hsum_sq : ∑ i : Fin (Fintype.card V), η i ^ 2 = 2 * resLapF G := sum_sq_resLapCentered G
  have hoff_eq :
      ∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.univ.erase i, η i * η j = -(2 * resLapF G) := by
    have h := sq_sum_eq_sum_sq_add_offDiag η
    rw [hsum0, zero_pow two_ne_zero, hsum_sq] at h
    linarith
  have hoff_abs :
      2 * resLapF G ≤
        ∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.univ.erase i, |η i| * |η j| := by
    calc 2 * resLapF G
        = |-(2 * resLapF G)| := by
          rw [abs_neg, abs_of_nonneg (mul_nonneg zero_le_two (resLapF_nonneg G))]
      _ = |∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.univ.erase i, η i * η j| := by rw [hoff_eq]
      _ ≤ ∑ i : Fin (Fintype.card V), |∑ j ∈ Finset.univ.erase i, η i * η j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.univ.erase i, |η i * η j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.univ.erase i, |η i| * |η j| := by
          simp_rw [abs_mul]
  have hLER_sq : 4 * resLapF G ≤ resLapEnergy G ^ 2 := by
    rw [resLapEnergy_eq_sum_abs_resLapCentered, sq_sum_eq_sum_sq_add_offDiag]
    simp_rw [sq_abs]
    change 4 * resLapF G ≤
      (∑ i : Fin (Fintype.card V), η i ^ 2) +
        ∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.univ.erase i, |η i| * |η j|
    rw [hsum_sq]
    linarith
  have hlhs_sq : (2 * Real.sqrt (resLapF G)) ^ 2 = 4 * resLapF G := by
    rw [mul_pow, Real.sq_sqrt (resLapF_nonneg G)]
    ring
  nlinarith [resLapEnergy_nonneg G, Real.sqrt_nonneg (resLapF G), hLER_sq, hlhs_sq]

/-- Upper bound `LE_R(G) ≤ √(2 n F)` on the resistance Laplacian energy of any nonempty graph
`G`. -/
theorem resLapEnergy_le_sqrt_two_mul_card_mul_resLapF [Nonempty V] (G : SimpleGraph V) :
    resLapEnergy G ≤ Real.sqrt (2 * (Fintype.card V : ℝ) * resLapF G) := by
  let x : Fin (Fintype.card V) → ℝ := fun i ↦ |resLapCentered G i|
  have hT_nonneg :
      0 ≤ ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V), (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT_eq := double_sum_sub_sq_eq (Finset.univ : Finset (Fin (Fintype.card V))) x
  rw [Finset.card_univ, Fintype.card_fin] at hT_eq
  have hx_sq : ∑ i : Fin (Fintype.card V), x i ^ 2 = 2 * resLapF G := by
    dsimp only [x]
    simp_rw [sq_abs]
    exact sum_sq_resLapCentered G
  have hx_sum : ∑ i : Fin (Fintype.card V), x i = resLapEnergy G :=
    (resLapEnergy_eq_sum_abs_resLapCentered G).symm
  rw [hx_sq, hx_sum] at hT_eq
  have hsq : resLapEnergy G ^ 2 ≤ 2 * (Fintype.card V : ℝ) * resLapF G := by linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Two-sided McClelland-type bounds `2 √F ≤ LE_R(G) ≤ √(2 n F)` on the resistance Laplacian
energy. -/
theorem resLapEnergy_bounds [Nonempty V] (G : SimpleGraph V) :
    2 * Real.sqrt (resLapF G) ≤ resLapEnergy G ∧
      resLapEnergy G ≤ Real.sqrt (2 * (Fintype.card V : ℝ) * resLapF G) :=
  ⟨two_mul_sqrt_resLapF_le_resLapEnergy G, resLapEnergy_le_sqrt_two_mul_card_mul_resLapF G⟩

/-- The smallest resistance Laplacian eigenvalue `γ_{n-1}^L(G)` of any nonempty graph `G` is
`0`. -/
theorem resLapMatrix_eigenvalues₀_last_eq_zero [Nonempty V] (G : SimpleGraph V) :
    (isHermitian_resLapMatrix G).eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = 0 :=
  posSemidef_eigenvalues₀_last_eq_zero (resLapMatrix_posSemidef G) (det_resLapMatrix_eq_zero G)

/-- Koolen–Moulton-type upper bound splitting off the zero eigenvalue `γ_{n-1}^L(G) = 0`:
`LE_R(G) ≤ avgRTr + √((n - 1) * (2 F - avgRTr^2))`. -/
theorem resLapEnergy_le_avgRTr_add_sqrt [Nonempty V] (G : SimpleGraph V) :
    let avgRTr : ℝ := (∑ i : V, resTransmission G i) / (Fintype.card V : ℝ)
    resLapEnergy G ≤
      avgRTr +
        Real.sqrt (((Fintype.card V : ℝ) - 1) * (2 * resLapF G - avgRTr ^ 2)) := by
  intro avgRTr
  have havg_nonneg : 0 ≤ avgRTr :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ resTransmission_nonneg G i)
      (Nat.cast_nonneg (Fintype.card V))
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  let S : Finset (Fin (Fintype.card V)) := Finset.univ.erase last
  have hcard : (S.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hη_last : resLapCentered G last = -avgRTr := by
    rw [resLapCentered_apply, resLapMatrix_eigenvalues₀_last_eq_zero G, zero_sub]
  have habs_last : |resLapCentered G last| = avgRTr := by
    rw [hη_last, abs_neg, abs_of_nonneg havg_nonneg]
  have hsum_S : ∑ i ∈ S, |resLapCentered G i| = resLapEnergy G - avgRTr := by
    have h := resLapEnergy_eq_sum_abs_resLapCentered G
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), habs_last] at h
    dsimp only [S]
    linarith
  have hsum_S_nonneg : 0 ≤ resLapEnergy G - avgRTr := by
    rw [← hsum_S]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq_S : ∑ i ∈ S, |resLapCentered G i| ^ 2 = 2 * resLapF G - avgRTr ^ 2 := by
    have h := sum_sq_resLapCentered G
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), hη_last, neg_sq] at h
    simp_rw [sq_abs]
    dsimp only [S]
    linarith
  have hT'_nonneg :
      0 ≤ ∑ i ∈ S, ∑ j ∈ S, (|resLapCentered G i| - |resLapCentered G j|) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT'_eq := double_sum_sub_sq_eq S (fun i ↦ |resLapCentered G i|)
  rw [hcard, hsq_S, hsum_S] at hT'_eq
  have hsq : (resLapEnergy G - avgRTr) ^ 2 ≤
      ((Fintype.card V : ℝ) - 1) * (2 * resLapF G - avgRTr ^ 2) := by linarith
  linarith [Real.le_sqrt_of_sq_le hsq]

/-- The largest centered resistance Laplacian eigenvalue `η₀ = γ₀^L(G) - avgRTr` is
nonnegative. -/
theorem resLapCentered_zero_nonneg [Nonempty V] (G : SimpleGraph V) :
    0 ≤ resLapCentered G ⟨0, Fintype.card_pos⟩ := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (resTransmission G)
  have hM_le : M ≤ (isHermitian_resLapMatrix G).eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
    refine Finset.sup'_le Finset.univ_nonempty (resTransmission G) fun i _ ↦ ?_
    rw [← resLapMatrix_apply_self G i]
    exact diag_le_maxEigenvalue_of_posSemidef (resLapMatrix_posSemidef G) i
  have havg_le : (∑ j : V, resTransmission G j) / (Fintype.card V : ℝ) ≤ M := by
    rw [div_le_iff₀ hn_pos]
    calc ∑ j : V, resTransmission G j
        ≤ ∑ _ : V, M :=
          Finset.sum_le_sum fun j _ ↦ Finset.le_sup' (resTransmission G) (Finset.mem_univ j)
      _ = M * (Fintype.card V : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [resLapCentered_apply]
  linarith

/-- Koolen–Moulton-type upper bound splitting off the largest centered eigenvalue `η₀ ≥ 0`:
`LE_R(G) ≤ η₀ + √((n - 1) * (2 F - η₀^2))`. -/
theorem resLapEnergy_le_eta_zero_add_sqrt [Nonempty V] (G : SimpleGraph V) :
    let η₀ : ℝ := resLapCentered G ⟨0, Fintype.card_pos⟩
    resLapEnergy G ≤
      η₀ + Real.sqrt (((Fintype.card V : ℝ) - 1) * (2 * resLapF G - η₀ ^ 2)) := by
  intro η₀
  let idx0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let S₀ : Finset (Fin (Fintype.card V)) := Finset.univ.erase idx0
  have hη₀_nonneg : 0 ≤ η₀ := resLapCentered_zero_nonneg G
  have habs_η₀ : |η₀| = η₀ := abs_of_nonneg hη₀_nonneg
  have hcard : ∑ _ ∈ S₀, (1 : ℝ) ^ 2 = (Fintype.card V : ℝ) - 1 := by
    dsimp only [S₀]
    rw [one_pow, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ idx0),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos,
      Nat.cast_one]
  have hsum_S₀ : ∑ i ∈ S₀, (1 : ℝ) * |resLapCentered G i| = resLapEnergy G - |η₀| := by
    simp_rw [one_mul]
    have h := resLapEnergy_eq_sum_abs_resLapCentered G
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)] at h
    dsimp only [S₀, η₀, idx0] at h ⊢
    linarith
  have hsq_S₀ : ∑ i ∈ S₀, |resLapCentered G i| ^ 2 = 2 * resLapF G - |η₀| ^ 2 := by
    have h := sum_sq_resLapCentered G
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)] at h
    simp_rw [sq_abs]
    dsimp only [S₀, η₀, idx0] at h ⊢
    linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S₀ (fun _ ↦ (1 : ℝ)) (fun i ↦ |resLapCentered G i|)
  rw [hsum_S₀, hcard, hsq_S₀] at hcs
  have henergy2 :
      resLapEnergy G ≤
        |η₀| + Real.sqrt (((Fintype.card V : ℝ) - 1) * (2 * resLapF G - |η₀| ^ 2)) := by
    linarith [Real.le_sqrt_of_sq_le hcs]
  rwa [habs_η₀] at henergy2

end ResistanceLaplacianEnergy

end Papers.arxiv_2401_15300
