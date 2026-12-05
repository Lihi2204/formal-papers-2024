module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Eric Bonnetier, Alessandro
   Duca, "Networks of sign-changing metamaterials: existence and spectral properties",
   arXiv:2407.06661 (v1), https://arxiv.org/abs/2407.06661. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2407_06661.IntervalLifts
public import Papers.arxiv_2407_06661.StarDirichlet

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Mixed Dirichlet--Neumann Star-Graph Networks: Transmission Matrix and Well-Posedness

This module formalizes Section 3 of Ammari--Bonnetier--Duca (`arXiv:2407.06661v1`) under standard
Lean axioms: star networks with mixed external Dirichlet and Neumann boundary conditions and
edgewise-constant sign-changing conductivities, the central-vertex transmission matrix $M$,
harmonic-lift $T$-coercivity, resonance sharpness, pure-Dirichlet and pure-Neumann limiting
regimes, broken-interval networks, and general mixed-boundary star networks.

## Main declarations

* Mixed-boundary formulation and strong $H^2$ integration by parts:
  `Papers.arxiv_2407_06661.isStarMixedDirEdge`, `Papers.arxiv_2407_06661.starMixedFormConst`,
  `Papers.arxiv_2407_06661.IsStarMixedWeakSolution`, and
  `Papers.arxiv_2407_06661.starMixedFormConst_eq_sum_neg_secondDeriv`.
* Central-vertex transmission matrix $M$ and affine harmonic states:
  `Papers.arxiv_2407_06661.starMixedMatrix`,
  `Papers.arxiv_2407_06661.starMixedMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2407_06661.det_starMixedMatrix`,
  `Papers.arxiv_2407_06661.isUnit_starMixedMatrix_iff`,
  `Papers.arxiv_2407_06661.existsUnique_mulVec_add_eq_zero_starMixedMatrix`, and
  `Papers.arxiv_2407_06661.starMixedHarmonicH2_transmission_iff`.
* Harmonic-lift $T$-coercivity, resonance sharpness, and Section 3 well-posedness:
  `Papers.arxiv_2407_06661.starMixedHarmonicState`,
  `Papers.arxiv_2407_06661.exists_ne_zero_starMixed_of_sum_eq_zero`,
  `Papers.arxiv_2407_06661.isTCoercive_starMixedFormConst`,
  `Papers.arxiv_2407_06661.existsUnique_starMixed_twoPhase_unit`,
  `Papers.arxiv_2407_06661.exists_ne_zero_starMixed_coro34_literal_sum`, and
  `Papers.arxiv_2407_06661.existsUnique_starMixed_general`.
* Pure-Neumann zero-mean theory and broken-interval consequences:
  `Papers.arxiv_2407_06661.starH1MixedSubmodule_eq_starH10Submodule`,
  `Papers.arxiv_2407_06661.starH1MixedSubmodule_eq_starH1Submodule`,
  `Papers.arxiv_2407_06661.starNeumannFormConst`, `Papers.arxiv_2407_06661.starConstOneState`,
  `Papers.arxiv_2407_06661.exists_starNeumann_iff`,
  `Papers.arxiv_2407_06661.existsUnique_starNeumann_zeroMean`,
  `Papers.arxiv_2407_06661.existsUnique_starMixed_interval_dirLeft`, and
  `Papers.arxiv_2407_06661.existsUnique_starMixed_interval_dirRight`.

## Source correspondence

* Section 3 (`\ref{star_neumann}`, `\eqref{mainxSNK_Neumann}`): variational formulation and strong
  $H^2$ Kirchhoff equivalence (`isStarMixedDirEdge`, `starMixedFormConst`,
  `IsStarMixedWeakSolution`, `starMixedFormConst_eq_sum_neg_secondDeriv`).
* Section 3, Theorem 3.1 (`\label{th_star_Neuman_constant}`, `\eqref{boundary}`, `\eqref{M}`,
  `\eqref{eqqqq}`): central-vertex matrix $M$, determinant, solvability, and unit two-phase
  well-posedness (`starMixedMatrix`, `det_starMixedMatrix`,
  `existsUnique_mulVec_add_eq_zero_starMixedMatrix`, `existsUnique_starMixed_twoPhase_unit`).
* Section 3, Remark 3.2: pure-Dirichlet ($N_n^+ = N_n^- = 0$) and pure-Neumann
  ($N_d^+ = N_d^- = 0$) regimes (`starH1MixedSubmodule_eq_starH10Submodule`,
  `starH1MixedSubmodule_eq_starH1Submodule`, `exists_starNeumann_iff`,
  `existsUnique_starNeumann_zeroMean`).
* Section 3, Remark 3.3: well-posedness on $(0, a) \times (a, 1)$ for
  all $k_1, k_2 \neq 0$ (`existsUnique_starMixed_interval_dirLeft`,
  `existsUnique_starMixed_interval_dirRight`, `existsUnique_starNeumann_interval_zeroMean`).
* Section 3, Corollary 3.4 and `\eqref{gen}`: literal-index
  counterexample and general mixed-boundary well-posedness (`existsUnique_starMixed_general`,
  `exists_ne_zero_starMixed_coro34_literal_sum`).

## Formalization Notes

* In `arXiv:2407.06661v1`, the determinant display below `\eqref{M}` and Corollary 3.4 write the
  second sum with lower index $l = N_d^+ + N_n^+$ (and
  denominator $L_j$) instead of $l = N_d^+ + N_n^+ + 1$ with denominator $L_l$ as in
  `\eqref{boundary}` and `\eqref{gen}`. When $N_n^+ \ge 1$, index $l = N_d^+ + N_n^+$ is a
  dielectric Neumann edge contributing $0$ to the harmonic Kirchhoff flux;
  `exists_ne_zero_starMixed_coro34_literal_sum` exhibits a 3-edge counterexample
  ($N_d^+ = N_n^+ = N_d^- = 1$, $N_n^- = 0$, $L = (1, 1, 1)$, $k = (1, 1, -1)$) with literal sum
  $1 \neq 0$ and a nonzero harmonic kernel state, while `existsUnique_starMixed_general` proves
  the repaired statement over `isStarMixedDirEdge`.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_06661

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix

/-! ### Edge partition, bilinear form, weak solutions, and strong `H²` equivalence -/

/-- Canonical Section 3 Dirichlet-edge predicate on `Fin N`: edge `j` carries a homogeneous
Dirichlet condition at `x = 0` when `j.val < NdPos` or
`NdPos + NnPos ≤ j.val < NdPos + NnPos + NdNeg`. -/
def isStarMixedDirEdge (NdPos NnPos NdNeg : ℕ) {N : ℕ} (j : Fin N) : Prop :=
  j.val < NdPos ∨ (NdPos + NnPos ≤ j.val ∧ j.val < NdPos + NnPos + NdNeg)

theorem isStarMixedDirEdge_def (NdPos NnPos NdNeg : ℕ) {N : ℕ} (j : Fin N) :
    isStarMixedDirEdge NdPos NnPos NdNeg j ↔
      j.val < NdPos ∨ (NdPos + NnPos ≤ j.val ∧ j.val < NdPos + NnPos + NdNeg) := Iff.rfl

@[simp]
theorem isStarMixedDirEdge_iff {NdPos NnPos NdNeg N : ℕ} {j : Fin N} :
    isStarMixedDirEdge NdPos NnPos NdNeg j ↔
      j.val < NdPos ∨ (NdPos + NnPos ≤ j.val ∧ j.val < NdPos + NnPos + NdNeg) := Iff.rfl

/-- Decidability instance for `isStarMixedDirEdge`. -/
scoped instance instDecidablePredIsStarMixedDirEdge (NdPos NnPos NdNeg N : ℕ) :
    DecidablePred (isStarMixedDirEdge NdPos NnPos NdNeg (N := N)) :=
  fun j ↦ decidable_of_iff
    (j.val < NdPos ∨ (NdPos + NnPos ≤ j.val ∧ j.val < NdPos + NnPos + NdNeg))
    isStarMixedDirEdge_iff.symm

/-- Continuous bilinear form on `StarH1Mixed L hL isDir` for edgewise-constant conductivities
`k : Fin N → ℝ`, sending `(ψ, φ)` to `∑ j, k j * ⟪ψ_j', φ_j'⟫_{L²(0, L_j)}`. -/
def starMixedFormConst {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) :
    StarH1Mixed L hL isDir →L[ℝ] StarH1Mixed L hL isDir →L[ℝ] ℝ :=
  ∑ j : Fin N, k j • ((((innerSL ℝ).comp ((edgeDerivL2 (L j)).comp
    ((starH1HatProj L j).comp (starH1MixedSubmodule L hL isDir).subtypeL))).flip.comp
    ((edgeDerivL2 (L j)).comp
      ((starH1HatProj L j).comp (starH1MixedSubmodule L hL isDir).subtypeL))).flip)

@[simp]
theorem starMixedFormConst_apply {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) (ψ φ : StarH1Mixed L hL isDir) :
    starMixedFormConst L hL isDir k ψ φ =
      ∑ j : Fin N, k j * ⟪edgeDerivL2 (L j) (ψ.val j), edgeDerivL2 (L j) (φ.val j)⟫_ℝ := by
  simp only [starMixedFormConst, sum_apply, smul_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, Submodule.subtypeL_apply,
    starH1HatProj_apply, smul_eq_mul]

theorem starMixedFormConst_def {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) (ψ φ : StarH1Mixed L hL isDir) :
    starMixedFormConst L hL isDir k ψ φ =
      ∑ j : Fin N, k j * ⟪edgeDerivL2 (L j) (ψ.val j), edgeDerivL2 (L j) (φ.val j)⟫_ℝ :=
  starMixedFormConst_apply L hL isDir k ψ φ

/-- Symmetry of `starMixedFormConst`. -/
theorem starMixedFormConst_symm {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) (ψ φ : StarH1Mixed L hL isDir) :
    starMixedFormConst L hL isDir k ψ φ = starMixedFormConst L hL isDir k φ ψ := by
  simp only [starMixedFormConst_apply, real_inner_comm]

/-- Weak-solution predicate on `StarH1Mixed L hL isDir` for edgewise-constant conductivities `k`
and source functional `f : StarHMinus1Mixed L hL isDir`. -/
def IsStarMixedWeakSolution {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) (f : StarHMinus1Mixed L hL isDir)
    (ψ : StarH1Mixed L hL isDir) : Prop :=
  ∀ φ : StarH1Mixed L hL isDir, starMixedFormConst L hL isDir k ψ φ = f φ

theorem isStarMixedWeakSolution_def {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) (f : StarHMinus1Mixed L hL isDir)
    (ψ : StarH1Mixed L hL isDir) :
    IsStarMixedWeakSolution L hL isDir k f ψ ↔
      ∀ φ : StarH1Mixed L hL isDir, starMixedFormConst L hL isDir k ψ φ = f φ := Iff.rfl

theorem isStarMixedWeakSolution_iff {N : ℕ} {L : Fin N → ℝ} {hL : ∀ j, 0 < L j}
    {isDir : Fin N → Prop} {k : Fin N → ℝ} {f : StarHMinus1Mixed L hL isDir}
    {ψ : StarH1Mixed L hL isDir} :
    IsStarMixedWeakSolution L hL isDir k f ψ ↔
      ∀ φ : StarH1Mixed L hL isDir, starMixedFormConst L hL isDir k ψ φ = f φ := Iff.rfl

/-- Integration by parts for `ψ : StarH2Hat L` satisfying central continuity, external Dirichlet
conditions on `isDir`, external Neumann conditions on `¬ isDir`, and central Kirchhoff flux
balance `∑ j, k j * ψ_j'(L_j) = 0`. -/
theorem starMixedFormConst_eq_sum_neg_secondDeriv {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) (k : Fin N → ℝ) (ψ : StarH2Hat L)
    (hcont : ∀ i j : Fin N,
      edgeTraceL (hL i) (edgeH2ToH1 (L i) (ψ i)) = edgeTraceL (hL j) (edgeH2ToH1 (L j) (ψ j)))
    (hdir : ∀ j : Fin N, isDir j → edgeTrace0 (hL j) (edgeH2ToH1 (L j) (ψ j)) = 0)
    (hneu : ∀ j : Fin N, ¬ isDir j → edgeH2DerivTrace0 (hL j) (ψ j) = 0)
    (hkirch : ∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) (ψ j) = 0)
    (φ : StarH1Mixed L hL isDir) :
    starMixedFormConst L hL isDir k
        ⟨WithLp.toLp 2 fun j : Fin N ↦ edgeH2ToH1 (L j) (ψ j),
          mem_starH1MixedSubmodule_iff.mpr ⟨hcont, hdir⟩⟩ φ =
      ∑ j : Fin N, ⟪-(k j • edgeSecondDerivL2 (L j) (ψ j)), edgeValueL2 (L j) (φ.val j)⟫_ℝ := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · obtain ⟨hφL, hφ0⟩ := mem_starH1MixedSubmodule_iff.mp φ.2
    let i₀ : Fin N := ⟨0, hN⟩
    have hibp : ∀ j : Fin N,
        k j * ⟪edgeDerivL2 (L j) (edgeH2ToH1 (L j) (ψ j)), edgeDerivL2 (L j) (φ.val j)⟫_ℝ =
          (k j * edgeH2DerivTraceL (hL j) (ψ j)) * edgeTraceL (hL i₀) (φ.val i₀) +
            ⟪-(k j • edgeSecondDerivL2 (L j) (ψ j)), edgeValueL2 (L j) (φ.val j)⟫_ℝ := fun j ↦ by
      have h0 : edgeH2DerivTrace0 (hL j) (ψ j) * edgeTrace0 (hL j) (φ.val j) = 0 := by
        by_cases hj : isDir j
        · simp [hφ0 j hj]
        · simp [hneu j hj]
      have h := inner_edgeSecondDerivL2_eq (hL j) (ψ j) (φ.val j)
      rw [h0, sub_zero, hφL j i₀] at h
      simp only [inner_neg_left, inner_smul_left, RCLike.conj_to_real]
      linarith [congrArg (k j * ·) h]
    rw [starMixedFormConst_apply, Finset.sum_congr rfl fun j _ ↦ hibp j, Finset.sum_add_distrib,
      ← Finset.sum_mul, hkirch, zero_mul, zero_add]

/-! ### Central-vertex transmission matrix `M` (`\eqref{M}`) and affine harmonic states -/

private def vertexSysMatrix (m : ℕ) (c : Fin (m + 1) → ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val < m then if j.val = i.val then 1 else if j.val = i.val + 1 then -1 else 0 else c j

private theorem det_vertexSysMatrix :
    ∀ (m : ℕ) (c : Fin (m + 1) → ℝ), (vertexSysMatrix m c).det = ∑ j : Fin (m + 1), c j
  | 0, c => by rw [Matrix.det_fin_one, Fin.sum_univ_one]; simp [vertexSysMatrix]
  | m + 1, c => by
    let A := vertexSysMatrix (m + 1) c
    let B := A.updateCol 1 fun i ↦ A i 1 + A i 0
    have h10 : (1 : Fin (m + 2)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
    have hdetAB : B.det = A.det := Matrix.det_updateCol_add_self A h10
    rw [show (vertexSysMatrix (m + 1) c).det = B.det from hdetAB.symm, Matrix.det_succ_row_zero]
    have hrow0 : ∀ j : Fin (m + 2), j ≠ 0 → B 0 j = 0 := fun j hj0 ↦ by
      by_cases hj1 : j = 1
      · subst hj1; simp [B, A, vertexSysMatrix]
      · simp [B, Matrix.updateCol_ne hj1, A, vertexSysMatrix,
          show j.val ≠ 0 from fun h ↦ hj0 (Fin.ext h),
          show j.val ≠ 1 from fun h ↦ hj1 (Fin.ext h)]
    rw [Finset.sum_eq_single (0 : Fin (m + 2))
      (fun j _ hj0 ↦ by rw [hrow0 j hj0]; ring) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    have hB00 : B 0 0 = 1 := by simp [B, A, vertexSysMatrix]
    let c' : Fin (m + 1) → ℝ := fun j ↦ if j = 0 then c 1 + c 0 else c j.succ
    have hsub : B.submatrix Fin.succ (0 : Fin (m + 2)).succAbove = vertexSysMatrix m c' := by
      ext i j
      simp only [Fin.succAbove_zero, Matrix.submatrix_apply]
      by_cases hj : j = 0
      · subst hj
        have hB : B i.succ 1 = A i.succ 1 + A i.succ 0 := Matrix.updateCol_self
        simp only [Fin.succ_zero_eq_one, hB]
        dsimp only [A, vertexSysMatrix, Matrix.of_apply]
        by_cases hi : i.val < m
        · have hi1 : i.succ.val < m + 1 := Nat.succ_lt_succ hi
          rw [ite_eq_left hi1, ite_eq_left hi1, ite_eq_left hi]
          have h1v : (1 : Fin (m + 2)).val = 1 := Fin.val_one m
          simp only [h1v, Fin.val_zero, Fin.val_succ]
          by_cases hi0 : i.val = 0
          · simp [hi0]
          · have hne1 : (1 : ℕ) ≠ i.val + 1 := by omega
            have hne2 : (1 : ℕ) ≠ i.val + 1 + 1 := by omega
            have hne0 : (0 : ℕ) ≠ i.val := by omega
            have hne01 : (0 : ℕ) ≠ i.val + 1 := by omega
            have hne02 : (0 : ℕ) ≠ i.val + 1 + 1 := by omega
            simp only [hne1, hne2, hne0, hne01, hne02, ↓reduceIte, add_zero]
        · have hi1 : ¬ i.succ.val < m + 1 := by simp [Fin.val_succ]; omega
          rw [ite_eq_right hi1, ite_eq_right hi1, ite_eq_right hi]
          simp [c']
      · have hne1 : j.succ ≠ 1 := by
          rw [show (1 : Fin (m + 2)) = (0 : Fin (m + 1)).succ from rfl, ne_eq, Fin.succ_inj]
          exact hj
        have hB : B i.succ j.succ = A i.succ j.succ := Matrix.updateCol_ne hne1
        rw [hB]
        dsimp only [A, vertexSysMatrix, Matrix.of_apply]
        by_cases hi : i.val < m
        · have hi1 : i.succ.val < m + 1 := Nat.succ_lt_succ hi
          rw [ite_eq_left hi1, ite_eq_left hi]
          simp [Fin.val_succ]
        · have hi1 : ¬ i.succ.val < m + 1 := by simp [Fin.val_succ]; omega
          rw [ite_eq_right hi1, ite_eq_right hi]
          simp [c', hj]
    rw [hB00, Fin.val_zero, pow_zero, one_mul, one_mul, hsub, det_vertexSysMatrix m c',
      Fin.sum_univ_succ, Fin.sum_univ_succ (f := c), Fin.sum_univ_succ (f := fun k ↦ c k.succ)]
    simp only [c', ↓reduceIte, Fin.succ_ne_zero]
    rw [show (0 : Fin (m + 1)).succ = 1 from rfl]
    ring

/-- The `N × N` central-vertex transmission matrix `M` encoding continuity of vertex traces
`v_i - v_{i + 1} = 0` (`i + 1 < N`) in its first `N - 1` rows and the harmonic Kirchhoff relation
`∑_{j : isDir j} (k_j / L_j) v_j = 0` in its final row. -/
def starMixedMatrix {N : ℕ} (L : Fin N → ℝ) (isDir : Fin N → Prop) [DecidablePred isDir]
    (k : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i.val + 1 < N then
      if j.val = i.val then 1 else if j.val = i.val + 1 then -1 else 0
    else if isDir j then k j / L j else 0

theorem starMixedMatrix_apply {N : ℕ} (L : Fin N → ℝ) (isDir : Fin N → Prop)
    [DecidablePred isDir] (k : Fin N → ℝ) (i j : Fin N) :
    starMixedMatrix L isDir k i j =
      if i.val + 1 < N then
        if j.val = i.val then 1 else if j.val = i.val + 1 then -1 else 0
      else if isDir j then k j / L j else 0 := (rfl)

theorem starMixedMatrix_def {N : ℕ} (L : Fin N → ℝ) (isDir : Fin N → Prop)
    [DecidablePred isDir] (k : Fin N → ℝ) :
    starMixedMatrix L isDir k = Matrix.of fun i j ↦
      if i.val + 1 < N then
        if j.val = i.val then 1 else if j.val = i.val + 1 then -1 else 0
      else if isDir j then k j / L j else 0 := (rfl)

private theorem starMixedMatrix_mulVec_row_lt {N : ℕ} (L : Fin N → ℝ) (isDir : Fin N → Prop)
    [DecidablePred isDir] (k v : Fin N → ℝ) (i : Fin N) (hi : i.val + 1 < N) :
    (starMixedMatrix L isDir k *ᵥ v) i = v i - v ⟨i.val + 1, hi⟩ := by
  let i1 : Fin N := ⟨i.val + 1, hi⟩
  have hne : i1 ≠ i := fun h ↦ by have := congrArg Fin.val h; dsimp [i1] at this; omega
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i1⟩),
    Finset.sum_eq_zero (fun j hj ↦ by
      rcases Finset.mem_erase.mp hj with ⟨hji1, hj'⟩
      simp [starMixedMatrix_apply, hi,
        show j.val ≠ i.val from fun h ↦ (Finset.mem_erase.mp hj').1 (Fin.ext h),
        show j.val ≠ i.val + 1 from fun h ↦ hji1 (Fin.ext h)]), add_zero]
  have hi_self : starMixedMatrix L isDir k i i = 1 := by simp [starMixedMatrix_apply, hi]
  have hi_succ : starMixedMatrix L isDir k i i1 = -1 := by
    simp [starMixedMatrix_apply, hi, i1]
  rw [hi_self, hi_succ]; ring

private theorem starMixedMatrix_mulVec_row_last {N : ℕ} (L : Fin N → ℝ) (isDir : Fin N → Prop)
    [DecidablePred isDir] (k v : Fin N → ℝ) (i : Fin N) (hi : ¬ i.val + 1 < N) :
    (starMixedMatrix L isDir k *ᵥ v) i =
      ∑ j : Fin N, if isDir j then (k j / L j) * v j else 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [starMixedMatrix_apply, hi, ↓reduceIte]; split_ifs <;> ring

/-- Equivalence between `starMixedMatrix L isDir k *ᵥ v = 0` and the central-vertex continuity
and Dirichlet-edge Kirchhoff linear system. -/
theorem starMixedMatrix_mulVec_eq_zero_iff {N : ℕ} (L : Fin N → ℝ) (isDir : Fin N → Prop)
    [DecidablePred isDir] (k v : Fin N → ℝ) :
    starMixedMatrix L isDir k *ᵥ v = 0 ↔
      (∀ i j : Fin N, v i = v j) ∧
        (∑ j : Fin N, if isDir j then (k j / L j) * v j else 0) = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hconst, hsum⟩ ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨fun i ↦ Fin.elim0 i, by simp⟩
    · have hstep : ∀ n : ℕ, (hn : n < N) → v ⟨n, hn⟩ = v ⟨0, hN⟩ := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hn
          have hrow := congrFun h ⟨n, by omega⟩
          rw [starMixedMatrix_mulVec_row_lt L isDir k v ⟨n, by omega⟩ hn, Pi.zero_apply,
            sub_eq_zero] at hrow
          exact hrow.symm.trans (ih (by omega))
      have hlast := congrFun h ⟨N - 1, by omega⟩
      rw [starMixedMatrix_mulVec_row_last L isDir k v ⟨N - 1, by omega⟩ (by dsimp; omega),
        Pi.zero_apply] at hlast
      exact ⟨fun i j ↦ (hstep i.val i.isLt).trans (hstep j.val j.isLt).symm, hlast⟩
  · ext i; rw [Pi.zero_apply]
    by_cases hi : i.val + 1 < N
    · rw [starMixedMatrix_mulVec_row_lt L isDir k v i hi, hconst i ⟨i.val + 1, hi⟩, sub_self]
    · rw [starMixedMatrix_mulVec_row_last L isDir k v i hi, hsum]

/-- For `1 ≤ N`, `(starMixedMatrix L isDir k).det` equals the Dirichlet-edge sum
`∑ j, if isDir j then k j / L j else 0`. -/
theorem det_starMixedMatrix {N : ℕ} (hN : 1 ≤ N) (L : Fin N → ℝ) (isDir : Fin N → Prop)
    [DecidablePred isDir] (k : Fin N → ℝ) :
    (starMixedMatrix L isDir k).det = ∑ j : Fin N, if isDir j then k j / L j else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have heq : starMixedMatrix L isDir k =
      vertexSysMatrix m (fun j ↦ if isDir j then k j / L j else 0) := by
    ext i j
    simp only [starMixedMatrix_apply, vertexSysMatrix, Matrix.of_apply, Nat.succ_eq_add_one,
      Nat.add_lt_add_iff_right]
  rw [heq, det_vertexSysMatrix]

/-- Invertibility criterion for the central-vertex transmission matrix `M`. -/
theorem isUnit_starMixedMatrix_iff {N : ℕ} (hN : 1 ≤ N) (L : Fin N → ℝ)
    (isDir : Fin N → Prop) [DecidablePred isDir] (k : Fin N → ℝ) :
    IsUnit (starMixedMatrix L isDir k) ↔
      (∑ j : Fin N, if isDir j then k j / L j else 0) ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_starMixedMatrix hN, isUnit_iff_ne_zero]

/-- Unique solvability of `M *ᵥ v + F = 0` when `1 ≤ N` and the Dirichlet-edge sum is nonzero. -/
theorem existsUnique_mulVec_add_eq_zero_starMixedMatrix {N : ℕ} (hN : 1 ≤ N) (L : Fin N → ℝ)
    (isDir : Fin N → Prop) [DecidablePred isDir] (k : Fin N → ℝ)
    (hsum : (∑ j : Fin N, if isDir j then k j / L j else 0) ≠ 0) (F : Fin N → ℝ) :
    ∃! v : Fin N → ℝ, starMixedMatrix L isDir k *ᵥ v + F = 0 := by
  have hu : IsUnit (starMixedMatrix L isDir k).det := by
    rw [isUnit_iff_ne_zero, det_starMixedMatrix hN]; exact hsum
  let M := starMixedMatrix L isDir k
  refine ⟨M⁻¹ *ᵥ (-F), ?_, fun v hv ↦ ?_⟩
  · have hmul : M *ᵥ (M⁻¹ *ᵥ (-F)) = -F := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec]
    change M *ᵥ (M⁻¹ *ᵥ (-F)) + F = 0
    rw [hmul, neg_add_cancel]
  · have hv' : M *ᵥ v = -F := eq_neg_of_add_eq_zero_left hv
    calc v = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (M⁻¹ * M) *ᵥ v := by rw [Matrix.nonsing_inv_mul M hu]
      _ = M⁻¹ *ᵥ (M *ᵥ v) := (Matrix.mulVec_mulVec v M⁻¹ M).symm
      _ = M⁻¹ *ᵥ (-F) := by rw [hv']

/-- Edgewise-affine broken `H²` profile associated with vertex trace vector `v : Fin N → ℝ`,
equal to `(v_j / L_j) x` on Dirichlet edges and constant `v_j` on Neumann edges. -/
def starMixedHarmonicH2 {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j) (isDir : Fin N → Prop)
    [DecidablePred isDir] (v : Fin N → ℝ) : StarH2Hat L :=
  fun j ↦ if isDir j then w22Affine (hL j) (v j / L j) 0 else w22Affine (hL j) 0 (v j)

/-- `starMixedHarmonicH2` satisfies central vertex continuity and Kirchhoff flux balance if and
only if `starMixedMatrix L isDir k *ᵥ v = 0`. -/
theorem starMixedHarmonicH2_transmission_iff {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) [DecidablePred isDir] (k v : Fin N → ℝ) :
    ((∀ i j : Fin N,
        edgeTraceL (hL i) (edgeH2ToH1 (L i) (starMixedHarmonicH2 hL isDir v i)) =
          edgeTraceL (hL j) (edgeH2ToH1 (L j) (starMixedHarmonicH2 hL isDir v j))) ∧
      (∑ j : Fin N, k j * edgeH2DerivTraceL (hL j) (starMixedHarmonicH2 hL isDir v j)) = 0) ↔
      starMixedMatrix L isDir k *ᵥ v = 0 := by
  have htr : ∀ j : Fin N,
      edgeTraceL (hL j) (edgeH2ToH1 (L j) (starMixedHarmonicH2 hL isDir v j)) = v j := fun j ↦ by
    dsimp [starMixedHarmonicH2]; split_ifs
    · rw [edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine, add_zero, div_mul_cancel₀ _ (hL j).ne']
    · rw [edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine, zero_mul, zero_add]
  have hdtr : ∀ j : Fin N, k j * edgeH2DerivTraceL (hL j) (starMixedHarmonicH2 hL isDir v j) =
      if isDir j then (k j / L j) * v j else 0 := fun j ↦ by
    dsimp [starMixedHarmonicH2]; split_ifs
    · rw [edgeH2DerivTraceL_w22Affine]; ring
    · rw [edgeH2DerivTraceL_w22Affine, mul_zero]
  simp only [htr, hdtr]
  exact (starMixedMatrix_mulVec_eq_zero_iff L isDir k v).symm

/-! ### Harmonic-lift decomposition, resonance sharpness, and general $T$-coercivity -/

/-- Canonical unit harmonic state in `StarH1Mixed L hL isDir`, equal to `x / L_j` on Dirichlet
edges and `1` on Neumann edges, taking value `1` at `x = L_j` on every edge. -/
def starMixedHarmonicState {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) [DecidablePred isDir] : StarH1Mixed L hL isDir :=
  ⟨WithLp.toLp 2 (fun j : Fin N ↦
      if isDir j then (1 / L j) • TauCeti.W1p.intervalCoord else TauCeti.W1p.const 1),
    mem_starH1MixedSubmodule_iff.mpr ⟨fun i j ↦ by
      have h1 : ∀ l : Fin N, edgeTraceL (hL l)
          (if isDir l then (1 / L l) • TauCeti.W1p.intervalCoord else TauCeti.W1p.const 1) = 1 :=
        fun l ↦ by
          split_ifs
          · rw [map_smul, edgeTraceL_intervalCoord, smul_eq_mul, one_div_mul_cancel (hL l).ne']
          · exact edgeTraceL_const (hL l) 1
      exact (h1 i).trans (h1 j).symm, fun j hj ↦ by simp [hj]⟩⟩

theorem starMixedHarmonicState_coe_apply {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) [DecidablePred isDir] (j : Fin N) :
    (starMixedHarmonicState L hL isDir).val j =
      if isDir j then (1 / L j) • TauCeti.W1p.intervalCoord else TauCeti.W1p.const 1 := (rfl)

theorem starMixedHarmonicState_def {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) [DecidablePred isDir] (j : Fin N) :
    (starMixedHarmonicState L hL isDir).val j =
      if isDir j then (1 / L j) • TauCeti.W1p.intervalCoord else TauCeti.W1p.const 1 := (rfl)

/-- Right-endpoint trace of `starMixedHarmonicState` equals `1` on every edge. -/
theorem edgeTraceL_starMixedHarmonicState {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) [DecidablePred isDir] (j : Fin N) :
    edgeTraceL (hL j) ((starMixedHarmonicState L hL isDir).val j) = 1 := by
  rw [starMixedHarmonicState_coe_apply]; split_ifs
  · rw [map_smul, edgeTraceL_intervalCoord, smul_eq_mul, one_div_mul_cancel (hL j).ne']
  · exact edgeTraceL_const (hL j) 1

/-- When `1 ≤ N`, `starMixedHarmonicState L hL isDir` is nonzero. -/
theorem starMixedHarmonicState_ne_zero {N : ℕ} (hN : 1 ≤ N) (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) [DecidablePred isDir] : starMixedHarmonicState L hL isDir ≠ 0 := by
  intro h0
  let j₀ : Fin N := ⟨0, hN⟩
  have hj₀ : (starMixedHarmonicState L hL isDir).val j₀ = 0 := by
    simpa using congrArg (fun g : StarH1Hat L ↦ g j₀) (congrArg Subtype.val h0)
  have htr : edgeTraceL (hL j₀) ((starMixedHarmonicState L hL isDir).val j₀) = 0 := by
    rw [hj₀, map_zero]
  rw [edgeTraceL_starMixedHarmonicState] at htr; exact one_ne_zero htr

/-- Pairing `starMixedHarmonicState` against any `φ ∈ StarH1Mixed L hL isDir` yields the
Dirichlet-edge flux sum times the common central-vertex trace of `φ`. -/
theorem starMixedFormConst_harmonicState_left {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) [DecidablePred isDir] (k : Fin N → ℝ) (j₀ : Fin N)
    (φ : StarH1Mixed L hL isDir) :
    starMixedFormConst L hL isDir k (starMixedHarmonicState L hL isDir) φ =
      (∑ j : Fin N, if isDir j then k j / L j else 0) * edgeTraceL (hL j₀) (φ.val j₀) := by
  obtain ⟨hφL, hφ0⟩ := mem_starH1MixedSubmodule_iff.mp φ.2
  rw [starMixedFormConst_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [starMixedHarmonicState_coe_apply]; split_ifs with hj
  · have h1 : (fun x ↦ edgeDerivL2 (L j) TauCeti.W1p.intervalCoord x *
        edgeDerivL2 (L j) (φ.val j) x) =ᵐ[volume.restrict (Ioo 0 (L j))]
        fun x ↦ edgeDerivL2 (L j) (φ.val j) x := by
      filter_upwards [edgeDerivL2_intervalCoord_ae (L j)] with x hx
      rw [hx, one_mul]
    rw [map_smul, inner_smul_left, RCLike.conj_to_real, inner_edgeL2_eq_setIntegral,
      integral_congr_ae h1, setIntegral_edgeDerivL2_eq_sub (hL j), hφ0 j hj, sub_zero,
      hφL j j₀]; ring
  · simp

/-- Resonance sharpness for mixed Dirichlet--Neumann star networks: when `isDir` is nonempty and
`∑ j, (if isDir j then k j / L j else 0) = 0`, `starMixedHarmonicState` is a nonzero homogeneous
weak solution (`f = 0`). -/
theorem exists_ne_zero_starMixed_of_sum_eq_zero {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) [DecidablePred isDir] (k : Fin N → ℝ) (hDir : ∃ j₀ : Fin N, isDir j₀)
    (hsum : (∑ j : Fin N, if isDir j then k j / L j else 0) = 0) :
    ∃ ψ : StarH1Mixed L hL isDir, ψ ≠ 0 ∧ IsStarMixedWeakSolution L hL isDir k 0 ψ := by
  obtain ⟨j₀, _⟩ := hDir
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by intro h; subst h; exact j₀.elim0)
  refine ⟨starMixedHarmonicState L hL isDir, starMixedHarmonicState_ne_zero hN L hL isDir,
    isStarMixedWeakSolution_iff.mpr fun φ ↦ ?_⟩
  rw [starMixedFormConst_harmonicState_left L hL isDir k j₀ φ, hsum, zero_mul, zero_apply]

private def starSignFlipHat {N : ℕ} (L : Fin N → ℝ) (k : Fin N → ℝ) :
    StarH1Hat L →L[ℝ] StarH1Hat L :=
  let _ := Classical.decPred (fun j : Fin N ↦ 0 < k j)
  (PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin N ↦ EdgeH1 (L j))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin N ↦
      (if 0 < k j then (1 : ℝ) else -1) • starH1HatProj L j)

private theorem starSignFlipHat_apply {N : ℕ} (L : Fin N → ℝ) (k : Fin N → ℝ)
    (u : StarH1Hat L) (j : Fin N) :
    starSignFlipHat L k u j = (if 0 < k j then (1 : ℝ) else -1) • u j := by
  classical
  dsimp only [starSignFlipHat]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

private theorem starSignFlipHat_involutive {N : ℕ} (L : Fin N → ℝ) (k : Fin N → ℝ)
    (u : StarH1Hat L) : starSignFlipHat L k (starSignFlipHat L k u) = u := by
  classical
  refine PiLp.ext fun j ↦ ?_
  rw [starSignFlipHat_apply, starSignFlipHat_apply, smul_smul]; split_ifs <;> simp

private theorem mul_sign_eq_abs {x : ℝ} (hx : x ≠ 0) :
    x * (if 0 < x then (1 : ℝ) else -1) = |x| := by
  split_ifs with h
  · rw [abs_of_pos h, mul_one]
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hx)]; ring

private def vTraceCLM {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (M : Submodule ℝ (StarH1Hat L)) (j₀ : Fin N) : ↥M →L[ℝ] ℝ :=
  (edgeTraceL (hL j₀)).comp ((starH1HatProj L j₀).comp M.subtypeL)

private theorem vTraceCLM_apply {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (M : Submodule ℝ (StarH1Hat L)) (j₀ : Fin N) (ψ : ↥M) :
    vTraceCLM hL M j₀ ψ = edgeTraceL (hL j₀) (ψ.val j₀) := by
  change edgeTraceL (hL j₀) (starH1HatProj L j₀ (M.subtypeL ψ)) = _
  rw [Submodule.subtypeL_apply, starH1HatProj_apply]

private def vProjCLM {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (M : Submodule ℝ (StarH1Hat L)) (j₀ : Fin N) (u₁ : ↥M) : ↥M →L[ℝ] ↥M :=
  ContinuousLinearMap.id ℝ _ - (vTraceCLM hL M j₀).smulRight u₁

private theorem vProjCLM_apply {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (M : Submodule ℝ (StarH1Hat L)) (j₀ : Fin N) (u₁ ψ : ↥M) :
    vProjCLM hL M j₀ u₁ ψ = ψ - vTraceCLM hL M j₀ ψ • u₁ := (rfl)

private theorem vProjCLM_trace {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (M : Submodule ℝ (StarH1Hat L))
    (hM_cont : ∀ (ψ : ↥M) (i j : Fin N),
      edgeTraceL (hL i) (ψ.val i) = edgeTraceL (hL j) (ψ.val j))
    (j₀ : Fin N) (u₁ : ↥M) (hu₁_tr : edgeTraceL (hL j₀) (u₁.val j₀) = 1)
    (ψ : ↥M) (j : Fin N) :
    edgeTraceL (hL j) ((vProjCLM hL M j₀ u₁ ψ).val j) = 0 := by
  rw [vProjCLM_apply, Submodule.coe_sub, Submodule.coe_smul_of_tower, PiLp.sub_apply,
    PiLp.smul_apply, map_sub, map_smul, smul_eq_mul, vTraceCLM_apply, hM_cont ψ j j₀,
    hM_cont u₁ j j₀, hu₁_tr, mul_one, sub_self]

private def vFlipCLM {N : ℕ} (L k : Fin N → ℝ) (M : Submodule ℝ (StarH1Hat L))
    (P₀ : ↥M →L[ℝ] ↥M) (hP₀_mem : ∀ ψ : ↥M, starSignFlipHat L k (P₀ ψ).val ∈ M) :
    ↥M →L[ℝ] ↥M :=
  ((starSignFlipHat L k).comp (M.subtypeL.comp P₀)).codRestrict M hP₀_mem

private theorem vFlipCLM_val {N : ℕ} (L k : Fin N → ℝ) (M : Submodule ℝ (StarH1Hat L))
    (P₀ : ↥M →L[ℝ] ↥M) (hP₀_mem : ∀ ψ : ↥M, starSignFlipHat L k (P₀ ψ).val ∈ M) (ψ : ↥M) :
    (vFlipCLM L k M P₀ hP₀_mem ψ).val = starSignFlipHat L k (P₀ ψ).val := (rfl)

private def vSplitTclm {N : ℕ} (L k : Fin N → ℝ) (M : Submodule ℝ (StarH1Hat L))
    (P₀ : ↥M →L[ℝ] ↥M) (hP₀_mem : ∀ ψ : ↥M, starSignFlipHat L k (P₀ ψ).val ∈ M)
    (vTr : ↥M →L[ℝ] ℝ) (u₁ : ↥M) (sΔ : ℝ) : ↥M →L[ℝ] ↥M :=
  vFlipCLM L k M P₀ hP₀_mem + (sΔ • vTr).smulRight u₁

private theorem vSplitTclm_apply {N : ℕ} (L k : Fin N → ℝ) (M : Submodule ℝ (StarH1Hat L))
    (P₀ : ↥M →L[ℝ] ↥M) (hP₀_mem : ∀ ψ : ↥M, starSignFlipHat L k (P₀ ψ).val ∈ M)
    (vTr : ↥M →L[ℝ] ℝ) (u₁ : ↥M) (sΔ : ℝ) (ψ : ↥M) :
    vSplitTclm L k M P₀ hP₀_mem vTr u₁ sΔ ψ =
      vFlipCLM L k M P₀ hP₀_mem ψ + (sΔ * vTr ψ) • u₁ := (rfl)

private theorem vSplitTclm_involutive {N : ℕ} (L k : Fin N → ℝ) (M : Submodule ℝ (StarH1Hat L))
    (P₀ : ↥M →L[ℝ] ↥M) (hP₀_mem : ∀ ψ : ↥M, starSignFlipHat L k (P₀ ψ).val ∈ M)
    (vTr : ↥M →L[ℝ] ℝ) (u₁ : ↥M) (sΔ : ℝ)
    (hP₀ : ∀ ψ : ↥M, P₀ ψ = ψ - vTr ψ • u₁) (hv_u₁ : vTr u₁ = 1)
    (hv_S₀ : ∀ ψ : ↥M, vTr (vFlipCLM L k M P₀ hP₀_mem ψ) = 0) (hsΔ : sΔ * sΔ = 1) (ψ : ↥M) :
    vSplitTclm L k M P₀ hP₀_mem vTr u₁ sΔ
      (vSplitTclm L k M P₀ hP₀_mem vTr u₁ sΔ ψ) = ψ := by
  have hvT : vTr (vSplitTclm L k M P₀ hP₀_mem vTr u₁ sΔ ψ) = sΔ * vTr ψ := by
    rw [vSplitTclm_apply, map_add, map_smul, hv_S₀ ψ, zero_add, hv_u₁, smul_eq_mul, mul_one]
  have hPT : P₀ (vSplitTclm L k M P₀ hP₀_mem vTr u₁ sΔ ψ) = vFlipCLM L k M P₀ hP₀_mem ψ := by
    rw [hP₀, hvT, vSplitTclm_apply, add_sub_cancel_right]
  have hST : vFlipCLM L k M P₀ hP₀_mem (vSplitTclm L k M P₀ hP₀_mem vTr u₁ sΔ ψ) = P₀ ψ := by
    apply Subtype.ext
    rw [vFlipCLM_val, hPT, vFlipCLM_val, starSignFlipHat_involutive]
  rw [vSplitTclm_apply, hST, hvT, ← mul_assoc, hsΔ, one_mul, hP₀, sub_add_cancel]

private def vSplitEquiv {N : ℕ} (L k : Fin N → ℝ) (M : Submodule ℝ (StarH1Hat L))
    (P₀ : ↥M →L[ℝ] ↥M) (hP₀_mem : ∀ ψ : ↥M, starSignFlipHat L k (P₀ ψ).val ∈ M)
    (vTr : ↥M →L[ℝ] ℝ) (u₁ : ↥M) (sΔ : ℝ)
    (hP₀ : ∀ ψ : ↥M, P₀ ψ = ψ - vTr ψ • u₁) (hv_u₁ : vTr u₁ = 1)
    (hv_S₀ : ∀ ψ : ↥M, vTr (vFlipCLM L k M P₀ hP₀_mem ψ) = 0) (hsΔ : sΔ * sΔ = 1) :
    ↥M ≃L[ℝ] ↥M :=
  ContinuousLinearEquiv.equivOfInverse
    (vSplitTclm L k M P₀ hP₀_mem vTr u₁ sΔ) (vSplitTclm L k M P₀ hP₀_mem vTr u₁ sΔ)
    (vSplitTclm_involutive L k M P₀ hP₀_mem vTr u₁ sΔ hP₀ hv_u₁ hv_S₀ hsΔ)
    (vSplitTclm_involutive L k M P₀ hP₀_mem vTr u₁ sΔ hP₀ hv_u₁ hv_S₀ hsΔ)

private theorem vSplitEquiv_apply {N : ℕ} (L k : Fin N → ℝ) (M : Submodule ℝ (StarH1Hat L))
    (P₀ : ↥M →L[ℝ] ↥M) (hP₀_mem : ∀ ψ : ↥M, starSignFlipHat L k (P₀ ψ).val ∈ M)
    (vTr : ↥M →L[ℝ] ℝ) (u₁ : ↥M) (sΔ : ℝ)
    (hP₀ : ∀ ψ : ↥M, P₀ ψ = ψ - vTr ψ • u₁) (hv_u₁ : vTr u₁ = 1)
    (hv_S₀ : ∀ ψ : ↥M, vTr (vFlipCLM L k M P₀ hP₀_mem ψ) = 0) (hsΔ : sΔ * sΔ = 1) (ψ : ↥M) :
    vSplitEquiv L k M P₀ hP₀_mem vTr u₁ sΔ hP₀ hv_u₁ hv_S₀ hsΔ ψ =
      vFlipCLM L k M P₀ hP₀_mem ψ + (sΔ * vTr ψ) • u₁ := (rfl)

private theorem vertexSplit_bilin_eval {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (B : V →L[ℝ] V →L[ℝ] ℝ) (P₀ S₀ : V → V) (u₁ : V)
    (vTr : V → ℝ) (sΔ Δ : ℝ) (hΔ : Δ ≠ 0) (hsΔ : sΔ = if 0 < Δ then 1 else -1)
    (hψ_eq : ∀ ψ : V, ψ = P₀ ψ + vTr ψ • u₁)
    (hB_P₀_u₁ : ∀ ψ : V, B (P₀ ψ) u₁ = 0)
    (hB_u₁_S₀ : ∀ ψ : V, B u₁ (S₀ ψ) = 0)
    (hB_u₁_u₁ : B u₁ u₁ = Δ) (ψ : V) :
    B ψ (S₀ ψ + (sΔ * vTr ψ) • u₁) = B (P₀ ψ) (S₀ ψ) + |Δ| * (vTr ψ) ^ 2 := by
  nth_rw 1 [hψ_eq ψ]
  rw [B.map_add, add_apply, B.map_smul, smul_apply, (B (P₀ ψ)).map_add,
    (B (P₀ ψ)).map_smul, (B u₁).map_add, (B u₁).map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, hB_P₀_u₁ ψ, hB_u₁_S₀ ψ, hB_u₁_u₁, mul_zero, add_zero, zero_add]
  have hmul : Δ * sΔ = |Δ| := by rw [hsΔ]; exact mul_sign_eq_abs hΔ
  calc B (P₀ ψ) (S₀ ψ) + vTr ψ * (sΔ * vTr ψ * Δ)
      = B (P₀ ψ) (S₀ ψ) + (Δ * sΔ) * (vTr ψ) ^ 2 := by ring
    _ = B (P₀ ψ) (S₀ ψ) + |Δ| * (vTr ψ) ^ 2 := by rw [hmul]

private theorem vertexSplit_coercive_step {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] (ψ p u₁ : V) (v D Δ cP C : ℝ)
    (hψ : ψ = p + v • u₁) (hΔ : Δ ≠ 0) (hD : 0 ≤ D) (hp : ‖p‖ ^ 2 ≤ cP * D)
    (hC_pos : 0 < C) (hC1 : 2 * cP ≤ C) (hC2 : 2 * (1 + ‖u₁‖ ^ 2) / |Δ| ≤ C) :
    (1 / C) * ‖ψ‖ ^ 2 ≤ D + |Δ| * v ^ 2 := by
  have hΔ_abs : 0 < |Δ| := abs_pos.mpr hΔ
  have htri : ‖ψ‖ ≤ ‖p‖ + ‖v • u₁‖ := by
    nth_rw 1 [hψ]; exact norm_add_le p (v • u₁)
  have hsq : ‖ψ‖ ^ 2 ≤ (‖p‖ + |v| * ‖u₁‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg ψ) htri 2
    rwa [norm_smul, Real.norm_eq_abs] at h1
  have hψ_norm : ‖ψ‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * (1 + ‖u₁‖ ^ 2) * v ^ 2 := by
    have h2 : (‖p‖ + |v| * ‖u₁‖) ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * (|v| * ‖u₁‖) ^ 2 := by
      nlinarith [sq_nonneg (‖p‖ - |v| * ‖u₁‖)]
    have h3 : 2 * (|v| * ‖u₁‖) ^ 2 ≤ 2 * (1 + ‖u₁‖ ^ 2) * v ^ 2 := by
      rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg v]
    exact hsq.trans (h2.trans (add_le_add le_rfl h3))
  have ht1 : 2 * ‖p‖ ^ 2 ≤ C * D := by
    refine (mul_le_mul_of_nonneg_left hp zero_le_two).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC1 hD
  have ht2 : 2 * (1 + ‖u₁‖ ^ 2) * v ^ 2 ≤ C * (|Δ| * v ^ 2) := by
    have hC2' : 2 * (1 + ‖u₁‖ ^ 2) ≤ C * |Δ| := (div_le_iff₀ hΔ_abs).mp hC2
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hC2' (sq_nonneg v)
  have hC_bound : ‖ψ‖ ^ 2 ≤ C * (D + |Δ| * v ^ 2) := by
    rw [mul_add]
    exact hψ_norm.trans (add_le_add ht1 ht2)
  rw [one_div, inv_mul_le_iff₀ hC_pos]
  exact hC_bound

private theorem vertexSplit_P₀_bound {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    (M : Submodule ℝ (StarH1Hat L)) (p : ↥M)
    (hp_tr : ∀ j : Fin N, edgeTraceL (hL j) (p.val j) = 0)
    {k : Fin N → ℝ} {kMin LMax : ℝ} (hkMin_pos : 0 < kMin)
    (hkMin_le : ∀ j : Fin N, kMin ≤ |k j|) (hLMax_ge : ∀ j : Fin N, L j ≤ LMax) :
    ‖p‖ ^ 2 ≤ ((1 + LMax ^ 2) / kMin) *
      ∑ j : Fin N, |k j| * ‖edgeDerivL2 (L j) (p.val j)‖ ^ 2 := by
  have h1LMax : 0 ≤ 1 + LMax ^ 2 := by positivity
  rw [(Submodule.norm_coe p).symm, norm_starH1Hat_sq_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj_p := norm_edgeH1_sq_le_of_edgeTraceL_eq_zero (hL j) (hp_tr j)
  have hLj : (L j) ^ 2 ≤ LMax ^ 2 := pow_le_pow_left₀ (hL j).le (hLMax_ge j) 2
  have hrat : 1 ≤ |k j| / kMin := (one_le_div hkMin_pos).mpr (hkMin_le j)
  calc ‖p.val j‖ ^ 2
      ≤ (1 + LMax ^ 2) * ‖edgeDerivL2 (L j) (p.val j)‖ ^ 2 :=
        hj_p.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hLj) (sq_nonneg _))
    _ ≤ (1 + LMax ^ 2) * (|k j| / kMin) * ‖edgeDerivL2 (L j) (p.val j)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h1LMax hrat) (sq_nonneg _)
    _ = ((1 + LMax ^ 2) / kMin) * (|k j| * ‖edgeDerivL2 (L j) (p.val j)‖ ^ 2) := by ring

private theorem isTCoercive_of_vertexSplit_aux {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {k : Fin N → ℝ} (hk : ∀ j, k j ≠ 0) (M : Submodule ℝ (StarH1Hat L))
    (j₀ : Fin N) (u₁ : ↥M) (hu₁_tr : edgeTraceL (hL j₀) (u₁.val j₀) = 1)
    (vTr : ↥M →L[ℝ] ℝ) (hvTr : ∀ ψ : ↥M, vTr ψ = edgeTraceL (hL j₀) (ψ.val j₀))
    (P₀ : ↥M →L[ℝ] ↥M) (hP₀ : ∀ ψ : ↥M, P₀ ψ = ψ - vTr ψ • u₁)
    (hP₀_tr : ∀ (ψ : ↥M) (j : Fin N), edgeTraceL (hL j) ((P₀ ψ).val j) = 0)
    (hP₀_mem : ∀ ψ : ↥M, starSignFlipHat L k (P₀ ψ).val ∈ M)
    (B : ↥M →L[ℝ] ↥M →L[ℝ] ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (hB_left : ∀ φ : ↥M, B u₁ φ = Δ * edgeTraceL (hL j₀) (φ.val j₀))
    (hB_symm : ∀ ψ φ : ↥M, B ψ φ = B φ ψ)
    (hB_pinned : ∀ ψ φ : ↥M, edgeTraceL (hL j₀) (ψ.val j₀) = 0 →
      edgeTraceL (hL j₀) (φ.val j₀) = 0 →
        B ψ φ = ∑ j : Fin N, k j * ⟪edgeDerivL2 (L j) (ψ.val j), edgeDerivL2 (L j) (φ.val j)⟫_ℝ) :
    IsTCoercive B := by
  classical
  have hv_u₁ : vTr u₁ = 1 := (hvTr u₁).trans hu₁_tr
  have hv_S₀ : ∀ ψ : ↥M, vTr (vFlipCLM L k M P₀ hP₀_mem ψ) = 0 := fun ψ ↦ by
    rw [hvTr, vFlipCLM_val, starSignFlipHat_apply, map_smul, hP₀_tr ψ j₀, smul_zero]
  let sΔ : ℝ := if 0 < Δ then 1 else -1
  have hsΔ_sq : sΔ * sΔ = 1 := by dsimp [sΔ]; split_ifs <;> ring
  suffices ∀ (T : ↥M ≃L[ℝ] ↥M),
      (∀ ψ : ↥M, T ψ = vFlipCLM L k M P₀ hP₀_mem ψ + (sΔ * vTr ψ) • u₁) →
        IsTCoercive B from
    this (vSplitEquiv L k M P₀ hP₀_mem vTr u₁ sΔ hP₀ hv_u₁ hv_S₀ hsΔ_sq)
      (vSplitEquiv_apply L k M P₀ hP₀_mem vTr u₁ sΔ hP₀ hv_u₁ hv_S₀ hsΔ_sq)
  intro T hT_apply
  have hU_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  obtain ⟨kMin, hkMin_pos, hkMin_le⟩ : ∃ kMin : ℝ, 0 < kMin ∧ ∀ j : Fin N, kMin ≤ |k j| :=
    ⟨Finset.univ.inf' hU_ne (fun j ↦ |k j|),
      (Finset.lt_inf'_iff hU_ne).mpr fun j _ ↦ abs_pos.mpr (hk j),
      fun j ↦ Finset.inf'_le (fun i ↦ |k i|) (Finset.mem_univ j)⟩
  obtain ⟨LMax, hLMax_ge⟩ : ∃ LMax : ℝ, ∀ j : Fin N, L j ≤ LMax :=
    ⟨Finset.univ.sup' hU_ne L, fun j ↦ Finset.le_sup' L (Finset.mem_univ j)⟩
  have hΔ_abs : 0 < |Δ| := abs_pos.mpr hΔ
  obtain ⟨C, hC_pos, hC1, hC2⟩ : ∃ C : ℝ,
      0 < C ∧ 2 * ((1 + LMax ^ 2) / kMin) ≤ C ∧ 2 * (1 + ‖u₁‖ ^ 2) / |Δ| ≤ C :=
    ⟨max (2 * ((1 + LMax ^ 2) / kMin)) (2 * (1 + ‖u₁‖ ^ 2) / |Δ|),
      lt_of_lt_of_le (by positivity) (le_max_right _ _), le_max_left _ _, le_max_right _ _⟩
  refine IsTCoercive.of_apply_right T (div_pos one_pos hC_pos) fun ψ ↦ ?_
  have hB_u₁_u₁ : B u₁ u₁ = Δ := by rw [hB_left, hu₁_tr, mul_one]
  have hB_P₀_S₀ : B (P₀ ψ) (vFlipCLM L k M P₀ hP₀_mem ψ) =
      ∑ j : Fin N, |k j| * ‖edgeDerivL2 (L j) ((P₀ ψ).val j)‖ ^ 2 := by
    rw [hB_pinned (P₀ ψ) _ (hP₀_tr ψ j₀) (by rw [← hvTr]; exact hv_S₀ ψ)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_eq : (vFlipCLM L k M P₀ hP₀_mem ψ).val j =
        (if 0 < k j then (1 : ℝ) else -1) • (P₀ ψ).val j := by
      rw [vFlipCLM_val, starSignFlipHat_apply]
    rw [hj_eq, map_smul, inner_smul_right, real_inner_self_eq_norm_sq,
      ← mul_assoc, mul_comm (k j), mul_comm _ (k j), mul_sign_eq_abs (hk j)]
  have hform : B ψ (T ψ) =
      (∑ j : Fin N, |k j| * ‖edgeDerivL2 (L j) ((P₀ ψ).val j)‖ ^ 2) + |Δ| * (vTr ψ) ^ 2 := by
    rw [hT_apply, vertexSplit_bilin_eval B P₀ (vFlipCLM L k M P₀ hP₀_mem) u₁ vTr sΔ Δ hΔ rfl
      (fun x ↦ by rw [hP₀, sub_add_cancel])
      (fun x ↦ by rw [hB_symm, hB_left, hP₀_tr x j₀, mul_zero])
      (fun x ↦ by rw [hB_left, ← hvTr, hv_S₀ x, mul_zero])
      hB_u₁_u₁ ψ, hB_P₀_S₀]
  rw [hform]
  exact vertexSplit_coercive_step ψ (P₀ ψ) u₁ (vTr ψ) _ Δ ((1 + LMax ^ 2) / kMin) C
    (by rw [hP₀, sub_add_cancel]) hΔ
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (vertexSplit_P₀_bound hL M (P₀ ψ) (hP₀_tr ψ) hkMin_pos hkMin_le hLMax_ge)
    hC_pos hC1 hC2

private theorem isTCoercive_of_vertexSplit {N : ℕ} {L : Fin N → ℝ} (hL : ∀ j, 0 < L j)
    {k : Fin N → ℝ} (hk : ∀ j, k j ≠ 0) (M : Submodule ℝ (StarH1Hat L))
    (hM_cont : ∀ (ψ : ↥M) (i j : Fin N), edgeTraceL (hL i) (ψ.val i) = edgeTraceL (hL j) (ψ.val j))
    (j₀ : Fin N) (u₁ : ↥M) (hu₁_tr : edgeTraceL (hL j₀) (u₁.val j₀) = 1)
    (hflip_mem : ∀ ψ : ↥M, edgeTraceL (hL j₀) (ψ.val j₀) = 0 → starSignFlipHat L k ψ.val ∈ M)
    (B : ↥M →L[ℝ] ↥M →L[ℝ] ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (hB_left : ∀ φ : ↥M, B u₁ φ = Δ * edgeTraceL (hL j₀) (φ.val j₀))
    (hB_symm : ∀ ψ φ : ↥M, B ψ φ = B φ ψ)
    (hB_pinned : ∀ ψ φ : ↥M, edgeTraceL (hL j₀) (ψ.val j₀) = 0 →
      edgeTraceL (hL j₀) (φ.val j₀) = 0 →
        B ψ φ = ∑ j : Fin N, k j * ⟪edgeDerivL2 (L j) (ψ.val j), edgeDerivL2 (L j) (φ.val j)⟫_ℝ) :
    IsTCoercive B :=
  isTCoercive_of_vertexSplit_aux hL hk M j₀ u₁ hu₁_tr
    (vTraceCLM hL M j₀) (vTraceCLM_apply hL M j₀)
    (vProjCLM hL M j₀ u₁) (vProjCLM_apply hL M j₀ u₁)
    (vProjCLM_trace hL M hM_cont j₀ u₁ hu₁_tr)
    (fun ψ ↦ hflip_mem _ (vProjCLM_trace hL M hM_cont j₀ u₁ hu₁_tr ψ j₀))
    B hΔ hB_left hB_symm hB_pinned

/-- General $T$-coercivity on `StarH1Mixed L hL isDir`: if every `k j ≠ 0`, `isDir` is nonempty,
and `∑ j, (if isDir j then k j / L j else 0) ≠ 0`, then `starMixedFormConst L hL isDir k` is
$T$-coercive. -/
theorem isTCoercive_starMixedFormConst {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (isDir : Fin N → Prop) [DecidablePred isDir] (k : Fin N → ℝ) (hk : ∀ j : Fin N, k j ≠ 0)
    (hDir : ∃ j₀ : Fin N, isDir j₀)
    (hsum : (∑ j : Fin N, if isDir j then k j / L j else 0) ≠ 0) :
    IsTCoercive (starMixedFormConst L hL isDir k) := by
  obtain ⟨j₀, _⟩ := hDir
  refine isTCoercive_of_vertexSplit hL hk (starH1MixedSubmodule L hL isDir)
    (fun ψ i j ↦ (mem_starH1MixedSubmodule_iff.mp ψ.2).1 i j) j₀
    (starMixedHarmonicState L hL isDir) (edgeTraceL_starMixedHarmonicState L hL isDir j₀)
    (fun ψ htr0 ↦ by
      obtain ⟨hψL, hψ0⟩ := mem_starH1MixedSubmodule_iff.mp ψ.2
      refine mem_starH1MixedSubmodule_iff.mpr ⟨fun i j ↦ ?_, fun j hj ↦ ?_⟩
      · rw [starSignFlipHat_apply, starSignFlipHat_apply, map_smul, map_smul,
          hψL i j₀, hψL j j₀, htr0, smul_zero, smul_zero]
      · rw [starSignFlipHat_apply, map_smul, hψ0 j hj, smul_zero])
    (starMixedFormConst L hL isDir k) hsum
    (starMixedFormConst_harmonicState_left L hL isDir k j₀)
    (starMixedFormConst_symm L hL isDir k)
    (fun ψ φ _ _ ↦ starMixedFormConst_apply L hL isDir k ψ φ)

/-! ### Section 3: Theorem 3.1, Corollary 3.4, and erratum counterexample -/

private theorem card_filter_lt_nat {N a : ℕ} (ha : a ≤ N) :
    (Finset.univ.filter (fun j : Fin N ↦ j.val < a)).card = a := by
  have hEq : Finset.univ.filter (fun j : Fin N ↦ j.val < a) =
      Finset.univ.map (Fin.castLEEmb ha) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.coe_castLEEmb]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [hEq, Finset.card_map, Finset.card_fin]

private theorem card_filter_Ico_nat {N a b : ℕ} (hab : a + b ≤ N) :
    (Finset.univ.filter (fun j : Fin N ↦ a ≤ j.val ∧ j.val < a + b)).card = b := by
  let emb : Fin b ↪ Fin N :=
    ⟨fun i ↦ ⟨a + i.val, by omega⟩,
      fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have hEq : Finset.univ.filter (fun j : Fin N ↦ a ≤ j.val ∧ j.val < a + b) =
      Finset.univ.map emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    refine ⟨fun hj ↦ ⟨⟨j.val - a, by omega⟩, Fin.ext (Nat.add_sub_of_le hj.1)⟩, ?_⟩
    rintro ⟨i, rfl⟩
    exact ⟨Nat.le_add_right a i.val, Nat.add_lt_add_left i.isLt a⟩
  rw [hEq, Finset.card_map, Finset.card_fin]

/-- **Theorem 3.1 (`\label{th_star_Neuman_constant}`, Unit-Edge Two-Phase Mixed
Dirichlet--Neumann Star Well-Posedness)**: on an `N`-edge star graph with
`NdPos + NnPos + NdNeg + NnNeg = N`, `1 ≤ NdPos`, `1 ≤ NdNeg`, unit edge lengths, positive
conductivities on the first `NdPos + NnPos` edges equal to `kPlus > 0` on the `NdPos` dielectric
Dirichlet edges, and negative conductivities on the remaining edges equal to `kMinus < 0` on the
`NdNeg` metamaterial Dirichlet edges, if `|kMinus| / kPlus ≠ NdPos / NdNeg`, then every
`f ∈ StarHMinus1Mixed` admits a unique weak solution. -/
theorem existsUnique_starMixed_twoPhase_unit {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hNdPos : 1 ≤ NdPos) (hNdNeg : 1 ≤ NdNeg)
    {k : Fin N → ℝ} {kPlus kMinus : ℝ} (hkP : 0 < kPlus) (hkM : kMinus < 0)
    (hk_pos : ∀ j : Fin N, j.val < NdPos + NnPos → 0 < k j)
    (hk_neg : ∀ j : Fin N, NdPos + NnPos ≤ j.val → k j < 0)
    (hk_dPos : ∀ j : Fin N, j.val < NdPos → k j = kPlus)
    (hk_dNeg : ∀ j : Fin N, NdPos + NnPos ≤ j.val → j.val < NdPos + NnPos + NdNeg → k j = kMinus)
    (hne : |kMinus| / kPlus ≠ (NdPos : ℝ) / (NdNeg : ℝ))
    (f : StarHMinus1Mixed (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
      (isStarMixedDirEdge NdPos NnPos NdNeg)) :
    ∃! ψ : StarH1Mixed (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
        (isStarMixedDirEdge NdPos NnPos NdNeg),
      IsStarMixedWeakSolution (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
        (isStarMixedDirEdge NdPos NnPos NdNeg) k f ψ := by
  classical
  have hk_nz : ∀ j : Fin N, k j ≠ 0 := fun j ↦
    if hj : j.val < NdPos + NnPos then (hk_pos j hj).ne' else (hk_neg j (not_lt.mp hj)).ne
  have hDir : ∃ j₀ : Fin N, isStarMixedDirEdge NdPos NnPos NdNeg j₀ :=
    ⟨⟨0, by omega⟩, Or.inl hNdPos⟩
  have hsum : (∑ j : Fin N,
      if isStarMixedDirEdge NdPos NnPos NdNeg j then k j / (1 : ℝ) else 0) ≠ 0 := by
    let S₁ := Finset.univ.filter (fun j : Fin N ↦ j.val < NdPos)
    let S₂ := Finset.univ.filter
      (fun j : Fin N ↦ NdPos + NnPos ≤ j.val ∧ j.val < NdPos + NnPos + NdNeg)
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2.1; omega
    have hunion : S₁ ∪ S₂ = Finset.univ.filter (isStarMixedDirEdge NdPos NnPos NdNeg) := by
      ext j; simp [S₁, S₂, isStarMixedDirEdge]
    rw [← Finset.sum_filter, ← hunion, Finset.sum_union hdisj,
      Finset.sum_congr rfl (s₁ := S₁) (fun j hj ↦ by
        rw [div_one, hk_dPos j (Finset.mem_filter.mp hj).2]),
      Finset.sum_congr rfl (s₁ := S₂) (fun j hj ↦ by
        rcases (Finset.mem_filter.mp hj).2 with ⟨h1, h2⟩; rw [div_one, hk_dNeg j h1 h2]),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_filter_lt_nat (by omega), card_filter_Ico_nat (by omega)]
    intro hzero; apply hne
    rw [abs_of_neg hkM, div_eq_div_iff hkP.ne' (Nat.cast_ne_zero.mpr (by omega))]; linarith
  exact (isTCoercive_starMixedFormConst (fun _ : Fin N ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    (isStarMixedDirEdge NdPos NnPos NdNeg) k hk_nz hDir hsum).existsUnique_forall_eq f

/-- General mixed-boundary star well-posedness (repaired Corollary 3.4): for arbitrary positive
edge lengths `L`, `NdPos + NnPos + NdNeg + NnNeg = N` with `1 ≤ NdPos + NdNeg`, and nonzero
sign-partitioned conductivities `k`, if the Dirichlet-edge sum
`∑ j, (if isStarMixedDirEdge NdPos NnPos NdNeg j then k j / L j else 0)` is nonzero, then every
`f ∈ StarHMinus1Mixed` admits a unique weak solution. -/
theorem existsUnique_starMixed_general {N NdPos NnPos NdNeg NnNeg : ℕ}
    (hN : NdPos + NnPos + NdNeg + NnNeg = N) (hDir_ge : 1 ≤ NdPos + NdNeg)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (k : Fin N → ℝ)
    (hk_pos : ∀ j : Fin N, j.val < NdPos + NnPos → 0 < k j)
    (hk_neg : ∀ j : Fin N, NdPos + NnPos ≤ j.val → k j < 0)
    (hsum : (∑ j : Fin N,
      if isStarMixedDirEdge NdPos NnPos NdNeg j then k j / L j else 0) ≠ 0)
    (f : StarHMinus1Mixed L hL (isStarMixedDirEdge NdPos NnPos NdNeg)) :
    ∃! ψ : StarH1Mixed L hL (isStarMixedDirEdge NdPos NnPos NdNeg),
      IsStarMixedWeakSolution L hL (isStarMixedDirEdge NdPos NnPos NdNeg) k f ψ := by
  have hk_nz : ∀ j : Fin N, k j ≠ 0 := fun j ↦
    if hj : j.val < NdPos + NnPos then (hk_pos j hj).ne' else (hk_neg j (not_lt.mp hj)).ne
  have hDir : ∃ j₀ : Fin N, isStarMixedDirEdge NdPos NnPos NdNeg j₀ := by
    rcases Nat.eq_zero_or_pos NdPos with rfl | h1
    · exact ⟨⟨NnPos, by omega⟩, Or.inr ⟨by dsimp; omega, by dsimp; omega⟩⟩
    · exact ⟨⟨0, by omega⟩, Or.inl h1⟩
  exact (isTCoercive_starMixedFormConst L hL (isStarMixedDirEdge NdPos NnPos NdNeg) k
    hk_nz hDir hsum).existsUnique_forall_eq f

/-- Genuine-carrier counterexample to the literal lower summation index `l = N_d^+ + N_n^+` in
Corollary 3.4: on `N = 3` (`NdPos = 1, NnPos = 1, NdNeg = 1, NnNeg = 0`) with `L = (1, 1, 1)` and
`k = ![1, 1, -1]`, all standing sign hypotheses hold and the literal sum
`k 0 / L 0 + (k 1 / L 1 + k 2 / L 2) = 1` is nonzero, yet a nonzero broken `H²` harmonic state
solves both the strong homogeneous boundary-value problem and `IsStarMixedWeakSolution ... 0`. -/
theorem exists_ne_zero_starMixed_coro34_literal_sum :
    let L : Fin 3 → ℝ := fun _ ↦ 1
    let hL : ∀ j : Fin 3, 0 < L j := fun _ ↦ zero_lt_one
    let k : Fin 3 → ℝ := ![1, 1, -1]
    let isDir : Fin 3 → Prop := isStarMixedDirEdge 1 1 1
    (∀ j : Fin 3, j.val < 1 + 1 → 0 < k j) ∧
      (∀ j : Fin 3, 1 + 1 ≤ j.val → k j < 0) ∧
      k 0 / L 0 + (k 1 / L 1 + k 2 / L 2) ≠ 0 ∧
      ∃ u : StarH2Hat L,
        (∀ j : Fin 3, edgeSecondDerivL2 (L j) (u j) = 0) ∧
        (∀ j : Fin 3, ¬ isDir j → edgeH2DerivTrace0 (hL j) (u j) = 0) ∧
        (∑ j : Fin 3, k j * edgeH2DerivTraceL (hL j) (u j)) = 0 ∧
        ∃ hmem : (WithLp.toLp 2 fun j : Fin 3 ↦ edgeH2ToH1 (L j) (u j)) ∈
            starH1MixedSubmodule L hL isDir,
          (⟨WithLp.toLp 2 fun j : Fin 3 ↦ edgeH2ToH1 (L j) (u j), hmem⟩ :
            StarH1Mixed L hL isDir) ≠ 0 ∧
          IsStarMixedWeakSolution L hL isDir k 0
            ⟨WithLp.toLp 2 fun j : Fin 3 ↦ edgeH2ToH1 (L j) (u j), hmem⟩ := by
  classical
  dsimp only
  let L : Fin 3 → ℝ := fun _ ↦ 1
  let hL : ∀ j : Fin 3, 0 < L j := fun _ ↦ zero_lt_one
  let k : Fin 3 → ℝ := ![1, 1, -1]
  let isDir : Fin 3 → Prop := isStarMixedDirEdge 1 1 1
  refine ⟨fun j hj ↦ by fin_cases j <;> simp_all, fun j hj ↦ by fin_cases j <;> simp_all,
    by norm_num [k, L], ?_⟩
  let v₁ : Fin 3 → ℝ := fun _ ↦ 1
  let u : StarH2Hat L := starMixedHarmonicH2 hL isDir v₁
  have hM0 : starMixedMatrix L isDir k *ᵥ v₁ = 0 := by
    rw [starMixedMatrix_mulVec_eq_zero_iff]
    refine ⟨fun _ _ ↦ rfl, ?_⟩
    rw [Fin.sum_univ_three]; norm_num [isDir, isStarMixedDirEdge, k, L, v₁]
  obtain ⟨hcont, hkirch⟩ := (starMixedHarmonicH2_transmission_iff hL isDir k v₁).mpr hM0
  have hdir : ∀ j : Fin 3, isDir j → edgeTrace0 (hL j) (edgeH2ToH1 (L j) (u j)) = 0 := fun j hj ↦ by
    dsimp [u, starMixedHarmonicH2]; rw [ite_eq_left hj, edgeH2ToH1_w22Affine, edgeTrace0_w1pAffine]
  have hneu : ∀ j : Fin 3, ¬ isDir j → edgeH2DerivTrace0 (hL j) (u j) = 0 := fun j hj ↦ by
    dsimp [u, starMixedHarmonicH2]; rw [ite_eq_right hj, edgeH2DerivTrace0_w22Affine]
  have hd2 : ∀ j : Fin 3, edgeSecondDerivL2 (L j) (u j) = 0 := fun j ↦ by
    dsimp [u, starMixedHarmonicH2]; split_ifs <;> exact edgeSecondDerivL2_w22Affine (hL j) _ _
  have hmem : (WithLp.toLp 2 fun j : Fin 3 ↦ edgeH2ToH1 (L j) (u j)) ∈
      starH1MixedSubmodule L hL isDir := mem_starH1MixedSubmodule_iff.mpr ⟨hcont, hdir⟩
  refine ⟨u, hd2, hneu, hkirch, hmem, fun h0 ↦ ?_, isStarMixedWeakSolution_iff.mpr fun φ ↦ ?_⟩
  · have h00 : edgeH2ToH1 (L 0) (u 0) = 0 := by
      simpa using congrArg (fun g : StarH1Hat L ↦ g 0) (congrArg Subtype.val h0)
    have htr : edgeTraceL (hL 0) (edgeH2ToH1 (L 0) (u 0)) = 0 := by rw [h00, map_zero]
    have hd0 : isDir 0 := Or.inl (by decide)
    dsimp [u, starMixedHarmonicH2] at htr
    rw [ite_eq_left hd0, edgeH2ToH1_w22Affine, edgeTraceL_w1pAffine] at htr
    norm_num [L, v₁] at htr
  · rw [starMixedFormConst_eq_sum_neg_secondDeriv L hL isDir k u hcont hdir hneu hkirch φ,
      zero_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hd2 j]

/-! ### Remark 3.2: Pure-Dirichlet specialization and pure-Neumann zero-mean theory -/

/-- When `NnPos = 0`, `NnNeg = 0`, and `NdPos + NdNeg = N`, `starH1MixedSubmodule` recovers
`starH10Submodule`. -/
theorem starH1MixedSubmodule_eq_starH10Submodule {N NdPos NdNeg : ℕ} (hN : NdPos + NdNeg = N)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    starH1MixedSubmodule L hL (isStarMixedDirEdge NdPos 0 NdNeg) = starH10Submodule L hL := by
  have hall : ∀ j : Fin N, isStarMixedDirEdge NdPos 0 NdNeg j := fun j ↦ by
    simp only [isStarMixedDirEdge_iff, add_zero]; have := j.isLt; omega
  ext ψ
  simp only [mem_starH1MixedSubmodule_iff, mem_starH10Submodule_iff, hall, forall_true_left]

/-- When `NdPos = 0` and `NdNeg = 0`, `starH1MixedSubmodule` recovers `starH1Submodule`. -/
theorem starH1MixedSubmodule_eq_starH1Submodule {N : ℕ} (NnPos : ℕ)
    (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    starH1MixedSubmodule L hL (isStarMixedDirEdge 0 NnPos 0) = starH1Submodule L hL := by
  ext ψ; simp [isStarMixedDirEdge]

/-- Pure-Neumann continuous bilinear form on `StarH1 L hL` for edgewise-constant conductivities
`k : Fin N → ℝ`. -/
def starNeumannFormConst {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (k : Fin N → ℝ) :
    StarH1 L hL →L[ℝ] StarH1 L hL →L[ℝ] ℝ :=
  ∑ j : Fin N, k j • ((((innerSL ℝ).comp ((edgeDerivL2 (L j)).comp
    ((starH1HatProj L j).comp (starH1Submodule L hL).subtypeL))).flip.comp
    ((edgeDerivL2 (L j)).comp ((starH1HatProj L j).comp (starH1Submodule L hL).subtypeL))).flip)

@[simp]
theorem starNeumannFormConst_apply {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (ψ φ : StarH1 L hL) :
    starNeumannFormConst L hL k ψ φ =
      ∑ j : Fin N, k j * ⟪edgeDerivL2 (L j) (ψ.val j), edgeDerivL2 (L j) (φ.val j)⟫_ℝ := by
  simp only [starNeumannFormConst, sum_apply, smul_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, Submodule.subtypeL_apply,
    starH1HatProj_apply, smul_eq_mul]

theorem starNeumannFormConst_def {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (ψ φ : StarH1 L hL) :
    starNeumannFormConst L hL k ψ φ =
      ∑ j : Fin N, k j * ⟪edgeDerivL2 (L j) (ψ.val j), edgeDerivL2 (L j) (φ.val j)⟫_ℝ :=
  starNeumannFormConst_apply L hL k ψ φ

/-- Constant unit state `ψ_j(x) = 1` in the pure-Neumann space `StarH1 L hL`. -/
def starConstOneState {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) : StarH1 L hL :=
  ⟨WithLp.toLp 2 (fun _ : Fin N ↦ TauCeti.W1p.const 1),
    mem_starH1Submodule_iff.mpr fun _ _ ↦ by simp⟩

theorem starConstOneState_coe_apply {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (j : Fin N) :
    (starConstOneState L hL).val j = TauCeti.W1p.const 1 := (rfl)

theorem starConstOneState_def {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (j : Fin N) :
    (starConstOneState L hL).val j = TauCeti.W1p.const 1 := (rfl)

private theorem sum_integral_edgeValueL2_eq_inner {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (ψ : StarH1 L hL) :
    (∑ j : Fin N, ∫ x in Ioo 0 (L j), edgeValueL2 (L j) (ψ.val j) x) =
      ⟪starH1HatToL2 L (starConstOneState L hL).val, starH1HatToL2 L ψ.val⟫_ℝ := by
  rw [inner_starL2_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [starH1HatToL2_apply, starH1HatToL2_apply, starConstOneState_coe_apply, edgeValueL2_const,
    inner_edgeL2_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ioo 0 (L j))) (1 : ℝ)] with x hx
  simp only [hx, Function.const_apply, one_mul]

private theorem sum_integral_starConstOneState {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) :
    (∑ j : Fin N, ∫ x in Ioo 0 (L j),
      edgeValueL2 (L j) ((starConstOneState L hL).val j) x) = ∑ j : Fin N, L j := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [starConstOneState_coe_apply, edgeValueL2_const]
  have h1 : ∫ x in Ioo 0 (L j),
      (Lp.const 2 (volume.restrict (Ioo 0 (L j))) (1 : ℝ) : EdgeL2 (L j)) x =
        ∫ _ in Ioo 0 (L j), (1 : ℝ) :=
    integral_congr_ae <|
      (Lp.coeFn_const 2 (volume.restrict (Ioo 0 (L j))) (1 : ℝ)).mono fun _ hx ↦ hx
  rw [h1, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (hL j).le, smul_eq_mul, mul_one]

private def starNeumannAugForm {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j) (k : Fin N → ℝ)
    (j₀ : Fin N) : StarH1 L hL →L[ℝ] StarH1 L hL →L[ℝ] ℝ :=
  let vTr := vTraceCLM hL (starH1Submodule L hL) j₀
  starNeumannFormConst L hL k + vTr.smulRight vTr

private theorem starNeumannAugForm_apply {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (j₀ : Fin N) (ψ φ : StarH1 L hL) :
    starNeumannAugForm L hL k j₀ ψ φ =
      starNeumannFormConst L hL k ψ φ +
        edgeTraceL (hL j₀) (ψ.val j₀) * edgeTraceL (hL j₀) (φ.val j₀) := by
  simp only [starNeumannAugForm, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    vTraceCLM_apply, smul_eq_mul]

private theorem isTCoercive_starNeumannAugForm {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (hk : ∀ j : Fin N, k j ≠ 0) (j₀ : Fin N) :
    IsTCoercive (starNeumannAugForm L hL k j₀) := by
  refine isTCoercive_of_vertexSplit hL hk (starH1Submodule L hL)
    (fun ψ i j ↦ mem_starH1Submodule_iff.mp ψ.2 i j) j₀ (starConstOneState L hL)
    (by simp [starConstOneState_coe_apply])
    (fun ψ htr0 ↦ mem_starH1Submodule_iff.mpr fun i j ↦ by
      have hψ := mem_starH1Submodule_iff.mp ψ.2
      rw [starSignFlipHat_apply, starSignFlipHat_apply, map_smul, map_smul,
        hψ i j₀, hψ j j₀, htr0, smul_zero, smul_zero])
    (starNeumannAugForm L hL k j₀) one_ne_zero
    (fun φ ↦ by
      simp [starNeumannAugForm_apply, starNeumannFormConst_apply, starConstOneState_coe_apply])
    (fun ψ φ ↦ by simp [starNeumannAugForm_apply, starNeumannFormConst_apply, real_inner_comm,
      mul_comm])
    (fun ψ _ hψ _ ↦ by simp [starNeumannAugForm_apply, starNeumannFormConst_apply, hψ])

private theorem existsUnique_starNeumannAugForm {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (hk : ∀ j : Fin N, k j ≠ 0) (j₀ : Fin N)
    (f : StrongDual ℝ (StarH1 L hL)) :
    ∃! w : StarH1 L hL, ∀ φ : StarH1 L hL,
      starNeumannFormConst L hL k w φ +
        edgeTraceL (hL j₀) (w.val j₀) * edgeTraceL (hL j₀) (φ.val j₀) = f φ := by
  obtain ⟨w, hw, hw_uniq⟩ := (isTCoercive_starNeumannAugForm L hL k hk j₀).existsUnique_forall_eq f
  refine ⟨w, fun φ ↦ ?_, fun y hy ↦ hw_uniq y fun φ ↦ ?_⟩
  · rw [← starNeumannAugForm_apply]; exact hw φ
  · rw [starNeumannAugForm_apply]; exact hy φ

private theorem starNeumannFormConst_constOne_left {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (φ : StarH1 L hL) :
    starNeumannFormConst L hL k (starConstOneState L hL) φ = 0 := by
  simp [starNeumannFormConst_apply, starConstOneState_coe_apply]

private theorem starNeumannFormConst_constOne_right {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (ψ : StarH1 L hL) :
    starNeumannFormConst L hL k ψ (starConstOneState L hL) = 0 := by
  simp [starNeumannFormConst_apply, starConstOneState_coe_apply]

private theorem sum_integral_add_smul_constOne {N : ℕ} (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (u : StarH1 L hL) (β : ℝ) :
    (∑ j : Fin N, ∫ x in Ioo 0 (L j),
        edgeValueL2 (L j) ((u + β • starConstOneState L hL).val j) x) =
      (∑ j : Fin N, ∫ x in Ioo 0 (L j), edgeValueL2 (L j) (u.val j) x) +
        β * ∑ j : Fin N, L j := by
  rw [sum_integral_edgeValueL2_eq_inner L hL (u + β • starConstOneState L hL),
    Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul,
    inner_add_right, inner_smul_right, ← sum_integral_edgeValueL2_eq_inner L hL u,
    ← sum_integral_edgeValueL2_eq_inner L hL (starConstOneState L hL),
    sum_integral_starConstOneState L hL]

/-- Pure-Neumann unique zero-mean solvability (Remark 3.2): when `1 ≤ N`, every `k j ≠ 0`, and
`f (starConstOneState L hL) = 0`, there exists a unique `ψ ∈ StarH1 L hL` of zero total mean
`∑ j, ∫_{Ioo 0 (L_j)} ψ_j = 0` solving the pure-Neumann variational problem. -/
theorem existsUnique_starNeumann_zeroMean {N : ℕ} (hN : 1 ≤ N) (L : Fin N → ℝ)
    (hL : ∀ j, 0 < L j) (k : Fin N → ℝ) (hk : ∀ j : Fin N, k j ≠ 0)
    (f : StrongDual ℝ (StarH1 L hL)) (hf : f (starConstOneState L hL) = 0) :
    ∃! ψ : StarH1 L hL,
      (∑ j : Fin N, ∫ x in Ioo 0 (L j), edgeValueL2 (L j) (ψ.val j) x) = 0 ∧
        ∀ φ : StarH1 L hL, starNeumannFormConst L hL k ψ φ = f φ := by
  let j₀ : Fin N := ⟨0, hN⟩
  obtain ⟨w, hw, hw_uniq⟩ := existsUnique_starNeumannAugForm L hL k hk j₀ f
  have hv_w : edgeTraceL (hL j₀) (w.val j₀) = 0 := by
    have h1 := hw (starConstOneState L hL)
    rw [starNeumannFormConst_constOne_right, zero_add, hf, starConstOneState_coe_apply,
      edgeTraceL_const, mul_one] at h1
    exact h1
  have hw_sol : ∀ φ : StarH1 L hL, starNeumannFormConst L hL k w φ = f φ := fun φ ↦ by
    have h1 := hw φ
    rwa [hv_w, zero_mul, add_zero] at h1
  have hLsum_pos : 0 < ∑ j : Fin N, L j :=
    Finset.sum_pos (fun j _ ↦ hL j) ⟨j₀, Finset.mem_univ j₀⟩
  let mw : ℝ := ∑ j : Fin N, ∫ x in Ioo 0 (L j), edgeValueL2 (L j) (w.val j) x
  let α : ℝ := -mw / ∑ j : Fin N, L j
  let ψ₀ : StarH1 L hL := w + α • starConstOneState L hL
  have hψ₀_mean : (∑ j : Fin N, ∫ x in Ioo 0 (L j), edgeValueL2 (L j) (ψ₀.val j) x) = 0 := by
    rw [show ψ₀ = w + α • starConstOneState L hL from rfl,
      sum_integral_add_smul_constOne L hL w α]
    dsimp [α, mw]; field_simp [hLsum_pos.ne']; ring
  have hψ₀_sol : ∀ φ : StarH1 L hL, starNeumannFormConst L hL k ψ₀ φ = f φ := fun φ ↦ by
    rw [show ψ₀ = w + α • starConstOneState L hL from rfl,
      (starNeumannFormConst L hL k).map_add, add_apply,
      (starNeumannFormConst L hL k).map_smul, smul_apply, smul_eq_mul,
      starNeumannFormConst_constOne_left, mul_zero, add_zero, hw_sol φ]
  refine ⟨ψ₀, ⟨hψ₀_mean, hψ₀_sol⟩, fun ψ ⟨hψ_mean, hψ_sol⟩ ↦ ?_⟩
  let c : ℝ := edgeTraceL (hL j₀) (ψ.val j₀)
  have hw' : ψ - c • starConstOneState L hL = w := hw_uniq _ fun φ ↦ by
    have htr' : edgeTraceL (hL j₀) ((ψ - c • starConstOneState L hL).val j₀) = 0 := by
      rw [Submodule.coe_sub, Submodule.coe_smul_of_tower, PiLp.sub_apply, PiLp.smul_apply,
        map_sub, map_smul, starConstOneState_coe_apply, edgeTraceL_const, smul_eq_mul, mul_one,
        sub_self]
    have hB : starNeumannFormConst L hL k (ψ - c • starConstOneState L hL) φ = f φ := by
      rw [(starNeumannFormConst L hL k).map_sub, sub_apply,
        (starNeumannFormConst L hL k).map_smul, smul_apply, smul_eq_mul,
        starNeumannFormConst_constOne_left, mul_zero, sub_zero, hψ_sol φ]
    rw [hB, htr', zero_mul, add_zero]
  have hψ_eq : ψ = w + c • starConstOneState L hL := sub_eq_iff_eq_add.mp hw'
  have hc_eq : c = α := by
    have hm1 := hψ_mean; rw [hψ_eq, sum_integral_add_smul_constOne L hL w c] at hm1
    have hm2 := hψ₀_mean
    rw [show ψ₀ = w + α • starConstOneState L hL from rfl,
      sum_integral_add_smul_constOne L hL w α] at hm2
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp (show (c - α) * ∑ j : Fin N, L j = 0 by linarith)).resolve_right
        hLsum_pos.ne')
  rw [hψ_eq, hc_eq]

/-- Pure-Neumann compatibility characterization (Remark 3.2): when `1 ≤ N` and every `k j ≠ 0`,
the pure-Neumann problem admits a weak solution in `StarH1 L hL` if and only if
`f (starConstOneState L hL) = 0`. -/
theorem exists_starNeumann_iff {N : ℕ} (hN : 1 ≤ N) (L : Fin N → ℝ) (hL : ∀ j, 0 < L j)
    (k : Fin N → ℝ) (hk : ∀ j : Fin N, k j ≠ 0) (f : StrongDual ℝ (StarH1 L hL)) :
    (∃ ψ : StarH1 L hL, ∀ φ : StarH1 L hL, starNeumannFormConst L hL k ψ φ = f φ) ↔
      f (starConstOneState L hL) = 0 := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ by
      rw [← hψ (starConstOneState L hL)]
      simp [starNeumannFormConst_apply, starConstOneState_coe_apply],
    fun hf ↦ ?_⟩
  obtain ⟨ψ, ⟨_, hψ⟩, _⟩ := existsUnique_starNeumann_zeroMean hN L hL k hk f hf
  exact ⟨ψ, hψ⟩

/-! ### Remark 3.3: Broken-interval networks `(0, a) × (a, 1)` -/

/-- **Remark 3.3**: Broken-interval mixed well-posedness with
Dirichlet boundary at `0` (`j = 0`) and Neumann boundary at `1` (`j = 1`): for `a ∈ (0, 1)` and
any `k₁, k₂ ≠ 0`, every `f` admits a unique weak solution. -/
theorem existsUnique_starMixed_interval_dirLeft {a k₁ k₂ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (f : StarHMinus1Mixed ![a, 1 - a] (Fin.forall_fin_two.mpr ⟨ha.1, sub_pos.mpr ha.2⟩)
      (fun j : Fin 2 ↦ j = 0)) :
    ∃! ψ : StarH1Mixed ![a, 1 - a] (Fin.forall_fin_two.mpr ⟨ha.1, sub_pos.mpr ha.2⟩)
        (fun j : Fin 2 ↦ j = 0),
      IsStarMixedWeakSolution ![a, 1 - a] (Fin.forall_fin_two.mpr ⟨ha.1, sub_pos.mpr ha.2⟩)
        (fun j : Fin 2 ↦ j = 0) ![k₁, k₂] f ψ := by
  refine (isTCoercive_starMixedFormConst ![a, 1 - a]
    (Fin.forall_fin_two.mpr ⟨ha.1, sub_pos.mpr ha.2⟩) (fun j : Fin 2 ↦ j = 0) ![k₁, k₂]
    (Fin.forall_fin_two.mpr ⟨hk₁, hk₂⟩) ⟨0, rfl⟩ ?_).existsUnique_forall_eq f
  rw [Fin.sum_univ_two]; simp [div_ne_zero hk₁ ha.1.ne']

/-- **Remark 3.3**: Broken-interval mixed well-posedness with
Neumann boundary at `0` (`j = 0`) and Dirichlet boundary at `1` (`j = 1`): for `a ∈ (0, 1)` and
any `k₁, k₂ ≠ 0`, every `f` admits a unique weak solution. -/
theorem existsUnique_starMixed_interval_dirRight {a k₁ k₂ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (f : StarHMinus1Mixed ![a, 1 - a] (Fin.forall_fin_two.mpr ⟨ha.1, sub_pos.mpr ha.2⟩)
      (fun j : Fin 2 ↦ j = 1)) :
    ∃! ψ : StarH1Mixed ![a, 1 - a] (Fin.forall_fin_two.mpr ⟨ha.1, sub_pos.mpr ha.2⟩)
        (fun j : Fin 2 ↦ j = 1),
      IsStarMixedWeakSolution ![a, 1 - a] (Fin.forall_fin_two.mpr ⟨ha.1, sub_pos.mpr ha.2⟩)
        (fun j : Fin 2 ↦ j = 1) ![k₁, k₂] f ψ := by
  refine (isTCoercive_starMixedFormConst ![a, 1 - a]
    (Fin.forall_fin_two.mpr ⟨ha.1, sub_pos.mpr ha.2⟩) (fun j : Fin 2 ↦ j = 1) ![k₁, k₂]
    (Fin.forall_fin_two.mpr ⟨hk₁, hk₂⟩) ⟨1, rfl⟩ ?_).existsUnique_forall_eq f
  rw [Fin.sum_univ_two]; simp [div_ne_zero hk₂ (sub_pos.mpr ha.2).ne']

/-- **Remark 3.3**: Broken-interval pure-Neumann zero-mean
well-posedness on `(0, a) × (a, 1)` for all nonzero `k₁, k₂ ≠ 0` under
`f (starConstOneState ...) = 0`. -/
theorem existsUnique_starNeumann_interval_zeroMean {a k₁ k₂ : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (f : StrongDual ℝ (StarH1 ![a, 1 - a] (Fin.forall_fin_two.mpr ⟨ha.1, sub_pos.mpr ha.2⟩)))
    (hf : f (starConstOneState ![a, 1 - a]
      (Fin.forall_fin_two.mpr ⟨ha.1, sub_pos.mpr ha.2⟩)) = 0) :
    ∃! ψ : StarH1 ![a, 1 - a] (Fin.forall_fin_two.mpr ⟨ha.1, sub_pos.mpr ha.2⟩),
      (∑ j : Fin 2, ∫ x in Ioo 0 ((![a, 1 - a] : Fin 2 → ℝ) j),
          edgeValueL2 ((![a, 1 - a] : Fin 2 → ℝ) j) (ψ.val j) x) = 0 ∧
        ∀ φ : StarH1 ![a, 1 - a] (Fin.forall_fin_two.mpr ⟨ha.1, sub_pos.mpr ha.2⟩),
          starNeumannFormConst ![a, 1 - a] (Fin.forall_fin_two.mpr ⟨ha.1, sub_pos.mpr ha.2⟩)
            ![k₁, k₂] ψ φ = f φ :=
  existsUnique_starNeumann_zeroMean (by decide) ![a, 1 - a]
    (Fin.forall_fin_two.mpr ⟨ha.1, sub_pos.mpr ha.2⟩) ![k₁, k₂]
    (Fin.forall_fin_two.mpr ⟨hk₁, hk₂⟩) f hf

end Papers.arxiv_2407_06661
