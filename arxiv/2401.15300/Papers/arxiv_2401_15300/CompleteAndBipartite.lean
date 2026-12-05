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
public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2401_15300.Basic
public import Papers.arxiv_2401_15300.MatrixAux

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Positivity

/-!
# Resistance Laplacians and Spectra of Complete and Complete Bipartite Graphs

Formalization of the complete graph `K_n` and complete bipartite graph `K_{p,q}` results of
"Two Laplacians for the resistance distance matrix of a graph" (`arXiv:2401.15300v1`):
closed-form resistance distances, vertex transmissions, resistance Laplacians `R^L` and signless
Laplacians `R^Q`, shifted block-equitable decompositions, exact eigenvalue multisets, ordered
eigenvalues `eigenvalues₀`, and explicit eigenvectors, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15300.resDist_top_of_ne`, `Papers.arxiv_2401_15300.resTransmission_top`,
  `Papers.arxiv_2401_15300.resLapMatrix_top`,
  `Papers.arxiv_2401_15300.resSignlessLapMatrix_top`:
  closed-form resistance distance, transmission, `R^L(K_n)`, and `R^Q(K_n)`.
* `Papers.arxiv_2401_15300.roots_charpoly_resLapMatrix_top`,
  `Papers.arxiv_2401_15300.eigenvalues₀_resLapMatrix_top`,
  `Papers.arxiv_2401_15300.roots_charpoly_resSignlessLapMatrix_top`,
  `Papers.arxiv_2401_15300.eigenvalues₀_resSignlessLapMatrix_top`:
  exact spectra of `R^L(K_n)` and `R^Q(K_n)`.
* `Papers.arxiv_2401_15300.resDist_completeBipartite_inl_inl_of_ne`,
  `Papers.arxiv_2401_15300.resDist_completeBipartite_inr_inr_of_ne`,
  `Papers.arxiv_2401_15300.resDist_completeBipartite_inl_inr`,
  `Papers.arxiv_2401_15300.resTransmission_completeBipartite_inl`,
  `Papers.arxiv_2401_15300.resTransmission_completeBipartite_inr`:
  exact resistance distances and transmissions on `K_{p,q}`.
* `Papers.arxiv_2401_15300.resLapMatrix_completeBipartite_eq_fromBlocks`,
  `Papers.arxiv_2401_15300.resLapMatrix_completeBipartite_eq_shiftedBlock`,
  `Papers.arxiv_2401_15300.roots_charpoly_resLapMatrix_completeBipartite`:
  block form and exact spectrum of `R^L(K_{p,q})`.
* `Papers.arxiv_2401_15300.resSignlessLapMatrix_completeBipartite_eq_fromBlocks`,
  `Papers.arxiv_2401_15300.resSignlessLapMatrix_completeBipartite_eq_shiftedBlock`,
  `Papers.arxiv_2401_15300.bipartiteSignlessQuotPlusRoot`,
  `Papers.arxiv_2401_15300.bipartiteSignlessQuotMinusRoot`,
  `Papers.arxiv_2401_15300.roots_charpoly_resSignlessLapMatrix_completeBipartite`:
  block form and corrected spectrum of `R^Q(K_{p,q})`.

## Source correspondence

* `1main.tex` (`arXiv:2401.15300v1`, lines 155–456):
  - `\label{lcomplete}` (`1main.tex:156-213`): `resDist_top_of_ne`, `resTransmission_top`,
    `resLapMatrix_top`.
  - `\label{lrevalues}` (`1main.tex:214-221`): `roots_charpoly_resLapMatrix_top`,
    `eigenvalues₀_resLapMatrix_top`.
  - `\label{scomplete}` (`1main.tex:223-234`): `resSignlessLapMatrix_top`.
  - Corollary (`1main.tex:235-241`): `roots_charpoly_resSignlessLapMatrix_top`,
    `eigenvalues₀_resSignlessLapMatrix_top`.
  - `\label{lbipartite}` (`1main.tex:244-321`): `resMatrix_completeBipartite_eq_fromBlocks`,
    `resTransmission_completeBipartite_inl`, `resTransmission_completeBipartite_inr`,
    `resLapMatrix_completeBipartite_eq_fromBlocks`,
    `resLapMatrix_completeBipartite_eq_shiftedBlock`.
  - Corollary (`1main.tex:322-358`): `roots_charpoly_resLapMatrix_completeBipartite` and
    explicit eigenvectors.
  - `\label{sbipartite}` (`1main.tex:359-413`):
    `resSignlessLapMatrix_completeBipartite_eq_fromBlocks`,
    `resSignlessLapMatrix_completeBipartite_eq_shiftedBlock`.
  - Corollary (`1main.tex:414-456`): `roots_charpoly_resSignlessLapMatrix_completeBipartite` and
    explicit eigenvectors.

## Formalization Notes

* `1main.tex:419, 433, 450` mis-parenthesize `(p + q - 1)` inside the radical as
  `√(9p^2 - 14pq + 9q^2(p+q-1))`; the true eigenvalues of the `2 × 2` quotient matrix of
  `R^Q(K_{p,q})` have `(p + q - 1) * √(9p^2 - 14pq + 9q^2)`.
* Minor proof-text typos in `1main.tex`: `L263` writes `p J_{q×q}` instead of `p I_{q×q}` in
  `L(K_{p,q})`, `L271` writes `-q/2` instead of `-q/p`, `L428` writes `2(p-2)/q + 2(p-1)/q`
  instead of `4(p-1)/q` in the `(1,1)` entry of the quotient matrix, and `L433` writes
  `R^L(K_{p,q})` instead of `R^Q(K_{p,q})`.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2401_15300

private lemma eigenvalues₀_congr {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℝ} (hAB : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by subst hAB; rfl

private lemma mulVec_single_sub_single {W : Type*} [Fintype W] [DecidableEq W]
    (M : Matrix W W ℝ) (u v w : W) :
    (M *ᵥ (Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ))) w = M w u - M w v := by
  rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single, Matrix.mulVec_single]; simp

private lemma single_sub_single_ne_zero {W : Type*} [DecidableEq W] {u v : W} (huv : u ≠ v) :
    (Pi.single u (1 : ℝ) - Pi.single v (1 : ℝ) : W → ℝ) ≠ 0 :=
  fun h ↦ by have hu := congrFun h u; simp [huv.symm] at hu

section CompleteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Unit resistance distance between distinct vertices of the complete graph `K_n` equals
`2 / n`. -/
theorem resDist_top_of_ne {u v : V} (huv : u ≠ v) :
    resDist (⊤ : SimpleGraph V) u v = 2 / (Fintype.card V : ℝ) := by
  have : Nonempty V := ⟨u⟩
  rw [resDist_eq_effectiveResistance SimpleGraph.connected_top,
    SimpleGraph.effectiveResistance_def]
  set n : ℝ := (Fintype.card V : ℝ)
  have hn0 : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let φ : V → ℝ := fun x ↦ if x = u then 1 / n else if x = v then -1 / n else 0
  have hsum_φ : ∑ y : V, φ y = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
      Finset.sum_eq_zero fun y hy ↦ by
        simp [φ, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy), Finset.ne_of_mem_erase hy]]
    simp only [φ, ↓reduceIte, huv.symm]; ring
  have hφ : ((⊤ : SimpleGraph V).resistorNetwork 1).IsUnitPotential u v φ := by
    rw [ElectricalNetwork.ResistorNetwork.isUnitPotential_iff_of_ne _ huv]
    have hnet : ∀ x : V, ((⊤ : SimpleGraph V).resistorNetwork 1).netCurrent φ x = n * φ x := by
      intro x; rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply]
      have hterm : ∀ y : V,
          ((⊤ : SimpleGraph V).resistorNetwork 1).conductance x y * (φ x - φ y) = φ x - φ y :=
        fun y ↦ by
          by_cases hxy : x = y
          · subst hxy; simp
          · rw [SimpleGraph.resistorNetwork_conductance_of_adj one_pos (by simp [hxy])]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hsum_φ, sub_zero]; rfl
    refine ⟨by rw [hnet u]; simp only [φ, ↓reduceIte]; field_simp [hn0],
      by rw [hnet v]; simp only [φ, huv.symm, ↓reduceIte]; field_simp [hn0],
      fun x hxu hxv ↦ by rw [hnet x]; simp [φ, hxu, hxv]⟩
  rw [ElectricalNetwork.ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ]
  simp only [φ, ↓reduceIte, huv.symm]; ring

/-- Resistance distance on `K_n`: `0` on the diagonal and `2 / n` off the diagonal. -/
theorem resDist_top (u v : V) :
    resDist (⊤ : SimpleGraph V) u v = if u = v then 0 else 2 / (Fintype.card V : ℝ) := by
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, resDist_top_of_ne huv]

/-- Vertex resistance transmission on `K_n` equals `2 - 2 / n`. -/
theorem resTransmission_top (u : V) :
    resTransmission (⊤ : SimpleGraph V) u = 2 - 2 / (Fintype.card V : ℝ) := by
  have : Nonempty V := ⟨u⟩
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [resTransmission_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), resDist_self, zero_add,
    Finset.sum_congr rfl fun v hv ↦ resDist_top_of_ne (Finset.ne_of_mem_erase hv),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  field_simp [hn0]

/-- `K_n` is `(2 - 2 / n)`-resistance transmission regular. -/
theorem isResTransmissionRegular_top :
    IsResTransmissionRegular (⊤ : SimpleGraph V) (2 - 2 / (Fintype.card V : ℝ)) :=
  resTransmission_top

/-- Resistance distance matrix of `K_n`: `R(K_n) = (2 / n) • J - (2 / n) • 1`. -/
theorem resMatrix_top :
    resMatrix (⊤ : SimpleGraph V) =
      (2 / (Fintype.card V : ℝ)) • ElectricalNetwork.allOnesMatrix V -
        (2 / (Fintype.card V : ℝ)) • (1 : Matrix V V ℝ) := by
  ext i j; by_cases hij : i = j
  · subst hij; simp
  · simp [resDist_top_of_ne hij, hij]

/-- Resistance Laplacian matrix of `K_n`: `R^L(K_n) = -(2 / n) • J + 2 • 1`. -/
theorem resLapMatrix_top :
    resLapMatrix (⊤ : SimpleGraph V) =
      (-(2 / (Fintype.card V : ℝ))) • ElectricalNetwork.allOnesMatrix V +
        (2 : ℝ) • (1 : Matrix V V ℝ) := by
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [resLapMatrix_apply_self, resTransmission_top, Matrix.add_apply, Matrix.smul_apply,
      ElectricalNetwork.allOnesMatrix_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
  · simp [resDist_top_of_ne hij, hij]

/-- Characteristic polynomial roots of `R^L(K_n)`: `0` with multiplicity `1` and `2` with
multiplicity `n - 1`. -/
theorem roots_charpoly_resLapMatrix_top [Nonempty V] :
    (resLapMatrix (⊤ : SimpleGraph V)).charpoly.roots =
      (0 : ℝ) ::ₘ Multiset.replicate (Fintype.card V - 1) 2 := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [resLapMatrix_top, add_comm,
    roots_charpoly_smul_one_add_smul_allOnes 2 (-(2 / (Fintype.card V : ℝ)))]
  have h0 : 2 + (Fintype.card V : ℝ) * -(2 / (Fintype.card V : ℝ)) = 0 := by
    field_simp [hn0]; ring
  rw [h0]

/-- Descending eigenvalues `eigenvalues₀` of `R^L(K_n)`: `n - 1` copies of `2` followed by `0`. -/
theorem eigenvalues₀_resLapMatrix_top [Nonempty V] :
    (∀ k : Fin (Fintype.card V), k.val + 1 < Fintype.card V →
        (isHermitian_resLapMatrix (⊤ : SimpleGraph V)).eigenvalues₀ k = 2) ∧
      (isHermitian_resLapMatrix (⊤ : SimpleGraph V)).eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = 0 := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb : -(2 / (Fintype.card V : ℝ)) ≤ 0 := neg_nonpos.mpr (by positivity)
  let hM : ((2 : ℝ) • (1 : Matrix V V ℝ) +
      (-(2 / (Fintype.card V : ℝ))) • ElectricalNetwork.allOnesMatrix V).IsHermitian :=
    (Matrix.IsHermitian.smul_one_real 2).add
      (ElectricalNetwork.isHermitian_allOnesMatrix.smul_real _)
  have hspec := eigenvalues₀_smul_one_add_smul_allOnes_of_nonpos (V := V) 2 hb
  rw [eigenvalues₀_congr (by rw [resLapMatrix_top, add_comm]) _ hM]
  exact ⟨hspec.1, by rw [hspec.2]; field_simp [hn0]; ring⟩

/-- Difference vectors `e_i - e_j` are `2`-eigenvectors of `R^L(K_n)`. -/
theorem resLapMatrix_top_mulVec_single_sub (i j : V) :
    resLapMatrix (⊤ : SimpleGraph V) *ᵥ (Pi.single i (1 : ℝ) - Pi.single j 1) =
      (2 : ℝ) • (Pi.single i (1 : ℝ) - Pi.single j 1) := by
  by_cases hij : i = j
  · subst hij; simp
  · ext w; rw [mulVec_single_sub_single, resLapMatrix_top]
    by_cases hwi : w = i
    · subst hwi; simp [hij]
    · by_cases hwj : w = j
      · subst hwj; simp [Ne.symm hij]
      · simp [hwi, hwj]

/-- For `i ≠ j`, `e_i - e_j` is a `2`-eigenvector of `R^L(K_n)`. -/
theorem hasEigenvector_resLapMatrix_top_single_sub {i j : V} (hij : i ≠ j) :
    Module.End.HasEigenvector (resLapMatrix (⊤ : SimpleGraph V)).mulVecLin 2
      (Pi.single i (1 : ℝ) - Pi.single j 1) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  exact ⟨resLapMatrix_top_mulVec_single_sub i j, single_sub_single_ne_zero hij⟩

/-- Resistance signless Laplacian matrix of `K_n`: `R^Q(K_n) = (2 / n) • J + (2 - 4 / n) • 1`. -/
theorem resSignlessLapMatrix_top :
    resSignlessLapMatrix (⊤ : SimpleGraph V) =
      (2 / (Fintype.card V : ℝ)) • ElectricalNetwork.allOnesMatrix V +
        (2 - 4 / (Fintype.card V : ℝ)) • (1 : Matrix V V ℝ) := by
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [resSignlessLapMatrix_apply_self, resTransmission_top, Matrix.add_apply,
      Matrix.smul_apply, ElectricalNetwork.allOnesMatrix_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]; ring
  · simp [resDist_top_of_ne hij, hij]

/-- Characteristic polynomial roots of `R^Q(K_n)`: `4 - 4 / n` with multiplicity `1` and
`2 - 4 / n` with multiplicity `n - 1`. -/
theorem roots_charpoly_resSignlessLapMatrix_top [Nonempty V] :
    (resSignlessLapMatrix (⊤ : SimpleGraph V)).charpoly.roots =
      (4 - 4 / (Fintype.card V : ℝ)) ::ₘ
        Multiset.replicate (Fintype.card V - 1) (2 - 4 / (Fintype.card V : ℝ)) := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [resSignlessLapMatrix_top, add_comm,
    roots_charpoly_smul_one_add_smul_allOnes (2 - 4 / (Fintype.card V : ℝ))
      (2 / (Fintype.card V : ℝ))]
  have h0 : 2 - 4 / (Fintype.card V : ℝ) + (Fintype.card V : ℝ) * (2 / (Fintype.card V : ℝ)) =
      4 - 4 / (Fintype.card V : ℝ) := by
    field_simp [hn0]; ring
  rw [h0]

/-- Descending eigenvalues `eigenvalues₀` of `R^Q(K_n)`: `4 - 4 / n` followed by `n - 1` copies of
`2 - 4 / n`. -/
theorem eigenvalues₀_resSignlessLapMatrix_top [Nonempty V] :
    (isHermitian_resSignlessLapMatrix (⊤ : SimpleGraph V)).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
        4 - 4 / (Fintype.card V : ℝ) ∧
      ∀ k : Fin (Fintype.card V), 0 < k.val →
        (isHermitian_resSignlessLapMatrix (⊤ : SimpleGraph V)).eigenvalues₀ k =
          2 - 4 / (Fintype.card V : ℝ) := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb : 0 ≤ 2 / (Fintype.card V : ℝ) := by positivity
  let hM : ((2 - 4 / (Fintype.card V : ℝ)) • (1 : Matrix V V ℝ) +
      (2 / (Fintype.card V : ℝ)) • ElectricalNetwork.allOnesMatrix V).IsHermitian :=
    (Matrix.IsHermitian.smul_one_real _).add
      (ElectricalNetwork.isHermitian_allOnesMatrix.smul_real _)
  have hspec :=
    eigenvalues₀_smul_one_add_smul_allOnes_of_nonneg (V := V) (2 - 4 / (Fintype.card V : ℝ)) hb
  rw [eigenvalues₀_congr (by rw [resSignlessLapMatrix_top, add_comm]) _ hM]
  exact ⟨by rw [hspec.1]; field_simp [hn0]; ring, hspec.2⟩

/-- The all-ones vector `1` is a `(4 - 4 / n)`-eigenvector of `R^Q(K_n)`. -/
theorem resSignlessLapMatrix_top_mulVec_one [Nonempty V] :
    resSignlessLapMatrix (⊤ : SimpleGraph V) *ᵥ (1 : V → ℝ) =
      (4 - 4 / (Fintype.card V : ℝ)) • (1 : V → ℝ) := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i
  rw [resSignlessLapMatrix_top, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ElectricalNetwork.allOnesMatrix_mulVec]
  simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Pi.smul_apply, smul_eq_mul]
  field_simp [hn0]; ring

/-- Difference vectors `e_i - e_j` are `(2 - 4 / n)`-eigenvectors of `R^Q(K_n)`. -/
theorem resSignlessLapMatrix_top_mulVec_single_sub (i j : V) :
    resSignlessLapMatrix (⊤ : SimpleGraph V) *ᵥ (Pi.single i (1 : ℝ) - Pi.single j 1) =
      (2 - 4 / (Fintype.card V : ℝ)) • (Pi.single i (1 : ℝ) - Pi.single j 1) := by
  by_cases hij : i = j
  · subst hij; simp
  · ext w; rw [mulVec_single_sub_single, resSignlessLapMatrix_top]
    by_cases hwi : w = i
    · subst hwi; simp [hij]
    · by_cases hwj : w = j
      · subst hwj; simp [Ne.symm hij]
      · simp [hwi, hwj]

end CompleteGraph

section CompleteBipartiteGraph

/-- Every complete bipartite graph with nonempty parts is connected. -/
theorem connected_completeBipartite {P Q : Type*} [Nonempty P] [Nonempty Q] :
    (completeBipartiteGraph P Q).Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  obtain ⟨a₀⟩ := ‹Nonempty P›; obtain ⟨b₀⟩ := ‹Nonempty Q›
  rcases u with a | b <;> rcases v with a' | b'
  · exact (SimpleGraph.Adj.reachable (by simp : (completeBipartiteGraph P Q).Adj (.inl a)
      (.inr b₀))).trans (SimpleGraph.Adj.reachable (by simp))
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact SimpleGraph.Adj.reachable (by simp)
  · exact (SimpleGraph.Adj.reachable (by simp : (completeBipartiteGraph P Q).Adj (.inr b)
      (.inl a₀))).trans (SimpleGraph.Adj.reachable (by simp))

private lemma netCurrent_completeBipartite_inl {P Q : Type*} [Fintype P] [Fintype Q]
    (φ : P ⊕ Q → ℝ) (a₀ : P) :
    ((completeBipartiteGraph P Q).resistorNetwork 1).netCurrent φ (.inl a₀) =
      ∑ b : Q, (φ (.inl a₀) - φ (.inr b)) := by
  rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type,
    Finset.sum_eq_zero fun a _ ↦ by
      rw [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 (by simp), zero_mul], zero_add]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [SimpleGraph.resistorNetwork_conductance_of_adj one_pos (by simp), inv_one, one_mul]

private lemma netCurrent_completeBipartite_inr {P Q : Type*} [Fintype P] [Fintype Q]
    (φ : P ⊕ Q → ℝ) (b₀ : Q) :
    ((completeBipartiteGraph P Q).resistorNetwork 1).netCurrent φ (.inr b₀) =
      ∑ a : P, (φ (.inr b₀) - φ (.inl a)) := by
  rw [ElectricalNetwork.ResistorNetwork.netCurrent_apply, Fintype.sum_sum_type]
  have hright : ∑ b : Q, ((completeBipartiteGraph P Q).resistorNetwork 1).conductance (.inr b₀)
      (.inr b) * (φ (.inr b₀) - φ (.inr b)) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by
      rw [SimpleGraph.resistorNetwork_conductance_of_not_adj 1 (by simp), zero_mul]
  rw [hright, add_zero]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [SimpleGraph.resistorNetwork_conductance_of_adj one_pos (by simp), inv_one, one_mul]

/-- Canonical equivalence reindexing `P ⊕ Q` onto the two-block sigma type
`Σ i : Fin 2, Fin (![card P, card Q] i)` for `Matrix.shiftedBlockEquitableMatrix`. -/
@[expose] noncomputable def bipartiteBlockEquiv (P Q : Type*) [Fintype P] [Fintype Q] :
    P ⊕ Q ≃ Σ i : Fin 2, Fin (![Fintype.card P, Fintype.card Q] i) where
  toFun | .inl a => ⟨0, Fintype.equivFin P a⟩ | .inr b => ⟨1, Fintype.equivFin Q b⟩
  invFun
    | ⟨⟨0, _⟩, k⟩ => .inl ((Fintype.equivFin P).symm k)
    | ⟨⟨1, _⟩, k⟩ => .inr ((Fintype.equivFin Q).symm k)
    | ⟨⟨n + 2, hn⟩, _⟩ => absurd hn (by omega)
  left_inv | .inl _ => by simp | .inr _ => by simp
  right_inv
    | ⟨⟨0, _⟩, k⟩ => Sigma.ext rfl (heq_of_eq ((Fintype.equivFin P).apply_symm_apply k))
    | ⟨⟨1, _⟩, k⟩ => Sigma.ext rfl (heq_of_eq ((Fintype.equivFin Q).apply_symm_apply k))
    | ⟨⟨n + 2, hn⟩, _⟩ => absurd hn (by omega)

theorem bipartiteBlockEquiv_def (P Q : Type*) [Fintype P] [Fintype Q] :
    bipartiteBlockEquiv P Q =
      { toFun := fun | .inl a => ⟨0, Fintype.equivFin P a⟩ | .inr b => ⟨1, Fintype.equivFin Q b⟩
        invFun := fun
          | ⟨⟨0, _⟩, k⟩ => .inl ((Fintype.equivFin P).symm k)
          | ⟨⟨1, _⟩, k⟩ => .inr ((Fintype.equivFin Q).symm k)
          | ⟨⟨n + 2, hn⟩, _⟩ => absurd hn (by omega)
        left_inv := fun | .inl _ => by simp | .inr _ => by simp
        right_inv := fun
          | ⟨⟨0, _⟩, k⟩ => Sigma.ext rfl (heq_of_eq ((Fintype.equivFin P).apply_symm_apply k))
          | ⟨⟨1, _⟩, k⟩ => Sigma.ext rfl (heq_of_eq ((Fintype.equivFin Q).apply_symm_apply k))
          | ⟨⟨n + 2, hn⟩, _⟩ => absurd hn (by omega) } := rfl

variable {P Q : Type*} [Fintype P] [Fintype Q]

@[simp]
theorem bipartiteBlockEquiv_apply_inl (a : P) :
    bipartiteBlockEquiv P Q (.inl a) = ⟨0, Fintype.equivFin P a⟩ := rfl

@[simp]
theorem bipartiteBlockEquiv_apply_inr (b : Q) :
    bipartiteBlockEquiv P Q (.inr b) = ⟨1, Fintype.equivFin Q b⟩ := rfl

@[simp]
theorem bipartiteBlockEquiv_symm_zero (k : Fin (![Fintype.card P, Fintype.card Q] 0)) :
    (bipartiteBlockEquiv P Q).symm ⟨0, k⟩ = .inl ((Fintype.equivFin P).symm k) := rfl

@[simp]
theorem bipartiteBlockEquiv_symm_one (k : Fin (![Fintype.card P, Fintype.card Q] 1)) :
    (bipartiteBlockEquiv P Q).symm ⟨1, k⟩ = .inr ((Fintype.equivFin Q).symm k) := rfl

variable [DecidableEq P] [DecidableEq Q]

/-- Resistance distance between distinct vertices in the left part `P` of `K_{p,q}` equals
`2 / q`. -/
theorem resDist_completeBipartite_inl_inl_of_ne [Nonempty P] [Nonempty Q] {a₁ a₂ : P}
    (ha : a₁ ≠ a₂) :
    resDist (completeBipartiteGraph P Q) (.inl a₁) (.inl a₂) = 2 / (Fintype.card Q : ℝ) := by
  rw [resDist_eq_effectiveResistance connected_completeBipartite,
    SimpleGraph.effectiveResistance_def]
  set q : ℝ := (Fintype.card Q : ℝ)
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let φ : P ⊕ Q → ℝ :=
    Sum.elim (fun a ↦ if a = a₁ then 1 / q else if a = a₂ then -1 / q else 0) (fun _ ↦ 0)
  have hsumP : ∑ a : P, φ (.inl a) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ha.symm, Finset.mem_univ a₂⟩),
      Finset.sum_eq_zero fun a ha' ↦ by
        simp [φ, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha'),
          Finset.ne_of_mem_erase ha']]
    simp only [φ, Sum.elim_inl, ↓reduceIte, ha.symm]; ring
  have hφ : ((completeBipartiteGraph P Q).resistorNetwork 1).IsUnitPotential
      (.inl a₁) (.inl a₂) φ := by
    rw [ElectricalNetwork.ResistorNetwork.isUnitPotential_iff_of_ne _ (by simp [ha])]
    refine ⟨?_, ?_, fun x hx1 hx2 ↦ ?_⟩
    · rw [netCurrent_completeBipartite_inl]
      simp only [φ, Sum.elim_inl, Sum.elim_inr, ↓reduceIte, sub_zero, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      change q * (1 / q) = 1; field_simp [hq0]
    · rw [netCurrent_completeBipartite_inl]
      simp only [φ, Sum.elim_inl, Sum.elim_inr, ha.symm, ↓reduceIte, sub_zero, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      change q * (-1 / q) = -1; field_simp [hq0]
    · rcases x with a | b
      · rw [netCurrent_completeBipartite_inl]
        simp [φ, show a ≠ a₁ from fun h ↦ hx1 (by rw [h]),
          show a ≠ a₂ from fun h ↦ hx2 (by rw [h])]
      · rw [netCurrent_completeBipartite_inr]
        simp_rw [show ∀ a : P, φ (.inr b) - φ (.inl a) = -φ (.inl a) from fun _ ↦ zero_sub _]
        rw [Finset.sum_neg_distrib, hsumP, neg_zero]
  rw [ElectricalNetwork.ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ]
  simp only [φ, Sum.elim_inl, ↓reduceIte, ha.symm]; ring

/-- Resistance distance between distinct vertices in the right part `Q` of `K_{p,q}` equals
`2 / p`. -/
theorem resDist_completeBipartite_inr_inr_of_ne [Nonempty P] [Nonempty Q] {b₁ b₂ : Q}
    (hb : b₁ ≠ b₂) :
    resDist (completeBipartiteGraph P Q) (.inr b₁) (.inr b₂) = 2 / (Fintype.card P : ℝ) := by
  rw [resDist_eq_effectiveResistance connected_completeBipartite,
    SimpleGraph.effectiveResistance_def]
  set p : ℝ := (Fintype.card P : ℝ)
  have hp0 : p ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let φ : P ⊕ Q → ℝ :=
    Sum.elim (fun _ ↦ 0) (fun b ↦ if b = b₁ then 1 / p else if b = b₂ then -1 / p else 0)
  have hsumQ : ∑ b : Q, φ (.inr b) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hb.symm, Finset.mem_univ b₂⟩),
      Finset.sum_eq_zero fun b hb' ↦ by
        simp [φ, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb'),
          Finset.ne_of_mem_erase hb']]
    simp only [φ, Sum.elim_inr, ↓reduceIte, hb.symm]; ring
  have hφ : ((completeBipartiteGraph P Q).resistorNetwork 1).IsUnitPotential
      (.inr b₁) (.inr b₂) φ := by
    rw [ElectricalNetwork.ResistorNetwork.isUnitPotential_iff_of_ne _ (by simp [hb])]
    refine ⟨?_, ?_, fun x hx1 hx2 ↦ ?_⟩
    · rw [netCurrent_completeBipartite_inr]
      simp only [φ, Sum.elim_inr, Sum.elim_inl, ↓reduceIte, sub_zero, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      change p * (1 / p) = 1; field_simp [hp0]
    · rw [netCurrent_completeBipartite_inr]
      simp only [φ, Sum.elim_inr, Sum.elim_inl, hb.symm, ↓reduceIte, sub_zero, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      change p * (-1 / p) = -1; field_simp [hp0]
    · rcases x with a | b
      · rw [netCurrent_completeBipartite_inl]
        simp_rw [show ∀ b : Q, φ (.inl a) - φ (.inr b) = -φ (.inr b) from fun _ ↦ zero_sub _]
        rw [Finset.sum_neg_distrib, hsumQ, neg_zero]
      · rw [netCurrent_completeBipartite_inr]
        simp [φ, show b ≠ b₁ from fun h ↦ hx1 (by rw [h]),
          show b ≠ b₂ from fun h ↦ hx2 (by rw [h])]
  rw [ElectricalNetwork.ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ]
  simp only [φ, Sum.elim_inr, ↓reduceIte, hb.symm]; ring

/-- Resistance distance across the bipartition of `K_{p,q}` equals `(p + q - 1) / (p * q)`. -/
theorem resDist_completeBipartite_inl_inr [Nonempty P] [Nonempty Q] (a : P) (b : Q) :
    resDist (completeBipartiteGraph P Q) (.inl a) (.inr b) =
      ((Fintype.card P : ℝ) + (Fintype.card Q : ℝ) - 1) /
        ((Fintype.card P : ℝ) * (Fintype.card Q : ℝ)) := by
  rw [resDist_eq_effectiveResistance connected_completeBipartite,
    SimpleGraph.effectiveResistance_def]
  set p : ℝ := (Fintype.card P : ℝ); set q : ℝ := (Fintype.card Q : ℝ)
  have hp0 : p ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let φ : P ⊕ Q → ℝ :=
    Sum.elim (fun x ↦ if x = a then (p - 1) / (p * q) else -1 / (p * q))
      (fun y ↦ if y = b then -1 / p else 0)
  have ha' : φ (.inl a) = (p - 1) / (p * q) := by simp [φ]
  have hb' : φ (.inr b) = -1 / p := by simp [φ]
  have hsumP : ∑ x : P, φ (.inl x) = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      Finset.sum_congr rfl fun x hx ↦ (by simp [φ, Finset.ne_of_mem_erase hx] :
        φ (.inl x) = -1 / (p * q)),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one, ha']
    change (p - 1) / (p * q) + (p - 1) * (-1 / (p * q)) = 0; ring
  have hsumQ : ∑ y : Q, φ (.inr y) = -1 / p := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
      Finset.sum_eq_zero fun y hy ↦ by simp [φ, Finset.ne_of_mem_erase hy], add_zero, hb']
  have hφ : ((completeBipartiteGraph P Q).resistorNetwork 1).IsUnitPotential
      (.inl a) (.inr b) φ := by
    rw [ElectricalNetwork.ResistorNetwork.isUnitPotential_iff_of_ne _ (by simp)]
    refine ⟨?_, ?_, fun z hza hzb ↦ ?_⟩
    · rw [netCurrent_completeBipartite_inl]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsumQ,
        ha']
      change q * ((p - 1) / (p * q)) - (-1 / p) = 1; field_simp [hp0, hq0]; ring
    · rw [netCurrent_completeBipartite_inr]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsumP,
        sub_zero, hb']
      change p * (-1 / p) = -1; field_simp [hp0]
    · rcases z with x | y
      · rw [netCurrent_completeBipartite_inl]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hsumQ]
        have hx' : φ (.inl x) = -1 / (p * q) := by
          simp [φ, show x ≠ a from fun h ↦ hza (by rw [h])]
        rw [hx']; change q * (-1 / (p * q)) - (-1 / p) = 0; field_simp [hp0, hq0]; ring
      · rw [netCurrent_completeBipartite_inr]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          hsumP, sub_zero]
        have hy' : φ (.inr y) = 0 := by simp [φ, show y ≠ b from fun h ↦ hzb (by rw [h])]
        rw [hy', mul_zero]
  rw [ElectricalNetwork.ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ, ha', hb']
  field_simp [hp0, hq0]; ring

/-- Symmetric resistance distance across the bipartition of `K_{p,q}` from `Q` to `P`. -/
theorem resDist_completeBipartite_inr_inl [Nonempty P] [Nonempty Q] (b : Q) (a : P) :
    resDist (completeBipartiteGraph P Q) (.inr b) (.inl a) =
      ((Fintype.card P : ℝ) + (Fintype.card Q : ℝ) - 1) /
        ((Fintype.card P : ℝ) * (Fintype.card Q : ℝ)) := by
  rw [resDist_symm, resDist_completeBipartite_inl_inr]

/-- Resistance distance matrix `R(K_{p,q})` in `fromBlocks` form. -/
theorem resMatrix_completeBipartite_eq_fromBlocks [Nonempty P] [Nonempty Q] :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    resMatrix (completeBipartiteGraph P Q) =
      Matrix.fromBlocks
        (-(2 / q) • (1 : Matrix P P ℝ) + (2 / q) • ElectricalNetwork.allOnesMatrix P)
        (((p + q - 1) / (p * q)) • Matrix.of fun (_ : P) (_ : Q) ↦ (1 : ℝ))
        (((p + q - 1) / (p * q)) • Matrix.of fun (_ : Q) (_ : P) ↦ (1 : ℝ))
        (-(2 / p) • (1 : Matrix Q Q ℝ) + (2 / p) • ElectricalNetwork.allOnesMatrix Q) := by
  ext u v; rcases u with a | b <;> rcases v with a' | b'
  · by_cases ha : a = a'
    · subst ha; simp
    · simp [resDist_completeBipartite_inl_inl_of_ne ha, ha]
  · simp [resDist_completeBipartite_inl_inr a b']
  · simp [resDist_completeBipartite_inr_inl b a']
  · by_cases hb : b = b'
    · subst hb; simp
    · simp [resDist_completeBipartite_inr_inr_of_ne hb, hb]

/-- Resistance transmission of a vertex `.inl a` in `K_{p,q}`. -/
theorem resTransmission_completeBipartite_inl [Nonempty P] [Nonempty Q] (a : P) :
    resTransmission (completeBipartiteGraph P Q) (.inl a) =
      2 * ((Fintype.card P : ℝ) - 1) / (Fintype.card Q : ℝ) +
        ((Fintype.card P : ℝ) + (Fintype.card Q : ℝ) - 1) / (Fintype.card P : ℝ) := by
  set p : ℝ := (Fintype.card P : ℝ); set q : ℝ := (Fintype.card Q : ℝ)
  have hp0 : p ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [resTransmission_def, Fintype.sum_sum_type,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a), resDist_self, zero_add,
    Finset.sum_congr rfl fun x hx ↦
      resDist_completeBipartite_inl_inl_of_ne (Finset.ne_of_mem_erase hx),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  simp_rw [resDist_completeBipartite_inr_inl _ a, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  change (p - 1) * (2 / q) + q * ((p + q - 1) / (p * q)) = _
  field_simp [hp0, hq0]

/-- Resistance transmission of a vertex `.inr b` in `K_{p,q}`. -/
theorem resTransmission_completeBipartite_inr [Nonempty P] [Nonempty Q] (b : Q) :
    resTransmission (completeBipartiteGraph P Q) (.inr b) =
      2 * ((Fintype.card Q : ℝ) - 1) / (Fintype.card P : ℝ) +
        ((Fintype.card P : ℝ) + (Fintype.card Q : ℝ) - 1) / (Fintype.card Q : ℝ) := by
  set p : ℝ := (Fintype.card P : ℝ); set q : ℝ := (Fintype.card Q : ℝ)
  have hp0 : p ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [resTransmission_def, Fintype.sum_sum_type]
  simp_rw [resDist_completeBipartite_inl_inr _ b, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), resDist_self, zero_add,
    Finset.sum_congr rfl fun y hy ↦
      resDist_completeBipartite_inr_inr_of_ne (Finset.ne_of_mem_erase hy),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  change p * ((p + q - 1) / (p * q)) + (q - 1) * (2 / p) = _
  field_simp [hp0, hq0]; ring

/-- Resistance Laplacian `R^L(K_{p,q})` in `fromBlocks` form. -/
theorem resLapMatrix_completeBipartite_eq_fromBlocks [Nonempty P] [Nonempty Q] :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    resLapMatrix (completeBipartiteGraph P Q) =
      Matrix.fromBlocks
        ((2 * p / q + (p + q - 1) / p) • (1 : Matrix P P ℝ) -
          (2 / q) • ElectricalNetwork.allOnesMatrix P)
        (-((p + q - 1) / (p * q)) • Matrix.of fun (_ : P) (_ : Q) ↦ (1 : ℝ))
        (-((p + q - 1) / (p * q)) • Matrix.of fun (_ : Q) (_ : P) ↦ (1 : ℝ))
        ((2 * q / p + (p + q - 1) / q) • (1 : Matrix Q Q ℝ) -
          (2 / p) • ElectricalNetwork.allOnesMatrix Q) := by
  ext u v; rcases u with a | b <;> rcases v with a' | b'
  · by_cases ha : a = a'
    · subst ha
      simp only [resLapMatrix_apply_self, resTransmission_completeBipartite_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        ElectricalNetwork.allOnesMatrix_apply, smul_eq_mul, mul_one]; ring
    · simp [ha, resDist_completeBipartite_inl_inl_of_ne ha]
  · simp [resDist_completeBipartite_inl_inr a b']
  · simp [resDist_completeBipartite_inr_inl b a']
  · by_cases hb : b = b'
    · subst hb
      simp only [resLapMatrix_apply_self, resTransmission_completeBipartite_inr,
        Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        ElectricalNetwork.allOnesMatrix_apply, smul_eq_mul, mul_one]; ring
    · simp [hb, resDist_completeBipartite_inr_inr_of_ne hb]

private lemma fin_two_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · left; rfl
  · right; rfl
  · omega

/-- Shifted block-equitable representation of `R^L(K_{p,q})`. -/
theorem resLapMatrix_completeBipartite_eq_shiftedBlock [Nonempty P] [Nonempty Q] :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    (resLapMatrix (completeBipartiteGraph P Q)).reindex (bipartiteBlockEquiv P Q)
        (bipartiteBlockEquiv P Q) =
      Matrix.shiftedBlockEquitableMatrix ![Fintype.card P, Fintype.card Q]
        ![2 * (p - 1) / q + (p + q - 1) / p, 2 * (q - 1) / p + (p + q - 1) / q]
        ![-(2 / q), -(2 / p)]
        !![0, -((p + q - 1) / (p * q)); -((p + q - 1) / (p * q)), 0] := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.shiftedBlockEquitableMatrix_apply]
  rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one j with rfl | rfl
  · by_cases hkl : k = l
    · subst hkl; simp [resTransmission_completeBipartite_inl]
    · have hne : (⟨(0 : Fin 2), k⟩ : Σ r : Fin 2, Fin (![Fintype.card P, Fintype.card Q] r)) ≠
          ⟨0, l⟩ := fun h ↦ hkl (eq_of_heq (Sigma.mk.inj h).2)
      have hne' : (Fintype.equivFin P).symm k ≠ (Fintype.equivFin P).symm l := fun h ↦
        hkl ((Fintype.equivFin P).symm.injective h)
      simp [hne, hne', resDist_completeBipartite_inl_inl_of_ne hne']
  · simp [resDist_completeBipartite_inl_inr]
  · simp [resDist_completeBipartite_inr_inl]
  · by_cases hkl : k = l
    · subst hkl; simp [resTransmission_completeBipartite_inr]
    · have hne : (⟨(1 : Fin 2), k⟩ : Σ r : Fin 2, Fin (![Fintype.card P, Fintype.card Q] r)) ≠
          ⟨1, l⟩ := fun h ↦ hkl (eq_of_heq (Sigma.mk.inj h).2)
      have hne' : (Fintype.equivFin Q).symm k ≠ (Fintype.equivFin Q).symm l := fun h ↦
        hkl ((Fintype.equivFin Q).symm.injective h)
      simp [hne, hne', resDist_completeBipartite_inr_inr_of_ne hne']

private lemma charpoly_fin_two_eq_mul {M : Matrix (Fin 2) (Fin 2) ℝ} {μ₁ μ₂ : ℝ}
    (htr : M.trace = μ₁ + μ₂) (hdet : M.det = μ₁ * μ₂) :
    M.charpoly = (Polynomial.X - Polynomial.C μ₁) * (Polynomial.X - Polynomial.C μ₂) := by
  rw [Matrix.charpoly_fin_two, htr, hdet]; simp only [map_add, map_mul]; ring

/-- Characteristic polynomial roots of `R^L(K_{p,q})`: `0`, `((p + q)^2 - p - q) / (p * q)` (each
with multiplicity `1`), `2p / q + (p + q - 1) / p` (multiplicity `p - 1`), and
`2q / p + (p + q - 1) / q` (multiplicity `q - 1`). -/
theorem roots_charpoly_resLapMatrix_completeBipartite [Nonempty P] [Nonempty Q] :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    (resLapMatrix (completeBipartiteGraph P Q)).charpoly.roots =
      (0 : ℝ) ::ₘ ((p + q) ^ 2 - p - q) / (p * q) ::ₘ
        (Multiset.replicate (Fintype.card P - 1) (2 * p / q + (p + q - 1) / p) +
          Multiset.replicate (Fintype.card Q - 1) (2 * q / p + (p + q - 1) / q)) := by
  intro p q
  have hp0 : p ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let p_vec : Fin 2 → ℕ := ![Fintype.card P, Fintype.card Q]
  let d : Fin 2 → ℝ := ![2 * (p - 1) / q + (p + q - 1) / p, 2 * (q - 1) / p + (p + q - 1) / q]
  let c : Fin 2 → ℝ := ![-(2 / q), -(2 / p)]
  let b : Matrix (Fin 2) (Fin 2) ℝ := !![0, -((p + q - 1) / (p * q)); -((p + q - 1) / (p * q)), 0]
  have hp_ge : ∀ i : Fin 2, 1 ≤ p_vec i := fun i ↦ by
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;> exact Fintype.card_pos
  have hchar : (resLapMatrix (completeBipartiteGraph P Q)).charpoly =
      (Matrix.shiftedBlockEquitableMatrix p_vec d c b).charpoly := by
    rw [← resLapMatrix_completeBipartite_eq_shiftedBlock, Matrix.charpoly_reindex]
  rw [hchar, Matrix.roots_charpoly_shiftedBlockEquitableMatrix p_vec hp_ge d c b]
  let Qmat := Matrix.shiftedBlockEquitableQuotient p_vec d c b
  have hQ00 : Qmat 0 0 = (p + q - 1) / p := by
    simp only [Qmat, Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte, p_vec, d, c,
      Matrix.cons_val_zero, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    change 2 * (p - 1) / q + (p + q - 1) / p + (p - 1) * -(2 / q) = _; ring
  have hQ11 : Qmat 1 1 = (p + q - 1) / q := by
    simp only [Qmat, Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte, p_vec, d, c,
      Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    change 2 * (q - 1) / p + (p + q - 1) / q + (q - 1) * -(2 / p) = _; ring
  have hQ01 : Qmat 0 1 = -((p + q - 1) / p) := by
    simp only [Qmat, Matrix.shiftedBlockEquitableQuotient_apply, show (0 : Fin 2) ≠ 1 by decide,
      ↓reduceIte, p_vec, b, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.of_apply]
    change q * -((p + q - 1) / (p * q)) = _; field_simp [hp0, hq0]
  have hQ10 : Qmat 1 0 = -((p + q - 1) / q) := by
    simp only [Qmat, Matrix.shiftedBlockEquitableQuotient_apply, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, p_vec, b, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.of_apply]
    change p * -((p + q - 1) / (p * q)) = _; field_simp [hp0, hq0]
  have htr : Qmat.trace = 0 + ((p + q) ^ 2 - p - q) / (p * q) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, hQ00, hQ11]
    field_simp [hp0, hq0]; ring
  have hdet : Qmat.det = 0 * (((p + q) ^ 2 - p - q) / (p * q)) := by
    rw [Matrix.det_fin_two, hQ00, hQ11, hQ01, hQ10]; ring
  have hQroots : Qmat.charpoly.roots = {0, ((p + q) ^ 2 - p - q) / (p * q)} := by
    rw [charpoly_fin_two_eq_mul htr hdet, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  change Qmat.charpoly.roots + ∑ i : Fin 2, Multiset.replicate (p_vec i - 1) (d i - c i) = _
  rw [hQroots, Fin.sum_univ_two]
  have hd0 : d 0 - c 0 = 2 * p / q + (p + q - 1) / p := by
    simp only [d, c, Matrix.cons_val_zero]; field_simp [hp0, hq0]; ring
  have hd1 : d 1 - c 1 = 2 * q / p + (p + q - 1) / q := by
    simp only [d, c, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hp0, hq0]; ring
  simp only [p_vec, Matrix.cons_val_zero, Matrix.cons_val_one, hd0, hd1]
  rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

/-- The block-alternating vector `(q, ..., q, -p, ..., -p)` is a
`((p + q)^2 - p - q) / (p * q)`-eigenvector of `R^L(K_{p,q})`. -/
theorem resLapMatrix_completeBipartite_mulVec_quotVec [Nonempty P] [Nonempty Q] :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    let v : P ⊕ Q → ℝ := Sum.elim (fun _ ↦ q) (fun _ ↦ -p)
    resLapMatrix (completeBipartiteGraph P Q) *ᵥ v = (((p + q) ^ 2 - p - q) / (p * q)) • v := by
  intro p q v
  have hp0 : p ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext u; rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rcases u with a | b
  · have hP : ∑ x : P, resLapMatrix (completeBipartiteGraph P Q) (.inl a) (.inl x) * v (.inl x) =
        (p + q - 1) / p * q := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), resLapMatrix_apply_self,
        resTransmission_completeBipartite_inl,
        Finset.sum_congr rfl fun x hx ↦ (by
          rw [resLapMatrix_apply_of_ne _ (by simp [(Finset.mem_erase.mp hx).1.symm]),
            resDist_completeBipartite_inl_inl_of_ne (Finset.ne_of_mem_erase hx).symm]; rfl :
          _ = -(2 / q) * q),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      change _ * q + _ = _; field_simp [hp0, hq0]; ring
    have hQ : ∑ y : Q, resLapMatrix (completeBipartiteGraph P Q) (.inl a) (.inr y) * v (.inr y) =
        (p + q - 1) / p * p := by
      rw [Finset.sum_congr rfl fun y _ ↦ (by
          rw [resLapMatrix_apply_of_ne _ (by simp), resDist_completeBipartite_inl_inr]; rfl :
          _ = -((p + q - 1) / (p * q)) * -p),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change q * _ = _; field_simp [hp0, hq0]
    rw [hP, hQ]; simp only [Pi.smul_apply, smul_eq_mul, v, Sum.elim_inl]
    field_simp [hp0, hq0]; ring
  · have hP : ∑ x : P, resLapMatrix (completeBipartiteGraph P Q) (.inr b) (.inl x) * v (.inl x) =
        -((p + q - 1) / q * q) := by
      rw [Finset.sum_congr rfl fun x _ ↦ (by
          rw [resLapMatrix_apply_of_ne _ (by simp), resDist_completeBipartite_inr_inl]; rfl :
          _ = -((p + q - 1) / (p * q)) * q),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change p * _ = _; field_simp [hp0, hq0]
    have hQ : ∑ y : Q, resLapMatrix (completeBipartiteGraph P Q) (.inr b) (.inr y) * v (.inr y) =
        (p + q - 1) / q * -p := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), resLapMatrix_apply_self,
        resTransmission_completeBipartite_inr,
        Finset.sum_congr rfl fun y hy ↦ (by
          rw [resLapMatrix_apply_of_ne _ (by simp [(Finset.mem_erase.mp hy).1.symm]),
            resDist_completeBipartite_inr_inr_of_ne (Finset.ne_of_mem_erase hy).symm]; rfl :
          _ = -(2 / p) * -p),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      change _ * -p + _ = _; field_simp [hp0, hq0]; ring
    rw [hP, hQ]; simp only [Pi.smul_apply, smul_eq_mul, v, Sum.elim_inr]
    field_simp [hp0, hq0]; ring

/-- `HasEigenvector` form of `resLapMatrix_completeBipartite_mulVec_quotVec`. -/
theorem hasEigenvector_resLapMatrix_completeBipartite_quotVec [Nonempty P] [Nonempty Q] :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    Module.End.HasEigenvector (resLapMatrix (completeBipartiteGraph P Q)).mulVecLin
       (((p + q) ^ 2 - p - q) / (p * q)) (Sum.elim (fun _ ↦ q) (fun _ ↦ -p)) := by
  intro p q
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  refine ⟨resLapMatrix_completeBipartite_mulVec_quotVec, fun h0 ↦ ?_⟩
  obtain ⟨a₀⟩ := ‹Nonempty P›
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : q ≠ 0) (congrFun h0 (.inl a₀))

/-- Difference vectors `e_a - e_{a₀}` in part `P` are `(2p / q + (p + q - 1) / p)`-eigenvectors
of `R^L(K_{p,q})`. -/
theorem resLapMatrix_completeBipartite_mulVec_inl_sub [Nonempty P] [Nonempty Q] (a a₀ : P) :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    resLapMatrix (completeBipartiteGraph P Q) *ᵥ
        (Pi.single (.inl a) (1 : ℝ) - Pi.single (.inl a₀) 1) =
      (2 * p / q + (p + q - 1) / p) •
        (Pi.single (.inl a) (1 : ℝ) - Pi.single (.inl a₀) 1) := by
  by_cases ha : a = a₀
  · subst ha; simp
  · ext w; rw [mulVec_single_sub_single]
    rcases w with x | y
    · by_cases hxa : x = a
      · subst hxa
        simp [ha, resTransmission_completeBipartite_inl,
          resDist_completeBipartite_inl_inl_of_ne ha]; ring
      · by_cases hxa0 : x = a₀
        · subst hxa0
          simp [Ne.symm ha, resTransmission_completeBipartite_inl,
            resDist_completeBipartite_inl_inl_of_ne (Ne.symm ha)]; ring
        · simp [hxa, hxa0, resDist_completeBipartite_inl_inl_of_ne hxa,
            resDist_completeBipartite_inl_inl_of_ne hxa0]
    · simp [resDist_completeBipartite_inr_inl]

/-- `HasEigenvector` form for `e_a - e_{a₀}` (`a ≠ a₀`) in `R^L(K_{p,q})`. -/
theorem hasEigenvector_resLapMatrix_completeBipartite_inl_sub [Nonempty P] [Nonempty Q]
    {a a₀ : P} (ha : a ≠ a₀) :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    Module.End.HasEigenvector (resLapMatrix (completeBipartiteGraph P Q)).mulVecLin
      (2 * p / q + (p + q - 1) / p) (Pi.single (.inl a) (1 : ℝ) - Pi.single (.inl a₀) 1) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  exact ⟨resLapMatrix_completeBipartite_mulVec_inl_sub a a₀,
    single_sub_single_ne_zero (by simp [ha])⟩

/-- Difference vectors `e_b - e_{b₀}` in part `Q` are `(2q / p + (p + q - 1) / q)`-eigenvectors
of `R^L(K_{p,q})`. -/
theorem resLapMatrix_completeBipartite_mulVec_inr_sub [Nonempty P] [Nonempty Q] (b b₀ : Q) :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    resLapMatrix (completeBipartiteGraph P Q) *ᵥ
        (Pi.single (.inr b) (1 : ℝ) - Pi.single (.inr b₀) 1) =
      (2 * q / p + (p + q - 1) / q) •
        (Pi.single (.inr b) (1 : ℝ) - Pi.single (.inr b₀) 1) := by
  by_cases hb : b = b₀
  · subst hb; simp
  · ext w; rw [mulVec_single_sub_single]
    rcases w with x | y
    · simp [resDist_completeBipartite_inl_inr]
    · by_cases hyb : y = b
      · subst hyb
        simp [hb, resTransmission_completeBipartite_inr,
          resDist_completeBipartite_inr_inr_of_ne hb]; ring
      · by_cases hyb0 : y = b₀
        · subst hyb0
          simp [Ne.symm hb, resTransmission_completeBipartite_inr,
            resDist_completeBipartite_inr_inr_of_ne (Ne.symm hb)]; ring
        · simp [hyb, hyb0, resDist_completeBipartite_inr_inr_of_ne hyb,
            resDist_completeBipartite_inr_inr_of_ne hyb0]

/-- `HasEigenvector` form for `e_b - e_{b₀}` (`b ≠ b₀`) in `R^L(K_{p,q})`. -/
theorem hasEigenvector_resLapMatrix_completeBipartite_inr_sub [Nonempty P] [Nonempty Q]
    {b b₀ : Q} (hb : b ≠ b₀) :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    Module.End.HasEigenvector (resLapMatrix (completeBipartiteGraph P Q)).mulVecLin
      (2 * q / p + (p + q - 1) / q) (Pi.single (.inr b) (1 : ℝ) - Pi.single (.inr b₀) 1) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  exact ⟨resLapMatrix_completeBipartite_mulVec_inr_sub b b₀,
    single_sub_single_ne_zero (by simp [hb])⟩

/-- Resistance signless Laplacian `R^Q(K_{p,q})` in `fromBlocks` form. -/
theorem resSignlessLapMatrix_completeBipartite_eq_fromBlocks [Nonempty P] [Nonempty Q] :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    resSignlessLapMatrix (completeBipartiteGraph P Q) =
      Matrix.fromBlocks
        ((2 * (p - 2) / q + (p + q - 1) / p) • (1 : Matrix P P ℝ) +
          (2 / q) • ElectricalNetwork.allOnesMatrix P)
        (((p + q - 1) / (p * q)) • Matrix.of fun (_ : P) (_ : Q) ↦ (1 : ℝ))
        (((p + q - 1) / (p * q)) • Matrix.of fun (_ : Q) (_ : P) ↦ (1 : ℝ))
        ((2 * (q - 2) / p + (p + q - 1) / q) • (1 : Matrix Q Q ℝ) +
          (2 / p) • ElectricalNetwork.allOnesMatrix Q) := by
  ext u v; rcases u with a | b <;> rcases v with a' | b'
  · by_cases ha : a = a'
    · subst ha
      simp only [resSignlessLapMatrix_apply_self, resTransmission_completeBipartite_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        ElectricalNetwork.allOnesMatrix_apply, smul_eq_mul, mul_one]; ring
    · simp [ha, resDist_completeBipartite_inl_inl_of_ne ha]
  · simp [resDist_completeBipartite_inl_inr a b']
  · simp [resDist_completeBipartite_inr_inl b a']
  · by_cases hb : b = b'
    · subst hb
      simp only [resSignlessLapMatrix_apply_self, resTransmission_completeBipartite_inr,
        Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        ElectricalNetwork.allOnesMatrix_apply, smul_eq_mul, mul_one]; ring
    · simp [hb, resDist_completeBipartite_inr_inr_of_ne hb]

/-- Shifted block-equitable representation of `R^Q(K_{p,q})`. -/
theorem resSignlessLapMatrix_completeBipartite_eq_shiftedBlock [Nonempty P] [Nonempty Q] :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    (resSignlessLapMatrix (completeBipartiteGraph P Q)).reindex (bipartiteBlockEquiv P Q)
        (bipartiteBlockEquiv P Q) =
      Matrix.shiftedBlockEquitableMatrix ![Fintype.card P, Fintype.card Q]
        ![2 * (p - 1) / q + (p + q - 1) / p, 2 * (q - 1) / p + (p + q - 1) / q]
        ![2 / q, 2 / p]
        !![0, (p + q - 1) / (p * q); (p + q - 1) / (p * q), 0] := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.shiftedBlockEquitableMatrix_apply]
  rcases fin_two_eq_zero_or_one i with rfl | rfl <;>
    rcases fin_two_eq_zero_or_one j with rfl | rfl
  · by_cases hkl : k = l
    · subst hkl; simp [resTransmission_completeBipartite_inl]
    · have hne : (⟨(0 : Fin 2), k⟩ : Σ r : Fin 2, Fin (![Fintype.card P, Fintype.card Q] r)) ≠
          ⟨0, l⟩ := fun h ↦ hkl (eq_of_heq (Sigma.mk.inj h).2)
      have hne' : (Fintype.equivFin P).symm k ≠ (Fintype.equivFin P).symm l := fun h ↦
        hkl ((Fintype.equivFin P).symm.injective h)
      simp [hne, hne', resDist_completeBipartite_inl_inl_of_ne hne']
  · simp [resDist_completeBipartite_inl_inr]
  · simp [resDist_completeBipartite_inr_inl]
  · by_cases hkl : k = l
    · subst hkl; simp [resTransmission_completeBipartite_inr]
    · have hne : (⟨(1 : Fin 2), k⟩ : Σ r : Fin 2, Fin (![Fintype.card P, Fintype.card Q] r)) ≠
          ⟨1, l⟩ := fun h ↦ hkl (eq_of_heq (Sigma.mk.inj h).2)
      have hne' : (Fintype.equivFin Q).symm k ≠ (Fintype.equivFin Q).symm l := fun h ↦
        hkl ((Fintype.equivFin Q).symm.injective h)
      simp [hne, hne', resDist_completeBipartite_inr_inr_of_ne hne']

/-- Larger root of the `2 × 2` equitable quotient matrix of `R^Q(K_{p,q})`. -/
@[expose] noncomputable def bipartiteSignlessQuotPlusRoot (p q : ℝ) : ℝ :=
  (5 * p ^ 2 + (2 * p - 5) * q + 5 * q ^ 2 - 5 * p +
      (p + q - 1) * Real.sqrt (9 * p ^ 2 - 14 * p * q + 9 * q ^ 2)) /
    (2 * p * q)

theorem bipartiteSignlessQuotPlusRoot_def (p q : ℝ) :
    bipartiteSignlessQuotPlusRoot p q =
      (5 * p ^ 2 + (2 * p - 5) * q + 5 * q ^ 2 - 5 * p +
          (p + q - 1) * Real.sqrt (9 * p ^ 2 - 14 * p * q + 9 * q ^ 2)) /
        (2 * p * q) := rfl

/-- Smaller root of the `2 × 2` equitable quotient matrix of `R^Q(K_{p,q})`. -/
@[expose] noncomputable def bipartiteSignlessQuotMinusRoot (p q : ℝ) : ℝ :=
  (5 * p ^ 2 + (2 * p - 5) * q + 5 * q ^ 2 - 5 * p -
      (p + q - 1) * Real.sqrt (9 * p ^ 2 - 14 * p * q + 9 * q ^ 2)) /
    (2 * p * q)

theorem bipartiteSignlessQuotMinusRoot_def (p q : ℝ) :
    bipartiteSignlessQuotMinusRoot p q =
      (5 * p ^ 2 + (2 * p - 5) * q + 5 * q ^ 2 - 5 * p -
          (p + q - 1) * Real.sqrt (9 * p ^ 2 - 14 * p * q + 9 * q ^ 2)) /
        (2 * p * q) := rfl

/-- Characteristic polynomial roots of `R^Q(K_{p,q})`: `bipartiteSignlessQuotPlusRoot p q` and
`bipartiteSignlessQuotMinusRoot p q` (each with multiplicity `1`),
`2(p - 2) / q + (p + q - 1) / p` (multiplicity `p - 1`), and
`2(q - 2) / p + (p + q - 1) / q` (multiplicity `q - 1`). -/
theorem roots_charpoly_resSignlessLapMatrix_completeBipartite [Nonempty P] [Nonempty Q] :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    (resSignlessLapMatrix (completeBipartiteGraph P Q)).charpoly.roots =
      bipartiteSignlessQuotPlusRoot p q ::ₘ bipartiteSignlessQuotMinusRoot p q ::ₘ
        (Multiset.replicate (Fintype.card P - 1) (2 * (p - 2) / q + (p + q - 1) / p) +
          Multiset.replicate (Fintype.card Q - 1) (2 * (q - 2) / p + (p + q - 1) / q)) := by
  intro p q
  have hp0 : p ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let p_vec : Fin 2 → ℕ := ![Fintype.card P, Fintype.card Q]
  let d : Fin 2 → ℝ := ![2 * (p - 1) / q + (p + q - 1) / p, 2 * (q - 1) / p + (p + q - 1) / q]
  let c : Fin 2 → ℝ := ![2 / q, 2 / p]
  let b : Matrix (Fin 2) (Fin 2) ℝ := !![0, (p + q - 1) / (p * q); (p + q - 1) / (p * q), 0]
  have hp_ge : ∀ i : Fin 2, 1 ≤ p_vec i := fun i ↦ by
    rcases fin_two_eq_zero_or_one i with rfl | rfl <;> exact Fintype.card_pos
  have hchar : (resSignlessLapMatrix (completeBipartiteGraph P Q)).charpoly =
      (Matrix.shiftedBlockEquitableMatrix p_vec d c b).charpoly := by
    rw [← resSignlessLapMatrix_completeBipartite_eq_shiftedBlock, Matrix.charpoly_reindex]
  rw [hchar, Matrix.roots_charpoly_shiftedBlockEquitableMatrix p_vec hp_ge d c b]
  let Qmat := Matrix.shiftedBlockEquitableQuotient p_vec d c b
  have hQ00 : Qmat 0 0 = 4 * (p - 1) / q + (p + q - 1) / p := by
    simp only [Qmat, Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte, p_vec, d, c,
      Matrix.cons_val_zero, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    change 2 * (p - 1) / q + (p + q - 1) / p + (p - 1) * (2 / q) = _; ring
  have hQ11 : Qmat 1 1 = 4 * (q - 1) / p + (p + q - 1) / q := by
    simp only [Qmat, Matrix.shiftedBlockEquitableQuotient_apply, ↓reduceIte, p_vec, d, c,
      Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    change 2 * (q - 1) / p + (p + q - 1) / q + (q - 1) * (2 / p) = _; ring
  have hQ01 : Qmat 0 1 = (p + q - 1) / p := by
    simp only [Qmat, Matrix.shiftedBlockEquitableQuotient_apply, show (0 : Fin 2) ≠ 1 by decide,
      ↓reduceIte, p_vec, b, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.of_apply]
    change q * ((p + q - 1) / (p * q)) = _; field_simp [hp0, hq0]
  have hQ10 : Qmat 1 0 = (p + q - 1) / q := by
    simp only [Qmat, Matrix.shiftedBlockEquitableQuotient_apply, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, p_vec, b, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.of_apply]
    change p * ((p + q - 1) / (p * q)) = _; field_simp [hp0, hq0]
  have htr : Qmat.trace =
      bipartiteSignlessQuotPlusRoot p q + bipartiteSignlessQuotMinusRoot p q := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, hQ00, hQ11,
      bipartiteSignlessQuotPlusRoot_def, bipartiteSignlessQuotMinusRoot_def]
    field_simp [hp0, hq0]; ring
  have hdet : Qmat.det =
      bipartiteSignlessQuotPlusRoot p q * bipartiteSignlessQuotMinusRoot p q := by
    have hdisc : 0 ≤ 9 * p ^ 2 - 14 * p * q + 9 * q ^ 2 := by
      nlinarith [sq_nonneg (p - q), sq_nonneg p, sq_nonneg q]
    set s : ℝ := Real.sqrt (9 * p ^ 2 - 14 * p * q + 9 * q ^ 2)
    have hsqrt : s ^ 2 = 9 * p ^ 2 - 14 * p * q + 9 * q ^ 2 := Real.sq_sqrt hdisc
    rw [Matrix.det_fin_two, hQ00, hQ11, hQ01, hQ10, bipartiteSignlessQuotPlusRoot_def,
      bipartiteSignlessQuotMinusRoot_def]
    change _ = ((5 * p ^ 2 + (2 * p - 5) * q + 5 * q ^ 2 - 5 * p + (p + q - 1) * s) /
        (2 * p * q)) *
      ((5 * p ^ 2 + (2 * p - 5) * q + 5 * q ^ 2 - 5 * p - (p + q - 1) * s) / (2 * p * q))
    field_simp [hp0, hq0]; linear_combination (p + q - 1) ^ 2 * hsqrt
  have hQroots : Qmat.charpoly.roots =
      {bipartiteSignlessQuotPlusRoot p q, bipartiteSignlessQuotMinusRoot p q} := by
    rw [charpoly_fin_two_eq_mul htr hdet, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  change Qmat.charpoly.roots + ∑ i : Fin 2, Multiset.replicate (p_vec i - 1) (d i - c i) = _
  rw [hQroots, Fin.sum_univ_two]
  have hd0 : d 0 - c 0 = 2 * (p - 2) / q + (p + q - 1) / p := by
    simp only [d, c, Matrix.cons_val_zero]; field_simp [hp0, hq0]; ring
  have hd1 : d 1 - c 1 = 2 * (q - 2) / p + (p + q - 1) / q := by
    simp only [d, c, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hp0, hq0]; ring
  simp only [p_vec, Matrix.cons_val_zero, Matrix.cons_val_one, hd0, hd1]
  rw [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]

/-- Difference vectors `e_a - e_{a₀}` in part `P` are `(2(p - 2) / q + (p + q - 1) / p)`-
eigenvectors of `R^Q(K_{p,q})`. -/
theorem resSignlessLapMatrix_completeBipartite_mulVec_inl_sub [Nonempty P] [Nonempty Q]
    (a a₀ : P) :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    resSignlessLapMatrix (completeBipartiteGraph P Q) *ᵥ
        (Pi.single (.inl a) (1 : ℝ) - Pi.single (.inl a₀) 1) =
      (2 * (p - 2) / q + (p + q - 1) / p) •
        (Pi.single (.inl a) (1 : ℝ) - Pi.single (.inl a₀) 1) := by
  by_cases ha : a = a₀
  · subst ha; simp
  · ext w; rw [mulVec_single_sub_single]
    rcases w with x | y
    · by_cases hxa : x = a
      · subst hxa
        simp [ha, resTransmission_completeBipartite_inl,
          resDist_completeBipartite_inl_inl_of_ne ha]; ring
      · by_cases hxa0 : x = a₀
        · subst hxa0
          simp [Ne.symm ha, resTransmission_completeBipartite_inl,
            resDist_completeBipartite_inl_inl_of_ne (Ne.symm ha)]; ring
        · simp [hxa, hxa0, resDist_completeBipartite_inl_inl_of_ne hxa,
            resDist_completeBipartite_inl_inl_of_ne hxa0]
    · simp [resDist_completeBipartite_inr_inl]

/-- `HasEigenvector` form for `e_a - e_{a₀}` (`a ≠ a₀`) in `R^Q(K_{p,q})`. -/
theorem hasEigenvector_resSignlessLapMatrix_completeBipartite_inl_sub [Nonempty P] [Nonempty Q]
    {a a₀ : P} (ha : a ≠ a₀) :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    Module.End.HasEigenvector (resSignlessLapMatrix (completeBipartiteGraph P Q)).mulVecLin
      (2 * (p - 2) / q + (p + q - 1) / p)
      (Pi.single (.inl a) (1 : ℝ) - Pi.single (.inl a₀) 1) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  exact ⟨resSignlessLapMatrix_completeBipartite_mulVec_inl_sub a a₀,
    single_sub_single_ne_zero (by simp [ha])⟩

/-- Difference vectors `e_b - e_{b₀}` in part `Q` are `(2(q - 2) / p + (p + q - 1) / q)`-
eigenvectors of `R^Q(K_{p,q})`. -/
theorem resSignlessLapMatrix_completeBipartite_mulVec_inr_sub [Nonempty P] [Nonempty Q]
    (b b₀ : Q) :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    resSignlessLapMatrix (completeBipartiteGraph P Q) *ᵥ
        (Pi.single (.inr b) (1 : ℝ) - Pi.single (.inr b₀) 1) =
      (2 * (q - 2) / p + (p + q - 1) / q) •
        (Pi.single (.inr b) (1 : ℝ) - Pi.single (.inr b₀) 1) := by
  by_cases hb : b = b₀
  · subst hb; simp
  · ext w; rw [mulVec_single_sub_single]
    rcases w with x | y
    · simp [resDist_completeBipartite_inl_inr]
    · by_cases hyb : y = b
      · subst hyb
        simp [hb, resTransmission_completeBipartite_inr,
          resDist_completeBipartite_inr_inr_of_ne hb]; ring
      · by_cases hyb0 : y = b₀
        · subst hyb0
          simp [Ne.symm hb, resTransmission_completeBipartite_inr,
            resDist_completeBipartite_inr_inr_of_ne (Ne.symm hb)]; ring
        · simp [hyb, hyb0, resDist_completeBipartite_inr_inr_of_ne hyb,
            resDist_completeBipartite_inr_inr_of_ne hyb0]

/-- `HasEigenvector` form for `e_b - e_{b₀}` (`b ≠ b₀`) in `R^Q(K_{p,q})`. -/
theorem hasEigenvector_resSignlessLapMatrix_completeBipartite_inr_sub [Nonempty P] [Nonempty Q]
    {b b₀ : Q} (hb : b ≠ b₀) :
    let p : ℝ := (Fintype.card P : ℝ)
    let q : ℝ := (Fintype.card Q : ℝ)
    Module.End.HasEigenvector (resSignlessLapMatrix (completeBipartiteGraph P Q)).mulVecLin
      (2 * (q - 2) / p + (p + q - 1) / q)
      (Pi.single (.inr b) (1 : ℝ) - Pi.single (.inr b₀) 1) := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
  exact ⟨resSignlessLapMatrix_completeBipartite_mulVec_inr_sub b b₀,
    single_sub_single_ne_zero (by simp [hb])⟩

end CompleteBipartiteGraph

end Papers.arxiv_2401_15300
