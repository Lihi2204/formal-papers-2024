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

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2401_15300.Basic
public import Papers.arxiv_2401_15300.MatrixAux

import PaperLib.Combinatorics.ElectricalNetwork.Kemeny
import PaperLib.Combinatorics.VertexSpan.Metric
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Counterexamples to Source Discrepancies

Concrete `SimpleGraph` counterexamples disproving three literal statements in
`1main.tex` (`arXiv:2401.15300v1`) when stated without the
corrections formalized in the main development:

1. `1main.tex:419, 433, 450`: the published square-root discriminant expression for the resistance
   signless Laplacian spectrum of `K_{p,q}` prints `\sqrt{9p^2 - 14pq + 9q^2(p+q-1)}` instead
   of `(p + q - 1) \sqrt{9p^2 - 14pq + 9q^2}`. On `K_{2,1}`, the literal formula produces
   `7/2 ± √26 / 4`, which are not roots of `(R^Q(K_{2,1})).charpoly`.
2. `1main.tex:609-615`: the lower bound `2 ≤ ρ(R^L(G))` omits `2 ≤ n` (`[Nontrivial V]`), and
   fails on the connected one-vertex graph `K_1` (`ρ(R^L(K_1)) = 0 < 2`).
3. `1main.tex:631-658, 684-710`: omitting the factor `1/2` in `f = ∑_{i,j} r(i,j)^2` (contrary to
   `1main.tex:625`) violates `∑ η_i^2 = 2F` and `2√F ≤ LE_R(G)` on `K_2` (`2√2 > 2`).

## Main declarations

* `Papers.arxiv_2401_15300.k1_connected`,
  `Papers.arxiv_2401_15300.k1_resLapMatrix_spectralRadius_lt_two`:
  disproof of `2 ≤ ρ(R^L(G))` on `K_1`.
* `Papers.arxiv_2401_15300.k2_unhalvedF_counterexample`:
  disproof of `∑ η_i^2 = 2F` and `2√F ≤ LE_R(G)` under the unhalved `f` on `K_2`.
* `Papers.arxiv_2401_15300.k21_resSignlessLapMatrix_literalFormula_not_isRoot`:
  disproof of the literal `1main.tex:419` formula for `R^Q(K_{2,1})`.

## Source correspondence

* `1main.tex` (`arXiv:2401.15300v1`):
  - `1main.tex:414-456`: `k21_resSignlessLapMatrix_literalFormula_not_isRoot`
  - `1main.tex:609-615`: `k1_resLapMatrix_spectralRadius_lt_two`
  - `1main.tex:631-658, 684-710`: `k2_unhalvedF_counterexample`

## Formalization Notes

Documents concrete counterexamples for the three statement discrepancies listed above.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2401_15300

/-- The complete graph `K_1 = ⊤ : SimpleGraph (Fin 1)` is connected. -/
theorem k1_connected : (⊤ : SimpleGraph (Fin 1)).Connected :=
  SimpleGraph.connected_top

/-- On the connected one-vertex graph `K_1`, the resistance Laplacian `R^L(K_1)` is zero, so its
largest eigenvalue and spectral radius equal `0 < 2`, showing that `[Nontrivial V]` (`2 ≤ n`) is
necessary for `2 ≤ ρ(R^L(G))`. -/
theorem k1_resLapMatrix_spectralRadius_lt_two :
    let G : SimpleGraph (Fin 1) := ⊤
    G.Connected ∧
      (isHermitian_resLapMatrix G).eigenvalues₀ ⟨0, by simp⟩ < 2 ∧
      (resLapMatrix G).realSpectralRadius < 2 := by
  intro G
  have hzero : resLapMatrix G = 0 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [resLapMatrix_apply_self, resTransmission_def]
  have heig : (isHermitian_resLapMatrix G).eigenvalues₀ ⟨0, by simp⟩ = 0 := by
    have htr := (isHermitian_resLapMatrix G).sum_eigenvalues₀_eq_re_trace
    have htrace : (resLapMatrix G).trace = 0 := by rw [hzero, Matrix.trace_zero]
    rw [htrace, RCLike.zero_re] at htr
    have hsum : ∑ k : Fin (Fintype.card (Fin 1)),
        (isHermitian_resLapMatrix G).eigenvalues₀ k =
        (isHermitian_resLapMatrix G).eigenvalues₀ ⟨0, by simp⟩ :=
      Finset.sum_eq_single (⟨0, by simp⟩ : Fin (Fintype.card (Fin 1)))
        (fun b _ hb ↦ absurd (Fin.ext (Nat.lt_one_iff.mp (b.isLt.trans_eq (Fintype.card_fin 1))))
          hb)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    linarith [htr, hsum]
  have hsr : (resLapMatrix G).realSpectralRadius = 0 := by
    rw [hzero, Matrix.realSpectralRadius_zero]
  refine ⟨SimpleGraph.connected_top, ?_, ?_⟩
  · linarith
  · linarith

/-- Helper: `⊤ : SimpleGraph (Fin 2)` has resistance distance `1` between `0` and `1`. -/
private lemma k2_resDist_zero_one : resDist (⊤ : SimpleGraph (Fin 2)) 0 1 = 1 := by
  rw [resDist_eq_effectiveResistance SimpleGraph.connected_top]
  have h1 := SimpleGraph.effectiveResistance_top (n := 2) (i := (0 : Fin 2)) (j := 1) (by decide)
  simpa using h1.trans (by norm_num)

/-- On `K_2`, defining `fUnhalved = ∑ i, ∑ j, r(i, j)^2 = 2` without the unordered-pair factor
`1/2` gives `FUnhalved = 2`, for which `∑ η_i^2 = 2 < 2 * FUnhalved` and
`LE_R(K_2) = 2 < 2 * √FUnhalved`. -/
theorem k2_unhalvedF_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let avgRTr : ℝ := (∑ j : Fin 2, resTransmission G j) / 2
    let fUnhalved : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, resDist G i j ^ 2
    let FUnhalved : ℝ := fUnhalved + (1 / 2 : ℝ) * ∑ i : Fin 2, (resTransmission G i - avgRTr) ^ 2
    G.Connected ∧
      (∑ i : Fin 2, ((isHermitian_resLapMatrix G).eigenvalues₀ i - avgRTr) ^ 2 < 2 * FUnhalved) ∧
      resLapEnergy G < 2 * Real.sqrt FUnhalved := by
  intro G avgRTr fUnhalved FUnhalved
  have h01 : resDist G 0 1 = 1 := k2_resDist_zero_one
  have h10 : resDist G 1 0 = 1 := by rw [resDist_symm]; exact h01
  have hrtr0 : resTransmission G 0 = 1 := by
    rw [resTransmission_def, Fin.sum_univ_two, resDist_self, h10, zero_add]
  have hrtr1 : resTransmission G 1 = 1 := by
    rw [resTransmission_def, Fin.sum_univ_two, h01, resDist_self, add_zero]
  have havg : avgRTr = 1 := by
    dsimp only [avgRTr]; rw [Fin.sum_univ_two, hrtr0, hrtr1]; norm_num
  have hf : fUnhalved = 2 := by
    dsimp only [fUnhalved]
    simp only [Fin.sum_univ_two, resDist_self, h01, h10]
    norm_num
  have hF : FUnhalved = 2 := by
    dsimp only [FUnhalved]
    rw [hf, Fin.sum_univ_two, hrtr0, hrtr1, havg]
    norm_num
  have hRL : resLapMatrix G = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (-1 : ℝ) • ElectricalNetwork.allOnesMatrix (Fin 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [resLapMatrix_apply_self, resLapMatrix_apply_of_ne, hrtr0, hrtr1, h01, h10,
        ElectricalNetwork.allOnesMatrix_apply] <;> norm_num
  have heig :=
    eigenvalues₀_smul_one_add_smul_allOnes_of_nonpos (V := Fin 2) 2 (b := -1) (by norm_num)
  have heig0 : (isHermitian_resLapMatrix G).eigenvalues₀ ⟨0, by simp⟩ = 2 := by
    have h0 := heig.1 ⟨0, by simp⟩ (by decide)
    simpa [hRL, smul_eq_mul] using h0
  have heig1 : (isHermitian_resLapMatrix G).eigenvalues₀ ⟨1, by simp⟩ = 0 := by
    have h1 := heig.2
    simpa [hRL, smul_eq_mul] using h1
  have hsumsq :
      ∑ i : Fin 2, ((isHermitian_resLapMatrix G).eigenvalues₀ i - avgRTr) ^ 2 = 2 := by
    rw [Fin.sum_univ_two]
    change ((isHermitian_resLapMatrix G).eigenvalues₀ ⟨0, by simp⟩ - avgRTr) ^ 2 +
      ((isHermitian_resLapMatrix G).eigenvalues₀ ⟨1, by simp⟩ - avgRTr) ^ 2 = 2
    rw [heig0, heig1, havg]
    norm_num
  have hLER : resLapEnergy G = 2 := by
    rw [resLapEnergy_def]
    have havg' : (∑ j : Fin 2, resTransmission G j) / (Fintype.card (Fin 2) : ℝ) = 1 := by
      rw [Fintype.card_fin, Fin.sum_univ_two, hrtr0, hrtr1]; norm_num
    simp_rw [havg']
    let f : Fin (Fintype.card (Fin 2)) → ℝ :=
      fun x ↦ |(isHermitian_resLapMatrix G).eigenvalues₀ x - 1|
    change ∑ x : Fin (Fintype.card (Fin 2)), f x = 2
    have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    let g : Fin 2 → ℝ := fun k ↦ f (k.cast hcard.symm)
    rw [Fintype.sum_equiv (finCongr hcard) f g (fun _ ↦ rfl), Fin.sum_univ_two]
    dsimp only [g, f]
    change |(isHermitian_resLapMatrix G).eigenvalues₀ ⟨0, by simp⟩ - 1| +
      |(isHermitian_resLapMatrix G).eigenvalues₀ ⟨1, by simp⟩ - 1| = 2
    rw [heig0, heig1]
    norm_num
  have hsqrt : (2 : ℝ) < 2 * Real.sqrt 2 := by
    have hs : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  refine ⟨SimpleGraph.connected_top, ?_, ?_⟩
  · rw [hsumsq, hF]; norm_num
  · rw [hLER, hF]; exact hsqrt

/-- On `K_{2,1}`, placing `(p + q - 1)` inside the radical as
`(5 p^2 + (2p - 5)q + 5 q^2 ± √(9 p^2 - 14 p q + 9 q^2 (p + q - 1)) - 5p) / (2pq)` evaluates to
`7/2 ± √26 / 4`, neither of which is a root of `(resSignlessLapMatrix (K_{2,1})).charpoly`. -/
theorem k21_resSignlessLapMatrix_literalFormula_not_isRoot :
    let G : SimpleGraph (Fin 2 ⊕ Fin 1) := completeBipartiteGraph (Fin 2) (Fin 1)
    let p : ℝ := 2
    let q : ℝ := 1
    let μLitPlus : ℝ :=
      (5 * p ^ 2 + (2 * p - 5) * q + 5 * q ^ 2 +
        Real.sqrt (9 * p ^ 2 - 14 * p * q + 9 * q ^ 2 * (p + q - 1)) - 5 * p) / (2 * p * q)
    let μLitMinus : ℝ :=
      (5 * p ^ 2 + (2 * p - 5) * q + 5 * q ^ 2 -
        Real.sqrt (9 * p ^ 2 - 14 * p * q + 9 * q ^ 2 * (p + q - 1)) - 5 * p) / (2 * p * q)
    G.Connected ∧
      ¬ (resSignlessLapMatrix G).charpoly.IsRoot μLitPlus ∧
      ¬ (resSignlessLapMatrix G).charpoly.IsRoot μLitMinus := by
  intro G p q μLitPlus μLitMinus
  let e : (Fin 2 ⊕ Fin 1) ≃ Fin 3 :=
    { toFun := Sum.elim (Fin.castAdd 1) (fun _ ↦ 2)
      invFun := fun i ↦ if hi : i.val < 2 then .inl ⟨i.val, hi⟩ else .inr 0
      left_inv := by
        intro x
        cases x with
        | inl a => fin_cases a <;> decide
        | inr b => fin_cases b; decide
      right_inv := by
        intro i
        fin_cases i <;> decide }
  have hconn : G.Connected := SimpleGraph.connected_completeBipartiteGraph
  have heqStar : G = SimpleGraph.starGraph (.inr (0 : Fin 1) : Fin 2 ⊕ Fin 1) := by
    ext u v
    rcases u with a | a <;> rcases v with b | b
    · simp [G, completeBipartiteGraph, SimpleGraph.starGraph]
    · fin_cases b; simp [G, completeBipartiteGraph, SimpleGraph.starGraph]
    · fin_cases a; simp [G, completeBipartiteGraph, SimpleGraph.starGraph]
    · fin_cases a; fin_cases b; simp [G, completeBipartiteGraph, SimpleGraph.starGraph]
  have hr01 : resDist G (.inl 0) (.inl 1) = 2 := by
    rw [resDist_eq_effectiveResistance hconn, heqStar, SimpleGraph.effectiveResistance_starGraph]
    simp
  have hr02 : resDist G (.inl 0) (.inr 0) = 1 := by
    rw [resDist_eq_effectiveResistance hconn, heqStar, SimpleGraph.effectiveResistance_starGraph]
    simp
  have hr12 : resDist G (.inl 1) (.inr 0) = 1 := by
    rw [resDist_eq_effectiveResistance hconn, heqStar, SimpleGraph.effectiveResistance_starGraph]
    simp
  have hr10 : resDist G (.inl 1) (.inl 0) = 2 := by rw [resDist_symm]; exact hr01
  have hr20 : resDist G (.inr 0) (.inl 0) = 1 := by rw [resDist_symm]; exact hr02
  have hr21 : resDist G (.inr 0) (.inl 1) = 1 := by rw [resDist_symm]; exact hr12
  have hrtr_inl0 : resTransmission G (.inl 0) = 3 := by
    rw [resTransmission_def, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    rw [resDist_self, hr10, hr20]; norm_num
  have hrtr_inl1 : resTransmission G (.inl 1) = 3 := by
    rw [resTransmission_def, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    rw [hr01, resDist_self, hr21]; norm_num
  have hrtr_inr0 : resTransmission G (.inr 0) = 2 := by
    rw [resTransmission_def, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    rw [hr02, hr12, resDist_self]; norm_num
  let Q3 : Matrix (Fin 3) (Fin 3) ℝ := (resSignlessLapMatrix G).reindex e e
  have hQ3_char : (resSignlessLapMatrix G).charpoly = Q3.charpoly :=
    (Matrix.charpoly_reindex e (resSignlessLapMatrix G)).symm
  have hQ3_eq : Q3 = Matrix.of ![
      ![3, 2, 1],
      ![2, 3, 1],
      ![1, 1, 2]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q3, Matrix.reindex_apply, Matrix.submatrix_apply, e,
        resSignlessLapMatrix_apply_self, resSignlessLapMatrix_apply_of_ne,
        hrtr_inl0, hrtr_inl1, hrtr_inr0, hr01, hr10, hr02, hr20, hr12, hr21]
  have hchar : Q3.charpoly =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 - 7 * Polynomial.X + 8) := by
    rw [hQ3_eq, Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply_eq, Matrix.of_apply, Fin.isValue]
    norm_num [Polynomial.C_ofNat]
    ring
  have hrad : 9 * p ^ 2 - 14 * p * q + 9 * q ^ 2 * (p + q - 1) = 26 := by
    dsimp only [p, q]; norm_num
  have hplus : μLitPlus = 7 / 2 + Real.sqrt 26 / 4 := by
    dsimp only [μLitPlus]
    rw [hrad]
    dsimp only [p, q]
    ring
  have hminus : μLitMinus = 7 / 2 - Real.sqrt 26 / 4 := by
    dsimp only [μLitMinus]
    rw [hrad]
    dsimp only [p, q]
    ring
  have hsq26 : Real.sqrt 26 ^ 2 = 26 := Real.sq_sqrt (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt 26 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne_ten : Real.sqrt 26 ≠ 10 := by
    intro h
    have h1 := congrArg (· ^ 2) h
    rw [hsq26] at h1
    norm_num at h1
  refine ⟨hconn, ?_, ?_⟩
  · rw [Polynomial.IsRoot, hQ3_char, hchar, hplus]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    have h1 : (7 / 2 + Real.sqrt 26 / 4 - 1 : ℝ) ≠ 0 := by linarith
    have h2 : ((7 / 2 + Real.sqrt 26 / 4) ^ 2 - 7 * (7 / 2 + Real.sqrt 26 / 4) + 8 : ℝ) ≠ 0 := by
      have hid :
          ((7 / 2 + Real.sqrt 26 / 4) ^ 2 - 7 * (7 / 2 + Real.sqrt 26 / 4) + 8 : ℝ) =
            (Real.sqrt 26 ^ 2 - 68) / 16 := by ring
      rw [hid, hsq26]
      norm_num
    exact mul_ne_zero h1 h2
  · rw [Polynomial.IsRoot, hQ3_char, hchar, hminus]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    have h1 : (7 / 2 - Real.sqrt 26 / 4 - 1 : ℝ) ≠ 0 := by
      intro h
      apply hsqrt_ne_ten
      linarith
    have h2 : ((7 / 2 - Real.sqrt 26 / 4) ^ 2 - 7 * (7 / 2 - Real.sqrt 26 / 4) + 8 : ℝ) ≠ 0 := by
      have hid :
          ((7 / 2 - Real.sqrt 26 / 4) ^ 2 - 7 * (7 / 2 - Real.sqrt 26 / 4) + 8 : ℝ) =
            (Real.sqrt 26 ^ 2 - 68) / 16 := by ring
      rw [hid, hsq26]
      norm_num
    exact mul_ne_zero h1 h2

end Papers.arxiv_2401_15300
