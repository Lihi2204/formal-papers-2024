module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Nüßlein, Leo Sünkel, Jonas Stein,
   Tobias Rohe, Daniëlle Schuman, Claudia Linnhoff-Popien, Sebastian Feld, "Reducing QAOA
   Circuit Depth by Factoring out Semi-Symmetries", arXiv:2411.08824,
   https://arxiv.org/abs/2411.08824. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2411_08824.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QUBO Symmetries and Maximum Clique Encoding

Formalization of the QUBO encodings and symmetry results from Sections II.C and III of
*Reducing QAOA Circuit Depth by Factoring out Semi-Symmetries* (`arXiv:2411.08824`).

## Main definitions

* `Papers.arxiv_2411_08824.maxCutQubo`: symmetric QUBO matrix for the Max-Cut Hamiltonian
  (Section III.A, `main.tex:177`).
* `Papers.arxiv_2411_08824.reduceLastQubit`: eliminating bit-flip symmetry by fixing the last
  qubit to `0` (Section III.A, `main.tex:187`).
* `Papers.arxiv_2411_08824.maxCliqueQubo`: symmetric QUBO matrix for Maximum Clique
  (Section II.C, `main.tex:120` and Section IV.A, `main.tex:310`).

## Main results

* `quboEnergy_maxCutQubo` and `hasBitFlipSymmetry_maxCutQubo`: Max-Cut Hamiltonian identity and
  bit-flip symmetry (Section III.A, `main.tex:177-185`).
* `reduceLastQubit_preserves_spectrum` and `reduceLastQubit_preserves_optimal`: fixing the last
  qubit to `0` preserves the full energy spectrum and global optima under bit-flip symmetry
  (Section III.A, `main.tex:187`).
* `quboEnergy_swap_of_isQubitPermSymmetric`: qubit-permutation symmetry implies
  `H(x^{(i=1,j=0)}) = H(x^{(i=0,j=1)})` (Section III.B, `main.tex:194-195`).
* `quboEnergy_maxCliqueQubo`, `maxCliqueQubo_isConflicting_of_not_adj`, and
  `maxCliqueQubo_optimal_isClique`: Maximum Clique QUBO characterization and conflict property
  (Section II.C, `main.tex:120-123`).
-/

public section

namespace Papers.arxiv_2411_08824

open Matrix

/-- Symmetric QUBO matrix for the Max-Cut problem on a simple graph `G`
(Section III.A, `main.tex:177`): diagonal entries `Q i i = -(G.degree i)` and off-diagonal
entries `Q i j = 2` for adjacent vertices and `0` otherwise. -/
def maxCutQubo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -((Finset.univ.filter (fun k ↦ G.Adj i k)).card : ℝ)
    else if G.Adj i j then 2 else 0

/-- `maxCutQubo G` is symmetric. -/
theorem maxCutQubo_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (maxCutQubo G).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, maxCutQubo, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, G.adj_comm]

/-- The QUBO Hamiltonian of `maxCutQubo G` equals `∑_{(i,j) ∈ E, i < j} (-x_i - x_j + 2 x_i x_j)`
(Section III.A, `main.tex:177`). -/
theorem quboEnergy_maxCutQubo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n → Bool) :
    quboEnergy (maxCutQubo G) x =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ G.Adj i j then
          -boolToReal (x i) - boolToReal (x j) + 2 * boolToReal (x i) * boolToReal (x j)
        else 0 := by
  rw [quboEnergy_eq_diag_add_offDiag]
  have hdeg :
      (∑ i : Fin n, boolToReal (x i) * maxCutQubo G i i) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ G.Adj i j then -boolToReal (x i) - boolToReal (x j) else 0 := by
    have h1 :
        (∑ i : Fin n, boolToReal (x i) * maxCutQubo G i i) =
        ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then -boolToReal (x i) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [maxCutQubo, Matrix.of_apply, ↓reduceIte]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [h1]
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then -boolToReal (x i) else 0) =
        (∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then -boolToReal (x i) else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if j < i ∧ G.Adj i j then -boolToReal (x i) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hadj : G.Adj i j
      · have hne : i ≠ j := G.ne_of_adj hadj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hadj, hlt, not_lt.mpr (le_of_lt hlt)]
        · simp [hadj, hgt, not_lt.mpr (le_of_lt hgt)]
      · simp [hadj]
    rw [hsplit]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, if j < i ∧ G.Adj i j then -boolToReal (x i) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ G.Adj i j then -boolToReal (x j) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [G.adj_comm]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hoff :
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then boolToReal (x i) * boolToReal (x j) * maxCutQubo G i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ G.Adj i j then 2 * boolToReal (x i) * boolToReal (x j) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlt : i < j
    · have hne : i ≠ j := ne_of_lt hlt
      by_cases hadj : G.Adj i j
      · simp only [hlt, hadj, and_self, ↓reduceIte, maxCutQubo, Matrix.of_apply, hne]
        ring
      · simp [hlt, hadj, maxCutQubo, hne]
    · simp [hlt]
  rw [hdeg, hoff, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- The Max-Cut QUBO has bit-flip symmetry: substituting `x_i ↦ 1 - x_i` leaves the Hamiltonian
invariant (Section III.A, `main.tex:180-185`). -/
theorem hasBitFlipSymmetry_maxCutQubo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    HasBitFlipSymmetry (maxCutQubo G) := by
  rw [hasBitFlipSymmetry_iff]
  intro x
  rw [quboEnergy_maxCutQubo, quboEnergy_maxCutQubo]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [boolToReal_not, boolToReal_not]; ring
  · rfl

/-- Reduce an `(n + 1) × (n + 1)` QUBO matrix by removing the last qubit (assigning it value `0`,
Section III.A, `main.tex:187`). -/
def reduceLastQubit {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Q.submatrix Fin.castSucc Fin.castSucc

/-- Evaluating `reduceLastQubit Q` on `y : Fin n → Bool` equals evaluating `Q` on `y` extended
with `false` at the last qubit. -/
theorem quboEnergy_reduceLastQubit {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (y : Fin n → Bool) :
    quboEnergy (reduceLastQubit Q) y = quboEnergy Q (Fin.snoc (α := fun _ ↦ Bool) y false) := by
  rw [quboEnergy_eq_sum_ite, quboEnergy_eq_sum_ite]
  symm
  rw [Fin.sum_univ_castSucc]
  have hlast_row :
      (∑ j : Fin (n + 1),
        if Fin.last n ≤ j then
          boolToReal (Fin.snoc (α := fun _ ↦ Bool) y false (Fin.last n)) *
            boolToReal (Fin.snoc (α := fun _ ↦ Bool) y false j) * Q (Fin.last n) j
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [Fin.snoc_last]
  rw [hlast_row, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, boolToReal_false, mul_zero, zero_mul, ite_self, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Fin.snoc_castSucc, reduceLastQubit, Fin.castSucc_le_castSucc_iff]

/-- Under bit-flip symmetry, removing the last qubit (setting it to `0`) preserves the exact set
of energies (Section III.A, `main.tex:187`). -/
theorem reduceLastQubit_preserves_spectrum {n : ℕ} {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hbf : HasBitFlipSymmetry Q) :
    {E : ℝ | ∃ y : Fin n → Bool, quboEnergy (reduceLastQubit Q) y = E} =
      {E : ℝ | ∃ x : Fin (n + 1) → Bool, quboEnergy Q x = E} := by
  ext E
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨Fin.snoc (α := fun _ ↦ Bool) y false, (quboEnergy_reduceLastQubit Q y).symm⟩
  · rintro ⟨x, rfl⟩
    by_cases hlast : x (Fin.last n) = false
    · refine ⟨fun i ↦ x i.castSucc, ?_⟩
      rw [quboEnergy_reduceLastQubit]
      congr 1
      funext k
      refine Fin.lastCases ?_ (fun i ↦ by simp) k
      simp [hlast]
    · have htrue : x (Fin.last n) = true := by
        cases hx : x (Fin.last n)
        · exact absurd hx hlast
        · rfl
      refine ⟨fun i ↦ !(x i.castSucc), ?_⟩
      rw [quboEnergy_reduceLastQubit, ← (hasBitFlipSymmetry_iff.mp hbf) x]
      congr 1
      funext k
      refine Fin.lastCases ?_ (fun i ↦ by simp) k
      simp [htrue]

/-- Under bit-flip symmetry, a reduced solution `y` is optimal for `reduceLastQubit Q` iff
`Fin.snoc y false` is optimal for `Q` (Section III.A, `main.tex:187`). -/
theorem reduceLastQubit_preserves_optimal {n : ℕ} {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hbf : HasBitFlipSymmetry Q) (y : Fin n → Bool) :
    IsOptimalSolution (reduceLastQubit Q) y ↔
      IsOptimalSolution Q (Fin.snoc (α := fun _ ↦ Bool) y false) := by
  rw [isOptimalSolution_iff, isOptimalSolution_iff]
  constructor
  · intro hopt x
    have hmem : quboEnergy Q x ∈
        {E : ℝ | ∃ y' : Fin n → Bool, quboEnergy (reduceLastQubit Q) y' = E} := by
      rw [reduceLastQubit_preserves_spectrum hbf]
      exact ⟨x, rfl⟩
    obtain ⟨y', hy'⟩ := hmem
    rw [← quboEnergy_reduceLastQubit, ← hy']
    exact hopt y'
  · intro hopt y'
    rw [quboEnergy_reduceLastQubit, quboEnergy_reduceLastQubit]
    exact hopt (Fin.snoc (α := fun _ ↦ Bool) y' false)

/-- Qubit-permutation symmetry of `(i, j)` in a symmetric QUBO matrix `Q` implies
`H(x^{(i=1, j=0)}) = H(x^{(i=0, j=1)})` for every `x` (Section III.B, `main.tex:194-195`). -/
theorem quboEnergy_swap_of_isQubitPermSymmetric {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {i j : Fin n} (hij : i ≠ j) (hsym : IsQubitPermSymmetric Q i j)
    (x : Fin n → Bool) :
    quboEnergy Q (setPair x i j true false) = quboEnergy Q (setPair x i j false true) := by
  have h1 := quboEnergy_setPair_true_false_sub hQ x hij
  have h2 := quboEnergy_setPair_false_true_sub hQ x hij
  have hall := isQubitPermSymmetric_iff.mp hsym
  have hdiag : Q i i = Q j j := by
    have hi := hall i
    have hj := hall j
    have hji : Q j i = Q i j := hQ.apply i j
    linarith
  have hsum :
      (∑ k ∈ (Finset.univ.erase i).erase j, Q i k * boolToReal (x k)) =
      ∑ k ∈ (Finset.univ.erase i).erase j, Q j k * boolToReal (x k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hall k]
  linarith

/-- Symmetric QUBO matrix for the Maximum Clique problem on a simple graph `G` with penalty `A`
(Section II.C, `main.tex:120` and Section IV.A, `main.tex:310`):
diagonal entries are `-1`, non-edges `(i, j) ∈ Ē` carry weight `A`, and edges carry weight `0`. -/
def maxCliqueQubo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -1 else if G.Adj i j then 0 else A

/-- `maxCliqueQubo G A` is symmetric. -/
theorem maxCliqueQubo_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : ℝ) :
    (maxCliqueQubo G A).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, maxCliqueQubo, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, G.adj_comm]

/-- Entry evaluation lemma for `maxCliqueQubo`. -/
theorem maxCliqueQubo_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (A : ℝ)
    (i j : Fin n) :
    maxCliqueQubo G A i j = if i = j then -1 else if G.Adj i j then 0 else A := by rfl

/-- The QUBO Hamiltonian of `maxCliqueQubo G A` matches Section II.C (`main.tex:120`):
`H(x) = ∑_i (-x_i) + A * ∑_{i < j, ¬ G.Adj i j} x_i x_j`. -/
theorem quboEnergy_maxCliqueQubo {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (A : ℝ) (x : Fin n → Bool) :
    quboEnergy (maxCliqueQubo G A) x =
      (∑ i : Fin n, -boolToReal (x i)) +
        A * ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ ¬G.Adj i j then boolToReal (x i) * boolToReal (x j) else 0 := by
  rw [quboEnergy_eq_diag_add_offDiag]
  have hdiag :
      (∑ i : Fin n, boolToReal (x i) * maxCliqueQubo G A i i) =
      ∑ i : Fin n, -boolToReal (x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [maxCliqueQubo_apply]
  have hoff :
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then boolToReal (x i) * boolToReal (x j) * maxCliqueQubo G A i j else 0) =
      A * ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ ¬G.Adj i j then boolToReal (x i) * boolToReal (x j) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hlt : i < j
    · have hne : i ≠ j := ne_of_lt hlt
      by_cases hadj : G.Adj i j
      · simp [hlt, hadj, maxCliqueQubo_apply, hne]
      · simp only [hlt, hadj, not_false_eq_true, and_self, ↓reduceIte, maxCliqueQubo_apply, hne]
        ring
    · simp [hlt]
  rw [hdiag, hoff]

/-- For penalty `A > 2`, every pair of distinct non-adjacent vertices is conflicting in
`maxCliqueQubo G A`. -/
theorem maxCliqueQubo_isConflicting_of_not_adj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {A : ℝ} (hA : 2 < A) {i j : Fin n} (hij : i ≠ j) (hnadj : ¬G.Adj i j) :
    IsConflicting (maxCliqueQubo G A) i j := by
  have hsym := maxCliqueQubo_isSymm G A
  rw [isConflicting_iff]
  refine ⟨hij, fun x ↦ ?_⟩
  have hni : ∀ k ∈ (Finset.univ.erase i).erase j,
      0 ≤ maxCliqueQubo G A i k * boolToReal (x k) := by
    intro k hk
    have hki : i ≠ k := ((Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1).symm
    simp only [maxCliqueQubo_apply, hki, ↓reduceIte]
    split_ifs
    · simp
    · exact mul_nonneg (by linarith) (boolToReal_nonneg _)
  have hnj : ∀ k ∈ (Finset.univ.erase i).erase j,
      0 ≤ maxCliqueQubo G A j k * boolToReal (x k) := by
    intro k hk
    have hkj : j ≠ k := ((Finset.mem_erase.mp hk).1).symm
    simp only [maxCliqueQubo_apply, hkj, ↓reduceIte]
    split_ifs
    · simp
    · exact mul_nonneg (by linarith) (boolToReal_nonneg _)
  have hs1 := quboEnergy_setPair_true_true_sub_true_false hsym x hij
  have hs2 := quboEnergy_setPair_true_true_sub_false_true hsym x hij
  have hs3 := quboEnergy_setPair_true_true_sub_false_false hsym x hij
  have hsum_i : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j,
      maxCliqueQubo G A i k * boolToReal (x k) := Finset.sum_nonneg hni
  have hsum_j : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j,
      maxCliqueQubo G A j k * boolToReal (x k) := Finset.sum_nonneg hnj
  have hsum_ij : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j,
      (maxCliqueQubo G A i k + maxCliqueQubo G A j k) * boolToReal (x k) := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    have hi := hni k hk
    have hj := hnj k hk
    linarith
  have hii : maxCliqueQubo G A i i = -1 := by simp [maxCliqueQubo_apply]
  have hjj : maxCliqueQubo G A j j = -1 := by simp [maxCliqueQubo_apply]
  have hij_val : maxCliqueQubo G A i j = A := by simp [maxCliqueQubo_apply, hij, hnadj]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- For penalty `A > 1`, every optimal solution `x` of `maxCliqueQubo G A` defines a clique in
`G` of maximum cardinality (Section II.C, `main.tex:120-123`). -/
theorem maxCliqueQubo_optimal_isClique {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {A : ℝ} (hA : 1 < A) {x : Fin n → Bool} (hopt : IsOptimalSolution (maxCliqueQubo G A) x) :
    G.IsClique {v : Fin n | x v = true} ∧
      ∀ s : Finset (Fin n), G.IsClique (s : Set (Fin n)) →
        s.card ≤ (Finset.univ.filter (fun v : Fin n ↦ x v = true)).card := by
  have hsym := maxCliqueQubo_isSymm G A
  have hclique : G.IsClique {v : Fin n | x v = true} := by
    intro u hu v hv huv
    by_contra hnadj
    have hdiff := quboEnergy_setBit_true_sub_false hsym x u
    have hset_true : setBit x u true = x := by
      funext k
      by_cases hku : k = u
      · subst hku; simpa [setBit_self] using hu.symm
      · simp [setBit_of_ne _ _ hku]
    have hopt_le : quboEnergy (maxCliqueQubo G A) x ≤
        quboEnergy (maxCliqueQubo G A) (setBit x u false) :=
      (isOptimalSolution_iff.mp hopt) (setBit x u false)
    rw [hset_true] at hdiff
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    have hxv : x v = true := Set.mem_ofPred_eq.mp hv
    have hterm_ge : A ≤ ∑ k ∈ Finset.univ.erase u,
        maxCliqueQubo G A u k * boolToReal (x k) := by
      have hv_eq : maxCliqueQubo G A u v * boolToReal (x v) = A := by
        simp [maxCliqueQubo_apply, huv, hnadj, hxv]
      calc
        A = maxCliqueQubo G A u v * boolToReal (x v) := hv_eq.symm
        _ ≤ ∑ k ∈ Finset.univ.erase u, maxCliqueQubo G A u k * boolToReal (x k) := by
          refine Finset.single_le_sum
            (f := fun k ↦ maxCliqueQubo G A u k * boolToReal (x k)) ?_ hv_mem
          intro k hk
          have huk : u ≠ k := (Finset.mem_erase.mp hk).1.symm
          simp only [maxCliqueQubo_apply, huk, ↓reduceIte]
          split_ifs
          · simp
          · exact mul_nonneg (by linarith) (boolToReal_nonneg _)
    have huu : maxCliqueQubo G A u u = -1 := by simp [maxCliqueQubo_apply]
    linarith
  refine ⟨hclique, fun s hs ↦ ?_⟩
  let y : Fin n → Bool := fun v ↦ decide (v ∈ s)
  have hEx : quboEnergy (maxCliqueQubo G A) x =
      -((Finset.univ.filter (fun v : Fin n ↦ x v = true)).card : ℝ) := by
    rw [quboEnergy_maxCliqueQubo]
    have hpen : (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ ¬G.Adj i j then boolToReal (x i) * boolToReal (x j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h
      · cases hxi : x i
        · simp
        · cases hxj : x j
          · simp
          · exact absurd (hclique hxi hxj (ne_of_lt h.1)) h.2
      · rfl
    rw [hpen, mul_zero, add_zero]
    have hsum : (∑ i : Fin n, -boolToReal (x i)) =
        -((Finset.univ.filter (fun v : Fin n ↦ x v = true)).card : ℝ) := by
      rw [Finset.sum_neg_distrib, neg_inj]
      calc
        (∑ i : Fin n, boolToReal (x i)) =
            ∑ i : Fin n, if x i = true then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ by cases x i <;> simp
        _ = ((Finset.univ.filter (fun v : Fin n ↦ x v = true)).card : ℝ) := by
          simp
    exact hsum
  have hEy : quboEnergy (maxCliqueQubo G A) y = -(s.card : ℝ) := by
    rw [quboEnergy_maxCliqueQubo]
    have hpen : (∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ ¬G.Adj i j then boolToReal (y i) * boolToReal (y j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with h
      · by_cases hi : i ∈ s
        · by_cases hj : j ∈ s
          · exact absurd (hs hi hj (ne_of_lt h.1)) h.2
          · simp [y, hj]
        · simp [y, hi]
      · rfl
    rw [hpen, mul_zero, add_zero, Finset.sum_neg_distrib, neg_inj]
    calc
      (∑ i : Fin n, boolToReal (y i)) = ∑ i : Fin n, if i ∈ s then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ s <;> simp [y, hi]
      _ = (s.card : ℝ) := by simp
  have hle := (isOptimalSolution_iff.mp hopt) y
  rw [hEx, hEy] at hle
  have hcard_real :
      (s.card : ℝ) ≤ ((Finset.univ.filter (fun v : Fin n ↦ x v = true)).card : ℝ) := by
    linarith
  exact_mod_cast hcard_real

end Papers.arxiv_2411_08824
