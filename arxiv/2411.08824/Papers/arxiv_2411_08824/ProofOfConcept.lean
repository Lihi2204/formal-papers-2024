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

public import Papers.arxiv_2411_08824.Correctness
public import Papers.arxiv_2411_08824.Symmetries
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof-of-Concept Example, Table I, Figure 2, and Non-Vacuity Witnesses

Formal verification of the 6-qubit Maximum Clique proof-of-concept example from Sections IV.A
and IV.C (`main.tex:298-350, 391-395`), Table I (`main.tex:325-347`), and Figure 2
(`main.tex:315-323`) of
*Reducing QAOA Circuit Depth by Factoring out Semi-Symmetries* (`arXiv:2411.08824`), together
with joint non-vacuity witnesses for the main theorems and the compiling counterexample for
Algorithm 1 line 270 (`Q_{i,j} = 2 * z` vs `Q_{i,j} + 2 * z`).

## Main definitions

* `Papers.arxiv_2411_08824.pocGraph`: the 6-vertex, 6-edge graph of Figure 1 (`main.tex:301`).
* `Papers.arxiv_2411_08824.pocMatrix`: the 6 × 6 Maximum Clique QUBO matrix of Table I (left)
  (`main.tex:327-334`).
* `Papers.arxiv_2411_08824.pocModMatrix`: the enhanced 7 × 7 QUBO matrix factoring out the
  semi-symmetry between qubits 2 and 5 (0-indexed `1` and `4`) into ancilla 7 (0-indexed `6`),
  matching Table I (right) at `z = 3` (`main.tex:337-345`).
* `Papers.arxiv_2411_08824.enhanceLiteralOverwrite`: literal overwrite variant setting
  `Q_{i,j} = 2 * z` (`main.tex:270`), used to verify the discrepancy with Table I and Figure 2.

## Main results

* `pocMatrix_couplingCount` and `pocModMatrix_three_couplingCount`: coupling reduction from `9`
  to `8` (`main.tex:313`).
* `pocMatrix_unique_semiSymmetry` and `pocMatrix_getMostSymPair`: `(1, 4)` with
  `syms = {0, 2, 5}` is the unique semi-symmetry of `pocMatrix`.
* `pocModMatrix_three_table1_right`: verifies every upper-triangular entry of Table I (right).
* `poc_z3_invalid_decreases`, `poc_z3_preserves_global_optimum`, and
  `poc_z9_preserves_all_energies`: complete verification of the `z = 3` and `z = 9` energy
  landscapes (Figure 2 caption, `main.tex:321`, and Section IV.C, `main.tex:391-395`).
* `headline_nonvacuity_witness`: unconditional non-degenerate joint-hypothesis witness.
* `literal_overwrite_counterexample`: counterexample for Algorithm 1 line `main.tex:270`.
-/

public section

namespace Papers.arxiv_2411_08824

open Matrix

/-- Edge relation of the 6-vertex graph in Figure 1 (0-indexed `0..5` corresponding to
1-indexed vertices `1..6`, whose 9 non-edges appear as entries `3` in Table I left,
`main.tex:327-334`). -/
def pocAdj (u v : Fin 6) : Bool :=
  (u = 0 && v = 2) || (u = 2 && v = 0) ||
  (u = 0 && v = 3) || (u = 3 && v = 0) ||
  (u = 0 && v = 5) || (u = 5 && v = 0) ||
  (u = 1 && v = 3) || (u = 3 && v = 1) ||
  (u = 2 && v = 5) || (u = 5 && v = 2) ||
  (u = 3 && v = 4) || (u = 4 && v = 3)

/-- The 6-vertex, 6-edge simple graph of Figure 1 (`main.tex:301-305`). -/
def pocGraph : SimpleGraph (Fin 6) where
  Adj u v := pocAdj u v = true
  symm := ⟨by
    intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [pocAdj]⟩
  loopless := ⟨by
    intro u h
    fin_cases u <;> simp [pocAdj] at h⟩

/-- Decidable adjacency instance for `pocGraph`. -/
instance instDecidableRelPocGraphAdj : DecidableRel pocGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (pocAdj u v = true))

/-- The 6 × 6 Maximum Clique QUBO matrix of Table I (left) (`main.tex:327-334`), with penalty
`A = 3` (`main.tex:310`). -/
def pocMatrix : Matrix (Fin 6) (Fin 6) ℝ :=
  maxCliqueQubo pocGraph 3

/-- The enhanced 7 × 7 QUBO matrix factoring out the semi-symmetry between qubits `1` and `4`
(1-indexed `2` and `5`) with common couplings `{0, 2, 5}` (1-indexed `{1, 3, 6}`) and penalty `z`
(Table I right at `z = 3`, `main.tex:337-345`). -/
def pocModMatrix (z : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  enhance pocMatrix 1 4 ({0, 2, 5} : Finset (Fin 6)) z

/-- `pocMatrix` is symmetric. -/
theorem pocMatrix_isSymm : pocMatrix.IsSymm :=
  maxCliqueQubo_isSymm pocGraph 3

/-- Every off-diagonal entry of `pocMatrix` is nonnegative. -/
theorem pocMatrix_nonneg_offDiag : ∀ u v : Fin 6, u ≠ v → 0 ≤ pocMatrix u v := by
  intro u v huv
  simp only [pocMatrix, maxCliqueQubo_apply, huv, ↓reduceIte]
  split_ifs <;> norm_num

private def pocMatrixInt (u v : Fin 6) : ℤ :=
  if u = v then -1 else if pocAdj u v then 0 else 3

private lemma pocMatrix_eq_intCast (u v : Fin 6) :
    pocMatrix u v = (pocMatrixInt u v : ℝ) := by
  unfold pocMatrix
  rw [maxCliqueQubo_apply]
  simp only [pocMatrixInt, pocGraph]
  by_cases h1 : u = v
  · simp [h1]
  · by_cases h2 : pocAdj u v = true <;> simp [h1, h2]

/-- `pocMatrix` has exactly `9` nonzero off-diagonal couplings (`main.tex:313`). -/
theorem pocMatrix_couplingCount : couplingCount pocMatrix = 9 := by
  classical
  rw [couplingCount_eq_card]
  have hfilter :
      (Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2 ∧ pocMatrix p.1 p.2 ≠ 0)) =
      Finset.univ.filter (fun p : Fin 6 × Fin 6 ↦ p.1 < p.2 ∧ pocMatrixInt p.1 p.2 ≠ 0) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pocMatrix_eq_intCast]
    exact and_congr_right fun _ ↦ Int.cast_ne_zero
  rw [hfilter]
  decide

/-- The common nonzero couplings of qubits `1` and `4` (1-indexed `2` and `5`) in `pocMatrix`
are `{0, 2, 5}` (1-indexed `{1, 3, 6}`, `main.tex:313`). -/
theorem pocMatrix_commonCouplings_1_4 :
    commonCouplings pocMatrix 1 4 = ({0, 2, 5} : Finset (Fin 6)) := by
  ext k
  rw [mem_commonCouplings]
  simp only [pocMatrix_eq_intCast, Finset.mem_insert, Finset.mem_singleton]
  fin_cases k <;> simp [pocMatrixInt, pocAdj]

/-- Qubits `1` and `4` (1-indexed `2` and `5`) are semi-symmetric in `pocMatrix`. -/
theorem pocMatrix_isSemiSymmetric_1_4 : IsSemiSymmetric pocMatrix 1 4 := by
  rw [isSemiSymmetric_iff_card_commonCouplings, pocMatrix_commonCouplings_1_4]
  refine ⟨maxCliqueQubo_isConflicting_of_not_adj pocGraph (by norm_num) (by decide)
    (by simp [pocGraph, pocAdj]), by decide⟩

/-- `(1, 4)` (1-indexed `(2, 5)`) is the unique ordered pair `i < j` with a semi-symmetry in
`pocMatrix`. -/
theorem pocMatrix_unique_semiSymmetry (i j : Fin 6) (hlt : i < j) :
    IsSemiSymmetric pocMatrix i j ↔ i = 1 ∧ j = 4 := by
  constructor
  · intro hsemi
    rw [isSemiSymmetric_iff_card_commonCouplings] at hsemi
    have hconf : IsConflicting pocMatrix i j := hsemi.1
    have hcard : 3 ≤ (commonCouplings pocMatrix i j).card := hsemi.2
    -- Conflicting implies non-adjacent (`pocAdj i j = false`)
    have hnadj : pocAdj i j = false := by
      by_contra hadj
      have hadj_t : pocAdj i j = true := by cases h : pocAdj i j <;> simp_all
      have h1 := ((isConflicting_iff.mp hconf).2 (fun _ ↦ false)).1
      have hs := quboEnergy_setPair_true_true_sub_true_false pocMatrix_isSymm
        (fun _ ↦ false) (ne_of_lt hlt)
      have hjj : pocMatrix j j = -1 := by
        rw [pocMatrix_eq_intCast]; simp [pocMatrixInt]
      have hij0 : pocMatrix i j = 0 := by
        rw [pocMatrix_eq_intCast]; simp [pocMatrixInt, ne_of_lt hlt, hadj_t]
      simp only [boolToReal_false, mul_zero, Finset.sum_const_zero, add_zero] at hs
      linarith
    have hcc_eq : commonCouplings pocMatrix i j =
        Finset.univ.filter (fun k : Fin 6 ↦
          k ≠ i ∧ k ≠ j ∧ pocMatrixInt i k = pocMatrixInt j k ∧ pocMatrixInt i k ≠ 0) := by
      ext k
      rw [mem_commonCouplings]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, pocMatrix_eq_intCast,
        Int.cast_inj, Int.cast_ne_zero]
    rw [hcc_eq] at hcard
    have hdec : ∀ i j : Fin 6, i < j → pocAdj i j = false →
        3 ≤ (Finset.univ.filter (fun k : Fin 6 ↦
          k ≠ i ∧ k ≠ j ∧ pocMatrixInt i k = pocMatrixInt j k ∧ pocMatrixInt i k ≠ 0)).card →
        i = 1 ∧ j = 4 := by decide
    exact hdec i j hlt hnadj hcard
  · rintro ⟨rfl, rfl⟩
    exact pocMatrix_isSemiSymmetric_1_4

/-- On `pocMatrix`, `getMostSymPair` selects `(1, 4, {0, 2, 5})`. -/
theorem pocMatrix_getMostSymPair :
    getMostSymPair pocMatrix = some (1, 4, ({0, 2, 5} : Finset (Fin 6))) := by
  have h14_conf : (1, 4) ∈ conflictPairs pocMatrix := by
    rw [mem_conflictPairs]
    have hneg : ∀ u : Fin 6, negRowSum pocMatrix u = -1 := by
      intro u
      classical
      rw [negRowSum_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hrest : ∑ k ∈ Finset.univ.erase u,
          (if pocMatrix u k < 0 then pocMatrix u k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hge : 0 ≤ pocMatrix u k :=
          pocMatrix_nonneg_offDiag u k (Finset.mem_erase.mp hk).1.symm
        simp [not_lt.mpr hge]
      rw [hrest, add_zero]
      simp [pocMatrix, maxCliqueQubo_apply]
    rw [hneg 1, hneg 4]
    refine ⟨by decide, ?_⟩
    simp [pocMatrix, maxCliqueQubo_apply, pocGraph, pocAdj]
    norm_num
  cases h : getMostSymPair pocMatrix with
  | none =>
    have hlt := getMostSymPair_none_spec h (1, 4) h14_conf
    rw [pocMatrix_commonCouplings_1_4] at hlt
    simp at hlt
  | some triple =>
    rcases triple with ⟨i, j, syms⟩
    obtain ⟨hconf, rfl, hcard, _⟩ := getMostSymPair_some_spec h
    have hsemi : IsSemiSymmetric pocMatrix i j :=
      (isSemiSymmetric_iff_card_commonCouplings pocMatrix i j).mpr
        ⟨mem_conflictPairs_isConflicting pocMatrix_isSymm hconf, hcard⟩
    obtain ⟨rfl, rfl⟩ :=
      (pocMatrix_unique_semiSymmetry i j (mem_conflictPairs.mp hconf).1).mp hsemi
    rw [pocMatrix_commonCouplings_1_4]

/-- `pocModMatrix 3` has exactly `8` nonzero off-diagonal couplings (`main.tex:313`:
"7 qubits but only 8 couplings"). -/
theorem pocModMatrix_three_couplingCount : couplingCount (pocModMatrix 3) = 8 := by
  have h := couplingCount_enhance pocMatrix_isSymm (i := 1) (j := 4)
    (syms := ({0, 2, 5} : Finset (Fin 6))) (z := 3) (by decide) (by decide) (by decide)
    (fun k hk ↦ by
      have hm := mem_commonCouplings.mp (pocMatrix_commonCouplings_1_4.symm ▸ hk)
      exact ⟨hm.2.2.1, hm.2.2.2⟩)
    (by norm_num)
    (by simp [pocMatrix, maxCliqueQubo_apply, pocGraph, pocAdj])
    (by simp [pocMatrix, maxCliqueQubo_apply, pocGraph, pocAdj]; norm_num)
  rw [pocMatrix_couplingCount] at h
  have hcard : ({0, 2, 5} : Finset (Fin 6)).card = 3 := by decide
  change couplingCount (pocModMatrix 3) + ({0, 2, 5} : Finset (Fin 6)).card = 9 + 2 at h
  omega

/-- Verification that every upper-triangular entry of `pocModMatrix 3` matches Table I (right)
(`main.tex:337-345`, 0-indexed rows `0..6` corresponding to 1-indexed rows `1..7`). -/
theorem pocModMatrix_three_table1_right :
    let M := pocModMatrix 3
    -- Row 1 (index 0): [-1, 0, 0, 0, 0, 0, 3]
    (M 0 0 = -1 ∧ M 0 1 = 0 ∧ M 0 2 = 0 ∧ M 0 3 = 0 ∧ M 0 4 = 0 ∧ M 0 5 = 0 ∧ M 0 6 = 3) ∧
    -- Row 2 (index 1): [., 2, 0, 0, 9, 0, -6]
    (M 1 1 = 2 ∧ M 1 2 = 0 ∧ M 1 3 = 0 ∧ M 1 4 = 9 ∧ M 1 5 = 0 ∧ M 1 6 = -6) ∧
    -- Row 3 (index 2): [., ., -1, 3, 0, 0, 3]
    (M 2 2 = -1 ∧ M 2 3 = 3 ∧ M 2 4 = 0 ∧ M 2 5 = 0 ∧ M 2 6 = 3) ∧
    -- Row 4 (index 3): [., ., ., -1, 0, 3, 0]
    (M 3 3 = -1 ∧ M 3 4 = 0 ∧ M 3 5 = 3 ∧ M 3 6 = 0) ∧
    -- Row 5 (index 4): [., ., ., ., 2, 0, -6]
    (M 4 4 = 2 ∧ M 4 5 = 0 ∧ M 4 6 = -6) ∧
    -- Row 6 (index 5): [., ., ., ., ., -1, 3]
    (M 5 5 = -1 ∧ M 5 6 = 3) ∧
    -- Row 7 (index 6): [., ., ., ., ., ., 3]
    (M 6 6 = 3) := by
  dsimp only [pocModMatrix]
  have hcast : ∀ a : Fin 6, (a.castSucc : Fin 7) = ⟨a.val, by omega⟩ := fun _ ↦ rfl
  have hlast : (6 : Fin 7) = Fin.last 6 := rfl
  have hcs0 : (0 : Fin 7) = (0 : Fin 6).castSucc := rfl
  have hcs1 : (1 : Fin 7) = (1 : Fin 6).castSucc := rfl
  have hcs2 : (2 : Fin 7) = (2 : Fin 6).castSucc := rfl
  have hcs3 : (3 : Fin 7) = (3 : Fin 6).castSucc := rfl
  have hcs4 : (4 : Fin 7) = (4 : Fin 6).castSucc := rfl
  have hcs5 : (5 : Fin 7) = (5 : Fin 6).castSucc := rfl
  simp only [hlast, hcs0, hcs1, hcs2, hcs3, hcs4, hcs5,
    enhance_castSucc_castSucc, enhance_castSucc_last, enhance_last_last,
    pocMatrix_eq_intCast, Finset.mem_insert, Finset.mem_singleton]
  norm_num [pocMatrixInt, pocAdj]

/-! ### Exact Energy Landscape Verification (Section IV.C & Figure 2, `z = 3` and `z = 9`) -/

private def boolToInt (b : Bool) : ℤ := if b then 1 else 0

private lemma boolToReal_eq_intCast (b : Bool) : boolToReal b = (boolToInt b : ℝ) := by
  cases b <;> simp [boolToInt]

private def pocEnergyInt (x : Fin 6 → Bool) : ℤ :=
  ∑ i : Fin 6, ∑ j ∈ Finset.univ.filter (fun j : Fin 6 ↦ i ≤ j),
    boolToInt (x i) * boolToInt (x j) * pocMatrixInt i j

private lemma quboEnergy_pocMatrix_eq_intCast (x : Fin 6 → Bool) :
    quboEnergy pocMatrix x = (pocEnergyInt x : ℝ) := by
  rw [quboEnergy_eq_sum_ite]
  unfold pocEnergyInt
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [boolToReal_eq_intCast, boolToReal_eq_intCast, pocMatrix_eq_intCast]
  · simp

private def pocModEnergyInt (z : ℤ) (x : Fin 6 → Bool) (b : Bool) : ℤ :=
  pocEnergyInt x +
    z * (boolToInt (x 1) + boolToInt (x 4) - boolToInt b) ^ 2 +
    (boolToInt b - boolToInt (x 1) - boolToInt (x 4)) *
      (3 * boolToInt (x 0) + 3 * boolToInt (x 2) + 3 * boolToInt (x 5))

private lemma quboEnergy_pocModMatrix_eq_intCast (z : ℤ) (x : Fin 6 → Bool) (b : Bool) :
    quboEnergy (pocModMatrix (z : ℝ)) (Fin.snoc (α := fun _ ↦ Bool) x b) =
      (pocModEnergyInt z x b : ℝ) := by
  unfold pocModMatrix
  rw [quboEnergy_enhance pocMatrix_isSymm (by decide) (by decide) (by decide)
    (fun k hk ↦ (mem_commonCouplings.mp (pocMatrix_commonCouplings_1_4.symm ▸ hk)).2.2.1)]
  rw [quboEnergy_pocMatrix_eq_intCast]
  have hsum :
      (∑ k ∈ ({0, 2, 5} : Finset (Fin 6)), pocMatrix 1 k * boolToReal (x k)) =
      (3 * boolToInt (x 0) + 3 * boolToInt (x 2) + 3 * boolToInt (x 5) : ℤ) := by
    simp only [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({2, 5} : Finset (Fin 6))),
      Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({5} : Finset (Fin 6))),
      Finset.sum_singleton, pocMatrix_eq_intCast, boolToReal_eq_intCast]
    push_cast
    norm_num [pocMatrixInt, pocAdj]
    ring
  rw [hsum, boolToReal_eq_intCast, boolToReal_eq_intCast, boolToReal_eq_intCast]
  unfold pocModEnergyInt
  push_cast
  ring

/-- The unique global optimal solution `x* = (1, 0, 1, 0, 0, 1)` (the 3-clique `{1, 3, 6}` of
Figure 1) for `pocMatrix`, with energy `-3`. -/
def pocOptVec : Fin 6 → Bool :=
  ![true, false, true, false, false, true]

/-- `pocOptVec` achieves energy `-3` on `pocMatrix`. -/
theorem quboEnergy_pocOptVec : quboEnergy pocMatrix pocOptVec = -3 := by
  rw [quboEnergy_pocMatrix_eq_intCast]
  have h : pocEnergyInt pocOptVec = -3 := by decide
  rw [h]
  norm_num

/-- `pocOptVec` is the unique global optimal solution of `pocMatrix`. -/
theorem poc_optimal_unique :
    IsOptimalSolution pocMatrix pocOptVec ∧
      ∀ x : Fin 6 → Bool, IsOptimalSolution pocMatrix x → x = pocOptVec := by
  have hall : ∀ x : Fin 6 → Bool, pocEnergyInt pocOptVec ≤ pocEnergyInt x := by decide
  have huniq : ∀ x : Fin 6 → Bool, pocEnergyInt x ≤ pocEnergyInt pocOptVec → x = pocOptVec := by
    decide
  have hopt : IsOptimalSolution pocMatrix pocOptVec := by
    rw [isOptimalSolution_iff]
    intro y
    rw [quboEnergy_pocMatrix_eq_intCast, quboEnergy_pocMatrix_eq_intCast]
    exact_mod_cast hall y
  refine ⟨hopt, fun x hx ↦ huniq x ?_⟩
  have hle := (isOptimalSolution_iff.mp hx) pocOptVec
  rw [quboEnergy_pocMatrix_eq_intCast, quboEnergy_pocMatrix_eq_intCast] at hle
  exact_mod_cast hle

/-- Figure 2 (`z = 3`, `main.tex:321`): at `z = 3`, the invalid vector
`x = (1, 1, 1, 0, 1, 1)` (violating conflicting qubits `2` and `5`) has strictly lower energy
in `pocModMatrix 3` (`10`) than in `pocMatrix` (`16`). -/
theorem poc_z3_invalid_decreases :
    let x : Fin 6 → Bool := ![true, true, true, false, true, true]
    x 1 = true ∧ x 4 = true ∧
      quboEnergy (pocModMatrix 3) (Fin.snoc (α := fun _ ↦ Bool) x true) = 10 ∧
      quboEnergy pocMatrix x = 16 ∧
      quboEnergy (pocModMatrix 3) (Fin.snoc (α := fun _ ↦ Bool) x true) <
        quboEnergy pocMatrix x := by
  let x : Fin 6 → Bool := ![true, true, true, false, true, true]
  have h1 : x 1 = true := rfl
  have h4 : x 4 = true := rfl
  have hEmod : quboEnergy (pocModMatrix 3) (Fin.snoc (α := fun _ ↦ Bool) x true) = 10 := by
    have h := quboEnergy_pocModMatrix_eq_intCast 3 x true
    norm_num at h
    rw [h]
    have hint : pocModEnergyInt 3 x true = 10 := by decide
    rw [hint]; norm_num
  have hEorig : quboEnergy pocMatrix x = 16 := by
    rw [quboEnergy_pocMatrix_eq_intCast]
    have hint : pocEnergyInt x = 16 := by decide
    rw [hint]; norm_num
  exact ⟨h1, h4, hEmod, hEorig, by linarith⟩

/-- Figure 2 (`z = 3`, `main.tex:321`): even at `z = 3`, `Fin.snoc pocOptVec false` (energy `-3`)
remains the unique global optimal solution of `pocModMatrix 3`. -/
theorem poc_z3_preserves_global_optimum :
    IsOptimalSolution (pocModMatrix 3) (Fin.snoc (α := fun _ ↦ Bool) pocOptVec false) ∧
      ∀ y : Fin 7 → Bool, IsOptimalSolution (pocModMatrix 3) y →
        y = Fin.snoc (α := fun _ ↦ Bool) pocOptVec false := by
  have hall : ∀ (x : Fin 6 → Bool) (b : Bool),
      pocModEnergyInt 3 pocOptVec false ≤ pocModEnergyInt 3 x b := by decide
  have huniq : ∀ (x : Fin 6 → Bool) (b : Bool),
      pocModEnergyInt 3 x b ≤ pocModEnergyInt 3 pocOptVec false →
        x = pocOptVec ∧ b = false := by decide
  have hcast3 : (3 : ℝ) = ((3 : ℤ) : ℝ) := by norm_num
  have hsplit : ∀ y : Fin 7 → Bool,
      y = Fin.snoc (α := fun _ ↦ Bool) (fun k ↦ y k.castSucc) (y (Fin.last 6)) := fun y ↦ by
    funext u
    exact Fin.lastCases (Fin.snoc_last (α := fun _ ↦ Bool) _ _).symm
      (fun k ↦ by simp) u
  have hopt :
      IsOptimalSolution (pocModMatrix 3) (Fin.snoc (α := fun _ ↦ Bool) pocOptVec false) := by
    rw [isOptimalSolution_iff]
    intro y
    rw [hsplit y, hcast3, quboEnergy_pocModMatrix_eq_intCast, quboEnergy_pocModMatrix_eq_intCast]
    exact_mod_cast hall (fun k ↦ y k.castSucc) (y (Fin.last 6))
  refine ⟨hopt, fun y hy ↦ ?_⟩
  have hle := (isOptimalSolution_iff.mp hy) (Fin.snoc (α := fun _ ↦ Bool) pocOptVec false)
  rw [hsplit y, hcast3, quboEnergy_pocModMatrix_eq_intCast,
    quboEnergy_pocModMatrix_eq_intCast] at hle
  obtain ⟨hx, hb⟩ := huniq (fun k ↦ y k.castSucc) (y (Fin.last 6)) (by exact_mod_cast hle)
  rw [hsplit y, hx, hb]

/-- Figure 2 (`z = 9`, `main.tex:321` & Section IV.C, `main.tex:394`):
at `z = 9 = ∑_{k ∈ {0, 2, 5}} |Q_{1, k}|`, every valid solution (`x 1 = false ∨ x 4 = false`)
has exact best-ancilla energy equal to `quboEnergy pocMatrix x`, and every solution (in
particular every invalid solution) has energy in `pocModMatrix 9` at least
`quboEnergy pocMatrix x`. -/
theorem poc_z9_preserves_all_energies :
    (∀ x : Fin 6 → Bool, IsValidForPair 1 4 x →
      min (quboEnergy (pocModMatrix 9) (Fin.snoc (α := fun _ ↦ Bool) x false))
          (quboEnergy (pocModMatrix 9) (Fin.snoc (α := fun _ ↦ Bool) x true)) =
        quboEnergy pocMatrix x) ∧
    (∀ (x : Fin 6 → Bool) (b : Bool),
      quboEnergy pocMatrix x ≤ quboEnergy (pocModMatrix 9) (Fin.snoc (α := fun _ ↦ Bool) x b)) := by
  have hz9 : ∑ k ∈ ({0, 2, 5} : Finset (Fin 6)), |pocMatrix 1 k| ≤ 9 := by
    simp only [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({2, 5} : Finset (Fin 6))),
      Finset.sum_insert (by decide : (2 : Fin 6) ∉ ({5} : Finset (Fin 6))),
      Finset.sum_singleton, pocMatrix_eq_intCast]
    norm_num [pocMatrixInt, pocAdj]
  have h := proposition_single_step pocMatrix_isSymm (i := 1) (j := 4)
    (syms := ({0, 2, 5} : Finset (Fin 6))) (by decide) (by decide) (by decide)
    (fun k hk ↦ (mem_commonCouplings.mp (pocMatrix_commonCouplings_1_4.symm ▸ hk)).2.2.1) hz9
  exact ⟨fun x hv ↦ (h.1 x hv).1, h.2⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Joint non-vacuity witness for the main theorems (`proposition_main`,
`factorSemiSymmetries_correct`, and `factorSemiSymmetries_preserves_valid_of_nonneg_offDiag`):
`pocMatrix` is a concrete 6-qubit symmetric Maximum Clique QUBO with nonnegative off-diagonal
couplings, positive `totalAbsWeight`, a genuine semi-symmetric conflicting pair `(1, 4)` with
`3` common couplings `{0, 2, 5}`, and `factorSemiSymmetries pocMatrix 1 (totalAbsWeight pocMatrix)`
adds `1` ancilla and reduces `couplingCount` from `9` to `8`. -/
theorem headline_nonvacuity_witness :
    pocMatrix.IsSymm ∧
    (∀ u v : Fin 6, u ≠ v → 0 ≤ pocMatrix u v) ∧
    0 < totalAbsWeight pocMatrix ∧
    IsSemiSymmetric pocMatrix 1 4 ∧
    (factorSemiSymmetries pocMatrix 1 (totalAbsWeight pocMatrix)).1 = 1 ∧
    couplingCount (factorSemiSymmetries pocMatrix 1 (totalAbsWeight pocMatrix)).2 = 8 := by
  have hz_pos : 0 < totalAbsWeight pocMatrix :=
    totalAbsWeight_pos_of_ne_zero pocMatrix_isSymm (i := 1) (j := 4) (by
      rw [pocMatrix_eq_intCast]; norm_num [pocMatrixInt, pocAdj])
  have hrun : factorSemiSymmetries pocMatrix 1 (totalAbsWeight pocMatrix) =
      ⟨1, pocModMatrix (totalAbsWeight pocMatrix)⟩ := by
    rw [factorSemiSymmetries_eq_factorLoop, factorLoop_succ, pocMatrix_getMostSymPair]
    simp [pocModMatrix]
  have hc8 : couplingCount (pocModMatrix (totalAbsWeight pocMatrix)) = 8 := by
    have h := couplingCount_enhance pocMatrix_isSymm (i := 1) (j := 4)
      (syms := ({0, 2, 5} : Finset (Fin 6))) (z := totalAbsWeight pocMatrix)
      (by decide) (by decide) (by decide)
      (fun k hk ↦ by
        have hm := mem_commonCouplings.mp (pocMatrix_commonCouplings_1_4.symm ▸ hk)
        exact ⟨hm.2.2.1, hm.2.2.2⟩)
      (ne_of_gt hz_pos)
      (by rw [pocMatrix_eq_intCast]; norm_num [pocMatrixInt, pocAdj])
      (by
        have h14 : pocMatrix 1 4 = 3 := by
          rw [pocMatrix_eq_intCast]; norm_num [pocMatrixInt, pocAdj]
        linarith)
    rw [pocMatrix_couplingCount] at h
    have hcard : ({0, 2, 5} : Finset (Fin 6)).card = 3 := by decide
    change couplingCount (pocModMatrix (totalAbsWeight pocMatrix)) +
      ({0, 2, 5} : Finset (Fin 6)).card = 9 + 2 at h
    omega
  refine ⟨pocMatrix_isSymm, pocMatrix_nonneg_offDiag, hz_pos, pocMatrix_isSemiSymmetric_1_4,
    ?_, ?_⟩
  · simp [hrun]
  · rw [hrun]; exact hc8

/-! ### Source-Note Counterexample for Algorithm 1 Line 270 -/

/-- Literal overwrite variant of `enhance` implementing Algorithm 1 line 270 (`main.tex:270`)
verbatim (`Q_{i,j} = 2 * z` instead of `Q_{i,j} = Q_{i,j} + 2 * z`). -/
def enhanceLiteralOverwrite {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n)
    (syms : Finset (Fin n)) (z : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun u v ↦
    Fin.lastCases
      (Fin.lastCases z
        (fun b ↦ if b = i ∨ b = j then -2 * z else if b ∈ syms then Q i b else 0) v)
      (fun a ↦
        Fin.lastCases
          (if a = i ∨ a = j then -2 * z else if a ∈ syms then Q i a else 0)
          (fun b ↦
            if a = i ∧ b = i then Q i i + z
            else if a = j ∧ b = j then Q j j + z
            else if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 2 * z
            else if (a = i ∧ b ∈ syms) ∨ (b = i ∧ a ∈ syms) ∨
                    (a = j ∧ b ∈ syms) ∨ (b = j ∧ a ∈ syms) then 0
            else Q a b)
          v)
      u

/-- Counterexample for Algorithm 1 line 270 (`Q_{i,j} = 2 * z`, `main.tex:270`):
on the paper's own Proof-of-Concept matrix `pocMatrix` (Table I left), literal overwriting
1. yields entry `(2, 5) = 6` at `z = 3`, contradicting Table I (right) (`main.tex:339`, where
   entry `(2, 5) = 9 = 3 + 2 * 3`), and
2. at `z = 9` (Figure 2 lower plot, `main.tex:321`), decreases the energy of the invalid vector
   `x = (1, 1, 1, 0, 1, 1)` with ancilla `x_a = 1` from `16` to `13`, contradicting the Figure 2
   claim and Proof Case 8 (`main.tex:383`). -/
theorem literal_overwrite_counterexample :
    let x : Fin 6 → Bool := ![true, true, true, false, true, true]
    enhanceLiteralOverwrite pocMatrix 1 4 ({0, 2, 5} : Finset (Fin 6)) 3 1 4 = 6 ∧
    pocModMatrix 3 1 4 = 9 ∧
    x 1 = true ∧ x 4 = true ∧
    quboEnergy (enhanceLiteralOverwrite pocMatrix 1 4 ({0, 2, 5} : Finset (Fin 6)) 9)
      (Fin.snoc (α := fun _ ↦ Bool) x true) = 13 ∧
    quboEnergy pocMatrix x = 16 ∧
    quboEnergy (enhanceLiteralOverwrite pocMatrix 1 4 ({0, 2, 5} : Finset (Fin 6)) 9)
      (Fin.snoc (α := fun _ ↦ Bool) x true) < quboEnergy pocMatrix x := by
  let x : Fin 6 → Bool := ![true, true, true, false, true, true]
  have hcs1 : (1 : Fin 7) = (1 : Fin 6).castSucc := rfl
  have hcs4 : (4 : Fin 7) = (4 : Fin 6).castSucc := rfl
  have hlit_14 : enhanceLiteralOverwrite pocMatrix 1 4 ({0, 2, 5} : Finset (Fin 6)) 3 1 4 = 6 := by
    rw [hcs1, hcs4]
    simp only [enhanceLiteralOverwrite, Matrix.of_apply, Fin.lastCases_castSucc]
    norm_num
  have hmod_14 : pocModMatrix 3 1 4 = 9 := (pocModMatrix_three_table1_right).2.1.2.2.2.1
  -- Relate quboEnergy of enhanceLiteralOverwrite to quboEnergy of enhance (differs only at (1, 4))
  have hdiff :
      quboEnergy (enhanceLiteralOverwrite pocMatrix 1 4 ({0, 2, 5} : Finset (Fin 6)) 9)
        (Fin.snoc (α := fun _ ↦ Bool) x true) =
      quboEnergy (pocModMatrix 9) (Fin.snoc (α := fun _ ↦ Bool) x true) - 3 := by
    let xm : Fin 7 → Bool := Fin.snoc (α := fun _ ↦ Bool) x true
    rw [quboEnergy_eq_sum_ite, quboEnergy_eq_sum_ite]
    have hsub :
        (∑ u : Fin 7, ∑ v : Fin 7,
          if u ≤ v then
            boolToReal (xm u) * boolToReal (xm v) *
              enhanceLiteralOverwrite pocMatrix 1 4 ({0, 2, 5} : Finset (Fin 6)) 9 u v
          else 0) -
        (∑ u : Fin 7, ∑ v : Fin 7,
          if u ≤ v then boolToReal (xm u) * boolToReal (xm v) * pocModMatrix 9 u v else 0) =
        -3 := by
      rw [← Finset.sum_sub_distrib]
      have hrow : ∀ u : Fin 7,
          (∑ v : Fin 7,
            if u ≤ v then
              boolToReal (xm u) * boolToReal (xm v) *
                enhanceLiteralOverwrite pocMatrix 1 4 ({0, 2, 5} : Finset (Fin 6)) 9 u v
            else 0) -
          (∑ v : Fin 7,
            if u ≤ v then boolToReal (xm u) * boolToReal (xm v) * pocModMatrix 9 u v else 0) =
          ∑ v : Fin 7,
            if u = 1 ∧ v = 4 then (-3 : ℝ) else 0 := fun u ↦ by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        have hpoint :
            enhanceLiteralOverwrite pocMatrix 1 4 ({0, 2, 5} : Finset (Fin 6)) 9 u v -
              pocModMatrix 9 u v =
            if (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) then -3 else 0 := by
          refine Fin.lastCases ?_ (fun a ↦ ?_) u <;> refine Fin.lastCases ?_ (fun b ↦ ?_) v
          · rw [pocModMatrix, enhance_last_last, enhanceLiteralOverwrite, Matrix.of_apply,
              Fin.lastCases_last, Fin.lastCases_last]
            simp
          · rw [pocModMatrix, enhance_last_castSucc, enhanceLiteralOverwrite, Matrix.of_apply,
              Fin.lastCases_last, Fin.lastCases_castSucc]
            simp
          · rw [pocModMatrix, enhance_castSucc_last, enhanceLiteralOverwrite, Matrix.of_apply,
              Fin.lastCases_castSucc, Fin.lastCases_last]
            simp
          · simp only [pocModMatrix, enhanceLiteralOverwrite, Matrix.of_apply,
              Fin.lastCases_castSucc, enhance_castSucc_castSucc]
            by_cases h1 : a = 1 ∧ b = 1
            · rcases h1 with ⟨rfl, rfl⟩; simp
            · by_cases h2 : a = 4 ∧ b = 4
              · rcases h2 with ⟨rfl, rfl⟩; simp
              · by_cases h3 : (a = 1 ∧ b = 4) ∨ (a = 4 ∧ b = 1)
                · simp only [h1, h2, h3, ↓reduceIte]
                  have hcond : (a.castSucc = (1 : Fin 7) ∧ b.castSucc = (4 : Fin 7)) ∨
                      (a.castSucc = (4 : Fin 7) ∧ b.castSucc = (1 : Fin 7)) := by
                    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact Or.inl ⟨rfl, rfl⟩
                    · exact Or.inr ⟨rfl, rfl⟩
                  simp only [hcond, ↓reduceIte]
                  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    (rw [pocMatrix_eq_intCast]; norm_num [pocMatrixInt, pocAdj])
                · have hcond : ¬((a.castSucc = (1 : Fin 7) ∧ b.castSucc = (4 : Fin 7)) ∨
                      (a.castSucc = (4 : Fin 7) ∧ b.castSucc = (1 : Fin 7))) := by
                    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
                    · exact h3 (Or.inl ⟨by ext; simpa using congrArg Fin.val ha,
                        by ext; simpa using congrArg Fin.val hb⟩)
                    · exact h3 (Or.inr ⟨by ext; simpa using congrArg Fin.val ha,
                        by ext; simpa using congrArg Fin.val hb⟩)
                  simp [h1, h2, h3, hcond]
        by_cases huv : u ≤ v
        · simp only [huv, ↓reduceIte]
          by_cases h14 : u = 1 ∧ v = 4
          · rcases h14 with ⟨rfl, rfl⟩
            have hxm1 : xm 1 = true := by rw [hcs1]; simp [xm, x]
            have hxm4 : xm 4 = true := by rw [hcs4]; simp [xm, x]
            simp only [and_self, true_or, ↓reduceIte] at hpoint ⊢
            rw [hxm1, hxm4, boolToReal_true]
            linarith
          · have hnot : ¬((u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)) := by
              rintro (h | ⟨rfl, rfl⟩)
              · exact h14 h
              · exact absurd huv (by decide)
            simp only [hnot, ↓reduceIte] at hpoint
            simp only [h14, ↓reduceIte]
            have heq : enhanceLiteralOverwrite pocMatrix 1 4 ({0, 2, 5} : Finset (Fin 6)) 9 u v =
                pocModMatrix 9 u v := by linarith
            rw [heq, sub_self]
        · have hnot14 : ¬(u = 1 ∧ v = 4) := by
            rintro ⟨rfl, rfl⟩; exact huv (by decide)
          simp [huv, hnot14]
      simp_rw [hrow]
      rw [Fin.sum_univ_seven]
      simp
    linarith
  have hE9 : quboEnergy (pocModMatrix 9) (Fin.snoc (α := fun _ ↦ Bool) x true) = 16 := by
    have h := quboEnergy_pocModMatrix_eq_intCast 9 x true
    norm_num at h
    rw [h]
    have hint : pocModEnergyInt 9 x true = 16 := by decide
    rw [hint]; norm_num
  have hEorig : quboEnergy pocMatrix x = 16 := by
    rw [quboEnergy_pocMatrix_eq_intCast]
    have hint : pocEnergyInt x = 16 := by decide
    rw [hint]; norm_num
  have hElit :
      quboEnergy (enhanceLiteralOverwrite pocMatrix 1 4 ({0, 2, 5} : Finset (Fin 6)) 9)
        (Fin.snoc (α := fun _ ↦ Bool) x true) = 13 := by linarith
  exact ⟨hlit_14, hmod_14, rfl, rfl, hElit, hEorig, by linarith⟩

end Papers.arxiv_2411_08824
