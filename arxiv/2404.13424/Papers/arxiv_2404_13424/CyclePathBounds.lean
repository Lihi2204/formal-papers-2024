module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somayeh Ashofteh, Moharram N. Iradmusa,
   "Derangement Representation of Graphs", arXiv:2404.13424, https://arxiv.org/abs/2404.13424v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Papers.arxiv_2404_13424.Defs
public import Papers.arxiv_2404_13424.GeneralBounds
public import Papers.arxiv_2404_13424.PathsCyclesCliques
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import PaperLib.Combinatorics.LatinSquare.Completion
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Cycle, Path, and Clique-Deletion Derangement Representation Bounds

This module formalizes derangement representation upper bounds for cycles, paths, and
clique-deleted complete graphs under standard Lean axioms: explicit idempotent Latin squares for
all positive orders `k ≠ 2`, the cycle upper bound `\mathrm{drn}(C_n) ≤ (n + 1) / 2 + 1` for all
`3 ≤ n` with `n ≠ 4` together with the `n = 4` counterexample `\mathrm{drn}(C_4) = 4`, the path
upper bound `\mathrm{drn}(P_n) ≤ (n + 1) / 2 + 1` for all `4 < n`, the clique-deleted complete
graph bound `\mathrm{drn}(K_n - K_r) ≤ \max(n, 2r)` for `1 < r < n`, and the explicit benchmark
representation arrays for `C_{10}`, `C_{11}`, `P_9`, and `P_{10}`.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2404_13424`:

* `IsIdempotentLatinSquare`, `isIdempotentLatinSquare_def`, `isIdempotentLatinSquare_iff`,
  `idempotentLatinSquare`, `isIdempotent_idempotentLatinSquare`,
  `not_exists_isIdempotentLatinSquare_two`, `IsDiagSurjectiveLatinSquare`,
  `exists_isIdempotentLatinSquare_iff_exists_isDiagSurjectiveLatinSquare`, and
  `not_exists_isDiagSurjectiveLatinSquare_two`: normalized and diagonal-surjective idempotent
  Latin-square predicates, symbol-relabeling equivalence, explicit construction on `Fin k` for all
  `1 ≤ k` with `k ≠ 2`, and nonexistence for `k = 2`.
* `c4DerangementMatrix`, `isDerangementMatrix_c4DerangementMatrix`,
  `derangementRepNum_cycleGraph_four`, `not_derangementRepNum_cycleGraph_four_le`,
  `derangementRepNum_cycleGraph_le`, `exampleC10Matrix`,
  `isDerangementMatrix_exampleC10Matrix`, `exampleC11Matrix`, and
  `isDerangementMatrix_exampleC11Matrix`: exact calculation `\mathrm{drn}(C_4) = 4`, upper bound
  `\mathrm{drn}(C_n) ≤ (n + 1) / 2 + 1` for `3 ≤ n` and `n ≠ 4`, and explicit arrays for `C_{10}`
  and `C_{11}`.
* `derangementRepNum_pathGraph_le`, `exampleP9Matrix`, `isDerangementMatrix_exampleP9Matrix`,
  `exampleP10Matrix`, and `isDerangementMatrix_exampleP10Matrix`: upper bound
  `\mathrm{drn}(P_n) ≤ (n + 1) / 2 + 1` for `4 < n` and explicit arrays for `P_9` and `P_{10}`.
* `isDerangementRepresentable_completeGraphMinus_top_max`,
  `isDerangementRepresentable_completeGraphMinus_top_of_two_mul_le`, and
  `derangementRepNum_completeGraphMinus_top_le`: upper bound `\mathrm{drn}(K_n - K_r) ≤ \max(n, 2r)`
  for `1 < r < n`.

## Source correspondence

* `arXiv:2404.13424v1`, Definition 21: `IsIdempotentLatinSquare`, `IsDiagSurjectiveLatinSquare`,
  `exists_isIdempotentLatinSquare_iff_exists_isDiagSurjectiveLatinSquare`,
  `idempotentLatinSquare`, `isIdempotent_idempotentLatinSquare`,
  `not_exists_isIdempotentLatinSquare_two`, `not_exists_isDiagSurjectiveLatinSquare_two`.
* `arXiv:2404.13424v1`, Theorem 22: `c4DerangementMatrix`,
  `isDerangementMatrix_c4DerangementMatrix`, `derangementRepNum_cycleGraph_four`,
  `not_derangementRepNum_cycleGraph_four_le`, `derangementRepNum_cycleGraph_le`.
* `arXiv:2404.13424v1`, Example 23: `exampleC10Matrix`, `isDerangementMatrix_exampleC10Matrix`,
  `exampleC11Matrix`, `isDerangementMatrix_exampleC11Matrix`.
* `arXiv:2404.13424v1`, Theorem 24: `derangementRepNum_pathGraph_le`.
* `arXiv:2404.13424v1`, Example 25: `exampleP9Matrix`, `isDerangementMatrix_exampleP9Matrix`,
  `exampleP10Matrix`, `isDerangementMatrix_exampleP10Matrix`.
* `arXiv:2404.13424v1`, Theorem 26:
  `isDerangementRepresentable_completeGraphMinus_top_max`,
  `isDerangementRepresentable_completeGraphMinus_top_of_two_mul_le`,
  `derangementRepNum_completeGraphMinus_top_le`.

## Formalization Notes

* In `arXiv:2404.13424v1`, Theorem 22 (, line 580), the inequality
  `\mathrm{drn}(C_n) ≤ \lceil n / 2 \rceil + 1` is stated for every integer `n ≥ 3`, and Case 1 of
  its proof (`n = 2k`) invokes an idempotent Latin square of order `k`. At `n = 4` (`k = 2`), no
  idempotent Latin square of order `2` exists, and `\mathrm{drn}(C_4) = 4 > 3 = \lceil 4 / 2 \rceil
  + 1` because `P_3` embeds as an induced subgraph of `C_4` with `\mathrm{drn}(P_3) = 4`
  (`derangementRepNum_cycleGraph_four`, `not_derangementRepNum_cycleGraph_four_le`). Adding the
  hypothesis `n ≠ 4` repairs the statement (`derangementRepNum_cycleGraph_le`).
* In Case 2 (`n = 2k + 1`, lines 616--646) of the proof of Theorem 22 in `arXiv:2404.13424v1`, row
  `W_0` disagrees with the first row of `L_0` (`v_2`) and agrees with all remaining rows of `L_0`
  and `L_1`, so `W_0` represents `v_1` and `W_1` represents `v_{2k+1}` (as in Example 23); for even
  `k ≥ 6`, `W_1` is chosen via an explicit off-diagonal transversal of the bordered idempotent Latin
  square of order `k`.
-/

@[expose] public section

namespace Papers.arxiv_2404_13424

/-! ### Idempotent Latin squares -/

section IdempotentLatinSquares

/-- A bundled Latin square `L : LatinSquare (Fin n)` is idempotent when `L i i = i` for every
`i : Fin n`. -/
def IsIdempotentLatinSquare {n : ℕ} (L : LatinSquare (Fin n)) : Prop :=
  ∀ i : Fin n, L i i = i

/-- Unfolding equation for `IsIdempotentLatinSquare`. -/
theorem isIdempotentLatinSquare_def {n : ℕ} (L : LatinSquare (Fin n)) :
    IsIdempotentLatinSquare L = ∀ i : Fin n, L i i = i :=
  rfl

/-- Characterization of `IsIdempotentLatinSquare` by diagonal entries. -/
@[simp, grind =]
theorem isIdempotentLatinSquare_iff {n : ℕ} {L : LatinSquare (Fin n)} :
    IsIdempotentLatinSquare L ↔ ∀ i : Fin n, L i i = i :=
  Iff.rfl

/-- Modular reduction on `[0, 3m)` by subtracting `m` or `2m`. -/
def modWrapTwo (m x : ℕ) : ℕ :=
  if x < m then x else if x < 2 * m then x - m else x - 2 * m

/-- Coordinate formula `(2j - r) mod k` for the odd-order idempotent Latin square. -/
def idemOddVal (k r j : ℕ) : ℕ :=
  modWrapTwo k (2 * j + k - r)

/-- Coordinate formula for the even-order idempotent Latin square obtained by prolongating the odd
square of order `k - 1` along the transversal `j ≡ r + 1 (mod k - 1)`. -/
def idemEvenVal (k r j : ℕ) : ℕ :=
  let m := k - 1
  if r = m ∧ j = m then m
  else if r = m then if j + 1 < m then j + 1 else 0
  else if j = m then modWrapTwo m (r + 2)
  else if (r + 1 < m ∧ j = r + 1) ∨ (r + 1 = m ∧ j = 0) then m
  else modWrapTwo m (2 * j + m - r)

/-- Unified coordinate formula for the idempotent Latin square of order `k` (`1 ≤ k`, `k ≠ 2`). -/
def idemVal (k r j : ℕ) : ℕ :=
  if k % 2 = 1 then idemOddVal k r j else idemEvenVal k r j

private lemma modWrapTwo_rel {m x z : ℕ} (hx : x < 3 * m) (hz : z = modWrapTwo m x) :
    z < m ∧ (x = z ∨ x = m + z ∨ x = 2 * m + z) := by
  subst hz
  dsimp only [modWrapTwo]
  split_ifs <;> omega

private lemma idemOddVal_rel {k r j z : ℕ} (hr : r < k) (hj : j < k)
    (hz : z = idemOddVal k r j) :
    z < k ∧ (2 * j + k - r = z ∨ 2 * j + k - r = k + z ∨ 2 * j + k - r = 2 * k + z) :=
  modWrapTwo_rel (by omega) hz

private lemma idemEvenVal_rel {k r j z : ℕ} (hk : 4 ≤ k) (hr : r < k) (hj : j < k)
    (hz : z = idemEvenVal k r j) :
    (r = k - 1 ∧ j = k - 1 ∧ z = k - 1) ∨
      (r = k - 1 ∧ j < k - 1 ∧ ((j + 1 < k - 1 ∧ z = j + 1) ∨ (j + 1 = k - 1 ∧ z = 0))) ∨
      (r < k - 1 ∧ j = k - 1 ∧ z < k - 1 ∧ (r + 2 = z ∨ r + 2 = (k - 1) + z)) ∨
      (r < k - 1 ∧ j < k - 1 ∧
        ((r + 1 < k - 1 ∧ j = r + 1) ∨ (r + 1 = k - 1 ∧ j = 0)) ∧ z = k - 1) ∨
      (r < k - 1 ∧ j < k - 1 ∧ ¬ ((r + 1 < k - 1 ∧ j = r + 1) ∨ (r + 1 = k - 1 ∧ j = 0)) ∧
        z < k - 1 ∧ (2 * j + (k - 1) - r = z ∨ 2 * j + (k - 1) - r = (k - 1) + z ∨
          2 * j + (k - 1) - r = 2 * (k - 1) + z)) := by
  dsimp only [idemEvenVal] at hz
  by_cases hrm : r = k - 1
  · by_cases hjm : j = k - 1
    · left; simp only [hrm, hjm, and_self, ↓reduceIte] at hz; exact ⟨hrm, hjm, hz⟩
    · right; left
      simp only [hrm, hjm, and_false, ↓reduceIte] at hz
      split_ifs at hz <;> omega
  · by_cases hjm : j = k - 1
    · right; right; left
      simp only [hrm, hjm, false_and, ↓reduceIte] at hz
      have hw := modWrapTwo_rel (m := k - 1) (x := r + 2) (by omega) hz
      omega
    · simp only [hrm, hjm, false_and, ↓reduceIte] at hz
      by_cases htr : (r + 1 < k - 1 ∧ j = r + 1) ∨ (r + 1 = k - 1 ∧ j = 0)
      · right; right; right; left
        simp only [htr, ↓reduceIte] at hz
        exact ⟨by omega, by omega, htr, hz⟩
      · right; right; right; right
        simp only [htr, ↓reduceIte] at hz
        have hw := modWrapTwo_rel (m := k - 1) (x := 2 * j + (k - 1) - r) (by omega) hz
        exact ⟨by omega, by omega, htr, hw.1, hw.2⟩

private lemma idemVal_lt {k r j : ℕ} (hk : 1 ≤ k) (hk2 : k ≠ 2) (hr : r < k) (hj : j < k) :
    idemVal k r j < k := by
  dsimp only [idemVal]
  split_ifs with hodd
  · exact (idemOddVal_rel hr hj rfl).1
  · have h := idemEvenVal_rel (by omega) hr hj rfl
    omega

private lemma idemVal_diag {k i : ℕ} (hk : 1 ≤ k) (hk2 : k ≠ 2) (hi : i < k) :
    idemVal k i i = i := by
  dsimp only [idemVal]
  split_ifs with hodd
  · have h := idemOddVal_rel hi hi rfl; omega
  · have h := idemEvenVal_rel (by omega) hi hi rfl; omega

private lemma idemVal_row_inj {k r j₁ j₂ : ℕ} (hk : 1 ≤ k) (hk2 : k ≠ 2) (hr : r < k)
    (hj₁ : j₁ < k) (hj₂ : j₂ < k) (h : idemVal k r j₁ = idemVal k r j₂) : j₁ = j₂ := by
  dsimp only [idemVal] at h
  split_ifs at h with hodd
  · have h1 := idemOddVal_rel hr hj₁ rfl
    have h2 := idemOddVal_rel hr hj₂ h
    omega
  · have hk4 : 4 ≤ k := by omega
    have h1 := idemEvenVal_rel hk4 hr hj₁ rfl
    have h2 := idemEvenVal_rel hk4 hr hj₂ h
    omega

private lemma idemVal_col_inj {k j r₁ r₂ : ℕ} (hk : 1 ≤ k) (hk2 : k ≠ 2) (hr₁ : r₁ < k)
    (hr₂ : r₂ < k) (hj : j < k) (h : idemVal k r₁ j = idemVal k r₂ j) : r₁ = r₂ := by
  dsimp only [idemVal] at h
  split_ifs at h with hodd
  · have h1 := idemOddVal_rel hr₁ hj rfl
    have h2 := idemOddVal_rel hr₂ hj h
    omega
  · have hk4 : 4 ≤ k := by omega
    have h1 := idemEvenVal_rel hk4 hr₁ hj rfl
    have h2 := idemEvenVal_rel hk4 hr₂ hj h
    omega

private lemma idemVal_ne_self_of_ne {k r c : ℕ} (hk : 1 ≤ k) (hk2 : k ≠ 2) (hr : r < k)
    (hc : c < k) (hne : r ≠ c) : idemVal k r c ≠ c := fun h ↦
  hne (idemVal_col_inj hk hk2 hr hc hc (h.trans (idemVal_diag hk hk2 hc).symm))

/-- Explicit idempotent Latin square of order `k` on `Fin k`, defined for odd `k` by
`L r j = (2 * j - r) mod k` and for even `k ≥ 4` by prolongating the odd square of order `k - 1`
along the transversal `j = r + 1 (mod k - 1)`. -/
def idempotentLatinSquare (k : ℕ) (hk : 1 ≤ k) (hk2 : k ≠ 2) : LatinSquare (Fin k) where
  toFun r j := ⟨idemVal k r.1 j.1, by exact idemVal_lt hk hk2 r.2 j.2⟩
  row_bijective := by
    intro r
    exact Finite.injective_iff_bijective.mp fun j₁ j₂ h ↦
      Fin.ext (idemVal_row_inj hk hk2 r.2 j₁.2 j₂.2 (congrArg Fin.val h))
  col_bijective := by
    intro j
    exact Finite.injective_iff_bijective.mp fun r₁ r₂ h ↦
      Fin.ext (idemVal_col_inj hk hk2 r₁.2 r₂.2 j.2 (congrArg Fin.val h))

/-- `idempotentLatinSquare k hk hk2` is idempotent for every `1 ≤ k` with `k ≠ 2`. -/
theorem isIdempotent_idempotentLatinSquare {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≠ 2) :
    IsIdempotentLatinSquare (idempotentLatinSquare k hk hk2) := fun i ↦
  Fin.ext (idemVal_diag hk hk2 i.2)

/-- No idempotent Latin square of order `2` exists. -/
theorem not_exists_isIdempotentLatinSquare_two :
    ¬ ∃ L : LatinSquare (Fin 2), IsIdempotentLatinSquare L := by
  rintro ⟨L, hL⟩
  have h00 : L 0 0 = 0 := hL 0
  have h11 : L 1 1 = 1 := hL 1
  have h01_ne : L 0 1 ≠ 0 := fun h ↦
    absurd ((L.row_bijective 0).injective (h.trans h00.symm)) (by decide)
  have h01 : L 0 1 = 1 := by
    have hv : (L 0 1).1 ≠ 0 := fun h ↦ h01_ne (Fin.ext h)
    have hlt := (L 0 1).2
    exact Fin.ext (by omega)
  exact absurd ((L.col_bijective 1).injective (h01.trans h11.symm)) (by decide)

/-- Predicate that every symbol of `α` appears on the main diagonal of `L : LatinSquare α`
(`Function.Surjective (fun i ↦ L i i)`). -/
def IsDiagSurjectiveLatinSquare {α : Type*} (L : LatinSquare α) : Prop :=
  Function.Surjective fun i ↦ L i i

/-- Unfolding equation for `IsDiagSurjectiveLatinSquare`. -/
theorem isDiagSurjectiveLatinSquare_def {α : Type*} (L : LatinSquare α) :
    IsDiagSurjectiveLatinSquare L = Function.Surjective (fun i ↦ L i i) :=
  rfl

/-- Characterization of `IsDiagSurjectiveLatinSquare` by surjectivity of the diagonal map. -/
@[simp, grind =]
theorem isDiagSurjectiveLatinSquare_iff {α : Type*} {L : LatinSquare α} :
    IsDiagSurjectiveLatinSquare L ↔ Function.Surjective (fun i ↦ L i i) :=
  Iff.rfl

/-- Every normalized idempotent Latin square `L : LatinSquare (Fin n)` (`∀ i, L i i = i`) satisfies
`IsDiagSurjectiveLatinSquare L`. -/
theorem IsIdempotentLatinSquare.isDiagSurjectiveLatinSquare {n : ℕ} {L : LatinSquare (Fin n)}
    (hL : IsIdempotentLatinSquare L) :
    IsDiagSurjectiveLatinSquare L :=
  fun y ↦ ⟨y, hL y⟩

/-- On `Fin n`, a Latin square with every symbol on the main diagonal exists if and only if a
normalized idempotent Latin square (`∀ i, L i i = i`) exists, by relabeling symbols along the
inverse diagonal bijection. -/
theorem exists_isIdempotentLatinSquare_iff_exists_isDiagSurjectiveLatinSquare {n : ℕ} :
    (∃ L : LatinSquare (Fin n), IsIdempotentLatinSquare L) ↔
      ∃ L : LatinSquare (Fin n), IsDiagSurjectiveLatinSquare L := by
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨L, hL.isDiagSurjectiveLatinSquare⟩, fun ⟨L, hsurj⟩ ↦ ?_⟩
  let d : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (fun i ↦ L i i) (Finite.surjective_iff_bijective.mp hsurj)
  refine ⟨⟨fun i j ↦ d.symm (L i j),
      fun i ↦ d.symm.bijective.comp (L.row_bijective i),
      fun j ↦ d.symm.bijective.comp (L.col_bijective j)⟩, fun i ↦ ?_⟩
  exact d.symm_apply_apply i

/-- No Latin square of order `2` has every symbol on the main diagonal. -/
theorem not_exists_isDiagSurjectiveLatinSquare_two :
    ¬ ∃ L : LatinSquare (Fin 2), IsDiagSurjectiveLatinSquare L := by
  rw [← exists_isIdempotentLatinSquare_iff_exists_isDiagSurjectiveLatinSquare]
  exact not_exists_isIdempotentLatinSquare_two

end IdempotentLatinSquares

/-! ### Cycle upper bound and `C_4` counterexample -/

section CycleUpperBound

/-- Explicit `4 × 4` derangement representation array for `SimpleGraph.cycleGraph 4` (`C_4`). -/
def c4DerangementMatrix : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3],
    ![2, 3, 0, 1],
    ![0, 1, 3, 2],
    ![2, 3, 1, 0]]

/-- `c4DerangementMatrix` is a valid derangement `4`-representation array for
`SimpleGraph.cycleGraph 4`. -/
theorem isDerangementMatrix_c4DerangementMatrix :
    IsDerangementMatrix (SimpleGraph.cycleGraph 4) c4DerangementMatrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide) (by decide)

private def pathGraphThreeEmbCycleGraphFour :
    SimpleGraph.pathGraph 3 ↪g SimpleGraph.cycleGraph 4 where
  toEmbedding := Fin.castLEEmb (by omega : 3 ≤ 4)
  map_rel_iff' := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide

/-- Exact derangement representation number of `C_4`: `\mathrm{drn}(C_4) = 4`. -/
theorem derangementRepNum_cycleGraph_four :
    derangementRepNum (SimpleGraph.cycleGraph 4) = 4 := by
  have hle : derangementRepNum (SimpleGraph.cycleGraph 4) ≤ 4 :=
    derangementRepNum_le_of_isDerangementRepresentable
      isDerangementMatrix_c4DerangementMatrix.isDerangementRepresentable
  have hge : 4 ≤ derangementRepNum (SimpleGraph.cycleGraph 4) := by
    simpa [derangementRepNum_pathGraph_three] using
      derangementRepNum_le_of_embedding pathGraphThreeEmbCycleGraphFour
  omega

/-- At `n = 4`, `\mathrm{drn}(C_4) = 4` exceeds `\lceil 4 / 2 \rceil + 1 = 3`. -/
theorem not_derangementRepNum_cycleGraph_four_le :
    ¬ derangementRepNum (SimpleGraph.cycleGraph 4) ≤ (4 + 1) / 2 + 1 := by
  rw [derangementRepNum_cycleGraph_four]
  omega

private def c3Matrix : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]]

private def c5Matrix : Fin 5 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![0, 2, 1, 3], ![1, 3, 2, 0], ![3, 0, 1, 2]]

private def c6Matrix : Fin 6 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![0, 2, 1, 3], ![1, 3, 2, 0], ![2, 0, 1, 3], ![1, 2, 3, 0]]

private def c7Matrix : Fin 7 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![0, 1, 4, 2, 3], ![1, 0, 2, 3, 4],
    ![0, 1, 3, 4, 2], ![1, 2, 4, 3, 0], ![2, 0, 1, 4, 3]]

private def c8Matrix : Fin 8 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![0, 1, 4, 2, 3], ![1, 0, 2, 3, 4],
    ![0, 1, 3, 4, 2], ![1, 2, 4, 3, 0], ![0, 1, 2, 4, 3], ![1, 3, 4, 0, 2]]

private def c9Matrix : Fin 9 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![1, 0, 3, 2, 5, 4], ![0, 1, 2, 4, 3, 5],
    ![1, 0, 3, 5, 4, 2], ![0, 1, 2, 3, 5, 4], ![1, 0, 3, 2, 4, 5],
    ![0, 1, 2, 5, 3, 4], ![1, 2, 0, 3, 4, 5], ![2, 0, 1, 5, 3, 4]]

private lemma derangementRepNum_small_cycles {n : ℕ} (hn3 : 3 ≤ n) (hn9 : n ≤ 9) (hn4 : n ≠ 4) :
    derangementRepNum (SimpleGraph.cycleGraph n) ≤ (n + 1) / 2 + 1 := by
  rcases (by omega : n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementMatrix_of_fin_checks (M := c3Matrix)
        (by decide) (by decide) (by decide)).isDerangementRepresentable
  · exact derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementMatrix_of_fin_checks (M := c5Matrix)
        (by decide) (by decide) (by decide)).isDerangementRepresentable
  · exact derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementMatrix_of_fin_checks (M := c6Matrix)
        (by decide) (by decide) (by decide)).isDerangementRepresentable
  · exact derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementMatrix_of_fin_checks (M := c7Matrix)
        (by decide) (by decide) (by decide)).isDerangementRepresentable
  · exact derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementMatrix_of_fin_checks (M := c8Matrix)
        (by decide) (by decide) (by decide)).isDerangementRepresentable
  · exact derangementRepNum_le_of_isDerangementRepresentable
      (isDerangementMatrix_of_fin_checks (M := c9Matrix)
        (by decide) (by decide) (by decide)).isDerangementRepresentable

private def cycleNMatrixVal (k r c : ℕ) : ℕ :=
  if r < k - 1 then
    if c = r then r + 1 else if c = r + 1 then k else c
  else
    if c = 0 then k else if c = k - 1 then 0 else c

private lemma cycleNMatrixVal_lt {k r c : ℕ} (hk : 4 ≤ k) (hc : c < k) :
    cycleNMatrixVal k r c < k + 1 := by
  dsimp only [cycleNMatrixVal]
  split_ifs <;> omega

private lemma cycleNMatrixVal_inj {k r c₁ c₂ : ℕ} (hc₁ : c₁ < k) (hc₂ : c₂ < k)
    (h : cycleNMatrixVal k r c₁ = cycleNMatrixVal k r c₂) : c₁ = c₂ := by
  dsimp only [cycleNMatrixVal] at h
  split_ifs at h <;> omega

private lemma cycleNMatrixVal_fixed_collision {k r s : ℕ} (hk : 5 ≤ k) :
    ∃ c : ℕ, c < k ∧ cycleNMatrixVal k r c = c ∧ cycleNMatrixVal k s c = c := by
  have hcheck : ∀ x c : ℕ, (x < k - 1 → c ≠ x ∧ c ≠ x + 1) →
      (¬ x < k - 1 → c ≠ 0 ∧ c ≠ k - 1) → cycleNMatrixVal k x c = c := by
    intro x c h1 h2
    dsimp only [cycleNMatrixVal]
    split_ifs with hxk hc1 hc2 hc3 hc4
    · exact absurd hc1 (h1 hxk).1
    · exact absurd hc2 (h1 hxk).2
    · rfl
    · exact absurd hc3 (h2 hxk).1
    · exact absurd hc4 (h2 hxk).2
    · rfl
  by_cases h0 : (r < k - 1 → 0 ≠ r ∧ 0 ≠ r + 1) ∧ (¬ r < k - 1 → 0 ≠ 0 ∧ 0 ≠ k - 1) ∧
      (s < k - 1 → 0 ≠ s ∧ 0 ≠ s + 1) ∧ (¬ s < k - 1 → 0 ≠ 0 ∧ 0 ≠ k - 1)
  · exact ⟨0, by omega, hcheck r 0 h0.1 h0.2.1, hcheck s 0 h0.2.2.1 h0.2.2.2⟩
  · by_cases h1 : (r < k - 1 → 1 ≠ r ∧ 1 ≠ r + 1) ∧ (¬ r < k - 1 → 1 ≠ 0 ∧ 1 ≠ k - 1) ∧
        (s < k - 1 → 1 ≠ s ∧ 1 ≠ s + 1) ∧ (¬ s < k - 1 → 1 ≠ 0 ∧ 1 ≠ k - 1)
    · exact ⟨1, by omega, hcheck r 1 h1.1 h1.2.1, hcheck s 1 h1.2.2.1 h1.2.2.2⟩
    · by_cases h2 : (r < k - 1 → 2 ≠ r ∧ 2 ≠ r + 1) ∧ (¬ r < k - 1 → 2 ≠ 0 ∧ 2 ≠ k - 1) ∧
          (s < k - 1 → 2 ≠ s ∧ 2 ≠ s + 1) ∧ (¬ s < k - 1 → 2 ≠ 0 ∧ 2 ≠ k - 1)
      · exact ⟨2, by omega, hcheck r 2 h2.1 h2.2.1, hcheck s 2 h2.2.2.1 h2.2.2.2⟩
      · by_cases h3 : (r < k - 1 → 3 ≠ r ∧ 3 ≠ r + 1) ∧ (¬ r < k - 1 → 3 ≠ 0 ∧ 3 ≠ k - 1) ∧
            (s < k - 1 → 3 ≠ s ∧ 3 ≠ s + 1) ∧ (¬ s < k - 1 → 3 ≠ 0 ∧ 3 ≠ k - 1)
        · exact ⟨3, by omega, hcheck r 3 h3.1 h3.2.1, hcheck s 3 h3.2.2.1 h3.2.2.2⟩
        · exact ⟨4, by omega,
            hcheck r 4 (fun _ ↦ by omega) (fun _ ↦ by omega),
            hcheck s 4 (fun _ ↦ by omega) (fun _ ↦ by omega)⟩

private def evenCycleMatrixVal (k v j : ℕ) : ℕ :=
  let r := v / 2
  if v % 2 = 0 then
    if j = 0 then k else idemVal k r (j - 1)
  else
    if j = 0 then r else cycleNMatrixVal k r (j - 1)

private lemma evenCycleMatrixVal_lt {k v j : ℕ} (hk : 5 ≤ k) (hv : v < 2 * k) (hj : j < k + 1) :
    evenCycleMatrixVal k v j < k + 1 := by
  dsimp only [evenCycleMatrixVal]
  split_ifs with hp hj0 hj0'
  · omega
  · have := idemVal_lt (by omega) (by omega) (by omega : v / 2 < k) (by omega : j - 1 < k); omega
  · omega
  · exact cycleNMatrixVal_lt (by omega) (by omega)

private lemma isDerangementRepresentable_cycleGraph_two_mul_of_ge_five {k : ℕ} (hk : 5 ≤ k) :
    IsDerangementRepresentable (SimpleGraph.cycleGraph (2 * k)) (k + 1) := by
  let M : Fin (2 * k) → Fin (k + 1) → Fin (k + 1) :=
    fun v j ↦ ⟨evenCycleMatrixVal k v.1 j.1, evenCycleMatrixVal_lt hk v.2 j.2⟩
  refine IsDerangementMatrix.isDerangementRepresentable (M := M) ⟨?_, ?_, ?_⟩
  · intro v j₁ j₂ hEq
    have hv := congrArg Fin.val hEq
    have hv_lt := v.2; have hj₁ := j₁.2; have hj₂ := j₂.2
    dsimp only [M, evenCycleMatrixVal] at hv
    apply Fin.ext
    by_cases hp : v.1 % 2 = 0
    · simp only [hp, ↓reduceIte] at hv
      split_ifs at hv with h1 h2 h2
      · omega
      · have := idemVal_lt (by omega) (by omega) (by omega : v.1 / 2 < k) (by omega : j₂.1 - 1 < k)
        omega
      · have := idemVal_lt (by omega) (by omega) (by omega : v.1 / 2 < k) (by omega : j₁.1 - 1 < k)
        omega
      · have hinj := idemVal_row_inj (by omega) (by omega) (by omega : v.1 / 2 < k)
          (by omega : j₁.1 - 1 < k) (by omega : j₂.1 - 1 < k) hv
        omega
    · simp only [hp, ↓reduceIte] at hv
      split_ifs at hv with h1 h2 h2
      · omega
      · dsimp only [cycleNMatrixVal] at hv; split_ifs at hv <;> omega
      · dsimp only [cycleNMatrixVal] at hv; split_ifs at hv <;> omega
      · have hinj := cycleNMatrixVal_inj (by omega : j₁.1 - 1 < k) (by omega : j₂.1 - 1 < k) hv
        omega
  · intro u w hEq
    have h0 := congrArg Fin.val (congr_fun hEq ⟨0, by omega⟩)
    have hu := u.2; have hw := w.2
    dsimp only [M, evenCycleMatrixVal] at h0
    by_cases hup : u.1 % 2 = 0 <;> by_cases hwp : w.1 % 2 = 0
    · by_cases huv : u.1 / 2 = w.1 / 2
      · exact Fin.ext (by omega)
      · have hcol := congrArg Fin.val (congr_fun hEq ⟨u.1 / 2 + 1, by omega⟩)
        dsimp only [M, evenCycleMatrixVal] at hcol
        have hnz : ¬ u.1 / 2 + 1 = 0 := by omega
        simp only [hup, hwp, hnz, ↓reduceIte, Nat.add_sub_cancel] at hcol
        rw [idemVal_diag (by omega) (by omega) (by omega)] at hcol
        exact absurd (idemVal_ne_self_of_ne (by omega) (by omega) (by omega) (by omega)
          (Ne.symm huv)) (not_not.mpr hcol.symm)
    · simp only [hup, hwp, ↓reduceIte] at h0; omega
    · simp only [hup, hwp, ↓reduceIte] at h0; omega
    · simp only [hup, hwp, ↓reduceIte] at h0; exact Fin.ext (by omega)
  · intro u w
    rw [cycleGraph_adj_val_iff (by omega)]
    have hu := u.2; have hw := w.2
    constructor
    · intro hc j hEq
      have hj := j.2
      have hv := congrArg Fin.val hEq
      dsimp only [M, evenCycleMatrixVal] at hv
      have check_pair : ∀ {r s : ℕ}, r < k → s < k →
          (s + 1 = r ∨ (s = k - 1 ∧ r = 0) ∨ r = s) →
          (if j.1 = 0 then k else idemVal k r (j.1 - 1)) =
            (if j.1 = 0 then s else cycleNMatrixVal k s (j.1 - 1)) → False := by
        intro r s hr hs hns heq
        split_ifs at heq with hj0
        · omega
        · have hq : j.1 - 1 < k := by omega
          have hlt := idemVal_lt (by omega) (by omega) hr hq
          have hdiag_r := idemVal_diag (by omega) (by omega) hr
          dsimp only [cycleNMatrixVal] at heq
          rcases hns with rfl | ⟨hslast, hr0⟩ | rfl
          · by_cases hsk : s < k - 1
            · simp only [hsk, ↓reduceIte] at heq
              split_ifs at heq with h1 h2
              · exact idemVal_row_inj (by omega) (by omega) hr hq hr
                  (heq.trans hdiag_r.symm) |> fun h ↦ by omega
              · omega
              · exact idemVal_ne_self_of_ne (by omega) (by omega) hr hq (by omega) heq
            · omega
          · by_cases hsk : s < k - 1
            · omega
            · simp only [hsk, ↓reduceIte] at heq
              split_ifs at heq with h1 h2
              · omega
              · subst hr0
                exact idemVal_row_inj (by omega) (by omega) hr hq (by omega : 0 < k)
                  (heq.trans hdiag_r.symm) |> fun h ↦ by omega
              · exact idemVal_ne_self_of_ne (by omega) (by omega) hr hq (by omega) heq
          · by_cases hsk : r < k - 1
            · simp only [hsk, ↓reduceIte] at heq
              split_ifs at heq with h1 h2
              · subst h1; omega
              · omega
              · exact idemVal_ne_self_of_ne (by omega) (by omega) hr hq (by omega) heq
            · simp only [hsk, ↓reduceIte] at heq
              split_ifs at heq with h1 h2
              · omega
              · have hrq : j.1 - 1 = r := by omega
                rw [hrq, hdiag_r] at heq; omega
              · exact idemVal_ne_self_of_ne (by omega) (by omega) hr hq (by omega) heq
      by_cases hup : u.1 % 2 = 0 <;> by_cases hwp : w.1 % 2 = 0
      · omega
      · simp only [hup, hwp, ↓reduceIte] at hv
        exact check_pair (by omega) (by omega) (by omega) hv
      · simp only [hup, hwp, ↓reduceIte] at hv
        exact check_pair (by omega) (by omega) (by omega) hv.symm
      · omega
    · intro hall
      by_contra hnot
      by_cases hup : u.1 % 2 = 0 <;> by_cases hwp : w.1 % 2 = 0
      · exact hall ⟨0, by omega⟩ (Fin.ext (by dsimp [M, evenCycleMatrixVal]; simp [hup, hwp]))
      · refine hall ⟨u.1 / 2 + 1, by omega⟩ (Fin.ext ?_)
        dsimp only [M, evenCycleMatrixVal]
        have h0 : ¬ u.1 / 2 + 1 = 0 := by omega
        simp only [hup, hwp, h0, ↓reduceIte, Nat.add_sub_cancel]
        rw [idemVal_diag (by omega) (by omega) (by omega)]
        dsimp only [cycleNMatrixVal]; split_ifs <;> omega
      · refine hall ⟨w.1 / 2 + 1, by omega⟩ (Fin.ext ?_)
        dsimp only [M, evenCycleMatrixVal]
        have h0 : ¬ w.1 / 2 + 1 = 0 := by omega
        simp only [hup, hwp, h0, ↓reduceIte, Nat.add_sub_cancel]
        rw [idemVal_diag (by omega) (by omega) (by omega)]
        dsimp only [cycleNMatrixVal]; split_ifs <;> omega
      · obtain ⟨c, hc, hrc, hsc⟩ := cycleNMatrixVal_fixed_collision (r := u.1 / 2) (s := w.1 / 2) hk
        refine hall ⟨c + 1, by omega⟩ (Fin.ext ?_)
        dsimp only [M, evenCycleMatrixVal]
        have h0 : ¬ c + 1 = 0 := by omega
        simp only [hup, hwp, h0, ↓reduceIte, Nat.add_sub_cancel]
        exact hrc.trans hsc.symm

private def oddCycleW1TailVal (k c : ℕ) : ℕ :=
  if c = 0 then k
  else if k % 2 = 1 then
    if c + 1 < k then c + 1 else 0
  else if k = 6 then
    if c = 1 then 0 else if c = 2 then 4 else if c = 3 then 2 else if c = 4 then 5 else 3
  else
    let m := k - 1
    if c = 1 then 3
    else if c < m - 2 then c + 2
    else if c = m - 2 then m
    else if c = m - 1 then 2
    else 0

private lemma oddCycleW1TailVal_lt {k c : ℕ} (hk : 5 ≤ k) (hc : c < k) :
    oddCycleW1TailVal k c < k + 2 := by
  dsimp only [oddCycleW1TailVal]
  split_ifs <;> omega

private lemma oddCycleW1TailVal_inj {k c₁ c₂ : ℕ} (hk : 5 ≤ k) (hc₁ : c₁ < k) (hc₂ : c₂ < k)
    (h : oddCycleW1TailVal k c₁ = oddCycleW1TailVal k c₂) : c₁ = c₂ := by
  dsimp only [oddCycleW1TailVal] at h
  split_ifs at h <;> omega

private lemma oddCycleW1TailVal_ne_one_ne_kp1 {k c : ℕ} (hk : 5 ≤ k) (_hc : c < k) :
    oddCycleW1TailVal k c ≠ 1 ∧ oddCycleW1TailVal k c ≠ k + 1 := by
  dsimp only [oddCycleW1TailVal]
  split_ifs <;> omega

private lemma oddCycleW1TailVal_ne_W0 {k c : ℕ} (hk : 5 ≤ k) (hc : c < k) :
    oddCycleW1TailVal k c ≠ (if c = 0 then k + 1 else c) := by
  dsimp only [oddCycleW1TailVal]
  split_ifs <;> omega

private lemma oddCycleW1Tail_collision {k r : ℕ} (hk : 5 ≤ k) (hr : r < k - 1) :
    ∃ c : ℕ, c < k ∧ idemVal k r c = oddCycleW1TailVal k c := by
  by_cases hodd : k % 2 = 1
  · refine ⟨r + 1, by omega, ?_⟩
    have hval : 2 * (r + 1) + k - r = k + (r + 2) := by omega
    have hr0 : ¬ r + 1 = 0 := by omega
    dsimp only [idemVal, idemOddVal, modWrapTwo, oddCycleW1TailVal]
    rw [hval]
    simp only [hodd, hr0, eq_self, ↓reduceIte]
    split_ifs <;> omega
  · by_cases hk6 : k = 6
    · subst hk6
      rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
      · exact ⟨2, by omega, by decide⟩
      · exact ⟨5, by omega, by decide⟩
      · exact ⟨1, by omega, by decide⟩
      · exact ⟨4, by omega, by decide⟩
      · exact ⟨3, by omega, by decide⟩
    · have hk8 : 8 ≤ k := by omega
      have hke : k % 2 = 0 := by omega
      have prove_at : ∀ c : ℕ, (hc : c < k) →
          ((r ≤ k - 6 ∧ c = r + 2) ∨ (r = k - 5 ∧ c = k - 2) ∨
            (r = k - 4 ∧ c = k - 3) ∨ (r = k - 3 ∧ c = k - 1) ∨
            (r = k - 2 ∧ c = 1)) →
          idemVal k r c = oddCycleW1TailVal k c := by
        intro c hc hcase
        have hrel := idemEvenVal_rel (by omega) (by omega : r < k) hc rfl
        dsimp only [idemVal, oddCycleW1TailVal]
        simp only [hodd, hk6, ↓reduceIte]
        split_ifs <;> omega
      by_cases h1 : r ≤ k - 6
      · exact ⟨r + 2, by omega, prove_at (r + 2) (by omega) (Or.inl ⟨h1, rfl⟩)⟩
      · by_cases h2 : r = k - 5
        · exact ⟨k - 2, by omega, prove_at (k - 2) (by omega) (Or.inr (Or.inl ⟨h2, rfl⟩))⟩
        · by_cases h3 : r = k - 4
          · exact ⟨k - 3, by omega,
              prove_at (k - 3) (by omega) (Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩)))⟩
          · by_cases h4 : r = k - 3
            · exact ⟨k - 1, by omega,
                prove_at (k - 1) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩))))⟩
            · exact ⟨1, by omega,
                prove_at 1 (by omega) (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))))⟩

private lemma oddCycleW1Tail_disjoint_last {k c : ℕ} (hk : 5 ≤ k) (hc : c < k) :
    idemVal k (k - 1) c ≠ oddCycleW1TailVal k c := by
  by_cases hodd : k % 2 = 1
  · have hrel := idemOddVal_rel (by omega : k - 1 < k) hc rfl
    dsimp only [idemVal, oddCycleW1TailVal]
    simp only [hodd, ↓reduceIte]
    split_ifs <;> omega
  · by_cases hk6 : k = 6
    · subst hk6
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · have hk8 : 8 ≤ k := by omega
      have hrel := idemEvenVal_rel (by omega) (by omega : k - 1 < k) hc rfl
      dsimp only [idemVal, oddCycleW1TailVal]
      simp only [hodd, hk6, ↓reduceIte]
      split_ifs <;> omega

private def oddCycleMatrixVal (k v j : ℕ) : ℕ :=
  if v = 0 then
    if j = 0 then k else if j = 1 then 0 else if j = 2 then k + 1 else j - 2
  else if v = 2 * k then
    if j = 0 then 1 else if j = 1 then k + 1 else oddCycleW1TailVal k (j - 2)
  else if v % 2 = 1 then
    let r := (v - 1) / 2
    if j = 0 then k + 1 else if j = 1 then k else idemVal k r (j - 2)
  else
    let s := (v - 2) / 2
    if j = 0 then s else if j = 1 then k + 1 else
      let c := j - 2
      if c = s then s + 1 else if c = s + 1 then k else c

private lemma oddCycleMatrixVal_lt {k v j : ℕ} (hk : 5 ≤ k) (hv : v < 2 * k + 1) (hj : j < k + 2) :
    oddCycleMatrixVal k v j < k + 2 := by
  dsimp only [oddCycleMatrixVal]
  split_ifs with hv0 hv2k hvp hj0 hj1 hj2 hj0' hj1' hj0'' hj1''
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oddCycleW1TailVal_lt hk (by omega)
  · omega
  · omega
  · have := idemVal_lt (by omega) (by omega) (by omega : (v - 1) / 2 < k) (by omega : j - 2 < k)
    omega
  · omega
  · omega
  · omega
  · omega
  · omega

private lemma isDerangementRepresentable_cycleGraph_two_mul_add_one_of_ge_five {k : ℕ}
    (hk : 5 ≤ k) :
    IsDerangementRepresentable (SimpleGraph.cycleGraph (2 * k + 1)) (k + 2) := by
  let M : Fin (2 * k + 1) → Fin (k + 2) → Fin (k + 2) :=
    fun v j ↦ ⟨oddCycleMatrixVal k v.1 j.1, oddCycleMatrixVal_lt hk v.2 j.2⟩
  have h2k0 : ¬ 2 * k = 0 := by omega
  refine IsDerangementMatrix.isDerangementRepresentable (M := M) ⟨?_, ?_, ?_⟩
  · intro v j₁ j₂ hEq
    have hv := congrArg Fin.val hEq
    have hv_lt := v.2; have hj₁ := j₁.2; have hj₂ := j₂.2
    dsimp only [M, oddCycleMatrixVal] at hv
    apply Fin.ext
    by_cases hv0 : v.1 = 0
    · simp only [hv0, ↓reduceIte] at hv; split_ifs at hv <;> omega
    · by_cases hv2k : v.1 = 2 * k
      · simp only [hv2k, h2k0, ↓reduceIte] at hv
        split_ifs at hv with a1 a2 b1 b2 b1 b2
        · omega
        · omega
        · have := oddCycleW1TailVal_ne_one_ne_kp1 hk (by omega : j₂.1 - 2 < k); omega
        · omega
        · omega
        · have := oddCycleW1TailVal_ne_one_ne_kp1 hk (by omega : j₂.1 - 2 < k); omega
        · have := oddCycleW1TailVal_ne_one_ne_kp1 hk (by omega : j₁.1 - 2 < k); omega
        · have := oddCycleW1TailVal_ne_one_ne_kp1 hk (by omega : j₁.1 - 2 < k); omega
        · have hinj := oddCycleW1TailVal_inj hk (by omega) (by omega) hv; omega
      · by_cases hvp : v.1 % 2 = 1
        · simp only [hv0, hv2k, hvp, ↓reduceIte] at hv
          split_ifs at hv with a1 a2 b1 b2 b1 b2
          · omega
          · omega
          · have := idemVal_lt (by omega) (by omega) (by omega : (v.1 - 1) / 2 < k)
              (by omega : j₂.1 - 2 < k); omega
          · omega
          · omega
          · have := idemVal_lt (by omega) (by omega) (by omega : (v.1 - 1) / 2 < k)
              (by omega : j₂.1 - 2 < k); omega
          · have := idemVal_lt (by omega) (by omega) (by omega : (v.1 - 1) / 2 < k)
              (by omega : j₁.1 - 2 < k); omega
          · have := idemVal_lt (by omega) (by omega) (by omega : (v.1 - 1) / 2 < k)
              (by omega : j₁.1 - 2 < k); omega
          · have hinj := idemVal_row_inj (by omega) (by omega) (by omega : (v.1 - 1) / 2 < k)
              (by omega : j₁.1 - 2 < k) (by omega : j₂.1 - 2 < k) hv; omega
        · simp only [hv0, hv2k, hvp, ↓reduceIte] at hv
          split_ifs at hv <;> omega
  · intro u w hEq
    have h0 := congrArg Fin.val (congr_fun hEq ⟨0, by omega⟩)
    have h1 := congrArg Fin.val (congr_fun hEq ⟨1, by omega⟩)
    have hu := u.2; have hw := w.2
    dsimp only [M, oddCycleMatrixVal] at h0 h1
    by_cases hu0 : u.1 = 0 <;> by_cases hw0 : w.1 = 0
    · exact Fin.ext (by omega)
    · simp only [hu0, hw0, ↓reduceIte] at h0 h1; split_ifs at h0 h1 <;> omega
    · simp only [hu0, hw0, ↓reduceIte] at h0 h1; split_ifs at h0 h1 <;> omega
    · by_cases hu2k : u.1 = 2 * k <;> by_cases hw2k : w.1 = 2 * k
      · exact Fin.ext (by omega)
      · simp only [hw0, hu2k, hw2k, h2k0, ↓reduceIte] at h0
        clear h1
        by_cases hwp : w.1 % 2 = 1
        · simp only [hwp, ↓reduceIte] at h0; omega
        · simp only [hwp, ↓reduceIte] at h0
          have hc2 := congrArg Fin.val (congr_fun hEq ⟨2, by omega⟩)
          dsimp only [M, oddCycleMatrixVal] at hc2
          have h2z0 : ¬ (2 : ℕ) = 0 := by omega
          have h2z1 : ¬ (2 : ℕ) = 1 := by omega
          simp only [hw0, hu2k, hw2k, h2k0, hwp, h2z0, h2z1, Nat.sub_self, ↓reduceIte] at hc2
          rw [← h0] at hc2
          simp [oddCycleW1TailVal] at hc2
          omega
      · simp only [hu0, hu2k, hw2k, h2k0, ↓reduceIte] at h0
        clear h1
        by_cases hup : u.1 % 2 = 1
        · simp only [hup, ↓reduceIte] at h0; omega
        · simp only [hup, ↓reduceIte] at h0
          have hc2 := congrArg Fin.val (congr_fun hEq ⟨2, by omega⟩)
          dsimp only [M, oddCycleMatrixVal] at hc2
          have h2z0 : ¬ (2 : ℕ) = 0 := by omega
          have h2z1 : ¬ (2 : ℕ) = 1 := by omega
          simp only [hu0, hu2k, hw2k, h2k0, hup, h2z0, h2z1, Nat.sub_self, ↓reduceIte] at hc2
          rw [h0] at hc2
          simp [oddCycleW1TailVal] at hc2
          omega
      · by_cases hup : u.1 % 2 = 1 <;> by_cases hwp : w.1 % 2 = 1
        · by_cases huv : (u.1 - 1) / 2 = (w.1 - 1) / 2
          · exact Fin.ext (by omega)
          · have hcol := congrArg Fin.val (congr_fun hEq ⟨(u.1 - 1) / 2 + 2, by omega⟩)
            dsimp only [M, oddCycleMatrixVal] at hcol
            have hz0 : ¬ (u.1 - 1) / 2 + 2 = 0 := by omega
            have hz1 : ¬ (u.1 - 1) / 2 + 2 = 1 := by omega
            simp only [hu0, hw0, hu2k, hw2k, hup, hwp, hz0, hz1, ↓reduceIte,
              Nat.add_sub_cancel] at hcol
            rw [idemVal_diag (by omega) (by omega) (by omega)] at hcol
            exact absurd (idemVal_ne_self_of_ne (by omega) (by omega) (by omega) (by omega)
              (Ne.symm huv)) (not_not.mpr hcol.symm)
        · simp only [hu0, hw0, hu2k, hw2k, hup, hwp, ↓reduceIte] at h0; omega
        · simp only [hu0, hw0, hu2k, hw2k, hup, hwp, ↓reduceIte] at h0; omega
        · simp only [hu0, hw0, hu2k, hw2k, hup, hwp, ↓reduceIte] at h0
          exact Fin.ext (by omega)
  · intro u w
    rw [cycleGraph_adj_val_iff (by omega)]
    have hu := u.2; have hw := w.2
    have symm_adj : ∀ {a b : Fin (2 * k + 1)},
        a.1 < b.1 →
        ((a.1 + 1 = b.1 ∨ (a.1 = 0 ∧ b.1 = 2 * k)) ↔ ∀ j, M a j ≠ M b j) := by
      intro a b hab
      have ha := a.2; have hb := b.2
      constructor
      · intro hstep j hEq
        have hj := j.2
        have hv := congrArg Fin.val hEq
        dsimp only [M, oddCycleMatrixVal] at hv
        rcases hstep with hab1 | ⟨ha0, hb2k⟩
        · rw [← hab1] at hv
          by_cases ha0 : a.1 = 0
          · have h2 : ¬ (1 = 2 * k) := by omega
            simp only [ha0, Nat.zero_add, h2, ↓reduceIte] at hv
            have h1z : ¬ (1 : ℕ) = 0 := by omega
            have h1d : (1 - 1) / 2 = 0 := rfl
            simp only [h1z, h1d, ↓reduceIte] at hv
            split_ifs at hv with c0 c1 c2
            · omega
            · omega
            · have := idemVal_diag (by omega) (by omega) (by omega : 0 < k)
              have hj2 : j.1 - 2 = 0 := by omega
              rw [hj2] at hv; omega
            · exact idemVal_ne_self_of_ne (by omega) (by omega) (by omega : 0 < k)
                (by omega : j.1 - 2 < k) (by omega) hv.symm
          · by_cases hb2k : a.1 + 1 = 2 * k
            · have ha_ne2k : ¬ a.1 = 2 * k := by omega
              have hap : a.1 % 2 = 1 := by omega
              have hr_eq : (a.1 - 1) / 2 = k - 1 := by omega
              simp only [ha0, ha_ne2k, hap, hb2k, h2k0, ↓reduceIte, hr_eq] at hv
              split_ifs at hv with c0 c1
              · omega
              · omega
              · exact oddCycleW1Tail_disjoint_last hk (by omega) hv
            · have ha_ne2k : ¬ a.1 = 2 * k := by omega
              have hb_ne0 : ¬ a.1 + 1 = 0 := by omega
              by_cases hap : a.1 % 2 = 1
              · have hbp : ¬ (a.1 + 1) % 2 = 1 := by omega
                have hrs : (a.1 - 1) / 2 = (a.1 + 1 - 2) / 2 := by omega
                simp only [ha0, ha_ne2k, hb_ne0, hb2k, hap, hbp, ↓reduceIte, ← hrs] at hv
                split_ifs at hv with c0 c1 cs1 cs2
                · omega
                · omega
                · have := idemVal_diag (by omega) (by omega) (by omega : (a.1 - 1) / 2 < k)
                  rw [cs1] at hv; omega
                · have := idemVal_lt (by omega) (by omega) (by omega : (a.1 - 1) / 2 < k)
                    (by omega : j.1 - 2 < k); omega
                · exact idemVal_ne_self_of_ne (by omega) (by omega) (by omega : (a.1 - 1) / 2 < k)
                    (by omega : j.1 - 2 < k) (by omega) hv
              · have hbp : (a.1 + 1) % 2 = 1 := by omega
                have hrs : (a.1 + 1 - 1) / 2 = (a.1 - 2) / 2 + 1 := by omega
                simp only [ha0, ha_ne2k, hb_ne0, hb2k, hap, hbp, ↓reduceIte, hrs] at hv
                split_ifs at hv with c0 c1 cs1 cs2
                · omega
                · omega
                · have hdiag := idemVal_diag (by omega) (by omega)
                    (by omega : (a.1 - 2) / 2 + 1 < k)
                  exact idemVal_row_inj (by omega) (by omega) (by omega : (a.1 - 2) / 2 + 1 < k)
                    (by omega : j.1 - 2 < k) (by omega : (a.1 - 2) / 2 + 1 < k)
                    (hv.symm.trans hdiag.symm) |> fun h ↦ by omega
                · have := idemVal_lt (by omega) (by omega) (by omega : (a.1 - 2) / 2 + 1 < k)
                    (by omega : j.1 - 2 < k); omega
                · exact idemVal_ne_self_of_ne (by omega) (by omega)
                    (by omega : (a.1 - 2) / 2 + 1 < k) (by omega : j.1 - 2 < k) (by omega) hv.symm
        · simp only [ha0, hb2k, h2k0, ↓reduceIte] at hv
          by_cases c0 : j.1 = 0
          · simp only [c0, ↓reduceIte] at hv; omega
          · by_cases c1 : j.1 = 1
            · simp [c1] at hv
            · by_cases c2 : j.1 = 2
              · simp [c2] at hv
                exact oddCycleW1TailVal_ne_W0 hk (by omega : 0 < k) (by simpa using hv.symm)
              · simp only [c0, c1, c2, ↓reduceIte] at hv
                have hne := oddCycleW1TailVal_ne_W0 hk (by omega : j.1 - 2 < k)
                have hc0 : ¬ j.1 - 2 = 0 := by omega
                simp only [hc0, ↓reduceIte] at hne
                exact hne hv.symm
      · intro hall
        by_contra hnot
        have hb0 : ¬ b.1 = 0 := by omega
        have ha2k : ¬ a.1 = 2 * k := by omega
        by_cases ha0 : a.1 = 0
        · have hb_gt1 : 2 ≤ b.1 := by omega
          have hb2k : ¬ b.1 = 2 * k := by omega
          by_cases hbp : b.1 % 2 = 1
          · refine hall ⟨(b.1 - 1) / 2 + 2, by omega⟩ (Fin.ext ?_)
            dsimp only [M, oddCycleMatrixVal]
            have hz0 : ¬ (b.1 - 1) / 2 + 2 = 0 := by omega
            have hz1 : ¬ (b.1 - 1) / 2 + 2 = 1 := by omega
            have hz2 : ¬ (b.1 - 1) / 2 + 2 = 2 := by omega
            simp only [ha0, hb0, hb2k, hbp, hz0, hz1, hz2, ↓reduceIte, Nat.add_sub_cancel]
            exact (idemVal_diag (by omega) (by omega) (by omega)).symm
          · by_cases hs12 : (b.1 - 2) / 2 = 1 ∨ (b.1 - 2) / 2 = 2
            · refine hall ⟨6, by omega⟩ (Fin.ext ?_)
              simp [M, oddCycleMatrixVal, ha0, hb0, hb2k, hbp]
              split_ifs <;> omega
            · refine hall ⟨4, by omega⟩ (Fin.ext ?_)
              simp [M, oddCycleMatrixVal, ha0, hb0, hb2k, hbp]
              split_ifs <;> omega
        · by_cases hb2k : b.1 = 2 * k
          · have ha_lt : a.1 < 2 * k - 1 := by omega
            by_cases hap : a.1 % 2 = 1
            · obtain ⟨c, hc, hcoll⟩ := oddCycleW1Tail_collision (r := (a.1 - 1) / 2) hk (by omega)
              refine hall ⟨c + 2, by omega⟩ (Fin.ext ?_)
              dsimp only [M, oddCycleMatrixVal]
              have hz0 : ¬ c + 2 = 0 := by omega
              have hz1 : ¬ c + 2 = 1 := by omega
              simp only [ha0, ha2k, hap, hb2k, h2k0, hz0, hz1, ↓reduceIte, Nat.add_sub_cancel]
              exact hcoll
            · refine hall ⟨1, by omega⟩ (Fin.ext ?_)
              dsimp only [M, oddCycleMatrixVal]
              have h1z : ¬ (1 : ℕ) = 0 := by omega
              simp only [ha0, ha2k, hap, hb2k, h2k0, h1z, ↓reduceIte]
          · by_cases hap : a.1 % 2 = 1 <;> by_cases hbp : b.1 % 2 = 1
            · refine hall ⟨0, by omega⟩ (Fin.ext ?_)
              dsimp only [M, oddCycleMatrixVal]
              simp only [ha0, hb0, ha2k, hb2k, hap, hbp, ↓reduceIte]
            · refine hall ⟨(a.1 - 1) / 2 + 2, by omega⟩ (Fin.ext ?_)
              dsimp only [M, oddCycleMatrixVal]
              have hz0 : ¬ (a.1 - 1) / 2 + 2 = 0 := by omega
              have hz1 : ¬ (a.1 - 1) / 2 + 2 = 1 := by omega
              simp only [ha0, hb0, ha2k, hb2k, hap, hbp, hz0, hz1, ↓reduceIte, Nat.add_sub_cancel]
              rw [idemVal_diag (by omega) (by omega) (by omega)]
              split_ifs <;> omega
            · refine hall ⟨(b.1 - 1) / 2 + 2, by omega⟩ (Fin.ext ?_)
              dsimp only [M, oddCycleMatrixVal]
              have hz0 : ¬ (b.1 - 1) / 2 + 2 = 0 := by omega
              have hz1 : ¬ (b.1 - 1) / 2 + 2 = 1 := by omega
              simp only [ha0, hb0, ha2k, hb2k, hap, hbp, hz0, hz1, ↓reduceIte, Nat.add_sub_cancel]
              rw [idemVal_diag (by omega) (by omega) (by omega)]
              split_ifs <;> omega
            · refine hall ⟨1, by omega⟩ (Fin.ext ?_)
              dsimp only [M, oddCycleMatrixVal]
              have h1z : ¬ (1 : ℕ) = 0 := by omega
              simp only [ha0, hb0, ha2k, hb2k, hap, hbp, h1z, ↓reduceIte]
    rcases lt_trichotomy u.1 w.1 with hlt | heq | hgt
    · have hiff : (u.1 + 1 = w.1 ∨ w.1 + 1 = u.1 ∨
          (u.1 = 0 ∧ w.1 = 2 * k + 1 - 1) ∨ (w.1 = 0 ∧ u.1 = 2 * k + 1 - 1)) ↔
          (u.1 + 1 = w.1 ∨ (u.1 = 0 ∧ w.1 = 2 * k)) := by omega
      rw [hiff]
      exact symm_adj hlt
    · refine ⟨fun h ↦ by omega, fun hall ↦ False.elim (hall ⟨0, by omega⟩
        (congrArg (fun x ↦ M x ⟨0, by omega⟩) (Fin.ext heq)))⟩
    · have hiff : (u.1 + 1 = w.1 ∨ w.1 + 1 = u.1 ∨
          (u.1 = 0 ∧ w.1 = 2 * k + 1 - 1) ∨ (w.1 = 0 ∧ u.1 = 2 * k + 1 - 1)) ↔
          (w.1 + 1 = u.1 ∨ (w.1 = 0 ∧ u.1 = 2 * k)) := by omega
      rw [hiff]
      exact (symm_adj hgt).trans ⟨fun h j hEq ↦ h j hEq.symm, fun h j hEq ↦ h j hEq.symm⟩

/-- Cycle upper bound: for every `3 ≤ n` with `n ≠ 4`,
`\mathrm{drn}(C_n) ≤ \lceil n / 2 \rceil + 1 = (n + 1) / 2 + 1`. -/
theorem derangementRepNum_cycleGraph_le {n : ℕ} (hn : 3 ≤ n) (hn4 : n ≠ 4) :
    derangementRepNum (SimpleGraph.cycleGraph n) ≤ (n + 1) / 2 + 1 := by
  by_cases h9 : n ≤ 9
  · exact derangementRepNum_small_cycles hn h9 hn4
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hk5 : 5 ≤ k := by omega
      have hceil : (2 * k + 1) / 2 + 1 = k + 1 := by omega
      rw [hceil]
      exact derangementRepNum_le_of_isDerangementRepresentable
        (isDerangementRepresentable_cycleGraph_two_mul_of_ge_five hk5)
    · have hk5 : 5 ≤ k := by omega
      have hceil : (2 * k + 1 + 1) / 2 + 1 = k + 2 := by omega
      rw [hceil]
      exact derangementRepNum_le_of_isDerangementRepresentable
        (isDerangementRepresentable_cycleGraph_two_mul_add_one_of_ge_five hk5)

/-- Explicit `10 × 6` derangement representation array for `C_{10}` (0-indexed, ordered by cycle
vertices `0, …, 9`). -/
def exampleC10Matrix : Fin 10 → Fin 6 → Fin 6 :=
  ![![5, 0, 3, 1, 4, 2],
    ![0, 1, 5, 2, 3, 4],
    ![5, 3, 1, 4, 2, 0],
    ![1, 0, 2, 5, 3, 4],
    ![5, 1, 4, 2, 0, 3],
    ![2, 0, 1, 3, 5, 4],
    ![5, 4, 2, 0, 3, 1],
    ![3, 0, 1, 2, 4, 5],
    ![5, 2, 0, 3, 1, 4],
    ![4, 5, 1, 2, 3, 0]]

/-- `exampleC10Matrix` is a valid derangement `6`-representation array for `C_{10}`. -/
theorem isDerangementMatrix_exampleC10Matrix :
    IsDerangementMatrix (SimpleGraph.cycleGraph 10) exampleC10Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide) (by decide)

/-- Explicit `11 × 7` derangement representation array for `C_{11}` (0-indexed, ordered by cycle
vertices `0, …, 10`). -/
def exampleC11Matrix : Fin 11 → Fin 7 → Fin 7 :=
  ![![5, 0, 6, 1, 2, 3, 4],
    ![6, 5, 0, 3, 1, 4, 2],
    ![0, 6, 1, 5, 2, 3, 4],
    ![6, 5, 3, 1, 4, 2, 0],
    ![1, 6, 0, 2, 5, 3, 4],
    ![6, 5, 1, 4, 2, 0, 3],
    ![2, 6, 0, 1, 3, 5, 4],
    ![6, 5, 4, 2, 0, 3, 1],
    ![3, 6, 0, 1, 2, 4, 5],
    ![6, 5, 2, 0, 3, 1, 4],
    ![2, 6, 5, 3, 4, 0, 1]]

/-- `exampleC11Matrix` is a valid derangement `7`-representation array for `C_{11}`. -/
theorem isDerangementMatrix_exampleC11Matrix :
    IsDerangementMatrix (SimpleGraph.cycleGraph 11) exampleC11Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide) (by decide)

end CycleUpperBound

/-! ### Path upper bound -/

section PathUpperBound

private def p8Matrix : Fin 8 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![0, 2, 1, 3], ![1, 3, 2, 0],
    ![0, 2, 3, 1], ![1, 0, 2, 3], ![0, 3, 1, 2], ![1, 2, 0, 3]]

private lemma isDerangementMatrix_p8Matrix :
    IsDerangementMatrix (SimpleGraph.pathGraph 8) p8Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide) (by decide)

private def pathGraphEmbeddingOfLE {m n : ℕ} (hmn : m ≤ n) :
    SimpleGraph.pathGraph m ↪g SimpleGraph.pathGraph n where
  toEmbedding := Fin.castLEEmb hmn
  map_rel_iff' := by
    intro i j
    simp [SimpleGraph.pathGraph_adj]

private def pathNMatrixVal (k r c : ℕ) : ℕ :=
  if r < k - 1 then
    if c = r then r + 1 else if c = r + 1 then k else c
  else
    if c = k - 1 then k else c

private lemma pathNMatrixVal_lt {k r c : ℕ} (hc : c < k) :
    pathNMatrixVal k r c < k + 1 := by
  dsimp only [pathNMatrixVal]
  split_ifs <;> omega

private lemma pathNMatrixVal_inj {k r c₁ c₂ : ℕ} (hc₁ : c₁ < k) (hc₂ : c₂ < k)
    (h : pathNMatrixVal k r c₁ = pathNMatrixVal k r c₂) : c₁ = c₂ := by
  dsimp only [pathNMatrixVal] at h
  split_ifs at h <;> omega

private lemma pathNMatrixVal_fixed_collision {k r s : ℕ} (hk : 5 ≤ k) :
    ∃ c : ℕ, c < k ∧ pathNMatrixVal k r c = c ∧ pathNMatrixVal k s c = c := by
  have hcheck : ∀ x c : ℕ, (x < k - 1 → c ≠ x ∧ c ≠ x + 1) →
      (¬ x < k - 1 → c ≠ k - 1) → pathNMatrixVal k x c = c := by
    intro x c h1 h2
    dsimp only [pathNMatrixVal]
    split_ifs with hxk hc1 hc2 hc3
    · exact absurd hc1 (h1 hxk).1
    · exact absurd hc2 (h1 hxk).2
    · rfl
    · exact absurd hc3 (h2 hxk)
    · rfl
  by_cases h0 : (r < k - 1 → 0 ≠ r ∧ 0 ≠ r + 1) ∧ (¬ r < k - 1 → 0 ≠ k - 1) ∧
      (s < k - 1 → 0 ≠ s ∧ 0 ≠ s + 1) ∧ (¬ s < k - 1 → 0 ≠ k - 1)
  · exact ⟨0, by omega, hcheck r 0 h0.1 h0.2.1, hcheck s 0 h0.2.2.1 h0.2.2.2⟩
  · by_cases h1 : (r < k - 1 → 1 ≠ r ∧ 1 ≠ r + 1) ∧ (¬ r < k - 1 → 1 ≠ k - 1) ∧
        (s < k - 1 → 1 ≠ s ∧ 1 ≠ s + 1) ∧ (¬ s < k - 1 → 1 ≠ k - 1)
    · exact ⟨1, by omega, hcheck r 1 h1.1 h1.2.1, hcheck s 1 h1.2.2.1 h1.2.2.2⟩
    · by_cases h2 : (r < k - 1 → 2 ≠ r ∧ 2 ≠ r + 1) ∧ (¬ r < k - 1 → 2 ≠ k - 1) ∧
          (s < k - 1 → 2 ≠ s ∧ 2 ≠ s + 1) ∧ (¬ s < k - 1 → 2 ≠ k - 1)
      · exact ⟨2, by omega, hcheck r 2 h2.1 h2.2.1, hcheck s 2 h2.2.2.1 h2.2.2.2⟩
      · by_cases h3 : (r < k - 1 → 3 ≠ r ∧ 3 ≠ r + 1) ∧ (¬ r < k - 1 → 3 ≠ k - 1) ∧
            (s < k - 1 → 3 ≠ s ∧ 3 ≠ s + 1) ∧ (¬ s < k - 1 → 3 ≠ k - 1)
        · exact ⟨3, by omega, hcheck r 3 h3.1 h3.2.1, hcheck s 3 h3.2.2.1 h3.2.2.2⟩
        · exact ⟨4, by omega,
            hcheck r 4 (fun _ ↦ by omega) (fun _ ↦ by omega),
            hcheck s 4 (fun _ ↦ by omega) (fun _ ↦ by omega)⟩

private def evenPathMatrixVal (k v j : ℕ) : ℕ :=
  let r := v / 2
  if v % 2 = 0 then
    if j = 0 then k else idemVal k r (j - 1)
  else
    if j = 0 then r else pathNMatrixVal k r (j - 1)

private lemma evenPathMatrixVal_lt {k v j : ℕ} (hk : 5 ≤ k) (hv : v < 2 * k) (hj : j < k + 1) :
    evenPathMatrixVal k v j < k + 1 := by
  dsimp only [evenPathMatrixVal]
  split_ifs with hp hj0 hj0'
  · omega
  · have := idemVal_lt (by omega) (by omega) (by omega : v / 2 < k) (by omega : j - 1 < k); omega
  · omega
  · exact pathNMatrixVal_lt (by omega)

private lemma isDerangementRepresentable_pathGraph_two_mul_of_ge_five {k : ℕ} (hk : 5 ≤ k) :
    IsDerangementRepresentable (SimpleGraph.pathGraph (2 * k)) (k + 1) := by
  let M : Fin (2 * k) → Fin (k + 1) → Fin (k + 1) :=
    fun v j ↦ ⟨evenPathMatrixVal k v.1 j.1, evenPathMatrixVal_lt hk v.2 j.2⟩
  refine IsDerangementMatrix.isDerangementRepresentable (M := M) ⟨?_, ?_, ?_⟩
  · intro v j₁ j₂ hEq
    have hv := congrArg Fin.val hEq
    have hv_lt := v.2; have hj₁ := j₁.2; have hj₂ := j₂.2
    dsimp only [M, evenPathMatrixVal] at hv
    apply Fin.ext
    by_cases hp : v.1 % 2 = 0
    · simp only [hp, ↓reduceIte] at hv
      split_ifs at hv with h1 h2 h2
      · omega
      · have := idemVal_lt (by omega) (by omega) (by omega : v.1 / 2 < k) (by omega : j₂.1 - 1 < k)
        omega
      · have := idemVal_lt (by omega) (by omega) (by omega : v.1 / 2 < k) (by omega : j₁.1 - 1 < k)
        omega
      · have hinj := idemVal_row_inj (by omega) (by omega) (by omega : v.1 / 2 < k)
          (by omega : j₁.1 - 1 < k) (by omega : j₂.1 - 1 < k) hv
        omega
    · simp only [hp, ↓reduceIte] at hv
      split_ifs at hv with h1 h2 h2
      · omega
      · dsimp only [pathNMatrixVal] at hv; split_ifs at hv <;> omega
      · dsimp only [pathNMatrixVal] at hv; split_ifs at hv <;> omega
      · have hinj := pathNMatrixVal_inj (by omega : j₁.1 - 1 < k) (by omega : j₂.1 - 1 < k) hv
        omega
  · intro u w hEq
    have h0 := congrArg Fin.val (congr_fun hEq ⟨0, by omega⟩)
    have hu := u.2; have hw := w.2
    dsimp only [M, evenPathMatrixVal] at h0
    by_cases hup : u.1 % 2 = 0 <;> by_cases hwp : w.1 % 2 = 0
    · by_cases huv : u.1 / 2 = w.1 / 2
      · exact Fin.ext (by omega)
      · have hcol := congrArg Fin.val (congr_fun hEq ⟨u.1 / 2 + 1, by omega⟩)
        dsimp only [M, evenPathMatrixVal] at hcol
        have hnz : ¬ u.1 / 2 + 1 = 0 := by omega
        simp only [hup, hwp, hnz, ↓reduceIte, Nat.add_sub_cancel] at hcol
        rw [idemVal_diag (by omega) (by omega) (by omega)] at hcol
        exact absurd (idemVal_ne_self_of_ne (by omega) (by omega) (by omega) (by omega)
          (Ne.symm huv)) (not_not.mpr hcol.symm)
    · simp only [hup, hwp, ↓reduceIte] at h0; omega
    · simp only [hup, hwp, ↓reduceIte] at h0; omega
    · simp only [hup, hwp, ↓reduceIte] at h0; exact Fin.ext (by omega)
  · intro u w
    rw [SimpleGraph.pathGraph_adj]
    have hu := u.2; have hw := w.2
    constructor
    · intro hp j hEq
      have hj := j.2
      have hv := congrArg Fin.val hEq
      dsimp only [M, evenPathMatrixVal] at hv
      have check_pair : ∀ {r s : ℕ}, r < k → s < k → (s + 1 = r ∨ r = s) →
          (if j.1 = 0 then k else idemVal k r (j.1 - 1)) =
            (if j.1 = 0 then s else pathNMatrixVal k s (j.1 - 1)) → False := by
        intro r s hr hs hns heq
        split_ifs at heq with hj0
        · omega
        · have hq : j.1 - 1 < k := by omega
          have hlt := idemVal_lt (by omega) (by omega) hr hq
          have hdiag_r := idemVal_diag (by omega) (by omega) hr
          dsimp only [pathNMatrixVal] at heq
          rcases hns with rfl | rfl
          · by_cases hsk : s < k - 1
            · simp only [hsk, ↓reduceIte] at heq
              split_ifs at heq with h1 h2
              · exact idemVal_row_inj (by omega) (by omega) hr hq hr
                  (heq.trans hdiag_r.symm) |> fun h ↦ by omega
              · omega
              · exact idemVal_ne_self_of_ne (by omega) (by omega) hr hq (by omega) heq
            · omega
          · by_cases hsk : r < k - 1
            · simp only [hsk, ↓reduceIte] at heq
              split_ifs at heq with h1 h2
              · subst h1; omega
              · omega
              · exact idemVal_ne_self_of_ne (by omega) (by omega) hr hq (by omega) heq
            · simp only [hsk, ↓reduceIte] at heq
              split_ifs at heq with h1
              · omega
              · exact idemVal_ne_self_of_ne (by omega) (by omega) hr hq (by omega) heq
      by_cases hup : u.1 % 2 = 0 <;> by_cases hwp : w.1 % 2 = 0
      · omega
      · simp only [hup, hwp, ↓reduceIte] at hv
        exact check_pair (by omega) (by omega) (by omega) hv
      · simp only [hup, hwp, ↓reduceIte] at hv
        exact check_pair (by omega) (by omega) (by omega) hv.symm
      · omega
    · intro hall
      by_contra hnot
      by_cases hup : u.1 % 2 = 0 <;> by_cases hwp : w.1 % 2 = 0
      · exact hall ⟨0, by omega⟩ (Fin.ext (by dsimp [M, evenPathMatrixVal]; simp [hup, hwp]))
      · refine hall ⟨u.1 / 2 + 1, by omega⟩ (Fin.ext ?_)
        dsimp only [M, evenPathMatrixVal]
        have h0 : ¬ u.1 / 2 + 1 = 0 := by omega
        simp only [hup, hwp, h0, ↓reduceIte, Nat.add_sub_cancel]
        rw [idemVal_diag (by omega) (by omega) (by omega)]
        dsimp only [pathNMatrixVal]; split_ifs <;> omega
      · refine hall ⟨w.1 / 2 + 1, by omega⟩ (Fin.ext ?_)
        dsimp only [M, evenPathMatrixVal]
        have h0 : ¬ w.1 / 2 + 1 = 0 := by omega
        simp only [hup, hwp, h0, ↓reduceIte, Nat.add_sub_cancel]
        rw [idemVal_diag (by omega) (by omega) (by omega)]
        dsimp only [pathNMatrixVal]; split_ifs <;> omega
      · obtain ⟨c, hc, hrc, hsc⟩ := pathNMatrixVal_fixed_collision (r := u.1 / 2) (s := w.1 / 2) hk
        refine hall ⟨c + 1, by omega⟩ (Fin.ext ?_)
        dsimp only [M, evenPathMatrixVal]
        have h0 : ¬ c + 1 = 0 := by omega
        simp only [hup, hwp, h0, ↓reduceIte, Nat.add_sub_cancel]
        exact hrc.trans hsc.symm

/-- Path upper bound: for every `4 < n`,
`\mathrm{drn}(P_n) ≤ \lceil n / 2 \rceil + 1 = (n + 1) / 2 + 1`. -/
theorem derangementRepNum_pathGraph_le {n : ℕ} (hn : 4 < n) :
    derangementRepNum (SimpleGraph.pathGraph n) ≤ (n + 1) / 2 + 1 := by
  by_cases h8 : n ≤ 8
  · have hle8 : derangementRepNum (SimpleGraph.pathGraph 8) ≤ 4 :=
      derangementRepNum_le_of_isDerangementRepresentable
        isDerangementMatrix_p8Matrix.isDerangementRepresentable
    have hmono := derangementRepNum_le_of_embedding (pathGraphEmbeddingOfLE h8)
    omega
  · let k := (n + 1) / 2
    have hk5 : 5 ≤ k := by omega
    have hnk : n ≤ 2 * k := by omega
    have h2k : derangementRepNum (SimpleGraph.pathGraph (2 * k)) ≤ k + 1 :=
      derangementRepNum_le_of_isDerangementRepresentable
        (isDerangementRepresentable_pathGraph_two_mul_of_ge_five hk5)
    exact (derangementRepNum_le_of_embedding (pathGraphEmbeddingOfLE hnk)).trans h2k

/-- Explicit `9 × 6` derangement representation array for `P_9` (0-indexed, ordered by path
vertices `0, …, 8`). -/
def exampleP9Matrix : Fin 9 → Fin 6 → Fin 6 :=
  ![![5, 0, 3, 1, 4, 2],
    ![0, 1, 5, 2, 3, 4],
    ![5, 3, 1, 4, 2, 0],
    ![1, 0, 2, 5, 3, 4],
    ![5, 1, 4, 2, 0, 3],
    ![2, 0, 1, 3, 5, 4],
    ![5, 4, 2, 0, 3, 1],
    ![3, 0, 1, 2, 4, 5],
    ![5, 2, 0, 3, 1, 4]]

/-- `exampleP9Matrix` is a valid derangement `6`-representation array for `P_9`. -/
theorem isDerangementMatrix_exampleP9Matrix :
    IsDerangementMatrix (SimpleGraph.pathGraph 9) exampleP9Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide) (by decide)

/-- Explicit `10 × 6` derangement representation array for `P_{10}` (0-indexed, ordered by path
vertices `0, …, 9`). -/
def exampleP10Matrix : Fin 10 → Fin 6 → Fin 6 :=
  ![![5, 0, 3, 1, 4, 2],
    ![0, 1, 5, 2, 3, 4],
    ![5, 3, 1, 4, 2, 0],
    ![1, 0, 2, 5, 3, 4],
    ![5, 1, 4, 2, 0, 3],
    ![2, 0, 1, 3, 5, 4],
    ![5, 4, 2, 0, 3, 1],
    ![3, 0, 1, 2, 4, 5],
    ![5, 2, 0, 3, 1, 4],
    ![4, 0, 1, 2, 3, 5]]

/-- `exampleP10Matrix` is a valid derangement `6`-representation array for `P_{10}`. -/
theorem isDerangementMatrix_exampleP10Matrix :
    IsDerangementMatrix (SimpleGraph.pathGraph 10) exampleP10Matrix :=
  isDerangementMatrix_of_fin_checks (by decide) (by decide) (by decide)

end PathUpperBound

/-! ### Complete graphs minus cliques -/

section CompleteGraphMinusClique

private def cliqueBlockRectVal (n r i j : ℕ) : ℕ :=
  if j < r then
    if i ≤ j then j - i else r + j - i
  else
    r + (if i ≤ j - r then (j - r) - i else (n - r) + (j - r) - i)

private lemma cliqueBlockRectVal_lt {n r i j : ℕ} (hnr : 2 * r ≤ n) (hi : i < r) (hj : j < n) :
    cliqueBlockRectVal n r i j < n := by
  dsimp only [cliqueBlockRectVal]
  split_ifs <;> omega

private def cliqueBlockRect {n r : ℕ} (hnr : 2 * r ≤ n) (i : Fin r) (j : Fin n) : Fin n :=
  ⟨cliqueBlockRectVal n r i.1 j.1, cliqueBlockRectVal_lt hnr i.2 j.2⟩

private lemma isLatinRectangle_cliqueBlockRect {n r : ℕ} (hnr : 2 * r ≤ n) :
    IsLatinRectangle (cliqueBlockRect hnr) := by
  rw [isLatinRectangle_iff]
  refine ⟨fun i j₁ j₂ hEq ↦ ?_, fun j i₁ i₂ hEq ↦ ?_⟩
  · have hv := congrArg Fin.val hEq
    have hi := i.2; have hj₁ := j₁.2; have hj₂ := j₂.2
    dsimp only [cliqueBlockRect, cliqueBlockRectVal] at hv
    apply Fin.ext
    by_cases h1 : j₁.1 < r <;> by_cases h2 : j₂.1 < r
    · simp only [h1, h2, ↓reduceIte] at hv; split_ifs at hv <;> omega
    · simp only [h1, h2, ↓reduceIte] at hv; split_ifs at hv <;> omega
    · simp only [h1, h2, ↓reduceIte] at hv; split_ifs at hv <;> omega
    · simp only [h1, h2, ↓reduceIte] at hv; split_ifs at hv <;> omega
  · have hv := congrArg Fin.val hEq
    have hi₁ := i₁.2; have hi₂ := i₂.2; have hj := j.2
    dsimp only [cliqueBlockRect, cliqueBlockRectVal] at hv
    apply Fin.ext
    by_cases hjr : j.1 < r
    · simp only [hjr, ↓reduceIte] at hv; split_ifs at hv <;> omega
    · simp only [hjr, ↓reduceIte] at hv; split_ifs at hv <;> omega

/-- When `1 < r < n`, `completeGraphMinus n (⊤ : SimpleGraph (Fin r))` (`K_n - K_r`) is
derangement `max n (2 * r)`-representable. -/
theorem isDerangementRepresentable_completeGraphMinus_top_max {n r : ℕ}
    (hr : 1 < r) (hrn : r < n) :
    IsDerangementRepresentable (completeGraphMinus n (⊤ : SimpleGraph (Fin r)))
      (max n (2 * r)) := by
  let k := max n (2 * r)
  have hnk : n ≤ k := Nat.le_max_left n (2 * r)
  have h2rk : 2 * r ≤ k := Nat.le_max_right n (2 * r)
  have hrk : r < k := lt_of_lt_of_le hrn hnk
  let emb : Fin r ↪ Fin k := Fin.castLEEmb (Nat.le_of_lt hrk)
  obtain ⟨L, hL⟩ := (isLatinRectangle_cliqueBlockRect h2rk).exists_latinSquare_comp_embedding emb
  have hL_ge : ∀ (u j : Fin k), ¬ u.1 < r → j.1 < r → r ≤ (L u j).1 := by
    intro u j hur hjr
    by_contra hlt
    let s := (L u j).1
    let i₀ : Fin r := ⟨if s ≤ j.1 then j.1 - s else r + j.1 - s, by split_ifs <;> omega⟩
    have hi₀_eq : L (emb i₀) j = L u j := by
      rw [hL]
      apply Fin.ext
      change cliqueBlockRectVal k r i₀.1 j.1 = s
      dsimp only [cliqueBlockRectVal, i₀]
      simp only [hjr, ↓reduceIte]
      split_ifs <;> omega
    have hu_eq : emb i₀ = u := (L.col_bijective j).injective hi₀_eq
    exact hur (by rw [← hu_eq]; exact i₀.2)
  have hL_tail_ge : ∀ (i : Fin r) (j : Fin k), ¬ j.1 < r → r ≤ (L (emb i) j).1 := by
    intro i j hjr
    rw [hL]
    change r ≤ cliqueBlockRectVal k r i.1 j.1
    dsimp only [cliqueBlockRectVal]
    simp only [hjr, ↓reduceIte]
    omega
  let castU (u : Fin n) : Fin k := Fin.castLE hnk u
  let M : Fin n → Fin k → Fin k := fun u j ↦
    if u.1 < r ∧ j.1 < r then j else L (castU u) j
  refine IsDerangementMatrix.isDerangementRepresentable (M := M) ⟨?_, ?_, ?_⟩
  · intro u j₁ j₂ hEq
    dsimp only [M] at hEq
    by_cases hur : u.1 < r
    · have hu_emb : emb ⟨u.1, hur⟩ = castU u := Fin.ext rfl
      by_cases hj₁ : j₁.1 < r <;> by_cases hj₂ : j₂.1 < r
      · simp only [hur, hj₁, hj₂, and_self, ↓reduceIte] at hEq; exact hEq
      · simp only [hur, hj₁, hj₂, and_self, and_false, ↓reduceIte] at hEq
        have hge := hL_tail_ge ⟨u.1, hur⟩ j₂ hj₂
        rw [hu_emb, ← hEq] at hge; omega
      · simp only [hur, hj₁, hj₂, and_self, and_false, ↓reduceIte] at hEq
        have hge := hL_tail_ge ⟨u.1, hur⟩ j₁ hj₁
        rw [hu_emb, hEq] at hge; omega
      · simp only [hur, hj₁, hj₂, and_false, ↓reduceIte] at hEq
        exact (L.row_bijective (castU u)).injective hEq
    · simp only [hur, false_and, ↓reduceIte] at hEq
      exact (L.row_bijective (castU u)).injective hEq
  · intro u w hEq
    let jr : Fin k := ⟨r, hrk⟩
    have hjr : ¬ jr.1 < r := by dsimp [jr]; omega
    have hcol := congr_fun hEq jr
    dsimp only [M] at hcol
    simp only [hjr, and_false, ↓reduceIte] at hcol
    exact (Fin.castLE_injective hnk) ((L.col_bijective jr).injective hcol)
  · intro u w
    rw [completeGraphMinus_adj]
    simp only [SimpleGraph.top_adj]
    constructor
    · rintro ⟨hne, hnot⟩ j hEq
      have hne_k : castU u ≠ castU w := fun h ↦ hne (Fin.castLE_injective hnk h)
      dsimp only [M] at hEq
      by_cases hjr : j.1 < r
      · by_cases hur : u.1 < r <;> by_cases hwr : w.1 < r
        · exact hnot hur hwr (fun h ↦ hne (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)))
        · simp only [hur, hwr, hjr, and_self, false_and, ↓reduceIte] at hEq
          have hge := hL_ge (castU w) j hwr hjr
          rw [← hEq] at hge; omega
        · simp only [hur, hwr, hjr, and_self, false_and, ↓reduceIte] at hEq
          have hge := hL_ge (castU u) j hur hjr
          rw [hEq] at hge; omega
        · simp only [hur, hwr, false_and, ↓reduceIte] at hEq
          exact hne_k ((L.col_bijective j).injective hEq)
      · simp only [hjr, and_false, ↓reduceIte] at hEq
        exact hne_k ((L.col_bijective j).injective hEq)
    · intro hall
      refine ⟨fun h ↦ hall ⟨0, by omega⟩ (congrArg (fun x ↦ M x ⟨0, by omega⟩) h),
        fun hur hwr _ ↦ hall ⟨0, by omega⟩ ?_⟩
      dsimp only [M]
      have h0 : 0 < r := by omega
      simp [hur, hwr, h0]

/-- When `1 < r` and `2 * r ≤ n`, `completeGraphMinus n (⊤ : SimpleGraph (Fin r))` (`K_n - K_r`)
is derangement `n`-representable. -/
theorem isDerangementRepresentable_completeGraphMinus_top_of_two_mul_le {n r : ℕ}
    (hr : 1 < r) (hnr : 2 * r ≤ n) :
    IsDerangementRepresentable (completeGraphMinus n (⊤ : SimpleGraph (Fin r))) n := by
  simpa [Nat.max_eq_left hnr] using
    isDerangementRepresentable_completeGraphMinus_top_max (n := n) hr (by omega)

/-- Upper bound `\mathrm{drn}(K_n - K_r) ≤ \max(n, 2r)` for `1 < r < n`. -/
theorem derangementRepNum_completeGraphMinus_top_le {n r : ℕ} (hr : 1 < r) (hrn : r < n) :
    derangementRepNum (completeGraphMinus n (⊤ : SimpleGraph (Fin r))) ≤ max n (2 * r) :=
  derangementRepNum_le_of_isDerangementRepresentable
    (isDerangementRepresentable_completeGraphMinus_top_max hr hrn)

end CompleteGraphMinusClique

end Papers.arxiv_2404_13424
