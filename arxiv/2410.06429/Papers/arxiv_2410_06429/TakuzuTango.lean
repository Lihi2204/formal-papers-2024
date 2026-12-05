module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mata Ali, Edgar Mencia, "A QUBO
   Formulation for the Generalized LinkedIn Queens and Takuzu/Tango Game", arXiv:2410.06429,
   https://arxiv.org/abs/2410.06429. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06429.GeneralizedQueens
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Takuzu, LinkedIn's Tango (TTP), Signed-Graph Variable Elimination, and Generalizations

This module formalizes Section 3 of `arXiv:2410.06429`:

* **Problem definitions** (Sec. 3.1, `main.tex:437–520`): row/column regularity, horizontal and
  vertical no-3-in-a-row constraints (proved equivalent to triple sums in `{1, 2}`), equal (`=`)
  and cross (`x`) constraints, and global non-repetition of rows and columns (proved equivalent to
  inner products `< M/2` and `< N/2` under regularity, `main.tex:505–512`).
* **Trivial variable-fixing propagation rules** (Sec. 3.2, `main.tex:525–532`): initial cells,
  `=`/`x` propagation, row/column saturation, and flanking of adjacent equal pairs.
* **TTP QUBO formulation** (Sec. 3.2, `main.tex:533–606`): `Q_HR`, `Q_VR`, `Q_Hr`, `Q_Vr`,
  `Q_He`, `Q_Ve`, `Q_Hc`, `Q_Vc`, exact minimum energy `(N * M - N - M) / 2` (`main.tex:605`),
  and exact ground-state characterization.
* **Signed-graph variable elimination & exact variable count** (Sec. 3.2, `main.tex:566–592`):
  exact bijection and QUBO reduction via connected components of the signed `=`/`x` graph;
  exact free-variable count `N * M - |A_I0| - |A_I1| - |E|` when the constraint graph is acyclic
  with at most one initialized cell per component; plus counterexamples showing that cycles or
  initialized edges can exceed `main.tex:591`.
* **All five TTP generalizations** (Sec. 3.3, `main.tex:607–656`): unbalanced regularity (with
  corrected inner column limit `M` vs `main.tex:613`), diagonal repetition (`Q_DLR`, `Q_DRR`),
  colored regions, toroidal and cylindrical boards, and long-distance `=`/`x` with equality regions.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_06429

noncomputable section

/-! ### Section 3.1: Takuzu, Tango, and TTP Definitions -/

/-- Three pairwise distinct cells have count in `{1, 2}` iff they are not all equal
(`main.tex:480–488`). -/
theorem countTrue_triple_iff_not_three_equal {ι : Type*} [DecidableEq ι]
    {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : ι → Bool) :
    (countTrue ({a, b, c} : Finset ι) x = 1 ∨ countTrue ({a, b, c} : Finset ι) x = 2) ↔
      ¬(x a = x b ∧ x b = x c) := by
  rw [countTrue_eq_card_filter]
  have hcard : (({a, b, c} : Finset ι).filter fun i ↦ x i = true).card =
      (if x a = true then 1 else 0) + (if x b = true then 1 else 0) +
        (if x c = true then 1 else 0) := by
    rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
    by_cases ha : x a = true <;> by_cases hb : x b = true <;> by_cases hc : x c = true <;>
      simp [ha, hb, hc, hab, hac, hbc]
  rw [hcard]
  cases x a <;> cases x b <;> cases x c <;> simp

/-- Horizontal triple `{(i, j), (i, j + 1), (i, j + 2)}` on an `N × M` board (`j < M - 2`). -/
@[expose]
def horizTriple (N M : ℕ) (i : Fin N) (j : Fin (M - 2)) : Finset (Fin N × Fin M) :=
  {(i, ⟨j.val, by omega⟩), (i, ⟨j.val + 1, by omega⟩), (i, ⟨j.val + 2, by omega⟩)}

/-- Vertical triple `{(i, j), (i + 1, j), (i + 2, j)}` on an `N × M` board (`i < N - 2`). -/
@[expose]
def vertTriple (N M : ℕ) (i : Fin (N - 2)) (j : Fin M) : Finset (Fin N × Fin M) :=
  {(⟨i.val, by omega⟩, j), (⟨i.val + 1, by omega⟩, j), (⟨i.val + 2, by omega⟩, j)}

/-- Row regularity: every row has equally many zeros and ones (`∑_j x_{ij} = M / 2`,
`main.tex:472–475`). -/
def RowRegular (N M : ℕ) (x : Fin N × Fin M → Bool) : Prop :=
  ∀ i : Fin N, 2 * countTrue (rowCells N M i) x = M

instance (N M : ℕ) (x : Fin N × Fin M → Bool) : Decidable (RowRegular N M x) :=
  inferInstanceAs (Decidable (∀ i : Fin N, 2 * countTrue (rowCells N M i) x = M))

/-- Column regularity: every column has equally many zeros and ones (`∑_i x_{ij} = N / 2`,
`main.tex:476–479`). -/
def ColRegular (N M : ℕ) (x : Fin N × Fin M → Bool) : Prop :=
  ∀ j : Fin M, 2 * countTrue (colCells N M j) x = N

instance (N M : ℕ) (x : Fin N × Fin M → Bool) : Decidable (ColRegular N M x) :=
  inferInstanceAs (Decidable (∀ j : Fin M, 2 * countTrue (colCells N M j) x = N))

/-- Horizontal non-repetition: no 3 consecutive equal values in any row (`main.tex:484–488`). -/
def NoHorizTriple (N M : ℕ) (x : Fin N × Fin M → Bool) : Prop :=
  ∀ (i : Fin N) (j : Fin (M - 2)),
    countTrue (horizTriple N M i j) x = 1 ∨ countTrue (horizTriple N M i j) x = 2

instance (N M : ℕ) (x : Fin N × Fin M → Bool) : Decidable (NoHorizTriple N M x) :=
  inferInstanceAs (Decidable (∀ (i : Fin N) (j : Fin (M - 2)),
    countTrue (horizTriple N M i j) x = 1 ∨ countTrue (horizTriple N M i j) x = 2))

/-- Vertical non-repetition: no 3 consecutive equal values in any column (`main.tex:480–483`). -/
def NoVertTriple (N M : ℕ) (x : Fin N × Fin M → Bool) : Prop :=
  ∀ (i : Fin (N - 2)) (j : Fin M),
    countTrue (vertTriple N M i j) x = 1 ∨ countTrue (vertTriple N M i j) x = 2

instance (N M : ℕ) (x : Fin N × Fin M → Bool) : Decidable (NoVertTriple N M x) :=
  inferInstanceAs (Decidable (∀ (i : Fin (N - 2)) (j : Fin M),
    countTrue (vertTriple N M i j) x = 1 ∨ countTrue (vertTriple N M i j) x = 2))

/-- Core TTP constraints encoded in the QUBO `Q_HR + Q_VR + Q_Hr + Q_Vr`:
row/column regularity and horizontal/vertical no-3-in-a-row. -/
def IsTTPCore (N M : ℕ) (x : Fin N × Fin M → Bool) : Prop :=
  RowRegular N M x ∧ ColRegular N M x ∧ NoHorizTriple N M x ∧ NoVertTriple N M x

/-- Full Takuzu solution: core TTP constraints plus global non-repetition of rows and columns
(`main.tex:440–445`). -/
def IsTakuzu (N M : ℕ) (A_I0 A_I1 : Finset (Fin N × Fin M)) (x : Fin N × Fin M → Bool) : Prop :=
  IsTTPCore N M x ∧
  (∀ c ∈ A_I0, x c = false) ∧
  (∀ c ∈ A_I1, x c = true) ∧
  (∀ a b : Fin N, a ≠ b → (fun j ↦ x (a, j)) ≠ (fun j ↦ x (b, j))) ∧
  (∀ a b : Fin M, a ≠ b → (fun i ↦ x (i, a)) ≠ (fun i ↦ x (i, b)))

/-- Full Tango / TTP solution with equal (`=`) and cross (`x`) pair constraints and initial values
(`main.tex:451–504`). -/
def IsTango (N M : ℕ) (A_I0 A_I1 : Finset (Fin N × Fin M))
    (eqPairs crossPairs : Finset ((Fin N × Fin M) × (Fin N × Fin M)))
    (x : Fin N × Fin M → Bool) : Prop :=
  IsTTPCore N M x ∧
  (∀ c ∈ A_I0, x c = false) ∧
  (∀ c ∈ A_I1, x c = true) ∧
  (∀ p ∈ eqPairs, x p.1 = x p.2) ∧
  (∀ p ∈ crossPairs, x p.1 ≠ x p.2)

/-- **Global Row Non-Repetition Equivalence** (`main.tex:505–508`):
under row regularity, two rows `a` and `b` have distinct binary patterns iff the sum of products
`∑_{j=1}^M x_{aj} x_{bj}` is strictly less than `M / 2`. -/
theorem globalNonRepetition_rows_iff {N M : ℕ} {x : Fin N × Fin M → Bool}
    (hreg : RowRegular N M x) (a b : Fin N) :
    (∑ j : Fin M, bit (x (a, j)) * bit (x (b, j))) < (M : ℝ) / 2 ↔
      (fun j ↦ x (a, j)) ≠ (fun j ↦ x (b, j)) := by
  have hsum_a : ∑ j : Fin M, bit (x (a, j)) = (M : ℝ) / 2 := by
    rw [← sum_rowCells_bit, sum_bit_eq_countTrue]
    have h2 : (2 * countTrue (rowCells N M a) x : ℝ) = (M : ℝ) := by exact_mod_cast hreg a
    linarith
  have hsum_b : ∑ j : Fin M, bit (x (b, j)) = (M : ℝ) / 2 := by
    rw [← sum_rowCells_bit, sum_bit_eq_countTrue]
    have h2 : (2 * countTrue (rowCells N M b) x : ℝ) = (M : ℝ) := by exact_mod_cast hreg b
    linarith
  have hle_a : ∑ j : Fin M, bit (x (a, j)) * bit (x (b, j)) ≤ ∑ j : Fin M, bit (x (a, j)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    cases x (a, j) <;> cases x (b, j) <;> simp
  constructor
  · intro hlt heq
    have hprod_eq : ∑ j : Fin M, bit (x (a, j)) * bit (x (b, j)) = ∑ j : Fin M, bit (x (a, j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := congrFun heq j
      rw [← hj, bit_mul_self]
    linarith
  · intro hne
    apply lt_of_le_of_ne (by linarith)
    intro heq
    have heq_a : ∑ j : Fin M, bit (x (a, j)) * bit (x (b, j)) = ∑ j : Fin M, bit (x (a, j)) := by
      linarith
    have hpt : ∀ j : Fin M, bit (x (a, j)) * bit (x (b, j)) = bit (x (a, j)) := by
      have h := (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ show
        bit (x (a, j)) * bit (x (b, j)) ≤ bit (x (a, j)) by
          cases x (a, j) <;> cases x (b, j) <;> simp)).mp heq_a
      exact fun j ↦ h j (Finset.mem_univ j)
    have himp : ∀ j : Fin M, x (a, j) = true → x (b, j) = true := by
      intro j hja
      have h1 := hpt j
      rw [hja, bit_true, one_mul, bit_eq_one_iff] at h1
      exact h1
    -- Since both rows have the same number of `true` entries, subset implies equality.
    have hsub : (Finset.univ.filter fun j : Fin M ↦ x (a, j) = true) ⊆
        (Finset.univ.filter fun j : Fin M ↦ x (b, j) = true) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp j (Finset.mem_filter.mp hj).2⟩
    have hcard_eq : (Finset.univ.filter fun j : Fin M ↦ x (a, j) = true).card =
        (Finset.univ.filter fun j : Fin M ↦ x (b, j) = true).card := by
      have ha_c : ((Finset.univ.filter fun j : Fin M ↦ x (a, j) = true).card : ℝ) =
          (M : ℝ) / 2 := by
        rw [Finset.card_filter, Nat.cast_sum, ← hsum_a]
        refine Finset.sum_congr rfl fun j _ ↦ by cases x (a, j) <;> simp
      have hb_c : ((Finset.univ.filter fun j : Fin M ↦ x (b, j) = true).card : ℝ) =
          (M : ℝ) / 2 := by
        rw [Finset.card_filter, Nat.cast_sum, ← hsum_b]
        refine Finset.sum_congr rfl fun j _ ↦ by cases x (b, j) <;> simp
      exact Nat.cast_injective (ha_c.trans hb_c.symm)
    have hset_eq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    apply hne
    funext j
    have hiff : x (a, j) = true ↔ x (b, j) = true := by
      have hmem := Finset.ext_iff.mp hset_eq j
      simpa using hmem
    cases ha : x (a, j) <;> cases hb : x (b, j) <;> simp_all

/-- **Global Column Non-Repetition Equivalence** (`main.tex:509–512`):
under column regularity, two columns `a` and `b` have distinct binary patterns iff
`∑_{i=1}^N x_{ia} x_{ib} < N / 2`. -/
theorem globalNonRepetition_cols_iff {N M : ℕ} {x : Fin N × Fin M → Bool}
    (hreg : ColRegular N M x) (a b : Fin M) :
    (∑ i : Fin N, bit (x (i, a)) * bit (x (i, b))) < (N : ℝ) / 2 ↔
      (fun i ↦ x (i, a)) ≠ (fun i ↦ x (i, b)) := by
  let xT : Fin M × Fin N → Bool := fun c ↦ x (c.2, c.1)
  have hregT : RowRegular M N xT := by
    intro j
    have heq : countTrue (rowCells M N j) xT = countTrue (colCells N M j) x := by
      have hR : (countTrue (rowCells M N j) xT : ℝ) = (countTrue (colCells N M j) x : ℝ) := by
        rw [← sum_bit_eq_countTrue, ← sum_bit_eq_countTrue, sum_rowCells_bit, sum_colCells_bit]
      exact Nat.cast_injective hR
    rw [heq]
    exact hreg j
  exact globalNonRepetition_rows_iff hregT a b

/-! ### Section 3.2: Trivial Variable-Fixing Propagation Rules (`main.tex:525–532`) -/

/-- Propagation Rule 3 (row saturation, `main.tex:529`): if `M / 2` cells in row `i` are already
`true`, every remaining cell in row `i` must be `false`. -/
theorem ttp_row_saturated_ones {N M : ℕ} {x : Fin N × Fin M → Bool} (hreg : RowRegular N M x)
    (i : Fin N) (S : Finset (Fin M)) (hS : ∀ j ∈ S, x (i, j) = true) (hcard : 2 * S.card = M)
    {j₀ : Fin M} (hj₀ : j₀ ∉ S) : x (i, j₀) = false := by
  by_contra h
  have hj₀t : x (i, j₀) = true := by cases h' : x (i, j₀) <;> simp_all
  have hsub : insert j₀ S ⊆ Finset.univ.filter fun j : Fin M ↦ x (i, j) = true := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀t⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS j hjS⟩
  have hcnt : (Finset.univ.filter fun j : Fin M ↦ x (i, j) = true).card =
      countTrue (rowCells N M i) x := by
    have hR : ((Finset.univ.filter fun j : Fin M ↦ x (i, j) = true).card : ℝ) =
        (countTrue (rowCells N M i) x : ℝ) := by
      rw [← sum_bit_eq_countTrue, sum_rowCells_bit, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by cases x (i, j) <;> simp
    exact Nat.cast_injective hR
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hj₀, hcnt] at hle
  have := hreg i
  omega

/-- Propagation Rule 3 (row zero-saturation, `main.tex:529`): if `M / 2` cells in row `i` are
already `false`, every remaining cell in row `i` must be `true`. -/
theorem ttp_row_saturated_zeros {N M : ℕ} {x : Fin N × Fin M → Bool} (hreg : RowRegular N M x)
    (i : Fin N) (S : Finset (Fin M)) (hS : ∀ j ∈ S, x (i, j) = false) (hcard : 2 * S.card = M)
    {j₀ : Fin M} (hj₀ : j₀ ∉ S) : x (i, j₀) = true := by
  let x' : Fin N × Fin M → Bool := fun c ↦ !(x c)
  have hreg' : RowRegular N M x' := by
    intro r
    have hsum : (countTrue (rowCells N M r) x' : ℝ) + (countTrue (rowCells N M r) x : ℝ) = M := by
      rw [← sum_bit_eq_countTrue, ← sum_bit_eq_countTrue, sum_rowCells_bit, sum_rowCells_bit,
        ← Finset.sum_add_distrib]
      simp only [x', bit_not, sub_add_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    have hnat : countTrue (rowCells N M r) x' + countTrue (rowCells N M r) x = M := by
      exact_mod_cast hsum
    have := hreg r
    omega
  have hS' : ∀ j ∈ S, x' (i, j) = true := fun j hj ↦ by simp [x', hS j hj]
  have hf := ttp_row_saturated_ones hreg' i S hS' hcard hj₀
  simpa [x'] using hf

/-- Propagation Rule 4 (adjacent equal pair flanking on the right, `main.tex:531`): if two
horizontally adjacent cells `(i, j)` and `(i, j + 1)` have the same value `b`, then `(i, j + 2)`
must have the opposite value `!b`. -/
theorem ttp_adj_pair_flank_right {N M : ℕ} {x : Fin N × Fin M → Bool}
    (hrep : NoHorizTriple N M x) (i : Fin N) (j : Fin (M - 2)) (b : Bool)
    (h0 : x (i, ⟨j.val, by omega⟩) = b) (h1 : x (i, ⟨j.val + 1, by omega⟩) = b) :
    x (i, ⟨j.val + 2, by omega⟩) = !b := by
  have htr : countTrue {(i, (⟨j.val, by omega⟩ : Fin M)),
      (i, ⟨j.val + 1, by omega⟩), (i, ⟨j.val + 2, by omega⟩)} x = 1 ∨
      countTrue {(i, (⟨j.val, by omega⟩ : Fin M)),
      (i, ⟨j.val + 1, by omega⟩), (i, ⟨j.val + 2, by omega⟩)} x = 2 := hrep i j
  have hnot := (countTrue_triple_iff_not_three_equal
    (a := (i, (⟨j.val, by omega⟩ : Fin M))) (b := (i, ⟨j.val + 1, by omega⟩))
    (c := (i, ⟨j.val + 2, by omega⟩))
    (by intro h; have := congrArg (fun p : Fin N × Fin M ↦ p.2.val) h; dsimp at this; omega)
    (by intro h; have := congrArg (fun p : Fin N × Fin M ↦ p.2.val) h; dsimp at this; omega)
    (by intro h; have := congrArg (fun p : Fin N × Fin M ↦ p.2.val) h; dsimp at this; omega)
    x).mp htr
  rw [h0, h1] at hnot
  cases b <;> cases h2 : x (i, ⟨j.val + 2, by omega⟩) <;> simp_all

/-- Propagation Rule 4 (adjacent equal pair flanking on the left, `main.tex:531`): if
`(i, j + 1)` and `(i, j + 2)` have the same value `b`, then `(i, j)` must have value `!b`. -/
theorem ttp_adj_pair_flank_left {N M : ℕ} {x : Fin N × Fin M → Bool}
    (hrep : NoHorizTriple N M x) (i : Fin N) (j : Fin (M - 2)) (b : Bool)
    (h1 : x (i, ⟨j.val + 1, by omega⟩) = b) (h2 : x (i, ⟨j.val + 2, by omega⟩) = b) :
    x (i, ⟨j.val, by omega⟩) = !b := by
  have htr : countTrue {(i, (⟨j.val, by omega⟩ : Fin M)),
      (i, ⟨j.val + 1, by omega⟩), (i, ⟨j.val + 2, by omega⟩)} x = 1 ∨
      countTrue {(i, (⟨j.val, by omega⟩ : Fin M)),
      (i, ⟨j.val + 1, by omega⟩), (i, ⟨j.val + 2, by omega⟩)} x = 2 := hrep i j
  have hnot := (countTrue_triple_iff_not_three_equal
    (a := (i, (⟨j.val, by omega⟩ : Fin M))) (b := (i, ⟨j.val + 1, by omega⟩))
    (c := (i, ⟨j.val + 2, by omega⟩))
    (by intro h; have := congrArg (fun p : Fin N × Fin M ↦ p.2.val) h; dsimp at this; omega)
    (by intro h; have := congrArg (fun p : Fin N × Fin M ↦ p.2.val) h; dsimp at this; omega)
    (by intro h; have := congrArg (fun p : Fin N × Fin M ↦ p.2.val) h; dsimp at this; omega)
    x).mp htr
  rw [h1, h2] at hnot
  cases b <;> cases h0 : x (i, ⟨j.val, by omega⟩) <;> simp_all

/-! ### Section 3.2: TTP QUBO Terms and Minimum Energy `(NM - N - M) / 2` -/

/-- Horizontal repetition QUBO `Q_HR = ∑_{i=1}^N ∑_{j=1}^{M-2} (3/2 - ∑_{k=j}^{j+2} x_{ik})²`
(`main.tex:534–536`). -/
def ttpHorizRepQubo (N M : ℕ) : QuboForm (Fin N × Fin M) :=
  ∑ i : Fin N, ∑ j : Fin (M - 2), regionConsecQubo (horizTriple N M i j) 1

/-- Vertical repetition QUBO `Q_VR = ∑_{i=1}^{N-2} ∑_{j=1}^M (3/2 - ∑_{k=i}^{i+2} x_{kj})²`
(`main.tex:538–540`). -/
def ttpVertRepQubo (N M : ℕ) : QuboForm (Fin N × Fin M) :=
  ∑ i : Fin (N - 2), ∑ j : Fin M, regionConsecQubo (vertTriple N M i j) 1

/-- Row regularity QUBO `Q_Hr = ∑_{i=1}^N (M/2 - ∑_{j=1}^M x_{ij})²` (`main.tex:542–544`). -/
def ttpRowRegQubo (N M : ℕ) : QuboForm (Fin N × Fin M) :=
  ∑ i : Fin N, regionTargetQubo (rowCells N M i) ((M : ℝ) / 2)

/-- Column regularity QUBO `Q_Vr = ∑_{j=1}^M (N/2 - ∑_{i=1}^N x_{ij})²` (`main.tex:545–547`). -/
def ttpColRegQubo (N M : ℕ) : QuboForm (Fin N × Fin M) :=
  ∑ j : Fin M, regionTargetQubo (colCells N M j) ((N : ℝ) / 2)

/-- Equality-symbol penalty QUBO `Q_He + Q_Ve` (`main.tex:549–556`). -/
def ttpEqQubo {N M : ℕ} (eqPairs : Finset ((Fin N × Fin M) × (Fin N × Fin M))) :
    QuboForm (Fin N × Fin M) :=
  ∑ p ∈ eqPairs, equalPairQubo p.1 p.2

/-- Cross-symbol penalty QUBO `Q_Hc + Q_Vc` (`main.tex:558–565`). -/
def ttpCrossQubo {N M : ℕ} (crossPairs : Finset ((Fin N × Fin M) × (Fin N × Fin M))) :
    QuboForm (Fin N × Fin M) :=
  ∑ p ∈ crossPairs, crossPairQubo p.1 p.2

/-- Core TTP QUBO `Q = Q_HR + Q_VR + Q_Hr + Q_Vr` (`main.tex:597–603`). -/
def ttpQubo (N M : ℕ) : QuboForm (Fin N × Fin M) :=
  ttpHorizRepQubo N M + ttpVertRepQubo N M + ttpRowRegQubo N M + ttpColRegQubo N M

/-- Full TTP QUBO including explicit `=` and `x` penalty terms (`main.tex:534–565`). -/
def ttpFullQubo {N M : ℕ}
    (eqPairs crossPairs : Finset ((Fin N × Fin M) × (Fin N × Fin M))) :
    QuboForm (Fin N × Fin M) :=
  ttpQubo N M + ttpEqQubo eqPairs + ttpCrossQubo crossPairs

private theorem doubleSum_regionConsecQubo_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ℕ} (R : Fin A → Fin B → Finset ι) (x : ι → Bool) :
    ((A : ℝ) * (B : ℝ)) / 4 ≤
      ∑ i : Fin A, ∑ j : Fin B, (regionConsecQubo (R i j) 1).eval x := by
  calc ((A : ℝ) * (B : ℝ)) / 4
      = ∑ _i : Fin A, ∑ _j : Fin B, ((1 : ℝ) / 4) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        regionConsecQubo_ge_quarter _ 1 x

private theorem doubleSum_regionConsecQubo_eq_min_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : ℕ} (R : Fin A → Fin B → Finset ι) (x : ι → Bool) :
    (∑ i : Fin A, ∑ j : Fin B, (regionConsecQubo (R i j) 1).eval x) =
      ((A : ℝ) * (B : ℝ)) / 4 ↔
      ∀ (i : Fin A) (j : Fin B), countTrue (R i j) x = 1 ∨ countTrue (R i j) x = 2 := by
  have hconst : ((A : ℝ) * (B : ℝ)) / 4 = ∑ _i : Fin A, ∑ _j : Fin B, ((1 : ℝ) / 4) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hconst, eq_comm, Finset.sum_eq_sum_iff_of_le (fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ regionConsecQubo_ge_quarter _ 1 x)]
  simp only [Finset.mem_univ, forall_const]
  refine forall_congr' fun i ↦ ?_
  rw [Finset.sum_eq_sum_iff_of_le (fun j _ ↦ regionConsecQubo_ge_quarter _ 1 x)]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun j ↦ by rw [eq_comm, regionConsecQubo_eq_quarter_iff]

/-- Lower bound for `ttpHorizRepQubo`: `N * (M - 2) / 4`. -/
theorem ttpHorizRepQubo_ge (N M : ℕ) (x : Fin N × Fin M → Bool) :
    ((N : ℝ) * ((M - 2 : ℕ) : ℝ)) / 4 ≤ (ttpHorizRepQubo N M).eval x := by
  simp only [ttpHorizRepQubo, QuboForm.eval_sum]
  exact doubleSum_regionConsecQubo_ge (horizTriple N M) x

/-- Exact minimum characterization for `ttpHorizRepQubo`. -/
theorem ttpHorizRepQubo_eq_min_iff (N M : ℕ) (x : Fin N × Fin M → Bool) :
    (ttpHorizRepQubo N M).eval x = ((N : ℝ) * ((M - 2 : ℕ) : ℝ)) / 4 ↔ NoHorizTriple N M x := by
  simp only [ttpHorizRepQubo, QuboForm.eval_sum]
  exact doubleSum_regionConsecQubo_eq_min_iff (horizTriple N M) x

/-- Lower bound for `ttpVertRepQubo`: `(N - 2) * M / 4`. -/
theorem ttpVertRepQubo_ge (N M : ℕ) (x : Fin N × Fin M → Bool) :
    (((N - 2 : ℕ) : ℝ) * (M : ℝ)) / 4 ≤ (ttpVertRepQubo N M).eval x := by
  simp only [ttpVertRepQubo, QuboForm.eval_sum]
  exact doubleSum_regionConsecQubo_ge (vertTriple N M) x

/-- Exact minimum characterization for `ttpVertRepQubo`. -/
theorem ttpVertRepQubo_eq_min_iff (N M : ℕ) (x : Fin N × Fin M → Bool) :
    (ttpVertRepQubo N M).eval x = (((N - 2 : ℕ) : ℝ) * (M : ℝ)) / 4 ↔ NoVertTriple N M x := by
  simp only [ttpVertRepQubo, QuboForm.eval_sum]
  exact doubleSum_regionConsecQubo_eq_min_iff (vertTriple N M) x

/-- `ttpRowRegQubo` is nonnegative and vanishes iff `RowRegular N M x`. -/
theorem ttpRowRegQubo_nonneg (N M : ℕ) (x : Fin N × Fin M → Bool) :
    0 ≤ (ttpRowRegQubo N M).eval x := by
  rw [ttpRowRegQubo, QuboForm.eval_sum]
  exact Finset.sum_nonneg fun i _ ↦ regionTargetQubo_nonneg _ _ _

/-- Zero-energy characterization of `ttpRowRegQubo`. -/
theorem ttpRowRegQubo_eq_zero_iff (N M : ℕ) (x : Fin N × Fin M → Bool) :
    (ttpRowRegQubo N M).eval x = 0 ↔ RowRegular N M x := by
  rw [ttpRowRegQubo, QuboForm.eval_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ regionTargetQubo_nonneg _ _ _)]
  simp only [Finset.mem_univ, forall_const, regionTargetQubo_eval, sum_bit_eq_countTrue,
    sq_eq_zero_iff, sub_eq_zero, RowRegular]
  refine forall_congr' fun i ↦ ?_
  constructor
  · intro h
    have hR : ((2 * countTrue (rowCells N M i) x : ℕ) : ℝ) = (M : ℝ) := by
      push_cast; linarith
    exact Nat.cast_injective hR
  · intro h
    have hR : ((2 * countTrue (rowCells N M i) x : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast h
    push_cast at hR; linarith

/-- `ttpColRegQubo` is nonnegative. -/
theorem ttpColRegQubo_nonneg (N M : ℕ) (x : Fin N × Fin M → Bool) :
    0 ≤ (ttpColRegQubo N M).eval x := by
  rw [ttpColRegQubo, QuboForm.eval_sum]
  exact Finset.sum_nonneg fun j _ ↦ regionTargetQubo_nonneg _ _ _

/-- Zero-energy characterization of `ttpColRegQubo`. -/
theorem ttpColRegQubo_eq_zero_iff (N M : ℕ) (x : Fin N × Fin M → Bool) :
    (ttpColRegQubo N M).eval x = 0 ↔ ColRegular N M x := by
  rw [ttpColRegQubo, QuboForm.eval_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ regionTargetQubo_nonneg _ _ _)]
  simp only [Finset.mem_univ, forall_const, regionTargetQubo_eval, sum_bit_eq_countTrue,
    sq_eq_zero_iff, sub_eq_zero, ColRegular]
  refine forall_congr' fun j ↦ ?_
  constructor
  · intro h
    have hR : ((2 * countTrue (colCells N M j) x : ℕ) : ℝ) = (N : ℝ) := by
      push_cast; linarith
    exact Nat.cast_injective hR
  · intro h
    have hR : ((2 * countTrue (colCells N M j) x : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h
    push_cast at hR; linarith

/-- **Exact Minimum Energy Lower Bound for TTP QUBO** (`main.tex:605`):
for every `N ≥ 2` and `M ≥ 2`, `Q(x) ≥ (NM - N - M) / 2`. -/
theorem ttpQubo_ge {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (x : Fin N × Fin M → Bool) :
    ((N : ℝ) * (M : ℝ) - (N : ℝ) - (M : ℝ)) / 2 ≤ (ttpQubo N M).eval x := by
  simp only [ttpQubo, QuboForm.eval_add]
  have h1 := ttpHorizRepQubo_ge N M x
  have h2 := ttpVertRepQubo_ge N M x
  have h3 := ttpRowRegQubo_nonneg N M x
  have h4 := ttpColRegQubo_nonneg N M x
  have hNsub : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub hN]; norm_num
  have hMsub : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := by rw [Nat.cast_sub hM]; norm_num
  rw [hMsub] at h1
  rw [hNsub] at h2
  linarith

/-- **Exact Ground-State Characterization of TTP QUBO** (`main.tex:597–605`):
for `N ≥ 2` and `M ≥ 2`, `(ttpQubo N M).eval x = (NM - N - M) / 2` iff `IsTTPCore N M x`
(row/column regularity and horizontal/vertical no-3-in-a-row). -/
theorem ttpQubo_eq_min_iff {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (x : Fin N × Fin M → Bool) :
    (ttpQubo N M).eval x = ((N : ℝ) * (M : ℝ) - (N : ℝ) - (M : ℝ)) / 2 ↔
      IsTTPCore N M x := by
  simp only [ttpQubo, QuboForm.eval_add]
  have h1 := ttpHorizRepQubo_ge N M x
  have h2 := ttpVertRepQubo_ge N M x
  have h3 := ttpRowRegQubo_nonneg N M x
  have h4 := ttpColRegQubo_nonneg N M x
  have hNsub : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub hN]; norm_num
  have hMsub : ((M - 2 : ℕ) : ℝ) = (M : ℝ) - 2 := by rw [Nat.cast_sub hM]; norm_num
  have hsum_eq :
      ((N : ℝ) * ((M - 2 : ℕ) : ℝ)) / 4 + (((N - 2 : ℕ) : ℝ) * (M : ℝ)) / 4 =
        ((N : ℝ) * (M : ℝ) - (N : ℝ) - (M : ℝ)) / 2 := by
    rw [hNsub, hMsub]; ring
  have hsplit :
      (ttpHorizRepQubo N M).eval x + (ttpVertRepQubo N M).eval x +
        (ttpRowRegQubo N M).eval x + (ttpColRegQubo N M).eval x =
        ((N : ℝ) * (M : ℝ) - (N : ℝ) - (M : ℝ)) / 2 ↔
      (ttpHorizRepQubo N M).eval x = ((N : ℝ) * ((M - 2 : ℕ) : ℝ)) / 4 ∧
      (ttpVertRepQubo N M).eval x = (((N - 2 : ℕ) : ℝ) * (M : ℝ)) / 4 ∧
      (ttpRowRegQubo N M).eval x = 0 ∧
      (ttpColRegQubo N M).eval x = 0 := by
    constructor
    · intro h; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨a, b, c, d⟩; linarith
  rw [hsplit, ttpHorizRepQubo_eq_min_iff, ttpVertRepQubo_eq_min_iff,
    ttpRowRegQubo_eq_zero_iff, ttpColRegQubo_eq_zero_iff]
  unfold IsTTPCore
  tauto

/-- **Exact Ground-State Characterization of Full TTP QUBO with `=` and `x` Penalties**
(`main.tex:534–605`). -/
theorem ttpFullQubo_eq_min_iff {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (eqPairs crossPairs : Finset ((Fin N × Fin M) × (Fin N × Fin M)))
    (x : Fin N × Fin M → Bool) :
    (ttpFullQubo eqPairs crossPairs).eval x = ((N : ℝ) * (M : ℝ) - (N : ℝ) - (M : ℝ)) / 2 ↔
      IsTTPCore N M x ∧ (∀ p ∈ eqPairs, x p.1 = x p.2) ∧ (∀ p ∈ crossPairs, x p.1 ≠ x p.2) := by
  simp only [ttpFullQubo, QuboForm.eval_add]
  have h1 := ttpQubo_ge hN hM x
  have h2 : 0 ≤ (ttpEqQubo eqPairs).eval x := by
    rw [ttpEqQubo, QuboForm.eval_sum]
    exact Finset.sum_nonneg fun p _ ↦ equalPairQubo_nonneg p.1 p.2 x
  have h3 : 0 ≤ (ttpCrossQubo crossPairs).eval x := by
    rw [ttpCrossQubo, QuboForm.eval_sum]
    exact Finset.sum_nonneg fun p _ ↦ crossPairQubo_nonneg p.1 p.2 x
  have hsplit :
      (ttpQubo N M).eval x + (ttpEqQubo eqPairs).eval x + (ttpCrossQubo crossPairs).eval x =
        ((N : ℝ) * (M : ℝ) - (N : ℝ) - (M : ℝ)) / 2 ↔
      (ttpQubo N M).eval x = ((N : ℝ) * (M : ℝ) - (N : ℝ) - (M : ℝ)) / 2 ∧
      (ttpEqQubo eqPairs).eval x = 0 ∧
      (ttpCrossQubo crossPairs).eval x = 0 := by
    constructor
    · intro h; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨a, b, c⟩; linarith
  rw [hsplit, ttpQubo_eq_min_iff hN hM, ttpEqQubo, QuboForm.eval_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ equalPairQubo_nonneg p.1 p.2 x),
    ttpCrossQubo, QuboForm.eval_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ crossPairQubo_nonneg p.1 p.2 x)]
  simp only [equalPairQubo_eq_zero_iff, crossPairQubo_eq_zero_iff]

/-! ### Section 3.2: Signed-Graph Variable Elimination & Variable Count (`main.tex:566–592`) -/

/-- A binary assignment `x : V → Bool` satisfies the signed constraint graph `(G, sign)` with
initial zero/one cells `(A_I0, A_I1)` iff `x` matches `A_I0`, `A_I1` and along every edge `u ~ v`,
`x v = xor (x u) (sign u v)` (`sign = false` for `=`, `sign = true` for `x`). -/
def SatisfiesSigned {V : Type*} (G : SimpleGraph V) (sign : V → V → Bool)
    (A_I0 A_I1 : Finset V) (x : V → Bool) : Prop :=
  (∀ u ∈ A_I0, x u = false) ∧
  (∀ u ∈ A_I1, x u = true) ∧
  (∀ u v : V, G.Adj u v → x v = xor (x u) (sign u v))

/-- A connected component of `G` is initialized if it contains at least one cell in `A_I`. -/
def IsInitComp {V : Type*} (G : SimpleGraph V) (A_I : Finset V) (C : G.ConnectedComponent) :
    Prop :=
  ∃ a ∈ A_I, G.connectedComponentMk a = C

/-- The set of free connected components of `G` (containing no initialized cell in `A_I`). -/
@[expose]
def FreeComp {V : Type*} (G : SimpleGraph V) (A_I : Finset V) : Type _ :=
  {C : G.ConnectedComponent // ¬IsInitComp G A_I C}

/-- Along any walk in `G`, the bitwise difference `xor (x u) (x₀ u)` between two assignments
satisfying the same signed edges is invariant. -/
private theorem xor_invariant_of_reachable {V : Type*} {G : SimpleGraph V} {sign : V → V → Bool}
    {x x₀ : V → Bool}
    (hx : ∀ u v, G.Adj u v → x v = xor (x u) (sign u v))
    (hx₀ : ∀ u v, G.Adj u v → x₀ v = xor (x₀ u) (sign u v))
    {u v : V} (hr : G.Reachable u v) :
    xor (x u) (x₀ u) = xor (x v) (x₀ v) := by
  rcases hr with ⟨p⟩
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    rw [← ih, hx a b hab, hx₀ a b hab]
    cases x a <;> cases x₀ a <;> cases sign a b <;> rfl

/-- Canonical affine substitution `σ : V → VarSubst (FreeComp G (A_I0 ∪ A_I1))` built from any
consistent reference assignment `x₀`: initialized components are fixed to `const (x₀ u)` and each
free component `C` is parameterized by one free Boolean variable `y C`. -/
def signedSubst {V : Type*} [DecidableEq V] (G : SimpleGraph V) (A_I0 A_I1 : Finset V)
    (x₀ : V → Bool) (u : V) : VarSubst (FreeComp G (A_I0 ∪ A_I1)) := by
  classical
  exact if h : IsInitComp G (A_I0 ∪ A_I1) (G.connectedComponentMk u) then
    VarSubst.const (x₀ u)
  else
    VarSubst.var ⟨G.connectedComponentMk u, h⟩ (x₀ u)

/-- **Signed-Graph Variable Elimination Soundness & Bijection** (`main.tex:566–591`):
given any consistent signed constraint system `(G, sign, A_I0, A_I1)` (witnessed by `x₀`), the
substitution `σ = signedSubst G A_I0 A_I1 x₀` yields a bijection between unconstrained assignments
`y : FreeComp G (A_I0 ∪ A_I1) → Bool` and full board assignments satisfying all `=`, `x`, and
initial constraints; substituting `σ` into any `Q : QuboForm V` preserves energy identically. -/
theorem signedGraph_substitution_equiv {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (sign : V → V → Bool) (A_I0 A_I1 : Finset V)
    {x₀ : V → Bool} (hx₀ : SatisfiesSigned G sign A_I0 A_I1 x₀) :
    let σ := signedSubst G A_I0 A_I1 x₀
    (∀ y, SatisfiesSigned G sign A_I0 A_I1 (VarSubst.apply σ y)) ∧
    Function.Injective (VarSubst.apply σ) ∧
    (∀ x, SatisfiesSigned G sign A_I0 A_I1 x → ∃ y, VarSubst.apply σ y = x) := by
  classical
  dsimp only
  set A_I := A_I0 ∪ A_I1
  set σ := signedSubst G A_I0 A_I1 x₀
  have happly : ∀ y u,
      VarSubst.apply σ y u =
        if h : IsInitComp G A_I (G.connectedComponentMk u) then x₀ u
        else xor (x₀ u) (y ⟨G.connectedComponentMk u, h⟩) := by
    intro y u
    by_cases h : IsInitComp G A_I (G.connectedComponentMk u)
    · have hσ : σ u = VarSubst.const (x₀ u) := by
        simp only [σ, signedSubst, A_I] at h ⊢
        simp only [h, dite_true]
      rw [VarSubst.apply_const hσ]
      simp only [h, dite_true]
    · have hσ : σ u = VarSubst.var ⟨G.connectedComponentMk u, h⟩ (x₀ u) := by
        simp only [σ, signedSubst, A_I] at h ⊢
        simp only [h, dite_false]
      rw [VarSubst.apply_var hσ]
      simp only [h, dite_false]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      rw [happly]
      have hi : IsInitComp G A_I (G.connectedComponentMk u) :=
        ⟨u, Finset.mem_union_left _ hu, rfl⟩
      simp [hi, hx₀.1 u hu]
    · intro u hu
      rw [happly]
      have hi : IsInitComp G A_I (G.connectedComponentMk u) :=
        ⟨u, Finset.mem_union_right _ hu, rfl⟩
      simp [hi, hx₀.2.1 u hu]
    · intro u v huv
      have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.eq.mpr huv.reachable
      rw [happly, happly, hx₀.2.2 u v huv]
      by_cases hi : IsInitComp G A_I (G.connectedComponentMk u)
      · have hi' : IsInitComp G A_I (G.connectedComponentMk v) := hcomp ▸ hi
        simp [hi, hi']
      · have hi' : ¬IsInitComp G A_I (G.connectedComponentMk v) := hcomp ▸ hi
        simp only [hi, hi', dite_false]
        have hsub : (⟨G.connectedComponentMk v, hi'⟩ : FreeComp G A_I) =
            ⟨G.connectedComponentMk u, hi⟩ := Subtype.ext hcomp.symm
        rw [hsub]
        cases x₀ u <;> cases sign u v <;> cases y ⟨G.connectedComponentMk u, hi⟩ <;> rfl
  · intro y₁ y₂ heq
    funext ⟨C, hC⟩
    rcases Quot.exists_rep C with ⟨u, hu⟩
    have hCu : G.connectedComponentMk u = C := hu
    have hnot : ¬IsInitComp G A_I (G.connectedComponentMk u) := hCu.symm ▸ hC
    have hu_eq := congrFun heq u
    rw [happly, happly] at hu_eq
    simp only [hnot, dite_false] at hu_eq
    have hsub : (⟨G.connectedComponentMk u, hnot⟩ : FreeComp G A_I) = ⟨C, hC⟩ := Subtype.ext hCu
    rw [hsub] at hu_eq
    cases x₀ u <;> cases h1 : y₁ ⟨C, hC⟩ <;> cases h2 : y₂ ⟨C, hC⟩ <;> simp_all
  · intro x hx
    refine ⟨fun ⟨C, _⟩ ↦ Quot.liftOn C (fun u ↦ xor (x u) (x₀ u)) (fun u v hr ↦
      xor_invariant_of_reachable hx.2.2 hx₀.2.2 hr), funext fun u ↦ ?_⟩
    rw [happly]
    split_ifs with h
    · rcases h with ⟨a, haI, haeq⟩
      have hreach : G.Reachable a u := SimpleGraph.ConnectedComponent.eq.mp haeq
      have hinv := xor_invariant_of_reachable hx.2.2 hx₀.2.2 hreach
      have ha_eq : x a = x₀ a := by
        rcases Finset.mem_union.mp haI with ha0 | ha1
        · rw [hx.1 a ha0, hx₀.1 a ha0]
        · rw [hx.2.1 a ha1, hx₀.2.1 a ha1]
      rw [ha_eq, Bool.xor_self] at hinv
      cases hx0 : x₀ u <;> cases hxu : x u <;> simp_all
    · change xor (x₀ u) (xor (x u) (x₀ u)) = x u
      cases x₀ u <;> cases x u <;> rfl

/-- **Signed-Graph QUBO Reduction Theorem** (`main.tex:566–591`):
substituting `σ = signedSubst G A_I0 A_I1 x₀` into any QUBO objective `Q : QuboForm V` (such as
`ttpQubo N M`) produces a reduced `QuboForm (FreeComp G (A_I0 ∪ A_I1))` whose global minimizers
correspond bijectively to minimizers of `Q` over all `SatisfiesSigned` assignments. -/
theorem signedGraph_qubo_reduction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (sign : V → V → Bool) (A_I0 A_I1 : Finset V)
    [Fintype (FreeComp G (A_I0 ∪ A_I1))] [DecidableEq (FreeComp G (A_I0 ∪ A_I1))]
    {x₀ : V → Bool} (hx₀ : SatisfiesSigned G sign A_I0 A_I1 x₀)
    (Q : QuboForm V) (y : FreeComp G (A_I0 ∪ A_I1) → Bool) :
    let σ := signedSubst G A_I0 A_I1 x₀
    (Q.substitute σ).eval y = Q.eval (VarSubst.apply σ y) ∧
    ((∀ y', (Q.substitute σ).eval y ≤ (Q.substitute σ).eval y') ↔
      ∀ x, SatisfiesSigned G sign A_I0 A_I1 x → Q.eval (VarSubst.apply σ y) ≤ Q.eval x) := by
  dsimp only
  have heq := QuboForm.eval_substitute Q (signedSubst G A_I0 A_I1 x₀)
  rcases signedGraph_substitution_equiv G sign A_I0 A_I1 hx₀ with ⟨hsat, _, hsurj⟩
  refine ⟨heq y, ⟨fun hmin x hx ↦ ?_, fun hmin y' ↦ ?_⟩⟩
  · rcases hsurj x hx with ⟨y', rfl⟩
    have h := hmin y'
    rwa [heq y, heq y'] at h
  · rw [heq y, heq y']
    exact hmin _ (hsat y')

/-- **Exact Free Variable Count Theorem for Acyclic Signed Constraints**
(sharp repaired version of `main.tex:591, 659`):
if the `=`/`x` constraint graph `G` on an `N × M` board is acyclic (`G.IsAcyclic`), `A_I0` and
`A_I1` are disjoint, and distinct initialized cells lie in distinct connected components of `G`,
then the number of free variables equals `N * M - |A_I0| - |A_I1| - |E(G)|`. -/
theorem signedGraph_free_var_count_acyclic {N M : ℕ}
    (G : SimpleGraph (Fin N × Fin M)) (hacyc : G.IsAcyclic)
    (A_I0 A_I1 : Finset (Fin N × Fin M)) (hdisj : Disjoint A_I0 A_I1)
    (hcomp_inj : ∀ a ∈ A_I0 ∪ A_I1, ∀ b ∈ A_I0 ∪ A_I1,
      G.connectedComponentMk a = G.connectedComponentMk b → a = b) :
    Nat.card (FreeComp G (A_I0 ∪ A_I1)) + A_I0.card + A_I1.card + G.edgeSet.ncard = N * M := by
  classical
  set A_I := A_I0 ∪ A_I1
  have heuler := hacyc.ncard_edgeSet_add_card_connectedComponent
  have hcardV : Nat.card (Fin N × Fin M) = N * M := by
    simp [Nat.card_eq_fintype_card]
  rw [hcardV] at heuler
  have hfin_comp : Finite G.ConnectedComponent := Quot.finite _
  have hfin_free : Finite (FreeComp G A_I) := Subtype.finite
  -- Partition `G.ConnectedComponent` into free components and initialized components.
  have hpart :
      Nat.card (FreeComp G A_I) + Nat.card {C : G.ConnectedComponent // IsInitComp G A_I C} =
        Nat.card G.ConnectedComponent := by
    have heq : (FreeComp G A_I ⊕ {C : G.ConnectedComponent // IsInitComp G A_I C}) ≃
        G.ConnectedComponent :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun C ↦ if h : IsInitComp G A_I C then Sum.inr ⟨C, h⟩ else Sum.inl ⟨C, h⟩
        left_inv := by
          rintro (⟨C, hC⟩ | ⟨C, hC⟩)
          · simp [Sum.elim, hC]
          · simp [Sum.elim, hC]
        right_inv := by
          intro C
          by_cases hC : IsInitComp G A_I C
          · simp [Sum.elim, hC]
          · simp [Sum.elim, hC] }
    rw [← Nat.card_sum]
    exact Nat.card_congr heq
  -- Bijection between `A_I` and initialized components.
  have hinit_card :
      Nat.card {C : G.ConnectedComponent // IsInitComp G A_I C} = A_I0.card + A_I1.card := by
    let e : (A_I : Set (Fin N × Fin M)) ≃ {C : G.ConnectedComponent // IsInitComp G A_I C} :=
      Equiv.ofBijective
        (fun a ↦ ⟨G.connectedComponentMk a.1, ⟨a.1, a.2, rfl⟩⟩)
        ⟨fun a b hab ↦ Subtype.ext (hcomp_inj a.1 a.2 b.1 b.2 (congrArg Subtype.val hab)),
         fun ⟨C, a, haI, haC⟩ ↦ ⟨⟨a, haI⟩, Subtype.ext haC⟩⟩
    rw [← Nat.card_congr e, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Finset.card_union_of_disjoint hdisj]
  omega

/-- Formalization note counterexample 1 (`main.tex:591, 659`): a 2×2 board with no initial cells
and a 4-cycle of `=` constraints has 4 edges (`N_He = 2, N_Ve = 2`), so `NM - |E| = 0`, yet all
4 cells form 1 connected component leaving `1 > 0` free variable. -/
theorem ttp_var_count_cycle_counterexample :
    let adj4 : Fin 2 × Fin 2 → Fin 2 × Fin 2 → Prop :=
      fun u v ↦ (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = v.2)
    let G : SimpleGraph (Fin 2 × Fin 2) :=
      { Adj := adj4
        symm := ⟨fun _ _ h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)⟩
        loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) (fun ⟨h1, _⟩ ↦ h1 rfl)⟩ }
    Nat.card (FreeComp G (∅ ∪ ∅)) = 1 ∧ G.edgeSet.ncard = 4 ∧
      2 * 2 - 0 - 0 - G.edgeSet.ncard < Nat.card (FreeComp G (∅ ∪ ∅)) := by
  classical
  dsimp only
  set adj4 : Fin 2 × Fin 2 → Fin 2 × Fin 2 → Prop :=
    fun u v ↦ (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.1 ≠ v.1 ∧ u.2 = v.2)
  set G : SimpleGraph (Fin 2 × Fin 2) :=
    { Adj := adj4
      symm := ⟨fun _ _ h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)⟩
      loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, h2⟩ ↦ h2 rfl) (fun ⟨h1, _⟩ ↦ h1 rfl)⟩ }
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h0 : ∀ w : Fin 2 × Fin 2, G.Reachable (0, 0) w := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by decide : adj4 (0, 0) (0, 1))
      · exact SimpleGraph.Adj.reachable (by decide : adj4 (0, 0) (1, 0))
      · exact (SimpleGraph.Adj.reachable (by decide : adj4 (0, 0) (0, 1))).trans
          (SimpleGraph.Adj.reachable (by decide : adj4 (0, 1) (1, 1)))
    exact (h0 u).symm.trans (h0 v)
  have hcardC : Nat.card G.ConnectedComponent = 1 :=
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr hconn
  have hfree : Nat.card (FreeComp G (∅ ∪ ∅)) = 1 := by
    have heq : FreeComp G (∅ ∪ ∅) ≃ G.ConnectedComponent :=
      { toFun := Subtype.val
        invFun := fun C ↦ ⟨C, by rintro ⟨a, ha, _⟩; simp at ha⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, hcardC]
  have hedge : G.edgeSet.ncard = 4 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have hset : G.edgeFinset =
        {s((0, 0), (0, 1)), s((0, 0), (1, 0)), s((0, 1), (1, 1)), s((1, 0), (1, 1))} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff]
        change adj4 u v ↔ _
        revert u v; decide
    rw [hset]
    decide
  exact ⟨hfree, hedge, by omega⟩

/-- Formalization note counterexample 2 (`main.tex:591, 659`): on a 2×2 board with
`A_I0 = {(0,0), (0,1)}` and 1 `=` edge between `(0,0)` and `(0,1)`, there are `2` free variables
(`(1,0)` and `(1,1)`), exceeding `2 * 2 - 2 - 0 - 1 = 1`. -/
theorem ttp_var_count_init_edge_counterexample :
    let G : SimpleGraph (Fin 2 × Fin 2) :=
      SimpleGraph.fromEdgeSet {s(((0, 0) : Fin 2 × Fin 2), (0, 1))}
    let A_I0 : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}
    Nat.card (FreeComp G (A_I0 ∪ ∅)) = 2 ∧ G.edgeSet.ncard = 1 ∧
      2 * 2 - A_I0.card - 0 - G.edgeSet.ncard < Nat.card (FreeComp G (A_I0 ∪ ∅)) := by
  classical
  dsimp only
  set G : SimpleGraph (Fin 2 × Fin 2) :=
    SimpleGraph.fromEdgeSet {s(((0, 0) : Fin 2 × Fin 2), (0, 1))}
  set A_I0 : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1)}
  have hadj : ∀ u v : Fin 2 × Fin 2, G.Adj u v ↔
      (u = (0, 0) ∧ v = (0, 1)) ∨ (u = (0, 1) ∧ v = (0, 0)) := by
    intro u v
    simp only [G, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨h, _⟩; exact h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨by simp, by decide⟩
  have hreach_iff : ∀ u v : Fin 2 × Fin 2, G.Reachable u v ↔
      u = v ∨ (u = (0, 0) ∧ v = (0, 1)) ∨ (u = (0, 1) ∧ v = (0, 0)) := by
    intro u v
    constructor
    · intro hr
      rcases hr with ⟨p⟩
      induction p with
      | nil => exact Or.inl rfl
      | @cons a b c hab _ ih =>
        rw [hadj] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ih with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp_all
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((hadj _ _).mpr (Or.inl ⟨rfl, rfl⟩))
      · exact SimpleGraph.Adj.reachable ((hadj _ _).mpr (Or.inr ⟨rfl, rfl⟩))
  have hfree : Nat.card (FreeComp G (A_I0 ∪ ∅)) = 2 := by
    have hnot10 : ¬IsInitComp G (A_I0 ∪ ∅) (G.connectedComponentMk (1, 0)) := by
      rintro ⟨a, ha, heq⟩
      have hr := (hreach_iff a (1, 0)).mp (SimpleGraph.ConnectedComponent.eq.mp heq)
      simp only [A_I0, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp at hr
    have hnot11 : ¬IsInitComp G (A_I0 ∪ ∅) (G.connectedComponentMk (1, 1)) := by
      rintro ⟨a, ha, heq⟩
      have hr := (hreach_iff a (1, 1)).mp (SimpleGraph.ConnectedComponent.eq.mp heq)
      simp only [A_I0, Finset.union_empty, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp at hr
    let e : Bool ≃ FreeComp G (A_I0 ∪ ∅) :=
      Equiv.ofBijective
        (fun b ↦ if b then ⟨G.connectedComponentMk (1, 0), hnot10⟩
                 else ⟨G.connectedComponentMk (1, 1), hnot11⟩)
        ⟨by
          intro b₁ b₂ h
          cases b₁ <;> cases b₂
          · rfl
          · have hr := (hreach_iff (1, 1) (1, 0)).mp
              (SimpleGraph.ConnectedComponent.eq.mp (congrArg Subtype.val h))
            simp at hr
          · have hr := (hreach_iff (1, 0) (1, 1)).mp
              (SimpleGraph.ConnectedComponent.eq.mp (congrArg Subtype.val h))
            simp at hr
          · rfl,
         by
          rintro ⟨C, hC⟩
          rcases Quot.exists_rep C with ⟨⟨i, j⟩, rfl⟩
          fin_cases i <;> fin_cases j
          · exfalso; exact hC ⟨(0, 0), by simp [A_I0], rfl⟩
          · exfalso; exact hC ⟨(0, 1), by simp [A_I0], rfl⟩
          · exact ⟨true, rfl⟩
          · exact ⟨false, rfl⟩⟩
    rw [← Nat.card_congr e]
    simp [Nat.card_eq_fintype_card]
  have hedge : G.edgeSet.ncard = 1 := by
    have hset : G.edgeSet = {s(((0, 0) : Fin 2 × Fin 2), (0, 1))} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_singleton_iff, Sym2.eq_iff, hadj]
    rw [hset, Set.ncard_singleton]
  have hA : A_I0.card = 2 := by decide
  exact ⟨hfree, hedge, by omega⟩

/-- Positive non-vacuity witness for `signedGraph_qubo_reduction` and
`signedGraph_free_var_count_acyclic`: on a 2×2 board with one `=` edge `s((0,0), (0,1))`,
`A_I0 = {(0,0)}`, and `A_I1 = {(1,0)}`, the constraint graph is acyclic, distinct initialized
cells lie in distinct components, `SatisfiesSigned` is inhabited, and there is exactly
`4 - 1 - 1 - 1 = 1` free variable (cell `(1,1)`). -/
theorem signedGraph_acyclic_nonvacuity :
    let G : SimpleGraph (Fin 2 × Fin 2) :=
      SimpleGraph.fromEdgeSet {s(((0, 0) : Fin 2 × Fin 2), (0, 1))}
    let sign : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → Bool := fun _ _ ↦ false
    let A_I0 : Finset (Fin 2 × Fin 2) := {(0, 0)}
    let A_I1 : Finset (Fin 2 × Fin 2) := {(1, 0)}
    let x₀ : Fin 2 × Fin 2 → Bool := fun c ↦ c == (1, 0)
    G.IsAcyclic ∧ Disjoint A_I0 A_I1 ∧
    (∀ a ∈ A_I0 ∪ A_I1, ∀ b ∈ A_I0 ∪ A_I1,
      G.connectedComponentMk a = G.connectedComponentMk b → a = b) ∧
    SatisfiesSigned G sign A_I0 A_I1 x₀ ∧
    Nat.card (FreeComp G (A_I0 ∪ A_I1)) = 1 ∧ G.edgeSet.ncard = 1 := by
  classical
  dsimp only
  set G : SimpleGraph (Fin 2 × Fin 2) :=
    SimpleGraph.fromEdgeSet {s(((0, 0) : Fin 2 × Fin 2), (0, 1))}
  set sign : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → Bool := fun _ _ ↦ false
  set A_I0 : Finset (Fin 2 × Fin 2) := {(0, 0)}
  set A_I1 : Finset (Fin 2 × Fin 2) := {(1, 0)}
  set x₀ : Fin 2 × Fin 2 → Bool := fun c ↦ c == (1, 0)
  have hadj : ∀ u v : Fin 2 × Fin 2, G.Adj u v ↔
      (u = (0, 0) ∧ v = (0, 1)) ∨ (u = (0, 1) ∧ v = (0, 0)) := by
    intro u v
    simp only [G, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨h, _⟩; exact h
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨by simp, by decide⟩
  have hedge : G.edgeSet.ncard = 1 := by
    have hset : G.edgeSet = {s(((0, 0) : Fin 2 × Fin 2), (0, 1))} := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, Set.mem_singleton_iff, Sym2.eq_iff, hadj]
    rw [hset, Set.ncard_singleton]
  have hacyc : G.IsAcyclic := by
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    cases c with
    | nil => simp at hlen
    | @cons _ b _ hab p =>
      cases p with
      | nil => simp at hlen
      | @cons _ d _ hbd q =>
        have hdv : d = v := by
          rw [hadj] at hab hbd
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            simp_all
        have hed : (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbd q)).edges.Nodup :=
          hc.edges_nodup
        simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hed
        exact hed.1 (Or.inl (by rw [hdv, Sym2.eq_swap]))
  have hdisj : Disjoint A_I0 A_I1 := by decide
  have hreach_iff : ∀ u v : Fin 2 × Fin 2, G.Reachable u v ↔
      u = v ∨ (u = (0, 0) ∧ v = (0, 1)) ∨ (u = (0, 1) ∧ v = (0, 0)) := by
    intro u v
    constructor
    · intro hr
      rcases hr with ⟨p⟩
      induction p with
      | nil => exact Or.inl rfl
      | @cons a b c hab _ ih =>
        rw [hadj] at hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases ih with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp_all
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((hadj _ _).mpr (Or.inl ⟨rfl, rfl⟩))
      · exact SimpleGraph.Adj.reachable ((hadj _ _).mpr (Or.inr ⟨rfl, rfl⟩))
  have hcomp_inj : ∀ a ∈ A_I0 ∪ A_I1, ∀ b ∈ A_I0 ∪ A_I1,
      G.connectedComponentMk a = G.connectedComponentMk b → a = b := by
    intro a ha b hb heq
    have hr := (hreach_iff a b).mp (SimpleGraph.ConnectedComponent.eq.mp heq)
    simp only [A_I0, A_I1, Finset.mem_union, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  have hsat : SatisfiesSigned G sign A_I0 A_I1 x₀ := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu; simp only [A_I0, Finset.mem_singleton] at hu; subst hu; rfl
    · intro u hu; simp only [A_I1, Finset.mem_singleton] at hu; subst hu; rfl
    · intro u v huv
      rw [hadj] at huv
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hcnt := signedGraph_free_var_count_acyclic G hacyc A_I0 A_I1 hdisj hcomp_inj
  have hA0 : A_I0.card = 1 := by decide
  have hA1 : A_I1.card = 1 := by decide
  exact ⟨hacyc, hdisj, hcomp_inj, hsat, by omega, hedge⟩

/-! ### Section 3.3: Generalizations of TTP (`main.tex:607–656`) -/

/-- Section 3.3.1: Unbalanced regularity QUBO (`main.tex:610–617`, with corrected column upper
limit `M` in `Q_Hr` instead of `N` at `main.tex:613`). -/
def ttpUnbalancedRegQubo (N M : ℕ) (M₁ : Fin N → ℕ) (N₁ : Fin M → ℕ) :
    QuboForm (Fin N × Fin M) :=
  rowCountQubo N M M₁ + colCountQubo N M N₁

/-- Exact zero-energy characterization of `ttpUnbalancedRegQubo`. -/
theorem ttpUnbalancedRegQubo_eq_zero_iff (N M : ℕ) (M₁ : Fin N → ℕ) (N₁ : Fin M → ℕ)
    (x : Fin N × Fin M → Bool) :
    (ttpUnbalancedRegQubo N M M₁ N₁).eval x = 0 ↔
      (∀ i : Fin N, countTrue (rowCells N M i) x = M₁ i) ∧
      (∀ j : Fin M, countTrue (colCells N M j) x = N₁ j) := by
  rw [ttpUnbalancedRegQubo, QuboForm.eval_add]
  have h1 := rowCountQubo_nonneg N M M₁ x
  have h2 := colCountQubo_nonneg N M N₁ x
  have hsplit : (rowCountQubo N M M₁).eval x + (colCountQubo N M N₁).eval x = 0 ↔
      (rowCountQubo N M M₁).eval x = 0 ∧ (colCountQubo N M N₁).eval x = 0 := by
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, b⟩; linarith
  rw [hsplit, rowCountQubo_eq_zero_iff, colCountQubo_eq_zero_iff]

/-- Left-going (anti-diagonal) triple `{(i, j + 2), (i + 1, j + 1), (i + 2, j)}` for
`i < N - 2`, `j < M - 2` (Sec. 3.3.2, `main.tex:622`). -/
@[expose]
def diagLeftTriple (N M : ℕ) (i : Fin (N - 2)) (j : Fin (M - 2)) : Finset (Fin N × Fin M) :=
  {(⟨i.val, by omega⟩, ⟨j.val + 2, by omega⟩),
   (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩),
   (⟨i.val + 2, by omega⟩, ⟨j.val, by omega⟩)}

/-- Right-going (main-diagonal) triple `{(i, j), (i + 1, j + 1), (i + 2, j + 2)}` for
`i < N - 2`, `j < M - 2` (Sec. 3.3.2, `main.tex:625`). -/
@[expose]
def diagRightTriple (N M : ℕ) (i : Fin (N - 2)) (j : Fin (M - 2)) : Finset (Fin N × Fin M) :=
  {(⟨i.val, by omega⟩, ⟨j.val, by omega⟩),
   (⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩),
   (⟨i.val + 2, by omega⟩, ⟨j.val + 2, by omega⟩)}

/-- Section 3.3.2: Left-diagonal repetition QUBO `Q_DLR` (`main.tex:622`). -/
def ttpDiagLeftRepQubo (N M : ℕ) : QuboForm (Fin N × Fin M) :=
  ∑ i : Fin (N - 2), ∑ j : Fin (M - 2), regionConsecQubo (diagLeftTriple N M i j) 1

/-- Section 3.3.2: Right-diagonal repetition QUBO `Q_DRR` (`main.tex:625`). -/
def ttpDiagRightRepQubo (N M : ℕ) : QuboForm (Fin N × Fin M) :=
  ∑ i : Fin (N - 2), ∑ j : Fin (M - 2), regionConsecQubo (diagRightTriple N M i j) 1

/-- Exact minimum energy `(N - 2)(M - 2) / 4` and characterization for `Q_DLR`. -/
theorem ttpDiagLeftRepQubo_eq_min_iff (N M : ℕ) (x : Fin N × Fin M → Bool) :
    (ttpDiagLeftRepQubo N M).eval x = (((N - 2 : ℕ) : ℝ) * ((M - 2 : ℕ) : ℝ)) / 4 ↔
      ∀ (i : Fin (N - 2)) (j : Fin (M - 2)),
        countTrue (diagLeftTriple N M i j) x = 1 ∨ countTrue (diagLeftTriple N M i j) x = 2 := by
  simp only [ttpDiagLeftRepQubo, QuboForm.eval_sum]
  exact doubleSum_regionConsecQubo_eq_min_iff (diagLeftTriple N M) x

/-- Exact minimum energy `(N - 2)(M - 2) / 4` and characterization for `Q_DRR`. -/
theorem ttpDiagRightRepQubo_eq_min_iff (N M : ℕ) (x : Fin N × Fin M → Bool) :
    (ttpDiagRightRepQubo N M).eval x = (((N - 2 : ℕ) : ℝ) * ((M - 2 : ℕ) : ℝ)) / 4 ↔
      ∀ (i : Fin (N - 2)) (j : Fin (M - 2)),
        countTrue (diagRightTriple N M i j) x = 1 ∨
          countTrue (diagRightTriple N M i j) x = 2 := by
  simp only [ttpDiagRightRepQubo, QuboForm.eval_sum]
  exact doubleSum_regionConsecQubo_eq_min_iff (diagRightTriple N M) x

/-- Section 3.3.3: TTP with colored regions (`main.tex:629–633`), adding
`∑_{k=1}^{N_R} (m_k - ∑_{(i,j) ∈ R_k} x_{ij})²` to `ttpQubo`. -/
theorem ttpRegionsQubo_eq_min_iff {N M N_R : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (R : Fin N_R → Finset (Fin N × Fin M)) (m : Fin N_R → ℕ) (x : Fin N × Fin M → Bool) :
    (ttpQubo N M + regionsExactQubo R m).eval x =
      ((N : ℝ) * (M : ℝ) - (N : ℝ) - (M : ℝ)) / 2 ↔
      IsTTPCore N M x ∧ ∀ k : Fin N_R, countTrue (R k) x = m k := by
  rw [QuboForm.eval_add]
  have h1 := ttpQubo_ge hN hM x
  have h2 := regionsExactQubo_nonneg R m x
  have hsplit :
      (ttpQubo N M).eval x + (regionsExactQubo R m).eval x =
        ((N : ℝ) * (M : ℝ) - (N : ℝ) - (M : ℝ)) / 2 ↔
      (ttpQubo N M).eval x = ((N : ℝ) * (M : ℝ) - (N : ℝ) - (M : ℝ)) / 2 ∧
      (regionsExactQubo R m).eval x = 0 := by
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, b⟩; linarith
  rw [hsplit, ttpQubo_eq_min_iff hN hM, regionsExactQubo_eq_zero_iff]

/-- Section 3.3.4: Cyclic horizontal triple on a toroidal/cylindrical `N × M` board (`M ≥ 1`,
wrapping columns modulo `M`, `main.tex:644`). -/
@[expose]
def toroidalHorizTriple {N M : ℕ} (hM : 0 < M) (i : Fin N) (j : Fin M) :
    Finset (Fin N × Fin M) :=
  {(i, j), (i, ⟨(j.val + 1) % M, Nat.mod_lt _ hM⟩),
   (i, ⟨(j.val + 2) % M, Nat.mod_lt _ hM⟩)}

/-- Section 3.3.4: Cyclic vertical triple on a toroidal `N × M` board (`N ≥ 1`, wrapping rows
modulo `N`, `main.tex:644`). -/
@[expose]
def toroidalVertTriple {N M : ℕ} (hN : 0 < N) (i : Fin N) (j : Fin M) :
    Finset (Fin N × Fin M) :=
  {(i, j), (⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩, j),
   (⟨(i.val + 2) % N, Nat.mod_lt _ hN⟩, j)}

/-- Toroidal TTP QUBO (`main.tex:641–645`): cyclic horizontal + cyclic vertical repetition plus
row/column regularity, with minimum energy `N * M / 2`. -/
def ttpToroidalQubo {N M : ℕ} (hN : 0 < N) (hM : 0 < M) : QuboForm (Fin N × Fin M) :=
  (∑ i : Fin N, ∑ j : Fin M, regionConsecQubo (toroidalHorizTriple hM i j) 1) +
  (∑ i : Fin N, ∑ j : Fin M, regionConsecQubo (toroidalVertTriple hN i j) 1) +
  ttpRowRegQubo N M + ttpColRegQubo N M

/-- Exact ground-state characterization of `ttpToroidalQubo` (minimum energy `N * M / 2`). -/
theorem ttpToroidalQubo_eq_min_iff {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (x : Fin N × Fin M → Bool) :
    (ttpToroidalQubo hN hM).eval x = ((N : ℝ) * (M : ℝ)) / 2 ↔
      (∀ (i : Fin N) (j : Fin M),
        countTrue (toroidalHorizTriple hM i j) x = 1 ∨
          countTrue (toroidalHorizTriple hM i j) x = 2) ∧
      (∀ (i : Fin N) (j : Fin M),
        countTrue (toroidalVertTriple hN i j) x = 1 ∨
          countTrue (toroidalVertTriple hN i j) x = 2) ∧
      RowRegular N M x ∧ ColRegular N M x := by
  simp only [ttpToroidalQubo, QuboForm.eval_add, QuboForm.eval_sum]
  have h1 := doubleSum_regionConsecQubo_ge (toroidalHorizTriple (N := N) hM) x
  have h2 := doubleSum_regionConsecQubo_ge (toroidalVertTriple (M := M) hN) x
  have h3 := ttpRowRegQubo_nonneg N M x
  have h4 := ttpColRegQubo_nonneg N M x
  have hsplit :
      (∑ i : Fin N, ∑ j : Fin M, (regionConsecQubo (toroidalHorizTriple hM i j) 1).eval x) +
      (∑ i : Fin N, ∑ j : Fin M, (regionConsecQubo (toroidalVertTriple hN i j) 1).eval x) +
      (ttpRowRegQubo N M).eval x + (ttpColRegQubo N M).eval x = ((N : ℝ) * (M : ℝ)) / 2 ↔
      (∑ i : Fin N, ∑ j : Fin M, (regionConsecQubo (toroidalHorizTriple hM i j) 1).eval x) =
        ((N : ℝ) * (M : ℝ)) / 4 ∧
      (∑ i : Fin N, ∑ j : Fin M, (regionConsecQubo (toroidalVertTriple hN i j) 1).eval x) =
        ((N : ℝ) * (M : ℝ)) / 4 ∧
      (ttpRowRegQubo N M).eval x = 0 ∧
      (ttpColRegQubo N M).eval x = 0 := by
    constructor
    · intro h; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨a, b, c, d⟩; linarith
  rw [hsplit, doubleSum_regionConsecQubo_eq_min_iff, doubleSum_regionConsecQubo_eq_min_iff,
    ttpRowRegQubo_eq_zero_iff, ttpColRegQubo_eq_zero_iff]

/-- Cylindrical TTP QUBO (`main.tex:644`): cyclic horizontal repetition (wrapping columns modulo
`M`), open vertical repetition (`N ≥ 2`), and row/column regularity, with minimum energy
`(N - 1) * M / 2`. -/
def ttpCylindricalQubo {N M : ℕ} (hM : 0 < M) : QuboForm (Fin N × Fin M) :=
  (∑ i : Fin N, ∑ j : Fin M, regionConsecQubo (toroidalHorizTriple hM i j) 1) +
  ttpVertRepQubo N M + ttpRowRegQubo N M + ttpColRegQubo N M

/-- Exact ground-state characterization of `ttpCylindricalQubo` (minimum energy `(N - 1) * M / 2`
for `N ≥ 2` and `M ≥ 1`). -/
theorem ttpCylindricalQubo_eq_min_iff {N M : ℕ} (hN : 2 ≤ N) (hM : 0 < M)
    (x : Fin N × Fin M → Bool) :
    (ttpCylindricalQubo (N := N) hM).eval x = (((N : ℝ) - 1) * (M : ℝ)) / 2 ↔
      (∀ (i : Fin N) (j : Fin M),
        countTrue (toroidalHorizTriple hM i j) x = 1 ∨
          countTrue (toroidalHorizTriple hM i j) x = 2) ∧
      NoVertTriple N M x ∧ RowRegular N M x ∧ ColRegular N M x := by
  simp only [ttpCylindricalQubo, QuboForm.eval_add, QuboForm.eval_sum]
  have h1 := doubleSum_regionConsecQubo_ge (toroidalHorizTriple (N := N) hM) x
  have h2 := ttpVertRepQubo_ge N M x
  have h3 := ttpRowRegQubo_nonneg N M x
  have h4 := ttpColRegQubo_nonneg N M x
  have hNsub : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by rw [Nat.cast_sub hN]; norm_num
  have hsum_eq :
      ((N : ℝ) * (M : ℝ)) / 4 + (((N - 2 : ℕ) : ℝ) * (M : ℝ)) / 4 =
        (((N : ℝ) - 1) * (M : ℝ)) / 2 := by
    rw [hNsub]; ring
  have hsplit :
      (∑ i : Fin N, ∑ j : Fin M, (regionConsecQubo (toroidalHorizTriple hM i j) 1).eval x) +
      (ttpVertRepQubo N M).eval x + (ttpRowRegQubo N M).eval x + (ttpColRegQubo N M).eval x =
        (((N : ℝ) - 1) * (M : ℝ)) / 2 ↔
      (∑ i : Fin N, ∑ j : Fin M, (regionConsecQubo (toroidalHorizTriple hM i j) 1).eval x) =
        ((N : ℝ) * (M : ℝ)) / 4 ∧
      (ttpVertRepQubo N M).eval x = (((N - 2 : ℕ) : ℝ) * (M : ℝ)) / 4 ∧
      (ttpRowRegQubo N M).eval x = 0 ∧ (ttpColRegQubo N M).eval x = 0 := by
    constructor
    · intro h; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨a, b, c, d⟩; linarith
  rw [hsplit, doubleSum_regionConsecQubo_eq_min_iff, ttpVertRepQubo_eq_min_iff,
    ttpRowRegQubo_eq_zero_iff, ttpColRegQubo_eq_zero_iff]

/-- Section 3.3.5: Equality Regions (`main.tex:649`): if all cells in region `A` are linked by
`=` constraints (so `x` is constant on `A`), all cells in region `B` are linked by `=` constraints
(so `x` is constant on `B`), and a single `x` constraint links some `a₀ ∈ A` and `b₀ ∈ B`, then
every cell in `A` has the opposite value from every cell in `B`. -/
theorem equality_regions_opposite {ι : Type*} {A B : Finset ι} {x : ι → Bool}
    (hA : ∀ a₁ ∈ A, ∀ a₂ ∈ A, x a₁ = x a₂)
    (hB : ∀ b₁ ∈ B, ∀ b₂ ∈ B, x b₁ = x b₂)
    {a₀ b₀ : ι} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (hcross : x a₀ ≠ x b₀) :
    ∀ a ∈ A, ∀ b ∈ B, x a ≠ x b := by
  intro a ha b hb heq
  exact hcross ((hA a₀ ha₀ a ha).trans (heq.trans (hB b hb b₀ hb₀)))

/-! ### Concrete Non-Vacuity Witnesses (`4 × 4` Takuzu / Toroidal & `6 × 6` Tango) -/

/-- Concrete 4×4 board (`1010 / 0101 / 1100 / 0011`) solving Takuzu (including global
non-repetition), Tango, and toroidal Takuzu simultaneously. -/
def takuzu4Sol (c : Fin 4 × Fin 4) : Bool :=
  match c.1.val, c.2.val with
  | 0, 0 | 0, 2 => true
  | 1, 1 | 1, 3 => true
  | 2, 0 | 2, 1 => true
  | 3, 2 | 3, 3 => true
  | _, _ => false

/-- Non-vacuity witness: `takuzu4Sol` satisfies `IsTakuzu` (with global non-repetition), attains
minimum `ttpQubo 4 4` energy `4`, and solves `ttpToroidalQubo 4 4` with energy `8`. -/
theorem takuzu4Sol_witness :
    IsTakuzu 4 4 {(0, 1)} {(0, 0)} takuzu4Sol ∧
    (ttpQubo 4 4).eval takuzu4Sol = 4 ∧
    (ttpToroidalQubo (N := 4) (M := 4) (by omega) (by omega)).eval takuzu4Sol = 8 := by
  have hcore : IsTTPCore 4 4 takuzu4Sol := by
    refine ⟨by decide, by decide, by decide, by decide⟩
  have htak : IsTakuzu 4 4 {(0, 1)} {(0, 0)} takuzu4Sol := by
    refine ⟨hcore, by decide, by decide, ?_, ?_⟩
    · intro a b hab heq
      have hcontra : ∀ x y : Fin 4, x ≠ y → ∃ j : Fin 4, takuzu4Sol (x, j) ≠ takuzu4Sol (y, j) := by
        decide
      rcases hcontra a b hab with ⟨j, hj⟩
      exact hj (congrFun heq j)
    · intro a b hab heq
      have hcontra : ∀ x y : Fin 4, x ≠ y → ∃ i : Fin 4, takuzu4Sol (i, x) ≠ takuzu4Sol (i, y) := by
        decide
      rcases hcontra a b hab with ⟨i, hi⟩
      exact hi (congrFun heq i)
  have hq : (ttpQubo 4 4).eval takuzu4Sol = 4 := by
    have h := (ttpQubo_eq_min_iff (N := 4) (M := 4) (by omega) (by omega) takuzu4Sol).mpr hcore
    norm_num at h
    exact h
  have htor : (ttpToroidalQubo (N := 4) (M := 4) (by omega) (by omega)).eval takuzu4Sol = 8 := by
    have hcond :
        (∀ (i : Fin 4) (j : Fin 4),
          countTrue (toroidalHorizTriple (N := 4) (M := 4) (by omega) i j) takuzu4Sol = 1 ∨
            countTrue (toroidalHorizTriple (N := 4) (M := 4) (by omega) i j) takuzu4Sol = 2) ∧
        (∀ (i : Fin 4) (j : Fin 4),
          countTrue (toroidalVertTriple (N := 4) (M := 4) (by omega) i j) takuzu4Sol = 1 ∨
            countTrue (toroidalVertTriple (N := 4) (M := 4) (by omega) i j) takuzu4Sol = 2) ∧
        RowRegular 4 4 takuzu4Sol ∧ ColRegular 4 4 takuzu4Sol :=
      ⟨by decide, by decide, hcore.1, hcore.2.1⟩
    have h := (ttpToroidalQubo_eq_min_iff (N := 4) (M := 4) (by omega) (by omega) takuzu4Sol).mpr
      hcond
    norm_num at h
    exact h
  exact ⟨htak, hq, htor⟩

/-- Concrete 6×6 LinkedIn Tango board (`101010 / 010101 / 110010 / 001101 / 100110 / 011001`)
with initial cells and both `=` and `x` constraints (`main.tex:451`). -/
def tango6Sol (c : Fin 6 × Fin 6) : Bool :=
  match c.1.val, c.2.val with
  | 0, 0 | 0, 2 | 0, 4 => true
  | 1, 1 | 1, 3 | 1, 5 => true
  | 2, 0 | 2, 1 | 2, 4 => true
  | 3, 2 | 3, 3 | 3, 5 => true
  | 4, 0 | 4, 3 | 4, 4 => true
  | 5, 1 | 5, 2 | 5, 5 => true
  | _, _ => false

/-- Non-vacuity witness: `tango6Sol` solves a 6×6 Tango instance with initial values, horizontal
and vertical `=` constraints, and horizontal and vertical `x` constraints, achieving exact minimum
energy `(6·6 - 6 - 6) / 2 = 12`. -/
theorem tango6Sol_witness :
    let A_I0 : Finset (Fin 6 × Fin 6) := {(0, 1), (3, 0)}
    let A_I1 : Finset (Fin 6 × Fin 6) := {(0, 0), (2, 1)}
    let eqPairs : Finset ((Fin 6 × Fin 6) × (Fin 6 × Fin 6)) :=
      {((2, 0), (2, 1)), ((1, 1), (2, 1))}
    let crossPairs : Finset ((Fin 6 × Fin 6) × (Fin 6 × Fin 6)) :=
      {((0, 0), (0, 1)), ((0, 0), (1, 0))}
    IsTango 6 6 A_I0 A_I1 eqPairs crossPairs tango6Sol ∧
      (ttpFullQubo eqPairs crossPairs).eval tango6Sol = 12 := by
  dsimp only
  have hcore : IsTTPCore 6 6 tango6Sol :=
    ⟨by decide, by decide, by decide, by decide⟩
  have htango : IsTango 6 6 {(0, 1), (3, 0)} {(0, 0), (2, 1)}
      {((2, 0), (2, 1)), ((1, 1), (2, 1))} {((0, 0), (0, 1)), ((0, 0), (1, 0))} tango6Sol := by
    refine ⟨hcore, ?_, ?_, ?_, ?_⟩
    · intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> decide
    · intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> decide
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> decide
  have hq : (ttpFullQubo (N := 6) (M := 6)
      {((2, 0), (2, 1)), ((1, 1), (2, 1))} {((0, 0), (0, 1)), ((0, 0), (1, 0))}).eval tango6Sol =
      12 := by
    have h := (ttpFullQubo_eq_min_iff (N := 6) (M := 6) (by omega) (by omega)
      {((2, 0), (2, 1)), ((1, 1), (2, 1))} {((0, 0), (0, 1)), ((0, 0), (1, 0))} tango6Sol).mpr
      ⟨htango.1, htango.2.2.2.1, htango.2.2.2.2⟩
    norm_num at h
    exact h
  exact ⟨htango, hq⟩

end

end Papers.arxiv_2410_06429

end
