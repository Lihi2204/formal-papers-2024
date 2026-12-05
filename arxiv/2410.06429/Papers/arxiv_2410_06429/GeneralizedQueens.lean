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

public import Papers.arxiv_2410_06429.Queens
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Queens, Distant Diagonals, Unified QUBO, and Toroidal Board (Pólya's Theorem)

This module formalizes Sections 2.3 and 2.4 of `arXiv:2410.06429`:

* **Arbitrary row/column counts & irregular boards** (Sec. 2.3.1): exact equivalence of fixing
  initial queens / exterior cells and reducing row/column quotas `r_i - p_i`, `c_j - q_j`.
* **Distant diagonals constraint `d_{ij}`** (Sec. 2.3.2): general asymmetric attack sets `D''_{ij}`,
  exact zero-energy characterization, and recovery of `N`-Queens (`d = max N M`) and `LQueens`
  (`d = 1`).
* **Overlapping regions & combined `Q_g + Q_d`** (Sec. 2.3.3): subsumption of row/column QUBOs,
  combined zero-energy characterization, and counterexample documenting the `D_{i,j}` vs `D''_{i,j}`
  self-inclusion typo in Eq. (11) (`main.tex:249`).
* **Two consecutive counts & unified single-term QUBO** (Sec. 2.3.4): `Q_v` with minimum `N_V / 4`,
  unified `Q = ∑ (q_k + t_k/2 - ∑ x)²` with minimum `(∑ t_k) / 4`, and attacking-pair encoding.
* **Generalized `N`-Queens with initial queens** (Sec. 2.4, Eq. `main.tex:294`): quota adjustment
  `q_k - p_k` and exact ground-state characterization.
* **Toroidal and cylindrical `N`-Queens** (Sec. 2.3.5): exact QUBO characterizations and **Pólya's
  Theorem** proving that a toroidal `N`-Queens solution exists iff `gcd(N, 6) = 1` (for `N ≥ 2`,
  iff the minimum prime factor of `N` is at least `5`, `main.tex:273`), with concrete `N = 5`
  witness.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_06429

noncomputable section

/-! ### Row/Column Counts, Irregular Boards, and Initial-Queen Reduction (Sec. 2.3.1) -/

/-- Fixing initial queens `A_I` to `1` and exterior/forbidden cells (outside `A_I ∪ A_C`) to `0`
reduces every region count `countTrue R x` to `(R ∩ A_I).card + countTrue (R ∩ A_C) x`. -/
theorem countTrue_split_init {ι : Type*} [DecidableEq ι]
    (R A_I A_C : Finset ι) (hdisj : Disjoint A_I A_C) {x : ι → Bool}
    (hI : ∀ c ∈ A_I, x c = true) (hzero : ∀ c, c ∉ A_I → c ∉ A_C → x c = false) :
    countTrue R x = (R ∩ A_I).card + countTrue (R ∩ A_C) x := by
  rw [countTrue_eq_card_filter, countTrue_eq_card_filter]
  have hpart : R.filter (fun c ↦ x c = true) =
      (R ∩ A_I) ∪ ((R ∩ A_C).filter fun c ↦ x c = true) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hcR, hxc⟩
      by_cases hcI : c ∈ A_I
      · exact Or.inl ⟨hcR, hcI⟩
      · by_cases hcC : c ∈ A_C
        · exact Or.inr ⟨⟨hcR, hcC⟩, hxc⟩
        · have hf := hzero c hcI hcC
          rw [hxc] at hf
          exact Bool.noConfusion hf
    · rintro (⟨hcR, hcI⟩ | ⟨⟨hcR, _⟩, hxc⟩)
      · exact ⟨hcR, hI c hcI⟩
      · exact ⟨hcR, hxc⟩
  have hdisj' : Disjoint (R ∩ A_I) ((R ∩ A_C).filter fun c ↦ x c = true) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).2
      (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).2
  rw [hpart, Finset.card_union_of_disjoint hdisj']

/-- Initial-condition quota reduction for arbitrary row and column counts on an `N × M` (possibly
irregular) board (Sec. 2.3.1, `main.tex:194–219`): when `x` fixes `A_I` to `1` and all cells
outside `A_I ∪ A_C` to `0`, the full row/column QUBO equals the reduced-quota QUBO on `A_C`. -/
theorem rowColQubo_init_reduction {N M : ℕ}
    (r : Fin N → ℕ) (c : Fin M → ℕ)
    (A_I A_C : Finset (Fin N × Fin M)) (hdisj : Disjoint A_I A_C)
    (hr_le : ∀ i : Fin N, (rowCells N M i ∩ A_I).card ≤ r i)
    (hc_le : ∀ j : Fin M, (colCells N M j ∩ A_I).card ≤ c j)
    {x : Fin N × Fin M → Bool}
    (hI : ∀ p ∈ A_I, x p = true) (hzero : ∀ p, p ∉ A_I → p ∉ A_C → x p = false) :
    (rowCountQubo N M r + colCountQubo N M c).eval x =
      (∑ i : Fin N, regionTargetQubo (rowCells N M i ∩ A_C)
        (((r i - (rowCells N M i ∩ A_I).card : ℕ) : ℝ))).eval x +
      (∑ j : Fin M, regionTargetQubo (colCells N M j ∩ A_C)
        (((c j - (colCells N M j ∩ A_I).card : ℕ) : ℝ))).eval x := by
  simp only [QuboForm.eval_add, QuboForm.eval_sum, rowCountQubo_eval, colCountQubo_eval]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [regionTargetQubo_eval, regionTargetQubo_eval, sum_bit_eq_countTrue, sum_bit_eq_countTrue,
      countTrue_split_init (rowCells N M i) A_I A_C hdisj hI hzero,
      Nat.cast_sub (hr_le i), Nat.cast_add]
    ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [regionTargetQubo_eval, regionTargetQubo_eval, sum_bit_eq_countTrue, sum_bit_eq_countTrue,
      countTrue_split_init (colCells N M j) A_I A_C hdisj hI hzero,
      Nat.cast_sub (hc_le j), Nat.cast_add]
    ring

/-! ### Distant Diagonals Constraint (Sec. 2.3.2) -/

/-- Set `D''_{i,j}` of diagonal cells at distance `1 ≤ dist ≤ d(i,j)` from `(i, j)`
(excluding `(i, j)` itself, `main.tex:221–229`). -/
@[expose]
def distantDiagSet (N M : ℕ) (d : Fin N × Fin M → ℕ) (c : Fin N × Fin M) :
    Finset (Fin N × Fin M) :=
  Finset.univ.filter fun c' ↦
    diagAttack c c' ∧ Int.natAbs ((c.1 : ℤ) - (c'.1 : ℤ)) ≤ d c

/-- Distant diagonals QUBO `Q_d = ∑_{i,j} ∑_{(k,l) ∈ D''_{i,j}} x_{ij} x_{kl}` (Eq. (10)). -/
def distantDiagQubo (N M : ℕ) (d : Fin N × Fin M → ℕ) : QuboForm (Fin N × Fin M) :=
  attackQubo (distantDiagSet N M d)

/-- Zero-energy characterization of `distantDiagQubo` for arbitrary cell-dependent (possibly
asymmetric) distances `d : Fin N × Fin M → ℕ`. -/
theorem distantDiagQubo_eq_zero_iff (N M : ℕ) (d : Fin N × Fin M → ℕ)
    (x : Fin N × Fin M → Bool) :
    (distantDiagQubo N M d).eval x = 0 ↔
      ∀ c c' : Fin N × Fin M,
        diagAttack c c' → Int.natAbs ((c.1 : ℤ) - (c'.1 : ℤ)) ≤ d c →
        x c = true → x c' = false := by
  rw [distantDiagQubo, attackQubo_eq_zero_iff]
  constructor
  · intro h c c' hatt hdist hx
    exact h c c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hatt, hdist⟩) hx
  · intro h c c' hmem hx
    rcases (Finset.mem_filter.mp hmem).2 with ⟨hatt, hdist⟩
    exact h c c' hatt hdist hx

/-- Specialization to `N`-Queens (`main.tex:223`): `d_{ij} = max(N, M)` recovers the full
diagonal attack relation `diagAttack`. -/
theorem mem_distantDiagSet_max_iff {N M : ℕ} (c c' : Fin N × Fin M) :
    c' ∈ distantDiagSet N M (fun _ ↦ max N M) c ↔ diagAttack c c' := by
  simp only [distantDiagSet, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro _
  have h1 : Int.natAbs ((c.1 : ℤ) - (c'.1 : ℤ)) ≤ N := by omega
  exact le_trans h1 (le_max_left N M)

/-- Specialization to `LQueens` (`main.tex:223`): `d_{ij} = 1` recovers the adjacent diagonal
attack relation `adjDiagAttack`. -/
theorem mem_distantDiagSet_one_iff {N M : ℕ} (c c' : Fin N × Fin M) :
    c' ∈ distantDiagSet N M (fun _ ↦ 1) c ↔ adjDiagAttack c c' := by
  simp only [distantDiagSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hatt, hle⟩
    have hrne : c.1.val ≠ c'.1.val := fun heq ↦ diagAttack_row_ne hatt (Fin.ext heq)
    have hpos : 1 ≤ Int.natAbs ((c.1 : ℤ) - (c'.1 : ℤ)) := by omega
    have heq1 : Int.natAbs ((c.1 : ℤ) - (c'.1 : ℤ)) = 1 := le_antisymm hle hpos
    exact ⟨heq1, by rw [← hatt.2, heq1]⟩
  · intro hadj
    exact ⟨adjDiagAttack_imp_diagAttack hadj, by rw [hadj.1]⟩

/-! ### Overlapping Regions, Combined `Q_g + Q_d`, and Unified QUBO (Sec. 2.3.3–2.3.4) -/

/-- Exact region-count QUBO `Q_g = ∑_k (q_k - ∑_{c ∈ R_k} x_c)²` for arbitrary (possibly
overlapping) regions `R_k` and counts `q_k` (Sec. 2.3.3). -/
def regionsExactQubo {ι : Type*} [DecidableEq ι] {N_R : ℕ}
    (R : Fin N_R → Finset ι) (q : Fin N_R → ℕ) : QuboForm ι :=
  ∑ k : Fin N_R, regionTargetQubo (R k) (q k : ℝ)

/-- `regionsExactQubo` is nonnegative. -/
theorem regionsExactQubo_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {N_R : ℕ}
    (R : Fin N_R → Finset ι) (q : Fin N_R → ℕ) (x : ι → Bool) :
    0 ≤ (regionsExactQubo R q).eval x := by
  rw [regionsExactQubo, QuboForm.eval_sum]
  exact Finset.sum_nonneg fun k _ ↦ regionTargetQubo_nonneg _ _ _

/-- Zero-energy characterization of `regionsExactQubo`. -/
theorem regionsExactQubo_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {N_R : ℕ}
    (R : Fin N_R → Finset ι) (q : Fin N_R → ℕ) (x : ι → Bool) :
    (regionsExactQubo R q).eval x = 0 ↔ ∀ k : Fin N_R, countTrue (R k) x = q k := by
  rw [regionsExactQubo, QuboForm.eval_sum,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ regionTargetQubo_nonneg _ _ _)]
  simp only [Finset.mem_univ, forall_const, regionExactQubo_eq_zero_iff]

/-- `regionsExactQubo` directly subsumes `rowCountQubo` (`main.tex:241`). -/
theorem rowCountQubo_eval_eq_regionsExactQubo (N M : ℕ) (r : Fin N → ℕ)
    (x : Fin N × Fin M → Bool) :
    (rowCountQubo N M r).eval x = (regionsExactQubo (rowCells N M) r).eval x := by
  rw [rowCountQubo_eval, regionsExactQubo, QuboForm.eval_sum]

/-- `regionsExactQubo` directly subsumes `colCountQubo` (`main.tex:241`). -/
theorem colCountQubo_eval_eq_regionsExactQubo (N M : ℕ) (c : Fin M → ℕ)
    (x : Fin N × Fin M → Bool) :
    (colCountQubo N M c).eval x = (regionsExactQubo (colCells N M) c).eval x := by
  rw [colCountQubo_eval, regionsExactQubo, QuboForm.eval_sum]

/-- Combined generalized exact-regions + irreflexive attack QUBO `Q = Q_g + Q_d`
(Sec. 2.3.3, Eq. (11) with irreflexive `D''` in place of self-inclusive `D`). -/
theorem generalQueensExactQubo_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {N_R : ℕ}
    (R : Fin N_R → Finset ι) (q : Fin N_R → ℕ) (D : ι → Finset ι) (x : ι → Bool) :
    (regionsExactQubo R q + attackQubo D).eval x = 0 ↔
      (∀ k : Fin N_R, countTrue (R k) x = q k) ∧
      (∀ u, ∀ v ∈ D u, x u = true → x v = false) := by
  rw [QuboForm.eval_add]
  have h1 := regionsExactQubo_nonneg R q x
  have h2 := attackQubo_nonneg D x
  have hsplit : (regionsExactQubo R q).eval x + (attackQubo D).eval x = 0 ↔
      (regionsExactQubo R q).eval x = 0 ∧ (attackQubo D).eval x = 0 := by
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨ha, hb⟩; linarith
  rw [hsplit, regionsExactQubo_eq_zero_iff, attackQubo_eq_zero_iff]

/-- Formalization note counterexample (`main.tex:249`): in Eq. (11), summing the attack term over
self-inclusive `D_{i,j}` (which contains `(i, j)`) instead of `D''_{i,j}` adds `x_{ij}² = x_{ij}`,
giving positive diagonal energy `4` on the valid 4-Queens solution `nQueens4Sol`. -/
theorem eq_general1_selfInclusive_diag_counterexample :
    IsNQueens nQueens4Sol ∧ (attackQubo (diagUnion 4)).eval nQueens4Sol = 4 := by
  refine ⟨nQueens4Sol_isNQueens, ?_⟩
  rw [attackQubo_eval]
  have hdiag : ∀ c : Fin 4 × Fin 4,
      (∑ d ∈ diagUnion 4 c, bit (nQueens4Sol c) * bit (nQueens4Sol d)) = bit (nQueens4Sol c) := by
    intro c
    cases hxc : nQueens4Sol c
    · simp
    · rw [← Finset.add_sum_erase _ _ (mem_diagUnion.mpr (Or.inl rfl))]
      have hrest : ∑ d ∈ (diagUnion 4 c).erase c, bit true * bit (nQueens4Sol d) = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hne : d ≠ c := (Finset.mem_erase.mp hd).1
        have hmem := mem_diagUnion.mp (Finset.mem_erase.mp hd).2
        have hatt : diagAttack c d := hmem.resolve_left hne
        rw [isNQueens_no_diagAttack nQueens4Sol_isNQueens hatt hxc]
        simp
      rw [hrest, add_zero, hxc, bit_mul_self]
  simp only [hdiag, sum_bit_univ_eq_totalTrue, isNQueens_totalTrue nQueens4Sol_isNQueens]
  norm_num

/-- Consecutive-two regions QUBO `Q_v = ∑_k (v_k + 1/2 - ∑_{c ∈ V_k} x_c)²` (Sec. 2.3.4, Eq. (12)).
-/
def regionsConsecQubo {ι : Type*} [DecidableEq ι] {N_V : ℕ}
    (V : Fin N_V → Finset ι) (v : Fin N_V → ℕ) : QuboForm ι :=
  ∑ k : Fin N_V, regionConsecQubo (V k) (v k)

/-- Lower bound for `regionsConsecQubo`: energy is at least `N_V / 4`. -/
theorem regionsConsecQubo_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {N_V : ℕ}
    (V : Fin N_V → Finset ι) (v : Fin N_V → ℕ) (x : ι → Bool) :
    (N_V : ℝ) / 4 ≤ (regionsConsecQubo V v).eval x := by
  rw [regionsConsecQubo, QuboForm.eval_sum]
  calc (N_V : ℝ) / 4 = ∑ _k : Fin N_V, ((1 : ℝ) / 4) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ k : Fin N_V, (regionConsecQubo (V k) (v k)).eval x :=
        Finset.sum_le_sum fun k _ ↦ regionConsecQubo_ge_quarter (V k) (v k) x

/-- Ground-state characterization of `regionsConsecQubo` (Sec. 2.3.4): energy equals `N_V / 4`
iff every region `V k` contains `v k` or `v k + 1` occupied cells. -/
theorem regionsConsecQubo_eq_min_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {N_V : ℕ}
    (V : Fin N_V → Finset ι) (v : Fin N_V → ℕ) (x : ι → Bool) :
    (regionsConsecQubo V v).eval x = (N_V : ℝ) / 4 ↔
      ∀ k : Fin N_V, countTrue (V k) x = v k ∨ countTrue (V k) x = v k + 1 := by
  rw [regionsConsecQubo, QuboForm.eval_sum]
  have hconst : (N_V : ℝ) / 4 = ∑ _k : Fin N_V, ((1 : ℝ) / 4) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hconst, eq_comm,
    Finset.sum_eq_sum_iff_of_le (fun k _ ↦ regionConsecQubo_ge_quarter (V k) (v k) x)]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun k ↦ by rw [eq_comm, regionConsecQubo_eq_quarter_iff]

/-- Unified single-term generalized Queens QUBO `Q = ∑_{k} (q_k + t_k/2 - ∑_{c ∈ R_k} x_c)²`
(Sec. 2.3.4, Eq. (14)). -/
def unifiedRegionsQubo {ι : Type*} [DecidableEq ι] {N_T : ℕ}
    (R : Fin N_T → Finset ι) (q : Fin N_T → ℕ) (t : Fin N_T → Bool) : QuboForm ι :=
  ∑ k : Fin N_T, regionUnifiedQubo (R k) (q k) (t k)

/-- Exact minimum energy of `unifiedRegionsQubo`: `(∑ k, bit (t k)) / 4`. -/
def unifiedRegionsMin {N_T : ℕ} (t : Fin N_T → Bool) : ℝ :=
  ∑ k : Fin N_T, regionUnifiedMin (t k)

/-- Lower bound for `unifiedRegionsQubo`. -/
theorem unifiedRegionsQubo_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {N_T : ℕ}
    (R : Fin N_T → Finset ι) (q : Fin N_T → ℕ) (t : Fin N_T → Bool) (x : ι → Bool) :
    unifiedRegionsMin t ≤ (unifiedRegionsQubo R q t).eval x := by
  rw [unifiedRegionsMin, unifiedRegionsQubo, QuboForm.eval_sum]
  exact Finset.sum_le_sum fun k _ ↦ regionUnifiedQubo_ge (R k) (q k) (t k) x

/-- Exact ground-state characterization of `unifiedRegionsQubo` (Sec. 2.3.4, Eq. (14)):
achieves minimum energy `unifiedRegionsMin t` iff every exact region (`t k = false`) has `q k`
queens and every two-count region (`t k = true`) has `q k` or `q k + 1` queens. -/
theorem unifiedRegionsQubo_eq_min_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {N_T : ℕ}
    (R : Fin N_T → Finset ι) (q : Fin N_T → ℕ) (t : Fin N_T → Bool) (x : ι → Bool) :
    (unifiedRegionsQubo R q t).eval x = unifiedRegionsMin t ↔
      ∀ k : Fin N_T,
        if t k then countTrue (R k) x = q k ∨ countTrue (R k) x = q k + 1
        else countTrue (R k) x = q k := by
  rw [unifiedRegionsMin, unifiedRegionsQubo, QuboForm.eval_sum, eq_comm,
    Finset.sum_eq_sum_iff_of_le (fun k _ ↦ regionUnifiedQubo_ge (R k) (q k) (t k) x)]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun k ↦ by rw [eq_comm, regionUnifiedQubo_eq_min_iff]

/-- Attacking-pair encoding via `regionConsecQubo` with `v = 0` (repaired form of `main.tex:260`):
for any distinct cells `u ≠ v`, `regionConsecQubo {u, v} 0` attains its minimum `1/4` iff `u` and
`v` are not both occupied. -/
theorem regionConsecQubo_pair_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u v : ι} (huv : u ≠ v) (x : ι → Bool) :
    (regionConsecQubo ({u, v} : Finset ι) 0).eval x = 1 / 4 ↔
      ¬(x u = true ∧ x v = true) := by
  rw [regionConsecQubo_eq_quarter_iff, countTrue_eq_card_filter]
  have hcard : (({u, v} : Finset ι).filter fun i ↦ x i = true).card =
      (if x u = true then 1 else 0) + (if x v = true then 1 else 0) := by
    rw [Finset.filter_insert, Finset.filter_singleton]
    by_cases hxu : x u = true <;> by_cases hxv : x v = true <;>
      simp [hxu, hxv, huv]
  rw [hcard]
  cases x u <;> cases x v <;> simp

/-! ### Generalized `N`-Queens with Initial Queens (Sec. 2.4, Eq. `main.tex:294`) -/

/-- Exact quota-adjusted generalized Queens QUBO with initial queens `A_I` (`main.tex:294`):
given arbitrary board cells `S`, initial queens `A_I ⊆ S`, regions `R_k`, targets `q_k`,
two-count flags `t_k`, and `p_k = (R_k ∩ A_I).card ≤ q_k`, fixing `A_I` to `1` and cells outside
`A_I ∪ A_C` to `0` makes the quota-adjusted QUBO on `R_k ∩ A_C` identically equal to the full
`unifiedRegionsQubo`. -/
theorem generalizedQueensInitQubo_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {N_R : ℕ}
    (R : Fin N_R → Finset ι) (q : Fin N_R → ℕ) (t : Fin N_R → Bool)
    (A_I A_C : Finset ι) (hdisj : Disjoint A_I A_C)
    (hp_le : ∀ k : Fin N_R, (R k ∩ A_I).card ≤ q k)
    {x : ι → Bool} (hI : ∀ c ∈ A_I, x c = true) (hzero : ∀ c, c ∉ A_I → c ∉ A_C → x c = false) :
    (unifiedRegionsQubo (fun k ↦ R k ∩ A_C) (fun k ↦ q k - (R k ∩ A_I).card) t).eval x =
      (unifiedRegionsQubo R q t).eval x := by
  simp only [unifiedRegionsQubo, QuboForm.eval_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [regionUnifiedQubo_eval, sum_bit_eq_countTrue,
    countTrue_split_init (R k) A_I A_C hdisj hI hzero, Nat.cast_sub (hp_le k), Nat.cast_add]
  ring

/-! ### Toroidal & Cylindrical `N`-Queens and Pólya's Theorem (Sec. 2.3.5) -/

/-- Two distinct cells on the `N × N` torus attack diagonally iff `i₁ - j₁ ≡ i₂ - j₂ (mod N)`
or `i₁ + j₁ ≡ i₂ + j₂ (mod N)`. -/
@[expose]
def toroidalDiagAttack {N : ℕ} (c₁ c₂ : Fin N × Fin N) : Prop :=
  c₁ ≠ c₂ ∧
    (((c₁.1 : ZMod N) - (c₁.2 : ZMod N) = (c₂.1 : ZMod N) - (c₂.2 : ZMod N)) ∨
     ((c₁.1 : ZMod N) + (c₁.2 : ZMod N) = (c₂.1 : ZMod N) + (c₂.2 : ZMod N)))

instance {N : ℕ} (c₁ c₂ : Fin N × Fin N) : Decidable (toroidalDiagAttack c₁ c₂) :=
  inferInstanceAs (Decidable (c₁ ≠ c₂ ∧
    (((c₁.1 : ZMod N) - (c₁.2 : ZMod N) = (c₂.1 : ZMod N) - (c₂.2 : ZMod N)) ∨
     ((c₁.1 : ZMod N) + (c₁.2 : ZMod N) = (c₂.1 : ZMod N) + (c₂.2 : ZMod N)))))

/-- Toroidal `N`-Queens solution predicate (Sec. 2.3.5). -/
def IsToroidalNQueens {N : ℕ} (x : Fin N × Fin N → Bool) : Prop :=
  (∀ i : Fin N, countTrue (rowCells N N i) x = 1) ∧
  (∀ j : Fin N, countTrue (colCells N N j) x = 1) ∧
  (∀ c₁ c₂ : Fin N × Fin N, toroidalDiagAttack c₁ c₂ → x c₁ = true → x c₂ = false)

/-- Toroidal lower-row diagonal attack set `D'_{i,j}` (`main.tex:282`). -/
def toroidalDiagLower (N : ℕ) (c : Fin N × Fin N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun d ↦ c.1.val < d.1.val ∧ toroidalDiagAttack c d

/-- QUBO for toroidal `N`-Queens (Sec. 2.3.5, `main.tex:282`). -/
def toroidalNQueensQubo (N : ℕ) : QuboForm (Fin N × Fin N) :=
  rowCountQubo N N (fun _ ↦ 1) +
  colCountQubo N N (fun _ ↦ 1) +
  attackQubo (toroidalDiagLower N)

/-- Exact zero-energy characterization of `toroidalNQueensQubo`. -/
theorem toroidalNQueensQubo_eq_zero_iff (N : ℕ) (x : Fin N × Fin N → Bool) :
    (toroidalNQueensQubo N).eval x = 0 ↔ IsToroidalNQueens x := by
  simp only [toroidalNQueensQubo, QuboForm.eval_add]
  have hr := rowCountQubo_nonneg N N (fun _ ↦ 1) x
  have hc := colCountQubo_nonneg N N (fun _ ↦ 1) x
  have hd := attackQubo_nonneg (toroidalDiagLower N) x
  have hsum0 :
      (rowCountQubo N N (fun _ ↦ 1)).eval x + (colCountQubo N N (fun _ ↦ 1)).eval x +
        (attackQubo (toroidalDiagLower N)).eval x = 0 ↔
      (rowCountQubo N N (fun _ ↦ 1)).eval x = 0 ∧
      (colCountQubo N N (fun _ ↦ 1)).eval x = 0 ∧
      (attackQubo (toroidalDiagLower N)).eval x = 0 := by
    constructor
    · intro h; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; linarith
  rw [hsum0, rowCountQubo_eq_zero_iff, colCountQubo_eq_zero_iff, attackQubo_eq_zero_iff]
  unfold IsToroidalNQueens
  refine and_congr_right fun hrow ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h c₁ c₂ hatt hx1
    by_cases hrow_eq : c₁.1 = c₂.1
    · by_contra hx2
      have hx2' : x c₂ = true := by cases h' : x c₂ <;> simp_all
      have heq := (countTrue_le_one_iff (rowCells N N c₁.1) x).mp (by rw [hrow c₁.1])
        c₁ (mem_rowCells.mpr rfl) c₂ (mem_rowCells.mpr hrow_eq.symm) hx1 hx2'
      exact hatt.1 heq
    · have hrne : c₁.1.val ≠ c₂.1.val := fun heq ↦ hrow_eq (Fin.ext heq)
      rcases lt_or_gt_of_ne hrne with hlt | hgt
      · exact h c₁ c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hatt⟩) hx1
      · by_contra hx2
        have hx2' : x c₂ = true := by cases h' : x c₂ <;> simp_all
        have hsymm : toroidalDiagAttack c₂ c₁ :=
          ⟨hatt.1.symm, hatt.2.imp Eq.symm Eq.symm⟩
        have h1f := h c₂ c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hsymm⟩) hx2'
        rw [hx1] at h1f
        exact Bool.noConfusion h1f
  · intro h c₁ c₂ hmem hx1
    exact h c₁ c₂ (Finset.mem_filter.mp hmem).2.2 hx1

/-- Elementary identity `2 * ∑_{k < n} k = n * (n - 1)` for Pólya's parity obstruction. -/
private theorem two_mul_sum_range (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, k = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel]; ring

/-- Elementary identity `6 * ∑_{k < n} k² = n * (n - 1) * (2 * n - 1)` for Pólya's mod-3
obstruction. -/
private theorem six_mul_sum_range_sq (n : ℕ) :
    6 * ∑ k ∈ Finset.range n, k ^ 2 = n * (n - 1) * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases m with
    | zero => simp
    | succ k =>
      have h1 : k + 1 + 1 - 1 = k + 1 := by omega
      have h2 : 2 * (k + 1 + 1) - 1 = 2 * k + 3 := by omega
      have h3 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have h4 : k + 1 - 1 = k := by omega
      rw [h1, h2, h3, h4]
      ring

/-- `Fin.val` cast back into `ZMod (n + 1)` is the identity on `ZMod (n + 1)`. -/
private theorem finVal_cast_zmod (n : ℕ) (z : ZMod (n + 1)) :
    ((Fin.val (n := n + 1) z : ℕ) : ZMod (n + 1)) = z :=
  ZMod.natCast_zmod_val z

/-- Sum of all elements of `ZMod (n + 1)` equals the cast of `∑_{k < n + 1} k`. -/
private theorem sum_zmod_succ_eq_sum_range (n : ℕ) :
    (∑ z : ZMod (n + 1), z) = ((∑ k ∈ Finset.range (n + 1), k : ℕ) : ZMod (n + 1)) := by
  rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun k ↦ (k : ZMod (n + 1)))]
  exact Finset.sum_congr rfl fun z _ ↦ (finVal_cast_zmod n z).symm

/-- Sum of squares of all elements of `ZMod (n + 1)` equals the cast of `∑_{k < n + 1} k²`. -/
private theorem sum_zmod_succ_sq_eq_sum_range (n : ℕ) :
    (∑ z : ZMod (n + 1), z ^ 2) = ((∑ k ∈ Finset.range (n + 1), k ^ 2 : ℕ) : ZMod (n + 1)) := by
  rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun k ↦ ((k ^ 2 : ℕ) : ZMod (n + 1)))]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Nat.cast_pow, finVal_cast_zmod]

/-- **Pólya's Theorem for Toroidal `N`-Queens** (1918; cited in Sec. 2.3.5, `main.tex:273`):
for every `N ≥ 1`, a toroidal `N`-Queens solution exists iff `gcd(N, 6) = 1` (i.e., `2 ∤ N` and
`3 ∤ N`). -/
theorem exists_isToroidalNQueens_iff {N : ℕ} (hN : 1 ≤ N) :
    (∃ x : Fin N × Fin N → Bool, IsToroidalNQueens x) ↔ Nat.Coprime N 6 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  constructor
  · rintro ⟨x, hx⟩
    -- Extract the permutation `π : ZMod (n + 1) → ZMod (n + 1)` (same type as `Fin (n + 1)`).
    have hex : ∀ i : Fin (n + 1), ∃ j : Fin (n + 1), x (i, j) = true := by
      intro i
      have hpos : 0 < ((rowCells (n + 1) (n + 1) i).filter fun c ↦ x c = true).card := by
        rw [← countTrue_eq_card_filter, hx.1 i]; omega
      rcases Finset.card_pos.mp hpos with ⟨c, hc⟩
      have hci : c.1 = i := mem_rowCells.mp (Finset.mem_filter.mp hc).1
      exact ⟨c.2, by rw [← hci]; exact (Finset.mem_filter.mp hc).2⟩
    choose π hπ using hex
    have hπ_inj : Function.Injective π := by
      intro i₁ i₂ heq
      have hle : countTrue (colCells (n + 1) (n + 1) (π i₁)) x ≤ 1 := by rw [hx.2.1]
      have hc := (countTrue_le_one_iff (colCells (n + 1) (n + 1) (π i₁)) x).mp hle
        (i₁, π i₁) (mem_colCells.mpr rfl)
        (i₂, π i₂) (mem_colCells.mpr heq.symm) (hπ i₁) (hπ i₂)
      exact congrArg Prod.fst hc
    let toZ : Fin (n + 1) ≃ ZMod (n + 1) := Equiv.refl (Fin (n + 1))
    let f : ZMod (n + 1) → ZMod (n + 1) := fun z ↦ toZ (π (toZ.symm z))
    have hf_bij : Function.Bijective f :=
      (Finite.injective_iff_bijective).mp (toZ.injective.comp (hπ_inj.comp toZ.symm.injective))
    have hcast : ∀ i : Fin (n + 1), ((i.val : ℕ) : ZMod (n + 1)) = toZ i :=
      fun i ↦ ZMod.natCast_zmod_val (toZ i)
    have hsub_inj : Function.Injective (fun z : ZMod (n + 1) ↦ f z - z) := by
      intro z₁ z₂ heq
      by_contra hne
      have hi_ne : toZ.symm z₁ ≠ toZ.symm z₂ := fun h ↦ hne (toZ.symm.injective h)
      have hc_ne : (toZ.symm z₁, π (toZ.symm z₁)) ≠ (toZ.symm z₂, π (toZ.symm z₂)) :=
        fun h ↦ hi_ne (congrArg Prod.fst h)
      have hatt : toroidalDiagAttack (N := n + 1)
          (toZ.symm z₁, π (toZ.symm z₁)) (toZ.symm z₂, π (toZ.symm z₂)) := by
        refine ⟨hc_ne, Or.inl ?_⟩
        simp only [hcast, Equiv.apply_symm_apply]
        have : -(f z₁ - z₁) = -(f z₂ - z₂) := congrArg Neg.neg heq
        simpa [f, neg_sub] using this
      have hfalse := hx.2.2 _ _ hatt (hπ (toZ.symm z₁))
      rw [hπ (toZ.symm z₂)] at hfalse
      exact Bool.noConfusion hfalse
    have hadd_inj : Function.Injective (fun z : ZMod (n + 1) ↦ f z + z) := by
      intro z₁ z₂ heq
      by_contra hne
      have hi_ne : toZ.symm z₁ ≠ toZ.symm z₂ := fun h ↦ hne (toZ.symm.injective h)
      have hc_ne : (toZ.symm z₁, π (toZ.symm z₁)) ≠ (toZ.symm z₂, π (toZ.symm z₂)) :=
        fun h ↦ hi_ne (congrArg Prod.fst h)
      have hatt : toroidalDiagAttack (N := n + 1)
          (toZ.symm z₁, π (toZ.symm z₁)) (toZ.symm z₂, π (toZ.symm z₂)) := by
        refine ⟨hc_ne, Or.inr ?_⟩
        simp only [hcast, Equiv.apply_symm_apply]
        simpa [f, add_comm] using heq
      have hfalse := hx.2.2 _ _ hatt (hπ (toZ.symm z₁))
      rw [hπ (toZ.symm z₂)] at hfalse
      exact Bool.noConfusion hfalse
    have hsub_bij : Function.Bijective (fun z : ZMod (n + 1) ↦ f z - z) :=
      (Finite.injective_iff_bijective).mp hsub_inj
    have hadd_bij : Function.Bijective (fun z : ZMod (n + 1) ↦ f z + z) :=
      (Finite.injective_iff_bijective).mp hadd_inj
    -- Step 1: Prove `2 ∤ n + 1`.
    have hnot2 : ¬(2 ∣ n + 1) := by
      rintro ⟨m, hm_eq⟩
      have hm : 1 ≤ m := by omega
      have hsum_f : ∑ z : ZMod (n + 1), f z = ∑ z : ZMod (n + 1), z :=
        Equiv.sum_comp (Equiv.ofBijective f hf_bij) (fun z ↦ z)
      have hsum_sub : ∑ z : ZMod (n + 1), (f z - z) = ∑ z : ZMod (n + 1), z :=
        Equiv.sum_comp (Equiv.ofBijective _ hsub_bij) (fun z ↦ z)
      have hzero : ∑ z : ZMod (n + 1), z = 0 := by
        rw [← hsum_sub, Finset.sum_sub_distrib, hsum_f, sub_self]
      rw [sum_zmod_succ_eq_sum_range, ZMod.natCast_eq_zero_iff] at hzero
      rw [hm_eq] at hzero
      have hval : ∑ k ∈ Finset.range (2 * m), k = m * (2 * m - 1) := by
        have h2 := two_mul_sum_range (2 * m)
        have h2' : 2 * ∑ k ∈ Finset.range (2 * m), k = 2 * (m * (2 * m - 1)) := by
          rw [h2]; ring
        omega
      rw [hval] at hzero
      rcases hzero with ⟨q, hq⟩
      have hq' : 2 * m - 1 = 2 * q := by nlinarith
      omega
    -- Step 2: Prove `3 ∤ n + 1`.
    have hnot3 : ¬(3 ∣ n + 1) := by
      rintro ⟨m, hm_eq⟩
      have hm : 1 ≤ m := by omega
      set S₂ : ZMod (n + 1) := ∑ z : ZMod (n + 1), z ^ 2
      have hsum_f2 : ∑ z : ZMod (n + 1), (f z) ^ 2 = S₂ :=
        Equiv.sum_comp (Equiv.ofBijective f hf_bij) (fun z : ZMod (n + 1) ↦ z ^ 2)
      have hsum_sub2 : ∑ z : ZMod (n + 1), (f z - z) ^ 2 = S₂ :=
        Equiv.sum_comp (Equiv.ofBijective _ hsub_bij) (fun z : ZMod (n + 1) ↦ z ^ 2)
      have hsum_add2 : ∑ z : ZMod (n + 1), (f z + z) ^ 2 = S₂ :=
        Equiv.sum_comp (Equiv.ofBijective _ hadd_bij) (fun z : ZMod (n + 1) ↦ z ^ 2)
      have hpar : S₂ + S₂ = 2 * S₂ + 2 * S₂ := by
        calc S₂ + S₂
            = (∑ z : ZMod (n + 1), (f z + z) ^ 2) + (∑ z : ZMod (n + 1), (f z - z) ^ 2) := by
              rw [hsum_add2, hsum_sub2]
          _ = ∑ z : ZMod (n + 1), ((f z + z) ^ 2 + (f z - z) ^ 2) := by
              rw [Finset.sum_add_distrib]
          _ = ∑ z : ZMod (n + 1), (2 * (f z) ^ 2 + 2 * z ^ 2) := by
              refine Finset.sum_congr rfl fun z _ ↦ by ring
          _ = 2 * S₂ + 2 * S₂ := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_f2]
      have h2S : (2 : ZMod (n + 1)) * S₂ = 0 := by
        have h' : 2 * S₂ = 4 * S₂ := by
          calc 2 * S₂ = S₂ + S₂ := by ring
            _ = 2 * S₂ + 2 * S₂ := hpar
            _ = 4 * S₂ := by ring
        have h'' : 4 * S₂ - 2 * S₂ = 0 := by rw [← h', sub_self]
        calc 2 * S₂ = 4 * S₂ - 2 * S₂ := by ring
          _ = 0 := h''
      have hcast2S : ((2 * ∑ k ∈ Finset.range (n + 1), k ^ 2 : ℕ) : ZMod (n + 1)) = 0 := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ← sum_zmod_succ_sq_eq_sum_range]
        exact h2S
      rw [ZMod.natCast_eq_zero_iff, hm_eq] at hcast2S
      have hval : 2 * ∑ k ∈ Finset.range (3 * m), k ^ 2 = m * (3 * m - 1) * (6 * m - 1) := by
        have h6 := six_mul_sum_range_sq (3 * m)
        have h6' : 3 * (2 * ∑ k ∈ Finset.range (3 * m), k ^ 2) =
            3 * (m * (3 * m - 1) * (6 * m - 1)) := by
          calc 3 * (2 * ∑ k ∈ Finset.range (3 * m), k ^ 2)
              = 6 * ∑ k ∈ Finset.range (3 * m), k ^ 2 := by ring
            _ = 3 * m * (3 * m - 1) * (2 * (3 * m) - 1) := h6
            _ = 3 * (m * (3 * m - 1) * (6 * m - 1)) := by
                have h23 : 2 * (3 * m) = 6 * m := by omega
                rw [h23]; ring
        omega
      rw [hval] at hcast2S
      rcases hcast2S with ⟨q, hq⟩
      have hq' : (3 * m - 1) * (6 * m - 1) = 3 * q := by nlinarith
      have hmod1 : (3 * m - 1) % 3 = 2 := by omega
      have hmod2 : (6 * m - 1) % 3 = 2 := by omega
      have hmodp : ((3 * m - 1) * (6 * m - 1)) % 3 = 1 := by
        rw [Nat.mul_mod, hmod1, hmod2]
      omega
    have hcop2 : Nat.Coprime (n + 1) 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2).symm
    have hcop3 : Nat.Coprime (n + 1) 3 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3).symm
    exact hcop2.mul_right hcop3
  · -- Sufficiency: `π(i) = 2 * i (mod n + 1)` solves toroidal `(n + 1)`-Queens.
    intro hcop6
    have hcop2 : Nat.Coprime 2 (n + 1) := (hcop6.coprime_dvd_right (by norm_num : 2 ∣ 6)).symm
    have hcop3 : Nat.Coprime 3 (n + 1) := (hcop6.coprime_dvd_right (by norm_num : 3 ∣ 6)).symm
    have hu2 : IsUnit (2 : ZMod (n + 1)) := (ZMod.isUnit_iff_coprime 2 (n + 1)).mpr hcop2
    have hu3 : IsUnit (3 : ZMod (n + 1)) := (ZMod.isUnit_iff_coprime 3 (n + 1)).mpr hcop3
    let toZ : Fin (n + 1) ≃ ZMod (n + 1) := Equiv.refl (Fin (n + 1))
    have hcast : ∀ i : Fin (n + 1), ((i.val : ℕ) : ZMod (n + 1)) = toZ i :=
      fun i ↦ ZMod.natCast_zmod_val (toZ i)
    let x : Fin (n + 1) × Fin (n + 1) → Bool :=
      fun c ↦ decide (toZ c.2 = 2 * toZ c.1)
    refine ⟨x, ?_, ?_, ?_⟩
    · intro i
      rw [countTrue_eq_card_filter]
      let j0 : Fin (n + 1) := toZ.symm (2 * toZ i)
      have hset : (rowCells (n + 1) (n + 1) i).filter (fun c ↦ x c = true) = {(i, j0)} := by
        ext c
        simp only [Finset.mem_filter, mem_rowCells, Finset.mem_singleton, x, decide_eq_true_eq]
        constructor
        · rintro ⟨hr, hj⟩
          apply Prod.ext hr
          rw [hr] at hj
          exact toZ.injective (by simp [j0, hj])
        · rintro rfl
          exact ⟨rfl, by simp [j0]⟩
      rw [hset, Finset.card_singleton]
    · intro j
      rw [countTrue_eq_card_filter]
      rcases hu2 with ⟨u2, hu2eq⟩
      let i0 : Fin (n + 1) := toZ.symm ((↑u2⁻¹ : ZMod (n + 1)) * toZ j)
      have hset : (colCells (n + 1) (n + 1) j).filter (fun c ↦ x c = true) = {(i0, j)} := by
        ext c
        simp only [Finset.mem_filter, mem_colCells, Finset.mem_singleton, x, decide_eq_true_eq]
        constructor
        · rintro ⟨hc, hj⟩
          apply Prod.ext _ hc
          rw [hc] at hj
          apply toZ.injective
          simp only [i0, Equiv.apply_symm_apply]
          have hmul : (u2 : ZMod (n + 1)) * toZ c.1 = toZ j := by
            rw [hu2eq]; exact hj.symm
          calc toZ c.1
              = (↑u2⁻¹ : ZMod (n + 1)) * ((u2 : ZMod (n + 1)) * toZ c.1) := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = (↑u2⁻¹ : ZMod (n + 1)) * toZ j := by rw [hmul]
        · rintro rfl
          refine ⟨rfl, ?_⟩
          simp only [i0, Equiv.apply_symm_apply, ← hu2eq]
          rw [← mul_assoc, Units.mul_inv, one_mul]
      rw [hset, Finset.card_singleton]
    · intro c₁ c₂ ⟨hne, hdiag⟩ hx1
      by_contra hx2
      have hx2' : x c₂ = true := by cases h' : x c₂ <;> simp_all
      simp only [x, decide_eq_true_eq] at hx1 hx2'
      simp only [hcast] at hdiag
      have hi : toZ c₁.1 = toZ c₂.1 := by
        rcases hdiag with hsub | hadd
        · rw [hx1, hx2'] at hsub
          have : -(toZ c₁.1) = -(toZ c₂.1) := by
            calc -(toZ c₁.1) = toZ c₁.1 - 2 * toZ c₁.1 := by ring
              _ = toZ c₂.1 - 2 * toZ c₂.1 := hsub
              _ = -(toZ c₂.1) := by ring
          exact neg_injective this
        · rw [hx1, hx2'] at hadd
          have h3 : (3 : ZMod (n + 1)) * toZ c₁.1 = (3 : ZMod (n + 1)) * toZ c₂.1 := by
            calc (3 : ZMod (n + 1)) * toZ c₁.1 = toZ c₁.1 + 2 * toZ c₁.1 := by ring
              _ = toZ c₂.1 + 2 * toZ c₂.1 := hadd
              _ = (3 : ZMod (n + 1)) * toZ c₂.1 := by ring
          rcases hu3 with ⟨u3, hu3eq⟩
          rw [← hu3eq] at h3
          calc toZ c₁.1
              = (↑u3⁻¹ : ZMod (n + 1)) * ((u3 : ZMod (n + 1)) * toZ c₁.1) := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = (↑u3⁻¹ : ZMod (n + 1)) * ((u3 : ZMod (n + 1)) * toZ c₂.1) := by rw [h3]
            _ = toZ c₂.1 := by rw [← mul_assoc, Units.inv_mul, one_mul]
      have hc : toZ c₁.2 = toZ c₂.2 := by rw [hx1, hx2', hi]
      exact hne (Prod.ext (toZ.injective hi) (toZ.injective hc))

/-- Paper-stated corollary (`main.tex:273`): for `N ≥ 2`, a toroidal `N`-Queens board has a
solution iff the minimum prime factor of `N` is at least `5`. -/
theorem exists_isToroidalNQueens_minFac_iff {N : ℕ} (hN : 2 ≤ N) :
    (∃ x : Fin N × Fin N → Bool, IsToroidalNQueens x) ↔ 5 ≤ N.minFac := by
  rw [exists_isToroidalNQueens_iff (by omega)]
  have hne1 : N ≠ 1 := by omega
  have hprime : N.minFac.Prime := Nat.minFac_prime hne1
  constructor
  · intro hcop
    have hnot2 : N.minFac ≠ 2 := by
      intro h2
      have hdvd : 2 ∣ N := h2 ▸ Nat.minFac_dvd N
      have h26 : 2 ∣ 6 := by norm_num
      have hgcd : 2 ∣ Nat.gcd N 6 := Nat.dvd_gcd hdvd h26
      rw [hcop.gcd_eq_one] at hgcd
      omega
    have hnot3 : N.minFac ≠ 3 := by
      intro h3
      have hdvd : 3 ∣ N := h3 ▸ Nat.minFac_dvd N
      have h36 : 3 ∣ 6 := by norm_num
      have hgcd : 3 ∣ Nat.gcd N 6 := Nat.dvd_gcd hdvd h36
      rw [hcop.gcd_eq_one] at hgcd
      omega
    have hge2 : 2 ≤ N.minFac := hprime.two_le
    have hne4 : N.minFac ≠ 4 := fun h4 ↦ by
      rw [h4] at hprime
      exact absurd hprime (by decide)
    omega
  · intro hge5
    have hnot2 : ¬(2 ∣ N) := fun h2 ↦ by
      have hle := Nat.minFac_le_of_dvd (by norm_num : 2 ≤ 2) h2
      omega
    have hnot3 : ¬(3 ∣ N) := fun h3 ↦ by
      have hle := Nat.minFac_le_of_dvd (by norm_num : 2 ≤ 3) h3
      omega
    have hcop2 : Nat.Coprime N 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot2).symm
    have hcop3 : Nat.Coprime N 3 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hnot3).symm
    exact hcop2.mul_right hcop3

/-- Non-vacuity witness for toroidal 5-Queens (`π(i) = 2i mod 5`). -/
theorem toroidal5Queens_witness :
    ∃ x : Fin 5 × Fin 5 → Bool,
      IsToroidalNQueens x ∧ (toroidalNQueensQubo 5).eval x = 0 := by
  rcases (exists_isToroidalNQueens_iff (N := 5) (by omega)).mpr (by decide) with ⟨x, hx⟩
  exact ⟨x, hx, (toroidalNQueensQubo_eq_zero_iff 5 x).mpr hx⟩

/-- Cylindrical diagonal attack (`main.tex:273`): horizontal wraparound modulo `N`, non-wrapping
vertically (cells `(i₁, j₁)` and `(i₂, j₂)` attack iff `i₁ ≠ i₂` and
`j₂ ≡ j₁ ± (i₂ - i₁) (mod N)`). -/
@[expose]
def cylindricalDiagAttack {N : ℕ} (c₁ c₂ : Fin N × Fin N) : Prop :=
  c₁.1 ≠ c₂.1 ∧
    (((c₁.2 : ZMod N) + ((c₂.1.val : ZMod N) - (c₁.1.val : ZMod N)) = (c₂.2 : ZMod N)) ∨
     ((c₁.2 : ZMod N) - ((c₂.1.val : ZMod N) - (c₁.1.val : ZMod N)) = (c₂.2 : ZMod N)))

instance {N : ℕ} (c₁ c₂ : Fin N × Fin N) : Decidable (cylindricalDiagAttack c₁ c₂) :=
  inferInstanceAs (Decidable (c₁.1 ≠ c₂.1 ∧
    (((c₁.2 : ZMod N) + ((c₂.1.val : ZMod N) - (c₁.1.val : ZMod N)) = (c₂.2 : ZMod N)) ∨
     ((c₁.2 : ZMod N) - ((c₂.1.val : ZMod N) - (c₁.1.val : ZMod N)) = (c₂.2 : ZMod N)))))

/-- Cylindrical `N`-Queens solution predicate (Sec. 2.3.5). -/
def IsCylindricalNQueens {N : ℕ} (x : Fin N × Fin N → Bool) : Prop :=
  (∀ i : Fin N, countTrue (rowCells N N i) x = 1) ∧
  (∀ j : Fin N, countTrue (colCells N N j) x = 1) ∧
  (∀ c₁ c₂ : Fin N × Fin N, cylindricalDiagAttack c₁ c₂ → x c₁ = true → x c₂ = false)

/-- Lower-row cylindrical diagonal attack set `D'_{i,j}`. -/
def cylindricalDiagLower (N : ℕ) (c : Fin N × Fin N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun d ↦ c.1.val < d.1.val ∧ cylindricalDiagAttack c d

/-- QUBO for cylindrical `N`-Queens (Sec. 2.3.5). -/
def cylindricalNQueensQubo (N : ℕ) : QuboForm (Fin N × Fin N) :=
  rowCountQubo N N (fun _ ↦ 1) +
  colCountQubo N N (fun _ ↦ 1) +
  attackQubo (cylindricalDiagLower N)

/-- Exact zero-energy characterization of `cylindricalNQueensQubo`. -/
theorem cylindricalNQueensQubo_eq_zero_iff (N : ℕ) (x : Fin N × Fin N → Bool) :
    (cylindricalNQueensQubo N).eval x = 0 ↔ IsCylindricalNQueens x := by
  simp only [cylindricalNQueensQubo, QuboForm.eval_add]
  have hr := rowCountQubo_nonneg N N (fun _ ↦ 1) x
  have hc := colCountQubo_nonneg N N (fun _ ↦ 1) x
  have hd := attackQubo_nonneg (cylindricalDiagLower N) x
  have hsum0 :
      (rowCountQubo N N (fun _ ↦ 1)).eval x + (colCountQubo N N (fun _ ↦ 1)).eval x +
        (attackQubo (cylindricalDiagLower N)).eval x = 0 ↔
      (rowCountQubo N N (fun _ ↦ 1)).eval x = 0 ∧
      (colCountQubo N N (fun _ ↦ 1)).eval x = 0 ∧
      (attackQubo (cylindricalDiagLower N)).eval x = 0 := by
    constructor
    · intro h; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; linarith
  rw [hsum0, rowCountQubo_eq_zero_iff, colCountQubo_eq_zero_iff, attackQubo_eq_zero_iff]
  unfold IsCylindricalNQueens
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h c₁ c₂ hatt hx1
    have hrne : c₁.1.val ≠ c₂.1.val := fun heq ↦ hatt.1 (Fin.ext heq)
    rcases lt_or_gt_of_ne hrne with hlt | hgt
    · exact h c₁ c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hatt⟩) hx1
    · by_contra hx2
      have hx2' : x c₂ = true := by cases h' : x c₂ <;> simp_all
      have hsymm : cylindricalDiagAttack c₂ c₁ := by
        refine ⟨hatt.1.symm, ?_⟩
        rcases hatt.2 with hplus | hminus
        · left
          calc (c₂.2 : ZMod N) + ((c₁.1.val : ZMod N) - (c₂.1.val : ZMod N))
              = ((c₁.2 : ZMod N) + ((c₂.1.val : ZMod N) - (c₁.1.val : ZMod N))) +
                  ((c₁.1.val : ZMod N) - (c₂.1.val : ZMod N)) := by rw [hplus]
            _ = (c₁.2 : ZMod N) := by ring
        · right
          calc (c₂.2 : ZMod N) - ((c₁.1.val : ZMod N) - (c₂.1.val : ZMod N))
              = ((c₁.2 : ZMod N) - ((c₂.1.val : ZMod N) - (c₁.1.val : ZMod N))) -
                  ((c₁.1.val : ZMod N) - (c₂.1.val : ZMod N)) := by rw [hminus]
            _ = (c₁.2 : ZMod N) := by ring
      have h1f := h c₂ c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hsymm⟩) hx2'
      rw [hx1] at h1f
      exact Bool.noConfusion h1f
  · intro h c₁ c₂ hmem hx1
    exact h c₁ c₂ (Finset.mem_filter.mp hmem).2.2 hx1

end

end Papers.arxiv_2410_06429

end
