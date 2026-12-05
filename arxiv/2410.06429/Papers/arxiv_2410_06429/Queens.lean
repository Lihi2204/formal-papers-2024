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

public import Papers.arxiv_2410_06429.Qubo
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N-Queens, LinkedIn Queens (LQueens), and Region-Constrained N-Queens

This module formalizes Sections 2.1, 2.2, 2.4.1, and 2.4.2 of `arXiv:2410.06429`:

* **Standard `N`-Queens** (`IsNQueens`, `nQueensQubo`): row, column, and diagonal attack
  constraints; implicit total count `∑ x = N`; exact zero-energy QUBO equivalence; diagonal-line
  characterization; 4-Queens witness; and counterexample showing that the literal per-cell union
  inequality `∑_{(k,l) ∈ D_{i,j}} x_{kl} ≤ 1` (`main.tex:73`) fails on empty cells of valid
  solutions.
* **LinkedIn Queens (`LQueens`) with initial conditions** (`IsLQueens`, `lQueensReducedQubo`):
  exact variable-eliminated QUBO over free cells `A_C` and `N - |A_I| - 1` active regions `A_R`,
  exact zero-energy equivalence under valid initial queens with diagonal-exclusion and active
  row/column/region non-emptiness, concrete 4×4 witness, and counterexamples documenting each
  clarified side condition (`main.tex:81, 92–95, 144`).
* **`N`-Queens with regions and soft regions** (Sec. 2.4.1–2.4.2): exact zero-energy equivalence
  for hard regions, both soft-region QUBO formulations (`Q₁` with `1/2` penalty and `Q₂` with
  pairwise products), and the exact pointwise identity `Q₁(x) = Q₂(x) + N_R / 4`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_06429

noncomputable section

/-! ### Diagonal Attack Relations -/

/-- Two distinct cells on an `N × M` board lie on a common diagonal iff `|i₁ - i₂| = |j₁ - j₂|`. -/
@[expose]
def diagAttack {N M : ℕ} (c₁ c₂ : Fin N × Fin M) : Prop :=
  c₁ ≠ c₂ ∧ Int.natAbs ((c₁.1 : ℤ) - (c₂.1 : ℤ)) = Int.natAbs ((c₁.2 : ℤ) - (c₂.2 : ℤ))

instance {N M : ℕ} (c₁ c₂ : Fin N × Fin M) : Decidable (diagAttack c₁ c₂) :=
  inferInstanceAs (Decidable (c₁ ≠ c₂ ∧
    Int.natAbs ((c₁.1 : ℤ) - (c₂.1 : ℤ)) = Int.natAbs ((c₁.2 : ℤ) - (c₂.2 : ℤ))))

/-- Two cells on an `N × M` board are diagonally adjacent iff `|i₁ - i₂| = 1` and `|j₁ - j₂| = 1`.
-/
@[expose]
def adjDiagAttack {N M : ℕ} (c₁ c₂ : Fin N × Fin M) : Prop :=
  Int.natAbs ((c₁.1 : ℤ) - (c₂.1 : ℤ)) = 1 ∧ Int.natAbs ((c₁.2 : ℤ) - (c₂.2 : ℤ)) = 1

instance {N M : ℕ} (c₁ c₂ : Fin N × Fin M) : Decidable (adjDiagAttack c₁ c₂) :=
  inferInstanceAs (Decidable (Int.natAbs ((c₁.1 : ℤ) - (c₂.1 : ℤ)) = 1 ∧
    Int.natAbs ((c₁.2 : ℤ) - (c₂.2 : ℤ)) = 1))

/-- Diagonal attack is symmetric. -/
theorem diagAttack_symm {N M : ℕ} {c₁ c₂ : Fin N × Fin M} (h : diagAttack c₁ c₂) :
    diagAttack c₂ c₁ := by
  refine ⟨h.1.symm, ?_⟩
  have h1 : Int.natAbs ((c₂.1 : ℤ) - c₁.1) = Int.natAbs ((c₁.1 : ℤ) - c₂.1) := by
    rw [← Int.natAbs_neg]; ring_nf
  have h2 : Int.natAbs ((c₂.2 : ℤ) - c₁.2) = Int.natAbs ((c₁.2 : ℤ) - c₂.2) := by
    rw [← Int.natAbs_neg]; ring_nf
  rw [h1, h2, h.2]

/-- Adjacent diagonal attack is symmetric. -/
theorem adjDiagAttack_symm {N M : ℕ} {c₁ c₂ : Fin N × Fin M} (h : adjDiagAttack c₁ c₂) :
    adjDiagAttack c₂ c₁ := by
  have h1 : Int.natAbs ((c₂.1 : ℤ) - c₁.1) = Int.natAbs ((c₁.1 : ℤ) - c₂.1) := by
    rw [← Int.natAbs_neg]; ring_nf
  have h2 : Int.natAbs ((c₂.2 : ℤ) - c₁.2) = Int.natAbs ((c₁.2 : ℤ) - c₂.2) := by
    rw [← Int.natAbs_neg]; ring_nf
  exact ⟨by rw [h1, h.1], by rw [h2, h.2]⟩

/-- Adjacent diagonal attack implies full diagonal attack. -/
theorem adjDiagAttack_imp_diagAttack {N M : ℕ} {c₁ c₂ : Fin N × Fin M}
    (h : adjDiagAttack c₁ c₂) : diagAttack c₁ c₂ := by
  refine ⟨?_, by rw [h.1, h.2]⟩
  intro heq
  subst heq
  have h1 := h.1
  simp at h1

/-- Two cells on the same diagonal in different rows must have `c₁.1 ≠ c₂.1`. -/
theorem diagAttack_row_ne {N M : ℕ} {c₁ c₂ : Fin N × Fin M} (h : diagAttack c₁ c₂) :
    c₁.1 ≠ c₂.1 := by
  intro hr
  apply h.1
  have h0 : Int.natAbs ((c₁.1 : ℤ) - (c₂.1 : ℤ)) = 0 := by simp [hr]
  have h2 := h.2
  rw [h0] at h2
  have hc : (c₁.2 : ℤ) = (c₂.2 : ℤ) := by
    have := Int.natAbs_eq_zero.mp h2.symm
    omega
  exact Prod.ext hr (Fin.ext (Int.ofNat.inj hc))

/-- Set `D'_{i,j}` of diagonal cells strictly below `(i, j)` (Sec. 2.2, Eq. (3)).
For the last row `i = N - 1`, `diagLower` is empty. -/
def diagLower (N : ℕ) (c : Fin N × Fin N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun d ↦ c.1.val < d.1.val ∧ diagAttack c d

/-- Set `D_{i,j}` of all cells on either diagonal through `(i, j)`, including `(i, j)` itself
(`main.tex:74`). -/
def diagUnion (N : ℕ) (c : Fin N × Fin N) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun d ↦ d = c ∨ diagAttack c d

/-- Membership characterization for `diagUnion`. -/
@[simp]
theorem mem_diagUnion {N : ℕ} {c d : Fin N × Fin N} :
    d ∈ diagUnion N c ↔ d = c ∨ diagAttack c d := by
  simp [diagUnion]

/-! ### Standard `N`-Queens Problem and QUBO (Sec. 2.1–2.2) -/

/-- A binary `N × N` board is a valid `N`-Queens solution iff every row has 1 queen,
every column has 1 queen, and no two queens lie on the same diagonal (Sec. 2.1). -/
def IsNQueens {N : ℕ} (x : Fin N × Fin N → Bool) : Prop :=
  (∀ i : Fin N, countTrue (rowCells N N i) x = 1) ∧
  (∀ j : Fin N, countTrue (colCells N N j) x = 1) ∧
  (∀ c₁ c₂ : Fin N × Fin N, diagAttack c₁ c₂ → x c₁ = true → x c₂ = false)

/-- Implicit total-queen condition (`main.tex:77`): every `N`-Queens solution has `N` queens. -/
theorem isNQueens_totalTrue {N : ℕ} {x : Fin N × Fin N → Bool} (hx : IsNQueens x) :
    totalTrue x = N := by
  rw [← sum_countTrue_rowCells]
  simp [hx.1]

/-- Every `N`-Queens solution avoids diagonal attacks between any two occupied cells. -/
theorem isNQueens_no_diagAttack {N : ℕ} {x : Fin N × Fin N → Bool} (hx : IsNQueens x)
    {c₁ c₂ : Fin N × Fin N} (hatt : diagAttack c₁ c₂) (h1 : x c₁ = true) :
    x c₂ = false :=
  hx.2.2 c₁ c₂ hatt h1

/-- Total QUBO for standard `N`-Queens: `Q = Q_r + Q_c + Q_d` (Sec. 2.2, Eq. (1)–(4)). -/
def nQueensQubo (N : ℕ) : QuboForm (Fin N × Fin N) :=
  rowCountQubo N N (fun _ ↦ 1) +
  colCountQubo N N (fun _ ↦ 1) +
  attackQubo (diagLower N)

/-- The `N`-Queens QUBO is always nonnegative. -/
theorem nQueensQubo_nonneg (N : ℕ) (x : Fin N × Fin N → Bool) :
    0 ≤ (nQueensQubo N).eval x := by
  simp only [nQueensQubo, QuboForm.eval_add]
  have hr := rowCountQubo_nonneg N N (fun _ ↦ 1) x
  have hc := colCountQubo_nonneg N N (fun _ ↦ 1) x
  have hd := attackQubo_nonneg (diagLower N) x
  linarith

/-- Exact zero-energy characterization of the `N`-Queens QUBO (`main.tex:135`):
`Q(x) = 0` iff `x` is a valid `N`-Queens solution (and `Q(x) > 0` otherwise). -/
theorem nQueensQubo_eq_zero_iff (N : ℕ) (x : Fin N × Fin N → Bool) :
    (nQueensQubo N).eval x = 0 ↔ IsNQueens x := by
  simp only [nQueensQubo, QuboForm.eval_add]
  have hr := rowCountQubo_nonneg N N (fun _ ↦ 1) x
  have hc := colCountQubo_nonneg N N (fun _ ↦ 1) x
  have hd := attackQubo_nonneg (diagLower N) x
  have hsum0 :
      (rowCountQubo N N (fun _ ↦ 1)).eval x + (colCountQubo N N (fun _ ↦ 1)).eval x +
        (attackQubo (diagLower N)).eval x = 0 ↔
      (rowCountQubo N N (fun _ ↦ 1)).eval x = 0 ∧
      (colCountQubo N N (fun _ ↦ 1)).eval x = 0 ∧
      (attackQubo (diagLower N)).eval x = 0 := by
    constructor
    · intro h; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; linarith
  rw [hsum0, rowCountQubo_eq_zero_iff, colCountQubo_eq_zero_iff, attackQubo_eq_zero_iff]
  unfold IsNQueens
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h c₁ c₂ hatt h1
    have hrne : c₁.1.val ≠ c₂.1.val := fun heq ↦ diagAttack_row_ne hatt (Fin.ext heq)
    rcases lt_or_gt_of_ne hrne with hlt | hgt
    · exact h c₁ c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hatt⟩) h1
    · by_contra h2
      have h2' : x c₂ = true := by cases h' : x c₂ <;> simp_all
      have h1f := h c₂ c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, diagAttack_symm hatt⟩) h2'
      rw [h1] at h1f
      exact Bool.noConfusion h1f
  · intro h c₁ c₂ hmem h1
    exact h c₁ c₂ (Finset.mem_filter.mp hmem).2.2 h1

/-- Every invalid board has strictly positive `N`-Queens QUBO energy (`main.tex:135`). -/
theorem nQueensQubo_pos_of_not_isNQueens {N : ℕ} {x : Fin N × Fin N → Bool} (hx : ¬IsNQueens x) :
    0 < (nQueensQubo N).eval x :=
  lt_of_le_of_ne (nQueensQubo_nonneg N x) fun h ↦ hx ((nQueensQubo_eq_zero_iff N x).mp h.symm)

/-- Main diagonal line `{(i, j) | i - j = d}` on an `N × N` board. -/
def mainDiagLine (N : ℕ) (d : ℤ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun c ↦ (c.1 : ℤ) - (c.2 : ℤ) = d

/-- Anti-diagonal line `{(i, j) | i + j = s}` on an `N × N` board. -/
def antiDiagLine (N : ℕ) (s : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun c ↦ c.1.val + c.2.val = s

/-- Exact diagonal-line characterization (repairing the literal per-cell union phrasing of
`main.tex:73` and `main.tex:260`): no two queens share a diagonal iff every main diagonal line
and every anti-diagonal line contains at most one queen. -/
theorem no_diagAttack_iff_diagLines {N : ℕ} (x : Fin N × Fin N → Bool) :
    (∀ c₁ c₂ : Fin N × Fin N, diagAttack c₁ c₂ → x c₁ = true → x c₂ = false) ↔
      (∀ d : ℤ, countTrue (mainDiagLine N d) x ≤ 1) ∧
      (∀ s : ℕ, countTrue (antiDiagLine N s) x ≤ 1) := by
  simp only [countTrue_le_one_iff]
  constructor
  · intro h
    refine ⟨fun d c₁ hc₁ c₂ hc₂ hx1 hx2 ↦ ?_, fun s c₁ hc₁ c₂ hc₂ hx1 hx2 ↦ ?_⟩
    · by_contra hne
      have hd₁ : (c₁.1 : ℤ) - c₁.2 = d := (Finset.mem_filter.mp hc₁).2
      have hd₂ : (c₂.1 : ℤ) - c₂.2 = d := (Finset.mem_filter.mp hc₂).2
      have heq : (c₁.1 : ℤ) - c₂.1 = (c₁.2 : ℤ) - c₂.2 := by linarith
      have hatt : diagAttack c₁ c₂ := ⟨hne, by rw [heq]⟩
      have hfalse := h c₁ c₂ hatt hx1
      rw [hx2] at hfalse
      exact Bool.noConfusion hfalse
    · by_contra hne
      have hs₁ : c₁.1.val + c₁.2.val = s := (Finset.mem_filter.mp hc₁).2
      have hs₂ : c₂.1.val + c₂.2.val = s := (Finset.mem_filter.mp hc₂).2
      have heq : (c₁.1 : ℤ) - c₂.1 = -((c₁.2 : ℤ) - c₂.2) := by omega
      have hatt : diagAttack c₁ c₂ := ⟨hne, by rw [heq, Int.natAbs_neg]⟩
      have hfalse := h c₁ c₂ hatt hx1
      rw [hx2] at hfalse
      exact Bool.noConfusion hfalse
  · rintro ⟨hm, ha⟩ c₁ c₂ ⟨hne, habs⟩ hx1
    by_contra hx2
    have hx2' : x c₂ = true := by cases h' : x c₂ <;> simp_all
    rcases Int.natAbs_eq_natAbs_iff.mp habs with heq | hneg
    · have hd : (c₁.1 : ℤ) - c₁.2 = (c₂.1 : ℤ) - c₂.2 := by linarith
      exact hne (hm ((c₁.1 : ℤ) - c₁.2)
        c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd.symm⟩) hx1 hx2')
    · have hs : c₁.1.val + c₁.2.val = c₂.1.val + c₂.2.val := by omega
      exact hne (ha (c₁.1.val + c₁.2.val)
        c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm⟩) hx1 hx2')

/-- Standard 4-Queens solution `{(0,1), (1,3), (2,0), (3,2)}`. -/
def nQueens4Sol (c : Fin 4 × Fin 4) : Bool :=
  (c.1.val == 0 && c.2.val == 1) ||
  (c.1.val == 1 && c.2.val == 3) ||
  (c.1.val == 2 && c.2.val == 0) ||
  (c.1.val == 3 && c.2.val == 2)

/-- Non-vacuity witness: `nQueens4Sol` is a valid 4-Queens solution (and has zero QUBO energy). -/
theorem nQueens4Sol_isNQueens : IsNQueens nQueens4Sol := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- Formalization note counterexample (`main.tex:73`, `main.tex:260`): on the valid 4-Queens
solution `nQueens4Sol`, the empty cell `(0, 2)` has two queens in its two-diagonal union
`D_{0,2}` (`(1, 3)` on its main diagonal and `(2, 0)` on its anti-diagonal), so
`∑_{(k,l) ∈ D_{0,2}} x_{kl} = 2 > 1`. -/
theorem literal_perCell_diagUnion_counterexample :
    IsNQueens nQueens4Sol ∧ (nQueensQubo 4).eval nQueens4Sol = 0 ∧
      1 < countTrue (diagUnion 4 (0, 2)) nQueens4Sol := by
  refine ⟨nQueens4Sol_isNQueens,
    (nQueensQubo_eq_zero_iff 4 nQueens4Sol).mpr nQueens4Sol_isNQueens, ?_⟩
  decide

/-! ### LinkedIn Queens (`LQueens`) with Initial Conditions (Sec. 2.1–2.2) -/

/-- Cells belonging to region `k` under a region partition `region : Fin N × Fin N → Fin N`. -/
def regionCells {N : ℕ} (region : Fin N × Fin N → Fin N) (k : Fin N) :
    Finset (Fin N × Fin N) :=
  Finset.univ.filter fun c ↦ region c = k

/-- A binary `N × N` board is a valid LinkedIn Queens (`LQueens`) solution with region coloring
`region` and pre-placed initial queens `A_I` iff every row, column, and region contains 1 queen,
no two queens are diagonally adjacent, and all cells in `A_I` contain queens (Sec. 2.1). -/
def IsLQueens {N : ℕ} (region : Fin N × Fin N → Fin N) (A_I : Finset (Fin N × Fin N))
    (x : Fin N × Fin N → Bool) : Prop :=
  (∀ i : Fin N, countTrue (rowCells N N i) x = 1) ∧
  (∀ j : Fin N, countTrue (colCells N N j) x = 1) ∧
  (∀ c₁ c₂ : Fin N × Fin N, adjDiagAttack c₁ c₂ → x c₁ = true → x c₂ = false) ∧
  (∀ k : Fin N, countTrue (regionCells region k) x = 1) ∧
  (∀ c ∈ A_I, x c = true)

/-- Valid initial queen placement for `LQueens`: no two initial queens share a row, column,
region, or adjacent diagonal. -/
def IsValidLQueensInit {N : ℕ} (region : Fin N × Fin N → Fin N)
    (A_I : Finset (Fin N × Fin N)) : Prop :=
  ∀ c₁ ∈ A_I, ∀ c₂ ∈ A_I, c₁ ≠ c₂ →
    c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 ∧ region c₁ ≠ region c₂ ∧ ¬adjDiagAttack c₁ c₂

instance {N : ℕ} (region : Fin N × Fin N → Fin N) (A_I : Finset (Fin N × Fin N)) :
    Decidable (IsValidLQueensInit region A_I) :=
  inferInstanceAs (Decidable (∀ c₁ ∈ A_I, ∀ c₂ ∈ A_I, c₁ ≠ c₂ →
    c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 ∧ region c₁ ≠ region c₂ ∧ ¬adjDiagAttack c₁ c₂))

/-- Free (unfixed) cells `A_C` for `LQueens` (`main.tex:142`): cells not in any row, column,
region, or adjacent diagonal of an initial queen in `A_I`. -/
def lQueensFreeCells {N : ℕ} (region : Fin N × Fin N → Fin N)
    (A_I : Finset (Fin N × Fin N)) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun c ↦
    ∀ a ∈ A_I, c.1 ≠ a.1 ∧ c.2 ≠ a.2 ∧ region c ≠ region a ∧ ¬adjDiagAttack c a

/-- Active rows `A_r`: rows containing at least one cell in `A_C` (`main.tex:149`). -/
def lQueensActiveRows {N : ℕ} (region : Fin N × Fin N → Fin N)
    (A_I : Finset (Fin N × Fin N)) : Finset (Fin N) :=
  (lQueensFreeCells region A_I).image Prod.fst

/-- Active columns `A_c`: columns containing at least one cell in `A_C` (`main.tex:150`). -/
def lQueensActiveCols {N : ℕ} (region : Fin N × Fin N → Fin N)
    (A_I : Finset (Fin N × Fin N)) : Finset (Fin N) :=
  (lQueensFreeCells region A_I).image Prod.snd

/-- Active regions: regions containing at least one cell in `A_C` (`main.tex:144`). -/
def lQueensActiveRegions {N : ℕ} (region : Fin N × Fin N → Fin N)
    (A_I : Finset (Fin N × Fin N)) : Finset (Fin N) :=
  (lQueensFreeCells region A_I).image region

/-- Adjacent lower diagonal cells `D'_{i,j}` restricted to free cells `A_C` (`main.tex:166`). -/
def lQueensLowerDiag {N : ℕ} (region : Fin N × Fin N → Fin N)
    (A_I : Finset (Fin N × Fin N)) (c : Fin N × Fin N) : Finset (Fin N × Fin N) :=
  if c ∈ lQueensFreeCells region A_I then
    (lQueensFreeCells region A_I).filter fun d ↦ c.1.val < d.1.val ∧ adjDiagAttack c d
  else ∅

/-- Reduced `LQueens` QUBO `Q = Q_r + Q_c + Q_d + Q_g` (`main.tex:181–186`), summing only over
free cells `A_C` and omitting one chosen active region `k₀` from `A_R`. -/
def lQueensReducedQubo {N : ℕ} (region : Fin N × Fin N → Fin N)
    (A_I : Finset (Fin N × Fin N)) (k₀ : Fin N) : QuboForm (Fin N × Fin N) :=
  (∑ i ∈ lQueensActiveRows region A_I,
    regionTargetQubo ((lQueensFreeCells region A_I).filter fun c ↦ c.1 = i) 1) +
  (∑ j ∈ lQueensActiveCols region A_I,
    regionTargetQubo ((lQueensFreeCells region A_I).filter fun c ↦ c.2 = j) 1) +
  attackQubo (lQueensLowerDiag region A_I) +
  (∑ k ∈ (lQueensActiveRegions region A_I).erase k₀,
    regionTargetQubo ((lQueensFreeCells region A_I).filter fun c ↦ region c = k) 1)

/-- An assignment `x` respects the `LQueens` initial fixing iff `x` is `true` on `A_I` and `false`
on every cell outside `A_I ∪ A_C` (i.e., cells fixed to `0` by initial queens). -/
def RespectsLQueensInit {N : ℕ} (region : Fin N × Fin N → Fin N)
    (A_I : Finset (Fin N × Fin N)) (x : Fin N × Fin N → Bool) : Prop :=
  (∀ c ∈ A_I, x c = true) ∧
  (∀ c, c ∉ A_I → c ∉ lQueensFreeCells region A_I → x c = false)

instance {N : ℕ} (region : Fin N × Fin N → Fin N) (A_I : Finset (Fin N × Fin N))
    (x : Fin N × Fin N → Bool) : Decidable (RespectsLQueensInit region A_I x) :=
  inferInstanceAs (Decidable ((∀ c ∈ A_I, x c = true) ∧
    (∀ c, c ∉ A_I → c ∉ lQueensFreeCells region A_I → x c = false)))

/-- Every valid `LQueens` solution automatically respects the initial fixing (cells in rows,
columns, regions, or adjacent diagonals of `A_I` other than `A_I` itself must be `false`). -/
theorem isLQueens_respectsInit {N : ℕ} {region : Fin N × Fin N → Fin N}
    {A_I : Finset (Fin N × Fin N)} {x : Fin N × Fin N → Bool}
    (hx : IsLQueens region A_I x) : RespectsLQueensInit region A_I x := by
  refine ⟨hx.2.2.2.2, fun c hcI hcFree ↦ ?_⟩
  simp only [lQueensFreeCells, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hcFree
  rcases hcFree with ⟨a, haI, hbad⟩
  have hxa : x a = true := hx.2.2.2.2 a haI
  have hne : c ≠ a := fun heq ↦ hcI (heq ▸ haI)
  by_contra hxc
  have hxc' : x c = true := by cases h' : x c <;> simp_all
  have hcard1 : ∀ S : Finset (Fin N × Fin N), countTrue S x = 1 → c ∈ S → a ∈ S → c = a := by
    intro S hS hcS haS
    exact (countTrue_le_one_iff S x).mp (by omega) c hcS a haS hxc' hxa
  by_cases hr : c.1 = a.1
  · exact hne (hcard1 (rowCells N N a.1) (hx.1 a.1) (mem_rowCells.mpr hr) (mem_rowCells.mpr rfl))
  · by_cases hc' : c.2 = a.2
    · exact hne (hcard1 (colCells N N a.2) (hx.2.1 a.2)
        (mem_colCells.mpr hc') (mem_colCells.mpr rfl))
    · by_cases hreg : region c = region a
      · exact hne (hcard1 (regionCells region (region a)) (hx.2.2.2.1 (region a))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreg⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
      · have hadj : adjDiagAttack c a := by
          by_contra hna
          exact hbad ⟨hr, hc', hreg, hna⟩
        have hfalse := hx.2.2.1 a c (adjDiagAttack_symm hadj) hxa
        rw [hxc'] at hfalse
        exact Bool.noConfusion hfalse

/-- Exact zero-energy equivalence for the reduced `LQueens` QUBO (`main.tex:188`), including
the region-omission optimization (`A_R` omits one active region `k₀`):
assuming `A_I` is a valid initial placement and every uninitialized row, column, and region retains
at least one free cell in `A_C` (so `|A_r| = |A_c| = |activeRegions| = N - |A_I|`), an assignment
respecting the initial fixing has zero reduced QUBO energy iff it is a valid `LQueens` solution. -/
theorem lQueensReducedQubo_eq_zero_iff {N : ℕ}
    (region : Fin N × Fin N → Fin N) (A_I : Finset (Fin N × Fin N)) (k₀ : Fin N)
    (hvalid : IsValidLQueensInit region A_I)
    (hrows : ∀ i : Fin N, (∀ a ∈ A_I, a.1 ≠ i) → i ∈ lQueensActiveRows region A_I)
    (hcols : ∀ j : Fin N, (∀ a ∈ A_I, a.2 ≠ j) → j ∈ lQueensActiveCols region A_I)
    (hregs : ∀ k : Fin N, (∀ a ∈ A_I, region a ≠ k) → k ∈ lQueensActiveRegions region A_I)
    (hk₀ : k₀ ∈ lQueensActiveRegions region A_I)
    {x : Fin N × Fin N → Bool} (hinit : RespectsLQueensInit region A_I x) :
    (lQueensReducedQubo region A_I k₀).eval x = 0 ↔ IsLQueens region A_I x := by
  set A_C := lQueensFreeCells region A_I
  set A_r := lQueensActiveRows region A_I
  set A_c := lQueensActiveCols region A_I
  set A_reg := lQueensActiveRegions region A_I
  -- Disjointness of `A_I` and `A_C`.
  have hdisj : Disjoint A_I A_C := by
    rw [Finset.disjoint_left]
    intro a haI haC
    have h := (Finset.mem_filter.mp haC).2 a haI
    exact h.1 rfl
  -- Active rows/cols/regions are exact complements of initialized ones.
  have hAr_iff : ∀ i : Fin N, i ∈ A_r ↔ ∀ a ∈ A_I, a.1 ≠ i := by
    intro i
    constructor
    · intro hi a haI heq
      rcases Finset.mem_image.mp hi with ⟨c, hcC, hci⟩
      exact (Finset.mem_filter.mp hcC).2 a haI |>.1 (hci.trans heq.symm)
    · exact hrows i
  have hAc_iff : ∀ j : Fin N, j ∈ A_c ↔ ∀ a ∈ A_I, a.2 ≠ j := by
    intro j
    constructor
    · intro hj a haI heq
      rcases Finset.mem_image.mp hj with ⟨c, hcC, hcj⟩
      exact (Finset.mem_filter.mp hcC).2 a haI |>.2.1 (hcj.trans heq.symm)
    · exact hcols j
  have hAreg_iff : ∀ k : Fin N, k ∈ A_reg ↔ ∀ a ∈ A_I, region a ≠ k := by
    intro k
    constructor
    · intro hk a haI heq
      rcases Finset.mem_image.mp hk with ⟨c, hcC, hck⟩
      exact (Finset.mem_filter.mp hcC).2 a haI |>.2.2.1 (hck.trans heq.symm)
    · exact hregs k
  -- Cardinality equality `|A_r| = |A_reg|` (both equal `N - |A_I|`).
  have hcard_r_eq_reg : A_r.card = A_reg.card := by
    have hinj_r : Set.InjOn Prod.fst (A_I : Set (Fin N × Fin N)) := by
      intro a ha b hb hab
      by_contra hne
      exact (hvalid a ha b hb hne).1 hab
    have hinj_reg : Set.InjOn region (A_I : Set (Fin N × Fin N)) := by
      intro a ha b hb hab
      by_contra hne
      exact (hvalid a ha b hb hne).2.2.1 hab
    have hcompl_r : A_r = (A_I.image Prod.fst)ᶜ := by
      ext i
      simp only [Finset.mem_compl, Finset.mem_image, not_exists, not_and, hAr_iff]
    have hcompl_reg : A_reg = (A_I.image region)ᶜ := by
      ext k
      simp only [Finset.mem_compl, Finset.mem_image, not_exists, not_and, hAreg_iff]
    rw [hcompl_r, hcompl_reg, Finset.card_compl, Finset.card_compl,
      Finset.card_image_of_injOn hinj_r, Finset.card_image_of_injOn hinj_reg]
  -- Count relations between full board sets and `A_C`-restricted sets under `hinit`.
  have hcount_init : ∀ (P : Fin N × Fin N → Prop) [DecidablePred P],
      (∃ a ∈ A_I, P a) →
      (∀ a ∈ A_I, ∀ b ∈ A_I, P a → P b → a = b) →
      (∀ c ∈ A_C, ¬P c) →
      countTrue (Finset.univ.filter P) x = 1 := by
    intro P _ ⟨a, haI, hPa⟩ huniq hnoC
    rw [countTrue_eq_card_filter]
    have hset : (Finset.univ.filter P).filter (fun c ↦ x c = true) = {a} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hPc, hxc⟩
        by_cases hcI : c ∈ A_I
        · exact huniq c hcI a haI hPc hPa
        · by_cases hcC : c ∈ A_C
          · exact absurd hPc (hnoC c hcC)
          · have hf := hinit.2 c hcI hcC
            rw [hxc] at hf
            exact Bool.noConfusion hf
      · intro hca; rw [hca]; exact ⟨hPa, hinit.1 a haI⟩
    rw [hset, Finset.card_singleton]
  have hcount_free : ∀ (P : Fin N × Fin N → Prop) [DecidablePred P],
      (∀ a ∈ A_I, ¬P a) →
      countTrue (Finset.univ.filter P) x = countTrue (A_C.filter P) x := by
    intro P _ hnoI
    rw [countTrue_eq_card_filter, countTrue_eq_card_filter]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hPc, hxc⟩
      have hcI : c ∉ A_I := fun hcI ↦ hnoI c hcI hPc
      by_cases hcC : c ∈ A_C
      · exact ⟨⟨hcC, hPc⟩, hxc⟩
      · have hf := hinit.2 c hcI hcC
        rw [hxc] at hf
        exact Bool.noConfusion hf
    · rintro ⟨⟨_, hPc⟩, hxc⟩; exact ⟨hPc, hxc⟩
  -- Unpack QUBO = 0 into the four component zero conditions.
  simp only [lQueensReducedQubo, QuboForm.eval_add, QuboForm.eval_sum]
  have hnn1 : 0 ≤ ∑ i ∈ A_r, (regionTargetQubo (A_C.filter fun c ↦ c.1 = i) 1).eval x :=
    Finset.sum_nonneg fun i _ ↦ regionTargetQubo_nonneg _ _ _
  have hnn2 : 0 ≤ ∑ j ∈ A_c, (regionTargetQubo (A_C.filter fun c ↦ c.2 = j) 1).eval x :=
    Finset.sum_nonneg fun j _ ↦ regionTargetQubo_nonneg _ _ _
  have hnn3 : 0 ≤ (attackQubo (lQueensLowerDiag region A_I)).eval x :=
    attackQubo_nonneg _ _
  have hnn4 : 0 ≤ ∑ k ∈ A_reg.erase k₀,
      (regionTargetQubo (A_C.filter fun c ↦ region c = k) 1).eval x :=
    Finset.sum_nonneg fun k _ ↦ regionTargetQubo_nonneg _ _ _
  have hsum4 :
      (∑ i ∈ A_r, (regionTargetQubo (A_C.filter fun c ↦ c.1 = i) 1).eval x) +
      (∑ j ∈ A_c, (regionTargetQubo (A_C.filter fun c ↦ c.2 = j) 1).eval x) +
      (attackQubo (lQueensLowerDiag region A_I)).eval x +
      (∑ k ∈ A_reg.erase k₀, (regionTargetQubo (A_C.filter fun c ↦ region c = k) 1).eval x) = 0 ↔
      (∀ i ∈ A_r, countTrue (A_C.filter fun c ↦ c.1 = i) x = 1) ∧
      (∀ j ∈ A_c, countTrue (A_C.filter fun c ↦ c.2 = j) x = 1) ∧
      (∀ c₁, ∀ c₂ ∈ lQueensLowerDiag region A_I c₁, x c₁ = true → x c₂ = false) ∧
      (∀ k ∈ A_reg.erase k₀, countTrue (A_C.filter fun c ↦ region c = k) x = 1) := by
    have hsplit :
        (∑ i ∈ A_r, (regionTargetQubo (A_C.filter fun c ↦ c.1 = i) 1).eval x) +
        (∑ j ∈ A_c, (regionTargetQubo (A_C.filter fun c ↦ c.2 = j) 1).eval x) +
        (attackQubo (lQueensLowerDiag region A_I)).eval x +
        (∑ k ∈ A_reg.erase k₀, (regionTargetQubo (A_C.filter fun c ↦ region c = k) 1).eval x) = 0 ↔
        (∑ i ∈ A_r, (regionTargetQubo (A_C.filter fun c ↦ c.1 = i) 1).eval x) = 0 ∧
        (∑ j ∈ A_c, (regionTargetQubo (A_C.filter fun c ↦ c.2 = j) 1).eval x) = 0 ∧
        (attackQubo (lQueensLowerDiag region A_I)).eval x = 0 ∧
        (∑ k ∈ A_reg.erase k₀,
          (regionTargetQubo (A_C.filter fun c ↦ region c = k) 1).eval x) = 0 := by
      constructor
      · intro h; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3, h4⟩; linarith
    rw [hsplit,
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ regionTargetQubo_nonneg _ _ _),
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ regionTargetQubo_nonneg _ _ _),
      attackQubo_eq_zero_iff,
      Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ regionTargetQubo_nonneg _ _ _)]
    have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
    simp only [h1, regionExactQubo_eq_zero_iff]
  rw [hsum4]
  constructor
  · rintro ⟨hr, hc, hd, hreg⟩
    refine ⟨?_, ?_, ?_, ?_, hinit.1⟩
    · intro i
      have hrc : rowCells N N i = Finset.univ.filter (fun c : Fin N × Fin N ↦ c.1 = i) := by
        ext c; simp
      rw [hrc]
      by_cases hi : i ∈ A_r
      · rw [hcount_free _ (fun a ha ↦ (hAr_iff i).mp hi a ha)]
        exact hr i hi
      · have hex : ∃ a ∈ A_I, a.1 = i := by
          by_contra hno
          push Not at hno
          exact hi (hrows i hno)
        exact hcount_init _ hex
          (fun a ha b hb h1 h2 ↦ by
            by_contra hne; exact (hvalid a ha b hb hne).1 (h1.trans h2.symm))
          (fun c hcC hci ↦ by
            rcases hex with ⟨a, haI, hai⟩
            exact (Finset.mem_filter.mp hcC).2 a haI |>.1 (hci.trans hai.symm))
    · intro j
      have hcc : colCells N N j = Finset.univ.filter (fun c : Fin N × Fin N ↦ c.2 = j) := by
        ext c; simp
      rw [hcc]
      by_cases hj : j ∈ A_c
      · rw [hcount_free _ (fun a ha ↦ (hAc_iff j).mp hj a ha)]
        exact hc j hj
      · have hex : ∃ a ∈ A_I, a.2 = j := by
          by_contra hno
          push Not at hno
          exact hj (hcols j hno)
        exact hcount_init _ hex
          (fun a ha b hb h1 h2 ↦ by
            by_contra hne; exact (hvalid a ha b hb hne).2.1 (h1.trans h2.symm))
          (fun c hcC hcj ↦ by
            rcases hex with ⟨a, haI, haj⟩
            exact (Finset.mem_filter.mp hcC).2 a haI |>.2.1 (hcj.trans haj.symm))
    · intro c₁ c₂ hadj hx1
      by_contra hx2
      have hx2' : x c₂ = true := by cases h' : x c₂ <;> simp_all
      have hne : c₁ ≠ c₂ := (adjDiagAttack_imp_diagAttack hadj).1
      have hc1_mem : c₁ ∈ A_I ∨ c₁ ∈ A_C := by
        by_contra hneither
        push Not at hneither
        have hf := hinit.2 c₁ hneither.1 hneither.2
        rw [hx1] at hf; exact Bool.noConfusion hf
      have hc2_mem : c₂ ∈ A_I ∨ c₂ ∈ A_C := by
        by_contra hneither
        push Not at hneither
        have hf := hinit.2 c₂ hneither.1 hneither.2
        rw [hx2'] at hf; exact Bool.noConfusion hf
      rcases hc1_mem with h1I | h1C <;> rcases hc2_mem with h2I | h2C
      · exact (hvalid c₁ h1I c₂ h2I hne).2.2.2 hadj
      · exact (Finset.mem_filter.mp h2C).2 c₁ h1I |>.2.2.2 (adjDiagAttack_symm hadj)
      · exact (Finset.mem_filter.mp h1C).2 c₂ h2I |>.2.2.2 hadj
      · have hrne : c₁.1.val ≠ c₂.1.val :=
          fun heq ↦ diagAttack_row_ne (adjDiagAttack_imp_diagAttack hadj) (Fin.ext heq)
        rcases lt_or_gt_of_ne hrne with hlt | hgt
        · have hmem : c₂ ∈ lQueensLowerDiag region A_I c₁ := by
            have h1C' : c₁ ∈ lQueensFreeCells region A_I := h1C
            have h2C' : c₂ ∈ lQueensFreeCells region A_I := h2C
            simp only [lQueensLowerDiag, h1C', ite_true, Finset.mem_filter]
            exact ⟨h2C', hlt, hadj⟩
          have hf := hd c₁ c₂ hmem hx1
          rw [hx2'] at hf; exact Bool.noConfusion hf
        · have hmem : c₁ ∈ lQueensLowerDiag region A_I c₂ := by
            have h1C' : c₁ ∈ lQueensFreeCells region A_I := h1C
            have h2C' : c₂ ∈ lQueensFreeCells region A_I := h2C
            simp only [lQueensLowerDiag, h2C', ite_true, Finset.mem_filter]
            exact ⟨h1C', hgt, adjDiagAttack_symm hadj⟩
          have hf := hd c₂ c₁ hmem hx2'
          rw [hx1] at hf; exact Bool.noConfusion hf
    · -- Region condition: the omitted region `k₀` follows from total queen count!
      have hk0_count : countTrue (A_C.filter fun c ↦ region c = k₀) x = 1 := by
        have htot_r : countTrue A_C x = A_r.card := by
          rw [← sum_countTrue_fiber A_C Prod.fst x]
          change ∑ i ∈ A_r, countTrue (A_C.filter fun c ↦ c.1 = i) x = A_r.card
          have hsum := Finset.sum_congr rfl fun i hi ↦ hr i hi
          rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]
        have htot_reg : countTrue A_C x =
            countTrue (A_C.filter fun c ↦ region c = k₀) x +
              ∑ k ∈ A_reg.erase k₀, countTrue (A_C.filter fun c ↦ region c = k) x := by
          rw [← sum_countTrue_fiber A_C region x]
          change ∑ k ∈ A_reg, countTrue (A_C.filter fun c ↦ region c = k) x = _
          rw [← Finset.add_sum_erase _ _ hk₀]
        have herase : ∑ k ∈ A_reg.erase k₀, countTrue (A_C.filter fun c ↦ region c = k) x =
            A_reg.card - 1 := by
          rw [Finset.sum_congr rfl fun k hk ↦ hreg k hk, Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem hk₀]
        have hpos : 1 ≤ A_reg.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
        omega
      intro k
      unfold regionCells
      by_cases hk : k ∈ A_reg
      · rw [hcount_free _ (fun a ha ↦ (hAreg_iff k).mp hk a ha)]
        by_cases hkk0 : k = k₀
        · subst hkk0; exact hk0_count
        · exact hreg k (Finset.mem_erase.mpr ⟨hkk0, hk⟩)
      · have hex : ∃ a ∈ A_I, region a = k := by
          by_contra hno
          push Not at hno
          exact hk (hregs k hno)
        exact hcount_init _ hex
          (fun a ha b hb h1 h2 ↦ by
            by_contra hne; exact (hvalid a ha b hb hne).2.2.1 (h1.trans h2.symm))
          (fun c hcC hck ↦ by
            rcases hex with ⟨a, haI, hak⟩
            exact (Finset.mem_filter.mp hcC).2 a haI |>.2.2.1 (hck.trans hak.symm))
  · intro hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [← hcount_free _ (fun a ha ↦ (hAr_iff i).mp hi a ha)]
      have hrc : Finset.univ.filter (fun c : Fin N × Fin N ↦ c.1 = i) = rowCells N N i := by
        ext c; simp
      rw [hrc]; exact hx.1 i
    · intro j hj
      rw [← hcount_free _ (fun a ha ↦ (hAc_iff j).mp hj a ha)]
      have hcc : Finset.univ.filter (fun c : Fin N × Fin N ↦ c.2 = j) = colCells N N j := by
        ext c; simp
      rw [hcc]; exact hx.2.1 j
    · intro c₁ c₂ hmem hx1
      simp only [lQueensLowerDiag] at hmem
      split_ifs at hmem with hc1
      · exact hx.2.2.1 c₁ c₂ (Finset.mem_filter.mp hmem).2.2 hx1
      · simp at hmem
    · intro k hk
      have hk' : k ∈ A_reg := Finset.mem_of_mem_erase hk
      rw [← hcount_free _ (fun a ha ↦ (hAreg_iff k).mp hk' a ha)]
      exact hx.2.2.2.1 k

/-- Non-vacuity witness for `lQueensReducedQubo_eq_zero_iff`: a 4×4 LQueens instance partitioned
into four 2×2 quadrant regions (distinct from rows and columns) with 1 initial queen at `(0, 1)`,
showing all hypotheses of `lQueensReducedQubo_eq_zero_iff` are jointly inhabited and solved by
`nQueens4Sol`. -/
theorem lQueensReducedQubo_nonvacuity :
    let region : Fin 4 × Fin 4 → Fin 4 :=
      fun c ↦ ⟨2 * (c.1.val / 2) + (c.2.val / 2), by omega⟩
    let A_I : Finset (Fin 4 × Fin 4) := {(0, 1)}
    let k₀ : Fin 4 := 3
    IsValidLQueensInit region A_I ∧
    (∀ i : Fin 4, (∀ a ∈ A_I, a.1 ≠ i) → i ∈ lQueensActiveRows region A_I) ∧
    (∀ j : Fin 4, (∀ a ∈ A_I, a.2 ≠ j) → j ∈ lQueensActiveCols region A_I) ∧
    (∀ k : Fin 4, (∀ a ∈ A_I, region a ≠ k) → k ∈ lQueensActiveRegions region A_I) ∧
    k₀ ∈ lQueensActiveRegions region A_I ∧
    RespectsLQueensInit region A_I nQueens4Sol ∧
    IsLQueens region A_I nQueens4Sol ∧
    (lQueensReducedQubo region A_I k₀).eval nQueens4Sol = 0 := by
  dsimp only
  let region : Fin 4 × Fin 4 → Fin 4 := fun c ↦ ⟨2 * (c.1.val / 2) + (c.2.val / 2), by omega⟩
  have h1 : IsValidLQueensInit region {(0, 1)} := by decide
  have h2 : ∀ i : Fin 4, (∀ a ∈ ({(0, 1)} : Finset (Fin 4 × Fin 4)), a.1 ≠ i) →
      i ∈ lQueensActiveRows region {(0, 1)} := by decide
  have h3 : ∀ j : Fin 4, (∀ a ∈ ({(0, 1)} : Finset (Fin 4 × Fin 4)), a.2 ≠ j) →
      j ∈ lQueensActiveCols region {(0, 1)} := by decide
  have h4 : ∀ k : Fin 4, (∀ a ∈ ({(0, 1)} : Finset (Fin 4 × Fin 4)), region a ≠ k) →
      k ∈ lQueensActiveRegions region {(0, 1)} := by decide
  have h5 : (3 : Fin 4) ∈ lQueensActiveRegions region {(0, 1)} := by decide
  have h6 : RespectsLQueensInit region {(0, 1)} nQueens4Sol := by decide
  have h7 : IsLQueens region {(0, 1)} nQueens4Sol := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide
  exact ⟨h1, h2, h3, h4, h5, h6, h7,
    (lQueensReducedQubo_eq_zero_iff region _ _ h1 h2 h3 h4 h5 h6).mpr h7⟩

/-- A valid 6×6 `LQueens` solution `{(0,0), (1,4), (2,2), (3,5), (4,1), (5,3)}` with queens at
`(0, 0)` and `(2, 2)` flanking the empty cell `(1, 1)`. -/
def lQueens6Sol (c : Fin 6 × Fin 6) : Bool :=
  (c.1.val == 0 && c.2.val == 0) ||
  (c.1.val == 1 && c.2.val == 4) ||
  (c.1.val == 2 && c.2.val == 2) ||
  (c.1.val == 3 && c.2.val == 5) ||
  (c.1.val == 4 && c.2.val == 1) ||
  (c.1.val == 5 && c.2.val == 3)

/-- Formalization note counterexample (`main.tex:81`): on the valid 6×6 `LQueens` solution
`lQueens6Sol`, the empty cell `(1, 1)` has two diagonally adjacent queens at `(0, 0)` and `(2, 2)`,
so the literal per-cell sum `x_{1,1} + X_{2,2} + X_{0,2} + X_{2,0} + X_{0,0} = 2 > 1`. -/
theorem literal_lQueens_perCell_adjDiag_counterexample :
    IsLQueens (fun c : Fin 6 × Fin 6 ↦ c.1) ∅ lQueens6Sol ∧
      1 < countTrue (Finset.univ.filter fun d : Fin 6 × Fin 6 ↦
        d = (1, 1) ∨ adjDiagAttack (1, 1) d) lQueens6Sol := by
  refine ⟨⟨by decide, by decide, ?_, by decide, by decide⟩, by decide⟩
  intro c₁ c₂ hadj h1
  have hmem : ∀ c : Fin 6 × Fin 6, lQueens6Sol c = true →
      c = (0, 0) ∨ c = (1, 4) ∨ c = (2, 2) ∨ c = (3, 5) ∨ c = (4, 1) ∨ c = (5, 3) := by decide
  rcases hmem c₁ h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> (revert c₂ hadj; decide)

/-- Formalization note counterexample (`main.tex:92–95`, `main.tex:166–171`): if the free cell set
`A_C` excludes only the row, column, and region of `A_I` without also fixing diagonally adjacent
cells of `A_I` to `0`, then with `A_I = {(0, 1)}` on a 5×5 board, placing a queen at `(1, 2)`
produces zero energy in the unfixed-cells QUBO while violating `LQueens` diagonal adjacency. -/
theorem lQueens_init_missing_diag_exclusion_counterexample :
    let region : Fin 5 × Fin 5 → Fin 5 := fun c ↦ c.1
    let A_I : Finset (Fin 5 × Fin 5) := {(0, 1)}
    let naiveAC : Finset (Fin 5 × Fin 5) :=
      Finset.univ.filter fun c ↦ ∀ a ∈ A_I, c.1 ≠ a.1 ∧ c.2 ≠ a.2 ∧ region c ≠ region a
    let x : Fin 5 × Fin 5 → Bool := fun c ↦
      (c.1.val == 0 && c.2.val == 1) ||
      (c.1.val == 1 && c.2.val == 2) ||
      (c.1.val == 2 && c.2.val == 4) ||
      (c.1.val == 3 && c.2.val == 0) ||
      (c.1.val == 4 && c.2.val == 3)
    let naiveQ : QuboForm (Fin 5 × Fin 5) :=
      (∑ i ∈ naiveAC.image Prod.fst, regionTargetQubo (naiveAC.filter fun c ↦ c.1 = i) 1) +
      (∑ j ∈ naiveAC.image Prod.snd, regionTargetQubo (naiveAC.filter fun c ↦ c.2 = j) 1) +
      attackQubo (fun c ↦ if c ∈ naiveAC then
        naiveAC.filter fun d ↦ c.1.val < d.1.val ∧ adjDiagAttack c d else ∅) +
      (∑ k ∈ (naiveAC.image region).erase 4,
        regionTargetQubo (naiveAC.filter fun c ↦ region c = k) 1)
    naiveQ.eval x = 0 ∧ ¬IsLQueens region A_I x := by
  dsimp only
  set region : Fin 5 × Fin 5 → Fin 5 := fun c ↦ c.1
  set A_I : Finset (Fin 5 × Fin 5) := {(0, 1)}
  set naiveAC : Finset (Fin 5 × Fin 5) :=
    Finset.univ.filter fun c ↦ ∀ a ∈ A_I, c.1 ≠ a.1 ∧ c.2 ≠ a.2 ∧ region c ≠ region a
  set x : Fin 5 × Fin 5 → Bool := fun c ↦
    (c.1.val == 0 && c.2.val == 1) || (c.1.val == 1 && c.2.val == 2) ||
    (c.1.val == 2 && c.2.val == 4) || (c.1.val == 3 && c.2.val == 0) ||
    (c.1.val == 4 && c.2.val == 3)
  constructor
  · simp only [QuboForm.eval_add, QuboForm.eval_sum]
    have hc1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
    rw [hc1]
    have h1 : ∑ i ∈ naiveAC.image Prod.fst,
        (regionTargetQubo (naiveAC.filter fun c ↦ c.1 = i) ((1 : ℕ) : ℝ)).eval x = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [regionExactQubo_eq_zero_iff]; revert i hi; decide
    have h2 : ∑ j ∈ naiveAC.image Prod.snd,
        (regionTargetQubo (naiveAC.filter fun c ↦ c.2 = j) ((1 : ℕ) : ℝ)).eval x = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [regionExactQubo_eq_zero_iff]; revert j hj; decide
    have h3 : (attackQubo (fun c ↦ if c ∈ naiveAC then
        naiveAC.filter fun d ↦ c.1.val < d.1.val ∧ adjDiagAttack c d else ∅)).eval x = 0 := by
      rw [attackQubo_eq_zero_iff]
      intro u v hv hu
      have hmem : ∀ c : Fin 5 × Fin 5, x c = true →
          c = (0, 1) ∨ c = (1, 2) ∨ c = (2, 4) ∨ c = (3, 0) ∨ c = (4, 3) := by decide
      rcases hmem u hu with rfl | rfl | rfl | rfl | rfl <;> (revert v hv; decide)
    have h4 : ∑ k ∈ (naiveAC.image region).erase 4,
        (regionTargetQubo (naiveAC.filter fun c ↦ region c = k) ((1 : ℕ) : ℝ)).eval x = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [regionExactQubo_eq_zero_iff]; revert k hk; decide
    rw [h1, h2, h3, h4]; norm_num
  · intro hLQ
    have hfalse := hLQ.2.2.1 (0, 1) (1, 2) (by decide) (by decide)
    exact Bool.noConfusion hfalse

/-- Formalization note counterexample (`main.tex:144, 177`): if an uninitialized region has no free
cells left in `A_C`, dropping one active region from `A_R` allows a board with zero reduced QUBO
energy that places 2 queens in the omitted active region and 0 in the blocked region. -/
theorem lQueens_dropped_region_empty_counterexample :
    let region : Fin 5 × Fin 5 → Fin 5 := fun c ↦
      if c = (0, 0) then 0
      else if c.1 = 0 ∨ c.2 = 0 ∨ c = (1, 1) then 1
      else if c.1 = 1 then 2
      else if c.1 = 2 then 3
      else 4
    let A_I : Finset (Fin 5 × Fin 5) := {(0, 0)}
    let x : Fin 5 × Fin 5 → Bool := fun c ↦
      (c.1.val == 0 && c.2.val == 0) ||
      (c.1.val == 1 && c.2.val == 2) ||
      (c.1.val == 2 && c.2.val == 4) ||
      (c.1.val == 3 && c.2.val == 1) ||
      (c.1.val == 4 && c.2.val == 3)
    IsValidLQueensInit region A_I ∧
    RespectsLQueensInit region A_I x ∧
    (lQueensReducedQubo region A_I 4).eval x = 0 ∧
    ¬IsLQueens region A_I x := by
  dsimp only
  set region : Fin 5 × Fin 5 → Fin 5 := fun c ↦
    if c = (0, 0) then 0 else if c.1 = 0 ∨ c.2 = 0 ∨ c = (1, 1) then 1
    else if c.1 = 1 then 2 else if c.1 = 2 then 3 else 4
  set A_I : Finset (Fin 5 × Fin 5) := {(0, 0)}
  set x : Fin 5 × Fin 5 → Bool := fun c ↦
    (c.1.val == 0 && c.2.val == 0) || (c.1.val == 1 && c.2.val == 2) ||
    (c.1.val == 2 && c.2.val == 4) || (c.1.val == 3 && c.2.val == 1) ||
    (c.1.val == 4 && c.2.val == 3)
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp only [lQueensReducedQubo, QuboForm.eval_add, QuboForm.eval_sum]
    have hc1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
    rw [hc1]
    have h1 : ∑ i ∈ lQueensActiveRows region A_I,
        (regionTargetQubo ((lQueensFreeCells region A_I).filter fun c ↦ c.1 = i)
          ((1 : ℕ) : ℝ)).eval x = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [regionExactQubo_eq_zero_iff]; revert i hi; decide
    have h2 : ∑ j ∈ lQueensActiveCols region A_I,
        (regionTargetQubo ((lQueensFreeCells region A_I).filter fun c ↦ c.2 = j)
          ((1 : ℕ) : ℝ)).eval x = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [regionExactQubo_eq_zero_iff]; revert j hj; decide
    have h3 : (attackQubo (lQueensLowerDiag region A_I)).eval x = 0 := by
      rw [attackQubo_eq_zero_iff]
      intro u v hv hu
      have hmem : ∀ c : Fin 5 × Fin 5, x c = true →
          c = (0, 0) ∨ c = (1, 2) ∨ c = (2, 4) ∨ c = (3, 1) ∨ c = (4, 3) := by decide
      rcases hmem u hu with rfl | rfl | rfl | rfl | rfl <;> (revert v hv; decide)
    have h4 : ∑ k ∈ (lQueensActiveRegions region A_I).erase 4,
        (regionTargetQubo ((lQueensFreeCells region A_I).filter fun c ↦ region c = k)
          ((1 : ℕ) : ℝ)).eval x = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [regionExactQubo_eq_zero_iff]; revert k hk; decide
    rw [h1, h2, h3, h4]; norm_num
  · intro hLQ
    have hreg1 := hLQ.2.2.2.1 1
    have h0 : countTrue (regionCells region 1) x = 0 := by decide
    omega

/-! ### `N`-Queens with Regions and Soft Regions (Sec. 2.4.1–2.4.2) -/

/-- `N`-Queens with hard regions: valid `N`-Queens with exactly 1 queen in each region `R k`
(Sec. 2.4.1, `main.tex:300–309`). -/
def IsNQueensWithRegions {N N_R : ℕ} (R : Fin N_R → Finset (Fin N × Fin N))
    (x : Fin N × Fin N → Bool) : Prop :=
  IsNQueens x ∧ ∀ k : Fin N_R, countTrue (R k) x = 1

/-- QUBO for `N`-Queens with hard regions (`main.tex:304–309`). -/
def nQueensRegionsQubo {N N_R : ℕ} (R : Fin N_R → Finset (Fin N × Fin N)) :
    QuboForm (Fin N × Fin N) :=
  nQueensQubo N + ∑ k : Fin N_R, regionTargetQubo (R k) 1

/-- `nQueensRegionsQubo` is nonnegative and vanishes iff `IsNQueensWithRegions R x`. -/
theorem nQueensRegionsQubo_eq_zero_iff {N N_R : ℕ} (R : Fin N_R → Finset (Fin N × Fin N))
    (x : Fin N × Fin N → Bool) :
    (nQueensRegionsQubo R).eval x = 0 ↔ IsNQueensWithRegions R x := by
  simp only [nQueensRegionsQubo, QuboForm.eval_add, QuboForm.eval_sum]
  have h1 := nQueensQubo_nonneg N x
  have h2 : 0 ≤ ∑ k : Fin N_R, (regionTargetQubo (R k) 1).eval x :=
    Finset.sum_nonneg fun k _ ↦ regionTargetQubo_nonneg _ _ _
  have hsplit : (nQueensQubo N).eval x + ∑ k : Fin N_R, (regionTargetQubo (R k) 1).eval x = 0 ↔
      (nQueensQubo N).eval x = 0 ∧ ∑ k : Fin N_R, (regionTargetQubo (R k) 1).eval x = 0 := by
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨ha, hb⟩; linarith
  rw [hsplit, nQueensQubo_eq_zero_iff,
    Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ regionTargetQubo_nonneg _ _ _)]
  have hc1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
  simp only [hc1, Finset.mem_univ, forall_const, regionExactQubo_eq_zero_iff, IsNQueensWithRegions]

/-- `N`-Queens with soft regions: valid `N`-Queens with at most 1 queen (`0` or `1`) in each
region `R k` (Sec. 2.4.2, `main.tex:311–328`). -/
def IsNQueensSoftRegions {N N_R : ℕ} (R : Fin N_R → Finset (Fin N × Fin N))
    (x : Fin N × Fin N → Bool) : Prop :=
  IsNQueens x ∧ ∀ k : Fin N_R, countTrue (R k) x ≤ 1

/-- First QUBO formulation for `N`-Queens with soft regions, using fractional `(1/2 - ∑ x)²` terms
(`main.tex:315–320`). -/
def nQueensSoftRegionsQubo₁ {N N_R : ℕ} (R : Fin N_R → Finset (Fin N × Fin N)) :
    QuboForm (Fin N × Fin N) :=
  nQueensQubo N + ∑ k : Fin N_R, regionConsecQubo (R k) 0

/-- Second QUBO formulation for `N`-Queens with soft regions, using pairwise products
`∑_{k} ∑_{u ∈ R_k} ∑_{v ∈ R_k \ {u}} x_u x_v` (`main.tex:324–328`). -/
def nQueensSoftRegionsQubo₂ {N N_R : ℕ} (R : Fin N_R → Finset (Fin N × Fin N)) :
    QuboForm (Fin N × Fin N) :=
  nQueensQubo N +
    ∑ k : Fin N_R, attackQubo (fun u ↦ if u ∈ R k then (R k).erase u else ∅)

/-- Exact pointwise equivalence of the two soft-region QUBO formulations (Sec. 2.4.2):
for EVERY binary board `x`, `Q₁(x) = Q₂(x) + N_R / 4`. -/
theorem nQueensSoftRegionsQubo₁_eq_add {N N_R : ℕ} (R : Fin N_R → Finset (Fin N × Fin N))
    (x : Fin N × Fin N → Bool) :
    (nQueensSoftRegionsQubo₁ R).eval x = (nQueensSoftRegionsQubo₂ R).eval x + (N_R : ℝ) / 4 := by
  simp only [nQueensSoftRegionsQubo₁, nQueensSoftRegionsQubo₂, QuboForm.eval_add, QuboForm.eval_sum]
  have hterm : ∀ k : Fin N_R,
      (regionConsecQubo (R k) 0).eval x =
        (attackQubo (fun u ↦ if u ∈ R k then (R k).erase u else ∅)).eval x + 1 / 4 := by
    intro k
    rw [regionConsecQubo_eval, Nat.cast_zero, zero_add, softRegion_eq_pairwise_add_quarter,
      attackQubo_eval]
    congr 1
    have hsplit : ∀ u : Fin N × Fin N,
        (∑ v ∈ (if u ∈ R k then (R k).erase u else ∅), bit (x u) * bit (x v)) =
        if u ∈ R k then ∑ v ∈ (R k).erase u, bit (x u) * bit (x v) else 0 := by
      intro u; by_cases hu : u ∈ R k <;> simp [hu]
    simp only [hsplit, ← Finset.sum_filter]
    have hflt : Finset.univ.filter (fun u ↦ u ∈ R k) = R k := by ext u; simp
    rw [hflt]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- Lower bound for `nQueensSoftRegionsQubo₁`: energy is at least `N_R / 4`. -/
theorem nQueensSoftRegionsQubo₁_ge {N N_R : ℕ} (R : Fin N_R → Finset (Fin N × Fin N))
    (x : Fin N × Fin N → Bool) :
    (N_R : ℝ) / 4 ≤ (nQueensSoftRegionsQubo₁ R).eval x := by
  rw [nQueensSoftRegionsQubo₁_eq_add]
  have h1 := nQueensQubo_nonneg N x
  have h2 : 0 ≤ ∑ k : Fin N_R,
      (attackQubo (fun u ↦ if u ∈ R k then (R k).erase u else ∅)).eval x :=
    Finset.sum_nonneg fun k _ ↦ attackQubo_nonneg _ _
  simp only [nQueensSoftRegionsQubo₂, QuboForm.eval_add, QuboForm.eval_sum]
  linarith

/-- Ground-state characterization of `nQueensSoftRegionsQubo₁`: energy equals `N_R / 4` iff
`IsNQueensSoftRegions R x`. -/
theorem nQueensSoftRegionsQubo₁_eq_min_iff {N N_R : ℕ} (R : Fin N_R → Finset (Fin N × Fin N))
    (x : Fin N × Fin N → Bool) :
    (nQueensSoftRegionsQubo₁ R).eval x = (N_R : ℝ) / 4 ↔ IsNQueensSoftRegions R x := by
  simp only [nQueensSoftRegionsQubo₁, QuboForm.eval_add, QuboForm.eval_sum]
  have h1 := nQueensQubo_nonneg N x
  have h2 : (N_R : ℝ) / 4 ≤ ∑ k : Fin N_R, (regionConsecQubo (R k) 0).eval x := by
    calc (N_R : ℝ) / 4 = ∑ _k : Fin N_R, ((1 : ℝ) / 4) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ k : Fin N_R, (regionConsecQubo (R k) 0).eval x :=
          Finset.sum_le_sum fun k _ ↦ regionConsecQubo_ge_quarter (R k) 0 x
  have hsplit : (nQueensQubo N).eval x + ∑ k : Fin N_R, (regionConsecQubo (R k) 0).eval x =
      (N_R : ℝ) / 4 ↔
      (nQueensQubo N).eval x = 0 ∧
      ∑ k : Fin N_R, (regionConsecQubo (R k) 0).eval x = ∑ _k : Fin N_R, ((1 : ℝ) / 4) := by
    have hconst : ∑ _k : Fin N_R, ((1 : ℝ) / 4) = (N_R : ℝ) / 4 := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hconst]
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨ha, hb⟩; linarith
  rw [hsplit, nQueensQubo_eq_zero_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le (fun k _ ↦ regionConsecQubo_ge_quarter (R k) 0 x)]
  constructor
  · intro h k
    have hk := (regionConsecQubo_eq_quarter_iff (R k) 0 x).mp (h k (Finset.mem_univ k)).symm
    omega
  · intro h k _
    have hk := h k
    exact ((regionConsecQubo_eq_quarter_iff (R k) 0 x).mpr (by omega)).symm

/-- Ground-state characterization of `nQueensSoftRegionsQubo₂`: energy equals `0` iff
`IsNQueensSoftRegions R x`. -/
theorem nQueensSoftRegionsQubo₂_eq_zero_iff {N N_R : ℕ} (R : Fin N_R → Finset (Fin N × Fin N))
    (x : Fin N × Fin N → Bool) :
    (nQueensSoftRegionsQubo₂ R).eval x = 0 ↔ IsNQueensSoftRegions R x := by
  rw [← nQueensSoftRegionsQubo₁_eq_min_iff, nQueensSoftRegionsQubo₁_eq_add]
  constructor <;> intro h <;> linarith

end

end Papers.arxiv_2410_06429

end
