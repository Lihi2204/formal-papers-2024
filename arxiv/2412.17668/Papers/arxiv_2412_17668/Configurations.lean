module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Preliminaries

import Mathlib.Tactic.FinCases

/-!
# Grid Configurations, Safe/Sound/Sick Vertices, and Strategy Invariants

Coordinates, horizontal/vertical symmetries, blocks and borders, safe and sound vertices with
doctor assignments, the five border configurations ($\alpha, \beta, \gamma, \delta, \pi$), the
seven special configurations ($\Delta, \Delta', \Delta'_2, \Lambda, \Lambda_2, \Lambda',
\Lambda'_2$), sick vertices, Observation 1, and the bundled induction invariant `ValidGridState`
for Alice's winning $4$-coloring strategy on $P_4 \square P_n$, formalized from
`arXiv:2412.17668v1` (Section 3).

## Main declarations

- Coordinates, symmetries, and finite color helpers: `flipRow`, `stepDir`, `colAt`,
  `isLegalColorMove_grid_iff`, `isLegalColorMove_grid_flip_iff`, `exists_color_ne_two`,
  `exists_color_ne_three`, `exists_fourth_color`
- Columns, blocks, and borders: `ColEmpty`, `InBlock`, `IsLeftBorder`, `IsRightBorder`,
  `IsSingleColBlock`, `IsFreeBorder`
- Safe vertices, doctors, and sound vertices: `IsSafeVertex`,
  `exists_isLegalColorMove_of_exists_adj_none`, `IsSafeVertex.exists_isLegalColorMove`,
  `IsSafeVertex.mono`, `DoctorMap`, `IsDoctor`, `IsSoundVertex`, `ValidDoctorMap`, `cleanDocs`,
  `validDoctorMap_cleanDocs_of_extend`
- Special configurations and sick vertices: `SpecialKind`, `SpecialConfig`,
  `SpecialConfig.sickCoord`, `SpecialConfig.Valid`, `IsSickVertex`,
  `SpecialConfig.exists_isLegalColorMove_sick`, `SpecialConfig.Valid.of_eq_on_footprint`
- Border configurations, Observation 1, and global grid invariant: `IsAlphaBorder`, `IsBetaBorder`,
  `IsGammaBorder`, `IsDeltaBorder`, `IsPiBorder`, `HasValidBorderConfig`,
  `observation_border_safe_or_sound`, `not_two_colored_of_hasValidBorderConfig`,
  `HasValidBorderConfig.of_eq_on_window`, `ValidGridState`, `validGridState_init`,
  `ValidGridState.exists_isLegalColorMove_of_none`

## Source correspondence

Corresponds to `arXiv:2412.17668v1`, Section 3 (`Graph coloring game in P_4 × P_n`):

- Blocks, borders, and free borders: `InBlock`, `IsLeftBorder`, `IsRightBorder`,
  `IsSingleColBlock`, `IsFreeBorder`.
- Safe and sound vertices: `IsSafeVertex`, `IsSoundVertex`, `ValidDoctorMap`.
- Border configurations $\alpha, \beta, \gamma, \delta, \pi$ and Observation 1:
  `HasValidBorderConfig`, `observation_border_safe_or_sound`.
- Particular configurations $\Delta, \Delta', \Delta'_2, \Lambda, \Lambda_2, \Lambda', \Lambda'_2$
  and sick vertices: `SpecialConfig.Valid`, `IsSickVertex`,
  `SpecialConfig.exists_isLegalColorMove_sick`.
- Alice's opening move and induction invariant Properties (1)–(5):
  `ValidGridState`, `not_two_colored_of_hasValidBorderConfig`, `validGridState_init`,
  `ValidGridState.exists_isLegalColorMove_of_none`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17668

open SimpleGraph
open scoped Finset

/-! ### 1. Coordinates, Symmetries, Integer-Indexed Lookup, and Borders -/

section CoordinatesAndBorders

/-- Horizontal-axis row reflection on `Fin 4`, mapping `r` to `3 - r` when `hf = true`. -/
def flipRow (hf : Bool) (r : Fin 4) : Fin 4 := if hf then ⟨3 - r.val, by omega⟩ else r

@[simp] lemma flipRow_false (r : Fin 4) : flipRow false r = r := rfl
@[simp] lemma flipRow_true (r : Fin 4) : flipRow true r = ⟨3 - r.val, by omega⟩ := rfl
@[simp] lemma flipRow_flipRow (hf : Bool) (r : Fin 4) : flipRow hf (flipRow hf r) = r := by
  cases hf <;> fin_cases r <;> rfl
lemma flipRow_injective (hf : Bool) : Function.Injective (flipRow hf) :=
  Function.Involutive.injective (flipRow_flipRow hf)
@[simp] lemma flipRow_inj (hf : Bool) {r₁ r₂ : Fin 4} : flipRow hf r₁ = flipRow hf r₂ ↔ r₁ = r₂ :=
  (flipRow_injective hf).eq_iff
@[simp] lemma flipRow_adj_iff (hf : Bool) (r₁ r₂ : Fin 4) :
    (pathGraph 4).Adj (flipRow hf r₁) (flipRow hf r₂) ↔ (pathGraph 4).Adj r₁ r₂ := by
  cases hf; · rfl
  · simp only [flipRow_true, pathGraph_adj]; omega
lemma flipRow_border_iff (hf : Bool) (r : Fin 4) :
    flipRow hf r = 0 ∨ flipRow hf r = 3 ↔ r = 0 ∨ r = 3 := by cases hf <;> fin_cases r <;> decide

/-- Horizontal step direction (`1` to the right, `-1` to the left). -/
def stepDir (isRight : Bool) : ℤ := if isRight then 1 else -1

@[simp] lemma stepDir_true : stepDir true = 1 := rfl
@[simp] lemma stepDir_false : stepDir false = -1 := rfl
lemma stepDir_ne_zero (isRight : Bool) : stepDir isRight ≠ 0 := by cases isRight <;> decide

/-- Totalized integer-column lookup on a partial coloring `c` of $P_4 \square P_n$, returning
`none` outside `[0, n)`. -/
def colAt {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (r : Fin 4) (j : ℤ) : Option (Fin 4) :=
  if h : 0 ≤ j ∧ j < n then c (r, ⟨j.toNat, by omega⟩) else none

@[simp] lemma colAt_fin {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (r : Fin 4) (j : Fin n) :
    colAt c r (j : ℤ) = c (r, j) := by
  simp [colAt, Int.natCast_nonneg j.val, Int.ofNat_lt.mpr j.isLt]
lemma colAt_of_bounds {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (r : Fin 4) {j : ℤ}
    (h0 : 0 ≤ j) (hn : j < n) : colAt c r j = c (r, ⟨j.toNat, by omega⟩) := by simp [colAt, h0, hn]
lemma colAt_of_lt_zero {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (r : Fin 4) {j : ℤ}
    (hj : j < 0) : colAt c r j = none := by
  unfold colAt; split_ifs with h; · omega
  · rfl
lemma colAt_of_ge {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (r : Fin 4) {j : ℤ}
    (hj : (n : ℤ) ≤ j) : colAt c r j = none := by
  unfold colAt; split_ifs with h; · omega
  · rfl
lemma colAt_eq_some_imp_bounds {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {r : Fin 4} {j : ℤ}
    {a : Fin 4} (h : colAt c r j = some a) : 0 ≤ j ∧ j < n := by
  unfold colAt at h; split_ifs at h with hb; exact hb

@[simp]
lemma colAt_update {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (v : Fin 4 × Fin n)
    (val : Option (Fin 4)) (r : Fin 4) (j : ℤ) :
    colAt (Function.update c v val) r j =
      if r = v.1 ∧ j = (v.2 : ℤ) then val else colAt c r j := by
  split_ifs with heq
  · rcases heq with ⟨rfl, rfl⟩; simp
  · unfold colAt; split_ifs with hb
    · rcases v with ⟨rv, jv⟩
      have hne_v : (r, ⟨j.toNat, by omega⟩) ≠ (rv, jv) := fun hv ↦ heq (by
        simp only [Prod.mk.injEq, Fin.ext_iff] at hv ⊢; exact ⟨hv.1, by omega⟩)
      exact Function.update_of_ne hne_v val c
    · rfl

lemma colAt_adj_horiz_ne {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    (hc : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c) {r : Fin 4} {j : ℤ}
    (dir : Bool) {a : Fin 4} (h : colAt c r j = some a) : colAt c r (j + stepDir dir) ≠ some a := by
  intro h2
  have hb1 := colAt_eq_some_imp_bounds h; have hb2 := colAt_eq_some_imp_bounds h2
  rw [colAt_of_bounds c r hb1.1 hb1.2] at h; rw [colAt_of_bounds c r hb2.1 hb2.2] at h2
  have hadj : (pathGraph 4 □ pathGraph n).Adj
      (r, ⟨j.toNat, by omega⟩) (r, ⟨(j + stepDir dir).toNat, by omega⟩) := by
    refine boxProd_adj_right.mpr (pathGraph_adj.mpr ?_)
    cases dir <;> simp [stepDir] at hb2 ⊢ <;> omega
  exact hc hadj a h h2

lemma colAt_adj_vert_ne {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    (hc : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c) {r₁ r₂ : Fin 4} {j : ℤ}
    {a : Fin 4} (hadj : (pathGraph 4).Adj r₁ r₂) (h : colAt c r₁ j = some a) :
    colAt c r₂ j ≠ some a := by
  intro h2; have hb := colAt_eq_some_imp_bounds h
  rw [colAt_of_bounds c r₁ hb.1 hb.2] at h; rw [colAt_of_bounds c r₂ hb.1 hb.2] at h2
  exact hc (boxProd_adj_left.mpr hadj) a h h2

lemma isLegalColorMove_grid_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {r : Fin 4} {j : Fin n} {a : Fin 4} :
    (pathGraph 4 □ pathGraph n).IsLegalColorMove c (r, j) a ↔
      c (r, j) = none ∧ (∀ r', (pathGraph 4).Adj r r' → c (r', j) ≠ some a) ∧
        colAt c r ((j : ℤ) - 1) ≠ some a ∧ colAt c r ((j : ℤ) + 1) ≠ some a := by
  rw [isLegalColorMove_iff]
  refine and_congr Iff.rfl ⟨fun h ↦ ⟨fun r' hr' ↦ h (r', j) (boxProd_adj_left.mpr hr'), ?_, ?_⟩,
    fun ⟨hV, hL, hR⟩ ⟨r', j'⟩ hadj ↦ ?_⟩
  · intro hL; have hb := colAt_eq_some_imp_bounds hL; rw [colAt_of_bounds c r hb.1 hb.2] at hL
    exact h (r, ⟨((j : ℤ) - 1).toNat, by omega⟩)
      (boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inr (by dsimp only; omega)))) hL
  · intro hR; have hb := colAt_eq_some_imp_bounds hR; rw [colAt_of_bounds c r hb.1 hb.2] at hR
    exact h (r, ⟨((j : ℤ) + 1).toNat, by omega⟩)
      (boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inl (by dsimp only; omega)))) hR
  · rcases boxProd_adj.mp hadj with ⟨hr', hj'⟩ | ⟨hj', hr'⟩
    · dsimp at hr' hj'; subst hj'; exact hV r' hr'
    · dsimp at hr' hj'; subst hr'; rcases pathGraph_adj.mp hj' with h1 | h2
      · have heq : ((j : ℤ) + 1) = (j' : ℤ) := by omega
        rwa [heq, colAt_fin] at hR
      · have heq : ((j : ℤ) - 1) = (j' : ℤ) := by omega
        rwa [heq, colAt_fin] at hL

lemma isLegalColorMove_grid_flip_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    (hf isRight : Bool) {r : Fin 4} {j : Fin n} {a : Fin 4} :
    (pathGraph 4 □ pathGraph n).IsLegalColorMove c (flipRow hf r, j) a ↔
      colAt c (flipRow hf r) j = none ∧
        (∀ r', (pathGraph 4).Adj r r' → colAt c (flipRow hf r') j ≠ some a) ∧
        colAt c (flipRow hf r) ((j : ℤ) - stepDir isRight) ≠ some a ∧
        colAt c (flipRow hf r) ((j : ℤ) + stepDir isRight) ≠ some a := by
  rw [isLegalColorMove_grid_iff, colAt_fin]
  refine and_congr Iff.rfl ⟨fun ⟨hV, hL, hR⟩ ↦ ⟨fun r' hr' ↦ ?_, ?_⟩,
    fun ⟨hV, h1, h2⟩ ↦ ⟨fun r' hr' ↦ ?_, ?_⟩⟩
  · rw [colAt_fin]; exact hV (flipRow hf r') ((flipRow_adj_iff hf r r').mpr hr')
  · cases isRight <;> simp [stepDir, sub_neg_eq_add, ← sub_eq_add_neg, hL, hR]
  · simpa using hV (flipRow hf r') (by simpa using (flipRow_adj_iff hf (flipRow hf r) r').mpr hr')
  · cases isRight
    · simp only [stepDir_false, sub_neg_eq_add, ← sub_eq_add_neg] at h1 h2; exact ⟨h2, h1⟩
    · simp only [stepDir_true] at h1 h2; exact ⟨h1, h2⟩

/-- For any two colors in `Fin 4`, there exists a color distinct from both. -/
lemma exists_color_ne_two (a b : Fin 4) : ∃ x : Fin 4, x ≠ a ∧ x ≠ b := by
  fin_cases a <;> fin_cases b <;> decide
/-- For any three colors in `Fin 4`, there exists a fourth color distinct from all three. -/
lemma exists_color_ne_three (a b e : Fin 4) : ∃ x : Fin 4, x ≠ a ∧ x ≠ b ∧ x ≠ e := by
  fin_cases a <;> fin_cases b <;> fin_cases e <;> decide

/-- Three pairwise distinct colors in `Fin 4` determine a unique remaining fourth color. -/
lemma exists_fourth_color {a b e : Fin 4} (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e) :
    ∃ x : Fin 4, x ≠ a ∧ x ≠ b ∧ x ≠ e ∧ ∀ y : Fin 4, y ≠ a → y ≠ b → y ≠ e → y = x := by
  obtain ⟨x, hxa, hxb, hxe⟩ := exists_color_ne_three a b e
  refine ⟨x, hxa, hxb, hxe, fun y hya hyb hye ↦ Fin.ext ?_⟩
  simp only [ne_eq, Fin.ext_iff] at hab hae hbe hxa hxb hxe hya hyb hye; omega

/-- Column `j` (totalized over `ℤ`) has all four vertices uncolored. -/
def ColEmpty {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (j : ℤ) : Prop :=
  ∀ r : Fin 4, colAt c r j = none

@[simp] lemma colEmpty_iff {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (j : ℤ) :
    ColEmpty c j ↔ ∀ r : Fin 4, colAt c r j = none := Iff.rfl

lemma colEmpty_of_lt_zero {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) {j : ℤ} (hj : j < 0) :
    ColEmpty c j := fun r ↦ colAt_of_lt_zero c r hj
lemma colEmpty_of_ge {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) {j : ℤ} (hj : (n : ℤ) ≤ j) :
    ColEmpty c j := fun r ↦ colAt_of_ge c r hj
lemma colEmpty_update_of_ne {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {v : Fin 4 × Fin n}
    {val : Option (Fin 4)} {j : ℤ} (hne : j ≠ (v.2 : ℤ)) (h : ColEmpty c j) :
    ColEmpty (Function.update c v val) j := fun r ↦ by
  rw [colAt_update]; split_ifs with heq; · exact absurd heq.2 hne
  · exact h r
lemma not_colEmpty_of_colAt_eq_some {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {r : Fin 4}
    {j : ℤ} {a : Fin 4} (h : colAt c r j = some a) : ¬ ColEmpty c j :=
  fun hemp ↦ by rw [hemp r] at h; cases h

/-- Column `j` belongs to a block: either `j` has a colored vertex, or `j` is the empty last
column when the penultimate column `j - 1` is nonempty. -/
def InBlock {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (j : Fin n) : Prop :=
  ¬ ColEmpty c j ∨ (j.val + 1 = n ∧ 0 < j.val ∧ ¬ ColEmpty c ((j : ℤ) - 1))

lemma InBlock.mono {n : ℕ} {c₀ c₁ : Fin 4 × Fin n → Option (Fin 4)} {j : Fin n}
    (hext : ∀ u a, c₀ u = some a → c₁ u = some a) (h : InBlock c₀ j) : InBlock c₁ j := by
  have hne : ∀ k : ℤ, ¬ ColEmpty c₀ k → ¬ ColEmpty c₁ k := fun k hk hemp ↦ hk fun r ↦ by
    cases h0 : colAt c₀ r k with
    | none => rfl
    | some a =>
      have hb := colAt_eq_some_imp_bounds h0; rw [colAt_of_bounds c₀ r hb.1 hb.2] at h0
      have h1 := hemp r; rw [colAt_of_bounds c₁ r hb.1 hb.2, hext _ _ h0] at h1; cases h1
  exact h.imp (hne j) fun ⟨hlast, hpos, hprev⟩ ↦ ⟨hlast, hpos, hne ((j : ℤ) - 1) hprev⟩

/-- Column `j` is a **left border** of its block (`j > 0` and column `j - 1` is empty). -/
def IsLeftBorder {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (j : Fin n) : Prop :=
  InBlock c j ∧ 0 < j.val ∧ ColEmpty c ((j : ℤ) - 1)

/-- Column `j` is a **right border** of its block: `j` is in a block, `j + 1` is outside the
block (`j + 2 < n` and `ColEmpty c (j + 1)`, accounting for the penultimate-column exception),
and the block is not a single-column block at `j > 0`. -/
def IsRightBorder {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (j : Fin n) : Prop :=
  InBlock c j ∧ j.val + 2 < n ∧ ColEmpty c ((j : ℤ) + 1) ∧ ¬ (0 < j.val ∧ ColEmpty c ((j : ℤ) - 1))

lemma isRightBorder_iff_not_inBlock_succ {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (j : Fin n) :
    IsRightBorder c j ↔ InBlock c j ∧ (∃ h : j.val + 1 < n, ¬ InBlock c ⟨j.val + 1, h⟩) ∧
      ¬ (0 < j.val ∧ ColEmpty c ((j : ℤ) - 1)) := by
  refine ⟨fun ⟨hb, h2, hemp, hnl⟩ ↦ ⟨hb, ⟨by omega, ?_⟩, hnl⟩,
    fun ⟨hb, ⟨h1, hnb⟩, hnl⟩ ↦ ⟨hb, ?_, ?_, hnl⟩⟩
  · rintro (hne | ⟨hlast, _, _⟩)
    · exact hne (by simpa [Nat.cast_add, Nat.cast_one] using hemp)
    · dsimp at hlast; omega
  · have hne : ¬ ColEmpty c j := hb.elim id fun ⟨hlast, _, _⟩ ↦ absurd hlast (Nat.ne_of_lt h1)
    by_contra hge
    exact hnb (Or.inr ⟨by dsimp; omega, by dsimp; omega,
      by simpa [Nat.cast_add, Nat.cast_one] using hne⟩)
  · by_contra hne; exact hnb (Or.inl (by simpa [Nat.cast_add, Nat.cast_one] using hne))

/-- Column `j` forms a **single-column block** (considered as a left border). -/
def IsSingleColBlock {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (j : Fin n) : Prop :=
  IsLeftBorder c j ∧ ∀ h : j.val + 1 < n, ¬ InBlock c ⟨j.val + 1, h⟩

/-- Border `j` is **free** in direction `isRight` if the next two columns `j + d` and `j + 2d`
lie inside `[0, n)` and are both empty. -/
def IsFreeBorder {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (j : Fin n)
    (isRight : Bool) : Prop :=
  let d := stepDir isRight
  0 ≤ (j : ℤ) + d ∧ (j : ℤ) + d < n ∧ 0 ≤ (j : ℤ) + 2 * d ∧ (j : ℤ) + 2 * d < n ∧
    ColEmpty c ((j : ℤ) + d) ∧ ColEmpty c ((j : ℤ) + 2 * d)

end CoordinatesAndBorders

/-! ### 2. Safe Vertices and the Doctor Map (`Sound` Vertices) -/

section SafeAndSound

/-- A vertex `v` of $P_4 \square P_n$ is **safe** under `c` if (a) `v` is already colored,
(b) `v` has degree at most `3`, (c) two distinct neighbors of `v` share a color, or (d) three
neighbors of `v` have pairwise distinct colors `a₁, a₂, a₃` while a fourth neighbor `w` is
uncolored and adjacent to a vertex `z` colored with the fourth color `a₄`. -/
def IsSafeVertex {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (v : Fin 4 × Fin n) : Prop :=
  let G := pathGraph 4 □ pathGraph n
  (c v).isSome ∨ G.degree v ≤ 3 ∨
  (∃ u₁ u₂ : Fin 4 × Fin n, ∃ a : Fin 4,
    u₁ ≠ u₂ ∧ G.Adj v u₁ ∧ G.Adj v u₂ ∧ c u₁ = some a ∧ c u₂ = some a) ∨
  (∃ u₁ u₂ u₃ w z : Fin 4 × Fin n, ∃ a₁ a₂ a₃ a₄ : Fin 4,
    a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ a₄ ≠ a₁ ∧ a₄ ≠ a₂ ∧ a₄ ≠ a₃ ∧
    G.Adj v u₁ ∧ G.Adj v u₂ ∧ G.Adj v u₃ ∧ G.Adj v w ∧ G.Adj w z ∧
    c u₁ = some a₁ ∧ c u₂ = some a₂ ∧ c u₃ = some a₃ ∧ c w = none ∧ c z = some a₄)

lemma isSafeVertex_of_isSome {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {v : Fin 4 × Fin n}
    (h : (c v).isSome) : IsSafeVertex c v := Or.inl h
lemma isSafeVertex_of_row_border {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) {v : Fin 4 × Fin n}
    (hr : v.1 = 0 ∨ v.1 = 3) : IsSafeVertex c v :=
  Or.inr (Or.inl (degree_pathGraph_four_boxProd_pathGraph_le_three_of_border
    (hr.elim Or.inl (Or.inr ∘ Or.inl))))
lemma isSafeVertex_of_col_border {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) {v : Fin 4 × Fin n}
    (hj : v.2.val = 0 ∨ v.2.val + 1 = n) : IsSafeVertex c v :=
  Or.inr (Or.inl (degree_pathGraph_four_boxProd_pathGraph_le_three_of_border (Or.inr (Or.inr hj))))
lemma isSafeVertex_of_two_same_color {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {v u₁ u₂ : Fin 4 × Fin n} {a : Fin 4} (hne : u₁ ≠ u₂)
    (h₁ : (pathGraph 4 □ pathGraph n).Adj v u₁) (h₂ : (pathGraph 4 □ pathGraph n).Adj v u₂)
    (hc₁ : c u₁ = some a) (hc₂ : c u₂ = some a) : IsSafeVertex c v :=
  Or.inr (Or.inr (Or.inl ⟨u₁, u₂, a, hne, h₁, h₂, hc₁, hc₂⟩))
lemma isSafeVertex_of_cond_d {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {v u₁ u₂ u₃ w z : Fin 4 × Fin n} {a₁ a₂ a₃ a₄ : Fin 4}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h41 : a₄ ≠ a₁) (h42 : a₄ ≠ a₂) (h43 : a₄ ≠ a₃)
    (hu₁ : (pathGraph 4 □ pathGraph n).Adj v u₁) (hu₂ : (pathGraph 4 □ pathGraph n).Adj v u₂)
    (hu₃ : (pathGraph 4 □ pathGraph n).Adj v u₃) (hw : (pathGraph 4 □ pathGraph n).Adj v w)
    (hz : (pathGraph 4 □ pathGraph n).Adj w z) (hc₁ : c u₁ = some a₁) (hc₂ : c u₂ = some a₂)
    (hc₃ : c u₃ = some a₃) (hcw : c w = none) (hcz : c z = some a₄) : IsSafeVertex c v :=
  Or.inr (Or.inr (Or.inr ⟨u₁, u₂, u₃, w, z, a₁, a₂, a₃, a₄,
    h12, h13, h23, h41, h42, h43, hu₁, hu₂, hu₃, hw, hz, hc₁, hc₂, hc₃, hcw, hcz⟩))

private lemma card_biUnion_toFinset_le_card {α β : Type*} [DecidableEq β]
    (s : Finset α) (c : α → Option β) : (s.biUnion fun u ↦ (c u).toFinset).card ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hx]
    refine (Finset.card_union_le _ _).trans ?_
    have hcx : (c x).toFinset.card ≤ 1 := by cases c x <;> simp
    omega

private lemma card_biUnion_erase_le_three {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (v w : Fin 4 × Fin n) (hw : (pathGraph 4 □ pathGraph n).Adj v w) :
    ((((pathGraph 4 □ pathGraph n).neighborFinset v).erase w).biUnion
      fun u ↦ (c u).toFinset).card ≤ 3 := by
  have h1 := card_biUnion_toFinset_le_card
    (((pathGraph 4 □ pathGraph n).neighborFinset v).erase w) c
  have h2 : (((pathGraph 4 □ pathGraph n).neighborFinset v).erase w).card =
      (pathGraph 4 □ pathGraph n).degree v - 1 := by
    rw [Finset.card_erase_of_mem (((pathGraph 4 □ pathGraph n).mem_neighborFinset v w).mpr hw),
      (pathGraph 4 □ pathGraph n).card_neighborFinset_eq_degree]
  have h3 := degree_pathGraph_four_boxProd_pathGraph_le_four n v; omega

/-- Any uncolored vertex of $P_4 \square P_n$ with at least one uncolored neighbor admits a legal
color move in `Fin 4`. -/
lemma exists_isLegalColorMove_of_exists_adj_none {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {v : Fin 4 × Fin n} (hv : c v = none)
    (huncol : ∃ u, (pathGraph 4 □ pathGraph n).Adj v u ∧ c u = none) :
    ∃ a : Fin 4, (pathGraph 4 □ pathGraph n).IsLegalColorMove c v a := by
  let G := pathGraph 4 □ pathGraph n; obtain ⟨w, hvw, hcw⟩ := huncol
  refine exists_isLegalColorMove_of_card_lt G hv (Nat.lt_succ_of_le ?_)
  have hsub : (G.neighborFinset v).biUnion (fun u ↦ (c u).toFinset) ⊆
      ((G.neighborFinset v).erase w).biUnion (fun u ↦ (c u).toFinset) := fun a ha ↦ by
    obtain ⟨u, hu, hua⟩ := Finset.mem_biUnion.mp ha
    have huw : u ≠ w := fun h ↦ by subst h; simp [hcw] at hua
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hua⟩
  exact (Finset.card_le_card hsub).trans (card_biUnion_erase_le_three c v w hvw)

/-- Every uncolored safe vertex of $P_4 \square P_n$ admits a legal color move in `Fin 4`. -/
lemma IsSafeVertex.exists_isLegalColorMove {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {v : Fin 4 × Fin n} (hv : c v = none) (hsafe : IsSafeVertex c v) :
    ∃ a : Fin 4, (pathGraph 4 □ pathGraph n).IsLegalColorMove c v a := by
  let G := pathGraph 4 □ pathGraph n
  rcases hsafe with hsome | hdeg | ⟨u₁, u₂, a, hne, hu₁, hu₂, hc₁, hc₂⟩ |
    ⟨u₁, u₂, u₃, w, _z, a₁, a₂, a₃, a₄, h12, h13, h23, h41, h42, h43,
      hu₁, hu₂, hu₃, hw, _hz, hc₁, hc₂, hc₃, hcw, _hcz⟩
  · rw [hv] at hsome; simp at hsome
  · exact exists_isLegalColorMove_of_degree_lt G hv (Nat.lt_succ_of_le hdeg)
  · refine exists_isLegalColorMove_of_card_lt G hv (Nat.lt_succ_of_le ?_)
    have hsub : (G.neighborFinset v).biUnion (fun u ↦ (c u).toFinset) ⊆
        ((G.neighborFinset v).erase u₂).biUnion (fun u ↦ (c u).toFinset) := fun b hb ↦ by
      obtain ⟨u, hu, hub⟩ := Finset.mem_biUnion.mp hb
      by_cases huu₂ : u = u₂
      · subst huu₂; rw [hc₂] at hub
        exact Finset.mem_biUnion.mpr ⟨u₁,
          Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset v u₁).mpr hu₁⟩, by rwa [hc₁]⟩
      · exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨huu₂, hu⟩, hub⟩
    exact (Finset.card_le_card hsub).trans (card_biUnion_erase_le_three c v u₂ hu₂)
  · refine ⟨a₄, hv, fun u hvu ↦ ?_⟩
    have h12' : u₁ ≠ u₂ := fun h ↦ h12 (Option.some.inj (hc₁.symm.trans (h ▸ hc₂)))
    have h13' : u₁ ≠ u₃ := fun h ↦ h13 (Option.some.inj (hc₁.symm.trans (h ▸ hc₃)))
    have h23' : u₂ ≠ u₃ := fun h ↦ h23 (Option.some.inj (hc₂.symm.trans (h ▸ hc₃)))
    have h1w : u₁ ≠ w := fun h ↦ by rw [h, hcw] at hc₁; cases hc₁
    have h2w : u₂ ≠ w := fun h ↦ by rw [h, hcw] at hc₂; cases hc₂
    have h3w : u₃ ≠ w := fun h ↦ by rw [h, hcw] at hc₃; cases hc₃
    let S : Finset (Fin 4 × Fin n) := {u₁, u₂, u₃, w}
    have hS_sub : S ⊆ G.neighborFinset v := fun x hx ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [G.mem_neighborFinset]; rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hS_card : S.card = 4 := by simp [S, h12', h13', h23', h1w, h2w, h3w]
    have hN_card : (G.neighborFinset v).card ≤ 4 :=
      (G.card_neighborFinset_eq_degree v).symm ▸ degree_pathGraph_four_boxProd_pathGraph_le_four n v
    have hu_mem : u ∈ S :=
      (Finset.eq_of_subset_of_card_le hS_sub (by omega)) ▸ (G.mem_neighborFinset v u).mpr hvu
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu_mem
    rcases hu_mem with rfl | rfl | rfl | rfl <;>
      simp [hc₁, hc₂, hc₃, hcw, h41.symm, h42.symm, h43.symm]

/-- Safeness is monotone along proper extensions of a partial $4$-coloring. -/
lemma IsSafeVertex.mono {n : ℕ} {c₀ c₁ : Fin 4 × Fin n → Option (Fin 4)} {v : Fin 4 × Fin n}
    (hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₁)
    (hext : ∀ u a, c₀ u = some a → c₁ u = some a) (hsafe : IsSafeVertex c₀ v) :
    IsSafeVertex c₁ v := by
  rcases hsafe with hsome | hdeg | ⟨u₁, u₂, a, hne, hu₁, hu₂, h0₁, h0₂⟩ |
    ⟨u₁, u₂, u₃, w, z, a₁, a₂, a₃, a₄, h12, h13, h23, h41, h42, h43,
      hu₁, hu₂, hu₃, hw, hz, h0₁, h0₂, h0₃, hcw, hcz⟩
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
    exact isSafeVertex_of_isSome (by simp [hext v a ha])
  · exact Or.inr (Or.inl hdeg)
  · exact isSafeVertex_of_two_same_color hne hu₁ hu₂ (hext u₁ a h0₁) (hext u₂ a h0₂)
  · cases hcw₁ : c₁ w with
    | none =>
      exact isSafeVertex_of_cond_d h12 h13 h23 h41 h42 h43 hu₁ hu₂ hu₃ hw hz
        (hext u₁ a₁ h0₁) (hext u₂ a₂ h0₂) (hext u₃ a₃ h0₃) hcw₁ (hext z a₄ hcz)
    | some b =>
      have hb_ne_a₄ : b ≠ a₄ := fun h ↦ hc₁ hz a₄ (h ▸ hcw₁) (hext z a₄ hcz)
      have hb_cases : b = a₁ ∨ b = a₂ ∨ b = a₃ := by
        by_contra! h
        obtain ⟨x, _, _, _, huniq⟩ := exists_fourth_color h12 h13 h23
        exact hb_ne_a₄ ((huniq b h.1 h.2.1 h.2.2).trans (huniq a₄ h41 h42 h43).symm)
      rcases hb_cases with rfl | rfl | rfl
      · exact isSafeVertex_of_two_same_color (fun h ↦ by rw [h, hcw] at h0₁; cases h0₁)
          hu₁ hw (hext u₁ b h0₁) hcw₁
      · exact isSafeVertex_of_two_same_color (fun h ↦ by rw [h, hcw] at h0₂; cases h0₂)
          hu₂ hw (hext u₂ b h0₂) hcw₁
      · exact isSafeVertex_of_two_same_color (fun h ↦ by rw [h, hcw] at h0₃; cases h0₃)
          hu₃ hw (hext u₃ b h0₃) hcw₁

private lemma adj_col_dist_le_one {n : ℕ} {x y : Fin 4 × Fin n}
    (h : (pathGraph 4 □ pathGraph n).Adj x y) :
    -1 ≤ (y.2 : ℤ) - (x.2 : ℤ) ∧ (y.2 : ℤ) - (x.2 : ℤ) ≤ 1 := by
  rcases boxProd_adj.mp h with ⟨_, heq⟩ | ⟨hj, _⟩
  · rw [heq]; omega
  · rcases pathGraph_adj.mp hj with h1 | h2 <;> omega

lemma IsSafeVertex.of_eq_on_cols {n : ℕ} {c₁ c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {v : Fin 4 × Fin n}
    (hc : ∀ (r : Fin 4) (k : ℤ), -2 ≤ k - (v.2 : ℤ) ∧ k - (v.2 : ℤ) ≤ 2 →
      colAt c₁ r k = colAt c₂ r k)
    (h : IsSafeVertex c₁ v) : IsSafeVertex c₂ v := by
  have heq_at : ∀ u : Fin 4 × Fin n,
      -2 ≤ (u.2 : ℤ) - (v.2 : ℤ) ∧ (u.2 : ℤ) - (v.2 : ℤ) ≤ 2 → c₂ u = c₁ u :=
    fun u hu ↦ by simpa using (hc u.1 u.2 hu).symm
  rcases h with hsome | hdeg | ⟨u₁, u₂, a, hne, hu₁, hu₂, h1, h2⟩ |
    ⟨u₁, u₂, u₃, w, z, a₁, a₂, a₃, a₄, h12, h13, h23, h41, h42, h43,
      hu₁, hu₂, hu₃, hw, hz, h1, h2, h3, hcw, hcz⟩
  · rw [← heq_at v (by omega)] at hsome; exact isSafeVertex_of_isSome hsome
  · exact Or.inr (Or.inl hdeg)
  · have d1 := adj_col_dist_le_one hu₁; have d2 := adj_col_dist_le_one hu₂
    exact isSafeVertex_of_two_same_color hne hu₁ hu₂
      (heq_at u₁ (by omega) ▸ h1) (heq_at u₂ (by omega) ▸ h2)
  · have d1 := adj_col_dist_le_one hu₁; have d2 := adj_col_dist_le_one hu₂
    have d3 := adj_col_dist_le_one hu₃; have dw := adj_col_dist_le_one hw
    have dz := adj_col_dist_le_one hz
    exact isSafeVertex_of_cond_d h12 h13 h23 h41 h42 h43 hu₁ hu₂ hu₃ hw hz
      (heq_at u₁ (by omega) ▸ h1) (heq_at u₂ (by omega) ▸ h2) (heq_at u₃ (by omega) ▸ h3)
      (heq_at w (by omega) ▸ hcw) (heq_at z (by omega) ▸ hcz)

/-- Assignment of pairs of safe uncolored neighbor doctors `(d₁, d₂)` to unsafe patient vertices
on $P_4 \square P_n$. -/
abbrev DoctorMap (n : ℕ) := (Fin 4 × Fin n) → Option ((Fin 4 × Fin n) × (Fin 4 × Fin n))

/-- Vertex `d` is a **doctor** in `docs` if some patient `p` has `d` as one of its two assigned
doctors. -/
def IsDoctor {n : ℕ} (docs : DoctorMap n) (d : Fin 4 × Fin n) : Prop :=
  ∃ p d₁ d₂, docs p = some (d₁, d₂) ∧ (d = d₁ ∨ d = d₂)

/-- Vertex `v` is **sound** under `docs` if it has an assigned pair of doctors. -/
def IsSoundVertex {n : ℕ} (docs : DoctorMap n) (v : Fin 4 × Fin n) : Prop := (docs v).isSome

@[simp] lemma isSoundVertex_iff {n : ℕ} (docs : DoctorMap n) (v : Fin 4 × Fin n) :
    IsSoundVertex docs v ↔ (docs v).isSome := Iff.rfl

/-- Well-formedness invariant for a `DoctorMap`: every patient `p` is unsafe and assigned two
distinct uncolored safe neighbors `(d₁, d₂)`, and each doctor serves at most one patient. -/
def ValidDoctorMap {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n) : Prop :=
  (∀ p d₁ d₂, docs p = some (d₁, d₂) → ¬ IsSafeVertex c p ∧ d₁ ≠ d₂ ∧
    (pathGraph 4 □ pathGraph n).Adj p d₁ ∧ (pathGraph 4 □ pathGraph n).Adj p d₂ ∧
    c d₁ = none ∧ c d₂ = none ∧ IsSafeVertex c d₁ ∧ IsSafeVertex c d₂) ∧
  (∀ p₁ p₂ d₁ d₂ d₁' d₂', docs p₁ = some (d₁, d₂) → docs p₂ = some (d₁', d₂') →
    (d₁ = d₁' ∨ d₁ = d₂' ∨ d₂ = d₁' ∨ d₂ = d₂') → p₁ = p₂)

lemma validDoctorMap_empty {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) :
    ValidDoctorMap c (fun _ ↦ none) := by simp [ValidDoctorMap]

lemma ValidDoctorMap.not_isDoctor_of_isSome {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} (hv : ValidDoctorMap c docs) {d : Fin 4 × Fin n}
    (hd : (c d).isSome) : ¬ IsDoctor docs d := by
  rintro ⟨p, d₁, d₂, hp, rfl | rfl⟩
  · rw [(hv.1 p d d₂ hp).2.2.2.2.1] at hd; simp at hd
  · rw [(hv.1 p d₁ d hp).2.2.2.2.2.1] at hd; simp at hd

/-- Prunes doctor assignments for patients that have become safe under `c`. -/
noncomputable def cleanDocs {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (docs : DoctorMap n) : DoctorMap n := by
  classical exact fun p ↦ if IsSafeVertex c p then none else docs p

lemma cleanDocs_eq_some_iff {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n)
    (p d₁ d₂ : Fin 4 × Fin n) :
    cleanDocs c docs p = some (d₁, d₂) ↔ ¬ IsSafeVertex c p ∧ docs p = some (d₁, d₂) := by
  classical simp only [cleanDocs]; split_ifs with h <;> simp [h]

lemma isDoctor_cleanDocs_imp {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {d : Fin 4 × Fin n} (h : IsDoctor (cleanDocs c docs) d) : IsDoctor docs d :=
  let ⟨p, d₁, d₂, hp, hd⟩ := h; ⟨p, d₁, d₂, ((cleanDocs_eq_some_iff c docs p d₁ d₂).mp hp).2, hd⟩

/-- Cleaning `docs` along a proper extension `c₁` of `c₀` preserves `ValidDoctorMap` whenever no
remaining unsafe patient had one of its doctors colored. -/
lemma validDoctorMap_cleanDocs_of_extend {n : ℕ} {c₀ c₁ : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} (hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₁)
    (hext : ∀ u a, c₀ u = some a → c₁ u = some a) (hvalid : ValidDoctorMap c₀ docs)
    (huncol : ∀ p d₁ d₂, docs p = some (d₁, d₂) → ¬ IsSafeVertex c₁ p →
      c₁ d₁ = none ∧ c₁ d₂ = none) :
    ValidDoctorMap c₁ (cleanDocs c₁ docs) := by
  refine ⟨fun p d₁ d₂ hp ↦ ?_, fun p₁ p₂ d₁ d₂ d₁' d₂' hp₁ hp₂ hsh ↦ ?_⟩
  · obtain ⟨hnsafe, hdocs⟩ := (cleanDocs_eq_some_iff c₁ docs p d₁ d₂).mp hp
    obtain ⟨_, hne, hadj₁, hadj₂, _, _, hs₁, hs₂⟩ := hvalid.1 p d₁ d₂ hdocs
    obtain ⟨hu₁, hu₂⟩ := huncol p d₁ d₂ hdocs hnsafe
    exact ⟨hnsafe, hne, hadj₁, hadj₂, hu₁, hu₂, hs₁.mono hc₁ hext, hs₂.mono hc₁ hext⟩
  · exact hvalid.2 p₁ p₂ d₁ d₂ d₁' d₂' ((cleanDocs_eq_some_iff c₁ docs p₁ d₁ d₂).mp hp₁).2
      ((cleanDocs_eq_some_iff c₁ docs p₂ d₁' d₂').mp hp₂).2 hsh

lemma validDoctorMap_update_none {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (hvalid : ValidDoctorMap c docs) (p : Fin 4 × Fin n) :
    ValidDoctorMap c (Function.update docs p none) := by
  refine ⟨fun q d₁ d₂ hq ↦ ?_, fun p₁ p₂ d₁ d₂ d₁' d₂' hp₁ hp₂ hsh ↦ ?_⟩
  · by_cases hqp : q = p; · subst hqp; simp at hq
    · rw [Function.update_of_ne hqp] at hq; exact hvalid.1 q d₁ d₂ hq
  · have h1 : p₁ ≠ p := fun h ↦ by subst h; simp at hp₁
    have h2 : p₂ ≠ p := fun h ↦ by subst h; simp at hp₂
    rw [Function.update_of_ne h1] at hp₁; rw [Function.update_of_ne h2] at hp₂
    exact hvalid.2 p₁ p₂ d₁ d₂ d₁' d₂' hp₁ hp₂ hsh

lemma isDoctor_update_none_imp {n : ℕ} {docs : DoctorMap n} {p d : Fin 4 × Fin n}
    (h : IsDoctor (Function.update docs p none) d) : IsDoctor docs d := by
  obtain ⟨q, d₁, d₂, hq, hd⟩ := h; by_cases hqp : q = p; · subst hqp; simp at hq
  · rw [Function.update_of_ne hqp] at hq; exact ⟨q, d₁, d₂, hq, hd⟩

/-- Assigning two distinct uncolored safe neighbor doctors `(d₁, d₂)` to an unsafe patient `p`
preserves `ValidDoctorMap` when neither `d₁` nor `d₂` is a doctor of any other patient `q ≠ p`. -/
lemma validDoctorMap_update_some {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {p d₁ d₂ : Fin 4 × Fin n} (hvalid : ValidDoctorMap c docs) (hp : ¬ IsSafeVertex c p)
    (hne : d₁ ≠ d₂) (hadj₁ : (pathGraph 4 □ pathGraph n).Adj p d₁)
    (hadj₂ : (pathGraph 4 □ pathGraph n).Adj p d₂) (hc₁ : c d₁ = none) (hc₂ : c d₂ = none)
    (hsafe₁ : IsSafeVertex c d₁) (hsafe₂ : IsSafeVertex c d₂)
    (hfresh₁ : ¬ IsDoctor (Function.update docs p none) d₁)
    (hfresh₂ : ¬ IsDoctor (Function.update docs p none) d₂) :
    ValidDoctorMap c (Function.update docs p (some (d₁, d₂))) := by
  refine ⟨fun q x y hq ↦ ?_, fun p₁ p₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hsh ↦ ?_⟩
  · by_cases hqp : q = p
    · subst hqp; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩; exact ⟨hp, hne, hadj₁, hadj₂, hc₁, hc₂, hsafe₁, hsafe₂⟩
    · rw [Function.update_of_ne hqp] at hq; exact hvalid.1 q x y hq
  · by_cases h1 : p₁ = p <;> by_cases h2 : p₂ = p
    · exact h1.trans h2.symm
    · subst h1; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hp₁
      rcases hp₁ with ⟨rfl, rfl⟩; rw [Function.update_of_ne h2] at hp₂
      have hp₂' : Function.update docs p₁ none p₂ = some (x₂, y₂) := by
        rwa [Function.update_of_ne h2]
      rcases hsh with rfl | rfl | rfl | rfl
      exacts [False.elim (hfresh₁ ⟨p₂, d₁, y₂, hp₂', Or.inl rfl⟩),
        False.elim (hfresh₁ ⟨p₂, x₂, d₁, hp₂', Or.inr rfl⟩),
        False.elim (hfresh₂ ⟨p₂, d₂, y₂, hp₂', Or.inl rfl⟩),
        False.elim (hfresh₂ ⟨p₂, x₂, d₂, hp₂', Or.inr rfl⟩)]
    · subst h2; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hp₂
      rcases hp₂ with ⟨rfl, rfl⟩; rw [Function.update_of_ne h1] at hp₁
      have hp₁' : Function.update docs p₂ none p₁ = some (x₁, y₁) := by
        rwa [Function.update_of_ne h1]
      rcases hsh with rfl | rfl | rfl | rfl
      exacts [False.elim (hfresh₁ ⟨p₁, x₁, y₁, hp₁', Or.inl rfl⟩),
        False.elim (hfresh₂ ⟨p₁, x₁, y₁, hp₁', Or.inl rfl⟩),
        False.elim (hfresh₁ ⟨p₁, x₁, y₁, hp₁', Or.inr rfl⟩),
        False.elim (hfresh₂ ⟨p₁, x₁, y₁, hp₁', Or.inr rfl⟩)]
    · rw [Function.update_of_ne h1] at hp₁; rw [Function.update_of_ne h2] at hp₂
      exact hvalid.2 p₁ p₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hsh

end SafeAndSound

/-! ### 3. The Seven Special Configurations and Sick Vertices -/

section SpecialConfigurations

/-- Tag identifying the seven special configurations $\Delta, \Delta', \Delta'_2, \Lambda,
\Lambda_2, \Lambda', \Lambda'_2$. -/
inductive SpecialKind | D | DP | DP2 | L | L2 | LP | LP2 deriving DecidableEq

/-- Descriptor of an active special configuration anchored at column `col`, with horizontal-axis
reflection flag `hflip` and vertical-axis orientation `isRight` (used by `DP` and `DP2`). -/
structure SpecialConfig where
  /-- Which of the seven special configuration shapes this descriptor represents. -/
  kind : SpecialKind
  /-- Anchor column index $j$. -/
  col : ℕ
  /-- Horizontal-axis symmetry flag (`false` matches Figure 3 orientation). -/
  hflip : Bool
  /-- Vertical-axis orientation flag (`true` faces right, used by `DP` and `DP2`). -/
  isRight : Bool := true
  deriving DecidableEq

/-- Coordinate `(r, j') : Fin 4 × ℤ` of the unique **sick** vertex of `sp`. -/
def SpecialConfig.sickCoord (sp : SpecialConfig) : Fin 4 × ℤ :=
  match sp.kind with
  | .D => (flipRow sp.hflip 2, (sp.col : ℤ) + 1)
  | .DP => (flipRow sp.hflip 2, (sp.col : ℤ) + 2 * stepDir sp.isRight)
  | .DP2 => (flipRow sp.hflip 1, (sp.col : ℤ) + stepDir sp.isRight)
  | .L | .L2 | .LP | .LP2 => (flipRow sp.hflip 2, (sp.col : ℤ) - 1)

lemma SpecialConfig.sickCoord_of_D {sp : SpecialConfig} (h : sp.kind = .D) :
    sp.sickCoord = (flipRow sp.hflip 2, (sp.col : ℤ) + 1) := by simp [sickCoord, h]
lemma SpecialConfig.sickCoord_of_DP {sp : SpecialConfig} (h : sp.kind = .DP) :
    sp.sickCoord = (flipRow sp.hflip 2, (sp.col : ℤ) + 2 * stepDir sp.isRight) := by
  simp [sickCoord, h]
lemma SpecialConfig.sickCoord_of_DP2 {sp : SpecialConfig} (h : sp.kind = .DP2) :
    sp.sickCoord = (flipRow sp.hflip 1, (sp.col : ℤ) + stepDir sp.isRight) := by
  simp [sickCoord, h]
lemma SpecialConfig.sickCoord_of_L {sp : SpecialConfig} (h : sp.kind = .L) :
    sp.sickCoord = (flipRow sp.hflip 2, (sp.col : ℤ) - 1) := by simp [sickCoord, h]
lemma SpecialConfig.sickCoord_of_L2 {sp : SpecialConfig} (h : sp.kind = .L2) :
    sp.sickCoord = (flipRow sp.hflip 2, (sp.col : ℤ) - 1) := by simp [sickCoord, h]
lemma SpecialConfig.sickCoord_of_LP {sp : SpecialConfig} (h : sp.kind = .LP) :
    sp.sickCoord = (flipRow sp.hflip 2, (sp.col : ℤ) - 1) := by simp [sickCoord, h]
lemma SpecialConfig.sickCoord_of_LP2 {sp : SpecialConfig} (h : sp.kind = .LP2) :
    sp.sickCoord = (flipRow sp.hflip 2, (sp.col : ℤ) - 1) := by simp [sickCoord, h]

/-- Validity of a `SpecialConfig` descriptor `sp` on `(c, docs)` (Figure 3 of
`arXiv:2412.17668v1`). -/
def SpecialConfig.Valid {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n)
    (sp : SpecialConfig) : Prop :=
  let r0 := flipRow sp.hflip 0; let r1 := flipRow sp.hflip 1
  let r2 := flipRow sp.hflip 2; let r3 := flipRow sp.hflip 3
  let j : ℤ := sp.col; let d := stepDir sp.isRight
  match sp.kind with
  | .D =>
    ∃ _hb : sp.col + 3 < n, ∃ a b : Fin 4, a ≠ b ∧
      colAt c r0 j = some a ∧ colAt c r2 j = some a ∧
      colAt c r0 (j + 1) = none ∧ colAt c r1 (j + 1) = some b ∧
      colAt c r2 (j + 1) = none ∧ colAt c r3 (j + 1) = none ∧
      colAt c r0 (j + 2) = none ∧ colAt c r1 (j + 2) = some a ∧
      colAt c r2 (j + 2) = none ∧ colAt c r3 (j + 2) = some a ∧ ColEmpty c (j + 3) ∧
      ¬ IsDoctor docs (r0, ⟨sp.col + 2, by omega⟩) ∧ ¬ IsDoctor docs (r2, ⟨sp.col + 2, by omega⟩)
  | .DP =>
    ∃ hb : 0 ≤ j - d ∧ j - d < n ∧ 0 ≤ j + 3 * d ∧ j + 3 * d < n, ∃ a : Fin 4,
      let jPrev : Fin n := ⟨(j - d).toNat, by dsimp only [j, d] at hb ⊢; omega⟩
      let j0 : Fin n := ⟨sp.col, by
        cases sp.isRight <;> dsimp only [j, d, stepDir] at hb ⊢ <;> omega⟩
      let j1 : Fin n := ⟨(j + d).toNat, by
        cases sp.isRight <;> dsimp only [j, d, stepDir] at hb ⊢ <;> omega⟩
      let j2 : Fin n := ⟨(j + 2 * d).toNat, by
        cases sp.isRight <;> dsimp only [j, d, stepDir] at hb ⊢ <;> omega⟩
      colAt c r2 (j - d) = some a ∧ colAt c r1 (j - d) = none ∧ IsSafeVertex c (r1, jPrev) ∧
      colAt c r0 j = some a ∧ colAt c r3 j = some a ∧ colAt c r1 j = none ∧ colAt c r2 j = none ∧
      colAt c r0 (j + d) = none ∧ colAt c r1 (j + d) = none ∧
      colAt c r2 (j + d) = some a ∧ colAt c r3 (j + d) = none ∧
      colAt c r0 (j + 2 * d) = some a ∧ colAt c r1 (j + 2 * d) = none ∧
      colAt c r2 (j + 2 * d) = none ∧ colAt c r3 (j + 2 * d) = none ∧
      colAt c r1 (j + 3 * d) = some a ∧
      (docs (r1, j0) = some ((r1, jPrev), (r2, j0)) ∨
        docs (r1, j0) = some ((r2, j0), (r1, jPrev))) ∧
      (docs (r1, j1) = some ((r0, j1), (r1, j2)) ∨ docs (r1, j1) = some ((r1, j2), (r0, j1)))
  | .DP2 =>
    ∃ hb : 0 ≤ j - d ∧ j - d < n ∧ 0 ≤ j + 2 * d ∧ j + 2 * d < n, ∃ a b : Fin 4,
      let jPrev : Fin n := ⟨(j - d).toNat, by dsimp only [j, d] at hb ⊢; omega⟩
      let j0 : Fin n := ⟨sp.col, by
        cases sp.isRight <;> dsimp only [j, d, stepDir] at hb ⊢ <;> omega⟩
      a ≠ b ∧ colAt c r2 (j - d) = some a ∧ colAt c r1 (j - d) = none ∧ IsSafeVertex c (r1, jPrev) ∧
      colAt c r0 j = some a ∧ colAt c r3 j = some a ∧ colAt c r1 j = none ∧ colAt c r2 j = none ∧
      colAt c r0 (j + d) = none ∧ colAt c r1 (j + d) = none ∧
      colAt c r2 (j + d) = some a ∧ colAt c r3 (j + d) = none ∧
      colAt c r0 (j + 2 * d) = some a ∧ colAt c r1 (j + 2 * d) = some b ∧
      (docs (r1, j0) = some ((r1, jPrev), (r2, j0)) ∨
        docs (r1, j0) = some ((r2, j0), (r1, jPrev)))
  | .L =>
    ∃ _hb : 2 ≤ sp.col ∧ sp.col + 1 < n, ∃ a b : Fin 4,
      a ≠ b ∧ colAt c r0 j = some a ∧ colAt c r2 j = some a ∧ colAt c r3 j = some b ∧
      colAt c r1 j = none ∧ ColEmpty c (j - 1) ∧
      colAt c r1 (j - 2) = some a ∧ colAt c r3 (j - 2) = some a ∧
      ¬ IsDoctor docs (r1, ⟨sp.col, by omega⟩) ∧ ¬ IsDoctor docs (r0, ⟨sp.col - 2, by omega⟩) ∧
      ¬ IsDoctor docs (r2, ⟨sp.col - 2, by omega⟩) ∧
      colAt c r0 (j - 2) = none ∧ colAt c r2 (j - 2) = none ∧
      (∃ e : Fin 4, e ≠ b ∧ colAt c r1 (j + 1) = some e)
  | .L2 =>
    ∃ _hb : 3 ≤ sp.col ∧ sp.col + 1 < n, ∃ a b : Fin 4,
      a ≠ b ∧ colAt c r0 j = some a ∧ colAt c r2 j = some a ∧ colAt c r3 j = some b ∧
      colAt c r1 j = none ∧ ColEmpty c (j - 1) ∧
      colAt c r1 (j - 2) = some a ∧ colAt c r3 (j - 2) = some a ∧
      ¬ IsDoctor docs (r1, ⟨sp.col, by omega⟩) ∧ ¬ IsDoctor docs (r0, ⟨sp.col - 2, by omega⟩) ∧
      ¬ IsDoctor docs (r2, ⟨sp.col - 2, by omega⟩) ∧ ¬ ColEmpty c (j - 3) ∧
      ((colAt c r0 (j - 2) = none ∧ ∃ e : Fin 4, e ≠ a ∧ colAt c r2 (j - 2) = some e) ∨
        (colAt c r2 (j - 2) = none ∧ ∃ e : Fin 4, e ≠ a ∧ colAt c r0 (j - 2) = some e)) ∧
      (∃ e : Fin 4, e ≠ b ∧ colAt c r1 (j + 1) = some e)
  | .LP =>
    ∃ _hb : 2 ≤ sp.col ∧ sp.col + 2 < n, ∃ a b : Fin 4,
      let j1 : Fin n := ⟨sp.col + 1, by omega⟩
      a ≠ b ∧ colAt c r0 j = some a ∧ colAt c r2 j = some a ∧ colAt c r3 j = some b ∧
      colAt c r1 j = none ∧ ColEmpty c (j - 1) ∧
      colAt c r1 (j - 2) = some a ∧ colAt c r3 (j - 2) = some a ∧
      ¬ IsDoctor docs (r1, ⟨sp.col, by omega⟩) ∧ ¬ IsDoctor docs (r0, ⟨sp.col - 2, by omega⟩) ∧
      ¬ IsDoctor docs (r2, ⟨sp.col - 2, by omega⟩) ∧
      colAt c r0 (j - 2) = none ∧ colAt c r2 (j - 2) = none ∧
      colAt c r0 (j + 1) = none ∧ colAt c r1 (j + 1) = none ∧
      colAt c r2 (j + 1) = none ∧ colAt c r3 (j + 1) = some a ∧
      IsSafeVertex c (r2, ⟨sp.col + 2, by omega⟩) ∧
      (docs (r1, j1) = some ((r0, j1), (r2, j1)) ∨ docs (r1, j1) = some ((r2, j1), (r0, j1)))
  | .LP2 =>
    ∃ _hb : 3 ≤ sp.col ∧ sp.col + 2 < n, ∃ a b : Fin 4,
      let j1 : Fin n := ⟨sp.col + 1, by omega⟩
      a ≠ b ∧ colAt c r0 j = some a ∧ colAt c r2 j = some a ∧ colAt c r3 j = some b ∧
      colAt c r1 j = none ∧ ColEmpty c (j - 1) ∧
      colAt c r1 (j - 2) = some a ∧ colAt c r3 (j - 2) = some a ∧
      ¬ IsDoctor docs (r1, ⟨sp.col, by omega⟩) ∧ ¬ IsDoctor docs (r0, ⟨sp.col - 2, by omega⟩) ∧
      ¬ IsDoctor docs (r2, ⟨sp.col - 2, by omega⟩) ∧ ¬ ColEmpty c (j - 3) ∧
      ((colAt c r0 (j - 2) = none ∧ ∃ e : Fin 4, e ≠ a ∧ colAt c r2 (j - 2) = some e) ∨
        (colAt c r2 (j - 2) = none ∧ ∃ e : Fin 4, e ≠ a ∧ colAt c r0 (j - 2) = some e)) ∧
      colAt c r0 (j + 1) = none ∧ colAt c r1 (j + 1) = none ∧
      colAt c r2 (j + 1) = none ∧ colAt c r3 (j + 1) = some a ∧
      IsSafeVertex c (r2, ⟨sp.col + 2, by omega⟩) ∧
      (docs (r1, j1) = some ((r0, j1), (r2, j1)) ∨ docs (r1, j1) = some ((r2, j1), (r0, j1)))

lemma SpecialConfig.valid_D_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {sp : SpecialConfig} (hk : sp.kind = .D) :
    sp.Valid c docs ↔
      ∃ _hb : sp.col + 3 < n, ∃ a b : Fin 4, a ≠ b ∧
        colAt c (flipRow sp.hflip 0) sp.col = some a ∧
        colAt c (flipRow sp.hflip 2) sp.col = some a ∧
        colAt c (flipRow sp.hflip 0) ((sp.col : ℤ) + 1) = none ∧
        colAt c (flipRow sp.hflip 1) ((sp.col : ℤ) + 1) = some b ∧
        colAt c (flipRow sp.hflip 2) ((sp.col : ℤ) + 1) = none ∧
        colAt c (flipRow sp.hflip 3) ((sp.col : ℤ) + 1) = none ∧
        colAt c (flipRow sp.hflip 0) ((sp.col : ℤ) + 2) = none ∧
        colAt c (flipRow sp.hflip 1) ((sp.col : ℤ) + 2) = some a ∧
        colAt c (flipRow sp.hflip 2) ((sp.col : ℤ) + 2) = none ∧
        colAt c (flipRow sp.hflip 3) ((sp.col : ℤ) + 2) = some a ∧
        ColEmpty c ((sp.col : ℤ) + 3) ∧
        ¬ IsDoctor docs (flipRow sp.hflip 0, ⟨sp.col + 2, by omega⟩) ∧
        ¬ IsDoctor docs (flipRow sp.hflip 2, ⟨sp.col + 2, by omega⟩) := by
  simp [SpecialConfig.Valid, hk]

lemma SpecialConfig.valid_DP_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {sp : SpecialConfig} (hk : sp.kind = .DP) :
    sp.Valid c docs ↔
      let r0 := flipRow sp.hflip 0; let r1 := flipRow sp.hflip 1
      let r2 := flipRow sp.hflip 2; let r3 := flipRow sp.hflip 3
      let j : ℤ := sp.col; let d := stepDir sp.isRight
      ∃ hb : 0 ≤ j - d ∧ j - d < n ∧ 0 ≤ j + 3 * d ∧ j + 3 * d < n, ∃ a : Fin 4,
        let jPrev : Fin n := ⟨(j - d).toNat, by dsimp only [j, d] at hb ⊢; omega⟩
        let j0 : Fin n := ⟨sp.col, by
          cases sp.isRight <;> dsimp only [j, d, stepDir] at hb ⊢ <;> omega⟩
        let j1 : Fin n := ⟨(j + d).toNat, by
          cases sp.isRight <;> dsimp only [j, d, stepDir] at hb ⊢ <;> omega⟩
        let j2 : Fin n := ⟨(j + 2 * d).toNat, by
          cases sp.isRight <;> dsimp only [j, d, stepDir] at hb ⊢ <;> omega⟩
        colAt c r2 (j - d) = some a ∧ colAt c r1 (j - d) = none ∧ IsSafeVertex c (r1, jPrev) ∧
        colAt c r0 j = some a ∧ colAt c r3 j = some a ∧ colAt c r1 j = none ∧ colAt c r2 j = none ∧
        colAt c r0 (j + d) = none ∧ colAt c r1 (j + d) = none ∧
        colAt c r2 (j + d) = some a ∧ colAt c r3 (j + d) = none ∧
        colAt c r0 (j + 2 * d) = some a ∧ colAt c r1 (j + 2 * d) = none ∧
        colAt c r2 (j + 2 * d) = none ∧ colAt c r3 (j + 2 * d) = none ∧
        colAt c r1 (j + 3 * d) = some a ∧
        (docs (r1, j0) = some ((r1, jPrev), (r2, j0)) ∨
          docs (r1, j0) = some ((r2, j0), (r1, jPrev))) ∧
        (docs (r1, j1) = some ((r0, j1), (r1, j2)) ∨
          docs (r1, j1) = some ((r1, j2), (r0, j1))) := by
  simp [SpecialConfig.Valid, hk]

lemma SpecialConfig.valid_DP2_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {sp : SpecialConfig} (hk : sp.kind = .DP2) :
    sp.Valid c docs ↔
      let r0 := flipRow sp.hflip 0; let r1 := flipRow sp.hflip 1
      let r2 := flipRow sp.hflip 2; let r3 := flipRow sp.hflip 3
      let j : ℤ := sp.col; let d := stepDir sp.isRight
      ∃ hb : 0 ≤ j - d ∧ j - d < n ∧ 0 ≤ j + 2 * d ∧ j + 2 * d < n, ∃ a b : Fin 4,
        let jPrev : Fin n := ⟨(j - d).toNat, by dsimp only [j, d] at hb ⊢; omega⟩
        let j0 : Fin n := ⟨sp.col, by
          cases sp.isRight <;> dsimp only [j, d, stepDir] at hb ⊢ <;> omega⟩
        a ≠ b ∧ colAt c r2 (j - d) = some a ∧ colAt c r1 (j - d) = none ∧
        IsSafeVertex c (r1, jPrev) ∧
        colAt c r0 j = some a ∧ colAt c r3 j = some a ∧ colAt c r1 j = none ∧ colAt c r2 j = none ∧
        colAt c r0 (j + d) = none ∧ colAt c r1 (j + d) = none ∧
        colAt c r2 (j + d) = some a ∧ colAt c r3 (j + d) = none ∧
        colAt c r0 (j + 2 * d) = some a ∧ colAt c r1 (j + 2 * d) = some b ∧
        (docs (r1, j0) = some ((r1, jPrev), (r2, j0)) ∨
          docs (r1, j0) = some ((r2, j0), (r1, jPrev))) := by
  simp [SpecialConfig.Valid, hk]

lemma SpecialConfig.valid_L_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {sp : SpecialConfig} (hk : sp.kind = .L) :
    sp.Valid c docs ↔
      let r0 := flipRow sp.hflip 0; let r1 := flipRow sp.hflip 1
      let r2 := flipRow sp.hflip 2; let r3 := flipRow sp.hflip 3
      let j : ℤ := sp.col
      ∃ _hb : 2 ≤ sp.col ∧ sp.col + 1 < n, ∃ a b : Fin 4,
        a ≠ b ∧ colAt c r0 j = some a ∧ colAt c r2 j = some a ∧ colAt c r3 j = some b ∧
        colAt c r1 j = none ∧ ColEmpty c (j - 1) ∧
        colAt c r1 (j - 2) = some a ∧ colAt c r3 (j - 2) = some a ∧
        ¬ IsDoctor docs (r1, ⟨sp.col, by omega⟩) ∧ ¬ IsDoctor docs (r0, ⟨sp.col - 2, by omega⟩) ∧
        ¬ IsDoctor docs (r2, ⟨sp.col - 2, by omega⟩) ∧
        colAt c r0 (j - 2) = none ∧ colAt c r2 (j - 2) = none ∧
        (∃ e : Fin 4, e ≠ b ∧ colAt c r1 (j + 1) = some e) := by
  simp [SpecialConfig.Valid, hk]

lemma SpecialConfig.valid_L2_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {sp : SpecialConfig} (hk : sp.kind = .L2) :
    sp.Valid c docs ↔
      let r0 := flipRow sp.hflip 0; let r1 := flipRow sp.hflip 1
      let r2 := flipRow sp.hflip 2; let r3 := flipRow sp.hflip 3
      let j : ℤ := sp.col
      ∃ _hb : 3 ≤ sp.col ∧ sp.col + 1 < n, ∃ a b : Fin 4,
        a ≠ b ∧ colAt c r0 j = some a ∧ colAt c r2 j = some a ∧ colAt c r3 j = some b ∧
        colAt c r1 j = none ∧ ColEmpty c (j - 1) ∧
        colAt c r1 (j - 2) = some a ∧ colAt c r3 (j - 2) = some a ∧
        ¬ IsDoctor docs (r1, ⟨sp.col, by omega⟩) ∧ ¬ IsDoctor docs (r0, ⟨sp.col - 2, by omega⟩) ∧
        ¬ IsDoctor docs (r2, ⟨sp.col - 2, by omega⟩) ∧ ¬ ColEmpty c (j - 3) ∧
        ((colAt c r0 (j - 2) = none ∧ ∃ e : Fin 4, e ≠ a ∧ colAt c r2 (j - 2) = some e) ∨
          (colAt c r2 (j - 2) = none ∧ ∃ e : Fin 4, e ≠ a ∧ colAt c r0 (j - 2) = some e)) ∧
        (∃ e : Fin 4, e ≠ b ∧ colAt c r1 (j + 1) = some e) := by
  simp [SpecialConfig.Valid, hk]

lemma SpecialConfig.valid_LP_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {sp : SpecialConfig} (hk : sp.kind = .LP) :
    sp.Valid c docs ↔
      let r0 := flipRow sp.hflip 0; let r1 := flipRow sp.hflip 1
      let r2 := flipRow sp.hflip 2; let r3 := flipRow sp.hflip 3
      let j : ℤ := sp.col
      ∃ _hb : 2 ≤ sp.col ∧ sp.col + 2 < n, ∃ a b : Fin 4,
        let j1 : Fin n := ⟨sp.col + 1, by omega⟩
        a ≠ b ∧ colAt c r0 j = some a ∧ colAt c r2 j = some a ∧ colAt c r3 j = some b ∧
        colAt c r1 j = none ∧ ColEmpty c (j - 1) ∧
        colAt c r1 (j - 2) = some a ∧ colAt c r3 (j - 2) = some a ∧
        ¬ IsDoctor docs (r1, ⟨sp.col, by omega⟩) ∧ ¬ IsDoctor docs (r0, ⟨sp.col - 2, by omega⟩) ∧
        ¬ IsDoctor docs (r2, ⟨sp.col - 2, by omega⟩) ∧
        colAt c r0 (j - 2) = none ∧ colAt c r2 (j - 2) = none ∧
        colAt c r0 (j + 1) = none ∧ colAt c r1 (j + 1) = none ∧
        colAt c r2 (j + 1) = none ∧ colAt c r3 (j + 1) = some a ∧
        IsSafeVertex c (r2, ⟨sp.col + 2, by omega⟩) ∧
        (docs (r1, j1) = some ((r0, j1), (r2, j1)) ∨
          docs (r1, j1) = some ((r2, j1), (r0, j1))) := by
  simp [SpecialConfig.Valid, hk]

lemma SpecialConfig.valid_LP2_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {sp : SpecialConfig} (hk : sp.kind = .LP2) :
    sp.Valid c docs ↔
      let r0 := flipRow sp.hflip 0; let r1 := flipRow sp.hflip 1
      let r2 := flipRow sp.hflip 2; let r3 := flipRow sp.hflip 3
      let j : ℤ := sp.col
      ∃ _hb : 3 ≤ sp.col ∧ sp.col + 2 < n, ∃ a b : Fin 4,
        let j1 : Fin n := ⟨sp.col + 1, by omega⟩
        a ≠ b ∧ colAt c r0 j = some a ∧ colAt c r2 j = some a ∧ colAt c r3 j = some b ∧
        colAt c r1 j = none ∧ ColEmpty c (j - 1) ∧
        colAt c r1 (j - 2) = some a ∧ colAt c r3 (j - 2) = some a ∧
        ¬ IsDoctor docs (r1, ⟨sp.col, by omega⟩) ∧ ¬ IsDoctor docs (r0, ⟨sp.col - 2, by omega⟩) ∧
        ¬ IsDoctor docs (r2, ⟨sp.col - 2, by omega⟩) ∧ ¬ ColEmpty c (j - 3) ∧
        ((colAt c r0 (j - 2) = none ∧ ∃ e : Fin 4, e ≠ a ∧ colAt c r2 (j - 2) = some e) ∨
          (colAt c r2 (j - 2) = none ∧ ∃ e : Fin 4, e ≠ a ∧ colAt c r0 (j - 2) = some e)) ∧
        colAt c r0 (j + 1) = none ∧ colAt c r1 (j + 1) = none ∧
        colAt c r2 (j + 1) = none ∧ colAt c r3 (j + 1) = some a ∧
        IsSafeVertex c (r2, ⟨sp.col + 2, by omega⟩) ∧
        (docs (r1, j1) = some ((r0, j1), (r2, j1)) ∨
          docs (r1, j1) = some ((r2, j1), (r0, j1))) := by
  simp [SpecialConfig.Valid, hk]

/-- Vertex `v` is **sick** if it is the sick vertex of an active special configuration in
`specials`. -/
def IsSickVertex {n : ℕ} (specials : List SpecialConfig) (v : Fin 4 × Fin n) : Prop :=
  ∃ sp ∈ specials, sp.sickCoord = (v.1, (v.2 : ℤ))

lemma isSickVertex_iff {n : ℕ} (specials : List SpecialConfig) (v : Fin 4 × Fin n) :
    IsSickVertex specials v ↔ ∃ sp ∈ specials, sp.sickCoord = (v.1, (v.2 : ℤ)) := Iff.rfl

private lemma exists_legal_of_empty_col_sick {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf : Bool} {j : ℤ} {jv : Fin n} (hemp : ColEmpty c (j - 1)) (hjv : j - 1 = (jv : ℤ))
    (hadj23 : (pathGraph 4).Adj (flipRow hf 2) (flipRow hf 3)) :
    ∃ a : Fin 4, (pathGraph 4 □ pathGraph n).IsLegalColorMove c (flipRow hf 2, jv) a := by
  have hc2 := hemp (flipRow hf 2); have hc3 := hemp (flipRow hf 3)
  rw [hjv, colAt_fin] at hc2 hc3
  exact exists_isLegalColorMove_of_exists_adj_none hc2
    ⟨(flipRow hf 3, jv), boxProd_adj_left.mpr hadj23, hc3⟩

/-- Every sick vertex of a valid special configuration is uncolored and has an uncolored neighbor,
hence admits a legal color move in `Fin 4`. -/
lemma SpecialConfig.exists_isLegalColorMove_sick {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n} {sp : SpecialConfig}
    {v : Fin 4 × Fin n} (hvalid : sp.Valid c docs) (hsick : sp.sickCoord = (v.1, (v.2 : ℤ))) :
    ∃ a : Fin 4, (pathGraph 4 □ pathGraph n).IsLegalColorMove c v a := by
  have hadj23 : (pathGraph 4).Adj (flipRow sp.hflip 2) (flipRow sp.hflip 3) := by
    rw [flipRow_adj_iff, pathGraph_adj]; decide
  have hadj10 : (pathGraph 4).Adj (flipRow sp.hflip 1) (flipRow sp.hflip 0) := by
    rw [flipRow_adj_iff, pathGraph_adj]; decide
  rcases v with ⟨r, jv⟩
  cases hkind : sp.kind <;> simp only [SpecialConfig.sickCoord, SpecialConfig.Valid, hkind,
    Prod.mk.injEq] at hsick hvalid
  · rcases hsick with ⟨hrr, hjv⟩; subst hrr; obtain ⟨_, _, _, _, _, _, _, _, hc2, hc3, _⟩ := hvalid
    rw [hjv, colAt_fin] at hc2 hc3
    exact exists_isLegalColorMove_of_exists_adj_none hc2
      ⟨(flipRow sp.hflip 3, jv), boxProd_adj_left.mpr hadj23, hc3⟩
  · rcases hsick with ⟨hrr, hjv⟩; subst hrr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc2, hc3, _⟩ := hvalid
    rw [hjv, colAt_fin] at hc2 hc3
    exact exists_isLegalColorMove_of_exists_adj_none hc2
      ⟨(flipRow sp.hflip 3, jv), boxProd_adj_left.mpr hadj23, hc3⟩
  · rcases hsick with ⟨hrr, hjv⟩; subst hrr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hc0, hc1, _⟩ := hvalid
    rw [hjv, colAt_fin] at hc0 hc1
    exact exists_isLegalColorMove_of_exists_adj_none hc1
      ⟨(flipRow sp.hflip 0, jv), boxProd_adj_left.mpr hadj10, hc0⟩
  all_goals
    rcases hsick with ⟨hrr, hjv⟩; subst hrr; obtain ⟨_, _, _, _, _, _, _, _, hemp, _⟩ := hvalid
    exact exists_legal_of_empty_col_sick hemp hjv hadj23

/-- Exact column footprint inspected by `SpecialConfig.Valid` (including radius-`2` neighborhoods
of any embedded `IsSafeVertex` clause). -/
def SpecialConfig.InFootprint (sp : SpecialConfig) (k : ℤ) : Prop :=
  let j : ℤ := sp.col; let d := stepDir sp.isRight
  match sp.kind with
  | .D => j ≤ k ∧ k ≤ j + 3
  | .DP => (-2 ≤ k - (j - d) ∧ k - (j - d) ≤ 2) ∨ k = j + 2 * d ∨ k = j + 3 * d
  | .DP2 => (-2 ≤ k - (j - d) ∧ k - (j - d) ≤ 2) ∨ k = j + 2 * d
  | .L => j - 2 ≤ k ∧ k ≤ j + 1 | .L2 => j - 3 ≤ k ∧ k ≤ j + 1
  | .LP => j - 2 ≤ k ∧ k ≤ j + 4 | .LP2 => j - 3 ≤ k ∧ k ≤ j + 4

/-- Local frame preservation for `SpecialConfig.Valid` when `c` and `docs` agree on
`sp.InFootprint`. -/
lemma SpecialConfig.Valid.of_eq_on_footprint {n : ℕ}
    {c₁ c₂ : Fin 4 × Fin n → Option (Fin 4)} {docs₁ docs₂ : DoctorMap n} {sp : SpecialConfig}
    (hc : ∀ (r : Fin 4) (k : ℤ), sp.InFootprint k → colAt c₁ r k = colAt c₂ r k)
    (hdocs_val : ∀ v : Fin 4 × Fin n, sp.InFootprint (v.2 : ℤ) → docs₁ v = docs₂ v)
    (hdocs_doc : ∀ v : Fin 4 × Fin n, sp.InFootprint (v.2 : ℤ) →
      IsDoctor docs₂ v → IsDoctor docs₁ v)
    (h : sp.Valid c₁ docs₁) : sp.Valid c₂ docs₂ := by
  have tr : ∀ {r : Fin 4} {k : ℤ} {x : Option (Fin 4)},
      colAt c₁ r k = x → sp.InFootprint k → colAt c₂ r k = x :=
    fun hx hk ↦ (hc _ _ hk).symm.trans hx
  cases hkind : sp.kind <;> simp only [SpecialConfig.Valid, hkind] at h ⊢
  · obtain ⟨hb, a, b, hab, h0, h2, h01, h11, h21, h31, h02, h12, h22, h32, he3, hd0, hd2⟩ := h
    have hfp : ∀ {k : ℤ}, (sp.col : ℤ) ≤ k ∧ k ≤ (sp.col : ℤ) + 3 → sp.InFootprint k := by
      simp [SpecialConfig.InFootprint, hkind]
    exact ⟨hb, a, b, hab, tr h0 (hfp (by omega)), tr h2 (hfp (by omega)), tr h01 (hfp (by omega)),
      tr h11 (hfp (by omega)), tr h21 (hfp (by omega)), tr h31 (hfp (by omega)),
      tr h02 (hfp (by omega)), tr h12 (hfp (by omega)), tr h22 (hfp (by omega)),
      tr h32 (hfp (by omega)), fun r ↦ (hc r _ (hfp (by omega))).symm.trans (he3 r),
      fun h' ↦ hd0 (hdocs_doc _ (hfp (by dsimp; omega)) h'),
      fun h' ↦ hd2 (hdocs_doc _ (hfp (by dsimp; omega)) h')⟩
  · obtain ⟨hb, a, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31,
      h02, h12, h22, h32, h13, hd0, hd1⟩ := h
    let d := stepDir sp.isRight
    have hfpL : ∀ {k : ℤ}, -2 ≤ k - ((sp.col : ℤ) - d) ∧ k - ((sp.col : ℤ) - d) ≤ 2 →
        sp.InFootprint k := fun hk ↦ by
      simp only [SpecialConfig.InFootprint, hkind]; exact Or.inl hk
    have hfp2 : sp.InFootprint ((sp.col : ℤ) + 2 * d) := by
      simp only [SpecialConfig.InFootprint, hkind]; exact Or.inr (Or.inl rfl)
    have hfp3 : sp.InFootprint ((sp.col : ℤ) + 3 * d) := by
      simp only [SpecialConfig.InFootprint, hkind]; exact Or.inr (Or.inr rfl)
    have hd_bnd : -1 ≤ d ∧ d ≤ 1 := by cases sp.isRight <;> dsimp [d, stepDir] <;> omega
    have hprev_val : ((⟨((sp.col : ℤ) - d).toNat, by omega⟩ : Fin n) : ℤ) = (sp.col : ℤ) - d :=
      Int.toNat_of_nonneg hb.1
    have hstep1_lt : ((sp.col : ℤ) + d).toNat < n := by
      cases sp.isRight <;> dsimp only [d, stepDir] at hb ⊢ <;> omega
    have hstep1_val : ((⟨((sp.col : ℤ) + d).toNat, hstep1_lt⟩ : Fin n) : ℤ) = (sp.col : ℤ) + d :=
      Int.toNat_of_nonneg (by cases sp.isRight <;> dsimp only [d, stepDir] at hb ⊢ <;> omega)
    have hcol_lt : sp.col < n := by cases sp.isRight <;> dsimp only [d, stepDir] at hb ⊢ <;> omega
    have hsafe' := hsafe.of_eq_on_cols fun r k hk ↦
      hc r k (hfpL (by dsimp at hk; rwa [hprev_val] at hk))
    have hdv0 := (hdocs_val (flipRow sp.hflip 1, ⟨sp.col, hcol_lt⟩) (hfpL (by dsimp; omega))).symm
    have hdv1 := (hdocs_val (flipRow sp.hflip 1, ⟨((sp.col : ℤ) + d).toNat, hstep1_lt⟩)
      (hfpL (by dsimp; rw [hstep1_val]; omega))).symm
    exact ⟨hb, a, tr hm2 (hfpL (by omega)), tr hm1 (hfpL (by omega)), hsafe',
      tr h0 (hfpL (by omega)), tr h3 (hfpL (by omega)), tr h1 (hfpL (by omega)),
      tr h2 (hfpL (by omega)), tr h01 (hfpL (by omega)), tr h11 (hfpL (by omega)),
      tr h21 (hfpL (by omega)), tr h31 (hfpL (by omega)), tr h02 hfp2, tr h12 hfp2,
      tr h22 hfp2, tr h32 hfp2, tr h13 hfp3, hdv0 ▸ hd0, hdv1 ▸ hd1⟩
  · obtain ⟨hb, a, b, hab, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31,
      h02, h12, hd0⟩ := h
    let d := stepDir sp.isRight
    have hfpL : ∀ {k : ℤ}, -2 ≤ k - ((sp.col : ℤ) - d) ∧ k - ((sp.col : ℤ) - d) ≤ 2 →
        sp.InFootprint k := fun hk ↦ by
      simp only [SpecialConfig.InFootprint, hkind]; exact Or.inl hk
    have hfp2 : sp.InFootprint ((sp.col : ℤ) + 2 * d) := by
      simp only [SpecialConfig.InFootprint, hkind]; exact Or.inr rfl
    have hd_bnd : -1 ≤ d ∧ d ≤ 1 := by cases sp.isRight <;> dsimp [d, stepDir] <;> omega
    have hprev_val : ((⟨((sp.col : ℤ) - d).toNat, by omega⟩ : Fin n) : ℤ) = (sp.col : ℤ) - d :=
      Int.toNat_of_nonneg hb.1
    have hcol_lt : sp.col < n := by cases sp.isRight <;> dsimp only [d, stepDir] at hb ⊢ <;> omega
    have hsafe' := hsafe.of_eq_on_cols fun r k hk ↦
      hc r k (hfpL (by dsimp at hk; rwa [hprev_val] at hk))
    have hdv0 := (hdocs_val (flipRow sp.hflip 1, ⟨sp.col, hcol_lt⟩) (hfpL (by dsimp; omega))).symm
    exact ⟨hb, a, b, hab, tr hm2 (hfpL (by omega)), tr hm1 (hfpL (by omega)), hsafe',
      tr h0 (hfpL (by omega)), tr h3 (hfpL (by omega)), tr h1 (hfpL (by omega)),
      tr h2 (hfpL (by omega)), tr h01 (hfpL (by omega)), tr h11 (hfpL (by omega)),
      tr h21 (hfpL (by omega)), tr h31 (hfpL (by omega)), tr h02 hfp2, tr h12 hfp2, hdv0 ▸ hd0⟩
  · obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hm0, hm2, e, heb, hp1⟩ := h
    have hfp : ∀ {k : ℤ}, (sp.col : ℤ) - 2 ≤ k ∧ k ≤ (sp.col : ℤ) + 1 → sp.InFootprint k := by
      simp [SpecialConfig.InFootprint, hkind]
    exact ⟨hb, a, b, hab, tr h0 (hfp (by omega)), tr h2 (hfp (by omega)), tr h3 (hfp (by omega)),
      tr h1 (hfp (by omega)), fun r ↦ (hc r _ (hfp (by omega))).symm.trans (hemp r),
      tr hm1 (hfp (by omega)), tr hm3 (hfp (by omega)),
      fun h' ↦ hd1 (hdocs_doc _ (hfp (by dsimp; omega)) h'),
      fun h' ↦ hd0 (hdocs_doc _ (hfp (by dsimp; omega)) h'),
      fun h' ↦ hd2 (hdocs_doc _ (hfp (by dsimp; omega)) h'),
      tr hm0 (hfp (by omega)), tr hm2 (hfp (by omega)), e, heb, tr hp1 (hfp (by omega))⟩
  · obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hne3, hcol2, e, heb, hp1⟩ := h
    have hfp : ∀ {k : ℤ}, (sp.col : ℤ) - 3 ≤ k ∧ k ≤ (sp.col : ℤ) + 1 → sp.InFootprint k := by
      simp [SpecialConfig.InFootprint, hkind]
    exact ⟨hb, a, b, hab, tr h0 (hfp (by omega)), tr h2 (hfp (by omega)), tr h3 (hfp (by omega)),
      tr h1 (hfp (by omega)), fun r ↦ (hc r _ (hfp (by omega))).symm.trans (hemp r),
      tr hm1 (hfp (by omega)), tr hm3 (hfp (by omega)),
      fun h' ↦ hd1 (hdocs_doc _ (hfp (by dsimp; omega)) h'),
      fun h' ↦ hd0 (hdocs_doc _ (hfp (by dsimp; omega)) h'),
      fun h' ↦ hd2 (hdocs_doc _ (hfp (by dsimp; omega)) h'),
      fun h2 ↦ hne3 fun r ↦ (hc r _ (hfp (by omega))).trans (h2 r),
      hcol2.imp
        (fun ⟨hm0, e', hea, hm2⟩ ↦ ⟨tr hm0 (hfp (by omega)), e', hea, tr hm2 (hfp (by omega))⟩)
        (fun ⟨hm2, e', hea, hm0⟩ ↦ ⟨tr hm2 (hfp (by omega)), e', hea, tr hm0 (hfp (by omega))⟩),
      e, heb, tr hp1 (hfp (by omega))⟩
  · obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hm0, hm2, hp0, hp1, hp2, hp3, hsafe, hdocs1⟩ := h
    have hfp : ∀ {k : ℤ}, (sp.col : ℤ) - 2 ≤ k ∧ k ≤ (sp.col : ℤ) + 4 → sp.InFootprint k := by
      simp [SpecialConfig.InFootprint, hkind]
    have hsafe' := hsafe.of_eq_on_cols fun r k hk ↦ hc r k (hfp (by dsimp at hk; omega))
    have hdv := (hdocs_val (flipRow sp.hflip 1, ⟨sp.col + 1, by omega⟩)
      (hfp (by dsimp; omega))).symm
    exact ⟨hb, a, b, hab, tr h0 (hfp (by omega)), tr h2 (hfp (by omega)), tr h3 (hfp (by omega)),
      tr h1 (hfp (by omega)), fun r ↦ (hc r _ (hfp (by omega))).symm.trans (hemp r),
      tr hm1 (hfp (by omega)), tr hm3 (hfp (by omega)),
      fun h' ↦ hd1 (hdocs_doc _ (hfp (by dsimp; omega)) h'),
      fun h' ↦ hd0 (hdocs_doc _ (hfp (by dsimp; omega)) h'),
      fun h' ↦ hd2 (hdocs_doc _ (hfp (by dsimp; omega)) h'),
      tr hm0 (hfp (by omega)), tr hm2 (hfp (by omega)), tr hp0 (hfp (by omega)),
      tr hp1 (hfp (by omega)), tr hp2 (hfp (by omega)),
      tr hp3 (hfp (by omega)), hsafe', hdv ▸ hdocs1⟩
  · obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hne3, hcol2, hp0, hp1, hp2, hp3, hsafe, hdocs1⟩ := h
    have hfp : ∀ {k : ℤ}, (sp.col : ℤ) - 3 ≤ k ∧ k ≤ (sp.col : ℤ) + 4 → sp.InFootprint k := by
      simp [SpecialConfig.InFootprint, hkind]
    have hsafe' := hsafe.of_eq_on_cols fun r k hk ↦ hc r k (hfp (by dsimp at hk; omega))
    have hdv := (hdocs_val (flipRow sp.hflip 1, ⟨sp.col + 1, by omega⟩)
      (hfp (by dsimp; omega))).symm
    exact ⟨hb, a, b, hab, tr h0 (hfp (by omega)), tr h2 (hfp (by omega)), tr h3 (hfp (by omega)),
      tr h1 (hfp (by omega)), fun r ↦ (hc r _ (hfp (by omega))).symm.trans (hemp r),
      tr hm1 (hfp (by omega)), tr hm3 (hfp (by omega)),
      fun h' ↦ hd1 (hdocs_doc _ (hfp (by dsimp; omega)) h'),
      fun h' ↦ hd0 (hdocs_doc _ (hfp (by dsimp; omega)) h'),
      fun h' ↦ hd2 (hdocs_doc _ (hfp (by dsimp; omega)) h'),
      fun h2 ↦ hne3 fun r ↦ (hc r _ (hfp (by omega))).trans (h2 r),
      hcol2.imp
        (fun ⟨hm0, e', hea, hm2⟩ ↦ ⟨tr hm0 (hfp (by omega)), e', hea, tr hm2 (hfp (by omega))⟩)
        (fun ⟨hm2, e', hea, hm0⟩ ↦ ⟨tr hm2 (hfp (by omega)), e', hea, tr hm0 (hfp (by omega))⟩),
      tr hp0 (hfp (by omega)), tr hp1 (hfp (by omega)), tr hp2 (hfp (by omega)),
      tr hp3 (hfp (by omega)), hsafe', hdv ▸ hdocs1⟩

end SpecialConfigurations

/-! ### 4. Border Configurations, Observation 1, and Global Grid Invariant -/

section BorderConfigsAndInvariant

/-- Column `j` is in **Configuration $\alpha$**: two vertices at distance `2` in `j` share a color
`a`, neither of the other two vertices is a doctor, and if both are colored they receive distinct
colors. -/
def IsAlphaBorder {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n)
    (j : Fin n) : Prop :=
  ∃ (hf : Bool) (a : Fin 4),
    colAt c (flipRow hf 0) j = some a ∧ colAt c (flipRow hf 2) j = some a ∧
    ¬ IsDoctor docs (flipRow hf 1, j) ∧ ¬ IsDoctor docs (flipRow hf 3, j) ∧
    (∀ b : Fin 4, colAt c (flipRow hf 1) j = some b → colAt c (flipRow hf 3) j ≠ some b)

/-- Column `j` is in **Configuration $\beta$** in direction `isRight` (including the opening-move
convention on column `0` when `isRight = true`, where a virtual column `-1` neighbor makes `(1, 0)`
safe by degree `≤ 3`). -/
def IsBetaBorder {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (j : Fin n)
    (isRight : Bool) : Prop :=
  let d := stepDir isRight
  ∃ (hf : Bool) (a : Fin 4), colAt c (flipRow hf 2) j = some a ∧ colAt c (flipRow hf 1) j = none ∧
    (colAt c (flipRow hf 1) ((j : ℤ) - d) = some a ∨ (isRight = true ∧ j.val = 0))

/-- Column `j` is in **Configuration $\gamma$** in direction `isRight`. -/
def IsGammaBorder {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n) (j : Fin n)
    (isRight : Bool) : Prop :=
  let d := stepDir isRight
  ∃ hb : 0 ≤ (j : ℤ) - d ∧ (j : ℤ) - d < n, ∃ (hf : Bool) (a : Fin 4),
    let jPrev : Fin n := ⟨((j : ℤ) - d).toNat, by dsimp only [d] at hb ⊢; omega⟩
    colAt c (flipRow hf 0) j = some a ∧ colAt c (flipRow hf 3) j = some a ∧
    colAt c (flipRow hf 1) j = none ∧ colAt c (flipRow hf 2) j = none ∧
    colAt c (flipRow hf 2) ((j : ℤ) - d) = some a ∧ colAt c (flipRow hf 1) ((j : ℤ) - d) = none ∧
    IsSafeVertex c (flipRow hf 1, jPrev) ∧
    (docs (flipRow hf 1, j) = some ((flipRow hf 1, jPrev), (flipRow hf 2, j)) ∨
      docs (flipRow hf 1, j) = some ((flipRow hf 2, j), (flipRow hf 1, jPrev)))

/-- Column `j` is in **Configuration $\delta$** in direction `isRight`. -/
def IsDeltaBorder {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (j : Fin n)
    (isRight : Bool) : Prop :=
  ∃ (hf : Bool) (a b : Fin 4), a ≠ b ∧ colAt c (flipRow hf 3) j = some a ∧
    colAt c (flipRow hf 2) j = none ∧ colAt c (flipRow hf 1) j = some b ∧
    colAt c (flipRow hf 2) ((j : ℤ) - stepDir isRight) = some a

/-- Column `j` is in **Configuration $\pi$** in direction `isRight`. -/
def IsPiBorder {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (j : Fin n)
    (isRight : Bool) : Prop :=
  ∃ (hf : Bool) (a b e : Fin 4), a ≠ b ∧ a ≠ e ∧ b ≠ e ∧
    colAt c (flipRow hf 0) j = some a ∧ colAt c (flipRow hf 3) j = some a ∧
    colAt c (flipRow hf 2) j = some b ∧ colAt c (flipRow hf 1) j = some e ∧
    colAt c (flipRow hf 1) ((j : ℤ) + 2 * stepDir isRight) = some b ∧
    ¬ ColEmpty c ((j : ℤ) - stepDir isRight)

/-- Border `j` (facing `isRight`) belongs to one of the five configurations
$\alpha, \beta, \gamma, \delta, \pi$. -/
def HasValidBorderConfig {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n)
    (j : Fin n) (isRight : Bool) : Prop :=
  IsAlphaBorder c docs j ∨ IsBetaBorder c j isRight ∨ IsGammaBorder c docs j isRight ∨
    IsDeltaBorder c j isRight ∨ IsPiBorder c j isRight

private lemma isSafeVertex_of_vert_and_prev_same {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {r₁ r₂ : Fin 4} {j : Fin n} {isRight : Bool} {a : Fin 4} (hadj : (pathGraph 4).Adj r₁ r₂)
    (hvert : colAt c r₂ j = some a) (hprev : colAt c r₁ ((j : ℤ) - stepDir isRight) = some a) :
    IsSafeVertex c (r₁, j) := by
  have hb := colAt_eq_some_imp_bounds hprev
  rw [colAt_of_bounds c r₁ hb.1 hb.2] at hprev; rw [colAt_fin] at hvert
  let jPrev : Fin n := ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩
  have hprev_val : (jPrev : ℤ) = (j : ℤ) - stepDir isRight := Int.toNat_of_nonneg hb.1
  have hne_col : j ≠ jPrev := fun h ↦ by
    have h1 : (j : ℤ) = (jPrev : ℤ) := by rw [h]
    have h2 := stepDir_ne_zero isRight; omega
  have hadj_horiz : (pathGraph 4 □ pathGraph n).Adj (r₁, j) (r₁, jPrev) := by
    refine boxProd_adj_right.mpr (pathGraph_adj.mpr ?_)
    cases isRight <;> simp only [stepDir_true, stepDir_false] at hprev_val <;> omega
  exact isSafeVertex_of_two_same_color (fun h ↦ hne_col (Prod.mk.inj h).2)
    (boxProd_adj_left.mpr hadj) hadj_horiz hvert hprev

/-- **Observation 1** (`arXiv:2412.17668v1`, Section 3): every vertex `(r, j)` of a border in
configuration $\alpha, \beta, \gamma, \delta$, or $\pi$ is safe or sound. -/
theorem observation_border_safe_or_sound {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {j : Fin n} {isRight : Bool}
    (hborder : HasValidBorderConfig c docs j isRight) (r : Fin 4) :
    IsSafeVertex c (r, j) ∨ IsSoundVertex docs (r, j) := by
  rcases hborder with ⟨hf, a, h0, h2, _, _, _⟩ | ⟨hf, a, h2, _, hprev⟩ |
    ⟨_, hf, a, h0, h3, _, _, hm2, _, _, hdoc⟩ | ⟨hf, a, b, _, h3, _, h1, hm2⟩ |
    ⟨hf, a, b, e, _, _, _, h0, h3, h2, h1, _, _⟩
  · rw [← flipRow_flipRow hf r]; generalize flipRow hf r = k; fin_cases k
    · rw [colAt_fin] at h0; exact Or.inl (isSafeVertex_of_isSome (by simp [h0]))
    · rw [colAt_fin] at h0 h2
      exact Or.inl (isSafeVertex_of_two_same_color
        (fun h ↦ by have := (flipRow_inj hf).mp (Prod.mk.inj h).1; simp at this)
        (boxProd_adj_left.mpr ((flipRow_adj_iff hf 1 0).mpr (by rw [pathGraph_adj]; decide)))
        (boxProd_adj_left.mpr ((flipRow_adj_iff hf 1 2).mpr (by rw [pathGraph_adj]; decide))) h0 h2)
    · rw [colAt_fin] at h2; exact Or.inl (isSafeVertex_of_isSome (by simp [h2]))
    · exact Or.inl (isSafeVertex_of_row_border c ((flipRow_border_iff hf 3).mpr (Or.inr rfl)))
  · rw [← flipRow_flipRow hf r]; generalize flipRow hf r = k; fin_cases k
    · exact Or.inl (isSafeVertex_of_row_border c ((flipRow_border_iff hf 0).mpr (Or.inl rfl)))
    · exact Or.inl (hprev.elim
        (isSafeVertex_of_vert_and_prev_same
          ((flipRow_adj_iff hf 1 2).mpr (by rw [pathGraph_adj]; decide)) h2)
        fun ⟨_, hj0⟩ ↦ isSafeVertex_of_col_border c (Or.inl hj0))
    · rw [colAt_fin] at h2; exact Or.inl (isSafeVertex_of_isSome (by simp [h2]))
    · exact Or.inl (isSafeVertex_of_row_border c ((flipRow_border_iff hf 3).mpr (Or.inr rfl)))
  · rw [← flipRow_flipRow hf r]; generalize flipRow hf r = k; fin_cases k
    · rw [colAt_fin] at h0; exact Or.inl (isSafeVertex_of_isSome (by simp [h0]))
    · refine Or.inr ?_; rcases hdoc with hd | hd <;> simp [IsSoundVertex, hd]
    · exact Or.inl (isSafeVertex_of_vert_and_prev_same
        ((flipRow_adj_iff hf 2 3).mpr (by rw [pathGraph_adj]; decide)) h3 hm2)
    · rw [colAt_fin] at h3; exact Or.inl (isSafeVertex_of_isSome (by simp [h3]))
  · rw [← flipRow_flipRow hf r]; generalize flipRow hf r = k; fin_cases k
    · exact Or.inl (isSafeVertex_of_row_border c ((flipRow_border_iff hf 0).mpr (Or.inl rfl)))
    · rw [colAt_fin] at h1; exact Or.inl (isSafeVertex_of_isSome (by simp [h1]))
    · exact Or.inl (isSafeVertex_of_vert_and_prev_same
        ((flipRow_adj_iff hf 2 3).mpr (by rw [pathGraph_adj]; decide)) h3 hm2)
    · rw [colAt_fin] at h3; exact Or.inl (isSafeVertex_of_isSome (by simp [h3]))
  · rw [← flipRow_flipRow hf r]; generalize flipRow hf r = k
    fin_cases k <;> rw [colAt_fin] at h0 h1 h2 h3 <;>
      [exact Or.inl (isSafeVertex_of_isSome (by simp [h0]));
       exact Or.inl (isSafeVertex_of_isSome (by simp [h1]));
       exact Or.inl (isSafeVertex_of_isSome (by simp [h2]));
       exact Or.inl (isSafeVertex_of_isSome (by simp [h3]))]

/-- **Property (3)** (`arXiv:2412.17668v1`, Section 3): under a proper partial coloring `c`, no
border in configuration $\alpha, \beta, \gamma, \delta$, or $\pi$ has all four of its vertices
colored using at most two colors. -/
theorem not_two_colored_of_hasValidBorderConfig {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n} {j : Fin n} {isRight : Bool}
    (hc : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c)
    (hborder : HasValidBorderConfig c docs j isRight) (x y : Fin 4) :
    ¬ ∀ r : Fin 4, c (r, j) = some x ∨ c (r, j) = some y := by
  intro hfull
  rcases hborder with ⟨hf, a, _, h2, _, _, hne13⟩ | ⟨hf, _, _, h1, _⟩ |
    ⟨_, hf, _, _, _, h1, _⟩ | ⟨hf, _, _, _, _, h2, _, _⟩ |
    ⟨hf, a, b, e, hab, hae, hbe, h0, _, h2, h1, _, _⟩
  · have h1_ne_a : colAt c (flipRow hf 1) j ≠ some a :=
      colAt_adj_vert_ne hc ((flipRow_adj_iff hf 2 1).mpr (by rw [pathGraph_adj]; decide)) h2
    have h3_ne_a : colAt c (flipRow hf 3) j ≠ some a :=
      colAt_adj_vert_ne hc ((flipRow_adj_iff hf 2 3).mpr (by rw [pathGraph_adj]; decide)) h2
    rw [colAt_fin] at h2 h1_ne_a h3_ne_a
    rcases hfull (flipRow hf 2) with hx | hy
    · have hax : a = x := Option.some.inj (h2.symm.trans hx); subst hax
      exact hne13 y (by rw [colAt_fin]; exact (hfull (flipRow hf 1)).resolve_left h1_ne_a)
        (by rw [colAt_fin]; exact (hfull (flipRow hf 3)).resolve_left h3_ne_a)
    · have hay : a = y := Option.some.inj (h2.symm.trans hy); subst hay
      exact hne13 x (by rw [colAt_fin]; exact (hfull (flipRow hf 1)).resolve_right h1_ne_a)
        (by rw [colAt_fin]; exact (hfull (flipRow hf 3)).resolve_right h3_ne_a)
  · rw [colAt_fin] at h1; rcases hfull (flipRow hf 1) with h | h <;> simp [h1] at h
  · rw [colAt_fin] at h1; rcases hfull (flipRow hf 1) with h | h <;> simp [h1] at h
  · rw [colAt_fin] at h2; rcases hfull (flipRow hf 2) with h | h <;> simp [h2] at h
  · rw [colAt_fin] at h0 h1 h2
    have ha : a = x ∨ a = y := (hfull (flipRow hf 0)).imp
      (fun hx ↦ Option.some.inj (h0.symm.trans hx)) (fun hy ↦ Option.some.inj (h0.symm.trans hy))
    have hb : b = x ∨ b = y := (hfull (flipRow hf 2)).imp
      (fun hx ↦ Option.some.inj (h2.symm.trans hx)) (fun hy ↦ Option.some.inj (h2.symm.trans hy))
    have he : e = x ∨ e = y := (hfull (flipRow hf 1)).imp
      (fun hx ↦ Option.some.inj (h1.symm.trans hx)) (fun hy ↦ Option.some.inj (h1.symm.trans hy))
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases he with rfl | rfl <;>
      simp_all

/-- Local frame preservation for `HasValidBorderConfig` when `c` agrees within column radius `3`
of `j` and `docs` agrees on column `j`. -/
lemma HasValidBorderConfig.of_eq_on_window {n : ℕ}
    {c₁ c₂ : Fin 4 × Fin n → Option (Fin 4)} {docs₁ docs₂ : DoctorMap n}
    {j : Fin n} {isRight : Bool}
    (hc : ∀ (r : Fin 4) (k : ℤ), -3 ≤ k - (j : ℤ) ∧ k - (j : ℤ) ≤ 3 → colAt c₁ r k = colAt c₂ r k)
    (hdocs_val : ∀ r : Fin 4, docs₁ (r, j) = docs₂ (r, j))
    (hdocs_doc : ∀ r : Fin 4, IsDoctor docs₂ (r, j) → IsDoctor docs₁ (r, j))
    (h : HasValidBorderConfig c₁ docs₁ j isRight) : HasValidBorderConfig c₂ docs₂ j isRight := by
  have hd_bnd : -1 ≤ stepDir isRight ∧ stepDir isRight ≤ 1 := by cases isRight <;> simp [stepDir]
  have hc0 : ∀ r : Fin 4, colAt c₁ r j = colAt c₂ r j := fun r ↦ hc r j (by omega)
  have hcm1 : ∀ r : Fin 4, colAt c₁ r ((j : ℤ) - stepDir isRight) =
      colAt c₂ r ((j : ℤ) - stepDir isRight) := fun r ↦ hc r _ (by omega)
  have hcp2 : ∀ r : Fin 4, colAt c₁ r ((j : ℤ) + 2 * stepDir isRight) =
      colAt c₂ r ((j : ℤ) + 2 * stepDir isRight) := fun r ↦ hc r _ (by omega)
  rcases h with ⟨hf, a, h0, h2, hd1, hd3, hne⟩ | ⟨hf, a, h2, h1, hprev⟩ |
    ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, hsafe, hdoc⟩ |
    ⟨hf, a, b, hab, h3, h2, h1, hm2⟩ | ⟨hf, a, b, e, hab, hae, hbe, h0, h3, h2, h1, hp2, hne⟩
  · exact Or.inl ⟨hf, a, hc0 _ ▸ h0, hc0 _ ▸ h2,
      fun h' ↦ hd1 (hdocs_doc _ h'), fun h' ↦ hd3 (hdocs_doc _ h'),
      fun b hb1 hb3 ↦ hne b ((hc0 _).trans hb1) ((hc0 _).trans hb3)⟩
  · exact Or.inr (Or.inl ⟨hf, a, hc0 _ ▸ h2, hc0 _ ▸ h1, hprev.imp (fun hm1 ↦ hcm1 _ ▸ hm1) id⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨hb, hf, a, hc0 _ ▸ h0, hc0 _ ▸ h3, hc0 _ ▸ h1, hc0 _ ▸ h2,
      hcm1 _ ▸ hm2, hcm1 _ ▸ hm1, ?_, (hdocs_val _) ▸ hdoc⟩))
    have hprev_val : ((⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩ : Fin n) : ℤ) =
        (j : ℤ) - stepDir isRight := Int.toNat_of_nonneg hb.1
    exact hsafe.of_eq_on_cols fun r k hk ↦ hc r k (by dsimp at hk; rw [hprev_val] at hk; omega)
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hf, a, b, hab, hc0 _ ▸ h3, hc0 _ ▸ h2, hc0 _ ▸ h1, hcm1 _ ▸ hm2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, a, b, e, hab, hae, hbe,
      hc0 _ ▸ h0, hc0 _ ▸ h3, hc0 _ ▸ h2, hc0 _ ▸ h1, hcp2 _ ▸ hp2,
      fun hemp ↦ hne fun r ↦ (hcm1 r).trans (hemp r)⟩)))

/-- Predicate stating that `sp` is one of the four $\Lambda$-family configurations
($\Lambda, \Lambda_2, \Lambda', \Lambda'_2$). -/
def SpecialKind.IsLambda : SpecialKind → Prop
  | .L | .L2 | .LP | .LP2 => True
  | .D | .DP | .DP2 => False

@[simp] lemma SpecialKind.isLambda_D : ¬ SpecialKind.D.IsLambda := id
@[simp] lemma SpecialKind.isLambda_DP : ¬ SpecialKind.DP.IsLambda := id
@[simp] lemma SpecialKind.isLambda_DP2 : ¬ SpecialKind.DP2.IsLambda := id
@[simp] lemma SpecialKind.isLambda_L : SpecialKind.L.IsLambda := trivial
@[simp] lemma SpecialKind.isLambda_L2 : SpecialKind.L2.IsLambda := trivial
@[simp] lemma SpecialKind.isLambda_LP : SpecialKind.LP.IsLambda := trivial
@[simp] lemma SpecialKind.isLambda_LP2 : SpecialKind.LP2.IsLambda := trivial

/-- Bundled strategy invariant on $(c, \mathrm{docs}, \mathrm{specials})$ maintained after each of
Alice's moves in $P_4 \square P_n$ (`arXiv:2412.17668v1`, Section 3, Properties (1)–(5)):
- `c` is a proper partial $4$-coloring, `docs` is a `ValidDoctorMap`, every sound vertex lies in a
  block, and every `sp ∈ specials` satisfies `sp.Valid c docs`;
- **Property (1)**: every vertex `(r, j)` in a block is safe, sound, or sick;
- **Property (2)**: every right border and every left border has a valid border configuration in
  $\{\alpha, \beta, \gamma, \delta, \pi\}$;
- **Property (5)**: every left border not in $\{\beta, \gamma, \delta, \pi\}$ and not equal to
  column `sp.col` of an active $\Lambda$-family configuration in `specials` is an $\alpha$-border
  with two uncolored vertices;
- **Opening-move anchor**: if `0 < n`, vertex `(2, 0)` has color `0`. -/
def ValidGridState {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n)
    (specials : List SpecialConfig) : Prop :=
  (pathGraph 4 □ pathGraph n).IsProperPartialColoring c ∧ ValidDoctorMap c docs ∧
  (∀ v : Fin 4 × Fin n, IsSoundVertex docs v → InBlock c v.2) ∧
  (∀ sp ∈ specials, sp.Valid c docs) ∧
  (∀ (r : Fin 4) (j : Fin n), InBlock c j →
    IsSafeVertex c (r, j) ∨ IsSoundVertex docs (r, j) ∨ IsSickVertex specials (r, j)) ∧
  (∀ j : Fin n, IsRightBorder c j → HasValidBorderConfig c docs j true) ∧
  (∀ j : Fin n, IsLeftBorder c j → HasValidBorderConfig c docs j false) ∧
  (∀ j : Fin n, IsLeftBorder c j →
    IsBetaBorder c j false ∨ IsGammaBorder c docs j false ∨
      IsDeltaBorder c j false ∨ IsPiBorder c j false ∨
      (∃ sp ∈ specials, sp.kind.IsLambda ∧ sp.col = j.val) ∨
      (∃ (hf : Bool) (a : Fin 4),
        colAt c (flipRow hf 0) j = some a ∧ colAt c (flipRow hf 2) j = some a ∧
        colAt c (flipRow hf 1) j = none ∧ colAt c (flipRow hf 3) j = none ∧
        ¬ IsDoctor docs (flipRow hf 1, j) ∧ ¬ IsDoctor docs (flipRow hf 3, j))) ∧
  (∀ h : 0 < n, c (2, ⟨0, h⟩) = some 0)

/-- Alice's opening move coloring `(2, ⟨0, hn⟩)` with `0` on the empty $4 \times n$ grid (`n ≥ 1`)
establishes `ValidGridState` with empty `docs` and `specials`. -/
theorem validGridState_init {n : ℕ} (hn : 0 < n) :
    ValidGridState
      (Function.update (fun _ : Fin 4 × Fin n ↦ (none : Option (Fin 4))) (2, ⟨0, hn⟩) (some 0))
      (fun _ ↦ none) [] := by
  let G := pathGraph 4 □ pathGraph n
  let c₀ : Fin 4 × Fin n → Option (Fin 4) := Function.update (fun _ ↦ none) (2, ⟨0, hn⟩) (some 0)
  have hc₀ : G.IsProperPartialColoring c₀ :=
    (isProperPartialColoring_empty G).update_of_isLegalColorMove
      (isLegalColorMove_empty G (2, ⟨0, hn⟩) 0)
  have hcol_gt0 : ∀ {k : ℤ}, 0 < k → ColEmpty c₀ k := fun hk r ↦ by
    dsimp only [c₀]; rw [colAt_update]; split_ifs with heq
    · dsimp at heq; omega
    · unfold colAt; split_ifs <;> rfl
  have hnot_left : ∀ j : Fin n, ¬ IsLeftBorder c₀ j := by
    rintro j ⟨hb, hjpos, hemp_prev⟩
    by_cases hj1 : j.val = 1
    · have h20 := hemp_prev 2
      have hcast : ((j : ℤ) - 1) = ((⟨0, hn⟩ : Fin n) : ℤ) := by dsimp; omega
      rw [hcast, colAt_fin] at h20; simp [c₀] at h20
    · exact hb.elim (fun hne ↦ hne (hcol_gt0 (by omega)))
        fun ⟨_, _, hne_prev⟩ ↦ hne_prev hemp_prev
  refine ⟨hc₀, validDoctorMap_empty c₀, fun _ h ↦ by simp [IsSoundVertex] at h,
    by simp, fun r j hbj ↦ ?_, fun j hrj ↦ ?_,
    fun j hlj ↦ False.elim (hnot_left j hlj),
    fun j hlj ↦ False.elim (hnot_left j hlj), fun _ ↦ by simp⟩
  · by_cases hj0 : j.val = 0
    · exact Or.inl (isSafeVertex_of_col_border c₀ (Or.inl hj0))
    · exact hbj.elim (fun hne ↦ False.elim (hne (hcol_gt0 (by omega))))
        fun ⟨hlast, _, _⟩ ↦ Or.inl (isSafeVertex_of_col_border c₀ (Or.inr hlast))
  · rcases hrj with ⟨hb, _, _, hnl⟩
    have hj0 : j.val = 0 := by
      by_contra hjpos
      exact hnl ⟨by omega, by
        by_cases hj1 : j.val = 1
        · exact False.elim (hb.elim (fun hne ↦ hne (hcol_gt0 (by omega))) fun ⟨hl, _, _⟩ ↦ by omega)
        · exact hcol_gt0 (by omega)⟩
    have hjeq : j = ⟨0, hn⟩ := Fin.ext hj0; subst hjeq
    refine Or.inr (Or.inl ⟨false, 0, ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩)
    · simp
    · simp [colAt]

/-- In any `ValidGridState`, every uncolored vertex `v` admits at least one legal color move in
`Fin 4` (ensuring Bob is never deadlocked while uncolored vertices remain). -/
theorem ValidGridState.exists_isLegalColorMove_of_none {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n} {specials : List SpecialConfig}
    (hstate : ValidGridState c docs specials) {v : Fin 4 × Fin n} (hv : c v = none) :
    ∃ a : Fin 4, (pathGraph 4 □ pathGraph n).IsLegalColorMove c v a := by
  obtain ⟨_, hdocs, _, hspecs, hblock, _, _, _, _⟩ := hstate; rcases v with ⟨r, j⟩
  by_cases hbj : InBlock c j
  · rcases hblock r j hbj with hsafe | hsound | ⟨sp, hmem, hsick⟩
    · exact hsafe.exists_isLegalColorMove hv
    · obtain ⟨⟨d₁, d₂⟩, hd⟩ := Option.isSome_iff_exists.mp hsound
      obtain ⟨_, _, hadj₁, _, hc₁, _⟩ := hdocs.1 (r, j) d₁ d₂ hd
      exact exists_isLegalColorMove_of_exists_adj_none hv ⟨d₁, hadj₁, hc₁⟩
    · exact SpecialConfig.exists_isLegalColorMove_sick (hspecs sp hmem) hsick
  · have hemp : ColEmpty c j := by by_contra hne; exact hbj (Or.inl hne)
    have hr' : ∃ r' : Fin 4, (pathGraph 4).Adj r r' := by
      fin_cases r <;>
        [exact ⟨1, by rw [pathGraph_adj]; decide⟩; exact ⟨0, by rw [pathGraph_adj]; decide⟩;
         exact ⟨3, by rw [pathGraph_adj]; decide⟩; exact ⟨2, by rw [pathGraph_adj]; decide⟩]
    obtain ⟨r', hadj⟩ := hr'
    exact exists_isLegalColorMove_of_exists_adj_none hv
      ⟨(r', j), boxProd_adj_left.mpr hadj, by simpa using hemp r'⟩

end BorderConfigsAndInvariant
end Papers.arxiv_2412_17668
