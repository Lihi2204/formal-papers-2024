module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Miklós Bóna and Boris Pittel,
"Counting pairs of cycles whose product is a permutation with restricted cycle lengths",
arXiv:2407.10024 (v1), https://arxiv.org/abs/2407.10024. Original paper copyright (c) 2024
Miklós Bóna, Boris Pittel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2407_10024/README.md.
-/

public import Papers.arxiv_2407_10024.HookCharacters
public import Papers.arxiv_2407_10024.RestrictedPermutations

import PaperLib.Combinatorics.PlanePermutation.Basic

/-!
# Block Transposition Sorting, Christie's Bijection, and the Bafna–Pevzner Bound

This module formalizes Section 3 and the block-interchange metric foundation in Section 4 of
Miklós Bóna and Boris Pittel, *Counting pairs of cycles whose product is a permutation with
restricted cycle lengths* (`arXiv:2407.10024v1`):

1. **Block transpositions and block interchanges on $\mathfrak{S}_N$**: position-rearrangement
   permutations `blockInterchangePerm` and `blockTranspositionPerm`, generation of
   `Equiv.Perm (Fin N)`, `btdDist` / `btd`, worst-case diameter `maxBtd`, `bidDist` / `bid`,
   metric axioms, and left-invariance.
2. **Christie's commutator bijection**: `liftPermSucc`, `christieCycle` $z(u) = \hat{u} s_0^{-1}
   \hat{u}^{-1} \in \mathcal{C}_{N+1}$ for $s_0 = \mathrm{finRotate}(N+1)$, `christieMap`
   $C(u) = s_0 z(u)$, its right-multiplication covariance, and `christieEquiv`.
3. **Cycle-count invariants and the Bafna--Pevzner lower bound**: `totalCycleCount` ($\nu$) and
   `oddCycleCount` ($\nu_{\mathrm{odd}}$), the two-transposition / $3$-cycle actions on $C(u)$, the
   Bafna--Pevzner inequality $\mathrm{btd}(u) \ge (N + 1 - \nu_{\mathrm{odd}}(C(u))) / 2$, and the
   combinatorial bridge for $\#\{u \in \mathfrak{S}_N \mid \lceil (N + 1) / 2 \rceil \le
   \mathrm{btd}(u)\}$.

Christie's exact block-interchange distance theorem and even-cycle separation live in
`Papers.arxiv_2407_10024.BlockInterchangeSorting`.

## Main declarations

* `Papers.arxiv_2407_10024.blockInterchangePerm`,
  `Papers.arxiv_2407_10024.blockTranspositionPerm`,
  `Papers.arxiv_2407_10024.IsBlockTransposition`,
  `Papers.arxiv_2407_10024.BlockTranspositionStep`, `Papers.arxiv_2407_10024.btdDist`,
  `Papers.arxiv_2407_10024.btd`, `Papers.arxiv_2407_10024.maxBtd`,
  `Papers.arxiv_2407_10024.btdDist_mul_left`,
  `Papers.arxiv_2407_10024.btdDist_eq_btd_inv_mul`,
  `Papers.arxiv_2407_10024.IsBlockInterchange`,
  `Papers.arxiv_2407_10024.BlockInterchangeStep`, `Papers.arxiv_2407_10024.bidDist`,
  `Papers.arxiv_2407_10024.exists_list_bidDist`, `Papers.arxiv_2407_10024.bidDist_le_of_list`,
  `Papers.arxiv_2407_10024.bid`, `Papers.arxiv_2407_10024.bid_le_btd`.
* `Papers.arxiv_2407_10024.liftPermSucc`, `Papers.arxiv_2407_10024.christieCycle`,
  `Papers.arxiv_2407_10024.christieCycleEquiv`, `Papers.arxiv_2407_10024.christieMap`,
  `Papers.arxiv_2407_10024.christieMap_mul`, `Papers.arxiv_2407_10024.christieEquiv`.
* `Papers.arxiv_2407_10024.totalCycleCount`, `Papers.arxiv_2407_10024.oddCycleCount`,
  `Papers.arxiv_2407_10024.oddCycleCount_eq_zero_iff_isAPerm_evenPos`,
  `Papers.arxiv_2407_10024.isThreeCycle_christieMap_of_isBlockTransposition`,
  `Papers.arxiv_2407_10024.bafna_pevzner_btd_lower_bound`,
  `Papers.arxiv_2407_10024.half_le_btd_of_oddCycleCount_eq_one`,
  `Papers.arxiv_2407_10024.ceil_le_btd_of_isAPerm_evenPos`,
  `Papers.arxiv_2407_10024.card_filter_isAPerm_christieMap`,
  `Papers.arxiv_2407_10024.card_fullCycles_evenPos_le_card_btd_ge`,
  `Papers.arxiv_2407_10024.card_fullCycles_evenPos_le_card_btd_ge_ceil`.

## Source correspondence

* `main.tex` (Section 3 `\label{btsorting}` and Section 4):
  - Section 3 definitions and left-invariance: `Papers.arxiv_2407_10024.blockTranspositionPerm`,
    `Papers.arxiv_2407_10024.btdDist`, `Papers.arxiv_2407_10024.btd`,
    `Papers.arxiv_2407_10024.maxBtd`, `Papers.arxiv_2407_10024.btdDist_mul_left`,
    `Papers.arxiv_2407_10024.btdDist_eq_btd_inv_mul`, `Papers.arxiv_2407_10024.christieEquiv`.
  - `\label{bafna}`: `Papers.arxiv_2407_10024.add_two_mul_btd_ge_succ`,
    `Papers.arxiv_2407_10024.bafna_pevzner_btd_lower_bound`,
    `Papers.arxiv_2407_10024.half_le_btd_of_oddCycleCount_eq_one`.
  - `\label{lowerbound}` (combinatorial bridge):
    `Papers.arxiv_2407_10024.ceil_le_btd_of_isAPerm_evenPos`,
    `Papers.arxiv_2407_10024.card_filter_isAPerm_christieMap`,
    `Papers.arxiv_2407_10024.card_fullCycles_evenPos_le_card_btd_ge_ceil`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_10024

/-! ### 1. Block transpositions, block interchanges, and left-invariant sorting metrics -/

private def blockInterchangeIdx (i₁ j₁ i₂ j₂ m : ℕ) : ℕ :=
  if m < i₁ then m
  else if m < i₁ + (j₂ - i₂) then i₂ + (m - i₁)
  else if m < i₁ + (j₂ - j₁) then j₁ + (m - (i₁ + (j₂ - i₂)))
  else if m < j₂ then i₁ + (m - (i₁ + (j₂ - j₁)))
  else m

private lemma blockInterchangeIdx_lt {N i₁ j₁ i₂ j₂ m : ℕ}
    (h : i₁ < j₁ ∧ j₁ ≤ i₂ ∧ i₂ < j₂ ∧ j₂ ≤ N) (hm : m < N) :
    blockInterchangeIdx i₁ j₁ i₂ j₂ m < N := by
  dsimp only [blockInterchangeIdx]; split_ifs <;> omega

private lemma blockInterchangeIdx_dual {i₁ j₁ i₂ j₂ : ℕ}
    (h : i₁ < j₁ ∧ j₁ ≤ i₂ ∧ i₂ < j₂) (m : ℕ) :
    blockInterchangeIdx i₁ (i₁ + (j₂ - i₂)) (i₁ + (j₂ - j₁)) j₂
      (blockInterchangeIdx i₁ j₁ i₂ j₂ m) = m := by
  dsimp only [blockInterchangeIdx]; split_ifs <;> omega

/-- Position-rearrangement permutation on `Fin N` swapping the disjoint half-open blocks
`[i₁, j₁)` and `[i₂, j₂)` (keeping `[j₁, i₂)` in between) when `i₁ < j₁ ≤ i₂ < j₂ ≤ N`. -/
def blockInterchangePerm (N i₁ j₁ i₂ j₂ : ℕ)
    (h : i₁ < j₁ ∧ j₁ ≤ i₂ ∧ i₂ < j₂ ∧ j₂ ≤ N) : Equiv.Perm (Fin N) where
  toFun m := ⟨blockInterchangeIdx i₁ j₁ i₂ j₂ m.val, blockInterchangeIdx_lt h m.isLt⟩
  invFun m := ⟨blockInterchangeIdx i₁ (i₁ + (j₂ - i₂)) (i₁ + (j₂ - j₁)) j₂ m.val,
    blockInterchangeIdx_lt ⟨by omega, by omega, by omega, h.2.2.2⟩ m.isLt⟩
  left_inv m := Fin.ext (blockInterchangeIdx_dual ⟨h.1, h.2.1, h.2.2.1⟩ m.val)
  right_inv m := Fin.ext (by
    dsimp only
    convert blockInterchangeIdx_dual (i₁ := i₁) (j₁ := i₁ + (j₂ - i₂)) (i₂ := i₁ + (j₂ - j₁))
      (j₂ := j₂) ⟨by omega, by omega, by omega⟩ m.val using 2 <;> omega)

/-- Explicit piecewise value formula for `blockInterchangePerm`. -/
theorem blockInterchangePerm_val {N i₁ j₁ i₂ j₂ : ℕ}
    (h : i₁ < j₁ ∧ j₁ ≤ i₂ ∧ i₂ < j₂ ∧ j₂ ≤ N) (m : Fin N) :
    (blockInterchangePerm N i₁ j₁ i₂ j₂ h m).val =
      if m.val < i₁ then m.val
      else if m.val < i₁ + (j₂ - i₂) then i₂ + (m.val - i₁)
      else if m.val < i₁ + (j₂ - j₁) then j₁ + (m.val - (i₁ + (j₂ - i₂)))
      else if m.val < j₂ then i₁ + (m.val - (i₁ + (j₂ - j₁)))
      else m.val := by rfl

/-- The inverse of `blockInterchangePerm N i₁ j₁ i₂ j₂ h` is again a `blockInterchangePerm`. -/
theorem blockInterchangePerm_inv {N i₁ j₁ i₂ j₂ : ℕ}
    (h : i₁ < j₁ ∧ j₁ ≤ i₂ ∧ i₂ < j₂ ∧ j₂ ≤ N) :
    (blockInterchangePerm N i₁ j₁ i₂ j₂ h)⁻¹ =
      blockInterchangePerm N i₁ (i₁ + (j₂ - i₂)) (i₁ + (j₂ - j₁)) j₂
        ⟨by omega, by omega, by omega, h.2.2.2⟩ := by ext m; rfl

/-- Position-rearrangement permutation on `Fin N` swapping the adjacent half-open blocks `[i, j)`
and `[j, k)` when `i < j < k ≤ N`: `u * blockTranspositionPerm N i j k hik` places `u[j..k)`
before `u[i..j)`. -/
def blockTranspositionPerm (N i j k : ℕ) (hik : i < j ∧ j < k ∧ k ≤ N) : Equiv.Perm (Fin N) :=
  blockInterchangePerm N i j j k ⟨hik.1, le_rfl, hik.2.1, hik.2.2⟩

/-- Every adjacent-block `blockTranspositionPerm` is the `j₁ = i₂ = j` case of
`blockInterchangePerm`. -/
theorem blockTranspositionPerm_eq_blockInterchangePerm {N i j k : ℕ}
    (hik : i < j ∧ j < k ∧ k ≤ N) :
    blockTranspositionPerm N i j k hik =
      blockInterchangePerm N i j j k ⟨hik.1, le_rfl, hik.2.1, hik.2.2⟩ := by rfl

/-- Explicit piecewise value formula for `blockTranspositionPerm`. -/
theorem blockTranspositionPerm_val {N i j k : ℕ} (hik : i < j ∧ j < k ∧ k ≤ N) (m : Fin N) :
    (blockTranspositionPerm N i j k hik m).val =
      if m.val < i then m.val
      else if m.val < i + (k - j) then j + (m.val - i)
      else if m.val < k then i + (m.val - (i + (k - j)))
      else m.val := by
  rw [blockTranspositionPerm_eq_blockInterchangePerm, blockInterchangePerm_val]
  split_ifs <;> omega

/-- Right-multiplying `u` by `blockTranspositionPerm N i j k hik` places `u[j..k)` into
`[i, i + (k - j))`. -/
theorem mul_blockTranspositionPerm_first_block {N i j k : ℕ} (hik : i < j ∧ j < k ∧ k ≤ N)
    (u : Equiv.Perm (Fin N)) {r : ℕ} (hr : r < k - j) :
    (u * blockTranspositionPerm N i j k hik) ⟨i + r, by omega⟩ = u ⟨j + r, by omega⟩ := by
  rw [Equiv.Perm.mul_apply]; congr 1; ext
  rw [blockTranspositionPerm_val]; dsimp only; split_ifs <;> omega

/-- Right-multiplying `u` by `blockTranspositionPerm N i j k hik` places `u[i..j)` into
`[i + (k - j), k)`. -/
theorem mul_blockTranspositionPerm_second_block {N i j k : ℕ} (hik : i < j ∧ j < k ∧ k ≤ N)
    (u : Equiv.Perm (Fin N)) {r : ℕ} (hr : r < j - i) :
    (u * blockTranspositionPerm N i j k hik) ⟨i + (k - j) + r, by omega⟩ =
      u ⟨i + r, by omega⟩ := by
  rw [Equiv.Perm.mul_apply]; congr 1; ext
  rw [blockTranspositionPerm_val]; dsimp only; split_ifs <;> omega

/-- The inverse of `blockTranspositionPerm N i j k hik` is
`blockTranspositionPerm N i (i + (k - j)) k`. -/
theorem blockTranspositionPerm_inv {N i j k : ℕ} (hik : i < j ∧ j < k ∧ k ≤ N) :
    (blockTranspositionPerm N i j k hik)⁻¹ =
      blockTranspositionPerm N i (i + (k - j)) k ⟨by omega, by omega, hik.2.2⟩ := by
  rw [blockTranspositionPerm_eq_blockInterchangePerm, blockInterchangePerm_inv,
    blockTranspositionPerm_eq_blockInterchangePerm]

/-- Predicate characterizing position-rearrangement block transpositions in `Equiv.Perm (Fin N)`. -/
def IsBlockTransposition {N : ℕ} (τ : Equiv.Perm (Fin N)) : Prop :=
  ∃ i j k : ℕ, ∃ h : i < j ∧ j < k ∧ k ≤ N, τ = blockTranspositionPerm N i j k h

/-- Definitional unfolding of `Papers.arxiv_2407_10024.IsBlockTransposition`. -/
theorem isBlockTransposition_def {N : ℕ} (τ : Equiv.Perm (Fin N)) :
    IsBlockTransposition τ =
      (∃ i j k : ℕ, ∃ h : i < j ∧ j < k ∧ k ≤ N, τ = blockTranspositionPerm N i j k h) := by rfl

/-- Equivalence characterization of `Papers.arxiv_2407_10024.IsBlockTransposition`. -/
@[simp, grind =] theorem isBlockTransposition_iff {N : ℕ} {τ : Equiv.Perm (Fin N)} :
    IsBlockTransposition τ ↔
      ∃ i j k : ℕ, ∃ h : i < j ∧ j < k ∧ k ≤ N, τ = blockTranspositionPerm N i j k h := by rfl

/-- The inverse of a block transposition is a block transposition. -/
theorem IsBlockTransposition.inv {N : ℕ} {τ : Equiv.Perm (Fin N)} (hτ : IsBlockTransposition τ) :
    IsBlockTransposition τ⁻¹ := by
  obtain ⟨i, j, k, h, rfl⟩ := hτ
  exact ⟨i, i + (k - j), k, ⟨by omega, by omega, h.2.2⟩, blockTranspositionPerm_inv h⟩

/-- Predicate characterizing position-rearrangement block interchanges in `Equiv.Perm (Fin N)`. -/
def IsBlockInterchange {N : ℕ} (τ : Equiv.Perm (Fin N)) : Prop :=
  ∃ i₁ j₁ i₂ j₂ : ℕ, ∃ h : i₁ < j₁ ∧ j₁ ≤ i₂ ∧ i₂ < j₂ ∧ j₂ ≤ N,
    τ = blockInterchangePerm N i₁ j₁ i₂ j₂ h

/-- Definitional unfolding of `Papers.arxiv_2407_10024.IsBlockInterchange`. -/
theorem isBlockInterchange_def {N : ℕ} (τ : Equiv.Perm (Fin N)) :
    IsBlockInterchange τ =
      (∃ i₁ j₁ i₂ j₂ : ℕ, ∃ h : i₁ < j₁ ∧ j₁ ≤ i₂ ∧ i₂ < j₂ ∧ j₂ ≤ N,
        τ = blockInterchangePerm N i₁ j₁ i₂ j₂ h) := by rfl

/-- Equivalence characterization of `Papers.arxiv_2407_10024.IsBlockInterchange`. -/
@[simp, grind =] theorem isBlockInterchange_iff {N : ℕ} {τ : Equiv.Perm (Fin N)} :
    IsBlockInterchange τ ↔
      ∃ i₁ j₁ i₂ j₂ : ℕ, ∃ h : i₁ < j₁ ∧ j₁ ≤ i₂ ∧ i₂ < j₂ ∧ j₂ ≤ N,
        τ = blockInterchangePerm N i₁ j₁ i₂ j₂ h := by rfl

/-- Every block transposition is a block interchange with empty middle block (`j₁ = i₂`). -/
theorem IsBlockTransposition.isBlockInterchange {N : ℕ} {τ : Equiv.Perm (Fin N)}
    (hτ : IsBlockTransposition τ) : IsBlockInterchange τ := by
  obtain ⟨i, j, k, h, rfl⟩ := hτ
  exact ⟨i, j, j, k, ⟨h.1, le_rfl, h.2.1, h.2.2⟩, blockTranspositionPerm_eq_blockInterchangePerm h⟩

/-- The inverse of a block interchange is a block interchange. -/
theorem IsBlockInterchange.inv {N : ℕ} {τ : Equiv.Perm (Fin N)} (hτ : IsBlockInterchange τ) :
    IsBlockInterchange τ⁻¹ := by
  obtain ⟨i₁, j₁, i₂, j₂, h, rfl⟩ := hτ
  exact ⟨i₁, i₁ + (j₂ - i₂), i₁ + (j₂ - j₁), j₂,
    ⟨by omega, by omega, by omega, h.2.2.2⟩, blockInterchangePerm_inv h⟩

/-- Single-step relation `v = u * τ` for sorting by adjacent block transpositions. -/
def BlockTranspositionStep {N : ℕ} (u v : Equiv.Perm (Fin N)) : Prop :=
  ∃ τ : Equiv.Perm (Fin N), IsBlockTransposition τ ∧ v = u * τ

/-- Definitional unfolding of `Papers.arxiv_2407_10024.BlockTranspositionStep`. -/
theorem blockTranspositionStep_def {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    BlockTranspositionStep u v =
      (∃ τ : Equiv.Perm (Fin N), IsBlockTransposition τ ∧ v = u * τ) := by rfl

/-- Single-step relation `v = u * τ` for sorting by block interchanges. -/
def BlockInterchangeStep {N : ℕ} (u v : Equiv.Perm (Fin N)) : Prop :=
  ∃ τ : Equiv.Perm (Fin N), IsBlockInterchange τ ∧ v = u * τ

/-- Definitional unfolding of `Papers.arxiv_2407_10024.BlockInterchangeStep`. -/
theorem blockInterchangeStep_def {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    BlockInterchangeStep u v =
      (∃ τ : Equiv.Perm (Fin N), IsBlockInterchange τ ∧ v = u * τ) := by rfl

/-- Every adjacent transposition `Equiv.swap ⟨m, _⟩ ⟨m + 1, _⟩` is a block transposition. -/
theorem swap_succ_eq_blockTranspositionPerm {N m : ℕ} (hm : m + 1 < N) :
    Equiv.swap (⟨m, by omega⟩ : Fin N) ⟨m + 1, hm⟩ =
      blockTranspositionPerm N m (m + 1) (m + 2) ⟨by omega, by omega, by omega⟩ := by
  ext x; rw [blockTranspositionPerm_val]
  by_cases h1 : x = ⟨m, by omega⟩
  · subst h1; rw [Equiv.swap_apply_left]; dsimp; split_ifs <;> omega
  · by_cases h2 : x = ⟨m + 1, hm⟩
    · subst h2; rw [Equiv.swap_apply_right]; dsimp; split_ifs <;> omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hx1 : x.val ≠ m := fun h ↦ h1 (Fin.ext h)
      have hx2 : x.val ≠ m + 1 := fun h ↦ h2 (Fin.ext h)
      split_ifs <;> omega

private lemma exists_list_isBlockTransposition_eq_swap {N : ℕ} (a b : Fin N) :
    ∃ L : List (Equiv.Perm (Fin N)), (∀ τ ∈ L, IsBlockTransposition τ) ∧
      L.prod = Equiv.swap a b := by
  wlog hab : a.val ≤ b.val generalizing a b
  · obtain ⟨L, hL, hprod⟩ := this b a (by omega)
    exact ⟨L, hL, hprod.trans (Equiv.swap_comm b a)⟩
  rcases eq_or_lt_of_le hab with heq | hlt
  · have hab_eq : a = b := Fin.ext heq
    subst hab_eq; exact ⟨[], by simp, by ext x; simp⟩
  · by_cases h1 : a.val + 1 = b.val
    · have ha1 : a.val + 1 < N := by omega
      have hb_eq : b = ⟨a.val + 1, ha1⟩ := Fin.ext h1.symm
      refine ⟨[Equiv.swap ⟨a.val, a.isLt⟩ ⟨a.val + 1, ha1⟩], fun τ hτ ↦ ?_, ?_⟩
      · rw [List.mem_singleton.mp hτ]
        exact ⟨a.val, a.val + 1, a.val + 2, ⟨by omega, by omega, by omega⟩,
          swap_succ_eq_blockTranspositionPerm ha1⟩
      · rw [List.prod_singleton, hb_eq]
    · let τ₁ := blockTranspositionPerm N a.val (a.val + 1) (b.val + 1)
        ⟨by omega, by omega, by omega⟩
      let τ₂ := blockTranspositionPerm N a.val (b.val - 1) b.val ⟨by omega, by omega, by omega⟩
      refine ⟨[τ₁, τ₂], fun τ hτ ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hτ with rfl | hτ'
        · exact ⟨_, _, _, _, rfl⟩
        · obtain rfl := List.mem_singleton.mp hτ'; exact ⟨_, _, _, _, rfl⟩
      · rw [List.prod_cons, List.prod_singleton]
        ext x; rw [Equiv.Perm.mul_apply, blockTranspositionPerm_val, blockTranspositionPerm_val]
        by_cases hxa : x = a
        · subst hxa; rw [Equiv.swap_apply_left]; split_ifs <;> omega
        · by_cases hxb : x = b
          · subst hxb; rw [Equiv.swap_apply_right]; split_ifs <;> omega
          · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
            have hne_a : x.val ≠ a.val := fun h ↦ hxa (Fin.ext h)
            have hne_b : x.val ≠ b.val := fun h ↦ hxb (Fin.ext h)
            split_ifs <;> omega

/-- Block transpositions generate `Equiv.Perm (Fin N)`. -/
theorem exists_list_isBlockTransposition_mul_eq {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    ∃ L : List (Equiv.Perm (Fin N)), (∀ τ ∈ L, IsBlockTransposition τ) ∧ v = u * L.prod := by
  suffices ∀ σ : Equiv.Perm (Fin N),
      ∃ L : List (Equiv.Perm (Fin N)), (∀ τ ∈ L, IsBlockTransposition τ) ∧ L.prod = σ by
    obtain ⟨L, hL, hprod⟩ := this (u⁻¹ * v); exact ⟨L, hL, by rw [hprod]; group⟩
  intro σ
  refine Equiv.Perm.swap_induction_on σ ⟨[], by simp, by simp⟩ fun f x y _ ⟨L, hL, hprod⟩ ↦ ?_
  obtain ⟨L_sw, hL_sw, hprod_sw⟩ := exists_list_isBlockTransposition_eq_swap x y
  exact ⟨L_sw ++ L, fun τ hτ ↦ (List.mem_append.mp hτ).elim (hL_sw τ) (hL τ),
    by rw [List.prod_append, hprod_sw, hprod]⟩

/-- Block interchanges generate `Equiv.Perm (Fin N)`. -/
theorem exists_list_isBlockInterchange_mul_eq {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    ∃ L : List (Equiv.Perm (Fin N)), (∀ τ ∈ L, IsBlockInterchange τ) ∧ v = u * L.prod := by
  obtain ⟨L, hL, hv⟩ := exists_list_isBlockTransposition_mul_eq u v
  exact ⟨L, fun τ hτ ↦ (hL τ hτ).isBlockInterchange, hv⟩

section GenDistHelpers

private noncomputable def genDist {N : ℕ} (P : Equiv.Perm (Fin N) → Prop)
    (u v : Equiv.Perm (Fin N)) : ℕ :=
  sInf {t : ℕ | ∃ L : List (Equiv.Perm (Fin N)),
    L.length = t ∧ (∀ τ ∈ L, P τ) ∧ v = u * L.prod}

private lemma genDist_mem {N : ℕ} {P : Equiv.Perm (Fin N) → Prop}
    (hgen : ∀ u v : Equiv.Perm (Fin N),
      ∃ L : List (Equiv.Perm (Fin N)), (∀ τ ∈ L, P τ) ∧ v = u * L.prod)
    (u v : Equiv.Perm (Fin N)) :
    ∃ L : List (Equiv.Perm (Fin N)),
      L.length = genDist P u v ∧ (∀ τ ∈ L, P τ) ∧ v = u * L.prod := by
  obtain ⟨L, hL, hv⟩ := hgen u v
  have hne : {t : ℕ | ∃ L : List (Equiv.Perm (Fin N)),
      L.length = t ∧ (∀ τ ∈ L, P τ) ∧ v = u * L.prod}.Nonempty := ⟨L.length, L, rfl, hL, hv⟩
  exact Nat.sInf_mem hne

private lemma genDist_le_of_list {N : ℕ} {P : Equiv.Perm (Fin N) → Prop}
    {u v : Equiv.Perm (Fin N)} {L : List (Equiv.Perm (Fin N))}
    (hL : ∀ τ ∈ L, P τ) (hv : v = u * L.prod) : genDist P u v ≤ L.length :=
  Nat.sInf_le ⟨L, rfl, hL, hv⟩

private lemma genDist_self {N : ℕ} (P : Equiv.Perm (Fin N) → Prop) (u : Equiv.Perm (Fin N)) :
    genDist P u u = 0 :=
  Nat.eq_zero_of_le_zero (genDist_le_of_list (L := []) (by simp) (by simp))

private lemma genDist_eq_zero_iff {N : ℕ} {P : Equiv.Perm (Fin N) → Prop}
    (hgen : ∀ u v : Equiv.Perm (Fin N),
      ∃ L : List (Equiv.Perm (Fin N)), (∀ τ ∈ L, P τ) ∧ v = u * L.prod)
    {u v : Equiv.Perm (Fin N)} : genDist P u v = 0 ↔ u = v := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ genDist_self P u⟩
  obtain ⟨L, hlen, -, hv⟩ := genDist_mem hgen u v
  rw [List.eq_nil_of_length_eq_zero (hlen.trans h0), List.prod_nil, mul_one] at hv
  exact hv.symm

private lemma genDist_comm {N : ℕ} {P : Equiv.Perm (Fin N) → Prop}
    (hgen : ∀ u v : Equiv.Perm (Fin N),
      ∃ L : List (Equiv.Perm (Fin N)), (∀ τ ∈ L, P τ) ∧ v = u * L.prod)
    (hinv : ∀ {τ : Equiv.Perm (Fin N)}, P τ → P τ⁻¹) (u v : Equiv.Perm (Fin N)) :
    genDist P u v = genDist P v u := by
  suffices ∀ a b : Equiv.Perm (Fin N), genDist P b a ≤ genDist P a b from
    le_antisymm (this v u) (this u v)
  intro a b
  obtain ⟨L, hlen, hL, hb⟩ := genDist_mem hgen a b
  let L' := (L.map fun τ ↦ τ⁻¹).reverse
  have hL' : ∀ τ ∈ L', P τ := fun τ hτ ↦ by
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hτ); exact hinv (hL σ hσ)
  have ha : a = b * L'.prod := by
    rw [hb, ← List.prod_inv_reverse, mul_assoc, mul_inv_cancel, mul_one]
  exact (genDist_le_of_list hL' ha).trans_eq (by simp [L', hlen])

private lemma genDist_triangle {N : ℕ} {P : Equiv.Perm (Fin N) → Prop}
    (hgen : ∀ u v : Equiv.Perm (Fin N),
      ∃ L : List (Equiv.Perm (Fin N)), (∀ τ ∈ L, P τ) ∧ v = u * L.prod)
    (u v w : Equiv.Perm (Fin N)) : genDist P u w ≤ genDist P u v + genDist P v w := by
  obtain ⟨L₁, hlen₁, hL₁, hv⟩ := genDist_mem hgen u v
  obtain ⟨L₂, hlen₂, hL₂, hw⟩ := genDist_mem hgen v w
  exact (genDist_le_of_list (L := L₁ ++ L₂)
    (fun τ hτ ↦ (List.mem_append.mp hτ).elim (hL₁ τ) (hL₂ τ))
    (by rw [List.prod_append, ← mul_assoc, ← hv, hw])).trans_eq
    (by rw [List.length_append, hlen₁, hlen₂])

private lemma genDist_mul_left {N : ℕ} (P : Equiv.Perm (Fin N) → Prop)
    (r u v : Equiv.Perm (Fin N)) : genDist P (r * u) (r * v) = genDist P u v := by
  dsimp only [genDist]; congr 1; ext t; simp only [Set.mem_ofPred_eq, mul_assoc, mul_right_inj]

private lemma genDist_mono {N : ℕ} {P Q : Equiv.Perm (Fin N) → Prop}
    (hgenP : ∀ u v : Equiv.Perm (Fin N),
      ∃ L : List (Equiv.Perm (Fin N)), (∀ τ ∈ L, P τ) ∧ v = u * L.prod)
    (hPQ : ∀ {τ : Equiv.Perm (Fin N)}, P τ → Q τ) (u v : Equiv.Perm (Fin N)) :
    genDist Q u v ≤ genDist P u v := by
  obtain ⟨L, hlen, hL, hv⟩ := genDist_mem hgenP u v
  exact hlen ▸ genDist_le_of_list (fun τ hτ ↦ hPQ (hL τ hτ)) hv

end GenDistHelpers

/-- Block transposition distance $\mathrm{btd}(u, v)$ between `u, v : Equiv.Perm (Fin N)`. -/
noncomputable def btdDist {N : ℕ} (u v : Equiv.Perm (Fin N)) : ℕ :=
  sInf {t : ℕ | ∃ L : List (Equiv.Perm (Fin N)),
    L.length = t ∧ (∀ τ ∈ L, IsBlockTransposition τ) ∧ v = u * L.prod}

/-- Definitional unfolding of `Papers.arxiv_2407_10024.btdDist`. -/
theorem btdDist_def {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    btdDist u v = sInf {t : ℕ | ∃ L : List (Equiv.Perm (Fin N)),
      L.length = t ∧ (∀ τ ∈ L, IsBlockTransposition τ) ∧ v = u * L.prod} := by rfl

/-- Realizing sequence of `btdDist u v` block transpositions turning `u` into `v`. -/
theorem exists_list_btdDist {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    ∃ L : List (Equiv.Perm (Fin N)),
      L.length = btdDist u v ∧ (∀ τ ∈ L, IsBlockTransposition τ) ∧ v = u * L.prod :=
  genDist_mem exists_list_isBlockTransposition_mul_eq u v

/-- Upper-bounding `btdDist u v` from a sequence of block transpositions turning `u` into `v`. -/
theorem btdDist_le_of_list {N : ℕ} {u v : Equiv.Perm (Fin N)} {L : List (Equiv.Perm (Fin N))}
    (hL : ∀ τ ∈ L, IsBlockTransposition τ) (hv : v = u * L.prod) : btdDist u v ≤ L.length :=
  genDist_le_of_list hL hv

/-- Block transposition distance from a permutation to itself is `0`. -/
@[simp, grind =] theorem btdDist_self {N : ℕ} (u : Equiv.Perm (Fin N)) : btdDist u u = 0 :=
  genDist_self IsBlockTransposition u

/-- `btdDist u v = 0` if and only if `u = v`. -/
theorem btdDist_eq_zero_iff {N : ℕ} {u v : Equiv.Perm (Fin N)} : btdDist u v = 0 ↔ u = v :=
  genDist_eq_zero_iff exists_list_isBlockTransposition_mul_eq

/-- Symmetry of block transposition distance: $\mathrm{btd}(u, v) = \mathrm{btd}(v, u)$. -/
theorem btdDist_comm {N : ℕ} (u v : Equiv.Perm (Fin N)) : btdDist u v = btdDist v u :=
  genDist_comm exists_list_isBlockTransposition_mul_eq IsBlockTransposition.inv u v

/-- Triangle inequality for block transposition distance. -/
theorem btdDist_triangle {N : ℕ} (u v w : Equiv.Perm (Fin N)) :
    btdDist u w ≤ btdDist u v + btdDist v w :=
  genDist_triangle exists_list_isBlockTransposition_mul_eq u v w

/-- Left-invariance of block transposition distance:
$\mathrm{btd}(r u, r v) = \mathrm{btd}(u, v)$. -/
@[simp, grind =] theorem btdDist_mul_left {N : ℕ} (r u v : Equiv.Perm (Fin N)) :
    btdDist (r * u) (r * v) = btdDist u v :=
  genDist_mul_left IsBlockTransposition r u v

/-- Block transposition sorting distance $\mathrm{btd}(u) = \mathrm{btd}(u, \mathrm{id})$. -/
noncomputable def btd {N : ℕ} (u : Equiv.Perm (Fin N)) : ℕ := btdDist u 1

/-- Definitional unfolding of `Papers.arxiv_2407_10024.btd`. -/
theorem btd_def {N : ℕ} (u : Equiv.Perm (Fin N)) : btd u = btdDist u 1 := by rfl

/-- Reduction of block transposition distance via left-invariance: $\mathrm{btd}(u, v) =
\mathrm{btd}(v^{-1} u)$. -/
theorem btdDist_eq_btd_inv_mul {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    btdDist u v = btd (v⁻¹ * u) := by
  rw [btd_def, ← btdDist_mul_left v⁻¹ u v, inv_mul_cancel]

/-- The identity permutation takes `0` block transpositions to sort. -/
@[simp, grind =] theorem btd_one {N : ℕ} : btd (1 : Equiv.Perm (Fin N)) = 0 := btdDist_self 1

/-- `btd u = 0` if and only if `u = 1`. -/
theorem btd_eq_zero_iff {N : ℕ} {u : Equiv.Perm (Fin N)} : btd u = 0 ↔ u = 1 := btdDist_eq_zero_iff

/-- Sorting distance is invariant under inversion: $\mathrm{btd}(u^{-1}) = \mathrm{btd}(u)$. -/
@[simp] theorem btd_inv {N : ℕ} (u : Equiv.Perm (Fin N)) : btd u⁻¹ = btd u := by
  rw [btd_def, ← btdDist_mul_left u u⁻¹ 1, mul_inv_cancel, mul_one, btdDist_comm, btd_def]

/-- Worst-case block transposition sorting distance $\mathrm{td}(N) = \max_{u \in \mathfrak{S}_N}
\mathrm{btd}(u)$. -/
noncomputable def maxBtd (N : ℕ) : ℕ :=
  (Finset.univ : Finset (Equiv.Perm (Fin N))).sup btd

/-- Definitional unfolding of `Papers.arxiv_2407_10024.maxBtd`. -/
theorem maxBtd_def (N : ℕ) :
    maxBtd N = (Finset.univ : Finset (Equiv.Perm (Fin N))).sup btd := by rfl

/-- Every permutation `u : Equiv.Perm (Fin N)` satisfies `btd u ≤ maxBtd N`. -/
theorem btd_le_maxBtd {N : ℕ} (u : Equiv.Perm (Fin N)) : btd u ≤ maxBtd N :=
  Finset.le_sup (Finset.mem_univ u)

/-- `maxBtd N` is the greatest element of `{btd u | u : Equiv.Perm (Fin N)}`. -/
theorem isGreatest_maxBtd (N : ℕ) : IsGreatest (Set.range (btd (N := N))) (maxBtd N) := by
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Equiv.Perm (Fin N))) Finset.univ_nonempty btd
  exact ⟨⟨u, hu.symm⟩, by rintro _ ⟨v, rfl⟩; exact btd_le_maxBtd v⟩

/-- Block interchange distance $\mathrm{bid}(u, v)$ between `u, v : Equiv.Perm (Fin N)`. -/
noncomputable def bidDist {N : ℕ} (u v : Equiv.Perm (Fin N)) : ℕ :=
  sInf {t : ℕ | ∃ L : List (Equiv.Perm (Fin N)),
    L.length = t ∧ (∀ τ ∈ L, IsBlockInterchange τ) ∧ v = u * L.prod}

/-- Definitional unfolding of `Papers.arxiv_2407_10024.bidDist`. -/
theorem bidDist_def {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    bidDist u v = sInf {t : ℕ | ∃ L : List (Equiv.Perm (Fin N)),
      L.length = t ∧ (∀ τ ∈ L, IsBlockInterchange τ) ∧ v = u * L.prod} := by rfl

/-- Realizing sequence of `bidDist u v` block interchanges turning `u` into `v`. -/
theorem exists_list_bidDist {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    ∃ L : List (Equiv.Perm (Fin N)),
      L.length = bidDist u v ∧ (∀ τ ∈ L, IsBlockInterchange τ) ∧ v = u * L.prod :=
  genDist_mem exists_list_isBlockInterchange_mul_eq u v

/-- Upper-bounding `bidDist u v` from a sequence of block interchanges turning `u` into `v`. -/
theorem bidDist_le_of_list {N : ℕ} {u v : Equiv.Perm (Fin N)} {L : List (Equiv.Perm (Fin N))}
    (hL : ∀ τ ∈ L, IsBlockInterchange τ) (hv : v = u * L.prod) : bidDist u v ≤ L.length :=
  genDist_le_of_list hL hv

/-- Block interchange distance from a permutation to itself is `0`. -/
@[simp, grind =] theorem bidDist_self {N : ℕ} (u : Equiv.Perm (Fin N)) : bidDist u u = 0 :=
  genDist_self IsBlockInterchange u

/-- Left-invariance of block interchange distance: $\mathrm{bid}(r u, r v) = \mathrm{bid}(u, v)$. -/
@[simp, grind =] theorem bidDist_mul_left {N : ℕ} (r u v : Equiv.Perm (Fin N)) :
    bidDist (r * u) (r * v) = bidDist u v :=
  genDist_mul_left IsBlockInterchange r u v

/-- Block interchange distance is bounded above by block transposition distance. -/
theorem bidDist_le_btdDist {N : ℕ} (u v : Equiv.Perm (Fin N)) : bidDist u v ≤ btdDist u v :=
  genDist_mono exists_list_isBlockTransposition_mul_eq IsBlockTransposition.isBlockInterchange u v

/-- Block interchange sorting distance $\mathrm{bid}(u) = \mathrm{bid}(u, \mathrm{id})$. -/
noncomputable def bid {N : ℕ} (u : Equiv.Perm (Fin N)) : ℕ := bidDist u 1

/-- Definitional unfolding of `Papers.arxiv_2407_10024.bid`. -/
theorem bid_def {N : ℕ} (u : Equiv.Perm (Fin N)) : bid u = bidDist u 1 := by rfl

/-- Reduction of block interchange distance via left-invariance: $\mathrm{bid}(u, v) =
\mathrm{bid}(v^{-1} u)$. -/
theorem bidDist_eq_bid_inv_mul {N : ℕ} (u v : Equiv.Perm (Fin N)) :
    bidDist u v = bid (v⁻¹ * u) := by
  rw [bid_def, ← bidDist_mul_left v⁻¹ u v, inv_mul_cancel]

/-- The identity permutation takes `0` block interchanges to sort. -/
@[simp, grind =] theorem bid_one {N : ℕ} : bid (1 : Equiv.Perm (Fin N)) = 0 := bidDist_self 1

/-- `bid u = 0` if and only if `u = 1`. -/
theorem bid_eq_zero_iff {N : ℕ} {u : Equiv.Perm (Fin N)} : bid u = 0 ↔ u = 1 :=
  genDist_eq_zero_iff exists_list_isBlockInterchange_mul_eq

/-- Every permutation requires at most as many block interchanges to sort as block
transpositions: $\mathrm{bid}(u) \le \mathrm{btd}(u)$. -/
theorem bid_le_btd {N : ℕ} (u : Equiv.Perm (Fin N)) : bid u ≤ btd u := bidDist_le_btdDist u 1

/-! ### 2. Christie's commutator bijection $C$ -/

/-- Group monomorphism $\mathfrak{S}_N \hookrightarrow \mathfrak{S}_{N+1}$ fixing $0$ and acting as
`Fin.succ ∘ u` on `{1, …, N}`. -/
def liftPermSucc {N : ℕ} : Equiv.Perm (Fin N) →* Equiv.Perm (Fin (N + 1)) where
  toFun u :=
    { toFun := Fin.cases 0 (fun m ↦ (u m).succ)
      invFun := Fin.cases 0 (fun m ↦ (u.symm m).succ)
      left_inv := fun x ↦ Fin.cases rfl (fun m ↦ by simp) x
      right_inv := fun x ↦ Fin.cases rfl (fun m ↦ by simp) x }
  map_one' := by ext x; exact Fin.cases rfl (fun _ ↦ rfl) x
  map_mul' u v := by ext x; exact Fin.cases rfl (fun _ ↦ rfl) x

/-- `liftPermSucc u` fixes `0 : Fin (N + 1)`. -/
@[simp, grind =] theorem liftPermSucc_zero {N : ℕ} (u : Equiv.Perm (Fin N)) :
    liftPermSucc u 0 = 0 := by rfl

/-- On `m.succ`, `liftPermSucc u` evaluates to `(u m).succ`. -/
@[simp, grind =] theorem liftPermSucc_succ {N : ℕ} (u : Equiv.Perm (Fin N)) (m : Fin N) :
    liftPermSucc u m.succ = (u m).succ := by rfl

/-- `liftPermSucc` is injective on `Equiv.Perm (Fin N)`. -/
theorem liftPermSucc_injective {N : ℕ} : Function.Injective (liftPermSucc (N := N)) := by
  intro u v huv; ext m : 1
  exact Fin.succ_injective N (by simpa using DFunLike.congr_fun huv m.succ)

/-- The maximal $(N + 1)$-cycle $z(u) = \hat{u} \cdot (\mathrm{finRotate}(N + 1))^{-1} \cdot
\hat{u}^{-1}$ associated to $u \in \mathfrak{S}_N$. -/
def christieCycle {N : ℕ} (u : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N + 1)) :=
  liftPermSucc u * (finRotate (N + 1))⁻¹ * (liftPermSucc u)⁻¹

/-- Definitional unfolding of `Papers.arxiv_2407_10024.christieCycle`. -/
theorem christieCycle_def {N : ℕ} (u : Equiv.Perm (Fin N)) :
    christieCycle u = liftPermSucc u * (finRotate (N + 1))⁻¹ * (liftPermSucc u)⁻¹ := by rfl

/-- At the identity permutation, `christieCycle 1 = (finRotate (N + 1))⁻¹`. -/
@[simp] theorem christieCycle_one {N : ℕ} :
    christieCycle (1 : Equiv.Perm (Fin N)) = (finRotate (N + 1))⁻¹ := by simp [christieCycle_def]

/-- For every $u \in \mathfrak{S}_N$, `christieCycle u` belongs to `fullCycles (N + 1)`. -/
theorem christieCycle_mem_fullCycles {N : ℕ} (u : Equiv.Perm (Fin N)) :
    christieCycle u ∈ fullCycles (N + 1) := by
  rw [christieCycle_def, mem_fullCycles_iff, Equiv.Perm.parts_partition_conj,
    Equiv.Perm.parts_partition_inv]
  exact mem_fullCycles_iff.mp (finRotate_mem_fullCycles (Nat.succ_pos N))

private lemma finRotate_pow_apply_zero {N k : ℕ} (hk : k ≤ N) :
    ((finRotate (N + 1) ^ k) 0).val = k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate, ih (by omega),
      ite_eq_right (fun h ↦ by
        have hv := congrArg Fin.val h; rw [ih (by omega), Fin.val_last] at hv; omega)]

/-- `christieCycle` is injective on `Equiv.Perm (Fin N)`. -/
theorem christieCycle_injective {N : ℕ} : Function.Injective (christieCycle (N := N)) := by
  intro u v huv
  let w : Equiv.Perm (Fin (N + 1)) := (liftPermSucc u)⁻¹ * liftPermSucc v
  have hw_comm_inv : w * (finRotate (N + 1))⁻¹ = (finRotate (N + 1))⁻¹ * w := by
    calc w * (finRotate (N + 1))⁻¹
        = (liftPermSucc u)⁻¹ * (christieCycle v * liftPermSucc v) := by
          simp only [w, christieCycle_def]; group
      _ = (liftPermSucc u)⁻¹ * (christieCycle u * liftPermSucc v) := by rw [huv]
      _ = (finRotate (N + 1))⁻¹ * w := by simp only [w, christieCycle_def]; group
  have hw_comm : ∀ x : Fin (N + 1), w (finRotate (N + 1) x) = finRotate (N + 1) (w x) := fun x ↦ by
    have hmul : finRotate (N + 1) * w = w * finRotate (N + 1) := by
      calc finRotate (N + 1) * w
          = finRotate (N + 1) * (w * (finRotate (N + 1))⁻¹) * finRotate (N + 1) := by group
        _ = finRotate (N + 1) * ((finRotate (N + 1))⁻¹ * w) * finRotate (N + 1) := by
          rw [hw_comm_inv]
        _ = w * finRotate (N + 1) := by group
    exact (DFunLike.congr_fun hmul x).symm
  have hw0 : w 0 = 0 := by
    simp only [w, Equiv.Perm.mul_apply, liftPermSucc_zero]
    exact (liftPermSucc u).symm_apply_eq.mpr (liftPermSucc_zero u).symm
  have hw_pow : ∀ k : ℕ, w ((finRotate (N + 1) ^ k) 0) = (finRotate (N + 1) ^ k) 0 := by
    intro k; induction k with
    | zero => simpa using hw0
    | succ k ih =>
      have hstep : (finRotate (N + 1) ^ (k + 1)) 0 =
          finRotate (N + 1) ((finRotate (N + 1) ^ k) 0) := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [hstep, hw_comm, ih]
  have hw_one : w = 1 := by
    ext x
    have hx : (finRotate (N + 1) ^ x.val) 0 = x :=
      Fin.ext (finRotate_pow_apply_zero (Nat.lt_succ_iff.mp x.isLt))
    simpa [hx] using congrArg Fin.val (hw_pow x.val)
  exact liftPermSucc_injective (inv_mul_eq_one.mp hw_one)

/-- Bundled bijection between $\mathfrak{S}_N$ and `fullCycles (N + 1)` via `christieCycle`. -/
noncomputable def christieCycleEquiv (N : ℕ) : Equiv.Perm (Fin N) ≃ fullCycles (N + 1) :=
  Equiv.ofBijective (fun u ↦ ⟨christieCycle u, christieCycle_mem_fullCycles u⟩)
    (Fintype.bijective_iff_injective_and_card _ |>.mpr
      ⟨fun _ _ h ↦ christieCycle_injective (Subtype.ext_iff.mp h), by
        rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_coe,
          card_fullCycles (Nat.succ_pos N)]; rfl⟩)

/-- Coercing `christieCycleEquiv N u` gives `christieCycle u`. -/
@[simp, grind =] theorem coe_christieCycleEquiv_apply {N : ℕ} (u : Equiv.Perm (Fin N)) :
    (christieCycleEquiv N u : Equiv.Perm (Fin (N + 1))) = christieCycle u := by rfl

/-- **Christie's map** $C(u) = \mathrm{finRotate}(N + 1) \cdot z(u) = [\mathrm{finRotate}(N + 1),
\hat{u}]$. -/
def christieMap {N : ℕ} (u : Equiv.Perm (Fin N)) : Equiv.Perm (Fin (N + 1)) :=
  finRotate (N + 1) * christieCycle u

/-- Definitional unfolding of `Papers.arxiv_2407_10024.christieMap`. -/
theorem christieMap_def {N : ℕ} (u : Equiv.Perm (Fin N)) :
    christieMap u = finRotate (N + 1) * christieCycle u := by rfl

/-- Explicit commutator formula $C(u) = s_0 \hat{u} s_0^{-1} \hat{u}^{-1}$ for `christieMap`. -/
theorem christieMap_eq_commutator {N : ℕ} (u : Equiv.Perm (Fin N)) :
    christieMap u =
      finRotate (N + 1) * liftPermSucc u * (finRotate (N + 1))⁻¹ * (liftPermSucc u)⁻¹ := by
  rw [christieMap_def, christieCycle_def]; group

/-- Christie's map sends the identity permutation to the identity permutation. -/
@[simp, grind =] theorem christieMap_one {N : ℕ} : christieMap (1 : Equiv.Perm (Fin N)) = 1 := by
  simp [christieMap_def]

/-- Christie's map is injective on `Equiv.Perm (Fin N)`. -/
theorem christieMap_injective {N : ℕ} : Function.Injective (christieMap (N := N)) :=
  (mul_right_injective (finRotate (N + 1))).comp christieCycle_injective

/-- `christieMap u = 1` if and only if `u = 1`. -/
@[simp] theorem christieMap_eq_one_iff {N : ℕ} {u : Equiv.Perm (Fin N)} :
    christieMap u = 1 ↔ u = 1 :=
  ⟨fun h ↦ christieMap_injective (h.trans christieMap_one.symm), fun h ↦ h ▸ christieMap_one⟩

/-- Every image `christieMap u` is an even permutation (`sign = 1`). -/
@[simp] theorem sign_christieMap {N : ℕ} (u : Equiv.Perm (Fin N)) :
    Equiv.Perm.sign (christieMap u) = 1 := by
  rw [christieMap_eq_commutator]; simp only [map_mul, map_inv]
  rw [mul_right_comm _ _ _⁻¹, mul_inv_cancel_right, mul_inv_cancel]

/-- Right-multiplication covariance:
$C(u \tau) = C(u) \cdot (\hat{u} \, C(\tau) \, \hat{u}^{-1})$. -/
theorem christieMap_mul {N : ℕ} (u τ : Equiv.Perm (Fin N)) :
    christieMap (u * τ) =
      christieMap u * (liftPermSucc u * christieMap τ * (liftPermSucc u)⁻¹) := by
  simp only [christieMap_eq_commutator, map_mul]; group

/-- Pointwise evaluation identity $C(u)(\hat{u}(s_0(t))) = s_0(\hat{u}(t))$. -/
theorem christieMap_apply_liftPermSucc_finRotate {N : ℕ} (u : Equiv.Perm (Fin N))
    (t : Fin (N + 1)) :
    christieMap u (liftPermSucc u (finRotate (N + 1) t)) =
      finRotate (N + 1) (liftPermSucc u t) := by
  rw [christieMap_eq_commutator]; simp [Equiv.Perm.mul_apply]

/-- **Christie's bijection** between $\mathfrak{S}_N$ and the set of permutations in
$\mathfrak{S}_{N+1}$ expressible as `finRotate (N + 1) * z` for `z ∈ fullCycles (N + 1)`. -/
noncomputable def christieEquiv (N : ℕ) :
    Equiv.Perm (Fin N) ≃
      {π : Equiv.Perm (Fin (N + 1)) // ∃ z ∈ fullCycles (N + 1), π = finRotate (N + 1) * z} :=
  (christieCycleEquiv N).trans
    { toFun := fun z ↦ ⟨finRotate (N + 1) * z.1, z.1, z.2, rfl⟩
      invFun := fun π ↦ ⟨(finRotate (N + 1))⁻¹ * π.1, by
        obtain ⟨z, hz, hπ⟩ := π.2; rwa [hπ, inv_mul_cancel_left]⟩
      left_inv := fun z ↦ Subtype.ext (inv_mul_cancel_left (finRotate (N + 1)) z.1)
      right_inv := fun π ↦ Subtype.ext (mul_inv_cancel_left (finRotate (N + 1)) π.1) }

/-- Coercing `christieEquiv N u` gives `christieMap u`. -/
@[simp, grind =] theorem coe_christieEquiv_apply {N : ℕ} (u : Equiv.Perm (Fin N)) :
    (christieEquiv N u : Equiv.Perm (Fin (N + 1))) = christieMap u := by rfl

/-! ### 3. Cycle counts $\nu$, $\nu_{\mathrm{odd}}$, and the Bafna--Pevzner lower bound -/

/-- Total number of cycles $\nu(\pi)$ of $\pi \in \mathfrak{S}_M$, counting fixed points as cycles
of length $1$. -/
def totalCycleCount {M : ℕ} (π : Equiv.Perm (Fin M)) : ℕ := π.partition.parts.card

/-- Definitional unfolding of `Papers.arxiv_2407_10024.totalCycleCount`. -/
theorem totalCycleCount_def {M : ℕ} (π : Equiv.Perm (Fin M)) :
    totalCycleCount π = π.partition.parts.card := by rfl

/-- `totalCycleCount` coincides with `TauCeti.orbitCount`. -/
theorem totalCycleCount_eq_orbitCount {M : ℕ} (π : Equiv.Perm (Fin M)) :
    totalCycleCount π = TauCeti.orbitCount π :=
  (Equiv.Perm.orbitCount_eq_card_parts_partition π).symm

/-- The identity permutation on `Fin M` has `M` cycles. -/
@[simp, grind =] theorem totalCycleCount_one (M : ℕ) :
    totalCycleCount (1 : Equiv.Perm (Fin M)) = M := by
  rw [totalCycleCount_eq_orbitCount, TauCeti.orbitCount_one, Nat.card_fin]

/-- `totalCycleCount` is invariant under conjugation. -/
@[simp] theorem totalCycleCount_conj {M : ℕ} (g π : Equiv.Perm (Fin M)) :
    totalCycleCount (g * π * g⁻¹) = totalCycleCount π := by
  rw [totalCycleCount_def, Equiv.Perm.parts_partition_conj, totalCycleCount_def]

/-- Every permutation on `Fin M` has at most `M` cycles. -/
theorem totalCycleCount_le {M : ℕ} (π : Equiv.Perm (Fin M)) : totalCycleCount π ≤ M := by
  simpa [totalCycleCount_eq_orbitCount] using π.orbitCount_le_card

/-- Number of odd-length cycles $\nu_{\mathrm{odd}}(\pi)$ of $\pi \in \mathfrak{S}_M$, counting
fixed points as odd cycles of length $1$. -/
def oddCycleCount {M : ℕ} (π : Equiv.Perm (Fin M)) : ℕ := (π.partition.parts.filter Odd).card

/-- Definitional unfolding of `Papers.arxiv_2407_10024.oddCycleCount`. -/
theorem oddCycleCount_def {M : ℕ} (π : Equiv.Perm (Fin M)) :
    oddCycleCount π = (π.partition.parts.filter Odd).card := by rfl

/-- The identity permutation on `Fin M` has `M` odd cycles. -/
@[simp, grind =] theorem oddCycleCount_one (M : ℕ) :
    oddCycleCount (1 : Equiv.Perm (Fin M)) = M := by
  rw [oddCycleCount_def, Equiv.Perm.parts_partition_one, Fintype.card_fin,
    Multiset.filter_eq_self.mpr fun r hr ↦ by rw [Multiset.eq_of_mem_replicate hr]; exact odd_one,
    Multiset.card_replicate]

/-- `oddCycleCount` is invariant under conjugation. -/
@[simp] theorem oddCycleCount_conj {M : ℕ} (g π : Equiv.Perm (Fin M)) :
    oddCycleCount (g * π * g⁻¹) = oddCycleCount π := by
  rw [oddCycleCount_def, Equiv.Perm.parts_partition_conj, oddCycleCount_def]

/-- `oddCycleCount π` never exceeds `totalCycleCount π`. -/
theorem oddCycleCount_le_totalCycleCount {M : ℕ} (π : Equiv.Perm (Fin M)) :
    oddCycleCount π ≤ totalCycleCount π :=
  Multiset.card_le_card (Multiset.filter_le Odd π.partition.parts)

/-- A permutation on `Fin M` has zero odd cycles if and only if all of its cycle lengths belong to
`evenPos` ($\mathcal{E}$). -/
theorem oddCycleCount_eq_zero_iff_isAPerm_evenPos {M : ℕ} {π : Equiv.Perm (Fin M)} :
    oddCycleCount π = 0 ↔ IsAPerm evenPos π := by
  rw [oddCycleCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil, isAPerm_iff]
  refine ⟨fun h r hr ↦ mem_evenPos_iff.mpr ⟨π.partition.parts_pos hr,
      Nat.not_odd_iff_even.mp (h r hr)⟩,
    fun h r hr ↦ Nat.not_odd_iff_even.mpr (mem_evenPos_iff.mp (h r hr)).2⟩

private lemma minimalPeriod_subtypePerm_eq {α : Type*} (σ : Equiv.Perm α)
    {p : α → Prop} (hp : ∀ x, p (σ x) ↔ p x) (x : {x // p x}) :
    Function.minimalPeriod (σ.subtypePerm hp) x = Function.minimalPeriod σ x.1 := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr; intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, Subtype.ext_iff,
    Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_apply]

private lemma exists_parts_partition_mul_swap_of_sameCycle {M : ℕ}
    (σ : Equiv.Perm (Fin M)) {a b : Fin M} (hab : a ≠ b) (hsc : σ.SameCycle a b) :
    ∃ R : Multiset ℕ,
      Function.minimalPeriod (σ * Equiv.swap a b) a +
        Function.minimalPeriod (σ * Equiv.swap a b) b = Function.minimalPeriod σ a ∧
      σ.partition.parts = {Function.minimalPeriod σ a} + R ∧
      (σ * Equiv.swap a b).partition.parts =
        {Function.minimalPeriod (σ * Equiv.swap a b) a,
          Function.minimalPeriod (σ * Equiv.swap a b) b} + R := by
  classical
  let p : Fin M → Prop := fun x ↦ σ.SameCycle a x
  let τ : Equiv.Perm (Fin M) := σ * Equiv.swap a b
  have hσ : ∀ x, p (σ x) ↔ p x := fun _ ↦ Equiv.Perm.sameCycle_apply_right
  have hτ : ∀ x, p (τ x) ↔ p x := fun x ↦ by
    rcases eq_or_ne x a with rfl | hxa
    · simp only [p, τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.Perm.sameCycle_apply_right, Equiv.Perm.SameCycle.refl, iff_true]; exact hsc
    · rcases eq_or_ne x b with rfl | hxb
      · simp only [p, τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
          Equiv.Perm.sameCycle_apply_right, Equiv.Perm.SameCycle.refl, true_iff]; exact hsc
      · simp only [p, τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb,
          Equiv.Perm.sameCycle_apply_right]
  have hsub_compl : τ.subtypePerm (p := fun x ↦ ¬ p x) (fun x ↦ not_congr (hτ x)) =
      σ.subtypePerm (p := fun x ↦ ¬ p x) (fun x ↦ not_congr (hσ x)) := by
    ext ⟨x, hx⟩
    have hxa : x ≠ a := fun h ↦ hx (h ▸ Equiv.Perm.SameCycle.refl σ a)
    have hxb : x ≠ b := fun h ↦ hx (h ▸ hsc)
    simp [τ, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  let σS := σ.subtypePerm hσ; let τS := τ.subtypePerm hτ
  let a' : {x // p x} := ⟨a, Equiv.Perm.SameCycle.refl σ a⟩
  let b' : {x // p x} := ⟨b, hsc⟩
  have hσS_all : ∀ y : {x // p x}, σS.SameCycle a' y := fun y ↦
    Equiv.Perm.sameCycle_subtypePerm.mpr y.2
  have hσS_ct : σS.fullCycleType = {Function.minimalPeriod σ a} := by
    rw [Equiv.Perm.fullCycleType_of_forall_sameCycle σS hσS_all, ← Nat.card_eq_fintype_card,
      ← Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle σS hσS_all a',
      minimalPeriod_subtypePerm_eq]
  have hnot_ab : ¬ τ.SameCycle a b := by
    have hnot_img : ¬ (Equiv.swap (σ a) (σ b) * σ).SameCycle (σ a) (σ b) :=
      TauCeti.not_sameCycle_swap_mul_of_ne_of_sameCycle (σ.injective.ne hab)
        ((Equiv.Perm.sameCycle_apply_left.mpr hsc).apply_right)
    rw [← Equiv.mul_swap_eq_swap_mul] at hnot_img
    intro hcon; apply hnot_img
    have hba : τ.SameCycle (τ b) (τ a) :=
      (Equiv.Perm.sameCycle_apply_left.mpr hcon.symm).apply_right
    simpa [τ] using hba
  have hτS_not : ¬ τS.SameCycle a' b' := by rwa [Equiv.Perm.sameCycle_subtypePerm]
  have hτS_cover : ∀ y : {x // p x}, τS.SameCycle a' y ∨ τS.SameCycle b' y := fun y ↦ by
    have hσ_eq : σ = Equiv.swap (τ a) (τ b) * τ := by
      rw [← Equiv.mul_swap_eq_swap_mul]; simp [τ, mul_assoc]
    rcases (hσ_eq ▸ y.2 : (Equiv.swap (τ a) (τ b) * τ).SameCycle a y.1).sameCycle_or_of_swap_mul
      with hay | ⟨-, hya | hyb⟩
    · exact Or.inl (Equiv.Perm.sameCycle_subtypePerm.mpr hay)
    · exact Or.inl (Equiv.Perm.sameCycle_subtypePerm.mpr
        (Equiv.Perm.sameCycle_apply_right.mp hya).symm)
    · exact Or.inr (Equiv.Perm.sameCycle_subtypePerm.mpr
        (Equiv.Perm.sameCycle_apply_right.mp hyb).symm)
  let qMap : Bool → Quotient (Equiv.Perm.SameCycle.setoid τS) :=
    fun c ↦ if c then Quotient.mk _ a' else Quotient.mk _ b'
  have hq_bij : Function.Bijective qMap := ⟨fun c₁ c₂ h ↦ by
    cases c₁ <;> cases c₂
    · rfl
    · exact False.elim (hτS_not (Quotient.exact h).symm)
    · exact False.elim (hτS_not (Quotient.exact h))
    · rfl, fun q ↦ Quotient.inductionOn q fun y ↦
      (hτS_cover y).elim (fun hay ↦ ⟨true, Quotient.sound hay⟩)
        (fun hby ↦ ⟨false, Quotient.sound hby⟩)⟩
  let e : Quotient (Equiv.Perm.SameCycle.setoid τS) ≃ Bool := (Equiv.ofBijective qMap hq_bij).symm
  have hτS_ct : τS.fullCycleType =
      {Function.minimalPeriod τ a, Function.minimalPeriod τ b} := by
    rw [Equiv.Perm.fullCycleType_eq_map_univ τS e
      (f := fun c ↦ if c then Function.minimalPeriod τ a else Function.minimalPeriod τ b)]
    · have huniv : (Finset.univ : Finset Bool).val = true ::ₘ {false} := by decide
      rw [huniv, Multiset.map_cons, Multiset.map_singleton]; rfl
    · intro y
      have he_eq : qMap (e (Quotient.mk _ y)) = Quotient.mk _ y :=
        (Equiv.ofBijective qMap hq_bij).apply_symm_apply _
      cases hbool : e (Quotient.mk _ y) <;> rw [hbool] at he_eq
      · rw [ite_eq_right Bool.false_ne_true, ← minimalPeriod_subtypePerm_eq τ hτ b',
          (Quotient.exact he_eq : τS.SameCycle b' y).minimalPeriod_eq]
      · rw [ite_eq_left rfl, ← minimalPeriod_subtypePerm_eq τ hτ a',
          (Quotient.exact he_eq : τS.SameCycle a' y).minimalPeriod_eq]
  have hsum : Function.minimalPeriod τ a + Function.minimalPeriod τ b =
      Function.minimalPeriod σ a := by
    have hs1 := σS.sum_fullCycleType; have hs2 := τS.sum_fullCycleType
    rw [hσS_ct, Multiset.sum_singleton] at hs1
    rw [hτS_ct, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hs2
    exact hs2.trans hs1.symm
  refine ⟨(σ.subtypePerm (p := fun x ↦ ¬ p x) (fun x ↦ not_congr (hσ x))).fullCycleType,
    hsum, ?_, ?_⟩
  · rw [← Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_eq_add_subtypePerm σ p hσ, hσS_ct]
  · rw [← Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_eq_add_subtypePerm τ p hτ,
      hsub_compl, hτS_ct]

private lemma card_filter_odd_singleton (n : ℕ) :
    (({n} : Multiset ℕ).filter Odd).card = if Odd n then 1 else 0 := by
  by_cases hn : Odd n
  · rw [Multiset.filter_singleton, ite_eq_left hn, Multiset.card_singleton, ite_eq_left hn]
  · rw [Multiset.filter_singleton, ite_eq_right hn, ite_eq_right hn]; rfl

private lemma card_filter_odd_pair_eq (r s : ℕ) :
    (({r, s} : Multiset ℕ).filter Odd).card =
      (({r + s} : Multiset ℕ).filter Odd).card + if Odd r ∧ Odd s then 2 else 0 := by
  rw [Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.filter_add, Multiset.card_add,
    card_filter_odd_singleton, card_filter_odd_singleton, card_filter_odd_singleton]
  by_cases hr : Odd r <;> by_cases hs : Odd s
  · have hrs : ¬ Odd (r + s) := Nat.not_odd_iff_even.mpr (hr.add_odd hs)
    rw [ite_eq_left hr, ite_eq_left hs, ite_eq_right hrs, ite_eq_left ⟨hr, hs⟩]
  · have hrs : Odd (r + s) := hr.add_even (Nat.not_odd_iff_even.mp hs)
    rw [ite_eq_left hr, ite_eq_right hs, ite_eq_left hrs, ite_eq_right (fun h ↦ hs h.2)]
  · have hrs : Odd (r + s) := (Nat.not_odd_iff_even.mp hr).add_odd hs
    rw [ite_eq_right hr, ite_eq_left hs, ite_eq_left hrs, ite_eq_right (fun h ↦ hr h.1)]
  · have hrs : ¬ Odd (r + s) :=
      Nat.not_odd_iff_even.mpr ((Nat.not_odd_iff_even.mp hr).add (Nat.not_odd_iff_even.mp hs))
    rw [ite_eq_right hr, ite_eq_right hs, ite_eq_right hrs, ite_eq_right (fun h ↦ hr h.1)]

private lemma oddCycleCount_mul_swap_step {M : ℕ} (σ : Equiv.Perm (Fin M)) (a b : Fin M) :
    oddCycleCount (σ * Equiv.swap a b) ≤ oddCycleCount σ ∨
      (oddCycleCount (σ * Equiv.swap a b) = oddCycleCount σ + 2 ∧
        ¬ Odd (Function.minimalPeriod σ a) ∧
        Odd (Function.minimalPeriod (σ * Equiv.swap a b) a) ∧
        Odd (Function.minimalPeriod (σ * Equiv.swap a b) b)) := by
  rcases eq_or_ne a b with rfl | hab
  · left; simp [← Equiv.Perm.one_def]
  by_cases hsc : σ.SameCycle a b
  · obtain ⟨R, hsum, hparts_σ, hparts_τ⟩ := exists_parts_partition_mul_swap_of_sameCycle σ hab hsc
    set r := Function.minimalPeriod (σ * Equiv.swap a b) a
    set s := Function.minimalPeriod (σ * Equiv.swap a b) b
    have hdiff : oddCycleCount (σ * Equiv.swap a b) =
        oddCycleCount σ + if Odd r ∧ Odd s then 2 else 0 := by
      rw [oddCycleCount_def, oddCycleCount_def, hparts_σ, hparts_τ, ← hsum,
        Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
        card_filter_odd_pair_eq]; omega
    by_cases hrs : Odd r ∧ Odd s
    · right; rw [hdiff, ite_eq_left hrs, ← hsum]
      exact ⟨rfl, Nat.not_odd_iff_even.mpr (hrs.1.add_odd hrs.2), hrs.1, hrs.2⟩
    · left; rw [hdiff, ite_eq_right hrs]; omega
  · left
    set τ := σ * Equiv.swap a b with hτ_def
    have hτ_swap : τ * Equiv.swap a b = σ := by simp [τ, mul_assoc]
    have hτ_sc : τ.SameCycle a b := by
      by_contra hnot_τ
      have h1 := TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle (σ := σ) hsc
      have h2 := TauCeti.orbitCount_mul_swap_add_one_of_not_sameCycle (σ := τ) hnot_τ
      rw [← hτ_def] at h1; rw [hτ_swap] at h2; omega
    obtain ⟨R, hsum, hparts_τ, hparts_σ⟩ :=
      exists_parts_partition_mul_swap_of_sameCycle τ hab hτ_sc
    rw [hτ_swap] at hsum hparts_σ
    have hdiff : oddCycleCount σ = oddCycleCount τ +
        if Odd (Function.minimalPeriod σ a) ∧ Odd (Function.minimalPeriod σ b) then 2 else 0 := by
      rw [oddCycleCount_def, oddCycleCount_def, hparts_τ, hparts_σ, ← hsum,
        Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
        card_filter_odd_pair_eq]; omega
    omega

/-- Multiplying any permutation $\pi \in \mathfrak{S}_M$ by `Equiv.swap b c * Equiv.swap a b`
increases `oddCycleCount` by at most `2`. -/
theorem oddCycleCount_mul_swap_mul_swap_same_le {M : ℕ} (π : Equiv.Perm (Fin M))
    (a b c : Fin M) :
    oddCycleCount (π * (Equiv.swap b c * Equiv.swap a b)) ≤ oddCycleCount π + 2 := by
  rw [← mul_assoc]
  rcases oddCycleCount_mul_swap_step π b c with hle₁ | ⟨heq₁, -, hodd_b, -⟩
  · rcases oddCycleCount_mul_swap_step (π * Equiv.swap b c) a b with hle₂ | ⟨heq₂, -, -, -⟩ <;>
      omega
  · rw [Equiv.swap_comm a b]
    rcases oddCycleCount_mul_swap_step (π * Equiv.swap b c) b a with
      hle₂ | ⟨-, hnot_odd_b, -, -⟩
    · omega
    · exact False.elim (hnot_odd_b hodd_b)

/-- Multiplying any permutation $\pi \in \mathfrak{S}_M$ by a $3$-cycle $\gamma$ increases
`oddCycleCount` by at most `2`. -/
theorem oddCycleCount_mul_isThreeCycle_le {M : ℕ} (π : Equiv.Perm (Fin M))
    {γ : Equiv.Perm (Fin M)} (hγ : γ.IsThreeCycle) :
    oddCycleCount (π * γ) ≤ oddCycleCount π + 2 := by
  obtain ⟨a, ha⟩ := hγ.isCycle.nonempty_support
  rw [hγ.eq_swap_mul_swap_iff_mem_support.mpr ha, Equiv.swap_comm a (γ a),
    Equiv.swap_comm (γ a) (γ (γ a))]
  exact oddCycleCount_mul_swap_mul_swap_same_le π (γ (γ a)) (γ a) a

/-- Multiplying any permutation $\pi \in \mathfrak{S}_M$ by a $3$-cycle $\gamma$ decreases
`oddCycleCount` by at most `2`. -/
theorem le_oddCycleCount_mul_isThreeCycle {M : ℕ} (π : Equiv.Perm (Fin M))
    {γ : Equiv.Perm (Fin M)} (hγ : γ.IsThreeCycle) :
    oddCycleCount π ≤ oddCycleCount (π * γ) + 2 := by
  simpa using oddCycleCount_mul_isThreeCycle_le (π * γ) hγ.inv

private lemma conj_swap_eq {α : Type*} [DecidableEq α] (g : Equiv.Perm α) (x y : α) :
    g * Equiv.swap x y * g⁻¹ = Equiv.swap (g x) (g y) := by
  ext z; simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  by_cases hzx : g.symm z = x
  · rw [hzx, Equiv.swap_apply_left, ← hzx, g.apply_symm_apply, Equiv.swap_apply_left]
  · by_cases hzy : g.symm z = y
    · rw [hzy, Equiv.swap_apply_right, ← hzy, g.apply_symm_apply, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy, g.apply_symm_apply,
        Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hzx (g.symm_apply_apply x ▸ congrArg g.symm h))
          (fun h ↦ hzy (g.symm_apply_apply y ▸ congrArg g.symm h))]

private lemma liftPermSucc_blockInterchangePerm_conj_finRotate {N i₁ j₁ i₂ j₂ : ℕ}
    (h : i₁ < j₁ ∧ j₁ ≤ i₂ ∧ i₂ < j₂ ∧ j₂ ≤ N) :
    liftPermSucc (blockInterchangePerm N i₁ j₁ i₂ j₂ h) * finRotate (N + 1) *
        (liftPermSucc (blockInterchangePerm N i₁ j₁ i₂ j₂ h))⁻¹ =
      finRotate (N + 1) *
        Equiv.swap ⟨i₁, by omega⟩ ⟨i₂, by omega⟩ *
        Equiv.swap ⟨j₁, by omega⟩ ⟨j₂, by omega⟩ := by
  let i : Fin (N + 1) := ⟨i₁ + 1, by omega⟩
  let j : Fin (N + 1) := ⟨j₁, by omega⟩
  let k : Fin (N + 1) := ⟨i₂ + 1, by omega⟩
  let l : Fin (N + 1) := ⟨j₂, by omega⟩
  have heq : liftPermSucc (blockInterchangePerm N i₁ j₁ i₂ j₂ h) =
      _root_.blockInterchangePerm i j k l := by
    ext x
    rw [_root_.blockInterchangePerm_val, blockInterchangeFwdVal_def]
    refine Fin.cases (by
      rw [liftPermSucc_zero, Fin.val_zero]; dsimp [i, j, k, l]; split_ifs <;> omega) (fun m ↦ ?_) x
    rw [liftPermSucc_succ, Fin.val_succ, Fin.val_succ, blockInterchangePerm_val]
    dsimp only [i, j, k, l]; split_ifs <;> omega
  have hconj := _root_.blockInterchangePerm_conj_finRotate (i := i) (j := j) (k := k) (l := l)
    (by dsimp [i]; omega) (Fin.le_def.mpr (by dsimp [i, j]; omega))
    (Fin.lt_def.mpr (by dsimp [j, k]; omega)) (Fin.le_def.mpr (by dsimp [k, l]; omega))
  rw [heq, hconj]; rfl

/-- Exact decomposition of `christieMap` on a block interchange into two transpositions:
$C(\tau) = (s_0(j_1)\;\; s_0(j_2)) \, (s_0(i_1)\;\; s_0(i_2))$. -/
theorem christieMap_blockInterchangePerm {N i₁ j₁ i₂ j₂ : ℕ}
    (h : i₁ < j₁ ∧ j₁ ≤ i₂ ∧ i₂ < j₂ ∧ j₂ ≤ N) :
    christieMap (blockInterchangePerm N i₁ j₁ i₂ j₂ h) =
      Equiv.swap (finRotate (N + 1) ⟨j₁, by omega⟩) (finRotate (N + 1) ⟨j₂, by omega⟩) *
        Equiv.swap (finRotate (N + 1) ⟨i₁, by omega⟩) (finRotate (N + 1) ⟨i₂, by omega⟩) := by
  let a₁ : Fin (N + 1) := ⟨i₁, by omega⟩
  let a₂ : Fin (N + 1) := ⟨i₂, by omega⟩
  let b₁ : Fin (N + 1) := ⟨j₁, by omega⟩
  let b₂ : Fin (N + 1) := ⟨j₂, by omega⟩
  have hconj : liftPermSucc (blockInterchangePerm N i₁ j₁ i₂ j₂ h) *
      ((finRotate (N + 1))⁻¹ * (liftPermSucc (blockInterchangePerm N i₁ j₁ i₂ j₂ h))⁻¹) =
      Equiv.swap b₁ b₂ * (Equiv.swap a₁ a₂ * (finRotate (N + 1))⁻¹) := by
    have hinv := congrArg Inv.inv (liftPermSucc_blockInterchangePerm_conj_finRotate h)
    simpa only [mul_inv_rev, inv_inv, Equiv.swap_inv] using hinv
  calc christieMap (blockInterchangePerm N i₁ j₁ i₂ j₂ h)
      = finRotate (N + 1) *
          (liftPermSucc (blockInterchangePerm N i₁ j₁ i₂ j₂ h) *
            ((finRotate (N + 1))⁻¹ * (liftPermSucc (blockInterchangePerm N i₁ j₁ i₂ j₂ h))⁻¹)) := by
        rw [christieMap_def, christieCycle_def, mul_assoc]
    _ = finRotate (N + 1) * (Equiv.swap b₁ b₂ * (Equiv.swap a₁ a₂ * (finRotate (N + 1))⁻¹)) := by
        rw [hconj]
    _ = (finRotate (N + 1) * Equiv.swap b₁ b₂ * (finRotate (N + 1))⁻¹) *
          (finRotate (N + 1) * Equiv.swap a₁ a₂ * (finRotate (N + 1))⁻¹) := by group
    _ = Equiv.swap (finRotate (N + 1) b₁) (finRotate (N + 1) b₂) *
          Equiv.swap (finRotate (N + 1) a₁) (finRotate (N + 1) a₂) := by
        rw [conj_swap_eq, conj_swap_eq]

/-- Exact right-multiplication formula for `christieMap (u * blockInterchangePerm ...)`. -/
theorem christieMap_mul_blockInterchangePerm {N i₁ j₁ i₂ j₂ : ℕ}
    (h : i₁ < j₁ ∧ j₁ ≤ i₂ ∧ i₂ < j₂ ∧ j₂ ≤ N) (u : Equiv.Perm (Fin N)) :
    christieMap (u * blockInterchangePerm N i₁ j₁ i₂ j₂ h) =
      christieMap u *
        Equiv.swap (liftPermSucc u (finRotate (N + 1) ⟨j₁, by omega⟩))
          (liftPermSucc u (finRotate (N + 1) ⟨j₂, by omega⟩)) *
        Equiv.swap (liftPermSucc u (finRotate (N + 1) ⟨i₁, by omega⟩))
          (liftPermSucc u (finRotate (N + 1) ⟨i₂, by omega⟩)) := by
  rw [christieMap_mul, christieMap_blockInterchangePerm h]
  calc christieMap u * (liftPermSucc u *
        (Equiv.swap (finRotate (N + 1) ⟨j₁, by omega⟩) (finRotate (N + 1) ⟨j₂, by omega⟩) *
          Equiv.swap (finRotate (N + 1) ⟨i₁, by omega⟩) (finRotate (N + 1) ⟨i₂, by omega⟩)) *
        (liftPermSucc u)⁻¹)
      = christieMap u *
          (liftPermSucc u *
            Equiv.swap (finRotate (N + 1) ⟨j₁, by omega⟩) (finRotate (N + 1) ⟨j₂, by omega⟩) *
            (liftPermSucc u)⁻¹) *
          (liftPermSucc u *
            Equiv.swap (finRotate (N + 1) ⟨i₁, by omega⟩) (finRotate (N + 1) ⟨i₂, by omega⟩) *
            (liftPermSucc u)⁻¹) := by group
    _ = _ := by rw [conj_swap_eq, conj_swap_eq]

/-- Exact $3$-cycle formula for `christieMap` on a block transposition:
$C(\tau) = (s_0(j)\;\; s_0(k)) \, (s_0(i)\;\; s_0(j))$. -/
theorem christieMap_blockTranspositionPerm {N i j k : ℕ} (hik : i < j ∧ j < k ∧ k ≤ N) :
    christieMap (blockTranspositionPerm N i j k hik) =
      Equiv.swap (finRotate (N + 1) ⟨j, by omega⟩) (finRotate (N + 1) ⟨k, by omega⟩) *
        Equiv.swap (finRotate (N + 1) ⟨i, by omega⟩) (finRotate (N + 1) ⟨j, by omega⟩) :=
  christieMap_blockInterchangePerm ⟨hik.1, le_rfl, hik.2.1, hik.2.2⟩

/-- For every block transposition $\tau \in \mathfrak{S}_N$, `christieMap τ` is a $3$-cycle in
$\mathfrak{S}_{N+1}$. -/
theorem isThreeCycle_christieMap_of_isBlockTransposition {N : ℕ} {τ : Equiv.Perm (Fin N)}
    (hτ : IsBlockTransposition τ) : (christieMap τ).IsThreeCycle := by
  obtain ⟨i, j, k, hik, rfl⟩ := hτ
  rw [christieMap_blockTranspositionPerm hik,
    Equiv.swap_comm (finRotate (N + 1) ⟨i, by omega⟩) (finRotate (N + 1) ⟨j, by omega⟩)]
  refine Equiv.Perm.isThreeCycle_swap_mul_swap_same ?_ ?_ ?_
  · exact (finRotate (N + 1)).injective.ne fun hc ↦ by
      have hv := Fin.ext_iff.mp hc; dsimp only at hv; omega
  · exact (finRotate (N + 1)).injective.ne fun hc ↦ by
      have hv := Fin.ext_iff.mp hc; dsimp only at hv; omega
  · exact (finRotate (N + 1)).injective.ne fun hc ↦ by
      have hv := Fin.ext_iff.mp hc; dsimp only at hv; omega

private lemma isThreeCycle_conj {M : ℕ} (g : Equiv.Perm (Fin M)) {γ : Equiv.Perm (Fin M)}
    (hγ : γ.IsThreeCycle) : (g * γ * g⁻¹).IsThreeCycle := by
  rw [Equiv.Perm.IsThreeCycle, Equiv.Perm.cycleType_conj]; exact hγ

private lemma oddCycleCount_christieMap_mul_prod_le {N : ℕ} (u : Equiv.Perm (Fin N))
    {L : List (Equiv.Perm (Fin N))} (hL : ∀ τ ∈ L, IsBlockTransposition τ) :
    oddCycleCount (christieMap (u * L.prod)) ≤ oddCycleCount (christieMap u) + 2 * L.length := by
  induction L generalizing u with
  | nil => simp
  | cons τ L ih =>
    rw [List.prod_cons, ← mul_assoc, List.length_cons]
    have hstep : oddCycleCount (christieMap (u * τ)) ≤ oddCycleCount (christieMap u) + 2 := by
      rw [christieMap_mul]
      exact oddCycleCount_mul_isThreeCycle_le (christieMap u)
        (isThreeCycle_conj (liftPermSucc u)
          (isThreeCycle_christieMap_of_isBlockTransposition (hL τ (by simp))))
    have hih := ih (u * τ) (fun σ hσ ↦ hL σ (List.mem_cons_of_mem _ hσ))
    omega

/-- Subtraction-free integer form of the **Bafna--Pevzner lower bound**:
$N + 1 \le \nu_{\mathrm{odd}}(C(u)) + 2 \, \mathrm{btd}(u)$ for every $u \in \mathfrak{S}_N$. -/
theorem add_two_mul_btd_ge_succ {N : ℕ} (u : Equiv.Perm (Fin N)) :
    N + 1 ≤ oddCycleCount (christieMap u) + 2 * btd u := by
  obtain ⟨L, hlen, hL, h1⟩ := exists_list_btdDist u 1
  have hle := oddCycleCount_christieMap_mul_prod_le u hL
  rwa [← h1, christieMap_one, oddCycleCount_one, hlen] at hle

/-- Truncated-subtraction integer form of the Bafna--Pevzner lower bound:
$N + 1 - \nu_{\mathrm{odd}}(C(u)) \le 2 \, \mathrm{btd}(u)$. -/
theorem two_mul_btd_ge_sub_oddCycleCount {N : ℕ} (u : Equiv.Perm (Fin N)) :
    N + 1 - oddCycleCount (christieMap u) ≤ 2 * btd u := by
  have := add_two_mul_btd_ge_succ u; omega

/-- **Bafna--Pevzner lower bound** on block transposition sorting distance: for every
$u \in \mathfrak{S}_N$, $((N : \mathbb{Q}) + 1 - \nu_{\mathrm{odd}}(C(u))) / 2 \le
\mathrm{btd}(u)$. -/
theorem bafna_pevzner_btd_lower_bound {N : ℕ} (u : Equiv.Perm (Fin N)) :
    ((N : ℚ) + 1 - (oddCycleCount (christieMap u) : ℚ)) / 2 ≤ (btd u : ℚ) := by
  have h : ((N + 1 : ℕ) : ℚ) ≤ ((oddCycleCount (christieMap u) + 2 * btd u : ℕ) : ℚ) := by
    exact_mod_cast add_two_mul_btd_ge_succ u
  push_cast at h; linarith

/-- Whenever $C(u)$ has exactly one odd cycle ($\nu_{\mathrm{odd}}(C(u)) = 1$), sorting $u$
requires at least $\lfloor N / 2 \rfloor$ block transpositions. -/
theorem half_le_btd_of_oddCycleCount_eq_one {N : ℕ} {u : Equiv.Perm (Fin N)}
    (h : oddCycleCount (christieMap u) = 1) : N / 2 ≤ btd u := by
  have := add_two_mul_btd_ge_succ u; omega

/-- Exact identity between $\lceil (N + 1) / 2 \rceil$ and natural-number division $(N + 2) / 2$. -/
theorem nat_ceil_add_one_div_two (N : ℕ) : ⌈((N : ℚ) + 1) / 2⌉₊ = (N + 2) / 2 := by
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : (k : ℚ) < ((k + k : ℕ) + 1 : ℚ) / 2 := by push_cast; linarith
    have h2 : ((k + k : ℕ) + 1 : ℚ) / 2 ≤ ((k + 1 : ℕ) : ℚ) := by push_cast; linarith
    rw [show (k + k + 2) / 2 = k + 1 by omega]
    exact le_antisymm (Nat.ceil_le.mpr h2) (Nat.lt_ceil.mpr h1)
  · have heq : (((2 * k + 1 : ℕ) : ℚ) + 1) / 2 = ((k + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [heq, Nat.ceil_natCast, show (2 * k + 1 + 2) / 2 = k + 1 by omega]

/-- Whenever all cycles of $C(u)$ have even length (`IsAPerm evenPos (christieMap u)`), sorting $u$
requires at least $(N + 2) / 2 = \lceil (N + 1) / 2 \rceil$ block transpositions. -/
theorem half_add_two_le_btd_of_isAPerm_evenPos {N : ℕ} {u : Equiv.Perm (Fin N)}
    (h : IsAPerm evenPos (christieMap u)) : (N + 2) / 2 ≤ btd u := by
  have h0 := oddCycleCount_eq_zero_iff_isAPerm_evenPos.mpr h
  have := add_two_mul_btd_ge_succ u; omega

/-- Rational-ceiling form of the even-cycle Bafna--Pevzner lower bound: if all cycles of $C(u)$ are
even, then $\lceil (N + 1) / 2 \rceil \le \mathrm{btd}(u)$. -/
theorem ceil_le_btd_of_isAPerm_evenPos {N : ℕ} {u : Equiv.Perm (Fin N)}
    (h : IsAPerm evenPos (christieMap u)) : ⌈((N : ℚ) + 1) / 2⌉₊ ≤ btd u :=
  nat_ceil_add_one_div_two N ▸ half_add_two_le_btd_of_isAPerm_evenPos h

/-- Via Christie's bijection, the number of permutations $u \in \mathfrak{S}_N$ for which $C(u)$ is
an $A$-permutation equals the number of maximal cycles $z \in \mathcal{C}_{N+1}$ for which
`finRotate (N + 1) * z` is an $A$-permutation. -/
theorem card_filter_isAPerm_christieMap (N : ℕ) (A : Set ℕ) :
    (Finset.univ.filter fun u : Equiv.Perm (Fin N) ↦
        christieMap u ∈ aPermFinset (N + 1) A).card =
      ((fullCycles (N + 1)).filter fun z ↦
        finRotate (N + 1) * z ∈ aPermFinset (N + 1) A).card := by
  refine Finset.card_bij (fun u _ ↦ christieCycle u) ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_filter.mpr ⟨christieCycle_mem_fullCycles u, (Finset.mem_filter.mp hu).2⟩
  · intro u₁ _ u₂ _ heq; exact christieCycle_injective heq
  · intro z hz
    obtain ⟨hz_mem, hz_A⟩ := Finset.mem_filter.mp hz
    let u := (christieCycleEquiv N).symm ⟨z, hz_mem⟩
    have hu : christieCycle u = z :=
      congrArg Subtype.val ((christieCycleEquiv N).apply_symm_apply ⟨z, hz_mem⟩)
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simpa [christieMap_def, hu] using hz_A⟩,
      hu⟩

/-- Combinatorial lower-bound bridge: the number of permutations $u \in \mathfrak{S}_N$ with
$\mathrm{btd}(u) \ge (N + 2) / 2$ is at least the number of maximal $(N + 1)$-cycles
$z \in \mathcal{C}_{N+1}$ whose product `finRotate (N + 1) * z` has only even cycles. -/
theorem card_fullCycles_evenPos_le_card_btd_ge (N : ℕ) :
    ((fullCycles (N + 1)).filter fun z ↦
        finRotate (N + 1) * z ∈ aPermFinset (N + 1) evenPos).card ≤
      (Finset.univ.filter fun u : Equiv.Perm (Fin N) ↦ (N + 2) / 2 ≤ btd u).card := by
  rw [← card_filter_isAPerm_christieMap N evenPos]
  exact Finset.card_le_card fun u hu ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ u,
      half_add_two_le_btd_of_isAPerm_evenPos (mem_aPermFinset_iff.mp (Finset.mem_filter.mp hu).2)⟩

/-- Ceiling-notation form of `card_fullCycles_evenPos_le_card_btd_ge`: the number of permutations
$u \in \mathfrak{S}_N$ taking at least $\lceil (N + 1) / 2 \rceil$ block transpositions to sort is
at least $\#\{z \in \mathcal{C}_{N+1} \mid s_0 z \in \mathrm{aPermFinset}(N + 1, \mathcal{E})\}$. -/
theorem card_fullCycles_evenPos_le_card_btd_ge_ceil (N : ℕ) :
    ((fullCycles (N + 1)).filter fun z ↦
        finRotate (N + 1) * z ∈ aPermFinset (N + 1) evenPos).card ≤
      (Finset.univ.filter fun u : Equiv.Perm (Fin N) ↦ ⌈((N : ℚ) + 1) / 2⌉₊ ≤ btd u).card := by
  simp_rw [nat_ceil_add_one_div_two]; exact card_fullCycles_evenPos_le_card_btd_ge N

end Papers.arxiv_2407_10024

end
