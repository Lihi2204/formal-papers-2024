module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruixi Luo, Kai Jin, Zelin Ye, "Simple
   $k$-crashing Plan with a Good Approximation Ratio", arXiv:2404.10514,
   https://arxiv.org/abs/2404.10514. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2404_10514.KLIS.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.NatAbs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tight `3 / 4` Asymptotic Lower Bound Family for Greedy $k$-LIS

This module formalizes Section 3.2 (`main.tex:834-921`) of Luo, Jin, and Ye, *Simple $k$-crashing
Plan with a Good Approximation Ratio* (`arXiv:2404.10514`), constructing for every `k ≥ 1` a
sequence `\omega` of length `k^2` with `|\OPT| = k^2` on which the greedy $k$-LIS algorithm
(Algorithm 2) can return a solution of total length `\lceil (3 / 4) k^2 \rceil`.

## Main definitions

- `KLIS.antiDiagLt`, `KLIS.cellEquiv`, `KLIS.lowerBoundSeq`: the anti-diagonal enumeration of the
  `k × k` matrix `M` with `M_{i, j} = i` (`main.tex:841-856`), checked explicitly for `k = 3` to
  yield `[1, 2, 1, 3, 2, 1, 3, 2, 3]`.
- `KLIS.lowerBoundOpt`: the partition of `\omega` into `k` column copies of `(1, ..., k)` of total
  length `k^2` (`main.tex:858-859`).
- `KLIS.diagSubseq`: the `2k - 1` diagonals `D_x` (`j = i + x`, `main.tex:862-867`).
- `KLIS.greedyDiagIdx`, `KLIS.lowerBoundGreedy`: the `k` longest diagonals
  `A_1 = D_0`, `A_{2i} = D_i`, `A_{2i+1} = D_{-i}` (`main.tex:880-883`).

## Main results

- `KLIS.lowerBoundSeq_three`: `\omega = (1, 2, 1, 3, 2, 1, 3, 2, 3)` for `k = 3` (`main.tex:856`).
- `KLIS.lowerBoundOpt_isOptimal`: `lowerBoundOpt k` is optimal with `|\OPT| = k^2`
  (`main.tex:858-859`).
- `KLIS.lowerBoundGreedy_isGreedy`: Lemma 4 (`main.tex:879-921`): `lowerBoundGreedy k` is a valid
  greedy $k$-LIS execution.
- `KLIS.totalLen_lowerBoundGreedy_eq_ceil`: `g_k = \lceil (3 / 4) k^2 \rceil` (with explicit odd
  `(3k^2 + 1) / 4` and even `3k^2 / 4` forms, `main.tex:913-920`).
- `KLIS.lowerBound_approx_ratio`: Equation `(\ref{equa:3/4})` (`main.tex:838`):
  `g_k / |\OPT| = (1 / k^2) * \lceil (3 / 4) k^2 \rceil` for all `k ≥ 1` (equaling `3 / 4` for
  even `k ≥ 2`).
-/

public section

namespace Papers.arxiv_2404_10514

namespace KLIS

section AntiDiagonalOrder

/-- Strict anti-diagonal order on cells `(r, c) : Fin k × Fin k` (where `r` indexes rows
`1, ..., k` from bottom to top and `c` indexes columns `1, ..., k` from left to right):
anti-diagonals `r + c` are enumerated left-to-right, and cells within each anti-diagonal are
enumerated from top-left to bottom-right (increasing `c`, decreasing `r`, `main.tex:853-856`). -/
def antiDiagLt {k : ℕ} (a b : Fin k × Fin k) : Prop :=
  a.1.val + a.2.val < b.1.val + b.2.val ∨
    (a.1.val + a.2.val = b.1.val + b.2.val ∧ a.2.val < b.2.val)

theorem antiDiagLt_iff {k : ℕ} (a b : Fin k × Fin k) :
    antiDiagLt a b ↔
      a.1.val + a.2.val < b.1.val + b.2.val ∨
        (a.1.val + a.2.val = b.1.val + b.2.val ∧ a.2.val < b.2.val) := Iff.rfl

private theorem antiDiagLt_trichotomy {k : ℕ} (a b : Fin k × Fin k) :
    antiDiagLt a b ∨ a = b ∨ antiDiagLt b a := by
  rcases lt_trichotomy (a.1.val + a.2.val) (b.1.val + b.2.val) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a.2.val b.2.val with hc | hc | hc
    · exact Or.inl (Or.inr ⟨h, hc⟩)
    · right; left
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext hc)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hc⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private def tri (m : ℕ) : ℕ := m * (m + 1) / 2

private theorem two_mul_tri (m : ℕ) : 2 * tri m = m * (m + 1) := by
  unfold tri
  have heven : 2 ∣ m * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t + 1), by ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
  exact Nat.mul_div_cancel' heven

private theorem tri_step (m : ℕ) : tri m + (m + 1) = tri (m + 1) := by
  have h1 := two_mul_tri m
  have h2 := two_mul_tri (m + 1)
  have h3 : m * (m + 1) + 2 * (m + 1) = (m + 1) * (m + 1 + 1) := by ring
  omega

private theorem tri_mono {a b : ℕ} (hab : a ≤ b) : tri a ≤ tri b := by
  have h1 := two_mul_tri a
  have h2 := two_mul_tri b
  have h3 : a * (a + 1) ≤ b * (b + 1) := Nat.mul_le_mul hab (Nat.add_le_add_right hab 1)
  omega

private theorem tri_le_sq (k : ℕ) : tri k ≤ k * k := by
  have ht := two_mul_tri k
  have hle : k * (k + 1) ≤ 2 * (k * k) := by nlinarith
  omega

private theorem tri_pred_add_tri (k : ℕ) : tri (k - 1) + tri k = k * k := by
  cases k with
  | zero => rfl
  | succ m =>
    have h1 := two_mul_tri m
    have h2 := two_mul_tri (m + 1)
    have h3 : m * (m + 1) + (m + 1) * (m + 1 + 1) = 2 * ((m + 1) * (m + 1)) := by ring
    simpa only [Nat.add_sub_cancel] using (by omega : tri m + tri (m + 1) = (m + 1) * (m + 1))

/-- Closed-form 0-based anti-diagonal rank of cell `(r, c)` in the `k × k` matrix. -/
private def cellRankVal (k r c : ℕ) : ℕ :=
  if r + c < k then
    tri (r + c) + c
  else
    k * k - tri (2 * k - 1 - (r + c)) + (k - 1 - r)

private theorem cellRankVal_lt_sq {k : ℕ} (a : Fin k × Fin k) :
    cellRankVal k a.1.val a.2.val < k * k := by
  rcases a with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  dsimp only [cellRankVal]
  split_ifs with h
  · have h1 := tri_step (r + c)
    have h2 : tri (r + c + 1) ≤ tri k := tri_mono (by omega)
    have h3 := tri_le_sq k
    omega
  · set t := 2 * k - 2 - (r + c)
    have h1 : 2 * k - 1 - (r + c) = t + 1 := by omega
    rw [h1]
    have htri_le : tri (t + 1) ≤ tri (k - 1) := tri_mono (by omega)
    have hsum := tri_pred_add_tri k
    have hstep := tri_step t
    omega

private theorem cellRankVal_strictMono {k : ℕ} {a b : Fin k × Fin k} (hab : antiDiagLt a b) :
    cellRankVal k a.1.val a.2.val < cellRankVal k b.1.val b.2.val := by
  rcases a with ⟨⟨r₁, hr₁⟩, ⟨c₁, hc₁⟩⟩
  rcases b with ⟨⟨r₂, hr₂⟩, ⟨c₂, hc₂⟩⟩
  dsimp only [antiDiagLt] at hab
  dsimp only [cellRankVal]
  split_ifs with h₁ h₂ h₂
  · rcases hab with hd | ⟨hd, hc⟩
    · have hs := tri_step (r₁ + c₁)
      have hm := tri_mono (a := r₁ + c₁ + 1) (b := r₂ + c₂) (by omega)
      omega
    · rw [hd]; omega
  · have hs := tri_step (r₁ + c₁)
    have hm1 := tri_mono (a := r₁ + c₁ + 1) (b := k) (by omega)
    have hm2 := tri_mono (a := 2 * k - 1 - (r₂ + c₂)) (b := k - 1) (by omega)
    have hsum := tri_pred_add_tri k
    omega
  · omega
  · set t₁ := 2 * k - 2 - (r₁ + c₁)
    set t₂ := 2 * k - 2 - (r₂ + c₂)
    have ha1 : 2 * k - 1 - (r₁ + c₁) = t₁ + 1 := by omega
    have hb1 : 2 * k - 1 - (r₂ + c₂) = t₂ + 1 := by omega
    rw [ha1, hb1]
    have htri1_le : tri (t₁ + 1) ≤ k * k := (tri_mono (by omega)).trans (tri_le_sq k)
    have htri2_le : tri (t₂ + 1) ≤ k * k := (tri_mono (by omega)).trans (tri_le_sq k)
    rcases hab with hd | ⟨hd, hc⟩
    · have hs := tri_step t₁
      have hm := tri_mono (a := t₂ + 1) (b := t₁) (by omega)
      omega
    · have hteq : t₁ = t₂ := by omega
      rw [hteq]
      omega

private def cellRank (k : ℕ) (a : Fin k × Fin k) : Fin (k * k) :=
  ⟨cellRankVal k a.1.val a.2.val, cellRankVal_lt_sq a⟩

private theorem cellRank_injective (k : ℕ) : Function.Injective (cellRank k) := by
  intro a b h
  rcases antiDiagLt_trichotomy a b with hlt | rfl | hgt
  · have := cellRankVal_strictMono hlt
    have heq : cellRankVal k a.1.val a.2.val = cellRankVal k b.1.val b.2.val :=
      congrArg Fin.val h
    omega
  · rfl
  · have := cellRankVal_strictMono hgt
    have heq : cellRankVal k a.1.val a.2.val = cellRankVal k b.1.val b.2.val :=
      congrArg Fin.val h
    omega

/-- Order-preserving bijection between cells `(r, c) : Fin k × Fin k` (under the anti-diagonal
order `antiDiagLt`) and sequence positions `Fin (k * k)` (`main.tex:853-856`). -/
noncomputable def cellEquiv (k : ℕ) : (Fin k × Fin k) ≃ Fin (k * k) :=
  Equiv.ofBijective (cellRank k) <|
    (Fintype.bijective_iff_injective_and_card (cellRank k)).mpr
      ⟨cellRank_injective k, by simp⟩

theorem cellEquiv_lt_iff {k : ℕ} (a b : Fin k × Fin k) :
    cellEquiv k a < cellEquiv k b ↔ antiDiagLt a b := by
  constructor
  · intro h
    rcases antiDiagLt_trichotomy a b with hlt | rfl | hgt
    · exact hlt
    · exact absurd h (lt_irrefl _)
    · have hval : cellRankVal k b.1.val b.2.val < cellRankVal k a.1.val a.2.val :=
        cellRankVal_strictMono hgt
      have hlt : cellRankVal k a.1.val a.2.val < cellRankVal k b.1.val b.2.val := h
      omega
  · intro h
    exact cellRankVal_strictMono h

theorem cellEquiv_symm_lt_iff {k : ℕ} (p q : Fin (k * k)) :
    p < q ↔ antiDiagLt ((cellEquiv k).symm p) ((cellEquiv k).symm q) := by
  rw [← cellEquiv_lt_iff]
  simp

/-- The Section 3.2 sequence `\omega` of length `k^2`: the value at position `p` is the 1-indexed
row `r + 1` of cell `(cellEquiv k).symm p` (`main.tex:841-856`). -/
noncomputable def lowerBoundSeq (k : ℕ) (p : Fin (k * k)) : ℕ :=
  ((cellEquiv k).symm p).1.val + 1

theorem lowerBoundSeq_apply {k : ℕ} (r c : Fin k) :
    lowerBoundSeq k (cellEquiv k (r, c)) = r.val + 1 := by
  simp [lowerBoundSeq]

theorem lowerBoundSeq_pos {k : ℕ} (p : Fin (k * k)) : 1 ≤ lowerBoundSeq k p := by
  unfold lowerBoundSeq
  omega

theorem lowerBoundSeq_le {k : ℕ} (p : Fin (k * k)) : lowerBoundSeq k p ≤ k := by
  unfold lowerBoundSeq
  exact ((cellEquiv k).symm p).1.isLt

private theorem cellRank_eq_of_val {k : ℕ} (a : Fin k × Fin k) (p : Fin (k * k))
    (h : cellRankVal k a.1.val a.2.val = p.val) : cellEquiv k a = p :=
  Fin.ext h

/-- Concrete verification of `main.tex:856`: for `k = 3`,
`\omega = (1, 2, 1, 3, 2, 1, 3, 2, 3)`. -/
theorem lowerBoundSeq_three :
    List.ofFn (lowerBoundSeq 3) = [1, 2, 1, 3, 2, 1, 3, 2, 3] := by
  have hval : ∀ p : Fin 9, lowerBoundSeq 3 p = (![1, 2, 1, 3, 2, 1, 3, 2, 3] : Fin 9 → ℕ) p := by
    intro p
    have hpt : ∀ (a : Fin 3 × Fin 3) (q : Fin 9),
        cellRankVal 3 a.1.val a.2.val = q.val → lowerBoundSeq 3 q = a.1.val + 1 := by
      intro a q hq
      have hce : cellEquiv 3 a = q := cellRank_eq_of_val a q hq
      rw [← hce, lowerBoundSeq_apply]
    fin_cases p
    · exact hpt (0, 0) 0 (by decide)
    · exact hpt (1, 0) 1 (by decide)
    · exact hpt (0, 1) 2 (by decide)
    · exact hpt (2, 0) 3 (by decide)
    · exact hpt (1, 1) 4 (by decide)
    · exact hpt (0, 2) 5 (by decide)
    · exact hpt (2, 1) 6 (by decide)
    · exact hpt (1, 2) 7 (by decide)
    · exact hpt (2, 2) 8 (by decide)
  rw [show lowerBoundSeq 3 = (![1, 2, 1, 3, 2, 1, 3, 2, 3] : Fin 9 → ℕ) from funext hval]
  decide

end AntiDiagonalOrder

section OptimalAndDiagonals

/-- Column `c` of the `k × k` matrix `M`, forming a copy of `(1, ..., k)` (`main.tex:858-859`). -/
noncomputable def lowerBoundOpt (k : ℕ) (c : Fin k) : Finset (Fin (k * k)) :=
  Finset.univ.image fun r : Fin k ↦ cellEquiv k (r, c)

theorem lowerBoundOpt_isKLISSolution (k : ℕ) :
    IsKLISSolution (lowerBoundSeq k) k (lowerBoundOpt k) := by
  refine ⟨fun c ↦ ?_, fun c₁ c₂ hne ↦ ?_⟩
  · rw [isIncreasingSubseq_iff]
    intro p hp q hq hpq
    simp only [lowerBoundOpt, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    obtain ⟨r₁, rfl⟩ := hp
    obtain ⟨r₂, rfl⟩ := hq
    rw [cellEquiv_lt_iff, antiDiagLt_iff] at hpq
    rw [lowerBoundSeq_apply, lowerBoundSeq_apply]
    dsimp only at hpq
    rcases hpq with h | ⟨_, h⟩
    · omega
    · exact absurd h (lt_irrefl _)
  · dsimp only
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [lowerBoundOpt, Finset.mem_image, Finset.mem_univ, true_and] at hp₁ hp₂
    obtain ⟨r₁, rfl⟩ := hp₁
    obtain ⟨r₂, heq⟩ := hp₂
    have := (cellEquiv k).injective heq
    exact hne (congrArg Prod.snd this).symm

theorem totalLen_lowerBoundOpt (k : ℕ) : totalLen (lowerBoundOpt k) = k * k := by
  rw [totalLen_eq_sum]
  have hcard : ∀ c : Fin k, (lowerBoundOpt k c).card = k := by
    intro c
    unfold lowerBoundOpt
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ h
      exact congrArg Prod.fst ((cellEquiv k).injective h)
  simp [hcard]

/-- `lowerBoundOpt k` is an optimal `k`-LIS solution of `lowerBoundSeq k` with total length `k^2`
(`main.tex:858-859`). -/
theorem lowerBoundOpt_isOptimal (k : ℕ) :
    IsOptimalKLIS (lowerBoundSeq k) k (lowerBoundOpt k) ∧
    totalLen (lowerBoundOpt k) = k * k := by
  refine ⟨⟨lowerBoundOpt_isKLISSolution k, fun L' hL' ↦ ?_⟩, totalLen_lowerBoundOpt k⟩
  rw [totalLen_lowerBoundOpt]
  exact hL'.totalLen_le

/-- Diagonal `D_x` (`1 - k ≤ x ≤ k - 1`) containing all cells `(r, c)` with `c = r + x`
(`main.tex:862-867`). -/
noncomputable def diagSubseq (k : ℕ) (x : ℤ) : Finset (Fin (k * k)) :=
  Finset.univ.filter fun p ↦
    (((cellEquiv k).symm p).2.val : ℤ) = (((cellEquiv k).symm p).1.val : ℤ) + x

theorem mem_diagSubseq_iff {k : ℕ} {x : ℤ} {p : Fin (k * k)} :
    p ∈ diagSubseq k x ↔
      (((cellEquiv k).symm p).2.val : ℤ) = (((cellEquiv k).symm p).1.val : ℤ) + x := by
  simp [diagSubseq]

theorem isIncreasingSubseq_diagSubseq (k : ℕ) (x : ℤ) :
    IsIncreasingSubseq (lowerBoundSeq k) (diagSubseq k x) := by
  rw [isIncreasingSubseq_iff]
  intro p hp q hq hpq
  rw [mem_diagSubseq_iff] at hp hq
  rw [cellEquiv_symm_lt_iff, antiDiagLt_iff] at hpq
  unfold lowerBoundSeq
  rcases hpq with hd | ⟨hd, hc⟩ <;> omega

theorem disjoint_diagSubseq {k : ℕ} {x y : ℤ} (hxy : x ≠ y) :
    Disjoint (diagSubseq k x) (diagSubseq k y) := by
  rw [Finset.disjoint_left]
  intro p hpx hpy
  rw [mem_diagSubseq_iff] at hpx hpy
  omega

/-- Each diagonal `D_x` (`|x| ≤ k`) has cardinality `k - |x|` (`main.tex:862-867`). -/
theorem card_diagSubseq (k : ℕ) (x : ℤ) (hx : x.natAbs ≤ k) :
    (diagSubseq k x).card = k - x.natAbs := by
  by_cases hnonneg : 0 ≤ x
  · let d : ℕ := x.natAbs
    have hdx : (d : ℤ) = x := Int.natAbs_of_nonneg hnonneg
    let f : Fin (k - d) → Fin (k * k) := fun t ↦
      cellEquiv k (⟨t.val, by omega⟩, ⟨t.val + d, by omega⟩)
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ h
      have hpair := (cellEquiv k).injective h
      have hfst : t₁.val = t₂.val := congrArg (fun a ↦ a.1.val) hpair
      exact Fin.ext hfst
    have himg : diagSubseq k x = Finset.univ.image f := by
      ext p
      rw [mem_diagSubseq_iff, Finset.mem_image]
      constructor
      · intro hp
        let a := (cellEquiv k).symm p
        have ha : (a.2.val : ℤ) = (a.1.val : ℤ) + (d : ℤ) := by simpa only [hdx] using hp
        have hrlt : a.1.val < k - d := by
          have := a.2.isLt
          omega
        refine ⟨⟨a.1.val, hrlt⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f]
        have hpair : (⟨a.1.val, by omega⟩, ⟨a.1.val + d, by omega⟩) = a := by
          apply Prod.ext
          · exact Fin.ext rfl
          · exact Fin.ext (by dsimp only; omega)
        rw [hpair]
        exact (cellEquiv k).apply_symm_apply p
      · rintro ⟨t, _, rfl⟩
        dsimp only [f]
        simp only [Equiv.symm_apply_apply]
        omega
    rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  · let d : ℕ := x.natAbs
    have hdx : -(d : ℤ) = x := by
      have hneg : x < 0 := lt_of_not_ge hnonneg
      have h1 : (d : ℤ) = -x := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
      omega
    let f : Fin (k - d) → Fin (k * k) := fun t ↦
      cellEquiv k (⟨t.val + d, by omega⟩, ⟨t.val, by omega⟩)
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ h
      have hpair := (cellEquiv k).injective h
      have hsnd : t₁.val = t₂.val := congrArg (fun a ↦ a.2.val) hpair
      exact Fin.ext hsnd
    have himg : diagSubseq k x = Finset.univ.image f := by
      ext p
      rw [mem_diagSubseq_iff, Finset.mem_image]
      constructor
      · intro hp
        let a := (cellEquiv k).symm p
        have ha : (a.2.val : ℤ) = (a.1.val : ℤ) - (d : ℤ) := by
          have : (a.2.val : ℤ) = (a.1.val : ℤ) + -(d : ℤ) := by simpa only [hdx] using hp
          omega
        have hclt : a.2.val < k - d := by
          have := a.1.isLt
          omega
        refine ⟨⟨a.2.val, hclt⟩, Finset.mem_univ _, ?_⟩
        dsimp only [f]
        have hpair : (⟨a.2.val + d, by omega⟩, ⟨a.2.val, by omega⟩) = a := by
          apply Prod.ext
          · exact Fin.ext (by dsimp only; omega)
          · exact Fin.ext rfl
        rw [hpair]
        exact (cellEquiv k).apply_symm_apply p
      · rintro ⟨t, _, rfl⟩
        dsimp only [f]
        simp only [Equiv.symm_apply_apply]
        omega
    rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]

/-- Diagonal index chosen at 0-based round `t` of Lemma 4 (`main.tex:882`):
`0 ↦ 0` (`A_1 = D_0`), `2i - 1 ↦ i` (`A_{2i} = D_i`), `2i ↦ -i` (`A_{2i+1} = D_{-i}`). -/
def greedyDiagIdx (t : ℕ) : ℤ :=
  if t = 0 then 0
  else if t % 2 = 1 then (((t + 1) / 2 : ℕ) : ℤ)
  else -(((t / 2 : ℕ) : ℤ))

theorem greedyDiagIdx_zero : greedyDiagIdx 0 = 0 := by rfl

theorem greedyDiagIdx_odd (i : ℕ) (hi : 1 ≤ i) : greedyDiagIdx (2 * i - 1) = (i : ℤ) := by
  unfold greedyDiagIdx
  have h1 : 2 * i - 1 ≠ 0 := by omega
  have h2 : (2 * i - 1) % 2 = 1 := by omega
  have h3 : (2 * i - 1 + 1) / 2 = i := by omega
  simp [h1, h2, h3]

theorem greedyDiagIdx_even (i : ℕ) (hi : 1 ≤ i) : greedyDiagIdx (2 * i) = -(i : ℤ) := by
  unfold greedyDiagIdx
  have h1 : 2 * i ≠ 0 := by omega
  have h3 : (2 * i) / 2 = i := by omega
  simp [h1, h3]

theorem natAbs_greedyDiagIdx (t : ℕ) : (greedyDiagIdx t).natAbs = (t + 1) / 2 := by
  unfold greedyDiagIdx
  split_ifs with h0 hodd
  · subst h0; rfl
  · exact Int.natAbs_natCast _
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    omega

theorem greedyDiagIdx_injective : Function.Injective greedyDiagIdx := by
  intro t₁ t₂ h
  unfold greedyDiagIdx at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 <;> omega

/-- The greedy diagonal family `A_1 = D_0`, `A_{2i} = D_i`, `A_{2i+1} = D_{-i}` of Lemma 4
(`main.tex:880-883`). -/
noncomputable def lowerBoundGreedy (k : ℕ) (t : Fin k) : Finset (Fin (k * k)) :=
  diagSubseq k (greedyDiagIdx t.val)

theorem lowerBoundGreedy_isKLISSolution (k : ℕ) :
    IsKLISSolution (lowerBoundSeq k) k (lowerBoundGreedy k) := by
  refine ⟨fun t ↦ isIncreasingSubseq_diagSubseq k _, fun t₁ t₂ hne ↦ ?_⟩
  exact disjoint_diagSubseq fun h ↦ hne (Fin.ext (greedyDiagIdx_injective h))

end OptimalAndDiagonals

section Lemma4

/-- Any strictly increasing subsequence of `lowerBoundSeq k` has length at most `k`. -/
private theorem card_le_k_of_isIncreasingSubseq {k : ℕ} {S : Finset (Fin (k * k))}
    (hS : IsIncreasingSubseq (lowerBoundSeq k) S) : S.card ≤ k := by
  rw [isIncreasingSubseq_iff] at hS
  have hinj : Set.InjOn (lowerBoundSeq k) (S : Set (Fin (k * k))) := by
    intro p hp q hq heq
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (hS p hp q hq hlt))
    · rfl
    · exact absurd heq.symm (ne_of_lt (hS q hq p hp hgt))
  have himg : S.image (lowerBoundSeq k) ⊆ Finset.Icc 1 k := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨p, _, rfl⟩ := hv
    exact Finset.mem_Icc.mpr ⟨lowerBoundSeq_pos p, lowerBoundSeq_le p⟩
  rw [← Finset.card_image_of_injOn hinj]
  calc
    (S.image (lowerBoundSeq k)).card ≤ (Finset.Icc 1 k).card := Finset.card_le_card himg
    _ = k := by rw [Nat.card_Icc]; omega

/-- Core triangular-region bound of Lemma 4 (`main.tex:901-911`): if `1 ≤ j ≤ k` and every cell
`(r, c)` of a strictly increasing subsequence `S` lies in the two triangular regions
`T₁ = { c + j ≤ r }` and `T₂ = { r + j ≤ c }` (i.e. `|c - r| ≥ j`), then `|S| ≤ k - j`. -/
private theorem card_le_sub_of_outside_band {k j : ℕ}
    {S : Finset (Fin (k * k))} (hS : IsIncreasingSubseq (lowerBoundSeq k) S)
    (hband : ∀ p ∈ S,
      ((cellEquiv k).symm p).2.val + j ≤ ((cellEquiv k).symm p).1.val ∨
      ((cellEquiv k).symm p).1.val + j ≤ ((cellEquiv k).symm p).2.val) :
    S.card ≤ k - j := by
  by_cases hempty : S = ∅
  · subst hempty; simp
  have hS' := (isIncreasingSubseq_iff _ _).mp hS
  have hinj : Set.InjOn (lowerBoundSeq k) (S : Set (Fin (k * k))) := by
    intro p hp q hq heq
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · exact absurd heq (ne_of_lt (hS' p hp q hq hlt))
    · rfl
    · exact absurd heq.symm (ne_of_lt (hS' q hq p hp hgt))
  let L : List (Fin (k * k)) := S.sort (· ≤ ·)
  have hLlen : L.length = S.card := S.length_sort (· ≤ ·)
  have hLne : 0 < L.length := by
    rw [hLlen]
    exact Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
  have hLmem : ∀ {m : ℕ} (hm : m < L.length), L[m] ∈ S := fun hm ↦
    (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem hm)
  have hLlt : ∀ {m₁ m₂ : ℕ} (h1 : m₁ < L.length) (h2 : m₂ < L.length),
      m₁ < m₂ → L[m₁] < L[m₂] := by
    intro m₁ m₂ h1 h2 hlt
    have hle := (List.pairwise_iff_getElem.mp (S.pairwise_sort (· ≤ ·))) m₁ m₂ h1 h2 hlt
    have hne := (List.pairwise_iff_getElem.mp (S.sort_nodup (· ≤ ·))) m₁ m₂ h1 h2 hlt
    exact lt_of_le_of_ne hle hne
  have hLle : ∀ {m₁ m₂ : ℕ} (h1 : m₁ < L.length) (h2 : m₂ < L.length),
      m₁ ≤ m₂ → L[m₁] ≤ L[m₂] := by
    intro m₁ m₂ h1 h2 hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hLlt h1 h2 hlt)
  have hval_mono : ∀ {p q : Fin (k * k)}, p ∈ S → q ∈ S → p ≤ q →
      lowerBoundSeq k p ≤ lowerBoundSeq k q := by
    intro p q hp hq hpq
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hS' p hp q hq hlt)
  -- Case (i): S starts in T₁ (c + j ≤ r)
  by_cases hstart :
      ((cellEquiv k).symm L[0]).2.val + j ≤ ((cellEquiv k).symm L[0]).1.val
  · have himg : S.image (lowerBoundSeq k) ⊆ Finset.Icc (j + 1) k := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      have hpL : p ∈ L := (Finset.mem_sort (r := (· ≤ ·))).mpr hp
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hpL
      have hge : lowerBoundSeq k L[0] ≤ lowerBoundSeq k L[m] :=
        hval_mono (hLmem hLne) (hLmem hm) (hLle hLne hm (Nat.zero_le m))
      have h0 : j + 1 ≤ lowerBoundSeq k L[0] := by unfold lowerBoundSeq; omega
      exact Finset.mem_Icc.mpr ⟨le_trans h0 hge, lowerBoundSeq_le _⟩
    rw [← Finset.card_image_of_injOn hinj]
    calc
      (S.image (lowerBoundSeq k)).card ≤ (Finset.Icc (j + 1) k).card := Finset.card_le_card himg
      _ = k - j := by rw [Nat.card_Icc]; omega
  -- Case (ii): S ends in T₂ (r + j ≤ c)
  · have hlast_lt : L.length - 1 < L.length := Nat.sub_lt hLne (by decide)
    by_cases hend :
        ((cellEquiv k).symm L[L.length - 1]).1.val + j ≤
          ((cellEquiv k).symm L[L.length - 1]).2.val
    · have himg : S.image (lowerBoundSeq k) ⊆ Finset.Icc 1 (k - j) := by
        intro v hv
        rw [Finset.mem_image] at hv
        obtain ⟨p, hp, rfl⟩ := hv
        have hpL : p ∈ L := (Finset.mem_sort (r := (· ≤ ·))).mpr hp
        obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hpL
        have hle : lowerBoundSeq k L[m] ≤ lowerBoundSeq k L[L.length - 1] :=
          hval_mono (hLmem hm) (hLmem hlast_lt) (hLle hm hlast_lt (by omega))
        have hend_le : lowerBoundSeq k L[L.length - 1] ≤ k - j := by
          have hc := ((cellEquiv k).symm L[L.length - 1]).2.isLt
          unfold lowerBoundSeq
          omega
        exact Finset.mem_Icc.mpr ⟨lowerBoundSeq_pos _, le_trans hle hend_le⟩
      rw [← Finset.card_image_of_injOn hinj]
      calc
        (S.image (lowerBoundSeq k)).card ≤ (Finset.Icc 1 (k - j)).card :=
          Finset.card_le_card himg
        _ = k - j := by rw [Nat.card_Icc]; omega
    -- Case (iii): S starts in T₂ and ends in T₁; pick consecutive L[m - 1] ∈ T₂, L[m] ∈ T₁
    · have hlast_T1 :
          ((cellEquiv k).symm L[L.length - 1]).2.val + j ≤
            ((cellEquiv k).symm L[L.length - 1]).1.val :=
        (hband _ (hLmem hlast_lt)).resolve_right hend
      let P : ℕ → Prop := fun m ↦ ∃ hm : m < L.length,
        ((cellEquiv k).symm L[m]).2.val + j ≤ ((cellEquiv k).symm L[m]).1.val
      classical
      have hexP : ∃ m, P m := ⟨L.length - 1, hlast_lt, hlast_T1⟩
      let m : ℕ := Nat.find hexP
      have hmP : P m := Nat.find_spec hexP
      obtain ⟨hm_lt, hm_T1⟩ := hmP
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        simp only [hm0] at hm_T1
        exact hstart hm_T1
      have hprev_lt : m - 1 < L.length := by omega
      have hprev_not_T1 :
          ¬(((cellEquiv k).symm L[m - 1]).2.val + j ≤ ((cellEquiv k).symm L[m - 1]).1.val) := by
        intro hT1
        exact Nat.find_min hexP (show m - 1 < m by omega) ⟨hprev_lt, hT1⟩
      have hprev_T2 :
          ((cellEquiv k).symm L[m - 1]).1.val + j ≤ ((cellEquiv k).symm L[m - 1]).2.val :=
        (hband _ (hLmem hprev_lt)).resolve_left hprev_not_T1
      let a₁ := (cellEquiv k).symm L[m - 1]
      let a₂ := (cellEquiv k).symm L[m]
      have h12_lt : L[m - 1] < L[m] := hLlt hprev_lt hm_lt (by omega)
      have h12_ad : antiDiagLt a₁ a₂ := (cellEquiv_symm_lt_iff _ _).mp h12_lt
      have h12_val : lowerBoundSeq k L[m - 1] < lowerBoundSeq k L[m] :=
        hS' _ (hLmem hprev_lt) _ (hLmem hm_lt) h12_lt
      have hr_lt : a₁.1.val < a₂.1.val := by
        unfold lowerBoundSeq at h12_val
        dsimp only [a₁, a₂]
        omega
      have hdiag_lt : a₁.1.val + a₁.2.val < a₂.1.val + a₂.2.val := by
        rw [antiDiagLt_iff] at h12_ad
        rcases h12_ad with h | ⟨heq, hclt⟩
        · exact h
        · omega
      have hgap : a₁.1.val + j < a₂.1.val := by
        have hT2 : a₁.1.val + j ≤ a₁.2.val := hprev_T2
        have hT1 : a₂.2.val + j ≤ a₂.1.val := hm_T1
        omega
      have himg : S.image (lowerBoundSeq k) ⊆
          Finset.Icc 1 (a₁.1.val + 1) ∪ Finset.Icc (a₁.1.val + j + 2) k := by
        intro v hv
        rw [Finset.mem_image] at hv
        obtain ⟨p, hp, rfl⟩ := hv
        have hpL : p ∈ L := (Finset.mem_sort (r := (· ≤ ·))).mpr hp
        obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hpL
        by_cases hule : u ≤ m - 1
        · apply Finset.mem_union_left
          have hle := hval_mono (hLmem hu) (hLmem hprev_lt) (hLle hu hprev_lt hule)
          have h1 : lowerBoundSeq k L[m - 1] = a₁.1.val + 1 := rfl
          exact Finset.mem_Icc.mpr ⟨lowerBoundSeq_pos _, by omega⟩
        · apply Finset.mem_union_right
          have hge := hval_mono (hLmem hm_lt) (hLmem hu) (hLle hm_lt hu (by omega))
          have h2 : lowerBoundSeq k L[m] = a₂.1.val + 1 := rfl
          exact Finset.mem_Icc.mpr ⟨by omega, lowerBoundSeq_le _⟩
      rw [← Finset.card_image_of_injOn hinj]
      have ha2lt : a₂.1.val < k := a₂.1.isLt
      calc
        (S.image (lowerBoundSeq k)).card
          ≤ (Finset.Icc 1 (a₁.1.val + 1) ∪ Finset.Icc (a₁.1.val + j + 2) k).card :=
            Finset.card_le_card himg
        _ ≤ (Finset.Icc 1 (a₁.1.val + 1)).card + (Finset.Icc (a₁.1.val + j + 2) k).card :=
            Finset.card_union_le _ _
        _ = k - j := by
            rw [Nat.card_Icc, Nat.card_Icc]
            omega

/-- Lemma 4, part 1 (`main.tex:879-911`): the `k` longest diagonals
`A_1 = D_0`, `A_{2i} = D_i`, `A_{2i+1} = D_{-i}` form a valid greedy `k`-LIS execution on
`lowerBoundSeq k`. -/
theorem lowerBoundGreedy_isGreedy (k : ℕ) :
    IsGreedyKLIS (lowerBoundSeq k) k (lowerBoundGreedy k) := by
  refine ⟨lowerBoundGreedy_isKLISSolution k, fun t S hSinc hSdisj ↦ ?_⟩
  by_cases ht0 : t.val = 0
  · have hcard : (lowerBoundGreedy k t).card = k := by
      unfold lowerBoundGreedy
      rw [ht0, greedyDiagIdx_zero, card_diagSubseq k 0 (by simp)]
      simp
    rw [hcard]
    exact card_le_k_of_isIncreasingSubseq hSinc
  · let j : ℕ := (t.val + 1) / 2
    have hj_pos : 1 ≤ j := by dsimp only [j]; omega
    have hj_le : j ≤ k := by
      have := t.isLt
      dsimp only [j]
      omega
    have hcard : (lowerBoundGreedy k t).card = k - j := by
      unfold lowerBoundGreedy
      rw [card_diagSubseq k (greedyDiagIdx t.val) (by rw [natAbs_greedyDiagIdx]; exact hj_le),
        natAbs_greedyDiagIdx]
    rw [hcard]
    apply card_le_sub_of_outside_band hSinc
    intro p hp
    have hnotused : p ∉ greedyUsed (lowerBoundGreedy k) t.val :=
      Finset.disjoint_left.mp hSdisj hp
    rw [mem_greedyUsed_iff] at hnotused
    set r := ((cellEquiv k).symm p).1.val
    set c := ((cellEquiv k).symm p).2.val
    by_contra hcontr
    push Not at hcontr
    have hlt_abs : ((c : ℤ) - (r : ℤ)).natAbs < j := by omega
    let x : ℤ := (c : ℤ) - (r : ℤ)
    have hmem_diag : p ∈ diagSubseq k x := by
      rw [mem_diagSubseq_iff]
      dsimp only [r, c, x]
      omega
    by_cases hx0 : x = 0
    · apply hnotused
      refine ⟨⟨0, by omega⟩, show (0 : ℕ) < t.val by omega, ?_⟩
      unfold lowerBoundGreedy
      simpa only [greedyDiagIdx_zero, hx0] using hmem_diag
    · by_cases hxpos : 0 < x
      · let m : ℕ := x.natAbs
        have hm1 : 1 ≤ m := by dsimp only [m]; omega
        have hmj : m < j := hlt_abs
        have hmx : (m : ℤ) = x := Int.natAbs_of_nonneg (le_of_lt hxpos)
        have hslt : 2 * m - 1 < t.val := by dsimp only [j] at hmj; omega
        apply hnotused
        refine ⟨⟨2 * m - 1, lt_trans hslt t.isLt⟩, hslt, ?_⟩
        unfold lowerBoundGreedy
        simpa only [greedyDiagIdx_odd m hm1, hmx] using hmem_diag
      · let m : ℕ := x.natAbs
        have hm1 : 1 ≤ m := by dsimp only [m]; omega
        have hmj : m < j := hlt_abs
        have hmx : -(m : ℤ) = x := by
          have hneg : x ≤ 0 := le_of_not_gt hxpos
          have h1 : (m : ℤ) = -x := Int.ofNat_natAbs_of_nonpos hneg
          omega
        have hslt : 2 * m < t.val := by dsimp only [j] at hmj; omega
        apply hnotused
        refine ⟨⟨2 * m, lt_trans hslt t.isLt⟩, hslt, ?_⟩
        unfold lowerBoundGreedy
        simpa only [greedyDiagIdx_even m hm1, hmx] using hmem_diag

private theorem sum_half_succ_eq_sq_div_four (k : ℕ) :
    (∑ t ∈ Finset.range k, (t + 1) / 2) = k * k / 4 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have h1 : (q + q) * (q + q) / 4 = q * q := by
        rw [show (q + q) * (q + q) = 4 * (q * q) by ring]
        exact Nat.mul_div_right _ (by decide)
      have h2 : (q + q + 1) * (q + q + 1) / 4 = q * q + q := by
        rw [show (q + q + 1) * (q + q + 1) = 4 * (q * q + q) + 1 by ring]
        omega
      omega
    · have h1 : (2 * q + 1) * (2 * q + 1) / 4 = q * q + q := by
        rw [show (2 * q + 1) * (2 * q + 1) = 4 * (q * q + q) + 1 by ring]
        omega
      have h2 : (2 * q + 1 + 1) * (2 * q + 1 + 1) / 4 = q * q + 2 * q + 1 := by
        rw [show (2 * q + 1 + 1) * (2 * q + 1 + 1) = 4 * (q * q + 2 * q + 1) by ring]
        exact Nat.mul_div_right _ (by decide)
      omega

/-- Closed-form natural-number expression for `totalLen (lowerBoundGreedy k)` (`main.tex:913-920`):
`g_k = (3 * k^2 + 3) / 4` (`= (3k^2 + 1) / 4` when `k` is odd, `= 3k^2 / 4` when `k` is even). -/
theorem totalLen_lowerBoundGreedy (k : ℕ) :
    totalLen (lowerBoundGreedy k) = (3 * k * k + 3) / 4 := by
  rw [totalLen_eq_sum]
  have hterm : ∀ t : Fin k, (lowerBoundGreedy k t).card = k - (t.val + 1) / 2 := by
    intro t
    unfold lowerBoundGreedy
    have hle : (greedyDiagIdx t.val).natAbs ≤ k := by
      rw [natAbs_greedyDiagIdx]
      have := t.isLt
      omega
    rw [card_diagSubseq k _ hle, natAbs_greedyDiagIdx]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ k - (t + 1) / 2) k]
  have hadd : (∑ t ∈ Finset.range k, (k - (t + 1) / 2)) +
      (∑ t ∈ Finset.range k, (t + 1) / 2) = k * k := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∀ t ∈ Finset.range k, k - (t + 1) / 2 + (t + 1) / 2 = k := by
      intro t ht
      rw [Finset.mem_range] at ht
      omega
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [sum_half_succ_eq_sq_div_four] at hadd
  have h3 : 3 * k * k = 3 * (k * k) := by ring
  omega

/-- Parity split of `totalLen (lowerBoundGreedy k)` (`main.tex:914-920`):
- when `k` is even, `g_k = 3 * k^2 / 4`;
- when `k` is odd, `g_k = (3 * k^2 + 1) / 4`. -/
theorem totalLen_lowerBoundGreedy_of_even {k : ℕ} (heven : Even k) :
    totalLen (lowerBoundGreedy k) = 3 * k * k / 4 := by
  rw [totalLen_lowerBoundGreedy]
  rcases heven with ⟨q, rfl⟩
  have h1 : 3 * (q + q) * (q + q) = 4 * (3 * q * q) := by ring
  omega

/-- Odd-`k` formula of `main.tex:917`: `g_k = (3 * k^2 + 1) / 4`. -/
theorem totalLen_lowerBoundGreedy_of_odd {k : ℕ} (hodd : Odd k) :
    totalLen (lowerBoundGreedy k) = (3 * k * k + 1) / 4 := by
  rw [totalLen_lowerBoundGreedy]
  rcases hodd with ⟨q, rfl⟩
  have h1 : 3 * (2 * q + 1) * (2 * q + 1) + 1 = 4 * (3 * q * q + 3 * q + 1) := by ring
  omega

/-- Lemma 4, part 2 (`main.tex:883, 913-920`): `g_k = ⌈(3 / 4) k^2⌉`. -/
theorem totalLen_lowerBoundGreedy_eq_ceil (k : ℕ) :
    totalLen (lowerBoundGreedy k) = Nat.ceil ((3 : ℝ) / 4 * (k : ℝ) ^ 2) := by
  rw [totalLen_lowerBoundGreedy]
  symm
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hksq : 1 ≤ k * k := Nat.mul_pos (Nat.pos_of_ne_zero hk0) (Nat.pos_of_ne_zero hk0)
    have h3 : 3 * k * k = 3 * (k * k) := by ring
    rw [Nat.ceil_eq_iff (by omega)]
    have h4 : (4 : ℝ) * (((3 * k * k + 3) / 4 : ℕ) : ℝ) ≥ 3 * (k : ℝ) ^ 2 := by
      have hnat : 3 * k * k ≤ 4 * ((3 * k * k + 3) / 4) := by omega
      have hR : ((3 * k * k : ℕ) : ℝ) ≤ ((4 * ((3 * k * k + 3) / 4) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hR
      nlinarith
    have h4lt : (4 : ℝ) * (((3 * k * k + 3) / 4 - 1 : ℕ) : ℝ) < 3 * (k : ℝ) ^ 2 := by
      have hnat : 4 * ((3 * k * k + 3) / 4 - 1) < 3 * k * k := by omega
      have hR : ((4 * ((3 * k * k + 3) / 4 - 1) : ℕ) : ℝ) < ((3 * k * k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hR
      nlinarith
    constructor <;> linarith

/-- Equation `(\ref{equa:3/4})` (`main.tex:838`): for every `k ≥ 1`,
`g_k / |\OPT| = (1 / k^2) * ⌈(3 / 4) k^2⌉`. -/
theorem lowerBound_approx_ratio {k : ℕ} (hk : 1 ≤ k) :
    (totalLen (lowerBoundGreedy k) : ℝ) / (totalLen (lowerBoundOpt k) : ℝ) =
      (1 / (k : ℝ) ^ 2) * (Nat.ceil ((3 : ℝ) / 4 * (k : ℝ) ^ 2) : ℝ) := by
  rw [totalLen_lowerBoundGreedy_eq_ceil, totalLen_lowerBoundOpt]
  push_cast
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  field_simp [hk_ne]

/-- Exact `3 / 4` ratio for every even `k ≥ 2` (`main.tex:834-839`). -/
theorem lowerBound_approx_ratio_of_even {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    (totalLen (lowerBoundGreedy k) : ℝ) / (totalLen (lowerBoundOpt k) : ℝ) = 3 / 4 := by
  rw [totalLen_lowerBoundGreedy_of_even heven, totalLen_lowerBoundOpt]
  rcases heven with ⟨q, rfl⟩
  have hq : 1 ≤ q := by omega
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hdiv : 3 * (q + q) * (q + q) / 4 = 3 * q * q := by
    rw [show 3 * (q + q) * (q + q) = 4 * (3 * q * q) by ring]
    exact Nat.mul_div_right _ (by decide)
  rw [hdiv]
  push_cast
  field_simp [hq_ne]
  ring

end Lemma4

end KLIS

end Papers.arxiv_2404_10514
