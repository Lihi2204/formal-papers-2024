module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Hollom, "A uniform bound on almost
   colour-balanced perfect matchings in colour-balanced cliques", arXiv:2410.07993,
   https://arxiv.org/abs/2410.07993. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07993.Grouping
public import Papers.arxiv_2410_07993.WarmUp

import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Sort

/-!
# Partial Order on Pairs of Colour Sets

Formalization of Hollom (`arXiv:2410.07993`) partial ordering on pairs of colour groups:
`PairGt` (`≻`), `PairIncomp` (`∼`), `PairEquiv` (`≃`), quotient strict linear order `quotPairGt`,
buckets `bucket` (`B_0 ≻ ⋯ ≻ B_{s-1}`), `lem_s_is_big_ne`, `lem_s_is_big_card`, extremal bucket
identities (`bucketOf_zero_zero`, `bucketOf_last_last`), and `obs_no_down_arrows`. All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_07993.PairGt`, `PairIncomp`, `PairEquiv`: strict partial order,
  incomparability, and equivalence closure on `Fin P.t × Fin P.t`.
- `Papers.arxiv_2410_07993.quotPairGt`, `bucketCount`, `bucketOf`, `bucket`: strict linear
  quotient order and ordered equivalence classes `B_0 ≻ ⋯ ≻ B_{s-1}`.
- `Papers.arxiv_2410_07993.lem_s_is_big_ne`, `lem_s_is_big_card`: row/column inequivalence and
  bucket-count lower bound `2 * P.t - 1 ≤ bucketCount P m`.
- `Papers.arxiv_2410_07993.bucketOf_zero_zero`, `bucketOf_last_last`: extreme pairs lie in
  the first and last buckets.
- `Papers.arxiv_2410_07993.obs_no_down_arrows`: no 2-edge swap moves strictly downward across
  buckets under `HasNoContradictingSwap`.

## Source correspondence

Corresponds to `arXiv:2410.07993`, `subsec:partial-order` (`main.tex:273-321`):
- `def:partial-order`: `PairGt`, `PairIncomp`, `PairEquiv`, `bucketCount`, `bucketOf`, `bucket`,
  `bucketOf_zero_zero`, `bucketOf_last_last`.
- `lem:s-is-big`: `lem_s_is_big_ne`, `lem_s_is_big_card`.
- `obs:no-down-arrows`: `obs_no_down_arrows`.

## Formalization Notes

None (in `main.tex:310`, the intermediate bound `< 2(4^{ℓk})` fails when `ℓ = 0, r ≥ 1`, while
the final inequality `< 4^{(ℓ+1)k}` at `main.tex:311` holds for all `k ≥ 2` and `ℓ ≥ 0`, proved
directly via `four_mul_sub_add_lt`).
-/

public section

namespace Papers.arxiv_2410_07993

open Finset SimpleGraph

/-! ### 1. The Strict Partial Order `PairGt` -/

/-- `p ≻ q` on `Fin P.t × Fin P.t` (`\label{def:partial-order}`, `main.tex:L277-281`): every
`(x, y) ∈ A_{p.1} × A_{p.2}` and `(x', y') ∈ A_{q.1} × A_{q.2}` satisfy
`m x' + m y' + 4 < m x + m y`. -/
def PairGt {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) (p q : Fin P.t × Fin P.t) : Prop :=
  ∀ x ∈ P.groupSet p.1, ∀ y ∈ P.groupSet p.2,
    ∀ x' ∈ P.groupSet q.1, ∀ y' ∈ P.groupSet q.2, m x' + m y' + 4 < m x + m y

/-- Definitional expansion of `PairGt`. -/
theorem pairGt_def {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) (p q : Fin P.t × Fin P.t) :
    PairGt P m p q = (∀ x ∈ P.groupSet p.1, ∀ y ∈ P.groupSet p.2,
      ∀ x' ∈ P.groupSet q.1, ∀ y' ∈ P.groupSet q.2, m x' + m y' + 4 < m x + m y) := by rfl

/-- Logical characterization of `PairGt`. -/
theorem pairGt_iff {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) (p q : Fin P.t × Fin P.t) :
    PairGt P m p q ↔ ∀ x ∈ P.groupSet p.1, ∀ y ∈ P.groupSet p.2,
      ∀ x' ∈ P.groupSet q.1, ∀ y' ∈ P.groupSet q.2, m x' + m y' + 4 < m x + m y := Iff.rfl

/-- Under antitone `m`, `PairGt P m p q` reduces to endpoint minima and maxima. -/
theorem pairGt_iff_endpoints {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ} (hm : Antitone m)
    (p q : Fin P.t × Fin P.t) :
    PairGt P m p q ↔
      P.groupMax m q.1 + P.groupMax m q.2 + 4 < P.groupMin m p.1 + P.groupMin m p.2 :=
  ⟨fun h ↦ by
    rw [P.groupMax_def, P.groupMax_def, P.groupMin_def, P.groupMin_def]
    exact h _ (P.groupMin_mem _) _ (P.groupMin_mem _) _ (P.groupMax_mem _) _ (P.groupMax_mem _),
   fun h x hx y hy x' hx' y' hy' ↦ by
    have := P.groupMin_le_apply hm hx; have := P.groupMin_le_apply hm hy
    have := P.apply_le_groupMax hm hx'; have := P.apply_le_groupMax hm hy'; omega⟩

/-- `PairGt` is irreflexive. -/
theorem pairGt_irrefl {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ} (p : Fin P.t × Fin P.t) :
    ¬ PairGt P m p p := fun h ↦ by
  obtain ⟨x, hx⟩ := P.groupSet_nonempty p.1; obtain ⟨y, hy⟩ := P.groupSet_nonempty p.2
  have := h x hx y hy x hx y hy; omega

/-- `PairGt` is transitive. -/
theorem pairGt_trans {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ} {p q r : Fin P.t × Fin P.t}
    (hpq : PairGt P m p q) (hqr : PairGt P m q r) : PairGt P m p r := by
  intro x hx y hy x' hx' y' hy'
  obtain ⟨a, ha⟩ := P.groupSet_nonempty q.1; obtain ⟨b, hb⟩ := P.groupSet_nonempty q.2
  have := hpq x hx y hy a ha b hb; have := hqr a ha b hb x' hx' y' hy'; omega

/-- `PairGt` is asymmetric. -/
theorem pairGt_asymm {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ} {p q : Fin P.t × Fin P.t}
    (hpq : PairGt P m p q) : ¬ PairGt P m q p := fun hqp ↦ pairGt_irrefl p (pairGt_trans hpq hqp)

/-- Swapping the coordinates of the left argument preserves `PairGt`. -/
theorem pairGt_swap_left {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (p q : Fin P.t × Fin P.t) : PairGt P m p.swap q ↔ PairGt P m p q :=
  ⟨fun h x hx y hy x' hx' y' hy' ↦ by simpa [add_comm] using h y hy x hx x' hx' y' hy',
   fun h x hx y hy x' hx' y' hy' ↦ by simpa [add_comm] using h y hy x hx x' hx' y' hy'⟩

/-- Swapping the coordinates of the right argument preserves `PairGt`. -/
theorem pairGt_swap_right {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (p q : Fin P.t × Fin P.t) : PairGt P m p q.swap ↔ PairGt P m p q :=
  ⟨fun h x hx y hy x' hx' y' hy' ↦ by simpa [add_comm (m x')] using h x hx y hy y' hy' x' hx',
   fun h x hx y hy x' hx' y' hy' ↦ by simpa [add_comm (m x')] using h x hx y hy y' hy' x' hx'⟩

private lemma pairGt_of_lt_le {k : ℕ} (hk : 2 ≤ k) {P : ColorPartition k} {m : Fin k → ℕ}
    (hm : Antitone m) (hstable : P.IsGreedyStable m)
    (hwidth : ∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k))
    {p q : Fin P.t × Fin P.t} (hp1 : p.1 < q.1) (hp2 : p.2 ≤ q.2) : PairGt P m p q := by
  have hgap := gap_gt_of_lt hstable hm hp1; have hw_lt := sum_groupWidth_lt P m hwidth
  have hw_le : P.groupWidth m q.2 ≤ ∑ i : Fin P.t, P.groupWidth m i :=
    single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ q.2)
  have := P.groupMin_antitone hm hp2; have := P.groupMax_le_groupMin_of_lt hm hp1
  have := P.groupMin_le_groupMax hm q.2
  have h16 : 4 ^ 2 ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hmul : 16 * 4 ^ ((k - P.t) * k) ≤ 4 ^ ((k - P.t + 1) * k) := by
    rw [add_mul, one_mul, add_comm ((k - P.t) * k) k, pow_add]; exact Nat.mul_le_mul_right _ h16
  rw [P.groupWidth_def] at hw_le; rw [pairGt_iff_endpoints hm]; omega

/-- Coordinatewise dominance with `p ≠ q` implies `PairGt P m p q`. -/
theorem pairGt_of_le_le_ne {k : ℕ} (hk : 2 ≤ k) {P : ColorPartition k} {m : Fin k → ℕ}
    (hm : Antitone m) (hstable : P.IsGreedyStable m)
    (hwidth : ∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k))
    {p q : Fin P.t × Fin P.t} (hp1 : p.1 ≤ q.1) (hp2 : p.2 ≤ q.2) (hne : p ≠ q) :
    PairGt P m p q := by
  by_cases h1 : p.1 < q.1
  · exact pairGt_of_lt_le hk hm hstable hwidth h1 hp2
  · have h2 : p.2 < q.2 :=
      lt_of_le_of_ne hp2 fun heq2 ↦ hne (Prod.ext (le_antisymm hp1 (not_lt.mp h1)) heq2)
    rw [← pairGt_swap_left p q, ← pairGt_swap_right p.swap q]
    exact pairGt_of_lt_le hk hm hstable hwidth h2 hp1

/-! ### 2. Incomparability `PairIncomp` and Equivalence Closure `PairEquiv` -/

/-- Incomparability `p ∼ q` with respect to `PairGt`. -/
def PairIncomp {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) (p q : Fin P.t × Fin P.t) : Prop :=
  ¬ PairGt P m p q ∧ ¬ PairGt P m q p

/-- Definitional expansion of `PairIncomp`. -/
theorem pairIncomp_def {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) (p q : Fin P.t × Fin P.t) :
    PairIncomp P m p q = (¬ PairGt P m p q ∧ ¬ PairGt P m q p) := by rfl

/-- Logical characterization of `PairIncomp`. -/
theorem pairIncomp_iff {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) (p q : Fin P.t × Fin P.t) :
    PairIncomp P m p q ↔ ¬ PairGt P m p q ∧ ¬ PairGt P m q p := by exact Iff.rfl

/-- `PairIncomp` is reflexive. -/
theorem pairIncomp_refl {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (p : Fin P.t × Fin P.t) : PairIncomp P m p p := ⟨pairGt_irrefl p, pairGt_irrefl p⟩

/-- `PairIncomp` is symmetric. -/
theorem pairIncomp_symm {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    {p q : Fin P.t × Fin P.t} (h : PairIncomp P m p q) : PairIncomp P m q p := ⟨h.2, h.1⟩

/-- Any pair `p` is incomparable with `p.swap`. -/
theorem pairIncomp_swap {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (p : Fin P.t × Fin P.t) : PairIncomp P m p p.swap :=
  ⟨fun h ↦ pairGt_irrefl p ((pairGt_swap_right p p).mp h),
   fun h ↦ pairGt_irrefl p ((pairGt_swap_left p p).mp h)⟩

/-- Under antitone `m`, `PairIncomp` is overlap of `[groupMin p - 2, groupMax p + 2]`. -/
theorem pairIncomp_iff_interval_overlap {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (hm : Antitone m) (p q : Fin P.t × Fin P.t) : PairIncomp P m p q ↔
      P.groupMin m p.1 + P.groupMin m p.2 ≤ P.groupMax m q.1 + P.groupMax m q.2 + 4 ∧
        P.groupMin m q.1 + P.groupMin m q.2 ≤ P.groupMax m p.1 + P.groupMax m p.2 + 4 := by
  rw [pairIncomp_iff, pairGt_iff_endpoints hm, pairGt_iff_endpoints hm]; omega

/-- Interval overlap upper bound on `groupMin` differences in `ℤ`. -/
theorem groupMin_sub_le_of_pairIncomp {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (hm : Antitone m) {p q : Fin P.t × Fin P.t} (hpq : PairIncomp P m p q) :
    (P.groupMin m p.1 : ℤ) + P.groupMin m p.2 - (P.groupMin m q.1 + P.groupMin m q.2) ≤
      4 + P.groupWidth m q.1 + P.groupWidth m q.2 := by
  have hov := ((pairIncomp_iff_interval_overlap hm p q).mp hpq).1
  have := P.groupMin_le_groupMax hm q.1; have := P.groupMin_le_groupMax hm q.2
  rw [P.groupWidth_def, P.groupWidth_def]; omega

/-- Equivalence closure `≃` of `PairIncomp` on `Fin P.t × Fin P.t`. -/
def PairEquiv {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) :
    Fin P.t × Fin P.t → Fin P.t × Fin P.t → Prop := Relation.EqvGen (PairIncomp P m)

/-- `PairEquiv P m` is an equivalence relation. -/
theorem pairEquiv_equivalence {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) :
    Equivalence (PairEquiv P m) := Relation.EqvGen.is_equivalence _

/-- `PairEquiv` is reflexive. -/
theorem pairEquiv_refl {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (p : Fin P.t × Fin P.t) : PairEquiv P m p p := Relation.EqvGen.refl p

/-- `PairEquiv` is symmetric. -/
theorem pairEquiv_symm {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ} {p q : Fin P.t × Fin P.t}
    (h : PairEquiv P m p q) : PairEquiv P m q p := Relation.EqvGen.symm p q h

/-- `PairEquiv` is transitive. -/
theorem pairEquiv_trans {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ} {p q r : Fin P.t × Fin P.t}
    (h1 : PairEquiv P m p q) (h2 : PairEquiv P m q r) : PairEquiv P m p r := .trans p q r h1 h2

/-- Every `PairIncomp` pair lies in `PairEquiv`. -/
theorem pairEquiv_of_pairIncomp {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    {p q : Fin P.t × Fin P.t} (h : PairIncomp P m p q) : PairEquiv P m p q :=
  Relation.EqvGen.rel p q h

/-- Every pair `p` is `PairEquiv`-equivalent to `p.swap`. -/
theorem pairEquiv_swap {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ} (p : Fin P.t × Fin P.t) :
    PairEquiv P m p p.swap := pairEquiv_of_pairIncomp (pairIncomp_swap p)

private lemma rev_chain {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ} {r : ℕ}
    (c : Fin (r + 1) → Fin P.t × Fin P.t)
    (hc : ∀ i : Fin r, PairIncomp P m (c i.castSucc) (c i.succ)) :
    (fun i : Fin (r + 1) ↦ c i.rev) 0 = c (Fin.last r) ∧
      (fun i : Fin (r + 1) ↦ c i.rev) (Fin.last r) = c 0 ∧
      ∀ i : Fin r, PairIncomp P m (c i.castSucc.rev) (c i.succ.rev) := by
  refine ⟨by simp, by simp, fun i ↦ ?_⟩
  let j : Fin r := ⟨r - 1 - i.1, by omega⟩
  rw [show i.succ.rev = j.castSucc from Fin.ext (by simp [j, Fin.val_rev]; omega),
      show i.castSucc.rev = j.succ from Fin.ext (by simp [j, Fin.val_rev]; omega)]
  exact pairIncomp_symm (hc j)

/-- `PairEquiv P m p q` holds iff there is a finite `PairIncomp`-chain from `p` to `q`. -/
theorem pairEquiv_iff_exists_chain {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (p q : Fin P.t × Fin P.t) :
    PairEquiv P m p q ↔ ∃ (r : ℕ) (c : Fin (r + 1) → Fin P.t × Fin P.t),
      c 0 = p ∧ c (Fin.last r) = q ∧ ∀ i : Fin r, PairIncomp P m (c i.castSucc) (c i.succ) := by
  constructor
  · intro h; induction h with
    | rel a b hab =>
      exact ⟨1, fun i ↦ if i = 0 then a else b, rfl, rfl,
        fun i ↦ Subsingleton.elim i 0 ▸ by simpa using hab⟩
    | refl a => exact ⟨0, fun _ ↦ a, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | symm _ _ _ ih =>
      rcases ih with ⟨r, c, hc0, hcl, hc⟩; obtain ⟨h0, hl, hs⟩ := rev_chain c hc
      exact ⟨r, fun i ↦ c i.rev, h0.trans hcl, hl.trans hc0, hs⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨r1, c1, h10, h1l, hc1⟩; rcases ih2 with ⟨r2, c2, h20, h2l, hc2⟩
      let c : Fin (r1 + r2 + 1) → Fin P.t × Fin P.t := fun i ↦
        if h : i.1 ≤ r1 then c1 ⟨i.1, by omega⟩ else c2 ⟨i.1 - r1, by omega⟩
      refine ⟨r1 + r2, c, by simp [c, h10], ?_, fun i ↦ ?_⟩
      · dsimp [c]; split_ifs with h
        · obtain rfl : r2 = 0 := by have : (Fin.last (r1 + r2)).1 = r1 + r2 := rfl; omega
          simpa [Fin.last] using h1l.trans (h20.symm.trans h2l)
        · exact (congrArg c2 (Fin.ext (by simp))).trans h2l
      · have hi := i.isLt; dsimp [c]; split_ifs with h1 h2 h2
        · exact hc1 ⟨i.1, by omega⟩
        · rw [show (⟨i.1, by omega⟩ : Fin (r1 + 1)) = Fin.last r1 from Fin.ext (by simp; omega),
            show (⟨i.1 + 1 - r1, by omega⟩ : Fin (r2 + 1)) = (⟨0, by omega⟩ : Fin r2).succ from
              Fin.ext (by simp; omega), h1l, ← h20]; exact hc2 ⟨0, by omega⟩
        · omega
        · rw [show (⟨i.1 + 1 - r1, by omega⟩ : Fin (r2 + 1)) =
            (⟨i.1 - r1, by omega⟩ : Fin r2).succ from Fin.ext (by simp; omega)]
          exact hc2 ⟨i.1 - r1, by omega⟩
  · rintro ⟨r, c, hc0, hcl, hc⟩
    suffices h : ∀ j : Fin (r + 1), PairEquiv P m (c 0) (c j) from hc0 ▸ hcl ▸ h (Fin.last r)
    intro j; induction j using Fin.induction with
    | zero => exact pairEquiv_refl _
    | succ i ih => exact pairEquiv_trans ih (pairEquiv_of_pairIncomp (hc i))

/-! ### 3. `lem:s-is-big` (Part 1: Inequivalence Along Rows and Columns) -/

private lemma splice_chain {α : Type*} {R : α → α → Prop} {r : ℕ}
    (c : Fin (r + 1) → α) (hc : ∀ u : Fin r, R (c u.castSucc) (c u.succ))
    {i j : Fin (r + 1)} (hij : i < j) (heq : c i = c j) :
    ∃ r' : ℕ, r' < r ∧ ∃ c' : Fin (r' + 1) → α, c' 0 = c 0 ∧
      c' (Fin.last r') = c (Fin.last r) ∧ ∀ u : Fin r', R (c' u.castSucc) (c' u.succ) := by
  have hij' : i.1 < j.1 := hij; have hj_le : j.1 ≤ r := Nat.lt_succ_iff.mp j.isLt
  let c' : Fin (r - (j.1 - i.1) + 1) → α := fun u ↦
    if u.1 < i.1 then c ⟨u.1, by omega⟩ else c ⟨u.1 + (j.1 - i.1), by omega⟩
  refine ⟨r - (j.1 - i.1), by omega, c', ?_, ?_, fun u ↦ ?_⟩
  · by_cases h0 : 0 < i.1
    · simp [c', h0]
    · simp only [c', Fin.val_zero, h0, ↓reduceIte]
      have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      have hj_eq : (⟨0 + (j.1 - i.1), by omega⟩ : Fin (r + 1)) = j := Fin.ext (by simp; omega)
      rw [hj_eq, ← heq, hi0]
  · dsimp [c']; split_ifs with h
    · have : (Fin.last (r - (j.1 - i.1))).1 < i.1 := h; simp only [Fin.val_last] at this; omega
    · exact congrArg c (Fin.ext (by simp; omega))
  · have hu := u.isLt; dsimp [c']; split_ifs with h1 h2 h2
    · exact hc ⟨u.1, by omega⟩
    · rw [show (⟨u.1 + 1 + (j.1 - i.1), by omega⟩ : Fin (r + 1)) = j from
        Fin.ext (by simp; omega), ← heq]
      have hR : R (c ⟨u.1, by omega⟩) (c i) =
          R (c ⟨u.1, by omega⟩) (c (⟨u.1, by omega⟩ : Fin r).succ) :=
        congrArg (fun t ↦ R (c ⟨u.1, by omega⟩) (c t)) (Fin.ext (by simp; omega))
      exact hR.mpr (hc ⟨u.1, by omega⟩)
    · omega
    · rw [show (⟨u.1 + 1 + (j.1 - i.1), by omega⟩ : Fin (r + 1)) =
        (⟨u.1 + (j.1 - i.1), by omega⟩ : Fin r).succ from Fin.ext (by simp; omega)]
      exact hc ⟨u.1 + (j.1 - i.1), by omega⟩

private lemma sub_chain {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ} {r : ℕ}
    (c : Fin (r + 1) → Fin P.t × Fin P.t)
    (hc : ∀ i : Fin r, PairIncomp P m (c i.castSucc) (c i.succ)) {i j : Fin (r + 1)}
    (hij : i ≤ j) :
    let c' : Fin (j.1 - i.1 + 1) → Fin P.t × Fin P.t := fun u ↦ c ⟨i.1 + u.1, by omega⟩
    c' 0 = c i ∧ c' (Fin.last (j.1 - i.1)) = c j ∧
      ∀ u : Fin (j.1 - i.1), PairIncomp P m (c' u.castSucc) (c' u.succ) := by
  refine ⟨congrArg c (Fin.ext (by simp)), congrArg c (Fin.ext (by simp; omega)), fun u ↦ ?_⟩
  have hu := u.isLt; have hj := Nat.lt_succ_iff.mp j.isLt; dsimp only
  rw [show (⟨i.1 + u.succ.1, by omega⟩ : Fin (r + 1)) = (⟨i.1 + u.1, by omega⟩ : Fin r).succ
    from Fin.ext (by simp; omega)]
  exact hc ⟨i.1 + u.1, by omega⟩

private lemma telescope_sum_fin {r : ℕ} (f : Fin (r + 1) → ℤ) :
    ∑ i : Fin r, (f i.castSucc - f i.succ) = f 0 - f (Fin.last r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]; have hih := ih (fun i ↦ f i.castSucc)
    simp only [Fin.castSucc_succ] at hih; rw [hih]
    change f 0 - f (Fin.last r).castSucc + (f (Fin.last r).castSucc - f (Fin.last (r + 1))) = _
    ring

private lemma four_mul_sub_add_lt {k : ℕ} (hk : 2 ≤ k) (ℓ : ℕ) :
    4 * (k - 1) + 2 * (2 * 4 ^ (ℓ * k) - 1) < 4 ^ ((ℓ + 1) * k) := by
  have h4k : 4 * k + 4 ≤ 4 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih => have := Nat.one_le_pow k 4 (by omega); rw [pow_succ']; omega
  have h1 : 1 ≤ 4 ^ (ℓ * k) := Nat.one_le_pow (ℓ * k) 4 (by omega)
  have hpow : 4 ^ k * 4 ^ (ℓ * k) = 4 ^ ((ℓ + 1) * k) := by rw [← pow_add]; congr 1; ring
  have hmul1 : (4 * k + 4) * 4 ^ (ℓ * k) ≤ 4 ^ ((ℓ + 1) * k) := hpow ▸ Nat.mul_le_mul_right _ h4k
  have hmul2 : 4 * k ≤ 4 * k * 4 ^ (ℓ * k) := Nat.le_mul_of_pos_right _ h1
  have hmul3 : 4 * k + 4 * 4 ^ (ℓ * k) ≤ (4 * k + 4) * 4 ^ (ℓ * k) := by nlinarith
  omega

/-- Two distinct groups in the same row or column cannot become `PairEquiv`-equivalent
(`\label{lem:s-is-big}`, `main.tex:L292-295`). -/
theorem lem_s_is_big_ne {k : ℕ} (hk : 2 ≤ k) {P : ColorPartition k} {m : Fin k → ℕ}
    (hm : Antitone m) (hstable : P.IsGreedyStable m)
    (hwidth : ∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k))
    {x y z : Fin P.t} (hxy : x ≠ y) :
    ¬ PairEquiv P m (x, z) (y, z) ∧ ¬ PairEquiv P m (z, x) (z, y) := by
  have hmain : ∀ x₀ y₀ z₀ : Fin P.t, x₀ ≠ y₀ → ¬ PairEquiv P m (x₀, z₀) (y₀, z₀) := by
    intro x₀ y₀ z₀ hxy₀ heqv₀
    let Q : ℕ → Prop := fun r ↦ ∃ x' y' z' : Fin P.t, x' ≠ y' ∧
      ∃ c : Fin (r + 1) → Fin P.t × Fin P.t, c 0 = (x', z') ∧ c (Fin.last r) = (y', z') ∧
        ∀ i : Fin r, PairIncomp P m (c i.castSucc) (c i.succ)
    have hex : ∃ r, Q r :=
      let ⟨r, c, h0, hl, hc⟩ := (pairEquiv_iff_exists_chain (x₀, z₀) (y₀, z₀)).mp heqv₀
      ⟨r, x₀, y₀, z₀, hxy₀, c, h0, hl, hc⟩
    classical
    obtain ⟨r, ⟨x', y', z', hxy', c, hc0, hcl, hc⟩, hmin⟩ : ∃ r, Q r ∧ ∀ r' < r, ¬ Q r' :=
      ⟨Nat.find hex, Nat.find_spec hex, fun r' hr' ↦ Nat.find_min hex hr'⟩
    obtain ⟨x₁, y₁, z₁, hxy₁, c₁, hc₁0, hc₁l, hc₁⟩ : ∃ x₁ y₁ z₁ : Fin P.t, x₁ < y₁ ∧
        ∃ c₁ : Fin (r + 1) → Fin P.t × Fin P.t, c₁ 0 = (x₁, z₁) ∧ c₁ (Fin.last r) = (y₁, z₁) ∧
          ∀ i : Fin r, PairIncomp P m (c₁ i.castSucc) (c₁ i.succ) :=
      (lt_or_gt_of_ne hxy').elim (fun h ↦ ⟨x', y', z', h, c, hc0, hcl, hc⟩) fun h ↦
        let ⟨h0, hl, hs⟩ := rev_chain c hc
        ⟨y', x', z', h, fun i ↦ c i.rev, h0.trans hcl, hl.trans hc0, hs⟩
    have hr_pos : 0 < r := by
      by_contra hr0; obtain rfl : r = 0 := by omega
      exact hxy₁.ne (congrArg Prod.fst (hc₁0.symm.trans hc₁l))
    let a : Fin (r + 1) → Fin P.t := fun i ↦ (c₁ i).1
    let b : Fin (r + 1) → Fin P.t := fun i ↦ (c₁ i).2
    have ha_lt : ∀ {i j : Fin (r + 1)}, i < j → a i ≠ a j := fun {i j} hlt hij ↦ by
      have hij' : i.1 < j.1 := hlt; have := Nat.lt_succ_iff.mp j.isLt
      by_cases hfull : i.1 = 0 ∧ j.1 = r
      · rw [show i = 0 from Fin.ext hfull.1, show j = Fin.last r from Fin.ext hfull.2,
          show a 0 = x₁ from congrArg Prod.fst hc₁0,
          show a (Fin.last r) = y₁ from congrArg Prod.fst hc₁l] at hij
        exact hxy₁.ne hij
      · by_cases hbeq : b i = b j
        · obtain ⟨r', hr', c', hc'0, hc'l, hc'⟩ := splice_chain c₁ hc₁ hlt (Prod.ext hij hbeq)
          exact hmin r' hr' ⟨x₁, y₁, z₁, hxy₁.ne, c', hc'0.trans hc₁0, hc'l.trans hc₁l, hc'⟩
        · obtain ⟨h0, hl, hs⟩ := sub_chain c₁ hc₁ hlt.le
          exact hmin (j.1 - i.1) (by omega) ⟨b i, b j, a i, hbeq,
            fun u ↦ (c₁ ⟨i.1 + u.1, by omega⟩).swap, congrArg Prod.swap h0,
            (congrArg Prod.swap hl).trans (Prod.ext rfl hij.symm), fun u ↦ by
              simpa only [pairIncomp_iff, pairGt_swap_left, pairGt_swap_right] using hs u⟩
    have inj_lt : ∀ {n} {f : Fin n → Fin P.t}, (∀ {i j}, i < j → f i ≠ f j) →
        Function.Injective f := fun h i j hij ↦ by_contra fun hn ↦
      (lt_or_gt_of_ne hn).elim (h · hij) (h · hij.symm)
    have ha_inj : Function.Injective a := inj_lt ha_lt
    have hb_lt : ∀ {i j : Fin r}, i < j → b i.succ ≠ b j.succ := fun {i j} hlt hij ↦ by
      have := i.isLt; have := j.isLt; have : i.1 < j.1 := hlt
      obtain ⟨h0, hl, hs⟩ := sub_chain c₁ hc₁ (Fin.succ_le_succ_iff.mpr hlt.le)
      exact hmin (j.succ.1 - i.succ.1) (by change (j.1 + 1) - (i.1 + 1) < r; omega)
        ⟨a i.succ, a j.succ, b i.succ, fun h ↦ hlt.ne (Fin.succ_injective r (ha_inj h)),
        fun u ↦ c₁ ⟨i.succ.1 + u.1, by omega⟩, h0, hl.trans (Prod.ext rfl hij.symm), hs⟩
    have hb_inj : Function.Injective (fun i : Fin r ↦ b i.succ) := inj_lt hb_lt
    have hr_le_k : r ≤ k - 1 := by
      have := Fintype.card_le_of_injective a ha_inj; simp at this; have := P.htk; omega
    have h1 : ∑ i : Fin r, (((P.groupMin m (a i.castSucc) : ℤ) - P.groupMin m (a i.succ)) +
        ((P.groupMin m (b i.castSucc) : ℤ) - P.groupMin m (b i.succ))) ≤
        ∑ i : Fin r, ((4 : ℤ) + P.groupWidth m (a i.succ) + P.groupWidth m (b i.succ)) :=
      Finset.sum_le_sum fun i _ ↦ by
        have := groupMin_sub_le_of_pairIncomp hm (hc₁ i); dsimp [a, b]; omega
    rw [Finset.sum_add_distrib, telescope_sum_fin (fun i ↦ (P.groupMin m (a i) : ℤ)),
      telescope_sum_fin (fun i ↦ (P.groupMin m (b i) : ℤ)),
      show a 0 = x₁ from congrArg Prod.fst hc₁0,
      show a (Fin.last r) = y₁ from congrArg Prod.fst hc₁l,
      show b 0 = z₁ from congrArg Prod.snd hc₁0,
      show b (Fin.last r) = z₁ from congrArg Prod.snd hc₁l, sub_self, add_zero] at h1
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_comm (r : ℤ) 4, ← Nat.cast_sum] at h1
    have hsum_inj : ∀ f : Fin r → Fin P.t, Function.Injective f →
        ∑ i : Fin r, P.groupWidth m (f i) ≤ ∑ j : Fin P.t, P.groupWidth m j := fun f hf ↦ by
      rw [← Finset.sum_image fun x _ y _ h ↦ hf h]
      exact Finset.sum_le_sum_of_subset (subset_univ _)
    have := hsum_inj (fun i ↦ a i.succ) (ha_inj.comp (Fin.succ_injective r))
    have := hsum_inj (fun i ↦ b i.succ) hb_inj; have := sum_groupWidth_lt P m hwidth
    have := gap_gt_of_lt hstable hm hxy₁; have := P.groupMin_le_groupMax hm y₁
    have := four_mul_sub_add_lt hk (k - P.t); omega
  exact ⟨hmain x y z hxy, fun h ↦ hmain x y z hxy
    (pairEquiv_trans (pairEquiv_swap (x, z))
      (pairEquiv_trans h (pairEquiv_symm (pairEquiv_swap (y, z)))))⟩

/-! ### 4. Quotient Strict Linear Order and Bucket Partition -/

/-- Setoid induced by `PairEquiv P m` on `Fin P.t × Fin P.t`. -/
def pairEquivSetoid {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) :
    Setoid (Fin P.t × Fin P.t) where r := PairEquiv P m; iseqv := pairEquiv_equivalence P m

/-- Quotient equality reduces to `PairEquiv`. -/
@[simp] theorem pairEquivSetoid_mk_eq_iff {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (p q : Fin P.t × Fin P.t) :
    Quotient.mk (pairEquivSetoid P m) p = Quotient.mk (pairEquivSetoid P m) q ↔
      PairEquiv P m p q := Quotient.eq (r := pairEquivSetoid P m)

/-- Interval separation: if `p ≻ q` and `p ∼ p'`, then `q ⊁ p'`. -/
theorem pairGt_of_pairIncomp_pairGt {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    {p p' q : Fin P.t × Fin P.t} (hpq : PairGt P m p q) (hpp' : PairIncomp P m p p') :
    ¬ PairGt P m q p' := fun hqp' ↦ hpp'.1 (pairGt_trans hpq hqp')

private lemma pairGt_congr_left_iff {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    {p p' q : Fin P.t × Fin P.t} (hpp' : PairEquiv P m p p') (hneq : ¬ PairEquiv P m p q) :
    PairGt P m p q ↔ PairGt P m p' q := by
  have step : ∀ {u v : Fin P.t × Fin P.t}, PairIncomp P m u v → ¬ PairEquiv P m u q →
      PairGt P m u q → PairGt P m v q := fun {u v} huv hnq huq ↦ by
    have hin : ¬ PairIncomp P m v q := fun h ↦ hnq (pairEquiv_trans (.rel _ _ huv) (.rel _ _ h))
    have := pairGt_of_pairIncomp_pairGt huq huv; rw [pairIncomp_iff] at hin; tauto
  induction hpp' with
  | rel _ _ h => exact ⟨step h hneq, step (pairIncomp_symm h)
    fun h' ↦ hneq (pairEquiv_trans (.rel _ _ h) h')⟩
  | refl _ => exact Iff.rfl
  | symm _ _ h ih => exact (ih fun h' ↦ hneq (pairEquiv_trans (.symm _ _ h) h')).symm
  | trans _ _ _ h _ i1 i2 => exact (i1 hneq).trans (i2 fun h' ↦ hneq (pairEquiv_trans h h'))

private lemma pairGt_congr_right_iff {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    {p q q' : Fin P.t × Fin P.t} (hqq' : PairEquiv P m q q') (hneq : ¬ PairEquiv P m p q) :
    PairGt P m p q ↔ PairGt P m p q' := by
  have step : ∀ {u v : Fin P.t × Fin P.t}, PairIncomp P m u v → ¬ PairEquiv P m p u →
      PairGt P m p u → PairGt P m p v := fun {u v} huv hpn hpu ↦ by
    have hin : ¬ PairIncomp P m p v :=
      fun h ↦ hpn (pairEquiv_trans (.rel _ _ h) (pairEquiv_symm (.rel _ _ huv)))
    have : ¬ PairGt P m v p := fun h ↦ huv.2 (pairGt_trans h hpu)
    rw [pairIncomp_iff] at hin; tauto
  induction hqq' with
  | rel _ _ h => exact ⟨step h hneq, step (pairIncomp_symm h)
    fun h' ↦ hneq (pairEquiv_trans h' (pairEquiv_symm (.rel _ _ h)))⟩
  | refl _ => exact Iff.rfl
  | symm _ _ h ih =>
    exact (ih fun h' ↦ hneq (pairEquiv_trans h' (pairEquiv_symm (.symm _ _ h)))).symm
  | trans _ _ _ h _ i1 i2 =>
    exact (i1 hneq).trans (i2 fun h' ↦ hneq (pairEquiv_trans h' (pairEquiv_symm h)))

/-- For inequivalent pairs `p ≄ q`, `PairGt` is invariant under `PairEquiv`. -/
theorem pairGt_congr_of_not_pairEquiv {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    {p p' q q' : Fin P.t × Fin P.t} (hpp' : PairEquiv P m p p') (hqq' : PairEquiv P m q q')
    (hneq : ¬ PairEquiv P m p q) : PairGt P m p q ↔ PairGt P m p' q' :=
  (pairGt_congr_left_iff hpp' hneq).trans
    (pairGt_congr_right_iff hqq' fun h ↦ hneq (pairEquiv_trans hpp' h))

/-- Induced strict total order `x ≻ y` on `Quotient (pairEquivSetoid P m)`. -/
def quotPairGt {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ)
    (x y : Quotient (pairEquivSetoid P m)) : Prop :=
  x ≠ y ∧ ∀ a b : Fin P.t × Fin P.t,
    Quotient.mk (pairEquivSetoid P m) a = x →
    Quotient.mk (pairEquivSetoid P m) b = y → PairGt P m a b

/-- Definitional expansion of `quotPairGt`. -/
theorem quotPairGt_def {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ)
    (x y : Quotient (pairEquivSetoid P m)) :
    quotPairGt P m x y = (x ≠ y ∧ ∀ a b : Fin P.t × Fin P.t,
      Quotient.mk (pairEquivSetoid P m) a = x →
      Quotient.mk (pairEquivSetoid P m) b = y → PairGt P m a b) := by rfl

/-- Characterization of `quotPairGt` on quotient representatives. -/
theorem quotPairGt_mk_iff {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (p q : Fin P.t × Fin P.t) :
    quotPairGt P m (Quotient.mk (pairEquivSetoid P m) p)
      (Quotient.mk (pairEquivSetoid P m) q) ↔ PairGt P m p q ∧ ¬ PairEquiv P m p q := by
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨h p q rfl rfl, by simpa using hne⟩,
    fun ⟨hpq, hne⟩ ↦ ⟨by simpa using hne, fun a b ha hb ↦ ?_⟩⟩
  rw [pairEquivSetoid_mk_eq_iff] at ha hb
  exact (pairGt_congr_of_not_pairEquiv (pairEquiv_symm ha) (pairEquiv_symm hb) hne).mp hpq

/-- `quotPairGt` is irreflexive. -/
theorem quotPairGt_irrefl {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (x : Quotient (pairEquivSetoid P m)) : ¬ quotPairGt P m x x := fun h ↦ h.1 rfl

/-- `quotPairGt` is asymmetric. -/
theorem quotPairGt_asymm {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    {x y : Quotient (pairEquivSetoid P m)} (hxy : quotPairGt P m x y) : ¬ quotPairGt P m y x :=
  Quotient.inductionOn₂ x y (fun p q h1 h2 ↦
    pairGt_asymm ((quotPairGt_mk_iff p q).mp h1).1 ((quotPairGt_mk_iff q p).mp h2).1) hxy

/-- `quotPairGt` is transitive. -/
theorem quotPairGt_trans {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    {x y z : Quotient (pairEquivSetoid P m)}
    (hxy : quotPairGt P m x y) (hyz : quotPairGt P m y z) : quotPairGt P m x z := by
  rcases Quotient.exists_rep x with ⟨p, rfl⟩; rcases Quotient.exists_rep y with ⟨q, rfl⟩
  rcases Quotient.exists_rep z with ⟨r, rfl⟩; rw [quotPairGt_mk_iff] at hxy hyz ⊢
  exact ⟨pairGt_trans hxy.1 hyz.1, fun hpr ↦ pairGt_asymm hyz.1
    ((pairGt_congr_of_not_pairEquiv hpr (pairEquiv_refl q) hxy.2).mp hxy.1)⟩

/-- `quotPairGt` satisfies trichotomy. -/
theorem quotPairGt_trichotomous {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (x y : Quotient (pairEquivSetoid P m)) :
    quotPairGt P m x y ∨ x = y ∨ quotPairGt P m y x :=
  Quotient.inductionOn₂ x y fun p q ↦ by
    by_cases hpq : PairEquiv P m p q
    · exact Or.inr (Or.inl (Quotient.sound hpq))
    · have hin : PairGt P m p q ∨ PairGt P m q p := by
        by_contra h; exact hpq (.rel _ _ ⟨fun h1 ↦ h (.inl h1), fun h2 ↦ h (.inr h2)⟩)
      exact hin.elim (fun hgt ↦ .inl ((quotPairGt_mk_iff p q).mpr ⟨hgt, hpq⟩))
        fun hgt ↦ .inr (.inr ((quotPairGt_mk_iff q p).mpr ⟨hgt, (hpq <| pairEquiv_symm ·)⟩))

private def quotLe {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ)
    (x y : Quotient (pairEquivSetoid P m)) : Prop := quotPairGt P m x y ∨ x = y

private lemma quotLe_insts {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) :
    IsTrans (Quotient (pairEquivSetoid P m)) (quotLe P m) ∧
      Std.Antisymm (quotLe P m) ∧ Std.Total (quotLe P m) :=
  ⟨⟨fun _ _ _ h1 h2 ↦ h1.elim (fun a ↦ h2.elim (.inl <| quotPairGt_trans a ·) (· ▸ .inl a))
      (· ▸ h2)⟩,
   ⟨fun _ _ h1 h2 ↦ h1.elim (fun a ↦ h2.elim (absurd · <| quotPairGt_asymm a) (·.symm)) id⟩,
   ⟨fun x y ↦ by rcases quotPairGt_trichotomous x y with h | rfl | h <;> tauto⟩⟩

private noncomputable def sortedBucketsList {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) :
    List (Quotient (pairEquivSetoid P m)) := by
  classical
  have ⟨h1, h2, h3⟩ := quotLe_insts P m
  exact @Finset.sort _ univ (quotLe P m) (Classical.decRel _) h1 h2 h3

private lemma sortedBucketsList_spec {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) :
    (sortedBucketsList P m).Nodup ∧
      (∀ x, x ∈ sortedBucketsList P m) ∧ (sortedBucketsList P m).Pairwise (quotLe P m) := by
  classical
  have ⟨h1, h2, h3⟩ := quotLe_insts P m
  exact ⟨@Finset.sort_nodup _ _ _ (Classical.decRel _) h1 h2 h3,
    fun x ↦ (@Finset.mem_sort _ _ _ (Classical.decRel _) h1 h2 h3 x).mpr (mem_univ x),
    @Finset.pairwise_sort _ _ _ (Classical.decRel _) h1 h2 h3⟩

/-- Number `s` of equivalence classes (buckets `B_0, ..., B_{s-1}`) of `PairEquiv P m`. -/
noncomputable def bucketCount {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) : ℕ :=
  (sortedBucketsList P m).length

/-- There is at least one bucket (`0 < bucketCount P m`). -/
theorem bucketCount_pos {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) : 0 < bucketCount P m :=
  List.length_pos_of_mem ((sortedBucketsList_spec P m).2.1
    (Quotient.mk (pairEquivSetoid P m) (⟨0, P.ht⟩, ⟨0, P.ht⟩)))

/-- Index `q : Fin (bucketCount P m)` of the bucket containing pair `p : Fin P.t × Fin P.t`. -/
noncomputable def bucketOf {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ)
    (p : Fin P.t × Fin P.t) : Fin (bucketCount P m) := by
  classical
  exact ⟨(sortedBucketsList P m).idxOf (Quotient.mk (pairEquivSetoid P m) p),
    List.idxOf_lt_length_of_mem ((sortedBucketsList_spec P m).2.1 _)⟩

/-- The `q`-th bucket `B_q : Finset (Fin P.t × Fin P.t)` in the linear ordering. -/
noncomputable def bucket {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ)
    (q : Fin (bucketCount P m)) : Finset (Fin P.t × Fin P.t) :=
  univ.filter fun p ↦ bucketOf P m p = q

/-- Definitional characterization of membership in `bucket P m q`. -/
@[simp] theorem mem_bucket_iff {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (p : Fin P.t × Fin P.t) (q : Fin (bucketCount P m)) :
    p ∈ bucket P m q ↔ bucketOf P m p = q := by simp [bucket]

private lemma sortedBucketsList_getElem_bucketOf {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ)
    (p : Fin P.t × Fin P.t) :
    (sortedBucketsList P m)[(bucketOf P m p).1]'(bucketOf P m p).isLt =
      Quotient.mk (pairEquivSetoid P m) p := by
  classical dsimp [bucketOf]; exact List.getElem_idxOf _

/-- Two pairs lie in the same bucket iff they are `PairEquiv`-equivalent. -/
theorem bucketOf_eq_iff {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    (p q : Fin P.t × Fin P.t) : bucketOf P m p = bucketOf P m q ↔ PairEquiv P m p q := by
  rw [← pairEquivSetoid_mk_eq_iff]; constructor
  · intro h; rw [← sortedBucketsList_getElem_bucketOf P m p,
      ← sortedBucketsList_getElem_bucketOf P m q]; congr 1; exact congrArg Fin.val h
  · intro h; classical exact Fin.ext (by
      change (sortedBucketsList P m).idxOf _ = (sortedBucketsList P m).idxOf _; rw [h])

/-- Strictly earlier buckets dominate strictly later buckets under `PairGt`. -/
theorem pairGt_of_bucketOf_lt {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    {p q : Fin P.t × Fin P.t} (hlt : bucketOf P m p < bucketOf P m q) : PairGt P m p q := by
  have hle := List.pairwise_iff_getElem.mp (sortedBucketsList_spec P m).2.2
    (bucketOf P m p).1 (bucketOf P m q).1 (bucketOf P m p).isLt (bucketOf P m q).isLt hlt
  rw [sortedBucketsList_getElem_bucketOf, sortedBucketsList_getElem_bucketOf] at hle
  rcases hle with h | heq
  · exact ((quotPairGt_mk_iff p q).mp h).1
  · rw [pairEquivSetoid_mk_eq_iff, ← bucketOf_eq_iff] at heq; exact absurd heq hlt.ne

/-- Inequivalent pairs ordered by `PairGt` receive strictly ordered bucket indices. -/
theorem bucketOf_lt_of_pairGt {k : ℕ} {P : ColorPartition k} {m : Fin k → ℕ}
    {p q : Fin P.t × Fin P.t} (hpq : PairGt P m p q) (hne : ¬ PairEquiv P m p q) :
    bucketOf P m p < bucketOf P m q :=
  (lt_trichotomy (bucketOf P m p) (bucketOf P m q)).elim id fun h ↦ h.elim
    (fun heq ↦ absurd ((bucketOf_eq_iff p q).mp heq) hne)
    (fun hgt ↦ absurd (pairGt_of_bucketOf_lt hgt) (pairGt_asymm hpq))

/-- `bucketOf P m` is surjective onto `Fin (bucketCount P m)`. -/
theorem bucketOf_surjective {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ) :
    Function.Surjective (bucketOf P m) := fun q ↦ by
  obtain ⟨p, hp⟩ := Quotient.exists_rep ((sortedBucketsList P m)[q.1]'q.isLt)
  refine ⟨p, ?_⟩; classical exact Fin.ext (by
    change (sortedBucketsList P m).idxOf (Quotient.mk (pairEquivSetoid P m) p) = q.1
    rw [hp]; exact (sortedBucketsList_spec P m).1.idxOf_getElem q.1 q.isLt)

/-- Every bucket `bucket P m q` is nonempty. -/
theorem bucket_nonempty {k : ℕ} (P : ColorPartition k) (m : Fin k → ℕ)
    (q : Fin (bucketCount P m)) : (bucket P m q).Nonempty := by
  obtain ⟨p, hp⟩ := bucketOf_surjective P m q; exact ⟨p, (mem_bucket_iff p q).mpr hp⟩

/-- There are at least `2 * P.t - 1` buckets (`\label{lem:s-is-big}`, `main.tex:L292-295`). -/
theorem lem_s_is_big_card {k : ℕ} (hk : 2 ≤ k) {P : ColorPartition k} {m : Fin k → ℕ}
    (hm : Antitone m) (hstable : P.IsGreedyStable m)
    (hwidth : ∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k)) :
    2 * P.t - 1 ≤ bucketCount P m := by
  have hlt : ∀ {a b c d : Fin P.t}, a ≤ c → b ≤ d → (a, b) ≠ (c, d) → (a = c ∨ b = d) →
      bucketOf P m (a, b) < bucketOf P m (c, d) := fun h1 h2 hne hs ↦
    bucketOf_lt_of_pairGt (pairGt_of_le_le_ne hk hm hstable hwidth h1 h2 hne) <| by
      rcases hs with rfl | rfl
      · exact (lem_s_is_big_ne hk hm hstable hwidth fun he ↦ hne (Prod.ext rfl he)).2
      · exact (lem_s_is_big_ne hk hm hstable hwidth fun he ↦ hne (Prod.ext he rfl)).1
  let seq : Fin (2 * P.t - 1) → Fin P.t × Fin P.t := fun j ↦
    if h : j.1 < P.t then (⟨0, P.ht⟩, ⟨j.1, h⟩)
    else (⟨j.1 - (P.t - 1), by omega⟩, ⟨P.t - 1, by omega⟩)
  have hn : 2 * P.t - 1 = (2 * P.t - 2) + 1 := by have := P.ht; omega
  have hmono : StrictMono fun j : Fin ((2 * P.t - 2) + 1) ↦
      bucketOf P m (seq (j.cast hn.symm)) := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
    have hj := j.isLt; dsimp only [seq]; simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_succ]
    split_ifs with h0 h1 h1
    · exact hlt le_rfl (by change j.1 ≤ j.1 + 1; omega) (by simp) (.inl rfl)
    · have heq : j.1 = P.t - 1 := by omega
      exact hlt (Fin.le_def.mpr (Nat.zero_le _)) (Fin.le_def.mpr (by simp [heq]))
        (by simp [Fin.ext_iff, heq]) (.inr (Fin.ext heq))
    · omega
    · exact hlt (Fin.le_def.mpr (by simp; omega)) le_rfl (by simp [Fin.ext_iff]; omega) (.inr rfl)
  simpa [hn] using Fintype.card_le_of_injective _ hmono.injective

/-- Under antitone `m`, greedy stability, and the greedy width bound (`2 ≤ k`), the minimum-index
pair `(0, 0)` lies in the first bucket `0`. -/
theorem bucketOf_zero_zero {k : ℕ} (hk : 2 ≤ k) {P : ColorPartition k} {m : Fin k → ℕ}
    (hm : Antitone m) (hstable : P.IsGreedyStable m)
    (hwidth : ∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k)) :
    bucketOf P m (⟨0, P.ht⟩, ⟨0, P.ht⟩) = ⟨0, bucketCount_pos P m⟩ := by
  by_contra hne
  have hle : ⟨0, bucketCount_pos P m⟩ ≤ bucketOf P m (⟨0, P.ht⟩, ⟨0, P.ht⟩) :=
    Fin.le_def.mpr (Nat.zero_le _)
  have hlt : ⟨0, bucketCount_pos P m⟩ < bucketOf P m (⟨0, P.ht⟩, ⟨0, P.ht⟩) :=
    lt_of_le_of_ne hle (Ne.symm hne)
  obtain ⟨p, hp⟩ := bucketOf_surjective P m ⟨0, bucketCount_pos P m⟩
  have hne_p : (⟨0, P.ht⟩, ⟨0, P.ht⟩) ≠ p := fun heq ↦
    ne_of_lt hlt (by rw [← hp, ← heq])
  have h1 : PairGt P m p (⟨0, P.ht⟩, ⟨0, P.ht⟩) := pairGt_of_bucketOf_lt (hp.symm ▸ hlt)
  have h2 : PairGt P m (⟨0, P.ht⟩, ⟨0, P.ht⟩) p :=
    pairGt_of_le_le_ne hk hm hstable hwidth (Fin.le_def.mpr (Nat.zero_le _))
      (Fin.le_def.mpr (Nat.zero_le _)) hne_p
  exact pairGt_asymm h2 h1

/-- Under antitone `m`, greedy stability, and the greedy width bound (`2 ≤ k`), the maximum-index
pair `(P.t - 1, P.t - 1)` lies in the final bucket `bucketCount P m - 1`. -/
theorem bucketOf_last_last {k : ℕ} (hk : 2 ≤ k) {P : ColorPartition k} {m : Fin k → ℕ}
    (hm : Antitone m) (hstable : P.IsGreedyStable m)
    (hwidth : ∑ i : Fin P.t, P.groupWidth m i ≤ ∑ j ∈ Finset.Icc 1 (k - P.t), 4 ^ (j * k)) :
    bucketOf P m (⟨P.t - 1, Nat.sub_lt P.ht one_pos⟩, ⟨P.t - 1, Nat.sub_lt P.ht one_pos⟩) =
      ⟨bucketCount P m - 1, Nat.sub_lt (bucketCount_pos P m) one_pos⟩ := by
  let lastP : Fin P.t := ⟨P.t - 1, Nat.sub_lt P.ht one_pos⟩
  let lastB : Fin (bucketCount P m) :=
    ⟨bucketCount P m - 1, Nat.sub_lt (bucketCount_pos P m) one_pos⟩
  change bucketOf P m (lastP, lastP) = lastB
  by_contra hne
  have hle : bucketOf P m (lastP, lastP) ≤ lastB :=
    Fin.le_def.mpr (Nat.le_pred_of_lt (bucketOf P m (lastP, lastP)).isLt)
  have hlt : bucketOf P m (lastP, lastP) < lastB := lt_of_le_of_ne hle hne
  obtain ⟨p, hp⟩ := bucketOf_surjective P m lastB
  have hne_p : p ≠ (lastP, lastP) := fun heq ↦
    ne_of_lt hlt (by rw [← hp, heq])
  have h1 : PairGt P m (lastP, lastP) p := pairGt_of_bucketOf_lt (hp.symm ▸ hlt)
  have hp1 : p.1 ≤ lastP := Fin.le_def.mpr (Nat.le_pred_of_lt p.1.isLt)
  have hp2 : p.2 ≤ lastP := Fin.le_def.mpr (Nat.le_pred_of_lt p.2.isLt)
  have h2 : PairGt P m p (lastP, lastP) :=
    pairGt_of_le_le_ne hk hm hstable hwidth hp1 hp2 hne_p
  exact pairGt_asymm h2 h1

/-! ### 5. No Down Arrows (`obs:no-down-arrows`) -/

/-- Under `HasNoContradictingSwap c M`, no 2-edge swap moves from a pair of colour sets to a
strictly later bucket (`\label{obs:no-down-arrows}`, `main.tex:L318-321`). -/
theorem obs_no_down_arrows {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]
    {k : ℕ} (c : TopEdgeLabeling V K) {M : (⊤ : SimpleGraph V).Subgraph} [DecidableRel M.Adj]
    (hno : HasNoContradictingSwap c M) (eK : Fin k ≃ K) (P : ColorPartition k)
    {u v x y : V} (huv : M.Adj u v) (hxy : M.Adj x y) (hne : s(u, v) ≠ s(x, y))
    (hux : u ≠ x) (hvy : v ≠ y) :
    ¬ (bucketOf P (fun j ↦ c.subgraphEdgeCount M (eK j))
          (P.groupOf (eK.symm (c.get u v (M.adj_sub huv))),
           P.groupOf (eK.symm (c.get x y (M.adj_sub hxy)))) <
        bucketOf P (fun j ↦ c.subgraphEdgeCount M (eK j))
          (P.groupOf (eK.symm (c.get u x hux)),
           P.groupOf (eK.symm (c.get v y hvy)))) := by
  intro hlt
  have h1 := (pairGt_of_bucketOf_lt hlt)
    _ (P.groupOf_mem _) _ (P.groupOf_mem _) _ (P.groupOf_mem _) _ (P.groupOf_mem _)
  dsimp only at h1; simp only [Equiv.apply_symm_apply] at h1
  have := (hasNoContradictingSwap_iff c M).mp hno huv hxy hne hux hvy; omega

end Papers.arxiv_2410_07993
