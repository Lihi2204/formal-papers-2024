module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manosij Ghosh Dastidar and Michael Wallner,
"Asymptotics of relaxed k-ary trees", arXiv:2404.08415 (v1), https://arxiv.org/abs/2404.08415.
Original paper copyright (c) 2024 Manosij Ghosh Dastidar and Michael Wallner, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2404_08415.DecoratedPaths

import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $C_k$-Decorated Paths and Compacted $k$-ary Trees

Combinatorial $C_k$-decorated lattice paths and the exact bivariate recurrence for compacted
$k$-ary trees, proved in Lean with standard axioms.

## Main declarations
* $C_k$-condition and stack distinctness: `IsCkDecorated`,
  `nodup_emitted_iff_ckCondition`.
* $C_k$-decorated paths: `CompactedDecoratedPath`,
  `CompactedDecoratedPathAt`, `compactedSubtypeEquiv`,
  `compactedNodupEquiv`, `instFintypeCompactedDecoratedPathAt`.
* Compacted bivariate recurrence and enumeration: `compactedPathCount`,
  `compactedPathCount_zero_right`, `compactedPathCount_eq_zero`,
  `compactedPathCount_eq`, `card_compactedDecoratedPathAt`,
  `compactedPathCount_table_k2`, `compactedPathCount_table_k3`,
  `compactedPathCount_table_k4`, `compactedPathCount_table_k5`.

## Source correspondence
* Section 2, $C_k$-decorated paths, Proposition 10, and Table 2 (`\label{prop:compacted}`,
  `main.tex:414–460`): bivariate recurrence and initial values for
  compacted $k$-ary trees.
-/

public section

namespace Papers.arxiv_2404_08415

/-- `C_k`-condition on a list of path steps: whenever an `.up` step is immediately preceded by
`k` horizontal steps `hs.map PathStep.horiz` (`H^k V`), `hs` does not match any preceding
emitted child tuple. -/
def IsCkDecorated (k : ℕ) (s : List PathStep) : Prop :=
  ∀ (p₁ p₂ : List PathStep) (hs : List ℕ),
    s = p₁ ++ hs.map PathStep.horiz ++ [.up] ++ p₂ → hs.length = k →
    hs ∉ (evalPathStack k p₁).2

@[simp, grind =]
theorem isCkDecorated_iff (k : ℕ) (s : List PathStep) :
    IsCkDecorated k s ↔
      ∀ (p₁ p₂ : List PathStep) (hs : List ℕ),
        s = p₁ ++ hs.map PathStep.horiz ++ [.up] ++ p₂ → hs.length = k →
        hs ∉ (evalPathStack k p₁).2 := by rfl

/-- Step-wise `Nodup` equivalence: for `2 ≤ k` and any valid horizontally `k`-decorated step
list `s`, `IsCkDecorated k s` holds iff `(evalPathStack k s).2.Nodup`. -/
theorem nodup_emitted_iff_ckCondition {k : ℕ} (hk : 2 ≤ k) {s : List PathStep}
    (hs : IsHorizDecoratedFrom k 0 0 s) :
    (evalPathStack k s).2.Nodup ↔ IsCkDecorated k s := by
  induction s using List.reverseRecOn with
  | nil => simp [evalPathStack_def, IsCkDecorated]
  | append_singleton s step ih =>
    have hs_pref : IsHorizDecoratedFrom k 0 0 s := by
      rw [isHorizDecoratedFrom_append] at hs; exact hs.1
    have ih' := ih hs_pref
    cases step with
    | horiz c =>
      have hemit : (evalPathStack k (s ++ [.horiz c])).2 = (evalPathStack k s).2 := by
        simpa using evalPathStack_append_map_horiz_snd s [c]
      rw [hemit, ih']
      constructor
      · intro hck p₁ p₂ hs_l hsplit hlen
        cases hp2 : p₂ using List.reverseRecOn with
        | nil => exfalso; have hrev := congrArg List.reverse hsplit; simp [hp2] at hrev
        | append_singleton p₂' last =>
          have hrev := congrArg List.reverse hsplit; rw [hp2] at hrev
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
          have hs_eq := congrArg List.reverse ((List.cons.injEq _ _ _ _).mp hrev).2
          simp only [List.reverse_reverse] at hs_eq
          exact hck p₁ p₂' hs_l (by simpa [List.append_assoc] using hs_eq) hlen
      · intro hck p₁ p₂ hs_l hsplit hlen
        exact hck p₁ (p₂ ++ [.horiz c]) hs_l
          (by rw [hsplit, List.append_assoc, List.append_assoc, List.append_assoc]) hlen
    | up =>
      have hdiag : (k - 1) * (pathEndY s + 1) ≤ pathEndX s := by
        rw [isHorizDecoratedFrom_append] at hs; simpa using hs.2.1
      have hlen_stk := (evalPathStack_stack_length hk ⟨s, hs_pref⟩).1
      have hk_le : k ≤ (evalPathStack k s).1.length := by
        have hmul : (k - 1) * (pathEndY s + 1) = (k - 1) * pathEndY s + (k - 1) := by ring
        simp only [HorizDecoratedPath.endX_def, HorizDecoratedPath.endY_def] at hlen_stk; omega
      have hemit : (evalPathStack k (s ++ [.up])).2 =
          (evalPathStack k s).2 ++ [((evalPathStack k s).1.take k).reverse] := by
        simp [evalPathStack_def]
      rw [hemit, List.nodup_append]
      simp only [List.nodup_singleton, List.mem_singleton, ne_eq, forall_eq, true_and, ih']
      constructor
      · rintro ⟨hck, hnotmem⟩ p₁ p₂ hs_l hsplit hlen
        cases hp2 : p₂ using List.reverseRecOn with
        | nil =>
          simp only [hp2, List.append_nil] at hsplit
          have hrev := congrArg List.reverse hsplit
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
          have htail : s = p₁ ++ hs_l.map PathStep.horiz := by
            simpa using congrArg List.reverse ((List.cons.injEq _ _ _ _).mp hrev).2
          rw [htail, evalPathStack_append_map_horiz_snd,
            evalPathStack_append_map_horiz_take p₁ hs_l hlen] at hnotmem
          exact fun hmem ↦ hnotmem _ hmem rfl
        | append_singleton p₂' last =>
          have hrev := congrArg List.reverse hsplit; rw [hp2] at hrev
          simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at hrev
          have hs_eq := congrArg List.reverse ((List.cons.injEq _ _ _ _).mp hrev).2
          simp only [List.reverse_reverse] at hs_eq
          exact hck p₁ p₂' hs_l (by simpa [List.append_assoc] using hs_eq) hlen
      · intro hck
        refine ⟨fun p₁ p₂ hs_l hsplit hlen ↦
          hck p₁ (p₂ ++ [.up]) hs_l
            (by rw [hsplit, List.append_assoc, List.append_assoc, List.append_assoc]) hlen, ?_⟩
        intro x hx hxeq; subst hxeq
        have hpop := (pop_mem_emitted_iff_endsWith_horiz hk hs_pref hk_le).mp hx
        rcases hpop.2 with ⟨s₀, hs₀⟩
        have hlen_tup : (((evalPathStack k s).1.take k).reverse).length = k := by
          rw [List.length_reverse, List.length_take, Nat.min_eq_left hk_le]
        have hemit_s₀ : (evalPathStack k s).2 = (evalPathStack k s₀).2 := by
          conv_lhs => rw [hs₀]; exact evalPathStack_append_map_horiz_snd s₀ _
        rw [hemit_s₀] at hx
        exact hck s₀ [] (((evalPathStack k s).1.take k).reverse)
          (by rw [← hs₀, List.append_nil]) hlen_tup hx

/-- `C_k`-decorated paths (`CompactedDecoratedPath k`): horizontally `k`-decorated paths
satisfying `IsCkDecorated k steps` (equivalently, for `2 ≤ k`, having pairwise distinct emitted
child tuples). -/
@[ext]
structure CompactedDecoratedPath (k : ℕ) extends HorizDecoratedPath k where
  /-- Distinctness condition on consecutive $H^k U$ blocks. -/
  ckCondition : IsCkDecorated k toHorizDecoratedPath.steps

/-- Decidable equality for $C_k$-decorated paths via their underlying step list. -/
@[instance_reducible]
def instDecidableEqCompactedDecoratedPath (k : ℕ) : DecidableEq (CompactedDecoratedPath k) :=
  fun p q ↦ decidable_of_iff (p.steps = q.steps)
    ⟨fun h ↦ CompactedDecoratedPath.ext h, fun h ↦ congrArg (fun x ↦ x.steps) h⟩

attribute [scoped instance] instDecidableEqCompactedDecoratedPath

/-- $C_k$-decorated paths ending at `(n, m)`. -/
structure CompactedDecoratedPathAt (k n m : ℕ) extends CompactedDecoratedPath k where
  /-- Horizontal endpoint equals `n`. -/
  endX_eq : toHorizDecoratedPath.endX = n
  /-- Vertical endpoint equals `m`. -/
  endY_eq : toHorizDecoratedPath.endY = m

@[ext]
theorem CompactedDecoratedPathAt.ext {k n m : ℕ} {p q : CompactedDecoratedPathAt k n m}
    (h : p.steps = q.steps) : p = q := by
  cases p; cases q; have hpq := CompactedDecoratedPath.ext h; subst hpq; rfl

/-- Decidable equality for $C_k$-decorated paths ending at `(n, m)`. -/
@[instance_reducible]
def instDecidableEqCompactedDecoratedPathAt (k n m : ℕ) :
    DecidableEq (CompactedDecoratedPathAt k n m) :=
  fun p q ↦ decidable_of_iff (p.steps = q.steps)
    ⟨CompactedDecoratedPathAt.ext, fun h ↦ congrArg (fun x ↦ x.steps) h⟩

attribute [scoped instance] instDecidableEqCompactedDecoratedPathAt

/-- Embedding of `CompactedDecoratedPathAt k n m` into `HorizDecoratedPathAt k n m`. -/
def compactedSubtypeEquiv (k n m : ℕ) :
    CompactedDecoratedPathAt k n m ≃
      { p : HorizDecoratedPathAt k n m // IsCkDecorated k p.steps } where
  toFun p := ⟨⟨p.toHorizDecoratedPath, p.endX_eq, p.endY_eq⟩, p.ckCondition⟩
  invFun p := ⟨⟨p.1.toHorizDecoratedPath, p.2⟩, p.1.endX_eq, p.1.endY_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For `2 ≤ k`, `CompactedDecoratedPathAt k n m` is equivalent to the decidable subtype of
`HorizDecoratedPathAt k n m` with `(evalPathStack k p.steps).2.Nodup`. -/
def compactedNodupEquiv {k : ℕ} (hk : 2 ≤ k) (n m : ℕ) :
    CompactedDecoratedPathAt k n m ≃
      { p : HorizDecoratedPathAt k n m // (evalPathStack k p.steps).2.Nodup } where
  toFun p := ⟨⟨p.toHorizDecoratedPath, p.endX_eq, p.endY_eq⟩,
    (nodup_emitted_iff_ckCondition hk p.decorated).mpr p.ckCondition⟩
  invFun p := ⟨⟨p.1.toHorizDecoratedPath,
    (nodup_emitted_iff_ckCondition hk p.1.decorated).mp p.2⟩, p.1.endX_eq, p.1.endY_eq⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite enumeration instance for $C_k$-decorated paths ending at `(n, m)`. -/
@[instance_reducible]
noncomputable def instFintypeCompactedDecoratedPathAt (k n m : ℕ) :
    Fintype (CompactedDecoratedPathAt k n m) := by
  classical
  exact Fintype.ofEquiv { p : HorizDecoratedPathAt k n m // IsCkDecorated k p.steps }
    (compactedSubtypeEquiv k n m).symm

attribute [scoped instance] instFintypeCompactedDecoratedPathAt

private lemma eq_drop_of_append_eq_append_map_horiz {s p₁ p₂ : List PathStep}
    {hs_tail : List ℕ} (h : s ++ hs_tail.map PathStep.horiz = p₁ ++ [.up] ++ p₂) :
    ∃ p₂' : List PathStep, s = p₁ ++ [.up] ++ p₂' := by
  induction hs_tail using List.reverseRecOn generalizing p₂ with
  | nil => exact ⟨p₂, by simpa using h⟩
  | append_singleton hs_tail c ih =>
    have hsplit : (s ++ hs_tail.map PathStep.horiz) ++ [.horiz c] = p₁ ++ [.up] ++ p₂ := by
      simpa [List.append_assoc] using h
    cases p₂ using List.reverseRecOn with
    | nil =>
      exfalso; have hrev := congrArg List.reverse hsplit
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.append_nil] at hrev
      exact PathStep.noConfusion ((List.cons.injEq _ _ _ _).mp hrev).1
    | append_singleton p₂' last =>
      have h' := congrArg List.dropLast hsplit
      rw [List.dropLast_concat, ← List.append_assoc, List.dropLast_concat] at h'
      exact ih h'

private lemma isCkDecorated_append_horiz {k : ℕ} {s : List PathStep} (hs : IsCkDecorated k s)
    (hs_horiz : List ℕ) : IsCkDecorated k (s ++ hs_horiz.map PathStep.horiz) := by
  intro p₁ p₂ hs_l hsplit hlen
  have h1 : s ++ hs_horiz.map PathStep.horiz = (p₁ ++ hs_l.map PathStep.horiz) ++ [.up] ++ p₂ := by
    simpa [List.append_assoc] using hsplit
  obtain ⟨p₂', hp₂'⟩ := eq_drop_of_append_eq_append_map_horiz h1
  exact hs p₁ p₂' hs_l (by simpa [List.append_assoc] using hp₂') hlen

private lemma isCkDecorated_append_up_iff {k : ℕ} (hk : 2 ≤ k) {s : List PathStep}
    (hs_dec : IsHorizDecoratedFrom k 0 0 s)
    (hdiag : (k - 1) * (pathEndY s + 1) ≤ pathEndX s) :
    IsCkDecorated k (s ++ [.up]) ↔
      IsCkDecorated k s ∧ ((evalPathStack k s).1.take k).reverse ∉ (evalPathStack k s).2 := by
  have hs_dec' : IsHorizDecoratedFrom k 0 0 (s ++ [.up]) := by
    rw [isHorizDecoratedFrom_append]; exact ⟨hs_dec, by simpa using hdiag⟩
  rw [← nodup_emitted_iff_ckCondition hk hs_dec', ← nodup_emitted_iff_ckCondition hk hs_dec]
  have hemit : (evalPathStack k (s ++ [.up])).2 =
      (evalPathStack k s).2 ++ [((evalPathStack k s).1.take k).reverse] := by
    simp [evalPathStack_def]
  rw [hemit, List.nodup_append]
  simp only [List.nodup_singleton, List.mem_singleton, ne_eq, forall_eq, true_and]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 _ h rfl⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx heq ↦ h2 (heq ▸ hx)⟩⟩

/-- Bivariate count `c_{n, m}` of $C_k$-decorated paths ending at `(n, m)`. -/
def compactedPathCount (k : ℕ) : ℕ → ℕ → ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, m + 1 =>
    if n + 1 < (k - 1) * (m + 1) then 0
    else
      compactedPathCount k (n + 1) m +
        ((m : ℤ) + 2) * compactedPathCount k n (m + 1) -
        (m : ℤ) * (if k ≤ n + 1 then compactedPathCount k (n + 1 - k) m else 0)
termination_by n m => n + m

@[simp, grind =]
theorem compactedPathCount_zero_right (k n : ℕ) : compactedPathCount k n 0 = 1 := by
  rw [compactedPathCount]

/-- Vanishing `c_{n, m} = 0` strictly above the diagonal `y = x / (k - 1)`. -/
theorem compactedPathCount_eq_zero {k n m : ℕ} (h : n < (k - 1) * m) :
    compactedPathCount k n m = 0 := by
  cases m with
  | zero => simp at h
  | succ m =>
    cases n with
    | zero => rw [compactedPathCount]
    | succ n => rw [compactedPathCount, ite_eq_left h]

/-- Bivariate step recurrence for $C_k$-decorated paths on or below the diagonal
`(k - 1) * m ≤ n` (`2 ≤ k`, `1 ≤ m`). -/
theorem compactedPathCount_eq {k n m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hdiag : (k - 1) * m ≤ n) :
    compactedPathCount k n m =
      compactedPathCount k n (m - 1) +
        ((m : ℤ) + 1) * compactedPathCount k (n - 1) m -
        ((m : ℤ) - 1) * (if k ≤ n then compactedPathCount k (n - k) (m - 1) else 0) := by
  have hn : 1 ≤ n := by
    calc 1 = 1 * 1 := by ring
      _ ≤ (k - 1) * m := Nat.mul_le_mul (by omega) hm
      _ ≤ n := hdiag
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [compactedPathCount, ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring

private lemma ck_forbidden_to_horiz {k n m : ℕ} (hk : 2 ≤ k)
    (hdiag : (k - 1) * (m + 1) ≤ n + 1) (hm : 1 ≤ m) : k ≤ n + 1 := by
  calc k ≤ 2 * (k - 1) := by omega
    _ ≤ (k - 1) * 2 := by rw [Nat.mul_comm]
    _ ≤ (k - 1) * (m + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ n + 1 := hdiag

private lemma ck_path_diag_zero {k n m : ℕ} (p : CompactedDecoratedPathAt k n m) :
    (k - 1) * m ≤ n := by
  have h := p.toHorizDecoratedPath.diag_le
  have hx : p.endX = n := p.endX_eq; have hy : p.endY = m := p.endY_eq; rwa [hx, hy] at h

private def ckAtZeroEquiv (k n : ℕ) : CompactedDecoratedPathAt k n 0 ≃ Unit where
  toFun _ := ()
  invFun _ :=
    { steps := List.replicate n (.horiz 0)
      decorated := isHorizDecoratedFrom_replicate_horiz_zero k 0 0 n
      ckCondition := fun p₁ p₂ hs_l hsplit _ ↦ by
        have hcnt := congrArg (List.count PathStep.up) hsplit; simp [List.count_replicate] at hcnt
      endX_eq := pathEndX_replicate_horiz n 0
      endY_eq := pathEndY_replicate_horiz n 0 }
  left_inv p := by
    ext1; dsimp only
    have hx : pathEndX p.steps = n := p.endX_eq
    have hy : pathEndY p.steps = 0 := p.endY_eq
    rw [eq_replicate_horiz_zero_of_pathEndY_eq_zero p.decorated hy, hx]
  right_inv _ := rfl

private lemma ck_emitted_len_and_bounds {k n m : ℕ} (hk : 2 ≤ k)
    (p : CompactedDecoratedPathAt k n m) :
    (evalPathStack k p.steps).2.length = m ∧
      (∀ tup ∈ (evalPathStack k p.steps).2, tup.length = k ∧ ∀ w ∈ tup, w ≤ m) := by
  have hinv := evalPathStackFrom_invariant hk [0] [] p.steps (Nat.zero_le 0) (by simp)
    (fun w hw ↦ by rw [List.mem_singleton] at hw; subst hw; exact le_rfl) p.decorated
  rcases hinv with ⟨_, _, _, hemit, htup⟩
  have hy : pathEndY p.steps = m := p.endY_eq
  rw [hy, List.length_nil, Nat.zero_add] at hemit
  rw [hy, Nat.zero_add] at htup
  refine ⟨by simpa [evalPathStack_def] using hemit, fun tup ht ↦ ?_⟩
  rcases htup tup ht with hnil | hok
  · simp at hnil
  · exact hok

private def peelCkLast {k n m : ℕ} (hk : 2 ≤ k) (hdiag : (k - 1) * (m + 1) ≤ n + 1) :
    ∀ (r : List PathStep),
      IsHorizDecoratedFrom k 0 0 r.reverse → IsCkDecorated k r.reverse →
      pathEndX r.reverse = n + 1 → pathEndY r.reverse = m + 1 →
      { q : CompactedDecoratedPathAt k (n + 1) m //
        ((evalPathStack k q.steps).1.take k).reverse ∉ (evalPathStack k q.steps).2 } ⊕
        (Fin (m + 2) × CompactedDecoratedPathAt k n (m + 1))
  | [], _, _, _, hy => by simp at hy
  | .up :: rest, hdec, hck, hx, hy =>
    have hx' : pathEndX rest.reverse = n + 1 := by simpa using hx
    have hy' : pathEndY rest.reverse = m := by simp at hy; omega
    have hdec' : IsHorizDecoratedFrom k 0 0 rest.reverse := by
      simp only [List.reverse_cons, isHorizDecoratedFrom_append] at hdec; exact hdec.1
    have hck_and : IsCkDecorated k rest.reverse ∧
        ((evalPathStack k rest.reverse).1.take k).reverse ∉ (evalPathStack k rest.reverse).2 := by
      rw [← isCkDecorated_append_up_iff hk hdec' (by simpa [hx', hy'] using hdiag)]
      simpa using hck
    Sum.inl ⟨⟨⟨⟨rest.reverse, hdec'⟩, hck_and.1⟩, hx', hy'⟩, hck_and.2⟩
  | .horiz c :: rest, hdec, hck, hx, hy =>
    have hx' : pathEndX rest.reverse = n := by simp at hx; omega
    have hy' : pathEndY rest.reverse = m + 1 := by simpa using hy
    have hv : IsHorizDecoratedFrom k 0 0 rest.reverse ∧ c < m + 2 := by
      simp only [List.reverse_cons, isHorizDecoratedFrom_append, hx', hy', Nat.zero_add,
        isHorizDecoratedFrom_cons_horiz, isHorizDecoratedFrom_nil, and_true] at hdec
      exact hdec
    have hck' : IsCkDecorated k rest.reverse := fun p₁ p₂ hs_l hsplit hlen ↦
      hck p₁ (p₂ ++ [.horiz c]) hs_l
        (by simpa [List.append_assoc] using congrArg (· ++ [PathStep.horiz c]) hsplit) hlen
    Sum.inr (⟨c, hv.2⟩, ⟨⟨⟨rest.reverse, hv.1⟩, hck'⟩, hx', hy'⟩)

private def unpeelCkPrefix {k n m : ℕ} (hk : 2 ≤ k) (hdiag : (k - 1) * (m + 1) ≤ n + 1) :
    { q : CompactedDecoratedPathAt k (n + 1) m //
      ((evalPathStack k q.steps).1.take k).reverse ∉ (evalPathStack k q.steps).2 } ⊕
      (Fin (m + 2) × CompactedDecoratedPathAt k n (m + 1)) →
      CompactedDecoratedPathAt k (n + 1) (m + 1)
  | Sum.inl ⟨q, hnotmem⟩ =>
    { steps := q.steps ++ [.up]
      decorated := by
        rw [isHorizDecoratedFrom_append]
        have hx : pathEndX q.steps = n + 1 := q.endX_eq
        have hy : pathEndY q.steps = m := q.endY_eq
        simpa [hx, hy] using And.intro q.decorated hdiag
      ckCondition := by
        have hx : pathEndX q.steps = n + 1 := q.endX_eq
        have hy : pathEndY q.steps = m := q.endY_eq
        rw [isCkDecorated_append_up_iff hk q.decorated (by simpa [hx, hy] using hdiag)]
        exact ⟨q.ckCondition, hnotmem⟩
      endX_eq := by
        have hx : pathEndX q.steps = n + 1 := q.endX_eq
        simp [HorizDecoratedPath.endX_def, hx]
      endY_eq := by
        have hy : pathEndY q.steps = m := q.endY_eq
        simp [HorizDecoratedPath.endY_def, hy] }
  | Sum.inr (c, q) =>
    { steps := q.steps ++ [.horiz c.val]
      decorated := by
        rw [isHorizDecoratedFrom_append]
        have hy : pathEndY q.steps = m + 1 := q.endY_eq
        refine ⟨q.decorated, ?_⟩
        simp only [hy, Nat.zero_add, isHorizDecoratedFrom_cons_horiz, isHorizDecoratedFrom_nil,
          and_true]
        exact c.isLt
      ckCondition := by simpa using isCkDecorated_append_horiz q.ckCondition [c.val]
      endX_eq := by
        have hx : pathEndX q.steps = n := q.endX_eq
        simp [HorizDecoratedPath.endX_def, hx]
      endY_eq := by
        have hy : pathEndY q.steps = m + 1 := q.endY_eq
        simp [HorizDecoratedPath.endY_def, hy] }

private def compactedLastStepEquiv {k n m : ℕ} (hk : 2 ≤ k)
    (hdiag : (k - 1) * (m + 1) ≤ n + 1) :
    CompactedDecoratedPathAt k (n + 1) (m + 1) ≃
      { q : CompactedDecoratedPathAt k (n + 1) m //
        ((evalPathStack k q.steps).1.take k).reverse ∉ (evalPathStack k q.steps).2 } ⊕
        (Fin (m + 2) × CompactedDecoratedPathAt k n (m + 1)) where
  toFun p := peelCkLast hk hdiag p.steps.reverse
    (by simpa using p.decorated) (by simpa using p.ckCondition)
    (by simpa [HorizDecoratedPath.endX_def] using p.endX_eq)
    (by simpa [HorizDecoratedPath.endY_def] using p.endY_eq)
  invFun := unpeelCkPrefix hk hdiag
  left_inv p := by
    ext1; dsimp only
    have hgen : ∀ (r : List PathStep) hdec hck hx hy,
        (unpeelCkPrefix hk hdiag (peelCkLast hk hdiag r hdec hck hx hy)).steps = r.reverse := by
      intro r hdec hck hx hy
      cases r with
      | nil => simp at hy
      | cons step rest => cases step <;> simp [peelCkLast, unpeelCkPrefix]
    exact (hgen p.steps.reverse _ _ _ _).trans (List.reverse_reverse p.steps)
  right_inv := by
    rintro (⟨q, hnotmem⟩ | ⟨c, q⟩)
    · dsimp only [unpeelCkPrefix]
      have hconcat : (q.steps ++ [PathStep.up]).reverse = .up :: q.steps.reverse :=
        List.reverse_concat
      have hgen : ∀ (r : List PathStep) hdec hck hx hy, r = .up :: q.steps.reverse →
          peelCkLast hk hdiag r hdec hck hx hy = Sum.inl ⟨q, hnotmem⟩ := by
        rintro _ hdec hck hx hy rfl; simp only [peelCkLast]; apply congrArg Sum.inl
        exact Subtype.ext (CompactedDecoratedPathAt.ext (List.reverse_reverse q.steps))
      exact hgen _ _ _ _ _ hconcat
    · dsimp only [unpeelCkPrefix]
      have hconcat : (q.steps ++ [PathStep.horiz c.val]).reverse =
          .horiz c.val :: q.steps.reverse := List.reverse_concat
      have hgen : ∀ (r : List PathStep) hdec hck hx hy, r = .horiz c.val :: q.steps.reverse →
          peelCkLast hk hdiag r hdec hck hx hy = Sum.inr (c, q) := by
        rintro _ hdec hck hx hy rfl; simp only [peelCkLast]; apply congrArg Sum.inr
        exact Prod.ext rfl (CompactedDecoratedPathAt.ext (List.reverse_reverse q.steps))
      exact hgen _ _ _ _ _ hconcat

private def ckForbiddenEquiv {k n m : ℕ} (hk : 2 ≤ k) (hdiag : (k - 1) * (m + 1) ≤ n + 1)
    (hkn : k ≤ n + 1) :
    { q : CompactedDecoratedPathAt k (n + 1) m //
      ((evalPathStack k q.steps).1.take k).reverse ∈ (evalPathStack k q.steps).2 } ≃
      Fin m × CompactedDecoratedPathAt k (n + 1 - k) m where
  toFun q :=
    have hlen_stk : (evalPathStack k q.1.steps).1.length + (k - 1) * m = 1 + (n + 1) := by
      have := (evalPathStack_stack_length hk q.1.toHorizDecoratedPath).1
      have hx : q.1.endX = n + 1 := q.1.endX_eq; have hy : q.1.endY = m := q.1.endY_eq
      rwa [hx, hy] at this
    have hk_le : k ≤ (evalPathStack k q.1.steps).1.length := by
      have hmul : (k - 1) * (m + 1) = (k - 1) * m + (k - 1) := by ring
      omega
    let tup := ((evalPathStack k q.1.steps).1.take k).reverse
    have hpop := (pop_mem_emitted_iff_endsWith_horiz hk q.1.decorated hk_le).mp q.2
    have hlen_tup : tup.length = k := by
      rw [List.length_reverse, List.length_take, Nat.min_eq_left hk_le]
    let s₀ := q.1.steps.take (q.1.steps.length - k)
    have hs₀_eq : q.1.steps = s₀ ++ tup.map PathStep.horiz := by
      rcases hpop.2 with ⟨s₀', hs₀'⟩
      have htake : q.1.steps.take (q.1.steps.length - k) = s₀' := by
        rw [hs₀', List.length_append, List.length_map, hlen_tup, Nat.add_sub_cancel, List.take_left]
      dsimp only [s₀]
      rw [htake]; exact hs₀'
    have hdec₀ : IsHorizDecoratedFrom k 0 0 s₀ := by
      have := q.1.decorated; rw [hs₀_eq, isHorizDecoratedFrom_append] at this; exact this.1
    have hx₀ : pathEndX s₀ = n + 1 - k := by
      have hx : pathEndX q.1.steps = n + 1 := q.1.endX_eq
      rw [hs₀_eq, pathEndX_append, pathEndX_map_horiz, hlen_tup] at hx; omega
    have hy₀ : pathEndY s₀ = m := by
      have hy : pathEndY q.1.steps = m := q.1.endY_eq
      rw [hs₀_eq, pathEndY_append, pathEndY_map_horiz, Nat.add_zero] at hy; exact hy
    have hck₀ : IsCkDecorated k s₀ := fun p₁ p₂ hs_l hsplit hlen ↦
      q.1.ckCondition p₁ (p₂ ++ tup.map PathStep.horiz) hs_l
        (by rw [hs₀_eq, hsplit, List.append_assoc, List.append_assoc, List.append_assoc]) hlen
    let q₀ : CompactedDecoratedPathAt k (n + 1 - k) m := ⟨⟨⟨s₀, hdec₀⟩, hck₀⟩, hx₀, hy₀⟩
    have hemit₀ : (evalPathStack k q₀.steps).2 = (evalPathStack k q.1.steps).2 := by
      change (evalPathStack k s₀).2 = (evalPathStack k q.1.steps).2
      conv_rhs => rw [hs₀_eq]
      exact (evalPathStack_append_map_horiz_snd s₀ tup).symm
    have hmem₀ : tup ∈ (evalPathStack k q₀.steps).2 := by rw [hemit₀]; exact q.2
    have hlen_emit : (evalPathStack k q₀.steps).2.length = m :=
      (ck_emitted_len_and_bounds hk q₀).1
    have hidx_lt : (evalPathStack k q₀.steps).2.idxOf tup < m := by
      have hidx1 : (evalPathStack k q₀.steps).2.idxOf tup <
          (evalPathStack k q₀.steps).2.length := List.idxOf_lt_length_of_mem hmem₀
      omega
    (⟨(evalPathStack k q₀.steps).2.idxOf tup, hidx_lt⟩, q₀)
  invFun
    | (idx, q₀) =>
      have hlen_emit : (evalPathStack k q₀.steps).2.length = m :=
        (ck_emitted_len_and_bounds hk q₀).1
      have hidx_lt : idx.val < (evalPathStack k q₀.steps).2.length := by
        rw [hlen_emit]; exact idx.isLt
      let tup := (evalPathStack k q₀.steps).2[idx.val]'hidx_lt
      have htup_mem : tup ∈ (evalPathStack k q₀.steps).2 := List.getElem_mem hidx_lt
      have htup_prop := (ck_emitted_len_and_bounds hk q₀).2 tup htup_mem
      have hlen_tup : tup.length = k := htup_prop.1
      let q : CompactedDecoratedPathAt k (n + 1) m :=
        { steps := q₀.steps ++ tup.map PathStep.horiz
          decorated := by
            rw [isHorizDecoratedFrom_append]; refine ⟨q₀.decorated, ?_⟩
            have hy₀ : pathEndY q₀.steps = m := q₀.endY_eq
            rw [Nat.zero_add, hy₀, isHorizDecoratedFrom_map_horiz]
            intro c hc
            have hle : c ≤ m := htup_prop.2 c hc
            omega
          ckCondition := isCkDecorated_append_horiz q₀.ckCondition tup
          endX_eq := by
            have hx₀ : pathEndX q₀.steps = n + 1 - k := q₀.endX_eq
            simp [HorizDecoratedPath.endX_def, hx₀, hlen_tup]; omega
          endY_eq := by
            have hy₀ : pathEndY q₀.steps = m := q₀.endY_eq
            simp [HorizDecoratedPath.endY_def, hy₀] }
      have hmem_q : ((evalPathStack k q.steps).1.take k).reverse ∈ (evalPathStack k q.steps).2 := by
        have htake_q := evalPathStack_append_map_horiz_take q₀.steps tup hlen_tup
        have hemit_q := evalPathStack_append_map_horiz_snd (k := k) q₀.steps tup
        dsimp only [q]
        rw [htake_q, hemit_q]
        exact htup_mem
      ⟨q, hmem_q⟩
  left_inv q := by
    apply Subtype.ext; apply CompactedDecoratedPathAt.ext; dsimp only
    have hlen_stk : (evalPathStack k q.1.steps).1.length + (k - 1) * m = 1 + (n + 1) := by
      have := (evalPathStack_stack_length hk q.1.toHorizDecoratedPath).1
      have hx : q.1.endX = n + 1 := q.1.endX_eq; have hy : q.1.endY = m := q.1.endY_eq
      rwa [hx, hy] at this
    have hk_le : k ≤ (evalPathStack k q.1.steps).1.length := by
      have hmul : (k - 1) * (m + 1) = (k - 1) * m + (k - 1) := by ring
      omega
    rcases (pop_mem_emitted_iff_endsWith_horiz hk q.1.decorated hk_le).mp q.2 |>.2 with ⟨s₀', hs₀'⟩
    have hlen_tup : (((evalPathStack k q.1.steps).1.take k).reverse).length = k := by
      rw [List.length_reverse, List.length_take, Nat.min_eq_left hk_le]
    have htake : q.1.steps.take (q.1.steps.length - k) = s₀' := by
      rw [hs₀', List.length_append, List.length_map, hlen_tup, Nat.add_sub_cancel, List.take_left]
    have hemit₀ : (evalPathStack k (q.1.steps.take (q.1.steps.length - k))).2 =
        (evalPathStack k q.1.steps).2 := by
      rw [htake]; conv_rhs => rw [hs₀']
      exact (evalPathStack_append_map_horiz_snd (k := k) s₀' _).symm
    have hidx_lt : (evalPathStack k (q.1.steps.take (q.1.steps.length - k))).2.idxOf
        ((evalPathStack k q.1.steps).1.take k).reverse <
        (evalPathStack k (q.1.steps.take (q.1.steps.length - k))).2.length := by
      apply List.idxOf_lt_length_of_mem
      rw [hemit₀]; exact q.2
    have hget : (evalPathStack k (q.1.steps.take (q.1.steps.length - k))).2[
        (evalPathStack k (q.1.steps.take (q.1.steps.length - k))).2.idxOf
          ((evalPathStack k q.1.steps).1.take k).reverse]'hidx_lt =
        ((evalPathStack k q.1.steps).1.take k).reverse := List.getElem_idxOf _
    rw [hget, htake, ← hs₀']
  right_inv x := by
    rcases x with ⟨idx, q₀⟩; dsimp only
    have hlen_emit : (evalPathStack k q₀.steps).2.length = m :=
      (ck_emitted_len_and_bounds hk q₀).1
    have hidx_lt : idx.val < (evalPathStack k q₀.steps).2.length := by
      rw [hlen_emit]; exact idx.isLt
    let tup := (evalPathStack k q₀.steps).2[idx.val]'hidx_lt
    have hlen_tup : tup.length = k :=
      ((ck_emitted_len_and_bounds hk q₀).2 tup (List.getElem_mem hidx_lt)).1
    have htake_s₀ : (q₀.steps ++ tup.map PathStep.horiz).take
        ((q₀.steps ++ tup.map PathStep.horiz).length - k) = q₀.steps := by
      rw [List.length_append, List.length_map, hlen_tup, Nat.add_sub_cancel, List.take_left]
    have htake_q := evalPathStack_append_map_horiz_take q₀.steps tup hlen_tup
    have hnodup : (evalPathStack k q₀.steps).2.Nodup :=
      (nodup_emitted_iff_ckCondition hk q₀.decorated).mpr q₀.ckCondition
    apply Prod.ext
    · apply Fin.ext; dsimp only
      rw [htake_s₀, htake_q]
      exact List.Nodup.idxOf_getElem hnodup idx.val hidx_lt
    · exact CompactedDecoratedPathAt.ext htake_s₀

private def compactedStepEquiv {k n m : ℕ} (hk : 2 ≤ k)
    (hdiag : (k - 1) * (m + 1) ≤ n + 1) :
    CompactedDecoratedPathAt k (n + 1) (m + 1) ⊕
      (Fin m × (if _hkn : k ≤ n + 1 then CompactedDecoratedPathAt k (n + 1 - k) m else Empty)) ≃
      CompactedDecoratedPathAt k (n + 1) m ⊕
        (Fin (m + 2) × CompactedDecoratedPathAt k n (m + 1)) := by
  by_cases hm : m = 0
  · subst hm
    have he1 :
        Fin 0 × (if _hkn : k ≤ n + 1 then CompactedDecoratedPathAt k (n + 1 - k) 0 else Empty) ≃
          Empty :=
      { toFun := fun x ↦ Fin.elim0 x.1, invFun := fun e ↦ Empty.elim e,
        left_inv := fun x ↦ Fin.elim0 x.1, right_inv := fun e ↦ Empty.elim e }
    have he2 : { q : CompactedDecoratedPathAt k (n + 1) 0 //
        ((evalPathStack k q.steps).1.take k).reverse ∉ (evalPathStack k q.steps).2 } ≃
        CompactedDecoratedPathAt k (n + 1) 0 :=
      { toFun := fun q ↦ q.1
        invFun := fun q ↦ ⟨q, fun hmem ↦ by
          have := (ck_emitted_len_and_bounds hk q).1; have := List.length_pos_of_mem hmem; omega⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hempty := @Equiv.sumEmpty
      ({ q : CompactedDecoratedPathAt k (n + 1) 0 //
          ((evalPathStack k q.steps).1.take k).reverse ∉ (evalPathStack k q.steps).2 } ⊕
        (Fin 2 × CompactedDecoratedPathAt k n 1)) Empty inferInstance
    exact (Equiv.sumCongr (compactedLastStepEquiv hk hdiag) he1).trans
      (hempty.trans (Equiv.sumCongr he2 (Equiv.refl _)))
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have hkn : k ≤ n + 1 := ck_forbidden_to_horiz hk hdiag hm1
    have he_if : (if _h : k ≤ n + 1 then CompactedDecoratedPathAt k (n + 1 - k) m else Empty) ≃
        CompactedDecoratedPathAt k (n + 1 - k) m := Equiv.cast (by simp [hkn])
    let p : CompactedDecoratedPathAt k (n + 1) m → Prop := fun q ↦
      ((evalPathStack k q.steps).1.take k).reverse ∈ (evalPathStack k q.steps).2
    refine (Equiv.sumCongr (compactedLastStepEquiv hk hdiag)
      ((Equiv.prodCongr (Equiv.refl _) he_if).trans (ckForbiddenEquiv hk hdiag hkn).symm)).trans ?_
    exact (Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
        ((Equiv.sumAssoc _ _ _).symm.trans
          (Equiv.sumCongr ((Equiv.sumComm _ _).trans (Equiv.sumCompl p)) (Equiv.refl _))))

/-- Bijective enumeration: for `2 ≤ k`, the number of $C_k$-decorated paths ending at `(n, m)`
equals `compactedPathCount k n m`. -/
theorem card_compactedDecoratedPathAt {k : ℕ} (hk : 2 ≤ k) (n m : ℕ) :
    (Fintype.card (CompactedDecoratedPathAt k n m) : ℤ) = compactedPathCount k n m := by
  classical
  induction hsum : n + m using Nat.strong_induction_on generalizing n m with
  | _ s ih =>
    subst hsum
    cases m with
    | zero =>
      rw [Fintype.card_congr (ckAtZeroEquiv k n), Fintype.card_unit, Nat.cast_one,
        compactedPathCount_zero_right]
    | succ m =>
      cases n with
      | zero =>
        have hfalse : ¬ (k - 1) * (m + 1) ≤ 0 := by
          have : 1 * 1 ≤ (k - 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega); omega
        have hc0 : Fintype.card (CompactedDecoratedPathAt k 0 (m + 1)) = 0 :=
          Fintype.card_eq_zero_iff.mpr ⟨fun p ↦ hfalse (ck_path_diag_zero p)⟩
        rw [hc0, Nat.cast_zero, compactedPathCount]
      | succ n =>
        by_cases hlt : n + 1 < (k - 1) * (m + 1)
        · have hc0 : Fintype.card (CompactedDecoratedPathAt k (n + 1) (m + 1)) = 0 :=
            Fintype.card_eq_zero_iff.mpr ⟨fun p ↦ Nat.not_le_of_gt hlt (ck_path_diag_zero p)⟩
          rw [hc0, Nat.cast_zero, compactedPathCount, ite_eq_left hlt]
        · have hdiag : (k - 1) * (m + 1) ≤ n + 1 := Nat.le_of_not_lt hlt
          let T := if _hkn : k ≤ n + 1 then CompactedDecoratedPathAt k (n + 1 - k) m else Empty
          have _ : Fintype T := by dsimp [T]; split_ifs <;> infer_instance
          have e : CompactedDecoratedPathAt k (n + 1) (m + 1) ⊕ (Fin m × T) ≃
              CompactedDecoratedPathAt k (n + 1) m ⊕
                (Fin (m + 2) × CompactedDecoratedPathAt k n (m + 1)) :=
            compactedStepEquiv hk hdiag
          have hcard := Fintype.card_congr e
          rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin] at hcard
          have hcard_z : (Fintype.card (CompactedDecoratedPathAt k (n + 1) (m + 1)) : ℤ) +
              (m : ℤ) * (Fintype.card T : ℤ) =
              (Fintype.card (CompactedDecoratedPathAt k (n + 1) m) : ℤ) +
                ((m : ℤ) + 2) * (Fintype.card (CompactedDecoratedPathAt k n (m + 1)) : ℤ) := by
            exact_mod_cast hcard
          have h1 := ih (n + 1 + m) (by omega) (n + 1) m rfl
          have h2 := ih (n + (m + 1)) (by omega) n (m + 1) rfl
          have h3 : (Fintype.card T : ℤ) =
              if k ≤ n + 1 then compactedPathCount k (n + 1 - k) m else 0 := by
            dsimp only [T]
            split_ifs with hkn
            · exact ih (n + 1 - k + m) (by omega) (n + 1 - k) m rfl
            · rw [Fintype.card_eq_zero]; rfl
          rw [h1, h2, h3] at hcard_z
          rw [compactedPathCount, ite_eq_right hlt]
          linarith


private def compactedNextRow (stepFn : ℕ → ℤ → ℤ → ℤ → ℤ) (x : ℕ) (acc : ℤ) :
    List ℤ → List ℤ → List ℤ
  | prevX :: rest, prevKm :: restKm =>
    let val := stepFn x acc prevX prevKm
    val :: compactedNextRow stepFn (x + 1) val rest restKm
  | _, _ => []

private lemma compactedNextRow_spec (f : ℕ → ℤ) (stepFn : ℕ → ℤ → ℤ → ℤ → ℤ)
    (g h : ℕ → ℤ) (hrec : ∀ x : ℕ, stepFn x (f (x - 1)) (g x) (h x) = f x)
    (N x : ℕ) (hx : 1 ≤ x) :
    compactedNextRow stepFn x (f (x - 1))
      ((List.range N).map (fun i ↦ g (x + i))) ((List.range N).map (fun i ↦ h (x + i))) =
      (List.range N).map (fun i ↦ f (x + i)) := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_zero, compactedNextRow, hrec]
    congr 1
    have h1 : ((fun i ↦ g (x + i)) ∘ Nat.succ) = fun i ↦ g (x + 1 + i) := by
      funext i; dsimp only [Function.comp_apply]; congr 1; omega
    have h2 : ((fun i ↦ h (x + i)) ∘ Nat.succ) = fun i ↦ h (x + 1 + i) := by
      funext i; dsimp only [Function.comp_apply]; congr 1; omega
    have h3 : ((fun i ↦ f (x + i)) ∘ Nat.succ) = fun i ↦ f (x + 1 + i) := by
      funext i; dsimp only [Function.comp_apply]; congr 1; omega
    rw [h1, h2, h3]; simpa [Nat.add_sub_cancel] using ih (x + 1) (by omega)

private lemma compactedNextRow_take_eq (stepFn : ℕ → ℤ → ℤ → ℤ → ℤ) :
    ∀ (N : ℕ) (a b : List ℤ) (x : ℕ) (acc : ℤ),
      a.length = N → b.length ≥ N →
      compactedNextRow stepFn x acc a b = compactedNextRow stepFn x acc a (b.take N) := by
  intro N a; induction a generalizing N with
  | nil => intro b x acc ha _; cases N with | zero => simp [compactedNextRow] | succ _ => simp at ha
  | cons a0 ar iha =>
    intro b x acc ha hb; cases N with
    | zero => simp at ha
    | succ N' => cases b with | nil => simp at hb | cons b0 br =>
      simp only [List.take_succ_cons, compactedNextRow]
      congr 1; exact iha N' br (x + 1) _ (by simp at ha; omega) (by simp at hb; omega)

private def compactedRowDP (k N : ℕ) : ℕ → List ℤ
  | 0 => List.replicate (N + 1) 1
  | m + 1 =>
    let prev := compactedRowDP k N m
    0 :: compactedNextRow
      (fun x acc prevX prevKm ↦
        if x < (k - 1) * (m + 1) then 0
        else prevX + ((m : ℤ) + 2) * acc - (m : ℤ) * prevKm)
      1 0 prev.tail (List.replicate k (0 : ℤ) ++ prev).tail

private lemma compactedRowDP_spec {k : ℕ} (hk : 2 ≤ k) (N m : ℕ) :
    compactedRowDP k N m = (List.range (N + 1)).map (fun x ↦ compactedPathCount k x m) := by
  induction m with
  | zero => apply List.ext_getElem <;> simp [compactedRowDP]
  | succ m ih =>
    rw [compactedRowDP, ih]
    have h0 : compactedPathCount k 0 (m + 1) = 0 := by rw [compactedPathCount]
    have hlen_sh : (List.replicate k (0 : ℤ) ++
        (List.range (N + 1)).map (fun x ↦ compactedPathCount k x m)).tail.length ≥ N := by
      simp only [List.length_tail, List.length_append, List.length_replicate, List.length_map,
        List.length_range]
      omega
    have htake_eq : (List.replicate k (0 : ℤ) ++
        (List.range (N + 1)).map (fun x ↦ compactedPathCount k x m)).tail.take N =
        (List.range N).map (fun i ↦
          if k ≤ 1 + i then compactedPathCount k (1 + i - k) m else 0) := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_tail, List.length_append, List.length_replicate,
          List.length_map, List.length_range]
        omega
      · intro i h1 h2
        simp only [List.getElem_take, List.getElem_tail, List.getElem_append, List.length_replicate,
          List.getElem_replicate, List.getElem_map, List.getElem_range]
        have hiN : i < N := by
          simp only [List.length_map, List.length_range] at h2; exact h2
        split_ifs with hlt hle
        · exfalso; omega
        · rfl
        · congr 1; omega
        · exfalso; omega
    have hlen_tail : ((List.range (N + 1)).map
        (fun x ↦ compactedPathCount k x m)).tail.length = N := by simp
    rw [compactedNextRow_take_eq _ N _ _ 1 0 hlen_tail hlen_sh, htake_eq]
    have hstep := compactedNextRow_spec (fun x ↦ compactedPathCount k x (m + 1))
      (fun x acc prevX prevKm ↦
        if x < (k - 1) * (m + 1) then 0 else prevX + ((m : ℤ) + 2) * acc - (m : ℤ) * prevKm)
      (fun x ↦ compactedPathCount k x m)
      (fun x ↦ if k ≤ x then compactedPathCount k (x - k) m else 0)
      (fun x ↦ by
        cases x with
        | zero =>
          have hlt0 : 0 < (k - 1) * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos m)
          rw [ite_eq_left hlt0, compactedPathCount]
        | succ x =>
          rw [compactedPathCount]
          simp only [Nat.add_sub_cancel])
      N 1 (by omega)
    rw [List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    simp only [List.map_cons, List.map_map]
    rw [h0]; congr 1
    have h1 : ((fun x ↦ compactedPathCount k x m) ∘ Nat.succ) =
        fun i ↦ compactedPathCount k (1 + i) m := by funext i; simp [Nat.add_comm]
    have h2 : ((fun x ↦ compactedPathCount k x (m + 1)) ∘ Nat.succ) =
        fun i ↦ compactedPathCount k (1 + i) (m + 1) := by funext i; simp [Nat.add_comm]
    rw [h1, h2]
    simpa [h0] using hstep

private lemma compactedPathCount_eq_dp {k : ℕ} (hk : 2 ≤ k) (n m : ℕ) :
    compactedPathCount k n m = (compactedRowDP k n m).getLastD 0 := by
  have hspec := compactedRowDP_spec hk n m
  rw [List.range_succ, List.map_append, List.map_singleton] at hspec
  rw [hspec, List.getLastD_concat]

/-- Initial values of `c_{(2 - 1) n, n}` for binary compacted trees (`k = 2`, `n = 0..5`). -/
theorem compactedPathCount_table_k2 :
    (List.range 6).map (fun n ↦ compactedPathCount 2 ((2 - 1) * n) n) =
      [1, 1, 3, 15, 111, 1119] := by
  simp_rw [compactedPathCount_eq_dp (k := 2) (by omega)]; decide

/-- Initial values of `c_{(3 - 1) n, n}` for ternary compacted trees (`k = 3`, `n = 0..4`). -/
theorem compactedPathCount_table_k3 :
    (List.range 5).map (fun n ↦ compactedPathCount 3 ((3 - 1) * n) n) =
      [1, 1, 7, 133, 5299] := by
  simp_rw [compactedPathCount_eq_dp (k := 3) (by omega)]; decide

/-- Initial values of `c_{(4 - 1) n, n}` for quaternary compacted trees (`k = 4`, `n = 0..4`). -/
theorem compactedPathCount_table_k4 :
    (List.range 5).map (fun n ↦ compactedPathCount 4 ((4 - 1) * n) n) =
      [1, 1, 15, 975, 182175] := by
  simp_rw [compactedPathCount_eq_dp (k := 4) (by omega)]; decide

/-- Initial values of `c_{(5 - 1) n, n}` for `5`-ary compacted trees (`k = 5`, `n = 0..4`). -/
theorem compactedPathCount_table_k5 :
    (List.range 5).map (fun n ↦ compactedPathCount 5 ((5 - 1) * n) n) =
      [1, 1, 31, 6541, 5373571] := by
  simp_rw [compactedPathCount_eq_dp (k := 5) (by omega)]; decide

end Papers.arxiv_2404_08415
