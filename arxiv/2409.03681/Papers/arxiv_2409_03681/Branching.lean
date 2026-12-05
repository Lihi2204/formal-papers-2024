module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.Caratheodory
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Support-Splitting Branching Algorithm (Algorithm 1 and Lemma 5)

This module formalizes **Algorithm 1 (`alg:main`, `main.tex:696-714`)** and the mathematical
correctness and recursion-tree bounds of **Lemma 5 (`lem:simple`, `main.tex:681-688`)**.

As documented in `README.md` (`## Formalization Notes`), line 2 of Algorithm 1 (`main.tex:700`)
writes the base-case constraint with equality `‖x‖₀ = s`, which fails at `s = 2` whenever the
optimal solution satisfies `‖x*‖₀ ≤ 1` (`strict_support_base_case_counterexample`). Using the
inequality constraint `‖x‖₀ ≤ s` (matching the prose at `main.tex:722` with `z ∈ ℤ_{≥ 0}`) makes
Algorithm 1 exact for all `s ≥ 0`.

## Main definitions

* `Papers.arxiv_2409_03681.isBetter`, `pickBest`: cost-then-lexicographical comparison.
* `Papers.arxiv_2409_03681.decodeBox`, `encodeBox`: mixed-radix bijection between
  `{0, …, (2 B + 1)^m - 1}` and `{-B, …, B}^m`.
* `Papers.arxiv_2409_03681.branchBase`: base case `s ≤ 1` of Algorithm 1.
* `Papers.arxiv_2409_03681.branchAlg`: recursive branching algorithm of Algorithm 1.
* `Papers.arxiv_2409_03681.branchDepth`: recursion depth `O(log s)`.

## Main results

* `Papers.arxiv_2409_03681.strict_support_base_case_counterexample`: counterexample to the
  literal `‖x‖₀ = s` base case at `s = 2`.
* `Papers.arxiv_2409_03681.branchAlg_sound`: every non-`none` output of `branchAlg` is feasible
  with `‖x‖₁ ≤ σ` and `‖x‖₀ ≤ s`.
* `Papers.arxiv_2409_03681.branchAlg_eq_some_of_isLexMinOptimal`: correctness of Algorithm 1
  (Lemma 5) under the promise `‖x*‖₁ ≤ σ` and `‖x*‖₀ ≤ s`.
* `Papers.arxiv_2409_03681.branchAlg_gamma_correct`: specialization of Lemma 5 to `s = Γ_upper`
  using Theorem 3 (`caratheodory`).
-/

public section

namespace Papers.arxiv_2409_03681

open Finset Matrix

/-- Comparison predicate of Algorithm 1 (`main.tex:710-711`): `cand` is strictly better than `cur`
iff `cur = none`, or `cᵀ cand < cᵀ z`, or `cᵀ cand = cᵀ z ∧ cand ≺_lex z`. -/
@[expose] def isBetter {n : ℕ} (c : Fin n → ℤ) (cand : Fin n → ℕ)
    (cur : Option (Fin n → ℕ)) : Bool :=
  match cur with
  | none => true
  | some z => decide (objVal c cand < objVal c z ∨ (objVal c cand = objVal c z ∧ lexLT cand z))

/-- Keep the better of `cur` and `cand` under `isBetter`. -/
@[expose] def pickBest {n : ℕ} (c : Fin n → ℤ)
    (cur cand : Option (Fin n → ℕ)) : Option (Fin n → ℕ) :=
  match cand with
  | none => cur
  | some x => if isBetter c x cur then some x else cur

/-- Evaluation of `isBetter` against `some z`. -/
theorem isBetter_some {n : ℕ} (c : Fin n → ℤ) (cand z : Fin n → ℕ) :
    isBetter c cand (some z) =
      decide (objVal c cand < objVal c z ∨ (objVal c cand = objVal c z ∧ lexLT cand z)) := rfl

/-- Evaluation of `pickBest` against `some x`. -/
theorem pickBest_some {n : ℕ} (c : Fin n → ℤ) (cur : Option (Fin n → ℕ)) (x : Fin n → ℕ) :
    pickBest c cur (some x) = if isBetter c x cur then some x else cur := rfl

/-- Strict preference relation corresponding to `isBetter c x (some y)`. -/
@[expose] def CostLexLT {n : ℕ} (c : Fin n → ℤ) (x y : Fin n → ℕ) : Prop :=
  objVal c x < objVal c y ∨ (objVal c x = objVal c y ∧ lexLT x y)

theorem isBetter_some_iff {n : ℕ} (c : Fin n → ℤ) (x y : Fin n → ℕ) :
    isBetter c x (some y) = true ↔ CostLexLT c x y := by
  simp [isBetter, CostLexLT]

theorem not_costLexLT_of_isLexMinOptimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {c : Fin n → ℤ} {x y : Fin n → ℕ}
    (hx : IsLexMinOptimal A b c x) (hy : IsFeasible A b y) :
    ¬ CostLexLT c y x := by
  rintro (hlt | ⟨heq, hlex⟩)
  · exact not_lt_of_ge (hx.1.2 y hy) hlt
  · have hy_opt : IsOptimal A b c y :=
      ⟨hy, fun w hw ↦ heq.symm ▸ hx.1.2 w hw⟩
    rcases hx.2 y hy_opt with hyx | hgt
    · exact lexLT_irrefl y (hyx ▸ hlex)
    · exact lexLT_asymm hlex hgt

theorem costLexLT_of_isLexMinOptimal_ne {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {c : Fin n → ℤ} {x y : Fin n → ℕ}
    (hx : IsLexMinOptimal A b c x) (hy : IsFeasible A b y) (hne : y ≠ x) :
    CostLexLT c x y := by
  have hle := hx.1.2 y hy
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    have hy_opt : IsOptimal A b c y :=
      ⟨hy, fun w hw ↦ heq ▸ hx.1.2 w hw⟩
    rcases hx.2 y hy_opt with hxy | hlex
    · exact (hne hxy.symm).elim
    · exact hlex

theorem pickBest_mem {n : ℕ} (c : Fin n → ℤ) (cur cand : Option (Fin n → ℕ)) {x : Fin n → ℕ}
    (h : pickBest c cur cand = some x) : cur = some x ∨ cand = some x := by
  cases cand with
  | none => exact Or.inl h
  | some y =>
    simp only [pickBest] at h
    split_ifs at h
    · exact Or.inr h
    · exact Or.inl h

theorem pickBest_eq_some_of_isLexMinOptimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {c : Fin n → ℤ} {x : Fin n → ℕ}
    (hx : IsLexMinOptimal A b c x)
    {cur cand : Option (Fin n → ℕ)}
    (hcur : ∀ z, cur = some z → IsFeasible A b z)
    (hcand : ∀ z, cand = some z → IsFeasible A b z)
    (hmem : cur = some x ∨ cand = some x) :
    pickBest c cur cand = some x := by
  rcases hmem with rfl | rfl
  · cases cand with
    | none => rfl
    | some y =>
      simp only [pickBest]
      have hnot : isBetter c y (some x) = false := by
        rw [Bool.eq_false_iff]
        intro htrue
        exact not_costLexLT_of_isLexMinOptimal hx (hcand y rfl)
          ((isBetter_some_iff c y x).mp htrue)
      simp [hnot]
  · cases cur with
    | none => simp [pickBest, isBetter]
    | some y =>
      simp only [pickBest]
      by_cases hxy : y = x
      · subst hxy
        have hnot : isBetter c y (some y) = false := by
          rw [Bool.eq_false_iff]
          intro htrue
          exact not_costLexLT_of_isLexMinOptimal hx (hcur y rfl)
            ((isBetter_some_iff c y y).mp htrue)
        simp [hnot]
      · have htrue : isBetter c x (some y) = true :=
          (isBetter_some_iff c x y).mpr (costLexLT_of_isLexMinOptimal_ne hx (hcur y rfl) hxy)
        simp [htrue]

/-- Mixed-radix decoding of `idx < (2 * B + 1) ^ m` into `{-B, …, B}^m`. -/
@[expose] def decodeBox (m B idx : ℕ) : Fin m → ℤ :=
  fun r ↦ (((idx / (2 * B + 1) ^ r.val) % (2 * B + 1) : ℕ) : ℤ) - (B : ℤ)

/-- Coordinate evaluation of `decodeBox`. -/
theorem decodeBox_apply (m B idx : ℕ) (r : Fin m) :
    decodeBox m B idx r = (((idx / (2 * B + 1) ^ r.val) % (2 * B + 1) : ℕ) : ℤ) - (B : ℤ) := rfl

/-- Mixed-radix encoding of `v ∈ {-B, …, B}^m` into `{0, …, (2 * B + 1) ^ m - 1}`. -/
@[expose] def encodeBox {m : ℕ} (B : ℕ) (v : Fin m → ℤ) : ℕ :=
  ∑ r : Fin m, (v r + (B : ℤ)).toNat * (2 * B + 1) ^ r.val

private lemma sum_digits_lt_pow {m base : ℕ} (d : Fin m → ℕ)
    (hd : ∀ r, d r < base) :
    ∑ r : Fin m, d r * base ^ r.val < base ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hlt := ih (fun r : Fin k ↦ d r.castSucc) (fun r ↦ hd r.castSucc)
    have hlast : d (Fin.last k) + 1 ≤ base := hd (Fin.last k)
    calc (∑ r : Fin k, d r.castSucc * base ^ r.val) + d (Fin.last k) * base ^ k
        < base ^ k + d (Fin.last k) * base ^ k := Nat.add_lt_add_right hlt _
      _ = (d (Fin.last k) + 1) * base ^ k := by ring
      _ ≤ base * base ^ k := Nat.mul_le_mul_right _ hlast
      _ = base ^ (k + 1) := by rw [pow_succ']

private lemma sum_digits_div_mod {m base : ℕ} (hbase : 0 < base) (d : Fin m → ℕ)
    (hd : ∀ r, d r < base) (r : Fin m) :
    ((∑ j : Fin m, d j * base ^ j.val) / base ^ r.val) % base = d r := by
  let lo : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < r.val), d j * base ^ j.val
  let hi : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ r.val < j.val),
    d j * base ^ (j.val - (r.val + 1))
  have hsplit : ∑ j : Fin m, d j * base ^ j.val =
      lo + (d r + base * hi) * base ^ r.val := by
    have hpart : (Finset.univ : Finset (Fin m)) =
        Finset.univ.filter (fun j : Fin m ↦ j.val < r.val) ∪
        ({r} ∪ Finset.univ.filter (fun j : Fin m ↦ r.val < j.val)) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy j.val r.val with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)
    have hdisj1 : Disjoint (Finset.univ.filter (fun j : Fin m ↦ j.val < r.val))
        ({r} ∪ Finset.univ.filter (fun j : Fin m ↦ r.val < j.val)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton] at hj1 hj2
      rcases hj2 with rfl | hj2 <;> omega
    have hdisj2 : Disjoint ({r} : Finset (Fin m))
        (Finset.univ.filter (fun j : Fin m ↦ r.val < j.val)) := by
      rw [Finset.disjoint_singleton_left]
      simp
    have hhi : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ r.val < j.val), d j * base ^ j.val =
        base * hi * base ^ r.val := by
      dsimp only [hi]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjgt : r.val < j.val := (Finset.mem_filter.mp hj).2
      have hexp : j.val = (j.val - (r.val + 1)) + 1 + r.val := by omega
      conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
      ring
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, hhi]
    ring
  have hlo : lo < base ^ r.val := by
    let d' : Fin r.val → ℕ := fun j ↦ d ⟨j.val, lt_trans j.isLt r.isLt⟩
    have hlo_eq : lo = ∑ j : Fin r.val, d' j * base ^ j.val := by
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
        (fun j _ ↦ ⟨⟨j.val, lt_trans j.isLt r.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hlo_eq]
    exact sum_digits_lt_pow d' fun j ↦ hd _
  have hpow_pos : 0 < base ^ r.val := pow_pos hbase r.val
  rw [hsplit, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd r)]

theorem encodeBox_lt {m : ℕ} (B : ℕ) {v : Fin m → ℤ} (hv : ∀ r, |v r| ≤ (B : ℤ)) :
    encodeBox B v < (2 * B + 1) ^ m := by
  refine sum_digits_lt_pow (fun r ↦ (v r + (B : ℤ)).toNat) fun r ↦ ?_
  have h := abs_le.mp (hv r)
  omega

theorem decodeBox_encodeBox {m : ℕ} (B : ℕ) {v : Fin m → ℤ} (hv : ∀ r, |v r| ≤ (B : ℤ)) :
    decodeBox m B (encodeBox B v) = v := by
  ext r
  unfold decodeBox encodeBox
  have hd : ∀ j : Fin m, (v j + (B : ℤ)).toNat < 2 * B + 1 := by
    intro j
    have h := abs_le.mp (hv j)
    omega
  rw [sum_digits_div_mod (by omega) (fun j ↦ (v j + (B : ℤ)).toNat) hd r]
  have h := abs_le.mp (hv r)
  omega

theorem abs_decodeBox_le (m B idx : ℕ) (r : Fin m) :
    |decodeBox m B idx r| ≤ (B : ℤ) := by
  unfold decodeBox
  have hlt : (idx / (2 * B + 1) ^ r.val) % (2 * B + 1) < 2 * B + 1 :=
    Nat.mod_lt _ (by omega)
  rw [abs_le]
  omega

/-- Candidate vector `z • e_i` for column `i` in the base case `s = 1` of Algorithm 1. -/
@[expose] def baseColCandidate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (σ : ℕ) (i : Fin n) : Option (Fin n → ℕ) :=
  match (List.finRange m).find? (fun r ↦ decide (A r i ≠ 0)) with
  | none => none
  | some r =>
    if b r % A r i = 0 ∧ 0 ≤ b r / A r i then
      let z := (b r / A r i).toNat
      if z ≤ σ ∧ ∀ r' : Fin m, A r' i * (z : ℤ) = b r' then
        some fun j ↦ if j = i then z else 0
      else none
    else none

/-- Match characterization of `baseColCandidate`. -/
theorem baseColCandidate_eq_match {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (σ : ℕ) (i : Fin n) :
    baseColCandidate A b σ i =
      match (List.finRange m).find? (fun r ↦ decide (A r i ≠ 0)) with
      | none => none
      | some r =>
        if b r % A r i = 0 ∧ 0 ≤ b r / A r i then
          let z := (b r / A r i).toNat
          if z ≤ σ ∧ ∀ r' : Fin m, A r' i * (z : ℤ) = b r' then
            some fun j ↦ if j = i then z else 0
          else none
        else none := rfl

/-- Base case `s ≤ 1` of Algorithm 1 (`main.tex:699-700, 718-726`), using `‖x‖₀ ≤ s` and
`‖x‖₁ ≤ σ`. -/
@[expose] def branchBase {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) (σ s : ℕ) : Option (Fin n → ℕ) :=
  let zeroCand : Option (Fin n → ℕ) := if b = 0 then some 0 else none
  if s = 0 then zeroCand
  else (List.finRange n).foldl (fun acc i ↦ pickBest c acc (baseColCandidate A b σ i)) zeroCand

/-- Fold characterization of `branchBase`. -/
theorem branchBase_eq_fold {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) (σ s : ℕ) :
    branchBase A b c σ s =
      let zeroCand : Option (Fin n → ℕ) := if b = 0 then some 0 else none
      if s = 0 then zeroCand
      else (List.finRange n).foldl
        (fun acc i ↦ pickBest c acc (baseColCandidate A b σ i)) zeroCand := rfl

theorem baseColCandidate_sound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {σ : ℕ} {i : Fin n} {x : Fin n → ℕ} (h : baseColCandidate A b σ i = some x) :
    IsFeasible A b x ∧ l1Norm x ≤ σ ∧ l0Norm x ≤ 1 := by
  unfold baseColCandidate at h
  cases hfind : (List.finRange m).find? (fun r ↦ decide (A r i ≠ 0)) with
  | none =>
    rw [hfind] at h
    cases h
  | some r =>
    rw [hfind] at h
    dsimp only at h
    split_ifs at h with hdiv hchk
    · injection h with hx
      subst hx
      refine ⟨?_, ?_, ?_⟩
      · ext r'
        rw [mulVec, dotProduct]
        have hsum : ∑ j : Fin n, A r' j * (if j = i then ((b r / A r i).toNat : ℤ) else 0) =
            A r' i * ((b r / A r i).toNat : ℤ) := by
          simp [mul_ite]
        simpa [toIntVec_apply] using hsum.trans (hchk.2 r')
      · simp [l1Norm_eq_sum, hchk.1]
      · rw [l0Norm_eq_card_support]
        have hsub : support (fun j : Fin n ↦ if j = i then (b r / A r i).toNat else 0) ⊆ {i} := by
          intro j hj
          rw [mem_support_iff] at hj
          rw [Finset.mem_singleton]
          by_contra hji
          simp [hji] at hj
        exact (Finset.card_le_card hsub).trans (by simp)

theorem branchBase_sound {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {c : Fin n → ℤ} {σ s : ℕ} {x : Fin n → ℕ} (h : branchBase A b c σ s = some x) :
    IsFeasible A b x ∧ l1Norm x ≤ σ ∧ l0Norm x ≤ s := by
  unfold branchBase at h
  have hzero : ∀ z, (if b = 0 then some (0 : Fin n → ℕ) else none) = some z →
      IsFeasible A b z ∧ l1Norm z ≤ σ ∧ l0Norm z ≤ s := by
    intro z hz
    split_ifs at hz with hb0
    · injection hz with hz
      subst hz
      refine ⟨?_, ?_, ?_⟩
      · simp [isFeasible_iff, hb0]
      · simp [l1Norm_eq_sum]
      · simp [l0Norm_zero]
  by_cases hs0 : s = 0
  · simp only [hs0, ↓reduceIte] at h
    exact hzero x h
  · simp only [hs0, ↓reduceIte] at h
    have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hfold : ∀ (l : List (Fin n)) (init : Option (Fin n → ℕ)),
        (∀ z, init = some z → IsFeasible A b z ∧ l1Norm z ≤ σ ∧ l0Norm z ≤ s) →
        ∀ z, l.foldl (fun acc i ↦ pickBest c acc (baseColCandidate A b σ i)) init = some z →
          IsFeasible A b z ∧ l1Norm z ≤ σ ∧ l0Norm z ≤ s := by
      intro l
      induction l with
      | nil => intro init hinit z hz; exact hinit z hz
      | cons i tl ih =>
        intro init hinit z hz
        apply ih (pickBest c init (baseColCandidate A b σ i)) ?_ z hz
        intro w hw
        rcases pickBest_mem c init (baseColCandidate A b σ i) hw with h1 | h2
        · exact hinit w h1
        · obtain ⟨hf, hl1, hl0⟩ := baseColCandidate_sound h2
          exact ⟨hf, hl1, le_trans hl0 hs1⟩
    exact hfold (List.finRange n) _ hzero x h

theorem branchBase_eq_some_of_isLexMinOptimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {c : Fin n → ℤ} {σ s : ℕ} {x : Fin n → ℕ}
    (hx : IsLexMinOptimal A b c x) (hl1 : l1Norm x ≤ σ) (hl0 : l0Norm x ≤ s) (hs : s ≤ 1) :
    branchBase A b c σ s = some x := by
  have hzero_feas : ∀ z, (if b = 0 then some (0 : Fin n → ℕ) else none) = some z →
      IsFeasible A b z := by
    intro z hz
    split_ifs at hz with hb0
    · injection hz with hz; subst hz; simp [isFeasible_iff, hb0]
  have hx0_or_1 : x = 0 ∨ ∃ i : Fin n, ∀ j : Fin n, j ≠ i → x j = 0 := by
    by_cases hcard : (support x).card = 0
    · left
      ext j
      by_contra hne
      have hmem : j ∈ support x := mem_support_iff.mpr hne
      have hpos : 0 < (support x).card := Finset.card_pos.mpr ⟨j, hmem⟩
      omega
    · right
      have hcard1 : (support x).card = 1 := by rw [l0Norm_eq_card_support] at hl0; omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard1
      refine ⟨i, fun j hji ↦ ?_⟩
      by_contra hne
      have hmem : j ∈ support x := mem_support_iff.mpr hne
      rw [hi, Finset.mem_singleton] at hmem
      exact hji hmem
  by_cases hs0 : s = 0
  · subst hs0
    have hcard0 : (support x).card = 0 := Nat.eq_zero_of_le_zero hl0
    have hx0 : x = 0 := by
      ext j
      by_contra hne
      have hpos : 0 < (support x).card := Finset.card_pos.mpr ⟨j, mem_support_iff.mpr hne⟩
      omega
    have hb0 : b = 0 := by
      rw [← hx.1.1, hx0]; simp
    simp [branchBase, hb0, hx0]
  · unfold branchBase
    simp only [hs0, ↓reduceIte]
    have hfold_pres : ∀ (l : List (Fin n)) (init : Option (Fin n → ℕ)),
        (∀ z, init = some z → IsFeasible A b z) →
        (init = some x ∨ ∃ i ∈ l, baseColCandidate A b σ i = some x) →
        l.foldl (fun acc i ↦ pickBest c acc (baseColCandidate A b σ i)) init = some x := by
      intro l
      induction l with
      | nil =>
        intro init _ hmem
        rcases hmem with h1 | ⟨_, h2, _⟩
        · exact h1
        · cases h2
      | cons i tl ih =>
        intro init hinit hmem
        have hstep_feas : ∀ z, pickBest c init (baseColCandidate A b σ i) = some z →
            IsFeasible A b z := by
          intro z hz
          rcases pickBest_mem c init (baseColCandidate A b σ i) hz with h1 | h2
          · exact hinit z h1
          · exact (baseColCandidate_sound h2).1
        rcases hmem with hinit_x | ⟨j, hj, hcand_j⟩
        · apply ih _ hstep_feas (Or.inl ?_)
          exact pickBest_eq_some_of_isLexMinOptimal hx hinit
            (fun z hz ↦ (baseColCandidate_sound hz).1) (Or.inl hinit_x)
        · simp only [List.mem_cons] at hj
          rcases hj with rfl | hj_tl
          · apply ih _ hstep_feas (Or.inl ?_)
            exact pickBest_eq_some_of_isLexMinOptimal hx hinit
              (fun z hz ↦ (baseColCandidate_sound hz).1) (Or.inr hcand_j)
          · exact ih _ hstep_feas (Or.inr ⟨j, hj_tl, hcand_j⟩)
    apply hfold_pres (List.finRange n) _ hzero_feas
    rcases hx0_or_1 with rfl | ⟨i, hi⟩
    · left
      have hb0 : b = 0 := by rw [← hx.1.1]; simp
      simp [hb0]
    · by_cases hcol0 : ∀ r : Fin m, A r i = 0
      · left
        have hb0 : b = 0 := by
          rw [← hx.1.1]
          ext r
          rw [mulVec, dotProduct]
          have hterm : ∀ j : Fin n, A r j * (x j : ℤ) = 0 := by
            intro j
            by_cases hji : j = i
            · subst hji; simp [hcol0 r]
            · simp [hi j hji]
          exact Finset.sum_eq_zero fun j _ ↦ hterm j
        have hx_eq0 : x = 0 := by
          have h0feas : IsFeasible A b 0 := by simp [isFeasible_iff, hb0]
          have h0cost : objVal c 0 = 0 := objVal_zero c
          have hx_ge0 : 0 ≤ objVal c x := by
            by_contra hneg
            push Not at hneg
            have h2feas : IsFeasible A b (x + x) := by
              rw [isFeasible_iff, toIntVec_add, mulVec_add, hx.1.1, hb0, add_zero]
            have hle := hx.1.2 (x + x) h2feas
            rw [objVal_add] at hle
            linarith
          have h0opt : IsOptimal A b c 0 := by
            refine ⟨h0feas, fun y hy ↦ ?_⟩
            have hle := hx.1.2 y hy
            linarith
          have hlex1 : lexLE x 0 := hx.2 0 h0opt
          exact lexLE_antisymm hlex1 (lexLE_zero x)
        simp [hb0, hx_eq0]
      · right
        push Not at hcol0
        refine ⟨i, List.mem_finRange i, ?_⟩
        unfold baseColCandidate
        have hfind_ne : ((List.finRange m).find? (fun r ↦ decide (A r i ≠ 0))).isSome := by
          rw [List.find?_isSome]
          rcases hcol0 with ⟨r, hr⟩
          exact ⟨r, List.mem_finRange r, by simp [hr]⟩
        cases hfind : (List.finRange m).find? (fun r ↦ decide (A r i ≠ 0)) with
        | none =>
          rw [hfind] at hfind_ne
          simp at hfind_ne
        | some r =>
          have hAri : A r i ≠ 0 := by
            have := List.find?_some hfind
            simpa using this
          have hbr : ∀ r' : Fin m, A r' i * (x i : ℤ) = b r' := by
            intro r'
            have hAx := congrFun hx.1.1 r'
            rw [mulVec, dotProduct] at hAx
            have hsum : ∑ j : Fin n, A r' j * (x j : ℤ) = A r' i * (x i : ℤ) := by
              rw [Finset.sum_eq_single i]
              · intro j _ hji; simp [hi j hji]
              · intro habs; exact (habs (Finset.mem_univ i)).elim
            simpa [toIntVec_apply, hsum] using hAx
          have hdiv : b r % A r i = 0 ∧ 0 ≤ b r / A r i := by
            rw [← hbr r, Int.mul_emod_right, Int.mul_ediv_cancel_left _ hAri]
            exact ⟨rfl, Int.natCast_nonneg _⟩
          have hz_eq : (b r / A r i).toNat = x i := by
            rw [← hbr r, Int.mul_ediv_cancel_left _ hAri, Int.toNat_natCast]
          have hxi_le : x i ≤ σ := by
            have : x i ≤ l1Norm x :=
              Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            omega
          have hchk : (b r / A r i).toNat ≤ σ ∧
              ∀ r' : Fin m, A r' i * ((b r / A r i).toNat : ℤ) = b r' := by
            rw [hz_eq]
            exact ⟨hxi_le, hbr⟩
          dsimp only
          simp only [hdiv, hchk, and_self, implies_true, ↓reduceIte]
          apply congrArg Option.some
          ext j
          by_cases hji : j = i
          · subst hji; simp [hz_eq]
          · simp [hji, hi j hji]

/-- **Formalization Note counterexample (`main.tex:700`)**: If the base case `s ≤ 1` of
Algorithm 1 enforces strict support equality `‖x‖₀ = s` instead of `‖x‖₀ ≤ s`, then at `s = 2`
(where `⌊s/2⌋ = ⌈s/2⌉ = 1`) no pair `(x_ℓ, x_r)` with `‖x_ℓ‖₀ = 1` and `‖x_r‖₀ = 1` can sum to
either the all-zero solution `0` or a unit vector `e₀`, even though both are unique
lexicographically minimal optimal solutions of valid bounded feasible ILPs with `‖x*‖₀ ≤ 2`. -/
theorem strict_support_base_case_counterexample :
    (∀ xL xR : Fin 1 → ℕ, l0Norm xL = 1 → l0Norm xR = 1 → xL + xR ≠ 0) ∧
    (∀ xL xR : Fin 1 → ℕ, l0Norm xL = 1 → l0Norm xR = 1 → xL + xR ≠ (fun _ ↦ 1)) := by
  constructor
  · intro xL xR hL _ hsum
    have hpos : 0 < xL 0 := by
      by_contra h0
      have h0' : xL 0 = 0 := by omega
      have : support xL = ∅ := by
        ext j; fin_cases j; simp [mem_support_iff, h0']
      rw [l0Norm_eq_card_support, this] at hL
      simp at hL
    have h0 := congrFun hsum 0
    simp only [Pi.add_apply, Pi.zero_apply] at h0
    omega
  · intro xL xR hL hR hsum
    have hposL : 0 < xL 0 := by
      by_contra h0
      have h0' : xL 0 = 0 := by omega
      have : support xL = ∅ := by
        ext j; fin_cases j; simp [mem_support_iff, h0']
      rw [l0Norm_eq_card_support, this] at hL
      simp at hL
    have hposR : 0 < xR 0 := by
      by_contra h0
      have h0' : xR 0 = 0 := by omega
      have : support xR = ∅ := by
        ext j; fin_cases j; simp [mem_support_iff, h0']
      rw [l0Norm_eq_card_support, this] at hR
      simp at hR
    have h0 := congrFun hsum 0
    simp only [Pi.add_apply] at h0
    omega

/-- **Algorithm 1 (`alg:main`, `main.tex:696-714`)**: recursive support-splitting branching
algorithm returning a feasible solution with `‖x‖₁ ≤ σ` and `‖x‖₀ ≤ s`, guaranteed to return the
unique lexicographically minimal optimal solution under the promise `‖x*‖₁ ≤ σ` and `‖x*‖₀ ≤ s`. -/
@[expose] def branchAlg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) (σ Δ s : ℕ) : Option (Fin n → ℕ) :=
  if s ≤ 1 then
    branchBase A b c σ s
  else
    let B := σ * Δ
    let count := (2 * B + 1) ^ m
    (List.range count).foldl (fun best idx ↦
      let bL := decodeBox m B idx
      match branchAlg A bL c σ Δ (s / 2), branchAlg A (b - bL) c σ Δ ((s + 1) / 2) with
      | some xL, some xR =>
        if l1Norm (xL + xR) ≤ σ then pickBest c best (some (xL + xR)) else best
      | _, _ => best) none
termination_by s
decreasing_by
  · omega
  · omega

/-- Base-case unfolding equation for `branchAlg` when `s ≤ 1`. -/
theorem branchAlg_of_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) (σ Δ s : ℕ) (hs : s ≤ 1) :
    branchAlg A b c σ Δ s = branchBase A b c σ s := by
  conv_lhs => rw [branchAlg]
  simp only [hs, ↓reduceIte]

/-- Recursive unfolding equation for `branchAlg` when `¬ s ≤ 1`. -/
theorem branchAlg_of_not_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) (σ Δ s : ℕ) (hs : ¬ s ≤ 1) :
    branchAlg A b c σ Δ s =
      (List.range ((2 * (σ * Δ) + 1) ^ m)).foldl (fun best idx ↦
        let bL := decodeBox m (σ * Δ) idx
        match branchAlg A bL c σ Δ (s / 2), branchAlg A (b - bL) c σ Δ ((s + 1) / 2) with
        | some xL, some xR =>
          if l1Norm (xL + xR) ≤ σ then pickBest c best (some (xL + xR)) else best
        | _, _ => best) none := by
  conv_lhs => rw [branchAlg]
  simp only [hs, ↓reduceIte]

/-- Every non-`none` output of `branchAlg` is a feasible solution satisfying `‖x‖₁ ≤ σ` and
`‖x‖₀ ≤ s`. -/
theorem branchAlg_sound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (c : Fin n → ℤ) (σ Δ s : ℕ) :
    ∀ x, branchAlg A b c σ Δ s = some x → IsFeasible A b x ∧ l1Norm x ≤ σ ∧ l0Norm x ≤ s := by
  induction s using Nat.strong_induction_on generalizing b with
  | _ s ih =>
    intro x hx
    rw [branchAlg] at hx
    split_ifs at hx with hs
    · exact branchBase_sound hx
    · have hsL : s / 2 < s := by omega
      have hsR : (s + 1) / 2 < s := by omega
      have hsum_s : s / 2 + (s + 1) / 2 = s := by omega
      let step : Option (Fin n → ℕ) → ℕ → Option (Fin n → ℕ) := fun best idx ↦
        let bL := decodeBox m (σ * Δ) idx
        match branchAlg A bL c σ Δ (s / 2), branchAlg A (b - bL) c σ Δ ((s + 1) / 2) with
        | some xL, some xR =>
          if l1Norm (xL + xR) ≤ σ then pickBest c best (some (xL + xR)) else best
        | _, _ => best
      have hfold : ∀ (l : List ℕ) (init : Option (Fin n → ℕ)),
          (∀ z, init = some z → IsFeasible A b z ∧ l1Norm z ≤ σ ∧ l0Norm z ≤ s) →
          ∀ z, l.foldl step init = some z → IsFeasible A b z ∧ l1Norm z ≤ σ ∧ l0Norm z ≤ s := by
        intro l
        induction l with
        | nil => intro init hinit z hz; exact hinit z hz
        | cons idx tl ihtl =>
          intro init hinit z hz
          apply ihtl (step init idx) ?_ z hz
          intro w hw
          dsimp only [step] at hw
          cases hL : branchAlg A (decodeBox m (σ * Δ) idx) c σ Δ (s / 2) with
          | none =>
            simp only [hL] at hw
            exact hinit w hw
          | some xL =>
            cases hR : branchAlg A (b - decodeBox m (σ * Δ) idx) c σ Δ ((s + 1) / 2) with
            | none =>
              simp only [hL, hR] at hw
              exact hinit w hw
            | some xR =>
              simp only [hL, hR] at hw
              split_ifs at hw with hl1
              · rcases pickBest_mem c init (some (xL + xR)) hw with h1 | h2
                · exact hinit w h1
                · injection h2 with hw_eq
                  subst hw_eq
                  obtain ⟨hfL, _, hl0L⟩ := ih (s / 2) hsL _ xL hL
                  obtain ⟨hfR, _, hl0R⟩ := ih ((s + 1) / 2) hsR _ xR hR
                  refine ⟨?_, hl1, ?_⟩
                  · rw [isFeasible_iff, toIntVec_add, mulVec_add, hfL, hfR]
                    ext r; simp
                  · exact (l0Norm_add_le xL xR).trans (by omega)
              · exact hinit w hw
      exact hfold (List.range ((2 * (σ * Δ) + 1) ^ m)) none (fun _ h ↦ by cases h) x hx

private lemma exists_support_split {n : ℕ} (x : Fin n → ℕ) :
    ∃ xL xR : Fin n → ℕ,
      xL + xR = x ∧
      l0Norm xL = l0Norm x / 2 ∧
      l0Norm xR = (l0Norm x + 1) / 2 := by
  classical
  let S := support x
  let l : List (Fin n) := S.toList
  have hl_len : l.length = l0Norm x := Finset.length_toList S
  have hl_nodup : l.Nodup := Finset.nodup_toList S
  let lL := l.take (l0Norm x / 2)
  let lR := l.drop (l0Norm x / 2)
  let SL : Finset (Fin n) := lL.toFinset
  let SR : Finset (Fin n) := lR.toFinset
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_left]
    intro j hjL hjR
    have h1 : j ∈ lL := List.mem_toFinset.mp hjL
    have h2 : j ∈ lR := List.mem_toFinset.mp hjR
    have hnd : (lL ++ lR).Nodup := by simpa [lL, lR] using hl_nodup
    exact (List.nodup_append.mp hnd).2.2 j h1 j h2 rfl
  have hunion : SL ∪ SR = S := by
    ext j
    simp only [Finset.mem_union, SL, SR, List.mem_toFinset, lL, lR]
    rw [← List.mem_append, List.take_append_drop]
    exact Finset.mem_toList
  have hcardL : SL.card = l0Norm x / 2 := by
    rw [List.toFinset_card_of_nodup (hl_nodup.take)]
    simp only [List.length_take, hl_len]
    omega
  have hcardR : SR.card = (l0Norm x + 1) / 2 := by
    rw [List.toFinset_card_of_nodup (hl_nodup.drop)]
    simp only [List.length_drop, hl_len]
    omega
  let xL : Fin n → ℕ := fun j ↦ if j ∈ SL then x j else 0
  let xR : Fin n → ℕ := fun j ↦ if j ∈ SR then x j else 0
  refine ⟨xL, xR, ?_, ?_, ?_⟩
  · ext j
    simp only [Pi.add_apply, xL, xR]
    by_cases hjL : j ∈ SL
    · have hjR : j ∉ SR := Finset.disjoint_left.mp hdisj hjL
      simp [hjL, hjR]
    · by_cases hjR : j ∈ SR
      · simp [hjL, hjR]
      · have hjS : j ∉ S := by
          rw [← hunion, Finset.mem_union]; tauto
        have hxj0 : x j = 0 := by
          by_contra hne
          exact hjS (mem_support_iff.mpr hne)
        simp [hjL, hjR, hxj0]
  · have hsuppL : support xL = SL := by
      ext j
      simp only [mem_support_iff, xL]
      constructor
      · intro h
        by_contra hjL
        simp [hjL] at h
      · intro hjL
        have hjS : j ∈ S := by rw [← hunion]; exact Finset.mem_union_left _ hjL
        simp [hjL, mem_support_iff.mp hjS]
    rw [l0Norm_eq_card_support, hsuppL, hcardL]
  · have hsuppR : support xR = SR := by
      ext j
      simp only [mem_support_iff, xR]
      constructor
      · intro h
        by_contra hjR
        simp [hjR] at h
      · intro hjR
        have hjS : j ∈ S := by rw [← hunion]; exact Finset.mem_union_right _ hjR
        simp [hjR, mem_support_iff.mp hjS]
    rw [l0Norm_eq_card_support, hsuppR, hcardR]

private lemma isLexMinOptimal_of_add {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {c : Fin n → ℤ} {xL xR : Fin n → ℕ}
    (hx : IsLexMinOptimal A b c (xL + xR)) :
    IsLexMinOptimal A (A *ᵥ toIntVec xL) c xL ∧
    IsLexMinOptimal A (b - A *ᵥ toIntVec xL) c xR := by
  have hsum_b : A *ᵥ toIntVec xL + A *ᵥ toIntVec xR = b := by
    rw [← mulVec_add, ← toIntVec_add, hx.1.1]
  have hbR : A *ᵥ toIntVec xR = b - A *ᵥ toIntVec xL := by
    ext r
    have hr := congrFun hsum_b r
    simp only [Pi.add_apply, Pi.sub_apply] at hr ⊢
    linarith
  have hL : IsLexMinOptimal A (A *ᵥ toIntVec xL) c xL := by
    have hoptL : IsOptimal A (A *ᵥ toIntVec xL) c xL := by
      refine ⟨rfl, fun y hy ↦ ?_⟩
      have hfeas : IsFeasible A b (y + xR) := by
        rw [isFeasible_iff, toIntVec_add, mulVec_add, hy, hsum_b]
      have hle := hx.1.2 (y + xR) hfeas
      rw [objVal_add, objVal_add] at hle
      linarith
    refine ⟨hoptL, fun y hy ↦ ?_⟩
    have hcost : objVal c y = objVal c xL := le_antisymm (hy.2 xL rfl) (hoptL.2 y hy.1)
    have hy_opt : IsOptimal A b c (y + xR) := by
      refine ⟨by rw [isFeasible_iff, toIntVec_add, mulVec_add, hy.1, hsum_b], fun w hw ↦ ?_⟩
      rw [objVal_add, hcost, ← objVal_add]
      exact hx.1.2 w hw
    exact (lexLE_add_right xL y xR).mp (hx.2 (y + xR) hy_opt)
  have hR : IsLexMinOptimal A (b - A *ᵥ toIntVec xL) c xR := by
    have hoptR : IsOptimal A (b - A *ᵥ toIntVec xL) c xR := by
      refine ⟨hbR, fun y hy ↦ ?_⟩
      have hfeas : IsFeasible A b (xL + y) := by
        rw [isFeasible_iff, toIntVec_add, mulVec_add, hy]
        ext r; simp
      have hle := hx.1.2 (xL + y) hfeas
      rw [objVal_add, objVal_add] at hle
      linarith
    refine ⟨hoptR, fun y hy ↦ ?_⟩
    have hcost : objVal c y = objVal c xR := le_antisymm (hy.2 xR hbR) (hoptR.2 y hy.1)
    have hy_opt : IsOptimal A b c (xL + y) := by
      refine ⟨by rw [isFeasible_iff, toIntVec_add, mulVec_add, hy.1]; ext r; simp, fun w hw ↦ ?_⟩
      rw [objVal_add, hcost, ← objVal_add]
      exact hx.1.2 w hw
    have hle := hx.2 (xL + y) hy_opt
    rw [add_comm xL xR, add_comm xL y] at hle
    exact (lexLE_add_right xR y xL).mp hle
  exact ⟨hL, hR⟩

/-- **Correctness of Lemma 5 (`lem:simple`, `main.tex:681-688`)**: if `(A, b, c)` is bounded and
feasible with `‖A‖_∞ ≤ Δ` and lexicographically minimal optimal solution `x*` satisfying
`‖x*‖₁ ≤ σ` and `‖x*‖₀ ≤ s`, then `branchAlg A b c σ Δ s = some x*`. -/
theorem branchAlg_eq_some_of_isLexMinOptimal {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {c : Fin n → ℤ} {σ s : ℕ} {x : Fin n → ℕ}
    (hA : InfNormLe A Δ) (hx : IsLexMinOptimal A b c x)
    (hl1 : l1Norm x ≤ σ) (hl0 : l0Norm x ≤ s) :
    branchAlg A b c σ Δ s = some x := by
  induction s using Nat.strong_induction_on generalizing b x with
  | _ s ih =>
    rw [branchAlg]
    split_ifs with hs
    · exact branchBase_eq_some_of_isLexMinOptimal hx hl1 hl0 hs
    · have hsL : s / 2 < s := by omega
      have hsR : (s + 1) / 2 < s := by omega
      obtain ⟨xL, xR, hsum, hl0L, hl0R⟩ := exists_support_split x
      have hx_add : IsLexMinOptimal A b c (xL + xR) := hsum.symm ▸ hx
      obtain ⟨hxL, hxR⟩ := isLexMinOptimal_of_add hx_add
      have hl1L : l1Norm xL ≤ σ := by
        have := l1Norm_add xL xR
        rw [hsum] at this
        omega
      have hl1R : l1Norm xR ≤ σ := by
        have := l1Norm_add xL xR
        rw [hsum] at this
        omega
      have hl0L_le : l0Norm xL ≤ s / 2 := by rw [hl0L]; exact Nat.div_le_div_right hl0
      have hl0R_le : l0Norm xR ≤ (s + 1) / 2 := by
        rw [hl0R]; exact Nat.div_le_div_right (Nat.add_le_add_right hl0 1)
      let bL := A *ᵥ toIntVec xL
      have hbL_bound : ∀ r : Fin m, |bL r| ≤ ((σ * Δ : ℕ) : ℤ) := by
        intro r
        have h1 := abs_mulVec_le_l1Norm_mul hA xL r
        have h2 : (l1Norm xL : ℤ) * (Δ : ℤ) ≤ (σ : ℤ) * (Δ : ℤ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hl1L) (Int.natCast_nonneg _)
        simpa [Nat.cast_mul] using le_trans h1 h2
      let idxStar := encodeBox (σ * Δ) bL
      have hidxStar_lt : idxStar < (2 * (σ * Δ) + 1) ^ m := encodeBox_lt (σ * Δ) hbL_bound
      have hdecStar : decodeBox m (σ * Δ) idxStar = bL := decodeBox_encodeBox (σ * Δ) hbL_bound
      have hrecL : branchAlg A bL c σ Δ (s / 2) = some xL :=
        ih (s / 2) hsL hxL hl1L hl0L_le
      have hrecR : branchAlg A (b - bL) c σ Δ ((s + 1) / 2) = some xR :=
        ih ((s + 1) / 2) hsR hxR hl1R hl0R_le
      let step : Option (Fin n → ℕ) → ℕ → Option (Fin n → ℕ) := fun best idx ↦
        let b' := decodeBox m (σ * Δ) idx
        match branchAlg A b' c σ Δ (s / 2), branchAlg A (b - b') c σ Δ ((s + 1) / 2) with
        | some u, some v =>
          if l1Norm (u + v) ≤ σ then pickBest c best (some (u + v)) else best
        | _, _ => best
      have hstep_feas : ∀ best idx z,
          (∀ w, best = some w → IsFeasible A b w) →
          step best idx = some z → IsFeasible A b z := by
        intro best idx z hbest hz
        dsimp only [step] at hz
        cases h1 : branchAlg A (decodeBox m (σ * Δ) idx) c σ Δ (s / 2) with
        | none => simp only [h1] at hz; exact hbest z hz
        | some u =>
          cases h2 : branchAlg A (b - decodeBox m (σ * Δ) idx) c σ Δ ((s + 1) / 2) with
          | none => simp only [h1, h2] at hz; exact hbest z hz
          | some v =>
            simp only [h1, h2] at hz
            split_ifs at hz
            · rcases pickBest_mem c best (some (u + v)) hz with ha | hb
              · exact hbest z ha
              · injection hb with hzeq; subst hzeq
                have hfu := (branchAlg_sound A _ c σ Δ (s / 2) u h1).1
                have hfv := (branchAlg_sound A _ c σ Δ ((s + 1) / 2) v h2).1
                rw [isFeasible_iff, toIntVec_add, mulVec_add, hfu, hfv]
                ext r; simp
            · exact hbest z hz
      have hstep_pres : ∀ best idx,
          (∀ w, best = some w → IsFeasible A b w) →
          (best = some x ∨ idx = idxStar) →
          step best idx = some x := by
        intro best idx hbest hmem
        rcases hmem with rfl | rfl
        · dsimp only [step]
          cases h1 : branchAlg A (decodeBox m (σ * Δ) idx) c σ Δ (s / 2) with
          | none => rfl
          | some u =>
            cases h2 : branchAlg A (b - decodeBox m (σ * Δ) idx) c σ Δ ((s + 1) / 2) with
            | none => rfl
            | some v =>
              dsimp only
              split_ifs
              · refine pickBest_eq_some_of_isLexMinOptimal hx hbest ?_ (Or.inl rfl)
                intro w hw
                injection hw with hw; subst hw
                have hfu := (branchAlg_sound A _ c σ Δ (s / 2) u h1).1
                have hfv := (branchAlg_sound A _ c σ Δ ((s + 1) / 2) v h2).1
                rw [isFeasible_iff, toIntVec_add, mulVec_add, hfu, hfv]
                ext r; simp
              · rfl
        · dsimp only [step]
          rw [hdecStar, hrecL, hrecR]
          dsimp only
          rw [hsum]
          simp only [hl1, ↓reduceIte]
          exact pickBest_eq_some_of_isLexMinOptimal hx hbest
            (fun w hw ↦ by injection hw with hw; subst hw; exact hx.1.1) (Or.inr rfl)
      have hfold : ∀ (l : List ℕ) (init : Option (Fin n → ℕ)),
          (∀ w, init = some w → IsFeasible A b w) →
          (init = some x ∨ idxStar ∈ l) →
          l.foldl step init = some x := by
        intro l
        induction l with
        | nil =>
          intro init _ hmem
          rcases hmem with h1 | h2
          · exact h1
          · cases h2
        | cons idx tl ihtl =>
          intro init hinit hmem
          have hinit' : ∀ z, step init idx = some z → IsFeasible A b z :=
            fun z hz ↦ hstep_feas init idx z hinit hz
          rcases hmem with rfl | hmem_cons
          · exact ihtl (step (some x) idx) hinit'
              (Or.inl (hstep_pres (some x) idx hinit (Or.inl rfl)))
          · simp only [List.mem_cons] at hmem_cons
            rcases hmem_cons with rfl | htl
            · exact ihtl (step init idxStar) hinit'
                (Or.inl (hstep_pres init idxStar hinit (Or.inr rfl)))
            · exact ihtl (step init idx) hinit' (Or.inr htl)
      exact hfold (List.range ((2 * (σ * Δ) + 1) ^ m)) none (fun _ h ↦ by cases h)
        (Or.inr (List.mem_range.mpr hidxStar_lt))

/-- Specialization of `branchAlg_eq_some_of_isLexMinOptimal` at `s = gammaUpper m Δ`, discharging
the support bound automatically via Theorem 3 (`caratheodory_lexMinOptimal`). -/
theorem branchAlg_gamma_correct {m n Δ : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} {c : Fin n → ℤ} {σ : ℕ} {x : Fin n → ℕ}
    (hΔ : 1 ≤ Δ) (hA : InfNormLe A Δ) (hx : IsLexMinOptimal A b c x) (hl1 : l1Norm x ≤ σ) :
    branchAlg A b c σ Δ (gammaUpper m Δ) = some x := by
  have hcar : (l0Norm x : ℝ) ≤ gammaReal m Δ :=
    le_gammaReal_of_two_pow_le hΔ (two_pow_l0Norm_le_of_isLexMinOptimal hA hx)
  have hle_r : (l0Norm x : ℝ) ≤ (gammaUpper m Δ : ℝ) :=
    le_trans hcar (gammaReal_le_gammaUpper m Δ hΔ)
  have hl0 : l0Norm x ≤ gammaUpper m Δ := by exact_mod_cast hle_r
  exact branchAlg_eq_some_of_isLexMinOptimal hA hx hl1 hl0

/-- Recursion depth of `branchAlg` starting from support bound `s`. -/
@[expose] def branchDepth (s : ℕ) : ℕ :=
  if s ≤ 1 then 0 else branchDepth ((s + 1) / 2) + 1
termination_by s
decreasing_by omega

/-- Recursive step equation for `branchDepth` when `¬ s ≤ 1`. -/
theorem branchDepth_of_not_le_one {s : ℕ} (hs : ¬ s ≤ 1) :
    branchDepth s = branchDepth ((s + 1) / 2) + 1 := by
  conv_lhs => rw [branchDepth]
  simp only [hs, ↓reduceIte]

theorem branchDepth_mono : Monotone branchDepth := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    by_cases ha : a ≤ 1
    · conv_lhs => rw [branchDepth]
      simp only [ha, ↓reduceIte]
      exact Nat.zero_le _
    · have hb : ¬ b ≤ 1 := by omega
      conv_lhs => rw [branchDepth]
      conv_rhs => rw [branchDepth]
      simp only [ha, hb, ↓reduceIte]
      exact Nat.add_le_add_right (ih ((b + 1) / 2) (by omega) (by omega)) 1

theorem branchDepth_le_of_le_two_pow {s k : ℕ} (h : s ≤ 2 ^ k) : branchDepth s ≤ k := by
  induction k generalizing s with
  | zero =>
    conv_lhs => rw [branchDepth]
    have hs : s ≤ 1 := by simpa using h
    simp [hs]
  | succ k ih =>
    by_cases hs : s ≤ 1
    · conv_lhs => rw [branchDepth]
      simp only [hs, ↓reduceIte]
      exact Nat.zero_le _
    · conv_lhs => rw [branchDepth]
      simp only [hs, ↓reduceIte]
      have hhalf : (s + 1) / 2 ≤ 2 ^ k := by
        rw [pow_succ'] at h
        omega
      exact Nat.add_le_add_right (ih hhalf) 1

theorem branchDepth_le_log_add_one (s : ℕ) : branchDepth s ≤ Nat.log 2 s + 1 := by
  by_cases hs : s = 0
  · subst hs; rw [branchDepth]; simp
  · exact branchDepth_le_of_le_two_pow (Nat.lt_pow_succ_log_self (by norm_num) s).le

end Papers.arxiv_2409_03681
