module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ronald Fagin, Neil
   Immerman, Phokion Kolaitis, Jonathan Lenchner, Rik Sengupta, "On the Number of Quantifiers
   Needed to Define Boolean Functions", arXiv:2407.00688, https://arxiv.org/abs/2407.00688.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2407_00688.StringDefs

/-!
# Binary Strings: One-vs-One EF-Game Lower Bound

This module proves the Ehrenfeucht–Fraïssé lower bound for distinguishing two binary strings
in Section 5 of *On the Number of Quantifiers Needed to Define Boolean Functions*
(`arXiv:2407.00688`):

## Main definitions

- `oneAt`: the `n`-bit string with a single `1` at position `p`.

## Main results

- `efDuplicatorWins_oneAt_mid`: for every `n ≥ 4`, Duplicator wins the `(⌊log₂ n⌋ - 1)`-round
  Ehrenfeucht–Fraïssé game on `oneAt (n / 2 - 1)` and `oneAt (n / 2)`.
- `one_vs_one_lower` (Proposition `prop:one-vs-one-n`, Lower Bound): for every `n ≥ 4`, the
  strings `oneAt (n / 2 - 1)` and `oneAt (n / 2)` cannot be separated by any `τ_string`-sentence
  of quantifier count less than `Nat.log 2 n`.
-/

public section

namespace Papers.arxiv_2407_00688

open FirstOrder Language

/-! ### Proposition `prop:one-vs-one-n` (Lower Bound) -/

/-- The `n`-bit string having a unique `1` at position `p : Fin n`. -/
def oneAt {n : ℕ} (p : Fin n) : Cslib.BitString n :=
  fun i => decide (i = p)

theorem oneAt_ne_of_ne {n : ℕ} {p q : Fin n} (h : p ≠ q) : oneAt p ≠ oneAt q := by
  intro heq
  have hp : oneAt p p = oneAt q p := congrFun heq p
  simp only [oneAt, decide_true, true_eq_decide_iff] at hp
  exact h hp

/-- Coordinate of a pebble or constant in `stringPebbled hn w a`. -/
private def strCoord {n k : ℕ} (a : Fin k → Fin n) : Fin k ⊕ stringLang.Constants → ℤ
  | .inl i => (a i).val
  | .inr .min => 0
  | .inr .max => (n - 1 : ℕ)

private theorem strCoord_eq_evalAtom_val {n k : ℕ} (hn : 1 ≤ n) (w : Cslib.BitString n)
    (a : Fin k → Fin n) (x : Fin k ⊕ stringLang.Constants) :
    strCoord a x = (((stringPebbled hn w a).evalAtom x : Fin n).val : ℤ) := by
  rcases x with i | c
  · rw [PebbledStructure.evalAtom_inl]; rfl
  · rw [PebbledStructure.evalAtom_inr]
    cases c <;> rfl

private theorem strCoord_bounds {n k : ℕ} (hn : 1 ≤ n) (a : Fin k → Fin n)
    (x : Fin k ⊕ stringLang.Constants) :
    0 ≤ strCoord a x ∧ strCoord a x ≤ (n - 1 : ℕ) := by
  rcases x with i | c
  · simp only [strCoord]
    have := i.isLt
    have := (a i).isLt
    omega
  · cases c <;> simp only [strCoord] <;> omega

/-- Back-and-forth invariant for the `r`-round EF game between `oneAt p` and `oneAt q`. -/
private def SingleOneGood {n k : ℕ} (hn : 1 ≤ n) (p q : Fin n) (r : ℕ)
    (a b : Fin k → Fin n) : Prop :=
  match r with
  | 0 => MatchingPair (stringPebbled hn (oneAt p) a) (stringPebbled hn (oneAt q) b)
  | r + 1 =>
    -- Either the unique `1` is already pebbled on both boards (Branch 1), or unpebbled on both
    -- with thresholded straddling gaps (Branch 2).
    ((∃ x₀ : Fin k ⊕ stringLang.Constants, strCoord a x₀ = p.val ∧ strCoord b x₀ = q.val) ∧
      (∀ x, strCoord a x = p.val ↔ strCoord b x = q.val) ∧
      (∀ x y, GapClose (2 ^ (r + 1)) (strCoord a y - strCoord a x)
        (strCoord b y - strCoord b x))) ∨
    ((∀ x, strCoord a x ≠ p.val) ∧
      (∀ x, strCoord b x ≠ q.val) ∧
      (∀ x y, GapClose (2 ^ (r + 1)) (strCoord a y - strCoord a x)
        (strCoord b y - strCoord b x)) ∧
      (∀ x, strCoord a x < p.val ↔ strCoord b x < q.val) ∧
      (∀ x, strCoord a x < p.val →
        GapClose (2 ^ (r + 1) - 1) ((p.val : ℤ) - strCoord a x) ((q.val : ℤ) - strCoord b x)) ∧
      (∀ x, (p.val : ℤ) < strCoord a x →
        GapClose (2 ^ (r + 1) - 1) (strCoord a x - p.val) (strCoord b x - q.val)) ∧
      (∀ x y, strCoord a x < p.val → (p.val : ℤ) < strCoord a y →
        GapClose (2 ^ (r + 1) + 1) (strCoord a y - strCoord a x)
          (strCoord b y - strCoord b x)))

private theorem matchingPair_of_coords {n k : ℕ} (hn : 1 ≤ n) (p q : Fin n)
    {a b : Fin k → Fin n}
    (heq : ∀ x y, strCoord a x = strCoord a y ↔ strCoord b x = strCoord b y)
    (hlt : ∀ x y, strCoord a x < strCoord a y ↔ strCoord b x < strCoord b y)
    (hbit : ∀ x, strCoord a x = p.val ↔ strCoord b x = q.val) :
    MatchingPair (stringPebbled hn (oneAt p) a) (stringPebbled hn (oneAt q) b) := by
  refine ⟨fun x y => ?_, fun R f => ?_⟩
  · let xA : Fin n := (stringPebbled hn (oneAt p) a).evalAtom x
    let yA : Fin n := (stringPebbled hn (oneAt p) a).evalAtom y
    let xB : Fin n := (stringPebbled hn (oneAt q) b).evalAtom x
    let yB : Fin n := (stringPebbled hn (oneAt q) b).evalAtom y
    change xA = yA ↔ xB = yB
    have hA : xA = yA ↔ strCoord a x = strCoord a y := by
      rw [strCoord_eq_evalAtom_val hn (oneAt p), strCoord_eq_evalAtom_val hn (oneAt p), Fin.ext_iff]
      change xA.val = yA.val ↔ (xA.val : ℤ) = (yA.val : ℤ); omega
    have hB : xB = yB ↔ strCoord b x = strCoord b y := by
      rw [strCoord_eq_evalAtom_val hn (oneAt q), strCoord_eq_evalAtom_val hn (oneAt q), Fin.ext_iff]
      change xB.val = yB.val ↔ (xB.val : ℤ) = (yB.val : ℤ); omega
    exact (hA.trans (heq x y)).trans hB.symm
  · cases R with
    | lt =>
      let a0 : Fin n := (stringPebbled hn (oneAt p) a).evalAtom (f 0)
      let a1 : Fin n := (stringPebbled hn (oneAt p) a).evalAtom (f 1)
      let b0 : Fin n := (stringPebbled hn (oneAt q) b).evalAtom (f 0)
      let b1 : Fin n := (stringPebbled hn (oneAt q) b).evalAtom (f 1)
      change a0 < a1 ↔ b0 < b1
      have hA : a0 < a1 ↔ strCoord a (f 0) < strCoord a (f 1) := by
        rw [strCoord_eq_evalAtom_val hn (oneAt p),
          strCoord_eq_evalAtom_val hn (oneAt p), Fin.lt_def]
        change a0.val < a1.val ↔ (a0.val : ℤ) < (a1.val : ℤ); omega
      have hB : b0 < b1 ↔ strCoord b (f 0) < strCoord b (f 1) := by
        rw [strCoord_eq_evalAtom_val hn (oneAt q),
          strCoord_eq_evalAtom_val hn (oneAt q), Fin.lt_def]
        change b0.val < b1.val ↔ (b0.val : ℤ) < (b1.val : ℤ); omega
      exact (hA.trans (hlt (f 0) (f 1))).trans hB.symm
    | bit =>
      let a0 : Fin n := (stringPebbled hn (oneAt p) a).evalAtom (f 0)
      let b0 : Fin n := (stringPebbled hn (oneAt q) b).evalAtom (f 0)
      change oneAt p a0 = true ↔ oneAt q b0 = true
      have hA : oneAt p a0 = true ↔ strCoord a (f 0) = p.val := by
        rw [strCoord_eq_evalAtom_val hn (oneAt p)]
        simp only [oneAt, decide_eq_true_eq, Fin.ext_iff]
        change a0.val = p.val ↔ (a0.val : ℤ) = (p.val : ℤ); omega
      have hB : oneAt q b0 = true ↔ strCoord b (f 0) = q.val := by
        rw [strCoord_eq_evalAtom_val hn (oneAt q)]
        simp only [oneAt, decide_eq_true_eq, Fin.ext_iff]
        change b0.val = q.val ↔ (b0.val : ℤ) = (q.val : ℤ); omega
      exact (hA.trans (hbit (f 0))).trans hB.symm

private theorem SingleOneGood.matchingPair {n k r : ℕ} {hn : 1 ≤ n} {p q : Fin n}
    {a b : Fin k → Fin n} (h : SingleOneGood hn p q r a b) :
    MatchingPair (stringPebbled hn (oneAt p) a) (stringPebbled hn (oneAt q) b) := by
  cases r with
  | zero => exact h
  | succ r =>
    have h1 : (1 : ℤ) ≤ 2 ^ (r + 1) := one_le_pow₀ (by norm_num)
    rcases h with ⟨_, hbit, hgap⟩ | ⟨hnp, hnq, hgap, _⟩
    · exact matchingPair_of_coords hn p q
        (fun x y => by have := hgap x y; rw [gapClose_iff] at this; omega)
        (fun x y => by have := hgap x y; rw [gapClose_iff] at this; omega)
        hbit
    · exact matchingPair_of_coords hn p q
        (fun x y => by have := hgap x y; rw [gapClose_iff] at this; omega)
        (fun x y => by have := hgap x y; rw [gapClose_iff] at this; omega)
        (fun x => ⟨fun h1' => (hnp x h1').elim, fun h2' => (hnq x h2').elim⟩)

private theorem SingleOneGood.symm {n k r : ℕ} {hn : 1 ≤ n} {p q : Fin n}
    {a b : Fin k → Fin n} (h : SingleOneGood hn p q r a b) :
    SingleOneGood hn q p r b a := by
  cases r with
  | zero => exact MatchingPair.symm h
  | succ r =>
    rcases h with ⟨⟨x₀, hx₀⟩, hbit, hgap⟩ | ⟨hnp, hnq, hgap, hlt, hL, hR, hS⟩
    · left
      exact ⟨⟨x₀, hx₀.2, hx₀.1⟩, fun x => (hbit x).symm, fun x y => (hgap x y).symm⟩
    · right
      refine ⟨hnq, hnp, fun x y => (hgap x y).symm, fun x => (hlt x).symm,
        fun x hx => (hL x ((hlt x).2 hx)).symm,
        fun x hx => (hR x ?_).symm,
        fun x y hx hy => (hS x y ((hlt x).2 hx) ?_).symm⟩
      · have hne := hnp x
        have hnlt : ¬ strCoord a x < p.val := fun h' => by have := (hlt x).1 h'; omega
        omega
      · have hne := hnp y
        have hnlt : ¬ strCoord a y < p.val := fun h' => by have := (hlt y).1 h'; omega
        omega

/-- Lifting coordinates across `Fin.snoc`. -/
private theorem liftStrCoord {n k : ℕ} (a b : Fin k → Fin n) (c d : Fin n)
    (x : Fin (k + 1) ⊕ stringLang.Constants) :
    (∃ x' : Fin k ⊕ stringLang.Constants,
      strCoord (Fin.snoc a c) x = strCoord a x' ∧ strCoord (Fin.snoc b d) x = strCoord b x') ∨
    x = .inl (Fin.last k) := by
  rcases x with i | cs
  · induction i using Fin.lastCases with
    | last => exact Or.inr rfl
    | cast j => exact Or.inl ⟨.inl j, by simp [strCoord], by simp [strCoord]⟩
  · exact Or.inl ⟨.inr cs, by cases cs <;> rfl, by cases cs <;> rfl⟩

private theorem strCoord_snoc_last {n k : ℕ} (a : Fin k → Fin n) (c : Fin n) :
    strCoord (Fin.snoc a c) (.inl (Fin.last k)) = c.val := by
  simp [strCoord]

/-- Helper to package a new pebble `(c, d)` into `SingleOneGood` (Branch 1 or `r = 0`). -/
private theorem singleOneGood_snoc_branch1 {n k r : ℕ} {hn : 1 ≤ n} {p q : Fin n}
    {a b : Fin k → Fin n} (c d : Fin n)
    (hgap_old : ∀ x y, GapClose (2 ^ r) (strCoord a y - strCoord a x)
      (strCoord b y - strCoord b x))
    (hgap_new : ∀ x, GapClose (2 ^ r) ((c.val : ℤ) - strCoord a x)
      ((d.val : ℤ) - strCoord b x))
    (hbit_old : ∀ x, strCoord a x = p.val ↔ strCoord b x = q.val)
    (hbit_new : (c.val : ℤ) = p.val ↔ (d.val : ℤ) = q.val)
    (hx0 : (∃ x₀ : Fin k ⊕ stringLang.Constants, strCoord a x₀ = p.val ∧ strCoord b x₀ = q.val) ∨
      ((c.val : ℤ) = p.val ∧ (d.val : ℤ) = q.val)) :
    SingleOneGood hn p q r (Fin.snoc a c) (Fin.snoc b d) := by
  have hgap : ∀ x y : Fin (k + 1) ⊕ stringLang.Constants,
      GapClose (2 ^ r) (strCoord (Fin.snoc a c) y - strCoord (Fin.snoc a c) x)
        (strCoord (Fin.snoc b d) y - strCoord (Fin.snoc b d) x) := by
    intro x y
    rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl <;>
      rcases liftStrCoord a b c d y with ⟨y', hyA, hyB⟩ | rfl
    · rw [hxA, hxB, hyA, hyB]; exact hgap_old x' y'
    · rw [hxA, hxB, strCoord_snoc_last, strCoord_snoc_last]; exact hgap_new x'
    · rw [hyA, hyB, strCoord_snoc_last, strCoord_snoc_last]
      have hn' := (hgap_new y').neg; simpa [neg_sub] using hn'
    · rw [gapClose_iff, sub_self, sub_self]; exact Or.inl rfl
  have hbit : ∀ x : Fin (k + 1) ⊕ stringLang.Constants,
      strCoord (Fin.snoc a c) x = p.val ↔ strCoord (Fin.snoc b d) x = q.val := by
    intro x
    rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl
    · rw [hxA, hxB]; exact hbit_old x'
    · rw [strCoord_snoc_last, strCoord_snoc_last]; exact hbit_new
  cases r with
  | zero =>
    have h1 : (1 : ℤ) ≤ 2 ^ 0 := by norm_num
    exact matchingPair_of_coords hn p q
      (fun x y => by have := hgap x y; rw [gapClose_iff] at this; omega)
      (fun x y => by have := hgap x y; rw [gapClose_iff] at this; omega)
      hbit
  | succ r =>
    left
    refine ⟨?_, hbit, hgap⟩
    rcases hx0 with ⟨x₀, hx1, hx2⟩ | ⟨hc, hd⟩
    · refine ⟨Sum.map Fin.castSucc id x₀, ?_, ?_⟩
      · rcases x₀ with i | cs
        · simp only [Sum.map_inl, strCoord, Fin.snoc_castSucc]; exact hx1
        · cases cs <;> exact hx1
      · rcases x₀ with i | cs
        · simp only [Sum.map_inl, strCoord, Fin.snoc_castSucc]; exact hx2
        · cases cs <;> exact hx2
    · exact ⟨.inl (Fin.last k), by rw [strCoord_snoc_last]; exact hc,
        by rw [strCoord_snoc_last]; exact hd⟩

/-- Forth step for `SingleOneGood`. -/
private theorem SingleOneGood.forth {n k r : ℕ} {hn : 1 ≤ n} {p q : Fin n}
    (hp0 : 0 < p.val) (hpn : p.val < n - 1) (_hq0 : 0 < q.val) (hqn : q.val < n - 1)
    {a b : Fin k → Fin n} (h : SingleOneGood hn p q (r + 1) a b) (c : Fin n) :
    ∃ d : Fin n, SingleOneGood hn p q r (Fin.snoc a c) (Fin.snoc b d) := by
  have hP : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have h2pow : (2 : ℤ) ^ (r + 1) = 2 * 2 ^ r := by ring
  rcases h with ⟨⟨x₀, hx₀1, hx₀2⟩, hbit, hgap⟩ | ⟨hnp, hnq, hgap, hlt_pq, hL, hR, hS⟩
  · -- Branch 1: `1` is already pebbled at `x₀`.
    have h2 : ∀ x y, GapClose (2 * 2 ^ r) (strCoord a y - strCoord a x)
        (strCoord b y - strCoord b x) := fun x y => h2pow ▸ hgap x y
    by_cases hx : ∃ x : Fin k ⊕ stringLang.Constants, strCoord a x = c.val
    · obtain ⟨x₁, hx₁⟩ := hx
      let d : Fin n := (stringPebbled hn (oneAt q) b).evalAtom x₁
      have hd : (d.val : ℤ) = strCoord b x₁ := (strCoord_eq_evalAtom_val hn (oneAt q) b x₁).symm
      refine ⟨d, singleOneGood_snoc_branch1 c d
        (fun x y => (hgap x y).mono (by omega))
        (fun x => by rw [hd, ← hx₁]; exact (hgap x x₁).mono (by omega))
        hbit (by rw [hd, ← hx₁]; exact hbit x₁) (Or.inl ⟨x₀, hx₀1, hx₀2⟩)⟩
    · push Not at hx
      classical
      have hc0 : (0 : ℤ) < c.val := by
        have := hx (.inr .min); simp only [strCoord] at this; omega
      have hcn : (c.val : ℤ) < (n - 1 : ℕ) := by
        have := hx (.inr .max); simp only [strCoord] at this; have := c.isLt; omega
      obtain ⟨pl, hmem_l, hmax⟩ := Finset.exists_max_image
        (Finset.univ.filter fun x : Fin k ⊕ stringLang.Constants => strCoord a x < c.val)
        (strCoord a)
        ⟨.inr .min, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [strCoord] using hc0⟩⟩
      obtain ⟨pr, hmem_r, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun x : Fin k ⊕ stringLang.Constants => (c.val : ℤ) < strCoord a x)
        (strCoord a)
        ⟨.inr .max, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [strCoord] using hcn⟩⟩
      have hpl := (Finset.mem_filter.1 hmem_l).2
      have hpr := (Finset.mem_filter.1 hmem_r).2
      have hG := h2 pl pr
      have hHpos : 0 < strCoord b pr - strCoord b pl := by rw [gapClose_iff] at hG; omega
      obtain ⟨v, hv0, hvH, hv1, hv2⟩ :=
        GapClose.split (u := (c.val : ℤ) - strCoord a pl) hP hHpos hG (by omega) (by omega)
      have hbl := strCoord_bounds hn b pl
      have hbr := strCoord_bounds hn b pr
      let d : Fin n := ⟨(strCoord b pl + v).toNat, by omega⟩
      have hd : (d.val : ℤ) = strCoord b pl + v := by simp only [d]; omega
      have hcp : (c.val : ℤ) ≠ p.val := fun heq => hx x₀ (hx₀1.trans heq.symm)
      have hdq : (d.val : ℤ) ≠ q.val := by
        intro heq
        have hlt_x0 : strCoord a x₀ < c.val ∨ (c.val : ℤ) < strCoord a x₀ :=
          lt_or_gt_of_ne (hx x₀)
        rcases hlt_x0 with hlt' | hgt'
        · have hle := hmax x₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩)
          have hbx := h2 x₀ pl; rw [gapClose_iff] at hbx; omega
        · have hle := hmin x₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt'⟩)
          have hbx := h2 pr x₀; rw [gapClose_iff] at hbx; omega
      refine ⟨d, singleOneGood_snoc_branch1 c d
        (fun x y => (hgap x y).mono (by omega)) (fun x => ?_) hbit
        ⟨fun h' => (hcp h').elim, fun h' => (hdq h').elim⟩ (Or.inl ⟨x₀, hx₀1, hx₀2⟩)⟩
      rw [hd]
      rcases lt_or_gt_of_ne (hx x) with hlt' | hgt'
      · have hle := hmax x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩)
        have hp := h2 x pl; rw [gapClose_iff] at hp hv1 ⊢; omega
      · have hle := hmin x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt'⟩)
        have hp := h2 pr x; rw [gapClose_iff] at hp hv2 ⊢; omega
  · -- Branch 2: `1` is unpebbled on both boards.
    have h2 : ∀ x y, GapClose (2 * 2 ^ r) (strCoord a y - strCoord a x)
        (strCoord b y - strCoord b x) := fun x y => h2pow ▸ hgap x y
    by_cases hcp : (c.val : ℤ) = p.val
    · -- Subcase 2a: Spoiler plays ON `p`. Duplicator plays ON `q` and enters Branch 1!
      refine ⟨q, singleOneGood_snoc_branch1 c q
        (fun x y => (hgap x y).mono (by omega)) (fun x => ?_)
        (fun x => ⟨fun h' => (hnp x h').elim, fun h' => (hnq x h').elim⟩)
        ⟨fun _ => rfl, fun _ => hcp⟩ (Or.inr ⟨hcp, rfl⟩)⟩
      rw [hcp]
      rcases lt_or_gt_of_ne (hnp x) with hlt' | hgt'
      · exact (hL x hlt').mono (by omega)
      · have := (hR x hgt').neg
        have hmono := this.mono (by omega : (2 : ℤ) ^ r ≤ 2 ^ (r + 1) - 1)
        simpa [neg_sub] using hmono
    · by_cases hx : ∃ x : Fin k ⊕ stringLang.Constants, strCoord a x = c.val
      · -- Subcase 2b: Spoiler plays on an existing pebble/constant `x₁`.
        obtain ⟨x₁, hx₁⟩ := hx
        let d : Fin n := (stringPebbled hn (oneAt q) b).evalAtom x₁
        have hd : (d.val : ℤ) = strCoord b x₁ := (strCoord_eq_evalAtom_val hn (oneAt q) b x₁).symm
        refine ⟨d, ?_⟩
        cases r with
        | zero =>
          exact matchingPair_of_coords hn p q
            (fun x y => by
              rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl <;>
                rcases liftStrCoord a b c d y with ⟨y', hyA, hyB⟩ | rfl
              · rw [hxA, hxB, hyA, hyB]; have := hgap x' y'; rw [gapClose_iff] at this; omega
              · rw [hxA, hxB, strCoord_snoc_last, strCoord_snoc_last, hd, ← hx₁]
                have := hgap x' x₁; rw [gapClose_iff] at this; omega
              · rw [hyA, hyB, strCoord_snoc_last, strCoord_snoc_last, hd, ← hx₁]
                have := hgap x₁ y'; rw [gapClose_iff] at this; omega
              · simp)
            (fun x y => by
              rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl <;>
                rcases liftStrCoord a b c d y with ⟨y', hyA, hyB⟩ | rfl
              · rw [hxA, hxB, hyA, hyB]; have := hgap x' y'; rw [gapClose_iff] at this; omega
              · rw [hxA, hxB, strCoord_snoc_last, strCoord_snoc_last, hd, ← hx₁]
                have := hgap x' x₁; rw [gapClose_iff] at this; omega
              · rw [hyA, hyB, strCoord_snoc_last, strCoord_snoc_last, hd, ← hx₁]
                have := hgap x₁ y'; rw [gapClose_iff] at this; omega
              · simp)
            (fun x => by
              rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl
              · rw [hxA, hxB]; exact ⟨fun h' => (hnp x' h').elim, fun h' => (hnq x' h').elim⟩
              · rw [strCoord_snoc_last, strCoord_snoc_last, hd, ← hx₁]
                exact ⟨fun h' => (hnp x₁ h').elim, fun h' => (hnq x₁ h').elim⟩)
        | succ r' =>
          have hmon : (2 : ℤ) ^ (r' + 1) ≤ 2 ^ (r' + 2) := by
            have : (1 : ℤ) ≤ 2 ^ (r' + 1) := one_le_pow₀ (by norm_num)
            have : (2 : ℤ) ^ (r' + 2) = 2 * 2 ^ (r' + 1) := by ring
            omega
          have hlift : ∀ x, ∃ x' : Fin k ⊕ stringLang.Constants,
              strCoord (Fin.snoc a c) x = strCoord a x' ∧
              strCoord (Fin.snoc b d) x = strCoord b x' := fun x => by
            rcases liftStrCoord a b c d x with h' | rfl
            · exact h'
            · exact ⟨x₁, by rw [strCoord_snoc_last, hx₁], by rw [strCoord_snoc_last, hd]⟩
          right
          refine ⟨fun x => ?_, fun x => ?_, fun x y => ?_, fun x => ?_, fun x hx => ?_,
            fun x hx => ?_, fun x y hx hy => ?_⟩
          · obtain ⟨x', hA, _⟩ := hlift x; rw [hA]; exact hnp x'
          · obtain ⟨x', _, hB⟩ := hlift x; rw [hB]; exact hnq x'
          · obtain ⟨x', hxA, hxB⟩ := hlift x; obtain ⟨y', hyA, hyB⟩ := hlift y
            rw [hxA, hxB, hyA, hyB]; exact (hgap x' y').mono hmon
          · obtain ⟨x', hxA, hxB⟩ := hlift x; rw [hxA, hxB]; exact hlt_pq x'
          · obtain ⟨x', hxA, hxB⟩ := hlift x; rw [hxA] at hx; rw [hxA, hxB]
            exact (hL x' hx).mono (by omega)
          · obtain ⟨x', hxA, hxB⟩ := hlift x; rw [hxA] at hx; rw [hxA, hxB]
            exact (hR x' hx).mono (by omega)
          · obtain ⟨x', hxA, hxB⟩ := hlift x; obtain ⟨y', hyA, hyB⟩ := hlift y
            rw [hxA] at hx; rw [hyA] at hy; rw [hxA, hxB, hyA, hyB]
            exact (hS x' y' hx hy).mono (by omega)
      · -- Subcase 2c & 2d: Spoiler plays a fresh element `c ≠ p`.
        push Not at hx
        classical
        have hc0 : (0 : ℤ) < c.val := by
          have := hx (.inr .min); simp only [strCoord] at this; omega
        have hcn : (c.val : ℤ) < (n - 1 : ℕ) := by
          have := hx (.inr .max); simp only [strCoord] at this; have := c.isLt; omega
        obtain ⟨pl, hmem_l, hmax⟩ := Finset.exists_max_image
          (Finset.univ.filter fun x : Fin k ⊕ stringLang.Constants => strCoord a x < c.val)
          (strCoord a)
          ⟨.inr .min, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [strCoord] using hc0⟩⟩
        obtain ⟨pr, hmem_r, hmin⟩ := Finset.exists_min_image
          (Finset.univ.filter fun x : Fin k ⊕ stringLang.Constants => (c.val : ℤ) < strCoord a x)
          (strCoord a)
          ⟨.inr .max, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [strCoord] using hcn⟩⟩
        have hpl := (Finset.mem_filter.1 hmem_l).2
        have hpr := (Finset.mem_filter.1 hmem_r).2
        have hbl := strCoord_bounds hn b pl
        have hbr := strCoord_bounds hn b pr
        -- Check whether the interval `(pl, pr)` straddles `p`!
        by_cases hstrad : strCoord a pl < p.val ∧ (p.val : ℤ) < strCoord a pr
        · -- Subcase 2d: `pl < p < pr`, and `c` is in `(pl, p)` or `(p, pr)`.
          have hpl_q : strCoord b pl < q.val := (hlt_pq pl).1 hstrad.1
          have hpr_q : (q.val : ℤ) < strCoord b pr := by
            have h1 := hnq pr
            have h2 : ¬ strCoord b pr < q.val := fun h' => by have := (hlt_pq pr).2 h'; omega
            omega
          cases r with
          | zero =>
            -- Final round (`r = 0`): `pr - pl ≥ 3` because `c ≠ p` both lie in `(pl, pr)`.
            have hsum3 : 3 ≤ strCoord a pr - strCoord a pl := by omega
            have hS3 := hS pl pr hstrad.1 hstrad.2
            have hB3 : 3 ≤ strCoord b pr - strCoord b pl := by rw [gapClose_iff] at hS3; omega
            -- Pick `d ∈ (pl', pr')` with `d ≠ q`!
            let dv : ℤ := if strCoord b pl + 1 = q.val then strCoord b pl + 2
              else strCoord b pl + 1
            have hdv_gt : strCoord b pl < dv := by simp only [dv]; split_ifs <;> omega
            have hdv_lt : dv < strCoord b pr := by simp only [dv]; split_ifs <;> omega
            have hdv_nq : dv ≠ q.val := by simp only [dv]; split_ifs <;> omega
            let d : Fin n := ⟨dv.toNat, by omega⟩
            have hd : (d.val : ℤ) = dv := by simp only [d]; omega
            refine ⟨d, matchingPair_of_coords hn p q ?_ ?_ ?_⟩
            · intro x y
              rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl <;>
                rcases liftStrCoord a b c d y with ⟨y', hyA, hyB⟩ | rfl
              · rw [hxA, hxB, hyA, hyB]; have := hgap x' y'; rw [gapClose_iff] at this; omega
              · rw [hxA, hxB, strCoord_snoc_last, strCoord_snoc_last, hd]
                constructor
                · intro heq; exact (hx x' heq).elim
                · intro heq
                  rcases lt_or_gt_of_ne (hx x') with hlt' | hgt'
                  · have hle := hmax x' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩)
                    have hg := hgap x' pl; rw [gapClose_iff] at hg; omega
                  · have hle := hmin x' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt'⟩)
                    have hg := hgap pr x'; rw [gapClose_iff] at hg; omega
              · rw [hyA, hyB, strCoord_snoc_last, strCoord_snoc_last, hd]
                constructor
                · intro heq; exact (hx y' heq.symm).elim
                · intro heq
                  rcases lt_or_gt_of_ne (hx y') with hlt' | hgt'
                  · have hle := hmax y' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩)
                    have hg := hgap y' pl; rw [gapClose_iff] at hg; omega
                  · have hle := hmin y' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt'⟩)
                    have hg := hgap pr y'; rw [gapClose_iff] at hg; omega
              · simp
            · intro x y
              rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl <;>
                rcases liftStrCoord a b c d y with ⟨y', hyA, hyB⟩ | rfl
              · rw [hxA, hxB, hyA, hyB]; have := hgap x' y'; rw [gapClose_iff] at this; omega
              · rw [hxA, hxB, strCoord_snoc_last, strCoord_snoc_last, hd]
                rcases lt_or_gt_of_ne (hx x') with hlt' | hgt'
                · have hle := hmax x' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩)
                  have hg := hgap x' pl; rw [gapClose_iff] at hg; omega
                · have hle := hmin x' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt'⟩)
                  have hg := hgap pr x'; rw [gapClose_iff] at hg; omega
              · rw [hyA, hyB, strCoord_snoc_last, strCoord_snoc_last, hd]
                rcases lt_or_gt_of_ne (hx y') with hlt' | hgt'
                · have hle := hmax y' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩)
                  have hg := hgap y' pl; rw [gapClose_iff] at hg; omega
                · have hle := hmin y' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt'⟩)
                  have hg := hgap pr y'; rw [gapClose_iff] at hg; omega
              · simp
            · intro x
              rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl
              · rw [hxA, hxB]; exact ⟨fun h' => (hnp x' h').elim, fun h' => (hnq x' h').elim⟩
              · rw [strCoord_snoc_last, strCoord_snoc_last, hd]
                exact ⟨fun h' => (hcp h').elim, fun h' => (hdv_nq h').elim⟩
          | succ r' =>
            -- `r = r' + 1 ≥ 1`, so `P = 2 ^ (r' + 1) ≥ 2`.
            let P : ℤ := 2 ^ (r' + 1)
            have hP2 : 2 ≤ P := by
              have : (1 : ℤ) ≤ 2 ^ r' := one_le_pow₀ (by norm_num)
              change 2 ≤ 2 ^ (r' + 1); rw [pow_succ]; omega
            have h2P : (2 : ℤ) ^ (r' + 1 + 1) = 2 * P := by
              change 2 ^ (r' + 2) = 2 * 2 ^ (r' + 1); ring
            let a₁ : ℤ := (p.val : ℤ) - strCoord a pl
            let b₁ : ℤ := (q.val : ℤ) - strCoord b pl
            let c₁ : ℤ := strCoord a pr - p.val
            let d₁ : ℤ := strCoord b pr - q.val
            have ha₁b₁ : GapClose (2 * P - 1) a₁ b₁ := by
              have := hL pl hstrad.1; rwa [h2P] at this
            have hc₁d₁ : GapClose (2 * P - 1) c₁ d₁ := by
              have := hR pr hstrad.2; rwa [h2P] at this
            have hsum_bd : GapClose (2 * P + 1) (a₁ + c₁) (b₁ + d₁) := by
              have := hS pl pr hstrad.1 hstrad.2
              have h1 : a₁ + c₁ = strCoord a pr - strCoord a pl := by ring
              have h2' : b₁ + d₁ = strCoord b pr - strCoord b pl := by ring
              rw [h1, h2', ← h2P]; exact this
            rcases lt_or_gt_of_ne hcp with hcp_lt | hcp_gt
            · -- `pl < c < p`: split `(a₁, b₁)` at `u = c - pl`.
              let u : ℤ := (c.val : ℤ) - strCoord a pl
              have hpick : ∃ v : ℤ, 1 ≤ v ∧ v < b₁ ∧
                  GapClose P u v ∧
                  GapClose (P - 1) (a₁ - u) (b₁ - v) ∧
                  GapClose (P + 1) (a₁ - u + c₁) (b₁ - v + d₁) := by
                rw [gapClose_iff] at ha₁b₁ hc₁d₁ hsum_bd
                rcases ha₁b₁ with hab | ⟨ha1, hb1⟩ | hneg
                · refine ⟨u, by omega, by omega, Or.inl rfl, Or.inl (by omega), ?_⟩
                  rw [gapClose_iff]; omega
                · by_cases huP : u < P
                  · refine ⟨u, by omega, by omega, Or.inl rfl, ?_, ?_⟩
                    · rw [gapClose_iff]; omega
                    · rw [gapClose_iff]; omega
                  · by_cases hrem : a₁ - u < P
                    · refine ⟨b₁ - (a₁ - u), by omega, by omega, ?_, Or.inl (by omega), ?_⟩
                      · rw [gapClose_iff]; omega
                      · rw [gapClose_iff]; omega
                    · refine ⟨P, by omega, by omega, ?_, ?_, ?_⟩
                      · rw [gapClose_iff]; omega
                      · rw [gapClose_iff]; omega
                      · rw [gapClose_iff]; omega
                · omega
              obtain ⟨v, hv1, hvb, hGuv, hGrem, hGsum⟩ := hpick
              let d : Fin n := ⟨(strCoord b pl + v).toNat, by omega⟩
              have hd : (d.val : ℤ) = strCoord b pl + v := by simp only [d]; omega
              refine ⟨d, Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
              · intro x
                rcases liftStrCoord a b c d x with ⟨x', hxA, _⟩ | rfl
                · rw [hxA]; exact hnp x'
                · rw [strCoord_snoc_last]; omega
              · intro x
                rcases liftStrCoord a b c d x with ⟨x', _, hxB⟩ | rfl
                · rw [hxB]; exact hnq x'
                · rw [strCoord_snoc_last, hd]; omega
              · intro x y
                rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl <;>
                  rcases liftStrCoord a b c d y with ⟨y', hyA, hyB⟩ | rfl
                · rw [hxA, hxB, hyA, hyB]; exact (hgap x' y').mono (by omega)
                · rw [hxA, hxB, strCoord_snoc_last, strCoord_snoc_last, hd]
                  rcases lt_or_gt_of_ne (hx x') with hlt' | hgt'
                  · have hle := hmax x' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩)
                    have hg := h2 x' pl
                    rw [gapClose_iff] at hg hGuv ⊢; omega
                  · have hle := hmin x' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt'⟩)
                    have hg := h2 pr x'
                    rw [gapClose_iff] at hg hGsum ⊢; omega
                · rw [hyA, hyB, strCoord_snoc_last, strCoord_snoc_last, hd]
                  rcases lt_or_gt_of_ne (hx y') with hlt' | hgt'
                  · have hle := hmax y' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩)
                    have hg := h2 y' pl
                    rw [gapClose_iff] at hg hGuv ⊢; omega
                  · have hle := hmin y' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt'⟩)
                    have hg := h2 pr y'
                    rw [gapClose_iff] at hg hGsum ⊢; omega
                · rw [gapClose_iff, sub_self, sub_self]; exact Or.inl rfl
              · intro x
                rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl
                · rw [hxA, hxB]; exact hlt_pq x'
                · rw [strCoord_snoc_last, strCoord_snoc_last, hd]; omega
              · intro x hx'
                rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl
                · rw [hxA] at hx'; rw [hxA, hxB]; exact (hL x' hx').mono (by omega)
                · rw [strCoord_snoc_last, strCoord_snoc_last, hd]
                  have heq1 : (p.val : ℤ) - c.val = a₁ - u := by ring
                  have heq2 : (q.val : ℤ) - (strCoord b pl + v) = b₁ - v := by ring
                  rw [heq1, heq2]; exact hGrem
              · intro x hx'
                rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl
                · rw [hxA] at hx'; rw [hxA, hxB]; exact (hR x' hx').mono (by omega)
                · rw [strCoord_snoc_last] at hx'; omega
              · intro x y hx' hy'
                rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl <;>
                  rcases liftStrCoord a b c d y with ⟨y', hyA, hyB⟩ | rfl
                · rw [hxA] at hx'; rw [hyA] at hy'; rw [hxA, hxB, hyA, hyB]
                  exact (hS x' y' hx' hy').mono (by omega)
                · rw [strCoord_snoc_last] at hy'; omega
                · rw [strCoord_snoc_last] at hx'; rw [hyA] at hy'
                  rw [strCoord_snoc_last, strCoord_snoc_last, hd, hyA, hyB]
                  have hle := hmin y' (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
                  have hg := h2 pr y'
                  rw [gapClose_iff] at hg hGsum ⊢; omega
                · rw [strCoord_snoc_last] at hy'; omega
            · -- `p < c < pr`: symmetric split of `(c₁, d₁)` at `u = pr - c`.
              let u : ℤ := strCoord a pr - c.val
              have hpick : ∃ v : ℤ, 1 ≤ v ∧ v < d₁ ∧
                  GapClose P u v ∧
                  GapClose (P - 1) (c₁ - u) (d₁ - v) ∧
                  GapClose (P + 1) (a₁ + (c₁ - u)) (b₁ + (d₁ - v)) := by
                rw [gapClose_iff] at ha₁b₁ hc₁d₁ hsum_bd
                rcases hc₁d₁ with hcd | ⟨hc1, hd1⟩ | hneg
                · refine ⟨u, by omega, by omega, Or.inl rfl, Or.inl (by omega), ?_⟩
                  rw [gapClose_iff]; omega
                · by_cases huP : u < P
                  · refine ⟨u, by omega, by omega, Or.inl rfl, ?_, ?_⟩
                    · rw [gapClose_iff]; omega
                    · rw [gapClose_iff]; omega
                  · by_cases hrem : c₁ - u < P
                    · refine ⟨d₁ - (c₁ - u), by omega, by omega, ?_, Or.inl (by omega), ?_⟩
                      · rw [gapClose_iff]; omega
                      · rw [gapClose_iff]; omega
                    · refine ⟨P, by omega, by omega, ?_, ?_, ?_⟩
                      · rw [gapClose_iff]; omega
                      · rw [gapClose_iff]; omega
                      · rw [gapClose_iff]; omega
                · omega
              obtain ⟨v, hv1, hvd, hGuv, hGrem, hGsum⟩ := hpick
              let d : Fin n := ⟨(strCoord b pr - v).toNat, by omega⟩
              have hd : (d.val : ℤ) = strCoord b pr - v := by simp only [d]; omega
              refine ⟨d, Or.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
              · intro x
                rcases liftStrCoord a b c d x with ⟨x', hxA, _⟩ | rfl
                · rw [hxA]; exact hnp x'
                · rw [strCoord_snoc_last]; omega
              · intro x
                rcases liftStrCoord a b c d x with ⟨x', _, hxB⟩ | rfl
                · rw [hxB]; exact hnq x'
                · rw [strCoord_snoc_last, hd]; omega
              · intro x y
                rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl <;>
                  rcases liftStrCoord a b c d y with ⟨y', hyA, hyB⟩ | rfl
                · rw [hxA, hxB, hyA, hyB]; exact (hgap x' y').mono (by omega)
                · rw [hxA, hxB, strCoord_snoc_last, strCoord_snoc_last, hd]
                  rcases lt_or_gt_of_ne (hx x') with hlt' | hgt'
                  · have hle := hmax x' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩)
                    have hg := h2 x' pl
                    rw [gapClose_iff] at hg hGsum ⊢; omega
                  · have hle := hmin x' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt'⟩)
                    have hg := h2 pr x'
                    rw [gapClose_iff] at hg hGuv ⊢; omega
                · rw [hyA, hyB, strCoord_snoc_last, strCoord_snoc_last, hd]
                  rcases lt_or_gt_of_ne (hx y') with hlt' | hgt'
                  · have hle := hmax y' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩)
                    have hg := h2 y' pl
                    rw [gapClose_iff] at hg hGsum ⊢; omega
                  · have hle := hmin y' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt'⟩)
                    have hg := h2 pr y'
                    rw [gapClose_iff] at hg hGuv ⊢; omega
                · rw [gapClose_iff, sub_self, sub_self]; exact Or.inl rfl
              · intro x
                rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl
                · rw [hxA, hxB]; exact hlt_pq x'
                · rw [strCoord_snoc_last, strCoord_snoc_last, hd]; omega
              · intro x hx'
                rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl
                · rw [hxA] at hx'; rw [hxA, hxB]; exact (hL x' hx').mono (by omega)
                · rw [strCoord_snoc_last] at hx'; omega
              · intro x hx'
                rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl
                · rw [hxA] at hx'; rw [hxA, hxB]; exact (hR x' hx').mono (by omega)
                · rw [strCoord_snoc_last, strCoord_snoc_last, hd]
                  have heq1 : (c.val : ℤ) - p.val = c₁ - u := by ring
                  have heq2 : strCoord b pr - v - q.val = d₁ - v := by ring
                  rw [heq1, heq2]; exact hGrem
              · intro x y hx' hy'
                rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl <;>
                  rcases liftStrCoord a b c d y with ⟨y', hyA, hyB⟩ | rfl
                · rw [hxA] at hx'; rw [hyA] at hy'; rw [hxA, hxB, hyA, hyB]
                  exact (hS x' y' hx' hy').mono (by omega)
                · rw [hxA] at hx'; rw [strCoord_snoc_last] at hy'
                  rw [hxA, hxB, strCoord_snoc_last, strCoord_snoc_last, hd]
                  have hle := hmax x' (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩)
                  have hg := h2 x' pl
                  rw [gapClose_iff] at hg hGsum ⊢; omega
                · rw [strCoord_snoc_last] at hx'; omega
                · rw [strCoord_snoc_last] at hx'; omega
        · -- Subcase 2c: `(pl, pr)` lies entirely on one side of `p` (`pr < p` or `p < pl`).
          have hG := h2 pl pr
          have hHpos : 0 < strCoord b pr - strCoord b pl := by rw [gapClose_iff] at hG; omega
          obtain ⟨v, hv0, hvH, hv1, hv2⟩ :=
            GapClose.split (u := (c.val : ℤ) - strCoord a pl) hP hHpos hG (by omega) (by omega)
          let d : Fin n := ⟨(strCoord b pl + v).toNat, by omega⟩
          have hd : (d.val : ℤ) = strCoord b pl + v := by simp only [d]; omega
          have hside : (strCoord a pr < p.val ∧ strCoord b pr < q.val) ∨
              ((p.val : ℤ) < strCoord a pl ∧ (q.val : ℤ) < strCoord b pl) := by
            by_cases h1 : strCoord a pr < p.val
            · exact Or.inl ⟨h1, (hlt_pq pr).1 h1⟩
            · have h2' : (p.val : ℤ) < strCoord a pr := by have := hnp pr; omega
              have h3 : ¬ strCoord a pl < p.val := fun hl => hstrad ⟨hl, h2'⟩
              have h4 : (p.val : ℤ) < strCoord a pl := by have := hnp pl; omega
              have h5 : (q.val : ℤ) < strCoord b pl := by
                have := hnq pl
                have hnl : ¬ strCoord b pl < q.val := fun hl => by have := (hlt_pq pl).2 hl; omega
                omega
              exact Or.inr ⟨h4, h5⟩
          have hnew_gap : ∀ x : Fin k ⊕ stringLang.Constants,
              GapClose (2 ^ r) ((c.val : ℤ) - strCoord a x) ((d.val : ℤ) - strCoord b x) := by
            intro x
            rw [hd]
            rcases lt_or_gt_of_ne (hx x) with hlt' | hgt'
            · have hle := hmax x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt'⟩)
              have hp := h2 x pl; rw [gapClose_iff] at hp hv1 ⊢; omega
            · have hle := hmin x (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt'⟩)
              have hp := h2 pr x; rw [gapClose_iff] at hp hv2 ⊢; omega
          have hgap_all : ∀ x y : Fin (k + 1) ⊕ stringLang.Constants,
              GapClose (2 ^ r) (strCoord (Fin.snoc a c) y - strCoord (Fin.snoc a c) x)
                (strCoord (Fin.snoc b d) y - strCoord (Fin.snoc b d) x) := by
            intro x y
            rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl <;>
              rcases liftStrCoord a b c d y with ⟨y', hyA, hyB⟩ | rfl
            · rw [hxA, hxB, hyA, hyB]; exact (hgap x' y').mono (by omega)
            · rw [hxA, hxB, strCoord_snoc_last, strCoord_snoc_last]; exact hnew_gap x'
            · rw [hyA, hyB, strCoord_snoc_last, strCoord_snoc_last]
              have hn' := (hnew_gap y').neg; simpa [neg_sub] using hn'
            · rw [gapClose_iff, sub_self, sub_self]; exact Or.inl rfl
          refine ⟨d, ?_⟩
          cases r with
          | zero =>
            exact matchingPair_of_coords hn p q
              (fun x y => by have := hgap_all x y; rw [gapClose_iff] at this; omega)
              (fun x y => by have := hgap_all x y; rw [gapClose_iff] at this; omega)
              (fun x => by
                rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl
                · rw [hxA, hxB]; exact ⟨fun h' => (hnp x' h').elim, fun h' => (hnq x' h').elim⟩
                · rw [strCoord_snoc_last, strCoord_snoc_last, hd]
                  rcases hside with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;> omega)
          | succ r' =>
            let P : ℤ := 2 ^ (r' + 1)
            have hP2 : 2 ≤ P := by
              have : (1 : ℤ) ≤ 2 ^ r' := one_le_pow₀ (by norm_num)
              change 2 ≤ 2 ^ (r' + 1); rw [pow_succ]; omega
            have h2P : (2 : ℤ) ^ (r' + 1 + 1) = 2 * P := by
              change 2 ^ (r' + 2) = 2 * 2 ^ (r' + 1); ring
            right
            refine ⟨?_, ?_, hgap_all, ?_, ?_, ?_, ?_⟩
            · intro x
              rcases liftStrCoord a b c d x with ⟨x', hxA, _⟩ | rfl
              · rw [hxA]; exact hnp x'
              · rw [strCoord_snoc_last]; omega
            · intro x
              rcases liftStrCoord a b c d x with ⟨x', _, hxB⟩ | rfl
              · rw [hxB]; exact hnq x'
              · rw [strCoord_snoc_last, hd]
                rcases hside with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;> omega
            · intro x
              rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl
              · rw [hxA, hxB]; exact hlt_pq x'
              · rw [strCoord_snoc_last, strCoord_snoc_last, hd]
                rcases hside with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;> omega
            · intro x hx'
              rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl
              · rw [hxA] at hx'; rw [hxA, hxB]; exact (hL x' hx').mono (by omega)
              · rw [strCoord_snoc_last] at hx'
                rw [strCoord_snoc_last, strCoord_snoc_last, hd]
                rcases hside with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
                · have hprL := hL pr h1
                  rw [h2P] at hprL
                  rw [gapClose_iff] at hprL hv2 ⊢; omega
                · omega
            · intro x hx'
              rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl
              · rw [hxA] at hx'; rw [hxA, hxB]; exact (hR x' hx').mono (by omega)
              · rw [strCoord_snoc_last] at hx'
                rw [strCoord_snoc_last, strCoord_snoc_last, hd]
                rcases hside with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
                · omega
                · have hplR := hR pl h1
                  rw [h2P] at hplR
                  rw [gapClose_iff] at hplR hv1 ⊢; omega
            · intro x y hx' hy'
              rcases liftStrCoord a b c d x with ⟨x', hxA, hxB⟩ | rfl <;>
                rcases liftStrCoord a b c d y with ⟨y', hyA, hyB⟩ | rfl
              · rw [hxA] at hx'; rw [hyA] at hy'; rw [hxA, hxB, hyA, hyB]
                exact (hS x' y' hx' hy').mono (by omega)
              · rw [hxA] at hx'; rw [strCoord_snoc_last] at hy'
                rw [hxA, hxB, strCoord_snoc_last, strCoord_snoc_last, hd]
                rcases hside with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
                · omega
                · have hplS := hS x' pl hx' h1
                  have hqx : strCoord b x' < q.val := (hlt_pq x').1 hx'
                  rw [h2P] at hplS
                  rw [gapClose_iff] at hplS hv1 ⊢; omega
              · rw [strCoord_snoc_last] at hx'; rw [hyA] at hy'
                rw [hyA, hyB, strCoord_snoc_last, strCoord_snoc_last, hd]
                rcases hside with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
                · have hprS := hS pr y' h1 hy'
                  have hqy : (q.val : ℤ) < strCoord b y' := by
                    have := hnq y'
                    have hnl : ¬ strCoord b y' < q.val := fun hl => by
                      have := (hlt_pq y').2 hl; omega
                    omega
                  rw [h2P] at hprS
                  rw [gapClose_iff] at hprS hv2 ⊢; omega
                · omega
              · omega

/-- Duplicator wins the `(Nat.log 2 n - 1)`-round EF game on `oneAt (n / 2 - 1)` vs
`oneAt (n / 2)` for every `n ≥ 4`. -/
theorem efDuplicatorWins_oneAt_mid {n : ℕ} (hn : 4 ≤ n) :
    EFDuplicatorWins (Nat.log 2 n - 1)
      (stringBoard (by omega : 1 ≤ n) (oneAt ⟨n / 2 - 1, by omega⟩))
      (stringBoard (by omega : 1 ≤ n) (oneAt ⟨n / 2, by omega⟩)) := by
  have hn1 : 1 ≤ n := by omega
  let p : Fin n := ⟨n / 2 - 1, by omega⟩
  let q : Fin n := ⟨n / 2, by omega⟩
  have hr_ge : 1 ≤ Nat.log 2 n - 1 := by
    have h2 : 2 ≤ Nat.log 2 n := by
      rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]; norm_num; omega
    omega
  have hpow : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow_r : (2 : ℤ) ^ (Nat.log 2 n - 1) ≤ (n / 2 : ℕ) := by
    have h1 : 2 * 2 ^ (Nat.log 2 n - 1) = 2 ^ (Nat.log 2 n) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h2 : 2 ^ (Nat.log 2 n - 1) ≤ n / 2 := by omega
    exact_mod_cast h2
  have hinit : SingleOneGood hn1 p q (Nat.log 2 n - 1) Fin.elim0 Fin.elim0 := by
    obtain ⟨r', hr'⟩ : ∃ r', Nat.log 2 n - 1 = r' + 1 := ⟨Nat.log 2 n - 2, by omega⟩
    rw [hr'] at hpow_r ⊢
    right
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (i | c)
      · exact i.elim0
      · cases c <;> simp only [strCoord, p] <;> omega
    · rintro (i | c)
      · exact i.elim0
      · cases c <;> simp only [strCoord, q] <;> omega
    · rintro (i | c₁) (j | c₂)
      · exact i.elim0
      · exact i.elim0
      · exact j.elim0
      · cases c₁ <;> cases c₂ <;> simp [strCoord, gapClose_iff]
    · rintro (i | c)
      · exact i.elim0
      · cases c <;> simp only [strCoord, p, q] <;> omega
    · rintro (i | c) hlt
      · exact i.elim0
      · cases c
        · simp only [strCoord, p, q, sub_zero, gapClose_iff]
          right; left; omega
        · simp only [strCoord, p] at hlt; omega
    · rintro (i | c) hgt
      · exact i.elim0
      · cases c
        · simp only [strCoord, p] at hgt; omega
        · simp only [strCoord, p, q, gapClose_iff]
          right; left; omega
    · rintro (i | c₁) (j | c₂) hlt hgt
      · exact i.elim0
      · exact i.elim0
      · exact j.elim0
      · cases c₁ <;> cases c₂ <;> simp [strCoord, gapClose_iff]
  have hbf : ∀ {r' k : ℕ} {a b : Fin k → Fin n},
      SingleOneGood hn1 p q r' a b →
      EFDuplicatorWins r' (stringPebbled hn1 (oneAt p) a) (stringPebbled hn1 (oneAt q) b) := by
    intro r'
    induction r' with
    | zero => exact fun h => h.matchingPair
    | succ r' ih =>
      intro k a b h
      refine ⟨h.matchingPair, fun c => ?_, fun d => ?_⟩
      · obtain ⟨d, hd⟩ := h.forth (by simp [p]; omega) (by simp [p]; omega)
          (by simp [q]; omega) (by simp [q]; omega) c
        exact ⟨d, ih hd⟩
      · obtain ⟨c, hc⟩ := h.symm.forth (by simp [q]; omega) (by simp [q]; omega)
          (by simp [p]; omega) (by simp [p]; omega) d
        exact ⟨c, ih hc.symm⟩
  exact hbf hinit

/-- **Proposition `prop:one-vs-one-n` (Lower Bound)**: for every `n ≥ 4`, there exist two distinct
`n`-bit strings `w, w'` such that every separating `τ_string`-sentence `φ` has
`quantifierRank φ ≥ Nat.log 2 n` and hence `quantifierCount φ ≥ Nat.log 2 n` (`= ⌊log₂ n⌋`). -/
theorem one_vs_one_lower {n : ℕ} (hn : 4 ≤ n) :
    ∃ w w' : Cslib.BitString n, w ≠ w' ∧
      ∀ φ : stringLang.Sentence,
        Separates φ {stringBoard (by omega : 1 ≤ n) w} {stringBoard (by omega : 1 ≤ n) w'} →
        Nat.log 2 n ≤ quantifierCount φ := by
  refine ⟨oneAt ⟨n / 2 - 1, by omega⟩, oneAt ⟨n / 2, by omega⟩,
    oneAt_ne_of_ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega), ?_⟩
  intro φ hsep
  by_contra hlt
  have hqr : Cslib.Logic.FO.quantifierRank φ ≤ Nat.log 2 n - 1 :=
    (quantifierRank_le_quantifierCount φ).trans (by omega)
  have hef := efDuplicatorWins_oneAt_mid hn
  have hiff := hef.satisfies_iff hqr
  exact hsep.right rfl (hiff.1 (hsep.left rfl))


end Papers.arxiv_2407_00688
