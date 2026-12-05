module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Bradley Fox, Nathan H. Fox, Helen G.
   Grundman, Rachel Lynn, Changningphaabi Namoijam, Mary Vanderschoot, "Elated Numbers",
   arXiv:2409.09863, https://arxiv.org/abs/2409.09863. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09863.Defs
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.List.Sort
import Mathlib.Order.Interval.Finset.Nat

/-!
# Heights of $b$-Elated Numbers and Periodicity of $\mathscr{S}_{2,b}$

This module establishes the existence and basic digit structure of minimal $b$-elated and
$b$-happy numbers of every height, closed-form recurrences in bases $2$ and $3$, the
$< 2b$ bound on non-$(b - 1)$ digits in minimal shortest-length $S_{2,b}$-preimages via
Lagrange's four-square theorem, and the eventual periodicity of the sets $\mathscr{S}_{2,b}(a)$
and $\mathscr{P}_{2,b}(a)$ with period $(b - 1)^2$. All results are proved under standard Lean
axioms.
-/

namespace Papers.arxiv_2409_09863

public section

/-! ### Private list and base-`b` digit helpers -/

private lemma ofDigits_append (b : ℕ) (u v : List ℕ) :
    Nat.ofDigits b (u ++ v) = Nat.ofDigits b u + b ^ u.length * Nat.ofDigits b v := by
  induction u with
  | nil => simp
  | cons d ds ih =>
    simp only [List.cons_append, Nat.ofDigits_cons, ih, List.length_cons, pow_succ']; ring

private lemma exists_adjacent_gt_of_not_pairwise {l : List ℕ} (h : ¬ l.Pairwise (· ≤ ·)) :
    ∃ p d₁ d₂ q, l = p ++ d₁ :: d₂ :: q ∧ d₂ < d₁ := by
  induction l with
  | nil => exact absurd List.Pairwise.nil h
  | cons x tl ih =>
    cases tl with
    | nil => exact absurd (List.pairwise_singleton _ x) h
    | cons y rest =>
      by_cases hxy : y < x
      · exact ⟨[], x, y, rest, rfl, hxy⟩
      · by_cases hp : (y :: rest).Pairwise (· ≤ ·)
        · exfalso; apply h; rw [List.pairwise_cons]
          refine ⟨fun z hz => ?_, hp⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · omega
          · exact le_trans (by omega) ((List.pairwise_cons.mp hp).1 z hz')
        · rcases ih hp with ⟨p, d₁, d₂, q, heq, hlt⟩
          exact ⟨x :: p, d₁, d₂, q, by simp [heq], hlt⟩

private lemma list_sum_sq_le_mul {L : List ℕ} {M : ℕ} (hM : ∀ d ∈ L, d ≤ M) :
    (L.map (· ^ 2)).sum ≤ L.length * M ^ 2 := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hd : d ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (hM d (by simp)) 2
    have hds := ih (fun x hx => hM x (by simp [hx]))
    nlinarith

private lemma list_eq_replicate_of_sum_sq_eq {L : List ℕ} {M : ℕ}
    (hM : ∀ d ∈ L, d ≤ M) (hsum : (L.map (· ^ 2)).sum = L.length * M ^ 2) :
    L = List.replicate L.length M := by
  rw [List.eq_replicate_iff]; refine ⟨rfl, ?_⟩
  induction L with
  | nil => intro d hd; cases hd
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum
    have hd : d ≤ M := hM d (by simp)
    have hds_le := list_sum_sq_le_mul (L := ds) (fun x hx => hM x (by simp [hx]))
    have hd_sq : d ^ 2 = M ^ 2 := by nlinarith
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · nlinarith
    · exact ih (fun y hy => hM y (by simp [hy])) (by nlinarith) x hx'

private lemma digits_base_self {b : ℕ} (hb : 2 ≤ b) : Nat.digits b b = [0, 1] := by
  simpa [Nat.digits_of_lt b 1 one_ne_zero (by omega)] using
    Nat.digits_add b (by omega) 0 1 (by omega) (Or.inr one_ne_zero)

private lemma S₂_self {b : ℕ} (hb : 2 ≤ b) : S₂ b b = 1 := by simp [S₂_def, digits_base_self hb]

private lemma E₂_self {b : ℕ} (hb : 2 ≤ b) : E₂ b b = 1 := by
  simp [E₂_def, leadingDigit_def, S₂_def, digits_base_self hb]

private lemma digits_length_le_of_le {b x y : ℕ} (hb : 2 ≤ b) (h : x ≤ y) :
    (Nat.digits b x).length ≤ (Nat.digits b y).length :=
  (Nat.digits_length_le_iff (by omega) x).mpr
    (lt_of_le_of_lt h (Nat.lt_base_pow_length_digits (by omega)))

private lemma digitsBE_ne_nil {b a : ℕ} (ha : 0 < a) : digitsBE b a ≠ [] := by
  simp [digitsBE_def, Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt ha)]

private lemma digitsBE_eq_cons_tail {b a : ℕ} (ha : 0 < a) :
    digitsBE b a = leadingDigit b a :: (digitsBE b a).tail := by
  rw [leadingDigit_eq_headD_digitsBE]
  cases h : digitsBE b a with
  | nil => exact absurd h (digitsBE_ne_nil ha)
  | cons d ds => rfl

private lemma digitsBE_lt_base {b a d : ℕ} (hb : 2 ≤ b) (hd : d ∈ digitsBE b a) : d < b :=
  Nat.digits_lt_base (by omega) (List.mem_reverse.mp hd)

private lemma ofDigits_pos_of_head_pos {b : ℕ} (hb : 2 ≤ b) {L : List ℕ}
    (hne : L ≠ []) (hhead : 0 < L.head hne) : 0 < Nat.ofDigits b L.reverse := by
  have haux : ∀ M : List ℕ, (hM : M ≠ []) → M.getLast hM ≠ 0 → 0 < Nat.ofDigits b M := by
    intro M; induction M with
    | nil => intro h; exact absurd rfl h
    | cons x xs ih =>
      intro _ hl; cases xs with
      | nil => simp only [List.getLast_singleton] at hl; simpa using Nat.pos_of_ne_zero hl
      | cons y ys =>
        rw [Nat.ofDigits_cons]
        exact Nat.add_pos_right x
          (Nat.mul_pos (by omega) (ih (List.cons_ne_nil y ys) (by simpa using hl)))
  exact haux L.reverse (by simp [hne]) (by rw [List.getLast_reverse]; exact Nat.ne_of_gt hhead)

/-! ### Heights and minimal elated/happy numbers -/

private lemma height_succ_iff_aux {f : ℕ → ℕ} (hf : ∀ x, 0 < x → 0 < f x) {a k : ℕ} :
    (0 < a ∧ f^[k + 1] a = 1 ∧ ∀ j < k + 1, f^[j] a ≠ 1) ↔
      0 < a ∧ a ≠ 1 ∧ 0 < f a ∧ f^[k] (f a) = 1 ∧ ∀ j < k, f^[j] (f a) ≠ 1 := by
  constructor
  · rintro ⟨ha, hm, hmin⟩
    refine ⟨ha, by simpa using hmin 0 (Nat.succ_pos k), hf a ha,
      by rwa [← Function.iterate_succ_apply], fun j hj => ?_⟩
    rw [← Function.iterate_succ_apply]; exact hmin (j + 1) (by omega)
  · rintro ⟨ha, ha1, _, hm, hmin⟩
    refine ⟨ha, by rwa [Function.iterate_succ_apply], fun j hj => ?_⟩
    cases j with
    | zero => simpa using ha1
    | succ j => rw [Function.iterate_succ_apply]; exact hmin j (by omega)

/-- Exact height `0` for `E₂` characterizes `1`. -/
theorem isElatedHeight_zero_iff {b a : ℕ} : IsElatedHeight b a 0 ↔ a = 1 := by
  rw [isElatedHeight_iff]
  exact ⟨fun ⟨_, h, _⟩ => by simpa using h, fun h => h ▸ ⟨by omega, rfl, fun _ hj => by omega⟩⟩

/-- Exact height `0` for `S₂` characterizes `1`. -/
theorem isHappyHeight_zero_iff {b a : ℕ} : IsHappyHeight b a 0 ↔ a = 1 := by
  rw [isHappyHeight_iff]
  exact ⟨fun ⟨_, h, _⟩ => by simpa using h, fun h => h ▸ ⟨by omega, rfl, fun _ hj => by omega⟩⟩

/-- Recursive characterization of positive elated height. -/
theorem isElatedHeight_succ_iff {b a k : ℕ} :
    IsElatedHeight b a (k + 1) ↔ 0 < a ∧ a ≠ 1 ∧ IsElatedHeight b (E₂ b a) k := by
  rw [isElatedHeight_iff, isElatedHeight_iff]; exact height_succ_iff_aux (fun _ => E₂_pos)

/-- Recursive characterization of positive happy height. -/
theorem isHappyHeight_succ_iff {b a k : ℕ} :
    IsHappyHeight b a (k + 1) ↔ 0 < a ∧ a ≠ 1 ∧ IsHappyHeight b (S₂ b a) k := by
  rw [isHappyHeight_iff, isHappyHeight_iff]; exact height_succ_iff_aux (fun _ => S₂_pos)

/-- Every number with a finite elated height is $b$-elated. -/
theorem isElated_of_isElatedHeight {b a k : ℕ} (h : IsElatedHeight b a k) : IsElated b a := by
  rw [isElatedHeight_iff] at h; rw [isElated_iff]; exact ⟨h.1, k, h.2.1⟩

/-- Every number with a finite happy height is $b$-happy. -/
theorem isHappy_of_isHappyHeight {b a k : ℕ} (h : IsHappyHeight b a k) : IsHappy b a := by
  rw [isHappyHeight_iff] at h; rw [isHappy_iff]; exact ⟨h.1, k, h.2.1⟩

private lemma one_lt_repunitShift_zero {b a : ℕ} (hb : 2 ≤ b) (ha : 2 ≤ a) :
    1 < repunitShift 0 b a := by
  obtain ⟨t, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
  rw [repunitShift_zero_succ]
  have hpos : 0 < repunitShift 0 b t := repunitShift_pos hb (by omega)
  nlinarith

/-- For every base $b \ge 2$ and every $k \ge 0$, there exists a $b$-elated number of height $k$. -/
theorem exists_isElatedHeight {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    ∃ a : ℕ, IsElatedHeight b a k := by
  induction k with
  | zero => exact ⟨1, isElatedHeight_zero_iff.mpr rfl⟩
  | succ k ih =>
    cases k with
    | zero =>
      exact ⟨b, isElatedHeight_succ_iff.mpr
        ⟨by omega, by omega, isElatedHeight_zero_iff.mpr (E₂_self hb)⟩⟩
    | succ m =>
      rcases ih with ⟨a, ha⟩
      have ha_s := isElatedHeight_succ_iff.mp ha
      have hgt := one_lt_repunitShift_zero hb (by omega : 2 ≤ a)
      exact ⟨repunitShift 0 b a, isElatedHeight_succ_iff.mpr
        ⟨by omega, by omega, by rwa [E₂_repunitShift hb (by omega)]⟩⟩

/-- For every base $b \ge 2$ and every $k \ge 0$, there exists a $b$-happy number of height $k$. -/
theorem exists_isHappyHeight {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    ∃ a : ℕ, IsHappyHeight b a k := by
  induction k with
  | zero => exact ⟨1, isHappyHeight_zero_iff.mpr rfl⟩
  | succ k ih =>
    cases k with
    | zero =>
      exact ⟨b, isHappyHeight_succ_iff.mpr
        ⟨by omega, by omega, isHappyHeight_zero_iff.mpr (S₂_self hb)⟩⟩
    | succ m =>
      rcases ih with ⟨a, ha⟩
      have ha_s := isHappyHeight_succ_iff.mp ha
      have hgt := one_lt_repunitShift_zero hb (by omega : 2 ≤ a)
      exact ⟨repunitShift 0 b a, isHappyHeight_succ_iff.mpr
        ⟨by omega, by omega, by rwa [S₂_repunitShift hb]⟩⟩

/-- The smallest $b$-elated number $\varepsilon_{k,b}$ of exact height $k$ (returning `0` when
$b < 2$). -/
noncomputable def minElated (b k : ℕ) : ℕ :=
  if hb : 2 ≤ b then @Nat.find _ (Classical.decPred _) (exists_isElatedHeight hb k) else 0

/-- The smallest $b$-happy number of exact height $k$ (returning `0` when $b < 2$). -/
noncomputable def minHappy (b k : ℕ) : ℕ :=
  if hb : 2 ≤ b then @Nat.find _ (Classical.decPred _) (exists_isHappyHeight hb k) else 0

/-- `minElated b k` is a $b$-elated number of exact height `k`. -/
theorem minElated_spec {b k : ℕ} (hb : 2 ≤ b) : IsElatedHeight b (minElated b k) k := by
  simp only [minElated, hb, ↓reduceDIte]
  exact @Nat.find_spec _ (Classical.decPred _) (exists_isElatedHeight hb k)

/-- `minElated b k` is at most every $b$-elated number of height `k`. -/
theorem minElated_le {b a k : ℕ} (hb : 2 ≤ b) (ha : IsElatedHeight b a k) :
    minElated b k ≤ a := by
  simp only [minElated, hb, ↓reduceDIte]
  exact @Nat.find_min' _ (Classical.decPred _) (exists_isElatedHeight hb k) a ha

/-- Characterization of `minElated b k` by height and minimality. -/
theorem minElated_eq_of {b a k : ℕ} (hb : 2 ≤ b) (ha : IsElatedHeight b a k)
    (hmin : ∀ n, IsElatedHeight b n k → a ≤ n) : minElated b k = a :=
  le_antisymm (minElated_le hb ha) (hmin _ (minElated_spec hb))

/-- `minHappy b k` is a $b$-happy number of exact height `k`. -/
theorem minHappy_spec {b k : ℕ} (hb : 2 ≤ b) : IsHappyHeight b (minHappy b k) k := by
  simp only [minHappy, hb, ↓reduceDIte]
  exact @Nat.find_spec _ (Classical.decPred _) (exists_isHappyHeight hb k)

/-- `minHappy b k` is at most every $b$-happy number of height `k`. -/
theorem minHappy_le {b a k : ℕ} (hb : 2 ≤ b) (ha : IsHappyHeight b a k) :
    minHappy b k ≤ a := by
  simp only [minHappy, hb, ↓reduceDIte]
  exact @Nat.find_min' _ (Classical.decPred _) (exists_isHappyHeight hb k) a ha

/-- Characterization of `minHappy b k` by height and minimality. -/
theorem minHappy_eq_of {b a k : ℕ} (hb : 2 ≤ b) (ha : IsHappyHeight b a k)
    (hmin : ∀ n, IsHappyHeight b n k → a ≤ n) : minHappy b k = a :=
  le_antisymm (minHappy_le hb ha) (hmin _ (minHappy_spec hb))

/-- For all $b \ge 2$, $\varepsilon_{0,b} = 1$. -/
@[simp] theorem minElated_zero {b : ℕ} (hb : 2 ≤ b) : minElated b 0 = 1 :=
  minElated_eq_of hb (isElatedHeight_zero_iff.mpr rfl) fun _ hn => by
    rw [isElatedHeight_zero_iff.mp hn]

/-- For all $b \ge 2$, $\varepsilon_{1,b} = b$. -/
@[simp] theorem minElated_one {b : ℕ} (hb : 2 ≤ b) : minElated b 1 = b := by
  apply minElated_eq_of hb
  · exact isElatedHeight_succ_iff.mpr ⟨by omega, by omega, isElatedHeight_zero_iff.mpr (E₂_self hb)⟩
  · intro n hn; rw [isElatedHeight_succ_iff, isElatedHeight_zero_iff] at hn
    by_contra hlt; push Not at hlt
    have he := E₂_of_lt hn.1 hlt
    have hcube : 8 ≤ n ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ n) 3)
    omega

/-- For all $b \ge 2$, the minimal $b$-happy number of height $0$ is $1$. -/
@[simp] theorem minHappy_zero {b : ℕ} (hb : 2 ≤ b) : minHappy b 0 = 1 :=
  minHappy_eq_of hb (isHappyHeight_zero_iff.mpr rfl) fun _ hn => by
    rw [isHappyHeight_zero_iff.mp hn]

/-- For all $b \ge 2$, the minimal $b$-happy number of height $1$ is $b$. -/
@[simp] theorem minHappy_one {b : ℕ} (hb : 2 ≤ b) : minHappy b 1 = b := by
  apply minHappy_eq_of hb
  · exact isHappyHeight_succ_iff.mpr ⟨by omega, by omega, isHappyHeight_zero_iff.mpr (S₂_self hb)⟩
  · intro n hn; rw [isHappyHeight_succ_iff, isHappyHeight_zero_iff] at hn
    by_contra hlt; push Not at hlt
    have hs := S₂_of_lt hn.1 hlt
    have hsq : 4 ≤ n ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ n) 2)
    omega

/-! ### Structural digit properties of `minElated` and `minHappy` -/

private lemma drop_zero_strict_lt {b : ℕ} (hb : 2 ≤ b) {p q : List ℕ}
    (hp : p ≠ []) (hhead : 0 < p.head hp) (hlt : ∀ d ∈ p ++ 0 :: q, d < b) :
    0 < Nat.ofDigits b (p ++ q).reverse ∧
      Nat.ofDigits b (p ++ q).reverse < Nat.ofDigits b (p ++ 0 :: q).reverse ∧
      leadingDigit b (Nat.ofDigits b (p ++ q).reverse) =
        leadingDigit b (Nat.ofDigits b (p ++ 0 :: q).reverse) ∧
      S₂ b (Nat.ofDigits b (p ++ q).reverse) = S₂ b (Nat.ofDigits b (p ++ 0 :: q).reverse) := by
  have hda' : Nat.digits b (Nat.ofDigits b (p ++ q).reverse) = (p ++ q).reverse :=
    Nat.digits_ofDigits b (by omega) _
      (fun d hd => hlt d (by
        simp only [List.mem_reverse, List.mem_append, List.mem_cons] at hd ⊢; tauto))
      (fun _ => by
        rw [List.getLast_reverse, List.head_append_of_ne_nil hp]; exact Nat.ne_of_gt hhead)
  have hda : Nat.digits b (Nat.ofDigits b (p ++ 0 :: q).reverse) = (p ++ 0 :: q).reverse :=
    Nat.digits_ofDigits b (by omega) _ (fun d hd => hlt d (List.mem_reverse.mp hd))
      (fun _ => by
        rw [List.getLast_reverse, List.head_append_of_ne_nil hp]; exact Nat.ne_of_gt hhead)
  have hpos' := ofDigits_pos_of_head_pos hb (List.append_ne_nil_of_left_ne_nil hp q)
    (by rwa [List.head_append_of_ne_nil hp])
  have hlt_a : Nat.ofDigits b (p ++ q).reverse < Nat.ofDigits b (p ++ 0 :: q).reverse := by
    rw [List.reverse_append, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append, ofDigits_append, ofDigits_append, Nat.ofDigits_cons, zero_add]
    have hpos_p : 0 < Nat.ofDigits b p.reverse := ofDigits_pos_of_head_pos hb hp hhead
    have hmul : Nat.ofDigits b p.reverse < b * Nat.ofDigits b p.reverse := by nlinarith
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hmul (pow_pos (by omega) _)) _
  refine ⟨hpos', hlt_a, ?_, ?_⟩
  · rw [leadingDigit_eq_getLast (Nat.ne_of_gt hpos'),
      leadingDigit_eq_getLast (Nat.ne_of_gt (lt_trans hpos' hlt_a))]
    simp only [hda', hda, List.getLast_reverse, List.head_append_of_ne_nil hp]
  · simp only [S₂_def, hda', hda, List.map_reverse, List.sum_reverse, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, zero_pow (by omega : 2 ≠ 0), zero_add]

private lemma swap_adjacent_strict_lt {b d₁ d₂ : ℕ} (hb : 2 ≤ b) {p q : List ℕ}
    (hd : d₂ < d₁) (hhead : 0 < (p ++ d₂ :: d₁ :: q).head (by simp))
    (hlt : ∀ d ∈ p ++ d₁ :: d₂ :: q, d < b) :
    0 < Nat.ofDigits b (p ++ d₂ :: d₁ :: q).reverse ∧
      Nat.ofDigits b (p ++ d₂ :: d₁ :: q).reverse <
        Nat.ofDigits b (p ++ d₁ :: d₂ :: q).reverse ∧
      S₂ b (Nat.ofDigits b (p ++ d₂ :: d₁ :: q).reverse) =
        S₂ b (Nat.ofDigits b (p ++ d₁ :: d₂ :: q).reverse) ∧
      (p ≠ [] → leadingDigit b (Nat.ofDigits b (p ++ d₂ :: d₁ :: q).reverse) =
        leadingDigit b (Nat.ofDigits b (p ++ d₁ :: d₂ :: q).reverse)) := by
  have hhead0 : 0 < (p ++ d₁ :: d₂ :: q).head (by simp) := by
    cases p with | nil => simp at hhead ⊢; omega | cons x xs => simpa using hhead
  have hda' : Nat.digits b (Nat.ofDigits b (p ++ d₂ :: d₁ :: q).reverse) =
      (p ++ d₂ :: d₁ :: q).reverse :=
    Nat.digits_ofDigits b (by omega) _
      (fun d h => hlt d (by
        simp only [List.mem_reverse, List.mem_append, List.mem_cons] at h ⊢; tauto))
      (fun _ => by rw [List.getLast_reverse]; exact Nat.ne_of_gt hhead)
  have hda : Nat.digits b (Nat.ofDigits b (p ++ d₁ :: d₂ :: q).reverse) =
      (p ++ d₁ :: d₂ :: q).reverse :=
    Nat.digits_ofDigits b (by omega) _ (fun d h => hlt d (List.mem_reverse.mp h))
      (fun _ => by rw [List.getLast_reverse]; exact Nat.ne_of_gt hhead0)
  have hpos' := ofDigits_pos_of_head_pos hb (by simp) hhead
  have hlt_a : Nat.ofDigits b (p ++ d₂ :: d₁ :: q).reverse <
      Nat.ofDigits b (p ++ d₁ :: d₂ :: q).reverse := by
    have hr1 : (p ++ d₁ :: d₂ :: q).reverse = q.reverse ++ d₂ :: d₁ :: p.reverse := by simp
    have hr2 : (p ++ d₂ :: d₁ :: q).reverse = q.reverse ++ d₁ :: d₂ :: p.reverse := by simp
    rw [hr1, hr2, ofDigits_append, ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_cons,
      Nat.ofDigits_cons, Nat.ofDigits_cons]
    have hstep : d₁ + b * (d₂ + b * Nat.ofDigits b p.reverse) <
        d₂ + b * (d₁ + b * Nat.ofDigits b p.reverse) := by nlinarith
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hstep (pow_pos (by omega) _)) _
  refine ⟨hpos', hlt_a, ?_, fun hp => ?_⟩
  · simp only [S₂_def, hda', hda, List.map_reverse, List.sum_reverse, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons]; ring
  · rw [leadingDigit_eq_getLast (Nat.ne_of_gt hpos'),
      leadingDigit_eq_getLast (Nat.ne_of_gt (lt_trans hpos' hlt_a))]
    simp only [hda', hda, List.getLast_reverse, List.head_append_of_ne_nil hp]

/-- For $b \ge 2$ and $k \ge 2$, the non-leading base-$b$ digits of $\varepsilon_{k,b}$ are
nonzero and in nondecreasing order. -/
theorem minElated_tail_pos_and_pairwise {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) :
    (∀ d ∈ (digitsBE b (minElated b k)).tail, 0 < d) ∧
      ((digitsBE b (minElated b k)).tail).Pairwise (· ≤ ·) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  set a := minElated b (m + 2)
  have ha_s := isElatedHeight_succ_iff.mp (minElated_spec (k := m + 2) hb)
  have hEa_ne1 : E₂ b a ≠ 1 := (isElatedHeight_succ_iff.mp ha_s.2.2).2.1
  have hD := digitsBE_eq_cons_tail (b := b) ha_s.1
  have hof : Nat.ofDigits b (digitsBE b a).reverse = a := by
    simp [digitsBE_def, Nat.ofDigits_digits]
  have hltD : ∀ d ∈ digitsBE b a, d < b := fun _ => digitsBE_lt_base hb
  have hcontra : ∀ a', 0 < a' → a' < a → E₂ b a' = E₂ b a → False := fun a' hp hl hE => by
    have hne1 : a' ≠ 1 := fun h1 => hEa_ne1 (by rw [← hE, h1, E₂_one hb])
    have hle : a ≤ a' := minElated_le hb (isElatedHeight_succ_iff.mpr ⟨hp, hne1, hE ▸ ha_s.2.2⟩)
    omega
  constructor
  · intro d hd; by_contra h0; have hd0 : d = 0 := by omega
    subst hd0; rcases List.append_of_mem hd with ⟨p, q, hpq⟩
    have hD' : digitsBE b a = (leadingDigit b a :: p) ++ 0 :: q := by rw [hD, hpq]; rfl
    have hdr := drop_zero_strict_lt hb (p := leadingDigit b a :: p) (q := q)
      (List.cons_ne_nil _ _) (by simpa using leadingDigit_pos (b := b) ha_s.1)
      (fun x hx => hltD x (by rwa [hD']))
    rw [← hD', hof] at hdr
    exact hcontra _ hdr.1 hdr.2.1 (by simp only [E₂_def, hdr.2.2.1, hdr.2.2.2])
  · by_contra hnp; rcases exists_adjacent_gt_of_not_pairwise hnp with ⟨p, d₁, d₂, q, hpq, hlt⟩
    have hD' : digitsBE b a = (leadingDigit b a :: p) ++ d₁ :: d₂ :: q := by rw [hD, hpq]; rfl
    have hsw := swap_adjacent_strict_lt hb (p := leadingDigit b a :: p) (q := q) hlt
      (by simpa using leadingDigit_pos (b := b) ha_s.1) (fun x hx => hltD x (by rwa [hD']))
    rw [← hD', hof] at hsw
    exact hcontra _ hsw.1 hsw.2.1
      (by simp only [E₂_def, hsw.2.2.2 (List.cons_ne_nil _ _), hsw.2.2.1])

/-- For $b \ge 2$ and $k \ge 2$, the minimal $b$-happy number of height $k$ is fully $b$-basic. -/
theorem minHappy_isFullyBasic {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) :
    IsFullyBasic b (minHappy b k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  set a := minHappy b (m + 2)
  have ha_s := isHappyHeight_succ_iff.mp (minHappy_spec (k := m + 2) hb)
  have hSa_ne1 : S₂ b a ≠ 1 := (isHappyHeight_succ_iff.mp ha_s.2.2).2.1
  have hD := digitsBE_eq_cons_tail (b := b) ha_s.1
  have hof : Nat.ofDigits b (digitsBE b a).reverse = a := by
    simp [digitsBE_def, Nat.ofDigits_digits]
  have hltD : ∀ d ∈ digitsBE b a, d < b := fun _ => digitsBE_lt_base hb
  have hcontra : ∀ a', 0 < a' → a' < a → S₂ b a' = S₂ b a → False := fun a' hp hl hS => by
    have hne1 : a' ≠ 1 := fun h1 => hSa_ne1 (by rw [← hS, h1, S₂_one hb])
    have hle : a ≤ a' := minHappy_le hb (isHappyHeight_succ_iff.mpr ⟨hp, hne1, hS ▸ ha_s.2.2⟩)
    omega
  have hposD : ∀ d ∈ digitsBE b a, 0 < d := fun d hd => by
    rw [hD] at hd; rcases List.mem_cons.mp hd with rfl | hd'
    · exact leadingDigit_pos (b := b) ha_s.1
    · by_contra h0; have hd0 : d = 0 := by omega
      subst hd0; rcases List.append_of_mem hd' with ⟨p, q, hpq⟩
      have hD' : digitsBE b a = (leadingDigit b a :: p) ++ 0 :: q := by rw [hD, hpq]; rfl
      have hdr := drop_zero_strict_lt hb (p := leadingDigit b a :: p) (q := q)
        (List.cons_ne_nil _ _) (by simpa using leadingDigit_pos (b := b) ha_s.1)
        (fun x hx => hltD x (by rwa [hD']))
      rw [← hD', hof] at hdr; exact hcontra _ hdr.1 hdr.2.1 hdr.2.2.2
  rw [isFullyBasic_iff]; refine ⟨ha_s.1, hposD, ?_⟩
  by_contra hnp; rcases exists_adjacent_gt_of_not_pairwise hnp with ⟨p, d₁, d₂, q, hpq, hlt⟩
  have hhead' : 0 < (p ++ d₂ :: d₁ :: q).head (by simp) := by
    cases p with
    | nil => exact hposD d₂ (by rw [hpq]; simp)
    | cons x xs => exact hposD x (by rw [hpq]; simp)
  have hsw := swap_adjacent_strict_lt hb (p := p) (q := q) hlt hhead'
    (fun x hx => hltD x (by rwa [hpq]))
  rw [← hpq, hof] at hsw; exact hcontra _ hsw.1 hsw.2.1 hsw.2.2.1

/-! ### Base-2 and Base-3 Height Recurrences -/

/-- For every $k \ge 1$, the minimal $2$-elated number of height $k + 1$ satisfies
$\varepsilon_{k+1,2} = \sum_{i=0}^{\varepsilon_{k,2} - 1} 2^i = 2^{\varepsilon_{k,2}} - 1$. -/
theorem minElated_two_succ {k : ℕ} (hk : 1 ≤ k) :
    minElated 2 (k + 1) = ∑ i ∈ Finset.range (minElated 2 k), 2 ^ i ∧
      minElated 2 (k + 1) = 2 ^ (minElated 2 k) - 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set m := minElated 2 (k' + 1)
  have hm_spec : IsElatedHeight 2 m (k' + 1) := minElated_spec (by omega)
  have hm_s := isElatedHeight_succ_iff.mp hm_spec
  have hrep_sum : repunitShift 0 2 m = ∑ i ∈ Finset.range m, 2 ^ i := by
    rw [repunitShift_def, zero_add, Nat.Ico_zero_eq_range]
  have hrep_pow : repunitShift 0 2 m = 2 ^ m - 1 := by
    simpa using mul_repunitShift_zero_eq_pow_sub_one (b := 2) (by omega) m
  have hx_h : IsElatedHeight 2 (2 ^ m - 1) (k' + 2) := by
    rw [← hrep_pow, isElatedHeight_succ_iff, E₂_repunitShift (by omega) (by omega)]
    have hgt := one_lt_repunitShift_zero (b := 2) (by omega) (by omega : 2 ≤ m)
    exact ⟨by omega, by omega, hm_spec⟩
  have hmin : minElated 2 (k' + 2) = 2 ^ m - 1 := by
    apply minElated_eq_of (by omega) hx_h
    intro a ha; have ha_s := isElatedHeight_succ_iff.mp ha
    have hm_le : m ≤ E₂ 2 a := minElated_le (by omega) ha_s.2.2
    have hlead : leadingDigit 2 a = 1 := by
      have := leadingDigit_pos (b := 2) ha_s.1
      have := leadingDigit_lt (b := 2) (by omega) ha_s.1; omega
    have hE2 : E₂ 2 a = S₂ 2 a := by simp [E₂_def, hlead]
    by_contra hlt; push Not at hlt
    have hlen : (Nat.digits 2 a).length ≤ m :=
      (Nat.digits_length_le_iff (by omega) a).mpr (by omega)
    have hdig_le : ∀ d ∈ Nat.digits 2 a, d ≤ 1 := fun d hd => by
      have := Nat.digits_lt_base (b := 2) (by omega) hd; omega
    have hsum_le := list_sum_sq_le_mul hdig_le
    have hlen_eq : (Nat.digits 2 a).length = m := by rw [S₂_def] at hE2; omega
    have hsum_eq : ((Nat.digits 2 a).map (· ^ 2)).sum = (Nat.digits 2 a).length * 1 ^ 2 := by
      rw [S₂_def] at hE2; omega
    have hdig_eq : Nat.digits 2 a = List.replicate m 1 := by
      rw [← hlen_eq]; exact list_eq_replicate_of_sum_sq_eq hdig_le hsum_eq
    have ha_eq : a = 2 ^ m - 1 := by
      rw [← Nat.ofDigits_digits 2 a, hdig_eq, ← digits_repunitShift_zero (b := 2) (by omega) m,
        Nat.ofDigits_digits, hrep_pow]
    omega
  exact ⟨by rw [hmin, ← hrep_pow, hrep_sum], hmin⟩

private lemma E₂_three_lt_81 {a : ℕ} (ha : a < 81) : E₂ 3 a < 81 := by
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · simp
  · have hlen : (Nat.digits 3 a).length ≤ 4 :=
      (Nat.digits_length_le_iff (by omega) a).mpr (by omega)
    have hlead : leadingDigit 3 a ≤ 2 := by
      have := leadingDigit_lt (b := 3) (by omega) hpos; omega
    have hS : S₂ 3 a ≤ (Nat.digits 3 a).length * 2 ^ 2 :=
      list_sum_sq_le_mul (fun d hd => by have := Nat.digits_lt_base (b := 3) (by omega) hd; omega)
    rw [E₂_def]; nlinarith

private lemma E₂_three_iter_eq_fuel {a : ℕ} (ha : a < 81) (k : ℕ) :
    (E₂ 3)^[k] a = (E₂Fuel 3 4)^[k] a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ← E₂Fuel_eq (b := 3) (fuel := 4) (by omega) (by omega)]
    rw [E₂Fuel_eq (b := 3) (fuel := 4) (by omega) (by omega)]
    exact ih (E₂_three_lt_81 ha)

private lemma no_height2_lt_13 :
    ∀ a : Fin 13, a.val = 0 ∨ (E₂Fuel 3 4)^[0] a.val = 1 ∨ (E₂Fuel 3 4)^[1] a.val = 1 ∨
      (E₂Fuel 3 4)^[2] a.val ≠ 1 := by decide

private lemma no_height3_lt_53 :
    ∀ a : Fin 53, a.val = 0 ∨ (E₂Fuel 3 4)^[0] a.val = 1 ∨ (E₂Fuel 3 4)^[1] a.val = 1 ∨
      (E₂Fuel 3 4)^[2] a.val = 1 ∨ (E₂Fuel 3 4)^[3] a.val ≠ 1 := by decide

/-- The smallest $3$-elated number of height $2$ is $13$ ($111_3$). -/
theorem minElated_three_two : minElated 3 2 = 13 := by
  apply minElated_eq_of (by omega)
  · rw [isElatedHeight_iff]
    refine ⟨by omega, by rw [E₂_three_iter_eq_fuel (by omega)]; rfl, fun j hj => ?_⟩
    rw [E₂_three_iter_eq_fuel (by omega)]; interval_cases j <;> decide
  · intro n hn; by_contra hlt; push Not at hlt
    rw [isElatedHeight_iff] at hn
    have h0 : n ≠ 0 := by omega
    have h1 : (E₂Fuel 3 4)^[0] n ≠ 1 := by
      rw [← E₂_three_iter_eq_fuel (by omega)]; exact hn.2.2 0 (by omega)
    have h2 : (E₂Fuel 3 4)^[1] n ≠ 1 := by
      rw [← E₂_three_iter_eq_fuel (by omega)]; exact hn.2.2 1 (by omega)
    have h3 : (E₂Fuel 3 4)^[2] n = 1 := by
      rw [← E₂_three_iter_eq_fuel (by omega)]; exact hn.2.1
    rcases no_height2_lt_13 ⟨n, hlt⟩ with h | h | h | h <;> contradiction

/-- The smallest $3$-elated number of height $3$ is $53$ ($1222_3$). -/
theorem minElated_three_three : minElated 3 3 = 53 := by
  apply minElated_eq_of (by omega)
  · rw [isElatedHeight_iff]
    refine ⟨by omega, by rw [E₂_three_iter_eq_fuel (by omega)]; rfl, fun j hj => ?_⟩
    rw [E₂_three_iter_eq_fuel (by omega)]; interval_cases j <;> decide
  · intro n hn; by_contra hlt; push Not at hlt
    rw [isElatedHeight_iff] at hn
    have h0 : n ≠ 0 := by omega
    have h1 : (E₂Fuel 3 4)^[0] n ≠ 1 := by
      rw [← E₂_three_iter_eq_fuel (by omega)]; exact hn.2.2 0 (by omega)
    have h2 : (E₂Fuel 3 4)^[1] n ≠ 1 := by
      rw [← E₂_three_iter_eq_fuel (by omega)]; exact hn.2.2 1 (by omega)
    have h3 : (E₂Fuel 3 4)^[2] n ≠ 1 := by
      rw [← E₂_three_iter_eq_fuel (by omega)]; exact hn.2.2 2 (by omega)
    have h4 : (E₂Fuel 3 4)^[3] n = 1 := by
      rw [← E₂_three_iter_eq_fuel (by omega)]; exact hn.2.1
    rcases no_height3_lt_53 ⟨n, hlt⟩ with h | h | h | h | h <;> contradiction

private lemma minElated_three_step {k : ℕ} (hk : 2 ≤ k) (hdvd : 4 ∣ (minElated 3 k - 1)) :
    minElated 3 (k + 1) = 2 * 3 ^ ((minElated 3 k - 1) / 4) - 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set m := minElated 3 (k' + 1)
  set q := (m - 1) / 4
  set x := 2 * 3 ^ q - 1
  have hm_spec : IsElatedHeight 3 m (k' + 1) := minElated_spec (by omega)
  have hm_s := isElatedHeight_succ_iff.mp hm_spec
  have hm_eq : 1 + q * 4 = m := by have := Nat.mul_div_cancel' hdvd; omega
  have hx_pow : 3 ≤ 3 ^ q :=
    le_trans (by norm_num : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ q))
  have hEx : E₂ 3 x = m := by
    simpa [x, hm_eq] using E₂_mul_pow_sub_one (b := 3) (p := 2) (q := q) (by omega) (by omega)
  apply minElated_eq_of (by omega)
    (isElatedHeight_succ_iff.mpr ⟨by omega, by omega, hEx ▸ hm_spec⟩)
  intro a ha; by_contra hlt; push Not at hlt
  have ha_s := isElatedHeight_succ_iff.mp ha
  have hlead1 : leadingDigit 3 a = 1 := by
    have := leadingDigit_pos (b := 3) ha_s.1
    have := leadingDigit_lt (b := 3) (by omega) ha_s.1
    rcases (IsElated.odd_and_odd_leadingDigit (b := 3) (by omega) (by decide)
      (isElated_of_isElatedHeight ha)).2 with ⟨t, ht⟩; omega
  have hlen : (Nat.digits 3 a).length ≤ q + 1 :=
    (Nat.digits_length_le_iff (by omega) a).mpr (by rw [pow_succ']; omega)
  have hne : Nat.digits 3 a ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt ha_s.1)
  have hdecomp : Nat.digits 3 a = (Nat.digits 3 a).dropLast ++ [1] := by
    have hlast : (Nat.digits 3 a).getLast hne = 1 := by
      rw [← leadingDigit_eq_getLast (Nat.ne_of_gt ha_s.1), hlead1]
    conv_lhs => rw [← List.dropLast_append_getLast hne, hlast]
  set L := (Nat.digits 3 a).dropLast
  have hL_len : L.length ≤ q := by
    have : (Nat.digits 3 a).length = L.length + 1 := by rw [hdecomp]; simp
    omega
  have hL_le : ∀ d ∈ L, d ≤ 2 := fun d hd => by
    have := Nat.digits_lt_base (b := 3) (d := d) (by omega) (by rw [hdecomp]; simp [hd]); omega
  have hS_a : S₂ 3 a = (L.map (· ^ 2)).sum + 1 := by rw [S₂_def]; rw [hdecomp]; simp
  have hE_a : E₂ 3 a = S₂ 3 a := by simp [E₂_def, hlead1]
  have hm_le : m ≤ E₂ 3 a := minElated_le (by omega) ha_s.2.2
  have hL_sum_le := list_sum_sq_le_mul hL_le
  have hL_len_eq : L.length = q := by omega
  have hL_eq : L = List.replicate q 2 := by
    rw [← hL_len_eq]; exact list_eq_replicate_of_sum_sq_eq hL_le (by omega)
  have hdig_eq : Nat.digits 3 a = Nat.digits 3 x := by
    rw [hdecomp, hL_eq, digits_mul_pow_sub_one (b := 3) (p := 2) (q := q) (by omega) (by omega)]
    simp
  have ha_eq : a = x := by rw [← Nat.ofDigits_digits 3 a, hdig_eq, Nat.ofDigits_digits]
  omega

/-- For every $k \ge 2$, $4 \mid (\varepsilon_{k,3} - 1)$ and
$\varepsilon_{k+1,3} = 2 \cdot 3^{(\varepsilon_{k,3} - 1)/4} - 1$. -/
theorem minElated_three_succ {k : ℕ} (hk : 2 ≤ k) :
    4 ∣ (minElated 3 k - 1) ∧
      minElated 3 (k + 1) = 2 * 3 ^ ((minElated 3 k - 1) / 4) - 1 := by
  induction k, hk using Nat.le_induction with
  | base => rw [minElated_three_two, minElated_three_three]; norm_num
  | succ k hk ih =>
    have hdvd : 4 ∣ (minElated 3 (k + 1) - 1) := by
      rw [ih.2]
      rcases ((by decide : Odd 3).pow (n := (minElated 3 k - 1) / 4)) with ⟨t, ht⟩
      exact ⟨t, by omega⟩
    exact ⟨hdvd, minElated_three_step (by omega) hdvd⟩

/-! ### Bounding non-$(b - 1)$ digits via Lagrange's four-square theorem -/

private lemma list_split_top_count_sum_sq (b : ℕ) (L : List ℕ) :
    L.length = L.countP (· ≠ b - 1) + L.countP (· == b - 1) ∧
      (L.map (· ^ 2)).sum =
        ((L.filter (· ≠ b - 1)).map (· ^ 2)).sum + L.countP (· == b - 1) * (b - 1) ^ 2 := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    by_cases h : d = b - 1
    · subst h
      simp only [List.length_cons, List.countP_cons, beq_self_eq_true, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons,
        List.filter_cons, ih.1, ih.2]
      constructor <;> ring
    · have hbeq : (d == b - 1) = false := beq_false_of_ne h
      simp only [List.length_cons, List.countP_cons, ne_eq, h, not_false_eq_true, decide_true,
        ↓reduceIte, hbeq, Bool.false_eq_true, List.map_cons, List.sum_cons, List.filter_cons,
        ih.1, ih.2]
      constructor <;> ring

private lemma filter_ne_zero_sum_sq (L : List ℕ) :
    ((L.filter (fun x => decide (x ≠ 0))).map (· ^ 2)).sum = (L.map (· ^ 2)).sum := by
  induction L with
  | nil => simp
  | cons d ds ih =>
    rw [List.filter_cons]
    by_cases h : d = 0
    · subst h; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, zero_pow (by omega : 2 ≠ 0), zero_add]; exact ih
    · simp only [ne_eq, h, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
        List.sum_cons, ih]

/-- For $b \ge 3$, $a > 0$, and $u \in \mathscr{S}_{2,b}(a)$, the number of non-$(b - 1)$ base-$b$
digits of $u$ is strictly less than $2b$. -/
theorem nonTopCount_lt_two_mul {b a u : ℕ} (hb : 3 ≤ b) (ha : 0 < a)
    (hu : u ∈ minPreimage b a) : nonTopCount b u < 2 * b := by
  rcases (mem_minPreimage_iff b a u).mp hu with ⟨_, hu_S2, hu_min⟩
  set D := digitsBE b u
  set A := D.filter (· ≠ b - 1)
  set ℓ := D.countP (· == b - 1)
  have hsplit := list_split_top_count_sum_sq b D
  have ht_eq : nonTopCount b u = A.length := by rw [nonTopCount_def, List.countP_eq_length_filter]
  have hD_len : D.length = nonTopCount b u + ℓ := by rw [nonTopCount_def]; exact hsplit.1
  have hS_A_eq : a = (A.map (· ^ 2)).sum + ℓ * (b - 1) ^ 2 := by
    rw [← hu_S2, S₂_eq_sum_digitsBE]; exact hsplit.2
  have hA_le : ∀ d ∈ A, d ≤ b - 2 := fun d hd => by
    rw [List.mem_filter] at hd
    have hlt := digitsBE_lt_base (by omega) hd.1
    have hne : d ≠ b - 1 := by simpa using hd.2
    omega
  have hSA_bound : (A.map (· ^ 2)).sum ≤ nonTopCount b u * (b - 2) ^ 2 := by
    rw [ht_eq]; exact list_sum_sq_le_mul hA_le
  have hs_pos : 0 < (b - 1) ^ 2 := Nat.pow_pos (by omega)
  set SA := (A.map (· ^ 2)).sum
  set q := SA / (b - 1) ^ 2
  set r := SA % (b - 1) ^ 2
  have hqr : (b - 1) ^ 2 * q + r = SA := Nat.div_add_mod SA ((b - 1) ^ 2)
  have hr_lt : r < (b - 1) ^ 2 := Nat.mod_lt SA hs_pos
  rcases Nat.sum_four_squares r with ⟨c₁, c₂, c₃, c₄, hc⟩
  set L0 := [c₁, c₂, c₃, c₄]
  set C := (L0.filter (fun x => decide (x ≠ 0))).mergeSort (· ≤ ·)
  set M := C ++ List.replicate (q + ℓ) (b - 1)
  have hC_perm : C.Perm (L0.filter (fun x => decide (x ≠ 0))) := List.mergeSort_perm _ _
  have hC_len : C.length ≤ 4 := by
    rw [hC_perm.length_eq]; exact le_trans (List.length_filter_le _ _) le_rfl
  have hC_mem : ∀ c ∈ C, 0 < c ∧ c < b - 1 := fun c hcm => by
    have hmem := List.mem_filter.mp (hC_perm.subset hcm)
    have hc_ne : c ≠ 0 := by simpa using hmem.2
    have hcsq : c ^ 2 < (b - 1) ^ 2 := by
      simp only [L0, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem.1 with rfl | rfl | rfl | rfl <;> omega
    exact ⟨Nat.pos_of_ne_zero hc_ne, by nlinarith⟩
  have hC_pw : C.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun x y : ℕ => decide (x ≤ y))
      (trans := fun _ _ _ h1 h2 =>
        decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (total := fun x y => by by_cases h : x ≤ y <;> simp [h]; omega) _).imp
      (fun h => of_decide_eq_true h)
  have hM_pw : M.Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    refine ⟨hC_pw, List.pairwise_replicate.mpr (Or.inr le_rfl), fun x hx y hy => ?_⟩
    rw [List.mem_replicate] at hy; have := (hC_mem x hx).2; omega
  have hM_bounds : ∀ d ∈ M, 0 < d ∧ d < b := fun d hd => by
    rcases List.mem_append.mp hd with hd | hd
    · have := hC_mem d hd; exact ⟨this.1, by omega⟩
    · rw [List.mem_replicate] at hd; omega
  have hC_sum : (C.map (· ^ 2)).sum = r := by
    rw [(hC_perm.map (· ^ 2)).sum_eq, filter_ne_zero_sum_sq]
    simp only [L0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; linarith
  have hM_sum : (M.map (· ^ 2)).sum = a := by
    simp only [M, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      smul_eq_mul, hC_sum]; rw [hS_A_eq, ← hqr]; ring
  have hM_ne : M ≠ [] := fun hempty => by rw [hempty] at hM_sum; simp at hM_sum; omega
  set m := Nat.ofDigits b M.reverse
  have hm_dig : Nat.digits b m = M.reverse :=
    Nat.digits_ofDigits b (by omega) M.reverse
      (fun d hd => (hM_bounds d (List.mem_reverse.mp hd)).2)
      (fun _ => by
        rw [List.getLast_reverse]; exact Nat.ne_of_gt (hM_bounds _ (List.head_mem hM_ne)).1)
  have hm_pos :=
    ofDigits_pos_of_head_pos (b := b) (by omega) hM_ne (hM_bounds _ (List.head_mem hM_ne)).1
  have hm_fb : IsFullyBasic b m := (isFullyBasic_iff b m).mpr
    ⟨hm_pos, by simpa [digitsBE_def, hm_dig] using fun d hd => (hM_bounds d hd).1,
      by simpa [digitsBE_def, hm_dig] using hM_pw⟩
  have hm_S2 : S₂ b m = a := by rw [S₂_eq_sum_digitsBE]; simpa [digitsBE_def, hm_dig] using hM_sum
  have hle_len := hu_min m hm_fb hm_S2
  have ht_le : nonTopCount b u ≤ 4 + q := by
    have h1 : (Nat.digits b u).length = nonTopCount b u + ℓ := by
      simpa [D, digitsBE_def] using hD_len
    have h2 : (Nat.digits b m).length = C.length + (q + ℓ) := by simp [hm_dig, M]; omega
    omega
  have hsq_ineq : (b - 1) ^ 2 * q ≤ nonTopCount b u * (b - 2) ^ 2 :=
    le_trans (by omega : (b - 1) ^ 2 * q ≤ SA) hSA_bound
  set k := b - 2
  rw [show b - 1 = k + 1 by omega] at hsq_ineq
  by_contra hge; push Not at hge
  have hk1 : 1 ≤ k := by omega
  have ht_ge : 2 * k + 4 ≤ nonTopCount b u := by omega
  nlinarith

/-- For $b \ge 3$ and $k \ge 1$, the minimal $b$-happy number of height $k$ has strictly fewer
than $2b$ non-$(b - 1)$ digits. -/
theorem minHappy_nonTopCount_lt {b k : ℕ} (hb : 3 ≤ b) (hk : 1 ≤ k) :
    nonTopCount b (minHappy b k) < 2 * b := by
  by_cases hk1 : k = 1
  · subst hk1; rw [minHappy_one (by omega), nonTopCount_def]
    have hlen : (digitsBE b b).length = 2 := by
      simp [digitsBE_def, digits_base_self (b := b) (by omega)]
    have := List.countP_le_length (p := fun d => decide (d ≠ b - 1)) (l := digitsBE b b)
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    set h := minHappy b (m + 2)
    have hh_fb := minHappy_isFullyBasic (b := b) (k := m + 2) (by omega) (by omega)
    have hh_s := isHappyHeight_succ_iff.mp (minHappy_spec (b := b) (k := m + 2) (by omega))
    have hSh_ne1 : S₂ b h ≠ 1 := (isHappyHeight_succ_iff.mp hh_s.2.2).2.1
    have hmem : h ∈ minPreimage b (S₂ b h) := (mem_minPreimage_iff b (S₂ b h) h).mpr
      ⟨hh_fb, rfl, fun v hv hSv => by
        have hv' := (isFullyBasic_iff b v).mp hv
        have hv_ne1 : v ≠ 1 := fun h1 => hSh_ne1 (by rw [← hSv, h1, S₂_one (by omega)])
        exact digits_length_le_of_le (by omega)
          (minHappy_le (by omega) (isHappyHeight_succ_iff.mpr ⟨hv'.1, hv_ne1, hSv ▸ hh_s.2.2⟩))⟩
    exact nonTopCount_lt_two_mul hb (S₂_pos hh_s.1) hmem

/-- For $b \ge 3$ and $k \ge 1$, the minimal $b$-elated number $\varepsilon_{k,b}$ has strictly
fewer than $2b$ non-leading non-$(b - 1)$ digits. -/
theorem minElated_nonLeadingNonTopCount_lt {b k : ℕ} (hb : 3 ≤ b) (hk : 1 ≤ k) :
    nonLeadingNonTopCount b (minElated b k) < 2 * b := by
  by_cases hk1 : k = 1
  · subst hk1; rw [minElated_one (by omega), nonLeadingNonTopCount_def]
    have hlen : ((digitsBE b b).tail).length = 1 := by
      simp [digitsBE_def, digits_base_self (b := b) (by omega)]
    have := List.countP_le_length (p := fun d => decide (d ≠ b - 1)) (l := (digitsBE b b).tail)
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    set e := minElated b (m + 2)
    have he_s := isElatedHeight_succ_iff.mp (minElated_spec (b := b) (k := m + 2) (by omega))
    by_cases hlt_b : e < b
    · rw [nonLeadingNonTopCount_def]
      simp [digitsBE_def, Nat.digits_of_lt b e (Nat.ne_of_gt he_s.1) hlt_b]; omega
    · push Not at hlt_b
      set d := leadingDigit b e
      set T := (digitsBE b e).tail
      have hD : digitsBE b e = d :: T := digitsBE_eq_cons_tail he_s.1
      have hT_ne : T ≠ [] := fun hnil => by
        have hlen1 : (Nat.digits b e).length = 1 := by
          have : (digitsBE b e).length = 1 := by rw [hD, hnil]; rfl
          simpa [digitsBE_def] using this
        have hlt1 : e < b ^ 1 := by rw [← hlen1]; exact Nat.lt_base_pow_length_digits (by omega)
        simp only [pow_one] at hlt1; omega
      have hT_struct : (∀ x ∈ T, 0 < x) ∧ T.Pairwise (· ≤ ·) :=
        minElated_tail_pos_and_pairwise (b := b) (k := m + 2) (by omega) (by omega)
      have hT_lt : ∀ x ∈ T, x < b := fun x hx =>
        digitsBE_lt_base (b := b) (by omega) (by rw [hD]; exact List.mem_cons_of_mem d hx)
      set e' := Nat.ofDigits b T.reverse
      have he'_dig : Nat.digits b e' = T.reverse :=
        Nat.digits_ofDigits b (by omega) T.reverse (fun x hx => hT_lt x (List.mem_reverse.mp hx))
          (fun _ => by
            rw [List.getLast_reverse]; exact Nat.ne_of_gt (hT_struct.1 _ (List.head_mem hT_ne)))
      have he'_pos :=
        ofDigits_pos_of_head_pos (b := b) (by omega) hT_ne (hT_struct.1 _ (List.head_mem hT_ne))
      have he'_fb : IsFullyBasic b e' := (isFullyBasic_iff b e').mpr
        ⟨he'_pos, by simpa [digitsBE_def, he'_dig] using hT_struct.1,
          by simpa [digitsBE_def, he'_dig] using hT_struct.2⟩
      have he_eq : e = d * b ^ T.length + e' := by
        have hrev : Nat.digits b e = T.reverse ++ [d] := by
          have := congrArg List.reverse hD; simpa [digitsBE_def] using this
        calc e = Nat.ofDigits b (T.reverse ++ [d]) := by rw [← hrev, Nat.ofDigits_digits]
          _ = e' + b ^ T.reverse.length * Nat.ofDigits b [d] := ofDigits_append b T.reverse [d]
          _ = d * b ^ T.length + e' := by simp [e']; ring
      have hd_pos : 0 < d := leadingDigit_pos (b := b) he_s.1
      have hd_lt : d < b := leadingDigit_lt (b := b) (by omega) he_s.1
      have hEe_ne1 : E₂ b e ≠ 1 := (isElatedHeight_succ_iff.mp he_s.2.2).2.1
      have hEe_eq : E₂ b e = d * (d ^ 2 + S₂ b e') := by
        have he'_lt : e' < b ^ T.length := by
          simpa [he'_dig] using Nat.lt_base_pow_length_digits (b := b) (m := e') (by omega)
        rw [he_eq, E₂_mul_pow_add (by omega) hd_pos he'_lt, E₂_of_lt hd_pos hd_lt,
          leadingDigit_of_lt hd_pos hd_lt]; ring
      have hmem : e' ∈ minPreimage b (S₂ b e') := (mem_minPreimage_iff b (S₂ b e') e').mpr
        ⟨he'_fb, rfl, fun u hu hSu => by
          set Lu := (Nat.digits b u).length
          set v := d * b ^ Lu + u
          have hu_lt : u < b ^ Lu := Nat.lt_base_pow_length_digits (by omega)
          have hEv : E₂ b v = E₂ b e := by
            rw [E₂_mul_pow_add (by omega) hd_pos hu_lt, E₂_of_lt hd_pos hd_lt,
              leadingDigit_of_lt hd_pos hd_lt, hSu, hEe_eq]; ring
          have hv_ne1 : v ≠ 1 := fun h1 => hEe_ne1 (by rw [← hEv, h1, E₂_one (by omega)])
          have he_le_v : e ≤ v := minElated_le (by omega)
            (isElatedHeight_succ_iff.mpr ⟨by positivity, hv_ne1, hEv ▸ he_s.2.2⟩)
          by_contra hlt_len; push Not at hlt_len
          have hpow_le : b ^ (Lu + 1) ≤ b ^ T.length :=
            Nat.pow_le_pow_right (by omega) (by simpa [he'_dig] using hlt_len)
          have hv_lt : v < b ^ (Lu + 1) := by
            dsimp only [v]; rw [pow_succ']
            have : (d + 1) * b ^ Lu ≤ b * b ^ Lu := Nat.mul_le_mul_right _ (by omega)
            nlinarith
          have hle_e : b ^ T.length ≤ e := by
            rw [he_eq]; have := Nat.mul_le_mul_right (b ^ T.length) hd_pos; omega
          omega⟩
      have hcnt : nonLeadingNonTopCount b e = nonTopCount b e' := by
        rw [nonLeadingNonTopCount_def, nonTopCount_def]; simp [digitsBE_def, he'_dig, T]
      rw [hcnt]; exact nonTopCount_lt_two_mul hb (S₂_pos he'_pos) hmem

/-! ### The threshold $a_b^*$ and constant $C_b$ -/

/-- For $b \ge 2$ and $a > 0$, the minimal preimage set $\mathscr{S}_{2,b}(a)$ is nonempty. -/
theorem minPreimage_nonempty {b a : ℕ} (hb : 2 ≤ b) (ha : 0 < a) :
    (minPreimage b a).Nonempty := by
  classical
  have hex : ∃ n : ℕ, ∃ v : ℕ, IsFullyBasic b v ∧ S₂ b v = a ∧ (Nat.digits b v).length = n := by
    refine ⟨a, repunitShift 0 b a, (isFullyBasic_iff b _).mpr ⟨repunitShift_pos hb ha, ?_, ?_⟩,
      S₂_repunitShift hb, by simp [digits_repunitShift_zero hb]⟩
    · intro d hd; simp only [digitsBE_def, digits_repunitShift_zero hb, List.reverse_replicate,
        List.mem_replicate] at hd; omega
    · simp [digitsBE_def, digits_repunitShift_zero hb]
  rcases Nat.find_spec hex with ⟨u, hu_fb, hu_S2, hu_len⟩
  exact ⟨u, (mem_minPreimage_iff b a u).mpr ⟨hu_fb, hu_S2, fun v hv hSv => by
    rw [hu_len]; exact Nat.find_min' hex ⟨v, hv, hSv, rfl⟩⟩⟩

/-- For $b \ge 3$, $1$ satisfies `HasNonTopEnding b 1`. -/
theorem hasNonTopEnding_one {b : ℕ} (hb : 3 ≤ b) : HasNonTopEnding b 1 := by
  rw [hasNonTopEnding_iff]
  refine ⟨by omega, 1, (mem_minPreimage_iff b 1 1).mpr ⟨?_, S₂_one (by omega), fun v hv _ => ?_⟩,
    by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  · rw [isFullyBasic_iff]; simp [digitsBE_def, Nat.digits_of_lt b 1 one_ne_zero (by omega)]
  · have hne : Nat.digits b v ≠ [] :=
      Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt ((isFullyBasic_iff b v).mp hv).1)
    simpa [Nat.digits_of_lt b 1 one_ne_zero (by omega)] using
      Nat.succ_le_of_lt (List.length_pos_of_ne_nil hne)

/-- If some element of $\mathscr{S}_{2,b}(a)$ does not end in $b - 1$, then
$a \le (2b - 1)(b - 2)^2$. -/
theorem le_of_hasNonTopEnding {b a : ℕ} (hb : 3 ≤ b) (ha : HasNonTopEnding b a) :
    a ≤ (2 * b - 1) * (b - 2) ^ 2 := by
  rcases (hasNonTopEnding_iff b a).mp ha with ⟨ha_pos, u, hu, hmod⟩
  have hu_cnt := nonTopCount_lt_two_mul hb ha_pos hu
  rcases (mem_minPreimage_iff b a u).mp hu with ⟨hu_fb, hu_S2, _⟩
  rw [isFullyBasic_iff] at hu_fb
  have hlast_eq : (digitsBE b u).getLast (digitsBE_ne_nil hu_fb.1) = u % b := by
    simp only [digitsBE_def, List.getLast_reverse]
    simp [Nat.digits_def' (by omega : 1 < b) hu_fb.1]
  have hall_le : ∀ d ∈ digitsBE b u, d ≤ b - 2 := fun d hd => by
    have hdecomp := List.dropLast_append_getLast (digitsBE_ne_nil (b := b) hu_fb.1)
    have hpw := hu_fb.2.2; rw [← hdecomp, List.pairwise_append] at hpw
    have hle_last : d ≤ (digitsBE b u).getLast (digitsBE_ne_nil hu_fb.1) := by
      rw [← hdecomp, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact hpw.2.2 d hd _ (by simp)
      · exact le_rfl
    have hmod_lt : u % b < b := Nat.mod_lt u (by omega)
    rw [hlast_eq] at hle_last; omega
  have hcnt_eq : nonTopCount b u = (digitsBE b u).length := by
    rw [nonTopCount_def, List.countP_eq_length]
    intro d hd; have := hall_le d hd; simp only [ne_eq, decide_eq_true_eq]; omega
  have hS_le : a ≤ (digitsBE b u).length * (b - 2) ^ 2 := by
    rw [← hu_S2, S₂_eq_sum_digitsBE]; exact list_sum_sq_le_mul hall_le
  exact le_trans hS_le (Nat.mul_le_mul_right _ (by omega))

/-- The largest positive integer $a_b^*$ such that some element of $\mathscr{S}_{2,b}(a_b^*)$
does not end in the digit $b - 1$ (returning `0` for $b < 3$). -/
noncomputable def aStar (b : ℕ) : ℕ :=
  if hb : 3 ≤ b then
    (@Finset.filter _ (HasNonTopEnding b) (Classical.decPred _)
      (Finset.Icc 1 ((2 * b - 1) * (b - 2) ^ 2))).max'
      ⟨1, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,
        Nat.mul_pos (by omega) (Nat.pow_pos (by omega))⟩, hasNonTopEnding_one hb⟩⟩
  else 0

/-- The threshold constant $C_b = \lfloor a_b^* / (b - 1)^2 \rfloor$. -/
noncomputable def cBase (b : ℕ) : ℕ :=
  aStar b / (b - 1) ^ 2

/-- Definitional formula for `cBase`. -/
lemma cBase_def (b : ℕ) : cBase b = aStar b / (b - 1) ^ 2 := by
  unfold cBase; rfl

/-- For $b \ge 3$, $a_b^*$ has an element in $\mathscr{S}_{2,b}(a_b^*)$ not ending in $b - 1$. -/
theorem hasNonTopEnding_aStar {b : ℕ} (hb : 3 ≤ b) : HasNonTopEnding b (aStar b) := by
  simp only [aStar, hb, ↓reduceDIte]
  exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Finset.max'_mem _ _)).2

/-- For $b \ge 3$, every $a$ with `HasNonTopEnding b a` satisfies $a \le a_b^*$. -/
theorem le_aStar_of_hasNonTopEnding {b a : ℕ} (hb : 3 ≤ b) (ha : HasNonTopEnding b a) :
    a ≤ aStar b := by
  simp only [aStar, hb, ↓reduceDIte]
  exact Finset.le_max' _ a ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr
    ⟨Finset.mem_Icc.mpr ⟨((hasNonTopEnding_iff b a).mp ha).1, le_of_hasNonTopEnding hb ha⟩, ha⟩)

/-- Characterization of $a_b^*$ as the maximum integer satisfying `HasNonTopEnding b`. -/
theorem aStar_eq_of {b a : ℕ} (hb : 3 ≤ b) (ha : HasNonTopEnding b a)
    (hmax : ∀ m, HasNonTopEnding b m → m ≤ a) : aStar b = a :=
  le_antisymm (hmax _ (hasNonTopEnding_aStar hb)) (le_aStar_of_hasNonTopEnding hb ha)

/-- For $b \ge 3$ and $a > a_b^*$, every element of $\mathscr{S}_{2,b}(a)$ ends in $b - 1$. -/
theorem mod_eq_sub_one_of_gt_aStar {b a u : ℕ} (hb : 3 ≤ b) (ha : aStar b < a)
    (hu : u ∈ minPreimage b a) : u % b = b - 1 := by
  by_contra hne
  have := le_aStar_of_hasNonTopEnding hb ((hasNonTopEnding_iff b a).mpr ⟨by omega, u, hu, hne⟩)
  omega

/-- The lower bound $C_b (b - 1)^2 \le a_b^*$. -/
theorem cBase_mul_sq_le_aStar (b : ℕ) : cBase b * (b - 1) ^ 2 ≤ aStar b := by
  rw [cBase_def]; exact Nat.div_mul_le_self _ _

/-- The upper bound $a_b^* < (C_b + 1)(b - 1)^2$ for $b \ge 3$. -/
theorem aStar_lt_cBase_succ_mul_sq {b : ℕ} (hb : 3 ≤ b) :
    aStar b < (cBase b + 1) * (b - 1) ^ 2 := by
  rw [cBase_def, add_mul, one_mul]
  have hs : 0 < (b - 1) ^ 2 := Nat.pow_pos (by omega)
  have := Nat.div_add_mod (aStar b) ((b - 1) ^ 2)
  have := Nat.mod_lt (aStar b) hs
  nlinarith

/-! ### Periodicity of $\mathscr{S}_{2,b}$ and $\mathscr{P}_{2,b}$ -/

private lemma append_top_properties {b d : ℕ} (hb : 3 ≤ b) (hd : IsFullyBasic b d) :
    IsFullyBasic b (d * b + (b - 1)) ∧ S₂ b (d * b + (b - 1)) = S₂ b d + (b - 1) ^ 2 ∧
      (Nat.digits b (d * b + (b - 1))).length = (Nat.digits b d).length + 1 := by
  rw [isFullyBasic_iff] at hd ⊢
  have hdig : Nat.digits b (d * b + (b - 1)) = (b - 1) :: Nat.digits b d := by
    simpa [add_comm, mul_comm] using
      Nat.digits_add b (by omega) (b - 1) d (by omega) (Or.inl (by omega))
  have hBE : digitsBE b (d * b + (b - 1)) = digitsBE b d ++ [b - 1] := by simp [digitsBE_def, hdig]
  refine ⟨⟨by omega, fun x hx => ?_, ?_⟩,
    by simp only [S₂_def, hdig, List.map_cons, List.sum_cons]; ring, by simp [hdig]⟩
  · rw [hBE, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hd.2.1 x hx
    · omega
  · rw [hBE, List.pairwise_append]
    refine ⟨hd.2.2, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy; subst hy; have := digitsBE_lt_base (by omega) hx; omega

private lemma drop_top_properties {b c : ℕ} (hb : 3 ≤ b) (hc : IsFullyBasic b c)
    (hmod : c % b = b - 1) (hS : (b - 1) ^ 2 < S₂ b c) :
    c / b * b + (b - 1) = c ∧ IsFullyBasic b (c / b) ∧ S₂ b (c / b) = S₂ b c - (b - 1) ^ 2 ∧
      (Nat.digits b c).length = (Nat.digits b (c / b)).length + 1 := by
  rw [isFullyBasic_iff] at hc ⊢
  have hdig : Nat.digits b c = (b - 1) :: Nat.digits b (c / b) := by
    rw [Nat.digits_def' (by omega) hc.1, hmod]
  have hS_eq : S₂ b c = (b - 1) ^ 2 + S₂ b (c / b) := by simp [S₂_def, hdig]
  have hc'_pos : 0 < c / b := Nat.pos_of_ne_zero fun hq0 => by rw [hq0, S₂_zero] at hS_eq; omega
  have hBE : digitsBE b c = digitsBE b (c / b) ++ [b - 1] := by simp [digitsBE_def, hdig]
  have hpw := hc.2.2; rw [hBE, List.pairwise_append] at hpw
  have hdm : b * (c / b) + c % b = c := Nat.div_add_mod c b
  refine ⟨by rw [mul_comm, ← hmod]; exact hdm,
    ⟨hc'_pos, fun x hx => hc.2.1 x (by rw [hBE]; simp [hx]), hpw.1⟩, by omega, by simp [hdig]⟩

private lemma minPreimage_step {b a : ℕ} (hb : 3 ≤ b) (ha_star : aStar b < a)
    (ha_sq : (b - 1) ^ 2 < a) :
    minPreimage b a = (fun d => d * b + (b - 1)) '' minPreimage b (a - (b - 1) ^ 2) := by
  set a' := a - (b - 1) ^ 2
  have ha_pos : 0 < a := lt_trans (Nat.pow_pos (by omega)) ha_sq
  have hdir1 : ∀ c ∈ minPreimage b a, c / b ∈ minPreimage b a' ∧ c / b * b + (b - 1) = c := by
    intro c hc
    have hmod := mod_eq_sub_one_of_gt_aStar hb ha_star hc
    rw [mem_minPreimage_iff] at hc
    have hdrop := drop_top_properties hb hc.1 hmod (by omega)
    refine ⟨(mem_minPreimage_iff b a' (c / b)).mpr ⟨hdrop.2.1, by omega, fun v hv hSv => ?_⟩,
      hdrop.1⟩
    have happ := append_top_properties hb hv
    have hle := hc.2.2 (v * b + (b - 1)) happ.1 (by omega)
    omega
  ext c; constructor
  · intro hc; rcases hdir1 c hc with ⟨hmem, heq⟩; exact ⟨c / b, hmem, heq⟩
  · rintro ⟨d, hd, rfl⟩; dsimp only
    rw [mem_minPreimage_iff] at hd ⊢
    have happ := append_top_properties hb hd.1
    refine ⟨happ.1, by omega, fun v hv hSv => ?_⟩
    rcases minPreimage_nonempty (b := b) (by omega) ha_pos with ⟨c, hc⟩
    rcases hdir1 c hc with ⟨hc'_mem, _⟩
    have hc' := (mem_minPreimage_iff b a c).mp hc
    have hc'_m := (mem_minPreimage_iff b a' (c / b)).mp hc'_mem
    have hdrop_c := drop_top_properties hb hc'.1 (mod_eq_sub_one_of_gt_aStar hb ha_star hc)
      (by rw [hc'.2.1]; exact ha_sq)
    have hd_le_c' := hd.2.2 (c / b) hc'_m.1 hc'_m.2.1
    have hc_le_v := hc'.2.2 v hv hSv
    omega

/-- For $b \ge 3$ and $a > C_b(b - 1)^2$, setting $q = \lfloor (a - 1)/(b - 1)^2 \rfloor - C_b$
and $a' = a - (b - 1)^2 q$, the elements of $\mathscr{S}_{2,b}(a)$ are precisely the elements
of $\mathscr{S}_{2,b}(a')$ with $q$ trailing $(b - 1)$ digits appended. -/
theorem minPreimage_eq_append {b a : ℕ} (hb : 3 ≤ b) (ha : cBase b * (b - 1) ^ 2 < a) :
    let q := (a - 1) / (b - 1) ^ 2 - cBase b
    let a' := a - (b - 1) ^ 2 * q
    minPreimage b a =
      (fun w => w * b ^ q + (b - 1) * repunitShift 0 b q) '' minPreimage b a' := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    have hs_pos : 0 < (b - 1) ^ 2 := Nat.pow_pos (by omega)
    set s := (b - 1) ^ 2
    set q := (a - 1) / s - cBase b
    set a' := a - s * q
    by_cases hq0 : q = 0
    · simp only [hq0, mul_zero, Nat.sub_zero, pow_zero, mul_one, repunitShift_zero, add_zero,
        Set.image_id']
    · have hdiv_ge : cBase b + 1 ≤ (a - 1) / s := by omega
      have ha_gt_succ : (cBase b + 1) * s < a := by
        have h1 := Nat.mul_le_mul_right s hdiv_ge
        have h2 := Nat.div_mul_le_self (a - 1) s
        omega
      have ha_gt_star : aStar b < a := lt_trans (aStar_lt_cBase_succ_mul_sq hb) ha_gt_succ
      have ha_gt_s : s < a := by nlinarith
      set a_t := a - s
      have hat_gt : cBase b * s < a_t := by
        dsimp only [a_t]; rw [add_mul, one_mul] at ha_gt_succ; omega
      have hdiv_t : (a_t - 1) / s + 1 = (a - 1) / s := by
        have heq : a - 1 = (a_t - 1) + s := by omega
        rw [heq, Nat.add_div_right _ hs_pos]
      have hqt : (a_t - 1) / s - cBase b = q - 1 := by omega
      have hat' : a_t - s * (q - 1) = a' := by
        have : s * q = s + s * (q - 1) := by
          conv_lhs => rw [show q = 1 + (q - 1) by omega]; rw [mul_add, mul_one]
        omega
      have hih := ih a_t (by omega) hat_gt
      dsimp only at hih; rw [hqt, hat'] at hih
      rw [minPreimage_step hb ha_gt_star ha_gt_s, hih, Set.image_image]
      congr 1; funext w
      conv_rhs => rw [show q = (q - 1) + 1 by omega, pow_succ, repunitShift_zero_succ]
      ring

private lemma dropWhile_replicate_append {α : Type*} (p : α → Bool) (x : α) (hx : p x = true)
    (q : ℕ) (l : List α) : (List.replicate q x ++ l).dropWhile p = l.dropWhile p := by
  induction q with
  | zero => simp
  | succ q ih => simp [List.replicate_succ, hx, ih]

private lemma stripTrailingTop_append_top {b w q : ℕ} (hb : 3 ≤ b) (hw : 0 < w) :
    stripTrailingTop b (digitsBE b (w * b ^ q + (b - 1) * repunitShift 0 b q)) =
      stripTrailingTop b (digitsBE b w) := by
  have hpow : 1 ≤ b ^ q := Nat.one_le_pow q b (by omega)
  have hdig : Nat.digits b (w * b ^ q + (b - 1) * repunitShift 0 b q) =
      List.replicate q (b - 1) ++ Nat.digits b w := by
    rw [mul_repunitShift_zero_eq_pow_sub_one (b := b) (by omega) q,
      digits_mul_pow_add (by omega) hw (by omega), digits_pow_sub_one (by omega) q]; simp
  rw [stripTrailingTop_def, stripTrailingTop_def]
  simp only [digitsBE_def, List.reverse_reverse, hdig]
  rw [dropWhile_replicate_append (· == b - 1) (b - 1) (by simp) q (Nat.digits b w)]

/-- For $b \ge 3$, the sequence of prefix sets $\mathscr{P}_{2,b}(a)$ for $a > C_b(b - 1)^2$
is periodic with period $(b - 1)^2$. -/
theorem minPreimagePrefix_periodic {b a : ℕ} (hb : 3 ≤ b) (ha : cBase b * (b - 1) ^ 2 < a) :
    minPreimagePrefix b (a + (b - 1) ^ 2) = minPreimagePrefix b a := by
  have hs_pos : 0 < (b - 1) ^ 2 := Nat.pow_pos (by omega)
  set s := (b - 1) ^ 2
  have hc_le : cBase b ≤ (a - 1) / s := by rw [Nat.le_div_iff_mul_le hs_pos]; omega
  set q := (a - 1) / s - cBase b
  set a' := a - s * q
  have h1 := minPreimage_eq_append hb ha
  have h2 := minPreimage_eq_append hb (by omega : cBase b * s < a + s)
  dsimp only at h1 h2
  have hdiv2 : (a + s - 1) / s = (a - 1) / s + 1 := by
    have heq : a + s - 1 = (a - 1) + s := by omega
    rw [heq, Nat.add_div_right _ hs_pos]
  rw [show (a + s - 1) / s - cBase b = q + 1 by omega,
    show a + s - s * (q + 1) = a' by rw [mul_add, mul_one]; omega] at h2
  have hpref : ∀ m r,
      minPreimage b m = (fun w => w * b ^ r + (b - 1) * repunitShift 0 b r) '' minPreimage b a' →
      minPreimagePrefix b m = minPreimagePrefix b a' := fun m r hm => by
    ext ds; simp only [mem_minPreimagePrefix_iff, hm, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      have hw_pos := ((isFullyBasic_iff b w).mp ((mem_minPreimage_iff b a' w).mp hw).1).1
      exact ⟨w, hw, (stripTrailingTop_append_top hb hw_pos).symm⟩
    · rintro ⟨w, hw, rfl⟩
      have hw_pos := ((isFullyBasic_iff b w).mp ((mem_minPreimage_iff b a' w).mp hw).1).1
      exact ⟨w * b ^ r + (b - 1) * repunitShift 0 b r, ⟨w, hw, rfl⟩,
        stripTrailingTop_append_top hb hw_pos⟩
  rw [hpref (a + s) (q + 1) h2, hpref a q h1]

end

end Papers.arxiv_2409_09863
