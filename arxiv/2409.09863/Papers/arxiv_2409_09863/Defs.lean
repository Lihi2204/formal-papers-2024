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

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Core Definitions and Basic Lemmas for Elated Numbers

This module defines the $b$-happy function $S_{2,b}$, the $b$-elated function $E_{2,b}$,
cycles, attraction, $(2,b)$-good sets, shifted repunits $R_{r,b}$, elated/happy heights,
$b$-basic and fully $b$-basic numbers, minimal shortest-length preimage sets $\mathscr{S}_{2,b}$,
and base-10 digit equivalence (with unfolding lemmas such as `S₂_def`), and proves Section 1
Lemmas `Slinear`, `linear`, and `oddbase` of Fox–Fox–Grundman–Lynn–Namoijam–Vanderschoot,
*Elated Numbers* (`arXiv:2409.09863`).
-/

namespace Papers.arxiv_2409_09863

public section

/-! ### Core digit and arithmetic definitions -/

/-- The base-`b` digits of `a` in big-endian (most-significant-digit first) order. -/
@[expose] def digitsBE (b a : ℕ) : List ℕ :=
  (Nat.digits b a).reverse

/-- The leading (most significant) base-`b` digit of `a`, returning `0` when `a = 0`. -/
@[expose] def leadingDigit (b a : ℕ) : ℕ :=
  (Nat.digits b a).getLastD 0

/-- The $b$-happy function $S_{2,b}(a)$, mapping `a` to the sum of squares of its base-`b`
digits. -/
@[expose] def S₂ (b a : ℕ) : ℕ :=
  ((Nat.digits b a).map (· ^ 2)).sum

/-- The $b$-elated function $E_{2,b}(a)$, mapping `a` to the product of its leading base-`b`
digit and the sum of squares of its base-`b` digits. -/
@[expose] def E₂ (b a : ℕ) : ℕ :=
  leadingDigit b a * S₂ b a

/-- The shifted repunit function $R_{r,b}(x) = \sum_{i=r}^{r+x-1} b^i$. -/
def repunitShift (r b x : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico r (r + x), b ^ i

/-- Structural fuel-based base-`b` digits (equals `Nat.digits b n` whenever `n < b ^ fuel`). -/
@[expose] def digitsFuel (b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % b) :: digitsFuel b fuel (n / b)

/-- Structural fuel-based $S_{2,b}$ for fast kernel evaluation. -/
@[expose] def S₂Fuel (b fuel a : ℕ) : ℕ :=
  ((digitsFuel b fuel a).map (· ^ 2)).sum

/-- Structural fuel-based $E_{2,b}$ for fast kernel evaluation. -/
@[expose] def E₂Fuel (b fuel a : ℕ) : ℕ :=
  (digitsFuel b fuel a).getLastD 0 * S₂Fuel b fuel a

/-- Structural fuel-based binary modular exponentiation (`powModFuel fuel b e m = b ^ e % m`
whenever `e < 2 ^ fuel`). -/
@[expose] def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (b % m)) % m

/-- A positive integer `a` is $b$-happy if iterating $S_{2,b}$ reaches `1`. -/
def IsHappy (b a : ℕ) : Prop :=
  0 < a ∧ ∃ m : ℕ, (S₂ b)^[m] a = 1

/-- A positive integer `a` is $b$-elated if iterating $E_{2,b}$ reaches `1`. -/
def IsElated (b a : ℕ) : Prop :=
  0 < a ∧ ∃ m : ℕ, (E₂ b)^[m] a = 1

/-- The set $U_{2,b}$ of all positive integers in cycles of $S_{2,b}$. -/
def happyCycles (b : ℕ) : Set ℕ :=
  {a : ℕ | 0 < a ∧ ∃ m : ℕ, 0 < m ∧ (S₂ b)^[m] a = a}

/-- The set $U_{2,b}^E$ of all positive integers in cycles of $E_{2,b}$. -/
def elatedCycles (b : ℕ) : Set ℕ :=
  {a : ℕ | 0 < a ∧ ∃ m : ℕ, 0 < m ∧ (E₂ b)^[m] a = a}

/-- A positive integer `a` is `u`-attracted for $S_{2,b}$ if $S_{2,b}^k(a) = u$ for some
$k \ge 1$. -/
def IsHappyAttracted (b u a : ℕ) : Prop :=
  0 < a ∧ ∃ k : ℕ, 0 < k ∧ (S₂ b)^[k] a = u

/-- A positive integer `a` is `u`-attracted for $E_{2,b}$ if $E_{2,b}^k(a) = u$ for some
$k \ge 1$. -/
def IsElatedAttracted (b u a : ℕ) : Prop :=
  0 < a ∧ ∃ k : ℕ, 0 < k ∧ (E₂ b)^[k] a = u

/-- A finite set `T` of positive integers is $(2,b)$-good if for every $u \in U_{2,b}$ there
exist $n, k \ge 1$ such that $S_{2,b}^k(t + n) = u$ for all $t \in T$. -/
def IsGoodSet (b : ℕ) (T : Finset ℕ) : Prop :=
  (∀ t ∈ T, 0 < t) ∧
    ∀ u ∈ happyCycles b, ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ ∀ t ∈ T, (S₂ b)^[k] (t + n) = u

/-- `a` is a $b$-elated number of exact height `m` ($m$ is minimal with $E_{2,b}^m(a) = 1$). -/
def IsElatedHeight (b a m : ℕ) : Prop :=
  0 < a ∧ (E₂ b)^[m] a = 1 ∧ ∀ j < m, (E₂ b)^[j] a ≠ 1

/-- `a` is a $b$-happy number of exact height `m` ($m$ is minimal with $S_{2,b}^m(a) = 1$). -/
def IsHappyHeight (b a m : ℕ) : Prop :=
  0 < a ∧ (S₂ b)^[m] a = 1 ∧ ∀ j < m, (S₂ b)^[j] a ≠ 1

/-- A number `a` is $b$-basic if `a > b` and its non-leading base-`b` digits are nonzero and in
nondecreasing order. -/
def IsBasic (b a : ℕ) : Prop :=
  b < a ∧ (∀ d ∈ (digitsBE b a).tail, 0 < d) ∧ ((digitsBE b a).tail).Pairwise (· ≤ ·)

/-- A positive integer `a` is fully $b$-basic if all of its base-`b` digits are nonzero and in
nondecreasing order. -/
def IsFullyBasic (b a : ℕ) : Prop :=
  0 < a ∧ (∀ d ∈ digitsBE b a, 0 < d) ∧ (digitsBE b a).Pairwise (· ≤ ·)

/-- The set $\mathscr{S}_{2,b}(a)$ of fully $b$-basic numbers of shortest base-`b` length in
the preimage of `a` under $S_{2,b}$. -/
def minPreimage (b a : ℕ) : Set ℕ :=
  {u : ℕ | IsFullyBasic b u ∧ S₂ b u = a ∧
    ∀ v : ℕ, IsFullyBasic b v → S₂ b v = a → (Nat.digits b u).length ≤ (Nat.digits b v).length}

/-- The number of non-$(b - 1)$ digits in the base-`b` representation of `a`. -/
def nonTopCount (b a : ℕ) : ℕ :=
  (digitsBE b a).countP (· ≠ b - 1)

/-- The number of non-leading non-$(b - 1)$ digits in the base-`b` representation of `a`. -/
def nonLeadingNonTopCount (b a : ℕ) : ℕ :=
  ((digitsBE b a).tail).countP (· ≠ b - 1)

/-- Predicate that some element of $\mathscr{S}_{2,b}(a)$ does not end in the digit `b - 1`. -/
def HasNonTopEnding (b a : ℕ) : Prop :=
  0 < a ∧ ∃ u ∈ minPreimage b a, u % b ≠ b - 1

/-- Remove all trailing $(b - 1)$ digits from a big-endian digit list. -/
def stripTrailingTop (b : ℕ) (ds : List ℕ) : List ℕ :=
  (ds.reverse.dropWhile (· == b - 1)).reverse

/-- The set $\mathscr{P}_{2,b}(a)$ of big-endian digit strings obtained from
$\mathscr{S}_{2,b}(a)$ by removing trailing $(b - 1)$'s from each element. -/
def minPreimagePrefix (b a : ℕ) : Set (List ℕ) :=
  (fun u => stripTrailingTop b (digitsBE b u)) '' minPreimage b a

/-- Two base-10 positive integers are equivalent if they have the same leading digit and their
base-10 digit lists are permutations of one another. -/
def DigitEquiv (x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ leadingDigit 10 x = leadingDigit 10 y ∧ (Nat.digits 10 x).Perm (Nat.digits 10 y)

/-! ### Definitional unfolding lemmas -/

lemma digitsBE_def (b a : ℕ) : digitsBE b a = (Nat.digits b a).reverse := rfl

lemma leadingDigit_def (b a : ℕ) : leadingDigit b a = (Nat.digits b a).getLastD 0 := rfl

lemma S₂_def (b a : ℕ) : S₂ b a = ((Nat.digits b a).map (· ^ 2)).sum := rfl

lemma E₂_def (b a : ℕ) : E₂ b a = leadingDigit b a * S₂ b a := rfl

lemma repunitShift_def (r b x : ℕ) : repunitShift r b x = ∑ i ∈ Finset.Ico r (r + x), b ^ i := by
  unfold repunitShift; rfl

lemma isHappy_iff (b a : ℕ) : IsHappy b a ↔ 0 < a ∧ ∃ m : ℕ, (S₂ b)^[m] a = 1 := by
  unfold IsHappy; rfl

lemma isElated_iff (b a : ℕ) : IsElated b a ↔ 0 < a ∧ ∃ m : ℕ, (E₂ b)^[m] a = 1 := by
  unfold IsElated; rfl

lemma mem_happyCycles_iff (b a : ℕ) :
    a ∈ happyCycles b ↔ 0 < a ∧ ∃ m : ℕ, 0 < m ∧ (S₂ b)^[m] a = a := by
  unfold happyCycles; rfl

lemma mem_elatedCycles_iff (b a : ℕ) :
    a ∈ elatedCycles b ↔ 0 < a ∧ ∃ m : ℕ, 0 < m ∧ (E₂ b)^[m] a = a := by
  unfold elatedCycles; rfl

lemma isHappyAttracted_iff (b u a : ℕ) :
    IsHappyAttracted b u a ↔ 0 < a ∧ ∃ k : ℕ, 0 < k ∧ (S₂ b)^[k] a = u := by
  unfold IsHappyAttracted; rfl

lemma isElatedAttracted_iff (b u a : ℕ) :
    IsElatedAttracted b u a ↔ 0 < a ∧ ∃ k : ℕ, 0 < k ∧ (E₂ b)^[k] a = u := by
  unfold IsElatedAttracted; rfl

lemma isGoodSet_def (b : ℕ) (T : Finset ℕ) :
    IsGoodSet b T ↔ (∀ t ∈ T, 0 < t) ∧
      ∀ u ∈ happyCycles b, ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ ∀ t ∈ T, (S₂ b)^[k] (t + n) = u := by
  unfold IsGoodSet; rfl

lemma isElatedHeight_iff (b a m : ℕ) :
    IsElatedHeight b a m ↔ 0 < a ∧ (E₂ b)^[m] a = 1 ∧ ∀ j < m, (E₂ b)^[j] a ≠ 1 := by
  unfold IsElatedHeight; rfl

lemma isHappyHeight_iff (b a m : ℕ) :
    IsHappyHeight b a m ↔ 0 < a ∧ (S₂ b)^[m] a = 1 ∧ ∀ j < m, (S₂ b)^[j] a ≠ 1 := by
  unfold IsHappyHeight; rfl

lemma isBasic_iff (b a : ℕ) :
    IsBasic b a ↔
      b < a ∧ (∀ d ∈ (digitsBE b a).tail, 0 < d) ∧ ((digitsBE b a).tail).Pairwise (· ≤ ·) := by
  unfold IsBasic; rfl

lemma isFullyBasic_iff (b a : ℕ) :
    IsFullyBasic b a ↔
      0 < a ∧ (∀ d ∈ digitsBE b a, 0 < d) ∧ (digitsBE b a).Pairwise (· ≤ ·) := by
  unfold IsFullyBasic; rfl

lemma mem_minPreimage_iff (b a u : ℕ) :
    u ∈ minPreimage b a ↔ IsFullyBasic b u ∧ S₂ b u = a ∧
      ∀ v : ℕ, IsFullyBasic b v → S₂ b v = a →
        (Nat.digits b u).length ≤ (Nat.digits b v).length := by
  unfold minPreimage; rfl

lemma nonTopCount_def (b a : ℕ) : nonTopCount b a = (digitsBE b a).countP (· ≠ b - 1) := by
  unfold nonTopCount; rfl

lemma nonLeadingNonTopCount_def (b a : ℕ) :
    nonLeadingNonTopCount b a = ((digitsBE b a).tail).countP (· ≠ b - 1) := by
  unfold nonLeadingNonTopCount; rfl

lemma hasNonTopEnding_iff (b a : ℕ) :
    HasNonTopEnding b a ↔ 0 < a ∧ ∃ u ∈ minPreimage b a, u % b ≠ b - 1 := by
  unfold HasNonTopEnding; rfl

lemma stripTrailingTop_def (b : ℕ) (ds : List ℕ) :
    stripTrailingTop b ds = (ds.reverse.dropWhile (· == b - 1)).reverse := by
  unfold stripTrailingTop; rfl

lemma mem_minPreimagePrefix_iff (b a : ℕ) (ds : List ℕ) :
    ds ∈ minPreimagePrefix b a ↔ ∃ u ∈ minPreimage b a, stripTrailingTop b (digitsBE b u) = ds := by
  unfold minPreimagePrefix; rfl

lemma digitEquiv_iff (x y : ℕ) :
    DigitEquiv x y ↔
      0 < x ∧ 0 < y ∧ leadingDigit 10 x = leadingDigit 10 y ∧
        (Nat.digits 10 x).Perm (Nat.digits 10 y) := by
  unfold DigitEquiv; rfl

/-! ### Private list helpers -/

private lemma getLastD_eq_getLast {α : Type*} (l : List α) (d : α) (hl : l ≠ []) :
    l.getLastD d = l.getLast hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a tl => simp [List.getLastD]

private lemma headD_eq_head {α : Type*} (l : List α) (d : α) (hl : l ≠ []) :
    l.headD d = l.head hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a tl => rfl

private lemma le_list_sum_of_mem {a : ℕ} {l : List ℕ} (ha : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    simp only [List.sum_cons]
    rcases ha with rfl | h
    · omega
    · have := ih h; omega

/-! ### Basic properties of `digitsBE`, `leadingDigit`, `S₂`, `E₂`, and fuel evaluators -/

lemma digitsFuel_eq_digits {b fuel n : ℕ} (hb : 2 ≤ b) (hn : n < b ^ fuel) :
    digitsFuel b fuel n = Nat.digits b n := by
  induction fuel generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have hn0 : n = 0 := by omega
    subst hn0; simp [digitsFuel]
  | succ fuel ih =>
    unfold digitsFuel
    split_ifs with hn0
    · subst hn0; simp
    · rw [Nat.digits_def' (by omega) (Nat.pos_of_ne_zero hn0)]
      congr 1
      apply ih
      rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
      exact hn

lemma S₂Fuel_eq {b fuel a : ℕ} (hb : 2 ≤ b) (ha : a < b ^ fuel) :
    S₂Fuel b fuel a = S₂ b a := by
  unfold S₂Fuel S₂
  rw [digitsFuel_eq_digits hb ha]

lemma E₂Fuel_eq {b fuel a : ℕ} (hb : 2 ≤ b) (ha : a < b ^ fuel) :
    E₂Fuel b fuel a = E₂ b a := by
  unfold E₂Fuel E₂ leadingDigit
  rw [digitsFuel_eq_digits hb ha, S₂Fuel_eq hb ha]

lemma powModFuel_eq (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    simp only [pow_zero] at he
    have he0 : e = 0 := by omega
    subst he0; simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    split_ifs with he0 hmod
    · subst he0; simp
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact he
      rw [ih (e / 2) hlt]
      have hdecomp : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [hdecomp, pow_add]
      simp [Nat.mul_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]; exact he
      rw [ih (e / 2) hlt]
      have hdecomp : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [hdecomp, pow_succ, pow_add]
      simp [Nat.mul_mod]

@[simp] lemma S₂_zero (b : ℕ) : S₂ b 0 = 0 := by
  simp [S₂]

@[simp] lemma leadingDigit_zero (b : ℕ) : leadingDigit b 0 = 0 := by
  simp [leadingDigit]

@[simp] lemma E₂_zero (b : ℕ) : E₂ b 0 = 0 := by
  simp [E₂]

@[simp] lemma leadingDigit_of_lt {b a : ℕ} (ha : 0 < a) (hab : a < b) :
    leadingDigit b a = a := by
  simp [leadingDigit, Nat.digits_of_lt b a (Nat.ne_of_gt ha) hab]

@[simp] lemma S₂_of_lt {b a : ℕ} (ha : 0 < a) (hab : a < b) :
    S₂ b a = a ^ 2 := by
  simp [S₂, Nat.digits_of_lt b a (Nat.ne_of_gt ha) hab]

@[simp] lemma E₂_of_lt {b a : ℕ} (ha : 0 < a) (hab : a < b) :
    E₂ b a = a ^ 3 := by
  simp [E₂, leadingDigit_of_lt ha hab, S₂_of_lt ha hab, pow_succ, mul_comm]

@[simp] lemma S₂_one {b : ℕ} (hb : 2 ≤ b) : S₂ b 1 = 1 := by
  simpa using S₂_of_lt (b := b) (a := 1) (by omega) (by omega)

@[simp] lemma leadingDigit_one {b : ℕ} (hb : 2 ≤ b) : leadingDigit b 1 = 1 := by
  simpa using leadingDigit_of_lt (b := b) (a := 1) (by omega) (by omega)

@[simp] lemma E₂_one {b : ℕ} (hb : 2 ≤ b) : E₂ b 1 = 1 := by
  simpa using E₂_of_lt (b := b) (a := 1) (by omega) (by omega)

lemma one_mem_happyCycles {b : ℕ} (hb : 2 ≤ b) : 1 ∈ happyCycles b :=
  ⟨by omega, 1, by omega, by simp [S₂_one hb]⟩

lemma one_mem_elatedCycles {b : ℕ} (hb : 2 ≤ b) : 1 ∈ elatedCycles b :=
  ⟨by omega, 1, by omega, by simp [E₂_one hb]⟩

lemma leadingDigit_eq_getLast {b a : ℕ} (ha : a ≠ 0) :
    leadingDigit b a = (Nat.digits b a).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr ha) := by
  unfold leadingDigit
  exact getLastD_eq_getLast (Nat.digits b a) 0 (Nat.digits_ne_nil_iff_ne_zero.mpr ha)

lemma leadingDigit_pos {b a : ℕ} (ha : 0 < a) : 0 < leadingDigit b a := by
  rw [leadingDigit_eq_getLast (Nat.ne_of_gt ha)]
  exact Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero b (Nat.ne_of_gt ha))

lemma leadingDigit_lt {b a : ℕ} (hb : 2 ≤ b) (ha : 0 < a) : leadingDigit b a < b := by
  rw [leadingDigit_eq_getLast (Nat.ne_of_gt ha)]
  exact Nat.digits_lt_base (by omega) (List.getLast_mem _)

lemma leadingDigit_eq_headD_digitsBE (b a : ℕ) :
    leadingDigit b a = (digitsBE b a).headD 0 := by
  unfold leadingDigit digitsBE
  cases h : Nat.digits b a with
  | nil => rfl
  | cons d ds =>
    have hne : (d :: ds) ≠ [] := List.cons_ne_nil d ds
    have hne' : (d :: ds).reverse ≠ [] := by simp
    rw [getLastD_eq_getLast _ _ hne, headD_eq_head _ _ hne', List.head_reverse]

lemma S₂_pos {b a : ℕ} (ha : 0 < a) : 0 < S₂ b a := by
  unfold S₂
  have hne : Nat.digits b a ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt ha)
  have hlast_pos : 0 < (Nat.digits b a).getLast hne :=
    Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero b (Nat.ne_of_gt ha))
  have hmem : ((Nat.digits b a).getLast hne) ^ 2 ∈ (Nat.digits b a).map (· ^ 2) :=
    List.mem_map_of_mem (List.getLast_mem hne)
  have hle : ((Nat.digits b a).getLast hne) ^ 2 ≤ ((Nat.digits b a).map (· ^ 2)).sum :=
    le_list_sum_of_mem hmem
  nlinarith

lemma E₂_pos {b a : ℕ} (ha : 0 < a) : 0 < E₂ b a := by
  unfold E₂
  exact Nat.mul_pos (leadingDigit_pos ha) (S₂_pos ha)

lemma S₂_le_E₂ {b a : ℕ} (ha : 0 < a) : S₂ b a ≤ E₂ b a := by
  unfold E₂
  exact Nat.le_mul_of_pos_left _ (leadingDigit_pos ha)

lemma iterate_S₂_pos {b a : ℕ} (ha : 0 < a) (k : ℕ) : 0 < (S₂ b)^[k] a := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [Function.iterate_succ_apply']; exact S₂_pos ih

lemma iterate_E₂_pos {b a : ℕ} (ha : 0 < a) (k : ℕ) : 0 < (E₂ b)^[k] a := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [Function.iterate_succ_apply']; exact E₂_pos ih

lemma isElated_iff_one_attracted {b a : ℕ} (hb : 2 ≤ b) :
    IsElated b a ↔ IsElatedAttracted b 1 a := by
  constructor
  · rintro ⟨ha, m, hm⟩
    refine ⟨ha, m + 1, Nat.succ_pos m, ?_⟩
    rw [Function.iterate_succ_apply', hm, E₂_one hb]
  · rintro ⟨ha, k, _, hk⟩
    exact ⟨ha, k, hk⟩

lemma S₂_eq_sum_digitsBE (b a : ℕ) : S₂ b a = ((digitsBE b a).map (· ^ 2)).sum := by
  unfold S₂ digitsBE
  rw [List.map_reverse, List.sum_reverse]

lemma S₂_ofDigits {b : ℕ} (hb : 2 ≤ b) {L : List ℕ}
    (h1 : ∀ d ∈ L, d < b) (h2 : ∀ h : L ≠ [], L.getLast h ≠ 0) :
    S₂ b (Nat.ofDigits b L) = (L.map (· ^ 2)).sum := by
  unfold S₂
  rw [Nat.digits_ofDigits b (by omega) L h1 h2]

lemma digits_mul_pow_add {b x y s : ℕ} (hb : 2 ≤ b) (hx : 0 < x) (hy : y < b ^ s) :
    Nat.digits b (x * b ^ s + y) =
      Nat.digits b y ++ List.replicate (s - (Nat.digits b y).length) 0 ++ Nat.digits b x := by
  have hlen : (Nat.digits b y).length ≤ s := (Nat.digits_length_le_iff (by omega) y).mpr hy
  have hsum : (Nat.digits b y).length + (s - (Nat.digits b y).length) = s := Nat.add_sub_of_le hlen
  have h := Nat.digits_append_zeroes_append_digits (b := b) (k := s - (Nat.digits b y).length)
    (m := x) (n := y) (by omega) hx
  rw [hsum, mul_comm (b ^ s) x, add_comm y (x * b ^ s)] at h
  exact h.symm

/-! ### Section 1 Lemmas: `Slinear`, `linear`, and `oddbase` -/

/-- **Lemma 1** of Fox et al. (arXiv:2409.09863, `main.tex:93-96`):
For $b \ge 2$ and $y < b^s$, $S_{2,b}(x b^s + y) = S_{2,b}(x) + S_{2,b}(y)$. -/
theorem S₂_mul_pow_add {b x y s : ℕ} (hb : 2 ≤ b) (hy : y < b ^ s) :
    S₂ b (x * b ^ s + y) = S₂ b x + S₂ b y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · unfold S₂
    rw [digits_mul_pow_add hb hx hy]
    simp [List.map_append, List.sum_append, List.map_replicate, add_comm]

/-- **Lemma 2** of Fox et al. (arXiv:2409.09863, `main.tex:100-103`):
For $b \ge 2$, $x > 0$, and $y < b^s$,
$E_{2,b}(x b^s + y) = E_{2,b}(x) + x_n S_{2,b}(y)$, where $x_n$ is the leading digit of $x$. -/
theorem E₂_mul_pow_add {b x y s : ℕ} (hb : 2 ≤ b) (hx : 0 < x) (hy : y < b ^ s) :
    E₂ b (x * b ^ s + y) = E₂ b x + leadingDigit b x * S₂ b y := by
  have hlead : leadingDigit b (x * b ^ s + y) = leadingDigit b x := by
    unfold leadingDigit
    rw [digits_mul_pow_add hb hx hy]
    have hne : Nat.digits b x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hx)
    have hne' : (Nat.digits b y ++ List.replicate (s - (Nat.digits b y).length) 0 ++
        Nat.digits b x) ≠ [] := List.append_ne_nil_of_right_ne_nil _ hne
    rw [getLastD_eq_getLast _ _ hne', getLastD_eq_getLast _ _ hne,
      List.getLast_append_of_ne_nil _ hne]
  unfold E₂
  rw [hlead, S₂_mul_pow_add hb hy, mul_add]

lemma S₂_modEq_two_of_odd {b a : ℕ} (hb : 3 ≤ b) (hodd : Odd b) :
    S₂ b a ≡ a [MOD 2] := by
  have hsum : a ≡ (Nat.digits b a).sum [MOD 2] := by
    apply Nat.modEq_digits_sum 2 b
    rcases hodd with ⟨k, rfl⟩
    omega
  have hsq : ∀ L : List ℕ, (L.map (· ^ 2)).sum ≡ L.sum [MOD 2] := by
    intro L
    induction L with
    | nil => simp; rfl
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons]
      have hd : d ^ 2 ≡ d [MOD 2] := by
        rw [Nat.ModEq, sq, Nat.mul_mod]
        rcases Nat.mod_two_eq_zero_or_one d with h | h <;> simp [h]
      exact hd.add ih
  exact (hsq (Nat.digits b a)).trans hsum.symm

lemma E₂_modEq_leadingDigit_mul_of_odd {b a : ℕ} (hb : 3 ≤ b) (hodd : Odd b) :
    E₂ b a ≡ leadingDigit b a * a [MOD 2] := by
  unfold E₂
  exact Nat.ModEq.mul_left (leadingDigit b a) (S₂_modEq_two_of_odd hb hodd)

/-- **Lemma 3(a)** of Fox et al. (arXiv:2409.09863, `main.tex:123-126`):
If $b \ge 3$ is odd and the leading digit of $a > 0$ is odd, then $E_{2,b}(a) \equiv a \pmod 2$. -/
theorem E₂_modEq_two_of_odd_leadingDigit {b a : ℕ} (hb : 3 ≤ b) (hodd : Odd b)
    (hlead : Odd (leadingDigit b a)) : E₂ b a ≡ a [MOD 2] := by
  have h := E₂_modEq_leadingDigit_mul_of_odd (a := a) hb hodd
  have h1 : leadingDigit b a ≡ 1 [MOD 2] := by
    rcases hlead with ⟨k, hk⟩
    rw [Nat.ModEq, hk]; omega
  simpa using h.trans (h1.mul_right a)

/-- **Lemma 3(b)** of Fox et al. (arXiv:2409.09863, `main.tex:123-128`):
If $b \ge 3$ is odd and the leading digit of $a > 0$ is even, then $E_{2,b}(a) \equiv 0 \pmod 2$. -/
theorem E₂_modEq_zero_of_even_leadingDigit {b a : ℕ} (hb : 3 ≤ b) (hodd : Odd b)
    (hlead : Even (leadingDigit b a)) : E₂ b a ≡ 0 [MOD 2] := by
  have h := E₂_modEq_leadingDigit_mul_of_odd (a := a) hb hodd
  have h0 : leadingDigit b a ≡ 0 [MOD 2] := by
    rcases hlead with ⟨k, hk⟩
    rw [Nat.ModEq, hk]; omega
  simpa using h.trans (h0.mul_right a)

lemma even_iterate_E₂_of_even {b a : ℕ} (hb : 3 ≤ b) (hodd : Odd b) (ha : Even a) (m : ℕ) :
    Even ((E₂ b)^[m] a) := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hmod := E₂_modEq_leadingDigit_mul_of_odd (a := (E₂ b)^[m] a) hb hodd
    have hmul : Even (leadingDigit b ((E₂ b)^[m] a) * (E₂ b)^[m] a) := ih.mul_left _
    rw [Nat.ModEq] at hmod
    rw [Nat.even_iff] at hmul ⊢
    omega

/-- **Lemma 3 (consequence, )** of Fox et al. (arXiv:2409.09863, `main.tex:129`):
When $b \ge 3$ is odd, every $b$-elated number is odd and has an odd leading digit. -/
theorem IsElated.odd_and_odd_leadingDigit {b a : ℕ} (hb : 3 ≤ b) (hodd : Odd b)
    (hel : IsElated b a) : Odd a ∧ Odd (leadingDigit b a) := by
  rcases hel with ⟨ha, m, hm⟩
  have hodd_a : Odd a := by
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    have hev := even_iterate_E₂_of_even hb hodd h m
    rw [hm] at hev
    exact Nat.not_even_one hev
  refine ⟨hodd_a, ?_⟩
  by_contra hlead
  rw [Nat.not_odd_iff_even] at hlead
  cases m with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hm
    subst hm
    rw [leadingDigit_one (by omega)] at hlead
    exact Nat.not_even_one hlead
  | succ m =>
    rw [Function.iterate_succ_apply] at hm
    have h0 := E₂_modEq_zero_of_even_leadingDigit hb hodd hlead
    have hev1 : Even (E₂ b a) := by
      rw [Nat.even_iff]; rw [Nat.ModEq] at h0; simpa using h0
    have hev := even_iterate_E₂_of_even hb hodd hev1 m
    rw [hm] at hev
    exact Nat.not_even_one hev

/-! ### Shifted repunit `R_{r,b}` and symbolic `p * b^k - 1` helper lemmas -/

lemma repunitShift_zero (r b : ℕ) : repunitShift r b 0 = 0 := by
  simp [repunitShift]

lemma repunitShift_eq_pow_mul (r b x : ℕ) :
    repunitShift r b x = b ^ r * repunitShift 0 b x := by
  unfold repunitShift
  rw [Finset.mul_sum, zero_add]
  symm
  refine Finset.sum_bij (fun i _ => r + i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  · intro i₁ _ i₂ _ h; omega
  · intro j hj
    simp only [Finset.mem_Ico] at hj
    exact ⟨j - r, by simp only [Finset.mem_Ico]; omega, by omega⟩
  · intro i _; rw [pow_add]

lemma repunitShift_zero_succ (b x : ℕ) :
    repunitShift 0 b (x + 1) = 1 + b * repunitShift 0 b x := by
  unfold repunitShift
  rw [zero_add, zero_add]
  have hsplit : Finset.Ico 0 (x + 1) = insert 0 (Finset.Ico 1 (x + 1)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_zero]
  congr 1
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
  · intro i₁ _ i₂ _ h; omega
  · intro j hj; simp only [Finset.mem_Ico] at hj
    exact ⟨j - 1, by simp only [Finset.mem_Ico]; omega, by omega⟩
  · intro i _; rw [pow_succ']

lemma digits_repunitShift_zero {b : ℕ} (hb : 2 ≤ b) (x : ℕ) :
    Nat.digits b (repunitShift 0 b x) = List.replicate x 1 := by
  induction x with
  | zero => simp [repunitShift]
  | succ x ih =>
    rw [repunitShift_zero_succ,
      Nat.digits_add b (by omega) 1 (repunitShift 0 b x) (by omega) (Or.inl one_ne_zero),
      ih, List.replicate_succ]

lemma repunitShift_pos {b r x : ℕ} (hb : 2 ≤ b) (hx : 0 < x) :
    0 < repunitShift r b x := by
  unfold repunitShift
  have hmem : r ∈ Finset.Ico r (r + x) := by simp only [Finset.mem_Ico]; omega
  have hle : b ^ r ≤ ∑ i ∈ Finset.Ico r (r + x), b ^ i :=
    Finset.single_le_sum (f := fun i => b ^ i) (fun _ _ => Nat.zero_le _) hmem
  exact lt_of_lt_of_le (pow_pos (by omega) r) hle

lemma digits_repunitShift {b : ℕ} (hb : 2 ≤ b) (r : ℕ) {x : ℕ} (hx : 0 < x) :
    Nat.digits b (repunitShift r b x) = List.replicate r 0 ++ List.replicate x 1 := by
  have hpos : 0 < repunitShift 0 b x := repunitShift_pos hb hx
  rw [repunitShift_eq_pow_mul, Nat.digits_base_pow_mul (by omega) hpos,
    digits_repunitShift_zero hb x]

lemma leadingDigit_repunitShift {b r x : ℕ} (hb : 2 ≤ b) (hx : 0 < x) :
    leadingDigit b (repunitShift r b x) = 1 := by
  unfold leadingDigit
  rw [digits_repunitShift hb r hx]
  have hne : List.replicate x 1 ≠ [] := by simp [Nat.ne_of_gt hx]
  have hne' : List.replicate r 0 ++ List.replicate x 1 ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ hne
  rw [getLastD_eq_getLast _ _ hne', List.getLast_append_of_ne_nil _ hne,
    List.getLast_replicate]

lemma S₂_repunitShift {b r x : ℕ} (hb : 2 ≤ b) : S₂ b (repunitShift r b x) = x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [repunitShift_zero]
  · unfold S₂
    rw [digits_repunitShift hb r hx]
    simp [List.map_append, List.sum_append, List.map_replicate]

lemma E₂_repunitShift {b r x : ℕ} (hb : 2 ≤ b) (hx : 0 < x) :
    E₂ b (repunitShift r b x) = x := by
  unfold E₂
  rw [leadingDigit_repunitShift hb hx, S₂_repunitShift hb, one_mul]

lemma mul_repunitShift_zero_eq_pow_sub_one {b : ℕ} (hb : 2 ≤ b) (q : ℕ) :
    (b - 1) * repunitShift 0 b q = b ^ q - 1 := by
  induction q with
  | zero => simp [repunitShift_zero]
  | succ q ih =>
    have h1 : 1 ≤ b := by omega
    have hp : 1 ≤ b ^ q := Nat.one_le_pow q b (by omega)
    have hbp : 1 ≤ b * b ^ q := by nlinarith
    rw [repunitShift_zero_succ, mul_add, mul_one, mul_left_comm, ih, pow_succ']
    zify [h1, hp, hbp]
    ring

lemma digits_pow_sub_one {b : ℕ} (hb : 2 ≤ b) (q : ℕ) :
    Nat.digits b (b ^ q - 1) = List.replicate q (b - 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : 1 ≤ b := by omega
    have hp : 1 ≤ b ^ q := Nat.one_le_pow q b (by omega)
    have hbp : 1 ≤ b * b ^ q := by nlinarith
    have hdecomp : b ^ (q + 1) - 1 = (b - 1) + b * (b ^ q - 1) := by
      rw [pow_succ']
      zify [h1, hp, hbp]
      ring
    rw [hdecomp, Nat.digits_add b (by omega) (b - 1) (b ^ q - 1) (by omega)
      (Or.inl (by omega)), ih, List.replicate_succ]

lemma digits_mul_pow_sub_one {b p q : ℕ} (hb : 2 ≤ b) (hp : 2 ≤ p) :
    Nat.digits b (p * b ^ q - 1) = List.replicate q (b - 1) ++ Nat.digits b (p - 1) := by
  have h1 : 1 ≤ b ^ q := Nat.one_le_pow q b (by omega)
  have hdecomp : p * b ^ q - 1 = (p - 1) * b ^ q + (b ^ q - 1) := by
    zify [show 1 ≤ p by omega, h1, show 1 ≤ p * b ^ q by nlinarith]
    ring
  rw [hdecomp, digits_mul_pow_add hb (by omega) (by omega), digits_pow_sub_one hb q]
  simp

lemma S₂_mul_pow_sub_one {b p q : ℕ} (hb : 2 ≤ b) (hp : 2 ≤ p) :
    S₂ b (p * b ^ q - 1) = S₂ b (p - 1) + q * (b - 1) ^ 2 := by
  unfold S₂
  rw [digits_mul_pow_sub_one hb hp]
  simp [List.map_append, List.sum_append, List.map_replicate, add_comm]

lemma leadingDigit_mul_pow_sub_one {b p q : ℕ} (hb : 2 ≤ b) (hp : 2 ≤ p) :
    leadingDigit b (p * b ^ q - 1) = leadingDigit b (p - 1) := by
  unfold leadingDigit
  rw [digits_mul_pow_sub_one hb hp]
  have hne : Nat.digits b (p - 1) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  have hne' : List.replicate q (b - 1) ++ Nat.digits b (p - 1) ≠ [] :=
    List.append_ne_nil_of_right_ne_nil _ hne
  rw [getLastD_eq_getLast _ _ hne', getLastD_eq_getLast _ _ hne,
    List.getLast_append_of_ne_nil _ hne]

lemma E₂_mul_pow_sub_one {b p q : ℕ} (hb : 2 ≤ b) (hp : 2 ≤ p) :
    E₂ b (p * b ^ q - 1) = E₂ b (p - 1) + leadingDigit b (p - 1) * (q * (b - 1) ^ 2) := by
  unfold E₂
  rw [leadingDigit_mul_pow_sub_one hb hp, S₂_mul_pow_sub_one hb hp, mul_add]

/-! ### Introduction Examples (`main.tex:85-87`) -/

/-- Example from `main.tex:85-86`: `21` is an elated number with $E_{2,10}^2(21) = 1$. -/
theorem isElated_21 : IsElated 10 21 := by
  refine ⟨by omega, 2, ?_⟩
  have h1 : E₂ 10 21 = 10 := by rw [← E₂Fuel_eq (fuel := 3) (by omega) (by norm_num)]; rfl
  have h2 : E₂ 10 10 = 1 := by rw [← E₂Fuel_eq (fuel := 3) (by omega) (by norm_num)]; rfl
  simp [Function.iterate_succ_apply, h1, h2]

/-- Example from `main.tex:86-87`: `46` is not an elated number because
$46 \mapsto 208 \mapsto 136 \mapsto 46$ is a 3-cycle of $E_{2,10}$. -/
theorem not_isElated_46 : ¬ IsElated 10 46 := by
  have h1 : E₂ 10 46 = 208 := by rw [← E₂Fuel_eq (fuel := 4) (by omega) (by norm_num)]; rfl
  have h2 : E₂ 10 208 = 136 := by rw [← E₂Fuel_eq (fuel := 4) (by omega) (by norm_num)]; rfl
  have h3 : E₂ 10 136 = 46 := by rw [← E₂Fuel_eq (fuel := 4) (by omega) (by norm_num)]; rfl
  rintro ⟨_, m, hm⟩
  have hcyc : ∀ k : ℕ, (E₂ 10)^[k] 46 = 46 ∨ (E₂ 10)^[k] 46 = 208 ∨ (E₂ 10)^[k] 46 = 136 := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h
      · exact Or.inr (Or.inl (by rw [h, h1]))
      · exact Or.inr (Or.inr (by rw [h, h2]))
      · exact Or.inl (by rw [h, h3])
  rcases hcyc m with h | h | h <;> omega

end

end Papers.arxiv_2409_09863
