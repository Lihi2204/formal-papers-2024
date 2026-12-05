module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Golan, Arseny M. Shur, "Expected
   Density of Random Minimizers", arXiv:2410.16968, https://arxiv.org/abs/2410.16968. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Foundational Definitions and Density Equivalences for Random Minimizers

This module establishes the foundational types, sampling schemes, minimizer schemes, gamechanger
characterizations, and exact expected density formulas from Section 1 of Shay Golan and Arseny M.
Shur, *Expected Density of Random Minimizers* (`arXiv:2410.16968v1`, `CC BY 4.0`), under standard
Lean axioms.

## Main declarations

- **Fixed-length words, slices, and $k$-mer orders**:
  `WordLen`, `WordLen.equivFun`, `card_wordLen`, `sliceAt`, `sliceWord`, `kmerAt`,
  `wordLenSplitEquiv`, `OrderPerm`, `card_orderPerm`, `OrderPerm.lt`, `OrderPerm.le`.
- **Sampling schemes, markup, and trivial lower bound**:
  `SamplingScheme`, `windowAt`, `markedPositions`, `markupDensity`, `expectedDensityN`,
  `lowerBound_expectedDensityN`, `inv_w_le_of_tendsto_expectedDensityN`.
- **Minimizers and gamechangers**:
  `minimizerPick`, `minimizerPick_spec`, `minimizerScheme`, `IsGamechanger`, `isGamechanger`,
  `gamechangerFinset`, `gamechangerDensity`, `marked_step_iff_isGamechanger`,
  `expectedDensityN_minimizer`, `tendsto_minimizerDensityN_gamechangerDensity`, `randDensity`,
  `densityFactor`, and benchmark $w = 1$ evaluations (`gamechangerDensity_one`, `randDensity_one`,
  `densityFactor_one`).

## Source correspondence

Corresponds to Section 1 (`Introduction`, `Notation and definitions`, and `Density of minimizers`)
of `arxiv.tex` (`arXiv:2410.16968v1`):
- Fixed-length $\sigma$-ary strings and $\mathrm{Perm}(\sigma, k)$: `WordLen`, `sliceAt`,
  `sliceWord`, `kmerAt`, `OrderPerm`.
- Sampling schemes, markup density $D_{\mathcal{S}}(n)$, and trivial lower bound $D_{\mathcal{S}}
  \ge 1/w$: `SamplingScheme`, `markedPositions`, `markupDensity`, `expectedDensityN`,
  `lowerBound_expectedDensityN`, `inv_w_le_of_tendsto_expectedDensityN`.
- Minimizer scheme $\mathcal{S}_\rho$, gamechangers, and exact finite/asymptotic density formula for
  $D_\rho$: `minimizerPick`, `minimizerScheme`, `IsGamechanger`, `gamechangerDensity`,
  `marked_step_iff_isGamechanger`, `expectedDensityN_minimizer`,
  `tendsto_minimizerDensityN_gamechangerDensity`.
- Expected density $\mathcal{DR}_\sigma(k, w)$ and density factor $\mathcal{DFR}_\sigma(k, w)$:
  `randDensity`, `densityFactor`.

## Formalization Notes

None for Section 1.
-/

@[expose] public section

namespace Papers.arxiv_2410_16968

section WordsAndOrders

/-- A $\sigma$-ary word of fixed length $n$, represented as a list of elements of `Fin σ`
together with a length proof `w.length = n`. -/
def WordLen (σ n : ℕ) : Type :=
  { w : List (Fin σ) // w.length = n }

/-- Definitional unfolding of `WordLen σ n`. -/
theorem wordLen_def (σ n : ℕ) : WordLen σ n = { w : List (Fin σ) // w.length = n } :=
  rfl

/-- Extensionality for `WordLen σ n`: two words of length $n$ are equal iff their underlying
lists are equal. -/
@[ext]
theorem WordLen.ext {σ n : ℕ} {u v : WordLen σ n} (h : u.1 = v.1) : u = v :=
  Subtype.ext h

/-- Underlying list length of `w : WordLen σ n`. -/
@[simp, grind =]
theorem WordLen.length_val {σ n : ℕ} (w : WordLen σ n) : w.1.length = n :=
  w.2

/-- Element-wise extensionality for `WordLen σ n`. -/
theorem WordLen.ext_getElem {σ n : ℕ} {u v : WordLen σ n}
    (h : ∀ (i : ℕ) (hi : i < n),
      u.1[i]'(by rw [u.2]; exact hi) = v.1[i]'(by rw [v.2]; exact hi)) : u = v := by
  ext1
  exact List.ext_getElem (by rw [u.2, v.2]) fun i h₁ _ ↦ h i (by rw [← u.2]; exact h₁)

instance instDecidableEqWordLen (σ n : ℕ) : DecidableEq (WordLen σ n) :=
  inferInstanceAs (DecidableEq { w : List (Fin σ) // w.length = n })

/-- Canonical equivalence between `WordLen σ n` and functions `Fin n → Fin σ`. -/
def WordLen.equivFun {σ n : ℕ} : WordLen σ n ≃ (Fin n → Fin σ) where
  toFun w i := w.1[i.1]'(by rw [w.2]; exact i.2)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv w := by
    apply WordLen.ext_getElem
    intro i hi
    simp
  right_inv f := by
    ext i
    simp

/-- Evaluation of `WordLen.equivFun` at index $i \in \mathrm{Fin}\ n$. -/
@[simp, grind =]
theorem WordLen.equivFun_apply {σ n : ℕ} (w : WordLen σ n) (i : Fin n) :
    WordLen.equivFun w i = w.1[i.1]'(by rw [w.2]; exact i.2) :=
  rfl

/-- Underlying list of `WordLen.equivFun.symm f`. -/
@[simp, grind =]
theorem WordLen.equivFun_symm_val {σ n : ℕ} (f : Fin n → Fin σ) :
    (WordLen.equivFun.symm f).1 = List.ofFn f :=
  rfl

instance instFintypeWordLen (σ n : ℕ) : Fintype (WordLen σ n) :=
  Fintype.ofEquiv (Fin n → Fin σ) WordLen.equivFun.symm

/-- There are exactly $\sigma^n$ words of length $n$ over an alphabet of size $\sigma$. -/
@[simp]
theorem card_wordLen (σ n : ℕ) : Fintype.card (WordLen σ n) = σ ^ n := by
  rw [Fintype.card_congr WordLen.equivFun, Fintype.card_fun]
  simp

/-- The unique empty word in `WordLen σ 0`. -/
def WordLen.nil {σ : ℕ} : WordLen σ 0 :=
  ⟨[], rfl⟩

/-- Every word of length $0$ equals `WordLen.nil`. -/
theorem WordLen.eq_nil {σ : ℕ} (w : WordLen σ 0) : w = WordLen.nil := by
  ext1
  exact List.eq_nil_of_length_eq_zero w.2

/-- Concatenation of two fixed-length words. -/
def WordLen.append {σ m n : ℕ} (u : WordLen σ m) (v : WordLen σ n) : WordLen σ (m + n) :=
  ⟨u.1 ++ v.1, by simp [u.2, v.2]⟩

/-- Underlying list of `WordLen.append u v`. -/
@[simp, grind =]
theorem WordLen.append_val {σ m n : ℕ} (u : WordLen σ m) (v : WordLen σ n) :
    (u.append v).1 = u.1 ++ v.1 :=
  rfl

/-- Contiguous slice of a list `w` of length at most `k` starting at 0-based offset `i`. -/
def sliceAt {α : Type*} (w : List α) (i k : ℕ) : List α :=
  (w.drop i).take k

/-- Definitional unfolding of `sliceAt w i k`. -/
theorem sliceAt_def {α : Type*} (w : List α) (i k : ℕ) :
    sliceAt w i k = (w.drop i).take k :=
  rfl

/-- General length of `sliceAt w i k`. -/
@[simp, grind =]
theorem length_sliceAt_eq_min {α : Type*} (w : List α) (i k : ℕ) :
    (sliceAt w i k).length = min k (w.length - i) := by
  simp [sliceAt]

/-- Length of `sliceAt w i k` when `i + k ≤ w.length`. -/
theorem length_sliceAt {α : Type*} {w : List α} {i k : ℕ} (h : i + k ≤ w.length) :
    (sliceAt w i k).length = k := by
  rw [length_sliceAt_eq_min]
  omega

/-- Indexing into `sliceAt w i k`. -/
@[simp, grind =]
theorem getElem_sliceAt {α : Type*} {w : List α} {i k j : ℕ}
    (hj : j < (sliceAt w i k).length) :
    (sliceAt w i k)[j] = w[i + j]'(by rw [length_sliceAt_eq_min] at hj; omega) := by
  simp [sliceAt]

/-- A slice of length $0$ is empty. -/
@[simp]
theorem sliceAt_zero {α : Type*} (w : List α) (i : ℕ) : sliceAt w i 0 = [] := by
  simp [sliceAt]

/-- A slice starting at $0$ is a prefix `w.take k`. -/
@[simp]
theorem sliceAt_zero_left {α : Type*} (w : List α) (k : ℕ) : sliceAt w 0 k = w.take k := by
  simp [sliceAt]

/-- Taking the full-length slice starting at $0$ recovers `w`. -/
theorem sliceAt_full {α : Type*} (w : List α) : sliceAt w 0 w.length = w := by
  simp [sliceAt]

/-- Splitting a prefix slice of length $a + b$ into two adjacent slices. -/
theorem sliceAt_zero_add {α : Type*} (w : List α) (a b : ℕ) :
    sliceAt w 0 (a + b) = sliceAt w 0 a ++ sliceAt w a b := by
  simp [sliceAt, List.take_add]

/-- Splitting an arbitrary slice of length $a + b$ into two adjacent slices. -/
theorem sliceAt_add {α : Type*} (w : List α) (i a b : ℕ) :
    sliceAt w i (a + b) = sliceAt w i a ++ sliceAt w (i + a) b := by
  simp [sliceAt, List.take_add, List.drop_drop]

/-- Nested slicing law: a length-$k$ slice at offset $j$ inside a length-$m$ slice at offset $i$
equals the length-$k$ slice of the ambient list at offset $i + j$ whenever $j + k \le m$. -/
theorem sliceAt_kmer_eq {α : Type*} (w : List α) (i m j k : ℕ) (hj : j + k ≤ m) :
    sliceAt (sliceAt w i m) j k = sliceAt w (i + j) k := by
  simp only [sliceAt, List.drop_take, List.drop_drop, List.take_take]
  rw [Nat.min_eq_left (by omega)]

/-- Contiguous length-$m$ subword of `x : WordLen σ n` starting at 0-based index `i`. -/
def sliceWord {σ n : ℕ} (x : WordLen σ n) (i m : ℕ) (h : i + m ≤ n := by omega) :
    WordLen σ m :=
  ⟨sliceAt x.1 i m, length_sliceAt (by rw [x.2]; exact h)⟩

/-- Definitional unfolding of `sliceWord`. -/
theorem sliceWord_def {σ n : ℕ} (x : WordLen σ n) (i m : ℕ) (h : i + m ≤ n) :
    sliceWord x i m h = ⟨sliceAt x.1 i m, length_sliceAt (by rw [x.2]; exact h)⟩ :=
  rfl

/-- Underlying list of `sliceWord x i m h`. -/
@[simp, grind =]
theorem val_sliceWord {σ n : ℕ} (x : WordLen σ n) (i m : ℕ) (h : i + m ≤ n) :
    (sliceWord x i m h).1 = sliceAt x.1 i m :=
  rfl

/-- Indexing into `sliceWord x i m h`. -/
theorem getElem_sliceWord {σ n : ℕ} (x : WordLen σ n) (i m : ℕ) (h : i + m ≤ n)
    {j : ℕ} (hj : j < m) :
    (sliceWord x i m h).1[j]'(by rw [(sliceWord x i m h).2]; exact hj) =
      x.1[i + j]'(by rw [x.2]; omega) := by
  simp [val_sliceWord]

/-- Composition of `sliceWord` with another `sliceWord`. -/
theorem sliceWord_sliceWord {σ n m k : ℕ} (x : WordLen σ n) (i j : ℕ)
    (hi : i + m ≤ n) (hj : j + k ≤ m) :
    sliceWord (sliceWord x i m hi) j k hj = sliceWord x (i + j) k (by omega) := by
  ext1
  exact sliceAt_kmer_eq x.1 i m j k hj

/-- The $k$-mer (contiguous length-$k$ subword) of `u : WordLen σ m` at 0-based position `j`. -/
def kmerAt (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (j : ℕ) (hj : j + k ≤ m := by omega) :
    WordLen σ k :=
  sliceWord u j k hj

/-- Definitional unfolding of `kmerAt`. -/
theorem kmerAt_def (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (j : ℕ) (hj : j + k ≤ m) :
    kmerAt k u j hj = sliceWord u j k hj :=
  rfl

/-- Underlying list of `kmerAt k u j hj`. -/
@[simp, grind =]
theorem val_kmerAt (k : ℕ) {σ m : ℕ} (u : WordLen σ m) (j : ℕ) (hj : j + k ≤ m) :
    (kmerAt k u j hj).1 = sliceAt u.1 j k :=
  rfl

/-- Extracting a $k$-mer from a `sliceWord` equals extracting the shifted $k$-mer from the
ambient word. -/
theorem kmerAt_sliceWord {σ n m : ℕ} (k : ℕ) (x : WordLen σ n) (i j : ℕ)
    (hi : i + m ≤ n) (hj : j + k ≤ m) :
    kmerAt k (sliceWord x i m hi) j hj = kmerAt k x (i + j) (by omega) :=
  sliceWord_sliceWord x i j hi hj

/-- Splitting equivalence `WordLen σ n ≃ WordLen σ t × WordLen σ m × WordLen σ (n - (t + m))`
around a middle slice starting at `t` of length `m` (for `t + m ≤ n`). -/
def wordLenSplitEquiv {σ n t m : ℕ} (h : t + m ≤ n) :
    WordLen σ n ≃ WordLen σ t × WordLen σ m × WordLen σ (n - (t + m)) where
  toFun x :=
    (sliceWord x 0 t (by omega), sliceWord x t m h,
      sliceWord x (t + m) (n - (t + m)) (by omega))
  invFun p :=
    ⟨p.1.1 ++ p.2.1.1 ++ p.2.2.1, by simp [p.1.2, p.2.1.2, p.2.2.2]; omega⟩
  left_inv x := by
    ext1
    change sliceAt x.1 0 t ++ sliceAt x.1 t m ++ sliceAt x.1 (t + m) (n - (t + m)) = x.1
    rw [← sliceAt_zero_add, ← sliceAt_zero_add]
    have hsum : t + m + (n - (t + m)) = x.1.length := by rw [x.2]; omega
    rw [hsum, sliceAt_full]
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext1
      change (a.1 ++ b.1 ++ c.1).take t = a.1
      rw [List.append_assoc, List.take_left' a.2]
    · ext1
      change ((a.1 ++ b.1 ++ c.1).drop t).take m = b.1
      rw [List.append_assoc, List.drop_left' a.2, List.take_left' b.2]
    · ext1
      change ((a.1 ++ b.1 ++ c.1).drop (t + m)).take (n - (t + m)) = c.1
      have hlen : (a.1 ++ b.1).length = t + m := by simp [a.2, b.2]
      rw [List.drop_left' hlen, List.take_of_length_le c.2.le]

/-- The middle coordinate of `wordLenSplitEquiv h x` is `sliceWord x t m h`. -/
@[simp]
theorem wordLenSplitEquiv_middle {σ n t m : ℕ} (h : t + m ≤ n) (x : WordLen σ n) :
    (wordLenSplitEquiv h x).2.1 = sliceWord x t m h :=
  rfl

/-- Total linear order $\rho \in \mathrm{Perm}(\sigma, k)$ on $\sigma$-ary $k$-mers, encoded as
a bijection `WordLen σ k ≃ Fin (σ ^ k)`. -/
abbrev OrderPerm (σ k : ℕ) : Type :=
  WordLen σ k ≃ Fin (σ ^ k)

/-- Strict order relation $u <_\rho v$ induced by `ρ : OrderPerm σ k`. -/
def OrderPerm.lt {σ k : ℕ} (ρ : OrderPerm σ k) (u v : WordLen σ k) : Prop :=
  ρ u < ρ v

/-- Non-strict order relation $u \le_\rho v$ induced by `ρ : OrderPerm σ k`. -/
def OrderPerm.le {σ k : ℕ} (ρ : OrderPerm σ k) (u v : WordLen σ k) : Prop :=
  ρ u ≤ ρ v

/-- Characterization of `OrderPerm.lt ρ u v`. -/
@[simp, grind =]
theorem OrderPerm.lt_iff {σ k : ℕ} (ρ : OrderPerm σ k) (u v : WordLen σ k) :
    OrderPerm.lt ρ u v ↔ ρ u < ρ v :=
  Iff.rfl

/-- Characterization of `OrderPerm.le ρ u v`. -/
@[simp, grind =]
theorem OrderPerm.le_iff {σ k : ℕ} (ρ : OrderPerm σ k) (u v : WordLen σ k) :
    OrderPerm.le ρ u v ↔ ρ u ≤ ρ v :=
  Iff.rfl

instance instDecidableRelOrderPermLt {σ k : ℕ} (ρ : OrderPerm σ k) :
    DecidableRel (OrderPerm.lt ρ) :=
  fun u v ↦ inferInstanceAs (Decidable (ρ u < ρ v))

instance instDecidableRelOrderPermLe {σ k : ℕ} (ρ : OrderPerm σ k) :
    DecidableRel (OrderPerm.le ρ) :=
  fun u v ↦ inferInstanceAs (Decidable (ρ u ≤ ρ v))

/-- Reflexivity of `OrderPerm.le ρ`. -/
theorem OrderPerm.le_refl {σ k : ℕ} (ρ : OrderPerm σ k) (u : WordLen σ k) :
    OrderPerm.le ρ u u :=
  _root_.le_refl _

/-- Transitivity of `OrderPerm.le ρ`. -/
theorem OrderPerm.le_trans {σ k : ℕ} (ρ : OrderPerm σ k) {u v w : WordLen σ k}
    (huv : OrderPerm.le ρ u v) (hvw : OrderPerm.le ρ v w) : OrderPerm.le ρ u w :=
  _root_.le_trans huv hvw

/-- Antisymmetry of `OrderPerm.le ρ`. -/
theorem OrderPerm.le_antisymm {σ k : ℕ} (ρ : OrderPerm σ k) {u v : WordLen σ k}
    (huv : OrderPerm.le ρ u v) (hvu : OrderPerm.le ρ v u) : u = v :=
  ρ.injective (_root_.le_antisymm huv hvu)

/-- Totality of `OrderPerm.le ρ`. -/
theorem OrderPerm.le_total {σ k : ℕ} (ρ : OrderPerm σ k) (u v : WordLen σ k) :
    OrderPerm.le ρ u v ∨ OrderPerm.le ρ v u :=
  _root_.le_total _ _

/-- Strict order characterization `OrderPerm.lt ρ u v ↔ OrderPerm.le ρ u v ∧ ¬ OrderPerm.le ρ v u`.
-/
theorem OrderPerm.lt_iff_le_not_le {σ k : ℕ} (ρ : OrderPerm σ k) (u v : WordLen σ k) :
    OrderPerm.lt ρ u v ↔ OrderPerm.le ρ u v ∧ ¬ OrderPerm.le ρ v u :=
  lt_iff_le_not_ge

/-- The number of total orders in `OrderPerm σ k` equals $(\sigma^k)!$. -/
@[simp]
theorem card_orderPerm (σ k : ℕ) : Fintype.card (OrderPerm σ k) = Nat.factorial (σ ^ k) := by
  let e : WordLen σ k ≃ Fin (σ ^ k) := Fintype.equivFinOfCardEq (card_wordLen σ k)
  let eqv : (WordLen σ k ≃ Fin (σ ^ k)) ≃ Equiv.Perm (Fin (σ ^ k)) :=
    { toFun := fun ρ ↦ e.symm.trans ρ
      invFun := fun π ↦ e.trans π
      left_inv := fun ρ ↦ by ext x; simp
      right_inv := fun π ↦ by ext i; simp }
  rw [Fintype.card_congr eqv, Fintype.card_perm, Fintype.card_fin]

end WordsAndOrders

section SamplingAndLowerBound

/-- A local sampling scheme with parameters $(\sigma, k, w)$: a deterministic function
choosing one of the $w$ starting $k$-mer positions within each window of length $w + k - 1$. -/
@[ext]
structure SamplingScheme (σ k w : ℕ) where
  /-- Chosen starting $k$-mer index in `Fin w` for a window of length $w + k - 1$. -/
  choose : WordLen σ (w + k - 1) → Fin w

/-- The length-$(w + k - 1)$ window of `x : WordLen σ n` starting at index `i`. -/
def windowAt (k w : ℕ) {σ n : ℕ} (x : WordLen σ n) (i : Fin (n + 1 - (w + k - 1))) :
    WordLen σ (w + k - 1) :=
  sliceWord x i.1 (w + k - 1) (by have := i.isLt; omega)

/-- Definitional unfolding of `windowAt`. -/
theorem windowAt_def (k w : ℕ) {σ n : ℕ} (x : WordLen σ n) (i : Fin (n + 1 - (w + k - 1))) :
    windowAt k w x i = sliceWord x i.1 (w + k - 1) (by have := i.isLt; omega) :=
  rfl

/-- Underlying list of `windowAt k w x i`. -/
@[simp, grind =]
theorem val_windowAt (k w : ℕ) {σ n : ℕ} (x : WordLen σ n) (i : Fin (n + 1 - (w + k - 1))) :
    (windowAt k w x i).1 = sliceAt x.1 i.1 (w + k - 1) :=
  rfl

/-- Extracting the $j$-th $k$-mer of `windowAt k w x i` equals the $(i + j)$-th $k$-mer of `x`.
-/
theorem kmerAt_windowAt {σ k w n : ℕ} (x : WordLen σ n) (i : Fin (n + 1 - (w + k - 1)))
    (j : Fin w) :
    kmerAt k (windowAt k w x i) j.1 (by have := j.isLt; omega) =
      kmerAt k x (i.1 + j.1) (by have := i.isLt; have := j.isLt; omega) :=
  kmerAt_sliceWord k x i.1 j.1 (by have := i.isLt; omega) (by have := j.isLt; omega)

/-- The finset of marked starting positions in `Fin n` produced by a sampling scheme `S` on a
word `x : WordLen σ n` (when `1 ≤ k`; empty for the degenerate `k = 0` case). -/
def markedPositions {σ k w n : ℕ} (S : SamplingScheme σ k w) (x : WordLen σ n) :
    Finset (Fin n) :=
  if hk : 1 ≤ k then
    (Finset.univ : Finset (Fin (n + 1 - (w + k - 1)))).image
      (fun i ↦ ⟨i.1 + (S.choose (windowAt k w x i)).1, by
        have := i.isLt
        have := (S.choose (windowAt k w x i)).isLt
        omega⟩)
  else
    ∅

/-- Definitional unfolding of `markedPositions`. -/
theorem markedPositions_def {σ k w n : ℕ} (S : SamplingScheme σ k w) (x : WordLen σ n) :
    markedPositions S x =
      if hk : 1 ≤ k then
        (Finset.univ : Finset (Fin (n + 1 - (w + k - 1)))).image
          (fun i ↦ ⟨i.1 + (S.choose (windowAt k w x i)).1, by
            have := i.isLt
            have := (S.choose (windowAt k w x i)).isLt
            omega⟩)
      else ∅ :=
  rfl

/-- Explicit image description of `markedPositions` when $1 \le k$. -/
theorem markedPositions_eq_image {σ k w n : ℕ} (hk : 1 ≤ k) (S : SamplingScheme σ k w)
    (x : WordLen σ n) :
    markedPositions S x =
      (Finset.univ : Finset (Fin (n + 1 - (w + k - 1)))).image
        (fun i ↦ ⟨i.1 + (S.choose (windowAt k w x i)).1, by
          have := i.isLt
          have := (S.choose (windowAt k w x i)).isLt
          omega⟩) := by
  simp [markedPositions, hk]

/-- Membership characterization for `markedPositions S x` when $1 \le k$. -/
@[simp, grind =]
theorem mem_markedPositions {σ k w n : ℕ} (hk : 1 ≤ k) (S : SamplingScheme σ k w)
    (x : WordLen σ n) (p : Fin n) :
    p ∈ markedPositions S x ↔
      ∃ i : Fin (n + 1 - (w + k - 1)), i.1 + (S.choose (windowAt k w x i)).1 = p.1 := by
  rw [markedPositions_eq_image hk]
  simp [Fin.ext_iff]

/-- Markup density of `S` on a finite string `x : WordLen σ n`: the ratio of marked positions to
string length $n$. -/
def markupDensity {σ k w n : ℕ} (S : SamplingScheme σ k w) (x : WordLen σ n) : ℚ :=
  ((markedPositions S x).card : ℚ) / (n : ℚ)

/-- Definitional unfolding of `markupDensity`. -/
theorem markupDensity_def {σ k w n : ℕ} (S : SamplingScheme σ k w) (x : WordLen σ n) :
    markupDensity S x = ((markedPositions S x).card : ℚ) / (n : ℚ) :=
  rfl

/-- Expected markup density $D_{\mathcal{S}}(n)$ of a sampling scheme `S` over a uniformly
random $\sigma$-ary string of length $n$. -/
def expectedDensityN {σ k w : ℕ} (S : SamplingScheme σ k w) (n : ℕ) : ℚ :=
  (∑ x : WordLen σ n, markupDensity S x) / (σ : ℚ) ^ n

/-- Definitional unfolding of `expectedDensityN`. -/
theorem expectedDensityN_def {σ k w : ℕ} (S : SamplingScheme σ k w) (n : ℕ) :
    expectedDensityN S n = (∑ x : WordLen σ n, markupDensity S x) / (σ : ℚ) ^ n :=
  rfl

/-- Every marked position is chosen by at most $w$ windows, yielding the window-count bound
$n - (w + k - 1) + 1 \le w \cdot |\mathrm{markedPositions}\ S\ x|$. -/
theorem card_windows_le_w_mul_card_markedPositions {σ k w n : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w)
    (hn : w + k - 1 ≤ n) (S : SamplingScheme σ k w) (x : WordLen σ n) :
    n - (w + k - 1) + 1 ≤ w * (markedPositions S x).card := by
  let g : Fin (n + 1 - (w + k - 1)) → Fin n := fun i ↦
    ⟨i.1 + (S.choose (windowAt k w x i)).1, by
      have := i.isLt
      have := (S.choose (windowAt k w x i)).isLt
      omega⟩
  have himg : markedPositions S x = Finset.univ.image g := markedPositions_eq_image hk S x
  have hcard : n - (w + k - 1) + 1 = (Finset.univ : Finset (Fin (n + 1 - (w + k - 1)))).card := by
    simp only [Finset.card_fin]
    omega
  rw [hcard, himg, Finset.card_eq_sum_card_fiberwise (f := g)
    (s := (Finset.univ : Finset (Fin (n + 1 - (w + k - 1)))))
    (t := Finset.univ.image g) (fun i _ ↦ Finset.mem_image_of_mem g (Finset.mem_univ i))]
  calc
    ∑ p ∈ Finset.univ.image g, (Finset.univ.filter (fun i ↦ g i = p)).card
      ≤ ∑ _p ∈ Finset.univ.image g, w := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        let φ : Fin (n + 1 - (w + k - 1)) → Fin w := fun i ↦
          if h : p.1 - i.1 < w then ⟨p.1 - i.1, h⟩ else ⟨0, hw⟩
        have hsub : (Finset.univ.filter (fun i ↦ g i = p)).card ≤
            ((Finset.univ.filter (fun i ↦ g i = p)).image φ).card := by
          rw [Finset.card_image_of_injOn]
          intro i₁ hi₁ i₂ hi₂ hφ
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          have h1 : i₁.1 ≤ p.1 := by
            have := congrArg Fin.val hi₁
            change i₁.1 + (S.choose (windowAt k w x i₁)).1 = p.1 at this
            omega
          have h2 : i₂.1 ≤ p.1 := by
            have := congrArg Fin.val hi₂
            change i₂.1 + (S.choose (windowAt k w x i₂)).1 = p.1 at this
            omega
          have hlt1 : p.1 - i₁.1 < w := by
            have := congrArg Fin.val hi₁
            have := (S.choose (windowAt k w x i₁)).isLt
            change i₁.1 + (S.choose (windowAt k w x i₁)).1 = p.1 at *
            omega
          have hlt2 : p.1 - i₂.1 < w := by
            have := congrArg Fin.val hi₂
            have := (S.choose (windowAt k w x i₂)).isLt
            change i₂.1 + (S.choose (windowAt k w x i₂)).1 = p.1 at *
            omega
          have hval : (φ i₁).1 = (φ i₂).1 := congrArg Fin.val hφ
          simp only [φ, hlt1, hlt2, ↓reduceDIte] at hval
          exact Fin.ext (by omega)
        exact hsub.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin w))
    _ = (Finset.univ.image g).card * w := by simp
    _ = w * (Finset.univ.image g).card := Nat.mul_comm _ _

/-- Pointwise trivial lower bound on the markup density of any sampling scheme. -/
theorem lowerBound_markupDensity {σ k w n : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w)
    (hn : w + k - 1 ≤ n) (S : SamplingScheme σ k w) (x : WordLen σ n) :
    ((n - (w + k - 1) + 1 : ℕ) : ℚ) / (w * n : ℚ) ≤ markupDensity S x := by
  have hle := card_windows_le_w_mul_card_markedPositions hk hw hn S x
  have hleQ : ((n - (w + k - 1) + 1 : ℕ) : ℚ) ≤ (w : ℚ) * ((markedPositions S x).card : ℚ) := by
    exact_mod_cast hle
  have hw_pos : (0 : ℚ) < (w : ℚ) := by positivity
  have hn_pos : (0 : ℚ) < (n : ℚ) := by
    have : 1 ≤ n := by omega
    positivity
  rw [markupDensity_def, div_le_div_iff₀ (by positivity) hn_pos]
  nlinarith

/-- Trivial finite-length lower bound on the expected density $D_{\mathcal{S}}(n)$ of any
sampling scheme. -/
theorem lowerBound_expectedDensityN {σ k w n : ℕ} (hσ : 1 ≤ σ) (hk : 1 ≤ k) (hw : 1 ≤ w)
    (hn : w + k - 1 ≤ n) (S : SamplingScheme σ k w) :
    ((n - (w + k - 1) + 1 : ℕ) : ℚ) / (w * n : ℚ) ≤ expectedDensityN S n := by
  have hσ_pos : (0 : ℚ) < (σ : ℚ) ^ n := by
    have : 1 ≤ σ := hσ
    positivity
  rw [expectedDensityN_def, le_div_iff₀ hσ_pos]
  calc
    ((n - (w + k - 1) + 1 : ℕ) : ℚ) / (w * n : ℚ) * (σ : ℚ) ^ n
      = ∑ _x : WordLen σ n, ((n - (w + k - 1) + 1 : ℕ) : ℚ) / (w * n : ℚ) := by
        simp [card_wordLen, mul_comm]
    _ ≤ ∑ x : WordLen σ n, markupDensity S x :=
        Finset.sum_le_sum fun x _ ↦ lowerBound_markupDensity hk hw hn S x

/-- Trivial asymptotic lower bound: any sampling scheme whose expected density converges to $D$
satisfies $1 / w \le D$. -/
theorem inv_w_le_of_tendsto_expectedDensityN {σ k w : ℕ} (hσ : 1 ≤ σ) (hk : 1 ≤ k)
    (hw : 1 ≤ w) (S : SamplingScheme σ k w) {D : ℝ}
    (hD : Filter.Tendsto (fun n ↦ (expectedDensityN S n : ℝ)) Filter.atTop (nhds D)) :
    1 / (w : ℝ) ≤ D := by
  let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / (w : ℝ) - ((w + k - 1 : ℕ) - 1 : ℝ) / ((w : ℝ) * (n : ℝ))
  have hf_lim : Filter.Tendsto f Filter.atTop (nhds (1 / (w : ℝ))) := by
    have hzero : Filter.Tendsto
        (fun n : ℕ ↦ ((w + k - 1 : ℕ) - 1 : ℝ) / ((w : ℝ) * (n : ℝ))) Filter.atTop (nhds 0) := by
      have h1 := (tendsto_const_nhds (x := ((w + k - 1 : ℕ) - 1 : ℝ) / (w : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop
      simpa [div_div] using h1
    simpa [f] using (tendsto_const_nhds (x := (1 : ℝ) / (w : ℝ))).sub hzero
  have hle_ev : ∀ᶠ n in Filter.atTop, f n ≤ (expectedDensityN S n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (w + k - 1)] with n hn
    have hq : ((((n - (w + k - 1) + 1 : ℕ) : ℚ) / (w * n : ℚ)) : ℝ) ≤
        (expectedDensityN S n : ℝ) := by
      exact_mod_cast lowerBound_expectedDensityN hσ hk hw hn S
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := by omega
      positivity
    have hw_pos : (0 : ℝ) < (w : ℝ) := by positivity
    have heq : f n = ((((n - (w + k - 1) + 1 : ℕ) : ℚ) / (w * n : ℚ)) : ℝ) := by
      push_cast [Nat.cast_sub hn]
      simp only [f]
      field_simp
      ring
    rwa [heq]
  exact le_of_tendsto_of_tendsto hf_lim hD hle_ev

end SamplingAndLowerBound

section MinimizersAndGamechangers

/-- Leftmost index $i \in \mathrm{Fin}\ w$ minimizing $\rho(\mathrm{kmerAt}\ k\ \mathrm{win}\ i)$
within a window of length $w + k - 1$. -/
def minimizerPick {σ k : ℕ} (ρ : OrderPerm σ k) (w : ℕ) (hw : 1 ≤ w)
    (win : WordLen σ (w + k - 1)) : Fin w :=
  let S : Finset (Fin (σ ^ k)) :=
    Finset.univ.image (fun i : Fin w ↦ ρ (kmerAt k win i.1 (by have := i.isLt; omega)))
  let hSne : S.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hw⟩, Finset.mem_univ _⟩
  let minRank : Fin (σ ^ k) := S.min' hSne
  ((Finset.univ : Finset (Fin w)).filter
    (fun i ↦ ρ (kmerAt k win i.1 (by have := i.isLt; omega)) = minRank)).min'
    (by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)

/-- Exact specification of `minimizerPick`: minimality across all $w$ $k$-mer positions and
strict leftmost tie-breaking. -/
theorem minimizerPick_spec {σ k : ℕ} (ρ : OrderPerm σ k) (w : ℕ) (hw : 1 ≤ w)
    (win : WordLen σ (w + k - 1)) :
    (∀ j : Fin w,
      ρ (kmerAt k win (minimizerPick ρ w hw win).1
        (by have := (minimizerPick ρ w hw win).isLt; omega)) ≤
      ρ (kmerAt k win j.1 (by have := j.isLt; omega))) ∧
    (∀ j < minimizerPick ρ w hw win,
      ρ (kmerAt k win (minimizerPick ρ w hw win).1
        (by have := (minimizerPick ρ w hw win).isLt; omega)) <
      ρ (kmerAt k win j.1 (by have := j.isLt; omega))) := by
  let S := Finset.univ.image
    (fun i : Fin w ↦ ρ (kmerAt k win i.1 (by have := i.isLt; omega)))
  have hSne : S.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hw⟩, Finset.mem_univ _⟩
  let minRank := S.min' hSne
  let F := (Finset.univ : Finset (Fin w)).filter
    (fun i ↦ ρ (kmerAt k win i.1 (by have := i.isLt; omega)) = minRank)
  have hFne : F.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hmem : minimizerPick ρ w hw win ∈ F := by
    change F.min' hFne ∈ F
    exact Finset.min'_mem F hFne
  have hpick_eq :
      ρ (kmerAt k win (minimizerPick ρ w hw win).1
        (by have := (minimizerPick ρ w hw win).isLt; omega)) = minRank :=
    (Finset.mem_filter.mp hmem).2
  constructor
  · intro j
    rw [hpick_eq]
    exact Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · intro j hj
    have hj_not : j ∉ F := by
      intro hmem_j
      have hle : minimizerPick ρ w hw win ≤ j := by
        change F.min' hFne ≤ j
        exact Finset.min'_le F j hmem_j
      exact absurd hle (not_le_of_gt hj)
    have hle : minRank ≤ ρ (kmerAt k win j.1 (by have := j.isLt; omega)) :=
      Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hne : minRank ≠ ρ (kmerAt k win j.1 (by have := j.isLt; omega)) := by
      intro heq
      exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
    rw [hpick_eq]
    exact lt_of_le_of_ne hle hne

/-- Minimality property of `minimizerPick`. -/
theorem minimizerPick_le {σ k : ℕ} (ρ : OrderPerm σ k) (w : ℕ) (hw : 1 ≤ w)
    (win : WordLen σ (w + k - 1)) (j : Fin w) :
    ρ (kmerAt k win (minimizerPick ρ w hw win).1
      (by have := (minimizerPick ρ w hw win).isLt; omega)) ≤
    ρ (kmerAt k win j.1 (by have := j.isLt; omega)) :=
  (minimizerPick_spec ρ w hw win).1 j

/-- Strict leftmost tie-breaking property of `minimizerPick`. -/
theorem minimizerPick_lt_of_lt {σ k : ℕ} (ρ : OrderPerm σ k) (w : ℕ) (hw : 1 ≤ w)
    (win : WordLen σ (w + k - 1)) {j : Fin w} (hj : j < minimizerPick ρ w hw win) :
    ρ (kmerAt k win (minimizerPick ρ w hw win).1
      (by have := (minimizerPick ρ w hw win).isLt; omega)) <
    ρ (kmerAt k win j.1 (by have := j.isLt; omega)) :=
  (minimizerPick_spec ρ w hw win).2 j hj

/-- Uniqueness characterization of `minimizerPick ρ w hw win`. -/
theorem eq_minimizerPick_iff {σ k : ℕ} (ρ : OrderPerm σ k) (w : ℕ) (hw : 1 ≤ w)
    (win : WordLen σ (w + k - 1)) (i : Fin w) :
    i = minimizerPick ρ w hw win ↔
      (∀ j : Fin w,
        ρ (kmerAt k win i.1 (by have := i.isLt; omega)) ≤
        ρ (kmerAt k win j.1 (by have := j.isLt; omega))) ∧
      (∀ j < i,
        ρ (kmerAt k win i.1 (by have := i.isLt; omega)) <
        ρ (kmerAt k win j.1 (by have := j.isLt; omega))) := by
  constructor
  · rintro rfl
    exact minimizerPick_spec ρ w hw win
  · rintro ⟨hmin, hleft⟩
    rcases lt_trichotomy i (minimizerPick ρ w hw win) with hlt | rfl | hgt
    · exact absurd (minimizerPick_lt_of_lt ρ w hw win hlt)
        (not_lt_of_ge (hmin (minimizerPick ρ w hw win)))
    · rfl
    · exact absurd (hleft _ hgt) (not_lt_of_ge (minimizerPick_le ρ w hw win i))

/-- The minimizer sampling scheme $\mathcal{S}_\rho$ associated to an order `ρ : OrderPerm σ k`
and window parameter $w \ge 1$. -/
def minimizerScheme {σ k : ℕ} (ρ : OrderPerm σ k) (w : ℕ) (hw : 1 ≤ w) :
    SamplingScheme σ k w :=
  ⟨minimizerPick ρ w hw⟩

/-- Unfolding of choosing inside `minimizerScheme ρ w hw`. -/
@[simp, grind =]
theorem minimizerScheme_choose {σ k : ℕ} (ρ : OrderPerm σ k) (w : ℕ) (hw : 1 ≤ w)
    (win : WordLen σ (w + k - 1)) :
    (minimizerScheme ρ w hw).choose win = minimizerPick ρ w hw win :=
  rfl

/-- Gamechanger predicate on a $(w + k)$-word `v` with respect to `ρ : OrderPerm σ k`: the
minimal $k$-mer of `v` under `ρ` is either its $k$-prefix (index $0$) or its unique $k$-suffix
(index $w$). -/
def IsGamechanger {σ k w : ℕ} (ρ : OrderPerm σ k) (v : WordLen σ (w + k)) : Prop :=
  (∀ j : Fin (w + 1), ρ (kmerAt k v 0) ≤ ρ (kmerAt k v j.1 (by have := j.isLt; omega))) ∨
    (∀ j : Fin (w + 1), j.1 < w →
      ρ (kmerAt k v w) < ρ (kmerAt k v j.1 (by have := j.isLt; omega)))

/-- Definitional unfolding of `IsGamechanger`. -/
theorem isGamechangerProp_def {σ k w : ℕ} (ρ : OrderPerm σ k) (v : WordLen σ (w + k)) :
    IsGamechanger ρ v =
      ((∀ j : Fin (w + 1), ρ (kmerAt k v 0) ≤ ρ (kmerAt k v j.1 (by have := j.isLt; omega))) ∨
        (∀ j : Fin (w + 1), j.1 < w →
          ρ (kmerAt k v w) < ρ (kmerAt k v j.1 (by have := j.isLt; omega)))) :=
  rfl

/-- Equivalence between `IsGamechanger ρ v` and the prose condition "either the $k$-prefix of `v`
is minimal or the $k$-suffix of `v` is minimal and has no earlier occurrence in `v`". -/
theorem isGamechanger_iff {σ k w : ℕ} (ρ : OrderPerm σ k) (v : WordLen σ (w + k)) :
    IsGamechanger ρ v ↔
      (∀ j : Fin (w + 1), ρ (kmerAt k v 0) ≤ ρ (kmerAt k v j.1 (by have := j.isLt; omega))) ∨
        ((∀ j : Fin (w + 1), ρ (kmerAt k v w) ≤ ρ (kmerAt k v j.1 (by have := j.isLt; omega))) ∧
          ∀ j : Fin (w + 1), j.1 < w →
            kmerAt k v j.1 (by have := j.isLt; omega) ≠ kmerAt k v w) := by
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨fun j ↦ ?_, fun j hj hEq ↦ ?_⟩
      · by_cases hlt : j.1 < w
        · exact le_of_lt (h j hlt)
        · have hjw : j.1 = w := by have := j.isLt; omega
          simp [hjw]
      · exact ne_of_lt (h j hj) (congrArg ρ hEq).symm
  · rintro (h | ⟨hmin, huniq⟩)
    · exact Or.inl h
    · refine Or.inr fun j hj ↦ ?_
      refine lt_of_le_of_ne (hmin j) fun heq ↦ ?_
      exact huniq j hj (ρ.injective heq.symm)

instance instDecidablePredIsGamechanger {σ k w : ℕ} (ρ : OrderPerm σ k) :
    DecidablePred (IsGamechanger (w := w) ρ) :=
  fun v ↦ inferInstanceAs (Decidable
    ((∀ j : Fin (w + 1), ρ (kmerAt k v 0) ≤ ρ (kmerAt k v j.1 (by have := j.isLt; omega))) ∨
      (∀ j : Fin (w + 1), j.1 < w →
        ρ (kmerAt k v w) < ρ (kmerAt k v j.1 (by have := j.isLt; omega)))))

/-- Boolean decision procedure for `IsGamechanger ρ v`. -/
def isGamechanger {σ k w : ℕ} (ρ : OrderPerm σ k) (v : WordLen σ (w + k)) : Bool :=
  decide (IsGamechanger ρ v)

/-- Boolean equivalence `isGamechanger ρ v = true ↔ IsGamechanger ρ v`. -/
@[simp, grind =]
theorem isGamechanger_eq_true_iff {σ k w : ℕ} (ρ : OrderPerm σ k) (v : WordLen σ (w + k)) :
    isGamechanger ρ v = true ↔ IsGamechanger ρ v :=
  iff_of_eq decide_eq_true_eq

/-- The finset of all $\sigma$-ary $(w + k)$-words that are gamechangers for `ρ : OrderPerm σ k`.
-/
def gamechangerFinset {σ k : ℕ} (ρ : OrderPerm σ k) (w : ℕ) : Finset (WordLen σ (w + k)) :=
  Finset.univ.filter (fun v ↦ IsGamechanger ρ v)

/-- Definitional unfolding of `gamechangerFinset`. -/
theorem gamechangerFinset_def {σ k : ℕ} (ρ : OrderPerm σ k) (w : ℕ) :
    gamechangerFinset ρ w = Finset.univ.filter (fun v ↦ IsGamechanger ρ v) :=
  rfl

/-- Membership characterization for `gamechangerFinset ρ w`. -/
@[simp, grind =]
theorem mem_gamechangerFinset {σ k : ℕ} (ρ : OrderPerm σ k) (w : ℕ) (v : WordLen σ (w + k)) :
    v ∈ gamechangerFinset ρ w ↔ IsGamechanger ρ v := by
  simp [gamechangerFinset]

/-- Asymptotic gamechanger density $D_\rho$ of the minimizer $\mathcal{S}_\rho$ for window
parameter $w$: fraction of gamechangers among all $\sigma$-ary $(w + k)$-words. -/
def gamechangerDensity {σ k : ℕ} (ρ : OrderPerm σ k) (w : ℕ) : ℚ :=
  ((gamechangerFinset ρ w).card : ℚ) / (σ : ℚ) ^ (w + k)

/-- Definitional unfolding of `gamechangerDensity`. -/
theorem gamechangerDensity_def {σ k : ℕ} (ρ : OrderPerm σ k) (w : ℕ) :
    gamechangerDensity ρ w = ((gamechangerFinset ρ w).card : ℚ) / (σ : ℚ) ^ (w + k) :=
  rfl

/-- Nonnegativity of `gamechangerDensity`. -/
theorem gamechangerDensity_nonneg {σ k : ℕ} (ρ : OrderPerm σ k) (w : ℕ) :
    0 ≤ gamechangerDensity ρ w := by
  rw [gamechangerDensity_def]
  positivity

/-- Upper bound `gamechangerDensity ρ w ≤ 1`. -/
theorem gamechangerDensity_le_one {σ k : ℕ} (ρ : OrderPerm σ k) (w : ℕ) :
    gamechangerDensity ρ w ≤ 1 := by
  rw [gamechangerDensity_def]
  by_cases h : (σ : ℚ) ^ (w + k) = 0
  · simp [h]
  · have hpos : (0 : ℚ) < (σ : ℚ) ^ (w + k) := lt_of_le_of_ne (by positivity) (Ne.symm h)
    rw [div_le_one hpos]
    have hle : (gamechangerFinset ρ w).card ≤ σ ^ (w + k) := by
      simpa [card_wordLen] using Finset.card_le_univ (gamechangerFinset ρ w)
    exact_mod_cast hle

private lemma kmerAt_windowAt_left {σ k w n : ℕ} (x : WordLen σ n) {t : ℕ} (ht : t + (w + k) ≤ n)
    (j : Fin w) :
    kmerAt k (windowAt k w x ⟨t, by have := j.isLt; omega⟩) j.1 (by have := j.isLt; omega) =
      kmerAt k (sliceWord x t (w + k) ht) j.1 (by have := j.isLt; omega) := by
  change kmerAt k (sliceWord x t (w + k - 1) _) j.1 _ =
    kmerAt k (sliceWord x t (w + k) ht) j.1 _
  rw [kmerAt_sliceWord, kmerAt_sliceWord]

private lemma kmerAt_windowAt_right {σ k w n : ℕ} (x : WordLen σ n) {t : ℕ} (ht : t + (w + k) ≤ n)
    (j : Fin w) :
    kmerAt k (windowAt k w x ⟨t + 1, by have := j.isLt; omega⟩) j.1
        (by have := j.isLt; omega) =
      kmerAt k (sliceWord x t (w + k) ht) (j.1 + 1) (by have := j.isLt; omega) := by
  change kmerAt k (sliceWord x (t + 1) (w + k - 1) _) j.1 _ =
    kmerAt k (sliceWord x t (w + k) ht) (j.1 + 1) _
  rw [kmerAt_sliceWord, kmerAt_sliceWord]
  ext1
  have hidx : t + 1 + j.1 = t + (j.1 + 1) := by omega
  simp [hidx]

/-- Monotonicity of marked positions between adjacent windows under a minimizer scheme. -/
theorem minimizer_step_le {σ k w n : ℕ} (ρ : OrderPerm σ k) (hw : 1 ≤ w) (x : WordLen σ n)
    (t : ℕ) (ht : t + (w + k) ≤ n) :
    t + (minimizerPick ρ w hw (windowAt k w x ⟨t, by omega⟩)).1 ≤
      (t + 1) + (minimizerPick ρ w hw (windowAt k w x ⟨t + 1, by omega⟩)).1 := by
  let W0 := windowAt k w x ⟨t, by omega⟩
  let W1 := windowAt k w x ⟨t + 1, by omega⟩
  let v := sliceWord x t (w + k) ht
  let i0 := minimizerPick ρ w hw W0
  let i1 := minimizerPick ρ w hw W1
  change t + i0.1 ≤ (t + 1) + i1.1
  by_contra hnot
  have hgt : i1.1 + 1 < i0.1 := by omega
  let j0 : Fin w := ⟨i1.1 + 1, by have := i0.isLt; omega⟩
  let j1 : Fin w := ⟨i0.1 - 1, by have := i0.isLt; omega⟩
  have hj0_lt : j0 < i0 := by simp [Fin.lt_def, j0, hgt]
  have h1 : ρ (kmerAt k W0 i0.1 (by have := i0.isLt; omega)) <
      ρ (kmerAt k W0 j0.1 (by have := j0.isLt; omega)) :=
    minimizerPick_lt_of_lt ρ w hw W0 hj0_lt
  have h2 : ρ (kmerAt k W1 i1.1 (by have := i1.isLt; omega)) ≤
      ρ (kmerAt k W1 j1.1 (by have := j1.isLt; omega)) :=
    minimizerPick_le ρ w hw W1 j1
  rw [kmerAt_windowAt_left x ht i0, kmerAt_windowAt_left x ht j0] at h1
  rw [kmerAt_windowAt_right x ht i1, kmerAt_windowAt_right x ht j1] at h2
  have hj1_eq : j1.1 + 1 = i0.1 := by simp [j1]; omega
  have heq : kmerAt k v (j1.1 + 1) (by have := j1.isLt; omega) =
      kmerAt k v i0.1 (by have := i0.isLt; omega) := by
    ext1; simp [hj1_eq]
  rw [heq] at h2
  have h1' : ρ (kmerAt k v i0.1 (by have := i0.isLt; omega)) <
      ρ (kmerAt k v (i1.1 + 1) (by have := i1.isLt; omega)) := by
    simpa [j0] using h1
  exact absurd h2 (not_le_of_gt h1')

/-- Fundamental window-step characterization: moving from window `t` to window `t + 1` under
`minimizerScheme ρ w hw` marks a strictly new position if and only if the $(w + k)$-slice at
`t` is a gamechanger for `ρ`. -/
theorem marked_step_iff_isGamechanger {σ k w n : ℕ} (ρ : OrderPerm σ k) (hw : 1 ≤ w)
    (x : WordLen σ n) (t : ℕ) (ht : t + (w + k) ≤ n) :
    t + (minimizerPick ρ w hw (windowAt k w x ⟨t, by omega⟩)).1 <
        (t + 1) + (minimizerPick ρ w hw (windowAt k w x ⟨t + 1, by omega⟩)).1 ↔
      IsGamechanger ρ (sliceWord x t (w + k) ht) := by
  let W0 := windowAt k w x ⟨t, by omega⟩
  let W1 := windowAt k w x ⟨t + 1, by omega⟩
  let v := sliceWord x t (w + k) ht
  let i0 := minimizerPick ρ w hw W0
  let i1 := minimizerPick ρ w hw W1
  change t + i0.1 < (t + 1) + i1.1 ↔ IsGamechanger ρ v
  constructor
  · intro hlt
    have hi_lt : i0.1 < i1.1 + 1 := by omega
    by_cases hi0 : i0.1 = 0
    · by_cases hi1 : i1.1 + 1 < w
      · refine Or.inl fun j ↦ ?_
        by_cases hjw : j.1 < w
        · have hle := minimizerPick_le ρ w hw W0 ⟨j.1, hjw⟩
          rw [kmerAt_windowAt_left x ht i0, kmerAt_windowAt_left x ht ⟨j.1, hjw⟩] at hle
          simpa [hi0] using hle
        · have hj_eq : j.1 = w := by have := j.isLt; omega
          have h0_le : ρ (kmerAt k v 0) ≤
              ρ (kmerAt k v (i1.1 + 1) (by have := i1.isLt; omega)) := by
            have hle := minimizerPick_le ρ w hw W0 ⟨i1.1 + 1, hi1⟩
            rw [kmerAt_windowAt_left x ht i0,
              kmerAt_windowAt_left x ht ⟨i1.1 + 1, hi1⟩] at hle
            simpa [hi0] using hle
          have hi1_le : ρ (kmerAt k v (i1.1 + 1) (by have := i1.isLt; omega)) ≤
              ρ (kmerAt k v w) := by
            have hle := minimizerPick_le ρ w hw W1 ⟨w - 1, by omega⟩
            rw [kmerAt_windowAt_right x ht i1,
              kmerAt_windowAt_right x ht ⟨w - 1, by omega⟩] at hle
            have hw_eq : (w - 1) + 1 = w := by omega
            have heq : kmerAt k v ((w - 1) + 1) (by omega) = kmerAt k v w := by
              ext1; simp [hw_eq]
            simpa [heq, v] using hle
          have h0w : ρ (kmerAt k v 0) ≤ ρ (kmerAt k v w) := h0_le.trans hi1_le
          have heq : kmerAt k v j.1 (by have := j.isLt; omega) = kmerAt k v w := by
            ext1; simp [hj_eq]
          rwa [heq]
      · have hi1_eq : i1.1 = w - 1 := by have := i1.isLt; omega
        rcases le_or_gt (ρ (kmerAt k v 0)) (ρ (kmerAt k v w)) with h0w | hw0
        · refine Or.inl fun j ↦ ?_
          by_cases hjw : j.1 < w
          · have hle := minimizerPick_le ρ w hw W0 ⟨j.1, hjw⟩
            rw [kmerAt_windowAt_left x ht i0,
              kmerAt_windowAt_left x ht ⟨j.1, hjw⟩] at hle
            simpa [hi0] using hle
          · have hj_eq : j.1 = w := by have := j.isLt; omega
            have heq : kmerAt k v j.1 (by have := j.isLt; omega) = kmerAt k v w := by
              ext1; simp [hj_eq]
            rwa [heq]
        · refine Or.inr fun j hj ↦ ?_
          by_cases hj0 : j.1 = 0
          · have heq : kmerAt k v j.1 (by have := j.isLt; omega) = kmerAt k v 0 := by
              ext1; simp [hj0]
            rwa [heq]
          · have hj_lt : (⟨j.1 - 1, by omega⟩ : Fin w) < i1 := by
              simp [Fin.lt_def, hi1_eq]; omega
            have hlt1 := minimizerPick_lt_of_lt ρ w hw W1 hj_lt
            rw [kmerAt_windowAt_right x ht i1,
              kmerAt_windowAt_right x ht ⟨j.1 - 1, by omega⟩] at hlt1
            have hw1 : i1.1 + 1 = w := by omega
            have hj1 : j.1 - 1 + 1 = j.1 := by omega
            have heq1 : kmerAt k v (i1.1 + 1) (by have := i1.isLt; omega) = kmerAt k v w := by
              ext1; simp [hw1]
            have heq2 : kmerAt k v (j.1 - 1 + 1) (by omega) =
                kmerAt k v j.1 (by have := j.isLt; omega) := by
              ext1; simp [hj1]
            simpa [heq1, heq2, v] using hlt1
    · have hj_lt : (⟨i0.1 - 1, by have := i0.isLt; omega⟩ : Fin w) < i1 := by
        simp [Fin.lt_def]; omega
      have hlt1 := minimizerPick_lt_of_lt ρ w hw W1 hj_lt
      rw [kmerAt_windowAt_right x ht i1,
        kmerAt_windowAt_right x ht ⟨i0.1 - 1, by have := i0.isLt; omega⟩] at hlt1
      have hi0_eq : i0.1 - 1 + 1 = i0.1 := by omega
      have heq_i0 : kmerAt k v (i0.1 - 1 + 1) (by have := i0.isLt; omega) =
          kmerAt k v i0.1 (by have := i0.isLt; omega) := by
        ext1; simp [hi0_eq]
      rw [heq_i0] at hlt1
      have hi1_eq : i1.1 = w - 1 := by
        by_contra hne
        have hi1_lt : i1.1 + 1 < w := by have := i1.isLt; omega
        have hle0 := minimizerPick_le ρ w hw W0 ⟨i1.1 + 1, hi1_lt⟩
        rw [kmerAt_windowAt_left x ht i0,
          kmerAt_windowAt_left x ht ⟨i1.1 + 1, hi1_lt⟩] at hle0
        exact absurd hlt1 (not_lt_of_ge hle0)
      have hw1 : i1.1 + 1 = w := by omega
      have heq_w : kmerAt k v (i1.1 + 1) (by have := i1.isLt; omega) = kmerAt k v w := by
        ext1; simp [hw1]
      rw [heq_w] at hlt1
      refine Or.inr fun j hj ↦ ?_
      by_cases hj0 : j.1 = 0
      · have h0_lt : (⟨0, hw⟩ : Fin w) < i0 := by simp [Fin.lt_def]; omega
        have hlt0 := minimizerPick_lt_of_lt ρ w hw W0 h0_lt
        rw [kmerAt_windowAt_left x ht i0, kmerAt_windowAt_left x ht ⟨0, hw⟩] at hlt0
        have heq0 : kmerAt k v j.1 (by have := j.isLt; omega) = kmerAt k v 0 := by
          ext1; simp [hj0]
        rw [heq0]
        exact hlt1.trans hlt0
      · have hj_lt1 : (⟨j.1 - 1, by omega⟩ : Fin w) < i1 := by
          simp [Fin.lt_def, hi1_eq]; omega
        have hlt_j := minimizerPick_lt_of_lt ρ w hw W1 hj_lt1
        rw [kmerAt_windowAt_right x ht i1,
          kmerAt_windowAt_right x ht ⟨j.1 - 1, by omega⟩] at hlt_j
        have hj1 : j.1 - 1 + 1 = j.1 := by omega
        have heq_j : kmerAt k v (j.1 - 1 + 1) (by omega) =
            kmerAt k v j.1 (by have := j.isLt; omega) := by
          ext1; simp [hj1]
        simpa [heq_w, heq_j, v] using hlt_j
  · rintro (hpref | hsuf)
    · have hi0_zero : i0.1 = 0 := by
        by_contra hne
        have h0_lt : (⟨0, hw⟩ : Fin w) < i0 := by simp [Fin.lt_def]; omega
        have hlt0 := minimizerPick_lt_of_lt ρ w hw W0 h0_lt
        rw [kmerAt_windowAt_left x ht i0, kmerAt_windowAt_left x ht ⟨0, hw⟩] at hlt0
        have hle0 := hpref ⟨i0.1, by have := i0.isLt; omega⟩
        exact absurd hlt0 (not_lt_of_ge hle0)
      omega
    · have hi1_last : i1.1 = w - 1 := by
        by_contra hne
        have hi1_lt : i1.1 + 1 < w := by have := i1.isLt; omega
        have hle1 := minimizerPick_le ρ w hw W1 ⟨w - 1, by omega⟩
        rw [kmerAt_windowAt_right x ht i1,
          kmerAt_windowAt_right x ht ⟨w - 1, by omega⟩] at hle1
        have hw1 : (w - 1) + 1 = w := by omega
        have heq_w : kmerAt k v ((w - 1) + 1) (by omega) = kmerAt k v w := by
          ext1; simp [hw1]
        rw [heq_w] at hle1
        have hlt_w := hsuf ⟨i1.1 + 1, by omega⟩ hi1_lt
        exact absurd hle1 (not_le_of_gt hlt_w)
      have := i0.isLt
      omega

private theorem monotone_of_step {α : Type*} [Preorder α] {M : ℕ} (f : Fin (M + 1) → α)
    (hstep : ∀ t : ℕ, (ht : t + 1 < M + 1) → f ⟨t, by omega⟩ ≤ f ⟨t + 1, ht⟩) :
    Monotone f := by
  intro a b hab
  change a.1 ≤ b.1 at hab
  have hind : ∀ (d : ℕ) (hd : a.1 + d < M + 1), f a ≤ f ⟨a.1 + d, hd⟩ := by
    intro d hd
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (ih (by omega)).trans (hstep (a.1 + d) hd)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  have hlt : a.1 + d < M + 1 := by have := b.isLt; omega
  have hba : (⟨a.1 + d, hlt⟩ : Fin (M + 1)) = b := Fin.ext hd.symm
  simpa [hba] using hind d hlt

/-- Cardinality of the image of a monotone function `Fin (M + 1) → α` into a linear order. -/
private theorem card_image_monotone_fin {α : Type*} [LinearOrder α] :
    ∀ (M : ℕ) (f : Fin (M + 1) → α), Monotone f →
      (Finset.univ.image f).card =
        1 + (Finset.univ.filter (fun t : Fin M ↦ f t.castSucc < f t.succ)).card
  | 0, f, _ => by
      have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
        ext x; simp [Fin.eq_zero x]
      simp
  | M + 1, f, hf => by
      let g : Fin (M + 1) → α := fun i ↦ f i.castSucc
      have hg : Monotone g := fun a b hab ↦ hf (Fin.castSucc_le_castSucc_iff.mpr hab)
      have ih := card_image_monotone_fin M g hg
      have hsucc_last : (Fin.last M).succ = Fin.last (M + 1) := by ext; simp
      have himg : (Finset.univ : Finset (Fin (M + 2))).image f =
          insert (f (Fin.last (M + 1))) ((Finset.univ : Finset (Fin (M + 1))).image g) := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, g]
        constructor
        · rintro ⟨i, rfl⟩
          rcases i.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
          · exact Or.inr ⟨j, rfl⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨j, rfl⟩)
          · exact ⟨Fin.last (M + 1), rfl⟩
          · exact ⟨j.castSucc, rfl⟩
      have hfilt : (Finset.univ.filter (fun t : Fin (M + 1) ↦ f t.castSucc < f t.succ)).card =
          (Finset.univ.filter (fun t : Fin M ↦ g t.castSucc < g t.succ)).card +
            (if f (Fin.last M).castSucc < f (Fin.last (M + 1)) then 1 else 0) := by
        let S : Finset (Fin M) := Finset.univ.filter (fun t ↦ g t.castSucc < g t.succ)
        have hmem_iff : ∀ t : Fin (M + 1),
            (f t.castSucc < f t.succ) ↔
              (t = Fin.last M ∧ f (Fin.last M).castSucc < f (Fin.last (M + 1))) ∨
              ∃ s ∈ S, s.castSucc = t := by
          intro t
          rcases t.eq_castSucc_or_eq_last with ⟨s, rfl⟩ | rfl
          · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, g]
            constructor
            · intro h
              right
              refine ⟨s, ?_, rfl⟩
              simpa [Fin.castSucc_succ] using h
            · rintro (⟨hs, _⟩ | ⟨s', hs', hs_eq⟩)
              · exact absurd hs (Fin.castSucc_lt_last s).ne
              · obtain rfl : s' = s := Fin.castSucc_injective _ hs_eq
                simpa [Fin.castSucc_succ] using hs'
          · simp only [S, hsucc_last, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h; exact Or.inl h
            · rintro (h | ⟨s, _, hs_eq⟩)
              · exact h
              · exact absurd hs_eq (Fin.castSucc_lt_last s).ne
        by_cases hlast : f (Fin.last M).castSucc < f (Fin.last (M + 1))
        · have hset : Finset.univ.filter (fun t : Fin (M + 1) ↦ f t.castSucc < f t.succ) =
              insert (Fin.last M) (S.image Fin.castSucc) := by
            ext t
            simp [hmem_iff t, hlast]
          rw [hset, Finset.card_insert_of_notMem,
            Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
          · simp [S, hlast]
          · simp only [Finset.mem_image, not_exists, not_and]
            intro s _; exact (Fin.castSucc_lt_last s).ne
        · have hset : Finset.univ.filter (fun t : Fin (M + 1) ↦ f t.castSucc < f t.succ) =
              S.image Fin.castSucc := by
            ext t
            simp [hmem_iff t, hlast]
          rw [hset, Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
          simp [S, hlast]
      have hle_last : f (Fin.last M).castSucc ≤ f (Fin.last (M + 1)) := hf (Fin.le_last _)
      by_cases hlt : f (Fin.last M).castSucc < f (Fin.last (M + 1))
      · have hnotmem : f (Fin.last (M + 1)) ∉ (Finset.univ : Finset (Fin (M + 1))).image g := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, g]
          rintro ⟨j, hj⟩
          have hj_le : f j.castSucc ≤ f (Fin.last M).castSucc := by
            change g j ≤ g (Fin.last M)
            exact hg (Fin.le_last j)
          rw [hj] at hj_le
          exact absurd hlt (not_lt_of_ge hj_le)
        rw [himg, Finset.card_insert_of_notMem hnotmem, ih, hfilt]
        simp [hlt]
        omega
      · have heq : f (Fin.last M).castSucc = f (Fin.last (M + 1)) :=
          le_antisymm hle_last (not_lt.mp hlt)
        have hmem : f (Fin.last (M + 1)) ∈ (Finset.univ : Finset (Fin (M + 1))).image g := by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, g]
          exact ⟨Fin.last M, heq⟩
        rw [himg, Finset.insert_eq_of_mem hmem, ih, hfilt]
        simp [hlt]

/-- Exact count of marked positions on `x : WordLen σ n` under `minimizerScheme ρ w hw`: one
initial mark plus one new mark for every gamechanger $(w + k)$-slice in `x`. -/
theorem card_markedPositions_minimizer {σ k w n : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w)
    (hn : w + k ≤ n) (ρ : OrderPerm σ k) (x : WordLen σ n) :
    (markedPositions (minimizerScheme ρ w hw) x).card =
      1 + ∑ t : Fin (n - (w + k) + 1),
        if IsGamechanger ρ (sliceWord x t.1 (w + k) (by have := t.isLt; omega)) then 1 else 0 := by
  let M := n - (w + k) + 1
  let f : Fin (M + 1) → Fin n := fun j ↦
    let i : Fin (n + 1 - (w + k - 1)) := ⟨j.1, by omega⟩
    ⟨i.1 + (minimizerPick ρ w hw (windowAt k w x i)).1, by
      have := i.isLt
      have := (minimizerPick ρ w hw (windowAt k w x i)).isLt
      omega⟩
  have hf_mono : Monotone f := by
    apply monotone_of_step
    intro t ht
    have ht' : t + (w + k) ≤ n := by omega
    exact minimizer_step_le ρ hw x t ht'
  have himg : markedPositions (minimizerScheme ρ w hw) x = Finset.univ.image f := by
    rw [markedPositions_eq_image hk]
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, minimizerScheme_choose, f]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.1, by omega⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.1, by omega⟩, rfl⟩
  rw [himg, card_image_monotone_fin M f hf_mono]
  congr 1
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht : t.1 + (w + k) ≤ n := by have := t.isLt; omega
  have hiff := marked_step_iff_isGamechanger ρ hw x t.1 ht
  have h1 : (f t.castSucc).1 = t.1 +
      (minimizerPick ρ w hw (windowAt k w x ⟨t.1, by omega⟩)).1 := rfl
  have h2 : (f t.succ).1 = (t.1 + 1) +
      (minimizerPick ρ w hw (windowAt k w x ⟨t.1 + 1, by omega⟩)).1 := rfl
  have hlt_iff : f t.castSucc < f t.succ ↔
      IsGamechanger ρ (sliceWord x t.1 (w + k) ht) := by
    rw [Fin.lt_def, h1, h2]
    exact hiff
  simp [hlt_iff]

/-- Exact finite-length expected density formula for a minimizer scheme $\mathcal{S}_\rho$:
for $1 \le \sigma, 1 \le k, 1 \le w$ and $n \ge w + k$,
$$D_{\mathcal{S}_\rho}(n) = \frac{1 + (n - (w + k) + 1) \cdot D_\rho}{n}.$$ -/
theorem expectedDensityN_minimizer {σ k w n : ℕ} (hσ : 1 ≤ σ) (hk : 1 ≤ k) (hw : 1 ≤ w)
    (hn : w + k ≤ n) (ρ : OrderPerm σ k) :
    expectedDensityN (minimizerScheme ρ w hw) n =
      (1 + ((n - (w + k) + 1 : ℕ) : ℚ) * gamechangerDensity ρ w) / (n : ℚ) := by
  have hcard_sum :
      ∑ x : WordLen σ n, ((markedPositions (minimizerScheme ρ w hw) x).card : ℚ) =
        (σ : ℚ) ^ n +
          ((n - (w + k) + 1 : ℕ) : ℚ) * (σ : ℚ) ^ (n - (w + k)) *
            ((gamechangerFinset ρ w).card : ℚ) := by
    have hstep : ∀ x : WordLen σ n,
        ((markedPositions (minimizerScheme ρ w hw) x).card : ℚ) =
          1 + ∑ t : Fin (n - (w + k) + 1),
            if IsGamechanger ρ (sliceWord x t.1 (w + k) (by have := t.isLt; omega))
            then (1 : ℚ) else 0 := by
      intro x
      have hc := card_markedPositions_minimizer hk hw hn ρ x
      exact_mod_cast hc
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_wordLen,
      nsmul_eq_mul, mul_one]
    congr 1
    · push_cast; rfl
    · rw [Finset.sum_comm]
      have hterm : ∀ t : Fin (n - (w + k) + 1),
          (∑ x : WordLen σ n,
            if IsGamechanger ρ (sliceWord x t.1 (w + k) (by have := t.isLt; omega))
            then (1 : ℚ) else 0) =
            (σ : ℚ) ^ (n - (w + k)) * ((gamechangerFinset ρ w).card : ℚ) := by
        intro t
        have ht : t.1 + (w + k) ≤ n := by have := t.isLt; omega
        let eqv := wordLenSplitEquiv (σ := σ) ht
        rw [Fintype.sum_equiv eqv
          (fun x ↦ if IsGamechanger ρ (sliceWord x t.1 (w + k) (by have := t.isLt; omega))
            then (1 : ℚ) else 0)
          (fun p ↦ if IsGamechanger ρ p.2.1 then (1 : ℚ) else 0)
          (fun _ ↦ rfl)]
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _]
        dsimp only
        have hconst : ∀ (_a : WordLen σ t.1) (b : WordLen σ (w + k)),
            (∑ _c : WordLen σ (n - (t.1 + (w + k))),
              if IsGamechanger ρ b then (1 : ℚ) else 0) =
              ((σ ^ (n - (t.1 + (w + k))) : ℕ) : ℚ) *
                (if IsGamechanger ρ b then (1 : ℚ) else 0) := fun _ _ ↦ by
          rw [Finset.sum_const, Finset.card_univ, card_wordLen, nsmul_eq_mul]
        rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ hconst a b]
        have hsum_q : (∑ q : WordLen σ (w + k), if IsGamechanger ρ q then (1 : ℚ) else 0) =
            ((gamechangerFinset ρ w).card : ℚ) := by
          rw [gamechangerFinset_def, Finset.card_filter]
          simp
        have hcomm :
            (∑ _a : WordLen σ t.1, ∑ b : WordLen σ (w + k),
              ((σ ^ (n - (t.1 + (w + k))) : ℕ) : ℚ) *
                (if IsGamechanger ρ b then (1 : ℚ) else 0)) =
            (σ : ℚ) ^ t.1 * ((σ : ℚ) ^ (n - (t.1 + (w + k))) *
              ∑ b : WordLen σ (w + k), if IsGamechanger ρ b then (1 : ℚ) else 0) := by
          simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_wordLen,
            nsmul_eq_mul]
          push_cast
          ring
        rw [hcomm, hsum_q]
        have hexp : t.1 + (n - (t.1 + (w + k))) = n - (w + k) := by omega
        rw [← mul_assoc, ← pow_add, hexp]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
  have hσ_ne : (σ : ℚ) ≠ 0 := by positivity
  have hn_ne : (n : ℚ) ≠ 0 := by
    have : 1 ≤ n := by omega
    positivity
  have hpow_ne : (σ : ℚ) ^ n ≠ 0 := pow_ne_zero _ hσ_ne
  have hpow_wk_ne : (σ : ℚ) ^ (w + k) ≠ 0 := pow_ne_zero _ hσ_ne
  have hpow_split : (σ : ℚ) ^ n = (σ : ℚ) ^ (n - (w + k)) * (σ : ℚ) ^ (w + k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [expectedDensityN_def]
  simp_rw [markupDensity_def, ← Finset.sum_div]
  rw [hcard_sum, gamechangerDensity_def, hpow_split]
  field_simp

/-- Asymptotic convergence of the finite-length expected density of `minimizerScheme ρ w hw`
to `gamechangerDensity ρ w`. -/
theorem tendsto_minimizerDensityN_gamechangerDensity {σ k w : ℕ} (hσ : 1 ≤ σ) (hk : 1 ≤ k)
    (hw : 1 ≤ w) (ρ : OrderPerm σ k) :
    Filter.Tendsto (fun n ↦ (expectedDensityN (minimizerScheme ρ w hw) n : ℝ))
      Filter.atTop (nhds (gamechangerDensity ρ w : ℝ)) := by
  let D : ℝ := (gamechangerDensity ρ w : ℝ)
  let c : ℝ := 1 + (1 - ((w : ℝ) + (k : ℝ))) * D
  let g : ℕ → ℝ := fun n ↦ D + c / (n : ℝ)
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds D) := by
    have hzero : Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop
    simpa [g] using (tendsto_const_nhds (x := D)).add hzero
  refine hg_lim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (w + k)] with n hn
  have hq : (expectedDensityN (minimizerScheme ρ w hw) n : ℝ) =
      (((1 + ((n - (w + k) + 1 : ℕ) : ℚ) * gamechangerDensity ρ w) / (n : ℚ)) : ℝ) := by
    exact_mod_cast expectedDensityN_minimizer hσ hk hw hn ρ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    positivity
  rw [hq]
  push_cast [Nat.cast_sub hn]
  simp only [g, c, D]
  field_simp
  ring

/-- Expected density $\mathcal{DR}_\sigma(k, w)$ of a uniformly random minimizer order
$\rho \in \mathrm{Perm}(\sigma, k)$ for window size $w$. -/
def randDensity (σ k w : ℕ) : ℚ :=
  (∑ ρ : OrderPerm σ k, gamechangerDensity ρ w) / (Nat.factorial (σ ^ k) : ℚ)

/-- Definitional unfolding of `randDensity`. -/
theorem randDensity_def (σ k w : ℕ) :
    randDensity σ k w =
      (∑ ρ : OrderPerm σ k, gamechangerDensity ρ w) / (Nat.factorial (σ ^ k) : ℚ) :=
  rfl

/-- Alternate expression for `randDensity` dividing by `Fintype.card (OrderPerm σ k)`. -/
theorem randDensity_eq_div_card (σ k w : ℕ) :
    randDensity σ k w =
      (∑ ρ : OrderPerm σ k, gamechangerDensity ρ w) / (Fintype.card (OrderPerm σ k) : ℚ) := by
  rw [randDensity_def, card_orderPerm]

/-- Nonnegativity of `randDensity`. -/
theorem randDensity_nonneg (σ k w : ℕ) : 0 ≤ randDensity σ k w := by
  rw [randDensity_def]
  exact div_nonneg (Finset.sum_nonneg fun ρ _ ↦ gamechangerDensity_nonneg ρ w) (by positivity)

/-- Upper bound `randDensity σ k w ≤ 1`. -/
theorem randDensity_le_one (σ k w : ℕ) : randDensity σ k w ≤ 1 := by
  rw [randDensity_eq_div_card]
  have hcard_pos : (0 : ℚ) < (Fintype.card (OrderPerm σ k) : ℚ) := by
    rw [card_orderPerm]
    exact_mod_cast Nat.factorial_pos (σ ^ k)
  rw [div_le_one hcard_pos]
  calc
    ∑ ρ : OrderPerm σ k, gamechangerDensity ρ w
      ≤ ∑ _ρ : OrderPerm σ k, (1 : ℚ) :=
        Finset.sum_le_sum fun ρ _ ↦ gamechangerDensity_le_one ρ w
    _ = (Fintype.card (OrderPerm σ k) : ℚ) := by simp

/-- Density factor $\mathcal{DFR}_\sigma(k, w) = (w + 1) \cdot \mathcal{DR}_\sigma(k, w)$. -/
def densityFactor (σ k w : ℕ) : ℚ :=
  ((w : ℚ) + 1) * randDensity σ k w

/-- Definitional unfolding of `densityFactor`. -/
theorem densityFactor_def (σ k w : ℕ) :
    densityFactor σ k w = ((w : ℚ) + 1) * randDensity σ k w :=
  rfl

/-- For window size $w = 1$, every $(1 + k)$-word is a gamechanger, so `gamechangerDensity ρ 1 = 1`
whenever $1 \le \sigma$. -/
theorem gamechangerDensity_one {σ k : ℕ} (hσ : 1 ≤ σ) (ρ : OrderPerm σ k) :
    gamechangerDensity ρ 1 = 1 := by
  have huniv : gamechangerFinset ρ 1 = Finset.univ := by
    ext v
    simp only [mem_gamechangerFinset, Finset.mem_univ, iff_true]
    rcases le_or_gt (ρ (kmerAt k v 0)) (ρ (kmerAt k v 1)) with hle | hlt
    · refine Or.inl fun j ↦ ?_
      fin_cases j
      · exact le_rfl
      · exact hle
    · refine Or.inr fun j hj ↦ ?_
      have hj0 : j.1 = 0 := by omega
      have heq : kmerAt k v j.1 (by have := j.isLt; omega) = kmerAt k v 0 := by
        ext1; simp [hj0]
      rwa [heq]
  have hpow_ne : (σ : ℚ) ^ (1 + k) ≠ 0 := by positivity
  rw [gamechangerDensity_def, huniv, Finset.card_univ, card_wordLen]
  push_cast
  exact div_self hpow_ne

/-- For window size $w = 1$ and $1 \le \sigma$, `randDensity σ k 1 = 1`. -/
theorem randDensity_one {σ k : ℕ} (hσ : 1 ≤ σ) : randDensity σ k 1 = 1 := by
  rw [randDensity_eq_div_card]
  have hsum : ∑ ρ : OrderPerm σ k, gamechangerDensity ρ 1 =
      (Fintype.card (OrderPerm σ k) : ℚ) := by
    simp_rw [gamechangerDensity_one hσ]
    simp
  have hcard_ne : (Fintype.card (OrderPerm σ k) : ℚ) ≠ 0 := by
    rw [card_orderPerm]
    exact_mod_cast (Nat.factorial_pos (σ ^ k)).ne'
  rw [hsum, div_self hcard_ne]

/-- For window size $w = 1$ and $1 \le \sigma$, `densityFactor σ k 1 = 2`. -/
theorem densityFactor_one {σ k : ℕ} (hσ : 1 ≤ σ) : densityFactor σ k 1 = 2 := by
  rw [densityFactor_def, randDensity_one hσ]
  norm_num

end MinimizersAndGamechangers

end Papers.arxiv_2410_16968
