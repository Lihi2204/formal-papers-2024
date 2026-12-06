module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xandru Mifsud, "Flip colouring of graphs II", arXiv:2401.02315, https://arxiv.org/abs/2401.02315.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2401_02315.Defs

/-!
# Modular Sumset Disjointness and Interval Constructions in `ZMod n`

Interval arithmetic, modular sumset disjointness, sum-freeness, and `ZMod 2 × ZMod n` product
lifts supporting the Cayley flip-graph constructions of `arXiv:2401.02315`
(`sections/section3.tex`). All declarations live inside
`namespace Papers.«arxiv-2401.02315»`.

## Main declarations

- **Modular integer intervals**: `natInterval`, `natInterval_def`, `mem_natInterval_iff`,
  `mem_natInterval_iff_val`, `natInterval_nonempty_iff`, `natInterval_nonempty`,
  `natInterval_subset_natInterval`, `ncard_natInterval`, `natInterval_add_natInterval_of_le`,
  `natInterval_add_natInterval`, `ncard_natInterval_add_self`, `setLt_natInterval`,
  `disjoint_natInterval`.
- **Sumset disjointness and component structure**: `sumsetLemma_disjoint`,
  `isSumFree_natInterval_union_neg`, `disjoint_natInterval_union_neg_sumsetB`,
  `neg_natInterval_union_neg`, `neg_sumsetB_eq_self`, `zero_notMem_natInterval_union_neg`,
  `zero_notMem_sumsetB`, `disjoint_natInterval_neg_natInterval`,
  `disjoint_natInterval_add_self_neg`, `disjoint_natInterval_add_self`,
  `disjoint_natInterval_union_neg_add_self`, `disjoint_sumsetB_pos_neg_parts`,
  `ncard_natInterval_union_neg`, `ncard_sumsetB`.
- **Even-modulus extensions (`n = 2 * k`)**: `sumsetLemma_add_half_disjoint`,
  `half_notMem_natInterval_union_neg`, `half_notMem_sumsetB`,
  `neg_natInterval_union_neg_union_half`, `neg_sumsetB_union_half_eq_self`,
  `ncard_natInterval_union_neg_union_half`, `ncard_sumsetB_union_half`,
  `isSumFree_natInterval_union_neg_union_half`, `sumsetLemma_half_add_disjoint`,
  `sumsetLemma_union_half_left_disjoint`, `sumsetLemma_union_half_right_disjoint`.
- **Direct product lift in `ZMod 2 × ZMod n`**: `neg_prodLiftR_eq_self`, `neg_prodLiftB_eq_self`,
  `zero_notMem_prodLiftR`, `zero_notMem_prodLiftB`, `disjoint_prodLift`, `isSumFree_prodLiftR`,
  `disjoint_add_prodLift`, `ncard_prodLiftR`, `ncard_prodLiftB`, `sumsetLemma_prodLift`.

## Source correspondence

Section 3 (`sections/section3.tex`) of `arXiv:2401.02315v3`:
- Integer intervals $[m, l]$ and $|2B_1| = 2|B_1| - 1$: `natInterval`, `ncard_natInterval`,
  `natInterval_add_natInterval`, `ncard_natInterval_add_self`.
- Lemma 3.2 (`sumsetLemma`, `sections/section3.tex:12`): `sumsetLemma_disjoint`,
  `sumsetLemma_add_half_disjoint`, `sumsetLemma_half_add_disjoint`, and helper structural
  predicates.
- Direct-product lift in $\mathbb{Z}_2 \times \mathbb{Z}_n$ for the odd/odd construction of
  Theorem 3.1 (`newBound`, `sections/section3.tex:5`): `sumsetLemma_prodLift`.

-/

public section

open scoped Pointwise

namespace Papers.arxiv_2401_02315



/-! ### 1. Modular Integer Intervals in `ZMod n` -/

section NatInterval

/-- The modular integer interval `[m, l]` in `ZMod n`, defined as the image of `Set.Icc m l`
under `Nat.cast : ℕ → ZMod n`. -/
@[nolint defsWithUnderscore]
def natInterval (n m l : ℕ) : Set (ZMod n) :=
  (Nat.cast : ℕ → ZMod n) '' Set.Icc m l

lemma natInterval_def (n m l : ℕ) :
    natInterval n m l = (Nat.cast : ℕ → ZMod n) '' Set.Icc m l := by
  rfl

@[simp, grind =]
lemma mem_natInterval_iff {n m l : ℕ} {x : ZMod n} :
    x ∈ natInterval n m l ↔ ∃ k, m ≤ k ∧ k ≤ l ∧ (k : ZMod n) = x := by
  simp [natInterval_def, and_assoc]

/-- Characterization of membership in `natInterval n m l` via canonical representatives `x.val`
when `l < n`. -/
theorem mem_natInterval_iff_val {n m l : ℕ} (hl : l < n) {x : ZMod n} :
    x ∈ natInterval n m l ↔ m ≤ x.val ∧ x.val ≤ l := by
  have : NeZero n := ⟨by omega⟩
  simp only [mem_natInterval_iff]
  constructor
  · rintro ⟨k, hmk, hkl, rfl⟩
    rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt hkl hl)]
    exact ⟨hmk, hkl⟩
  · rintro ⟨hm, hxl⟩
    exact ⟨x.val, hm, hxl, ZMod.natCast_zmod_val x⟩

@[simp]
theorem natInterval_nonempty_iff {n m l : ℕ} :
    (natInterval n m l).Nonempty ↔ m ≤ l := by
  simp [natInterval_def]

/-- A modular integer interval `natInterval n m l` is nonempty whenever `m ≤ l`. -/
theorem natInterval_nonempty {n m l : ℕ} (hml : m ≤ l) :
    (natInterval n m l).Nonempty :=
  natInterval_nonempty_iff.mpr hml

/-- Subset monotonicity of `natInterval`. -/
theorem natInterval_subset_natInterval {n a b c d : ℕ} (hca : c ≤ a) (hbd : b ≤ d) :
    natInterval n a b ⊆ natInterval n c d := by
  intro x hx
  rcases mem_natInterval_iff.mp hx with ⟨k, hka, hkb, rfl⟩
  exact mem_natInterval_iff.mpr ⟨k, le_trans hca hka, le_trans hkb hbd, rfl⟩

/-- Exact cardinality of `natInterval n m l` when `m ≤ l` and `l < n`. -/
theorem ncard_natInterval {n m l : ℕ} (hml : m ≤ l) (hl : l < n) :
    (natInterval n m l).ncard = l - m + 1 := by
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod n) (Set.Icc m l) := by
    intro a ha b hb hab
    have ha_lt : a < n := lt_of_le_of_lt ha.2 hl
    have hb_lt : b < n := lt_of_le_of_lt hb.2 hl
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at hval
  rw [natInterval_def, hinj.ncard_image, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- Pointwise sum of two modular intervals `natInterval n a₁ b₁` and `natInterval n a₂ b₂`. -/
theorem natInterval_add_natInterval_of_le {n a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) :
    natInterval n a₁ b₁ + natInterval n a₂ b₂ = natInterval n (a₁ + a₂) (b₁ + b₂) := by
  rw [natInterval_def, natInterval_def, natInterval_def, ← Set.image2_add,
    ← Set.image_image2_distrib Nat.cast_add, Set.image2_add, Set.Icc_add_Icc h₁ h₂]

/-- Pointwise doubling of a modular interval `natInterval n a b` when `a ≤ b`. -/
theorem natInterval_add_natInterval {n a b : ℕ} (hab : a ≤ b) :
    natInterval n a b + natInterval n a b = natInterval n (2 * a) (2 * b) := by
  simpa [two_mul] using natInterval_add_natInterval_of_le hab hab

/-- Exact cardinality of `I + I` for a modular interval `I = natInterval n a b` with `a ≤ b` and
`2 * b < n`. -/
theorem ncard_natInterval_add_self {n a b : ℕ} (hab : a ≤ b) (hb : 2 * b < n) :
    (natInterval n a b + natInterval n a b).ncard = 2 * (natInterval n a b).ncard - 1 := by
  rw [natInterval_add_natInterval hab, ncard_natInterval (by omega) hb,
    ncard_natInterval hab (by omega)]
  omega

/-- Interval ordering `SetLt` between modular intervals `[a, b]` and `[c, d]` with
`b < c` and `d < n`. -/
theorem setLt_natInterval {n a b c d : ℕ} [NeZero n] (hbc : b < c) (hd : d < n) :
    SetLt (natInterval n a b) (natInterval n c d) := by
  rw [setLt_iff]
  intro x hx y hy
  have hy_bound : c ≤ y.val ∧ y.val ≤ d := (mem_natInterval_iff_val hd).mp hy
  have hx_bound : a ≤ x.val ∧ x.val ≤ b :=
    (mem_natInterval_iff_val (by omega)).mp hx
  omega

/-- Disjointness of modular intervals `[a, b]` and `[c, d]` with `b < c` and `d < n`. -/
theorem disjoint_natInterval {n a b c d : ℕ} (hbc : b < c) (hd : d < n) :
    Disjoint (natInterval n a b) (natInterval n c d) := by
  have : NeZero n := ⟨by omega⟩
  exact (setLt_natInterval hbc hd).disjoint

end NatInterval

/-! ### 2. Residue Bounds, Sum-Freeness, and Disjointness (Lemma 3.2 `sumsetLemma`) -/

section SumsetHelpers

private lemma val_mem_neg_natInterval {n a b : ℕ} (ha : 0 < a) (hb : b < n) {x : ZMod n}
    (hx : x ∈ -natInterval n a b) : n - b ≤ x.val ∧ x.val ≤ n - a := by
  have : NeZero n := ⟨by omega⟩
  have hneg : a ≤ (-x).val ∧ (-x).val ≤ b := (mem_natInterval_iff_val hb).mp hx
  have hne : -x ≠ 0 := ZMod.val_pos.mp (by omega)
  have hval : x.val = n - (-x).val := by
    have hneg_val := ZMod.neg_val (-x)
    rwa [neg_neg, ite_eq_right hne] at hneg_val
  omega

private lemma val_mem_natInterval_add_self {n b₁ b₂ : ℕ} (hb : 2 * b₂ < n) {x : ZMod n}
    (hx : x ∈ natInterval n b₁ b₂ + natInterval n b₁ b₂) :
    2 * b₁ ≤ x.val ∧ x.val ≤ 2 * b₂ := by
  rcases Set.mem_add.mp hx with ⟨y, hy, z, hz, rfl⟩
  have hyb := (mem_natInterval_iff_val (by omega)).mp hy
  have hzb := (mem_natInterval_iff_val (by omega)).mp hz
  rw [ZMod.val_add_of_lt (by omega)]
  omega

private lemma val_mem_neg_natInterval_add_self {n b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 2 * b₂ < n)
    {x : ZMod n} (hx : x ∈ -(natInterval n b₁ b₂ + natInterval n b₁ b₂)) :
    n - 2 * b₂ ≤ x.val ∧ x.val ≤ n - 2 * b₁ := by
  have : NeZero n := ⟨by omega⟩
  have hneg : 2 * b₁ ≤ (-x).val ∧ (-x).val ≤ 2 * b₂ := val_mem_natInterval_add_self hb₂ hx
  have hne : -x ≠ 0 := ZMod.val_pos.mp (by omega)
  have hval : x.val = n - (-x).val := by
    have hneg_val := ZMod.neg_val (-x)
    rwa [neg_neg, ite_eq_right hne] at hneg_val
  omega

private lemma val_mem_symm_natInterval {n m l : ℕ} (hm : 0 < m) (hl : l < n) {x : ZMod n}
    (hx : x ∈ natInterval n m l ∪ -natInterval n m l) :
    (m ≤ x.val ∧ x.val ≤ l) ∨ (n - l ≤ x.val ∧ x.val ≤ n - m) := by
  rcases hx with hx | hx
  · exact Or.inl ((mem_natInterval_iff_val hl).mp hx)
  · exact Or.inr (val_mem_neg_natInterval hm hl hx)

private lemma val_mem_sumsetB {n L M b₁ b₂ : ℕ} (hL : 0 < L) (hM : 4 * M < n)
    (hLb₁ : L ≤ b₁) (hb₂M : b₂ ≤ M) {x : ZMod n}
    (hx : x ∈ natInterval n L M ∪ -natInterval n L M ∪
      (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
      -(natInterval n b₁ b₂ + natInterval n b₁ b₂)) :
    (L ≤ x.val ∧ x.val ≤ M) ∨ (n - M ≤ x.val ∧ x.val ≤ n - L) ∨
      (2 * b₁ ≤ x.val ∧ x.val ≤ 2 * b₂) ∨ (n - 2 * b₂ ≤ x.val ∧ x.val ≤ n - 2 * b₁) := by
  rcases hx with ((hx | hx) | hx) | hx
  · exact Or.inl ((mem_natInterval_iff_val (by omega)).mp hx)
  · exact Or.inr (Or.inl (val_mem_neg_natInterval hL (by omega) hx))
  · exact Or.inr (Or.inr (Or.inl (val_mem_natInterval_add_self (by omega) hx)))
  · exact Or.inr (Or.inr (Or.inr (val_mem_neg_natInterval_add_self (by omega) (by omega) hx)))

private lemma le_of_mem_sumsetB {n L M b₁ b₂ : ℕ} (hM : M < n) (hLb₁ : L ≤ b₁) (hb₂M : b₂ ≤ M)
    {x : ZMod n}
    (hx : x ∈ natInterval n L M ∪ -natInterval n L M ∪
      (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
      -(natInterval n b₁ b₂ + natInterval n b₁ b₂)) :
    L ≤ M := by
  rcases hx with ((h | h) | h) | h
  · have := (mem_natInterval_iff_val hM).mp h; omega
  · have := (mem_natInterval_iff_val hM).mp h; omega
  · rcases Set.mem_add.mp h with ⟨y, hy, _⟩
    have := (mem_natInterval_iff_val (by omega)).mp hy; omega
  · have hne : (natInterval n b₁ b₂ + natInterval n b₁ b₂).Nonempty := ⟨-x, h⟩
    rcases Set.mem_add.mp hne.some_mem with ⟨y, hy, _⟩
    have := (mem_natInterval_iff_val (by omega)).mp hy; omega

private lemma ncard_neg_eq {α : Type*} [InvolutiveNeg α] (S : Set α) : (-S).ncard = S.ncard := by
  rw [← Set.image_neg_eq_neg, Set.ncard_image_of_injective S neg_injective]

private lemma half_neg_self {n k : ℕ} (hn : n = 2 * k) : -(k : ZMod n) = (k : ZMod n) := by
  symm
  rw [eq_neg_iff_add_eq_zero]
  norm_cast
  rw [← two_mul, ← hn, ZMod.natCast_self]

private lemma half_val {n k : ℕ} (hk : 0 < k) (hn : n = 2 * k) :
    ((k : ZMod n)).val = k :=
  ZMod.val_natCast_of_lt (by omega)

end SumsetHelpers

section SumsetProperties

/-- The symmetrized modular interval `A₀ ∪ (-A₀)` is negation-closed. -/
theorem neg_natInterval_union_neg (n m l : ℕ) :
    -(natInterval n m l ∪ -natInterval n m l) = natInterval n m l ∪ -natInterval n m l := by
  rw [Set.union_neg, neg_neg, Set.union_comm]

/-- The connecting set `B = B₀ ∪ (-B₀) ∪ (B₁ + B₁) ∪ (-(B₁ + B₁))` is negation-closed. -/
theorem neg_sumsetB_eq_self (n L M b₁ b₂ : ℕ) :
    -(natInterval n L M ∪ -natInterval n L M ∪ (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
        -(natInterval n b₁ b₂ + natInterval n b₁ b₂)) =
      natInterval n L M ∪ -natInterval n L M ∪ (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
        -(natInterval n b₁ b₂ + natInterval n b₁ b₂) := by
  simp only [Set.union_neg, neg_neg]
  ac_rfl

/-- `0` is not contained in `natInterval n m l ∪ -natInterval n m l` when `0 < m` and `l < n`. -/
theorem zero_notMem_natInterval_union_neg {n m l : ℕ} (hm : 0 < m) (hl : l < n) :
    (0 : ZMod n) ∉ natInterval n m l ∪ -natInterval n m l := by
  intro h0
  rcases val_mem_symm_natInterval hm hl h0 with h | h <;>
    · rw [ZMod.val_zero] at h
      omega

/-- `0` is not contained in `B = B₀ ∪ (-B₀) ∪ (B₁ + B₁) ∪ (-(B₁ + B₁))` when `0 < L`,
`4 * M < n`, `L ≤ b₁`, and `b₂ ≤ M`. -/
theorem zero_notMem_sumsetB {n L M b₁ b₂ : ℕ} (hL : 0 < L) (hM : 4 * M < n)
    (hLb₁ : L ≤ b₁) (hb₂M : b₂ ≤ M) :
    (0 : ZMod n) ∉ natInterval n L M ∪ -natInterval n L M ∪
      (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
      -(natInterval n b₁ b₂ + natInterval n b₁ b₂) := by
  intro h0
  rcases val_mem_sumsetB hL hM hLb₁ hb₂M h0 with h | h | h | h <;>
    · rw [ZMod.val_zero] at h
      omega

/-- `natInterval n m l` is disjoint from `-natInterval n m l` when `0 < m` and `2 * l < n`. -/
theorem disjoint_natInterval_neg_natInterval {n m l : ℕ} (hm : 0 < m) (hl : 2 * l < n) :
    Disjoint (natInterval n m l) (-natInterval n m l) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h₁ := (mem_natInterval_iff_val (by omega)).mp hx₁
  have h₂ := val_mem_neg_natInterval hm (by omega) hx₂
  omega

/-- Exact cardinality of `natInterval n m l ∪ -natInterval n m l` when `0 < m` and `2 * l < n`. -/
theorem ncard_natInterval_union_neg {n m l : ℕ} (hm : 0 < m) (hl : 2 * l < n) :
    (natInterval n m l ∪ -natInterval n m l).ncard = 2 * (natInterval n m l).ncard := by
  have hfin : (natInterval n m l).Finite := (Set.finite_Icc m l).image _
  rw [Set.ncard_union_eq (disjoint_natInterval_neg_natInterval hm hl) hfin hfin.neg,
    ncard_neg_eq, two_mul]

/-- `B₁ + B₁` and `-(B₁ + B₁)` are disjoint when `0 < b₁` and `4 * b₂ < n`. -/
theorem disjoint_natInterval_add_self_neg {n b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 4 * b₂ < n) :
    Disjoint (natInterval n b₁ b₂ + natInterval n b₁ b₂)
      (-(natInterval n b₁ b₂ + natInterval n b₁ b₂)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h₁ := val_mem_natInterval_add_self (by omega) hx₁
  have h₂ := val_mem_neg_natInterval_add_self hb₁ (by omega) hx₂
  omega

/-- `B₀` and `B₁ + B₁` are disjoint when `2 * M < n`, `M < 2 * b₁`, and `b₂ ≤ M`. -/
theorem disjoint_natInterval_add_self {n L M b₁ b₂ : ℕ} (hM : 2 * M < n)
    (hMb₁ : M < 2 * b₁) (hb₂M : b₂ ≤ M) :
    Disjoint (natInterval n L M) (natInterval n b₁ b₂ + natInterval n b₁ b₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have h₁ := (mem_natInterval_iff_val (by omega)).mp hx₁
  have h₂ := val_mem_natInterval_add_self (by omega) hx₂
  omega

/-- `B₀ ∪ (-B₀)` and `(B₁ + B₁) ∪ (-(B₁ + B₁))` are disjoint when `0 < L`, `4 * M < n`,
`M < 2 * b₁`, and `b₂ ≤ M`. -/
theorem disjoint_natInterval_union_neg_add_self {n L M b₁ b₂ : ℕ} (hL : 0 < L)
    (hM : 4 * M < n) (hMb₁ : M < 2 * b₁) (hb₂M : b₂ ≤ M) :
    Disjoint (natInterval n L M ∪ -natInterval n L M)
      ((natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
        -(natInterval n b₁ b₂ + natInterval n b₁ b₂)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hb₁ : 0 < b₁ := by omega
  rcases val_mem_symm_natInterval hL (by omega) hx₁ with h₁ | h₁ <;>
    rcases hx₂ with hx₂ | hx₂
  · have h₂ := val_mem_natInterval_add_self (by omega) hx₂; omega
  · have h₂ := val_mem_neg_natInterval_add_self hb₁ (by omega) hx₂; omega
  · have h₂ := val_mem_natInterval_add_self (by omega) hx₂; omega
  · have h₂ := val_mem_neg_natInterval_add_self hb₁ (by omega) hx₂; omega

/-- The positive-half components `B₀ ∪ (B₁ + B₁)` and negative-half components
`(-B₀) ∪ (-(B₁ + B₁))` of `B` are disjoint when `0 < L`, `4 * M < n`, `L ≤ b₁`, and `b₂ ≤ M`. -/
theorem disjoint_sumsetB_pos_neg_parts {n L M b₁ b₂ : ℕ} (hL : 0 < L) (hM : 4 * M < n)
    (hLb₁ : L ≤ b₁) (hb₂M : b₂ ≤ M) :
    Disjoint (natInterval n L M ∪ (natInterval n b₁ b₂ + natInterval n b₁ b₂))
      (-natInterval n L M ∪ -(natInterval n b₁ b₂ + natInterval n b₁ b₂)) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hb₁ : 0 < b₁ := by omega
  rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂
  · have h₁ := (mem_natInterval_iff_val (by omega)).mp hx₁
    have h₂ := val_mem_neg_natInterval hL (by omega) hx₂
    omega
  · have h₁ := (mem_natInterval_iff_val (by omega)).mp hx₁
    have h₂ := val_mem_neg_natInterval_add_self hb₁ (by omega) hx₂
    omega
  · have h₁ := val_mem_natInterval_add_self (by omega) hx₁
    have h₂ := val_mem_neg_natInterval hL (by omega) hx₂
    omega
  · have h₁ := val_mem_natInterval_add_self (by omega) hx₁
    have h₂ := val_mem_neg_natInterval_add_self hb₁ (by omega) hx₂
    omega

/-- Exact cardinality of `B = B₀ ∪ (-B₀) ∪ (B₁ + B₁) ∪ (-(B₁ + B₁))` when `0 < L`, `4 * M < n`,
`M < 2 * b₁`, and `b₂ ≤ M`. -/
theorem ncard_sumsetB {n L M b₁ b₂ : ℕ} (hL : 0 < L) (hM : 4 * M < n) (hMb₁ : M < 2 * b₁)
    (hb₂M : b₂ ≤ M) :
    (natInterval n L M ∪ -natInterval n L M ∪ (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
        -(natInterval n b₁ b₂ + natInterval n b₁ b₂)).ncard =
      2 * (natInterval n L M).ncard +
        2 * (natInterval n b₁ b₂ + natInterval n b₁ b₂).ncard := by
  have hfinB₀ : (natInterval n L M).Finite := (Set.finite_Icc L M).image _
  have hfinB₁ : (natInterval n b₁ b₂).Finite := (Set.finite_Icc b₁ b₂).image _
  have hfin2B₁ : (natInterval n b₁ b₂ + natInterval n b₁ b₂).Finite := hfinB₁.add hfinB₁
  have hdisj_all := disjoint_natInterval_union_neg_add_self hL hM hMb₁ hb₂M
  have hdisj_B₀ : Disjoint (natInterval n L M) (-natInterval n L M) :=
    disjoint_natInterval_neg_natInterval hL (by omega)
  have hdisj_2B₁ : Disjoint (natInterval n b₁ b₂ + natInterval n b₁ b₂)
      (-(natInterval n b₁ b₂ + natInterval n b₁ b₂)) :=
    disjoint_natInterval_add_self_neg (by omega) (by omega)
  rw [Set.union_assoc (natInterval n L M ∪ -natInterval n L M),
    Set.ncard_union_eq hdisj_all (hfinB₀.union hfinB₀.neg) (hfin2B₁.union hfin2B₁.neg),
    Set.ncard_union_eq hdisj_B₀ hfinB₀ hfinB₀.neg,
    Set.ncard_union_eq hdisj_2B₁ hfin2B₁ hfin2B₁.neg,
    ncard_neg_eq, ncard_neg_eq, two_mul, two_mul]

/-- The symmetrized interval `A = natInterval n m l ∪ -natInterval n m l` is sum-free when
`l < 2 * m` and `3 * l < n`. -/
theorem isSumFree_natInterval_union_neg {n m l : ℕ} (hm : l < 2 * m) (hl : 3 * l < n) :
    (natInterval n m l ∪ -natInterval n m l).IsSumFree := by
  have hm0 : 0 < m := by omega
  have hln : l < n := by omega
  have h_pos_pos : ∀ {x y : ZMod n}, x ∈ natInterval n m l → y ∈ natInterval n m l →
      x + y ∉ natInterval n m l ∪ -natInterval n m l := by
    intro x y hx hy hxy
    have hxb := (mem_natInterval_iff_val hln).mp hx
    have hyb := (mem_natInterval_iff_val hln).mp hy
    have hsum : (x + y).val = x.val + y.val := ZMod.val_add_of_lt (by omega)
    rcases val_mem_symm_natInterval hm0 hln hxy with h | h <;> omega
  have h_pos_neg : ∀ {x y : ZMod n}, x ∈ natInterval n m l → y ∈ -natInterval n m l →
      x + y ∉ natInterval n m l ∪ -natInterval n m l := by
    intro x y hx hy hxy
    have : NeZero n := ⟨by omega⟩
    have hxb := (mem_natInterval_iff_val hln).mp hx
    have hyb := (mem_natInterval_iff_val hln).mp hy
    by_cases hle : (-y).val ≤ x.val
    · have hval : (x + y).val = x.val - (-y).val := by
        rw [← sub_neg_eq_add x y, ZMod.val_sub hle]
      rcases val_mem_symm_natInterval hm0 hln hxy with h | h <;> omega
    · have hlt : x.val ≤ (-y).val := by omega
      have hneg_mem : -(x + y) ∈ natInterval n m l ∪ -natInterval n m l := by
        rwa [← Set.mem_neg, neg_natInterval_union_neg]
      have hval : (-(x + y)).val = (-y).val - x.val := by
        rw [neg_add, add_comm, ← sub_neg_eq_add (-y) (-x), neg_neg, ZMod.val_sub hlt]
      rcases val_mem_symm_natInterval hm0 hln hneg_mem with h | h <;> omega
  rw [Set.isSumFree_iff]
  intro x hx y hy hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact h_pos_pos hx hy hxy
  · exact h_pos_neg hx hy hxy
  · rw [add_comm] at hxy
    exact h_pos_neg hy hx hxy
  · have hneg_xy : (-x) + (-y) ∈ natInterval n m l ∪ -natInterval n m l := by
      rw [← neg_add, ← Set.mem_neg, neg_natInterval_union_neg]
      exact hxy
    exact h_pos_pos hx hy hneg_xy

/-- `A = natInterval n m l ∪ -natInterval n m l` is disjoint from
`B = B₀ ∪ (-B₀) ∪ (B₁ + B₁) ∪ (-(B₁ + B₁))`. -/
theorem disjoint_natInterval_union_neg_sumsetB {n m l L M b₁ b₂ : ℕ}
    (hn1 : n < 8 * m) (hlL : l < L) (hM : 4 * M < n) (hLb₁ : L ≤ b₁) (hb₂M : b₂ ≤ M) :
    Disjoint (natInterval n m l ∪ -natInterval n m l)
      (natInterval n L M ∪ -natInterval n L M ∪ (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
        -(natInterval n b₁ b₂ + natInterval n b₁ b₂)) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  have hm0 : 0 < m := by omega
  have hL0 : 0 < L := by omega
  have hLM : L ≤ M := le_of_mem_sumsetB (by omega) hLb₁ hb₂M hxB
  rcases val_mem_symm_natInterval hm0 (by omega) hxA with hA | hA <;>
    rcases val_mem_sumsetB hL0 hM hLb₁ hb₂M hxB with hB | hB | hB | hB <;> omega

/-- **Sumset disjointness lemma**: under the interval bounds of `arXiv:2401.02315`,
`(A + B) ∩ A = ∅` where `A = A₀ ∪ (-A₀)` and `B = B₀ ∪ (-B₀) ∪ (B₁ + B₁) ∪ (-(B₁ + B₁))`. -/
theorem sumsetLemma_disjoint {n m l L M b₁ b₂ : ℕ}
    (hn1 : n < 8 * m) (hlL : l < L) (hM : 4 * M < n) (hLb₁ : L ≤ b₁) (hb₂M : b₂ ≤ M) :
    let A₀ := natInterval n m l
    let B₀ := natInterval n L M
    let B₁ := natInterval n b₁ b₂
    let A := A₀ ∪ (-A₀)
    let B := B₀ ∪ (-B₀) ∪ (B₁ + B₁) ∪ (-(B₁ + B₁))
    Disjoint (A + B) A := by
  intro A₀ B₀ B₁ A B
  have hm0 : 0 < m := by omega
  have : NeZero n := ⟨by omega⟩
  have h_core : ∀ {a b : ZMod n}, a ∈ A₀ → b ∈ B → a + b ∉ A := by
    intro a b ha hb hab
    have hLM : L ≤ M := le_of_mem_sumsetB (by omega) hLb₁ hb₂M hb
    have hln : l < n := by omega
    have ha_b := (mem_natInterval_iff_val hln).mp ha
    rcases hb with ((hb | hb) | hb) | hb
    · have hb_b := (mem_natInterval_iff_val (by omega)).mp hb
      have hsum : (a + b).val = a.val + b.val := ZMod.val_add_of_lt (by omega)
      rcases val_mem_symm_natInterval hm0 hln hab with hA | hA <;> omega
    · have hb_b := (mem_natInterval_iff_val (by omega)).mp hb
      have hle : a.val ≤ (-b).val := by omega
      have hneg_mem : -(a + b) ∈ A := by rwa [← Set.mem_neg, neg_natInterval_union_neg]
      have hval : (-(a + b)).val = (-b).val - a.val := by
        rw [neg_add, add_comm, ← sub_neg_eq_add (-b) (-a), neg_neg, ZMod.val_sub hle]
      rcases val_mem_symm_natInterval hm0 hln hneg_mem with hA | hA <;> omega
    · have hb_b := val_mem_natInterval_add_self (by omega) hb
      have hsum : (a + b).val = a.val + b.val := ZMod.val_add_of_lt (by omega)
      rcases val_mem_symm_natInterval hm0 hln hab with hA | hA <;> omega
    · have hb_b := val_mem_natInterval_add_self (by omega) hb
      have hle : a.val ≤ (-b).val := by omega
      have hneg_mem : -(a + b) ∈ A := by rwa [← Set.mem_neg, neg_natInterval_union_neg]
      have hval : (-(a + b)).val = (-b).val - a.val := by
        rw [neg_add, add_comm, ← sub_neg_eq_add (-b) (-a), neg_neg, ZMod.val_sub hle]
      rcases val_mem_symm_natInterval hm0 hln hneg_mem with hA | hA <;> omega
  rw [Set.disjoint_left]
  rintro x hxAB hxA
  rcases Set.mem_add.mp hxAB with ⟨a, ha, b, hb, rfl⟩
  rcases ha with ha | ha
  · exact h_core ha hb hxA
  · have hnegB : -B = B := neg_sumsetB_eq_self n L M b₁ b₂
    have hnegA : -A = A := neg_natInterval_union_neg n m l
    have hnb : -b ∈ B := by
      rw [← hnegB]
      exact Set.neg_mem_neg.mpr hb
    have hnab : (-a) + (-b) ∈ A := by
      rw [← neg_add, ← hnegA]
      exact Set.neg_mem_neg.mpr hxA
    exact h_core ha hnb hnab

end SumsetProperties

/-! ### 3. Even-Modulus Extensions (`n = 2 * k`) -/

section EvenModulus

/-- For `n = 2 * k` and `4 * l < n`, `(A + {k}) ∩ A = ∅`. -/
theorem sumsetLemma_add_half_disjoint {n k m l : ℕ} (hn : n = 2 * k) (h4l : 4 * l < n) :
    Disjoint ((natInterval n m l ∪ -natInterval n m l) + {(k : ZMod n)})
      (natInterval n m l ∪ -natInterval n m l) := by
  have hk0 : 0 < k := by omega
  have h_core : ∀ {a : ZMod n}, a ∈ natInterval n m l →
      a + (k : ZMod n) ∉ natInterval n m l ∪ -natInterval n m l := by
    intro a ha hak
    have ha_b := (mem_natInterval_iff_val (by omega)).mp ha
    have hsum : (a + (k : ZMod n)).val = a.val + k := by
      rw [ZMod.val_add_of_lt (by rw [half_val hk0 hn]; omega), half_val hk0 hn]
    rcases hak with hak | hak
    · have := (mem_natInterval_iff_val (by omega)).mp hak
      omega
    · have hne : -(a + (k : ZMod n)) ≠ 0 := by
        intro heq
        have hv := congrArg ZMod.val (neg_eq_zero.mp heq)
        rw [hsum, ZMod.val_zero] at hv
        omega
      have : NeZero n := ⟨by omega⟩
      have hneg_b := (mem_natInterval_iff_val (by omega)).mp hak
      have hval : (a + (k : ZMod n)).val = n - (-(a + (k : ZMod n))).val := by
        have hv := ZMod.neg_val (-(a + (k : ZMod n)))
        rwa [neg_neg, ite_eq_right hne] at hv
      omega
  rw [Set.disjoint_left]
  intro x hx hxA
  rcases Set.mem_add.mp hx with ⟨a, ha, y, hy, rfl⟩
  rw [Set.mem_singleton_iff] at hy
  subst hy
  rcases ha with ha | ha
  · exact h_core ha hxA
  · have hmem : -a + (k : ZMod n) ∈ natInterval n m l ∪ -natInterval n m l := by
      rw [← half_neg_self hn, ← neg_add, ← Set.mem_neg, neg_natInterval_union_neg]
      exact hxA
    exact h_core ha hmem

/-- For `n = 2 * k` and `4 * l < n`, the involution `(k : ZMod n)` does not lie in
`natInterval n m l ∪ -natInterval n m l`. -/
theorem half_notMem_natInterval_union_neg {n k m l : ℕ} (hn : n = 2 * k) (h4l : 4 * l < n) :
    (k : ZMod n) ∉ natInterval n m l ∪ -natInterval n m l := by
  have hk0 : 0 < k := by omega
  have hnot : (k : ZMod n) ∉ natInterval n m l := by
    intro hkA
    have hk_b := (mem_natInterval_iff_val (by omega)).mp hkA
    rw [half_val hk0 hn] at hk_b
    omega
  intro hkA
  rcases hkA with hkA | hkA
  · exact hnot hkA
  · exact hnot (by rw [← half_neg_self hn]; exact hkA)

/-- For `n = 2 * k`, `4 * M < n`, and `b₂ ≤ M`, the involution `(k : ZMod n)` does not lie in
`B = B₀ ∪ (-B₀) ∪ (B₁ + B₁) ∪ (-(B₁ + B₁))`. -/
theorem half_notMem_sumsetB {n k L M b₁ b₂ : ℕ} (hn : n = 2 * k) (hM : 4 * M < n)
    (hb₂M : b₂ ≤ M) :
    (k : ZMod n) ∉ natInterval n L M ∪ -natInterval n L M ∪
      (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
      -(natInterval n b₁ b₂ + natInterval n b₁ b₂) := by
  have hk0 : 0 < k := by omega
  have hnotB₀ : (k : ZMod n) ∉ natInterval n L M := by
    intro hkB
    have h := (mem_natInterval_iff_val (by omega)).mp hkB
    rw [half_val hk0 hn] at h
    omega
  have hnot2B₁ : (k : ZMod n) ∉ natInterval n b₁ b₂ + natInterval n b₁ b₂ := by
    intro hkB
    have h := val_mem_natInterval_add_self (by omega) hkB
    rw [half_val hk0 hn] at h
    omega
  intro hkB
  rcases hkB with ((hkB | hkB) | hkB) | hkB
  · exact hnotB₀ hkB
  · exact hnotB₀ (by rw [← half_neg_self hn]; exact hkB)
  · exact hnot2B₁ hkB
  · exact hnot2B₁ (by rw [← half_neg_self hn]; exact hkB)

/-- For `n = 2 * k`, `n < 8 * m`, and `4 * l < n`, `A ∪ {(k : ZMod n)}` is sum-free. -/
theorem isSumFree_natInterval_union_neg_union_half {n k m l : ℕ}
    (hn : n = 2 * k) (hn1 : n < 8 * m) (h4l : 4 * l < n) :
    (natInterval n m l ∪ -natInterval n m l ∪ {(k : ZMod n)}).IsSumFree := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have : NeZero n := ⟨by omega⟩
  let A := natInterval n m l ∪ -natInterval n m l
  have hA_sf : A.IsSumFree := isSumFree_natInterval_union_neg (by omega) (by omega)
  have h0A : (0 : ZMod n) ∉ A := zero_notMem_natInterval_union_neg hm0 (by omega)
  have hdisj_Ak : Disjoint (A + {(k : ZMod n)}) A := sumsetLemma_add_half_disjoint hn h4l
  have hk_ne_zero : (k : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [half_val hk0 hn, ZMod.val_zero] at hv
    omega
  have hkk : (k : ZMod n) + (k : ZMod n) = 0 := by
    norm_cast
    rw [← two_mul, ← hn, ZMod.natCast_self]
  have hAA_ne_k : ∀ {x y : ZMod n}, x ∈ A → y ∈ A → x + y ≠ (k : ZMod n) := by
    have h_pos_pos : ∀ {x y : ZMod n}, x ∈ natInterval n m l → y ∈ natInterval n m l →
        x + y ≠ (k : ZMod n) := by
      intro x y hx hy hxy
      have hxb := (mem_natInterval_iff_val (by omega)).mp hx
      have hyb := (mem_natInterval_iff_val (by omega)).mp hy
      have hv := congrArg ZMod.val hxy
      rw [ZMod.val_add_of_lt (by omega), half_val hk0 hn] at hv
      omega
    have h_pos_neg : ∀ {x y : ZMod n}, x ∈ natInterval n m l → y ∈ -natInterval n m l →
        x + y ≠ (k : ZMod n) := by
      intro x y hx hy hxy
      have hxb := (mem_natInterval_iff_val (by omega)).mp hx
      have hyb := (mem_natInterval_iff_val (by omega)).mp hy
      by_cases hle : (-y).val ≤ x.val
      · have hv := congrArg ZMod.val hxy
        rw [← sub_neg_eq_add x y, ZMod.val_sub hle, half_val hk0 hn] at hv
        omega
      · have hlt : x.val ≤ (-y).val := by omega
        have hneg : -(x + y) = (k : ZMod n) := by rw [hxy, half_neg_self hn]
        have hv := congrArg ZMod.val hneg
        rw [neg_add, add_comm, ← sub_neg_eq_add (-y) (-x), neg_neg, ZMod.val_sub hlt,
          half_val hk0 hn] at hv
        omega
    intro x y hx hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact h_pos_pos hx hy hxy
    · exact h_pos_neg hx hy hxy
    · rw [add_comm] at hxy
      exact h_pos_neg hy hx hxy
    · have hneg : (-x) + (-y) = (k : ZMod n) := by rw [← neg_add, hxy, half_neg_self hn]
      exact h_pos_pos hx hy hneg
  rw [Set.isSumFree_iff]
  intro x hx y hy hxy
  rcases hx with hxA | hxk <;> rcases hy with hyA | hyk
  · rcases hxy with hxyA | hxyk
    · exact hA_sf hxA hyA hxyA
    · exact hAA_ne_k hxA hyA (Set.mem_singleton_iff.mp hxyk)
  · rw [Set.mem_singleton_iff] at hyk
    subst hyk
    rcases hxy with hxyA | hxyk
    · exact Set.disjoint_left.mp hdisj_Ak (Set.add_mem_add hxA rfl) hxyA
    · rw [Set.mem_singleton_iff] at hxyk
      have hx0 : x = 0 := add_right_cancel (hxyk.trans (zero_add (k : ZMod n)).symm)
      exact h0A (hx0 ▸ hxA)
  · rw [Set.mem_singleton_iff] at hxk
    subst hxk
    rw [add_comm] at hxy
    rcases hxy with hxyA | hxyk
    · exact Set.disjoint_left.mp hdisj_Ak (Set.add_mem_add hyA rfl) hxyA
    · rw [Set.mem_singleton_iff] at hxyk
      have hy0 : y = 0 := add_right_cancel (hxyk.trans (zero_add (k : ZMod n)).symm)
      exact h0A (hy0 ▸ hyA)
  · rw [Set.mem_singleton_iff] at hxk hyk
    subst hxk hyk
    rw [hkk] at hxy
    rcases hxy with h0_mem | h0k
    · exact h0A h0_mem
    · exact hk_ne_zero (Set.mem_singleton_iff.mp h0k).symm

/-- For `n = 2 * k` and `3 * n ≤ 16 * b₁`, `({k} + B) ∩ A = ∅`. -/
theorem sumsetLemma_half_add_disjoint {n k m l L M b₁ b₂ : ℕ}
    (hn : n = 2 * k) (hn1 : n < 8 * m) (hlL : l < L) (hM : 4 * M < n)
    (hLb₁ : L ≤ b₁) (hb₁ : 3 * n ≤ 16 * b₁) (hb₂M : b₂ ≤ M) :
    let A := natInterval n m l ∪ -natInterval n m l
    let B := natInterval n L M ∪ -natInterval n L M ∪
      (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
      -(natInterval n b₁ b₂ + natInterval n b₁ b₂)
    Disjoint ({(k : ZMod n)} + B) A := by
  intro A B
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have h_core : ∀ {b : ZMod n},
      b ∈ natInterval n L M ∪ (natInterval n b₁ b₂ + natInterval n b₁ b₂) →
      (k : ZMod n) + b ∉ A := by
    intro b hb hkb
    have hLM : L ≤ M := by
      rcases hb with h | h
      · have := (mem_natInterval_iff_val (by omega)).mp h; omega
      · rcases Set.mem_add.mp h with ⟨y, hy, _⟩
        have := (mem_natInterval_iff_val (by omega)).mp hy; omega
    have hln : l < n := by omega
    rcases hb with hb | hb
    · have hb_b := (mem_natInterval_iff_val (by omega)).mp hb
      have hsum : ((k : ZMod n) + b).val = k + b.val := by
        rw [ZMod.val_add_of_lt (by rw [half_val hk0 hn]; omega), half_val hk0 hn]
      rcases val_mem_symm_natInterval hm0 hln hkb with hA | hA <;> omega
    · have hb_b := val_mem_natInterval_add_self (by omega) hb
      have hsum : ((k : ZMod n) + b).val = k + b.val := by
        rw [ZMod.val_add_of_lt (by rw [half_val hk0 hn]; omega), half_val hk0 hn]
      rcases val_mem_symm_natInterval hm0 hln hkb with hA | hA <;> omega
  rw [Set.disjoint_left]
  intro x hxkB hxA
  rcases Set.mem_add.mp hxkB with ⟨y, hy, b, hb, rfl⟩
  rw [Set.mem_singleton_iff] at hy
  subst hy
  rcases hb with ((hb | hb) | hb) | hb
  · exact h_core (Or.inl hb) hxA
  · have hmem : (k : ZMod n) + (-b) ∈ A := by
      rw [← half_neg_self hn, ← neg_add, ← Set.mem_neg, neg_natInterval_union_neg]
      exact hxA
    exact h_core (Or.inl hb) hmem
  · exact h_core (Or.inr hb) hxA
  · have hmem : (k : ZMod n) + (-b) ∈ A := by
      rw [← half_neg_self hn, ← neg_add, ← Set.mem_neg, neg_natInterval_union_neg]
      exact hxA
    exact h_core (Or.inr hb) hmem

/-- Case (ii), `r` odd and `b` even: `Disjoint ((A ∪ {(k : ZMod n)}) + B) (A ∪ {(k : ZMod n)})`. -/
theorem sumsetLemma_union_half_left_disjoint {n k m l L M b₁ b₂ : ℕ}
    (hn : n = 2 * k) (hn1 : n < 8 * m) (hlL : l < L) (hM : 4 * M < n)
    (hLb₁ : L ≤ b₁) (hb₁ : 3 * n ≤ 16 * b₁) (hb₂M : b₂ ≤ M) :
    let A := natInterval n m l ∪ -natInterval n m l
    let B := natInterval n L M ∪ -natInterval n L M ∪
      (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
      -(natInterval n b₁ b₂ + natInterval n b₁ b₂)
    Disjoint ((A ∪ {(k : ZMod n)}) + B) (A ∪ {(k : ZMod n)}) := by
  intro A B
  have hL0 : 0 < L := by omega
  have hAB : Disjoint (A + B) A := sumsetLemma_disjoint hn1 hlL hM hLb₁ hb₂M
  have hkBA : Disjoint ({(k : ZMod n)} + B) A :=
    sumsetLemma_half_add_disjoint hn hn1 hlL hM hLb₁ hb₁ hb₂M
  have h0B : (0 : ZMod n) ∉ B := zero_notMem_sumsetB hL0 hM hLb₁ hb₂M
  rw [Set.disjoint_left]
  rintro x hxAB hxA
  rcases Set.mem_add.mp hxAB with ⟨a, ha, b, hb, rfl⟩
  rcases ha with haA | hak
  · rcases hxA with habA | habk
    · exact Set.disjoint_left.mp hAB (Set.add_mem_add haA hb) habA
    · rw [Set.mem_singleton_iff] at habk
      have hkb : (k : ZMod n) + (-b) ∈ A := by
        rw [← habk]
        simpa [add_assoc] using haA
      have hnegB : -B = B := neg_sumsetB_eq_self n L M b₁ b₂
      have hnb : -b ∈ B := by
        rw [← hnegB]
        exact Set.neg_mem_neg.mpr hb
      exact Set.disjoint_left.mp hkBA (Set.add_mem_add rfl hnb) hkb
  · rw [Set.mem_singleton_iff] at hak
    subst hak
    rcases hxA with hkbA | hkbk
    · exact Set.disjoint_left.mp hkBA (Set.add_mem_add rfl hb) hkbA
    · rw [Set.mem_singleton_iff] at hkbk
      have hb0 : b = 0 := add_left_cancel (hkbk.trans (add_zero (k : ZMod n)).symm)
      exact h0B (hb0 ▸ hb)

/-- Case (ii), `r` even and `b` odd: `Disjoint (A + (B ∪ {(k : ZMod n)})) A`. -/
theorem sumsetLemma_union_half_right_disjoint {n k m l L M b₁ b₂ : ℕ}
    (hn : n = 2 * k) (hn1 : n < 8 * m) (hlL : l < L) (hLM : L ≤ M) (hM : 4 * M < n)
    (hLb₁ : L ≤ b₁) (hb₂M : b₂ ≤ M) :
    let A := natInterval n m l ∪ -natInterval n m l
    let B := natInterval n L M ∪ -natInterval n L M ∪
      (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
      -(natInterval n b₁ b₂ + natInterval n b₁ b₂)
    Disjoint (A + (B ∪ {(k : ZMod n)})) A := by
  intro A B
  have hAB : Disjoint (A + B) A := sumsetLemma_disjoint hn1 hlL hM hLb₁ hb₂M
  have hAk : Disjoint (A + {(k : ZMod n)}) A := sumsetLemma_add_half_disjoint hn (by omega)
  rw [Set.add_union, Set.disjoint_union_left]
  exact ⟨hAB, hAk⟩

/-- For `n = 2 * k`, `(natInterval n m l ∪ -natInterval n m l) ∪ {(k : ZMod n)}` is
negation-closed. -/
theorem neg_natInterval_union_neg_union_half {n k m l : ℕ} (hn : n = 2 * k) :
    -(natInterval n m l ∪ -natInterval n m l ∪ {(k : ZMod n)}) =
      natInterval n m l ∪ -natInterval n m l ∪ {(k : ZMod n)} := by
  rw [Set.union_neg, neg_natInterval_union_neg, Set.neg_singleton, half_neg_self hn]

/-- For `n = 2 * k`, `B ∪ {(k : ZMod n)}` is negation-closed. -/
theorem neg_sumsetB_union_half_eq_self {n k L M b₁ b₂ : ℕ} (hn : n = 2 * k) :
    -(natInterval n L M ∪ -natInterval n L M ∪ (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
        -(natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪ {(k : ZMod n)}) =
      natInterval n L M ∪ -natInterval n L M ∪ (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
        -(natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪ {(k : ZMod n)} := by
  rw [Set.union_neg, neg_sumsetB_eq_self, Set.neg_singleton, half_neg_self hn]

/-- Exact cardinality of `A ∪ {(k : ZMod n)}` when `n = 2 * k`, `0 < m`, and `4 * l < n`. -/
theorem ncard_natInterval_union_neg_union_half {n k m l : ℕ}
    (hn : n = 2 * k) (hm : 0 < m) (h4l : 4 * l < n) :
    (natInterval n m l ∪ -natInterval n m l ∪ {(k : ZMod n)}).ncard =
      2 * (natInterval n m l).ncard + 1 := by
  have hfinA₀ : (natInterval n m l).Finite := (Set.finite_Icc m l).image _
  have hdisj : Disjoint (natInterval n m l ∪ -natInterval n m l) {(k : ZMod n)} :=
    Set.disjoint_singleton_right.mpr (half_notMem_natInterval_union_neg hn h4l)
  rw [Set.ncard_union_eq hdisj (hfinA₀.union hfinA₀.neg) (Set.toFinite _),
    ncard_natInterval_union_neg hm (by omega), Set.ncard_singleton]

/-- Exact cardinality of `B ∪ {(k : ZMod n)}` when `n = 2 * k`, `0 < L`, `4 * M < n`,
`M < 2 * b₁`, and `b₂ ≤ M`. -/
theorem ncard_sumsetB_union_half {n k L M b₁ b₂ : ℕ} (hn : n = 2 * k) (hL : 0 < L)
    (hM : 4 * M < n) (hMb₁ : M < 2 * b₁) (hb₂M : b₂ ≤ M) :
    (natInterval n L M ∪ -natInterval n L M ∪ (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
        -(natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪ {(k : ZMod n)}).ncard =
      2 * (natInterval n L M).ncard +
        2 * (natInterval n b₁ b₂ + natInterval n b₁ b₂).ncard + 1 := by
  have hfinB₀ : (natInterval n L M).Finite := (Set.finite_Icc L M).image _
  have hfinB₁ : (natInterval n b₁ b₂).Finite := (Set.finite_Icc b₁ b₂).image _
  have hfin2B₁ : (natInterval n b₁ b₂ + natInterval n b₁ b₂).Finite := hfinB₁.add hfinB₁
  have hdisj : Disjoint (natInterval n L M ∪ -natInterval n L M ∪
      (natInterval n b₁ b₂ + natInterval n b₁ b₂) ∪
      -(natInterval n b₁ b₂ + natInterval n b₁ b₂)) {(k : ZMod n)} :=
    Set.disjoint_singleton_right.mpr (half_notMem_sumsetB hn hM hb₂M)
  rw [Set.ncard_union_eq hdisj
      (((hfinB₀.union hfinB₀.neg).union hfin2B₁).union hfin2B₁.neg) (Set.toFinite _),
    ncard_sumsetB hL hM hMb₁ hb₂M, Set.ncard_singleton]

end EvenModulus

/-! ### 4. Direct Product Lift in `ZMod 2 × ZMod n` -/

section ProductLift

private lemma zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma zmod_two_neg_one : -(1 : ZMod 2) = 1 := by decide

private lemma zmod_two_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

private lemma zmod_two_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma neg_image_prod_zero {n : ℕ} (S : Set (ZMod n)) :
    -(Prod.mk (0 : ZMod 2) '' S) = Prod.mk (0 : ZMod 2) '' (-S) := by
  rw [← Set.image_neg_eq_neg, Set.image_image, ← Set.image_neg_eq_neg, Set.image_image]
  congr 1
  funext x
  simp

/-- In `ZMod 2 × ZMod n`, `(0 × R₁) ∪ {(1, 0)}` is negation-closed whenever `R₁` is. -/
theorem neg_prodLiftR_eq_self {n : ℕ} {R₁ : Set (ZMod n)} (hneg : -R₁ = R₁) :
    -((Prod.mk (0 : ZMod 2) '' R₁) ∪ {(1, (0 : ZMod n))}) =
      (Prod.mk (0 : ZMod 2) '' R₁) ∪ {(1, (0 : ZMod n))} := by
  rw [Set.union_neg, neg_image_prod_zero, hneg, Set.neg_singleton,
    show -((1 : ZMod 2), (0 : ZMod n)) = (1, 0) from Prod.ext zmod_two_neg_one neg_zero]

/-- In `ZMod 2 × ZMod n` with `n = 2 * k`, `(0 × B₁') ∪ {(0, k)}` is negation-closed whenever `B₁'`
is. -/
theorem neg_prodLiftB_eq_self {n k : ℕ} (hn : n = 2 * k) {B₁' : Set (ZMod n)}
    (hneg : -B₁' = B₁') :
    -((Prod.mk (0 : ZMod 2) '' B₁') ∪ {(0, (k : ZMod n))}) =
      (Prod.mk (0 : ZMod 2) '' B₁') ∪ {(0, (k : ZMod n))} := by
  rw [Set.union_neg, neg_image_prod_zero, hneg, Set.neg_singleton,
    show -((0 : ZMod 2), (k : ZMod n)) = ((0 : ZMod 2), (k : ZMod n)) from
      Prod.ext (by simp) (by simp [half_neg_self hn])]

/-- `(0, 0) ∉ (0 × R₁) ∪ {(1, 0)}` whenever `0 ∉ R₁`. -/
theorem zero_notMem_prodLiftR {n : ℕ} {R₁ : Set (ZMod n)} (h0 : (0 : ZMod n) ∉ R₁) :
    ((0 : ZMod 2), (0 : ZMod n)) ∉ (Prod.mk (0 : ZMod 2) '' R₁) ∪ {(1, (0 : ZMod n))} := by
  rintro (⟨y, hy, hy0⟩ | h01)
  · exact h0 ((Prod.mk.inj hy0).2 ▸ hy)
  · exact zmod_two_zero_ne_one (Prod.mk.inj h01).1

/-- `(0, 0) ∉ (0 × B₁') ∪ {(0, k)}` when `[NeZero n]`, `n = 2 * k`, and `0 ∉ B₁'`. -/
theorem zero_notMem_prodLiftB {n k : ℕ} [NeZero n] (hn : n = 2 * k) {B₁' : Set (ZMod n)}
    (h0 : (0 : ZMod n) ∉ B₁') :
    ((0 : ZMod 2), (0 : ZMod n)) ∉ (Prod.mk (0 : ZMod 2) '' B₁') ∪ {(0, (k : ZMod n))} := by
  have hk0 : 0 < k := by
    have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  rintro (⟨y, hy, hy0⟩ | h0k)
  · exact h0 ((Prod.mk.inj hy0).2 ▸ hy)
  · have hk_eq : (k : ZMod n) = 0 := (Prod.mk.inj h0k).2.symm
    have hv := congrArg ZMod.val hk_eq
    rw [half_val hk0 hn, ZMod.val_zero] at hv
    omega

/-- `(0 × R₁) ∪ {(1, 0)}` and `(0 × B₁') ∪ {(0, k)}` are disjoint when `Disjoint R₁ B₁'` and
`(k : ZMod n) ∉ R₁`. -/
theorem disjoint_prodLift {n k : ℕ} {R₁ B₁' : Set (ZMod n)}
    (hdisj : Disjoint R₁ B₁') (hk : (k : ZMod n) ∉ R₁) :
    Disjoint ((Prod.mk (0 : ZMod 2) '' R₁) ∪ {(1, (0 : ZMod n))})
      ((Prod.mk (0 : ZMod 2) '' B₁') ∪ {(0, (k : ZMod n))}) := by
  rw [Set.disjoint_left]
  rintro _ (⟨y, hy, rfl⟩ | rfl) (⟨z, hz, hzB⟩ | h0k)
  · exact Set.disjoint_left.mp hdisj hy ((Prod.mk.inj hzB).2.symm ▸ hz)
  · exact hk ((Prod.mk.inj h0k).2 ▸ hy)
  · exact zmod_two_one_ne_zero (Prod.mk.inj hzB).1.symm
  · exact zmod_two_one_ne_zero (Prod.mk.inj h0k).1

/-- `(0 × R₁) ∪ {(1, 0)}` is sum-free in `ZMod 2 × ZMod n` whenever `R₁` is sum-free and
`0 ∉ R₁`. -/
theorem isSumFree_prodLiftR {n : ℕ} {R₁ : Set (ZMod n)}
    (hsf : R₁.IsSumFree) (h0 : (0 : ZMod n) ∉ R₁) :
    ((Prod.mk (0 : ZMod 2) '' R₁) ∪ {(1, (0 : ZMod n))}).IsSumFree := by
  rw [Set.isSumFree_iff]
  rintro _ (⟨x, hx, rfl⟩ | rfl) _ (⟨y, hy, rfl⟩ | rfl) (⟨z, hz, hpqz⟩ | hpq1)
  · rcases Prod.mk.inj hpqz with ⟨_, hxy⟩
    exact hsf hx hy (hxy.symm ▸ hz)
  · exact zmod_two_zero_ne_one (by simpa using (Prod.mk.inj hpq1).1)
  · exact zmod_two_one_ne_zero (by simpa using (Prod.mk.inj hpqz).1)
  · have hx0 : x = 0 := by simpa using (Prod.mk.inj hpq1).2
    exact h0 (hx0 ▸ hx)
  · exact zmod_two_one_ne_zero (by simpa using (Prod.mk.inj hpqz).1)
  · have hy0 : y = 0 := by simpa using (Prod.mk.inj hpq1).2
    exact h0 (hy0 ▸ hy)
  · have hz0 : z = 0 := by simpa using (Prod.mk.inj hpqz).2
    exact h0 (hz0 ▸ hz)
  · exact zmod_two_zero_ne_one (by simpa [zmod_two_one_add_one] using (Prod.mk.inj hpq1).1)

/-- In `ZMod 2 × ZMod n` with `[NeZero n]` and `n = 2 * k`,
`Disjoint (R + B') R` holds for `R = (0 × R₁) ∪ {(1, 0)}` and `B' = (0 × B₁') ∪ {(0, k)}`. -/
theorem disjoint_add_prodLift {n k : ℕ} [NeZero n] (hn : n = 2 * k) {R₁ B₁' : Set (ZMod n)}
    (hdisjAB : Disjoint (R₁ + B₁') R₁) (hdisjAk : Disjoint (R₁ + {(k : ZMod n)}) R₁)
    (h0B : (0 : ZMod n) ∉ B₁') :
    Disjoint (((Prod.mk (0 : ZMod 2) '' R₁) ∪ {(1, (0 : ZMod n))}) +
        ((Prod.mk (0 : ZMod 2) '' B₁') ∪ {(0, (k : ZMod n))}))
      ((Prod.mk (0 : ZMod 2) '' R₁) ∪ {(1, (0 : ZMod n))}) := by
  have hk0 : 0 < k := by
    have : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  have hk_ne_zero : (k : ZMod n) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [half_val hk0 hn, ZMod.val_zero] at hv
    omega
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨x, hx, rfl⟩ | rfl, _, ⟨y, hy, rfl⟩ | rfl, rfl⟩ (⟨z, hz, hz_eq⟩ | h10)
  · rcases Prod.mk.inj hz_eq with ⟨_, hxyz⟩
    exact Set.disjoint_left.mp hdisjAB (Set.add_mem_add hx hy) (hxyz.symm ▸ hz)
  · exact zmod_two_zero_ne_one (by simpa using (Prod.mk.inj h10).1)
  · rcases Prod.mk.inj hz_eq with ⟨_, hxk⟩
    exact Set.disjoint_left.mp hdisjAk (Set.add_mem_add hx rfl) (hxk.symm ▸ hz)
  · exact zmod_two_zero_ne_one (by simpa using (Prod.mk.inj h10).1)
  · exact zmod_two_one_ne_zero (by simpa using (Prod.mk.inj hz_eq).1)
  · have hy0 : y = 0 := by simpa using (Prod.mk.inj h10).2
    exact h0B (hy0 ▸ hy)
  · exact zmod_two_one_ne_zero (by simpa using (Prod.mk.inj hz_eq).1)
  · exact hk_ne_zero (by simpa using (Prod.mk.inj h10).2)

/-- Exact cardinality of `(0 × R₁) ∪ {(1, 0)}` in `ZMod 2 × ZMod n`. -/
theorem ncard_prodLiftR {n : ℕ} [NeZero n] (R₁ : Set (ZMod n)) :
    ((Prod.mk (0 : ZMod 2) '' R₁) ∪ {(1, (0 : ZMod n))}).ncard = R₁.ncard + 1 := by
  have hdisj : Disjoint (Prod.mk (0 : ZMod 2) '' R₁) {(1, (0 : ZMod n))} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨y, _, hy⟩
    exact zmod_two_zero_ne_one (Prod.mk.inj hy).1
  have hinj : Function.Injective (Prod.mk (0 : ZMod 2) : ZMod n → ZMod 2 × ZMod n) :=
    fun _ _ h ↦ (Prod.mk.inj h).2
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective R₁ hinj, Set.ncard_singleton]

/-- Exact cardinality of `(0 × B₁') ∪ {(0, k)}` in `ZMod 2 × ZMod n` when `(k : ZMod n) ∉ B₁'`. -/
theorem ncard_prodLiftB {n k : ℕ} [NeZero n] {B₁' : Set (ZMod n)} (hk : (k : ZMod n) ∉ B₁') :
    ((Prod.mk (0 : ZMod 2) '' B₁') ∪ {(0, (k : ZMod n))}).ncard = B₁'.ncard + 1 := by
  have hdisj : Disjoint (Prod.mk (0 : ZMod 2) '' B₁') {(0, (k : ZMod n))} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨y, hy, hyk⟩
    exact hk ((Prod.mk.inj hyk).2 ▸ hy)
  have hinj : Function.Injective (Prod.mk (0 : ZMod 2) : ZMod n → ZMod 2 × ZMod n) :=
    fun _ _ h ↦ (Prod.mk.inj h).2
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective B₁' hinj, Set.ncard_singleton]

/-- **Product lift of `sumsetLemma` in `ZMod 2 × ZMod n`** (for the odd/odd case): bundles
sumset disjointness, sum-freeness, symmetry, identity avoidance, and exact cardinalities for
`R = (0 × A) ∪ {(1, 0)}` and `B' = (0 × B) ∪ {(0, k)}` when `n = 2 * k`. -/
theorem sumsetLemma_prodLift {n k m l L M b₁ b₂ : ℕ} [NeZero n]
    (hn : n = 2 * k) (hn1 : n < 8 * m) (hml : m ≤ l) (hlL : l < L) (hLM : L ≤ M)
    (hM : 4 * M < n) (hLb₁ : L ≤ b₁) (hb₂M : b₂ ≤ M) :
    let A₀ := natInterval n m l
    let B₀ := natInterval n L M
    let B₁ := natInterval n b₁ b₂
    let A := A₀ ∪ (-A₀)
    let B := B₀ ∪ (-B₀) ∪ (B₁ + B₁) ∪ (-(B₁ + B₁))
    let R : Set (ZMod 2 × ZMod n) := (Prod.mk (0 : ZMod 2) '' A) ∪ {(1, 0)}
    let B' : Set (ZMod 2 × ZMod n) := (Prod.mk (0 : ZMod 2) '' B) ∪ {(0, (k : ZMod n))}
    Disjoint (R + B') R ∧ R.IsSumFree ∧ Disjoint R B' ∧ -R = R ∧ -B' = B' ∧
      ((0 : ZMod 2), (0 : ZMod n)) ∉ R ∧ ((0 : ZMod 2), (0 : ZMod n)) ∉ B' ∧
      R.ncard = 2 * A₀.ncard + 1 ∧ B'.ncard = 2 * B₀.ncard + 2 * (B₁ + B₁).ncard + 1 := by
  intro A₀ B₀ B₁ A B R B'
  have hm0 : 0 < m := by omega
  have hL0 : 0 < L := by omega
  have h4l : 4 * l < n := by omega
  have hMb₁ : M < 2 * b₁ := by omega
  have hAB : Disjoint (A + B) A := sumsetLemma_disjoint hn1 hlL hM hLb₁ hb₂M
  have hAk : Disjoint (A + {(k : ZMod n)}) A := sumsetLemma_add_half_disjoint hn h4l
  have hnegA : -A = A := neg_natInterval_union_neg n m l
  have hnegB : -B = B := neg_sumsetB_eq_self n L M b₁ b₂
  have h0A : (0 : ZMod n) ∉ A := zero_notMem_natInterval_union_neg hm0 (by omega)
  have h0B : (0 : ZMod n) ∉ B := zero_notMem_sumsetB hL0 hM hLb₁ hb₂M
  have hdisjAB : Disjoint A B := disjoint_natInterval_union_neg_sumsetB hn1 hlL hM hLb₁ hb₂M
  have hsfA : A.IsSumFree := isSumFree_natInterval_union_neg (by omega) (by omega)
  have hkA : (k : ZMod n) ∉ A := half_notMem_natInterval_union_neg hn h4l
  have hkB : (k : ZMod n) ∉ B := half_notMem_sumsetB hn hM hb₂M
  refine ⟨disjoint_add_prodLift hn hAB hAk h0B, isSumFree_prodLiftR hsfA h0A,
    disjoint_prodLift hdisjAB hkA, neg_prodLiftR_eq_self hnegA, neg_prodLiftB_eq_self hn hnegB,
    zero_notMem_prodLiftR h0A, zero_notMem_prodLiftB hn h0B, ?_, ?_⟩
  · rw [ncard_prodLiftR A, ncard_natInterval_union_neg hm0 (by omega)]
  · rw [ncard_prodLiftB hkB, ncard_sumsetB hL0 hM hMb₁ hb₂M]

end ProductLift


end Papers.arxiv_2401_02315
