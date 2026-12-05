module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debrup Chakraborty, Sebati Ghosh,
   Cuauhtemoc Mancillas-Lopez, Palash Sarkar, "Fast Low Level Disk Encryption Using FPGAs",
   arXiv:2408.14113, https://arxiv.org/abs/2408.14113. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2408_14113.Prelims
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Ring

/-!
# AEZ-Core Masking Arithmetic, Binary Decomposition, and Bijectivity (`arXiv:2408.14113`)

Formalizes the AEZ masking operation `i · X` (Section 2.2, Equation `eqn-mask`, lines 400–415),
both the double-and-add pre-computation recurrence and the on-the-fly binary-expansion XOR
decomposition `j · J = ⨁_{bit_k(j)=1} (2^k · J)` (Section 4, lines 628–644, including the
worked example `86 · J = 64 · J ⊕ 16 · J ⊕ 4 · J ⊕ 2 · J` at line 643), the three-layer AEZ-Core
encryption algorithm and its unified inverse-free decryption algorithm (lines 417–451 and 613),
and a non-degenerate `4096`-byte sector (`m = 256`, `𝔪 = 127`) instantiation over `GF(2¹²⁸)`.

## Main definitions

* `Papers.arxiv_2408_14113.aezMask`: recursive masking operation `i · X` from Equation `eqn-mask`.
* `Papers.arxiv_2408_14113.AEZState`: `2𝔪 + 2`-block message/ciphertext state
  `(M₁, M'₁, …, M_𝔪, M'_𝔪, M_x, M_y)`.
* `Papers.arxiv_2408_14113.aezTweakE`: tweaked block-cipher call
  `Ẽ_K^{i,j}(β) = E_K(β ⊕ (i+1)·I ⊕ j·J)`.
* `Papers.arxiv_2408_14113.aezCore`, `aezEncrypt`, `aezDecrypt`, `aezEquiv`: unified
  three-layer AEZ-Core construction (`j₁ = 1, j₂ = 2` for encryption; `j₁ = 2, j₂ = 1` for
  inverse-free decryption).

## Main results

* `Papers.arxiv_2408_14113.aezMask_two_mul`, `aezMask_two_mul_add_one`: unified double-and-add
  pre-computation recurrences (`main.tex` lines 630–637).
* `Papers.arxiv_2408_14113.aezMask_two_pow`, `aezMask_eq_sum_bits`, `aezMask_86`: exact
  on-the-fly binary-expansion XOR formula and worked example `86 · J` (`main.tex` lines 639–643).
* `Papers.arxiv_2408_14113.aezMask_injective_on_adjoinRoot`: distinctness of all masks
  `i · X` (`0 ≤ i < 2^n`) for `X ≠ 0` in `GF(2^n)`.
* `Papers.arxiv_2408_14113.aezCore_involution`, `aezDecrypt_aezEncrypt`,
  `aezEncrypt_aezDecrypt`: AEZ-Core is a length-preserving tweakable bijection using **only**
  forward evaluations of `E_K` (never `E_K⁻¹`), matching lines 161–163 and 613.
* `Papers.arxiv_2408_14113.aez_sector_gf128_nonvacuity`: unconditional non-degenerate witness
  for `𝔪 = 127` (`256` blocks = `4096` bytes) over `GF(2¹²⁸)`.
-/

public section

namespace Papers.arxiv_2408_14113

/-! ### AEZ masking operation `i · X` (Equation `eqn-mask`, lines 400–415) -/

/-- Recursive AEZ masking operation `i · X` (`main.tex` Equation `eqn-mask`, lines 402–415),
parameterized by the doubling generator `α` (`2 · X = α * X`):
* `0 · X = 0`,
* `1 · X = X`,
* `2 · X = α * X`,
* `(2j) · X = α * (j · X)` for `2j > 2`,
* `(2j + 1) · X = ((2j) · X) + X` for `2j + 1 > 2`. -/
def aezMask {R : Type*} [Semiring R] (α : R) : ℕ → R → R
  | 0, _ => 0
  | 1, X => X
  | 2, X => α * X
  | i + 3, X =>
    let n := i + 3
    if n % 2 = 0 then α * aezMask α (n / 2) X
    else aezMask α (n - 1) X + X
termination_by i => i

/-- `0 · X = 0` (`main.tex` line 407). -/
@[simp]
theorem aezMask_zero {R : Type*} [Semiring R] (α X : R) : aezMask α 0 X = 0 := by
  rw [aezMask]

/-- `1 · X = X` (`main.tex` line 408). -/
@[simp]
theorem aezMask_one {R : Type*} [Semiring R] (α X : R) : aezMask α 1 X = X := by
  rw [aezMask]

/-- `2 · X = α * X` (doubling, `main.tex` line 409). -/
@[simp]
theorem aezMask_two {R : Type*} [Semiring R] (α X : R) : aezMask α 2 X = α * X := by
  rw [aezMask]

/-- Unified doubling recurrence `(2 * j) · X = α * (j · X)` for all `j : ℕ`
(extending `main.tex` line 411 uniformly to `j = 0, 1`). -/
theorem aezMask_two_mul {R : Type*} [Semiring R] (α X : R) (j : ℕ) :
    aezMask α (2 * j) X = α * aezMask α j X := by
  match j with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    have hge : 2 * (k + 2) = (2 * k + 1) + 3 := by omega
    rw [hge, aezMask]
    have heven : ((2 * k + 1) + 3) % 2 = 0 := by omega
    have hdiv : ((2 * k + 1) + 3) / 2 = k + 2 := by omega
    simp [heven, hdiv]

/-- Unified double-and-add recurrence `(2 * j + 1) · X = α * (j · X) + X` for all `j : ℕ`
(validating the double-and-add pre-computation method in `main.tex` Section 4, lines 630–637). -/
theorem aezMask_two_mul_add_one {R : Type*} [Semiring R] (α X : R) (j : ℕ) :
    aezMask α (2 * j + 1) X = α * aezMask α j X + X := by
  match j with
  | 0 => simp
  | k + 1 =>
    have hge : 2 * (k + 1) + 1 = (2 * k) + 3 := by omega
    rw [hge, aezMask]
    have hodd : ¬ ((2 * k + 3) % 2 = 0) := by omega
    have hpred : (2 * k + 3) - 1 = 2 * (k + 1) := by omega
    simp only [hodd, ↓reduceIte, hpred, aezMask_two_mul]

/-- Power-of-two masks equal iterated doubling: `(2 ^ k) · X = α ^ k * X`. -/
theorem aezMask_two_pow {R : Type*} [Semiring R] (α X : R) (k : ℕ) :
    aezMask α (2 ^ k) X = α ^ k * X := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', aezMask_two_mul, ih, ← mul_assoc, ← pow_succ']

/-- `aezMask` is right-linear in `X`: `j · X = (j · 1) * X`. -/
theorem aezMask_eq_mul {R : Type*} [Semiring R] (α X : R) (j : ℕ) :
    aezMask α j X = aezMask α j 1 * X := by
  induction j using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]
      by_cases hk : k = 0
      · subst hk; simp
      · rw [aezMask_two_mul, aezMask_two_mul, ih k (by omega), mul_assoc]
    · rw [aezMask_two_mul_add_one, aezMask_two_mul_add_one, ih k (by omega)]
      simp only [add_mul, one_mul, mul_assoc]

/-- `aezMask` distributes over addition in `X`. -/
theorem aezMask_add {R : Type*} [Semiring R] (α X Y : R) (j : ℕ) :
    aezMask α j (X + Y) = aezMask α j X + aezMask α j Y := by
  rw [aezMask_eq_mul, aezMask_eq_mul α X, aezMask_eq_mul α Y, mul_add]

/-- **On-the-fly binary-expansion formula for AEZ masks** (`main.tex` Section 4, lines 639–643):
for any `B, j : ℕ` with `j < 2 ^ B`, `j · J` equals the XOR/sum of those power-of-two masks
`2^k · J` (`0 ≤ k < B`) whose bit `k` is set in the binary representation of `j`.
In particular, for `B = 7` (`j < 128`), every mask `j · J` is an XOR of a subset of
`{J, 2·J, 4·J, 8·J, 16·J, 32·J, 64·J}`. -/
theorem aezMask_eq_sum_bits {R : Type*} [CommSemiring R] (α X : R) {B j : ℕ}
    (hj : j < 2 ^ B) :
    aezMask α j X = ∑ k ∈ (Finset.range B).filter (j.testBit ·), aezMask α (2 ^ k) X := by
  induction B generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | succ B ih =>
    have hj_half : j / 2 < 2 ^ B := by
      rw [pow_succ'] at hj
      omega
    have hsplit_filter :
        (Finset.range (B + 1)).filter (j.testBit ·) =
          (if j.testBit 0 then {0} else ∅) ∪
            ((Finset.range B).filter ((j / 2).testBit ·)).image (· + 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      cases k with
      | zero =>
        by_cases h0 : j.testBit 0 = true
        · simp [h0]
        · simp [h0]
      | succ m =>
        have htb : j.testBit (m + 1) = (j / 2).testBit m := Nat.testBit_succ j m
        by_cases h0 : j.testBit 0 = true
        · simp [h0, htb]
        · simp [h0, htb]
    have hdisj :
        Disjoint (if j.testBit 0 then ({0} : Finset ℕ) else ∅)
          (((Finset.range B).filter ((j / 2).testBit ·)).image (· + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image] at hx2
      obtain ⟨m, _, rfl⟩ := hx2
      by_cases h0 : j.testBit 0 = true
      · simp [h0] at hx1
      · simp [h0] at hx1
    have hsum_img :
        ∑ k ∈ ((Finset.range B).filter ((j / 2).testBit ·)).image (· + 1),
            aezMask α (2 ^ k) X =
          α * aezMask α (j / 2) X := by
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h), ih hj_half, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ', aezMask_two_mul]
    rw [hsplit_filter, Finset.sum_union hdisj, hsum_img]
    have hdivmod := Nat.div_add_mod j 2
    by_cases h0 : j.testBit 0 = true
    · have hmod : j % 2 = 1 := by
        simpa [Nat.testBit_zero] using h0
      have hj_eq : j = 2 * (j / 2) + 1 := by omega
      conv_lhs => rw [hj_eq]
      rw [aezMask_two_mul_add_one]
      simp [h0, add_comm]
    · have hmod : j % 2 = 0 := by
        have hfalse : j.testBit 0 = false := Bool.eq_false_iff.mpr h0
        simp only [Nat.testBit_zero, decide_eq_false_iff_not] at hfalse
        omega
      have hj_eq : j = 2 * (j / 2) := by omega
      conv_lhs => rw [hj_eq]
      rw [aezMask_two_mul]
      simp [h0]

/-- **Worked example from `main.tex` Section 4 (line 643)**:
`86 · J = 64 · J ⊕ 16 · J ⊕ 4 · J ⊕ 2 · J`. -/
theorem aezMask_86 {R : Type*} [CommSemiring R] (α J : R) :
    aezMask α 86 J =
      aezMask α 64 J + aezMask α 16 J + aezMask α 4 J + aezMask α 2 J := by
  have h := aezMask_eq_sum_bits (B := 7) (j := 86) α J (by norm_num)
  have hfilter : (Finset.range 7).filter ((86 : ℕ).testBit ·) = {1, 2, 4, 6} := by decide
  rw [hfilter] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton] at h
  rw [h]
  norm_num
  ring

/-- In characteristic `2`, `aezMask` is additive in bitwise XOR of mask indices:
`(i ^^^ j) · X = (i · X) ⊕ (j · X)`. -/
theorem aezMask_xor {R : Type*} [CommRing R] (h2 : ∀ x : R, x + x = 0)
    (α X : R) (i j : ℕ) :
    aezMask α (i ^^^ j) X = aezMask α i X + aezMask α j X := by
  induction i using Nat.strong_induction_on generalizing j with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp
    · by_cases hj : j = 0
      · subst hj; simp
      · have hdiv_lt : a / 2 < a := Nat.div_lt_self (by omega) (by omega)
        have hxor_div : (a ^^^ j) / 2 = (a / 2) ^^^ (j / 2) := by
          rw [← Nat.shiftRight_eq_div_pow _ 1, ← Nat.shiftRight_eq_div_pow _ 1,
            ← Nat.shiftRight_eq_div_pow _ 1, Nat.shiftRight_xor_distrib]
        have hxor_mod : (a ^^^ j) % 2 = (a % 2) ^^^ (j % 2) := by
          have := Nat.testBit_xor a j 0
          simp only [Nat.testBit_zero] at this
          rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
            rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1 <;>
            rcases Nat.mod_two_eq_zero_or_one (a ^^^ j) with h0 | h1 <;>
            simp_all
        have hih := ih (a / 2) hdiv_lt (j / 2)
        have ha_eq : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
        have hj_eq : j = 2 * (j / 2) + j % 2 := (Nat.div_add_mod j 2).symm
        have hxj_eq : a ^^^ j = 2 * ((a ^^^ j) / 2) + (a ^^^ j) % 2 :=
          (Nat.div_add_mod (a ^^^ j) 2).symm
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
          rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
        · have hx0 : (a ^^^ j) % 2 = 0 := by rw [hxor_mod, ha0, hj0]; rfl
          conv_lhs => rw [hxj_eq, hx0, add_zero, hxor_div]
          conv_rhs => rw [ha_eq, ha0, add_zero, hj_eq, hj0, add_zero]
          rw [aezMask_two_mul, aezMask_two_mul, aezMask_two_mul, hih, mul_add]
        · have hx1 : (a ^^^ j) % 2 = 1 := by rw [hxor_mod, ha0, hj1]; rfl
          conv_lhs => rw [hxj_eq, hx1, hxor_div]
          conv_rhs => rw [ha_eq, ha0, add_zero, hj_eq, hj1]
          rw [aezMask_two_mul_add_one, aezMask_two_mul, aezMask_two_mul_add_one, hih, mul_add,
            add_assoc]
        · have hx1 : (a ^^^ j) % 2 = 1 := by rw [hxor_mod, ha1, hj0]; rfl
          conv_lhs => rw [hxj_eq, hx1, hxor_div]
          conv_rhs => rw [ha_eq, ha1, hj_eq, hj0, add_zero]
          rw [aezMask_two_mul_add_one, aezMask_two_mul_add_one, aezMask_two_mul, hih, mul_add]
          ring
        · have hx0 : (a ^^^ j) % 2 = 0 := by rw [hxor_mod, ha1, hj1]; rfl
          conv_lhs => rw [hxj_eq, hx0, add_zero, hxor_div]
          conv_rhs => rw [ha_eq, ha1, hj_eq, hj1]
          rw [aezMask_two_mul, aezMask_two_mul_add_one, aezMask_two_mul_add_one, hih, mul_add]
          have hXX := h2 X
          calc α * aezMask α (a / 2) X + α * aezMask α (j / 2) X
              = α * aezMask α (a / 2) X + α * aezMask α (j / 2) X + (X + X) := by
                rw [hXX, add_zero]
            _ = α * aezMask α (a / 2) X + X + (α * aezMask α (j / 2) X + X) := by ring

/-- In `AdjoinRoot ψ` for a monic polynomial `ψ : (ZMod 2)[X]` of degree `n`, the unit mask
`i · 1` (`0 ≤ i < 2^n`) equals `bitStringEquivAdjoinRoot hψ hdeg (binN n i)`. -/
theorem aezMask_one_eq_bitStringEquiv {n : ℕ} {ψ : Polynomial (ZMod 2)}
    (hψ : ψ.Monic) (hdeg : ψ.natDegree = n) {i : ℕ} (hi : i < 2 ^ n) :
    aezMask (AdjoinRoot.root ψ) i 1 = bitStringEquivAdjoinRoot hψ hdeg (binN n i) := by
  rw [aezMask_eq_sum_bits _ _ hi, bitStringEquivAdjoinRoot_apply, map_sum]
  have hsum :
      (∑ k ∈ (Finset.range n).filter (i.testBit ·),
          aezMask (AdjoinRoot.root ψ) (2 ^ k) (1 : AdjoinRoot ψ)) =
        ∑ k : Fin n, if i.testBit k.val then AdjoinRoot.root ψ ^ k.val else 0 := by
    rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [aezMask_two_pow]
  rw [hsum]
  refine Finset.sum_equiv (finCongr hdeg.symm) (fun _ => by simp) fun k _ => ?_
  simp only [finCongr_apply, Fin.val_cast, binN_apply]
  by_cases htb : i.testBit k.val = true
  · simp [htb, ← Polynomial.C_mul_X_pow_eq_monomial, map_pow, AdjoinRoot.mk_X]
  · simp [htb]

/-- **Distinctness of AEZ masks in `GF(2^n)`**: when `ψ : (ZMod 2)[X]` is monic and irreducible
of degree `n` and `X ≠ 0` in `AdjoinRoot ψ`, the map `i ↦ i · X` is injective on
`{0, …, 2^n - 1}` (in particular, all `127` masks `j · J` for `1 ≤ j ≤ 127` in `GF(2¹²⁸)` are
pairwise distinct whenever `J ≠ 0`). -/
theorem aezMask_injective_on_adjoinRoot {n : ℕ} {ψ : Polynomial (ZMod 2)}
    (hψ : ψ.Monic) (hdeg : ψ.natDegree = n) [Fact (Irreducible ψ)]
    {X : AdjoinRoot ψ} (hX : X ≠ 0) {i₁ i₂ : ℕ}
    (h₁ : i₁ < 2 ^ n) (h₂ : i₂ < 2 ^ n)
    (heq : aezMask (AdjoinRoot.root ψ) i₁ X = aezMask (AdjoinRoot.root ψ) i₂ X) :
    i₁ = i₂ := by
  rw [aezMask_eq_mul (AdjoinRoot.root ψ) X i₁, aezMask_eq_mul (AdjoinRoot.root ψ) X i₂] at heq
  have h1 : aezMask (AdjoinRoot.root ψ) i₁ 1 = aezMask (AdjoinRoot.root ψ) i₂ 1 :=
    mul_right_cancel₀ hX heq
  rw [aezMask_one_eq_bitStringEquiv hψ hdeg h₁, aezMask_one_eq_bitStringEquiv hψ hdeg h₂] at h1
  exact binN_injective_on h₁ h₂ ((bitStringEquivAdjoinRoot hψ hdeg).injective h1)

/-! ### AEZ-Core three-layer construction and inverse-free bijectivity (Section 2.2 & 4) -/

/-- The `2𝔪 + 2`-block message/ciphertext state of AEZ-Core (`main.tex` lines 421–426):
`𝔪` paired blocks `(left i, right i)` (`M_i, M'_i` or `C_i, C'_i`, `i = 1, …, 𝔪`) together with
the final two blocks `x` (`M_x` / `C_x`) and `y` (`M_y` / `C_y`). For a 4096-byte disk sector
(`m = 256` 128-bit blocks), `𝔪 = 127` (`main.tex` line 421). -/
@[ext]
structure AEZState (R : Type*) (m : ℕ) where
  /-- Left blocks `M₁, …, M_𝔪` (or ciphertext blocks `C₁, …, C_𝔪`). -/
  left : Fin m → R
  /-- Right blocks `M'₁, …, M'_𝔪` (or ciphertext blocks `C'₁, …, C'_𝔪`). -/
  right : Fin m → R
  /-- Distinguished block `M_x` (or `C_x`). -/
  x : R
  /-- Distinguished block `M_y` (or `C_y`). -/
  y : R

/-- Total number of `n`-bit blocks in an `AEZState R m` (`2 * m + 2`, `main.tex` line 421). -/
def AEZState.numBlocks {R : Type*} {m : ℕ} (_ : AEZState R m) : ℕ :=
  2 * m + 2

/-- Tweaked block-cipher call `Ẽ_K^{i,j}(β) = E_K(β ⊕ (i + 1) · I ⊕ j · J)` where `I = E_K(0)`
and `J = E_K(1)` (`main.tex` line 430). Valid for all `i ≥ -1` (`i ∈ {-1, 0, 1, 2}` in AEZ). -/
def aezTweakE {R : Type*} [Semiring R] (α : R) (E : R → R) (i : ℤ) (j : ℕ) (β : R) : R :=
  E (β + aezMask α (i + 1).toNat (E 0) + aezMask α j (E 1))

/-- For the four `i`-indices `{-1, 0, 1, 2}` used by AEZ-Core, the `I`-mask `(i + 1) · I` takes
only the four values `{0, I, 2·I, 3·I}` (`main.tex` Section 4, line 636). -/
theorem aezTweakE_i_masks {R : Type*} [Semiring R] (α : R) (E : R → R) :
    aezMask α ((-1 : ℤ) + 1).toNat (E 0) = 0 ∧
      aezMask α ((0 : ℤ) + 1).toNat (E 0) = E 0 ∧
      aezMask α ((1 : ℤ) + 1).toNat (E 0) = aezMask α 2 (E 0) ∧
      aezMask α ((2 : ℤ) + 1).toNat (E 0) = aezMask α 3 (E 0) := by
  simp

/-- Unified three-layer AEZ-Core map (`main.tex` Section 2.2, lines 432–447 and Section 4,
line 613), parameterized by the Layer-1 / Layer-3 tweak indices `(j₁, j₂)`:
* `(j₁, j₂) = (1, 2)` is AEZ-Core encryption (`aezEncrypt`),
* `(j₁, j₂) = (2, 1)` is AEZ-Core inverse-free decryption (`aezDecrypt`). -/
def aezCore {R : Type*} [CommRing R] (j₁ j₂ : ℕ) (α : R) (E : R → R) (Δ : R) {m : ℕ}
    (M : AEZState R m) : AEZState R m :=
  -- Layer 1: sequence of 2-round Feistel pairs + `(S_x, S_y)`.
  let W : Fin m → R := fun i => M.left i + aezTweakE α E 1 (i.val + 1) (M.right i)
  let X : Fin m → R := fun i => M.right i + aezTweakE α E 0 0 (W i)
  let Xsum : R := ∑ i : Fin m, X i
  let Sx : R := aezTweakE α E 0 j₁ M.y + M.x + Xsum + Δ
  let Sy : R := aezTweakE α E (-1) j₁ Sx + M.y
  -- Layer 2: mixing layer.
  let S : R := Sx + Sy
  let S' : Fin m → R := fun i => aezTweakE α E 2 (i.val + 1) S
  let Y : Fin m → R := fun i => S' i + W i
  let Z : Fin m → R := fun i => S' i + X i
  let Ysum : R := ∑ i : Fin m, Y i
  -- Layer 3: sequence of 2-round Feistel pairs + `(C_x, C_y)`.
  let C' : Fin m → R := fun i => Y i + aezTweakE α E 0 0 (Z i)
  let C : Fin m → R := fun i => Z i + aezTweakE α E 1 (i.val + 1) (C' i)
  let Cy : R := Sx + aezTweakE α E (-1) j₂ Sy
  let Cx : R := Sy + aezTweakE α E 0 j₂ Cy + Δ + Ysum
  ⟨C, C', Cx, Cy⟩

/-- **AEZ-Core encryption** (`main.tex` Section 2.2, lines 432–447): `aezCore 1 2`. -/
def aezEncrypt {R : Type*} [CommRing R] (α : R) (E : R → R) (Δ : R) {m : ℕ}
    (M : AEZState R m) : AEZState R m :=
  aezCore 1 2 α E Δ M

/-- **AEZ-Core inverse-free decryption** (`main.tex` lines 161–163, 448, and 613): `aezCore 2 1`,
running the identical three-layer forward-only architecture with tweak indices `1` and `2`
swapped (using **zero** evaluations of `E⁻¹`). -/
def aezDecrypt {R : Type*} [CommRing R] (α : R) (E : R → R) (Δ : R) {m : ℕ}
    (C : AEZState R m) : AEZState R m :=
  aezCore 2 1 α E Δ C

/-- Each Layer-1 pair `(M_i, M'_i) ↦ (W_i, X_i)` in AEZ-Core is a two-round Luby–Rackoff Feistel
network `feistelNetwork [Ẽ^{1,i}, Ẽ^{0,0}]` (matching `main.tex` lines 428–429). -/
theorem aezCore_layer1_pair_eq_feistel {R : Type*} [CommRing R] (α : R) (E : R → R) (i : ℕ)
    (Mi M'i : R) :
    let W := Mi + aezTweakE α E 1 i M'i
    let X := M'i + aezTweakE α E 0 0 W
    (W, X) = Cslib.Crypto.LubyRackoff.feistelNetwork
      [aezTweakE α E 1 i, aezTweakE α E 0 0] (Mi, M'i) := by
  simp [Cslib.Crypto.LubyRackoff.feistelNetwork_cons,
    Cslib.Crypto.LubyRackoff.feistelRoundEquiv_apply,
    Cslib.Crypto.LubyRackoff.feistelRound]

private theorem char2_cancel_add {R : Type*} [AddCommGroup R] (h2 : ∀ x : R, x + x = 0)
    (a b : R) : a + b + b = a := by
  rw [add_assoc, h2, add_zero]

private theorem char2_cancel_left {R : Type*} [AddCommGroup R] (h2 : ∀ x : R, x + x = 0)
    (a b : R) : a + (a + b) = b := by
  rw [← add_assoc, h2, zero_add]

/-- **AEZ-Core exact inverse-free involution theorem**: in any commutative ring `R` of
characteristic `2` (`∀ x, x + x = 0`), for **any** arbitrary block function `E : R → R` (not
required to be invertible), any `α, Δ : R`, and any `m : ℕ`, running `aezCore j₂ j₁` after
`aezCore j₁ j₂` recovers the exact input state `M`. -/
theorem aezCore_involution {R : Type*} [CommRing R] (h2 : ∀ x : R, x + x = 0)
    (j₁ j₂ : ℕ) (α : R) (E : R → R) (Δ : R) {m : ℕ} (M : AEZState R m) :
    aezCore j₂ j₁ α E Δ (aezCore j₁ j₂ α E Δ M) = M := by
  -- Name the forward Layer 1–3 intermediates.
  set W : Fin m → R := fun i => M.left i + aezTweakE α E 1 (i.val + 1) (M.right i)
  set X : Fin m → R := fun i => M.right i + aezTweakE α E 0 0 (W i)
  set Xsum : R := ∑ i : Fin m, X i
  set Sx : R := aezTweakE α E 0 j₁ M.y + M.x + Xsum + Δ
  set Sy : R := aezTweakE α E (-1) j₁ Sx + M.y
  set S : R := Sx + Sy
  set S' : Fin m → R := fun i => aezTweakE α E 2 (i.val + 1) S
  set Y : Fin m → R := fun i => S' i + W i
  set Z : Fin m → R := fun i => S' i + X i
  set Ysum : R := ∑ i : Fin m, Y i
  set C' : Fin m → R := fun i => Y i + aezTweakE α E 0 0 (Z i)
  set C : Fin m → R := fun i => Z i + aezTweakE α E 1 (i.val + 1) (C' i)
  set Cy : R := Sx + aezTweakE α E (-1) j₂ Sy
  set Cx : R := Sy + aezTweakE α E 0 j₂ Cy + Δ + Ysum
  -- Step 1: Reverse Layer 1 recovers `Z`, `Y`, `Ysum`, `Sy`, `Sx`.
  have hW_rev : ∀ i : Fin m, C i + aezTweakE α E 1 (i.val + 1) (C' i) = Z i := fun i =>
    char2_cancel_add h2 (Z i) _
  have hX_rev : ∀ i : Fin m, C' i + aezTweakE α E 0 0 (Z i) = Y i := fun i =>
    char2_cancel_add h2 (Y i) _
  have hSx_rev : aezTweakE α E 0 j₂ Cy + Cx + Ysum + Δ = Sy := by
    have hE := h2 (aezTweakE α E 0 j₂ Cy)
    have hD := h2 Δ
    have hY := h2 Ysum
    calc aezTweakE α E 0 j₂ Cy + (Sy + aezTweakE α E 0 j₂ Cy + Δ + Ysum) + Ysum + Δ
        = Sy + (aezTweakE α E 0 j₂ Cy + aezTweakE α E 0 j₂ Cy) + (Δ + Δ) + (Ysum + Ysum) := by
          ring
      _ = Sy := by rw [hE, hD, hY, add_zero, add_zero, add_zero]
  have hSy_rev : aezTweakE α E (-1) j₂ Sy + Cy = Sx := by
    calc aezTweakE α E (-1) j₂ Sy + (Sx + aezTweakE α E (-1) j₂ Sy)
        = Sx + (aezTweakE α E (-1) j₂ Sy + aezTweakE α E (-1) j₂ Sy) := by ring
      _ = Sx := by rw [h2, add_zero]
  -- Step 2: Reverse Layer 2 recovers `S`, `S'`, `X`, `W`, `Xsum`.
  have hS_rev : Sy + Sx = S := add_comm Sy Sx
  have hY_rev : ∀ i : Fin m, S' i + Z i = X i := fun i => char2_cancel_left h2 (S' i) (X i)
  have hZ_rev : ∀ i : Fin m, S' i + Y i = W i := fun i => char2_cancel_left h2 (S' i) (W i)
  -- Step 3: Reverse Layer 3 recovers `M.right`, `M.left`, `M.y`, `M.x`.
  have hM'_rev : ∀ i : Fin m, X i + aezTweakE α E 0 0 (W i) = M.right i := fun i =>
    char2_cancel_add h2 (M.right i) _
  have hM_rev : ∀ i : Fin m, W i + aezTweakE α E 1 (i.val + 1) (M.right i) = M.left i := fun i =>
    char2_cancel_add h2 (M.left i) _
  have hMy_rev : Sy + aezTweakE α E (-1) j₁ Sx = M.y := by
    calc aezTweakE α E (-1) j₁ Sx + M.y + aezTweakE α E (-1) j₁ Sx
        = M.y + (aezTweakE α E (-1) j₁ Sx + aezTweakE α E (-1) j₁ Sx) := by ring
      _ = M.y := by rw [h2, add_zero]
  have hMx_rev : Sx + aezTweakE α E 0 j₁ M.y + Δ + Xsum = M.x := by
    have hE := h2 (aezTweakE α E 0 j₁ M.y)
    have hX := h2 Xsum
    have hD := h2 Δ
    calc aezTweakE α E 0 j₁ M.y + M.x + Xsum + Δ + aezTweakE α E 0 j₁ M.y + Δ + Xsum
        = M.x + (aezTweakE α E 0 j₁ M.y + aezTweakE α E 0 j₁ M.y) + (Xsum + Xsum) + (Δ + Δ) := by
          ring
      _ = M.x := by rw [hE, hX, hD, add_zero, add_zero, add_zero]
  change aezCore j₂ j₁ α E Δ ⟨C, C', Cx, Cy⟩ = M
  rw [aezCore]
  dsimp only
  have hYsum_eq : (∑ i : Fin m, Y i) = Ysum := rfl
  have hXsum_eq : (∑ i : Fin m, X i) = Xsum := rfl
  have hS'_eq : ∀ i : Fin m, aezTweakE α E 2 (i.val + 1) S = S' i := fun _ => rfl
  ext i
  · simp only [hW_rev, hX_rev, hYsum_eq, hSx_rev, hSy_rev, hS_rev, hS'_eq, hY_rev, hZ_rev,
      hM'_rev, hM_rev]
  · simp only [hW_rev, hX_rev, hYsum_eq, hSx_rev, hSy_rev, hS_rev, hS'_eq, hY_rev, hZ_rev,
      hM'_rev]
  · simp only [hW_rev, hX_rev, hYsum_eq, hSx_rev, hSy_rev, hS_rev, hS'_eq, hY_rev, hXsum_eq,
      hMy_rev, hMx_rev]
  · simp only [hW_rev, hX_rev, hYsum_eq, hSx_rev, hSy_rev, hMy_rev]

/-- **AEZ-Core decryption inverts encryption** using only forward evaluations of `E`. -/
theorem aezDecrypt_aezEncrypt {R : Type*} [CommRing R] (h2 : ∀ x : R, x + x = 0)
    (α : R) (E : R → R) (Δ : R) {m : ℕ} (M : AEZState R m) :
    aezDecrypt α E Δ (aezEncrypt α E Δ M) = M :=
  aezCore_involution h2 1 2 α E Δ M

/-- **AEZ-Core encryption inverts decryption** using only forward evaluations of `E`. -/
theorem aezEncrypt_aezDecrypt {R : Type*} [CommRing R] (h2 : ∀ x : R, x + x = 0)
    (α : R) (E : R → R) (Δ : R) {m : ℕ} (C : AEZState R m) :
    aezEncrypt α E Δ (aezDecrypt α E Δ C) = C :=
  aezCore_involution h2 2 1 α E Δ C

/-- AEZ-Core packaged as a length-preserving permutation (`Equiv`) on `AEZState R m` for every
block function `E` and tweak mask `Δ` (including untweaked `Δ = 0`, `main.tex` line 450). -/
def aezEquiv {R : Type*} [CommRing R] (h2 : ∀ x : R, x + x = 0)
    (α : R) (E : R → R) (Δ : R) (m : ℕ) :
    AEZState R m ≃ AEZState R m where
  toFun := aezEncrypt α E Δ
  invFun := aezDecrypt α E Δ
  left_inv := aezDecrypt_aezEncrypt h2 α E Δ
  right_inv := aezEncrypt_aezDecrypt h2 α E Δ

/-- **Unconditional non-degenerate 4096-byte disk-sector witness for AEZ-Core over `GF(2¹²⁸)`**
(`main.tex` Section 2.2, lines 421 and 450): instantiates AEZ-Core with `𝔪 = 127`
(`2 * 127 + 2 = 256` 128-bit blocks = 4096 bytes) and `Δ = 0` on `AdjoinRoot fastFieldPoly128`,
showing exact decryption recovery, nontrivial encryption (`C ≠ M`), and pairwise distinctness of
all `127` masking values `j · J` (`1 ≤ j ≤ 127`). -/
theorem aez_sector_gf128_nonvacuity :
    ∃ (E : AdjoinRoot fastFieldPoly128 → AdjoinRoot fastFieldPoly128)
      (M : AEZState (AdjoinRoot fastFieldPoly128) 127),
      M.numBlocks = 256 ∧
        aezDecrypt (AdjoinRoot.root fastFieldPoly128) E 0
          (aezEncrypt (AdjoinRoot.root fastFieldPoly128) E 0 M) = M ∧
        aezEncrypt (AdjoinRoot.root fastFieldPoly128) E 0 M ≠ M ∧
        (∀ j₁ j₂ : ℕ, 1 ≤ j₁ → j₁ ≤ 127 → 1 ≤ j₂ → j₂ ≤ 127 →
          aezMask (AdjoinRoot.root fastFieldPoly128) j₁ (E 1) =
            aezMask (AdjoinRoot.root fastFieldPoly128) j₂ (E 1) → j₁ = j₂) := by
  have : Fact (Irreducible fastFieldPoly128) := ⟨irreducible_fastFieldPoly128⟩
  let α : AdjoinRoot fastFieldPoly128 := AdjoinRoot.root fastFieldPoly128
  let E : AdjoinRoot fastFieldPoly128 → AdjoinRoot fastFieldPoly128 := fun _ => 1
  let M : AEZState (AdjoinRoot fastFieldPoly128) 127 := ⟨fun _ => 0, fun _ => 0, 0, 0⟩
  have h2 := add_self_adjoinRoot_zmod_two fastFieldPoly128
  have h1_ne : (1 : AdjoinRoot fastFieldPoly128) ≠ 0 := one_ne_zero
  refine ⟨E, M, rfl, aezDecrypt_aezEncrypt h2 α E 0 M, ?_, ?_⟩
  · intro heq
    have hy := congrArg AEZState.y heq
    simp only [aezEncrypt, aezCore, aezTweakE, E, M, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin] at hy
    -- In `M = 0` with constant `E _ = 1`: `X i = 1`, `Xsum = 127 • 1 = 1` (127 is odd),
    -- `Sx = 1 + 0 + 1 + 0 = 0`, `Cy = Sx + 1 = 1 ≠ 0 = M.y`!
    have h127 : (127 : ℕ) • (1 : AdjoinRoot fastFieldPoly128) = 1 := by
      have hodd : (127 : ℕ) = 2 * 63 + 1 := by omega
      rw [hodd, add_nsmul, one_nsmul, mul_nsmul, two_nsmul, h2, smul_zero, zero_add]
    have hSx : (1 : AdjoinRoot fastFieldPoly128) + 0 +
        (127 : ℕ) • (0 + (1 : AdjoinRoot fastFieldPoly128)) + 0 = 0 := by
      rw [zero_add, h127, add_zero, add_zero, h2]
    rw [hSx, zero_add] at hy
    exact h1_ne hy
  · intro j₁ j₂ _ h1 _ h2' hmask
    exact aezMask_injective_on_adjoinRoot fastFieldPoly128_monic fastFieldPoly128_natDegree h1_ne
      (by omega) (by omega) hmask

end Papers.arxiv_2408_14113
