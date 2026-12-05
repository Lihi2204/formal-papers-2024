module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Hüseyin Temel, Boris Skoric,
   Idelfonso Tafur Monroy, "Implementation of Entropically Secure Encryption: Securing Personal
   Health Data", arXiv:2404.16857, https://arxiv.org/abs/2404.16857, DOI:
   https://doi.org/10.1049/ell2.70065. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Piecewise Binary Polynomial Multiplication (`simplemult`) and Modular Reduction

This module formalizes the key-expansion algorithms of *Implementation of Entropically Secure
Encryption: Securing Personal Health Data* (`arXiv:2404.16857`, `main.tex` Section 3):

* Bit-vector / binary-polynomial conversions `polyOfBits` and `bitsOfPoly` over `ZMod 2`.
* Block decomposition `polyBlock` of a seed polynomial `p(x) ∈ (ZMod 2)[X]` into blocks `pᵢ(x)` of
  bit-width `d = 1 + deg(q)` (`main.tex` §3.1.1, lines 378–380).
* The piecewise multiplication algorithm `simplemult` (`main.tex` §3.1.1, Equation (2),
  lines 382–384), together with its exact correctness `simplemult p q = p * q`, balanced-operand
  degree bounds `deg(pᵢ) ≤ deg(q)`, and disjoint-support parity/thread decompositions modeling
  the multithreaded `t_simplemult` variant (`main.tex` line 387).
* Modular reduction modulo a nonzero (in particular irreducible) binary polynomial `f ∈ (ZMod 2)[X]`
  (`main.tex` §3.2, lines 413–422) and exact agreement with multiplication in the quotient field
  `AdjoinRoot f ≅ 𝔽₂[x] / (f(x))`.

## Main definitions

* `Papers.arxiv_2404_16857.polyOfBits`, `bitsOfPoly`: conversions between `Fin n → ZMod 2` and
  binary polynomials `(ZMod 2)[X]`.
* `Papers.arxiv_2404_16857.polyBlock`, `blockCount`: block slicing of a seed polynomial to the
  bit-width `1 + deg(q)` of the key polynomial.
* `Papers.arxiv_2404_16857.simplemult`: piecewise polynomial multiplication (`main.tex` Eq. (2)).
* `Papers.arxiv_2404_16857.simplemultEven`, `simplemultOdd`: lock-free parity split of
  `simplemult` for parallel accumulation (`t_simplemult`).
* `Papers.arxiv_2404_16857.keyExpandPoly`, `keyExpandBits`: `simplemult` followed by reduction
  modulo `f`.
* `Papers.arxiv_2404_16857.bitsEquivAdjoinRoot`: canonical bijection
  `(Fin f.natDegree → ZMod 2) ≃ AdjoinRoot f`.

## Main results

* `Papers.arxiv_2404_16857.eq_sum_polyBlock_keyWidth`: block decomposition of `p`.
* `Papers.arxiv_2404_16857.simplemult_eq_mul`: `simplemult p q = p * q` (`main.tex` Eq. (2)).
* `Papers.arxiv_2404_16857.simplemultTerm_disjoint_of_parity`: same-parity partial products have
  disjoint coefficient supports.
* `Papers.arxiv_2404_16857.simplemultEven_add_simplemultOdd`: parallel parity accumulation equals
  `p * q`.
* `Papers.arxiv_2404_16857.mk_keyExpandPoly`, `bitsEquivAdjoinRoot_keyExpandBits`: `simplemult`
  followed by modular reduction computes exact finite-field multiplication in `AdjoinRoot f`.
-/

public section

namespace Papers.arxiv_2404_16857

open Polynomial

private lemma coeff_finset_sum_zmod2 {ι : Type*} (s : Finset ι)
    (g : ι → (ZMod 2)[X]) (k : ℕ) :
    (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
  simpa only [Polynomial.lcoeff_apply] using
    map_sum (Polynomial.lcoeff (ZMod 2) k) g s

/-! ### Binary polynomials over `ZMod 2` -/

/-- Every nonzero polynomial over `ZMod 2` is monic, since `1` is the unique nonzero element of
`ZMod 2`. -/
theorem monic_of_ne_zero_zmod2 {f : (ZMod 2)[X]} (hf : f ≠ 0) : f.Monic := by
  rw [Polynomial.Monic]
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  generalize f.leadingCoeff = c at hlc ⊢
  fin_cases c
  · exact absurd rfl hlc
  · rfl

/-- Embed an `n`-bit vector `v : Fin n → ZMod 2` as a binary polynomial `∑ i, v(i) * X^i` of
degree `< n`. -/
noncomputable def polyOfBits {n : ℕ} (v : Fin n → ZMod 2) : (ZMod 2)[X] :=
  ∑ i : Fin n, C (v i) * X ^ (i : ℕ)

/-- Extract the low `n` coefficients of a binary polynomial as an `n`-bit vector. -/
def bitsOfPoly (n : ℕ) (p : (ZMod 2)[X]) : Fin n → ZMod 2 :=
  fun i ↦ p.coeff i

/-- The `k`-th coefficient of `polyOfBits v` is `v k` for `k < n` and `0` otherwise. -/
theorem coeff_polyOfBits {n : ℕ} (v : Fin n → ZMod 2) (k : ℕ) :
    (polyOfBits v).coeff k = if hk : k < n then v ⟨k, hk⟩ else 0 := by
  classical
  rw [polyOfBits, coeff_finset_sum_zmod2]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · simp
    · intro i _ hi
      have hne : k ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : k ≠ (i : ℕ) := by omega
    simp [hne]

/-- Extracting `n` bits recovers `v` from `polyOfBits v`. -/
@[simp] theorem bitsOfPoly_polyOfBits {n : ℕ} (v : Fin n → ZMod 2) :
    bitsOfPoly n (polyOfBits v) = v := by
  ext i
  simp [bitsOfPoly, coeff_polyOfBits, i.isLt]

/-- A binary polynomial with no nonzero coefficients at index `≥ n` equals `polyOfBits` of its low
`n` bits. -/
theorem polyOfBits_bitsOfPoly {n : ℕ} {p : (ZMod 2)[X]} (hp : ∀ k, n ≤ k → p.coeff k = 0) :
    polyOfBits (bitsOfPoly n p) = p := by
  ext k
  rw [coeff_polyOfBits]
  split_ifs with hk
  · rfl
  · exact (hp k (Nat.le_of_not_lt hk)).symm

/-- `polyOfBits` preserves addition (bitwise XOR). -/
theorem polyOfBits_add {n : ℕ} (u v : Fin n → ZMod 2) :
    polyOfBits (u + v) = polyOfBits u + polyOfBits v := by
  ext k
  rw [Polynomial.coeff_add, coeff_polyOfBits, coeff_polyOfBits, coeff_polyOfBits]
  split_ifs <;> simp

/-- `bitsOfPoly` preserves addition (bitwise XOR). -/
theorem bitsOfPoly_add (n : ℕ) (p q : (ZMod 2)[X]) :
    bitsOfPoly n (p + q) = bitsOfPoly n p + bitsOfPoly n q := by
  ext i
  simp [bitsOfPoly]

/-- `polyOfBits` is injective. -/
theorem polyOfBits_injective (n : ℕ) : Function.Injective (polyOfBits (n := n)) :=
  Function.LeftInverse.injective bitsOfPoly_polyOfBits

/-- For `n > 0`, `polyOfBits v` has natural degree strictly less than `n`. -/
theorem natDegree_polyOfBits_lt {n : ℕ} (hn : 0 < n) (v : Fin n → ZMod 2) :
    (polyOfBits v).natDegree < n := by
  by_cases hv : polyOfBits v = 0
  · simp [hv, hn]
  · refine (Polynomial.natDegree_lt_iff_degree_lt hv).mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    have hnot : ¬ m < n := Nat.not_lt.mpr hm
    simp only [coeff_polyOfBits, hnot, ↓reduceDIte]

/-- The degree of `polyOfBits v` is strictly less than `f.degree` whenever `n ≤ f.natDegree` and
`f ≠ 0`. -/
theorem degree_polyOfBits_lt {n : ℕ} {f : (ZMod 2)[X]} (hf : f ≠ 0) (hn : n ≤ f.natDegree)
    (v : Fin n → ZMod 2) : (polyOfBits v).degree < f.degree := by
  rw [Polynomial.degree_eq_natDegree hf, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  have hnot : ¬ m < n := by omega
  simp only [coeff_polyOfBits, hnot, ↓reduceDIte]

/-! ### Block decomposition and `simplemult` (`main.tex` §3.1.1, Eq. (2)) -/

/-- The `i`-th degree-bounded block of width `d` extracted from a binary polynomial `p`:
its `j`-th coefficient (`j < d`) is `p.coeff (i * d + j)`, and `0` for `j ≥ d`
(`main.tex` §3.1.1, lines 379–380). -/
noncomputable def polyBlock (d : ℕ) (p : (ZMod 2)[X]) (i : ℕ) : (ZMod 2)[X] :=
  ∑ j ∈ Finset.range d, C (p.coeff (i * d + j)) * X ^ j

/-- The `j`-th coefficient of `polyBlock d p i` is `p.coeff (i * d + j)` if `j < d`, else `0`. -/
theorem coeff_polyBlock (d : ℕ) (p : (ZMod 2)[X]) (i j : ℕ) :
    (polyBlock d p i).coeff j = if j < d then p.coeff (i * d + j) else 0 := by
  classical
  rw [polyBlock, coeff_finset_sum_zmod2]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro h
      exact absurd (Finset.mem_range.mpr hj) h
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k < d := Finset.mem_range.mp hk
    have hne : j ≠ k := by omega
    simp [hne]

/-- For `0 < d`, every block `polyBlock d p i` has natural degree `< d`. -/
theorem natDegree_polyBlock_lt {d : ℕ} (hd : 0 < d) (p : (ZMod 2)[X]) (i : ℕ) :
    (polyBlock d p i).natDegree < d := by
  by_cases h0 : polyBlock d p i = 0
  · simp [h0, hd]
  · refine (Polynomial.natDegree_lt_iff_degree_lt h0).mpr ?_
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    have hnot : ¬ m < d := Nat.not_lt.mpr hm
    simp only [coeff_polyBlock, hnot, ↓reduceIte]

/-- Each block sliced to key width `1 + q.natDegree` has degree at most `q.natDegree`
(`main.tex` §3.1.1, line 380). -/
theorem natDegree_polyBlock_le (p q : (ZMod 2)[X]) (i : ℕ) :
    (polyBlock (1 + q.natDegree) p i).natDegree ≤ q.natDegree := by
  have hlt := natDegree_polyBlock_lt (by omega : 0 < 1 + q.natDegree) p i
  omega

/-- Exact block reconstruction identity: if `0 < d` and `p` vanishes above index `N * d - 1`, then
`p = ∑ i ∈ range N, polyBlock d p i * X ^ (i * d)` (`main.tex` §3.1.1, line 379). -/
theorem eq_sum_polyBlock {d N : ℕ} (hd : 0 < d) {p : (ZMod 2)[X]}
    (hp : ∀ k, N * d ≤ k → p.coeff k = 0) :
    p = ∑ i ∈ Finset.range N, polyBlock d p i * X ^ (i * d) := by
  ext k
  rw [coeff_finset_sum_zmod2]
  by_cases hk : k < N * d
  · have hq : k / d < N := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr : k % d < d := Nat.mod_lt k hd
    rw [Finset.sum_eq_single (k / d)]
    · rw [Polynomial.coeff_mul_X_pow']
      have hle : k / d * d ≤ k := Nat.div_mul_le_self k d
      simp only [hle, ↓reduceIte, coeff_polyBlock]
      have hsub : k - k / d * d = k % d := by
        have hdm := Nat.div_add_mod' k d
        omega
      simp only [hsub, hr, ↓reduceIte]
      congr 1
      have hdm := Nat.div_add_mod' k d
      omega
    · intro i _ hi
      rw [Polynomial.coeff_mul_X_pow']
      split_ifs with hle
      · rw [coeff_polyBlock]
        split_ifs with hlt
        · exfalso
          have hdiv : k / d = i := by
            have h1 : i * d ≤ k := hle
            have h2 : k < (i + 1) * d := by
              rw [add_mul, one_mul]
              omega
            have h3 : i ≤ k / d := (Nat.le_div_iff_mul_le hd).mpr h1
            have h4 : k / d < i + 1 := (Nat.div_lt_iff_lt_mul hd).mpr h2
            omega
          exact hi hdiv.symm
        · rfl
      · rfl
    · intro h
      exact absurd (Finset.mem_range.mpr hq) h
  · rw [hp k (Nat.le_of_not_lt hk)]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hiN : i < N := Finset.mem_range.mp hi
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs with hle
    · rw [coeff_polyBlock]
      have h1 : (i + 1) * d ≤ N * d := Nat.mul_le_mul_right d hiN
      rw [add_mul, one_mul] at h1
      have hnot : ¬ k - i * d < d := by omega
      simp only [hnot, ↓reduceIte]
    · rfl

/-- Number of key-width blocks needed to cover `p`: `⌈(1 + deg p) / (1 + deg q)⌉`, which equals
`(1 + deg p) / (1 + deg q)` whenever `(1 + deg q) ∣ (1 + deg p)` (`main.tex` §3.1.1, line 379). -/
def blockCount (p q : (ZMod 2)[X]) : ℕ :=
  (1 + p.natDegree + q.natDegree) / (1 + q.natDegree)

/-- When `(1 + deg q) ∣ (1 + deg p)`, `blockCount p q` equals the exact quotient
`(1 + deg p) / (1 + deg q)` written in `main.tex` §3.1.1 (line 379). -/
theorem blockCount_eq_div_of_dvd {p q : (ZMod 2)[X]}
    (hdvd : (1 + q.natDegree) ∣ (1 + p.natDegree)) :
    blockCount p q = (1 + p.natDegree) / (1 + q.natDegree) := by
  obtain ⟨k, hk⟩ := hdvd
  have hd : 0 < 1 + q.natDegree := by omega
  have h1 : 1 + p.natDegree + q.natDegree = q.natDegree + (1 + q.natDegree) * k := by omega
  have hlt : q.natDegree < 1 + q.natDegree := by omega
  rw [blockCount, h1, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hlt, zero_add, hk,
    Nat.mul_div_cancel_left k hd]

/-- `blockCount p q * (1 + deg q)` covers all nonzero coefficients of `p`. -/
theorem natDegree_lt_blockCount_mul (p q : (ZMod 2)[X]) :
    p.natDegree < blockCount p q * (1 + q.natDegree) := by
  have hd : 0 < 1 + q.natDegree := by omega
  have hmod : (1 + p.natDegree + q.natDegree) % (1 + q.natDegree) < 1 + q.natDegree :=
    Nat.mod_lt _ hd
  have hdm := Nat.div_add_mod (1 + p.natDegree + q.natDegree) (1 + q.natDegree)
  rw [blockCount]
  nlinarith

/-- Key-width block decomposition of `p` (`main.tex` §3.1.1, line 379):
`p(x) = ∑_{i=0}^{N-1} pᵢ(x) x^{i (1 + deg q)}`. -/
theorem eq_sum_polyBlock_keyWidth (p q : (ZMod 2)[X]) :
    p = ∑ i ∈ Finset.range (blockCount p q),
      polyBlock (1 + q.natDegree) p i * X ^ (i * (1 + q.natDegree)) := by
  refine eq_sum_polyBlock (by omega : 0 < 1 + q.natDegree) fun k hk ↦ ?_
  have hlt := natDegree_lt_blockCount_mul p q
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- The `i`-th shifted partial product `(pᵢ(x) * q(x)) * x^{i d}` in `simplemult`. -/
noncomputable def simplemultTerm (d : ℕ) (p q : (ZMod 2)[X]) (i : ℕ) : (ZMod 2)[X] :=
  (polyBlock d p i * q) * X ^ (i * d)

/-- Piecewise binary polynomial multiplication `simplemult` (`main.tex` §3.1.1, Equation (2),
lines 382–384): splits `p` into blocks of bit-width `1 + deg(q)`, multiplies each block by `q`,
and reassembles the shifted products. -/
noncomputable def simplemult (p q : (ZMod 2)[X]) : (ZMod 2)[X] :=
  let d := 1 + q.natDegree
  ∑ i ∈ Finset.range (blockCount p q), simplemultTerm d p q i

/-- **Correctness of `simplemult`** (`main.tex` §3.1.1, Equation (2), lines 382–384):
`simplemult p q = p * q` for all binary polynomials `p, q ∈ (ZMod 2)[X]`. -/
theorem simplemult_eq_mul (p q : (ZMod 2)[X]) : simplemult p q = p * q := by
  rw [simplemult]
  calc
    ∑ i ∈ Finset.range (blockCount p q),
        (polyBlock (1 + q.natDegree) p i * q) * X ^ (i * (1 + q.natDegree))
        = ∑ i ∈ Finset.range (blockCount p q),
            (polyBlock (1 + q.natDegree) p i * X ^ (i * (1 + q.natDegree))) * q := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = (∑ i ∈ Finset.range (blockCount p q),
          polyBlock (1 + q.natDegree) p i * X ^ (i * (1 + q.natDegree))) * q :=
          (Finset.sum_mul _ _ _).symm
    _ = p * q := by rw [← eq_sum_polyBlock_keyWidth p q]

/-- Each unshifted block product `pᵢ(x) * q(x)` has degree at most `2 * deg(q)`. -/
theorem natDegree_polyBlock_mul_le (p q : (ZMod 2)[X]) (i : ℕ) :
    (polyBlock (1 + q.natDegree) p i * q).natDegree ≤ 2 * q.natDegree := by
  have h1 := Polynomial.natDegree_mul_le (p := polyBlock (1 + q.natDegree) p i) (q := q)
  have h2 := natDegree_polyBlock_le p q i
  omega

/-- The `i`-th partial product vanishes below bit position `i * (1 + deg q)`. -/
theorem coeff_simplemultTerm_eq_zero_of_lt (p q : (ZMod 2)[X]) (i k : ℕ)
    (hk : k < i * (1 + q.natDegree)) :
    (simplemultTerm (1 + q.natDegree) p q i).coeff k = 0 := by
  have hnot : ¬ i * (1 + q.natDegree) ≤ k := Nat.not_le.mpr hk
  simp only [simplemultTerm, Polynomial.coeff_mul_X_pow', hnot, ↓reduceIte]

/-- The `i`-th partial product vanishes at and above bit position `(i + 2) * (1 + deg q)`. -/
theorem coeff_simplemultTerm_eq_zero_of_ge (p q : (ZMod 2)[X]) (i k : ℕ)
    (hk : (i + 2) * (1 + q.natDegree) ≤ k) :
    (simplemultTerm (1 + q.natDegree) p q i).coeff k = 0 := by
  rw [simplemultTerm, Polynomial.coeff_mul_X_pow']
  split_ifs with hle
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg := natDegree_polyBlock_mul_le p q i
    have hstep : 2 * (1 + q.natDegree) ≤ k - i * (1 + q.natDegree) := by
      have : (i + 2) * (1 + q.natDegree) = i * (1 + q.natDegree) + 2 * (1 + q.natDegree) := by
        ring
      omega
    omega
  · rfl

/-- Distinct same-parity partial products in `simplemult` have disjoint coefficient supports
(supporting lock-free parallel accumulation in `t_simplemult`, `main.tex` line 387). -/
theorem simplemultTerm_disjoint_of_parity (p q : (ZMod 2)[X]) {i j : ℕ}
    (hne : i ≠ j) (hpar : i % 2 = j % 2) (k : ℕ) :
    (simplemultTerm (1 + q.natDegree) p q i).coeff k = 0 ∨
      (simplemultTerm (1 + q.natDegree) p q j).coeff k = 0 := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hgap : i + 2 ≤ j := by omega
    by_cases hk : k < j * (1 + q.natDegree)
    · exact Or.inr (coeff_simplemultTerm_eq_zero_of_lt p q j k hk)
    · refine Or.inl (coeff_simplemultTerm_eq_zero_of_ge p q i k ?_)
      have hmul : (i + 2) * (1 + q.natDegree) ≤ j * (1 + q.natDegree) :=
        Nat.mul_le_mul_right _ hgap
      omega
  · have hgap : j + 2 ≤ i := by omega
    by_cases hk : k < i * (1 + q.natDegree)
    · exact Or.inl (coeff_simplemultTerm_eq_zero_of_lt p q i k hk)
    · refine Or.inr (coeff_simplemultTerm_eq_zero_of_ge p q j k ?_)
      have hmul : (j + 2) * (1 + q.natDegree) ≤ i * (1 + q.natDegree) :=
        Nat.mul_le_mul_right _ hgap
      omega

/-- Even-indexed partial-product sum for parallel `t_simplemult` (`main.tex` line 387). -/
noncomputable def simplemultEven (p q : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ i ∈ (Finset.range (blockCount p q)).filter (fun i ↦ i % 2 = 0),
    simplemultTerm (1 + q.natDegree) p q i

/-- Odd-indexed partial-product sum for parallel `t_simplemult` (`main.tex` line 387). -/
noncomputable def simplemultOdd (p q : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∑ i ∈ (Finset.range (blockCount p q)).filter (fun i ↦ i % 2 = 1),
    simplemultTerm (1 + q.natDegree) p q i

/-- Combining the lock-free even and odd partial sums recovers `p * q` (`t_simplemult`,
`main.tex` line 387). -/
theorem simplemultEven_add_simplemultOdd (p q : (ZMod 2)[X]) :
    simplemultEven p q + simplemultOdd p q = p * q := by
  have hodd :
      (Finset.range (blockCount p q)).filter (fun i ↦ i % 2 = 1) =
        (Finset.range (blockCount p q)).filter (fun i ↦ ¬ i % 2 = 0) := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
  rw [simplemultEven, simplemultOdd, hodd, Finset.sum_filter_add_sum_filter_not]
  exact simplemult_eq_mul p q

/-- Thread-striped parallel evaluation of `simplemult` across `T` threads (`T > 0`): partitioning
block indices by `i % T` computes the exact polynomial product `p * q` (`t_simplemult`,
`main.tex` line 387). -/
theorem simplemult_eq_sum_threads (p q : (ZMod 2)[X]) {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
      ∑ i ∈ (Finset.range (blockCount p q)).filter (fun i ↦ i % T = t),
        simplemultTerm (1 + q.natDegree) p q i) = p * q := by
  rw [← simplemult_eq_mul p q, simplemult]
  exact Finset.sum_fiberwise_of_maps_to
    (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt i hT)) _

/-! ### Modular reduction and Galois-field key expansion (`main.tex` §3.2) -/

/-- Key expansion at the polynomial level (`main.tex` §3.1.1 and §3.2): piecewise binary polynomial
multiplication `simplemult p q` followed by reduction modulo `f`. -/
noncomputable def keyExpandPoly (f p q : (ZMod 2)[X]) : (ZMod 2)[X] :=
  (simplemult p q) %ₘ f

/-- `keyExpandPoly f p q` computes `(p * q) %ₘ f`. -/
theorem keyExpandPoly_eq_modByMonic (f p q : (ZMod 2)[X]) :
    keyExpandPoly f p q = (p * q) %ₘ f := by
  rw [keyExpandPoly, simplemult_eq_mul]

/-- For a binary polynomial `f` of positive degree, `keyExpandPoly f p q` has degree `< deg f`. -/
theorem natDegree_keyExpandPoly_lt {f : (ZMod 2)[X]} (hf : 0 < f.natDegree) (p q : (ZMod 2)[X]) :
    (keyExpandPoly f p q).natDegree < f.natDegree := by
  have hfne : f ≠ 0 := by
    intro h
    simp [h] at hf
  have hne1 : f ≠ 1 := by
    intro h
    simp [h] at hf
  rw [keyExpandPoly_eq_modByMonic]
  exact Polynomial.natDegree_modByMonic_lt (p * q) (monic_of_ne_zero_zmod2 hfne) hne1

/-- Reduction modulo `f` preserves the quotient class in `AdjoinRoot f`. -/
theorem mk_modByMonic_eq (f p : (ZMod 2)[X]) :
    AdjoinRoot.mk f (p %ₘ f) = AdjoinRoot.mk f p := by
  rw [AdjoinRoot.mk_eq_mk]
  refine ⟨-(p /ₘ f), ?_⟩
  have hdiv : p %ₘ f + f * (p /ₘ f) = p := Polynomial.modByMonic_add_div p f
  have hsub : p %ₘ f - p = -(f * (p /ₘ f)) := by
    calc
      p %ₘ f - p = p %ₘ f - (p %ₘ f + f * (p /ₘ f)) := by rw [hdiv]
      _ = -(f * (p /ₘ f)) := by ring
  rw [hsub]
  ring

/-- **End-to-end key-expansion soundness**: `simplemult` followed by reduction modulo `f` realizes
exact multiplication in the quotient ring `AdjoinRoot f ≅ 𝔽₂[x] / (f(x))` (`main.tex` §3). -/
theorem mk_keyExpandPoly (f p q : (ZMod 2)[X]) :
    AdjoinRoot.mk f (keyExpandPoly f p q) = AdjoinRoot.mk f p * AdjoinRoot.mk f q := by
  rw [keyExpandPoly_eq_modByMonic, mk_modByMonic_eq, map_mul]

/-- Bit-vector key expansion: converts `r` (`n` bits) and `k` (`ℓ` bits) to polynomials, executes
`simplemult` and reduction modulo `f`, and returns the resulting `n`-bit expanded key. -/
noncomputable def keyExpandBits (f : (ZMod 2)[X]) {ℓ : ℕ}
    (r : Fin f.natDegree → ZMod 2) (k : Fin ℓ → ZMod 2) : Fin f.natDegree → ZMod 2 :=
  bitsOfPoly f.natDegree (keyExpandPoly f (polyOfBits r) (polyOfBits k))

/-- Canonical bijection between `f.natDegree`-bit vectors `Fin f.natDegree → ZMod 2` and elements
of `AdjoinRoot f` for any nonzero binary polynomial `f ∈ (ZMod 2)[X]`. -/
noncomputable def bitsEquivAdjoinRoot (f : (ZMod 2)[X]) (hf : f ≠ 0) :
    (Fin f.natDegree → ZMod 2) ≃ AdjoinRoot f where
  toFun v := AdjoinRoot.mk f (polyOfBits v)
  invFun x := bitsOfPoly f.natDegree (AdjoinRoot.modByMonicHom (monic_of_ne_zero_zmod2 hf) x)
  left_inv v := by
    dsimp only
    rw [AdjoinRoot.modByMonicHom_mk,
      (Polynomial.modByMonic_eq_self_iff (monic_of_ne_zero_zmod2 hf)).mpr
        (degree_polyOfBits_lt hf le_rfl v),
      bitsOfPoly_polyOfBits]
  right_inv x := by
    refine AdjoinRoot.induction_on f x fun p ↦ ?_
    dsimp only
    rw [AdjoinRoot.modByMonicHom_mk]
    have hcoeff : ∀ k, f.natDegree ≤ k → (p %ₘ f).coeff k = 0 := by
      intro k hk
      have hdeg : (p %ₘ f).degree < f.degree :=
        Polynomial.degree_modByMonic_lt p (monic_of_ne_zero_zmod2 hf)
      rw [Polynomial.degree_eq_natDegree hf, Polynomial.degree_lt_iff_coeff_zero] at hdeg
      exact hdeg k hk
    rw [polyOfBits_bitsOfPoly hcoeff, mk_modByMonic_eq]

/-- Forward action of `bitsEquivAdjoinRoot`. -/
@[simp] theorem bitsEquivAdjoinRoot_apply (f : (ZMod 2)[X]) (hf : f ≠ 0)
    (v : Fin f.natDegree → ZMod 2) :
    bitsEquivAdjoinRoot f hf v = AdjoinRoot.mk f (polyOfBits v) := by
  rfl

/-- `bitsEquivAdjoinRoot` respects addition (bitwise XOR). -/
theorem bitsEquivAdjoinRoot_add (f : (ZMod 2)[X]) (hf : f ≠ 0)
    (u v : Fin f.natDegree → ZMod 2) :
    bitsEquivAdjoinRoot f hf (u + v) =
      bitsEquivAdjoinRoot f hf u + bitsEquivAdjoinRoot f hf v := by
  simp [bitsEquivAdjoinRoot_apply, polyOfBits_add, map_add]

/-- Under `bitsEquivAdjoinRoot`, bit-level key expansion `keyExpandBits` (using `simplemult` and
reduction modulo `f`) equals multiplication in `AdjoinRoot f`. -/
theorem bitsEquivAdjoinRoot_keyExpandBits (f : (ZMod 2)[X]) (hf : f ≠ 0) {ℓ : ℕ}
    (r : Fin f.natDegree → ZMod 2) (k : Fin ℓ → ZMod 2) :
    bitsEquivAdjoinRoot f hf (keyExpandBits f r k) =
      bitsEquivAdjoinRoot f hf r * AdjoinRoot.mk f (polyOfBits k) := by
  rw [bitsEquivAdjoinRoot_apply, keyExpandBits]
  have hcoeff : ∀ m, f.natDegree ≤ m →
      (keyExpandPoly f (polyOfBits r) (polyOfBits k)).coeff m = 0 := by
    intro m hm
    rw [keyExpandPoly_eq_modByMonic]
    have hdeg := Polynomial.degree_modByMonic_lt (polyOfBits r * polyOfBits k)
      (monic_of_ne_zero_zmod2 hf)
    rw [Polynomial.degree_eq_natDegree hf, Polynomial.degree_lt_iff_coeff_zero] at hdeg
    exact hdeg m hm
  rw [polyOfBits_bitsOfPoly hcoeff, mk_keyExpandPoly, bitsEquivAdjoinRoot_apply]

/-- Embedding `ℓ`-bit keys (`ℓ ≤ deg f`) into `AdjoinRoot f` via `AdjoinRoot.mk f ∘ polyOfBits` is
injective. -/
theorem keyEmbed_injective {f : (ZMod 2)[X]} (hf : f ≠ 0) {ℓ : ℕ} (hℓ : ℓ ≤ f.natDegree) :
    Function.Injective (fun k : Fin ℓ → ZMod 2 ↦ AdjoinRoot.mk f (polyOfBits k)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro k₁ k₂ h
  dsimp only at h
  have hdiff : AdjoinRoot.mk f (polyOfBits (k₁ - k₂)) = 0 := by
    have hsub : polyOfBits (k₁ - k₂) = polyOfBits k₁ - polyOfBits k₂ := by
      ext m
      rw [Polynomial.coeff_sub, coeff_polyOfBits, coeff_polyOfBits, coeff_polyOfBits]
      split_ifs <;> simp
    rw [hsub, map_sub, h, sub_self]
  have hdvd : f ∣ polyOfBits (k₁ - k₂) := (AdjoinRoot.mk_eq_zero).mp hdiff
  have hzero : polyOfBits (k₁ - k₂) = 0 := by
    by_contra hne
    have hle : f.degree ≤ (polyOfBits (k₁ - k₂)).degree := Polynomial.degree_le_of_dvd hdvd hne
    have hlt : (polyOfBits (k₁ - k₂)).degree < f.degree :=
      degree_polyOfBits_lt hf hℓ (k₁ - k₂)
    exact (not_le_of_gt hlt) hle
  have hk : k₁ - k₂ = 0 := by
    have h0 : polyOfBits (0 : Fin ℓ → ZMod 2) = 0 := by
      ext m
      rw [coeff_polyOfBits]
      split_ifs <;> simp
    exact polyOfBits_injective ℓ (hzero.trans h0.symm)
  exact sub_eq_zero.mp hk

end Papers.arxiv_2404_16857
