module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Cyclic and BCH Codes whose Minimum Distance Equals their
   Maximum BCH bound", arXiv:2402.03965, https://arxiv.org/abs/2402.03965. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03965.CyclicConstructions

import PaperLib.InformationTheory.Coding.ReedSolomon

/-!
# Applications: Constructing BCH Codes whose Minimum Distance Equals their Apparent Distance

This module formalizes Section 4 of José Joaquín Bernal, Diana H. Bueno-Carreño, and
Juan Jacobo Simón, *"Cyclic and BCH Codes whose Minimum Distance Equals their Maximum BCH bound"*
(`arXiv:2402.03965`):
1. **BCH codes (`Papers.arxiv_2402_03965.bchCode`), Bose distance (`codeBoseDistance`), and
   their defining sets**:
   Construction of $B_q(\alpha, \delta, b)$ via the inverse discrete Fourier transform of the
   indicator polynomial of $(\mathrm{bchDefiningSet}\,q\,\delta\,b)ᶜ$, defining set identity
   $D_\alpha(B_q(\alpha, \delta, b)) = \bigcup_{j=0}^{\delta-2} C_q(b + j)$, coset intersection
   characterization, dimension formula, permutation equivalence across primitive $n$-th roots of
   unity, and code-level Bose distance `codeBoseDistance ≤ maxBCHBound` (with Example 2
   `example_two_n21_code_bose_lt_bch` showing strict inequality `4 < 5`).
2. **Theorem 24 and Corollary 28**:
   Given a divisor $g \in K[X]$ of $X^n - 1$ ($\deg(g) < n$) and $k < n$ such that
   $\varphi^{-1}_{\beta, \overline{X^k g}} \in F[X]$, the BCH code family
   $C_\alpha = B_q(\alpha, \delta, b)$ with $\delta = n - \deg(g)$ and $b = \deg(g) + k + 1$
   satisfies $d^*(g) = d^*(\varepsilon) = \delta$, $\delta = \Delta(C_\alpha) = d(C_\alpha)$,
   $(\varphi^{-1}_{\alpha, \overline{X^k g}}) \le C_\alpha$, and
   `IsPermutationEquivalent C_α C_α'`.
3. **Theorem 26 — repaired narrow-sense statement and broad-sense
   counterexample**:
   * `Papers.arxiv_2402_03965.hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_pow_sub_one` and
     `Papers.arxiv_2402_03965.hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_field_pow_sub_one`:
     for a narrow-sense BCH code $C = B_q(\alpha, \delta, 1)$ of length $n = |L| - 1 = q^m - 1$
     and designed distance $\delta = q^h - 1$ ($h \le m$, $1 \le \delta \le n$ associated to an
     additive subgroup / $F$-subspace $V \subseteq L$), $d(C) = \Delta(C)$ (and $\Delta(C) = \delta$
     when $1 \le h$).
   * `Papers.arxiv_2402_03965.bchCode_fifteen_three_five_maxBCHBound_ne_hammingMinDist`:
     for $q = 2$, $m = 4$ ($n = 2^4 - 1 = 15$), $h = 2$ ($\delta = 2^2 - 1 = 3$), and
     $b = 5 \in \mathbb{Z}_{15}$, the broad-sense BCH code $C = B_2(\alpha, 3, 5)$ satisfies
     $\Delta(C) = 3$ and $d(C) = 4$, so $d(C) \neq \Delta(C)$.

Concrete worked examples (Examples 25, 27, 29, 30, and 31) are formalized in
`Papers.arxiv_2402_03965.BCHExamples`.

## Main declarations

* `Papers.arxiv_2402_03965.bchCode`, `Papers.arxiv_2402_03965.codeBoseDistance`,
  `Papers.arxiv_2402_03965.codeBoseDistance_eq_boseDistance`,
  `Papers.arxiv_2402_03965.codeBoseDistance_le_maxBCHBound`,
  `Papers.arxiv_2402_03965.example_two_n21_code_bose_lt_bch`,
  `Papers.arxiv_2402_03965.codeDefiningSet_bchCode`,
  `Papers.arxiv_2402_03965.finrank_bchCode`,
  `Papers.arxiv_2402_03965.bchCode_isPermutationEquivalent`,
  `Papers.arxiv_2402_03965.exists_inter_nonempty_of_subset_bchDefiningSet`.
* `Papers.arxiv_2402_03965.bchCode_hammingMinDist_eq_maxBCHBound_of_idftPoly_mem_range`
  (Theorem 24),
  `Papers.arxiv_2402_03965.exists_bchCode_hammingMinDist_eq_maxBCHBound_of_gcd_dvd`
  (Corollary 28).
* `Papers.arxiv_2402_03965.sum_pow_erase_zero_eq_zero_of_sub_closed`,
  `Papers.arxiv_2402_03965.hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_pow_sub_one`,
  `Papers.arxiv_2402_03965.hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_field_pow_sub_one`
  (Theorem 26, repaired),
  `Papers.arxiv_2402_03965.bchCode_fifteen_three_five_maxBCHBound_ne_hammingMinDist`
  (Theorem 26 counterexample for $b \neq 1$).

## Source correspondence

* `main.tex`, Section 4 (lines 583–644):
  Theorem 24, Theorem 26, and Corollary 28.

## Formalization notes

* **Theorem 26 (lines 618–620)**: The compiled statement *"Let
  $h, m \in \mathbb{N}$. A BCH code $C$ of length $n = q^m - 1$ and designed distance
  $\delta = q^h - 1$ over $\mathbb{F}_q$ satisfies that $d(C) = \Delta(C)$"* omits the narrow-sense
  hypothesis $b = 1$ (and $h \le m$) from the cited theorem [6, Chapter 9, §2, Theorem 5] of
  MacWilliams and Sloane. For general starting exponents $b \in \mathbb{Z}_n$ (broad-sense BCH
  codes $B_q(\alpha, \delta, b)$, which are the paper's standing definition of BCH codes in
  Section 2, line 161), the claim fails: for $q = 2, m = 4, n = 15, h = 2, \delta = 3, b = 5$,
  $C = B_2(\alpha, 3, 5)$ has defining set
  $D_\alpha(C) = C_2(5) \cup C_2(6) = \{3, 5, 6, 9, 10, 12\}$, maximum BCH bound $\Delta(C) = 3$,
  and minimum distance $d(C) = 4 \neq 3$
  (`Papers.arxiv_2402_03965.bchCode_fifteen_three_five_maxBCHBound_ne_hammingMinDist`). The
  narrow-sense theorem ($b = 1$) is formalized and proved in
  `Papers.arxiv_2402_03965.hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_pow_sub_one` and
  `Papers.arxiv_2402_03965.hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_field_pow_sub_one`.
  See `README.md#formalization-notes`.
-/

public section

open TauCeti Finset Polynomial

namespace Papers.arxiv_2402_03965

/-! ### BCH codes (`bchCode`) and their defining sets -/

noncomputable section BCHCode

/-- Membership in `bchDefiningSet q δ b`. -/
@[simp, grind =]
theorem mem_bchDefiningSet {q n δ : ℕ} {b z : ZMod n} :
    z ∈ bchDefiningSet q δ b ↔ ∃ j < δ - 1, z ∈ cyclotomicCoset q (b + (j : ZMod n)) := by
  simp [bchDefiningSet_def]

/-- Every element `b + (j : ZMod n)` for `j < δ - 1` belongs to `bchDefiningSet q δ b`. -/
theorem add_natCast_mem_bchDefiningSet (q : ℕ) {n : ℕ} [NeZero n] {δ : ℕ} (b : ZMod n)
    {j : ℕ} (hj : j < δ - 1) : b + (j : ZMod n) ∈ bchDefiningSet q δ b :=
  mem_bchDefiningSet.mpr ⟨j, hj, self_mem_cyclotomicCoset q _⟩

/-- `bchDefiningSet q δ b` is a union of $q$-cyclotomic cosets modulo $n$. -/
theorem isUnionOfCyclotomicCosets_bchDefiningSet (q : ℕ) {n : ℕ} [NeZero n] (δ : ℕ)
    (b : ZMod n) : IsUnionOfCyclotomicCosets q (bchDefiningSet q δ b) := by
  rw [isUnionOfCyclotomicCosets_iff_forall_mul_mem]
  intro z hz
  obtain ⟨j, hj, hzj⟩ := mem_bchDefiningSet.mp hz
  obtain ⟨k, rfl⟩ := mem_cyclotomicCoset_iff_exists_pow.mp hzj
  refine mem_bchDefiningSet.mpr ⟨j, hj, ?_⟩
  rw [← mul_assoc, ← pow_succ']
  exact pow_mul_mem_cyclotomicCoset q _ (k + 1)

/-- Every $q$-cyclotomic coset $C_q(x) \subseteq \mathrm{bchDefiningSet}\,q\,\delta\,b$
(`Nat.Coprime q n`) intersects `{b + (j : ZMod n) | j < δ - 1}`. -/
theorem exists_inter_nonempty_of_subset_bchDefiningSet {q n : ℕ} [NeZero n]
    (hq : Nat.Coprime q n) {δ : ℕ} {b : ZMod n} (x : ZMod n)
    (hx : cyclotomicCoset q x ⊆ bchDefiningSet q δ b) :
    ∃ j < δ - 1, b + (j : ZMod n) ∈ cyclotomicCoset q x := by
  have hx_mem : x ∈ bchDefiningSet q δ b := hx (self_mem_cyclotomicCoset q x)
  obtain ⟨j, hj, hxj⟩ := mem_bchDefiningSet.mp hx_mem
  obtain ⟨k, rfl⟩ := mem_cyclotomicCoset_iff_exists_pow.mp hxj
  let uq : (ZMod n)ˣ := ZMod.unitOfCoprime q hq
  have huq : (uq : ZMod n) = (q : ZMod n) := ZMod.coe_unitOfCoprime q hq
  have hord_pos : 0 < orderOf (q : ZMod n) := by
    rw [← huq, orderOf_units]; exact orderOf_pos uq
  let r := orderOf (q : ZMod n)
  refine ⟨j, hj, mem_cyclotomicCoset_iff_exists_pow.mpr ⟨r - k % r, ?_⟩⟩
  have hpow_mod : (q : ZMod n) ^ k = (q : ZMod n) ^ (k % r) :=
    (pow_mod_orderOf (x := (q : ZMod n)) k).symm
  rw [hpow_mod, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel (Nat.mod_lt k hord_pos).le, pow_orderOf_eq_one, one_mul]

/-- If `bchDefiningSet q δ b ≠ Finset.univ` and `1 ≤ δ`, then
`δ ≤ definingSetBCHBound (bchDefiningSet q δ b)`. -/
theorem le_definingSetBCHBound_bchDefiningSet {q n : ℕ} [NeZero n] {δ : ℕ}
    (hδ : 1 ≤ δ) {b : ZMod n} (hne : bchDefiningSet q δ b ≠ Finset.univ) :
    δ ≤ definingSetBCHBound (bchDefiningSet q δ b) := by
  have hlt : δ - 1 < n := by
    by_contra hge
    have huniv : bchDefiningSet q δ b = Finset.univ := by
      ext z
      simp only [Finset.mem_univ, iff_true]
      let j := (z - b).val
      have hj : j < δ - 1 := (z - b).val_lt.trans_le (Nat.not_lt.mp hge)
      have hzb : b + (j : ZMod n) = z := by
        dsimp [j]; rw [ZMod.natCast_zmod_val, add_sub_cancel]
      rw [← hzb]
      exact add_natCast_mem_bchDefiningSet q b hj
    exact hne huniv
  rw [definingSetBCHBound_def]; simp only [hne, ↓reduceIte]
  have hm : δ - 1 ∈ Finset.range n := Finset.mem_range.mpr hlt
  have hex : ∃ b' : ZMod n, ∀ j < δ - 1, b' + (j : ZMod n) ∈ bchDefiningSet q δ b :=
    ⟨b, fun j hj ↦ add_natCast_mem_bchDefiningSet q b hj⟩
  have hsup := Finset.le_sup (f := fun m : ℕ ↦
    if ∃ b' : ZMod n, ∀ j < m, b' + (j : ZMod n) ∈ bchDefiningSet q δ b then m + 1 else 0) hm
  simp only [hex, ↓reduceIte] at hsup
  omega

/-- For `(n : F) ≠ 0` and `IsPrimitiveRoot α n`, the inverse discrete Fourier transform of
`indicatorPoly n (bchDefiningSet (Fintype.card F) δ b)ᶜ` has coefficients in `F`. -/
theorem idftPoly_indicatorPoly_bchDefiningSet_compl_mem_range {F L : Type*} [Field F] [Fintype F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α : L}
    (hα : IsPrimitiveRoot α n) (δ : ℕ) (b : ZMod n) :
    idftPoly n α (indicatorPoly (R := L) n (bchDefiningSet (Fintype.card F) δ b)ᶜ) ∈
      Set.range (Polynomial.map (algebraMap F L)) := by
  refine idftPoly_mem_range_of_hadamardMul_self_of_isUnionOfCyclotomicCosets hn hα
    (natDegree_indicatorPoly_lt _) (hadamardMul_indicatorPoly_self _) ?_
  rw [polySupportZMod_indicatorPoly,
    isUnionOfCyclotomicCosets_compl_iff (coprime_card_of_natCast_ne_zero hn)]
  exact isUnionOfCyclotomicCosets_bchDefiningSet (Fintype.card F) δ b

/-- The BCH code $B_q(\alpha, \delta, b)$ of length `n` over a finite field `F` with respect to
`α : L`, designed distance `δ`, and starting exponent `b : ZMod n`, defined as
`fourierCyclicCode F n α (indicatorPoly n (bchDefiningSet (Fintype.card F) δ b)ᶜ)`. -/
@[expose, nolint defsWithUnderscore]
def bchCode (F : Type*) [Field F] [Fintype F] {L : Type*} [Field L] [Algebra F L] (n : ℕ)
    [NeZero n] (α : L) (δ : ℕ) (b : ZMod n) : LinearCode F (Fin n) :=
  fourierCyclicCode F n α (indicatorPoly (R := L) n (bchDefiningSet (Fintype.card F) δ b)ᶜ)

/-- Defining equation for `bchCode`. -/
theorem bchCode_def (F : Type*) [Field F] [Fintype F] {L : Type*} [Field L] [Algebra F L] (n : ℕ)
    [NeZero n] (α : L) (δ : ℕ) (b : ZMod n) :
    bchCode F n α δ b =
      fourierCyclicCode F n α
        (indicatorPoly (R := L) n (bchDefiningSet (Fintype.card F) δ b)ᶜ) := rfl

/-- For `(n : F) ≠ 0` and `IsPrimitiveRoot α n`, the defining set of `bchCode F n α δ b` at `α` is
`bchDefiningSet (Fintype.card F) δ b`. -/
@[simp, grind =]
theorem codeDefiningSet_bchCode {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n) (δ : ℕ)
    (b : ZMod n) :
    codeDefiningSet α (bchCode F n α δ b) = bchDefiningSet (Fintype.card F) δ b := by
  have hnL : (n : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L) n]; exact (map_ne_zero (algebraMap F L)).mpr hn
  rw [bchCode_def,
    codeDefiningSet_fourierCyclicCode hnL hα (natDegree_indicatorPoly_lt _)
      (idftPoly_indicatorPoly_bchDefiningSet_compl_mem_range hn hα δ b),
    polySupportZMod_indicatorPoly, compl_compl]

/-- Membership of a codeword `c : Fin n → F` in `bchCode F n α δ b` (`(n : F) ≠ 0`,
`IsPrimitiveRoot α n`). -/
theorem mem_bchCode_iff {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {n : ℕ}
    [NeZero n] (hn : (n : F) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n) {δ : ℕ} {b : ZMod n}
    {c : Fin n → F} :
    c ∈ bchCode F n α δ b ↔
      bchDefiningSet (Fintype.card F) δ b ⊆
        polyDefiningSet n α ((codewordToPoly c).map (algebraMap F L)) := by
  rw [bchCode_def, fourierCyclicCode_def, cyclicCodeOfPoly_def,
    mem_cyclicCodeOfGenPoly_iff_codeDefiningSet_subset hα (mPoly_dvd_X_pow_sub_one n _),
    ← cyclicCodeOfPoly_def, ← fourierCyclicCode_def, ← bchCode_def,
    codeDefiningSet_bchCode hn hα δ b]

/-- Dimension formula for `bchCode F n α δ b` (`(n : F) ≠ 0`, `IsPrimitiveRoot α n`):
`Module.finrank F (bchCode F n α δ b) = n - (bchDefiningSet (Fintype.card F) δ b).card`. -/
theorem finrank_bchCode {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {n : ℕ}
    [NeZero n] (hn : (n : F) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n) (δ : ℕ) (b : ZMod n) :
    Module.finrank F (bchCode F n α δ b) =
      n - (bchDefiningSet (Fintype.card F) δ b).card := by
  rw [bchCode_def, fourierCyclicCode_def, finrank_cyclicCodeOfPoly hα,
    ← codeDefiningSet_cyclicCodeOfPoly hα, ← fourierCyclicCode_def, ← bchCode_def,
    codeDefiningSet_bchCode hn hα δ b]

/-- For `(n : F) ≠ 0` and any two primitive `n`-th roots of unity `α, α' ∈ L`,
`IsPermutationEquivalent (bchCode F n α δ b) (bchCode F n α' δ b)`. -/
theorem bchCode_isPermutationEquivalent {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α α' : L} (hα : IsPrimitiveRoot α n)
    (hα' : IsPrimitiveRoot α' n) (δ : ℕ) (b : ZMod n) :
    IsPermutationEquivalent (bchCode F n α δ b) (bchCode F n α' δ b) := by
  have hnL : (n : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L) n]; exact (map_ne_zero (algebraMap F L)).mpr hn
  exact fourierCyclicCode_isPermutationEquivalent hnL hα hα hα' (natDegree_indicatorPoly_lt _)
    (idftPoly_indicatorPoly_bchDefiningSet_compl_mem_range hn hα δ b)

/-- For `IsPrimitiveRoot α n`, `codeDefiningSet α C = Finset.univ` if and only if `C = ⊥`. -/
theorem codeDefiningSet_eq_univ_iff {F L : Type*} [Field F] [Field L] [Algebra F L] {n : ℕ}
    [NeZero n] {α : L} (hα : IsPrimitiveRoot α n) (C : LinearCode F (Fin n)) :
    codeDefiningSet α C = Finset.univ ↔ C = ⊥ := by
  classical
  constructor
  · intro huniv
    ext c
    simp only [Submodule.mem_bot]
    refine ⟨fun hc ↦ ?_, fun h0 ↦ h0 ▸ C.zero_mem⟩
    by_contra hc0
    have hp0 : (codewordToPoly c).map (algebraMap F L) ≠ 0 := by
      intro hmap
      apply hc0
      have h0 : codewordToPoly c = 0 :=
        (Polynomial.map_injective (algebraMap F L) (algebraMap F L).injective)
          (by simpa using hmap)
      ext i
      have hci := congrArg (fun p : F[X] ↦ p.coeff (i : ℕ)) h0
      simpa [coeff_codewordToPoly] using hci
    have hdeg : ((codewordToPoly c).map (algebraMap F L)).natDegree < n := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective]
      exact natDegree_codewordToPoly_lt c
    let S : Finset L := Finset.univ.image fun z : ZMod n ↦ α ^ z.val
    have hS_sub : S ⊆ ((codewordToPoly c).map (algebraMap F L)).roots.toFinset := by
      intro x hx
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
      have hz : z ∈ codeDefiningSet α C := huniv ▸ Finset.mem_univ z
      exact (mem_codeDefiningSet.mp hz) c hc
    have hcard_S : S.card = n := by
      rw [Finset.card_image_of_injective _ fun a b hab ↦
        ZMod.val_injective n (hα.pow_inj a.val_lt b.val_lt hab),
        Finset.card_univ, ZMod.card]
    have hle := (Finset.card_le_card hS_sub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    omega
  · rintro rfl
    ext z
    simp [mem_codeDefiningSet]

/-- The Bose distance of a cyclic code `C : LinearCode F (Fin n)` over `L` (Section 2, line 161):
the largest `δ ≤ n` such that `C = bchCode F n α' δ b'` for some primitive `n`-th root of unity
`α' : L` and `b' : ZMod n`, or `0` if `C = ⊥` or `C` is not a BCH code. -/
@[expose, nolint defsWithUnderscore]
noncomputable def codeBoseDistance (L : Type*) [Field L] {F : Type*} [Field F] [Fintype F]
    [Algebra F L] {n : ℕ} [NeZero n] (C : LinearCode F (Fin n)) : ℕ :=
  if C = ⊥ then 0
  else sSup {δ : ℕ | δ ≤ n ∧ ∃ α' : L, IsPrimitiveRoot α' n ∧
    ∃ b' : ZMod n, C = bchCode F n α' δ b'}

/-- Defining equation for `codeBoseDistance`. -/
theorem codeBoseDistance_def (L : Type*) [Field L] {F : Type*} [Field F] [Fintype F]
    [Algebra F L] {n : ℕ} [NeZero n] (C : LinearCode F (Fin n)) :
    codeBoseDistance L C = if C = ⊥ then 0
      else sSup {δ : ℕ | δ ≤ n ∧ ∃ α' : L, IsPrimitiveRoot α' n ∧
        ∃ b' : ZMod n, C = bchCode F n α' δ b'} := rfl

/-- For a cyclic code `C = cyclicCodeOfGenPoly n g` (`g ∣ X ^ n - 1`),
`codeBoseDistance L C = boseDistance (Fintype.card F) (codeDefiningSet α C)`. -/
theorem codeBoseDistance_eq_boseDistance {F L : Type*} [Field F] [Fintype F] [Field L]
    [Algebra F L] {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n)
    {g : F[X]} (hg : g ∣ X ^ n - 1) :
    codeBoseDistance L (cyclicCodeOfGenPoly n g) =
      boseDistance (Fintype.card F) (codeDefiningSet α (cyclicCodeOfGenPoly n g)) := by
  set C := cyclicCodeOfGenPoly n g
  by_cases hbot : C = ⊥
  · have hDu : codeDefiningSet α C = Finset.univ :=
      (codeDefiningSet_eq_univ_iff hα C).mpr hbot
    rw [codeBoseDistance_def, boseDistance_def, hDu, hbot]
    simp
  · have hDu : codeDefiningSet α C ≠ Finset.univ := by
      rwa [ne_eq, codeDefiningSet_eq_univ_iff hα C]
    rw [codeBoseDistance_def, boseDistance_def]
    simp only [hbot, hDu, ↓reduceIte]
    set S : Set ℕ := {δ : ℕ | δ ≤ n ∧ ∃ α' : L, IsPrimitiveRoot α' n ∧
      ∃ b' : ZMod n, C = bchCode F n α' δ b'}
    have hiff : ∀ δ : ℕ, δ ∈ S ↔ δ ≤ n ∧ ∃ u : ZMod n, Nat.Coprime u.val n ∧ ∃ b : ZMod n,
        (codeDefiningSet α C).image (u * ·) = bchDefiningSet (Fintype.card F) δ b := by
      intro δ
      constructor
      · rintro ⟨hδn, α', hα', b', hCeq⟩
        obtain ⟨k, hk, hα'k⟩ := hα'.eq_pow_of_pow_eq_one hα.pow_eq_one
        have hk_cop : Nat.Coprime k n := (hα'.pow_iff_coprime (NeZero.pos n) k).mp (hα'k ▸ hα)
        let u : ZMod n := (k : ZMod n)
        have hu_val : u.val = k := ZMod.val_natCast_of_lt hk
        refine ⟨hδn, u, hu_val ▸ hk_cop, b', ?_⟩
        rw [← codeDefiningSet_of_pow_eq hα'.pow_eq_one (hu_val ▸ hk_cop) (hu_val ▸ hα'k) C,
          hCeq, codeDefiningSet_bchCode hn hα' δ b']
      · rintro ⟨hδn, u, hu, b, hEq⟩
        let ua : (ZMod n)ˣ := ZMod.unitOfCoprime u.val hu
        let m := (ua⁻¹ : (ZMod n)ˣ).val.val
        have hm_cop : Nat.Coprime m n :=
          (ZMod.isUnit_iff_coprime m n).mp (by
            have : (m : ZMod n) = (ua⁻¹ : (ZMod n)ˣ) := by simp [m]
            rw [this]; exact Units.isUnit _)
        let α' : L := α ^ m
        have hα' : IsPrimitiveRoot α' n := (hα.pow_iff_coprime (NeZero.pos n) m).mpr hm_cop
        have hα'u : α' ^ u.val = α := by
          dsimp [α']
          rw [← pow_mul]
          have hmod1 : (m * u.val) % n = 1 % n := by
            have hm' : (m : ZMod n) = ((ua⁻¹ : (ZMod n)ˣ) : ZMod n) := by simp [m]
            have hu' : (u.val : ZMod n) = (ua : ZMod n) := by simp [ua]
            have hmul1 : ((m * u.val : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
              push_cast; rw [hm', hu', ← Units.val_mul, inv_mul_cancel, Units.val_one]
            have hval := congrArg ZMod.val hmul1
            rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
          conv_lhs => rw [← Nat.mod_add_div (m * u.val) n, pow_add, pow_mul, hα.pow_eq_one,
            one_pow, mul_one, hmod1]
          conv_rhs => rw [← pow_one α, ← Nat.mod_add_div 1 n, pow_add, pow_mul, hα.pow_eq_one,
            one_pow, mul_one]
        have hdef_eq : codeDefiningSet α' C = bchDefiningSet (Fintype.card F) δ b := by
          rw [codeDefiningSet_of_pow_eq hα'.pow_eq_one hu hα'u C, hEq]
        refine ⟨hδn, α', hα', b, ?_⟩
        ext c
        rw [show C = cyclicCodeOfGenPoly n g from rfl,
          mem_cyclicCodeOfGenPoly_iff_codeDefiningSet_subset hα' hg, hdef_eq,
          ← mem_bchCode_iff hn hα']
    refine le_antisymm ?_ ?_
    · refine csSup_le' fun δ hδ ↦ ?_
      obtain ⟨hδn, hex⟩ := (hiff δ).mp hδ
      have hle := Finset.le_sup (f := fun δ ↦
        if ∃ u : ZMod n, Nat.Coprime u.val n ∧ ∃ b : ZMod n,
            (codeDefiningSet α C).image (u * ·) = bchDefiningSet (Fintype.card F) δ b
        then δ else 0) (Finset.mem_range.mpr (Nat.lt_succ_of_le hδn))
      simpa [hex] using hle
    · refine Finset.sup_le fun δ hδ ↦ ?_
      split_ifs with hex
      · have hδS : δ ∈ S := (hiff δ).mpr ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hδ), hex⟩
        exact le_csSup ⟨n, fun d hd ↦ hd.1⟩ hδS
      · exact Nat.zero_le _

/-- `codeBoseDistance L C ≤ maxBCHBound L C` for any cyclic code `C = cyclicCodeOfGenPoly n g`. -/
theorem codeBoseDistance_le_maxBCHBound {F L : Type*} [Field F] [Fintype F] [Field L]
    [Algebra F L] {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n)
    {g : F[X]} (hg : g ∣ X ^ n - 1) :
    codeBoseDistance L (cyclicCodeOfGenPoly n g) ≤ maxBCHBound L (cyclicCodeOfGenPoly n g) := by
  set C := cyclicCodeOfGenPoly n g
  by_cases hbot : C = ⊥
  · rw [codeBoseDistance_def]; simp only [hbot, ↓reduceIte]; exact Nat.zero_le _
  · have hDu : codeDefiningSet α C ≠ Finset.univ := by
      rwa [ne_eq, codeDefiningSet_eq_univ_iff hα C]
    rw [codeBoseDistance_eq_boseDistance hn hα hg, maxBCHBound_eq_sup_coprimeCosetReps hn hα]
    exact boseDistance_le_definingSetBCHBound_of_coprime (coprime_card_of_natCast_ne_zero hn)
      (isUnionOfCyclotomicCosets_codeDefiningSet hα.pow_eq_one C) hDu

/-- Concrete code-level verification of **Example 2** (`n = 21`, `C = bchCode (ZMod 2) 21 α 4 6`):
`codeBoseDistance L C = 4`, `maxBCHBound L C = 5`, and `codeBoseDistance L C < maxBCHBound L C`. -/
theorem example_two_n21_code_bose_lt_bch {L : Type*} [Field L] [Algebra (ZMod 2) L] {α : L}
    (hα : IsPrimitiveRoot α 21) :
    let C := bchCode (ZMod 2) 21 α 4 6
    codeBoseDistance L C = 4 ∧
    maxBCHBound L C = 5 ∧
    codeBoseDistance L C < maxBCHBound L C := by
  intro C
  have hn : ((21 : ℕ) : ZMod 2) ≠ 0 := by decide
  have hbose_set : boseDistance 2 (bchDefiningSet 2 4 (6 : ZMod 21)) = 4 :=
    example_two_n21_bose_lt_bch.2.2.2.1
  have hbch1 : definingSetBCHBound (bchDefiningSet 2 4 (6 : ZMod 21)) = 5 :=
    example_two_n21_bose_lt_bch.2.2.2.2.1
  have hbch5 : definingSetBCHBound ((bchDefiningSet 2 4 (6 : ZMod 21)).image ((5 : ZMod 21) * ·)) =
      5 := example_two_n21_bose_lt_bch.2.2.2.2.2
  have hcode_bose : codeBoseDistance L C = 4 := by
    dsimp [C]
    rw [bchCode_def, fourierCyclicCode_def, cyclicCodeOfPoly_def,
      codeBoseDistance_eq_boseDistance hn hα (mPoly_dvd_X_pow_sub_one 21 _),
      ← cyclicCodeOfPoly_def, ← fourierCyclicCode_def, ← bchCode_def,
      codeDefiningSet_bchCode hn hα 4 6, ZMod.card 2, hbose_set]
  have hcode_max : maxBCHBound L C = 5 := by
    dsimp [C]
    rw [maxBCHBound_eq_sup_coprimeCosetReps hn hα, codeDefiningSet_bchCode hn hα 4 6, ZMod.card 2,
      example_two_n21_bose_lt_bch.1]
    simp [hbch1, hbch5]
  exact ⟨hcode_bose, hcode_max, by omega⟩

/-- Subcode inclusion `fourierCyclicCode F n α f ≤ bchCode F n α δ b` from defining-set
containment `bchDefiningSet (Fintype.card F) δ b ⊆ (polySupportZMod n f)ᶜ`. -/
theorem fourierCyclicCode_le_bchCode {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n) {f : L[X]}
    (hf_deg : f.natDegree < n)
    (hmem : idftPoly n α f ∈ Set.range (Polynomial.map (algebraMap F L)))
    {δ : ℕ} {b : ZMod n}
    (hsub : bchDefiningSet (Fintype.card F) δ b ⊆ (polySupportZMod n f)ᶜ) :
    fourierCyclicCode F n α f ≤ bchCode F n α δ b := by
  have hnL : (n : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L) n]; exact (map_ne_zero (algebraMap F L)).mpr hn
  intro c hc
  rw [mem_bchCode_iff hn hα]
  rw [fourierCyclicCode_def, cyclicCodeOfPoly_def,
    mem_cyclicCodeOfGenPoly_iff_codeDefiningSet_subset hα (mPoly_dvd_X_pow_sub_one n _),
    ← cyclicCodeOfPoly_def, ← fourierCyclicCode_def,
    codeDefiningSet_fourierCyclicCode hnL hα hf_deg hmem] at hc
  exact hsub.trans hc

/-- Squeeze criterion for BCH codes: if a nontrivial subcode `C₀ ≤ bchCode F n α δ b` has
minimum distance `δ` (`1 ≤ δ` and `bchDefiningSet |F| δ b ≠ Finset.univ`), then
`d(bchCode F n α δ b) = Δ(bchCode F n α δ b) = δ`. -/
theorem bchCode_hammingMinDist_eq_maxBCHBound_of_subcode {F L : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field L] [Algebra F L] {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α : L}
    (hα : IsPrimitiveRoot α n) {δ : ℕ} {b : ZMod n} {C₀ : LinearCode F (Fin n)}
    (hbot : C₀ ≠ ⊥) (hle : C₀ ≤ bchCode F n α δ b)
    (hmin₀ : (C₀ : Set (Fin n → F)).hammingMinDist = δ) (hδ : 1 ≤ δ)
    (hne : bchDefiningSet (Fintype.card F) δ b ≠ Finset.univ) :
    let C := bchCode F n α δ b
    (C : Set (Fin n → F)).hammingMinDist = maxBCHBound L C ∧ maxBCHBound L C = δ := by
  intro C
  have hnL : (n : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L) n]; exact (map_ne_zero (algebraMap F L)).mpr hn
  have hδ_le_bch : δ ≤ definingSetBCHBound (bchDefiningSet (Fintype.card F) δ b) :=
    le_definingSetBCHBound_bchDefiningSet hδ hne
  have hbdd : BddAbove {d : ℕ | ∃ γ : L, IsPrimitiveRoot γ n ∧
      d = definingSetBCHBound (codeDefiningSet γ C)} :=
    ⟨n, by
      rintro d ⟨γ, _, rfl⟩
      rw [definingSetBCHBound_def]
      split_ifs
      · exact Nat.zero_le _
      · exact Finset.sup_le fun m hm ↦ by
          split_ifs <;> [exact Finset.mem_range.mp hm; exact Nat.zero_le _]⟩
  have hδ_le_max : δ ≤ maxBCHBound L C := by
    rw [maxBCHBound_def]
    refine hδ_le_bch.trans (le_csSup hbdd ⟨α, hα, ?_⟩)
    dsimp [C]; rw [codeDefiningSet_bchCode hn hα δ b]
  have hmax_le_min : maxBCHBound L C ≤ (C : Set (Fin n → F)).hammingMinDist := by
    have hmax_eq : maxBCHBound L C = codeApparentDist L C := by
      dsimp [C]; rw [bchCode_def, fourierCyclicCode_def, cyclicCodeOfPoly_def]
      exact maxBCHBound_eq_codeApparentDist L (mPoly_dvd_X_pow_sub_one n _)
    rw [hmax_eq]
    exact codeApparentDist_le_hammingMinDist L hnL C
  have hmin_le_δ : (C : Set (Fin n → F)).hammingMinDist ≤ δ :=
    (hammingMinDist_le_of_le hbot hle).trans_eq hmin₀
  exact ⟨by omega, by omega⟩

end BCHCode

/-! ### Theorem 24 and Corollary 28 -/

noncomputable section Theorem24AndCorollary28

/-- **Theorem 24**: for finite field `F` and intermediate field
`K` inside `L` (`(n : F) ≠ 0`), let `g ∈ K[X]` be a divisor of `X ^ n - 1` with `g.natDegree < n`.
If `idftPoly n β (polyModXn n (X ^ k * g.map (algebraMap K L)))` has coefficients in `F` for some
`k : ℕ` and `IsPrimitiveRoot β n`, then setting `δ := n - g.natDegree` and
`b := ((g.natDegree + k + 1 : ℕ) : ZMod n)`, for every `IsPrimitiveRoot α n`, the BCH code
`C_α = bchCode F n α δ b` satisfies:
1. `polyApparentDist n (g.map (algebraMap K L)) =`
   `polyApparentDist n (indicatorPoly (R := L) n (bchDefiningSet (Fintype.card F) δ b)ᶜ)`,
2. `(C_α : Set (Fin n → F)).hammingMinDist = maxBCHBound L C_α` and `maxBCHBound L C_α = δ`,
3. `fourierCyclicCode F n α (polyModXn n (X ^ k * g.map (algebraMap K L))) ≤ C_α` (and the
   codeword of `descendPoly F (idftPoly n α (polyModXn n (X ^ k * g.map (algebraMap K L))))` lies
   in `C_α`), and
4. `α ∈ optimalRoots L C_α`. -/
theorem bchCode_hammingMinDist_eq_maxBCHBound_of_idftPoly_mem_range {F K L : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Field K] [Field L] [Algebra F L] [Algebra K L] {n : ℕ} [NeZero n]
    (hn : (n : F) ≠ 0) {β α : L} (hβ : IsPrimitiveRoot β n) (hα : IsPrimitiveRoot α n) {g : K[X]}
    (hg_deg : g.natDegree < n) (hg : g ∣ X ^ n - 1) (k : ℕ)
    (hmem : idftPoly n β (polyModXn n (X ^ k * g.map (algebraMap K L))) ∈
      Set.range (Polynomial.map (algebraMap F L))) :
    let δ := n - g.natDegree
    let b : ZMod n := ((g.natDegree + k + 1 : ℕ) : ZMod n)
    let T := bchDefiningSet (Fintype.card F) δ b
    let f := polyModXn n (X ^ k * g.map (algebraMap K L))
    polyApparentDist n (g.map (algebraMap K L)) =
      polyApparentDist n (indicatorPoly (R := L) n Tᶜ) ∧
    (bchCode F n α δ b : Set (Fin n → F)).hammingMinDist =
      maxBCHBound L (bchCode F n α δ b) ∧
    maxBCHBound L (bchCode F n α δ b) = δ ∧
    fourierCyclicCode F n α f ≤ bchCode F n α δ b ∧
    polyToCodeword n (descendPoly F (idftPoly n α f)) ∈ bchCode F n α δ b ∧
    α ∈ optimalRoots L (bchCode F n α δ b) := by
  dsimp only
  have hnL : (n : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L) n]; exact (map_ne_zero (algebraMap F L)).mpr hn
  let q := Fintype.card F
  have hq_cop : Nat.Coprime q n := coprime_card_of_natCast_ne_zero hn
  set δ := n - g.natDegree
  set b : ZMod n := ((g.natDegree + k + 1 : ℕ) : ZMod n)
  let T := bchDefiningSet q δ b
  set gL := g.map (algebraMap K L)
  set f := polyModXn n (X ^ k * gL)
  set ε : L[X] := indicatorPoly (R := L) n Tᶜ
  have hgL_deg : gL.natDegree < n := by
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  have hgL_dvd : gL ∣ (X ^ n - 1 : L[X]) := by
    simpa [gL] using Polynomial.map_dvd (algebraMap K L) hg
  have hgL0 : gL ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hgL_dvd
  have hf_deg : f.natDegree < n := natDegree_polyModXn_lt _
  have hf0 : f ≠ 0 := polyModXn_X_pow_mul_ne_zero k hgL0 hgL_deg
  have hf_coset : IsUnionOfCyclotomicCosets q (polySupportZMod n f) :=
    isUnionOfCyclotomicCosets_polySupportZMod_of_idftPoly_mem_range hn hβ hf_deg hmem
  have hfc_coset : IsUnionOfCyclotomicCosets q (polySupportZMod n f)ᶜ :=
    (isUnionOfCyclotomicCosets_compl_iff hq_cop).mpr hf_coset
  have hT_sub_fc : T ⊆ (polySupportZMod n f)ᶜ := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := mem_bchDefiningSet.mp hz
    have hbj : b + (j : ZMod n) ∈ (polySupportZMod n f)ᶜ := by
      rw [Finset.mem_compl, polySupportZMod_polyModXn_X_pow_mul k hgL_deg, Finset.mem_image]
      rintro ⟨w, hw, hwk⟩
      have hw_eq : w = ((g.natDegree + 1 + j : ℕ) : ZMod n) := by
        have h1 : w + (k : ZMod n) = ((g.natDegree + k + 1 : ℕ) : ZMod n) + (j : ZMod n) := hwk
        push_cast at h1 ⊢
        linear_combination h1
      have hlt : g.natDegree + 1 + j < n := by dsimp [δ] at hj; omega
      have hw_val : w.val = g.natDegree + 1 + j := by
        rw [hw_eq, ZMod.val_natCast_of_lt hlt]
      have hcoeff0 : gL.coeff w.val = 0 := by
        rw [hw_val]
        exact coeff_eq_zero_of_natDegree_lt (by
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]; omega)
      exact mem_polySupportZMod.mp hw hcoeff0
    exact hfc_coset (b + (j : ZMod n)) hbj z hzj
  have hf_sub_Tc : polySupportZMod n f ⊆ Tᶜ := Finset.subset_compl_comm.mp hT_sub_fc
  have hT_ne_univ : T ≠ Finset.univ := by
    intro huniv
    have hempty : polySupportZMod n f = ∅ :=
      Finset.subset_empty.mp (by simpa [huniv] using hf_sub_Tc)
    exact hf0 ((polySupportZMod_eq_empty_iff hf_deg).mp hempty)
  have happ_gL : polyApparentDist n gL = δ := by
    rw [polyApparentDist_eq_sub_natDegree_of_dvd_X_pow_sub_one hgL_deg hgL_dvd,
      Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  have happ_f : polyApparentDist n f = δ := by
    dsimp [f]; rw [polyApparentDist_polyModXn_X_pow_mul, happ_gL]
  have happ_ε_le : polyApparentDist n ε ≤ δ := by
    rw [← happ_f]
    refine polyApparentDist_le_of_polySupportZMod_subset hf0 hf_deg
      (natDegree_indicatorPoly_lt _) ?_
    rwa [polySupportZMod_indicatorPoly]
  have hδ_le_app_ε : δ ≤ polyApparentDist n ε := by
    dsimp [ε]
    rw [← definingSetBCHBound_eq_polyApparentDist_indicatorPoly]
    exact le_definingSetBCHBound_bchDefiningSet (by dsimp [δ]; omega) hT_ne_univ
  have happ_ε_eq : polyApparentDist n ε = δ := le_antisymm happ_ε_le hδ_le_app_ε
  have hmem_α : idftPoly n α f ∈ Set.range (Polynomial.map (algebraMap F L)) :=
    (mem_range_map_idftPoly_iff_of_isPrimitiveRoot hβ hα f).mp hmem
  set pf := descendPoly F (idftPoly n α f)
  have hpf_map : pf.map (algebraMap F L) = idftPoly n α f := map_descendPoly hmem_α
  have hpf_deg : pf.natDegree < n := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective, hpf_map]
    exact natDegree_idftPoly_lt α f
  have hpf0 : pf ≠ 0 := fun h0 ↦ hf0 (by
    rw [← dftPoly_idftPoly hnL hα hf_deg, ← hpf_map, h0, Polynomial.map_zero, dftPoly_zero])
  have hsub_code : fourierCyclicCode F n α f ≤ bchCode F n α δ b := by
    intro c hc
    rw [mem_bchCode_iff hn hα]
    rw [fourierCyclicCode_def, cyclicCodeOfPoly_def,
      mem_cyclicCodeOfGenPoly_iff_codeDefiningSet_subset hα (mPoly_dvd_X_pow_sub_one n _),
      ← cyclicCodeOfPoly_def, ← fourierCyclicCode_def,
      codeDefiningSet_fourierCyclicCode hnL hα hf_deg hmem_α] at hc
    exact hT_sub_fc.trans hc
  have hcf_mem_f : polyToCodeword n pf ∈ fourierCyclicCode F n α f := by
    rw [fourierCyclicCode_def, cyclicCodeOfPoly_def, mem_cyclicCodeOfGenPoly,
      codewordToPoly_polyToCodeword_of_natDegree_lt hpf_deg]
    exact mPoly_dvd_left n pf
  have hcf_mem_bch : polyToCodeword n pf ∈ bchCode F n α δ b := hsub_code hcf_mem_f
  have hcf0 : polyToCodeword n pf ≠ 0 := fun h0 ↦ hpf0 (by
    rw [← codewordToPoly_polyToCodeword_of_natDegree_lt hpf_deg, h0, map_zero])
  have hwt_pf : hammingNorm (polyToCodeword n pf) = δ := by
    rw [← polyWeight_eq_hammingNorm_polyToCodeword hpf_deg, polyWeight_def,
      ← Polynomial.support_map_of_injective pf (algebraMap F L).injective, ← polyWeight_def,
      ← sub_natDegree_mPoly_dftPoly_eq_polyWeight hnL hα
        (by rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective]),
      hpf_map, dftPoly_idftPoly hnL hα hf_deg]
    dsimp [f]
    rw [mPoly_polyModXn_X_pow_mul, natDegree_mPoly_of_dvd_X_pow_sub_one hgL_dvd,
      Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective]
  have hmin_le_δ : (bchCode F n α δ b : Set (Fin n → F)).hammingMinDist ≤ δ :=
    (Set.hammingMinDist_le_hammingNorm (bchCode F n α δ b).zero_mem hcf_mem_bch hcf0).trans_eq
      hwt_pf
  have hα_at : codeApparentDistAt α (bchCode F n α δ b) = δ := by
    rw [bchCode_def, fourierCyclicCode_def, cyclicCodeOfPoly_def,
      codeApparentDistAt_cyclicCodeOfGenPoly_eq_definingSetBCHBound hα
        (mPoly_dvd_X_pow_sub_one n _),
      ← cyclicCodeOfPoly_def, ← fourierCyclicCode_def, ← bchCode_def,
      codeDefiningSet_bchCode hn hα δ b,
      definingSetBCHBound_eq_polyApparentDist_indicatorPoly (R := L)]
    exact happ_ε_eq
  have hbdd : BddAbove {d : ℕ | ∃ γ : L, IsPrimitiveRoot γ n ∧
      d = codeApparentDistAt γ (bchCode F n α δ b)} :=
    ⟨n, by rintro d ⟨γ, _, rfl⟩; exact codeApparentDistAt_le γ _⟩
  have hδ_le_app : δ ≤ codeApparentDist L (bchCode F n α δ b) :=
    hα_at.symm.trans_le (le_csSup hbdd ⟨α, hα, rfl⟩)
  have happ_le_min : codeApparentDist L (bchCode F n α δ b) ≤
      (bchCode F n α δ b : Set (Fin n → F)).hammingMinDist :=
    codeApparentDist_le_hammingMinDist L hnL _
  have hmax_eq : maxBCHBound L (bchCode F n α δ b) =
      codeApparentDist L (bchCode F n α δ b) := by
    rw [bchCode_def, fourierCyclicCode_def, cyclicCodeOfPoly_def]
    exact maxBCHBound_eq_codeApparentDist L (mPoly_dvd_X_pow_sub_one n _)
  refine ⟨happ_gL.trans happ_ε_eq.symm, by omega, by omega, hsub_code, hcf_mem_bch, ?_⟩
  rw [mem_optimalRoots]
  exact ⟨hα, by omega⟩

/-- **Corollary 28**: for finite fields `F`, `K` inside `L`
(`(n : F) ≠ 0`, `IsPrimitiveRoot α n`), if `h ∈ K[X]` is a monic divisor of `X ^ n - 1` with
`0 < h.natDegree`,
`polyDefiningSet n α (h.map (algebraMap K L)) = cyclotomicCoset (Fintype.card K) j`,
and `g := (X ^ n - 1) /ₘ h` satisfies `(g.map (algebraMap K L)).eval (α ^ j.val) = α ^ t` where
`Nat.gcd j.val (n / Nat.gcd (Fintype.card F - 1) n) ∣ t`, then there exists `b : ZMod n` such that
for `δ := h.natDegree`, the BCH code `C = bchCode F n α δ b` satisfies
`(C : Set (Fin n → F)).hammingMinDist = maxBCHBound L C` and `maxBCHBound L C = h.natDegree`. -/
theorem exists_bchCode_hammingMinDist_eq_maxBCHBound_of_gcd_dvd {F K L : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Field K] [Fintype K] [Field L] [Algebra F L] [Algebra K L]
    {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n) {h : K[X]}
    (hh_monic : h.Monic) (hh_dvd : h ∣ X ^ n - 1) (hh_pos : 0 < h.natDegree) {j : ZMod n}
    (hdef_h : polyDefiningSet n α (h.map (algebraMap K L)) =
      cyclotomicCoset (Fintype.card K) j)
    {t : ℕ} (heval_g : (((X ^ n - 1) /ₘ h).map (algebraMap K L)).eval (α ^ j.val) = α ^ t)
    (hgcd : Nat.gcd j.val (n / Nat.gcd (Fintype.card F - 1) n) ∣ t) :
    ∃ b : ZMod n,
      let C := bchCode F n α h.natDegree b
      (C : Set (Fin n → F)).hammingMinDist = maxBCHBound L C ∧
      maxBCHBound L C = h.natDegree := by
  set g := (X ^ n - 1) /ₘ h
  have hXn_eq : (X ^ n - 1 : K[X]) = h * g := by
    dsimp [g]
    have hmod : (X ^ n - 1 : K[X]) %ₘ h = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hh_monic).mpr hh_dvd
    have hdiv := Polynomial.modByMonic_add_div (X ^ n - 1) h
    rw [hmod, zero_add] at hdiv
    exact hdiv.symm
  have hg_dvd : g ∣ (X ^ n - 1 : K[X]) := ⟨h, by rw [hXn_eq, mul_comm]⟩
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_one hg_dvd
  have hdeg_sum : h.natDegree + g.natDegree = n := by
    have hd := congrArg Polynomial.natDegree hXn_eq
    rw [← C_1, natDegree_X_pow_sub_C, natDegree_mul hh_monic.ne_zero hg0] at hd
    exact hd.symm
  have hg_deg : g.natDegree < n := by omega
  have hδ_eq : n - g.natDegree = h.natDegree := by omega
  let q := Fintype.card F
  let q' := Fintype.card K
  have hm_dvd : (n / Nat.gcd (q - 1) n) ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right (q - 1) n)
  obtain ⟨k, _, hmem_f⟩ : ∃ k < n,
      idftPoly n α (polyModXn n (X ^ k * g.map (algebraMap K L))) ∈
        Set.range (Polynomial.map (algebraMap F L)) := by
    have hcop_step : ∃ k₀ : ℕ, (n / (n / Nat.gcd (q - 1) n)) * (j.val * k₀ + t) ≡ 0 [MOD n] := by
      by_cases hm0 : n / Nat.gcd (q - 1) n = 0
      · exact ⟨0, by simp [hm0, Nat.ModEq]⟩
      · obtain ⟨r, hr⟩ := hgcd
        let m := n / Nat.gcd (q - 1) n
        let d := Nat.gcd j.val m
        have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right j.val (Nat.pos_of_ne_zero hm0)
        have hcop : Nat.Coprime (j.val / d) (m / d) := Nat.coprime_div_gcd_div_gcd hd_pos
        let u : (ZMod (m / d))ˣ := ZMod.unitOfCoprime (j.val / d) hcop
        let k0 : ZMod (m / d) := (↑u⁻¹ : ZMod (m / d)) * (-(r : ZMod (m / d)))
        refine ⟨k0.val, ?_⟩
        have hm_div_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
          (Nat.gcd_dvd_right j.val m)) hd_pos
        have : NeZero (m / d) := ⟨ne_of_gt hm_div_pos⟩
        have hk0_eq : ((j.val / d * k0.val + r : ℕ) : ZMod (m / d)) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime (j.val / d) hcop]
          change (u : ZMod (m / d)) * ((↑u⁻¹ : ZMod (m / d)) * -(r : ZMod (m / d))) +
            (r : ZMod (m / d)) = 0
          rw [← mul_assoc, Units.mul_inv, one_mul, neg_add_cancel]
        obtain ⟨s, hs⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hk0_eq
        have hm_dvd2 : m ∣ (j.val * k0.val + t) := ⟨s, by
          calc j.val * k0.val + t
              = d * (j.val / d * k0.val + r) := by
                rw [mul_add, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left j.val m), hr]
            _ = d * ((m / d) * s) := by rw [hs]
            _ = m * s := by rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right j.val m)]⟩
        obtain ⟨w, hw⟩ := hm_dvd2
        rw [Nat.ModEq, Nat.zero_mod]
        have hprod : (n / m) * (j.val * k0.val + t) = n * w := by
          rw [hw, ← mul_assoc, Nat.div_mul_cancel hm_dvd]
        rw [hprod, Nat.mul_mod_right]
    obtain ⟨k₀, hk₀_mod⟩ := hcop_step
    rw [Nat.div_div_self (Nat.gcd_dvd_right (q - 1) n) (NeZero.ne n)] at hk₀_mod
    have hqm1_dvd : n ∣ (q - 1) * (j.val * k₀ + t) := by
      obtain ⟨c, hc⟩ := Nat.gcd_dvd_left (q - 1) n
      have hmul : (q - 1) * (j.val * k₀ + t) = c * (Nat.gcd (q - 1) n * (j.val * k₀ + t)) := by
        calc (q - 1) * (j.val * k₀ + t)
            = (Nat.gcd (q - 1) n * c) * (j.val * k₀ + t) := by rw [← hc]
          _ = c * (Nat.gcd (q - 1) n * (j.val * k₀ + t)) := by ring
      rw [hmul]
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hk₀_mod) c
    let k := k₀ % n
    refine ⟨k, Nat.mod_lt k₀ (NeZero.pos n), ?_⟩
    set gL := g.map (algebraMap K L)
    set f := polyModXn n (X ^ k * gL)
    rw [mem_range_map_idftPoly_iff_pow_eq hn hα.pow_eq_one f]
    intro m hm
    let z : ZMod n := (m : ZMod n)
    have hz : z.val = m := ZMod.val_natCast_of_lt hm
    have heval_f : ∀ w : ZMod n, f.eval (α ^ w.val) =
        (α ^ w.val) ^ k * gL.eval (α ^ w.val) := fun w ↦ by
      have hdiv := X_pow_mul_eq_X_pow_sub_one_mul_div_add_polyModXn n k gL
      have hev := congrArg (Polynomial.eval (α ^ w.val)) hdiv
      have hroot : (X ^ n - 1 : L[X]).eval (α ^ w.val) = 0 := by
        rw [eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one,
          one_pow, sub_self]
      rw [eval_mul, eval_pow, eval_X, eval_add, eval_mul, hroot, zero_mul, zero_add] at hev
      exact hev.symm
    have hpow_k : (α ^ j.val) ^ k = (α ^ j.val) ^ k₀ := by
      have hpow1 : (α ^ j.val) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow]
      conv_rhs =>
        rw [show k₀ = k₀ % n + n * (k₀ / n) from (Nat.mod_add_div k₀ n).symm,
          pow_add, pow_mul, hpow1, one_pow, mul_one]
    have hj_pow : (f.eval (α ^ j.val)) ^ q = f.eval (α ^ j.val) := by
      rw [heval_f j, hpow_k, heval_g, ← pow_mul, ← pow_add]
      obtain ⟨r, hr⟩ := hqm1_dvd
      have hq_pos : 1 ≤ q := Fintype.card_pos
      have hq_split : q * (j.val * k₀ + t) = (j.val * k₀ + t) + (q - 1) * (j.val * k₀ + t) := by
        zify [hq_pos]; ring
      rw [← pow_mul, mul_comm (j.val * k₀ + t) q, hq_split, pow_add, hr, pow_mul, hα.pow_eq_one,
        one_pow, mul_one]
    rw [← hz]
    by_cases hmem_h : z ∈ polyDefiningSet n α (h.map (algebraMap K L))
    · rw [hdef_h, mem_cyclotomicCoset] at hmem_h
      obtain ⟨a, _, hza⟩ := hmem_h
      have hcast : (((q' ^ a * j.val : ℕ)) : ZMod n) = z := by
        rw [← hza]; push_cast; rw [ZMod.natCast_zmod_val]
      have hpow_z : α ^ z.val = (α ^ j.val) ^ (q' ^ a) := by
        rw [← hcast, ZMod.val_natCast, mul_comm (q' ^ a) j.val]
        conv_rhs =>
          rw [← pow_mul, show j.val * q' ^ a = (j.val * q' ^ a) % n + n * ((j.val * q' ^ a) / n)
            from (Nat.mod_add_div _ _).symm,
            pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one]
      have hf_K : ∃ fk : K[X], fk.map (algebraMap K L) = f :=
        ⟨polyModXn n (X ^ k * g), by
          dsimp [f, gL]
          rw [polyModXn_def, polyModXn_def]
          have hmon : (X ^ n - 1 : K[X]).Monic := by
            simpa only [C_1] using monic_X_pow_sub_C (1 : K) (NeZero.ne n)
          have hmap := Polynomial.map_modByMonic (algebraMap K L) hmon (p := X ^ k * g)
          rw [hmap]; simp⟩
      obtain ⟨fk, hfk⟩ := hf_K
      have hiter : ∀ b : ℕ, ∀ x : L,
          (fk.map (algebraMap K L)).eval (x ^ (q' ^ b)) =
            ((fk.map (algebraMap K L)).eval x) ^ (q' ^ b) := fun b ↦ by
        induction b with
        | zero => intro x; simp
        | succ b ih =>
          intro x
          rw [pow_succ', pow_mul, ih (x ^ q'), eval_map_pow_card, ← pow_mul]
      rw [← hfk, hpow_z, hiter a (α ^ j.val), hfk, ← pow_mul, mul_comm (q' ^ a) q, pow_mul,
        hj_pow]
    · have hprod_z : ((X ^ n - 1 : K[X]).map (algebraMap K L)).eval (α ^ z.val) = 0 := by
        simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
          eval_sub, eval_pow, eval_X, eval_one]
        rw [← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow, sub_self]
      rw [hXn_eq, Polynomial.map_mul, eval_mul] at hprod_z
      have hhz : (h.map (algebraMap K L)).eval (α ^ z.val) ≠ 0 := by
        rwa [mem_polyDefiningSet] at hmem_h
      have hgz : gL.eval (α ^ z.val) = 0 := (mul_eq_zero.mp hprod_z).resolve_left hhz
      rw [heval_f z, hgz, mul_zero, zero_pow Fintype.card_ne_zero]
  have hthm := bchCode_hammingMinDist_eq_maxBCHBound_of_idftPoly_mem_range hn hα hα hg_deg hg_dvd
    k hmem_f
  refine ⟨((g.natDegree + k + 1 : ℕ) : ZMod n), ?_⟩
  dsimp only at hthm ⊢
  rw [← hδ_eq]
  exact ⟨hthm.2.1, hthm.2.2.1⟩

end Theorem24AndCorollary28

/-! ### Theorem 26: repaired narrow-sense theorem and counterexample -/

noncomputable section ClassicalTheorem26

/-- Power-sum vanishing over the nonzero elements of a finite subtraction-closed subset `S ⊆ L`
containing `0`: for every `j` with `1 ≤ j` and `j < S.card - 1`,
`∑ x ∈ S.erase 0, x ^ j = 0`. -/
theorem sum_pow_erase_zero_eq_zero_of_sub_closed {L : Type*} [Field L] [DecidableEq L]
    {S : Finset L} (h0 : (0 : L) ∈ S) (hsub : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S) {j : ℕ}
    (hj1 : 1 ≤ j) (hj_lt : j < S.card - 1) :
    ∑ x ∈ S.erase 0, x ^ j = 0 := by
  let ι := {x : L // x ∈ S}
  have hα : Function.Injective (fun i : ι ↦ (i : L)) := Subtype.val_injective
  have hcard_ι : Fintype.card ι = S.card := Fintype.card_coe S
  have hprod_eq : ∀ i : ι,
      (grsNodalUnit hα i : L) = ∏ w ∈ S.erase 0, w⁻¹ := fun i ↦ by
    rw [coe_grsNodalUnit hα i]
    have hbij1 : ∏ k ∈ (Finset.univ : Finset ι).erase i, ((i : L) - (k : L))⁻¹ =
        ∏ y ∈ S.erase (i : L), ((i : L) - y)⁻¹ := by
      refine Finset.prod_bij (fun k _ ↦ (k : L))
        (fun k hk ↦ Finset.mem_erase.mpr
          ⟨Subtype.ext_iff.not.mp (Finset.mem_erase.mp hk).1, k.2⟩)
        (fun a _ b _ hab ↦ Subtype.ext hab)
        (fun y hy ↦ ⟨⟨y, (Finset.mem_erase.mp hy).2⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (congrArg Subtype.val h),
            Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij1]
    refine Finset.prod_bij (fun y _ ↦ (i : L) - y)
      (fun y hy ↦ Finset.mem_erase.mpr
        ⟨sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm,
          hsub i.1 i.2 y (Finset.mem_erase.mp hy).2⟩)
      (fun a _ b _ hab ↦ sub_right_injective hab)
      (fun w hw ↦ ⟨(i : L) - w, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hw).1 (sub_eq_self.mp h),
          hsub i.1 i.2 w (Finset.mem_erase.mp hw).2⟩, sub_sub_cancel _ _⟩)
      (fun _ _ ↦ rfl)
  let i0 : ι := ⟨0, h0⟩
  have hc0_ne : (grsNodalUnit hα i0 : L) ≠ 0 := (grsNodalUnit hα i0).ne_zero
  have hdeg : (X ^ j : L[X]).degree < ↑(Fintype.card ι - 1) := by
    rw [degree_X_pow, hcard_ι]
    exact WithBot.coe_lt_coe.mpr hj_lt
  have hvan := sum_grsNodalUnit_mul_eval_eq_zero hα hdeg
  have hsum_coe : ∑ i : ι, (grsNodalUnit hα i : L) * (X ^ j : L[X]).eval (i : L) =
      (grsNodalUnit hα i0 : L) * ∑ x ∈ S, x ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hprod_eq i, hprod_eq i0, eval_pow, eval_X]
  rw [hsum_coe] at hvan
  have hsum_S : ∑ x ∈ S, x ^ j = 0 := (mul_eq_zero.mp hvan).resolve_left hc0_ne
  rw [← Finset.insert_erase h0, Finset.sum_insert (Finset.notMem_erase 0 S),
    zero_pow (by omega), zero_add] at hsum_S
  exact hsum_S

/-- **Theorem 26**, repaired narrow-sense classical theorem:
let `F` and `L` be finite fields with `[Algebra F L]`, `(n : F) ≠ 0`, `IsPrimitiveRoot α n`, and
`n = Fintype.card L - 1` (i.e. $n = q^m - 1$ where $|L| = q^m$). For any $F$-subspace (or additive
subgroup) $V : \mathrm{AddSubgroup}\,L$ with $1 \le \delta := \mathrm{Fintype.card}\,V - 1 \le n$
(e.g. $|V| = q^h$ with $1 \le h \le m$, $\delta = q^h - 1$), the narrow-sense BCH code
$C = B_q(\alpha, \delta, 1) = \mathrm{bchCode}\,F\,n\,\alpha\,\delta\,1$ satisfies
`(C : Set (Fin n → F)).hammingMinDist = maxBCHBound L C` and `maxBCHBound L C = δ`. -/
theorem hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_pow_sub_one {F L : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Field L] [Fintype L] [Algebra F L] {n : ℕ}
    [NeZero n] (hn : (n : F) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n)
    (hcard_L : Fintype.card L = n + 1) (V : AddSubgroup L) [Fintype V]
    (hδ_ge : 1 ≤ Fintype.card V - 1) (hδ_le : Fintype.card V - 1 ≤ n) :
    let δ := Fintype.card V - 1
    let C := bchCode F n α δ 1
    (C : Set (Fin n → F)).hammingMinDist = maxBCHBound L C ∧
    maxBCHBound L C = δ := by
  classical
  intro δ C
  have hnL : (n : L) ≠ 0 := by
    rw [← map_natCast (algebraMap F L) n]; exact (map_ne_zero (algebraMap F L)).mpr hn
  let S : Finset L := Finset.univ.filter (· ∈ V)
  have hS_card : S.card = Fintype.card V := by
    rw [Fintype.card_of_subtype S
      (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))]
  have h0_S : (0 : L) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.zero_mem⟩
  have hsub_S : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S := fun x hx y hy ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      V.sub_mem (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2⟩
  have hS_erase_card : (S.erase 0).card = δ := by
    rw [Finset.card_erase_of_mem h0_S, hS_card]
  have hpow_surj : Finset.univ.image (fun i : Fin n ↦ α ^ (i : ℕ)) =
      (Finset.univ : Finset L).erase 0 := by
    have hinj : Function.Injective (fun i : Fin n ↦ α ^ (i : ℕ)) := fun a b hab ↦
      Fin.ext (hα.pow_inj a.2 b.2 hab)
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr
        ⟨pow_ne_zero (i : ℕ) (hα.ne_zero (NeZero.ne n)), Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard_L,
        Nat.add_sub_cancel, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ α ^ (i : ℕ) ∈ S.erase 0
  have hI_bij : I.image (fun i : Fin n ↦ α ^ (i : ℕ)) = S.erase 0 := by
    ext x
    rw [Finset.mem_image]
    refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ (Finset.mem_filter.mp hi).2, fun hx ↦ ?_⟩
    have hx_ne0 : x ∈ (Finset.univ : Finset L).erase 0 :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    rw [← hpow_surj, Finset.mem_image] at hx_ne0
    obtain ⟨i, _, rfl⟩ := hx_ne0
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩, rfl⟩
  have hinj_pow : Function.Injective (fun i : Fin n ↦ α ^ (i : ℕ)) := fun a b hab ↦
    Fin.ext (hα.pow_inj a.2 b.2 hab)
  have hI_card : I.card = δ := by
    rw [← hS_erase_card, ← hI_bij, Finset.card_image_of_injective _ hinj_pow]
  let c : Fin n → F := fun i ↦ if i ∈ I then 1 else 0
  have hc_norm : hammingNorm c = δ := by
    rw [← hI_card, hammingNorm]
    congr 1; ext i
    simp [c]
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have : hammingNorm c = 0 := by rw [h0, hammingNorm_zero]
    omega
  have hc_eval : ∀ j : ℕ, 1 ≤ j → j < δ →
      ((codewordToPoly c).map (algebraMap F L)).eval (α ^ j) = 0 := fun j hj1 hj_lt ↦ by
    have hdeg_c : ((codewordToPoly c).map (algebraMap F L)).natDegree < n := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective]
      exact natDegree_codewordToPoly_lt c
    rw [Polynomial.eval_eq_sum_range' hdeg_c, ← Fin.sum_univ_eq_sum_range]
    have hsum_I : ∑ i : Fin n, ((codewordToPoly c).map (algebraMap F L)).coeff (i : ℕ) *
        (α ^ j) ^ (i : ℕ) = ∑ i ∈ I, (α ^ (i : ℕ)) ^ j := by
      rw [← Finset.sum_subset (Finset.subset_univ I)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Polynomial.coeff_map, coeff_codewordToPoly]
        simp only [c, hi, ↓reduceIte, map_one, one_mul, ← pow_mul, mul_comm j (i : ℕ)]
      · intro i _ hi
        rw [Polynomial.coeff_map, coeff_codewordToPoly]
        simp [c, hi]
    rw [hsum_I,
      ← Finset.sum_image (f := fun x : L ↦ x ^ j) (fun a _ b _ hab ↦ hinj_pow hab), hI_bij]
    exact sum_pow_erase_zero_eq_zero_of_sub_closed h0_S hsub_S hj1 (by rwa [hS_card])
  have hc_mem : c ∈ C := by
    rw [mem_bchCode_iff hn hα]
    have hcoset := isUnionOfCyclotomicCosets_polyDefiningSet_map hα.pow_eq_one (codewordToPoly c)
    intro z hz
    obtain ⟨t, ht, hzt⟩ := mem_bchDefiningSet.mp hz
    have h1t : (1 : ZMod n) + (t : ZMod n) ∈
        polyDefiningSet n α ((codewordToPoly c).map (algebraMap F L)) := by
      rw [mem_polyDefiningSet]
      have hcast : ((1 + t : ℕ) : ZMod n) = (1 : ZMod n) + (t : ZMod n) := by push_cast; rfl
      have hlt : 1 + t < n := by omega
      rw [← hcast, ZMod.val_natCast_of_lt hlt]
      exact hc_eval (1 + t) (by omega) (by omega)
    exact hcoset _ h1t z hzt
  have hmin_le : (C : Set (Fin n → F)).hammingMinDist ≤ δ := by
    rw [← hc_norm]
    exact Set.hammingMinDist_le_hammingNorm C.zero_mem hc_mem hc0
  have h0_notMem : (0 : ZMod n) ∉ bchDefiningSet (Fintype.card F) δ 1 := by
    intro h0_mem
    obtain ⟨t, ht, h0t⟩ := mem_bchDefiningSet.mp h0_mem
    obtain ⟨k, hk_eq⟩ := mem_cyclotomicCoset_iff_exists_pow.mp h0t
    let uq : (ZMod n)ˣ := ZMod.unitOfCoprime (Fintype.card F) (coprime_card_of_natCast_ne_zero hn)
    have huq : (uq : ZMod n) = (Fintype.card F : ZMod n) :=
      ZMod.coe_unitOfCoprime (Fintype.card F) (coprime_card_of_natCast_ne_zero hn)
    rw [← huq, ← Units.val_pow_eq_pow_val] at hk_eq
    have h1t_eq0 : (1 : ZMod n) + (t : ZMod n) = 0 :=
      (Units.mul_right_eq_zero (uq ^ k)).mp hk_eq
    have hcast : ((1 + t : ℕ) : ZMod n) = 0 := by push_cast; exact h1t_eq0
    have hlt : 1 + t < n := by omega
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    omega
  have hne_univ : bchDefiningSet (Fintype.card F) δ 1 ≠ Finset.univ := fun huniv ↦
    h0_notMem (huniv ▸ Finset.mem_univ 0)
  have hδ_le_bch : δ ≤ definingSetBCHBound (bchDefiningSet (Fintype.card F) δ 1) :=
    le_definingSetBCHBound_bchDefiningSet (by omega) hne_univ
  have hδ_le_at : δ ≤ codeApparentDistAt α C := by
    dsimp [C]
    rw [bchCode_def, fourierCyclicCode_def, cyclicCodeOfPoly_def,
      codeApparentDistAt_cyclicCodeOfGenPoly_eq_definingSetBCHBound hα
        (mPoly_dvd_X_pow_sub_one n _),
      ← cyclicCodeOfPoly_def, ← fourierCyclicCode_def, ← bchCode_def,
      codeDefiningSet_bchCode hn hα δ 1]
    exact hδ_le_bch
  have hbdd : BddAbove {d : ℕ | ∃ γ : L, IsPrimitiveRoot γ n ∧ d = codeApparentDistAt γ C} :=
    ⟨n, by rintro d ⟨γ, _, rfl⟩; exact codeApparentDistAt_le γ C⟩
  have hat_le_app : codeApparentDistAt α C ≤ codeApparentDist L C :=
    le_csSup hbdd ⟨α, hα, rfl⟩
  have happ_le_min : codeApparentDist L C ≤ (C : Set (Fin n → F)).hammingMinDist :=
    codeApparentDist_le_hammingMinDist L hnL C
  have hmax_eq : maxBCHBound L C = codeApparentDist L C := by
    dsimp [C]
    rw [bchCode_def, fourierCyclicCode_def, cyclicCodeOfPoly_def]
    exact maxBCHBound_eq_codeApparentDist L (mPoly_dvd_X_pow_sub_one n _)
  exact ⟨by omega, by omega⟩

/-- Companion **Theorem 26**: for finite fields `F` and `L` with
`|L| = |F| ^ m`, length `n = |F| ^ m - 1` (`(n : F) ≠ 0`, `IsPrimitiveRoot α n`), and `h ≤ m`,
the narrow-sense BCH code `C = bchCode F n α (|F| ^ h - 1) 1` satisfies
`(C : Set (Fin n → F)).hammingMinDist = maxBCHBound L C` (and `maxBCHBound L C = |F| ^ h - 1`
when `1 ≤ h`). -/
theorem hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_field_pow_sub_one {F L : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Field L] [Fintype L] [Algebra F L] {h m n : ℕ} [NeZero n]
    (hm : h ≤ m) (hcard_L : Fintype.card L = (Fintype.card F) ^ m)
    (hn_eq : n = (Fintype.card F) ^ m - 1) (hn : (n : F) ≠ 0) {α : L}
    (hα : IsPrimitiveRoot α n) :
    let δ := (Fintype.card F) ^ h - 1
    let C := bchCode F n α δ 1
    (C : Set (Fin n → F)).hammingMinDist = maxBCHBound L C ∧
    (1 ≤ h → maxBCHBound L C = δ) := by
  classical
  intro δ C
  have hq_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hn_pos : 0 < n := NeZero.pos n
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    simp at hn_eq
    omega
  have hpow_m_ge1 : 1 ≤ (Fintype.card F) ^ m := Nat.one_le_pow m _ (by omega)
  have hcard_L' : Fintype.card L = n + 1 := by omega
  rcases Nat.eq_zero_or_pos h with rfl | hh1
  · have hδ0 : δ = 0 := by simp [δ]
    have hnL : (n : L) ≠ 0 := by
      rw [← map_natCast (algebraMap F L) n]; exact (map_ne_zero (algebraMap F L)).mpr hn
    have hdef_empty : codeDefiningSet α C = ∅ := by
      dsimp [C]; rw [codeDefiningSet_bchCode hn hα, hδ0, bchDefiningSet_def]; simp
    have hmem_all : ∀ c : Fin n → F, c ∈ C := fun c ↦ by
      dsimp [C]; rw [mem_bchCode_iff hn hα, hδ0, bchDefiningSet_def]; simp
    have hdef_all : ∀ β : L, IsPrimitiveRoot β n → codeDefiningSet β C = ∅ := fun β hβ ↦ by
      ext z
      simp only [Finset.notMem_empty, iff_false, mem_codeDefiningSet, not_forall]
      let e₀ : Fin n → F := fun j ↦ if (j : ℕ) = 0 then 1 else 0
      refine ⟨e₀, hmem_all e₀, ?_⟩
      have he₀_poly : codewordToPoly e₀ = 1 := by
        ext k
        by_cases hk0 : k = 0
        · subst hk0
          rw [coeff_codewordToPoly e₀ ⟨0, hn_pos⟩, Polynomial.coeff_one]
        · by_cases hkn : k < n
          · rw [coeff_codewordToPoly e₀ ⟨k, hkn⟩, Polynomial.coeff_one]
          · rw [coeff_eq_zero_of_natDegree_lt
              ((natDegree_codewordToPoly_lt e₀).trans_le (Nat.not_lt.mp hkn)),
              Polynomial.coeff_one]
            simp [hk0]
      simp [he₀_poly]
    have hbch_empty : definingSetBCHBound (∅ : Finset (ZMod n)) = 1 :=
      definingSetBCHBound_eq_of_run hn_pos 0 0
        ⟨Finset.notMem_empty 0, fun _ hj ↦ by simp at hj,
          fun _ hb ↦ absurd hb (Finset.notMem_empty _)⟩
    have hmax1 : maxBCHBound L C = 1 := by
      rw [maxBCHBound_def]
      have hset : {d : ℕ | ∃ β : L, IsPrimitiveRoot β n ∧
          d = definingSetBCHBound (codeDefiningSet β C)} = {1} := by
        ext d
        refine ⟨?_, fun hd ↦ ⟨α, hα, by rw [hd, hdef_all α hα, hbch_empty]⟩⟩
        rintro ⟨β, hβ, rfl⟩
        rw [hdef_all β hβ, hbch_empty]
        rfl
      rw [hset, csSup_singleton]
    have h1_le_min : 1 ≤ (C : Set (Fin n → F)).hammingMinDist := by
      have hmax_eq : maxBCHBound L C = codeApparentDist L C := by
        dsimp [C]; rw [bchCode_def, fourierCyclicCode_def, cyclicCodeOfPoly_def]
        exact maxBCHBound_eq_codeApparentDist L (mPoly_dvd_X_pow_sub_one n _)
      rw [← hmax1, hmax_eq]
      exact codeApparentDist_le_hammingMinDist L hnL C
    have hmin_le_1 : (C : Set (Fin n → F)).hammingMinDist ≤ 1 := by
      let e₀ : Fin n → F := fun j ↦ if (j : ℕ) = 0 then 1 else 0
      have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
        have := congrFun h0 ⟨0, hn_pos⟩
        simp [e₀] at this
      have he₀_norm : hammingNorm e₀ = 1 := by
        rw [hammingNorm]
        have hf : Finset.univ.filter (fun j : Fin n ↦ e₀ j ≠ 0) = {⟨0, hn_pos⟩} := by
          ext j
          rw [Finset.mem_filter, Finset.mem_singleton]
          refine ⟨fun h ↦ Fin.ext ?_, fun h ↦ ⟨Finset.mem_univ _, by simp [h, e₀]⟩⟩
          by_contra hne
          have hne0 : (j : ℕ) ≠ 0 := hne
          exact h.2 (ite_eq_right_iff.mpr fun hj ↦ absurd hj hne0)
        rw [hf, Finset.card_singleton]
      rw [← he₀_norm]
      exact Set.hammingMinDist_le_hammingNorm C.zero_mem (hmem_all e₀) he₀_ne
    exact ⟨by omega, fun h1 ↦ by omega⟩
  · have hpow_card : Fintype.card L = (Fintype.card F) ^ Module.finrank F L :=
      Module.card_eq_pow_finrank
    have hm_eq : Module.finrank F L = m :=
      Nat.pow_right_injective hq_gt1 (hpow_card.symm.trans hcard_L)
    have hh_le : h ≤ Module.finrank F L := hm_eq ▸ hm
    let B := Module.finBasis F L
    let emb : Fin h → Fin (Module.finrank F L) := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hh_le⟩
    have hemb : Function.Injective emb := fun a b hab ↦ Fin.ext (Fin.mk.inj hab)
    let f : Fin h → L := B ∘ emb
    have hf_lin : LinearIndependent F f := B.linearIndependent.comp emb hemb
    let V : Submodule F L := Submodule.span F (Set.range f)
    have hV_dim : Module.finrank F V = h := by
      rw [finrank_span_eq_card hf_lin, Fintype.card_fin]
    have hV_card : Fintype.card V = (Fintype.card F) ^ h := by
      rw [Module.card_eq_pow_finrank (K := F) (V := V), hV_dim]
    have hV_add_card : Fintype.card V.toAddSubgroup = (Fintype.card F) ^ h := hV_card
    have hpow_ge2 : 2 ≤ (Fintype.card F) ^ h :=
      (show 2 ≤ Fintype.card F from hq_gt1).trans (Nat.le_self_pow hh1.ne' _)
    have hpow_le : (Fintype.card F) ^ h ≤ (Fintype.card F) ^ m :=
      Nat.pow_le_pow_right (by omega) hm
    have hres := hammingMinDist_eq_maxBCHBound_narrowSense_bchCode_pow_sub_one hn hα hcard_L'
      V.toAddSubgroup (by rw [hV_add_card]; omega) (by rw [hV_add_card]; omega)
    dsimp only at hres
    rw [hV_add_card] at hres
    exact ⟨hres.1, fun _ ↦ hres.2⟩

/-- **Counterexample to broad-sense Theorem 26** for $b \neq 1$:
for $q = 2$, $m = 4$ ($n = 2^4 - 1 = 15$), $h = 2$ ($\delta = 2^2 - 1 = 3$), and
$b = 5 \in \mathrm{ZMod}\,15$, for any extension field `L` of `ZMod 2` containing a primitive 15-th
root of unity `α`, the broad-sense BCH code `C = bchCode (ZMod 2) 15 α 3 5` ($B_2(\alpha, 3, 5)$)
satisfies `maxBCHBound L C = 3` and `(C : Set (Fin 15 → ZMod 2)).hammingMinDist = 4`, so
`(C : Set (Fin 15 → ZMod 2)).hammingMinDist ≠ maxBCHBound L C`. -/
theorem bchCode_fifteen_three_five_maxBCHBound_ne_hammingMinDist {L : Type*} [Field L]
    [Algebra (ZMod 2) L] {α : L} (hα : IsPrimitiveRoot α 15) :
    let C := bchCode (ZMod 2) 15 α 3 5
    maxBCHBound L C = 3 ∧
    (C : Set (Fin 15 → ZMod 2)).hammingMinDist = 4 ∧
    (C : Set (Fin 15 → ZMod 2)).hammingMinDist ≠ maxBCHBound L C := by
  intro C
  have hn : ((15 : ℕ) : ZMod 2) ≠ 0 := by decide
  have hnL : ((15 : ℕ) : L) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod 2) L) 15]
    exact (map_ne_zero (algebraMap (ZMod 2) L)).mpr hn
  have hchar2 : ∀ x : L, x + x = 0 := fun x ↦ by
    have h2 : (algebraMap (ZMod 2) L) (1 + 1) = 0 := by
      have : (1 + 1 : ZMod 2) = 0 := by decide
      rw [this, map_zero]
    rw [map_add, map_one] at h2
    calc x + x = (1 + 1 : L) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have h2x : ∀ y : L, 2 * y = 0 := fun y ↦ by rw [two_mul]; exact hchar2 y
  have hcard_F : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hD_eq : bchDefiningSet (Fintype.card (ZMod 2)) 3 (5 : ZMod 15) = {3, 5, 6, 9, 10, 12} := by
    rw [hcard_F]; decide
  have hD_α : codeDefiningSet α C = {3, 5, 6, 9, 10, 12} := by
    dsimp [C]; rw [codeDefiningSet_bchCode hn hα 3 5, hD_eq]
  have hscale_D : ∀ m : ZMod 15, Nat.Coprime m.val 15 →
      ({3, 5, 6, 9, 10, 12} : Finset (ZMod 15)).image (m * ·) = {3, 5, 6, 9, 10, 12} := by
    decide
  have hbch_D : definingSetBCHBound ({3, 5, 6, 9, 10, 12} : Finset (ZMod 15)) = 3 := by
    rw [definingSetBCHBound_eq_supportApparentDist_compl]; decide
  have hmax_BCH : maxBCHBound L C = 3 := by
    rw [maxBCHBound_def]
    have hset : {d : ℕ | ∃ β : L, IsPrimitiveRoot β 15 ∧
        d = definingSetBCHBound (codeDefiningSet β C)} = {3} := by
      ext d
      change (∃ β : L, IsPrimitiveRoot β 15 ∧ d = definingSetBCHBound (codeDefiningSet β C)) ↔ d = 3
      refine ⟨fun ⟨β, hβ, hd⟩ ↦ ?_, fun hd ↦ ⟨α, hα, by rw [hd, hD_α, hbch_D]⟩⟩
      rw [hd]
      obtain ⟨k, hk, hβk⟩ := hβ.eq_pow_of_pow_eq_one hα.pow_eq_one
      let m : ZMod 15 := (k : ZMod 15)
      have hm_val : m.val = k := ZMod.val_natCast_of_lt hk
      have hm_cop : Nat.Coprime m.val 15 := by
        rw [hm_val]; exact (hβ.pow_iff_coprime (by decide) k).mp (hβk ▸ hα)
      have hβm : β ^ m.val = α := by rw [hm_val, hβk]
      rw [codeDefiningSet_of_pow_eq hβ.pow_eq_one hm_cop hβm C, hD_α,
        hscale_D m hm_cop, hbch_D]
    rw [hset, csSup_singleton]
  -- Step 1: Exhibit the weight-4 codeword `c₄` with support `{0, 3, 5, 8}`
  -- (`1 + X^3 + X^5 + X^8 = (1 + X^2)(1 + X + X^2)(1 + X + X^2 + X^3 + X^4)`).
  let c₄ : Fin 15 → ZMod 2 := fun i ↦
    if (i : ℕ) = 0 ∨ (i : ℕ) = 3 ∨ (i : ℕ) = 5 ∨ (i : ℕ) = 8 then 1 else 0
  have hc₄_norm : hammingNorm c₄ = 4 := by decide
  have hc₄_ne0 : c₄ ≠ 0 := by decide
  have hc₄_poly : ∀ x : L,
      ((codewordToPoly c₄).map (algebraMap (ZMod 2) L)).eval x =
        1 + x ^ 3 + x ^ 5 + x ^ 8 := fun x ↦ by
    have hdeg4 : ((codewordToPoly c₄).map (algebraMap (ZMod 2) L)).natDegree < 15 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
      exact natDegree_codewordToPoly_lt c₄
    rw [Polynomial.eval_eq_sum_range' hdeg4]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Polynomial.coeff_map, zero_add]
    have h0 : (codewordToPoly c₄).coeff 0 = 1 := coeff_codewordToPoly c₄ ⟨0, by decide⟩
    have h1 : (codewordToPoly c₄).coeff 1 = 0 := coeff_codewordToPoly c₄ ⟨1, by decide⟩
    have h2 : (codewordToPoly c₄).coeff 2 = 0 := coeff_codewordToPoly c₄ ⟨2, by decide⟩
    have h3 : (codewordToPoly c₄).coeff 3 = 1 := coeff_codewordToPoly c₄ ⟨3, by decide⟩
    have h4 : (codewordToPoly c₄).coeff 4 = 0 := coeff_codewordToPoly c₄ ⟨4, by decide⟩
    have h5 : (codewordToPoly c₄).coeff 5 = 1 := coeff_codewordToPoly c₄ ⟨5, by decide⟩
    have h6 : (codewordToPoly c₄).coeff 6 = 0 := coeff_codewordToPoly c₄ ⟨6, by decide⟩
    have h7 : (codewordToPoly c₄).coeff 7 = 0 := coeff_codewordToPoly c₄ ⟨7, by decide⟩
    have h8 : (codewordToPoly c₄).coeff 8 = 1 := coeff_codewordToPoly c₄ ⟨8, by decide⟩
    have h9 : (codewordToPoly c₄).coeff 9 = 0 := coeff_codewordToPoly c₄ ⟨9, by decide⟩
    have h10 : (codewordToPoly c₄).coeff 10 = 0 := coeff_codewordToPoly c₄ ⟨10, by decide⟩
    have h11 : (codewordToPoly c₄).coeff 11 = 0 := coeff_codewordToPoly c₄ ⟨11, by decide⟩
    have h12 : (codewordToPoly c₄).coeff 12 = 0 := coeff_codewordToPoly c₄ ⟨12, by decide⟩
    have h13 : (codewordToPoly c₄).coeff 13 = 0 := coeff_codewordToPoly c₄ ⟨13, by decide⟩
    have h14 : (codewordToPoly c₄).coeff 14 = 0 := coeff_codewordToPoly c₄ ⟨14, by decide⟩
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
    simp only [map_zero, map_one, zero_mul, one_mul, add_zero, pow_zero]
  have hfactor : ∀ x : L,
      (x - 1) * (1 + x + x ^ 2) = x ^ 3 - 1 ∧
      (x - 1) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4) = x ^ 5 - 1 ∧
      1 + x ^ 3 + x ^ 5 + x ^ 8 =
        (1 + x ^ 2) * (1 + x + x ^ 2) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4) := fun x ↦ by
    refine ⟨by ring, by ring, ?_⟩
    calc 1 + x ^ 3 + x ^ 5 + x ^ 8
        = (1 + x ^ 2) * (1 + x + x ^ 2) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4) -
            2 * (x + 2 * x ^ 2 + 2 * x ^ 3 + 3 * x ^ 4 + 2 * x ^ 5 + 2 * x ^ 6 + x ^ 7) := by ring
      _ = (1 + x ^ 2) * (1 + x + x ^ 2) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4) := by
          rw [h2x _]; ring
  have hc₄_mem : c₄ ∈ C := by
    rw [mem_bchCode_iff hn hα, hD_eq]
    intro z hz
    rw [mem_polyDefiningSet, hc₄_poly, (hfactor (α ^ z.val)).2.2]
    have hzv_all : ∀ w : ZMod 15, w ∈ ({3, 5, 6, 9, 10, 12} : Finset (ZMod 15)) →
        w.val = 3 ∨ w.val = 5 ∨ w.val = 6 ∨ w.val = 9 ∨ w.val = 10 ∨ w.val = 12 := by decide
    have hzv := hzv_all z hz
    have hne1 : α ^ z.val - 1 ≠ 0 := by
      intro hsub0
      have hpow1 : α ^ z.val = α ^ 0 := by rw [pow_zero]; exact sub_eq_zero.mp hsub0
      have hv0 : z.val = 0 := hα.pow_inj z.val_lt (by decide) hpow1
      omega
    rcases hzv with h3 | h5 | h6 | h9 | h10 | h12
    · apply mul_eq_zero_of_right
      refine (mul_eq_zero.mp ?_).resolve_left hne1
      rw [(hfactor (α ^ z.val)).2.1, h3, ← pow_mul, hα.pow_eq_one, sub_self]
    · apply mul_eq_zero_of_left; apply mul_eq_zero_of_right
      refine (mul_eq_zero.mp ?_).resolve_left hne1
      rw [(hfactor (α ^ z.val)).1, h5, ← pow_mul, hα.pow_eq_one, sub_self]
    · apply mul_eq_zero_of_right
      refine (mul_eq_zero.mp ?_).resolve_left hne1
      rw [(hfactor (α ^ z.val)).2.1, h6, ← pow_mul,
        show 6 * 5 = 15 * 2 by rfl, pow_mul, hα.pow_eq_one, one_pow, sub_self]
    · apply mul_eq_zero_of_right
      refine (mul_eq_zero.mp ?_).resolve_left hne1
      rw [(hfactor (α ^ z.val)).2.1, h9, ← pow_mul,
        show 9 * 5 = 15 * 3 by rfl, pow_mul, hα.pow_eq_one, one_pow, sub_self]
    · apply mul_eq_zero_of_left; apply mul_eq_zero_of_right
      refine (mul_eq_zero.mp ?_).resolve_left hne1
      rw [(hfactor (α ^ z.val)).1, h10, ← pow_mul,
        show 10 * 3 = 15 * 2 by rfl, pow_mul, hα.pow_eq_one, one_pow, sub_self]
    · apply mul_eq_zero_of_right
      refine (mul_eq_zero.mp ?_).resolve_left hne1
      rw [(hfactor (α ^ z.val)).2.1, h12, ← pow_mul,
        show 12 * 5 = 15 * 4 by rfl, pow_mul, hα.pow_eq_one, one_pow, sub_self]
  have hmin_le4 : (C : Set (Fin 15 → ZMod 2)).hammingMinDist ≤ 4 := by
    rw [← hc₄_norm]
    exact Set.hammingMinDist_le_hammingNorm C.zero_mem hc₄_mem hc₄_ne0
  -- Step 2: Every nonzero codeword in `C` has weight ≥ 4.
  have h3_le_min : 3 ≤ (C : Set (Fin 15 → ZMod 2)).hammingMinDist := by
    rw [← hmax_BCH]
    have hmax_eq : maxBCHBound L C = codeApparentDist L C := by
      dsimp [C]; rw [bchCode_def, fourierCyclicCode_def, cyclicCodeOfPoly_def]
      exact maxBCHBound_eq_codeApparentDist L (mPoly_dvd_X_pow_sub_one 15 _)
    rw [hmax_eq]
    exact codeApparentDist_le_hammingMinDist L hnL C
  -- Rule out weight 3 via the 5-th root Fourier projection over the 5 residue classes mod 5:
  have hno_wt3 : ∀ c ∈ C, hammingNorm c ≠ 3 := fun c hc hc_wt3 ↦ by
    have hroot_c : ∀ z ∈ ({3, 5, 6, 9, 10, 12} : Finset (ZMod 15)),
        ((codewordToPoly c).map (algebraMap (ZMod 2) L)).eval (α ^ z.val) = 0 := by
      rw [mem_bchCode_iff hn hα, hD_eq] at hc
      exact fun z hz ↦ mem_polyDefiningSet.mp (hc hz)
    have hdeg_c : ((codewordToPoly c).map (algebraMap (ZMod 2) L)).natDegree < 15 := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
      exact natDegree_codewordToPoly_lt c
    have heval_c : ∀ x : L,
        ((codewordToPoly c).map (algebraMap (ZMod 2) L)).eval x =
          ∑ i : Fin 15, (algebraMap (ZMod 2) L) (c i) * x ^ (i : ℕ) := fun x ↦ by
      rw [Polynomial.eval_eq_sum_range' hdeg_c, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coeff_map, coeff_codewordToPoly]
    have hres_sum : ∀ r : Fin 5,
        c ⟨r.1, by omega⟩ + c ⟨r.1 + 5, by omega⟩ + c ⟨r.1 + 10, by omega⟩ =
          ∑ i : Fin 15, c i := fun r ↦ by
      apply (algebraMap (ZMod 2) L).injective
      -- Compare `∑ j ∈ Finset.range 5, (α ^ (3 * (15 - r.1))) ^ j * P(α ^ (3 * j))` in two ways
      let S_L : L := ∑ j ∈ Finset.range 5,
        (α ^ (3 * (15 - r.1))) ^ j *
          ((codewordToPoly c).map (algebraMap (ZMod 2) L)).eval (α ^ (3 * j))
      have hS_rhs : S_L = (algebraMap (ZMod 2) L) (∑ i : Fin 15, c i) := by
        dsimp [S_L]
        rw [Finset.sum_eq_single 0]
        · simp only [pow_zero, one_mul, mul_zero, heval_c 1, one_pow, mul_one, map_sum]
        · intro j hj hj0
          have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
            rw [Finset.mem_range] at hj; omega
          rcases hj_cases with rfl | rfl | rfl | rfl
          · rw [show α ^ (3 * 1) = α ^ (3 : ZMod 15).val from rfl,
              hroot_c 3 (by decide), mul_zero]
          · rw [show α ^ (3 * 2) = α ^ (6 : ZMod 15).val from rfl,
              hroot_c 6 (by decide), mul_zero]
          · rw [show α ^ (3 * 3) = α ^ (9 : ZMod 15).val from rfl,
              hroot_c 9 (by decide), mul_zero]
          · rw [show α ^ (3 * 4) = α ^ (12 : ZMod 15).val from rfl,
              hroot_c 12 (by decide), mul_zero]
        · intro h0; exact absurd (Finset.mem_range.mpr (by decide)) h0
      have hS_lhs : S_L = (algebraMap (ZMod 2) L)
          (c ⟨r.1, by omega⟩ + c ⟨r.1 + 5, by omega⟩ + c ⟨r.1 + 10, by omega⟩) := by
        dsimp [S_L]
        simp_rw [heval_c, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hgeom : ∀ i : Fin 15,
            (∑ j ∈ Finset.range 5,
              (α ^ (3 * (15 - r.1))) ^ j *
                ((algebraMap (ZMod 2) L) (c i) * (α ^ (3 * j)) ^ (i : ℕ))) =
            if (i : ℕ) % 5 = r.1 then (algebraMap (ZMod 2) L) (c i) else 0 := fun i ↦ by
          have hpull : (∑ j ∈ Finset.range 5,
              (α ^ (3 * (15 - r.1))) ^ j *
                ((algebraMap (ZMod 2) L) (c i) * (α ^ (3 * j)) ^ (i : ℕ))) =
              (algebraMap (ZMod 2) L) (c i) *
                ∑ j ∈ Finset.range 5, (α ^ (3 * (15 - r.1 + (i : ℕ)))) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hp : (α ^ (3 * (15 - r.1))) ^ j * (α ^ (3 * j)) ^ (i : ℕ) =
                (α ^ (3 * (15 - r.1 + (i : ℕ)))) ^ j := by
              rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
              congr 1; ring
            calc (α ^ (3 * (15 - r.1))) ^ j *
                  ((algebraMap (ZMod 2) L) (c i) * (α ^ (3 * j)) ^ (i : ℕ))
                = (algebraMap (ZMod 2) L) (c i) *
                    ((α ^ (3 * (15 - r.1))) ^ j * (α ^ (3 * j)) ^ (i : ℕ)) := by ring
              _ = (algebraMap (ZMod 2) L) (c i) *
                    (α ^ (3 * (15 - r.1 + (i : ℕ)))) ^ j := by rw [hp]
          rw [hpull]
          set w := α ^ (3 * (15 - r.1 + (i : ℕ)))
          have hw5 : w ^ 5 = 1 := by
            dsimp [w]
            rw [← pow_mul,
              show 3 * (15 - r.1 + (i : ℕ)) * 5 = 15 * (15 - r.1 + (i : ℕ)) by ring,
              pow_mul, hα.pow_eq_one, one_pow]
          by_cases hmod : (i : ℕ) % 5 = r.1
          · simp only [hmod, ↓reduceIte]
            have hdiv5 : 5 ∣ (15 - r.1 + (i : ℕ)) := by
              have hr_lt : r.1 < 5 := r.2
              omega
            obtain ⟨q, hq⟩ := hdiv5
            have hw1 : w = 1 := by
              dsimp [w]
              rw [hq, show 3 * (5 * q) = 15 * q by ring, pow_mul, hα.pow_eq_one, one_pow]
            have hsum5 : (∑ j ∈ Finset.range 5, w ^ j) = 1 := by
              simp only [hw1, one_pow, Finset.sum_range_succ, Finset.range_zero,
                Finset.sum_empty, zero_add]
              calc (1 + 1 + 1 + 1 + 1 : L) = 1 + 2 * (1 + 1 : L) := by ring
                _ = 1 := by rw [h2x _]; ring
            rw [hsum5, mul_one]
          · simp only [hmod, ↓reduceIte]
            have hndiv5 : ¬ (15 ∣ 3 * (15 - r.1 + (i : ℕ))) := by
              intro hd15
              have hr_lt : r.1 < 5 := r.2
              omega
            have hw_ne1 : w - 1 ≠ 0 := fun hsub0 ↦
              hndiv5 (hα.dvd_of_pow_eq_one _ (sub_eq_zero.mp hsub0))
            have hsum0 : (∑ j ∈ Finset.range 5, w ^ j) = 0 := by
              refine (mul_eq_zero.mp ?_).resolve_left hw_ne1
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
                zero_add, pow_zero, pow_one]
              rw [(hfactor w).2.1, hw5, sub_self]
            rw [hsum0, mul_zero]
        simp_rw [hgeom]
        have hpart : (Finset.univ : Finset (Fin 15)).filter
            (fun i : Fin 15 ↦ (i : ℕ) % 5 = r.1) =
            {⟨r.1, by omega⟩, ⟨r.1 + 5, by omega⟩, ⟨r.1 + 10, by omega⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          have := i.2; have := r.2; omega
        rw [← Finset.sum_filter, hpart]
        have hne12 : (⟨r.1, by omega⟩ : Fin 15) ≠ ⟨r.1 + 5, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne13 : (⟨r.1, by omega⟩ : Fin 15) ≠ ⟨r.1 + 10, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne23 : (⟨r.1 + 5, by omega⟩ : Fin 15) ≠ ⟨r.1 + 10, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Finset.sum_insert (by simp [hne12, hne13]),
          Finset.sum_insert (by simp [hne23]), Finset.sum_singleton,
          map_add, map_add, add_assoc]
      rw [← hS_lhs, hS_rhs]
    -- Use `ZMod.val` on `ZMod 2` to derive `5 ≤ hammingNorm c = 3`
    have hval_add3 : ∀ a b d : ZMod 2, (a + b + d).val ≤ a.val + b.val + d.val := by decide
    have hnorm_eq_sum_val : hammingNorm c = ∑ i : Fin 15, (c i).val := by
      rw [hammingNorm, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hx : ∀ x : ZMod 2, (if x ≠ 0 then 1 else 0) = x.val := by decide
      exact hx (c i)
    have hcast_sum_val : ((∑ i : Fin 15, (c i).val : ℕ) : ZMod 2) = ∑ i : Fin 15, c i := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ZMod.natCast_zmod_val (c i)
    have hsum_c_eq1 : (∑ i : Fin 15, c i) = 1 := by
      rw [← hcast_sum_val, ← hnorm_eq_sum_val, hc_wt3]
      decide
    have hr_ge1 : ∀ r : Fin 5,
        1 ≤ (c ⟨r.1, by omega⟩).val + (c ⟨r.1 + 5, by omega⟩).val +
          (c ⟨r.1 + 10, by omega⟩).val := fun r ↦ by
      have h1 : (c ⟨r.1, by omega⟩ + c ⟨r.1 + 5, by omega⟩ + c ⟨r.1 + 10, by omega⟩).val = 1 := by
        rw [hres_sum r, hsum_c_eq1]; rfl
      rw [← h1]
      exact hval_add3 _ _ _
    have hsum_5 : 5 ≤ ∑ r : Fin 5,
        ((c ⟨r.1, by omega⟩).val + (c ⟨r.1 + 5, by omega⟩).val +
          (c ⟨r.1 + 10, by omega⟩).val) := by
      calc 5 = ∑ _r : Fin 5, 1 := by decide
        _ ≤ ∑ r : Fin 5,
            ((c ⟨r.1, by omega⟩).val + (c ⟨r.1 + 5, by omega⟩).val +
              (c ⟨r.1 + 10, by omega⟩).val) := Finset.sum_le_sum fun r _ ↦ hr_ge1 r
    have hsum_15 : (∑ r : Fin 5,
        ((c ⟨r.1, by omega⟩).val + (c ⟨r.1 + 5, by omega⟩).val +
          (c ⟨r.1 + 10, by omega⟩).val)) = ∑ i : Fin 15, (c i).val := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      dsimp
      omega
    rw [hsum_15, ← hnorm_eq_sum_val, hc_wt3] at hsum_5
    omega
  -- Combine `3 ≤ d(C) ≤ 4` and `∀ c ∈ C, hammingNorm c ≠ 3` to get `d(C) = 4`
  have hnt : (C : Set (Fin 15 → ZMod 2)).Nontrivial :=
    ⟨0, C.zero_mem, c₄, hc₄_mem, hc₄_ne0.symm⟩
  obtain ⟨x, hx, y, hy, hxy, hxy_dist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
  let c₀ := -x + y
  have hc₀_mem : c₀ ∈ C := C.add_mem (C.neg_mem hx) hy
  have hc₀_norm : hammingNorm c₀ = (C : Set (Fin 15 → ZMod 2)).hammingMinDist := by
    rw [← hammingDist_eq_hammingNorm, hxy_dist]
  have hne3 : (C : Set (Fin 15 → ZMod 2)).hammingMinDist ≠ 3 := by
    rw [← hc₀_norm]; exact hno_wt3 c₀ hc₀_mem
  have hmin_eq4 : (C : Set (Fin 15 → ZMod 2)).hammingMinDist = 4 := by omega
  exact ⟨hmax_BCH, hmin_eq4, by omega⟩

end ClassicalTheorem26

end Papers.arxiv_2402_03965
