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

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H. Bueno-Carreño,
and Juan Jacobo Simón, "Cyclic and BCH Codes whose Minimum Distance Equals their Maximum BCH
bound", arXiv:2402.03965 (v1), https://arxiv.org/abs/2402.03965. Original paper copyright (c) 2024
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03965.Preliminaries

/-!
# Apparent Distance of Polynomials and Cyclic Codes, Camion's Equality, and BCH Bounds

This module formalizes the second half of Section 2 of José Joaquín Bernal, Diana H. Bueno-Carreño,
and Juan Jacobo Simón, *"Cyclic and BCH Codes whose Minimum Distance Equals their Maximum BCH
bound"* (`arXiv:2402.03965`):
1. Apparent distance of a polynomial (`Papers.«arxiv-2402.03965».polyApparentDist`,
   `Papers.«arxiv-2402.03965».supportApparentDist`, Definition 5), Example 6, and upper bounds
   (Equations (2)–(3)).
2. Consecutive-run BCH bound (`Papers.«arxiv-2402.03965».definingSetBCHBound`), code apparent
   distance (`Papers.«arxiv-2402.03965».codeApparentDistAt`,
   `Papers.«arxiv-2402.03965».codeApparentDist`), optimal and reduced root sets
   (`Papers.«arxiv-2402.03965».optimalRoots`, `Papers.«arxiv-2402.03965».coprimeCosetReps`,
   `Papers.«arxiv-2402.03965».reducedRoots`), and maximum BCH bound
   (`Papers.«arxiv-2402.03965».maxBCHBound`).
3. Camion's equality $\Delta(C) = d^*(C) \le d(C)$, sufficient condition for $d(C) = \Delta(C)$
   (Corollary 9), BCH defining sets and Bose distance (`Papers.«arxiv-2402.03965».bchDefiningSet`,
   `Papers.«arxiv-2402.03965».boseDistance`), and concrete examples for $(q, n) = (2, 17), (2, 21),
   (2, 41)$ (Examples 1, 2, 8, and 10).

## Main declarations

* `Papers.«arxiv-2402.03965».polyApparentDist`, `Papers.«arxiv-2402.03965».supportApparentDist`,
  `Papers.«arxiv-2402.03965».indicatorPoly`, `Papers.«arxiv-2402.03965».definingSetBCHBound`,
  `Papers.«arxiv-2402.03965».codeApparentDistAt`, `Papers.«arxiv-2402.03965».codeApparentDist`,
  `Papers.«arxiv-2402.03965».optimalRoots`, `Papers.«arxiv-2402.03965».coprimeCosetReps`,
  `Papers.«arxiv-2402.03965».reducedRoots`, `Papers.«arxiv-2402.03965».maxBCHBound`.
* `Papers.«arxiv-2402.03965».maxBCHBound_eq_codeApparentDist`,
  `Papers.«arxiv-2402.03965».codeApparentDist_le_hammingMinDist`,
  `Papers.«arxiv-2402.03965».
    hammingMinDist_eq_maxBCHBound_of_polyApparentDist_dftPoly_eq_polyWeight`.
* `Papers.«arxiv-2402.03965».bchDefiningSet`, `Papers.«arxiv-2402.03965».boseDistance`,
  `Papers.«arxiv-2402.03965».example_remark_one_n41`,
  `Papers.«arxiv-2402.03965».example_two_n21_bose_lt_bch`,
  `Papers.«arxiv-2402.03965».example_eight_n17`, `Papers.«arxiv-2402.03965».example_ten_n21`.

## Source correspondence

* `main.tex`, Section 2 (lines 151–355):
  Remark 1, Example 2, Definition 5, Example 6, Eqs. (2)–(3), Definition 7,
  Eqs. (4)–(5), Example 8, Corollary 9, and Example 10.
-/

public section

open TauCeti Finset Polynomial

namespace Papers.arxiv_2402_03965
/-! ### Apparent distance of a polynomial -/
section PolyApparentDist
/-- The apparent distance $d^*(g)$ of `g` modulo `X ^ n - 1`. -/
@[nolint defsWithUnderscore]
noncomputable def polyApparentDist {R : Type*} [CommRing R] (n : ℕ) (g : R[X]) : ℕ := by
  classical
  exact if polyModXn n g = 0 then 0 else (Finset.range n).sup fun h ↦ n - (polyModXn n (X ^ h *
    g)).natDegree
/-- Defining equation for `polyApparentDist`. -/
theorem polyApparentDist_def {R : Type*} [CommRing R] [DecidableEq R] (n : ℕ) (g : R[X])
    : polyApparentDist n g = if polyModXn n g = 0 then 0 else (Finset.range n).sup fun h ↦ n -
    (polyModXn n (X ^ h * g)).natDegree := by
  unfold polyApparentDist; congr
/-- `polyApparentDist n 0 = 0`. -/
@[simp, grind =] theorem polyApparentDist_zero {R : Type*} [CommRing R] (n : ℕ) :
    polyApparentDist n (0 : R[X]) = 0 := by classical simp [polyApparentDist]
/-- Formula for `polyApparentDist n g` when `g ≠ 0` and `g.natDegree < n`. -/
theorem polyApparentDist_of_ne_zero {R : Type*} [CommRing R] {n : ℕ} [NeZero n] {g : R[X]} (hg0 : g
    ≠ 0) (hg : g.natDegree < n) : polyApparentDist n g = (Finset.range n).sup fun h ↦ n -
    (polyModXn n (X ^ h * g)).natDegree := by
  classical rw [polyApparentDist, polyModXn_eq_self_of_natDegree_lt hg,
    ite_eq_right_iff.mpr fun h ↦ absurd h hg0]
/-- `polyApparentDist n` is invariant under `polyModXn n`. -/
@[simp, grind =] theorem polyApparentDist_polyModXn {R : Type*} [CommRing R] (n : ℕ) [NeZero n] (g
    : R[X]) : polyApparentDist n (polyModXn n g) = polyApparentDist n g := by
  classical simp only [polyApparentDist, polyModXn_polyModXn, polyModXn_X_pow_mul_polyModXn]
/-- Computable apparent distance of a support set `S : Finset (ZMod n)`. -/
@[expose, nolint defsWithUnderscore]
def supportApparentDist {n : ℕ} (S : Finset (ZMod n)) : ℕ :=
  if S = ∅ then 0
  else (Finset.range n).sup fun h ↦ n - S.sup fun z ↦ (z + (h : ZMod n)).val
private lemma natDegree_polyModXn_X_pow_mul_eq_sup_polySupportZMod {R : Type*} [CommRing R] {n : ℕ}
    [NeZero n] (h : ℕ) {g : R[X]} (hg : g.natDegree < n) : (polyModXn n (X ^ h * g)).natDegree =
    (polySupportZMod n g).sup fun z : ZMod n ↦ (z + (h : ZMod n)).val := by
  set P := polyModXn n (X ^ h * g)
  have hP_deg : P.natDegree < n := natDegree_polyModXn_lt (X ^ h * g); refine le_antisymm ?_ ?_
  · by_cases hP0 : P = 0
    · rw [hP0, natDegree_zero]; exact Nat.zero_le _
    · have hmem : P.natDegree ∈ P.support :=
        Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0)
      let w : ZMod n := (P.natDegree : ZMod n)
      have hw : w.val = P.natDegree := ZMod.val_natCast_of_lt hP_deg
      have hne : P.coeff w.val ≠ 0 := by rw [hw]; exact Polynomial.mem_support_iff.mp hmem
      have hz : w - (h : ZMod n) ∈ polySupportZMod n g := by
        rw [mem_polySupportZMod, ← coeff_polyModXn_X_pow_mul h hg w]; exact hne
      have hle := Finset.le_sup (f := fun z : ZMod n ↦ (z + (h : ZMod n)).val) hz
      rwa [sub_add_cancel, hw] at hle
  · refine Finset.sup_le fun z hz ↦ ?_
    have hne : P.coeff (z + (h : ZMod n)).val ≠ 0 := by
      rw [coeff_polyModXn_X_pow_mul_add h hg z]; exact mem_polySupportZMod.mp hz
    exact Polynomial.le_natDegree_of_ne_zero hne
/-- For `g.natDegree < n`, `polyApparentDist n g = supportApparentDist (polySupportZMod n g)`. -/
theorem polyApparentDist_eq_supportApparentDist {R : Type*} [CommRing R] {n : ℕ} [NeZero n] {g :
    R[X]} (hg : g.natDegree < n) : polyApparentDist n g = supportApparentDist (polySupportZMod n g)
    := by
  classical
  simp only [polyApparentDist, supportApparentDist, polyModXn_eq_self_of_natDegree_lt hg,
    polySupportZMod_eq_empty_iff hg]
  split_ifs with hg0
  · rfl
  · refine Finset.sup_congr rfl fun h _ ↦ ?_
    rw [natDegree_polyModXn_X_pow_mul_eq_sup_polySupportZMod h hg]
/-- Equal supports in `ZMod n` (with `natDegree < n`) imply equal `polyApparentDist`. -/
theorem polyApparentDist_eq_of_polySupportZMod_eq {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] {n :
    ℕ} [NeZero n] {g₁ : R₁[X]} {g₂ : R₂[X]} (hg₁ : g₁.natDegree < n) (hg₂ : g₂.natDegree < n)
    (hsupp : polySupportZMod n g₁ = polySupportZMod n g₂) : polyApparentDist n g₁ =
    polyApparentDist n g₂ := by
  rw [polyApparentDist_eq_supportApparentDist hg₁, polyApparentDist_eq_supportApparentDist hg₂,
    hsupp]
/-- Antimonotonicity of `polyApparentDist` under support inclusion. -/
theorem polyApparentDist_le_of_polySupportZMod_subset {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    {n : ℕ} [NeZero n] {g₁ : R₁[X]} {g₂ : R₂[X]} (hg₁0 : g₁ ≠ 0) (hg₁ : g₁.natDegree < n) (hg₂ :
    g₂.natDegree < n) (hsub : polySupportZMod n g₁ ⊆ polySupportZMod n g₂) : polyApparentDist n g₂
    ≤ polyApparentDist n g₁ := by
  have hne1 : polySupportZMod n g₁ ≠ ∅ := (polySupportZMod_eq_empty_iff hg₁).not.mpr hg₁0
  have hne2 : polySupportZMod n g₂ ≠ ∅ := fun h2 ↦ hne1 (Finset.subset_empty.mp (h2 ▸ hsub))
  rw [polyApparentDist_eq_supportApparentDist hg₁, polyApparentDist_eq_supportApparentDist hg₂]
  simp only [supportApparentDist, hne1, hne2, ↓reduceIte]
  refine Finset.sup_le fun h hh ↦ (Finset.le_sup hh).trans' ?_
  exact Nat.sub_le_sub_left (Finset.sup_mono hsub) n
/-- Invariance of `polyApparentDist n` under cyclic shifts `polyModXn n (X ^ h * g)`. -/
@[grind =] theorem polyApparentDist_polyModXn_X_pow_mul {R : Type*} [CommRing R] (n : ℕ)
    [NeZero n] (h : ℕ) (g : R[X]) : polyApparentDist n (polyModXn n (X ^ h * g)) = polyApparentDist
    n g := by
  rw [← polyModXn_X_pow_mul_polyModXn, ← polyApparentDist_polyModXn n g]; set p := polyModXn n g
  have hp : p.natDegree < n := natDegree_polyModXn_lt g
  have hshift : (polyModXn n (X ^ h * p)).natDegree < n := natDegree_polyModXn_lt _
  rw [polyApparentDist_eq_supportApparentDist hshift, polyApparentDist_eq_supportApparentDist hp,
    polySupportZMod_polyModXn_X_pow_mul h hp, supportApparentDist, supportApparentDist]
  simp only [Finset.image_eq_empty]; split_ifs with he
  · rfl
  · refine le_antisymm (Finset.sup_le fun k hk ↦ ?_) (Finset.sup_le fun k hk ↦ ?_)
    · have hm : (h + k) % n ∈ Finset.range n := Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos n))
      refine (Finset.le_sup hm).trans' (le_of_eq ?_); rw [Finset.sup_image]
      refine congrArg (n - ·) (Finset.sup_congr rfl fun z _ ↦ congrArg ZMod.val ?_)
      dsimp; rw [ZMod.natCast_mod, Nat.cast_add, add_assoc]
    · have hm : (k + (n - h % n)) % n ∈ Finset.range n :=
        Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos n))
      refine (Finset.le_sup hm).trans' (le_of_eq ?_); rw [Finset.sup_image]
      refine congrArg (n - ·) (Finset.sup_congr rfl fun z _ ↦ congrArg ZMod.val ?_)
      dsimp
      have hcast : (((k + (n - h % n)) % n : ℕ) : ZMod n) = (k : ZMod n) - (h : ZMod n) := by
        rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (Nat.mod_lt h (NeZero.pos n)).le,
          ZMod.natCast_self, ZMod.natCast_mod, zero_sub, sub_eq_add_neg]
      rw [hcast]; ring
private lemma pow_val_injective_of_isPrimitiveRoot' {L : Type*} [CommMonoid L] {n : ℕ} [NeZero n]
    {α : L} (hα : IsPrimitiveRoot α n) : Function.Injective (fun i : ZMod n ↦ α ^ i.val) :=
  fun i j hij ↦ ZMod.val_injective n (hα.pow_inj i.val_lt j.val_lt hij)
private lemma card_polyDefiningSet_le_natDegree {L : Type*} [Field L] {n : ℕ} [NeZero n] {α : L}
    (hα : IsPrimitiveRoot α n) {p : L[X]} (hp0 : p ≠ 0) : (polyDefiningSet n α p).card ≤
    p.natDegree := by
  classical
  have hsub : (polyDefiningSet n α p).image (fun i : ZMod n ↦ α ^ i.val) ⊆ p.roots.toFinset := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def]; exact mem_polyDefiningSet.mp hi
  calc (polyDefiningSet n α p).card
      = ((polyDefiningSet n α p).image (fun i : ZMod n ↦ α ^ i.val)).card :=
        (Finset.card_image_of_injective _ (pow_val_injective_of_isPrimitiveRoot' hα)).symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.natDegree := (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
/-- Upper bound `polyApparentDist n g ≤ n - (polyDefiningSet n α g).card`. -/
theorem polyApparentDist_le_sub_card_polyDefiningSet {L : Type*} [Field L] {n : ℕ} [NeZero n] {α :
    L} (hα : IsPrimitiveRoot α n) (g : L[X]) : polyApparentDist n g ≤ n - (polyDefiningSet n α
    g).card := by
  classical
  rw [← polyApparentDist_polyModXn n g, ← polyDefiningSet_polyModXn hα.pow_eq_one g]
  set p := polyModXn n g; have hp_deg : p.natDegree < n := natDegree_polyModXn_lt g
  by_cases hp0 : p = 0
  · rw [hp0, polyApparentDist_zero]; exact Nat.zero_le _
  · rw [polyApparentDist_of_ne_zero hp0 hp_deg]
    refine Finset.sup_le fun h _ ↦ Nat.sub_le_sub_left ?_ n
    have hPh0 : polyModXn n (X ^ h * p) ≠ 0 := polyModXn_X_pow_mul_ne_zero h hp0 hp_deg
    rw [← polyDefiningSet_polyModXn_X_pow_mul hα.pow_eq_one (hα.ne_zero (NeZero.ne n)) h p]
    exact card_polyDefiningSet_le_natDegree hα hPh0
/-- Upper bound `polyApparentDist n (dftPoly n α f) ≤ n - |D_α(dftPoly n α f)|`. -/
theorem polyApparentDist_dftPoly_le_sub_card_polyDefiningSet {L : Type*} [Field L] {n : ℕ} [NeZero
    n] {α : L} (hα : IsPrimitiveRoot α n) (f : L[X]) : polyApparentDist n (dftPoly n α f) ≤ n -
    (polyDefiningSet n α (dftPoly n α f)).card :=
  polyApparentDist_le_sub_card_polyDefiningSet hα (dftPoly n α f)
/-- For `f.natDegree < n`, `polyApparentDist n (dftPoly n α f) ≤ polyWeight f`. -/
theorem polyApparentDist_dftPoly_le_polyWeight {L : Type*} [Field L] {n : ℕ} [NeZero n] (hn : (n :
    L) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n) {f : L[X]} (hf : f.natDegree < n) : polyApparentDist
    n (dftPoly n α f) ≤ polyWeight f := by
  rw [polyWeight_eq_sub_card_polyDefiningSet_dftPoly hn hα hf]
  exact polyApparentDist_dftPoly_le_sub_card_polyDefiningSet hα f
end PolyApparentDist
/-! ### Apparent distance of a code, BCH bounds, Camion's equality, and examples -/
section CodeApparentDistAndBCH
/-- The indicator polynomial $\sum_{i \in S} X^{i.\mathrm{val}}$ of `S : Finset (ZMod n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def indicatorPoly {R : Type*} [Semiring R] (n : ℕ) (S : Finset (ZMod n)) :
    R[X] :=
  ∑ i ∈ S, Polynomial.monomial i.val (1 : R)
/-- Defining equation for `indicatorPoly`. -/
theorem indicatorPoly_def {R : Type*} [Semiring R] (n : ℕ) (S : Finset (ZMod n)) :
    indicatorPoly (R := R) n S = ∑ i ∈ S, Polynomial.monomial i.val (1 : R) := rfl
/-- Coefficient of `indicatorPoly n S` at `i.val` (`i : ZMod n`). -/
@[simp, grind =] theorem coeff_indicatorPoly_val {R : Type*} [Semiring R] {n : ℕ} [NeZero n] (S :
    Finset (ZMod n)) (i : ZMod n) : (indicatorPoly (R := R) n S).coeff i.val = if i ∈ S then 1 else
    0 := by
  classical
  rw [indicatorPoly_def]
  change (Polynomial.lcoeff R i.val) (∑ j ∈ S, Polynomial.monomial j.val (1 : R)) = _
  rw [map_sum]; simp only [Polynomial.lcoeff_apply, coeff_monomial]; split_ifs with hi
  · rw [Finset.sum_eq_single i (fun j _ hji ↦ by
      have hne : j.val ≠ i.val := fun h ↦ hji (ZMod.val_injective n h); simp [hne])
      (fun hm ↦ absurd hi hm)]; simp
  · exact Finset.sum_eq_zero fun j hj ↦ by
      have hne : j.val ≠ i.val := fun h ↦ hi (ZMod.val_injective n h ▸ hj); simp [hne]
/-- `indicatorPoly n S` has `natDegree < n`. -/
theorem natDegree_indicatorPoly_lt {R : Type*} [Semiring R] {n : ℕ} [NeZero n] (S : Finset (ZMod
    n)) : (indicatorPoly (R := R) n S).natDegree < n := by
  rw [indicatorPoly_def]; refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
  rw [Finset.fold_max_lt]
  exact ⟨NeZero.pos n, fun i _ ↦ (Polynomial.natDegree_monomial_le _).trans_lt i.val_lt⟩
/-- Over a nontrivial semiring `R`, the support of `indicatorPoly n S` in `ZMod n` is `S`. -/
@[simp, grind =] theorem polySupportZMod_indicatorPoly {R : Type*} [Semiring R] [Nontrivial R] {n :
    ℕ} [NeZero n] (S : Finset (ZMod n)) : polySupportZMod n (indicatorPoly (R := R) n S) = S := by
  ext i; simp [coeff_indicatorPoly_val]
/-- `polyApparentDist n (indicatorPoly n S)` equals `supportApparentDist S`. -/
theorem polyApparentDist_indicatorPoly {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]
    (S : Finset (ZMod n)) : polyApparentDist n (indicatorPoly (R := R) n S) = supportApparentDist S
    := by
  rw [polyApparentDist_eq_supportApparentDist (natDegree_indicatorPoly_lt S),
    polySupportZMod_indicatorPoly]
/-- For $f = 1 + X + X^4 \in \mathbb{F}_2[X]$ and $n = 5$, $d^*(f) = 3$. -/
theorem polyApparentDist_example_six : polyApparentDist 5 (1 + X + X ^ 4 : (ZMod 2)[X]) = 3 := by
  have heq : (1 + X + X ^ 4 : (ZMod 2)[X]) = indicatorPoly 5 ({0, 1, 4} : Finset (ZMod 5)) := by
    rw [indicatorPoly_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    change 1 + X + X ^ 4 = monomial 0 1 + (monomial 1 1 + monomial 4 1)
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
    simp [add_assoc]
  rw [heq, polyApparentDist_indicatorPoly]; decide
/-- The consecutive-run BCH bound of a defining set `D : Finset (ZMod n)`. -/
@[expose, nolint defsWithUnderscore]
def definingSetBCHBound {n : ℕ} [NeZero n] (D : Finset (ZMod n)) : ℕ :=
  if D = Finset.univ then 0
  else (Finset.range n).sup fun m ↦ if ∃ b : ZMod n, ∀ j < m, b + (j : ZMod n) ∈ D then m + 1 else
    0
/-- Defining equation for `definingSetBCHBound`. -/
theorem definingSetBCHBound_def {n : ℕ} [NeZero n] (D : Finset (ZMod n)) : definingSetBCHBound D =
    if D = Finset.univ then 0 else (Finset.range n).sup fun m ↦ if ∃ b : ZMod n, ∀ j < m, b + (j :
    ZMod n) ∈ D then m + 1 else 0 := rfl
/-- `definingSetBCHBound D` equals `supportApparentDist Dᶜ`. -/
theorem definingSetBCHBound_eq_supportApparentDist_compl {n : ℕ} [NeZero n] (D : Finset (ZMod n)) :
    definingSetBCHBound D = supportApparentDist Dᶜ := by
  simp only [definingSetBCHBound, supportApparentDist, Finset.compl_eq_empty_iff]
  split_ifs with hD
  · rfl
  · refine le_antisymm (Finset.sup_le fun m hm ↦ ?_) (Finset.sup_le fun h hh ↦ ?_)
    · split_ifs with hex
      · obtain ⟨b, hb⟩ := hex
        have hmn : m < n := Finset.mem_range.mp hm; let h0 : ZMod n := ((n - m : ℕ) : ZMod n) - b
        have hh0 : h0.val ∈ Finset.range n := Finset.mem_range.mpr h0.val_lt
        refine (Finset.le_sup hh0).trans' ?_
        have hcast0 : (h0.val : ZMod n) = h0 := ZMod.natCast_zmod_val h0
        have hsup_le : (Dᶜ.sup fun z ↦ (z + (h0.val : ZMod n)).val) ≤ n - 1 - m := by
          refine Finset.sup_le fun z hz ↦ ?_
          rw [hcast0]; by_contra hgt
          have hge : n - m ≤ (z + h0).val := by omega
          let j : ℕ := (z + h0).val - (n - m)
          have hjm : j < m := by have := (z + h0).val_lt; omega
          have hzj : z = b + (j : ZMod n) := by
            have hval : ((z + h0).val : ZMod n) = ((n - m : ℕ) : ZMod n) + (j : ZMod n) := by
              rw [← Nat.cast_add, Nat.add_sub_of_le hge]
            rw [ZMod.natCast_zmod_val] at hval; dsimp [h0] at hval; linear_combination hval
          exact (Finset.mem_compl.mp hz) (hzj ▸ hb j hjm)
        omega
      · exact Nat.zero_le _
    · set d := Dᶜ.sup fun z ↦ (z + (h : ZMod n)).val
      have hdn : d < n := (Finset.sup_le fun z _ ↦ Nat.le_sub_one_of_lt (z + _).val_lt).trans_lt
        (Nat.sub_lt (NeZero.pos n) Nat.one_pos)
      let m : ℕ := n - 1 - d; have hmn : m ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hex : ∃ b : ZMod n, ∀ j < m, b + (j : ZMod n) ∈ D := by
        refine ⟨((d + 1 : ℕ) : ZMod n) - (h : ZMod n), fun j hj ↦ ?_⟩
        by_contra hnot
        have hz : ((d + 1 : ℕ) : ZMod n) - (h : ZMod n) + (j : ZMod n) ∈ Dᶜ := Finset.mem_compl.mpr
          hnot
        have hle := Finset.le_sup (f := fun z : ZMod n ↦ (z + (h : ZMod n)).val) hz
        have hadd : ((d + 1 : ℕ) : ZMod n) - (h : ZMod n) + (j : ZMod n) + (h : ZMod n) = ((d + 1 +
          j : ℕ) : ZMod n) := by push_cast; ring
        rw [hadd, ZMod.val_natCast_of_lt (by omega)] at hle; change d + 1 + j ≤ d at hle; omega
      have hsup := Finset.le_sup (f := fun k : ℕ ↦ if ∃ b : ZMod n, ∀ j < k, b + (j : ZMod n) ∈ D
        then k + 1 else 0) hmn
      simp only [hex, ↓reduceIte] at hsup; omega
/-- `definingSetBCHBound D` equals `polyApparentDist n (indicatorPoly n Dᶜ)`. -/
theorem definingSetBCHBound_eq_polyApparentDist_indicatorPoly {R : Type*} [CommRing R] [Nontrivial
    R] {n : ℕ} [NeZero n] (D : Finset (ZMod n)) : definingSetBCHBound D = polyApparentDist n
    (indicatorPoly (R := R) n Dᶜ) := by
  rw [definingSetBCHBound_eq_supportApparentDist_compl, polyApparentDist_indicatorPoly]
/-- Identity `polyApparentDist n (dftPoly n β f) = definingSetBCHBound (polyDefiningSet n β f)`. -/
theorem polyApparentDist_dftPoly_eq_definingSetBCHBound {L : Type*} [CommRing L] (n : ℕ) [NeZero n]
    (β : L) (f : L[X]) : polyApparentDist n (dftPoly n β f) = definingSetBCHBound (polyDefiningSet
    n β f) := by
  rw [polyApparentDist_eq_supportApparentDist (natDegree_dftPoly_lt β f), ←
    compl_polyDefiningSet_eq_polySupportZMod_dftPoly,
    definingSetBCHBound_eq_supportApparentDist_compl]
/-- Apparent distance $d^*_\alpha(C) = \min_{c \in C \setminus \{0\}} d^*(\varphi_{\alpha,c})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def codeApparentDistAt {F L : Type*} [CommRing F] [CommRing L] [Algebra F
    L] {n : ℕ} (α : L) (C : LinearCode F (Fin n)) : ℕ :=
  sInf {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ d = polyApparentDist n (dftPoly n α ((codewordToPoly c).map
    (algebraMap F L)))}
/-- Defining equation for `codeApparentDistAt`. -/
theorem codeApparentDistAt_def {F L : Type*} [CommRing F] [CommRing L] [Algebra F L] {n : ℕ}
    (α : L) (C : LinearCode F (Fin n)) : codeApparentDistAt α C = sInf {d : ℕ | ∃ c ∈ C,
    c ≠ 0 ∧ d = polyApparentDist n (dftPoly n α ((codewordToPoly c).map (algebraMap F L)))} := rfl
/-- Apparent distance $d^*(C) = \max_{\alpha \in U_n} d^*_\alpha(C)$ of a linear code `C`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def codeApparentDist {F : Type*} [CommRing F] (L : Type*) [CommRing L]
    [Algebra F L] {n : ℕ} (C : LinearCode F (Fin n)) : ℕ :=
  sSup {d : ℕ | ∃ α : L, IsPrimitiveRoot α n ∧ d = codeApparentDistAt α C}
/-- Defining equation for `codeApparentDist`. -/
theorem codeApparentDist_def {F : Type*} [CommRing F] (L : Type*) [CommRing L] [Algebra F L] {n :
    ℕ} (C : LinearCode F (Fin n)) : codeApparentDist L C = sSup {d : ℕ | ∃ α : L,
    IsPrimitiveRoot α n ∧ d = codeApparentDistAt α C} := rfl
/-- Set of optimal roots $\mathcal{R}(C) = \{\beta \in U_n \mid d^*_\beta(C) = d^*(C)\}$. -/
@[expose, nolint defsWithUnderscore]
def optimalRoots {F : Type*} [CommRing F] (L : Type*) [CommRing L] [Algebra F L] {n : ℕ}
    (C : LinearCode F (Fin n)) : Set L :=
  {β : L | IsPrimitiveRoot β n ∧ codeApparentDistAt β C = codeApparentDist L C}
/-- Defining equation for `optimalRoots`. -/
theorem optimalRoots_def {F : Type*} [CommRing F] (L : Type*) [CommRing L] [Algebra F L] {n : ℕ}
    (C : LinearCode F (Fin n)) : optimalRoots L C = {β : L | IsPrimitiveRoot β n ∧
    codeApparentDistAt β C = codeApparentDist L C} := rfl
/-- Membership in `optimalRoots L C`. -/
@[simp, grind =] theorem mem_optimalRoots {F L : Type*} [CommRing F] [CommRing L] [Algebra F L] {n
    : ℕ} {C : LinearCode F (Fin n)} {β : L} : β ∈ optimalRoots L C ↔ IsPrimitiveRoot β n
    ∧ codeApparentDistAt β C = codeApparentDist L C :=
  Iff.rfl
/-- Minimum-value representatives $A(n)$ of the coprime $q$-cyclotomic cosets modulo $n$. -/
@[expose, nolint defsWithUnderscore]
def coprimeCosetReps (q n : ℕ) [NeZero n] : Finset (ZMod n) :=
  Finset.univ.filter fun a : ZMod n ↦ Nat.Coprime a.val n ∧ ∀ b ∈ cyclotomicCoset q a, a.val ≤
    b.val
/-- Defining equation for `coprimeCosetReps`. -/
theorem coprimeCosetReps_def (q n : ℕ) [NeZero n] : coprimeCosetReps q n = Finset.univ.filter fun a
    : ZMod n ↦ Nat.Coprime a.val n ∧ ∀ b ∈ cyclotomicCoset q a, a.val ≤ b.val := rfl
/-- Reduced root set `R_α = {β ∈ U_n | ∃ a ∈ coprimeCosetReps q n, β ^ a.val = α}`. -/
@[expose, nolint defsWithUnderscore]
def reducedRoots {L : Type*} [CommRing L] {n : ℕ} [NeZero n] (q : ℕ) (α : L) : Set L :=
  {β : L | IsPrimitiveRoot β n ∧ ∃ a ∈ coprimeCosetReps q n, β ^ a.val = α}
/-- Defining equation for `reducedRoots`. -/
theorem reducedRoots_def {L : Type*} [CommRing L] {n : ℕ} [NeZero n] (q : ℕ) (α : L) : reducedRoots
    (n := n) q α =
      {β : L | IsPrimitiveRoot β n ∧ ∃ a ∈ coprimeCosetReps q n, β ^ a.val = α} := rfl
/-- Membership in `reducedRoots q α`. -/
@[simp, grind =] theorem mem_reducedRoots {L : Type*} [CommRing L] {n : ℕ} [NeZero n] {q : ℕ} {α β
    : L} : β ∈ reducedRoots (n := n) q α ↔
      IsPrimitiveRoot β n ∧ ∃ a ∈ coprimeCosetReps q n, β ^ a.val = α := Iff.rfl
/-- The maximum BCH bound $\Delta(C) = \max_{\alpha \in U_n} \mathrm{BCH}(D_\alpha(C))$ of `C`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def maxBCHBound {F : Type*} [CommRing F] (L : Type*) [CommRing L] [Algebra
    F L] {n : ℕ} [NeZero n] (C : LinearCode F (Fin n)) : ℕ :=
  sSup {d : ℕ | ∃ α : L, IsPrimitiveRoot α n ∧ d = definingSetBCHBound (codeDefiningSet α C)}
/-- Defining equation for `maxBCHBound`. -/
theorem maxBCHBound_def {F : Type*} [CommRing F] (L : Type*) [CommRing L] [Algebra F L] {n : ℕ}
    [NeZero n] (C : LinearCode F (Fin n)) : maxBCHBound L C = sSup {d : ℕ | ∃ α : L,
    IsPrimitiveRoot α n ∧ d = definingSetBCHBound (codeDefiningSet α C)} := rfl
/-- `codeApparentDistAt β (cyclicCodeOfGenPoly n g)` equals `d*(dftPoly n β g)`. -/
theorem codeApparentDistAt_cyclicCodeOfGenPoly_eq_polyApparentDist_dftPoly {F L : Type*} [Field F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] {β : L} (hβ : IsPrimitiveRoot β n) {g : F[X]} (hg :
    g ∣ X ^ n - 1) : codeApparentDistAt β (cyclicCodeOfGenPoly n g) = polyApparentDist n (dftPoly n
    β (g.map (algebraMap F L))) := by
  have hgL : g.map (algebraMap F L) ∣ (X ^ n - 1 : L[X]) := by
    simpa using Polynomial.map_dvd (algebraMap F L) hg
  rcases lt_or_eq_of_le (natDegree_le_of_dvd_X_pow_sub_one hg) with hlt | heq
  · set cg := polyToCodeword n g
    have hcg_poly : codewordToPoly cg = g := codewordToPoly_polyToCodeword_of_natDegree_lt hlt
    have hcg_mem : cg ∈ cyclicCodeOfGenPoly n g := by rw [mem_cyclicCodeOfGenPoly, hcg_poly]
    have hcg0 : cg ≠ 0 := fun h0 ↦ ne_zero_of_dvd_X_pow_sub_one hg (by
      rw [← hcg_poly, h0, map_zero])
    refine le_antisymm (Nat.sInf_le ⟨cg, hcg_mem, hcg0, by rw [hcg_poly]⟩) (le_csInf ⟨_, cg,
      hcg_mem, hcg0, rfl⟩ ?_)
    rintro d ⟨c, hc, hc0, rfl⟩
    have hsub_def : polyDefiningSet n β (g.map (algebraMap F L)) ⊆ polyDefiningSet n β
      ((codewordToPoly c).map (algebraMap F L)) := by
      rw [← codeDefiningSet_cyclicCodeOfGenPoly hβ hg]
      exact (mem_cyclicCodeOfGenPoly_iff_codeDefiningSet_subset hβ hg c).mp hc
    have hsub_supp : polySupportZMod n (dftPoly n β ((codewordToPoly c).map (algebraMap F L))) ⊆
      polySupportZMod n (dftPoly n β (g.map (algebraMap F L))) := by
      rw [← compl_polyDefiningSet_eq_polySupportZMod_dftPoly, ←
        compl_polyDefiningSet_eq_polySupportZMod_dftPoly]
      exact Finset.compl_subset_compl.mpr hsub_def
    have hdft_ne : dftPoly n β ((codewordToPoly c).map (algebraMap F L)) ≠ 0 := by
      intro h0
      have hdef_univ : polyDefiningSet n β ((codewordToPoly c).map (algebraMap F L)) = Finset.univ
        := by
        rw [← compl_polySupportZMod_dftPoly_eq_polyDefiningSet, h0, polySupportZMod_zero,
          Finset.compl_empty]
      have hc_ne0 : (codewordToPoly c).map (algebraMap F L) ≠ 0 := Polynomial.map_ne_zero (fun h ↦
        hc0 (codewordToPoly_injective (by simpa using h)))
      have hle := card_polyDefiningSet_le_natDegree hβ hc_ne0
      rw [hdef_univ, Finset.card_univ, ZMod.card, Polynomial.natDegree_map_eq_of_injective
        (algebraMap F L).injective] at hle
      exact not_lt_of_ge hle (natDegree_codewordToPoly_lt c)
    exact polyApparentDist_le_of_polySupportZMod_subset hdft_ne (natDegree_dftPoly_lt β _)
      (natDegree_dftPoly_lt β _) hsub_supp
  · have hcard := natDegree_eq_card_polyDefiningSet_of_dvd_X_pow_sub_one hβ hgL
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective, heq] at hcard
    have huniv : polyDefiningSet n β (g.map (algebraMap F L)) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [ZMod.card] using hcard.symm)
    have hbot : cyclicCodeOfGenPoly n g = ⊥ := Submodule.finrank_eq_zero.mp (by rw
      [finrank_cyclicCodeOfGenPoly hg, heq, Nat.sub_self])
    have hempty : {d : ℕ | ∃ c ∈ cyclicCodeOfGenPoly n g, c ≠ 0 ∧ d = polyApparentDist n (dftPoly n
      β ((codewordToPoly c).map (algebraMap F L)))} = ∅ := by
      ext d; simp [hbot]
    rw [codeApparentDistAt_def, hempty, Nat.sInf_empty,
      polyApparentDist_dftPoly_eq_definingSetBCHBound, huniv, definingSetBCHBound_def]
    simp
/-- `codeApparentDistAt β (cyclicCodeOfGenPoly n g)` equals `definingSetBCHBound` of `D_β(C)`. -/
theorem codeApparentDistAt_cyclicCodeOfGenPoly_eq_definingSetBCHBound {F L : Type*} [Field F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] {β : L} (hβ : IsPrimitiveRoot β n) {g : F[X]} (hg :
    g ∣ X ^ n - 1) : codeApparentDistAt β (cyclicCodeOfGenPoly n g) = definingSetBCHBound
    (codeDefiningSet β (cyclicCodeOfGenPoly n g)) := by
  rw [codeApparentDistAt_cyclicCodeOfGenPoly_eq_polyApparentDist_dftPoly hβ hg,
    polyApparentDist_dftPoly_eq_definingSetBCHBound, codeDefiningSet_cyclicCodeOfGenPoly hβ hg]
/-- `codeApparentDistAt β (cyclicCodeOfGenPoly n g)` via any `e` with the same defining set. -/
theorem codeApparentDistAt_cyclicCodeOfGenPoly_eq_of_polyDefiningSet_eq {F L : Type*} [Field F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] {β : L} (hβ : IsPrimitiveRoot β n) {g e : F[X]} (hg
    : g ∣ X ^ n - 1) (he : polyDefiningSet n β (e.map (algebraMap F L)) = codeDefiningSet β
    (cyclicCodeOfGenPoly n g)) : codeApparentDistAt β (cyclicCodeOfGenPoly n g) = polyApparentDist
    n (dftPoly n β (e.map (algebraMap F L))) := by
  rw [codeApparentDistAt_cyclicCodeOfGenPoly_eq_definingSetBCHBound hβ hg, ← he,
    polyApparentDist_dftPoly_eq_definingSetBCHBound]
/-- **Camion's equality**: for any cyclic code `C = cyclicCodeOfGenPoly n g` (`g ∣ X ^ n - 1`). -/
theorem maxBCHBound_eq_codeApparentDist {F : Type*} [Field F] (L : Type*) [Field L] [Algebra F L]
    {n : ℕ} [NeZero n] {g : F[X]} (hg : g ∣ X ^ n - 1) : maxBCHBound L (cyclicCodeOfGenPoly n g) =
    codeApparentDist L (cyclicCodeOfGenPoly n g) := by
  rw [maxBCHBound_def, codeApparentDist_def]; congr 1; ext d
  refine exists_congr fun α ↦ and_congr_right fun hα ↦ ?_
  rw [codeApparentDistAt_cyclicCodeOfGenPoly_eq_definingSetBCHBound hα hg]
/-- Lower bound `codeApparentDistAt α C ≤ (C : Set (Fin n → F)).hammingMinDist`. -/
theorem codeApparentDistAt_le_hammingMinDist {F L : Type*} [Field F] [DecidableEq F] [Field L]
    [Algebra F L] {n : ℕ} [NeZero n] (hn : (n : L) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n) (C :
    LinearCode F (Fin n)) : codeApparentDistAt α C ≤ (C : Set (Fin n → F)).hammingMinDist := by
  rcases (C : Set (Fin n → F)).subsingleton_or_nontrivial with hsub | hnt
  · have hbot : C = ⊥ := by
      ext c; refine ⟨fun hc ↦ hsub hc C.zero_mem, fun hc ↦ (Submodule.mem_bot F).mp hc ▸ C.zero_mem⟩
    have hempty : {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ d = polyApparentDist n (dftPoly n α ((codewordToPoly
      c).map (algebraMap F L)))} = ∅ := by
      ext d; simp [hbot]
    rw [codeApparentDistAt_def, hempty, Nat.sInf_empty]; exact Nat.zero_le _
  · obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
    set c := -x + y; have hc_mem : c ∈ C := C.add_mem (C.neg_mem hx) hy
    have hc0 : c ≠ 0 := fun h ↦ hxy (neg_add_eq_zero.mp h)
    have hdeg_c : ((codewordToPoly c).map (algebraMap F L)).natDegree < n := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective]
      exact natDegree_codewordToPoly_lt c
    have hwt_c : polyWeight ((codewordToPoly c).map (algebraMap F L)) = hammingNorm c := by
      rw [polyWeight_def, Polynomial.support_map_of_injective (codewordToPoly c) (algebraMap F
        L).injective, ← polyWeight_def, polyWeight_codewordToPoly]
    calc codeApparentDistAt α C
        ≤ polyApparentDist n (dftPoly n α ((codewordToPoly c).map (algebraMap F L))) := Nat.sInf_le
          ⟨c, hc_mem, hc0, rfl⟩
      _ ≤ polyWeight ((codewordToPoly c).map (algebraMap F L)) :=
        polyApparentDist_dftPoly_le_polyWeight hn hα hdeg_c
      _ = (C : Set (Fin n → F)).hammingMinDist := by
          rw [hwt_c, ← hammingDist_eq_hammingNorm, hdist]
/-- Lower bound `codeApparentDist L C ≤ (C : Set (Fin n → F)).hammingMinDist`. -/
theorem codeApparentDist_le_hammingMinDist {F : Type*} [Field F] [DecidableEq F] (L : Type*) [Field
    L] [Algebra F L] {n : ℕ} [NeZero n] (hn : (n : L) ≠ 0) (C : LinearCode F (Fin n)) :
    codeApparentDist L C ≤ (C : Set (Fin n → F)).hammingMinDist := by
  rw [codeApparentDist_def]
  refine csSup_le' ?_
  rintro d ⟨α, hα, rfl⟩; exact codeApparentDistAt_le_hammingMinDist hn hα C
/-- At `β ∈ optimalRoots L C`, `maxBCHBound L C = d*(φ_{β,g}) ≤ d(C)`. -/
theorem maxBCHBound_eq_polyApparentDist_of_mem_optimalRoots {F L : Type*} [Field F] [DecidableEq F]
    [Field L] [Algebra F L] {n : ℕ} [NeZero n] (hn : (n : L) ≠ 0) {g : F[X]} (hg : g ∣ X ^ n - 1)
    {β : L} (hβ : β ∈ optimalRoots L (cyclicCodeOfGenPoly n g)) : maxBCHBound L
    (cyclicCodeOfGenPoly n g) = polyApparentDist n (dftPoly n β (g.map (algebraMap F L))) ∧
    polyApparentDist n (dftPoly n β (g.map (algebraMap F L))) ≤ (cyclicCodeOfGenPoly n g : Set (Fin
    n → F)).hammingMinDist := by
  have hle := codeApparentDistAt_le_hammingMinDist hn hβ.1 (cyclicCodeOfGenPoly n g)
  rw [codeApparentDistAt_cyclicCodeOfGenPoly_eq_polyApparentDist_dftPoly hβ.1 hg] at hle
  rw [maxBCHBound_eq_codeApparentDist L hg, ← hβ.2,
    codeApparentDistAt_cyclicCodeOfGenPoly_eq_polyApparentDist_dftPoly hβ.1 hg]
  exact ⟨rfl, hle⟩
/-- Sufficient condition for $d(C) = \Delta(C)$ and $\alpha \in \mathcal{R}(C)$. -/
theorem hammingMinDist_eq_maxBCHBound_of_polyApparentDist_dftPoly_eq_polyWeight {F L : Type*}
    [Field F] [DecidableEq F] [Field L] [Algebra F L] {n : ℕ} [NeZero n] (hn : (n : L) ≠ 0) {α : L}
    (hα : IsPrimitiveRoot α n) {g f : F[X]} (hg : g ∣ X ^ n - 1) (hf0 : f ≠ 0) (hf_deg :
    f.natDegree < n) (hgf : g ∣ f) (hdef : polyDefiningSet n α (f.map (algebraMap F L)) =
    codeDefiningSet α (cyclicCodeOfGenPoly n g)) (heq : polyApparentDist n (dftPoly n α (f.map
    (algebraMap F L))) = polyWeight f) : (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist
    = maxBCHBound L (cyclicCodeOfGenPoly n g) ∧ α ∈ optimalRoots L (cyclicCodeOfGenPoly n g) := by
  let cf := polyToCodeword n f
  have hcf_poly : codewordToPoly cf = f := codewordToPoly_polyToCodeword_of_natDegree_lt hf_deg
  have hcf_mem : cf ∈ cyclicCodeOfGenPoly n g := by
    rw [mem_cyclicCodeOfGenPoly, hcf_poly]; exact hgf
  have hcf0 : cf ≠ 0 := fun h0 ↦ hf0 (by rw [← hcf_poly, h0, map_zero])
  have hmin_le : (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist ≤ polyWeight f := by
    rw [polyWeight_eq_hammingNorm_polyToCodeword hf_deg]
    exact Set.hammingMinDist_le_hammingNorm (cyclicCodeOfGenPoly n g).zero_mem hcf_mem hcf0
  have hα_at : codeApparentDistAt α (cyclicCodeOfGenPoly n g) = polyWeight f := by
    rw [codeApparentDistAt_cyclicCodeOfGenPoly_eq_of_polyDefiningSet_eq hα hg hdef, heq]
  have hbdd : BddAbove {d : ℕ | ∃ β : L, IsPrimitiveRoot β n ∧ d = codeApparentDistAt β
    (cyclicCodeOfGenPoly n g)} := ⟨(cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist, by
    rintro d ⟨β, hβ, rfl⟩; exact codeApparentDistAt_le_hammingMinDist hn hβ _⟩
  have hat_le_max : codeApparentDistAt α (cyclicCodeOfGenPoly n g) ≤ codeApparentDist L
    (cyclicCodeOfGenPoly n g) := le_csSup hbdd ⟨α, hα, rfl⟩
  have hmax_le_min : codeApparentDist L (cyclicCodeOfGenPoly n g) ≤ (cyclicCodeOfGenPoly n g : Set
    (Fin n → F)).hammingMinDist := codeApparentDist_le_hammingMinDist L hn _
  rw [maxBCHBound_eq_codeApparentDist L hg, mem_optimalRoots]
  exact ⟨by omega, hα, by omega⟩
/-- The BCH code defining set $\bigcup_{j=0}^{\delta - 2} C_q(b + j)$ of designed distance `δ`. -/
@[expose, nolint defsWithUnderscore]
def bchDefiningSet (q : ℕ) {n : ℕ} (δ : ℕ) (b : ZMod n) : Finset (ZMod n) :=
  (Finset.range (δ - 1)).biUnion fun j ↦ cyclotomicCoset q (b + (j : ZMod n))
/-- Defining equation for `bchDefiningSet`. -/
theorem bchDefiningSet_def (q : ℕ) {n : ℕ} (δ : ℕ) (b : ZMod n) : bchDefiningSet q δ b =
    (Finset.range (δ - 1)).biUnion fun j ↦ cyclotomicCoset q (b + (j : ZMod n)) := rfl
/-- The Bose distance of a defining set `D : Finset (ZMod n)` (maximizing over all primitive
$n$-th roots of unity, i.e., all coprime scalings `u : ZMod n`, and all starting exponents
`b : ZMod n`): the largest `δ ≤ n` such that `D.image (u * ·) = bchDefiningSet q δ b`, or `0` if
`D = Finset.univ` or `D` is not a BCH defining set for any primitive root. -/
@[expose, nolint defsWithUnderscore]
def boseDistance (q : ℕ) {n : ℕ} [NeZero n] (D : Finset (ZMod n)) : ℕ :=
  if D = Finset.univ then 0
  else (Finset.range (n + 1)).sup fun δ ↦
    if ∃ u : ZMod n, Nat.Coprime u.val n ∧ ∃ b : ZMod n,
        D.image (u * ·) = bchDefiningSet q δ b then δ else 0

/-- Defining equation for `boseDistance`. -/
theorem boseDistance_def (q : ℕ) {n : ℕ} [NeZero n] (D : Finset (ZMod n)) :
    boseDistance q D = if D = Finset.univ then 0 else (Finset.range (n + 1)).sup fun δ ↦
      if ∃ u : ZMod n, Nat.Coprime u.val n ∧ ∃ b : ZMod n,
          D.image (u * ·) = bchDefiningSet q δ b then δ else 0 := rfl

private lemma pow_eq_pow_of_natCast_eq {L : Type*} [Monoid L] {n : ℕ} {β : L} (hβ : β ^ n = 1)
    {a b : ℕ} (hab : (a : ZMod n) = (b : ZMod n)) : β ^ a = β ^ b := by
  have hmod : a % n = b % n := by simpa [ZMod.val_natCast] using congrArg ZMod.val hab
  conv_lhs => rw [← Nat.mod_add_div a n, pow_add, pow_mul, hβ, one_pow, mul_one, hmod]
  conv_rhs => rw [← Nat.mod_add_div b n, pow_add, pow_mul, hβ, one_pow, mul_one]

private lemma mem_coprimeCosetReps_of_min {q n : ℕ} [NeZero n] (hq : Nat.Coprime q n)
    {u : ZMod n} (hu : Nat.Coprime u.val n) :
    ∃ a ∈ coprimeCosetReps q n, ∃ j : ℕ, u = a * (q : ZMod n) ^ j := by
  have hne : (cyclotomicCoset q u).Nonempty := ⟨u, self_mem_cyclotomicCoset q u⟩
  obtain ⟨a, ha_mem, ha_min⟩ := Finset.exists_min_image (cyclotomicCoset q u) ZMod.val hne
  obtain ⟨k, _, rfl⟩ := mem_cyclotomicCoset.mp ha_mem
  have hq_unit : IsUnit (q : ZMod n) := (ZMod.isUnit_iff_coprime q n).mpr hq
  have hu_unit : IsUnit u := by
    rw [← ZMod.natCast_zmod_val u]
    exact (ZMod.isUnit_iff_coprime u.val n).mpr hu
  have ha_cop : Nat.Coprime ((q : ZMod n) ^ k * u).val n := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact (hq_unit.pow k).mul hu_unit
  have hcoset_sub : cyclotomicCoset q ((q : ZMod n) ^ k * u) ⊆ cyclotomicCoset q u := by
    intro b hb
    obtain ⟨m, hm⟩ := mem_cyclotomicCoset_iff_exists_pow.mp hb
    rw [mem_cyclotomicCoset_iff_exists_pow]
    exact ⟨m + k, by rw [← hm, pow_add]; ring⟩
  have ha_rep : (q : ZMod n) ^ k * u ∈ coprimeCosetReps q n := by
    rw [coprimeCosetReps_def, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ha_cop, fun b hb ↦ ha_min b (hcoset_sub hb)⟩
  let uq : (ZMod n)ˣ := ZMod.unitOfCoprime q hq
  have huq : (uq : ZMod n) = (q : ZMod n) := ZMod.coe_unitOfCoprime q hq
  have hord_pos : 0 < orderOf uq := orderOf_pos uq
  let r := orderOf uq
  have hq_pow_r : (q : ZMod n) ^ r = 1 := by
    rw [← huq, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have hk_le : k ≤ r * (k / r + 1) := by
    have h1 := Nat.div_add_mod k r
    have h2 := Nat.mod_lt k hord_pos
    nlinarith
  let j := r * (k / r + 1) - k
  have hkj : k + j = r * (k / r + 1) := Nat.add_sub_of_le hk_le
  refine ⟨(q : ZMod n) ^ k * u, ha_rep, j, ?_⟩
  calc u = u * 1 := (mul_one u).symm
    _ = u * ((q : ZMod n) ^ r) ^ (k / r + 1) := by rw [hq_pow_r, one_pow]
    _ = u * (q : ZMod n) ^ (r * (k / r + 1)) := by rw [pow_mul]
    _ = u * (q : ZMod n) ^ (k + j) := by rw [hkj]
    _ = ((q : ZMod n) ^ k * u) * (q : ZMod n) ^ j := by rw [pow_add]; ring

/-- For a union of $q$-cyclotomic cosets `D` with `Nat.Coprime q n`, `boseDistance q D` reduces
to checking only the coset representatives `a ∈ coprimeCosetReps q n`. -/
theorem boseDistance_eq_sup_coprimeCosetReps {q n : ℕ} [NeZero n] (hq : Nat.Coprime q n)
    {D : Finset (ZMod n)} (hD : IsUnionOfCyclotomicCosets q D) :
    boseDistance q D = if D = Finset.univ then 0 else (Finset.range (n + 1)).sup fun δ ↦
      if ∃ a ∈ coprimeCosetReps q n, ∃ b : ZMod n,
          D.image (a * ·) = bchDefiningSet q δ b then δ else 0 := by
  rw [boseDistance_def]
  split_ifs with hDu
  · rfl
  · congr 1; ext δ
    congr 1
    refine propext ⟨fun ⟨u, hu, b, hEq⟩ ↦ ?_, fun ⟨a, ha, b, hEq⟩ ↦ ?_⟩
    · obtain ⟨a, ha, j, rfl⟩ := mem_coprimeCosetReps_of_min hq hu
      refine ⟨a, ha, b, ?_⟩
      rw [← hEq]
      calc D.image (a * ·)
          = (D.image (fun x ↦ (q : ZMod n) ^ j * x)).image (a * ·) := by
            rw [image_q_pow_mul_eq_self hq hD j]
        _ = D.image ((a * (q : ZMod n) ^ j) * ·) := by
            ext y; simp only [Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, by ring⟩
            · rintro ⟨x, hx, rfl⟩; exact ⟨(q : ZMod n) ^ j * x, ⟨x, hx, rfl⟩, by ring⟩
    · exact ⟨a, (Finset.mem_filter.mp (coprimeCosetReps_def q n ▸ ha)).2.1, b, hEq⟩

/-- `boseDistance q D` is bounded above by the maximum BCH bound over all coprime scalings. -/
theorem boseDistance_le_definingSetBCHBound_of_coprime {q n : ℕ} [NeZero n] (hq : Nat.Coprime q n)
    {D : Finset (ZMod n)} (hD : IsUnionOfCyclotomicCosets q D) (hDu : D ≠ Finset.univ) :
    boseDistance q D ≤ (coprimeCosetReps q n).sup fun a ↦
      definingSetBCHBound (D.image (a * ·)) := by
  rw [boseDistance_eq_sup_coprimeCosetReps hq hD]
  simp only [hDu, ↓reduceIte]
  refine Finset.sup_le fun δ _ ↦ ?_
  split_ifs with h
  · obtain ⟨a, ha, b, hEq⟩ := h
    have ha_cop : Nat.Coprime a.val n :=
      (Finset.mem_filter.mp (coprimeCosetReps_def q n ▸ ha)).2.1
    have ha_unit : IsUnit a := by
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.isUnit_iff_coprime a.val n).mpr ha_cop
    have hmul_inj : Function.Injective (fun x : ZMod n ↦ a * x) :=
      ha_unit.mul_right_injective
    have hau : D.image (a * ·) ≠ Finset.univ := by
      intro hu
      have hcard := congrArg Finset.card hu
      rw [Finset.card_image_of_injective D hmul_inj, Finset.card_univ] at hcard
      exact hDu (Finset.eq_univ_of_card D hcard)
    rcases Nat.eq_zero_or_pos δ with rfl | hδ
    · exact Nat.zero_le _
    · have hle : δ ≤ definingSetBCHBound (D.image (a * ·)) := by
        rw [hEq]
        have hne_bch : bchDefiningSet q δ b ≠ Finset.univ := hEq ▸ hau
        rw [definingSetBCHBound_def]
        simp only [hne_bch, ↓reduceIte]
        have hδn : δ - 1 < n := by
          by_contra hge
          have hge' : n ≤ δ - 1 := by omega
          apply hne_bch
          ext x
          simp only [Finset.mem_univ, iff_true, bchDefiningSet_def, Finset.mem_biUnion,
            Finset.mem_range]
          refine ⟨(x - b).val, lt_of_lt_of_le (x - b).val_lt hge', ?_⟩
          have : b + ((x - b).val : ZMod n) = x := by simp
          rw [this]
          exact self_mem_cyclotomicCoset q x
        have hmem : ∀ j < δ - 1, b + (j : ZMod n) ∈ bchDefiningSet q δ b := fun j hj ↦ by
          rw [bchDefiningSet_def, Finset.mem_biUnion]
          exact ⟨j, Finset.mem_range.mpr hj, self_mem_cyclotomicCoset q _⟩
        have hsup := Finset.le_sup (f := fun m : ℕ ↦
          if ∃ b' : ZMod n, ∀ j < m, b' + (j : ZMod n) ∈ bchDefiningSet q δ b then m + 1 else 0)
          (Finset.mem_range.mpr hδn)
        have hex : ∃ b' : ZMod n, ∀ j < δ - 1, b' + (j : ZMod n) ∈ bchDefiningSet q δ b :=
          ⟨b, hmem⟩
        simp only [hex, ↓reduceIte] at hsup
        omega
      exact hle.trans (Finset.le_sup (f := fun a ↦ definingSetBCHBound (D.image (a * ·))) ha)
  · exact Nat.zero_le _

/-- Reduction of `maxBCHBound L C` to `coprimeCosetReps (Fintype.card F) n` (Remark 1 / Eq. (4)):
when `(n : F) ≠ 0` and `IsPrimitiveRoot α n`, `maxBCHBound L C` equals the sup of
`definingSetBCHBound ((codeDefiningSet α C).image (a * ·))` over `a ∈ coprimeCosetReps |F| n`. -/
theorem maxBCHBound_eq_sup_coprimeCosetReps {F L : Type*} [Field F] [Fintype F] [Field L]
    [Algebra F L] {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n)
    (C : LinearCode F (Fin n)) :
    maxBCHBound L C = (coprimeCosetReps (Fintype.card F) n).sup fun a ↦
      definingSetBCHBound ((codeDefiningSet α C).image (a * ·)) := by
  have hq : Nat.Coprime (Fintype.card F) n := coprime_card_of_natCast_ne_zero hn
  rw [maxBCHBound_def]
  refine le_antisymm (csSup_le ⟨_, α, hα, rfl⟩ ?_) ?_
  · rintro d ⟨β, hβ, rfl⟩
    obtain ⟨k, _, hβk⟩ := hβ.eq_pow_of_pow_eq_one hα.pow_eq_one
    have hk_cop : Nat.Coprime k n := (hβ.pow_iff_coprime (NeZero.pos n) k).mp (hβk ▸ hα)
    have hkv : Nat.Coprime (k : ZMod n).val n := by
      simpa using (ZMod.isUnit_iff_coprime _ n).mp ((ZMod.isUnit_iff_coprime k n).mpr hk_cop)
    obtain ⟨a, ha, j, hka⟩ := mem_coprimeCosetReps_of_min hq hkv
    have ha_cop : Nat.Coprime a.val n :=
      (Finset.mem_filter.mp (coprimeCosetReps_def (Fintype.card F) n ▸ ha)).2.1
    have hβ_pow : β ^ (a.val * (Fintype.card F) ^ j) = α := by
      have hcast : ((a.val * (Fintype.card F) ^ j : ℕ) : ZMod n) = (k : ZMod n) := by
        push_cast; simp [← hka]
      exact (pow_eq_pow_of_natCast_eq hβ.pow_eq_one hcast).trans hβk
    rw [codeDefiningSet_of_pow_mul_q_pow_eq hq hβ.pow_eq_one ha_cop j hβ_pow C]
    exact Finset.le_sup (f := fun a ↦ definingSetBCHBound ((codeDefiningSet α C).image (a * ·))) ha
  · refine Finset.sup_le fun a ha ↦ ?_
    have ha_cop : Nat.Coprime a.val n :=
      (Finset.mem_filter.mp (coprimeCosetReps_def (Fintype.card F) n ▸ ha)).2.1
    let ua : (ZMod n)ˣ := ZMod.unitOfCoprime a.val ha_cop
    let m := (ua⁻¹ : (ZMod n)ˣ).val.val
    have hm_cop : Nat.Coprime m n :=
      (ZMod.isUnit_iff_coprime m n).mp (by
        have : (m : ZMod n) = (ua⁻¹ : (ZMod n)ˣ) := by simp [m]
        rw [this]; exact Units.isUnit _)
    let β : L := α ^ m
    have hβ : IsPrimitiveRoot β n := (hα.pow_iff_coprime (NeZero.pos n) m).mpr hm_cop
    have hβa : β ^ a.val = α := by
      dsimp [β]
      rw [← pow_mul]
      have hmul1 : ((m * a.val : ℕ) : ZMod n) = (1 : ℕ) := by
        push_cast
        have hm' : (m : ZMod n) = ((ua⁻¹ : (ZMod n)ˣ) : ZMod n) := by simp [m]
        have ha' : (a.val : ZMod n) = (ua : ZMod n) := by simp [ua]
        rw [hm', ha', ← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact (pow_eq_pow_of_natCast_eq hα.pow_eq_one hmul1).trans (pow_one α)
    have hbdd : BddAbove {d : ℕ | ∃ γ : L, IsPrimitiveRoot γ n ∧
        d = definingSetBCHBound (codeDefiningSet γ C)} :=
      ⟨n, by
        rintro d ⟨γ, _, rfl⟩
        rw [definingSetBCHBound_def]
        split_ifs
        · exact Nat.zero_le _
        · exact Finset.sup_le fun m hm ↦ by
            split_ifs <;> [exact Finset.mem_range.mp hm; exact Nat.zero_le _]⟩
    rw [← codeDefiningSet_of_pow_eq hβ.pow_eq_one ha_cop hβa C]
    exact le_csSup hbdd ⟨β, hβ, rfl⟩

/-- Witness criterion for `definingSetBCHBound D = m + 1`. -/
theorem definingSetBCHBound_eq_of_run {n : ℕ} [NeZero n] {D : Finset (ZMod n)} {m : ℕ}
    (hmn : m < n) (c₀ b₀ : ZMod n) (h : c₀ ∉ D ∧ (∀ j ∈ Finset.range m, b₀ + (j : ZMod n) ∈ D) ∧
      ∀ b ∈ D, ∃ j ∈ Finset.range m, b + ((j + 1 : ℕ) : ZMod n) ∉ D) :
    definingSetBCHBound D = m + 1 := by
  rcases h with ⟨hc₀, hb₀, hno⟩
  have hne : D ≠ Finset.univ := fun hu ↦ hc₀ (hu ▸ Finset.mem_univ c₀)
  rw [definingSetBCHBound_def]; simp only [hne, ↓reduceIte]
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) ?_
  · split_ifs with hk
    · obtain ⟨b, hb⟩ := hk; by_contra hgt
      obtain ⟨j, hj, hj_not⟩ := hno b (by simpa using hb 0 (by omega))
      exact hj_not (hb (j + 1) (by rw [Finset.mem_range] at hj; omega))
    · exact Nat.zero_le _
  · have hex : ∃ b : ZMod n, ∀ j < m, b + (j : ZMod n) ∈ D :=
      ⟨b₀, fun j hj ↦ hb₀ j (Finset.mem_range.mpr hj)⟩
    have hle := Finset.le_sup (f := fun k : ℕ ↦
      if ∃ b : ZMod n, ∀ j < k, b + (j : ZMod n) ∈ D then k + 1 else 0) (Finset.mem_range.mpr hmn)
    simp only [hex, ↓reduceIte] at hle; exact hle

/-- Concrete coset and BCH bound verification for $n = 41, q = 2$. -/
theorem example_remark_one_n41 : coprimeCosetReps 2 41 = {1, 3} ∧ (cyclotomicCoset 2 (1 : ZMod
    41)).card = 20 ∧ (cyclotomicCoset 2 (1 : ZMod 41)).image ((3 : ZMod 41) * ·) = cyclotomicCoset
    2 (3 : ZMod 41) ∧ ({1, 2} : Finset (ZMod 41)) ⊆ cyclotomicCoset 2 (1 : ZMod 41) ∧ ({8, 9, 10} :
    Finset (ZMod 41)) ⊆ cyclotomicCoset 2 (1 : ZMod 41) ∧ ({11, 12, 13, 14, 15} : Finset (ZMod 41))
    ⊆ cyclotomicCoset 2 (3 : ZMod 41) ∧ definingSetBCHBound (cyclotomicCoset 2 (1 : ZMod 41)) = 4 ∧
    definingSetBCHBound (cyclotomicCoset 2 (3 : ZMod 41)) = 6 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    definingSetBCHBound_eq_of_run (by decide) 0 8 (by decide),
    definingSetBCHBound_eq_of_run (by decide) 0 11 (by decide)⟩
/-- Concrete verification for $q = 2, n = 21$. -/
theorem example_two_n21_bose_lt_bch : coprimeCosetReps 2 21 = {1, 5} ∧ bchDefiningSet 2 4 (6 : ZMod
    21) = cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 7 ∧ (bchDefiningSet 2 4 (6
    : ZMod 21)).image ((5 : ZMod 21) * ·) = cyclotomicCoset 2 5 ∪ cyclotomicCoset 2 7 ∪
    cyclotomicCoset 2 9 ∧ boseDistance 2 (bchDefiningSet 2 4 (6 : ZMod 21)) = 4 ∧
    definingSetBCHBound (bchDefiningSet 2 4 (6 : ZMod 21)) = 5 ∧ definingSetBCHBound
    ((bchDefiningSet 2 4 (6 : ZMod 21)).image ((5 : ZMod 21) * ·)) = 5 := by
  have hreps : coprimeCosetReps 2 21 = {1, 5} := by decide
  have hbch1 : definingSetBCHBound (bchDefiningSet 2 4 (6 : ZMod 21)) = 5 :=
    definingSetBCHBound_eq_of_run (by decide) 0 1 (by decide)
  have hbch5 : definingSetBCHBound ((bchDefiningSet 2 4 (6 : ZMod 21)).image ((5 : ZMod 21) * ·)) =
      5 := definingSetBCHBound_eq_of_run (by decide) 0 17 (by decide)
  have hbose : boseDistance 2 (bchDefiningSet 2 4 (6 : ZMod 21)) = 4 := by
    set D := bchDefiningSet 2 4 (6 : ZMod 21)
    have hcos : IsUnionOfCyclotomicCosets 2 D := by
      rw [isUnionOfCyclotomicCosets_def]; decide
    have hDu : D ≠ Finset.univ := by decide
    have hc6 : ∀ a : ZMod 21,
        cyclotomicCoset 2 a = (Finset.range 6).image fun k ↦ (2 : ZMod 21) ^ k * a :=
      cyclotomicCoset_eq_image_range (by decide) (by decide)
    have hle5 : boseDistance 2 D ≤ 5 := by
      refine (boseDistance_le_definingSetBCHBound_of_coprime (by decide) hcos hDu).trans ?_
      rw [hreps]
      simp [hbch1, hbch5]
    have hge4 : 4 ≤ boseDistance 2 D := by
      rw [boseDistance_def]
      simp only [hDu, ↓reduceIte]
      have hsup := Finset.le_sup (f := fun δ ↦ if ∃ u : ZMod 21, Nat.Coprime u.val 21 ∧
        ∃ b : ZMod 21, D.image (u * ·) = bchDefiningSet 2 δ b then δ else 0)
        (Finset.mem_range.mpr (by decide : 4 < 22))
      have hex4 : ∃ u : ZMod 21, Nat.Coprime u.val 21 ∧
          ∃ b : ZMod 21, D.image (u * ·) = bchDefiningSet 2 4 b :=
        ⟨1, by decide, 6, by simp [D]⟩
      simpa [hex4] using hsup
    have hne5 : boseDistance 2 D ≠ 5 := by
      intro h5
      rw [boseDistance_eq_sup_coprimeCosetReps (by decide) hcos, hreps] at h5
      simp only [hDu, ↓reduceIte] at h5
      have hsup5 : (Finset.range (21 + 1)).sup (fun δ ↦
          if ∃ a ∈ ({1, 5} : Finset (ZMod 21)), ∃ b : ZMod 21,
            D.image (a * ·) = bchDefiningSet 2 δ b then δ else 0) ≤ 4 := by
        refine Finset.sup_le fun δ hδ ↦ ?_
        split_ifs with hex
        · obtain ⟨a, ha, b, hEq⟩ := hex
          have hδ5 : δ ≤ 5 := by
            have hmem := Finset.le_sup (f := fun δ ↦ if ∃ a ∈ ({1, 5} : Finset (ZMod 21)),
              ∃ b : ZMod 21, D.image (a * ·) = bchDefiningSet 2 δ b then δ else 0) hδ
            have hex' : ∃ a ∈ ({1, 5} : Finset (ZMod 21)), ∃ b : ZMod 21,
                D.image (a * ·) = bchDefiningSet 2 δ b := ⟨a, ha, b, hEq⟩
            simp only [hex', ↓reduceIte] at hmem
            rw [h5] at hmem
            exact hmem
          by_contra hgt
          have hδ_eq5 : δ = 5 := by omega
          subst hδ_eq5
          have hnot5 : ∀ a ∈ ({1, 5} : Finset (ZMod 21)), ∀ b : ZMod 21,
              D.image (a * ·) ≠ bchDefiningSet 2 5 b := by
            dsimp [D]; simp only [bchDefiningSet_def, hc6]; decide
          exact hnot5 a ha b hEq
        · exact Nat.zero_le _
      rw [h5] at hsup5
      exact absurd hsup5 (by decide)
    omega
  exact ⟨hreps, by decide, by decide, hbose, hbch1, hbch5⟩
/-- Concrete verification for $q = 2, n = 17$. -/
theorem example_eight_n17 : coprimeCosetReps 2 17 = {1, 3} ∧ cyclotomicCoset 2 (1 : ZMod 17) = {1,
    2, 4, 8, 9, 13, 15, 16} ∧ polyApparentDist 17 (indicatorPoly (R := ZMod 2) 17 (cyclotomicCoset
    2 (1 : ZMod 17))ᶜ) = 3 ∧
    polyApparentDist 17 (indicatorPoly (R := ZMod 2) 17 (cyclotomicCoset 2 (3 : ZMod 17))ᶜ) = 4 :=
      by
  rw [polyApparentDist_indicatorPoly, polyApparentDist_indicatorPoly]; decide
/-- Concrete verification for $q = 2, n = 21$ with $D = C_2(1) \cup C_2(3) \cup C_2(7)$. -/
theorem example_ten_n21 :
    let D : Finset (ZMod 21) := cyclotomicCoset 2 1 ∪ cyclotomicCoset 2 3 ∪ cyclotomicCoset 2 7
    Dᶜ = {0, 5, 9, 10, 13, 15, 17, 18, 19, 20} ∧
    (D.image ((5 : ZMod 21) * ·))ᶜ = {0, 1, 2, 3, 4, 6, 8, 11, 12, 16} ∧
    polyApparentDist 21 (indicatorPoly (R := ZMod 2) 21 Dᶜ) = 5 ∧
    polyApparentDist 21 (indicatorPoly (R := ZMod 2) 21 (D.image ((5 : ZMod 21) * ·))ᶜ) = 5 := by
  dsimp only; rw [polyApparentDist_indicatorPoly, polyApparentDist_indicatorPoly]; decide
end CodeApparentDistAndBCH

end Papers.arxiv_2402_03965
