module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Restricted van der Waerden
   Theorem for Nilprogressions", arXiv:2408.13974, https://arxiv.org/abs/2408.13974, DOI:
   https://doi.org/10.37236/13512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Nilpotent
public import Papers.arxiv_2408_13974.Nilprogression

import PaperLib.Combinatorics.Ramsey.BergelsonLeibman
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Unconditional Step-Two Restricted van der Waerden Theorem for Nilprogressions of Arbitrary Rank

While literal Conjecture 1.2 (`\label{c}`, lines 130--132 of `arXiv:2408.13974`) at nilpotency step
$s = k = 1$ fails for all ranks $d \ge 2$ because every $1$-step nilpotent group is abelian
(`not_restrictedNilprogressionVdW_one`), raising the nilpotency step by one to $s = k + 1 = 2$
restores non-commutativity while preserving the universal step-$2$ obstruction to non-degenerate
nilprogressions of length $k + 1 = 2$ (`not_isNondegNilprogression_step_two`).

This module proves `RestrictedNilprogressionVdW 2 1 d` unconditionally for all ranks $d \ge 2$ in
standard Lean axioms:

1. **The $d$-generator free $2$-step nilpotent group (`FreeStepTwoGroup d`)**: Realized in Mal'cev
   coordinates `(abel : Fin d → ℤ, comm : OrderedPair d → ℤ)` with group law
   $(u_1, c_1) \cdot (u_2, c_2) = (u_1 + u_2,\, c_1 + c_2 + (u_1)_i (u_2)_j)$, standard generators
   `freeStepTwoGen d r`, exact $d$-element generation (`hasExactGenerators_freeStepTwoGroup`), and
   exact nilpotency class $2$ for $d \ge 2$ (`nilpotencyClass_freeStepTwoGroup`).
2. **Cross-term cancellation and word injectivity on $\Sigma_{<2}$**: Conjugating
   $(n e_r,\, -\mathbf{1}_{r = j}\, n a_i)$ by any basepoint $a \in \mathrm{FreeStepTwoGroup}(d)$
   produces steps `shiftedStepTwoGen a n` whose word evaluations satisfy
   `evalWord (shiftedStepTwoGen a n) w * a = ⟨a.abel + n · count, a.comm + n^2 · pairOrderCount⟩`,
   cancelling all linear basepoint cross-terms identically (`evalWord_shiftedStepTwoGen_mul`).
   Combining pairwise two-letter projections (`pairOrderCount_eq_of_pairFilter`) with
   `eq_of_forall_pairFilter_eq` yields injectivity on `boundedWords d 2` for every $n \ne 0$
   (`injOn_shiftedStepTwoGen_evalWord`).
3. **Unconditional Ramsey resolution via multidimensional Bergelson--Leibman**: Applying
   `Combinatorics.exists_mono_poly_int_pi` to the zero-constant linear/quadratic polynomial family
   `{n · count r, n^2 · pairOrderCount p : w ∈ boundedWords d 2}` proves that every finite coloring
   and every finite partition of `FreeStepTwoGroup d` contains a monochromatic non-degenerate
   nilprogression of step $2$, length $1$, and rank $d$, establishing
   `restrictedNilprogressionVdW_two_one` and its exact-class refinement
   `exists_exact_class_two_restrictedNilprogressionVdW_one` for all $d \ge 2$.

## Main declarations

- `Papers.«arxiv-2408.13974».FreeStepTwoGroup`,
  `Papers.«arxiv-2408.13974».instGroupFreeStepTwoGroup`,
  `Papers.«arxiv-2408.13974».freeStepTwoGen`,
  `Papers.«arxiv-2408.13974».commutatorElement_freeStepTwoGroup`,
  `Papers.«arxiv-2408.13974».commutatorElement_freeStepTwoGen`,
  `Papers.«arxiv-2408.13974».closure_range_freeStepTwoGen`,
  `Papers.«arxiv-2408.13974».hasExactGenerators_freeStepTwoGroup`,
  `Papers.«arxiv-2408.13974».lowerCentralSeries_freeStepTwoGroup_two`,
  `Papers.«arxiv-2408.13974».isNilpotent_freeStepTwoGroup`,
  `Papers.«arxiv-2408.13974».nilpotencyClass_freeStepTwoGroup_le_two`,
  `Papers.«arxiv-2408.13974».nilpotencyClass_freeStepTwoGroup`.
- `Papers.«arxiv-2408.13974».pairOrderCount`,
  `Papers.«arxiv-2408.13974».shiftedStepTwoGen`,
  `Papers.«arxiv-2408.13974».evalWord_shiftedStepTwoGen_mul`,
  `Papers.«arxiv-2408.13974».pairOrderCount_eq_of_pairFilter`,
  `Papers.«arxiv-2408.13974».injOn_shiftedStepTwoGen_evalWord`,
  `Papers.«arxiv-2408.13974».injOn_freeStepTwoGen_evalWord`,
  `Papers.«arxiv-2408.13974».isNondegNilprogression_freeStepTwoGen`.
- `Papers.«arxiv-2408.13974».exists_mono_nondegNilprogression_freeStepTwoGroup_coloring`,
  `Papers.«arxiv-2408.13974».exists_mono_nondegNilprogression_freeStepTwoGroup_partition`,
  `Papers.«arxiv-2408.13974».restrictedNilprogressionVdW_two_one`,
  `Papers.«arxiv-2408.13974».exists_exact_class_two_restrictedNilprogressionVdW_one`,
  `Papers.«arxiv-2408.13974».restrictedNilprogressionVdW_two_one_rank_two`,
  `Papers.«arxiv-2408.13974».restrictedNilprogressionVdW_two_one_rank_three`,
  `Papers.«arxiv-2408.13974».restrictedNilprogressionVdW_two_one_rank_four`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.13974`):
- Conjecture 1.2 (`\label{c}`, lines 130--132): `restrictedNilprogressionVdW_two_one` and
  `exists_exact_class_two_restrictedNilprogressionVdW_one` establish the sharp step-repaired
  ($s = k + 1 = 2$) restricted van der Waerden theorem at progression length $k = 1$ unconditionally
  for all ranks $d \ge 2$ (both even and odd).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2408_13974

/-! ### 1. The `d`-generator free `2`-step nilpotent group `FreeStepTwoGroup d` -/

section FreeStepTwoGroup

/-- Elements of the free `2`-step nilpotent group on `d` generators in Mal'cev coordinates:
`abel : Fin d → ℤ` records abelianization coordinates in `ℤ^d`, and `comm : OrderedPair d → ℤ`
records basic commutator coordinates for ordered index pairs `i < j`. -/
@[ext]
structure FreeStepTwoGroup (d : ℕ) where
  /-- Abelianization coordinate vector in `Fin d → ℤ`. -/
  abel : Fin d → ℤ
  /-- Basic commutator coordinate vector in `OrderedPair d → ℤ`. -/
  comm : OrderedPair d → ℤ
  deriving DecidableEq

/-- Identity element `(0, 0)` of `FreeStepTwoGroup d`. -/
instance instOneFreeStepTwoGroup (d : ℕ) : One (FreeStepTwoGroup d) where
  one := ⟨0, 0⟩

/-- Mal'cev group multiplication on `FreeStepTwoGroup d`. -/
instance instMulFreeStepTwoGroup (d : ℕ) : Mul (FreeStepTwoGroup d) where
  mul x y := ⟨x.abel + y.abel, fun p ↦ x.comm p + y.comm p + x.abel p.1.1 * y.abel p.1.2⟩

/-- Mal'cev group inversion on `FreeStepTwoGroup d`. -/
instance instInvFreeStepTwoGroup (d : ℕ) : Inv (FreeStepTwoGroup d) where
  inv x := ⟨-x.abel, fun p ↦ -x.comm p + x.abel p.1.1 * x.abel p.1.2⟩

@[simp]
theorem one_abel (d : ℕ) : (1 : FreeStepTwoGroup d).abel = 0 := by rfl

@[simp]
theorem one_comm (d : ℕ) : (1 : FreeStepTwoGroup d).comm = 0 := by rfl

@[simp]
theorem mul_abel {d : ℕ} (x y : FreeStepTwoGroup d) : (x * y).abel = x.abel + y.abel := by rfl

@[simp]
theorem mul_comm_apply {d : ℕ} (x y : FreeStepTwoGroup d) (p : OrderedPair d) :
    (x * y).comm p = x.comm p + y.comm p + x.abel p.1.1 * y.abel p.1.2 := by rfl

@[simp]
theorem inv_abel {d : ℕ} (x : FreeStepTwoGroup d) : x⁻¹.abel = -x.abel := by rfl

@[simp]
theorem inv_comm_apply {d : ℕ} (x : FreeStepTwoGroup d) (p : OrderedPair d) :
    x⁻¹.comm p = -x.comm p + x.abel p.1.1 * x.abel p.1.2 := by rfl

/-- Group structure on `FreeStepTwoGroup d` given by Mal'cev multiplication
`(u₁, c₁) * (u₂, c₂) = (u₁ + u₂, fun (i, j) ↦ c₁ (i, j) + c₂ (i, j) + u₁ i * u₂ j)`. -/
instance instGroupFreeStepTwoGroup (d : ℕ) : Group (FreeStepTwoGroup d) where
  mul_assoc x y z := by
    ext p
    · exact add_assoc (x.abel p) (y.abel p) (z.abel p)
    · simp only [mul_comm_apply, mul_abel, Pi.add_apply]
      ring
  one_mul x := by
    ext p
    · exact zero_add (x.abel p)
    · simp only [mul_comm_apply, one_comm, one_abel, Pi.zero_apply]
      ring
  mul_one x := by
    ext p
    · exact add_zero (x.abel p)
    · simp only [mul_comm_apply, one_comm, one_abel, Pi.zero_apply]
      ring
  inv_mul_cancel x := by
    ext p
    · exact neg_add_cancel (x.abel p)
    · simp only [mul_comm_apply, inv_comm_apply, inv_abel, one_comm, Pi.neg_apply, Pi.zero_apply]
      ring

/-- The `r`-th standard generator `(e_r, 0)` of `FreeStepTwoGroup d`. -/
def freeStepTwoGen (d : ℕ) (r : Fin d) : FreeStepTwoGroup d :=
  ⟨Pi.single r 1, 0⟩

/-- Definitional equality for `freeStepTwoGen`. -/
theorem freeStepTwoGen_def (d : ℕ) (r : Fin d) :
    freeStepTwoGen d r = ⟨Pi.single r 1, 0⟩ := by rfl

@[simp]
theorem freeStepTwoGen_abel (d : ℕ) (r : Fin d) :
    (freeStepTwoGen d r).abel = Pi.single r 1 := by rfl

@[simp]
theorem freeStepTwoGen_comm (d : ℕ) (r : Fin d) :
    (freeStepTwoGen d r).comm = 0 := by rfl

/-- The standard generators `freeStepTwoGen d : Fin d → FreeStepTwoGroup d` are pairwise
distinct. -/
theorem injective_freeStepTwoGen (d : ℕ) : Function.Injective (freeStepTwoGen d) := by
  intro r₁ r₂ h
  by_contra hne
  have h1 : (freeStepTwoGen d r₁).abel r₁ = (freeStepTwoGen d r₂).abel r₁ := by
    rw [h]
  simp [Pi.single_eq_of_ne hne] at h1

/-- Every element `g : FreeStepTwoGroup d` with `g.abel = 0` belongs to the center of
`FreeStepTwoGroup d`. -/
theorem mem_center_of_abel_eq_zero {d : ℕ} {g : FreeStepTwoGroup d} (hg : g.abel = 0) :
    g ∈ Subgroup.center (FreeStepTwoGroup d) := by
  rw [Subgroup.mem_center_iff]
  intro x
  ext p
  · simp [hg]
  · simp [hg, add_comm]

/-- Explicit Mal'cev coordinate formula for the group commutator `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹` in
`FreeStepTwoGroup d`. -/
theorem commutatorElement_freeStepTwoGroup {d : ℕ} (x y : FreeStepTwoGroup d) :
    ⁅x, y⁆ = ⟨0, fun p ↦ x.abel p.1.1 * y.abel p.1.2 - y.abel p.1.1 * x.abel p.1.2⟩ := by
  rw [commutatorElement_def]
  ext p
  · simp
  · simp
    ring

/-- For every ordered pair `p : OrderedPair d`, the commutator of the corresponding standard
generators `freeStepTwoGen d p.1.1` and `freeStepTwoGen d p.1.2` equals the basic central
commutator `⟨0, Pi.single p 1⟩`. -/
theorem commutatorElement_freeStepTwoGen {d : ℕ} (p : OrderedPair d) :
    ⁅freeStepTwoGen d p.1.1, freeStepTwoGen d p.1.2⁆ = ⟨0, Pi.single p 1⟩ := by
  rw [commutatorElement_freeStepTwoGroup]
  ext r
  · rfl
  · simp only [freeStepTwoGen_abel]
    have hsecond :
        (Pi.single p.1.2 (1 : ℤ) : Fin d → ℤ) r.1.1 *
          (Pi.single p.1.1 (1 : ℤ) : Fin d → ℤ) r.1.2 = 0 := by
      by_cases h1 : r.1.1 = p.1.2
      · have h2 : r.1.2 ≠ p.1.1 := by
          intro h2
          exact lt_asymm p.2 (by simpa [h1, h2] using r.2)
        simp [Pi.single_eq_of_ne h2]
      · simp [Pi.single_eq_of_ne h1]
    rw [hsecond, sub_zero]
    by_cases hrp : r = p
    · subst hrp
      simp
    · rw [Pi.single_eq_of_ne hrp]
      by_cases h1 : r.1.1 = p.1.1
      · have h2 : r.1.2 ≠ p.1.2 := by
          intro h2
          apply hrp
          exact Subtype.ext (Prod.ext h1 h2)
        simp [Pi.single_eq_of_ne h2]
      · simp [Pi.single_eq_of_ne h1]

private lemma single_abel_mul {d : ℕ} (r : Fin d) (a b : ℤ) :
    (⟨Pi.single r a, 0⟩ : FreeStepTwoGroup d) * ⟨Pi.single r b, 0⟩ =
      ⟨Pi.single r (a + b), 0⟩ := by
  ext s
  · simp [Pi.single_add]
  · simp only [mul_comm_apply, Pi.zero_apply, zero_add]
    by_cases h1 : s.1.1 = r
    · have h2 : s.1.2 ≠ r := by
        intro h2
        exact s.2.ne (h1.trans h2.symm)
      simp [Pi.single_eq_of_ne h2]
    · simp [Pi.single_eq_of_ne h1]

private lemma freeStepTwoGen_npow {d : ℕ} (r : Fin d) (n : ℕ) :
    freeStepTwoGen d r ^ n = ⟨Pi.single r (n : ℤ), 0⟩ := by
  induction n with
  | zero =>
    ext s <;> simp
  | succ n ih =>
    rw [pow_succ, ih, freeStepTwoGen_def, single_abel_mul]
    push_cast
    rfl

private lemma freeStepTwoGen_zpow {d : ℕ} (r : Fin d) (z : ℤ) :
    freeStepTwoGen d r ^ z = ⟨Pi.single r z, 0⟩ := by
  cases z with
  | ofNat n =>
    simpa using freeStepTwoGen_npow r n
  | negSucc n =>
    rw [zpow_negSucc, freeStepTwoGen_npow]
    ext s
    · by_cases hs : s = r
      · subst hs
        simp [Int.negSucc_eq]
      · simp [Pi.single_eq_of_ne hs]
    · simp only [inv_comm_apply, Pi.zero_apply, neg_zero, zero_add]
      by_cases h1 : s.1.1 = r
      · have h2 : s.1.2 ≠ r := by
          intro h2
          exact s.2.ne (h1.trans h2.symm)
        simp [Pi.single_eq_of_ne h2]
      · simp [Pi.single_eq_of_ne h1]

private lemma central_npow {d : ℕ} (c : OrderedPair d → ℤ) (n : ℕ) :
    (⟨0, c⟩ : FreeStepTwoGroup d) ^ n = ⟨0, (n : ℤ) • c⟩ := by
  induction n with
  | zero =>
    ext s <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext s
    · simp
    · simp
      ring

private lemma central_zpow {d : ℕ} (c : OrderedPair d → ℤ) (z : ℤ) :
    (⟨0, c⟩ : FreeStepTwoGroup d) ^ z = ⟨0, z • c⟩ := by
  cases z with
  | ofNat n =>
    simpa using central_npow c n
  | negSucc n =>
    rw [zpow_negSucc, central_npow]
    ext s
    · simp
    · simp [Int.negSucc_eq]
      ring

private lemma exists_mem_closure_abel_eq {d : ℕ} (u : Fin d → ℤ) :
    ∃ h ∈ Subgroup.closure (Set.range (freeStepTwoGen d)), h.abel = u := by
  let H := Subgroup.closure (Set.range (freeStepTwoGen d))
  have hfin : ∀ s : Finset (Fin d),
      ∃ h ∈ H, h.abel = ∑ r ∈ s, Pi.single r (u r) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, H.one_mem, by simp⟩
    | @insert r s hrs ih =>
      obtain ⟨h₀, hh₀, habel⟩ := ih
      have hgen : freeStepTwoGen d r ^ u r ∈ H :=
        H.zpow_mem (Subgroup.subset_closure ⟨r, rfl⟩) (u r)
      refine ⟨freeStepTwoGen d r ^ u r * h₀, H.mul_mem hgen hh₀, ?_⟩
      rw [mul_abel, freeStepTwoGen_zpow, habel, Finset.sum_insert hrs]
  obtain ⟨h, hh, habel⟩ := hfin Finset.univ
  refine ⟨h, hh, habel.trans ?_⟩
  ext r
  simp

private lemma central_mem_closure {d : ℕ} (v : OrderedPair d → ℤ) :
    (⟨0, v⟩ : FreeStepTwoGroup d) ∈ Subgroup.closure (Set.range (freeStepTwoGen d)) := by
  let H := Subgroup.closure (Set.range (freeStepTwoGen d))
  have hsingle : ∀ p : OrderedPair d, (⟨0, Pi.single p (v p)⟩ : FreeStepTwoGroup d) ∈ H := by
    intro p
    have hg1 : freeStepTwoGen d p.1.1 ∈ H := Subgroup.subset_closure ⟨p.1.1, rfl⟩
    have hg2 : freeStepTwoGen d p.1.2 ∈ H := Subgroup.subset_closure ⟨p.1.2, rfl⟩
    have hcomm : ⁅freeStepTwoGen d p.1.1, freeStepTwoGen d p.1.2⁆ ∈ H := by
      rw [commutatorElement_def]
      exact H.mul_mem (H.mul_mem (H.mul_mem hg1 hg2) (H.inv_mem hg1)) (H.inv_mem hg2)
    have hz := H.zpow_mem hcomm (v p)
    rw [commutatorElement_freeStepTwoGen, central_zpow] at hz
    have hsmul :
        v p • (Pi.single p (1 : ℤ) : OrderedPair d → ℤ) =
          (Pi.single p (v p) : OrderedPair d → ℤ) := by
      ext q
      by_cases hqp : q = p
      · subst hqp
        simp
      · simp [Pi.single_eq_of_ne hqp]
    rwa [hsmul] at hz
  have hfin : ∀ s : Finset (OrderedPair d),
      (⟨0, ∑ p ∈ s, Pi.single p (v p)⟩ : FreeStepTwoGroup d) ∈ H := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hone : (⟨0, ∑ p ∈ (∅ : Finset (OrderedPair d)), Pi.single p (v p)⟩ :
          FreeStepTwoGroup d) = 1 := by
        ext p <;> simp
      rw [hone]
      exact H.one_mem
    | @insert p s hps ih =>
      have hprod := H.mul_mem (hsingle p) ih
      have heq : (⟨0, Pi.single p (v p)⟩ : FreeStepTwoGroup d) *
          ⟨0, ∑ q ∈ s, Pi.single q (v q)⟩ =
            ⟨0, ∑ q ∈ insert p s, Pi.single q (v q)⟩ := by
        ext q
        · simp
        · simp [Finset.sum_insert hps]
      rwa [heq] at hprod
  have huniv := hfin Finset.univ
  have hsum : (∑ p : OrderedPair d, Pi.single p (v p)) = v := by
    ext p
    simp
  rwa [hsum] at huniv

/-- The standard generators `freeStepTwoGen d` generate the entire group `FreeStepTwoGroup d`. -/
theorem closure_range_freeStepTwoGen (d : ℕ) :
    Subgroup.closure (Set.range (freeStepTwoGen d)) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨h, hh, habel⟩ := exists_mem_closure_abel_eq g.abel
  let z : FreeStepTwoGroup d := h⁻¹ * g
  have hz_abel : z.abel = 0 := by
    simp [z, habel]
  have hz_eq : z = ⟨0, z.comm⟩ := by
    ext p
    · exact congrFun hz_abel p
    · rfl
  have hz_mem : z ∈ Subgroup.closure (Set.range (freeStepTwoGen d)) := by
    rw [hz_eq]
    exact central_mem_closure z.comm
  have hmul := (Subgroup.closure (Set.range (freeStepTwoGen d))).mul_mem hh hz_mem
  simpa [z] using hmul

/-- `FreeStepTwoGroup d` admits an exact generating set of cardinality `d`. -/
theorem hasExactGenerators_freeStepTwoGroup (d : ℕ) :
    HasExactGenerators d (FreeStepTwoGroup d) :=
  hasExactGenerators_of_injective_closure (injective_freeStepTwoGen d)
    (closure_range_freeStepTwoGen d)

/-- The second upper central series subgroup of `FreeStepTwoGroup d` is `⊤`. -/
theorem upperCentralSeries_freeStepTwoGroup_two (d : ℕ) :
    Subgroup.upperCentralSeries (FreeStepTwoGroup d) 2 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [Subgroup.mem_upperCentralSeries_succ_iff, Subgroup.upperCentralSeries_one]
  intro y
  refine mem_center_of_abel_eq_zero ?_
  rw [commutatorElement_freeStepTwoGroup]

/-- The second lower central series subgroup of `FreeStepTwoGroup d` vanishes (`= ⊥`). -/
theorem lowerCentralSeries_freeStepTwoGroup_two (d : ℕ) :
    Subgroup.lowerCentralSeries (⊤ : Subgroup (FreeStepTwoGroup d)) 2 = ⊥ :=
  Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mpr
    (upperCentralSeries_freeStepTwoGroup_two d)

/-- `FreeStepTwoGroup d` is nilpotent for every `d : ℕ`. -/
theorem isNilpotent_freeStepTwoGroup (d : ℕ) : Group.IsNilpotent (FreeStepTwoGroup d) :=
  ⟨2, upperCentralSeries_freeStepTwoGroup_two d⟩

/-- Nilpotency typeclass instance on `FreeStepTwoGroup d`. -/
instance instIsNilpotentFreeStepTwoGroup (d : ℕ) : Group.IsNilpotent (FreeStepTwoGroup d) :=
  isNilpotent_freeStepTwoGroup d

/-- The nilpotency class of `FreeStepTwoGroup d` is at most `2` for every `d : ℕ`. -/
theorem nilpotencyClass_freeStepTwoGroup_le_two (d : ℕ) :
    Group.nilpotencyClass (FreeStepTwoGroup d) ≤ 2 :=
  Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp
    (upperCentralSeries_freeStepTwoGroup_two d)

/-- For every rank `2 ≤ d`, `FreeStepTwoGroup d` has exact nilpotency class `2`. -/
theorem nilpotencyClass_freeStepTwoGroup {d : ℕ} (hd : 2 ≤ d) :
    Group.nilpotencyClass (FreeStepTwoGroup d) = 2 := by
  have hle : Group.nilpotencyClass (FreeStepTwoGroup d) ≤ 2 :=
    nilpotencyClass_freeStepTwoGroup_le_two d
  have hnot_le_one : ¬ Group.nilpotencyClass (FreeStepTwoGroup d) ≤ 1 := by
    intro h1
    let p₀ : OrderedPair d := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
    have hcomm_eq := evalWord_comm_of_nilpotencyClass_le_one (isNilpotent_freeStepTwoGroup d) h1
      (freeStepTwoGen d p₀.1.1) (freeStepTwoGen d p₀.1.2)
    have hc_one : ⁅freeStepTwoGen d p₀.1.1, freeStepTwoGen d p₀.1.2⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr hcomm_eq
    rw [commutatorElement_freeStepTwoGen p₀] at hc_one
    have hval : (⟨0, Pi.single p₀ (1 : ℤ)⟩ : FreeStepTwoGroup d).comm p₀ =
        (1 : FreeStepTwoGroup d).comm p₀ :=
      congrFun (congrArg FreeStepTwoGroup.comm hc_one) p₀
    simp at hval
  omega

end FreeStepTwoGroup

/-! ### 2. Cross-term cancellation and word injectivity on `boundedWords d 2` -/

section WordInjectivity

/-- Counts ordered occurrences of `p.1.1` before `p.1.2` in a word `w : List (Fin d)`:
each occurrence of `p.1.1` contributes the number of subsequent occurrences of `p.1.2`. -/
def pairOrderCount {d : ℕ} : List (Fin d) → OrderedPair d → ℤ
  | [], _ => 0
  | r :: u, p => pairOrderCount u p + if r = p.1.1 then (u.count p.1.2 : ℤ) else 0

/-- Recursive unfolding characterization of `pairOrderCount`. -/
theorem pairOrderCount_def {d : ℕ} (w : List (Fin d)) (p : OrderedPair d) :
    pairOrderCount w p =
      match w with
      | [] => 0
      | r :: u => pairOrderCount u p + if r = p.1.1 then (u.count p.1.2 : ℤ) else 0 := by
  cases w <;> rfl

@[simp, grind =]
theorem pairOrderCount_nil {d : ℕ} (p : OrderedPair d) : pairOrderCount [] p = 0 := by rfl

@[simp, grind =]
theorem pairOrderCount_cons {d : ℕ} (r : Fin d) (u : List (Fin d)) (p : OrderedPair d) :
    pairOrderCount (r :: u) p =
      pairOrderCount u p + if r = p.1.1 then (u.count p.1.2 : ℤ) else 0 := by rfl

/-- Conjugated generator step in `FreeStepTwoGroup d` at basepoint `a` and integer step `n`,
constructed so that linear cross-terms `a.abel p.1.1 * (n * w.count p.1.2)` cancel identically
upon right multiplication by `a`. -/
def shiftedStepTwoGen {d : ℕ} (a : FreeStepTwoGroup d) (n : ℤ) (r : Fin d) :
    FreeStepTwoGroup d :=
  a * ⟨Pi.single r n, fun p ↦ if r = p.1.2 then -(n * a.abel p.1.1) else 0⟩ * a⁻¹

/-- Definitional equality for `shiftedStepTwoGen`. -/
theorem shiftedStepTwoGen_def {d : ℕ} (a : FreeStepTwoGroup d) (n : ℤ) (r : Fin d) :
    shiftedStepTwoGen a n r =
      a * ⟨Pi.single r n, fun p ↦ if r = p.1.2 then -(n * a.abel p.1.1) else 0⟩ * a⁻¹ := by rfl

private def unconjStep {d : ℕ} (a : FreeStepTwoGroup d) (n : ℤ) (r : Fin d) :
    FreeStepTwoGroup d :=
  ⟨Pi.single r n, fun p ↦ if r = p.1.2 then -(n * a.abel p.1.1) else 0⟩

private lemma evalWord_conj_mul {G : Type*} [Group G] {d : ℕ} (a : G) (g : Fin d → G)
    (w : List (Fin d)) :
    evalWord (fun r ↦ a * g r * a⁻¹) w * a = a * evalWord g w := by
  induction w with
  | nil => simp
  | cons r u ih =>
    calc
      evalWord (fun s ↦ a * g s * a⁻¹) (r :: u) * a
          = (a * g r * a⁻¹) * (evalWord (fun s ↦ a * g s * a⁻¹) u * a) := by simp [mul_assoc]
      _ = (a * g r * a⁻¹) * (a * evalWord g u) := by rw [ih]
      _ = a * evalWord g (r :: u) := by simp [mul_assoc]

private lemma evalWord_unconjStep {d : ℕ} (a : FreeStepTwoGroup d) (n : ℤ) (w : List (Fin d)) :
    evalWord (unconjStep a n) w =
      ⟨fun r ↦ n * (w.count r : ℤ),
        fun p ↦ -(n * a.abel p.1.1) * (w.count p.1.2 : ℤ) + n ^ 2 * pairOrderCount w p⟩ := by
  induction w with
  | nil =>
    ext r <;> simp
  | cons r u ih =>
    rw [evalWord_cons, ih]
    ext s
    · simp only [unconjStep, mul_abel, Pi.add_apply]
      by_cases hrs : r = s
      · subst hrs
        simp only [Pi.single_eq_same, List.count_cons_self, Nat.cast_add, Nat.cast_one]
        ring
      · have hsr : s ≠ r := Ne.symm hrs
        simp only [Pi.single_eq_of_ne hsr, List.count_cons_of_ne hrs, zero_add]
    · simp only [unconjStep, mul_comm_apply, pairOrderCount_cons]
      have hpart1 :
          (if r = s.1.2 then -(n * a.abel s.1.1) else 0) +
            -(n * a.abel s.1.1) * (u.count s.1.2 : ℤ) =
          -(n * a.abel s.1.1) * ((r :: u).count s.1.2 : ℤ) := by
        by_cases h2 : r = s.1.2
        · subst h2
          simp only [↓reduceIte, List.count_cons_self, Nat.cast_add, Nat.cast_one]
          ring
        · simp only [ite_eq_right h2, List.count_cons_of_ne h2, zero_add]
      have hpart2 :
          n ^ 2 * (pairOrderCount u s + if r = s.1.1 then (u.count s.1.2 : ℤ) else 0) =
            n ^ 2 * pairOrderCount u s +
              (Pi.single r n : Fin d → ℤ) s.1.1 * (n * (u.count s.1.2 : ℤ)) := by
        by_cases h1 : r = s.1.1
        · subst h1
          simp only [↓reduceIte, Pi.single_eq_same]
          ring
        · have h1' : s.1.1 ≠ r := Ne.symm h1
          simp only [ite_eq_right h1, Pi.single_eq_of_ne h1', add_zero, zero_mul]
      rw [← add_assoc, hpart1, add_assoc, ← hpart2]

/-- **Polynomial shift evaluation formula**: for every basepoint `a : FreeStepTwoGroup d`, integer
step `n : ℤ`, and word `w : List (Fin d)`, evaluating `shiftedStepTwoGen a n` on `w` and right
multiplying by `a` shifts `a.abel` linearly by `n * w.count` and `a.comm` quadratically by
`n ^ 2 * pairOrderCount w`, with zero cross-terms. -/
theorem evalWord_shiftedStepTwoGen_mul {d : ℕ} (a : FreeStepTwoGroup d) (n : ℤ)
    (w : List (Fin d)) :
    evalWord (shiftedStepTwoGen a n) w * a =
      ⟨fun r ↦ a.abel r + n * (w.count r : ℤ),
        fun p ↦ a.comm p + n ^ 2 * pairOrderCount w p⟩ := by
  change evalWord (fun r ↦ a * unconjStep a n r * a⁻¹) w * a = _
  rw [evalWord_conj_mul, evalWord_unconjStep]
  ext p
  · rfl
  · simp only [mul_comm_apply]
    ring

/-- For every ordered pair `p : OrderedPair d` and word `w : List (Fin d)`, `pairOrderCount w p`
coincides with `pairOrderCount (pairFilter p w) ⟨(0, 1), _⟩` on the two-letter projection. -/
theorem pairOrderCount_eq_of_pairFilter {d : ℕ} (p : OrderedPair d) (w : List (Fin d)) :
    pairOrderCount w p = pairOrderCount (pairFilter p w) ⟨(0, 1), by decide⟩ := by
  induction w with
  | nil => simp
  | cons r u ih =>
    rw [pairOrderCount_cons, pairFilter_cons]
    by_cases h1 : r = p.1.1
    · rw [ite_eq_left h1, ite_eq_left h1, pairOrderCount_cons, ih, count_one_pairFilter]
      simp
    · by_cases h2 : r = p.1.2
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, pairOrderCount_cons, ih]
        simp
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ih, add_zero]

private lemma mem_five_cases_of_mem_boundedWords_two {u : List (Fin 2)}
    (hu : u ∈ boundedWords 2 2) :
    u = [] ∨ u = [0] ∨ u = [1] ∨ u = [0, 1] ∨ u = [1, 0] := by
  have h0 : u.count 0 < 2 := (mem_boundedWords.mp hu) 0
  have h1 : u.count 1 < 2 := (mem_boundedWords.mp hu) 1
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
  · exact Or.inl rfl
  · fin_cases a
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · fin_cases a <;> fin_cases b
    · simp at h0
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · simp at h1
  · exfalso
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at h0 h1

private lemma eq_of_counts_and_pairOrderCount_two {u₁ u₂ : List (Fin 2)}
    (hu₁ : u₁ ∈ boundedWords 2 2) (hu₂ : u₂ ∈ boundedWords 2 2)
    (hc0 : u₁.count 0 = u₂.count 0) (hc1 : u₁.count 1 = u₂.count 1)
    (hp : pairOrderCount u₁ ⟨(0, 1), by decide⟩ = pairOrderCount u₂ ⟨(0, 1), by decide⟩) :
    u₁ = u₂ := by
  have h₁ := mem_five_cases_of_mem_boundedWords_two hu₁
  have h₂ := mem_five_cases_of_mem_boundedWords_two hu₂
  clear hu₁ hu₂
  rcases h₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases h₂ with rfl | rfl | rfl | rfl | rfl <;>
    revert hc0 hc1 hp <;> decide

/-- **Injectivity of shifted generator word evaluation on $\Sigma_{<2}$**: for every rank `2 ≤ d`,
basepoint `a : FreeStepTwoGroup d`, and nonzero step `n ≠ 0`, `evalWord (shiftedStepTwoGen a n)` is
injective on `boundedWords d 2`. -/
theorem injOn_shiftedStepTwoGen_evalWord {d : ℕ} (hd : 2 ≤ d) (a : FreeStepTwoGroup d) {n : ℤ}
    (hn : n ≠ 0) :
    Set.InjOn (evalWord (shiftedStepTwoGen a n)) (boundedWords d 2) := by
  intro w₁ hw₁ w₂ hw₂ heval
  have hmul : evalWord (shiftedStepTwoGen a n) w₁ * a =
      evalWord (shiftedStepTwoGen a n) w₂ * a :=
    congrArg (· * a) heval
  rw [evalWord_shiftedStepTwoGen_mul, evalWord_shiftedStepTwoGen_mul] at hmul
  have hcount : ∀ r : Fin d, w₁.count r = w₂.count r := by
    intro r
    have hr := congrFun (congrArg FreeStepTwoGroup.abel hmul) r
    dsimp at hr
    exact Int.ofNat.inj (mul_left_cancel₀ hn (add_left_cancel hr))
  have hpair : ∀ p : OrderedPair d, pairOrderCount w₁ p = pairOrderCount w₂ p := by
    intro p
    have hp := congrFun (congrArg FreeStepTwoGroup.comm hmul) p
    dsimp at hp
    exact mul_left_cancel₀ (pow_ne_zero 2 hn) (add_left_cancel hp)
  refine eq_of_forall_pairFilter_eq hd fun p ↦ ?_
  refine eq_of_counts_and_pairOrderCount_two
    (pairFilter_mem_boundedWords p hw₁) (pairFilter_mem_boundedWords p hw₂) ?_ ?_ ?_
  · rw [count_zero_pairFilter, count_zero_pairFilter, hcount p.1.1]
  · rw [count_one_pairFilter, count_one_pairFilter, hcount p.1.2]
  · rw [← pairOrderCount_eq_of_pairFilter, ← pairOrderCount_eq_of_pairFilter, hpair p]

private lemma shiftedStepTwoGen_one_one (d : ℕ) :
    shiftedStepTwoGen (1 : FreeStepTwoGroup d) 1 = freeStepTwoGen d := by
  funext r
  rw [shiftedStepTwoGen_def, inv_one, one_mul, mul_one, freeStepTwoGen_def]
  ext p <;> simp

/-- Evaluating words at the standard generators `freeStepTwoGen d` is injective on
`boundedWords d 2` for every rank `2 ≤ d`. -/
theorem injOn_freeStepTwoGen_evalWord {d : ℕ} (hd : 2 ≤ d) :
    Set.InjOn (evalWord (freeStepTwoGen d)) (boundedWords d 2) := by
  rw [← shiftedStepTwoGen_one_one d]
  exact injOn_shiftedStepTwoGen_evalWord hd 1 one_ne_zero

/-- For every rank `2 ≤ d` and basepoint `a : FreeStepTwoGroup d`, the standard generators
`freeStepTwoGen d` form a non-degenerate nilprogression of step `2`, length `1`, and rank `d`. -/
theorem isNondegNilprogression_freeStepTwoGen {d : ℕ} (hd : 2 ≤ d) (a : FreeStepTwoGroup d) :
    IsNondegNilprogression 2 1 d (FreeStepTwoGroup d)
      (nilprogression (freeStepTwoGen d) a 1) :=
  isNondegNilprogression_of_injOn (isNilpotent_freeStepTwoGroup d)
    (nilpotencyClass_freeStepTwoGroup_le_two d) a (injOn_freeStepTwoGen_evalWord hd)

end WordInjectivity

/-! ### 3. Unconditional resolution of step-repaired restricted van der Waerden at `k = 1` -/

section StepTwoRamsey

private def freeStepTwoFlatEquiv {d ℓ : ℕ} (e : Fin d ⊕ OrderedPair d ≃ Fin ℓ) :
    FreeStepTwoGroup d ≃ (Fin ℓ → ℤ) where
  toFun g j := Sum.elim g.abel g.comm (e.symm j)
  invFun v := ⟨fun r ↦ v (e (Sum.inl r)), fun p ↦ v (e (Sum.inr p))⟩
  left_inv g := by
    ext x <;> simp
  right_inv v := by
    funext j
    change Sum.elim (fun r ↦ v (e (Sum.inl r))) (fun p ↦ v (e (Sum.inr p))) (e.symm j) = v j
    rcases h : e.symm j with r | p
    · simpa using e.apply_symm_apply j ▸ congrArg v (congrArg e h).symm
    · simpa using e.apply_symm_apply j ▸ congrArg v (congrArg e h).symm

private noncomputable def wordPolyTuple {d ℓ : ℕ} (e : Fin d ⊕ OrderedPair d ≃ Fin ℓ)
    (w : List (Fin d)) : Fin ℓ → Polynomial ℤ :=
  fun j ↦
    match e.symm j with
    | Sum.inl r => Polynomial.C (w.count r : ℤ) * Polynomial.X
    | Sum.inr p => Polynomial.C (pairOrderCount w p) * Polynomial.X ^ 2

private lemma wordPolyTuple_eval_zero {d ℓ : ℕ} (e : Fin d ⊕ OrderedPair d ≃ Fin ℓ)
    (w : List (Fin d)) (j : Fin ℓ) :
    (wordPolyTuple e w j).eval 0 = 0 := by
  dsimp [wordPolyTuple]
  rcases e.symm j with r | p <;> simp

/-- **Monochromatic non-degenerate step-`2`, length-`1` nilprogressions under finite colorings**:
for every rank `2 ≤ d` and every finite coloring `c : FreeStepTwoGroup d → κ`, there exist a color
`col : κ`, steps `x : Fin d → FreeStepTwoGroup d`, and a basepoint `a : FreeStepTwoGroup d` such
that `nilprogression x a 1` is a `c`-monochromatic non-degenerate nilprogression of step `2`,
length `1`, and rank `d`. -/
theorem exists_mono_nondegNilprogression_freeStepTwoGroup_coloring {d : ℕ} (hd : 2 ≤ d)
    {κ : Type*} [Finite κ] (c : FreeStepTwoGroup d → κ) :
    ∃ (col : κ) (x : Fin d → FreeStepTwoGroup d) (a : FreeStepTwoGroup d),
      IsNondegNilprogression 2 1 d (FreeStepTwoGroup d) (nilprogression x a 1) ∧
        ∀ g ∈ nilprogression x a 1, c g = col := by
  classical
  let ℓ : ℕ := Fintype.card (Fin d ⊕ OrderedPair d)
  let e : Fin d ⊕ OrderedPair d ≃ Fin ℓ := Fintype.equivFin (Fin d ⊕ OrderedPair d)
  let φ : FreeStepTwoGroup d ≃ (Fin ℓ → ℤ) := freeStepTwoFlatEquiv e
  let F : Finset (Fin ℓ → Polynomial ℤ) := (boundedWords d 2).image (wordPolyTuple e)
  have hF : ∀ q ∈ F, ∀ j : Fin ℓ, (q j).eval 0 = 0 := by
    intro q hq j
    rcases Finset.mem_image.mp hq with ⟨w, _, rfl⟩
    exact wordPolyTuple_eval_zero e w j
  obtain ⟨_, _, _, hBL⟩ := Combinatorics.exists_mono_poly_int_pi (κ := κ) F hF
  obtain ⟨v₀, step, col, _, hstep1, _, _, hcp⟩ := hBL (fun v ↦ c (φ.symm v))
  let a : FreeStepTwoGroup d := φ.symm v₀
  let n : ℤ := (step : ℤ)
  have hn : n ≠ 0 := by omega
  let x : Fin d → FreeStepTwoGroup d := shiftedStepTwoGen a n
  refine ⟨col, x, a,
    isNondegNilprogression_of_injOn (isNilpotent_freeStepTwoGroup d)
      (nilpotencyClass_freeStepTwoGroup_le_two d) a (injOn_shiftedStepTwoGen_evalWord hd a hn),
    fun g hg ↦ ?_⟩
  rcases mem_nilprogression.mp hg with ⟨w, hw, rfl⟩
  have hmemF : wordPolyTuple e w ∈ F := Finset.mem_image.mpr ⟨w, hw, rfl⟩
  have hshift : evalWord x w * a =
      φ.symm (fun j ↦ v₀ j + (wordPolyTuple e w j).eval n) := by
    rw [evalWord_shiftedStepTwoGen_mul]
    ext s
    · dsimp [a, φ, freeStepTwoFlatEquiv, wordPolyTuple]
      rw [e.symm_apply_apply]
      simp [mul_comm]
    · dsimp [a, φ, freeStepTwoFlatEquiv, wordPolyTuple]
      rw [e.symm_apply_apply]
      simp [mul_comm]
  rw [hshift]
  exact hcp (wordPolyTuple e w) hmemF

/-- **Monochromatic non-degenerate step-`2`, length-`1` nilprogressions under finite partitions**:
for every rank `2 ≤ d` and every finite disjoint partition `P` of `Set.univ` in
`FreeStepTwoGroup d`, some piece `C ∈ P` contains a non-degenerate nilprogression of step `2`,
length `1`, and rank `d`. -/
theorem exists_mono_nondegNilprogression_freeStepTwoGroup_partition {d : ℕ} (hd : 2 ≤ d)
    {P : Finset (Set (FreeStepTwoGroup d))}
    (hP : IsFinitePartition Set.univ P) :
    ∃ C ∈ P, ∃ A : Finset (FreeStepTwoGroup d),
      (A : Set (FreeStepTwoGroup d)) ⊆ C ∧
        IsNondegNilprogression 2 1 d (FreeStepTwoGroup d) A := by
  have huniv : (Set.univ : Set (FreeStepTwoGroup d)).Nonempty := ⟨1, trivial⟩
  refine (exists_finset_mono_of_isFinitePartition_iff_forall_coloring huniv
    (IsNondegNilprogression 2 1 d (FreeStepTwoGroup d))).mpr (fun r _ c ↦ ?_) P hP
  obtain ⟨col, x, a, hnd, hmono⟩ :=
    exists_mono_nondegNilprogression_freeStepTwoGroup_coloring hd c
  exact ⟨col, nilprogression x a 1, Set.subset_univ _, hnd, hmono⟩

/-- **Unconditional step-repaired restricted van der Waerden theorem at length `1`**: for every
rank `2 ≤ d`, `RestrictedNilprogressionVdW 2 1 d` holds under standard Lean axioms. -/
theorem restrictedNilprogressionVdW_two_one {d : ℕ} (hd : 2 ≤ d) :
    RestrictedNilprogressionVdW 2 1 d :=
  restrictedNilprogressionVdW_iff.mpr
    ⟨FreeStepTwoGroup d, inferInstance, isNilpotent_freeStepTwoGroup d,
      nilpotencyClass_freeStepTwoGroup_le_two d, hasExactGenerators_freeStepTwoGroup d,
      Set.univ,
      fun A _ ↦ not_isNondegNilprogression_step_two hd A,
      fun _ hP ↦ exists_mono_nondegNilprogression_freeStepTwoGroup_partition hd hP⟩

/-- **Exact-class step-repaired restricted van der Waerden theorem at length `1`**: for every rank
`2 ≤ d`, there exists a nilpotent group `G` of exact nilpotency class `2` with `d` generators and a
subset `V ⊆ G` avoiding all non-degenerate nilprogressions of step `2`, length `2`, and rank `d`,
such that every finite disjoint partition of `V` contains a monochromatic non-degenerate
nilprogression of step `2`, length `1`, and rank `d`. -/
theorem exists_exact_class_two_restrictedNilprogressionVdW_one {d : ℕ} (hd : 2 ≤ d) :
    ∃ (G : Type) (_ : Group G),
      Group.IsNilpotent G ∧ Group.nilpotencyClass G = 2 ∧ HasExactGenerators d G ∧
        ∃ V : Set G,
          (∀ A : Finset G, (A : Set G) ⊆ V → ¬ IsNondegNilprogression 2 2 d G A) ∧
          (∀ P : Finset (Set G), IsFinitePartition V P →
            ∃ C ∈ P, ∃ A : Finset G, (A : Set G) ⊆ C ∧ IsNondegNilprogression 2 1 d G A) :=
  ⟨FreeStepTwoGroup d, inferInstance, isNilpotent_freeStepTwoGroup d,
    nilpotencyClass_freeStepTwoGroup hd, hasExactGenerators_freeStepTwoGroup d,
    Set.univ,
    fun A _ ↦ not_isNondegNilprogression_step_two hd A,
    fun _ hP ↦ exists_mono_nondegNilprogression_freeStepTwoGroup_partition hd hP⟩

/-- Concrete even-rank specialization (`d = 2`) of `restrictedNilprogressionVdW_two_one`. -/
theorem restrictedNilprogressionVdW_two_one_rank_two : RestrictedNilprogressionVdW 2 1 2 :=
  restrictedNilprogressionVdW_two_one (by decide)

/-- Concrete odd-rank specialization (`d = 3`) of `restrictedNilprogressionVdW_two_one`. -/
theorem restrictedNilprogressionVdW_two_one_rank_three : RestrictedNilprogressionVdW 2 1 3 :=
  restrictedNilprogressionVdW_two_one (by decide)

/-- Concrete higher even-rank specialization (`d = 4`) of `restrictedNilprogressionVdW_two_one`. -/
theorem restrictedNilprogressionVdW_two_one_rank_four : RestrictedNilprogressionVdW 2 1 4 :=
  restrictedNilprogressionVdW_two_one (by decide)

end StepTwoRamsey

end Papers.arxiv_2408_13974
