module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Bagno, David Garber, "Combinatorics of
   q,r-analogues of Stirling numbers of type B", arXiv:2401.08365,
   https://arxiv.org/abs/2401.08365, DOI: https://doi.org/10.1016/j.disc.2025.114876. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08365.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Signed Permutation Cycles and Type B Stirling Numbers of the First Kind

This module formalizes the cycle theory of signed permutations (split vs. non-split cycles and
their negative-element parity characterization) and the Stirling numbers $s^B(n, k)$ of type $B$ of
the first kind for Eli Bagno and David Garber, *Combinatorics of $q,r$-analogues of Stirling
numbers of type $B$* (`arXiv:2401.08365`).

## Main declarations

- `Papers.arxiv_2401_08365.IsCycleMin`, `Papers.arxiv_2401_08365.card_filter_isCycleMin`:
  cycle minima on `Fin n` and equality with `TauCeti.orbitCount`.
- `Papers.arxiv_2401_08365.cycleMinOf`, `Papers.arxiv_2401_08365.unsignedCycleLen`,
  `Papers.arxiv_2401_08365.cycleLoc`, `Papers.arxiv_2401_08365.permOfInj`: cycle minimum,
  cycle length, and cycle location API on `Fin n`.
- `Papers.arxiv_2401_08365.IsNonSplitAt`, `Papers.arxiv_2401_08365.IsSplitAt`,
  `Papers.arxiv_2401_08365.IsNonSplitBaseAt`,
  `Papers.arxiv_2401_08365.isNonSplitBaseAt_iff_odd_card_neg`: non-split and split cycles of a
  signed permutation and their parity characterization.
- `Papers.arxiv_2401_08365.nonSplitCycleMinima`, `Papers.arxiv_2401_08365.splitCycleMinima`,
  `Papers.arxiv_2401_08365.nonSplitCycleCount`, `Papers.arxiv_2401_08365.repCycleCount`,
  `Papers.arxiv_2401_08365.typeBStirlingFirst`: standard cycle counts and $s^B(n, k)$,
  together with the $B_5$ example and the $s^B(2, 0) = 3$ witness.

## Source correspondence

- `main.tex`, lines 271–293 (Section 2.3, Example
  `\label{exam cycles1}`, and Definition `\label{definition of Stirling number of type B first
  kind}`): split vs. non-split cycles and $s^B(n, k)$.

## Formalization Notes

- `main.tex`, line 292 (`arXiv:2401.08365v2`): the prose asserts
  $s^B(n, n) = s^B(n, 0) = 1$ for each $n \ge 0$. While $s^B(n, n) = 1$ (`typeBStirlingFirst_self`)
  and $s^B(0, 0) = s^B(1, 0) = 1$, for $n \ge 2$ one has $s^B(n, 0) = (2n - 1)!!$; in particular
  $s^B(2, 0) = 3 \neq 1$ (`typeBStirlingFirst_two_zero`).
-/

public section

namespace Papers.arxiv_2401_08365

open scoped Finset

/-! ### Unsigned cycle minima and cycle parameterization on `Fin n` -/

/-- An index `i : Fin n` is the minimum of its cycle under `σ : Equiv.Perm (Fin n)` if `i ≤ j`
for every `j` in the same cycle as `i`. -/
def IsCycleMin {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  ∀ j : Fin n, σ.SameCycle i j → i ≤ j

@[simp]
theorem isCycleMin_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {i : Fin n} :
    IsCycleMin σ i ↔ ∀ j : Fin n, σ.SameCycle i j → i ≤ j := by rfl

/-- Decidability of `IsCycleMin`. -/
instance instDecidablePredIsCycleMin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    DecidablePred (IsCycleMin σ) :=
  fun i ↦ decidable_of_iff (∀ j : Fin n, σ.SameCycle i j → i ≤ j) isCycleMin_iff.symm

/-- The minimum element in the cycle of `i : Fin n` under `σ : Equiv.Perm (Fin n)`. -/
def cycleMinOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  (Finset.univ.filter (σ.SameCycle i)).min' ⟨i, by simp [Equiv.Perm.SameCycle.refl]⟩

/-- `cycleMinOf σ i` lies in the same cycle as `i`. -/
theorem sameCycle_cycleMinOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    σ.SameCycle (cycleMinOf σ i) i :=
  ((Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (σ.SameCycle i))
    ⟨i, by simp [Equiv.Perm.SameCycle.refl]⟩)).2).symm

/-- `cycleMinOf σ i` is a cycle minimum of `σ`. -/
theorem isCycleMin_cycleMinOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    IsCycleMin σ (cycleMinOf σ i) := fun _ hj ↦
  Finset.min'_le _ _ (by simp [(sameCycle_cycleMinOf σ i).symm.trans hj])

/-- `cycleMinOf σ i ≤ i`. -/
theorem cycleMinOf_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    cycleMinOf σ i ≤ i :=
  isCycleMin_cycleMinOf σ i i (sameCycle_cycleMinOf σ i)

/-- Two cycle minima in the same cycle are equal. -/
theorem isCycleMin_unique {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j : Fin n}
    (hi : IsCycleMin σ i) (hj : IsCycleMin σ j) (hsc : σ.SameCycle i j) : i = j :=
  le_antisymm (hi j hsc) (hj i hsc.symm)

/-- Characterization of `cycleMinOf σ i = μ`. -/
theorem cycleMinOf_eq_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {μ i : Fin n} :
    cycleMinOf σ i = μ ↔ IsCycleMin σ μ ∧ σ.SameCycle μ i :=
  ⟨fun h ↦ h ▸ ⟨isCycleMin_cycleMinOf σ i, sameCycle_cycleMinOf σ i⟩,
    fun ⟨hμ, hsc⟩ ↦ isCycleMin_unique (isCycleMin_cycleMinOf σ i) hμ
      ((sameCycle_cycleMinOf σ i).trans hsc.symm)⟩

/-- `cycleMinOf` is invariant along cycles of `σ`. -/
theorem cycleMinOf_eq_of_sameCycle {n : ℕ} {σ : Equiv.Perm (Fin n)} {i j : Fin n}
    (h : σ.SameCycle i j) : cycleMinOf σ i = cycleMinOf σ j :=
  cycleMinOf_eq_iff.mpr ⟨isCycleMin_cycleMinOf σ j, (sameCycle_cycleMinOf σ j).trans h.symm⟩

/-- `cycleMinOf` fixes cycle minima. -/
theorem cycleMinOf_self {n : ℕ} {σ : Equiv.Perm (Fin n)} {μ : Fin n}
    (h : IsCycleMin σ μ) : cycleMinOf σ μ = μ :=
  cycleMinOf_eq_iff.mpr ⟨h, Equiv.Perm.SameCycle.refl _ _⟩

/-- `cycleMinOf` on a positive power of a cycle minimum `μ` returns `μ`. -/
theorem cycleMinOf_pow {n : ℕ} {σ : Equiv.Perm (Fin n)} {μ : Fin n}
    (h : IsCycleMin σ μ) (r : ℕ) : cycleMinOf σ ((σ ^ r) μ) = μ :=
  cycleMinOf_eq_iff.mpr ⟨h, ⟨(r : ℤ), by simp⟩⟩

/-- The number of cycle minima of `σ : Equiv.Perm (Fin n)` equals its total cycle count
`TauCeti.orbitCount σ`. -/
theorem card_filter_isCycleMin {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    #{i : Fin n | IsCycleMin σ i} = TauCeti.orbitCount σ := by
  rw [TauCeti.orbitCount_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine
    { toFun := fun x ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x.1
      invFun := fun q ↦
        ⟨Quotient.liftOn q (cycleMinOf σ) (fun _ _ h ↦ cycleMinOf_eq_of_sameCycle h),
          Quotient.inductionOn q (fun i ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCycleMin_cycleMinOf σ i⟩)⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext
        (cycleMinOf_eq_iff.mpr ⟨(Finset.mem_filter.mp hi).2, Equiv.Perm.SameCycle.refl _ _⟩)
      right_inv := Quotient.ind (fun i ↦ Quotient.sound (sameCycle_cycleMinOf σ i)) }

/-- The length of the cycle of `i : Fin n` under `σ : Equiv.Perm (Fin n)`. -/
def unsignedCycleLen {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  #{j : Fin n | σ.SameCycle i j}

/-- Definitional unfolding of `unsignedCycleLen`. -/
theorem unsignedCycleLen_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    unsignedCycleLen σ i = #{j : Fin n | σ.SameCycle i j} := by rfl

/-- `unsignedCycleLen σ i` equals `Function.minimalPeriod σ i`. -/
theorem unsignedCycleLen_eq_minimalPeriod {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    unsignedCycleLen σ i = Function.minimalPeriod σ i := by
  rw [← Equiv.Perm.ncard_setOf_sameCycle (σ := σ) i, unsignedCycleLen]
  simp [Set.ncard_eq_toFinset_card']

/-- Positivity of `unsignedCycleLen σ i`. -/
theorem unsignedCycleLen_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    0 < unsignedCycleLen σ i :=
  Finset.card_pos.mpr ⟨i, by simp [Equiv.Perm.SameCycle.refl]⟩

/-- Upper bound `unsignedCycleLen σ i ≤ n`. -/
theorem unsignedCycleLen_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    unsignedCycleLen σ i ≤ n := by
  simpa [unsignedCycleLen] using (Finset.univ.filter (σ.SameCycle i)).card_le_univ

/-- `(σ ^ unsignedCycleLen σ i) i = i`. -/
theorem pow_unsignedCycleLen_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (σ ^ unsignedCycleLen σ i) i = i := by
  rw [unsignedCycleLen_eq_minimalPeriod, Equiv.Perm.coe_pow]
  exact Function.isPeriodicPt_minimalPeriod (σ : Fin n → Fin n) i

/-- Distinct powers below `unsignedCycleLen σ i` send `i` to distinct elements. -/
theorem pow_injOn_range_unsignedCycleLen {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    {a b : ℕ} (ha : a < unsignedCycleLen σ i) (hb : b < unsignedCycleLen σ i)
    (hab : (σ ^ a) i = (σ ^ b) i) : a = b := by
  have hmin := unsignedCycleLen_eq_minimalPeriod σ i
  wlog hle : a ≤ b generalizing a b
  · exact (this hb ha hab.symm (Nat.le_of_not_le hle)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hd : (σ ^ d) i = i := (σ ^ a).injective (by rw [← Equiv.Perm.mul_apply, ← pow_add, hab])
  by_contra hne
  have hper : Function.IsPeriodicPt σ d i := by
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using hd
  have := hper.minimalPeriod_le (by omega)
  omega

/-- The orbit of `i` equals the image of `Finset.range (unsignedCycleLen σ i)`. -/
theorem image_range_unsignedCycleLen {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (Finset.range (unsignedCycleLen σ i)).image (fun r ↦ (σ ^ r) i) =
      Finset.univ.filter (σ.SameCycle i) := by
  apply Finset.eq_of_subset_of_card_le
  · intro j hj; rcases Finset.mem_image.mp hj with ⟨r, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, by simp⟩⟩
  · rw [Finset.card_image_of_injOn (fun a ha b hb ↦
        pow_injOn_range_unsignedCycleLen σ i (Finset.mem_range.mp ha) (Finset.mem_range.mp hb))]
    simp [unsignedCycleLen]

/-- Zero-based offset of `i` in the cycle generated by `μ` under `σ`. -/
def cycleLoc {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ i : Fin n) : ℕ :=
  let S := (Finset.range (unsignedCycleLen σ μ)).filter (fun r ↦ (σ ^ r) μ = i)
  if h : S.Nonempty then S.min' h else 0

/-- Specification of `cycleLoc`: if `σ.SameCycle μ i`, then `cycleLoc σ μ i < unsignedCycleLen σ μ`
and `(σ ^ cycleLoc σ μ i) μ = i`. -/
theorem cycleLoc_spec {n : ℕ} {σ : Equiv.Perm (Fin n)} {μ i : Fin n}
    (h : σ.SameCycle μ i) :
    cycleLoc σ μ i < unsignedCycleLen σ μ ∧ (σ ^ cycleLoc σ μ i) μ = i := by
  have hi : i ∈ (Finset.range (unsignedCycleLen σ μ)).image (fun r ↦ (σ ^ r) μ) := by
    rw [image_range_unsignedCycleLen]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
  have hne : ((Finset.range (unsignedCycleLen σ μ)).filter
      (fun s ↦ (σ ^ s) μ = (σ ^ r) μ)).Nonempty := ⟨r, Finset.mem_filter.mpr ⟨hr, rfl⟩⟩
  have hmem := Finset.min'_mem _ hne
  simp only [cycleLoc, dite_eq_left hne]
  exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp hmem).1, (Finset.mem_filter.mp hmem).2⟩

/-- Evaluation of `cycleLoc` on `(σ ^ r) μ` for `r < unsignedCycleLen σ μ`. -/
theorem cycleLoc_pow {n : ℕ} (σ : Equiv.Perm (Fin n)) (μ : Fin n) {r : ℕ}
    (hr : r < unsignedCycleLen σ μ) : cycleLoc σ μ ((σ ^ r) μ) = r := by
  have hsp := cycleLoc_spec (σ := σ) (μ := μ) (i := (σ ^ r) μ) ⟨r, by simp⟩
  exact pow_injOn_range_unsignedCycleLen σ μ hsp.1 hr hsp.2

/-- Construct a computable permutation `Equiv.Perm (Fin n)` from an injective function. -/
def permOfInj {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f) :
    Equiv.Perm (Fin n) :=
  let finv : Fin n → Fin n := fun i ↦
    let F := Finset.univ.filter (fun k : Fin n ↦ f k = i)
    if h : F.Nonempty then F.min' h else i
  { toFun := f
    invFun := finv
    left_inv := fun k ↦ by
      have hne : (Finset.univ.filter (fun m : Fin n ↦ f m = f k)).Nonempty := ⟨k, by simp⟩
      dsimp only [finv]; rw [dite_eq_left hne]
      exact hf (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    right_inv := fun i ↦ by
      rcases Finite.injective_iff_surjective.mp hf i with ⟨k, rfl⟩
      have hne : (Finset.univ.filter (fun m : Fin n ↦ f m = f k)).Nonempty := ⟨k, by simp⟩
      dsimp only [finv]; rw [dite_eq_left hne]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2 }

@[simp]
theorem permOfInj_apply {n : ℕ} (f : Fin n → Fin n) (hf : Function.Injective f)
    (k : Fin n) : permOfInj f hf k = f k := by rfl

/-! ### Split vs. non-split cycles of `SignedPerm n` and $s^B(n, k)$ -/

/-- A signed element $x \in [\pm n]$ lies in a non-split (odd) cycle of `π : SignedPerm n` if $x$
and $-x$ belong to the same cycle of `signedPermToPmPerm π`. -/
def IsNonSplitAt {n : ℕ} (π : SignedPerm n) (x : pmSet n) : Prop :=
  (signedPermToPmPerm π).SameCycle x (pmNeg x)

/-- A signed element $x \in [\pm n]$ lies in a split (even) cycle of `π : SignedPerm n` if $x$ and
$-x$ belong to distinct cycles of `signedPermToPmPerm π`. -/
def IsSplitAt {n : ℕ} (π : SignedPerm n) (x : pmSet n) : Prop :=
  ¬ IsNonSplitAt π x

@[simp]
theorem isNonSplitAt_iff {n : ℕ} {π : SignedPerm n} {x : pmSet n} :
    IsNonSplitAt π x ↔ (signedPermToPmPerm π).SameCycle x (pmNeg x) := by rfl

@[simp]
theorem isSplitAt_iff {n : ℕ} {π : SignedPerm n} {x : pmSet n} :
    IsSplitAt π x ↔ ¬ IsNonSplitAt π x := by rfl

/-- Decidability of `IsNonSplitAt`. -/
instance instDecidablePredIsNonSplitAt {n : ℕ} (π : SignedPerm n) :
    DecidablePred (IsNonSplitAt π) :=
  fun x ↦ decidable_of_iff ((signedPermToPmPerm π).SameCycle x (pmNeg x)) isNonSplitAt_iff.symm

/-- Decidability of `IsSplitAt`. -/
instance instDecidablePredIsSplitAt {n : ℕ} (π : SignedPerm n) :
    DecidablePred (IsSplitAt π) :=
  fun x ↦ decidable_of_iff (¬ IsNonSplitAt π x) isSplitAt_iff.symm

/-- Base-index non-split predicate on `Fin n`: `i` lies in a non-split cycle of `π` if the
positive element $+(i + 1) \in [\pm n]$ lies in a non-split cycle. -/
def IsNonSplitBaseAt {n : ℕ} (π : SignedPerm n) (i : Fin n) : Prop :=
  IsNonSplitAt π (posMemPmSet i)

@[simp]
theorem isNonSplitBaseAt_iff {n : ℕ} {π : SignedPerm n} {i : Fin n} :
    IsNonSplitBaseAt π i ↔ IsNonSplitAt π (posMemPmSet i) := by rfl

/-- Decidability of `IsNonSplitBaseAt`. -/
instance instDecidablePredIsNonSplitBaseAt {n : ℕ} (π : SignedPerm n) :
    DecidablePred (IsNonSplitBaseAt π) :=
  fun i ↦ decidable_of_iff (IsNonSplitAt π (posMemPmSet i)) isNonSplitBaseAt_iff.symm

private theorem signedPermToPmPerm_posMemPmSet_eq {n : ℕ} (π : SignedPerm n) (i : Fin n) :
    signedPermToPmPerm π (posMemPmSet i) =
      if π.IsNegative i then negMemPmSet (π.perm i) else posMemPmSet (π.perm i) := by
  ext
  rw [val_signedPermToPmPerm_posMemPmSet, π.signedVal_def]
  by_cases hs : π.sign i = true <;> simp [SignedPerm.isNegative_iff, hs]

private theorem signedPermToPmPerm_negMemPmSet_eq {n : ℕ} (π : SignedPerm n) (i : Fin n) :
    signedPermToPmPerm π (negMemPmSet i) =
      if π.IsNegative i then posMemPmSet (π.perm i) else negMemPmSet (π.perm i) := by
  rw [← pmNeg_posMemPmSet, signedPermToPmPerm_pmNeg, signedPermToPmPerm_posMemPmSet_eq]
  by_cases hs : π.sign i = true <;> simp [SignedPerm.isNegative_iff, hs]

/-- Absolute index of the `k`-th iterate of `signedPermToPmPerm π` on `x`. -/
theorem pmAbsFin_pow_signedPermToPmPerm {n : ℕ} (π : SignedPerm n) (k : ℕ) (x : pmSet n) :
    pmAbsFin (((signedPermToPmPerm π) ^ k) x) = (π.perm ^ k) (pmAbsFin x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pmAbsFin_signedPermToPmPerm, ih, ← Equiv.Perm.mul_apply,
      ← pow_succ']

/-- Explicit signed element obtained after `k` steps of `signedPermToPmPerm π` from
`posMemPmSet i`. -/
theorem pow_signedPermToPmPerm_posMemPmSet {n : ℕ} (π : SignedPerm n) (i : Fin n) (k : ℕ) :
    ((signedPermToPmPerm π) ^ k) (posMemPmSet i) =
      if Odd #{r ∈ Finset.range k | π.IsNegative ((π.perm ^ r) i)} then
        negMemPmSet ((π.perm ^ k) i)
      else
        posMemPmSet ((π.perm ^ k) i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((signedPermToPmPerm π) ^ (k + 1)) (posMemPmSet i) =
        signedPermToPmPerm π (((signedPermToPmPerm π) ^ k) (posMemPmSet i)) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hstep, ih, Finset.range_add_one, Finset.filter_insert]
    have hnotmem : k ∉ (Finset.range k).filter (fun r ↦ π.IsNegative ((π.perm ^ r) i)) := by simp
    have hperm : π.perm ((π.perm ^ k) i) = (π.perm ^ (k + 1)) i := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    by_cases hneg : π.IsNegative ((π.perm ^ k) i) <;>
      by_cases hodd : Odd #{r ∈ Finset.range k | π.IsNegative ((π.perm ^ r) i)}
    · have heven : ¬ Odd (#{r ∈ Finset.range k | π.IsNegative ((π.perm ^ r) i)} + 1) := by
        rcases hodd with ⟨m, hm⟩; rintro ⟨l, hl⟩; omega
      rw [ite_eq_left hodd, ite_eq_left hneg, Finset.card_insert_of_notMem hnotmem,
        ite_eq_right heven, signedPermToPmPerm_negMemPmSet_eq, ite_eq_left hneg, hperm]
    · have hodd' : Odd (#{r ∈ Finset.range k | π.IsNegative ((π.perm ^ r) i)} + 1) := by
        rw [Nat.not_odd_iff_even] at hodd; rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
      rw [ite_eq_right hodd, ite_eq_left hneg, Finset.card_insert_of_notMem hnotmem,
        ite_eq_left hodd', signedPermToPmPerm_posMemPmSet_eq, ite_eq_left hneg, hperm]
    · rw [ite_eq_left hodd, ite_eq_right hneg, ite_eq_left hodd,
        signedPermToPmPerm_negMemPmSet_eq, ite_eq_right hneg, hperm]
    · rw [ite_eq_right hodd, ite_eq_right hneg, ite_eq_right hodd,
        signedPermToPmPerm_posMemPmSet_eq, ite_eq_right hneg, hperm]

private theorem pow_mul_fix {α : Type*} (g : Equiv.Perm α) {x : α} (hx : g x = x) (q : ℕ) :
    (g ^ q) x = x := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hx]

/-- Parity characterization of non-split cycles: `i : Fin n` lies in a non-split cycle of `π` if
and only if its unsigned cycle `{j : Fin n | π.perm.SameCycle i j}` contains an odd number of
indices `j` with `π.IsNegative j`. -/
theorem isNonSplitBaseAt_iff_odd_card_neg {n : ℕ} (π : SignedPerm n) (i : Fin n) :
    IsNonSplitBaseAt π i ↔
      Odd #{j ∈ Finset.univ.filter (π.perm.SameCycle i) | π.IsNegative j} := by
  let L := unsignedCycleLen π.perm i
  have hcard : #{j ∈ Finset.univ.filter (π.perm.SameCycle i) | π.IsNegative j} =
      #{r ∈ Finset.range L | π.IsNegative ((π.perm ^ r) i)} := by
    rw [← image_range_unsignedCycleLen π.perm i, Finset.filter_image, Finset.card_image_of_injOn]
    intro a ha b hb hab
    exact pow_injOn_range_unsignedCycleLen π.perm i
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hb).1) hab
  rw [hcard]
  have hpowL := pow_signedPermToPmPerm_posMemPmSet π i L
  rw [pow_unsignedCycleLen_apply] at hpowL
  constructor
  · intro hns
    by_contra hnotodd
    have hfix : ((signedPermToPmPerm π) ^ L) (posMemPmSet i) = posMemPmSet i := by
      rw [hpowL, ite_eq_right hnotodd]
    rcases Equiv.Perm.SameCycle.exists_pow_eq' hns with ⟨m, _, hm⟩
    have hpm : (π.perm ^ m) i = i := by
      simpa [pmAbsFin_pow_signedPermToPmPerm] using congrArg pmAbsFin hm
    have hper : Function.IsPeriodicPt π.perm m i := by
      simpa [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow] using hpm
    have hdvd : L ∣ m := by
      change unsignedCycleLen π.perm i ∣ m
      rw [unsignedCycleLen_eq_minimalPeriod]; exact hper.minimalPeriod_dvd
    rcases hdvd with ⟨q, rfl⟩
    have hmq : ((signedPermToPmPerm π) ^ (L * q)) (posMemPmSet i) = posMemPmSet i := by
      rw [pow_mul]; exact pow_mul_fix ((signedPermToPmPerm π) ^ L) hfix q
    rw [hmq] at hm
    exact pmNeg_ne_self (posMemPmSet i) hm.symm
  · intro hodd
    exact ⟨(L : ℤ), by rw [zpow_natCast, hpowL, ite_eq_left hodd, pmNeg_posMemPmSet]⟩

/-- Invariance of `IsNonSplitBaseAt π` along unsigned cycles of `π.perm`. -/
theorem isNonSplitBaseAt_iff_of_sameCycle {n : ℕ} {π : SignedPerm n} {i j : Fin n}
    (hij : π.perm.SameCycle i j) : IsNonSplitBaseAt π i ↔ IsNonSplitBaseAt π j := by
  rw [isNonSplitBaseAt_iff_odd_card_neg, isNonSplitBaseAt_iff_odd_card_neg]
  have heq : Finset.univ.filter (π.perm.SameCycle i) = Finset.univ.filter (π.perm.SameCycle j) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hik ↦ hij.symm.trans hik, fun hjk ↦ hij.trans hjk⟩
  rw [heq]

/-- Cycle minima of non-split cycles of `π : SignedPerm n`. -/
def nonSplitCycleMinima {n : ℕ} (π : SignedPerm n) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ IsCycleMin π.perm i ∧ IsNonSplitBaseAt π i)

/-- Cycle minima of split cycles of `π : SignedPerm n`. -/
def splitCycleMinima {n : ℕ} (π : SignedPerm n) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ IsCycleMin π.perm i ∧ ¬ IsNonSplitBaseAt π i)

@[simp]
theorem mem_nonSplitCycleMinima {n : ℕ} {π : SignedPerm n} {i : Fin n} :
    i ∈ nonSplitCycleMinima π ↔ IsCycleMin π.perm i ∧ IsNonSplitBaseAt π i := by
  simp [nonSplitCycleMinima]

@[simp]
theorem mem_splitCycleMinima {n : ℕ} {π : SignedPerm n} {i : Fin n} :
    i ∈ splitCycleMinima π ↔ IsCycleMin π.perm i ∧ ¬ IsNonSplitBaseAt π i := by
  simp [splitCycleMinima]

/-- Number of non-split cycles of `π : SignedPerm n`. -/
def nonSplitCycleCount {n : ℕ} (π : SignedPerm n) : ℕ :=
  #(nonSplitCycleMinima π)

/-- Definitional unfolding of `nonSplitCycleCount`. -/
theorem nonSplitCycleCount_def {n : ℕ} (π : SignedPerm n) :
    nonSplitCycleCount π = #(nonSplitCycleMinima π) := by rfl

/-- Total number of representative signed cycles (non-split cycles plus `{C, -C}` split pairs) of
`π : SignedPerm n`, equal to `TauCeti.orbitCount π.perm`. -/
noncomputable def repCycleCount {n : ℕ} (π : SignedPerm n) : ℕ :=
  TauCeti.orbitCount π.perm

/-- Definitional unfolding of `repCycleCount`. -/
theorem repCycleCount_def {n : ℕ} (π : SignedPerm n) :
    repCycleCount π = TauCeti.orbitCount π.perm := by rfl

/-- Partition of cycle minima into non-split and split cycle minima:
`#(nonSplitCycleMinima π) + #(splitCycleMinima π) = repCycleCount π`. -/
theorem nonSplitCycleCount_add_card_splitCycleMinima {n : ℕ} (π : SignedPerm n) :
    nonSplitCycleCount π + #(splitCycleMinima π) = repCycleCount π := by
  rw [nonSplitCycleCount, repCycleCount, ← card_filter_isCycleMin π.perm]
  have hunion : nonSplitCycleMinima π ∪ splitCycleMinima π =
      Finset.univ.filter (IsCycleMin π.perm) := by
    ext i
    simp only [Finset.mem_union, mem_nonSplitCycleMinima, mem_splitCycleMinima, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint (nonSplitCycleMinima π) (splitCycleMinima π) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (mem_splitCycleMinima.mp h2).2
      (mem_nonSplitCycleMinima.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Every signed permutation of `Fin n` has at most `n` non-split cycles. -/
theorem nonSplitCycleCount_le {n : ℕ} (π : SignedPerm n) : nonSplitCycleCount π ≤ n := by
  rw [nonSplitCycleCount]
  simpa using (nonSplitCycleMinima π).card_le_univ

private theorem nonSplitCycleMinima_eq_filter_odd {n : ℕ} (π : SignedPerm n) :
    nonSplitCycleMinima π = Finset.univ.filter (fun i ↦
      IsCycleMin π.perm i ∧
        Odd #{j ∈ Finset.univ.filter (π.perm.SameCycle i) | π.IsNegative j}) := by
  ext i
  simp only [mem_nonSplitCycleMinima, Finset.mem_filter, Finset.mem_univ, true_and,
    isNonSplitBaseAt_iff_odd_card_neg]

private theorem splitCycleMinima_eq_filter_not_odd {n : ℕ} (π : SignedPerm n) :
    splitCycleMinima π = Finset.univ.filter (fun i ↦
      IsCycleMin π.perm i ∧
        ¬ Odd #{j ∈ Finset.univ.filter (π.perm.SameCycle i) | π.IsNegative j}) := by
  ext i
  simp only [mem_splitCycleMinima, Finset.mem_filter, Finset.mem_univ, true_and,
    isNonSplitBaseAt_iff_odd_card_neg]

private theorem examCyclesPerm_eq :
    examCyclesPerm =
      ⟨Equiv.swap (0 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4, ![true, false, true, false, true]⟩ := by
  apply SignedPerm.eq_of_forall_signedVal
  have hw := examCyclesPerm_window
  simp only [List.cons.injEq, and_true] at hw
  intro i
  fin_cases i
  · exact hw.1.trans (by decide)
  · exact hw.2.1.trans (by decide)
  · exact hw.2.2.1.trans (by decide)
  · exact hw.2.2.2.1.trans (by decide)
  · exact hw.2.2.2.2.trans (by decide)

/-- Non-split cycle minima of `examCyclesPerm = [-3, 2, -1, 5, -4]`: unique minimum `3 : Fin 5`
(corresponding to element `4` in `(4, 5, -4, -5)`). -/
theorem nonSplitCycleMinima_examCyclesPerm : nonSplitCycleMinima examCyclesPerm = {3} := by
  rw [nonSplitCycleMinima_eq_filter_odd, examCyclesPerm_eq]; decide

/-- Split cycle minima of `examCyclesPerm = [-3, 2, -1, 5, -4]`: minima `0, 1 : Fin 5`
(corresponding to elements `1, 2` in `(1, -3)(3, -1)` and `(2)(-2)`). -/
theorem splitCycleMinima_examCyclesPerm : splitCycleMinima examCyclesPerm = {0, 1} := by
  rw [splitCycleMinima_eq_filter_not_odd, examCyclesPerm_eq]; decide

/-- Verification that `examCyclesPerm` has `1` non-split cycle and `2` split cycle pairs. -/
theorem cycleCounts_examCyclesPerm :
    nonSplitCycleCount examCyclesPerm = 1 ∧ #(splitCycleMinima examCyclesPerm) = 2 := by
  rw [nonSplitCycleCount, nonSplitCycleMinima_examCyclesPerm, splitCycleMinima_examCyclesPerm]
  decide

/-- The Stirling number of type $B$ of the first kind $s^B(n, k)$: the number of signed
permutations in $B_n$ having $k$ non-split cycles. -/
def typeBStirlingFirst (n k : ℕ) : ℕ :=
  #{π : SignedPerm n | nonSplitCycleCount π = k}

/-- Definitional unfolding of `typeBStirlingFirst`. -/
theorem typeBStirlingFirst_def (n k : ℕ) :
    typeBStirlingFirst n k = #{π : SignedPerm n | nonSplitCycleCount π = k} := by rfl

/-- Vanishing of $s^B(n, k)$ for $k > n$. -/
theorem typeBStirlingFirst_eq_zero_of_gt {n k : ℕ} (h : n < k) : typeBStirlingFirst n k = 0 := by
  rw [typeBStirlingFirst, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro π _; have := nonSplitCycleCount_le π; omega

/-- Diagonal boundary value $s^B(n, n) = 1$ for every $n \ge 0$, witnessed uniquely by the central
inversion $i \mapsto -i$. -/
theorem typeBStirlingFirst_self (n : ℕ) : typeBStirlingFirst n n = 1 := by
  let π₀ : SignedPerm n := ⟨1, fun _ ↦ true⟩
  suffices Finset.univ.filter (fun π : SignedPerm n ↦ nonSplitCycleCount π = n) = {π₀} by
    rw [typeBStirlingFirst, this, Finset.card_singleton]
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hcard
    have huniv : nonSplitCycleMinima π = Finset.univ :=
      Finset.eq_univ_of_card (nonSplitCycleMinima π) (by simpa [nonSplitCycleCount] using hcard)
    have hmem : ∀ i : Fin n, IsCycleMin π.perm i ∧ IsNonSplitBaseAt π i := fun i ↦
      mem_nonSplitCycleMinima.mp (huniv ▸ Finset.mem_univ i)
    have hperm : π.perm = 1 := by
      ext i
      exact congrArg Fin.val (le_antisymm ((hmem (π.perm i)).1 i ⟨-1, by simp⟩)
        ((hmem i).1 (π.perm i) ⟨1, by simp⟩))
    have hsign : π.sign = fun _ ↦ true := by
      funext i
      have hns := (isNonSplitBaseAt_iff_odd_card_neg π i).mp (hmem i).2
      have horb : Finset.univ.filter (π.perm.SameCycle i) = {i} := by
        ext j; simp [hperm, Equiv.Perm.SameCycle, eq_comm]
      rw [horb] at hns
      by_cases hs : π.sign i = true
      · exact hs
      · have hemp : ({j ∈ ({i} : Finset (Fin n)) | π.IsNegative j}) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]; rintro rfl; simpa [SignedPerm.isNegative_iff] using hs
        rw [hemp] at hns; simp at hns
    cases π
    exact SignedPerm.mk.injEq _ _ _ _ |>.mpr ⟨hperm, hsign⟩
  · rintro rfl
    have huniv : nonSplitCycleMinima π₀ = Finset.univ := by
      ext i
      simp only [mem_nonSplitCycleMinima, Finset.mem_univ, iff_true]
      refine ⟨fun j ⟨z, hzj⟩ ↦ by subst hzj; simp [π₀], ?_⟩
      rw [isNonSplitBaseAt_iff_odd_card_neg]
      have horb : Finset.univ.filter (π₀.perm.SameCycle i) = {i} := by
        ext j; simp [π₀, Equiv.Perm.SameCycle, eq_comm]
      rw [horb]; simp [π₀, SignedPerm.isNegative_iff]
    simp [nonSplitCycleCount, huniv]

private theorem typeBStirlingFirst_eq_card_odd (n k : ℕ) :
    typeBStirlingFirst n k = #{π : SignedPerm n |
      #{i : Fin n | IsCycleMin π.perm i ∧
        Odd #{j ∈ Finset.univ.filter (π.perm.SameCycle i) | π.IsNegative j}} = k} := by
  simp only [typeBStirlingFirst, nonSplitCycleCount, nonSplitCycleMinima_eq_filter_odd]

/-- Boundary value $s^B(0, 0) = 1$. -/
theorem typeBStirlingFirst_zero_zero : typeBStirlingFirst 0 0 = 1 := by decide

/-- Boundary value $s^B(1, 0) = 1$. -/
theorem typeBStirlingFirst_one_zero : typeBStirlingFirst 1 0 = 1 := by
  rw [typeBStirlingFirst_eq_card_odd]; decide

/-- At $n = 2$, $s^B(2, 0) = 3 \neq 1$, witnessing the copy-paste erratum in $s^B(n, 0) = 1$. -/
theorem typeBStirlingFirst_two_zero : typeBStirlingFirst 2 0 = 3 := by
  rw [typeBStirlingFirst_eq_card_odd]; decide

end Papers.arxiv_2401_08365
