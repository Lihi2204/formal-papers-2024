module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, "Quotient sets in
   nonabelian groups", arXiv:2404.06887, https://arxiv.org/abs/2404.06887. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2404_06887.Sufficiency

/-!
# High-Representation Stabilizer Reduction and Half-Threshold Estimate

This module formalizes the stabilizer reduction and representation-count estimates in Section 4 of
V. F. Lev's paper *Quotient sets in nonabelian groups* (`arXiv:2404.06887`, lines 363–482) for a
finite subset $A$ of an arbitrary group $G$ with quotient set $Q = A^{-1} A$:

1. **Self-quotient lower bounds**: $|A| \le |A^{-1} A|$ and $2 |A| \le |A^{-1} A| + r(g)$ for
   $g \in A^{-1} A$, where $r(g) = A^{-1}.\mathrm{convolution}\, A\, g$.
2. **High-representation subset $Q^+$ and stabilizer subgroup $F = \langle Q^+ \rangle$**:
   $Q^+ = \{g \in A^{-1} A : |A^{-1} A| < r(g) + |A|\}$ (`Set.highRepSet`) and
   $F = \langle Q^+ \rangle$ (`Set.highRepSubgroup`), satisfying $1 \in Q^+$ when
   $|A^{-1} A| < \frac{5}{3} |A|$, $Q^+ Q = Q Q^+ = F Q = Q F = Q$, finiteness of $F$ and $A F$,
   and $(A F)^{-1} (A F) = A^{-1} A$.
3. **Stabilized regime $A F = A$**: collapse $F = Q^+$, $r(g) = |A| \iff g \in F$, the two-sided
   bound $2 |A| - |A^{-1} A| \le r(g) \le |A^{-1} A| - |A|$ for $g \in A^{-1} A$ with $r(g) < |A|$,
   divisibility $|F| \mid |A|$ and $|F| \mid |A^{-1} A|$, the $k \in \{1, 2\}$ cases, and
   $|A^{-1} A| \le (\lceil \frac{5}{3} k \rceil - 1) |F|$ for $k = |A| / |F|$.
4. **Half-threshold subset $Q_1$ and $|Q_1| \ge |A| + |F|$**: $Q_1 = \{g \in A^{-1} A :
   |A| < 2 r(g)\}$ (`Set.halfRepSet`), $Q_1^{-1} Q_1 \subseteq A^{-1} A$, $r(g f) = r(g)$,
   $Q_1 F = Q_1$, $|F| \mid |Q_1|$, and $|Q_1| \ge |A| + |F|$ when $3 |F| \le |A|$.

## Main declarations

* `Set.ncard_le_ncard_inv_mul_self`,
  `Set.two_mul_ncard_le_ncard_inv_mul_self_add_convolution`,
  `Set.two_mul_ncard_sub_ncard_inv_mul_self_le_convolution`.
* `Set.highRepSet`, `Set.highRepSet_def`, `Set.mem_highRepSet_iff`,
  `Set.mem_highRepSet_iff_sub_lt`, `Set.mem_highRepSet_iff_nat_sub_lt`,
  `Set.highRepSet_subset_inv_mul_self`, `Set.finite_highRepSet`, `Set.one_mem_highRepSet`,
  `Set.inv_mem_highRepSet_iff`, `Set.inv_highRepSet`.
* `Set.highRepSubgroup`, `Set.highRepSubgroup_def`, `Set.highRepSet_subset_highRepSubgroup`,
  `Set.smul_inv_mul_self_eq_of_mem_highRepSet`, `Set.highRepSet_mul_inv_mul_self_eq`,
  `Set.inv_mul_self_mul_highRepSet_eq`, `Set.highRepSubgroup_mul_inv_mul_self_eq`,
  `Set.inv_mul_self_mul_highRepSubgroup_eq`, `Set.coe_highRepSubgroup_subset_inv_mul_self`,
  `Set.finite_highRepSubgroup`, `Set.subset_mul_highRepSubgroup`, `Set.finite_mul_highRepSubgroup`,
  `Set.inv_mul_self_mul_highRepSubgroup`.
* `Set.coe_highRepSubgroup_eq_highRepSet`,
  `Set.inv_convolution_self_eq_ncard_iff_mem_highRepSubgroup`,
  `Set.convolution_bounds_of_lt_ncard`, `Set.convolution_nat_bounds_of_lt_ncard`,
  `Set.ncard_highRepSubgroup_dvd_ncard`, `Set.ncard_highRepSubgroup_dvd_ncard_inv_mul_self`,
  `Set.eq_leftCoset_of_ncard_eq_ncard_highRepSubgroup`,
  `Set.eq_union_two_leftCosets_of_ncard_eq_two_mul_highRepSubgroup`,
  `Set.ncard_inv_mul_self_le_ceil_five_thirds_sub_one_mul`.
* `Set.halfRepSet`, `Set.halfRepSet_def`, `Set.mem_halfRepSet_iff`,
  `Set.mem_halfRepSet_iff_half_lt`, `Set.halfRepSet_subset_inv_mul_self`, `Set.finite_halfRepSet`,
  `Set.one_mem_halfRepSet`, `Set.inv_mem_halfRepSet_iff`, `Set.inv_halfRepSet`,
  `Set.inv_mul_self_halfRepSet_subset`, `Set.coe_highRepSubgroup_subset_halfRepSet`,
  `Set.inv_convolution_self_mul_of_mem_highRepSubgroup`,
  `Set.halfRepSet_mul_highRepSubgroup_eq`, `Set.ncard_highRepSubgroup_dvd_ncard_halfRepSet`,
  `Set.ncard_add_ncard_highRepSubgroup_le_ncard_halfRepSet`.

## Source correspondence

* `main.tex`, `\label{e:rgQ}` (lines 363–369):
  `Set.ncard_le_ncard_inv_mul_self`, `Set.two_mul_ncard_le_ncard_inv_mul_self_add_convolution`,
  `Set.two_mul_ncard_sub_ncard_inv_mul_self_le_convolution`.
* `main.tex`, $Q^+$, $F = \langle Q^+ \rangle$, and `\label{e:1002a}`
  (lines 371–383): `Set.highRepSet`, `Set.one_mem_highRepSet`, `Set.inv_highRepSet`,
  `Set.highRepSubgroup`, `Set.smul_inv_mul_self_eq_of_mem_highRepSet`,
  `Set.highRepSet_mul_inv_mul_self_eq`, `Set.inv_mul_self_mul_highRepSet_eq`,
  `Set.highRepSubgroup_mul_inv_mul_self_eq`, `Set.inv_mul_self_mul_highRepSubgroup_eq`,
  `Set.inv_mul_self_mul_highRepSubgroup` (generalizing $F Q = Q F = Q$, finiteness of $F$, and
  $(A F)^{-1} (A F) = A^{-1} A$ to all finite subsets $A \subseteq G$).
* `main.tex`, `\label{e:AF}`, two-sided bound, $k \in \{1, 2\}$,
  and `\label{e:QF}` (lines 405–435): `Set.coe_highRepSubgroup_eq_highRepSet`,
  `Set.inv_convolution_self_eq_ncard_iff_mem_highRepSubgroup`,
  `Set.convolution_bounds_of_lt_ncard`, `Set.convolution_nat_bounds_of_lt_ncard`,
  `Set.ncard_highRepSubgroup_dvd_ncard`, `Set.ncard_highRepSubgroup_dvd_ncard_inv_mul_self`,
  `Set.eq_leftCoset_of_ncard_eq_ncard_highRepSubgroup`,
  `Set.eq_union_two_leftCosets_of_ncard_eq_two_mul_highRepSubgroup`,
  `Set.ncard_inv_mul_self_le_ceil_five_thirds_sub_one_mul`.
* `main.tex`, $Q_1$, `\label{e:01A}`, and $Q_1^{-1} Q_1 \subseteq Q$
  (lines 444–482): `Set.halfRepSet`, `Set.inv_mul_self_halfRepSet_subset`,
  `Set.inv_convolution_self_mul_of_mem_highRepSubgroup`, `Set.halfRepSet_mul_highRepSubgroup_eq`,
  `Set.ncard_highRepSubgroup_dvd_ncard_halfRepSet`,
  `Set.ncard_add_ncard_highRepSubgroup_le_ncard_halfRepSet`.
-/

public section

open MulOpposite
open scoped Finset Pointwise

namespace Papers.arxiv_2404_06887

namespace Set

open _root_.Set

/-! ### 1. Basic cardinality and Kemperman--Wehn self-quotient lower bounds -/

section BasicBounds

variable {G : Type*} [Group G]

private lemma ncard_inv_eq (S : Set G) : S⁻¹.ncard = S.ncard := by
  rw [← image_inv_eq_inv]
  exact ncard_image_of_injective S inv_injective

private lemma ncard_smul_set_eq (g : G) (S : Set G) : (g • S).ncard = S.ncard := by
  rw [← image_smul]
  exact ncard_image_of_injective S (MulAction.injective g)

private lemma finite_smul_set_of_finite {S : Set G} (hS : S.Finite) (g : G) : (g • S).Finite := by
  rw [← image_smul]
  exact hS.image _

private lemma inv_inv_mul_self (A : Set G) : (A⁻¹ * A)⁻¹ = A⁻¹ * A := by
  rw [mul_inv_rev, inv_inv]

/-- For any finite subset `A` of a group `G`, `A.ncard ≤ (A⁻¹ * A).ncard`. -/
theorem ncard_le_ncard_inv_mul_self {A : Set G} (hA : A.Finite) :
    A.ncard ≤ (A⁻¹ * A).ncard := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have hsub : a⁻¹ • A ⊆ A⁻¹ * A := by
      rintro _ ⟨b, hb, rfl⟩
      exact mul_mem_mul (inv_mem_inv.mpr ha) hb
    rw [← ncard_smul_set_eq a⁻¹ A]
    exact ncard_le_ncard hsub (hA.inv.mul hA)

/-- Kemperman--Wehn lower bound for self-quotients: for any finite subset `A` of a group `G` and
any `g ∈ A⁻¹ * A`, `2 * A.ncard ≤ (A⁻¹ * A).ncard + A⁻¹.convolution A g`. -/
theorem two_mul_ncard_le_ncard_inv_mul_self_add_convolution {A : Set G} (hA : A.Finite)
    {g : G} (hg : g ∈ A⁻¹ * A) :
    2 * A.ncard ≤ (A⁻¹ * A).ncard + A⁻¹.convolution A g := by
  have hkw := ncard_add_ncard_le_ncard_mul_add_convolution hA.inv hA hg
  rwa [ncard_inv_eq, ← two_mul] at hkw

/-- Integer-subtracted Kemperman--Wehn lower bound for self-quotients: for any finite subset `A` of
a group `G` and any `g ∈ A⁻¹ * A`,
`2 * (A.ncard : ℤ) - (A⁻¹ * A).ncard ≤ A⁻¹.convolution A g`. -/
theorem two_mul_ncard_sub_ncard_inv_mul_self_le_convolution {A : Set G} (hA : A.Finite)
    {g : G} (hg : g ∈ A⁻¹ * A) :
    2 * (A.ncard : ℤ) - (A⁻¹ * A).ncard ≤ A⁻¹.convolution A g := by
  have h := two_mul_ncard_le_ncard_inv_mul_self_add_convolution hA hg
  omega

end BasicBounds

/-! ### 2. High-representation subset `Q⁺` and stabilizer subgroup `F = ⟨Q⁺⟩` -/

section HighRep

variable {G : Type*} [Group G]

/-- The high-representation subset `Q⁺` of `A⁻¹ * A`, consisting of elements `g ∈ A⁻¹ * A` whose
representation count satisfies `(A⁻¹ * A).ncard < A⁻¹.convolution A g + A.ncard` (formulated with
addition to avoid truncated natural-number subtraction). -/
def highRepSet (A : Set G) : Set G :=
  {g ∈ A⁻¹ * A | (A⁻¹ * A).ncard < A⁻¹.convolution A g + A.ncard}

/-- Definitional description of `Set.highRepSet`. -/
theorem highRepSet_def (A : Set G) :
    highRepSet A = {g ∈ A⁻¹ * A | (A⁻¹ * A).ncard < A⁻¹.convolution A g + A.ncard} := by
  rfl

@[simp, grind =]
theorem mem_highRepSet_iff {A : Set G} {g : G} :
    g ∈ highRepSet A ↔ g ∈ A⁻¹ * A ∧ (A⁻¹ * A).ncard < A⁻¹.convolution A g + A.ncard := by
  rfl

/-- Integer-difference characterization of membership in `Set.highRepSet`: `g ∈ highRepSet A` holds
if and only if `g ∈ A⁻¹ * A` and `((A⁻¹ * A).ncard : ℤ) - A.ncard < A⁻¹.convolution A g`. -/
theorem mem_highRepSet_iff_sub_lt {A : Set G} {g : G} :
    g ∈ highRepSet A ↔
      g ∈ A⁻¹ * A ∧ ((A⁻¹ * A).ncard : ℤ) - A.ncard < A⁻¹.convolution A g := by
  rw [mem_highRepSet_iff]
  refine and_congr_right' ?_
  omega

/-- Natural-subtraction characterization of membership in `Set.highRepSet` for a finite set `A`. -/
theorem mem_highRepSet_iff_nat_sub_lt {A : Set G} (hA : A.Finite) {g : G} :
    g ∈ highRepSet A ↔
      g ∈ A⁻¹ * A ∧ (A⁻¹ * A).ncard - A.ncard < A⁻¹.convolution A g := by
  rw [mem_highRepSet_iff]
  exact and_congr_right' (Nat.sub_lt_iff_lt_add (ncard_le_ncard_inv_mul_self hA)).symm

/-- Every element of `highRepSet A` belongs to `A⁻¹ * A`. -/
theorem highRepSet_subset_inv_mul_self (A : Set G) : highRepSet A ⊆ A⁻¹ * A :=
  sep_subset _ _

/-- If `A` is finite, then `highRepSet A` is finite. -/
theorem finite_highRepSet {A : Set G} (hA : A.Finite) : (highRepSet A).Finite :=
  (hA.inv.mul hA).subset (highRepSet_subset_inv_mul_self A)

private lemma ncard_pos_and_inv_mul_self_lt_two_mul {A : Set G}
    (hQ : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard) :
    0 < A.ncard ∧ (A⁻¹ * A).ncard < 2 * A.ncard := by
  have hQ_nonneg : (0 : ℝ) ≤ ((A⁻¹ * A).ncard : ℝ) := Nat.cast_nonneg _
  have hA_pos_real : (0 : ℝ) < (A.ncard : ℝ) := by linarith
  have hlt_real : ((A⁻¹ * A).ncard : ℝ) < ((2 * A.ncard : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨Nat.cast_pos.mp hA_pos_real, Nat.cast_lt.mp hlt_real⟩

private lemma one_mem_inv_mul_self_of_nonempty {A : Set G} (hne : A.Nonempty) :
    (1 : G) ∈ A⁻¹ * A := by
  obtain ⟨a, ha⟩ := hne
  exact inv_mul_cancel a ▸ mul_mem_mul (inv_mem_inv.mpr ha) ha

/-- If `A` is finite and `((A⁻¹ * A).ncard : ℝ) < (5 / 3) * A.ncard`, then `1 ∈ highRepSet A`. -/
theorem one_mem_highRepSet {A : Set G} (hA : A.Finite)
    (hQ : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard) :
    (1 : G) ∈ highRepSet A := by
  obtain ⟨hA_pos, hlt2⟩ := ncard_pos_and_inv_mul_self_lt_two_mul hQ
  rw [mem_highRepSet_iff, inv_convolution_self_one, ← two_mul]
  exact ⟨one_mem_inv_mul_self_of_nonempty ((ncard_pos hA).mp hA_pos), hlt2⟩

/-- Membership in `highRepSet A` is invariant under group inversion. -/
theorem inv_mem_highRepSet_iff {A : Set G} {g : G} :
    g⁻¹ ∈ highRepSet A ↔ g ∈ highRepSet A := by
  rw [mem_highRepSet_iff, mem_highRepSet_iff, ← mem_inv, inv_inv_mul_self, inv_convolution_self_inv]

/-- The high-representation subset `highRepSet A` is symmetric under pointwise inversion. -/
@[simp]
theorem inv_highRepSet (A : Set G) : (highRepSet A)⁻¹ = highRepSet A := by
  ext g
  rw [mem_inv, inv_mem_highRepSet_iff]

/-- The subgroup `F = ⟨Q⁺⟩` generated by the high-representation subset `highRepSet A`. -/
def highRepSubgroup (A : Set G) : Subgroup G :=
  Subgroup.closure (highRepSet A)

/-- Definitional description of `Set.highRepSubgroup`. -/
theorem highRepSubgroup_def (A : Set G) :
    highRepSubgroup A = Subgroup.closure (highRepSet A) := by
  rfl

/-- `highRepSet A` is contained in the carrier of `highRepSubgroup A`. -/
theorem highRepSet_subset_highRepSubgroup (A : Set G) :
    highRepSet A ⊆ (highRepSubgroup A : Set G) :=
  Subgroup.subset_closure

/-- For any finite subset `A` of a group `G` and any `g₀ ∈ highRepSet A`, left translation by `g₀`
stabilizes the quotient set `A⁻¹ * A`. -/
theorem smul_inv_mul_self_eq_of_mem_highRepSet {A : Set G} (hA : A.Finite) {g₀ : G}
    (hg₀ : g₀ ∈ highRepSet A) :
    g₀ • (A⁻¹ * A) = A⁻¹ * A := by
  have hQ_fin : (A⁻¹ * A).Finite := hA.inv.mul hA
  have hsub : A⁻¹ * A ⊆ g₀ • (A⁻¹ * A) := by
    intro g hg
    have hkw := two_mul_ncard_le_ncard_inv_mul_self_add_convolution hA hg
    have hg₀_lt := (mem_highRepSet_iff.mp hg₀).2
    have hbox : A.ncard < A⁻¹.convolution A g₀ + A⁻¹.convolution A g := by omega
    exact ⟨g₀⁻¹ * g, inv_mul_mem_inv_mul_self_of_ncard_lt_add_convolution hA hbox,
      mul_inv_cancel_left g₀ g⟩
  exact (eq_of_subset_of_ncard_le hsub (ncard_smul_set_eq g₀ (A⁻¹ * A)).le
    (finite_smul_set_of_finite hQ_fin g₀)).symm

private lemma op_smul_inv_mul_self_eq_of_mem_highRepSet {A : Set G} (hA : A.Finite) {g₀ : G}
    (hg₀ : g₀ ∈ highRepSet A) :
    op g₀ • (A⁻¹ * A) = A⁻¹ * A := by
  have hleft := smul_inv_mul_self_eq_of_mem_highRepSet hA (inv_mem_highRepSet_iff.mpr hg₀)
  calc
    op g₀ • (A⁻¹ * A) = (A⁻¹ * A) * {g₀} := (mul_singleton).symm
    _ = ((A⁻¹ * A) * {g₀})⁻¹⁻¹ := (inv_inv _).symm
    _ = ({g₀⁻¹} * (A⁻¹ * A))⁻¹ := by rw [mul_inv_rev, inv_singleton, inv_inv_mul_self]
    _ = (g₀⁻¹ • (A⁻¹ * A))⁻¹ := by
        congr 1; ext x
        simp only [mem_mul, mem_singleton_iff, exists_eq_left, mem_smul_set, smul_eq_mul]
    _ = A⁻¹ * A := by rw [hleft, inv_inv_mul_self]

/-- If `A` is finite and `((A⁻¹ * A).ncard : ℝ) < (5 / 3) * A.ncard`, then
`highRepSet A * (A⁻¹ * A) = A⁻¹ * A`. -/
theorem highRepSet_mul_inv_mul_self_eq {A : Set G} (hA : A.Finite)
    (hQ : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard) :
    highRepSet A * (A⁻¹ * A) = A⁻¹ * A := by
  refine Subset.antisymm ?_ fun q hq ↦ one_mul q ▸ mul_mem_mul (one_mem_highRepSet hA hQ) hq
  rintro _ ⟨g₀, hg₀, q, hq, rfl⟩
  rw [← smul_inv_mul_self_eq_of_mem_highRepSet hA hg₀]
  exact smul_mem_smul_set hq

/-- If `A` is finite and `((A⁻¹ * A).ncard : ℝ) < (5 / 3) * A.ncard`, then
`(A⁻¹ * A) * highRepSet A = A⁻¹ * A`. -/
theorem inv_mul_self_mul_highRepSet_eq {A : Set G} (hA : A.Finite)
    (hQ : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard) :
    (A⁻¹ * A) * highRepSet A = A⁻¹ * A := by
  calc
    (A⁻¹ * A) * highRepSet A = ((A⁻¹ * A) * highRepSet A)⁻¹⁻¹ := (inv_inv _).symm
    _ = ((highRepSet A)⁻¹ * (A⁻¹ * A)⁻¹)⁻¹ := by rw [mul_inv_rev]
    _ = (highRepSet A * (A⁻¹ * A))⁻¹ := by rw [inv_highRepSet, inv_inv_mul_self]
    _ = A⁻¹ * A := by rw [highRepSet_mul_inv_mul_self_eq hA hQ, inv_inv_mul_self]

private def invMulSelfStabilizerSubgroup (A : Set G) : Subgroup G where
  carrier := {x : G | x • (A⁻¹ * A) = A⁻¹ * A ∧ op x • (A⁻¹ * A) = A⁻¹ * A}
  one_mem' := ⟨one_smul G _, one_smul Gᵐᵒᵖ _⟩
  mul_mem' := by
    rintro x y ⟨hxL, hxR⟩ ⟨hyL, hyR⟩
    exact ⟨by rw [mul_smul, hyL, hxL], by rw [op_mul, mul_smul, hxR, hyR]⟩
  inv_mem' := by
    rintro x ⟨hxL, hxR⟩
    refine ⟨?_, ?_⟩
    · nth_rw 1 [← hxL]
      exact inv_smul_smul x (A⁻¹ * A)
    · rw [op_inv]
      nth_rw 1 [← hxR]
      exact inv_smul_smul (op x) (A⁻¹ * A)

private lemma highRepSubgroup_le_invMulSelfStabilizerSubgroup {A : Set G} (hA : A.Finite) :
    highRepSubgroup A ≤ invMulSelfStabilizerSubgroup A :=
  (Subgroup.closure_le (invMulSelfStabilizerSubgroup A)).mpr fun _ hg₀ ↦
    ⟨smul_inv_mul_self_eq_of_mem_highRepSet hA hg₀,
      op_smul_inv_mul_self_eq_of_mem_highRepSet hA hg₀⟩

/-- For any finite subset `A` of a group `G`, left multiplication by `highRepSubgroup A` stabilizes
`A⁻¹ * A`. -/
theorem highRepSubgroup_mul_inv_mul_self_eq {A : Set G} (hA : A.Finite) :
    (highRepSubgroup A : Set G) * (A⁻¹ * A) = A⁻¹ * A := by
  refine Subset.antisymm ?_ fun q hq ↦ one_mul q ▸ mul_mem_mul (highRepSubgroup A).one_mem hq
  rintro _ ⟨f, hf, q, hq, rfl⟩
  rw [← (highRepSubgroup_le_invMulSelfStabilizerSubgroup hA hf).1]
  exact smul_mem_smul_set hq

/-- For any finite subset `A` of a group `G`, right multiplication by `highRepSubgroup A` stabilizes
`A⁻¹ * A`. -/
theorem inv_mul_self_mul_highRepSubgroup_eq {A : Set G} (hA : A.Finite) :
    (A⁻¹ * A) * (highRepSubgroup A : Set G) = A⁻¹ * A := by
  refine Subset.antisymm ?_ fun q hq ↦ mul_one q ▸ mul_mem_mul hq (highRepSubgroup A).one_mem
  rintro _ ⟨q, hq, f, hf, rfl⟩
  rw [← (highRepSubgroup_le_invMulSelfStabilizerSubgroup hA hf).2]
  exact smul_mem_smul_set hq

private lemma coe_highRepSubgroup_subset_inv_mul_self_of_nonempty {A : Set G} (hA : A.Finite)
    (hne : A.Nonempty) :
    (highRepSubgroup A : Set G) ⊆ A⁻¹ * A := fun f hf ↦ by
  rw [← highRepSubgroup_mul_inv_mul_self_eq hA]
  exact mul_one f ▸ mul_mem_mul hf (one_mem_inv_mul_self_of_nonempty hne)

/-- If `A` is finite and `((A⁻¹ * A).ncard : ℝ) < (5 / 3) * A.ncard`, then the carrier of
`highRepSubgroup A` is contained in `A⁻¹ * A`. -/
theorem coe_highRepSubgroup_subset_inv_mul_self {A : Set G} (hA : A.Finite)
    (hQ : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard) :
    (highRepSubgroup A : Set G) ⊆ A⁻¹ * A :=
  coe_highRepSubgroup_subset_inv_mul_self_of_nonempty hA
    ((ncard_pos hA).mp (ncard_pos_and_inv_mul_self_lt_two_mul hQ).1)

/-- For any finite subset `A` of a group `G`, the subgroup `highRepSubgroup A` has finite
carrier. -/
theorem finite_highRepSubgroup {A : Set G} (hA : A.Finite) :
    (highRepSubgroup A : Set G).Finite := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · have hemp : highRepSet (∅ : Set G) = ∅ :=
      subset_empty_iff.mp ((highRepSet_subset_inv_mul_self ∅).trans (by simp))
    have hbot : highRepSubgroup (∅ : Set G) = ⊥ := by
      rw [highRepSubgroup_def, hemp, Subgroup.closure_empty]
    rw [hbot, Subgroup.coe_bot]
    exact finite_singleton 1
  · exact (hA.inv.mul hA).subset (coe_highRepSubgroup_subset_inv_mul_self_of_nonempty hA hne)

/-- Every subset `A` of a group `G` is contained in `A * (highRepSubgroup A : Set G)`. -/
theorem subset_mul_highRepSubgroup (A : Set G) :
    A ⊆ A * (highRepSubgroup A : Set G) := fun a ha ↦
  mul_one a ▸ mul_mem_mul ha (highRepSubgroup A).one_mem

/-- For any finite subset `A` of a group `G`, the product `A * (highRepSubgroup A : Set G)` is
finite. -/
theorem finite_mul_highRepSubgroup {A : Set G} (hA : A.Finite) :
    (A * (highRepSubgroup A : Set G)).Finite :=
  hA.mul (finite_highRepSubgroup hA)

/-- Quotient-set invariance under `Set.highRepSubgroup`: for any finite subset `A` of a group `G`,
`(A * (highRepSubgroup A : Set G))⁻¹ * (A * (highRepSubgroup A : Set G)) = A⁻¹ * A`. -/
theorem inv_mul_self_mul_highRepSubgroup {A : Set G} (hA : A.Finite) :
    (A * (highRepSubgroup A : Set G))⁻¹ * (A * (highRepSubgroup A : Set G)) = A⁻¹ * A := by
  calc
    (A * (highRepSubgroup A : Set G))⁻¹ * (A * (highRepSubgroup A : Set G))
      = ((highRepSubgroup A : Set G) * A⁻¹) * (A * (highRepSubgroup A : Set G)) := by
          rw [mul_inv_rev, inv_coe_set]
    _ = ((highRepSubgroup A : Set G) * (A⁻¹ * A)) * (highRepSubgroup A : Set G) := by
          rw [mul_assoc (highRepSubgroup A : Set G) A⁻¹, ← mul_assoc A⁻¹ A,
            ← mul_assoc (highRepSubgroup A : Set G) (A⁻¹ * A)]
    _ = A⁻¹ * A := by
          rw [highRepSubgroup_mul_inv_mul_self_eq hA, inv_mul_self_mul_highRepSubgroup_eq hA]

end HighRep

/-! ### 3. Stabilized regime `A * F = A`, two-sided bound, and coset divisibility -/

section StabilizedRegime

variable {G : Type*} [Group G]

private lemma op_smul_eq_self_of_mul_coe_subgroup_eq {H : Subgroup G} {S : Set G}
    (hSH : S * (H : Set G) = S) {f : G} (hf : f ∈ H) :
    op f • S = S := by
  refine Subset.antisymm ?_ fun s hs ↦
    ⟨s * f⁻¹, hSH ▸ mul_mem_mul hs (H.inv_mem hf), inv_mul_cancel_right s f⟩
  rintro _ ⟨s, hs, rfl⟩
  exact hSH ▸ mul_mem_mul hs hf

private lemma inv_convolution_self_eq_ncard_of_mem_highRepSubgroup {A : Set G} (hA : A.Finite)
    (hAF : A * (highRepSubgroup A : Set G) = A) {f : G} (hf : f ∈ highRepSubgroup A) :
    A⁻¹.convolution A f = A.ncard :=
  (inv_convolution_self_eq_ncard_iff hA).mpr (op_smul_eq_self_of_mul_coe_subgroup_eq hAF hf)

/-- In the stabilized regime `A * (highRepSubgroup A : Set G) = A` with `A` finite and
`((A⁻¹ * A).ncard : ℝ) < (5 / 3) * A.ncard`, the carrier of `highRepSubgroup A` coincides with
`highRepSet A`. -/
theorem coe_highRepSubgroup_eq_highRepSet {A : Set G} (hA : A.Finite)
    (hQ : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard)
    (hAF : A * (highRepSubgroup A : Set G) = A) :
    (highRepSubgroup A : Set G) = highRepSet A := by
  refine Subset.antisymm (fun f hf ↦ ?_) (highRepSet_subset_highRepSubgroup A)
  rw [mem_highRepSet_iff, inv_convolution_self_eq_ncard_of_mem_highRepSubgroup hA hAF hf,
    ← two_mul]
  exact ⟨coe_highRepSubgroup_subset_inv_mul_self hA hQ hf,
    (ncard_pos_and_inv_mul_self_lt_two_mul hQ).2⟩

/-- In the stabilized regime `A * (highRepSubgroup A : Set G) = A` with `A` finite and
`((A⁻¹ * A).ncard : ℝ) < (5 / 3) * A.ncard`, an element `g : G` satisfies
`A⁻¹.convolution A g = A.ncard` if and only if `g ∈ highRepSubgroup A`. -/
theorem inv_convolution_self_eq_ncard_iff_mem_highRepSubgroup {A : Set G} (hA : A.Finite)
    (hQ : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard)
    (hAF : A * (highRepSubgroup A : Set G) = A) {g : G} :
    A⁻¹.convolution A g = A.ncard ↔ g ∈ highRepSubgroup A := by
  refine ⟨fun hr ↦ ?_, inv_convolution_self_eq_ncard_of_mem_highRepSubgroup hA hAF⟩
  obtain ⟨hA_pos, hlt2⟩ := ncard_pos_and_inv_mul_self_lt_two_mul hQ
  have hgQ : g ∈ A⁻¹ * A := (inv_convolution_self_pos_iff hA).mp (hr ▸ hA_pos)
  exact highRepSet_subset_highRepSubgroup A (mem_highRepSet_iff.mpr ⟨hgQ, by rwa [hr, ← two_mul]⟩)

/-- Two-sided representation bound in natural numbers: if `A` is finite,
`A * (highRepSubgroup A : Set G) = A`, and `g ∈ A⁻¹ * A` satisfies `A⁻¹.convolution A g < A.ncard`,
then `2 * A.ncard ≤ (A⁻¹ * A).ncard + A⁻¹.convolution A g` and
`A⁻¹.convolution A g + A.ncard ≤ (A⁻¹ * A).ncard`. -/
theorem convolution_nat_bounds_of_lt_ncard {A : Set G} (hA : A.Finite)
    (hAF : A * (highRepSubgroup A : Set G) = A) {g : G} (hg : g ∈ A⁻¹ * A)
    (hlt : A⁻¹.convolution A g < A.ncard) :
    2 * A.ncard ≤ (A⁻¹ * A).ncard + A⁻¹.convolution A g ∧
      A⁻¹.convolution A g + A.ncard ≤ (A⁻¹ * A).ncard := by
  refine ⟨two_mul_ncard_le_ncard_inv_mul_self_add_convolution hA hg, ?_⟩
  by_contra hgt
  push Not at hgt
  have hgF : g ∈ highRepSubgroup A :=
    highRepSet_subset_highRepSubgroup A (mem_highRepSet_iff.mpr ⟨hg, hgt⟩)
  exact hlt.ne (inv_convolution_self_eq_ncard_of_mem_highRepSubgroup hA hAF hgF)

/-- Two-sided representation bound in integers: if `A` is finite,
`A * (highRepSubgroup A : Set G) = A`, and `g ∈ A⁻¹ * A` satisfies `A⁻¹.convolution A g < A.ncard`,
then `2 * (A.ncard : ℤ) - (A⁻¹ * A).ncard ≤ A⁻¹.convolution A g` and
`(A⁻¹.convolution A g : ℤ) ≤ (A⁻¹ * A).ncard - A.ncard`. -/
theorem convolution_bounds_of_lt_ncard {A : Set G} (hA : A.Finite)
    (hAF : A * (highRepSubgroup A : Set G) = A) {g : G} (hg : g ∈ A⁻¹ * A)
    (hlt : A⁻¹.convolution A g < A.ncard) :
    2 * (A.ncard : ℤ) - (A⁻¹ * A).ncard ≤ A⁻¹.convolution A g ∧
      (A⁻¹.convolution A g : ℤ) ≤ (A⁻¹ * A).ncard - A.ncard := by
  obtain ⟨h1, h2⟩ := convolution_nat_bounds_of_lt_ncard hA hAF hg hlt
  omega

private lemma ncard_dvd_of_mul_coe_subgroup_eq {H : Subgroup G}
    {S : Set G} (hS : S.Finite) (hSH : S * (H : Set G) = S) :
    (H : Set G).ncard ∣ S.ncard := by
  classical
  let S₀ : Finset G := hS.toFinset
  let T : Finset (Set G) := S₀.image fun x ↦ x • (H : Set G)
  have hsum := Finset.card_eq_sum_card_fiberwise (fun x hx ↦ Finset.mem_image_of_mem _ hx :
    ∀ x ∈ S₀, (x • (H : Set G)) ∈ T)
  have hS₀_card : #S₀ = S.ncard := by rw [← ncard_coe_finset, Finite.coe_toFinset]
  have hconst : ∀ C ∈ T, #(S₀.filter fun x ↦ x • (H : Set G) = C) = (H : Set G).ncard := by
    intro C hC
    obtain ⟨a, haS₀, rfl⟩ := Finset.mem_image.mp hC
    have haS : a ∈ S := hS.mem_toFinset.mp haS₀
    have hcoe : ((S₀.filter fun x ↦ x • (H : Set G) = a • (H : Set G) : Finset G) : Set G) =
        a • (H : Set G) := by
      ext x
      simp only [S₀, Finset.coe_filter, Finite.mem_toFinset, mem_ofPred_eq]
      refine ⟨fun ⟨_, hEq⟩ ↦ hEq ▸ mem_own_leftCoset H.toSubmonoid x, fun hx ↦ ?_⟩
      obtain ⟨h, hh, rfl⟩ := mem_smul_set.mp hx
      exact ⟨hSH ▸ mul_mem_mul haS hh,
        ((leftCoset_eq_iff H).mpr ((mem_leftCoset_iff a).mp (smul_mem_smul_set hh))).symm⟩
    rw [← ncard_coe_finset, hcoe, ncard_smul_set_eq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hS₀_card] at hsum
  exact ⟨#T, hsum.trans (mul_comm _ _)⟩

/-- If `A` is finite and `A * (highRepSubgroup A : Set G) = A`, then
`(highRepSubgroup A : Set G).ncard` divides `A.ncard`. -/
theorem ncard_highRepSubgroup_dvd_ncard {A : Set G} (hA : A.Finite)
    (hAF : A * (highRepSubgroup A : Set G) = A) :
    (highRepSubgroup A : Set G).ncard ∣ A.ncard :=
  ncard_dvd_of_mul_coe_subgroup_eq hA hAF

/-- For any finite subset `A` of a group `G`, `(highRepSubgroup A : Set G).ncard` divides
`(A⁻¹ * A).ncard`. -/
theorem ncard_highRepSubgroup_dvd_ncard_inv_mul_self {A : Set G} (hA : A.Finite) :
    (highRepSubgroup A : Set G).ncard ∣ (A⁻¹ * A).ncard :=
  ncard_dvd_of_mul_coe_subgroup_eq (hA.inv.mul hA) (inv_mul_self_mul_highRepSubgroup_eq hA)

private lemma smul_highRepSubgroup_subset_of_mem {A : Set G}
    (hAF : A * (highRepSubgroup A : Set G) = A) {a : G} (ha : a ∈ A) :
    a • (highRepSubgroup A : Set G) ⊆ A := by
  rintro _ ⟨f, hf, rfl⟩
  exact hAF ▸ mul_mem_mul ha hf

private lemma ncard_pos_highRepSubgroup {A : Set G} (hA : A.Finite) :
    0 < (highRepSubgroup A : Set G).ncard :=
  (ncard_pos (finite_highRepSubgroup hA)).mpr ⟨1, (highRepSubgroup A).one_mem⟩

/-- Single-coset case (`k = 1`) in the stabilized regime: if `A` is finite,
`A * (highRepSubgroup A : Set G) = A`, and `A.ncard = (highRepSubgroup A : Set G).ncard`, then
`A = a • (highRepSubgroup A : Set G)` for some `a ∈ A` and
`(3 / 5) * (highRepSubgroup A : Set G).ncard < A.ncard`. -/
theorem eq_leftCoset_of_ncard_eq_ncard_highRepSubgroup {A : Set G} (hA : A.Finite)
    (hAF : A * (highRepSubgroup A : Set G) = A)
    (hk1 : A.ncard = (highRepSubgroup A : Set G).ncard) :
    ∃ a ∈ A, A = a • (highRepSubgroup A : Set G) ∧
      (3 / 5 : ℝ) * (highRepSubgroup A : Set G).ncard < A.ncard := by
  have hF_pos : 0 < (highRepSubgroup A : Set G).ncard := ncard_pos_highRepSubgroup hA
  obtain ⟨a, ha⟩ := (ncard_pos hA).mp (hk1.symm ▸ hF_pos)
  have hsub := smul_highRepSubgroup_subset_of_mem hAF ha
  have hcard : A.ncard ≤ (a • (highRepSubgroup A : Set G)).ncard := by
    rw [ncard_smul_set_eq, hk1]
  have hEq : A = a • (highRepSubgroup A : Set G) :=
    (eq_of_subset_of_ncard_le hsub hcard hA).symm
  have hF_pos_real : (0 : ℝ) < ((highRepSubgroup A : Set G).ncard : ℝ) := Nat.cast_pos.mpr hF_pos
  exact ⟨a, ha, hEq, by rw [hk1]; linarith⟩

/-- Two-coset case (`k = 2`) in the stabilized regime: if `A` is finite,
`((A⁻¹ * A).ncard : ℝ) < (5 / 3) * A.ncard`, `A * (highRepSubgroup A : Set G) = A`, and
`A.ncard = 2 * (highRepSubgroup A : Set G).ncard`, then `A` is the union of two left cosets of
`highRepSubgroup A` with `(9 / 5) * (highRepSubgroup A : Set G).ncard < A.ncard` and
`(A⁻¹ * A).ncard ≤ 3 * (highRepSubgroup A : Set G).ncard`. -/
theorem eq_union_two_leftCosets_of_ncard_eq_two_mul_highRepSubgroup {A : Set G} (hA : A.Finite)
    (hQ : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard)
    (hAF : A * (highRepSubgroup A : Set G) = A)
    (hk2 : A.ncard = 2 * (highRepSubgroup A : Set G).ncard) :
    ∃ a ∈ A, ∃ b ∈ A,
      A = a • (highRepSubgroup A : Set G) ∪ b • (highRepSubgroup A : Set G) ∧
      (9 / 5 : ℝ) * (highRepSubgroup A : Set G).ncard < A.ncard ∧
      (A⁻¹ * A).ncard ≤ 3 * (highRepSubgroup A : Set G).ncard := by
  have hF_fin : (highRepSubgroup A : Set G).Finite := finite_highRepSubgroup hA
  have hF_pos : 0 < (highRepSubgroup A : Set G).ncard := ncard_pos_highRepSubgroup hA
  obtain ⟨a, ha⟩ := (ncard_pos hA).mp (by omega : 0 < A.ncard)
  have ha_sub : a • (highRepSubgroup A : Set G) ⊆ A := smul_highRepSubgroup_subset_of_mem hAF ha
  have hsdiff_card := ncard_sdiff_add_ncard_of_subset ha_sub hA
  rw [ncard_smul_set_eq] at hsdiff_card
  obtain ⟨b, hbA, hb_not⟩ :=
    (ncard_pos hA.sdiff).mp (by omega : 0 < (A \ (a • (highRepSubgroup A : Set G))).ncard)
  have hb_sub : b • (highRepSubgroup A : Set G) ⊆ A := smul_highRepSubgroup_subset_of_mem hAF hbA
  have hdisj : Disjoint (a • (highRepSubgroup A : Set G)) (b • (highRepSubgroup A : Set G)) := by
    rw [disjoint_left]
    intro x hxa hxb
    have hax : a⁻¹ * x ∈ highRepSubgroup A := (mem_leftCoset_iff a).mp hxa
    have hbx : b⁻¹ * x ∈ highRepSubgroup A := (mem_leftCoset_iff b).mp hxb
    have hab : a⁻¹ * b ∈ highRepSubgroup A := by
      have hrew : a⁻¹ * b = (a⁻¹ * x) * (b⁻¹ * x)⁻¹ := by group
      exact hrew ▸ (highRepSubgroup A).mul_mem hax ((highRepSubgroup A).inv_mem hbx)
    exact hb_not ((mem_leftCoset_iff a).mpr hab)
  have hunion_card :
      (a • (highRepSubgroup A : Set G) ∪ b • (highRepSubgroup A : Set G)).ncard =
        2 * (highRepSubgroup A : Set G).ncard := by
    rw [ncard_union_eq hdisj (finite_smul_set_of_finite hF_fin a)
      (finite_smul_set_of_finite hF_fin b), ncard_smul_set_eq, ncard_smul_set_eq, two_mul]
  have hEq : A = a • (highRepSubgroup A : Set G) ∪ b • (highRepSubgroup A : Set G) :=
    (eq_of_subset_of_ncard_le (union_subset ha_sub hb_sub) (hk2.trans hunion_card.symm).le hA).symm
  have hF_pos_real : (0 : ℝ) < ((highRepSubgroup A : Set G).ncard : ℝ) := Nat.cast_pos.mpr hF_pos
  have hgt95 : (9 / 5 : ℝ) * (highRepSubgroup A : Set G).ncard < A.ncard := by
    rw [hk2]; push_cast; linarith
  obtain ⟨q, hq⟩ := ncard_highRepSubgroup_dvd_ncard_inv_mul_self hA
  have hq_lt : 3 * q < 10 := by
    have hreal : (((3 * q) * (highRepSubgroup A : Set G).ncard : ℕ) : ℝ) <
        ((10 * (highRepSubgroup A : Set G).ncard : ℕ) : ℝ) := by
      have hQ' : (((highRepSubgroup A : Set G).ncard * q : ℕ) : ℝ) <
          (5 / 3 : ℝ) * ((2 * (highRepSubgroup A : Set G).ncard : ℕ) : ℝ) := by
        simpa [hq, hk2] using hQ
      push_cast at hQ' ⊢
      linarith
    exact Nat.lt_of_mul_lt_mul_right (Nat.cast_lt.mp hreal)
  have hQ_le : (A⁻¹ * A).ncard ≤ 3 * (highRepSubgroup A : Set G).ncard := by
    calc
      (A⁻¹ * A).ncard = q * (highRepSubgroup A : Set G).ncard := hq.trans (mul_comm _ _)
      _ ≤ 3 * (highRepSubgroup A : Set G).ncard := Nat.mul_le_mul_right _ (by omega)
  exact ⟨a, ha, b, hbA, hEq, hgt95, hQ_le⟩

/-- Ceiling bound on `(A⁻¹ * A).ncard` in the stabilized regime: if `A` is finite,
`((A⁻¹ * A).ncard : ℝ) < (5 / 3) * A.ncard`, and `A * (highRepSubgroup A : Set G) = A`, then
`((A⁻¹ * A).ncard : ℤ) ≤ (⌈(5 / 3) * (A.ncard / F.ncard)⌉ - 1) * F.ncard` where
`F = highRepSubgroup A`. -/
theorem ncard_inv_mul_self_le_ceil_five_thirds_sub_one_mul {A : Set G} (hA : A.Finite)
    (hQ : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard)
    (hAF : A * (highRepSubgroup A : Set G) = A) :
    ((A⁻¹ * A).ncard : ℤ) ≤
      (⌈(5 / 3 : ℝ) * ((A.ncard / (highRepSubgroup A : Set G).ncard : ℕ) : ℝ)⌉ - 1) *
        (highRepSubgroup A : Set G).ncard := by
  let f : ℕ := (highRepSubgroup A : Set G).ncard
  let k : ℕ := A.ncard / f
  have hf_pos : 0 < f := ncard_pos_highRepSubgroup hA
  have hk_mul : k * f = A.ncard := Nat.div_mul_cancel (ncard_highRepSubgroup_dvd_ncard hA hAF)
  obtain ⟨q, hq⟩ := ncard_highRepSubgroup_dvd_ncard_inv_mul_self hA
  have hq_real : ((q : ℤ) : ℝ) < (5 / 3 : ℝ) * (k : ℝ) := by
    have hf_pos_real : (0 : ℝ) < (f : ℝ) := Nat.cast_pos.mpr hf_pos
    have hQ' : (((f * q : ℕ) : ℝ)) < (5 / 3 : ℝ) * ((k * f : ℕ) : ℝ) := by
      simpa only [f, hq, hk_mul] using hQ
    push_cast at hQ' ⊢
    nlinarith
  have hq_lt_ceil : (q : ℤ) < ⌈(5 / 3 : ℝ) * (k : ℝ)⌉ := Int.lt_ceil.mpr hq_real
  have hmul := mul_le_mul_of_nonneg_right (by omega : (q : ℤ) ≤ ⌈(5 / 3 : ℝ) * (k : ℝ)⌉ - 1)
    (Nat.cast_nonneg f : (0 : ℤ) ≤ (f : ℤ))
  have hcast_eq : ((A⁻¹ * A).ncard : ℤ) = (q : ℤ) * (f : ℤ) := by
    change ((A⁻¹ * A).ncard : ℤ) = (q : ℤ) * ((highRepSubgroup A : Set G).ncard : ℤ)
    rw [hq]; push_cast; ring
  rwa [hcast_eq]

end StabilizedRegime

/-! ### 4. Half-threshold set `Q₁` and lower bound `|Q₁| ≥ |A| + |F|` for `k ≥ 3` -/

section HalfRep

variable {G : Type*} [Group G]

/-- The half-threshold subset `Q₁` of `A⁻¹ * A`, consisting of elements `g ∈ A⁻¹ * A` whose
representation count satisfies `A.ncard < 2 * A⁻¹.convolution A g`. -/
def halfRepSet (A : Set G) : Set G :=
  {g ∈ A⁻¹ * A | A.ncard < 2 * A⁻¹.convolution A g}

/-- Definitional description of `Set.halfRepSet`. -/
theorem halfRepSet_def (A : Set G) :
    halfRepSet A = {g ∈ A⁻¹ * A | A.ncard < 2 * A⁻¹.convolution A g} := by
  rfl

@[simp, grind =]
theorem mem_halfRepSet_iff {A : Set G} {g : G} :
    g ∈ halfRepSet A ↔ g ∈ A⁻¹ * A ∧ A.ncard < 2 * A⁻¹.convolution A g := by
  rfl

/-- Real-ratio characterization of membership in `Set.halfRepSet`: `g ∈ halfRepSet A` holds if and
only if `g ∈ A⁻¹ * A` and `(1 / 2) * A.ncard < A⁻¹.convolution A g`. -/
theorem mem_halfRepSet_iff_half_lt {A : Set G} {g : G} :
    g ∈ halfRepSet A ↔ g ∈ A⁻¹ * A ∧ (1 / 2 : ℝ) * A.ncard < A⁻¹.convolution A g := by
  rw [mem_halfRepSet_iff]
  refine and_congr_right' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hR : (A.ncard : ℝ) < ((2 * A⁻¹.convolution A g : ℕ) : ℝ) := Nat.cast_lt.mpr h
    push_cast at hR; linarith
  · have hR : ((A.ncard : ℕ) : ℝ) < ((2 * A⁻¹.convolution A g : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.cast_lt.mp hR

/-- Every element of `halfRepSet A` belongs to `A⁻¹ * A`. -/
theorem halfRepSet_subset_inv_mul_self (A : Set G) : halfRepSet A ⊆ A⁻¹ * A :=
  sep_subset _ _

/-- If `A` is finite, then `halfRepSet A` is finite. -/
theorem finite_halfRepSet {A : Set G} (hA : A.Finite) : (halfRepSet A).Finite :=
  (hA.inv.mul hA).subset (halfRepSet_subset_inv_mul_self A)

/-- For any finite nonempty subset `A` of a group `G`, `1 ∈ halfRepSet A`. -/
theorem one_mem_halfRepSet {A : Set G} (hA : A.Finite) (hne : A.Nonempty) :
    (1 : G) ∈ halfRepSet A := by
  have hA_pos : 0 < A.ncard := (ncard_pos hA).mpr hne
  rw [mem_halfRepSet_iff, inv_convolution_self_one]
  exact ⟨one_mem_inv_mul_self_of_nonempty hne, by omega⟩

/-- Membership in `halfRepSet A` is invariant under group inversion. -/
theorem inv_mem_halfRepSet_iff {A : Set G} {g : G} :
    g⁻¹ ∈ halfRepSet A ↔ g ∈ halfRepSet A := by
  rw [mem_halfRepSet_iff, mem_halfRepSet_iff, ← mem_inv, inv_inv_mul_self, inv_convolution_self_inv]

/-- The half-threshold subset `halfRepSet A` is symmetric under pointwise inversion. -/
@[simp]
theorem inv_halfRepSet (A : Set G) : (halfRepSet A)⁻¹ = halfRepSet A := by
  ext g
  rw [mem_inv, inv_mem_halfRepSet_iff]

/-- For any finite subset `A` of a group `G`, the self-quotient of `halfRepSet A` is contained in
`A⁻¹ * A`. -/
theorem inv_mul_self_halfRepSet_subset {A : Set G} (hA : A.Finite) :
    (halfRepSet A)⁻¹ * halfRepSet A ⊆ A⁻¹ * A := by
  rintro _ ⟨u, hu, g₂, hg₂, rfl⟩
  have hg₁_lt := (mem_halfRepSet_iff.mp (mem_inv.mp hu)).2
  have hg₂_lt := (mem_halfRepSet_iff.mp hg₂).2
  have hbox : A.ncard < A⁻¹.convolution A u⁻¹ + A⁻¹.convolution A g₂ := by omega
  simpa using inv_mul_mem_inv_mul_self_of_ncard_lt_add_convolution hA hbox

/-- In the stabilized regime `A * (highRepSubgroup A : Set G) = A` with `A` finite and
`((A⁻¹ * A).ncard : ℝ) < (5 / 3) * A.ncard`, the carrier of `highRepSubgroup A` is contained in
`halfRepSet A`. -/
theorem coe_highRepSubgroup_subset_halfRepSet {A : Set G} (hA : A.Finite)
    (hQ : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard)
    (hAF : A * (highRepSubgroup A : Set G) = A) :
    (highRepSubgroup A : Set G) ⊆ halfRepSet A := fun f hf ↦ by
  have hA_pos : 0 < A.ncard := (ncard_pos_and_inv_mul_self_lt_two_mul hQ).1
  have hfQ : f ∈ A⁻¹ * A := coe_highRepSubgroup_subset_inv_mul_self hA hQ hf
  have hconv : A⁻¹.convolution A f = A.ncard :=
    inv_convolution_self_eq_ncard_of_mem_highRepSubgroup hA hAF hf
  exact mem_halfRepSet_iff.mpr ⟨hfQ, by omega⟩

/-- Right-coset invariance of self-quotient representation counts: if
`A * (highRepSubgroup A : Set G) = A`, then `A⁻¹.convolution A (g * f) = A⁻¹.convolution A g` for
every `g : G` and `f ∈ highRepSubgroup A`. -/
theorem inv_convolution_self_mul_of_mem_highRepSubgroup {A : Set G}
    (hAF : A * (highRepSubgroup A : Set G) = A) (g : G) {f : G} (hf : f ∈ highRepSubgroup A) :
    A⁻¹.convolution A (g * f) = A⁻¹.convolution A g := by
  have hfix : op f⁻¹ • A = A :=
    op_smul_eq_self_of_mul_coe_subgroup_eq hAF ((highRepSubgroup A).inv_mem hf)
  have hcov := convolution_op_smul_eq_convolution_mul_inv A⁻¹ A f⁻¹ g
  simpa only [hfix, inv_inv] using hcov.symm

/-- Right-coset stability of `halfRepSet A`: if `A * (highRepSubgroup A : Set G) = A`, then
`halfRepSet A * (highRepSubgroup A : Set G) = halfRepSet A`. -/
theorem halfRepSet_mul_highRepSubgroup_eq {A : Set G}
    (hAF : A * (highRepSubgroup A : Set G) = A) :
    halfRepSet A * (highRepSubgroup A : Set G) = halfRepSet A := by
  refine Subset.antisymm ?_ fun g hg ↦ mul_one g ▸ mul_mem_mul hg (highRepSubgroup A).one_mem
  rintro _ ⟨g, hg, f, hf, rfl⟩
  obtain ⟨⟨u, hu, b, hb, rfl⟩, hgt⟩ := mem_halfRepSet_iff.mp hg
  have hgfQ : u * b * f ∈ A⁻¹ * A := mul_assoc u b f ▸ mul_mem_mul hu (hAF ▸ mul_mem_mul hb hf)
  rw [mem_halfRepSet_iff, inv_convolution_self_mul_of_mem_highRepSubgroup hAF _ hf]
  exact ⟨hgfQ, hgt⟩

/-- If `A` is finite and `A * (highRepSubgroup A : Set G) = A`, then
`(highRepSubgroup A : Set G).ncard` divides `(halfRepSet A).ncard`. -/
theorem ncard_highRepSubgroup_dvd_ncard_halfRepSet {A : Set G} (hA : A.Finite)
    (hAF : A * (highRepSubgroup A : Set G) = A) :
    (highRepSubgroup A : Set G).ncard ∣ (halfRepSet A).ncard :=
  ncard_dvd_of_mul_coe_subgroup_eq (finite_halfRepSet hA) (halfRepSet_mul_highRepSubgroup_eq hAF)

private lemma sum_inv_convolution_self_toFinset {A : Set G} (hA : A.Finite)
    (hQ_fin : (A⁻¹ * A).Finite) :
    ∑ g ∈ hQ_fin.toFinset, A⁻¹.convolution A g = A.ncard ^ 2 := by
  classical
  let A₀ : Finset G := hA.toFinset
  have hQ_eq : hQ_fin.toFinset = A₀⁻¹ * A₀ := by
    ext x
    simp only [A₀, ← Finset.mem_coe, Finset.coe_mul, Finset.coe_inv, Finite.coe_toFinset]
  have hsum := Finset.card_eq_sum_card_fiberwise (fun ab hab ↦
    Finset.mul_mem_mul (Finset.mem_product.mp hab).1 (Finset.mem_product.mp hab).2 :
      ∀ ab ∈ A₀⁻¹ ×ˢ A₀, ab.1 * ab.2 ∈ A₀⁻¹ * A₀)
  have hA₀_card : #A₀ = A.ncard := by rw [← ncard_coe_finset, Finite.coe_toFinset]
  have hconv_eq : ∀ g ∈ A₀⁻¹ * A₀,
      #((A₀⁻¹ ×ˢ A₀).filter fun ab ↦ ab.1 * ab.2 = g) = A⁻¹.convolution A g := by
    intro g _
    rw [← ncard_coe_finset, convolution_apply]
    congr 1
    ext ⟨u, b⟩
    simp only [A₀, Finset.coe_filter, Finset.mem_product, Finset.mem_inv', Finite.mem_toFinset,
      mem_ofPred_eq, mem_prod, mem_inv]
  rw [hQ_eq, ← Finset.sum_congr rfl hconv_eq, ← hsum, Finset.card_product, Finset.card_inv,
    hA₀_card, sq]

private lemma three_mul_ncard_le_two_mul_ncard_inv_mul_self {A : Set G} (hA : A.Finite)
    (hQ : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard)
    (hAF : A * (highRepSubgroup A : Set G) = A)
    (hk : 3 * (highRepSubgroup A : Set G).ncard ≤ A.ncard) :
    3 * A.ncard ≤ 2 * (A⁻¹ * A).ncard := by
  have hQ_fin : (A⁻¹ * A).Finite := hA.inv.mul hA
  have hF_pos : 0 < (highRepSubgroup A : Set G).ncard := ncard_pos_highRepSubgroup hA
  have hA_le_Q : A.ncard ≤ (A⁻¹ * A).ncard := ncard_le_ncard_inv_mul_self hA
  have hF_sub_Q : (highRepSubgroup A : Set G) ⊆ A⁻¹ * A :=
    coe_highRepSubgroup_subset_inv_mul_self hA hQ
  have hsdiff_FQ := ncard_sdiff_add_ncard_of_subset hF_sub_Q hQ_fin
  obtain ⟨g₀, hg₀Q, hg₀F⟩ := (ncard_pos hQ_fin.sdiff).mp
    (by omega : 0 < ((A⁻¹ * A) \ (highRepSubgroup A : Set G)).ncard)
  have hg₀_ne : A⁻¹.convolution A g₀ ≠ A.ncard := fun hr ↦
    hg₀F ((inv_convolution_self_eq_ncard_iff_mem_highRepSubgroup hA hQ hAF).mp hr)
  have hg₀_lt : A⁻¹.convolution A g₀ < A.ncard :=
    lt_of_le_of_ne (inv_convolution_self_le_ncard hA) hg₀_ne
  obtain ⟨hb1, hb2⟩ := convolution_nat_bounds_of_lt_ncard hA hAF hg₀Q hg₀_lt
  omega

/-- Lower bound on `(halfRepSet A).ncard` in the stabilized `k ≥ 3` regime: if `A` is finite,
`((A⁻¹ * A).ncard : ℝ) < (5 / 3) * A.ncard`, `A * (highRepSubgroup A : Set G) = A`, and
`3 * (highRepSubgroup A : Set G).ncard ≤ A.ncard`, then
`A.ncard + (highRepSubgroup A : Set G).ncard ≤ (halfRepSet A).ncard`. -/
theorem ncard_add_ncard_highRepSubgroup_le_ncard_halfRepSet {A : Set G} (hA : A.Finite)
    (hQ : ((A⁻¹ * A).ncard : ℝ) < (5 / 3 : ℝ) * A.ncard)
    (hAF : A * (highRepSubgroup A : Set G) = A)
    (hk : 3 * (highRepSubgroup A : Set G).ncard ≤ A.ncard) :
    A.ncard + (highRepSubgroup A : Set G).ncard ≤ (halfRepSet A).ncard := by
  classical
  let f : ℕ := (highRepSubgroup A : Set G).ncard
  have hF_fin : (highRepSubgroup A : Set G).Finite := finite_highRepSubgroup hA
  have hQ_fin : (A⁻¹ * A).Finite := hA.inv.mul hA
  have hQ₁_fin : (halfRepSet A).Finite := finite_halfRepSet hA
  have hf_pos : 0 < f := ncard_pos_highRepSubgroup hA
  obtain ⟨k, hk_eq⟩ := ncard_highRepSubgroup_dvd_ncard hA hAF
  obtain ⟨q, hq_eq⟩ := ncard_highRepSubgroup_dvd_ncard_inv_mul_self hA
  obtain ⟨n, hn_eq⟩ := ncard_highRepSubgroup_dvd_ncard_halfRepSet hA hAF
  change A.ncard = f * k at hk_eq
  change (A⁻¹ * A).ncard = f * q at hq_eq
  change (halfRepSet A).ncard = f * n at hn_eq
  have hk_ge_three : 3 ≤ k :=
    Nat.le_of_mul_le_mul_left (by rw [mul_comm f 3, ← hk_eq]; exact hk) hf_pos
  have hk_le_q : k ≤ q :=
    Nat.le_of_mul_le_mul_left (by simpa only [hk_eq, hq_eq] using ncard_le_ncard_inv_mul_self hA)
      hf_pos
  have h3k_le_2q : 3 * k ≤ 2 * q := by
    have h32 := three_mul_ncard_le_two_mul_ncard_inv_mul_self hA hQ hAF hk
    have h32' : f * (3 * k) ≤ f * (2 * q) := by rw [hk_eq, hq_eq] at h32; linarith
    exact Nat.le_of_mul_le_mul_left h32' hf_pos
  have h3q_lt_5k : 3 * q < 5 * k := by
    have hreal : (((3 * q) * f : ℕ) : ℝ) < (((5 * k) * f : ℕ) : ℝ) := by
      have hQ' : (((f * q : ℕ) : ℝ)) < (5 / 3 : ℝ) * ((f * k : ℕ) : ℝ) := by
        simpa only [hq_eq, hk_eq] using hQ
      push_cast at hQ' ⊢; linarith
    exact Nat.lt_of_mul_lt_mul_right (Nat.cast_lt.mp hreal)
  have hF_sub_Q₁ := coe_highRepSubgroup_subset_halfRepSet hA hQ hAF
  have hQ₁_sub_Q := halfRepSet_subset_inv_mul_self A
  have hn_ge_one : 1 ≤ n := by
    have hle : f ≤ (halfRepSet A).ncard := ncard_le_ncard hF_sub_Q₁ hQ₁_fin
    exact Nat.le_of_mul_le_mul_left (by simpa [hn_eq] using hle) hf_pos
  have hn_le_q : n ≤ q :=
    Nat.le_of_mul_le_mul_left (by simpa only [hn_eq, hq_eq] using ncard_le_ncard hQ₁_sub_Q hQ_fin)
      hf_pos
  -- Partition `Q = (Q \ Q₁) ⊔ (Q₁ \ F) ⊔ F` and bound `∑_{g ∈ Q} 2 * A⁻¹.convolution A g`.
  let Q_fs : Finset G := hQ_fin.toFinset
  let Q₁_fs : Finset G := hQ₁_fin.toFinset
  let F_fs : Finset G := hF_fin.toFinset
  have hF_sub_fs : F_fs ⊆ Q₁_fs := fun x hx ↦
    hQ₁_fin.mem_toFinset.mpr (hF_sub_Q₁ (hF_fin.mem_toFinset.mp hx))
  have hQ₁_sub_fs : Q₁_fs ⊆ Q_fs := fun x hx ↦
    hQ_fin.mem_toFinset.mpr (hQ₁_sub_Q (hQ₁_fin.mem_toFinset.mp hx))
  have hQ_card_fs : #Q_fs = f * q := by rw [← ncard_coe_finset, Finite.coe_toFinset, hq_eq]
  have hQ₁_card_fs : #Q₁_fs = f * n := by rw [← ncard_coe_finset, Finite.coe_toFinset, hn_eq]
  have hF_card_fs : #F_fs = f := by rw [← ncard_coe_finset, Finite.coe_toFinset]
  have hsum_Q₀ : ∑ g ∈ Q_fs \ Q₁_fs, 2 * A⁻¹.convolution A g ≤ k * (q - n) * f ^ 2 := by
    have hle_term : ∀ g ∈ Q_fs \ Q₁_fs, 2 * A⁻¹.convolution A g ≤ f * k := by
      intro g hg
      rw [Finset.mem_sdiff, Finite.mem_toFinset, Finite.mem_toFinset] at hg
      have hnot : ¬ (A.ncard < 2 * A⁻¹.convolution A g) := fun hlt ↦
        hg.2 (mem_halfRepSet_iff.mpr ⟨hg.1, hlt⟩)
      omega
    calc
      ∑ g ∈ Q_fs \ Q₁_fs, 2 * A⁻¹.convolution A g
        ≤ #(Q_fs \ Q₁_fs) * (f * k) :=
          (Finset.sum_le_sum hle_term).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
      _ = (f * (q - n)) * (f * k) := by
          rw [Finset.card_sdiff_of_subset hQ₁_sub_fs, hQ_card_fs, hQ₁_card_fs,
            Nat.mul_sub_left_distrib]
      _ = k * (q - n) * f ^ 2 := by ring
  have hsum_F : ∑ g ∈ F_fs, 2 * A⁻¹.convolution A g = 2 * k * f ^ 2 := by
    have heq_term : ∀ g ∈ F_fs, 2 * A⁻¹.convolution A g = 2 * (f * k) := fun g hg ↦ by
      rw [inv_convolution_self_eq_ncard_of_mem_highRepSubgroup hA hAF (hF_fin.mem_toFinset.mp hg),
        hk_eq]
    rw [Finset.sum_congr rfl heq_term, Finset.sum_const, smul_eq_mul, hF_card_fs]; ring
  have hsum_Q₁_sdiff :
      ∑ g ∈ Q₁_fs \ F_fs, 2 * A⁻¹.convolution A g ≤ 2 * (n - 1) * (q - k) * f ^ 2 := by
    have hle_term : ∀ g ∈ Q₁_fs \ F_fs, 2 * A⁻¹.convolution A g ≤ 2 * (f * (q - k)) := by
      intro g hg
      rw [Finset.mem_sdiff, Finite.mem_toFinset, Finite.mem_toFinset] at hg
      have hg_ne : A⁻¹.convolution A g ≠ A.ncard := fun hr ↦
        hg.2 ((inv_convolution_self_eq_ncard_iff_mem_highRepSubgroup hA hQ hAF).mp hr)
      have hb2 := (convolution_nat_bounds_of_lt_ncard hA hAF (hQ₁_sub_Q hg.1)
        (lt_of_le_of_ne (inv_convolution_self_le_ncard hA) hg_ne)).2
      have hsub := Nat.mul_sub_left_distrib f q k
      omega
    calc
      ∑ g ∈ Q₁_fs \ F_fs, 2 * A⁻¹.convolution A g
        ≤ #(Q₁_fs \ F_fs) * (2 * (f * (q - k))) :=
          (Finset.sum_le_sum hle_term).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
      _ = (f * (n - 1)) * (2 * (f * (q - k))) := by
          rw [Finset.card_sdiff_of_subset hF_sub_fs, hQ₁_card_fs, hF_card_fs]
          nth_rw 2 [← mul_one f]
          rw [← Nat.mul_sub_left_distrib]
      _ = 2 * (n - 1) * (q - k) * f ^ 2 := by ring
  have hsum_total :
      2 * k ^ 2 * f ^ 2 ≤ (k * (q - n) + 2 * k + 2 * (n - 1) * (q - k)) * f ^ 2 := by
    have htotal : ∑ g ∈ Q_fs, 2 * A⁻¹.convolution A g = 2 * k ^ 2 * f ^ 2 := by
      rw [← Finset.mul_sum, sum_inv_convolution_self_toFinset hA hQ_fin, hk_eq]; ring
    rw [← htotal, ← Finset.sum_sdiff hQ₁_sub_fs, ← Finset.sum_sdiff hF_sub_fs, hsum_F]
    exact (Nat.add_le_add hsum_Q₀ (Nat.add_le_add_right hsum_Q₁_sdiff _)).trans_eq (by ring)
  have hnat_ineq : 2 * k ^ 2 ≤ k * (q - n) + 2 * k + 2 * (n - 1) * (q - k) :=
    Nat.le_of_mul_le_mul_right hsum_total (Nat.pow_pos hf_pos)
  have hk_lt_n : k + 1 ≤ n := by
    by_contra hnk
    have hn_le_k : (n : ℤ) ≤ (k : ℤ) := by omega
    have hZ_ineq :
        2 * (k : ℤ) ^ 2 ≤
          (k : ℤ) * ((q : ℤ) - n) + 2 * (k : ℤ) + 2 * ((n : ℤ) - 1) * ((q : ℤ) - k) := by
      have hcast := Int.ofNat_le.mpr hnat_ineq
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hn_le_q, Nat.cast_sub hn_ge_one,
        Nat.cast_sub hk_le_q] at hcast
      simpa using hcast
    have hmul_nk :
        (2 * (q : ℤ) - 3 * (k : ℤ)) * (n : ℤ) ≤ (2 * (q : ℤ) - 3 * (k : ℤ)) * (k : ℤ) :=
      mul_le_mul_of_nonneg_left hn_le_k (by omega)
    have hmul_3q :
        (3 * (k : ℤ) - 2) * (3 * (q : ℤ)) ≤ (3 * (k : ℤ) - 2) * (5 * (k : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith
  calc
    A.ncard + (highRepSubgroup A : Set G).ncard = f * (k + 1) := by
      change A.ncard + f = f * (k + 1); rw [hk_eq]; ring
    _ ≤ f * n := Nat.mul_le_mul_left f hk_lt_n
    _ = (halfRepSet A).ncard := hn_eq.symm

end HalfRep

end Set

end Papers.arxiv_2404_06887
