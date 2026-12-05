module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "On semisubtractive ideals
   of semirings", arXiv:2409.16192 (v1), https://arxiv.org/abs/2409.16192. Original paper
   copyright (c) 2024 Amartya Goswami, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.IsField
public import Papers.arxiv_2409_16192.GolanClosure
import Mathlib.Tactic.Ring

/-!
# `Q`-Ideals, Allen Quotient Semirings, and Semisubtractive Ideals

This module formalizes Section 2.2 ("`Q`-ideals and `ℐ_s(S)`") of Amartya Goswami, "On
semisubtractive ideals of semirings" (`arXiv:2409.16192v1`), under standard Lean axioms.

Following P. J. Allen (`[All69]`), an ideal `I` of a commutative semiring `S` is a *`Q`-ideal* with
respect to a subset `Q ⊆ S` (`IsQIdealWith I Q`) if the additive cosets `q + I` (`q ∈ Q`) partition
`S` with distinct representatives giving disjoint cosets. Every `x : S` then satisfies
`x + I ⊆ q + I` for a unique `q ∈ Q`, endowing `QQuotient I Q hQ = {q + I | q ∈ Q}` with a
canonical commutative semiring structure and a surjective quotient homomorphism
`qQuotientMk hQ : S →+* QQuotient I Q hQ` whose kernel is `I`. Subtractive ideals (`k`-ideals) use
the canonical upstream `Ideal.IsSubtractive`, and semifields use Mathlib's `IsField`.

## Main declarations

- `Papers.arxiv_2409_16192.coset`, `Papers.arxiv_2409_16192.IsQIdealWith`,
  `Papers.arxiv_2409_16192.IsQIdeal`: additive cosets `q + I` and Allen `Q`-ideals.
- `Papers.arxiv_2409_16192.IsQIdealWith.existsUnique_coset_subset`: unique representative `q ∈ Q`
  satisfying `x + I ⊆ q + I`.
- `Papers.arxiv_2409_16192.IsQIdealWith.isSubtractive`,
  `Papers.arxiv_2409_16192.IsQIdeal.isSubtractive`,
  `Papers.arxiv_2409_16192.IsQIdeal.isSemisubtractive`: every `Q`-ideal is subtractive (`[GC06]`)
  and hence semisubtractive.
- `Papers.arxiv_2409_16192.QQuotient`, `Papers.arxiv_2409_16192.qCoset`,
  `Papers.arxiv_2409_16192.qQuotientMk`, `Papers.arxiv_2409_16192.qQuotientLift`,
  `Papers.arxiv_2409_16192.qQuotientSet`: Allen's quotient semiring `S / I`, canonical projection,
  universal homomorphism property, and quotient subsets `A / I`.
- `Papers.arxiv_2409_16192.exists_semisubtractive_qQuotientSet_eq`: every semisubtractive ideal of
  `S / I` has the form `J / I` for a semisubtractive ideal `J ≥ I` of `S`.

## Source correspondence

- `Q`-ideal definition & Lemma 2.8: `coset`, `IsQIdealWith`, `IsQIdeal`,
  `IsQIdealWith.existsUnique_coset_subset`.
- Allen quotient semiring `[All69, Theorem 8]` & `[GC06, Lemma 2]`: `IsQIdealWith.isSubtractive`,
  `QQuotient`, `CommSemiring (QQuotient I Q hQ)`, `qQuotientMk`, `ker_qQuotientMk`, `qQuotientSet`.
- Proposition 2.9(2): `exists_semisubtractive_qQuotientSet_eq`.
- Proposition 2.9(1): `nat_qIdeal_three_qQuotientSet_not_ideal`,
  `qQuotientSet_eq_map_and_isSubtractive_of_isSubtractive`,
  `qQuotientSet_isSemisubtractive_of_saturated`.
- Proposition 2.9(3): `nat_qIdeal_two_semifield_not_maximal_semisubtractive`,
  `IsQIdealWith.maximal_isSubtractive_of_isField`,
  `IsQIdealWith.isCoatom_semisubtractiveIdeal_of_isField_of_subset_addInvSet`.
- Proposition 2.9(4): `nat_qIdeal_three_add_two_qQuotientSet_not_ideal`,
  `qQuotientSet_add_eq_map_of_isSubtractive`,
  `qQuotientSet_add_isSemisubtractive_of_saturated`.
- Proposition 2.9(5): `nat_qIdeal_two_qQuotientSet_prime_not_isPrime`,
  `nat_qIdeal_three_isPrime_qQuotientSet_not_ideal`,
  `isPrime_iff_map_qQuotientMk_isPrime_of_saturated`,
  `isPrime_iff_map_qQuotientMk_isPrime_of_isSubtractive`,
  `isPrime_iff_map_qQuotientMk_isPrime_of_subset_addInvSet`.

## Formalization Notes

Proposition 2.9(2) holds unconditionally (`exists_semisubtractive_qQuotientSet_eq`), whereas
parts (1), (3), (4), and (5) of Proposition 2.9 in `arXiv:2409.16192v1` lift subtractive-ideal
arguments from `[Ata07]` that fail for general semisubtractive ideals already on `S = ℕ`:

1. **Proposition 2.9(1)**: for `I = 3ℕ` (`Q = {0, 1, 2}`) and `A = ℕ \ {1}`, `qQuotientSet hQ A`
   is not closed under quotient addition (`nat_qIdeal_three_qQuotientSet_not_ideal`); repaired under
   subtractivity (`qQuotientSet_eq_map_and_isSubtractive_of_isSubtractive`) or `I`-saturation plus
   additive-inverse lifting (`qQuotientSet_isSemisubtractive_of_saturated`).
2. **Proposition 2.9(3)**: for `I = 2ℕ` (`Q = {0, 1}`), `ℕ / 2ℕ` is a semifield while
   `2ℕ < ℕ \ {1} < ℕ` (`nat_qIdeal_two_semifield_not_maximal_semisubtractive`); repaired for
   subtractive ideals (`IsQIdealWith.maximal_isSubtractive_of_isField`) and when `I ⊆ 𝒱(S)`
   (`IsQIdealWith.isCoatom_semisubtractiveIdeal_of_isField_of_subset_addInvSet`).
3. **Proposition 2.9(4)**: for `I = 3ℕ` and `J = 2ℕ` in `ℕ`, `I + J = ℕ \ {1}` so `(I + J) / I`
   is not an ideal (`nat_qIdeal_three_add_two_qQuotientSet_not_ideal`); repaired in
   `qQuotientSet_add_eq_map_of_isSubtractive` and `qQuotientSet_add_isSemisubtractive_of_saturated`.
4. **Proposition 2.9(5)**: for `I = 2ℕ` and `P = {0, 2} ∪ {n | 4 ≤ n}`, `P / I = ⊥` is prime in
   `ℕ / 2ℕ` while `P` is not prime (`nat_qIdeal_two_qQuotientSet_prime_not_isPrime`), and for
   `I = 3ℕ` and `P = ℕ \ {1}`, `P` is prime while `P / I` is not an ideal
   (`nat_qIdeal_three_isPrime_qQuotientSet_not_ideal`); repaired under `I`-saturation in
   `isPrime_iff_map_qQuotientMk_isPrime_of_saturated` and under subtractivity in
   `isPrime_iff_map_qQuotientMk_isPrime_of_isSubtractive`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16192

/-! ### Section 2.2 preamble & Lemma 2.8: Cosets and `Q`-ideals -/

/-- The additive coset `q + I = {q + a | a ∈ I}` of an ideal `I` of a commutative semiring `S`
with representative `q : S`. -/
def coset {S : Type*} [CommSemiring S] (I : Ideal S) (q : S) : Set S :=
  (fun a ↦ q + a) '' (I : Set S)

/-- Definitional expansion of `coset I q`. -/
theorem coset_def {S : Type*} [CommSemiring S] (I : Ideal S) (q : S) :
    coset I q = (fun a ↦ q + a) '' (I : Set S) :=
  rfl

/-- An element `x` belongs to `coset I q` if and only if `q + a = x` for some `a ∈ I`. -/
@[simp, grind =]
theorem mem_coset {S : Type*} [CommSemiring S] {I : Ideal S} {q x : S} :
    x ∈ coset I q ↔ ∃ a ∈ I, q + a = x :=
  Set.mem_image (fun a ↦ q + a) (I : Set S) x

/-- Every element `q : S` belongs to its own coset `coset I q`. -/
theorem self_mem_coset {S : Type*} [CommSemiring S] (I : Ideal S) (q : S) :
    q ∈ coset I q :=
  ⟨0, I.zero_mem, add_zero q⟩

/-- Every coset `coset I q` is nonempty. -/
theorem coset_nonempty {S : Type*} [CommSemiring S] (I : Ideal S) (q : S) :
    (coset I q).Nonempty :=
  ⟨q, self_mem_coset I q⟩

/-- The coset `coset I 0` of `0` coincides with the underlying set of `I`. -/
theorem coset_zero {S : Type*} [CommSemiring S] (I : Ideal S) :
    coset I 0 = (I : Set S) := by
  ext x
  simp only [mem_coset, zero_add, SetLike.mem_coe, exists_eq_right]

/-- If `x ∈ coset I q`, then the entire coset `coset I x` is contained in `coset I q`. -/
theorem coset_subset_of_mem {S : Type*} [CommSemiring S] {I : Ideal S} {x q : S}
    (hx : x ∈ coset I q) : coset I x ⊆ coset I q := by
  obtain ⟨a, ha, rfl⟩ := mem_coset.mp hx
  intro y hy
  obtain ⟨b, hb, rfl⟩ := mem_coset.mp hy
  exact mem_coset.mpr ⟨a + b, I.add_mem ha hb, (add_assoc q a b).symm⟩

/-- Membership `x ∈ coset I q` is equivalent to the coset inclusion `coset I x ⊆ coset I q`. -/
theorem mem_coset_iff_coset_subset {S : Type*} [CommSemiring S] {I : Ideal S} {x q : S} :
    x ∈ coset I q ↔ coset I x ⊆ coset I q :=
  ⟨coset_subset_of_mem, fun h ↦ h (self_mem_coset I x)⟩

/-- An ideal `I` of a commutative semiring `S` is a *`Q`-ideal with respect to `Q`* if the cosets
`coset I q` (`q ∈ Q`) cover `S` and distinct elements of `Q` have disjoint cosets. -/
def IsQIdealWith {S : Type*} [CommSemiring S] (I : Ideal S) (Q : Set S) : Prop :=
  (∀ x : S, ∃ q ∈ Q, x ∈ coset I q) ∧
    ∀ ⦃q₁⦄, q₁ ∈ Q → ∀ ⦃q₂⦄, q₂ ∈ Q → q₁ ≠ q₂ → Disjoint (coset I q₁) (coset I q₂)

/-- Unfolding characterization of `IsQIdealWith`. -/
theorem isQIdealWith_def {S : Type*} [CommSemiring S] (I : Ideal S) (Q : Set S) :
    IsQIdealWith I Q ↔
      (∀ x : S, ∃ q ∈ Q, x ∈ coset I q) ∧
        ∀ ⦃q₁⦄, q₁ ∈ Q → ∀ ⦃q₂⦄, q₂ ∈ Q → q₁ ≠ q₂ → Disjoint (coset I q₁) (coset I q₂) :=
  Iff.rfl

/-- An ideal `I` of a commutative semiring `S` is a *`Q`-ideal* if `IsQIdealWith I Q` holds for
some subset `Q ⊆ S`. -/
def IsQIdeal {S : Type*} [CommSemiring S] (I : Ideal S) : Prop :=
  ∃ Q : Set S, IsQIdealWith I Q

/-- Unfolding characterization of `IsQIdeal`. -/
theorem isQIdeal_def {S : Type*} [CommSemiring S] (I : Ideal S) :
    IsQIdeal I ↔ ∃ Q : Set S, IsQIdealWith I Q :=
  Iff.rfl

/-- The zero ideal `⊥` of any commutative semiring `S` is a `Q`-ideal with `Q = Set.univ`. -/
theorem isQIdealWith_bot (S : Type*) [CommSemiring S] :
    IsQIdealWith (⊥ : Ideal S) Set.univ := by
  refine ⟨fun x ↦ ⟨x, Set.mem_univ x, self_mem_coset ⊥ x⟩, fun q₁ _ q₂ _ hne ↦ ?_⟩
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨a₁, ha₁, rfl⟩ := mem_coset.mp hx₁
  obtain ⟨a₂, ha₂, heq⟩ := mem_coset.mp hx₂
  rw [Submodule.mem_bot] at ha₁ ha₂
  subst ha₁ ha₂
  simp only [add_zero] at heq
  exact hne heq.symm

/-- The unit ideal `⊤` of any commutative semiring `S` is a `Q`-ideal with `Q = {0}`. -/
theorem isQIdealWith_top (S : Type*) [CommSemiring S] :
    IsQIdealWith (⊤ : Ideal S) {0} := by
  refine ⟨fun x ↦ ⟨0, Set.mem_singleton 0, mem_coset.mpr ⟨x, Submodule.mem_top, zero_add x⟩⟩,
    fun q₁ hq₁ q₂ hq₂ hne ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hq₁ hq₂
  exact absurd (hq₁.trans hq₂.symm) hne

/-- If `IsQIdealWith I Q` holds and `x` lies in both `coset I q₁` and `coset I q₂` with
`q₁, q₂ ∈ Q`, then `q₁ = q₂`. -/
theorem IsQIdealWith.eq_of_mem_coset {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) {q₁ q₂ x : S} (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q)
    (hx₁ : x ∈ coset I q₁) (hx₂ : x ∈ coset I q₂) : q₁ = q₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (hQ.2 hq₁ hq₂ hne) hx₁ hx₂

/-- For every `x : S`, there exists a unique `q ∈ Q` such that `x ∈ coset I q`. -/
theorem IsQIdealWith.existsUnique_mem_coset {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) (x : S) :
    ∃! q : S, q ∈ Q ∧ x ∈ coset I q := by
  obtain ⟨q, hq, hx⟩ := hQ.1 x
  exact ⟨q, ⟨hq, hx⟩, fun q' ⟨hq', hx'⟩ ↦ hQ.eq_of_mem_coset hq' hq hx' hx⟩

/-- Allen's coset-containment uniqueness lemma: if `IsQIdealWith I Q` holds, then for every `x : S`
there exists a unique `q ∈ Q` such that `coset I x ⊆ coset I q`. -/
theorem IsQIdealWith.existsUnique_coset_subset {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) (x : S) :
    ∃! q : S, q ∈ Q ∧ coset I x ⊆ coset I q := by
  simp_rw [← mem_coset_iff_coset_subset]
  exact hQ.existsUnique_mem_coset x

/-- The unique representative `q ∈ Q` with `coset I x ⊆ coset I q` under `IsQIdealWith I Q`. -/
noncomputable def IsQIdealWith.rep {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (x : S) : S :=
  (hQ.existsUnique_coset_subset x).choose

/-- The canonical representative `hQ.rep x` belongs to `Q`. -/
theorem IsQIdealWith.rep_mem {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (x : S) : hQ.rep x ∈ Q :=
  (hQ.existsUnique_coset_subset x).choose_spec.1.1

/-- The coset `coset I x` is contained in `coset I (hQ.rep x)`. -/
theorem IsQIdealWith.coset_subset_rep {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (x : S) : coset I x ⊆ coset I (hQ.rep x) :=
  (hQ.existsUnique_coset_subset x).choose_spec.1.2

/-- Every element `x : S` belongs to `coset I (hQ.rep x)`. -/
theorem IsQIdealWith.mem_coset_rep {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (x : S) : x ∈ coset I (hQ.rep x) :=
  hQ.coset_subset_rep x (self_mem_coset I x)

/-- Uniqueness of `hQ.rep x` from coset containment `coset I x ⊆ coset I q` with `q ∈ Q`. -/
theorem IsQIdealWith.rep_eq_of_coset_subset {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) {x q : S} (hq : q ∈ Q) (hsub : coset I x ⊆ coset I q) :
    hQ.rep x = q :=
  ((hQ.existsUnique_coset_subset x).choose_spec.2 q ⟨hq, hsub⟩).symm

/-- Uniqueness of `hQ.rep x` from coset membership `x ∈ coset I q` with `q ∈ Q`. -/
theorem IsQIdealWith.rep_eq_of_mem_coset {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) {x q : S} (hq : q ∈ Q) (hx : x ∈ coset I q) :
    hQ.rep x = q :=
  hQ.rep_eq_of_coset_subset hq (coset_subset_of_mem hx)

/-- Any element `q ∈ Q` is its own canonical coset representative. -/
theorem IsQIdealWith.rep_eq_self {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) {q : S} (hq : q ∈ Q) : hQ.rep q = q :=
  hQ.rep_eq_of_mem_coset hq (self_mem_coset I q)

/-- The representative `hQ.rep 0` of `0` belongs to `I` and satisfies `coset I (hQ.rep 0) = I`. -/
theorem IsQIdealWith.rep_zero_mem_and_coset_eq {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) :
    hQ.rep 0 ∈ I ∧ coset I (hQ.rep 0) = (I : Set S) := by
  let q₀ := hQ.rep 0
  have hq₀ : q₀ ∈ Q := hQ.rep_mem 0
  obtain ⟨i₀, hi₀, hq₀i₀⟩ := mem_coset.mp (hQ.mem_coset_rep 0)
  change q₀ + i₀ = 0 at hq₀i₀
  let q₂ := hQ.rep (q₀ + q₀)
  have hq₂ : q₂ ∈ Q := hQ.rep_mem (q₀ + q₀)
  have hmem₂ : (q₀ + q₀) + i₀ ∈ coset I q₂ :=
    hQ.coset_subset_rep (q₀ + q₀) (mem_coset.mpr ⟨i₀, hi₀, rfl⟩)
  have hcalc₁ : (q₀ + q₀) + i₀ = q₀ := by
    rw [add_assoc, hq₀i₀, add_zero]
  have hmem₀ : (q₀ + q₀) + i₀ ∈ coset I q₀ := by
    rw [hcalc₁]
    exact self_mem_coset I q₀
  have hq₂_eq : hQ.rep (q₀ + q₀) = q₀ := hQ.eq_of_mem_coset hq₂ hq₀ hmem₂ hmem₀
  have hqq₀ : q₀ + q₀ ∈ coset I q₀ := by
    have h := hQ.mem_coset_rep (q₀ + q₀)
    rwa [hq₂_eq] at h
  obtain ⟨i₁, hi₁, hq₀i₁⟩ := mem_coset.mp hqq₀
  have hq₀_eq_i₁ : q₀ = i₁ := by
    calc
      q₀ = (q₀ + q₀) + i₀ := hcalc₁.symm
      _ = (q₀ + i₁) + i₀ := by rw [← hq₀i₁]
      _ = (q₀ + i₀) + i₁ := by ring
      _ = i₁ := by rw [hq₀i₀, zero_add]
  have hq₀I : q₀ ∈ I := hq₀_eq_i₁ ▸ hi₁
  refine ⟨hq₀I, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_coset.mp hx
    exact I.add_mem hq₀I ha
  · intro x hx
    rw [SetLike.mem_coe] at hx
    exact mem_coset.mpr ⟨i₀ + x, I.add_mem hi₀ hx, by rw [← add_assoc, hq₀i₀, zero_add]⟩

/-- Every ideal `I` satisfying `IsQIdealWith I Q` is subtractive (`Ideal.IsSubtractive`). -/
theorem IsQIdealWith.isSubtractive {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) : I.IsSubtractive := by
  refine ⟨fun {x y} hxy hy ↦ ?_⟩
  have hcos₀ : coset I (hQ.rep 0) = (I : Set S) := hQ.rep_zero_mem_and_coset_eq.2
  obtain ⟨a, ha, hqa⟩ := mem_coset.mp (hQ.mem_coset_rep x)
  have hxy_rep : x + y ∈ coset I (hQ.rep x) :=
    mem_coset.mpr ⟨a + y, I.add_mem ha hy, by rw [← add_assoc, hqa]⟩
  have hxy_zero : x + y ∈ coset I (hQ.rep 0) := hcos₀.symm ▸ SetLike.mem_coe.mpr hxy
  have hrep_eq : hQ.rep x = hQ.rep 0 :=
    hQ.eq_of_mem_coset (hQ.rep_mem x) (hQ.rep_mem 0) hxy_rep hxy_zero
  have hx_mem : x ∈ coset I (hQ.rep 0) := hrep_eq ▸ hQ.mem_coset_rep x
  exact SetLike.mem_coe.mp (hcos₀ ▸ hx_mem)

/-- Every ideal `I` satisfying `IsQIdealWith I Q` is semisubtractive. -/
theorem IsQIdealWith.isSemisubtractive {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) : IsSemisubtractive I :=
  isSemisubtractive_of_isSubtractive hQ.isSubtractive

/-- Every `Q`-ideal of a commutative semiring is subtractive (`Ideal.IsSubtractive`). -/
theorem IsQIdeal.isSubtractive {S : Type*} [CommSemiring S] {I : Ideal S}
    (hI : IsQIdeal I) : I.IsSubtractive := by
  obtain ⟨Q, hQ⟩ := hI
  exact hQ.isSubtractive

/-- Every `Q`-ideal of a commutative semiring is semisubtractive. -/
theorem IsQIdeal.isSemisubtractive {S : Type*} [CommSemiring S] {I : Ideal S}
    (hI : IsQIdeal I) : IsSemisubtractive I :=
  isSemisubtractive_of_isSubtractive hI.isSubtractive

/-! ### Allen's quotient semiring `S / I` and canonical projection -/

/-- Allen's quotient semiring `S / I = {q + I | q ∈ Q}` associated to an ideal `I` and subset
`Q ⊆ S` satisfying `IsQIdealWith I Q`. -/
def QQuotient {S : Type*} [CommSemiring S] (I : Ideal S) (Q : Set S)
    (_hQ : IsQIdealWith I Q) : Type _ :=
  {C : Set S // ∃ q ∈ Q, C = coset I q}

/-- Extensionality for elements of `QQuotient I Q hQ` via equality of underlying cosets. -/
@[ext]
theorem QQuotient.ext {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    {hQ : IsQIdealWith I Q} {c₁ c₂ : QQuotient I Q hQ} (h : c₁.1 = c₂.1) : c₁ = c₂ :=
  Subtype.ext h

/-- The coset `coset I q` packaged as an element of `QQuotient I Q hQ` for `q ∈ Q`. -/
def qCoset {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (q : S) (hq : q ∈ Q) : QQuotient I Q hQ :=
  ⟨coset I q, by exact ⟨q, hq, rfl⟩⟩

/-- Underlying coset of `qCoset hQ q hq`. -/
@[simp]
theorem coe_qCoset {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (q : S) (hq : q ∈ Q) :
    (qCoset hQ q hq).1 = coset I q :=
  rfl

/-- Distinct elements of `Q` define distinct elements of `QQuotient I Q hQ`. -/
theorem qCoset_injective {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) {q₁ q₂ : S} (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q)
    (h : qCoset hQ q₁ hq₁ = qCoset hQ q₂ hq₂) : q₁ = q₂ := by
  have hval : coset I q₁ = coset I q₂ := congrArg Subtype.val h
  exact hQ.eq_of_mem_coset hq₁ hq₂ (self_mem_coset I q₁) (hval ▸ self_mem_coset I q₁)

/-- The unique representative in `Q` of an element `c : QQuotient I Q hQ`. -/
noncomputable def QQuotient.rep {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    {hQ : IsQIdealWith I Q} (c : QQuotient I Q hQ) : S :=
  c.2.choose

/-- The representative `c.rep` of `c : QQuotient I Q hQ` lies in `Q`. -/
theorem QQuotient.rep_mem {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    {hQ : IsQIdealWith I Q} (c : QQuotient I Q hQ) : c.rep ∈ Q :=
  c.2.choose_spec.1

/-- The underlying set of `c : QQuotient I Q hQ` is `coset I c.rep`. -/
theorem QQuotient.val_eq_coset_rep {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    {hQ : IsQIdealWith I Q} (c : QQuotient I Q hQ) : c.1 = coset I c.rep :=
  c.2.choose_spec.2

/-- Rebuilding `qCoset` from `c.rep` recovers `c`. -/
@[simp]
theorem QQuotient.qCoset_rep {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    {hQ : IsQIdealWith I Q} (c : QQuotient I Q hQ) :
    qCoset hQ c.rep c.rep_mem = c :=
  QQuotient.ext c.val_eq_coset_rep.symm

/-- The representative of `qCoset hQ q hq` in `Q` is `q`. -/
@[simp]
theorem QQuotient.rep_qCoset {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) {q : S} (hq : q ∈ Q) :
    (qCoset hQ q hq).rep = q :=
  qCoset_injective hQ (qCoset hQ q hq).rep_mem hq (qCoset hQ q hq).qCoset_rep

private theorem rep_add_eq {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (x y : S) :
    hQ.rep (x + y) = hQ.rep (hQ.rep x + hQ.rep y) := by
  obtain ⟨a₁, ha₁, hx⟩ := mem_coset.mp (hQ.mem_coset_rep x)
  obtain ⟨a₂, ha₂, hy⟩ := mem_coset.mp (hQ.mem_coset_rep y)
  obtain ⟨a₃, ha₃, hxy⟩ := mem_coset.mp (hQ.mem_coset_rep (hQ.rep x + hQ.rep y))
  refine hQ.rep_eq_of_mem_coset (hQ.rep_mem (hQ.rep x + hQ.rep y)) ?_
  refine mem_coset.mpr ⟨a₃ + (a₁ + a₂), I.add_mem ha₃ (I.add_mem ha₁ ha₂), ?_⟩
  calc
    hQ.rep (hQ.rep x + hQ.rep y) + (a₃ + (a₁ + a₂))
      = (hQ.rep (hQ.rep x + hQ.rep y) + a₃) + (a₁ + a₂) := by rw [← add_assoc]
    _ = (hQ.rep x + hQ.rep y) + (a₁ + a₂) := by rw [hxy]
    _ = (hQ.rep x + a₁) + (hQ.rep y + a₂) := by ring
    _ = x + y := by rw [hx, hy]

private theorem rep_mul_eq {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (x y : S) :
    hQ.rep (x * y) = hQ.rep (hQ.rep x * hQ.rep y) := by
  obtain ⟨a₁, ha₁, hx⟩ := mem_coset.mp (hQ.mem_coset_rep x)
  obtain ⟨a₂, ha₂, hy⟩ := mem_coset.mp (hQ.mem_coset_rep y)
  obtain ⟨a₃, ha₃, hxy⟩ := mem_coset.mp (hQ.mem_coset_rep (hQ.rep x * hQ.rep y))
  refine hQ.rep_eq_of_mem_coset (hQ.rep_mem (hQ.rep x * hQ.rep y)) ?_
  have hrem : hQ.rep x * a₂ + a₁ * hQ.rep y + a₁ * a₂ ∈ I :=
    I.add_mem (I.add_mem (I.mul_mem_left _ ha₂) (I.mul_mem_right _ ha₁))
      (I.mul_mem_left a₁ ha₂)
  refine mem_coset.mpr ⟨a₃ + (hQ.rep x * a₂ + a₁ * hQ.rep y + a₁ * a₂), I.add_mem ha₃ hrem, ?_⟩
  calc
    hQ.rep (hQ.rep x * hQ.rep y) + (a₃ + (hQ.rep x * a₂ + a₁ * hQ.rep y + a₁ * a₂))
      = (hQ.rep (hQ.rep x * hQ.rep y) + a₃) +
          (hQ.rep x * a₂ + a₁ * hQ.rep y + a₁ * a₂) := by rw [← add_assoc]
    _ = hQ.rep x * hQ.rep y + (hQ.rep x * a₂ + a₁ * hQ.rep y + a₁ * a₂) := by rw [hxy]
    _ = (hQ.rep x + a₁) * (hQ.rep y + a₂) := by ring
    _ = x * y := by rw [hx, hy]

/-- Zero element `q₀ + I` (`0 + I ⊆ q₀ + I`) of Allen's quotient semiring `QQuotient I Q hQ`. -/
noncomputable instance {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    {hQ : IsQIdealWith I Q} : Zero (QQuotient I Q hQ) :=
  ⟨qCoset hQ (hQ.rep 0) (by exact hQ.rep_mem 0)⟩

/-- Multiplicative identity `q₁ + I` (`1 + I ⊆ q₁ + I`) of Allen's quotient semiring
`QQuotient I Q hQ`. -/
noncomputable instance {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    {hQ : IsQIdealWith I Q} : One (QQuotient I Q hQ) :=
  ⟨qCoset hQ (hQ.rep 1) (by exact hQ.rep_mem 1)⟩

/-- Addition `(q₁ + I) ⊕ (q₂ + I) = q₃ + I` (`q₁ + q₂ + I ⊆ q₃ + I`) on `QQuotient I Q hQ`. -/
noncomputable instance {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    {hQ : IsQIdealWith I Q} : Add (QQuotient I Q hQ) :=
  ⟨fun c₁ c₂ ↦ qCoset hQ (hQ.rep (c₁.rep + c₂.rep)) (by exact hQ.rep_mem _)⟩

/-- Multiplication `(q₁ + I) ⊙ (q₂ + I) = q₃ + I` (`q₁ * q₂ + I ⊆ q₃ + I`) on
`QQuotient I Q hQ`. -/
noncomputable instance {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    {hQ : IsQIdealWith I Q} : Mul (QQuotient I Q hQ) :=
  ⟨fun c₁ c₂ ↦ qCoset hQ (hQ.rep (c₁.rep * c₂.rep)) (by exact hQ.rep_mem _)⟩

private noncomputable def qProj {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (x : S) : QQuotient I Q hQ :=
  qCoset hQ (hQ.rep x) (hQ.rep_mem x)

private theorem qProj_rep {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (c : QQuotient I Q hQ) : qProj hQ c.rep = c := by
  refine QQuotient.ext ?_
  change coset I (hQ.rep c.rep) = c.1
  rw [hQ.rep_eq_self c.rep_mem, c.val_eq_coset_rep]

private theorem qProj_add {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (x y : S) : qProj hQ (x + y) = qProj hQ x + qProj hQ y := by
  refine QQuotient.ext ?_
  change coset I (hQ.rep (x + y)) =
    coset I (hQ.rep ((qCoset hQ (hQ.rep x) _).rep + (qCoset hQ (hQ.rep y) _).rep))
  rw [QQuotient.rep_qCoset, QQuotient.rep_qCoset, rep_add_eq]

private theorem qProj_mul {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (x y : S) : qProj hQ (x * y) = qProj hQ x * qProj hQ y := by
  refine QQuotient.ext ?_
  change coset I (hQ.rep (x * y)) =
    coset I (hQ.rep ((qCoset hQ (hQ.rep x) _).rep * (qCoset hQ (hQ.rep y) _).rep))
  rw [QQuotient.rep_qCoset, QQuotient.rep_qCoset, rep_mul_eq]

/-- Allen's commutative semiring structure on `QQuotient I Q hQ`. -/
noncomputable instance {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    {hQ : IsQIdealWith I Q} : CommSemiring (QQuotient I Q hQ) where
  nsmul := nsmulRec
  npow := npowRec
  add_assoc c₁ c₂ c₃ := by
    rw [← qProj_rep hQ c₁, ← qProj_rep hQ c₂, ← qProj_rep hQ c₃, ← qProj_add, ← qProj_add,
      add_assoc, qProj_add, qProj_add]
  zero_add c := by
    change qProj hQ 0 + c = c
    rw [← qProj_rep hQ c, ← qProj_add, zero_add]
  add_zero c := by
    change c + qProj hQ 0 = c
    rw [← qProj_rep hQ c, ← qProj_add, add_zero]
  add_comm c₁ c₂ := by
    rw [← qProj_rep hQ c₁, ← qProj_rep hQ c₂, ← qProj_add, add_comm, qProj_add]
  left_distrib c₁ c₂ c₃ := by
    rw [← qProj_rep hQ c₁, ← qProj_rep hQ c₂, ← qProj_rep hQ c₃, ← qProj_add, ← qProj_mul,
      left_distrib, qProj_add, qProj_mul, qProj_mul]
  right_distrib c₁ c₂ c₃ := by
    rw [← qProj_rep hQ c₁, ← qProj_rep hQ c₂, ← qProj_rep hQ c₃, ← qProj_add, ← qProj_mul,
      right_distrib, qProj_add, qProj_mul, qProj_mul]
  zero_mul c := by
    change qProj hQ 0 * c = qProj hQ 0
    rw [← qProj_rep hQ c, ← qProj_mul, zero_mul]
  mul_zero c := by
    change c * qProj hQ 0 = qProj hQ 0
    rw [← qProj_rep hQ c, ← qProj_mul, mul_zero]
  mul_assoc c₁ c₂ c₃ := by
    rw [← qProj_rep hQ c₁, ← qProj_rep hQ c₂, ← qProj_rep hQ c₃, ← qProj_mul, ← qProj_mul,
      mul_assoc, qProj_mul, qProj_mul]
  one_mul c := by
    change qProj hQ 1 * c = c
    rw [← qProj_rep hQ c, ← qProj_mul, one_mul]
  mul_one c := by
    change c * qProj hQ 1 = c
    rw [← qProj_rep hQ c, ← qProj_mul, mul_one]
  mul_comm c₁ c₂ := by
    rw [← qProj_rep hQ c₁, ← qProj_rep hQ c₂, ← qProj_mul, mul_comm, qProj_mul]

/-- Coset addition rule `(q₁ + I) + (q₂ + I) = q₃ + I` whenever `q₃ ∈ Q` satisfies
`coset I (q₁ + q₂) ⊆ coset I q₃`. -/
theorem qCoset_add_of_coset_subset {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) {q₁ q₂ q₃ : S} (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q) (hq₃ : q₃ ∈ Q)
    (hsub : coset I (q₁ + q₂) ⊆ coset I q₃) :
    qCoset hQ q₁ hq₁ + qCoset hQ q₂ hq₂ = qCoset hQ q₃ hq₃ := by
  refine QQuotient.ext ?_
  change coset I (hQ.rep ((qCoset hQ q₁ hq₁).rep + (qCoset hQ q₂ hq₂).rep)) = coset I q₃
  rw [QQuotient.rep_qCoset, QQuotient.rep_qCoset, hQ.rep_eq_of_coset_subset hq₃ hsub]

/-- Coset multiplication rule `(q₁ + I) * (q₂ + I) = q₃ + I` whenever `q₃ ∈ Q` satisfies
`coset I (q₁ * q₂) ⊆ coset I q₃`. -/
theorem qCoset_mul_of_coset_subset {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) {q₁ q₂ q₃ : S} (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q) (hq₃ : q₃ ∈ Q)
    (hsub : coset I (q₁ * q₂) ⊆ coset I q₃) :
    qCoset hQ q₁ hq₁ * qCoset hQ q₂ hq₂ = qCoset hQ q₃ hq₃ := by
  refine QQuotient.ext ?_
  change coset I (hQ.rep ((qCoset hQ q₁ hq₁).rep * (qCoset hQ q₂ hq₂).rep)) = coset I q₃
  rw [QQuotient.rep_qCoset, QQuotient.rep_qCoset, hQ.rep_eq_of_coset_subset hq₃ hsub]

/-- The canonical surjective quotient homomorphism `S →+* QQuotient I Q hQ` sending `x : S` to the
unique coset `q + I` (`q ∈ Q`) containing `x + I`. -/
noncomputable def qQuotientMk {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) : S →+* QQuotient I Q hQ where
  toFun x := qCoset hQ (hQ.rep x) (by exact hQ.rep_mem x)
  map_one' := by rfl
  map_mul' := by intro x y; exact qProj_mul hQ x y
  map_zero' := by rfl
  map_add' := by intro x y; exact qProj_add hQ x y

/-- Explicit formula for `qQuotientMk hQ x` in terms of `hQ.rep x`. -/
theorem qQuotientMk_apply {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (x : S) :
    qQuotientMk hQ x = qCoset hQ (hQ.rep x) (hQ.rep_mem x) :=
  rfl

/-- On elements `q ∈ Q`, the quotient projection `qQuotientMk hQ` evaluates to `qCoset hQ q hq`. -/
theorem qQuotientMk_qCoset {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) {q : S} (hq : q ∈ Q) :
    qQuotientMk hQ q = qCoset hQ q hq := by
  refine QQuotient.ext ?_
  change coset I (hQ.rep q) = coset I q
  rw [hQ.rep_eq_self hq]

/-- The canonical projection `qQuotientMk hQ : S →+* QQuotient I Q hQ` is surjective. -/
theorem qQuotientMk_surjective {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) : Function.Surjective (qQuotientMk hQ) :=
  fun c ↦ ⟨c.rep, (qQuotientMk_qCoset hQ c.rep_mem).trans c.qCoset_rep⟩

/-- Two elements `x, y : S` have the same image under `qQuotientMk hQ` if and only if they have
the same representative in `Q`. -/
theorem qQuotientMk_eq_iff_rep_eq {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) {x y : S} :
    qQuotientMk hQ x = qQuotientMk hQ y ↔ hQ.rep x = hQ.rep y :=
  ⟨qCoset_injective hQ (hQ.rep_mem x) (hQ.rep_mem y),
    fun h ↦ QQuotient.ext (congrArg (coset I) h)⟩

/-- The kernel of `qQuotientMk hQ : S →+* QQuotient I Q hQ` is `I`. -/
@[simp]
theorem ker_qQuotientMk {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) : RingHom.ker (qQuotientMk hQ) = I := by
  have hcos₀ : coset I (hQ.rep 0) = (I : Set S) := hQ.rep_zero_mem_and_coset_eq.2
  ext x
  rw [RingHom.mem_ker]
  change qQuotientMk hQ x = qQuotientMk hQ 0 ↔ x ∈ I
  rw [qQuotientMk_eq_iff_rep_eq]
  constructor
  · intro hrep
    have hx : x ∈ coset I (hQ.rep 0) := hrep ▸ hQ.mem_coset_rep x
    exact SetLike.mem_coe.mp (hcos₀ ▸ hx)
  · intro hx
    have hx₀ : x ∈ coset I (hQ.rep 0) := hcos₀.symm ▸ SetLike.mem_coe.mpr hx
    exact hQ.rep_eq_of_mem_coset (hQ.rep_mem 0) hx₀

/-- An element `x : S` maps to `0` in `QQuotient I Q hQ` if and only if `x ∈ I`. -/
theorem qQuotientMk_eq_zero_iff {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) {x : S} :
    qQuotientMk hQ x = 0 ↔ x ∈ I := by
  rw [← RingHom.mem_ker, ker_qQuotientMk]

/-- If `I ≠ ⊤`, then Allen's quotient semiring `QQuotient I Q hQ` is nontrivial (`0 ≠ 1`). -/
theorem nontrivial_qQuotient_of_ne_top {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (hI : I ≠ ⊤) : Nontrivial (QQuotient I Q hQ) := by
  refine ⟨⟨0, 1, fun h01 ↦ hI ?_⟩⟩
  rw [Ideal.eq_top_iff_one, ← qQuotientMk_eq_zero_iff hQ]
  exact h01.symm

/-- If `QQuotient I Q hQ` is nontrivial, then `I` is a proper ideal (`I ≠ ⊤`). -/
theorem IsQIdealWith.ne_top_of_nontrivial {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (hN : Nontrivial (QQuotient I Q hQ)) : I ≠ ⊤ := by
  rintro rfl
  obtain ⟨c₁, c₂, hne⟩ := hN
  obtain ⟨x₁, rfl⟩ := qQuotientMk_surjective hQ c₁
  obtain ⟨x₂, rfl⟩ := qQuotientMk_surjective hQ c₂
  have hx₁ : qQuotientMk hQ x₁ = 0 := (qQuotientMk_eq_zero_iff hQ).mpr Submodule.mem_top
  have hx₂ : qQuotientMk hQ x₂ = 0 := (qQuotientMk_eq_zero_iff hQ).mpr Submodule.mem_top
  exact hne (hx₁.trans hx₂.symm)

/-- `QQuotient I Q hQ` is nontrivial if and only if `I ≠ ⊤`. -/
theorem nontrivial_qQuotient_iff_ne_top {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) : Nontrivial (QQuotient I Q hQ) ↔ I ≠ ⊤ :=
  ⟨hQ.ne_top_of_nontrivial, nontrivial_qQuotient_of_ne_top hQ⟩

private theorem lift_rep_mk {S T : Type*} [CommSemiring S] [CommSemiring T]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) (φ : S →+* T)
    (hker : I ≤ RingHom.ker φ) (x : S) :
    φ (qQuotientMk hQ x).rep = φ x := by
  rw [qQuotientMk_apply, QQuotient.rep_qCoset]
  obtain ⟨a, ha, hqa⟩ := mem_coset.mp (hQ.mem_coset_rep x)
  calc
    φ (hQ.rep x) = φ (hQ.rep x) + φ a := by rw [RingHom.mem_ker.mp (hker ha), add_zero]
    _ = φ (hQ.rep x + a) := (map_add φ (hQ.rep x) a).symm
    _ = φ x := congrArg φ hqa

/-- Universal homomorphism property of Allen's quotient semiring: every semiring homomorphism
`φ : S →+* T` vanishing on `I` factors uniquely through `qQuotientMk hQ`. -/
noncomputable def qQuotientLift {S T : Type*} [CommSemiring S] [CommSemiring T]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) (φ : S →+* T)
    (hker : I ≤ RingHom.ker φ) : QQuotient I Q hQ →+* T where
  toFun c := φ c.rep
  map_one' := by
    change φ (qQuotientMk hQ 1).rep = 1
    rw [lift_rep_mk hQ φ hker 1, map_one]
  map_mul' := by
    intro c₁ c₂
    obtain ⟨x₁, rfl⟩ := qQuotientMk_surjective hQ c₁
    obtain ⟨x₂, rfl⟩ := qQuotientMk_surjective hQ c₂
    rw [← map_mul, lift_rep_mk hQ φ hker (x₁ * x₂), map_mul,
      lift_rep_mk hQ φ hker x₁, lift_rep_mk hQ φ hker x₂]
  map_zero' := by
    change φ (qQuotientMk hQ 0).rep = 0
    rw [lift_rep_mk hQ φ hker 0, map_zero]
  map_add' := by
    intro c₁ c₂
    obtain ⟨x₁, rfl⟩ := qQuotientMk_surjective hQ c₁
    obtain ⟨x₂, rfl⟩ := qQuotientMk_surjective hQ c₂
    rw [← map_add, lift_rep_mk hQ φ hker (x₁ + x₂), map_add,
      lift_rep_mk hQ φ hker x₁, lift_rep_mk hQ φ hker x₂]

/-- `qQuotientLift hQ φ hker` composes with `qQuotientMk hQ` to `φ`. -/
@[simp]
theorem qQuotientLift_comp_mk {S T : Type*} [CommSemiring S] [CommSemiring T]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) (φ : S →+* T)
    (hker : I ≤ RingHom.ker φ) :
    (qQuotientLift hQ φ hker).comp (qQuotientMk hQ) = φ := by
  ext x
  exact lift_rep_mk hQ φ hker x

/-- Application of `qQuotientLift hQ φ hker` to `qQuotientMk hQ x` equals `φ x`. -/
@[simp]
theorem qQuotientLift_mk {S T : Type*} [CommSemiring S] [CommSemiring T]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) (φ : S →+* T)
    (hker : I ≤ RingHom.ker φ) (x : S) :
    qQuotientLift hQ φ hker (qQuotientMk hQ x) = φ x :=
  lift_rep_mk hQ φ hker x

/-- Uniqueness of the homomorphism induced on `QQuotient I Q hQ`. -/
theorem qQuotientLift_unique {S T : Type*} [CommSemiring S] [CommSemiring T]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) {φ : S →+* T}
    (hker : I ≤ RingHom.ker φ) {g : QQuotient I Q hQ →+* T}
    (hg : g.comp (qQuotientMk hQ) = φ) : g = qQuotientLift hQ φ hker := by
  ext c
  obtain ⟨x, rfl⟩ := qQuotientMk_surjective hQ c
  exact (RingHom.congr_fun hg x).trans (qQuotientLift_mk hQ φ hker x).symm

/-- Canonical semiring isomorphism between Allen quotient semirings `QQuotient I Q₁ hQ₁` and
`QQuotient I Q₂ hQ₂` for any two coset transversal sets `Q₁, Q₂` of the same `Q`-ideal `I`. -/
noncomputable def qQuotientRingEquiv {S : Type*} [CommSemiring S] {I : Ideal S}
    {Q₁ Q₂ : Set S} (hQ₁ : IsQIdealWith I Q₁) (hQ₂ : IsQIdealWith I Q₂) :
    QQuotient I Q₁ hQ₁ ≃+* QQuotient I Q₂ hQ₂ :=
  RingEquiv.ofRingHom
    (qQuotientLift hQ₁ (qQuotientMk hQ₂) (by rw [ker_qQuotientMk]))
    (qQuotientLift hQ₂ (qQuotientMk hQ₁) (by rw [ker_qQuotientMk]))
    (by
      ext c
      obtain ⟨x, rfl⟩ := qQuotientMk_surjective hQ₂ c
      simp only [RingHom.comp_apply, RingHom.id_apply, qQuotientLift_mk])
    (by
      ext c
      obtain ⟨x, rfl⟩ := qQuotientMk_surjective hQ₁ c
      simp only [RingHom.comp_apply, RingHom.id_apply, qQuotientLift_mk])

/-- The subset `A / I = {q + I | q ∈ Q ∩ A}` of `QQuotient I Q hQ` associated to an ideal `A`
of `S`. -/
def qQuotientSet {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (A : Ideal S) : Set (QQuotient I Q hQ) :=
  {c | ∃ q, ∃ hq : q ∈ Q, q ∈ A ∧ c = qCoset hQ q hq}

/-- Definitional expansion of `qQuotientSet hQ A`. -/
theorem qQuotientSet_def {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (A : Ideal S) :
    qQuotientSet hQ A = {c | ∃ q, ∃ hq : q ∈ Q, q ∈ A ∧ c = qCoset hQ q hq} :=
  rfl

/-- Membership characterization for `qQuotientSet hQ A`. -/
@[simp, grind =]
theorem mem_qQuotientSet {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    {hQ : IsQIdealWith I Q} {A : Ideal S} {c : QQuotient I Q hQ} :
    c ∈ qQuotientSet hQ A ↔ ∃ q, ∃ hq : q ∈ Q, q ∈ A ∧ c = qCoset hQ q hq :=
  Iff.rfl

/-- For `q ∈ Q`, the coset `qCoset hQ q hq` lies in `qQuotientSet hQ A` if and only if `q ∈ A`. -/
theorem qCoset_mem_qQuotientSet {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) {A : Ideal S} {q : S} (hq : q ∈ Q) :
    qCoset hQ q hq ∈ qQuotientSet hQ A ↔ q ∈ A := by
  rw [mem_qQuotientSet]
  exact ⟨fun ⟨q', hq', hq'A, heq⟩ ↦ qCoset_injective hQ hq hq' heq ▸ hq'A,
    fun hqA ↦ ⟨q, hq, hqA, rfl⟩⟩

/-- An element `c : QQuotient I Q hQ` lies in `qQuotientSet hQ A` if and only if `c.rep ∈ A`. -/
theorem mem_qQuotientSet_iff_rep_mem {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) {A : Ideal S} {c : QQuotient I Q hQ} :
    c ∈ qQuotientSet hQ A ↔ c.rep ∈ A := by
  rw [← c.qCoset_rep, qCoset_mem_qQuotientSet hQ c.rep_mem, QQuotient.rep_qCoset]

/-- For every ideal `C` of `QQuotient I Q hQ`, `qQuotientSet hQ (Ideal.comap (qQuotientMk hQ) C)`
recovers `C` setwise and contains `I`. -/
theorem qQuotientSet_comap_eq {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) (C : Ideal (QQuotient I Q hQ)) :
    I ≤ Ideal.comap (qQuotientMk hQ) C ∧
      qQuotientSet hQ (Ideal.comap (qQuotientMk hQ) C) = (C : Set (QQuotient I Q hQ)) := by
  refine ⟨fun x hx ↦ ?_, Set.ext fun c ↦ ?_⟩
  · rw [Ideal.mem_comap, (qQuotientMk_eq_zero_iff hQ).mpr hx]
    exact C.zero_mem
  · rw [mem_qQuotientSet_iff_rep_mem, Ideal.mem_comap, qQuotientMk_qCoset hQ c.rep_mem,
      c.qCoset_rep, SetLike.mem_coe]

/-! ### Proposition 2.9(2): Lifting semisubtractive ideals from `S / I` to `S` -/

/-- For every semisubtractive ideal `C` of `QQuotient I Q hQ`, there exists a semisubtractive ideal
`J` of `S` containing `I` such that `qQuotientSet hQ J = C` (namely
`J = Ideal.comap (qQuotientMk hQ) C`). -/
theorem exists_semisubtractive_qQuotientSet_eq {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q)
    {C : Ideal (QQuotient I Q hQ)} (hC : IsSemisubtractive C) :
    ∃ J : Ideal S, IsSemisubtractive J ∧ I ≤ J ∧
      qQuotientSet hQ J = (C : Set (QQuotient I Q hQ)) :=
  ⟨Ideal.comap (qQuotientMk hQ) C, hC.comap (qQuotientMk hQ), (qQuotientSet_comap_eq hQ C).1,
    (qQuotientSet_comap_eq hQ C).2⟩

/-! ### `Q`-ideals of `ℕ` modulo `m` (`0 < m`) -/

/-- For every positive natural number `m > 0`, the principal ideal `Ideal.span {m}` of `ℕ` is a
`Q`-ideal with coset representatives `{r : ℕ | r < m}`. -/
theorem isQIdealWith_nat_span_singleton {m : ℕ} (hm : 0 < m) :
    IsQIdealWith (Ideal.span ({m} : Set ℕ)) {r : ℕ | r < m} := by
  refine ⟨fun x ↦ ⟨x % m, Nat.mod_lt x hm, mem_coset.mpr
    ⟨m * (x / m), Ideal.mem_span_singleton.mpr ⟨x / m, rfl⟩, Nat.mod_add_div x m⟩⟩,
    fun q₁ hq₁ q₂ hq₂ hne ↦ ?_⟩
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨a₁, ha₁, rfl⟩ := mem_coset.mp hx₁
  obtain ⟨a₂, ha₂, heq⟩ := mem_coset.mp hx₂
  obtain ⟨k₁, rfl⟩ := Ideal.mem_span_singleton.mp ha₁
  obtain ⟨k₂, rfl⟩ := Ideal.mem_span_singleton.mp ha₂
  change q₁ < m at hq₁
  change q₂ < m at hq₂
  rcases le_total k₁ k₂ with hk | hk
  · have hk₂ : k₂ = k₁ + (k₂ - k₁) := by omega
    rw [hk₂, Nat.mul_add] at heq
    rcases Nat.eq_zero_or_pos (k₂ - k₁) with hd0 | hdpos
    · rw [hd0, Nat.mul_zero] at heq
      exact hne (by omega)
    · have hle : m ≤ m * (k₂ - k₁) := Nat.le_mul_of_pos_right m hdpos
      omega
  · have hk₁ : k₁ = k₂ + (k₁ - k₂) := by omega
    rw [hk₁, Nat.mul_add] at heq
    rcases Nat.eq_zero_or_pos (k₁ - k₂) with hd0 | hdpos
    · rw [hd0, Nat.mul_zero] at heq
      exact hne (by omega)
    · have hle : m ≤ m * (k₁ - k₂) := Nat.le_mul_of_pos_right m hdpos
      omega

/-- Every nonzero principal ideal `Ideal.span {m}` (`0 < m`) of `ℕ` is a `Q`-ideal. -/
theorem isQIdeal_nat_span_singleton {m : ℕ} (hm : 0 < m) :
    IsQIdeal (Ideal.span ({m} : Set ℕ)) :=
  ⟨{r : ℕ | r < m}, isQIdealWith_nat_span_singleton hm⟩

/-- In `ℕ` modulo `m` (`0 < m`), the canonical representative of `x : ℕ` in `{r : ℕ | r < m}` is
`x % m`. -/
theorem nat_span_rep_eq_mod {m : ℕ} (hm : 0 < m) (x : ℕ) :
    (isQIdealWith_nat_span_singleton hm).rep x = x % m :=
  (isQIdealWith_nat_span_singleton hm).rep_eq_of_mem_coset (Nat.mod_lt x hm)
    (mem_coset.mpr ⟨m * (x / m), Ideal.mem_span_singleton.mpr ⟨x / m, rfl⟩, Nat.mod_add_div x m⟩)

/-- Addition of cosets in `QQuotient (Ideal.span {m}) {r | r < m}` reduces representatives modulo
`m`. -/
theorem nat_qCoset_add {m : ℕ} (hm : 0 < m) {r₁ r₂ : ℕ} (hr₁ : r₁ < m) (hr₂ : r₂ < m) :
    let hQ := isQIdealWith_nat_span_singleton hm
    qCoset hQ r₁ hr₁ + qCoset hQ r₂ hr₂ = qCoset hQ ((r₁ + r₂) % m) (Nat.mod_lt _ hm) := by
  intro hQ
  refine qCoset_add_of_coset_subset hQ hr₁ hr₂ (Nat.mod_lt _ hm) (coset_subset_of_mem ?_)
  exact mem_coset.mpr ⟨m * ((r₁ + r₂) / m), Ideal.mem_span_singleton.mpr ⟨(r₁ + r₂) / m, rfl⟩,
    Nat.mod_add_div (r₁ + r₂) m⟩

/-- Multiplication of cosets in `QQuotient (Ideal.span {m}) {r | r < m}` reduces representatives
modulo `m`. -/
theorem nat_qCoset_mul {m : ℕ} (hm : 0 < m) {r₁ r₂ : ℕ} (hr₁ : r₁ < m) (hr₂ : r₂ < m) :
    let hQ := isQIdealWith_nat_span_singleton hm
    qCoset hQ r₁ hr₁ * qCoset hQ r₂ hr₂ = qCoset hQ ((r₁ * r₂) % m) (Nat.mod_lt _ hm) := by
  intro hQ
  refine qCoset_mul_of_coset_subset hQ hr₁ hr₂ (Nat.mod_lt _ hm) (coset_subset_of_mem ?_)
  exact mem_coset.mpr ⟨m * ((r₁ * r₂) / m), Ideal.mem_span_singleton.mpr ⟨(r₁ * r₂) / m, rfl⟩,
    Nat.mod_add_div (r₁ * r₂) m⟩

/-! ### Proposition 2.9(1): Counterexample on `ℕ` and sharp saturation/subtractivity repairs -/

/-- Counterexample on `S = ℕ` with `I = Ideal.span {3}`, `Q = {r : ℕ | r < 3}`, and
`A = natNeOneIdeal` (`ℕ \ {1}`): `I` is a `Q`-ideal contained in the semisubtractive ideal `A` and
`Q` is closed under additive inverses in `ℕ`, yet `qQuotientSet hQ A` is not the underlying set of
any ideal of `QQuotient I Q hQ` (since `(2 + 3ℕ) + (2 + 3ℕ) = 1 + 3ℕ ∉ A / I`). -/
theorem nat_qIdeal_three_qQuotientSet_not_ideal :
    let I : Ideal ℕ := Ideal.span ({3} : Set ℕ)
    let Q : Set ℕ := {r : ℕ | r < 3}
    let hQ : IsQIdealWith I Q := isQIdealWith_nat_span_singleton (by decide : 0 < 3)
    I ≤ natNeOneIdeal ∧ IsSemisubtractive natNeOneIdeal ∧
      (∀ q ∈ Q, ∀ hq : q ∈ addInvSet ℕ, addInv hq ∈ Q) ∧
      ¬ ∃ C : Ideal (QQuotient I Q hQ),
        (C : Set (QQuotient I Q hQ)) = qQuotientSet hQ natNeOneIdeal := by
  intro I Q hQ
  refine ⟨?_, isSemisubtractive_natNeOneIdeal, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hn
    rw [mem_natNeOneIdeal]
    omega
  · intro q _ hqV
    have hq0 : q + addInv hqV = 0 := add_addInv hqV
    change addInv hqV < 3
    omega
  · rintro ⟨C, hC⟩
    let c₂ : QQuotient I Q hQ := qCoset hQ 2 (by decide : 2 < 3)
    have h2N : (2 : ℕ) ∈ natNeOneIdeal := by rw [mem_natNeOneIdeal]; decide
    have hc₂ : c₂ ∈ C := by
      rw [← SetLike.mem_coe, hC]
      exact (qCoset_mem_qQuotientSet hQ (by decide : 2 < 3)).mpr h2N
    have hsumC : c₂ + c₂ ∈ qQuotientSet hQ natNeOneIdeal := by
      rw [← hC]
      exact C.add_mem hc₂ hc₂
    have hsum_eq : c₂ + c₂ = qCoset hQ 1 (by decide : 1 < 3) :=
      nat_qCoset_add (by decide : 0 < 3) (by decide : 2 < 3) (by decide : 2 < 3)
    rw [hsum_eq, qCoset_mem_qQuotientSet hQ (by decide : 1 < 3), mem_natNeOneIdeal] at hsumC
    exact hsumC rfl

/-- If `A` is `I`-saturated on `Q` (`q ∈ Q`, `i ∈ I`, `q + i ∈ A` imply `q ∈ A`), then
`qQuotientSet hQ A` coincides with the underlying set of the image ideal
`Ideal.map (qQuotientMk hQ) A`. -/
theorem qQuotientSet_eq_map_of_saturated {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) {A : Ideal S}
    (hsat : ∀ q ∈ Q, ∀ i ∈ I, q + i ∈ A → q ∈ A) :
    (Ideal.map (qQuotientMk hQ) A : Set (QQuotient I Q hQ)) = qQuotientSet hQ A := by
  ext c
  rw [SetLike.mem_coe, mem_map_iff_of_surjective (qQuotientMk_surjective hQ)]
  constructor
  · rintro ⟨a, haA, rfl⟩
    rw [qQuotientMk_apply, qCoset_mem_qQuotientSet hQ (hQ.rep_mem a)]
    obtain ⟨i, hiI, hrep⟩ := mem_coset.mp (hQ.mem_coset_rep a)
    exact hsat (hQ.rep a) (hQ.rep_mem a) i hiI (hrep.symm ▸ haA)
  · rintro ⟨q, hq, hqA, rfl⟩
    exact ⟨q, hqA, qQuotientMk_qCoset hQ hq⟩

/-- If `I ≤ A` and `A` is `I`-saturated on `Q`, then contracting `Ideal.map (qQuotientMk hQ) A`
back along `qQuotientMk hQ` recovers `A` exactly. -/
theorem comap_map_qQuotientMk_eq_of_saturated {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) {A : Ideal S} (hIA : I ≤ A)
    (hsat : ∀ q ∈ Q, ∀ i ∈ I, q + i ∈ A → q ∈ A) :
    Ideal.comap (qQuotientMk hQ) (Ideal.map (qQuotientMk hQ) A) = A := by
  have hset := qQuotientSet_eq_map_of_saturated hQ hsat
  ext x
  rw [Ideal.mem_comap, ← SetLike.mem_coe, hset, qQuotientMk_apply,
    qCoset_mem_qQuotientSet hQ (hQ.rep_mem x)]
  obtain ⟨i, hiI, hrep⟩ := mem_coset.mp (hQ.mem_coset_rep x)
  exact ⟨fun hqA ↦ hrep ▸ A.add_mem hqA (hIA hiI),
    fun hxA ↦ hsat (hQ.rep x) (hQ.rep_mem x) i hiI (hrep.symm ▸ hxA)⟩

/-- Sharp repair (a): if `I ≤ A` and `A` is a subtractive ideal of `S`, then `qQuotientSet hQ A`
coincides with `Ideal.map (qQuotientMk hQ) A`, which is subtractive and hence semisubtractive in
`QQuotient I Q hQ`. -/
theorem qQuotientSet_eq_map_and_isSubtractive_of_isSubtractive {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) {A : Ideal S}
    (hIA : I ≤ A) (hA : A.IsSubtractive) :
    (Ideal.map (qQuotientMk hQ) A : Set (QQuotient I Q hQ)) = qQuotientSet hQ A ∧
      (Ideal.map (qQuotientMk hQ) A).IsSubtractive ∧
      IsSemisubtractive (Ideal.map (qQuotientMk hQ) A) := by
  have hsat : ∀ q ∈ Q, ∀ i ∈ I, q + i ∈ A → q ∈ A := fun _ _ _ hi hqi ↦
    hA.mem_of_add_mem hqi (hIA hi)
  have hset := qQuotientSet_eq_map_of_saturated hQ hsat
  have hsub : (Ideal.map (qQuotientMk hQ) A).IsSubtractive := by
    refine ⟨fun {c₁ c₂} hc₁₂ hc₂ ↦ ?_⟩
    rw [← SetLike.mem_coe, hset, mem_qQuotientSet_iff_rep_mem] at hc₁₂ hc₂ ⊢
    have hsum_rep : (c₁ + c₂).rep = hQ.rep (c₁.rep + c₂.rep) :=
      QQuotient.rep_qCoset hQ (hQ.rep_mem (c₁.rep + c₂.rep))
    rw [hsum_rep] at hc₁₂
    obtain ⟨i, hiI, hrep⟩ := mem_coset.mp (hQ.mem_coset_rep (c₁.rep + c₂.rep))
    have haddA : c₁.rep + c₂.rep ∈ A := hrep ▸ A.add_mem hc₁₂ (hIA hiI)
    exact hA.mem_of_add_mem haddA hc₂
  exact ⟨hset, hsub, isSemisubtractive_of_isSubtractive hsub⟩

/-- Sharp repair (b): if `A` is semisubtractive, `I`-saturated on `Q`, and quotient additive
inverses on `Q ∩ A` lift to `addInvSet S`, then `qQuotientSet hQ A` coincides with the ideal
`Ideal.map (qQuotientMk hQ) A` and is semisubtractive in `QQuotient I Q hQ`. -/
theorem qQuotientSet_isSemisubtractive_of_saturated {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) {A : Ideal S}
    (hA : IsSemisubtractive A)
    (hsat : ∀ q ∈ Q, ∀ i ∈ I, q + i ∈ A → q ∈ A)
    (hV : ∀ (q : S) (hq : q ∈ Q), q ∈ A →
      qCoset hQ q hq ∈ addInvSet (QQuotient I Q hQ) → q ∈ addInvSet S) :
    (Ideal.map (qQuotientMk hQ) A : Set (QQuotient I Q hQ)) = qQuotientSet hQ A ∧
      IsSemisubtractive (Ideal.map (qQuotientMk hQ) A) := by
  have hset := qQuotientSet_eq_map_of_saturated hQ hsat
  refine ⟨hset, ?_⟩
  rw [isSemisubtractive_def] at hA ⊢
  intro c d hcd hc
  rw [← SetLike.mem_coe, hset] at hc
  obtain ⟨q, hq, hqA, rfl⟩ := mem_qQuotientSet.mp hc
  have hqV : q ∈ addInvSet S := hV q hq hqA (mem_addInvSet.mpr ⟨d, hcd⟩)
  have hnegA : addInv hqV ∈ A := hA (add_addInv hqV) hqA
  have hcancel : qCoset hQ q hq + qQuotientMk hQ (addInv hqV) = 0 := by
    rw [← qQuotientMk_qCoset hQ hq, ← map_add, add_addInv hqV, map_zero]
  rw [← add_inv_unique hcancel hcd]
  exact Ideal.mem_map_of_mem (qQuotientMk hQ) hnegA

/-- Sharp repair (c): if `I ≤ A`, `A` is semisubtractive, and `(I : Set S) ⊆ addInvSet S`, then
`qQuotientSet hQ A` coincides with `Ideal.map (qQuotientMk hQ) A` and is semisubtractive in
`QQuotient I Q hQ` (`SSI.tex:298–299`, Proposition 2.9(1)). -/
theorem qQuotientSet_isSemisubtractive_of_subset_addInvSet {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) {A : Ideal S}
    (hIA : I ≤ A) (hA : IsSemisubtractive A) (hIV : (I : Set S) ⊆ addInvSet S) :
    (Ideal.map (qQuotientMk hQ) A : Set (QQuotient I Q hQ)) = qQuotientSet hQ A ∧
      IsSemisubtractive (Ideal.map (qQuotientMk hQ) A) := by
  refine qQuotientSet_isSemisubtractive_of_saturated hQ hA (fun q _ i hi hqi ↦ ?_)
    (fun q hq _ ⟨d, hcd⟩ ↦ ?_)
  · have hiV : i ∈ addInvSet S := hIV hi
    have hnegA : addInv hiV ∈ A := (isSemisubtractive_def A).mp hA (add_addInv hiV) (hIA hi)
    have hcancel : (q + i) + addInv hiV = q := by
      rw [add_assoc, add_addInv hiV, add_zero]
    exact hcancel ▸ A.add_mem hqi hnegA
  · have hmk : qQuotientMk hQ (q + d.rep) = 0 := by
      rw [map_add, qQuotientMk_qCoset hQ hq, qQuotientMk_qCoset hQ d.rep_mem, d.qCoset_rep]
      exact hcd
    have hsumI : q + d.rep ∈ I := (qQuotientMk_eq_zero_iff hQ).mp hmk
    exact (mem_addInvSet_of_add_mem (hIV hsumI)).1

/-! ### Proposition 2.9(3): Semifield quotients, counterexample on `ℕ`, and sharp repairs -/

/-- `QQuotient I Q hQ` is a semifield (`IsField`) if and only if `I ≠ ⊤` and every nonzero element
of `QQuotient I Q hQ` is a unit. -/
theorem isField_qQuotient_iff {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S}
    (hQ : IsQIdealWith I Q) :
    IsField (QQuotient I Q hQ) ↔
      I ≠ ⊤ ∧ ∀ c : QQuotient I Q hQ, c ≠ 0 → IsUnit c := by
  constructor
  · intro hF
    refine ⟨hQ.ne_top_of_nontrivial hF.nontrivial, fun c hc0 ↦ ?_⟩
    obtain ⟨b, hb⟩ := hF.mul_inv_cancel hc0
    exact isUnit_iff_exists_inv.mpr ⟨b, hb⟩
  · rintro ⟨hIne, hinv⟩
    have hN : Nontrivial (QQuotient I Q hQ) := nontrivial_qQuotient_of_ne_top hQ hIne
    exact
      { exists_pair_ne := hN.exists_pair_ne
        mul_comm := mul_comm
        mul_inv_cancel := fun hc0 ↦ (hinv _ hc0).exists_right_inv }

/-- Counterexample on `S = ℕ` with `I = Ideal.span {2}` and `Q = {r : ℕ | r < 2}`: `I` is a proper
`Q`-ideal and `QQuotient I Q hQ` (`≅ 𝔽₂`) is a semifield (`IsField`), yet `I` is strictly contained
in the proper semisubtractive ideal `natNeOneIdeal` (`ℕ \ {1}`), so `I` is not maximal in
`SemisubtractiveIdeal ℕ`. -/
theorem nat_qIdeal_two_semifield_not_maximal_semisubtractive :
    let I : Ideal ℕ := Ideal.span ({2} : Set ℕ)
    let Q : Set ℕ := {r : ℕ | r < 2}
    let hQ : IsQIdealWith I Q := isQIdealWith_nat_span_singleton (by decide : 0 < 2)
    I ≠ ⊤ ∧ IsField (QQuotient I Q hQ) ∧
      I < natNeOneIdeal ∧ natNeOneIdeal ≠ ⊤ ∧
      ¬ IsCoatom (⟨I, hQ.isSemisubtractive⟩ : SemisubtractiveIdeal ℕ) := by
  intro I Q hQ
  have hIne : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℕ) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
    omega
  have hF : IsField (QQuotient I Q hQ) := by
    rw [isField_qQuotient_iff hQ]
    refine ⟨hIne, fun c hc0 ↦ ?_⟩
    have hrep_lt : c.rep < 2 := c.rep_mem
    rcases (by omega : c.rep = 0 ∨ c.rep = 1) with hr0 | hr1
    · exfalso
      apply hc0
      rw [← c.qCoset_rep, ← qQuotientMk_qCoset hQ c.rep_mem, hr0, map_zero]
    · have hc1 : c = 1 := by
        rw [← c.qCoset_rep, ← qQuotientMk_qCoset hQ c.rep_mem, hr1, map_one]
      exact hc1 ▸ isUnit_one
  have hIlt : I < natNeOneIdeal := by
    refine lt_of_le_of_ne (fun n hn ↦ ?_) (fun heq ↦ ?_)
    · obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hn
      rw [mem_natNeOneIdeal]
      omega
    · have h3N : (3 : ℕ) ∈ natNeOneIdeal := by rw [mem_natNeOneIdeal]; decide
      have h3 : (3 : ℕ) ∈ I := heq ▸ h3N
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h3
      omega
  have hNne : natNeOneIdeal ≠ ⊤ := by
    intro htop
    have h1 : (1 : ℕ) ∈ natNeOneIdeal := htop ▸ Submodule.mem_top
    exact (mem_natNeOneIdeal.mp h1) rfl
  refine ⟨hIne, hF, hIlt, hNne, fun hco ↦ hNne ?_⟩
  rw [isCoatom_semisubtractiveIdeal_iff] at hco
  exact congrArg SemisubtractiveIdeal.toIdeal
    (hco.2 ⟨natNeOneIdeal, isSemisubtractive_natNeOneIdeal⟩ (toIdeal_lt_toIdeal.mp hIlt))

/-- Sharp repair (a): if `QQuotient I Q hQ` is a semifield (`IsField`), then `I` is proper and
maximal among all proper subtractive ideals of `S`. -/
theorem IsQIdealWith.maximal_isSubtractive_of_isField {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q)
    (hF : IsField (QQuotient I Q hQ)) :
    I ≠ ⊤ ∧ ∀ J : Ideal S, J.IsSubtractive → I < J → J = ⊤ := by
  refine ⟨hQ.ne_top_of_nontrivial hF.nontrivial, fun J hJ hIJ ↦ ?_⟩
  obtain ⟨c, hcJ, hcI⟩ := IsConcreteLE.exists_of_lt hIJ
  have hc0 : qQuotientMk hQ c ≠ 0 := fun h0 ↦ hcI ((qQuotientMk_eq_zero_iff hQ).mp h0)
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel hc0
  obtain ⟨s, rfl⟩ := qQuotientMk_surjective hQ u
  have hcs1 : qQuotientMk hQ (c * s) = qQuotientMk hQ 1 := by
    rw [map_mul, map_one]
    exact hu
  have hrep_eq : hQ.rep (c * s) = hQ.rep 1 := (qQuotientMk_eq_iff_rep_eq hQ).mp hcs1
  obtain ⟨e, heI, hqe⟩ := mem_coset.mp (hQ.mem_coset_rep (c * s))
  obtain ⟨a, haI, hqa⟩ := mem_coset.mp (hQ.mem_coset_rep 1)
  rw [hrep_eq] at hqe
  have hqJ : hQ.rep 1 ∈ J :=
    hJ.mem_of_add_mem (hqe.symm ▸ J.mul_mem_right s hcJ) (hIJ.le heI)
  exact (Ideal.eq_top_iff_one J).mpr (hqa ▸ J.add_mem hqJ (hIJ.le haI))

/-- Sharp repair (b): if `QQuotient I Q hQ` is a semifield (`IsField`) and every element of `I`
admits an additive inverse in `S` (`(I : Set S) ⊆ addInvSet S`), then `I` is a maximal
semisubtractive ideal of `S` (`IsCoatom` in `SemisubtractiveIdeal S`). -/
theorem IsQIdealWith.isCoatom_semisubtractiveIdeal_of_isField_of_subset_addInvSet
    {S : Type*} [CommSemiring S] {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q)
    (hF : IsField (QQuotient I Q hQ)) (hIV : (I : Set S) ⊆ addInvSet S) :
    IsCoatom (⟨I, hQ.isSemisubtractive⟩ : SemisubtractiveIdeal S) := by
  rw [isCoatom_semisubtractiveIdeal_iff]
  refine ⟨fun h ↦ hQ.ne_top_of_nontrivial hF.nontrivial (congrArg SemisubtractiveIdeal.toIdeal h),
    fun B hIB ↦ SemisubtractiveIdeal.ext ?_⟩
  have hIB' : I < B.toIdeal := toIdeal_lt_toIdeal.mpr hIB
  obtain ⟨c, hcB, hcI⟩ := IsConcreteLE.exists_of_lt hIB'
  have hc0 : qQuotientMk hQ c ≠ 0 := fun h0 ↦ hcI ((qQuotientMk_eq_zero_iff hQ).mp h0)
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel hc0
  obtain ⟨s, rfl⟩ := qQuotientMk_surjective hQ u
  have hcs1 : qQuotientMk hQ (c * s) = qQuotientMk hQ 1 := by
    rw [map_mul, map_one]
    exact hu
  have hrep_eq : hQ.rep (c * s) = hQ.rep 1 := (qQuotientMk_eq_iff_rep_eq hQ).mp hcs1
  obtain ⟨e, heI, hqe⟩ := mem_coset.mp (hQ.mem_coset_rep (c * s))
  obtain ⟨a, haI, hqa⟩ := mem_coset.mp (hQ.mem_coset_rep 1)
  rw [hrep_eq] at hqe
  have he1B : e + 1 ∈ B.toIdeal := by
    have heq : e + 1 = c * s + a := by
      calc
        e + 1 = (hQ.rep 1 + a) + e := by rw [hqa, add_comm]
        _ = (hQ.rep 1 + e) + a := by ring
        _ = c * s + a := by rw [hqe]
    rw [heq]
    exact B.toIdeal.add_mem (B.toIdeal.mul_mem_right s hcB) (hIB'.le haI)
  have heV : e ∈ addInvSet S := hIV heI
  have hBss : IsSemisubtractive B.toIdeal := B.isSemisubtractive
  rw [isSemisubtractive_def] at hBss
  have hnegB : addInv heV ∈ B.toIdeal := hBss (add_addInv heV) (hIB'.le heI)
  have h1B : (1 : S) ∈ B.toIdeal := by
    have hcancel : addInv heV + (e + 1) = 1 := by
      rw [← add_assoc, addInv_add heV, zero_add]
    exact hcancel ▸ B.toIdeal.add_mem hnegB he1B
  exact (Ideal.eq_top_iff_one B.toIdeal).mpr h1B

/-! ### Proposition 2.9(4): Quotients `(I + J) / I` — counterexample on `ℕ` and sharp repairs -/

/-- In `ℕ`, the sum `Ideal.span {3} + Ideal.span {2}` of two subtractive `Q`-ideals equals the
non-subtractive semisubtractive ideal `natNeOneIdeal` (`ℕ \ {1}`). -/
theorem nat_span_three_add_span_two :
    Ideal.span ({3} : Set ℕ) + Ideal.span ({2} : Set ℕ) = natNeOneIdeal := by
  rw [Submodule.add_eq_sup]
  refine le_antisymm (sup_le ?_ ?_) (fun n hn ↦ ?_)
  · rw [Ideal.span_singleton_le_iff_mem, mem_natNeOneIdeal]
    decide
  · rw [Ideal.span_singleton_le_iff_mem, mem_natNeOneIdeal]
    decide
  · rw [mem_natNeOneIdeal] at hn
    rcases (by omega : n = 0 ∨ (2 ≤ n ∧ n % 2 = 0) ∨ (3 ≤ n ∧ n % 2 = 1)) with
      rfl | ⟨_, heven⟩ | ⟨hn3, hodd⟩
    · exact Submodule.zero_mem _
    · refine Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨n / 2, ?_⟩)
      have hdiv := Nat.mod_add_div n 2
      omega
    · have h3 : (3 : ℕ) ∈ Ideal.span ({3} : Set ℕ) :=
        Ideal.subset_span (Set.mem_singleton 3)
      have h2 : n - 3 ∈ Ideal.span ({2} : Set ℕ) := by
        refine Ideal.mem_span_singleton.mpr ⟨(n - 3) / 2, ?_⟩
        have hdiv := Nat.mod_add_div (n - 3) 2
        omega
      have hsum : 3 + (n - 3) = n := by omega
      exact hsum ▸ Submodule.add_mem_sup h3 h2

/-- Counterexample on `S = ℕ` with `I = Ideal.span {3}` (`Q = {r : ℕ | r < 3}`) and
`J = Ideal.span {2}`: both `I` and `J` are subtractive (hence semisubtractive) `Q`-ideals of `ℕ`,
yet `qQuotientSet hQ (I + J)` is not the underlying set of any ideal of `QQuotient I Q hQ`. -/
theorem nat_qIdeal_three_add_two_qQuotientSet_not_ideal :
    let I : Ideal ℕ := Ideal.span ({3} : Set ℕ)
    let Q : Set ℕ := {r : ℕ | r < 3}
    let hQ : IsQIdealWith I Q := isQIdealWith_nat_span_singleton (by decide : 0 < 3)
    let J : Ideal ℕ := Ideal.span ({2} : Set ℕ)
    IsSemisubtractive I ∧ IsSemisubtractive J ∧
      ¬ ∃ C : Ideal (QQuotient I Q hQ),
        (C : Set (QQuotient I Q hQ)) = qQuotientSet hQ (I + J) := by
  intro I Q hQ J
  refine ⟨hQ.isSemisubtractive,
    (isQIdealWith_nat_span_singleton (by decide : 0 < 2)).isSemisubtractive, ?_⟩
  rw [nat_span_three_add_span_two]
  exact nat_qIdeal_three_qQuotientSet_not_ideal.2.2.2

/-- Sharp repair (a): when `I + J` is subtractive, `(I + J) / I` coincides with
`Ideal.map (qQuotientMk hQ) (I + J)`, which is subtractive and semisubtractive in
`QQuotient I Q hQ`. -/
theorem qQuotientSet_add_eq_map_of_isSubtractive {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) {J : Ideal S}
    (hIJ : (I + J).IsSubtractive) :
    (Ideal.map (qQuotientMk hQ) (I + J) : Set (QQuotient I Q hQ)) = qQuotientSet hQ (I + J) ∧
      (Ideal.map (qQuotientMk hQ) (I + J)).IsSubtractive ∧
      IsSemisubtractive (Ideal.map (qQuotientMk hQ) (I + J)) :=
  qQuotientSet_eq_map_and_isSubtractive_of_isSubtractive hQ
    (Submodule.add_eq_sup I J ▸ le_sup_left) hIJ

/-- Sharp repair (b): if `J` is semisubtractive, `I + J` is `I`-saturated on `Q`, and quotient
additive inverses on `Q ∩ (I + J)` lift to `addInvSet S`, then `(I + J) / I` coincides with
`Ideal.map (qQuotientMk hQ) (I + J)` and is semisubtractive in `QQuotient I Q hQ`. -/
theorem qQuotientSet_add_isSemisubtractive_of_saturated {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) {J : Ideal S}
    (hJ : IsSemisubtractive J)
    (hsat : ∀ q ∈ Q, ∀ i ∈ I, q + i ∈ I + J → q ∈ I + J)
    (hV : ∀ (q : S) (hq : q ∈ Q), q ∈ I + J →
      qCoset hQ q hq ∈ addInvSet (QQuotient I Q hQ) → q ∈ addInvSet S) :
    (Ideal.map (qQuotientMk hQ) (I + J) : Set (QQuotient I Q hQ)) = qQuotientSet hQ (I + J) ∧
      IsSemisubtractive (Ideal.map (qQuotientMk hQ) (I + J)) :=
  qQuotientSet_isSemisubtractive_of_saturated hQ (hQ.isSemisubtractive.add hJ) hsat hV

/-- Sharp repair (c): if `J` is semisubtractive and `(I : Set S) ⊆ addInvSet S`, then `(I + J) / I`
coincides with `Ideal.map (qQuotientMk hQ) (I + J)` and is semisubtractive in `QQuotient I Q hQ`
(`SSI.tex:306–308`, Proposition 2.9(4)). -/
theorem qQuotientSet_add_isSemisubtractive_of_subset_addInvSet {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) {J : Ideal S}
    (hJ : IsSemisubtractive J) (hIV : (I : Set S) ⊆ addInvSet S) :
    (Ideal.map (qQuotientMk hQ) (I + J) : Set (QQuotient I Q hQ)) = qQuotientSet hQ (I + J) ∧
      IsSemisubtractive (Ideal.map (qQuotientMk hQ) (I + J)) :=
  qQuotientSet_isSemisubtractive_of_subset_addInvSet hQ
    (Submodule.add_eq_sup I J ▸ le_sup_left) (hQ.isSemisubtractive.add hJ) hIV

/-! ### Proposition 2.9(5): Prime ideals under `P ↦ P / I` — counterexamples and sharp repairs -/

/-- Auxiliary ideal `{n : ℕ | n ≠ 1 ∧ n ≠ 3}` (`= {0, 2} ∪ {n : ℕ | 4 ≤ n}`) of `ℕ`. -/
def natNeOneThreeIdeal : Ideal ℕ where
  carrier := {n : ℕ | n ≠ 1 ∧ n ≠ 3}
  add_mem' := by
    intro a b ⟨ha1, ha3⟩ ⟨hb1, hb3⟩
    change a + b ≠ 1 ∧ a + b ≠ 3
    omega
  zero_mem' := by decide
  smul_mem' := by
    intro r a ⟨ha1, ha3⟩
    change r * a ≠ 1 ∧ r * a ≠ 3
    rcases (by omega : a = 0 ∨ a = 2 ∨ 4 ≤ a) with rfl | rfl | ha4
    · simp
    · omega
    · rcases r with _ | r
      · simp
      · have hle : 4 ≤ (r + 1) * a :=
          le_trans (by decide : 4 ≤ 1 * 4) (Nat.mul_le_mul (by omega) ha4)
        omega

/-- Membership characterization for `natNeOneThreeIdeal`. -/
@[simp]
theorem mem_natNeOneThreeIdeal {n : ℕ} :
    n ∈ natNeOneThreeIdeal ↔ n ≠ 1 ∧ n ≠ 3 :=
  Iff.rfl

/-- Backward-direction counterexample on `S = ℕ` with `I = Ideal.span {2}`, `Q = {r : ℕ | r < 2}`,
and `P = natNeOneThreeIdeal` (`{0, 2} ∪ {n | 4 ≤ n}`): `I ≤ P`, `P` is semisubtractive, and
`qQuotientSet hQ P` equals the prime zero ideal `⊥` of `QQuotient I Q hQ`, yet `P` is not prime in
`ℕ` (`3 * 3 = 9 ∈ P` while `3 ∉ P`). -/
theorem nat_qIdeal_two_qQuotientSet_prime_not_isPrime :
    let I : Ideal ℕ := Ideal.span ({2} : Set ℕ)
    let Q : Set ℕ := {r : ℕ | r < 2}
    let hQ : IsQIdealWith I Q := isQIdealWith_nat_span_singleton (by decide : 0 < 2)
    I ≤ natNeOneThreeIdeal ∧ IsSemisubtractive natNeOneThreeIdeal ∧
      qQuotientSet hQ natNeOneThreeIdeal = ((⊥ : Ideal (QQuotient I Q hQ)) : Set _) ∧
      (⊥ : Ideal (QQuotient I Q hQ)).IsPrime ∧ ¬ natNeOneThreeIdeal.IsPrime := by
  intro I Q hQ
  have hIP : I ≤ natNeOneThreeIdeal := by
    intro n hn
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp hn
    rw [mem_natNeOneThreeIdeal]
    omega
  have hPss : IsSemisubtractive natNeOneThreeIdeal := by
    rw [isSemisubtractive_def]
    intro x y hxy _
    rw [mem_natNeOneThreeIdeal]
    omega
  have hset : qQuotientSet hQ natNeOneThreeIdeal = ((⊥ : Ideal (QQuotient I Q hQ)) : Set _) := by
    ext c
    rw [mem_qQuotientSet_iff_rep_mem, SetLike.mem_coe, Submodule.mem_bot]
    have hlt : c.rep < 2 := c.rep_mem
    constructor
    · intro hmem
      rw [mem_natNeOneThreeIdeal] at hmem
      have hr0 : c.rep = 0 := by omega
      rw [← c.qCoset_rep, ← qQuotientMk_qCoset hQ c.rep_mem, hr0, map_zero]
    · rintro rfl
      have hr0 : (0 : QQuotient I Q hQ).rep = 0 := by
        change (qCoset hQ (hQ.rep 0) _).rep = 0
        rw [QQuotient.rep_qCoset, nat_span_rep_eq_mod (by decide : 0 < 2)]
      rw [hr0, mem_natNeOneThreeIdeal]
      decide
  have hbotPrime : (⊥ : Ideal (QQuotient I Q hQ)).IsPrime := by
    have hF := nat_qIdeal_two_semifield_not_maximal_semisubtractive.2.1
    have : Nontrivial (QQuotient I Q hQ) := hF.nontrivial
    have : IsDomain (QQuotient I Q hQ) := hF.isDomain
    exact ⟨bot_ne_top, fun {a b} hab ↦ by
      rw [Submodule.mem_bot] at hab ⊢
      exact mul_eq_zero.mp hab⟩
  refine ⟨hIP, hPss, hset, hbotPrime, fun hPrime ↦ ?_⟩
  have h9 : (3 : ℕ) * 3 ∈ natNeOneThreeIdeal := by
    rw [mem_natNeOneThreeIdeal]
    decide
  rcases hPrime.mem_or_mem h9 with h3 | h3 <;>
    exact (mem_natNeOneThreeIdeal.mp h3).2 rfl

/-- Forward-direction counterexample on `S = ℕ` with `I = Ideal.span {3}`, `Q = {r : ℕ | r < 3}`,
and `P = natNeOneIdeal` (`ℕ \ {1}`): `I ≤ P` and `P` is a prime (hence semisubtractive) ideal of
`ℕ`, yet `qQuotientSet hQ P` is not an ideal of `QQuotient I Q hQ` (and
`Ideal.map (qQuotientMk hQ) P = ⊤` is not prime). -/
theorem nat_qIdeal_three_isPrime_qQuotientSet_not_ideal :
    let I : Ideal ℕ := Ideal.span ({3} : Set ℕ)
    let Q : Set ℕ := {r : ℕ | r < 3}
    let hQ : IsQIdealWith I Q := isQIdealWith_nat_span_singleton (by decide : 0 < 3)
    I ≤ natNeOneIdeal ∧ natNeOneIdeal.IsPrime ∧
      ¬ ∃ C : Ideal (QQuotient I Q hQ),
        (C : Set (QQuotient I Q hQ)) = qQuotientSet hQ natNeOneIdeal := by
  intro I Q hQ
  have hPrime : natNeOneIdeal.IsPrime := by
    refine ⟨nat_qIdeal_two_semifield_not_maximal_semisubtractive.2.2.2.1, fun {a b} hab ↦ ?_⟩
    rw [mem_natNeOneIdeal, mem_natNeOneIdeal]
    rw [mem_natNeOneIdeal] at hab
    by_contra h1
    push Not at h1
    rw [h1.1, h1.2] at hab
    exact hab rfl
  exact ⟨nat_qIdeal_three_qQuotientSet_not_ideal.1, hPrime,
    nat_qIdeal_three_qQuotientSet_not_ideal.2.2.2⟩

/-- Sharp repair under `I`-saturation: if `I ≤ P` and `P` is `I`-saturated on `Q` (`q ∈ Q`,
`i ∈ I`, `q + i ∈ P` imply `q ∈ P`), then `qQuotientSet hQ P` coincides with
`Ideal.map (qQuotientMk hQ) P`, and `P` is prime in `S` if and only if
`Ideal.map (qQuotientMk hQ) P` is prime in `QQuotient I Q hQ`. -/
theorem isPrime_iff_map_qQuotientMk_isPrime_of_saturated {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) {P : Ideal S}
    (hIP : I ≤ P) (hsat : ∀ q ∈ Q, ∀ i ∈ I, q + i ∈ P → q ∈ P) :
    (Ideal.map (qQuotientMk hQ) P : Set (QQuotient I Q hQ)) = qQuotientSet hQ P ∧
      (P.IsPrime ↔ (Ideal.map (qQuotientMk hQ) P).IsPrime) := by
  have hset := qQuotientSet_eq_map_of_saturated hQ hsat
  have hcomap := comap_map_qQuotientMk_eq_of_saturated hQ hIP hsat
  refine ⟨hset, ?_⟩
  constructor
  · intro hP
    refine ⟨fun htop ↦ hP.ne_top ?_, fun {c₁ c₂} hc₁₂ ↦ ?_⟩
    · rw [← hcomap, htop]
      exact rfl
    · obtain ⟨a, rfl⟩ := qQuotientMk_surjective hQ c₁
      obtain ⟨b, rfl⟩ := qQuotientMk_surjective hQ c₂
      have hab : a * b ∈ P := by
        rw [← hcomap, Ideal.mem_comap, map_mul]
        exact hc₁₂
      rcases hP.mem_or_mem hab with ha | hb
      · exact Or.inl (Ideal.mem_map_of_mem (qQuotientMk hQ) ha)
      · exact Or.inr (Ideal.mem_map_of_mem (qQuotientMk hQ) hb)
  · intro hM
    rw [← hcomap]
    exact hM.comap (qQuotientMk hQ)

/-- Sharp repair under subtractivity: if `I ≤ P` and `P` is subtractive, then `qQuotientSet hQ P`
coincides with `Ideal.map (qQuotientMk hQ) P`, and `P` is prime in `S` if and only if
`Ideal.map (qQuotientMk hQ) P` is prime in `QQuotient I Q hQ`. -/
theorem isPrime_iff_map_qQuotientMk_isPrime_of_isSubtractive {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) {P : Ideal S}
    (hIP : I ≤ P) (hP : P.IsSubtractive) :
    (Ideal.map (qQuotientMk hQ) P : Set (QQuotient I Q hQ)) = qQuotientSet hQ P ∧
      (P.IsPrime ↔ (Ideal.map (qQuotientMk hQ) P).IsPrime) :=
  isPrime_iff_map_qQuotientMk_isPrime_of_saturated hQ hIP
    (fun _ _ _ hi hqi ↦ hP.mem_of_add_mem hqi (hIP hi))

/-- Sharp repair when `(I : Set S) ⊆ addInvSet S`: if `I ≤ P`, `P` is semisubtractive, and every
element of `I` admits an additive inverse in `S`, then `qQuotientSet hQ P` coincides with
`Ideal.map (qQuotientMk hQ) P`, and `P` is prime in `S` if and only if
`Ideal.map (qQuotientMk hQ) P` is prime in `QQuotient I Q hQ`. -/
theorem isPrime_iff_map_qQuotientMk_isPrime_of_subset_addInvSet {S : Type*} [CommSemiring S]
    {I : Ideal S} {Q : Set S} (hQ : IsQIdealWith I Q) {P : Ideal S}
    (hIP : I ≤ P) (hP : IsSemisubtractive P) (hIV : (I : Set S) ⊆ addInvSet S) :
    (Ideal.map (qQuotientMk hQ) P : Set (QQuotient I Q hQ)) = qQuotientSet hQ P ∧
      (P.IsPrime ↔ (Ideal.map (qQuotientMk hQ) P).IsPrime) := by
  rw [isSemisubtractive_def] at hP
  refine isPrime_iff_map_qQuotientMk_isPrime_of_saturated hQ hIP (fun q _ i hi hqi ↦ ?_)
  have hiV : i ∈ addInvSet S := hIV hi
  have hnegP : addInv hiV ∈ P := hP (add_addInv hiV) (hIP hi)
  have hcancel : (q + i) + addInv hiV = q := by
    rw [add_assoc, add_addInv hiV, add_zero]
  exact hcancel ▸ P.add_mem hqi hnegP

end Papers.arxiv_2409_16192
