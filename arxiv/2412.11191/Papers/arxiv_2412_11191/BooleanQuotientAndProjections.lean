module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Piotr Koszmider,
   "Products of C*-algebras that do not embed into the Calkin algebra", arXiv:2412.11191,
   https://arxiv.org/abs/2412.11191, DOI: https://doi.org/10.4064/fm250516-22-9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.Homogeneous
public import PaperLib.Order.BooleanAlgebra.Quotient
public import Papers.arxiv_2412_11191.CalkinOperators
public import Papers.arxiv_2412_11191.CStarProducts

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Quotient Boolean Algebras $\wp(\mathbb{N}) / \mathcal{I}$, Continuum Orthogonal Projections,
and the Literal Modulus-Squared Counterexample

Reusable Boolean-quotient, projection-family, and counterexample infrastructure for
Damian Głodkowski and Piotr Koszmider, *Products of C*-algebras that do not embed into the Calkin
algebra* (`arXiv:2412.11191`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_11191.exists_pairwiseDisjoint_notMem_of_infinite_booleanQuotient` and
  `Papers.arxiv_2412_11191.infinite_booleanQuotient_bot`: extraction of pairwise disjoint
  subsets outside $\mathcal{I}$ when `I.BooleanQuotient` is infinite, and infinitude for the
  bottom ideal $\{\emptyset\}$ (alongside upstream `Order.Ideal.BooleanQuotient`,
  `Order.Ideal.finiteIdeal`, and `BooleanAlgebra.infinite_pomegaFin`).
- `Papers.arxiv_2412_11191.HasContinuumOrthogonalProjections`,
  `Papers.arxiv_2412_11191.HasContinuumOrthogonalProjections.exists_indexed_nonzero`,
  `Papers.arxiv_2412_11191.hasContinuumOrthogonalProjections_of_indexed_nonzero`,
  `Papers.arxiv_2412_11191.hasContinuumOrthogonalProjections_c0Continuum`, and
  `Papers.arxiv_2412_11191.hasContinuumOrthogonalProjections_calkin`.
- `Papers.arxiv_2412_11191.literalFinOneSqrtRat` and
  `Papers.arxiv_2412_11191.not_countable_literalFinOneSqrtRat`.

## Source correspondence

- Theorem 1, Theorem 28, Corollary 29, and Corollary 31:
  `exists_pairwiseDisjoint_notMem_of_infinite_booleanQuotient`, `infinite_booleanQuotient_bot`,
  `HasContinuumOrthogonalProjections`, together with upstream `Order.Ideal.BooleanQuotient` and
  `BooleanAlgebra.infinite_pomegaFin`.
- Definition 5: `literalFinOneSqrtRat` and `not_countable_literalFinOneSqrtRat` (see
  `Papers/arxiv_2412_11191/README.md#formalization-notes` for the complex-phase countability note
  and the repaired `FinOneSqrtRat` in `CalkinOperators.lean`).
-/

public section

open Set
open scoped symmDiff

namespace Papers.arxiv_2412_11191

/-! ### 1. Quotient Boolean Algebra $\wp(\mathbb{N}) / \mathcal{I}$ and Disjoint Extraction -/

section BooleanQuotient

private lemma biUnion_finset_mem_ideal {α : Type*} (I : Order.Ideal (Set ℕ)) (F : Finset α)
    (f : α → Set ℕ) (hf : ∀ a ∈ F, f a ∈ I) : (⋃ a ∈ F, f a) ∈ I := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using I.bot_mem
  | @insert b F hb ih =>
      rw [Finset.set_biUnion_insert]
      exact I.sup_mem (hf b (Finset.mem_insert_self b F))
        (ih fun a ha ↦ hf a (Finset.mem_insert_of_mem ha))

/-! #### Infinite Boolean Algebra Cellularity Helper -/

private def InfBelow {α : Type*} [BooleanAlgebra α] (u : α) : Prop :=
  Infinite (Set.Iic u)

private lemma infBelow_top {α : Type*} [BooleanAlgebra α] [Infinite α] :
    InfBelow (⊤ : α) :=
  Infinite.of_injective (fun x : α ↦ (⟨x, le_top⟩ : Set.Iic (⊤ : α))) fun _ _ h ↦
    congrArg Subtype.val h

private lemma infBelow_or_infBelow_sdiff {α : Type*} [BooleanAlgebra α] {u z : α}
    (hu : InfBelow u) (hzu : z ≤ u) : InfBelow z ∨ InfBelow (u \ z) := by
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨hz_fin, hsz_fin⟩
  rw [InfBelow, not_infinite_iff_finite] at hz_fin hsz_fin
  let splitMap : Set.Iic u → Set.Iic z × Set.Iic (u \ z) :=
    fun x ↦ (⟨x.1 ⊓ z, inf_le_right⟩, ⟨x.1 ⊓ (u \ z), inf_le_right⟩)
  have hinj : Function.Injective splitMap := by
    intro x y hxy
    have h1 : x.1 ⊓ z = y.1 ⊓ z := congrArg (fun p ↦ p.1.1) hxy
    have h2 : x.1 ⊓ (u \ z) = y.1 ⊓ (u \ z) := congrArg (fun p ↦ p.2.1) hxy
    ext
    have hjoin : z ⊔ u \ z = u := sup_sdiff_cancel_right hzu
    calc x.1 = x.1 ⊓ u := (inf_eq_left.mpr x.2).symm
      _ = x.1 ⊓ (z ⊔ u \ z) := by rw [hjoin]
      _ = (x.1 ⊓ z) ⊔ (x.1 ⊓ (u \ z)) := inf_sup_left _ _ _
      _ = (y.1 ⊓ z) ⊔ (y.1 ⊓ (u \ z)) := by rw [h1, h2]
      _ = y.1 ⊓ (z ⊔ u \ z) := (inf_sup_left _ _ _).symm
      _ = y.1 ⊓ u := by rw [hjoin]
      _ = y.1 := inf_eq_left.mpr y.2
  have hfin : Finite (Set.Iic u) := Finite.of_injective splitMap hinj
  exact hu.false

private lemma exists_ne_bot_infBelow_sdiff {α : Type*} [BooleanAlgebra α] {u : α}
    (hu : InfBelow u) : ∃ a : α, a ≤ u ∧ a ≠ ⊥ ∧ InfBelow (u \ a) := by
  let _ : Infinite (Set.Iic u) := hu
  have hfin : ({(⟨⊥, bot_le⟩ : Set.Iic u), ⟨u, le_rfl⟩} : Set (Set.Iic u)).Finite :=
    (Set.finite_singleton _).insert _
  obtain ⟨⟨z, hzu⟩, hz_not_mem⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or, true_and] at hz_not_mem
  have hz_ne_bot : z ≠ ⊥ := fun h ↦ hz_not_mem.1 (Subtype.ext h)
  have hz_ne_u : z ≠ u := fun h ↦ hz_not_mem.2 (Subtype.ext h)
  have huz_ne_bot : u \ z ≠ ⊥ :=
    sdiff_eq_bot_iff.not.mpr fun huz ↦ hz_ne_u (le_antisymm hzu huz)
  rcases infBelow_or_infBelow_sdiff hu hzu with hinf_z | hinf_uz
  · refine ⟨u \ z, sdiff_le, huz_ne_bot, ?_⟩
    rwa [sdiff_sdiff_eq_self hzu]
  · exact ⟨z, hzu, hz_ne_bot, hinf_uz⟩

private lemma exists_pairwiseDisjoint_ne_bot_of_infinite {α : Type*} [BooleanAlgebra α]
    [Infinite α] :
    ∃ a : ℕ → α, Pairwise (fun i j ↦ Disjoint (a i) (a j)) ∧ ∀ m, a m ≠ ⊥ := by
  classical
  let peel : {u : α // InfBelow u} → α := fun u ↦ (exists_ne_bot_infBelow_sdiff u.2).choose
  have hpeel_le : ∀ u, peel u ≤ u.1 := fun u ↦ (exists_ne_bot_infBelow_sdiff u.2).choose_spec.1
  have hpeel_ne_bot : ∀ u, peel u ≠ ⊥ :=
    fun u ↦ (exists_ne_bot_infBelow_sdiff u.2).choose_spec.2.1
  have hpeel_inf : ∀ u, InfBelow (u.1 \ peel u) :=
    fun u ↦ (exists_ne_bot_infBelow_sdiff u.2).choose_spec.2.2
  let rem : ℕ → {u : α // InfBelow u} :=
    Nat.rec ⟨⊤, infBelow_top⟩ fun _ u ↦ ⟨u.1 \ peel u, hpeel_inf u⟩
  have hrem_antitone : Antitone (fun m ↦ (rem m).1) := antitone_nat_of_succ_le fun _ ↦ sdiff_le
  let a : ℕ → α := fun m ↦ peel (rem m)
  have hdisj_lt : ∀ {i j : ℕ}, i < j → Disjoint (a i) (a j) := by
    intro i j hij
    have hj_le : a j ≤ (rem i).1 \ a i := (hpeel_le (rem j)).trans (hrem_antitone hij)
    exact disjoint_iff_inf_le.mpr ((inf_le_inf_left (a i) hj_le).trans_eq inf_sdiff_self_right)
  refine ⟨a, fun i j hij ↦ ?_, fun m ↦ hpeel_ne_bot (rem m)⟩
  exact (lt_or_gt_of_ne hij).elim hdisj_lt fun hgt ↦ (hdisj_lt hgt).symm

/-- If the quotient Boolean algebra $\wp(\mathbb{N}) / \mathcal{I}$ is infinite, then there exists
a sequence of pairwise disjoint subsets of $\mathbb{N}$ none of which belongs to $\mathcal{I}$. -/
theorem exists_pairwiseDisjoint_notMem_of_infinite_booleanQuotient
    (I : Order.Ideal (Set ℕ)) [Infinite I.BooleanQuotient] :
    ∃ B : ℕ → Set ℕ, Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧ ∀ m, B m ∉ I := by
  obtain ⟨a, ha_disj, ha_ne_bot⟩ :=
    exists_pairwiseDisjoint_ne_bot_of_infinite (α := I.BooleanQuotient)
  let S₀ : ℕ → Set ℕ := fun m ↦ (I.mkBooleanQuotient_surjective (a m)).choose
  have hmk : ∀ m, I.mkBooleanQuotient (S₀ m) = a m :=
    fun m ↦ (I.mkBooleanQuotient_surjective (a m)).choose_spec
  have hS₀_not_mem : ∀ m, S₀ m ∉ I := fun m hm ↦
    ha_ne_bot m (by rw [← hmk m, Order.Ideal.mkBooleanQuotient_eq_bot_iff]; exact hm)
  have hS₀_inter_mem : ∀ {i j : ℕ}, i ≠ j → S₀ i ∩ S₀ j ∈ I := by
    intro i j hij
    rw [← Order.Ideal.mkBooleanQuotient_eq_bot_iff]
    rw [map_inf, hmk, hmk]
    exact (ha_disj hij).eq_bot
  let B : ℕ → Set ℕ := fun m ↦ S₀ m \ ⋃ k ∈ Finset.range m, S₀ k
  have hB_disj_lt : ∀ {i j : ℕ}, i < j → Disjoint (B i) (B j) := fun hij ↦
    Set.disjoint_left.mpr fun _ hxi hxj ↦
      hxj.2 (Set.mem_biUnion (Finset.mem_range.mpr hij) hxi.1)
  refine ⟨B, fun i j hij ↦ ?_, fun m hm ↦ ?_⟩
  · exact (lt_or_gt_of_ne hij).elim hB_disj_lt fun hgt ↦ (hB_disj_lt hgt).symm
  · have hinter_union : (⋃ k ∈ Finset.range m, S₀ m ∩ S₀ k) ∈ I :=
      biUnion_finset_mem_ideal I (Finset.range m) (fun k ↦ S₀ m ∩ S₀ k) fun k hk ↦
        hS₀_inter_mem (ne_of_gt (Finset.mem_range.mp hk))
    have hsub : S₀ m ⊆ B m ∪ ⋃ k ∈ Finset.range m, S₀ m ∩ S₀ k := by
      intro x hx
      by_cases hmem : x ∈ ⋃ k ∈ Finset.range m, S₀ k
      · obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp hmem
        exact Or.inr (Set.mem_biUnion hk ⟨hx, hxk⟩)
      · exact Or.inl ⟨hx, hmem⟩
    exact hS₀_not_mem m (I.lower hsub (I.sup_mem hm hinter_union))

/-- The quotient Boolean algebra $\wp(\mathbb{N}) / \{\emptyset\}$ modulo the bottom ideal is
infinite. -/
theorem infinite_booleanQuotient_bot :
    Infinite (⊥ : Order.Ideal (Set ℕ)).BooleanQuotient := by
  refine Infinite.of_injective
    (fun k : ℕ ↦ (⊥ : Order.Ideal (Set ℕ)).mkBooleanQuotient {k}) ?_
  intro j k hjk
  by_contra hne
  rw [Order.Ideal.mkBooleanQuotient_eq_iff] at hjk
  have hmem_prin : ({j} : Set ℕ) ∆ {k} ∈ Order.Ideal.principal (∅ : Set ℕ) :=
    (bot_le : (⊥ : Order.Ideal (Set ℕ)) ≤ Order.Ideal.principal (∅ : Set ℕ)) hjk
  have hsub : ({j} : Set ℕ) ∆ {k} ⊆ ∅ := Order.Ideal.mem_principal.mp hmem_prin
  exact Set.notMem_empty j (hsub (by simp [Set.mem_symmDiff, hne]))

end BooleanQuotient

/-! ### 2. Continuum-Sized Pairwise Orthogonal Projection Families -/

section ContinuumOrthogonalProjections

universe u

/-- Predicate asserting that a $*$-algebra `A` admits a pairwise orthogonal family of star
projections of cardinality $2^{\aleph_0}$. -/
def HasContinuumOrthogonalProjections (A : Type u) [Zero A] [Mul A] [Star A] : Prop :=
  ∃ P : Set A, Cardinal.mk P = Cardinal.continuum.{u} ∧
    (∀ p ∈ P, IsStarProjection p) ∧ P.Pairwise (fun p q ↦ p * q = 0)

/-- Definitional unfolding of `HasContinuumOrthogonalProjections`. -/
theorem hasContinuumOrthogonalProjections_def (A : Type u) [Zero A] [Mul A] [Star A] :
    HasContinuumOrthogonalProjections A =
      (∃ P : Set A, Cardinal.mk P = Cardinal.continuum.{u} ∧
        (∀ p ∈ P, IsStarProjection p) ∧ P.Pairwise (fun p q ↦ p * q = 0)) := by rfl

/-- Characterization of `HasContinuumOrthogonalProjections`. -/
@[simp, grind =]
theorem hasContinuumOrthogonalProjections_iff {A : Type u} [Zero A] [Mul A] [Star A] :
    HasContinuumOrthogonalProjections A ↔
      ∃ P : Set A, Cardinal.mk P = Cardinal.continuum.{u} ∧
        (∀ p ∈ P, IsStarProjection p) ∧ P.Pairwise (fun p q ↦ p * q = 0) := by rfl

private lemma cardinal_mk_diff_singleton_zero {A : Type u} [Zero A] {P : Set A}
    (hcard : Cardinal.mk P = Cardinal.continuum.{u}) :
    Cardinal.mk (P \ {0} : Set A) = Cardinal.continuum.{u} := by
  by_cases h0 : (0 : A) ∈ P
  · have hins : insert (0 : A) (P \ {0}) = P := Set.insert_sdiff_self_of_mem h0
    have hnot : (0 : A) ∉ P \ {0} := fun h ↦ h.2 rfl
    have hsum : Cardinal.mk P = Cardinal.mk (P \ {0} : Set A) + 1 := by
      calc Cardinal.mk P
          = Cardinal.mk (insert (0 : A) (P \ {0}) : Set A) := by rw [hins]
        _ = Cardinal.mk (P \ {0} : Set A) + 1 := Cardinal.mk_insert hnot
    have hinf : Cardinal.aleph0.{u} ≤ Cardinal.mk (P \ {0} : Set A) := by
      by_contra hlt
      have hlt' : Cardinal.mk (P \ {0} : Set A) + 1 < Cardinal.aleph0.{u} :=
        Cardinal.add_lt_aleph0 (not_le.mp hlt) Cardinal.natCast_lt_aleph0
      rw [← hsum, hcard] at hlt'
      exact not_le_of_gt hlt' Cardinal.aleph0_le_continuum
    rw [Cardinal.add_one_of_aleph0_le hinf] at hsum
    exact hsum.symm.trans hcard
  · rw [Set.sdiff_singleton_eq_self h0, hcard]

/-- From `HasContinuumOrthogonalProjections A`, one can extract an injective family of nonzero
pairwise orthogonal star projections indexed by `Cardinal.continuum.{0}.out`. -/
theorem HasContinuumOrthogonalProjections.exists_indexed_nonzero
    {A : Type u} [Zero A] [Mul A] [Star A] (h : HasContinuumOrthogonalProjections A) :
    ∃ p : Cardinal.continuum.{0}.out → A,
      Function.Injective p ∧
      (∀ α, IsStarProjection (p α)) ∧
      (∀ α β, α ≠ β → p α * p β = 0) ∧
      (∀ α, p α ≠ 0) := by
  rcases h with ⟨P, hcard, hproj, horth⟩
  let P' : Set A := P \ {0}
  have hcard' : Cardinal.mk P' = Cardinal.continuum.{u} :=
    cardinal_mk_diff_singleton_zero hcard
  have hlift :
      Cardinal.lift.{u, 0} (Cardinal.mk Cardinal.continuum.{0}.out) =
        Cardinal.lift.{0, u} (Cardinal.mk P') := by
    simp [hcard']
  obtain ⟨e⟩ := Cardinal.lift_mk_eq.mp hlift
  refine ⟨fun α ↦ (e α).1, Subtype.val_injective.comp e.injective,
    fun α ↦ hproj _ (e α).2.1, fun α β hab ↦ ?_, fun α ↦ (e α).2.2⟩
  exact horth (e α).2.1 (e β).2.1 (Subtype.val_injective.ne (e.injective.ne hab))

/-- Any family of nonzero pairwise orthogonal star projections indexed by
`Cardinal.continuum.{0}.out` is injective and witnesses
`HasContinuumOrthogonalProjections A`. -/
theorem hasContinuumOrthogonalProjections_of_indexed_nonzero
    {A : Type u} [Zero A] [Mul A] [Star A]
    (p : Cardinal.continuum.{0}.out → A)
    (hp : ∀ α, IsStarProjection (p α))
    (horth : ∀ α β, α ≠ β → p α * p β = 0)
    (hne : ∀ α, p α ≠ 0) :
    HasContinuumOrthogonalProjections A := by
  have hinj : Function.Injective p := by
    intro α β heq
    by_contra hab
    have h0 : p α = 0 := by
      calc p α = p α * p α := (hp α).isIdempotentElem.eq.symm
        _ = p α * p β := by rw [heq]
        _ = 0 := horth α β hab
    exact hne α h0
  refine ⟨Set.range p, ?_, ?_, ?_⟩
  · have hlift :
        Cardinal.lift.{0, u} (Cardinal.mk (Set.range p)) =
          Cardinal.lift.{u, 0} (Cardinal.mk Cardinal.continuum.{0}.out) :=
      Cardinal.lift_mk_eq.mpr ⟨(Equiv.ofInjective p hinj).symm⟩
    simpa using hlift
  · rintro _ ⟨α, rfl⟩; exact hp α
  · rintro _ ⟨α, rfl⟩ _ ⟨β, rfl⟩ hne_val
    exact horth α β fun h ↦ hne_val (congrArg p h)

/-- `HasContinuumOrthogonalProjections` transfers along injective non-unital $*$-algebra
homomorphisms. -/
theorem HasContinuumOrthogonalProjections.of_injective_nonUnitalStarAlgHom
    {A : Type u} {B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (hA : HasContinuumOrthogonalProjections A) (φ : A →⋆ₙₐ[ℂ] B)
    (hφ : Function.Injective φ) :
    HasContinuumOrthogonalProjections B := by
  obtain ⟨p, _, hp, horth, hne⟩ := hA.exists_indexed_nonzero
  refine hasContinuumOrthogonalProjections_of_indexed_nonzero (fun α ↦ φ (p α))
    (fun α ↦ isStarProjection_map φ (hp α))
    (fun α β hab ↦ by rw [← map_mul, horth α β hab, map_zero])
    (fun α h0 ↦ hne α (hφ (h0.trans (map_zero φ).symm)))

/-- The commutative $C^*$-algebra $c_0(2^{\aleph_0})$ admits a pairwise orthogonal family of star
projections of cardinality $2^{\aleph_0}$. -/
theorem hasContinuumOrthogonalProjections_c0Continuum :
    HasContinuumOrthogonalProjections (c0 Cardinal.continuum.{0}.out) :=
  hasContinuumOrthogonalProjections_of_indexed_nonzero c0Proj isStarProjection_c0Proj
    (fun _ _ hab ↦ c0Proj_mul_c0Proj hab) fun α h0 ↦ by
      have hnorm := norm_c0Proj α
      simp [h0] at hnorm

/-- The Calkin algebra $\mathcal{Q}(\ell_2)$ admits a pairwise orthogonal family of star
projections of cardinality $2^{\aleph_0}$. -/
theorem hasContinuumOrthogonalProjections_calkin :
    HasContinuumOrthogonalProjections (ContinuousLinearMap.CalkinAlgebra ℂ L2) := by
  obtain ⟨φ, hφ⟩ := exists_emb_c0Continuum_calkin
  exact hasContinuumOrthogonalProjections_c0Continuum.of_injective_nonUnitalStarAlgHom φ hφ

end ContinuumOrthogonalProjections

/-! ### 3. Literal Modulus-Squared Set and Uncountability Counterexample -/

section LiteralFinOneSqrtRat

/-- The literal subset of complex $\ell_2$ cut out by unit norm, finite support, and rational
coordinate moduli squared $|v(n)|^2 \in \mathbb{Q}$. -/
def literalFinOneSqrtRat : Set L2 :=
  {v : L2 | ‖v‖ = 1 ∧
    (∀ n : ℕ, ‖v n‖ ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ)) ∧
    {n : ℕ | v n ≠ 0}.Finite}

/-- Definitional unfolding of `literalFinOneSqrtRat`. -/
theorem literalFinOneSqrtRat_def :
    literalFinOneSqrtRat =
      {v : L2 | ‖v‖ = 1 ∧
        (∀ n : ℕ, ‖v n‖ ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ)) ∧
        {n : ℕ | v n ≠ 0}.Finite} := by rfl

/-- Membership characterization of `literalFinOneSqrtRat`. -/
@[simp, grind =]
theorem mem_literalFinOneSqrtRat_iff {v : L2} :
    v ∈ literalFinOneSqrtRat ↔ ‖v‖ = 1 ∧
      (∀ n : ℕ, ‖v n‖ ^ 2 ∈ Set.range (Rat.cast : ℚ → ℝ)) ∧
      {n : ℕ | v n ≠ 0}.Finite := by rfl

/-- Every vector in `FinOneSqrtRat` belongs to `literalFinOneSqrtRat`. -/
theorem finOneSqrtRat_subset_literalFinOneSqrtRat :
    FinOneSqrtRat ⊆ literalFinOneSqrtRat := by
  intro v hv
  rw [mem_literalFinOneSqrtRat_iff]
  refine ⟨FinOneSqrtRat.norm_eq_one hv, fun n ↦ ?_, FinOneSqrtRat.finite_support hv⟩
  rw [← Complex.normSq_eq_norm_sq]
  exact FinOneSqrtRat.normSq_mem_range_ratCast hv n

private noncomputable def upperSemicircleScalar (t : ℝ) : ℂ :=
  ⟨t, Real.sqrt (1 - t ^ 2)⟩

private lemma norm_sq_upperSemicircleScalar {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖upperSemicircleScalar t‖ ^ 2 = 1 := by
  have hnonneg : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  dsimp [upperSemicircleScalar]
  have hsq : Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2) = 1 - t ^ 2 :=
    Real.mul_self_sqrt hnonneg
  linarith

private lemma norm_upperSemicircleScalar {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖upperSemicircleScalar t‖ = 1 := by
  have hsq := norm_sq_upperSemicircleScalar ht
  have hnonneg : 0 ≤ ‖upperSemicircleScalar t‖ := norm_nonneg _
  nlinarith

private noncomputable def semicircleSingle (t : Set.Icc (-1 : ℝ) 1) : literalFinOneSqrtRat :=
  ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (upperSemicircleScalar t.1), by
    rw [mem_literalFinOneSqrtRat_iff]
    refine ⟨?_, fun n ↦ ?_, ?_⟩
    · rw [lp.norm_single (by norm_num) 0, norm_upperSemicircleScalar t.2]
    · by_cases hn : n = 0
      · subst hn
        simp only [lp.single_apply, Pi.single_eq_same]
        exact ⟨1, by simpa using (norm_sq_upperSemicircleScalar t.2).symm⟩
      · simp [lp.single_apply, hn]
    · refine (Set.finite_singleton 0).subset fun n hn ↦ ?_
      by_contra hn0
      rw [Set.mem_singleton_iff] at hn0
      exact hn (by simp [lp.single_apply, hn0])⟩

private lemma semicircleSingle_injective : Function.Injective semicircleSingle := by
  intro t₁ t₂ h
  ext
  have hval : (semicircleSingle t₁).1 0 = (semicircleSingle t₂).1 0 :=
    congrArg (fun x : literalFinOneSqrtRat ↦ x.1 0) h
  simpa [semicircleSingle, upperSemicircleScalar, lp.single_apply] using congrArg Complex.re hval

/-- The literal modulus-squared set `literalFinOneSqrtRat` on complex $\ell_2$ has cardinality at
least $2^{\aleph_0}$. -/
theorem cardinal_continuum_le_literalFinOneSqrtRat :
    Cardinal.continuum.{0} ≤ Cardinal.mk literalFinOneSqrtRat := by
  calc Cardinal.continuum.{0}
      = Cardinal.mk (Set.Icc (-1 : ℝ) 1) :=
        (Cardinal.mk_Icc_real (by norm_num : (-1 : ℝ) < 1)).symm
    _ ≤ Cardinal.mk literalFinOneSqrtRat :=
        Cardinal.mk_le_of_injective semicircleSingle_injective

/-- Counterexample for the literal modulus-squared formula $|v(n)|^2 \in \mathbb{Q}$ on complex
$\ell_2$: `literalFinOneSqrtRat` is uncountable. -/
theorem not_countable_literalFinOneSqrtRat : ¬ literalFinOneSqrtRat.Countable := by
  intro hcount
  exact not_lt_of_ge (cardinal_continuum_le_literalFinOneSqrtRat.trans hcount.le_aleph0)
    Cardinal.aleph0_lt_continuum

end LiteralFinOneSqrtRat

end Papers.arxiv_2412_11191
