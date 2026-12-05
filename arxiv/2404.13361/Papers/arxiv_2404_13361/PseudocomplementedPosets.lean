module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Miroslav Kolařík, Helmut
   Länger, "Induced orthogonality in semilattices with 0 and in pseudocomplemented lattices and
   posets", arXiv:2404.13361, https://arxiv.org/abs/2404.13361, DOI:
   https://doi.org/10.1007/s11083-025-09696-y. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13361.Defs

/-!
# Pseudocomplemented Posets, Poset Glivenko Theorem, and Closed-Subset Boolean Algebras

This module formalizes the first part of Section 4 of Chajda, Kolařík, and Länger,
*Induced orthogonality in semilattices with 0 and in pseudocomplemented lattices and posets*
(`arXiv:2404.13361`), under standard Lean axioms:

1. **Eight-element non-lattice pseudocomplemented poset (`Ex2Poset`)**: construction of the
   bounded pseudocomplemented poset with non-existing meets and joins whose closed-subset
   ortholattice `OrthogonalityClosed Ex2Poset` is isomorphic to `Bool × Bool` and whose skeleton
   `Skeleton Ex2Poset` is a complete Boolean algebra.
2. **Poset Glivenko Theorem**: if the skeleton `(Skeleton P, ≤)` of a pseudocomplemented poset `P`
   is a meet-semilattice, then equipping it with `x ⊔ y := (xᶜ ⊓ yᶜ)ᶜ` makes `Skeleton P` a
   Boolean algebra without assuming distributivity or even lattice structure on `P`.
3. **Skeleton infima, source erratum resolution, and `OrthogonalityClosed P`**: proof that every
   infimum `a` of `A : Set (Skeleton P)` in `Skeleton P` automatically remains the infimum of
   `(↑) '' A` in `P` (refuting the pathological claim in `main.tex:682`), followed by generalized
   and literal versions of the principal-polar representation of `orthoPolar A`, the
   characterization of `OrthogonalityClosed P` as singleton polars, and the complete Boolean
   algebra isomorphism `Skeleton P ≃ₒ OrthogonalityClosed P`.
4. **Ten-element non-lattice example (`Ex3Poset`)**: a bounded pseudocomplemented poset
   satisfying `xᶜᶜ = x` whose skeleton is not a meet-semilattice, yet whose closed subsets
   `OrthogonalityClosed Ex3Poset` still form a 16-element Boolean algebra `≃ₒ Set (Fin 4)`
   consisting of the 10 principal ideals and 6 two-atom ideals.

## Main declarations

- `Papers.arxiv_2404_13361.Ex2Poset`, `Papers.arxiv_2404_13361.ex2ClosedEquiv`:
  eight-element non-lattice pseudocomplemented poset and 4-element Boolean algebra of closed sets.
- `Papers.arxiv_2404_13361.Skeleton.booleanAlgebraOfSemilatticeInf`,
  `Papers.arxiv_2404_13361.th5_sup_eq`: poset Glivenko theorem.
- `Papers.arxiv_2404_13361.isGLB_of_isGLB_skeleton`,
  `Papers.arxiv_2404_13361.main_tex_682_erratum_disproof`,
  `Papers.arxiv_2404_13361.poset_completeSkeleton_nonempty`: refutation of the `main.tex:682`
  lower-bound claim and non-vacuity witness.
- `Papers.arxiv_2404_13361.exists_elemPolar_eq_orthoPolar_of_completeSkeleton`,
  `Papers.arxiv_2404_13361.lemma_L684_literal`,
  `Papers.arxiv_2404_13361.cor2_generalized`, `Papers.arxiv_2404_13361.cor2_literal`,
  `Papers.arxiv_2404_13361.th_L702_equiv_generalized`,
  `Papers.arxiv_2404_13361.th_L702_completeBooleanAlgebra_generalized`,
  `Papers.arxiv_2404_13361.th_L702_literal`: generalized and literal structure theorems for
  `OrthogonalityClosed P` when `Skeleton P` is complete.
- `Papers.arxiv_2404_13361.Ex3Poset`, `Papers.arxiv_2404_13361.ex3ClosedEquiv`,
  `Papers.arxiv_2404_13361.ex3_card_closed`: ten-element involutive pseudocomplemented poset
  whose skeleton fails to be a meet-semilattice while
  `OrthogonalityClosed Ex3Poset ≃ₒ Set (Fin 4)`.

## Source correspondence

- `main.tex`, Section 4 Part 1 (`L587-842`):
  - Example `ex2` (`L591-656`, Figs. 8–9): `Ex2Poset`, `ex2_not_exists_inf_de`,
    `ex2_not_exists_sup_ab`, `ex2_elemPolar_*`, `ex2ClosedEquiv`.
  - Theorem `th5` (`L662-680`): `Skeleton.booleanAlgebraOfSemilatticeInf`, `th5_sup_eq`.
  - Prose claim (`L682`): `isGLB_of_isGLB_skeleton`, `main_tex_682_erratum_disproof`,
    `poset_completeSkeleton_nonempty`.
  - Lemma (`L684-694`): `exists_elemPolar_eq_orthoPolar_of_completeSkeleton`,
    `lemma_L684_literal`.
  - Corollary `cor2` (`L696-698`): `cor2_generalized`, `cor2_range_generalized`, `cor2_literal`.
  - Theorem (`L702-709`): `th_L702_orderIso_generalized`, `th_L702_equiv_generalized`,
    `th_L702_completeBooleanAlgebra_generalized`, `th_L702_literal`.
  - Example `ex3` (`L713-770`, Fig. 10) and 16-element Boolean algebra (`L772-842`, Fig. 11):
    `Ex3Poset`, `ex3_compl_compl`, `ex3_not_exists_inf_ef`, `ex3_not_exists_sup_ab`,
    `ex3_not_exists_semilatticeInf_skeleton`, `ex3_isClosed_Iic`, `ex3_isClosed_bot_*`,
    `ex3ClosedEquiv`, `ex3_card_closed`, `ex3_closed_classification`,
    `ex3Closed_completeBooleanAlgebra`.

## Formalization Notes

- At `main.tex:682`, the paper asserts that if `(P^*, ≤)` is a
  complete lattice, `A ⊆ P^*`, and `a` is the infimum of `A` in `(P^*, ≤)`, then there may exist
  a lower bound `b` of `A` in `(P, ≤)` with `b ≰ a`. This is false in every pseudocomplemented
  poset: if `b ≤ x` for all `x ∈ A`, then `bᶜᶜ ∈ P^*` satisfies `bᶜᶜ ≤ xᶜᶜ = x` for all `x ∈ A`,
  so `bᶜᶜ ≤ a` and hence `b ≤ bᶜᶜ ≤ a`. Thus `isGLB_of_isGLB_skeleton` holds unconditionally
  (disproved in `main_tex_682_erratum_disproof`), rendering the extra infimum-coincidence
  hypothesis in the Lemma (`L684`), `cor2` (`L696`), and Theorem (`L702`) redundant. Both the
  sharp generalized statements and the literal statements are formalized below.
-/

public section

namespace Papers.arxiv_2404_13361

open scoped Ortholattice

section Ex2

/-- An eight-element non-lattice bounded pseudocomplemented poset with atoms `a, b` and coatoms
`c, d, e, f` satisfying `a < c, d, e` and `b < d, e, f`. -/
inductive Ex2Poset : Type
  /-- Bottom element `0`. -/ | bot
  /-- Lower left atom `a`. -/ | a
  /-- Lower right atom `b`. -/ | b
  /-- Coatom `c` above `a`. -/ | c
  /-- Coatom `d` above `a` and `b`. -/ | d
  /-- Coatom `e` above `a` and `b`. -/ | e
  /-- Coatom `f` above `b`. -/ | f
  /-- Top element `1`. -/ | top
  deriving DecidableEq

namespace Ex2Poset

/-- Explicit eight-element `Fintype` enumeration of `Ex2Poset`. -/
instance instFintype : Fintype Ex2Poset where
  elems := ⟨([bot, a, b, c, d, e, f, top] : List Ex2Poset), by decide⟩
  complete x := by cases x <;> decide

/-- `Ex2Poset` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial Ex2Poset := ⟨⟨bot, top, by decide⟩⟩

/-- Boolean decision procedure for the partial order on `Ex2Poset`. -/
@[expose] def leBool : Ex2Poset → Ex2Poset → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a | .a, .c | .a, .d | .a, .e => true
  | .b, .b | .b, .d | .b, .e | .b, .f => true
  | .c, .c | .d, .d | .e, .e | .f, .f => true
  | _, _ => false

/-- Partial order on `Ex2Poset`. -/
instance instPartialOrder : PartialOrder Ex2Poset where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> simp only [leBool] at hxy <;> try contradiction
    all_goals cases z <;> revert hyz <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Definitional characterization of `≤` on `Ex2Poset`. -/
lemma le_def (x y : Ex2Poset) : (x ≤ y) = (leBool x y = true) := rfl

/-- Order characterization on `Ex2Poset` via `Ex2Poset.leBool`. -/
@[simp, grind =]
lemma le_iff_leBool_eq_true {x y : Ex2Poset} : x ≤ y ↔ leBool x y = true := Iff.rfl

/-- Decidable `≤` relation on `Ex2Poset`. -/
instance instDecidableLE : DecidableLE Ex2Poset :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded order instance on `Ex2Poset`. -/
instance instBoundedOrder : BoundedOrder Ex2Poset where
  top := .top
  bot := .bot
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl

/-- Bottom element of `Ex2Poset` is `Ex2Poset.bot`. -/
@[simp] lemma bot_eq : (⊥ : Ex2Poset) = .bot := rfl

/-- Top element of `Ex2Poset` is `Ex2Poset.top`. -/
@[simp] lemma top_eq : (⊤ : Ex2Poset) = .top := rfl

/-- Pseudocomplement operation on `Ex2Poset`. -/
instance instCompl : Compl Ex2Poset where
  compl
    | .bot => .top
    | .a => .f
    | .b => .c
    | .c => .f
    | .d => .bot
    | .e => .bot
    | .f => .c
    | .top => .bot

/-- Pseudocomplement value at `Ex2Poset.a`. -/
@[simp] lemma compl_a : (Ex2Poset.a)ᶜ = .f := rfl
/-- Pseudocomplement value at `Ex2Poset.b`. -/
@[simp] lemma compl_b : (Ex2Poset.b)ᶜ = .c := rfl
/-- Pseudocomplement value at `Ex2Poset.c`. -/
@[simp] lemma compl_c : (Ex2Poset.c)ᶜ = .f := rfl
/-- Pseudocomplement value at `Ex2Poset.d`. -/
@[simp] lemma compl_d : (Ex2Poset.d)ᶜ = .bot := rfl
/-- Pseudocomplement value at `Ex2Poset.e`. -/
@[simp] lemma compl_e : (Ex2Poset.e)ᶜ = .bot := rfl
/-- Pseudocomplement value at `Ex2Poset.f`. -/
@[simp] lemma compl_f : (Ex2Poset.f)ᶜ = .c := rfl

/-- `Ex2Poset` is a pseudocomplemented poset. -/
instance instIsPseudocomplemented : IsPseudocomplemented Ex2Poset where
  le_compl_iff_disjoint x y := by
    constructor
    · intro hy z hzx hzy
      change z ≤ .bot
      cases x <;> cases y <;> cases z <;> revert hy hzx hzy <;> decide
    · intro h
      have h' : ∀ z : Ex2Poset, z ≤ x → z ≤ y → z ≤ .bot := fun z hzx hzy ↦ h hzx hzy
      cases x <;> cases y <;> revert h' <;> decide

end Ex2Poset

/-- The pair `{.d, .e}` has no greatest lower bound in `Ex2Poset`. -/
theorem ex2_not_exists_inf_de : ¬ ∃ z : Ex2Poset, IsGLB ({Ex2Poset.d, .e} : Set Ex2Poset) z := by
  rintro ⟨z, hz⟩
  have haz : Ex2Poset.a ≤ z := hz.2 (by rintro w (rfl | rfl) <;> decide)
  have hbz : Ex2Poset.b ≤ z := hz.2 (by rintro w (rfl | rfl) <;> decide)
  have hzd : z ≤ Ex2Poset.d := hz.1 (Set.mem_insert Ex2Poset.d {.e})
  have hze : z ≤ Ex2Poset.e := hz.1 (Set.mem_insert_of_mem Ex2Poset.d rfl)
  cases z <;> revert haz hbz hzd hze <;> decide

/-- The pair `{.a, .b}` has no least upper bound in `Ex2Poset`. -/
theorem ex2_not_exists_sup_ab : ¬ ∃ z : Ex2Poset, IsLUB ({Ex2Poset.a, .b} : Set Ex2Poset) z := by
  rintro ⟨z, hz⟩
  have hzd : z ≤ Ex2Poset.d := hz.2 (by rintro w (rfl | rfl) <;> decide)
  have hze : z ≤ Ex2Poset.e := hz.2 (by rintro w (rfl | rfl) <;> decide)
  have haz : Ex2Poset.a ≤ z := hz.1 (Set.mem_insert Ex2Poset.a {.b})
  have hbz : Ex2Poset.b ≤ z := hz.1 (Set.mem_insert_of_mem Ex2Poset.a rfl)
  cases z <;> revert hzd hze haz hbz <;> decide

/-- Singleton polar of `Ex2Poset.bot` is `Set.univ`. -/
theorem ex2_elemPolar_bot : elemPolar Ex2Poset.bot = Set.univ := elemPolar_bot

/-- Singleton polar of `Ex2Poset.a` is the principal ideal `Set.Iic Ex2Poset.f`. -/
theorem ex2_elemPolar_a : elemPolar Ex2Poset.a = Set.Iic Ex2Poset.f := by
  rw [elemPolar_eq_Iic_compl, Ex2Poset.compl_a]

/-- Singleton polar of `Ex2Poset.c` is the principal ideal `Set.Iic Ex2Poset.f`. -/
theorem ex2_elemPolar_c : elemPolar Ex2Poset.c = Set.Iic Ex2Poset.f := by
  rw [elemPolar_eq_Iic_compl, Ex2Poset.compl_c]

/-- Singleton polar of `Ex2Poset.b` is the principal ideal `Set.Iic Ex2Poset.c`. -/
theorem ex2_elemPolar_b : elemPolar Ex2Poset.b = Set.Iic Ex2Poset.c := by
  rw [elemPolar_eq_Iic_compl, Ex2Poset.compl_b]

/-- Singleton polar of `Ex2Poset.f` is the principal ideal `Set.Iic Ex2Poset.c`. -/
theorem ex2_elemPolar_f : elemPolar Ex2Poset.f = Set.Iic Ex2Poset.c := by
  rw [elemPolar_eq_Iic_compl, Ex2Poset.compl_f]

/-- Singleton polar of `Ex2Poset.d` is `{Ex2Poset.bot}`. -/
theorem ex2_elemPolar_d : elemPolar Ex2Poset.d = {Ex2Poset.bot} := by
  ext x; rw [elemPolar_eq_Iic_compl, Ex2Poset.compl_d, Set.mem_Iic, Set.mem_singleton_iff]
  exact le_bot_iff

/-- Singleton polar of `Ex2Poset.e` is `{Ex2Poset.bot}`. -/
theorem ex2_elemPolar_e : elemPolar Ex2Poset.e = {Ex2Poset.bot} := by
  ext x; rw [elemPolar_eq_Iic_compl, Ex2Poset.compl_e, Set.mem_Iic, Set.mem_singleton_iff]
  exact le_bot_iff

/-- Singleton polar of `Ex2Poset.top` is `{Ex2Poset.bot}`. -/
theorem ex2_elemPolar_top : elemPolar Ex2Poset.top = {Ex2Poset.bot} := elemPolar_top

/-- Explicit elements of `Set.Iic Ex2Poset.f`. -/
theorem ex2_Iic_f : Set.Iic Ex2Poset.f = {Ex2Poset.bot, Ex2Poset.b, Ex2Poset.f} := by
  ext x
  simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> decide

/-- Explicit elements of `Set.Iic Ex2Poset.c`. -/
theorem ex2_Iic_c : Set.Iic Ex2Poset.c = {Ex2Poset.bot, Ex2Poset.a, Ex2Poset.c} := by
  ext x
  simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases x <;> decide

private lemma ex2_not_le_compl_iff {x : Ex2Poset} :
    (¬ x ≤ .f ↔ Ex2Poset.a ≤ x) ∧ (¬ x ≤ .c ↔ Ex2Poset.b ≤ x) := by
  cases x <;> decide

private lemma ex2_le_compl_iff_atoms {x y : Ex2Poset} :
    x ≤ yᶜ ↔ (Ex2Poset.a ≤ y → x ≤ .f) ∧ (Ex2Poset.b ≤ y → x ≤ .c) := by
  cases x <;> cases y <;> decide

private lemma ex2_mem_closed_iff (A : OrthogonalityClosed Ex2Poset) (x : Ex2Poset) :
    x ∈ A ↔ (Ex2Poset.a ∉ A → x ≤ .f) ∧ (Ex2Poset.b ∉ A → x ≤ .c) := by
  constructor
  · intro hx
    refine ⟨fun ha ↦ by_contra fun hnf ↦ ha ?_, fun hb ↦ by_contra fun hnc ↦ hb ?_⟩
    · have hax : Ex2Poset.a ≤ x := ex2_not_le_compl_iff.1.mp hnf
      have hc : (A : Set Ex2Poset) = orthoPolar (orthoPolar A) :=
        (isClosed_orthoClosure_iff.mp A.isClosed).symm
      rw [← OrthogonalityClosed.mem_coe, hc, mem_orthoPolar_iff] at hx ⊢
      exact fun y hy ↦ (hx y hy).mono_left hax
    · have hbx : Ex2Poset.b ≤ x := ex2_not_le_compl_iff.2.mp hnc
      have hc : (A : Set Ex2Poset) = orthoPolar (orthoPolar A) :=
        (isClosed_orthoClosure_iff.mp A.isClosed).symm
      rw [← OrthogonalityClosed.mem_coe, hc, mem_orthoPolar_iff] at hx ⊢
      exact fun y hy ↦ (hx y hy).mono_left hbx
  · intro ⟨hfa, hcb⟩
    have hc : (A : Set Ex2Poset) = orthoPolar (orthoPolar A) :=
      (isClosed_orthoClosure_iff.mp A.isClosed).symm
    rw [← OrthogonalityClosed.mem_coe, hc, mem_orthoPolar_iff]
    intro y hy
    rw [disjoint_comm, ← le_compl_iff_disjoint, ex2_le_compl_iff_atoms]
    rw [mem_orthoPolar_iff] at hy
    refine ⟨fun hay ↦ hfa fun haA ↦ ?_, fun hby ↦ hcb fun hbA ↦ ?_⟩
    · have hbot : Ex2Poset.a = .bot := le_bot_iff.mp (hy Ex2Poset.a haA hay le_rfl)
      exact (by decide : Ex2Poset.a ≠ .bot) hbot
    · have hbot : Ex2Poset.b = .bot := le_bot_iff.mp (hy Ex2Poset.b hbA hby le_rfl)
      exact (by decide : Ex2Poset.b ≠ .bot) hbot

private def ex2OfPair (p : Bool × Bool) : OrthogonalityClosed Ex2Poset :=
  match p with
  | (false, false) => ⊥
  | (true, false) => OrthogonalityClosed.ofElemPolar .b
  | (false, true) => OrthogonalityClosed.ofElemPolar .a
  | (true, true) => ⊤

/-- Explicit ortholattice isomorphism between `OrthogonalityClosed Ex2Poset` and `Bool × Bool`. -/
noncomputable def ex2ClosedEquiv : OrthogonalityClosed Ex2Poset ≃ₒ (Bool × Bool) where
  toFun A := by
    classical exact (decide (Ex2Poset.a ∈ A), decide (Ex2Poset.b ∈ A))
  invFun := ex2OfPair
  left_inv A := by
    classical
    apply SetLike.ext
    intro x
    change x ∈ ex2OfPair (decide (Ex2Poset.a ∈ A), decide (Ex2Poset.b ∈ A)) ↔ x ∈ A
    rw [ex2_mem_closed_iff A x]
    by_cases ha : Ex2Poset.a ∈ A <;> by_cases hb : Ex2Poset.b ∈ A
    · simp only [ha, hb, decide_true, ex2OfPair, ← OrthogonalityClosed.mem_coe,
        OrthogonalityClosed.coe_top, Set.mem_univ, not_true_eq_false, false_implies, and_self]
    · simp only [ha, hb, decide_true, decide_false, ex2OfPair, ← OrthogonalityClosed.mem_coe,
        OrthogonalityClosed.coe_ofElemPolar, ex2_elemPolar_b, Set.mem_Iic, not_true_eq_false,
        not_false_eq_true, false_implies, true_implies, true_and]
    · simp only [ha, hb, decide_false, decide_true, ex2OfPair, ← OrthogonalityClosed.mem_coe,
        OrthogonalityClosed.coe_ofElemPolar, ex2_elemPolar_a, Set.mem_Iic, not_false_eq_true,
        not_true_eq_false, true_implies, false_implies, and_true]
    · simp only [ha, hb, decide_false, ex2OfPair, ← OrthogonalityClosed.mem_coe,
        OrthogonalityClosed.coe_bot, Set.mem_singleton_iff, not_false_eq_true, true_implies]
      cases x <;> decide
  right_inv p := by
    classical
    rcases p with ⟨_ | _, _ | _⟩ <;> ext <;>
      simp only [ex2OfPair, decide_eq_true_eq, decide_eq_false_iff_not,
        ← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_bot, OrthogonalityClosed.coe_top,
        OrthogonalityClosed.coe_ofElemPolar, ex2_elemPolar_a, ex2_elemPolar_b, Set.mem_Iic,
        Set.mem_singleton_iff, Set.mem_univ] <;>
      decide
  map_rel_iff' := by
    classical
    intro A B
    dsimp
    constructor
    · intro ⟨ha, hb⟩ x hx
      rw [OrthogonalityClosed.mem_coe, ex2_mem_closed_iff] at hx ⊢
      refine ⟨fun haB ↦ hx.1 fun haA ↦ haB ?_, fun hbB ↦ hx.2 fun hbA ↦ hbB ?_⟩
      · by_contra hna
        have hfalse : true ≤ false := by simpa [haA, hna] using ha
        revert hfalse; decide
      · by_contra hnb
        have hfalse : true ≤ false := by simpa [hbA, hnb] using hb
        revert hfalse; decide
    · intro hAB
      refine ⟨?_, ?_⟩
      · by_cases ha : Ex2Poset.a ∈ A
        · have hb : Ex2Poset.a ∈ B := hAB ha
          simp [ha, hb]
        · simp [ha]
      · by_cases hb : Ex2Poset.b ∈ A
        · have hb' : Ex2Poset.b ∈ B := hAB hb
          simp [hb, hb']
        · simp [hb]
  map_compl' A := by
    classical
    have hct : (true : Bool)ᶜ = false := rfl
    have hcf : (false : Bool)ᶜ = true := rfl
    ext
    · change decide (Ex2Poset.a ∈ Aᶜ) = (decide (Ex2Poset.a ∈ A))ᶜ
      by_cases ha : Ex2Poset.a ∈ A
      · rw [decide_eq_true ha, hct, decide_eq_false_iff_not,
          ← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_compl, mem_orthoPolar_iff]
        exact fun h ↦ (by decide : Ex2Poset.a ≠ .bot) (disjoint_self.mp (h .a ha))
      · rw [decide_eq_false ha, hcf, decide_eq_true_iff,
          ← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_compl, mem_orthoPolar_iff]
        intro x hx
        rw [← le_compl_iff_disjoint, Ex2Poset.compl_a]
        exact ((ex2_mem_closed_iff A x).mp hx).1 ha
    · change decide (Ex2Poset.b ∈ Aᶜ) = (decide (Ex2Poset.b ∈ A))ᶜ
      by_cases hb : Ex2Poset.b ∈ A
      · rw [decide_eq_true hb, hct, decide_eq_false_iff_not,
          ← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_compl, mem_orthoPolar_iff]
        exact fun h ↦ (by decide : Ex2Poset.b ≠ .bot) (disjoint_self.mp (h .b hb))
      · rw [decide_eq_false hb, hcf, decide_eq_true_iff,
          ← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_compl, mem_orthoPolar_iff]
        intro x hx
        rw [← le_compl_iff_disjoint, Ex2Poset.compl_b]
        exact ((ex2_mem_closed_iff A x).mp hx).2 hb

private lemma ex2ClosedEquiv_symm_apply (p : Bool × Bool) :
    ex2ClosedEquiv.symm p = ex2OfPair p :=
  rfl

/-- Classification of the four orthogonality-closed subsets of `Ex2Poset`. -/
theorem ex2_isClosed_iff (A : Set Ex2Poset) :
    (orthoClosure Ex2Poset).IsClosed A ↔
      A = {Ex2Poset.bot} ∨ A = Set.Iic Ex2Poset.c ∨
        A = Set.Iic Ex2Poset.f ∨ A = Set.univ := by
  constructor
  · intro hA
    let A' : OrthogonalityClosed Ex2Poset := ⟨A, hA⟩
    have heq : A = (ex2OfPair (ex2ClosedEquiv A') : Set Ex2Poset) := by
      rw [← ex2ClosedEquiv_symm_apply]
      exact congrArg (fun C : OrthogonalityClosed Ex2Poset ↦ (C : Set Ex2Poset))
        (ex2ClosedEquiv.symm_apply_apply A').symm
    rw [heq]
    rcases ex2ClosedEquiv A' with ⟨_ | _, _ | _⟩ <;>
      simp [ex2OfPair, ex2_elemPolar_a, ex2_elemPolar_b]
  · rintro (rfl | rfl | rfl | rfl)
    · rw [← ex2_elemPolar_top]; exact isClosed_elemPolar _
    · rw [← ex2_elemPolar_b]; exact isClosed_elemPolar _
    · rw [← ex2_elemPolar_a]; exact isClosed_elemPolar _
    · rw [← ex2_elemPolar_bot]; exact isClosed_elemPolar _

end Ex2

section PosetGlivenko

private lemma partialOrder_isGLB_congr {α : Type*} {P₁ P₂ : PartialOrder α} (h : P₁ = P₂)
    {S : Set α} {a : α} : @IsGLB α P₁.toLE S a ↔ @IsGLB α P₂.toLE S a := by
  subst h; rfl

namespace Skeleton

variable {P : Type*} [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplemented P]

/-- Poset Glivenko theorem: if `(Skeleton P, ≤)` of a pseudocomplemented poset `P` is a
meet-semilattice sharing the induced partial order, then defining `x ⊔ y := (xᶜ ⊓ yᶜ)ᶜ` makes
`Skeleton P` a `BooleanAlgebra` extending its existing order, meet, complement, and bounds. -/
@[expose, instance_reducible]
def booleanAlgebraOfSemilatticeInf (hinf : SemilatticeInf (Skeleton P))
    (hle : hinf.toPartialOrder = Skeleton.instPartialOrder) : BooleanAlgebra (Skeleton P) :=
  let supFn : Skeleton P → Skeleton P → Skeleton P := fun x y ↦ (hinf.inf xᶜ yᶜ)ᶜ
  have hle_iff : ∀ u v : Skeleton P, @LE.le _ hinf.toPartialOrder.toLE u v ↔ u ≤ v := by
    have hpo := hle
    rcases hinf with ⟨po, _⟩
    dsimp only at hpo
    subst hpo
    exact fun _ _ ↦ Iff.rfl
  have inf_le_l : ∀ a b : Skeleton P, hinf.inf a b ≤ a := fun a b ↦
    (hle_iff _ _).mp (@SemilatticeInf.inf_le_left _ hinf a b)
  have inf_le_r : ∀ a b : Skeleton P, hinf.inf a b ≤ b := fun a b ↦
    (hle_iff _ _).mp (@SemilatticeInf.inf_le_right _ hinf a b)
  have le_inf' : ∀ a b c : Skeleton P, c ≤ a → c ≤ b → c ≤ hinf.inf a b := fun a b c hca hcb ↦
    (hle_iff _ _).mp (@SemilatticeInf.le_inf _ hinf c a b
      ((hle_iff _ _).mpr hca) ((hle_iff _ _).mpr hcb))
  have hbot_iff : ∀ x y : Skeleton P, hinf.inf x y = ⊥ ↔ y ≤ xᶜ := fun x y ↦ by
    constructor
    · intro hxy
      rw [← Skeleton.coe_le_coe, Skeleton.coe_compl, le_compl_iff_disjoint]
      intro z hzx hzy
      have hzx' : Skeleton.ofCompl zᶜ ≤ x := Skeleton.coe_le_coe.mp <| by
        rw [Skeleton.coe_ofCompl, ← x.coe_compl_compl]
        exact Papers.arxiv_2404_13361.compl_antitone
          (Papers.arxiv_2404_13361.compl_antitone hzx)
      have hzy' : Skeleton.ofCompl zᶜ ≤ y := Skeleton.coe_le_coe.mp <| by
        rw [Skeleton.coe_ofCompl, ← y.coe_compl_compl]
        exact Papers.arxiv_2404_13361.compl_antitone
          (Papers.arxiv_2404_13361.compl_antitone hzy)
      have hzbot : Skeleton.ofCompl zᶜ ≤ hinf.inf x y := le_inf' x y _ hzx' hzy'
      rw [hxy, ← Skeleton.coe_le_coe, Skeleton.coe_ofCompl, Skeleton.coe_bot] at hzbot
      exact (le_compl_compl z).trans hzbot
    · intro hyx
      rw [← le_bot_iff, ← Skeleton.coe_le_coe, Skeleton.coe_bot]
      have hx : ((hinf.inf x y : Skeleton P) : P) ≤ (x : P) :=
        Skeleton.coe_le_coe.mpr (inf_le_l x y)
      have hy : ((hinf.inf x y : Skeleton P) : P) ≤ (x : P)ᶜ := by
        have h1 : ((hinf.inf x y : Skeleton P) : P) ≤ (y : P) :=
          Skeleton.coe_le_coe.mpr (inf_le_r x y)
        have h2 : (y : P) ≤ (x : P)ᶜ := by
          simpa only [Skeleton.coe_compl] using Skeleton.coe_le_coe.mpr hyx
        exact h1.trans h2
      exact (le_compl_iff_disjoint.mp hy) hx le_rfl
  let instDist : DistribLattice (Skeleton P) :=
    { toPartialOrder := Skeleton.instPartialOrder
      inf := hinf.inf
      inf_le_left := inf_le_l
      inf_le_right := inf_le_r
      le_inf := fun _ _ _ hca hcb ↦ le_inf' _ _ _ hca hcb
      sup := supFn
      le_sup_left := fun x y ↦ by
        simpa [supFn, Skeleton.compl_compl] using Skeleton.compl_antitone (inf_le_l xᶜ yᶜ)
      le_sup_right := fun x y ↦ by
        simpa [supFn, Skeleton.compl_compl] using Skeleton.compl_antitone (inf_le_r xᶜ yᶜ)
      sup_le := fun x y z hxz hyz ↦ by
        simpa [supFn, Skeleton.compl_compl] using Skeleton.compl_antitone
          (le_inf' xᶜ yᶜ zᶜ (Skeleton.compl_antitone hxz) (Skeleton.compl_antitone hyz))
      le_sup_inf := fun a b c ↦ by
        change hinf.inf (supFn a b) (supFn a c) ≤ supFn a (hinf.inf b c)
        let d := supFn a (hinf.inf b c)
        have hle_sup_left : ∀ x y : Skeleton P, x ≤ supFn x y := fun x y ↦ by
          simpa [supFn, Skeleton.compl_compl] using Skeleton.compl_antitone (inf_le_l xᶜ yᶜ)
        have hle_sup_right : ∀ x y : Skeleton P, y ≤ supFn x y := fun x y ↦ by
          simpa [supFn, Skeleton.compl_compl] using Skeleton.compl_antitone (inf_le_r xᶜ yᶜ)
        have hinf_comm : ∀ x y : Skeleton P, hinf.inf x y = hinf.inf y x := fun x y ↦
          le_antisymm (le_inf' _ _ _ (inf_le_r x y) (inf_le_l x y))
            (le_inf' _ _ _ (inf_le_r y x) (inf_le_l y x))
        have hinf_assoc : ∀ x y z : Skeleton P,
            hinf.inf (hinf.inf x y) z = hinf.inf x (hinf.inf y z) := fun x y z ↦
          le_antisymm
            (le_inf' _ _ _ ((inf_le_l _ _).trans (inf_le_l x y))
              (le_inf' _ _ _ ((inf_le_l _ _).trans (inf_le_r x y)) (inf_le_r _ _)))
            (le_inf' _ _ _ (le_inf' _ _ _ (inf_le_l x _)
                ((inf_le_r x _).trans (inf_le_l y z)))
              ((inf_le_r x _).trans (inf_le_r y z)))
        have h1 : hinf.inf b dᶜ ≤ aᶜ := by
          have habd : hinf.inf a b ≤ d := (inf_le_l a b).trans (hle_sup_left a _)
          have hbot : hinf.inf (hinf.inf a b) dᶜ = ⊥ :=
            (hbot_iff _ _).mpr (Skeleton.compl_antitone habd)
          rw [hinf_assoc] at hbot
          exact (hbot_iff a (hinf.inf b dᶜ)).mp hbot
        have hbc : hinf.inf b dᶜ ≤ cᶜ := by
          have hbcd : hinf.inf b c ≤ d := hle_sup_right a (hinf.inf b c)
          have hbot : hinf.inf (hinf.inf b c) dᶜ = ⊥ :=
            (hbot_iff _ _).mpr (Skeleton.compl_antitone hbcd)
          rw [hinf_comm b c, hinf_assoc] at hbot
          exact (hbot_iff c (hinf.inf b dᶜ)).mp hbot
        have h2 : hinf.inf (supFn a c) dᶜ ≤ bᶜ := by
          have hbdac : hinf.inf b dᶜ ≤ (supFn a c)ᶜ := by
            simpa [supFn, Skeleton.compl_compl] using le_inf' _ _ _ h1 hbc
          have hbot : hinf.inf (supFn a c) (hinf.inf b dᶜ) = ⊥ := (hbot_iff _ _).mpr hbdac
          have hbot' : hinf.inf b (hinf.inf (supFn a c) dᶜ) = ⊥ := by
            calc hinf.inf b (hinf.inf (supFn a c) dᶜ)
              _ = hinf.inf (hinf.inf b (supFn a c)) dᶜ := (hinf_assoc _ _ _).symm
              _ = hinf.inf (hinf.inf (supFn a c) b) dᶜ := by rw [hinf_comm b (supFn a c)]
              _ = hinf.inf (supFn a c) (hinf.inf b dᶜ) := hinf_assoc _ _ _
              _ = ⊥ := hbot
          exact (hbot_iff b _).mp hbot'
        have hac_a : hinf.inf (supFn a c) dᶜ ≤ aᶜ := by
          have had : a ≤ d := hle_sup_left a _
          have had_bot : hinf.inf a dᶜ = ⊥ := (hbot_iff a dᶜ).mpr (Skeleton.compl_antitone had)
          have hbot : hinf.inf a (hinf.inf (supFn a c) dᶜ) = ⊥ := by
            rw [← le_bot_iff]
            calc hinf.inf a (hinf.inf (supFn a c) dᶜ)
              _ ≤ hinf.inf a dᶜ := le_inf' _ _ _ (inf_le_l _ _)
                  ((inf_le_r _ _).trans (inf_le_r _ _))
              _ = ⊥ := had_bot
          exact (hbot_iff a _).mp hbot
        have hfinal : hinf.inf (supFn a c) dᶜ ≤ (supFn a b)ᶜ := by
          simpa [supFn, Skeleton.compl_compl] using le_inf' _ _ _ hac_a h2
        have hbot : hinf.inf (hinf.inf (supFn a b) (supFn a c)) dᶜ = ⊥ := by
          rw [hinf_assoc]
          exact (hbot_iff (supFn a b) _).mpr hfinal
        have hle_dc : hinf.inf (supFn a b) (supFn a c) ≤ dᶜᶜ := by
          rw [hinf_comm] at hbot
          exact (hbot_iff dᶜ _).mp hbot
        rwa [Skeleton.compl_compl] at hle_dc }
  { instDist, Skeleton.instBoundedOrder with
    compl := Compl.compl
    sdiff := fun x y ↦ hinf.inf x yᶜ
    himp := fun x y ↦ supFn xᶜ y
    sdiff_eq := fun _ _ ↦ rfl
    himp_eq := fun x y ↦ by
      change supFn xᶜ y = supFn y xᶜ
      dsimp only [supFn]
      congr 1
      exact le_antisymm (le_inf' _ _ _ (inf_le_r xᶜᶜ yᶜ) (inf_le_l xᶜᶜ yᶜ))
        (le_inf' _ _ _ (inf_le_r yᶜ xᶜᶜ) (inf_le_l yᶜ xᶜᶜ))
    inf_compl_le_bot := fun x ↦ by
      change hinf.inf x xᶜ ≤ ⊥
      rw [le_bot_iff]
      exact (hbot_iff x xᶜ).mpr le_rfl
    top_le_sup_compl := fun x ↦ by
      change ⊤ ≤ supFn x xᶜ
      have hbot : hinf.inf xᶜ xᶜᶜ = ⊥ := (hbot_iff xᶜ xᶜᶜ).mpr le_rfl
      dsimp only [supFn]
      rw [hbot]
      have htop : (⊥ : Skeleton P)ᶜ = ⊤ := Skeleton.ext (by simp)
      rw [htop] }

end Skeleton

/-- Join formula `(xᶜ ⊓ yᶜ)ᶜ` in the poset Glivenko Boolean algebra on `Skeleton P`. -/
theorem th5_sup_eq {P : Type*} [PartialOrder P] [OrderBot P] [Compl P]
    [IsPseudocomplemented P] (hinf : SemilatticeInf (Skeleton P))
    (hle : hinf.toPartialOrder = Skeleton.instPartialOrder) (x y : Skeleton P) :
    (let _ := Skeleton.booleanAlgebraOfSemilatticeInf hinf hle; x ⊔ y) =
      (let _ := hinf; (xᶜ ⊓ yᶜ)ᶜ) :=
  rfl

end PosetGlivenko

section Ex2Skeleton

/-- `Skeleton Ex2Poset` is finite (four elements). -/
noncomputable instance Ex2Poset.instFintypeSkeleton : Fintype (Skeleton Ex2Poset) :=
  Fintype.ofInjective ((↑) : Skeleton Ex2Poset → Ex2Poset) Skeleton.coe_injective

/-- Decidable `≤` relation on `Skeleton Ex2Poset`. -/
instance Ex2Poset.instDecidableLESkeleton : DecidableLE (Skeleton Ex2Poset) :=
  fun x y ↦ decidable_of_iff ((x : Ex2Poset) ≤ (y : Ex2Poset)) Skeleton.coe_le_coe

/-- Explicit meet operation on `Skeleton Ex2Poset`. -/
@[expose] def ex2SkeletonInf (x y : Skeleton Ex2Poset) : Skeleton Ex2Poset :=
  if x ≤ y then x else if y ≤ x then y else ⊥

/-- Meet-semilattice structure on `Skeleton Ex2Poset` extending `Skeleton.instPartialOrder`. -/
@[expose, instance_reducible]
def ex2SkeletonSemilatticeInf : SemilatticeInf (Skeleton Ex2Poset) where
  toPartialOrder := Skeleton.instPartialOrder
  inf := ex2SkeletonInf
  inf_le_left x y := by
    dsimp only [ex2SkeletonInf]
    split_ifs with hxy hyx
    · exact le_rfl
    · exact hyx
    · exact bot_le
  inf_le_right x y := by
    dsimp only [ex2SkeletonInf]
    split_ifs with hxy hyx
    · exact hxy
    · exact le_rfl
    · exact bot_le
  le_inf x y z hzx hzy := by
    dsimp only [ex2SkeletonInf]
    split_ifs with hxy hyx
    · exact hzx
    · exact hzy
    · rw [← Skeleton.coe_le_coe] at hzx hzy hxy hyx ⊢
      rcases x with ⟨x, x', hx'⟩; rcases y with ⟨y, y', hy'⟩; rcases z with ⟨z, z', hz'⟩
      simp only [Skeleton.coe_mk, Skeleton.coe_bot] at hzx hzy hxy hyx ⊢
      subst hx'; subst hy'; subst hz'
      cases x' <;> cases y' <;> cases z' <;> revert hzx hzy hxy hyx <;> decide

/-- Boolean algebra structure on `Skeleton Ex2Poset` from the poset Glivenko theorem. -/
@[expose, instance_reducible]
def ex2SkeletonBooleanAlgebra : BooleanAlgebra (Skeleton Ex2Poset) :=
  Skeleton.booleanAlgebraOfSemilatticeInf ex2SkeletonSemilatticeInf rfl

/-- Complete lattice structure on `Skeleton Ex2Poset` sharing `Skeleton.instPartialOrder`. -/
@[expose, instance_reducible]
noncomputable def ex2SkeletonCompleteLattice : CompleteLattice (Skeleton Ex2Poset) :=
  let _ := ex2SkeletonBooleanAlgebra
  Fintype.toCompleteLattice (Skeleton Ex2Poset)

/-- `ex2SkeletonCompleteLattice` shares the canonical `Skeleton.instPartialOrder`. -/
theorem ex2SkeletonCompleteLattice_toPartialOrder :
    ex2SkeletonCompleteLattice.toPartialOrder = Skeleton.instPartialOrder :=
  rfl

end Ex2Skeleton

section SkeletonInfimaAndBooleanClosed

/-- Every infimum `a` of `A : Set (Skeleton P)` in `(Skeleton P, ≤)` is automatically the
infimum of `(↑) '' A` in `(P, ≤)`, and every lower bound `b` of `(↑) '' A` in `P` satisfies
`b ≤ (a : P)`. -/
theorem isGLB_of_isGLB_skeleton {P : Type*} [PartialOrder P] [OrderBot P] [Compl P]
    [IsPseudocomplemented P] {A : Set (Skeleton P)} {a : Skeleton P} (ha : IsGLB A a) :
    (∀ b ∈ lowerBounds ((↑) '' A : Set P), b ≤ (a : P)) ∧
      IsGLB ((↑) '' A : Set P) (a : P) := by
  have hbound : ∀ b ∈ lowerBounds ((↑) '' A : Set P), b ≤ (a : P) := by
    intro b hb
    have hb' : Skeleton.ofCompl bᶜ ∈ lowerBounds A := by
      intro x hx
      rw [← Skeleton.coe_le_coe, Skeleton.coe_ofCompl, ← x.coe_compl_compl]
      exact compl_antitone (compl_antitone (hb ⟨x, hx, rfl⟩))
    have hle : Skeleton.ofCompl bᶜ ≤ a := ha.2 hb'
    rw [← Skeleton.coe_le_coe, Skeleton.coe_ofCompl] at hle
    exact (le_compl_compl b).trans hle
  refine ⟨hbound, ⟨?_, hbound⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact Skeleton.coe_le_coe.mpr (ha.1 hx)

/-- Formal refutation of the `main.tex:682` prose claim: there is no pseudocomplemented poset `P`
whose skeleton is a complete lattice in which some `A ⊆ Skeleton P` with skeleton infimum `a` has
a lower bound `b` in `P` with `b ≰ (a : P)`. -/
theorem main_tex_682_erratum_disproof :
    ¬ ∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Compl P)
      (_ : IsPseudocomplemented P) (hCL : CompleteLattice (Skeleton P)),
      hCL.toPartialOrder = Skeleton.instPartialOrder ∧
      ∃ (A : Set (Skeleton P)) (a : Skeleton P) (b : P),
        IsGLB A a ∧ b ∈ lowerBounds ((↑) '' A : Set P) ∧ ¬ b ≤ (a : P) := by
  rintro ⟨P, _, _, _, _, hCL, _, A, a, b, ha, hb, hba⟩
  exact hba ((isGLB_of_isGLB_skeleton ha).1 b hb)

/-- Non-vacuity witness: `Ex2Poset` is a non-lattice bounded pseudocomplemented poset whose
skeleton is a `CompleteLattice`. -/
theorem poset_completeSkeleton_nonempty :
    ∃ (P : Type) (_ : PartialOrder P) (_ : BoundedOrder P) (_ : Compl P)
      (_ : IsPseudocomplemented P) (hCL : CompleteLattice (Skeleton P)),
      hCL.toPartialOrder = Skeleton.instPartialOrder ∧
      (∃ x y : P, ¬ ∃ z : P, IsGLB ({x, y} : Set P) z) ∧
      (∃ u v : P, ¬ ∃ w : P, IsLUB ({u, v} : Set P) w) :=
  ⟨Ex2Poset, inferInstance, inferInstance, inferInstance, inferInstance,
    ex2SkeletonCompleteLattice, rfl, ⟨.d, .e, ex2_not_exists_inf_de⟩,
    ⟨.a, .b, ex2_not_exists_sup_ab⟩⟩

/-- When `Skeleton P` is a complete lattice (without needing the redundant infimum-coincidence
assumption), every orthogonal polar `orthoPolar A` equals a singleton polar `elemPolar b`. -/
theorem exists_elemPolar_eq_orthoPolar_of_completeSkeleton {P : Type*}
    [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplemented P]
    (hCL : CompleteLattice (Skeleton P)) (hle : hCL.toPartialOrder = Skeleton.instPartialOrder)
    (A : Set P) :
    ∃ b : P, elemPolar b = orthoPolar A := by
  let B : Set (Skeleton P) := Skeleton.ofCompl '' A
  let s : Skeleton P := @sInf (Skeleton P) hCL.toInfSet B
  have hs_glb : IsGLB B s :=
    (partialOrder_isGLB_congr hle).mp (@isGLB_sInf (Skeleton P) hCL.toCompleteSemilatticeInf B)
  have hP_glb : IsGLB ((↑) '' B : Set P) (s : P) := (isGLB_of_isGLB_skeleton hs_glb).2
  refine ⟨(s : P)ᶜ, ?_⟩
  ext x
  rw [elemPolar_eq_Iic_compl, Set.mem_Iic, s.coe_compl_compl, mem_orthoPolar_iff]
  constructor
  · intro hxs a ha
    rw [disjoint_comm, ← le_compl_iff_disjoint]
    exact hxs.trans (hP_glb.1 ⟨Skeleton.ofCompl a, ⟨a, ha, rfl⟩, Skeleton.coe_ofCompl a⟩)
  · intro hxa
    refine hP_glb.2 ?_
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rw [Skeleton.coe_ofCompl, le_compl_iff_disjoint, disjoint_comm]
    exact hxa a ha

/-- Literal source formulation of the polar-representation lemma assuming also that skeleton
infima coincide with poset infima. -/
theorem lemma_L684_literal {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P]
    [IsPseudocomplemented P] (hCL : CompleteLattice (Skeleton P))
    (hle : hCL.toPartialOrder = Skeleton.instPartialOrder)
    (hinf : ∀ B : Set (Skeleton P),
      ∃ a : Skeleton P, IsGLB B a ∧ IsGLB ((↑) '' B : Set P) (a : P))
    (A : Set P) :
    ∃ b : P, elemPolar b = orthoPolar A := by
  let B : Set (Skeleton P) := Skeleton.ofCompl '' A
  let s : Skeleton P := @sInf (Skeleton P) hCL.toInfSet B
  have hs_glb : IsGLB B s :=
    (partialOrder_isGLB_congr hle).mp (@isGLB_sInf (Skeleton P) hCL.toCompleteSemilatticeInf B)
  obtain ⟨a, ha_sk, ha_P⟩ := hinf B
  have hsa : s = a := hs_glb.unique ha_sk
  have hP_glb : IsGLB ((↑) '' B : Set P) (s : P) := hsa ▸ ha_P
  refine ⟨(s : P)ᶜ, ?_⟩
  ext x
  rw [elemPolar_eq_Iic_compl, Set.mem_Iic, s.coe_compl_compl, mem_orthoPolar_iff]
  constructor
  · intro hxs y hy
    rw [disjoint_comm, ← le_compl_iff_disjoint]
    exact hxs.trans (hP_glb.1 ⟨Skeleton.ofCompl y, ⟨y, hy, rfl⟩, Skeleton.coe_ofCompl y⟩)
  · intro hxa
    refine hP_glb.2 ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [Skeleton.coe_ofCompl, le_compl_iff_disjoint, disjoint_comm]
    exact hxa y hy

/-- Generalized characterization of closed subsets: when `Skeleton P` is a complete lattice,
every `A : OrthogonalityClosed P` is a singleton polar `OrthogonalityClosed.ofElemPolar x`. -/
theorem cor2_generalized {P : Type*} [PartialOrder P] [OrderBot P] [Compl P]
    [IsPseudocomplemented P] (hCL : CompleteLattice (Skeleton P))
    (hle : hCL.toPartialOrder = Skeleton.instPartialOrder) (A : OrthogonalityClosed P) :
    ∃ x : P, A = OrthogonalityClosed.ofElemPolar x := by
  obtain ⟨x, hx⟩ := exists_elemPolar_eq_orthoPolar_of_completeSkeleton hCL hle (orthoPolar A)
  refine ⟨x, OrthogonalityClosed.ext ?_⟩
  rw [OrthogonalityClosed.coe_ofElemPolar, hx]
  exact (isClosed_orthoClosure_iff.mp A.isClosed).symm

/-- Set-level range form: `{A : Set P | (orthoClosure P).IsClosed A} = Set.range elemPolar`. -/
theorem cor2_range_generalized {P : Type*} [PartialOrder P] [OrderBot P] [Compl P]
    [IsPseudocomplemented P] (hCL : CompleteLattice (Skeleton P))
    (hle : hCL.toPartialOrder = Skeleton.instPartialOrder) :
    {A : Set P | (orthoClosure P).IsClosed A} = Set.range (elemPolar : P → Set P) := by
  ext A
  constructor
  · intro hA
    obtain ⟨x, hx⟩ := cor2_generalized hCL hle ⟨A, hA⟩
    refine ⟨x, ?_⟩
    rw [← OrthogonalityClosed.coe_ofElemPolar x]
    exact congrArg (fun C : OrthogonalityClosed P ↦ (C : Set P)) hx.symm
  · rintro ⟨x, rfl⟩
    exact isClosed_elemPolar x

/-- Literal source formulation of the closed-subset singleton-polar characterization. -/
theorem cor2_literal {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P]
    [IsPseudocomplemented P] (hCL : CompleteLattice (Skeleton P))
    (hle : hCL.toPartialOrder = Skeleton.instPartialOrder)
    (hinf : ∀ B : Set (Skeleton P),
      ∃ a : Skeleton P, IsGLB B a ∧ IsGLB ((↑) '' B : Set P) (a : P))
    (A : OrthogonalityClosed P) :
    ∃ x : P, A = OrthogonalityClosed.ofElemPolar x := by
  obtain ⟨x, hx⟩ := lemma_L684_literal hCL hle hinf (orthoPolar A)
  refine ⟨x, OrthogonalityClosed.ext ?_⟩
  rw [OrthogonalityClosed.coe_ofElemPolar, hx]
  exact (isClosed_orthoClosure_iff.mp A.isClosed).symm

private lemma orthoPolar_Iic {P : Type*} [PartialOrder P] [OrderBot P] (x : P) :
    orthoPolar (Set.Iic x) = elemPolar x := by
  ext y
  simp only [mem_orthoPolar_iff, Set.mem_Iic, mem_elemPolar_iff]
  exact ⟨fun h ↦ h x le_rfl, fun h _ hzx ↦ h.mono_right hzx⟩

private lemma ofElemPolar_compl_compl_eq {P : Type*} [PartialOrder P] [OrderBot P] [Compl P]
    [IsPseudocomplemented P] (x : P) :
    OrthogonalityClosed.ofElemPolar xᶜᶜ = OrthogonalityClosed.ofElemPolar x := by
  apply OrthogonalityClosed.ext
  rw [OrthogonalityClosed.coe_ofElemPolar, OrthogonalityClosed.coe_ofElemPolar,
    elemPolar_eq_Iic_compl, elemPolar_eq_Iic_compl, compl_compl_compl]

private lemma ofElemPolar_compl_le_iff {P : Type*} [PartialOrder P] [OrderBot P] [Compl P]
    [IsPseudocomplemented P] (u v : Skeleton P) :
    OrthogonalityClosed.ofElemPolar (u : P)ᶜ ≤ OrthogonalityClosed.ofElemPolar (v : P)ᶜ ↔
      u ≤ v := by
  rw [← OrthogonalityClosed.coe_le_coe, OrthogonalityClosed.coe_ofElemPolar,
    OrthogonalityClosed.coe_ofElemPolar, elemPolar_eq_Iic_compl, elemPolar_eq_Iic_compl,
    Skeleton.coe_compl_compl, Skeleton.coe_compl_compl, Set.Iic_subset_Iic,
    Skeleton.coe_le_coe]

private lemma ofElemPolar_compl_compl {P : Type*} [PartialOrder P] [OrderBot P] [Compl P]
    [IsPseudocomplemented P] (u : Skeleton P) :
    (OrthogonalityClosed.ofElemPolar (u : P)ᶜ)ᶜ =
      OrthogonalityClosed.ofElemPolar ((uᶜ : Skeleton P) : P)ᶜ := by
  apply OrthogonalityClosed.ext
  rw [OrthogonalityClosed.coe_compl, OrthogonalityClosed.coe_ofElemPolar,
    OrthogonalityClosed.coe_ofElemPolar, elemPolar_eq_Iic_compl, u.coe_compl_compl,
    orthoPolar_Iic, Skeleton.coe_compl, u.coe_compl_compl]

private noncomputable def closedEquivSkeletonOfSurj {P : Type*} [PartialOrder P] [OrderBot P]
    [Compl P] [IsPseudocomplemented P]
    (hsurj : ∀ A : OrthogonalityClosed P, ∃ x : P, A = OrthogonalityClosed.ofElemPolar x) :
    Skeleton P ≃o OrthogonalityClosed P :=
  let toFun : Skeleton P → OrthogonalityClosed P :=
    fun u ↦ OrthogonalityClosed.ofElemPolar (u : P)ᶜ
  let invFun : OrthogonalityClosed P → Skeleton P :=
    fun A ↦ Skeleton.ofCompl (Classical.choose (hsurj A))
  let hround : ∀ A : OrthogonalityClosed P, toFun (invFun A) = A := fun A ↦ by
    dsimp only [toFun, invFun]
    rw [Skeleton.coe_ofCompl, ofElemPolar_compl_compl_eq, ← Classical.choose_spec (hsurj A)]
  { toFun := toFun
    invFun := invFun
    left_inv := fun u ↦
      le_antisymm ((ofElemPolar_compl_le_iff _ u).mp (hround (toFun u)).le)
        ((ofElemPolar_compl_le_iff u _).mp (hround (toFun u)).ge)
    right_inv := hround
    map_rel_iff' := fun {u v} ↦ ofElemPolar_compl_le_iff u v }

/-- Order isomorphism `Skeleton P ≃o OrthogonalityClosed P` when `Skeleton P` is complete. -/
noncomputable def th_L702_orderIso_generalized {P : Type*} [PartialOrder P] [OrderBot P] [Compl P]
    [IsPseudocomplemented P] (hCL : CompleteLattice (Skeleton P))
    (hle : hCL.toPartialOrder = Skeleton.instPartialOrder) :
    Skeleton P ≃o OrthogonalityClosed P :=
  closedEquivSkeletonOfSurj (cor2_generalized hCL hle)

/-- Ortholattice isomorphism `Skeleton P ≃ₒ OrthogonalityClosed P` equipping `Skeleton P` with
the Glivenko Boolean algebra structure when `Skeleton P` is complete. -/
noncomputable def th_L702_equiv_generalized {P : Type*} [PartialOrder P] [OrderBot P] [Compl P]
    [IsPseudocomplemented P] (hCL : CompleteLattice (Skeleton P))
    (hle : hCL.toPartialOrder = Skeleton.instPartialOrder) :
    (let _ : Ortholattice (Skeleton P) :=
       @BooleanAlgebra.toOrtholattice _
         (Skeleton.booleanAlgebraOfSemilatticeInf hCL.toSemilatticeInf hle)
     Skeleton P ≃ₒ OrthogonalityClosed P) :=
  let _ : Ortholattice (Skeleton P) :=
    @BooleanAlgebra.toOrtholattice _
      (Skeleton.booleanAlgebraOfSemilatticeInf hCL.toSemilatticeInf hle)
  { toRelIso := th_L702_orderIso_generalized hCL hle
    map_compl' := fun u ↦ (ofElemPolar_compl_compl u).symm }

/-- Generalized structure theorem: when `Skeleton P` is a complete lattice,
`OrthogonalityClosed P` is a `CompleteBooleanAlgebra` sharing its existing `CompleteLattice` and
`Compl` instances. -/
@[expose, instance_reducible]
noncomputable def th_L702_completeBooleanAlgebra_generalized {P : Type*}
    [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplemented P]
    (hCL : CompleteLattice (Skeleton P)) (hle : hCL.toPartialOrder = Skeleton.instPartialOrder) :
    CompleteBooleanAlgebra (OrthogonalityClosed P) :=
  let e := th_L702_orderIso_generalized hCL hle
  let baSk := Skeleton.booleanAlgebraOfSemilatticeInf hCL.toSemilatticeInf hle
  { __ := OrthogonalityClosed.instCompleteLattice
    __ := Ortholattice.toBooleanAlgebraOfDistrib fun x y z ↦ by
      let _ : Lattice (Skeleton P) := baSk.toLattice
      rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.apply_symm_apply z,
        ← map_sup e, ← map_inf e, inf_sup_left, map_sup e, map_inf e, map_inf e] }

/-- `th_L702_completeBooleanAlgebra_generalized` preserves `CompleteLattice` definitionally. -/
theorem th_L702_completeBooleanAlgebra_toCompleteLattice {P : Type*}
    [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplemented P]
    (hCL : CompleteLattice (Skeleton P)) (hle : hCL.toPartialOrder = Skeleton.instPartialOrder) :
    (th_L702_completeBooleanAlgebra_generalized hCL hle).toCompleteLattice =
      OrthogonalityClosed.instCompleteLattice :=
  rfl

/-- `th_L702_completeBooleanAlgebra_generalized` preserves `Compl` definitionally. -/
theorem th_L702_completeBooleanAlgebra_toCompl {P : Type*}
    [PartialOrder P] [OrderBot P] [Compl P] [IsPseudocomplemented P]
    (hCL : CompleteLattice (Skeleton P)) (hle : hCL.toPartialOrder = Skeleton.instPartialOrder) :
    (th_L702_completeBooleanAlgebra_generalized hCL hle).toCompl =
      OrthogonalityClosed.instCompl :=
  rfl

/-- Literal source theorem: assuming `Skeleton P` is a complete lattice whose infima coincide with
infima in `P`, `OrthogonalityClosed P` is a `CompleteBooleanAlgebra`. -/
@[expose, instance_reducible]
noncomputable def th_L702_literal {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P]
    [IsPseudocomplemented P] (hCL : CompleteLattice (Skeleton P))
    (hle : hCL.toPartialOrder = Skeleton.instPartialOrder)
    (hinf : ∀ B : Set (Skeleton P),
      ∃ a : Skeleton P, IsGLB B a ∧ IsGLB ((↑) '' B : Set P) (a : P)) :
    CompleteBooleanAlgebra (OrthogonalityClosed P) :=
  let e : Skeleton P ≃o OrthogonalityClosed P :=
    let toFun : Skeleton P → OrthogonalityClosed P :=
      fun u ↦ OrthogonalityClosed.ofElemPolar (u : P)ᶜ
    let hsurj := cor2_literal hCL hle hinf
    let invFun : OrthogonalityClosed P → Skeleton P :=
      fun A ↦ Skeleton.ofCompl (Classical.choose (hsurj A))
    let hround : ∀ A : OrthogonalityClosed P, toFun (invFun A) = A := fun A ↦ by
      dsimp only [toFun, invFun]
      rw [Skeleton.coe_ofCompl]
      have hcc : OrthogonalityClosed.ofElemPolar (Classical.choose (hsurj A))ᶜᶜ =
          OrthogonalityClosed.ofElemPolar (Classical.choose (hsurj A)) := by
        apply OrthogonalityClosed.ext
        rw [OrthogonalityClosed.coe_ofElemPolar, OrthogonalityClosed.coe_ofElemPolar,
          elemPolar_eq_Iic_compl, elemPolar_eq_Iic_compl, compl_compl_compl]
      rw [hcc, ← Classical.choose_spec (hsurj A)]
    have hle_iff : ∀ u v : Skeleton P, toFun u ≤ toFun v ↔ u ≤ v := fun u v ↦ by
      dsimp only [toFun]
      rw [← OrthogonalityClosed.coe_le_coe, OrthogonalityClosed.coe_ofElemPolar,
        OrthogonalityClosed.coe_ofElemPolar, elemPolar_eq_Iic_compl, elemPolar_eq_Iic_compl,
        Skeleton.coe_compl_compl, Skeleton.coe_compl_compl, Set.Iic_subset_Iic,
        Skeleton.coe_le_coe]
    { toFun := toFun
      invFun := invFun
      left_inv := fun u ↦
        le_antisymm ((hle_iff _ u).mp (hround (toFun u)).le)
          ((hle_iff u _).mp (hround (toFun u)).ge)
      right_inv := hround
      map_rel_iff' := fun {u v} ↦ hle_iff u v }
  let baSk := Skeleton.booleanAlgebraOfSemilatticeInf hCL.toSemilatticeInf hle
  { __ := OrthogonalityClosed.instCompleteLattice
    __ := Ortholattice.toBooleanAlgebraOfDistrib fun x y z ↦ by
      let _ : Lattice (Skeleton P) := baSk.toLattice
      rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← e.apply_symm_apply z,
        ← map_sup e, ← map_inf e, inf_sup_left, map_sup e, map_inf e, map_inf e] }

end SkeletonInfimaAndBooleanClosed

section Ex3

/-- A ten-element bounded involutive pseudocomplemented poset whose skeleton fails to be a
meet-semilattice, yet whose closed subsets form a 16-element Boolean algebra. -/
inductive Ex3Poset : Type
  /-- Bottom element `0`. -/ | bot
  /-- Atom `a` below `e, f, g`. -/ | a
  /-- Atom `b` below `e, f, h`. -/ | b
  /-- Atom `c` below `e, g, h`. -/ | c
  /-- Atom `d` below `f, g, h`. -/ | d
  /-- Coatom `e` above `a, b, c`. -/ | e
  /-- Coatom `f` above `a, b, d`. -/ | f
  /-- Coatom `g` above `a, c, d`. -/ | g
  /-- Coatom `h` above `b, c, d`. -/ | h
  /-- Top element `1`. -/ | top
  deriving DecidableEq

namespace Ex3Poset

/-- Explicit ten-element `Fintype` enumeration of `Ex3Poset`. -/
instance instFintype : Fintype Ex3Poset where
  elems := ⟨([bot, a, b, c, d, e, f, g, h, top] : List Ex3Poset), by decide⟩
  complete x := by cases x <;> decide

/-- `Ex3Poset` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial Ex3Poset := ⟨⟨bot, top, by decide⟩⟩

/-- Boolean decision procedure for the partial order on `Ex3Poset`. -/
@[expose] def leBool : Ex3Poset → Ex3Poset → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a | .a, .e | .a, .f | .a, .g => true
  | .b, .b | .b, .e | .b, .f | .b, .h => true
  | .c, .c | .c, .e | .c, .g | .c, .h => true
  | .d, .d | .d, .f | .d, .g | .d, .h => true
  | .e, .e | .f, .f | .g, .g | .h, .h => true
  | _, _ => false

/-- Partial order on `Ex3Poset`. -/
instance instPartialOrder : PartialOrder Ex3Poset where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> simp only [leBool] at hxy <;> try contradiction
    all_goals cases z <;> revert hyz <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Definitional characterization of `≤` on `Ex3Poset`. -/
lemma le_def (x y : Ex3Poset) : (x ≤ y) = (leBool x y = true) := rfl

/-- Order characterization on `Ex3Poset` via `Ex3Poset.leBool`. -/
@[simp, grind =]
lemma le_iff_leBool_eq_true {x y : Ex3Poset} : x ≤ y ↔ leBool x y = true := Iff.rfl

/-- Decidable `≤` relation on `Ex3Poset`. -/
instance instDecidableLE : DecidableLE Ex3Poset :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded order instance on `Ex3Poset`. -/
instance instBoundedOrder : BoundedOrder Ex3Poset where
  top := .top
  bot := .bot
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl

/-- Bottom element of `Ex3Poset` is `Ex3Poset.bot`. -/
@[simp] lemma bot_eq : (⊥ : Ex3Poset) = .bot := rfl

/-- Top element of `Ex3Poset` is `Ex3Poset.top`. -/
@[simp] lemma top_eq : (⊤ : Ex3Poset) = .top := rfl

/-- Pseudocomplement operation on `Ex3Poset`. -/
instance instCompl : Compl Ex3Poset where
  compl
    | .bot => .top
    | .a => .h
    | .b => .g
    | .c => .f
    | .d => .e
    | .e => .d
    | .f => .c
    | .g => .b
    | .h => .a
    | .top => .bot

/-- Pseudocomplement value at `Ex3Poset.a`. -/
@[simp] lemma compl_a : (Ex3Poset.a)ᶜ = .h := rfl
/-- Pseudocomplement value at `Ex3Poset.b`. -/
@[simp] lemma compl_b : (Ex3Poset.b)ᶜ = .g := rfl
/-- Pseudocomplement value at `Ex3Poset.c`. -/
@[simp] lemma compl_c : (Ex3Poset.c)ᶜ = .f := rfl
/-- Pseudocomplement value at `Ex3Poset.d`. -/
@[simp] lemma compl_d : (Ex3Poset.d)ᶜ = .e := rfl
/-- Pseudocomplement value at `Ex3Poset.e`. -/
@[simp] lemma compl_e : (Ex3Poset.e)ᶜ = .d := rfl
/-- Pseudocomplement value at `Ex3Poset.f`. -/
@[simp] lemma compl_f : (Ex3Poset.f)ᶜ = .c := rfl
/-- Pseudocomplement value at `Ex3Poset.g`. -/
@[simp] lemma compl_g : (Ex3Poset.g)ᶜ = .b := rfl
/-- Pseudocomplement value at `Ex3Poset.h`. -/
@[simp] lemma compl_h : (Ex3Poset.h)ᶜ = .a := rfl

/-- `Ex3Poset` is a pseudocomplemented poset. -/
instance instIsPseudocomplemented : IsPseudocomplemented Ex3Poset where
  le_compl_iff_disjoint x y := by
    constructor
    · intro hy z hzx hzy
      change z ≤ .bot
      cases x <;> cases y <;> cases z <;> revert hy hzx hzy <;> decide
    · intro h
      have h' : ∀ z : Ex3Poset, z ≤ x → z ≤ y → z ≤ .bot := fun z hzx hzy ↦ h hzx hzy
      cases x <;> cases y <;> revert h' <;> decide

end Ex3Poset

/-- Every element of `Ex3Poset` satisfies `xᶜᶜ = x`. -/
theorem ex3_compl_compl (x : Ex3Poset) : xᶜᶜ = x := by
  cases x <;> rfl

/-- The pair `{.e, .f}` has no greatest lower bound in `Ex3Poset`. -/
theorem ex3_not_exists_inf_ef : ¬ ∃ z : Ex3Poset, IsGLB ({Ex3Poset.e, .f} : Set Ex3Poset) z := by
  rintro ⟨z, hz⟩
  have haz : Ex3Poset.a ≤ z := hz.2 (by rintro w (rfl | rfl) <;> decide)
  have hbz : Ex3Poset.b ≤ z := hz.2 (by rintro w (rfl | rfl) <;> decide)
  have hze : z ≤ Ex3Poset.e := hz.1 (Set.mem_insert Ex3Poset.e {.f})
  have hzf : z ≤ Ex3Poset.f := hz.1 (Set.mem_insert_of_mem Ex3Poset.e rfl)
  cases z <;> revert haz hbz hze hzf <;> decide

/-- The pair `{.a, .b}` has no least upper bound in `Ex3Poset`. -/
theorem ex3_not_exists_sup_ab : ¬ ∃ z : Ex3Poset, IsLUB ({Ex3Poset.a, .b} : Set Ex3Poset) z := by
  rintro ⟨z, hz⟩
  have hze : z ≤ Ex3Poset.e := hz.2 (by rintro w (rfl | rfl) <;> decide)
  have hzf : z ≤ Ex3Poset.f := hz.2 (by rintro w (rfl | rfl) <;> decide)
  have haz : Ex3Poset.a ≤ z := hz.1 (Set.mem_insert Ex3Poset.a {.b})
  have hbz : Ex3Poset.b ≤ z := hz.1 (Set.mem_insert_of_mem Ex3Poset.a rfl)
  cases z <;> revert hze hzf haz hbz <;> decide

/-- In `Skeleton Ex3Poset`, the elements `ofCompl .d` (`e`) and `ofCompl .c` (`f`) have no
greatest lower bound. -/
theorem ex3_skeleton_not_exists_inf :
    ¬ ∃ z : Skeleton Ex3Poset,
      IsGLB ({Skeleton.ofCompl .d, Skeleton.ofCompl .c} : Set (Skeleton Ex3Poset)) z := by
  rintro ⟨z, hz⟩
  refine ex3_not_exists_inf_ef ⟨(z : Ex3Poset), ?_⟩
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro y (rfl | rfl)
    · have := Skeleton.coe_le_coe.mpr (hz.1 (Set.mem_insert _ _))
      rwa [Skeleton.coe_ofCompl, Ex3Poset.compl_d] at this
    · have := Skeleton.coe_le_coe.mpr (hz.1 (Set.mem_insert_of_mem _ rfl))
      rwa [Skeleton.coe_ofCompl, Ex3Poset.compl_c] at this
  · have hw' : Skeleton.ofCompl wᶜ ∈ lowerBounds
        ({Skeleton.ofCompl .d, Skeleton.ofCompl .c} : Set (Skeleton Ex3Poset)) := by
      rintro u (rfl | rfl)
      · rw [← Skeleton.coe_le_coe, Skeleton.coe_ofCompl, Skeleton.coe_ofCompl,
          ex3_compl_compl, Ex3Poset.compl_d]
        exact hw (Set.mem_insert Ex3Poset.e {.f})
      · rw [← Skeleton.coe_le_coe, Skeleton.coe_ofCompl, Skeleton.coe_ofCompl,
          ex3_compl_compl, Ex3Poset.compl_c]
        exact hw (Set.mem_insert_of_mem Ex3Poset.e rfl)
    have hle := Skeleton.coe_le_coe.mpr (hz.2 hw')
    rwa [Skeleton.coe_ofCompl, ex3_compl_compl] at hle

/-- In `Skeleton Ex3Poset`, the elements `ofCompl .h` (`a`) and `ofCompl .g` (`b`) have no
least upper bound. -/
theorem ex3_skeleton_not_exists_sup :
    ¬ ∃ z : Skeleton Ex3Poset,
      IsLUB ({Skeleton.ofCompl .h, Skeleton.ofCompl .g} : Set (Skeleton Ex3Poset)) z := by
  rintro ⟨z, hz⟩
  refine ex3_not_exists_sup_ab ⟨(z : Ex3Poset), ?_⟩
  refine ⟨?_, fun w hw ↦ ?_⟩
  · rintro y (rfl | rfl)
    · have := Skeleton.coe_le_coe.mpr (hz.1 (Set.mem_insert _ _))
      rwa [Skeleton.coe_ofCompl, Ex3Poset.compl_h] at this
    · have := Skeleton.coe_le_coe.mpr (hz.1 (Set.mem_insert_of_mem _ rfl))
      rwa [Skeleton.coe_ofCompl, Ex3Poset.compl_g] at this
  · have hw' : Skeleton.ofCompl wᶜ ∈ upperBounds
        ({Skeleton.ofCompl .h, Skeleton.ofCompl .g} : Set (Skeleton Ex3Poset)) := by
      rintro u (rfl | rfl)
      · rw [← Skeleton.coe_le_coe, Skeleton.coe_ofCompl, Skeleton.coe_ofCompl,
          ex3_compl_compl, Ex3Poset.compl_h]
        exact hw (Set.mem_insert Ex3Poset.a {.b})
      · rw [← Skeleton.coe_le_coe, Skeleton.coe_ofCompl, Skeleton.coe_ofCompl,
          ex3_compl_compl, Ex3Poset.compl_g]
        exact hw (Set.mem_insert_of_mem Ex3Poset.a rfl)
    have hle := Skeleton.coe_le_coe.mpr (hz.2 hw')
    rwa [Skeleton.coe_ofCompl, ex3_compl_compl] at hle

/-- `Skeleton Ex3Poset` admits no `SemilatticeInf` structure extending
`Skeleton.instPartialOrder`. -/
theorem ex3_not_exists_semilatticeInf_skeleton :
    ¬ ∃ h : SemilatticeInf (Skeleton Ex3Poset),
      h.toPartialOrder = Skeleton.instPartialOrder := by
  rintro ⟨h, hle⟩
  refine ex3_skeleton_not_exists_inf ⟨h.inf (Skeleton.ofCompl .d) (Skeleton.ofCompl .c), ?_⟩
  have hglb : @IsGLB _ h.toPartialOrder.toLE
      ({Skeleton.ofCompl .d, Skeleton.ofCompl .c} : Set (Skeleton Ex3Poset))
      (h.inf (Skeleton.ofCompl .d) (Skeleton.ofCompl .c)) := by
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro u (rfl | rfl)
      · exact @SemilatticeInf.inf_le_left _ h _ _
      · exact @SemilatticeInf.inf_le_right _ h _ _
    · exact @SemilatticeInf.le_inf _ h _ _ _ (hw (Set.mem_insert _ _))
        (hw (Set.mem_insert_of_mem _ rfl))
  exact (partialOrder_isGLB_congr hle).mp hglb

private def ex3Atom : Fin 4 → Ex3Poset
  | 0 => .a
  | 1 => .b
  | 2 => .c
  | 3 => .d

private lemma ex3_not_le_compl_iff {x : Ex3Poset} {i : Fin 4} :
    ¬ x ≤ (ex3Atom i)ᶜ ↔ ex3Atom i ≤ x := by
  fin_cases i <;> cases x <;> decide

private lemma ex3_le_compl_iff_atoms {x y : Ex3Poset} :
    x ≤ yᶜ ↔ ∀ i : Fin 4, ex3Atom i ≤ y → x ≤ (ex3Atom i)ᶜ := by
  cases x <;> cases y <;> decide

private lemma ex3_disjoint_atom_iff {i j : Fin 4} :
    Disjoint (ex3Atom i) (ex3Atom j) ↔ i ≠ j := by
  rw [← le_compl_iff_disjoint]
  fin_cases i <;> fin_cases j <;> decide

private lemma ex3_mem_closed_iff (A : OrthogonalityClosed Ex3Poset) (x : Ex3Poset) :
    x ∈ A ↔ ∀ i : Fin 4, ex3Atom i ∉ A → x ≤ (ex3Atom i)ᶜ := by
  constructor
  · intro hx i hi
    refine by_contra fun hnc ↦ hi ?_
    have hix : ex3Atom i ≤ x := ex3_not_le_compl_iff.mp hnc
    have hc : (A : Set Ex3Poset) = orthoPolar (orthoPolar A) :=
      (isClosed_orthoClosure_iff.mp A.isClosed).symm
    rw [← OrthogonalityClosed.mem_coe, hc, mem_orthoPolar_iff] at hx ⊢
    exact fun y hy ↦ (hx y hy).mono_left hix
  · intro h
    have hc : (A : Set Ex3Poset) = orthoPolar (orthoPolar A) :=
      (isClosed_orthoClosure_iff.mp A.isClosed).symm
    rw [← OrthogonalityClosed.mem_coe, hc, mem_orthoPolar_iff]
    intro y hy
    rw [disjoint_comm, ← le_compl_iff_disjoint, ex3_le_compl_iff_atoms]
    intro i hiy
    refine h i fun hiA ↦ ?_
    rw [mem_orthoPolar_iff] at hy
    have hbot : ex3Atom i = .bot := le_bot_iff.mp (hy (ex3Atom i) hiA hiy le_rfl)
    fin_cases i <;> revert hbot <;> decide

/-- Explicit ortholattice isomorphism `OrthogonalityClosed Ex3Poset ≃ₒ Set (Fin 4)` exhibiting
`OrthogonalityClosed Ex3Poset` as a 16-element Boolean algebra. -/
noncomputable def ex3ClosedEquiv : OrthogonalityClosed Ex3Poset ≃ₒ Set (Fin 4) where
  toFun A := {i : Fin 4 | ex3Atom i ∈ A}
  invFun S := OrthogonalityClosed.ofOrthoPolar (ex3Atom '' Sᶜ)
  left_inv A := by
    apply SetLike.ext
    intro x
    change x ∈ OrthogonalityClosed.ofOrthoPolar (ex3Atom '' ({i : Fin 4 | ex3Atom i ∈ A})ᶜ) ↔
      x ∈ A
    rw [← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_ofOrthoPolar, mem_orthoPolar_iff,
      ex3_mem_closed_iff A x]
    constructor
    · intro h i hi
      rw [le_compl_iff_disjoint, disjoint_comm]
      exact h (ex3Atom i) ⟨i, hi, rfl⟩
    · rintro h _ ⟨i, hi, rfl⟩
      rw [disjoint_comm, ← le_compl_iff_disjoint]
      exact h i hi
  right_inv S := by
    ext i
    change ex3Atom i ∈ OrthogonalityClosed.ofOrthoPolar (ex3Atom '' Sᶜ) ↔ i ∈ S
    rw [← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_ofOrthoPolar, mem_orthoPolar_iff]
    constructor
    · intro h
      by_contra hi
      exact (ex3_disjoint_atom_iff.mp (h (ex3Atom i) ⟨i, hi, rfl⟩)) rfl
    · rintro hi _ ⟨j, hj, rfl⟩
      exact ex3_disjoint_atom_iff.mpr fun hij ↦ hj (hij ▸ hi)
  map_rel_iff' := by
    intro A B
    constructor
    · intro h x hx
      rw [OrthogonalityClosed.mem_coe, ex3_mem_closed_iff] at hx ⊢
      exact fun i hi ↦ hx i fun hiA ↦ hi (h hiA)
    · intro h i hi
      exact h hi
  map_compl' A := by
    ext i
    change ex3Atom i ∈ Aᶜ ↔ i ∉ ({j : Fin 4 | ex3Atom j ∈ A} : Set (Fin 4))
    rw [← OrthogonalityClosed.mem_coe, OrthogonalityClosed.coe_compl, mem_orthoPolar_iff,
      Set.mem_ofPred_eq]
    constructor
    · intro h hiA
      have hbot : ex3Atom i = .bot := disjoint_self.mp (h (ex3Atom i) hiA)
      fin_cases i <;> revert hbot <;> decide
    · intro hi x hx
      rw [← le_compl_iff_disjoint]
      exact (ex3_mem_closed_iff A x).mp hx i hi

/-- `Fintype` instance on `OrthogonalityClosed Ex3Poset` transferred from `Set (Fin 4)`. -/
noncomputable instance Ex3Poset.instFintypeClosed : Fintype (OrthogonalityClosed Ex3Poset) :=
  Fintype.ofEquiv (Set (Fin 4)) ex3ClosedEquiv.symm.toEquiv

/-- `OrthogonalityClosed Ex3Poset` has cardinality 16. -/
theorem ex3_card_closed : Fintype.card (OrthogonalityClosed Ex3Poset) = 16 := by
  rw [Fintype.card_congr ex3ClosedEquiv.toEquiv, Fintype.card_set, Fintype.card_fin]
  decide

/-- Every principal ideal `Set.Iic p` (`p : Ex3Poset`) is closed under `orthoClosure Ex3Poset`. -/
theorem ex3_isClosed_Iic (p : Ex3Poset) : (orthoClosure Ex3Poset).IsClosed (Set.Iic p) := by
  rw [← ex3_compl_compl p, ← elemPolar_eq_Iic_compl]
  exact isClosed_elemPolar pᶜ

private lemma ex3_isClosed_inter_Iic (p q : Ex3Poset) :
    (orthoClosure Ex3Poset).IsClosed (Set.Iic p ∩ Set.Iic q) :=
  Set.sInter_pair _ _ ▸ isClosed_sInter (by rintro _ (rfl | rfl) <;> exact ex3_isClosed_Iic _)

/-- `{Ex3Poset.bot, .a, .b}` is closed under `orthoClosure Ex3Poset`. -/
theorem ex3_isClosed_bot_a_b :
    (orthoClosure Ex3Poset).IsClosed ({Ex3Poset.bot, .a, .b} : Set Ex3Poset) := by
  have h : ({Ex3Poset.bot, .a, .b} : Set Ex3Poset) = Set.Iic .e ∩ Set.Iic .f := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Iic]
    cases z <;> decide
  exact h ▸ ex3_isClosed_inter_Iic .e .f

/-- `{Ex3Poset.bot, .a, .c}` is closed under `orthoClosure Ex3Poset`. -/
theorem ex3_isClosed_bot_a_c :
    (orthoClosure Ex3Poset).IsClosed ({Ex3Poset.bot, .a, .c} : Set Ex3Poset) := by
  have h : ({Ex3Poset.bot, .a, .c} : Set Ex3Poset) = Set.Iic .e ∩ Set.Iic .g := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Iic]
    cases z <;> decide
  exact h ▸ ex3_isClosed_inter_Iic .e .g

/-- `{Ex3Poset.bot, .a, .d}` is closed under `orthoClosure Ex3Poset`. -/
theorem ex3_isClosed_bot_a_d :
    (orthoClosure Ex3Poset).IsClosed ({Ex3Poset.bot, .a, .d} : Set Ex3Poset) := by
  have h : ({Ex3Poset.bot, .a, .d} : Set Ex3Poset) = Set.Iic .f ∩ Set.Iic .g := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Iic]
    cases z <;> decide
  exact h ▸ ex3_isClosed_inter_Iic .f .g

/-- `{Ex3Poset.bot, .b, .c}` is closed under `orthoClosure Ex3Poset`. -/
theorem ex3_isClosed_bot_b_c :
    (orthoClosure Ex3Poset).IsClosed ({Ex3Poset.bot, .b, .c} : Set Ex3Poset) := by
  have h : ({Ex3Poset.bot, .b, .c} : Set Ex3Poset) = Set.Iic .e ∩ Set.Iic .h := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Iic]
    cases z <;> decide
  exact h ▸ ex3_isClosed_inter_Iic .e .h

/-- `{Ex3Poset.bot, .b, .d}` is closed under `orthoClosure Ex3Poset`. -/
theorem ex3_isClosed_bot_b_d :
    (orthoClosure Ex3Poset).IsClosed ({Ex3Poset.bot, .b, .d} : Set Ex3Poset) := by
  have h : ({Ex3Poset.bot, .b, .d} : Set Ex3Poset) = Set.Iic .f ∩ Set.Iic .h := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Iic]
    cases z <;> decide
  exact h ▸ ex3_isClosed_inter_Iic .f .h

/-- `{Ex3Poset.bot, .c, .d}` is closed under `orthoClosure Ex3Poset`. -/
theorem ex3_isClosed_bot_c_d :
    (orthoClosure Ex3Poset).IsClosed ({Ex3Poset.bot, .c, .d} : Set Ex3Poset) := by
  have h : ({Ex3Poset.bot, .c, .d} : Set Ex3Poset) = Set.Iic .g ∩ Set.Iic .h := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Iic]
    cases z <;> decide
  exact h ▸ ex3_isClosed_inter_Iic .g .h

private lemma ex3ClosedEquiv_symm_coe (S : Set (Fin 4)) :
    (ex3ClosedEquiv.symm S : Set Ex3Poset) = orthoPolar (ex3Atom '' Sᶜ) :=
  OrthogonalityClosed.coe_ofOrthoPolar _

/-- Complete classification of the 16 orthogonality-closed subsets of `Ex3Poset`: the 10
principal ideals `Set.Iic p` together with the 6 two-atom sets `{.bot, x, y}`. -/
theorem ex3_closed_classification (A : OrthogonalityClosed Ex3Poset) :
    (∃ p : Ex3Poset, (A : Set Ex3Poset) = Set.Iic p) ∨
      (A : Set Ex3Poset) = {Ex3Poset.bot, .a, .b} ∨
      (A : Set Ex3Poset) = {Ex3Poset.bot, .a, .c} ∨
      (A : Set Ex3Poset) = {Ex3Poset.bot, .a, .d} ∨
      (A : Set Ex3Poset) = {Ex3Poset.bot, .b, .c} ∨
      (A : Set Ex3Poset) = {Ex3Poset.bot, .b, .d} ∨
      (A : Set Ex3Poset) = {Ex3Poset.bot, .c, .d} := by
  classical
  have hS : (A : Set Ex3Poset) = (ex3ClosedEquiv.symm (ex3ClosedEquiv A) : Set Ex3Poset) :=
    congrArg (fun C : OrthogonalityClosed Ex3Poset ↦ (C : Set Ex3Poset))
      (ex3ClosedEquiv.symm_apply_apply A).symm
  rw [hS]
  have hcheck : ∀ b0 b1 b2 b3 : Bool,
      let S : Set (Fin 4) := {i | match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3}
      (∃ p : Ex3Poset, (ex3ClosedEquiv.symm S : Set Ex3Poset) = Set.Iic p) ∨
        (ex3ClosedEquiv.symm S : Set Ex3Poset) = {Ex3Poset.bot, .a, .b} ∨
        (ex3ClosedEquiv.symm S : Set Ex3Poset) = {Ex3Poset.bot, .a, .c} ∨
        (ex3ClosedEquiv.symm S : Set Ex3Poset) = {Ex3Poset.bot, .a, .d} ∨
        (ex3ClosedEquiv.symm S : Set Ex3Poset) = {Ex3Poset.bot, .b, .c} ∨
        (ex3ClosedEquiv.symm S : Set Ex3Poset) = {Ex3Poset.bot, .b, .d} ∨
        (ex3ClosedEquiv.symm S : Set Ex3Poset) = {Ex3Poset.bot, .c, .d} := by
    intro b0 b1 b2 b3
    have hmem : ∀ x : Ex3Poset,
        x ∈ (ex3ClosedEquiv.symm
          {i : Fin 4 | match i with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3} : Set Ex3Poset) ↔
        (b0 = false → x ≤ .h) ∧ (b1 = false → x ≤ .g) ∧ (b2 = false → x ≤ .f) ∧
          (b3 = false → x ≤ .e) := by
      intro x
      rw [ex3ClosedEquiv_symm_coe, mem_orthoPolar_iff]
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_ofPred_eq,
        forall_exists_index, and_imp]
      constructor
      · intro h
        refine ⟨fun hb0 ↦ ?_, fun hb1 ↦ ?_, fun hb2 ↦ ?_, fun hb3 ↦ ?_⟩
        · rw [← Ex3Poset.compl_a, le_compl_iff_disjoint, disjoint_comm]
          exact h .a 0 (by simp [hb0]) rfl
        · rw [← Ex3Poset.compl_b, le_compl_iff_disjoint, disjoint_comm]
          exact h .b 1 (by simp [hb1]) rfl
        · rw [← Ex3Poset.compl_c, le_compl_iff_disjoint, disjoint_comm]
          exact h .c 2 (by simp [hb2]) rfl
        · rw [← Ex3Poset.compl_d, le_compl_iff_disjoint, disjoint_comm]
          exact h .d 3 (by simp [hb3]) rfl
      · intro ⟨h0, h1, h2, h3⟩ _ i hi rfl
        fin_cases i <;> rw [disjoint_comm, ← le_compl_iff_disjoint]
        · exact h0 (by simpa using hi)
        · exact h1 (by simpa using hi)
        · exact h2 (by simpa using hi)
        · exact h3 (by simpa using hi)
    rcases b0 with _ | _ <;> rcases b1 with _ | _ <;>
      rcases b2 with _ | _ <;> rcases b3 with _ | _
    · left; refine ⟨.bot, ?_⟩; ext x; rw [hmem, Set.mem_Iic]; cases x <;> decide
    · left; refine ⟨.d, ?_⟩; ext x; rw [hmem, Set.mem_Iic]; cases x <;> decide
    · left; refine ⟨.c, ?_⟩; ext x; rw [hmem, Set.mem_Iic]; cases x <;> decide
    · right; right; right; right; right; right
      ext x; rw [hmem]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases x <;> decide
    · left; refine ⟨.b, ?_⟩; ext x; rw [hmem, Set.mem_Iic]; cases x <;> decide
    · right; right; right; right; right; left
      ext x; rw [hmem]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases x <;> decide
    · right; right; right; right; left
      ext x; rw [hmem]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases x <;> decide
    · left; refine ⟨.h, ?_⟩; ext x; rw [hmem, Set.mem_Iic]; cases x <;> decide
    · left; refine ⟨.a, ?_⟩; ext x; rw [hmem, Set.mem_Iic]; cases x <;> decide
    · right; right; right; left
      ext x; rw [hmem]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases x <;> decide
    · right; right; left
      ext x; rw [hmem]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases x <;> decide
    · left; refine ⟨.g, ?_⟩; ext x; rw [hmem, Set.mem_Iic]; cases x <;> decide
    · right; left
      ext x; rw [hmem]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases x <;> decide
    · left; refine ⟨.f, ?_⟩; ext x; rw [hmem, Set.mem_Iic]; cases x <;> decide
    · left; refine ⟨.e, ?_⟩; ext x; rw [hmem, Set.mem_Iic]; cases x <;> decide
    · left; refine ⟨.top, ?_⟩; ext x; rw [hmem, Set.mem_Iic]; cases x <;> decide
  have hS_eq : ex3ClosedEquiv A =
      {i : Fin 4 | match i with
        | 0 => decide ((0 : Fin 4) ∈ ex3ClosedEquiv A)
        | 1 => decide ((1 : Fin 4) ∈ ex3ClosedEquiv A)
        | 2 => decide ((2 : Fin 4) ∈ ex3ClosedEquiv A)
        | 3 => decide ((3 : Fin 4) ∈ ex3ClosedEquiv A)} := by
    ext i; fin_cases i <;> simp
  rw [hS_eq]
  exact hcheck _ _ _ _

/-- `OrthogonalityClosed Ex3Poset` is a `CompleteBooleanAlgebra` sharing its existing
`CompleteLattice` and `Compl` instances. -/
@[expose, instance_reducible]
noncomputable def ex3Closed_completeBooleanAlgebra :
    CompleteBooleanAlgebra (OrthogonalityClosed Ex3Poset) :=
  { __ := OrthogonalityClosed.instCompleteLattice
    __ := Ortholattice.toBooleanAlgebraOfDistrib fun x y z ↦ by
      rw [← ex3ClosedEquiv.symm_apply_apply x, ← ex3ClosedEquiv.symm_apply_apply y,
        ← ex3ClosedEquiv.symm_apply_apply z, ← map_sup ex3ClosedEquiv.symm,
        ← map_inf ex3ClosedEquiv.symm, inf_sup_left, map_sup ex3ClosedEquiv.symm,
        map_inf ex3ClosedEquiv.symm, map_inf ex3ClosedEquiv.symm] }

end Ex3

end Papers.arxiv_2404_13361
