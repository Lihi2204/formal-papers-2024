module

/- Source paper attribution (adapted work):
   Adapted from: Marco Castelli, "On commutative set-theoretic solutions of the
   Pentagon Equation", arXiv:2404.13758 (v1, 2024-04-21),
   https://arxiv.org/abs/2404.13758v1. Copyright (c) 2024 Marco Castelli, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4
   formalization and adaptations; no endorsement by the original author is
   implied.
-/

public import PaperLib.Algebra.YangBaxter.PentagonEquation

/-!
# Section 1: Basic Definitions and Results

Paper-level Section 1 results and concrete instantiations for set-theoretic solutions of the
pentagon equation, building on the shared foundations in
`PaperLib.Algebra.YangBaxter.PentagonEquation`.

## Main declarations

- `Papers.arxiv_2404_13758.isSolution_iff_semigroup_and_theta`,
  `Papers.arxiv_2404_13758.isSolution_iff_exists_semigroup`,
  `Papers.arxiv_2404_13758.IsSolution.theta_equations`: bundled equational characterizations of
  `Pentagon.IsSolution` via associativity of `Pentagon.mul` and the `Pentagon.theta` identities,
  with the third equation expressed as map composition.
- `Papers.arxiv_2404_13758.idemEndMap_isSolution`,
  `Papers.arxiv_2404_13758.idemEndMap_example_bool`,
  `Papers.arxiv_2404_13758.idemEndMap_example_nat`: general pentagon solution theorem and
  concrete `[Nontrivial]` instantiations of `Pentagon.idemEndMap` on
  `Semigroup.LeftZeroSemigroup Bool` and `(ℕ, *)`.
- `Papers.arxiv_2404_13758.elemAbelianTwoMap_bijective`,
  `Papers.arxiv_2404_13758.elemAbelianTwoMap_solOrder_eq_two`,
  `Papers.arxiv_2404_13758.elemAbelianTwoMap_isSolution_and_bijective`,
  `Papers.arxiv_2404_13758.elemAbelianTwoMap_zmodProd_example`: bijectivity, solution order $2$
  on nontrivial exponent-$2$ additive groups, associated permutation group isomorphism, and
  concrete `ZMod 2 × ZMod 2` verification for `Pentagon.elemAbelianTwoMap`.
- `Papers.arxiv_2404_13758.commIdemMap_isSolution`,
  `Papers.arxiv_2404_13758.commIdemMap_example_zmod`: general pentagon solution theorem and
  concrete `[Nontrivial]` instantiation of `Pentagon.commIdemMap` via nontrivial commuting
  idempotent maps on `ZMod 6`.
- `Papers.arxiv_2404_13758.involutive_isCommutative_and_isNondegenerate`,
  `Papers.arxiv_2404_13758.elemAbelianTwoMap_zmodProd_involutive_verified`: bundled commutativity
  and non-degeneracy of involutive solutions, verified on `ZMod 2 × ZMod 2`.
- `Papers.arxiv_2404_13758.leftZero_isCommutative_and_bijective_iff`,
  `Papers.arxiv_2404_13758.IsSolution.isCommutative_and_bijective_iff_of_isLeftZeroSemigroup`:
  commutativity and bijectivity-iff-non-degeneracy for maps and solutions on left-zero semigroups.
- `Papers.arxiv_2404_13758.SolEquiv.semigroup_and_assocPermGroup_iso`: solution equivalences
  induce isomorphisms of both underlying semigroups and associated permutation groups.
- `Papers.arxiv_2404_13758.isSubsolution_iff_subsemigroup_closed`,
  `Papers.arxiv_2404_13758.isSubsolution_iUnion_orbits`,
  `Papers.arxiv_2404_13758.isSubsolution_iUnion_orbits_of_isLeftZeroSemigroup`,
  `Papers.arxiv_2404_13758.isSubsolution_biUnion_orbits_finset`,
  `Papers.arxiv_2404_13758.leftZeroZModTwoMap`,
  `Papers.arxiv_2404_13758.isSolution_leftZeroZModTwoMap`,
  `Papers.arxiv_2404_13758.isNondegenerate_leftZeroZModTwoMap`,
  `Papers.arxiv_2404_13758.isSubsolution_orbits_finProd_example`,
  `Papers.arxiv_2404_13758.isSubsolution_orbits_natProd_example`: subsolution characterization
  and invariance under arbitrary and finite unions of `Pentagon.assocPermGroup` orbits on left-zero
  solutions, with finite and infinite concrete witnesses.

## Source correspondence

Formalizes Section 1 (`\label{eq1}`–`\label{eq3}`, `\label{primies}` a)–c), commutativity,
non-degeneracy, Colazzo--Jespers--Kubat involutive proposition, left-zero proposition,
associated permutation group example, solution isomorphism remark, subsolution characterization,
and orbit-union example generalized to arbitrary carriers) of
`main_ArXiv.tex` (`arXiv:2404.13758v1`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13758
open Pentagon

/-! ### 1. Equational Characterization of Solutions -/

section Equations
variable {S : Type*}

/-- Bundled equational characterization of a set-theoretic pentagon solution
$s : S \times S \to S \times S$ in terms of associativity of `Pentagon.mul s` and the two
`Pentagon.theta s` identities, with the third identity expressed as map composition
$\theta_{\theta_x(y)} \circ \theta_{x \cdot y} = \theta_y$. -/
theorem isSolution_iff_semigroup_and_theta (s : S × S → S × S) :
    IsSolution s ↔
      (∀ x y z : S, mul s (mul s x y) z = mul s x (mul s y z)) ∧
      (∀ x y z : S, mul s (theta s x y) (theta s (mul s x y) z) = theta s x (mul s y z)) ∧
      (∀ x y : S, theta s (theta s x y) ∘ theta s (mul s x y) = theta s y) := by
  rw [isSolution_iff_equations]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h x y ↦ funext fun z ↦ h x y z, fun h x y z ↦ congr_fun (h x y) z⟩

/-- Existential semigroup characterization of `Pentagon.IsSolution s`: $s$ satisfies the
pentagon equation iff `Pentagon.mul s` comes from a `Semigroup S` structure satisfying the two
`Pentagon.theta s` compatibility equations. -/
theorem isSolution_iff_exists_semigroup (s : S × S → S × S) :
    IsSolution s ↔
      ∃ sg : Semigroup S,
        (let _ := sg; ∀ x y : S, x * y = mul s x y) ∧
        (let _ := sg; ∀ x y z : S, theta s x y * theta s (x * y) z = theta s x (y * z)) ∧
        (let _ := sg; ∀ x y : S, theta s (theta s x y) ∘ theta s (x * y) = theta s y) := by
  rw [isSolution_iff_semigroup_and_theta]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨{ mul := mul s, mul_assoc := h1 }, fun _ _ ↦ rfl, h2, h3⟩
  · rintro ⟨sg, hmul, h2, h3⟩
    let _ := sg
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y ↦ ?_⟩
    · rw [← hmul, ← hmul, ← hmul, ← hmul, mul_assoc]
    · have h2' := h2 x y z
      rwa [hmul, hmul, hmul] at h2'
    · have h3' := h3 x y
      rwa [hmul] at h3'

/-- The `Pentagon.theta` compatibility identities in the underlying semigroup
`Pentagon.toSemigroup hs` of a pentagon solution `hs : IsSolution s`. -/
theorem IsSolution.theta_equations {s : S × S → S × S} (hs : IsSolution s) :
    let _ := toSemigroup hs
    (∀ x y z : S, theta s x y * theta s (x * y) z = theta s x (y * z)) ∧
    (∀ x y : S, theta s (theta s x y) ∘ theta s (x * y) = theta s y) := by
  let _ := toSemigroup hs
  have h := (isSolution_iff_semigroup_and_theta s).mp hs
  refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩
  · simpa only [toSemigroup_mul] using h.2.1 x y z
  · simpa only [toSemigroup_mul] using h.2.2 x y

end Equations

/-! ### 2. Standard Constructions and Concrete Instantiations -/

section Examples

/-- Example a) of `\label{primies}`: for any semigroup `S` and idempotent endomorphism
`f : S →ₙ* S`, `Pentagon.idemEndMap f` is a set-theoretic solution of the pentagon equation. -/
theorem idemEndMap_isSolution {S : Type*} [Semigroup S] (f : S →ₙ* S) (hf : f ∘ f = f) :
    IsSolution (idemEndMap f) :=
  isSolution_idemEndMap f hf

/-- Concrete `[Nontrivial]` instantiation of `Pentagon.idemEndMap` on the left-zero semigroup
`Semigroup.LeftZeroSemigroup Bool` with the constant idempotent endomorphism `⟨false⟩`. -/
theorem idemEndMap_example_bool :
    let f : Semigroup.LeftZeroSemigroup Bool →ₙ* Semigroup.LeftZeroSemigroup Bool :=
      ⟨fun _ ↦ ⟨false⟩, fun _ _ ↦ rfl⟩
    Nontrivial (Semigroup.LeftZeroSemigroup Bool) ∧
      f ∘ f = f ∧
      IsSolution (idemEndMap f) ∧
      YangBaxter.IsCommutative (idemEndMap f) ∧
      ¬ IsNondegenerate (idemEndMap f) := by
  let f : Semigroup.LeftZeroSemigroup Bool →ₙ* Semigroup.LeftZeroSemigroup Bool :=
    ⟨fun _ ↦ ⟨false⟩, fun _ _ ↦ rfl⟩
  refine ⟨inferInstance, rfl, isSolution_idemEndMap f rfl, ?_, fun hnd ↦ ?_⟩
  · exact isCommutative_of_isLeftZeroSemigroup
      (Semigroup.LeftZeroSemigroup.isLeftZeroSemigroup Bool) fun _ _ ↦ rfl
  · have hinj : (⟨true⟩ : Semigroup.LeftZeroSemigroup Bool) = ⟨false⟩ :=
      (hnd ⟨false⟩).1 (by simp only [theta_apply, idemEndMap_apply]; rfl)
    exact Bool.noConfusion (congrArg Semigroup.LeftZeroSemigroup.val hinj)

/-- Concrete `[Nontrivial]` instantiation of `Pentagon.idemEndMap` on `(ℕ, *)` with the
non-constant, non-identity idempotent endomorphism `n ↦ min n 1`. -/
theorem idemEndMap_example_nat :
    let f : ℕ →ₙ* ℕ := ⟨fun n ↦ min n 1, fun a b ↦ by
      cases a with
      | zero => simp
      | succ a =>
        cases b with
        | zero => simp
        | succ b =>
          simp [min_eq_right (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)))]⟩
    Nontrivial ℕ ∧
      f ≠ MulHom.id ℕ ∧
      f ∘ f = f ∧
      IsSolution (idemEndMap f) ∧
      YangBaxter.IsCommutative (idemEndMap f) ∧
      ¬ IsNondegenerate (idemEndMap f) := by
  let f : ℕ →ₙ* ℕ := ⟨fun n ↦ min n 1, fun a b ↦ by
    cases a with
    | zero => simp
    | succ a =>
      cases b with
      | zero => simp
      | succ b =>
        simp [min_eq_right (Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)))]⟩
  have hidem : f ∘ f = f := funext fun n ↦ by cases n <;> simp [f]
  have hs : IsSolution (idemEndMap f) := isSolution_idemEndMap f hidem
  refine ⟨inferInstance, fun h ↦ ?_, hidem, hs, ?_, fun hnd ↦ ?_⟩
  · have h2 : f 2 = 2 := DFunLike.congr_fun h 2
    simp [f] at h2
  · rw [isCommutative_iff_equations]
    refine ⟨fun x y z ↦ ?_, fun x y ↦ ?_⟩
    · simp only [mul_apply, idemEndMap_apply, mul_assoc, mul_comm y z]
    · ext z
      simp only [theta_apply, idemEndMap_apply]
  · have h12 : (1 : ℕ) = 2 := (hnd 0).1 (by simp [theta_apply, idemEndMap_apply])
    omega

/-- For any additive group `S`, the map `Pentagon.elemAbelianTwoMap (x, y) = (x, x + y)` is
bijective with explicit inverse `(x, y) ↦ (x, -x + y)`. -/
theorem elemAbelianTwoMap_bijective {S : Type*} [AddGroup S] :
    Function.Bijective (elemAbelianTwoMap (S := S)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun p ↦ (p.1, -p.1 + p.2), ?_, ?_⟩
  · rintro ⟨x, y⟩
    simp only [elemAbelianTwoMap_apply, neg_add_cancel_left]
  · rintro ⟨x, y⟩
    simp only [elemAbelianTwoMap_apply, add_neg_cancel_left]

/-- On any nontrivial additive group `S` satisfying $x + x = 0$ for all $x \in S$, the bijective
pentagon solution `Pentagon.elemAbelianTwoMap` has order $2$. -/
theorem elemAbelianTwoMap_solOrder_eq_two {S : Type*} [AddGroup S] [Nontrivial S]
    (h2 : ∀ x : S, x + x = 0) :
    solOrder (elemAbelianTwoMap_bijective (S := S)) = 2 := by
  have hdvd : solOrder (elemAbelianTwoMap_bijective (S := S)) ∣ 2 :=
    solOrder_dvd_two_of_involutive (involutive_elemAbelianTwoMap h2)
  have hne1 : solOrder (elemAbelianTwoMap_bijective (S := S)) ≠ 1 := by
    intro h1
    have hit : (elemAbelianTwoMap (S := S))^[1] = id := by
      simpa only [h1] using iterate_solOrder (elemAbelianTwoMap_bijective (S := S))
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    have heq := congr_fun hit (x, 0)
    simp only [Function.iterate_one, elemAbelianTwoMap_apply, add_zero, id_eq, Prod.mk.injEq,
      true_and] at heq
    exact hx heq
  exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).elim (fun h ↦ absurd h hne1) id

/-- For an additive commutative group `S` satisfying $x + x = 0$ for all $x \in S$,
`Pentagon.elemAbelianTwoMap` is a bijective pentagon solution whose associated permutation group
is isomorphic to `Multiplicative S`. -/
theorem elemAbelianTwoMap_isSolution_and_bijective {S : Type*} [AddCommGroup S]
    (h2 : ∀ x : S, x + x = 0) :
    IsSolution (elemAbelianTwoMap (S := S)) ∧
      Function.Bijective (elemAbelianTwoMap (S := S)) ∧
      Nonempty (Multiplicative S ≃*
        assocPermGroup (isNondegenerate_elemAbelianTwoMap (S := S))) :=
  ⟨isSolution_elemAbelianTwoMap h2, elemAbelianTwoMap_bijective,
    ⟨assocPermGroupElemAbelianTwoMapMulEquiv⟩⟩

/-- Concrete `[Nontrivial]` instantiation of `Pentagon.elemAbelianTwoMap` on `ZMod 2 × ZMod 2`:
it is a bijective, commutative, non-degenerate pentagon solution of order $2$ whose associated
permutation group is isomorphic to `Multiplicative (ZMod 2 × ZMod 2)` and has cardinality $4$. -/
theorem elemAbelianTwoMap_zmodProd_example :
    Nontrivial (ZMod 2 × ZMod 2) ∧
      IsSolution (elemAbelianTwoMap (S := ZMod 2 × ZMod 2)) ∧
      Function.Bijective (elemAbelianTwoMap (S := ZMod 2 × ZMod 2)) ∧
      solOrder (elemAbelianTwoMap_bijective (S := ZMod 2 × ZMod 2)) = 2 ∧
      YangBaxter.IsCommutative (elemAbelianTwoMap (S := ZMod 2 × ZMod 2)) ∧
      IsNondegenerate (elemAbelianTwoMap (S := ZMod 2 × ZMod 2)) ∧
      Nonempty (Multiplicative (ZMod 2 × ZMod 2) ≃*
        assocPermGroup (isNondegenerate_elemAbelianTwoMap (S := ZMod 2 × ZMod 2))) ∧
      Nat.card (assocPermGroup (isNondegenerate_elemAbelianTwoMap (S := ZMod 2 × ZMod 2))) = 4 := by
  have h2 : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := fun ⟨a, b⟩ ↦ by
    ext <;> fin_cases a <;> fin_cases b <;> rfl
  refine ⟨inferInstance, isSolution_elemAbelianTwoMap h2, elemAbelianTwoMap_bijective,
    elemAbelianTwoMap_solOrder_eq_two h2, isCommutative_elemAbelianTwoMap,
    isNondegenerate_elemAbelianTwoMap, ⟨assocPermGroupElemAbelianTwoMapMulEquiv⟩, ?_⟩
  rw [← Nat.card_congr
    (assocPermGroupElemAbelianTwoMapMulEquiv (S := ZMod 2 × ZMod 2)).toEquiv]
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]

/-- Example c) of `\label{primies}`: for any set `S` and commuting idempotent maps
`f, g : S → S`, `Pentagon.commIdemMap f g` is a set-theoretic solution of the pentagon
equation. -/
theorem commIdemMap_isSolution {S : Type*} (f g : S → S)
    (hf : f ∘ f = f) (hg : g ∘ g = g) (hfg : f ∘ g = g ∘ f) :
    IsSolution (commIdemMap f g) :=
  isSolution_commIdemMap f g hf hg hfg

/-- Concrete `[Nontrivial]` instantiation of `Pentagon.commIdemMap` on `ZMod 6` via the
nontrivial commuting idempotent maps $f(x) = 3x$ and $g(x) = 4x$. -/
theorem commIdemMap_example_zmod :
    let f : ZMod 6 → ZMod 6 := fun x ↦ 3 * x
    let g : ZMod 6 → ZMod 6 := fun x ↦ 4 * x
    Nontrivial (ZMod 6) ∧
      f ≠ id ∧ g ≠ id ∧
      f ∘ f = f ∧ g ∘ g = g ∧ f ∘ g = g ∘ f ∧
      IsSolution (commIdemMap f g) ∧
      YangBaxter.IsCommutative (commIdemMap f g) ∧
      ¬ IsNondegenerate (commIdemMap f g) := by
  let f : ZMod 6 → ZMod 6 := fun x ↦ 3 * x
  let g : ZMod 6 → ZMod 6 := fun x ↦ 4 * x
  have hff : f ∘ f = f := funext fun x ↦ by
    change 3 * (3 * x) = 3 * x
    rw [← mul_assoc, show (3 : ZMod 6) * 3 = 3 from by decide]
  have hgg : g ∘ g = g := funext fun x ↦ by
    change 4 * (4 * x) = 4 * x
    rw [← mul_assoc, show (4 : ZMod 6) * 4 = 4 from by decide]
  have hfg : f ∘ g = g ∘ f := funext fun x ↦ by
    change 3 * (4 * x) = 4 * (3 * x)
    rw [← mul_assoc, ← mul_assoc, show (3 : ZMod 6) * 4 = 0 from by decide,
      show (4 : ZMod 6) * 3 = 0 from by decide]
  refine ⟨⟨⟨0, 1, by decide⟩⟩, ?_, ?_, hff, hgg, hfg,
    isSolution_commIdemMap f g hff hgg hfg, isCommutative_commIdemMap f g, fun hnd ↦ ?_⟩
  · intro hf
    have h1 : (3 : ZMod 6) * 1 = 1 := congr_fun hf 1
    revert h1
    decide
  · intro hg
    have h1 : (4 : ZMod 6) * 1 = 1 := congr_fun hg 1
    revert h1
    decide
  · have hinj : (0 : ZMod 6) = 3 := (hnd 0).1 (by
      simp only [theta_apply, commIdemMap_apply]
      decide)
    revert hinj
    decide

end Examples

/-! ### 3. Involutive Solutions, Left-Zero Semigroups, and Isomorphisms -/

section InvolutiveLeftZeroEquiv

/-- Every involutive set-theoretic solution of the pentagon equation is both commutative and
non-degenerate. -/
theorem involutive_isCommutative_and_isNondegenerate {S : Type*} {s : S × S → S × S}
    (hs : IsSolution s) (hinv : Function.Involutive s) :
    YangBaxter.IsCommutative s ∧ IsNondegenerate s :=
  ⟨isCommutative_of_involutive hs hinv, isNondegenerate_of_involutive hs hinv⟩

/-- Concrete verification of
`Papers.arxiv_2404_13758.involutive_isCommutative_and_isNondegenerate` on
`Pentagon.elemAbelianTwoMap` over `ZMod 2 × ZMod 2`. -/
theorem elemAbelianTwoMap_zmodProd_involutive_verified :
    let s := elemAbelianTwoMap (S := ZMod 2 × ZMod 2)
    IsSolution s ∧ Function.Involutive s ∧ YangBaxter.IsCommutative s ∧ IsNondegenerate s := by
  have h2 : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := fun ⟨a, b⟩ ↦ by
    ext <;> fin_cases a <;> fin_cases b <;> rfl
  have hs := isSolution_elemAbelianTwoMap h2
  have hinv := involutive_elemAbelianTwoMap h2
  exact ⟨hs, hinv, involutive_isCommutative_and_isNondegenerate hs hinv⟩

/-- For any map $s : S \times S \to S \times S$ on a left-zero semigroup `S` satisfying
`mul s x y = x * y`, $s$ is commutative and is bijective iff it is non-degenerate. -/
theorem leftZero_isCommutative_and_bijective_iff {S : Type*} [Semigroup S]
    (hL : Semigroup.IsLeftZeroSemigroup S) {s : S × S → S × S}
    (hmul : ∀ x y : S, mul s x y = x * y) :
    YangBaxter.IsCommutative s ∧ (Function.Bijective s ↔ IsNondegenerate s) :=
  ⟨isCommutative_of_isLeftZeroSemigroup hL hmul,
    bijective_iff_isNondegenerate_of_mul_eq_fst fun x y ↦
      (hmul x y).trans (Semigroup.isLeftZeroSemigroup_iff.mp hL x y)⟩

/-- For a pentagon solution `hs : IsSolution s` whose underlying semigroup
`Pentagon.toSemigroup hs` is a left-zero semigroup, `s` is commutative and is bijective iff it is
non-degenerate. -/
theorem IsSolution.isCommutative_and_bijective_iff_of_isLeftZeroSemigroup {S : Type*}
    {s : S × S → S × S} (hs : IsSolution s)
    (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S) :
    YangBaxter.IsCommutative s ∧ (Function.Bijective s ↔ IsNondegenerate s) :=
  let _ := toSemigroup hs
  leftZero_isCommutative_and_bijective_iff hL fun x y ↦ (toSemigroup_mul hs x y).symm

/-- An isomorphism `e : YangBaxter.SolEquiv s s'` between non-degenerate pentagon solutions
induces both a semigroup isomorphism between `Pentagon.toSemigroup hs` and
`Pentagon.toSemigroup hs'` (whose underlying map is `e`) and a group isomorphism between
`Pentagon.assocPermGroup hnd` and `Pentagon.assocPermGroup hnd'` (given by conjugation by
`e.toEquiv`). -/
theorem SolEquiv.semigroup_and_assocPermGroup_iso {S S' : Type*}
    {s : S × S → S × S} {s' : S' × S' → S' × S'}
    (hs : IsSolution s) (hs' : IsSolution s')
    (hnd : IsNondegenerate s) (hnd' : IsNondegenerate s')
    (e : YangBaxter.SolEquiv s s') :
    let _ := toSemigroup hs
    let _ := toSemigroup hs'
    (∃ φ : S ≃* S', ∀ x : S, φ x = e x) ∧
      ∃ ψ : assocPermGroup hnd ≃* assocPermGroup hnd',
        ∀ g : assocPermGroup hnd,
          ((ψ g : assocPermGroup hnd') : Equiv.Perm S') =
            e.toEquiv.permCongr (g : Equiv.Perm S) := by
  let _ := toSemigroup hs
  let _ := toSemigroup hs'
  refine ⟨⟨SolEquiv.toSemigroupMulEquiv hs hs' e, fun x ↦ ?_⟩,
    ⟨SolEquiv.assocPermGroupMulEquiv hnd hnd' e, fun g ↦ ?_⟩⟩
  · exact SolEquiv.toSemigroupMulEquiv_apply hs hs' e x
  · exact SolEquiv.assocPermGroupMulEquiv_coe_apply hnd hnd' e g

end InvolutiveLeftZeroEquiv

/-! ### 4. Subsolutions and Unions of Orbits -/

section SubsolutionsAndOrbits

/-- A subset $T \subseteq S$ is a subsolution of a pentagon solution `hs : IsSolution s` iff $T$
is the carrier of a subsemigroup of `Pentagon.toSemigroup hs` closed under `Pentagon.theta s x`
for all $x \in T$. -/
theorem isSubsolution_iff_subsemigroup_closed {S : Type*} {s : S × S → S × S}
    (hs : IsSolution s) (T : Set S) :
    let _ := toSemigroup hs
    IsSubsolution s T ↔
      (∃ U : Subsemigroup S, (U : Set S) = T) ∧ ∀ x ∈ T, ∀ y ∈ T, theta s x y ∈ T :=
  isSubsolution_iff_subsemigroup_and_theta hs T

/-- Any indexed union of `Pentagon.assocPermGroup hnd`-orbits in a non-degenerate pentagon
solution `hs : IsSolution s` on a left-zero semigroup is a subsolution of `(S, s)`, without any
finiteness hypothesis on `S` or the index type `ι`. -/
theorem isSubsolution_iUnion_orbits {S : Type*} {s : S × S → S × S}
    (hs : IsSolution s) (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) {ι : Type*} (x : ι → S) :
    IsSubsolution s (⋃ i : ι, MulAction.orbit (assocPermGroup hnd) (x i)) := by
  let _ := toSemigroup hs
  have hmul : ∀ a b : S, mul s a b = a := fun a b ↦
    (toSemigroup_mul hs a b).symm.trans (Semigroup.isLeftZeroSemigroup_iff.mp hL a b)
  refine isSubsolution_of_invariant_of_mul_eq_fst hmul hnd _ fun g hg y hy ↦ ?_
  rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
  rcases MulAction.mem_orbit_iff.mp hi with ⟨h, rfl⟩
  exact Set.mem_iUnion.mpr ⟨i, MulAction.mem_orbit_iff.mpr ⟨⟨g, hg⟩ * h, mul_smul _ _ _⟩⟩

/-- Any indexed union of `Pentagon.assocPermGroup hnd`-orbits in a non-degenerate map
`s : S × S → S × S` on a left-zero semigroup `[Semigroup S]` with `mul s x y = x * y` is a
subsolution of `(S, s)`. -/
theorem isSubsolution_iUnion_orbits_of_isLeftZeroSemigroup {S : Type*} [Semigroup S]
    (hL : Semigroup.IsLeftZeroSemigroup S) {s : S × S → S × S}
    (hmul : ∀ a b : S, mul s a b = a * b) (hnd : IsNondegenerate s) {ι : Type*} (x : ι → S) :
    IsSubsolution s (⋃ i : ι, MulAction.orbit (assocPermGroup hnd) (x i)) := by
  have hfst : ∀ a b : S, mul s a b = a := fun a b ↦
    (hmul a b).trans (Semigroup.isLeftZeroSemigroup_iff.mp hL a b)
  refine isSubsolution_of_invariant_of_mul_eq_fst hfst hnd _ fun g hg y hy ↦ ?_
  rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
  rcases MulAction.mem_orbit_iff.mp hi with ⟨h, rfl⟩
  exact Set.mem_iUnion.mpr ⟨i, MulAction.mem_orbit_iff.mpr ⟨⟨g, hg⟩ * h, mul_smul _ _ _⟩⟩

/-- Finite-index specialization: for any `I : Finset ι`, the union
`⋃ i ∈ I, MulAction.orbit (assocPermGroup hnd) (x i)` in a non-degenerate pentagon solution on a
left-zero semigroup is a subsolution. -/
theorem isSubsolution_biUnion_orbits_finset {S : Type*} {s : S × S → S × S}
    (hs : IsSolution s) (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) {ι : Type*} (I : Finset ι) (x : ι → S) :
    IsSubsolution s (⋃ i ∈ I, MulAction.orbit (assocPermGroup hnd) (x i)) := by
  have hsub : (⋃ i ∈ I, MulAction.orbit (assocPermGroup hnd) (x i)) =
      ⋃ i : {i : ι // i ∈ I}, MulAction.orbit (assocPermGroup hnd) (x i.1) := by
    ext y
    simp only [Set.mem_iUnion, exists_prop, Subtype.exists]
  rw [hsub]
  exact isSubsolution_iUnion_orbits hs hL hnd fun i : {i : ι // i ∈ I} ↦ x i.1

/-- Canonical left-zero map $((a, x), (b, y)) \mapsto ((a, x), (b, x + y))$ on `X × ZMod 2`. -/
def leftZeroZModTwoMap (X : Type*) :
    (X × ZMod 2) × (X × ZMod 2) → (X × ZMod 2) × (X × ZMod 2) :=
  fun pq ↦ (pq.1, (pq.2.1, pq.1.2 + pq.2.2))

lemma leftZeroZModTwoMap_def (X : Type*) :
    leftZeroZModTwoMap X = fun pq ↦ (pq.1, (pq.2.1, pq.1.2 + pq.2.2)) := rfl

@[simp, grind =]
lemma leftZeroZModTwoMap_apply {X : Type*} (a b : X) (x y : ZMod 2) :
    leftZeroZModTwoMap X ((a, x), (b, y)) = ((a, x), (b, x + y)) := rfl

/-- `Papers.arxiv_2404_13758.leftZeroZModTwoMap X` is a set-theoretic solution of the pentagon
equation. -/
theorem isSolution_leftZeroZModTwoMap (X : Type*) :
    IsSolution (leftZeroZModTwoMap X) := by
  rw [isSolution_iff_semigroup_and_theta]
  refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun ⟨_, x⟩ ⟨_, y⟩ ↦ funext fun ⟨c, z⟩ ↦ ?_⟩
  simp only [Function.comp_apply, theta_apply, mul_apply, leftZeroZModTwoMap_apply]
  have h2 : x + x = 0 := by fin_cases x <;> rfl
  refine Prod.ext rfl ?_
  dsimp only
  rw [← add_assoc, add_right_comm x y x, h2, zero_add]

/-- `Papers.arxiv_2404_13758.leftZeroZModTwoMap X` is non-degenerate. -/
theorem isNondegenerate_leftZeroZModTwoMap (X : Type*) :
    IsNondegenerate (leftZeroZModTwoMap X) := fun ⟨_, x⟩ ↦ by
  refine Function.Involutive.bijective fun ⟨b, y⟩ ↦ ?_
  simp only [theta_apply, leftZeroZModTwoMap_apply]
  have h2 : x + x = 0 := by fin_cases x <;> rfl
  refine Prod.ext rfl ?_
  dsimp only
  rw [← add_assoc, h2, zero_add]

private lemma leftZeroZModTwoMap_assocPermGroup_fst {X : Type*}
    (g : Equiv.Perm (X × ZMod 2))
    (hg : g ∈ assocPermGroup (isNondegenerate_leftZeroZModTwoMap X)) (p : X × ZMod 2) :
    (g p).1 = p.1 := by
  induction hg using Subgroup.closure_induction generalizing p with
  | mem q hq =>
    rcases hq with ⟨⟨a, x⟩, rfl⟩
    simp only [thetaPerm_coe, theta_apply]
    change (leftZeroZModTwoMap X ((a, x), (p.1, p.2))).2.1 = p.1
    rw [leftZeroZModTwoMap_apply]
  | one => rfl
  | mul f₁ f₂ _ _ ih₁ ih₂ =>
    rw [Equiv.Perm.mul_apply, ih₁ (f₂ p), ih₂ p]
  | inv f _ ih =>
    have hinv : (f (f⁻¹ p)).1 = (f⁻¹ p).1 := ih (f⁻¹ p)
    have hfp : f (f⁻¹ p) = p := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [hfp] at hinv
    exact hinv.symm

/-- Concrete `[Nontrivial]` subsolution example built as a proper nonempty union of two
`Pentagon.assocPermGroup` orbits in the left-zero non-degenerate solution
`Papers.arxiv_2404_13758.leftZeroZModTwoMap (Fin 3)`. -/
theorem isSubsolution_orbits_finProd_example :
    let hnd := isNondegenerate_leftZeroZModTwoMap (Fin 3)
    let T : Set (Fin 3 × ZMod 2) :=
      ⋃ i ∈ ({0, 1} : Finset (Fin 3)), MulAction.orbit (assocPermGroup hnd) (i, (0 : ZMod 2))
    Nontrivial (Fin 3 × ZMod 2) ∧ T.Nonempty ∧ T ≠ Set.univ ∧
      IsSubsolution (leftZeroZModTwoMap (Fin 3)) T := by
  let hs := isSolution_leftZeroZModTwoMap (Fin 3)
  let hnd := isNondegenerate_leftZeroZModTwoMap (Fin 3)
  let T : Set (Fin 3 × ZMod 2) :=
    ⋃ i ∈ ({0, 1} : Finset (Fin 3)), MulAction.orbit (assocPermGroup hnd) (i, (0 : ZMod 2))
  have hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup (Fin 3 × ZMod 2) :=
    fun x y ↦ toSemigroup_mul hs x y
  refine ⟨inferInstance, ⟨(0, 0), ?_⟩, fun hU ↦ ?_,
    isSubsolution_biUnion_orbits_finset hs hL hnd {0, 1} fun i ↦ (i, 0)⟩
  · exact Set.mem_biUnion (by simp) (MulAction.mem_orbit_self _)
  · have hmem : ((2 : Fin 3), (0 : ZMod 2)) ∈ T := by
      dsimp only [T]
      rw [hU]
      trivial
    rcases Set.mem_iUnion₂.mp hmem with ⟨i, hi, horb⟩
    rcases MulAction.mem_orbit_iff.mp horb with ⟨g, hg⟩
    have hfst := leftZeroZModTwoMap_assocPermGroup_fst g.1 g.2 (i, (0 : ZMod 2))
    have h2i : i = 2 := hfst.symm.trans (congr_arg Prod.fst hg)
    subst h2i
    revert hi
    decide

/-- Concrete `[Nontrivial]` infinite-carrier subsolution example built as a proper nonempty union
of two `Pentagon.assocPermGroup` orbits in the left-zero non-degenerate solution
`Papers.arxiv_2404_13758.leftZeroZModTwoMap ℕ`. -/
theorem isSubsolution_orbits_natProd_example :
    let hnd := isNondegenerate_leftZeroZModTwoMap ℕ
    let T : Set (ℕ × ZMod 2) :=
      ⋃ i : Bool, MulAction.orbit (assocPermGroup hnd) (cond i 0 1, (0 : ZMod 2))
    Infinite (ℕ × ZMod 2) ∧ T.Nonempty ∧ T ≠ Set.univ ∧
      IsSubsolution (leftZeroZModTwoMap ℕ) T := by
  let hs := isSolution_leftZeroZModTwoMap ℕ
  let hnd := isNondegenerate_leftZeroZModTwoMap ℕ
  let T : Set (ℕ × ZMod 2) :=
    ⋃ i : Bool, MulAction.orbit (assocPermGroup hnd) (cond i 0 1, (0 : ZMod 2))
  have hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup (ℕ × ZMod 2) :=
    fun x y ↦ toSemigroup_mul hs x y
  refine ⟨inferInstance, ⟨(0, 0), ?_⟩, fun hU ↦ ?_,
    isSubsolution_iUnion_orbits hs hL hnd fun i ↦ (cond i 0 1, 0)⟩
  · exact Set.mem_iUnion.mpr ⟨true, MulAction.mem_orbit_self _⟩
  · have hmem : ((2 : ℕ), (0 : ZMod 2)) ∈ T := by
      dsimp only [T]
      rw [hU]
      trivial
    rcases Set.mem_iUnion.mp hmem with ⟨i, horb⟩
    rcases MulAction.mem_orbit_iff.mp horb with ⟨g, hg⟩
    have hfst := leftZeroZModTwoMap_assocPermGroup_fst g.1 g.2 (cond i 0 1, (0 : ZMod 2))
    have h2 : cond i (0 : ℕ) 1 = 2 := hfst.symm.trans (congr_arg Prod.fst hg)
    cases i <;> simp at h2

end SubsolutionsAndOrbits

end Papers.arxiv_2404_13758
