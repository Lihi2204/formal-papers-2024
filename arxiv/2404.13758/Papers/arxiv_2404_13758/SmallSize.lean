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

public import Papers.arxiv_2404_13758.LeftZeroExtension

/-!
# Section 6: Solutions on Left-Zero Semigroups Having Small Size

This module formalizes Section 6 of Marco Castelli, *On commutative set-theoretic solutions of the
Pentagon Equation* (`arXiv:2404.13758v1`), classifying commutative non-degenerate solutions of the
pentagon equation on left-zero semigroups (and, as corollaries, irretractable commutative
non-degenerate solutions) of cardinality $p$, $pq$ ($p > q$ primes), and $p^2$ ($p$ prime),
together with complete proofs that the listed model families are pairwise non-isomorphic.

## Main declarations

- `Papers.arxiv_2404_13758.propoleft_models_valid`,
  `Papers.arxiv_2404_13758.propoleft_pairwise_distinct`,
  `Papers.arxiv_2404_13758.solutions_of_prime_card`,
  `Papers.arxiv_2404_13758.irretractable_of_prime_card`: classification of the $2$ isomorphism
  classes of commutative non-degenerate left-zero solutions of prime size $p$ and uniqueness of the
  irretractable solution $(\mathbb{Z}/p\mathbb{Z}, (x, -x + y))$.
- `Papers.arxiv_2404_13758.propoleftpq_models_valid`,
  `Papers.arxiv_2404_13758.propoleftpq_pairwise_non_solEquiv`,
  `Papers.arxiv_2404_13758.solutions_of_prime_mul_card`,
  `Papers.arxiv_2404_13758.solutions_of_prime_mul_card_of_not_dvd`,
  `Papers.arxiv_2404_13758.irretractable_of_prime_mul_card`: classification of commutative
  non-degenerate left-zero solutions and irretractable solutions of size $pq$ ($p > q$ primes),
  distinguishing the non-abelian split metacyclic model when $q \mid p - 1$ from the cyclic and
  retractable families.
- `Papers.arxiv_2404_13758.propoleftp2_models_valid`,
  `Papers.arxiv_2404_13758.propoleftp2_pairwise_non_solEquiv`,
  `Papers.arxiv_2404_13758.solutions_of_prime_sq_card`,
  `Papers.arxiv_2404_13758.irretractable_of_prime_sq_card`: classification of the $4$ isomorphism
  classes of commutative non-degenerate left-zero solutions and $2$ irretractable solutions of size
  $p^2$ ($p$ prime).
- Concrete verification witnesses for sizes $p = 2$, $pq = 6$ ($2 \mid 3 - 1$),
  $pq = 15$ ($3 \nmid 5 - 1$), and $p^2 = 4$.

## Source correspondence

References labels in `main_ArXiv.tex` (`arXiv:2404.13758v1`,
Section 6, lines 595--671):

- `\label{propoleft}` (lines 599--614): `Papers.arxiv_2404_13758.propoleft_models_valid`,
  `Papers.arxiv_2404_13758.propoleft_pairwise_distinct`,
  `Papers.arxiv_2404_13758.solutions_of_prime_card`.
- Prime-size irretractable corollary (lines 616--622):
  `Papers.arxiv_2404_13758.irretractable_of_prime_card`.
- `\label{propoleftpq}` (lines 625--638): `Papers.arxiv_2404_13758.propoleftpq_models_valid`,
  `Papers.arxiv_2404_13758.propoleftpq_pairwise_non_solEquiv`,
  `Papers.arxiv_2404_13758.solutions_of_prime_mul_card`,
  `Papers.arxiv_2404_13758.solutions_of_prime_mul_card_of_not_dvd`.
- Order-$pq$ irretractable corollary (lines 641--651):
  `Papers.arxiv_2404_13758.irretractable_of_prime_mul_card`.
- `\label{propoleftp2}` (lines 655--663): `Papers.arxiv_2404_13758.propoleftp2_models_valid`,
  `Papers.arxiv_2404_13758.propoleftp2_pairwise_non_solEquiv`,
  `Papers.arxiv_2404_13758.solutions_of_prime_sq_card`.
- Order-$p^2$ irretractable corollary (lines 665--671):
  `Papers.arxiv_2404_13758.irretractable_of_prime_sq_card`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13758
open Pentagon

/-! ### 1. Structural Helpers for Small-Size Classification -/

section Helpers

private lemma isNondegenerate_id {T : Type*} :
    IsNondegenerate (id : T × T → T × T) :=
  fun _ ↦ Function.bijective_id

private lemma isCommutative_id {T : Type*} :
    YangBaxter.IsCommutative (id : T × T → T × T) :=
  isCommutative_of_mul_eq_fst fun _ _ ↦ rfl

private lemma isLeftZeroSemigroup_toSemigroup_id {T : Type*} :
    let _ := toSemigroup (isSolution_id (S := T))
    Semigroup.IsLeftZeroSemigroup T :=
  fun _ _ ↦ rfl

private lemma natCard_assocPermGroup_id {T : Type*} :
    Nat.card (assocPermGroup (isNondegenerate_id (T := T))) = 1 := by
  have hsub : Subsingleton (assocPermGroup (isNondegenerate_id (T := T))) := by
    have hall : ∀ p ∈ assocPermGroup (isNondegenerate_id (T := T)), p = 1 := by
      intro p hp
      induction hp using Subgroup.closure_induction with
      | mem q hq =>
        rcases hq with ⟨x, rfl⟩
        exact Equiv.ext fun _ ↦ rfl
      | one => rfl
      | mul a b _ _ iha ihb => rw [iha, ihb, mul_one]
      | inv a _ iha => rw [iha, inv_one]
    exact ⟨fun a b ↦ Subtype.ext ((hall a.1 a.2).trans (hall b.1 b.2).symm)⟩
  exact Nat.card_unique

private lemma natCard_assocPermGroup_addGroupNegAdd {A : Type*} [AddGroup A] :
    Nat.card (assocPermGroup (isNondegenerate_addGroupNegAddMap A)) = Nat.card A := by
  rw [← Nat.card_congr (addGroupNegAddAssocPermEquiv A).toEquiv,
    Nat.card_congr Multiplicative.toAdd]

private lemma isIrretractable_of_natCard_assocPermGroup_eq {S : Type*} [Finite S] [Nonempty S]
    {s : S × S → S × S} (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) (hcard : Nat.card (assocPermGroup hnd) = Nat.card S) :
    IsIrretractable s := by
  have hret : Nat.card (Ret hs hc) = Nat.card S :=
    (natCard_ret_eq_natCard_assocPermGroup hs hc hnd).trans hcard
  have hfinRet : Finite (Ret hs hc) := Finite.of_surjective (retMk hs hc) (retMk_surjective hs hc)
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (Ret hs hc) := Fintype.ofFinite (Ret hs hc)
  have hbij : Function.Bijective (retMk hs hc) :=
    (Fintype.bijective_iff_surjective_and_card (retMk hs hc)).mpr
      ⟨retMk_surjective hs hc, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hret]⟩
  exact (isIrretractable_iff_bijective_retMk hs hc).mpr hbij

private lemma solEquiv_id_zmod_of_natCard_assocPermGroup_eq_one {S : Type*} {s : S × S → S × S}
    (hs : IsSolution s) (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) (hG1 : Nat.card (assocPermGroup hnd) = 1)
    {k : ℕ} [NeZero k] (hcard : Nat.card S = k) :
    Nonempty (YangBaxter.SolEquiv s (id : ZMod k × ZMod k → ZMod k × ZMod k)) := by
  have hfinS : Finite S := Nat.finite_of_card_ne_zero (hcard ▸ NeZero.ne k)
  have hsubG : Subsingleton (assocPermGroup hnd) :=
    Finite.card_le_one_iff_subsingleton.mp hG1.le
  have hs_id : s = id := funext fun ⟨x, y⟩ ↦ by
    have hmul : mul s x y = x := by
      let _ := toSemigroup hs
      exact (toSemigroup_mul hs x y).symm.trans (Semigroup.isLeftZeroSemigroup_iff.mp hL x y)
    have hp1 : thetaPerm hnd x = 1 :=
      congrArg Subtype.val (Subsingleton.elim
        (⟨thetaPerm hnd x, thetaPerm_mem_assocPermGroup hnd x⟩ : assocPermGroup hnd) 1)
    have hth : theta s x y = y := by
      change (thetaPerm hnd x) y = y
      rw [hp1, Equiv.Perm.one_apply]
    exact (pair_eq_mul_theta s x y).trans (Prod.ext hmul hth)
  let _ : Fintype S := Fintype.ofFinite S
  let e : S ≃ ZMod k :=
    (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hcard])).trans
      (Fintype.equivFinOfCardEq (ZMod.card k)).symm
  exact ⟨{ toEquiv := e, map_sol x y := by rw [hs_id]; rfl }⟩

private lemma solEquiv_addGroupNegAddMap_of_mulEquiv {S : Type*} [Nonempty S]
    {s : S × S → S × S} (hs : IsSolution s) (hc : YangBaxter.IsCommutative s)
    (hnd : IsNondegenerate s) (hirr : IsIrretractable s) {A : Type*} [AddGroup A]
    (eG : assocPermGroup hnd ≃* Multiplicative A) :
    Nonempty (YangBaxter.SolEquiv s (addGroupNegAddMap A)) := by
  obtain ⟨e₁⟩ := solEquiv_groupIrretractableMap_of_assocPermGroup_mulEquiv hs hc hnd hirr eG
  exact ⟨e₁.trans (addGroupNegAddSolEquiv A).symm⟩

private lemma not_solEquiv_of_natCard_assocPermGroup_ne {S₁ S₂ : Type*}
    {s₁ : S₁ × S₁ → S₁ × S₁} {s₂ : S₂ × S₂ → S₂ × S₂}
    (hnd₁ : IsNondegenerate s₁) (hnd₂ : IsNondegenerate s₂)
    (hne : Nat.card (assocPermGroup hnd₁) ≠ Nat.card (assocPermGroup hnd₂)) :
    ¬ Nonempty (YangBaxter.SolEquiv s₁ s₂) := by
  rintro ⟨e⟩
  exact hne (Nat.card_congr (SolEquiv.assocPermGroupMulEquiv hnd₁ hnd₂ e).toEquiv)

private lemma solEquiv_cyclicLeftZero_of_prime_card {S : Type*} [Finite S] [Nonempty S]
    {s : S × S → S × S} (hs : IsSolution s)
    (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) {d m : ℕ} (hd : d.Prime) (hcardG : Nat.card (assocPermGroup hnd) = d)
    (hcardS : Nat.card S = m * d) :
    Nonempty (YangBaxter.SolEquiv s (cyclicLeftZeroMap m d)) := by
  have : Fact d.Prime := ⟨hd⟩
  have hcyc : IsCyclic (assocPermGroup hnd) := isCyclic_of_prime_card hcardG
  obtain ⟨_, _, hmul, _, ⟨e⟩⟩ := cyclicLeftZero_classification hs hL hnd hcyc
  rw [hcardG, hcardS] at hmul
  have hm_eq : Nat.card (MulAction.orbitRel.Quotient (assocPermGroup hnd) S) = m :=
    Nat.mul_right_cancel hd.pos hmul
  rw [hcardG, hm_eq] at e
  exact ⟨e⟩

private def prodMultiplicativeMulEquiv (A B : Type*) [Add A] [Add B] :
    Multiplicative A × Multiplicative B ≃* Multiplicative (A × B) where
  toFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  invFun x := (Multiplicative.ofAdd (Multiplicative.toAdd x).1,
    Multiplicative.ofAdd (Multiplicative.toAdd x).2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

end Helpers

/-! ### 2. Solutions of Prime Size $p$ -/

section PrimeSize

/-- Both model solutions of prime size `p` — `addGroupNegAddMap (ZMod p)` and `id` on `ZMod p`
— are valid commutative non-degenerate solutions on left-zero semigroups of cardinality `p`
(and the former is irretractable whereas the latter is not). -/
theorem propoleft_models_valid {p : ℕ} (hp : p.Prime) :
    let s₁ := addGroupNegAddMap (ZMod p)
    let s₂ := (id : ZMod p × ZMod p → ZMod p × ZMod p)
    have : NeZero p := ⟨hp.ne_zero⟩
    Nat.card (ZMod p) = p ∧
      IsSolution s₁ ∧ YangBaxter.IsCommutative s₁ ∧ IsNondegenerate s₁ ∧
      (let _ := toSemigroup (isSolution_addGroupNegAddMap (ZMod p));
        Semigroup.IsLeftZeroSemigroup (ZMod p)) ∧
      IsIrretractable s₁ ∧
      IsSolution s₂ ∧ YangBaxter.IsCommutative s₂ ∧ IsNondegenerate s₂ ∧
      (let _ := toSemigroup (isSolution_id (S := ZMod p));
        Semigroup.IsLeftZeroSemigroup (ZMod p)) ∧
      ¬ IsIrretractable s₂ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  refine ⟨Nat.card_zmod p, isSolution_addGroupNegAddMap (ZMod p),
    isCommutative_addGroupNegAddMap (ZMod p), isNondegenerate_addGroupNegAddMap (ZMod p),
    fun _ _ ↦ rfl, isIrretractable_addGroupNegAddMap (ZMod p), isSolution_id,
    isCommutative_id, isNondegenerate_id, isLeftZeroSemigroup_toSemigroup_id, fun hirr ↦ ?_⟩
  exact zero_ne_one (hirr (show theta id (0 : ZMod p) = theta id (1 : ZMod p) from rfl))

/-- For every prime `p`, the two solutions of size `p` in `\label{propoleft}` are not isomorphic.
-/
theorem propoleft_pairwise_distinct {p : ℕ} (hp : p.Prime) :
    ¬ Nonempty (YangBaxter.SolEquiv (addGroupNegAddMap (ZMod p))
      (id : ZMod p × ZMod p → ZMod p × ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine not_solEquiv_of_natCard_assocPermGroup_ne
    (isNondegenerate_addGroupNegAddMap (ZMod p)) (isNondegenerate_id (T := ZMod p)) ?_
  rw [natCard_assocPermGroup_addGroupNegAdd, natCard_assocPermGroup_id, Nat.card_zmod]
  exact hp.ne_one

/-- **Classification of solutions of prime size $p$**: any non-degenerate
pentagon solution `(S, s)` on a left-zero semigroup of prime cardinality `p` is isomorphic either to
`(ZMod p, (x, y) ↦ (x, -x + y))` or to `(ZMod p, id)`. -/
theorem solutions_of_prime_card {S : Type*} {s : S × S → S × S} {p : ℕ} (hp : p.Prime)
    (hs : IsSolution s) (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) (hcard : Nat.card S = p) :
    Nonempty (YangBaxter.SolEquiv s (addGroupNegAddMap (ZMod p))) ∨
      Nonempty (YangBaxter.SolEquiv s (id : ZMod p × ZMod p → ZMod p × ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite S := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  have : Nonempty S := (Nat.card_pos_iff.mp (hcard ▸ hp.pos)).1
  have hc : YangBaxter.IsCommutative s := isCommutative_of_toSemigroup_isLeftZero hs hL
  have hdvd : Nat.card (assocPermGroup hnd) ∣ p :=
    hcard ▸ natCard_assocPermGroup_dvd hs hc hnd
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
  · exact Or.inr (solEquiv_id_zmod_of_natCard_assocPermGroup_eq_one hs hL hnd h1 hcard)
  · left
    have hirr : IsIrretractable s :=
      isIrretractable_of_natCard_assocPermGroup_eq hs hc hnd (hp_eq.trans hcard.symm)
    have : Fact p.Prime := ⟨hp⟩
    have hcyc : IsCyclic (assocPermGroup hnd) := isCyclic_of_prime_card hp_eq
    have heG : assocPermGroup hnd ≃* Multiplicative (ZMod p) :=
      (zmodCyclicMulEquiv hcyc).symm.trans (hp_eq ▸ MulEquiv.refl _)
    exact solEquiv_addGroupNegAddMap_of_mulEquiv hs hc hnd hirr heG

/-- **Unique irretractable solution of prime size $p$**: every irretractable commutative
non-degenerate pentagon solution `(S, s)` of prime cardinality `p` is isomorphic to
`(ZMod p, addGroupNegAddMap (ZMod p))`. -/
theorem irretractable_of_prime_card {S : Type*} {s : S × S → S × S} {p : ℕ} (hp : p.Prime)
    (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s)
    (hirr : IsIrretractable s) (hcard : Nat.card S = p) :
    Nonempty (YangBaxter.SolEquiv s (addGroupNegAddMap (ZMod p))) := by
  have hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S :=
    hirr.isLeftZeroSemigroup hs hc
  rcases solutions_of_prime_card hp hs hL hnd hcard with h | h
  · exact h
  · exfalso
    obtain ⟨e⟩ := h
    have hirr_id : IsIrretractable (id : ZMod p × ZMod p → ZMod p × ZMod p) :=
      (SolEquiv.isIrretractable_iff e).mp hirr
    exact (propoleft_models_valid hp).2.2.2.2.2.2.2.2.2.2 hirr_id

end PrimeSize

/-! ### 3. Solutions of Size $pq$ for Distinct Primes $p > q$ -/

section PrimeMulSize

/-- All listed solution families of size `p * q` ($p, q$ primes) in `\label{propoleftpq}` are
valid commutative non-degenerate solutions on left-zero semigroups of cardinality `p * q`
(with items 2 and 3 irretractable and items 1, 4, 5 retractable). -/
theorem propoleftpq_models_valid {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : NeZero q := ⟨hq.ne_zero⟩
    let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
    let s₁ := (id : ZMod (p * q) × ZMod (p * q) → ZMod (p * q) × ZMod (p * q))
    let s₂ := addGroupNegAddMap (ZMod (p * q))
    let s₄ := cyclicLeftZeroMap p q
    let s₅ := cyclicLeftZeroMap q p
    Nat.card (ZMod (p * q)) = p * q ∧
      IsSolution s₁ ∧ YangBaxter.IsCommutative s₁ ∧ IsNondegenerate s₁ ∧ ¬ IsIrretractable s₁ ∧
      IsSolution s₂ ∧ YangBaxter.IsCommutative s₂ ∧ IsNondegenerate s₂ ∧ IsIrretractable s₂ ∧
      IsSolution s₄ ∧ YangBaxter.IsCommutative s₄ ∧ IsNondegenerate s₄ ∧
      ¬ IsIrretractable s₄ ∧
      Nat.card (MulAction.orbitRel.Quotient
        (assocPermGroup (isNondegenerate_cyclicLeftZeroMap p q)) (Fin p × ZMod q)) = p ∧
      (∀ u : Fin p × ZMod q,
        Nat.card (MulAction.orbit (assocPermGroup (isNondegenerate_cyclicLeftZeroMap p q)) u) =
          q) ∧
      IsSolution s₅ ∧ YangBaxter.IsCommutative s₅ ∧ IsNondegenerate s₅ ∧
      ¬ IsIrretractable s₅ ∧
      Nat.card (MulAction.orbitRel.Quotient
        (assocPermGroup (isNondegenerate_cyclicLeftZeroMap q p)) (Fin q × ZMod p)) = q ∧
      (∀ u : Fin q × ZMod p,
        Nat.card (MulAction.orbit (assocPermGroup (isNondegenerate_cyclicLeftZeroMap q p)) u) =
          p) ∧
      ∀ hdvd : q ∣ p - 1,
        let G₃ := Group.SmallOrder.NonAbelianPQ p q hp hq hdvd
        let s₃ := groupIrretractableMap G₃
        Nat.card G₃ = p * q ∧ IsSolution s₃ ∧ YangBaxter.IsCommutative s₃ ∧
          IsNondegenerate s₃ ∧ IsIrretractable s₃ := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have h1_not_irr :
      ¬ IsIrretractable (id : ZMod (p * q) × ZMod (p * q) → ZMod (p * q) × ZMod (p * q)) := by
    intro h
    have hpq1 : 1 < p * q := Nat.one_lt_mul_iff.mpr ⟨hp.pos, hq.pos, Or.inl hp.one_lt⟩
    have : Fact (1 < p * q) := ⟨hpq1⟩
    exact zero_ne_one (h (show theta id (0 : ZMod (p * q)) = theta id (1 : ZMod (p * q)) from rfl))
  have h4_not_irr : ¬ IsIrretractable (cyclicLeftZeroMap p q) := fun h ↦ by
    have hpq : theta (cyclicLeftZeroMap p q) ((0 : Fin p), (0 : ZMod q)) =
        theta (cyclicLeftZeroMap p q) ((1 : Fin p), (0 : ZMod q)) := by
      funext ⟨k, l⟩
      rfl
    have heq := h hpq
    have h01 : (0 : Fin p) = (1 : Fin p) := congrArg Prod.fst heq
    have hfin : (0 : ℕ) = 1 % p := by simpa [Fin.ext_iff] using h01
    rw [Nat.mod_eq_of_lt hp.one_lt] at hfin
    omega
  have h5_not_irr : ¬ IsIrretractable (cyclicLeftZeroMap q p) := fun h ↦ by
    have hpq : theta (cyclicLeftZeroMap q p) ((0 : Fin q), (0 : ZMod p)) =
        theta (cyclicLeftZeroMap q p) ((1 : Fin q), (0 : ZMod p)) := by
      funext ⟨k, l⟩
      rfl
    have heq := h hpq
    have h01 : (0 : Fin q) = (1 : Fin q) := congrArg Prod.fst heq
    have hfin : (0 : ℕ) = 1 % q := by simpa [Fin.ext_iff] using h01
    rw [Nat.mod_eq_of_lt hq.one_lt] at hfin
    omega
  refine ⟨Nat.card_zmod (p * q), isSolution_id, isCommutative_id, isNondegenerate_id, h1_not_irr,
    isSolution_addGroupNegAddMap _, isCommutative_addGroupNegAddMap _,
    isNondegenerate_addGroupNegAddMap _, isIrretractable_addGroupNegAddMap _,
    isSolution_cyclicLeftZeroMap p q, isCommutative_cyclicLeftZeroMap p q,
    isNondegenerate_cyclicLeftZeroMap p q, h4_not_irr,
    natCard_orbitQuotient_cyclicLeftZeroMap p q, natCard_orbit_cyclicLeftZeroMap p q,
    isSolution_cyclicLeftZeroMap q p, isCommutative_cyclicLeftZeroMap q p,
    isNondegenerate_cyclicLeftZeroMap q p, h5_not_irr,
    natCard_orbitQuotient_cyclicLeftZeroMap q p, natCard_orbit_cyclicLeftZeroMap q p,
    fun hdvd ↦ ⟨Group.SmallOrder.natCard_nonAbelianPQ p q hp hq hdvd,
      isSolution_groupIrretractableMap _, isCommutative_groupIrretractableMap _,
      isNondegenerate_groupIrretractableMap _, isIrretractable_groupIrretractableMap _⟩⟩

/-- All listed solutions of size `p * q` ($p > q$ primes) in `\label{propoleftpq}` are pairwise
non-isomorphic. -/
theorem propoleftpq_pairwise_non_solEquiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    let _ : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
    let s₁ := (id : ZMod (p * q) × ZMod (p * q) → ZMod (p * q) × ZMod (p * q))
    let s₂ := addGroupNegAddMap (ZMod (p * q))
    let s₄ := cyclicLeftZeroMap p q
    let s₅ := cyclicLeftZeroMap q p
    ¬ Nonempty (YangBaxter.SolEquiv s₁ s₂) ∧
      ¬ Nonempty (YangBaxter.SolEquiv s₁ s₄) ∧
      ¬ Nonempty (YangBaxter.SolEquiv s₁ s₅) ∧
      ¬ Nonempty (YangBaxter.SolEquiv s₂ s₄) ∧
      ¬ Nonempty (YangBaxter.SolEquiv s₂ s₅) ∧
      ¬ Nonempty (YangBaxter.SolEquiv s₄ s₅) ∧
      ∀ hdvd : q ∣ p - 1,
        let s₃ := groupIrretractableMap (Group.SmallOrder.NonAbelianPQ p q hp hq hdvd)
        ¬ Nonempty (YangBaxter.SolEquiv s₁ s₃) ∧
          ¬ Nonempty (YangBaxter.SolEquiv s₂ s₃) ∧
          ¬ Nonempty (YangBaxter.SolEquiv s₃ s₄) ∧
          ¬ Nonempty (YangBaxter.SolEquiv s₃ s₅) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have h1c : Nat.card (assocPermGroup (isNondegenerate_id (T := ZMod (p * q)))) = 1 :=
    natCard_assocPermGroup_id
  have h2c : Nat.card (assocPermGroup (isNondegenerate_addGroupNegAddMap (ZMod (p * q)))) =
      p * q := by
    rw [natCard_assocPermGroup_addGroupNegAdd, Nat.card_zmod]
  have h4c : Nat.card (assocPermGroup (isNondegenerate_cyclicLeftZeroMap p q)) = q :=
    natCard_assocPermGroup_cyclicLeftZeroMap p q
  have h5c : Nat.card (assocPermGroup (isNondegenerate_cyclicLeftZeroMap q p)) = p :=
    natCard_assocPermGroup_cyclicLeftZeroMap q p
  have h1_lt_pq : 1 < p * q := Nat.one_lt_mul_iff.mpr ⟨hp.pos, hq.pos, Or.inl hp.one_lt⟩
  have hq_lt_pq : q < p * q := lt_mul_of_one_lt_left hq.pos hp.one_lt
  have hp_lt_pq : p < p * q := lt_mul_of_one_lt_right hp.pos hq.one_lt
  refine ⟨not_solEquiv_of_natCard_assocPermGroup_ne _ _ (by rw [h1c, h2c]; omega),
    not_solEquiv_of_natCard_assocPermGroup_ne _ _ (by rw [h1c, h4c]; exact hq.ne_one.symm),
    not_solEquiv_of_natCard_assocPermGroup_ne _ _ (by rw [h1c, h5c]; exact hp.ne_one.symm),
    not_solEquiv_of_natCard_assocPermGroup_ne _ _ (by rw [h2c, h4c]; omega),
    not_solEquiv_of_natCard_assocPermGroup_ne _ _ (by rw [h2c, h5c]; omega),
    not_solEquiv_of_natCard_assocPermGroup_ne _ _ (by rw [h4c, h5c]; omega),
    fun hdvd ↦ ?_⟩
  let G₃ := Group.SmallOrder.NonAbelianPQ p q hp hq hdvd
  have h3c : Nat.card (assocPermGroup (isNondegenerate_groupIrretractableMap G₃)) = p * q := by
    rw [← Nat.card_congr (groupIrretractableAssocPermEquiv G₃).toEquiv,
      Group.SmallOrder.natCard_nonAbelianPQ]
  refine ⟨not_solEquiv_of_natCard_assocPermGroup_ne _ _ (by rw [h1c, h3c]; omega), ?_,
    not_solEquiv_of_natCard_assocPermGroup_ne _ _ (by rw [h3c, h4c]; omega),
    not_solEquiv_of_natCard_assocPermGroup_ne _ _ (by rw [h3c, h5c]; omega)⟩
  rintro ⟨e⟩
  have heG := SolEquiv.assocPermGroupMulEquiv (isNondegenerate_addGroupNegAddMap (ZMod (p * q)))
    (isNondegenerate_groupIrretractableMap G₃) e
  have heM : G₃ ≃* Multiplicative (ZMod (p * q)) :=
    (groupIrretractableAssocPermEquiv G₃).trans (heG.symm.trans
      (addGroupNegAddAssocPermEquiv (ZMod (p * q))).symm)
  exact Group.SmallOrder.not_nonempty_mulEquiv_zmod_nonAbelianPQ p q hp hq hdvd ⟨heM⟩

/-- **Classification of solutions of size $pq$**: for distinct primes
$p > q$, any non-degenerate pentagon solution `(S, s)` on a left-zero semigroup of cardinality
`p * q` is isomorphic to one of the five listed solution classes (with the non-abelian class
appearing only when `q ∣ p - 1`). -/
theorem solutions_of_prime_mul_card {S : Type*} {s : S × S → S × S} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : q < p) (hs : IsSolution s)
    (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) (hcard : Nat.card S = p * q) :
    Nonempty (YangBaxter.SolEquiv s
        (id : ZMod (p * q) × ZMod (p * q) → ZMod (p * q) × ZMod (p * q))) ∨
      Nonempty (YangBaxter.SolEquiv s (addGroupNegAddMap (ZMod (p * q)))) ∨
      (∃ hdvd : q ∣ p - 1,
        Nonempty (YangBaxter.SolEquiv s
          (groupIrretractableMap (Group.SmallOrder.NonAbelianPQ p q hp hq hdvd)))) ∨
      Nonempty (YangBaxter.SolEquiv s (cyclicLeftZeroMap p q)) ∨
      Nonempty (YangBaxter.SolEquiv s (cyclicLeftZeroMap q p)) := by
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have : Finite S := Nat.finite_of_card_ne_zero (hcard ▸ mul_ne_zero hp.ne_zero hq.ne_zero)
  have : Nonempty S := (Nat.card_pos_iff.mp (hcard ▸ Nat.mul_pos hp.pos hq.pos)).1
  have hc : YangBaxter.IsCommutative s := isCommutative_of_toSemigroup_isLeftZero hs hL
  have hdvd : Nat.card (assocPermGroup hnd) ∣ p * q :=
    hcard ▸ natCard_assocPermGroup_dvd hs hc hnd
  rcases Nat.dvd_mul.mp hdvd with ⟨a, b, ha, hb, hab⟩
  rcases (Nat.dvd_prime hp).mp ha with ha1 | hap <;>
    rcases (Nat.dvd_prime hq).mp hb with hb1 | hbq
  · exact Or.inl (solEquiv_id_zmod_of_natCard_assocPermGroup_eq_one hs hL hnd
      (by rw [← hab, ha1, hb1, mul_one]) hcard)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (solEquiv_cyclicLeftZero_of_prime_card hs hL hnd hq
      (by rw [← hab, ha1, hbq, one_mul]) hcard))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (solEquiv_cyclicLeftZero_of_prime_card hs hL hnd hp
      (by rw [← hab, hap, hb1, mul_one]) (by rwa [mul_comm q p])))))
  · have hGpq : Nat.card (assocPermGroup hnd) = p * q := by rw [← hab, hap, hbq]
    have hirr : IsIrretractable s :=
      isIrretractable_of_natCard_assocPermGroup_eq hs hc hnd (hGpq.trans hcard.symm)
    rcases Group.mulEquiv_zmod_or_nonAbelianPQ_of_card_eq_mul_prime hp hq hlt hGpq with
      h | ⟨hdvd_pq, h⟩
    · obtain ⟨e⟩ := h
      exact Or.inr (Or.inl (solEquiv_addGroupNegAddMap_of_mulEquiv hs hc hnd hirr e))
    · obtain ⟨e⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨hdvd_pq,
        solEquiv_groupIrretractableMap_of_assocPermGroup_mulEquiv hs hc hnd hirr e⟩))

/-- When $q \nmid p - 1$ ($p > q$ primes), every commutative non-degenerate solution of size $pq$
on a left-zero semigroup falls into one of the four cyclic/abelian classes. -/
theorem solutions_of_prime_mul_card_of_not_dvd {S : Type*} {s : S × S → S × S} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : q < p) (hnot : ¬ q ∣ p - 1) (hs : IsSolution s)
    (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) (hcard : Nat.card S = p * q) :
    Nonempty (YangBaxter.SolEquiv s
        (id : ZMod (p * q) × ZMod (p * q) → ZMod (p * q) × ZMod (p * q))) ∨
      Nonempty (YangBaxter.SolEquiv s (addGroupNegAddMap (ZMod (p * q)))) ∨
      Nonempty (YangBaxter.SolEquiv s (cyclicLeftZeroMap p q)) ∨
      Nonempty (YangBaxter.SolEquiv s (cyclicLeftZeroMap q p)) := by
  rcases solutions_of_prime_mul_card hp hq hlt hs hL hnd hcard with
    h | h | ⟨hdvd, _⟩ | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact absurd hdvd hnot
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- **Irretractable solutions of size $pq$ ($p > q$ primes)**: any irretractable commutative
non-degenerate pentagon solution `(S, s)` of cardinality `p * q` is isomorphic either to
`(ZMod (p * q), addGroupNegAddMap (ZMod (p * q)))` or (when `q ∣ p - 1`) to
`(NonAbelianPQ p q ..., groupIrretractableMap ...)`. -/
theorem irretractable_of_prime_mul_card {S : Type*} {s : S × S → S × S} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : q < p) (hs : IsSolution s)
    (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s)
    (hirr : IsIrretractable s) (hcard : Nat.card S = p * q) :
    Nonempty (YangBaxter.SolEquiv s (addGroupNegAddMap (ZMod (p * q)))) ∨
      ∃ hdvd : q ∣ p - 1,
        Nonempty (YangBaxter.SolEquiv s
          (groupIrretractableMap (Group.SmallOrder.NonAbelianPQ p q hp hq hdvd))) := by
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S :=
    hirr.isLeftZeroSemigroup hs hc
  have hvalid := propoleftpq_models_valid hp hq
  rcases solutions_of_prime_mul_card hp hq hlt hs hL hnd hcard with
    h | h2 | h3 | h | h
  · obtain ⟨e⟩ := h
    exact absurd ((SolEquiv.isIrretractable_iff e).mp hirr) hvalid.2.2.2.2.1
  · exact Or.inl h2
  · exact Or.inr h3
  · obtain ⟨e⟩ := h
    exact absurd ((SolEquiv.isIrretractable_iff e).mp hirr) hvalid.2.2.2.2.2.2.2.2.2.2.2.2.1
  · obtain ⟨e⟩ := h
    exact absurd ((SolEquiv.isIrretractable_iff e).mp hirr)
      hvalid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end PrimeMulSize

/-! ### 4. Solutions of Size $p^2$ for Prime $p$ -/

section PrimeSqSize

/-- All four model solutions of size `p ^ 2` ($p$ prime) in `\label{propoleftp2}` are valid
commutative non-degenerate solutions on left-zero semigroups of cardinality `p ^ 2` (with items
2 and 3 irretractable and items 1 and 4 retractable). -/
theorem propoleftp2_models_valid {p : ℕ} (hp : p.Prime) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    let s₁ := (id : ZMod (p ^ 2) × ZMod (p ^ 2) → ZMod (p ^ 2) × ZMod (p ^ 2))
    let s₂ := addGroupNegAddMap (ZMod (p ^ 2))
    let s₃ := addGroupNegAddMap (ZMod p × ZMod p)
    let s₄ := cyclicLeftZeroMap p p
    Nat.card (ZMod (p ^ 2)) = p ^ 2 ∧
      Nat.card (ZMod p × ZMod p) = p ^ 2 ∧
      IsSolution s₁ ∧ YangBaxter.IsCommutative s₁ ∧ IsNondegenerate s₁ ∧ ¬ IsIrretractable s₁ ∧
      IsSolution s₂ ∧ YangBaxter.IsCommutative s₂ ∧ IsNondegenerate s₂ ∧ IsIrretractable s₂ ∧
      IsSolution s₃ ∧ YangBaxter.IsCommutative s₃ ∧ IsNondegenerate s₃ ∧ IsIrretractable s₃ ∧
      IsSolution s₄ ∧ YangBaxter.IsCommutative s₄ ∧ IsNondegenerate s₄ ∧ ¬ IsIrretractable s₄ ∧
      Nat.card (MulAction.orbitRel.Quotient
        (assocPermGroup (isNondegenerate_cyclicLeftZeroMap p p)) (Fin p × ZMod p)) = p ∧
      (∀ u : Fin p × ZMod p,
        Nat.card (MulAction.orbit (assocPermGroup (isNondegenerate_cyclicLeftZeroMap p p)) u) =
          p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have h1_not_irr :
      ¬ IsIrretractable (id : ZMod (p ^ 2) × ZMod (p ^ 2) → ZMod (p ^ 2) × ZMod (p ^ 2)) := by
    intro h
    have hp2_gt1 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
    have : Fact (1 < p ^ 2) := ⟨hp2_gt1⟩
    exact zero_ne_one (h (show theta id (0 : ZMod (p ^ 2)) = theta id (1 : ZMod (p ^ 2)) from rfl))
  have h4_not_irr : ¬ IsIrretractable (cyclicLeftZeroMap p p) := fun h ↦ by
    have hpq : theta (cyclicLeftZeroMap p p) ((0 : Fin p), (0 : ZMod p)) =
        theta (cyclicLeftZeroMap p p) ((1 : Fin p), (0 : ZMod p)) := by
      funext ⟨k, l⟩
      rfl
    have heq := h hpq
    have h01 : (0 : Fin p) = (1 : Fin p) := congrArg Prod.fst heq
    have hfin : (0 : ℕ) = 1 % p := by simpa [Fin.ext_iff] using h01
    rw [Nat.mod_eq_of_lt hp.one_lt] at hfin
    omega
  refine ⟨Nat.card_zmod (p ^ 2),
    by rw [Nat.card_prod, Nat.card_zmod, ← sq],
    isSolution_id, isCommutative_id, isNondegenerate_id, h1_not_irr,
    isSolution_addGroupNegAddMap _, isCommutative_addGroupNegAddMap _,
    isNondegenerate_addGroupNegAddMap _, isIrretractable_addGroupNegAddMap _,
    isSolution_addGroupNegAddMap _, isCommutative_addGroupNegAddMap _,
    isNondegenerate_addGroupNegAddMap _, isIrretractable_addGroupNegAddMap _,
    isSolution_cyclicLeftZeroMap p p, isCommutative_cyclicLeftZeroMap p p,
    isNondegenerate_cyclicLeftZeroMap p p, h4_not_irr,
    natCard_orbitQuotient_cyclicLeftZeroMap p p, natCard_orbit_cyclicLeftZeroMap p p⟩

/-- All four model solutions of size `p ^ 2` ($p$ prime) in `\label{propoleftp2}` are pairwise
non-isomorphic. -/
theorem propoleftp2_pairwise_non_solEquiv {p : ℕ} (hp : p.Prime) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    let s₁ := (id : ZMod (p ^ 2) × ZMod (p ^ 2) → ZMod (p ^ 2) × ZMod (p ^ 2))
    let s₂ := addGroupNegAddMap (ZMod (p ^ 2))
    let s₃ := addGroupNegAddMap (ZMod p × ZMod p)
    let s₄ := cyclicLeftZeroMap p p
    ¬ Nonempty (YangBaxter.SolEquiv s₁ s₂) ∧
      ¬ Nonempty (YangBaxter.SolEquiv s₁ s₃) ∧
      ¬ Nonempty (YangBaxter.SolEquiv s₁ s₄) ∧
      ¬ Nonempty (YangBaxter.SolEquiv s₂ s₃) ∧
      ¬ Nonempty (YangBaxter.SolEquiv s₂ s₄) ∧
      ¬ Nonempty (YangBaxter.SolEquiv s₃ s₄) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have h1c : Nat.card (assocPermGroup (isNondegenerate_id (T := ZMod (p ^ 2)))) = 1 :=
    natCard_assocPermGroup_id
  have h2c : Nat.card (assocPermGroup (isNondegenerate_addGroupNegAddMap (ZMod (p ^ 2)))) =
      p ^ 2 := by
    rw [natCard_assocPermGroup_addGroupNegAdd, Nat.card_zmod]
  have h3c : Nat.card (assocPermGroup (isNondegenerate_addGroupNegAddMap (ZMod p × ZMod p))) =
      p ^ 2 := by
    rw [natCard_assocPermGroup_addGroupNegAdd, Nat.card_prod, Nat.card_zmod, ← sq]
  have h4c : Nat.card (assocPermGroup (isNondegenerate_cyclicLeftZeroMap p p)) = p :=
    natCard_assocPermGroup_cyclicLeftZeroMap p p
  have hp2_gt1 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  have hp_lt_p2 : p < p ^ 2 := by nlinarith [hp.one_lt]
  refine ⟨not_solEquiv_of_natCard_assocPermGroup_ne _ _ (by rw [h1c, h2c]; omega),
    not_solEquiv_of_natCard_assocPermGroup_ne _ _ (by rw [h1c, h3c]; omega),
    not_solEquiv_of_natCard_assocPermGroup_ne _ _ (by rw [h1c, h4c]; exact hp.ne_one.symm),
    ?_,
    not_solEquiv_of_natCard_assocPermGroup_ne _ _ (by rw [h2c, h4c]; omega),
    not_solEquiv_of_natCard_assocPermGroup_ne _ _ (by rw [h3c, h4c]; omega)⟩
  rintro ⟨e⟩
  have heG := SolEquiv.assocPermGroupMulEquiv
    (isNondegenerate_addGroupNegAddMap (ZMod (p ^ 2)))
    (isNondegenerate_addGroupNegAddMap (ZMod p × ZMod p)) e
  have heM : Multiplicative (ZMod (p ^ 2)) ≃*
      Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
    ((addGroupNegAddAssocPermEquiv (ZMod (p ^ 2))).trans heG).trans
      ((addGroupNegAddAssocPermEquiv (ZMod p × ZMod p)).symm.trans
        (prodMultiplicativeMulEquiv (ZMod p) (ZMod p)).symm)
  exact Group.not_nonempty_mulEquiv_zmod_sq_prod hp ⟨heM⟩

/-- **Classification of solutions of size $p^2$**: for any prime `p`,
every non-degenerate pentagon solution `(S, s)` on a left-zero semigroup of cardinality `p ^ 2` is
isomorphic to one of the four listed solution classes. -/
theorem solutions_of_prime_sq_card {S : Type*} {s : S × S → S × S} {p : ℕ} (hp : p.Prime)
    (hs : IsSolution s) (hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S)
    (hnd : IsNondegenerate s) (hcard : Nat.card S = p ^ 2) :
    Nonempty (YangBaxter.SolEquiv s
        (id : ZMod (p ^ 2) × ZMod (p ^ 2) → ZMod (p ^ 2) × ZMod (p ^ 2))) ∨
      Nonempty (YangBaxter.SolEquiv s (addGroupNegAddMap (ZMod (p ^ 2)))) ∨
      Nonempty (YangBaxter.SolEquiv s (addGroupNegAddMap (ZMod p × ZMod p))) ∨
      Nonempty (YangBaxter.SolEquiv s (cyclicLeftZeroMap p p)) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Finite S := Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero 2 hp.ne_zero)
  have : Nonempty S := (Nat.card_pos_iff.mp (hcard ▸ pow_pos hp.pos 2)).1
  have hc : YangBaxter.IsCommutative s := isCommutative_of_toSemigroup_isLeftZero hs hL
  have hdvd : Nat.card (assocPermGroup hnd) ∣ p ^ 2 :=
    hcard ▸ natCard_assocPermGroup_dvd hs hc hnd
  rcases (Nat.dvd_prime_pow hp).mp hdvd with ⟨k, hk, hdk⟩
  interval_cases k
  · rw [pow_zero] at hdk
    exact Or.inl (solEquiv_id_zmod_of_natCard_assocPermGroup_eq_one hs hL hnd hdk hcard)
  · rw [pow_one] at hdk
    exact Or.inr (Or.inr (Or.inr (solEquiv_cyclicLeftZero_of_prime_card hs hL hnd hp hdk
      (by rwa [← sq]))))
  · have hirr : IsIrretractable s :=
      isIrretractable_of_natCard_assocPermGroup_eq hs hc hnd (hdk.trans hcard.symm)
    rcases Group.mulEquiv_zmod_sq_or_prod_of_card_eq_prime_sq hp hdk with h | h
    · obtain ⟨e⟩ := h
      exact Or.inr (Or.inl (solEquiv_addGroupNegAddMap_of_mulEquiv hs hc hnd hirr e))
    · obtain ⟨e⟩ := h
      exact Or.inr (Or.inr (Or.inl (solEquiv_addGroupNegAddMap_of_mulEquiv hs hc hnd hirr
        (e.trans (prodMultiplicativeMulEquiv (ZMod p) (ZMod p))))))

/-- **Irretractable solutions of size $p^2$ ($p$ prime)**: any irretractable commutative
non-degenerate pentagon solution `(S, s)` of cardinality `p ^ 2` is isomorphic either to
`(ZMod (p ^ 2), addGroupNegAddMap (ZMod (p ^ 2)))` or to
`(ZMod p × ZMod p, addGroupNegAddMap (ZMod p × ZMod p))`. -/
theorem irretractable_of_prime_sq_card {S : Type*} {s : S × S → S × S} {p : ℕ} (hp : p.Prime)
    (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s)
    (hirr : IsIrretractable s) (hcard : Nat.card S = p ^ 2) :
    Nonempty (YangBaxter.SolEquiv s (addGroupNegAddMap (ZMod (p ^ 2)))) ∨
      Nonempty (YangBaxter.SolEquiv s (addGroupNegAddMap (ZMod p × ZMod p))) := by
  have hL : let _ := toSemigroup hs; Semigroup.IsLeftZeroSemigroup S :=
    hirr.isLeftZeroSemigroup hs hc
  have hvalid := propoleftp2_models_valid hp
  rcases solutions_of_prime_sq_card hp hs hL hnd hcard with h | h2 | h3 | h
  · obtain ⟨e⟩ := h
    exact absurd ((SolEquiv.isIrretractable_iff e).mp hirr) hvalid.2.2.2.2.2.1
  · exact Or.inl h2
  · exact Or.inr h3
  · obtain ⟨e⟩ := h
    exact absurd ((SolEquiv.isIrretractable_iff e).mp hirr)
      hvalid.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end PrimeSqSize

/-! ### 5. Concrete Verification Witnesses -/

section Witnesses

/-- Concrete order-$6$ ($p = 3, q = 2$, $2 \mid 3 - 1$) verification witness: all five classes in
`\label{propoleftpq}` exist and are pairwise non-isomorphic, with `Equiv.Perm (Fin 3)` realizing the
unique non-abelian irretractable class. -/
theorem order_six_classification_witness :
    let G₃ := Group.SmallOrder.NonAbelianPQ 3 2 Nat.prime_three Nat.prime_two (by decide)
    Nonempty (YangBaxter.SolEquiv (groupIrretractableMap (Equiv.Perm (Fin 3)))
      (groupIrretractableMap G₃)) ∧
      ¬ Nonempty (YangBaxter.SolEquiv (addGroupNegAddMap (ZMod (3 * 2)))
        (groupIrretractableMap G₃)) ∧
      ¬ Nonempty (YangBaxter.SolEquiv (cyclicLeftZeroMap 3 2) (cyclicLeftZeroMap 2 3)) := by
  have hperm := Group.SmallOrder.nonempty_mulEquiv_perm_fin_three_nonAbelianPQ
  obtain ⟨eG⟩ := hperm
  have hsep := propoleftpq_pairwise_non_solEquiv Nat.prime_three Nat.prime_two (by decide)
  exact ⟨⟨groupIrretractableMapSolEquivOfMulEquiv eG⟩,
    (hsep.2.2.2.2.2.2 (by decide)).2.1, hsep.2.2.2.2.2.1⟩

/-- Concrete order-$15$ ($p = 5, q = 3$, $3 \nmid 5 - 1$) verification witness: only four
isomorphism classes exist on left-zero semigroups of size `15`, and every irretractable solution
of size `15` is isomorphic to `(ZMod 15, addGroupNegAddMap (ZMod 15))`. -/
theorem order_fifteen_irretractable_witness {S : Type*} {s : S × S → S × S}
    (hs : IsSolution s) (hc : YangBaxter.IsCommutative s) (hnd : IsNondegenerate s)
    (hirr : IsIrretractable s) (hcard : Nat.card S = 15) :
    Nonempty (YangBaxter.SolEquiv s (addGroupNegAddMap (ZMod (5 * 3)))) := by
  have h5 : Nat.Prime 5 := Nat.prime_five
  have h3 : Nat.Prime 3 := by decide
  have hnot : ¬ 3 ∣ 5 - 1 := by decide
  rcases irretractable_of_prime_mul_card h5 h3 (by decide) hs hc hnd hirr
      (by simpa only [show 5 * 3 = 15 by decide] using hcard) with h | ⟨hdvd, _⟩
  · exact h
  · exact absurd hdvd hnot

/-- Concrete order-$4$ ($p = 2$) witness: all four left-zero solution classes of size `4` are
realized and pairwise distinct (`id`, `ZMod 4`, `ZMod 2 × ZMod 2`, and `cyclicLeftZeroMap 2 2`). -/
theorem order_four_left_zero_witness :
    ¬ Nonempty (YangBaxter.SolEquiv (addGroupNegAddMap (ZMod (2 ^ 2)))
        (addGroupNegAddMap (ZMod 2 × ZMod 2))) ∧
      ¬ Nonempty (YangBaxter.SolEquiv (addGroupNegAddMap (ZMod (2 ^ 2)))
        (cyclicLeftZeroMap 2 2)) ∧
      ¬ Nonempty (YangBaxter.SolEquiv (addGroupNegAddMap (ZMod 2 × ZMod 2))
        (cyclicLeftZeroMap 2 2)) := by
  have hsep := propoleftp2_pairwise_non_solEquiv Nat.prime_two
  exact ⟨hsep.2.2.2.1, hsep.2.2.2.2.1, hsep.2.2.2.2.2⟩

end Witnesses

end Papers.arxiv_2404_13758
