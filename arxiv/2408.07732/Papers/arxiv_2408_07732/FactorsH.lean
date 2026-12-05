module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "A note about solvable and
   non-solvable finite groups of the same order type", arXiv:2408.07732 (v1),
   https://arxiv.org/abs/2408.07732v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.OrderType
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Solvable Factor Groups $S_4$, $S_5$, and $S_6$ of $H$ in Müller's Order-Type Counterexample

This module constructs the three solvable factor groups $S_4$, $S_5$, and $S_6$ of the non-solvable
direct product $H = S_4 \times S_5 \times S_6 \times S_7$ in Peter Müller's counterexample of order
$2^{13} \cdot 3^4 \cdot 7^3 = 227{,}598{,}336$ to John G. Thompson's order-type solvability
question, and establishes their cardinalities, solvability, universal exponent bounds, and exact
exponent types $e_{S_i}(n) = |\{g \in S_i \mid g^n = 1\}|$ across all $n \in \mathbb{N}$ and all
positive divisors of $168$:

1. $S_4 = C_7 \rtimes C_3$ (`SmallGroup(21, 1)`), realized as
   `SplitMetacyclicGroup 7 3 s4Unit s4Unit_cube` of order $21$ and exponent $21$.
2. $S_5 = C_{12} \times Q_8$ (`SmallGroup(96, 166)`), realized as
   `Multiplicative (ZMod 12) × QuaternionGroup 2` of order $96$ and exponent $12$ (hence
   $g^{24} = 1$ and $g^{168} = 1$).
3. $S_6 = C_7 \rtimes (C_4 \times A_4)$ (`SmallGroup(336, 136)`), realized via the canonical
   order-$3$ quotient `a4ToZMod3 : alternatingGroup (Fin 4) →* Multiplicative (ZMod 3)` and the
   unit-valued homomorphism
   `s6ActHom : Multiplicative (ZMod 4) × alternatingGroup (Fin 4) →* (ZMod 7)ˣ`, of order $336$ and
   exponent $84$.

## Main declarations

- **Factor group $S_4 = C_7 \rtimes C_3$**:
  `MullerOrderType.s4Unit`, `MullerOrderType.s4Unit_cube`, `MullerOrderType.S4`,
  `MullerOrderType.instFiniteS4`, `MullerOrderType.s4_natCard`, `MullerOrderType.s4_pow_21`,
  `MullerOrderType.s4_pow_168`, `MullerOrderType.s4_isSolvable`,
  `MullerOrderType.s4_not_isMulCommutative`, `MullerOrderType.tableExpS4`,
  `MullerOrderType.s4_exponentType_eq`, `MullerOrderType.s4_exponentType`,
  `MullerOrderType.s4_exponentType_gcd_21`, `MullerOrderType.s4_exponentType_of_dvd`,
  `MullerOrderType.s4_exponent`.
- **Factor group $S_5 = C_{12} \times Q_8$**:
  `MullerOrderType.S5`, `MullerOrderType.s5_natCard`, `MullerOrderType.s5_pow_12`,
  `MullerOrderType.s5_pow_24`, `MullerOrderType.s5_pow_168`, `MullerOrderType.s5_isSolvable`,
  `MullerOrderType.tableExpS5`, `MullerOrderType.s5_exponentType_eq`,
  `MullerOrderType.s5_exponentType`, `MullerOrderType.s5_exponentType_gcd_24`,
  `MullerOrderType.s5_exponentType_of_dvd`, `MullerOrderType.s5_exponent`.
- **Alternating group $A_4$ quotient and power-solution counts**:
  `MullerOrderType.a4_natCard`, `MullerOrderType.a4_isSolvable`, `MullerOrderType.a4ToZMod3`,
  `MullerOrderType.a4ToZMod3_surjective`, `MullerOrderType.a4_ker_pow_two`,
  `MullerOrderType.a4Pow6`, `MullerOrderType.a4_ker_powSol_natCard`,
  `MullerOrderType.a4_not_ker_powSol_natCard`, `MullerOrderType.a4_exponentType_eq`.
- **Factor group $S_6 = C_7 \rtimes (C_4 \times A_4)$**:
  `MullerOrderType.s6ActHom`, `MullerOrderType.s6ActHom_def`, `MullerOrderType.S6`,
  `MullerOrderType.instFiniteS6`, `MullerOrderType.s6_natCard`, `MullerOrderType.s6_pow_84`,
  `MullerOrderType.s6_pow_168`, `MullerOrderType.s6_isSolvable`, `MullerOrderType.tableExpS6`,
  `MullerOrderType.s6_exponentType_eq`, `MullerOrderType.s6_exponentType`,
  `MullerOrderType.s6_exponentType_gcd_84`, `MullerOrderType.s6_exponentType_of_dvd`,
  `MullerOrderType.s6_exponent`.

## Source correspondence

- `order_type.tex`:
  - Table (`\caption{Some small groups}`, rows $S_4, S_5, S_6$):
    `MullerOrderType.s4Unit`, `MullerOrderType.s4Unit_cube`, `MullerOrderType.S4`,
    `MullerOrderType.s4_natCard`, `MullerOrderType.s4_isSolvable`,
    `MullerOrderType.s4_not_isMulCommutative`, `MullerOrderType.S5`, `MullerOrderType.s5_natCard`,
    `MullerOrderType.s5_isSolvable`, `MullerOrderType.a4ToZMod3`,
    `MullerOrderType.a4ToZMod3_surjective`, `MullerOrderType.s6ActHom`, `MullerOrderType.S6`,
    `MullerOrderType.s6_natCard`, `MullerOrderType.s6_isSolvable`.
  - Section 2 (exact exponents, universal exponent $168$, and divisor-by-divisor evaluation of
    $e_{S_4}, e_{S_5}, e_{S_6}$):
    `MullerOrderType.s4_pow_21`, `MullerOrderType.s4_pow_168`, `MullerOrderType.tableExpS4`,
    `MullerOrderType.s4_exponentType_eq`, `MullerOrderType.s4_exponentType`,
    `MullerOrderType.s4_exponentType_gcd_21`, `MullerOrderType.s4_exponentType_of_dvd`,
    `MullerOrderType.s4_exponent`,
    `MullerOrderType.s5_pow_12`, `MullerOrderType.s5_pow_24`, `MullerOrderType.s5_pow_168`,
    `MullerOrderType.tableExpS5`, `MullerOrderType.s5_exponentType_eq`,
    `MullerOrderType.s5_exponentType`, `MullerOrderType.s5_exponentType_gcd_24`,
    `MullerOrderType.s5_exponentType_of_dvd`, `MullerOrderType.s5_exponent`,
    `MullerOrderType.a4_ker_pow_two`,
    `MullerOrderType.a4Pow6`, `MullerOrderType.a4_ker_powSol_natCard`,
    `MullerOrderType.a4_not_ker_powSol_natCard`, `MullerOrderType.a4_exponentType_eq`,
    `MullerOrderType.s6_pow_84`, `MullerOrderType.s6_pow_168`, `MullerOrderType.tableExpS6`,
    `MullerOrderType.s6_exponentType_eq`, `MullerOrderType.s6_exponentType`,
    `MullerOrderType.s6_exponentType_gcd_84`, `MullerOrderType.s6_exponentType_of_dvd`,
    `MullerOrderType.s6_exponent`.

## Formalization Notes

None.
-/

public section

namespace MullerOrderType

/-! ### 1. Shared Counting, Solvability, and Affine-Unit Fiber Helpers -/

private lemma dvd_168_cases {d : ℕ} (hd : d ∣ 168) :
    d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 12 ∨
      d = 14 ∨ d = 21 ∨ d = 24 ∨ d = 28 ∨ d = 42 ∨ d = 56 ∨ d = 84 ∨ d = 168 := by
  have hmem : d ∈ Nat.divisors 168 := Nat.mem_divisors.mpr ⟨hd, by decide⟩
  have hdivs : Nat.divisors 168 =
      {1, 2, 3, 4, 6, 7, 8, 12, 14, 21, 24, 28, 42, 56, 84, 168} := by decide
  rw [hdivs] at hmem
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma natCard_mult_zmod (m : ℕ) : Nat.card (Multiplicative (ZMod m)) = m := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma mult_zmod_pow_self (m : ℕ) (x : Multiplicative (ZMod m)) : x ^ m = 1 :=
  (congrArg (x ^ ·) (natCard_mult_zmod m).symm).trans pow_card_eq_one'

private lemma isSolvable_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Group.IsSolvable G₁] [Group.IsSolvable G₂] : Group.IsSolvable (G₁ × G₂) :=
  Group.isSolvable_of_ker_le_range (MonoidHom.inl G₁ G₂) (MonoidHom.snd G₁ G₂)
    fun x hx ↦ ⟨x.1, Prod.ext rfl hx.symm⟩

private lemma card_filter_eq_natCard {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = Nat.card {x : α // p x} := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
    fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma natCard_powSol_ker_of_sq_eq_one {G M : Type*} [Group G] [One M] (ψ : G → M)
    (h1 : ψ 1 = 1) (hsq : ∀ g : G, ψ g = 1 → g ^ 2 = 1) (d : ℕ) :
    Nat.card {g : G // g ^ d = 1 ∧ ψ g = 1} =
      if 2 ∣ d then Nat.card {g : G // ψ g = 1} else 1 := by
  by_cases h2 : 2 ∣ d
  · rw [ite_eq_left h2]
    obtain ⟨k, rfl⟩ := h2
    exact Nat.card_congr
      ⟨fun g ↦ ⟨g.1, g.2.2⟩,
        fun g ↦ ⟨g.1, ⟨by rw [pow_mul, hsq g.1 g.2, one_pow], g.2⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rw [ite_eq_right h2]
    have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    let e : {g : G // g ^ d = 1 ∧ ψ g = 1} ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨1, ⟨one_pow d, h1⟩⟩, fun g ↦ by
        apply Subtype.ext
        have hdvd1 : orderOf g.1 ∣ 1 := by
          rw [← hcop.gcd_eq_one]
          exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one g.2.1)
            (orderOf_dvd_of_pow_eq_one (hsq g.1 g.2.2))
        exact (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1)).symm,
        fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_unique]

private lemma affineComp_pow_left_toAdd {p : ℕ} {H : Type*} [Group H]
    (ψ : H →* (ZMod p)ˣ) (x : Multiplicative (ZMod p)) (h : H) (n : ℕ) :
    Multiplicative.toAdd
        ((⟨x, h⟩ : Multiplicative (ZMod p) ⋊[(TauCeti.affineAction (ZMod p)).comp ψ] H) ^
          n).left =
      (∑ k ∈ Finset.range n, (ψ h : ZMod p) ^ k) * Multiplicative.toAdd x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, SemidirectProduct.mul_left, SemidirectProduct.pow_right, toAdd_mul, ih,
      MonoidHom.comp_apply, TauCeti.affineAction_apply_toAdd, map_pow, Units.val_pow_eq_pow_val,
      Finset.sum_range_succ, add_mul]

private lemma affineComp_pow_left_of_ne_one {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]
    (ψ : H →* (ZMod p)ˣ) (x : Multiplicative (ZMod p)) {h : H} {n : ℕ}
    (hh : h ^ n = 1) (hψ : ψ h ≠ 1) :
    ((⟨x, h⟩ : Multiplicative (ZMod p) ⋊[(TauCeti.affineAction (ZMod p)).comp ψ] H) ^
      n).left = 1 := by
  apply Multiplicative.toAdd.injective
  rw [affineComp_pow_left_toAdd, toAdd_one]
  have hun : (ψ h : ZMod p) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hh, map_one, Units.val_one]
  have hsub_ne : (ψ h : ZMod p) - 1 ≠ 0 :=
    sub_ne_zero.mpr fun hv ↦ hψ (Units.ext hv)
  have hmul : (∑ k ∈ Finset.range n, (ψ h : ZMod p) ^ k) * ((ψ h : ZMod p) - 1) = 0 := by
    rw [geom_sum_mul, hun, sub_self]
  rw [(mul_eq_zero.mp hmul).resolve_right hsub_ne, zero_mul]

private lemma affineComp_exponentType {p : ℕ} [Fact p.Prime] {H : Type*} [Group H] [Finite H]
    (ψ : H →* (ZMod p)ˣ) (n : ℕ) :
    Monoid.exponentType
        (Multiplicative (ZMod p) ⋊[(TauCeti.affineAction (ZMod p)).comp ψ] H) n =
      n.gcd p * Nat.card {h : H // h ^ n = 1 ∧ ψ h = 1} +
        p * Nat.card {h : H // h ^ n = 1 ∧ ψ h ≠ 1} := by
  classical
  let _ := Fintype.ofFinite H
  let φ : H →* MulAut (Multiplicative (ZMod p)) := (TauCeti.affineAction (ZMod p)).comp ψ
  rw [SemidirectProduct.exponentType_eq_sum_fibers,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun h : H ↦ h ^ n = 1)]
  have hzero : ∑ h ∈ Finset.univ.filter (fun h : H ↦ ¬ h ^ n = 1),
      Nat.card {x : Multiplicative (ZMod p) // (⟨x, h⟩ : Multiplicative (ZMod p) ⋊[φ] H) ^ n = 1} =
        0 :=
    Finset.sum_eq_zero fun h hh ↦ by
      have : IsEmpty
          {x : Multiplicative (ZMod p) // (⟨x, h⟩ : Multiplicative (ZMod p) ⋊[φ] H) ^ n = 1} :=
        ⟨fun x ↦ (Finset.mem_filter.mp hh).2
          ((SemidirectProduct.pow_eq_one_iff ⟨x.1, h⟩ n).mp x.2).2⟩
      exact Nat.card_of_isEmpty
  rw [hzero, add_zero, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun h : H ↦ h ^ n = 1) (fun h : H ↦ ψ h = 1)]
  simp only [Finset.filter_filter]
  congr 1
  · have hfib1 : ∀ h ∈ Finset.univ.filter (fun h : H ↦ h ^ n = 1 ∧ ψ h = 1),
        Nat.card
            {x : Multiplicative (ZMod p) // (⟨x, h⟩ : Multiplicative (ZMod p) ⋊[φ] H) ^ n = 1} =
          n.gcd p := fun h hh ↦ by
      obtain ⟨hhn, hψ1⟩ := (Finset.mem_filter.mp hh).2
      have hker : ∀ x : Multiplicative (ZMod p),
          (⟨x, h⟩ : Multiplicative (ZMod p) ⋊[φ] H).right ∈ φ.ker :=
        fun _ ↦ MonoidHom.mem_ker.mpr (by simp [φ, hψ1])
      rw [← Monoid.exponentType_multiplicative_zmod p n, Monoid.exponentType_def]
      exact Nat.card_congr
        ⟨fun x ↦ ⟨x.1, by
            have hx := ((SemidirectProduct.pow_eq_one_iff ⟨x.1, h⟩ n).mp x.2).1
            rwa [SemidirectProduct.pow_of_mem_ker (hker x.1)] at hx⟩,
          fun x ↦ ⟨x.1, by
            rw [SemidirectProduct.pow_of_mem_ker (hker x.1)]
            exact SemidirectProduct.ext x.2 hhn⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Finset.sum_congr rfl hfib1, Finset.sum_const, smul_eq_mul, mul_comm, card_filter_eq_natCard]
  · have hfib2 : ∀ h ∈ Finset.univ.filter (fun h : H ↦ h ^ n = 1 ∧ ψ h ≠ 1),
        Nat.card
            {x : Multiplicative (ZMod p) // (⟨x, h⟩ : Multiplicative (ZMod p) ⋊[φ] H) ^ n = 1} =
          p := fun h hh ↦ by
      obtain ⟨hhn, hψne⟩ := (Finset.mem_filter.mp hh).2
      refine (Nat.card_congr
        ⟨Subtype.val, fun x ↦ ⟨x, (SemidirectProduct.pow_eq_one_iff _ _).mpr
            ⟨affineComp_pow_left_of_ne_one ψ x hhn hψne, hhn⟩⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (natCard_mult_zmod p)
    rw [Finset.sum_congr rfl hfib2, Finset.sum_const, smul_eq_mul, mul_comm, card_filter_eq_natCard]

/-! ### 2. Factor Group $S_4 = C_7 \rtimes C_3$ (`SmallGroup(21, 1)`) -/

/-- The unit $2 \in (\mathbb{Z}/7\mathbb{Z})^\times$ of multiplicative order $3$, defining the
non-abelian split metacyclic group $S_4 = C_7 \rtimes C_3$. -/
@[expose] def s4Unit : (ZMod 7)ˣ :=
  ⟨2, 4, by decide, by decide⟩

@[simp]
theorem val_s4Unit : (s4Unit : ZMod 7) = 2 := rfl

/-- The unit `s4Unit` satisfies `s4Unit ^ 3 = 1` in `(ZMod 7)ˣ`. -/
theorem s4Unit_cube : s4Unit ^ 3 = 1 := by
  decide

/-- Factor group $S_4 = C_7 \rtimes C_3$ (`SmallGroup(21, 1)`), of order $21$ and exponent $21$. -/
abbrev S4 : Type := SplitMetacyclicGroup 7 3 s4Unit s4Unit_cube

/-- `S4` is a finite group. -/
instance instFiniteS4 : Finite S4 :=
  Finite.of_equiv (Multiplicative (ZMod 7) × Multiplicative (ZMod 3))
    SemidirectProduct.equivProd.symm

/-- The factor group $S_4 = C_7 \rtimes C_3$ has cardinality $21$. -/
theorem s4_natCard : Nat.card S4 = 21 :=
  SplitMetacyclicGroup.nat_card 7 3 s4Unit s4Unit_cube

/-- Every element of $S_4$ satisfies $g^{21} = 1$. -/
theorem s4_pow_21 : ∀ g : S4, g ^ 21 = 1 := fun g ↦
  (congrArg (g ^ ·) s4_natCard.symm).trans pow_card_eq_one'

/-- Every element of $S_4$ satisfies $g^{168} = 1$. -/
theorem s4_pow_168 : ∀ g : S4, g ^ 168 = 1 := fun g ↦ by
  rw [show (168 : ℕ) = 21 * 8 by rfl, pow_mul, s4_pow_21 g, one_pow]

/-- The factor group $S_4 = C_7 \rtimes C_3$ is solvable. -/
theorem s4_isSolvable : Group.IsSolvable S4 :=
  SemidirectProduct.isSolvable

/-- The factor group $S_4 = C_7 \rtimes C_3$ is non-commutative. -/
theorem s4_not_isMulCommutative : ¬ IsMulCommutative S4 := by
  rw [SplitMetacyclicGroup.isMulCommutative_iff]
  decide

/-- Tabular values of the exponent type $e_{S_4}(d)$ on the $16$ positive divisors of $168$
(defaulting to `0` on non-divisors of `168`). -/
@[expose] def tableExpS4 : ℕ → ℕ
  | 1 | 2 | 4 | 8 => 1
  | 7 | 14 | 28 | 56 => 7
  | 3 | 6 | 12 | 24 => 15
  | 21 | 42 | 84 | 168 => 21
  | _ => 0

private def s4ActHom : Multiplicative (ZMod 3) →* (ZMod 7)ˣ where
  toFun c := s4Unit ^ (Multiplicative.toAdd c).val
  map_one' := by simp
  map_mul' c₁ c₂ := by
    rw [toAdd_mul, ZMod.val_add, ← pow_add]
    conv_rhs =>
      rw [← Nat.div_add_mod ((Multiplicative.toAdd c₁).val + (Multiplicative.toAdd c₂).val) 3]
    rw [pow_add, pow_mul, s4Unit_cube, one_pow, one_mul]

private lemma s4_action_eq_affineComp :
    SplitMetacyclicGroup.action 7 3 s4Unit s4Unit_cube =
      (TauCeti.affineAction (ZMod 7)).comp s4ActHom := by
  refine MonoidHom.ext fun c ↦ MulEquiv.ext fun x ↦ Multiplicative.toAdd.injective ?_
  rw [SplitMetacyclicGroup.action_apply_toAdd, MonoidHom.comp_apply,
    TauCeti.affineAction_apply_toAdd]
  congr 1

/-- Closed-form exponent type of $S_4 = C_7 \rtimes C_3$ across all $n \in \mathbb{N}$:
$e_{S_4}(n) = \gcd(n, 7) + 14$ if $3 \mid n$, and $\gcd(n, 7)$ otherwise. -/
theorem s4_exponentType_eq (n : ℕ) :
    Monoid.exponentType S4 n = n.gcd 7 + if 3 ∣ n then 14 else 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let ψ : Multiplicative (ZMod 3) →* (ZMod 7)ˣ := s4ActHom
  have hψ_iff : ∀ h : Multiplicative (ZMod 3), ψ h = 1 ↔ h = 1 := by
    intro h
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective h
    change s4Unit ^ j.val = 1 ↔ Multiplicative.ofAdd j = 1
    revert j
    decide
  change Monoid.exponentType
      (Multiplicative (ZMod 7) ⋊[SplitMetacyclicGroup.action 7 3 s4Unit s4Unit_cube]
        Multiplicative (ZMod 3)) n = _
  rw [s4_action_eq_affineComp, affineComp_exponentType ψ n]
  have hker_card : Nat.card {h : Multiplicative (ZMod 3) // h ^ n = 1 ∧ ψ h = 1} = 1 := by
    let e : {h : Multiplicative (ZMod 3) // h ^ n = 1 ∧ ψ h = 1} ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨1, ⟨one_pow n, map_one ψ⟩⟩,
        fun h ↦ Subtype.ext ((hψ_iff h.1).mp h.2.2).symm, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_unique]
  have hnotker_card :
      Nat.card {h : Multiplicative (ZMod 3) // h ^ n = 1 ∧ ψ h ≠ 1} = if 3 ∣ n then 2 else 0 := by
    have hsplit :
        Monoid.powSolSet n (Multiplicative (ZMod 3)) ≃
          {h : Multiplicative (ZMod 3) // h ^ n = 1 ∧ ψ h = 1} ⊕
            {h : Multiplicative (ZMod 3) // h ^ n = 1 ∧ ψ h ≠ 1} :=
      ⟨fun h ↦ if h1 : ψ h.1 = 1 then Sum.inl ⟨h.1, ⟨h.2, h1⟩⟩ else Sum.inr ⟨h.1, ⟨h.2, h1⟩⟩,
        fun | Sum.inl h => ⟨h.1, h.2.1⟩ | Sum.inr h => ⟨h.1, h.2.1⟩,
        fun h ↦ by by_cases h1 : ψ h.1 = 1 <;> simp [h1],
        fun s ↦ by rcases s with h | h <;> simp [h.2.2]⟩
    have htot := Nat.card_congr hsplit
    rw [← Monoid.exponentType_def, Monoid.exponentType_multiplicative_zmod, Nat.card_sum,
      hker_card] at htot
    by_cases h3 : 3 ∣ n
    · rw [ite_eq_left h3]
      have hgcd : n.gcd 3 = 3 := Nat.gcd_eq_right h3
      omega
    · rw [ite_eq_right h3]
      have hgcd : n.gcd 3 = 1 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.gcd_eq_one
      omega
  rw [hker_card, hnotker_card, mul_one]
  split_ifs <;> rfl

/-- Exponent type of $S_4$ across all $n \in \mathbb{N}$ via `n.gcd 168`. -/
theorem s4_exponentType (n : ℕ) : Monoid.exponentType S4 n = tableExpS4 (n.gcd 168) := by
  rw [Monoid.exponentType_eq_gcd_of_forall_pow_eq_one s4_pow_168 n, s4_exponentType_eq]
  rcases dvd_168_cases (Nat.gcd_dvd_right n 168) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Exponent type of $S_4$ across all $n \in \mathbb{N}$ via `n.gcd 21`. -/
theorem s4_exponentType_gcd_21 (n : ℕ) : Monoid.exponentType S4 n = tableExpS4 (n.gcd 21) := by
  rw [Monoid.exponentType_eq_gcd_of_forall_pow_eq_one s4_pow_21 n, s4_exponentType_eq]
  have hdvd : (n.gcd 21) ∣ 168 := (Nat.gcd_dvd_right n 21).trans (by decide : 21 ∣ 168)
  rcases dvd_168_cases hdvd with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- On every divisor $d \mid 168$, `Monoid.exponentType S4 d = tableExpS4 d`. -/
theorem s4_exponentType_of_dvd {d : ℕ} (hd : d ∣ 168) :
    Monoid.exponentType S4 d = tableExpS4 d := by
  rw [s4_exponentType d, Nat.gcd_eq_left hd]

/-! ### 3. Factor Group $S_5 = C_{12} \times Q_8$ (`SmallGroup(96, 166)`) -/

/-- Factor group $S_5 = C_{12} \times Q_8$ (`SmallGroup(96, 166)`), of order $96$ and
exponent $12$. -/
abbrev S5 : Type := Multiplicative (ZMod 12) × QuaternionGroup 2

/-- The factor group $S_5 = C_{12} \times Q_8$ has cardinality $96$. -/
theorem s5_natCard : Nat.card S5 = 96 := by
  rw [Nat.card_prod, natCard_mult_zmod, Nat.card_eq_fintype_card, QuaternionGroup.card]

private lemma quaternion2_pow_4 (q : QuaternionGroup 2) : q ^ 4 = 1 := by
  rcases q with i | i
  · have ha_pow : ∀ (k : ℕ) (j : ZMod 4),
        (QuaternionGroup.a j : QuaternionGroup 2) ^ k = QuaternionGroup.a (k • j) := by
      intro k j
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, QuaternionGroup.a_mul_a, succ_nsmul]
    rw [ha_pow 4 i, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  · exact orderOf_dvd_iff_pow_eq_one.mp (by rw [QuaternionGroup.orderOf_xa])

/-- Every element of $S_5 = C_{12} \times Q_8$ satisfies $g^{12} = 1$. -/
theorem s5_pow_12 : ∀ g : S5, g ^ 12 = 1 := fun g ↦ by
  refine Prod.ext (mult_zmod_pow_self 12 g.1) ?_
  let q : QuaternionGroup 2 := g.2
  change q ^ 12 = 1
  rw [show (12 : ℕ) = 4 * 3 by rfl, pow_mul, quaternion2_pow_4 q, one_pow]

/-- Every element of $S_5 = C_{12} \times Q_8$ satisfies $g^{24} = 1$. -/
theorem s5_pow_24 : ∀ g : S5, g ^ 24 = 1 := fun g ↦ by
  rw [show (24 : ℕ) = 12 * 2 by rfl, pow_mul, s5_pow_12 g, one_pow]

/-- Every element of $S_5 = C_{12} \times Q_8$ satisfies $g^{168} = 1$. -/
theorem s5_pow_168 : ∀ g : S5, g ^ 168 = 1 := fun g ↦ by
  rw [show (168 : ℕ) = 24 * 7 by rfl, pow_mul, s5_pow_24 g, one_pow]

/-- The factor group $S_5 = C_{12} \times Q_8$ is solvable. -/
theorem s5_isSolvable : Group.IsSolvable S5 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (QuaternionGroup 2) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl
  have hnil : Group.IsNilpotent (QuaternionGroup 2) := (IsPGroup.of_card hcard).isNilpotent
  exact isSolvable_prod

/-- Tabular values of the exponent type $e_{S_5}(d)$ on the $16$ positive divisors of $168$
(defaulting to `0` on non-divisors of `168`). -/
@[expose] def tableExpS5 : ℕ → ℕ
  | 1 | 7 => 1
  | 3 | 21 => 3
  | 2 | 14 => 4
  | 6 | 42 => 12
  | 4 | 8 | 28 | 56 => 32
  | 12 | 24 | 84 | 168 => 96
  | _ => 0

/-- Closed-form exponent type of $S_5 = C_{12} \times Q_8$ across all $n \in \mathbb{N}$:
$e_{S_5}(n) = \gcd(n, 12) \cdot (\gcd(n, 4) +
(\text{if } 4 \mid n \text{ then } 4 \text{ else } 0))$. -/
theorem s5_exponentType_eq (n : ℕ) :
    Monoid.exponentType S5 n = n.gcd 12 * (n.gcd 4 + if 4 ∣ n then 4 else 0) := by
  rw [Monoid.exponentType_prod, Monoid.exponentType_multiplicative_zmod,
    QuaternionGroup.exponentType_eq]

/-- Exponent type of $S_5$ across all $n \in \mathbb{N}$ via `n.gcd 168`. -/
theorem s5_exponentType (n : ℕ) : Monoid.exponentType S5 n = tableExpS5 (n.gcd 168) := by
  rw [Monoid.exponentType_eq_gcd_of_forall_pow_eq_one s5_pow_168 n, s5_exponentType_eq]
  rcases dvd_168_cases (Nat.gcd_dvd_right n 168) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Exponent type of $S_5$ across all $n \in \mathbb{N}$ via `n.gcd 24`. -/
theorem s5_exponentType_gcd_24 (n : ℕ) : Monoid.exponentType S5 n = tableExpS5 (n.gcd 24) := by
  rw [Monoid.exponentType_eq_gcd_of_forall_pow_eq_one s5_pow_24 n, s5_exponentType_eq]
  have hdvd : (n.gcd 24) ∣ 168 := (Nat.gcd_dvd_right n 24).trans (by decide : 24 ∣ 168)
  rcases dvd_168_cases hdvd with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- On every divisor $d \mid 168$, `Monoid.exponentType S5 d = tableExpS5 d`. -/
theorem s5_exponentType_of_dvd {d : ℕ} (hd : d ∣ 168) :
    Monoid.exponentType S5 d = tableExpS5 d := by
  rw [s5_exponentType d, Nat.gcd_eq_left hd]

/-! ### 4. Canonical Quotient $A_4 \to C_3$ and Power-Solution Counts on $A_4$ -/

section A4

private def pairPart : Fin 4 → Fin 4 → Fin 3
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 0
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 1
  | _, _ => 2

private lemma pairPart_comm (a b : Fin 4) : pairPart a b = pairPart b a := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma pairPart_eq_of_pairwise_ne {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    pairPart a b = pairPart c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [pairPart]

private lemma pairPart_eq_iff_same_or_disjoint {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d) :
    pairPart a b = pairPart c d ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all [pairPart]

private lemma pairPart_apply_eq (σ : Equiv.Perm (Fin 4)) {a b c d : Fin 4}
    (hab : a ≠ b) (hcd : c ≠ d) (h : pairPart a b = pairPart c d) :
    pairPart (σ a) (σ b) = pairPart (σ c) (σ d) := by
  rcases (pairPart_eq_iff_same_or_disjoint hab hcd).mp h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hac, had, hbc, hbd⟩
  · rfl
  · exact pairPart_comm (σ a) (σ b)
  · exact pairPart_eq_of_pairwise_ne (σ.injective.ne hab) (σ.injective.ne hac)
      (σ.injective.ne had) (σ.injective.ne hbc) (σ.injective.ne hbd) (σ.injective.ne hcd)

private def perm4Act3 (σ : Equiv.Perm (Fin 4)) : Fin 3 → Fin 3
  | 0 => pairPart (σ 0) (σ 1)
  | 1 => pairPart (σ 0) (σ 2)
  | 2 => pairPart (σ 0) (σ 3)

private lemma perm4Act3_pairPart (σ : Equiv.Perm (Fin 4)) {a b : Fin 4} (hab : a ≠ b) :
    perm4Act3 σ (pairPart a b) = pairPart (σ a) (σ b) := by
  have hcase : ∀ p : Fin 3, pairPart a b = p → perm4Act3 σ p = pairPart (σ a) (σ b) := by
    intro p hp
    fin_cases p
    · exact pairPart_apply_eq σ (by decide) hab hp.symm
    · exact pairPart_apply_eq σ (by decide) hab hp.symm
    · exact pairPart_apply_eq σ (by decide) hab hp.symm
  exact hcase (pairPart a b) rfl

private lemma perm4Act3_one (i : Fin 3) : perm4Act3 1 i = i := by
  fin_cases i <;> rfl

private lemma perm4Act3_mul (σ τ : Equiv.Perm (Fin 4)) (i : Fin 3) :
    perm4Act3 (σ * τ) i = perm4Act3 σ (perm4Act3 τ i) := by
  fin_cases i
  · exact (perm4Act3_pairPart σ (τ.injective.ne (by decide : (0 : Fin 4) ≠ 1))).symm
  · exact (perm4Act3_pairPart σ (τ.injective.ne (by decide : (0 : Fin 4) ≠ 2))).symm
  · exact (perm4Act3_pairPart σ (τ.injective.ne (by decide : (0 : Fin 4) ≠ 3))).symm

private def perm4ToPerm3 : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) where
  toFun σ :=
    { toFun := perm4Act3 σ
      invFun := perm4Act3 σ⁻¹
      left_inv := fun i ↦ by rw [← perm4Act3_mul, inv_mul_cancel, perm4Act3_one]
      right_inv := fun i ↦ by rw [← perm4Act3_mul, mul_inv_cancel, perm4Act3_one] }
  map_one' := Equiv.ext perm4Act3_one
  map_mul' σ τ := Equiv.ext (perm4Act3_mul σ τ)

private lemma sign_perm4ToPerm3_swap {a b : Fin 4} (hab : a ≠ b) :
    Equiv.Perm.sign (perm4ToPerm3 (Equiv.swap a b)) = -1 := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

private lemma sign_perm4ToPerm3 (σ : Equiv.Perm (Fin 4)) :
    Equiv.Perm.sign (perm4ToPerm3 σ) = Equiv.Perm.sign σ := by
  refine Equiv.Perm.swap_induction_on σ (by simp) fun σ a b hab ih ↦ ?_
  rw [map_mul, map_mul, map_mul, ih, Equiv.Perm.sign_swap hab, sign_perm4ToPerm3_swap hab]

private lemma perm3_even_apply_val (τ : Equiv.Perm (Fin 3)) (hτ : Equiv.Perm.sign τ = 1)
    (i : Fin 3) : ((τ i).val : ZMod 3) = ((τ 0).val : ZMod 3) + (i.val : ZMod 3) := by
  revert τ hτ i
  decide

private lemma perm3_eq_one_of_sign_one_of_apply_zero (τ : Equiv.Perm (Fin 3))
    (hτ : Equiv.Perm.sign τ = 1) (h0 : ((τ 0).val : ZMod 3) = 0) : τ = 1 := by
  revert τ hτ h0
  decide

/-- The alternating group $A_4$ has cardinality $12$. -/
theorem a4_natCard : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  rw [nat_card_alternatingGroup]
  simp [Nat.factorial]

/-- The alternating group $A_4$ is solvable. -/
theorem a4_isSolvable : Group.IsSolvable (alternatingGroup (Fin 4)) :=
  alternatingGroup.isSolvable (by simp)

/-- Canonical order-$3$ quotient homomorphism $A_4 \to C_3$ induced by the action of $A_4$ on the
three partitions of `Fin 4` into two unordered pairs, with kernel the Klein four-group $V_4$. -/
def a4ToZMod3 : alternatingGroup (Fin 4) →* Multiplicative (ZMod 3) where
  toFun σ := Multiplicative.ofAdd (((perm4ToPerm3 σ.1) 0).val : ZMod 3)
  map_one' := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_one]
    change (((perm4ToPerm3 (1 : Equiv.Perm (Fin 4))) 0).val : ZMod 3) = 0
    rw [map_one]
    rfl
  map_mul' σ τ := by
    apply Multiplicative.toAdd.injective
    have hσ : Equiv.Perm.sign (perm4ToPerm3 σ.1) = 1 := by
      rw [sign_perm4ToPerm3, Equiv.Perm.mem_alternatingGroup.mp σ.2]
    have hmul : (perm4ToPerm3 (σ * τ).1) 0 = perm4ToPerm3 σ.1 (perm4ToPerm3 τ.1 0) := by
      rw [Subgroup.coe_mul, map_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    rw [toAdd_ofAdd, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, hmul, perm3_even_apply_val _ hσ]

private lemma a4ToZMod3_apply (σ : alternatingGroup (Fin 4)) :
    a4ToZMod3 σ = Multiplicative.ofAdd (((perm4ToPerm3 σ.1) 0).val : ZMod 3) := rfl

/-- The homomorphism `a4ToZMod3 : A₄ →* C₃` is surjective. -/
theorem a4ToZMod3_surjective : Function.Surjective a4ToZMod3 := by
  let c : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hc : a4ToZMod3 c = Multiplicative.ofAdd (2 : ZMod 3) := by
    rw [a4ToZMod3_apply]
    decide
  intro z
  obtain ⟨k, rfl⟩ := Multiplicative.ofAdd.surjective z
  fin_cases k
  · exact ⟨1, map_one a4ToZMod3⟩
  · exact ⟨c ^ 2, by rw [map_pow, hc]; decide⟩
  · exact ⟨c, hc⟩

private lemma a4_ker_iff (σ : alternatingGroup (Fin 4)) :
    a4ToZMod3 σ = 1 ↔ perm4ToPerm3 σ.1 = 1 := by
  constructor
  · intro h
    have h0 : (((perm4ToPerm3 σ.1) 0).val : ZMod 3) = 0 := by
      simpa [a4ToZMod3_apply] using congrArg Multiplicative.toAdd h
    have hsign : Equiv.Perm.sign (perm4ToPerm3 σ.1) = 1 := by
      rw [sign_perm4ToPerm3, Equiv.Perm.mem_alternatingGroup.mp σ.2]
    exact perm3_eq_one_of_sign_one_of_apply_zero _ hsign h0
  · intro h
    apply Multiplicative.toAdd.injective
    rw [a4ToZMod3_apply, toAdd_ofAdd, toAdd_one, h]
    rfl

private def kleinFourElem : Fin 4 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 2 => Equiv.swap 0 2 * Equiv.swap 1 3
  | 3 => Equiv.swap 0 3 * Equiv.swap 1 2

private lemma kleinFourElem_mem_a4 (i : Fin 4) : kleinFourElem i ∈ alternatingGroup (Fin 4) := by
  fin_cases i <;> exact Equiv.Perm.mem_alternatingGroup.mpr (by decide)

private lemma kleinFourElem_ker (i : Fin 4) :
    a4ToZMod3 ⟨kleinFourElem i, kleinFourElem_mem_a4 i⟩ = 1 := by
  rw [a4ToZMod3_apply]
  fin_cases i <;> decide

private lemma kleinFourElem_apply_zero (i : Fin 4) : kleinFourElem i 0 = i := by
  fin_cases i <;> decide

private lemma kleinFourElem_sq (i : Fin 4) : kleinFourElem i ^ 2 = 1 := by
  fin_cases i <;> decide

private lemma perm4_eq_kleinFourElem_of_perm4ToPerm3_eq_one {σ : Equiv.Perm (Fin 4)}
    (hσ : perm4ToPerm3 σ = 1) : σ = kleinFourElem (σ 0) := by
  have h : ∀ τ : Equiv.Perm (Fin 4), perm4ToPerm3 τ = 1 → τ = kleinFourElem (τ 0) := by decide
  exact h σ hσ

private def a4KerEquivFin4 : {σ : alternatingGroup (Fin 4) // a4ToZMod3 σ = 1} ≃ Fin 4 where
  toFun h := h.1.1 0
  invFun i := ⟨⟨kleinFourElem i, kleinFourElem_mem_a4 i⟩, kleinFourElem_ker i⟩
  left_inv h := by
    apply Subtype.ext
    apply Subtype.ext
    exact (perm4_eq_kleinFourElem_of_perm4ToPerm3_eq_one ((a4_ker_iff h.1).mp h.2)).symm
  right_inv i := kleinFourElem_apply_zero i

private lemma a4_ker_natCard : Nat.card {σ : alternatingGroup (Fin 4) // a4ToZMod3 σ = 1} = 4 := by
  rw [Nat.card_congr a4KerEquivFin4, Nat.card_fin]

private lemma a4_not_ker_natCard :
    Nat.card {σ : alternatingGroup (Fin 4) // a4ToZMod3 σ ≠ 1} = 8 := by
  have hsplit : alternatingGroup (Fin 4) ≃
      {σ : alternatingGroup (Fin 4) // a4ToZMod3 σ = 1} ⊕
        {σ : alternatingGroup (Fin 4) // a4ToZMod3 σ ≠ 1} :=
    (Equiv.sumCompl (fun σ : alternatingGroup (Fin 4) ↦ a4ToZMod3 σ = 1)).symm
  have hsum := Nat.card_congr hsplit
  rw [a4_natCard, Nat.card_sum, a4_ker_natCard] at hsum
  omega

/-- Every element in the kernel $V_4 = \ker(\mathrm{a4ToZMod3})$ satisfies $\sigma^2 = 1$. -/
theorem a4_ker_pow_two : ∀ σ ∈ a4ToZMod3.ker, σ ^ 2 = 1 := fun σ hσ ↦ by
  have h := perm4_eq_kleinFourElem_of_perm4ToPerm3_eq_one ((a4_ker_iff σ).mp hσ)
  apply Subtype.ext
  rw [Subgroup.coe_pow, OneMemClass.coe_one, h]
  exact kleinFourElem_sq (σ.1 0)

private lemma a4_not_ker_pow_three (σ : alternatingGroup (Fin 4)) (hσ : a4ToZMod3 σ ≠ 1) :
    σ ^ 3 = 1 := by
  have hker3 : a4ToZMod3 (σ ^ 3) = 1 := by
    rw [map_pow]
    exact mult_zmod_pow_self 3 (a4ToZMod3 σ)
  have hEq := perm4_eq_kleinFourElem_of_perm4ToPerm3_eq_one ((a4_ker_iff (σ ^ 3)).mp hker3)
  by_contra hne
  have hi_ne : (σ ^ 3).1 0 ≠ 0 := fun h0 ↦ hne (Subtype.ext (by rw [hEq, h0]; rfl))
  let i : Fin 4 := (σ ^ 3).1 0
  have hcomm : σ.1 * (σ ^ 3).1 = (σ ^ 3).1 * σ.1 :=
    congrArg Subtype.val (by group : σ * σ ^ 3 = σ ^ 3 * σ)
  have hpair_all : ∀ j : Fin 4, j ≠ 0 → ∀ x : Fin 4,
      pairPart x (kleinFourElem j x) = pairPart 0 j := by
    intro j hj x
    fin_cases j <;> first | exact absurd rfl hj | (fin_cases x <;> decide)
  have hfix : perm4ToPerm3 σ.1 (pairPart 0 i) = pairPart 0 i := by
    change perm4Act3 σ.1 (pairPart 0 i) = pairPart 0 i
    rw [perm4Act3_pairPart σ.1 hi_ne.symm]
    have hact : σ.1 i = (σ ^ 3).1 (σ.1 0) := by
      simpa [Equiv.Perm.coe_mul, i] using congrArg (fun f : Equiv.Perm (Fin 4) ↦ f 0) hcomm
    rw [hact, hEq]
    exact hpair_all i hi_ne (σ.1 0)
  have hsign : Equiv.Perm.sign (perm4ToPerm3 σ.1) = 1 := by
    rw [sign_perm4ToPerm3, Equiv.Perm.mem_alternatingGroup.mp σ.2]
  have hval := perm3_even_apply_val (perm4ToPerm3 σ.1) hsign (pairPart 0 i)
  rw [hfix] at hval
  have h0 : (((perm4ToPerm3 σ.1) 0).val : ZMod 3) = 0 :=
    add_right_cancel (by rw [← hval, zero_add])
  exact hσ ((a4_ker_iff σ).mpr (perm3_eq_one_of_sign_one_of_apply_zero _ hsign h0))

/-- Every element of $A_4$ satisfies $\sigma^6 = 1$. -/
theorem a4Pow6 : ∀ σ : alternatingGroup (Fin 4), σ ^ 6 = 1 := fun σ ↦ by
  by_cases hσ : a4ToZMod3 σ = 1
  · rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, a4_ker_pow_two σ hσ, one_pow]
  · rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, a4_not_ker_pow_three σ hσ, one_pow]

/-- Number of solutions to $\sigma^d = 1$ inside $\ker(\mathrm{a4ToZMod3}) = V_4$:
$4$ if $2 \mid d$, and $1$ otherwise. -/
theorem a4_ker_powSol_natCard (d : ℕ) :
    Nat.card {σ : alternatingGroup (Fin 4) // σ ^ d = 1 ∧ a4ToZMod3 σ = 1} =
      if 2 ∣ d then 4 else 1 := by
  rw [natCard_powSol_ker_of_sq_eq_one a4ToZMod3 (map_one a4ToZMod3) a4_ker_pow_two d,
    a4_ker_natCard]

/-- Number of solutions to $\sigma^d = 1$ outside $\ker(\mathrm{a4ToZMod3})$ (the eight
$3$-cycles of $A_4$): $8$ if $3 \mid d$, and $0$ otherwise. -/
theorem a4_not_ker_powSol_natCard (d : ℕ) :
    Nat.card {σ : alternatingGroup (Fin 4) // σ ^ d = 1 ∧ a4ToZMod3 σ ≠ 1} =
      if 3 ∣ d then 8 else 0 := by
  by_cases h3 : 3 ∣ d
  · rw [ite_eq_left h3]
    obtain ⟨k, rfl⟩ := h3
    rw [← a4_not_ker_natCard]
    exact Nat.card_congr
      ⟨fun σ ↦ ⟨σ.1, σ.2.2⟩,
        fun σ ↦ ⟨σ.1, ⟨by rw [pow_mul, a4_not_ker_pow_three σ.1 σ.2, one_pow], σ.2⟩⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rw [ite_eq_right h3]
    have hcop : Nat.Coprime d 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    have : IsEmpty {σ : alternatingGroup (Fin 4) // σ ^ d = 1 ∧ a4ToZMod3 σ ≠ 1} :=
      ⟨fun σ ↦ σ.2.2 <| by
        have hcd : (a4ToZMod3 σ.1) ^ d = 1 := by rw [← map_pow, σ.2.1, map_one]
        have hc3 : (a4ToZMod3 σ.1) ^ 3 = 1 := mult_zmod_pow_self 3 (a4ToZMod3 σ.1)
        have hdvd1 : orderOf (a4ToZMod3 σ.1) ∣ 1 := by
          rw [← hcop.gcd_eq_one]
          exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hcd) (orderOf_dvd_of_pow_eq_one hc3)
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1)⟩
    exact Nat.card_of_isEmpty

/-- Closed-form exponent type of $A_4$ across all $d \in \mathbb{N}$:
$e_{A_4}(d) = (\text{if } 2 \mid d \text{ then } 4 \text{ else } 1) +
(\text{if } 3 \mid d \text{ then } 8 \text{ else } 0)$. -/
theorem a4_exponentType_eq (d : ℕ) :
    Monoid.exponentType (alternatingGroup (Fin 4)) d =
      (if 2 ∣ d then 4 else 1) + (if 3 ∣ d then 8 else 0) := by
  let e : Monoid.powSolSet d (alternatingGroup (Fin 4)) ≃
      {σ : alternatingGroup (Fin 4) // σ ^ d = 1 ∧ a4ToZMod3 σ = 1} ⊕
        {σ : alternatingGroup (Fin 4) // σ ^ d = 1 ∧ a4ToZMod3 σ ≠ 1} :=
    ⟨fun σ ↦
        if h : a4ToZMod3 σ.1 = 1 then Sum.inl ⟨σ.1, ⟨σ.2, h⟩⟩ else Sum.inr ⟨σ.1, ⟨σ.2, h⟩⟩,
      fun | Sum.inl σ => ⟨σ.1, σ.2.1⟩ | Sum.inr σ => ⟨σ.1, σ.2.1⟩,
      fun σ ↦ by by_cases h : a4ToZMod3 σ.1 = 1 <;> simp [h],
      fun s ↦ by rcases s with σ | σ <;> simp [σ.2.2]⟩
  rw [Monoid.exponentType_def, Nat.card_congr e, Nat.card_sum, a4_ker_powSol_natCard,
    a4_not_ker_powSol_natCard]

end A4

/-! ### 5. Factor Group $S_6 = C_7 \rtimes (C_4 \times A_4)$ (`SmallGroup(336, 136)`) -/

/-- Unit-valued action homomorphism $C_4 \times A_4 \to (\mathbb{Z}/7\mathbb{Z})^\times$ sending
$(c, \sigma) \mapsto (-1)^c \cdot 2^{\mathrm{a4ToZMod3}(\sigma)}$, defining the semidirect product
$S_6 = C_7 \rtimes (C_4 \times A_4)$. -/
@[expose] def s6ActHom :
    Multiplicative (ZMod 4) × alternatingGroup (Fin 4) →* (ZMod 7)ˣ where
  toFun p :=
    (-1 : (ZMod 7)ˣ) ^ (Multiplicative.toAdd p.1).val *
      s4Unit ^ (Multiplicative.toAdd (a4ToZMod3 p.2)).val
  map_one' := by simp
  map_mul' p q := by
    have hneg_pow4 : (-1 : (ZMod 7)ˣ) ^ 4 = 1 := by decide
    have hc :
        (-1 : (ZMod 7)ˣ) ^ (Multiplicative.toAdd (p.1 * q.1)).val =
          (-1 : (ZMod 7)ˣ) ^ (Multiplicative.toAdd p.1).val *
            (-1 : (ZMod 7)ˣ) ^ (Multiplicative.toAdd q.1).val := by
      rw [toAdd_mul, ZMod.val_add, ← pow_add]
      conv_rhs =>
        rw [← Nat.div_add_mod ((Multiplicative.toAdd p.1).val + (Multiplicative.toAdd q.1).val) 4]
      rw [pow_add, pow_mul, hneg_pow4, one_pow, one_mul]
    have hσ :
        s4Unit ^ (Multiplicative.toAdd (a4ToZMod3 (p.2 * q.2))).val =
          s4Unit ^ (Multiplicative.toAdd (a4ToZMod3 p.2)).val *
            s4Unit ^ (Multiplicative.toAdd (a4ToZMod3 q.2)).val := by
      rw [map_mul, toAdd_mul, ZMod.val_add, ← pow_add]
      conv_rhs =>
        rw [← Nat.div_add_mod
          ((Multiplicative.toAdd (a4ToZMod3 p.2)).val +
            (Multiplicative.toAdd (a4ToZMod3 q.2)).val) 3]
      rw [pow_add, pow_mul, s4Unit_cube, one_pow, one_mul]
    rw [Prod.fst_mul, Prod.snd_mul, hc, hσ, mul_mul_mul_comm]

/-- Definitional expansion of `s6ActHom`. -/
theorem s6ActHom_def (p : Multiplicative (ZMod 4) × alternatingGroup (Fin 4)) :
    s6ActHom p =
      (-1 : (ZMod 7)ˣ) ^ (Multiplicative.toAdd p.1).val *
        s4Unit ^ (Multiplicative.toAdd (a4ToZMod3 p.2)).val := rfl

@[simp, grind =]
theorem s6ActHom_mk (c : Multiplicative (ZMod 4)) (σ : alternatingGroup (Fin 4)) :
    s6ActHom (c, σ) =
      (-1 : (ZMod 7)ˣ) ^ (Multiplicative.toAdd c).val *
        s4Unit ^ (Multiplicative.toAdd (a4ToZMod3 σ)).val := rfl

@[simp]
theorem s6ActHom_eq_one_iff (p : Multiplicative (ZMod 4) × alternatingGroup (Fin 4)) :
    s6ActHom p = 1 ↔ (Multiplicative.toAdd p.1).val % 2 = 0 ∧ a4ToZMod3 p.2 = 1 := by
  have hunit : ∀ (a : ZMod 4) (b : ZMod 3),
      (-1 : (ZMod 7)ˣ) ^ a.val * s4Unit ^ b.val = 1 ↔ a.val % 2 = 0 ∧ b = 0 := by decide
  rw [s6ActHom_def, hunit, ← Multiplicative.toAdd.injective.eq_iff, toAdd_one]

/-- Factor group $S_6 = C_7 \rtimes (C_4 \times A_4)$ (`SmallGroup(336, 136)`), of order $336$ and
exponent $84$. -/
abbrev S6 : Type :=
  Multiplicative (ZMod 7) ⋊[(TauCeti.affineAction (ZMod 7)).comp s6ActHom]
    (Multiplicative (ZMod 4) × alternatingGroup (Fin 4))

/-- `S6` is a finite group. -/
instance instFiniteS6 : Finite S6 :=
  Finite.of_equiv
    (Multiplicative (ZMod 7) × (Multiplicative (ZMod 4) × alternatingGroup (Fin 4)))
    SemidirectProduct.equivProd.symm

/-- The factor group $S_6 = C_7 \rtimes (C_4 \times A_4)$ has cardinality $336$. -/
theorem s6_natCard : Nat.card S6 = 336 := by
  rw [SemidirectProduct.card, Nat.card_prod, natCard_mult_zmod, natCard_mult_zmod, a4_natCard]

private lemma prod_mk_pow {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (a : M₁) (b : M₂) (n : ℕ) :
    (a, b) ^ n = (a ^ n, b ^ n) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    exact Prod.ext (pow_succ a k).symm (pow_succ b k).symm

/-- Every element of $S_6 = C_7 \rtimes (C_4 \times A_4)$ satisfies $g^{84} = 1$. -/
theorem s6_pow_84 : ∀ g : S6, g ^ 84 = 1 := fun ⟨x, c, σ⟩ ↦ by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hc84 : c ^ 84 = 1 := by
    rw [show (84 : ℕ) = 4 * 21 by rfl, pow_mul, mult_zmod_pow_self 4 c, one_pow]
  have hσ84 : σ ^ 84 = 1 := by
    rw [show (84 : ℕ) = 6 * 14 by rfl, pow_mul, a4Pow6 σ, one_pow]
  have hr84 : (c, σ) ^ 84 = 1 := by rw [prod_mk_pow, hc84, hσ84]; rfl
  rw [SemidirectProduct.pow_eq_one_iff]
  refine ⟨?_, hr84⟩
  by_cases hψ : s6ActHom (c, σ) = 1
  · have hker : (c, σ) ∈ ((TauCeti.affineAction (ZMod 7)).comp s6ActHom).ker :=
      MonoidHom.mem_ker.mpr (by rw [MonoidHom.comp_apply, hψ, map_one])
    rw [SemidirectProduct.pow_of_mem_ker hker, show (84 : ℕ) = 7 * 12 by rfl, pow_mul,
      mult_zmod_pow_self 7 x, one_pow]
  · exact affineComp_pow_left_of_ne_one s6ActHom x hr84 hψ

/-- Every element of $S_6 = C_7 \rtimes (C_4 \times A_4)$ satisfies $g^{168} = 1$. -/
theorem s6_pow_168 : ∀ g : S6, g ^ 168 = 1 := fun g ↦ by
  rw [show (168 : ℕ) = 84 * 2 by rfl, pow_mul, s6_pow_84 g, one_pow]

/-- The factor group $S_6 = C_7 \rtimes (C_4 \times A_4)$ is solvable. -/
theorem s6_isSolvable : Group.IsSolvable S6 := by
  have : Group.IsSolvable (alternatingGroup (Fin 4)) := a4_isSolvable
  have : Group.IsSolvable (Multiplicative (ZMod 4) × alternatingGroup (Fin 4)) := isSolvable_prod
  exact SemidirectProduct.isSolvable

/-- Tabular values of the exponent type $e_{S_6}(d)$ on the $16$ positive divisors of $168$
(defaulting to `0` on non-divisors of `168`). -/
@[expose] def tableExpS6 : ℕ → ℕ
  | 1 => 1
  | 7 => 7
  | 2 => 8
  | 14 => 56
  | 3 => 57
  | 21 => 63
  | 4 | 8 => 64
  | 28 | 56 => 112
  | 6 => 120
  | 42 => 168
  | 12 | 24 => 288
  | 84 | 168 => 336
  | _ => 0

private lemma s6ActHom_ker_sq_eq_one (p : Multiplicative (ZMod 4) × alternatingGroup (Fin 4))
    (hp : s6ActHom p = 1) : p ^ 2 = 1 := by
  obtain ⟨hc, hσ⟩ := (s6ActHom_eq_one_iff p).mp hp
  rcases p with ⟨c, σ⟩
  rw [prod_mk_pow]
  refine Prod.ext ?_ (a4_ker_pow_two σ hσ)
  have hc_sq : ∀ a : ZMod 4, a.val % 2 = 0 → (Multiplicative.ofAdd a) ^ 2 = 1 := by decide
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective c
  exact hc_sq a hc

private lemma s6ActHom_ker_natCard :
    Nat.card {p : Multiplicative (ZMod 4) × alternatingGroup (Fin 4) // s6ActHom p = 1} = 8 := by
  let e : {p : Multiplicative (ZMod 4) × alternatingGroup (Fin 4) // s6ActHom p = 1} ≃
      {c : Multiplicative (ZMod 4) // (Multiplicative.toAdd c).val % 2 = 0} ×
        {σ : alternatingGroup (Fin 4) // a4ToZMod3 σ = 1} :=
    ⟨fun p ↦ (⟨p.1.1, ((s6ActHom_eq_one_iff p.1).mp p.2).1⟩,
        ⟨p.1.2, ((s6ActHom_eq_one_iff p.1).mp p.2).2⟩),
      fun q ↦ ⟨(q.1.1, q.2.1), (s6ActHom_eq_one_iff _).mpr ⟨q.1.2, q.2.2⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hc2 :
      Nat.card {c : Multiplicative (ZMod 4) // (Multiplicative.toAdd c).val % 2 = 0} = 2 := by
    let ec : {c : Multiplicative (ZMod 4) // (Multiplicative.toAdd c).val % 2 = 0} ≃
        {a : ZMod 4 // a.val % 2 = 0} :=
      ⟨fun c ↦ ⟨Multiplicative.toAdd c.1, c.2⟩, fun a ↦ ⟨Multiplicative.ofAdd a.1, a.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr ec, Nat.card_eq_fintype_card]
    decide
  rw [Nat.card_congr e, Nat.card_prod, hc2, a4_ker_natCard]

/-- Closed-form exponent type of $S_6 = C_7 \rtimes (C_4 \times A_4)$ across all
$n \in \mathbb{N}$. -/
theorem s6_exponentType_eq (n : ℕ) :
    Monoid.exponentType S6 n =
      n.gcd 7 * (if 2 ∣ n then 8 else 1) +
        7 * (n.gcd 4 * ((if 2 ∣ n then 4 else 1) + (if 3 ∣ n then 8 else 0)) -
          (if 2 ∣ n then 8 else 1)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  let H := Multiplicative (ZMod 4) × alternatingGroup (Fin 4)
  rw [affineComp_exponentType s6ActHom n]
  have hker : Nat.card {h : H // h ^ n = 1 ∧ s6ActHom h = 1} = if 2 ∣ n then 8 else 1 := by
    rw [natCard_powSol_ker_of_sq_eq_one s6ActHom (map_one s6ActHom) s6ActHom_ker_sq_eq_one n,
      s6ActHom_ker_natCard]
  have hsplit : Monoid.powSolSet n H ≃
      {h : H // h ^ n = 1 ∧ s6ActHom h = 1} ⊕ {h : H // h ^ n = 1 ∧ s6ActHom h ≠ 1} :=
    ⟨fun h ↦ if h1 : s6ActHom h.1 = 1 then Sum.inl ⟨h.1, ⟨h.2, h1⟩⟩ else Sum.inr ⟨h.1, ⟨h.2, h1⟩⟩,
      fun | Sum.inl h => ⟨h.1, h.2.1⟩ | Sum.inr h => ⟨h.1, h.2.1⟩,
      fun h ↦ by by_cases h1 : s6ActHom h.1 = 1 <;> simp [h1],
      fun s ↦ by rcases s with h | h <;> simp [h.2.2]⟩
  have hsum := Nat.card_congr hsplit
  rw [← Monoid.exponentType_def, Monoid.exponentType_prod, Monoid.exponentType_multiplicative_zmod,
    a4_exponentType_eq, Nat.card_sum, hker] at hsum
  have hnotker :
      Nat.card {h : H // h ^ n = 1 ∧ s6ActHom h ≠ 1} =
        n.gcd 4 * ((if 2 ∣ n then 4 else 1) + (if 3 ∣ n then 8 else 0)) -
          (if 2 ∣ n then 8 else 1) := by omega
  rw [hker, hnotker]

/-- Exponent type of $S_6$ across all $n \in \mathbb{N}$ via `n.gcd 168`. -/
theorem s6_exponentType (n : ℕ) : Monoid.exponentType S6 n = tableExpS6 (n.gcd 168) := by
  rw [Monoid.exponentType_eq_gcd_of_forall_pow_eq_one s6_pow_168 n, s6_exponentType_eq]
  rcases dvd_168_cases (Nat.gcd_dvd_right n 168) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Exponent type of $S_6$ across all $n \in \mathbb{N}$ via `n.gcd 84`. -/
theorem s6_exponentType_gcd_84 (n : ℕ) : Monoid.exponentType S6 n = tableExpS6 (n.gcd 84) := by
  rw [Monoid.exponentType_eq_gcd_of_forall_pow_eq_one s6_pow_84 n, s6_exponentType_eq]
  have hdvd : (n.gcd 84) ∣ 168 := (Nat.gcd_dvd_right n 84).trans (by decide : 84 ∣ 168)
  rcases dvd_168_cases hdvd with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- On every divisor $d \mid 168$, `Monoid.exponentType S6 d = tableExpS6 d`. -/
theorem s6_exponentType_of_dvd {d : ℕ} (hd : d ∣ 168) :
    Monoid.exponentType S6 d = tableExpS6 d := by
  rw [s6_exponentType d, Nat.gcd_eq_left hd]

private lemma exponentType_exponent_eq_natCard (G : Type*) [Group G] :
    Monoid.exponentType G (Monoid.exponent G) = Nat.card G := by
  rw [Monoid.exponentType_def]
  have huniv : Monoid.powSolSet (Monoid.exponent G) G = Set.univ := by
    ext x
    simp only [Monoid.mem_powSolSet_iff, Set.mem_univ, iff_true]
    exact Monoid.pow_exponent_eq_one x
  rw [huniv]
  exact Nat.card_congr (Equiv.Set.univ G)

/-- The group exponent of $S_4 = C_7 \rtimes C_3$ equals $21$. -/
theorem s4_exponent : Monoid.exponent S4 = 21 := by
  have hEdvd21 : Monoid.exponent S4 ∣ 21 := Monoid.exponent_dvd_of_forall_pow_eq_one s4_pow_21
  have hEdvd : Monoid.exponent S4 ∣ 168 := hEdvd21.trans (by decide : 21 ∣ 168)
  have hEcard : tableExpS4 (Monoid.exponent S4) = 21 := by
    rw [← s4_exponentType_of_dvd hEdvd, exponentType_exponent_eq_natCard, s4_natCard]
  rcases dvd_168_cases hEdvd with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | exact h
    | (exfalso; rw [h] at hEdvd21; exact (by decide : ¬ _ ∣ 21) hEdvd21)
    | (exfalso; rw [h] at hEcard; revert hEcard; decide)

/-- The group exponent of $S_5 = C_{12} \times Q_8$ equals $12$. -/
theorem s5_exponent : Monoid.exponent S5 = 12 := by
  have hEdvd12 : Monoid.exponent S5 ∣ 12 := Monoid.exponent_dvd_of_forall_pow_eq_one s5_pow_12
  have hEdvd : Monoid.exponent S5 ∣ 168 := hEdvd12.trans (by decide : 12 ∣ 168)
  have hEcard : tableExpS5 (Monoid.exponent S5) = 96 := by
    rw [← s5_exponentType_of_dvd hEdvd, exponentType_exponent_eq_natCard, s5_natCard]
  rcases dvd_168_cases hEdvd with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | exact h
    | (exfalso; rw [h] at hEdvd12; exact (by decide : ¬ _ ∣ 12) hEdvd12)
    | (exfalso; rw [h] at hEcard; revert hEcard; decide)

/-- The group exponent of $S_6 = C_7 \rtimes (C_4 \times A_4)$ equals $84$. -/
theorem s6_exponent : Monoid.exponent S6 = 84 := by
  have hEdvd84 : Monoid.exponent S6 ∣ 84 := Monoid.exponent_dvd_of_forall_pow_eq_one s6_pow_84
  have hEdvd : Monoid.exponent S6 ∣ 168 := hEdvd84.trans (by decide : 84 ∣ 168)
  have hEcard : tableExpS6 (Monoid.exponent S6) = 336 := by
    rw [← s6_exponentType_of_dvd hEdvd, exponentType_exponent_eq_natCard, s6_natCard]
  rcases dvd_168_cases hEdvd with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first
    | exact h
    | (exfalso; rw [h] at hEdvd84; exact (by decide : ¬ _ ∣ 84) hEdvd84)
    | (exfalso; rw [h] at hEcard; revert hEcard; decide)

end MullerOrderType

end
