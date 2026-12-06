module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "A result on the
   Chermak-Delgado measure of a finite group", arXiv:2408.16781 (2024-08-15),
   https://arxiv.org/abs/2408.16781. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Papers.arxiv_2408_16781.Examples

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup

/-!
# The Infinite Non-Abelian Family $C_{p^2} \rtimes C_{p^2}$ and Minimality Bounds
(`arXiv:2408.16781`, Section 1)

Formalization of the non-abelian split metacyclic family $C_{p^2} \rtimes C_{p^2}$ and sharp
non-abelian order lower bounds following the main theorem of Marius Tărnăuceanu, "A result on the
Chermak-Delgado measure of a finite group" (`arXiv:2408.16781`, Section 1):

1. **Infinite family $C_{p^2} \rtimes C_{p^2}$**: for every prime $p$, the non-abelian split
   metacyclic group `Papers.arxiv_2408_16781.SplitCyclicSq p` (modeled on
   `SplitMetacyclicGroup (p ^ 2) (p ^ 2)` with scaling unit
   $1 + p \in (\mathbb{Z}/p^2\mathbb{Z})^\times$) has order $p^4$, is non-abelian, and every
   $H \in C(G)^*$ has Chermak–Delgado measure $p^5$; moreover every non-abelian semidirect product
   of `Multiplicative (ZMod (p ^ 2))` by itself is isomorphic to `SplitCyclicSq p` and hence
   satisfies the hypothesis of Theorem 1.1; specialized to $C_4 \rtimes C_4$ ($p = 2$, order $16$,
   measure $32$) and $C_9 \rtimes C_9$ ($p = 3$, order $81$, measure $243$).
2. **Minimality bounds**: any non-abelian finite group with constant Chermak–Delgado measure on
   $C(G)^*$ has order at least $8$ (attained by $Q_8$), and when its underlying prime $p$ is odd it
   has order at least $p^4 \ge 81$ (attained by $C_{p^2} \rtimes C_{p^2}$ and $C_9 \rtimes C_9$).

## Main declarations

- `Papers.arxiv_2408_16781.splitCyclicSqUnit_pow`, `Papers.arxiv_2408_16781.SplitCyclicSq`,
  `Papers.arxiv_2408_16781.splitCyclicSq_def`,
  `Papers.arxiv_2408_16781.natCard_splitCyclicSq`,
  `Papers.arxiv_2408_16781.finite_splitCyclicSq`,
  `Papers.arxiv_2408_16781.not_isMulCommutative_splitCyclicSq`,
  `Papers.arxiv_2408_16781.chermakDelgadoMeasure_splitCyclicSq`,
  `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_splitCyclicSq`,
  `Papers.arxiv_2408_16781.nonempty_mulEquiv_splitCyclicSq_of_not_isMulCommutative`,
  `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_of_semidirect_zmod_sq`,
  `Papers.arxiv_2408_16781.not_chermakDelgadoMeasure_const_semidirect_trivial`,
  `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_splitCyclicSq_two`,
  `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_splitCyclicSq_three`:
  the non-abelian family $C_{p^2} \rtimes C_{p^2}$ for prime $p$, counterexample showing the
  abelian direct product fails constant measure, and specializations $p = 2, 3$.
- `eight_le_natCard_of_not_isMulCommutative_of_chermakDelgadoMeasure_const` and
  `prime_pow_four_le_natCard_of_odd_of_not_isMulCommutative_of_chermakDelgadoMeasure_const`
  (in `Papers.arxiv_2408_16781`):
  sharp order lower bounds justifying the smallest non-abelian examples.

## Source correspondence

- `main.tex` (Section 1, line 77):
  - Infinite family $C_{p^2} \rtimes C_{p^2}$ and $C_4 \rtimes C_4, C_9 \rtimes C_9$:
    `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_splitCyclicSq`,
    `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_of_semidirect_zmod_sq`,
    `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_splitCyclicSq_two`,
    `Papers.arxiv_2408_16781.chermakDelgadoMeasure_const_splitCyclicSq_three`.
  - Smallest non-abelian order bounds (in `Papers.arxiv_2408_16781`):
    `eight_le_natCard_of_not_isMulCommutative_of_chermakDelgadoMeasure_const`,
    `prime_pow_four_le_natCard_of_odd_of_not_isMulCommutative_of_chermakDelgadoMeasure_const`.

## Formalization Notes

- In `main.tex`, line 77, "$C_{p^2} \rtimes C_{p^2}$" appears in the list of non-abelian examples
  and refers to the non-abelian semidirect product (`SplitCyclicSq p`), excluding the trivial
  (abelian) semidirect product $C_{p^2} \times C_{p^2}$ (which fails Theorem 1.1's hypothesis;
  see `not_chermakDelgadoMeasure_const_semidirect_trivial`). Accordingly,
  `nonempty_mulEquiv_splitCyclicSq_of_not_isMulCommutative` and
  `chermakDelgadoMeasure_const_of_semidirect_zmod_sq` make `¬ IsMulCommutative` explicit.
-/

public section

namespace Papers.arxiv_2408_16781

/-! ### 1. The Infinite Non-Abelian Family $C_{p^2} \rtimes C_{p^2}$ -/

section SplitCyclicSqFamily

private lemma subgroup_eq_zpowers_of_isCyclic {G : Type*} [Group G] {H : Subgroup G}
    (hcyc : IsCyclic H) : ∃ g : G, g ∈ H ∧ H = Subgroup.zpowers g := by
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := H)
  refine ⟨x.1, x.2, le_antisymm (fun y hy ↦ ?_) (Subgroup.zpowers_le.mpr x.2)⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hx ⟨y, hy⟩)
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩

/-- The scaling unit $1 + p \in (\mathbb{Z}/p^2\mathbb{Z})^\times$ has order dividing $p^2$. -/
theorem splitCyclicSqUnit_pow (p : ℕ) :
    (ModularMaximalCyclicGroup.scaleUnit p 0) ^ (p ^ 2) = 1 := by
  have hpow : ∀ u : (ZMod (p ^ 2))ˣ, u ^ (p ^ 2) = (u ^ p) ^ p :=
    fun u ↦ (congrArg (u ^ ·) (sq p)).trans (pow_mul u p p)
  rw [hpow, ModularMaximalCyclicGroup.scaleUnit_pow, one_pow]

/-- The non-abelian split metacyclic group $C_{p^2} \rtimes C_{p^2}$ realized as
`SplitMetacyclicGroup (p ^ 2) (p ^ 2)` with conjugation scaling $1 + p \pmod{p^2}$. -/
@[nolint defsWithUnderscore]
abbrev SplitCyclicSq (p : ℕ) : Type :=
  SplitMetacyclicGroup (p ^ 2) (p ^ 2) (ModularMaximalCyclicGroup.scaleUnit p 0)
    (splitCyclicSqUnit_pow p)

/-- Definitional expansion of `SplitCyclicSq`. -/
theorem splitCyclicSq_def (p : ℕ) :
    SplitCyclicSq p =
      SplitMetacyclicGroup (p ^ 2) (p ^ 2) (ModularMaximalCyclicGroup.scaleUnit p 0)
        (splitCyclicSqUnit_pow p) := rfl

/-- Cardinality of `SplitCyclicSq p` is $p^4$. -/
theorem natCard_splitCyclicSq (p : ℕ) : Nat.card (SplitCyclicSq p) = p ^ 4 := by
  rw [SplitMetacyclicGroup.nat_card]; ring

/-- For every prime $p$, `SplitCyclicSq p` is finite. -/
theorem finite_splitCyclicSq {p : ℕ} (hp : p.Prime) : Finite (SplitCyclicSq p) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_splitCyclicSq]; exact pow_ne_zero 4 hp.ne_zero)

/-- For every prime $p$, `SplitCyclicSq p` is non-abelian. -/
theorem not_isMulCommutative_splitCyclicSq {p : ℕ} (hp : p.Prime) :
    ¬ IsMulCommutative (SplitCyclicSq p) := by
  rw [SplitMetacyclicGroup.isMulCommutative_iff]
  intro hu
  have hval := congrArg Units.val hu
  simp only [ModularMaximalCyclicGroup.val_scaleUnit, Units.val_one, zero_add, pow_one,
    add_eq_left] at hval
  have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp (by simpa using hval)
  have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
  nlinarith [hp.two_le]

private lemma scaleUnit_zero_zpow (p : ℕ) (z : ℤ) :
    (((ModularMaximalCyclicGroup.scaleUnit p 0 ^ z : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2))) =
      1 + (z : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  have hpsq : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, ModularMaximalCyclicGroup.val_scaleUnit_pow]
    simp only [zero_add, pow_one, Int.cast_natCast]
  | negSucc n =>
    rw [zpow_negSucc]
    have hmul : (((ModularMaximalCyclicGroup.scaleUnit p 0 ^ (n + 1) : (ZMod (p ^ 2))ˣ) :
        ZMod (p ^ 2))) * (1 + (Int.negSucc n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 1 := by
      rw [ModularMaximalCyclicGroup.val_scaleUnit_pow]
      simp only [zero_add, pow_one, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      calc (1 + ((n : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2))) *
            (1 + -((n : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)))
          = 1 - ((n : ZMod (p ^ 2)) + 1) ^ 2 * ((p : ZMod (p ^ 2)) ^ 2) := by ring
        _ = 1 := by rw [hpsq, mul_zero, sub_zero]
    have hinv_val := Units.inv_mul (ModularMaximalCyclicGroup.scaleUnit p 0 ^ (n + 1))
    calc (((ModularMaximalCyclicGroup.scaleUnit p 0 ^ (n + 1))⁻¹ : (ZMod (p ^ 2))ˣ) :
          ZMod (p ^ 2))
        = (((ModularMaximalCyclicGroup.scaleUnit p 0 ^ (n + 1))⁻¹ : (ZMod (p ^ 2))ˣ) :
            ZMod (p ^ 2)) * 1 := (mul_one _).symm
      _ = (((ModularMaximalCyclicGroup.scaleUnit p 0 ^ (n + 1))⁻¹ : (ZMod (p ^ 2))ˣ) :
            ZMod (p ^ 2)) *
            ((((ModularMaximalCyclicGroup.scaleUnit p 0 ^ (n + 1) : (ZMod (p ^ 2))ˣ) :
              ZMod (p ^ 2))) * (1 + (Int.negSucc n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))) := by
          rw [hmul]
      _ = 1 * (1 + (Int.negSucc n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
          rw [← mul_assoc, hinv_val]
      _ = 1 + (Int.negSucc n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := one_mul _

private lemma splitCyclicSq_mul_left (p : ℕ) (x y : SplitCyclicSq p) :
    Multiplicative.toAdd (x * y).left =
      Multiplicative.toAdd x.left + Multiplicative.toAdd y.left +
        (p : ZMod (p ^ 2)) * Multiplicative.toAdd x.right * Multiplicative.toAdd y.left := by
  rw [SemidirectProduct.mul_left, toAdd_mul, SplitMetacyclicGroup.action_apply_toAdd,
    scaleUnit_zero_zpow, ZMod.intCast_zmod_cast]
  ring

private lemma splitCyclicSq_pow_coords (p : ℕ) (x : SplitCyclicSq p) (m : ℕ) :
    Multiplicative.toAdd (x ^ m).left =
        (m : ZMod (p ^ 2)) * Multiplicative.toAdd x.left +
          (m.choose 2 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
            Multiplicative.toAdd x.right * Multiplicative.toAdd x.left ∧
      Multiplicative.toAdd (x ^ m).right = (m : ZMod (p ^ 2)) * Multiplicative.toAdd x.right := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hright : (x ^ (m + 1)).right = (x ^ m).right * x.right :=
      SemidirectProduct.mul_right _ _
    refine ⟨?_, ?_⟩
    · rw [pow_succ x m, splitCyclicSq_mul_left, ih.1, ih.2, Nat.choose_succ_succ' m 1,
        Nat.choose_one_right, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      ring
    · rw [hright, toAdd_mul, ih.2, Nat.cast_add, Nat.cast_one]
      ring

private def splitModP {p : ℕ} : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

private lemma splitModP_eq_zero_iff {p : ℕ} (hp : p.Prime) (z : ZMod (p ^ 2)) :
    splitModP z = 0 ↔ (p : ZMod (p ^ 2)) * z = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z]
  change splitModP ((z.val : ℕ) : ZMod (p ^ 2)) = 0 ↔
    (p : ZMod (p ^ 2)) * (z.val : ZMod (p ^ 2)) = 0
  have hdvd : ∀ m : ℕ, p ∣ m ↔ p ^ 2 ∣ p * m := fun m ↦ by
    rw [sq, Nat.mul_dvd_mul_iff_left hp.pos]
  rw [map_natCast, ZMod.natCast_eq_zero_iff, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hdvd]

private lemma splitCyclicSq_pow_prime_eq_one_iff {p : ℕ} (hp : p.Prime) (x : SplitCyclicSq p) :
    x ^ p = 1 ↔
      splitModP (Multiplicative.toAdd x.left) = 0 ∧
        splitModP (Multiplicative.toAdd x.right) = 0 := by
  obtain ⟨hl, hr⟩ := splitCyclicSq_pow_coords p x p
  have h1_eq : x ^ p = 1 ↔
      Multiplicative.toAdd (x ^ p).left = 0 ∧ Multiplicative.toAdd (x ^ p).right = 0 := by
    refine ⟨fun h ↦ by rw [h]; simp, fun h ↦ SemidirectProduct.ext
      (Multiplicative.toAdd.injective (by simpa using h.1))
      (Multiplicative.toAdd.injective (by simpa using h.2))⟩
  rw [h1_eq, hl, hr]
  constructor
  · rintro ⟨hleft, hright⟩
    have hr0 : splitModP (Multiplicative.toAdd x.right) = 0 :=
      (splitModP_eq_zero_iff hp _).mpr hright
    have hl0 : (p : ZMod (p ^ 2)) * Multiplicative.toAdd x.left = 0 := by
      have hterm : (p.choose 2 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
          Multiplicative.toAdd x.right * Multiplicative.toAdd x.left = 0 := by
        calc (p.choose 2 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
              Multiplicative.toAdd x.right * Multiplicative.toAdd x.left
            = (p.choose 2 : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) *
                Multiplicative.toAdd x.right) * Multiplicative.toAdd x.left := by ring
          _ = 0 := by rw [hright, mul_zero, zero_mul]
      rw [hterm, add_zero] at hleft
      exact hleft
    exact ⟨(splitModP_eq_zero_iff hp _).mpr hl0, hr0⟩
  · rintro ⟨hl0, hr0⟩
    rw [splitModP_eq_zero_iff hp] at hl0 hr0
    refine ⟨?_, hr0⟩
    calc (p : ZMod (p ^ 2)) * Multiplicative.toAdd x.left +
          (p.choose 2 : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
            Multiplicative.toAdd x.right * Multiplicative.toAdd x.left
        = (p : ZMod (p ^ 2)) * Multiplicative.toAdd x.left +
            (p.choose 2 : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) *
              Multiplicative.toAdd x.right) * Multiplicative.toAdd x.left := by ring
      _ = 0 := by rw [hl0, hr0, mul_zero, zero_mul, add_zero]

private lemma splitCyclicSq_pow_sq_eq_one {p : ℕ} (hp : p.Prime) (x : SplitCyclicSq p) :
    x ^ (p ^ 2) = 1 := by
  have hpow : x ^ (p ^ 2) = (x ^ p) ^ p :=
    (congrArg (x ^ ·) (sq p)).trans (pow_mul x p p)
  rw [hpow, splitCyclicSq_pow_prime_eq_one_iff hp]
  obtain ⟨hl, hr⟩ := splitCyclicSq_pow_coords p x p
  have hp0 : splitModP (p : ZMod (p ^ 2)) = 0 := by
    rw [map_natCast, ZMod.natCast_self]
  rw [hl, hr]
  refine ⟨?_, ?_⟩
  · simp only [map_add, map_mul, map_natCast, hp0, zero_mul, mul_zero, add_zero]
  · simp only [map_mul, hp0, zero_mul]

private lemma splitCyclicSq_commute_iff {p : ℕ} (hp : p.Prime) (x y : SplitCyclicSq p) :
    Commute x y ↔
      splitModP (Multiplicative.toAdd x.right) * splitModP (Multiplicative.toAdd y.left) =
        splitModP (Multiplicative.toAdd y.right) * splitModP (Multiplicative.toAdd x.left) := by
  have hr_eq : (x * y).right = (y * x).right := by
    apply Multiplicative.toAdd.injective
    simp only [SemidirectProduct.mul_right, toAdd_mul, add_comm]
  have hcomm_eq : Commute x y ↔
      Multiplicative.toAdd (x * y).left = Multiplicative.toAdd (y * x).left :=
    ⟨fun h ↦ congrArg (fun z : SplitCyclicSq p ↦ Multiplicative.toAdd z.left) h.eq,
      fun h ↦ SemidirectProduct.ext (Multiplicative.toAdd.injective h) hr_eq⟩
  rw [hcomm_eq, splitCyclicSq_mul_left, splitCyclicSq_mul_left]
  have hdiff :
      Multiplicative.toAdd x.left + Multiplicative.toAdd y.left +
          (p : ZMod (p ^ 2)) * Multiplicative.toAdd x.right * Multiplicative.toAdd y.left =
        Multiplicative.toAdd y.left + Multiplicative.toAdd x.left +
          (p : ZMod (p ^ 2)) * Multiplicative.toAdd y.right * Multiplicative.toAdd x.left ↔
        (p : ZMod (p ^ 2)) *
          (Multiplicative.toAdd x.right * Multiplicative.toAdd y.left -
            Multiplicative.toAdd y.right * Multiplicative.toAdd x.left) = 0 := by
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  rw [hdiff, ← splitModP_eq_zero_iff hp, map_sub, map_mul, map_mul, sub_eq_zero]

private lemma splitCyclicSq_mem_center_iff {p : ℕ} (hp : p.Prime) (x : SplitCyclicSq p) :
    x ∈ Subgroup.center (SplitCyclicSq p) ↔
      splitModP (Multiplicative.toAdd x.left) = 0 ∧
        splitModP (Multiplicative.toAdd x.right) = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hx
    have h1 := (splitCyclicSq_commute_iff hp (SplitMetacyclicGroup.a _ _ _ _) x).mp (hx _)
    have h2 := (splitCyclicSq_commute_iff hp (SplitMetacyclicGroup.s _ _ _ _) x).mp (hx _)
    simp only [SplitMetacyclicGroup.left_a, SplitMetacyclicGroup.right_a,
      SplitMetacyclicGroup.left_s, SplitMetacyclicGroup.right_s, toAdd_one, toAdd_ofAdd,
      map_zero, map_one, zero_mul, mul_zero, one_mul, mul_one] at h1 h2
    exact ⟨h2, h1.symm⟩
  · rintro ⟨hl, hr⟩ y
    exact ((splitCyclicSq_commute_iff hp y x).mpr (by rw [hl, hr, zero_mul, mul_zero])).eq

private def splitCyclicSqCommHom {p : ℕ} (x : SplitCyclicSq p) :
    SplitCyclicSq p →* Multiplicative (ZMod p) where
  toFun y := Multiplicative.ofAdd
    (splitModP (Multiplicative.toAdd y.right) * splitModP (Multiplicative.toAdd x.left) -
      splitModP (Multiplicative.toAdd x.right) * splitModP (Multiplicative.toAdd y.left))
  map_one' := by simp
  map_mul' y₁ y₂ := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, SemidirectProduct.mul_right, toAdd_mul,
      splitCyclicSq_mul_left]
    have hp0 : splitModP (p : ZMod (p ^ 2)) = 0 := by
      rw [map_natCast, ZMod.natCast_self]
    simp only [map_add, map_mul, hp0, zero_mul, add_zero]
    ring

private lemma splitCyclicSqCommHom_surjective {p : ℕ} (hp : p.Prime) {x : SplitCyclicSq p}
    (hx : x ∉ Subgroup.center (SplitCyclicSq p)) :
    Function.Surjective (splitCyclicSqCommHom x) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [splitCyclicSq_mem_center_iff hp] at hx
  have hne : splitModP (Multiplicative.toAdd x.left) ≠ 0 ∨
      splitModP (Multiplicative.toAdd x.right) ≠ 0 := by
    by_contra h
    push Not at h
    exact hx h
  intro t
  rcases hne with hl_ne | hr_ne
  · let r : ZMod p := Multiplicative.toAdd t * (splitModP (Multiplicative.toAdd x.left))⁻¹
    refine ⟨⟨1, Multiplicative.ofAdd (r.val : ZMod (p ^ 2))⟩,
      Multiplicative.toAdd.injective ?_⟩
    simp only [splitCyclicSqCommHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one,
      map_zero, mul_zero, sub_zero, map_natCast, ZMod.natCast_zmod_val, r]
    rw [mul_assoc, inv_mul_cancel₀ hl_ne, mul_one]
  · let r : ZMod p := -(Multiplicative.toAdd t * (splitModP (Multiplicative.toAdd x.right))⁻¹)
    refine ⟨⟨Multiplicative.ofAdd (r.val : ZMod (p ^ 2)), 1⟩,
      Multiplicative.toAdd.injective ?_⟩
    simp only [splitCyclicSqCommHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one,
      map_zero, zero_mul, zero_sub, map_natCast, ZMod.natCast_zmod_val, r]
    rw [mul_neg, neg_neg, mul_comm (Multiplicative.toAdd t), ← mul_assoc, mul_inv_cancel₀ hr_ne,
      one_mul]

/-- For every prime $p$, every nontrivial cyclic subgroup of `SplitCyclicSq p`
($C_{p^2} \rtimes C_{p^2}$) has Chermak–Delgado measure $p^5$. -/
theorem chermakDelgadoMeasure_splitCyclicSq {p : ℕ} (hp : p.Prime)
    {H : Subgroup (SplitCyclicSq p)} (hH : H ∈ nontrivialCyclicSubgroups (SplitCyclicSq p)) :
    H.chermakDelgadoMeasure = p ^ 5 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (SplitCyclicSq p) := finite_splitCyclicSq hp
  rw [mem_nontrivialCyclicSubgroups_iff] at hH
  obtain ⟨x, _, rfl⟩ := subgroup_eq_zpowers_of_isCyclic hH.2
  have hx1 : x ≠ 1 := fun h1 ↦ hH.1 (by rw [h1, Subgroup.zpowers_one_eq_bot])
  by_cases hxz : x ∈ Subgroup.center (SplitCyclicSq p)
  · have hxp : x ^ p = 1 :=
      (splitCyclicSq_pow_prime_eq_one_iff hp x).mpr ((splitCyclicSq_mem_center_iff hp x).mp hxz)
    have hord : orderOf x = p := orderOf_eq_prime hxp hx1
    have hcent : Subgroup.centralizer (Subgroup.zpowers x : Set (SplitCyclicSq p)) = ⊤ :=
      Subgroup.centralizer_eq_top_iff_subset.mpr (Subgroup.zpowers_le.mpr hxz)
    rw [Subgroup.chermakDelgadoMeasure_def, hcent, Subgroup.card_top, Nat.card_zpowers, hord,
      natCard_splitCyclicSq]
    ring
  · have hx_notp : ¬ x ^ p ^ 1 = 1 := by
      rw [pow_one, splitCyclicSq_pow_prime_eq_one_iff hp, ← splitCyclicSq_mem_center_iff hp]
      exact hxz
    have hxp2 : x ^ p ^ 2 = 1 := splitCyclicSq_pow_sq_eq_one hp x
    have hord : orderOf x = p ^ 2 := orderOf_eq_prime_pow hx_notp hxp2
    have hker : (splitCyclicSqCommHom x).ker =
        Subgroup.centralizer (Subgroup.zpowers x : Set (SplitCyclicSq p)) := by
      ext y
      rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
      constructor
      · intro hy z hz
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        refine Commute.zpow_left ((splitCyclicSq_commute_iff hp y x).mpr ?_).symm k
        have h0 := congrArg Multiplicative.toAdd hy
        simp only [splitCyclicSqCommHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one,
          sub_eq_zero] at h0
        exact h0
      · intro hy
        have hcomm : Commute y x := (hy x (Subgroup.mem_zpowers x)).symm
        apply Multiplicative.toAdd.injective
        simp only [splitCyclicSqCommHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one,
          sub_eq_zero]
        exact (splitCyclicSq_commute_iff hp y x).mp hcomm
    have hidx : (splitCyclicSqCommHom x).ker.index = p := by
      rw [Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
          (splitCyclicSqCommHom_surjective hp hxz)).toEquiv,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hmul : Nat.card (splitCyclicSqCommHom x).ker * p = p ^ 4 :=
      (congrArg (Nat.card (splitCyclicSqCommHom x).ker * ·) hidx.symm).trans
        ((Subgroup.card_mul_index _).trans (natCard_splitCyclicSq p))
    have hker_card : Nat.card (splitCyclicSqCommHom x).ker = p ^ 3 :=
      Nat.eq_of_mul_eq_mul_right hp.pos (by rw [hmul]; ring)
    rw [Subgroup.chermakDelgadoMeasure_def, Nat.card_zpowers, hord, ← hker, hker_card]
    ring

/-- For every prime $p$, `SplitCyclicSq p` ($C_{p^2} \rtimes C_{p^2}$) satisfies the
constant Chermak–Delgado measure hypothesis on $C(G)^*$. -/
theorem chermakDelgadoMeasure_const_splitCyclicSq {p : ℕ} (hp : p.Prime) :
    ∀ H₁ ∈ nontrivialCyclicSubgroups (SplitCyclicSq p),
      ∀ H₂ ∈ nontrivialCyclicSubgroups (SplitCyclicSq p),
        H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure := by
  intro H₁ hH₁ H₂ hH₂
  rw [chermakDelgadoMeasure_splitCyclicSq hp hH₁, chermakDelgadoMeasure_splitCyclicSq hp hH₂]

private lemma zmod_sq_unit_pow_eq_one_imp {p : ℕ} (hp : p.Prime) {u : ZMod (p ^ 2)}
    (hu : u ^ (p ^ 2) = 1) :
    splitModP u = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : (splitModP u) ^ (p ^ 2) = 1 := by rw [← map_pow, hu, map_one]
  have hmul : (splitModP u) ^ (p ^ 2) = ((splitModP u) ^ p) ^ p := by
    rw [← pow_mul, ← sq p]
  rw [hmul, ZMod.pow_card, ZMod.pow_card] at h1
  exact h1

private lemma zmod_sq_binom_pow (p : ℕ) (q : ZMod (p ^ 2)) (k : ℕ) :
    (1 + (p : ZMod (p ^ 2)) * q) ^ k = 1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * q := by
  have hpsq : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc : (1 + (p : ZMod (p ^ 2)) * q) ^ (k + 1) =
        (1 + (p : ZMod (p ^ 2)) * q) ^ k * (1 + (p : ZMod (p ^ 2)) * q) := pow_succ _ k
    rw [hsucc, ih, Nat.cast_add, Nat.cast_one]
    calc (1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * q) *
          (1 + (p : ZMod (p ^ 2)) * q)
        = 1 + ((k : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) * q +
            (k : ZMod (p ^ 2)) * q ^ 2 * ((p : ZMod (p ^ 2)) ^ 2) := by ring
      _ = 1 + ((k : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) * q := by
          rw [hpsq, mul_zero, add_zero]

private lemma mulAut_zmod_pow_apply {N : ℕ} (ψ : MulAut (Multiplicative (ZMod N)))
    (u₀ : ZMod N) (hψ : ∀ x : ZMod N, Multiplicative.toAdd (ψ (Multiplicative.ofAdd x)) = u₀ * x)
    (k : ℕ) (z : ZMod N) :
    Multiplicative.toAdd ((ψ ^ k) (Multiplicative.ofAdd z)) = u₀ ^ k * z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply]
    have heq := hψ (Multiplicative.toAdd ((ψ ^ k) (Multiplicative.ofAdd z)))
    rw [ofAdd_toAdd] at heq
    rw [heq, ih, pow_succ', mul_assoc]

private lemma mul_inv_mod_p_eq_one_add_mul {p : ℕ} (hp : p.Prime) (q : ℕ) (hq : ¬ p ∣ q) :
    let m : ℕ := ((q : ZMod p)⁻¹).val
    ¬ p ∣ m ∧
      ((m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (q : ZMod (p ^ 2))) = (p : ZMod (p ^ 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq_ne0 : (q : ZMod p) ≠ 0 := by rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  let m : ℕ := ((q : ZMod p)⁻¹).val
  have hm_mod : (m : ZMod p) * (q : ZMod p) = 1 := by
    change ((((q : ZMod p)⁻¹).val : ℕ) : ZMod p) * (q : ZMod p) = 1
    rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hq_ne0]
  have hm_not_dvd : ¬ p ∣ m := by
    intro hpm
    have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hpm
    rw [hm0, zero_mul] at hm_mod
    exact zero_ne_one hm_mod
  refine ⟨hm_not_dvd, ?_⟩
  have hsub : (((m : ℤ) * (q : ℤ) - 1 : ℤ) : ZMod p) = 0 := by
    push_cast; rw [hm_mod, sub_self]
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hsub
  have hmul_z : ((m : ℤ) * (q : ℤ) - 1) * (p : ℤ) = t * ((p ^ 2 : ℕ) : ℤ) := by
    rw [ht]; push_cast; ring
  have hcast := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hmul_z
  push_cast at hcast
  have hpsq0 : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hpsq0, mul_zero] at hcast
  linear_combination hcast

private lemma splitCyclicSq_isMulCommutative_of_eq_one {p : ℕ} (hp : p.Prime)
    (φ : Multiplicative (ZMod (p ^ 2)) →* MulAut (Multiplicative (ZMod (p ^ 2))))
    (h1 : φ (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) = 1) :
    IsMulCommutative (Multiplicative (ZMod (p ^ 2)) ⋊[φ] Multiplicative (ZMod (p ^ 2))) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  have hφ_triv : ∀ b : Multiplicative (ZMod (p ^ 2)), φ b = 1 := by
    intro b
    let n : ℕ := (Multiplicative.toAdd b).val
    have hbn : Multiplicative.toAdd b = (n : ZMod (p ^ 2)) :=
      (ZMod.natCast_zmod_val (Multiplicative.toAdd b)).symm
    have hb : b = (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ n := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, nsmul_eq_mul, toAdd_ofAdd, mul_one, ← hbn]
    rw [hb, map_pow, h1, one_pow]
  exact SemidirectProduct.ext
    (by simp [SemidirectProduct.mul_left, hφ_triv, mul_comm'])
    (by simp [SemidirectProduct.mul_right, mul_comm'])

/-- Every non-abelian semidirect product
`Multiplicative (ZMod (p ^ 2)) ⋊[φ] Multiplicative (ZMod (p ^ 2))` (for prime $p$) is
isomorphic to `SplitCyclicSq p`. -/
theorem nonempty_mulEquiv_splitCyclicSq_of_not_isMulCommutative {p : ℕ} (hp : p.Prime)
    (φ : Multiplicative (ZMod (p ^ 2)) →* MulAut (Multiplicative (ZMod (p ^ 2))))
    (hnonab : ¬ IsMulCommutative
      (Multiplicative (ZMod (p ^ 2)) ⋊[φ] Multiplicative (ZMod (p ^ 2)))) :
    Nonempty ((Multiplicative (ZMod (p ^ 2)) ⋊[φ] Multiplicative (ZMod (p ^ 2))) ≃*
      SplitCyclicSq p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let g₁ : Multiplicative (ZMod (p ^ 2)) := Multiplicative.ofAdd (1 : ZMod (p ^ 2))
  let ψ : MulAut (Multiplicative (ZMod (p ^ 2))) := φ g₁
  have hψ_ne : ψ ≠ 1 := fun h1 ↦ hnonab (splitCyclicSq_isMulCommutative_of_eq_one hp φ h1)
  let u₀ : ZMod (p ^ 2) := Multiplicative.toAdd (ψ g₁)
  have hψ_eval : ∀ x : ZMod (p ^ 2),
      Multiplicative.toAdd (ψ (Multiplicative.ofAdd x)) = u₀ * x := by
    intro x
    have hx : Multiplicative.ofAdd x = g₁ ^ x.val := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul, toAdd_ofAdd, mul_one, ZMod.natCast_zmod_val]
    rw [hx, map_pow, toAdd_pow, nsmul_eq_mul, mul_comm, ZMod.natCast_zmod_val]
  have hφ_pow : ψ ^ (p ^ 2) = 1 := by
    have hg1_pow : g₁ ^ (p ^ 2) = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, nsmul_eq_mul, toAdd_ofAdd, mul_one, ZMod.natCast_self, toAdd_one]
    rw [← map_pow, hg1_pow, map_one]
  have hu₀_pow : u₀ ^ (p ^ 2) = 1 := by
    have h1 := congrArg (fun α : MulAut (Multiplicative (ZMod (p ^ 2))) ↦
      Multiplicative.toAdd (α g₁)) hφ_pow
    rw [mulAut_zmod_pow_apply ψ u₀ hψ_eval (p ^ 2) 1, mul_one, MulAut.one_apply] at h1
    exact h1
  have hu₀_ne1 : u₀ ≠ 1 := by
    intro hu1
    apply hψ_ne
    ext z
    apply Multiplicative.toAdd.injective
    rw [← ofAdd_toAdd z, hψ_eval, hu1, one_mul, MulAut.one_apply, toAdd_ofAdd]
  have hsub_mod : splitModP (u₀ - 1) = 0 := by
    rw [map_sub, zmod_sq_unit_pow_eq_one_imp hp hu₀_pow, map_one, sub_self]
  have h_p_dvd_sub : p ∣ (u₀ - 1).val := by
    have h0 : (((u₀ - 1).val : ℕ) : ZMod p) = 0 := by
      rw [← map_natCast splitModP, ZMod.natCast_zmod_val, hsub_mod]
    exact (ZMod.natCast_eq_zero_iff _ p).mp h0
  obtain ⟨q, hq_eq⟩ := h_p_dvd_sub
  have hu₀_eq : u₀ = 1 + (p : ZMod (p ^ 2)) * (q : ZMod (p ^ 2)) := by
    have hval : ((u₀ - 1).val : ZMod (p ^ 2)) = u₀ - 1 := ZMod.natCast_zmod_val (u₀ - 1)
    have hmul : ((u₀ - 1).val : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (q : ZMod (p ^ 2)) := by
      rw [hq_eq, Nat.cast_mul]
    linear_combination hmul - hval
  have hq_not_dvd : ¬ p ∣ q := by
    rintro ⟨t, rfl⟩
    apply hu₀_ne1
    rw [hu₀_eq, Nat.cast_mul, ← mul_assoc, ← sq, ← Nat.cast_pow, ZMod.natCast_self, zero_mul,
      add_zero]
  let m : ℕ := ((q : ZMod p)⁻¹).val
  obtain ⟨hm_not_dvd, hmq_sq⟩ := mul_inv_mod_p_eq_one_add_mul hp q hq_not_dvd
  have hu₀_pow_m : u₀ ^ m = 1 + (p : ZMod (p ^ 2)) := by
    rw [hu₀_eq, zmod_sq_binom_pow p (q : ZMod (p ^ 2)) m, hmq_sq]
  have hm_cop : Nat.Coprime m (p ^ 2) :=
    (hp.coprime_iff_not_dvd.mpr hm_not_dvd).symm.pow_right 2
  let k_inv : ℕ := ((m : ZMod (p ^ 2))⁻¹).val
  have hmk_one : (m : ZMod (p ^ 2)) * (k_inv : ZMod (p ^ 2)) = 1 := by
    have hunit : IsUnit (m : ZMod (p ^ 2)) := (ZMod.isUnit_iff_coprime m (p ^ 2)).mpr hm_cop
    change (m : ZMod (p ^ 2)) * (((m : ZMod (p ^ 2))⁻¹).val : ZMod (p ^ 2)) = 1
    rw [ZMod.natCast_zmod_val]
    exact ZMod.mul_inv_of_unit _ hunit
  have hφ_pow_k : ∀ (k : ℕ) (z : ZMod (p ^ 2)),
      Multiplicative.toAdd (φ (Multiplicative.ofAdd (k : ZMod (p ^ 2))) (Multiplicative.ofAdd z)) =
        u₀ ^ k * z := by
    intro k z
    have hk : Multiplicative.ofAdd (k : ZMod (p ^ 2)) = g₁ ^ k := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, nsmul_eq_mul, toAdd_ofAdd, toAdd_ofAdd, mul_one]
    rw [hk, map_pow]
    exact mulAut_zmod_pow_apply ψ u₀ hψ_eval k z
  have hφ_eq_split : ∀ (r z : Multiplicative (ZMod (p ^ 2))),
      φ (Multiplicative.ofAdd ((m : ZMod (p ^ 2)) * Multiplicative.toAdd r)) z =
        SplitMetacyclicGroup.action (p ^ 2) (p ^ 2) (ModularMaximalCyclicGroup.scaleUnit p 0)
          (splitCyclicSqUnit_pow p) r z := by
    intro r z
    apply Multiplicative.toAdd.injective
    rw [SplitMetacyclicGroup.action_apply_toAdd, scaleUnit_zero_zpow, ZMod.intCast_zmod_cast]
    have hr_val : Multiplicative.toAdd r = ((Multiplicative.toAdd r).val : ZMod (p ^ 2)) :=
      (ZMod.natCast_zmod_val _).symm
    have hz_val : z = Multiplicative.ofAdd (Multiplicative.toAdd z) := (ofAdd_toAdd z).symm
    conv_lhs => rw [hr_val, hz_val, ← Nat.cast_mul, hφ_pow_k (m * (Multiplicative.toAdd r).val)]
    rw [pow_mul, hu₀_pow_m, ← mul_one (p : ZMod (p ^ 2)),
      zmod_sq_binom_pow p 1 (Multiplicative.toAdd r).val, ← hr_val]
    ring
  let mulZ : Multiplicative (ZMod (p ^ 2)) ≃* Multiplicative (ZMod (p ^ 2)) :=
    { toFun := fun r ↦ Multiplicative.ofAdd ((m : ZMod (p ^ 2)) * Multiplicative.toAdd r)
      invFun := fun r ↦ Multiplicative.ofAdd ((k_inv : ZMod (p ^ 2)) * Multiplicative.toAdd r)
      left_inv := fun r ↦ Multiplicative.toAdd.injective (by
        rw [toAdd_ofAdd, toAdd_ofAdd]
        calc (k_inv : ZMod (p ^ 2)) * ((m : ZMod (p ^ 2)) * Multiplicative.toAdd r)
            = ((m : ZMod (p ^ 2)) * (k_inv : ZMod (p ^ 2))) * Multiplicative.toAdd r := by ring
          _ = Multiplicative.toAdd r := by rw [hmk_one, one_mul])
      right_inv := fun r ↦ Multiplicative.toAdd.injective (by
        rw [toAdd_ofAdd, toAdd_ofAdd]
        calc (m : ZMod (p ^ 2)) * ((k_inv : ZMod (p ^ 2)) * Multiplicative.toAdd r)
            = ((m : ZMod (p ^ 2)) * (k_inv : ZMod (p ^ 2))) * Multiplicative.toAdd r := by ring
          _ = Multiplicative.toAdd r := by rw [hmk_one, one_mul])
      map_mul' := fun r₁ r₂ ↦ Multiplicative.toAdd.injective (by
        simp only [toAdd_ofAdd, toAdd_mul, mul_add]) }
  refine ⟨MulEquiv.symm
    { toFun := fun x ↦ ⟨x.left, mulZ x.right⟩
      invFun := fun y ↦ ⟨y.left, mulZ.symm y.right⟩
      left_inv := fun x ↦ SemidirectProduct.ext rfl (mulZ.left_inv x.right)
      right_inv := fun y ↦ SemidirectProduct.ext rfl (mulZ.right_inv y.right)
      map_mul' := fun x₁ x₂ ↦ SemidirectProduct.ext ?_ (mulZ.map_mul x₁.right x₂.right) }⟩
  simp only [SemidirectProduct.mul_left]
  congr 1
  exact (hφ_eq_split x₁.right x₂.left).symm

/-- Every non-abelian semidirect product
`Multiplicative (ZMod (p ^ 2)) ⋊[φ] Multiplicative (ZMod (p ^ 2))` (for prime $p$) satisfies
the constant Chermak–Delgado measure hypothesis on $C(G)^*$. -/
theorem chermakDelgadoMeasure_const_of_semidirect_zmod_sq {p : ℕ} (hp : p.Prime)
    (φ : Multiplicative (ZMod (p ^ 2)) →* MulAut (Multiplicative (ZMod (p ^ 2))))
    (hnonab : ¬ IsMulCommutative
      (Multiplicative (ZMod (p ^ 2)) ⋊[φ] Multiplicative (ZMod (p ^ 2)))) :
    ∀ H₁ ∈ nontrivialCyclicSubgroups
        (Multiplicative (ZMod (p ^ 2)) ⋊[φ] Multiplicative (ZMod (p ^ 2))),
      ∀ H₂ ∈ nontrivialCyclicSubgroups
          (Multiplicative (ZMod (p ^ 2)) ⋊[φ] Multiplicative (ZMod (p ^ 2))),
        H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure := by
  obtain ⟨e⟩ := nonempty_mulEquiv_splitCyclicSq_of_not_isMulCommutative hp φ hnonab
  exact chermakDelgadoMeasure_const_of_mulEquiv e.symm
    (chermakDelgadoMeasure_const_splitCyclicSq hp)

/-- Counterexample showing that `¬ IsMulCommutative` is essential when quantifying over arbitrary
semidirect product actions `φ : Multiplicative (ZMod (p ^ 2)) →* MulAut ...` (`main.tex`,
line 77): for the trivial homomorphism `φ = 1`, the resulting abelian direct product
$C_{p^2} \times C_{p^2}$ does not have constant Chermak–Delgado measure on $C(G)^*$. -/
theorem not_chermakDelgadoMeasure_const_semidirect_trivial {p : ℕ} (hp : p.Prime) :
    IsMulCommutative (Multiplicative (ZMod (p ^ 2)) ⋊[(1 : Multiplicative (ZMod (p ^ 2)) →*
        MulAut (Multiplicative (ZMod (p ^ 2))))] Multiplicative (ZMod (p ^ 2))) ∧
      ¬ (∀ H₁ ∈ nontrivialCyclicSubgroups
          (Multiplicative (ZMod (p ^ 2)) ⋊[(1 : Multiplicative (ZMod (p ^ 2)) →*
            MulAut (Multiplicative (ZMod (p ^ 2))))] Multiplicative (ZMod (p ^ 2))),
        ∀ H₂ ∈ nontrivialCyclicSubgroups
          (Multiplicative (ZMod (p ^ 2)) ⋊[(1 : Multiplicative (ZMod (p ^ 2)) →*
            MulAut (Multiplicative (ZMod (p ^ 2))))] Multiplicative (ZMod (p ^ 2))),
          H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let G := Multiplicative (ZMod (p ^ 2)) ⋊[(1 : Multiplicative (ZMod (p ^ 2)) →*
    MulAut (Multiplicative (ZMod (p ^ 2))))] Multiplicative (ZMod (p ^ 2))
  have hcomm : IsMulCommutative G := splitCyclicSq_isMulCommutative_of_eq_one hp 1 rfl
  refine ⟨hcomm, fun hconst ↦ ?_⟩
  have hfin : Finite G :=
    Finite.of_equiv (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod (p ^ 2)))
      { toFun := fun ⟨l, r⟩ ↦ ⟨l, r⟩
        invFun := fun ⟨l, r⟩ ↦ ⟨l, r⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  obtain ⟨q, hq, hEA⟩ :=
    exists_prime_isElementaryAbelianPGroup_of_chermakDelgadoMeasure_const hconst
  let x : G := SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (p ^ 2)))
  have hxp_ne : x ^ p ≠ 1 := by
    intro h1
    have hleft : (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ p = 1 := by
      have hl := congrArg SemidirectProduct.left h1
      rw [show x ^ p = SemidirectProduct.inl ((Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ p) from
        (map_pow SemidirectProduct.inl _ p).symm] at hl
      exact hl
    have hadd := congrArg Multiplicative.toAdd hleft
    rw [toAdd_pow, nsmul_eq_mul, toAdd_ofAdd, mul_one, toAdd_one] at hadd
    have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hadd
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
    nlinarith [hp.two_le]
  have hxsq : x ^ (p ^ 2) = 1 := by
    change (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) : G) ^ (p ^ 2) = 1
    rw [← map_pow]
    have hpow1 : (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ (p ^ 2) = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, nsmul_eq_mul, toAdd_ofAdd, mul_one, ZMod.natCast_self, toAdd_one]
    rw [hpow1, map_one]
  have hord : orderOf x = p ^ 2 := by
    have : Fact p.Prime := ⟨hp⟩
    exact orderOf_eq_prime_pow (by simpa [pow_one] using hxp_ne) hxsq
  have hdvd_q : p ^ 2 ∣ q := hord ▸ orderOf_dvd_of_pow_eq_one (hEA.2 x)
  have hp_dvd_q : p ∣ q := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hdvd_q
  rcases hq.eq_one_or_self_of_dvd p hp_dvd_q with h1 | rfl
  · exact hp.ne_one h1
  · have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd_q
    nlinarith [hp.two_le]

/-- Concrete specialization at $p = 2$: $C_4 \rtimes C_4$ (`SplitCyclicSq 2`) is non-abelian
of order $16$ and has constant Chermak–Delgado measure $32$ on $C(G)^*$. -/
theorem chermakDelgadoMeasure_const_splitCyclicSq_two :
    ¬ IsMulCommutative (SplitCyclicSq 2) ∧
      Nat.card (SplitCyclicSq 2) = 16 ∧
      (∀ H ∈ nontrivialCyclicSubgroups (SplitCyclicSq 2), H.chermakDelgadoMeasure = 32) ∧
      ∀ H₁ ∈ nontrivialCyclicSubgroups (SplitCyclicSq 2),
        ∀ H₂ ∈ nontrivialCyclicSubgroups (SplitCyclicSq 2),
          H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure :=
  ⟨not_isMulCommutative_splitCyclicSq Nat.prime_two,
    by rw [natCard_splitCyclicSq]; decide,
    fun H hH ↦ by rw [chermakDelgadoMeasure_splitCyclicSq Nat.prime_two hH]; decide,
    chermakDelgadoMeasure_const_splitCyclicSq Nat.prime_two⟩

/-- Concrete specialization at $p = 3$: $C_9 \rtimes C_9$ (`SplitCyclicSq 3`) is non-abelian
of order $81$ and has constant Chermak–Delgado measure $243$ on $C(G)^*$. -/
theorem chermakDelgadoMeasure_const_splitCyclicSq_three :
    ¬ IsMulCommutative (SplitCyclicSq 3) ∧
      Nat.card (SplitCyclicSq 3) = 81 ∧
      (∀ H ∈ nontrivialCyclicSubgroups (SplitCyclicSq 3), H.chermakDelgadoMeasure = 243) ∧
      ∀ H₁ ∈ nontrivialCyclicSubgroups (SplitCyclicSq 3),
        ∀ H₂ ∈ nontrivialCyclicSubgroups (SplitCyclicSq 3),
          H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure :=
  ⟨not_isMulCommutative_splitCyclicSq Nat.prime_three,
    by rw [natCard_splitCyclicSq]; decide,
    fun H hH ↦ by rw [chermakDelgadoMeasure_splitCyclicSq Nat.prime_three hH]; decide,
    chermakDelgadoMeasure_const_splitCyclicSq Nat.prime_three⟩

end SplitCyclicSqFamily

/-! ### 2. Minimality Bounds for Non-Abelian Examples -/

section Minimality

private lemma isMulCommutative_of_card_eq_prime_cube_of_center_ne_prime {G : Type*} [Group G]
    [Finite G] {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ 3)
    (hZ : Nat.card ↥(Subgroup.center G) ≠ p) : IsMulCommutative G := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p G := IsPGroup.of_card hG
  have hnt : Nontrivial G := by
    refine Finite.one_lt_card_iff_nontrivial.mp ?_
    rw [hG]
    exact one_lt_pow₀ hp.one_lt (by decide)
  have hZ_nt : Nontrivial ↥(Subgroup.center G) := hP.center_nontrivial
  have hZ_gt1 : 1 < Nat.card ↥(Subgroup.center G) := Finite.one_lt_card
  have hZ_dvd : Nat.card ↥(Subgroup.center G) ∣ p ^ 3 :=
    hG ▸ Subgroup.card_subgroup_dvd_card (Subgroup.center G)
  obtain ⟨k, _, hk_card⟩ := (Nat.dvd_prime_pow hp).mp hZ_dvd
  have hk_ne0 : k ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hk_card; omega
  have hk_ne1 : k ≠ 1 := fun h1 ↦ hZ (by rw [hk_card, h1, pow_one])
  rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
  · have hmul := Subgroup.card_mul_index (Subgroup.center G)
    rw [hk_card, hG, Subgroup.index_eq_card] at hmul
    have hQ : Nat.card (G ⧸ Subgroup.center G) = p :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [hmul]; ring)
    have : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hQ
    exact isMulCommutative_of_isCyclic_quotient_center_self G
  · refine Subgroup.center_eq_top_iff.mp (Subgroup.eq_top_of_card_eq _ ?_)
    rw [hk_card, hG]

/-- Every finite non-abelian group with constant Chermak–Delgado measure on $C(G)^*$ has order at
least $8$ (attained by $Q_8$). -/
theorem eight_le_natCard_of_not_isMulCommutative_of_chermakDelgadoMeasure_const
    {G : Type*} [Group G] [Finite G] (hnonab : ¬ IsMulCommutative G)
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) :
    8 ≤ Nat.card G := by
  obtain ⟨p, hTH, _, n, _, _, hn, _, _, _⟩ :=
    exists_isTHPGroup_and_exponents_le_of_chermakDelgadoMeasure_const hconst
  have hp : p.Prime := hTH.prime
  have : Fact p.Prime := ⟨hp⟩
  have hn3 : 3 ≤ n := by
    by_contra hlt
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · rw [pow_zero] at hn
      have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hn).1
      exact hnonab inferInstance
    · rw [pow_one] at hn
      have : IsCyclic G := isCyclic_of_prime_card hn
      exact hnonab inferInstance
    · exact hnonab (IsPGroup.isMulCommutative_of_card_eq_prime_sq hn)
  calc 8 = 2 ^ 3 := by decide
    _ ≤ p ^ 3 := Nat.pow_le_pow_left hp.two_le 3
    _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn3
    _ = Nat.card G := hn.symm

/-- If a finite non-abelian $p$-group for an odd prime $p$ has constant Chermak–Delgado measure on
$C(G)^*$, then $\lvert G \rvert \ge p^4$ (in particular $\lvert G \rvert \ge 81$, attained by
$C_9 \rtimes C_9$). -/
theorem prime_pow_four_le_natCard_of_odd_of_not_isMulCommutative_of_chermakDelgadoMeasure_const
    {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hP : IsPGroup p G) (hnonab : ¬ IsMulCommutative G)
    (hconst : ∀ H₁ ∈ nontrivialCyclicSubgroups G, ∀ H₂ ∈ nontrivialCyclicSubgroups G,
      H₁.chermakDelgadoMeasure = H₂.chermakDelgadoMeasure) :
    p ^ 4 ≤ Nat.card G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  have hohm : (⊤ : Subgroup G).ohm p 1 = Subgroup.center G :=
    (isTHPGroup_and_ohm_one_eq_center_of_chermakDelgadoMeasure_const hp hP hconst).2
  have hn4 : 4 ≤ n := by
    by_contra hlt
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
    · rw [pow_zero] at hn
      have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hn).1
      exact hnonab inferInstance
    · rw [pow_one] at hn
      have : IsCyclic G := isCyclic_of_prime_card hn
      exact hnonab inferInstance
    · exact hnonab (IsPGroup.isMulCommutative_of_card_eq_prime_sq hn)
    · have hZ : Nat.card ↥(Subgroup.center G) = p := by
        by_contra hne
        exact hnonab (isMulCommutative_of_card_eq_prime_cube_of_center_ne_prime hp hn hne)
      have hno : ∀ H : Subgroup G,
          ¬ Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
        rintro H ⟨e⟩
        have hH_le : H ≤ (⊤ : Subgroup G).ohm p 1 := by
          intro g hg
          refine Subgroup.mem_ohm_of_pow_eq_one (Subgroup.mem_top g) ?_
          rw [pow_one]
          have hpow_g : (⟨g, hg⟩ : H) ^ p = 1 := e.injective (by
            rw [map_pow, map_one]
            refine Prod.ext (Multiplicative.toAdd.injective ?_) (Multiplicative.toAdd.injective ?_)
            · change Multiplicative.toAdd ((e ⟨g, hg⟩).1 ^ p) = 0
              rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
            · change Multiplicative.toAdd ((e ⟨g, hg⟩).2 ^ p) = 0
              rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul])
          exact congrArg Subtype.val hpow_g
        rw [hohm] at hH_le
        have hdvd := Subgroup.card_dvd_of_le hH_le
        rw [hZ, Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
          Nat.card_zmod, ← sq] at hdvd
        have hle := Nat.le_of_dvd hp.pos hdvd
        nlinarith [hp.two_le]
      have : IsCyclic G := hP.isCyclic_of_odd_of_no_elemAbelian_sq hp2 hno
      exact hnonab inferInstance
  rw [hn]
  exact Nat.pow_le_pow_right hp.pos hn4

end Minimality

end Papers.arxiv_2408_16781
