module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Surbhi and Geetha Venkataraman,
"Infinite groups with isomorphic power graph and commuting graph", arXiv:2410.10401 (v1),
https://arxiv.org/abs/2410.10401v1. Original paper copyright (c) 2024 Surbhi and Geetha
Venkataraman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.PseudoCographsPolar.Cograph
public import Papers.arxiv_2410_10401.HierarchyEquality
public import Papers.arxiv_2410_10401.InfiniteQuaternion

import Mathlib.Analysis.Real.Cardinality

/-!
# Graph Hierarchy and Commuting-Graph Join Structure of $Q_\infty$ and $Q_{4n}$

This module formalizes Proposition 6 (Section 3, lines 348–375, together with the dicyclic
hierarchy comparison on line 203) of Surbhi and Geetha Venkataraman, *Infinite groups with
isomorphic power graph and commuting graph*, `arXiv:2410.10401v1`:

1. **Strict graph hierarchy on $Q_\infty$ and dicyclic comparison (Proposition 6(i))**:
   - `InfiniteQuaternion.InfiniteQuaternionGroup` contains subgroups isomorphic to
     `Multiplicative ℤ` and `Multiplicative ℤ × Multiplicative ℤ`, whence
     \[
       \mathrm{Pow}(Q_\infty) < \mathrm{EPow}(Q_\infty) < \mathrm{Com}(Q_\infty).
     \]
   - By contrast, for every positive `m : ℕ`, the finite dicyclic group `QuaternionGroup m`
     ($Q_{4m}$) satisfies
     `enhancedPowerGraph (QuaternionGroup m) = totalCommutingGraph (QuaternionGroup m)`, while
     `powerGraph (QuaternionGroup m) < enhancedPowerGraph (QuaternionGroup m)` whenever `m` has an
     odd prime divisor (in particular at `m = 3`, $Q_{12}$, and whenever `1 < m` with
     `¬ IsPrimePow m`).
2. **Commuting-graph join decomposition carried forth from $Q_{4n}$ to $Q_\infty$
   (Proposition 6(ii))**:
   - For any generalized dicyclic group `GeneralizedDicyclic A z` whose base group `A` has `z` as
     its unique element of order `2`, the commuting graph decomposes as the complete join
     \[
       \mathrm{Com}(\mathrm{Dic}(A, z)) \;\simeq_g\;
       \Bigl( K_{A \setminus \{1, z\}} \;\oplus_g\;
         \bigsqcup_{q \in A / \langle z \rangle} K_2 \Bigr) \;\nabla\; K_2
     \]
     (`GeneralizedDicyclic.totalCommutingGraphIsoJoin`).
   - Specializing to `QuaternionGroup n` ($n > 0$) yields the finite decomposition
     $(K_{2n-2} \oplus_g n K_2) \nabla K_2$ (`QuaternionGroup.totalCommutingGraphIsoJoin`).
   - Specializing to `InfiniteQuaternionGroup` ($Q_\infty$) yields both the canonical decomposition
     over `{a : ℂˣ // a ≠ 1 ∧ a ≠ -1}` and `ℂˣ ⧸ Subgroup.zpowers (-1 : ℂˣ)`, proofs that both
     index sets are uncountable, explicit bijections of both index sets with `ℂ`, and the
     `ℂ`-indexed cograph join isomorphism (`InfiniteQuaternion.totalCommutingGraphIsoJoinComplex`,
     `InfiniteQuaternion.nonempty_totalCommutingGraph_iso_join_complex`).

## Main declarations

* `InfiniteQuaternion.exists_subgroup_mulEquiv_multiplicative_int`,
  `InfiniteQuaternion.exists_subgroup_mulEquiv_multiplicative_int_prod`,
  `InfiniteQuaternion.powerGraph_lt_enhancedPowerGraph`,
  `InfiniteQuaternion.enhancedPowerGraph_lt_totalCommutingGraph`,
  `InfiniteQuaternion.powerGraph_ne_enhancedPowerGraph`,
  `InfiniteQuaternion.enhancedPowerGraph_ne_totalCommutingGraph`.
* `QuaternionGroup.enhancedPowerGraph_eq_totalCommutingGraph`,
  `QuaternionGroup.powerGraph_lt_enhancedPowerGraph_of_odd_prime_dvd`,
  `QuaternionGroup.powerGraph_lt_enhancedPowerGraph_of_not_isPrimePow`,
  `QuaternionGroup.powerGraph_lt_enhancedPowerGraph_three`.
* `GeneralizedDicyclic.totalCommutingGraphIsoJoin`,
  `GeneralizedDicyclic.nonempty_totalCommutingGraph_iso_join`.
* `QuaternionGroup.totalCommutingGraphIsoJoin`,
  `QuaternionGroup.nonempty_totalCommutingGraph_iso_join`.
* `InfiniteQuaternion.totalCommutingGraphIsoJoinCanonical`,
  `InfiniteQuaternion.not_countable_noncentral_units`,
  `InfiniteQuaternion.not_countable_quotient_neg_one`,
  `InfiniteQuaternion.noncentralUnitsEquivComplex`,
  `InfiniteQuaternion.quotientNegOneEquivComplex`,
  `InfiniteQuaternion.totalCommutingGraphIsoJoinComplex`,
  `InfiniteQuaternion.nonempty_totalCommutingGraph_iso_join_complex`.

## Source correspondence

* `arXiv:2410.10401v1`, Section 1 (line 203, dicyclic graph comparison):
  `QuaternionGroup.enhancedPowerGraph_eq_totalCommutingGraph`,
  `QuaternionGroup.powerGraph_lt_enhancedPowerGraph_of_odd_prime_dvd`,
  `QuaternionGroup.powerGraph_lt_enhancedPowerGraph_of_not_isPrimePow`,
  `QuaternionGroup.powerGraph_lt_enhancedPowerGraph_three`.
* `arXiv:2410.10401v1`, Section 3, Proposition 6(i) (unlabelled `\begin{prop}`, lines 348–360):
  `InfiniteQuaternion.exists_subgroup_mulEquiv_multiplicative_int`,
  `InfiniteQuaternion.exists_subgroup_mulEquiv_multiplicative_int_prod`,
  `InfiniteQuaternion.powerGraph_lt_enhancedPowerGraph`,
  `InfiniteQuaternion.enhancedPowerGraph_lt_totalCommutingGraph`.
* `arXiv:2410.10401v1`, Section 3, Proposition 6(ii) and Figure 1 discussion (lines 353–375):
  `GeneralizedDicyclic.totalCommutingGraphIsoJoin`, `QuaternionGroup.totalCommutingGraphIsoJoin`,
  `InfiniteQuaternion.totalCommutingGraphIsoJoinCanonical`,
  `InfiniteQuaternion.not_countable_noncentral_units`,
  `InfiniteQuaternion.not_countable_quotient_neg_one`,
  `InfiniteQuaternion.totalCommutingGraphIsoJoinComplex`,
  `InfiniteQuaternion.nonempty_totalCommutingGraph_iso_join_complex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10401

open scoped GeneralizedDicyclic Papers.arxiv_2410_10401

/-! ### 1. Proposition 6(i): Strict Hierarchy on $Q_\infty$ and Dicyclic Comparison -/

namespace InfiniteQuaternion

private lemma eq_zero_of_two_zpow_mul_three_zpow_eq_one {m n : ℤ}
    (h : (2 : ℂ) ^ m * (3 : ℂ) ^ n = 1) : m = 0 ∧ n = 0 := by
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  have h3_ne : (3 : ℂ) ≠ 0 := by norm_num
  have hnat_eq {a b c d : ℕ} (ha : a = 0 ∨ c = 0) (hb : b = 0 ∨ d = 0)
      (hc : (2 : ℂ) ^ a * (3 : ℂ) ^ b = (2 : ℂ) ^ c * (3 : ℂ) ^ d) :
      a = 0 ∧ c = 0 ∧ b = 0 ∧ d = 0 := by
    have hnat : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d := by exact_mod_cast hc
    have hac : a = 0 ∧ c = 0 := by
      rcases ha with rfl | rfl
      · refine ⟨rfl, ?_⟩
        by_contra hc0
        have hdvd2 : 2 ∣ 2 ^ c * 3 ^ d := dvd_mul_of_dvd_left (dvd_pow_self 2 hc0) _
        rw [← hnat, pow_zero, one_mul] at hdvd2
        have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd2
        omega
      · refine ⟨?_, rfl⟩
        by_contra ha0
        have hdvd2 : 2 ∣ 2 ^ a * 3 ^ b := dvd_mul_of_dvd_left (dvd_pow_self 2 ha0) _
        rw [hnat, pow_zero, one_mul] at hdvd2
        have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd2
        omega
    rw [hac.1, hac.2, pow_zero, one_mul, one_mul] at hnat
    have hbd : b = d := Nat.pow_right_injective (by decide : 2 ≤ 3) hnat
    rcases hb with rfl | rfl
    · exact ⟨hac.1, hac.2, rfl, hbd.symm⟩
    · exact ⟨hac.1, hac.2, hbd, rfl⟩
  cases m with
  | ofNat a =>
    cases n with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast] at h
      have h' : (2 : ℂ) ^ a * (3 : ℂ) ^ b = (2 : ℂ) ^ 0 * (3 : ℂ) ^ 0 := by simpa using h
      obtain ⟨rfl, -, rfl, -⟩ := hnat_eq (Or.inr rfl) (Or.inr rfl) h'
      exact ⟨rfl, rfl⟩
    | negSucc b =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc] at h
      have h' : (2 : ℂ) ^ a * (3 : ℂ) ^ 0 = (2 : ℂ) ^ 0 * (3 : ℂ) ^ (b + 1) := by
        have hmul := congrArg (· * (3 : ℂ) ^ (b + 1)) h
        simpa [mul_assoc, inv_mul_cancel₀ (pow_ne_zero (b + 1) h3_ne)] using hmul
      obtain ⟨-, -, -, hbd⟩ := hnat_eq (Or.inr rfl) (Or.inl rfl) h'
      omega
  | negSucc a =>
    cases n with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, zpow_negSucc] at h
      have h' : (2 : ℂ) ^ 0 * (3 : ℂ) ^ b = (2 : ℂ) ^ (a + 1) * (3 : ℂ) ^ 0 := by
        have hmul := congrArg ((2 : ℂ) ^ (a + 1) * ·) h
        simpa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (a + 1) h2_ne)] using hmul
      obtain ⟨-, hac, -, -⟩ := hnat_eq (Or.inl rfl) (Or.inr rfl) h'
      omega
    | negSucc b =>
      simp only [zpow_negSucc] at h
      have h' : (2 : ℂ) ^ 0 * (3 : ℂ) ^ 0 = (2 : ℂ) ^ (a + 1) * (3 : ℂ) ^ (b + 1) := by
        have hmul := congrArg (fun z ↦ (2 : ℂ) ^ (a + 1) * ((3 : ℂ) ^ (b + 1) * z)) h
        have hsimp : (2 : ℂ) ^ (a + 1) * ((3 : ℂ) ^ (b + 1) *
            (((2 : ℂ) ^ (a + 1))⁻¹ * ((3 : ℂ) ^ (b + 1))⁻¹)) = 1 := by
          calc (2 : ℂ) ^ (a + 1) * ((3 : ℂ) ^ (b + 1) *
                (((2 : ℂ) ^ (a + 1))⁻¹ * ((3 : ℂ) ^ (b + 1))⁻¹))
              = ((2 : ℂ) ^ (a + 1) * ((2 : ℂ) ^ (a + 1))⁻¹) *
                ((3 : ℂ) ^ (b + 1) * ((3 : ℂ) ^ (b + 1))⁻¹) := by ring
            _ = 1 := by
                rw [mul_inv_cancel₀ (pow_ne_zero _ h2_ne), mul_inv_cancel₀ (pow_ne_zero _ h3_ne),
                  mul_one]
        rw [hsimp, mul_one] at hmul
        simpa using hmul
      obtain ⟨-, hac, -, -⟩ := hnat_eq (Or.inl rfl) (Or.inl rfl) h'
      omega

/-- `InfiniteQuaternionGroup` ($Q_\infty$) contains a subgroup isomorphic to `Multiplicative ℤ`
(generated by $x_2 = \mathrm{diag}(2, 2^{-1})$). -/
theorem exists_subgroup_mulEquiv_multiplicative_int :
    ∃ H : Subgroup InfiniteQuaternionGroup, Nonempty (H ≃* Multiplicative ℤ) := by
  let u₂ : ℂˣ := Units.mk0 2 (by norm_num)
  let g₂ : InfiniteQuaternionGroup := ⟨diagElem u₂, diagElem_mem_infiniteQuaternionGroup u₂⟩
  let φ : Multiplicative ℤ →* InfiniteQuaternionGroup :=
    { toFun := fun m ↦ g₂ ^ m.toAdd
      map_one' := by simp
      map_mul' := fun m n ↦ zpow_add g₂ m.toAdd n.toAdd }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro m hm
    have hcoe : (diagElem (u₂ ^ m.toAdd) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
      have h1 : diagElem (u₂ ^ m.toAdd) = 1 := by
        rw [← diagElem_zpow]
        exact congrArg Subtype.val hm
      rw [h1]; rfl
    rw [diagElem_apply_zero_zero, Units.val_zpow_eq_zpow_val] at hcoe
    have h23 : (2 : ℂ) ^ m.toAdd * (3 : ℂ) ^ (0 : ℤ) = 1 := by simpa [u₂] using hcoe
    exact Multiplicative.toAdd.injective (eq_zero_of_two_zpow_mul_three_zpow_eq_one h23).1
  exact ⟨φ.range, ⟨(MulEquiv.ofBijective φ.rangeRestrict
    ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩).symm⟩⟩

/-- `InfiniteQuaternionGroup` ($Q_\infty$) contains a subgroup isomorphic to
`Multiplicative ℤ × Multiplicative ℤ` (generated by $x_2$ and $x_3$). -/
theorem exists_subgroup_mulEquiv_multiplicative_int_prod :
    ∃ H : Subgroup InfiniteQuaternionGroup,
      Nonempty (H ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  let u₂ : ℂˣ := Units.mk0 2 (by norm_num)
  let u₃ : ℂˣ := Units.mk0 3 (by norm_num)
  let g₂ : InfiniteQuaternionGroup := ⟨diagElem u₂, diagElem_mem_infiniteQuaternionGroup u₂⟩
  let g₃ : InfiniteQuaternionGroup := ⟨diagElem u₃, diagElem_mem_infiniteQuaternionGroup u₃⟩
  have hcomm : Commute g₂ g₃ := Subtype.ext (by
    change diagElem u₂ * diagElem u₃ = diagElem u₃ * diagElem u₂
    rw [diagElem_mul, diagElem_mul, mul_comm])
  let ψ : Multiplicative ℤ × Multiplicative ℤ →* InfiniteQuaternionGroup :=
    { toFun := fun p ↦ g₂ ^ p.1.toAdd * g₃ ^ p.2.toAdd
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, zpow_add]
        calc (g₂ ^ p.1.toAdd * g₂ ^ q.1.toAdd) * (g₃ ^ p.2.toAdd * g₃ ^ q.2.toAdd)
            = g₂ ^ p.1.toAdd * (g₂ ^ q.1.toAdd * g₃ ^ p.2.toAdd) * g₃ ^ q.2.toAdd := by
                simp only [mul_assoc]
          _ = g₂ ^ p.1.toAdd * (g₃ ^ p.2.toAdd * g₂ ^ q.1.toAdd) * g₃ ^ q.2.toAdd := by
                rw [(hcomm.zpow_zpow q.1.toAdd p.2.toAdd).eq]
          _ = (g₂ ^ p.1.toAdd * g₃ ^ p.2.toAdd) * (g₂ ^ q.1.toAdd * g₃ ^ q.2.toAdd) := by
                simp only [mul_assoc] }
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    rintro ⟨m, n⟩ hmn
    have hcoe : (diagElem (u₂ ^ m.toAdd * u₃ ^ n.toAdd) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := by
      have h1 : diagElem (u₂ ^ m.toAdd * u₃ ^ n.toAdd) = 1 := by
        rw [← diagElem_mul, ← diagElem_zpow, ← diagElem_zpow]
        exact congrArg Subtype.val hmn
      rw [h1]; rfl
    rw [diagElem_apply_zero_zero, Units.val_mul, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val] at hcoe
    obtain ⟨hm0, hn0⟩ := eq_zero_of_two_zpow_mul_three_zpow_eq_one (by simpa [u₂, u₃] using hcoe)
    exact Prod.ext (Multiplicative.toAdd.injective hm0) (Multiplicative.toAdd.injective hn0)
  exact ⟨ψ.range, ⟨(MulEquiv.ofBijective ψ.rangeRestrict
    ⟨fun _ _ h ↦ hψ_inj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩).symm⟩⟩

/-- The power graph and enhanced power graph of `InfiniteQuaternionGroup` ($Q_\infty$) are
distinct. -/
theorem powerGraph_ne_enhancedPowerGraph :
    Group.powerGraph InfiniteQuaternionGroup ≠ Group.enhancedPowerGraph InfiniteQuaternionGroup :=
  fun heq ↦ ((powerGraph_eq_enhancedPowerGraph_iff InfiniteQuaternionGroup).mp heq).1
    exists_subgroup_mulEquiv_multiplicative_int

/-- The power graph of `InfiniteQuaternionGroup` ($Q_\infty$) is strictly contained in its enhanced
power graph. -/
theorem powerGraph_lt_enhancedPowerGraph :
    Group.powerGraph InfiniteQuaternionGroup < Group.enhancedPowerGraph InfiniteQuaternionGroup :=
  lt_of_le_of_ne (Group.powerGraph_le_enhancedPowerGraph InfiniteQuaternionGroup)
    powerGraph_ne_enhancedPowerGraph

/-- The enhanced power graph and commuting graph of `InfiniteQuaternionGroup` ($Q_\infty$) are
distinct. -/
theorem enhancedPowerGraph_ne_totalCommutingGraph :
    Group.enhancedPowerGraph InfiniteQuaternionGroup ≠
      Group.totalCommutingGraph InfiniteQuaternionGroup :=
  fun heq ↦ ((enhancedPowerGraph_eq_totalCommutingGraph_iff InfiniteQuaternionGroup).mp heq).1
    exists_subgroup_mulEquiv_multiplicative_int_prod

/-- The enhanced power graph of `InfiniteQuaternionGroup` ($Q_\infty$) is strictly contained in its
commuting graph. -/
theorem enhancedPowerGraph_lt_totalCommutingGraph :
    Group.enhancedPowerGraph InfiniteQuaternionGroup <
      Group.totalCommutingGraph InfiniteQuaternionGroup :=
  lt_of_le_of_ne (Group.enhancedPowerGraph_le_totalCommutingGraph InfiniteQuaternionGroup)
    enhancedPowerGraph_ne_totalCommutingGraph

end InfiniteQuaternion

namespace QuaternionGroup

open _root_.QuaternionGroup

private lemma zmod_two_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- Solutions to `i + i = 0` in `ZMod (2 * m)` for `0 < m` are `0` and `m`. -/
theorem zmod_two_mul_sq_eq_zero_iff {m : ℕ} (hm : 0 < m) (i : ZMod (2 * m)) :
    i + i = 0 ↔ i = 0 ∨ i = (m : ZMod (2 * m)) := by
  have : NeZero (2 * m) := ⟨by positivity⟩
  constructor
  · intro hi
    have h2 : ((2 * i.val : ℕ) : ZMod (2 * m)) = 0 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, two_mul i, hi]
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h2
    have hval_lt : i.val < 2 * m := ZMod.val_lt i
    have hk_eq : i.val = m * k :=
      Nat.mul_left_cancel Nat.two_pos (by rw [hk, mul_assoc])
    have hk_lt2 : k < 2 := by
      by_contra hk2
      have hge2 : 2 ≤ k := by omega
      have hge2m : 2 * m ≤ m * k := by
        rw [mul_comm 2 m]
        exact Nat.mul_le_mul_left m hge2
      omega
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · left; rw [← ZMod.natCast_zmod_val i, hk_eq, mul_zero, Nat.cast_zero]
    · right; rw [← ZMod.natCast_zmod_val i, hk_eq, mul_one]
  · rintro (rfl | rfl)
    · exact add_zero 0
    · rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

/-- In `Multiplicative (ZMod (2 * m))` (`0 < m`), `ofAdd m` has exact order `2`. -/
theorem orderOf_ofAdd_natCast_eq_two {m : ℕ} (hm : 0 < m) :
    orderOf (Multiplicative.ofAdd (m : ZMod (2 * m))) = 2 := by
  have : NeZero (2 * m) := ⟨by positivity⟩
  refine orderOf_eq_prime Fact.out fun h1 ↦ ?_
  have hm0 : (m : ZMod (2 * m)) = 0 := Multiplicative.ofAdd.injective h1
  have hdvd : 2 * m ∣ m := (ZMod.natCast_eq_zero_iff m (2 * m)).mp hm0
  have hle := Nat.le_of_dvd hm hdvd
  omega

/-- For every positive `m : ℕ`, the enhanced power graph and commuting graph of the dicyclic group
`QuaternionGroup m` ($Q_{4m}$) coincide. -/
theorem enhancedPowerGraph_eq_totalCommutingGraph (m : ℕ) (hm : 0 < m) :
    Group.enhancedPowerGraph (QuaternionGroup m) =
      Group.totalCommutingGraph (QuaternionGroup m) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hinfZ : Infinite (Multiplicative ℤ) :=
    Infinite.of_surjective Multiplicative.toAdd Multiplicative.toAdd.surjective
  rw [enhancedPowerGraph_eq_totalCommutingGraph_iff (QuaternionGroup m)]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨H, ⟨e⟩⟩
    have hinf : Infinite (Multiplicative ℤ × Multiplicative ℤ) :=
      Infinite.of_injective (fun z : Multiplicative ℤ ↦ (z, (1 : Multiplicative ℤ)))
        fun _ _ h ↦ congrArg Prod.fst h
    exact @not_finite _ hinf (Finite.of_equiv H e.toEquiv)
  · rintro ⟨p, H, _, ⟨e⟩⟩
    have hinf : Infinite (Multiplicative ℤ × Multiplicative (ZMod p)) :=
      Infinite.of_injective (fun z : Multiplicative ℤ ↦ (z, (1 : Multiplicative (ZMod p))))
        fun _ _ h ↦ congrArg Prod.fst h
    exact @not_finite _ hinf (Finite.of_equiv H e.toEquiv)
  · rintro ⟨p, H, hp, ⟨e⟩⟩
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      let u₁ : H := e.symm (Multiplicative.ofAdd 1, 1)
      let u₂ : H := e.symm (1, Multiplicative.ofAdd 1)
      have hu_ne : (u₁ : QuaternionGroup m) ≠ (u₂ : QuaternionGroup m) := fun h ↦
        zmod_two_one_ne_zero
          (Multiplicative.ofAdd.injective (congrArg Prod.fst (e.symm.injective (Subtype.ext h))))
      have hsq_ofAdd1 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 :=
        Multiplicative.toAdd.injective
          (by rw [sq, toAdd_mul, toAdd_ofAdd, zmod_two_one_add_one, toAdd_one])
      have hord1 : orderOf (u₁ : QuaternionGroup m) = 2 := by
        rw [Subgroup.orderOf_coe]
        change orderOf (e.symm (Multiplicative.ofAdd 1, 1)) = 2
        rw [MulEquiv.orderOf_eq]
        exact orderOf_eq_prime (Prod.ext hsq_ofAdd1 (one_pow 2))
          (fun h ↦ zmod_two_one_ne_zero (Multiplicative.ofAdd.injective (congrArg Prod.fst h)))
      have hord2 : orderOf (u₂ : QuaternionGroup m) = 2 := by
        rw [Subgroup.orderOf_coe]
        change orderOf (e.symm (1, Multiplicative.ofAdd 1)) = 2
        rw [MulEquiv.orderOf_eq]
        exact orderOf_eq_prime (Prod.ext (one_pow 2) hsq_ofAdd1)
          (fun h ↦ zmod_two_one_ne_zero (Multiplicative.ofAdd.injective (congrArg Prod.snd h)))
      let φ := (GeneralizedDicyclic.mulEquivQuaternionGroup m).symm
      have hinv : ∀ a : Multiplicative (ZMod (2 * m)), a ^ 2 = 1 →
          a = 1 ∨ a = Multiplicative.ofAdd (m : ZMod (2 * m)) := fun a ha ↦ by
        have hadd : Multiplicative.toAdd a + Multiplicative.toAdd a = 0 := by
          have h := congrArg Multiplicative.toAdd ha
          rwa [sq, toAdd_mul, toAdd_one] at h
        rcases (zmod_two_mul_sq_eq_zero_iff hm (Multiplicative.toAdd a)).mp hadd with h0 | hm'
        · exact Or.inl (Multiplicative.toAdd.injective h0)
        · exact Or.inr (Multiplicative.toAdd.injective hm')
      have hφ1 : φ (u₁ : QuaternionGroup m) =
          GeneralizedDicyclic.rot (Multiplicative.ofAdd (m : ZMod (2 * m))) :=
        (GeneralizedDicyclic.orderOf_eq_two_iff (orderOf_ofAdd_natCast_eq_two hm) hinv).mp
          (by rw [MulEquiv.orderOf_eq, hord1])
      have hφ2 : φ (u₂ : QuaternionGroup m) =
          GeneralizedDicyclic.rot (Multiplicative.ofAdd (m : ZMod (2 * m))) :=
        (GeneralizedDicyclic.orderOf_eq_two_iff (orderOf_ofAdd_natCast_eq_two hm) hinv).mp
          (by rw [MulEquiv.orderOf_eq, hord2])
      exact hu_ne (φ.injective (hφ1.trans hφ2.symm))
    · have hp_odd : ¬ (p ∣ 4) := fun hdvd4 ↦
        hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hdvd4)))
      have hcop : Nat.Coprime p 4 := hp.coprime_iff_not_dvd.mpr hp_odd
      have hexp : ∀ x : Multiplicative (ZMod p) × Multiplicative (ZMod p), x ^ p = 1 := by
        rintro ⟨x₁, x₂⟩
        refine Prod.ext ?_ ?_
        · change x₁ ^ p = 1
          exact Multiplicative.toAdd.injective
            (by rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, toAdd_one])
        · change x₂ ^ p = 1
          exact Multiplicative.toAdd.injective
            (by rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, toAdd_one])
      have hH_rot : ∀ h : H, ∃ i : ZMod (2 * m), (h : QuaternionGroup m) = a i := by
        intro h
        have hhp : (h : QuaternionGroup m) ^ p = 1 := by
          rw [← Subgroup.coe_pow, show h ^ p = 1 from
            e.injective (by rw [map_pow, hexp, map_one]), OneMemClass.coe_one]
        rcases h1 : (h : QuaternionGroup m) with i | i
        · exact ⟨i, rfl⟩
        · rw [h1] at hhp
          have hdvd1 : orderOf (xa i : QuaternionGroup m) ∣ Nat.gcd p 4 :=
            Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hhp) (orderOf_dvd_of_pow_eq_one (xa_pow_four i))
          rw [hcop, Nat.dvd_one] at hdvd1
          have hxa1 : (xa i : QuaternionGroup m) = 1 := orderOf_eq_one_iff.mp hdvd1
          rw [one_def] at hxa1
          nomatch hxa1
      have : NeZero (2 * m) := ⟨by positivity⟩
      let rotEmb : Multiplicative (ZMod (2 * m)) →* QuaternionGroup m :=
        { toFun := fun u ↦ a (Multiplicative.toAdd u)
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hrot_inj : Function.Injective rotEmb := fun _ _ huv ↦
        Multiplicative.toAdd.injective (a.inj huv)
      let B : Subgroup (Multiplicative (ZMod (2 * m))) := H.comap rotEmb
      let toB : H →* B :=
        { toFun := fun h ↦ ⟨Multiplicative.ofAdd (hH_rot h).choose, by
            change a (hH_rot h).choose ∈ H
            rw [← (hH_rot h).choose_spec]; exact h.2⟩
          map_one' := Subtype.ext (hrot_inj (by
            change a (hH_rot 1).choose = 1
            rw [← (hH_rot 1).choose_spec, OneMemClass.coe_one]))
          map_mul' := fun x y ↦ Subtype.ext (hrot_inj (by
            change a (hH_rot (x * y)).choose = a (hH_rot x).choose * a (hH_rot y).choose
            rw [← (hH_rot (x * y)).choose_spec, ← (hH_rot x).choose_spec,
              ← (hH_rot y).choose_spec, Subgroup.coe_mul])) }
      have htoB_inj : Function.Injective toB := fun x y hxy ↦ Subtype.ext (by
        rw [(hH_rot x).choose_spec, (hH_rot y).choose_spec]
        exact congrArg (fun b : B ↦ a (Multiplicative.toAdd b.1)) hxy)
      have _ : IsCyclic (Multiplicative (ZMod (2 * m))) :=
        isCyclic_iff_exists_zpowers_eq_top.mpr ⟨Multiplicative.ofAdd 1, by
          rw [Subgroup.eq_top_iff']; intro u
          refine Subgroup.mem_zpowers_iff.mpr ⟨(Multiplicative.toAdd u).val, ?_⟩
          apply Multiplicative.toAdd.injective; simp⟩
      have _ : IsCyclic B := Subgroup.isCyclic B
      have hcycH : IsCyclic H := by
        have hsurj : Function.Surjective toB := fun b ↦
          ⟨⟨rotEmb b.1, b.2⟩, Subtype.ext (hrot_inj (by
            change a (hH_rot ⟨rotEmb b.1, b.2⟩).choose = rotEmb b.1
            exact (hH_rot ⟨rotEmb b.1, b.2⟩).choose_spec.symm))⟩
        let eHB : H ≃* B := MulEquiv.ofBijective toB ⟨htoB_inj, hsurj⟩
        exact isCyclic_of_surjective eHB.symm.toMonoidHom eHB.symm.surjective
      have hcycProd : IsCyclic (Multiplicative (ZMod p) × Multiplicative (ZMod p)) :=
        isCyclic_of_surjective e.toMonoidHom e.surjective
      obtain ⟨w, hw⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcycProd
      have hcard_prod : Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod p)) = p * p := by
        simp
      have hcard_le : Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod p)) ≤ p := by
        have htop : Nat.card (Subgroup.zpowers w) =
            Nat.card (Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
          rw [hw, Subgroup.card_top]
        rw [← htop, Nat.card_zpowers]
        exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one (hexp w))
      rw [hcard_prod] at hcard_le
      have hp_ge3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      nlinarith

/-- Whenever `m > 0` is divisible by an odd prime `p`, the power graph of `QuaternionGroup m`
($Q_{4m}$) is strictly contained in its enhanced power graph. -/
theorem powerGraph_lt_enhancedPowerGraph_of_odd_prime_dvd {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hp2 : p ≠ 2) (hdvd : p ∣ m) :
    Group.powerGraph (QuaternionGroup m) < Group.enhancedPowerGraph (QuaternionGroup m) := by
  refine lt_of_le_of_ne (Group.powerGraph_le_enhancedPowerGraph _) fun heq ↦ ?_
  have : NeZero (2 * m) := ⟨by positivity⟩
  obtain ⟨k, hk⟩ := hdvd
  have hk_pos : 0 < k := by
    by_contra hk0; simp only [not_lt, Nat.le_zero] at hk0; subst hk0; simp at hk; omega
  let u : QuaternionGroup m := a m
  let v : QuaternionGroup m := a (2 * k : ℕ)
  have hu_ord : orderOf u = 2 := by
    let φ := (GeneralizedDicyclic.mulEquivQuaternionGroup m).symm
    have hφ : φ u = GeneralizedDicyclic.rot (Multiplicative.ofAdd (m : ZMod (2 * m))) := rfl
    rw [← MulEquiv.orderOf_eq φ u, hφ, GeneralizedDicyclic.orderOf_rot]
    exact orderOf_ofAdd_natCast_eq_two hm
  have hv_pow : v ^ p = 1 := by
    have hv_eq : v = (a 1 : QuaternionGroup m) ^ (2 * k) := (a_one_pow (2 * k)).symm
    rw [hv_eq, ← pow_mul, show 2 * k * p = 2 * (p * k) by ring, ← hk, a_one_pow_n]
  have hv_ne1 : v ≠ 1 := by
    intro hv1
    rw [one_def] at hv1
    have h0 : ((2 * k : ℕ) : ZMod (2 * m)) = 0 := a.inj hv1
    have hdvd2m : 2 * m ∣ 2 * k := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hle := Nat.le_of_dvd (by positivity) hdvd2m
    have hp2_le : 2 ≤ p := hp.two_le
    nlinarith
  have hv_ord : orderOf v = p := by
    have : Fact p.Prime := ⟨hp⟩
    exact orderOf_eq_prime hv_pow hv_ne1
  have huv_ne : u ≠ v := fun huv ↦
    hp2 (hv_ord.symm.trans ((congrArg orderOf huv.symm).trans hu_ord))
  have henh : (Group.enhancedPowerGraph (QuaternionGroup m)).Adj u v := by
    rw [Group.enhancedPowerGraph_adj]
    refine ⟨huv_ne, a 1, ?_, ?_⟩
    · exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [zpow_natCast, a_one_pow]⟩
    · exact Subgroup.mem_zpowers_iff.mpr ⟨(2 * k : ℕ), by rw [zpow_natCast, a_one_pow]⟩
  have hpow : (Group.powerGraph (QuaternionGroup m)).Adj u v := heq ▸ henh
  rw [Group.powerGraph_adj] at hpow
  rcases hpow.2 with hu | hv
  · obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hu
    have hdvd_ord : orderOf u ∣ orderOf v := by
      rw [← ht]
      exact orderOf_dvd_of_pow_eq_one (by
        rw [← zpow_natCast, ← zpow_mul, mul_comm t, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
          one_zpow])
    rw [hu_ord, hv_ord] at hdvd_ord
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd_ord).symm
  · obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hv
    have hdvd_ord : orderOf v ∣ orderOf u := by
      rw [← ht]
      exact orderOf_dvd_of_pow_eq_one (by
        rw [← zpow_natCast, ← zpow_mul, mul_comm t, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
          one_zpow])
    rw [hv_ord, hu_ord] at hdvd_ord
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd_ord)

private lemma dvd_two_pow_self_of_forall_prime_dvd_eq_two :
    ∀ n : ℕ, 0 < n → (∀ q : ℕ, q.Prime → q ∣ n → q = 2) → n ∣ 2 ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn_pos hall
    by_cases hn1 : n = 1
    · subst hn1; simp
    · let r := n.minFac
      have hr : r.Prime := Nat.minFac_prime hn1
      have hrdvd : r ∣ n := Nat.minFac_dvd n
      have hr2 : r = 2 := hall r hr hrdvd
      obtain ⟨d, hd⟩ := hrdvd
      have hd_pos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hpos
        · simp at hd; omega
        · exact hpos
      have hd_lt : d < n := by nlinarith [hr.two_le]
      have hd_dvd : d ∣ 2 ^ d :=
        ih d hd_lt hd_pos (fun q hq hqd ↦ hall q hq (hqd.trans ⟨r, by rw [hd, mul_comm]⟩))
      rw [hd, hr2]
      exact (Nat.mul_dvd_mul_left 2 hd_dvd).trans
        (by rw [← pow_succ']; exact pow_dvd_pow 2 (show d + 1 ≤ 2 * d by omega))

/-- Whenever `1 < m` and `¬ IsPrimePow m`, `m` has an odd prime divisor, so
`Group.powerGraph (QuaternionGroup m) < Group.enhancedPowerGraph (QuaternionGroup m)`. -/
theorem powerGraph_lt_enhancedPowerGraph_of_not_isPrimePow {m : ℕ} (hm : 1 < m)
    (hnp : ¬ IsPrimePow m) :
    Group.powerGraph (QuaternionGroup m) < Group.enhancedPowerGraph (QuaternionGroup m) := by
  have hnot_all_two : ¬ (∀ q : ℕ, q.Prime → q ∣ m → q = 2) := by
    intro hall
    obtain ⟨k, _, hmk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (dvd_two_pow_self_of_forall_prime_dvd_eq_two m (by omega) hall)
    have hk_pos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · omega
      · exact hpos
    exact hnp ((isPrimePow_nat_iff m).mpr ⟨2, k, Nat.prime_two, hk_pos, hmk.symm⟩)
  push Not at hnot_all_two
  obtain ⟨q, hq, hqm, hq2⟩ := hnot_all_two
  exact powerGraph_lt_enhancedPowerGraph_of_odd_prime_dvd (by omega) hq hq2 hqm

/-- Concrete witness at `m = 3` ($Q_{12}$):
`Group.powerGraph (QuaternionGroup 3) < Group.enhancedPowerGraph (QuaternionGroup 3)`. -/
theorem powerGraph_lt_enhancedPowerGraph_three :
    Group.powerGraph (QuaternionGroup 3) < Group.enhancedPowerGraph (QuaternionGroup 3) :=
  powerGraph_lt_enhancedPowerGraph_of_odd_prime_dvd (by decide) Nat.prime_three (by decide)
    (dvd_refl 3)

end QuaternionGroup

/-! ### 2. Proposition 6(ii): Commuting-Graph Join Structure -/

section JoinCongrHelpers

/-- Transporting `SimpleGraph.sigmaSum (fun _ : Q ↦ H)` along a base equivalence `eQ : Q ≃ Q'`. -/
def sigmaSumBaseCongr {Q Q' W : Type*} (eQ : Q ≃ Q') (H : SimpleGraph W) :
    SimpleGraph.sigmaSum (fun _ : Q ↦ H) ≃g SimpleGraph.sigmaSum (fun _ : Q' ↦ H) := by
  refine { toEquiv := Equiv.sigmaCongrLeft (β := fun _ : Q' ↦ W) eQ, map_rel_iff' := ?_ }
  rintro ⟨q₁, i₁⟩ ⟨q₂, i₂⟩
  simp only [Equiv.sigmaCongrLeft_apply, SimpleGraph.sigmaSum_adj]
  constructor
  · rintro ⟨hq, hi⟩
    have hq' : q₁ = q₂ := eQ.injective hq
    subst hq'; exact ⟨rfl, hi⟩
  · rintro ⟨rfl, hi⟩; exact ⟨rfl, hi⟩

/-- Transporting the cograph join model `((⊤ : SimpleGraph U) ⊕g sigmaSum (fun _ : Q ↦ ⊤)).join ⊤`
along equivalences `eU : U ≃ U'` and `eQ : Q ≃ Q'`. -/
def commutingJoinModelCongr {U U' Q Q' : Type*} (eU : U ≃ U') (eQ : Q ≃ Q') :
    ((⊤ : SimpleGraph U) ⊕g
      SimpleGraph.sigmaSum (fun _ : Q ↦ (⊤ : SimpleGraph (Fin 2)))).join
      (⊤ : SimpleGraph (Fin 2)) ≃g
    ((⊤ : SimpleGraph U') ⊕g
      SimpleGraph.sigmaSum (fun _ : Q' ↦ (⊤ : SimpleGraph (Fin 2)))).join
      (⊤ : SimpleGraph (Fin 2)) :=
  let isoLeft : ((⊤ : SimpleGraph U) ⊕g
      SimpleGraph.sigmaSum (fun _ : Q ↦ (⊤ : SimpleGraph (Fin 2)))) ≃g
      ((⊤ : SimpleGraph U') ⊕g
        SimpleGraph.sigmaSum (fun _ : Q' ↦ (⊤ : SimpleGraph (Fin 2)))) :=
    SimpleGraph.Iso.sumCongr (RelIso.mk eU (by simp))
      (sigmaSumBaseCongr eQ (⊤ : SimpleGraph (Fin 2)))
  RelIso.mk (Equiv.sumCongr isoLeft.toEquiv (Equiv.refl (Fin 2))) fun {x y} ↦ by
    rcases x with u | u <;> rcases y with v | v
    · exact isoLeft.map_rel_iff
    · simp
    · simp
    · simp

end JoinCongrHelpers

namespace GeneralizedDicyclic

open _root_.GeneralizedDicyclic

/-- When `orderOf z = 2`, `a ∈ Subgroup.zpowers z ↔ a = 1 ∨ a = z`. -/
theorem mem_zpowers_involution_iff {A : Type*} [Group A] {z : A} (hz : orderOf z = 2) {a : A} :
    a ∈ Subgroup.zpowers z ↔ a = 1 ∨ a = z := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [← hk, ← zpow_mod_orderOf, hz, Nat.cast_ofNat]
    rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
    · rw [hk0, zpow_zero]; exact Or.inl rfl
    · rw [hk1, zpow_one]; exact Or.inr rfl
  · rintro (ha | ha) <;> rw [ha]
    · exact ⟨0, zpow_zero z⟩
    · exact ⟨1, zpow_one z⟩

section CommutingGraphJoin

variable {A : Type*} [CommGroup A] {z : A} [Fact (z ^ 2 = 1)]

/-- When `orderOf z = 2`, two elements of `A` determine the same coset in `A ⧸ Subgroup.zpowers z`
if and only if they are equal or differ by multiplication by `z`. -/
theorem quotient_zpowers_eq_iff (hz : orderOf z = 2) {a b : A} :
    (QuotientGroup.mk a : A ⧸ Subgroup.zpowers z) = QuotientGroup.mk b ↔ a = b ∨ a = b * z := by
  rw [QuotientGroup.eq, mem_zpowers_involution_iff hz]
  have hz_inv : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact Fact.out)
  constructor
  · rintro (h1 | hz')
    · left; exact inv_mul_eq_one.mp h1
    · right
      have hb : b = a * z := eq_mul_of_inv_mul_eq hz'
      rw [hb, mul_assoc, ← sq, (Fact.out : z ^ 2 = 1), mul_one]
  · rintro (ha | ha) <;> rw [ha]
    · exact Or.inl (inv_mul_cancel b)
    · right
      calc (b * z)⁻¹ * b = z⁻¹ * (b⁻¹ * b) := by rw [mul_inv_rev, mul_assoc]
        _ = z := by rw [inv_mul_cancel, mul_one, hz_inv]

/-- Explicit vertex equivalence between the join decomposition carrier and
`GeneralizedDicyclic A z` when `orderOf z = 2`. -/
noncomputable def joinModelVertexEquiv (hz : orderOf z = 2) :
    (({a : A // a ≠ 1 ∧ a ≠ z} ⊕ (Σ _ : A ⧸ Subgroup.zpowers z, Fin 2)) ⊕ Fin 2) ≃
      GeneralizedDicyclic A z := by
  classical
  have hz_ne : z ≠ 1 := fun h ↦ by simp [h] at hz
  refine
    { toFun := fun v ↦ match v with
        | .inr k => if k.val = 0 then rot 1 else rot z
        | .inl (.inl a) => rot a.1
        | .inl (.inr ⟨q, i⟩) => if i.val = 0 then xa (Quotient.out q) else xa (Quotient.out q * z)
      invFun := fun g ↦ match g with
        | rot a =>
            if h1 : a = 1 then .inr 0
            else if hz' : a = z then .inr 1
            else .inl (.inl ⟨a, ⟨h1, hz'⟩⟩)
        | xa b =>
            let q : A ⧸ Subgroup.zpowers z := QuotientGroup.mk b
            if b = Quotient.out q then .inl (.inr ⟨q, 0⟩) else .inl (.inr ⟨q, 1⟩)
      left_inv := ?_
      right_inv := ?_ }
  · rintro ((⟨a, ha1, haz⟩ | ⟨q, ⟨i, hi⟩⟩) | ⟨k, hk⟩)
    · simp [ha1, haz]
    · interval_cases i
      · dsimp only
        rw [ite_eq_left rfl]; dsimp only
        have hq' : (QuotientGroup.mk (Quotient.out q) : A ⧸ Subgroup.zpowers z) = q :=
          Quotient.out_eq q
        simp only [hq', ↓reduceIte]; rfl
      · dsimp only
        rw [ite_eq_right (by decide : 1 ≠ 0)]; dsimp only
        have hq' : (QuotientGroup.mk (Quotient.out q * z) : A ⧸ Subgroup.zpowers z) = q := by
          have hmk : (QuotientGroup.mk (Quotient.out q * z) : A ⧸ Subgroup.zpowers z) =
              QuotientGroup.mk (Quotient.out q) :=
            (quotient_zpowers_eq_iff hz).mpr (Or.inr rfl)
          exact hmk.trans (Quotient.out_eq q)
        have hne_qz : Quotient.out q * z ≠ Quotient.out q := fun heq ↦
          hz_ne (mul_left_cancel (heq.trans (mul_one _).symm))
        simp only [hq', hne_qz, ↓reduceIte]; rfl
    · interval_cases k
      · simp
      · simp [hz_ne]
  · rintro (a | b)
    · by_cases h1 : a = 1
      · subst h1; simp
      · by_cases hz' : a = z
        · subst hz'; simp [h1]
        · simp [h1, hz']
    · dsimp only
      let q : A ⧸ Subgroup.zpowers z := QuotientGroup.mk b
      by_cases hb : b = Quotient.out q
      · rw [ite_eq_left hb]; dsimp only
        rw [Fin.val_zero, ite_eq_left rfl]
        exact congrArg xa hb.symm
      · rw [ite_eq_right hb]; dsimp only
        rw [Fin.val_one, ite_eq_right (by decide)]
        have hmk : (QuotientGroup.mk b : A ⧸ Subgroup.zpowers z) =
            QuotientGroup.mk (Quotient.out q) := (Quotient.out_eq q).symm
        rcases (quotient_zpowers_eq_iff hz).mp hmk with h_eq | h_mul
        · exact False.elim (hb h_eq)
        · rw [← h_mul]

/-- **General commuting-graph decomposition for generalized dicyclic groups**: if `orderOf z = 2`
and `1, z` are the only solutions to `a ^ 2 = 1` in `A`, then
`Group.totalCommutingGraph (GeneralizedDicyclic A z)` is isomorphic to
`((⊤ : SimpleGraph {a : A // a ≠ 1 ∧ a ≠ z}) ⊕g sigmaSum (fun _ ↦ ⊤)).join ⊤`. -/
noncomputable def totalCommutingGraphIsoJoin (hz : orderOf z = 2)
    (hinv : ∀ a : A, a ^ 2 = 1 → a = 1 ∨ a = z) :
    Group.totalCommutingGraph (GeneralizedDicyclic A z) ≃g
      ((⊤ : SimpleGraph {a : A // a ≠ 1 ∧ a ≠ z}) ⊕g
        SimpleGraph.sigmaSum (fun _ : A ⧸ Subgroup.zpowers z ↦ (⊤ : SimpleGraph (Fin 2)))).join
      (⊤ : SimpleGraph (Fin 2)) := by
  let eV := joinModelVertexEquiv hz
  refine
    ({ toEquiv := eV
       map_rel_iff' := ?_ } :
      ((⊤ : SimpleGraph {a : A // a ≠ 1 ∧ a ≠ z}) ⊕g
        SimpleGraph.sigmaSum (fun _ : A ⧸ Subgroup.zpowers z ↦ (⊤ : SimpleGraph (Fin 2)))).join
        (⊤ : SimpleGraph (Fin 2)) ≃g
      Group.totalCommutingGraph (GeneralizedDicyclic A z)).symm
  intro u v
  rw [Group.totalCommutingGraph_adj, eV.injective.ne_iff]
  rcases u with ((⟨a₁, ha₁⟩ | ⟨q₁, ⟨i₁, hi₁⟩⟩) | ⟨k₁, hk₁⟩) <;>
    rcases v with ((⟨a₂, ha₂⟩ | ⟨q₂, ⟨i₂, hi₂⟩⟩) | ⟨k₂, hk₂⟩)
  · simp only [SimpleGraph.join_adj_inl, SimpleGraph.sum_adj_inl, SimpleGraph.top_adj, ne_eq,
      Sum.inl.injEq, Subtype.mk.injEq]
    exact and_iff_left (commute_rot_rot a₁ a₂)
  · simp only [SimpleGraph.join_adj_inl]
    have hnot : ¬ (((⊤ : SimpleGraph {a : A // a ≠ 1 ∧ a ≠ z}) ⊕g
        SimpleGraph.sigmaSum (fun _ : A ⧸ Subgroup.zpowers z ↦ (⊤ : SimpleGraph (Fin 2)))).Adj
        (Sum.inl ⟨a₁, ha₁⟩) (Sum.inr ⟨q₂, ⟨i₂, hi₂⟩⟩)) := by simp
    rw [iff_false_right hnot, not_and]
    intro _ hcomm
    have ha1_sq : a₁ ^ 2 = 1 := by
      interval_cases i₂
      · exact commute_rot_xa_iff.mp hcomm
      · exact commute_rot_xa_iff.mp hcomm
    rcases hinv a₁ ha1_sq with h1 | hz'
    · exact ha₁.1 h1
    · exact ha₁.2 hz'
  · simp only [SimpleGraph.join_adj_inl_inr, iff_true]
    refine ⟨by simp, ?_⟩
    interval_cases k₂
    · exact commute_rot_rot a₁ 1
    · exact commute_rot_rot a₁ z
  · simp only [SimpleGraph.join_adj_inl]
    have hnot : ¬ (((⊤ : SimpleGraph {a : A // a ≠ 1 ∧ a ≠ z}) ⊕g
        SimpleGraph.sigmaSum (fun _ : A ⧸ Subgroup.zpowers z ↦ (⊤ : SimpleGraph (Fin 2)))).Adj
        (Sum.inr ⟨q₁, ⟨i₁, hi₁⟩⟩) (Sum.inl ⟨a₂, ha₂⟩)) := by simp
    rw [iff_false_right hnot, not_and]
    intro _ hcomm
    have ha2_sq : a₂ ^ 2 = 1 := by
      interval_cases i₁
      · exact commute_xa_rot_iff.mp hcomm
      · exact commute_xa_rot_iff.mp hcomm
    rcases hinv a₂ ha2_sq with h1 | hz'
    · exact ha₂.1 h1
    · exact ha₂.2 hz'
  · simp only [SimpleGraph.join_adj_inl, SimpleGraph.sum_adj_inr, SimpleGraph.sigmaSum_adj,
      SimpleGraph.top_adj]
    have hpow_z (q : A ⧸ Subgroup.zpowers z) (i : ℕ) :
        (QuotientGroup.mk (if i = 0 then Quotient.out q else Quotient.out q * z) :
          A ⧸ Subgroup.zpowers z) = q := by
      by_cases hi : i = 0
      · rw [ite_eq_left hi]; exact Quotient.out_eq q
      · rw [ite_eq_right hi]
        exact ((quotient_zpowers_eq_iff hz).mpr (Or.inr rfl)).trans (Quotient.out_eq q)
    constructor
    · rintro ⟨hne, hcomm⟩
      have hsq : ((if i₁ = 0 then Quotient.out q₁ else Quotient.out q₁ * z) *
          (if i₂ = 0 then Quotient.out q₂ else Quotient.out q₂ * z)⁻¹) ^ 2 = 1 := by
        interval_cases i₁ <;> interval_cases i₂ <;> exact commute_xa_xa_iff.mp hcomm
      have hq_eq : q₁ = q₂ := by
        rw [← hpow_z q₁ i₁, ← hpow_z q₂ i₂, quotient_zpowers_eq_iff hz]
        rcases hinv _ hsq with h1 | hz'
        · exact Or.inl (eq_of_mul_inv_eq_one h1)
        · exact Or.inr (by rw [eq_mul_of_mul_inv_eq hz', mul_comm z])
      subst hq_eq
      refine ⟨rfl, fun hfin ↦ hne ?_⟩
      dsimp only at hfin
      rw [hfin]
    · rintro ⟨rfl, hfin_ne⟩
      dsimp only at hfin_ne
      refine ⟨fun h ↦ hfin_ne (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inl.inj h))).2), ?_⟩
      interval_cases i₁ <;> interval_cases i₂
      · exact False.elim (hfin_ne rfl)
      · change Commute (xa (Quotient.out q₁)) (xa (Quotient.out q₁ * z))
        rw [commute_xa_xa_iff, mul_inv_rev, ← mul_assoc,
          mul_right_comm (Quotient.out q₁) z⁻¹ (Quotient.out q₁)⁻¹, mul_inv_cancel, one_mul,
          inv_pow, (Fact.out : z ^ 2 = 1), inv_one]
      · change Commute (xa (Quotient.out q₁ * z)) (xa (Quotient.out q₁))
        rw [commute_xa_xa_iff, mul_right_comm (Quotient.out q₁) z (Quotient.out q₁)⁻¹,
          mul_inv_cancel, one_mul]
        exact Fact.out
      · exact False.elim (hfin_ne rfl)
  · simp only [SimpleGraph.join_adj_inl_inr, iff_true]
    refine ⟨by simp, ?_⟩
    interval_cases i₁ <;> interval_cases k₂
    · exact commute_xa_rot_iff.mpr (one_pow 2)
    · exact commute_xa_rot_iff.mpr Fact.out
    · exact commute_xa_rot_iff.mpr (one_pow 2)
    · exact commute_xa_rot_iff.mpr Fact.out
  · simp only [SimpleGraph.join_adj_inr_inl, iff_true]
    refine ⟨by simp, ?_⟩
    interval_cases k₁
    · exact commute_rot_rot 1 a₂
    · exact commute_rot_rot z a₂
  · simp only [SimpleGraph.join_adj_inr_inl, iff_true]
    refine ⟨by simp, ?_⟩
    interval_cases k₁ <;> interval_cases i₂
    · exact commute_rot_xa_iff.mpr (one_pow 2)
    · exact commute_rot_xa_iff.mpr (one_pow 2)
    · exact commute_rot_xa_iff.mpr Fact.out
    · exact commute_rot_xa_iff.mpr Fact.out
  · simp only [SimpleGraph.join_adj_inr, SimpleGraph.top_adj, ne_eq, Sum.inr.injEq]
    refine and_iff_left ?_
    interval_cases k₁ <;> interval_cases k₂
    · exact commute_rot_rot 1 1
    · exact commute_rot_rot 1 z
    · exact commute_rot_rot z 1
    · exact commute_rot_rot z z

/-- Existential form of `GeneralizedDicyclic.totalCommutingGraphIsoJoin`. -/
theorem nonempty_totalCommutingGraph_iso_join (hz : orderOf z = 2)
    (hinv : ∀ a : A, a ^ 2 = 1 → a = 1 ∨ a = z) :
    Nonempty (Group.totalCommutingGraph (GeneralizedDicyclic A z) ≃g
      ((⊤ : SimpleGraph {a : A // a ≠ 1 ∧ a ≠ z}) ⊕g
        SimpleGraph.sigmaSum (fun _ : A ⧸ Subgroup.zpowers z ↦ (⊤ : SimpleGraph (Fin 2)))).join
      (⊤ : SimpleGraph (Fin 2))) :=
  ⟨totalCommutingGraphIsoJoin hz hinv⟩

end CommutingGraphJoin

end GeneralizedDicyclic

/-! ### 3. Specialization to the Finite Dicyclic Group $Q_{4n}$ (`QuaternionGroup n`, $n > 0$) -/

namespace QuaternionGroup

/-- **Commuting-graph join decomposition of the dicyclic group $Q_{4n}$**: for every `n > 0`,
`Group.totalCommutingGraph (QuaternionGroup n)` is isomorphic to
`((⊤ : SimpleGraph (Fin (2 * n - 2))) ⊕g sigmaSum (fun _ : Fin n ↦ ⊤)).join ⊤`, i.e.,
$(K_{2n-2} \oplus_g n K_2) \nabla K_2$. -/
noncomputable def totalCommutingGraphIsoJoin {n : ℕ} (hn : 0 < n) :
    Group.totalCommutingGraph (QuaternionGroup n) ≃g
      ((⊤ : SimpleGraph (Fin (2 * n - 2))) ⊕g
        SimpleGraph.sigmaSum (fun _ : Fin n ↦ (⊤ : SimpleGraph (Fin 2)))).join
      (⊤ : SimpleGraph (Fin 2)) := by
  classical
  have : NeZero (2 * n) := ⟨by positivity⟩
  let A := Multiplicative (ZMod (2 * n))
  let z : A := Multiplicative.ofAdd (n : ZMod (2 * n))
  have hz : orderOf z = 2 := orderOf_ofAdd_natCast_eq_two hn
  have hz_ne : z ≠ 1 := fun h ↦ by simp [h] at hz
  have hinv : ∀ a : A, a ^ 2 = 1 → a = 1 ∨ a = z := fun a ha ↦ by
    have hadd : Multiplicative.toAdd a + Multiplicative.toAdd a = 0 := by
      have h := congrArg Multiplicative.toAdd ha
      rwa [sq, toAdd_mul, toAdd_one] at h
    rcases (zmod_two_mul_sq_eq_zero_iff hn (Multiplicative.toAdd a)).mp hadd with h0 | hm'
    · exact Or.inl (Multiplicative.toAdd.injective h0)
    · exact Or.inr (Multiplicative.toAdd.injective hm')
  have hcardA : Fintype.card A = 2 * n := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  have hcardU : Fintype.card {a : A // a ≠ 1 ∧ a ≠ z} = 2 * n - 2 := by
    let S : Finset A := ({1, z} : Finset A)ᶜ
    have h12 : Fintype.card {a : A // a ≠ 1 ∧ a ≠ z} = S.card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr ⟨fun x ↦ ⟨x.1, by simp [S, x.2.1, x.2.2]⟩,
        fun x ↦ ⟨x.1, by simpa [S] using x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [h12, Finset.card_compl, Finset.card_pair hz_ne.symm, hcardA]
  have hcardQ : Fintype.card (A ⧸ Subgroup.zpowers z) = n := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers z)
    rw [Nat.card_eq_fintype_card, hcardA, Nat.card_eq_fintype_card, Nat.card_zpowers, hz] at hlag
    omega
  let eU : {a : A // a ≠ 1 ∧ a ≠ z} ≃ Fin (2 * n - 2) := Fintype.equivFinOfCardEq hcardU
  let eQ : (A ⧸ Subgroup.zpowers z) ≃ Fin n := Fintype.equivFinOfCardEq hcardQ
  exact (GeneralizedDicyclic.mulEquivQuaternionGroup n).symm.totalCommutingGraphIso.trans
    ((GeneralizedDicyclic.totalCommutingGraphIsoJoin hz hinv).trans (commutingJoinModelCongr eU eQ))

/-- Existential form of `QuaternionGroup.totalCommutingGraphIsoJoin`. -/
theorem nonempty_totalCommutingGraph_iso_join {n : ℕ} (hn : 0 < n) :
    Nonempty (Group.totalCommutingGraph (QuaternionGroup n) ≃g
      ((⊤ : SimpleGraph (Fin (2 * n - 2))) ⊕g
        SimpleGraph.sigmaSum (fun _ : Fin n ↦ (⊤ : SimpleGraph (Fin 2)))).join
      (⊤ : SimpleGraph (Fin 2))) :=
  ⟨totalCommutingGraphIsoJoin hn⟩

end QuaternionGroup

/-! ### 4. Specialization to the Infinite Quaternion Group $Q_\infty$ and Uncountable `ℂ` Form -/

namespace InfiniteQuaternion

/-- In `ℂˣ`, the only square roots of `1` are `1` and `-1`. -/
theorem sq_eq_one_complexUnits (a : ℂˣ) (ha : a ^ 2 = 1) : a = 1 ∨ a = -1 := by
  have hc : (a : ℂ) ^ 2 = 1 := by
    simpa only [sq, Units.val_mul, Units.val_one] using congrArg (fun u : ℂˣ ↦ (u : ℂ)) ha
  rcases sq_eq_one_iff.mp hc with h1 | hneg1
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext hneg1)

/-- **Canonical commuting-graph join decomposition of `InfiniteQuaternionGroup` ($Q_\infty$)** over
`{a : ℂˣ // a ≠ 1 ∧ a ≠ -1}` and `ℂˣ ⧸ Subgroup.zpowers (-1 : ℂˣ)`. -/
noncomputable def totalCommutingGraphIsoJoinCanonical :
    Group.totalCommutingGraph InfiniteQuaternionGroup ≃g
      ((⊤ : SimpleGraph {a : ℂˣ // a ≠ 1 ∧ a ≠ -1}) ⊕g
        SimpleGraph.sigmaSum
          (fun _ : ℂˣ ⧸ Subgroup.zpowers (-1 : ℂˣ) ↦ (⊤ : SimpleGraph (Fin 2)))).join
      (⊤ : SimpleGraph (Fin 2)) :=
  InfiniteQuaternionGroup.mulEquivGeneralizedDicyclic.totalCommutingGraphIso.trans
    (GeneralizedDicyclic.totalCommutingGraphIsoJoin
      orderOf_neg_one_complexUnits sq_eq_one_complexUnits)

/-- Removing any single point `z₀` from `ℂ` yields a type in bijection with `ℂ` via a
Hilbert-hotel shift along `z₀ + n` (`n : ℕ`). -/
noncomputable def complSingletonEquivComplex (z₀ : ℂ) : {z : ℂ // z ≠ z₀} ≃ ℂ := by
  classical
  refine
    { toFun := fun ⟨z, _⟩ ↦
        if h : ∃ n : ℕ, z = z₀ + ((n + 1 : ℕ) : ℂ) then z₀ + ((h.choose : ℕ) : ℂ) else z
      invFun := fun w ↦
        if h : ∃ n : ℕ, w = z₀ + (n : ℂ) then
          ⟨z₀ + ((h.choose + 1 : ℕ) : ℂ), by
            intro heq
            have h0 : ((h.choose + 1 : ℕ) : ℂ) = ((0 : ℕ) : ℂ) := by
              rw [Nat.cast_zero]
              exact add_left_cancel (heq.trans (add_zero z₀).symm)
            exact Nat.succ_ne_zero _ (Nat.cast_injective h0)⟩
        else
          ⟨w, fun hw ↦ h ⟨0, by rw [hw, Nat.cast_zero, add_zero]⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨z, hz⟩
    dsimp only
    by_cases h : ∃ n : ℕ, z = z₀ + ((n + 1 : ℕ) : ℂ)
    · rw [dite_eq_left h]
      have hex : ∃ m : ℕ, z₀ + ((h.choose : ℕ) : ℂ) = z₀ + (m : ℂ) := ⟨h.choose, rfl⟩
      rw [dite_eq_left hex]
      have hm_eq : hex.choose = h.choose :=
        Nat.cast_injective (add_left_cancel hex.choose_spec.symm)
      exact Subtype.ext (by dsimp only; rw [hm_eq, ← h.choose_spec])
    · rw [dite_eq_right h]
      have hnot : ¬ ∃ m : ℕ, z = z₀ + (m : ℂ) := by
        rintro ⟨_ | m, hm⟩
        · rw [Nat.cast_zero, add_zero] at hm; exact hz hm
        · exact h ⟨m, hm⟩
      rw [dite_eq_right hnot]
  · intro w
    dsimp only
    by_cases h : ∃ n : ℕ, w = z₀ + (n : ℂ)
    · rw [dite_eq_left h]; dsimp only
      have hex : ∃ k : ℕ, z₀ + ((h.choose + 1 : ℕ) : ℂ) = z₀ + ((k + 1 : ℕ) : ℂ) :=
        ⟨h.choose, rfl⟩
      rw [dite_eq_left hex]
      have hk_eq : hex.choose = h.choose :=
        Nat.succ.inj (Nat.cast_injective (add_left_cancel hex.choose_spec.symm))
      rw [hk_eq, ← h.choose_spec]
    · rw [dite_eq_right h]; dsimp only
      have hnot : ¬ ∃ k : ℕ, w = z₀ + ((k + 1 : ℕ) : ℂ) := fun ⟨k, hk⟩ ↦ h ⟨k + 1, hk⟩
      rw [dite_eq_right hnot]

/-- Removing one element `a₀` from any type in bijection with `ℂ` preserves bijection with `ℂ`. -/
noncomputable def subtypeNeEquivComplex {α : Type*} (e : α ≃ ℂ) (a₀ : α) :
    {a : α // a ≠ a₀} ≃ ℂ :=
  ({ toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩
     invFun := fun z ↦ ⟨e.symm z.1, fun h ↦ z.2 (by
       have h' := congrArg e h
       rwa [e.apply_symm_apply] at h')⟩
     left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
     right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _) } :
    {a : α // a ≠ a₀} ≃ {z : ℂ // z ≠ e a₀}).trans (complSingletonEquivComplex (e a₀))

/-- Explicit bijection between `ℂˣ` and `ℂ`. -/
noncomputable def complexUnitsEquivComplex : ℂˣ ≃ ℂ :=
  (Equiv.mk (fun u : ℂˣ ↦ (⟨(u : ℂ), u.ne_zero⟩ : {z : ℂ // z ≠ 0}))
    (fun z ↦ Units.mk0 z.1 z.2) (fun _ ↦ Units.ext rfl) (fun _ ↦ rfl)).trans
    (complSingletonEquivComplex 0)

/-- Explicit bijection between `{a : ℂˣ // a ≠ 1 ∧ a ≠ -1}` and `ℂ`. -/
noncomputable def noncentralUnitsEquivComplex : {a : ℂˣ // a ≠ 1 ∧ a ≠ -1} ≃ ℂ := by
  let e1 : {a : ℂˣ // a ≠ 1} ≃ ℂ := subtypeNeEquivComplex complexUnitsEquivComplex 1
  have hneg1 : (-1 : ℂˣ) ≠ 1 := fun h ↦ by
    have hv := congrArg (fun u : ℂˣ ↦ (u : ℂ)) h; norm_num at hv
  let neg1Sub : {a : ℂˣ // a ≠ 1} := ⟨-1, hneg1⟩
  let ePair : {a : ℂˣ // a ≠ 1 ∧ a ≠ -1} ≃ {x : {a : ℂˣ // a ≠ 1} // x ≠ neg1Sub} :=
    { toFun := fun ⟨a, ha1, haneg1⟩ ↦ ⟨⟨a, ha1⟩, fun h ↦ haneg1 (congrArg Subtype.val h)⟩
      invFun := fun ⟨⟨a, ha1⟩, hne⟩ ↦ ⟨a, ha1, fun h ↦ hne (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ePair.trans (subtypeNeEquivComplex e1 neg1Sub)

/-- Group isomorphism `(ℂˣ ⧸ Subgroup.zpowers (-1 : ℂˣ)) ≃* ℂˣ` induced by the surjective
squaring homomorphism `u ↦ u ^ 2` on `ℂˣ`. -/
noncomputable def quotientNegOneMulEquivComplexUnits :
    (ℂˣ ⧸ Subgroup.zpowers (-1 : ℂˣ)) ≃* ℂˣ := by
  let sqHom : ℂˣ →* ℂˣ :=
    { toFun := fun u ↦ u ^ 2
      map_one' := one_pow 2
      map_mul' := fun u v ↦ mul_pow u v 2 }
  have hsurj : Function.Surjective sqHom := fun v ↦ by
    let u : ℂˣ := Units.mk0 (Complex.exp (Complex.log (v : ℂ) / 2)) (Complex.exp_ne_zero _)
    refine ⟨u, Units.ext ?_⟩
    change (Complex.exp (Complex.log (v : ℂ) / 2)) ^ 2 = (v : ℂ)
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),
      Complex.exp_log v.ne_zero]
  have hker : sqHom.ker = Subgroup.zpowers (-1 : ℂˣ) := by
    ext u
    rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
    constructor
    · intro hu
      rcases sq_eq_one_complexUnits u hu with rfl | rfl
      · exact ⟨0, zpow_zero _⟩
      · exact ⟨1, zpow_one _⟩
    · rintro ⟨k, rfl⟩
      change ((-1 : ℂˣ) ^ k) ^ 2 = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast,
        (Fact.out : (-1 : ℂˣ) ^ 2 = 1), one_zpow]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective sqHom hsurj)

/-- Explicit bijection between `ℂˣ ⧸ Subgroup.zpowers (-1 : ℂˣ)` and `ℂ`. -/
noncomputable def quotientNegOneEquivComplex :
    (ℂˣ ⧸ Subgroup.zpowers (-1 : ℂˣ)) ≃ ℂ :=
  quotientNegOneMulEquivComplexUnits.toEquiv.trans complexUnitsEquivComplex

/-- `ℂ` is uncountable. -/
theorem not_countable_complex : ¬ Countable ℂ := fun hC ↦
  @not_countable ℝ _ (@Function.Injective.countable _ _ hC _ Complex.ofReal_injective)

/-- The noncentral diagonal index set `{a : ℂˣ // a ≠ 1 ∧ a ≠ -1}` is uncountable. -/
theorem not_countable_noncentral_units : ¬ Countable {a : ℂˣ // a ≠ 1 ∧ a ≠ -1} := fun h ↦
  not_countable_complex
    (@Function.Injective.countable _ _ h _ noncentralUnitsEquivComplex.symm.injective)

/-- The coset index set `ℂˣ ⧸ Subgroup.zpowers (-1 : ℂˣ)` of $K_4$-blades in $Q_\infty$ is
uncountable. -/
theorem not_countable_quotient_neg_one : ¬ Countable (ℂˣ ⧸ Subgroup.zpowers (-1 : ℂˣ)) := fun h ↦
  not_countable_complex
    (@Function.Injective.countable _ _ h _ quotientNegOneEquivComplex.symm.injective)

/-- `ℂ`-indexed commuting-graph join isomorphism for `InfiniteQuaternionGroup` ($Q_\infty$):
`Group.totalCommutingGraph InfiniteQuaternionGroup` is isomorphic to
`((⊤ : SimpleGraph ℂ) ⊕g sigmaSum (fun _ : ℂ ↦ ⊤)).join ⊤`. -/
noncomputable def totalCommutingGraphIsoJoinComplex :
    Group.totalCommutingGraph InfiniteQuaternionGroup ≃g
      ((⊤ : SimpleGraph ℂ) ⊕g
        SimpleGraph.sigmaSum (fun _ : ℂ ↦ (⊤ : SimpleGraph (Fin 2)))).join
      (⊤ : SimpleGraph (Fin 2)) :=
  totalCommutingGraphIsoJoinCanonical.trans
    (commutingJoinModelCongr noncentralUnitsEquivComplex quotientNegOneEquivComplex)

/-- Existential form of `InfiniteQuaternion.totalCommutingGraphIsoJoinComplex`. -/
theorem nonempty_totalCommutingGraph_iso_join_complex :
    Nonempty (Group.totalCommutingGraph InfiniteQuaternionGroup ≃g
      ((⊤ : SimpleGraph ℂ) ⊕g
        SimpleGraph.sigmaSum (fun _ : ℂ ↦ (⊤ : SimpleGraph (Fin 2)))).join
      (⊤ : SimpleGraph (Fin 2))) :=
  ⟨totalCommutingGraphIsoJoinComplex⟩

end InfiniteQuaternion

end Papers.arxiv_2410_10401

end
