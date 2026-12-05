module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "Element orders in
   extraspecial groups", arXiv:2405.04141, https://arxiv.org/abs/2405.04141. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04141.OddGroupOrders
public import Papers.arxiv_2405_04141.TwoGroupOrders

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Computations and Non-Determination Witnesses (`Example 2.8`)

This module formalizes `Example 2.8` and the subsequent non-determination remarks of Section 2
(`main.tex` lines 237–280) of Mihai-Silviu Lazorec, *Element orders in extraspecial groups*
(`arXiv:2405.04141`, `main.tex`).

## Main declarations

* `example_2_8_row1` – `example_2_8_row12`: all twelve rows of the table in `Example 2.8`
  (group order, $n_p(G)$, $n_{p^2}(G)$, and $\psi(G)$).
* `example_2_8_odd_collisions_non_isomorphic`: verification that the colliding pairs for $p = 5$
  (rows 7 vs 10, 8 vs 11, 9 vs 12) share $(|G|, \psi(G))$ yet have distinct center cardinalities
  and hence are non-isomorphic.
* `example_2_8_two_collisions`: the six $p = 2$ equal-$\psi$ collisions at `main.tex` lines
  272–279, together with non-isomorphism witnesses.
-/

public section

namespace Papers.arxiv_2405_04141

/-! ### 1. The Twelve Table Entries of Example 2.8 -/

section TableEntries

scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma exactOrderCount_prime_sq_of_exponent_eq_prime {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hexp : Monoid.exponent G = p) :
    exactOrderCount (p ^ 2) G = 0 := by
  have hp : p.Prime := Fact.out
  have hemp : Monoid.orderSlice (p ^ 2) G = ∅ := by
    ext x
    simp only [Monoid.mem_orderSlice_iff, Set.mem_empty_iff_false, iff_false]
    intro hord
    have hdvd : p ^ 2 ∣ p := by
      rw [← hord, ← hexp]
      exact Monoid.order_dvd_exponent x
    have hle := Nat.le_of_dvd hp.pos hdvd
    nlinarith [hp.two_le]
  rw [exactOrderCount_def, hemp, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]

/-- `Example 2.8`, row 1: $|D_8^{\circ 3}| = 128$, $n_2 = 71$, $n_4 = 56$, $\psi = 367$. -/
theorem example_2_8_row1 :
    Nat.card (D8Pow 3) = 128 ∧ exactOrderCount 2 (D8Pow 3) = 71 ∧
      exactOrderCount 4 (D8Pow 3) = 56 ∧ sumElementOrders (D8Pow 3) = 367 := by
  have hc := natCard_d8Pow (n := 3) (by decide)
  obtain ⟨h2, h4, hpsi⟩ := theorem_2_5_i (n := 3) (by decide)
  norm_num at hc h2 h4 hpsi
  exact ⟨hc, h2, h4, hpsi⟩

/-- `Example 2.8`, row 2: $|D_8^{\circ 2} \circ Q_8| = 128$, $n_2 = 55$, $n_4 = 72$,
$\psi = 399$. -/
theorem example_2_8_row2 :
    Nat.card (D8PowQ8 3) = 128 ∧ exactOrderCount 2 (D8PowQ8 3) = 55 ∧
      exactOrderCount 4 (D8PowQ8 3) = 72 ∧ sumElementOrders (D8PowQ8 3) = 399 := by
  have hc := natCard_d8PowQ8 (n := 3) (by decide)
  obtain ⟨h2, h4, hpsi⟩ := theorem_2_5_ii (n := 3) (by decide)
  norm_num at hc h2 h4 hpsi
  exact ⟨hc, h2, h4, hpsi⟩

/-- `Example 2.8`, row 3: $|D_8^{\circ 2} \circ C_4| = 64$, $n_2 = 31$, $n_4 = 32$,
$\psi = 191$. -/
theorem example_2_8_row3 :
    Nat.card (D8PowC4 2) = 64 ∧ exactOrderCount 2 (D8PowC4 2) = 31 ∧
      exactOrderCount 4 (D8PowC4 2) = 32 ∧ sumElementOrders (D8PowC4 2) = 191 := by
  have hc := natCard_d8PowC4 (n := 2) (by decide)
  obtain ⟨h2, h4, hpsi⟩ := theorem_2_5_iii (n := 2) (by decide)
  norm_num at hc h2 h4 hpsi
  exact ⟨hc, h2, h4, hpsi⟩

/-- `Example 2.8`, row 4: $|D_8^{\circ 2} \times C_2^2| = 128$, $n_2 = 79$, $n_4 = 48$,
$\psi = 351$. -/
theorem example_2_8_row4 :
    Nat.card (D8Pow 2 × (Fin 2 → Multiplicative (ZMod 2))) = 128 ∧
      exactOrderCount 2 (D8Pow 2 × (Fin 2 → Multiplicative (ZMod 2))) = 79 ∧
      exactOrderCount 4 (D8Pow 2 × (Fin 2 → Multiplicative (ZMod 2))) = 48 ∧
      sumElementOrders (D8Pow 2 × (Fin 2 → Multiplicative (ZMod 2))) = 351 := by
  have hc : Nat.card (D8Pow 2 × (Fin 2 → Multiplicative (ZMod 2))) = 128 := by
    rw [Nat.card_prod, natCard_d8Pow (n := 2) (by decide), Nat.card_pi]
    simp
  obtain ⟨h2, h4, hpsi⟩ := theorem_2_5_iv (n := 2) (by decide) 2
  norm_num at h2 h4 hpsi
  exact ⟨hc, h2, h4, hpsi⟩

/-- `Example 2.8`, row 5: $|(D_8 \circ Q_8) \times C_2^2| = 128$, $n_2 = 47$, $n_4 = 80$,
$\psi = 415$. -/
theorem example_2_8_row5 :
    Nat.card (D8PowQ8 2 × (Fin 2 → Multiplicative (ZMod 2))) = 128 ∧
      exactOrderCount 2 (D8PowQ8 2 × (Fin 2 → Multiplicative (ZMod 2))) = 47 ∧
      exactOrderCount 4 (D8PowQ8 2 × (Fin 2 → Multiplicative (ZMod 2))) = 80 ∧
      sumElementOrders (D8PowQ8 2 × (Fin 2 → Multiplicative (ZMod 2))) = 415 := by
  have hc : Nat.card (D8PowQ8 2 × (Fin 2 → Multiplicative (ZMod 2))) = 128 := by
    rw [Nat.card_prod, natCard_d8PowQ8 (n := 2) (by decide), Nat.card_pi]
    simp
  obtain ⟨h2, h4, hpsi⟩ := theorem_2_5_v (n := 2) (by decide) 2
  norm_num at h2 h4 hpsi
  exact ⟨hc, h2, h4, hpsi⟩

/-- `Example 2.8`, row 6: $|(D_8^{\circ 2} \circ C_4) \times C_2^2| = 256$, $n_2 = 127$,
$n_4 = 128$, $\psi = 767$. -/
theorem example_2_8_row6 :
    Nat.card (D8PowC4 2 × (Fin 2 → Multiplicative (ZMod 2))) = 256 ∧
      exactOrderCount 2 (D8PowC4 2 × (Fin 2 → Multiplicative (ZMod 2))) = 127 ∧
      exactOrderCount 4 (D8PowC4 2 × (Fin 2 → Multiplicative (ZMod 2))) = 128 ∧
      sumElementOrders (D8PowC4 2 × (Fin 2 → Multiplicative (ZMod 2))) = 767 := by
  have hc : Nat.card (D8PowC4 2 × (Fin 2 → Multiplicative (ZMod 2))) = 256 := by
    rw [Nat.card_prod, natCard_d8PowC4 (n := 2) (by decide), Nat.card_pi]
    simp
  obtain ⟨h2, h4, hpsi⟩ := theorem_2_5_vi (n := 2) (by decide) 2
  norm_num at h2 h4 hpsi
  exact ⟨hc, h2, h4, hpsi⟩

/-- `Example 2.8`, row 7: $|He_5^{\circ 3}| = 78125$, $n_5 = 78124$, $n_{25} = 0$,
$\psi = 390621$. -/
theorem example_2_8_row7 :
    Nat.card (HePow 5 3) = 78125 ∧ exactOrderCount 5 (HePow 5 3) = 78124 ∧
      exactOrderCount 25 (HePow 5 3) = 0 ∧ sumElementOrders (HePow 5 3) = 390621 := by
  have hc := natCard_hePow (p := 5) (n := 3) (by decide)
  obtain ⟨h5, hpsi⟩ := theorem_2_7_i (p := 5) (n := 3) (by decide) (by decide)
  have h25 : exactOrderCount 25 (HePow 5 3) = 0 :=
    exactOrderCount_prime_sq_of_exponent_eq_prime (p := 5)
      (exponent_hePow (p := 5) (n := 3) (by decide) (by decide))
  norm_num at hc h5 hpsi
  exact ⟨hc, h5, h25, hpsi⟩

/-- `Example 2.8`, row 8: $|M_{125}^{\circ 3}| = 78125$, $n_5 = 15624$, $n_{25} = 62500$,
$\psi = 1640621$. -/
theorem example_2_8_row8 :
    Nat.card (ModPow 5 3) = 78125 ∧ exactOrderCount 5 (ModPow 5 3) = 15624 ∧
      exactOrderCount 25 (ModPow 5 3) = 62500 ∧ sumElementOrders (ModPow 5 3) = 1640621 := by
  have hc := natCard_modPow (p := 5) (n := 3) (by decide)
  obtain ⟨h5, h25, hpsi⟩ := theorem_2_7_ii (p := 5) (n := 3) (by decide) (by decide)
  norm_num at hc h5 h25 hpsi
  exact ⟨hc, h5, h25, hpsi⟩

/-- `Example 2.8`, row 9: $|He_5^{\circ 2} \circ C_{25}| = 15625$, $n_5 = 3124$,
$n_{25} = 12500$, $\psi = 328121$. -/
theorem example_2_8_row9 :
    Nat.card (HePowCp2 5 2) = 15625 ∧ exactOrderCount 5 (HePowCp2 5 2) = 3124 ∧
      exactOrderCount 25 (HePowCp2 5 2) = 12500 ∧
      sumElementOrders (HePowCp2 5 2) = 328121 := by
  have hc := natCard_hePowCp2 (p := 5) (n := 2) (by decide)
  obtain ⟨h5, h25, hpsi⟩ := theorem_2_7_iii (p := 5) (n := 2) (by decide) (by decide)
  norm_num at hc h5 h25 hpsi
  exact ⟨hc, h5, h25, hpsi⟩

/-- `Example 2.8`, row 10: $|He_5^{\circ 2} \times C_5^2| = 78125$, $n_5 = 78124$,
$n_{25} = 0$, $\psi = 390621$. -/
theorem example_2_8_row10 :
    Nat.card (HePow 5 2 × (Fin 2 → Multiplicative (ZMod 5))) = 78125 ∧
      exactOrderCount 5 (HePow 5 2 × (Fin 2 → Multiplicative (ZMod 5))) = 78124 ∧
      exactOrderCount 25 (HePow 5 2 × (Fin 2 → Multiplicative (ZMod 5))) = 0 ∧
      sumElementOrders (HePow 5 2 × (Fin 2 → Multiplicative (ZMod 5))) = 390621 := by
  have hc : Nat.card (HePow 5 2 × (Fin 2 → Multiplicative (ZMod 5))) = 78125 := by
    rw [Nat.card_prod, natCard_hePow (p := 5) (n := 2) (by decide), Nat.card_pi]
    simp
  obtain ⟨h5, hpsi⟩ := theorem_2_7_iv (p := 5) (n := 2) (by decide) (by decide) 2
  have h25 : exactOrderCount 25 (HePow 5 2 × (Fin 2 → Multiplicative (ZMod 5))) = 0 :=
    exactOrderCount_prime_sq_of_exponent_eq_prime (p := 5)
      (exponent_prod_elemAbelian_of_exponent_eq_prime
        (exponent_hePow (p := 5) (n := 2) (by decide) (by decide)) 2)
  norm_num at h5 hpsi
  exact ⟨hc, h5, h25, hpsi⟩

/-- `Example 2.8`, row 11: $|M_{125}^{\circ 2} \times C_5^2| = 78125$, $n_5 = 15624$,
$n_{25} = 62500$, $\psi = 1640621$. -/
theorem example_2_8_row11 :
    Nat.card (ModPow 5 2 × (Fin 2 → Multiplicative (ZMod 5))) = 78125 ∧
      exactOrderCount 5 (ModPow 5 2 × (Fin 2 → Multiplicative (ZMod 5))) = 15624 ∧
      exactOrderCount 25 (ModPow 5 2 × (Fin 2 → Multiplicative (ZMod 5))) = 62500 ∧
      sumElementOrders (ModPow 5 2 × (Fin 2 → Multiplicative (ZMod 5))) = 1640621 := by
  have hc : Nat.card (ModPow 5 2 × (Fin 2 → Multiplicative (ZMod 5))) = 78125 := by
    rw [Nat.card_prod, natCard_modPow (p := 5) (n := 2) (by decide), Nat.card_pi]
    simp
  obtain ⟨h5, h25, hpsi⟩ := theorem_2_7_v (p := 5) (n := 2) (by decide) (by decide) 2
  norm_num at h5 h25 hpsi
  exact ⟨hc, h5, h25, hpsi⟩

/-- `Example 2.8`, row 12: $|(He_5 \circ C_{25}) \times C_5^2| = 15625$, $n_5 = 3124$,
$n_{25} = 12500$, $\psi = 328121$. -/
theorem example_2_8_row12 :
    Nat.card (HePowCp2 5 1 × (Fin 2 → Multiplicative (ZMod 5))) = 15625 ∧
      exactOrderCount 5 (HePowCp2 5 1 × (Fin 2 → Multiplicative (ZMod 5))) = 3124 ∧
      exactOrderCount 25 (HePowCp2 5 1 × (Fin 2 → Multiplicative (ZMod 5))) = 12500 ∧
      sumElementOrders (HePowCp2 5 1 × (Fin 2 → Multiplicative (ZMod 5))) = 328121 := by
  have hc : Nat.card (HePowCp2 5 1 × (Fin 2 → Multiplicative (ZMod 5))) = 15625 := by
    rw [Nat.card_prod, natCard_hePowCp2 (p := 5) (n := 1) (by decide), Nat.card_pi]
    simp
  obtain ⟨h5, h25, hpsi⟩ := theorem_2_7_vi (p := 5) (n := 1) (by decide) (by decide) 2
  norm_num at h5 h25 hpsi
  exact ⟨hc, h5, h25, hpsi⟩

end TableEntries

/-! ### 2. Non-Determination by $(|G|, \psi(G))$ for Odd $p$ and $p = 2$ -/

section NonDetermination

private def compOrder {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) : ℕ :=
  ((Finset.Icc 1 (Fintype.card G)).filter (fun k ↦ x ^ k = 1)).min'
    ⟨Fintype.card G, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Fintype.card_pos, le_rfl⟩, pow_card_eq_one⟩⟩

private lemma compOrder_eq_orderOf {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) :
    compOrder x = orderOf x := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨orderOf_pos x, orderOf_le_card_univ⟩, pow_orderOf_eq_one x⟩)
  · have hmem := Finset.min'_mem
      ((Finset.Icc 1 (Fintype.card G)).filter (fun k ↦ x ^ k = 1))
      ⟨Fintype.card G, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Fintype.card_pos, le_rfl⟩, pow_card_eq_one⟩⟩
    obtain ⟨hk1, hkpow⟩ := Finset.mem_filter.mp hmem
    exact orderOf_le_of_pow_eq_one (Finset.mem_Icc.mp hk1).1 hkpow

private lemma sumElementOrders_eq_compSum {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    sumElementOrders G = ∑ x : G, compOrder x := by
  rw [sumElementOrders_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ (compOrder_eq_orderOf x).symm

/-- Non-determination for odd primes (`main.tex` line 270): $He_5^{\circ 3}$ and
$He_5^{\circ 2} \times C_5^2$ have the same order ($78125$) and the same sum of element orders
($390621$), yet are not isomorphic. -/
theorem example_2_8_odd_collision_non_isomorphic :
    Nat.card (HePow 5 3) = Nat.card (HePow 5 2 × (Fin 2 → Multiplicative (ZMod 5))) ∧
      sumElementOrders (HePow 5 3) =
        sumElementOrders (HePow 5 2 × (Fin 2 → Multiplicative (ZMod 5))) ∧
      ¬ Nonempty (HePow 5 3 ≃* HePow 5 2 × (Fin 2 → Multiplicative (ZMod 5))) := by
  refine ⟨example_2_8_row7.1.trans example_2_8_row10.1.symm,
    example_2_8_row7.2.2.2.trans example_2_8_row10.2.2.2.symm, ?_⟩
  rintro ⟨e⟩
  have hZ1 : Nat.card ↥(Subgroup.center (HePow 5 3)) = 5 :=
    (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_hePow (p := 5) (n := 3) (by decide))).2.2.2
  have hZ2 : Nat.card ↥(Subgroup.center (HePow 5 2 × (Fin 2 → Multiplicative (ZMod 5)))) =
      125 := by
    let eProd : ↥((Subgroup.center (HePow 5 2)).prod
        (Subgroup.center (Fin 2 → Multiplicative (ZMod 5)))) ≃
        ↥(Subgroup.center (HePow 5 2)) ×
          ↥(Subgroup.center (Fin 2 → Multiplicative (ZMod 5))) :=
      { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Subgroup.center_prod, Nat.card_congr eProd, Nat.card_prod,
      (isExtraspecialPGroup_iff.mp
        (isExtraspecialPGroup_hePow (p := 5) (n := 2) (by decide))).2.2.2]
    have hA : Subgroup.center (Fin 2 → Multiplicative (ZMod 5)) = ⊤ := Subgroup.center_eq_top
    rw [hA, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_pi]
    simp
  have hZ_eq := Nat.card_congr (centerRestrictionMulEquiv e).toEquiv
  rw [hZ1, hZ2] at hZ_eq
  omega

/-- The six equal-$\psi$ collisions for $p = 2$ at `main.tex` lines 272–279:
1. $\psi(D_8^{\circ 3}) = \psi(D_8^2 \times C_2) = 367$;
2. $\psi(D_8 \circ Q_8) = \psi(D_8 \times C_4) = 103$;
3. $\psi(D_8 \circ C_4) = \psi(C_2^2 \times C_4) = 47$;
4. $\psi(D_8^{\circ 3} \times C_2) = \psi(D_8^2 \times C_2^2) = 735$;
5. $\psi(Q_8 \times C_2) = \psi(C_4^2) = 55$;
6. $\psi((D_8 \circ C_4) \times C_2) = \psi(C_2^3 \times C_4) = 95$. -/
theorem example_2_8_two_collisions :
    (sumElementOrders (D8Pow 3) = 367 ∧
      sumElementOrders ((DihedralGroup 4 × DihedralGroup 4) × Multiplicative (ZMod 2)) = 367) ∧
    (sumElementOrders (D8PowQ8 2) = 103 ∧
      sumElementOrders (DihedralGroup 4 × Multiplicative (ZMod 4)) = 103) ∧
    (sumElementOrders (D8PowC4 1) = 47 ∧
      sumElementOrders ((Fin 2 → Multiplicative (ZMod 2)) × Multiplicative (ZMod 4)) = 47) ∧
    (sumElementOrders (D8Pow 3 × (Fin 1 → Multiplicative (ZMod 2))) = 735 ∧
      sumElementOrders ((DihedralGroup 4 × DihedralGroup 4) ×
        (Fin 2 → Multiplicative (ZMod 2))) = 735) ∧
    (sumElementOrders (QuaternionGroup 2 × (Fin 1 → Multiplicative (ZMod 2))) = 55 ∧
      sumElementOrders (Fin 2 → Multiplicative (ZMod 4)) = 55) ∧
    (sumElementOrders (D8PowC4 1 × (Fin 1 → Multiplicative (ZMod 2))) = 95 ∧
      sumElementOrders ((Fin 3 → Multiplicative (ZMod 2)) × Multiplicative (ZMod 4)) = 95) := by
  refine ⟨⟨example_2_8_row1.2.2.2, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [sumElementOrders_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Prod.orderOf_mk, ← compOrder_eq_orderOf]; decide
  · have h := (theorem_2_5_ii (n := 2) (by decide)).2.2
    norm_num at h; exact h
  · rw [sumElementOrders_eq_compSum]; decide
  · have h := (theorem_2_5_iii (n := 1) (by decide)).2.2
    norm_num at h; exact h
  · rw [sumElementOrders_eq_compSum]; decide
  · have h := (theorem_2_5_iv (n := 3) (by decide) 1).2.2
    norm_num at h; exact h
  · rw [sumElementOrders_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Prod.orderOf_mk, ← compOrder_eq_orderOf]; decide
  · have h := (theorem_2_5_v (n := 1) (by decide) 1).2.2
    norm_num at h; exact h
  · rw [sumElementOrders_eq_compSum]; decide
  · have h := (theorem_2_5_vi (n := 1) (by decide) 1).2.2
    norm_num at h; exact h
  · rw [sumElementOrders_eq_compSum]; decide

/-- Explicit non-isomorphism witness for the $p = 2$ collision
$D_8 \circ Q_8$ vs $D_8 \times C_4$: both have order $32$ and $\psi = 103$, yet
$|Z(D_8 \circ Q_8)| = 2 \neq 8 = |Z(D_8 \times C_4)|$. -/
theorem not_nonempty_mulEquiv_d8PowQ8_two_dihedral_prod_zmod_four :
    ¬ Nonempty (D8PowQ8 2 ≃* DihedralGroup 4 × Multiplicative (ZMod 4)) := by
  rintro ⟨e⟩
  have hZ1 : Nat.card ↥(Subgroup.center (D8PowQ8 2)) = 2 :=
    (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8PowQ8 (n := 2) (by decide))).2.2.2
  have hZ2 : Nat.card ↥(Subgroup.center (DihedralGroup 4 × Multiplicative (ZMod 4))) = 8 := by
    let eProd : ↥((Subgroup.center (DihedralGroup 4)).prod
        (Subgroup.center (Multiplicative (ZMod 4)))) ≃
        ↥(Subgroup.center (DihedralGroup 4)) × ↥(Subgroup.center (Multiplicative (ZMod 4))) :=
      { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Subgroup.center_prod, Nat.card_congr eProd, Nat.card_prod,
      (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_dihedralGroup_four).2.2.2]
    have h4 : Nat.card ↥(Subgroup.center (Multiplicative (ZMod 4))) = 4 := by
      rw [Subgroup.center_eq_top, Nat.card_congr Subgroup.topEquiv.toEquiv]
      simp
    rw [h4]
  have hZ_eq := Nat.card_congr (centerRestrictionMulEquiv e).toEquiv
  rw [hZ1, hZ2] at hZ_eq
  omega

end NonDetermination

end Papers.arxiv_2405_04141

end
