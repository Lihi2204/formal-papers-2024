module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Long, Yifan Yang, "Hodge numbers of
   hypergeometric data", arXiv:2404.02834v1, https://arxiv.org/abs/2404.02834v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2404_02834.Defs
public import Papers.arxiv_2404_02834.SubconePoly
public import Papers.arxiv_2404_02834.SubconeSeries
public import Papers.arxiv_2404_02834.ZigZag
public import Papers.arxiv_2404_02834.ZigZagWeights

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import TauCeti.Data.Rat.NumDenDvd

/-!
# Generating Function Proof of the Hypergeometric Hodge Multiplicity Formula

This module formalizes Sections 5.5–5.6 of Ling Long and Yifan Yang, *Hodge numbers of
hypergeometric data* (`arXiv:2404.02834`), completing the independent generating-function proof
of the main theorem identifying the polyhedral Hodge multiplicities `hodgeMult γ k` with the
zig-zag Hodge counts `zigZagHodgeCount γ.p γ.q k`:

- **Hodge polynomial (`eq: Hodge polynomial`)**: `hodgePoly` (`f(x)`), `hodgePoly_eq_SMinus`,
  `coneGenSeries_mul_one_sub_pow`, and `coeff_hodgePoly_eq_hodgeMult`.
- **Zig-zag equivalence (`eq: Hodge polynomial 1`, `eq: w(t) 1`) and Proof 2 of `thm:main`**:
  `sTSet`, `hodgePoly_eq_sum_sT`, `hodgePoly_eq_sum_zigZagHodgeMultiset`,
  `hodgeMult_eq_zigZagHodgeCount_proof2`, and `fracWeightInt_eq_card_SPlus_SMinus`.

The upstream subcone series, inclusion–exclusion, denominator lemma, and simplicial subcone
polynomial identity are imported from `SubconeSeries` and `SubconePoly`.

## Source correspondence

- `Hodge-arxiv.tex` (Section 5, lines 922–1077):
  - `eq: Hodge polynomial`: `hodgePoly`, `hodgePoly_eq_SMinus`, `coeff_hodgePoly_eq_hodgeMult`.
  - `eq: Hodge polynomial 1`, `eq: w(t) 1`: `sTSet`, `hodgePoly_eq_sum_sT`,
    `hodgeMult_eq_zigZagHodgeCount_proof2`, `fracWeightInt_eq_card_SPlus_SMinus`.

## Formalization notes

Note that line 1043 of `Hodge-arxiv.tex` prints the minor
typographical exponent `(x - 1)^j` inside the derivation of `eq: Hodge polynomial 1` where
`(x - 1)^{j - 1}` is intended (consistent with lines 1040 and 1044), and Example 5
(`[5, 2, -6, -1]`) uses 1-based indexing with `S_+ = {1, 2}` and `S_- = {3, 4}`.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_02834

/-! ### 5. Hodge Polynomial (`eq: Hodge polynomial`) -/

/-- The Hodge polynomial
`f(x) = ∑_{k=0}^{r-1} (-1)^{r-1-k} ∑_{T ⊂ S_+, |T|=k} f(x; T ∪ S_-) (1 - x)^{r-1-k}`. -/
noncomputable def hodgePoly (γ : GammaVec) : Polynomial ℤ :=
  ∑ k ∈ Finset.range γ.r, (-1 : Polynomial ℤ) ^ (γ.r - 1 - k) *
    ∑ T ∈ (indexSPlus γ).powersetCard k,
      subconePoly γ (T ∪ indexSMinus γ) * (1 - Polynomial.X) ^ (γ.r - 1 - k)

/-- Definitional unfolding of `hodgePoly`. -/
theorem hodgePoly_def (γ : GammaVec) :
    hodgePoly γ = ∑ k ∈ Finset.range γ.r, (-1 : Polynomial ℤ) ^ (γ.r - 1 - k) *
      ∑ T ∈ (indexSPlus γ).powersetCard k,
        subconePoly γ (T ∪ indexSMinus γ) * (1 - Polynomial.X) ^ (γ.r - 1 - k) := by rfl

private theorem coneGenSeries_mul_one_sub_pow_aux (γ : GammaVec) (n : ℕ)
    (S inc_const : Finset (Fin (γ.dim + 1)))
    (hdisj : Disjoint S inc_const) (hcard_const : inc_const.card = γ.dim + 1 - n)
    (hn_lt : n ≤ γ.dim)
    (hcone : coneGenSeries γ = ∑ k ∈ Finset.range n, (-1 : PowerSeries ℤ) ^ (n - 1 - k) *
      ∑ T ∈ S.powersetCard k, subconeGenSeries γ (T ∪ inc_const)) :
    (1 - PowerSeries.X : PowerSeries ℤ) ^ γ.dim * coneGenSeries γ =
      ((∑ k ∈ Finset.range n, (-1 : Polynomial ℤ) ^ (n - 1 - k) *
        ∑ T ∈ S.powersetCard k,
          subconePoly γ (T ∪ inc_const) * (1 - Polynomial.X) ^ (n - 1 - k) : Polynomial ℤ) :
        PowerSeries ℤ) := by
  rw [hcone, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  have hpow_dim : k + (γ.dim + 1 - n) + (n - 1 - k) = γ.dim := by omega
  have hcomm : (1 - PowerSeries.X : PowerSeries ℤ) ^ γ.dim *
      ((-1 : PowerSeries ℤ) ^ (n - 1 - k) *
        ∑ T ∈ S.powersetCard k, subconeGenSeries γ (T ∪ inc_const)) =
      (-1 : PowerSeries ℤ) ^ (n - 1 - k) *
        ∑ T ∈ S.powersetCard k,
          ((1 - PowerSeries.X : PowerSeries ℤ) ^ (k + (γ.dim + 1 - n)) *
            subconeGenSeries γ (T ∪ inc_const)) *
            (1 - PowerSeries.X : PowerSeries ℤ) ^ (n - 1 - k) := by
    have hpow_eq : (1 - PowerSeries.X : PowerSeries ℤ) ^ γ.dim =
        (1 - PowerSeries.X : PowerSeries ℤ) ^ (k + (γ.dim + 1 - n) + (n - 1 - k)) := by
      rw [hpow_dim]
    rw [hpow_eq]; simp only [pow_add, Finset.mul_sum]; ring_nf
  rw [hcomm, map_mul, map_pow, map_neg, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTk : T.card = k := (Finset.mem_powersetCard.mp hT).2
  have hdisjT : Disjoint T inc_const := hdisj.mono_left (Finset.mem_powersetCard.mp hT).1
  have hcard : (T ∪ inc_const).card = k + (γ.dim + 1 - n) := by
    rw [Finset.card_union_of_disjoint hdisjT, hTk, hcard_const]
  have hne : T ∪ inc_const ≠ Finset.univ := fun heq ↦ by
    have hsub := congrArg Finset.card heq
    rw [hcard, Finset.card_univ, Fintype.card_fin] at hsub; omega
  rw [← hcard, subconeGenSeries_mul_one_sub_pow γ hne, map_mul, map_pow, map_sub, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X]

/-- Generating function identity `(1 - x)^n g(x) = f(x)` (`eq: Hodge polynomial`). -/
theorem coneGenSeries_mul_one_sub_pow (γ : GammaVec) :
    (1 - PowerSeries.X : PowerSeries ℤ) ^ γ.dim * coneGenSeries γ =
      (hodgePoly γ : PowerSeries ℤ) :=
  coneGenSeries_mul_one_sub_pow_aux γ γ.r (indexSPlus γ) (indexSMinus γ)
    (disjoint_indexSPlus_indexSMinus γ)
    (by rw [card_indexSMinus, γ.dim_def]; have := γ.hs; omega) γ.r_le_dim
    (coneGenSeries_eq_sum_SPlus γ)

/-- Symmetric `S_-` formula for `hodgePoly` (`eq: Hodge polynomial`). -/
theorem hodgePoly_eq_SMinus (γ : GammaVec) :
    hodgePoly γ =
      ∑ k ∈ Finset.range γ.s, (-1 : Polynomial ℤ) ^ (γ.s - 1 - k) *
        ∑ T ∈ (indexSMinus γ).powersetCard k,
          subconePoly γ (indexSPlus γ ∪ T) * (1 - Polynomial.X) ^ (γ.s - 1 - k) := by
  apply Polynomial.coe_injective (R := ℤ)
  rw [← coneGenSeries_mul_one_sub_pow γ]
  have hS := coneGenSeries_mul_one_sub_pow_aux γ γ.s (indexSMinus γ) (indexSPlus γ)
    (disjoint_indexSPlus_indexSMinus γ).symm
    (by rw [card_indexSPlus, γ.dim_def]; have := γ.hr; omega) γ.s_le_dim
    (by
      rw [coneGenSeries_eq_sum_SMinus γ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun T _ ↦ ?_; rw [Finset.union_comm])
  rw [hS]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1; refine Finset.sum_congr rfl fun T _ ↦ ?_; rw [Finset.union_comm]

/-- The `k`-th coefficient of `hodgePoly γ` equals `hodgeMult γ k`. -/
theorem coeff_hodgePoly_eq_hodgeMult (γ : GammaVec) (k : ℕ) :
    (hodgePoly γ).coeff k = hodgeMult γ k := by
  rw [← Polynomial.coeff_coe, ← coneGenSeries_mul_one_sub_pow γ,
    show (1 - PowerSeries.X : PowerSeries ℤ) = 1 + (-PowerSeries.X) by ring,
    add_pow (1 : PowerSeries ℤ) (-PowerSeries.X) γ.dim, Finset.sum_mul, map_sum, hodgeMult_def]
  have hterm : ∀ i ∈ Finset.range (γ.dim + 1),
      PowerSeries.coeff k
        ((1 : PowerSeries ℤ) ^ (γ.dim - i) * (-PowerSeries.X) ^ i *
          (γ.dim.choose i : PowerSeries ℤ) * coneGenSeries γ) =
      (-1 : ℤ) ^ i * (γ.dim.choose i : ℤ) *
        (if i ≤ k then (coneWeightCount γ (k - i) : ℤ) else 0) := fun i _ ↦ by
    have hpow : (1 : PowerSeries ℤ) ^ (γ.dim - i) * (-PowerSeries.X) ^ i *
        (γ.dim.choose i : PowerSeries ℤ) * coneGenSeries γ =
        PowerSeries.C ((-1 : ℤ) ^ i * (γ.dim.choose i : ℤ)) *
          (PowerSeries.X ^ i * coneGenSeries γ) := by
      rw [one_pow, one_mul, neg_pow, map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [hpow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp [coeff_coneGenSeries]
  have hflip :
      (∑ i ∈ Finset.range (γ.dim + 1), PowerSeries.coeff k
        ((1 : PowerSeries ℤ) ^ i * (-PowerSeries.X) ^ (γ.dim - i) *
          (γ.dim.choose i : PowerSeries ℤ) * coneGenSeries γ)) =
      ∑ i ∈ Finset.range (γ.dim + 1), PowerSeries.coeff k
        ((1 : PowerSeries ℤ) ^ (γ.dim - i) * (-PowerSeries.X) ^ i *
          (γ.dim.choose i : PowerSeries ℤ) * coneGenSeries γ) := by
    rw [← Finset.sum_range_reflect (fun i ↦ PowerSeries.coeff k
      ((1 : PowerSeries ℤ) ^ (γ.dim - i) * (-PowerSeries.X) ^ i *
        (γ.dim.choose i : PowerSeries ℤ) * coneGenSeries γ)) (γ.dim + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ γ.dim := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show γ.dim + 1 - 1 - i = γ.dim - i by omega, Nat.sub_sub_self hi_le,
      Nat.choose_symm hi_le]
  rw [hflip]; exact Finset.sum_congr rfl hterm

/-! ### 6. Zig-Zag Equivalence (`eq: Hodge polynomial 1`, `eq: w(t) 1`) and Proof 2 -/

/-- The finite set `sT` of distinct fractions in `(alphaMultiset γ.p)`. -/
def sTSet (γ : GammaVec) : Finset ℚ := (alphaMultiset γ.p).toFinset

/-- Definitional unfolding of `sTSet`. -/
theorem sTSet_def (γ : GammaVec) : sTSet γ = (alphaMultiset γ.p).toFinset := by rfl

/-- Membership characterization of `sTSet`. -/
theorem mem_sTSet_iff (γ : GammaVec) (t : ℚ) :
    t ∈ sTSet γ ↔ 0 < t ∧ t ≤ 1 ∧ ∃ j : Fin γ.r, ∃ m : ℤ, (γ.p j : ℚ) * t = (m : ℚ) := by
  rw [sTSet_def, Multiset.mem_toFinset, mem_alphaMultiset]
  constructor
  · rintro ⟨j, hj⟩
    have hioc := mem_Ioc_of_mem_unitFractions hj
    rw [mem_unitFractions_iff_exists_int (γ.hp_pos j) hioc.1 hioc.2] at hj
    obtain ⟨m, hm⟩ := hj
    exact ⟨hioc.1, hioc.2, j, m, by simpa [mul_comm] using hm⟩
  · rintro ⟨ht0, ht1, j, m, hm⟩
    exact ⟨j, (mem_unitFractions_iff_exists_int (γ.hp_pos j) ht0 ht1).mpr
      ⟨m, by simpa [mul_comm] using hm⟩⟩

private theorem subconeDenom_union_SMinus_dvd_iff (γ : GammaVec) (T : Finset (Fin (γ.dim + 1)))
    (t : ℚ) :
    t.den ∣ subconeDenom γ (T ∪ indexSMinus γ) ↔
      indexSPlus γ \ T ⊆ (indexSPlus γ).filter fun i ↦
        (coeffWeight γ i : ℤ) % (t.den : ℤ) = 0 := by
  have hsdiff : Finset.univ \ (T ∪ indexSMinus γ) = indexSPlus γ \ T := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
    exact ⟨fun ⟨hiT, hiM⟩ ↦ ⟨(Finset.mem_union.mp
        (by simp : i ∈ indexSPlus γ ∪ indexSMinus γ)).resolve_right hiM, hiT⟩,
      fun ⟨hiP, hiT⟩ ↦ ⟨hiT, Finset.disjoint_left.mp (disjoint_indexSPlus_indexSMinus γ) hiP⟩⟩
  rw [subconeDenom_def, hsdiff, Finset.dvd_gcd_iff]
  constructor
  · intro hdvd i hi
    have hiP : i ∈ indexSPlus γ := (Finset.mem_sdiff.mp hi).1
    exact Finset.mem_filter.mpr ⟨hiP,
      Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mpr (hdvd i hi))⟩
  · intro hsub i hi
    exact Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero (Finset.mem_filter.mp (hsub hi)).2)

/-- Alternative expression for `hodgePoly` (`eq: Hodge polynomial 1`). -/
theorem hodgePoly_eq_sum_sT (γ : GammaVec) :
    hodgePoly γ = ∑ t ∈ sTSet γ,
      Polynomial.X ^ (fracWeightInt γ.p γ.q t).toNat *
        ∑ j ∈ Finset.range ((alphaMultiset γ.p).count t), Polynomial.X ^ j := by
  let P_frac (t : ℚ) : Finset (Fin (γ.dim + 1)) :=
    (indexSPlus γ).filter fun i ↦ (coeffWeight γ i : ℤ) % (t.den : ℤ) = 0
  have hsubPoly_eq : ∀ k ∈ Finset.range γ.r, ∀ T ∈ (indexSPlus γ).powersetCard k,
      subconePoly γ (T ∪ indexSMinus γ) =
        ∑ t ∈ sTSet γ,
          (if t.den ∣ subconeDenom γ (T ∪ indexSMinus γ) then
            (Polynomial.X : Polynomial ℤ) ^ (fracWeightInt γ.p γ.q t).toNat
          else 0) := by
    intro k hk T hT
    have hT_sub : T ⊆ indexSPlus γ := (Finset.mem_powersetCard.mp hT).1
    have hT_ne : T ∪ indexSMinus γ ≠ Finset.univ := fun heq ↦ by
      have hsub := congrArg Finset.card heq
      have hdisj := (disjoint_indexSPlus_indexSMinus γ).mono_left hT_sub
      rw [Finset.card_union_of_disjoint hdisj, (Finset.mem_powersetCard.mp hT).2,
        card_indexSMinus, Finset.card_univ, Fintype.card_fin, γ.dim_def] at hsub
      have := Finset.mem_range.mp hk; have := γ.hs; omega
    have hT_ssub : T ⊂ indexSPlus γ := Finset.ssubset_iff_subset_ne.mpr ⟨hT_sub, fun heq ↦ by
      have := congrArg Finset.card heq
      rw [(Finset.mem_powersetCard.mp hT).2, card_indexSPlus] at this
      exact (Finset.mem_range.mp hk).ne this⟩
    rw [subconePoly_eq_sum_Icc γ hT_ne]
    set d := subconeDenom γ (T ∪ indexSMinus γ)
    have hd_pos : 0 < d := subconeDenom_pos γ hT_ne
    have hmaps : ∀ c ∈ Finset.Icc 1 d, ((c : ℚ) / (d : ℚ)) ∈ sTSet γ := fun c hc ↦ by
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
      have hcd : c ≤ d := (Finset.mem_Icc.mp hc).2
      have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
      have ht0 : (0 : ℚ) < (c : ℚ) / (d : ℚ) := div_pos (Nat.cast_pos.mpr hc1) hdQ
      have ht1 : (c : ℚ) / (d : ℚ) ≤ 1 := (div_le_one hdQ).mpr (Nat.cast_le.mpr hcd)
      obtain ⟨j, hj⟩ := Finset.sdiff_nonempty.mpr
        (fun hsub ↦ hT_ssub.ne (Finset.Subset.antisymm hT_sub hsub))
      have hjP : j ∈ indexSPlus γ := (Finset.mem_sdiff.mp hj).1
      have hjT : j ∉ T := (Finset.mem_sdiff.mp hj).2
      have hj_not : j ∉ T ∪ indexSMinus γ := fun hmem ↦
        (Finset.mem_union.mp hmem).elim hjT
          fun hm ↦ Finset.disjoint_left.mp (disjoint_indexSPlus_indexSMinus γ) hjP hm
      obtain ⟨m, hm⟩ := subconeDenom_dvd_coeffWeight γ hj_not
      have hi_mem : ∃ i : Fin γ.r, γ.p i = coeffWeight γ j := by
        have hjr := (mem_indexSPlus_iff γ j).mp hjP
        by_cases hj0 : j.1 = 0
        · exact ⟨⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩, by rw [coeffWeight_def]; simp [hj0]⟩
        · exact ⟨⟨j.1 - 1, by omega⟩, by rw [coeffWeight_def]; simp [hj0, hjr]⟩
      obtain ⟨i, hi⟩ := hi_mem
      refine (mem_sTSet_iff γ _).mpr ⟨ht0, ht1, i, (c : ℤ) * (m : ℤ), ?_⟩
      rw [hi, hm]
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      push_cast; field_simp; ring
    have hfib : (∑ c ∈ Finset.Icc 1 d,
          (Polynomial.X : Polynomial ℤ) ^ (fracWeightInt γ.p γ.q ((c : ℚ) / (d : ℚ))).toNat) =
        ∑ t ∈ sTSet γ,
          ∑ c ∈ (Finset.Icc 1 d).filter (fun c : ℕ ↦ ((c : ℚ) / (d : ℚ)) = t),
            (Polynomial.X : Polynomial ℤ) ^ (fracWeightInt γ.p γ.q t).toNat := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : ℕ ↦ (c : ℚ) / (d : ℚ)) hmaps]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun c hc ↦ ?_
      rw [(Finset.mem_filter.mp hc).2]
    rw [hfib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_ioc := mem_Ioc_of_mem_alphaMultiset (Multiset.mem_toFinset.mp ht)
    by_cases hdvd : t.den ∣ d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdvd h]
      obtain ⟨k_int, hk_eq⟩ := (Rat.den_dvd_iff_exists_eq_intCast_div hd_pos.ne').mp hdvd
      have hk_pos : 0 < k_int := by
        have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
        exact_mod_cast (show (0 : ℚ) < (k_int : ℚ) by
          have : t * (d : ℚ) = (k_int : ℚ) := by rw [hk_eq]; field_simp [hdQ.ne']
          rw [← this]; exact mul_pos ht_ioc.1 hdQ)
      have hk_le : k_int ≤ (d : ℤ) := by
        have hdQ : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd_pos
        exact_mod_cast (show (k_int : ℚ) ≤ (d : ℚ) by
          have : t * (d : ℚ) = (k_int : ℚ) := by rw [hk_eq]; field_simp [hdQ.ne']
          rw [← this]; exact mul_le_of_le_one_left hdQ.le ht_ioc.2)
      have huniq_c : (Finset.Icc 1 d).filter (fun c : ℕ ↦ ((c : ℚ) / (d : ℚ)) = t) =
          ({k_int.toNat} : Finset ℕ) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
        constructor
        · rintro ⟨_, hct⟩
          have hq : (c : ℚ) = (k_int : ℚ) := by
            have := congrArg (· * (d : ℚ)) (hct.trans hk_eq)
            simpa [hd_ne] using this
          have hcZ : (c : ℤ) = k_int := by exact_mod_cast hq
          omega
        · rintro rfl
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have hcast : ((k_int.toNat : ℕ) : ℚ) = (k_int : ℚ) := by
            exact_mod_cast Int.toNat_of_nonneg hk_pos.le
          rw [hk_eq, hcast]
      rw [huniq_c, Finset.sum_singleton]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      exfalso; apply hdvd
      have hct := (Finset.mem_filter.mp hc).2
      exact (Rat.den_dvd_iff_exists_eq_intCast_div hd_pos.ne').mpr ⟨(c : ℤ), hct.symm⟩
  have hswap : hodgePoly γ =
      ∑ t ∈ sTSet γ, (Polynomial.X : Polynomial ℤ) ^ (fracWeightInt γ.p γ.q t).toNat *
        ∑ k ∈ Finset.range γ.r, ∑ T ∈ (indexSPlus γ).powersetCard k,
          (if t.den ∣ subconeDenom γ (T ∪ indexSMinus γ) then
            (Polynomial.X - 1 : Polynomial ℤ) ^ (γ.r - 1 - k) else 0) := by
    rw [hodgePoly_def]
    calc ∑ k ∈ Finset.range γ.r, (-1 : Polynomial ℤ) ^ (γ.r - 1 - k) *
          ∑ T ∈ (indexSPlus γ).powersetCard k,
            subconePoly γ (T ∪ indexSMinus γ) * (1 - Polynomial.X) ^ (γ.r - 1 - k)
        = ∑ k ∈ Finset.range γ.r, ∑ T ∈ (indexSPlus γ).powersetCard k,
            (∑ t ∈ sTSet γ,
              (if t.den ∣ subconeDenom γ (T ∪ indexSMinus γ) then
                (Polynomial.X : Polynomial ℤ) ^ (fracWeightInt γ.p γ.q t).toNat else 0)) *
              (Polynomial.X - 1 : Polynomial ℤ) ^ (γ.r - 1 - k) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T hT ↦ ?_
          rw [hsubPoly_eq k hk T hT]
          have hsign : (-1 : Polynomial ℤ) ^ (γ.r - 1 - k) *
              (1 - Polynomial.X) ^ (γ.r - 1 - k) =
              (Polynomial.X - 1 : Polynomial ℤ) ^ (γ.r - 1 - k) := by
            rw [← mul_pow]; ring_nf
          rw [← mul_assoc, mul_comm _ (∑ t ∈ sTSet γ, _), mul_assoc, hsign]
      _ = ∑ k ∈ Finset.range γ.r, ∑ T ∈ (indexSPlus γ).powersetCard k, ∑ t ∈ sTSet γ,
            (Polynomial.X : Polynomial ℤ) ^ (fracWeightInt γ.p γ.q t).toNat *
              (if t.den ∣ subconeDenom γ (T ∪ indexSMinus γ) then
                (Polynomial.X - 1 : Polynomial ℤ) ^ (γ.r - 1 - k) else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> ring
      _ = ∑ t ∈ sTSet γ, ∑ k ∈ Finset.range γ.r, ∑ T ∈ (indexSPlus γ).powersetCard k,
            (Polynomial.X : Polynomial ℤ) ^ (fracWeightInt γ.p γ.q t).toNat *
              (if t.den ∣ subconeDenom γ (T ∪ indexSMinus γ) then
                (Polynomial.X - 1 : Polynomial ℤ) ^ (γ.r - 1 - k) else 0) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun t _ ↦ by simp_rw [← Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  congr 1
  have ht_ioc := mem_Ioc_of_mem_alphaMultiset (Multiset.mem_toFinset.mp ht)
  have hmem_iff : ∀ n : ℕ, 0 < n →
      (t ∈ unitFractions n ↔ (n : ℤ) % (t.den : ℤ) = 0) := fun n hn ↦ by
    have hdvd_eq : (t.den : ℤ) ∣ (n : ℤ) ↔ ∃ m : ℤ, t * (n : ℚ) = (m : ℚ) := by
      simpa using Rat.den_dvd_iff_exists_mul_intCast_eq t (n : ℤ)
    rw [mem_unitFractions_iff_exists_int hn ht_ioc.1 ht_ioc.2, ← hdvd_eq]
    exact ⟨fun hd ↦ Int.emod_eq_zero_of_dvd hd, fun hm ↦ Int.dvd_of_emod_eq_zero hm⟩
  have hcount_eq : (alphaMultiset γ.p).count t = (P_frac t).card := by
    have hbij : (∑ i : Fin γ.r, (unitFractions (γ.p i)).count t) = (P_frac t).card := by
      dsimp only [P_frac]; rw [Finset.card_filter]
      refine sum_indexSPlus_eq γ
        (fun j ↦ if (coeffWeight γ j : ℤ) % (t.den : ℤ) = 0 then 1 else 0)
        (fun i ↦ (unitFractions (γ.p i)).count t) ?_ ?_
      · rw [count_unitFractions_eq_ite,
          show coeffWeight γ 0 = γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ by
            simp [coeffWeight_def]]
        by_cases hmem : t ∈ unitFractions (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩)
        · have hmod := (hmem_iff _ (γ.hp_pos ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩)).mp hmem
          simp [hmem, hmod]
        · have hmod : ¬ (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ : ℤ) % (t.den : ℤ) = 0 :=
            fun h ↦ hmem ((hmem_iff _ (γ.hp_pos ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩)).mpr h)
          simp [hmem, hmod]
      · intro i hi
        rw [coeffWeight_SPlus_succ i hi, count_unitFractions_eq_ite]
        by_cases hmem : t ∈ unitFractions (γ.p i)
        · have hmod := (hmem_iff _ (γ.hp_pos i)).mp hmem; simp [hmem, hmod]
        · have hmod : ¬ (γ.p i : ℤ) % (t.den : ℤ) = 0 :=
            fun h ↦ hmem ((hmem_iff _ (γ.hp_pos i)).mpr h)
          simp [hmem, hmod]
    rw [alphaMultiset_def, ← hbij]
    clear * -
    induction (Finset.univ : Finset (Fin γ.r)) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => simp [Finset.sum_insert hi, ih]
  rw [hcount_eq]
  have hinner_rewrite :
      (∑ k ∈ Finset.range γ.r, ∑ T ∈ (indexSPlus γ).powersetCard k,
        (if t.den ∣ subconeDenom γ (T ∪ indexSMinus γ) then
          (Polynomial.X - 1 : Polynomial ℤ) ^ (γ.r - 1 - k) else 0)) =
      ∑ T' ∈ (P_frac t).powerset.erase ∅, (Polynomial.X - 1 : Polynomial ℤ) ^ (T'.card - 1) := by
    have hdisj : ((Finset.range γ.r : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (indexSPlus γ).powersetCard := fun _ _ _ _ hab ↦
      Finset.disjoint_powersetCard_of_ne hab _ _
    have hstep1 :
        (∑ k ∈ Finset.range γ.r, ∑ T ∈ (indexSPlus γ).powersetCard k,
          (if t.den ∣ subconeDenom γ (T ∪ indexSMinus γ) then
            (Polynomial.X - 1 : Polynomial ℤ) ^ (γ.r - 1 - k) else 0)) =
        ∑ T ∈ (indexSPlus γ).ssubsets,
          (if indexSPlus γ \ T ⊆ P_frac t then
            (Polynomial.X - 1 : Polynomial ℤ) ^ (γ.r - 1 - T.card) else 0) := by
      have hcard_eq : (∑ k ∈ Finset.range γ.r, ∑ T ∈ (indexSPlus γ).powersetCard k,
            (if t.den ∣ subconeDenom γ (T ∪ indexSMinus γ) then
              (Polynomial.X - 1 : Polynomial ℤ) ^ (γ.r - 1 - k) else 0)) =
          ∑ k ∈ Finset.range γ.r, ∑ T ∈ (indexSPlus γ).powersetCard k,
            (if indexSPlus γ \ T ⊆ P_frac t then
              (Polynomial.X - 1 : Polynomial ℤ) ^ (γ.r - 1 - T.card) else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun T hT ↦ ?_
        simp_rw [subconeDenom_union_SMinus_dvd_iff γ T t,
          (Finset.mem_powersetCard.mp hT).2]; rfl
      rw [hcard_eq, ← Finset.sum_biUnion hdisj]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext T; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.mem_ssubsets]
      exact ⟨fun ⟨_, hk, hTsub, hTk⟩ ↦ Finset.ssubset_iff_subset_ne.mpr
        ⟨hTsub, fun heq ↦ by rw [heq, card_indexSPlus] at hTk; omega⟩,
        fun hTssub ↦ ⟨T.card, by rw [← card_indexSPlus γ]; exact Finset.card_lt_card hTssub,
          hTssub.subset, rfl⟩⟩
    rw [hstep1, ← Finset.sum_filter]
    refine Finset.sum_bij (fun T _ ↦ indexSPlus γ \ T)
      (fun T hT ↦ ?_) (fun T₁ hT₁ T₂ hT₂ heq ↦ ?_) (fun T' hT' ↦ ?_) (fun T hT ↦ ?_)
    · obtain ⟨hT_ssub, hsub⟩ := Finset.mem_filter.mp hT
      rw [Finset.mem_ssubsets] at hT_ssub
      exact Finset.mem_erase.mpr ⟨(Finset.sdiff_nonempty.mpr fun h ↦
        hT_ssub.ne (Finset.Subset.antisymm hT_ssub.subset h)).ne_empty,
        Finset.mem_powerset.mpr hsub⟩
    · have hT₁_sub := (Finset.mem_ssubsets.mp (Finset.mem_filter.mp hT₁).1).subset
      have hT₂_sub := (Finset.mem_ssubsets.mp (Finset.mem_filter.mp hT₂).1).subset
      have hc := congrArg (indexSPlus γ \ ·) heq
      rwa [Finset.sdiff_sdiff_eq_self hT₁_sub, Finset.sdiff_sdiff_eq_self hT₂_sub] at hc
    · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hT'
      have hT'_sub : T' ⊆ indexSPlus γ :=
        (Finset.mem_powerset.mp hmem).trans (Finset.filter_subset _ _)
      refine ⟨indexSPlus γ \ T', Finset.mem_filter.mpr ⟨Finset.mem_ssubsets.mpr
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ hne (by
          have := congrArg (indexSPlus γ \ ·) heq
          rwa [Finset.sdiff_sdiff_eq_self hT'_sub, Finset.sdiff_self] at this)⟩),
        by rw [Finset.sdiff_sdiff_eq_self hT'_sub]; exact Finset.mem_powerset.mp hmem⟩,
        Finset.sdiff_sdiff_eq_self hT'_sub⟩
    · have hT_sub := (Finset.mem_ssubsets.mp (Finset.mem_filter.mp hT).1).subset
      have hT_le : T.card ≤ γ.r := by
        rw [← card_indexSPlus γ]; exact Finset.card_le_card hT_sub
      rw [Finset.card_sdiff_of_subset hT_sub, card_indexSPlus]
      congr 1; omega
  rw [hinner_rewrite]
  have hgeom : (Polynomial.X - 1 : Polynomial ℤ) *
      (∑ j ∈ Finset.range (P_frac t).card, (Polynomial.X : Polynomial ℤ) ^ j) =
      (Polynomial.X : Polynomial ℤ) ^ (P_frac t).card - 1 := by
    rw [mul_comm]; exact geom_sum_mul (Polynomial.X : Polynomial ℤ) (P_frac t).card
  have hbin : (Polynomial.X - 1 : Polynomial ℤ) *
      (∑ T' ∈ (P_frac t).powerset.erase ∅, (Polynomial.X - 1 : Polynomial ℤ) ^ (T'.card - 1)) =
      (Polynomial.X : Polynomial ℤ) ^ (P_frac t).card - 1 := by
    have hmul : (Polynomial.X - 1 : Polynomial ℤ) *
        (∑ T' ∈ (P_frac t).powerset.erase ∅, (Polynomial.X - 1 : Polynomial ℤ) ^ (T'.card - 1)) =
        ∑ T' ∈ (P_frac t).powerset.erase ∅, (Polynomial.X - 1 : Polynomial ℤ) ^ T'.card := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T' hT' ↦ ?_
      have hT'pos : 0 < T'.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
        (Finset.mem_erase.mp hT').1)
      rw [← pow_succ', Nat.sub_add_cancel hT'pos]
    rw [hmul]
    have hfull := Finset.sum_pow_mul_eq_add_pow (Polynomial.X - 1 : Polynomial ℤ) 1 (P_frac t)
    simp only [one_pow, mul_one, sub_add_cancel] at hfull
    rw [← Finset.add_sum_erase (P_frac t).powerset _ (Finset.empty_mem_powerset _)] at hfull
    simp only [Finset.card_empty, pow_zero] at hfull
    exact eq_sub_of_add_eq' hfull
  have hne0 : (Polynomial.X - 1 : Polynomial ℤ) ≠ 0 := fun h ↦ by
    have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) h
    simp [Polynomial.coeff_one] at hc
  exact mul_left_cancel₀ hne0 (hbin.trans hgeom.symm)

/-- Exact match between `hodgePoly γ` and the polynomial generated by `zigZagHodgeMultiset`. -/
theorem hodgePoly_eq_sum_zigZagHodgeMultiset (γ : GammaVec) :
    hodgePoly γ =
      ((zigZagHodgeMultiset γ.p γ.q).map fun w ↦ (Polynomial.X : Polynomial ℤ) ^ w.toNat).sum := by
  rw [hodgePoly_eq_sum_sT, zigZagHodgeMultiset_eq_sum_alpha_range γ.hp_pos γ.hq_pos γ.h_sum,
    ← sTSet_def γ]
  have hmap_sum : ∀ (S : Finset ℚ) (f : ℚ → Multiset ℤ),
      ((∑ t ∈ S, f t).map fun w ↦ (Polynomial.X : Polynomial ℤ) ^ w.toNat).sum =
        ∑ t ∈ S, ((f t).map fun w ↦ (Polynomial.X : Polynomial ℤ) ^ w.toNat).sum := by
    classical
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | @insert t S ht ih => simp [Finset.sum_insert ht, ih]
  rw [hmap_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hw0 : 0 ≤ fracWeightInt γ.p γ.q t := fracWeightInt_nonneg γ.h_sum t
  have hsum_range : (∑ j ∈ Finset.range ((alphaMultiset γ.p).count t),
        (Polynomial.X : Polynomial ℤ) ^ ((fracWeightInt γ.p γ.q t).toNat + j)) =
      Polynomial.X ^ (fracWeightInt γ.p γ.q t).toNat *
        ∑ j ∈ Finset.range ((alphaMultiset γ.p).count t), (Polynomial.X : Polynomial ℤ) ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]
  rw [← hsum_range, Multiset.map_map, show Multiset.range ((alphaMultiset γ.p).count t) =
    ((Finset.range ((alphaMultiset γ.p).count t)).val : Multiset ℕ) from rfl]
  rw [← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Function.comp_apply]
  congr 1; omega

/-- **Independent Proof 2 of `thm:main`**: for every `γ : GammaVec` and `k : ℕ`,
`hodgeMult γ k = zigZagHodgeCount γ.p γ.q k`. -/
theorem hodgeMult_eq_zigZagHodgeCount_proof2 (γ : GammaVec) (k : ℕ) :
    hodgeMult γ k = (zigZagHodgeCount γ.p γ.q (k : ℤ) : ℤ) := by
  rw [← coeff_hodgePoly_eq_hodgeMult γ k, hodgePoly_eq_sum_zigZagHodgeMultiset γ,
    zigZagHodgeCount_def]
  have hcoeff : ∀ m : Multiset ℤ, (∀ w ∈ m, 0 ≤ w) →
      ((m.map fun w ↦ (Polynomial.X : Polynomial ℤ) ^ w.toNat).sum).coeff k =
        (m.count (k : ℤ) : ℤ) := by
    intro m hm
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a m ih =>
      have ha0 : 0 ≤ a := hm a (Multiset.mem_cons_self a m)
      have hm0 : ∀ w ∈ m, 0 ≤ w := fun w hw ↦ hm w (Multiset.mem_cons_of_mem hw)
      rw [Multiset.map_cons, Multiset.sum_cons, Polynomial.coeff_add, ih hm0,
        Polynomial.coeff_X_pow, Multiset.count_cons]
      by_cases hka : k = a.toNat
      · have hbeq : a = (k : ℤ) := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hka h,
          ite_eq_left_iff.mpr fun h ↦ absurd hbeq.symm h, Nat.cast_add, Nat.cast_one]; ring
      · have hne : (k : ℤ) ≠ a := fun h ↦ hka (by omega)
        simp [hka, hne]
  exact hcoeff (zigZagHodgeMultiset γ.p γ.q)
    (fun _ hw ↦ mem_zigZagHodgeMultiset_nonneg γ.hp_pos γ.hq_pos γ.h_sum hw)

/-- Explicit `S_+` / `S_-` prefix-count formula for `w(t)` (`eq: w(t) 1`). -/
theorem fracWeightInt_eq_card_SPlus_SMinus (γ : GammaVec) {t : ℚ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    fracWeightInt γ.p γ.q t =
      (∑ i ∈ indexSPlus γ,
          (((Finset.Icc 1 (coeffWeight γ i)).filter fun k : ℕ ↦
            (k : ℚ) / (coeffWeight γ i : ℚ) < t).card : ℤ)) -
      (∑ j ∈ indexSMinus γ,
          (((Finset.Icc 1 (coeffWeight γ j)).filter fun k : ℕ ↦
            (k : ℚ) / (coeffWeight γ j : ℚ) ≤ t).card : ℤ)) +
      (γ.r : ℤ) := by
  have h1 := fracWeightInt_eq_card_filter γ.hp_pos γ.hq_pos ht0 ht1
  have ha : (((alphaMultiset γ.p).filter (· < t)).card : ℤ) =
      ∑ i ∈ indexSPlus γ, (((Finset.Icc 1 (coeffWeight γ i)).filter fun k : ℕ ↦
        (k : ℚ) / (coeffWeight γ i : ℚ) < t).card : ℤ) := by
    rw [card_alphaMultiset_filter, Nat.cast_sum]
    refine sum_indexSPlus_eq γ
      (fun j ↦ (((Finset.Icc 1 (coeffWeight γ j)).filter fun k : ℕ ↦
        (k : ℚ) / (coeffWeight γ j : ℚ) < t).card : ℤ))
      (fun i ↦ (((unitFractions (γ.p i)).filter (· < t)).card : ℤ)) ?_ ?_
    · rw [show coeffWeight γ 0 = γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ by
        simp [coeffWeight_def], unitFractions_def, Multiset.filter_map, Multiset.card_map]; rfl
    · intro i hi
      rw [coeffWeight_SPlus_succ i hi, unitFractions_def, Multiset.filter_map,
        Multiset.card_map]; rfl
  have hb : (((betaMultiset γ.q).filter (· ≤ t)).card : ℤ) =
      ∑ j ∈ indexSMinus γ, (((Finset.Icc 1 (coeffWeight γ j)).filter fun k : ℕ ↦
        (k : ℚ) / (coeffWeight γ j : ℚ) ≤ t).card : ℤ) := by
    rw [card_betaMultiset_filter, Nat.cast_sum]
    refine sum_indexSMinus_eq γ
      (fun j ↦ (((Finset.Icc 1 (coeffWeight γ j)).filter fun k : ℕ ↦
        (k : ℚ) / (coeffWeight γ j : ℚ) ≤ t).card : ℤ))
      (fun l ↦ (((unitFractions (γ.q l)).filter (· ≤ t)).card : ℤ)) fun l ↦ ?_
    rw [coeffWeight_SMinus, unitFractions_def, Multiset.filter_map, Multiset.card_map]; rfl
  rw [h1, ha, hb]; ring

end Papers.arxiv_2404_02834
