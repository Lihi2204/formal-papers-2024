module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Maini, "Multi-EGS-groups: exponent of
   congruence quotients", arXiv:2403.13715, https://arxiv.org/abs/2403.13715, DOI:
   https://doi.org/10.1007/s00605-024-02045-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13715.CongruenceTwo
public import Papers.arxiv_2403_13715.GgsBranching
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Congruence Quotient Exponents of Periodic Multi-EGS-Groups and Theorem A

This module completes the formalization of Section 3 (lines 495–659) and the main results
(Theorem A `\label{mainthm}` at lines 197–208 and Equation `\label{EQlimiteG_n}` at lines 76–79)
of Elena Maini, *Multi-EGS-groups: exponent of congruence quotients* (`arXiv:2403.13715`,
`main.tex`), under standard Lean axioms on `TreeAut (Fin p)`:

1. **Periodicity-phrased upper bounds**:
   `exponent_congruenceQuotient_of_isMultiEgsGroup_two_of_isMulTorsion`,
   `exponent_congruenceQuotient_of_isGgsGroup_two_of_isMulTorsion`,
   `exponent_congruenceQuotient_of_isMultiEgsGroup_dvd_of_isMulTorsion`, and
   `exponent_congruenceQuotient_of_isMultiEgsGroup_le_of_isMulTorsion`.
2. **Inductive lower bound for periodic GGS-groups**:
   `exponent_congruenceQuotient_add_two_ge_ggsGroup` and
   `exponent_congruenceQuotient_add_two_ge_of_isGgsGroup_of_isMulTorsion`, establishing
   $\exp(G_{n+2}) \ge \exp(G_n) \cdot p$ for all $n \ge 1$ in both the non-symmetric case (via
   $\gamma_2$-branching) and the symmetric case (via quotient calculus mod $\gamma_3(G)$ and
   $\gamma_3$-branching).
3. **Exact formulas, Theorem A, limit divergence, and concrete witnesses**:
   `exponent_congruenceQuotient_of_isGgsGroup_of_isMulTorsion`,
   `exponent_congruenceQuotient_of_isMultiEgsGroup_of_isMulTorsion` (Section 3 Theorem),
   `exponent_congruenceQuotient_of_isMultiEgsGroup` (Theorem A `\label{mainthm}`),
   `not_exponentExists_of_isMultiEgsGroup`,
   `tendsto_exponent_congruenceQuotient_atTop_of_isMultiEgsGroup`,
   `enatExponent_eq_top_of_isMultiEgsGroup`,
   `tendsto_enatExponent_congruenceQuotient_of_isMultiEgsGroup`, and joint
   non-vacuity instantiations covering periodic non-symmetric, periodic symmetric non-constant, and
   non-periodic branches.

## Main declarations

- `exponent_congruenceQuotient_of_isMultiEgsGroup_two_of_isMulTorsion`,
  `exponent_congruenceQuotient_of_isGgsGroup_two_of_isMulTorsion`,
  `exponent_congruenceQuotient_of_isMultiEgsGroup_dvd_of_isMulTorsion`,
  `exponent_congruenceQuotient_of_isMultiEgsGroup_le_of_isMulTorsion`
- `exponent_congruenceQuotient_add_two_ge_ggsGroup`,
  `exponent_congruenceQuotient_add_two_ge_of_isGgsGroup_of_isMulTorsion`
- `exponent_congruenceQuotient_of_isGgsGroup_of_isMulTorsion`,
  `exponent_congruenceQuotient_of_isMultiEgsGroup_of_isMulTorsion`
- `exponent_congruenceQuotient_of_isMultiEgsGroup`,
  `not_exponentExists_of_isMultiEgsGroup`,
  `tendsto_exponent_congruenceQuotient_atTop_of_isMultiEgsGroup`,
  `enatExponent_eq_top_of_isMultiEgsGroup`,
  `tendsto_enatExponent_congruenceQuotient_of_isMultiEgsGroup`
- Concrete joint witnesses: `exponent_congruenceQuotient_guptaSidkiGroup_three`,
  `exponent_congruenceQuotient_symmFiveGgsGroup`,
  `exponent_congruenceQuotient_nonPeriodicThreeGgsGroup`

## Source correspondence

Anchored to `main.tex`:

- Section 1, Equation `\label{EQlimiteG_n}` and infinite-exponent divergence (ll. 76–79, 190):
  `not_exponentExists_of_isMultiEgsGroup`,
  `tendsto_exponent_congruenceQuotient_atTop_of_isMultiEgsGroup`,
  `enatExponent_eq_top_of_isMultiEgsGroup`,
  `tendsto_enatExponent_congruenceQuotient_of_isMultiEgsGroup`.
- Section 1, Theorem A (`\label{mainthm}`, ll. 197–208):
  `exponent_congruenceQuotient_of_isMultiEgsGroup`.
- Section 3, Lemma `\label{L22}` (ll. 495–502):
  `exponent_congruenceQuotient_of_isMultiEgsGroup_two_of_isMulTorsion`,
  `exponent_congruenceQuotient_of_isGgsGroup_two_of_isMulTorsion`.
- Section 3, Proposition `\label{C10}` (ll. 506–513):
  `exponent_congruenceQuotient_of_isMultiEgsGroup_dvd_of_isMulTorsion`,
  `exponent_congruenceQuotient_of_isMultiEgsGroup_le_of_isMulTorsion`.
- Section 3, Lemma `\label{L5}` (ll. 526–633):
  `exponent_congruenceQuotient_add_two_ge_ggsGroup`,
  `exponent_congruenceQuotient_add_two_ge_of_isGgsGroup_of_isMulTorsion`.
- Section 3, Proposition `\label{C12}` (ll. 639–646):
  `exponent_congruenceQuotient_of_isGgsGroup_of_isMulTorsion`.
- Section 3, unlabelled periodic multi-EGS theorem (ll. 650–658):
  `exponent_congruenceQuotient_of_isMultiEgsGroup_of_isMulTorsion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_13715

open TreeAut

open scoped Fin.CommRing commutatorElement

/-! ### 1. Periodicity-Phrased Depth-$2$ Exponent and Upper Bound -/

section PeriodicUpperBound

variable {p : ℕ} [Fact p.Prime]

private lemma sum_eq_zero_of_isMulTorsion_multiEgsGroup
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    (htor : IsMulTorsion (multiEgsGroup E)) :
    ∀ j : Fin p, ∀ e ∈ E j, ∑ i : Fin (p - 1), e i = 0 := fun j _ he ↦
  mem_zeroSumHyperplane_iff.mp ((isMulTorsion_multiEgsGroup_iff E).mp htor j he)

/-- For any periodic multi-EGS-group $K$ over a prime $p$, the depth-$2$ congruence quotient $K_2$
has exact exponent $p$. -/
theorem exponent_congruenceQuotient_of_isMultiEgsGroup_two_of_isMulTorsion
    {K : Subgroup (TreeAut (Fin p))} (hK : IsMultiEgsGroup K) (htor : IsMulTorsion K) :
    Monoid.exponent (CongruenceQuotient K 2) = p := by
  obtain ⟨E, -, rfl⟩ := hK
  exact exponent_congruenceQuotient_multiEgsGroup_two_of_sum_eq_zero
    (sum_eq_zero_of_isMulTorsion_multiEgsGroup htor)

/-- For any periodic GGS-group $G$ over a prime $p$, the depth-$2$ congruence quotient $G_2$ has
exact exponent $p$. -/
theorem exponent_congruenceQuotient_of_isGgsGroup_two_of_isMulTorsion
    {G : Subgroup (TreeAut (Fin p))} (hG : IsGgsGroup G) (htor : IsMulTorsion G) :
    Monoid.exponent (CongruenceQuotient G 2) = p :=
  exponent_congruenceQuotient_of_isMultiEgsGroup_two_of_isMulTorsion hG.isMultiEgsGroup htor

/-- For any periodic multi-EGS-group $K$ over a prime $p$ and every $n \ge 1$, $\exp(K_n)$ divides
$p^{\lfloor (n + 1) / 2 \rfloor}$. -/
theorem exponent_congruenceQuotient_of_isMultiEgsGroup_dvd_of_isMulTorsion
    {K : Subgroup (TreeAut (Fin p))} (hK : IsMultiEgsGroup K) (htor : IsMulTorsion K)
    {n : ℕ} (hn : 1 ≤ n) :
    Monoid.exponent (CongruenceQuotient K n) ∣ p ^ ((n + 1) / 2) := by
  obtain ⟨E, -, rfl⟩ := hK
  exact exponent_congruenceQuotient_multiEgsGroup_dvd_of_sum_eq_zero
    (sum_eq_zero_of_isMulTorsion_multiEgsGroup htor) hn

/-- For any periodic multi-EGS-group $K$ over a prime $p$ and every $n \ge 1$,
$\exp(K_n) \le p^{\lfloor (n + 1) / 2 \rfloor}$. -/
theorem exponent_congruenceQuotient_of_isMultiEgsGroup_le_of_isMulTorsion
    {K : Subgroup (TreeAut (Fin p))} (hK : IsMultiEgsGroup K) (htor : IsMulTorsion K)
    {n : ℕ} (hn : 1 ≤ n) :
    Monoid.exponent (CongruenceQuotient K n) ≤ p ^ ((n + 1) / 2) := by
  obtain ⟨E, -, rfl⟩ := hK
  exact exponent_congruenceQuotient_multiEgsGroup_le_of_sum_eq_zero
    (sum_eq_zero_of_isMulTorsion_multiEgsGroup htor) hn

end PeriodicUpperBound

/-! ### 2. Inductive Lower Bound for Periodic GGS-Groups -/

section L5Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma exists_orderOf_eq_exponent_ggsGroup (e : Fin (p - 1) → ZMod p) {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ (k : ℕ) (g : ggsGroup e), 1 ≤ k ∧
      Monoid.exponent (CongruenceQuotient (ggsGroup e) n) = p ^ k ∧
      orderOf (congruenceQuotientMk (ggsGroup e) n g) = p ^ k := by
  let Q := CongruenceQuotient (ggsGroup e) n
  have hp : p.Prime := Fact.out
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp (exponent_congruenceQuotient_ggsGroup_dvd_pow e n)
  have hk_pos : 1 ≤ k := by
    have h1 := exponent_congruenceQuotient_ggsGroup_one e
    have hdvd1 := exponent_congruenceQuotient_dvd_of_le_level (ggsGroup e) hn
    rw [h1, hk] at hdvd1
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    subst hk_eq0
    rw [pow_zero] at hdvd1
    exact hp.ne_one (Nat.dvd_one.mp hdvd1)
  have hex : ∃ q : Q, orderOf q = p ^ k := by
    by_contra hall
    push Not at hall
    have hpow_all : ∀ q : Q, q ^ p ^ (k - 1) = 1 := fun q ↦ by
      have hq_dvd : orderOf q ∣ p ^ k := hk ▸ Monoid.order_dvd_exponent q
      obtain ⟨r, hrk, hr⟩ := (Nat.dvd_prime_pow hp).mp hq_dvd
      have hrl : r < k := lt_of_le_of_ne hrk fun heq ↦ hall q (heq ▸ hr)
      exact orderOf_dvd_iff_pow_eq_one.mp (hr ▸ Nat.pow_dvd_pow p (by omega))
    have hdvd_bad : p ^ k ∣ p ^ (k - 1) :=
      hk ▸ Monoid.exponent_dvd_of_forall_pow_eq_one hpow_all
    have hle_bad : p ^ k ≤ p ^ (k - 1) := Nat.le_of_dvd (Nat.pow_pos hp.pos) hdvd_bad
    exact absurd hle_bad (not_le_of_gt (Nat.pow_lt_pow_right hp.one_lt (by omega)))
  obtain ⟨q, hq⟩ := hex
  obtain ⟨g, rfl⟩ := congruenceQuotientMk_surjective (ggsGroup e) n q
  exact ⟨k, g, hk_pos, hk, hq⟩

private lemma orderOf_conj_eq {G : Type*} [Group G] (x y : G) :
    orderOf (x⁻¹ * y * x) = orderOf y := by
  rw [orderOf_eq_orderOf_iff]
  intro m
  have hpow : (x⁻¹ * y * x) ^ m = x⁻¹ * y ^ m * x := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, ih]
      group
  rw [hpow]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; group⟩
  calc
    y ^ m = x * (x⁻¹ * y ^ m * x) * x⁻¹ := by group
    _ = 1 := by rw [h]; group

private lemma list_prod_rootedCycleZMod {α : Type*} (f : α → ZMod p) :
    ∀ L : List α, (L.map fun i ↦ rootedCycleZMod (f i)).prod = rootedCycleZMod (L.map f).sum
  | [] => by simp
  | a :: L => by
    rw [List.map_cons, List.prod_cons, list_prod_rootedCycleZMod f L, List.map_cons,
      List.sum_cons, rootedCycleZMod_add]

private lemma list_finRange_reverse_eq (hp : 1 ≤ p) :
    (List.finRange p).reverse =
      lastRay p ::
        ((List.finRange (p - 1)).reverse.map fun i : Fin (p - 1) ↦ ⟨i.val, by omega⟩) := by
  refine List.ext_getElem (by simp; omega) fun idx h1 h2 ↦ ?_
  rcases idx with _ | m
  · simp only [List.getElem_reverse, List.length_finRange, List.getElem_finRange,
      List.getElem_cons_zero]
    ext
    simp [lastRay_def]
  · simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_reverse,
      List.length_finRange, List.getElem_finRange]
    ext
    dsimp
    omega

private lemma restrictLetter_ggsConj_zero_at_zero {e : Fin (p - 1) → ZMod p}
    (hp3 : 3 ≤ p) (he0 : e ⟨0, by omega⟩ = 1) :
    (ggsConj e 0).restrictLetter 0 = rootedCycle p := by
  have hne : (0 : Fin p) ≠ lastRay p + ((0 : ℤ) : Fin p) := by
    intro h
    rw [Int.cast_zero, add_zero] at h
    have hv := congrArg Fin.val h
    rw [Fin.val_zero, val_lastRay] at hv
    omega
  rw [restrictLetter_ggsConj_of_ne e 0 hne]
  have hidx : cyclicShiftIdx hne = ⟨0, by omega⟩ := by
    ext
    rw [val_cyclicShiftIdx, Int.cast_zero, add_zero, zero_sub, lastRay_eq_neg_one, neg_neg,
      Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [hidx, he0, rootedCycleZMod_one]

private lemma restrictLetter_ggsConj_two_at_zero {e : Fin (p - 1) → ZMod p}
    (hp3 : 3 ≤ p) (hsym : IsSymmetricVec e) (he0 : e ⟨0, by omega⟩ = 1) :
    (ggsConj e 2).restrictLetter 0 = rootedCycle p := by
  have hne : (0 : Fin p) ≠ lastRay p + ((2 : ℤ) : Fin p) := by
    intro h
    have h2 : lastRay p + ((2 : ℤ) : Fin p) = 1 := by
      rw [lastRay_eq_neg_one, Int.cast_ofNat]
      ring
    rw [h2] at h
    have hv := congrArg Fin.val h
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hv
    omega
  rw [restrictLetter_ggsConj_of_ne e 2 hne]
  have hidx : cyclicShiftIdx hne = ⟨p - 2, by omega⟩ := by
    have hsub : (0 : Fin p) - (lastRay p + ((2 : ℤ) : Fin p)) = lastRay p := by
      rw [lastRay_eq_neg_one, Int.cast_ofNat]
      ring
    ext
    rw [val_cyclicShiftIdx, hsub, val_lastRay]
    dsimp
    omega
  have helast : e ⟨p - 2, by omega⟩ = 1 := by
    have h := hsym ⟨p - 2, by omega⟩
    simp only [show p - 2 - (p - 2) = 0 by omega] at h
    rw [h, he0]
  rw [hidx, helast, rootedCycleZMod_one]

private lemma symmPrefixList_props {e : Fin (p - 1) → ZMod p}
    (hp3 : 3 ≤ p) (hsym : IsSymmetricVec e) (he0 : e ⟨0, by omega⟩ = 1)
    (js : List (Fin p)) :
    ∃ js' : List (Fin p),
      ((js'.map fun j : Fin p ↦ ggsConj e j.val).prod) ∈ levelStabilizer (ggsGroup e) 1 ∧
      ((js'.map fun j : Fin p ↦ ggsConj e j.val).prod).restrictLetter 0 =
        ((js.map fun j : Fin p ↦ ggsConj e j.val).prod).restrictLetter 0 ∧
      (js'.length : ZMod p) = (js'.map fun j : Fin p ↦ (j.val : ZMod p)).sum := by
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact Nat.not_dvd_of_pos_of_lt (by omega) hp3 hdvd
  let α : ZMod p :=
    ((js.length : ZMod p) - (js.map fun j : Fin p ↦ (j.val : ZMod p)).sum) * (2 : ZMod p)⁻¹
  let unit : List (Fin p) := List.replicate (p - 1) (0 : Fin p) ++ [(2 : Fin p)]
  let pref : List (Fin p) := (List.replicate α.val unit).flatten
  have hunit_len : unit.length = p := by
    simp only [unit, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have h2_val : ((2 : Fin p)).val = 2 := by
    simp [Nat.mod_eq_of_lt hp3]
  have hunit_sum : (unit.map fun j : Fin p ↦ (j.val : ZMod p)).sum = 2 := by
    simp [unit]
  have hunit_mem : (unit.map fun j : Fin p ↦ ggsConj e j.val).prod ∈
      levelStabilizer (ggsGroup e) 1 := by
    refine Subgroup.list_prod_mem _ fun t ht ↦ ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact ggsConj_mem_levelStabilizer_one e j.val
  have hunit_sec : ((unit.map fun j : Fin p ↦ ggsConj e j.val).prod).restrictLetter 0 = 1 := by
    have hc0 : ggsConj e ((0 : Fin p).val : ℤ) ∈ levelStabilizer (ggsGroup e) 1 :=
      ggsConj_mem_levelStabilizer_one e _
    have hc2 : ggsConj e ((2 : Fin p).val : ℤ) ∈ levelStabilizer (ggsGroup e) 1 :=
      ggsConj_mem_levelStabilizer_one e _
    have hprod_eq : (unit.map fun j : Fin p ↦ ggsConj e j.val).prod =
        (ggsConj e ((0 : Fin p).val : ℤ)) ^ (p - 1) * ggsConj e ((2 : Fin p).val : ℤ) := by
      simp [unit]
    have h2_cast : (((2 : Fin p).val : ℤ)) = 2 := by rw [h2_val]; rfl
    rw [hprod_eq, restrictLetter_mul_of_mem_levelStabilizer_one hc2,
      restrictLetter_pow_of_mem_levelStabilizer_one hc0, Fin.val_zero, Nat.cast_zero,
      restrictLetter_ggsConj_zero_at_zero hp3 he0, h2_cast,
      restrictLetter_ggsConj_two_at_zero hp3 hsym he0, ← pow_succ, Nat.sub_add_cancel (by omega),
      rootedCycle_pow_self]
  have hpref_len : pref.length = α.val * p := by
    simp [pref, hunit_len]
  have hpref_sum : (pref.map fun j : Fin p ↦ (j.val : ZMod p)).sum = 2 * α := by
    have hmap : pref.map (fun j : Fin p ↦ (j.val : ZMod p)) =
        (List.replicate α.val (unit.map fun j : Fin p ↦ (j.val : ZMod p))).flatten := by
      simp [pref, List.map_flatten, List.map_replicate]
    rw [hmap, List.sum_flatten, List.map_replicate, List.sum_replicate, nsmul_eq_mul, hunit_sum,
      ZMod.natCast_zmod_val, mul_comm]
  have hpref_mem : (pref.map fun j : Fin p ↦ ggsConj e j.val).prod ∈
      levelStabilizer (ggsGroup e) 1 := by
    refine Subgroup.list_prod_mem _ fun t ht ↦ ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact ggsConj_mem_levelStabilizer_one e j.val
  have hpref_sec : ((pref.map fun j : Fin p ↦ ggsConj e j.val).prod).restrictLetter 0 = 1 := by
    have hmap : pref.map (fun j : Fin p ↦ ggsConj e j.val) =
        (List.replicate α.val (unit.map fun j : Fin p ↦ ggsConj e j.val)).flatten := by
      simp [pref, List.map_flatten, List.map_replicate]
    rw [hmap, List.prod_flatten, List.map_replicate, List.prod_replicate,
      restrictLetter_pow_of_mem_levelStabilizer_one hunit_mem, hunit_sec, one_pow]
  have hjs_mem : (js.map fun j : Fin p ↦ ggsConj e j.val).prod ∈
      levelStabilizer (ggsGroup e) 1 := by
    refine Subgroup.list_prod_mem _ fun t ht ↦ ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
    exact ggsConj_mem_levelStabilizer_one e j.val
  refine ⟨pref ++ js, ?_, ?_, ?_⟩
  · rw [List.map_append, List.prod_append]
    exact (levelStabilizer (ggsGroup e) 1).mul_mem hpref_mem hjs_mem
  · rw [List.map_append, List.prod_append, restrictLetter_mul_of_mem_levelStabilizer_one hjs_mem,
      hpref_sec, one_mul]
  · rw [List.length_append, Nat.cast_add, hpref_len, Nat.cast_mul, ZMod.natCast_self, mul_zero,
      zero_add, List.map_append, List.sum_append, hpref_sum]
    have h2α : 2 * α =
        (js.length : ZMod p) - (js.map fun j : Fin p ↦ (j.val : ZMod p)).sum := by
      dsimp only [α]
      rw [mul_comm 2, mul_assoc, inv_mul_cancel₀ h2_ne, mul_one]
    rw [h2α, sub_add_cancel]

private def f1Term (e : Fin (p - 1) → ZMod p) (j : Fin p) : TreeAut (Fin p) :=
  directedAutomorphism (lastRay p) e ^ j.val * ggsConj e 1 *
    (directedAutomorphism (lastRay p) e ^ j.val)⁻¹

private lemma directedAutomorphism_lastRay_mem_levelStabilizer_one (e : Fin (p - 1) → ZMod p) :
    directedAutomorphism (lastRay p) e ∈ levelStabilizer (ggsGroup e) 1 :=
  mem_levelStabilizer_one_iff.mpr
    ⟨directedAutomorphism_lastRay_mem_ggsGroup e, firstLevelPerm_directedAutomorphism _ _⟩

private lemma f1Term_mem_levelStabilizer_one (e : Fin (p - 1) → ZMod p) (j : Fin p) :
    f1Term e j ∈ levelStabilizer (ggsGroup e) 1 := by
  have hc_st := directedAutomorphism_lastRay_mem_levelStabilizer_one e
  exact (levelStabilizer (ggsGroup e) 1).mul_mem
    ((levelStabilizer (ggsGroup e) 1).mul_mem
      ((levelStabilizer (ggsGroup e) 1).pow_mem hc_st j.val)
      (ggsConj_mem_levelStabilizer_one e 1))
    ((levelStabilizer (ggsGroup e) 1).inv_mem
      ((levelStabilizer (ggsGroup e) 1).pow_mem hc_st j.val))

private lemma restrictLetter_f1Term_eq (e : Fin (p - 1) → ZMod p) (j x : Fin p) :
    (f1Term e j).restrictLetter x =
      (directedAutomorphism (lastRay p) e).restrictLetter x ^ j.val *
        (ggsConj e 1).restrictLetter x *
        ((directedAutomorphism (lastRay p) e).restrictLetter x ^ j.val)⁻¹ := by
  have hc_st := directedAutomorphism_lastRay_mem_levelStabilizer_one e
  have hcp_st := (levelStabilizer (ggsGroup e) 1).pow_mem hc_st j.val
  have hcp_inv_st := (levelStabilizer (ggsGroup e) 1).inv_mem hcp_st
  dsimp only [f1Term]
  rw [restrictLetter_mul_of_mem_levelStabilizer_one hcp_inv_st,
    restrictLetter_mul_of_mem_levelStabilizer_one (ggsConj_mem_levelStabilizer_one e 1),
    restrictLetter_inv_of_mem_levelStabilizer_one hcp_st,
    restrictLetter_pow_of_mem_levelStabilizer_one hc_st]

private lemma restrictLetter_f1Term_zero {e : Fin (p - 1) → ZMod p}
    (hp3 : 3 ≤ p) (he0 : e ⟨0, by omega⟩ = 1) (j : Fin p) :
    (f1Term e j).restrictLetter 0 = ggsConj e j.val := by
  have hc0 : (directedAutomorphism (lastRay p) e).restrictLetter 0 = rootedCycle p := by
    rw [restrictLetter_directedAutomorphism_lastRay_of_lt (by rw [Fin.val_zero]; omega)]
    have hidx0 : (⟨(0 : Fin p).val, by rw [Fin.val_zero]; omega⟩ : Fin (p - 1)) =
        ⟨0, by omega⟩ := by
      ext; simp
    rw [hidx0, he0, rootedCycleZMod_one]
  have hc1_0 : (ggsConj e 1).restrictLetter 0 = directedAutomorphism (lastRay p) e := by
    have h := restrictLetter_ggsConj_self e 1
    have h0 : lastRay p + ((1 : ℤ) : Fin p) = 0 := by rw [Int.cast_one, lastRay_add_one]
    rwa [h0] at h
  rw [restrictLetter_f1Term_eq, hc0, hc1_0, ggsConj_def, zpow_natCast]

private lemma restrictLetter_f1Term_of_ne_zero_of_ne_lastRay {e : Fin (p - 1) → ZMod p}
    {x : Fin p} (hx0 : x ≠ 0) (hxlast : x ≠ lastRay p) (j : Fin p) :
    (f1Term e j).restrictLetter x =
      rootedCycleZMod (e ⟨x.val - 1, by
        have hlt : x.val < p := x.isLt
        have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
        omega⟩) := by
  have hx_lt : x.val < p - 1 := by
    have hlt : x.val < p := x.isLt
    have hne : x.val ≠ p - 1 := fun h ↦ hxlast (Fin.ext h)
    omega
  have hcx : (directedAutomorphism (lastRay p) e).restrictLetter x =
      rootedCycleZMod (e ⟨x.val, hx_lt⟩) :=
    restrictLetter_directedAutomorphism_lastRay_of_lt hx_lt e
  have hne1 : x ≠ lastRay p + ((1 : ℤ) : Fin p) := by
    rwa [Int.cast_one, lastRay_add_one]
  have hidx1 : cyclicShiftIdx hne1 = ⟨x.val - 1, by omega⟩ := by
    have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
    ext
    rw [val_cyclicShiftIdx, Int.cast_one, lastRay_add_one, sub_zero]
  have hc1x : (ggsConj e 1).restrictLetter x = rootedCycleZMod (e ⟨x.val - 1, by omega⟩) := by
    rw [restrictLetter_ggsConj_of_ne e 1 hne1, hidx1]
  rw [restrictLetter_f1Term_eq, hcx, hc1x, rootedCycleZMod_pow,
    ← rootedCycleZMod_neg, ← rootedCycleZMod_add, ← rootedCycleZMod_add]
  congr 1
  ring

private lemma restrictLetter_f1Term_lastRay (e : Fin (p - 1) → ZMod p) (hp3 : 3 ≤ p) (j : Fin p) :
    (f1Term e j).restrictLetter (lastRay p) =
      directedAutomorphism (lastRay p) e ^ j.val *
        rootedCycleZMod (e ⟨p - 2, by omega⟩) *
        (directedAutomorphism (lastRay p) e ^ j.val)⁻¹ := by
  have hne1 : lastRay p ≠ lastRay p + ((1 : ℤ) : Fin p) := by
    rw [Int.cast_one, lastRay_add_one]
    intro h
    have hv := congrArg Fin.val h
    rw [val_lastRay, Fin.val_zero] at hv
    omega
  have hidx1 : cyclicShiftIdx hne1 = ⟨p - 2, by omega⟩ := by
    ext
    rw [val_cyclicShiftIdx, Int.cast_one, lastRay_add_one, sub_zero, val_lastRay]
    dsimp
    omega
  rw [restrictLetter_f1Term_eq, restrictLetter_directedAutomorphism_self,
    restrictLetter_ggsConj_of_ne e 1 hne1, hidx1]

private lemma f1_prod_properties {e : Fin (p - 1) → ZMod p}
    (hp3 : 3 ≤ p) (he0 : e ⟨0, by omega⟩ = 1) (js : List (Fin p)) :
    (js.map (f1Term e)).prod ∈ levelStabilizer (ggsGroup e) 1 ∧
    ((js.map (f1Term e)).prod).restrictLetter 0 = (js.map fun j ↦ ggsConj e j.val).prod ∧
    (∀ (x : Fin p) (hx0 : x ≠ 0), x ≠ lastRay p →
      ((js.map (f1Term e)).prod).restrictLetter x =
        rootedCycleZMod ((js.length : ZMod p) * e ⟨x.val - 1, by
          have hlt : x.val < p := x.isLt
          have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
          omega⟩)) ∧
    ∃ y : ggsGroup e,
      (y : TreeAut (Fin p)) ∈ (ggsGroup e).lowerCentralSeries 1 ∧
      ((js.map (f1Term e)).prod).restrictLetter (lastRay p) =
        rootedCycleZMod ((js.length : ZMod p) * e ⟨p - 2, by omega⟩) * y.1 ∧
      (e ⟨p - 2, by omega⟩ = 1 →
        ggsLcsTwoMk e y =
          (ggsLcsTwoMk e
            ⁅(⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e),
              ⟨directedAutomorphism (lastRay p) e,
                directedAutomorphism_lastRay_mem_ggsGroup e⟩⁆) ^
            (-((js.map fun j : Fin p ↦ (j.val : ℤ)).sum))) := by
  induction js with
  | nil =>
    refine ⟨(levelStabilizer (ggsGroup e) 1).one_mem, by simp, fun _ _ _ ↦ by simp, 1,
      ((ggsGroup e).lowerCentralSeries 1).one_mem, by simp, fun _ ↦ by simp⟩
  | cons j rest ih =>
    obtain ⟨hrest_st, hrest_0, hrest_mid, y, hy_lcs, hrest_last, hy_mod⟩ := ih
    have hj_st : f1Term e j ∈ levelStabilizer (ggsGroup e) 1 := f1Term_mem_levelStabilizer_one e j
    refine ⟨(levelStabilizer (ggsGroup e) 1).mul_mem hj_st hrest_st, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, restrictLetter_mul_of_mem_levelStabilizer_one hrest_st,
        restrictLetter_f1Term_zero hp3 he0 j, hrest_0, List.map_cons, List.prod_cons]
    · intro x hx0 hxlast
      rw [List.map_cons, List.prod_cons, restrictLetter_mul_of_mem_levelStabilizer_one hrest_st,
        restrictLetter_f1Term_of_ne_zero_of_ne_lastRay hx0 hxlast j, hrest_mid x hx0 hxlast,
        ← rootedCycleZMod_add, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    · set β : ZMod p := e ⟨p - 2, by omega⟩
      let aG : ggsGroup e := ⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩
      let cG : ggsGroup e :=
        ⟨directedAutomorphism (lastRay p) e, directedAutomorphism_lastRay_mem_ggsGroup e⟩
      let bG : ggsGroup e := ⟨rootedCycleZMod β, rootedCycleZMod_mem_ggsGroup e β⟩
      let uG : ggsGroup e := ⁅bG⁻¹, cG ^ (j.val : ℤ)⁆
      let rG : ggsGroup e :=
        ⟨rootedCycleZMod ((rest.length : ZMod p) * β), rootedCycleZMod_mem_ggsGroup e _⟩
      let y' : ggsGroup e := rG⁻¹ * uG * rG * y
      have hu_lcs : (uG : TreeAut (Fin p)) ∈ (ggsGroup e).lowerCentralSeries 1 := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
        exact Subgroup.commutator_mem_commutator ((ggsGroup e).inv_mem bG.2)
          (cG ^ (j.val : ℤ)).2
      have hconj_lcs : ((rG⁻¹ * uG * rG : ggsGroup e) : TreeAut (Fin p)) ∈
          (ggsGroup e).lowerCentralSeries 1 := by
        have hnorm : rG⁻¹.1 ∈ Subgroup.normalizer ((ggsGroup e).lowerCentralSeries 1 :
            Set (TreeAut (Fin p))) :=
          Subgroup.self_le_normalizer_lowerCentralSeries (ggsGroup e) 1 rG⁻¹.2
        change rG⁻¹.1 * uG.1 * (rG⁻¹.1)⁻¹ ∈ (ggsGroup e).lowerCentralSeries 1
        exact (Subgroup.mem_normalizer_iff.mp hnorm uG.1).mp hu_lcs
      have hy'_lcs : (y' : TreeAut (Fin p)) ∈ (ggsGroup e).lowerCentralSeries 1 :=
        ((ggsGroup e).lowerCentralSeries 1).mul_mem hconj_lcs hy_lcs
      have hu_eq : bG.1 * uG.1 = cG.1 ^ j.val * bG.1 * (cG.1 ^ j.val)⁻¹ := by
        change bG.1 * ⁅bG.1⁻¹, cG.1 ^ (j.val : ℤ)⁆ = cG.1 ^ j.val * bG.1 * (cG.1 ^ j.val)⁻¹
        rw [commutatorElement_def, zpow_natCast]
        group
      refine ⟨y', hy'_lcs, ?_, fun hβ1 ↦ ?_⟩
      · rw [List.map_cons, List.prod_cons, restrictLetter_mul_of_mem_levelStabilizer_one hrest_st,
          restrictLetter_f1Term_lastRay e hp3 j, hrest_last, ← hu_eq]
        change (bG.1 * uG.1) * (rG.1 * y.1) =
          rootedCycleZMod (((j :: rest).length : ZMod p) * β) *
            ((rG.1⁻¹ * uG.1 * rG.1) * y.1)
        have hr_mul : bG.1 * rG.1 = rootedCycleZMod (((j :: rest).length : ZMod p) * β) := by
          change rootedCycleZMod β * rootedCycleZMod ((rest.length : ZMod p) * β) = _
          rw [← rootedCycleZMod_add, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
        rw [← hr_mul]
        group
      · have hconj_mod : ggsLcsTwoMk e (rG⁻¹ * uG * (rG⁻¹)⁻¹) = ggsLcsTwoMk e uG :=
          ggsLcsTwoMk_conj_eq_of_mem_lcs_one rG⁻¹ hu_lcs
        have hy'_mod : ggsLcsTwoMk e y' = ggsLcsTwoMk e uG * ggsLcsTwoMk e y := by
          have hy'_rew : y' = (rG⁻¹ * uG * (rG⁻¹)⁻¹) * y := by simp [y']
          rw [hy'_rew, map_mul, hconj_mod]
        have hb_eq : bG = aG := Subtype.ext (by
          change rootedCycleZMod β = rootedCycle p
          rw [hβ1, rootedCycleZMod_one])
        have hu_mod : ggsLcsTwoMk e uG = ggsLcsTwoMk e ⁅aG, cG⁆ ^ (-(j.val : ℤ)) := by
          change ggsLcsTwoMk e ⁅bG⁻¹, cG ^ (j.val : ℤ)⁆ = _
          rw [hb_eq, map_commutatorElement, map_zpow]
          have h_center1 : ⁅ggsLcsTwoMk e aG⁻¹, ggsLcsTwoMk e cG⁆ ∈ Subgroup.center _ := by
            rw [← map_commutatorElement]
            exact ggsLcsTwoMk_commutator_mem_center aG⁻¹ cG
          have h_center2 : ⁅ggsLcsTwoMk e aG⁻¹, (ggsLcsTwoMk e cG)⁻¹⁆ ∈ Subgroup.center _ := by
            rw [← map_inv, ← map_commutatorElement]
            exact ggsLcsTwoMk_commutator_mem_center aG⁻¹ cG⁻¹
          have hpow := commutatorElement_zpow_right_of_mem_center h_center1 h_center2 (j.val : ℤ)
          have hcomm_inv :
              ⁅ggsLcsTwoMk e aG⁻¹, ggsLcsTwoMk e cG⁆ = (ggsLcsTwoMk e ⁅aG, cG⁆)⁻¹ := by
            have hz : ggsLcsTwoMk e ⁅aG, cG⁆ ∈ Subgroup.center _ :=
              ggsLcsTwoMk_commutator_mem_center aG cG
            have hinv_z : (ggsLcsTwoMk e ⁅aG, cG⁆)⁻¹ ∈ Subgroup.center _ :=
              (Subgroup.center _).inv_mem hz
            have hcomm := Subgroup.mem_center_iff.mp hinv_z (ggsLcsTwoMk e aG)
            rw [map_commutatorElement] at hcomm
            rw [map_inv, map_commutatorElement]
            calc
              ⁅(ggsLcsTwoMk e aG)⁻¹, ggsLcsTwoMk e cG⁆
                  = (ggsLcsTwoMk e aG)⁻¹ * (⁅ggsLcsTwoMk e aG, ggsLcsTwoMk e cG⁆)⁻¹ *
                      ggsLcsTwoMk e aG := by
                    simp only [commutatorElement_def]
                    group
              _ = (ggsLcsTwoMk e aG)⁻¹ *
                    (ggsLcsTwoMk e aG * (⁅ggsLcsTwoMk e aG, ggsLcsTwoMk e cG⁆)⁻¹) := by
                  rw [mul_assoc, hcomm]
              _ = (⁅ggsLcsTwoMk e aG, ggsLcsTwoMk e cG⁆)⁻¹ := by group
          rw [hpow, hcomm_inv, inv_zpow, ← zpow_neg]
        rw [hy'_mod, hu_mod, hy_mod hβ1, ← zpow_add, List.map_cons, List.sum_cons, neg_add]

private lemma ggsLcsTwoMk_commutator_prod_ggsConj_rootedCycle (e : Fin (p - 1) → ZMod p)
    (js : List (Fin p)) :
    ggsLcsTwoMk e
        ⁅(js.map fun j : Fin p ↦
            (⟨ggsConj e j.val, ggsConj_mem_ggsGroup e j.val⟩ : ggsGroup e)).prod,
          ⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩⁆ =
      (ggsLcsTwoMk e
        ⁅(⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e),
          ⟨directedAutomorphism (lastRay p) e,
            directedAutomorphism_lastRay_mem_ggsGroup e⟩⁆) ^ (-(js.length : ℤ)) := by
  let aG : ggsGroup e := ⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩
  let cG : ggsGroup e :=
    ⟨directedAutomorphism (lastRay p) e, directedAutomorphism_lastRay_mem_ggsGroup e⟩
  induction js with
  | nil => simp
  | cons j rest ih =>
    let cjG : ggsGroup e := ⟨ggsConj e j.val, ggsConj_mem_ggsGroup e j.val⟩
    let pG : ggsGroup e :=
      (rest.map fun k : Fin p ↦ (⟨ggsConj e k.val, ggsConj_mem_ggsGroup e k.val⟩ : ggsGroup e)).prod
    rw [List.map_cons, List.prod_cons, map_commutatorElement, map_mul,
      commutatorElement_mul_left_of_mem_center
        (by rw [← map_commutatorElement]; exact ggsLcsTwoMk_commutator_mem_center cjG aG)
        (by rw [← map_commutatorElement]; exact ggsLcsTwoMk_commutator_mem_center pG aG),
      ← map_commutatorElement, ← map_commutatorElement, ggsLcsTwoMk_commutator_ggsConj_rootedCycle,
      ih]
    have hinv : ggsLcsTwoMk e ⁅cG, aG⁆ = ggsLcsTwoMk e ⁅aG, cG⁆ ^ (-1 : ℤ) := by
      rw [zpow_neg_one, ← map_inv, commutatorElement_inv]
    rw [hinv, ← zpow_add, List.length_cons, Nat.cast_succ, neg_add, add_comm]

private lemma zmod_intCast_list_sum_fin {α : Type*} (f : α → Fin p) :
    ∀ L : List α, (((L.map fun x ↦ ((f x).val : ℤ)).sum : ℤ) : ZMod p) =
      (L.map fun x ↦ ((f x).val : ZMod p)).sum
  | [] => by simp
  | x :: L => by
    rw [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_natCast,
      zmod_intCast_list_sum_fin f L, List.map_cons, List.sum_cons]

private lemma prod_finRange_rootedCycle_eq_one {e : Fin (p - 1) → ZMod p}
    (hp3 : 3 ≤ p) (hsum : ∑ i : Fin (p - 1), e i = 0)
    {g : TreeAut (Fin p)} (hg_st : g ∈ levelStabilizer (ggsGroup e) 1) (target : TreeAut (Fin p))
    (ht0 : g.restrictLetter 0 = target) (r : ℕ)
    (htrest : ∀ (x : Fin p) (hx0 : x ≠ 0),
      g.restrictLetter x = rootedCycleZMod ((r : ZMod p) * e ⟨x.val - 1, by
        have hlt : x.val < p := x.isLt
        have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
        omega⟩)) :
    ((rootedCycle p * g) ^ p).restrictLetter 1 = target := by
  rw [restrictLetter_rootedCycle_mul_pow_self (levelStabilizer_mono le_top 1 hg_st) 1,
    list_finRange_reverse_eq (by omega), List.map_cons, List.prod_cons]
  have hhead : g.restrictLetter (1 + lastRay p) = target := by
    rw [lastRay_eq_neg_one, add_neg_cancel, ht0]
  have htail :
      (((List.finRange (p - 1)).reverse.map fun i : Fin (p - 1) ↦
          g.restrictLetter (1 + ⟨i.val, by omega⟩)).prod) = 1 := by
    have hmap :
        ((List.finRange (p - 1)).reverse.map fun i : Fin (p - 1) ↦
          g.restrictLetter (1 + ⟨i.val, by omega⟩)) =
          (List.finRange (p - 1)).reverse.map fun i : Fin (p - 1) ↦
            rootedCycleZMod ((r : ZMod p) * e i) := by
      refine List.map_congr_left fun i _ ↦ ?_
      have h1p : (1 : Fin p).val = 1 := by
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      have hi_lt : i.val < p - 1 := i.isLt
      have hcast_val : (⟨i.val, by omega⟩ : Fin p).val = i.val := rfl
      have hx_val : ((1 : Fin p) + ⟨i.val, by omega⟩).val = 1 + i.val := by
        rw [Fin.val_add, h1p, hcast_val, Nat.mod_eq_of_lt (by omega)]
      have hx0 : (1 : Fin p) + ⟨i.val, by omega⟩ ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        rw [hx_val, Fin.val_zero] at hv
        omega
      rw [htrest _ hx0]
      exact congrArg (fun k : Fin (p - 1) ↦ rootedCycleZMod ((r : ZMod p) * e k))
        (Fin.ext (by dsimp; rw [hx_val]; omega))
    rw [hmap, list_prod_rootedCycleZMod,
      ((List.reverse_perm (List.finRange (p - 1))).map _).sum_eq, ← Fin.sum_univ_def,
      ← Finset.mul_sum, hsum, mul_zero, rootedCycleZMod_zero]
  rw [List.map_map]
  simp only [Function.comp_def]
  rw [hhead, htail, mul_one]

end L5Helpers

section PeriodicMain

variable {p : ℕ} [Fact p.Prime]

private lemma exponent_congruenceQuotient_add_two_ge_of_first_eq_one
    {e : Fin (p - 1) → ZMod p}
    (he : e ≠ 0) (he0 : e ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩ = 1)
    (hsum : ∑ i : Fin (p - 1), e i = 0) {n : ℕ} (hn : 1 ≤ n) :
    Monoid.exponent (CongruenceQuotient (ggsGroup e) n) * p ≤
      Monoid.exponent (CongruenceQuotient (ggsGroup e) (n + 2)) := by
  have hp3 : 3 ≤ p := three_le_of_ne_zero_of_sum_eq_zero he hsum
  have hnc : ¬ IsConstantVec e := not_isConstantVec_of_ne_zero_of_sum_eq_zero he hsum
  obtain ⟨k, g, hk_pos, hexp_n, hord_g⟩ := exists_orderOf_eq_exponent_ggsGroup e hn
  rw [hexp_n]
  obtain ⟨h₀, hh₀_st, hh₀_sec⟩ := restrictLetter_surjective_levelStabilizer_ggsGroup he 0 g.1 g.2
  obtain ⟨js₀, hjs₀⟩ := exists_eq_prod_ggsConj_of_mem_levelStabilizer_one_ggsGroup hh₀_st
  have hfin_step : ∀ (r : ℕ) (g' : TreeAut (Fin p)) (target : ggsGroup e),
      g' ∈ levelStabilizer (ggsGroup e) 1 →
      g'.restrictLetter 0 = target.1 →
      (∀ (x : Fin p) (hx0 : x ≠ 0),
        g'.restrictLetter x = rootedCycleZMod ((r : ZMod p) * e ⟨x.val - 1, by
          have hlt : x.val < p := x.isLt
          have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
          omega⟩)) →
      p ^ k ∣ orderOf (congruenceQuotientMk (ggsGroup e) (n + 1) target) →
      p ^ k * p ≤ Monoid.exponent (CongruenceQuotient (ggsGroup e) (n + 2)) := by
    intro r g' target hg'_st hg'0 hg'rest hdvd1
    let x : ggsGroup e :=
      ⟨rootedCycle p * g', (ggsGroup e).mul_mem (rootedCycle_mem_ggsGroup e) hg'_st.1⟩
    let xp_top := rootedCycle_pow_mul_pow_self_mem_levelStabilizer_one
      (levelStabilizer_mono le_top 1 hg'_st) 1
    have hxp_st : x.1 ^ p ∈ levelStabilizer (ggsGroup e) 1 := by
      refine mem_levelStabilizer_one_iff.mpr ⟨(ggsGroup e).pow_mem x.2 p, ?_⟩
      simpa [x, firstLevelPerm_pow, firstLevelPerm_mul, firstLevelPerm_rootedCycle] using
        (mem_levelStabilizer_one_iff.mp xp_top).2
    have hxp_sec : (x.1 ^ p).restrictLetter 1 = target.1 :=
      prod_finRange_rootedCycle_eq_one hp3 hsum hg'_st target.1 hg'0 r hg'rest
    have hdvd2 : p ^ k ∣
        orderOf (congruenceQuotientMk (ggsGroup e) (n + 2) ⟨x.1 ^ p, hxp_st.1⟩) := by
      have hd :=
        (isSelfSimilar_ggsGroup e).orderOf_congruenceQuotient_restrictLetter_dvd hxp_st 1 (n + 1)
      have ht_sub : (⟨(x.1 ^ p).restrictLetter 1,
          isSelfSimilar_ggsGroup e (x.1 ^ p) hxp_st.1 [1]⟩ : ggsGroup e) = target :=
        Subtype.ext hxp_sec
      rw [ht_sub] at hd
      exact hdvd1.trans hd
    let qx := congruenceQuotientMk (ggsGroup e) (n + 2) x
    have hqxp_eq : congruenceQuotientMk (ggsGroup e) (n + 2) ⟨x.1 ^ p, hxp_st.1⟩ = qx ^ p :=
      (map_pow (congruenceQuotientMk (ggsGroup e) (n + 2)) x p).symm
    rw [hqxp_eq] at hdvd2
    have hp_dvd_qx : p ∣ orderOf qx :=
      ((dvd_pow_self p (by omega)).trans hdvd2).trans (orderOf_pow_dvd p)
    obtain ⟨t, ht⟩ := hp_dvd_qx
    have hqxp_dvd_t : orderOf (qx ^ p) ∣ t :=
      orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, ← ht, pow_orderOf_eq_one])
    have hpk1_dvd_qx : p ^ k * p ∣ orderOf qx := by
      rw [ht, mul_comm p t]
      exact Nat.mul_dvd_mul_right (hdvd2.trans hqxp_dvd_t) p
    have hpos_exp : 0 < Monoid.exponent (CongruenceQuotient (ggsGroup e) (n + 2)) :=
      Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
    exact Nat.le_of_dvd hpos_exp (hpk1_dvd_qx.trans (Monoid.order_dvd_exponent qx))
  by_cases hsym : IsSymmetricVec e
  · have helast : e ⟨p - 2, by omega⟩ = 1 := by
      have h := hsym ⟨p - 2, by omega⟩
      simp only [show p - 2 - (p - 2) = 0 by omega] at h
      rw [h, he0]
    obtain ⟨js, hjs_st, hjs_sec, hjs_sum⟩ := symmPrefixList_props hp3 hsym he0 js₀
    let h := (js.map fun j : Fin p ↦ ggsConj e j.val).prod
    have hh_sec : h.restrictLetter 0 = g.1 := by
      dsimp only [h]
      rw [hjs_sec, ← hjs₀, hh₀_sec]
    have hord_h : p ^ k ∣ orderOf (congruenceQuotientMk (ggsGroup e) (n + 1) ⟨h, hjs_st.1⟩) := by
      have hd := (isSelfSimilar_ggsGroup e).orderOf_congruenceQuotient_restrictLetter_dvd hjs_st 0 n
      have hg_sub : (⟨h.restrictLetter 0, isSelfSimilar_ggsGroup e h hjs_st.1 [0]⟩ : ggsGroup e) =
          g := Subtype.ext hh_sec
      rwa [hg_sub, hord_g] at hd
    obtain ⟨hf1_st, hf1_0, hf1_mid, y, hy_lcs, hf1_last, hy_mod⟩ := f1_prod_properties hp3 he0 js
    let c0 := ggsConj e 0
    let c1 := ggsConj e 1
    have hc0_st : c0 ∈ levelStabilizer (ggsGroup e) 1 := ggsConj_mem_levelStabilizer_one e 0
    have hc1_st : c1 ∈ levelStabilizer (ggsGroup e) 1 := ggsConj_mem_levelStabilizer_one e 1
    let U : TreeAut (Fin p) := ⁅c1, c0⁆
    have hU_st : U ∈ levelStabilizer (ggsGroup e) 1 := by
      dsimp only [U]
      rw [commutatorElement_def]
      exact (levelStabilizer (ggsGroup e) 1).mul_mem ((levelStabilizer (ggsGroup e) 1).mul_mem
        ((levelStabilizer (ggsGroup e) 1).mul_mem hc1_st hc0_st)
        ((levelStabilizer (ggsGroup e) 1).inv_mem hc1_st))
        ((levelStabilizer (ggsGroup e) 1).inv_mem hc0_st)
    have hUr_st : U ^ js.length ∈ levelStabilizer (ggsGroup e) 1 :=
      (levelStabilizer (ggsGroup e) 1).pow_mem hU_st js.length
    have hUr_mem : U ^ js.length ∈ ggsGroup e := hUr_st.1
    have hc0_last : c0.restrictLetter (lastRay p) = directedAutomorphism (lastRay p) e := by
      simp [c0]
    have hc1_0 : c1.restrictLetter 0 = directedAutomorphism (lastRay p) e := by
      have h1 := restrictLetter_ggsConj_self e 1
      have h0 : lastRay p + ((1 : ℤ) : Fin p) = 0 := by rw [Int.cast_one, lastRay_add_one]
      rwa [h0] at h1
    have hc1_last : c1.restrictLetter (lastRay p) = rootedCycle p := by
      have hne1 : lastRay p ≠ lastRay p + ((1 : ℤ) : Fin p) := by
        rw [Int.cast_one, lastRay_add_one]
        intro heq
        have hv := congrArg Fin.val heq
        rw [val_lastRay, Fin.val_zero] at hv
        omega
      have hidx1 : cyclicShiftIdx hne1 = ⟨p - 2, by omega⟩ := by
        ext
        rw [val_cyclicShiftIdx, Int.cast_one, lastRay_add_one, sub_zero, val_lastRay]
        dsimp
        omega
      dsimp only [c1]
      rw [restrictLetter_ggsConj_of_ne e 1 hne1, hidx1, helast, rootedCycleZMod_one]
    have hUr_0 : (U ^ js.length).restrictLetter 0 =
        ⁅directedAutomorphism (lastRay p) e, rootedCycle p⁆ ^ js.length := by
      rw [restrictLetter_pow_of_mem_levelStabilizer_one hU_st]
      dsimp only [U]
      have h0i := (levelStabilizer (ggsGroup e) 1).inv_mem hc0_st
      have h1i := (levelStabilizer (ggsGroup e) 1).inv_mem hc1_st
      simp only [commutatorElement_def]
      rw [restrictLetter_mul_of_mem_levelStabilizer_one h0i,
        restrictLetter_mul_of_mem_levelStabilizer_one h1i,
        restrictLetter_mul_of_mem_levelStabilizer_one hc0_st,
        restrictLetter_inv_of_mem_levelStabilizer_one hc1_st,
        restrictLetter_inv_of_mem_levelStabilizer_one hc0_st,
        hc1_0, restrictLetter_ggsConj_zero_at_zero hp3 he0]
    have hUr_last : (U ^ js.length).restrictLetter (lastRay p) =
        ⁅rootedCycle p, directedAutomorphism (lastRay p) e⁆ ^ js.length := by
      rw [restrictLetter_pow_of_mem_levelStabilizer_one hU_st]
      dsimp only [U]
      have h0i := (levelStabilizer (ggsGroup e) 1).inv_mem hc0_st
      have h1i := (levelStabilizer (ggsGroup e) 1).inv_mem hc1_st
      simp only [commutatorElement_def]
      rw [restrictLetter_mul_of_mem_levelStabilizer_one h0i,
        restrictLetter_mul_of_mem_levelStabilizer_one h1i,
        restrictLetter_mul_of_mem_levelStabilizer_one hc0_st,
        restrictLetter_inv_of_mem_levelStabilizer_one hc1_st,
        restrictLetter_inv_of_mem_levelStabilizer_one hc0_st,
        hc1_last, hc0_last]
    have hUr_mid : ∀ (x : Fin p), x ≠ 0 → x ≠ lastRay p → (U ^ js.length).restrictLetter x = 1 := by
      intro x hx0 hxlast
      rw [restrictLetter_pow_of_mem_levelStabilizer_one hU_st]
      dsimp only [U]
      have h0i := (levelStabilizer (ggsGroup e) 1).inv_mem hc0_st
      have h1i := (levelStabilizer (ggsGroup e) 1).inv_mem hc1_st
      have hne0 : x ≠ lastRay p + ((0 : ℤ) : Fin p) := by simpa using hxlast
      have hne1 : x ≠ lastRay p + ((1 : ℤ) : Fin p) := by rwa [Int.cast_one, lastRay_add_one]
      simp only [commutatorElement_def]
      rw [restrictLetter_mul_of_mem_levelStabilizer_one h0i,
        restrictLetter_mul_of_mem_levelStabilizer_one h1i,
        restrictLetter_mul_of_mem_levelStabilizer_one hc0_st,
        restrictLetter_inv_of_mem_levelStabilizer_one hc1_st,
        restrictLetter_inv_of_mem_levelStabilizer_one hc0_st,
        restrictLetter_ggsConj_of_ne e 1 hne1, restrictLetter_ggsConj_of_ne e 0 hne0,
        ← rootedCycleZMod_neg, ← rootedCycleZMod_neg,
        ← rootedCycleZMod_add, ← rootedCycleZMod_add, ← rootedCycleZMod_add]
      have hsum0 : e (cyclicShiftIdx hne1) + e (cyclicShiftIdx hne0) +
          -e (cyclicShiftIdx hne1) + -e (cyclicShiftIdx hne0) = 0 := by ring
      rw [hsum0, rootedCycleZMod_zero, one_pow]
    let aG : ggsGroup e := ⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩
    let cG : ggsGroup e :=
      ⟨directedAutomorphism (lastRay p) e, directedAutomorphism_lastRay_mem_ggsGroup e⟩
    let hG : ggsGroup e := ⟨h, hjs_st.1⟩
    let xQ := ggsLcsTwoMk e ⁅aG, cG⁆
    let wG : ggsGroup e := (hG * ⁅cG, aG⁆ ^ js.length)⁻¹ * (aG⁻¹ * hG * aG)
    let zG : ggsGroup e := y * ⁅aG, cG⁆ ^ js.length
    have hw_mem : wG.1 ∈ (ggsGroup e).lowerCentralSeries 2 := by
      rw [← ggsLcsTwoMk_eq_one_iff]
      have hw_rew : wG = (⁅cG, aG⁆ ^ js.length)⁻¹ * ⁅hG⁻¹, aG⁻¹⁆ := by
        dsimp only [wG]
        simp only [commutatorElement_def]
        group
      have hha_inv : ggsLcsTwoMk e ⁅hG⁻¹, aG⁻¹⁆ = ggsLcsTwoMk e ⁅hG, aG⁆ := by
        have h1 : ggsLcsTwoMk e ⁅aG⁻¹, hG⁆ ∈ Subgroup.center _ :=
          ggsLcsTwoMk_commutator_mem_center aG⁻¹ hG
        have h2 : ggsLcsTwoMk e ⁅hG, aG⁆ ∈ Subgroup.center _ :=
          ggsLcsTwoMk_commutator_mem_center hG aG
        have hc1 := Subgroup.mem_center_iff.mp h1 (ggsLcsTwoMk e hG)
        have hc2 := Subgroup.mem_center_iff.mp h2 (ggsLcsTwoMk e aG)
        rw [map_commutatorElement, map_inv] at hc1
        rw [map_commutatorElement] at hc2
        rw [map_commutatorElement, map_inv, map_inv]
        calc
          ⁅(ggsLcsTwoMk e hG)⁻¹, (ggsLcsTwoMk e aG)⁻¹⁆
              = (ggsLcsTwoMk e hG)⁻¹ * ⁅(ggsLcsTwoMk e aG)⁻¹, ggsLcsTwoMk e hG⁆ *
                  ggsLcsTwoMk e hG := by
                simp only [commutatorElement_def]
                group
          _ = (ggsLcsTwoMk e hG)⁻¹ *
                (ggsLcsTwoMk e hG * ⁅(ggsLcsTwoMk e aG)⁻¹, ggsLcsTwoMk e hG⁆) := by
                rw [mul_assoc, hc1]
          _ = ⁅(ggsLcsTwoMk e aG)⁻¹, ggsLcsTwoMk e hG⁆ := by group
          _ = (ggsLcsTwoMk e aG)⁻¹ * ⁅ggsLcsTwoMk e hG, ggsLcsTwoMk e aG⁆ *
                ggsLcsTwoMk e aG := by
                simp only [commutatorElement_def]
                group
          _ = (ggsLcsTwoMk e aG)⁻¹ * (ggsLcsTwoMk e aG * ⁅ggsLcsTwoMk e hG, ggsLcsTwoMk e aG⁆) := by
                rw [mul_assoc, hc2]
          _ = ⁅ggsLcsTwoMk e hG, ggsLcsTwoMk e aG⁆ := by group
      have hjs_prod : hG =
          (js.map fun j : Fin p ↦
            (⟨ggsConj e j.val, ggsConj_mem_ggsGroup e j.val⟩ : ggsGroup e)).prod := by
        apply Subtype.ext
        change h = ((js.map fun j : Fin p ↦
          (⟨ggsConj e j.val, ggsConj_mem_ggsGroup e j.val⟩ : ggsGroup e)).prod : TreeAut (Fin p))
        rw [SubmonoidClass.coe_list_prod, List.map_map]
        rfl
      have hca_inv : ggsLcsTwoMk e ⁅cG, aG⁆ = xQ⁻¹ := by
        rw [← map_inv, commutatorElement_inv]
      rw [hw_rew, map_mul, map_inv, map_pow, hca_inv, inv_pow, inv_inv, ← zpow_natCast, hha_inv,
        hjs_prod, ggsLcsTwoMk_commutator_prod_ggsConj_rootedCycle, ← zpow_add, add_neg_cancel,
        zpow_zero]
    have hz_mem : zG.1 ∈ (ggsGroup e).lowerCentralSeries 2 := by
      rw [← ggsLcsTwoMk_eq_one_iff]
      have hy_cast : (((-((js.map fun j : Fin p ↦ (j.val : ℤ)).sum)) : ℤ) : ZMod p) =
          (((-(js.length : ℤ)) : ℤ) : ZMod p) := by
        rw [Int.cast_neg, Int.cast_neg, zmod_intCast_list_sum_fin, ← hjs_sum, Int.cast_natCast]
      have hxQ_eq : xQ ^ (-((js.map fun j : Fin p ↦ (j.val : ℤ)).sum)) =
          xQ ^ (-(js.length : ℤ)) := by
        rw [ggsLcsTwoMk_commutator_rootedCycle_directedAutomorphism_zpow_zmod, hy_cast,
          ← ggsLcsTwoMk_commutator_rootedCycle_directedAutomorphism_zpow_zmod]
      dsimp only [zG]
      rw [map_mul, map_pow, hy_mod helast, hxQ_eq, ← zpow_natCast, ← zpow_add, neg_add_cancel,
        zpow_zero]
    let f3 : TreeAut (Fin p) :=
      wreathMk 1 (fun x ↦ if x = 0 then wG.1 else if x = lastRay p then zG.1⁻¹ else 1)
    have hbp := branchingProduct_lowerCentralSeries_two_le_ggsGroup hnc
    have hf3_bp : f3 ∈ branchingProduct ((ggsGroup e).lowerCentralSeries 2) := by
      rw [mem_branchingProduct_iff_firstLevelPerm]
      refine ⟨firstLevelPerm_wreathMk _ _, fun x ↦ ?_⟩
      rw [restrictLetter_wreathMk]
      split_ifs
      · exact hw_mem
      · exact ((ggsGroup e).lowerCentralSeries 2).inv_mem hz_mem
      · exact ((ggsGroup e).lowerCentralSeries 2).one_mem
    have hf3_st : f3 ∈ levelStabilizer (ggsGroup e) 1 := hbp hf3_bp
    have h0_ne_last : (0 : Fin p) ≠ lastRay p := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [Fin.val_zero, val_lastRay] at hv
      omega
    have hf3_0 : f3.restrictLetter 0 = wG.1 := by
      simp [f3, restrictLetter_wreathMk]
    have hf3_last : f3.restrictLetter (lastRay p) = zG.1⁻¹ := by
      simp [f3, restrictLetter_wreathMk, h0_ne_last.symm]
    have hf3_mid : ∀ x : Fin p, x ≠ 0 → x ≠ lastRay p → f3.restrictLetter x = 1 := by
      intro x hx0 hxlast
      simp [f3, restrictLetter_wreathMk, hx0, hxlast]
    let g' := (js.map (f1Term e)).prod * U ^ js.length * f3
    have hg'_st : g' ∈ levelStabilizer (ggsGroup e) 1 :=
      (levelStabilizer (ggsGroup e) 1).mul_mem
        ((levelStabilizer (ggsGroup e) 1).mul_mem hf1_st hUr_st) hf3_st
    let target : ggsGroup e := aG⁻¹ * hG * aG
    have hg'_0 : g'.restrictLetter 0 = target.1 := by
      dsimp only [g']
      rw [restrictLetter_mul_of_mem_levelStabilizer_one hf3_st,
        restrictLetter_mul_of_mem_levelStabilizer_one hUr_st,
        hf1_0, hUr_0, hf3_0]
      change h * ⁅cG.1, aG.1⁆ ^ js.length *
          ((h * ⁅cG.1, aG.1⁆ ^ js.length)⁻¹ * (aG.1⁻¹ * h * aG.1)) =
        aG.1⁻¹ * h * aG.1
      group
    have hg'_rest : ∀ (x : Fin p) (hx0 : x ≠ 0),
        g'.restrictLetter x = rootedCycleZMod ((js.length : ZMod p) * e ⟨x.val - 1, by
          have hlt : x.val < p := x.isLt
          have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
          omega⟩) := by
      intro x hx0
      dsimp only [g']
      rw [restrictLetter_mul_of_mem_levelStabilizer_one hf3_st,
        restrictLetter_mul_of_mem_levelStabilizer_one hUr_st]
      by_cases hxlast : x = lastRay p
      · subst hxlast
        rw [hf1_last, hUr_last, hf3_last]
        have hsub : (lastRay p).val - 1 = p - 2 := by rw [val_lastRay]; omega
        simp_rw [hsub]
        change rootedCycleZMod ((js.length : ZMod p) * e ⟨p - 2, _⟩) * y.1 *
            ⁅aG.1, cG.1⁆ ^ js.length * (y.1 * ⁅aG.1, cG.1⁆ ^ js.length)⁻¹ = _
        group
      · rw [hf1_mid x hx0 hxlast, hUr_mid x hx0 hxlast, hf3_mid x hx0 hxlast, mul_one, mul_one]
    have hord_target : p ^ k ∣
        orderOf (congruenceQuotientMk (ggsGroup e) (n + 1) target) := by
      have hconj_eq : congruenceQuotientMk (ggsGroup e) (n + 1) target =
          (congruenceQuotientMk (ggsGroup e) (n + 1) aG)⁻¹ *
            congruenceQuotientMk (ggsGroup e) (n + 1) hG *
            congruenceQuotientMk (ggsGroup e) (n + 1) aG := by
        dsimp only [target]
        rw [map_mul, map_mul, map_inv]
      rw [hconj_eq, orderOf_conj_eq]
      exact hord_h
    exact hfin_step js.length g' target hg'_st hg'_0 hg'_rest hord_target
  · have hord_h0 : p ^ k ∣
        orderOf (congruenceQuotientMk (ggsGroup e) (n + 1) ⟨h₀, hh₀_st.1⟩) := by
      have hd := (isSelfSimilar_ggsGroup e).orderOf_congruenceQuotient_restrictLetter_dvd hh₀_st 0 n
      have hg_sub : (⟨h₀.restrictLetter 0, isSelfSimilar_ggsGroup e h₀ hh₀_st.1 [0]⟩ : ggsGroup e) =
          g := Subtype.ext hh₀_sec
      rwa [hg_sub, hord_g] at hd
    obtain ⟨hf1_st, hf1_0, hf1_mid, y, hy_lcs, hf1_last, _⟩ := f1_prod_properties hp3 he0 js₀
    let f2 : TreeAut (Fin p) := wreathMk 1 (fun x ↦ if x = lastRay p then y.1⁻¹ else 1)
    have hbp := branchingProduct_lowerCentralSeries_one_le_ggsGroup hsym
    have hf2_bp : f2 ∈ branchingProduct ((ggsGroup e).lowerCentralSeries 1) := by
      rw [mem_branchingProduct_iff_firstLevelPerm]
      refine ⟨firstLevelPerm_wreathMk _ _, fun x ↦ ?_⟩
      rw [restrictLetter_wreathMk]
      split_ifs
      · exact ((ggsGroup e).lowerCentralSeries 1).inv_mem hy_lcs
      · exact ((ggsGroup e).lowerCentralSeries 1).one_mem
    have hf2_st : f2 ∈ levelStabilizer (ggsGroup e) 1 := hbp hf2_bp
    have h0_ne_last : (0 : Fin p) ≠ lastRay p := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [Fin.val_zero, val_lastRay] at hv
      omega
    have hf2_0 : f2.restrictLetter 0 = 1 := by
      simp [f2, restrictLetter_wreathMk, h0_ne_last]
    have hf2_last : f2.restrictLetter (lastRay p) = y.1⁻¹ := by
      simp [f2, restrictLetter_wreathMk]
    have hf2_mid : ∀ x : Fin p, x ≠ lastRay p → f2.restrictLetter x = 1 := by
      intro x hx
      simp [f2, restrictLetter_wreathMk, hx]
    let g' := (js₀.map (f1Term e)).prod * f2
    have hg'_st : g' ∈ levelStabilizer (ggsGroup e) 1 :=
      (levelStabilizer (ggsGroup e) 1).mul_mem hf1_st hf2_st
    let target : ggsGroup e := ⟨h₀, hh₀_st.1⟩
    have hg'_0 : g'.restrictLetter 0 = target.1 := by
      dsimp only [g', target]
      rw [restrictLetter_mul_of_mem_levelStabilizer_one hf2_st, hf1_0, hf2_0, mul_one, ← hjs₀]
    have hg'_rest : ∀ (x : Fin p) (hx0 : x ≠ 0),
        g'.restrictLetter x = rootedCycleZMod ((js₀.length : ZMod p) * e ⟨x.val - 1, by
          have hlt : x.val < p := x.isLt
          have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (Fin.ext h)
          omega⟩) := by
      intro x hx0
      dsimp only [g']
      rw [restrictLetter_mul_of_mem_levelStabilizer_one hf2_st]
      by_cases hxlast : x = lastRay p
      · subst hxlast
        rw [hf1_last, hf2_last, mul_assoc, mul_inv_cancel, mul_one]
        have hsub : (lastRay p).val - 1 = p - 2 := by rw [val_lastRay]; omega
        simp_rw [hsub]
      · rw [hf1_mid x hx0 hxlast, hf2_mid x hxlast, mul_one]
    exact hfin_step js₀.length g' target hg'_st hg'_0 hg'_rest hord_h0

/-- Inductive growth lower bound for periodic GGS-groups: if $e \ne 0$ and $\sum_i e_i = 0$ over a
prime $p$, then $\exp(G_{n+2}) \ge \exp(G_n) \cdot p$ for every $n \ge 1$. -/
theorem exponent_congruenceQuotient_add_two_ge_ggsGroup
    {e : Fin (p - 1) → ZMod p} (he : e ≠ 0) (hsum : ∑ i : Fin (p - 1), e i = 0)
    {n : ℕ} (hn : 1 ≤ n) :
    Monoid.exponent (CongruenceQuotient (ggsGroup e) n) * p ≤
      Monoid.exponent (CongruenceQuotient (ggsGroup e) (n + 2)) := by
  obtain ⟨f, e', he'0, hconj, hsum_iff, -, -⟩ := exists_conj_ggsGroup_first_eq_one he
  have he' : e' ≠ 0 := fun h0 ↦ by
    have hv := congrFun h0 ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩
    rw [he'0, Pi.zero_apply] at hv
    exact one_ne_zero hv
  have hsum' : ∑ i : Fin (p - 1), e' i = 0 := hsum_iff.mp hsum
  have hle := exponent_congruenceQuotient_add_two_ge_of_first_eq_one he' he'0 hsum' hn
  rwa [← hconj, exponent_congruenceQuotient_map_conj, exponent_congruenceQuotient_map_conj] at hle

/-- Inductive growth lower bound for any periodic GGS-group $G$ over a prime $p$:
$\exp(G_{n+2}) \ge \exp(G_n) \cdot p$ for every $n \ge 1$. -/
theorem exponent_congruenceQuotient_add_two_ge_of_isGgsGroup_of_isMulTorsion
    {G : Subgroup (TreeAut (Fin p))} (hG : IsGgsGroup G) (htor : IsMulTorsion G)
    {n : ℕ} (hn : 1 ≤ n) :
    Monoid.exponent (CongruenceQuotient G n) * p ≤
      Monoid.exponent (CongruenceQuotient G (n + 2)) := by
  obtain ⟨e, he, rfl⟩ := isGgsGroup_iff_exists_ne_zero.mp hG
  exact exponent_congruenceQuotient_add_two_ge_ggsGroup he
    ((isMulTorsion_ggsGroup_iff he).mp htor) hn

end PeriodicMain

/-! ### 3. Exact Congruence Exponents, Theorem A, and Asymptotic Limits -/

section TheoremA

variable {p : ℕ} [Fact p.Prime]

/-- Exact congruence quotient exponent formula for periodic GGS-groups: for any periodic GGS-group
$G$ over a prime $p$ and every $n \ge 1$, $\exp(G_n) = p^{\lfloor (n + 1) / 2 \rfloor}$. -/
theorem exponent_congruenceQuotient_of_isGgsGroup_of_isMulTorsion
    {G : Subgroup (TreeAut (Fin p))} (hG : IsGgsGroup G) (htor : IsMulTorsion G)
    {n : ℕ} (hn : 1 ≤ n) :
    Monoid.exponent (CongruenceQuotient G n) = p ^ ((n + 1) / 2) := by
  refine le_antisymm
    (exponent_congruenceQuotient_of_isMultiEgsGroup_le_of_isMulTorsion hG.isMultiEgsGroup htor hn)
    ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · exact absurd hn (by omega)
    · rw [show (1 + 1) / 2 = 1 from rfl, pow_one,
        hG.isMultiEgsGroup.exponent_congruenceQuotient_one]
    · rw [show (2 + 1) / 2 = 1 from rfl, pow_one,
        exponent_congruenceQuotient_of_isGgsGroup_two_of_isMulTorsion hG htor]
    · have hih := ih (m + 1) (by omega) (by omega)
      have hstep := exponent_congruenceQuotient_add_two_ge_of_isGgsGroup_of_isMulTorsion hG htor
        (show 1 ≤ m + 1 by omega)
      have hdiv : (m + 3 + 1) / 2 = (m + 1 + 1) / 2 + 1 := by omega
      rw [show m + 3 = (m + 1) + 2 by omega, hdiv, pow_succ]
      exact (Nat.mul_le_mul_right p hih).trans hstep

/-- Exact congruence quotient exponent formula for periodic multi-EGS-groups: for any periodic
multi-EGS-group $K$ over a prime $p$ and every $n \ge 1$,
$\exp(K_n) = p^{\lfloor (n + 1) / 2 \rfloor}$. -/
theorem exponent_congruenceQuotient_of_isMultiEgsGroup_of_isMulTorsion
    {K : Subgroup (TreeAut (Fin p))} (hK : IsMultiEgsGroup K) (htor : IsMulTorsion K)
    {n : ℕ} (hn : 1 ≤ n) :
    Monoid.exponent (CongruenceQuotient K n) = p ^ ((n + 1) / 2) := by
  refine le_antisymm (exponent_congruenceQuotient_of_isMultiEgsGroup_le_of_isMulTorsion hK htor hn)
    ?_
  obtain ⟨E, ⟨j, hj⟩, rfl⟩ := hK
  have hex : ∃ e ∈ E j, e ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hj
    ext v
    simp only [Submodule.mem_bot]
    exact ⟨hall v, fun hv ↦ hv ▸ (E j).zero_mem⟩
  obtain ⟨e, heE, he_ne⟩ := hex
  have hsum : ∑ i : Fin (p - 1), e i = 0 :=
    mem_zeroSumHyperplane_iff.mp ((isMulTorsion_multiEgsGroup_iff E).mp htor j heE)
  have hG : IsGgsGroup (ggsGroup e) := isGgsGroup_iff_exists_ne_zero.mpr ⟨e, he_ne, rfl⟩
  have hG_tor : IsMulTorsion (ggsGroup e) := (isMulTorsion_ggsGroup_iff he_ne).mpr hsum
  let H := Subgroup.closure ({rootedCycle p, directedAutomorphism j e} : Set (TreeAut (Fin p)))
  have hHK : H ≤ multiEgsGroup E := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg'
    · exact rootedCycle_mem_multiEgsGroup E
    · exact Set.mem_singleton_iff.mp hg' ▸ directedAutomorphism_mem_multiEgsGroup heE
  rw [← exponent_congruenceQuotient_of_isGgsGroup_of_isMulTorsion hG hG_tor hn,
    ← exponent_congruenceQuotient_closure_directedAutomorphism_eq_ggsGroup j e n]
  exact exponent_congruenceQuotient_le_of_le hHK n

/-- Exact formula for congruence quotient exponents of every multi-EGS-group:
for any multi-EGS-group $K$ over a prime $p$ and every $n \ge 1$, $\exp(K_n) =
p^{\lfloor (n + 1) / 2 \rfloor}$ when $K$ is periodic and $\exp(K_n) = p^n$ otherwise. -/
theorem exponent_congruenceQuotient_of_isMultiEgsGroup
    {K : Subgroup (TreeAut (Fin p))} (hK : IsMultiEgsGroup K) {n : ℕ} (hn : 1 ≤ n) :
    (IsMulTorsion K → Monoid.exponent (CongruenceQuotient K n) = p ^ ((n + 1) / 2)) ∧
    (¬ IsMulTorsion K → Monoid.exponent (CongruenceQuotient K n) = p ^ n) :=
  ⟨fun htor ↦ exponent_congruenceQuotient_of_isMultiEgsGroup_of_isMulTorsion hK htor hn,
   fun hnp ↦ exponent_congruenceQuotient_of_isMultiEgsGroup_of_not_isMulTorsion hK hnp hn⟩

/-- Every multi-EGS-group over a prime $p$ fails to have finite exponent. -/
theorem not_exponentExists_of_isMultiEgsGroup
    {K : Subgroup (TreeAut (Fin p))} (hK : IsMultiEgsGroup K) :
    ¬ Monoid.ExponentExists K := by
  intro hex
  set E := Monoid.exponent K
  let n := 2 * E + 1
  have hn : 1 ≤ n := by omega
  have hpow_le : p ^ (E + 1) ≤ Monoid.exponent (CongruenceQuotient K n) := by
    have hdiv : (n + 1) / 2 = E + 1 := by omega
    by_cases htor : IsMulTorsion K
    · rw [(exponent_congruenceQuotient_of_isMultiEgsGroup hK hn).1 htor, hdiv]
    · rw [(exponent_congruenceQuotient_of_isMultiEgsGroup hK hn).2 htor]
      exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
  have hdvd : Monoid.exponent (CongruenceQuotient K n) ∣ E :=
    MonoidHom.exponent_dvd (congruenceQuotientMk_surjective K n)
  have hle : Monoid.exponent (CongruenceQuotient K n) ≤ E :=
    Nat.le_of_dvd hex.exponent_pos hdvd
  have h2_le : 2 ^ (E + 1) ≤ p ^ (E + 1) :=
    Nat.pow_le_pow_left (Fact.out : p.Prime).two_le (E + 1)
  have hlt : E < 2 ^ (E + 1) := (Nat.lt_succ_self E).trans_le (Nat.lt_two_pow_self.le)
  exact absurd (hlt.trans_le (h2_le.trans (hpow_le.trans hle))) (lt_irrefl E)

/-- For every multi-EGS-group $K$ over a prime $p$, the sequence of congruence quotient exponents
$\exp(K_n)$ diverges to $\infty$ as $n \to \infty$. -/
theorem tendsto_exponent_congruenceQuotient_atTop_of_isMultiEgsGroup
    {K : Subgroup (TreeAut (Fin p))} (hK : IsMultiEgsGroup K) :
    Filter.Tendsto (fun n ↦ Monoid.exponent (CongruenceQuotient K n))
      Filter.atTop Filter.atTop :=
  tendsto_exponent_congruenceQuotient_atTop (not_exponentExists_of_isMultiEgsGroup hK)

/-- Every multi-EGS-group $K$ over a prime $p$ has extended-natural exponent
$\exp_{\mathbb{N}_\infty}(K) = \top$. -/
theorem enatExponent_eq_top_of_isMultiEgsGroup
    {K : Subgroup (TreeAut (Fin p))} (hK : IsMultiEgsGroup K) :
    Monoid.enatExponent K = ⊤ :=
  Monoid.enatExponent_eq_top_iff.mpr (not_exponentExists_of_isMultiEgsGroup hK)

/-- Limit identity $\exp_{\mathbb{N}_\infty}(K) = \lim_{n \to \infty} \exp_{\mathbb{N}_\infty}(K_n)
= \top$ for every multi-EGS-group $K$. -/
theorem tendsto_enatExponent_congruenceQuotient_of_isMultiEgsGroup
    {K : Subgroup (TreeAut (Fin p))} (hK : IsMultiEgsGroup K) :
    Filter.Tendsto (fun n ↦ Monoid.enatExponent (CongruenceQuotient K n))
      Filter.atTop (nhds ⊤) := by
  rw [← enatExponent_eq_top_of_isMultiEgsGroup hK]
  exact tendsto_enatExponent_congruenceQuotient K

end TheoremA

/-! ### 4. Joint Non-Vacuity Witnesses Across Periodic and Non-Periodic Branches -/

section ConcreteWitnesses

/-- Joint witness for the periodic non-symmetric branch at $p = 3$: `guptaSidkiGroup 3` is a
periodic GGS-group with non-symmetric defining vector whose depth-$n$ congruence quotient has exact
exponent $3^{\lfloor (n + 1) / 2 \rfloor}$ for all $n \ge 1$. -/
theorem exponent_congruenceQuotient_guptaSidkiGroup_three {n : ℕ} (hn : 1 ≤ n) :
    IsGgsGroup (guptaSidkiGroup 3 (le_refl 3)) ∧
    IsMultiEgsGroup (guptaSidkiGroup 3 (le_refl 3)) ∧
    IsMulTorsion (guptaSidkiGroup 3 (le_refl 3)) ∧
    ¬ IsSymmetricVec (guptaSidkiVec 3 (le_refl 3)) ∧
    Monoid.exponent (CongruenceQuotient (guptaSidkiGroup 3 (le_refl 3)) n) =
      3 ^ ((n + 1) / 2) := by
  have hG := isGgsGroup_guptaSidkiGroup 3 (le_refl 3)
  have hK := hG.isMultiEgsGroup
  have htor : IsMulTorsion (guptaSidkiGroup 3 (le_refl 3)) := by
    rw [guptaSidkiGroup_def, isMulTorsion_ggsGroup_iff (guptaSidkiVec_ne_zero 3 (le_refl 3))]
    exact sum_guptaSidkiVec 3 (le_refl 3)
  have hnc : ¬ IsConstantVec (guptaSidkiVec 3 (le_refl 3)) :=
    not_isConstantVec_of_ne_zero_of_sum_eq_zero (guptaSidkiVec_ne_zero 3 (le_refl 3))
      (sum_guptaSidkiVec 3 (le_refl 3))
  have hns := not_isSymmetricVec_of_eq_three_of_not_isConstantVec rfl hnc
  exact ⟨hG, hK, htor, hns, (exponent_congruenceQuotient_of_isMultiEgsGroup hK hn).1 htor⟩

/-- Joint witness for the periodic symmetric non-constant branch at $p = 5$: the GGS-group
with defining vector $(1, -1, -1, 1) \in (\mathbb{F}_5)^4$ is periodic and symmetric (yet not
constant), and satisfies $\exp(G_n) = 5^{\lfloor (n + 1) / 2 \rfloor}$ for all $n \ge 1$. -/
theorem exponent_congruenceQuotient_symmFiveGgsGroup {n : ℕ} (hn : 1 ≤ n) :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let e : Fin (5 - 1) → ZMod 5 := fun i ↦ if i.val = 0 ∨ i.val = 3 then 1 else -1
    IsGgsGroup (ggsGroup e) ∧ IsMultiEgsGroup (ggsGroup e) ∧ IsMulTorsion (ggsGroup e) ∧
      IsSymmetricVec e ∧ ¬ IsConstantVec e ∧
      Monoid.exponent (CongruenceQuotient (ggsGroup e) n) = 5 ^ ((n + 1) / 2) := by
  intro h5 e
  have : Fact (Nat.Prime 5) := h5
  have he : e ≠ 0 := by
    intro h0
    have hv := congrFun h0 ⟨0, by omega⟩
    simp [e] at hv
  have hsum : ∑ i : Fin (5 - 1), e i = 0 := by
    change ∑ i : Fin 4, e i = 0
    rw [Fin.sum_univ_four]
    simp [e]
  have hsym : IsSymmetricVec e := by
    intro i
    fin_cases i <;> simp [e]
  have hnc : ¬ IsConstantVec e := not_isConstantVec_of_ne_zero_of_sum_eq_zero he hsum
  have hG : IsGgsGroup (ggsGroup e) := isGgsGroup_iff_exists_ne_zero.mpr ⟨e, he, rfl⟩
  have hK := hG.isMultiEgsGroup
  have htor : IsMulTorsion (ggsGroup e) := (isMulTorsion_ggsGroup_iff he).mpr hsum
  exact ⟨hG, hK, htor, hsym, hnc,
    (exponent_congruenceQuotient_of_isMultiEgsGroup hK hn).1 htor⟩

/-- Joint witness for the non-periodic branch at $p = 3$: the GGS-group with defining vector
$(1, 1) \in (\mathbb{F}_3)^2$ is non-periodic and satisfies $\exp(G_n) = 3^n$ for all $n \ge 1$. -/
theorem exponent_congruenceQuotient_nonPeriodicThreeGgsGroup {n : ℕ} (hn : 1 ≤ n) :
    let e : Fin (3 - 1) → ZMod 3 := fun _ ↦ 1
    IsGgsGroup (ggsGroup e) ∧ IsMultiEgsGroup (ggsGroup e) ∧ ¬ IsMulTorsion (ggsGroup e) ∧
      Monoid.exponent (CongruenceQuotient (ggsGroup e) n) = 3 ^ n := by
  intro e
  have he : e ≠ 0 := by
    intro h0
    have hv := congrFun h0 ⟨0, by omega⟩
    simp [e] at hv
  have hsum : ∑ i : Fin (3 - 1), e i ≠ 0 := by
    dsimp only [e]
    decide
  have hG : IsGgsGroup (ggsGroup e) := isGgsGroup_iff_exists_ne_zero.mpr ⟨e, he, rfl⟩
  have hK := hG.isMultiEgsGroup
  have hnp : ¬ IsMulTorsion (ggsGroup e) := mt (isMulTorsion_ggsGroup_iff he).mp hsum
  exact ⟨hG, hK, hnp, (exponent_congruenceQuotient_of_isMultiEgsGroup hK hn).2 hnp⟩

end ConcreteWitnesses

end Papers.arxiv_2403_13715
