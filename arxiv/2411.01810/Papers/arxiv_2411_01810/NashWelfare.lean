module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoga Mahara, "A Polynomial-Time Algorithm
   for Fair and Efficient Allocation with a Fixed Number of Agents", arXiv:2411.01810v1,
   https://arxiv.org/abs/2411.01810v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01810.Termination
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Nash Social Welfare Approximation (Appendix A)

Formalizes Appendix A (**Lemma A.1** and **Theorem 1.2**, `main.tex:803-833`) of Ryoga Mahara,
*A Polynomial-Time Algorithm for Fair and Efficient Allocation with a Fixed Number of Agents*
(`arXiv:2411.01810`):

* **Lemma A.1 (`lem:id`, Barman–Krishnamurthy–Vaish 2018 Lemma 3.4)**: `lem_id_ef1_nsw_approx`,
  proved unconditionally under standard Lean axioms via bundle-splitting, exponential decoupling,
  and convexity of `Real.exp`.
* **Theorem 1.2 (Hall instances)**: `nsw_approx_of_pEF1_and_mbb` and `thm_nash_of_hall`
  (`main.tex:809-833`).
-/

public section

namespace Papers.arxiv_2411_01810

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Lemma A.1 (`lem:id`, `main.tex:805-807`): EF1 gives `e^{1/e}`-NSW on identical goods -/

section IdenticalNSW

/-- Identical additive valuation where every agent values each good `g` at `v g`. -/
@[expose] def identicalValuation (n m : ℕ) (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) :
    AdditiveValuation n m ℝ where
  weight _ g := v g
  weight_nonneg _ g := hv g

@[simp] theorem identicalValuation_weight (n m : ℕ) (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g)
    (i : Fin n) (g : Fin m) : (identicalValuation n m v hv).weight i g = v g :=
  rfl

/-- Convexity inequality `exp(u - 1) ≤ u * exp(1 / e)` for `u ∈ [1 / e, 1 + 1 / e]`. -/
private theorem exp_sub_one_le_mul_exp_inv_e {u : ℝ}
    (hlo : Real.exp (-1) ≤ u) (hhi : u ≤ 1 + Real.exp (-1)) :
    Real.exp (u - 1) ≤ u * Real.exp (Real.exp (-1)) := by
  set a : ℝ := Real.exp (-1)
  have ha_pos : 0 < a := Real.exp_pos (-1)
  set t : ℝ := u - a
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1 := by linarith
  have h1t0 : 0 ≤ 1 - t := by linarith
  have hsum : (1 - t) + t = 1 := by ring
  have hcomb : u - 1 = (1 - t) * (a - 1) + t * a := by
    dsimp only [t]
    ring
  have hconv := convexOn_exp.2 (Set.mem_univ (a - 1)) (Set.mem_univ a) h1t0 ht0 hsum
  simp only [smul_eq_mul] at hconv
  rw [hcomb]
  have hleft : Real.exp (a - 1) = a * Real.exp a := by
    rw [sub_eq_add_neg, Real.exp_add, mul_comm]
  have hright : Real.exp a ≤ (1 + a) * Real.exp a := by
    have h1 : (1 : ℝ) ≤ 1 + a := by linarith
    simpa using mul_le_mul_of_nonneg_right h1 (Real.exp_pos a).le
  calc
    Real.exp ((1 - t) * (a - 1) + t * a)
        ≤ (1 - t) * Real.exp (a - 1) + t * Real.exp a := hconv
    _ ≤ (1 - t) * (a * Real.exp a) + t * ((1 + a) * Real.exp a) := by
      rw [hleft]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hright ht0)
    _ = ((1 - t) * a + t * (1 + a)) * Real.exp a := by ring
    _ = u * Real.exp a := by dsimp only [t]; ring

/-- Splitting step for large goods: given any disjoint family `U : Fin n → Finset (Fin m)` covering
`L` (`L.card < n`) and nonnegative small-good weights `z : Fin n → ℝ`, we can split every bundle
holding `≥ 2` goods of `L` into singletons without decreasing the product or changing `∑ z`. -/
private theorem split_large_goods {n m : ℕ} {v : Fin m → ℝ} (hv : ∀ g, 0 ≤ v g)
    {L : Finset (Fin m)} (hL_lt : L.card < n)
    (U : Fin n → Finset (Fin m))
    (hU_disj : ∀ i j : Fin n, i ≠ j → Disjoint (U i) (U j))
    (hU_cov : Finset.univ.biUnion U = L)
    (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∃ (U' : Fin n → Finset (Fin m)) (z' : Fin n → ℝ),
      (∀ i j : Fin n, i ≠ j → Disjoint (U' i) (U' j)) ∧
      Finset.univ.biUnion U' = L ∧
      (∀ i : Fin n, (U' i).card ≤ 1) ∧
      (∀ i : Fin n, 0 ≤ z' i) ∧
      (∑ i : Fin n, z' i = ∑ i : Fin n, z i) ∧
      ∏ i : Fin n, ((∑ g ∈ U i, v g) + z i) ≤ ∏ i : Fin n, ((∑ g ∈ U' i, v g) + z' i) := by
  classical
  suffices h : ∀ (E : ℕ) (U : Fin n → Finset (Fin m)) (z : Fin n → ℝ),
      (∑ i : Fin n, ((U i).card - 1)) = E →
      (∀ i j : Fin n, i ≠ j → Disjoint (U i) (U j)) →
      Finset.univ.biUnion U = L →
      (∀ i : Fin n, 0 ≤ z i) →
      ∃ (U' : Fin n → Finset (Fin m)) (z' : Fin n → ℝ),
        (∀ i j : Fin n, i ≠ j → Disjoint (U' i) (U' j)) ∧
        Finset.univ.biUnion U' = L ∧
        (∀ i : Fin n, (U' i).card ≤ 1) ∧
        (∀ i : Fin n, 0 ≤ z' i) ∧
        (∑ i : Fin n, z' i = ∑ i : Fin n, z i) ∧
        ∏ i : Fin n, ((∑ g ∈ U i, v g) + z i) ≤ ∏ i : Fin n, ((∑ g ∈ U' i, v g) + z' i) by
    exact h _ U z rfl hU_disj hU_cov hz
  intro E
  induction E using Nat.strong_induction_on with
  | ind E ih =>
    intro U z hE hdisj hcov hz
    by_cases hE0 : E = 0
    · refine ⟨U, z, hdisj, hcov, fun i => ?_, hz, rfl, le_rfl⟩
      have h0 : (U i).card - 1 = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans (hE.trans hE0).le)
      omega
    · have hex_ge2 : ∃ i : Fin n, 2 ≤ (U i).card := by
        by_contra hall
        push Not at hall
        have hsum0 : ∑ i : Fin n, ((U i).card - 1) = 0 :=
          Finset.sum_eq_zero fun i _ => by have := hall i; omega
        exact hE0 (hE.symm.trans hsum0)
      obtain ⟨i₀, hi₀_card⟩ := hex_ge2
      have hex_empty : ∃ j : Fin n, U j = ∅ := by
        by_contra hall
        push Not at hall
        have hge : ∀ j : Fin n, 1 ≤ (U j).card := fun j => Finset.card_pos.2 (hall j)
        have hsum_ge : n ≤ ∑ j : Fin n, (U j).card := by
          calc
            n = ∑ _j : Fin n, 1 := by simp
            _ ≤ ∑ j : Fin n, (U j).card := Finset.sum_le_sum fun j _ => hge j
        have hcard_L : L.card = ∑ j : Fin n, (U j).card := by
          rw [← hcov, Finset.card_biUnion]
          intro a _ b _ hab
          exact hdisj a b hab
        omega
      obtain ⟨j₀, hj₀_emp⟩ := hex_empty
      have hij : i₀ ≠ j₀ := fun hEq => by
        rw [hEq, hj₀_emp] at hi₀_card
        simp at hi₀_card
      obtain ⟨g₁, hg₁⟩ := Finset.card_pos.1 (by omega : 0 < (U i₀).card)
      let Urem := U i₀ \ {g₁}
      let Av := v g₁
      let Bv := ∑ g ∈ Urem, v g
      have hAv : 0 ≤ Av := hv g₁
      have hBv : 0 ≤ Bv := Finset.sum_nonneg fun g _ => hv g
      have hUi₀_sum : ∑ g ∈ U i₀, v g = Av + Bv := by
        have hins : insert g₁ Urem = U i₀ := by
          ext x
          simp only [Urem, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨fun h => h.elim (fun he => he ▸ hg₁) And.left,
            fun hx => if h : x = g₁ then Or.inl h else Or.inr ⟨hx, h⟩⟩
        rw [← hins, Finset.sum_insert (by simp [Urem])]
      let U1 : Fin n → Finset (Fin m) :=
        fun k => if k = i₀ then {g₁} else if k = j₀ then Urem else U k
      let z1 : Fin n → ℝ := fun k =>
        if k = i₀ then (if Bv ≤ z j₀ then Bv + z i₀ else z i₀ + z j₀)
        else if k = j₀ then (if Bv ≤ z j₀ then z j₀ - Bv else 0)
        else z k
      have hU1_disj : ∀ a b : Fin n, a ≠ b → Disjoint (U1 a) (U1 b) := by
        intro a b hab
        dsimp only [U1]
        have hdisj_g1 : Disjoint ({g₁} : Finset (Fin m)) Urem := by simp [Urem]
        have hsub1 : ({g₁} : Finset (Fin m)) ⊆ U i₀ := Finset.singleton_subset_iff.2 hg₁
        have hsub2 : Urem ⊆ U i₀ := Finset.sdiff_subset
        by_cases ha1 : a = i₀
        · by_cases hb1 : b = i₀
          · exact (hab (ha1.trans hb1.symm)).elim
          · by_cases hb2 : b = j₀
            · rw [ite_eq_left ha1, ite_eq_right hb1, ite_eq_left hb2]; exact hdisj_g1
            · rw [ite_eq_left ha1, ite_eq_right hb1, ite_eq_right hb2]
              exact (hdisj i₀ b (fun h => hb1 h.symm)).mono_left hsub1
        · by_cases ha2 : a = j₀
          · by_cases hb1 : b = i₀
            · rw [ite_eq_right ha1, ite_eq_left ha2, ite_eq_left hb1]; exact hdisj_g1.symm
            · by_cases hb2 : b = j₀
              · exact (hab (ha2.trans hb2.symm)).elim
              · rw [ite_eq_right ha1, ite_eq_left ha2, ite_eq_right hb1, ite_eq_right hb2]
                exact (hdisj i₀ b (fun h => hb1 h.symm)).mono_left hsub2
          · by_cases hb1 : b = i₀
            · rw [ite_eq_right ha1, ite_eq_right ha2, ite_eq_left hb1]
              exact (hdisj a i₀ ha1).mono_right hsub1
            · by_cases hb2 : b = j₀
              · rw [ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb1, ite_eq_left hb2]
                exact (hdisj a i₀ ha1).mono_right hsub2
              · rw [ite_eq_right ha1, ite_eq_right ha2, ite_eq_right hb1, ite_eq_right hb2]
                exact hdisj a b hab
      have hU1_cov : Finset.univ.biUnion U1 = L := by
        rw [← hcov]
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, U1]
        constructor
        · rintro ⟨k, hk⟩
          split_ifs at hk with hk1 hk2
          · exact ⟨i₀, Finset.singleton_subset_iff.2 hg₁ hk⟩
          · exact ⟨i₀, Finset.sdiff_subset hk⟩
          · exact ⟨k, hk⟩
        · rintro ⟨k, hk⟩
          by_cases hki : k = i₀
          · subst hki
            by_cases hgg : g = g₁
            · exact ⟨k, by simp [hgg]⟩
            · exact ⟨j₀, by simp [hij.symm, Urem, hk, hgg]⟩
          · by_cases hkj : k = j₀
            · rw [hkj, hj₀_emp] at hk
              exact (Finset.notMem_empty g hk).elim
            · exact ⟨k, by simp [hki, hkj, hk]⟩
      have hz1_nn : ∀ k : Fin n, 0 ≤ z1 k := by
        intro k
        dsimp only [z1]
        split_ifs <;> linarith [hz i₀, hz j₀, hz k]
      have hz1_sum : ∑ k : Fin n, z1 k = ∑ k : Fin n, z k := by
        have hpair : ∀ f : Fin n → ℝ,
            ∑ k : Fin n, f k = f i₀ + f j₀ +
              ∑ k ∈ (Finset.univ.erase j₀).erase i₀, f k := fun f => by
          rw [← Finset.add_sum_erase _ f (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i₀⟩)]
          ring
        rw [hpair z1, hpair z]
        have hrest : ∑ k ∈ (Finset.univ.erase j₀).erase i₀, z1 k =
            ∑ k ∈ (Finset.univ.erase j₀).erase i₀, z k := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k ≠ i₀ := (Finset.mem_erase.1 hk).1
          have hkj : k ≠ j₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          simp [z1, hki, hkj]
        rw [hrest]
        simp only [z1, ite_true, ite_eq_right hij.symm]
        split_ifs <;> ring
      have hprod_le : ∏ k : Fin n, ((∑ g ∈ U k, v g) + z k) ≤
          ∏ k : Fin n, ((∑ g ∈ U1 k, v g) + z1 k) := by
        have hpair : ∀ f : Fin n → ℝ,
            ∏ k : Fin n, f k = f i₀ * f j₀ *
              ∏ k ∈ (Finset.univ.erase j₀).erase i₀, f k := fun f => by
          rw [← Finset.mul_prod_erase _ f (Finset.mem_univ j₀),
            ← Finset.mul_prod_erase _ f (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i₀⟩)]
          ring
        rw [hpair, hpair]
        have hrest_eq : ∏ k ∈ (Finset.univ.erase j₀).erase i₀, ((∑ g ∈ U k, v g) + z k) =
            ∏ k ∈ (Finset.univ.erase j₀).erase i₀, ((∑ g ∈ U1 k, v g) + z1 k) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hki : k ≠ i₀ := (Finset.mem_erase.1 hk).1
          have hkj : k ≠ j₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          simp [U1, z1, hki, hkj]
        have hrest_nn : 0 ≤ ∏ k ∈ (Finset.univ.erase j₀).erase i₀,
            ((∑ g ∈ U1 k, v g) + z1 k) :=
          Finset.prod_nonneg fun k _ =>
            add_nonneg (Finset.sum_nonneg fun g _ => hv g) (hz1_nn k)
        rw [hrest_eq]
        refine mul_le_mul_of_nonneg_right ?_ hrest_nn
        simp only [U1, z1, ite_true, ite_eq_right hij.symm, Finset.sum_singleton, hj₀_emp,
          Finset.sum_empty, zero_add, hUi₀_sum]
        change (Av + Bv + z i₀) * z j₀ ≤
          (Av + if Bv ≤ z j₀ then Bv + z i₀ else z i₀ + z j₀) *
            (Bv + if Bv ≤ z j₀ then z j₀ - Bv else 0)
        split_ifs with hle
        · nlinarith
        · push Not at hle
          nlinarith [hz i₀, hz j₀]
      have hE1_lt : (∑ k : Fin n, ((U1 k).card - 1)) < E := by
        have hpair : ∀ f : Fin n → ℕ,
            ∑ k : Fin n, f k = f i₀ + f j₀ +
              ∑ k ∈ (Finset.univ.erase j₀).erase i₀, f k := fun f => by
          rw [← Finset.add_sum_erase _ f (Finset.mem_univ j₀),
            ← Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i₀⟩)]
          omega
        rw [← hE, hpair (fun k => (U1 k).card - 1), hpair (fun k => (U k).card - 1)]
        have hrest : ∑ k ∈ (Finset.univ.erase j₀).erase i₀, ((U1 k).card - 1) =
            ∑ k ∈ (Finset.univ.erase j₀).erase i₀, ((U k).card - 1) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hki : k ≠ i₀ := (Finset.mem_erase.1 hk).1
          have hkj : k ≠ j₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          simp [U1, hki, hkj]
        rw [hrest]
        simp only [U1, ite_true, ite_eq_right hij.symm, Finset.card_singleton, hj₀_emp,
          Finset.card_empty]
        have hrem_card : Urem.card = (U i₀).card - 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hg₁),
            Finset.card_singleton]
        rw [hrem_card]
        omega
      obtain ⟨U', z', h1, h2, h3, h4, h5, h6⟩ :=
        ih _ hE1_lt U1 z1 rfl hU1_disj hU1_cov hz1_nn
      exact ⟨U', z', h1, h2, h3, h4, h5.trans hz1_sum, hprod_le.trans h6⟩

/-- For a disjoint partition `U` of `L` with all parts of size `≤ 1`, the product of singleton
sums over nonempty parts equals `∏ g ∈ L, v g`, and the number of nonempty parts equals `L.card`.
-/
private theorem prod_singleton_partition {n m : ℕ} {v : Fin m → ℝ} {L : Finset (Fin m)}
    {U : Fin n → Finset (Fin m)}
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (U i) (U j))
    (hcov : Finset.univ.biUnion U = L)
    (hle1 : ∀ i : Fin n, (U i).card ≤ 1) :
    let H := Finset.univ.filter fun i : Fin n => (U i).Nonempty
    H.card = L.card ∧ ∏ i ∈ H, (∑ g ∈ U i, v g) = ∏ g ∈ L, v g := by
  classical
  set H := Finset.univ.filter fun i : Fin n => (U i).Nonempty
  have hcovH : H.biUnion U = L := by
    rw [← hcov]
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, H, Finset.mem_filter]
    exact ⟨fun ⟨i, _, hg⟩ => ⟨i, hg⟩, fun ⟨i, hg⟩ => ⟨i, ⟨g, hg⟩, hg⟩⟩
  have hcard1 : ∀ i ∈ H, (U i).card = 1 := fun i hi =>
    le_antisymm (hle1 i) (Finset.card_pos.2 (Finset.mem_filter.1 hi).2)
  constructor
  · rw [← hcovH, Finset.card_biUnion (fun a _ b _ hab => hdisj a b hab)]
    simpa using (Finset.sum_congr rfl fun i hi => hcard1 i hi).symm
  · rw [← hcovH, Finset.prod_biUnion (fun a _ b _ hab => hdisj a b hab)]
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨g, hg⟩ := Finset.card_eq_one.1 (hcard1 i hi)
    simp [hg]

/-- **Lemma A.1 (`lem:id`, `main.tex:805-807`; Barman–Krishnamurthy–Vaish 2018, Lemma 3.4)**:
on any fair division instance with identical additive valuations (`0 < n`), every complete `EF1`
allocation `A` achieves an `e^{1/e}`-approximation to the maximum Nash social welfare. -/
theorem lem_id_ef1_nsw_approx {n m : ℕ} (hn : 0 < n) (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g)
    {A B : BundleAllocation n m} (hA_comp : A.IsComplete) (hB_comp : B.IsComplete)
    (hef1 : (identicalValuation n m v hv).toMonotoneValuation.IsEF1 A) :
    Real.exp (-(1 / Real.exp 1)) * nashSocialWelfare (identicalValuation n m v hv) B ≤
      nashSocialWelfare (identicalValuation n m v hv) A := by
  classical
  have hval : ∀ (i : Fin n) (S : Finset (Fin m)),
      (identicalValuation n m v hv).bundleVal i S = ∑ g ∈ S, v g := fun _ _ => rfl
  -- Reduce to the product inequality `∏ v(B_i) ≤ (exp(1/e))^n * ∏ v(A_i)`.
  suffices hprod : ∏ i : Fin n, (∑ g ∈ B.bundle i, v g) ≤
      (Real.exp (1 / Real.exp 1)) ^ n * ∏ i : Fin n, (∑ g ∈ A.bundle i, v g) by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hexp_pos : 0 < Real.exp (1 / Real.exp 1) := Real.exp_pos _
    have hPA_nn : 0 ≤ ∏ i : Fin n, (∑ g ∈ A.bundle i, v g) :=
      Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun g _ => hv g
    have hPB_nn : 0 ≤ ∏ i : Fin n, (∑ g ∈ B.bundle i, v g) :=
      Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun g _ => hv g
    have hrpow : (∏ i : Fin n, (∑ g ∈ B.bundle i, v g)) ^ ((1 : ℝ) / (n : ℝ)) ≤
        Real.exp (1 / Real.exp 1) *
          (∏ i : Fin n, (∑ g ∈ A.bundle i, v g)) ^ ((1 : ℝ) / (n : ℝ)) := by
      calc
        (∏ i : Fin n, (∑ g ∈ B.bundle i, v g)) ^ ((1 : ℝ) / (n : ℝ))
            ≤ ((Real.exp (1 / Real.exp 1)) ^ n *
                ∏ i : Fin n, (∑ g ∈ A.bundle i, v g)) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.rpow_le_rpow hPB_nn hprod (by positivity)
        _ = ((Real.exp (1 / Real.exp 1)) ^ n) ^ ((1 : ℝ) / (n : ℝ)) *
              (∏ i : Fin n, (∑ g ∈ A.bundle i, v g)) ^ ((1 : ℝ) / (n : ℝ)) :=
          Real.mul_rpow (by positivity) hPA_nn
        _ = Real.exp (1 / Real.exp 1) *
              (∏ i : Fin n, (∑ g ∈ A.bundle i, v g)) ^ ((1 : ℝ) / (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hexp_pos.le,
            mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    have hinv : Real.exp (-(1 / Real.exp 1)) = (Real.exp (1 / Real.exp 1))⁻¹ := Real.exp_neg _
    change Real.exp (-(1 / Real.exp 1)) *
        (∏ i : Fin n, (∑ g ∈ B.bundle i, v g)) ^ ((1 : ℝ) / (n : ℝ)) ≤
      (∏ i : Fin n, (∑ g ∈ A.bundle i, v g)) ^ ((1 : ℝ) / (n : ℝ))
    rw [hinv]
    calc
      (Real.exp (1 / Real.exp 1))⁻¹ *
          (∏ i : Fin n, (∑ g ∈ B.bundle i, v g)) ^ ((1 : ℝ) / (n : ℝ))
          ≤ (Real.exp (1 / Real.exp 1))⁻¹ *
              (Real.exp (1 / Real.exp 1) *
                (∏ i : Fin n, (∑ g ∈ A.bundle i, v g)) ^ ((1 : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hrpow (inv_nonneg.2 hexp_pos.le)
      _ = (∏ i : Fin n, (∑ g ∈ A.bundle i, v g)) ^ ((1 : ℝ) / (n : ℝ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul]
  -- Case split on whether `∏ v(B_i) = 0`.
  have hPB_nn : 0 ≤ ∏ i : Fin n, (∑ g ∈ B.bundle i, v g) :=
    Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun g _ => hv g
  rcases hPB_nn.eq_or_lt with hPB0 | hPB_pos
  · rw [← hPB0]
    exact mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun g _ => hv g)
  -- Every bundle of `B` has strictly positive value, so there are `≥ n` positively valued goods.
  have hB_pos : ∀ i : Fin n, 0 < ∑ g ∈ B.bundle i, v g := fun i => by
    by_contra hle
    have h0 : ∑ g ∈ B.bundle i, v g = 0 :=
      le_antisymm (not_lt.1 hle) (Finset.sum_nonneg fun g _ => hv g)
    have hprod0 : ∏ j : Fin n, (∑ g ∈ B.bundle j, v g) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) h0
    linarith
  let Mpos := Finset.univ.filter fun g : Fin m => 0 < v g
  have hMpos_ge : n ≤ Mpos.card := by
    have hchoose : ∀ i : Fin n, ∃ g ∈ B.bundle i, g ∈ Mpos := fun i => by
      by_contra hno
      push Not at hno
      have h0 : ∑ g ∈ B.bundle i, v g = 0 := Finset.sum_eq_zero fun g hg =>
        le_antisymm (not_lt.1 (by simpa [Mpos] using hno g hg)) (hv g)
      linarith [hB_pos i]
    choose f hf_bun hf_pos using hchoose
    have hfinj : Function.Injective f := fun i j hEq =>
      B.eq_of_mem_bundle (hf_bun i) (hEq ▸ hf_bun j)
    have hsub : Finset.univ.image f ⊆ Mpos := fun g hg => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
      exact hf_pos i
    calc
      n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ Mpos.card := Finset.card_le_card hsub
  -- Minimum bundle value `μ` in `A`, achieved at `i₀`.
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let valsA := Finset.univ.image fun i : Fin n => ∑ g ∈ A.bundle i, v g
  set μ : ℝ := valsA.min' (huniv_ne.image _)
  obtain ⟨i₀, -, hi₀_eq⟩ := Finset.mem_image.1 (valsA.min'_mem (huniv_ne.image _))
  have hμ_le : ∀ i : Fin n, μ ≤ ∑ g ∈ A.bundle i, v g := fun i =>
    valsA.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hμ_nn : 0 ≤ μ := by
    change 0 ≤ valsA.min' _
    rw [← hi₀_eq]
    exact Finset.sum_nonneg fun g _ => hv g
  -- Show `0 < μ` by EF1 + pigeonhole against `n ≤ Mpos.card`.
  have hμ_pos : 0 < μ := by
    rcases hμ_nn.eq_or_lt with hμ0 | hpos
    · exfalso
      have hi₀_0 : ∑ g ∈ A.bundle i₀, v g = 0 := hi₀_eq.trans hμ0.symm
      have hi₀_inter : (A.bundle i₀ ∩ Mpos).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro g hg
        obtain ⟨hgA, hgM⟩ := Finset.mem_inter.1 hg
        have hvpos : 0 < v g := (Finset.mem_filter.1 hgM).2
        have hle := Finset.single_le_sum (fun x _ => hv x) hgA
        linarith
      have hj_le1 : ∀ j : Fin n, (A.bundle j ∩ Mpos).card ≤ 1 := by
        intro j
        have hef := hef1 i₀ j
        simp only [AdditiveValuation.toMonotoneValuation_val, hval, hi₀_0] at hef
        rcases hef with hle | ⟨g₀, hg₀, hle⟩
        · have h0 : (A.bundle j ∩ Mpos).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro g hg
            obtain ⟨hgA, hgM⟩ := Finset.mem_inter.1 hg
            have hvpos : 0 < v g := (Finset.mem_filter.1 hgM).2
            have hle1 := Finset.single_le_sum (fun x _ => hv x) hgA
            linarith
          omega
        · have hsub : A.bundle j ∩ Mpos ⊆ {g₀} := fun g hg => by
            obtain ⟨hgA, hgM⟩ := Finset.mem_inter.1 hg
            have hvpos : 0 < v g := (Finset.mem_filter.1 hgM).2
            rw [Finset.mem_singleton]
            by_contra hne
            have hmem : g ∈ A.bundle j \ {g₀} :=
              Finset.mem_sdiff.2 ⟨hgA, Finset.notMem_singleton.2 hne⟩
            have hle1 := Finset.single_le_sum (fun x _ => hv x) hmem
            linarith
          exact (Finset.card_le_card hsub).trans (by simp)
      have hMpos_eq : Mpos = Finset.univ.biUnion fun j : Fin n => A.bundle j ∩ Mpos := by
        ext g
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · intro hg
          obtain ⟨j, hj⟩ := hA_comp g
          exact ⟨j, hj, hg⟩
        · rintro ⟨_, _, hg⟩; exact hg
      have hcard_lt : Mpos.card < n := by
        rw [hMpos_eq, Finset.card_biUnion]
        · calc
            ∑ j : Fin n, (A.bundle j ∩ Mpos).card < ∑ _j : Fin n, 1 := by
              refine Finset.sum_lt_sum (fun j _ => hj_le1 j) ?_
              exact ⟨i₀, Finset.mem_univ i₀, by omega⟩
            _ = n := by simp
        · intro a _ b _ hab
          exact (A.pairwiseDisjoint hab).mono Finset.inter_subset_left Finset.inter_subset_left
      omega
    · exact hpos
  -- Threshold `τ = e * μ`, large goods `L`, small goods `S`, and heavy agents `H`.
  set τ : ℝ := Real.exp 1 * μ
  have he1_gt1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hτ_pos : 0 < τ := mul_pos (Real.exp_pos 1) hμ_pos
  have hμ_lt_τ : μ < τ := by nlinarith
  let L : Finset (Fin m) := Finset.univ.filter fun g => τ < v g
  let S : Finset (Fin m) := Finset.univ \ L
  have hS_le : ∀ g ∈ S, v g ≤ τ := fun g hg => by
    have hnot : g ∉ L := (Finset.mem_sdiff.1 hg).2
    simpa [L] using hnot
  have hA_L_le1 : ∀ i : Fin n, (A.bundle i ∩ L).card ≤ 1 := by
    intro i
    by_contra hgt
    push Not at hgt
    obtain ⟨g₁, hg₁, g₂, hg₂, hne⟩ := Finset.one_lt_card.1 hgt
    have hg₁A := (Finset.mem_inter.1 hg₁).1
    have hg₁L : τ < v g₁ := (Finset.mem_filter.1 (Finset.mem_inter.1 hg₁).2).2
    have hg₂A := (Finset.mem_inter.1 hg₂).1
    have hg₂L : τ < v g₂ := (Finset.mem_filter.1 (Finset.mem_inter.1 hg₂).2).2
    have hef := hef1 i₀ i
    simp only [AdditiveValuation.toMonotoneValuation_val, hval, hi₀_eq] at hef
    rcases hef with hle | ⟨g₀, _, hle⟩
    · have h1 := Finset.single_le_sum (fun x _ => hv x) hg₁A
      linarith
    · by_cases hEq : g₀ = g₁
      · subst hEq
        have hmem : g₂ ∈ A.bundle i \ {g₀} :=
          Finset.mem_sdiff.2 ⟨hg₂A, Finset.notMem_singleton.2 hne.symm⟩
        have h1 := Finset.single_le_sum (fun x _ => hv x) hmem
        linarith
      · have hmem : g₁ ∈ A.bundle i \ {g₀} :=
          Finset.mem_sdiff.2 ⟨hg₁A, Finset.notMem_singleton.2 (Ne.symm hEq)⟩
        have h1 := Finset.single_le_sum (fun x _ => hv x) hmem
        linarith
  have hi₀_L_emp : A.bundle i₀ ∩ L = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro g hg
    have hgA := (Finset.mem_inter.1 hg).1
    have hgL : τ < v g := (Finset.mem_filter.1 (Finset.mem_inter.1 hg).2).2
    have h1 := Finset.single_le_sum (fun x _ => hv x) hgA
    linarith
  let H : Finset (Fin n) := Finset.univ.filter fun i => (A.bundle i ∩ L).Nonempty
  have hL_eq_biUnion_A : Finset.univ.biUnion (fun i : Fin n => A.bundle i ∩ L) = L := by
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    exact ⟨fun ⟨_, _, hg⟩ => hg, fun hg => let ⟨i, hi⟩ := hA_comp g; ⟨i, hi, hg⟩⟩
  have hU_disj_A : ∀ i j : Fin n, i ≠ j → Disjoint (A.bundle i ∩ L) (A.bundle j ∩ L) :=
    fun i j hij => (A.pairwiseDisjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hL_card_lt_n : L.card < n := by
    rw [← hL_eq_biUnion_A, Finset.card_biUnion]
    · calc
        ∑ i : Fin n, (A.bundle i ∩ L).card < ∑ _i : Fin n, 1 := by
          refine Finset.sum_lt_sum (fun i _ => hA_L_le1 i) ?_
          exact ⟨i₀, Finset.mem_univ i₀, by rw [hi₀_L_emp]; simp⟩
        _ = n := by simp
    · intro a _ b _ hab
      exact hU_disj_A a b hab
  have hH_card1 : ∀ i ∈ H, (A.bundle i ∩ L).card = 1 := fun i hi =>
    le_antisymm (hA_L_le1 i) (Finset.card_pos.2 (Finset.mem_filter.1 hi).2)
  have hA_split : ∀ i : Fin n,
      ∑ g ∈ A.bundle i, v g = (∑ g ∈ A.bundle i ∩ L, v g) + ∑ g ∈ A.bundle i ∩ S, v g := by
    intro i
    rw [← Finset.sum_union]
    · congr 1
      ext g
      simp only [Finset.mem_union, Finset.mem_inter, S, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      tauto
    · exact Finset.disjoint_left.2 fun g h1 h2 =>
        (Finset.mem_sdiff.1 (Finset.mem_inter.1 h2).2).2 (Finset.mem_inter.1 h1).2
  let aA : Fin n → ℝ := fun i => ∑ g ∈ A.bundle i ∩ L, v g
  let rA : Fin n → ℝ := fun i => ∑ g ∈ A.bundle i ∩ S, v g
  have hrA_le_μ : ∀ i ∈ H, rA i ≤ μ := by
    intro i hi
    obtain ⟨g, hg_eq⟩ := Finset.card_eq_one.1 (hH_card1 i hi)
    have hg_mem : g ∈ A.bundle i ∩ L := hg_eq.symm ▸ Finset.mem_singleton_self g
    have hgA : g ∈ A.bundle i := (Finset.mem_inter.1 hg_mem).1
    have hgL : τ < v g := (Finset.mem_filter.1 (Finset.mem_inter.1 hg_mem).2).2
    have hef := hef1 i₀ i
    simp only [AdditiveValuation.toMonotoneValuation_val, hval, hi₀_eq] at hef
    rcases hef with hle | ⟨g₀, _, hle⟩
    · have h1 := Finset.single_le_sum (fun x _ => hv x) hgA
      linarith
    · have hg₀_eq : g₀ = g := by
        by_contra hne
        have hmem : g ∈ A.bundle i \ {g₀} :=
          Finset.mem_sdiff.2 ⟨hgA, Finset.notMem_singleton.2 (Ne.symm hne)⟩
        have h1 := Finset.single_le_sum (fun x _ => hv x) hmem
        linarith
      rw [hg₀_eq] at hle
      have hsub : A.bundle i ∩ S ⊆ A.bundle i \ {g} := fun x hx => by
        obtain ⟨hxA, hxS⟩ := Finset.mem_inter.1 hx
        refine Finset.mem_sdiff.2 ⟨hxA, Finset.notMem_singleton.2 fun hEq => ?_⟩
        subst hEq
        exact (Finset.mem_sdiff.1 hxS).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgL⟩)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hv x).trans hle
  have hrA_notH_eq : ∀ i ∉ H, ∑ g ∈ A.bundle i, v g = rA i := by
    intro i hi
    have hemp : A.bundle i ∩ L = ∅ :=
      Finset.not_nonempty_iff_eq_empty.1 (by simpa [H] using hi)
    rw [hA_split i, hemp, Finset.sum_empty, zero_add]
  have hrA_notH_bounds : ∀ i ∉ H, μ ≤ rA i ∧ rA i ≤ μ + τ := by
    intro i hi
    rw [← hrA_notH_eq i hi]
    refine ⟨hμ_le i, ?_⟩
    have hemp : A.bundle i ∩ L = ∅ :=
      Finset.not_nonempty_iff_eq_empty.1 (by simpa [H] using hi)
    have hef := hef1 i₀ i
    simp only [AdditiveValuation.toMonotoneValuation_val, hval, hi₀_eq] at hef
    rcases hef with hle | ⟨g₀, hg₀, hle⟩
    · linarith
    · have hg₀S : g₀ ∈ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ g₀, fun hg₀L => by
        have : g₀ ∈ A.bundle i ∩ L := Finset.mem_inter.2 ⟨hg₀, hg₀L⟩
        rw [hemp] at this
        exact Finset.notMem_empty g₀ this⟩
      have hadd : ∑ g ∈ A.bundle i, v g = v g₀ + ∑ g ∈ A.bundle i \ {g₀}, v g := by
        rw [← Finset.add_sum_erase _ _ hg₀]
        congr 1
        refine Finset.sum_congr (by ext x; simp [Finset.mem_erase, Finset.mem_sdiff, and_comm])
          fun _ _ => rfl
      linarith [hS_le g₀ hg₀S]
  -- Apply splitting lemma to `B` on `L`.
  have hB_split : ∀ i : Fin n,
      ∑ g ∈ B.bundle i, v g = (∑ g ∈ B.bundle i ∩ L, v g) + ∑ g ∈ B.bundle i ∩ S, v g := by
    intro i
    rw [← Finset.sum_union]
    · congr 1
      ext g
      simp only [Finset.mem_union, Finset.mem_inter, S, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      tauto
    · exact Finset.disjoint_left.2 fun g h1 h2 =>
        (Finset.mem_sdiff.1 (Finset.mem_inter.1 h2).2).2 (Finset.mem_inter.1 h1).2
  have hL_eq_biUnion_B : Finset.univ.biUnion (fun i : Fin n => B.bundle i ∩ L) = L := by
    ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    exact ⟨fun ⟨_, _, hg⟩ => hg, fun hg => let ⟨i, hi⟩ := hB_comp g; ⟨i, hi, hg⟩⟩
  have hU_disj_B : ∀ i j : Fin n, i ≠ j → Disjoint (B.bundle i ∩ L) (B.bundle j ∩ L) :=
    fun i j hij => (B.pairwiseDisjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left
  obtain ⟨U', z', hU'_disj, hU'_cov, hU'_le1, hz'_nn, hz'_sum, hprod_split⟩ :=
    split_large_goods hv hL_card_lt_n (fun i => B.bundle i ∩ L) hU_disj_B hL_eq_biUnion_B
      (fun i => ∑ g ∈ B.bundle i ∩ S, v g) (fun i => Finset.sum_nonneg fun g _ => hv g)
  -- Compare total small-good weights: `∑ z' = ∑_{g ∈ S} v g = ∑ rA`.
  have hS_sum : ∀ C : BundleAllocation n m, C.IsComplete →
      ∑ i : Fin n, (∑ g ∈ C.bundle i ∩ S, v g) = ∑ g ∈ S, v g := fun C hC => by
    have hcovS : Finset.univ.biUnion (fun i : Fin n => C.bundle i ∩ S) = S := by
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      exact ⟨fun ⟨_, _, hg⟩ => hg, fun hg => let ⟨i, hi⟩ := hC g; ⟨i, hi, hg⟩⟩
    calc
      ∑ i : Fin n, (∑ g ∈ C.bundle i ∩ S, v g)
          = ∑ g ∈ Finset.univ.biUnion (fun i : Fin n => C.bundle i ∩ S), v g :=
        (Finset.sum_biUnion fun a _ b _ hab =>
          (C.pairwiseDisjoint hab).mono Finset.inter_subset_left Finset.inter_subset_left).symm
      _ = ∑ g ∈ S, v g := by rw [hcovS]
  have hz'_sum_eq : ∑ i : Fin n, z' i = ∑ i : Fin n, rA i := by
    rw [hz'_sum, hS_sum B hB_comp, ← hS_sum A hA_comp]
  -- Singleton partition identities for `H` and `H'`.
  let H' : Finset (Fin n) := Finset.univ.filter fun i => (U' i).Nonempty
  obtain ⟨hH_card, hH_prod⟩ := prod_singleton_partition (v := v) hU_disj_A hL_eq_biUnion_A hA_L_le1
  obtain ⟨hH'_card, hH'_prod⟩ := prod_singleton_partition (v := v) hU'_disj hU'_cov hU'_le1
  change H.card = L.card at hH_card
  change H'.card = L.card at hH'_card
  have hHc_card_eq : H'ᶜ.card = Hᶜ.card := by
    have h1 : H'.card + H'ᶜ.card = n := (Finset.card_add_card_compl H').trans (Fintype.card_fin n)
    have h2 : H.card + Hᶜ.card = n := (Finset.card_add_card_compl H).trans (Fintype.card_fin n)
    omega
  -- Upper bound on `∏_i ((∑_{U' i} v) + z' i)`.
  have hU'_bound : ∏ i : Fin n, ((∑ g ∈ U' i, v g) + z' i) ≤
      (∏ g ∈ L, v g) * (τ ^ Hᶜ.card * Real.exp ((∑ i : Fin n, z' i) / τ - (Hᶜ.card : ℝ))) := by
    rw [← Finset.prod_mul_prod_compl H']
    have hpart1 : ∏ i ∈ H', ((∑ g ∈ U' i, v g) + z' i) ≤
        (∏ g ∈ L, v g) * ∏ i ∈ H', Real.exp (z' i / τ) := by
      rw [← hH'_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ =>
          add_nonneg (Finset.sum_nonneg fun g _ => hv g) (hz'_nn i)) fun i hi => ?_
      have hcard1 : (U' i).card = 1 :=
        le_antisymm (hU'_le1 i) (Finset.card_pos.2 (Finset.mem_filter.1 hi).2)
      obtain ⟨g, hg_eq⟩ := Finset.card_eq_one.1 hcard1
      have hgL : g ∈ L := by
        rw [← hU'_cov]
        exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hg_eq ▸ Finset.mem_singleton_self g⟩
      have hvg_gt : τ < v g := (Finset.mem_filter.1 hgL).2
      have hvg_pos : 0 < v g := hτ_pos.trans hvg_gt
      have hsum_eq : ∑ x ∈ U' i, v x = v g := by simp [hg_eq]
      rw [hsum_eq]
      have h1 : v g + z' i ≤ v g * (1 + z' i / τ) := by
        have hdiv : z' i / v g ≤ z' i / τ :=
          div_le_div_of_nonneg_left (hz'_nn i) hτ_pos hvg_gt.le
        have hmul := mul_le_mul_of_nonneg_left hdiv hvg_pos.le
        rw [mul_div_cancel₀ _ hvg_pos.ne'] at hmul
        linarith
      have h2 : 1 + z' i / τ ≤ Real.exp (z' i / τ) := by
        linarith [Real.add_one_le_exp (z' i / τ)]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hvg_pos.le)
    have hpart2 : ∏ i ∈ H'ᶜ, ((∑ g ∈ U' i, v g) + z' i) ≤
        τ ^ H'ᶜ.card * ∏ i ∈ H'ᶜ, Real.exp (z' i / τ - 1) := by
      have hconst : τ ^ H'ᶜ.card = ∏ _i ∈ H'ᶜ, τ := (Finset.prod_const τ).symm
      rw [hconst, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ =>
          add_nonneg (Finset.sum_nonneg fun g _ => hv g) (hz'_nn i)) fun i hi => ?_
      have hemp : U' i = ∅ :=
        Finset.not_nonempty_iff_eq_empty.1 (by simpa [H'] using hi)
      rw [hemp, Finset.sum_empty, zero_add]
      have h1 : z' i / τ ≤ Real.exp (z' i / τ - 1) := by
        linarith [Real.add_one_le_exp (z' i / τ - 1)]
      have h2 := mul_le_mul_of_nonneg_left h1 hτ_pos.le
      rwa [mul_div_cancel₀ _ hτ_pos.ne'] at h2
    have hnn1 : 0 ≤ ∏ i ∈ H', ((∑ g ∈ U' i, v g) + z' i) :=
      Finset.prod_nonneg fun i _ => add_nonneg (Finset.sum_nonneg fun g _ => hv g) (hz'_nn i)
    have hnn2 : 0 ≤ τ ^ H'ᶜ.card * ∏ i ∈ H'ᶜ, Real.exp (z' i / τ - 1) := by positivity
    calc
      (∏ i ∈ H', ((∑ g ∈ U' i, v g) + z' i)) * (∏ i ∈ H'ᶜ, ((∑ g ∈ U' i, v g) + z' i))
          ≤ ((∏ g ∈ L, v g) * ∏ i ∈ H', Real.exp (z' i / τ)) *
              (τ ^ H'ᶜ.card * ∏ i ∈ H'ᶜ, Real.exp (z' i / τ - 1)) :=
        mul_le_mul hpart1 hpart2
          (Finset.prod_nonneg fun i _ =>
            add_nonneg (Finset.sum_nonneg fun g _ => hv g) (hz'_nn i))
          (mul_nonneg (Finset.prod_nonneg fun g _ => hv g)
            (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le))
      _ = (∏ g ∈ L, v g) * (τ ^ H'ᶜ.card *
            ((∏ i ∈ H', Real.exp (z' i / τ)) * ∏ i ∈ H'ᶜ, Real.exp (z' i / τ - 1))) := by ring
      _ = (∏ g ∈ L, v g) * (τ ^ Hᶜ.card * Real.exp ((∑ i : Fin n, z' i) / τ - (Hᶜ.card : ℝ))) := by
        rw [hHc_card_eq, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
        congr 3
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← add_sub_assoc, Finset.sum_add_sum_compl, Finset.sum_div, hHc_card_eq]
  -- Lower bound on `∏_i (∑_{A_i} v)`.
  have hA_lower : (∏ g ∈ L, v g) * (∏ i ∈ Hᶜ, rA i) ≤ ∏ i : Fin n, (∑ g ∈ A.bundle i, v g) := by
    rw [← Finset.prod_mul_prod_compl H]
    refine mul_le_mul ?_ ?_
      (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun g _ => hv g)
      (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun g _ => hv g)
    · rw [← hH_prod]
      refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun g _ => hv g) fun i _ => ?_
      rw [hA_split i]
      linarith [Finset.sum_nonneg (f := v) (s := A.bundle i ∩ S) fun g _ => hv g]
    · exact (Finset.prod_congr rfl fun i hi => (hrA_notH_eq i (Finset.mem_compl.1 hi)).symm).le
  -- Bound `τ ^ |Hᶜ| * exp((∑ rA) / τ - |Hᶜ|) ≤ (exp(1/e))^n * ∏_{i ∈ Hᶜ} rA i`.
  have hkey : τ ^ Hᶜ.card * Real.exp ((∑ i : Fin n, rA i) / τ - (Hᶜ.card : ℝ)) ≤
      (Real.exp (1 / Real.exp 1)) ^ n * ∏ i ∈ Hᶜ, rA i := by
    have hsplit_exp : Real.exp ((∑ i : Fin n, rA i) / τ - (Hᶜ.card : ℝ)) =
        (∏ i ∈ H, Real.exp (rA i / τ)) * ∏ i ∈ Hᶜ, Real.exp (rA i / τ - 1) := by
      rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
      congr 1
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← add_sub_assoc, Finset.sum_add_sum_compl, Finset.sum_div]
    have hinv_e : 1 / Real.exp 1 = Real.exp (-1) := by rw [one_div, Real.exp_neg]
    have hH_le : ∏ i ∈ H, Real.exp (rA i / τ) ≤ (Real.exp (1 / Real.exp 1)) ^ H.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i hi => ?_
      apply Real.exp_le_exp.2
      have hμτ : μ / τ = 1 / Real.exp 1 := by
        dsimp only [τ]
        field_simp [hμ_pos.ne', (Real.exp_pos 1).ne']
      rw [← hμτ]
      exact div_le_div_of_nonneg_right (hrA_le_μ i hi) hτ_pos.le
    have hHc_le : τ ^ Hᶜ.card * ∏ i ∈ Hᶜ, Real.exp (rA i / τ - 1) ≤
        (Real.exp (1 / Real.exp 1)) ^ Hᶜ.card * ∏ i ∈ Hᶜ, rA i := by
      have hconst1 : τ ^ Hᶜ.card = ∏ _i ∈ Hᶜ, τ := (Finset.prod_const τ).symm
      have hconst2 : (Real.exp (1 / Real.exp 1)) ^ Hᶜ.card =
          ∏ _i ∈ Hᶜ, Real.exp (1 / Real.exp 1) := (Finset.prod_const _).symm
      rw [hconst1, hconst2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
      obtain ⟨hlo, hhi⟩ := hrA_notH_bounds i (Finset.mem_compl.1 hi)
      have hu_lo : Real.exp (-1) ≤ rA i / τ := by
        rw [← hinv_e]
        have hμτ : μ / τ = 1 / Real.exp 1 := by
          dsimp only [τ]
          field_simp [hμ_pos.ne', (Real.exp_pos 1).ne']
        rw [← hμτ]
        exact div_le_div_of_nonneg_right hlo hτ_pos.le
      have hu_hi : rA i / τ ≤ 1 + Real.exp (-1) := by
        rw [← hinv_e]
        have hμτ : (μ + τ) / τ = 1 + 1 / Real.exp 1 := by
          dsimp only [τ]
          field_simp [hμ_pos.ne', (Real.exp_pos 1).ne']
          ring
        rw [← hμτ]
        exact div_le_div_of_nonneg_right hhi hτ_pos.le
      have hex := exp_sub_one_le_mul_exp_inv_e hu_lo hu_hi
      rw [← hinv_e] at hex
      have hmul := mul_le_mul_of_nonneg_left hex hτ_pos.le
      calc
        τ * Real.exp (rA i / τ - 1) ≤ τ * (rA i / τ * Real.exp (1 / Real.exp 1)) := hmul
        _ = Real.exp (1 / Real.exp 1) * rA i := by
          field_simp [hτ_pos.ne']
    have hcard_add : H.card + Hᶜ.card = n :=
      (Finset.card_add_card_compl H).trans (Fintype.card_fin n)
    calc
      τ ^ Hᶜ.card * Real.exp ((∑ i : Fin n, rA i) / τ - (Hᶜ.card : ℝ))
          = (∏ i ∈ H, Real.exp (rA i / τ)) *
              (τ ^ Hᶜ.card * ∏ i ∈ Hᶜ, Real.exp (rA i / τ - 1)) := by
        rw [hsplit_exp]; ring
      _ ≤ (Real.exp (1 / Real.exp 1)) ^ H.card *
            ((Real.exp (1 / Real.exp 1)) ^ Hᶜ.card * ∏ i ∈ Hᶜ, rA i) :=
        mul_le_mul hH_le hHc_le (by positivity) (by positivity)
      _ = (Real.exp (1 / Real.exp 1)) ^ (H.card + Hᶜ.card) * ∏ i ∈ Hᶜ, rA i := by
        rw [pow_add]; ring
      _ = (Real.exp (1 / Real.exp 1)) ^ n * ∏ i ∈ Hᶜ, rA i := by rw [hcard_add]
  -- Combine all bounds!
  have hB_eq : ∏ i : Fin n, (∑ g ∈ B.bundle i, v g) =
      ∏ i : Fin n, ((∑ g ∈ B.bundle i ∩ L, v g) + ∑ g ∈ B.bundle i ∩ S, v g) :=
    Finset.prod_congr rfl fun i _ => hB_split i
  have hL_nn : 0 ≤ ∏ g ∈ L, v g := Finset.prod_nonneg fun g _ => hv g
  calc
    ∏ i : Fin n, (∑ g ∈ B.bundle i, v g)
        = ∏ i : Fin n, ((∑ g ∈ B.bundle i ∩ L, v g) + ∑ g ∈ B.bundle i ∩ S, v g) := hB_eq
    _ ≤ ∏ i : Fin n, ((∑ g ∈ U' i, v g) + z' i) := hprod_split
    _ ≤ (∏ g ∈ L, v g) * (τ ^ Hᶜ.card * Real.exp ((∑ i : Fin n, z' i) / τ - (Hᶜ.card : ℝ))) :=
      hU'_bound
    _ = (∏ g ∈ L, v g) * (τ ^ Hᶜ.card * Real.exp ((∑ i : Fin n, rA i) / τ - (Hᶜ.card : ℝ))) := by
      rw [hz'_sum_eq]
    _ ≤ (∏ g ∈ L, v g) * ((Real.exp (1 / Real.exp 1)) ^ n * ∏ i ∈ Hᶜ, rA i) :=
      mul_le_mul_of_nonneg_left hkey hL_nn
    _ = (Real.exp (1 / Real.exp 1)) ^ n * ((∏ g ∈ L, v g) * ∏ i ∈ Hᶜ, rA i) := by ring
    _ ≤ (Real.exp (1 / Real.exp 1)) ^ n * ∏ i : Fin n, (∑ g ∈ A.bundle i, v g) :=
      mul_le_mul_of_nonneg_left hA_lower (by positivity)

end IdenticalNSW

/-! ### Theorem 1.2 on valid Hall-condition instances (`main.tex:809-833`) -/

section HallNSW

/-- **Theorem 1.2 (`thm:nash`, Hall-condition instances, `main.tex:809-833`)**: for any valid
additive instance satisfying Hall's condition (`0 < n`), any complete `pEF1` MBB solution `(A, p)`
(in particular `mainAlgorithm W`) achieves an `e^{1/e}`-approximation to maximum Nash social
welfare. -/
theorem nsw_approx_of_pEF1_and_mbb {n m : ℕ} (hn : 0 < n) {W : AdditiveValuation n m ℝ}
    (hvalid : IsValidInstance W) {A : BundleAllocation n m} (hcomp : A.IsComplete)
    {p : Fin m → ℝ} (hp : ∀ g : Fin m, 0 < p g)
    (hpef1 : IsPriceEnvyFree1 A p) (hmbb : IsMBBAllocation W A p)
    {B : BundleAllocation n m} (hB_comp : B.IsComplete) :
    Real.exp (-(1 / Real.exp 1)) * nashSocialWelfare W B ≤ nashSocialWelfare W A := by
  have hα_pos : ∀ i : Fin n, 0 < mbbRatio W p i := fun i => by
    obtain ⟨g, hg⟩ := hvalid.2 i
    exact mbbRatioOn_pos (Finset.mem_univ g) hg (hp g)
  have hprod_α_pos : 0 < ∏ i : Fin n, mbbRatio W p i :=
    Finset.prod_pos fun i _ => hα_pos i
  have hval_A : ∀ i : Fin n, W.bundleVal i (A.bundle i) =
      mbbRatio W p i * spending p (A.bundle i) := fun i => by
    rw [AdditiveValuation.bundleVal, spending_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g hg => weight_eq_mbbRatioOn_mul_price (hmbb i hg) (hp g)
  have hval_B : ∀ i : Fin n, W.bundleVal i (B.bundle i) ≤
      mbbRatio W p i * spending p (B.bundle i) := fun i => by
    rw [AdditiveValuation.bundleVal, spending_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ =>
      weight_le_mbbRatioOn_mul_price (Finset.mem_univ g) (hp g)
  let Wid := identicalValuation n m p (fun g => (hp g).le)
  have hef1_id : Wid.toMonotoneValuation.IsEF1 A := by
    intro i j
    simp only [AdditiveValuation.toMonotoneValuation_val, Wid, identicalValuation,
      AdditiveValuation.bundleVal]
    by_cases hlt : spending p (A.bundle i) < spending p (A.bundle j)
    · right
      exact hpef1 i j hlt
    · exact Or.inl (not_lt.1 hlt)
  have hid := lem_id_ef1_nsw_approx hn p (fun g => (hp g).le) hcomp hB_comp hef1_id
  have hscale_A : nashSocialWelfare W A =
      (∏ i : Fin n, mbbRatio W p i) ^ ((1 : ℝ) / (n : ℝ)) * nashSocialWelfare Wid A := by
    simp only [nashSocialWelfare_eq_rpow, Wid, identicalValuation, AdditiveValuation.bundleVal]
    rw [← Real.mul_rpow hprod_α_pos.le
      (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun g _ => (hp g).le),
      ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ => hval_A i
  have hscale_B : nashSocialWelfare W B ≤
      (∏ i : Fin n, mbbRatio W p i) ^ ((1 : ℝ) / (n : ℝ)) * nashSocialWelfare Wid B := by
    simp only [nashSocialWelfare_eq_rpow, Wid, identicalValuation, AdditiveValuation.bundleVal]
    rw [← Real.mul_rpow hprod_α_pos.le
      (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun g _ => (hp g).le),
      ← Finset.prod_mul_distrib]
    refine Real.rpow_le_rpow
      (Finset.prod_nonneg fun i _ => W.bundleVal_nonneg i (B.bundle i))
      (Finset.prod_le_prod₀ (fun i _ => W.bundleVal_nonneg i (B.bundle i)) fun i _ => hval_B i)
      (by positivity)
  have hfac_nn : 0 ≤ (∏ i : Fin n, mbbRatio W p i) ^ ((1 : ℝ) / (n : ℝ)) := by positivity
  calc
    Real.exp (-(1 / Real.exp 1)) * nashSocialWelfare W B
        ≤ Real.exp (-(1 / Real.exp 1)) *
            ((∏ i : Fin n, mbbRatio W p i) ^ ((1 : ℝ) / (n : ℝ)) * nashSocialWelfare Wid B) :=
      mul_le_mul_of_nonneg_left hscale_B (Real.exp_pos _).le
    _ = (∏ i : Fin n, mbbRatio W p i) ^ ((1 : ℝ) / (n : ℝ)) *
          (Real.exp (-(1 / Real.exp 1)) * nashSocialWelfare Wid B) := by ring
    _ ≤ (∏ i : Fin n, mbbRatio W p i) ^ ((1 : ℝ) / (n : ℝ)) * nashSocialWelfare Wid A :=
      mul_le_mul_of_nonneg_left hid hfac_nn
    _ = nashSocialWelfare W A := hscale_A.symm

/-- **Theorem 1.2 (`thm:nash`, `main.tex:809-833`)** applied directly to `mainAlgorithm W` on any
valid Hall-condition instance (`0 < n`). -/
theorem thm_nash_of_hall {n m : ℕ} (hn : 0 < n) {W : AdditiveValuation n m ℝ}
    (hvalid : IsValidInstance W) (hhall : SatisfiesHallCondition W)
    {B : BundleAllocation n m} (hB_comp : B.IsComplete) :
    Real.exp (-(1 / Real.exp 1)) * nashSocialWelfare W B ≤
      nashSocialWelfare W (mainAlgorithm W).1 := by
  obtain ⟨hcomp, hp, hpef1, hmbb, _, _⟩ := thm_correctness hn hvalid hhall
  exact nsw_approx_of_pEF1_and_mbb hn hvalid hcomp hp hpef1 hmbb hB_comp

end HallNSW

end Papers.arxiv_2411_01810
