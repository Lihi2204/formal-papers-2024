module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   "Redundancy Is All You Need (for CSP Sparsification)", arXiv:2411.03451 (v2),
   https://arxiv.org/abs/2411.03451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.BiplaneSixteen
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2411_03451.Defs
public import Papers.arxiv_2411_03451.MatchingVectors

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `O_p(n^{2 - 2/(2p - 1)} \log n)` Matching Vector Bound and Unresolved Predicates

Formalization of §7.4 (`thm:ub-1.6` / Theorem 7.13 and the NRD part of `thm:3linG-intro` / Theorem
1.4) and §8.1–§8.2 (Predicates with Unresolved Non-Redundancy: `BCK` and `LIN_{k,6,{0,1}}`) of
`arXiv:2411.03451v2` (*Redundancy Is All You Need (for CSP Sparsification)* by Joshua Brakensiek
and Venkatesan Guruswami), proved under standard Lean axioms.

## Main results

- `card_gEnsemble_le_ub`, `nrdCSP_threeLinStar_zmod_isBigO`, `nrdCSP_threeLinStar_zmod_three_bounds`
  (§7.4, Theorem 7.13 & Theorem 1.4 NRD part): `O_p(n^{2 - 2/(2p - 1)} \log n)` upper bound and
  the `[\Omega(n^{1.5}), O(n^{1.6} \log n)]` non-redundancy bounds for
  `\mathrm{3LIN}^*_{\mathbb{Z}/3\mathbb{Z}}`.
- `bckPredicate`, `bckPlusPredicate`, `bckBoolPredicate`,
  `nrdCSP_bckPredicate_le_bckBoolPredicate`, `nrdCSP_bckPredicate_isBigO` (§8.1): Booleanization
  inequality and `O(n^{1.5} \log n)` non-redundancy upper bound for `\mathrm{BCK}`.
- `linModPredicate`, `HasQuadraticZeroSet`, `HasQuadraticIndicatorRep`,
  `not_hasQuadraticZeroSet_linModSix`, `not_hasQuadraticIndicatorRep_linModSix` (§8.2,
  Proposition 8.4): non-existence of quadratic representations of `\mathrm{LIN}_{k,6,\{0,1\}}`
  over any abelian group for `k \ge 16`.
-/

public section

namespace Papers.arxiv_2411_03451

open Finset
open scoped BigOperators

/-! ### Section 1: `O_p(n^{2 - 2/(2p - 1)} \log n)` Upper Bound & Theorem 1.4 NRD Bounds (§7.4) -/

section MatchingVectorUpperBound

private lemma card_sub_induction_bound {p d : ℕ} [Fact (Nat.Prime p)]
    (V : Finset (Fin d → ZMod p)) (E : Finset (Fin 3 → (Fin d → ZMod p)))
    (hEsum : ∀ e ∈ E, e 0 + e 1 + e 2 = 0) (D : ℕ) (hD : 1 ≤ D)
    (hsub : ∀ (U : Submodule (ZMod p) (Fin d → ZMod p)) (S : Finset (Fin 3 → (Fin d → ZMod p))),
      (∀ e ∈ S, e ∈ E ∧ ∀ i : Fin 3, e i ∈ U) → #S ≤ Nat.choose (Module.finrank (ZMod p) U + D) D)
    (hV1 : 1 ≤ #V) :
    (#(E.filter fun e ↦ ∀ i : Fin 3, e i ∈ V) : ℝ) ≤
      9 * (#V : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) * Real.logb 2 (2 * (#V : ℝ)) +
        (1 + D : ℝ) ^ D * (#V : ℝ) ^ (2 * (D : ℝ) / (D + 1 : ℝ)) := by
  classical
  let N : ℕ := #V
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hV1
  let Δ : ℝ := 9 * (N : ℝ) ^ (1 - 2 / (D + 1 : ℝ)) * Real.logb 2 (2 * (N : ℝ))
  have hΔ_nonneg : 0 ≤ Δ := mul_nonneg (mul_nonneg (by positivity)
    (Real.rpow_nonneg (by positivity) _)) (Real.logb_nonneg (by norm_num) (by linarith))
  let C : ℝ := (1 + D : ℝ) ^ D * (N : ℝ) ^ (2 * (D : ℝ) / (D + 1 : ℝ))
  have hind : ∀ k : ℕ, ∀ V' : Finset (Fin d → ZMod p), V' ⊆ V → #V' = k →
      (#(E.filter fun e ↦ ∀ i : Fin 3, e i ∈ V') : ℝ) ≤ (k : ℝ) * Δ + C := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro V' hV'V hk
      let E' := E.filter fun e ↦ ∀ i : Fin 3, e i ∈ V'
      let U := Submodule.span (ZMod p) (V' : Set (Fin d → ZMod p))
      let dimU := Module.finrank (ZMod p) U
      have hU' : #E' ≤ Nat.choose (dimU + D) D := hsub U E' fun e he ↦
        ⟨(mem_filter.mp he).1, fun i ↦ Submodule.subset_span ((mem_filter.mp he).2 i)⟩
      by_cases hdim : (dimU : ℝ) ≤ (N : ℝ) ^ (2 / (D + 1 : ℝ))
      · have hchoose_le : (Nat.choose (dimU + D) D : ℝ) ≤ C := by
          by_cases hdim0 : dimU = 0
          · rw [hdim0, zero_add, Nat.choose_self, Nat.cast_one]
            exact one_le_mul_of_one_le_of_one_le
              (one_le_pow₀ (by linarith [show (1 : ℝ) ≤ D by exact_mod_cast hD]))
              (Real.one_le_rpow hN1 (by positivity))
          · have hdim1 : 1 ≤ dimU := Nat.pos_of_ne_zero hdim0
            have hchoose_real : (Nat.choose (dimU + D) D : ℝ) ≤
                (1 + D : ℝ) ^ D * (dimU : ℝ) ^ (D : ℝ) := by
              have h1 : ((Nat.choose (dimU + D) D : ℕ) : ℝ) ≤ (((1 + D) * dimU) ^ D : ℝ) := by
                exact_mod_cast (Nat.choose_le_pow (dimU + D) D).trans (Nat.pow_le_pow_left
                  (by nlinarith [Nat.le_mul_of_pos_right D hdim1]) D)
              simpa [mul_pow, Real.rpow_natCast] using h1
            have hpow_le : (dimU : ℝ) ^ (D : ℝ) ≤ (N : ℝ) ^ (2 * (D : ℝ) / (D + 1 : ℝ)) :=
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hdim (Nat.cast_nonneg _)).trans_eq
                (by rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ N)]; ring_nf)
            exact hchoose_real.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
        exact ((Nat.cast_le.mpr hU').trans hchoose_le).trans
          (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hΔ_nonneg))
      · push Not at hdim
        obtain ⟨b, hb_sub, hb_span, hbli⟩ :=
          exists_linearIndependent (ZMod p) (V' : Set (Fin d → ZMod p))
        have hb_fin : b.Finite := Set.Finite.subset (Finset.finite_toSet V') hb_sub
        let I : Finset (Fin d → ZMod p) := hb_fin.toFinset
        have hIV' : I ⊆ V' := fun v hv ↦ by simpa [I] using hb_sub (hb_fin.mem_toFinset.mp hv)
        have hI_li : LinearIndependent (ZMod p) (fun v : I ↦ (v.1 : Fin d → ZMod p)) := by
          let eI : I ≃ b := ⟨fun v ↦ ⟨v.1, hb_fin.mem_toFinset.mp v.2⟩,
            fun v ↦ ⟨v.1, hb_fin.mem_toFinset.mpr v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
          exact hbli.comp eI eI.injective
        have hI_card : #I = dimU := by
          have hb_card : Fintype.card b = #I :=
            Fintype.card_of_subtype I fun _ ↦ hb_fin.mem_toFinset
          have hfin := finrank_span_eq_card hbli; rw [Subtype.range_coe, hb_span] at hfin
          exact hb_card.symm.trans hfin.symm
        have hI_gt : (N : ℝ) ^ (2 / (D + 1 : ℝ)) < (#I : ℝ) := hI_card ▸ hdim
        have hI_ne : I.Nonempty := card_pos.mp (Nat.cast_pos.mp
          (lt_of_le_of_lt (Real.rpow_nonneg (by positivity) _) hI_gt))
        let inc (v : Fin d → ZMod p) := E'.filter fun e ↦ e 0 = v ∨ e 1 = v ∨ e 2 = v
        let T := (V' ×ˢ V' ×ˢ V').filter fun t ↦
          t.1 + t.2.1 + t.2.2 = 0 ∧ (t.1 ∈ I ∨ t.2.1 ∈ I ∨ t.2.2 ∈ I)
        have hsum_inc : ∑ v ∈ I, #(inc v) ≤ 3 * #T := by
          have hleft : ∑ v ∈ I, #(inc v) ≤
              #(E'.filter fun e ↦ e 0 ∈ I ∨ e 1 ∈ I ∨ e 2 ∈ I) * 3 := by
            rw [show ∑ v ∈ I, #(inc v) = ∑ v ∈ I, ∑ e ∈ E',
              if e 0 = v ∨ e 1 = v ∨ e 2 = v then 1 else 0 from
                sum_congr rfl fun _ _ ↦ by simp only [inc, card_filter], sum_comm]
            calc ∑ e ∈ E', ∑ v ∈ I, (if e 0 = v ∨ e 1 = v ∨ e 2 = v then 1 else 0)
                ≤ ∑ e ∈ E', (if e 0 ∈ I ∨ e 1 ∈ I ∨ e 2 ∈ I then 3 else 0) :=
                  sum_le_sum fun e _ ↦ by
                    split_ifs with hmem
                    · rw [← card_filter]
                      have hsubI : (I.filter fun v ↦ e 0 = v ∨ e 1 = v ∨ e 2 = v) ⊆
                          {e 0, e 1, e 2} := fun v hv ↦ by
                        rcases (mem_filter.mp hv).2 with rfl | rfl | rfl <;> simp
                      exact (card_le_card hsubI).trans
                        ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1))
                    · simp only [not_or] at hmem; rw [sum_eq_zero]; intro v hv; split_ifs with h
                      · rcases h with rfl | rfl | rfl <;>
                          [exact absurd hv hmem.1; exact absurd hv hmem.2.1;
                           exact absurd hv hmem.2.2]
                      · rfl
              _ = #(E'.filter fun e ↦ e 0 ∈ I ∨ e 1 ∈ I ∨ e 2 ∈ I) * 3 := by
                rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
          let toTrip : (Fin 3 → (Fin d → ZMod p)) →
              (Fin d → ZMod p) × (Fin d → ZMod p) × (Fin d → ZMod p) := fun e ↦ (e 0, e 1, e 2)
          have hinjT : Function.Injective toTrip := fun _ _ h ↦ funext fun i ↦ by
            fin_cases i <;> [exact congr_arg Prod.fst h;
              exact congr_arg (fun p ↦ p.2.1) h; exact congr_arg (fun p ↦ p.2.2) h]
          have himg : (E'.filter fun e ↦ e 0 ∈ I ∨ e 1 ∈ I ∨ e 2 ∈ I).image toTrip ⊆ T := by
            intro t ht; obtain ⟨e, he, rfl⟩ := mem_image.mp ht
            obtain ⟨heE', heI⟩ := mem_filter.mp he; obtain ⟨heE, heV'⟩ := mem_filter.mp heE'
            exact mem_filter.mpr ⟨mem_product.mpr ⟨heV' 0, mem_product.mpr ⟨heV' 1, heV' 2⟩⟩,
              hEsum e heE, heI⟩
          exact hleft.trans ((Nat.mul_le_mul_right 3
            ((card_image_of_injective _ hinjT) ▸ card_le_card himg)).trans_eq (mul_comm _ 3))
        have hT_bound := card_zero_sum_triples_incident_le V' I hIV' hI_li
        have hV'_le_N : (#V' : ℝ) ≤ (N : ℝ) := by exact_mod_cast card_le_card hV'V
        have hV'_1 : (1 : ℝ) ≤ #V' :=
          Nat.one_le_cast.mpr (card_pos.mpr ⟨hI_ne.choose, hIV' hI_ne.choose_spec⟩)
        have hlog_V' : Real.logb 2 (2 * (#V' : ℝ)) ≤ Real.logb 2 (2 * (N : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
        have hsum_real : ∑ v ∈ I, (#(inc v) : ℝ) ≤ 9 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ)) := by
          have hle1 : ∑ v ∈ I, (#(inc v) : ℝ) ≤ 3 * (#T : ℝ) := by exact_mod_cast hsum_inc
          have hT_le_N : 3 * (#V' : ℝ) * Real.logb 2 (2 * (#V' : ℝ)) ≤
              3 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hV'_le_N (by norm_num)) hlog_V'
              (Real.logb_nonneg (by norm_num) (by linarith)) (by positivity)
          linarith
        obtain ⟨v₀, hv₀I, hv₀_min⟩ := exists_min_image I (fun v ↦ #(inc v)) hI_ne
        have hv₀_sum : (#I : ℝ) * (#(inc v₀) : ℝ) ≤ ∑ v ∈ I, (#(inc v) : ℝ) := by
          exact_mod_cast (card_eq_sum_ones I ▸
            sum_mul (s := I) (f := fun _ ↦ 1) (#(inc v₀))).trans_le
            (by simpa using sum_le_sum fun v hv ↦ hv₀_min v hv)
        have hinc_le_Δ : (#(inc v₀) : ℝ) ≤ Δ := by
          have hpow_mul : (N : ℝ) ^ (1 - 2 / (D + 1 : ℝ)) * (N : ℝ) ^ (2 / (D + 1 : ℝ)) =
              (N : ℝ) := by
            rw [← Real.rpow_add (by linarith : (0 : ℝ) < N), sub_add_cancel, Real.rpow_one]
          have hN_eq : 9 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ)) =
              Δ * (N : ℝ) ^ (2 / (D + 1 : ℝ)) := by
            calc 9 * (N : ℝ) * Real.logb 2 (2 * (N : ℝ))
                = 9 * ((N : ℝ) ^ (1 - 2 / (D + 1 : ℝ)) * (N : ℝ) ^ (2 / (D + 1 : ℝ))) *
                    Real.logb 2 (2 * (N : ℝ)) := by rw [hpow_mul]
              _ = Δ * (N : ℝ) ^ (2 / (D + 1 : ℝ)) := by dsimp only [Δ]; ring
          exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hI_gt.le
            (Nat.cast_nonneg _)).trans (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)
        have hv₀V' : v₀ ∈ V' := hIV' hv₀I
        have hk1 : 1 ≤ k := hk ▸ card_pos.mpr ⟨v₀, hv₀V'⟩
        have hih := ih (k - 1) (by omega) (V'.erase v₀)
          ((erase_subset v₀ V').trans hV'V) (by rw [card_erase_of_mem hv₀V', hk])
        have hE'_split : #E' ≤ #(E.filter fun e ↦ ∀ i : Fin 3, e i ∈ V'.erase v₀) + #(inc v₀) :=
          (card_le_card fun e he ↦ by
            obtain ⟨heE, heV'⟩ := mem_filter.mp he
            by_cases hv : e 0 = v₀ ∨ e 1 = v₀ ∨ e 2 = v₀
            · exact mem_union_right _ (mem_filter.mpr ⟨he, hv⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨heE, fun i ↦ mem_erase.mpr ⟨fun h ↦ by
                fin_cases i <;>
                  [exact hv (Or.inl h); exact hv (Or.inr (Or.inl h));
                   exact hv (Or.inr (Or.inr h))],
                heV' i⟩⟩)).trans (card_union_le _ _)
        have hE'_real : (#E' : ℝ) ≤
            (#(E.filter fun e ↦ ∀ i : Fin 3, e i ∈ V'.erase v₀) : ℝ) + (#(inc v₀) : ℝ) := by
          exact_mod_cast hE'_split
        have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1, Nat.cast_one]
        rw [hk_cast] at hih; linarith
  have hmain := hind #V V Subset.rfl rfl
  have hpow_mul : (#V : ℝ) * (#V : ℝ) ^ (1 - 2 / (D + 1 : ℝ)) =
      (#V : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) := by
    have hpos : (0 : ℝ) < (#V : ℝ) := by positivity
    calc (#V : ℝ) * (#V : ℝ) ^ (1 - 2 / (D + 1 : ℝ))
        = (#V : ℝ) ^ (1 : ℝ) * (#V : ℝ) ^ (1 - 2 / (D + 1 : ℝ)) := by rw [Real.rpow_one]
      _ = (#V : ℝ) ^ (1 + (1 - 2 / (D + 1 : ℝ))) := (Real.rpow_add hpos _ _).symm
      _ = (#V : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) := by congr 1; ring
  have hN_eq : (#V : ℝ) * Δ =
      9 * (#V : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) * Real.logb 2 (2 * (#V : ℝ)) := by
    dsimp only [Δ, N]
    calc (#V : ℝ) * (9 * (#V : ℝ) ^ (1 - 2 / (D + 1 : ℝ)) * Real.logb 2 (2 * (#V : ℝ)))
        = 9 * ((#V : ℝ) * (#V : ℝ) ^ (1 - 2 / (D + 1 : ℝ))) * Real.logb 2 (2 * (#V : ℝ)) := by ring
      _ = _ := by rw [hpow_mul]
  exact hmain.trans_eq (by rw [hN_eq])

/-- Quantitative form of Theorem 7.13: any `\mathbb{Z}/p\mathbb{Z}`-
ensemble `E` on `|E.V| \ge 1` vectors satisfies an explicit `O_p(|V|^{2 - 2/(2p - 1)} \log(2|V|))`
edge bound. -/
theorem card_gEnsemble_le_ub {p d : ℕ} [Fact (Nat.Prime p)] (E : GEnsemble (ZMod p) d)
    (hV : 1 ≤ #E.V) :
    (#E.E : ℝ) ≤ 9 * (#E.V : ℝ) ^ (2 - 2 / (2 * (p : ℝ) - 1)) * Real.logb 2 (2 * (#E.V : ℝ)) +
      (2 * (p : ℝ) - 1) ^ (2 * p - 2) *
        (#E.V : ℝ) ^ (2 * ((2 * p - 2 : ℕ) : ℝ) / (2 * (p : ℝ) - 1)) := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hb := card_sub_induction_bound E.V E.E E.sum_eq_zero (2 * p - 2) (by omega)
    (fun U S hmemS ↦ card_gEnsemble_filter_subspace_le_aux E U S hmemS) hV
  rw [filter_true_of_mem fun e he i ↦ E.edges_in_V e he i] at hb
  have hcast : ((2 * p - 2 : ℕ) : ℝ) + 1 = 2 * (p : ℝ) - 1 := by
    have : ((2 * p - 2 : ℕ) : ℝ) = 2 * (p : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega)
    linarith
  rwa [hcast, show (1 + ((2 * p - 2 : ℕ) : ℝ)) = 2 * (p : ℝ) - 1 by linarith] at hb

private lemma condNrdCSP_zmod_isBigO_of_poly {p : ℕ} [Fact (Nat.Prime p)]
    (P Q : Set (Fin 3 → ZMod p)) (hP : P ⊆ threeLinStar (ZMod p))
    (hQP : Q \ P ⊆ threeLin (ZMod p) \ threeLinStar (ZMod p)) (hPQ : P ⊆ Q)
    (K₃ : ℕ) (hlin : ∀ n, nrdCSP Q n ≤ K₃ * n) (D : ℕ) (hD : 1 ≤ D)
    (Q_eval : (Fin 3 → ZMod p) → ZMod p)
    (poly : ∀ k : ℕ, (Fin 3 → MvPolynomial (Fin k) (ZMod p)) → MvPolynomial (Fin k) (ZMod p))
    (hQ_eval : ∀ k f z, MvPolynomial.eval z (poly k f) = Q_eval (fun i ↦ MvPolynomial.eval z (f i)))
    (hpoly_deg : ∀ k f, (∀ i, (f i).totalDegree ≤ 1) → (poly k f).totalDegree ≤ D)
    (hQ_zero : Q_eval 0 = 1 ∧ ∀ x ∈ P, Q_eval x = 0) :
    (fun n : ℕ ↦ (nrdCSP P n : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) * Real.log (n : ℝ) := by
  classical
  let K₂ : ℝ := (1 + D : ℝ) ^ D
  have hexp : 2 * (D : ℝ) / (D + 1 : ℝ) = 2 - 2 / (D + 1 : ℝ) := by
    have : (D : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  let C : ℝ := 18 / Real.log 2 + K₂ / Real.log 2 + (K₃ : ℝ) / Real.log 2
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
  have hcond : (condNrdCSP P Q n : ℝ) ≤
      9 * (n : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) * Real.logb 2 (2 * (n : ℝ)) +
        K₂ * (n : ℝ) ^ (2 * (D : ℝ) / (D + 1 : ℝ)) := by
    obtain ⟨Ψ, hnr, hcard⟩ := le_condNrdCSP_iff.mp (le_refl (condNrdCSP P Q n))
    obtain ⟨d, E, hV_le, hE_eq, hmem_P⟩ := exists_threeLin_ensemble_of_condNrd hP hQP Ψ hnr
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    by_cases hV0 : #E.V = 0
    · have hE0 : #E.E = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun e he ↦
        notMem_empty _ (card_eq_zero.mp hV0 ▸ E.edges_in_V e he 0))
      have : condNrdCSP P Q n = 0 := by omega
      rw [this, Nat.cast_zero]
      exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
        (Real.logb_nonneg (by norm_num) (by linarith)))
        (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
    · have hsub : ∀ (U : Submodule (ZMod p) (Fin d → ZMod p))
          (S : Finset (Fin 3 → (Fin d → ZMod p))), (∀ e ∈ S, e ∈ E.E ∧ ∀ i : Fin 3, e i ∈ U) →
          #S ≤ Nat.choose (Module.finrank (ZMod p) U + D) D :=
        fun U S hmemS ↦ card_subspace_le_choose_of_poly U S E.φ D (fun e he ↦ (hmemS e he).2)
          (fun _ a ↦ Q_eval a) (fun _ f ↦ poly (Module.finrank (ZMod p) U) f)
          (fun _ _ f z ↦ hQ_eval _ f z) (fun _ _ f hf ↦ hpoly_deg _ f hf)
          fun e he e' he' ↦ by
            by_cases hEq : e = e'
            · subst hEq
              have h0 : (fun i ↦ E.φ e (e i)) = 0 :=
                funext fun i ↦ (E.zero_iff e (hmemS e he).1 e (hmemS e he).1).mpr rfl i
              simp [h0, hQ_zero.1]
            · simp [hEq, hQ_zero.2 _ (hmem_P e (hmemS e he).1 e' (hmemS e' he').1 hEq)]
      have hV_pos : 1 ≤ #E.V := Nat.pos_of_ne_zero hV0
      have hb := card_sub_induction_bound E.V E.E E.sum_eq_zero D hD hsub hV_pos
      rw [filter_true_of_mem fun e he i ↦ E.edges_in_V e he i] at hb
      have hV_leR : (#E.V : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV_le
      have h1_le : 9 * (#E.V : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) * Real.logb 2 (2 * (#E.V : ℝ)) ≤
          9 * (n : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) * Real.logb 2 (2 * (n : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hV_leR (by
            have : 2 / (D + 1 : ℝ) ≤ 2 := by
              rw [div_le_iff₀ (by positivity)]; linarith [show (1 : ℝ) ≤ D by exact_mod_cast hD]
            linarith)) (by norm_num))
          (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith))
          (Real.logb_nonneg (by norm_num)
            (by linarith [show (1 : ℝ) ≤ #E.V by exact_mod_cast hV_pos])) (by positivity)
      have h2_le : K₂ * (#E.V : ℝ) ^ (2 * (D : ℝ) / (D + 1 : ℝ)) ≤
          K₂ * (n : ℝ) ^ (2 * (D : ℝ) / (D + 1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hV_leR (by positivity))
          (by positivity)
      have hcardR : (condNrdCSP P Q n : ℝ) ≤ (#E.E : ℝ) := by
        exact_mod_cast hcard.trans_eq hE_eq.symm
      linarith
  have htriR : (nrdCSP P n : ℝ) ≤ (condNrdCSP P Q n : ℝ) + (K₃ : ℝ) * (n : ℝ) := by
    exact_mod_cast (condNrdCSP_le_nrdCSP_and_add hPQ n).2.trans (Nat.add_le_add_left (hlin n) _)
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by linarith)
  have hlogb_le : Real.logb 2 (2 * (n : ℝ)) ≤ 2 * Real.log (n : ℝ) / Real.log 2 := by
    calc Real.logb 2 (2 * (n : ℝ))
        ≤ Real.logb 2 ((n : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) (by nlinarith)
      _ = ((2 : ℕ) : ℝ) * Real.logb 2 (n : ℝ) := Real.logb_pow 2 (n : ℝ) 2
      _ = 2 * Real.log (n : ℝ) / Real.log 2 := by rw [Real.logb]; push_cast; ring
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hpow_ge1 : (n : ℝ) ≤ (n : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) := by
    have hdiv : 2 / (D + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [show (1 : ℝ) ≤ D by exact_mod_cast hD]
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ n)
      (show (1 : ℝ) ≤ 2 - 2 / (D + 1 : ℝ) by linarith)
  have h1 : 9 * (n : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) * Real.logb 2 (2 * (n : ℝ)) ≤
      (18 / Real.log 2) * ((n : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) * Real.log (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left hlogb_le (by positivity)).trans_eq (by ring)
  have h2 : K₂ * (n : ℝ) ^ (2 * (D : ℝ) / (D + 1 : ℝ)) ≤
      (K₂ / Real.log 2) * ((n : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) * Real.log (n : ℝ)) := by
    rw [hexp]
    calc K₂ * (n : ℝ) ^ (2 - 2 / (D + 1 : ℝ))
        = (K₂ / Real.log 2) * (n : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) * Real.log 2 := by
          field_simp [hlog2.ne']
      _ ≤ (K₂ / Real.log 2) * (n : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      _ = _ := by ring
  have h3 : (K₃ : ℝ) * (n : ℝ) ≤
      ((K₃ : ℝ) / Real.log 2) * ((n : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) * Real.log (n : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul hpow_ge1 ((one_le_div hlog2).mpr hlog_ge) zero_le_one hrpow_nonneg)
      (Nat.cast_nonneg K₃)
    linarith [show (K₃ : ℝ) * ((n : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) * (Real.log (n : ℝ) / Real.log 2)) =
      ((K₃ : ℝ) / Real.log 2) * ((n : ℝ) ^ (2 - 2 / (D + 1 : ℝ)) * Real.log (n : ℝ)) by ring]
  rw [Real.norm_natCast,
    Real.norm_of_nonneg (mul_nonneg hrpow_nonneg (Real.log_nonneg (by linarith)))]
  dsimp only [C]; linarith

/-- Theorem 7.13: for every prime `p`,
`\mathrm{NRD}(\mathrm{3LIN}^*_{\mathbb{Z}/p\mathbb{Z}}, n) = O_p(n^{2 - 2/(2p - 1)} \log n)`. -/
theorem nrdCSP_threeLinStar_zmod_isBigO (p : ℕ) [Fact (Nat.Prime p)] :
    (fun n : ℕ ↦ (nrdCSP (threeLinStar (ZMod p)) n : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ (2 - 2 / (2 * (p : ℝ) - 1)) * Real.log (n : ℝ) := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hp1 : p - 1 ≠ 0 := by omega
  have hcast : ((2 * p - 2 : ℕ) : ℝ) + 1 = 2 * (p : ℝ) - 1 := by
    have : ((2 * p - 2 : ℕ) : ℝ) = 2 * (p : ℝ) - 2 := by exact_mod_cast Nat.cast_sub (by omega)
    linarith
  have hO := condNrdCSP_zmod_isBigO_of_poly (p := p) (threeLinStar (ZMod p)) (threeLin (ZMod p))
    Set.Subset.rfl Set.Subset.rfl (threeLinStar_subset_threeLin (ZMod p))
    (Nat.clog 2 p) (fun n ↦ by simpa [ZMod.card, mul_comm] using nrdCSP_threeLin_le (ZMod p) n)
    (2 * p - 2) (by omega) (fun a ↦ (1 - a 0 ^ (p - 1)) * (1 - a 1 ^ (p - 1)))
    (fun _ f ↦ (1 - f 0 ^ (p - 1)) * (1 - f 1 ^ (p - 1))) (fun _ _ _ ↦ by simp)
    (fun k f hf ↦ by
      have hd : ∀ q : MvPolynomial (Fin k) (ZMod p), q.totalDegree ≤ 1 →
          (1 - q ^ (p - 1)).totalDegree ≤ p - 1 := fun q hq ↦
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
          ((MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hq).trans (by simp))))
      exact (MvPolynomial.totalDegree_mul _ _).trans
        ((Nat.add_le_add (hd _ (hf 0)) (hd _ (hf 1))).trans (by omega)))
    ⟨by simp [hp1], fun x hx ↦ by
      have hx' := mem_threeLinStar.mp hx
      have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h; push Not at h; exact hx'.2 (funext fun i ↦ by
          fin_cases i
          · exact h.1
          · exact h.2
          · have := hx'.1; rw [h.1, h.2, zero_add, zero_add] at this; exact this)
      rcases h01 with h0 | h1 <;> simp [ZMod.pow_card_sub_one_eq_one, *]⟩
  simpa [hcast] using hO

/-- Theorem 1.4 (`thm:3linG-intro`, non-redundancy bounds for `G = \mathbb{Z}/3\mathbb{Z}`):
`\mathrm{NRD}(\mathrm{3LIN}^*_{\mathbb{Z}/3\mathbb{Z}}, n)` satisfies both `\Omega(n^{1.5})` and
`O(n^{1.6} \log n)`. -/
theorem nrdCSP_threeLinStar_zmod_three_bounds :
    ((fun n : ℕ ↦ (n : ℝ) ^ (3 / 2 : ℝ)) =O[Filter.atTop]
      fun n ↦ (nrdCSP (threeLinStar (ZMod 3)) n : ℝ)) ∧
    ((fun n : ℕ ↦ (nrdCSP (threeLinStar (ZMod 3)) n : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ (8 / 5 : ℝ) * Real.log (n : ℝ)) := by
  have hcard : 3 ≤ Nat.card (ZMod 3) := by simp
  have hup := nrdCSP_threeLinStar_zmod_isBigO 3
  rw [show (2 : ℝ) - 2 / (2 * ((3 : ℕ) : ℝ) - 1) = (8 / 5 : ℝ) by norm_num] at hup
  exact ⟨nrdCSP_threeLinStar_isBigO_lb (ZMod 3) hcard, hup⟩

end MatchingVectorUpperBound

/-! ### Section 2: Unresolved Predicates `BCK` and `LIN_{k,6,{0,1}}` (§8.1–§8.2) -/

section UnresolvedPredicates

/-- The unresolved ternary predicate `\mathrm{BCK} = \{111, 222, 012, 120, 201\}` over
`\mathbb{Z}/3\mathbb{Z}` (§8.1). -/
@[expose] def bckPredicate : Set (Fin 3 → ZMod 3) :=
  {![1, 1, 1], ![2, 2, 2], ![0, 1, 2], ![1, 2, 0], ![2, 0, 1]}

theorem bckPredicate_def :
    bckPredicate = ({![1, 1, 1], ![2, 2, 2], ![0, 1, 2], ![1, 2, 0], ![2, 0, 1]} :
      Set (Fin 3 → ZMod 3)) := rfl

/-- The Mal'tsev closure `\mathrm{BCK}^+ = \mathrm{BCK} \cup \{000\}` over `\mathbb{Z}/3\mathbb{Z}`
(§8.1). -/
@[expose] def bckPlusPredicate : Set (Fin 3 → ZMod 3) := insert 0 bckPredicate

theorem bckPlusPredicate_def : bckPlusPredicate = insert 0 bckPredicate := rfl

private lemma bckPredicate_subset_bckPlus : bckPredicate ⊆ bckPlusPredicate :=
  Set.subset_insert 0 bckPredicate

private lemma bckPredicate_subset_threeLinStar : bckPredicate ⊆ threeLinStar (ZMod 3) := by
  intro x hx; rw [mem_threeLinStar]
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_⟩ <;> decide

private lemma bckPlusPredicate_sdiff_eq :
    bckPlusPredicate \ bckPredicate = threeLin (ZMod 3) \ threeLinStar (ZMod 3) := by
  ext x; simp only [Set.mem_sdiff, bckPlusPredicate_def, Set.mem_insert_iff, threeLinStar_def,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hx, hnx⟩ ↦ ?_, fun ⟨hxL, hns⟩ ↦ ?_⟩
  · rcases hx with rfl | hx
    · exact ⟨by simp [mem_threeLin], not_and.mpr fun _ h ↦ h rfl⟩
    · exact absurd hx hnx
  · have hx0 : x = 0 := by by_contra h0; exact hns ⟨hxL, h0⟩
    refine ⟨Or.inl hx0, ?_⟩; subst hx0
    simp only [bckPredicate_def, Set.mem_insert_iff, Set.mem_singleton_iff]; decide

/-- The `9`-ary Booleanization `\mathrm{BCK}_{\mathbb{B}} \subset \{0,1\}^9` of `\mathrm{BCK}`
(§8.1), representing the five non-identity `3 × 3` permutation matrices. -/
@[expose] def bckBoolPredicate : Set (Fin 9 → Bool) :=
  {![false, true, false, true, false, false, false, false, true],
   ![false, false, true, false, true, false, true, false, false],
   ![true, false, false, false, false, true, false, true, false],
   ![false, true, false, false, false, true, true, false, false],
   ![false, false, true, true, false, false, false, true, false]}

theorem bckBoolPredicate_def :
    bckBoolPredicate =
      ({![false, true, false, true, false, false, false, false, true],
        ![false, false, true, false, true, false, true, false, false],
        ![true, false, false, false, false, true, false, true, false],
        ![false, true, false, false, false, true, true, false, false],
        ![false, false, true, true, false, false, false, true, false]} :
        Set (Fin 9 → Bool)) := rfl

private def bckBoolOfZMod (x : Fin 3 → ZMod 3) : Fin 9 → Bool :=
  ![decide (x 0 = 0), decide (x 0 = 1), decide (x 0 = 2),
    decide (x 1 = 2), decide (x 1 = 0), decide (x 1 = 1),
    decide (x 2 = 1), decide (x 2 = 2), decide (x 2 = 0)]

private lemma bckBoolOfZMod_mem_iff (x : Fin 3 → ZMod 3) :
    bckBoolOfZMod x ∈ bckBoolPredicate ↔ x ∈ bckPredicate := by
  have hx : x = ![x 0, x 1, x 2] := funext fun i ↦ by fin_cases i <;> rfl
  have hz : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z ↦ by
    fin_cases z <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
  rw [hx]; rcases hz (x 0) with h0 | h0 | h0 <;> rcases hz (x 1) with h1 | h1 | h1 <;>
    rcases hz (x 2) with h2 | h2 | h2 <;> rw [h0, h1, h2] <;>
    · simp only [bckBoolPredicate_def, bckPredicate_def, bckBoolOfZMod, Set.mem_insert_iff,
        Set.mem_singleton_iff, funext_iff, Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff,
        and_true]
      decide

/-- Booleanization inequality
`\mathrm{NRD}(\mathrm{BCK}, n) \le \mathrm{NRD}(\mathrm{BCK}_{\mathbb{B}}, 3n)` (§8.1). -/
theorem nrdCSP_bckPredicate_le_bckBoolPredicate (n : ℕ) :
    nrdCSP bckPredicate n ≤ nrdCSP bckBoolPredicate (3 * n) := by
  classical
  refine nrdCSP_le_iff.mpr fun Ψ hnr ↦ ?_
  let idx : Fin n × Fin 3 ≃ Fin (3 * n) :=
    (Equiv.prodComm (Fin n) (Fin 3)).trans finProdFinEquiv
  let mkClause : (Fin 3 → Fin n) → (Fin 9 → Fin (3 * n)) := fun y ↦
    ![idx (y 0, 0), idx (y 0, 1), idx (y 0, 2), idx (y 1, 2), idx (y 1, 0), idx (y 1, 1),
      idx (y 2, 1), idx (y 2, 2), idx (y 2, 0)]
  have hmk_inj : Function.Injective mkClause := fun y₁ y₂ h ↦ funext fun i ↦ by
    fin_cases i <;> [exact congr_arg Prod.fst (idx.injective (congr_fun h 0));
      exact congr_arg Prod.fst (idx.injective (congr_fun h 4));
      exact congr_arg Prod.fst (idx.injective (congr_fun h 8))]
  have hnr' : IsNonRedundantCSP bckBoolPredicate (Ψ.image mkClause) := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz; obtain ⟨σ, hny, hall⟩ := hnr y hy
    let σ' : Fin (3 * n) → Bool := fun k ↦ let p := idx.symm k; decide ((σ p.1).val = p.2.1)
    have hcomp : ∀ y' : Fin 3 → Fin n, σ' ∘ mkClause y' = bckBoolOfZMod (σ ∘ y') := fun y' ↦ by
      have hval : ∀ (a : ZMod 3) (k : Fin 3), (a.val = k.1) ↔ a = (k.1 : ZMod 3) := fun a k ↦
        ⟨fun h ↦ by rw [← ZMod.natCast_zmod_val a, h],
         fun h ↦ h ▸ ZMod.val_natCast_of_lt k.2⟩
      ext i; fin_cases i <;> simp [σ', mkClause, bckBoolOfZMod, Equiv.symm_apply_apply, hval]
    refine ⟨σ', fun hmem ↦ hny ((bckBoolOfZMod_mem_iff (σ ∘ y)).mp (hcomp y ▸ hmem)),
      fun z' hz' hne ↦ ?_⟩
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hz'
    rw [hcomp y', bckBoolOfZMod_mem_iff]; exact hall y' hy' fun hEq ↦ hne (hEq ▸ rfl)
  exact (card_image_of_injective Ψ hmk_inj).symm ▸ by
    simpa only [Fintype.card_fin] using hnr'.card_le_nrdCSP

/-- Non-redundancy upper bound `\mathrm{NRD}(\mathrm{BCK}, n) = O(n^{1.5} \log n)` (§8.1),
proved via the degree-3 polynomial `(1 - \langle x, u \rangle^2)(1 - \langle x, v \rangle)` over
`\mathbb{Z}/3\mathbb{Z}`. -/
theorem nrdCSP_bckPredicate_isBigO :
    (fun n : ℕ ↦ (nrdCSP bckPredicate n : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) := by
  let f7 : ZMod 3 → ZMod 7 := ![0, 1, 3]
  have hf7 : ∀ x : Fin 3 → ZMod 3,
      x ∈ bckPlusPredicate ↔ ∑ i : Fin 3, (![1, 2, 4] : Fin 3 → ℤ) i • f7 (x i) = 0 := by
    intro x; have hx : x = ![x 0, x 1, x 2] := funext fun i ↦ by fin_cases i <;> rfl
    have hz : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z ↦ by
      fin_cases z <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
    rw [hx]; rcases hz (x 0) with h0 | h0 | h0 <;> rcases hz (x 1) with h1 | h1 | h1 <;>
      rcases hz (x 2) with h2 | h2 | h2 <;> rw [h0, h1, h2] <;>
      · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, f7, bckPlusPredicate_def, bckPredicate_def, Set.mem_insert_iff,
          Set.mem_singleton_iff, funext_iff, Fin.forall_fin_succ, Fin.isValue,
          IsEmpty.forall_iff, and_true, Pi.zero_apply]
        decide
  have hO := condNrdCSP_zmod_isBigO_of_poly (p := 3) bckPredicate bckPlusPredicate
    bckPredicate_subset_threeLinStar bckPlusPredicate_sdiff_eq.subset bckPredicate_subset_bckPlus 3
    (fun n ↦ (nrdCSP_le_clog_of_linear_embed bckPlusPredicate f7 ![1, 2, 4] hf7 n).trans (by
      rw [ZMod.card]; exact (Nat.mul_le_mul_left n (by decide : Nat.clog 2 7 ≤ 3)).trans_eq
        (mul_comm _ _)))
    3 (by omega) (fun a ↦ (1 - a 0 ^ 2) * (1 - a 1)) (fun _ f ↦ (1 - f 0 ^ 2) * (1 - f 1))
    (fun _ _ _ ↦ by simp) (fun _ f hf ↦ (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_pow _ _).trans
          ((Nat.mul_le_mul_left 2 (hf 0)).trans (by simp)))))
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hf 1)))))
    ⟨by simp, fun x hx ↦ by
      rcases hx with rfl | rfl | rfl | rfl | rfl <;>
        simp [show (2 : ZMod 3) ^ 2 = 1 by decide]⟩
  rwa [show (2 : ℝ) - 2 / ((3 : ℕ) + 1 : ℝ) = (3 / 2 : ℝ) by norm_num] at hO

/-- The modulo Hamming-weight predicate `\mathrm{LIN}_{k, m, S}` (§8.2):
`\{x \in \{0, 1\}^k : \mathrm{Ham}(x) \in S \bmod m\}`. -/
@[expose] def linModPredicate (k m : ℕ) (S : Set (ZMod m)) : Set (Fin k → Bool) :=
  {x | (hammingWeight x : ZMod m) ∈ S}

theorem linModPredicate_def (k m : ℕ) (S : Set (ZMod m)) :
    linModPredicate k m S = {x : Fin k → Bool | (hammingWeight x : ZMod m) ∈ S} := rfl

@[simp, grind =]
theorem mem_linModPredicate {k m : ℕ} {S : Set (ZMod m)} {x : Fin k → Bool} :
    x ∈ linModPredicate k m S ↔ (hammingWeight x : ZMod m) ∈ S := Iff.rfl

/-- A Boolean predicate `P \subseteq \{0, 1\}^k` has a quadratic zero-set representation over an
abelian group `G` if there exist `g₀`, `g₁ i`, and `g₂ i j` whose degree-`2` sum `g(x)` vanishes
precisely on `P`. -/
@[expose] def HasQuadraticZeroSet {k : ℕ} (P : Set (Fin k → Bool)) (G : Type*) [AddCommGroup G] :
    Prop :=
  ∃ (g₀ : G) (g₁ : Fin k → G) (g₂ : Fin k → Fin k → G),
    ∀ x : Fin k → Bool,
      g₀ + (∑ i : Fin k, if x i then g₁ i else 0) +
        (∑ i : Fin k, ∑ j ∈ univ.filter (i < ·), if x i && x j then g₂ i j else 0) = 0 ↔ x ∈ P

/-- A Boolean predicate `P \subseteq \{0, 1\}^k` has a quadratic indicator representation over an
abelian group `G` if there exist a nonzero `oneG ∈ G` and degree-`2` sum `g(x)` equal to
`\mathbf{1}[x \notin P] \cdot \mathrm{oneG}`. -/
@[expose] def HasQuadraticIndicatorRep {k : ℕ} (P : Set (Fin k → Bool)) (G : Type*)
    [AddCommGroup G] : Prop :=
  ∃ (oneG : G) (g₀ : G) (g₁ : Fin k → G) (g₂ : Fin k → Fin k → G),
    oneG ≠ 0 ∧ ∀ x : Fin k → Bool,
      g₀ + (∑ i : Fin k, if x i then g₁ i else 0) +
        (∑ i : Fin k, ∑ j ∈ univ.filter (i < ·), if x i && x j then g₂ i j else 0) =
          by classical exact if x ∈ P then 0 else oneG

private lemma hasQuadraticIndicatorRep_imp_zeroSet {k : ℕ} {P : Set (Fin k → Bool)}
    {G : Type*} [AddCommGroup G] (h : HasQuadraticIndicatorRep P G) : HasQuadraticZeroSet P G := by
  classical
  obtain ⟨oneG, g₀, g₁, g₂, hone, hrep⟩ := h
  refine ⟨g₀, g₁, g₂, fun x ↦ ?_⟩; rw [hrep x]; by_cases hx : x ∈ P <;> simp [hx, hone]

/-- Proposition 8.4 (§8.2): for every `k \ge 16`, `\mathrm{LIN}_{k, 6, \{0, 1\}}` admits no
quadratic zero-set representation over any abelian group `G`. -/
theorem not_hasQuadraticZeroSet_linModSix {k : ℕ} (hk : 16 ≤ k) (G : Type*) [AddCommGroup G] :
    ¬ HasQuadraticZeroSet (linModPredicate k 6 ({0, 1} : Set (ZMod 6))) G := by
  classical
  rintro ⟨g₀, g₁, g₂, hrep⟩
  let indVec : Finset (Fin k) → (Fin k → Bool) := fun A i ↦ decide (i ∈ A)
  have hham_ind : ∀ A : Finset (Fin k), hammingWeight (indVec A) = #A := fun A ↦ by
    rw [hammingWeight_def]; exact congr_arg Finset.card (by ext i; simp [indVec])
  have hg0 : g₀ = 0 := by simpa [indVec] using (hrep (indVec ∅)).mpr (by simp [hham_ind])
  have hg1 : ∀ i : Fin k, g₁ i = 0 := fun i ↦ by
    have h1 := (hrep (indVec {i})).mpr (by simp [hham_ind])
    have hs1 : ∑ a : Fin k, (if indVec {i} a then g₁ a else 0) = g₁ i := by
      rw [sum_eq_single i (fun b _ hbi ↦ by simp [indVec, hbi]) (fun hi ↦ absurd (mem_univ i) hi)]
      simp [indVec]
    have hs2 : ∑ a : Fin k, ∑ b ∈ univ.filter (a < ·),
        (if indVec {i} a && indVec {i} b then g₂ a b else 0) = 0 :=
      sum_eq_zero fun a _ ↦ sum_eq_zero fun b hb ↦ by
        by_cases ha : a = i
        · subst ha; simp [indVec, ne_of_gt (mem_filter.mp hb).2]
        · simp [indVec, ha]
    rwa [hg0, zero_add, hs1, hs2, add_zero] at h1
  let evalSet : Finset (Fin k) → G := fun A ↦
    ∑ i : Fin k, ∑ j ∈ univ.filter (i < ·), if i ∈ A ∧ j ∈ A then g₂ i j else 0
  have heval_mem : ∀ A : Finset (Fin k), evalSet A = 0 ↔ (#A : ZMod 6) ∈ ({0, 1} : Set (ZMod 6)) :=
    fun A ↦ by
      have heq : g₀ + (∑ i : Fin k, if indVec A i then g₁ i else 0) +
          (∑ i : Fin k, ∑ j ∈ univ.filter (i < ·),
            if indVec A i && indVec A j then g₂ i j else 0) = evalSet A := by
        simp only [hg0, hg1, ite_self, sum_const_zero, zero_add, evalSet, indVec]
        congr 1; ext i; congr 1; ext j; simp
      rw [← heq, hrep (indVec A), mem_linModPredicate, hham_ind]
  let S : Finset (Fin k) := univ.image (Fin.castLE hk)
  have hS_card : #S = 16 := by
    rw [card_image_of_injective _ (Fin.castLE_injective hk), card_univ, Fintype.card_fin]
  have heval_S_eq : ∀ {c : ℕ} (B : Finset (Finset (Fin k))), (∀ T ∈ B, T ⊆ S ∧ #T = 6) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → #(B.filter fun T ↦ x ∈ T ∧ y ∈ T) = c) →
      c • evalSet S = 0 := fun {c} B hB_sub hB_pair ↦ by
    have hzero : ∑ T ∈ B, evalSet T = 0 := sum_eq_zero fun T hT ↦
      (heval_mem T).mpr (by rw [(hB_sub T hT).2]; decide)
    have hexpand : ∑ T ∈ B, evalSet T = ∑ i : Fin k, ∑ j ∈ univ.filter (i < ·),
        #(B.filter fun T ↦ i ∈ T ∧ j ∈ T) • g₂ i j := by
      simp only [evalSet]; rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_comm]; exact sum_congr rfl fun j _ ↦ by simp [sum_ite, sum_const]
    have hlhs : c • evalSet S = ∑ i : Fin k, ∑ j ∈ univ.filter (i < ·),
        #(B.filter fun T ↦ i ∈ T ∧ j ∈ T) • g₂ i j := by
      simp only [evalSet, smul_sum]; refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ ?_
      by_cases hmem : i ∈ S ∧ j ∈ S
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem h),
          hB_pair i hmem.1 j hmem.2 (mem_filter.mp hj).2.ne]
      · have hfilt0 : B.filter (fun T ↦ i ∈ T ∧ j ∈ T) = ∅ := filter_eq_empty_iff.mpr
          fun T hT hTij ↦ hmem ⟨(hB_sub T hT).1 hTij.1, (hB_sub T hT).1 hTij.2⟩
        simp [hmem, hfilt0]
    rw [hlhs, ← hexpand, hzero]
  have h1001 := heval_S_eq (S.powersetCard 6) (fun _ hT ↦ mem_powersetCard.mp hT)
    fun _ hx _ hy hxy ↦ Finset.card_powersetCard_six_filter_pair hS_card hx hy hxy
  obtain ⟨B, -, hB_sub, hB_pair⟩ := Finset.exists_biplaneSixteen_subsets S hS_card
  have h2 := heval_S_eq B hB_sub hB_pair
  have hS_zero : evalSet S = 0 := by
    rw [show evalSet S = (1 + 500 * 2) • evalSet S - 500 • (2 • evalSet S) by
      rw [add_smul, one_smul, mul_smul, add_sub_cancel_right],
      show 1 + 500 * 2 = 1001 by rfl, h1001, h2, smul_zero, sub_self]
  have hmem6 : ((#S : ℕ) : ZMod 6) ∈ ({0, 1} : Set (ZMod 6)) := (heval_mem S).mp hS_zero
  rw [hS_card] at hmem6; revert hmem6; decide

/-- Proposition 8.4 (§8.2, indicator form): for every `k \ge 16`, `\mathrm{LIN}_{k, 6, \{0, 1\}}`
admits no quadratic indicator representation over any abelian group `G`. -/
theorem not_hasQuadraticIndicatorRep_linModSix {k : ℕ} (hk : 16 ≤ k) (G : Type*) [AddCommGroup G] :
    ¬ HasQuadraticIndicatorRep (linModPredicate k 6 ({0, 1} : Set (ZMod 6))) G :=
  fun h ↦ not_hasQuadraticZeroSet_linModSix hk G (hasQuadraticIndicatorRep_imp_zeroSet h)

end UnresolvedPredicates

end Papers.arxiv_2411_03451
