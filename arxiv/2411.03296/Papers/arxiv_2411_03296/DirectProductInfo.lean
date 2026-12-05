module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03296.DirectProductPotential

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BRWY13 Global Information Bounds and Three-Way Coordinate Extraction

This module formalizes the global BRWY13 input-divergence, potential, and external-information
bounds together with the three-way Markov averaging theorem `brwy_extract_good_coord` for
`thm: direct product` ([BRWY13], `main.tex:1011-1016`) in *Quantum Communication Advantage in TFNP*
(`arXiv:2411.03296`).

## Main results

* `Papers.arxiv_2411_03296.brwyPotential_and_input_kl_le`: simultaneous root-level bounds on the
  telescoping potential `brwyPotential D` and expected per-coordinate input KL divergence.
* `Papers.arxiv_2411_03296.sum_ext_info_le`: total external mutual information bound
  `∑ j, I_D(M; X_j, Y_j | U_j) ≤ 2 * (p.depth + D(D ‖ (μX × μY)^n))`.
* `Papers.arxiv_2411_03296.brwy_extract_good_coord`: extracts a coordinate `j : Fin n` and
  conditioned distribution `D_u` with simultaneously small input KL, simulation KL, and external
  mutual information.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section BRWYExtraction

variable {X Y Z : Type*} [Fintype X] [Fintype Y]

/-- Root-level combined bound: `brwyPotential D ≤ D(D ‖ (μX × μY)^n)` AND
`∑ j, E_u[D(D_u(X_j, Y_j) ‖ μX × μY)] ≤ 2 * D(D ‖ (μX × μY)^n)`. -/
private theorem sum_klBits_condDist_equiv {Ω γ β₁ β₂ : Type*} [Finite Ω] [Fintype γ]
    [Fintype β₁] [Fintype β₂] (D : PMF Ω) (g : Ω → γ) (Q : PMF γ) (e : β₁ ≃ β₂) (f₁ : Ω → β₁) :
    ∑ b₁ : β₁, ((D.map f₁) b₁).toReal * klBits ((condDist D f₁ b₁).map g) Q =
      ∑ b₂ : β₂, ((D.map (e ∘ f₁)) b₂).toReal * klBits ((condDist D (e ∘ f₁) b₂).map g) Q := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  refine Fintype.sum_equiv e _ _ fun b₁ => ?_
  have hm : (D.map f₁) b₁ = (D.map (e ∘ f₁)) (e b₁) := by
    rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun ω _ => by simp [e.injective.eq_iff]
  have hc : condDist D f₁ b₁ = condDist D (e ∘ f₁) (e b₁) := by
    by_cases hb : (D.map f₁) b₁ ≠ 0
    · ext ω
      rw [condDist_eq_conditionalSnd, condDist_eq_conditionalSnd]
      rw [PMF.conditionalSnd_map_prodMk_apply _ _ hb ω,
        PMF.conditionalSnd_map_prodMk_apply _ _ (hm ▸ hb) ω, hm]
      simp [e.injective.eq_iff]
    · push Not at hb
      have hnot1 : b₁ ∉ ((D.map fun ω => (f₁ ω, ω)).map Prod.fst).support := by
        rw [PMF.map_comp, PMF.mem_support_iff]; exact not_not.mpr hb
      have hnot2 : e b₁ ∉ ((D.map fun ω => ((e ∘ f₁) ω, ω)).map Prod.fst).support := by
        rw [PMF.map_comp, PMF.mem_support_iff]; exact not_not.mpr (hm ▸ hb)
      rw [condDist_eq_conditionalSnd, condDist_eq_conditionalSnd]
      rw [conditionalSnd_of_notMem_support _ hnot1, conditionalSnd_of_notMem_support _ hnot2,
        PMF.map_comp, PMF.map_comp]
      rfl
  rw [hm, hc]

private theorem brwyPotential_y_bound {n : ℕ} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (μX : PMF X) (μY : PMF Y) (hsupp : D.support ⊆ (prodDist μX μY n).support) :
    (∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
      ((D.map (uCoord j)) u).toReal *
        klBits ((condDist D (uCoord j) u).map fun ω => ω.2 j) μY) +
    (∑ j : Fin n, condMutualInfo (D.map fun ω => (uCoord j ω, ω.1 j, ω.2 j))) +
    brwyPotential D ≤ klBits D (prodDist μX μY n) := by
  classical
  have hcr := klBits_chain_rule hsupp
  have hfstQ : (prodDist μX μY n).map Prod.fst = PMF.pi fun _ : Fin n => μX := by
    have hconst : ∀ a : Fin n → X, (PMF.pi fun _ : Fin n => μY).map (fun _ => a) = PMF.pure a :=
      fun a => PMF.map_const _ a
    simp only [prodDist_eq_bind, PMF.map_bind, PMF.map_comp, Function.comp_def, hconst]
    exact PMF.bind_pure _
  have hfst_nn : 0 ≤ klBits (D.map Prod.fst) ((prodDist μX μY n).map Prod.fst) := by
    refine klBits_nonneg fun xs hxs => ?_
    rw [PMF.mem_support_map_iff] at hxs ⊢
    obtain ⟨ω, hω, rfl⟩ := hxs
    exact ⟨ω, hsupp hω, rfl⟩
  have hcond_sum :
      ∑ xs : Fin n → X, ((D.map Prod.fst) xs).toReal *
        klBits (conditionalSnd D xs) (conditionalSnd (prodDist μX μY n) xs) =
      ∑ j : Fin n, ∑ z : (Fin n → X) × ({i : Fin n // j < i} → Y),
        ((D.map fun ω => (ω.1, suffixY j ω.2)) z).toReal *
          klBits ((condDist D (fun ω => (ω.1, suffixY j ω.2)) z).map fun ω => ω.2 j) μY := by
    have hinner : ∀ xs : Fin n → X,
        ((D.map Prod.fst) xs).toReal *
          klBits (conditionalSnd D xs) (conditionalSnd (prodDist μX μY n) xs) =
        ∑ j : Fin n, ∑ sy : {i : Fin n // j < i} → Y,
          ((D.map fun ω => (ω.1, suffixY j ω.2)) (xs, sy)).toReal *
            klBits ((condDist D (fun ω => (ω.1, suffixY j ω.2)) (xs, sy)).map fun ω => ω.2 j)
              μY := by
      intro xs
      by_cases hxs : xs ∈ (D.map Prod.fst).support
      · have hxsQ : xs ∈ (PMF.pi fun _ : Fin n => μX).support := by
          rw [← hfstQ]
          rw [PMF.mem_support_map_iff] at hxs ⊢
          obtain ⟨ω, hω, rfl⟩ := hxs
          exact ⟨ω, hsupp hω, rfl⟩
        rw [prodDist_eq_bind, PMF.conditionalSnd_bind_pair _ _ xs hxsQ]
        have hsubY : (conditionalSnd D xs).support ⊆ (PMF.pi fun _ : Fin n => μY).support := by
          intro ys hys
          have hmem : (xs, ys) ∈ D.support :=
            (PMF.mem_support_conditionalSnd_iff D xs hxs ys).mp hys
          have hmemQ := hsupp hmem
          rw [PMF.mem_support_iff, prodDist_apply] at hmemQ
          rw [PMF.mem_support_iff, PMF.pi_apply]
          exact right_ne_zero_of_mul hmemQ
        rw [klBits_pi_eq_sum_suffix (conditionalSnd D xs) μY hsubY, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun sy _ => ?_
        rw [← mul_assoc]
        have hwt : (D.map Prod.fst) xs * ((conditionalSnd D xs).map (suffixY j)) sy =
            (D.map fun ω => (ω.1, suffixY j ω.2)) (xs, sy) := by
          have h1 : (conditionalSnd D xs).map (suffixY j) =
              (condDist D Prod.fst xs).map fun ω => suffixY j ω.2 := by
            rw [condDist_map_eq_conditionalSnd D Prod.fst (fun ω => suffixY j ω.2) hxs]
            have hEq : (D.map fun ω => (ω.1, suffixY j ω.2)) =
                D.map (Prod.map id (suffixY j)) := rfl
            ext sy'
            rw [PMF.conditionalSnd_apply _ xs (by rw [PMF.map_comp]; exact hxs),
              PMF.map_apply, tsum_fintype, PMF.map_apply, tsum_fintype]
            have hfstD : ((D.map fun ω => (ω.1, suffixY j ω.2)).map Prod.fst) =
              D.map Prod.fst := by
              rw [PMF.map_comp]; rfl
            rw [hfstD, ENNReal.sum_div, Fintype.sum_prod_type, Finset.sum_eq_single xs]
            · refine Finset.sum_congr rfl fun ys _ => ?_
              rw [PMF.conditionalSnd_apply D xs hxs ys]
              by_cases hc : sy' = suffixY j ys <;> simp [hc]
            · intro xs' _ hne
              refine Finset.sum_eq_zero fun ys _ => ?_
              have : (xs, sy') ≠ (xs', suffixY j ys) := fun h => hne (Prod.mk.inj h).1.symm
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, condDist_map_eq_conditionalSnd D Prod.fst (fun ω => suffixY j ω.2) hxs]
          have hfstD : ((D.map fun ω => (ω.1, suffixY j ω.2)).map Prod.fst) = D.map Prod.fst := by
            rw [PMF.map_comp]; rfl
          rw [← hfstD, PMF.marginal_mul_conditionalSnd]
        have hwtR : ((D.map Prod.fst) xs).toReal *
            (((conditionalSnd D xs).map (suffixY j)) sy).toReal =
            ((D.map fun ω => (ω.1, suffixY j ω.2)) (xs, sy)).toReal := by
          rw [← ENNReal.toReal_mul, hwt]
        rw [hwtR]
        by_cases h0 : (D.map fun ω => (ω.1, suffixY j ω.2)) (xs, sy) = 0
        · simp [h0]
        · congr 2
          have hxs_ne : (D.map Prod.fst) xs ≠ 0 := (PMF.mem_support_iff _ _).mp hxs
          have hsy_ne : ((conditionalSnd D xs).map (suffixY j)) sy ≠ 0 := by
            intro h; rw [h, mul_zero] at hwt; exact h0 hwt.symm
          ext y
          rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single xs]
          · refine Finset.sum_congr rfl fun ys _ => ?_
            rw [condDist_eq_conditionalSnd, condDist_eq_conditionalSnd]
            rw [PMF.conditionalSnd_map_prodMk_apply _ _ hsy_ne ys,
              PMF.conditionalSnd_apply D xs hxs ys,
              PMF.conditionalSnd_map_prodMk_apply _ _ h0 (xs, ys)]
            by_cases hc : suffixY j ys = sy <;> by_cases hy : y = ys j
            · simp only [hc, hy, ↓reduceIte]
              rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
                ← mul_assoc, mul_comm (((conditionalSnd D xs).map (suffixY j)) sy)⁻¹,
                ← ENNReal.mul_inv (Or.inr (PMF.apply_ne_top _ _))
                  (Or.inl (PMF.apply_ne_top _ _)), hwt]
            · simp [hy]
            · simp [hc]
            · simp [hy]
          · intro xs' _ hne
            refine Finset.sum_eq_zero fun ys _ => ?_
            rw [condDist_eq_conditionalSnd]
            rw [PMF.conditionalSnd_map_prodMk_apply _ _ h0 (xs', ys)]
            have : (xs', suffixY j ys) ≠ (xs, sy) := fun h => hne (Prod.mk.inj h).1
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
      · have hxs0 : (D.map Prod.fst) xs = 0 := (PMF.apply_eq_zero_iff _ _).mpr hxs
        rw [hxs0, ENNReal.toReal_zero, zero_mul]
        symm
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun sy _ => ?_
        have h0 : (D.map fun ω => (ω.1, suffixY j ω.2)) (xs, sy) = 0 := by
          rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
          rintro ⟨ω, hω, hEq⟩
          exact hxs ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, (Prod.mk.inj hEq).1⟩)
        simp [h0]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
  have hcoord_split : ∀ j : Fin n,
      (∑ z : (Fin n → X) × ({i : Fin n // j < i} → Y),
        ((D.map fun ω => (ω.1, suffixY j ω.2)) z).toReal *
          klBits ((condDist D (fun ω => (ω.1, suffixY j ω.2)) z).map fun ω => ω.2 j) μY) =
      (∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
        ((D.map (uCoord j)) u).toReal *
          klBits ((condDist D (uCoord j) u).map fun ω => ω.2 j) μY) +
      condMutualInfo (D.map fun ω => (uCoord j ω, ω.1 j, ω.2 j)) +
      condMutualInfo (D.map fun ω => ((prefixEqX j ω.1, suffixY j ω.2), suffixX j ω.1,
        ω.2 j)) := by
    intro j
    have hsuppY : (D.map fun ω => ω.2 j).support ⊆ μY.support := by
      intro y hy
      rw [PMF.mem_support_map_iff] at hy
      obtain ⟨ω, hω, rfl⟩ := hy
      have hpair := mem_support_pairProdDist_of_mem_prodDist μX μY (hsupp hω) j
      rw [PMF.mem_support_iff, pairProdDist_apply] at hpair
      exact (PMF.mem_support_iff _ _).mpr (right_ne_zero_of_mul hpair)
    have h1 := klBits_cond_add_mutualInfo D (fun ω => ω.2 j)
      (fun ω => (prefixEqX j ω.1, suffixY j ω.2)) (fun ω => suffixX j ω.1) μY hsuppY
    have h2 := klBits_cond_add_mutualInfo D (fun ω => ω.2 j) (uCoord j) (fun ω => ω.1 j) μY hsuppY
    -- Identify `(ω.1, suffixY j ω.2)` with `((prefixEqX j ω.1, suffixY j ω.2), suffixX j ω.1)`
    -- and `(prefixEqX j ω.1, suffixY j ω.2)` with `(uCoord j ω, ω.1 j)` via bijections!
    let e1 : ((Fin n → X) × ({i : Fin n // j < i} → Y)) ≃
        ((({r : Fin n // r ≤ j} → X) × ({r : Fin n // j < r} → Y)) × ({r : Fin n // j < r} →
          X)) :=
      { toFun := fun z => ((prefixEqX j z.1, z.2), suffixX j z.1)
        invFun := fun t => (fun r => if hr : r ≤ j then t.1.1 ⟨r, hr⟩
          else t.2 ⟨r, lt_of_not_ge hr⟩, t.1.2)
        left_inv := fun z => Prod.ext (funext fun r => by
          simp only [prefixEqX_apply, suffixX_apply]; split_ifs <;> rfl) rfl
        right_inv := fun t => Prod.ext
          (Prod.ext (funext fun r => by simp [prefixEqX_apply, r.2]) rfl)
          (funext fun r => by simp [suffixX_apply, not_le.mpr r.2]) }
    let e2 : (({r : Fin n // r ≤ j} → X) × ({r : Fin n // j < r} → Y)) ≃
        ((({r : Fin n // r < j} → X) × ({r : Fin n // j < r} → Y)) × X) :=
      { toFun := fun t => ((fun r => t.1 ⟨r.1, le_of_lt r.2⟩, t.2), t.1 ⟨j, le_rfl⟩)
        invFun := fun t => (fun r => if hr : r.1 < j then t.1.1 ⟨r.1, hr⟩ else t.2, t.1.2)
        left_inv := fun t => Prod.ext (funext fun r => by
          dsimp only
          split_ifs with hr
          · rfl
          · have hsub : r = ⟨j, le_rfl⟩ := Subtype.ext (le_antisymm r.2 (le_of_not_gt hr))
            rw [hsub]) rfl
        right_inv := fun t => Prod.ext (Prod.ext (funext fun r => by simp [r.2]) rfl)
          (by simp) }
    have hEq1 : (∑ z : (Fin n → X) × ({i : Fin n // j < i} → Y),
        ((D.map fun ω => (ω.1, suffixY j ω.2)) z).toReal *
          klBits ((condDist D (fun ω => (ω.1, suffixY j ω.2)) z).map fun ω => ω.2 j) μY) =
        ∑ bc, ((D.map fun ω => ((prefixEqX j ω.1, suffixY j ω.2), suffixX j ω.1)) bc).toReal *
          klBits ((condDist D (fun ω =>
            ((prefixEqX j ω.1, suffixY j ω.2), suffixX j ω.1)) bc).map fun ω => ω.2 j) μY :=
      sum_klBits_condDist_equiv D (fun ω => ω.2 j) μY e1 (fun ω => (ω.1, suffixY j ω.2))
    have hEq2 : (∑ b, ((D.map fun ω => (prefixEqX j ω.1, suffixY j ω.2)) b).toReal *
          klBits ((condDist D (fun ω => (prefixEqX j ω.1, suffixY j ω.2)) b).map
            fun ω => ω.2 j) μY) =
        ∑ bc, ((D.map fun ω => (uCoord j ω, ω.1 j)) bc).toReal *
          klBits ((condDist D (fun ω => (uCoord j ω, ω.1 j)) bc).map fun ω => ω.2 j) μY :=
      sum_klBits_condDist_equiv D (fun ω => ω.2 j) μY e2
        (fun ω => (prefixEqX j ω.1, suffixY j ω.2))
    have hsym1 := condMutualInfo_swap_right D (fun ω => (prefixEqX j ω.1, suffixY j ω.2))
      (fun ω => ω.2 j) (fun ω => suffixX j ω.1)
    have hsym2 := condMutualInfo_swap_right D (uCoord j) (fun ω => ω.2 j) (fun ω => ω.1 j)
    linarith
  rw [hcond_sum] at hcr
  simp_rw [hcoord_split, Finset.sum_add_distrib] at hcr
  rw [brwyPotential_eq_sum]
  linarith

private theorem brwyPotential_x_bound {n : ℕ} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (μX : PMF X) (μY : PMF Y) (hsupp : D.support ⊆ (prodDist μX μY n).support) :
    (∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
      ((D.map (uCoord j)) u).toReal *
        klBits ((condDist D (uCoord j) u).map fun ω => ω.1 j) μX) +
    (∑ j : Fin n, condMutualInfo (D.map fun ω => (uCoord j ω, ω.1 j, ω.2 j))) +
    brwyPotentialB D ≤ klBits D (prodDist μX μY n) := by
  classical
  let sw := Equiv.prodComm (Fin n → X) (Fin n → Y)
  have hQ_sw : (prodDist μX μY n).map sw = prodDist μY μX n := by
    ext ⟨ys, xs⟩
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (xs, ys)]
    · simp only [sw, Equiv.prodComm_apply, Prod.swap_prod_mk, ↓reduceIte, prodDist_apply,
      mul_comm]
    · intro ω _ hne
      have : (ys, xs) ≠ sw ω := fun h => hne (by rcases ω with ⟨a, b⟩; cases h; rfl)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsupp_sw : (D.map sw).support ⊆ (prodDist μY μX n).support := by
    rw [← hQ_sw]
    intro ω hω
    rw [PMF.mem_support_map_iff] at hω ⊢
    obtain ⟨ω', hω', rfl⟩ := hω
    exact ⟨ω', hsupp hω', rfl⟩
  have hcr := klBits_chain_rule hsupp_sw
  conv_lhs at hcr => rw [← hQ_sw, klBits_map_equiv sw]
  have hfstQ : (prodDist μY μX n).map Prod.fst = PMF.pi fun _ : Fin n => μY := by
    have hconst : ∀ a : Fin n → Y, (PMF.pi fun _ : Fin n => μX).map (fun _ => a) = PMF.pure a :=
      fun a => PMF.map_const _ a
    simp only [prodDist_eq_bind, PMF.map_bind, PMF.map_comp, Function.comp_def, hconst]
    exact PMF.bind_pure _
  have hfst_nn : 0 ≤ klBits ((D.map sw).map Prod.fst) ((prodDist μY μX n).map Prod.fst) := by
    refine klBits_nonneg fun ys hys => ?_
    rw [PMF.mem_support_map_iff] at hys ⊢
    obtain ⟨ω, hω, rfl⟩ := hys
    exact ⟨ω, hsupp_sw hω, rfl⟩
  have hcond_sum :
      ∑ ys : Fin n → Y, (((D.map sw).map Prod.fst) ys).toReal *
        klBits (conditionalSnd (D.map sw) ys) (conditionalSnd (prodDist μY μX n) ys) =
      ∑ j : Fin n, ∑ z : ({i : Fin n // i < j} → X) × (Fin n → Y),
        ((D.map fun ω => (prefixX j ω.1, ω.2)) z).toReal *
          klBits ((condDist D (fun ω => (prefixX j ω.1, ω.2)) z).map fun ω => ω.1 j) μX := by
    have hinner : ∀ ys : Fin n → Y,
        (((D.map sw).map Prod.fst) ys).toReal *
          klBits (conditionalSnd (D.map sw) ys) (conditionalSnd (prodDist μY μX n) ys) =
        ∑ j : Fin n, ∑ px : {i : Fin n // i < j} → X,
          ((D.map fun ω => (prefixX j ω.1, ω.2)) (px, ys)).toReal *
            klBits ((condDist D (fun ω => (prefixX j ω.1, ω.2)) (px, ys)).map fun ω => ω.1 j)
              μX := by
      intro ys
      by_cases hys : ys ∈ ((D.map sw).map Prod.fst).support
      · have hysQ : ys ∈ (PMF.pi fun _ : Fin n => μY).support := by
          rw [← hfstQ]
          rw [PMF.mem_support_map_iff] at hys ⊢
          obtain ⟨ω, hω, rfl⟩ := hys
          exact ⟨ω, hsupp_sw hω, rfl⟩
        rw [prodDist_eq_bind, PMF.conditionalSnd_bind_pair _ _ ys hysQ]
        have hsubX : (conditionalSnd (D.map sw) ys).support ⊆
            (PMF.pi fun _ : Fin n => μX).support := by
          intro xs hxs
          have hmem : (ys, xs) ∈ (D.map sw).support :=
            (PMF.mem_support_conditionalSnd_iff (D.map sw) ys hys xs).mp hxs
          have hmemQ := hsupp_sw hmem
          rw [PMF.mem_support_iff, prodDist_apply] at hmemQ
          rw [PMF.mem_support_iff, PMF.pi_apply]
          exact right_ne_zero_of_mul hmemQ
        rw [klBits_pi_eq_sum_prefix (conditionalSnd (D.map sw) ys) μX hsubX, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun px _ => ?_
        rw [← mul_assoc]
        have hwt : ((D.map sw).map Prod.fst) ys *
            ((conditionalSnd (D.map sw) ys).map (prefixX j)) px =
            (D.map fun ω => (prefixX j ω.1, ω.2)) (px, ys) := by
          have h1 : (conditionalSnd (D.map sw) ys).map (prefixX j) =
              (condDist (D.map sw) Prod.fst ys).map fun ω => prefixX j ω.2 := by
            rw [condDist_map_eq_conditionalSnd (D.map sw) Prod.fst (fun ω => prefixX j ω.2) hys]
            ext px'
            rw [PMF.conditionalSnd_apply _ ys (by rw [PMF.map_comp]; exact hys),
              PMF.map_apply, tsum_fintype, PMF.map_apply, tsum_fintype]
            have hfstD : (((D.map sw).map fun ω => (ω.1, prefixX j ω.2)).map Prod.fst) =
                (D.map sw).map Prod.fst := by rw [PMF.map_comp]; rfl
            rw [hfstD, ENNReal.sum_div, Fintype.sum_prod_type, Finset.sum_eq_single ys]
            · refine Finset.sum_congr rfl fun xs _ => ?_
              rw [PMF.conditionalSnd_apply (D.map sw) ys hys xs]
              by_cases hc : px' = prefixX j xs <;> simp [hc]
            · intro ys' _ hne
              refine Finset.sum_eq_zero fun xs _ => ?_
              have : (ys, px') ≠ (ys', prefixX j xs) := fun h => hne (Prod.mk.inj h).1.symm
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, condDist_map_eq_conditionalSnd (D.map sw) Prod.fst (fun ω => prefixX j ω.2) hys]
          have hfstD : (((D.map sw).map fun ω => (ω.1, prefixX j ω.2)).map Prod.fst) =
              (D.map sw).map Prod.fst := by rw [PMF.map_comp]; rfl
          rw [← hfstD, PMF.marginal_mul_conditionalSnd, PMF.map_comp, PMF.map_apply,
            PMF.map_apply,
            tsum_fintype, tsum_fintype]
          refine Finset.sum_congr rfl fun ω _ => ?_
          have : ((ys, px) = (ω.2, prefixX j ω.1)) ↔ ((px, ys) = (prefixX j ω.1, ω.2)) := by
            simp [Prod.mk.injEq, and_comm]
          simp [sw, this]
        have hwtR : (((D.map sw).map Prod.fst) ys).toReal *
            (((conditionalSnd (D.map sw) ys).map (prefixX j)) px).toReal =
            ((D.map fun ω => (prefixX j ω.1, ω.2)) (px, ys)).toReal := by
          rw [← ENNReal.toReal_mul, hwt]
        rw [hwtR]
        by_cases h0 : (D.map fun ω => (prefixX j ω.1, ω.2)) (px, ys) = 0
        · simp [h0]
        · congr 2
          have hys_ne : ((D.map sw).map Prod.fst) ys ≠ 0 := (PMF.mem_support_iff _ _).mp hys
          have hpx_ne : ((conditionalSnd (D.map sw) ys).map (prefixX j)) px ≠ 0 := by
            intro h; rw [h, mul_zero] at hwt; exact h0 hwt.symm
          ext x
          rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Fintype.sum_prod_type,
            Finset.sum_comm, Finset.sum_eq_single ys]
          · refine Finset.sum_congr rfl fun xs _ => ?_
            rw [condDist_eq_conditionalSnd, condDist_eq_conditionalSnd]
            rw [PMF.conditionalSnd_map_prodMk_apply _ _ hpx_ne xs,
              PMF.conditionalSnd_apply (D.map sw) ys hys xs,
              PMF.conditionalSnd_map_prodMk_apply _ _ h0 (xs, ys)]
            have hDsw : (D.map sw) (ys, xs) = D (xs, ys) := by
              rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (xs, ys)]
              · simp [sw]
              · intro ω _ hne
                have : (ys, xs) ≠ sw ω := fun h => hne (by rcases ω with ⟨a, b⟩; cases h; rfl)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hDsw]
            by_cases hc : prefixX j xs = px <;> by_cases hx : x = xs j
            · simp only [hc, hx, ↓reduceIte]
              rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
                ← mul_assoc, mul_comm (((conditionalSnd (D.map sw) ys).map (prefixX j)) px)⁻¹,
                ← ENNReal.mul_inv (Or.inr (PMF.apply_ne_top _ _))
                  (Or.inl (PMF.apply_ne_top _ _)), hwt]
            · simp [hx]
            · simp [hc]
            · simp [hx]
          · intro ys' _ hne
            refine Finset.sum_eq_zero fun xs _ => ?_
            rw [condDist_eq_conditionalSnd]
            rw [PMF.conditionalSnd_map_prodMk_apply _ _ h0 (xs, ys')]
            have : (prefixX j xs, ys') ≠ (px, ys) := fun h => hne (Prod.mk.inj h).2
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
      · have hys0 : ((D.map sw).map Prod.fst) ys = 0 := (PMF.apply_eq_zero_iff _ _).mpr hys
        rw [hys0, ENNReal.toReal_zero, zero_mul]
        symm
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun px _ => ?_
        have h0 : (D.map fun ω => (prefixX j ω.1, ω.2)) (px, ys) = 0 := by
          rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
          rintro ⟨ω, hω, hEq⟩
          exact hys (by
            rw [PMF.map_comp, PMF.mem_support_map_iff]
            exact ⟨ω, hω, (Prod.mk.inj hEq).2⟩)
        simp [h0]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hcoord_split : ∀ j : Fin n,
      (∑ z : ({i : Fin n // i < j} → X) × (Fin n → Y),
        ((D.map fun ω => (prefixX j ω.1, ω.2)) z).toReal *
          klBits ((condDist D (fun ω => (prefixX j ω.1, ω.2)) z).map fun ω => ω.1 j) μX) =
      (∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
        ((D.map (uCoord j)) u).toReal *
          klBits ((condDist D (uCoord j) u).map fun ω => ω.1 j) μX) +
      condMutualInfo (D.map fun ω => (uCoord j ω, ω.1 j, ω.2 j)) +
      condMutualInfo (D.map fun ω => ((prefixX j ω.1, suffixEqY j ω.2), ω.1 j,
        prefixY j ω.2)) := by
    intro j
    have hsuppX : (D.map fun ω => ω.1 j).support ⊆ μX.support := by
      intro x hx
      rw [PMF.mem_support_map_iff] at hx
      obtain ⟨ω, hω, rfl⟩ := hx
      have hpair := mem_support_pairProdDist_of_mem_prodDist μX μY (hsupp hω) j
      rw [PMF.mem_support_iff, pairProdDist_apply] at hpair
      exact (PMF.mem_support_iff _ _).mpr (left_ne_zero_of_mul hpair)
    have h1 := klBits_cond_add_mutualInfo D (fun ω => ω.1 j)
      (fun ω => (prefixX j ω.1, suffixEqY j ω.2)) (fun ω => prefixY j ω.2) μX hsuppX
    have h2 := klBits_cond_add_mutualInfo D (fun ω => ω.1 j) (uCoord j) (fun ω => ω.2 j) μX hsuppX
    let e1 : (({i : Fin n // i < j} → X) × (Fin n → Y)) ≃
        ((({r : Fin n // r < j} → X) × ({r : Fin n // j ≤ r} → Y)) × ({r : Fin n // r < j} →
          Y)) :=
      { toFun := fun z => ((z.1, suffixEqY j z.2), prefixY j z.2)
        invFun := fun t => (t.1.1, fun r => if hr : j ≤ r then t.1.2 ⟨r, hr⟩
          else t.2 ⟨r, lt_of_not_ge hr⟩)
        left_inv := fun z => Prod.ext rfl (funext fun r => by
          simp only [suffixEqY_apply, prefixY_apply]; split_ifs <;> rfl)
        right_inv := fun t => Prod.ext
          (Prod.ext rfl (funext fun r => by simp [suffixEqY_apply, r.2]))
          (funext fun r => by simp [prefixY_apply, not_le.mpr r.2]) }
    let e2 : (({r : Fin n // r < j} → X) × ({r : Fin n // j ≤ r} → Y)) ≃
        ((({r : Fin n // r < j} → X) × ({r : Fin n // j < r} → Y)) × Y) :=
      { toFun := fun t => ((t.1, fun r => t.2 ⟨r.1, le_of_lt r.2⟩), t.2 ⟨j, le_rfl⟩)
        invFun := fun t => (t.1.1, fun r => if hr : j < r.1 then t.1.2 ⟨r.1, hr⟩ else t.2)
        left_inv := fun t => Prod.ext rfl (funext fun r => by
          dsimp only
          split_ifs with hr
          · rfl
          · have hsub : r = ⟨j, le_rfl⟩ := Subtype.ext (le_antisymm (le_of_not_gt hr) r.2)
            rw [hsub])
        right_inv := fun t => Prod.ext (Prod.ext rfl (funext fun r => by simp [r.2]))
          (by simp) }
    have hEq1 : (∑ z : ({i : Fin n // i < j} → X) × (Fin n → Y),
        ((D.map fun ω => (prefixX j ω.1, ω.2)) z).toReal *
          klBits ((condDist D (fun ω => (prefixX j ω.1, ω.2)) z).map fun ω => ω.1 j) μX) =
        ∑ bc, ((D.map fun ω => ((prefixX j ω.1, suffixEqY j ω.2), prefixY j ω.2)) bc).toReal *
          klBits ((condDist D (fun ω =>
            ((prefixX j ω.1, suffixEqY j ω.2), prefixY j ω.2)) bc).map fun ω => ω.1 j) μX :=
      sum_klBits_condDist_equiv D (fun ω => ω.1 j) μX e1 (fun ω => (prefixX j ω.1, ω.2))
    have hEq2 : (∑ b, ((D.map fun ω => (prefixX j ω.1, suffixEqY j ω.2)) b).toReal *
          klBits ((condDist D (fun ω => (prefixX j ω.1, suffixEqY j ω.2)) b).map
            fun ω => ω.1 j) μX) =
        ∑ bc, ((D.map fun ω => (uCoord j ω, ω.2 j)) bc).toReal *
          klBits ((condDist D (fun ω => (uCoord j ω, ω.2 j)) bc).map fun ω => ω.1 j) μX :=
      sum_klBits_condDist_equiv D (fun ω => ω.1 j) μX e2
        (fun ω => (prefixX j ω.1, suffixEqY j ω.2))
    linarith
  rw [hcond_sum] at hcr
  simp_rw [hcoord_split, Finset.sum_add_distrib] at hcr
  rw [brwyPotentialB_eq_sum]
  linarith

theorem brwyPotential_and_input_kl_le {n : ℕ} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (μX : PMF X) (μY : PMF Y) (hsupp : D.support ⊆ (prodDist μX μY n).support) :
    brwyPotential D ≤ klBits D (prodDist μX μY n) ∧
    ∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
      ((D.map (uCoord j)) u).toReal *
        klBits ((condDist D (uCoord j) u).map fun ω => (ω.1 j, ω.2 j)) (pairProdDist μX μY) ≤
      2 * klBits D (prodDist μX μY n) := by
  classical
  have hY_bound := brwyPotential_y_bound D μX μY hsupp
  have hX_bound := brwyPotential_x_bound D μX μY hsupp
  -- Step 3: combine via `klBits_prod_right` and `brwyPotential_eq_B`.
  have hY_nn : 0 ≤ ∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
      ((D.map (uCoord j)) u).toReal *
        klBits ((condDist D (uCoord j) u).map fun ω => ω.2 j) μY := by
    refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun u _ => ?_
    by_cases hu : u ∈ (D.map (uCoord j)).support
    · refine mul_nonneg ENNReal.toReal_nonneg (klBits_nonneg fun y hy => ?_)
      rw [PMF.mem_support_map_iff] at hy
      obtain ⟨ω, hω, rfl⟩ := hy
      have hpair := mem_support_pairProdDist_of_mem_prodDist μX μY
        (hsupp (condDist_support_subset D (uCoord j) hu hω)) j
      rw [PMF.mem_support_iff, pairProdDist_apply] at hpair
      exact (PMF.mem_support_iff _ _).mpr (right_ne_zero_of_mul hpair)
    · have h0 : (D.map (uCoord j)) u = 0 := (PMF.apply_eq_zero_iff _ _).mpr hu
      simp [h0]
  have hcmi_nn : 0 ≤ ∑ j : Fin n, condMutualInfo (D.map fun ω => (uCoord j ω, ω.1 j, ω.2 j)) :=
    Finset.sum_nonneg fun _ _ => PMF.condMutualInfo_nonneg _
  have hpair_eq :
      ∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
        ((D.map (uCoord j)) u).toReal *
          klBits ((condDist D (uCoord j) u).map fun ω => (ω.1 j, ω.2 j)) (pairProdDist μX μY) =
      (∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
        ((D.map (uCoord j)) u).toReal *
          klBits ((condDist D (uCoord j) u).map fun ω => ω.1 j) μX) +
      (∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
        ((D.map (uCoord j)) u).toReal *
          klBits ((condDist D (uCoord j) u).map fun ω => ω.2 j) μY) +
      ∑ j : Fin n, condMutualInfo (D.map fun ω => (uCoord j ω, ω.1 j, ω.2 j)) := by
    simp_rw [condMutualInfo_eq_sum_mutualInfo D (uCoord _) (fun ω => ω.1 _) (fun ω => ω.2 _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ (D.map (uCoord j)).support
    · have hsub_u : ((condDist D (uCoord j) u).map fun ω => (ω.1 j, ω.2 j)).support ⊆
          (pairProdDist μX μY).support := by
        intro xy hxy
        rw [PMF.mem_support_map_iff] at hxy
        obtain ⟨ω, hω, rfl⟩ := hxy
        exact mem_support_pairProdDist_of_mem_prodDist μX μY
          (hsupp (condDist_support_subset D (uCoord j) hu hω)) j
      rw [pairProdDist_eq_bind] at hsub_u ⊢
      have hpr := klBits_prod_right ((condDist D (uCoord j) u).map fun ω => (ω.1 j, ω.2 j))
        μX μY hsub_u
      have h1 : (((condDist D (uCoord j) u).map fun ω => (ω.1 j, ω.2 j)).map Prod.fst) =
          (condDist D (uCoord j) u).map fun ω => ω.1 j := by rw [PMF.map_comp]; rfl
      have h2 : (((condDist D (uCoord j) u).map fun ω => (ω.1 j, ω.2 j)).map Prod.snd) =
          (condDist D (uCoord j) u).map fun ω => ω.2 j := by rw [PMF.map_comp]; rfl
      rw [h1, h2] at hpr
      rw [hpr]; ring
    · have h0 : (D.map (uCoord j)) u = 0 := (PMF.apply_eq_zero_iff _ _).mpr hu
      simp [h0]
  have hΨ_nn := brwyPotential_nonneg D
  have hΨ_eq := brwyPotential_eq_B D
  exact ⟨by linarith, by linarith⟩

/-! ### 3. External information bound `∑ j, I_D(M; X_j, Y_j | U_j) ≤ 2 * (p.depth + k)` -/

private theorem cond_entropy_mono {Ω α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (D : PMF Ω) (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    entropy (D.map fun ω => ((A ω, B ω), C ω)) - entropy (D.map fun ω => (A ω, B ω)) ≤
      entropy (D.map fun ω => (A ω, C ω)) - entropy (D.map A) := by
  have hnn := PMF.condMutualInfo_nonneg (D.map fun ω => (A ω, B ω, C ω))
  rw [PMF.condMutualInfo_map] at hnn
  have h3 : entropy (D.map fun ω => ((A ω, B ω), C ω)) =
      entropy (D.map fun ω => (A ω, B ω, C ω)) :=
    PMF.entropy_map_eq_of_comp D (e := fun t : α × β × γ => ((t.1, t.2.1), t.2.2))
      (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl) (fun _ _ => rfl)
  linarith

omit [Fintype X] [Fintype Y] in
private theorem entropy_telescope_prefix {n : ℕ} {γ : Type*} [Finite X] [Finite γ]
    (D : PMF ((Fin n → X) × (Fin n → Y))) (G : (Fin n → X) × (Fin n → Y) → γ) :
    ∑ j : Fin n,
      (entropy (D.map fun ω => ((prefixX j ω.1, G ω), ω.1 j)) -
        entropy (D.map fun ω => (prefixX j ω.1, G ω))) =
    entropy (D.map fun ω => (ω.1, G ω)) - entropy (D.map G) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let pref : (k : ℕ) → (Fin n → X) → {r : Fin n // r.1 < k} → X := fun _ xs r => xs r.1
  let f : ℕ → ℝ := fun k => entropy (D.map fun ω => (pref k ω.1, G ω))
  have hstep : ∀ k (hk : k < n),
      f (k + 1) - f k =
        entropy (D.map fun ω => ((prefixX ⟨k, hk⟩ ω.1, G ω), ω.1 ⟨k, hk⟩)) -
        entropy (D.map fun ω => (prefixX ⟨k, hk⟩ ω.1, G ω)) := by
    intro k hk
    let j : Fin n := ⟨k, hk⟩
    have h0 : f k = entropy (D.map fun ω => (prefixX j ω.1, G ω)) :=
      PMF.entropy_map_eq_of_comp D
        (e := fun t : ({r : Fin n // r < j} → X) × γ =>
          (fun r : {r : Fin n // r.1 < k} => t.1 ⟨r.1, r.2⟩, t.2))
        (fun t₁ t₂ h => Prod.ext (funext fun r => congrFun (Prod.mk.inj h).1 ⟨r.1, r.2⟩)
          (Prod.mk.inj h).2)
        (fun _ _ => rfl)
    let eNext : (({r : Fin n // r < j} → X) × γ) × X → ({r : Fin n // r.1 < k + 1} → X) × γ :=
      fun t => (fun r => if hr : r.1.1 < k then t.1.1 ⟨r.1, Fin.lt_def.mpr hr⟩ else t.2, t.1.2)
    have heNext : Function.Injective eNext := by
      intro t₁ t₂ h
      have hfst := (Prod.mk.inj h).1
      refine Prod.ext (Prod.ext (funext fun r => ?_) (Prod.mk.inj h).2) ?_
      · have hr' : r.1.1 < k := r.2
        have := congrFun hfst ⟨r.1, Nat.lt_succ_of_lt hr'⟩
        simpa [eNext, hr'] using this
      · have := congrFun hfst ⟨j, Nat.lt_succ_self k⟩
        simpa [eNext, j] using this
    have h1 : f (k + 1) = entropy (D.map fun ω => ((prefixX j ω.1, G ω), ω.1 j)) :=
      PMF.entropy_map_eq_of_comp D heNext (fun ω _ => Prod.ext (funext fun r => by
        simp only [eNext, pref, prefixX_apply]; split_ifs with hr
        · rfl
        · have hval : r.1.1 = k := by have := r.2; omega
          have : r.1 = j := Fin.ext hval
          rw [this]) rfl)
    rw [h0, h1]
  have htele : ∀ m, f m - f 0 = ∑ k ∈ Finset.range m, (f (k + 1) - f k) := by
    intro m; induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hf0 : f 0 = entropy (D.map G) :=
    PMF.entropy_map_eq_of_comp D (e := fun g => (fun r : {r : Fin n // r.1 < 0} =>
      absurd r.2 (Nat.not_lt_zero _), g))
      (fun _ _ h => (Prod.mk.inj h).2)
      (fun _ _ => Prod.ext (funext fun r => absurd r.2 (Nat.not_lt_zero _)) rfl)
  have hfn : f n = entropy (D.map fun ω => (ω.1, G ω)) :=
    PMF.entropy_map_eq_of_comp D (e := fun t : (Fin n → X) × γ => (pref n t.1, t.2))
      (fun t₁ t₂ h => Prod.ext (funext fun i => congrFun (Prod.mk.inj h).1 ⟨i, i.2⟩)
        (Prod.mk.inj h).2)
      (fun _ _ => rfl)
  rw [← hfn, ← hf0, htele n]
  refine Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_range.mpr j.2)
    (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _,
      rfl⟩)
    (fun j _ => (hstep j.1 j.2).symm)

omit [Fintype X] [Fintype Y] in
private theorem entropy_telescope_suffix {n : ℕ} {γ : Type*} [Finite Y] [Finite γ]
    (D : PMF ((Fin n → X) × (Fin n → Y))) (G : (Fin n → X) × (Fin n → Y) → γ) :
    ∑ j : Fin n,
      (entropy (D.map fun ω => ((suffixY j ω.2, G ω), ω.2 j)) -
        entropy (D.map fun ω => (suffixY j ω.2, G ω))) =
    entropy (D.map fun ω => (ω.2, G ω)) - entropy (D.map G) := by
  classical
  have : Fintype Y := Fintype.ofFinite Y
  let suff : (k : ℕ) → (Fin n → Y) → {r : Fin n // k ≤ r.1} → Y := fun _ ys r => ys r.1
  let g : ℕ → ℝ := fun k => entropy (D.map fun ω => (suff k ω.2, G ω))
  have hstep : ∀ k (hk : k < n),
      g k - g (k + 1) =
        entropy (D.map fun ω => ((suffixY ⟨k, hk⟩ ω.2, G ω), ω.2 ⟨k, hk⟩)) -
        entropy (D.map fun ω => (suffixY ⟨k, hk⟩ ω.2, G ω)) := by
    intro k hk
    let j : Fin n := ⟨k, hk⟩
    have h0 : g (k + 1) = entropy (D.map fun ω => (suffixY j ω.2, G ω)) :=
      PMF.entropy_map_eq_of_comp D
        (e := fun t : ({r : Fin n // j < r} → Y) × γ =>
          (fun r : {r : Fin n // k + 1 ≤ r.1} =>
            t.1 ⟨r.1, Fin.lt_def.mpr (by have := r.2; dsimp only [j]; omega)⟩, t.2))
        (fun t₁ t₂ h => Prod.ext (funext fun r => congrFun (Prod.mk.inj h).1
          ⟨r.1, by have hlt : k < r.1.1 := r.2; omega⟩) (Prod.mk.inj h).2)
        (fun _ _ => rfl)
    let ePrev : (({r : Fin n // j < r} → Y) × γ) × Y → ({r : Fin n // k ≤ r.1} → Y) × γ :=
      fun t => (fun r => if hr : k < r.1.1 then t.1.1 ⟨r.1, Fin.lt_def.mpr hr⟩ else t.2, t.1.2)
    have hePrev : Function.Injective ePrev := by
      intro t₁ t₂ h
      have hfst := (Prod.mk.inj h).1
      refine Prod.ext (Prod.ext (funext fun r => ?_) (Prod.mk.inj h).2) ?_
      · have hlt : k < r.1.1 := r.2
        have := congrFun hfst ⟨r.1, le_of_lt hlt⟩; simpa [ePrev, hlt] using this
      · have := congrFun hfst ⟨j, le_rfl⟩; simpa [ePrev, j] using this
    have h1 : g k = entropy (D.map fun ω => ((suffixY j ω.2, G ω), ω.2 j)) :=
      PMF.entropy_map_eq_of_comp D hePrev (fun ω _ => Prod.ext (funext fun r => by
        simp only [ePrev, suff, suffixY_apply]; split_ifs with hr
        · rfl
        · have hval : r.1.1 = k := by have := r.2; omega
          have : r.1 = j := Fin.ext hval
          rw [this]) rfl)
    rw [h0, h1]
  have htele : ∀ m, g 0 - g m = ∑ k ∈ Finset.range m, (g k - g (k + 1)) := by
    intro m; induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
  have hgn : g n = entropy (D.map G) :=
    PMF.entropy_map_eq_of_comp D (e := fun a => (fun r : {r : Fin n // n ≤ r.1} =>
      absurd r.2 (not_le.mpr r.1.2), a))
      (fun _ _ h => (Prod.mk.inj h).2)
      (fun _ _ => Prod.ext (funext fun r => absurd r.2 (not_le.mpr r.1.2)) rfl)
  have hg0 : g 0 = entropy (D.map fun ω => (ω.2, G ω)) :=
    PMF.entropy_map_eq_of_comp D (e := fun t : (Fin n → Y) × γ => (suff 0 t.1, t.2))
      (fun t₁ t₂ h => Prod.ext (funext fun i => congrFun (Prod.mk.inj h).1 ⟨i, Nat.zero_le _⟩)
        (Prod.mk.inj h).2)
      (fun _ _ => rfl)
  rw [← hg0, ← hgn, htele n]
  refine Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_range.mpr j.2)
    (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _,
      rfl⟩)
    (fun j _ => (hstep j.1 j.2).symm)

theorem sum_ext_info_le {n : ℕ} {O : Type*} (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D : PMF ((Fin n → X) × (Fin n → Y))) (μX : PMF X) (μY : PMF Y)
    (hsupp : D.support ⊆ (prodDist μX μY n).support) :
    ∑ j : Fin n, condMutualInfo
        (D.map fun ω => (uCoord j ω, ProtocolLeaf.runLeaf p ω.1 ω.2, (ω.1 j, ω.2 j))) ≤
      2 * ((p.depth : ℝ) + klBits D (prodDist μX μY n)) := by
  classical
  let M : (Fin n → X) × (Fin n → Y) → ProtocolLeaf p := fun ω => ProtocolLeaf.runLeaf p ω.1 ω.2
  have hMI_le_kl : mutualInfo D ≤ klBits D (prodDist μX μY n) := by
    have hpr : klBits D (prodDist μX μY n) =
        klBits (D.map Prod.fst) (PMF.pi fun _ : Fin n => μX) +
          klBits (D.map Prod.snd) (PMF.pi fun _ : Fin n => μY) + mutualInfo D :=
      klBits_prod_right D (PMF.pi fun _ : Fin n => μX) (PMF.pi fun _ : Fin n => μY) hsupp
    have h1 : 0 ≤ klBits (D.map Prod.fst) (PMF.pi fun _ : Fin n => μX) := by
      refine klBits_nonneg fun xs hxs => ?_
      rw [PMF.mem_support_map_iff] at hxs
      obtain ⟨ω, hω, rfl⟩ := hxs
      have hq := hsupp hω
      rw [PMF.mem_support_iff, prodDist_apply] at hq
      rw [PMF.mem_support_iff, PMF.pi_apply]
      exact left_ne_zero_of_mul hq
    have h2 : 0 ≤ klBits (D.map Prod.snd) (PMF.pi fun _ : Fin n => μY) := by
      refine klBits_nonneg fun ys hys => ?_
      rw [PMF.mem_support_map_iff] at hys
      obtain ⟨ω, hω, rfl⟩ := hys
      have hq := hsupp hω
      rw [PMF.mem_support_iff, prodDist_apply] at hq
      rw [PMF.mem_support_iff, PMF.pi_apply]
      exact right_ne_zero_of_mul hq
    linarith
  -- Bound `I_D(M; (X_j, Y_j) | U_j) = I_D(M; X_j | U_j) + I_D(M; Y_j | U_j, X_j)`.
  have hsplit_j : ∀ j : Fin n,
      condMutualInfo (D.map fun ω => (uCoord j ω, M ω, (ω.1 j, ω.2 j))) ≤
        (entropy (D.map fun ω => (prefixX j ω.1, ω.1 j)) - entropy (D.map fun ω => prefixX j ω.1)) -
        (entropy (D.map fun ω => ((prefixX j ω.1, (ω.2, M ω)), ω.1 j)) -
          entropy (D.map fun ω => (prefixX j ω.1, (ω.2, M ω)))) +
        ((entropy (D.map fun ω => (suffixY j ω.2, ω.2 j)) -
          entropy (D.map fun ω => suffixY j ω.2)) -
        (entropy (D.map fun ω => ((suffixY j ω.2, (ω.1, M ω)), ω.2 j)) -
          entropy (D.map fun ω => (suffixY j ω.2, (ω.1, M ω))))) := by
    intro j
    -- Chain rule on `(X_j, Y_j)`:
    have hcr : condMutualInfo (D.map fun ω => (uCoord j ω, M ω, (ω.1 j, ω.2 j))) =
        condMutualInfo (D.map fun ω => (uCoord j ω, M ω, ω.1 j)) +
        condMutualInfo (D.map fun ω => ((uCoord j ω, ω.1 j), M ω, ω.2 j)) := by
      rw [PMF.condMutualInfo_map, PMF.condMutualInfo_map, PMF.condMutualInfo_map]
      have ha : entropy (D.map fun ω => (uCoord j ω, (ω.1 j, ω.2 j))) =
          entropy (D.map fun ω => ((uCoord j ω, ω.1 j), ω.2 j)) :=
        PMF.entropy_map_eq_of_comp D (e := fun t : (_ × X) × Y => (t.1.1, (t.1.2, t.2)))
          (fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h => by
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩; rfl) (fun _ _ => rfl)
      have hb : entropy (D.map fun ω => (uCoord j ω, M ω, (ω.1 j, ω.2 j))) =
          entropy (D.map fun ω => ((uCoord j ω, ω.1 j), M ω, ω.2 j)) :=
        PMF.entropy_map_eq_of_comp D
          (e := fun t : (_ × X) × ProtocolLeaf p × Y => (t.1.1, t.2.1, (t.1.2, t.2.2)))
          (fun ⟨⟨_, _⟩, _, _⟩ ⟨⟨_, _⟩, _, _⟩ h => by
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl) (fun _ _ => rfl)
      have hc : entropy (D.map fun ω => ((uCoord j ω, ω.1 j), M ω)) =
          entropy (D.map fun ω => (uCoord j ω, M ω, ω.1 j)) :=
        PMF.entropy_map_eq_of_comp D
          (e := fun t : _ × ProtocolLeaf p × X => ((t.1, t.2.2), t.2.1))
          (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl) (fun _ _ => rfl)
      linarith
    -- X part: `H(X_j | U_j) ≤ H(X_j | X_{<j})` and `H(X_j | X_{<j}, Y^n, M) ≤ H(X_j | U_j, M)`.
    have hX1 : entropy (D.map fun ω => (uCoord j ω, ω.1 j)) - entropy (D.map (uCoord j)) ≤
        entropy (D.map fun ω => (prefixX j ω.1, ω.1 j)) - entropy (D.map fun ω => prefixX j ω.1) :=
      cond_entropy_mono D (fun ω => prefixX j ω.1) (fun ω => suffixY j ω.2) (fun ω => ω.1 j)
    have hX2 : entropy (D.map fun ω => ((prefixX j ω.1, (ω.2, M ω)), ω.1 j)) -
          entropy (D.map fun ω => (prefixX j ω.1, (ω.2, M ω))) ≤
        entropy (D.map fun ω => ((uCoord j ω, M ω), ω.1 j)) -
          entropy (D.map fun ω => (uCoord j ω, M ω)) := by
      have hm := cond_entropy_mono D (fun ω => (uCoord j ω, M ω)) (fun ω => (ω.2 j, prefixY j ω.2))
        (fun ω => ω.1 j)
      let eY : (Fin n → Y) ≃ ({i : Fin n // j < i} → Y) × (Y × ({i : Fin n // i < j} → Y)) :=
        { toFun := fun ys => (suffixY j ys, (ys j, prefixY j ys))
          invFun := fun t r => if hr : j < r then t.1 ⟨r, hr⟩
            else if hlt : r < j then t.2.2 ⟨r, hlt⟩ else t.2.1
          left_inv := fun ys => funext fun r => by
            dsimp only
            split_ifs with h1 h2
            · rfl
            · rfl
            · have : r = j := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2); rw [this]
          right_inv := fun t => Prod.ext (funext fun r => by simp [suffixY_apply, r.2])
            (Prod.ext (by simp) (funext fun r => by
              simp [prefixY_apply, not_lt.mpr (le_of_lt r.2), r.2])) }
      have he1 : entropy (D.map fun ω => (prefixX j ω.1, (ω.2, M ω))) =
          entropy (D.map fun ω => ((uCoord j ω, M ω), (ω.2 j, prefixY j ω.2))) :=
        PMF.entropy_map_eq_of_comp D
          (e := fun t : (((_ → X) × (_ → Y)) × ProtocolLeaf p) × Y × (_ → Y) =>
            (t.1.1.1, (eY.symm (t.1.1.2, t.2), t.1.2)))
          (fun t₁ t₂ h => by
            have h1 := (Prod.mk.inj h).1
            have h2 := eY.symm.injective (Prod.mk.inj (Prod.mk.inj h).2).1
            exact Prod.ext (Prod.ext (Prod.ext h1 (Prod.mk.inj h2).1)
              (Prod.mk.inj (Prod.mk.inj h).2).2) (Prod.mk.inj h2).2)
          (fun ω _ => Prod.ext rfl (Prod.ext (eY.left_inv ω.2).symm rfl))
      have he2 : entropy (D.map fun ω => ((prefixX j ω.1, (ω.2, M ω)), ω.1 j)) =
          entropy (D.map fun ω => (((uCoord j ω, M ω), (ω.2 j, prefixY j ω.2)), ω.1 j)) :=
        PMF.entropy_map_eq_of_comp D
          (e := fun t : ((((_ → X) × (_ → Y)) × ProtocolLeaf p) × Y × (_ → Y)) × X =>
            ((t.1.1.1.1, (eY.symm (t.1.1.1.2, t.1.2), t.1.1.2)), t.2))
          (fun t₁ t₂ h => by
            have hfst := (Prod.mk.inj h).1
            have h1 := (Prod.mk.inj hfst).1
            have h2 := eY.symm.injective (Prod.mk.inj (Prod.mk.inj hfst).2).1
            exact Prod.ext (Prod.ext (Prod.ext (Prod.ext h1 (Prod.mk.inj h2).1)
              (Prod.mk.inj (Prod.mk.inj hfst).2).2) (Prod.mk.inj h2).2) (Prod.mk.inj h).2)
          (fun ω _ => Prod.ext (Prod.ext rfl (Prod.ext (eY.left_inv ω.2).symm rfl)) rfl)
      linarith
    have hX_cmi : condMutualInfo (D.map fun ω => (uCoord j ω, M ω, ω.1 j)) =
        (entropy (D.map fun ω => (uCoord j ω, ω.1 j)) - entropy (D.map (uCoord j))) -
        (entropy (D.map fun ω => ((uCoord j ω, M ω), ω.1 j)) -
          entropy (D.map fun ω => (uCoord j ω, M ω))) := by
      rw [PMF.condMutualInfo_map]
      have h3 : entropy (D.map fun ω => ((uCoord j ω, M ω), ω.1 j)) =
          entropy (D.map fun ω => (uCoord j ω, M ω, ω.1 j)) :=
        PMF.entropy_map_eq_of_comp D (e := fun t : _ × ProtocolLeaf p × X => ((t.1, t.2.1), t.2.2))
          (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl) (fun _ _ => rfl)
      linarith
    -- Y part: `H(Y_j | U_j, X_j) ≤ H(Y_j | Y_{>j})` and `H(Y_j | Y_{>j}, X^n, M) ≤ H(Y_j | U_j,
    -- X_j, M)`.
    have hY1 : entropy (D.map fun ω => ((uCoord j ω, ω.1 j), ω.2 j)) -
          entropy (D.map fun ω => (uCoord j ω, ω.1 j)) ≤
        entropy (D.map fun ω => (suffixY j ω.2, ω.2 j)) -
          entropy (D.map fun ω => suffixY j ω.2) := by
      have hm := cond_entropy_mono D (fun ω => suffixY j ω.2) (fun ω => (prefixX j ω.1,
        ω.1 j)) (fun ω => ω.2 j)
      have he1 : entropy (D.map fun ω => (uCoord j ω, ω.1 j)) =
          entropy (D.map fun ω => (suffixY j ω.2, (prefixX j ω.1, ω.1 j))) :=
        PMF.entropy_map_eq_of_comp D (e := fun t : _ × (_ × X) => ((t.2.1, t.1), t.2.2))
          (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl) (fun _ _ => rfl)
      have he2 : entropy (D.map fun ω => ((uCoord j ω, ω.1 j), ω.2 j)) =
          entropy (D.map fun ω => ((suffixY j ω.2, (prefixX j ω.1, ω.1 j)), ω.2 j)) :=
        PMF.entropy_map_eq_of_comp D (e :=
          fun t : (_ × (_ × X)) × Y => (((t.1.2.1, t.1.1), t.1.2.2), t.2))
          (fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ h => by
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl) (fun _ _ => rfl)
      linarith
    have hY2 : entropy (D.map fun ω => ((suffixY j ω.2, (ω.1, M ω)), ω.2 j)) -
          entropy (D.map fun ω => (suffixY j ω.2, (ω.1, M ω))) ≤
        entropy (D.map fun ω => (((uCoord j ω, ω.1 j), M ω), ω.2 j)) -
          entropy (D.map fun ω => ((uCoord j ω, ω.1 j), M ω)) := by
      have hm := cond_entropy_mono D (fun ω => ((uCoord j ω, ω.1 j), M ω)) (fun ω => suffixX j ω.1)
        (fun ω => ω.2 j)
      let eX : (Fin n → X) ≃ (({i : Fin n // i < j} → X) × X) × ({i : Fin n // j < i} → X) :=
        { toFun := fun xs => ((prefixX j xs, xs j), suffixX j xs)
          invFun := fun t r => if hr : r < j then t.1.1 ⟨r, hr⟩
            else if hgt : j < r then t.2 ⟨r, hgt⟩ else t.1.2
          left_inv := fun xs => funext fun r => by
            dsimp only
            split_ifs with h1 h2
            · rfl
            · rfl
            · have : r = j := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1); rw [this]
          right_inv := fun t => Prod.ext
            (Prod.ext (funext fun r => by simp [prefixX_apply, r.2]) (by simp))
            (funext fun r => by simp [suffixX_apply, not_lt.mpr (le_of_lt r.2), r.2]) }
      have he1 : entropy (D.map fun ω => (suffixY j ω.2, (ω.1, M ω))) =
          entropy (D.map fun ω => (((uCoord j ω, ω.1 j), M ω), suffixX j ω.1)) :=
        PMF.entropy_map_eq_of_comp D
          (e := fun t : ((((_ → X) × (_ → Y)) × X) × ProtocolLeaf p) × (_ → X) =>
            (t.1.1.1.2, (eX.symm ((t.1.1.1.1, t.1.1.2), t.2), t.1.2)))
          (fun t₁ t₂ h => by
            have h1 := (Prod.mk.inj h).1
            have h2 := eX.symm.injective (Prod.mk.inj (Prod.mk.inj h).2).1
            exact Prod.ext (Prod.ext (Prod.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj h2).1).1 h1)
              (Prod.mk.inj (Prod.mk.inj h2).1).2) (Prod.mk.inj (Prod.mk.inj h).2).2)
              (Prod.mk.inj h2).2)
          (fun ω _ => Prod.ext rfl (Prod.ext (eX.left_inv ω.1).symm rfl))
      have he2 : entropy (D.map fun ω => ((suffixY j ω.2, (ω.1, M ω)), ω.2 j)) =
          entropy (D.map fun ω => ((((uCoord j ω, ω.1 j), M ω), suffixX j ω.1), ω.2 j)) :=
        PMF.entropy_map_eq_of_comp D
          (e := fun t : (((((_ → X) × (_ → Y)) × X) × ProtocolLeaf p) × (_ → X)) × Y =>
            ((t.1.1.1.1.2, (eX.symm ((t.1.1.1.1.1, t.1.1.1.2), t.1.2), t.1.1.2)), t.2))
          (fun t₁ t₂ h => by
            have hfst := (Prod.mk.inj h).1
            have h1 := (Prod.mk.inj hfst).1
            have h2 := eX.symm.injective (Prod.mk.inj (Prod.mk.inj hfst).2).1
            exact Prod.ext
              (Prod.ext
                (Prod.ext
                  (Prod.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj h2).1).1 h1)
                    (Prod.mk.inj (Prod.mk.inj h2).1).2)
                  (Prod.mk.inj (Prod.mk.inj hfst).2).2)
                (Prod.mk.inj h2).2)
              (Prod.mk.inj h).2)
          (fun ω _ => Prod.ext (Prod.ext rfl (Prod.ext (eX.left_inv ω.1).symm rfl)) rfl)
      linarith
    have hY_cmi : condMutualInfo (D.map fun ω => ((uCoord j ω, ω.1 j), M ω, ω.2 j)) =
        (entropy (D.map fun ω => ((uCoord j ω, ω.1 j), ω.2 j)) -
          entropy (D.map fun ω => (uCoord j ω, ω.1 j))) -
        (entropy (D.map fun ω => (((uCoord j ω, ω.1 j), M ω), ω.2 j)) -
          entropy (D.map fun ω => ((uCoord j ω, ω.1 j), M ω))) := by
      rw [PMF.condMutualInfo_map]
      have h3 : entropy (D.map fun ω => (((uCoord j ω, ω.1 j), M ω), ω.2 j)) =
          entropy (D.map fun ω => ((uCoord j ω, ω.1 j), M ω, ω.2 j)) :=
        PMF.entropy_map_eq_of_comp D (e := fun t : _ × ProtocolLeaf p × Y => ((t.1, t.2.1), t.2.2))
          (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl) (fun _ _ => rfl)
      linarith
    linarith
  -- Specialize `entropy_telescope_prefix` and `entropy_telescope_suffix` to `Unit` and `(Y^n, M)` /
  -- `(X^n, M)`.
  have hX_plain : ∑ j : Fin n,
      (entropy (D.map fun ω => (prefixX j ω.1, ω.1 j)) - entropy (D.map fun ω => prefixX j ω.1)) =
      entropy (D.map Prod.fst) := by
    have h := entropy_telescope_prefix D (fun _ => ())
    have hL : ∀ j : Fin n,
        entropy (D.map fun ω => ((prefixX j ω.1, ()), ω.1 j)) -
          entropy (D.map fun ω => (prefixX j ω.1, ())) =
        entropy (D.map fun ω => (prefixX j ω.1, ω.1 j)) -
          entropy (D.map fun ω => prefixX j ω.1) := by
      intro j
      have h1 : entropy (D.map fun ω => ((prefixX j ω.1, ()), ω.1 j)) =
          entropy (D.map fun ω => (prefixX j ω.1, ω.1 j)) :=
        PMF.entropy_map_eq_of_comp D (e := fun t : _ × X => ((t.1, ()), t.2))
          (fun ⟨_, _⟩ ⟨_, _⟩ h => by
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, _⟩, rfl⟩; rfl) (fun _ _ => rfl)
      have h2 : entropy (D.map fun ω => (prefixX j ω.1, ())) =
          entropy (D.map fun ω => prefixX j ω.1) :=
        PMF.entropy_map_eq_of_comp D (e := fun x => (x, ()))
          (fun _ _ h => (Prod.mk.inj h).1) (fun _ _ => rfl)
      linarith
    have hR1 : entropy (D.map fun ω => (ω.1, ())) = entropy (D.map Prod.fst) :=
      PMF.entropy_map_eq_of_comp D (e := fun x => (x, ())) (fun _ _ h => (Prod.mk.inj h).1)
        (fun _ _ => rfl)
    have hR2 : entropy (D.map fun _ => ()) = 0 := by
      have hp : (D.map fun _ => ()) = PMF.pure () := by
        ext u; cases u; simp only [PMF.map_apply, PMF.pure_apply, ↓reduceIte]; exact PMF.tsum_coe D
      rw [hp, PMF.entropy_pure]
    simp_rw [hL] at h; linarith
  have hY_plain : ∑ j : Fin n,
      (entropy (D.map fun ω => (suffixY j ω.2, ω.2 j)) - entropy (D.map fun ω => suffixY j ω.2)) =
      entropy (D.map Prod.snd) := by
    have h := entropy_telescope_suffix D (fun _ => ())
    have hL : ∀ j : Fin n,
        entropy (D.map fun ω => ((suffixY j ω.2, ()), ω.2 j)) -
          entropy (D.map fun ω => (suffixY j ω.2, ())) =
        entropy (D.map fun ω => (suffixY j ω.2, ω.2 j)) -
          entropy (D.map fun ω => suffixY j ω.2) := by
      intro j
      have h1 : entropy (D.map fun ω => ((suffixY j ω.2, ()), ω.2 j)) =
          entropy (D.map fun ω => (suffixY j ω.2, ω.2 j)) :=
        PMF.entropy_map_eq_of_comp D (e := fun t : _ × Y => ((t.1, ()), t.2))
          (fun ⟨_, _⟩ ⟨_, _⟩ h => by
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, _⟩, rfl⟩; rfl) (fun _ _ => rfl)
      have h2 : entropy (D.map fun ω => (suffixY j ω.2, ())) =
          entropy (D.map fun ω => suffixY j ω.2) :=
        PMF.entropy_map_eq_of_comp D (e := fun x => (x, ()))
          (fun _ _ h => (Prod.mk.inj h).1) (fun _ _ => rfl)
      linarith
    have hR1 : entropy (D.map fun ω => (ω.2, ())) = entropy (D.map Prod.snd) :=
      PMF.entropy_map_eq_of_comp D (e := fun x => (x, ())) (fun _ _ h => (Prod.mk.inj h).1)
        (fun _ _ => rfl)
    have hR2 : entropy (D.map fun _ => ()) = 0 := by
      have hp : (D.map fun _ => ()) = PMF.pure () := by
        ext u; cases u; simp only [PMF.map_apply, PMF.pure_apply, ↓reduceIte]; exact PMF.tsum_coe D
      rw [hp, PMF.entropy_pure]
    simp_rw [hL] at h; linarith
  have hX_full := entropy_telescope_prefix D (fun ω => (ω.2, M ω))
  have hY_full := entropy_telescope_suffix D (fun ω => (ω.1, M ω))
  -- Note `(X^n, (Y^n, M))` and `(Y^n, (X^n, M))` have the SAME entropy as `D` (since `M` is det.)!
  have hdetX : entropy (D.map fun ω => (ω.1, (ω.2, M ω))) = entropy D := by
    have := PMF.entropy_map_eq_of_comp D (F := id)
      (e := fun ω : (Fin n → X) × (Fin n → Y) => (ω.1, (ω.2, M ω)))
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
      (fun _ _ => rfl)
    simpa [PMF.map_id] using this
  have hdetY : entropy (D.map fun ω => (ω.2, (ω.1, M ω))) = entropy D := by
    have := PMF.entropy_map_eq_of_comp D (F := id)
      (e := fun ω : (Fin n → X) × (Fin n → Y) => (ω.2, (ω.1, M ω)))
      (fun _ _ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj h).1)
      (fun _ _ => rfl)
    simpa [PMF.map_id] using this
  have hsubaddY : entropy (D.map fun ω => (ω.2, M ω)) ≤
    entropy (D.map Prod.snd) + entropy (D.map M) := by
    have hnn := PMF.mutualInfo_nonneg (D.map fun ω => (ω.2, M ω))
    rw [PMF.mutualInfo_map] at hnn; linarith
  have hsubaddX : entropy (D.map fun ω => (ω.1, M ω)) ≤
    entropy (D.map Prod.fst) + entropy (D.map M) := by
    have hnn := PMF.mutualInfo_nonneg (D.map fun ω => (ω.1, M ω))
    rw [PMF.mutualInfo_map] at hnn; linarith
  have hMI_def : mutualInfo D =
    entropy (D.map Prod.fst) + entropy (D.map Prod.snd) - entropy D := by
    have h : mutualInfo (D.map id) =
        entropy (D.map Prod.fst) + entropy (D.map Prod.snd) - entropy (D.map id) :=
      PMF.mutualInfo_map D Prod.fst Prod.snd
    simpa [PMF.map_id] using h
  have hM_le : entropy (D.map M) ≤ (p.depth : ℝ) :=
    ProtocolLeaf.entropy_runLeaf_le_depth D p Prod.fst Prod.snd
  have hsum_le :
      ∑ j : Fin n, condMutualInfo (D.map fun ω => (uCoord j ω, M ω, (ω.1 j, ω.2 j))) ≤
      (∑ j : Fin n,
        (entropy (D.map fun ω => (prefixX j ω.1, ω.1 j)) -
          entropy (D.map fun ω => prefixX j ω.1))) -
      (∑ j : Fin n,
        (entropy (D.map fun ω => ((prefixX j ω.1, (ω.2, M ω)), ω.1 j)) -
          entropy (D.map fun ω => (prefixX j ω.1, (ω.2, M ω))))) +
      ((∑ j : Fin n,
        (entropy (D.map fun ω => (suffixY j ω.2, ω.2 j)) -
          entropy (D.map fun ω => suffixY j ω.2))) -
      (∑ j : Fin n,
        (entropy (D.map fun ω => ((suffixY j ω.2, (ω.1, M ω)), ω.2 j)) -
          entropy (D.map fun ω => (suffixY j ω.2, (ω.1, M ω)))))) := by
    calc ∑ j : Fin n, condMutualInfo (D.map fun ω => (uCoord j ω, M ω, (ω.1 j, ω.2 j)))
        ≤ ∑ j : Fin n, _ := Finset.sum_le_sum fun j _ => hsplit_j j
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith

/-! ### 4. Three-way averaging extraction (`brwy_extract_good_coord`) -/

/-- **BRWY13 Information Extraction Theorem**: if a deterministic protocol `p` of depth `T` solves
the `n`-fold direct product `R^n` on a winning event `W` of probability at least `2^{-α n}` under
`(μ_X × μ_Y)^n` (`α > 0`, `n > 0`), then there exist a coordinate `j : Fin n` and a conditioning
context `u = (x_{<j}, y_{>j})` in the support of `D = (μ_X × μ_Y)^n | W` such that the conditioned
distribution `D_u = D | (U_j = u)` satisfies simultaneously:
1. every `ω ∈ D_u.support` solves coordinate `j` (`R (ω.1 j) (ω.2 j) (p.run ω.1 ω.2 j)`),
2. `(D_u(X_j, Y_j)).support ⊆ (μ_X × μ_Y).support`,
3. `D(D_u(X_j, Y_j) ‖ μ_X × μ_Y) ≤ 6 * α`,
4. `simKL p D_u j ≤ 3 * α`, and
5. `I_{D_u}(M; X_j, Y_j) ≤ 6 * (p.depth / n + α)`. -/
theorem brwy_extract_good_coord {n : ℕ} (hn : 0 < n) (R : X → Y → Z → Prop)
    (μX : PMF X) (μY : PMF Y) (p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Z))
    {α : ℝ} (hα : 0 < α)
    (hprob : (2 : ℝ) ^ (-α * (n : ℝ)) ≤
      ((prodDist μX μY n).toOuterMeasure
        {ω : (Fin n → X) × (Fin n → Y) | prodRel R n ω.1 ω.2 (p.run ω.1 ω.2)}).toReal) :
    ∃ (j : Fin n) (D_u : PMF ((Fin n → X) × (Fin n → Y))),
      (∀ ω ∈ D_u.support,
        R (ω.1 j) (ω.2 j) (ProtocolLeaf.leafOutput (ProtocolLeaf.runLeaf p ω.1 ω.2) j)) ∧
      ((D_u.map fun ω => (ω.1 j, ω.2 j)).support ⊆ (pairProdDist μX μY).support) ∧
      klBits (D_u.map fun ω => (ω.1 j, ω.2 j)) (pairProdDist μX μY) ≤ 6 * α ∧
      simKL p D_u j ≤ 3 * α ∧
      mutualInfo (D_u.map fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)) ≤
        6 * ((p.depth : ℝ) / (n : ℝ) + α) := by
  classical
  set W : Set ((Fin n → X) × (Fin n → Y)) :=
    {ω | prodRel R n ω.1 ω.2 (p.run ω.1 ω.2)}
  have hposW : 0 < ((prodDist μX μY n).toOuterMeasure W).toReal :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hprob
  have hW : ∃ ω ∈ W, ω ∈ (prodDist μX μY n).support := by
    by_contra hnone
    push Not at hnone
    have hzero : (prodDist μX μY n).toOuterMeasure W = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun ω _ => ?_
      by_cases hωW : ω ∈ W
      · have h0 := (PMF.apply_eq_zero_iff _ _).mpr (hnone ω hωW)
        simp [Set.indicator_of_mem hωW, h0]
      · simp [Set.indicator_of_notMem hωW]
    rw [hzero, ENNReal.toReal_zero] at hposW
    exact lt_irrefl _ hposW
  set D : PMF ((Fin n → X) × (Fin n → Y)) := (prodDist μX μY n).filter W hW
  have hsuppD : D.support ⊆ (prodDist μX μY n).support := klBits_support_filter_subset _ W hW
  have hkl_le : klBits D (prodDist μX μY n) ≤ α * (n : ℝ) := by
    rw [klBits_filter_eq _ W hW]
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) hprob
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    linarith
  have h12 := brwyPotential_and_input_kl_le D μX μY hsuppD
  have hsim := (sum_simKL_le_brwyPotential p D).trans (h12.1.trans hkl_le)
  have hinp : _ ≤ 2 * (α * (n : ℝ)) := h12.2.trans (by linarith)
  have hext : _ ≤ 2 * ((p.depth : ℝ) + α * (n : ℝ)) :=
    (sum_ext_info_le p D μX μY hsuppD).trans (by linarith)
  -- Three-way Markov averaging over `(j, u)`!
  set B₁ : ℝ := 6 * α
  set B₂ : ℝ := 3 * α
  set B₃ : ℝ := 6 * ((p.depth : ℝ) / (n : ℝ) + α)
  have hB₁ : 0 < B₁ := by positivity
  have hB₂ : 0 < B₂ := by positivity
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hB₃ : 0 < B₃ := by positivity
  -- Show the double weighted sum of `f₁/B₁ + f₂/B₂ + f₃/B₃` is at most `n`.
  have havg_le :
      ∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
        ((D.map (uCoord j)) u).toReal *
          (klBits ((condDist D (uCoord j) u).map fun ω => (ω.1 j,
            ω.2 j)) (pairProdDist μX μY) / B₁ +
           simKL p (condDist D (uCoord j) u) j / B₂ +
           mutualInfo ((condDist D (uCoord j) u).map fun ω =>
             ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)) / B₃) ≤ (n : ℝ) := by
    have hext_eq :
        ∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
          ((D.map (uCoord j)) u).toReal *
            mutualInfo ((condDist D (uCoord j) u).map fun ω =>
              ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)) =
        ∑ j : Fin n, condMutualInfo
          (D.map fun ω => (uCoord j ω, ProtocolLeaf.runLeaf p ω.1 ω.2, (ω.1 j, ω.2 j))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [condMutualInfo_swap_right, condMutualInfo_eq_sum_mutualInfo]
    have hsplit_sum :
        ∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
          ((D.map (uCoord j)) u).toReal *
            (klBits ((condDist D (uCoord j) u).map fun ω => (ω.1 j, ω.2 j)) (pairProdDist μX μY) /
              B₁ +
             simKL p (condDist D (uCoord j) u) j / B₂ +
             mutualInfo ((condDist D (uCoord j) u).map fun ω =>
               ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)) / B₃) =
        (∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
          ((D.map (uCoord j)) u).toReal *
            klBits ((condDist D (uCoord j) u).map fun ω => (ω.1 j, ω.2 j))
              (pairProdDist μX μY)) / B₁ +
        (∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
          ((D.map (uCoord j)) u).toReal * simKL p (condDist D (uCoord j) u) j) / B₂ +
        (∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
          ((D.map (uCoord j)) u).toReal *
            mutualInfo ((condDist D (uCoord j) u).map fun ω =>
              ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2))) / B₃ := by
      simp only [mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hsplit_sum, hext_eq]
    have ht1 : (∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
        ((D.map (uCoord j)) u).toReal *
          klBits ((condDist D (uCoord j) u).map fun ω => (ω.1 j, ω.2 j))
            (pairProdDist μX μY)) / B₁ ≤ (n : ℝ) / 3 := by
      rw [div_le_iff₀ hB₁]
      dsimp only [B₁]; linarith
    have ht2 : (∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
        ((D.map (uCoord j)) u).toReal * simKL p (condDist D (uCoord j) u) j) / B₂ ≤
          (n : ℝ) / 3 := by
      rw [div_le_iff₀ hB₂]
      dsimp only [B₂]; linarith
    have ht3 : (∑ j : Fin n, condMutualInfo
        (D.map fun ω => (uCoord j ω, ProtocolLeaf.runLeaf p ω.1 ω.2, (ω.1 j, ω.2 j)))) / B₃ ≤
        (n : ℝ) / 3 := by
      rw [div_le_iff₀ hB₃]
      have hB3_mul : (n : ℝ) / 3 * B₃ = 2 * ((p.depth : ℝ) + α * (n : ℝ)) := by
        dsimp only [B₃]; field_simp; ring
      linarith
    linarith
  -- Extract a witness `(j, u)` in the support with score `≤ 1`!
  have hexists : ∃ (j : Fin n) (u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y)),
      u ∈ (D.map (uCoord j)).support ∧
      klBits ((condDist D (uCoord j) u).map fun ω => (ω.1 j, ω.2 j)) (pairProdDist μX μY) / B₁ +
        simKL p (condDist D (uCoord j) u) j / B₂ +
        mutualInfo ((condDist D (uCoord j) u).map fun ω =>
          ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)) / B₃ ≤ 1 := by
    by_contra hnone
    push Not at hnone
    have hgt : (n : ℝ) <
        ∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
          ((D.map (uCoord j)) u).toReal *
            (klBits ((condDist D (uCoord j) u).map fun ω => (ω.1 j, ω.2 j)) (pairProdDist μX μY) /
              B₁ +
             simKL p (condDist D (uCoord j) u) j / B₂ +
             mutualInfo ((condDist D (uCoord j) u).map fun ω =>
               ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)) / B₃) := by
      have hn_eq : (n : ℝ) = ∑ j : Fin n,
          ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
            ((D.map (uCoord j)) u).toReal * 1 := by
        simp only [mul_one, PMF.sum_toReal, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      rw [hn_eq]
      refine Finset.sum_lt_sum (fun j _ => Finset.sum_le_sum fun u _ => ?_) ?_
      · by_cases hu : u ∈ (D.map (uCoord j)).support
        · exact mul_le_mul_of_nonneg_left (hnone j u hu).le ENNReal.toReal_nonneg
        · have h0 : (D.map (uCoord j)) u = 0 := (PMF.apply_eq_zero_iff _ _).mpr hu
          simp [h0]
      · let j₀ : Fin n := ⟨0, hn⟩
        obtain ⟨u₀, hu₀⟩ := (D.map (uCoord j₀)).support_nonempty
        refine ⟨j₀, Finset.mem_univ _, Finset.sum_lt_sum (fun u _ => ?_)
          ⟨u₀, Finset.mem_univ _, ?_⟩⟩
        · by_cases hu : u ∈ (D.map (uCoord j₀)).support
          · exact mul_le_mul_of_nonneg_left (hnone j₀ u hu).le ENNReal.toReal_nonneg
          · have h0 : (D.map (uCoord j₀)) u = 0 := (PMF.apply_eq_zero_iff _ _).mpr hu
            simp [h0]
        · exact mul_lt_mul_of_pos_left (hnone j₀ u₀ hu₀)
            (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hu₀) (PMF.apply_ne_top _ _))
    linarith
  obtain ⟨j, u, hu, hscore⟩ := hexists
  set D_u := condDist D (uCoord j) u
  have hsupp_u : (D_u.map fun ω => (ω.1 j, ω.2 j)).support ⊆ (pairProdDist μX μY).support := by
    intro xy hxy
    rw [PMF.mem_support_map_iff] at hxy
    obtain ⟨ω, hω, rfl⟩ := hxy
    exact mem_support_pairProdDist_of_mem_prodDist μX μY
      (hsuppD (condDist_support_subset D (uCoord j) hu hω)) j
  have hf1_nn : 0 ≤ klBits (D_u.map fun ω => (ω.1 j, ω.2 j)) (pairProdDist μX μY) / B₁ :=
    div_nonneg (klBits_nonneg hsupp_u) hB₁.le
  have hf2_nn : 0 ≤ simKL p D_u j / B₂ := div_nonneg (simKL_nonneg p D_u j) hB₂.le
  have hf3_nn : 0 ≤ mutualInfo (D_u.map fun ω =>
      ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)) / B₃ :=
    div_nonneg (PMF.mutualInfo_nonneg _) hB₃.le
  refine ⟨j, D_u, ?_, hsupp_u, ?_, ?_, ?_⟩
  · intro ω hω
    have hωD : ω ∈ D.support := condDist_support_subset D (uCoord j) hu hω
    have hωW : ω ∈ W := by
      rw [PMF.mem_support_iff, PMF.filter_apply] at hωD
      by_contra hnot
      simp [hnot] at hωD
    rw [ProtocolLeaf.leafOutput_runLeaf]
    exact hωW j
  · have : klBits (D_u.map fun ω => (ω.1 j, ω.2 j)) (pairProdDist μX μY) / B₁ ≤ 1 := by linarith
    exact (div_le_one hB₁).mp this
  · have : simKL p D_u j / B₂ ≤ 1 := by linarith
    exact (div_le_one hB₂).mp this
  · have : mutualInfo (D_u.map fun ω =>
        ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)) / B₃ ≤ 1 := by linarith
    exact (div_le_one hB₃).mp this

end BRWYExtraction

end Papers.arxiv_2411_03296

end
