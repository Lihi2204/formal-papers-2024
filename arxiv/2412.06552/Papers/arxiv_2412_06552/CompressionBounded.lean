module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.CompressionDistributions
public import Papers.arxiv_2412_06552.SkewDirectSum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Efficiency of Bounded-Bias Compression and `λ`-Bounded Average-Case Direct Sum

Formalization of the efficiency analysis of Section 6.1 of `arXiv:2412.06552`:
`q̄(Alg3(T), μ) ≤ (2 / λ) · sq(T, μ)` (`lemma:efficiency_bounded_distribution`),
`D̄_ε(f, μ) ≤ (2 / λ) · S_ε(f, μ)` (`theorem:bound_avgD_bounded_mu`), and the `λ`-bounded
average-case direct sum `D̄_ε(f^k, μ^k) ≥ (λ / 2) · k · D̄_ε(f, μ)`
(`theorem:direct_sum_for_constant_bounded_avgD`).

## Main results

* `efficiency_bounded_distribution`: `q̄(Alg3(T), μ) ≤ (2 / λ) · sq(T, μ)`
  (`lemma:efficiency_bounded_distribution`).
* `bound_avgD_bounded_mu`: `D̄_ε(f, μ) ≤ (2 / λ) · S_ε(f, μ)` (`theorem:bound_avgD_bounded_mu`).
* `direct_sum_for_constant_bounded_avgD`: `D̄_ε(f^k, μ^k) ≥ (λ / 2) · k · D̄_ε(f, μ)`
  (`theorem:direct_sum_for_constant_bounded_avgD`).
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

section CompressionBounded

variable {ι β : Type*} [Fintype ι]

/-- Marginal probability of an event `{ρ|_{S0} = 0, ρ|_{Ss} = ★}` under the explicit joint
distribution `explicitXWeight * explicitRWeight` at any reachable state `(M, A, p)`. -/
private theorem explicit_joint_mass_event [DecidableEq ι] {μ : PMF (ι → ZMod 2)}
    (hzb : IsZeroBiased μ)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) (S0 Ss : Finset ι)
    (hinv : RankInvariant M p) (hdir : A.direction = orthSub M)
    (hne : ∃ x₀ ∈ A, ∀ j ∈ viewZero p, x₀ j = 0)
    (hS0 : S0 ⊆ viewUnknown p) (hSs : Ss ⊆ viewUnknown p) (hdisj : Disjoint S0 Ss) :
    (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
        if (∀ j ∈ S0, ρ j = .zero) ∧ (∀ j ∈ Ss, ρ j = .star) then
          explicitXWeight μ A p x * explicitRWeight μ p x ρ
        else 0) =
      (∏ j ∈ S0, (1 - coordDelta μ j)) * (∏ j ∈ Ss, coordDelta μ j) := by
  classical
  -- Push sum over `x` through the bijection `equiv_unknown_of_rankInvariant`!
  let e : {x : ι → ZMod 2 // x ∈ A ∧ ∀ j ∈ viewZero p, x j = 0} ≃ (viewUnknown p → ZMod 2) :=
    Equiv.ofBijective _ (equiv_unknown_of_rankInvariant hinv hdir hne)
  -- For each `x` with `x ∈ A ∧ x|_{S_0(p)} = 0`, sum over `ρ` factors across `viewUnknown p`!
  have hsum_ρ : ∀ x : ι → ZMod 2,
      (∑ ρ : PartialFixing ι,
          if (∀ j ∈ S0, ρ j = .zero) ∧ (∀ j ∈ Ss, ρ j = .star) then
            explicitRWeight μ p x ρ
          else 0) =
        (∏ j ∈ S0, if x j = 1 then (0 : ℝ) else 1 - condStarProb μ j) *
          (∏ j ∈ Ss, if x j = 1 then (1 : ℝ) else condStarProb μ j) := by
    intro x
    let w : ι → FixingVal → ℝ := fun j v =>
      match p j with
      | .zero => if v = .zero then 1 else 0
      | .star => if v = .star then 1 else 0
      | .unknown =>
        let ok : Bool :=
          if j ∈ S0 then decide (v = .zero)
          else if j ∈ Ss then decide (v = .star) else true
        if ok then
          if x j = 1 then (if v = .star then 1 else 0)
          else (if v = .star then condStarProb μ j else 1 - condStarProb μ j)
        else 0
    have hterm : ∀ ρ : PartialFixing ι,
        (if (∀ j ∈ S0, ρ j = .zero) ∧ (∀ j ∈ Ss, ρ j = .star) then
            explicitRWeight μ p x ρ
          else 0) = ∏ j : ι, w j (ρ j) := by
      intro ρ
      by_cases hcond : ((∀ j ∈ S0, ρ j = .zero) ∧ (∀ j ∈ Ss, ρ j = .star)) ∧
          FixingConsistent ρ p
      · obtain ⟨⟨h0, hs⟩, hc⟩ := hcond
        have h0s : ((∀ j ∈ S0, ρ j = .zero) ∧ (∀ j ∈ Ss, ρ j = .star)) ↔ True :=
          iff_true_intro ⟨h0, hs⟩
        simp only [h0s, ↓reduceIte, explicitRWeight_of_consistent hc]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : ι => p j = .unknown)]
        have h1 : (∏ j ∈ Finset.univ.filter (fun j : ι => p j = .unknown), w j (ρ j)) =
            ∏ j ∈ viewUnknown p,
              if x j = 1 then (if ρ j = .star then (1 : ℝ) else 0)
              else (if ρ j = .star then condStarProb μ j else 1 - condStarProb μ j) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hpu := (Finset.mem_filter.mp hj).2
          by_cases hj0 : j ∈ S0
          · simp [w, hpu, hj0, h0 j hj0]
          · by_cases hjs : j ∈ Ss
            · simp [w, hpu, hj0, hjs, hs j hjs]
            · simp [w, hpu, hj0, hjs]
        have h2 : (∏ j ∈ Finset.univ.filter (fun j : ι => ¬p j = .unknown), w j (ρ j)) = 1 := by
          refine Finset.prod_eq_one fun j hj => ?_
          have hnu := (Finset.mem_filter.mp hj).2
          cases hp : p j
          · simp [w, hp, (hc j).1 hp]
          · simp [w, hp, (hc j).2 hp]
          · exact (hnu hp).elim
        rw [h1, h2, mul_one]
      · have hzero : (if (∀ j ∈ S0, ρ j = .zero) ∧ (∀ j ∈ Ss, ρ j = .star) then
            explicitRWeight μ p x ρ else 0) = 0 := by
          by_cases h1 : (∀ j ∈ S0, ρ j = .zero) ∧ (∀ j ∈ Ss, ρ j = .star)
          · have hnc : ¬FixingConsistent ρ p := fun hc => hcond ⟨h1, hc⟩
            simp [explicitRWeight_of_not_consistent hnc]
          · simp [h1]
        rw [hzero]; symm
        by_cases h1 : (∀ j ∈ S0, ρ j = .zero) ∧ (∀ j ∈ Ss, ρ j = .star)
        · have hnc : ¬FixingConsistent ρ p := fun hc => hcond ⟨h1, hc⟩
          rw [fixingConsistent_iff] at hnc; push Not at hnc
          obtain ⟨j₀, hj₀⟩ := hnc
          refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
          cases hp : p j₀
          · have hne : ρ j₀ ≠ .zero := fun h => by
              have hst := (hj₀ (fun _ => h)).1
              rw [hp] at hst; exact TriState.noConfusion hst
            simp [w, hp, hne]
          · have hne : ρ j₀ ≠ .star :=
              (hj₀ (fun h0 => by rw [hp] at h0; exact TriState.noConfusion h0)).2
            simp [w, hp, hne]
          · exfalso
            have hst := (hj₀ (fun h0 => by rw [hp] at h0; exact TriState.noConfusion h0)).1
            rw [hp] at hst; exact TriState.noConfusion hst
        · push Not at h1
          by_cases h0 : ∀ j ∈ S0, ρ j = .zero
          · obtain ⟨j₀, hj₀s, hj₀ne⟩ := h1 h0
            have hpu := (Finset.mem_filter.mp (hSs hj₀s)).2
            have hj₀0 : j₀ ∉ S0 := Finset.disjoint_right.mp hdisj hj₀s
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            simp [w, hpu, hj₀0, hj₀s, hj₀ne]
          · push Not at h0
            obtain ⟨j₀, hj₀0, hj₀ne⟩ := h0
            have hpu := (Finset.mem_filter.mp (hS0 hj₀0)).2
            refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
            simp [w, hpu, hj₀0, hj₀ne]
    simp_rw [hterm, ← Fintype.prod_sum w]
    have hsum_j : ∀ j : ι, (∑ v : FixingVal, w j v) =
        if j ∈ S0 then (if x j = 1 then (0 : ℝ) else 1 - condStarProb μ j)
        else if j ∈ Ss then (if x j = 1 then (1 : ℝ) else condStarProb μ j)
        else 1 := fun j => by
      rw [show (Finset.univ : Finset FixingVal) = {FixingVal.zero, FixingVal.star} by rfl,
        Finset.sum_pair (by decide : FixingVal.zero ≠ FixingVal.star)]
      by_cases hj0 : j ∈ S0
      · have hpu := (Finset.mem_filter.mp (hS0 hj0)).2
        simp [w, hpu, hj0]
      · by_cases hjs : j ∈ Ss
        · have hpu := (Finset.mem_filter.mp (hSs hjs)).2
          simp [w, hpu, hj0, hjs]
        · cases hp : p j <;> simp [w, hp, hj0, hjs]
          split_ifs <;> ring
    simp_rw [hsum_j]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : ι => j ∈ S0 ∪ Ss)]
    have hfilt1 : Finset.univ.filter (fun j : ι => j ∈ S0 ∪ Ss) = S0 ∪ Ss := by ext j; simp
    rw [hfilt1, Finset.prod_union hdisj]
    have h1 : (∏ j ∈ S0, if j ∈ S0 then (if x j = 1 then (0 : ℝ) else 1 - condStarProb μ j)
        else if j ∈ Ss then (if x j = 1 then (1 : ℝ) else condStarProb μ j) else 1) =
        ∏ j ∈ S0, if x j = 1 then (0 : ℝ) else 1 - condStarProb μ j :=
      Finset.prod_congr rfl fun j hj => by simp [hj]
    have h2 : (∏ j ∈ Ss, if j ∈ S0 then (if x j = 1 then (0 : ℝ) else 1 - condStarProb μ j)
        else if j ∈ Ss then (if x j = 1 then (1 : ℝ) else condStarProb μ j) else 1) =
        ∏ j ∈ Ss, if x j = 1 then (1 : ℝ) else condStarProb μ j :=
      Finset.prod_congr rfl fun j hj => by simp [hj, Finset.disjoint_right.mp hdisj hj]
    have h3 : (∏ j ∈ Finset.univ.filter (fun j : ι => ¬j ∈ S0 ∪ Ss),
        if j ∈ S0 then (if x j = 1 then (0 : ℝ) else 1 - condStarProb μ j)
        else if j ∈ Ss then (if x j = 1 then (1 : ℝ) else condStarProb μ j) else 1) = 1 :=
      Finset.prod_eq_one fun j hj => by
        have hn := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_union, not_or] at hn
        simp [hn.1, hn.2]
    rw [h1, h2, h3, mul_one]
  have hpull_x :
      (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
          if (∀ j ∈ S0, ρ j = .zero) ∧ (∀ j ∈ Ss, ρ j = .star) then
            explicitXWeight μ A p x * explicitRWeight μ p x ρ
          else 0) =
        ∑ x : ι → ZMod 2, explicitXWeight μ A p x *
          ((∏ j ∈ S0, if x j = 1 then (0 : ℝ) else 1 - condStarProb μ j) *
            (∏ j ∈ Ss, if x j = 1 then (1 : ℝ) else condStarProb μ j)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hsum_ρ x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => by split_ifs <;> ring
  rw [hpull_x]
  let fcoord : viewUnknown p → ZMod 2 → ℝ := fun j b =>
    (μ.map (fun y => y j.1) b).toReal *
      (if j.1 ∈ S0 then (if b = 1 then (0 : ℝ) else 1 - condStarProb μ j.1)
       else if j.1 ∈ Ss then (if b = 1 then (1 : ℝ) else condStarProb μ j.1)
       else 1)
  have hsum_e :
      (∑ x : ι → ZMod 2, explicitXWeight μ A p x *
          ((∏ j ∈ S0, if x j = 1 then (0 : ℝ) else 1 - condStarProb μ j) *
            (∏ j ∈ Ss, if x j = 1 then (1 : ℝ) else condStarProb μ j))) =
        ∑ w : viewUnknown p → ZMod 2, ∏ j : viewUnknown p, fcoord j (w j) := by
    have h1 :
        (∑ x : ι → ZMod 2, explicitXWeight μ A p x *
            ((∏ j ∈ S0, if x j = 1 then (0 : ℝ) else 1 - condStarProb μ j) *
              (∏ j ∈ Ss, if x j = 1 then (1 : ℝ) else condStarProb μ j))) =
          ∑ x : {x : ι → ZMod 2 // x ∈ A ∧ ∀ j ∈ viewZero p, x j = 0},
            ∏ j : viewUnknown p, fcoord j (e x j) := by
      simp only [explicitXWeight_eq, ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      let sA := Finset.univ.filter fun x : ι → ZMod 2 => x ∈ A ∧ ∀ j ∈ viewZero p, x j = 0
      rw [← Finset.sum_coe_sort sA]
      refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => by simp [sA]) _ _ fun x => ?_
      have hS0s : S0 ∪ Ss ⊆ viewUnknown p := Finset.union_subset hS0 hSs
      have hprod_unk :
          (∏ j : viewUnknown p,
            fcoord j (e ((Equiv.subtypeEquivRight fun x => by simp [sA]) x) j)) =
            (∏ j ∈ viewUnknown p, (μ.map (fun y => y j) (x.1 j)).toReal) *
              (∏ j ∈ viewUnknown p,
                if j ∈ S0 then (if x.1 j = 1 then (0 : ℝ) else 1 - condStarProb μ j)
                else if j ∈ Ss then (if x.1 j = 1 then (1 : ℝ) else condStarProb μ j)
                else 1) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_coe_sort (viewUnknown p) fun j =>
          (μ.map (fun y => y j) (x.1 j)).toReal *
            (if j ∈ S0 then (if x.1 j = 1 then (0 : ℝ) else 1 - condStarProb μ j)
             else if j ∈ Ss then (if x.1 j = 1 then (1 : ℝ) else condStarProb μ j)
             else 1)
      rw [hprod_unk]; congr 1
      rw [← Finset.prod_sdiff hS0s, Finset.prod_union hdisj]
      have hrest : (∏ j ∈ viewUnknown p \ (S0 ∪ Ss),
          if j ∈ S0 then (if x.1 j = 1 then (0 : ℝ) else 1 - condStarProb μ j)
          else if j ∈ Ss then (if x.1 j = 1 then (1 : ℝ) else condStarProb μ j) else 1) = 1 :=
        Finset.prod_eq_one fun j hj => by
          have hn := (Finset.mem_sdiff.mp hj).2
          simp only [Finset.mem_union, not_or] at hn; simp [hn.1, hn.2]
      have ha : (∏ j ∈ S0, if j ∈ S0 then (if x.1 j = 1 then (0 : ℝ) else 1 - condStarProb μ j)
          else if j ∈ Ss then (if x.1 j = 1 then (1 : ℝ) else condStarProb μ j) else 1) =
          ∏ j ∈ S0, if x.1 j = 1 then (0 : ℝ) else 1 - condStarProb μ j :=
        Finset.prod_congr rfl fun j hj => by simp [hj]
      have hb : (∏ j ∈ Ss, if j ∈ S0 then (if x.1 j = 1 then (0 : ℝ) else 1 - condStarProb μ j)
          else if j ∈ Ss then (if x.1 j = 1 then (1 : ℝ) else condStarProb μ j) else 1) =
          ∏ j ∈ Ss, if x.1 j = 1 then (1 : ℝ) else condStarProb μ j :=
        Finset.prod_congr rfl fun j hj => by simp [hj, Finset.disjoint_right.mp hdisj hj]
      rw [hrest, one_mul, ha, hb]
    rw [h1]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hsum_e, ← Fintype.prod_sum fcoord]
  have hcoord_sum : ∀ j : viewUnknown p, (∑ b : ZMod 2, fcoord j b) =
      if j.1 ∈ S0 then 1 - coordDelta μ j.1
      else if j.1 ∈ Ss then coordDelta μ j.1
      else 1 := by
    intro ⟨j, hj⟩
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
      Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    have hδ := coordDelta_eq_of_isZeroBiased hzb j
    have hsum1 : (μ.map (fun y => y j) 0).toReal + (μ.map (fun y => y j) 1).toReal = 1 := by
      have h := PMF.sum_toReal (μ.map fun y => y j)
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at h
      exact h
    have hδ1 := coordDelta_le_one μ j
    have hden : 2 - coordDelta μ j ≠ 0 := by linarith
    have hm1 : (μ.map (fun y => y j) 1).toReal = coordDelta μ j / 2 := by linarith
    have hm0 : (μ.map (fun y => y j) 0).toReal = 1 - coordDelta μ j / 2 := by linarith
    by_cases hj0 : j ∈ S0
    · simp only [fcoord, hj0, ↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide, mul_zero, add_zero,
        hm0, condStarProb_eq]
      field_simp [hden]; ring
    · by_cases hjs : j ∈ Ss
      · simp only [fcoord, hj0, hjs, ↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide, mul_one,
          hm0, hm1, condStarProb_eq]
        field_simp [hden]; ring
      · simp only [fcoord, hj0, hjs, ↓reduceIte, mul_one, hsum1]
  simp_rw [hcoord_sum]
  rw [Finset.prod_coe_sort (viewUnknown p)
    (fun j => if j ∈ S0 then 1 - coordDelta μ j else if j ∈ Ss then coordDelta μ j else 1)]
  have hS0s : S0 ∪ Ss ⊆ viewUnknown p := Finset.union_subset hS0 hSs
  rw [← Finset.prod_sdiff hS0s, Finset.prod_union hdisj]
  have hrest : (∏ j ∈ viewUnknown p \ (S0 ∪ Ss),
      if j ∈ S0 then 1 - coordDelta μ j else if j ∈ Ss then coordDelta μ j else 1) = 1 :=
    Finset.prod_eq_one fun j hj => by
      have hn := (Finset.mem_sdiff.mp hj).2
      simp only [Finset.mem_union, not_or] at hn; simp [hn.1, hn.2]
  have h1 : (∏ j ∈ S0, if j ∈ S0 then 1 - coordDelta μ j else if j ∈ Ss then coordDelta μ j
      else 1) = ∏ j ∈ S0, (1 - coordDelta μ j) :=
    Finset.prod_congr rfl fun j hj => by simp [hj]
  have h2 : (∏ j ∈ Ss, if j ∈ S0 then 1 - coordDelta μ j else if j ∈ Ss then coordDelta μ j
      else 1) = ∏ j ∈ Ss, coordDelta μ j :=
    Finset.prod_congr rfl fun j hj => by simp [hj, Finset.disjoint_right.mp hdisj hj]
  rw [hrest, one_mul, h1, h2]

omit [Fintype ι] in
/-- Exact characterization of `altLoopStep ρ q L` by the first `★`-index in `L`. -/
private theorem altLoopStep_char [DecidableEq ι] (L : List ι) (q : PartialView ι)
    (ρ : PartialFixing ι) (hnd : L.Nodup) (hunk : ∀ j ∈ L, q j = .unknown) :
    ∃ idx : Fin (L.length + 1),
      (∀ s : ℕ, (hs : s < idx.val) → ρ (L[s]'(by omega)) = .zero) ∧
      (∀ h : idx.val < L.length, ρ (L[idx.val]'h) = .star) ∧
      (altLoopStep ρ q L).1 = (fun j =>
        if L[idx.val]? = some j then TriState.star
        else if j ∈ L.take idx.val then TriState.zero
        else q j) ∧
      (altLoopStep ρ q L).2 = min (idx.val + 1) L.length := by
  classical
  induction L generalizing q with
  | nil =>
    exact ⟨⟨0, by simp⟩, fun _ hs => (Nat.not_lt_zero _ hs).elim, fun h => by simp at h,
      by ext j; simp [altLoopStep_nil], by simp [altLoopStep_nil]⟩
  | cons j js ihL =>
    have hj_not_js : j ∉ js := (List.nodup_cons.mp hnd).1
    by_cases hρj : ρ j = .star
    · refine ⟨⟨0, by simp⟩, fun _ hs => (Nat.not_lt_zero _ hs).elim,
        fun _ => by simpa using hρj, ?_, ?_⟩
      · ext k
        simp only [altLoopStep_cons, hρj, ↓reduceIte, List.take_zero, List.not_mem_nil,
          List.getElem?_cons_zero, Option.some.injEq]
        by_cases hkj : k = j
        · rcases hkj with rfl; simp
        · simp [hkj, Ne.symm hkj]
      · simp [altLoopStep_cons, hρj]
    · have hρj0 : ρ j = .zero := by
        cases h : ρ j with
        | zero => rfl
        | star => exact (hρj h).elim
      obtain ⟨idx, hpre0, hst, hp_eq, hq_eq⟩ := ihL (Function.update q j TriState.zero)
        (List.nodup_cons.mp hnd).2 (fun k hk => by
          have hkj : k ≠ j := fun h => hj_not_js (h ▸ hk)
          simp [Function.update_of_ne hkj, hunk k (List.mem_cons_of_mem j hk)])
      refine ⟨⟨idx.val + 1, by simp; omega⟩, ?_, ?_, ?_, ?_⟩
      · intro s hs
        cases s with
        | zero => simpa using hρj0
        | succ s' => simpa using hpre0 s' (Nat.lt_of_succ_lt_succ hs)
      · intro hlt
        simpa using hst (by simp at hlt; omega)
      · simp only [altLoopStep_cons, hρj, ↓reduceIte, hp_eq]
        ext k
        by_cases hkj : k = j
        · rcases hkj with rfl
          have hnone : js[idx.val]? ≠ some k := fun h => hj_not_js (List.mem_of_getElem? h)
          simp only [List.getElem?_cons_succ, List.take_succ_cons, List.mem_cons, true_or,
            ↓reduceIte, hnone, Function.update_self, ite_self]
        · simp only [List.getElem?_cons_succ, List.take_succ_cons, List.mem_cons, hkj,
            false_or, Function.update_of_ne hkj]
      · simp only [altLoopStep_cons, hρj, ↓reduceIte, hq_eq, List.length_cons]
        omega

/-- Single-node query bound for `lemma:efficiency_bounded_distribution` when `D ≠ []`. -/
private theorem altAlgQueries_node_bound [DecidableEq ι] {lam : ℝ} {μ : PMF (ι → ZMod 2)}
    (hlam : IsLambdaBounded lam μ) (hzb : IsZeroBiased μ)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) (a : ι → ZMod 2)
    (hinv : RankInvariant M p) (hdir : A.direction = orthSub M)
    (hne : ∃ x₀ ∈ A, ∀ j ∈ viewZero p, x₀ j = 0)
    (hD : ((coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)) ≠ []) :
    let M' := M ⊔ Submodule.span (ZMod 2) {a}
    let D := (coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)
    (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
        explicitXWeight μ A p x * explicitRWeight μ p x ρ *
          (((altLoopStep ρ p D).2 + 1 : ℕ) : ℝ)) ≤
      (2 / lam) * ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
        explicitXWeight μ A p x * explicitRWeight μ p x ρ *
          ((if coordRank (fixingStarSet ρ) M' = coordRank (fixingStarSet ρ) M + 1
            then 1 else 0 : ℕ) : ℝ) := by
  classical
  intro M' D
  obtain ⟨_, hlam0, _, hcoord_lam⟩ := hlam
  have hδ_ge : ∀ j : ι, lam ≤ coordDelta μ j := fun j => by
    rw [coordDelta_eq_of_isZeroBiased hzb j]; linarith [(hcoord_lam j).1]
  have hδ_le : ∀ j : ι, coordDelta μ j ≤ 1 := fun j => coordDelta_le_one μ j
  have hD_nd : D.Nodup := nodup_coordOrder.filter _
  have hD_mem : ∀ j : ι, j ∈ D ↔ j ∈ activeCoords M a p := fun j => by
    simp [D, mem_coordOrder]
  have hsq_lb :
      1 - ∏ j ∈ activeCoords M a p, (1 - coordDelta μ j) ≤
        ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
          explicitXWeight μ A p x * explicitRWeight μ p x ρ *
            ((if coordRank (fixingStarSet ρ) M' = coordRank (fixingStarSet ρ) M + 1
              then 1 else 0 : ℕ) : ℝ) := by
    have hall0_prob :
        (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
            if ∀ j ∈ activeCoords M a p, ρ j = .zero then
              explicitXWeight μ A p x * explicitRWeight μ p x ρ
            else 0) = ∏ j ∈ activeCoords M a p, (1 - coordDelta μ j) := by
      have h := explicit_joint_mass_event hzb M A p (activeCoords M a p) ∅ hinv hdir hne
        (activeCoords_subset_unknown M a p) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
      simpa using h
    have htot1 : (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
        explicitXWeight μ A p x * explicitRWeight μ p x ρ) = 1 := by
      simp_rw [← Finset.mul_sum, sum_explicitRWeight_eq_one, mul_one]
      exact sum_explicitXWeight_eq_one hinv hdir hne
    rw [← hall0_prob]
    have hsub_eq :
        (1 : ℝ) -
            (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              if ∀ j ∈ activeCoords M a p, ρ j = .zero then
                explicitXWeight μ A p x * explicitRWeight μ p x ρ
              else 0) =
          (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
            explicitXWeight μ A p x * explicitRWeight μ p x ρ) -
          (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
            if ∀ j ∈ activeCoords M a p, ρ j = .zero then
              explicitXWeight μ A p x * explicitRWeight μ p x ρ
            else 0) := by rw [htot1]
    rw [hsub_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ρ _ => ?_
    by_cases hc : FixingConsistent ρ p
    · by_cases hall0 : ∀ j ∈ activeCoords M a p, ρ j = .zero
      · simp only [iff_true_intro hall0, ↓reduceIte, sub_self]
        exact mul_nonneg (mul_nonneg (explicitXWeight_nonneg _ _ _ _)
          (explicitRWeight_nonneg _ _ _ _)) (Nat.cast_nonneg _)
      · simp only [iff_false_intro hall0, ↓reduceIte, sub_zero]
        push Not at hall0
        obtain ⟨j₀, hj₀D, hj₀ne⟩ := hall0
        have hρj₀ : ρ j₀ = .star := by
          cases h : ρ j₀ with
          | zero => exact (hj₀ne h).elim
          | star => rfl
        have hsub1 : insert j₀ (viewStar p) ⊆ fixingStarSet ρ := by
          intro k hk
          simp only [Finset.mem_insert, mem_viewStar, mem_fixingStarSet] at hk ⊢
          rcases hk with rfl | hks
          · exact hρj₀
          · exact (hc k).2 hks
        have hsub2 : fixingStarSet ρ ⊆ viewNeZero p := by
          intro k hk
          have hks := (Finset.mem_filter.mp hk).2
          simp only [mem_viewNeZero]
          intro h0
          have := (hc k).1 h0; rw [this] at hks; exact FixingVal.noConfusion hks
        have hrk1 : coordRank (viewStar p) M' + 1 ≤ coordRank (fixingStarSet ρ) M' := by
          have hinc := (mem_activeCoords.mp hj₀D).2
          rw [← hinc]; exact coordRank_mono_set hsub1 M'
        have hrk2 : coordRank (fixingStarSet ρ) M ≤ coordRank (viewStar p) M' := by
          calc
            coordRank (fixingStarSet ρ) M ≤ coordRank (viewNeZero p) M :=
              coordRank_mono_set hsub2 M
            _ = coordRank (viewStar p) M := hinv.1
            _ ≤ coordRank (viewStar p) M' := coordRank_mono_sub le_sup_left
        have hrk3 : coordRank (fixingStarSet ρ) M' ≤ coordRank (fixingStarSet ρ) M + 1 :=
          coordRank_sup_singleton_le (fixingStarSet ρ) M a
        have hrk_eq : coordRank (fixingStarSet ρ) M' = coordRank (fixingStarSet ρ) M + 1 := by
          omega
        simp [hrk_eq]
    · simp [explicitRWeight_of_not_consistent hc]
  have hqLoop_eq : ∀ ρ : PartialFixing ι,
      ((altLoopStep ρ p D).2 : ℝ) =
        ∑ t : Fin D.length,
          if ∀ s : ℕ, (hs : s < t.val) → ρ (D[s]'(by omega)) = .zero then (1 : ℝ) else 0 := by
    intro ρ
    obtain ⟨idx, hpre0, hst, _, hq_eq⟩ := altLoopStep_char D p ρ hD_nd
      (fun j hj =>
        (Finset.mem_filter.mp (activeCoords_subset_unknown M a p ((hD_mem j).mp hj))).2)
    rw [hq_eq]
    have hterm : ∀ t : Fin D.length,
        (if ∀ s : ℕ, (hs : s < t.val) → ρ (D[s]'(by omega)) = .zero then (1 : ℝ) else 0) =
          if t.val ≤ idx.val then 1 else 0 := fun t => by
      by_cases hle : t.val ≤ idx.val
      · simp only [hle, ↓reduceIte]
        have hall : (∀ s : ℕ, (hs : s < t.val) → ρ (D[s]'(by omega)) = .zero) ↔ True :=
          iff_true_intro fun s hs => hpre0 s (lt_of_lt_of_le hs hle)
        simp only [hall, ↓reduceIte]
      · simp only [hle, ↓reduceIte]
        have hlt : idx.val < t.val := by omega
        have hnot : (∀ s : ℕ, (hs : s < t.val) → ρ (D[s]'(by omega)) = .zero) ↔ False :=
          iff_false_intro fun hall => by
            have h0 := hall idx.val hlt
            have hs := hst (lt_trans hlt t.isLt)
            rw [h0] at hs; exact FixingVal.noConfusion hs
        simp only [hnot, ↓reduceIte]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun t : Fin D.length => t.val ≤ idx.val).card =
        min (idx.val + 1) D.length := by
      have heq : (Finset.univ.filter fun t : Fin D.length => t.val ≤ idx.val).card =
          (Finset.range (min (idx.val + 1) D.length)).card := by
        refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
        · intro t ht
          have h1 := (Finset.mem_filter.mp ht).2
          have h2 := t.isLt
          simp only [Finset.mem_range, lt_min_iff]; omega
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm
          simp only [Finset.mem_range, lt_min_iff] at hm
          exact ⟨⟨m, hm.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hm.1⟩, rfl⟩
      rw [heq, Finset.card_range]
    exact_mod_cast hcard.symm
  have htot1 : (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
      explicitXWeight μ A p x * explicitRWeight μ p x ρ) = 1 := by
    simp_rw [← Finset.mul_sum, sum_explicitRWeight_eq_one, mul_one]
    exact sum_explicitXWeight_eq_one hinv hdir hne
  have hlhs_eq :
      (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
          explicitXWeight μ A p x * explicitRWeight μ p x ρ *
            (((altLoopStep ρ p D).2 + 1 : ℕ) : ℝ)) =
        1 + ∑ t : Fin D.length, ∏ j ∈ (D.take t.val).toFinset, (1 - coordDelta μ j) := by
    have h1 :
        (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
            explicitXWeight μ A p x * explicitRWeight μ p x ρ *
              (((altLoopStep ρ p D).2 + 1 : ℕ) : ℝ)) =
          1 + ∑ t : Fin D.length, ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
            if ∀ j ∈ (D.take t.val).toFinset, ρ j = .zero then
              explicitXWeight μ A p x * explicitRWeight μ p x ρ
            else 0 := by
      have hsplit :
          (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                (((altLoopStep ρ p D).2 + 1 : ℕ) : ℝ)) =
            (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ) +
            (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                ((altLoopStep ρ p D).2 : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ρ _ => by push_cast; ring
      rw [hsplit, htot1]
      congr 1
      simp_rw [hqLoop_eq, Finset.mul_sum]
      have hswap :
          (∑ x : ι → ZMod 2, ∑ t : Fin D.length, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                if ∀ s : ℕ, (hs : s < t.val) → ρ (D[s]'(by omega)) = .zero
                then (1 : ℝ) else 0) =
            ∑ t : Fin D.length, ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              if ∀ j ∈ (D.take t.val).toFinset, ρ j = .zero then
                explicitXWeight μ A p x * explicitRWeight μ p x ρ
              else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun ρ _ => ?_
        have hiff : (∀ s : ℕ, (hs : s < t.val) → ρ (D[s]'(by omega)) = .zero) ↔
            ∀ j ∈ (D.take t.val).toFinset, ρ j = .zero := by
          simp only [List.mem_toFinset, List.mem_iff_getElem]
          constructor
          · rintro h j ⟨s, hs, rfl⟩
            have hs_min : s < min t.val D.length := by simpa [List.length_take] using hs
            have hst : s < t.val := by omega
            rw [List.getElem_take]; exact h s hst
          · intro h s hs
            have hlt : s < (D.take t.val).length := by rw [List.length_take]; omega
            have hget : (D.take t.val)[s]'hlt = D[s]'(by omega) := List.getElem_take
            exact h _ ⟨s, hlt, hget⟩
        by_cases hc : ∀ j ∈ (D.take t.val).toFinset, ρ j = .zero
        · have ha : (∀ s : ℕ, (hs : s < t.val) → ρ (D[s]'(by omega)) = .zero) ↔ True :=
            iff_true_intro (hiff.mpr hc)
          have hb : (∀ j ∈ (D.take t.val).toFinset, ρ j = .zero) ↔ True := iff_true_intro hc
          simp only [ha, hb, ↓reduceIte, mul_one]
        · have ha : (∀ s : ℕ, (hs : s < t.val) → ρ (D[s]'(by omega)) = .zero) ↔ False :=
            iff_false_intro fun h => hc (hiff.mp h)
          have hb : (∀ j ∈ (D.take t.val).toFinset, ρ j = .zero) ↔ False := iff_false_intro hc
          simp only [ha, hb, ↓reduceIte, mul_zero]
      rw [← hswap]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [h1]; congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hsub : (D.take t.val).toFinset ⊆ viewUnknown p := fun j hj =>
      activeCoords_subset_unknown M a p ((hD_mem j).mp
        (List.mem_of_mem_take (List.mem_toFinset.mp hj)))
    have hm := explicit_joint_mass_event hzb M A p (D.take t.val).toFinset ∅ hinv hdir hne
      hsub (Finset.empty_subset _) (Finset.disjoint_empty_right _)
    simpa using hm
  have htele : lam * (∑ t : Fin D.length, ∏ j ∈ (D.take t.val).toFinset, (1 - coordDelta μ j)) ≤
      1 - ∏ j ∈ activeCoords M a p, (1 - coordDelta μ j) := by
    have hfin_eq : D.toFinset = activeCoords M a p := by ext j; simp [hD_mem]
    rw [← hfin_eq, Finset.mul_sum]
    have hstep : ∀ t : Fin D.length,
        lam * (∏ j ∈ (D.take t.val).toFinset, (1 - coordDelta μ j)) ≤
          (∏ j ∈ (D.take t.val).toFinset, (1 - coordDelta μ j)) -
            (∏ j ∈ (D.take (t.val + 1)).toFinset, (1 - coordDelta μ j)) := by
      intro t
      have htake1 : (D.take (t.val + 1)).toFinset =
          insert (D[t.val]'t.isLt) (D.take t.val).toFinset := by
        rw [List.take_succ_eq_append_getElem t.isLt]
        ext j
        simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert,
          or_comm]
      have hnotmem : D[t.val]'t.isLt ∉ (D.take t.val).toFinset := by
        rw [List.mem_toFinset, List.mem_iff_getElem]
        rintro ⟨s, hs, heq⟩
        have hs_min : s < min t.val D.length := by simpa [List.length_take] using hs
        have hst : s < t.val := by omega
        have hget : (D.take t.val)[s]'hs = D[s]'(lt_trans hst t.isLt) := List.getElem_take
        rw [hget] at heq
        have hfin : (⟨s, lt_trans hst t.isLt⟩ : Fin D.length) = ⟨t.val, t.isLt⟩ :=
          List.nodup_iff_injective_getElem.mp hD_nd heq
        exact (ne_of_lt hst) (congrArg Fin.val hfin)
      rw [htake1, Finset.prod_insert hnotmem]
      have hprod_nn : 0 ≤ ∏ j ∈ (D.take t.val).toFinset, (1 - coordDelta μ j) :=
        Finset.prod_nonneg fun j _ => by linarith [hδ_le j]
      have hδt := hδ_ge (D[t.val]'t.isLt)
      nlinarith
    calc
      ∑ t : Fin D.length, lam * (∏ j ∈ (D.take t.val).toFinset, (1 - coordDelta μ j))
        ≤ ∑ t : Fin D.length,
            ((∏ j ∈ (D.take t.val).toFinset, (1 - coordDelta μ j)) -
              (∏ j ∈ (D.take (t.val + 1)).toFinset, (1 - coordDelta μ j))) :=
          Finset.sum_le_sum fun t _ => hstep t
      _ = (∏ j ∈ (D.take 0).toFinset, (1 - coordDelta μ j)) -
            (∏ j ∈ (D.take D.length).toFinset, (1 - coordDelta μ j)) := by
          rw [Fin.sum_univ_eq_sum_range (fun t =>
            (∏ j ∈ (D.take t).toFinset, (1 - coordDelta μ j)) -
              (∏ j ∈ (D.take (t + 1)).toFinset, (1 - coordDelta μ j)))]
          exact Finset.sum_range_sub' (fun t => ∏ j ∈ (D.take t).toFinset, (1 -
            coordDelta μ j)) _
      _ = 1 - ∏ j ∈ D.toFinset, (1 - coordDelta μ j) := by simp
  have hlam_le_one_sub : lam ≤ 1 - ∏ j ∈ activeCoords M a p, (1 - coordDelta μ j) := by
    have hneD : (activeCoords M a p).Nonempty := by
      cases hDc : D with
      | nil => exact (hD hDc).elim
      | cons j _ => exact ⟨j, (hD_mem j).mp (by simp [hDc])⟩
    obtain ⟨j₀, hj₀⟩ := hneD
    have hprod_le : ∏ j ∈ activeCoords M a p, (1 - coordDelta μ j) ≤ 1 - coordDelta μ j₀ := by
      rw [← Finset.mul_prod_erase _ _ hj₀]
      have hrest_le : ∏ j ∈ (activeCoords M a p).erase j₀, (1 - coordDelta μ j) ≤ 1 := by
        have hle1 : ∀ s : Finset ι, ∏ j ∈ s, (1 - coordDelta μ j) ≤ 1 := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert x s hx ih =>
            rw [Finset.prod_insert hx]
            have h1 : 0 ≤ 1 - coordDelta μ x := by linarith [hδ_le x]
            have h2 : 1 - coordDelta μ x ≤ 1 := by linarith [coordDelta_nonneg μ x]
            have h3 : 0 ≤ ∏ j ∈ s, (1 - coordDelta μ j) :=
              Finset.prod_nonneg fun j _ => by linarith [hδ_le j]
            nlinarith
        exact hle1 _
      have hnn : 0 ≤ 1 - coordDelta μ j₀ := by linarith [hδ_le j₀]
      nlinarith
    linarith [hδ_ge j₀]
  rw [hlhs_eq]
  have hcomb : lam * (1 +
    ∑ t : Fin D.length, ∏ j ∈ (D.take t.val).toFinset, (1 - coordDelta μ j)) ≤
      2 * (1 - ∏ j ∈ activeCoords M a p, (1 - coordDelta μ j)) := by linarith
  have hdiv : 1 + ∑ t : Fin D.length, ∏ j ∈ (D.take t.val).toFinset, (1 - coordDelta μ j) ≤
      (2 / lam) * (1 - ∏ j ∈ activeCoords M a p, (1 - coordDelta μ j)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam0]; linarith
  exact hdiv.trans (mul_le_mul_of_nonneg_left hsq_lb (by positivity))

/-- **Core inductive efficiency bound** for `lemma:efficiency_bounded_distribution`:
for any `λ`-bounded `0`-biased `μ` and any reachable state `(M, A, p)`,
`E_{x ~ Xhat, ρ ~ Rhat}[B(T, x, ρ)] ≤ (2 / λ) * E_{x ~ Xhat, ρ ~ Rhat}[A(T, x, ρ)]`. -/
private theorem altAlgQueries_le_two_div_lam_sqAlgQueries [DecidableEq ι] {lam : ℝ}
    {μ : PMF (ι → ZMod 2)} (hlam : IsLambdaBounded lam μ) (hzb : IsZeroBiased μ)
    (T : ParityTree ι β) :
    ∀ (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
      (p : PartialView ι),
      RankInvariant M p → A.direction = orthSub M →
      (∃ x₀ ∈ A, ∀ j ∈ viewZero p, x₀ j = 0) →
      ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
          explicitXWeight μ A p x * explicitRWeight μ p x ρ *
            (altAlgQueriesAux T M p x ρ : ℝ) ≤
        (2 / lam) * ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
          explicitXWeight μ A p x * explicitRWeight μ p x ρ *
            (sqAlgQueriesAux T M x ρ : ℝ) := by
  classical
  have hprod := hlam.1
  have hlam0 := hlam.2.1
  have hδ_le : ∀ j : ι, coordDelta μ j ≤ 1 := fun j => coordDelta_le_one μ j
  induction T with
  | leaf _ =>
    intro M A p _ _ _
    simp [altAlgQueriesAux_leaf, sqAlgQueriesAux_leaf]
  | node a t₀ t₁ ih₀ ih₁ =>
    intro M A p hinv hdir hne
    set M' := M ⊔ Submodule.span (ZMod 2) {a}
    set D := (coordOrder ι).filter fun j => decide (j ∈ activeCoords M a p)
    have hD_nd : D.Nodup := nodup_coordOrder.filter _
    have hD_mem : ∀ j : ι, j ∈ D ↔ j ∈ activeCoords M a p := fun j => by
      simp [D, mem_coordOrder]
    -- Split `altAlgQueriesAux` and `sqAlgQueriesAux` into current-node cost + child cost!
    by_cases hD : D = []
    · -- No queries at this node (`D = ∅`): `p' = p`, only child cost remains!
      have hD_empty : activeCoords M a p = ∅ := by
        ext j; simp only [Finset.notMem_empty, iff_false]
        intro hj; have := (hD_mem j).mpr hj; rw [hD] at this; simp at this
      obtain ⟨hinv', _⟩ := (rank_invariant hinv).1 hD_empty
      have hstep_b : ∀ b : ZMod 2,
          (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              if dotProduct a x = b then
                explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                  (altAlgQueriesAux (if b = 0 then t₀ else t₁) M' p x ρ : ℝ)
              else 0) ≤
            (2 / lam) * ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              if dotProduct a x = b then
                explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                  (sqAlgQueriesAux (if b = 0 then t₀ else t₁) M' x ρ : ℝ)
              else 0 := by
        intro b
        by_cases hne_b : ∃ x₀ ∈ A ⊓ ParityTree.parityHyperplane a b, ∀ j ∈ viewZero p, x₀ j = 0
        · have ⟨x₀, hx₀, _⟩ := hne_b
          have hdir_b : (A ⊓ ParityTree.parityHyperplane a b).direction = orthSub M' := by
            rw [AffineSubspace.direction_inf_of_mem hx₀.1 hx₀.2, hdir,
              direction_parityHyperplane hx₀.2, ← orthSub_sup]
          have hfac : ∀ x ρ,
              (if dotProduct a x =
                b then explicitXWeight μ A p x * explicitRWeight μ p x ρ else 0) =
                explicitXWeight μ (A ⊓ ParityTree.parityHyperplane a b) p x *
                  explicitRWeight μ p x ρ := fun x ρ => by
            have h := one_step_joint_factorization hprod hzb (A := A) (a := a)
              (p := p) (p' := p) (Finset.Subset.refl _) (Finset.Subset.refl _)
              (Finset.Subset.refl _) b x ρ
            simp only [Finset.sdiff_self, Finset.prod_empty, one_mul] at h
            by_cases hc : FixingConsistent ρ p
            · simpa [hc] using h
            · simp [explicitRWeight_of_not_consistent hc]
          have hrew : ∀ (g : (ι → ZMod 2) → PartialFixing ι → ℝ),
              (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
                  if dotProduct a x = b then
                    explicitXWeight μ A p x * explicitRWeight μ p x ρ * g x ρ
                  else 0) =
                ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
                  explicitXWeight μ (A ⊓ ParityTree.parityHyperplane a b) p x *
                    explicitRWeight μ p x ρ * g x ρ := fun g => by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ρ _ => ?_
            rw [← hfac x ρ]; split_ifs <;> ring
          rw [hrew, hrew]
          by_cases hb0 : b = 0
          · simp only [hb0, ↓reduceIte]
            exact ih₀ M' (A ⊓ ParityTree.parityHyperplane a 0) p hinv' (hb0 ▸ hdir_b) (hb0 ▸ hne_b)
          · simp only [hb0, ↓reduceIte]
            exact ih₁ M' (A ⊓ ParityTree.parityHyperplane a b) p hinv' hdir_b hne_b
        · -- Empty branch: both sums are `0`!
          have h0 : ∀ (g : (ι → ZMod 2) → PartialFixing ι → ℝ),
              (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
                  if dotProduct a x = b then
                    explicitXWeight μ A p x * explicitRWeight μ p x ρ * g x ρ
                  else 0) = 0 := fun g => by
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun ρ _ => ?_
            by_cases hax : dotProduct a x = b
            · simp only [hax, ↓reduceIte, explicitXWeight_eq]
              split_ifs with hxA
              · exfalso; exact hne_b ⟨x, ⟨hxA.1, (ParityTree.mem_parityHyperplane a b x).mpr hax⟩,
                hxA.2⟩
              · ring
            · simp [hax]
          rw [h0, h0, mul_zero]
      have hsplit_sum : ∀ (g₀ g₁ : (ι → ZMod 2) → PartialFixing ι → ℝ),
          (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                if dotProduct a x = 0 then g₀ x ρ else g₁ x ρ) =
            (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              if dotProduct a x = 0 then
                explicitXWeight μ A p x * explicitRWeight μ p x ρ * g₀ x ρ else 0) +
            (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              if dotProduct a x = 1 then
                explicitXWeight μ A p x * explicitRWeight μ p x ρ * g₁ x ρ else 0) := by
        intro g₀ g₁
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rcases zmod2_eq_zero_or_one (dotProduct a x) with h0 | h1
        · simp [h0]
        · simp [h1]
      have hlhs :
          (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                (altAlgQueriesAux (ParityTree.node a t₀ t₁) M p x ρ : ℝ)) =
            (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              if dotProduct a x = 0 then
                explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                  (altAlgQueriesAux t₀ M' p x ρ : ℝ) else 0) +
            (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              if dotProduct a x = 1 then
                explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                  (altAlgQueriesAux t₁ M' p x ρ : ℝ) else 0) := by
        have h1 := hsplit_sum (fun x ρ => (altAlgQueriesAux t₀ M' p x ρ : ℝ))
          (fun x ρ => (altAlgQueriesAux t₁ M' p x ρ : ℝ))
        rw [← h1]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ρ _ => ?_
        congr 1
        simp only [altAlgQueriesAux_node]
        simp only [show (coordOrder ι).filter (fun j => decide (j ∈ activeCoords M a p)) = [] from
          hD, ↓reduceIte]
        split_ifs <;> rfl
      have hrhs_ge :
          (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              if dotProduct a x = 0 then
                explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                  (sqAlgQueriesAux t₀ M' x ρ : ℝ) else 0) +
            (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              if dotProduct a x = 1 then
                explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                  (sqAlgQueriesAux t₁ M' x ρ : ℝ) else 0) ≤
            ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                (sqAlgQueriesAux (ParityTree.node a t₀ t₁) M x ρ : ℝ) := by
        rw [← hsplit_sum]
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun ρ _ => ?_
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (explicitXWeight_nonneg _ _ _ _) (explicitRWeight_nonneg _ _ _ _))
        simp only [sqAlgQueriesAux_node]
        by_cases hax : dotProduct a x = 0 <;> simp only [hax, ↓reduceIte, Nat.cast_add]
        · linarith [Nat.cast_nonneg (α := ℝ)
            (if coordRank (fixingStarSet ρ) M' = coordRank (fixingStarSet ρ) M + 1 then 1 else 0)]
        · linarith [Nat.cast_nonneg (α := ℝ)
            (if coordRank (fixingStarSet ρ) M' = coordRank (fixingStarSet ρ) M + 1 then 1 else 0)]
      have hb0 := hstep_b 0
      have hb1 := hstep_b 1
      simp only [↓reduceIte, show (1 : ZMod 2) ≠ 0 by decide] at hb0 hb1
      have h2lam : 0 ≤ (2 / lam) := by positivity
      calc
        ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
            explicitXWeight μ A p x * explicitRWeight μ p x ρ *
              (altAlgQueriesAux (ParityTree.node a t₀ t₁) M p x ρ : ℝ)
          = _ := hlhs
        _ ≤ (2 / lam) * ((∑ x, ∑ ρ, if dotProduct a x = 0 then _ else 0) +
              (∑ x, ∑ ρ, if dotProduct a x = 1 then _ else 0)) := by linarith
        _ ≤ (2 / lam) * ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                (sqAlgQueriesAux (ParityTree.node a t₀ t₁) M x ρ : ℝ) :=
            mul_le_mul_of_nonneg_left hrhs_ge h2lam
    · -- Nonempty `D`: split BOTH sides into (current-node query cost) + (child query cost)!
      -- Enumerate the `D.length + 1` possible updated views `p_out k`:
      -- `k < D.length`: prefix `D.take k` set to `.zero`, `D[k]` set to `.star`;
      -- `k = D.length`: all of `D` set to `.zero`.
      let pOut : Fin (D.length + 1) → PartialView ι := fun idx j =>
        if D[idx.val]? = some j then TriState.star
        else if j ∈ D.take idx.val then TriState.zero
        else p j
      -- Helper: `pOut idx` satisfies `RankInvariant M'`, subset inclusions, and `FixingConsistent`!
      have hpOut_props : ∀ idx : Fin (D.length + 1),
          viewStar p ⊆ viewStar (pOut idx) ∧
          viewZero p ⊆ viewZero (pOut idx) ∧
          viewUnknown (pOut idx) ⊆ viewUnknown p ∧
          RankInvariant M' (pOut idx) := by
        intro idx
        have hD_unk : ∀ j ∈ D, p j = .unknown := fun j hj =>
          (Finset.mem_filter.mp (activeCoords_subset_unknown M a p ((hD_mem j).mp hj))).2
        have hsub_star : viewStar p ⊆ viewStar (pOut idx) := fun j hj => by
          have hpj := (Finset.mem_filter.mp hj).2
          have hjD : j ∉ D := fun h => by rw [hD_unk j h] at hpj; exact TriState.noConfusion hpj
          have hnt : j ∉ D.take idx.val := fun h => hjD (List.mem_of_mem_take h)
          have hnone : D[idx.val]? ≠ some j := fun h => hjD (List.mem_of_getElem? h)
          simp only [mem_viewStar, pOut, hnone, hnt, ↓reduceIte, hpj]
        have hsub_zero : viewZero p ⊆ viewZero (pOut idx) := fun j hj => by
          have hpj := (Finset.mem_filter.mp hj).2
          have hjD : j ∉ D := fun h => by rw [hD_unk j h] at hpj; exact TriState.noConfusion hpj
          have hnone : D[idx.val]? ≠ some j := fun h => hjD (List.mem_of_getElem? h)
          simp only [mem_viewZero, pOut, hnone, ↓reduceIte]
          split_ifs
          · rfl
          · exact hpj
        have hsub_unk : viewUnknown (pOut idx) ⊆ viewUnknown p := fun j hj => by
          simp only [mem_viewUnknown, pOut] at hj ⊢
          by_cases h1 : D[idx.val]? = some j
          · simp only [h1, ↓reduceIte] at hj; exact TriState.noConfusion hj
          · by_cases h2 : j ∈ D.take idx.val
            · simp only [h1, h2, ↓reduceIte] at hj; exact TriState.noConfusion hj
            · simp only [h1, h2, ↓reduceIte] at hj; exact hj
        refine ⟨hsub_star, hsub_zero, hsub_unk, ?_⟩
        by_cases hlt : idx.val < D.length
        · set j_star := D[idx.val]'hlt
          have hget? : D[idx.val]? = some j_star := List.getElem?_eq_getElem hlt
          refine (rank_invariant hinv).2.2 j_star (pOut idx)
            ((hD_mem j_star).mp (List.getElem_mem hlt)) ?_ ?_
          · ext j
            simp only [mem_viewStar, Finset.mem_insert, pOut, hget?, Option.some.injEq]
            by_cases hjj : j = j_star
            · subst hjj; simp
            · have hjj' : j_star ≠ j := Ne.symm hjj
              by_cases hjt : j ∈ D.take idx.val
              · have hpj := hD_unk j (List.mem_of_mem_take hjt)
                simp [hjj, hjj', hjt, hpj]
              · simp [hjj, hjj', hjt]
          · intro j hj
            simp only [mem_viewNeZero, pOut] at hj ⊢
            by_cases h1 : D[idx.val]? = some j
            · rw [hD_unk j (List.mem_of_getElem? h1)]; decide
            · by_cases h2 : j ∈ D.take idx.val
              · simp only [h1, h2, ↓reduceIte] at hj; exact (hj rfl).elim
              · simp only [h1, h2, ↓reduceIte] at hj; exact hj
        · have heq : idx.val = D.length := by omega
          refine (rank_invariant hinv).2.1 (pOut idx) ?_ ?_
          · ext j
            simp only [mem_viewStar, pOut, heq, List.take_length]
            by_cases hjD : j ∈ D
            · simp [hjD, hD_unk j hjD]
            · simp [hjD]
          · ext j
            simp only [mem_viewNeZero, Finset.mem_sdiff, pOut, heq, List.take_length, ← hD_mem]
            by_cases hjD : j ∈ D <;> simp [hjD]
      have hnode_bound := altAlgQueries_node_bound hlam hzb M A p a hinv hdir hne hD
      -- Step B: Bound the child queries by partitioning over `(idx, b)` and applying
      -- `one_step_joint_factorization`!
      have hchild_bound :
          (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                ((if dotProduct a x = 0 then altAlgQueriesAux t₀ M' (altLoopStep ρ p D).1 x ρ
                  else altAlgQueriesAux t₁ M' (altLoopStep ρ p D).1 x ρ : ℕ) : ℝ)) ≤
            (2 / lam) * ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                ((if dotProduct a x = 0 then sqAlgQueriesAux t₀ M' x ρ
                  else sqAlgQueriesAux t₁ M' x ρ : ℕ) : ℝ) := by
        -- Partition by `idx : Fin (D.length + 1)` and `b : ZMod 2` using `FixingConsistent ρ (pOut
        -- idx)`!
        have hpart_ρ : ∀ (ρ : PartialFixing ι), FixingConsistent ρ p →
            ∃! idx : Fin (D.length + 1), FixingConsistent ρ (pOut idx) := by
          intro ρ hcp
          obtain ⟨idx, hpre0, hst, hp_eq, _⟩ := altLoopStep_char D p ρ hD_nd
            (fun j hj =>
              (Finset.mem_filter.mp (activeCoords_subset_unknown M a p ((hD_mem j).mp hj))).2)
          refine ⟨idx, ?_, ?_⟩
          · intro j
            simp only [pOut]
            by_cases h1 : D[idx.val]? = some j
            · simp only [h1, ↓reduceIte]
              have hlt : idx.val < D.length := by
                by_contra h
                rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at h1
                cases h1
              rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at h1
              exact ⟨fun h => TriState.noConfusion h, fun _ => h1 ▸ hst hlt⟩
            · simp only [h1, ↓reduceIte]
              by_cases h2 : j ∈ D.take idx.val
              · simp only [h2, ↓reduceIte]
                obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp h2
                have hs_min : s < min idx.val D.length := by simpa [List.length_take] using hs
                have hget : (D.take idx.val)[s]'hs = D[s]'(by omega) := List.getElem_take
                rw [hget]
                exact ⟨fun _ => hpre0 s (by omega), fun h => TriState.noConfusion h⟩
              · simp only [h2, ↓reduceIte]; exact hcp j
          · intro idx' hc'
            apply Fin.ext
            by_contra hne_idx
            rcases lt_or_gt_of_ne hne_idx with hlt | hgt
            · have hltD : idx'.val < D.length := by omega
              have hget? : D[idx'.val]? = some (D[idx'.val]'hltD) := List.getElem?_eq_getElem hltD
              have hρs : ρ (D[idx'.val]'hltD) = .star := (hc' (D[idx'.val]'hltD)).2 (by
                simp [pOut, hget?])
              have hρ0 : ρ (D[idx'.val]'hltD) = .zero := hpre0 idx'.val hlt
              rw [hρs] at hρ0; exact FixingVal.noConfusion hρ0
            · have hltD : idx.val < D.length := by omega
              have hρs : ρ (D[idx.val]'hltD) = .star := hst hltD
              have hmem_t : D[idx.val]'hltD ∈ D.take idx'.val := by
                rw [List.mem_iff_getElem]
                refine ⟨idx.val, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
              have hne? : D[idx'.val]? ≠ some (D[idx.val]'hltD) := fun h => by
                by_cases hlt' : idx'.val < D.length
                · rw [List.getElem?_eq_getElem hlt', Option.some.injEq] at h
                  have hfin : (⟨idx'.val, hlt'⟩ : Fin D.length) = ⟨idx.val, hltD⟩ :=
                    List.nodup_iff_injective_getElem.mp hD_nd h
                  exact hne_idx (congrArg (Fin.val : Fin D.length → ℕ) hfin)
                · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt')] at h
                  cases h
              have hρ0 : ρ (D[idx.val]'hltD) = .zero := (hc' (D[idx.val]'hltD)).1 (by
                simp [pOut, hne?, hmem_t])
              rw [hρs] at hρ0; exact FixingVal.noConfusion hρ0
        have hview_eq : ∀ (ρ : PartialFixing ι) (idx : Fin (D.length + 1)),
            FixingConsistent ρ (pOut idx) → (altLoopStep ρ p D).1 = pOut idx := by
          intro ρ idx hc'
          have hcp : FixingConsistent ρ p := fun j =>
            ⟨fun h0 => (hc' j).1 (Finset.mem_filter.mp ((hpOut_props idx).2.1
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))).2,
             fun hs => (hc' j).2 (Finset.mem_filter.mp ((hpOut_props idx).1
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))).2⟩
          obtain ⟨idx₀, hpre0, hst, hp_eq, _⟩ := altLoopStep_char D p ρ hD_nd
            (fun j hj =>
              (Finset.mem_filter.mp (activeCoords_subset_unknown M a p ((hD_mem j).mp hj))).2)
          obtain ⟨_, _, huniq⟩ := hpart_ρ ρ hcp
          have hidx₀_c : FixingConsistent ρ (pOut idx₀) := by
            intro j; simp only [pOut]
            by_cases h1 : D[idx₀.val]? = some j
            · simp only [h1, ↓reduceIte]
              have hlt : idx₀.val < D.length := by
                by_contra h
                rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at h1
                cases h1
              rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at h1
              exact ⟨fun h => TriState.noConfusion h, fun _ => h1 ▸ hst hlt⟩
            · simp only [h1, ↓reduceIte]
              by_cases h2 : j ∈ D.take idx₀.val
              · simp only [h2, ↓reduceIte]
                obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp h2
                have hs_min : s < min idx₀.val D.length := by simpa [List.length_take] using hs
                have hget : (D.take idx₀.val)[s]'hs = D[s]'(by omega) := List.getElem_take
                rw [hget]
                exact ⟨fun _ => hpre0 s (by omega), fun h => TriState.noConfusion h⟩
              · simp only [h2, ↓reduceIte]; exact hcp j
          have heq_idx : idx = idx₀ := (huniq idx hc').trans (huniq idx₀ hidx₀_c).symm
          rw [heq_idx, hp_eq]
        -- Split both sums over `(idx, b)`!
        have hpart_sum : ∀ (F : PartialView ι → ZMod 2 → (ι → ZMod 2) → PartialFixing ι → ℝ),
            (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
                explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                  F (altLoopStep ρ p D).1 (dotProduct a x) x ρ) =
              ∑ idx : Fin (D.length + 1), ∑ b : ZMod 2, ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
                if FixingConsistent ρ (pOut idx) ∧ dotProduct a x = b then
                  explicitXWeight μ A p x * explicitRWeight μ p x ρ * F (pOut idx) b x ρ
                else 0 := by
          intro F
          rw [Finset.sum_comm]
          have hswap1 :
              (∑ idx : Fin (D.length + 1), ∑ b : ZMod 2, ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
                  if FixingConsistent ρ (pOut idx) ∧ dotProduct a x = b then
                    explicitXWeight μ A p x * explicitRWeight μ p x ρ * F (pOut idx) b x ρ
                  else 0) =
                ∑ ρ : PartialFixing ι, ∑ x : ι → ZMod 2, ∑ idx : Fin (D.length + 1), ∑ b : ZMod 2,
                  if FixingConsistent ρ (pOut idx) ∧ dotProduct a x = b then
                    explicitXWeight μ A p x * explicitRWeight μ p x ρ * F (pOut idx) b x ρ
                  else 0 := by
            calc
              _ = ∑ idx, ∑ x, ∑ b, ∑ ρ, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ idx, ∑ x, ∑ ρ, ∑ b, _ := Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ x, ∑ idx, ∑ ρ, ∑ b, _ := Finset.sum_comm
              _ = ∑ x, ∑ ρ, ∑ idx, ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ ρ, ∑ x, ∑ idx, ∑ b, _ := Finset.sum_comm
          rw [hswap1]
          refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun x _ => ?_
          by_cases hcp : FixingConsistent ρ p
          · obtain ⟨idx₀, hidx₀, huniq⟩ := hpart_ρ ρ hcp
            rw [Finset.sum_eq_single idx₀]
            · rw [Finset.sum_eq_single (dotProduct a x)]
              · simp [hidx₀, hview_eq ρ idx₀ hidx₀]
              · intro b _ hb; simp [Ne.symm hb]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro idx _ hne_i
              refine Finset.sum_eq_zero fun b _ => ?_
              have hnc : ¬FixingConsistent ρ (pOut idx) := fun h => hne_i (huniq idx h)
              simp [hnc]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · simp only [explicitRWeight_of_not_consistent hcp, mul_zero, zero_mul]
            symm
            refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by split_ifs <;> rfl
        rw [hpart_sum (fun q b x ρ =>
              ((if b = 0 then altAlgQueriesAux t₀ M' q x ρ else altAlgQueriesAux t₁ M' q x ρ : ℕ)
                : ℝ)),
            hpart_sum (fun _ b x ρ =>
              ((if b = 0 then sqAlgQueriesAux t₀ M' x ρ else sqAlgQueriesAux t₁ M' x ρ : ℕ) : ℝ)),
            Finset.mul_sum]
        refine Finset.sum_le_sum fun idx _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        obtain ⟨hstar_s, hzero_s, hunk_s, hinv'⟩ := hpOut_props idx
        set c := (∏ j ∈ viewZero (pOut idx) \ viewZero p, (1 - coordDelta μ j)) *
          (∏ j ∈ viewStar (pOut idx) \ viewStar p, (coordDelta μ j / 2))
        have hc_nn : 0 ≤ c := mul_nonneg
          (Finset.prod_nonneg fun j _ => by linarith [hδ_le j])
          (Finset.prod_nonneg fun j _ => by linarith [coordDelta_nonneg μ j])
        have hfac := fun x ρ =>
          one_step_joint_factorization hprod hzb (A := A) (a := a)
            hstar_s hzero_s hunk_s b x ρ
        have hrew : ∀ (g : (ι → ZMod 2) → PartialFixing ι → ℝ),
            (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
                if FixingConsistent ρ (pOut idx) ∧ dotProduct a x = b then
                  explicitXWeight μ A p x * explicitRWeight μ p x ρ * g x ρ
                else 0) =
              c * ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
                explicitXWeight μ (A ⊓ ParityTree.parityHyperplane a b) (pOut idx) x *
                  explicitRWeight μ (pOut idx) x ρ * g x ρ := fun g => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          have hf := hfac x ρ
          by_cases h : FixingConsistent ρ (pOut idx) ∧ dotProduct a x = b
          · simp only [h, and_self, ↓reduceIte] at hf ⊢
            rw [hf]; ring
          · simp only [h, ↓reduceIte] at hf ⊢
            have h0 : c * (explicitXWeight μ (A ⊓ ParityTree.parityHyperplane a b) (pOut idx) x *
                explicitRWeight μ (pOut idx) x ρ) = 0 := hf.symm
            calc
              (0 : ℝ) = 0 * g x ρ := by ring
              _ = c * (explicitXWeight μ (A ⊓ ParityTree.parityHyperplane a b) (pOut idx) x *
                    explicitRWeight μ (pOut idx) x ρ) * g x ρ := by rw [h0]
              _ = c * (explicitXWeight μ (A ⊓ ParityTree.parityHyperplane a b) (pOut idx) x *
                    explicitRWeight μ (pOut idx) x ρ * g x ρ) := by ring
        rw [hrew, hrew]
        by_cases hne' : ∃ x₀ ∈ A ⊓ ParityTree.parityHyperplane a b, ∀ j ∈ viewZero (pOut idx),
          x₀ j = 0
        · have ⟨x₀, hx₀, _⟩ := hne'
          have hdir' : (A ⊓ ParityTree.parityHyperplane a b).direction = orthSub M' := by
            rw [AffineSubspace.direction_inf_of_mem hx₀.1 hx₀.2, hdir,
              direction_parityHyperplane hx₀.2, ← orthSub_sup]
          have hrec :
              (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
                  explicitXWeight μ (A ⊓ ParityTree.parityHyperplane a b) (pOut idx) x *
                    explicitRWeight μ (pOut idx) x ρ *
                    ((if b = 0 then altAlgQueriesAux t₀ M' (pOut idx) x ρ
                      else altAlgQueriesAux t₁ M' (pOut idx) x ρ : ℕ) : ℝ)) ≤
                (2 / lam) * ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
                  explicitXWeight μ (A ⊓ ParityTree.parityHyperplane a b) (pOut idx) x *
                    explicitRWeight μ (pOut idx) x ρ *
                    ((if b = 0 then sqAlgQueriesAux t₀ M' x ρ
                      else sqAlgQueriesAux t₁ M' x ρ : ℕ) : ℝ) := by
            by_cases hb0 : b = 0
            · simp only [hb0, ↓reduceIte]
              exact ih₀ M' (A ⊓ ParityTree.parityHyperplane a 0) (pOut idx) hinv'
                (hb0 ▸ hdir') (hb0 ▸ hne')
            · simp only [hb0, ↓reduceIte]
              exact ih₁ M' (A ⊓ ParityTree.parityHyperplane a b) (pOut idx) hinv' hdir' hne'
          have hmul := mul_le_mul_of_nonneg_left hrec hc_nn
          linarith
        · have h0 : ∀ (g : (ι → ZMod 2) → PartialFixing ι → ℝ),
              (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
                  explicitXWeight μ (A ⊓ ParityTree.parityHyperplane a b) (pOut idx) x *
                    explicitRWeight μ (pOut idx) x ρ * g x ρ) = 0 := fun g => by
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun ρ _ => ?_
            have hnot : ¬(x ∈ A ⊓ ParityTree.parityHyperplane a b ∧
                ∀ j ∈ viewZero (pOut idx), x j = 0) := fun h => hne' ⟨x, h.1, h.2⟩
            simp [explicitXWeight_eq, hnot]
          rw [h0, h0, mul_zero, mul_zero]
      -- Combine Step A and Step B!
      have hlhs_add :
          (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                (altAlgQueriesAux (ParityTree.node a t₀ t₁) M p x ρ : ℝ)) =
            (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                (((altLoopStep ρ p D).2 + 1 : ℕ) : ℝ)) +
            (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                ((if dotProduct a x = 0 then altAlgQueriesAux t₀ M' (altLoopStep ρ p D).1 x ρ
                  else altAlgQueriesAux t₁ M' (altLoopStep ρ p D).1 x ρ : ℕ) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        have hval : altAlgQueriesAux (ParityTree.node a t₀ t₁) M p x ρ =
            (altLoopStep ρ p D).2 + 1 +
              (if dotProduct a x = 0 then altAlgQueriesAux t₀ M' (altLoopStep ρ p D).1 x ρ
                else altAlgQueriesAux t₁ M' (altLoopStep ρ p D).1 x ρ) := by
          simp only [altAlgQueriesAux_node]
          simp only [show (coordOrder ι).filter (fun j => decide (j ∈ activeCoords M a p)) ≠ []
            from hD, ↓reduceIte]
          rfl
        rw [hval]; push_cast; ring
      have hrhs_add :
          (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                (sqAlgQueriesAux (ParityTree.node a t₀ t₁) M x ρ : ℝ)) =
            (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                ((if coordRank (fixingStarSet ρ) M' = coordRank (fixingStarSet ρ) M + 1
                  then 1 else 0 : ℕ) : ℝ)) +
            (∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
              explicitXWeight μ A p x * explicitRWeight μ p x ρ *
                ((if dotProduct a x = 0 then sqAlgQueriesAux t₀ M' x ρ
                  else sqAlgQueriesAux t₁ M' x ρ : ℕ) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        simp only [sqAlgQueriesAux_node, Nat.cast_add]; ring
      rw [hlhs_add, hrhs_add]
      linarith

/-- **Lemma (`lemma:efficiency_bounded_distribution`)**: For any `0`-biased `λ`-bounded product
distribution `μ` and any deterministic parity tree `T`,
`q̄(Alg3(T), μ) ≤ (2 / λ) · sq(T, μ)`. -/
theorem efficiency_bounded_distribution {lam : ℝ} {μ : PMF (ι → ZMod 2)}
    (hlam : IsLambdaBounded lam μ) (hzb : IsZeroBiased μ) (T : ParityTree ι β) :
    (compressedBoundedTree μ T).avgQueries μ ≤ (2 / lam) * skewAvgCostZB T μ := by
  classical
  have hprod := hlam.1
  have hX_root : ∀ x : ι → ZMod 2,
      explicitXWeight μ ⊤ (fun _ : ι => TriState.unknown) x = (μ x).toReal := by
    intro x
    obtain ⟨q, rfl⟩ := hprod
    have hvu : viewUnknown (fun _ : ι => TriState.unknown) = Finset.univ := by
      ext j; simp [mem_viewUnknown]
    have hvz : viewZero (fun _ : ι => TriState.unknown) = ∅ := by ext j; simp [mem_viewZero]
    simp only [explicitXWeight_eq, AffineSubspace.mem_top, hvz, Finset.notMem_empty, false_implies,
      implies_true, and_self, ↓reduceIte, hvu, PMF.pi_apply, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun j _ => by rw [map_eval_pi]
  have hR_root : ∀ x ρ,
      explicitRWeight μ (fun _ : ι => TriState.unknown) x ρ = (condPartialFixing μ x ρ).toReal := by
    intro x ρ
    have hvu : viewUnknown (fun _ : ι => TriState.unknown) = Finset.univ := by
      ext j; simp [mem_viewUnknown]
    have hc : FixingConsistent ρ (fun _ : ι => TriState.unknown) := fun _ => ⟨by simp, by simp⟩
    simp only [explicitRWeight_of_consistent hc, hvu, condPartialFixing_apply_toReal]
  have hlhs :
      (compressedBoundedTree μ T).avgQueries μ =
        ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
          explicitXWeight μ ⊤ (fun _ => TriState.unknown) x *
            explicitRWeight μ (fun _ => TriState.unknown) x ρ *
            (altAlgQueriesAux T ⊥ (fun _ => TriState.unknown) x ρ : ℝ) := by
    rw [RandParityTree.avgQueries_eq]
    simp_rw [ParityTree.avgQueries_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hpull :
        (∑ T' ∈ (compressedBoundedTree μ T).supportFinset,
            ((compressedBoundedTree μ T).toPMF T').toReal *
              ((μ x).toReal * (T'.queriesMade x : ℝ))) =
          (μ x).toReal * ∑ T' ∈ (compressedBoundedTree μ T).supportFinset,
            ((compressedBoundedTree μ T).toPMF T').toReal * (T'.queriesMade x : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull, compressedBoundedTree_eq,
      compressedBoundedAux_queries_eq_alt μ T ⊥ ⊤ (fun _ => TriState.unknown) x
        rankInvariant_root (by simp) trivial (fun j hj => by simp [mem_viewZero] at hj),
      ← hX_root x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => by ring
  have hrhs :
      skewAvgCostZB T μ =
        ∑ x : ι → ZMod 2, ∑ ρ : PartialFixing ι,
          explicitXWeight μ ⊤ (fun _ => TriState.unknown) x *
            explicitRWeight μ (fun _ => TriState.unknown) x ρ *
            (sqAlgQueriesAux T ⊥ x ρ : ℝ) := by
    rw [skewAvgCostZB_eq_expect_condPartialFixing T hprod hzb]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hX_root x, hR_root x ρ, mul_assoc]
    by_cases hxC : x ∈ fixSubcube ρ
    · rw [sqAlgQueriesAux_root_eq T hxC]
    · have h0 : (condPartialFixing μ x ρ).toReal = 0 := by
        rw [mem_fixSubcube] at hxC; push Not at hxC
        obtain ⟨j₀, hρ0, hxj0⟩ := hxC
        have hxj1 : x j₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hxj0
        rw [condPartialFixing_apply_toReal]
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        simp [hxj1, hρ0]
      simp [h0]
  rw [hlhs, hrhs]
  exact altAlgQueries_le_two_div_lam_sqAlgQueries hlam hzb T ⊥ ⊤ (fun _ => TriState.unknown)
    rankInvariant_root (by simp) ⟨0, trivial, fun j hj => by simp [mem_viewZero] at hj⟩

/-- **Theorem (`theorem:bound_avgD_bounded_mu`)**: For every function `f`, every `λ`-bounded
product distribution `μ` (not necessarily `0`-biased), and every `ε ≥ 0`,
`D̄_ε(f, μ) ≤ (2 / λ) · S_ε(f, μ)`. -/
theorem bound_avgD_bounded_mu {ε lam : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β)
    {μ : PMF (ι → ZMod 2)} (hlam : IsLambdaBounded lam μ) :
    avgDistComplexity ε f μ ≤ (2 / lam) * skewComplexity ε f μ := by
  -- Reduce WLOG to the `0`-biased shifted pair `(f', μ')`!
  set s := flipVec μ
  rw [← avgDistComplexity_shift s, ← skewComplexity_shift_flipVec]
  set f' := shiftFunc s f
  set μ' := shiftDist s μ
  have hlam' : IsLambdaBounded lam μ' := (isLambdaBounded_shiftDist_iff s lam μ).mpr hlam
  have hzb' : IsZeroBiased μ' := isZeroBiased_shiftDist_flipVec μ
  have hlam0 : 0 < lam := hlam.2.1
  have hdiv : avgDistComplexity ε f' μ' / (2 / lam) ≤ skewComplexity ε f' μ' := by
    rw [le_skewComplexity_iff hε]
    intro cT hcT
    rw [skewAvgCost_eq_of_isZeroBiased cT hzb', div_le_iff₀ (by positivity)]
    let cT' : RandParityTree ι β := cT.bind (compressedBoundedTree μ')
    have herr' : cT'.errProb μ' f' ≤ ε := by
      rw [RandParityTree.errProb_bind]
      have heq :
          (∑ T ∈ cT.supportFinset, (cT.toPMF T).toReal *
              (compressedBoundedTree μ' T).errProb μ' f') = cT.errProb μ' f' := by
        rw [RandParityTree.errProb_eq]
        refine Finset.sum_congr rfl fun T _ => by rw [errProb_compressedBoundedTree]
      rw [heq]; exact hcT
    have hq' : cT'.avgQueries μ' ≤ (2 / lam) * skewAvgCostZBRand cT μ' := by
      rw [RandParityTree.avgQueries_bind, skewAvgCostZBRand_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun T _ => ?_
      have hT := efficiency_bounded_distribution hlam' hzb' T
      have hp : 0 ≤ (cT.toPMF T).toReal := ENNReal.toReal_nonneg
      calc
        (cT.toPMF T).toReal * (compressedBoundedTree μ' T).avgQueries μ'
          ≤ (cT.toPMF T).toReal * ((2 / lam) * skewAvgCostZB T μ') :=
            mul_le_mul_of_nonneg_left hT hp
        _ = (2 / lam) * ((cT.toPMF T).toReal * skewAvgCostZB T μ') := by ring
    rw [mul_comm]
    exact (avgDistComplexity_le_avgQueries herr').trans hq'
  have hpos : (0 : ℝ) < 2 / lam := by positivity
  exact (div_le_iff₀ hpos).mp hdiv |> fun h => by linarith

/-- **Theorem (`theorem:direct_sum_for_constant_bounded_avgD`)**: For every function `f`,
`λ`-bounded product distribution `μ`, `ε ≥ 0`, and `k : ℕ`,
`D̄_ε(f^k, μ^k) ≥ (λ / 2) · k · D̄_ε(f, μ)`. -/
theorem direct_sum_for_constant_bounded_avgD {ε lam : ℝ} (hε : 0 ≤ ε) (f : (ι → ZMod 2) → β)
    {μ : PMF (ι → ZMod 2)} (hlam : IsLambdaBounded lam μ) (k : ℕ) :
    (lam / 2) * (k : ℝ) * avgDistComplexity ε f μ ≤
      avgDistComplexity ε (directSumFun k f) (prodPowDist k μ) := by
  have hlam0 : 0 < lam := hlam.2.1
  have h1 : avgDistComplexity ε f μ ≤ (2 / lam) * skewComplexity ε f μ :=
    bound_avgD_bounded_mu hε f hlam
  have h2 : (k : ℝ) * skewComplexity ε f μ ≤
      skewComplexity ε (directSumFun k f) (prodPowDist k μ) :=
    direct_sum_skew hε f hlam.1 k
  have h3 : skewComplexity ε (directSumFun k f) (prodPowDist k μ) ≤
      avgDistComplexity ε (directSumFun k f) (prodPowDist k μ) :=
    skewComplexity_le_avgDistComplexity hε (directSumFun k f) (isProductDist_prodPowDist hlam.1)
  have hlam_avg : (lam / 2) * avgDistComplexity ε f μ ≤ skewComplexity ε f μ := by
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ lam / 2)
    have hcancel : (lam / 2) * ((2 / lam) * skewComplexity ε f μ) = skewComplexity ε f μ := by
      field_simp [hlam0.ne']
    linarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  calc
    (lam / 2) * (k : ℝ) * avgDistComplexity ε f μ
      = (k : ℝ) * ((lam / 2) * avgDistComplexity ε f μ) := by ring
    _ ≤ (k : ℝ) * skewComplexity ε f μ := mul_le_mul_of_nonneg_left hlam_avg hk0
    _ ≤ skewComplexity ε (directSumFun k f) (prodPowDist k μ) := h2
    _ ≤ avgDistComplexity ε (directSumFun k f) (prodPowDist k μ) := h3


end CompressionBounded

end Papers.arxiv_2412_06552
