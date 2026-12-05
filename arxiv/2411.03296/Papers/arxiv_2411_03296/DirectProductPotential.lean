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

public import Papers.arxiv_2411_03296.DirectProductSim

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BRWY13 Telescoping Potential and Product-Distribution KL Chain Rules

This module formalizes the BRWY13 telescoping potential `Ψ` (in both left and right forms), its
single-bit step identities, the total simulation KL bound `sum_simKL_le_brwyPotential`, and the
prefix/suffix product-distribution KL chain rules for the direct product theorem
(`thm: direct product`, [BRWY13], `main.tex:1011-1016`) in
*Quantum Communication Advantage in TFNP* (`arXiv:2411.03296`).

## Main definitions

* `Papers.arxiv_2411_03296.brwyPotential`, `Papers.arxiv_2411_03296.brwyPotentialB`: dual
  forms of the BRWY13 telescoping potential `Ψ`.

## Main results

* `Papers.arxiv_2411_03296.brwyPotential_eq_B`: exact duality `A(D) = B(D)`.
* `Papers.arxiv_2411_03296.sum_simKL_le_brwyPotential`: total expected transcript simulation KL
  is bounded by `brwyPotential D`.
* `Papers.arxiv_2411_03296.klBits_pi_eq_sum_prefix`,
  `Papers.arxiv_2411_03296.klBits_pi_eq_sum_suffix`: coordinatewise KL chain rules against
  product distributions.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section BRWYTelescoping

variable {X Y Z : Type*} [Fintype X] [Fintype Y]

/-! ### 1. The BRWY13 telescoping potential `Ψ` -/

/-- Left form `A(D) = ∑ j, I_D(X_{>j}; Y_j | X_{≤j}, Y_{>j})` of the BRWY13 potential. -/
def brwyPotential {n : ℕ} (D : PMF ((Fin n → X) × (Fin n → Y))) : ℝ :=
  ∑ j : Fin n, condMutualInfo
    (D.map fun ω => ((prefixEqX j ω.1, suffixY j ω.2), suffixX j ω.1, ω.2 j))

/-- Right form `B(D) = ∑ i, I_D(X_i; Y_{<i} | X_{<i}, Y_{≥i})` of the BRWY13 potential. -/
def brwyPotentialB {n : ℕ} (D : PMF ((Fin n → X) × (Fin n → Y))) : ℝ :=
  ∑ i : Fin n, condMutualInfo
    (D.map fun ω => ((prefixX i ω.1, suffixEqY i ω.2), ω.1 i, prefixY i ω.2))

theorem brwyPotential_eq_sum {n : ℕ} (D : PMF ((Fin n → X) × (Fin n → Y))) :
    brwyPotential D = ∑ j : Fin n, condMutualInfo
      (D.map fun ω => ((prefixEqX j ω.1, suffixY j ω.2), suffixX j ω.1, ω.2 j)) := by rfl

theorem brwyPotentialB_eq_sum {n : ℕ} (D : PMF ((Fin n → X) × (Fin n → Y))) :
    brwyPotentialB D = ∑ i : Fin n, condMutualInfo
      (D.map fun ω => ((prefixX i ω.1, suffixEqY i ω.2), ω.1 i, prefixY i ω.2)) := by rfl

theorem brwyPotential_nonneg {n : ℕ} (D : PMF ((Fin n → X) × (Fin n → Y))) :
    0 ≤ brwyPotential D :=
  Finset.sum_nonneg fun _ _ => PMF.condMutualInfo_nonneg _

/-- Exact duality of the BRWY13 telescoping potential: `A(D) = B(D)`. -/
theorem brwyPotential_eq_B {n : ℕ} (D : PMF ((Fin n → X) × (Fin n → Y))) :
    brwyPotential D = brwyPotentialB D := by
  classical
  let prefX : (k : ℕ) → (Fin n → X) → {r : Fin n // r.1 < k} → X := fun _ xs r => xs r.1
  let suffY : (k : ℕ) → (Fin n → Y) → {r : Fin n // k ≤ r.1} → Y := fun _ ys r => ys r.1
  have hA_term : ∀ j : Fin n,
      condMutualInfo (D.map fun ω => ((prefixEqX j ω.1, suffixY j ω.2), suffixX j ω.1, ω.2 j)) =
      ∑ i : Fin n, if j < i then
        condMutualInfo (D.map fun ω => ((prefixX i ω.1, suffixY j ω.2), ω.1 i, ω.2 j)) else 0 := by
    intro j
    let f : ℕ → ℝ := fun k =>
      entropy (D.map fun ω => ((prefX k ω.1, suffixY j ω.2), ω.2 j)) -
      entropy (D.map fun ω => (prefX k ω.1, suffixY j ω.2))
    have hstep : ∀ k (hk : k < n),
        f k - f (k + 1) = condMutualInfo
          (D.map fun ω => ((prefixX ⟨k, hk⟩ ω.1, suffixY j ω.2), ω.1 ⟨k, hk⟩, ω.2 j)) := by
      intro k hk
      let i : Fin n := ⟨k, hk⟩
      have h0 : entropy (D.map fun ω => (prefX k ω.1, suffixY j ω.2)) =
          entropy (D.map fun ω => (prefixX i ω.1, suffixY j ω.2)) :=
        PMF.entropy_map_eq_of_comp D
          (e := fun t : ({r : Fin n // r.1 < k} → X) × _ =>
            (fun r : {r : Fin n // r < i} => t.1 ⟨r.1, r.2⟩, t.2))
          (fun t₁ t₂ h => Prod.ext (funext fun r => congrFun (Prod.mk.inj h).1 ⟨r.1, r.2⟩)
            (Prod.mk.inj h).2)
          (fun _ _ => rfl)
      have h1 : entropy (D.map fun ω => ((prefX k ω.1, suffixY j ω.2), ω.2 j)) =
          entropy (D.map fun ω => ((prefixX i ω.1, suffixY j ω.2), ω.2 j)) :=
        PMF.entropy_map_eq_of_comp D
          (e := fun t : (({r : Fin n // r.1 < k} → X) × _) × Y =>
            ((fun r : {r : Fin n // r < i} => t.1.1 ⟨r.1, r.2⟩, t.1.2), t.2))
          (fun t₁ t₂ h => Prod.ext
            (Prod.ext (funext fun r => congrFun (Prod.mk.inj (Prod.mk.inj h).1).1 ⟨r.1, r.2⟩)
              (Prod.mk.inj (Prod.mk.inj h).1).2) (Prod.mk.inj h).2)
          (fun _ _ => rfl)
      let eNext : (({r : Fin n // r < i} → X) × ({r : Fin n // j < r} → Y)) × X →
          ({r : Fin n // r.1 < k + 1} → X) × ({r : Fin n // j < r} → Y) :=
        fun t => (fun r => if hr : r.1 < k then t.1.1 ⟨r.1, hr⟩ else t.2, t.1.2)
      have heNext : Function.Injective eNext := by
        intro t₁ t₂ h
        have hfst := (Prod.mk.inj h).1
        refine Prod.ext (Prod.ext (funext fun r => ?_) (Prod.mk.inj h).2) ?_
        · have := congrFun hfst ⟨r.1, Nat.lt_succ_of_lt r.2⟩
          simpa [eNext, show r.1.1 < k from r.2] using this
        · have := congrFun hfst ⟨i, Nat.lt_succ_self k⟩; simpa [eNext, i] using this
      have h2 : entropy (D.map fun ω => (prefX (k + 1) ω.1, suffixY j ω.2)) =
          entropy (D.map fun ω => ((prefixX i ω.1, suffixY j ω.2), ω.1 i)) :=
        PMF.entropy_map_eq_of_comp D heNext (fun ω _ => Prod.ext (funext fun r => by
          simp only [eNext, prefX, prefixX_apply]
          split_ifs with hr
          · rfl
          · have hr2 : r.1.1 < k + 1 := r.2
            have hi : i.1 = k := rfl
            have : r.1 = i := Fin.ext (by omega)
            rw [this]) rfl)
      have h3 : entropy (D.map fun ω => ((prefX (k + 1) ω.1, suffixY j ω.2), ω.2 j)) =
          entropy (D.map fun ω => ((prefixX i ω.1, suffixY j ω.2), ω.1 i, ω.2 j)) :=
        PMF.entropy_map_eq_of_comp D
          (e := fun t : (((_ → X) × _) × X × Y) => (eNext (t.1, t.2.1), t.2.2))
          (fun t₁ t₂ h => by
            have h1' := heNext (Prod.mk.inj h).1
            exact Prod.ext (Prod.mk.inj h1').1 (Prod.ext (Prod.mk.inj h1').2 (Prod.mk.inj h).2))
          (fun ω _ => Prod.ext (Prod.ext (funext fun r => by
            simp only [eNext, prefX, prefixX_apply]
            split_ifs with hr
            · rfl
            · have hr2 : r.1.1 < k + 1 := r.2
              have hi : i.1 = k := rfl
              have : r.1 = i := Fin.ext (by omega)
              rw [this]) rfl) rfl)
      rw [PMF.condMutualInfo_map]; dsimp only [f]; linarith
    have htele : ∀ m (hm : m ≤ n), j.1 + 1 ≤ m →
        f (j.1 + 1) - f m = ∑ k ∈ Finset.Ico (j.1 + 1) m, (f k - f (k + 1)) := by
      intro m hm hjm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hEq : j.1 + 1 = m + 1
        · rw [← hEq]; simp
        · rw [Finset.sum_Ico_succ_top (by omega), ← ih (by omega) (by omega)]; ring
    have hsum_eq : ∑ k ∈ Finset.Ico (j.1 + 1) n, (f k - f (k + 1)) =
        ∑ i : Fin n, if j < i then
          condMutualInfo (D.map fun ω => ((prefixX i ω.1, suffixY j ω.2), ω.1 i,
            ω.2 j)) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k hk => ⟨k, (Finset.mem_Ico.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        have := (Finset.mem_Ico.mp hk).1; omega
      · intro k₁ _ k₂ _ h; exact congrArg Fin.val h
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi
        exact ⟨i.1, Finset.mem_Ico.mpr ⟨by omega, i.2⟩, rfl⟩
      · intro k hk; exact hstep k (Finset.mem_Ico.mp hk).2
    rw [← hsum_eq, ← htele n le_rfl (by omega), PMF.condMutualInfo_map]
    have hstart0 : entropy (D.map fun ω => (prefX (j.1 + 1) ω.1, suffixY j ω.2)) =
        entropy (D.map fun ω => (prefixEqX j ω.1, suffixY j ω.2)) :=
      PMF.entropy_map_eq_of_comp D
        (e := fun t : ({r : Fin n // r ≤ j} → X) × _ =>
          (fun r : {r : Fin n // r.1 < j.1 + 1} => t.1 ⟨r.1, Fin.le_def.mpr (by omega)⟩, t.2))
        (fun t₁ t₂ h => Prod.ext (funext fun r => congrFun (Prod.mk.inj h).1
          ⟨r.1, by have := r.2; rw [Fin.le_def] at this; omega⟩) (Prod.mk.inj h).2)
        (fun _ _ => rfl)
    have hstart1 : entropy (D.map fun ω => ((prefX (j.1 + 1) ω.1, suffixY j ω.2), ω.2 j)) =
        entropy (D.map fun ω => ((prefixEqX j ω.1, suffixY j ω.2), ω.2 j)) :=
      PMF.entropy_map_eq_of_comp D
        (e := fun t : (({r : Fin n // r ≤ j} → X) × _) × Y =>
          ((fun r : {r : Fin n // r.1 < j.1 + 1} => t.1.1 ⟨r.1, Fin.le_def.mpr (by omega)⟩, t.1.2),
            t.2))
        (fun t₁ t₂ h => Prod.ext
          (Prod.ext (funext fun r => congrFun (Prod.mk.inj (Prod.mk.inj h).1).1
            ⟨r.1, by have := r.2; rw [Fin.le_def] at this; omega⟩)
            (Prod.mk.inj (Prod.mk.inj h).1).2)
          (Prod.mk.inj h).2)
        (fun _ _ => rfl)
    let eFull : (({r : Fin n // r ≤ j} → X) × ({r : Fin n // j < r} → Y)) ×
        ({r : Fin n // j < r} → X) → ({r : Fin n // r.1 < n} → X) × ({r : Fin n // j < r} → Y) :=
      fun t => (fun r => if hr : r.1 ≤
        j then t.1.1 ⟨r.1, hr⟩ else t.2 ⟨r.1, lt_of_not_ge hr⟩, t.1.2)
    have heFull : Function.Injective eFull := by
      intro t₁ t₂ h
      have hfst := (Prod.mk.inj h).1
      refine Prod.ext (Prod.ext (funext fun r => ?_) (Prod.mk.inj h).2) (funext fun r => ?_)
      · have := congrFun hfst ⟨r.1, r.1.2⟩; simpa [eFull, r.2] using this
      · have := congrFun hfst ⟨r.1, r.1.2⟩; simpa [eFull, not_le.mpr r.2] using this
    have hend0 : entropy (D.map fun ω => (prefX n ω.1, suffixY j ω.2)) =
        entropy (D.map fun ω => ((prefixEqX j ω.1, suffixY j ω.2), suffixX j ω.1)) :=
      PMF.entropy_map_eq_of_comp D heFull (fun ω _ => Prod.ext (funext fun r => by
        simp only [eFull, prefX, prefixEqX_apply, suffixX_apply]; split_ifs <;> rfl) rfl)
    have hend1 : entropy (D.map fun ω => ((prefX n ω.1, suffixY j ω.2), ω.2 j)) =
        entropy (D.map fun ω => ((prefixEqX j ω.1, suffixY j ω.2), suffixX j ω.1, ω.2 j)) :=
      PMF.entropy_map_eq_of_comp D
        (e := fun t : (((_ → X) × _) × (_ → X) × Y) => (eFull (t.1, t.2.1), t.2.2))
        (fun t₁ t₂ h => by
          have h1' := heFull (Prod.mk.inj h).1
          exact Prod.ext (Prod.mk.inj h1').1 (Prod.ext (Prod.mk.inj h1').2 (Prod.mk.inj h).2))
        (fun ω _ => Prod.ext (Prod.ext (funext fun r => by
          simp only [eFull, prefX, prefixEqX_apply, suffixX_apply]; split_ifs <;> rfl) rfl) rfl)
    dsimp only [f]; linarith
  have hB_term : ∀ i : Fin n,
      condMutualInfo (D.map fun ω => ((prefixX i ω.1, suffixEqY i ω.2), ω.1 i, prefixY i ω.2)) =
      ∑ j : Fin n, if j < i then
        condMutualInfo (D.map fun ω => ((prefixX i ω.1, suffixY j ω.2), ω.1 i, ω.2 j)) else 0 := by
    intro i
    let g : ℕ → ℝ := fun k =>
      entropy (D.map fun ω => ((prefixX i ω.1, suffY k ω.2), ω.1 i)) -
      entropy (D.map fun ω => (prefixX i ω.1, suffY k ω.2))
    have hstep : ∀ k (hk : k < n),
        g (k + 1) - g k = condMutualInfo
          (D.map fun ω => ((prefixX i ω.1, suffixY ⟨k, hk⟩ ω.2), ω.1 i, ω.2 ⟨k, hk⟩)) := by
      intro k hk
      let j : Fin n := ⟨k, hk⟩
      have h0 : entropy (D.map fun ω => (prefixX i ω.1, suffY (k + 1) ω.2)) =
          entropy (D.map fun ω => (prefixX i ω.1, suffixY j ω.2)) :=
        PMF.entropy_map_eq_of_comp D
          (e := fun t : _ × ({r : Fin n // j < r} → Y) =>
            (t.1, fun r : {r : Fin n // k + 1 ≤ r.1} =>
              t.2 ⟨r.1, Fin.lt_def.mpr (by have := r.2; dsimp only [j]; omega)⟩))
          (fun t₁ t₂ h => Prod.ext (Prod.mk.inj h).1 (funext fun r =>
            congrFun (Prod.mk.inj h).2
              ⟨r.1, by have := r.2; rw [Fin.lt_def] at this; dsimp only [j] at this; omega⟩))
          (fun _ _ => rfl)
      have h1 : entropy (D.map fun ω => ((prefixX i ω.1, suffY (k + 1) ω.2), ω.1 i)) =
          entropy (D.map fun ω => ((prefixX i ω.1, suffixY j ω.2), ω.1 i)) :=
        PMF.entropy_map_eq_of_comp D
          (e := fun t : (_ × ({r : Fin n // j < r} → Y)) × X =>
            ((t.1.1, fun r : {r : Fin n // k + 1 ≤ r.1} =>
              t.1.2 ⟨r.1, Fin.lt_def.mpr (by have := r.2; dsimp only [j]; omega)⟩), t.2))
          (fun t₁ t₂ h => Prod.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (funext fun r =>
            congrFun (Prod.mk.inj (Prod.mk.inj h).1).2
              ⟨r.1, by have := r.2; rw [Fin.lt_def] at this; dsimp only [j] at this; omega⟩))
            (Prod.mk.inj h).2)
          (fun _ _ => rfl)
      let ePrev : (({r : Fin n // r < i} → X) × ({r : Fin n // j < r} → Y)) × Y →
          ({r : Fin n // r < i} → X) × ({r : Fin n // k ≤ r.1} → Y) :=
        fun t => (t.1.1, fun r => if hr : k < r.1 then t.1.2 ⟨r.1, Fin.lt_def.mpr hr⟩ else t.2)
      have hePrev : Function.Injective ePrev := by
        intro t₁ t₂ h
        have hsnd := (Prod.mk.inj h).2
        refine Prod.ext (Prod.ext (Prod.mk.inj h).1 (funext fun r => ?_)) ?_
        · have hlt : k < r.1.1 := r.2
          have := congrFun hsnd ⟨r.1, le_of_lt hlt⟩; simpa [ePrev, hlt] using this
        · have := congrFun hsnd ⟨j, le_rfl⟩; simpa [ePrev, j] using this
      have h2 : entropy (D.map fun ω => (prefixX i ω.1, suffY k ω.2)) =
          entropy (D.map fun ω => ((prefixX i ω.1, suffixY j ω.2), ω.2 j)) :=
        PMF.entropy_map_eq_of_comp D hePrev (fun ω _ => Prod.ext rfl (funext fun r => by
          simp only [ePrev, suffY, suffixY_apply]
          split_ifs with hr
          · rfl
          · have hr2 : k ≤ r.1.1 := r.2
            have hj : j.1 = k := rfl
            have : r.1 = j := Fin.ext (by omega)
            rw [this]))
      have h3 : entropy (D.map fun ω => ((prefixX i ω.1, suffY k ω.2), ω.1 i)) =
          entropy (D.map fun ω => ((prefixX i ω.1, suffixY j ω.2), ω.1 i, ω.2 j)) :=
        PMF.entropy_map_eq_of_comp D
          (e := fun t : (((_ → X) × _) × X × Y) => (ePrev (t.1, t.2.2), t.2.1))
          (fun t₁ t₂ h => by
            have h1' := hePrev (Prod.mk.inj h).1
            exact Prod.ext (Prod.mk.inj h1').1 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h1').2))
          (fun ω _ => Prod.ext (Prod.ext rfl (funext fun r => by
            simp only [ePrev, suffY, suffixY_apply]
            split_ifs with hr
            · rfl
            · have hr2 : k ≤ r.1.1 := r.2
              have hj : j.1 = k := rfl
              have : r.1 = j := Fin.ext (by omega)
              rw [this])) rfl)
      rw [PMF.condMutualInfo_map]; dsimp only [g]; linarith
    have htele : ∀ m, g m - g 0 = ∑ k ∈ Finset.range m, (g (k + 1) - g k) := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ← ih]; ring
    have hsum_eq : ∑ k ∈ Finset.range i.1, (g (k + 1) - g k) =
        ∑ j : Fin n, if j < i then
          condMutualInfo (D.map fun ω => ((prefixX i ω.1, suffixY j ω.2), ω.1 i,
            ω.2 j)) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun k hk => ⟨k, lt_trans (Finset.mem_range.mp hk) i.2⟩) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact Finset.mem_range.mp hk
      · intro k₁ _ k₂ _ h; exact congrArg Fin.val h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
        exact ⟨j.1, Finset.mem_range.mpr hj, rfl⟩
      · intro k hk; exact hstep k (lt_trans (Finset.mem_range.mp hk) i.2)
    rw [← hsum_eq, ← htele i.1, PMF.condMutualInfo_map]
    have hstart0 : entropy (D.map fun ω => (prefixX i ω.1, suffY i.1 ω.2)) =
        entropy (D.map fun ω => (prefixX i ω.1, suffixEqY i ω.2)) :=
      PMF.entropy_map_eq_of_comp D
        (e := fun t : _ × ({r : Fin n // i ≤ r} → Y) =>
          (t.1, fun r : {r : Fin n // i.1 ≤ r.1} => t.2 ⟨r.1, Fin.le_def.mpr r.2⟩))
        (fun t₁ t₂ h => Prod.ext (Prod.mk.inj h).1 (funext fun r =>
          congrFun (Prod.mk.inj h).2 ⟨r.1, r.2⟩))
        (fun _ _ => rfl)
    have hstart1 : entropy (D.map fun ω => ((prefixX i ω.1, suffY i.1 ω.2), ω.1 i)) =
        entropy (D.map fun ω => ((prefixX i ω.1, suffixEqY i ω.2), ω.1 i)) :=
      PMF.entropy_map_eq_of_comp D
        (e := fun t : (_ × ({r : Fin n // i ≤ r} → Y)) × X =>
          ((t.1.1, fun r : {r : Fin n // i.1 ≤ r.1} => t.1.2 ⟨r.1, Fin.le_def.mpr r.2⟩), t.2))
        (fun t₁ t₂ h => Prod.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (funext fun r =>
          congrFun (Prod.mk.inj (Prod.mk.inj h).1).2 ⟨r.1, r.2⟩)) (Prod.mk.inj h).2)
        (fun _ _ => rfl)
    let eFull : (({r : Fin n // r < i} → X) × ({r : Fin n // i ≤ r} → Y)) ×
        ({r : Fin n // r < i} → Y) → ({r : Fin n // r < i} → X) × ({r : Fin n // 0 ≤ r.1} → Y) :=
      fun t => (t.1.1, fun r => if hr : i ≤
        r.1 then t.1.2 ⟨r.1, hr⟩ else t.2 ⟨r.1, lt_of_not_ge hr⟩)
    have heFull : Function.Injective eFull := by
      intro t₁ t₂ h
      have hsnd := (Prod.mk.inj h).2
      refine Prod.ext (Prod.ext (Prod.mk.inj h).1 (funext fun r => ?_)) (funext fun r => ?_)
      · have := congrFun hsnd ⟨r.1, Nat.zero_le _⟩; simpa [eFull, r.2] using this
      · have := congrFun hsnd ⟨r.1, Nat.zero_le _⟩; simpa [eFull, not_le.mpr r.2] using this
    have hend0 : entropy (D.map fun ω => (prefixX i ω.1, suffY 0 ω.2)) =
        entropy (D.map fun ω => ((prefixX i ω.1, suffixEqY i ω.2), prefixY i ω.2)) :=
      PMF.entropy_map_eq_of_comp D heFull (fun ω _ => Prod.ext rfl (funext fun r => by
        simp only [eFull, suffY, suffixEqY_apply, prefixY_apply]; split_ifs <;> rfl))
    have hend1 : entropy (D.map fun ω => ((prefixX i ω.1, suffY 0 ω.2), ω.1 i)) =
        entropy (D.map fun ω => ((prefixX i ω.1, suffixEqY i ω.2), ω.1 i, prefixY i ω.2)) :=
      PMF.entropy_map_eq_of_comp D
        (e := fun t : (((_ → X) × _) × X × (_ → Y)) => (eFull (t.1, t.2.2), t.2.1))
        (fun t₁ t₂ h => by
          have h1' := heFull (Prod.mk.inj h).1
          exact Prod.ext (Prod.mk.inj h1').1 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h1').2))
        (fun ω _ => Prod.ext (Prod.ext rfl (funext fun r => by
          simp only [eFull, suffY, suffixEqY_apply, prefixY_apply]; split_ifs <;> rfl)) rfl)
    dsimp only [g]; linarith
  unfold brwyPotential brwyPotentialB
  simp_rw [hA_term, hB_term]
  exact Finset.sum_comm

/-- Exact Alice step for `brwyPotential`: sending `s(X^n)` decreases `Ψ` by exactly
`∑ j, E_u[I_{D_u}(Y_j; B | X_j)]`. -/
theorem brwyPotential_alice_step {n : ℕ} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (s : (Fin n → X) → Bool) :
    brwyPotential D =
      (∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
        ((D.map (uCoord j)) u).toReal *
          condMutualInfo ((condDist D (uCoord j) u).map fun ω => (ω.1 j, ω.2 j, s ω.1))) +
      ((D.map fun ω => s ω.1) false).toReal * brwyPotential (condDist D (fun ω => s ω.1) false) +
      ((D.map fun ω => s ω.1) true).toReal * brwyPotential (condDist D (fun ω => s ω.1) true) := by
  classical
  have hterm : ∀ j : Fin n,
      condMutualInfo (D.map fun ω => ((prefixEqX j ω.1, suffixY j ω.2), suffixX j ω.1, ω.2 j)) =
      (∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
        ((D.map (uCoord j)) u).toReal *
          condMutualInfo ((condDist D (uCoord j) u).map fun ω => (ω.1 j, ω.2 j, s ω.1))) +
      ((D.map fun ω => s ω.1) false).toReal *
        condMutualInfo ((condDist D (fun ω => s ω.1) false).map
          fun ω => ((prefixEqX j ω.1, suffixY j ω.2), suffixX j ω.1, ω.2 j)) +
      ((D.map fun ω => s ω.1) true).toReal *
        condMutualInfo ((condDist D (fun ω => s ω.1) true).map
          fun ω => ((prefixEqX j ω.1, suffixY j ω.2), suffixX j ω.1, ω.2 j)) := by
    intro j
    let Z : (Fin n → X) × (Fin n → Y) → _ := fun ω => (prefixEqX j ω.1, suffixY j ω.2)
    have hdet1 : entropy (D.map fun ω => ((s ω.1, Z ω), suffixX j ω.1)) =
        entropy (D.map fun ω => (Z ω, suffixX j ω.1)) := by
      let recX : (({r : Fin n // r ≤ j} → X) × ({r : Fin n // j < r} → Y)) ×
          ({r : Fin n // j < r} → X) → (Fin n → X) :=
        fun t r => if hr : r ≤ j then t.1.1 ⟨r, hr⟩ else t.2 ⟨r, lt_of_not_ge hr⟩
      exact PMF.entropy_map_eq_of_comp D (e := fun t => ((s (recX t), t.1), t.2))
        (fun t₁ t₂ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2)
        (fun ω _ => by
          have hrec : recX (Z ω, suffixX j ω.1) = ω.1 := funext fun r => by
            simp only [recX, Z, prefixEqX_apply, suffixX_apply]; split_ifs <;> rfl
          simp [hrec])
    have hdet2 : entropy (D.map fun ω => ((s ω.1, Z ω), suffixX j ω.1, ω.2 j)) =
        entropy (D.map fun ω => (Z ω, suffixX j ω.1, ω.2 j)) := by
      let recX : (({r : Fin n // r ≤ j} → X) × ({r : Fin n // j < r} → Y)) ×
          ({r : Fin n // j < r} → X) × Y → (Fin n → X) :=
        fun t r => if hr : r ≤ j then t.1.1 ⟨r, hr⟩ else t.2.1 ⟨r, lt_of_not_ge hr⟩
      exact PMF.entropy_map_eq_of_comp D (e := fun t => ((s (recX t), t.1), t.2))
        (fun t₁ t₂ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2)
        (fun ω _ => by
          have hrec : recX (Z ω, suffixX j ω.1, ω.2 j) = ω.1 := funext fun r => by
            simp only [recX, Z, prefixEqX_apply, suffixX_apply]; split_ifs <;> rfl
          simp [hrec])
    have hchain : condMutualInfo (D.map fun ω => (Z ω, suffixX j ω.1, ω.2 j)) =
        condMutualInfo (D.map fun ω => (Z ω, ω.2 j, s ω.1)) +
        condMutualInfo (D.map fun ω => ((s ω.1, Z ω), suffixX j ω.1, ω.2 j)) := by
      rw [PMF.condMutualInfo_map, PMF.condMutualInfo_map, PMF.condMutualInfo_map, hdet1, hdet2]
      have hZB : entropy (D.map fun ω => (s ω.1, Z ω)) = entropy (D.map fun ω => (Z ω, s ω.1)) :=
        PMF.entropy_map_eq_of_comp D (e := Equiv.prodComm _ _) (Equiv.prodComm _ _).injective
          (fun _ _ => rfl)
      have hZBY : entropy (D.map fun ω => ((s ω.1, Z ω), ω.2 j)) =
          entropy (D.map fun ω => (Z ω, ω.2 j, s ω.1)) :=
        PMF.entropy_map_eq_of_comp D (e := fun t : _ × Y × Bool => ((t.2.2, t.1), t.2.1))
          (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl) (fun _ _ => rfl)
      linarith
    have hcondB := condMutualInfo_cond_eq_sum D (fun ω => s ω.1) Z (fun ω => suffixX j ω.1)
      (fun ω => ω.2 j)
    rw [Fintype.sum_bool] at hcondB
    have hcondU := condMutualInfo_cond_eq_sum D (uCoord j) (fun ω => ω.1 j) (fun ω => ω.2 j)
      (fun ω => s ω.1)
    let eZU : (({r : Fin n // r < j} → X) × ({r : Fin n // j < r} → Y)) × X →
        ({r : Fin n // r ≤ j} → X) × ({r : Fin n // j < r} → Y) :=
      fun t => (fun r => if hr : r.1 < j then t.1.1 ⟨r.1, hr⟩ else t.2, t.1.2)
    have heZU : Function.Injective eZU := by
      intro t₁ t₂ h
      have hfst := (Prod.mk.inj h).1
      refine Prod.ext (Prod.ext (funext fun r => ?_) (Prod.mk.inj h).2) ?_
      · have := congrFun hfst ⟨r.1, le_of_lt r.2⟩; simpa [eZU, r.2] using this
      · have := congrFun hfst ⟨j, le_rfl⟩; simpa [eZU] using this
    have hZ_eq : condMutualInfo (D.map fun ω => (Z ω, ω.2 j, s ω.1)) =
        condMutualInfo (D.map fun ω => ((uCoord j ω, ω.1 j), ω.2 j, s ω.1)) :=
      condMutualInfo_map_congr_fst D (f := fun ω => (uCoord j ω, ω.1 j)) (f' := Z) eZU heZU
        (fun ω _ => Prod.ext (funext fun r => by
          simp only [Z, eZU, prefixEqX_apply, uCoord_eq, prefixX_apply]
          split_ifs with hr
          · rfl
          · have : r.1 = j := le_antisymm r.2 (le_of_not_gt hr)
            rw [this]) rfl) (fun ω => ω.2 j) (fun ω => s ω.1)
    linarith
  unfold brwyPotential
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Exact Bob step for `brwyPotential`: sending `s(Y^n)` decreases `Ψ` by exactly
`∑ j, E_u[I_{D_u}(X_j; B | Y_j)]`. -/
theorem brwyPotential_bob_step {n : ℕ} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (s : (Fin n → Y) → Bool) :
    brwyPotential D =
      (∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
        ((D.map (uCoord j)) u).toReal *
          condMutualInfo ((condDist D (uCoord j) u).map fun ω => (ω.2 j, ω.1 j, s ω.2))) +
      ((D.map fun ω => s ω.2) false).toReal * brwyPotential (condDist D (fun ω => s ω.2) false) +
      ((D.map fun ω => s ω.2) true).toReal * brwyPotential (condDist D (fun ω => s ω.2) true) := by
  classical
  rw [brwyPotential_eq_B D, brwyPotential_eq_B (condDist D (fun ω => s ω.2) false),
    brwyPotential_eq_B (condDist D (fun ω => s ω.2) true)]
  have hterm : ∀ i : Fin n,
      condMutualInfo (D.map fun ω => ((prefixX i ω.1, suffixEqY i ω.2), ω.1 i, prefixY i ω.2)) =
      (∑ u : ({r : Fin n // r < i} → X) × ({r : Fin n // i < r} → Y),
        ((D.map (uCoord i)) u).toReal *
          condMutualInfo ((condDist D (uCoord i) u).map fun ω => (ω.2 i, ω.1 i, s ω.2))) +
      ((D.map fun ω => s ω.2) false).toReal *
        condMutualInfo ((condDist D (fun ω => s ω.2) false).map
          fun ω => ((prefixX i ω.1, suffixEqY i ω.2), ω.1 i, prefixY i ω.2)) +
      ((D.map fun ω => s ω.2) true).toReal *
        condMutualInfo ((condDist D (fun ω => s ω.2) true).map
          fun ω => ((prefixX i ω.1, suffixEqY i ω.2), ω.1 i, prefixY i ω.2)) := by
    intro i
    let Z : (Fin n → X) × (Fin n → Y) → _ := fun ω => (prefixX i ω.1, suffixEqY i ω.2)
    have hdet1 : entropy (D.map fun ω => ((s ω.2, Z ω), prefixY i ω.2)) =
        entropy (D.map fun ω => (Z ω, prefixY i ω.2)) := by
      let recY : (({r : Fin n // r < i} → X) × ({r : Fin n // i ≤ r} → Y)) ×
          ({r : Fin n // r < i} → Y) → (Fin n → Y) :=
        fun t r => if hr : i ≤ r then t.1.2 ⟨r, hr⟩ else t.2 ⟨r, lt_of_not_ge hr⟩
      exact PMF.entropy_map_eq_of_comp D (e := fun t => ((s (recY t), t.1), t.2))
        (fun t₁ t₂ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2)
        (fun ω _ => by
          have hrec : recY (Z ω, prefixY i ω.2) = ω.2 := funext fun r => by
            simp only [recY, Z, suffixEqY_apply, prefixY_apply]; split_ifs <;> rfl
          simp [hrec])
    have hdet2 : entropy (D.map fun ω => ((s ω.2, Z ω), ω.1 i, prefixY i ω.2)) =
        entropy (D.map fun ω => (Z ω, ω.1 i, prefixY i ω.2)) := by
      let recY : (({r : Fin n // r < i} → X) × ({r : Fin n // i ≤ r} → Y)) ×
          X × ({r : Fin n // r < i} → Y) → (Fin n → Y) :=
        fun t r => if hr : i ≤ r then t.1.2 ⟨r, hr⟩ else t.2.2 ⟨r, lt_of_not_ge hr⟩
      exact PMF.entropy_map_eq_of_comp D (e := fun t => ((s (recY t), t.1), t.2))
        (fun t₁ t₂ h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2)
        (fun ω _ => by
          have hrec : recY (Z ω, ω.1 i, prefixY i ω.2) = ω.2 := funext fun r => by
            simp only [recY, Z, suffixEqY_apply, prefixY_apply]; split_ifs <;> rfl
          simp [hrec])
    have hchain : condMutualInfo (D.map fun ω => (Z ω, ω.1 i, prefixY i ω.2)) =
        condMutualInfo (D.map fun ω => (Z ω, ω.1 i, s ω.2)) +
        condMutualInfo (D.map fun ω => ((s ω.2, Z ω), ω.1 i, prefixY i ω.2)) := by
      rw [PMF.condMutualInfo_map, PMF.condMutualInfo_map, PMF.condMutualInfo_map, hdet1, hdet2]
      have hZB : entropy (D.map fun ω => (s ω.2, Z ω)) = entropy (D.map fun ω => (Z ω, s ω.2)) :=
        PMF.entropy_map_eq_of_comp D (e := Equiv.prodComm _ _) (Equiv.prodComm _ _).injective
          (fun _ _ => rfl)
      have hZBX : entropy (D.map fun ω => ((s ω.2, Z ω), ω.1 i)) =
          entropy (D.map fun ω => (Z ω, ω.1 i, s ω.2)) :=
        PMF.entropy_map_eq_of_comp D (e := fun t : _ × X × Bool => ((t.2.2, t.1), t.2.1))
          (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl) (fun _ _ => rfl)
      linarith
    have hcondB := condMutualInfo_cond_eq_sum D (fun ω => s ω.2) Z (fun ω => ω.1 i)
      (fun ω => prefixY i ω.2)
    rw [Fintype.sum_bool] at hcondB
    have hcondU := condMutualInfo_cond_eq_sum D (uCoord i) (fun ω => ω.2 i) (fun ω => ω.1 i)
      (fun ω => s ω.2)
    let eZU : (({r : Fin n // r < i} → X) × ({r : Fin n // i < r} → Y)) × Y →
        ({r : Fin n // r < i} → X) × ({r : Fin n // i ≤ r} → Y) :=
      fun t => (t.1.1, fun r => if hr : i < r.1 then t.1.2 ⟨r.1, hr⟩ else t.2)
    have heZU : Function.Injective eZU := by
      intro t₁ t₂ h
      have hsnd := (Prod.mk.inj h).2
      refine Prod.ext (Prod.ext (Prod.mk.inj h).1 (funext fun r => ?_)) ?_
      · have := congrFun hsnd ⟨r.1, le_of_lt r.2⟩; simpa [eZU, r.2] using this
      · have := congrFun hsnd ⟨i, le_rfl⟩; simpa [eZU] using this
    have hZ_eq : condMutualInfo (D.map fun ω => (Z ω, ω.1 i, s ω.2)) =
        condMutualInfo (D.map fun ω => ((uCoord i ω, ω.2 i), ω.1 i, s ω.2)) :=
      condMutualInfo_map_congr_fst D (f := fun ω => (uCoord i ω, ω.2 i)) (f' := Z) eZU heZU
        (fun ω _ => Prod.ext rfl (funext fun r => by
          simp only [Z, eZU, suffixEqY_apply, uCoord_eq, suffixY_apply]
          split_ifs with hr
          · rfl
          · have : r.1 = i := le_antisymm (le_of_not_gt hr) r.2
            rw [this])) (fun ω => ω.1 i) (fun ω => s ω.2)
    linarith
  unfold brwyPotentialB
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Single-bit commutativity of conditioning on `(uCoord j, bit)` vs `(bit, uCoord j)`. -/
private theorem cond_uCoord_bit_comm {n : ℕ} (D : PMF ((Fin n → X) × (Fin n → Y)))
    (j : Fin n) (bFn : (Fin n → X) × (Fin n → Y) → Bool) (b : Bool)
    (F : PMF ((Fin n → X) × (Fin n → Y)) → ℝ) :
    ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
      ((D.map (uCoord j)) u).toReal * (((condDist D (uCoord j) u).map bFn) b).toReal *
        F (condDist (condDist D (uCoord j) u) bFn b) =
    ((D.map bFn) b).toReal *
      ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
        (((condDist D bFn b).map (uCoord j)) u).toReal *
          F (condDist (condDist D bFn b) (uCoord j) u) := by
  classical
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_assoc]
  have hwt : (D.map (uCoord j)) u * ((condDist D (uCoord j) u).map bFn) b =
      (D.map bFn) b * ((condDist D bFn b).map (uCoord j)) u := by
    have hL : (D.map (uCoord j)) u * ((condDist D (uCoord j) u).map bFn) b =
        (D.map fun ω => (uCoord j ω, bFn ω)) (u, b) := by
      by_cases hu : u ∈ (D.map (uCoord j)).support
      · rw [condDist_map_eq_conditionalSnd D _ _ hu]
        have hfst : ((D.map fun ω => (uCoord j ω, bFn ω)).map Prod.fst) = D.map (uCoord j) := by
          rw [PMF.map_comp]; rfl
        rw [← hfst, PMF.marginal_mul_conditionalSnd]
      · have h0 : (D.map (uCoord j)) u = 0 := (PMF.apply_eq_zero_iff _ _).mpr hu
        rw [h0, zero_mul]; symm; rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
        rintro ⟨ω, hω, hEq⟩
        exact hu ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, (Prod.mk.inj hEq).1⟩)
    have hR : (D.map bFn) b * ((condDist D bFn b).map (uCoord j)) u =
        (D.map fun ω => (bFn ω, uCoord j ω)) (b, u) := by
      by_cases hb : b ∈ (D.map bFn).support
      · rw [condDist_map_eq_conditionalSnd D _ _ hb]
        have hfst : ((D.map fun ω => (bFn ω, uCoord j ω)).map Prod.fst) = D.map bFn := by
          rw [PMF.map_comp]; rfl
        rw [← hfst, PMF.marginal_mul_conditionalSnd]
      · have h0 : (D.map bFn) b = 0 := (PMF.apply_eq_zero_iff _ _).mpr hb
        rw [h0, zero_mul]; symm; rw [PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
        rintro ⟨ω, hω, hEq⟩
        exact hb ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, (Prod.mk.inj hEq).1⟩)
    rw [hL, hR, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have : ((u, b) = (uCoord j ω, bFn ω)) ↔ ((b, u) = (bFn ω, uCoord j ω)) := by
      simp [Prod.mk.injEq, and_comm]
    simp [this]
  have hwtR : ((D.map (uCoord j)) u).toReal * (((condDist D (uCoord j) u).map bFn) b).toReal =
      ((D.map bFn) b).toReal * (((condDist D bFn b).map (uCoord j)) u).toReal := by
    rw [← ENNReal.toReal_mul, hwt, ENNReal.toReal_mul]
  by_cases h0 : (D.map (uCoord j)) u * ((condDist D (uCoord j) u).map bFn) b = 0
  · have h0R : ((D.map (uCoord j)) u).toReal * (((condDist D (uCoord j) u).map bFn) b).toReal =
    0 := by
      rw [← ENNReal.toReal_mul, h0, ENNReal.toReal_zero]
    rw [← hwtR, h0R, zero_mul, zero_mul]
  · have hu_pos : (D.map (uCoord j)) u ≠ 0 := left_ne_zero_of_mul h0
    have hub_pos : ((condDist D (uCoord j) u).map bFn) b ≠ 0 := right_ne_zero_of_mul h0
    have h0' : (D.map bFn) b * ((condDist D bFn b).map (uCoord j)) u ≠ 0 := hwt ▸ h0
    have hb_pos : (D.map bFn) b ≠ 0 := left_ne_zero_of_mul h0'
    have hbu_pos : ((condDist D bFn b).map (uCoord j)) u ≠ 0 := right_ne_zero_of_mul h0'
    have hdist : condDist (condDist D (uCoord j) u) bFn b =
        condDist (condDist D bFn b) (uCoord j) u := by
      ext ω
      change conditionalSnd ((condDist D (uCoord j) u).map fun ω => (bFn ω, ω)) b ω =
        conditionalSnd ((condDist D bFn b).map fun ω => (uCoord j ω, ω)) u ω
      rw [PMF.conditionalSnd_map_prodMk_apply _ _ hub_pos ω,
        PMF.conditionalSnd_map_prodMk_apply _ _ hbu_pos ω]
      simp_rw [condDist_eq_conditionalSnd]
      rw [PMF.conditionalSnd_map_prodMk_apply _ _ hu_pos ω,
        PMF.conditionalSnd_map_prodMk_apply _ _ hb_pos ω]
      by_cases h1 : uCoord j ω = u <;> by_cases h2 : bFn ω = b
      · simp only [h1, h2, ↓reduceIte]
        simp_rw [condDist_eq_conditionalSnd] at hub_pos hbu_pos hwt
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
          ENNReal.div_eq_inv_mul, ← mul_assoc, ← mul_assoc,
          ← ENNReal.mul_inv (Or.inl hub_pos) (Or.inl (PMF.apply_ne_top _ _)),
          ← ENNReal.mul_inv (Or.inl hbu_pos) (Or.inl (PMF.apply_ne_top _ _)),
          mul_comm (((conditionalSnd (D.map fun ω => (uCoord j ω, ω)) u).map bFn) b)
            ((D.map (uCoord j)) u),
          mul_comm (((conditionalSnd (D.map fun ω => (bFn ω, ω)) b).map (uCoord j)) u)
            ((D.map bFn) b), hwt]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hwtR, hdist]

/-- Main telescoping bound: total expected simulation KL across all `n` coordinates is bounded by
the BRWY13 potential `brwyPotential D`. -/
theorem sum_simKL_le_brwyPotential {n : ℕ} {O : Type*} (p : Protocol (Fin n → X) (Fin n → Y) O)
    (D : PMF ((Fin n → X) × (Fin n → Y))) :
    ∑ j : Fin n, ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
      ((D.map (uCoord j)) u).toReal * simKL p (condDist D (uCoord j) u) j ≤
      brwyPotential D := by
  induction p generalizing D with
  | output _ =>
    simp only [simKL_output, mul_zero, Finset.sum_const_zero]
    exact brwyPotential_nonneg D
  | alice s p₀ p₁ ih₀ ih₁ =>
    have hcoord : ∀ j : Fin n,
        ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
          ((D.map (uCoord j)) u).toReal * simKL (.alice s p₀ p₁) (condDist D (uCoord j) u) j =
        (∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
          ((D.map (uCoord j)) u).toReal *
            condMutualInfo ((condDist D (uCoord j) u).map fun ω => (ω.1 j, ω.2 j, s ω.1))) +
        ((D.map fun ω => s ω.1) false).toReal *
          (∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
            (((condDist D (fun ω => s ω.1) false).map (uCoord j)) u).toReal *
              simKL p₀ (condDist (condDist D (fun ω => s ω.1) false) (uCoord j) u) j) +
        ((D.map fun ω => s ω.1) true).toReal *
          (∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
            (((condDist D (fun ω => s ω.1) true).map (uCoord j)) u).toReal *
              simKL p₁ (condDist (condDist D (fun ω => s ω.1) true) (uCoord j) u) j) := by
      intro j
      simp only [simKL_alice, mul_add, ← mul_assoc, Finset.sum_add_distrib]
      rw [cond_uCoord_bit_comm D j (fun ω => s ω.1) false (fun Q => simKL p₀ Q j),
        cond_uCoord_bit_comm D j (fun ω => s ω.1) true (fun Q => simKL p₁ Q j)]
    simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [brwyPotential_alice_step D s]
    have h0 := mul_le_mul_of_nonneg_left (ih₀ (condDist D (fun ω => s ω.1) false))
      (ENNReal.toReal_nonneg (a := (D.map fun ω => s ω.1) false))
    have h1 := mul_le_mul_of_nonneg_left (ih₁ (condDist D (fun ω => s ω.1) true))
      (ENNReal.toReal_nonneg (a := (D.map fun ω => s ω.1) true))
    linarith
  | bob s p₀ p₁ ih₀ ih₁ =>
    have hcoord : ∀ j : Fin n,
        ∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
          ((D.map (uCoord j)) u).toReal * simKL (.bob s p₀ p₁) (condDist D (uCoord j) u) j =
        (∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
          ((D.map (uCoord j)) u).toReal *
            condMutualInfo ((condDist D (uCoord j) u).map fun ω => (ω.2 j, ω.1 j, s ω.2))) +
        ((D.map fun ω => s ω.2) false).toReal *
          (∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
            (((condDist D (fun ω => s ω.2) false).map (uCoord j)) u).toReal *
              simKL p₀ (condDist (condDist D (fun ω => s ω.2) false) (uCoord j) u) j) +
        ((D.map fun ω => s ω.2) true).toReal *
          (∑ u : ({i : Fin n // i < j} → X) × ({i : Fin n // j < i} → Y),
            (((condDist D (fun ω => s ω.2) true).map (uCoord j)) u).toReal *
              simKL p₁ (condDist (condDist D (fun ω => s ω.2) true) (uCoord j) u) j) := by
      intro j
      simp only [simKL_bob, mul_add, ← mul_assoc, Finset.sum_add_distrib]
      rw [cond_uCoord_bit_comm D j (fun ω => s ω.2) false (fun Q => simKL p₀ Q j),
        cond_uCoord_bit_comm D j (fun ω => s ω.2) true (fun Q => simKL p₁ Q j)]
    simp_rw [hcoord, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [brwyPotential_bob_step D s]
    have h0 := mul_le_mul_of_nonneg_left (ih₀ (condDist D (fun ω => s ω.2) false))
      (ENNReal.toReal_nonneg (a := (D.map fun ω => s ω.2) false))
    have h1 := mul_le_mul_of_nonneg_left (ih₁ (condDist D (fun ω => s ω.2) true))
      (ENNReal.toReal_nonneg (a := (D.map fun ω => s ω.2) true))
    linarith

/-! ### 2. Product-distribution chain rule, root potential bound, and input divergence bound -/

/-- Coordinatewise KL chain rule for `R` against a product distribution `μ^n` (peeling in order
`0, 1, …, n - 1`). -/
theorem klBits_pi_eq_sum_prefix {α : Type*} [Fintype α] {n : ℕ}
    (R : PMF (Fin n → α)) (μ : PMF α) (hsupp : R.support ⊆ (PMF.pi fun _ : Fin n => μ).support) :
    klBits R (PMF.pi fun _ : Fin n => μ) =
      ∑ j : Fin n, ∑ px : {i : Fin n // i < j} → α,
        ((R.map (prefixX j)) px).toReal *
          klBits ((condDist R (prefixX j) px).map fun xs => xs j) μ := by
  classical
  let pref : (k : ℕ) → (Fin n → α) → {r : Fin n // r.1 < k} → α := fun _ xs r => xs r.1
  let Q : PMF (Fin n → α) := PMF.pi fun _ : Fin n => μ
  have hQ_pref : ∀ k (hk : k ≤ n), Q.map (pref k) = PMF.pi fun _ : {r : Fin n // r.1 < k} => μ := by
    intro k hk
    ext z
    rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
    let eSplit : (Fin n → α) ≃ ({r : Fin n // r.1 < k} → α) × ({r : Fin n // k ≤ r.1} → α) :=
      { toFun := fun xs => (fun r => xs r.1, fun r => xs r.1)
        invFun := fun p r => if hr : r.1 < k then p.1 ⟨r, hr⟩ else p.2 ⟨r, le_of_not_gt hr⟩
        left_inv := fun xs => funext fun r => by dsimp only; split_ifs <;> rfl
        right_inv := fun p => Prod.ext (funext fun r => by dsimp only; simp [r.2])
          (funext fun r => by dsimp only; simp [not_lt.mpr r.2]) }
    rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z]
    · trans (∑ y : {r : Fin n // k ≤ r.1} → α,
          (∏ r : {r : Fin n // r.1 < k}, μ (z r)) * (∏ r : {r : Fin n // k ≤ r.1}, μ (y r)))
      · refine Finset.sum_congr rfl fun y _ => ?_
        have hz : z = pref k (eSplit.symm (z, y)) := funext fun r => by simp [pref, eSplit, r.2]
        split_ifs
        · dsimp only [Q]
          rw [PMF.pi_apply]
          have hpart := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n))
            (fun r : Fin n => r.1 < k) (fun r => μ (eSplit.symm (z, y) r))).symm
          rw [hpart]
          congr 1
          · refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_filter.mp hr).2⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun r _ => ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩, rfl⟩)
              (fun r hr => by simp [eSplit, (Finset.mem_filter.mp hr).2])
          · refine Finset.prod_bij (fun r hr => ⟨r, le_of_not_gt (Finset.mem_filter.mp hr).2⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun r _ => ⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr r.2⟩, rfl⟩)
              (fun r hr => by simp [eSplit, (Finset.mem_filter.mp hr).2])
      · rw [← Finset.mul_sum]
        have hsum1 : ∑ y : {r : Fin n // k ≤ r.1} →
          α, ∏ r : {r : Fin n // k ≤ r.1}, μ (y r) = 1 := by
          have := PMF.tsum_coe (PMF.pi fun _ : {r : Fin n // k ≤ r.1} => μ)
          simpa [tsum_fintype, PMF.pi_apply] using this
        rw [hsum1, mul_one]
    · intro z' _ hz'
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : z ≠ pref k (eSplit.symm (z', y)) := fun h => hz' (by
        ext r; have := congrFun h r; simpa [pref, eSplit, r.2] using this.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hstep : ∀ k (hk : k < n),
      klBits (R.map (pref (k + 1))) (Q.map (pref (k + 1))) =
        klBits (R.map (pref k)) (Q.map (pref k)) +
        ∑ px : {i : Fin n // i < ⟨k, hk⟩} → α,
          ((R.map (prefixX ⟨k, hk⟩)) px).toReal *
            klBits ((condDist R (prefixX ⟨k, hk⟩) px).map fun xs => xs ⟨k, hk⟩) μ := by
    intro k hk
    let j : Fin n := ⟨k, hk⟩
    let eNext : ({r : Fin n // r.1 < k + 1} → α) ≃ (({i : Fin n // i < j} → α) × α) :=
      { toFun := fun f => (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩, f ⟨j, Nat.lt_succ_self k⟩)
        invFun := fun p r => if hr : r.1 < k then p.1 ⟨r.1, hr⟩ else p.2
        left_inv := fun f => funext fun r => by
          dsimp only
          split_ifs with hr
          · rfl
          · have hr2 : r.1.1 < k + 1 := r.2
            have hj : j.1 = k := rfl
            have : r.1 = j := Fin.ext (by omega)
            congr 1; exact (Subtype.ext this).symm
        right_inv := fun p => Prod.ext (funext fun i => by
          dsimp only; simp [show i.1.1 < k from i.2]) (by dsimp only; simp [j]) }
    have hmapR : (R.map (pref (k + 1))).map eNext = R.map fun xs => (prefixX j xs, xs j) := by
      rw [PMF.map_comp]; congr 1
    have hmapQ : (Q.map (pref (k + 1))).map eNext =
        (PMF.pi fun _ : {i : Fin n // i < j} => μ).bind fun px => μ.map (px, ·) := by
      rw [hQ_pref (k + 1) (by omega)]
      ext ⟨px, a⟩
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (eNext.symm (px, a))]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.pi_apply]
        have hpair := pairProdDist_apply (PMF.pi fun _ : {i : Fin n // i < j} => μ) μ px a
        rw [pairProdDist_eq_bind] at hpair
        rw [hpair, PMF.pi_apply]
        have hpart := (Finset.prod_filter_mul_prod_filter_not
          (Finset.univ : Finset {r : Fin n // r.1 < k + 1}) (fun r => r.1.1 < k)
          (fun r => μ (eNext.symm (px, a) r))).symm
        rw [hpart]
        congr 1
        · refine Finset.prod_bij (fun r hr => ⟨r.1, (Finset.mem_filter.mp hr).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun i _ => ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
            (fun r hr => by simp [eNext, (Finset.mem_filter.mp hr).2])
        · have hsing : (Finset.univ.filter fun r : {r : Fin n // r.1 < k + 1} => ¬r.1.1 < k) =
              {⟨j, Nat.lt_succ_self k⟩} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro h
              have hr2 : r.1.1 < k + 1 := r.2
              have hval : r.1.1 = j.1 := by dsimp only [j]; omega
              exact Subtype.ext (Fin.ext hval)
            · rintro rfl; simp [j]
          rw [hsing, Finset.prod_singleton]; simp [eNext, j]
      · intro f _ hf
        have : (px, a) ≠ eNext f := fun h => hf (by rw [h, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsub_map : ((R.map (pref (k + 1))).map eNext).support ⊆
        ((Q.map (pref (k + 1))).map eNext).support := by
      intro p hp
      rw [PMF.mem_support_map_iff] at hp ⊢
      obtain ⟨f, hf, rfl⟩ := hp
      rw [PMF.mem_support_map_iff] at hf
      obtain ⟨xs, hxs, rfl⟩ := hf
      exact ⟨pref (k + 1) xs, (PMF.mem_support_map_iff _ _ _).mpr ⟨xs, hsupp hxs, rfl⟩, rfl⟩
    rw [← klBits_map_equiv eNext, klBits_chain_rule hsub_map, hmapR, hmapQ]
    have hfstR : (R.map fun xs => (prefixX j xs, xs j)).map Prod.fst = R.map (prefixX j) := by
      rw [PMF.map_comp]; rfl
    have hfstQ : ((PMF.pi fun _ : {i : Fin n // i < j} => μ).bind fun px => μ.map (px, ·)).map
        Prod.fst = PMF.pi fun _ : {i : Fin n // i < j} => μ := by
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      have hconst : ∀ px : {i : Fin n // i < j} → α, μ.map (fun _ => px) = PMF.pure px :=
        fun px => PMF.map_const μ px
      simp_rw [hconst]
      exact PMF.bind_pure _
    have hpref_eq : klBits (R.map (prefixX j)) (PMF.pi fun _ : {i : Fin n // i < j} => μ) =
        klBits (R.map (pref k)) (Q.map (pref k)) := by
      rw [hQ_pref k (by omega)]
      let eIdx : ({i : Fin n // i < j} → α) ≃ ({r : Fin n // r.1 < k} → α) :=
        { toFun := fun f r => f ⟨r.1, r.2⟩
          invFun := fun g i => g ⟨i.1, i.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← klBits_map_equiv eIdx]
      congr 1
      · rw [PMF.map_comp]; rfl
      · ext g
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (eIdx.symm g)]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.pi_apply]
          refine Finset.prod_bij (fun i _ => ⟨i.1, i.2⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun r _ => ⟨⟨r.1, r.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
        · intro f _ hf
          have : g ≠ eIdx f := fun h => hf (by rw [h, Equiv.symm_apply_apply])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfstR, hfstQ, hpref_eq]
    congr 1
    refine Finset.sum_congr rfl fun px _ => ?_
    by_cases hpx : px ∈ (R.map (prefixX j)).support
    · have hpxQ : px ∈ (PMF.pi fun _ : {i : Fin n // i < j} => μ).support := by
        rw [PMF.mem_support_map_iff] at hpx
        obtain ⟨xs, hxs, rfl⟩ := hpx
        have hxsQ := hsupp hxs
        rw [PMF.mem_support_iff, PMF.pi_apply] at hxsQ ⊢
        intro h0
        apply hxsQ
        obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
        exact Finset.prod_eq_zero (Finset.mem_univ i.1) hi
      rw [condDist_map_eq_conditionalSnd R (prefixX j) (fun xs => xs j) hpx,
        PMF.conditionalSnd_bind_pair _ _ px hpxQ]
    · have h0 : (R.map (prefixX j)) px = 0 := (PMF.apply_eq_zero_iff _ _).mpr hpx
      rw [h0, ENNReal.toReal_zero, zero_mul, zero_mul]
  have hind : ∀ k (hk : k ≤ n),
      klBits (R.map (pref k)) (Q.map (pref k)) =
        ∑ m ∈ Finset.range k,
          if hm : m < n then
            ∑ px : {i : Fin n // i < ⟨m, hm⟩} → α,
              ((R.map (prefixX ⟨m, hm⟩)) px).toReal *
                klBits ((condDist R (prefixX ⟨m, hm⟩) px).map fun xs => xs ⟨m, hm⟩) μ
          else 0 := by
    intro k hk
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have huniq : R.map (pref 0) = Q.map (pref 0) := by
        ext f
        have hf : ∀ g : {r : Fin n // r.1 < 0} → α, g = f := fun g =>
          funext fun r => absurd r.2 (Nat.not_lt_zero _)
        rw [PMF.map_apply, PMF.map_apply]
        trans (∑' xs : Fin n → α, R xs)
        · exact tsum_congr fun xs => by
            split_ifs with h
            · rfl
            · exact absurd (hf _).symm h
        · rw [PMF.tsum_coe, ← PMF.tsum_coe Q]
          exact tsum_congr fun xs => by
            split_ifs with h
            · rfl
            · exact absurd (hf _).symm h
      rw [huniq, klBits_self]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (by omega), hstep k (by omega)]
      simp [show k < n by omega]
  have hfull := hind n le_rfl
  let eFull : (Fin n → α) ≃ ({r : Fin n // r.1 < n} → α) :=
    { toFun := pref n
      invFun := fun f i => f ⟨i, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hL : klBits R Q = klBits (R.map (pref n)) (Q.map (pref n)) :=
    (klBits_map_equiv eFull R Q).symm
  rw [hL, hfull]
  refine Finset.sum_bij (fun m hm => ⟨m, Finset.mem_range.mp hm⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun j _ => ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩)
    (fun m hm => by simp [Finset.mem_range.mp hm])

/-- Coordinatewise KL chain rule peeling from `n - 1` down to `0` (suffix order). -/
theorem klBits_pi_eq_sum_suffix {α : Type*} [Fintype α] {n : ℕ}
    (R : PMF (Fin n → α)) (μ : PMF α) (hsupp : R.support ⊆ (PMF.pi fun _ : Fin n => μ).support) :
    klBits R (PMF.pi fun _ : Fin n => μ) =
      ∑ j : Fin n, ∑ sy : {i : Fin n // j < i} → α,
        ((R.map (suffixY j)) sy).toReal *
          klBits ((condDist R (suffixY j) sy).map fun ys => ys j) μ := by
  classical
  let revE : (Fin n → α) ≃ (Fin n → α) :=
    { toFun := fun ys i => ys i.rev
      invFun := fun ys i => ys i.rev
      left_inv := fun ys => funext fun i => by simp
      right_inv := fun ys => funext fun i => by simp }
  have hQ_rev : (PMF.pi fun _ : Fin n => μ).map revE = PMF.pi fun _ : Fin n => μ := by
    ext ys
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (revE.symm ys)]
    · rw [Equiv.apply_symm_apply]
      simp only [↓reduceIte, PMF.pi_apply]
      exact Fintype.prod_equiv Fin.revPerm (fun i => μ (ys i.rev)) (fun i => μ (ys i))
        (fun _ => rfl)
    · intro zs _ hzs
      have : ys ≠ revE zs := fun h => hzs (by rw [h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsupp_rev : (R.map revE).support ⊆ (PMF.pi fun _ : Fin n => μ).support := by
    rw [← hQ_rev]
    intro ys hys
    rw [PMF.mem_support_map_iff] at hys ⊢
    obtain ⟨zs, hzs, rfl⟩ := hys
    exact ⟨zs, hsupp hzs, rfl⟩
  rw [← klBits_map_equiv revE R _, hQ_rev, klBits_pi_eq_sum_prefix (R.map revE) μ hsupp_rev]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  let eIdx : ({i : Fin n // i < j} → α) ≃ ({i : Fin n // j.rev < i} → α) :=
    { toFun := fun f r => f ⟨r.1.rev, by
        have := r.2; rw [Fin.lt_def, Fin.val_rev] at this; rw [Fin.lt_def, Fin.val_rev]; omega⟩
      invFun := fun g r => g ⟨r.1.rev, by
        have := r.2; rw [Fin.lt_def] at this; rw [Fin.lt_def, Fin.val_rev, Fin.val_rev]; omega⟩
      left_inv := fun f => funext fun r => congrArg f (Subtype.ext (Fin.rev_rev r.1))
      right_inv := fun g => funext fun r => congrArg g (Subtype.ext (Fin.rev_rev r.1)) }
  refine Fintype.sum_equiv eIdx _ _ fun px => ?_
  have hcomp : prefixX j ∘ revE = eIdx.symm ∘ suffixY j.rev := funext fun ys => funext fun r => by
    simp [prefixX_apply, revE, eIdx, suffixY_apply]
  have hmap_eq : ((R.map revE).map (prefixX j)) px = (R.map (suffixY j.rev)) (eIdx px) := by
    rw [PMF.map_comp, hcomp, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
    refine Finset.sum_congr rfl fun ys _ => ?_
    have : (px = eIdx.symm (suffixY j.rev ys)) ↔ (eIdx px = suffixY j.rev ys) := by
      constructor
      · intro h; rw [h, Equiv.apply_symm_apply]
      · intro h; rw [← h, Equiv.symm_apply_apply]
    simp [this]
  have hcond_eq : (condDist (R.map revE) (prefixX j) px).map (fun xs => xs j) =
      (condDist R (suffixY j.rev) (eIdx px)).map (fun ys => ys j.rev) := by
    rw [condDist_map_equiv revE R (prefixX j) px, PMF.map_comp]
    have hcd : condDist R (prefixX j ∘ revE) px = condDist R (suffixY j.rev) (eIdx px) := by
      rw [hcomp]
      by_cases hp : px ∈ (R.map (eIdx.symm ∘ suffixY j.rev)).support
      · have hp' : eIdx px ∈ (R.map (suffixY j.rev)).support := by
          rw [← PMF.map_comp, PMF.mem_support_map_iff] at hp
          obtain ⟨sy, hsy, hEq⟩ := hp
          rwa [← hEq, Equiv.apply_symm_apply]
        ext ys
        rw [condDist_eq_conditionalSnd, condDist_eq_conditionalSnd]
        rw [PMF.conditionalSnd_map_prodMk_apply _ _ ((PMF.mem_support_iff _ _).mp hp) ys,
          PMF.conditionalSnd_map_prodMk_apply _ _ ((PMF.mem_support_iff _ _).mp hp') ys]
        have hm' : (R.map (eIdx.symm ∘ suffixY j.rev)) px = (R.map (suffixY j.rev)) (eIdx px) := by
          simpa [PMF.map_comp, hcomp] using hmap_eq
        have hiff : (eIdx.symm (suffixY j.rev ys) = px) ↔ (suffixY j.rev ys = eIdx px) := by
          constructor
          · intro h; rw [← h, Equiv.apply_symm_apply]
          · intro h; rw [h, Equiv.symm_apply_apply]
        simp [hm', hiff]
      · have hp' : eIdx px ∉ (R.map (suffixY j.rev)).support := fun h => hp (by
          rw [← PMF.map_comp, PMF.mem_support_map_iff]
          exact ⟨eIdx px, h, Equiv.symm_apply_apply _ _⟩)
        rw [condDist_eq_conditionalSnd, condDist_eq_conditionalSnd]
        rw [conditionalSnd_of_notMem_support _ (by rw [PMF.map_comp]; exact hp),
          conditionalSnd_of_notMem_support _ (by rw [PMF.map_comp]; exact hp')]
        simp only [PMF.map_comp]; rfl
    rw [hcd]; rfl
  rw [hmap_eq, hcond_eq]; rfl

end BRWYTelescoping

end Papers.arxiv_2411_03296

end
