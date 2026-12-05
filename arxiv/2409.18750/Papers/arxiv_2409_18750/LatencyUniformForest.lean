module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.LatencyDynamicBounds

/-!
# Fully Dynamic Uniform-Latency Temporal Forests (Section 4, Corollary 1)

This module proves **Corollary 1 (`\label{cor:uniform_latencies}`, `main.tex:604-607`)** of
*Temporal queries for dynamic temporal forests* (`arXiv:2409.18750`): when all edge labels share a
uniform nonnegative latency `δ ≥ 0` (`α = ℓ + δ`), at most `O(1)` auxiliary nodes change parent
per update (`R = ∅` on both `F` and `-F`), yielding a **fully dynamic** linear-space data
structure with **worst-case** `O(log M)` updates and reachability queries and **worst-case**
`O(log L · log M)` EA and LD queries.

## Main definitions

* `UniformLatencyForestState`: dynamic latency temporal forest carrying `IsUniformLatency F δ`.
* `UniformLatencyForestOp`, `uniformLatencyStep`, `uniformLatencyValid`, `uniformLatencySpec`,
  `uniformLatencyUpperCharge`, `uniformLatencyMethods`, `uniformLatencyAbs`, `uniformLatencyInv`.
* `uniformLatencyRefinement`: verified `Cslib.DataStructure.Refinement` onto
  `latencyForestLowerSpec V`.

## Main results

* `isUniformLatency_neg`: uniform latency `δ ≥ 0` is preserved by temporal negation `-F`.
* `uniformLatency_chargeBound`: worst-case `Module.ChargeBound`.
* `cor_uniform_latencies`: Corollary 1 package including
  realized `Cslib.DataStructure.Bound` on `latencyForestLowerImpl V`, linear space `≤ n + 12 * M`,
  and `O(n + M (log L + log B_max))` build cost.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

/-- Dynamic temporal forest state with uniform latency `δ ≥ 0` (`α = ℓ + δ` on every label). -/
@[ext]
structure UniformLatencyForestState (V : Type) [LinearOrder V] (δ : ℤ) where
  /-- Underlying dynamic latency temporal forest state. -/
  state : DynamicLatencyForestState V
  /-- Uniform-latency invariant `0 ≤ δ` and `α = ℓ + δ` for every label `(ℓ, α)`. -/
  uniform : IsUniformLatency state.F δ

section UniformLatencyMain

variable {V : Type} [LinearOrder V]

/-- Empty uniform-latency dynamic temporal forest for any `δ ≥ 0`. -/
@[expose] def UniformLatencyForestState.empty (δ : ℤ) (hδ : 0 ≤ δ) :
    UniformLatencyForestState V δ where
  state := DynamicLatencyForestState.empty
  uniform := (isUniformLatency_iff _ δ).mpr ⟨hδ, fun _ _ hp => by simp at hp⟩

theorem isUniformLatency_neg {F : LatencyTemporalForest V} {δ : ℤ}
    (huni : IsUniformLatency F δ) : IsUniformLatency F.neg δ := by
  rw [isUniformLatency_iff] at huni ⊢
  refine ⟨huni.1, fun v q hq => ?_⟩
  rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
  have h := huni.2 v p hp
  dsimp only; omega

/-- Operations of the fully dynamic uniform-latency (`δ`) temporal forest (`cor:uniform_latencies`).
Every label addition, deletion, or link carries arrival time `ℓ + δ`. -/
inductive UniformLatencyForestOp (V : Type) where
  | eaQuery (u v : V) (t : ExtInt)
  | ldQuery (u v : V) (t : ExtInt)
  | reachQuery (u v : V) (t_d t_a : ExtInt)
  | addSingleton (u : V)
  | delSingleton (u : V)
  | addLabel (u : V) (ℓ : ℤ)
  | delLabel (u : V) (ℓ : ℤ)
  | link (u v : V) (ℓ : ℤ)
  | cut (u : V)

/-- Result type for each `UniformLatencyForestOp V`. -/
abbrev UniformLatencyForestOp.Result {V : Type} : UniformLatencyForestOp V → Type
  | .eaQuery _ _ _ => ExtInt
  | .ldQuery _ _ _ => ExtInt
  | .reachQuery _ _ _ _ => Bool
  | .addSingleton _ => Unit
  | .delSingleton _ => Unit
  | .addLabel _ _ => Unit
  | .delLabel _ _ => Unit
  | .link _ _ _ => Unit
  | .cut _ => Unit

theorem isUniformLatency_addSingleton {S : DynamicLatencyForestState V} {δ : ℤ}
    (huni : IsUniformLatency S.F δ) (u : V) :
    IsUniformLatency (S.addSingleton u).F δ := by
  rw [isUniformLatency_iff] at huni ⊢
  exact huni

theorem isUniformLatency_addLabel {S : DynamicLatencyForestState V} {δ : ℤ}
    (huni : IsUniformLatency S.F δ) (u : V) (ℓ : ℤ) :
    IsUniformLatency (S.addLabel u ℓ (ℓ + δ)).F δ := by
  rw [isUniformLatency_iff] at huni ⊢
  refine ⟨huni.1, fun v p hp => ?_⟩
  by_cases hcond : S.F.forest.parent u ≠ none ∧ ℓ ≤ ℓ + δ
  · rw [S.addLabel_F_labels_of_valid hcond] at hp
    by_cases hvu : v = u
    · subst hvu; simp only [↓reduceIte, Finset.mem_insert] at hp
      rcases hp with rfl | hp'
      · rfl
      · exact huni.2 v p hp'
    · simp only [hvu, ↓reduceIte] at hp; exact huni.2 v p hp
  · rw [S.addLabel_eq_self_of_not_valid hcond] at hp; exact huni.2 v p hp

theorem isUniformLatency_delLabel {S : DynamicLatencyForestState V} {δ : ℤ}
    (huni : IsUniformLatency S.F δ) (u : V) (ℓ : ℤ) :
    IsUniformLatency (S.delLabel u ℓ (ℓ + δ)).F δ := by
  rw [isUniformLatency_iff] at huni ⊢
  refine ⟨huni.1, fun v p hp => ?_⟩
  by_cases hcond : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase (ℓ, ℓ + δ)).Nonempty
  · rw [S.delLabel_F_labels_of_valid hcond] at hp
    by_cases hvu : v = u
    · subst hvu; simp only [↓reduceIte, Finset.mem_erase] at hp; exact huni.2 v p hp.2
    · simp only [hvu, ↓reduceIte] at hp; exact huni.2 v p hp
  · rw [S.delLabel_eq_self_of_not_valid hcond] at hp; exact huni.2 v p hp

theorem isUniformLatency_link {S : DynamicLatencyForestState V} {δ : ℤ}
    (huni : IsUniformLatency S.F δ) (u v : V) (ℓ : ℤ) :
    IsUniformLatency (S.link u v ℓ (ℓ + δ)).F δ := by
  rw [isUniformLatency_iff] at huni ⊢
  refine ⟨huni.1, fun x p hp => ?_⟩
  by_cases hcond : u ∈ S.F.forest.verts ∧ v ∈ S.F.forest.verts ∧ S.F.forest.parent u = none ∧
      S.F.forest.rootOf u ≠ S.F.forest.rootOf v ∧ ℓ ≤ ℓ + δ
  · rw [S.link_F_labels_of_valid hcond] at hp
    by_cases hxu : x = u
    · subst hxu; simp only [↓reduceIte, Finset.mem_singleton] at hp; rw [hp]
    · simp only [hxu, ↓reduceIte] at hp; exact huni.2 x p hp
  · rw [S.link_eq_self_of_not_valid hcond] at hp; exact huni.2 x p hp

theorem isUniformLatency_cut {S : DynamicLatencyForestState V} {δ : ℤ}
    (huni : IsUniformLatency S.F δ) (u : V) :
    IsUniformLatency (S.cut u).F δ := by
  rw [isUniformLatency_iff] at huni ⊢
  refine ⟨huni.1, fun x p hp => ?_⟩
  by_cases hne : S.F.forest.parent u ≠ none
  · rw [S.cut_F_labels_of_ne hne] at hp
    by_cases hxu : x = u
    · subst hxu; simp at hp
    · simp only [hxu, ↓reduceIte] at hp; exact huni.2 x p hp
  · rw [S.cut_eq_self_of_eq_none (not_ne_iff.mp hne)] at hp; exact huni.2 x p hp

theorem isUniformLatency_delSingleton {S : DynamicLatencyForestState V} {δ : ℤ}
    (huni : IsUniformLatency S.F δ) (u : V) :
    IsUniformLatency (S.delSingleton u).F δ := by
  rw [isUniformLatency_iff] at huni ⊢
  refine ⟨huni.1, fun v p hp => ?_⟩
  rw [S.delSingleton_F_labels u] at hp
  exact huni.2 v p hp

/-- Pure abstract transition function on `UniformLatencyForestState V δ`. -/
@[expose] noncomputable def uniformLatencyStep (δ : ℤ) (U : UniformLatencyForestState V δ) :
    (o : UniformLatencyForestOp V) → UniformLatencyForestState V δ × o.Result
  | .eaQuery u v t => (U, latEA U.state.F u v t)
  | .ldQuery u v t => (U, latLD U.state.F u v t)
  | .reachQuery u v t_d t_a =>
    (U, @decide (LatencyTemporalReachable U.state.F u v t_d t_a) (Classical.propDecidable _))
  | .addSingleton u => (⟨U.state.addSingleton u, isUniformLatency_addSingleton U.uniform u⟩, ())
  | .delSingleton u => (⟨U.state.delSingleton u, isUniformLatency_delSingleton U.uniform u⟩, ())
  | .addLabel u ℓ => (⟨U.state.addLabel u ℓ (ℓ + δ), isUniformLatency_addLabel U.uniform u ℓ⟩, ())
  | .delLabel u ℓ => (⟨U.state.delLabel u ℓ (ℓ + δ), isUniformLatency_delLabel U.uniform u ℓ⟩, ())
  | .link u v ℓ => (⟨U.state.link u v ℓ (ℓ + δ), isUniformLatency_link U.uniform u v ℓ⟩, ())
  | .cut u => (⟨U.state.cut u, isUniformLatency_cut U.uniform u⟩, ())

/-- Full dynamic admissibility precondition for `uniformLatencySpec V δ`. -/
@[expose] def uniformLatencyValid (δ : ℤ) (U : UniformLatencyForestState V δ) :
    UniformLatencyForestOp V → Prop
  | .eaQuery _ _ _ => True
  | .ldQuery _ _ _ => True
  | .reachQuery _ _ _ _ => True
  | .addSingleton u => u ∉ U.state.F.forest.verts
  | .delSingleton u =>
    u ∈ U.state.F.forest.verts ∧ U.state.F.forest.parent u = none ∧
      ∀ x, U.state.F.forest.parent x ≠ some u
  | .addLabel u ℓ => U.state.F.forest.parent u ≠ none ∧ (ℓ, ℓ + δ) ∉ U.state.F.labels u
  | .delLabel u ℓ =>
    U.state.F.forest.parent u ≠ none ∧ (ℓ, ℓ + δ) ∈ U.state.F.labels u ∧
      ((U.state.F.labels u).erase (ℓ, ℓ + δ)).Nonempty
  | .link u v _ =>
    u ∈ U.state.F.forest.verts ∧ v ∈ U.state.F.forest.verts ∧
      U.state.F.forest.parent u = none ∧ U.state.F.forest.rootOf u ≠ U.state.F.forest.rootOf v
  | .cut u => U.state.F.forest.parent u ≠ none ∧ (U.state.F.labels u).card = 1

end UniformLatencyMain

/-- Fully dynamic uniform-latency `StateTransitionSpec` (`cor:uniform_latencies`). -/
noncomputable abbrev uniformLatencySpec (V : Type) [LinearOrder V] (δ : ℤ) :
    StateTransitionSpec.{0, 0, 0} :=
  StateTransitionSpec.ofFn (State := UniformLatencyForestState V δ) (Op := UniformLatencyForestOp V)
    (Result := UniformLatencyForestOp.Result) (uniformLatencyStep δ) (uniformLatencyValid δ)

section UniformLatencyMain

variable {V : Type} [LinearOrder V]

/-- Worst-case upper operation charge for Corollary 1:
- EA and LD queries: `25 * logBound L * logBound M = O(log L · log M)`
- Reachability queries: `15 * logBound M = O(log M)`
- All fully dynamic updates (`addSingleton`, `delSingleton`, `addLabel`, `delLabel`, `link`,
  `cut`): `210 * logBound M = O(log M)` worst-case. -/
@[expose] def uniformLatencyUpperCharge (δ : ℤ) (U : UniformLatencyForestState V δ) :
    UniformLatencyForestOp V → ℕ
  | .eaQuery _ _ _ => 25 * logBound U.state.maxEdgeLabels * logBound U.state.totalLabels
  | .ldQuery _ _ _ => 25 * logBound U.state.maxEdgeLabels * logBound U.state.totalLabels
  | .reachQuery _ _ _ _ => 15 * logBound U.state.totalLabels
  | .addSingleton _ => 1
  | .delSingleton _ => 1
  | .addLabel _ _ => 210 * logBound U.state.totalLabels
  | .delLabel _ _ => 210 * logBound U.state.totalLabels
  | .link _ _ _ => 210 * logBound U.state.totalLabels
  | .cut _ => 210 * logBound U.state.totalLabels

/-- Abstract state extraction for `uniformLatencyRefinement`. -/
noncomputable def uniformLatencyAbs (δ : ℤ) (hδ : 0 ≤ δ) (e : (latencyForestLowerSpec V).State) :
    UniformLatencyForestState V δ :=
  @dite _ (IsUniformLatency (latencyForestAbs e).F δ) (Classical.propDecidable _)
    (fun h => ⟨latencyForestAbs e, h⟩)
    (fun _ => UniformLatencyForestState.empty δ hδ)

/-- Lower-state invariant for `uniformLatencyRefinement`. -/
@[expose] def uniformLatencyInv (δ : ℤ) (e : (latencyForestLowerSpec V).State) : Prop :=
  latencyForestInv e ∧ IsUniformLatency (latencyForestAbs e).F δ

end UniformLatencyMain

/-- Methods implementing `uniformLatencySpec V δ` via `latencyForestOpClient V`. -/
@[expose] noncomputable def uniformLatencyMethods (V : Type) [LinearOrder V] (δ : ℤ) :
    Methods (uniformLatencySpec V δ) (latencyForestLowerSpec V)
  | .eaQuery u v t => latencyForestOpClient V (.eaQuery u v t)
  | .ldQuery u v t => latencyForestOpClient V (.ldQuery u v t)
  | .reachQuery u v t_d t_a => latencyForestOpClient V (.reachQuery u v t_d t_a)
  | .addSingleton u => latencyForestOpClient V (.addSingleton u)
  | .delSingleton u => latencyForestOpClient V (.delSingleton u)
  | .addLabel u ℓ => latencyForestOpClient V (.addLabel u ℓ (ℓ + δ))
  | .delLabel u ℓ => latencyForestOpClient V (.delLabel u ℓ (ℓ + δ))
  | .link u v ℓ => latencyForestOpClient V (.link u v ℓ (ℓ + δ))
  | .cut u => latencyForestOpClient V (.cut u)

section UniformLatencyMain

variable {V : Type} [LinearOrder V]

private theorem uniformLatency_step_all {δ : ℤ} (hδ : 0 ≤ δ)
    {e : (latencyForestLowerSpec V).State} (o : UniformLatencyForestOp V)
    (hi : uniformLatencyInv δ e)
    (hv : (uniformLatencySpec V δ).valid (uniformLatencyAbs δ hδ e) o) :
    (latencyForestLowerSpec V).ValidHistory e
      ((latencyForestLowerSpec V).clientHistory e (uniformLatencyMethods V δ o)) ∧
    (uniformLatencySpec V δ).stepFn (uniformLatencyAbs δ hδ e) o =
      (uniformLatencyAbs δ hδ
          ((latencyForestLowerSpec V).clientState e (uniformLatencyMethods V δ o)),
        (latencyForestLowerSpec V).clientResult e (uniformLatencyMethods V δ o)) ∧
    uniformLatencyInv δ
      ((latencyForestLowerSpec V).clientState e (uniformLatencyMethods V δ o)) ∧
    (latencyForestLowerSpec V).totalCost (latencyForestLowerCharge V) e
      ((latencyForestLowerSpec V).clientHistory e (uniformLatencyMethods V δ o)) ≤
      uniformLatencyUpperCharge δ (uniformLatencyAbs δ hδ e) o := by
  have hU_eq : uniformLatencyAbs δ hδ e = ⟨latencyForestAbs e, hi.2⟩ := by
    unfold uniformLatencyAbs
    rw [lf_dite_true_eq hi.2]
  let S := latencyForestAbs e
  have huni : IsUniformLatency S.F δ := hi.2
  have huni_neg : IsUniformLatency S.F.neg δ := isUniformLatency_neg huni
  have h1M := one_le_logBound S.totalLabels
  have hM1 := logBound_add_one_le S.totalLabels
  rw [hU_eq] at hv ⊢
  have finish : ∀ (S' : DynamicLatencyForestState V) (huni' : IsUniformLatency S'.F δ)
      (r_exp : o.Result),
      (uniformLatencyStep δ ⟨S, huni⟩ o = (⟨S', huni'⟩, r_exp)) →
      StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
        (uniformLatencyMethods V δ o)
        (fun a e' => a = r_exp ∧ latencyForestCoupled S' e')
        (fun _ => uniformLatencyUpperCharge δ ⟨S, huni⟩ o) →
      (latencyForestLowerSpec V).ValidHistory e
        ((latencyForestLowerSpec V).clientHistory e (uniformLatencyMethods V δ o)) ∧
      (uniformLatencySpec V δ).stepFn ⟨S, huni⟩ o =
        (uniformLatencyAbs δ hδ
            ((latencyForestLowerSpec V).clientState e (uniformLatencyMethods V δ o)),
          (latencyForestLowerSpec V).clientResult e (uniformLatencyMethods V δ o)) ∧
      uniformLatencyInv δ
        ((latencyForestLowerSpec V).clientState e (uniformLatencyMethods V δ o)) ∧
      (latencyForestLowerSpec V).totalCost (latencyForestLowerCharge V) e
        ((latencyForestLowerSpec V).clientHistory e (uniformLatencyMethods V δ o)) ≤
        uniformLatencyUpperCharge δ ⟨S, huni⟩ o := by
    intro S' huni' r_exp hst hch
    rw [StateTransitionSpec.costHoare_iff_ofFn, StateTransitionSpec.hoare_iff_ofFn] at hch
    obtain ⟨hvh, ha, hc'⟩ := hch.1 e hi.1
    have habs' := latencyForestAbs_of_coupled hc'
    have huni_st : IsUniformLatency
        (latencyForestAbs
          ((latencyForestLowerSpec V).clientState e (uniformLatencyMethods V δ o))).F δ := by
      rw [habs']; exact huni'
    have hU' : uniformLatencyAbs δ hδ
        ((latencyForestLowerSpec V).clientState e (uniformLatencyMethods V δ o)) = ⟨S', huni'⟩ := by
      unfold uniformLatencyAbs
      rw [lf_dite_true_eq huni_st]
      exact UniformLatencyForestState.ext habs'
    refine ⟨hvh, ?_, ⟨by rw [latencyForestInv_iff, habs']; exact hc', huni_st⟩, hch.2 e hi.1⟩
    change uniformLatencyStep δ ⟨S, huni⟩ o = _
    rw [hst]
    exact Prod.ext hU'.symm ha.symm
  cases o with
  | eaQuery u v t => exact finish S huni _ rfl (lf_eaQuery_costHoare S u v t)
  | ldQuery u v t => exact finish S huni _ rfl (lf_ldQuery_costHoare S u v t)
  | reachQuery u v t_d t_a => exact finish S huni _ rfl (lfReachQuery_spec S u v t_d t_a)
  | addSingleton u =>
    exact finish (S.addSingleton u) (isUniformLatency_addSingleton huni u) () rfl
      ((lf_addSingleton_costHoare S hv).1.consequence
        (fun _ h => h) (fun _ _ h => ⟨rfl, h⟩) (fun _ _ => le_rfl))
  | delSingleton u =>
    exact finish (S.delSingleton u) (isUniformLatency_delSingleton huni u) () rfl
      ((lf_delSingleton_costHoare S hv.1 hv.2.1 hv.2.2).1.consequence
        (fun _ h => h) (fun _ _ h => ⟨rfl, h⟩) (fun _ _ => le_rfl))
  | addLabel u ℓ =>
    obtain ⟨hne, hnot⟩ := hv
    cases hp : S.F.forest.parent u with
    | none => exact (hne hp).elim
    | some v =>
      let gv := S.F.forest.parent v
      have hvalid : ℓ ≤ ℓ + δ := by omega
      have hcond : S.F.forest.parent u ≠ none ∧ ℓ ≤ ℓ + δ := ⟨hne, hvalid⟩
      have hfor : (S.addLabel u ℓ (ℓ + δ)).F.forest = S.F.forest :=
        S.addLabel_F_forest_of_valid hcond
      have hneg_arr : -(ℓ + δ) + δ = -ℓ := by omega
      have hnot_neg : (-(ℓ + δ), -(ℓ + δ) + δ) ∉ S.neg.F.labels u := by
        rw [hneg_arr]; intro hmem; rcases Finset.mem_image.mp hmem with ⟨⟨a, b⟩, hab, heq⟩
        have h1 : a = ℓ := neg_injective (Prod.mk.inj heq).2
        have h2 : b = ℓ + δ := neg_injective (Prod.mk.inj heq).1
        subst h1; subst h2; exact hnot hab
      have hch : StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
          (uniformLatencyMethods V δ (.addLabel u ℓ))
          (fun _ e' => () = () ∧ latencyForestCoupled (S.addLabel u ℓ (ℓ + δ)) e')
          (fun _ => 210 * logBound S.totalLabels) := by
        dsimp only [uniformLatencyMethods]
        rw [latencyForestOpClient_addLabel]
        have hs3 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
            (latencyForestCoupled S)
            (lfLiftC1 (latCopyInsertNode u v gv ℓ (ℓ + δ)))
            (fun _ e' => e'.1.1 = S.F.forest.verts ∧ e'.1.2 = nonIsolatedForest S.F.forest ∧
              latCopyInv (S.addLabel u ℓ (ℓ + δ)).F e'.2.1 ∧ latCopyInv S.F.neg e'.2.2)
            (fun _ => 47 * logBound (S.totalLabels + 1)) :=
          (lfLiftC1_costHoare (latCopyAddLabel_uniform_spec S huni hp rfl hnot)
            (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
              latCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
            (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
            (fun _ _ ⟨h3', h1, h2, h4⟩ => ⟨h1, h2, h3', h4⟩) (fun _ _ => le_rfl)
        have hs4 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
            (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
              latCopyInv (S.addLabel u ℓ (ℓ + δ)).F e.2.1 ∧ latCopyInv S.F.neg e.2.2)
            (lfLiftC2 (latCopyInsertNode u v gv (-(ℓ + δ)) (-ℓ)))
            (fun _ e' => True ∧ latencyForestCoupled (S.addLabel u ℓ (ℓ + δ)) e')
            (fun _ => 47 * logBound (S.totalLabels + 1)) := by
          have hraw := latCopyAddLabel_uniform_spec S.neg huni_neg hp rfl hnot_neg
          rw [hneg_arr, ← S.neg_addLabel u ℓ (ℓ + δ), S.totalLabels_neg] at hraw
          exact (lfLiftC2_costHoare hraw
            (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
              latCopyInv (S.addLabel u ℓ (ℓ + δ)).F e.2.1) (fun _ _ h => h)).consequence
            (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
            (fun _ _ ⟨h4', h1, h2, h3⟩ => ⟨trivial, hfor.symm ▸ h1, hfor.symm ▸ h2, h3, h4'⟩)
            (fun _ _ => le_rfl)
        exact (lf_parent_grandparent_bind S hp
          (fun v' gv' => (lfLiftC1 (latCopyInsertNode u v' gv' ℓ (ℓ + δ))).bind fun _ =>
            lfLiftC2 (latCopyInsertNode u v' gv' (-(ℓ + δ)) (-ℓ)))
          (94 * logBound (S.totalLabels + 1))
          (costHoare_seq hs3 hs4 (fun _ _ _ _ => by omega))).consequence
          (fun _ h => h) (fun _ _ h => ⟨rfl, h.2⟩) (fun _ _ => by omega)
      exact finish (S.addLabel u ℓ (ℓ + δ)) (isUniformLatency_addLabel huni u ℓ) () rfl hch
  | delLabel u ℓ =>
    obtain ⟨hne, hmem, hne_e⟩ := hv
    cases hp : S.F.forest.parent u with
    | none => exact (hne hp).elim
    | some v =>
      let gv := S.F.forest.parent v
      have hcond : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase (ℓ, ℓ + δ)).Nonempty :=
        ⟨hne, hne_e⟩
      have hfor : (S.delLabel u ℓ (ℓ + δ)).F.forest = S.F.forest :=
        S.delLabel_F_forest_of_valid hcond
      have hneg_arr : -(ℓ + δ) + δ = -ℓ := by omega
      have hmem_neg : (-(ℓ + δ), -(ℓ + δ) + δ) ∈ S.neg.F.labels u := by
        rw [hneg_arr]; exact Finset.mem_image.mpr ⟨(ℓ, ℓ + δ), hmem, rfl⟩
      have hne_neg : ((S.neg.F.labels u).erase (-(ℓ + δ), -(ℓ + δ) + δ)).Nonempty := by
        rw [hneg_arr]
        obtain ⟨⟨a, b⟩, hab⟩ := hne_e
        obtain ⟨hneq, hm⟩ := Finset.mem_erase.mp hab
        refine ⟨(-b, -a), Finset.mem_erase.mpr ⟨fun heq => hneq ?_,
          Finset.mem_image.mpr ⟨(a, b), hm, rfl⟩⟩⟩
        exact Prod.ext (neg_injective (Prod.mk.inj heq).2) (neg_injective (Prod.mk.inj heq).1)
      have hch : StateTransitionSpec.CostHoare (latencyForestLowerCharge V) (latencyForestCoupled S)
          (uniformLatencyMethods V δ (.delLabel u ℓ))
          (fun _ e' => () = () ∧ latencyForestCoupled (S.delLabel u ℓ (ℓ + δ)) e')
          (fun _ => 210 * logBound S.totalLabels) := by
        dsimp only [uniformLatencyMethods]
        rw [latencyForestOpClient_delLabel]
        have hs3 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
            (latencyForestCoupled S)
            (lfLiftC1 (latCopyRemoveNode u v gv ℓ (ℓ + δ)))
            (fun _ e' => e'.1.1 = S.F.forest.verts ∧ e'.1.2 = nonIsolatedForest S.F.forest ∧
              latCopyInv (S.delLabel u ℓ (ℓ + δ)).F e'.2.1 ∧ latCopyInv S.F.neg e'.2.2)
            (fun _ => 52 * logBound S.totalLabels) :=
          (lfLiftC1_costHoare (latCopyDelLabel_uniform_spec S huni hp rfl hmem hne_e)
            (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
              latCopyInv S.F.neg e.2.2) (fun _ _ h => h)).consequence
            (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h3, h1, h2, h4⟩)
            (fun _ _ ⟨h3', h1, h2, h4⟩ => ⟨h1, h2, h3', h4⟩) (fun _ _ => le_rfl)
        have hs4 : StateTransitionSpec.CostHoare (latencyForestLowerCharge V)
            (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
              latCopyInv (S.delLabel u ℓ (ℓ + δ)).F e.2.1 ∧ latCopyInv S.F.neg e.2.2)
            (lfLiftC2 (latCopyRemoveNode u v gv (-(ℓ + δ)) (-ℓ)))
            (fun _ e' => True ∧ latencyForestCoupled (S.delLabel u ℓ (ℓ + δ)) e')
            (fun _ => 52 * logBound S.totalLabels) := by
          have hraw := latCopyDelLabel_uniform_spec S.neg huni_neg hp rfl hmem_neg hne_neg
          rw [hneg_arr, ← S.neg_delLabel u ℓ (ℓ + δ), S.totalLabels_neg] at hraw
          exact (lfLiftC2_costHoare hraw
            (fun e => e.1.1 = S.F.forest.verts ∧ e.1.2 = nonIsolatedForest S.F.forest ∧
              latCopyInv (S.delLabel u ℓ (ℓ + δ)).F e.2.1) (fun _ _ h => h)).consequence
            (fun _ ⟨h1, h2, h3, h4⟩ => ⟨h4, h1, h2, h3⟩)
            (fun _ _ ⟨h4', h1, h2, h3⟩ => ⟨trivial, hfor.symm ▸ h1, hfor.symm ▸ h2, h3, h4'⟩)
            (fun _ _ => le_rfl)
        exact (lf_parent_grandparent_bind S hp
          (fun v' gv' => (lfLiftC1 (latCopyRemoveNode u v' gv' ℓ (ℓ + δ))).bind fun _ =>
            lfLiftC2 (latCopyRemoveNode u v' gv' (-(ℓ + δ)) (-ℓ)))
          (104 * logBound S.totalLabels)
          (costHoare_seq hs3 hs4 (fun _ _ _ _ => by omega))).consequence
          (fun _ h => h) (fun _ _ h => ⟨rfl, h.2⟩) (fun _ _ => by omega)
      exact finish (S.delLabel u ℓ (ℓ + δ)) (isUniformLatency_delLabel huni u ℓ) () rfl hch
  | link u v ℓ =>
    obtain ⟨hch, _, _⟩ := lf_link_step S (ℓ := ℓ) (α := ℓ + δ) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
      (by omega)
    exact finish (S.link u v ℓ (ℓ + δ)) (isUniformLatency_link huni u v ℓ) () rfl
      (hch.consequence (fun _ h => h) (fun _ _ h => ⟨rfl, h⟩)
        (fun _ _ => by dsimp only [uniformLatencyUpperCharge]; omega))
  | cut u =>
    obtain ⟨hch, _, _⟩ := lf_cut_step S hv.1 hv.2
    exact finish (S.cut u) (isUniformLatency_cut huni u) () rfl
      (hch.consequence (fun _ h => h) (fun _ _ h => ⟨rfl, h⟩)
        (fun _ _ => by dsimp only [uniformLatencyUpperCharge]; omega))

end UniformLatencyMain

/-- Verified fully dynamic uniform-latency `Cslib.DataStructure.Refinement`
(`\label{cor:uniform_latencies}`, `main.tex:604-607`). -/
noncomputable def uniformLatencyRefinement (V : Type) [LinearOrder V] (δ : ℤ) (hδ : 0 ≤ δ) :
    Refinement (uniformLatencySpec V δ) (latencyForestLowerSpec V) :=
  Refinement.ofFn (uniformLatencyMethods V δ) (uniformLatencyInv δ) (uniformLatencyAbs δ hδ)
    (fun o hi hv => (uniformLatency_step_all hδ o hi hv).1)
    (fun o hi hv => ⟨(uniformLatency_step_all hδ o hi hv).2.1,
      (uniformLatency_step_all hδ o hi hv).2.2.1⟩)

/-- Worst-case `Module.ChargeBound` for `uniformLatencyRefinement V δ hδ`. -/
theorem uniformLatency_chargeBound (V : Type) [LinearOrder V] (δ : ℤ) (hδ : 0 ≤ δ) :
    (uniformLatencyRefinement V δ hδ).toModule.ChargeBound
      (latencyForestLowerCharge V) (uniformLatencyUpperCharge δ) :=
  (Refinement.Amortized.ofFn (M := uniformLatencyRefinement V δ hδ)
    (lower := latencyForestLowerCharge V) (upper := uniformLatencyUpperCharge δ)
    (potential := fun _ => 0) fun o hi hv => by
      dsimp only [uniformLatencyRefinement, Refinement.ofFn] at hi hv ⊢
      simpa using (uniformLatency_step_all hδ o hi hv).2.2.2).chargeBound

/-- **Corollary 1 (`\label{cor:uniform_latencies}`, `main.tex:604-607`)**:
When all edge labels share a uniform latency `δ ≥ 0` (`α = ℓ + δ`), `buildLatencyForest`
constructs a linear-space (`≤ n + 12M`) data structure in
`O(n + M (log L + log B_max)) ≤ O(n + M log M)` time (`O(n + M log L)` when `B_max ≤ L`)
supporting ALL fully dynamic updates (`addSingleton`, `delSingleton`, `addLabel`, `delLabel`,
`link`, `cut`) and reachability queries in **worst-case** `O(log M)` time and EA/LD queries in
**worst-case** `O(log L · log M)` time, realized on `latencyForestLowerImpl V` as a
`Cslib.DataStructure.Bound`. -/
theorem cor_uniform_latencies (V : Type) [LinearOrder V] (δ : ℤ) (hδ : 0 ≤ δ) :
    (∀ U : UniformLatencyForestState V δ,
      (uniformLatencyRefinement V δ hδ).toModule.rep U (buildLatencyForest U.state) ∧
      latencyForestSpace V (buildLatencyForest U.state) ≤
        U.state.F.forest.verts.card + 12 * U.state.totalLabels ∧
      buildLatencyForestCost U.state ≤
        3 * U.state.F.forest.verts.card +
        8 * U.state.totalLabels *
          (Nat.log 2 (U.state.maxEdgeLabels + 1) + Nat.log 2 (U.state.maxBlockSize + 1) + 1)) ∧
    (∀ e, uniformLatencyInv δ e →
      latencyForestSpace V e ≤
        (uniformLatencyAbs δ hδ e).state.F.forest.verts.card +
        12 * (uniformLatencyAbs δ hδ e).state.totalLabels) ∧
    (uniformLatencyRefinement V δ hδ).toModule.ChargeBound
      (latencyForestLowerCharge V) (uniformLatencyUpperCharge δ) ∧
    Bound ((uniformLatencyRefinement V δ hδ).toModule.realize (latencyForestLowerImpl V))
      (total id) (uniformLatencyUpperCharge δ) := by
  refine ⟨fun U => ?_, fun e hi => ?_, uniformLatency_chargeBound V δ hδ,
    Cslib.DataStructure.Module.ChargeBound.realize (uniformLatency_chargeBound V δ hδ)
      (R := latencyForestLowerImpl V) (latencyForestLowerImpl_bound V)⟩
  · obtain ⟨hinv, habs, hspace, hcost, _, _⟩ := buildLatencyForest_spec U.state
    have huni' : IsUniformLatency (latencyForestAbs (buildLatencyForest U.state)).F δ := by
      rw [habs]; exact U.uniform
    have habsU : uniformLatencyAbs δ hδ (buildLatencyForest U.state) = U := by
      unfold uniformLatencyAbs
      rw [lf_dite_true_eq huni']
      exact UniformLatencyForestState.ext habs
    exact ⟨⟨⟨hinv, huni'⟩, habsU⟩, hspace, hcost⟩
  · have hU : uniformLatencyAbs δ hδ e = ⟨latencyForestAbs e, hi.2⟩ := by
      unfold uniformLatencyAbs
      rw [lf_dite_true_eq hi.2]
    rw [hU]
    exact latencyForestSpace_le_of_coupled hi.1

end Papers.arxiv_2409_18750
