module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Influential Billboard Slot Selection under Zonal Influence Constraint", arXiv:2404.12913,
   https://arxiv.org/abs/2404.12913. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Basic.Real.Basic
public import TauCeti.Order.Lattice.Submodular
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Influential Billboard Slot Selection under Zonal Influence Constraint

Formalizes Section 2 (`Sec:BPD`, `main.tex:64-90`) of Dildar Ali, Suman Banerjee, and Yamuna
Prasad, *Influential Billboard Slot Selection under Zonal Influence Constraint*
(`arXiv:2404.12913`):

* Definition 1 (`BillboardSlot`, `slotStartTime`, `billboardSlotSet`, `card_billboardSlotSet`):
  billboard slots `(bs_i, [t, t + Δ])` and the slot-count identity `m * (T / Δ)`.
* Definition 2 (`BillboardInfluenceModel`, `BillboardInfluenceModel.influence`): expected
  trajectory influence
  `I(S) = ∑_{u ∈ U} (1 - ∏_{s ∈ S} (1 - Pr(s, u)))`, proved nonnegative, bounded, monotone,
  submodular (in both `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and
  `TauCeti.IsSubmodular`), and subadditive.
* Definition 3 (`ZonalBillboardProblem`, `ZonalBillboardProblem.zonalInfluence`,
  `ZonalBillboardProblem.SatisfiesZonalConstraint`, `ZonalBillboardProblem.IsFeasible`,
  `ZonalBillboardProblem.optInfluence`): zonal influence constraints, budget
  feasibility, optimal influence, general zonal subadditivity `I(S) ≤ ∑_z I(S ∩ BS_z)`, exact
  zonal additivity under zone-disjoint trajectory influences, and a concrete counterexample
  showing strict inequality when trajectories cross zones.
-/

public section

namespace Papers.arxiv_2404_12913

open Finset BigOperators

/-! ### Definition 1: Billboard Slots (`main.tex:66-69`) -/

/-- A digital billboard slot `(bs_i, [t, t + Δ])` (Definition 1, `main.tex:66-68`). -/
@[ext]
structure BillboardSlot (Billboard : Type*) where
  /-- The billboard `bs_i ∈ B` hosting this slot. -/
  billboard : Billboard
  /-- The start time `t` of the slot interval `[t, t + Δ]`. -/
  startTime : ℕ
  /-- The fixed slot duration `Δ`. -/
  duration : ℕ
  deriving DecidableEq, Repr

/-- The `k`-th slot start time in `{T₁, T₁ + Δ + 1, T₁ + 2Δ + 1, ..., T₂ - Δ + 1}`
(`main.tex:67`): `T₁` for `k = 0` and `T₁ + k * Δ + 1` for `k ≥ 1`. -/
@[expose]
def slotStartTime (T₁ Δ k : ℕ) : ℕ :=
  if k = 0 then T₁ else T₁ + k * Δ + 1

/-- For positive slot duration `Δ`, the slot start-time map `slotStartTime T₁ Δ` is injective. -/
theorem slotStartTime_injective {T₁ Δ : ℕ} (hΔ : 0 < Δ) :
    Function.Injective (slotStartTime T₁ Δ) := by
  intro j k h
  unfold slotStartTime at h
  split_ifs at h with hj hk hk
  · exact hj.trans hk.symm
  · omega
  · omega
  · have hmul : j * Δ = k * Δ := by omega
    exact Nat.eq_of_mul_eq_mul_right hΔ hmul

/-- When `Δ ∣ (T₂ - T₁)` and at least two slots fit (`2 * Δ ≤ T₂ - T₁`), the last slot start time
equals `T₂ - Δ + 1`, matching `main.tex:67`. -/
theorem slotStartTime_last {T₁ T₂ Δ : ℕ} (hΔ : 0 < Δ) (hdvd : Δ ∣ T₂ - T₁)
    (hspan : 2 * Δ ≤ T₂ - T₁) :
    slotStartTime T₁ Δ ((T₂ - T₁) / Δ - 1) = T₂ - Δ + 1 := by
  have hq : 2 ≤ (T₂ - T₁) / Δ := (Nat.le_div_iff_mul_le hΔ).2 hspan
  have hne : (T₂ - T₁) / Δ - 1 ≠ 0 := by omega
  have hmul : (T₂ - T₁) / Δ * Δ = T₂ - T₁ := Nat.div_mul_cancel hdvd
  have hsub : ((T₂ - T₁) / Δ - 1) * Δ = T₂ - T₁ - Δ := by
    rw [Nat.sub_mul, one_mul, hmul]
  rw [slotStartTime, ite_eq_right hne, hsub]
  omega

/-- The finite set of all billboard slots for billboards `B`, operational horizon `[T₁, T₂]`,
and slot duration `Δ` (`main.tex:66-69`). -/
def billboardSlotSet {Billboard : Type*} [DecidableEq Billboard]
    (B : Finset Billboard) (T₁ T₂ Δ : ℕ) : Finset (BillboardSlot Billboard) :=
  (B ×ˢ Finset.range ((T₂ - T₁) / Δ)).image fun p ↦
    ⟨p.1, slotStartTime T₁ Δ p.2, Δ⟩

/-- **Slot count observation (`main.tex:69`)**: for `m` billboards operated over `T = T₂ - T₁`
with positive slot duration `Δ`, the number of billboard slots is `m * (T / Δ)`. -/
theorem card_billboardSlotSet {Billboard : Type*} [DecidableEq Billboard]
    (B : Finset Billboard) {T₁ T₂ Δ : ℕ} (hΔ : 0 < Δ) :
    (billboardSlotSet B T₁ T₂ Δ).card = B.card * ((T₂ - T₁) / Δ) := by
  unfold billboardSlotSet
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_product, Finset.card_range]
  · intro p q h
    have hb : p.1 = q.1 := congrArg BillboardSlot.billboard h
    have ht : slotStartTime T₁ Δ p.2 = slotStartTime T₁ Δ q.2 :=
      congrArg BillboardSlot.startTime h
    exact Prod.ext hb (slotStartTime_injective hΔ ht)

/-! ### Definition 2: Influence of Billboard Slots (`main.tex:70-76`) -/

/-- A trajectory–billboard influence model storing probabilities `Pr(bs_i, u_j) ∈ [0, 1]`
(Definition 2, `main.tex:70-76`). -/
@[ext]
structure BillboardInfluenceModel (Slot Traj : Type*) [Fintype Traj] where
  /-- Probability `Pr(s, u) ∈ [0, 1]` that billboard slot `s` influences trajectory `u`. -/
  prob : Slot → Traj → ℝ
  /-- Every influence probability is nonnegative. -/
  prob_nonneg : ∀ s u, 0 ≤ prob s u
  /-- Every influence probability is at most `1`. -/
  prob_le_one : ∀ s u, prob s u ≤ 1

namespace BillboardInfluenceModel

variable {Slot Traj : Type*} [Fintype Traj]

/-- Survival probability `∏_{s ∈ S} (1 - Pr(s, u))` that trajectory `u` is not influenced by any
slot in `S`. -/
def uninfluencedProb (M : BillboardInfluenceModel Slot Traj) (S : Finset Slot) (u : Traj) : ℝ :=
  ∏ s ∈ S, (1 - M.prob s u)

/-- Influence contribution `1 - ∏_{s ∈ S} (1 - Pr(s, u))` of slot subset `S` on trajectory `u`. -/
def trajInfluence (M : BillboardInfluenceModel Slot Traj) (S : Finset Slot) (u : Traj) : ℝ :=
  1 - M.uninfluencedProb S u

/-- Total expected influence `I(S) = ∑_{u ∈ U} (1 - ∏_{s ∈ S} (1 - Pr(s, u)))`
(Definition 2, `main.tex:74`). -/
def influence (M : BillboardInfluenceModel Slot Traj) (S : Finset Slot) : ℝ :=
  ∑ u : Traj, M.trajInfluence S u

/-- Expanding total influence as the sum of per-trajectory influences. -/
theorem influence_eq_sum (M : BillboardInfluenceModel Slot Traj) (S : Finset Slot) :
    M.influence S = ∑ u : Traj, M.trajInfluence S u := by
  rfl

/-- Empty-set survival probability equals `1`. -/
@[simp]
theorem uninfluencedProb_empty (M : BillboardInfluenceModel Slot Traj) (u : Traj) :
    M.uninfluencedProb ∅ u = 1 := by
  simp [uninfluencedProb]

/-- Single-slot survival probability equals `1 - Pr(s, u)`. -/
@[simp]
theorem uninfluencedProb_singleton (M : BillboardInfluenceModel Slot Traj) (s : Slot) (u : Traj) :
    M.uninfluencedProb {s} u = 1 - M.prob s u := by
  simp [uninfluencedProb]

/-- Survival probability of inserting a fresh slot `x ∉ S`. -/
theorem uninfluencedProb_insert [DecidableEq Slot] (M : BillboardInfluenceModel Slot Traj)
    {S : Finset Slot} {x : Slot} (hx : x ∉ S) (u : Traj) :
    M.uninfluencedProb (insert x S) u = (1 - M.prob x u) * M.uninfluencedProb S u := by
  simp [uninfluencedProb, Finset.prod_insert hx]

/-- Survival probability is always nonnegative. -/
theorem uninfluencedProb_nonneg (M : BillboardInfluenceModel Slot Traj)
    (S : Finset Slot) (u : Traj) :
    0 ≤ M.uninfluencedProb S u :=
  Finset.prod_nonneg fun s _ ↦ sub_nonneg.2 (M.prob_le_one s u)

/-- Survival probability is at most `1`. -/
theorem uninfluencedProb_le_one (M : BillboardInfluenceModel Slot Traj)
    (S : Finset Slot) (u : Traj) :
    M.uninfluencedProb S u ≤ 1 := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert x T hx ih =>
    rw [M.uninfluencedProb_insert hx]
    calc
      (1 - M.prob x u) * M.uninfluencedProb T u
        ≤ 1 * M.uninfluencedProb T u :=
          mul_le_mul_of_nonneg_right (sub_le_self 1 (M.prob_nonneg x u))
            (M.uninfluencedProb_nonneg T u)
      _ = M.uninfluencedProb T u := one_mul _
      _ ≤ 1 := ih

/-- Survival probability is antitone in the slot subset `S`. -/
theorem uninfluencedProb_antitone (M : BillboardInfluenceModel Slot Traj) :
    Antitone (fun S : Finset Slot ↦ fun u ↦ M.uninfluencedProb S u) := by
  classical
  intro A B hAB u
  dsimp only
  have hsplit : M.uninfluencedProb B u =
      M.uninfluencedProb A u * M.uninfluencedProb (B \ A) u := by
    unfold uninfluencedProb
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hAB]
  rw [hsplit]
  exact mul_le_of_le_one_right (M.uninfluencedProb_nonneg A u) (M.uninfluencedProb_le_one (B \ A) u)

/-- Empty-set trajectory influence equals `0`. -/
@[simp]
theorem trajInfluence_empty (M : BillboardInfluenceModel Slot Traj) (u : Traj) :
    M.trajInfluence ∅ u = 0 := by
  simp [trajInfluence]

/-- Single-slot trajectory influence equals `Pr(s, u)`. -/
@[simp]
theorem trajInfluence_singleton (M : BillboardInfluenceModel Slot Traj) (s : Slot) (u : Traj) :
    M.trajInfluence {s} u = M.prob s u := by
  simp [trajInfluence]

/-- Trajectory influence is nonnegative. -/
theorem trajInfluence_nonneg (M : BillboardInfluenceModel Slot Traj)
    (S : Finset Slot) (u : Traj) :
    0 ≤ M.trajInfluence S u :=
  sub_nonneg.2 (M.uninfluencedProb_le_one S u)

/-- Trajectory influence is at most `1`. -/
theorem trajInfluence_le_one (M : BillboardInfluenceModel Slot Traj)
    (S : Finset Slot) (u : Traj) :
    M.trajInfluence S u ≤ 1 :=
  sub_le_self 1 (M.uninfluencedProb_nonneg S u)

/-- Trajectory influence is monotone in the slot subset `S`. -/
theorem trajInfluence_monotone (M : BillboardInfluenceModel Slot Traj) (u : Traj) :
    Monotone (fun S : Finset Slot ↦ M.trajInfluence S u) := by
  intro A B hAB
  exact sub_le_sub_left (M.uninfluencedProb_antitone hAB u) 1

/-- Closed-form marginal gain of adding `x ∉ S` on trajectory `u`. -/
theorem trajInfluence_insert_sub [DecidableEq Slot] (M : BillboardInfluenceModel Slot Traj)
    {S : Finset Slot} {x : Slot} (hx : x ∉ S) (u : Traj) :
    M.trajInfluence (insert x S) u - M.trajInfluence S u =
      M.prob x u * M.uninfluencedProb S u := by
  unfold trajInfluence
  rw [M.uninfluencedProb_insert hx]
  ring

/-- Every trajectory influence function is submodular (`Cslib.Algorithms.Lean.Submodular`). -/
theorem trajInfluence_isSubmodular [DecidableEq Slot] (M : BillboardInfluenceModel Slot Traj)
    (u : Traj) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular (fun S : Finset Slot ↦ M.trajInfluence S u) := by
  rw [Cslib.Algorithms.Lean.Submodular.isSubmodular_iff_marginalGain_le]
  intro A B x hAB hxB
  have hxA : x ∉ A := fun h ↦ hxB (hAB h)
  simp only [Cslib.Algorithms.Lean.Submodular.marginalGain]
  rw [M.trajInfluence_insert_sub hxB, M.trajInfluence_insert_sub hxA]
  exact mul_le_mul_of_nonneg_left (M.uninfluencedProb_antitone hAB u) (M.prob_nonneg x u)

/-- Empty-set influence equals `0` (`I(∅) = 0`, `main.tex:77`). -/
@[simp]
theorem influence_empty (M : BillboardInfluenceModel Slot Traj) :
    M.influence ∅ = 0 := by
  simp [influence]

/-- Single-slot influence equals `∑ u, Pr(s, u)`. -/
@[simp]
theorem influence_singleton (M : BillboardInfluenceModel Slot Traj) (s : Slot) :
    M.influence {s} = ∑ u : Traj, M.prob s u := by
  simp [influence]

/-- Influence is nonnegative (`I : 2^{BS} → ℝ₀⁺`, `main.tex:77`). -/
theorem influence_nonneg (M : BillboardInfluenceModel Slot Traj) (S : Finset Slot) :
    0 ≤ M.influence S :=
  Finset.sum_nonneg fun u _ ↦ M.trajInfluence_nonneg S u

/-- Total influence never exceeds the number of trajectories `|U|`. -/
theorem influence_le_card (M : BillboardInfluenceModel Slot Traj) (S : Finset Slot) :
    M.influence S ≤ Fintype.card Traj := by
  calc
    M.influence S = ∑ u : Traj, M.trajInfluence S u := rfl
    _ ≤ ∑ _u : Traj, (1 : ℝ) := Finset.sum_le_sum fun u _ ↦ M.trajInfluence_le_one S u
    _ = Fintype.card Traj := by simp

/-- Influence is monotone with respect to subset inclusion. -/
theorem influence_monotone (M : BillboardInfluenceModel Slot Traj) :
    Monotone M.influence := by
  intro A B hAB
  exact Finset.sum_le_sum fun u _ ↦ M.trajInfluence_monotone u hAB

/-- Monotonicity congruence lemma for `influence`. -/
@[gcongr]
theorem influence_mono (M : BillboardInfluenceModel Slot Traj) {A B : Finset Slot} (hAB : A ⊆ B) :
    M.influence A ≤ M.influence B :=
  M.influence_monotone hAB

/-- Closed-form marginal gain of adding `x ∉ S` to `S`. -/
theorem marginalGain_influence_of_notMem [DecidableEq Slot]
    (M : BillboardInfluenceModel Slot Traj) {S : Finset Slot} {x : Slot} (hx : x ∉ S) :
    Cslib.Algorithms.Lean.Submodular.marginalGain M.influence S x =
      ∑ u : Traj, M.prob x u * M.uninfluencedProb S u := by
  simp only [Cslib.Algorithms.Lean.Submodular.marginalGain, influence, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ M.trajInfluence_insert_sub hx u

/-- **Submodularity of billboard slot influence** in `Cslib.Algorithms.Lean.Submodular`. -/
theorem influence_isSubmodular [DecidableEq Slot] (M : BillboardInfluenceModel Slot Traj) :
    Cslib.Algorithms.Lean.Submodular.IsSubmodular M.influence :=
  Cslib.Algorithms.Lean.Submodular.isSubmodular_sum Finset.univ
    fun u _ ↦ M.trajInfluence_isSubmodular u

/-- **Submodularity of billboard slot influence** in `TauCeti.IsSubmodular`. -/
theorem influence_tauCeti_isSubmodular [DecidableEq Slot] (M : BillboardInfluenceModel Slot Traj) :
    TauCeti.IsSubmodular M.influence := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  exact M.influence_isSubmodular A B

/-- **Subadditivity of billboard slot influence**: `I(A ∪ B) ≤ I(A) + I(B)`. -/
theorem influence_union_le [DecidableEq Slot] (M : BillboardInfluenceModel Slot Traj)
    (A B : Finset Slot) :
    M.influence (A ∪ B) ≤ M.influence A + M.influence B := by
  have hsub := M.influence_isSubmodular A B
  have h0 : 0 ≤ M.influence (A ∩ B) := M.influence_nonneg (A ∩ B)
  linarith

/-- Finite-union subadditivity of billboard slot influence. -/
theorem influence_biUnion_le {ι : Type*} [DecidableEq Slot]
    (M : BillboardInfluenceModel Slot Traj) (s : Finset ι) (f : ι → Finset Slot) :
    M.influence (s.biUnion f) ≤ ∑ i ∈ s, M.influence (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (M.influence_union_le (f a) (t.biUnion f)).trans (add_le_add_right ih _)

/-- If a slot `s` influences trajectory `u` with probability `1`, then any set containing `s`
gives trajectory influence `1` on `u`. -/
theorem trajInfluence_eq_one_of_prob_one (M : BillboardInfluenceModel Slot Traj)
    {S : Finset Slot} {u : Traj} {s : Slot} (hs : s ∈ S) (hp : M.prob s u = 1) :
    M.trajInfluence S u = 1 := by
  unfold trajInfluence uninfluencedProb
  have hprod : ∏ x ∈ S, (1 - M.prob x u) = 0 :=
    Finset.prod_eq_zero hs (by rw [hp, sub_self])
  rw [hprod, sub_zero]

/-- If every slot in `S` has probability `0` on trajectory `u`, then `S` gives trajectory
influence `0` on `u`. -/
theorem trajInfluence_eq_zero_of_prob_zero (M : BillboardInfluenceModel Slot Traj)
    {S : Finset Slot} {u : Traj} (hp : ∀ s ∈ S, M.prob s u = 0) :
    M.trajInfluence S u = 0 := by
  unfold trajInfluence uninfluencedProb
  have hprod : ∏ x ∈ S, (1 - M.prob x u) = 1 :=
    Finset.prod_eq_one fun x hx ↦ by rw [hp x hx, sub_zero]
  rw [hprod, sub_self]

/-- For `{0, 1}`-valued probabilities, `influence S` equals the cardinality of the covered
trajectories. -/
theorem influence_eq_card_covered_of_zero_one (M : BillboardInfluenceModel Slot Traj)
    (h01 : ∀ s u, M.prob s u = 0 ∨ M.prob s u = 1) (S : Finset Slot) :
    M.influence S =
      ((Finset.univ.filter fun u : Traj ↦ ∃ s ∈ S, M.prob s u = 1).card : ℝ) := by
  classical
  unfold influence
  have hterm : ∀ u : Traj, M.trajInfluence S u =
      if ∃ s ∈ S, M.prob s u = 1 then 1 else 0 := by
    intro u
    split_ifs with h
    · obtain ⟨s, hs, hp⟩ := h
      exact M.trajInfluence_eq_one_of_prob_one hs hp
    · push Not at h
      exact M.trajInfluence_eq_zero_of_prob_zero fun s hs ↦
        (h01 s u).resolve_right (h s hs)
  simp_rw [hterm]
  rw [Finset.sum_boole]

/-- For `{0, 1}`-valued probabilities, if `T` is the exact set of trajectories covered by `S`,
then `M.influence S = T.card`. -/
theorem influence_eq_card_of_zero_one (M : BillboardInfluenceModel Slot Traj)
    (h01 : ∀ s u, M.prob s u = 0 ∨ M.prob s u = 1) (S : Finset Slot) (T : Finset Traj)
    (hT : ∀ u : Traj, u ∈ T ↔ ∃ s ∈ S, M.prob s u = 1) :
    M.influence S = (T.card : ℝ) := by
  classical
  rw [M.influence_eq_card_covered_of_zero_one h01 S]
  congr 2
  ext u
  simp [hT u]

end BillboardInfluenceModel

/-! ### Definition 3 & IBSSP Problem Formulation (`main.tex:77-89`) -/

/-- An instance of the **Influential Billboard Slot Selection Problem under Zonal Influence
Constraint (IBSSP)** (Section 2, Definition 3 `\label{ZIC}`, and Problem Statement,
`main.tex:77-89`). -/
@[ext]
structure ZonalBillboardProblem (Slot Traj Zone : Type*)
    [Fintype Slot] [Fintype Traj] [Fintype Zone]
    extends BillboardInfluenceModel Slot Traj where
  /-- Positive integer cost `C(bs_i) ∈ ℤ⁺` of selecting slot `bs_i`. -/
  cost : Slot → ℕ
  /-- Every billboard slot has strictly positive cost (`C : BS → ℤ⁺`, `main.tex:69`). -/
  cost_pos : ∀ s, 0 < cost s
  /-- Geographic zone assignment mapping each billboard slot to a zone `z ∈ Z`. -/
  zone : Slot → Zone
  /-- Total advertiser budget `B`. -/
  budget : ℕ
  /-- Nonnegative influence demand `σ_z` required in each zone `z ∈ Z`. -/
  demand : Zone → ℝ
  /-- Every zonal influence demand is nonnegative. -/
  demand_nonneg : ∀ z, 0 ≤ demand z

namespace ZonalBillboardProblem

variable {Slot Traj Zone : Type*} [Fintype Slot] [Fintype Traj] [Fintype Zone]

/-- Total selection cost `C(S) = ∑_{s ∈ S} C(s)` of a slot subset `S`. -/
def totalCost (P : ZonalBillboardProblem Slot Traj Zone) (S : Finset Slot) : ℕ :=
  ∑ s ∈ S, P.cost s

/-- Expanding total selection cost as a finset sum of individual slot costs. -/
theorem totalCost_eq_sum (P : ZonalBillboardProblem Slot Traj Zone) (S : Finset Slot) :
    P.totalCost S = ∑ s ∈ S, P.cost s := by
  rfl

/-- Empty set has cost `0`. -/
@[simp]
theorem totalCost_empty (P : ZonalBillboardProblem Slot Traj Zone) :
    P.totalCost ∅ = 0 := by
  simp [totalCost]

/-- Singleton slot set has cost `P.cost s`. -/
@[simp]
theorem totalCost_singleton (P : ZonalBillboardProblem Slot Traj Zone) (s : Slot) :
    P.totalCost {s} = P.cost s := by
  simp [totalCost]

/-- Inserting a fresh slot adds its cost. -/
theorem totalCost_insert [DecidableEq Slot] (P : ZonalBillboardProblem Slot Traj Zone)
    {S : Finset Slot} {s : Slot} (hs : s ∉ S) :
    P.totalCost (insert s S) = P.cost s + P.totalCost S := by
  simp [totalCost, Finset.sum_insert hs]

/-- Total cost is monotone with respect to subset inclusion. -/
@[gcongr]
theorem totalCost_mono (P : ZonalBillboardProblem Slot Traj Zone) {A B : Finset Slot}
    (hAB : A ⊆ B) :
    P.totalCost A ≤ P.totalCost B :=
  Finset.sum_le_sum_of_subset hAB

/-- The subset `BS^z ⊆ S` of allocated slots belonging to zone `z` (Definition 3, `main.tex:80`). -/
def zoneSlots [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    (z : Zone) (S : Finset Slot) : Finset Slot :=
  S.filter fun s ↦ P.zone s = z

/-- Membership characterization for `zoneSlots`. -/
@[simp]
theorem mem_zoneSlots [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    {z : Zone} {S : Finset Slot} {s : Slot} :
    s ∈ P.zoneSlots z S ↔ s ∈ S ∧ P.zone s = z := by
  simp [zoneSlots]

/-- Empty slot subset has empty zonal restriction. -/
@[simp]
theorem zoneSlots_empty [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone) (z : Zone) :
    P.zoneSlots z ∅ = ∅ := by
  simp [zoneSlots]

/-- `zoneSlots z S` is a subset of `S`. -/
theorem zoneSlots_subset [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    (z : Zone) (S : Finset Slot) :
    P.zoneSlots z S ⊆ S :=
  Finset.filter_subset _ S

/-- `zoneSlots z` is monotone in `S`. -/
@[gcongr]
theorem zoneSlots_mono [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    (z : Zone) {A B : Finset Slot} (hAB : A ⊆ B) :
    P.zoneSlots z A ⊆ P.zoneSlots z B :=
  Finset.filter_subset_filter _ hAB

/-- Partition identity: every slot subset `S` is the disjoint union of its zonal parts. -/
theorem biUnion_zoneSlots [DecidableEq Slot] [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone) (S : Finset Slot) :
    Finset.univ.biUnion (fun z : Zone ↦ P.zoneSlots z S) = S := by
  ext s
  simp [zoneSlots]

/-- Zonal influence `I(BS^z)` of slot subset `S` in zone `z` (Definition 3, `main.tex:80`). -/
def zonalInfluence [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    (z : Zone) (S : Finset Slot) : ℝ :=
  P.influence (P.zoneSlots z S)

/-- Equation relating `zonalInfluence` to `influence` on `zoneSlots`. -/
theorem zonalInfluence_eq [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    (z : Zone) (S : Finset Slot) :
    P.zonalInfluence z S = P.influence (P.zoneSlots z S) := by
  rfl

/-- Zonal influence of the empty set is `0`. -/
@[simp]
theorem zonalInfluence_empty [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    (z : Zone) :
    P.zonalInfluence z ∅ = 0 := by
  simp [zonalInfluence]

/-- Zonal influence is always nonnegative. -/
theorem zonalInfluence_nonneg [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    (z : Zone) (S : Finset Slot) :
    0 ≤ P.zonalInfluence z S :=
  P.influence_nonneg _

/-- Zonal influence is monotone in `S`. -/
@[gcongr]
theorem zonalInfluence_mono [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    (z : Zone) {A B : Finset Slot} (hAB : A ⊆ B) :
    P.zonalInfluence z A ≤ P.zonalInfluence z B :=
  P.influence_mono (P.zoneSlots_mono z hAB)

/-- **General zonal subadditivity**: total influence is always at most the sum of zonal
influences `I(S) ≤ ∑_{z ∈ Z} I(S ∩ BS_z)`. -/
theorem influence_le_sum_zonalInfluence [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone) (S : Finset Slot) :
    P.influence S ≤ ∑ z : Zone, P.zonalInfluence z S := by
  classical
  have h := P.influence_biUnion_le (Finset.univ : Finset Zone) (fun z ↦ P.zoneSlots z S)
  rwa [P.biUnion_zoneSlots S] at h

/-- A problem instance has **zone-disjoint trajectory influences** when each trajectory is
influenced with positive probability by slots from at most one zone. -/
def IsZoneDisjoint (P : ZonalBillboardProblem Slot Traj Zone) : Prop :=
  ∀ u : Traj, ∀ s₁ s₂ : Slot, P.prob s₁ u ≠ 0 → P.prob s₂ u ≠ 0 → P.zone s₁ = P.zone s₂

/-- Characterization of `IsZoneDisjoint`. -/
theorem isZoneDisjoint_iff (P : ZonalBillboardProblem Slot Traj Zone) :
    P.IsZoneDisjoint ↔
      ∀ u : Traj, ∀ s₁ s₂ : Slot, P.prob s₁ u ≠ 0 → P.prob s₂ u ≠ 0 → P.zone s₁ = P.zone s₂ := by
  rfl

/-- **Exact zonal additivity (`main.tex:77`)**: under zone-disjoint trajectory influences,
`I(S) = ∑_{z ∈ Z} I(S ∩ BS_z)` holds with equality for every slot subset `S`. -/
theorem influence_eq_sum_zonalInfluence_of_zoneDisjoint [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone) (hd : P.IsZoneDisjoint) (S : Finset Slot) :
    P.influence S = ∑ z : Zone, P.zonalInfluence z S := by
  classical
  simp only [zonalInfluence, BillboardInfluenceModel.influence]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hzero : ∀ s ∈ S, P.prob s u = 0
  · rw [P.trajInfluence_eq_zero_of_prob_zero hzero]
    symm
    refine Finset.sum_eq_zero fun z _ ↦ P.trajInfluence_eq_zero_of_prob_zero fun s hs ↦ ?_
    exact hzero s (P.zoneSlots_subset z S hs)
  · push Not at hzero
    obtain ⟨s₀, hs₀S, hp₀⟩ := hzero
    have hother : ∀ z : Zone, z ≠ P.zone s₀ → P.trajInfluence (P.zoneSlots z S) u = 0 := by
      intro z hz
      refine P.trajInfluence_eq_zero_of_prob_zero fun s hs ↦ ?_
      have hzs : P.zone s = z := (Finset.mem_filter.1 hs).2
      by_contra hps
      exact hz (hzs.symm.trans (hd u s s₀ hps hp₀))
    rw [Finset.sum_eq_single (P.zone s₀) (fun z _ hz ↦ hother z hz) (fun h ↦ (h (mem_univ _)).elim)]
    unfold BillboardInfluenceModel.trajInfluence BillboardInfluenceModel.uninfluencedProb
    congr 1
    symm
    refine Finset.prod_subset (P.zoneSlots_subset (P.zone s₀) S) fun s hsS hsnot ↦ ?_
    have hne : P.zone s ≠ P.zone s₀ := fun h ↦ hsnot (Finset.mem_filter.2 ⟨hsS, h⟩)
    have hp : P.prob s u = 0 := by
      by_contra hps
      exact hne (hd u s s₀ hps hp₀)
    rw [hp, sub_zero]

/-- **Definition 3 (Zonal Influence Constraint, `main.tex:79-81`)**: allocation `S`
satisfies the zonal influence constraint for zone `z` iff `I(S ∩ BS_z) ≥ σ_z`. -/
def SatisfiesZonalConstraint [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    (z : Zone) (S : Finset Slot) : Prop :=
  P.demand z ≤ P.zonalInfluence z S

/-- Characterization of `SatisfiesZonalConstraint`. -/
theorem satisfiesZonalConstraint_iff [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone) (z : Zone) (S : Finset Slot) :
    P.SatisfiesZonalConstraint z S ↔ P.demand z ≤ P.zonalInfluence z S := by
  rfl

/-- **IBSSP feasibility (`main.tex:77-89`)**: `S` satisfies both the budget constraint
`C(S) ≤ B` and the zonal influence constraint for every zone `z ∈ Z`. -/
def IsFeasible [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    (S : Finset Slot) : Prop :=
  P.totalCost S ≤ P.budget ∧ ∀ z : Zone, P.SatisfiesZonalConstraint z S

/-- Characterization of `IsFeasible`. -/
theorem isFeasible_iff [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    (S : Finset Slot) :
    P.IsFeasible S ↔ P.totalCost S ≤ P.budget ∧ ∀ z : Zone, P.SatisfiesZonalConstraint z S := by
  rfl

/-- An IBSSP instance is feasible (`HasFeasible`) if at least one feasible slot subset exists. -/
def HasFeasible [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone) : Prop :=
  ∃ S : Finset Slot, P.IsFeasible S

/-- Characterization of `HasFeasible`. -/
theorem hasFeasible_iff [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone) :
    P.HasFeasible ↔ ∃ S : Finset Slot, P.IsFeasible S := by
  rfl

/-- The finite set of all feasible slot subsets of `P`. -/
noncomputable def feasibleSets [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone) : Finset (Finset Slot) := by
  classical
  exact Finset.univ.filter fun S : Finset Slot ↦ P.IsFeasible S

/-- Membership in `feasibleSets` is equivalent to `IsFeasible`. -/
@[simp]
theorem mem_feasibleSets [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    {S : Finset Slot} :
    S ∈ P.feasibleSets ↔ P.IsFeasible S := by
  classical
  simp [feasibleSets]

/-- `feasibleSets` is nonempty iff `P.HasFeasible`. -/
theorem feasibleSets_nonempty_iff [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone) :
    P.feasibleSets.Nonempty ↔ P.HasFeasible := by
  simp [Finset.Nonempty, HasFeasible]

/-- Optimal achievable influence `I(OPT)` over all feasible slot subsets (returning `0` when
no feasible solution exists). -/
noncomputable def optInfluence [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone) : ℝ :=
  if h : P.feasibleSets.Nonempty then P.feasibleSets.sup' h P.influence else 0

/-- Every feasible slot subset has influence at most `P.optInfluence`. -/
theorem influence_le_optInfluence [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone) {S : Finset Slot} (hS : P.IsFeasible S) :
    P.influence S ≤ P.optInfluence := by
  have hmem : S ∈ P.feasibleSets := (P.mem_feasibleSets).2 hS
  have hne : P.feasibleSets.Nonempty := ⟨S, hmem⟩
  rw [optInfluence, dite_eq_left hne]
  exact Finset.le_sup' P.influence hmem

/-- When `P.HasFeasible`, there exists a feasible optimal solution `OPT` attaining
`P.optInfluence`. -/
theorem exists_isFeasible_eq_optInfluence [DecidableEq Zone]
    (P : ZonalBillboardProblem Slot Traj Zone) (h : P.HasFeasible) :
    ∃ OPT : Finset Slot, P.IsFeasible OPT ∧ P.influence OPT = P.optInfluence := by
  have hne : P.feasibleSets.Nonempty := (P.feasibleSets_nonempty_iff).2 h
  obtain ⟨OPT, hmem, heq⟩ := Finset.exists_mem_eq_sup' hne P.influence
  refine ⟨OPT, (P.mem_feasibleSets).1 hmem, ?_⟩
  rw [optInfluence, dite_eq_left hne, heq]

/-- `P.optInfluence ≤ r` iff every feasible slot subset has influence at most `r` (for feasible
instances). -/
theorem optInfluence_le_iff [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone)
    (h : P.HasFeasible) {r : ℝ} :
    P.optInfluence ≤ r ↔ ∀ S : Finset Slot, P.IsFeasible S → P.influence S ≤ r := by
  have hne : P.feasibleSets.Nonempty := (P.feasibleSets_nonempty_iff).2 h
  rw [optInfluence, dite_eq_left hne, Finset.sup'_le_iff]
  simp

/-- Optimal influence is always nonnegative. -/
theorem optInfluence_nonneg [DecidableEq Zone] (P : ZonalBillboardProblem Slot Traj Zone) :
    0 ≤ P.optInfluence := by
  by_cases h : P.HasFeasible
  · obtain ⟨S, hS⟩ := h
    exact (P.influence_nonneg S).trans (P.influence_le_optInfluence hS)
  · have hne : ¬ P.feasibleSets.Nonempty := fun hn ↦ h ((P.feasibleSets_nonempty_iff).1 hn)
    rw [optInfluence, dite_eq_right hne]

/-- **Cross-zone overlap witness (`main.tex:77`)**: without zone-disjoint trajectory influences,
the equality `I(S) = ∑_z I(S ∩ BS_z)` can fail strictly (`I(S) = 1 < 2 = ∑_z I(S ∩ BS_z)`). -/
theorem exists_influence_lt_sum_zonalInfluence :
    ∃ (P : ZonalBillboardProblem (Fin 2) (Fin 1) (Fin 2)) (S : Finset (Fin 2)),
      P.IsFeasible S ∧ P.influence S < ∑ z : Fin 2, P.zonalInfluence z S := by
  let P : ZonalBillboardProblem (Fin 2) (Fin 1) (Fin 2) :=
    { prob := fun _ _ ↦ 1
      prob_nonneg := fun _ _ ↦ by norm_num
      prob_le_one := fun _ _ ↦ le_rfl
      cost := fun _ ↦ 1
      cost_pos := fun _ ↦ Nat.one_pos
      zone := id
      budget := 2
      demand := fun _ ↦ 1
      demand_nonneg := fun _ ↦ by norm_num }
  refine ⟨P, Finset.univ, ?_, ?_⟩
  · constructor
    · simp [P, totalCost]
    · intro z
      have hzs : P.zoneSlots z Finset.univ = {z} := by
        ext s
        simp [P, zoneSlots]
      simp [SatisfiesZonalConstraint, zonalInfluence, hzs, P]
  · have htot : P.influence Finset.univ = 1 := by
      rw [P.influence_eq_card_covered_of_zero_one (fun _ _ ↦ Or.inr rfl)]
      simp [P]
    have hsum : ∑ z : Fin 2, P.zonalInfluence z Finset.univ = 2 := by
      have hz : ∀ z : Fin 2, P.zoneSlots z Finset.univ = {z} := fun z ↦ by
        ext s
        simp [P, zoneSlots]
      simp [zonalInfluence, hz, P]
    linarith

end ZonalBillboardProblem

end Papers.arxiv_2404_12913
