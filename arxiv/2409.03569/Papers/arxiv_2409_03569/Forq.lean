module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "QuAK: Quantitative Automata Kit", arXiv:2409.03569,
   https://arxiv.org/abs/2409.03569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.WellQuasiOrder
public import Papers.arxiv_2409_03569.OmegaRegular

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Data.Fintype.Powerset

/-!
# Generalized Structural FORQ, `scc-search`, and Translations to `LimSup`

This module formalizes Section 3.2.1 (`ssec:antichain-alg`, `main.tex:618-678`) of
*QuAK: Quantitative Automata Kit* (`arXiv:2409.03569`):

* Definition `def:forq` (`main.tex:640-655`): the generalized structural FORQ
  `(≾^B, {≾^B_u}_{u ∈ Σ*})` for `LimSup` automata via `forqTgt` (`Tgt_B`) and `forqCxt` (`Cxt_B`),
  together with the intra-SCC optimization `forqCxtSCC` / `forqPeriodLESCC` (`scc-search`,
  `main.tex:673-677`).
* Reflexivity, transitivity, well-quasi-order (`WellQuasiOrdered`), and finite-antichain theorems
  (`main.tex:624-625, 659`).
* Right-congruence, stem stabilization for lasso words, stem subsumption, period subsumption,
  `scc-search` soundness, and completeness of FORQ candidate-pruning inclusion checking
  (`main.tex:626-628, 659, 673-677`).
* Polynomial-size value-preserving translations `supToLimSup`, `infToLimSup`, and
  `limInfToLimSup` (`main.tex:660`).
-/

public section

namespace Papers.arxiv_2409_03569

open Cslib Filter

namespace QuantAutomaton

variable {α Q : Type*}

/-! ### Generalized structural FORQ definitions (`main.tex:640-655, 673-677`) -/

/-- Reachable target states `Tgt_B(u) = { q' ∈ Q | ι —u→_B q' }` (`main.tex:650`). -/
noncomputable def forqTgt [Fintype Q] (B : QuantAutomaton α Q) (u : List α) : Finset Q := by
  classical
  exact Finset.univ.filter fun q' ↦ Nonempty (FinRun B B.init u q')

lemma mem_forqTgt [Fintype Q] (B : QuantAutomaton α Q) {u : List α} {q' : Q} :
    q' ∈ B.forqTgt u ↔ Nonempty (FinRun B B.init u q') := by
  classical
  simp [forqTgt]

/-- Stem quasiorder `u₁ ≾^B u₂ ↔ Tgt_B(u₁) ⊆ Tgt_B(u₂)` (`main.tex:644`). -/
def forqStemLE [Fintype Q] (B : QuantAutomaton α Q) (u₁ u₂ : List α) : Prop :=
  B.forqTgt u₁ ⊆ B.forqTgt u₂

lemma forqStemLE_iff [Fintype Q] (B : QuantAutomaton α Q) {u₁ u₂ : List α} :
    B.forqStemLE u₁ u₂ ↔ B.forqTgt u₁ ⊆ B.forqTgt u₂ := Iff.rfl

/-- Period context `Cxt_B(S, v) = { (q, q', x) | q ∈ S, ∃ ρ : q —v→_B q', maxWeight ρ = x }`
(`main.tex:652-653`). -/
noncomputable def forqCxt [Fintype Q] [Fintype α] (B : QuantAutomaton α Q) (S : Finset Q)
    (v : List α) (hv : v ≠ []) : Finset (Q × Q × ℚ) := by
  classical
  exact (Finset.univ ×ˢ (Finset.univ ×ˢ B.weights)).filter fun t ↦
    t.1 ∈ S ∧ ∃ r : FinRun B t.1 v t.2.1, r.maxWeight hv = t.2.2

lemma maxWeight_mem_weights [Fintype Q] [Fintype α] (B : QuantAutomaton α Q) {q q' : Q}
    {v : List α} (hv : v ≠ []) (r : FinRun B q v q') :
    r.maxWeight hv ∈ B.weights := by
  have hmem := r.maxWeight_mem_weights hv
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  have hi' : i < v.length := by rwa [r.length_weights] at hi
  rw [← hget]
  exact B.mem_weights_of_mem_delta (r.step_at hi')

lemma mem_forqCxt [Fintype Q] [Fintype α] (B : QuantAutomaton α Q) {S : Finset Q}
    {v : List α} {hv : v ≠ []} {q q' : Q} {x : ℚ} :
    (q, q', x) ∈ B.forqCxt S v hv ↔
      q ∈ S ∧ ∃ r : FinRun B q v q', r.maxWeight hv = x := by
  classical
  simp only [forqCxt, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, hq, hr⟩
    exact ⟨hq, hr⟩
  · rintro ⟨hq, r, rfl⟩
    exact ⟨B.maxWeight_mem_weights hv r, hq, r, rfl⟩

/-- Stem-dependent period quasiorder `v₁ ≾^B_u v₂ ↔ Cxt_B(Tgt_B(u), v₁) ⊆ Cxt_B(Tgt_B(u), v₂)`
(`main.tex:646`). -/
def forqPeriodLE [Fintype Q] [Fintype α] (B : QuantAutomaton α Q) (u : List α)
    (v₁ v₂ : { v : List α // v ≠ [] }) : Prop :=
  B.forqCxt (B.forqTgt u) v₁.1 v₁.2 ⊆ B.forqCxt (B.forqTgt u) v₂.1 v₂.2

lemma forqPeriodLE_iff [Fintype Q] [Fintype α] (B : QuantAutomaton α Q) {u : List α}
    {v₁ v₂ : { v : List α // v ≠ [] }} :
    B.forqPeriodLE u v₁ v₂ ↔
      B.forqCxt (B.forqTgt u) v₁.1 v₁.2 ⊆ B.forqCxt (B.forqTgt u) v₂.1 v₂.2 := Iff.rfl

/-- Intra-SCC period context (`scc-search`, `main.tex:673-677`): restricts `forqCxt` to transitions
staying within a strongly connected component (`SameSCC B q q'`). -/
noncomputable def forqCxtSCC [Fintype Q] [Fintype α] (B : QuantAutomaton α Q) (S : Finset Q)
    (v : List α) (hv : v ≠ []) : Finset (Q × Q × ℚ) := by
  classical
  exact (B.forqCxt S v hv).filter fun t ↦ B.SameSCC t.1 t.2.1

lemma mem_forqCxtSCC [Fintype Q] [Fintype α] (B : QuantAutomaton α Q) {S : Finset Q}
    {v : List α} {hv : v ≠ []} {q q' : Q} {x : ℚ} :
    (q, q', x) ∈ B.forqCxtSCC S v hv ↔
      (q, q', x) ∈ B.forqCxt S v hv ∧ B.SameSCC q q' := by
  classical
  simp [forqCxtSCC]

/-- Every state visited by a finite run `q —v→ q'` between mutually reachable states
`SameSCC B q q'` lies in the same SCC, confirming that intra-SCC endpoint restriction equals
intra-SCC path restriction (`main.tex:674`). -/
lemma sameSCC_stateAt_of_sameSCC (B : QuantAutomaton α Q) {q q' : Q} {v : List α}
    (r : FinRun B q v q') (hscc : B.SameSCC q q') (i : ℕ) (hi : i ≤ v.length) :
    B.SameSCC q (r.stateAt i) := by
  have hfwd : ∀ k ≤ v.length, B.CanReach q (r.stateAt k) := by
    intro k hk
    induction k with
    | zero => rw [r.stateAt_zero]; exact B.canReach_refl q
    | succ m ih =>
      exact B.canReach_trans (ih (by omega)) (B.canReach_of_mem_delta (r.step_at (by omega)))
  have hbwd : ∀ d, d ≤ v.length → B.CanReach (r.stateAt (v.length - d)) q' := by
    intro d hd
    induction d with
    | zero => rw [Nat.sub_zero, r.stateAt_length]; exact B.canReach_refl q'
    | succ m ih =>
      have hlt : v.length - (m + 1) < v.length := by omega
      have hsucc : v.length - (m + 1) + 1 = v.length - m := by omega
      have hstep : B.CanReach (r.stateAt (v.length - (m + 1))) (r.stateAt (v.length - m)) := by
        rw [← hsucc]
        exact B.canReach_of_mem_delta (r.step_at hlt)
      exact B.canReach_trans hstep (ih (by omega))
  have hto_end : B.CanReach (r.stateAt i) q' := by
    have hsub : v.length - (v.length - i) = i := Nat.sub_sub_self hi
    rw [← hsub]
    exact hbwd (v.length - i) (Nat.sub_le _ _)
  exact sameSCC_iff.mpr ⟨hfwd i hi, B.canReach_trans hto_end (sameSCC_iff.mp hscc).2⟩

/-- Intra-SCC period quasiorder for `scc-search` (`main.tex:673-677`). -/
def forqPeriodLESCC [Fintype Q] [Fintype α] (B : QuantAutomaton α Q) (u : List α)
    (v₁ v₂ : { v : List α // v ≠ [] }) : Prop :=
  B.forqCxtSCC (B.forqTgt u) v₁.1 v₁.2 ⊆ B.forqCxtSCC (B.forqTgt u) v₂.1 v₂.2

lemma forqPeriodLESCC_iff [Fintype Q] [Fintype α] (B : QuantAutomaton α Q) {u : List α}
    {v₁ v₂ : { v : List α // v ≠ [] }} :
    B.forqPeriodLESCC u v₁ v₂ ↔
      B.forqCxtSCC (B.forqTgt u) v₁.1 v₁.2 ⊆ B.forqCxtSCC (B.forqTgt u) v₂.1 v₂.2 := Iff.rfl

lemma forqPeriodLESCC_of_forqPeriodLE [Fintype Q] [Fintype α] (B : QuantAutomaton α Q) {u : List α}
    {v₁ v₂ : { v : List α // v ≠ [] }} (h : B.forqPeriodLE u v₁ v₂) :
    B.forqPeriodLESCC u v₁ v₂ := by
  intro t ht
  rw [forqCxtSCC] at ht ⊢
  classical
  simp only [Finset.mem_filter] at ht ⊢
  exact ⟨h ht.1, ht.2⟩

/-! ### Quasiorder, WQO, and finite-antichain properties (`main.tex:624-625, 659`) -/

lemma forqStemLE_refl [Fintype Q] (B : QuantAutomaton α Q) (u : List α) : B.forqStemLE u u :=
  Finset.Subset.refl _

lemma forqStemLE_trans [Fintype Q] (B : QuantAutomaton α Q) {u₁ u₂ u₃ : List α}
    (h12 : B.forqStemLE u₁ u₂) (h23 : B.forqStemLE u₂ u₃) : B.forqStemLE u₁ u₃ :=
  Finset.Subset.trans h12 h23

lemma forqPeriodLE_refl [Fintype Q] [Fintype α] (B : QuantAutomaton α Q) (u : List α)
    (v : { v : List α // v ≠ [] }) : B.forqPeriodLE u v v :=
  Finset.Subset.refl _

lemma forqPeriodLE_trans [Fintype Q] [Fintype α] (B : QuantAutomaton α Q) (u : List α)
    {v₁ v₂ v₃ : { v : List α // v ≠ [] }}
    (h12 : B.forqPeriodLE u v₁ v₂) (h23 : B.forqPeriodLE u v₂ v₃) : B.forqPeriodLE u v₁ v₃ :=
  Finset.Subset.trans h12 h23

lemma forqPeriodLESCC_refl [Fintype Q] [Fintype α] (B : QuantAutomaton α Q) (u : List α)
    (v : { v : List α // v ≠ [] }) : B.forqPeriodLESCC u v v :=
  Finset.Subset.refl _

lemma forqPeriodLESCC_trans [Fintype Q] [Fintype α] (B : QuantAutomaton α Q) (u : List α)
    {v₁ v₂ v₃ : { v : List α // v ≠ [] }}
    (h12 : B.forqPeriodLESCC u v₁ v₂) (h23 : B.forqPeriodLESCC u v₂ v₃) :
    B.forqPeriodLESCC u v₁ v₃ :=
  Finset.Subset.trans h12 h23

/-- The stem quasiorder `≾^B` is a well-quasi-order (`main.tex:625, 659`). -/
theorem wellQuasiOrdered_forqStemLE [Fintype Q] (B : QuantAutomaton α Q) :
    WellQuasiOrdered B.forqStemLE := by
  intro f
  obtain ⟨m, n, hmn, heq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun k ↦ B.forqTgt (f k)) (fun _ ↦ Set.mem_univ _)
  exact ⟨m, n, hmn, by rw [forqStemLE_iff, heq]⟩

/-- Every antichain under `≾^B` is finite (`main.tex:625`). -/
theorem finite_antichain_forqStemLE [Fintype Q] (B : QuantAutomaton α Q) {s : Set (List α)}
    (hs : IsAntichain B.forqStemLE s) : s.Finite :=
  hs.finite_of_wellQuasiOrdered B.wellQuasiOrdered_forqStemLE

/-- The stem-dependent period quasiorder `≾^B_u` is a well-quasi-order (`main.tex:625, 659`). -/
theorem wellQuasiOrdered_forqPeriodLE [Fintype Q] [Fintype α] (B : QuantAutomaton α Q)
    (u : List α) : WellQuasiOrdered (B.forqPeriodLE u) := by
  intro f
  let U : Finset (Q × Q × ℚ) := Finset.univ ×ˢ (Finset.univ ×ˢ B.weights)
  let g : ℕ → { s : Finset (Q × Q × ℚ) // s ∈ U.powerset } := fun k ↦
    ⟨B.forqCxt (B.forqTgt u) (f k).1 (f k).2, Finset.mem_powerset.mpr fun t ht ↦ by
      classical
      exact (Finset.mem_filter.mp ht).1⟩
  obtain ⟨m, n, hmn, heq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := g)
    (fun _ ↦ Set.mem_univ _)
  have heq' : B.forqCxt (B.forqTgt u) (f m).1 (f m).2 =
      B.forqCxt (B.forqTgt u) (f n).1 (f n).2 := congrArg Subtype.val heq
  exact ⟨m, n, hmn, by rw [forqPeriodLE_iff, heq']⟩

/-- Every antichain under `≾^B_u` is finite (`main.tex:625`). -/
theorem finite_antichain_forqPeriodLE [Fintype Q] [Fintype α] (B : QuantAutomaton α Q)
    (u : List α) {s : Set { v : List α // v ≠ [] }} (hs : IsAntichain (B.forqPeriodLE u) s) :
    s.Finite :=
  hs.finite_of_wellQuasiOrdered (B.wellQuasiOrdered_forqPeriodLE u)

/-- The intra-SCC period quasiorder (`scc-search`) is a well-quasi-order (`main.tex:673-677`). -/
theorem wellQuasiOrdered_forqPeriodLESCC [Fintype Q] [Fintype α] (B : QuantAutomaton α Q)
    (u : List α) : WellQuasiOrdered (B.forqPeriodLESCC u) := by
  intro f
  obtain ⟨m, n, hmn, hle⟩ := B.wellQuasiOrdered_forqPeriodLE u f
  exact ⟨m, n, hmn, B.forqPeriodLESCC_of_forqPeriodLE hle⟩

/-- Every antichain under the intra-SCC period quasiorder is finite (`main.tex:673-677`). -/
theorem finite_antichain_forqPeriodLESCC [Fintype Q] [Fintype α] (B : QuantAutomaton α Q)
    (u : List α) {s : Set { v : List α // v ≠ [] }} (hs : IsAntichain (B.forqPeriodLESCC u) s) :
    s.Finite :=
  hs.finite_of_wellQuasiOrdered (B.wellQuasiOrdered_forqPeriodLESCC u)

/-! ### Right-congruence, stem stabilization, and subsumption (`main.tex:626-628, 659, 673-677`) -/

/-- `≾^B` is a right congruence with respect to word concatenation. -/
lemma forqStemLE_append_right [Fintype Q] (B : QuantAutomaton α Q) {u₁ u₂ : List α}
    (h : B.forqStemLE u₁ u₂) (w : List α) : B.forqStemLE (u₁ ++ w) (u₂ ++ w) := by
  intro q' hq'
  rw [mem_forqTgt] at hq' ⊢
  obtain ⟨r⟩ := hq'
  obtain ⟨q, r₁, r₂, _⟩ := r.exists_split_append
  have hq : q ∈ B.forqTgt u₁ := (B.mem_forqTgt).mpr ⟨r₁⟩
  obtain ⟨r₁'⟩ := (B.mem_forqTgt).mp (h hq)
  exact ⟨r₁'.comp r₂⟩

/-- Every lasso word `u v^ω` admits an equivalent stabilized representation `u' (v')^ω` satisfying
`Tgt_B(u' ++ v') = Tgt_B(u')` (hence `u' ++ v' ≾^B u'`). -/
theorem exists_stabilized_lasso [Fintype Q] (B : QuantAutomaton α Q) (u v : List α) (hv : v ≠ []) :
    ∃ (u' v' : List α) (hv' : v' ≠ []),
      lasso u' v' hv' = lasso u v hv ∧ B.forqTgt (u' ++ v') = B.forqTgt u' := by
  let S : ℕ → Finset Q := fun k ↦ B.forqTgt (u ++ (List.replicate k v).flatten)
  obtain ⟨k₁, k₂, hlt, heq⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := S)
    (fun _ ↦ Set.mem_univ _)
  let m := k₂ - k₁
  have hm : 0 < m := Nat.sub_pos_of_lt hlt
  have hvm : (List.replicate m v).flatten ≠ [] := by
    intro hnil
    have hlen : (List.replicate m v).flatten.length = 0 := by simp [hnil]
    have hmul : (List.replicate m v).flatten.length = m * v.length := by
      induction m with
      | zero => simp
      | succ r ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
    rw [hmul] at hlen
    have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
    exact (Nat.mul_pos hm hvpos).ne' hlen
  refine ⟨u ++ (List.replicate k₁ v).flatten, (List.replicate m v).flatten, hvm,
    lasso_shift_pow u v hv k₁ hm, ?_⟩
  have hcat : (u ++ (List.replicate k₁ v).flatten) ++ (List.replicate m v).flatten =
      u ++ (List.replicate k₂ v).flatten := by
    rw [List.append_assoc, ← List.flatten_append, ← List.replicate_add]
    have hadd : k₁ + m = k₂ := show k₁ + (k₂ - k₁) = k₂ by omega
    rw [hadd]
  rw [hcat]
  exact heq.symm

/-- Stem subsumption (`main.tex:627, 659`): if `u₁ ≾^B u₂`, then `B(u₁ w) ≤ B(u₂ w)` for all `w`. -/
theorem eval_valLimSup_le_of_forqStemLE [Fintype Q] [Finite α] [Nonempty α]
    (B : QuantAutomaton α Q) {u₁ u₂ : List α} (h : B.forqStemLE u₁ u₂)
    (w : ωSequence α) :
    B.eval valLimSup (u₁ ++ω w) ≤ B.eval valLimSup (u₂ ++ω w) := by
  have := Fintype.ofFinite α
  refine B.eval_le_of_forall_run fun ρ ↦ ?_
  obtain ⟨r, _⟩ := ρ.exists_extractFinRun 0 u₁.length
  have htake : (u₁ ++ω w).extract 0 (0 + u₁.length) = u₁ := by
    rw [Nat.zero_add, ωSequence.extract_eq_take,
      ωSequence.take_append_of_le_length (h := le_rfl), List.take_length]
  let r₁ : FinRun B B.init u₁ (ρ.states u₁.length) := r.cast ρ.start htake (by simp)
  have hmem : ρ.states u₁.length ∈ B.forqTgt u₁ := (B.mem_forqTgt).mpr ⟨r₁⟩
  obtain ⟨r₂⟩ := (B.mem_forqTgt).mp (h hmem)
  let ρ_tail : (B.fromState (ρ.states u₁.length)).Run w := {
    states := fun i ↦ ρ.states (i + u₁.length)
    weights := fun i ↦ ρ.weights (i + u₁.length)
    start := by simp
    step := fun i ↦ by
      have hget : (u₁ ++ω w) (i + u₁.length) = w i := by
        rw [ωSequence.get_append_right' (Nat.le_add_left _ _), Nat.add_sub_cancel]
      have hadd : i + 1 + u₁.length = i + u₁.length + 1 := by omega
      simpa [fromState_delta, hget, hadd] using ρ.step (i + u₁.length)
  }
  let ρ₂ : B.Run (u₂ ++ω w) := r₂.prependRun ρ_tail
  have hsh₁ : valLimSup ρ.weights = valLimSup ρ_tail.weights :=
    (isPrefixIndep_iff.mp isPrefixIndep_valLimSup ρ.weights B.minWeight B.maxWeight
      (B.run_seqBounded ρ) u₁.length).symm
  have hsh₂ : (fun i ↦ ρ₂.weights (i + u₂.length)) = ρ_tail.weights := funext fun i ↦ by
    rw [FinRun.prependRun_weights_ge r₂ ρ_tail (Nat.le_add_left _ _), Nat.add_sub_cancel]
  have hval₂ : valLimSup ρ₂.weights = valLimSup ρ_tail.weights := by
    rw [← hsh₂]
    exact (isPrefixIndep_iff.mp isPrefixIndep_valLimSup ρ₂.weights B.minWeight B.maxWeight
      (B.run_seqBounded ρ₂) u₂.length).symm
  rw [hsh₁, ← hval₂]
  exact B.le_eval_of_run valBounded_valLimSup ρ₂

/-- Intra-SCC period subsumption (`scc-search` soundness, `main.tex:659, 673-677`): on a
stabilized stem-period pair (`u v₁ ≾^B u`), intra-SCC context inclusion
`Cxt_B^{SCC}(Tgt_B(u), v₁) ⊆ Cxt_B^{SCC}(Tgt_B(u), v₂)` implies `B(u v₁^ω) ≤ B(u v₂^ω)`. -/
theorem eval_valLimSup_le_of_forqPeriodLESCC [Fintype Q] [Fintype α] [Nonempty α]
    (B : QuantAutomaton α Q) {u : List α} {v₁ v₂ : { v : List α // v ≠ [] }}
    (hstab : B.forqStemLE (u ++ v₁.1) u) (hsub : B.forqPeriodLESCC u v₁ v₂) :
    B.eval valLimSup (lasso u v₁.1 v₁.2) ≤ B.eval valLimSup (lasso u v₂.1 v₂.2) := by
  classical
  have hstab_rep : ∀ k : ℕ, B.forqStemLE (u ++ (List.replicate k v₁.1).flatten) u := by
    intro k
    induction k with
    | zero => simpa using B.forqStemLE_refl u
    | succ k ih =>
      have hcat : u ++ (List.replicate (k + 1) v₁.1).flatten =
          (u ++ (List.replicate k v₁.1).flatten) ++ v₁.1 := by
        rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, List.append_assoc]
      rw [hcat]
      exact B.forqStemLE_trans (B.forqStemLE_append_right ih v₁.1) hstab
  refine B.eval_le_of_forall_run fun ρ ↦ ?_
  obtain ⟨x, _, hval_x, hfreq_x, hev_x⟩ :=
    valLimSup_mem_and_iff_of_finite_range (B.run_weights_mem ρ)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_x
  rw [hval_x]
  let p₁ : ℕ := v₁.1.length
  have hp₁ : 0 < p₁ := List.length_pos_iff.mpr v₁.2
  let s : ℕ → Q := fun k ↦ ρ.states (u.length + k * p₁)
  -- Since `Q` is finite, eventually every visited boundary state `s k` recurs infinitely often.
  have hfin_nonrec : ∀ q : Q, (¬ ∃ᶠ k in atTop, s k = q) → ∃ K_q, ∀ k ≥ K_q, s k ≠ q :=
    fun q hnot ↦ Filter.eventually_atTop.mp (Filter.not_frequently.mp hnot)
  let bound : Q → ℕ := fun q ↦
    if h : ¬ ∃ᶠ k in atTop, s k = q then (hfin_nonrec q h).choose else 0
  let K_rec : ℕ := (Finset.univ : Finset Q).sup bound
  let K₀ : ℕ := max K_rec N₀
  have hrec : ∀ k ≥ K₀, ∃ j > k, s j = s k := by
    intro k hk
    have hfreq_s : ∃ᶠ j in atTop, s j = s k := by
      by_contra hnot
      have hsup := Finset.le_sup (f := bound) (Finset.mem_univ (s k))
      have hval : bound (s k) = (hfin_nonrec (s k) hnot).choose := by
        dsimp only [bound]
        split_ifs
        rfl
      rw [hval] at hsup
      exact (hfin_nonrec (s k) hnot).choose_spec k (hsup.trans ((le_max_left _ _).trans hk)) rfl
    obtain ⟨j, hj, hjeq⟩ := (Filter.frequently_atTop.mp hfreq_s) (k + 1)
    exact ⟨j, by omega, hjeq⟩
  -- Extract the `k`-th block finite run of `ρ` along `v₁.1`.
  have hex_block : ∀ k : ℕ, ∃ r : FinRun B (s k) v₁.1 (s (k + 1)),
      r.weights = List.ofFn fun j : Fin p₁ ↦ ρ.weights (u.length + k * p₁ + j) := by
    intro k
    obtain ⟨r, hr⟩ := ρ.exists_extractFinRun (u.length + k * p₁) p₁
    have hex : (lasso u v₁.1 v₁.2).extract (u.length + k * p₁) (u.length + k * p₁ + p₁) = v₁.1 := by
      have heq : u.length + k * p₁ + p₁ = u.length + (k + 1) * p₁ := by ring
      rw [heq]
      exact lasso_extract_period u v₁.1 v₁.2 k
    have hend : u.length + k * p₁ + p₁ = u.length + (k + 1) * p₁ := by ring
    exact ⟨r.cast rfl hex (by simp [s, hend]), by simpa using hr⟩
  -- For every `k`, `s k ∈ B.forqTgt u`.
  have hs_tgt : ∀ k : ℕ, s k ∈ B.forqTgt u := by
    intro k
    apply hstab_rep k
    rw [mem_forqTgt]
    obtain ⟨r, _⟩ := ρ.exists_extractFinRun 0 (u.length + k * p₁)
    have hpre : (lasso u v₁.1 v₁.2).extract 0 (0 + (u.length + k * p₁)) =
        u ++ (List.replicate k v₁.1).flatten := by
      rw [Nat.zero_add, ωSequence.extract_eq_take]
      apply List.ext_getElem
      · have hmul : (List.replicate k v₁.1).flatten.length = k * p₁ := by
          simp [List.length_flatten, List.map_replicate, List.sum_replicate, p₁]
        simp [hmul]
      · intro i hi₁ hi₂
        rw [ωSequence.take_get]
        by_cases hiu : i < u.length
        · rw [lasso_apply_lt _ _ _ hiu, List.getElem_append_left hiu]
        · push Not at hiu
          rw [lasso_apply_ge _ _ _ hiu, List.getElem_append_right hiu]
          have hrep : ∀ (m j : ℕ) (hj : j < (List.replicate m v₁.1).flatten.length),
              ((List.replicate m v₁.1).flatten)[j]'hj = periodicWord v₁.1 v₁.2 j := by
            intro m
            induction m with
            | zero => intro j hj; simp at hj
            | succ m ih =>
              intro j hj
              simp only [List.replicate_succ, List.flatten_cons] at hj ⊢
              by_cases hlt : j < v₁.1.length
              · rw [List.getElem_append_left hlt, periodicWord_apply]
                congr 1; exact (Nat.mod_eq_of_lt hlt).symm
              · push Not at hlt
                rw [List.getElem_append_right hlt]
                rw [List.length_append] at hj
                have hj' : j - v₁.1.length < (List.replicate m v₁.1).flatten.length := by omega
                rw [ih (j - v₁.1.length) hj', periodicWord_apply, periodicWord_apply]
                congr 1
                have hsub : j - v₁.1.length + v₁.1.length = j := Nat.sub_add_cancel hlt
                conv_rhs => rw [← hsub, Nat.add_mod_right]
          have hi₂' : i - u.length < (List.replicate k v₁.1).flatten.length := by
            rw [List.length_append] at hi₂; omega
          exact (hrep k (i - u.length) hi₂').symm
    exact ⟨r.cast ρ.start hpre (by simp [s])⟩
  -- For every `k ≥ K₀`, `s k` and `s (k + 1)` lie in the same SCC of `B`.
  have hs_scc : ∀ k ≥ K₀, B.SameSCC (s k) (s (k + 1)) := by
    intro k hk
    obtain ⟨r_step, _⟩ := hex_block k
    obtain ⟨j, hjk, hjeq⟩ := hrec k hk
    have hle : u.length + (k + 1) * p₁ ≤ u.length + j * p₁ := by
      have : (k + 1) * p₁ ≤ j * p₁ := Nat.mul_le_mul_right p₁ hjk
      omega
    obtain ⟨r_back, _⟩ := ρ.exists_extractFinRun (u.length + (k + 1) * p₁)
      ((u.length + j * p₁) - (u.length + (k + 1) * p₁))
    have hend : u.length + (k + 1) * p₁ + ((u.length + j * p₁) - (u.length + (k + 1) * p₁)) =
        u.length + j * p₁ := Nat.add_sub_of_le hle
    have hback_run : FinRun B (s (k + 1)) _ (s k) :=
      r_back.cast rfl rfl (by rw [hend]; exact hjeq)
    exact sameSCC_iff.mpr
      ⟨canReach_iff.mpr ⟨v₁.1, ⟨r_step⟩⟩, canReach_iff.mpr ⟨_, ⟨hback_run⟩⟩⟩
  -- Replace each block `r_k` (`k ≥ K₀`) with a `v₂`-run having the exact same maximum weight!
  have htrans : ∀ k : ℕ, ∃ r₂ : FinRun B (s (K₀ + k)) v₂.1 (s (K₀ + k + 1)),
      r₂.maxWeight v₂.2 = (hex_block (K₀ + k)).choose.maxWeight v₁.2 := by
    intro k
    let r₁ := (hex_block (K₀ + k)).choose
    have hmem₁ : (s (K₀ + k), s (K₀ + k + 1), r₁.maxWeight v₁.2) ∈
        B.forqCxtSCC (B.forqTgt u) v₁.1 v₁.2 :=
      (B.mem_forqCxtSCC).mpr ⟨(B.mem_forqCxt).mpr ⟨hs_tgt (K₀ + k), r₁, rfl⟩,
        hs_scc (K₀ + k) (Nat.le_add_right K₀ k)⟩
    have hmem₂ := (B.mem_forqCxt).mp ((B.mem_forqCxtSCC).mp (hsub hmem₁)).1
    exact hmem₂.2
  -- Stitch `r_stem : B.init —u→ s K₀` with `k ↦ (htrans k).choose` to form a run on `u v₂^ω`.
  obtain ⟨r_stem⟩ := (B.mem_forqTgt).mp (hs_tgt K₀)
  let ρ₂ : B.Run (lasso u v₂.1 v₂.2) :=
    FinRun.chainLasso v₂.2 (fun k ↦ s (K₀ + k)) r_stem (fun k ↦ (htrans k).choose)
  -- Show `(x : ℝ) ≤ valLimSup ρ₂.weights`.
  have hge : (x : ℝ) ≤ valLimSup ρ₂.weights := by
    rw [le_valLimSup_iff_of_finite_range (B.run_weights_mem ρ₂), Filter.frequently_atTop]
    intro M
    let p₂ : ℕ := v₂.1.length
    have hp₂ : 0 < p₂ := List.length_pos_iff.mpr v₂.2
    obtain ⟨n, hn_ge, hnx⟩ := (Filter.frequently_atTop.mp hfreq_x) (u.length + (K₀ + M) * p₁)
    let k_tot : ℕ := (n - u.length) / p₁
    let rem : ℕ := (n - u.length) % p₁
    have hrem_lt : rem < p₁ := Nat.mod_lt _ hp₁
    have hk_tot_ge : K₀ + M ≤ k_tot := by
      have hdiv_le : (K₀ + M) * p₁ ≤ n - u.length := by omega
      exact (Nat.le_div_iff_mul_le hp₁).mpr hdiv_le
    let k : ℕ := k_tot - K₀
    have hk_eq : K₀ + k = k_tot := Nat.add_sub_of_le (le_trans (Nat.le_add_right K₀ M) hk_tot_ge)
    have hn_eq : u.length + (K₀ + k) * p₁ + rem = n := by
      have hdiv := Nat.div_add_mod (n - u.length) p₁
      have hcomm : k_tot * p₁ + rem = n - u.length := by
        change ((n - u.length) / p₁) * p₁ + (n - u.length) % p₁ = n - u.length
        rw [mul_comm]; exact hdiv
      rw [hk_eq]
      omega
    -- In block `K₀ + k`, every weight is `≤ x` (since `u.length + (K₀ + k) * p₁ ≥ N₀`) and
    -- `ρ.weights n = x` occurs at position `rem`, so `(hex_block (K₀ + k)).choose.maxWeight = x`.
    let r₁ := (hex_block (K₀ + k)).choose
    have hr₁_w : r₁.weights = List.ofFn fun j : Fin p₁ ↦ ρ.weights (u.length + (K₀ + k) * p₁ + j) :=
      (hex_block (K₀ + k)).choose_spec
    have hx_mem₁ : x ∈ r₁.weights := by
      rw [hr₁_w, List.mem_ofFn]
      exact ⟨⟨rem, hrem_lt⟩, by simp [hn_eq, hnx]⟩
    have hmax₁_eq : r₁.maxWeight v₁.2 = x := by
      apply le_antisymm
      · have hmem := r₁.maxWeight_mem_weights v₁.2
        rw [hr₁_w, List.mem_ofFn] at hmem
        obtain ⟨j, hj⟩ := hmem
        rw [← hj]
        have hidx_ge : N₀ ≤ u.length + (K₀ + k) * p₁ + j.1 := by
          have h1 : N₀ ≤ K₀ := le_max_right _ _
          have h2 : K₀ ≤ (K₀ + k) * p₁ :=
            (Nat.le_add_right K₀ k).trans (Nat.le_mul_of_pos_right _ hp₁)
          omega
        exact hN₀ _ hidx_ge
      · exact r₁.le_maxWeight_of_mem_weights v₁.2 hx_mem₁
    -- Hence `(htrans k).choose` also has `maxWeight = x`, so `x ∈ (htrans k).choose.weights`.
    have hx_mem₂ : x ∈ (htrans k).choose.weights := by
      have hmw : (htrans k).choose.maxWeight v₂.2 = x :=
        ((htrans k).choose_spec).trans hmax₁_eq
      rw [← hmw]
      exact (htrans k).choose.maxWeight_mem_weights v₂.2
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx_mem₂
    have hj' : j < p₂ := by rwa [(htrans k).choose.length_weights] at hj
    refine ⟨u.length + (k * p₂ + j), ?_, ?_⟩
    · have hkM : M ≤ k := by omega
      have hkm : M ≤ k * p₂ := hkM.trans (Nat.le_mul_of_pos_right k hp₂)
      omega
    · have hw := FinRun.chainLasso_weights_period v₂.2 (fun m ↦ s (K₀ + m)) r_stem
        (fun m ↦ (htrans m).choose) k j hj'
      have hjw : j < (htrans k).choose.weights.length := by
        rw [(htrans k).choose.length_weights]; exact hj'
      change (x : ℝ) ≤ (ρ₂.weights (u.length + (k * p₂ + j)) : ℝ)
      rw [show ρ₂.weights (u.length + (k * p₂ + j)) = (htrans k).choose.weights[j]'hjw from hw,
        hget]
  exact hge.trans (B.le_eval_of_run valBounded_valLimSup ρ₂)

/-- Standard FORQ period subsumption (`main.tex:659`): immediate corollary of intra-SCC
subsumption. -/
theorem eval_valLimSup_le_of_forqPeriodLE [Fintype Q] [Fintype α] [Nonempty α]
    (B : QuantAutomaton α Q) {u : List α} {v₁ v₂ : { v : List α // v ≠ [] }}
    (hstab : B.forqStemLE (u ++ v₁.1) u) (hsub : B.forqPeriodLE u v₁ v₂) :
    B.eval valLimSup (lasso u v₁.1 v₁.2) ≤ B.eval valLimSup (lasso u v₂.1 v₂.2) :=
  B.eval_valLimSup_le_of_forqPeriodLESCC hstab (B.forqPeriodLESCC_of_forqPeriodLE hsub)

/-- Combined stem + intra-SCC period subsumption: if `u' v' ≾^B u'`, `u' ≾^B u`, and
`v' ≾^{B,SCC}_{u'} v`, then `B(u' (v')^ω) ≤ B(u v^ω)` (`main.tex:627, 659, 673-677`). -/
theorem eval_valLimSup_le_of_forq_subsumes [Fintype Q] [Fintype α] [Nonempty α]
    (B : QuantAutomaton α Q) {u u' : List α} {v v' : { w : List α // w ≠ [] }}
    (hstab : B.forqStemLE (u' ++ v'.1) u') (hstem : B.forqStemLE u' u)
    (hper : B.forqPeriodLESCC u' v' v) :
    B.eval valLimSup (lasso u' v'.1 v'.2) ≤ B.eval valLimSup (lasso u v.1 v.2) := by
  have h1 := B.eval_valLimSup_le_of_forqPeriodLESCC hstab hper
  have h2 := B.eval_valLimSup_le_of_forqStemLE hstem (periodicWord v.1 v.2)
  have hlasso : ∀ (x : List α), x ++ω periodicWord v.1 v.2 = lasso x v.1 v.2 := fun x ↦ by
    ext n
    by_cases hn : n < x.length
    · rw [ωSequence.get_append_left (h := hn), lasso_apply_lt _ _ _ hn]
    · push Not at hn
      rw [ωSequence.get_append_right' hn, lasso_apply_ge _ _ _ hn]
  rw [hlasso u', hlasso u] at h2
  exact h1.trans h2

/-- Soundness and completeness of FORQ candidate-pruning inclusion checking (`main.tex:626-628,
659, 673-677`): if a candidate set `C` subsumes every stabilized lasso word in `(≾^B, ≾^{B,SCC})`
without decreasing `A`'s value, then `A ⊑ B` holds iff it holds on all candidates in `C`. -/
theorem isIncluded_valLimSup_iff_of_forq_cover {Q₁ Q₂ : Type*} [Finite Q₁] [Fintype Q₂]
    [Fintype α] [Nonempty α] (A : QuantAutomaton α Q₁) (B : QuantAutomaton α Q₂)
    (C : Set (List α × { v : List α // v ≠ [] }))
    (hcover : ∀ (u : List α) (v : { w : List α // w ≠ [] }),
      B.forqStemLE (u ++ v.1) u →
      ∃ p ∈ C,
        A.eval valLimSup (lasso u v.1 v.2) ≤ A.eval valLimSup (lasso p.1 p.2.1 p.2.2) ∧
        B.forqStemLE (p.1 ++ p.2.1) p.1 ∧
        B.forqStemLE p.1 u ∧
        B.forqPeriodLESCC p.1 p.2 v) :
    A.IsIncluded B valLimSup ↔
      ∀ p ∈ C, A.eval valLimSup (lasso p.1 p.2.1 p.2.2) ≤
        B.eval valLimSup (lasso p.1 p.2.1 p.2.2) := by
  constructor
  · intro h p _
    exact (isIncluded_iff.mp h) (lasso p.1 p.2.1 p.2.2)
  · intro hC
    rw [isIncluded_valLimSup_iff_lasso]
    intro u v hv
    obtain ⟨u', v', hv', hlasso_eq, hstab_eq⟩ := B.exists_stabilized_lasso u v hv
    rw [← hlasso_eq]
    have hstab : B.forqStemLE (u' ++ v') u' := by rw [forqStemLE_iff, hstab_eq]
    obtain ⟨p, hpC, hA_le, hp_stab, hp_stem, hp_per⟩ := hcover u' ⟨v', hv'⟩ hstab
    exact (hA_le.trans (hC p hpC)).trans
      (B.eval_valLimSup_le_of_forq_subsumes hp_stab hp_stem hp_per)

/-! ### Polynomial-size translations from `Sup`, `Inf`, and `LimInf` to `LimSup` (`main.tex:660`) -/

/-- State space tracking an optional running weight extremum (`|Q| · (|W| + 1)` states). -/
abbrev ExtremumState [Fintype Q] [Fintype α] (A : QuantAutomaton α Q) :=
  Q × Option { x : ℚ // x ∈ A.weights }

/-- Polynomial-size translation of a `Sup` automaton into an equivalent `LimSup` automaton
(`main.tex:660`): tracks the running maximum weight and emits it at every step. -/
noncomputable def supToLimSup [Fintype Q] [Fintype α] (A : QuantAutomaton α Q) :
    QuantAutomaton α (ExtremumState A) where
  init := (A.init, none)
  delta s a := by
    classical
    exact (A.delta s.1 a).attach.image fun p ↦
      let m' : { x : ℚ // x ∈ A.weights } :=
        match s.2 with
        | none => ⟨p.1.1, A.mem_weights_of_mem_delta p.2⟩
        | some m => if m.1 ≤ p.1.1 then ⟨p.1.1, A.mem_weights_of_mem_delta p.2⟩ else m
      (m'.1, (p.1.2, some m'))
  total s a := by
    classical
    obtain ⟨p, hp⟩ := A.total s.1 a
    exact ⟨_, Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩⟩

private lemma mem_supToLimSup_delta [Fintype Q] [Fintype α] (A : QuantAutomaton α Q)
    {s s' : ExtremumState A} {a : α} {y : ℚ} :
    (y, s') ∈ (A.supToLimSup).delta s a ↔
      ∃ (x : ℚ) (hx : (x, s'.1) ∈ A.delta s.1 a),
        s'.2 = some (match s.2 with
          | none => ⟨x, A.mem_weights_of_mem_delta hx⟩
          | some m => if m.1 ≤ x then ⟨x, A.mem_weights_of_mem_delta hx⟩ else m) ∧
        y = match s.2 with
          | none => x
          | some m => max m.1 x := by
  classical
  simp only [supToLimSup, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Prod.exists]
  constructor
  · rintro ⟨x, q', hx, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hy, hs'⟩
    have hq' : q' = s'.1 := congrArg Prod.fst hs'
    subst hq'
    refine ⟨x, hx, (congrArg Prod.snd hs').symm, ?_⟩
    rw [← hy]
    cases s.2 with
    | none => rfl
    | some m =>
      dsimp only
      split_ifs with hle
      · exact (max_eq_right hle).symm
      · exact (max_eq_left (le_of_not_ge hle)).symm
  · rintro ⟨x, hx, hm, hy⟩
    refine ⟨x, s'.1, hx, Prod.ext ?_ (Prod.ext rfl hm.symm)⟩
    rw [hy]
    cases s.2 with
    | none => rfl
    | some m =>
      dsimp only
      split_ifs with hle
      · exact (max_eq_right hle).symm
      · exact (max_eq_left (le_of_not_ge hle)).symm

/-- `supToLimSup A` under `LimSup` computes the exact same function as `A` under `Sup`
(`main.tex:660`). -/
theorem eval_supToLimSup_eq [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (w : ωSequence α) :
    (A.supToLimSup).eval valLimSup w = A.eval valSup w := by
  classical
  apply le_antisymm
  · refine (A.supToLimSup).eval_le_of_forall_run fun ρ ↦ ?_
    have hstep : ∀ i, ∃ (x : ℚ) (hx : (x, (ρ.states (i + 1)).1) ∈ A.delta (ρ.states i).1 (w i)),
        (ρ.states (i + 1)).2 = some (match (ρ.states i).2 with
          | none => ⟨x, A.mem_weights_of_mem_delta hx⟩
          | some m => if m.1 ≤ x then ⟨x, A.mem_weights_of_mem_delta hx⟩ else m) ∧
        ρ.weights i = match (ρ.states i).2 with
          | none => x
          | some m => max m.1 x := fun i ↦ (A.mem_supToLimSup_delta).mp (ρ.step i)
    let ρA : A.Run w := {
      states := fun i ↦ (ρ.states i).1
      weights := fun i ↦ (hstep i).choose
      start := congrArg Prod.fst ρ.start
      step := fun i ↦ (hstep i).choose_spec.1
    }
    obtain ⟨y, _, hy⟩ := valSup_mem_of_finite_range (A.run_weights_mem ρA)
    have hle_y : ∀ i, ρA.weights i ≤ y := fun i ↦
      Rat.cast_le.mp (by
        have h1 : (ρA.weights i : ℝ) ≤ valSup ρA.weights :=
          (le_valSup_iff_of_finite_range (A.run_weights_mem ρA) _).mpr ⟨i, le_rfl⟩
        rwa [hy] at h1)
    have hstate_le : ∀ n, match (ρ.states n).2 with
        | none => True
        | some m => m.1 ≤ y := by
      have hstep_opt : ∀ (o : Option { z : ℚ // z ∈ A.weights }) (x : ℚ)
          (hx : x ∈ A.weights),
          (match o with | none => True | some m => m.1 ≤ y) → x ≤ y →
          (match some (match o with
            | none => (⟨x, hx⟩ : { z : ℚ // z ∈ A.weights })
            | some m => if m.1 ≤ x then ⟨x, hx⟩ else m) with
          | none => True
          | some m => m.1 ≤ y) := by
        intro o x hx ho hxy
        cases o with
        | none => exact hxy
        | some m =>
          dsimp only at ho ⊢
          split_ifs
          · exact hxy
          · exact ho
      intro n
      induction n with
      | zero =>
        have h0 : (ρ.states 0).2 = none := congrArg Prod.snd ρ.start
        rw [h0]; trivial
      | succ k ih =>
        rw [(hstep k).choose_spec.2.1]
        exact hstep_opt (ρ.states k).2 (hstep k).choose
          (A.mem_weights_of_mem_delta (hstep k).choose_spec.1) ih (hle_y k)
    have hw_le : ∀ i, (ρ.weights i : ℝ) ≤ (y : ℝ) := fun i ↦ Rat.cast_le.mpr (by
      have hopt : ∀ (o : Option { z : ℚ // z ∈ A.weights }) (x : ℚ),
          (match o with | none => True | some m => m.1 ≤ y) → x ≤ y →
          (match o with | none => x | some m => max m.1 x) ≤ y := by
        intro o x ho hxy
        cases o with
        | none => exact hxy
        | some m => exact max_le ho hxy
      rw [(hstep i).choose_spec.2.2]
      exact hopt (ρ.states i).2 (hstep i).choose (hstate_le i) (hle_y i))
    have hlim_le : valLimSup ρ.weights ≤ (y : ℝ) :=
      valLimSup_le_of_eventually_le ((A.supToLimSup).run_seqBounded ρ)
        (Filter.Eventually.of_forall hw_le)
    exact hlim_le.trans (hy ▸ A.le_eval_of_run valBounded_valSup ρA)
  · refine A.eval_le_of_forall_run fun ρ ↦ ?_
    let runMax : ℕ → { x : ℚ // x ∈ A.weights } :=
      Nat.rec ⟨ρ.weights 0, A.run_weights_mem ρ 0⟩ fun n prev ↦
        if prev.1 ≤ ρ.weights (n + 1) then ⟨ρ.weights (n + 1), A.run_weights_mem ρ (n + 1)⟩
        else prev
    have hrunMax_ge_self : ∀ n, ρ.weights n ≤ (runMax n).1 := by
      intro n
      cases n with
      | zero => exact le_rfl
      | succ k =>
        change ρ.weights (k + 1) ≤ (if (runMax k).1 ≤ ρ.weights (k + 1)
          then ⟨ρ.weights (k + 1), A.run_weights_mem ρ (k + 1)⟩ else runMax k).1
        split_ifs with hle
        · exact le_rfl
        · exact le_of_not_ge hle
    have hrunMax_mono : ∀ {m n}, m ≤ n → (runMax m).1 ≤ (runMax n).1 := by
      intro m n hmn
      induction hmn with
      | refl => exact le_rfl
      | @step k _ ih =>
        refine ih.trans ?_
        change (runMax k).1 ≤ (if (runMax k).1 ≤ ρ.weights (k + 1)
          then ⟨ρ.weights (k + 1), A.run_weights_mem ρ (k + 1)⟩ else runMax k).1
        split_ifs with hle
        · exact hle
        · exact le_rfl
    let ρ' : (A.supToLimSup).Run w := {
      states := fun n ↦ match n with
        | 0 => (A.init, none)
        | k + 1 => (ρ.states (k + 1), some (runMax k))
      weights := fun n ↦ (runMax n).1
      start := rfl
      step := fun i ↦ by
        rw [A.mem_supToLimSup_delta]
        cases i with
        | zero =>
          refine ⟨ρ.weights 0, by simpa [ρ.start] using ρ.step 0, rfl, rfl⟩
        | succ k =>
          refine ⟨ρ.weights (k + 1), ρ.step (k + 1), rfl, ?_⟩
          · change (if (runMax k).1 ≤ ρ.weights (k + 1)
              then ⟨ρ.weights (k + 1), A.run_weights_mem ρ (k + 1)⟩ else runMax k).1 =
              max (runMax k).1 (ρ.weights (k + 1))
            split_ifs with hle
            · exact (max_eq_right hle).symm
            · exact (max_eq_left (le_of_not_ge hle)).symm
    }
    obtain ⟨y, _, hy⟩ := valSup_mem_of_finite_range (A.run_weights_mem ρ)
    obtain ⟨i₀, hi₀⟩ := (le_valSup_iff_of_finite_range (A.run_weights_mem ρ) (y : ℝ)).mp
      (by rw [hy])
    have hge : (y : ℝ) ≤ valLimSup ρ'.weights := by
      rw [le_valLimSup_iff_of_finite_range ((A.supToLimSup).run_weights_mem ρ'),
        Filter.frequently_atTop]
      intro N
      refine ⟨max N i₀, le_max_left _ _, ?_⟩
      exact hi₀.trans (Rat.cast_le.mpr ((hrunMax_ge_self i₀).trans
        (hrunMax_mono (le_max_right N i₀))))
    rw [hy]
    exact hge.trans ((A.supToLimSup).le_eval_of_run valBounded_valLimSup ρ')

/-- Polynomial-size translation of an `Inf` automaton into an equivalent `LimSup` automaton
(`main.tex:660`): tracks the running minimum weight and emits it at every step. -/
noncomputable def infToLimSup [Fintype Q] [Fintype α] (A : QuantAutomaton α Q) :
    QuantAutomaton α (ExtremumState A) where
  init := (A.init, none)
  delta s a := by
    classical
    exact (A.delta s.1 a).attach.image fun p ↦
      let m' : { x : ℚ // x ∈ A.weights } :=
        match s.2 with
        | none => ⟨p.1.1, A.mem_weights_of_mem_delta p.2⟩
        | some m => if p.1.1 ≤ m.1 then ⟨p.1.1, A.mem_weights_of_mem_delta p.2⟩ else m
      (m'.1, (p.1.2, some m'))
  total s a := by
    classical
    obtain ⟨p, hp⟩ := A.total s.1 a
    exact ⟨_, Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩⟩

private lemma mem_infToLimSup_delta [Fintype Q] [Fintype α] (A : QuantAutomaton α Q)
    {s s' : ExtremumState A} {a : α} {y : ℚ} :
    (y, s') ∈ (A.infToLimSup).delta s a ↔
      ∃ (x : ℚ) (hx : (x, s'.1) ∈ A.delta s.1 a),
        s'.2 = some (match s.2 with
          | none => ⟨x, A.mem_weights_of_mem_delta hx⟩
          | some m => if x ≤ m.1 then ⟨x, A.mem_weights_of_mem_delta hx⟩ else m) ∧
        y = match s.2 with
          | none => x
          | some m => min m.1 x := by
  classical
  simp only [infToLimSup, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Prod.exists]
  constructor
  · rintro ⟨x, q', hx, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hy, hs'⟩
    have hq' : q' = s'.1 := congrArg Prod.fst hs'
    subst hq'
    refine ⟨x, hx, (congrArg Prod.snd hs').symm, ?_⟩
    rw [← hy]
    cases s.2 with
    | none => rfl
    | some m =>
      dsimp only
      split_ifs with hle
      · exact (min_eq_right hle).symm
      · exact (min_eq_left (le_of_not_ge hle)).symm
  · rintro ⟨x, hx, hm, hy⟩
    refine ⟨x, s'.1, hx, Prod.ext ?_ (Prod.ext rfl hm.symm)⟩
    rw [hy]
    cases s.2 with
    | none => rfl
    | some m =>
      dsimp only
      split_ifs with hle
      · exact (min_eq_right hle).symm
      · exact (min_eq_left (le_of_not_ge hle)).symm

/-- `infToLimSup A` under `LimSup` computes the exact same function as `A` under `Inf`
(`main.tex:660`). -/
theorem eval_infToLimSup_eq [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (w : ωSequence α) :
    (A.infToLimSup).eval valLimSup w = A.eval valInf w := by
  classical
  apply le_antisymm
  · refine (A.infToLimSup).eval_le_of_forall_run fun ρ ↦ ?_
    have hstep : ∀ i, ∃ (x : ℚ) (hx : (x, (ρ.states (i + 1)).1) ∈ A.delta (ρ.states i).1 (w i)),
        (ρ.states (i + 1)).2 = some (match (ρ.states i).2 with
          | none => ⟨x, A.mem_weights_of_mem_delta hx⟩
          | some m => if x ≤ m.1 then ⟨x, A.mem_weights_of_mem_delta hx⟩ else m) ∧
        ρ.weights i = match (ρ.states i).2 with
          | none => x
          | some m => min m.1 x := fun i ↦ (A.mem_infToLimSup_delta).mp (ρ.step i)
    let ρA : A.Run w := {
      states := fun i ↦ (ρ.states i).1
      weights := fun i ↦ (hstep i).choose
      start := congrArg Prod.fst ρ.start
      step := fun i ↦ (hstep i).choose_spec.1
    }
    obtain ⟨y, _, hy⟩ := valInf_mem_of_finite_range (A.run_weights_mem ρA)
    -- Some index `i₀` attains `ρA.weights i₀ = y`, after which the running minimum stays `≤ y`.
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, ρA.weights i₀ ≤ y := by
      by_contra hall
      push Not at hall
      let S : Finset ℚ := A.weights.filter (y < ·)
      have hSne : S.Nonempty := ⟨ρA.weights 0, Finset.mem_filter.mpr
        ⟨A.run_weights_mem ρA 0, hall 0⟩⟩
      let c := S.min' hSne
      have hc_gt : y < c := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hge_c : (c : ℝ) ≤ valInf ρA.weights :=
        (le_valInf_iff_of_finite_range (A.run_weights_mem ρA) _).mpr fun i ↦
          Rat.cast_le.mpr (Finset.min'_le S _ (Finset.mem_filter.mpr
            ⟨A.run_weights_mem ρA i, hall i⟩))
      rw [hy] at hge_c
      exact not_lt.mpr (Rat.cast_le.mp hge_c) hc_gt
    have hstate_le : ∀ n ≥ i₀ + 1, ∃ m, (ρ.states n).2 = some m ∧ m.1 ≤ y := by
      have hbase_opt : ∀ (o : Option { z : ℚ // z ∈ A.weights }) (x : ℚ) (hx : x ∈ A.weights),
          x ≤ y → ∃ m₁ : { z : ℚ // z ∈ A.weights },
            some (match o with
              | none => (⟨x, hx⟩ : { z : ℚ // z ∈ A.weights })
              | some m => if x ≤ m.1 then ⟨x, hx⟩ else m) = some m₁ ∧ m₁.1 ≤ y := by
        intro o x hx hxy
        cases o with
        | none => exact ⟨⟨x, hx⟩, rfl, hxy⟩
        | some m =>
          refine ⟨_, rfl, ?_⟩
          dsimp only
          split_ifs with hle
          · exact hxy
          · exact (le_of_not_ge hle).trans hxy
      have hsucc_opt : ∀ (o : Option { z : ℚ // z ∈ A.weights }) (x : ℚ) (hx : x ∈ A.weights)
          (m₀ : { z : ℚ // z ∈ A.weights }), o = some m₀ → m₀.1 ≤ y →
          ∃ m₁ : { z : ℚ // z ∈ A.weights },
            some (match o with
              | none => (⟨x, hx⟩ : { z : ℚ // z ∈ A.weights })
              | some m => if x ≤ m.1 then ⟨x, hx⟩ else m) = some m₁ ∧ m₁.1 ≤ y := by
        intro o x hx m₀ ho hmy
        rw [ho]
        refine ⟨_, rfl, ?_⟩
        dsimp only
        split_ifs with hle
        · exact hle.trans hmy
        · exact hmy
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        rw [(hstep i₀).choose_spec.2.1]
        exact hbase_opt (ρ.states i₀).2 (hstep i₀).choose
          (A.mem_weights_of_mem_delta (hstep i₀).choose_spec.1) hi₀
      | succ k _ ih =>
        obtain ⟨m, hm, hmy⟩ := ih
        rw [(hstep k).choose_spec.2.1]
        exact hsucc_opt (ρ.states k).2 (hstep k).choose
          (A.mem_weights_of_mem_delta (hstep k).choose_spec.1) m hm hmy
    have hev_le : ∀ᶠ i in atTop, (ρ.weights i : ℝ) ≤ (y : ℝ) :=
      Filter.eventually_atTop.mpr ⟨i₀ + 1, fun i hi ↦ Rat.cast_le.mpr (by
        obtain ⟨m, hm, hmy⟩ := hstate_le i hi
        have hopt : ∀ (o : Option { z : ℚ // z ∈ A.weights }) (x : ℚ),
            o = some m → (match o with | none => x | some m' => min m'.1 x) ≤ y := by
          intro o x ho
          rw [ho]
          exact (min_le_left _ _).trans hmy
        rw [(hstep i).choose_spec.2.2]
        exact hopt (ρ.states i).2 (hstep i).choose hm)⟩
    have hlim_le : valLimSup ρ.weights ≤ (y : ℝ) :=
      valLimSup_le_of_eventually_le ((A.infToLimSup).run_seqBounded ρ) hev_le
    exact hlim_le.trans (hy ▸ A.le_eval_of_run valBounded_valInf ρA)
  · refine A.eval_le_of_forall_run fun ρ ↦ ?_
    let runMin : ℕ → { x : ℚ // x ∈ A.weights } :=
      Nat.rec ⟨ρ.weights 0, A.run_weights_mem ρ 0⟩ fun n prev ↦
        if ρ.weights (n + 1) ≤ prev.1 then ⟨ρ.weights (n + 1), A.run_weights_mem ρ (n + 1)⟩
        else prev
    obtain ⟨y, _, hy⟩ := valInf_mem_of_finite_range (A.run_weights_mem ρ)
    have hge_y : ∀ i, y ≤ ρ.weights i := fun i ↦
      Rat.cast_le.mp ((le_valInf_iff_of_finite_range (A.run_weights_mem ρ) (y : ℝ)).mp
        (by rw [hy]) i)
    have hrunMin_ge : ∀ n, y ≤ (runMin n).1 := by
      intro n
      induction n with
      | zero => exact hge_y 0
      | succ k ih =>
        change y ≤ (if ρ.weights (k + 1) ≤ (runMin k).1
          then ⟨ρ.weights (k + 1), A.run_weights_mem ρ (k + 1)⟩ else runMin k).1
        split_ifs
        · exact hge_y (k + 1)
        · exact ih
    let ρ' : (A.infToLimSup).Run w := {
      states := fun n ↦ match n with
        | 0 => (A.init, none)
        | k + 1 => (ρ.states (k + 1), some (runMin k))
      weights := fun n ↦ (runMin n).1
      start := rfl
      step := fun i ↦ by
        rw [A.mem_infToLimSup_delta]
        cases i with
        | zero =>
          refine ⟨ρ.weights 0, by simpa [ρ.start] using ρ.step 0, rfl, rfl⟩
        | succ k =>
          refine ⟨ρ.weights (k + 1), ρ.step (k + 1), rfl, ?_⟩
          · change (if ρ.weights (k + 1) ≤ (runMin k).1
              then ⟨ρ.weights (k + 1), A.run_weights_mem ρ (k + 1)⟩ else runMin k).1 =
              min (runMin k).1 (ρ.weights (k + 1))
            split_ifs with hle
            · exact (min_eq_right hle).symm
            · exact (min_eq_left (le_of_not_ge hle)).symm
    }
    have hge : (y : ℝ) ≤ valLimSup ρ'.weights := by
      rw [le_valLimSup_iff_of_finite_range ((A.infToLimSup).run_weights_mem ρ'),
        Filter.frequently_atTop]
      intro N
      exact ⟨N, le_rfl, Rat.cast_le.mpr (hrunMin_ge N)⟩
    rw [hy]
    exact hge.trans ((A.infToLimSup).le_eval_of_run valBounded_valLimSup ρ')

/-- State space for the polynomial-size `LimInf`-to-`LimSup` translation:
`none` is a permanent sink emitting `minWeight`, `some (Sum.inl q)` is the waiting phase, and
`some (Sum.inr (q, v))` locks in the guessed eventual threshold `v ∈ A.weights`. -/
abbrev LimInfToLimSupState [Fintype Q] [Fintype α] (A : QuantAutomaton α Q) :=
  Option (Q ⊕ (Q × { x : ℚ // x ∈ A.weights }))

/-- Polynomial-size translation of a `LimInf` automaton into an equivalent `LimSup` automaton
(`main.tex:660`). -/
noncomputable def limInfToLimSup [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) : QuantAutomaton α (LimInfToLimSupState A) where
  init := some (Sum.inl A.init)
  delta s a := by
    classical
    exact match s with
    | none => {(A.minWeight, none)}
    | some (Sum.inl q) =>
      ((A.delta q a).image fun p ↦ (A.minWeight, some (Sum.inl p.2))) ∪
        ((A.delta q a).biUnion fun p ↦
          (A.weights.attach.filter fun v ↦ v.1 ≤ p.1).image fun v ↦
            (v.1, some (Sum.inr (p.2, v))))
    | some (Sum.inr (q, v)) =>
      (A.delta q a).image fun p ↦
        if v.1 ≤ p.1 then (v.1, some (Sum.inr (p.2, v))) else (A.minWeight, none)
  total s a := by
    classical
    cases s with
    | none => exact Finset.singleton_nonempty _
    | some s' =>
      cases s' with
      | inl q =>
        obtain ⟨p, hp⟩ := A.total q a
        exact ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)⟩
      | inr qv =>
        obtain ⟨p, hp⟩ := A.total qv.1 a
        exact ⟨_, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩

private lemma mem_limInfToLimSup_delta_none [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {a : α} {y : ℚ} {s' : LimInfToLimSupState A} :
    (y, s') ∈ (A.limInfToLimSup).delta none a ↔ y = A.minWeight ∧ s' = none := by
  classical
  simp [limInfToLimSup]

private lemma mem_limInfToLimSup_delta_inl [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {q : Q} {a : α} {y : ℚ} {s' : LimInfToLimSupState A} :
    (y, s') ∈ (A.limInfToLimSup).delta (some (Sum.inl q)) a ↔
      (y = A.minWeight ∧ ∃ q' x, (x, q') ∈ A.delta q a ∧ s' = some (Sum.inl q')) ∨
      (∃ (q' : Q) (x : ℚ) (v : { w : ℚ // w ∈ A.weights }),
        (x, q') ∈ A.delta q a ∧ v.1 ≤ x ∧ y = v.1 ∧ s' = some (Sum.inr (q', v))) := by
  classical
  simp only [limInfToLimSup, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_filter, Finset.mem_attach, true_and, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro (⟨x, q', hx, rfl, rfl⟩ | ⟨x, q', hx, v, hvx, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, q', x, hx, rfl⟩
    · exact Or.inr ⟨q', x, v, hx, hvx, rfl, rfl⟩
  · rintro (⟨rfl, q', x, hx, rfl⟩ | ⟨q', x, v, hx, hvx, rfl, rfl⟩)
    · exact Or.inl ⟨x, q', hx, rfl, rfl⟩
    · exact Or.inr ⟨x, q', hx, v, hvx, rfl, rfl⟩

private lemma mem_limInfToLimSup_delta_inr [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {q : Q} {v : { w : ℚ // w ∈ A.weights }} {a : α} {y : ℚ}
    {s' : LimInfToLimSupState A} :
    (y, s') ∈ (A.limInfToLimSup).delta (some (Sum.inr (q, v))) a ↔
      ∃ x q', (x, q') ∈ A.delta q a ∧
        ((v.1 ≤ x ∧ y = v.1 ∧ s' = some (Sum.inr (q', v))) ∨
         (¬ v.1 ≤ x ∧ y = A.minWeight ∧ s' = none)) := by
  classical
  simp only [limInfToLimSup, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨x, q', hx, heq⟩
    refine ⟨x, q', hx, ?_⟩
    by_cases hvx : v.1 ≤ x
    · simp only [hvx, ↓reduceIte, Prod.mk.injEq] at heq
      exact Or.inl ⟨hvx, heq.1.symm, heq.2.symm⟩
    · simp only [hvx, ↓reduceIte, Prod.mk.injEq] at heq
      exact Or.inr ⟨hvx, heq.1.symm, heq.2.symm⟩
  · rintro ⟨x, q', hx, ⟨hvx, rfl, rfl⟩ | ⟨hvx, rfl, rfl⟩⟩
    · exact ⟨x, q', hx, by simp [hvx]⟩
    · exact ⟨x, q', hx, by simp [hvx]⟩

/-- `limInfToLimSup A` under `LimSup` computes the exact same function as `A` under `LimInf`
(`main.tex:660`). -/
theorem eval_limInfToLimSup_eq [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) (w : ωSequence α) :
    (A.limInfToLimSup).eval valLimSup w = A.eval valLimInf w := by
  classical
  apply le_antisymm
  · refine (A.limInfToLimSup).eval_le_of_forall_run fun ρ ↦ ?_
    obtain ⟨y, _, hy, hfreq_y, _⟩ :=
      valLimSup_mem_and_iff_of_finite_range ((A.limInfToLimSup).run_weights_mem ρ)
    rw [hy]
    by_cases hymin : y ≤ A.minWeight
    · obtain ⟨ρA⟩ := A.run_nonempty w
      have hmin_le : (A.minWeight : ℝ) ≤ valLimInf ρA.weights :=
        (valLimInf_bounds (A.run_seqBounded ρA)).1
      exact ((Rat.cast_le.mpr hymin).trans hmin_le).trans
        (A.le_eval_of_run valBounded_valLimInf ρA)
    · push Not at hymin
      -- `ρ` can never enter the `none` sink (which emits `A.minWeight < y` forever).
      have hne_none : ∀ n, ρ.states n ≠ none := by
        intro n hnone
        have hall_none : ∀ k ≥ n, ρ.states k = none ∧ ρ.weights k = A.minWeight := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base =>
            have hst := ρ.step n
            rw [hnone, A.mem_limInfToLimSup_delta_none] at hst
            exact ⟨hnone, hst.1⟩
          | succ m hm ih =>
            have hstepm := ρ.step m
            rw [ih.1, A.mem_limInfToLimSup_delta_none] at hstepm
            have hstep1 := ρ.step (m + 1)
            rw [hstepm.2, A.mem_limInfToLimSup_delta_none] at hstep1
            exact ⟨hstepm.2, hstep1.1⟩
        obtain ⟨k, hk, hky⟩ := (Filter.frequently_atTop.mp hfreq_y) n
        have hkw := (hall_none k hk).2
        rw [hky] at hkw
        exact hymin.ne' hkw
      -- Pick a step `N` where `ρ.weights N = y > A.minWeight`; then `ρ.states (N + 1)` must be in
      -- `some (Sum.inr (_, v))` with `v.1 = y`, and stays in `Sum.inr (_, v)` forever!
      obtain ⟨N, _, hNy⟩ := (Filter.frequently_atTop.mp hfreq_y) 0
      have hN_inr : ∃ (q' : Q) (v : { z : ℚ // z ∈ A.weights }),
          ρ.states (N + 1) = some (Sum.inr (q', v)) ∧ v.1 = y := by
        have hst := ρ.step N
        cases hsN : ρ.states N with
        | none => exact False.elim (hne_none N hsN)
        | some sN =>
          rw [hsN] at hst
          cases sN with
          | inl q =>
            rcases (A.mem_limInfToLimSup_delta_inl).mp hst with
                ⟨hwm, _⟩ | ⟨q', _, v, _, _, hwv, hs'⟩
            · rw [hNy] at hwm; exact False.elim (hymin.ne' hwm)
            · exact ⟨q', v, hs', (hNy.symm.trans hwv).symm⟩
          | inr qv =>
            obtain ⟨_, q', _, ⟨_, hwv, hs'⟩ | ⟨_, hwm, _⟩⟩ :=
              (A.mem_limInfToLimSup_delta_inr).mp hst
            · exact ⟨q', qv.2, hs', (hNy.symm.trans hwv).symm⟩
            · rw [hNy] at hwm; exact False.elim (hymin.ne' hwm)
      obtain ⟨qN, v, hstN, hvy⟩ := hN_inr
      -- Once in `some (Sum.inr (_, v))`, `ρ` remains there for all `k ≥ N + 1`.
      have hstay : ∀ k ≥ N + 1, ∃ q, ρ.states k = some (Sum.inr (q, v)) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact ⟨qN, hstN⟩
        | succ m _ ih =>
          obtain ⟨qm, hqm⟩ := ih
          have hst := ρ.step m
          rw [hqm, A.mem_limInfToLimSup_delta_inr] at hst
          obtain ⟨_, q', _, ⟨_, _, hs'⟩ | ⟨_, _, hs'⟩⟩ := hst
          · exact ⟨q', hs'⟩
          · exact False.elim (hne_none (m + 1) hs')
      -- Project `ρ` to a run `ρA : A.Run w` whose weights are `≥ y` for all `k ≥ N + 1`.
      let projQ : LimInfToLimSupState A → Q
        | none => A.init
        | some (Sum.inl q) => q
        | some (Sum.inr (q, _)) => q
      have hstepA : ∀ i, ∃ x, (x, projQ (ρ.states (i + 1))) ∈ A.delta (projQ (ρ.states i)) (w i) ∧
          (N + 1 ≤ i → y ≤ x) := by
        intro i
        have hst := ρ.step i
        cases hsi : ρ.states i with
        | none => exact False.elim (hne_none i hsi)
        | some si =>
          rw [hsi] at hst
          cases si with
          | inl q =>
            have hlt : ¬ N + 1 ≤ i := by
              intro hge
              obtain ⟨q', hq'⟩ := hstay i hge
              rw [hsi] at hq'
              exact absurd (Option.some.inj hq') (by simp)
            rcases (A.mem_limInfToLimSup_delta_inl).mp hst with
                ⟨_, q', x, hx, hs'⟩ | ⟨q', x, _, hx, _, _, hs'⟩
            · exact ⟨x, by simpa [projQ, hs'] using hx, fun h ↦ False.elim (hlt h)⟩
            · exact ⟨x, by simpa [projQ, hs'] using hx, fun h ↦ False.elim (hlt h)⟩
          | inr qv =>
            obtain ⟨x, q', hx, ⟨hvx, _, hs'⟩ | ⟨_, _, hs'⟩⟩ :=
              (A.mem_limInfToLimSup_delta_inr).mp hst
            · refine ⟨x, by simpa [projQ, hs'] using hx, fun hge ↦ ?_⟩
              obtain ⟨qi, hqi⟩ := hstay i hge
              rw [hsi] at hqi
              have hv_eq : qv.2 = v := (Prod.mk.inj (Sum.inr.inj (Option.some.inj hqi))).2
              rw [← hvy, ← hv_eq]
              exact hvx
            · exact False.elim (hne_none (i + 1) hs')
      let ρA : A.Run w := {
        states := fun i ↦ projQ (ρ.states i)
        weights := fun i ↦ (hstepA i).choose
        start := by
          have h0 : ρ.states 0 = some (Sum.inl A.init) := ρ.start
          simp [projQ, h0]
        step := fun i ↦ (hstepA i).choose_spec.1
      }
      have hge_liminf : (y : ℝ) ≤ valLimInf ρA.weights := by
        rw [le_valLimInf_iff_of_finite_range (A.run_weights_mem ρA), Filter.eventually_atTop]
        exact ⟨N + 1, fun i hi ↦ Rat.cast_le.mpr ((hstepA i).choose_spec.2 hi)⟩
      exact hge_liminf.trans (A.le_eval_of_run valBounded_valLimInf ρA)
  · refine A.eval_le_of_forall_run fun ρ ↦ ?_
    obtain ⟨y, hyW, hy, _, hev_y⟩ :=
      valLimInf_mem_and_iff_of_finite_range (A.run_weights_mem ρ)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_y
    let v : { z : ℚ // z ∈ A.weights } := ⟨y, hyW⟩
    let ρ' : (A.limInfToLimSup).Run w := {
      states := fun i ↦
        if i ≤ N then some (Sum.inl (ρ.states i)) else some (Sum.inr (ρ.states i, v))
      weights := fun i ↦ if i < N then A.minWeight else y
      start := by simp [limInfToLimSup, ρ.start]
      step := fun i ↦ by
        by_cases hi : i < N
        · have h1 : i ≤ N := hi.le
          have h2 : i + 1 ≤ N := hi
          simp only [h1, h2, hi, ↓reduceIte]
          exact (A.mem_limInfToLimSup_delta_inl).mpr
            (Or.inl ⟨rfl, ρ.states (i + 1), ρ.weights i, ρ.step i, rfl⟩)
        · push Not at hi
          by_cases heq : i = N
          · subst heq
            have h1 : i ≤ i := le_rfl
            have h2 : ¬ i + 1 ≤ i := by omega
            have h3 : ¬ i < i := lt_irrefl i
            simp only [h1, h2, h3, ↓reduceIte]
            exact (A.mem_limInfToLimSup_delta_inl).mpr
              (Or.inr ⟨ρ.states (i + 1), ρ.weights i, v, ρ.step i, hN i le_rfl, rfl, rfl⟩)
          · have h1 : ¬ i ≤ N := by omega
            have h2 : ¬ i + 1 ≤ N := by omega
            have h3 : ¬ i < N := by omega
            simp only [h1, h2, h3, ↓reduceIte]
            exact (A.mem_limInfToLimSup_delta_inr).mpr
              ⟨ρ.weights i, ρ.states (i + 1), ρ.step i, Or.inl ⟨hN i hi, rfl, rfl⟩⟩
    }
    have hge : (y : ℝ) ≤ valLimSup ρ'.weights := by
      rw [le_valLimSup_iff_of_finite_range ((A.limInfToLimSup).run_weights_mem ρ'),
        Filter.frequently_atTop]
      intro M
      refine ⟨max M N, le_max_left _ _, ?_⟩
      have hnot : ¬ max M N < N := not_lt.mpr (le_max_right M N)
      change (y : ℝ) ≤ ((if max M N < N then A.minWeight else y : ℚ) : ℝ)
      simp only [hnot, ↓reduceIte, le_rfl]
    rw [hy]
    exact hge.trans ((A.limInfToLimSup).le_eval_of_run valBounded_valLimSup ρ')

end QuantAutomaton

end Papers.arxiv_2409_03569
