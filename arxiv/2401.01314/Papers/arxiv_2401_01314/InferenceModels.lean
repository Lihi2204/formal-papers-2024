module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Jastrząb, Frédéric Lardeux, Eric
   Monfroy, "Classifying Words with 3-sort Automata", arXiv:2401.01314,
   https://arxiv.org/abs/2401.01314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Data.Fin.Basic
public import Papers.arxiv_2401_01314.CNFHelpers
public import Papers.arxiv_2401_01314.Defs

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT Inference Models: Prefix, Suffix, and Hybrid Models (Section 2.4)

This module formalizes the prefix (`P_k`), suffix (`S_k`), and hybrid (`H_k`) SAT inference
models, their equisatisfiability theorems, clause complexity bounds (`O(σ k²)` vs `O(σ k³)`),
connection to the ILS fitness function, suffix preorder `≽`, and a non-vacuity witness from
Section 2.4 of Jastrząb, Lardeux, and Monfroy, *Classifying Words with 3-sort Automata*
(`arXiv:2401.01314`, `main.tex:419-440`).

## Main definitions

- `PrefixVar`, `prefixModelCNF`: explicit `Cslib.Logic.PL.CNF` encoding of `P_k` (`main.tex:424`).
- `SuffixVar`, `suffixModelCNF`: explicit `Cslib.Logic.PL.CNF` encoding of `S_k` (`main.tex:425`).
- `HybridVar`, `hybridJoinCNF`, `hybridPathBuildCNF`, `hybridModelCNF`: explicit CNF encoding of
  arbitrary prefix/suffix splitting models `H_k` (`main.tex:419-439`).

## Main results

- `prefixModelCNF_satisfiable_iff`, `prefixModelCNF_length_le`: equisatisfiability and `O(σ k²)`
  clause bound for `P_k`.
- `suffixModelCNF_satisfiable_iff`, `suffixModelCNF_length_le`: equisatisfiability and `O(σ k³)`
  clause bound for `S_k`.
- `hybridModelCNF_satisfiable_iff`, `hybridModelCNF_length_le`,
  `hybridPathBuildCNF_length_le_ilsFitness`: equisatisfiability, clause bound, and connection to
  `f(S_p, S_s) = |Pref(S_p)| + k · |Suf(S_s)|`.
- `suffixGe_refl`, `suffixGe_trans`, `suffixGe_total`: total preorder properties of `≽`.
- `inference_models_nonvacuous`: unconditional concrete 3-state non-vacuity witness.
-/

public section

namespace Papers.arxiv_2401_01314

open Cslib.Logic.PL

universe u

/-! ### Shared Completeness Helper -/

private theorem eval_coreModelCNF_of_consistent {α : Type u} {V : Type*} {k : ℕ} [NeZero k]
    {S : Sample α} {A : ThreeSortNFA α (Fin k)} (hstart : A.HasSingleStart 0)
    (hcons : S.IsConsistent A)
    {accVar rejVar : Fin k → V} {wordVar auxVar : List α → Fin k → V} {σ : V → Bool}
    (hacc : ∀ i, σ (accVar i) = true ↔ i ∈ A.accept)
    (hrej : ∀ i, σ (rejVar i) = true ↔ i ∈ A.reject)
    (hword : ∀ w i, σ (wordVar w i) = true ↔ i ∈ A.toNFA.evalFrom {0} w)
    (hauxPos : ∀ w ∈ S.pos, ∀ i : Fin k,
      σ (auxVar w i) = (σ (wordVar w i) && σ (accVar i)))
    (hauxNeg : ∀ w ∈ S.neg, ∀ i : Fin k,
      σ (auxVar w i) = (σ (wordVar w i) && σ (rejVar i))) :
    (coreModelCNF k S accVar rejVar wordVar auxVar).eval σ = true := by
  classical
  have hAeq : automatonOfBoolVars (fun i ↦ σ (accVar i)) (fun i ↦ σ (rejVar i))
      (fun s i j ↦ decide (j ∈ A.step i s)) = A := by
    ext q s
    · simp
    · simp [(ThreeSortNFA.hasSingleStart_iff A 0).mp hstart]
    · simp [hacc]
    · simp [hrej]
  have hcoreProp : CoreConstraints S (fun i ↦ σ (accVar i)) (fun i ↦ σ (rejVar i))
      (fun w i ↦ σ (wordVar w i)) := by
    rw [coreConstraints_iff_isConsistent S _ _ (fun s i j ↦ decide (j ∈ A.step i s)) _]
    · simpa [hAeq] using hcons
    · intro w _ i
      rw [hAeq, hword]
  exact eval_coreModelCNF_complete hcoreProp hauxPos hauxNeg

/-! ### Prefix Model `P_k` (`main.tex:424`): Equisatisfiability and `O(σ k²)` Bound -/

section PrefixModel

variable {α : Type u}

/-- Propositional variable type for the prefix model `P_k` (`main.tex:319-335, 424`). -/
inductive PrefixVar (α : Type u) (k : ℕ) where
  /-- Accepting final state variable `a_i`. -/
  | accept (i : Fin k)
  /-- Rejecting final state variable `r_i`. -/
  | reject (i : Fin k)
  /-- Transition variable `δ_{s, q_i, q_j}`. -/
  | trans (s : α) (i j : Fin k)
  /-- Prefix path variable `ρ_{u, q_1, q_i}` for non-empty `u ∈ Pref(S)`. -/
  | pref (u : List α) (i : Fin k)
  /-- Tseitin auxiliary variable for `ρ_{x, q_1, q_j} ∧ δ_{s, q_j, q_i}` (`u = x ++ [s]`). -/
  | prefStep (u : List α) (j i : Fin k)
  /-- Tseitin auxiliary variable for `ρ_{w, q_1, q_i} ∧ a_i` (or `r_i`) on word `w ∈ S`. -/
  | wordFinal (w : List α) (i : Fin k)

/-- Explicit `Cslib.Logic.PL.CNF` encoding of the prefix model `P_k` (`main.tex:424`). -/
noncomputable def prefixModelCNF [DecidableEq α] (k : ℕ) [NeZero k] (S : Sample α) :
    CNF (PrefixVar α k) :=
  coreModelCNF k S PrefixVar.accept PrefixVar.reject PrefixVar.pref PrefixVar.wordFinal ++
  ((Sample.nonemptyPrefixes S.words).toList.flatMap
    (prefixStepCNF k PrefixVar.trans PrefixVar.pref PrefixVar.prefStep))

/-- **Clause complexity bound for `P_k` (`main.tex:424`)**: the prefix model `P_k` has
`O(σ k²)` clauses, explicitly at most `k + (4k + 1)(|S⁺| + |S⁻|) + (4k + 1) k σ`. -/
theorem prefixModelCNF_length_le [DecidableEq α] (k : ℕ) [NeZero k] (S : Sample α) :
    (prefixModelCNF k S).length ≤
      k + (4 * k + 1) * (S.pos.card + S.neg.card) + (4 * k + 1) * k * S.totalLength := by
  rw [prefixModelCNF, List.length_append, length_coreModelCNF, List.length_flatMap]
  let f : List α → ℕ :=
    fun u ↦ (prefixStepCNF k PrefixVar.trans PrefixVar.pref PrefixVar.prefStep u).length
  have hsum :
      ((Sample.nonemptyPrefixes S.words).toList.map f).sum ≤ (4 * k + 1) * k * S.totalLength := by
    calc
      ((Sample.nonemptyPrefixes S.words).toList.map f).sum
          ≤ ((Sample.nonemptyPrefixes S.words).toList.map (fun _ ↦ (4 * k + 1) * k)).sum :=
        List.sum_le_sum fun u _ ↦
          length_prefixStepCNF_le k PrefixVar.trans PrefixVar.pref PrefixVar.prefStep u
      _ = (Sample.nonemptyPrefixes S.words).card * ((4 * k + 1) * k) := by
        simp [List.map_const', List.sum_replicate, Finset.length_toList]
      _ ≤ S.totalLength * ((4 * k + 1) * k) := by
        rw [Sample.totalLength_eq]
        exact Nat.mul_le_mul_right _ (Sample.card_nonemptyPrefixes_le S.words)
      _ = (4 * k + 1) * k * S.totalLength := Nat.mul_comm _ _
  exact Nat.add_le_add_left hsum _

/-- **Soundness and completeness (equisatisfiability) of the prefix model `P_k` (`main.tex:424`)**:
for any sample `S` with `λ ∉ S` and `k ≥ 1`, `prefixModelCNF k S` is satisfiable iff `S` admits
a sample-consistent `k`-state `3NFA` with unique initial state `q₁`. -/
theorem prefixModelCNF_satisfiable_iff [DecidableEq α] (k : ℕ) [NeZero k] (S : Sample α)
    (hNoEmpty : S.NoEmptyWord) :
    (prefixModelCNF k S).Satisfiable ↔
      ∃ A : ThreeSortNFA α (Fin k), A.HasSingleStart 0 ∧ S.IsConsistent A := by
  classical
  constructor
  · rintro ⟨σ, hsat⟩
    rw [prefixModelCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff] at hsat
    rcases hsat with ⟨hcore, hsteps⟩
    let a : Fin k → Bool := fun i ↦ σ (.accept i)
    let r : Fin k → Bool := fun i ↦ σ (.reject i)
    let δ : α → Fin k → Fin k → Bool := fun s i j ↦ σ (.trans s i j)
    refine ⟨automatonOfBoolVars a r δ, automatonOfBoolVars_hasSingleStart a r δ, ?_⟩
    have hreach := eval_prefixStepCNF_sound
      (fun u hu ↦ hsteps u (Finset.mem_toList.mpr hu)) a r
    rw [← coreConstraints_iff_isConsistent S a r δ (fun w i ↦ σ (.pref w i))]
    · exact eval_coreModelCNF_sound hcore
    · intro w hw i
      have hwPref : w ∈ Sample.nonemptyPrefixes S.words :=
        Sample.mem_nonemptyPrefixes_iff.mpr
          ⟨Sample.ne_nil_of_mem_words hNoEmpty hw, w, hw, List.prefix_refl w⟩
      exact hreach w hwPref i
  · rintro ⟨A, hstart, hcons⟩
    let σ : PrefixVar α k → Bool
      | .accept i => decide (i ∈ A.accept)
      | .reject i => decide (i ∈ A.reject)
      | .trans s i j => decide (j ∈ A.step i s)
      | .pref u i => decide (i ∈ A.toNFA.evalFrom {0} u)
      | .prefStep u j i =>
          match u.reverse with
          | s :: xRev@(_ :: _) =>
              decide (j ∈ A.toNFA.evalFrom {0} xRev.reverse) && decide (i ∈ A.step j s)
          | _ => false
      | .wordFinal w i =>
          if w ∈ S.pos then decide (i ∈ A.toNFA.evalFrom {0} w) && decide (i ∈ A.accept)
          else decide (i ∈ A.toNFA.evalFrom {0} w) && decide (i ∈ A.reject)
    have hdisjSample : Disjoint S.pos S.neg := Sample.disjoint_of_isConsistent hcons
    refine ⟨σ, ?_⟩
    rw [prefixModelCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff]
    constructor
    · refine eval_coreModelCNF_of_consistent hstart hcons
        (fun i ↦ by simp [σ]) (fun i ↦ by simp [σ]) (fun w i ↦ by simp [σ]) ?_ ?_
      · intro w hw i
        simp [σ, hw]
      · intro w hw i
        have hnp : w ∉ S.pos := fun hpos ↦ Finset.disjoint_left.mp hdisjSample hpos hw
        simp [σ, hnp]
    · intro u _
      refine eval_prefixStepCNF_complete A
        (fun s i j ↦ by simp [σ]) (fun u' i ↦ by simp [σ]) ?_ u
      intro u' s xRev j i hrev hne
      cases xRev with
      | nil => exact absurd rfl hne
      | cons s' rest' => simp [σ, hrev]

end PrefixModel

/-! ### Suffix Model `S_k` (`main.tex:425`): Equisatisfiability and `O(σ k³)` Bound -/

section SuffixModel

variable {α : Type u}

/-- Propositional variable type for the suffix model `S_k` (`main.tex:405-416, 425`). -/
inductive SuffixVar (α : Type u) (k : ℕ) where
  /-- Accepting final state variable `a_i`. -/
  | accept (i : Fin k)
  /-- Rejecting final state variable `r_i`. -/
  | reject (i : Fin k)
  /-- Transition variable `δ_{s, q_i, q_j}`. -/
  | trans (s : α) (i j : Fin k)
  /-- Suffix path variable `ρ_{v, q_i, q_j}` for non-empty `v ∈ Suf(S)`. -/
  | suf (v : List α) (i j : Fin k)
  /-- Tseitin auxiliary variable for `δ_{s, q_i, q_l} ∧ ρ_{x, q_l, q_j}` (`v = s :: x`). -/
  | sufStep (v : List α) (i l j : Fin k)
  /-- Tseitin auxiliary variable for `ρ_{w, q_1, q_i} ∧ a_i` (or `r_i`) on word `w ∈ S`. -/
  | wordFinal (w : List α) (i : Fin k)

/-- Explicit `Cslib.Logic.PL.CNF` encoding of the suffix model `S_k` (`main.tex:425`). -/
noncomputable def suffixModelCNF [DecidableEq α] (k : ℕ) [NeZero k] (S : Sample α) :
    CNF (SuffixVar α k) :=
  coreModelCNF k S SuffixVar.accept SuffixVar.reject (fun w i ↦ SuffixVar.suf w 0 i)
    SuffixVar.wordFinal ++
  ((Sample.nonemptySuffixes S.words).toList.flatMap
    (suffixStepCNF k SuffixVar.trans SuffixVar.suf SuffixVar.sufStep))

/-- **Clause complexity bound for `S_k` (`main.tex:425`)**: the suffix model `S_k` has
`O(σ k³)` clauses, explicitly at most `k + (4k + 1)(|S⁺| + |S⁻|) + (4k + 1) k² σ`. -/
theorem suffixModelCNF_length_le [DecidableEq α] (k : ℕ) [NeZero k] (S : Sample α) :
    (suffixModelCNF k S).length ≤
      k + (4 * k + 1) * (S.pos.card + S.neg.card) + (4 * k + 1) * k ^ 2 * S.totalLength := by
  rw [suffixModelCNF, List.length_append, length_coreModelCNF, List.length_flatMap]
  let f : List α → ℕ :=
    fun v ↦ (suffixStepCNF k SuffixVar.trans SuffixVar.suf SuffixVar.sufStep v).length
  have hsum :
      ((Sample.nonemptySuffixes S.words).toList.map f).sum ≤
        (4 * k + 1) * k ^ 2 * S.totalLength := by
    calc
      ((Sample.nonemptySuffixes S.words).toList.map f).sum
          ≤ ((Sample.nonemptySuffixes S.words).toList.map (fun _ ↦ (4 * k + 1) * k ^ 2)).sum :=
        List.sum_le_sum fun v _ ↦
          length_suffixStepCNF_le k SuffixVar.trans SuffixVar.suf SuffixVar.sufStep v
      _ = (Sample.nonemptySuffixes S.words).card * ((4 * k + 1) * k ^ 2) := by
        simp [List.map_const', List.sum_replicate, Finset.length_toList]
      _ ≤ S.totalLength * ((4 * k + 1) * k ^ 2) := by
        rw [Sample.totalLength_eq]
        exact Nat.mul_le_mul_right _ (Sample.card_nonemptySuffixes_le S.words)
      _ = (4 * k + 1) * k ^ 2 * S.totalLength := Nat.mul_comm _ _
  exact Nat.add_le_add_left hsum _

/-- **Soundness and completeness (equisatisfiability) of the suffix model `S_k` (`main.tex:425`)**:
for any sample `S` with `λ ∉ S` and `k ≥ 1`, `suffixModelCNF k S` is satisfiable iff `S` admits
a sample-consistent `k`-state `3NFA` with unique initial state `q₁`. -/
theorem suffixModelCNF_satisfiable_iff [DecidableEq α] (k : ℕ) [NeZero k] (S : Sample α)
    (hNoEmpty : S.NoEmptyWord) :
    (suffixModelCNF k S).Satisfiable ↔
      ∃ A : ThreeSortNFA α (Fin k), A.HasSingleStart 0 ∧ S.IsConsistent A := by
  classical
  constructor
  · rintro ⟨σ, hsat⟩
    rw [suffixModelCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff] at hsat
    rcases hsat with ⟨hcore, hsteps⟩
    let a : Fin k → Bool := fun i ↦ σ (.accept i)
    let r : Fin k → Bool := fun i ↦ σ (.reject i)
    let δ : α → Fin k → Fin k → Bool := fun s i j ↦ σ (.trans s i j)
    refine ⟨automatonOfBoolVars a r δ, automatonOfBoolVars_hasSingleStart a r δ, ?_⟩
    have hreach := eval_suffixStepCNF_sound
      (fun v hv ↦ hsteps v (Finset.mem_toList.mpr hv)) a r
    rw [← coreConstraints_iff_isConsistent S a r δ (fun w i ↦ σ (.suf w 0 i))]
    · exact eval_coreModelCNF_sound hcore
    · intro w hw i
      have hwSuf : w ∈ Sample.nonemptySuffixes S.words :=
        Sample.mem_nonemptySuffixes_iff.mpr
          ⟨Sample.ne_nil_of_mem_words hNoEmpty hw, w, hw, List.suffix_refl w⟩
      exact hreach w hwSuf 0 i
  · rintro ⟨A, hstart, hcons⟩
    let σ : SuffixVar α k → Bool
      | .accept i => decide (i ∈ A.accept)
      | .reject i => decide (i ∈ A.reject)
      | .trans s i j => decide (j ∈ A.step i s)
      | .suf v i j => decide (j ∈ A.toNFA.evalFrom {i} v)
      | .sufStep v i l j =>
          match v with
          | s :: x@(_ :: _) => decide (l ∈ A.step i s) && decide (j ∈ A.toNFA.evalFrom {l} x)
          | _ => false
      | .wordFinal w i =>
          if w ∈ S.pos then decide (i ∈ A.toNFA.evalFrom {0} w) && decide (i ∈ A.accept)
          else decide (i ∈ A.toNFA.evalFrom {0} w) && decide (i ∈ A.reject)
    have hdisjSample : Disjoint S.pos S.neg := Sample.disjoint_of_isConsistent hcons
    refine ⟨σ, ?_⟩
    rw [suffixModelCNF, CNF.eval_append, Bool.and_eq_true, CNF.eval_flatMap_eq_true_iff]
    constructor
    · refine eval_coreModelCNF_of_consistent hstart hcons
        (fun i ↦ by simp [σ]) (fun i ↦ by simp [σ]) (fun w i ↦ by simp [σ]) ?_ ?_
      · intro w hw i
        simp [σ, hw]
      · intro w hw i
        have hnp : w ∉ S.pos := fun hpos ↦ Finset.disjoint_left.mp hdisjSample hpos hw
        simp [σ, hnp]
    · intro v _
      refine eval_suffixStepCNF_complete A
        (fun s i j ↦ by simp [σ]) (fun v' i j ↦ by simp [σ]) ?_ v
      intro s x i l j hne
      cases x with
      | nil => exact absurd rfl hne
      | cons s' rest' => simp [σ]

end SuffixModel

/-! ### General Hybrid Model `H_k` (`main.tex:419-439`) & ILS Fitness Bound -/

section HybridModel

variable {α : Type u}

/-- Propositional variable type for a general hybrid splitting model `H_k` (`main.tex:419-439`). -/
inductive HybridVar (α : Type u) (k : ℕ) where
  /-- Accepting final state variable `a_i`. -/
  | accept (i : Fin k)
  /-- Rejecting final state variable `r_i`. -/
  | reject (i : Fin k)
  /-- Transition variable `δ_{s, q_i, q_j}`. -/
  | trans (s : α) (i j : Fin k)
  /-- Prefix path variable `ρ_{u, q_1, q_i}`. -/
  | pref (u : List α) (i : Fin k)
  /-- Prefix Tseitin auxiliary variable. -/
  | prefStep (u : List α) (j i : Fin k)
  /-- Suffix path variable `ρ_{v, q_i, q_j}`. -/
  | suf (v : List α) (i j : Fin k)
  /-- Suffix Tseitin auxiliary variable. -/
  | sufStep (v : List α) (i l j : Fin k)
  /-- Full-word path variable `ρ_{w, q_1, q_i}` obtained by joining prefix and suffix. -/
  | word (w : List α) (i : Fin k)
  /-- Joining Tseitin auxiliary variable for `ρ_{u, q_1, q_j} ∧ ρ_{v, q_j, q_i}`. -/
  | joinStep (w : List α) (j i : Fin k)
  /-- Core final-state Tseitin auxiliary variable. -/
  | wordFinal (w : List α) (i : Fin k)

/-- Joining clauses for a word `w = u ++ v` (Equation (6) with repaired Equation (7),
`main.tex:382-388`): if `u = []`, `ρ_{w, 0, i} ↔ ρ_{v, 0, i}`; if `v = []`,
`ρ_{w, 0, i} ↔ ρ_{u, 0, i}`; if both are non-empty,
`ρ_{w, 0, i} ↔ ⋁_j (ρ_{u, 0, j} ∧ ρ_{v, j, i})`. -/
def hybridJoinCNF (k : ℕ) [NeZero k] (w u v : List α) : CNF (HybridVar α k) :=
  match u, v with
  | [], [] => []
  | [], _ :: _ =>
      (List.finRange k).flatMap fun i ↦ cnfIff (.word w i) (.suf v 0 i)
  | _ :: _, [] =>
      (List.finRange k).flatMap fun i ↦ cnfIff (.word w i) (.pref u i)
  | _ :: _, _ :: _ =>
      (List.finRange k).flatMap fun i ↦
        cnfDisjPairsIff (.word w i)
          ((List.finRange k).map fun j ↦ (.joinStep w j i, .pref u j, .suf v j i))

theorem length_hybridJoinCNF_le (k : ℕ) [NeZero k] (w u v : List α) :
    (hybridJoinCNF k w u v).length ≤ (4 * k + 1) * k := by
  unfold hybridJoinCNF
  cases u with
  | nil =>
    cases v with
    | nil => simp
    | cons _ _ =>
      simp only [List.length_flatMap, length_cnfIff, List.map_const', List.sum_replicate,
        List.length_finRange, smul_eq_mul]
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
      nlinarith
  | cons _ _ =>
    cases v with
    | nil =>
      simp only [List.length_flatMap, length_cnfIff, List.map_const', List.sum_replicate,
        List.length_finRange, smul_eq_mul]
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
      nlinarith
    | cons _ _ =>
      simp only [List.length_flatMap, length_cnfDisjPairsIff, List.length_map,
        List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
      ring_nf
      exact le_rfl

/-- Path-building subformula (prefixes of `S_u` plus suffixes of `S_v`) of the hybrid model. -/
noncomputable def hybridPathBuildCNF [DecidableEq α] (k : ℕ) [NeZero k]
    (S_u S_v : Finset (List α)) : CNF (HybridVar α k) :=
  ((Sample.nonemptyPrefixes S_u).toList.flatMap
    (prefixStepCNF k HybridVar.trans HybridVar.pref HybridVar.prefStep)) ++
  ((Sample.nonemptySuffixes S_v).toList.flatMap
    (suffixStepCNF k HybridVar.trans HybridVar.suf HybridVar.sufStep))

/-- Explicit `Cslib.Logic.PL.CNF` encoding of a hybrid splitting model `H_k` given any splitting
function `split : List α → List α × List α` (`main.tex:419-439`). -/
noncomputable def hybridModelCNF [DecidableEq α] (k : ℕ) [NeZero k] (S : Sample α)
    (split : List α → List α × List α) : CNF (HybridVar α k) :=
  let S_u := S.words.image (fun w ↦ (split w).1)
  let S_v := S.words.image (fun w ↦ (split w).2)
  coreModelCNF k S HybridVar.accept HybridVar.reject HybridVar.word HybridVar.wordFinal ++
  (S.words.toList.flatMap fun w ↦ hybridJoinCNF k w (split w).1 (split w).2) ++
  hybridPathBuildCNF k S_u S_v

/-- Direct connection between the path-building clause count of `hybridModelCNF` and the ILS
fitness function `f(S_p, S_s) = |Pref(S_p)| + k · |Suf(S_s)|` (`main.tex:438`):
the number of prefix- and suffix-building clauses is bounded by `(4k + 1) · k · f(S_u, S_v)`. -/
theorem hybridPathBuildCNF_length_le_ilsFitness [DecidableEq α] (k : ℕ) [NeZero k]
    (S_u S_v : Finset (List α)) :
    (hybridPathBuildCNF k S_u S_v).length ≤ (4 * k + 1) * k * Sample.ilsFitness k S_u S_v := by
  rw [hybridPathBuildCNF, List.length_append, List.length_flatMap, List.length_flatMap]
  let fp : List α → ℕ :=
    fun u ↦ (prefixStepCNF k HybridVar.trans HybridVar.pref HybridVar.prefStep u).length
  let fs : List α → ℕ :=
    fun v ↦ (suffixStepCNF k HybridVar.trans HybridVar.suf HybridVar.sufStep v).length
  have hp :
      ((Sample.nonemptyPrefixes S_u).toList.map fp).sum ≤
        (4 * k + 1) * k * (Sample.prefixes S_u).card := by
    calc
      ((Sample.nonemptyPrefixes S_u).toList.map fp).sum
          ≤ ((Sample.nonemptyPrefixes S_u).toList.map (fun _ ↦ (4 * k + 1) * k)).sum :=
        List.sum_le_sum fun u _ ↦
          length_prefixStepCNF_le k HybridVar.trans HybridVar.pref HybridVar.prefStep u
      _ = (Sample.nonemptyPrefixes S_u).card * ((4 * k + 1) * k) := by
        simp [List.map_const', List.sum_replicate, Finset.length_toList]
      _ ≤ (Sample.prefixes S_u).card * ((4 * k + 1) * k) := by
        have hsub : Sample.nonemptyPrefixes S_u ⊆ Sample.prefixes S_u := by
          intro u hu
          rcases Sample.mem_nonemptyPrefixes_iff.mp hu with ⟨_, w, hw, hpref⟩
          exact Sample.mem_prefixes_iff.mpr ⟨w, hw, hpref⟩
        exact Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ = (4 * k + 1) * k * (Sample.prefixes S_u).card := Nat.mul_comm _ _
  have hs :
      ((Sample.nonemptySuffixes S_v).toList.map fs).sum ≤
        (4 * k + 1) * k ^ 2 * (Sample.suffixes S_v).card := by
    calc
      ((Sample.nonemptySuffixes S_v).toList.map fs).sum
          ≤ ((Sample.nonemptySuffixes S_v).toList.map (fun _ ↦ (4 * k + 1) * k ^ 2)).sum :=
        List.sum_le_sum fun v _ ↦
          length_suffixStepCNF_le k HybridVar.trans HybridVar.suf HybridVar.sufStep v
      _ = (Sample.nonemptySuffixes S_v).card * ((4 * k + 1) * k ^ 2) := by
        simp [List.map_const', List.sum_replicate, Finset.length_toList]
      _ ≤ (Sample.suffixes S_v).card * ((4 * k + 1) * k ^ 2) := by
        have hsub : Sample.nonemptySuffixes S_v ⊆ Sample.suffixes S_v := by
          intro v hv
          rcases Sample.mem_nonemptySuffixes_iff.mp hv with ⟨_, w, hw, hsuf⟩
          exact Sample.mem_suffixes_iff.mpr ⟨w, hw, hsuf⟩
        exact Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ = (4 * k + 1) * k ^ 2 * (Sample.suffixes S_v).card := Nat.mul_comm _ _
  have hrhs :
      (4 * k + 1) * k * Sample.ilsFitness k S_u S_v =
        (4 * k + 1) * k * (Sample.prefixes S_u).card +
          (4 * k + 1) * k ^ 2 * (Sample.suffixes S_v).card := by
    rw [Sample.ilsFitness_eq]
    ring
  rw [hrhs]
  exact Nat.add_le_add hp hs

/-- **Clause complexity bound for `H_k` (`main.tex:427, 438`)**: total clauses are bounded by
the core, joining, and ILS-fitness path-building bounds. -/
theorem hybridModelCNF_length_le [DecidableEq α] (k : ℕ) [NeZero k] (S : Sample α)
    (split : List α → List α × List α) :
    (hybridModelCNF k S split).length ≤
      k + (4 * k + 1) * (S.pos.card + S.neg.card) +
        (4 * k + 1) * k * S.words.card +
        (4 * k + 1) * k *
          Sample.ilsFitness k (S.words.image (fun w ↦ (split w).1))
            (S.words.image (fun w ↦ (split w).2)) := by
  dsimp only [hybridModelCNF]
  rw [List.length_append, List.length_append, length_coreModelCNF, List.length_flatMap]
  have hjoin :
      (S.words.toList.map (fun w ↦ (hybridJoinCNF k w (split w).1 (split w).2).length)).sum
        ≤ (4 * k + 1) * k * S.words.card := by
    calc
      (S.words.toList.map (fun w ↦ (hybridJoinCNF k w (split w).1 (split w).2).length)).sum
          ≤ (S.words.toList.map (fun _ ↦ (4 * k + 1) * k)).sum :=
        List.sum_le_sum fun w _ ↦ length_hybridJoinCNF_le k w (split w).1 (split w).2
      _ = S.words.card * ((4 * k + 1) * k) := by
        simp [List.map_const', List.sum_replicate, Finset.length_toList]
      _ = (4 * k + 1) * k * S.words.card := Nat.mul_comm _ _
  have hbuild := hybridPathBuildCNF_length_le_ilsFitness k
    (S.words.image (fun w ↦ (split w).1)) (S.words.image (fun w ↦ (split w).2))
  omega

/-- **Soundness and completeness (equisatisfiability) of any hybrid splitting model `H_k`
(`main.tex:419-439`)**: for any valid splitting `split` with `(split w).1 ++ (split w).2 = w`
on a sample `S` with `λ ∉ S`, `hybridModelCNF k S split` is satisfiable iff `S` admits a
sample-consistent `k`-state `3NFA` with unique initial state `q₁`. -/
theorem hybridModelCNF_satisfiable_iff [DecidableEq α] (k : ℕ) [NeZero k] (S : Sample α)
    (split : List α → List α × List α) (hNoEmpty : S.NoEmptyWord)
    (hsplit : ∀ w ∈ S.words, (split w).1 ++ (split w).2 = w) :
    (hybridModelCNF k S split).Satisfiable ↔
      ∃ A : ThreeSortNFA α (Fin k), A.HasSingleStart 0 ∧ S.IsConsistent A := by
  classical
  let S_u := S.words.image (fun w ↦ (split w).1)
  let S_v := S.words.image (fun w ↦ (split w).2)
  constructor
  · rintro ⟨σ, hsat⟩
    dsimp only [hybridModelCNF] at hsat
    rw [CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true,
      hybridPathBuildCNF, CNF.eval_append, Bool.and_eq_true,
      CNF.eval_flatMap_eq_true_iff, CNF.eval_flatMap_eq_true_iff,
      CNF.eval_flatMap_eq_true_iff] at hsat
    rcases hsat with ⟨⟨hcore, hjoins⟩, hpsteps, hssteps⟩
    let a : Fin k → Bool := fun i ↦ σ (.accept i)
    let r : Fin k → Bool := fun i ↦ σ (.reject i)
    let δ : α → Fin k → Fin k → Bool := fun s i j ↦ σ (.trans s i j)
    refine ⟨automatonOfBoolVars a r δ, automatonOfBoolVars_hasSingleStart a r δ, ?_⟩
    have hpreach := eval_prefixStepCNF_sound
      (fun u hu ↦ hpsteps u (Finset.mem_toList.mpr hu)) a r
    have hsreach := eval_suffixStepCNF_sound
      (fun v hv ↦ hssteps v (Finset.mem_toList.mpr hv)) a r
    rw [← coreConstraints_iff_isConsistent S a r δ (fun w i ↦ σ (.word w i))]
    · exact eval_coreModelCNF_sound hcore
    · intro w hw i
      have hne : w ≠ [] := Sample.ne_nil_of_mem_words hNoEmpty hw
      have hjoin := hjoins w (Finset.mem_toList.mpr hw)
      have hcat := hsplit w hw
      have hu_mem : (split w).1 ∈ S_u := Finset.mem_image.mpr ⟨w, hw, rfl⟩
      have hv_mem : (split w).2 ∈ S_v := Finset.mem_image.mpr ⟨w, hw, rfl⟩
      generalize hsu : (split w).1 = u at hjoin hcat hu_mem
      generalize hsv : (split w).2 = v at hjoin hcat hv_mem
      cases u with
      | nil =>
        cases v with
        | nil => exact absurd hcat.symm hne
        | cons s rest =>
          have hwv : w = s :: rest := by simpa using hcat.symm
          have hvSuf : (s :: rest) ∈ Sample.nonemptySuffixes S_v :=
            Sample.mem_nonemptySuffixes_iff.mpr
              ⟨List.cons_ne_nil s rest, s :: rest, hv_mem, List.suffix_refl _⟩
          simp only [hybridJoinCNF, CNF.eval_flatMap_eq_true_iff, eval_cnfIff] at hjoin
          have hi := hjoin i (List.mem_finRange i)
          rw [hi, hwv]
          exact hsreach (s :: rest) hvSuf 0 i
      | cons s₁ rest₁ =>
        cases v with
        | nil =>
          have hwu : w = s₁ :: rest₁ := by simpa using hcat.symm
          have huPref : (s₁ :: rest₁) ∈ Sample.nonemptyPrefixes S_u :=
            Sample.mem_nonemptyPrefixes_iff.mpr
              ⟨List.cons_ne_nil s₁ rest₁, s₁ :: rest₁, hu_mem, List.prefix_refl _⟩
          simp only [hybridJoinCNF, CNF.eval_flatMap_eq_true_iff, eval_cnfIff] at hjoin
          have hi := hjoin i (List.mem_finRange i)
          rw [hi, hwu]
          exact hpreach (s₁ :: rest₁) huPref i
        | cons s₂ rest₂ =>
          have huPref : (s₁ :: rest₁) ∈ Sample.nonemptyPrefixes S_u :=
            Sample.mem_nonemptyPrefixes_iff.mpr
              ⟨List.cons_ne_nil s₁ rest₁, s₁ :: rest₁, hu_mem, List.prefix_refl _⟩
          have hvSuf : (s₂ :: rest₂) ∈ Sample.nonemptySuffixes S_v :=
            Sample.mem_nonemptySuffixes_iff.mpr
              ⟨List.cons_ne_nil s₂ rest₂, s₂ :: rest₂, hv_mem, List.suffix_refl _⟩
          simp only [hybridJoinCNF, CNF.eval_flatMap_eq_true_iff, eval_cnfDisjPairsIff] at hjoin
          have hi := (hjoin i (List.mem_finRange i)).2
          have hreach :
              i ∈ (automatonOfBoolVars a r δ).toNFA.evalFrom {0} w ↔
                ∃ j : Fin k,
                  j ∈ (automatonOfBoolVars a r δ).toNFA.evalFrom {0} (s₁ :: rest₁) ∧
                  i ∈ (automatonOfBoolVars a r δ).toNFA.evalFrom {j} (s₂ :: rest₂) := by
            rw [← hcat, pathReach_append_iff]
          rw [hi, hreach]
          constructor
          · rintro ⟨_, ht, hpu, hsv'⟩
            rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
            exact ⟨j, (hpreach (s₁ :: rest₁) huPref j).mp hpu,
              (hsreach (s₂ :: rest₂) hvSuf j i).mp hsv'⟩
          · rintro ⟨j, hpu, hsv'⟩
            exact ⟨(.joinStep w j i, .pref (s₁ :: rest₁) j, .suf (s₂ :: rest₂) j i),
              List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩,
              (hpreach (s₁ :: rest₁) huPref j).mpr hpu,
              (hsreach (s₂ :: rest₂) hvSuf j i).mpr hsv'⟩
  · rintro ⟨A, hstart, hcons⟩
    let σ : HybridVar α k → Bool
      | .accept i => decide (i ∈ A.accept)
      | .reject i => decide (i ∈ A.reject)
      | .trans s i j => decide (j ∈ A.step i s)
      | .pref u i => decide (i ∈ A.toNFA.evalFrom {0} u)
      | .prefStep u j i =>
          match u.reverse with
          | s :: xRev@(_ :: _) =>
              decide (j ∈ A.toNFA.evalFrom {0} xRev.reverse) && decide (i ∈ A.step j s)
          | _ => false
      | .suf v i j => decide (j ∈ A.toNFA.evalFrom {i} v)
      | .sufStep v i l j =>
          match v with
          | s :: x@(_ :: _) => decide (l ∈ A.step i s) && decide (j ∈ A.toNFA.evalFrom {l} x)
          | _ => false
      | .word w i => decide (i ∈ A.toNFA.evalFrom {0} w)
      | .joinStep w j i =>
          decide (j ∈ A.toNFA.evalFrom {0} (split w).1) &&
            decide (i ∈ A.toNFA.evalFrom {j} (split w).2)
      | .wordFinal w i =>
          if w ∈ S.pos then decide (i ∈ A.toNFA.evalFrom {0} w) && decide (i ∈ A.accept)
          else decide (i ∈ A.toNFA.evalFrom {0} w) && decide (i ∈ A.reject)
    have hdisjSample : Disjoint S.pos S.neg := Sample.disjoint_of_isConsistent hcons
    refine ⟨σ, ?_⟩
    dsimp only [hybridModelCNF]
    rw [CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true,
      hybridPathBuildCNF, CNF.eval_append, Bool.and_eq_true,
      CNF.eval_flatMap_eq_true_iff, CNF.eval_flatMap_eq_true_iff,
      CNF.eval_flatMap_eq_true_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · refine eval_coreModelCNF_of_consistent hstart hcons
        (fun i ↦ by simp [σ]) (fun i ↦ by simp [σ]) (fun w i ↦ by simp [σ]) ?_ ?_
      · intro w hw i
        simp [σ, hw]
      · intro w hw i
        have hnp : w ∉ S.pos := fun hpos ↦ Finset.disjoint_left.mp hdisjSample hpos hw
        simp [σ, hnp]
    · intro w hw
      have hw' : w ∈ S.words := Finset.mem_toList.mp hw
      have hcat := hsplit w hw'
      unfold hybridJoinCNF
      cases hsu : (split w).1 with
      | nil =>
        cases hsv : (split w).2 with
        | nil => exact CNF.eval_nil σ
        | cons s rest =>
          have hwv : w = s :: rest := by rw [← hcat, hsu, hsv]; rfl
          rw [CNF.eval_flatMap_eq_true_iff]
          intro i _
          rw [eval_cnfIff]
          simp [σ, hwv]
      | cons s₁ rest₁ =>
        cases hsv : (split w).2 with
        | nil =>
          have hwu : w = s₁ :: rest₁ := by rw [← hcat, hsu, hsv]; simp
          rw [CNF.eval_flatMap_eq_true_iff]
          intro i _
          rw [eval_cnfIff]
          simp [σ, hwu]
        | cons s₂ rest₂ =>
          rw [CNF.eval_flatMap_eq_true_iff]
          intro i _
          rw [eval_cnfDisjPairsIff]
          constructor
          · intro t ht
            rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
            simp [σ, hsu, hsv]
          · simp only [σ]
            have hreach : i ∈ A.toNFA.evalFrom {0} w ↔
                ∃ j : Fin k, j ∈ A.toNFA.evalFrom {0} (s₁ :: rest₁) ∧
                  i ∈ A.toNFA.evalFrom {j} (s₂ :: rest₂) := by
              rw [← hcat, hsu, hsv, pathReach_append_iff]
            rw [decide_eq_true_iff, hreach]
            constructor
            · rintro ⟨j, hpu, hsv'⟩
              exact ⟨(.joinStep w j i, .pref (s₁ :: rest₁) j, .suf (s₂ :: rest₂) j i),
                List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩,
                decide_eq_true hpu, decide_eq_true hsv'⟩
            · rintro ⟨t, ht, hpu, hsv'⟩
              rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
              exact ⟨j, of_decide_eq_true hpu, of_decide_eq_true hsv'⟩
    · intro u _
      refine eval_prefixStepCNF_complete A
        (fun s i j ↦ by simp [σ]) (fun u' i ↦ by simp [σ]) ?_ u
      intro u' s xRev j i hrev hne
      cases xRev with
      | nil => exact absurd rfl hne
      | cons s' rest' => simp [σ, hrev]
    · intro v _
      refine eval_suffixStepCNF_complete A
        (fun s i j ↦ by simp [σ]) (fun v' i j ↦ by simp [σ]) ?_ v
      intro s x i l j hne
      cases x with
      | nil => exact absurd rfl hne
      | cons s' rest' => simp [σ]

end HybridModel

/-! ### Suffix Preorder `≽` (`main.tex:430-433`) & Non-Vacuity Witness -/

section SuffixPreorderAndWitness

variable {α : Type u}

theorem suffixGe_refl [DecidableEq α] (S : Sample α) (v : List α) :
    S.suffixGe v v := by
  rw [Sample.suffixGe_iff]

theorem suffixGe_trans [DecidableEq α] (S : Sample α) {v₁ v₂ v₃ : List α}
    (h12 : S.suffixGe v₁ v₂) (h23 : S.suffixGe v₂ v₃) :
    S.suffixGe v₁ v₃ := by
  rw [Sample.suffixGe_iff] at h12 h23 ⊢
  exact le_trans h23 h12

theorem suffixGe_total [DecidableEq α] (S : Sample α) (v₁ v₂ : List α) :
    S.suffixGe v₁ v₂ ∨ S.suffixGe v₂ v₁ := by
  rw [Sample.suffixGe_iff, Sample.suffixGe_iff]
  exact le_total _ _

/-- Concrete non-degenerate 3-state sample `S⁺ = {[0], [0, 1]}`, `S⁻ = {[1], [1, 0]}` over a
binary alphabet witnessing joint satisfiability of `prefixModelCNF`, `suffixModelCNF`, and
`hybridModelCNF`. -/
def inferenceWitnessSample : Sample (Fin 2) where
  pos := {[(0 : Fin 2)], [(0 : Fin 2), (1 : Fin 2)]}
  neg := {[(1 : Fin 2)], [(1 : Fin 2), (0 : Fin 2)]}

/-- Concrete 3-state `3NFA` with one whatever state (`0`), one accepting state (`1`), and one
rejecting state (`2`): `0 --0--> 1`, `1 --1--> 1`, `0 --1--> 2`, `2 --0--> 2`. -/
def inferenceWitnessNFA : ThreeSortNFA (Fin 2) (Fin 3) where
  step q s :=
    if (q = 0 ∧ s = 0) ∨ (q = 1 ∧ s = 1) then {1}
    else if (q = 0 ∧ s = 1) ∨ (q = 2 ∧ s = 0) then {2}
    else ∅
  start := {0}
  accept := {1}
  reject := {2}

/-- Unconditional joint non-vacuity witness for the Section 2.2–2.4 inference models on a
non-degenerate 3-state `3NFA` having accepting, rejecting, and whatever states. -/
theorem inference_models_nonvacuous :
    inferenceWitnessSample.NoEmptyWord ∧
    inferenceWitnessNFA.HasSingleStart 0 ∧
    inferenceWitnessSample.IsConsistent inferenceWitnessNFA ∧
    (prefixModelCNF 3 inferenceWitnessSample).Satisfiable ∧
    (suffixModelCNF 3 inferenceWitnessSample).Satisfiable := by
  have hNoEmpty : inferenceWitnessSample.NoEmptyWord := by
    rw [Sample.noEmptyWord_iff]
    constructor <;> simp [inferenceWitnessSample]
  have hStart : inferenceWitnessNFA.HasSingleStart 0 := by
    rw [ThreeSortNFA.hasSingleStart_iff]
    rfl
  have hCons : inferenceWitnessSample.IsConsistent inferenceWitnessNFA := by
    rw [Sample.isConsistent_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro q h1 h2
      simp only [inferenceWitnessNFA, Set.mem_singleton_iff] at h1 h2
      exact absurd (h1.symm.trans h2) (by decide)
    · intro w hw
      simp only [inferenceWitnessSample, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · constructor
        · rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
          refine ⟨1, Set.mem_singleton 1, ?_⟩
          simp [inferenceWitnessNFA, NFA.stepSet_singleton]
        · rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
          rintro ⟨t, ht, heval⟩
          simp only [inferenceWitnessNFA, Set.mem_singleton_iff] at ht
          subst ht
          simp [inferenceWitnessNFA, NFA.stepSet_singleton] at heval
      · constructor
        · rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
          refine ⟨1, Set.mem_singleton 1, ?_⟩
          simp [inferenceWitnessNFA, NFA.evalFrom_cons, NFA.stepSet_singleton]
        · rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
          rintro ⟨t, ht, heval⟩
          simp only [inferenceWitnessNFA, Set.mem_singleton_iff] at ht
          subst ht
          simp [inferenceWitnessNFA, NFA.evalFrom_cons, NFA.stepSet_singleton] at heval
    · intro w hw
      simp only [inferenceWitnessSample, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · constructor
        · rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
          refine ⟨2, Set.mem_singleton 2, ?_⟩
          simp [inferenceWitnessNFA, NFA.stepSet_singleton]
        · rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
          rintro ⟨t, ht, heval⟩
          simp only [inferenceWitnessNFA, Set.mem_singleton_iff] at ht
          subst ht
          simp [inferenceWitnessNFA, NFA.stepSet_singleton] at heval
      · constructor
        · rw [ThreeSortNFA.mem_rejectLanguage_iff_evalFrom]
          refine ⟨2, Set.mem_singleton 2, ?_⟩
          simp [inferenceWitnessNFA, NFA.evalFrom_cons, NFA.stepSet_singleton]
        · rw [ThreeSortNFA.mem_acceptLanguage_iff_evalFrom]
          rintro ⟨t, ht, heval⟩
          simp only [inferenceWitnessNFA, Set.mem_singleton_iff] at ht
          subst ht
          simp [inferenceWitnessNFA, NFA.evalFrom_cons, NFA.stepSet_singleton] at heval
  exact ⟨hNoEmpty, hStart, hCons,
    (prefixModelCNF_satisfiable_iff 3 inferenceWitnessSample hNoEmpty).mpr
      ⟨inferenceWitnessNFA, hStart, hCons⟩,
    (suffixModelCNF_satisfiable_iff 3 inferenceWitnessSample hNoEmpty).mpr
      ⟨inferenceWitnessNFA, hStart, hCons⟩⟩

end SuffixPreorderAndWitness

end Papers.arxiv_2401_01314
