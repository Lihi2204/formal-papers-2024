module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Kaviani, Masoud Seddighin,
   AmirMohammad Shahrezaei, "Almost Envy-free Allocation of Indivisible Goods: A Tale of Two
   Valuations", arXiv:2407.05139, https://arxiv.org/abs/2407.05139. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05139.BasicTheory
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 7 (`sec:8`) Core Theory: Invariants and Update Rule 1

This module formalizes the core invariants, structural observations, and Update Rule 1 of
Section 7 (`sec:8`, EFX for restricted additive `(2, ∞)`-bounded valuations) of Kaviani,
Seddighin, and Shahrezaei (`arXiv:2407.05139`):

* `p2RelevantPair`, `Property42`, `Property43`, `pqraxPotential`, `PosReachable`: core invariants
  and reachability in `G_{0, A}` on remaining agents `rem`.
* **Observation `\label{obs41}`** (`virtualValueOn_eq_inherentVal_rootOn`, `main.tex:653-667`).
* **Observation `\label{path-virtual}`** (`virtualValueOn_le_of_posReachable`, `main.tex:669-680`).
* **Lemma `\label{lem:prop43}`** (`property43_of_self_bound`, `main.tex:682-695`).
* **Update Rule 1** (`Rule1Applicable`, `replaceBundle`, Observation `\label{graph-unchanged}`
  `rule1_posEnvyEdge_iff`, Lemma `\label{lem:U81}` `rule1_preserves_invariants`,
  `main.tex:698-743`).
-/

public section

namespace Papers.arxiv_2407_05139

open Cslib.GameTheory.FairDivision.Indivisible

section P2Core

variable {n m : ℕ}

/-- Goods in `S` of type `(i, j)` relative to remaining agents `rem` (`main.tex:632`):
for `i ≠ j`, goods in `S` relevant to both `i` and `j`; for `i = j`, goods in `S` relevant to `i`
and to no other remaining agent `k ∈ rem \ {i}`. -/
noncomputable def p2RelevantPair (W : RestrictedAdditive n m) (rem : Finset (Fin n))
    (S : Finset (Fin m)) (i j : Fin n) : Finset (Fin m) := by
  classical
  exact if i = j then
    S.filter fun g => 0 < W.weight i g ∧ ∀ k ∈ rem, k ≠ i → W.weight k g = 0
  else
    S.filter fun g => 0 < W.weight i g ∧ 0 < W.weight j g

theorem p2RelevantPair_subset (W : RestrictedAdditive n m) (rem : Finset (Fin n))
    (S : Finset (Fin m)) (i j : Fin n) :
    p2RelevantPair W rem S i j ⊆ S := by
  classical
  unfold p2RelevantPair
  split_ifs <;> exact Finset.filter_subset _ S

theorem p2RelevantPair_comm (W : RestrictedAdditive n m) (rem : Finset (Fin n))
    (S : Finset (Fin m)) (i j : Fin n) :
    p2RelevantPair W rem S i j = p2RelevantPair W rem S j i := by
  classical
  unfold p2RelevantPair
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    rw [ite_eq_right hij, ite_eq_right hji]
    ext g
    simp only [Finset.mem_filter]
    tauto

theorem mem_p2RelevantPair_self {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {S : Finset (Fin m)} {i : Fin n} {g : Fin m} :
    g ∈ p2RelevantPair W rem S i i ↔
      g ∈ S ∧ 0 < W.weight i g ∧ ∀ k ∈ rem, k ≠ i → W.weight k g = 0 := by
  classical
  simp [p2RelevantPair]

theorem mem_p2RelevantPair_ne {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {S : Finset (Fin m)} {i j : Fin n} (hij : i ≠ j) {g : Fin m} :
    g ∈ p2RelevantPair W rem S i j ↔ g ∈ S ∧ 0 < W.weight i g ∧ 0 < W.weight j g := by
  classical
  simp [p2RelevantPair, ite_eq_right hij]

theorem weight_pos_of_mem_p2RelevantPair {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {S : Finset (Fin m)} {i j : Fin n} {g : Fin m}
    (hg : g ∈ p2RelevantPair W rem S i j) :
    0 < W.weight i g ∧ 0 < W.weight j g := by
  by_cases hij : i = j
  · subst hij
    have h := mem_p2RelevantPair_self.1 hg
    exact ⟨h.2.1, h.2.1⟩
  · exact (mem_p2RelevantPair_ne hij).1 hg |>.2

theorem weight_eq_zero_of_mem_p2RelevantPair {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {S : Finset (Fin m)} {i j k : Fin n} (hk : k ∈ rem) (hki : k ≠ i) (hkj : k ≠ j)
    {g : Fin m} (hg : g ∈ p2RelevantPair W rem S i j) :
    W.weight k g = 0 := by
  by_cases hij : i = j
  · subst hij
    exact (mem_p2RelevantPair_self.1 hg).2.2 k hk hki
  · obtain ⟨_, hwi, hwj⟩ := (mem_p2RelevantPair_ne hij).1 hg
    by_contra hne
    have hwk : 0 < W.weight k g := lt_of_le_of_ne (W.weight_nonneg k g) (Ne.symm hne)
    let T : Finset (Fin n) := {i, j, k}
    have hTcard : T.card = 3 := by
      have h1 : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, hki.symm]
      have h2 : j ∉ ({k} : Finset (Fin n)) := by simp [hkj.symm]
      simp [T, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
    have hTrel : ∀ a ∈ T, IsRelevant W.toMonotoneValuation a g := by
      intro a ha
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact (W.isRelevant_iff a g).2 hwi
      · exact (W.isRelevant_iff a g).2 hwj
      · exact (W.isRelevant_iff a g).2 hwk
    have hle := hP2.card_agents_le g T hTrel
    rw [hTcard] at hle
    exact absurd hle (by decide)

theorem weight_eq_zero_of_mem_p2RelevantPair_ne {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {S : Finset (Fin m)} {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    {g : Fin m} (hg : g ∈ p2RelevantPair W rem S i j) :
    W.weight k g = 0 := by
  obtain ⟨_, hwi, hwj⟩ := (mem_p2RelevantPair_ne hij).1 hg
  by_contra hne
  have hwk : 0 < W.weight k g := lt_of_le_of_ne (W.weight_nonneg k g) (Ne.symm hne)
  let T : Finset (Fin n) := {i, j, k}
  have hTcard : T.card = 3 := by
    have h1 : i ∉ ({j, k} : Finset (Fin n)) := by simp [hij, hki.symm]
    have h2 : j ∉ ({k} : Finset (Fin n)) := by simp [hkj.symm]
    simp [T, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
  have hTrel : ∀ a ∈ T, IsRelevant W.toMonotoneValuation a g := by
    intro a ha
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact (W.isRelevant_iff a g).2 hwi
    · exact (W.isRelevant_iff a g).2 hwj
    · exact (W.isRelevant_iff a g).2 hwk
  have hle := hP2.card_agents_le g T hTrel
  rw [hTcard] at hle
  exact absurd hle (by decide)

/-- Property `\ref{prop42}` (`main.tex:640-641`): every remaining agent `i ∈ rem` has a
corresponding agent `j ∈ rem` (possibly `j = i`) with `A_i ⊆ M[i, j]`. -/
def Property42 (W : RestrictedAdditive n m) (rem : Finset (Fin n))
    (A : BundleAllocation n m) : Prop :=
  ∀ i ∈ rem, ∃ j ∈ rem, A.bundle i ⊆ p2RelevantPair W rem Finset.univ i j

theorem property42_iff {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {A : BundleAllocation n m} :
    Property42 W rem A ↔ ∀ i ∈ rem, ∃ j ∈ rem, A.bundle i ⊆ p2RelevantPair W rem Finset.univ i j :=
  Iff.rfl

/-- Property `\ref{prop43}` (`main.tex:642-644`): no remaining agent virtually strongly envies
another remaining agent. -/
def Property43 (W : RestrictedAdditive n m) (rem : Finset (Fin n))
    (A : BundleAllocation n m) : Prop :=
  ∀ i ∈ rem, ∀ j ∈ rem, ∀ g ∈ A.bundle j,
    W.bundleVal i (A.bundle j \ {g}) ≤ virtualValueOn W.toMonotoneValuation A rem i

theorem property43_iff {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {A : BundleAllocation n m} :
    Property43 W rem A ↔
      ∀ i ∈ rem, ∀ j ∈ rem, ∀ g ∈ A.bundle j,
        W.bundleVal i (A.bundle j \ {g}) ≤ virtualValueOn W.toMonotoneValuation A rem i :=
  Iff.rfl

/-- Section 7 potential `φ(χ) = (n - |rem|, NSW(χ))` (`main.tex:634`). -/
def pqraxPotential (W : RestrictedAdditive n m) (rem : Finset (Fin n))
    (A : BundleAllocation n m) : ℕ × ℝ :=
  (n - rem.card, ∏ i ∈ rem, W.bundleVal i (A.bundle i))

theorem pqraxPotential_eq (W : RestrictedAdditive n m) (rem : Finset (Fin n))
    (A : BundleAllocation n m) :
    pqraxPotential W rem A = (n - rem.card, ∏ i ∈ rem, W.bundleVal i (A.bundle i)) := by
  rw [pqraxPotential]

/-- Reachability along directed edges in `G_{0, A}` restricted to `rem`. -/
def PosReachable (W : RestrictedAdditive n m) (A : BundleAllocation n m)
    (rem : Finset (Fin n)) (u v : Fin n) : Prop :=
  Relation.ReflTransGen
    (fun a b => a ∈ rem ∧ b ∈ rem ∧ IsPosEnvyEdge W.toMonotoneValuation A a b) u v

theorem posReachable_iff {W : RestrictedAdditive n m} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} {u v : Fin n} :
    PosReachable W A rem u v ↔
      Relation.ReflTransGen
        (fun a b => a ∈ rem ∧ b ∈ rem ∧ IsPosEnvyEdge W.toMonotoneValuation A a b) u v :=
  Iff.rfl

theorem posReachable_refl (W : RestrictedAdditive n m) (A : BundleAllocation n m)
    (rem : Finset (Fin n)) (u : Fin n) :
    PosReachable W A rem u u :=
  Relation.ReflTransGen.refl

theorem posReachable_trans {W : RestrictedAdditive n m} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} {u v w : Fin n}
    (h1 : PosReachable W A rem u v) (h2 : PosReachable W A rem v w) :
    PosReachable W A rem u w :=
  Relation.ReflTransGen.trans h1 h2

theorem posReachable_single {W : RestrictedAdditive n m} {A : BundleAllocation n m}
    {rem : Finset (Fin n)} {u v : Fin n} (hu : u ∈ rem) (hv : v ∈ rem)
    (h : IsPosEnvyEdge W.toMonotoneValuation A u v) :
    PosReachable W A rem u v :=
  Relation.ReflTransGen.single ⟨hu, hv, h⟩

theorem Property42.relevantGoods_eq {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A) {i : Fin n} (hi : i ∈ rem) :
    relevantGoods W.toMonotoneValuation (A.bundle i) i = A.bundle i := by
  obtain ⟨j, _, hsub⟩ := h42 i hi
  ext g
  simp only [W.mem_relevantGoods_iff, and_iff_left_iff_imp]
  intro hg
  exact (weight_pos_of_mem_p2RelevantPair (hsub hg)).1

theorem Property42.bundleVal_eq_inherentVal {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A) {i : Fin n} (hi : i ∈ rem) :
    W.bundleVal i (A.bundle i) = W.inherentVal (A.bundle i) :=
  W.bundleVal_eq_inherentVal_of_relevantGoods_eq (h42.relevantGoods_eq hi)

theorem Property42.noCycleWeightGtOneOn {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A)
    (hpos : ∀ i ∈ rem, 0 < W.bundleVal i (A.bundle i)) :
    NoCycleWeightGtOneOn W.toMonotoneValuation A rem :=
  restrictedAdditive_noCycleWeightGtOneOn W (fun _ hi => h42.relevantGoods_eq hi) hpos

/-- Under `IsPQBounded 2 ⊤` and Property `\ref{prop42}`, any positive-envy edge `u → v` in `rem`
forces `A_v ⊆ M[v, u]`, hence `v_u(A_v) = v(A_v)` and `w_A(u, v) = v(A_v) / v(A_u)`. -/
theorem posEnvyEdge_subset_pair {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A)
    {u v : Fin n} (hu : u ∈ rem) (hv : v ∈ rem)
    (hedge : IsPosEnvyEdge W.toMonotoneValuation A u v) :
    A.bundle v ⊆ p2RelevantPair W rem Finset.univ v u := by
  obtain ⟨c, _, hsub⟩ := h42 v hv
  have hex : ∃ g ∈ A.bundle v, 0 < W.weight u g := by
    by_contra hall
    push Not at hall
    have h0 : W.bundleVal u (A.bundle v) = 0 :=
      W.bundleVal_eq_zero_of_forall_eq_zero fun g hg =>
        le_antisymm (hall g hg) (W.weight_nonneg u g)
    have hpos := hedge.pos
    rw [AdditiveValuation.toMonotoneValuation_val, h0] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨g, hgv, hwug⟩ := hex
  have huc : u = c := by
    by_contra hne
    have h0 := weight_eq_zero_of_mem_p2RelevantPair hP2 hu hedge.ne hne (hsub hgv)
    linarith
  exact huc ▸ hsub

theorem posEnvyEdge_val_eq_inherentVal {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A)
    {u v : Fin n} (hu : u ∈ rem) (hv : v ∈ rem)
    (hedge : IsPosEnvyEdge W.toMonotoneValuation A u v) :
    W.bundleVal u (A.bundle v) = W.inherentVal (A.bundle v) := by
  have hsub := posEnvyEdge_subset_pair hP2 h42 hu hv hedge
  exact W.bundleVal_eq_inherentVal_of_forall_pos fun g hg =>
    (weight_pos_of_mem_p2RelevantPair (hsub hg)).2

theorem posEnvyEdge_envyWeight_eq {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A)
    {u v : Fin n} (hu : u ∈ rem) (hv : v ∈ rem)
    (hedge : IsPosEnvyEdge W.toMonotoneValuation A u v) :
    envyWeight W.toMonotoneValuation A u v =
      W.inherentVal (A.bundle v) / W.inherentVal (A.bundle u) := by
  rw [envyWeight_eq_div, AdditiveValuation.toMonotoneValuation_val,
    AdditiveValuation.toMonotoneValuation_val,
    posEnvyEdge_val_eq_inherentVal hP2 h42 hu hv hedge,
    h42.bundleVal_eq_inherentVal hu]

/-- Along any walk in `rem` with strictly positive weight product, every consecutive step is an
edge (or self-step) and the weight product telescopes to `v(A_last) / v(A_head)`. -/
private theorem positive_walk_telescopes {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A)
    (hpos : ∀ i ∈ rem, 0 < W.bundleVal i (A.bundle i)) :
    ∀ (u : Fin n) (rest : List (Fin n)),
      (∀ x ∈ u :: rest, x ∈ rem) →
      0 < pathWeight W.toMonotoneValuation A (u :: rest) →
      PosReachable W A rem u ((u :: rest).getLast (List.cons_ne_nil _ _)) ∧
        pathWeight W.toMonotoneValuation A (u :: rest) =
          W.inherentVal (A.bundle ((u :: rest).getLast (List.cons_ne_nil _ _))) /
            W.inherentVal (A.bundle u)
  | u, [], hmem, _ => by
    have hu : u ∈ rem := hmem u (by simp)
    have hvuPos : 0 < W.inherentVal (A.bundle u) :=
      h42.bundleVal_eq_inherentVal hu ▸ hpos u hu
    exact ⟨posReachable_refl W A rem u, by simp [div_self hvuPos.ne']⟩
  | u, v :: rest, hmem, hwPos => by
    have hu : u ∈ rem := hmem u (by simp)
    have hv : v ∈ rem := hmem v (by simp)
    have hrestMem : ∀ x ∈ v :: rest, x ∈ rem := fun x hx => hmem x (List.mem_cons_of_mem u hx)
    rw [pathWeight_cons_cons] at hwPos
    have h1nonneg : 0 ≤ envyWeight W.toMonotoneValuation A u v :=
      envyWeight_nonneg W.isNormalized A u v
    have h2nonneg : 0 ≤ pathWeight W.toMonotoneValuation A (v :: rest) :=
      pathWeight_nonneg W.isNormalized A (v :: rest)
    have h1pos : 0 < envyWeight W.toMonotoneValuation A u v := by
      by_contra hle
      have h0 : envyWeight W.toMonotoneValuation A u v = 0 := le_antisymm (not_lt.1 hle) h1nonneg
      rw [h0, zero_mul] at hwPos
      exact lt_irrefl 0 hwPos
    have h2pos : 0 < pathWeight W.toMonotoneValuation A (v :: rest) := by
      by_contra hle
      have h0 : pathWeight W.toMonotoneValuation A (v :: rest) = 0 :=
        le_antisymm (not_lt.1 hle) h2nonneg
      rw [h0, mul_zero] at hwPos
      exact lt_irrefl 0 hwPos
    obtain ⟨hreachRest, htelRest⟩ := positive_walk_telescopes hP2 h42 hpos v rest hrestMem h2pos
    have hvuPos : 0 < W.inherentVal (A.bundle u) :=
      h42.bundleVal_eq_inherentVal hu ▸ hpos u hu
    have hvvPos : 0 < W.inherentVal (A.bundle v) :=
      h42.bundleVal_eq_inherentVal hv ▸ hpos v hv
    by_cases huv : u = v
    · subst huv
      refine ⟨hreachRest, ?_⟩
      rw [pathWeight_cons_cons, envyWeight_self (hpos u hu), one_mul]
      exact htelRest
    · have hedge : IsPosEnvyEdge W.toMonotoneValuation A u v :=
        (isPosEnvyEdge_iff_envyWeight_pos (hpos u hu)).2 ⟨huv, h1pos⟩
      refine ⟨posReachable_trans (posReachable_single hu hv hedge) hreachRest, ?_⟩
      rw [pathWeight_cons_cons, posEnvyEdge_envyWeight_eq hP2 h42 hu hv hedge, htelRest]
      change W.inherentVal (A.bundle v) / W.inherentVal (A.bundle u) *
          (W.inherentVal (A.bundle ((v :: rest).getLast (List.cons_ne_nil _ _))) /
            W.inherentVal (A.bundle v)) =
        W.inherentVal (A.bundle ((v :: rest).getLast (List.cons_ne_nil _ _))) /
          W.inherentVal (A.bundle u)
      field_simp [hvuPos.ne', hvvPos.ne']

/-- **Observation `\label{obs41}`** (`main.tex:653-667`): under restricted additive
`(2, ∞)`-bounded valuations and Property `\ref{prop42}` (with positive bundle values on `rem`),
`virtualValueOn i = v(A_{root(i, A)})`, and `root(i, A)` reaches `i` in `G_{0, A}`. -/
theorem virtualValueOn_eq_inherentVal_rootOn {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A)
    (hpos : ∀ i ∈ rem, 0 < W.bundleVal i (A.bundle i)) {i : Fin n} (hi : i ∈ rem) :
    virtualValueOn W.toMonotoneValuation A rem i =
      W.inherentVal (A.bundle (rootOn W.toMonotoneValuation A rem i)) ∧
      PosReachable W A rem (rootOn W.toMonotoneValuation A rem i) i := by
  have hpSpec := mem_simplePathsEndingAt.1
    (rankPathOn_mem (V := W.toMonotoneValuation) (A := A) hi)
  have hpW : pathWeight W.toMonotoneValuation A (rankPathOn W.toMonotoneValuation A rem i) =
      rankOn W.toMonotoneValuation A rem i := rankPathOn_weight hi
  have hpPos : 0 < pathWeight W.toMonotoneValuation A (rankPathOn W.toMonotoneValuation A rem i) :=
    hpW.symm ▸ rankOn_pos hi
  have hpNe := rankPathOn_ne_nil (V := W.toMonotoneValuation) (A := A) hi
  have hrootEq := rootOn_eq_head (V := W.toMonotoneValuation) (A := A) hi
  have haux : ∀ (p : List (Fin n)) (hp : p ≠ []),
      (∀ x ∈ p, x ∈ rem) → p.getLast? = some i →
      0 < pathWeight W.toMonotoneValuation A p →
      PosReachable W A rem (p.head hp) i ∧
        pathWeight W.toMonotoneValuation A p =
          W.inherentVal (A.bundle i) / W.inherentVal (A.bundle (p.head hp)) := by
    intro p hp hpmem hplast hpw
    cases p with
    | nil => exact absurd rfl hp
    | cons u rest =>
      have hlast : (u :: rest).getLast (List.cons_ne_nil _ _) = i := by
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hplast
        exact Option.some.inj hplast
      have ⟨hr, ht⟩ := positive_walk_telescopes hP2 h42 hpos u rest hpmem hpw
      exact ⟨hlast ▸ hr, hlast ▸ ht⟩
  obtain ⟨hreach, htel⟩ := haux _ hpNe hpSpec.2.1 hpSpec.2.2 hpPos
  rw [← hrootEq] at hreach htel
  rw [hpW] at htel
  have hviPos : 0 < W.inherentVal (A.bundle i) := h42.bundleVal_eq_inherentVal hi ▸ hpos i hi
  have hvrPos : 0 < W.inherentVal (A.bundle (rootOn W.toMonotoneValuation A rem i)) :=
    h42.bundleVal_eq_inherentVal (rootOn_mem hi) ▸ hpos _ (rootOn_mem hi)
  refine ⟨?_, hreach⟩
  rw [virtualValueOn_eq_div, AdditiveValuation.toMonotoneValuation_val,
    h42.bundleVal_eq_inherentVal hi, htel]
  field_simp [hviPos.ne', hvrPos.ne']

/-- Every agent `u ∈ rem` reaching `i` in `G_{0, A}` satisfies `virtualValueOn i ≤ v(A_u)`. -/
theorem virtualValueOn_le_inherentVal_of_posReachable {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A)
    (hpos : ∀ i ∈ rem, 0 < W.bundleVal i (A.bundle i)) {u i : Fin n}
    (hu : u ∈ rem) (hi : i ∈ rem) (hreach : PosReachable W A rem u i) :
    virtualValueOn W.toMonotoneValuation A rem i ≤ W.inherentVal (A.bundle u) := by
  have hNoCyc := h42.noCycleWeightGtOneOn hpos
  have hLP := rankOn_lp1FeasibleOn W.isNormalized hNoCyc
  have hrank : ∀ {a b : Fin n}, PosReachable W A rem a b → a ∈ rem → b ∈ rem →
      rankOn W.toMonotoneValuation A rem a *
        (W.inherentVal (A.bundle b) / W.inherentVal (A.bundle a)) ≤
      rankOn W.toMonotoneValuation A rem b := by
    intro a b hr
    induction hr with
    | refl =>
      intro ha _
      have hva : 0 < W.inherentVal (A.bundle a) := h42.bundleVal_eq_inherentVal ha ▸ hpos a ha
      rw [div_self hva.ne', mul_one]
    | @tail b c _ hbc ih =>
      intro ha hc
      obtain ⟨hb, _, hedge⟩ := hbc
      have h1 := ih ha hb
      have h2 := hLP.mul_le b hb c hc
      rw [posEnvyEdge_envyWeight_eq hP2 h42 hb hc hedge] at h2
      have hvb : 0 < W.inherentVal (A.bundle b) := h42.bundleVal_eq_inherentVal hb ▸ hpos b hb
      have hvc : 0 < W.inherentVal (A.bundle c) := h42.bundleVal_eq_inherentVal hc ▸ hpos c hc
      have hva : 0 < W.inherentVal (A.bundle a) := h42.bundleVal_eq_inherentVal ha ▸ hpos a ha
      have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg hvc.le hvb.le)
      have hsimp :
          rankOn W.toMonotoneValuation A rem a *
              (W.inherentVal (A.bundle b) / W.inherentVal (A.bundle a)) *
              (W.inherentVal (A.bundle c) / W.inherentVal (A.bundle b)) =
            rankOn W.toMonotoneValuation A rem a *
              (W.inherentVal (A.bundle c) / W.inherentVal (A.bundle a)) := by
        field_simp [hva.ne', hvb.ne']
      rw [hsimp] at hmul
      exact hmul.trans h2
  have h1 := hrank hreach hu hi
  have hru : 1 ≤ rankOn W.toMonotoneValuation A rem u := one_le_rankOn hu
  have hva : 0 < W.inherentVal (A.bundle u) := h42.bundleVal_eq_inherentVal hu ▸ hpos u hu
  have hvi : 0 < W.inherentVal (A.bundle i) := h42.bundleVal_eq_inherentVal hi ▸ hpos i hi
  have hdiv : W.inherentVal (A.bundle i) / W.inherentVal (A.bundle u) ≤
      rankOn W.toMonotoneValuation A rem i := by
    calc W.inherentVal (A.bundle i) / W.inherentVal (A.bundle u)
        = 1 * (W.inherentVal (A.bundle i) / W.inherentVal (A.bundle u)) := (one_mul _).symm
      _ ≤ rankOn W.toMonotoneValuation A rem u *
            (W.inherentVal (A.bundle i) / W.inherentVal (A.bundle u)) :=
          mul_le_mul_of_nonneg_right hru (div_nonneg hvi.le hva.le)
      _ ≤ rankOn W.toMonotoneValuation A rem i := h1
  rw [virtualValueOn_eq_div, AdditiveValuation.toMonotoneValuation_val,
    h42.bundleVal_eq_inherentVal hi]
  rw [div_le_iff₀ (rankOn_pos hi)]
  rw [div_le_iff₀ hva] at hdiv
  linarith [mul_comm (W.inherentVal (A.bundle u)) (rankOn W.toMonotoneValuation A rem i)]

/-- **Observation `\label{path-virtual}`** (`main.tex:669-680`): if `i` has a directed path to `j`
in `G_{0, A}` on `rem`, then `virtualValueOn j ≤ virtualValueOn i`. -/
theorem virtualValueOn_le_of_posReachable {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A)
    (hpos : ∀ k ∈ rem, 0 < W.bundleVal k (A.bundle k))
    {i j : Fin n} (hi : i ∈ rem) (hj : j ∈ rem) (hreach : PosReachable W A rem i j) :
    virtualValueOn W.toMonotoneValuation A rem j ≤
      virtualValueOn W.toMonotoneValuation A rem i := by
  obtain ⟨hviEq, hriReach⟩ := virtualValueOn_eq_inherentVal_rootOn hP2 h42 hpos hi
  rw [hviEq]
  exact virtualValueOn_le_inherentVal_of_posReachable hP2 h42 hpos (rootOn_mem hi) hj
    (posReachable_trans hriReach hreach)

/-- **Lemma `\label{lem:prop43}`** (`main.tex:682-695`): under restricted additive
`(2, ∞)`-bounded valuations and Property `\ref{prop42}` (with positive bundle values on `rem`),
checking `v(A_i \ {g}) ≤ virtualValueOn i` for each `i ∈ rem` and `g ∈ A_i` suffices to establish
Property `\ref{prop43}` for all pairs `(j, i)`. -/
theorem property43_of_self_bound {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A)
    (hpos : ∀ k ∈ rem, 0 < W.bundleVal k (A.bundle k))
    (hself : ∀ i ∈ rem, ∀ g ∈ A.bundle i,
      W.inherentVal (A.bundle i \ {g}) ≤ virtualValueOn W.toMonotoneValuation A rem i) :
    Property43 W rem A := by
  intro j hj i hi g hg
  obtain ⟨k, hk, hsub⟩ := h42 i hi
  by_cases hji : j = i
  · subst hji
    exact (W.bundleVal_le_inherentVal j _).trans (hself j hj g hg)
  · by_cases hjk : j = k
    · subst hjk
      have hvalEq : W.bundleVal j (A.bundle i) = W.inherentVal (A.bundle i) :=
        W.bundleVal_eq_inherentVal_of_forall_pos fun x hx =>
          (weight_pos_of_mem_p2RelevantPair (hsub hx)).2
      have hposJI : 0 < W.bundleVal j (A.bundle i) := by
        rw [hvalEq, ← h42.bundleVal_eq_inherentVal hi]
        exact hpos i hi
      have hedge : IsPosEnvyEdge W.toMonotoneValuation A j i := ⟨hji, hposJI⟩
      have hvle := virtualValueOn_le_of_posReachable hP2 h42 hpos hj hi
        (posReachable_single hj hi hedge)
      exact (W.bundleVal_le_inherentVal j _).trans ((hself i hi g hg).trans hvle)
    · have hzero : W.bundleVal j (A.bundle i \ {g}) = 0 :=
        W.bundleVal_eq_zero_of_forall_eq_zero fun x hx =>
          weight_eq_zero_of_mem_p2RelevantPair hP2 hj hji hjk (hsub (Finset.mem_sdiff.1 hx).1)
      rw [hzero]
      exact (virtualValueOn_pos hj (hpos j hj)).le

/-- Any finite set `T` with `bound < W.inherentVal T` contains an inclusion-minimal subset `S ⊆ T`
with `bound < W.inherentVal S` (so removing any `g ∈ S` drops `W.inherentVal` to `≤ bound`). -/
theorem exists_minimal_subset_inherentVal_gt (W : RestrictedAdditive n m)
    {T : Finset (Fin m)} {bound : ℝ} (hgt : bound < W.inherentVal T) :
    ∃ S ⊆ T, bound < W.inherentVal S ∧ ∀ g ∈ S, W.inherentVal (S \ {g}) ≤ bound := by
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | _ k ih =>
    by_cases hmin : ∀ g ∈ T, W.inherentVal (T \ {g}) ≤ bound
    · exact ⟨T, Finset.Subset.rfl, hgt, hmin⟩
    · push Not at hmin
      obtain ⟨g, hg, hgt'⟩ := hmin
      have hlt : (T \ {g}).card < k := by
        rw [← hcard, Finset.sdiff_singleton_eq_erase]
        exact Finset.card_erase_lt_of_mem hg
      obtain ⟨S, hST', hSgt, hSmin⟩ := ih (T \ {g}).card hlt hgt' rfl
      exact ⟨S, hST'.trans Finset.sdiff_subset, hSgt, hSmin⟩

/-! ### Update Rule 1, Observation `\label{graph-unchanged}`, and Lemma `\label{lem:U81}` -/

/-- Replacing agent `i`'s bundle with a subset `S ⊆ A_i ∪ pool A`, leaving all other agents'
bundles unchanged. -/
def replaceBundle (A : BundleAllocation n m) (i : Fin n) (S : Finset (Fin m))
    (hS : S ⊆ A.bundle i ∪ pool A) : BundleAllocation n m where
  bundle k := if k = i then S else A.bundle k
  pairwiseDisjoint x y hxy := by
    have hdisjOther (k : Fin n) (hki : k ≠ i) : Disjoint S (A.bundle k) := by
      refine Finset.disjoint_left.2 fun g hgS hgk => ?_
      rcases Finset.mem_union.1 (hS hgS) with hgi | hgPool
      · exact hki (A.eq_of_mem_bundle hgk hgi)
      · exact mem_pool.1 hgPool k hgk
    dsimp only
    by_cases hxi : x = i <;> by_cases hyi : y = i
    · exact absurd (hxi.trans hyi.symm) hxy
    · rw [ite_eq_left hxi, ite_eq_right hyi]
      exact hdisjOther y hyi
    · rw [ite_eq_right hxi, ite_eq_left hyi]
      exact (hdisjOther x hxi).symm
    · rw [ite_eq_right hxi, ite_eq_right hyi]
      exact A.pairwiseDisjoint hxy

@[simp] theorem replaceBundle_self (A : BundleAllocation n m) (i : Fin n) (S : Finset (Fin m))
    (hS : S ⊆ A.bundle i ∪ pool A) :
    (replaceBundle A i S hS).bundle i = S :=
  ite_eq_left rfl

theorem replaceBundle_ne (A : BundleAllocation n m) {i k : Fin n} (S : Finset (Fin m))
    (hS : S ⊆ A.bundle i ∪ pool A) (hki : k ≠ i) :
    (replaceBundle A i S hS).bundle k = A.bundle k :=
  ite_eq_right hki

/-- Update Rule 1 applicability condition (`main.tex:699-700`): there exists `i ∈ rem` with
`rankOn i = 1`, `A_i ⊆ M[i, j]`, and some good `g ∈ pool A` of the same type `M[i, j]`. -/
def Rule1Applicable (W : RestrictedAdditive n m) (rem : Finset (Fin n))
    (A : BundleAllocation n m) : Prop :=
  ∃ i ∈ rem, ∃ j ∈ rem,
    rankOn W.toMonotoneValuation A rem i = 1 ∧
    A.bundle i ⊆ p2RelevantPair W rem Finset.univ i j ∧
    (p2RelevantPair W rem (pool A) i j).Nonempty

theorem rule1Applicable_iff {W : RestrictedAdditive n m} {rem : Finset (Fin n)}
    {A : BundleAllocation n m} :
    Rule1Applicable W rem A ↔
      ∃ i ∈ rem, ∃ j ∈ rem,
        rankOn W.toMonotoneValuation A rem i = 1 ∧
        A.bundle i ⊆ p2RelevantPair W rem Finset.univ i j ∧
        (p2RelevantPair W rem (pool A) i j).Nonempty :=
  Iff.rfl

/-- **Observation `\label{graph-unchanged}`** (`main.tex:703-705`): applying Rule 1 leaves every
edge of `G_{0, A}` on `rem` unchanged. -/
theorem rule1_posEnvyEdge_iff {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (hpos : ∀ k ∈ rem, 0 < W.bundleVal k (A.bundle k))
    {i j : Fin n} (hi : i ∈ rem) (_hj : j ∈ rem)
    (hsub : A.bundle i ⊆ p2RelevantPair W rem Finset.univ i j)
    {S : Finset (Fin m)} (hS : S ⊆ A.bundle i ∪ pool A)
    (hSpair : S ⊆ p2RelevantPair W rem Finset.univ i j)
    (hSpos : 0 < W.inherentVal S) {a b : Fin n} (ha : a ∈ rem) (_hb : b ∈ rem) :
    IsPosEnvyEdge W.toMonotoneValuation (replaceBundle A i S hS) a b ↔
      IsPosEnvyEdge W.toMonotoneValuation A a b := by
  let A' := replaceBundle A i S hS
  have hAiPos : 0 < W.inherentVal (A.bundle i) := by
    have hEq := W.bundleVal_eq_inherentVal_of_forall_pos fun g hg =>
      (weight_pos_of_mem_p2RelevantPair (hsub hg)).1
    exact hEq ▸ hpos i hi
  by_cases hbi : b = i
  · subst hbi
    have hval_pair : ∀ (T : Finset (Fin m)),
        T ⊆ p2RelevantPair W rem Finset.univ b j → 0 < W.inherentVal T →
        (a ≠ b ∧ 0 < W.bundleVal a T ↔ a ≠ b ∧ a = j) := by
      intro T hTsub hTpos
      constructor
      · rintro ⟨hab, hposT⟩
        refine ⟨hab, ?_⟩
        by_contra haj
        have h0 : W.bundleVal a T = 0 :=
          W.bundleVal_eq_zero_of_forall_eq_zero fun g hg =>
            weight_eq_zero_of_mem_p2RelevantPair hP2 ha hab haj (hTsub hg)
        linarith
      · rintro ⟨hab, rfl⟩
        refine ⟨hab, ?_⟩
        have hEq : W.bundleVal a T = W.inherentVal T :=
          W.bundleVal_eq_inherentVal_of_forall_pos fun g hg =>
            (weight_pos_of_mem_p2RelevantPair (hTsub hg)).2
        linarith
    have h1 := hval_pair S hSpair hSpos
    have h2 := hval_pair (A.bundle b) hsub hAiPos
    constructor
    · intro h
      have h' : a ≠ b ∧ 0 < W.bundleVal a S := ⟨h.ne, by simpa [A', replaceBundle_self] using h.pos⟩
      have h'' := h2.2 (h1.1 h')
      exact ⟨h''.1, h''.2⟩
    · intro h
      have h' : a ≠ b ∧ 0 < W.bundleVal a (A.bundle b) := ⟨h.ne, h.pos⟩
      have h'' := h1.2 (h2.1 h')
      exact ⟨h''.1, by simpa [A', replaceBundle_self] using h''.2⟩
  · have hEq : A'.bundle b = A.bundle b := replaceBundle_ne A S hS hbi
    constructor
    · intro h; exact ⟨h.ne, by simpa [A', hEq] using h.pos⟩
    · intro h; exact ⟨h.ne, by simpa [A', hEq] using h.pos⟩

/-- **Lemma `\label{lem:U81}`** (`main.tex:707-743`): applying Update Rule 1 preserves Properties
`\ref{prop42}` and `\ref{prop43}` and positive bundle values on `rem`, strictly increases
`pqraxPotential`, and does not decrease `virtualValueOn` for any remaining agent. -/
theorem rule1_preserves_invariants {W : RestrictedAdditive n m}
    (hP2 : IsPQBounded W.toMonotoneValuation 2 ⊤) {rem : Finset (Fin n)}
    {A : BundleAllocation n m} (h42 : Property42 W rem A) (h43 : Property43 W rem A)
    (hpos : ∀ k ∈ rem, 0 < W.bundleVal k (A.bundle k))
    {i j : Fin n} (hi : i ∈ rem) (hj : j ∈ rem)
    (hrank1 : rankOn W.toMonotoneValuation A rem i = 1)
    (hsub : A.bundle i ⊆ p2RelevantPair W rem Finset.univ i j)
    {g : Fin m} (hgPool : g ∈ p2RelevantPair W rem (pool A) i j)
    {S : Finset (Fin m)} (hSsub : S ⊆ insert g (A.bundle i))
    (hSgt : W.inherentVal (A.bundle i) < W.inherentVal S)
    (hSmin : ∀ g' ∈ S, W.inherentVal (S \ {g'}) ≤ W.inherentVal (A.bundle i)) :
    have hSalloc : S ⊆ A.bundle i ∪ pool A := fun x hx => by
      rcases Finset.mem_insert.1 (hSsub hx) with rfl | hxi
      · exact Finset.mem_union_right _ (p2RelevantPair_subset W rem (pool A) i j hgPool)
      · exact Finset.mem_union_left _ hxi
    let A' := replaceBundle A i S hSalloc
    Property42 W rem A' ∧
      Property43 W rem A' ∧
      (∀ k ∈ rem, 0 < W.bundleVal k (A'.bundle k)) ∧
      Prod.Lex (· < ·) (· < ·) (pqraxPotential W rem A) (pqraxPotential W rem A') ∧
      (∀ k ∈ rem, virtualValueOn W.toMonotoneValuation A rem k ≤
        virtualValueOn W.toMonotoneValuation A' rem k) := by
  have hSalloc : S ⊆ A.bundle i ∪ pool A := fun x hx => by
    rcases Finset.mem_insert.1 (hSsub hx) with rfl | hxi
    · exact Finset.mem_union_right _ (p2RelevantPair_subset W rem (pool A) i j hgPool)
    · exact Finset.mem_union_left _ hxi
  let A' := replaceBundle A i S hSalloc
  have hgPairUniv : g ∈ p2RelevantPair W rem Finset.univ i j := by
    by_cases hij : i = j
    · subst hij
      have h := mem_p2RelevantPair_self.1 hgPool
      exact mem_p2RelevantPair_self.2 ⟨Finset.mem_univ g, h.2⟩
    · have h := (mem_p2RelevantPair_ne hij).1 hgPool
      exact (mem_p2RelevantPair_ne hij).2 ⟨Finset.mem_univ g, h.2⟩
  have hSpair : S ⊆ p2RelevantPair W rem Finset.univ i j := fun x hx => by
    rcases Finset.mem_insert.1 (hSsub hx) with rfl | hxi
    · exact hgPairUniv
    · exact hsub hxi
  have hAiPos : 0 < W.inherentVal (A.bundle i) :=
    h42.bundleVal_eq_inherentVal hi ▸ hpos i hi
  have hSpos : 0 < W.inherentVal S := lt_trans hAiPos hSgt
  have h42' : Property42 W rem A' := by
    intro k hk
    by_cases hki : k = i
    · subst hki
      exact ⟨j, hj, by simpa [A', replaceBundle_self] using hSpair⟩
    · simpa [A', replaceBundle_ne A S hSalloc hki] using h42 k hk
  have hpos' : ∀ k ∈ rem, 0 < W.bundleVal k (A'.bundle k) := by
    intro k hk
    by_cases hki : k = i
    · subst hki
      rw [h42'.bundleVal_eq_inherentVal hk]
      simpa [A', replaceBundle_self] using hSpos
    · simpa [A', replaceBundle_ne A S hSalloc hki] using hpos k hk
  have hval_ge : ∀ k ∈ rem, W.inherentVal (A.bundle k) ≤ W.inherentVal (A'.bundle k) := by
    intro k _
    by_cases hki : k = i
    · subst hki
      simpa [A', replaceBundle_self] using hSgt.le
    · rw [replaceBundle_ne A S hSalloc hki]
  have hreach_imp : ∀ {a b : Fin n}, PosReachable W A' rem a b → PosReachable W A rem a b := by
    intro a b hr
    induction hr with
    | refl => exact posReachable_refl W A rem a
    | @tail b c _ hbc ih =>
      obtain ⟨hb, hc, hedge'⟩ := hbc
      have hedge := (rule1_posEnvyEdge_iff hP2 hpos hi hj hsub hSalloc hSpair hSpos hb hc).1 hedge'
      exact posReachable_trans ih (posReachable_single hb hc hedge)
  have hvv_ge : ∀ k ∈ rem, virtualValueOn W.toMonotoneValuation A rem k ≤
      virtualValueOn W.toMonotoneValuation A' rem k := by
    intro k hk
    obtain ⟨hvk'Eq, hr'Reach⟩ := virtualValueOn_eq_inherentVal_rootOn hP2 h42' hpos' hk
    set r := rootOn W.toMonotoneValuation A' rem k
    have hrMem : r ∈ rem := rootOn_mem hk
    have hreachA : PosReachable W A rem r k := hreach_imp hr'Reach
    calc virtualValueOn W.toMonotoneValuation A rem k
        ≤ W.inherentVal (A.bundle r) :=
          virtualValueOn_le_inherentVal_of_posReachable hP2 h42 hpos hrMem hk hreachA
      _ ≤ W.inherentVal (A'.bundle r) := hval_ge r hrMem
      _ = virtualValueOn W.toMonotoneValuation A' rem k := hvk'Eq.symm
  have h43' : Property43 W rem A' := by
    refine property43_of_self_bound hP2 h42' hpos' fun k hk g' hg' => ?_
    by_cases hki : k = i
    · subst hki
      have hg'S : g' ∈ S := by simpa [A', replaceBundle_self] using hg'
      have hvviEq : virtualValueOn W.toMonotoneValuation A rem k = W.inherentVal (A.bundle k) := by
        rw [virtualValueOn_eq_div, AdditiveValuation.toMonotoneValuation_val,
          h42.bundleVal_eq_inherentVal hk, hrank1, div_one]
      calc W.inherentVal (A'.bundle k \ {g'})
          = W.inherentVal (S \ {g'}) := by simp [A', replaceBundle_self]
        _ ≤ W.inherentVal (A.bundle k) := hSmin g' hg'S
        _ = virtualValueOn W.toMonotoneValuation A rem k := hvviEq.symm
        _ ≤ virtualValueOn W.toMonotoneValuation A' rem k := hvv_ge k hk
    · have hg'Old : g' ∈ A.bundle k := by simpa [A', replaceBundle_ne A S hSalloc hki] using hg'
      have hrelSub : W.inherentVal (A.bundle k \ {g'}) = W.bundleVal k (A.bundle k \ {g'}) := by
        symm
        refine W.bundleVal_eq_inherentVal_of_forall_pos fun x hx => ?_
        have hxRel := h42.relevantGoods_eq hk ▸ (Finset.mem_sdiff.1 hx).1
        exact (W.mem_relevantGoods_iff.1 hxRel).2
      calc W.inherentVal (A'.bundle k \ {g'})
          = W.inherentVal (A.bundle k \ {g'}) := by rw [replaceBundle_ne A S hSalloc hki]
        _ = W.bundleVal k (A.bundle k \ {g'}) := hrelSub
        _ ≤ virtualValueOn W.toMonotoneValuation A rem k := h43 k hk k hk g' hg'Old
        _ ≤ virtualValueOn W.toMonotoneValuation A' rem k := hvv_ge k hk
  have hpot : Prod.Lex (· < ·) (· < ·) (pqraxPotential W rem A) (pqraxPotential W rem A') := by
    refine Prod.Lex.right _ ?_
    refine Finset.prod_lt_prod₀ (fun k hk => hpos k hk) (fun k hk => ?_) ⟨i, hi, ?_⟩
    · rw [h42.bundleVal_eq_inherentVal hk, h42'.bundleVal_eq_inherentVal hk]
      exact hval_ge k hk
    · rw [h42.bundleVal_eq_inherentVal hi, h42'.bundleVal_eq_inherentVal hi]
      simpa [A', replaceBundle_self] using hSgt
  exact ⟨h42', h43', hpos', hpot, hvv_ge⟩


end P2Core

end Papers.arxiv_2407_05139
