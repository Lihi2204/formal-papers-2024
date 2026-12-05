module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fahrbach, Srikumar Ramalingam,
   Morteza Zadimoghaddam, Sara Ahmadian, Gui Citovsky, Giulia DeSalvo, "GIST: Greedy Independent
   Set Thresholding for Max-Min Diversification with Submodular Utility", arXiv:2405.18754,
   https://arxiv.org/abs/2405.18754. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18754.Defs
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.Clique
public import CslibFrontier.Computability.PCP.Approximation.IndependentSet
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness of Approximation for Max-Min Diversification with Linear Utility

This module formalizes **Theorem 4.2** (`thm:two_over_three_hardness`) of Fahrbach et al.
(`arXiv:2405.18754`): for every `ε > 0`, it is NP-hard to approximate the Max-Min Diversification
with Monotone Linear Utility problem (`f(S) = ∑ v ∈ S, w(v) + λ · div(S)`) within a factor of
`2/3 + ε` in general finite metric spaces.

The proof reduces directly from `Cslib.Complexity.GapClique_npHard` (Håstad / Zuckerman / FGLSS
inapproximability of maximum clique, proved unconditionally in `CslibFrontier`), constructing a
genuine `{1, 2}`-metric space on the vertices of the input graph with integer weights `w(v) = q`
and diversity weight `λ = (q - 1) · m`.

## Main definitions

* `Papers.arxiv_2405_18754.LinearMDMSInstance`: explicit finite metric space instance for
  max-min diversification with nonnegative integer weights and pairwise integer distances.
* `Papers.arxiv_2405_18754.LinearMDMSInstance.IsValid`, `.toMetricSpace`, `.obj`, `.opt`,
  `.objNat`: validity predicate (genuine `MetricSpace`), real objective `mdmsObj`, optimal value
  `mdmsOpt`, and polynomial-time integer objective evaluator.
* `Papers.arxiv_2405_18754.GapLinearMDMS`: gap promise problem for linear MDMS.
* `Papers.arxiv_2405_18754.cliqueToLinearMDMS`: polynomial-time gap-preserving reduction from
  `GapClique (1 / q)` to `GapLinearMDMS ((2q - 1) / (3q - 2))`.

## Main results

* `Papers.arxiv_2405_18754.GapLinearMDMS_npHard`: **Theorem 4.2** (gap problem form) — for
  `0 < ε < 1/3`, `GapLinearMDMS (2/3 + ε)` is NP-hard.
* `Papers.arxiv_2405_18754.P_eq_NP_of_linearMDMS_approx`: **Theorem 4.2** (approximation
  algorithm form) — for any `ε > 0`, any polynomial-time `(2/3 + ε)`-approximation algorithm for
  linear MDMS implies `P = NP`.
-/

public section

namespace Papers.arxiv_2405_18754

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Finite metric instances for linear MDMS -/

/-- An explicit finite instance of Max-Min Diversification with Monotone Linear Utility.
The ground set is `Fin inst.size` where `inst.size = inst.weights.length`; `distTable` stores
the `size × size` matrix of pairwise nonnegative integer distances, `weights` stores the
nonnegative integer vertex weights `w(i)`, `lam` is the diversity weight `λ`, `k` is the
cardinality budget, and `target` is the decision threshold for gap problems. -/
@[ext]
structure LinearMDMSInstance where
  /-- Pairwise integer distance matrix (row-major). -/
  distTable : List (List ℕ)
  /-- Nonnegative integer vertex weights `w(i)`. -/
  weights : List ℕ
  /-- Nonnegative integer diversity trade-off parameter `λ`. -/
  lam : ℕ
  /-- Cardinality budget `k`. -/
  k : ℕ
  /-- Objective threshold for the gap promise problem. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `LinearMDMSInstance`. -/
enc_structure encLinearMDMSInstance : LinearMDMSInstance where
  distTable : (encList (encList encNat)),
  weights : (encList encNat),
  lam : encNat,
  k : encNat,
  target : encNat

namespace LinearMDMSInstance

/-- Number of ground-set points `|V|`. -/
def size (inst : LinearMDMSInstance) : ℕ :=
  inst.weights.length

/-- Pairwise integer distance lookup `d(i, j)`. -/
def distNat (inst : LinearMDMSInstance) (i j : ℕ) : ℕ :=
  (inst.distTable.getD i []).getD j 0

/-- An instance is valid when `distTable` is a `size × size` matrix defining a genuine finite
metric space on `Fin inst.size`. -/
def IsValid (inst : LinearMDMSInstance) : Prop :=
  inst.distTable.length = inst.size ∧
  (∀ row ∈ inst.distTable, row.length = inst.size) ∧
  (∀ i : Fin inst.size, inst.distNat i.1 i.1 = 0) ∧
  (∀ i j : Fin inst.size, inst.distNat i.1 j.1 = 0 → i = j) ∧
  (∀ i j : Fin inst.size, inst.distNat i.1 j.1 = inst.distNat j.1 i.1) ∧
  (∀ i j l : Fin inst.size,
    inst.distNat i.1 l.1 ≤ inst.distNat i.1 j.1 + inst.distNat j.1 l.1)

/-- The genuine `MetricSpace` on `Fin inst.size` induced by a valid `LinearMDMSInstance`. -/
@[instance_reducible]
def toMetricSpace (inst : LinearMDMSInstance) (h : inst.IsValid) : MetricSpace (Fin inst.size) :=
  MetricSpace.ofDistTopology
    (fun i j ↦ (inst.distNat i.1 j.1 : ℝ))
    (fun i ↦ by exact_mod_cast h.2.2.1 i)
    (fun i j ↦ by exact_mod_cast h.2.2.2.2.1 i j)
    (fun i j l ↦ by exact_mod_cast h.2.2.2.2.2 i j l)
    (fun s ↦ by
      refine ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun _ ↦ trivial⟩
      have hxy : inst.distNat x.1 y.1 = 0 := by
        have hlt : (inst.distNat x.1 y.1 : ℝ) < 1 := hy
        have hnat : inst.distNat x.1 y.1 < 1 := by exact_mod_cast hlt
        omega
      rw [← h.2.2.2.1 x y hxy]
      exact hx)
    (fun i j hij ↦ h.2.2.2.1 i j (by exact_mod_cast hij))

/-- Weight function `w(i)` as a real number. -/
def weightReal (inst : LinearMDMSInstance) (i : Fin inst.size) : ℝ :=
  (inst.weights.getD i.1 0 : ℝ)

/-- Linear utility function `g(S) = ∑ i ∈ S, w(i)`. -/
def utility (inst : LinearMDMSInstance) (S : Finset (Fin inst.size)) : ℝ :=
  ∑ i ∈ S, inst.weightReal i

/-- The MDMS objective `f(S) = g(S) + λ · div(S)` on a valid instance. -/
noncomputable def obj (inst : LinearMDMSInstance) (h : inst.IsValid)
    (S : Finset (Fin inst.size)) : ℝ :=
  let _ := inst.toMetricSpace h
  mdmsObj (Finset.univ : Finset (Fin inst.size)) inst.utility (inst.lam : ℝ) S

/-- The optimal MDMS objective value `OPT` on a valid instance (and `0` outside valid instances). -/
noncomputable def opt (inst : LinearMDMSInstance) : ℝ := by
  classical
  exact if h : inst.IsValid then
    let _ := inst.toMetricSpace h
    mdmsOpt (Finset.univ : Finset (Fin inst.size)) inst.utility (inst.lam : ℝ) inst.k
  else 0

/-- Interpret a list of candidate vertex indices `S : List ℕ` as a subset of `Fin inst.size`. -/
def toFinset (inst : LinearMDMSInstance) (S : List ℕ) : Finset (Fin inst.size) :=
  Finset.univ.filter fun i ↦ i.1 ∈ S

/-- Canonical deduplicated list of selected vertex indices in `0, ..., size - 1`. -/
def selectedIndices (inst : LinearMDMSInstance) (S : List ℕ) : List ℕ :=
  (List.range inst.size).filter fun i ↦ decide (i ∈ S)

/-- Integer diameter of `Fin inst.size` computed by scanning all pairs. -/
def diamNat (inst : LinearMDMSInstance) : ℕ :=
  ((List.range inst.size).flatMap fun i ↦
    (List.range inst.size).map fun j ↦ inst.distNat i j).foldl max 0

/-- Integer diversity of a candidate vertex list `S : List ℕ`. -/
def divNat (inst : LinearMDMSInstance) (S : List ℕ) : ℕ :=
  let T := inst.selectedIndices S
  if T.length < 2 then inst.diamNat
  else
    (T.flatMap fun i ↦
      (T.filter fun j ↦ decide (i ≠ j)).map fun j ↦ inst.distNat i j).foldl min inst.diamNat

/-- Exact integer MDMS objective of a candidate vertex list `S : List ℕ`. -/
def objNat (inst : LinearMDMSInstance) (S : List ℕ) : ℕ :=
  let T := inst.selectedIndices S
  (T.map fun i ↦ inst.weights.getD i 0).sum + inst.lam * inst.divNat S

theorem opt_eq_of_isValid {inst : LinearMDMSInstance} (h : inst.IsValid) :
    inst.opt =
      let _ := inst.toMetricSpace h
      mdmsOpt (Finset.univ : Finset (Fin inst.size)) inst.utility (inst.lam : ℝ) inst.k := by
  classical
  simp only [opt, dite_eq_left h]

theorem obj_le_opt {inst : LinearMDMSInstance} (h : inst.IsValid)
    {S : Finset (Fin inst.size)} (hcard : S.card ≤ inst.k) :
    inst.obj h S ≤ inst.opt := by
  rw [opt_eq_of_isValid h]
  let _ := inst.toMetricSpace h
  exact mdmsObj_le_mdmsOpt (V := Finset.univ) (g := inst.utility) (lam := inst.lam)
    (Finset.subset_univ S) hcard

private theorem foldl_max_eq_zero_or_mem (l : List ℕ) (a : ℕ) :
    l.foldl max a = a ∨ l.foldl max a ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (max a x) with h | h
    · rw [h]
      rcases max_choice a x with hm | hm
      · exact Or.inl hm
      · right; rw [hm]; exact List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem foldl_min_eq_init_or_mem (l : List ℕ) (a : ℕ) :
    l.foldl min a = a ∨ l.foldl min a ∈ l := by
  induction l generalizing a with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (min a x) with h | h
    · rw [h]
      rcases min_choice a x with hm | hm
      · exact Or.inl hm
      · right; rw [hm]; exact List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem le_foldl_max_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (le_max_left a x).trans (ih (max a x))

private theorem mem_le_foldl_max {l : List ℕ} {a x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact (le_max_right a x).trans (le_foldl_max_init ys (max a x))
    · exact ih hx'

private theorem foldl_max_le {l : List ℕ} {a b : ℕ} (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b := by
  rcases foldl_max_eq_zero_or_mem l a with h | h
  · rw [h]; exact ha
  · exact hl _ h

private theorem foldl_min_le_init (l : List ℕ) (a : ℕ) : l.foldl min a ≤ a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact (ih (min a x)).trans (min_le_left a x)

private theorem foldl_min_le_mem {l : List ℕ} {a x : ℕ} (hx : x ∈ l) : l.foldl min a ≤ x := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact (foldl_min_le_init ys (min a x)).trans (min_le_right a x)
    · exact ih hx'

private theorem le_foldl_min {l : List ℕ} {a b : ℕ} (hb : b ≤ a) (hl : ∀ x ∈ l, b ≤ x) :
    b ≤ l.foldl min a := by
  rcases foldl_min_eq_init_or_mem l a with h | h
  · rw [h]; exact hb
  · exact hl _ h

private theorem nodup_selectedIndices (inst : LinearMDMSInstance) (S : List ℕ) :
    (inst.selectedIndices S).Nodup :=
  (List.nodup_range).filter _

private theorem mem_selectedIndices_iff (inst : LinearMDMSInstance) (S : List ℕ) (i : ℕ) :
    i ∈ inst.selectedIndices S ↔ i < inst.size ∧ i ∈ S := by
  simp [selectedIndices, List.mem_filter, List.mem_range]

theorem length_selectedIndices (inst : LinearMDMSInstance) (S : List ℕ) :
    (inst.selectedIndices S).length = (inst.toFinset S).card := by
  have h1 : (inst.selectedIndices S).toFinset.card = (inst.selectedIndices S).length :=
    List.toFinset_card_of_nodup (nodup_selectedIndices inst S)
  rw [← h1]
  refine Finset.card_bij (fun i hi ↦ ⟨i, (mem_selectedIndices_iff inst S i).1
      (List.mem_toFinset.1 hi) |>.1⟩) ?_ ?_ ?_
  · intro i hi
    simp only [toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((mem_selectedIndices_iff inst S i).1 (List.mem_toFinset.1 hi)).2
  · intro i₁ _ i₂ _ h
    exact congrArg Fin.val h
  · intro ⟨i, hi⟩ hmem
    simp only [toFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact ⟨i, List.mem_toFinset.2 ((mem_selectedIndices_iff inst S i).2 ⟨hi, hmem⟩), rfl⟩

theorem cast_diamNat_eq_diameter (inst : LinearMDMSInstance) (h : inst.IsValid) :
    (inst.diamNat : ℝ) =
      let _ := inst.toMetricSpace h
      diameter (Finset.univ : Finset (Fin inst.size)) := by
  let _ := inst.toMetricSpace h
  set L := (List.range inst.size).flatMap fun i ↦
    (List.range inst.size).map fun j ↦ inst.distNat i j
  have hdist : ∀ i j : Fin inst.size, dist i j = (inst.distNat i.1 j.1 : ℝ) := fun _ _ ↦ rfl
  apply le_antisymm
  · rcases foldl_max_eq_zero_or_mem L 0 with h0 | hmem
    · change ((L.foldl max 0 : ℕ) : ℝ) ≤ _
      rw [h0, Nat.cast_zero]
      exact diameter_nonneg _
    · change ((L.foldl max 0 : ℕ) : ℝ) ≤ _
      simp only [L, List.mem_flatMap, List.mem_map, List.mem_range] at hmem
      obtain ⟨i, hi, j, hj, heq⟩ := hmem
      rw [← heq, ← hdist ⟨i, hi⟩ ⟨j, hj⟩]
      exact dist_le_diameter (Finset.mem_univ _) (Finset.mem_univ _)
  · rcases (Finset.univ : Finset (Fin inst.size)).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, diameter_empty]
      exact Nat.cast_nonneg _
    · refine (diameter_le_iff hne).2 fun i _ j _ ↦ ?_
      rw [hdist]
      have hmem : inst.distNat i.1 j.1 ∈ L := by
        simp only [L, List.mem_flatMap, List.mem_map, List.mem_range]
        exact ⟨i.1, i.2, j.1, j.2, rfl⟩
      exact_mod_cast mem_le_foldl_max (a := 0) hmem

theorem cast_divNat_eq_diversity (inst : LinearMDMSInstance) (h : inst.IsValid) (S : List ℕ) :
    (inst.divNat S : ℝ) =
      let _ := inst.toMetricSpace h
      diversity (Finset.univ : Finset (Fin inst.size)) (inst.toFinset S) := by
  let _ := inst.toMetricSpace h
  have hdist : ∀ i j : Fin inst.size, dist i j = (inst.distNat i.1 j.1 : ℝ) := fun _ _ ↦ rfl
  unfold divNat
  dsimp only
  rw [length_selectedIndices]
  by_cases hlt : (inst.toFinset S).card < 2
  · simp only [hlt, ↓reduceIte]
    rw [diversity_eq_diameter_of_card_le_one (V := Finset.univ) (by omega)]
    exact cast_diamNat_eq_diameter inst h
  · simp only [hlt, ↓reduceIte]
    have hge : 2 ≤ (inst.toFinset S).card := Nat.le_of_not_lt hlt
    set T := inst.selectedIndices S
    set L := T.flatMap fun i ↦ (T.filter fun j ↦ decide (i ≠ j)).map fun j ↦ inst.distNat i j
    apply le_antisymm
    · refine le_diversity_of_card_ge_two hge fun i hi j hj hne ↦ ?_
      rw [hdist]
      have hiT : i.1 ∈ T := (mem_selectedIndices_iff inst S i.1).2
        ⟨i.2, (Finset.mem_filter.1 hi).2⟩
      have hjT : j.1 ∈ T := (mem_selectedIndices_iff inst S j.1).2
        ⟨j.2, (Finset.mem_filter.1 hj).2⟩
      have hne' : i.1 ≠ j.1 := fun heq ↦ hne (Fin.ext heq)
      have hmem : inst.distNat i.1 j.1 ∈ L := by
        simp only [L, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨i.1, hiT, j.1, ⟨hjT, hne'⟩, rfl⟩
      exact_mod_cast foldl_min_le_mem (a := inst.diamNat) hmem
    · obtain ⟨u, hu, v, hv, huv, hdiv⟩ :=
        exists_dist_eq_diversity (V := Finset.univ) hge
      rw [← hdiv, hdist]
      have hle_diam : inst.distNat u.1 v.1 ≤ inst.diamNat := by
        have h1 : (inst.distNat u.1 v.1 : ℝ) ≤ (inst.diamNat : ℝ) := by
          rw [cast_diamNat_eq_diameter inst h, ← hdist]
          exact dist_le_diameter (Finset.mem_univ u) (Finset.mem_univ v)
        exact_mod_cast h1
      have hmin_ge :
          ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ L.foldl min inst.diamNat = inst.distNat i j := by
        rcases foldl_min_eq_init_or_mem L inst.diamNat with heq | hmem
        · have huT : u.1 ∈ T := (mem_selectedIndices_iff inst S u.1).2
            ⟨u.2, (Finset.mem_filter.1 hu).2⟩
          have hvT : v.1 ∈ T := (mem_selectedIndices_iff inst S v.1).2
            ⟨v.2, (Finset.mem_filter.1 hv).2⟩
          have huv' : u.1 ≠ v.1 := fun he ↦ huv (Fin.ext he)
          have hmem_uv : inst.distNat u.1 v.1 ∈ L := by
            simp only [L, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact ⟨u.1, huT, v.1, ⟨hvT, huv'⟩, rfl⟩
          have hle1 : L.foldl min inst.diamNat ≤ inst.distNat u.1 v.1 :=
            foldl_min_le_mem hmem_uv
          have hge1 : inst.diamNat ≤ inst.distNat u.1 v.1 := heq ▸ hle1
          exact ⟨u.1, huT, v.1, hvT, huv', by omega⟩
        · simp only [L, List.mem_flatMap, List.mem_map, List.mem_filter,
            decide_eq_true_eq] at hmem
          obtain ⟨i, hi, j, ⟨hj, hne⟩, heq⟩ := hmem
          exact ⟨i, hi, j, hj, hne, heq.symm⟩
      obtain ⟨i, hiT, j, hjT, hne, hfold⟩ := hmin_ge
      rw [hfold]
      have hi_lt : i < inst.size := ((mem_selectedIndices_iff inst S i).1 hiT).1
      have hj_lt : j < inst.size := ((mem_selectedIndices_iff inst S j).1 hjT).1
      have hiS : (⟨i, hi_lt⟩ : Fin inst.size) ∈ inst.toFinset S :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ((mem_selectedIndices_iff inst S i).1 hiT).2⟩
      have hjS : (⟨j, hj_lt⟩ : Fin inst.size) ∈ inst.toFinset S :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ((mem_selectedIndices_iff inst S j).1 hjT).2⟩
      have hneF : (⟨i, hi_lt⟩ : Fin inst.size) ≠ ⟨j, hj_lt⟩ := fun he ↦ hne (congrArg Fin.val he)
      have h1 : diversity (Finset.univ : Finset (Fin inst.size)) (inst.toFinset S) ≤
          dist (⟨i, hi_lt⟩ : Fin inst.size) ⟨j, hj_lt⟩ :=
        diversity_le_dist hiS hjS hneF
      rw [← hdiv, hdist, hdist] at h1
      exact h1

theorem cast_objNat_eq_obj (inst : LinearMDMSInstance) (h : inst.IsValid) (S : List ℕ) :
    (inst.objNat S : ℝ) = inst.obj h (inst.toFinset S) := by
  let _ := inst.toMetricSpace h
  unfold objNat obj
  rw [mdmsObj_eq_add, Nat.cast_add, Nat.cast_mul, cast_divNat_eq_diversity inst h S]
  congr 1
  unfold utility weightReal
  have hnodup := nodup_selectedIndices inst S
  rw [← List.sum_toFinset _ hnodup, Nat.cast_sum]
  refine Finset.sum_bij (fun i hi ↦ ⟨i, ((mem_selectedIndices_iff inst S i).1
      (List.mem_toFinset.1 hi)).1⟩) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ((mem_selectedIndices_iff inst S i).1 (List.mem_toFinset.1 hi)).2⟩
  · intro i₁ _ i₂ _ he
    exact congrArg Fin.val he
  · intro ⟨i, hi⟩ hmem
    exact ⟨i, List.mem_toFinset.2 ((mem_selectedIndices_iff inst S i).2
      ⟨hi, (Finset.mem_filter.1 hmem).2⟩), rfl⟩
  · intro i _; rfl

/-! ### Polynomial-time computability of the exact integer evaluator `objNat` -/

private theorem computableInPolyTime_binary_max :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ max p.1 p.2) (encPair encNat encNat) encNat := by
  have heq : (fun p : ℕ × ℕ ↦ max p.1 p.2) =
      fun p ↦ if decide (p.1 < p.2) then p.2 else p.1 := by
    funext p
    by_cases h : p.1 < p.2
    · simp [h, max_eq_right h.le]
    · simp [h, max_eq_left (Nat.le_of_not_lt h)]
  rw [heq]
  have hcond : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.1 < p.2))
      (encPair encNat encNat) encBool := by fun_prop
  exact hcond.ite' (ComputableInPolyTime.snd encNat encNat)
    (ComputableInPolyTime.fst encNat encNat)

private theorem computableInPolyTime_binary_min :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ min p.1 p.2) (encPair encNat encNat) encNat := by
  have heq : (fun p : ℕ × ℕ ↦ min p.1 p.2) =
      fun p ↦ if decide (p.1 < p.2) then p.1 else p.2 := by
    funext p
    by_cases h : p.1 < p.2
    · simp [h, min_eq_left h.le]
    · simp [h, min_eq_right (Nat.le_of_not_lt h)]
  rw [heq]
  have hcond : ComputableInPolyTime (fun p : ℕ × ℕ ↦ decide (p.1 < p.2))
      (encPair encNat encNat) encBool := by fun_prop
  exact hcond.ite' (ComputableInPolyTime.fst encNat encNat)
    (ComputableInPolyTime.snd encNat encNat)

private theorem computableInPolyTime_listFoldlMax :
    ComputableInPolyTime (fun l : List ℕ ↦ l.foldl max 0) (encList encNat) encNat := by
  refine ComputableInPolyTime.foldl' (encA := encNat) (encB := encNat) (encL := encList encNat)
    ComputableInPolyTime.id' (ComputableInPolyTime.const 0) computableInPolyTime_binary_max
    (B := fun l ↦ (encList encNat l).length) .self (fun l i _ ↦ ?_)
  rcases foldl_max_eq_zero_or_mem (l.take i) 0 with h0 | hmem
  · rw [h0]; simp [encNat_apply]
  · exact length_le_encList_of_mem encNat (List.mem_of_mem_take hmem)

private theorem computableInPolyTime_listFoldlMin :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ p.2.foldl min p.1)
      (encPair encNat (encList encNat)) encNat := by
  refine ComputableInPolyTime.foldl' (encA := encNat) (encB := encNat) (encL := encList encNat)
    (ComputableInPolyTime.snd encNat (encList encNat))
    (ComputableInPolyTime.fst encNat (encList encNat))
    computableInPolyTime_binary_min
    (B := fun p ↦ (encPair encNat (encList encNat) p).length) .self (fun p i _ ↦ ?_)
  rcases foldl_min_eq_init_or_mem (p.2.take i) p.1 with h0 | hmem
  · rw [h0]
    simp only [length_encPair]
    omega
  · have h1 := length_le_encList_of_mem encNat (List.mem_of_mem_take hmem)
    simp only [length_encPair]
    omega

private theorem computableInPolyTime_distNat_unary :
    ComputableInPolyTime (fun p : (LinearMDMSInstance × ℕ) × ℕ ↦ p.1.1.distNat p.1.2 p.2)
      (encPair (encPair encLinearMDMSInstance encUnary) encUnary) encNat := by
  unfold distNat
  fun_prop

private theorem computableInPolyTime_selectedIndices :
    ComputableInPolyTime (fun p : LinearMDMSInstance × List ℕ ↦ p.1.selectedIndices p.2)
      (encPair encLinearMDMSInstance (encList encNat)) (encList encUnary) := by
  unfold selectedIndices size
  have hrange : ComputableInPolyTime
      (fun p : LinearMDMSInstance × List ℕ ↦ List.range p.1.weights.length)
      (encPair encLinearMDMSInstance (encList encNat)) (encList encUnary) := by fun_prop
  have htest : ComputableInPolyTime
      (fun q : (LinearMDMSInstance × List ℕ) × ℕ ↦ decide (q.2 ∈ q.1.2))
      (encPair (encPair encLinearMDMSInstance (encList encNat)) encUnary) encBool := by
    have hbin : ComputableInPolyTime
        (fun q : (LinearMDMSInstance × List ℕ) × ℕ ↦ q.2)
        (encPair (encPair encLinearMDMSInstance (encList encNat)) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd (encPair encLinearMDMSInstance (encList encNat)) encUnary)
    have hlist : ComputableInPolyTime
        (fun q : (LinearMDMSInstance × List ℕ) × ℕ ↦ q.1.2)
        (encPair (encPair encLinearMDMSInstance (encList encNat)) encUnary) (encList encNat) := by
      fun_prop
    have hmem : ComputableInPolyTime (fun r : ℕ × List ℕ ↦ decide (r.1 ∈ r.2))
        (encPair encNat (encList encNat)) encBool := by fun_prop
    exact hmem.comp (hbin.prod hlist)
  exact ComputableInPolyTime.filterWithInput hrange htest

private theorem computableInPolyTime_diamNat :
    ComputableInPolyTime diamNat encLinearMDMSInstance encNat := by
  unfold diamNat size
  have hflat : ComputableInPolyTime
      (fun inst : LinearMDMSInstance ↦
        (List.range inst.weights.length).flatMap fun i ↦
          (List.range inst.weights.length).map fun j ↦ inst.distNat i j)
      encLinearMDMSInstance (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (by fun_prop) ?_
    refine ComputableInPolyTime.mapWithInput (by fun_prop) computableInPolyTime_distNat_unary
  exact computableInPolyTime_listFoldlMax.comp hflat

private theorem computableInPolyTime_divNat :
    ComputableInPolyTime (fun p : LinearMDMSInstance × List ℕ ↦ p.1.divNat p.2)
      (encPair encLinearMDMSInstance (encList encNat)) encNat := by
  unfold divNat
  have hT := computableInPolyTime_selectedIndices
  have hcond : ComputableInPolyTime
      (fun p : LinearMDMSInstance × List ℕ ↦ decide ((p.1.selectedIndices p.2).length < 2))
      (encPair encLinearMDMSInstance (encList encNat)) encBool :=
    ComputableInPolyTime.unary_lt'
      ((ComputableInPolyTime.length_list encUnary).comp hT)
      (ComputableInPolyTime.const 2)
  have hdiam : ComputableInPolyTime
      (fun p : LinearMDMSInstance × List ℕ ↦ p.1.diamNat)
      (encPair encLinearMDMSInstance (encList encNat)) encNat :=
    computableInPolyTime_diamNat.comp
      (ComputableInPolyTime.fst encLinearMDMSInstance (encList encNat))
  have hpairs : ComputableInPolyTime
      (fun p : LinearMDMSInstance × List ℕ ↦
        (p.1.selectedIndices p.2).flatMap fun i ↦
          ((p.1.selectedIndices p.2).filter fun j ↦ decide (i ≠ j)).map
            fun j ↦ p.1.distNat i j)
      (encPair encLinearMDMSInstance (encList encNat)) (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput hT ?_
    have hfilt : ComputableInPolyTime
        (fun q : (LinearMDMSInstance × List ℕ) × ℕ ↦
          (q.1.1.selectedIndices q.1.2).filter fun j ↦ decide (q.2 ≠ j))
        (encPair (encPair encLinearMDMSInstance (encList encNat)) encUnary) (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        (hT.comp (ComputableInPolyTime.fst _ encUnary)) ?_
      exact ComputableInPolyTime.decide_ne
        ((ComputableInPolyTime.snd _ encUnary).comp (ComputableInPolyTime.fst _ encUnary))
        (ComputableInPolyTime.snd _ encUnary)
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    let encOuter := encPair (encPair (encPair encLinearMDMSInstance (encList encNat)) encUnary)
      encUnary
    have hinst : ComputableInPolyTime
        (fun r : ((LinearMDMSInstance × List ℕ) × ℕ) × ℕ ↦ r.1.1.1)
        encOuter encLinearMDMSInstance :=
      (ComputableInPolyTime.fst encLinearMDMSInstance (encList encNat)).comp
        ((ComputableInPolyTime.fst (encPair encLinearMDMSInstance (encList encNat)) encUnary).comp
          (ComputableInPolyTime.fst
            (encPair (encPair encLinearMDMSInstance (encList encNat)) encUnary) encUnary))
    have hi : ComputableInPolyTime
        (fun r : ((LinearMDMSInstance × List ℕ) × ℕ) × ℕ ↦ r.1.2)
        encOuter encUnary :=
      (ComputableInPolyTime.snd (encPair encLinearMDMSInstance (encList encNat)) encUnary).comp
        (ComputableInPolyTime.fst
          (encPair (encPair encLinearMDMSInstance (encList encNat)) encUnary) encUnary)
    have hj : ComputableInPolyTime
        (fun r : ((LinearMDMSInstance × List ℕ) × ℕ) × ℕ ↦ r.2)
        encOuter encUnary :=
      ComputableInPolyTime.snd
        (encPair (encPair encLinearMDMSInstance (encList encNat)) encUnary) encUnary
    have hstep := ((hinst.prod hi).prod hj).trans computableInPolyTime_distNat_unary
    exact hstep
  have hmin : ComputableInPolyTime
      (fun p : LinearMDMSInstance × List ℕ ↦
        ((p.1.selectedIndices p.2).flatMap fun i ↦
          ((p.1.selectedIndices p.2).filter fun j ↦ decide (i ≠ j)).map
            fun j ↦ p.1.distNat i j).foldl min p.1.diamNat)
      (encPair encLinearMDMSInstance (encList encNat)) encNat :=
    computableInPolyTime_listFoldlMin.comp (hdiam.prod hpairs)
  have heq : (fun p : LinearMDMSInstance × List ℕ ↦
      if (p.1.selectedIndices p.2).length < 2 then p.1.diamNat
      else ((p.1.selectedIndices p.2).flatMap fun i ↦
        ((p.1.selectedIndices p.2).filter fun j ↦ decide (i ≠ j)).map
          fun j ↦ p.1.distNat i j).foldl min p.1.diamNat) =
    fun p ↦ if decide ((p.1.selectedIndices p.2).length < 2) then p.1.diamNat
      else ((p.1.selectedIndices p.2).flatMap fun i ↦
        ((p.1.selectedIndices p.2).filter fun j ↦ decide (i ≠ j)).map
          fun j ↦ p.1.distNat i j).foldl min p.1.diamNat := by
    funext p; simp
  rw [heq]
  exact hcond.ite' hdiam hmin

/-- The exact integer objective `objNat` is computable in polynomial time. -/
theorem computableInPolyTime_objNat :
    ComputableInPolyTime (fun p : LinearMDMSInstance × List ℕ ↦ p.1.objNat p.2)
      (encPair encLinearMDMSInstance (encList encNat)) encNat := by
  unfold objNat
  have hT := computableInPolyTime_selectedIndices
  have hweights : ComputableInPolyTime
      (fun p : LinearMDMSInstance × List ℕ ↦
        ((p.1.selectedIndices p.2).map fun i ↦ p.1.weights.getD i 0).sum)
      (encPair encLinearMDMSInstance (encList encNat)) encNat := by
    refine ComputableInPolyTime.binary_sum.comp ?_
    refine ComputableInPolyTime.mapWithInput hT ?_
    have hw : ComputableInPolyTime
        (fun q : (LinearMDMSInstance × List ℕ) × ℕ ↦ q.1.1.weights)
        (encPair (encPair encLinearMDMSInstance (encList encNat)) encUnary) (encList encNat) := by
      fun_prop
    exact ComputableInPolyTime.listGetDWithInput hw (by fun_prop) 0
  have hlam : ComputableInPolyTime
      (fun p : LinearMDMSInstance × List ℕ ↦ p.1.lam)
      (encPair encLinearMDMSInstance (encList encNat)) encNat := by fun_prop
  exact ComputableInPolyTime.binary_add' hweights
    (ComputableInPolyTime.binary_mul' hlam computableInPolyTime_divNat)

end LinearMDMSInstance

/-! ### Gap problem and reduction from `GapClique` -/

/-- The gap promise problem for Max-Min Diversification with Linear Utility at ratio `r`:
YES instances are valid finite metric spaces with `OPT ≥ target`, and NO instances are valid
finite metric spaces with `OPT ≤ r · target < target`. -/
noncomputable def GapLinearMDMS (r : ℝ) : PromiseProblem LinearMDMSInstance where
  yes := { inst | inst.IsValid ∧ (inst.target : ℝ) ≤ inst.opt }
  no := { inst | inst.IsValid ∧ inst.opt ≤ r * (inst.target : ℝ) ∧
    r * (inst.target : ℝ) < (inst.target : ℝ) }
  disjoint := Set.disjoint_left.2 fun _ hyes hno ↦
    lt_irrefl _ ((hyes.2.trans hno.2.1).trans_lt hno.2.2)

theorem mem_yes_GapLinearMDMS {r : ℝ} {inst : LinearMDMSInstance} :
    inst ∈ (GapLinearMDMS r).yes ↔ inst.IsValid ∧ (inst.target : ℝ) ≤ inst.opt := by
  rfl

theorem mem_no_GapLinearMDMS {r : ℝ} {inst : LinearMDMSInstance} :
    inst ∈ (GapLinearMDMS r).no ↔
      inst.IsValid ∧ inst.opt ≤ r * (inst.target : ℝ) ∧
        r * (inst.target : ℝ) < (inst.target : ℝ) := by
  rfl

/-- Fixed 2-point valid YES gadget with `OPT = 4q - 2 = target`. -/
private def yesGadget (q : ℕ) : LinearMDMSInstance :=
  { distTable := [[0, 2], [2, 0]]
    weights := [q, q]
    lam := q - 1
    k := 2
    target := 4 * q - 2 }

/-- Fixed 2-point valid NO gadget with `OPT = 3` and `target = 5` (ratio `3/5 < 2/3`). -/
private def noGadget : LinearMDMSInstance :=
  { distTable := [[0, 1], [1, 0]]
    weights := [1, 1]
    lam := 1
    k := 2
    target := 5 }

/-- Polynomial-time reduction from `GapClique (1 / q)` to `GapLinearMDMS ((2q - 1) / (3q - 2))`
following the proof of Theorem 4.2 (`app:two_over_three_hardness`).

For non-degenerate instances (`m ≥ 2` and non-empty vertex set), each distinct vertex of `G`
becomes a point in a `{1, 2}`-metric space where adjacent vertices are at distance `2` and
distinct non-adjacent vertices are at distance `1`, with uniform weight `w(v) = q`, diversity
trade-off `λ = (q - 1) · m`, budget `k = m`, and target `(3q - 2) · m`. Degenerate instances
(`m ≤ 1` or empty graph) are decided in `O(1)` time and mapped to fixed valid 2-point gadgets. -/
def cliqueToLinearMDMS (q : ℕ) (x : CliqueInstance) : LinearMDMSInstance :=
  let vs := x.graph.distinctVertices
  if decide (vs.length = 0) || decide (x.m < 2) then
    if decide (x.m = 0) || (decide (x.m = 1) && decide (0 < vs.length)) then
      yesGadget q
    else
      noGadget
  else
    { distTable := vs.map fun u ↦ vs.map fun v ↦
        if decide (u = v) then 0 else if x.graph.adjBool u v then 2 else 1
      weights := List.replicate vs.length q
      lam := (q - 1) * x.m
      k := x.m
      target := (3 * q - 2) * x.m }

private theorem yesGadget_isValid (q : ℕ) : (yesGadget q).IsValid := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro row hrow
    simp only [yesGadget, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [yesGadget, LinearMDMSInstance.distNat]
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [yesGadget, LinearMDMSInstance.distNat]

private theorem noGadget_isValid : noGadget.IsValid := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro row hrow
    simp only [noGadget, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl <;> rfl
  · intro i; fin_cases i <;> rfl
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [noGadget, LinearMDMSInstance.distNat]
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · intro i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [noGadget, LinearMDMSInstance.distNat]

private theorem yesGadget_opt_ge {q : ℕ} (hq : 2 ≤ q) :
    ((yesGadget q).target : ℝ) ≤ (yesGadget q).opt := by
  have hv := yesGadget_isValid q
  have hobj := LinearMDMSInstance.obj_le_opt hv (S := Finset.univ) (by
    rw [Finset.card_univ, Fintype.card_fin]; rfl)
  refine le_trans ?_ hobj
  have hcast := LinearMDMSInstance.cast_objNat_eq_obj (yesGadget q) hv [0, 1]
  have hfin : (yesGadget q).toFinset [0, 1] = Finset.univ := by
    ext i; fin_cases i <;> simp [LinearMDMSInstance.toFinset]
  rw [hfin] at hcast
  rw [← hcast]
  have hval : (yesGadget q).objNat [0, 1] = 4 * q - 2 := by
    have hsel : (yesGadget q).selectedIndices [0, 1] = [0, 1] := rfl
    have hdiv : (yesGadget q).divNat [0, 1] = 2 := rfl
    rw [LinearMDMSInstance.objNat, hsel, hdiv]
    simp only [yesGadget, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.getD_cons_zero, List.getD_cons_succ]
    omega
  rw [hval]
  simp [yesGadget]

private theorem noGadget_opt_le : noGadget.opt ≤ (3 : ℝ) := by
  have hv := noGadget_isValid
  rw [LinearMDMSInstance.opt_eq_of_isValid hv]
  let _ := noGadget.toMetricSpace hv
  obtain ⟨S, -, -, hopt⟩ := exists_mdmsOpt_eq (Finset.univ : Finset (Fin noGadget.size))
    noGadget.utility (noGadget.lam : ℝ) noGadget.k
  rw [← hopt, mdmsObj_eq_add]
  have hdiam : diameter (Finset.univ : Finset (Fin noGadget.size)) ≤ 1 := by
    refine (diameter_le_iff ⟨⟨0, by decide⟩, Finset.mem_univ _⟩).2 fun i _ j _ ↦ ?_
    change (noGadget.distNat i.1 j.1 : ℝ) ≤ 1
    fin_cases i <;> fin_cases j <;> norm_num [noGadget, LinearMDMSInstance.distNat]
  have hdiv : diversity (Finset.univ : Finset (Fin noGadget.size)) S ≤ 1 :=
    (diversity_le_diameter (Finset.subset_univ S)).trans hdiam
  have hu : noGadget.utility S ≤ 2 := by
    calc noGadget.utility S
        ≤ noGadget.utility Finset.univ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦
            Nat.cast_nonneg _
      _ = 2 := by
          have h1 : ∀ i ∈ (Finset.univ : Finset (Fin noGadget.size)), noGadget.weightReal i = 1 :=
            fun i _ ↦ by fin_cases i <;> norm_num [LinearMDMSInstance.weightReal, noGadget]
          rw [LinearMDMSInstance.utility, Finset.sum_congr rfl h1, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin]
          norm_num [noGadget, LinearMDMSInstance.size]
  have hlam : (noGadget.lam : ℝ) = 1 := by simp [noGadget]
  rw [hlam]
  linarith

private theorem cliqueToLinearMDMS_distNat_main {q : ℕ} {x : CliqueInstance}
    (hmain : ¬ (x.graph.distinctVertices.length = 0 ∨ x.m < 2))
    {i j : ℕ} (hi : i < x.graph.distinctVertices.length)
    (hj : j < x.graph.distinctVertices.length) :
    (cliqueToLinearMDMS q x).distNat i j =
      if x.graph.distinctVertices[i] = x.graph.distinctVertices[j] then 0
      else if x.graph.adjBool x.graph.distinctVertices[i] x.graph.distinctVertices[j] then 2
      else 1 := by
  have hcond : (decide (x.graph.distinctVertices.length = 0) || decide (x.m < 2)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact not_or.1 hmain
  simp only [cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte,
    LinearMDMSInstance.distNat]
  have hrow :
      (x.graph.distinctVertices.map fun u ↦ x.graph.distinctVertices.map fun v ↦
        if decide (u = v) then 0 else if x.graph.adjBool u v then 2 else 1).getD i [] =
      x.graph.distinctVertices.map fun v ↦
        if decide (x.graph.distinctVertices[i] = v) then 0
        else if x.graph.adjBool x.graph.distinctVertices[i] v then 2 else 1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi),
      Option.getD_some, List.getElem_map]
  rw [hrow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj),
    Option.getD_some, List.getElem_map]
  simp

private theorem cliqueToLinearMDMS_isValid (q : ℕ) (x : CliqueInstance) :
    (cliqueToLinearMDMS q x).IsValid := by
  by_cases hdeg : x.graph.distinctVertices.length = 0 ∨ x.m < 2
  · have hcond : (decide (x.graph.distinctVertices.length = 0) || decide (x.m < 2)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact hdeg
    simp only [cliqueToLinearMDMS, hcond, ↓reduceIte]
    split_ifs
    · exact yesGadget_isValid q
    · exact noGadget_isValid
  · have hcond : (decide (x.graph.distinctVertices.length = 0) || decide (x.m < 2)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact not_or.1 hdeg
    have hsize : (cliqueToLinearMDMS q x).size = x.graph.distinctVertices.length := by
      simp only [cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte,
        LinearMDMSInstance.size, List.length_replicate]
    have hnodup : x.graph.distinctVertices.Nodup := Graph.nodup_distinctVertices x.graph
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte,
        LinearMDMSInstance.size, List.length_map, List.length_replicate]
    · intro row hrow
      simp only [cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte,
        List.mem_map] at hrow
      obtain ⟨u, -, rfl⟩ := hrow
      simp [hsize]
    · intro i
      have hi : i.1 < x.graph.distinctVertices.length := hsize ▸ i.2
      rw [cliqueToLinearMDMS_distNat_main hdeg hi hi]
      simp
    · intro i j hij
      have hi : i.1 < x.graph.distinctVertices.length := hsize ▸ i.2
      have hj : j.1 < x.graph.distinctVertices.length := hsize ▸ j.2
      rw [cliqueToLinearMDMS_distNat_main hdeg hi hj] at hij
      by_cases heq : x.graph.distinctVertices[i.1] = x.graph.distinctVertices[j.1]
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).1 heq)
      · simp only [heq, ↓reduceIte] at hij
        split_ifs at hij
    · intro i j
      have hi : i.1 < x.graph.distinctVertices.length := hsize ▸ i.2
      have hj : j.1 < x.graph.distinctVertices.length := hsize ▸ j.2
      rw [cliqueToLinearMDMS_distNat_main hdeg hi hj,
        cliqueToLinearMDMS_distNat_main hdeg hj hi]
      have hsymm : x.graph.adjBool x.graph.distinctVertices[i.1] x.graph.distinctVertices[j.1] =
          x.graph.adjBool x.graph.distinctVertices[j.1] x.graph.distinctVertices[i.1] := by
        cases h1 : x.graph.adjBool x.graph.distinctVertices[i.1] x.graph.distinctVertices[j.1]
        · symm
          exact (Graph.adjBool_eq_false_iff ..).2 fun hadj ↦
            (Graph.adjBool_eq_false_iff ..).1 h1 hadj.symm
        · symm
          exact (Graph.adjBool_eq_true_iff ..).2 ((Graph.adjBool_eq_true_iff ..).1 h1).symm
      by_cases heq : x.graph.distinctVertices[i.1] = x.graph.distinctVertices[j.1]
      · simp [heq]
      · have heq' : x.graph.distinctVertices[j.1] ≠ x.graph.distinctVertices[i.1] := Ne.symm heq
        simp only [heq, heq', ↓reduceIte]
        rw [hsymm]
    · intro i j l
      have hi : i.1 < x.graph.distinctVertices.length := hsize ▸ i.2
      have hj : j.1 < x.graph.distinctVertices.length := hsize ▸ j.2
      have hl : l.1 < x.graph.distinctVertices.length := hsize ▸ l.2
      rw [cliqueToLinearMDMS_distNat_main hdeg hi hl,
        cliqueToLinearMDMS_distNat_main hdeg hi hj,
        cliqueToLinearMDMS_distNat_main hdeg hj hl]
      by_cases hil : x.graph.distinctVertices[i.1] = x.graph.distinctVertices[l.1]
      · simp [hil]
      · by_cases hij : x.graph.distinctVertices[i.1] = x.graph.distinctVertices[j.1]
        · simp only [hij, ↓reduceIte, zero_add, le_refl]
        · by_cases hjl : x.graph.distinctVertices[j.1] = x.graph.distinctVertices[l.1]
          · simp only [hjl, ↓reduceIte, add_zero, le_refl]
          · simp only [hil, hij, hjl, ↓reduceIte]
            split_ifs <;> omega

private theorem cliqueToLinearMDMS_mapsTo_yes {q : ℕ} (hq : 2 ≤ q) :
    Set.MapsTo (cliqueToLinearMDMS q) (GapClique (1 / (q : ℝ))).yes
      (GapLinearMDMS ((2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 2))).yes := by
  intro x hx
  rw [mem_yes_GapLinearMDMS]
  refine ⟨cliqueToLinearMDMS_isValid q x, ?_⟩
  rw [yes_GapClique, mem_Clique_iff] at hx
  obtain ⟨S, hSV, hclique, hcard⟩ := hx
  by_cases hdeg : x.graph.distinctVertices.length = 0 ∨ x.m < 2
  · have hcond : (decide (x.graph.distinctVertices.length = 0) || decide (x.m < 2)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact hdeg
    have hsub : (decide (x.m = 0) ||
        (decide (x.m = 1) && decide (0 < x.graph.distinctVertices.length))) = true := by
      rcases hdeg with hlen | hm
      · have hne : S = ∅ := by
          by_contra hne
          obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hne
          have hvmem : v ∈ x.graph.distinctVertices :=
            Graph.mem_distinctVertices.2 (hSV v hv)
          have hpos : 0 < x.graph.distinctVertices.length :=
            List.length_pos_of_mem hvmem
          omega
        subst hne
        simp [← hcard]
      · interval_cases hm' : x.m
        · simp
        · have hne : S.Nonempty := Finset.card_pos.1 (by omega)
          obtain ⟨v, hv⟩ := hne
          have hpos : 0 < x.graph.distinctVertices.length :=
            List.length_pos_of_mem (Graph.mem_distinctVertices.2 (hSV v hv))
          simp [hpos]
    simp only [cliqueToLinearMDMS, hcond, ↓reduceIte, hsub]
    exact yesGadget_opt_ge hq
  · have hcond : (decide (x.graph.distinctVertices.length = 0) || decide (x.m < 2)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact not_or.1 hdeg
    have hm2 : 2 ≤ x.m := Nat.le_of_not_lt fun h ↦ hdeg (Or.inr h)
    set inst := cliqueToLinearMDMS q x
    have hv := cliqueToLinearMDMS_isValid q x
    have hsize : inst.size = x.graph.distinctVertices.length := by
      simp only [inst, cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte,
        LinearMDMSInstance.size, List.length_replicate]
    let e : Fin inst.size ≃ {v // v ∈ x.graph.vertices} :=
      (finCongr hsize).trans x.graph.vertexEquiv
    let S' : Finset (Fin inst.size) :=
      Finset.univ.filter fun i ↦ (e i : ℕ) ∈ S
    have hS'_card : S'.card = x.m := by
      rw [← hcard]
      refine Finset.card_bij (fun i _ ↦ (e i : ℕ)) ?_ ?_ ?_
      · intro i hi; exact (Finset.mem_filter.1 hi).2
      · intro i₁ _ i₂ _ heq
        exact e.injective (Subtype.ext heq)
      · intro v hvS
        refine ⟨e.symm ⟨v, hSV v hvS⟩, ?_, by simp⟩
        simp [S', hvS]
    have hobj_le := LinearMDMSInstance.obj_le_opt hv (S := S') (by
      have hk : inst.k = x.m := by
        simp only [inst, cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte]
      rw [hk, hS'_card])
    refine le_trans ?_ hobj_le
    let _ := inst.toMetricSpace hv
    unfold LinearMDMSInstance.obj
    rw [mdmsObj_eq_add]
    have hu : inst.utility S' = (q : ℝ) * (x.m : ℝ) := by
      unfold LinearMDMSInstance.utility LinearMDMSInstance.weightReal
      have hconst : ∀ i ∈ S', (inst.weights.getD i.1 0 : ℝ) = (q : ℝ) := by
        intro i _
        have hi : i.1 < x.graph.distinctVertices.length := hsize ▸ i.2
        simp only [inst, cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
          List.getElem_replicate]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hS'_card, mul_comm]
    have hdiv : (2 : ℝ) ≤ diversity (Finset.univ : Finset (Fin inst.size)) S' := by
      refine le_diversity_of_card_ge_two (by omega) fun i hi j hj hne ↦ ?_
      have hi' : i.1 < x.graph.distinctVertices.length := hsize ▸ i.2
      have hj' : j.1 < x.graph.distinctVertices.length := hsize ▸ j.2
      change (2 : ℝ) ≤ (inst.distNat i.1 j.1 : ℝ)
      rw [cliqueToLinearMDMS_distNat_main hdeg hi' hj']
      have he_val : ∀ k : Fin inst.size, (e k : ℕ) = x.graph.distinctVertices[k.1]'(hsize ▸ k.2) :=
        fun k ↦ by
          simp only [e, Equiv.trans_apply, finCongr_apply, Graph.vertexEquiv_apply, Fin.val_cast]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hsize ▸ k.2), Option.getD_some]
      have hvi : x.graph.distinctVertices[i.1]'hi' ∈ S := by
        simpa [S', he_val i] using hi
      have hvj : x.graph.distinctVertices[j.1]'hj' ∈ S := by
        simpa [S', he_val j] using hj
      have hne_v : x.graph.distinctVertices[i.1]'hi' ≠ x.graph.distinctVertices[j.1]'hj' := by
        intro heq
        exact hne (Fin.ext ((List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices _)).1 heq))
      have hadj : x.graph.adjBool (x.graph.distinctVertices[i.1]'hi')
          (x.graph.distinctVertices[j.1]'hj') = true :=
        (Graph.adjBool_eq_true_iff ..).2 (hclique hvi hvj hne_v)
      simp [hne_v, hadj]
    have hlam : (inst.lam : ℝ) = ((q : ℝ) - 1) * (x.m : ℝ) := by
      simp only [inst, cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have htarget : (inst.target : ℝ) = (3 * (q : ℝ) - 2) * (x.m : ℝ) := by
      simp only [inst, cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
      norm_num
    rw [hu, hlam, htarget]
    have hlam_nonneg : 0 ≤ ((q : ℝ) - 1) * (x.m : ℝ) := by
      have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      positivity
    nlinarith

private theorem cliqueToLinearMDMS_mapsTo_no {q : ℕ} (hq : 2 ≤ q) :
    Set.MapsTo (cliqueToLinearMDMS q) (GapClique (1 / (q : ℝ))).no
      (GapLinearMDMS ((2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 2))).no := by
  intro x hx
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hden_pos : (0 : ℝ) < 3 * (q : ℝ) - 2 := by linarith
  have hr_lt_one : (2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 2) < 1 := by
    rw [div_lt_one hden_pos]; linarith
  have hno_bound : (x.graph.cliqueNum : ℝ) ≤ (1 / (q : ℝ)) * (x.m : ℝ) := hx.1
  have hno_lt : (1 / (q : ℝ)) * (x.m : ℝ) < (x.m : ℝ) := hx.2
  have hm_pos : 0 < x.m := by
    by_contra h0
    have hm0 : x.m = 0 := by omega
    simp [hm0] at hno_lt
  rw [mem_no_GapLinearMDMS]
  refine ⟨cliqueToLinearMDMS_isValid q x, ?_, ?_⟩
  · by_cases hdeg : x.graph.distinctVertices.length = 0 ∨ x.m < 2
    · have hcond : (decide (x.graph.distinctVertices.length = 0) || decide (x.m < 2)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact hdeg
      have hsub : (decide (x.m = 0) ||
          (decide (x.m = 1) && decide (0 < x.graph.distinctVertices.length))) = false := by
        have hm0 : x.m ≠ 0 := by omega
        by_cases hm1 : x.m = 1
        · have hlen0 : x.graph.distinctVertices.length = 0 := by
            by_contra hne
            have hpos : 0 < x.graph.distinctVertices.length := Nat.pos_of_ne_zero hne
            have hmem := List.getElem_mem (l := x.graph.distinctVertices) hpos
            have hv : x.graph.distinctVertices[0] ∈ x.graph.vertices :=
              Graph.mem_distinctVertices.1 hmem
            have hcl1 : 1 ≤ x.graph.cliqueNum := by
              rw [Graph.le_cliqueNum_iff, mem_Clique_iff]
              exact ⟨{x.graph.distinctVertices[0]}, by simp [hv],
                by simp [SimpleGraph.isNClique_iff]⟩
            have hcl1R : (1 : ℝ) ≤ (x.graph.cliqueNum : ℝ) := by exact_mod_cast hcl1
            have : (1 : ℝ) ≤ 1 / (q : ℝ) := by simpa [hm1] using hcl1R.trans hno_bound
            have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
            rw [le_div_iff₀ hqpos] at this
            linarith
          simp [hm1, hlen0]
        · simp [hm0, hm1]
      simp only [cliqueToLinearMDMS, hcond, ↓reduceIte, hsub, Bool.false_eq_true]
      refine noGadget_opt_le.trans ?_
      have htarget : (noGadget.target : ℝ) = 5 := by simp [noGadget]
      rw [htarget]
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      linarith
    · have hcond : (decide (x.graph.distinctVertices.length = 0) || decide (x.m < 2)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
        exact not_or.1 hdeg
      have hlen_pos : 0 < x.graph.distinctVertices.length :=
        Nat.pos_of_ne_zero fun h ↦ hdeg (Or.inl h)
      have hm2 : 2 ≤ x.m := Nat.le_of_not_lt fun h ↦ hdeg (Or.inr h)
      set inst := cliqueToLinearMDMS q x
      have hv := cliqueToLinearMDMS_isValid q x
      have hsize : inst.size = x.graph.distinctVertices.length := by
        simp only [inst, cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte,
          LinearMDMSInstance.size, List.length_replicate]
      have htarget : (inst.target : ℝ) = (3 * (q : ℝ) - 2) * (x.m : ℝ) := by
        simp only [inst, cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
        rw [Nat.cast_sub (by omega), Nat.cast_mul]
        norm_num
      have hlam : (inst.lam : ℝ) = ((q : ℝ) - 1) * (x.m : ℝ) := by
        simp only [inst, cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hrhs : (2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 2) * (inst.target : ℝ) =
          (2 * (q : ℝ) - 1) * (x.m : ℝ) := by
        rw [htarget, ← mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
      rw [hrhs, LinearMDMSInstance.opt_eq_of_isValid hv]
      let _ := inst.toMetricSpace hv
      obtain ⟨S, -, hScard, hopt⟩ := exists_mdmsOpt_eq (Finset.univ : Finset (Fin inst.size))
        inst.utility (inst.lam : ℝ) inst.k
      rw [← hopt, mdmsObj_eq_add]
      have hk : inst.k = x.m := by
        simp only [inst, cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte]
      rw [hk] at hScard
      have hu : inst.utility S = (q : ℝ) * (S.card : ℝ) := by
        unfold LinearMDMSInstance.utility LinearMDMSInstance.weightReal
        have hconst : ∀ i ∈ S, (inst.weights.getD i.1 0 : ℝ) = (q : ℝ) := by
          intro i _
          have hi : i.1 < x.graph.distinctVertices.length := hsize ▸ i.2
          simp only [inst, cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
            List.getElem_replicate]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hdiam_le2 : diameter (Finset.univ : Finset (Fin inst.size)) ≤ 2 := by
        have hne_u : (Finset.univ : Finset (Fin inst.size)).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        refine (diameter_le_iff hne_u).2 fun i _ j _ ↦ ?_
        have hi : i.1 < x.graph.distinctVertices.length := hsize ▸ i.2
        have hj : j.1 < x.graph.distinctVertices.length := hsize ▸ j.2
        change (inst.distNat i.1 j.1 : ℝ) ≤ 2
        rw [cliqueToLinearMDMS_distNat_main hdeg hi hj]
        split_ifs <;> norm_num
      have hdiv_le2 : diversity (Finset.univ : Finset (Fin inst.size)) S ≤ 2 :=
        (diversity_le_diameter (Finset.subset_univ S)).trans hdiam_le2
      have hlam_nonneg : 0 ≤ ((q : ℝ) - 1) * (x.m : ℝ) := by
        have : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
        positivity
      rw [hu, hlam]
      -- Case split on whether S is a clique of size ≥ 2, non-clique of size ≥ 2, or |S| ≤ 1.
      by_cases hnoncl : ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧
          ¬ x.graph.toSimpleGraph.Adj
            (x.graph.distinctVertices[i.1]'(hsize ▸ i.2))
            (x.graph.distinctVertices[j.1]'(hsize ▸ j.2))
      · obtain ⟨i, hi, j, hj, hne, hnadj⟩ := hnoncl
        have hi' : i.1 < x.graph.distinctVertices.length := hsize ▸ i.2
        have hj' : j.1 < x.graph.distinctVertices.length := hsize ▸ j.2
        have hne_v : x.graph.distinctVertices[i.1]'hi' ≠ x.graph.distinctVertices[j.1]'hj' := by
          intro heq
          exact hne (Fin.ext ((List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices _)).1 heq))
        have hfalse : x.graph.adjBool (x.graph.distinctVertices[i.1]'hi')
            (x.graph.distinctVertices[j.1]'hj') = false :=
          (Graph.adjBool_eq_false_iff ..).2 hnadj
        have hdiv_le1 : diversity (Finset.univ : Finset (Fin inst.size)) S ≤ 1 := by
          have h1 := diversity_le_dist (V := Finset.univ) hi hj hne
          refine h1.trans ?_
          change (inst.distNat i.1 j.1 : ℝ) ≤ 1
          rw [cliqueToLinearMDMS_distNat_main hdeg hi' hj']
          simp [hne_v, hfalse]
        have hScardR : (S.card : ℝ) ≤ (x.m : ℝ) := by exact_mod_cast hScard
        nlinarith
      · push Not at hnoncl
        -- Every distinct pair in S is adjacent in x.graph, so S maps to a clique in x.graph.
        let T : Finset ℕ := S.image fun i ↦ x.graph.distinctVertices[i.1]'(hsize ▸ i.2)
        have hTcard : T.card = S.card := by
          rw [Finset.card_image_of_injective]
          intro i j heq
          exact Fin.ext ((List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices _)).1 heq)
        have hTV : ∀ v ∈ T, v ∈ x.graph.vertices := by
          intro v hv
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
          exact Graph.mem_distinctVertices.1 (List.getElem_mem _)
        have hTcl : x.graph.toSimpleGraph.IsNClique S.card T := by
          refine ⟨?_, hTcard⟩
          intro u hu v hv huv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
          have hij : i ≠ j := fun heq ↦ huv (by subst heq; rfl)
          exact hnoncl i hi j hj hij
        have hS_le_cl : S.card ≤ x.graph.cliqueNum := by
          rw [Graph.le_cliqueNum_iff, mem_Clique_iff]
          exact ⟨T, hTV, hTcl⟩
        have hS_le_clR : (S.card : ℝ) ≤ (1 / (q : ℝ)) * (x.m : ℝ) :=
          (Nat.cast_le.2 hS_le_cl).trans hno_bound
        have hqS : (q : ℝ) * (S.card : ℝ) ≤ (x.m : ℝ) := by
          have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
          calc (q : ℝ) * (S.card : ℝ)
              ≤ (q : ℝ) * ((1 / (q : ℝ)) * (x.m : ℝ)) :=
                mul_le_mul_of_nonneg_left hS_le_clR hqpos.le
            _ = (x.m : ℝ) := by field_simp [hqpos.ne']
        nlinarith
  · -- Strict separation `r * target < target`, since `r < 1` and `target > 0`.
    have htarget_pos : (0 : ℝ) < ((cliqueToLinearMDMS q x).target : ℝ) := by
      by_cases hdeg : x.graph.distinctVertices.length = 0 ∨ x.m < 2
      · have hcond : (decide (x.graph.distinctVertices.length = 0) || decide (x.m < 2)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact hdeg
        simp only [cliqueToLinearMDMS, hcond, ↓reduceIte]
        split_ifs
        · simp only [yesGadget]; exact_mod_cast (by omega : 0 < 4 * q - 2)
        · simp only [noGadget]; norm_num
      · have hcond :
            (decide (x.graph.distinctVertices.length = 0) || decide (x.m < 2)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact not_or.1 hdeg
        simp only [cliqueToLinearMDMS, hcond, Bool.false_eq_true, ↓reduceIte]
        exact_mod_cast Nat.mul_pos (by omega : 0 < 3 * q - 2) hm_pos
    nlinarith

/-- The reduction `cliqueToLinearMDMS q` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueToLinearMDMS (q : ℕ) :
    ComputableInPolyTime (cliqueToLinearMDMS q) encCliqueInstance encLinearMDMSInstance := by
  unfold cliqueToLinearMDMS
  have hvs : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices)
      encCliqueInstance (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (by fun_prop)
  have hvslen : ComputableInPolyTime (fun x : CliqueInstance ↦ x.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvs
  have hm : ComputableInPolyTime (fun x : CliqueInstance ↦ x.m) encCliqueInstance encNat := by
    fun_prop
  have hcond1 : ComputableInPolyTime
      (fun x : CliqueInstance ↦ decide (x.graph.distinctVertices.length = 0) || decide (x.m < 2))
      encCliqueInstance encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.decide_eq' hvslen (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.binary_lt' hm (ComputableInPolyTime.const 2))
  have hcond2 : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        decide (x.m = 0) || (decide (x.m = 1) && decide (0 < x.graph.distinctVertices.length)))
      encCliqueInstance encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 1)).prod
          (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hvslen)))
  have hbranch1 : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        if decide (x.m = 0) || (decide (x.m = 1) && decide (0 < x.graph.distinctVertices.length))
        then yesGadget q else noGadget)
      encCliqueInstance encLinearMDMSInstance :=
    hcond2.ite' (ComputableInPolyTime.const (yesGadget q))
      (ComputableInPolyTime.const noGadget)
  have hdist : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        x.graph.distinctVertices.map fun u ↦ x.graph.distinctVertices.map fun v ↦
          if decide (u = v) then 0 else if x.graph.adjBool u v then 2 else 1)
      encCliqueInstance (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput hvs ?_
    refine ComputableInPolyTime.mapWithInput (hvs.comp (ComputableInPolyTime.fst _ _)) ?_
    have hu : ComputableInPolyTime (fun r : (CliqueInstance × ℕ) × ℕ ↦ r.1.2)
        (encPair (encPair encCliqueInstance encNat) encNat) encNat := by fun_prop
    have hv : ComputableInPolyTime (fun r : (CliqueInstance × ℕ) × ℕ ↦ r.2)
        (encPair (encPair encCliqueInstance encNat) encNat) encNat := by fun_prop
    have hadj : ComputableInPolyTime
        (fun r : (CliqueInstance × ℕ) × ℕ ↦ r.1.1.graph.adjBool r.1.2 r.2)
        (encPair (encPair encCliqueInstance encNat) encNat) encBool :=
      Graph.computableInPolyTime_adjBool_comp (by fun_prop) hu hv
    exact (ComputableInPolyTime.decide_eq' hu hv).ite'
      (ComputableInPolyTime.const 0)
      (hadj.ite' (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1))
  have hweights : ComputableInPolyTime
      (fun x : CliqueInstance ↦ List.replicate x.graph.distinctVertices.length q)
      encCliqueInstance (encList encNat) :=
    ComputableInPolyTime.replicate hvslen (ComputableInPolyTime.const q)
  have hlam : ComputableInPolyTime
      (fun x : CliqueInstance ↦ (q - 1) * x.m) encCliqueInstance encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (q - 1)) hm
  have htarget : ComputableInPolyTime
      (fun x : CliqueInstance ↦ (3 * q - 2) * x.m) encCliqueInstance encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (3 * q - 2)) hm
  have hbranch2 : ComputableInPolyTime
      (fun x : CliqueInstance ↦
        ({ distTable := x.graph.distinctVertices.map fun u ↦ x.graph.distinctVertices.map fun v ↦
              if decide (u = v) then 0 else if x.graph.adjBool u v then 2 else 1
           weights := List.replicate x.graph.distinctVertices.length q
           lam := (q - 1) * x.m
           k := x.m
           target := (3 * q - 2) * x.m } : LinearMDMSInstance))
      encCliqueInstance encLinearMDMSInstance :=
    encLinearMDMSInstance_mk_polyTime hdist hweights hlam hm htarget
  exact hcond1.ite' hbranch1 hbranch2

/-- Gap-preserving polynomial-time reduction from `GapClique (1 / q)` to
`GapLinearMDMS ((2q - 1) / (3q - 2))` for every integer `q ≥ 2`. -/
theorem polyTimeReducible_GapClique_GapLinearMDMS {q : ℕ} (hq : 2 ≤ q) :
    PromiseProblem.PolyTimeReducible encCliqueInstance encLinearMDMSInstance
      (GapClique (1 / (q : ℝ)))
      (GapLinearMDMS ((2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 2))) :=
  ⟨cliqueToLinearMDMS q, computableInPolyTime_cliqueToLinearMDMS q,
    cliqueToLinearMDMS_mapsTo_yes hq, cliqueToLinearMDMS_mapsTo_no hq⟩

/-- For every integer `q ≥ 2`, `GapLinearMDMS ((2q - 1) / (3q - 2))` is NP-hard. -/
theorem GapLinearMDMS_rational_npHard {q : ℕ} (hq : 2 ≤ q) :
    PromiseProblem.NPHard encLinearMDMSInstance
      (GapLinearMDMS ((2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 2))) := by
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hpos : (0 : ℝ) < 1 / (q : ℝ) := by positivity
  have hlt1 : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact (GapClique_npHard hpos hlt1).trans (polyTimeReducible_GapClique_GapLinearMDMS hq)

private theorem exists_nat_ratio_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℕ, 2 ≤ q ∧ (2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 2) < 2 / 3 + ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  refine ⟨n + 2, by omega, ?_⟩
  have hqR : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
  have hden : (0 : ℝ) < 3 * ((n + 2 : ℕ) : ℝ) - 2 := by linarith
  have hdiff : (2 * ((n + 2 : ℕ) : ℝ) - 1) / (3 * ((n + 2 : ℕ) : ℝ) - 2) =
      2 / 3 + 1 / (9 * ((n + 2 : ℕ) : ℝ) - 6) := by
    have h3 : (3 : ℝ) ≠ 0 := by norm_num
    have h9 : (9 * ((n + 2 : ℕ) : ℝ) - 6) ≠ 0 := by linarith
    rw [eq_comm, div_add_div _ _ h3 h9, div_eq_div_iff (mul_ne_zero h3 h9) hden.ne']
    ring
  rw [hdiff]
  have h1 : 1 / ε < 9 * ((n + 2 : ℕ) : ℝ) - 6 := by
    have hn' : (n : ℝ) + 2 = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    linarith
  have h2 : 1 / (9 * ((n + 2 : ℕ) : ℝ) - 6) < ε := by
    rw [div_lt_iff₀ (by linarith)]
    have := (div_lt_iff₀ hε).1 h1
    linarith
  linarith

/-- **Theorem 4.2 (`thm:two_over_three_hardness`, gap form)**: For every `0 < ε < 1/3`, the
`(2/3 + ε)`-gap problem for Max-Min Diversification with Monotone Linear Utility is NP-hard. -/
theorem GapLinearMDMS_npHard {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 3) :
    PromiseProblem.NPHard encLinearMDMSInstance (GapLinearMDMS (2 / 3 + ε)) := by
  obtain ⟨q, hq, hratio⟩ := exists_nat_ratio_lt hε
  refine (GapLinearMDMS_rational_npHard hq).mono (fun _ h ↦ h) ?_
  intro inst hno
  rw [mem_no_GapLinearMDMS] at hno ⊢
  obtain ⟨hv, hopt, hlt⟩ := hno
  have htarget_pos : (0 : ℝ) < (inst.target : ℝ) := by
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hden : (0 : ℝ) < 3 * (q : ℝ) - 2 := by linarith
    have hr1 : (2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 2) < 1 := by
      rw [div_lt_one hden]; linarith
    nlinarith
  refine ⟨hv, hopt.trans (mul_le_mul_of_nonneg_right hratio.le (Nat.cast_nonneg _)), ?_⟩
  nlinarith

/-- **Theorem 4.2 (`thm:two_over_three_hardness`, approximation algorithm form)**: For every
`ε > 0`, if there exists a polynomial-time algorithm that on every valid linear MDMS instance
returns a feasible subset `S` (`|S| ≤ k`) achieving at least `(2/3 + ε) · OPT`, then `P = NP`. -/
theorem P_eq_NP_of_linearMDMS_approx {ε : ℝ} (hε : 0 < ε)
    {alg : LinearMDMSInstance → List ℕ}
    (halg_poly : ComputableInPolyTime alg encLinearMDMSInstance (encList encNat))
    (halg_feas : ∀ inst : LinearMDMSInstance,
      inst.IsValid → (inst.toFinset (alg inst)).card ≤ inst.k)
    (halg_approx : ∀ (inst : LinearMDMSInstance) (h : inst.IsValid),
      (2 / 3 + ε) * inst.opt ≤ inst.obj h (inst.toFinset (alg inst)))
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  obtain ⟨q, hq, hratio⟩ := exists_nat_ratio_lt hε
  have hhard := GapLinearMDMS_rational_npHard hq
  refine hhard.P_eq_NP_of_mem_PromiseP ?_ enc
  -- Decide `GapLinearMDMS ((2q - 1)/(3q - 2))` in polynomial time using exact integer comparison:
  -- `target = 0 ∨ (2q - 1) * target < (3q - 2) * objNat inst (alg inst)`.
  rw [mem_PromiseP_iff]
  refine ⟨fun inst ↦ decide (inst.target = 0) ||
      decide ((2 * q - 1) * inst.target < (3 * q - 2) * inst.objNat (alg inst)),
    ?_, ?_, ?_⟩
  · have hpair := (ComputableInPolyTime.id' (encIn := encLinearMDMSInstance)).prod halg_poly
    have hobj : ComputableInPolyTime (fun inst : LinearMDMSInstance ↦ inst.objNat (alg inst))
        encLinearMDMSInstance encNat :=
      hpair.trans LinearMDMSInstance.computableInPolyTime_objNat
    have htarget : ComputableInPolyTime (fun inst : LinearMDMSInstance ↦ inst.target)
        encLinearMDMSInstance encNat :=
      encLinearMDMSInstance_target_polyTime
        (ComputableInPolyTime.id' (encIn := encLinearMDMSInstance))
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.decide_eq' htarget (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (2 * q - 1)) htarget)
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (3 * q - 2)) hobj))
  · intro inst hyes
    rw [mem_yes_GapLinearMDMS] at hyes
    obtain ⟨hv, hopt⟩ := hyes
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases Nat.eq_zero_or_pos inst.target with h0 | hposN
    · exact Or.inl h0
    · right
      have hpos : (0 : ℝ) < (inst.target : ℝ) := Nat.cast_pos.2 hposN
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hden : (0 : ℝ) < 3 * (q : ℝ) - 2 := by linarith
      have h1 : (2 / 3 + ε) * (inst.target : ℝ) ≤ (inst.objNat (alg inst) : ℝ) := by
        rw [LinearMDMSInstance.cast_objNat_eq_obj inst hv (alg inst)]
        exact (mul_le_mul_of_nonneg_left hopt (by linarith)).trans (halg_approx inst hv)
      have hstrict : ((2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 2)) * (inst.target : ℝ) <
          (inst.objNat (alg inst) : ℝ) :=
        (mul_lt_mul_of_pos_right hratio hpos).trans_le h1
      have hmul : (2 * (q : ℝ) - 1) * (inst.target : ℝ) <
          (3 * (q : ℝ) - 2) * (inst.objNat (alg inst) : ℝ) := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden] at hstrict
        linarith
      have hcast : (((2 * q - 1) * inst.target : ℕ) : ℝ) <
          (((3 * q - 2) * inst.objNat (alg inst) : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        exact hmul
      exact_mod_cast hcast
  · intro inst hno
    rw [mem_no_GapLinearMDMS] at hno
    obtain ⟨hv, hopt, hlt⟩ := hno
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    have htarget_ne : inst.target ≠ 0 := by
      intro h0
      simp [h0] at hlt
    refine ⟨htarget_ne, ?_⟩
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hden : (0 : ℝ) < 3 * (q : ℝ) - 2 := by linarith
    have hle : (inst.objNat (alg inst) : ℝ) ≤
        ((2 * (q : ℝ) - 1) / (3 * (q : ℝ) - 2)) * (inst.target : ℝ) := by
      rw [LinearMDMSInstance.cast_objNat_eq_obj inst hv (alg inst)]
      exact (LinearMDMSInstance.obj_le_opt hv (halg_feas inst hv)).trans hopt
    have hmul : (3 * (q : ℝ) - 2) * (inst.objNat (alg inst) : ℝ) ≤
        (2 * (q : ℝ) - 1) * (inst.target : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden] at hle
      linarith
    have hcast : (((3 * q - 2) * inst.objNat (alg inst) : ℕ) : ℝ) ≤
        (((2 * q - 1) * inst.target : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      exact hmul
    exact_mod_cast hcast

/-- Joint non-vacuity witness for linear MDMS hardness: there exist genuine 3-point valid
instances witnessing both YES (`OPT ≥ target`) and NO (`OPT ≤ (2/3) · target < target`) cases. -/
theorem linearMDMS_hardness_nonvacuous :
    ∃ instYes instNo : LinearMDMSInstance,
      instYes.IsValid ∧ instYes.size = 3 ∧ instYes ∈ (GapLinearMDMS (2 / 3 + 1 / 6)).yes ∧
      instNo.IsValid ∧ instNo.size = 3 ∧ instNo ∈ (GapLinearMDMS (2 / 3 + 1 / 6)).no := by
  let instYes : LinearMDMSInstance :=
    { distTable := [[0, 2, 2], [2, 0, 2], [2, 2, 0]]
      weights := [2, 2, 2]
      lam := 2
      k := 2
      target := 8 }
  let instNo : LinearMDMSInstance :=
    { distTable := [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
      weights := [1, 1, 1]
      lam := 1
      k := 2
      target := 6 }
  have hvY : instYes.IsValid := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr; simp only [instYes, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    · intro i; fin_cases i <;> rfl
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [instYes, LinearMDMSInstance.distNat]
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [instYes, LinearMDMSInstance.distNat]
  have hvN : instNo.IsValid := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr; simp only [instNo, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> rfl
    · intro i; fin_cases i <;> rfl
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [instNo, LinearMDMSInstance.distNat]
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j l; fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp [instNo, LinearMDMSInstance.distNat]
  refine ⟨instYes, instNo, hvY, rfl, mem_yes_GapLinearMDMS.2 ⟨hvY, ?_⟩,
    hvN, rfl, mem_no_GapLinearMDMS.2 ⟨hvN, ?_, ?_⟩⟩
  · let S01 : Finset (Fin instYes.size) := {⟨0, by decide⟩, ⟨1, by decide⟩}
    have hcard01 : S01.card = 2 := by decide
    have hobj := LinearMDMSInstance.obj_le_opt hvY (S := S01) (by
      have hk : instYes.k = 2 := rfl; omega)
    refine le_trans ?_ hobj
    let _ := instYes.toMetricSpace hvY
    unfold LinearMDMSInstance.obj
    rw [mdmsObj_eq_add]
    have hu : instYes.utility S01 = 4 := by
      have h1 : ∀ i ∈ S01, instYes.weightReal i = 2 := by
        intro i _; fin_cases i <;> norm_num [LinearMDMSInstance.weightReal, instYes]
      rw [LinearMDMSInstance.utility, Finset.sum_congr rfl h1, Finset.sum_const, hcard01]
      norm_num
    have hdiv : (2 : ℝ) ≤ diversity (Finset.univ : Finset (Fin instYes.size)) S01 := by
      refine le_diversity_of_card_ge_two (by omega) fun i hi j hj hne ↦ ?_
      change (2 : ℝ) ≤ (instYes.distNat i.1 j.1 : ℝ)
      fin_cases i <;> fin_cases j <;> simp_all [instYes, LinearMDMSInstance.distNat]
    have hlam : (instYes.lam : ℝ) = 2 := by simp [instYes]
    have htar : (instYes.target : ℝ) = 8 := by simp [instYes]
    rw [hu, hlam, htar]
    linarith
  · rw [LinearMDMSInstance.opt_eq_of_isValid hvN]
    let _ := instNo.toMetricSpace hvN
    obtain ⟨S, -, hScard, hopt⟩ := exists_mdmsOpt_eq (Finset.univ : Finset (Fin instNo.size))
      instNo.utility (instNo.lam : ℝ) instNo.k
    rw [← hopt, mdmsObj_eq_add]
    have hdiam : diameter (Finset.univ : Finset (Fin instNo.size)) ≤ 1 := by
      refine (diameter_le_iff ⟨⟨0, by decide⟩, Finset.mem_univ _⟩).2 fun i _ j _ ↦ ?_
      change (instNo.distNat i.1 j.1 : ℝ) ≤ 1
      fin_cases i <;> fin_cases j <;> norm_num [instNo, LinearMDMSInstance.distNat]
    have hdiv : diversity (Finset.univ : Finset (Fin instNo.size)) S ≤ 1 :=
      (diversity_le_diameter (Finset.subset_univ S)).trans hdiam
    have hu : instNo.utility S ≤ 2 := by
      have hconst : ∀ i ∈ S, instNo.weightReal i = 1 := by
        intro i _; fin_cases i <;> norm_num [LinearMDMSInstance.weightReal, instNo]
      rw [LinearMDMSInstance.utility, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        mul_one]
      exact_mod_cast hScard
    have hlam : (instNo.lam : ℝ) = 1 := by simp [instNo]
    have htar : (instNo.target : ℝ) = 6 := by simp [instNo]
    rw [hlam, htar]
    linarith
  · simp [instNo]; norm_num

end Papers.arxiv_2405_18754
