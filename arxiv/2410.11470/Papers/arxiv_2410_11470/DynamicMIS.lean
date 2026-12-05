module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Martín Costa, Ermiya
   Farokhnejad, Silvio Lattanzi, Nikos Parotsidis, "Almost Optimal Fully Dynamic $k$-Center
   Clustering with Recourse", arXiv:2410.11470, https://arxiv.org/abs/2410.11470. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.SymmDiff
public import Papers.arxiv_2410_11470.Defs
import CslibFrontier.Foundations.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lexicographically-First MIS and Expected Recourse Bound (`lem:soheil`, Part 1)

This module defines the greedy lexicographically-first maximal independent set (`lexMIS`) along
a vertex priority list, uniform random permutations (`permsFinset`, `uniformPerm`, `avgPerm`),
and proves Theorem 1 of Censor-Hillel, Haramaty, and Karnin [PODC'16] (used in Lemma 2.1,
`lem:soheil`, of `arXiv:2410.11470`): deleting or inserting any fixed vertex under a uniform
random priority permutation incurs expected MIS recourse at most `1`.

## Main definitions

* `Papers.arxiv_2410_11470.lexMIS`: greedy lexicographically-first MIS along a priority list.
* `Papers.arxiv_2410_11470.permsFinset`, `uniformPerm`, `avgPerm`: uniform random permutations
  of a finite vertex set and expectations over them.

## Main results

* `lexMIS_isIndepSet`, `lexMIS_maximal`, `lexMIS_isMaximal_induce`: `lexMIS G π` is an MIS of `G`
  induced on `π`.
* `lexMIS_cons`: head-peeling identity for `lexMIS`.
* `avgPerm_filter_subset`: restricting a uniform random permutation of `S` to `T ⊆ S` yields a
  uniform random permutation of `T`.
* `avgPerm_lexMIS_delete_recourse_le_one`: expected recourse of deleting one fixed vertex is `≤ 1`.
* `avgPerm_lexMIS_batch_recourse_le`: expected recourse between any two subsets `A, B ⊆ U` is
  at most `|A ∆ B|`.
-/

public section

namespace Papers.arxiv_2410_11470

open scoped BigOperators ENNReal symmDiff

section LexMIS

variable {V : Type*} [DecidableEq V]

/-- Single greedy step of lexicographically-first MIS: insert `v` iff no vertex already in `I` is
adjacent to `v`. -/
@[expose] def lexMISStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (I : Finset V) (v : V) : Finset V :=
  if ∀ u ∈ I, ¬ G.Adj u v then insert v I else I

/-- Greedy lexicographically-first maximal independent set of `G` along vertex priority list `π`. -/
@[expose] def lexMIS (G : SimpleGraph V) [DecidableRel G.Adj] (π : List V) : Finset V :=
  π.foldl (lexMISStep G) ∅

theorem lexMISStep_eq (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (v : V) :
    lexMISStep G I v = if ∀ u ∈ I, ¬ G.Adj u v then insert v I else I :=
  rfl

theorem lexMIS_eq_foldl (G : SimpleGraph V) [DecidableRel G.Adj] (π : List V) :
    lexMIS G π = π.foldl (lexMISStep G) ∅ :=
  rfl

@[simp]
theorem lexMIS_nil (G : SimpleGraph V) [DecidableRel G.Adj] : lexMIS G [] = ∅ := by
  simp [lexMIS]

theorem foldl_lexMISStep_subset_union (G : SimpleGraph V) [DecidableRel G.Adj]
    (I₀ : Finset V) (π : List V) :
    π.foldl (lexMISStep G) I₀ ⊆ I₀ ∪ π.toFinset := by
  induction π generalizing I₀ with
  | nil => simp
  | cons v rest ih =>
    simp only [List.foldl_cons]
    refine (ih (lexMISStep G I₀ v)).trans ?_
    intro x hx
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hx ⊢
    rcases hx with hx | hx
    · unfold lexMISStep at hx
      split_ifs at hx
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hx
      · exact Or.inl hx
    · exact Or.inr (Or.inr hx)

theorem subset_foldl_lexMISStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (I₀ : Finset V) (π : List V) :
    I₀ ⊆ π.foldl (lexMISStep G) I₀ := by
  induction π generalizing I₀ with
  | nil => exact Finset.Subset.refl I₀
  | cons v rest ih =>
    simp only [List.foldl_cons]
    have hstep : I₀ ⊆ lexMISStep G I₀ v := by
      unfold lexMISStep
      split_ifs
      · exact Finset.subset_insert v I₀
      · exact Finset.Subset.refl I₀
    exact hstep.trans (ih _)

theorem lexMIS_subset (G : SimpleGraph V) [DecidableRel G.Adj] (π : List V) :
    lexMIS G π ⊆ π.toFinset := by
  simpa [lexMIS] using foldl_lexMISStep_subset_union G ∅ π

private theorem foldl_lexMISStep_isIndepSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (I₀ : Finset V) (hI₀ : G.IsIndepSet (I₀ : Set V)) (π : List V) :
    G.IsIndepSet ((π.foldl (lexMISStep G) I₀ : Finset V) : Set V) := by
  induction π generalizing I₀ with
  | nil => exact hI₀
  | cons v rest ih =>
    simp only [List.foldl_cons]
    apply ih
    unfold lexMISStep
    split_ifs with h
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact fun hadj => h y hy (G.adj_symm hadj)
      · exact h x hx
      · exact hI₀ hx hy hxy
    · exact hI₀

/-- `lexMIS G π` is an independent set of `G`. -/
theorem lexMIS_isIndepSet (G : SimpleGraph V) [DecidableRel G.Adj] (π : List V) :
    G.IsIndepSet ((lexMIS G π : Finset V) : Set V) := by
  refine foldl_lexMISStep_isIndepSet G ∅ ?_ π
  intro x hx
  simp at hx

private theorem foldl_lexMISStep_maximal (G : SimpleGraph V) [DecidableRel G.Adj]
    (I₀ : Finset V) (π : List V) :
    ∀ v ∈ π, v ∉ π.foldl (lexMISStep G) I₀ →
      ∃ u ∈ π.foldl (lexMISStep G) I₀, G.Adj u v := by
  induction π generalizing I₀ with
  | nil => intro _ hv; simp at hv
  | cons a rest ih =>
    intro v hv hvnot
    simp only [List.foldl_cons] at hvnot ⊢
    rcases List.mem_cons.1 hv with rfl | hrest
    · have hv_step : v ∉ lexMISStep G I₀ v := fun hmem =>
        hvnot (subset_foldl_lexMISStep G (lexMISStep G I₀ v) rest hmem)
      unfold lexMISStep at hv_step
      split_ifs at hv_step with h
      · exact absurd (Finset.mem_insert_self v I₀) hv_step
      · push Not at h
        obtain ⟨u, hu, hadj⟩ := h
        exact ⟨u, subset_foldl_lexMISStep G _ rest (by
          unfold lexMISStep
          split_ifs
          · exact Finset.mem_insert_of_mem hu
          · exact hu), hadj⟩
    · exact ih (lexMISStep G I₀ a) v hrest hvnot

/-- Every vertex in `π` outside `lexMIS G π` has an adjacent vertex in `lexMIS G π`. -/
theorem lexMIS_maximal (G : SimpleGraph V) [DecidableRel G.Adj] (π : List V) :
    ∀ v ∈ π, v ∉ lexMIS G π → ∃ u ∈ lexMIS G π, G.Adj u v :=
  foldl_lexMISStep_maximal G ∅ π

/-- `lexMIS G π` is a maximal independent set of `G` restricted to `π.toFinset`. -/
theorem lexMIS_isMaximal_induce (G : SimpleGraph V) [DecidableRel G.Adj] (π : List V) :
    Maximal (G.induce (π.toFinset : Set V)).IsIndepSet
      {x : (π.toFinset : Set V) | x.1 ∈ lexMIS G π} := by
  rw [SimpleGraph.isMaximalIndepSet_iff]
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy hadj
    exact lexMIS_isIndepSet G π hx hy (fun h => hxy (Subtype.ext h)) hadj
  · intro t ht hsub x hx
    by_contra hxnot
    have hxπ : x.1 ∈ π := List.mem_toFinset.1 x.2
    obtain ⟨u, hu, hadj⟩ := lexMIS_maximal G π x.1 hxπ hxnot
    have huπ : u ∈ (π.toFinset : Set V) := lexMIS_subset G π hu
    have hut : ⟨u, huπ⟩ ∈ t := hsub hu
    have hne : (⟨u, huπ⟩ : (π.toFinset : Set V)) ≠ x := fun h =>
      G.ne_of_adj hadj (congrArg Subtype.val h)
    exact ht hut hx hne hadj

private theorem foldl_lexMISStep_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (I₀ : Finset V) (π : List V) :
    π.foldl (lexMISStep G) I₀ =
      (π.filter fun w => decide (∀ x ∈ I₀, ¬ G.Adj x w)).foldl (lexMISStep G) I₀ := by
  have hgen : ∀ (J : Finset V) (l : List V), I₀ ⊆ J →
      l.foldl (lexMISStep G) J =
        (l.filter fun w => decide (∀ x ∈ I₀, ¬ G.Adj x w)).foldl (lexMISStep G) J := by
    intro J l
    induction l generalizing J with
    | nil => intro _; simp
    | cons w rest ih =>
      intro hsub
      simp only [List.foldl_cons, List.filter_cons]
      by_cases hblock : ∀ x ∈ I₀, ¬ G.Adj x w
      · simp only [decide_eq_true hblock]
        have hsub' : I₀ ⊆ lexMISStep G J w := hsub.trans (by
          unfold lexMISStep; split_ifs
          · exact Finset.subset_insert w J
          · exact Finset.Subset.refl J)
        exact ih (lexMISStep G J w) hsub'
      · simp only [decide_eq_false hblock, Bool.false_eq_true, ↓reduceIte]
        have hnotJ : ¬ ∀ x ∈ J, ¬ G.Adj x w := fun hJ => hblock fun x hx => hJ x (hsub hx)
        have hstep : lexMISStep G J w = J := by simp [lexMISStep, hnotJ]
        rw [hstep]
        exact ih J hsub
  exact hgen I₀ π (Finset.Subset.refl I₀)

private theorem foldl_lexMISStep_union (G : SimpleGraph V) [DecidableRel G.Adj]
    (I₀ J : Finset V) (π : List V) (hno : ∀ x ∈ I₀, ∀ y ∈ π, ¬ G.Adj x y) :
    π.foldl (lexMISStep G) (I₀ ∪ J) = I₀ ∪ π.foldl (lexMISStep G) J := by
  induction π generalizing J with
  | nil => simp
  | cons w rest ih =>
    simp only [List.foldl_cons]
    have hnow : ∀ x ∈ I₀, ¬ G.Adj x w := fun x hx => hno x hx w List.mem_cons_self
    have hnore : ∀ x ∈ I₀, ∀ y ∈ rest, ¬ G.Adj x y :=
      fun x hx y hy => hno x hx y (List.mem_cons_of_mem w hy)
    have hiff : (∀ u ∈ I₀ ∪ J, ¬ G.Adj u w) ↔ (∀ u ∈ J, ¬ G.Adj u w) := by
      constructor
      · intro h u hu; exact h u (Finset.mem_union_right I₀ hu)
      · intro h u hu
        rcases Finset.mem_union.1 hu with hu | hu
        · exact hnow u hu
        · exact h u hu
    have hstep : lexMISStep G (I₀ ∪ J) w = I₀ ∪ lexMISStep G J w := by
      unfold lexMISStep
      split_ifs with h1 h2 h3
      · ext x; simp
      · exact absurd (hiff.1 h1) h2
      · exact absurd (hiff.2 h3) h1
      · rfl
    rw [hstep]
    exact ih (lexMISStep G J w) hnore

/-- Head-peeling identity for `lexMIS`: placing `v` first inserts `v` and removes all neighbors of
`v` from the remainder of the priority list. -/
theorem lexMIS_cons (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (rest : List V) :
    lexMIS G (v :: rest) = insert v (lexMIS G (rest.filter fun w => decide (¬ G.Adj v w))) := by
  unfold lexMIS
  simp only [List.foldl_cons]
  have hv : lexMISStep G ∅ v = {v} := by simp [lexMISStep]
  rw [hv, foldl_lexMISStep_filter G {v} rest]
  have hfilt : (rest.filter fun w => decide (∀ x ∈ ({v} : Finset V), ¬ G.Adj x w)) =
      (rest.filter fun w => decide (¬ G.Adj v w)) := by
    congr 1; funext w; simp
  rw [hfilt]
  have hno : ∀ x ∈ ({v} : Finset V), ∀ y ∈ rest.filter (fun w => decide (¬ G.Adj v w)),
      ¬ G.Adj x y := by
    intro x hx y hy
    simp only [Finset.mem_singleton] at hx
    subst hx
    simpa using (List.mem_filter.1 hy).2
  have hunion := foldl_lexMISStep_union G {v} ∅ (rest.filter fun w => decide (¬ G.Adj v w)) hno
  simpa using hunion

end LexMIS

section UniformPermutations

variable {V : Type*} [DecidableEq V]

/-- The finite set of all duplicate-free orderings (permutations) of a finite set `S`. -/
def permsFinset (S : Finset V) : Finset (List V) :=
  if S = ∅ then {[]}
  else S.attach.biUnion fun x => (permsFinset (S.erase x.1)).image (x.1 :: ·)
termination_by S.card
decreasing_by
  exact Finset.card_erase_lt_of_mem x.2

@[simp]
theorem permsFinset_empty : permsFinset (∅ : Finset V) = {[]} := by
  rw [permsFinset]
  simp

theorem permsFinset_of_nonempty {S : Finset V} (hS : S.Nonempty) :
    permsFinset S = S.biUnion fun x => (permsFinset (S.erase x)).image (x :: ·) := by
  have hne : S ≠ ∅ := Finset.nonempty_iff_ne_empty.1 hS
  rw [permsFinset]
  simp only [hne, ↓reduceIte]
  ext l
  simp

theorem mem_permsFinset_iff (S : Finset V) (l : List V) :
    l ∈ permsFinset S ↔ l.Nodup ∧ l.toFinset = S := by
  induction hn : S.card generalizing S l with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.1 hn
    subst hS
    simp only [permsFinset_empty, Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨_, hEq⟩
      cases l with
      | nil => rfl
      | cons a rest =>
        have : a ∈ (∅ : Finset V) := hEq ▸ List.mem_toFinset.2 List.mem_cons_self
        simp at this
  | succ m ih =>
    have hS : S.Nonempty := Finset.card_pos.1 (by omega)
    rw [permsFinset_of_nonempty hS, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, hx, hl⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hl
      have hcard : (S.erase x).card = m := by rw [Finset.card_erase_of_mem hx, hn]; omega
      obtain ⟨hnodup, hfin⟩ := (ih (S.erase x) l' hcard).1 hl'
      refine ⟨List.nodup_cons.2 ⟨?_, hnodup⟩, ?_⟩
      · intro hmem
        have : x ∈ S.erase x := hfin ▸ List.mem_toFinset.2 hmem
        exact (Finset.mem_erase.1 this).1 rfl
      · rw [List.toFinset_cons, hfin, Finset.insert_erase hx]
    · rintro ⟨hnodup, hfin⟩
      cases l with
      | nil =>
        have : S = ∅ := by simpa using hfin.symm
        exact absurd this (Finset.nonempty_iff_ne_empty.1 hS)
      | cons x rest =>
        have hx : x ∈ S := hfin ▸ List.mem_toFinset.2 List.mem_cons_self
        obtain ⟨hxnot, hnodup'⟩ := List.nodup_cons.1 hnodup
        have hfin' : rest.toFinset = S.erase x := by
          ext y
          simp only [List.mem_toFinset, Finset.mem_erase]
          constructor
          · intro hy
            refine ⟨fun h => hxnot (h ▸ hy), ?_⟩
            exact hfin ▸ List.mem_toFinset.2 (List.mem_cons_of_mem x hy)
          · rintro ⟨hyx, hyS⟩
            have hycons : y ∈ x :: rest := List.mem_toFinset.1 (hfin.symm ▸ hyS)
            rcases List.mem_cons.1 hycons with rfl | hyrest
            · exact absurd rfl hyx
            · exact hyrest
        have hcard : (S.erase x).card = m := by rw [Finset.card_erase_of_mem hx, hn]; omega
        refine ⟨x, hx, Finset.mem_image.2 ⟨rest, ?_, rfl⟩⟩
        exact (ih (S.erase x) rest hcard).2 ⟨hnodup', hfin'⟩

theorem card_permsFinset (S : Finset V) : (permsFinset S).card = S.card.factorial := by
  induction hn : S.card generalizing S with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.1 hn
    subst hS
    simp
  | succ m ih =>
    have hS : S.Nonempty := Finset.card_pos.1 (by omega)
    rw [permsFinset_of_nonempty hS, Finset.card_biUnion]
    · have hterm : ∀ x ∈ S, ((permsFinset (S.erase x)).image (x :: ·)).card = m.factorial := by
        intro x hx
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
        have hcard : (S.erase x).card = m := by rw [Finset.card_erase_of_mem hx, hn]; omega
        exact ih (S.erase x) hcard
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hn, Nat.factorial_succ]
    · intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hlx hly
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hlx
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.1 hly
      exact hxy (List.cons.inj hEq).1.symm

theorem permsFinset_nonempty (S : Finset V) : (permsFinset S).Nonempty := by
  rw [← Finset.card_pos, card_permsFinset]
  exact Nat.factorial_pos _

/-- Uniform random permutation of a finite set `S` as a `PMF (List V)`. -/
noncomputable def uniformPerm (S : Finset V) : PMF (List V) :=
  Cslib.Probability.PMF.uniformOfFinset (permsFinset S) (permsFinset_nonempty S)

/-- Average (expectation) of a real-valued observable over a uniform random permutation of `S`. -/
noncomputable def avgPerm (S : Finset V) (f : List V → ℝ) : ℝ :=
  (∑ l ∈ permsFinset S, f l) / (S.card.factorial : ℝ)

theorem avgPerm_eq_tsum_uniformPerm (S : Finset V) (f : List V → ℝ) :
    avgPerm S f = ∑' l, (uniformPerm S l).toReal * f l := by
  classical
  have htsum : (∑' l, (uniformPerm S l).toReal * f l) =
      ∑ l ∈ permsFinset S, (uniformPerm S l).toReal * f l := by
    refine tsum_eq_sum fun l hl => ?_
    simp [uniformPerm, Cslib.Probability.PMF.uniformOfFinset_apply, hl]
  rw [htsum, avgPerm, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp [uniformPerm, Cslib.Probability.PMF.uniformOfFinset_apply, hl, card_permsFinset]

theorem sum_permsFinset_of_nonempty {S : Finset V} (hS : S.Nonempty) (f : List V → ℝ) :
    ∑ l ∈ permsFinset S, f l =
      ∑ x ∈ S, ∑ l' ∈ permsFinset (S.erase x), f (x :: l') := by
  rw [permsFinset_of_nonempty hS, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
  · intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hlx hly
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hlx
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.1 hly
    exact hxy (List.cons.inj hEq).1.symm

theorem avgPerm_of_nonempty {S : Finset V} (hS : S.Nonempty) (f : List V → ℝ) :
    avgPerm S f = (∑ x ∈ S, avgPerm (S.erase x) (fun l' => f (x :: l'))) / (S.card : ℝ) := by
  have hfac : (S.card.factorial : ℝ) = (S.card : ℝ) * ((S.card - 1).factorial : ℝ) := by
    cases hn : S.card with
    | zero => exact absurd (Finset.card_pos.2 hS) (by omega)
    | succ m => simp [Nat.factorial_succ]
  rw [avgPerm, sum_permsFinset_of_nonempty hS, hfac]
  have hterm : ∀ x ∈ S,
      avgPerm (S.erase x) (fun l' => f (x :: l')) =
        (∑ l' ∈ permsFinset (S.erase x), f (x :: l')) / ((S.card - 1).factorial : ℝ) := by
    intro x hx
    rw [avgPerm, Finset.card_erase_of_mem hx]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_div, mul_comm]

theorem avgPerm_le_of_forall {S : Finset V} {f : List V → ℝ} {c : ℝ}
    (h : ∀ l ∈ permsFinset S, f l ≤ c) :
    avgPerm S f ≤ c := by
  rw [avgPerm]
  have hfac_pos : (0 : ℝ) < (S.card.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  rw [div_le_iff₀ hfac_pos]
  calc ∑ l ∈ permsFinset S, f l
      ≤ ∑ _l ∈ permsFinset S, c := Finset.sum_le_sum h
    _ = ((permsFinset S).card : ℝ) * c := by simp
    _ = c * (S.card.factorial : ℝ) := by rw [card_permsFinset, mul_comm]

theorem avgPerm_add (S : Finset V) (f g : List V → ℝ) :
    avgPerm S (fun l => f l + g l) = avgPerm S f + avgPerm S g := by
  simp [avgPerm, Finset.sum_add_distrib, add_div]

theorem avgPerm_mono {S : Finset V} {f g : List V → ℝ}
    (h : ∀ l ∈ permsFinset S, f l ≤ g l) :
    avgPerm S f ≤ avgPerm S g := by
  unfold avgPerm
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem avgPerm_congr {S : Finset V} {f g : List V → ℝ}
    (h : ∀ l ∈ permsFinset S, f l = g l) :
    avgPerm S f = avgPerm S g := by
  unfold avgPerm
  rw [Finset.sum_congr rfl h]

theorem avgPerm_const (S : Finset V) (c : ℝ) : avgPerm S (fun _ => c) = c := by
  have hfac : (S.card.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  simp [avgPerm, card_permsFinset, hfac]

theorem avgPerm_const_mul (S : Finset V) (c : ℝ) (f : List V → ℝ) :
    avgPerm S (fun l => c * f l) = c * avgPerm S f := by
  simp [avgPerm, ← Finset.mul_sum, mul_div_assoc]

/-- Deleting one fixed element `y ∈ S` from a uniform random permutation of `S` leaves a uniform
random permutation of `S.erase y`. -/
theorem avgPerm_filter_ne (S : Finset V) {y : V} (hy : y ∈ S) (f : List V → ℝ) :
    avgPerm S (fun l => f (l.filter fun z => decide (z ≠ y))) = avgPerm (S.erase y) f := by
  induction hn : S.card generalizing S f with
  | zero => exact absurd (Finset.card_pos.2 ⟨y, hy⟩) (by omega)
  | succ m ih =>
    have hS : S.Nonempty := ⟨y, hy⟩
    rw [avgPerm_of_nonempty hS]
    rw [← Finset.add_sum_erase S _ hy]
    have hhead : avgPerm (S.erase y) (fun l' => f ((y :: l').filter fun z => decide (z ≠ y))) =
        avgPerm (S.erase y) f := by
      refine avgPerm_congr fun l' hl' => ?_
      have hynot : y ∉ l' := by
        have hfin := (mem_permsFinset_iff (S.erase y) l').1 hl'
        intro hm
        exact (Finset.mem_erase.1 (hfin.2 ▸ List.mem_toFinset.2 hm)).1 rfl
      have hfilt : l'.filter (fun z => decide (z ≠ y)) = l' :=
        List.filter_eq_self.2 fun z hz => by
          simp only [decide_eq_true_eq]
          exact fun hzy => hynot (hzy ▸ hz)
      have hcons_f : (y :: l').filter (fun z => decide (z ≠ y)) = l' := by
        rw [List.filter_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hfilt
      rw [hcons_f]
    rw [hhead]
    cases m with
    | zero =>
      have hSe : S.erase y = ∅ := Finset.card_eq_zero.1 (by rw [Finset.card_erase_of_mem hy, hn])
      simp [hSe, hn]
    | succ m' =>
      have hSe_ne : (S.erase y).Nonempty :=
        Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hy, hn]; omega)
      have hterm : ∀ x ∈ S.erase y,
          avgPerm (S.erase x) (fun l' => f ((x :: l').filter fun z => decide (z ≠ y))) =
            avgPerm ((S.erase y).erase x) (fun l'' => f (x :: l'')) := by
        intro x hx
        have hxy : x ≠ y := (Finset.mem_erase.1 hx).1
        have hxS : x ∈ S := (Finset.mem_erase.1 hx).2
        have hySx : y ∈ S.erase x := Finset.mem_erase.2 ⟨hxy.symm, hy⟩
        have hcard : (S.erase x).card = m' + 1 := by
          rw [Finset.card_erase_of_mem hxS, hn]; omega
        have hcomm : (S.erase x).erase y = (S.erase y).erase x := Finset.erase_right_comm
        calc avgPerm (S.erase x) (fun l' => f ((x :: l').filter fun z => decide (z ≠ y)))
            = avgPerm (S.erase x) (fun l' => f (x :: l'.filter fun z => decide (z ≠ y))) := by
              refine avgPerm_congr fun l' _ => ?_
              rw [List.filter_cons]
              simp only [decide_eq_true hxy, ↓reduceIte]
          _ = avgPerm ((S.erase x).erase y) (fun l'' => f (x :: l'')) :=
              ih (S.erase x) hySx (fun l'' => f (x :: l'')) hcard
          _ = avgPerm ((S.erase y).erase x) (fun l'' => f (x :: l'')) := by rw [hcomm]
      rw [Finset.sum_congr rfl hterm]
      have hSe_avg := avgPerm_of_nonempty hSe_ne f
      have hSe_card : (S.erase y).card = m' + 1 := by rw [Finset.card_erase_of_mem hy, hn]; omega
      have hsum_eq : (∑ x ∈ S.erase y, avgPerm ((S.erase y).erase x) (fun l'' => f (x :: l''))) =
          ((m' + 1 : ℕ) : ℝ) * avgPerm (S.erase y) f := by
        rw [hSe_avg, hSe_card]
        have hm1 : (((m' + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp
      rw [hsum_eq, hn]
      push_cast
      have hden : ((m' : ℝ) + 1 + 1) ≠ 0 := by positivity
      field_simp
      ring

/-- Restricting a uniform random permutation of `S` to any subset `T ⊆ S` produces a uniform
random permutation of `T`. -/
theorem avgPerm_filter_subset {S T : Finset V} (hTS : T ⊆ S) (f : List V → ℝ) :
    avgPerm S (fun l => f (l.filter fun z => decide (z ∈ T))) = avgPerm T f := by
  induction hd : (S \ T).card generalizing S with
  | zero =>
    have hEq : S = T := by
      have hsdiff : S \ T = ∅ := Finset.card_eq_zero.1 hd
      exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 hsdiff) hTS
    subst hEq
    refine avgPerm_congr fun l hl => ?_
    have hfin := ((mem_permsFinset_iff S l).1 hl).2
    have hfilt : l.filter (fun z => decide (z ∈ S)) = l :=
      List.filter_eq_self.2 fun z hz => by
        simp only [decide_eq_true_eq]
        exact hfin ▸ List.mem_toFinset.2 hz
    rw [hfilt]
  | succ m ih =>
    obtain ⟨y, hy⟩ := Finset.card_pos.1 (show 0 < (S \ T).card by omega)
    obtain ⟨hyS, hyT⟩ := Finset.mem_sdiff.1 hy
    have hTS' : T ⊆ S.erase y := fun z hz => Finset.mem_erase.2 ⟨fun h => hyT (h ▸ hz), hTS hz⟩
    have hd' : (S.erase y \ T).card = m := by
      have hEq : S.erase y \ T = (S \ T).erase y := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        tauto
      rw [hEq, Finset.card_erase_of_mem hy, hd]
      omega
    have hcomp : ∀ l : List V,
        l.filter (fun z => decide (z ∈ T)) =
          (l.filter fun z => decide (z ≠ y)).filter (fun z => decide (z ∈ T)) := by
      intro l
      rw [List.filter_filter]
      congr 1
      funext z
      by_cases hzT : z ∈ T
      · have hzy : z ≠ y := fun h => hyT (h ▸ hzT)
        simp [hzT, hzy]
      · simp [hzT]
    calc avgPerm S (fun l => f (l.filter fun z => decide (z ∈ T)))
        = avgPerm S (fun l => f ((l.filter fun z => decide (z ≠ y)).filter
            (fun z => decide (z ∈ T)))) := avgPerm_congr fun l _ => by rw [hcomp l]
      _ = avgPerm (S.erase y) (fun l => f (l.filter fun z => decide (z ∈ T))) :=
          avgPerm_filter_ne S hyS (fun l => f (l.filter fun z => decide (z ∈ T)))
      _ = avgPerm T f := ih hTS' hd'

end UniformPermutations

section ExpectedRecourse

variable {V : Type*} [DecidableEq V]

theorem card_symmDiff_triangle (A B C : Finset V) :
    (A ∆ C).card ≤ (A ∆ B).card + (B ∆ C).card := by
  have hsub : A ∆ C ⊆ (A ∆ B) ∪ (B ∆ C) := by
    intro x hx
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
    by_cases hB : x ∈ B <;> tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private theorem card_symmDiff_insert_left {v : V} {A B : Finset V} (hvA : v ∉ A) (hvB : v ∉ B) :
    ((insert v A) ∆ B).card = 1 + (A ∆ B).card := by
  have hEq : (insert v A) ∆ B = insert v (A ∆ B) := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert]
    by_cases hx : x = v
    · subst hx; simp [hvA, hvB]
    · simp [hx]
  have hvAB : v ∉ A ∆ B := by simp [Finset.mem_symmDiff, hvA, hvB]
  rw [hEq, Finset.card_insert_of_notMem hvAB, add_comm]

private theorem card_symmDiff_insert_insert {v : V} {A B : Finset V} (hvA : v ∉ A) (hvB : v ∉ B) :
    ((insert v A) ∆ (insert v B)).card = (A ∆ B).card := by
  have hEq : (insert v A) ∆ (insert v B) = A ∆ B := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_insert]
    by_cases hx : x = v
    · subst hx; simp [hvA, hvB]
    · simp [hx]
  rw [hEq]

private theorem avgPerm_lexMIS_multi_delete_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ)
    (ih : ∀ (T : Finset V), T.card < n → ∀ v ∈ T,
      avgPerm T (fun π => ((lexMIS G π ∆ lexMIS G (π.filter fun z => decide (z ≠ v))).card : ℝ))
        ≤ 1)
    {T N : Finset V} (hT : T.card < n) (hNT : N ⊆ T) :
    avgPerm T (fun π =>
      ((lexMIS G (π.filter fun z => decide (z ∉ N)) ∆ lexMIS G π).card : ℝ)) ≤ (N.card : ℝ) := by
  induction N using Finset.induction_on generalizing T with
  | empty =>
    have hzero : avgPerm T (fun π =>
        ((lexMIS G (π.filter fun z => decide (z ∉ (∅ : Finset V))) ∆ lexMIS G π).card : ℝ)) = 0 :=
      by
      calc avgPerm T (fun π =>
              ((lexMIS G (π.filter fun z => decide (z ∉ (∅ : Finset V))) ∆ lexMIS G π).card : ℝ))
          = avgPerm T (fun _ => 0) := avgPerm_congr fun π _ => by simp
        _ = 0 := avgPerm_const T 0
    rw [hzero]
    simp
  | @insert w N' hw ihN =>
    have hwT : w ∈ T := hNT (Finset.mem_insert_self w N')
    have hN'T : N' ⊆ T.erase w := fun z hz =>
      Finset.mem_erase.2 ⟨fun h => hw (h ▸ hz), hNT (Finset.mem_insert_of_mem hz)⟩
    have hT' : (T.erase w).card < n := (Finset.card_erase_lt_of_mem hwT).trans hT
    have hstep1 : ∀ π : List V,
        ((lexMIS G (π.filter fun z => decide (z ∉ insert w N')) ∆ lexMIS G π).card : ℝ) ≤
          ((lexMIS G (π.filter fun z => decide (z ∉ insert w N')) ∆
            lexMIS G (π.filter fun z => decide (z ≠ w))).card : ℝ) +
          ((lexMIS G (π.filter fun z => decide (z ≠ w)) ∆ lexMIS G π).card : ℝ) := by
      intro π
      exact_mod_cast card_symmDiff_triangle _ _ _
    have hfilt_eq : ∀ π : List V,
        π.filter (fun z => decide (z ∉ insert w N')) =
          (π.filter fun z => decide (z ≠ w)).filter (fun z => decide (z ∉ N')) := by
      intro π
      rw [List.filter_filter]
      congr 1; funext z
      by_cases hzw : z = w
      · subst hzw; simp
      · simp [hzw]
    calc avgPerm T (fun π =>
            ((lexMIS G (π.filter fun z => decide (z ∉ insert w N')) ∆ lexMIS G π).card : ℝ))
        ≤ avgPerm T (fun π =>
            ((lexMIS G (π.filter fun z => decide (z ∉ insert w N')) ∆
              lexMIS G (π.filter fun z => decide (z ≠ w))).card : ℝ) +
            ((lexMIS G (π.filter fun z => decide (z ≠ w)) ∆ lexMIS G π).card : ℝ)) :=
          avgPerm_mono fun π _ => hstep1 π
      _ = avgPerm T (fun π =>
            ((lexMIS G ((π.filter fun z => decide (z ≠ w)).filter fun z => decide (z ∉ N')) ∆
              lexMIS G (π.filter fun z => decide (z ≠ w))).card : ℝ)) +
          avgPerm T (fun π =>
            ((lexMIS G π ∆ lexMIS G (π.filter fun z => decide (z ≠ w))).card : ℝ)) := by
          rw [avgPerm_add]
          congr 1
          · exact avgPerm_congr fun π _ => by rw [hfilt_eq π]
          · exact avgPerm_congr fun π _ => by rw [symmDiff_comm]
      _ = avgPerm (T.erase w) (fun π =>
            ((lexMIS G (π.filter fun z => decide (z ∉ N')) ∆ lexMIS G π).card : ℝ)) +
          avgPerm T (fun π =>
            ((lexMIS G π ∆ lexMIS G (π.filter fun z => decide (z ≠ w))).card : ℝ)) := by
          rw [avgPerm_filter_ne T hwT (fun π =>
            ((lexMIS G (π.filter fun z => decide (z ∉ N')) ∆ lexMIS G π).card : ℝ))]
      _ ≤ (N'.card : ℝ) + 1 := add_le_add (ihN hT' hN'T) (ih T hT w hwT)
      _ = ((insert w N').card : ℝ) := by rw [Finset.card_insert_of_notMem hw]; push_cast; ring

/-- **Theorem 1 of Censor-Hillel, Haramaty, and Karnin [PODC'16]** (used in Lemma 2.1,
`lem:soheil`): deleting a fixed vertex `v ∈ S` from a graph under a uniform random priority
permutation incurs expected MIS recourse at most `1`. -/
theorem avgPerm_lexMIS_delete_recourse_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) {v : V} (hv : v ∈ S) :
    avgPerm S (fun π => ((lexMIS G π ∆ lexMIS G (π.filter fun z => decide (z ≠ v))).card : ℝ))
      ≤ 1 := by
  induction hn : S.card using Nat.strong_induction_on generalizing S v with
  | _ n ih =>
    have hS : S.Nonempty := ⟨v, hv⟩
    rw [avgPerm_of_nonempty hS]
    let N : Finset V := (S.erase v).filter fun x => G.Adj v x
    let U : Finset V := (S.erase v).filter fun x => ¬ G.Adj v x
    have hsplit : S = insert v (N ∪ U) := by
      ext x
      simp only [N, U, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
      by_cases hxv : x = v
      · subst hxv; simp [hv]
      · by_cases hadj : G.Adj v x <;> simp [hxv, hadj]
    have hvnotNU : v ∉ N ∪ U := by simp [N, U]
    have hdisjNU : Disjoint N U := by
      rw [Finset.disjoint_left]
      intro x hxN hxU
      exact (Finset.mem_filter.1 hxU).2 (Finset.mem_filter.1 hxN).2
    have hcard_split : S.card = 1 + N.card + U.card := by
      conv_lhs => rw [hsplit]
      rw [Finset.card_insert_of_notMem hvnotNU, Finset.card_union_of_disjoint hdisjNU]
      omega
    -- Case 1: `x = v` contributes at most `1 + |N|`.
    have hcase_v :
        avgPerm (S.erase v) (fun l' =>
          ((lexMIS G (v :: l') ∆ lexMIS G ((v :: l').filter fun z => decide (z ≠ v))).card : ℝ))
          ≤ 1 + (N.card : ℝ) := by
      have hcongr : avgPerm (S.erase v) (fun l' =>
          ((lexMIS G (v :: l') ∆ lexMIS G ((v :: l').filter fun z => decide (z ≠ v))).card : ℝ)) =
          avgPerm (S.erase v) (fun l' =>
            1 + ((lexMIS G (l'.filter fun z => decide (z ∉ N)) ∆ lexMIS G l').card : ℝ)) := by
        refine avgPerm_congr fun l' hl' => ?_
        have hfin := ((mem_permsFinset_iff (S.erase v) l').1 hl').2
        have hvnot : v ∉ l' := fun hm =>
          (Finset.mem_erase.1 (hfin ▸ List.mem_toFinset.2 hm)).1 rfl
        have hfilt_v : (v :: l').filter (fun z => decide (z ≠ v)) = l' := by
          simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
            ↓reduceIte]
          exact List.filter_eq_self.2 fun z hz => by
            simp only [decide_eq_true_eq]; exact fun h => hvnot (h ▸ hz)
        have hfilt_N : l'.filter (fun z => decide (¬ G.Adj v z)) =
            l'.filter (fun z => decide (z ∉ N)) := by
          refine List.filter_congr fun z hz => ?_
          have hzSe : z ∈ S.erase v := hfin ▸ List.mem_toFinset.2 hz
          simp [N, hzSe]
        rw [lexMIS_cons, hfilt_v, hfilt_N]
        have hv1 : v ∉ lexMIS G (l'.filter fun z => decide (z ∉ N)) := fun hm =>
          hvnot (List.mem_filter.1 (List.mem_toFinset.1 (lexMIS_subset G _ hm))).1
        have hv2 : v ∉ lexMIS G l' := fun hm =>
          hvnot (List.mem_toFinset.1 (lexMIS_subset G _ hm))
        rw [card_symmDiff_insert_left hv1 hv2]
        push_cast
        rfl
      rw [hcongr, avgPerm_add, avgPerm_const]
      have hNT : N ⊆ S.erase v := Finset.filter_subset _ _
      have hTlt : (S.erase v).card < n := by
        rw [← hn]
        exact Finset.card_erase_lt_of_mem hv
      have hmulti := avgPerm_lexMIS_multi_delete_le G n
        (fun T hT u hu => ih T.card hT T hu rfl) hTlt hNT
      linarith
    -- Case 2: `x ∈ N` (neighbor of `v`) contributes `0`.
    have hcase_N : ∀ x ∈ N,
        avgPerm (S.erase x) (fun l' =>
          ((lexMIS G (x :: l') ∆ lexMIS G ((x :: l').filter fun z => decide (z ≠ v))).card : ℝ))
          = 0 := by
      intro x hx
      have hxSe : x ∈ S.erase v := (Finset.mem_filter.1 hx).1
      have hxv : x ≠ v := (Finset.mem_erase.1 hxSe).1
      have hadj : G.Adj x v := G.adj_symm (Finset.mem_filter.1 hx).2
      calc avgPerm (S.erase x) (fun l' =>
              ((lexMIS G (x :: l') ∆
                lexMIS G ((x :: l').filter fun z => decide (z ≠ v))).card : ℝ))
          = avgPerm (S.erase x) (fun _ => 0) := by
            refine avgPerm_congr fun l' _ => ?_
            have hcons : (x :: l').filter (fun z => decide (z ≠ v)) =
                x :: l'.filter (fun z => decide (z ≠ v)) := by
              rw [List.filter_cons]
              simp only [decide_eq_true hxv, ↓reduceIte]
            rw [hcons, lexMIS_cons, lexMIS_cons]
            have hfeq : l'.filter (fun w => decide (¬ G.Adj x w)) =
                (l'.filter fun z => decide (z ≠ v)).filter (fun w => decide (¬ G.Adj x w)) := by
              rw [List.filter_filter]
              congr 1; funext w
              by_cases hwv : w = v
              · subst hwv; simp [hadj]
              · simp [hwv]
            rw [hfeq, symmDiff_self]
            simp
        _ = 0 := avgPerm_const _ 0
    -- Case 3: `x ∈ U` (non-neighbor of `v`, `x ≠ v`) contributes at most `1`.
    have hcase_U : ∀ x ∈ U,
        avgPerm (S.erase x) (fun l' =>
          ((lexMIS G (x :: l') ∆ lexMIS G ((x :: l').filter fun z => decide (z ≠ v))).card : ℝ))
          ≤ 1 := by
      intro x hx
      have hxSe : x ∈ S.erase v := (Finset.mem_filter.1 hx).1
      have hxv : x ≠ v := (Finset.mem_erase.1 hxSe).1
      have hxS : x ∈ S := (Finset.mem_erase.1 hxSe).2
      have hnadj : ¬ G.Adj x v := fun h => (Finset.mem_filter.1 hx).2 (G.adj_symm h)
      let R : Finset V := (S.erase x).filter fun w => ¬ G.Adj x w
      have hRS : R ⊆ S.erase x := Finset.filter_subset _ _
      have hvR : v ∈ R := Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hxv.symm, hv⟩, hnadj⟩
      have hRlt : R.card < n := by
        rw [← hn]
        exact (Finset.card_le_card hRS).trans_lt (Finset.card_erase_lt_of_mem hxS)
      have hcongr : avgPerm (S.erase x) (fun l' =>
          ((lexMIS G (x :: l') ∆ lexMIS G ((x :: l').filter fun z => decide (z ≠ v))).card : ℝ)) =
          avgPerm (S.erase x) (fun l' =>
            ((lexMIS G (l'.filter fun w => decide (w ∈ R)) ∆
              lexMIS G ((l'.filter fun w => decide (w ∈ R)).filter
                fun z => decide (z ≠ v))).card : ℝ)) := by
        refine avgPerm_congr fun l' hl' => ?_
        have hfin := ((mem_permsFinset_iff (S.erase x) l').1 hl').2
        have hxnot : x ∉ l' := fun hm =>
          (Finset.mem_erase.1 (hfin ▸ List.mem_toFinset.2 hm)).1 rfl
        have hcons : (x :: l').filter (fun z => decide (z ≠ v)) =
            x :: l'.filter (fun z => decide (z ≠ v)) := by
          rw [List.filter_cons]
          simp only [decide_eq_true hxv, ↓reduceIte]
        rw [hcons, lexMIS_cons, lexMIS_cons]
        have hx1 : x ∉ lexMIS G (l'.filter fun w => decide (¬ G.Adj x w)) := fun hm =>
          hxnot (List.mem_filter.1 (List.mem_toFinset.1 (lexMIS_subset G _ hm))).1
        have hx2 : x ∉ lexMIS G ((l'.filter fun z => decide (z ≠ v)).filter
            fun w => decide (¬ G.Adj x w)) := fun hm =>
          hxnot (List.mem_filter.1 (List.mem_filter.1
            (List.mem_toFinset.1 (lexMIS_subset G _ hm))).1).1
        rw [card_symmDiff_insert_insert hx1 hx2]
        have hf1 : l'.filter (fun w => decide (¬ G.Adj x w)) =
            l'.filter (fun w => decide (w ∈ R)) := by
          refine List.filter_congr fun w hw => ?_
          have hwSx : w ∈ S.erase x := hfin ▸ List.mem_toFinset.2 hw
          simp [R, hwSx]
        have hf2 : (l'.filter fun z => decide (z ≠ v)).filter (fun w => decide (¬ G.Adj x w)) =
            (l'.filter fun w => decide (w ∈ R)).filter (fun z => decide (z ≠ v)) := by
          rw [List.filter_filter, List.filter_filter]
          refine List.filter_congr fun w hw => ?_
          have hwSx : w ∈ S.erase x := hfin ▸ List.mem_toFinset.2 hw
          by_cases hwv : w = v <;> by_cases hwa : G.Adj x w <;> simp [R, hwSx, hwv, hwa]
        rw [hf1, hf2]
      rw [hcongr, avgPerm_filter_subset hRS (fun π =>
        ((lexMIS G π ∆ lexMIS G (π.filter fun z => decide (z ≠ v))).card : ℝ))]
      exact ih R.card hRlt R hvR rfl
    -- Combine the three cases.
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hS)
    rw [div_le_one hSpos]
    let term : V → ℝ := fun x =>
      avgPerm (S.erase x) (fun l' =>
        ((lexMIS G (x :: l') ∆ lexMIS G ((x :: l').filter fun z => decide (z ≠ v))).card : ℝ))
    have hsum_split : ∑ x ∈ S, term x = term v + (∑ x ∈ N, term x) + ∑ x ∈ U, term x := by
      calc ∑ x ∈ S, term x
          = ∑ x ∈ insert v (N ∪ U), term x := by rw [hsplit]
        _ = term v + ∑ x ∈ N ∪ U, term x := Finset.sum_insert hvnotNU
        _ = term v + ((∑ x ∈ N, term x) + ∑ x ∈ U, term x) := by rw [Finset.sum_union hdisjNU]
        _ = term v + (∑ x ∈ N, term x) + ∑ x ∈ U, term x := by ring
    change ∑ x ∈ S, term x ≤ (S.card : ℝ)
    rw [hsum_split]
    have hsumN : ∑ x ∈ N, term x = 0 := Finset.sum_eq_zero hcase_N
    have hsumU : ∑ x ∈ U, term x ≤ (U.card : ℝ) := by
      calc ∑ x ∈ U, term x
          ≤ ∑ _x ∈ U, (1 : ℝ) := Finset.sum_le_sum hcase_U
        _ = (U.card : ℝ) := by simp
    have htv : term v ≤ 1 + (N.card : ℝ) := hcase_v
    rw [hsumN, hcard_split]
    push_cast
    linarith

/-- Expected recourse of moving between any two vertex subsets `A, B ⊆ U` under a uniform random
permutation of `U` is at most `|A ∆ B|`. -/
theorem avgPerm_lexMIS_batch_recourse_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {U A B : Finset V} (hAU : A ⊆ U) (hBU : B ⊆ U) :
    avgPerm U (fun π =>
      ((lexMIS G (π.filter fun z => decide (z ∈ A)) ∆
        lexMIS G (π.filter fun z => decide (z ∈ B))).card : ℝ)) ≤ ((A ∆ B).card : ℝ) := by
  let I : Finset V := A ∩ B
  have hstep : ∀ π : List V,
      ((lexMIS G (π.filter fun z => decide (z ∈ A)) ∆
        lexMIS G (π.filter fun z => decide (z ∈ B))).card : ℝ) ≤
        ((lexMIS G (π.filter fun z => decide (z ∈ I)) ∆
          lexMIS G (π.filter fun z => decide (z ∈ A))).card : ℝ) +
        ((lexMIS G (π.filter fun z => decide (z ∈ I)) ∆
          lexMIS G (π.filter fun z => decide (z ∈ B))).card : ℝ) := by
    intro π
    rw [symmDiff_comm (lexMIS G (π.filter fun z => decide (z ∈ I)))]
    exact_mod_cast card_symmDiff_triangle _ _ _
  have hdelA :
      avgPerm U (fun π =>
        ((lexMIS G (π.filter fun z => decide (z ∈ I)) ∆
          lexMIS G (π.filter fun z => decide (z ∈ A))).card : ℝ)) ≤ ((A \ B).card : ℝ) := by
    have hcomp : ∀ π : List V,
        π.filter (fun z => decide (z ∈ I)) =
          (π.filter fun z => decide (z ∈ A)).filter (fun z => decide (z ∉ A \ B)) := by
      intro π
      rw [List.filter_filter]
      congr 1; funext z
      by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B <;> simp [I, hzA, hzB]
    have hEq : avgPerm U (fun π =>
        ((lexMIS G (π.filter fun z => decide (z ∈ I)) ∆
          lexMIS G (π.filter fun z => decide (z ∈ A))).card : ℝ)) =
        avgPerm A (fun π =>
          ((lexMIS G (π.filter fun z => decide (z ∉ A \ B)) ∆ lexMIS G π).card : ℝ)) := by
      calc avgPerm U (fun π =>
              ((lexMIS G (π.filter fun z => decide (z ∈ I)) ∆
                lexMIS G (π.filter fun z => decide (z ∈ A))).card : ℝ))
          = avgPerm U (fun π =>
              ((lexMIS G ((π.filter fun z => decide (z ∈ A)).filter fun z => decide (z ∉ A \ B)) ∆
                lexMIS G (π.filter fun z => decide (z ∈ A))).card : ℝ)) :=
            avgPerm_congr fun π _ => by rw [hcomp π]
        _ = avgPerm A (fun π =>
              ((lexMIS G (π.filter fun z => decide (z ∉ A \ B)) ∆ lexMIS G π).card : ℝ)) :=
            avgPerm_filter_subset hAU (fun π =>
              ((lexMIS G (π.filter fun z => decide (z ∉ A \ B)) ∆ lexMIS G π).card : ℝ))
    rw [hEq]
    exact avgPerm_lexMIS_multi_delete_le G (A.card + 1)
      (fun T _ v hv => avgPerm_lexMIS_delete_recourse_le_one G T hv)
      (Nat.lt_succ_self A.card) Finset.sdiff_subset
  have hdelB :
      avgPerm U (fun π =>
        ((lexMIS G (π.filter fun z => decide (z ∈ I)) ∆
          lexMIS G (π.filter fun z => decide (z ∈ B))).card : ℝ)) ≤ ((B \ A).card : ℝ) := by
    have hcomp : ∀ π : List V,
        π.filter (fun z => decide (z ∈ I)) =
          (π.filter fun z => decide (z ∈ B)).filter (fun z => decide (z ∉ B \ A)) := by
      intro π
      rw [List.filter_filter]
      congr 1; funext z
      by_cases hzA : z ∈ A <;> by_cases hzB : z ∈ B <;> simp [I, hzA, hzB]
    have hEq : avgPerm U (fun π =>
        ((lexMIS G (π.filter fun z => decide (z ∈ I)) ∆
          lexMIS G (π.filter fun z => decide (z ∈ B))).card : ℝ)) =
        avgPerm B (fun π =>
          ((lexMIS G (π.filter fun z => decide (z ∉ B \ A)) ∆ lexMIS G π).card : ℝ)) := by
      calc avgPerm U (fun π =>
              ((lexMIS G (π.filter fun z => decide (z ∈ I)) ∆
                lexMIS G (π.filter fun z => decide (z ∈ B))).card : ℝ))
          = avgPerm U (fun π =>
              ((lexMIS G ((π.filter fun z => decide (z ∈ B)).filter fun z => decide (z ∉ B \ A)) ∆
                lexMIS G (π.filter fun z => decide (z ∈ B))).card : ℝ)) :=
            avgPerm_congr fun π _ => by rw [hcomp π]
        _ = avgPerm B (fun π =>
              ((lexMIS G (π.filter fun z => decide (z ∉ B \ A)) ∆ lexMIS G π).card : ℝ)) :=
            avgPerm_filter_subset hBU (fun π =>
              ((lexMIS G (π.filter fun z => decide (z ∉ B \ A)) ∆ lexMIS G π).card : ℝ))
    rw [hEq]
    exact avgPerm_lexMIS_multi_delete_le G (B.card + 1)
      (fun T _ v hv => avgPerm_lexMIS_delete_recourse_le_one G T hv)
      (Nat.lt_succ_self B.card) Finset.sdiff_subset
  have hcardAB : ((A ∆ B).card : ℝ) = ((A \ B).card : ℝ) + ((B \ A).card : ℝ) := by
    have hdisj : Disjoint (A \ B) (B \ A) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.1 hx1).2 (Finset.mem_sdiff.1 hx2).1
    have hEq : A ∆ B = (A \ B) ∪ (B \ A) := by
      ext x; simp [Finset.mem_symmDiff]
    rw [hEq, Finset.card_union_of_disjoint hdisj]
    push_cast
    rfl
  calc avgPerm U (fun π =>
          ((lexMIS G (π.filter fun z => decide (z ∈ A)) ∆
            lexMIS G (π.filter fun z => decide (z ∈ B))).card : ℝ))
      ≤ avgPerm U (fun π =>
          ((lexMIS G (π.filter fun z => decide (z ∈ I)) ∆
            lexMIS G (π.filter fun z => decide (z ∈ A))).card : ℝ) +
          ((lexMIS G (π.filter fun z => decide (z ∈ I)) ∆
            lexMIS G (π.filter fun z => decide (z ∈ B))).card : ℝ)) :=
        avgPerm_mono fun π _ => hstep π
    _ = avgPerm U (fun π =>
          ((lexMIS G (π.filter fun z => decide (z ∈ I)) ∆
            lexMIS G (π.filter fun z => decide (z ∈ A))).card : ℝ)) +
        avgPerm U (fun π =>
          ((lexMIS G (π.filter fun z => decide (z ∈ I)) ∆
            lexMIS G (π.filter fun z => decide (z ∈ B))).card : ℝ)) := avgPerm_add _ _ _
    _ ≤ ((A \ B).card : ℝ) + ((B \ A).card : ℝ) := add_le_add hdelA hdelB
    _ = ((A ∆ B).card : ℝ) := hcardAB.symm

end ExpectedRecourse

end Papers.arxiv_2410_11470
