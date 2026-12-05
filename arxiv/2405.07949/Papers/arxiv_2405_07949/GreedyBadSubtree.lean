module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungjin Im, Ravi Kumar, Shi Li, Aditya
   Petety, Manish Purohit, "Online Load and Graph Balancing for Random Order Inputs",
   arXiv:2405.07949, https://arxiv.org/abs/2405.07949, DOI:
   https://doi.org/10.1145/3626183.3659983. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07949.GreedyTree
public import Papers.arxiv_2405_07949.Chernoff
public import Cslib.Probability.PMF
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Online Algorithm, Bad Nodes, and Bad Subtrees (Section 4.1)

This module formalizes the first half of Section 4.1 (`sec:lb-greedy`, `main.tex:372-430`) of
`arXiv:2405.07949`:

* `greedyAlg` and `randGreedyAlg`: the strictly causal `Greedy` online graph balancing algorithm
  (`main.tex:376`) and its exact equivalence with `greedyLoadList`.
* **Bad nodes** (`main.tex:396-411`): `IsBadNode` and Lemma `lem:badnode` (`prob_isBadNode_ge`),
  proved via `chernoff_lower_tail_pmf` (`CslibFrontier.Probability.Chernoff`).
* **Bad subtrees** (`main.tex:414-430`): `IsBadSubtree` and Lemma `lem:badsubtree`
  (`prob_exists_badSubtree_ge`), proved by height induction and exact coordinate projection.

## Main definitions

* `Papers.arxiv_2405_07949.sym2Ordered`, `greedyAlg`, `randGreedyAlg`: `Greedy` as a
  `DetGraphAlg` / `RandGraphAlg`.
* `Papers.arxiv_2405_07949.targetBucket`, `IsBadNode`, `IsBadSubtree`: Section 4.1 bad-node and
  bad-subtree events.

## Main results

* `Papers.arxiv_2405_07949.greedyAlg_inDegree_eq`: equivalence between `greedyAlg` and
  `greedyLoadList`.
* `Papers.arxiv_2405_07949.prob_isBadNode_ge`: Lemma `lem:badnode` (`main.tex:404-411`).
* `Papers.arxiv_2405_07949.prob_exists_badSubtree_ge`: Lemma `lem:badsubtree`
  (`main.tex:420-430`).
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2405_07949

/-! ### Finite projection and complement counting helpers -/

/-- Complement-sum cardinality identity for a filtered `Finset.univ`. -/
theorem card_filter_add_card_filter_not {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card + (Finset.univ.filter fun a => ¬ P a).card = Fintype.card α := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  have hunion : Finset.univ.filter P ∪ Finset.univ.filter (fun a => ¬ P a) = Finset.univ := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (P a)
  rw [hunion, Finset.card_univ]

/-- For an injection `f : ι → α`, the fraction of functions `g : α → β` satisfying `P (g ∘ f)`
equals the fraction of functions `h : ι → β` satisfying `P h`. -/
theorem card_filter_proj_eq {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (f : ι → α) (hf : Function.Injective f)
    (P : (ι → β) → Prop) [DecidablePred P] :
    (Finset.univ.filter fun g : α → β => P (g ∘ f)).card * Fintype.card (ι → β) =
      (Finset.univ.filter P).card * Fintype.card (α → β) := by
  classical
  let rest := {a : α // a ∉ Set.range f}
  let φ : (α → β) ≃ (ι → β) × (rest → β) :=
    { toFun := fun g => (g ∘ f, g ∘ Subtype.val)
      invFun := fun p a => if h : ∃ i, f i = a then p.1 h.choose else p.2 ⟨a, h⟩
      left_inv := fun g => by
        funext a
        by_cases h : ∃ i, f i = a
        · simp only [h, ↓reduceDIte, Function.comp_apply, h.choose_spec]
        · simp [h]
      right_inv := fun ⟨h₁, h₂⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun ⟨a, ha⟩ => ?_)
        · have hex : ∃ j, f j = f i := ⟨i, rfl⟩
          simp only [Function.comp_apply, hex, ↓reduceDIte]
          exact congrArg h₁ (hf hex.choose_spec)
        · have hne : ¬ ∃ i, f i = a := ha
          simp [hne] }
  have hcard_prod : Fintype.card (α → β) = Fintype.card (ι → β) * Fintype.card (rest → β) := by
    rw [Fintype.card_congr φ, Fintype.card_prod]
  have hfilt : (Finset.univ.filter fun g : α → β => P (g ∘ f)).card =
      (Finset.univ.filter P).card * Fintype.card (rest → β) := by
    rw [← Finset.card_univ (α := rest → β), ← Finset.card_product]
    refine Finset.card_bij (fun g _ => φ g) ?_ ?_ ?_
    · intro g hg
      have hP : P (g ∘ f) := (Finset.mem_filter.mp hg).2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩,
        Finset.mem_univ _⟩
    · intro _ _ _ _ h; exact φ.injective h
    · intro p hp
      obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
      refine ⟨φ.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, φ.apply_symm_apply p⟩
      have h1 : (φ (φ.symm p)).1 = p.1 := congrArg Prod.fst (φ.apply_symm_apply p)
      change P (φ (φ.symm p)).1
      rw [h1]
      exact (Finset.mem_filter.mp hp1).2
  rw [hfilt, hcard_prod]
  ring

/-! ### Greedy as a `DetGraphAlg` / `RandGraphAlg` (`main.tex:376`) -/

section GreedyDetAlg

/-- Canonical ordered endpoint pair `(min u v, max u v)` of an unordered edge `s(u, v)`. -/
def sym2Ordered {V : Type*} [LinearOrder V] : Sym2 V → V × V :=
  Sym2.lift ⟨fun u v => (min u v, max u v), fun u v => by simp [min_comm, max_comm]⟩

/-- `s((sym2Ordered e).1, (sym2Ordered e).2) = e`. -/
theorem sym2Ordered_mk {V : Type*} [LinearOrder V] (e : Sym2 V) :
    s((sym2Ordered e).1, (sym2Ordered e).2) = e := by
  induction e using Sym2.ind with
  | _ u v =>
    change s(min u v, max u v) = s(u, v)
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]

/-- `sym2Ordered (s(u, v)) = (min u v, max u v)`. -/
theorem sym2Ordered_pair {V : Type*} [LinearOrder V] (u v : V) :
    sym2Ordered s(u, v) = (min u v, max u v) := by
  rfl

/-- `Greedy` deterministic online graph balancing algorithm parameterized by tie-breaking coins
`c : Sym2 V → Bool` (`main.tex:376`). -/
def greedyAlg (V : Type*) [LinearOrder V] (m : ℕ) (c : Sym2 V → Bool) : DetGraphAlg V m where
  choose t hist :=
    let prev : List (V × V) := List.ofFn fun s : Fin t.1 =>
      sym2Ordered (hist ⟨s.1, Nat.lt_trans s.2 (Nat.lt_succ_self t.1)⟩)
    let p := sym2Ordered (hist ⟨t.1, Nat.lt_succ_self t.1⟩)
    greedyTarget (greedyLoadList prev c) c p.1 p.2
  choose_mem t hist := by
    have h := greedyTarget_mem (greedyLoadList (List.ofFn fun s : Fin t.1 =>
        sym2Ordered (hist ⟨s.1, Nat.lt_trans s.2 (Nat.lt_succ_self t.1)⟩)) c)
      c (sym2Ordered (hist ⟨t.1, Nat.lt_succ_self t.1⟩)).1
        (sym2Ordered (hist ⟨t.1, Nat.lt_succ_self t.1⟩)).2
    rwa [sym2Ordered_mk] at h

/-- Randomized `Greedy` online graph balancing algorithm (`main.tex:376`), breaking ties uniformly
at random via independent fair coins on unordered edges. -/
noncomputable def randGreedyAlg (V : Type*) [LinearOrder V] [Fintype V] (m : ℕ) :
    RandGraphAlg V m :=
  (Cslib.Probability.PMF.uniformOfFintype (Sym2 V → Bool)).map (greedyAlg V m)

/-- Running `greedyAlg V m c` on `(G, eEquiv, id, π)` yields exact per-vertex in-degree equal to
`greedyLoadList` over the ordered arrival list. -/
theorem greedyAlg_inDegree_eq {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {m : ℕ} (eEquiv : Fin m ≃ G.edgeSet) (π : Equiv.Perm (Fin m))
    (c : Sym2 V → Bool) (v : V) :
    ((greedyAlg V m c).runOrientation eEquiv (Equiv.refl V) π).inDegree v =
      greedyLoadList (List.ofFn fun t : Fin m => sym2Ordered (eEquiv (π t)).1) c v := by
  classical
  have hprefix : ∀ j (hj : j ≤ m),
      greedyLoadList
        (List.ofFn fun s : Fin j => sym2Ordered (eEquiv (π ⟨s.1, Nat.lt_of_lt_of_le s.2 hj⟩)).1)
        c v =
      (Finset.univ.filter fun s : Fin j =>
        (greedyAlg V m c).stepTarget eEquiv (Equiv.refl V) π
          ⟨s.1, Nat.lt_of_lt_of_le s.2 hj⟩ = v).card := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [greedyLoadList_nil]
    | succ j ih =>
      intro hj
      have hj_lt : j < m := hj
      have hlist : (List.ofFn fun s : Fin (j + 1) =>
            sym2Ordered (eEquiv (π ⟨s.1, Nat.lt_of_lt_of_le s.2 hj⟩)).1) =
          (List.ofFn fun s : Fin j =>
            sym2Ordered (eEquiv (π ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.le_of_lt hj_lt)⟩)).1) ++
          [sym2Ordered (eEquiv (π ⟨j, hj_lt⟩)).1] := by
        rw [List.ofFn_succ', List.concat_eq_append]
        rfl
      rw [hlist, greedyLoadList_eq, greedyLoadFrom_append, ← greedyLoadList_eq,
        greedyLoadFrom_cons, greedyLoadFrom_nil]
      have hstep_eq :
          greedyTarget (greedyLoadList
              (List.ofFn fun s : Fin j =>
                sym2Ordered (eEquiv (π ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.le_of_lt hj_lt)⟩)).1) c)
              c (sym2Ordered (eEquiv (π ⟨j, hj_lt⟩)).1).1
                (sym2Ordered (eEquiv (π ⟨j, hj_lt⟩)).1).2 =
            (greedyAlg V m c).stepTarget eEquiv (Equiv.refl V) π ⟨j, hj_lt⟩ := by
        rw [DetGraphAlg.stepTarget_eq]
        simp [DetGraphAlg.revealedEdges_apply, greedyAlg]
      have hcard_succ : (Finset.univ.filter fun s : Fin (j + 1) =>
            (greedyAlg V m c).stepTarget eEquiv (Equiv.refl V) π
              ⟨s.1, Nat.lt_of_lt_of_le s.2 hj⟩ = v).card =
          (Finset.univ.filter fun s : Fin j =>
            (greedyAlg V m c).stepTarget eEquiv (Equiv.refl V) π
              ⟨s.1, Nat.lt_of_lt_of_le s.2 (Nat.le_of_lt hj_lt)⟩ = v).card +
          if (greedyAlg V m c).stepTarget eEquiv (Equiv.refl V) π ⟨j, hj_lt⟩ = v then 1 else 0 := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        rfl
      rw [hcard_succ, ← ih (Nat.le_of_lt hj_lt), greedyStep_eq, hstep_eq]
      by_cases hv : (greedyAlg V m c).stepTarget eEquiv (Equiv.refl V) π ⟨j, hj_lt⟩ = v
      · rw [hv, Function.update_self, ite_eq_left rfl]
      · rw [Function.update_of_ne (Ne.symm hv), ite_eq_right hv, add_zero]
  have hm := hprefix m le_rfl
  change greedyLoadList (List.ofFn fun t : Fin m => sym2Ordered (eEquiv (π t)).1) c v =
    (Finset.univ.filter fun s : Fin m =>
      (greedyAlg V m c).stepTarget eEquiv (Equiv.refl V) π s = v).card at hm
  rw [hm, GraphOrientation.inDegree_eq_card_filter]
  simp_rw [DetGraphAlg.runOrientation_target]
  let e : G.edgeSet ≃ Fin m := eEquiv.symm.trans π.symm
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (Finset.mem_filter.mp hx).2
  · intro _ _ _ _ h; exact e.injective h
  · intro t ht
    refine ⟨e.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply t⟩
    have h1 : e (e.symm t) = t := e.apply_symm_apply t
    change (greedyAlg V m c).stepTarget eEquiv (Equiv.refl V) π (e (e.symm t)) = v
    rw [h1]
    exact (Finset.mem_filter.mp ht).2

end GreedyDetAlg

/-! ### Part 1: Bad nodes and Lemma `lem:badnode` (`main.tex:396-411`) -/

/-- Target arrival bucket (`I_h`, indexed `0`-based as `h - 1 = k - 1 - depth(u)`) for child edges
of a non-leaf node `u` in `TreeNode (k ^ 4) k` (`main.tex:394, 396`). -/
@[expose] def targetBucket (k : ℕ) (u : TreeNode (k ^ 4) k) (hu : u.1.1 < k) : Fin k :=
  ⟨k - 1 - u.1.1, by omega⟩

/-- Value of `targetBucket`. -/
theorem targetBucket_val (k : ℕ) (u : TreeNode (k ^ 4) k) (hu : u.1.1 < k) :
    (targetBucket k u hu).1 = k - 1 - u.1.1 := by
  rfl

/-- **Bad node** (`main.tex:396-398`): a non-leaf node `u` of height `h = k - u.1.1` is bad under
bucket assignment `b` if at least `k ^ 2` of its `k ^ 4` child edges arrive in bucket `I_h`. -/
@[expose] def IsBadNode (k : ℕ) (b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k)
    (u : TreeNode (k ^ 4) k) (hu : u.1.1 < k) : Prop :=
  k ^ 2 ≤ (Finset.univ.filter fun c : Fin (k ^ 4) =>
    b (childEdge u hu c) = targetBucket k u hu).card

/-- Characterization of `IsBadNode k b u hu`. -/
theorem isBadNode_iff (k : ℕ) (b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k)
    (u : TreeNode (k ^ 4) k) (hu : u.1.1 < k) :
    IsBadNode k b u hu ↔
      k ^ 2 ≤ (Finset.univ.filter fun c : Fin (k ^ 4) =>
        b (childEdge u hu c) = targetBucket k u hu).card := Iff.rfl

/-- Single-node Chernoff failure bound for `k ^ 4` independent uniform buckets in `Fin k`. -/
private theorem card_single_node_good_le {k : ℕ} (hk : 1 ≤ k) (t : Fin k) :
    ((Finset.univ.filter fun x : Fin (k ^ 4) → Fin k =>
        (Finset.univ.filter fun c : Fin (k ^ 4) => x c = t).card < k ^ 2).card : ℝ) ≤
      Real.exp (-((k : ℝ) ^ 3 / 8)) * (Fintype.card (Fin (k ^ 4) → Fin k) : ℝ) := by
  classical
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · have hempty : (Finset.univ.filter fun x : Fin (1 ^ 4) → Fin 1 =>
        (Finset.univ.filter fun c : Fin (1 ^ 4) => x c = t).card < 1 ^ 2) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      have hcard : (Finset.univ.filter fun c : Fin (1 ^ 4) => x c = t).card = 1 := by
        have h : (Finset.univ.filter fun c : Fin (1 ^ 4) => x c = t) = Finset.univ := by
          ext c; simp [Subsingleton.elim (x c) t]
        rw [h, Finset.card_univ, Fintype.card_fin]
        norm_num
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hne : Nonempty (Fin k) := ⟨t⟩
    let p : Fin (k ^ 4) → PMF (Fin k) := fun _ => Cslib.Probability.PMF.uniformOfFintype (Fin k)
    let score : Fin (k ^ 4) → Fin k → ℝ := fun _ a => if a = t then 1 else 0
    have hscore : ∀ c a, a ∈ (p c).support → score c a ∈ Set.Icc 0 1 := by
      intro c a _
      dsimp only [score]
      split_ifs <;> simp
    have hmean : (k : ℝ) ^ 3 ≤ ∑ c : Fin (k ^ 4), ∑ a : Fin k, (p c a).toReal * score c a := by
      have hinner : ∀ c : Fin (k ^ 4),
          ∑ a : Fin k, (p c a).toReal * score c a = (k : ℝ)⁻¹ := by
        intro c
        simp only [score, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, p, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
          ENNReal.toReal_inv, ENNReal.toReal_natCast]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hkpos : (k : ℝ) ≠ 0 := by positivity
      have heq : ((k ^ 4 : ℕ) : ℝ) * (k : ℝ)⁻¹ = (k : ℝ) ^ 3 := by
        push_cast; field_simp [hkpos]
      rw [heq]
    let δ : ℝ := 1 - 1 / (k : ℝ)
    have hδ0 : 0 ≤ δ := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
      dsimp only [δ]; linarith
    have hchern := chernoff_lower_tail_pmf p score hscore hmean hδ0
    have hδ_ge : (1 / 2 : ℝ) ≤ δ := by
      have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk_r
      dsimp only [δ]; linarith
    have hexp_le : Real.exp (-(δ ^ 2 * (k : ℝ) ^ 3 / 2)) ≤ Real.exp (-((k : ℝ) ^ 3 / 8)) := by
      refine Real.exp_le_exp.mpr ?_
      have hsq : (1 / 4 : ℝ) ≤ δ ^ 2 := by nlinarith
      have hk3 : (0 : ℝ) ≤ (k : ℝ) ^ 3 := by positivity
      nlinarith
    have h1sub : (1 - δ) * (k : ℝ) ^ 3 = (k : ℝ) ^ 2 := by
      have hkpos : (k : ℝ) ≠ 0 := by positivity
      dsimp only [δ]
      field_simp [hkpos]
      ring
    have hset_eq : {x : Fin (k ^ 4) → Fin k |
          ∑ c : Fin (k ^ 4), score c (x c) < (1 - δ) * (k : ℝ) ^ 3} =
        {x : Fin (k ^ 4) → Fin k |
          (Finset.univ.filter fun c : Fin (k ^ 4) => x c = t).card < k ^ 2} := by
      ext x
      simp only [Set.mem_ofPred, h1sub, score, Finset.sum_boole]
      exact_mod_cast Iff.rfl
    have hprob_eq : ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {x : Fin (k ^ 4) → Fin k |
          (Finset.univ.filter fun c : Fin (k ^ 4) => x c = t).card < k ^ 2}).toReal =
        ((Finset.univ.filter fun x : Fin (k ^ 4) → Fin k =>
          (Finset.univ.filter fun c : Fin (k ^ 4) => x c = t).card < k ^ 2).card : ℝ) /
          (Fintype.card (Fin (k ^ 4) → Fin k) : ℝ) := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      have hpi_const : ∀ x : Fin (k ^ 4) → Fin k,
          Cslib.Probability.PMF.pi p x = ((Fintype.card (Fin (k ^ 4) → Fin k) : ℝ≥0∞))⁻¹ := by
        intro x
        rw [Cslib.Probability.PMF.pi_apply]
        simp only [p, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
          Finset.prod_const, Finset.card_univ, Fintype.card_fun, ENNReal.inv_pow, Nat.cast_pow]
      have hsum_eq : ∑ x : Fin (k ^ 4) → Fin k,
            Set.indicator {x | (Finset.univ.filter fun c => x c = t).card < k ^ 2}
              (⇑(Cslib.Probability.PMF.pi p)) x =
          ((Finset.univ.filter fun x : Fin (k ^ 4) → Fin k =>
            (Finset.univ.filter fun c : Fin (k ^ 4) => x c = t).card < k ^ 2).card : ℝ≥0∞) *
            ((Fintype.card (Fin (k ^ 4) → Fin k) : ℝ≥0∞))⁻¹ := by
        simp only [Set.indicator_apply, Set.mem_ofPred]
        rw [← Finset.sum_filter]
        trans ∑ _x ∈ Finset.univ.filter (fun x : Fin (k ^ 4) → Fin k =>
              (Finset.univ.filter fun c : Fin (k ^ 4) => x c = t).card < k ^ 2),
            ((Fintype.card (Fin (k ^ 4) → Fin k) : ℝ≥0∞))⁻¹
        · exact Finset.sum_congr rfl fun x _ => hpi_const x
        · rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, div_eq_mul_inv]
    rw [hset_eq, hprob_eq] at hchern
    have htot_pos : (0 : ℝ) < (Fintype.card (Fin (k ^ 4) → Fin k) : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := Fin (k ^ 4) → Fin k))
    exact (div_le_iff₀ htot_pos).mp (hchern.trans hexp_le)

/-- `childEdge u hu : Fin d → (completeTreeGraph d k).edgeSet` is injective. -/
theorem childEdge_injective {d k : ℕ} (u : TreeNode d k) (hu : u.1.1 < k) :
    Function.Injective (childEdge u hu) := by
  intro c₁ c₂ h
  have hsym : s(u, childNode u hu c₁) = s(u, childNode u hu c₂) := by
    rw [← childEdge_val, ← childEdge_val]
    exact congrArg Subtype.val h
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨_, hc⟩ | ⟨h1, _⟩
  · exact (childNode_injective hc).2
  · exfalso
    have hd := congrArg (fun x : TreeNode d k => x.1.1) h1
    rw [childNode_depth] at hd
    omega

/-- **Lemma `lem:badnode`** (`main.tex:404-411`): for every `k ≥ 1` and every non-leaf node `u` of
`completeTreeGraph (k ^ 4) k`, `Pr[IsBadNode k b u hu] ≥ 1 - exp (-k^3 / 8)`. -/
theorem prob_isBadNode_ge {k : ℕ} (hk : 1 ≤ k) (u : TreeNode (k ^ 4) k) (hu : u.1.1 < k) :
    1 - Real.exp (-((k : ℝ) ^ 3 / 8)) ≤
      (Nat.card {b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k // IsBadNode k b u hu} : ℝ) /
        (Nat.card ((completeTreeGraph (k ^ 4) k).edgeSet → Fin k) : ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let E := (completeTreeGraph (k ^ 4) k).edgeSet
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have htot_pos : (0 : ℝ) < (Fintype.card (E → Fin k) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := E → Fin k))
  have hsing_pos : (0 : ℝ) < (Fintype.card (Fin (k ^ 4) → Fin k) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := Fin (k ^ 4) → Fin k))
  have hproj := card_filter_proj_eq (β := Fin k) (childEdge u hu) (childEdge_injective u hu)
    (fun x : Fin (k ^ 4) → Fin k =>
      (Finset.univ.filter fun c : Fin (k ^ 4) => x c = targetBucket k u hu).card < k ^ 2)
  have hproj_r : ((Finset.univ.filter fun b : E → Fin k => ¬ IsBadNode k b u hu).card : ℝ) *
        (Fintype.card (Fin (k ^ 4) → Fin k) : ℝ) =
      ((Finset.univ.filter fun x : Fin (k ^ 4) → Fin k =>
        (Finset.univ.filter fun c : Fin (k ^ 4) =>
          x c = targetBucket k u hu).card < k ^ 2).card : ℝ) *
        (Fintype.card (E → Fin k) : ℝ) := by
    have hfilt : (Finset.univ.filter fun b : E → Fin k => ¬ IsBadNode k b u hu) =
        (Finset.univ.filter fun b : E → Fin k =>
          (Finset.univ.filter fun c : Fin (k ^ 4) =>
            (b ∘ childEdge u hu) c = targetBucket k u hu).card < k ^ 2) := by
      ext b; simp [IsBadNode]
    rw [hfilt]
    exact_mod_cast hproj
  have hfail : ((Finset.univ.filter fun b : E → Fin k => ¬ IsBadNode k b u hu).card : ℝ) ≤
      Real.exp (-((k : ℝ) ^ 3 / 8)) * (Fintype.card (E → Fin k) : ℝ) := by
    have h1 := card_single_node_good_le hk (targetBucket k u hu)
    have h2 : ((Finset.univ.filter fun b : E → Fin k => ¬ IsBadNode k b u hu).card : ℝ) *
          (Fintype.card (Fin (k ^ 4) → Fin k) : ℝ) ≤
        (Real.exp (-((k : ℝ) ^ 3 / 8)) * (Fintype.card (E → Fin k) : ℝ)) *
          (Fintype.card (Fin (k ^ 4) → Fin k) : ℝ) := by
      rw [hproj_r]
      nlinarith
    exact le_of_mul_le_mul_right h2 hsing_pos
  have hcomp : ((Finset.univ.filter fun b : E → Fin k => IsBadNode k b u hu).card : ℝ) +
      ((Finset.univ.filter fun b : E → Fin k => ¬ IsBadNode k b u hu).card : ℝ) =
      (Fintype.card (E → Fin k) : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (fun b : E → Fin k => IsBadNode k b u hu)
  rw [le_div_iff₀ htot_pos]
  linarith

/-! ### Part 2: Bad subtrees and Lemma `lem:badsubtree` (`main.tex:414-430`) -/

/-- **Bad subtree** (`main.tex:414-418`): a rooted depth-preserving embedding
`φ : TreeNode (k ^ 2) k → TreeNode (k ^ 4) k` whose `k ^ 2` child edges at every internal node `u`
of height `h` all arrive during bucket `I_h` (`targetBucket k (φ u)`). -/
@[expose] def IsBadSubtree (k : ℕ) (b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k)
    (φ : TreeNode (k ^ 2) k → TreeNode (k ^ 4) k) : Prop :=
  φ (rootNode (k ^ 2) k) = rootNode (k ^ 4) k ∧
  (∀ u, (φ u).1.1 = u.1.1) ∧
  ∀ u (hu : u.1.1 < k), ∃ f : Fin (k ^ 2) ↪ Fin (k ^ 4), ∀ c : Fin (k ^ 2),
    ∃ hφu : (φ u).1.1 < k,
      φ (childNode u hu c) = childNode (φ u) hφu (f c) ∧
      b (childEdge (φ u) hφu (f c)) = targetBucket k (φ u) hφu

/-- Every bad subtree embedding `φ` is injective on `TreeNode (k ^ 2) k`. -/
theorem IsBadSubtree.injective {k : ℕ} {b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k}
    {φ : TreeNode (k ^ 2) k → TreeNode (k ^ 4) k} (hφ : IsBadSubtree k b φ) :
    Function.Injective φ := by
  have haux : ∀ j (u₁ u₂ : TreeNode (k ^ 2) k), u₁.1.1 = j → φ u₁ = φ u₂ → u₁ = u₂ := by
    intro j
    induction j with
    | zero =>
      intro ⟨⟨j₁, hj₁⟩, p₁⟩ ⟨⟨j₂, hj₂⟩, p₂⟩ h0 heq
      simp only at h0
      subst h0
      have hd2 : j₂ = 0 := by
        have := congrArg (fun x : TreeNode (k ^ 4) k => x.1.1) heq
        rw [hφ.2.1, hφ.2.1] at this
        simpa using this.symm
      subst hd2
      refine Sigma.ext (Fin.ext rfl) (heq_of_eq ?_)
      funext i; exact Fin.elim0 i
    | succ j ih =>
      intro u₁ u₂ hu₁ heq
      have hpos1 : 0 < u₁.1.1 := by omega
      have hu₂ : u₂.1.1 = j + 1 := by
        have := congrArg (fun x : TreeNode (k ^ 4) k => x.1.1) heq
        rw [hφ.2.1, hφ.2.1] at this
        omega
      have hpos2 : 0 < u₂.1.1 := by omega
      let p₁ := parentNode u₁ hpos1
      let p₂ := parentNode u₂ hpos2
      have hp₁_lt : p₁.1.1 < k := by rw [parentNode_depth]; omega
      have hp₂_lt : p₂.1.1 < k := by rw [parentNode_depth]; omega
      obtain ⟨f₁, hf₁⟩ := hφ.2.2 p₁ hp₁_lt
      obtain ⟨f₂, hf₂⟩ := hφ.2.2 p₂ hp₂_lt
      obtain ⟨hφp1, hch1, _⟩ := hf₁ (childIndex u₁ hpos1)
      obtain ⟨hφp2, hch2, _⟩ := hf₂ (childIndex u₂ hpos2)
      rw [childNode_parentNode] at hch1 hch2
      rw [hch1, hch2] at heq
      obtain ⟨hφp_eq, _⟩ := childNode_injective heq
      have hp_eq : p₁ = p₂ := ih p₁ p₂ (by rw [parentNode_depth]; omega) hφp_eq
      have hci_eq : childIndex u₁ hpos1 = childIndex u₂ hpos2 := by
        have hch2' : φ u₂ = childNode (φ p₁) hφp1 (f₁ (childIndex u₂ hpos2)) := by
          obtain ⟨hφp1', hch1', _⟩ := hf₁ (childIndex u₂ hpos2)
          have hcn : childNode p₁ hp₁_lt (childIndex u₂ hpos2) = u₂ := by
            have := childNode_parentNode u₂ hpos2
            simpa only [p₂, ← hp_eq] using this
          rw [hcn] at hch1'
          exact hch1'
        have heq' : childNode (φ p₁) hφp1 (f₁ (childIndex u₁ hpos1)) =
            childNode (φ p₁) hφp1 (f₁ (childIndex u₂ hpos2)) := by
          rw [← hch1, ← hch2', hch1, hch2, heq]
        exact f₁.injective (childNode_injective heq').2
      rw [← childNode_parentNode u₁ hpos1, ← childNode_parentNode u₂ hpos2]
      change childNode p₁ hp₁_lt (childIndex u₁ hpos1) = childNode p₂ hp₂_lt (childIndex u₂ hpos2)
      simp only [hp_eq, hci_eq]
  intro u₁ u₂ heq
  exact haux u₁.1.1 u₁ u₂ rfl heq

/-- Recursive height-`h` bad-subtree existence predicate rooted at node `u`. -/
private def HasBadSubtreeAt (k : ℕ) (b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k) :
    (h : ℕ) → (u : TreeNode (k ^ 4) k) → Prop
  | 0, _ => True
  | h + 1, u =>
    ∃ (hu : u.1.1 < k) (f : Fin (k ^ 2) ↪ Fin (k ^ 4)), ∀ c : Fin (k ^ 2),
      b (childEdge u hu (f c)) = targetBucket k u hu ∧
      HasBadSubtreeAt k b h (childNode u hu (f c))

/-- `HasBadSubtreeAt k b h u` depends only on buckets of child edges at depth `≥ u.1.1`. -/
private theorem hasBadSubtreeAt_congr {k : ℕ}
    {b₁ b₂ : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k}
    (h : ℕ) (u : TreeNode (k ^ 4) k)
    (hagree : ∀ (w : TreeNode (k ^ 4) k) (hw : w.1.1 < k) (c : Fin (k ^ 4)),
      u.1.1 ≤ w.1.1 → b₁ (childEdge w hw c) = b₂ (childEdge w hw c)) :
    HasBadSubtreeAt k b₁ h u ↔ HasBadSubtreeAt k b₂ h u := by
  induction h generalizing u with
  | zero => exact Iff.rfl
  | succ h ih =>
    unfold HasBadSubtreeAt
    constructor <;> rintro ⟨hu, f, hf⟩ <;> refine ⟨hu, f, fun c => ?_⟩
    · refine ⟨by rw [← hagree u hu (f c) le_rfl]; exact (hf c).1, ?_⟩
      exact (ih _ (fun w hw c' hle => hagree w hw c' (by rw [childNode_depth] at hle; omega))).mp
        (hf c).2
    · refine ⟨by rw [hagree u hu (f c) le_rfl]; exact (hf c).1, ?_⟩
      exact (ih _ (fun w hw c' hle => hagree w hw c' (by rw [childNode_depth] at hle; omega))).mpr
        (hf c).2

/-- Height-`h` failure-probability recursion: for every node `u` of height `h` (`k - u.1.1 = h`),
the fraction of bucket assignments `b` with `¬ HasBadSubtreeAt k b h u` is at most
`exp (-k^3 / 8) * ∑_{i < h} (k^2)^i`. -/
private theorem card_not_hasBadSubtreeAt_le {k : ℕ} (hk : 1 ≤ k) (h : ℕ)
    (u : TreeNode (k ^ 4) k) (hh : k - u.1.1 = h) :
    (Nat.card {b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k //
      ¬ HasBadSubtreeAt k b h u} : ℝ) ≤
      (Real.exp (-((k : ℝ) ^ 3 / 8)) * ∑ i ∈ Finset.range h, ((k ^ 2 : ℕ) : ℝ) ^ i) *
        (Nat.card ((completeTreeGraph (k ^ 4) k).edgeSet → Fin k) : ℝ) := by
  classical
  induction h generalizing u with
  | zero =>
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hempty : (Finset.univ.filter fun b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k =>
        ¬ HasBadSubtreeAt k b 0 u) = ∅ := by
      ext b; simp [HasBadSubtreeAt]
    rw [hempty, Finset.card_empty, Nat.cast_zero, Finset.range_zero, Finset.sum_empty, mul_zero,
      zero_mul]
  | succ h ih =>
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hu : u.1.1 < k := by omega
    have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let Srest : Finset (completeTreeGraph (k ^ 4) k).edgeSet :=
      Finset.univ.filter fun e => e ∉ Set.range (childEdge u hu)
    let split : ((completeTreeGraph (k ^ 4) k).edgeSet → Fin k) ≃
        (Fin (k ^ 4) → Fin k) × (Srest → Fin k) :=
      { toFun := fun b => (b ∘ childEdge u hu, fun e => b e.1)
        invFun := fun p e =>
          if hx : ∃ c, childEdge u hu c = e then p.1 hx.choose
          else p.2 ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hx⟩⟩
        left_inv := fun b => by
          funext e
          by_cases hx : ∃ c, childEdge u hu c = e
          · simp only [hx, ↓reduceDIte, Function.comp_apply, hx.choose_spec]
          · simp [hx]
        right_inv := fun ⟨b1, b2⟩ => by
          refine Prod.ext (funext fun c => ?_) (funext fun ⟨e, he⟩ => ?_)
          · have hex : ∃ c', childEdge u hu c' = childEdge u hu c := ⟨c, rfl⟩
            simp only [Function.comp_apply, hex, ↓reduceDIte]
            exact congrArg b1 (childEdge_injective u hu hex.choose_spec)
          · have hnex : ¬ ∃ c', childEdge u hu c' = e := (Finset.mem_filter.mp he).2
            simp [hnex] }
    have hcard_split : Fintype.card ((completeTreeGraph (k ^ 4) k).edgeSet → Fin k) =
        Fintype.card (Fin (k ^ 4) → Fin k) * Fintype.card (Srest → Fin k) := by
      rw [Fintype.card_congr split, Fintype.card_prod]
    have hnot_top : ∀ (w : TreeNode (k ^ 4) k) (hw : w.1.1 < k) (c : Fin (k ^ 4)),
        u.1.1 + 1 ≤ w.1.1 → childEdge w hw c ∉ Set.range (childEdge u hu) := by
      intro w hw c hle ⟨c', hc'⟩
      have hsym : s(u, childNode u hu c') = s(w, childNode w hw c) := by
        rw [← childEdge_val, ← childEdge_val]
        exact congrArg Subtype.val hc'
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have := congrArg (fun x : TreeNode (k ^ 4) k => x.1.1) h1
        omega
      · have hd1 := congrArg (fun x : TreeNode (k ^ 4) k => x.1.1) h1
        have hd2 := congrArg (fun x : TreeNode (k ^ 4) k => x.1.1) h2
        rw [childNode_depth] at hd1 hd2
        omega
    have hchild_indep : ∀ (c : Fin (k ^ 4)) (b1 b1' : Fin (k ^ 4) → Fin k) (b2 : Srest → Fin k),
        HasBadSubtreeAt k (split.symm (b1, b2)) h (childNode u hu c) ↔
          HasBadSubtreeAt k (split.symm (b1', b2)) h (childNode u hu c) := by
      intro c b1 b1' b2
      refine hasBadSubtreeAt_congr h (childNode u hu c) ?_
      intro w hw c' hle
      rw [childNode_depth] at hle
      have hnt : ¬ ∃ c₀, childEdge u hu c₀ = childEdge w hw c' := hnot_top w hw c' hle
      simp [split, hnt]
    have hchild_card : ∀ (c : Fin (k ^ 4)) (b1 : Fin (k ^ 4) → Fin k),
        ((Finset.univ.filter fun b2 : Srest → Fin k =>
          ¬ HasBadSubtreeAt k (split.symm (b1, b2)) h (childNode u hu c)).card : ℝ) ≤
        (Real.exp (-((k : ℝ) ^ 3 / 8)) * ∑ i ∈ Finset.range h, ((k ^ 2 : ℕ) : ℝ) ^ i) *
          (Fintype.card (Srest → Fin k) : ℝ) := by
      intro c b1
      have htot_eq : (Finset.univ.filter fun b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k =>
            ¬ HasBadSubtreeAt k b h (childNode u hu c)).card =
          Fintype.card (Fin (k ^ 4) → Fin k) * (Finset.univ.filter fun b2 : Srest → Fin k =>
            ¬ HasBadSubtreeAt k (split.symm (b1, b2)) h (childNode u hu c)).card := by
        rw [← Finset.card_univ (α := Fin (k ^ 4) → Fin k), ← Finset.card_product]
        refine Finset.card_bij (fun b _ => split b) ?_ ?_ ?_
        · intro b hb
          refine Finset.mem_product.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hb' := (Finset.mem_filter.mp hb).2
          rw [← split.symm_apply_apply b] at hb'
          exact fun hok => hb' ((hchild_indep c (split b).1 b1 (split b).2).mpr hok)
        · intro _ _ _ _ h; exact split.injective h
        · intro ⟨b1', b2⟩ hp
          have hfail := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
          refine ⟨split.symm (b1', b2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            split.apply_symm_apply _⟩
          exact fun hok => hfail ((hchild_indep c b1' b1 b2).mp hok)
      have hih := ih (childNode u hu c) (by rw [childNode_depth]; omega)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hih
      rw [htot_eq, hcard_split, Nat.cast_mul, Nat.cast_mul,
        mul_left_comm (Real.exp (-((k : ℝ) ^ 3 / 8)) * ∑ i ∈ Finset.range h, ((k ^ 2 : ℕ) : ℝ) ^ i)
          (Fintype.card (Fin (k ^ 4) → Fin k) : ℝ)] at hih
      have htop_pos : (0 : ℝ) < (Fintype.card (Fin (k ^ 4) → Fin k) : ℝ) := by
        exact_mod_cast (Fintype.card_pos (α := Fin (k ^ 4) → Fin k))
      exact le_of_mul_le_mul_left hih htop_pos
    have hfiber : ((Finset.univ.filter fun b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k =>
          ¬ HasBadSubtreeAt k b (h + 1) u).card : ℝ) =
        ∑ b1 : Fin (k ^ 4) → Fin k,
          ((Finset.univ.filter fun b2 : Srest → Fin k =>
            ¬ HasBadSubtreeAt k (split.symm (b1, b2)) (h + 1) u).card : ℝ) := by
      have hnat : (Finset.univ.filter fun b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k =>
            ¬ HasBadSubtreeAt k b (h + 1) u).card =
          ∑ b1 : Fin (k ^ 4) → Fin k,
            (Finset.univ.filter fun b2 : Srest → Fin k =>
              ¬ HasBadSubtreeAt k (split.symm (b1, b2)) (h + 1) u).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun b _ => ⟨(split b).1, (split b).2⟩) ?_ ?_ ?_
        · intro b hb
          refine Finset.mem_sigma.mpr
            ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simpa only [Prod.mk.eta, split.symm_apply_apply] using (Finset.mem_filter.mp hb).2
        · intro b₁ _ b₂ _ hEq
          have hs := Sigma.ext_iff.mp hEq
          exact split.injective (Prod.ext hs.1 (eq_of_heq hs.2))
        · intro ⟨b1, b2⟩ hs
          have hfail := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
          refine ⟨split.symm (b1, b2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩, ?_⟩
          exact Sigma.ext (congrArg Prod.fst (split.apply_symm_apply (b1, b2)))
            (heq_of_eq (congrArg Prod.snd (split.apply_symm_apply (b1, b2))))
      exact_mod_cast hnat
    let t := targetBucket k u hu
    let ρ : ℝ := Real.exp (-((k : ℝ) ^ 3 / 8))
    let qh : ℝ := ρ * ∑ i ∈ Finset.range h, ((k ^ 2 : ℕ) : ℝ) ^ i
    have hfiber_le : ∀ b1 : Fin (k ^ 4) → Fin k,
        ((Finset.univ.filter fun b2 : Srest → Fin k =>
          ¬ HasBadSubtreeAt k (split.symm (b1, b2)) (h + 1) u).card : ℝ) ≤
        ((if (Finset.univ.filter fun c : Fin (k ^ 4) => b1 c = t).card < k ^ 2
            then (1 : ℝ) else 0) + ((k ^ 2 : ℕ) : ℝ) * qh) *
          (Fintype.card (Srest → Fin k) : ℝ) := by
      intro b1
      by_cases hlt : (Finset.univ.filter fun c : Fin (k ^ 4) => b1 c = t).card < k ^ 2
      · rw [ite_eq_left hlt]
        have hle1 : ((Finset.univ.filter fun b2 : Srest → Fin k =>
            ¬ HasBadSubtreeAt k (split.symm (b1, b2)) (h + 1) u).card : ℝ) ≤
            (Fintype.card (Srest → Fin k) : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        have hqh_nn : 0 ≤ ((k ^ 2 : ℕ) : ℝ) * qh := by
          dsimp only [qh, ρ]
          positivity
        have hrest_nn : (0 : ℝ) ≤ (Fintype.card (Srest → Fin k) : ℝ) := Nat.cast_nonneg _
        calc _ ≤ 1 * (Fintype.card (Srest → Fin k) : ℝ) := by rw [one_mul]; exact hle1
          _ ≤ (1 + ((k ^ 2 : ℕ) : ℝ) * qh) * (Fintype.card (Srest → Fin k) : ℝ) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hqh_nn) hrest_nn
      · rw [ite_eq_right hlt, zero_add]
        have hge : k ^ 2 ≤ (Finset.univ.filter fun c : Fin (k ^ 4) => b1 c = t).card :=
          not_lt.mp hlt
        let goodSet := Finset.univ.filter fun c : Fin (k ^ 4) => b1 c = t
        let f : Fin (k ^ 2) ↪ Fin (k ^ 4) :=
          (Fin.castLEEmb hge).trans (goodSet.orderEmbOfFin rfl).toEmbedding
        have hf_good : ∀ j : Fin (k ^ 2), b1 (f j) = t := fun j =>
          (Finset.mem_filter.mp
            (goodSet.orderEmbOfFin_mem rfl ⟨j.1, Nat.lt_of_lt_of_le j.2 hge⟩)).2
        have hsub : (Finset.univ.filter fun b2 : Srest → Fin k =>
              ¬ HasBadSubtreeAt k (split.symm (b1, b2)) (h + 1) u) ⊆
            Finset.univ.biUnion (fun j : Fin (k ^ 2) =>
              Finset.univ.filter fun b2 : Srest → Fin k =>
                ¬ HasBadSubtreeAt k (split.symm (b1, b2)) h (childNode u hu (f j))) := by
          intro b2 hb2
          have hfail := (Finset.mem_filter.mp hb2).2
          rw [Finset.mem_biUnion]
          by_contra hnone
          push Not at hnone
          apply hfail
          refine ⟨hu, f, fun j => ⟨?_, ?_⟩⟩
          · have htop_eq : split.symm (b1, b2) (childEdge u hu (f j)) = b1 (f j) :=
              congrFun (congrArg Prod.fst (split.apply_symm_apply (b1, b2))) (f j)
            exact htop_eq.trans (hf_good j)
          · have hj := hnone j (Finset.mem_univ j)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
            exact hj
        have hcard_le : ((Finset.univ.filter fun b2 : Srest → Fin k =>
              ¬ HasBadSubtreeAt k (split.symm (b1, b2)) (h + 1) u).card : ℝ) ≤
            ∑ j : Fin (k ^ 2), ((Finset.univ.filter fun b2 : Srest → Fin k =>
              ¬ HasBadSubtreeAt k (split.symm (b1, b2)) h (childNode u hu (f j))).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        calc _ ≤ ∑ j : Fin (k ^ 2), (qh * (Fintype.card (Srest → Fin k) : ℝ)) :=
              hcard_le.trans (Finset.sum_le_sum fun j _ => hchild_card (f j) b1)
          _ = ((k ^ 2 : ℕ) : ℝ) * qh * (Fintype.card (Srest → Fin k) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have hsum_all := Finset.sum_le_sum fun b1 (_ : b1 ∈ Finset.univ) => hfiber_le b1
    rw [← hfiber, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hsum_all
    have hsing := card_single_node_good_le hk t
    have hstep_sum : ρ + ((k ^ 2 : ℕ) : ℝ) * qh =
        ρ * ∑ i ∈ Finset.range (h + 1), ((k ^ 2 : ℕ) : ℝ) ^ i := by
      dsimp only [qh]
      rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one, ← mul_assoc,
        mul_comm ((k ^ 2 : ℕ) : ℝ) ρ, mul_assoc, Finset.mul_sum]
      have hpow : ∑ x ∈ Finset.range h, ((k ^ 2 : ℕ) : ℝ) * ((k ^ 2 : ℕ) : ℝ) ^ x =
          ∑ x ∈ Finset.range h, ((k ^ 2 : ℕ) : ℝ) ^ (x + 1) := by
        refine Finset.sum_congr rfl fun x _ => (pow_succ' _ _).symm
      rw [hpow, add_comm]
    rw [hcard_split, Nat.cast_mul]
    have hrest_nn : (0 : ℝ) ≤ (Fintype.card (Srest → Fin k) : ℝ) := Nat.cast_nonneg _
    have hcomb : (((Finset.univ.filter fun x : Fin (k ^ 4) → Fin k =>
          (Finset.univ.filter fun c : Fin (k ^ 4) => x c = t).card < k ^ 2).card : ℝ) +
        (Fintype.card (Fin (k ^ 4) → Fin k) : ℝ) * (((k ^ 2 : ℕ) : ℝ) * qh)) ≤
        (ρ + ((k ^ 2 : ℕ) : ℝ) * qh) * (Fintype.card (Fin (k ^ 4) → Fin k) : ℝ) := by
      rw [add_mul, mul_comm (((k ^ 2 : ℕ) : ℝ) * qh)]
      exact add_le_add hsing le_rfl
    rw [hstep_sum] at hcomb
    calc _ ≤ _ := hsum_all
      _ ≤ ((ρ * ∑ i ∈ Finset.range (h + 1), ((k ^ 2 : ℕ) : ℝ) ^ i) *
            (Fintype.card (Fin (k ^ 4) → Fin k) : ℝ)) * (Fintype.card (Srest → Fin k) : ℝ) :=
          mul_le_mul_of_nonneg_right hcomb hrest_nn
      _ = _ := mul_assoc _ _ _

/-- Recursively build the bad subtree embedding node-by-node by depth `j ≤ k`. -/
private noncomputable def buildBadNode (k : ℕ)
    (b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k)
    (hroot : HasBadSubtreeAt k b k (rootNode (k ^ 4) k)) :
    (j : ℕ) → (u : TreeNode (k ^ 2) k) → u.1.1 = j →
      {w : TreeNode (k ^ 4) k // w.1.1 = j ∧ HasBadSubtreeAt k b (k - j) w}
  | 0, _, _ => ⟨rootNode (k ^ 4) k, rootNode_depth _ _, hroot⟩
  | j + 1, u, hju => by
    classical
    have hpos : 0 < u.1.1 := by omega
    have hpar_d : (parentNode u hpos).1.1 = j := by rw [parentNode_depth]; omega
    let prev := buildBadNode k b hroot j (parentNode u hpos) hpar_d
    have hj_lt : j < k := by have := u.1.2; omega
    have hsub : k - j = (k - (j + 1)) + 1 := by omega
    have hprev_succ : HasBadSubtreeAt k b ((k - (j + 1)) + 1) prev.1 := hsub ▸ prev.2.2
    have hhu : prev.1.1.1 < k := hprev_succ.choose
    let f : Fin (k ^ 2) ↪ Fin (k ^ 4) := hprev_succ.choose_spec.choose
    have hf := hprev_succ.choose_spec.choose_spec (childIndex u hpos)
    exact ⟨childNode prev.1 hhu (f (childIndex u hpos)), by rw [childNode_depth, prev.2.1], hf.2⟩

/-- Depth-index proof irrelevance for `buildBadNode`. -/
private theorem buildBadNode_irrel {k : ℕ} {b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k}
    (hroot : HasBadSubtreeAt k b k (rootNode (k ^ 4) k))
    {j₁ j₂ : ℕ} (h : j₁ = j₂) (u : TreeNode (k ^ 2) k) (h1 : u.1.1 = j₁) (h2 : u.1.1 = j₂) :
    (buildBadNode k b hroot j₁ u h1).1 = (buildBadNode k b hroot j₂ u h2).1 := by
  subst h; rfl

/-- Extract an explicit bad-subtree embedding `φ` from `HasBadSubtreeAt` at the root. -/
private theorem exists_isBadSubtree_of_hasBadSubtreeAt {k : ℕ}
    {b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k}
    (hroot : HasBadSubtreeAt k b k (rootNode (k ^ 4) k)) :
    ∃ φ : TreeNode (k ^ 2) k → TreeNode (k ^ 4) k, IsBadSubtree k b φ := by
  classical
  let φ : TreeNode (k ^ 2) k → TreeNode (k ^ 4) k :=
    fun u => (buildBadNode k b hroot u.1.1 u rfl).1
  refine ⟨φ, ?_, fun u => (buildBadNode k b hroot u.1.1 u rfl).2.1, ?_⟩
  · exact buildBadNode_irrel hroot (rootNode_depth _ _) (rootNode (k ^ 2) k) rfl
      (rootNode_depth _ _)
  · intro u hu
    let prev := buildBadNode k b hroot u.1.1 u rfl
    have hsub : k - u.1.1 = (k - (u.1.1 + 1)) + 1 := by omega
    have hprev_succ : HasBadSubtreeAt k b ((k - (u.1.1 + 1)) + 1) prev.1 := hsub ▸ prev.2.2
    have hhu : prev.1.1.1 < k := hprev_succ.choose
    let f : Fin (k ^ 2) ↪ Fin (k ^ 4) := hprev_succ.choose_spec.choose
    refine ⟨f, fun c => ⟨hhu, ?_, (hprev_succ.choose_spec.choose_spec c).1⟩⟩
    change (buildBadNode k b hroot (childNode u hu c).1.1 (childNode u hu c) rfl).1 =
      childNode prev.1 hhu (f c)
    rw [buildBadNode_irrel hroot (childNode_depth u hu c) (childNode u hu c) rfl
      (childNode_depth u hu c)]
    dsimp only [buildBadNode]
    have hp : parentNode (childNode u hu c) (by rw [childNode_depth]; exact Nat.succ_pos _) = u :=
      parentNode_childNode u hu c
    have hci : childIndex (childNode u hu c) (by rw [childNode_depth]; exact Nat.succ_pos _) = c :=
      childIndex_childNode u hu c
    simp only [hp, hci]
    rfl

/-- **Lemma `lem:badsubtree`** (`main.tex:420-430`): for every `k ≥ 1`, a bad `k ^ 2`-ary subtree
exists with probability at least `1 - 2 * k ^ (2 * k) / exp (k ^ 3 / 8)`. -/
theorem prob_exists_badSubtree_ge {k : ℕ} (hk : 1 ≤ k) :
    1 - 2 * (k : ℝ) ^ (2 * k) / Real.exp ((k : ℝ) ^ 3 / 8) ≤
      (Nat.card {b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k //
        ∃ φ : TreeNode (k ^ 2) k → TreeNode (k ^ 4) k, IsBadSubtree k b φ} : ℝ) /
        (Nat.card ((completeTreeGraph (k ^ 4) k).edgeSet → Fin k) : ℝ) := by
  classical
  let _ : DecidablePred (fun b : (completeTreeGraph (k ^ 4) k).edgeSet → Fin k =>
      ∃ φ : TreeNode (k ^ 2) k → TreeNode (k ^ 4) k, IsBadSubtree k b φ) :=
    fun _ => Classical.propDecidable _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let E := (completeTreeGraph (k ^ 4) k).edgeSet
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have htot_pos : (0 : ℝ) < (Fintype.card (E → Fin k) : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := E → Fin k))
  have hbound := card_not_hasBadSubtreeAt_le hk k (rootNode (k ^ 4) k)
    (by rw [rootNode_depth]; omega)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype] at hbound
  have hsub : (Finset.univ.filter fun b : E → Fin k =>
        ¬ ∃ φ : TreeNode (k ^ 2) k → TreeNode (k ^ 4) k, IsBadSubtree k b φ) ⊆
      (Finset.univ.filter fun b : E → Fin k =>
        ¬ HasBadSubtreeAt k b k (rootNode (k ^ 4) k)) := by
    intro b hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hroot =>
      (Finset.mem_filter.mp hb).2 (exists_isBadSubtree_of_hasBadSubtreeAt hroot)⟩
  have hcard_le : ((Finset.univ.filter fun b : E → Fin k =>
        ¬ ∃ φ, IsBadSubtree k b φ).card : ℝ) ≤
      (Real.exp (-((k : ℝ) ^ 3 / 8)) * ∑ i ∈ Finset.range k, ((k ^ 2 : ℕ) : ℝ) ^ i) *
        (Fintype.card (E → Fin k) : ℝ) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hbound
  have hsum_le : ∑ i ∈ Finset.range k, ((k ^ 2 : ℕ) : ℝ) ^ i ≤ 2 * (k : ℝ) ^ (2 * k) := by
    rcases Nat.eq_or_lt_of_le hk with rfl | hk2
    · norm_num
    · have hk2_sq : 2 ≤ k ^ 2 := by nlinarith
      have hgeom : (k ^ 2 - 1) * ∑ i ∈ Finset.range k, (k ^ 2) ^ i ≤ (k ^ 2) ^ k := by
        have haux : ∀ m, (k ^ 2 - 1) * ∑ i ∈ Finset.range m, (k ^ 2) ^ i ≤ (k ^ 2) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, mul_add]
            have h1 : (k ^ 2 - 1) * (k ^ 2) ^ m + (k ^ 2) ^ m = (k ^ 2) ^ (m + 1) := by
              have : k ^ 2 = (k ^ 2 - 1) + 1 := by omega
              calc (k ^ 2 - 1) * (k ^ 2) ^ m + (k ^ 2) ^ m
                  = ((k ^ 2 - 1) + 1) * (k ^ 2) ^ m := by ring
                _ = k ^ 2 * (k ^ 2) ^ m := by rw [← this]
                _ = (k ^ 2) ^ (m + 1) := (pow_succ' _ _).symm
            omega
        exact haux k
      have hnat : ∑ i ∈ Finset.range k, (k ^ 2) ^ i ≤ 2 * (k ^ 2) ^ k := by
        calc ∑ i ∈ Finset.range k, (k ^ 2) ^ i
            ≤ (k ^ 2 - 1) * ∑ i ∈ Finset.range k, (k ^ 2) ^ i :=
              Nat.le_mul_of_pos_left _ (by omega)
          _ ≤ (k ^ 2) ^ k := hgeom
          _ ≤ 2 * (k ^ 2) ^ k := by omega
      have hcast : (∑ i ∈ Finset.range k, ((k ^ 2 : ℕ) : ℝ) ^ i) ≤
          2 * (((k ^ 2) ^ k : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hpow : (((k ^ 2) ^ k : ℕ) : ℝ) = (k : ℝ) ^ (2 * k) := by
        push_cast; rw [← pow_mul]
      rw [hpow] at hcast
      exact hcast
  have hcomp : ((Finset.univ.filter fun b : E → Fin k =>
        ∃ φ, IsBadSubtree k b φ).card : ℝ) +
      ((Finset.univ.filter fun b : E → Fin k =>
        ¬ ∃ φ, IsBadSubtree k b φ).card : ℝ) = (Fintype.card (E → Fin k) : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (fun b : E → Fin k => ∃ φ, IsBadSubtree k b φ)
  have hdiv_eq : Real.exp (-((k : ℝ) ^ 3 / 8)) * (2 * (k : ℝ) ^ (2 * k)) =
      2 * (k : ℝ) ^ (2 * k) / Real.exp ((k : ℝ) ^ 3 / 8) := by
    rw [Real.exp_neg, mul_comm, ← div_eq_mul_inv]
  rw [le_div_iff₀ htot_pos]
  have hfail2 : ((Finset.univ.filter fun b : E → Fin k =>
        ¬ ∃ φ, IsBadSubtree k b φ).card : ℝ) ≤
      (2 * (k : ℝ) ^ (2 * k) / Real.exp ((k : ℝ) ^ 3 / 8)) * (Fintype.card (E → Fin k) : ℝ) := by
    rw [← hdiv_eq]
    exact hcard_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le) htot_pos.le)
  linarith

end Papers.arxiv_2405_07949
