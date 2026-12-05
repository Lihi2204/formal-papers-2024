module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alberici, Pierluigi Contucci,
   Emanuele Mingione, Filippo Zimmaro, "Ferromagnetic Ising Model on multiregular random
   graphs", arXiv:2403.14307 (v1), https://arxiv.org/abs/2403.14307v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2403_14307.FixedPoints
public import Papers.arxiv_2403_14307.KRegularTrees

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Non-Backtracking `*walks`, Class Reachability, and Matrix Irreducibility

Combinatorial analysis of non-backtracking `*walks` on the multiregular class graph
(`arXiv:2403.14307v1`, `Draft2.tex` Section 3.4 and Appendix A): one-step `*walk` transitions
and their equivalence with positivity of the non-backtracking matrices, the path–tree class
equivalence between `*walks` and finite $\mathbf{k}$-regular trees/subtrees, class reachability
from every directed class edge when all total degrees are at least $2$, necessity of the
degree-$2$ condition when $n \ge 2$, uniqueness of the nonnegative belief-propagation fixed point
when at least one external field is strictly positive, and irreducibility of the unweighted and
weighted non-backtracking matrices for non-simply-cyclic class graphs.

## Main declarations
- Non-backtracking `*walks` and reachability: `IsStarStep`, `isStarStep_def`,
  `isStarStep_iff_unweighted_pos`, `isStarStep_iff_nonBacktracking_pos`, `starStep_exists_out`,
  `not_isStarStep_of_classDeg_eq_one`, `exists_pow_unweighted_pos_iff_reflTransGen`,
  `exists_starWalk_to_class`, `exists_pow_unweighted_pos_to_class`,
  `starWalk_classes_eq_singleton_of_classDeg_eq_one`, `forall_exists_starWalk_to_class_iff`.
- Path–tree class equivalence and tree reachability: `exists_subtreeVert_cls_iff_starWalk`,
  `exists_rootTreeVert_cls_iff_starWalk`, `exists_subtreeVert_of_class`,
  `exists_rootTreeVert_of_class`, `forall_exists_subtreeVert_of_class_iff`.
- Nonnegative fields with one positive field: `bpStep_gt_field_of_starStep`,
  `bp_unique_nonneg_of_nonneg_one_pos`.
- Non-backtracking matrix irreducibility: `starWalk_transGen_all`,
  `unweightedNonBacktrackingMatrix_isIrreducible`, `nonBacktrackingMatrix_isIrreducible`.

## Source correspondence (`Draft2.tex`, `arXiv:2403.14307v1`)
- `\label{lemma topology h null}` and `\label{eq:path-tree equivalence}` (L1007–1009, L1526–1589):
  `IsStarStep`, `exists_starWalk_to_class`, `exists_pow_unweighted_pos_to_class`,
  `exists_subtreeVert_cls_iff_starWalk`, `exists_rootTreeVert_cls_iff_starWalk`,
  `exists_subtreeVert_of_class`, `exists_rootTreeVert_of_class`.
- Remark on necessity of $k_1, \dots, k_n \ge 2$ (L1591–1593):
  `not_isStarStep_of_classDeg_eq_one`, `starWalk_classes_eq_singleton_of_classDeg_eq_one`,
  `forall_exists_starWalk_to_class_iff`, `forall_exists_subtreeVert_of_class_iff`.
- `\label{corollary_final_allnonnegative_fields_one_positive}` (L1000–1013):
  `bp_unique_nonneg_of_nonneg_one_pos`.
- `\label{lemma: irreducibility of M}` (L1033–1036, L1596–1638): `starWalk_transGen_all`,
  `unweightedNonBacktrackingMatrix_isIrreducible`, `nonBacktrackingMatrix_isIrreducible`.
-/

public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix Set
open scoped Topology

/-! ### 1. Non-Backtracking `*walks` and Class Reachability -/

section StarWalks

/-- One-step non-backtracking `*walk` transition on directed class edges: from $(a, b)$ to $(c, d)$
with $a = d$ and either $b \ne c$ or $k_{ac} \ge 2$. -/
def IsStarStep {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (e₁ e₂ : EdgeIdx k) : Prop :=
  e₁.1.1 = e₂.1.2 ∧ (e₁.1.2 ≠ e₂.1.1 ∨ 2 ≤ k e₁.1.1 e₂.1.1)

/-- Definitional unfolding lemma for `IsStarStep`. -/
theorem isStarStep_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) (e₁ e₂ : EdgeIdx k) :
    IsStarStep k e₁ e₂ = (e₁.1.1 = e₂.1.2 ∧ (e₁.1.2 ≠ e₂.1.1 ∨ 2 ≤ k e₁.1.1 e₂.1.1)) := by
  unfold IsStarStep; rfl

section StarStepAPI
variable {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}

/-- Under symmetric support of $\mathbf{k}$, `IsStarStep k e₁ e₂` holds if and only if the
$(e_1, e_2)$ entry of the unweighted non-backtracking matrix $\bar{\boldsymbol{M}}$ is positive. -/
theorem isStarStep_iff_unweighted_pos (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0) (e₁ e₂ : EdgeIdx k) :
    IsStarStep k e₁ e₂ ↔ 0 < unweightedNonBacktrackingMatrix k e₁ e₂ := by
  rw [isStarStep_def, unweightedNonBacktrackingMatrix_def]
  constructor
  · rintro ⟨heq, hcond⟩
    rw [ite_eq_left heq, Nat.cast_pos]
    have hpos : 1 ≤ k e₁.1.1 e₂.1.1 :=
      Nat.pos_of_ne_zero ((hsym _ _).mpr (heq.symm ▸ e₂.2))
    by_cases hbc : e₁.1.2 = e₂.1.1
    · rw [ite_eq_left hbc]
      rcases hcond with hne | h2
      · exact absurd hbc hne
      · omega
    · rw [ite_eq_right hbc]; omega
  · intro hpos
    by_cases heq : e₁.1.1 = e₂.1.2
    · rw [ite_eq_left heq, Nat.cast_pos] at hpos
      refine ⟨heq, ?_⟩
      by_cases hbc : e₁.1.2 = e₂.1.1
      · rw [ite_eq_left hbc] at hpos; exact Or.inr (by omega)
      · exact Or.inl hbc
    · rw [ite_eq_right heq] at hpos; exact absurd hpos (lt_irrefl 0)

/-- Under symmetric support of $\mathbf{k}$ and ferromagnetic couplings $\boldsymbol{\beta}$,
`IsStarStep k e₁ e₂` holds if and only if the $(e_1, e_2)$ entry of $\boldsymbol{M}$ is positive.
-/
theorem isStarStep_iff_nonBacktracking_pos (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : IsFerromagneticCoupling k β) (e₁ e₂ : EdgeIdx k) :
    IsStarStep k e₁ e₂ ↔ 0 < nonBacktrackingMatrix k β e₁ e₂ := by
  rw [isStarStep_iff_unweighted_pos hsym, unweightedNonBacktrackingMatrix_def,
    nonBacktrackingMatrix_def]
  by_cases heq : e₁.1.1 = e₂.1.2
  · rw [ite_eq_left heq, ite_eq_left heq]
    have hke : k e₁.1.1 e₂.1.1 ≠ 0 := (hsym _ _).mpr (heq.symm ▸ e₂.2)
    have htanh : 0 < Real.tanh (β e₁.1.1 e₂.1.1) := by
      simpa using Real.tanh_strictMono (hβ.pos_of_ne_zero hke)
    exact ⟨fun h ↦ mul_pos htanh h, fun h ↦ pos_of_mul_pos_right h htanh.le⟩
  · simp [heq]

/-- Every directed class edge $(a, b)$ with $k_a \ge 2$ admits at least one outgoing `*walk` step.
-/
theorem starStep_exists_out (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0) (e : EdgeIdx k)
    (hdeg : 2 ≤ classDeg k e.1.1) : ∃ e' : EdgeIdx k, IsStarStep k e e' := by
  have hex : ∃ c : Fin n, 0 < k e.1.1 c - (if e.1.2 = c then 1 else 0) := by
    by_contra hnone; push Not at hnone
    have hsum : classDeg k e.1.1 ≤ 1 := by
      rw [classDeg_def]
      calc ∑ c : Fin n, k e.1.1 c
          ≤ ∑ c : Fin n, (if e.1.2 = c then 1 else 0) := Finset.sum_le_sum fun c _ ↦
            Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero (hnone c))
        _ = 1 := by simp
    omega
  obtain ⟨c, hc_pos⟩ := hex
  have hke : k e.1.1 c ≠ 0 := fun h0 ↦ by simp [h0] at hc_pos
  have hkc : k c e.1.1 ≠ 0 := (hsym _ _).mp hke
  refine ⟨⟨(c, e.1.1), hkc⟩, ?_⟩
  rw [isStarStep_def]; refine ⟨rfl, ?_⟩
  by_cases hbc : e.1.2 = c
  · rw [ite_eq_left hbc] at hc_pos; exact Or.inr (show 2 ≤ k e.1.1 c by omega)
  · exact Or.inl hbc

/-- Under symmetric support of $\mathbf{k}$, if class $a$ has total degree $k_a = 1$, then no
`*walk` step can leave $(a, b)$. -/
theorem not_isStarStep_of_classDeg_eq_one (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0)
    {e : EdgeIdx k} (hd : classDeg k e.1.1 = 1) (e' : EdgeIdx k) : ¬ IsStarStep k e e' := by
  rw [isStarStep_def]
  rintro ⟨heq, hcond⟩
  have hsum : ∑ c : Fin n, k e.1.1 c = 1 := by rwa [← classDeg_def]
  have hpos1 : 1 ≤ k e.1.1 e.1.2 := Nat.pos_of_ne_zero e.2
  have hpos2 : 1 ≤ k e.1.1 e'.1.1 :=
    Nat.pos_of_ne_zero ((hsym _ _).mpr (heq.symm ▸ e'.2))
  by_cases hbc : e.1.2 = e'.1.1
  · rcases hcond with hne | h2
    · exact hne hbc
    · have hle : k e.1.1 e'.1.1 ≤ 1 :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e'.1.1)).trans_eq hsum
      omega
  · have hpair : k e.1.1 e.1.2 + k e.1.1 e'.1.1 ≤ 1 :=
      calc k e.1.1 e.1.2 + k e.1.1 e'.1.1
          = ∑ c ∈ ({e.1.2, e'.1.1} : Finset (Fin n)), k e.1.1 c := (Finset.sum_pair hbc).symm
        _ ≤ ∑ c : Fin n, k e.1.1 c :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
        _ = 1 := hsum
    omega

private lemma exists_pow_pos_iff_reflTransGen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {R : ι → ι → Prop} (hA : ∀ i j, 0 ≤ A i j)
    (hR : ∀ i j, R i j ↔ 0 < A i j) (i j : ι) :
    Relation.ReflTransGen R i j ↔ ∃ s : ℕ, 0 < (A ^ s) i j := by
  let _ : Quiver ι := A.toQuiver
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨⟨p, hp⟩⟩ := (Matrix.pow_apply_pos_iff_nonempty_path hA s i b).mp hs
      refine ⟨s + 1, (Matrix.pow_apply_pos_iff_nonempty_path hA (s + 1) i c).mpr ?_⟩
      exact ⟨⟨p.cons (PLift.up ((hR b c).mp hbc)), by simp [hp]⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨⟨p, hp⟩⟩ := (Matrix.pow_apply_pos_iff_nonempty_path hA s i j).mp hs
    clear hp hs s
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | @cons b c _ step ih => exact ih.tail ((hR b c).mpr step.down)

/-- Reachability by a `*walk` is equivalent to positivity of some power of
`unweightedNonBacktrackingMatrix k`. -/
theorem exists_pow_unweighted_pos_iff_reflTransGen (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0)
    (e₁ e₂ : EdgeIdx k) :
    Relation.ReflTransGen (IsStarStep k) e₁ e₂ ↔
      ∃ s : ℕ, 0 < (unweightedNonBacktrackingMatrix k ^ s) e₁ e₂ :=
  exists_pow_pos_iff_reflTransGen (unweightedNonBacktrackingMatrix_nonneg k)
    (isStarStep_iff_unweighted_pos hsym) e₁ e₂

/-- Underlying loopless undirected class graph: $x \sim y$ iff $x \ne y$ and $k_{xy} \ne 0$. -/
private def classSimpleGraph (k : Matrix (Fin n) (Fin n) ℕ)
    (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ k x y ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (hsym _ _).mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma classSimpleGraph_reachable (hk : (k.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0) (u v : Fin n) :
    (classSimpleGraph k hsym).Reachable u v := by
  let _ : Quiver (Fin n) := (k.map (Nat.cast : ℕ → ℝ)).toQuiver
  obtain ⟨p, hp⟩ := hk.connected u v
  clear hp hk
  induction p with
  | nil => exact SimpleGraph.Reachable.refl u
  | @cons x y _ step ih =>
    by_cases hxy : x = y
    · subst hxy; exact ih
    · have hknz : k x y ≠ 0 := (Nat.cast_pos.mp (step.down : (0 : ℝ) < (k x y : ℝ))).ne'
      exact ih.trans (SimpleGraph.Adj.reachable ⟨hxy, hknz⟩)

private lemma starWalk_of_isPath_nonnil (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0)
    {u v : Fin n} (p : (classSimpleGraph k hsym).Walk u v) (hp : p.IsPath) (hnn : ¬ p.Nil)
    (e : EdgeIdx k) (he : e.1.1 = u)
    (hfirst : ∀ w (h : (classSimpleGraph k hsym).Adj u w)
      (q : (classSimpleGraph k hsym).Walk w v), p = SimpleGraph.Walk.cons h q →
      w ≠ e.1.2 ∨ 2 ≤ k u w) :
    ∃ e' : EdgeIdx k, e'.1.1 = v ∧ e'.1.2 ∈ p.support ∧ e'.1.2 ≠ v ∧
      Relation.ReflTransGen (IsStarStep k) e e' := by
  induction p generalizing e with
  | nil => exact absurd SimpleGraph.Walk.Nil.nil hnn
  | @cons x w y hadj q ih =>
    have hwx : k w x ≠ 0 := (hsym _ _).mp hadj.2
    let e₁ : EdgeIdx k := ⟨(w, x), hwx⟩
    have hstep : IsStarStep k e e₁ := by
      rw [isStarStep_def]
      refine ⟨he, ?_⟩
      rcases hfirst w hadj q rfl with hne | h2
      · exact Or.inl hne.symm
      · exact Or.inr (he ▸ h2)
    cases q with
    | nil =>
      refine ⟨e₁, rfl, by simp [e₁], hadj.1, Relation.ReflTransGen.single hstep⟩
    | cons hadj' q' =>
      have hcons := (SimpleGraph.Walk.cons_isPath_iff hadj _).mp hp
      have hxnot : x ∉ (SimpleGraph.Walk.cons hadj' q').support := hcons.2
      obtain ⟨e', he1, he2_mem, he2_ne, hwalk⟩ := ih hcons.1
        (by simp) e₁ rfl fun z' h' q'' hqeq ↦ Or.inl fun heq ↦ by
          have hz_mem : z' ∈ (SimpleGraph.Walk.cons hadj' q').support := by
            rw [hqeq]; simp
          change z' = x at heq
          exact hxnot (heq ▸ hz_mem)
      exact ⟨e', he1, List.mem_cons_of_mem x he2_mem, he2_ne,
        Relation.ReflTransGen.head hstep hwalk⟩

private lemma starWalk_of_isPath (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0)
    {u v : Fin n} (p : (classSimpleGraph k hsym).Walk u v) (hp : p.IsPath)
    (e : EdgeIdx k) (he : e.1.1 = u)
    (hfirst : ∀ w (h : (classSimpleGraph k hsym).Adj u w)
      (q : (classSimpleGraph k hsym).Walk w v), p = SimpleGraph.Walk.cons h q →
      w ≠ e.1.2 ∨ 2 ≤ k u w) :
    ∃ e' : EdgeIdx k, e'.1.1 = v ∧ Relation.ReflTransGen (IsStarStep k) e e' := by
  cases p with
  | nil => exact ⟨e, he, Relation.ReflTransGen.refl⟩
  | cons hadj q =>
    obtain ⟨e', he1, _, _, hwalk⟩ :=
      starWalk_of_isPath_nonnil hsym (SimpleGraph.Walk.cons hadj q) hp (by simp) e he hfirst
    exact ⟨e', he1, hwalk⟩

private lemma walk_lift_deleteEdge {V : Type*} {G : SimpleGraph V} {s : Set (Sym2 V)}
    {u v : V} (p : (G.deleteEdges s).Walk u v) :
    ∃ p' : G.Walk u v, p'.support = p.support ∧ p'.length = p.length :=
  ⟨p.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le s)), by simp, by simp⟩

private lemma walk_cons_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) :
    ∃ (w : V) (h : G.Adj u w) (q : G.Walk w v), p = SimpleGraph.Walk.cons h q := by
  cases p with
  | nil => exact absurd rfl hne
  | cons h q => exact ⟨_, h, q, rfl⟩

private lemma walk_support_head? {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : p.support.head? = some u := by
  cases p <;> rfl

private lemma exists_return_turn (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0)
    (hdeg : ∀ a : Fin n, 2 ≤ classDeg k a) {a b : Fin n} (hab_ne : a ≠ b) (hkab : k a b = 1)
    (hno : ¬ ((classSimpleGraph k hsym).deleteEdges {s(a, b)}).Reachable a b) :
    ∃ e_back : EdgeIdx k, e_back.1.1 = a ∧ e_back.1.2 ≠ b ∧
      Relation.ReflTransGen (IsStarStep k) ⟨(a, b), hkab ▸ one_ne_zero⟩ e_back := by
  classical
  let U := classSimpleGraph k hsym
  let U' := U.deleteEdges {s(a, b)}
  let e₀ : EdgeIdx k := ⟨(a, b), hkab ▸ one_ne_zero⟩
  have hb_not_reach : ∀ {x : Fin n}, U'.Reachable a x → x ≠ b := by
    intro x h hx; subst hx; exact hno h
  -- Case 1: self-loop at `a`.
  by_cases haa : k a a ≠ 0
  · refine ⟨⟨(a, a), haa⟩, rfl, hab_ne, Relation.ReflTransGen.single ?_⟩
    rw [isStarStep_def]; exact ⟨rfl, Or.inl hab_ne.symm⟩
  -- Otherwise `a` has a neighbor `c₀ ≠ a, b` in `U'`.
  have hc₀_ex : ∃ c₀ : Fin n, U'.Adj a c₀ := by
    by_contra hnone; push Not at hnone
    have hsum : classDeg k a = 1 := by
      rw [classDeg_def]
      calc ∑ c : Fin n, k a c
          = k a b := Finset.sum_eq_single b (fun c _ hcb ↦ by
              by_cases hca : c = a
              · subst hca; exact not_not.mp haa
              · by_contra hkac
                have hadj : U'.Adj a c := by
                  refine SimpleGraph.deleteEdges_adj.mpr ⟨⟨Ne.symm hca, hkac⟩, fun hmem ↦ ?_⟩
                  have hpair := Set.mem_singleton_iff.mp hmem
                  rcases Sym2.eq_iff.mp hpair with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact hcb h2
                  · exact hab_ne h1
                exact hnone c hadj) (fun h ↦ absurd (Finset.mem_univ b) h)
        _ = 1 := hkab
    have := hdeg a; omega
  obtain ⟨c₀, hc₀⟩ := hc₀_ex
  -- Pick a `U'`-path from `a` of maximum length `L ≥ 1`.
  let P : ℕ → Prop := fun l ↦ ∃ x : Fin n, ∃ p : U'.Walk a x, p.IsPath ∧ p.length = l
  have hP1 : P 1 := ⟨c₀, SimpleGraph.Walk.cons hc₀ SimpleGraph.Walk.nil,
    hc₀.isPath_toWalk, rfl⟩
  let L : ℕ := Nat.findGreatest P n
  have hL_ge : 1 ≤ L := by
    refine Nat.le_findGreatest ?_ hP1
    have hlt : a.1 < n := a.2
    omega
  have hPL : P L := Nat.findGreatest_spec (m := 1) (by omega) hP1
  obtain ⟨x, p, hp, hplen⟩ := hPL
  have hmax : ∀ (z : Fin n) (r : U'.Walk a z), r.IsPath → r.length ≤ L := by
    intro z r hr
    have hr_le : r.length ≤ n := by
      have hcard : r.support.length ≤ Fintype.card (Fin n) := hr.support_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard; omega
    exact Nat.le_findGreatest hr_le ⟨z, r, hr, rfl⟩
  -- Decompose `p.reverse : U'.Walk x a` at its first step `x → y`.
  cases hrev : p.reverse with
  | nil =>
    have h0 : p.reverse.length = 0 := by rw [hrev]; rfl
    rw [SimpleGraph.Walk.length_reverse, hplen] at h0; omega
  | @cons _ y _ hxy q =>
    have hrev_path : (SimpleGraph.Walk.cons hxy q).IsPath := hrev ▸ hp.reverse
    have hq_path : q.IsPath := hrev_path.of_cons
    have hx_not_q : x ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff hxy q).mp hrev_path |>.2
    have hxy_U : U.Adj x y := (SimpleGraph.deleteEdges_adj.mp hxy).1
    have hx_reach : U'.Reachable a x := ⟨p⟩
    have hx_ne_b : x ≠ b := hb_not_reach hx_reach
    have hx_ne_a : x ≠ a := fun hxa ↦ hx_not_q (hxa ▸ SimpleGraph.Walk.end_mem_support q)
    have hq_reach : ∀ z ∈ q.support, U'.Reachable a z := fun z hz ↦ by
      have hz' : z ∈ p.support := by
        rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hrev]
        exact List.mem_cons_of_mem x hz
      exact ⟨p.takeUntil z hz'⟩
    -- Helper: lift any non-nil `U'`-path ending at `a` avoiding `u_prev` to `e_back` at `a`.
    have hback_of_U' : ∀ {z : Fin n} (r : U'.Walk z a) (_hr : r.IsPath)
        (_hsub : ∀ w ∈ r.support, U'.Reachable a w) (e_z : EdgeIdx k)
        (_hez1 : e_z.1.1 = z) (_hez2_not : e_z.1.2 ∉ r.support) (_hez2_ne : e_z.1.2 ≠ b)
        (_hreach_z : Relation.ReflTransGen (IsStarStep k) e₀ e_z),
        ∃ e_back : EdgeIdx k, e_back.1.1 = a ∧ e_back.1.2 ≠ b ∧
          Relation.ReflTransGen (IsStarStep k) e₀ e_back := by
      intro z r hr hsub e_z hez1 hez2_not hez2_ne hreach_z
      cases r with
      | nil => exact ⟨e_z, hez1, hez2_ne, hreach_z⟩
      | @cons _ w _ hr_adj r' =>
        obtain ⟨rU, hrU_sup, _⟩ := walk_lift_deleteEdge (SimpleGraph.Walk.cons hr_adj r')
        have hrU_path : rU.IsPath := SimpleGraph.Walk.IsPath.mk' (hrU_sup ▸ hr.support_nodup)
        have hrU_nn : ¬ rU.Nil := by
          intro hnil
          cases hnil
          simp at hrU_sup
        obtain ⟨e_back, hb1, hb2_mem, _, hwalk⟩ :=
          starWalk_of_isPath_nonnil hsym rU hrU_path hrU_nn e_z hez1 fun w' _ q'' hqeq ↦
            Or.inl fun heq ↦ by
              have hw' : w' ∈ (SimpleGraph.Walk.cons hr_adj r').support := by
                rw [← hrU_sup, hqeq]; simp
              exact hez2_not (heq ▸ hw')
        exact ⟨e_back, hb1, hb_not_reach (hsub _ (hrU_sup ▸ hb2_mem)), hreach_z.trans hwalk⟩
    -- Reach `e_xy = (x, y)` from `e₀ = (a, b)` via `q.reverse` then `y → x`.
    let e_xy : EdgeIdx k := ⟨(x, y), hxy_U.2⟩
    have hreach_xy : Relation.ReflTransGen (IsStarStep k) e₀ e_xy := by
      cases hq_cases : q with
      | nil =>
        refine Relation.ReflTransGen.single ?_
        rw [isStarStep_def]; exact ⟨rfl, Or.inl (fun h ↦ hx_ne_b h.symm)⟩
      | @cons _ u _ hqu q' =>
        have hqr_path : q.reverse.IsPath := hq_path.reverse
        obtain ⟨qU, hqU_sup, _⟩ := walk_lift_deleteEdge q.reverse
        have hqU_path : qU.IsPath := SimpleGraph.Walk.IsPath.mk' (hqU_sup ▸ hqr_path.support_nodup)
        have hqU_nn : ¬ qU.Nil := by
          intro hnil
          cases hnil
          have h1 := congrArg List.length hqU_sup
          simp [hq_cases] at h1
        obtain ⟨e_y, hey1, hey2_mem, _, hwalk_y⟩ :=
          starWalk_of_isPath_nonnil hsym qU hqU_path hqU_nn e₀ rfl fun w' _ q'' hqeq ↦
            Or.inl fun heq ↦ by
              have hw' : w' ∈ q.support := by
                have hm : w' ∈ q.reverse.support := by rw [← hqU_sup, hqeq]; simp
                rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm
              exact hb_not_reach (hq_reach w' hw') heq
        have hey2_ne_x : e_y.1.2 ≠ x := fun heq ↦ by
          have hm : e_y.1.2 ∈ q.support := by
            have hm' : e_y.1.2 ∈ q.reverse.support := hqU_sup ▸ hey2_mem
            rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm'
          exact hx_not_q (heq ▸ hm)
        exact hwalk_y.tail (by rw [isStarStep_def]; exact ⟨hey1, Or.inl hey2_ne_x⟩)
    -- Subcase A: self-loop at `x`.
    by_cases hxx : k x x ≠ 0
    · let e_xx : EdgeIdx k := ⟨(x, x), hxx⟩
      have hstep_xx : IsStarStep k e_xy e_xx := by
        rw [isStarStep_def]; exact ⟨rfl, Or.inl hxy_U.1.symm⟩
      obtain ⟨pU, hpU_sup, _⟩ := walk_lift_deleteEdge p.reverse
      have hpU_path : pU.IsPath := SimpleGraph.Walk.IsPath.mk' (hpU_sup ▸ hp.reverse.support_nodup)
      have hpU_nn : ¬ pU.Nil := by
        intro hnil
        cases hnil
        have h1 := congrArg List.length hpU_sup
        simp [hrev] at h1
      obtain ⟨e_back, hb1, hb2_mem, _, hwalk⟩ :=
        starWalk_of_isPath_nonnil hsym pU hpU_path hpU_nn e_xx rfl fun w' hadj' _ _ ↦
          Or.inl hadj'.1.symm
      have hb2_reach : U'.Reachable a e_back.1.2 := by
        have hm : e_back.1.2 ∈ p.support := by
          have hm' : e_back.1.2 ∈ p.reverse.support := hpU_sup ▸ hb2_mem
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hm'
        exact ⟨p.takeUntil e_back.1.2 hm⟩
      exact ⟨e_back, hb1, hb_not_reach hb2_reach, (hreach_xy.tail hstep_xx).trans hwalk⟩
    -- Every neighbor `z` of `x` with `k x z ≠ 0` is `U'`-adjacent to `x` and lies in `q.support`.
    have hnbr_in_q : ∀ z : Fin n, k x z ≠ 0 → z ∈ q.support := fun z hxz ↦ by
      have hzx_ne : x ≠ z := fun heq ↦ hxx (heq ▸ hxz)
      have hadj_U' : U'.Adj x z := by
        refine SimpleGraph.deleteEdges_adj.mpr ⟨⟨hzx_ne, hxz⟩, fun hmem ↦ ?_⟩
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx_ne_a h1
        · exact hx_ne_b h1
      have hz_in_p : z ∈ p.support := by
        by_contra hznot
        have hlen_le := hmax z (p.concat hadj_U') (hp.concat hznot hadj_U')
        rw [SimpleGraph.Walk.length_concat, hplen] at hlen_le; omega
      have hz_in_rev : z ∈ (SimpleGraph.Walk.cons hxy q).support := by
        rw [← hrev, SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hz_in_p
      exact (List.mem_cons.mp hz_in_rev).resolve_left hzx_ne.symm
    -- Subcase B: `x` has a neighbor `z ≠ y` with `k x z ≠ 0`.
    by_cases hother : ∃ z : Fin n, z ≠ y ∧ k x z ≠ 0
    · obtain ⟨z, hzy, hxz⟩ := hother
      have hz_q : z ∈ q.support := hnbr_in_q z hxz
      obtain ⟨q₁, q₂, _, hq₂_path, hq_eq⟩ :=
        hq_path.mem_support_iff_exists_append.mp hz_q
      have hq₂_sub : ∀ w ∈ q₂.support, w ∈ q.support := fun w hw ↦ by
        rw [hq_eq, SimpleGraph.Walk.support_append]
        cases q₂ with
        | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
          subst hw; exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support q₁)
        | cons _ q₂' =>
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
          rcases hw with rfl | hw'
          · exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support q₁)
          · exact List.mem_append_right _ hw'
      let e_zx : EdgeIdx k := ⟨(z, x), (hsym _ _).mp hxz⟩
      have hstep_zx : IsStarStep k e_xy e_zx := by
        rw [isStarStep_def]; exact ⟨rfl, Or.inl hzy.symm⟩
      exact hback_of_U' q₂ hq₂_path (fun w hw ↦ hq_reach w (hq₂_sub w hw)) e_zx rfl
        (fun hx_in ↦ hx_not_q (hq₂_sub x hx_in)) hx_ne_b (hreach_xy.tail hstep_zx)
    -- Subcase C: `y` is the unique neighbor of `x`, so `2 ≤ classDeg k x = k x y`.
    · push Not at hother
      have h2xy : 2 ≤ k x y := by
        have hsum : classDeg k x = k x y := by
          rw [classDeg_def]
          exact Finset.sum_eq_single y (fun z _ hzy ↦ hother z hzy)
            (fun h ↦ absurd (Finset.mem_univ y) h)
        have := hdeg x; omega
      let e_yx : EdgeIdx k := ⟨(y, x), (hsym _ _).mp hxy_U.2⟩
      have hstep_yx : IsStarStep k e_xy e_yx := by
        rw [isStarStep_def]; exact ⟨rfl, Or.inr h2xy⟩
      exact hback_of_U' q hq_path hq_reach e_yx rfl hx_not_q hx_ne_b (hreach_xy.tail hstep_yx)

/-- Class reachability along `*walks`: when $\mathbf{k}$ is feasible and every class has total
degree at least $2$, every directed class edge $(a, b) \in \mathcal{E}$ reaches every class $f$
via a finite non-backtracking `*walk`. -/
theorem exists_starWalk_to_class {α : Fin n → ℚ} (hf : IsFeasibleMultiregular k α)
    (hdeg : ∀ a : Fin n, 2 ≤ classDeg k a) (e : EdgeIdx k) (f : Fin n) :
    ∃ e' : EdgeIdx k, e'.1.1 = f ∧ Relation.ReflTransGen (IsStarStep k) e e' := by
  classical
  have hsym := hf.k_ne_zero_iff
  let a := e.1.1; let b := e.1.2
  by_cases haf : a = f
  · exact ⟨e, haf, Relation.ReflTransGen.refl⟩
  let U := classSimpleGraph k hsym
  have hreach : U.Reachable a f := classSimpleGraph_reachable hf.irreducible hsym a f
  by_cases h2 : 2 ≤ k a b
  · obtain ⟨p, hp⟩ := hreach.some.toPath
    exact starWalk_of_isPath hsym p hp e rfl fun w _ _ _ ↦ by
      by_cases hwb : w = b
      · subst hwb; exact Or.inr h2
      · exact Or.inl hwb
  by_cases hab : a = b
  · obtain ⟨p, hp⟩ := hreach.some.toPath
    exact starWalk_of_isPath hsym p hp e rfl fun w hadj _ _ ↦
      Or.inl (by change w ≠ b; rw [← hab]; exact hadj.1.symm)
  have hkab : k a b = 1 := by
    have h1 : 1 ≤ k a b := Nat.pos_of_ne_zero e.2
    omega
  let U' := U.deleteEdges {s(a, b)}
  by_cases hreach' : U'.Reachable a f
  · obtain ⟨p', hp'⟩ := hreach'.some.toPath
    obtain ⟨pU, hpU_sup, _⟩ := walk_lift_deleteEdge p'
    have hpU_path : pU.IsPath := SimpleGraph.Walk.IsPath.mk' (hpU_sup ▸ hp'.support_nodup)
    exact starWalk_of_isPath hsym pU hpU_path e rfl fun w _ _ hqeq ↦ Or.inl fun hwb ↦ by
      -- The first edge of `p'` in `U'` cannot be `s(a, b)`.
      obtain ⟨w', hadj', q', hp'_eq⟩ := walk_cons_of_ne p' haf
      have hw_eq : w = w' := by
        have hsup := hpU_sup
        rw [hqeq, hp'_eq] at hsup
        have hhead := congrArg List.head? (List.cons.inj hsup).2
        rw [walk_support_head?, walk_support_head?] at hhead
        exact Option.some.inj hhead
      apply (SimpleGraph.deleteEdges_adj.mp hadj').2
      rw [Set.mem_singleton_iff, ← hw_eq, hwb]
  · -- Removing `s(a, b)` disconnects `a` from `f`, so every `U`-path `a → f` starts with `a → b`.
    obtain ⟨p, hp⟩ := hreach.some.toPath
    obtain ⟨w, hadj, q, hp_eq⟩ := walk_cons_of_ne p haf
    have hp_cons := (SimpleGraph.Walk.cons_isPath_iff hadj q).mp (hp_eq ▸ hp)
    have ha_not_q : a ∉ q.support := hp_cons.2
    have hq_reach' : U'.Reachable w f := by
      have hq_in_U' : ∀ {x y : Fin n} (r : U.Walk x y), a ∉ r.support → U'.Reachable x y := by
        intro x y r ha_not
        induction r with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons u v _ hr_adj r' ih =>
          have hu_ne : u ≠ a := fun h ↦ ha_not (h ▸ List.mem_cons_self)
          have hv_ne : v ≠ a := fun h ↦
            ha_not (List.mem_cons_of_mem u (h ▸ SimpleGraph.Walk.start_mem_support r'))
          have hadj_U' : U'.Adj u v := by
            refine SimpleGraph.deleteEdges_adj.mpr ⟨hr_adj, fun hmem ↦ ?_⟩
            rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hu_ne h1
            · exact hv_ne h2
          exact hadj_U'.reachable.trans (ih fun h ↦ ha_not (List.mem_cons_of_mem u h))
      exact hq_in_U' q ha_not_q
    have hwb : w = b := by
      by_contra hne
      have hadj_U' : U'.Adj a w := by
        refine SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hmem ↦ ?_⟩
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem) with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hne h2
        · exact hab h1
      exact hreach' (hadj_U'.reachable.trans hq_reach')
    subst hwb
    have hno_ab : ¬ U'.Reachable a b := fun hr_ab ↦ hreach' (hr_ab.trans hq_reach')
    have he_eq : e = ⟨(a, b), hkab ▸ one_ne_zero⟩ := Subtype.ext rfl
    obtain ⟨e_back, hback1, hback2, hwalk_back⟩ :=
      exists_return_turn hsym hdeg hab hkab hno_ab
    let e_ba : EdgeIdx k := ⟨(b, a), (hsym _ _).mp e.2⟩
    have hstep_ba : IsStarStep k e_back e_ba := by
      rw [isStarStep_def]; exact ⟨hback1, Or.inl hback2⟩
    obtain ⟨e', he1', hwalk_q⟩ :=
      starWalk_of_isPath hsym q hp_cons.1 e_ba rfl fun w' _ q' hqeq ↦ Or.inl fun heq ↦ by
        have hm : w' ∈ q.support := by
          rw [hqeq]; exact List.mem_cons_of_mem b (SimpleGraph.Walk.start_mem_support q')
        change w' = a at heq
        exact ha_not_q (heq ▸ hm)
    exact ⟨e', he1', (he_eq ▸ hwalk_back).trans (Relation.ReflTransGen.head hstep_ba hwalk_q)⟩

/-- Matrix-power form of class reachability: every edge $(a, b)$ reaches every class $f$ via a
positive entry of some power $\bar{\boldsymbol{M}}^s$. -/
theorem exists_pow_unweighted_pos_to_class {α : Fin n → ℚ} (hf : IsFeasibleMultiregular k α)
    (hdeg : ∀ a : Fin n, 2 ≤ classDeg k a) (e : EdgeIdx k) (f : Fin n) :
    ∃ s : ℕ, ∃ e' : EdgeIdx k, e'.1.1 = f ∧ 0 < (unweightedNonBacktrackingMatrix k ^ s) e e' := by
  obtain ⟨e', he1, hwalk⟩ := exists_starWalk_to_class hf hdeg e f
  obtain ⟨s, hs⟩ := (exists_pow_unweighted_pos_iff_reflTransGen hf.k_ne_zero_iff e e').mp hwalk
  exact ⟨s, e', he1, hs⟩

/-- Necessity of $k_a \ge 2$ (`Draft2.tex:1591–1593`): if $k_a = 1$ for
$e = (a, b) \in \mathcal{E}$, no `*walk` from $e$ can take a step, so the set of classes reachable
from $e$ is $\{a\}$ (strictly smaller than `Set.univ` whenever $n \ge 2$). -/
theorem starWalk_classes_eq_singleton_of_classDeg_eq_one
    (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0) {e : EdgeIdx k} (hd : classDeg k e.1.1 = 1) :
    {f : Fin n | ∃ e' : EdgeIdx k, e'.1.1 = f ∧ Relation.ReflTransGen (IsStarStep k) e e'} =
      {e.1.1} := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨e', rfl, hwalk⟩
    cases hwalk using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | @head e₁ e₂ hstep _ =>
      exact absurd hstep (not_isStarStep_of_classDeg_eq_one hsym hd e₂)
  · rintro rfl
    exact ⟨e, rfl, Relation.ReflTransGen.refl⟩

/-- Necessary and sufficient condition for full class reachability (`Draft2.tex:1591–1593`):
for a feasible multiregular model with $n \ge 2$ classes, every directed class edge reaches every
class via a `*walk` if and only if every class has total degree at least $2$. -/
theorem forall_exists_starWalk_to_class_iff {α : Fin n → ℚ}
    (hf : IsFeasibleMultiregular k α) (hn : 2 ≤ n) :
    (∀ (e : EdgeIdx k) (f : Fin n),
      ∃ e' : EdgeIdx k, e'.1.1 = f ∧ Relation.ReflTransGen (IsStarStep k) e e') ↔
      ∀ a : Fin n, 2 ≤ classDeg k a := by
  refine ⟨fun hreach a ↦ ?_, fun hdeg e f ↦ exists_starWalk_to_class hf hdeg e f⟩
  obtain ⟨b, hab⟩ := hf.exists_neighbor a
  have hge1 : 1 ≤ classDeg k a := by
    rw [classDeg_def]
    exact (Nat.pos_of_ne_zero hab).trans_le
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b))
  by_contra hlt
  have hd : classDeg k a = 1 := by omega
  let e : EdgeIdx k := ⟨(a, b), hab⟩
  let f : Fin n := if a.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hfa : f ≠ a := by
    dsimp only [f]
    by_cases ha0 : a.1 = 0
    · rw [ite_eq_left ha0]
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · rw [ite_eq_right ha0]
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hmem : f ∈ ({a} : Set (Fin n)) := by
    rw [← starWalk_classes_eq_singleton_of_classDeg_eq_one hf.k_ne_zero_iff (e := e) hd]
    exact hreach e f
  exact hfa (Set.mem_singleton_iff.mp hmem)

/-- Path–tree class equivalence for $\mathbf{k}$-regular subtrees (`Draft2.tex` Eq.
`\label{eq:path-tree equivalence}`, $\mathcal{C}(T_a^{(b)}) = \mathcal{C}(W_a^{(b)})$): a class $f$
appears in some finite subtree $T_a^{(b)}(\mathbf{k}, s)$ if and only if it is reached from
$(a, b) \in \mathcal{E}$ by a finite non-backtracking `*walk`. -/
theorem exists_subtreeVert_cls_iff_starWalk (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0)
    (e : EdgeIdx k) (f : Fin n) :
    (∃ s : ℕ, ∃ v : SubtreeVert k s e.1.1 e.1.2, subtreeCls v = f) ↔
      ∃ e' : EdgeIdx k, e'.1.1 = f ∧ Relation.ReflTransGen (IsStarStep k) e e' := by
  constructor
  · rintro ⟨s, v, hv⟩
    have haux : ∀ {s : ℕ} {a b : Fin n} (v : SubtreeVert k s a b) (hab : k a b ≠ 0),
        ∃ e' : EdgeIdx k, e'.1.1 = subtreeCls v ∧
          Relation.ReflTransGen (IsStarStep k) ⟨(a, b), hab⟩ e' := by
      intro s
      induction s with
      | zero =>
        intro a b v hab
        cases v with
        | root => exact ⟨⟨(a, b), hab⟩, rfl, Relation.ReflTransGen.refl⟩
      | succ s ih =>
        intro a b v hab
        cases v with
        | root => exact ⟨⟨(a, b), hab⟩, rfl, Relation.ReflTransGen.refl⟩
        | child c idx sub =>
          have hpos : 0 < k a c - (if (some b : Option (Fin n)) = some c then 1 else 0) :=
            Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt
          have hka : k a c ≠ 0 := by intro h0; simp [h0] at hpos
          have hca : k c a ≠ 0 := (hsym _ _).mp hka
          have hcond : b ≠ c ∨ 2 ≤ k a c := by
            by_cases hbc : b = c
            · subst hbc; simp only [↓reduceIte] at hpos; exact Or.inr (by omega)
            · exact Or.inl hbc
          have hstep : IsStarStep k ⟨(a, b), hab⟩ ⟨(c, a), hca⟩ := by
            rw [isStarStep_def]; exact ⟨rfl, hcond⟩
          obtain ⟨e', he1, hwalk⟩ := ih sub hca
          exact ⟨e', he1, Relation.ReflTransGen.head hstep hwalk⟩
    obtain ⟨e', he1, hwalk⟩ := haux v e.2
    exact ⟨e', he1.trans hv, hwalk⟩
  · rintro ⟨e', rfl, hwalk⟩
    induction hwalk using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, .root, rfl⟩
    | @head e₁ e₂ hstep _ ih =>
      obtain ⟨s, sub, hsub⟩ := ih
      rw [isStarStep_def] at hstep
      obtain ⟨heq, hcond⟩ := hstep
      have hca : k e₂.1.1 e₁.1.1 ≠ 0 := heq.symm ▸ e₂.2
      have hac : k e₁.1.1 e₂.1.1 ≠ 0 := (hsym _ _).mpr hca
      have hpos : 0 < k e₁.1.1 e₂.1.1 -
          (if (some e₁.1.2 : Option (Fin n)) = some e₂.1.1 then 1 else 0) := by
        by_cases hbc : e₁.1.2 = e₂.1.1
        · simp only [hbc, ↓reduceIte]
          rcases hcond with hne | h2
          · exact absurd hbc hne
          · omega
        · simp only [Option.some.injEq, hbc, ↓reduceIte, Nat.sub_zero]
          exact Nat.pos_of_ne_zero hac
      have hcast : ∀ {a b b' : Fin n} (hbb : b = b') (u : SubtreeVert k s a b),
          ∃ u' : SubtreeVert k s a b', subtreeCls u' = subtreeCls u := by
        rintro a b _ rfl u; exact ⟨u, rfl⟩
      obtain ⟨sub', hsub'⟩ := hcast heq.symm sub
      exact ⟨s + 1, .child e₂.1.1 ⟨0, hpos⟩ sub', hsub'.trans hsub⟩

/-- Path–tree class equivalence for $\mathbf{k}$-regular rooted trees (`Draft2.tex` Eq.
`\label{eq:path-tree equivalence}`, $\mathcal{C}(T_a) = \mathcal{C}(W_a)$): a class $f$ appears in
some finite rooted tree $T_a(\mathbf{k}, t)$ if and only if $f = a$ or $f$ is reached by a finite
`*walk` starting from some edge $(c, a) \in \mathcal{E}$ incident to $a$. -/
theorem exists_rootTreeVert_cls_iff_starWalk (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0)
    (a f : Fin n) :
    (∃ t : ℕ, ∃ v : RootTreeVert k t a, rootTreeCls v = f) ↔
      f = a ∨ ∃ (e₀ e' : EdgeIdx k),
        e₀.1.2 = a ∧ e'.1.1 = f ∧ Relation.ReflTransGen (IsStarStep k) e₀ e' := by
  constructor
  · rintro ⟨t, v, hv⟩
    cases t with
    | zero =>
      cases v with
      | root => exact Or.inl hv.symm
    | succ t =>
      cases v with
      | root => exact Or.inl hv.symm
      | child c idx sub =>
        have hpos : 0 < k a c := by
          simpa using Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt
        have hca : k c a ≠ 0 := (hsym _ _).mp (Nat.ne_of_gt hpos)
        let e₀ : EdgeIdx k := ⟨(c, a), hca⟩
        obtain ⟨e', he1, hwalk⟩ :=
          (exists_subtreeVert_cls_iff_starWalk hsym e₀ f).mp ⟨t, sub, hv⟩
        exact Or.inr ⟨e₀, e', rfl, he1, hwalk⟩
  · rintro (rfl | ⟨e₀, e', he₀a, hf, hwalk⟩)
    · exact ⟨0, .root, rfl⟩
    · obtain ⟨s, sub, hsub⟩ :=
        (exists_subtreeVert_cls_iff_starWalk hsym e₀ f).mpr ⟨e', hf, hwalk⟩
      have hac : k a e₀.1.1 ≠ 0 := (hsym _ _).mpr (he₀a ▸ e₀.2)
      have hpos : 0 < k a e₀.1.1 - (if (none : Option (Fin n)) = some e₀.1.1 then 1 else 0) := by
        simpa using Nat.pos_of_ne_zero hac
      have hcast : ∀ {c b b' : Fin n} (hbb : b = b') (u : SubtreeVert k s c b),
          ∃ u' : SubtreeVert k s c b', subtreeCls u' = subtreeCls u := by
        rintro c b _ rfl u; exact ⟨u, rfl⟩
      obtain ⟨sub', hsub'⟩ := hcast he₀a sub
      exact ⟨s + 1, .child e₀.1.1 ⟨0, hpos⟩ sub', hsub'.trans hsub⟩

/-- Subtree class containment (`Draft2.tex` `\label{lemma topology h null}`): when $\mathbf{k}$ is
feasible and every class has total degree at least $2$, for every directed class edge
$e = (a, b) \in \mathcal{E}$ and every class $f$, there exists a depth $s \in \mathbb{N}$ such that
the finite $\mathbf{k}$-regular subtree $T_a^{(b)}(\mathbf{k}, s)$ contains a vertex of class $f$.
-/
theorem exists_subtreeVert_of_class {α : Fin n → ℚ} (hf : IsFeasibleMultiregular k α)
    (hdeg : ∀ a : Fin n, 2 ≤ classDeg k a) (e : EdgeIdx k) (f : Fin n) :
    ∃ s : ℕ, ∃ v : SubtreeVert k s e.1.1 e.1.2, subtreeCls v = f :=
  (exists_subtreeVert_cls_iff_starWalk hf.k_ne_zero_iff e f).mpr
    (exists_starWalk_to_class hf hdeg e f)

/-- Rooted-tree class containment (`Draft2.tex` Eqs. `\label{eq:path-tree equivalence}` and
`\label{eq:Ca}`): when $\mathbf{k}$ is feasible and every class has total degree at least $2$, for
every pair of classes $a, f$ there exists a depth $t \in \mathbb{N}$ such that the finite
$\mathbf{k}$-regular tree $T_a(\mathbf{k}, t)$ contains a vertex of class $f$. -/
theorem exists_rootTreeVert_of_class {α : Fin n → ℚ} (hf : IsFeasibleMultiregular k α)
    (hdeg : ∀ a : Fin n, 2 ≤ classDeg k a) (a f : Fin n) :
    ∃ t : ℕ, ∃ v : RootTreeVert k t a, rootTreeCls v = f := by
  obtain ⟨c, hac⟩ := hf.exists_neighbor a
  let e₀ : EdgeIdx k := ⟨(c, a), (hf.k_ne_zero_iff _ _).mp hac⟩
  obtain ⟨e', hf', hwalk⟩ := exists_starWalk_to_class hf hdeg e₀ f
  exact (exists_rootTreeVert_cls_iff_starWalk hf.k_ne_zero_iff a f).mpr
    (Or.inr ⟨e₀, e', rfl, hf', hwalk⟩)

/-- Necessary and sufficient degree condition for subtree class containment
(`Draft2.tex:1591–1593`): for a feasible multiregular model with $n \ge 2$ classes, every class $f$
appears in some finite subtree $T_a^{(b)}(\mathbf{k}, s)$ for all $(a, b) \in \mathcal{E}$ if and
only if every class has total degree at least $2$. -/
theorem forall_exists_subtreeVert_of_class_iff {α : Fin n → ℚ}
    (hf : IsFeasibleMultiregular k α) (hn : 2 ≤ n) :
    (∀ (e : EdgeIdx k) (f : Fin n),
      ∃ s : ℕ, ∃ v : SubtreeVert k s e.1.1 e.1.2, subtreeCls v = f) ↔
      ∀ a : Fin n, 2 ≤ classDeg k a := by
  simp_rw [exists_subtreeVert_cls_iff_starWalk hf.k_ne_zero_iff]
  exact forall_exists_starWalk_to_class_iff hf hn

private lemma bpIterReal_zero_nonneg {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hβ : ∀ a b, 0 ≤ β a b) (hh : ∀ a : Fin n, 0 ≤ h a) (s : ℕ) (e : EdgeIdx k) :
    0 ≤ bpIterReal k β h 0 s e := by
  have hex := bp_existence_zero_top_of_nonneg k hβ hh
  have h0 : bpIterReal k β h 0 0 e = h e.1.1 := by
    have hze : (0 : EdgeIdx k → EReal) = fun e' ↦ (((0 : EdgeIdx k → ℝ) e' : ℝ) : EReal) := by
      ext; simp
    rw [hze, bpIterReal_coe_zero, Pi.zero_apply, add_zero]
  exact (hh e.1.1).trans (h0 ▸ hex.1 (Nat.zero_le s) e)

/-- Strict positivity propagation across a single `*walk` step: if $z \ge 0$, `IsStarStep k e₁ e₂`,
and $z(e_2) > 0$, then the belief-propagation update at $e_1$ strictly exceeds $h_{e_1.1}$. -/
theorem bpStep_gt_field_of_starStep (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : IsFerromagneticCoupling k β) {h : Fin n → ℝ}
    {z : EdgeIdx k → ℝ} (hz_nn : ∀ e : EdgeIdx k, 0 ≤ z e) {e₁ e₂ : EdgeIdx k}
    (hstep : IsStarStep k e₁ e₂) (hz₂ : 0 < z e₂) :
    h e₁.1.1 < bpStep k β h z e₁ := by
  rw [bpStep_def]
  refine lt_add_of_pos_right _ ?_
  rw [isStarStep_def] at hstep
  obtain ⟨heq, hcond⟩ := hstep
  let c : Fin n := e₂.1.1
  have hkc : k c e₁.1.1 ≠ 0 := heq.symm ▸ e₂.2
  have hke : k e₁.1.1 c ≠ 0 := (hsym _ _).mpr hkc
  have hsub_pos : 0 < k e₁.1.1 c - (if e₁.1.2 = c then 1 else 0) := by
    have h1 : 1 ≤ k e₁.1.1 c := Nat.pos_of_ne_zero hke
    by_cases hbc : e₁.1.2 = c
    · rw [ite_eq_left hbc]
      rcases hcond with hne | h2
      · exact absurd hbc hne
      · change 2 ≤ k e₁.1.1 c at h2; omega
    · rw [ite_eq_right hbc]; omega
  let term : Fin n → ℝ := fun c' ↦ if hc : k c' e₁.1.1 ≠ 0 then
    ((k e₁.1.1 c' - if e₁.1.2 = c' then 1 else 0 : ℕ) : ℝ) *
      cavityF (β e₁.1.1 c') (z ⟨(c', e₁.1.1), hc⟩) else 0
  have hterm_pos : 0 < term c := by
    dsimp only [term]; rw [dite_eq_left hkc]
    have he₂_eq : (⟨(c, e₁.1.1), hkc⟩ : EdgeIdx k) = e₂ := Subtype.ext (Prod.ext rfl heq)
    rw [he₂_eq]
    exact mul_pos (Nat.cast_pos.mpr hsub_pos) (cavityF_pos (hβ.pos_of_ne_zero hke) hz₂)
  refine lt_of_lt_of_le hterm_pos (Finset.single_le_sum (f := term) (fun c' _ ↦ ?_)
    (Finset.mem_univ c))
  dsimp only [term]
  by_cases hc' : k c' e₁.1.1 ≠ 0
  · rw [dite_eq_left hc']
    exact mul_nonneg (Nat.cast_nonneg _) (cavityF_nonneg (hβ.nonneg _ _) (hz_nn _))
  · rw [dite_eq_right hc']

private lemma bpIterReal_zero_pos_of_starWalk (hsym : ∀ a b, k a b ≠ 0 ↔ k b a ≠ 0)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : IsFerromagneticCoupling k β) {h : Fin n → ℝ}
    (hh_nn : ∀ a : Fin n, 0 ≤ h a) {e e' : EdgeIdx k}
    (hwalk : Relation.ReflTransGen (IsStarStep k) e e') (hpos : 0 < h e'.1.1) :
    ∃ r : ℕ, 0 < bpIterReal k β h 0 r e := by
  have hze : (0 : EdgeIdx k → EReal) = fun x ↦ (((0 : EdgeIdx k → ℝ) x : ℝ) : EReal) := by
    ext; simp
  induction hwalk using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨0, ?_⟩
    rw [hze, bpIterReal_coe_zero, Pi.zero_apply, add_zero]; exact hpos
  | @head e₁ e₂ hstep _ ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + 1, ?_⟩
    rw [hze, bpIterReal_coe_succ, ← hze]
    exact lt_of_le_of_lt (hh_nn e₁.1.1)
      (bpStep_gt_field_of_starStep hsym hβ (bpIterReal_zero_nonneg hβ.nonneg hh_nn r) hstep hr)

/-- Under feasible multiregular parameters with $k_a \ge 2$, ferromagnetic couplings, and
nonnegative external fields with at least one $h_f > 0$, there is a unique nonnegative fixed point
of `bpStep k β h`, namely `bpLimit k β h 0`; it has all strictly positive components and is
reached from every nonnegative boundary field $\boldsymbol{h}_* \in [0, +\infty]^{\mathcal{E}}$. -/
theorem bp_unique_nonneg_of_nonneg_one_pos {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ}
    {h : Fin n → ℝ} (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hdeg : ∀ a : Fin n, 2 ≤ classDeg k a) (hh_nn : ∀ a : Fin n, 0 ≤ h a)
    (hh_pos : ∃ f : Fin n, 0 < h f) :
    (∃! z : EdgeIdx k → ℝ, (∀ e, 0 ≤ z e) ∧ IsBPFixedPoint k β h z) ∧
    (∀ e : EdgeIdx k, 0 < bpLimit k β h 0 e) ∧
    IsBPFixedPoint k β h (bpLimit k β h 0) ∧
    (∀ hStar : EdgeIdx k → EReal, (∀ e, 0 ≤ hStar e) →
      Filter.Tendsto (fun s ↦ bpIterReal k β h hStar s) Filter.atTop
        (nhds (bpLimit k β h 0))) := by
  have hze : (0 : EdgeIdx k → EReal) = fun x ↦ (((0 : EdgeIdx k → ℝ) x : ℝ) : EReal) := by
    ext; simp
  have hex := bp_existence_zero_top_of_nonneg k hβ.nonneg hh_nn
  have hsubR : ∀ e, h e.1.1 + (0 : EdgeIdx k → ℝ) e ≤
      bpIterReal k β h (fun e' ↦ ((0 : EdgeIdx k → ℝ) e' : EReal)) 1 e := fun e ↦
    (subsolution_coe_iff k β h 0 e).1.mp (hze ▸ subsolution_zero_of_nonneg k hβ.nonneg hh_nn e)
  obtain ⟨f, hfp⟩ := hh_pos
  have hgt_exists : ∀ e : EdgeIdx k, ∃ r : ℕ, h e.1.1 < bpIterReal k β h 0 (r + 1) e := fun e ↦ by
    obtain ⟨e₁, hstep⟩ := starStep_exists_out hf.k_ne_zero_iff e (hdeg e.1.1)
    obtain ⟨e', he'1, hwalk⟩ := exists_starWalk_to_class hf hdeg e₁ f
    obtain ⟨r, hr⟩ := bpIterReal_zero_pos_of_starWalk hf.k_ne_zero_iff hβ hh_nn hwalk (he'1 ▸ hfp)
    refine ⟨r, ?_⟩
    rw [hze, bpIterReal_coe_succ, ← hze]
    exact bpStep_gt_field_of_starStep hf.k_ne_zero_iff hβ
      (bpIterReal_zero_nonneg hβ.nonneg hh_nn r) hstep hr
  have hinc : ∀ e : EdgeIdx k, 2 ≤ classDeg k e.1.1 →
      ∃ sStar : ℕ, 1 ≤ sStar ∧
        bpIterReal k β h (fun e' ↦ ((0 : EdgeIdx k → ℝ) e' : EReal)) (sStar - 1) e <
          bpIterReal k β h (fun e' ↦ ((0 : EdgeIdx k → ℝ) e' : EReal)) sStar e := by
    intro e _
    obtain ⟨r, hr⟩ := hgt_exists e
    by_contra hnone; push Not at hnone
    have hle : ∀ s : ℕ, bpIterReal k β h 0 s e ≤ h e.1.1 := fun s ↦ by
      induction s with
      | zero => rw [hze, bpIterReal_coe_zero, Pi.zero_apply, add_zero]
      | succ m ih =>
        have hstep := hnone (m + 1) (Nat.succ_pos m)
        rw [Nat.add_sub_cancel, ← hze] at hstep
        exact hstep.trans ih
    exact not_lt_of_ge (hle (r + 1)) hr
  have ⟨huniq_ge, hconv⟩ := bp_unique_of_eventually_strict_inc k h hβ.nonneg
    (fun e ↦ by simp only [Pi.zero_apply, add_zero]; exact hh_nn e.1.1) hsubR hinc
  rw [← hze] at hconv
  have hlim_pos : ∀ e : EdgeIdx k, 0 < bpLimit k β h 0 e := fun e ↦ by
    obtain ⟨r, hr⟩ := hgt_exists e
    exact lt_of_le_of_lt (hh_nn e.1.1) <| hr.trans_le <|
      bpIterReal_succ_le_bpLimit_of_subsolution k h hβ.nonneg
        (subsolution_zero_of_nonneg k hβ.nonneg hh_nn) r e
  refine ⟨⟨bpLimit k β h 0, ⟨fun e ↦ (hlim_pos e).le, hex.2.2.1⟩, ?_⟩, hlim_pos, hex.2.2.1,
    fun hStar hnn ↦ hconv hStar fun e ↦ by simpa using hnn e⟩
  rintro z ⟨hz_nn, hz_fp⟩
  exact huniq_ge.unique
    ⟨fun e ↦ by simpa only [Pi.zero_apply, add_zero] using
      le_of_isBPFixedPoint_nonneg k h hβ.nonneg hz_nn hz_fp e, hz_fp⟩
    ⟨fun e ↦ by simpa only [Pi.zero_apply, add_zero] using hex.2.2.2.1 e, hex.2.2.1⟩

end StarStepAPI

end StarWalks

/-! ### 2. Irreducibility of the Non-Backtracking Matrix -/

section NonBacktrackingIrreducibility

variable {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}

private lemma matrix_isIrreducible_of_starWalk_transGen {A : Matrix (EdgeIdx k) (EdgeIdx k) ℝ}
    (hA : ∀ e₁ e₂, 0 ≤ A e₁ e₂) (hpos : ∀ e₁ e₂, IsStarStep k e₁ e₂ ↔ 0 < A e₁ e₂)
    (htrans : ∀ e₁ e₂ : EdgeIdx k, Relation.TransGen (IsStarStep k) e₁ e₂) :
    A.IsIrreducible := by
  let _ : Quiver (EdgeIdx k) := A.toQuiver
  refine ⟨hA, fun e₁ e₂ ↦ ?_⟩
  have hpath : ∀ {x y : EdgeIdx k}, Relation.TransGen (IsStarStep k) x y →
      ∃ p : Quiver.Path x y, 0 < p.length := by
    intro x y htr
    induction htr with
    | single hstep =>
      exact ⟨Quiver.Path.nil.cons (PLift.up ((hpos _ _).mp hstep)), by simp⟩
    | @tail b c _ hstep ih =>
      obtain ⟨p, _⟩ := ih
      exact ⟨p.cons (PLift.up ((hpos b c).mp hstep)), by simp⟩
  exact hpath (htrans e₁ e₂)

private lemma exists_cross_edge_of_irreducible (hk : (k.map (Nat.cast : ℕ → ℝ)).IsIrreducible)
    {F : Finset (Fin n)} (hF : F.Nonempty) (hFc : Fᶜ.Nonempty) :
    ∃ a ∈ F, ∃ c ∈ Fᶜ, k a c ≠ 0 := by
  let _ : Quiver (Fin n) := (k.map (Nat.cast : ℕ → ℝ)).toQuiver
  obtain ⟨u, hu⟩ := hF
  obtain ⟨w, hw⟩ := hFc
  obtain ⟨p, hp⟩ := hk.connected u w
  clear hp hk
  induction p with
  | nil => exact absurd hw (by simp [hu])
  | @cons x y _ step ih =>
    by_cases hx : x ∈ F
    · exact ⟨x, hx, y, hw, (Nat.cast_pos.mp (step.down : (0 : ℝ) < (k x y : ℝ))).ne'⟩
    · exact ih (Finset.mem_compl.mpr hx)

/-- Strong connectivity of non-backtracking `*walks` on directed class edges: when $\mathbf{k}$ is
feasible, every class has total degree at least $2$, and the class graph is not simply cyclic,
every pair of directed edges $(e_1, e_2) \in \mathcal{E} \times \mathcal{E}$ is connected by a
non-empty `*walk`. -/
theorem starWalk_transGen_all {α : Fin n → ℚ} (hf : IsFeasibleMultiregular k α)
    (hdeg : ∀ a : Fin n, 2 ≤ classDeg k a) (hnc : ¬ IsSimplyCyclic k) :
    ∀ e₁ e₂ : EdgeIdx k, Relation.TransGen (IsStarStep k) e₁ e₂ := by
  classical
  have hsym := hf.k_ne_zero_iff
  let Reach : EdgeIdx k → EdgeIdx k → Prop := Relation.ReflTransGen (IsStarStep k)
  let Rset : EdgeIdx k → Finset (EdgeIdx k) := fun e ↦ Finset.univ.filter (Reach e)
  have hneE : (Finset.univ : Finset (EdgeIdx k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr hf.nonempty_edgeIdx
  obtain ⟨e₀, _, he₀_min⟩ := Finset.exists_min_image Finset.univ (fun e ↦ (Rset e).card) hneE
  let S : Finset (EdgeIdx k) := Rset e₀
  have hS_closed : ∀ {e₁ e₂ : EdgeIdx k}, e₁ ∈ S → IsStarStep k e₁ e₂ → e₂ ∈ S := by
    intro e₁ e₂ he₁ hstep
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he₁).2.tail hstep⟩
  have hS_reach : ∀ {e₁ e₂ : EdgeIdx k}, e₁ ∈ S → Reach e₁ e₂ → e₂ ∈ S := by
    intro e₁ e₂ he₁ hwalk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he₁).2.trans hwalk⟩
  have hS_strong : ∀ {e₁ e₂ : EdgeIdx k}, e₁ ∈ S → e₂ ∈ S → Reach e₁ e₂ := by
    intro e₁ e₂ he₁ he₂
    have hsub : Rset e₁ ⊆ S := fun x hx ↦ hS_reach he₁ (Finset.mem_filter.mp hx).2
    have hcard : S.card ≤ (Rset e₁).card := he₀_min e₁ (Finset.mem_univ e₁)
    have heq : Rset e₁ = S := Finset.eq_of_subset_of_card_le hsub hcard
    exact (Finset.mem_filter.mp (heq.symm ▸ he₂)).2
  have hS_eq_univ : S = Finset.univ := by
    by_contra hne_univ
    have he₀_mem : e₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    let F : Finset (Fin n) := Finset.univ.filter fun a ↦ ∀ e : EdgeIdx k, e.1.2 = a → e ∈ S
    -- Every class `a` appears as `e.1.1` for some `e ∈ S`.
    have hex_in_S : ∀ a : Fin n, ∃ e : EdgeIdx k, e.1.1 = a ∧ e ∈ S := fun a ↦ by
      obtain ⟨e', he1, hwalk⟩ := exists_starWalk_to_class hf hdeg e₀ a
      exact ⟨e', he1, hS_reach he₀_mem hwalk⟩
    -- For `a ∉ F`, there is a unique `b` with `(a, b) ∈ S`, and `k a b = 1`.
    have huniq_notF : ∀ {a : Fin n}, a ∉ F →
        ∀ {e₁ e₂ : EdgeIdx k}, e₁ ∈ S → e₂ ∈ S → e₁.1.1 = a → e₂.1.1 = a → e₁.1.2 = e₂.1.2 := by
      intro a haF e₁ e₂ he₁ he₂ h1 h2
      by_contra hne
      apply haF; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he2 ↦ ?_⟩
      by_cases hc : e.1.1 = e₁.1.2
      · exact hS_closed he₂ (by
          rw [isStarStep_def]; exact ⟨h2.trans he2.symm, Or.inl (hc ▸ Ne.symm hne)⟩)
      · exact hS_closed he₁ (by rw [isStarStep_def]; exact ⟨h1.trans he2.symm, Or.inl (Ne.symm hc)⟩)
    have hk_eq_one_notF : ∀ {a : Fin n}, a ∉ F →
        ∀ {e : EdgeIdx k}, e ∈ S → e.1.1 = a → k a e.1.2 = 1 := by
      intro a haF e he h1
      have hpos : 1 ≤ k a e.1.2 := Nat.pos_of_ne_zero (h1 ▸ e.2)
      by_contra hne1
      have h2 : 2 ≤ k a e.1.2 := by omega
      apply haF; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e' he2' ↦ ?_⟩
      refine hS_closed he ?_
      rw [isStarStep_def]; refine ⟨h1.trans he2'.symm, ?_⟩
      by_cases hc : e.1.2 = e'.1.1
      · exact Or.inr (by rw [h1, ← hc]; exact h2)
      · exact Or.inl hc
    let f : Fin n → Fin n := fun a ↦ (hex_in_S a).choose.1.2
    have hf_uniq : ∀ {a : Fin n}, a ∉ F → ∀ {e : EdgeIdx k}, e ∈ S → e.1.1 = a → e.1.2 = f a := by
      intro a haF e he h1
      exact huniq_notF haF he (hex_in_S a).choose_spec.2 h1 (hex_in_S a).choose_spec.1
    have hf_k1 : ∀ {a : Fin n}, a ∉ F → k a (f a) = 1 := by
      intro a haF
      exact hk_eq_one_notF haF (hex_in_S a).choose_spec.2 (hex_in_S a).choose_spec.1
    -- For every `a ∈ Fᶜ` and `c ≠ f a` with `k a c ≠ 0`, `c ∈ Fᶜ` and `f c = a`.
    have hstep_compl : ∀ {a : Fin n}, a ∈ Fᶜ → ∀ {c : Fin n}, c ≠ f a → k a c ≠ 0 →
        c ∈ Fᶜ ∧ f c = a := by
      intro a haFc c hcne hkac
      have haF : a ∉ F := Finset.mem_compl.mp haFc
      have hspec_a := (hex_in_S a).choose_spec
      have hca_nz : k c a ≠ 0 := (hsym _ _).mp hkac
      let e_ca : EdgeIdx k := ⟨(c, a), hca_nz⟩
      have hca_S : e_ca ∈ S :=
        hS_closed hspec_a.2 (by rw [isStarStep_def]; exact ⟨hspec_a.1, Or.inl hcne.symm⟩)
      have hcF : c ∉ F := fun hc_in ↦ by
        have hac_S : (⟨(a, c), hkac⟩ : EdgeIdx k) ∈ S :=
          (Finset.mem_filter.mp hc_in).2 ⟨(a, c), hkac⟩ rfl
        exact hcne (hf_uniq haF hac_S rfl)
      exact ⟨Finset.mem_compl.mpr hcF, (hf_uniq hcF hca_S rfl).symm⟩
    -- Every `a ∈ Fᶜ` has some `c ≠ f a` with `k a c ≠ 0`, so `Fᶜ ⊆ Fᶜ.image f`.
    have hex_other : ∀ {a : Fin n}, a ∈ Fᶜ → ∃ c : Fin n, c ≠ f a ∧ k a c ≠ 0 := by
      intro a haFc
      by_contra hnone; push Not at hnone
      have hsum : classDeg k a = k a (f a) := by
        rw [classDeg_def]
        exact Finset.sum_eq_single (f a) (fun c _ hc ↦ hnone c hc)
          (fun h ↦ absurd (Finset.mem_univ _) h)
      have h1 := hf_k1 (Finset.mem_compl.mp haFc)
      have := hdeg a; omega
    have hFc_sub : Fᶜ ⊆ Fᶜ.image f := fun a haFc ↦ by
      obtain ⟨c, hcne, hkac⟩ := hex_other haFc
      obtain ⟨hcFc, hfc⟩ := hstep_compl haFc hcne hkac
      exact Finset.mem_image.mpr ⟨c, hcFc, hfc⟩
    have hFc_eq : Fᶜ.image f = Fᶜ :=
      (Finset.eq_of_subset_of_card_le hFc_sub Finset.card_image_le).symm
    have hFc_nonempty : Fᶜ.Nonempty := by
      have hex_notS : ∃ e : EdgeIdx k, e ∉ S := by
        by_contra hall; push Not at hall
        exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨e, he⟩ := hex_notS
      exact ⟨e.1.2, Finset.mem_compl.mpr fun hmem ↦ he ((Finset.mem_filter.mp hmem).2 e rfl)⟩
    -- Therefore `F = ∅`.
    have hF_empty : F = ∅ := by
      by_contra hF_ne
      obtain ⟨a, haF, c, hcFc, hkac⟩ :=
        exists_cross_edge_of_irreducible hf.irreducible (Finset.nonempty_iff_ne_empty.mpr hF_ne)
          hFc_nonempty
      have hca_S : (⟨(c, a), (hsym _ _).mp hkac⟩ : EdgeIdx k) ∈ S :=
        (Finset.mem_filter.mp haF).2 _ rfl
      have hfc_eq : f c = a := (hf_uniq (Finset.mem_compl.mp hcFc) hca_S rfl).symm
      have hfc_mem : f c ∈ Fᶜ := hFc_eq ▸ Finset.mem_image_of_mem f hcFc
      exact (Finset.mem_compl.mp hfc_mem) (hfc_eq ▸ haF)
    -- Now `Fᶜ = univ`, so `f` is a bijection on `Fin n` and `k a c ≠ 0 ↔ c = f a ∨ f c = a`.
    have hFc_univ : Fᶜ = Finset.univ := by rw [hF_empty]; simp
    have hf_surj : Function.Surjective f := fun a ↦ by
      have ha : a ∈ Finset.univ.image f := by
        rw [← hFc_univ, hFc_eq, hFc_univ]; exact Finset.mem_univ a
      obtain ⟨c, _, hfc⟩ := Finset.mem_image.mp ha
      exact ⟨c, hfc⟩
    have hf_bij : Function.Bijective f :=
      ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
    have hf_k1_all : ∀ a : Fin n, k a (f a) = 1 := fun a ↦
      hf_k1 (Finset.mem_compl.mp (hFc_univ ▸ Finset.mem_univ a))
    have hk_iff_f : ∀ a c : Fin n, k a c ≠ 0 ↔ c = f a ∨ f c = a := fun a c ↦ by
      constructor
      · intro hkac
        by_cases hcf : c = f a
        · exact Or.inl hcf
        · exact Or.inr (hstep_compl (hFc_univ ▸ Finset.mem_univ a) hcf hkac).2
      · rintro (rfl | hfc)
        · rw [hf_k1_all a]; exact one_ne_zero
        · obtain ⟨c', hc'ne, hkac'⟩ := hex_other (hFc_univ ▸ Finset.mem_univ a)
          have hfc' := (hstep_compl (hFc_univ ▸ Finset.mem_univ a) hc'ne hkac').2
          have hcc' : c = c' := hf_bij.1 (hfc.trans hfc'.symm)
          exact hcc' ▸ hkac'
    -- `f` acts as a single `n`-cycle on `Fin n`.
    obtain ⟨v₀⟩ := hf.nonempty_fin
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ Fin.elim0 (hn0 ▸ v₀)
    have horbit_all : ∀ x : Fin n, ∃ m : ℕ, f^[m] v₀ = x := fun x ↦ by
      let _ : Quiver (Fin n) := (k.map (Nat.cast : ℕ → ℝ)).toQuiver
      obtain ⟨p, hp⟩ := hf.irreducible.connected v₀ x
      -- Preimage step along `f` also preserves the orbit since `f` has finite order.
      have hex_inv_iter : ∀ y : Fin n, ∃ t : ℕ, f^[t] (f y) = y := fun y ↦ by
        have hnot_inj : ¬ Function.Injective (fun j : ℕ ↦ f^[j] y) := fun hinj ↦
          not_finite_iff_infinite.mpr inferInstance (Finite.of_injective _ hinj)
        rw [Function.Injective] at hnot_inj; push Not at hnot_inj
        obtain ⟨i, j, hij, hne⟩ := hnot_inj
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
          have hfd : f^[d + 1] y = y := by
            have h1 : f^[i] (f^[d + 1] y) = f^[i] y := by
              rw [← Function.iterate_add_apply, show i + (d + 1) = i + d + 1 by omega]
              exact hij.symm
            exact (hf_bij.1.iterate i) h1
          exact ⟨d, by rw [← Function.iterate_succ_apply]; exact hfd⟩
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
          have hfd : f^[d + 1] y = y := by
            have h1 : f^[j] (f^[d + 1] y) = f^[j] y := by
              rw [← Function.iterate_add_apply, show j + (d + 1) = j + d + 1 by omega]
              exact hij
            exact (hf_bij.1.iterate j) h1
          exact ⟨d, by rw [← Function.iterate_succ_apply]; exact hfd⟩
      clear hp hf
      induction p with
      | nil => exact ⟨0, rfl⟩
      | @cons u v _ step ih =>
        obtain ⟨m, hm⟩ := ih
        have hkuv : k u v ≠ 0 := (Nat.cast_pos.mp (step.down : (0 : ℝ) < (k u v : ℝ))).ne'
        rcases (hk_iff_f u v).mp hkuv with rfl | hfv
        · exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm]⟩
        · obtain ⟨t, ht⟩ := hex_inv_iter v
          exact ⟨t + m, by rw [Function.iterate_add_apply, hm, ← hfv, ht]⟩
    -- Build the cyclic relabeling `σ : Equiv.Perm (Fin n)` with `σ i = f^[i.1] v₀`.
    let σFun : Fin n → Fin n := fun i ↦ f^[i.1] v₀
    have hσ_surj : Function.Surjective σFun := fun x ↦ by
      -- Take minimal `m` with `f^[m] v₀ = x`; if `m ≥ n`, pigeonhole gives a smaller `m`.
      have hmem_ex : ∃ m : ℕ, f^[m] v₀ = x := horbit_all x
      let m := Nat.find hmem_ex
      have hm_eq : f^[m] v₀ = x := Nat.find_spec hmem_ex
      have hm_lt : m < n := by
        by_contra hge; push Not at hge
        have hnot_inj : ¬ Function.Injective (fun i : Fin (m + 1) ↦ f^[i.1] v₀) := fun hinj ↦ by
          have hcard := Fintype.card_le_of_injective _ hinj
          simp only [Fintype.card_fin] at hcard; omega
        rw [Function.Injective] at hnot_inj; push Not at hnot_inj
        obtain ⟨i, j, hij, hne⟩ := hnot_inj
        have hij_ne : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
        wlog hlt : i.1 < j.1 generalizing i j
        · exact this j i hij.symm hne.symm hij_ne.symm (by omega)
        have hstep : f^[j.1 - i.1] v₀ = v₀ := by
          have h1 : f^[i.1] (f^[j.1 - i.1] v₀) = f^[i.1] v₀ := by
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]; exact hij.symm
          exact (hf_bij.1.iterate i.1) h1
        have hred : f^[m - (j.1 - i.1)] v₀ = x :=
          calc f^[m - (j.1 - i.1)] v₀
              = f^[m - (j.1 - i.1)] (f^[j.1 - i.1] v₀) := by rw [hstep]
            _ = f^[m - (j.1 - i.1) + (j.1 - i.1)] v₀ := (Function.iterate_add_apply f _ _ v₀).symm
            _ = f^[m] v₀ := by rw [show m - (j.1 - i.1) + (j.1 - i.1) = m by omega]
            _ = x := hm_eq
        have hlt_m : m - (j.1 - i.1) < m := by omega
        exact Nat.find_min hmem_ex hlt_m hred
      exact ⟨⟨m, hm_lt⟩, hm_eq⟩
    have hσ_bij : Function.Bijective σFun :=
      ⟨Finite.injective_iff_surjective.mpr hσ_surj, hσ_surj⟩
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σFun hσ_bij
    have hfn_eq : f^[n] v₀ = v₀ := by
      obtain ⟨i, hi⟩ := hσ_surj (f^[n] v₀)
      by_cases hi0 : i.1 = 0
      · simpa [σFun, hi0] using hi.symm
      · have hle : i.1 ≤ n := i.2.le
        have hper : f^[n - i.1] v₀ = v₀ := by
          have h1 : f^[i.1] (f^[n - i.1] v₀) = f^[i.1] v₀ := by
            rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle]; exact hi.symm
          exact (hf_bij.1.iterate i.1) h1
        have h0_eq : σ ⟨n - i.1, by omega⟩ = σ ⟨0, hn_pos⟩ := hper
        have hidx := congrArg Fin.val (σ.injective h0_eq)
        dsimp only at hidx; omega
    have hf_σ : ∀ i : Fin n, f (σ i) = σ ⟨(i.1 + 1) % n, Nat.mod_lt _ hn_pos⟩ := fun i ↦ by
      change f (f^[i.1] v₀) = f^[((i.1 + 1) % n)] v₀
      rw [← Function.iterate_succ_apply' f i.1 v₀, Nat.succ_eq_add_one]
      by_cases hlt : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : i.1 + 1 = n := by omega
        rw [heq, Nat.mod_self, hfn_eq]; rfl
    -- Conclude `IsSimplyCyclic k`, contradicting `hnc`.
    apply hnc
    rw [isSimplyCyclic_def]
    refine ⟨σ, ?_⟩
    rw [isSimplyCyclicLiteral_def (fun a b ↦ k (σ a) (σ b))]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · rw [Nat.pos_iff_ne_zero, hk_iff_f, isPlusAdj_def, isMinusAdj_def]
      constructor
      · rintro (h1 | h2)
        · left
          have h := σ.injective (h1.trans (hf_σ i))
          exact (congrArg Fin.val h).symm
        · right
          have h := σ.injective ((hf_σ j).symm.trans h2)
          exact congrArg Fin.val h
      · rintro (h1 | h2)
        · left
          rw [hf_σ i]; exact congrArg σ (Fin.ext h1.symm)
        · right
          rw [hf_σ j]; exact congrArg σ (Fin.ext h2)
    · rintro ⟨a, b, _, _, hab_plus, _, h2, _⟩
      rw [isPlusAdj_def] at hab_plus
      have hb_eq : σ b = f (σ a) := by
        rw [hf_σ a]; exact congrArg σ (Fin.ext hab_plus.symm)
      rw [hb_eq, hf_k1_all (σ a)] at h2; omega
  -- Since `S = univ`, `Reach` connects all edge pairs, and `starStep_exists_out` gives `TransGen`.
  intro e₁ e₂
  obtain ⟨e₁', hstep⟩ := starStep_exists_out hsym e₁ (hdeg e₁.1.1)
  have hwalk : Reach e₁' e₂ := hS_strong (hS_eq_univ ▸ Finset.mem_univ _)
    (hS_eq_univ ▸ Finset.mem_univ _)
  exact Relation.TransGen.head' hstep hwalk

/-- Irreducibility of the unweighted non-backtracking matrix $\bar{\boldsymbol{M}}$ when
$\mathbf{k}$ is feasible, every class has degree at least $2$, and the class graph is not simply
cyclic. -/
theorem unweightedNonBacktrackingMatrix_isIrreducible {α : Fin n → ℚ}
    (hf : IsFeasibleMultiregular k α) (hdeg : ∀ a : Fin n, 2 ≤ classDeg k a)
    (hnc : ¬ IsSimplyCyclic k) :
    (unweightedNonBacktrackingMatrix k).IsIrreducible :=
  matrix_isIrreducible_of_starWalk_transGen (unweightedNonBacktrackingMatrix_nonneg k)
    (isStarStep_iff_unweighted_pos hf.k_ne_zero_iff) (starWalk_transGen_all hf hdeg hnc)

/-- Irreducibility of the weighted non-backtracking matrix $\boldsymbol{M}$ when $\mathbf{k}$ is
feasible, $\boldsymbol{\beta}$ is ferromagnetic, every class has degree at least $2$, and the class
graph is not simply cyclic. -/
theorem nonBacktrackingMatrix_isIrreducible {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hdeg : ∀ a : Fin n, 2 ≤ classDeg k a) (hnc : ¬ IsSimplyCyclic k) :
    (nonBacktrackingMatrix k β).IsIrreducible :=
  matrix_isIrreducible_of_starWalk_transGen (nonBacktrackingMatrix_nonneg k hβ.nonneg)
    (isStarStep_iff_nonBacktracking_pos hf.k_ne_zero_iff hβ) (starWalk_transGen_all hf hdeg hnc)

end NonBacktrackingIrreducibility

end Papers.arxiv_2403_14307
