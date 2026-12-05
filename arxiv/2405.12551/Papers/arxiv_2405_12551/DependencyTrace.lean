module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Pantelis, "RA: A machine based rational
   agent, Part 1", arXiv:2405.12551, https://arxiv.org/abs/2405.12551. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Defs
public import CslibFrontier.Algorithms.Lean.DFS.Basic
public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation
import Cslib.Foundations.Relation.Termination
import CslibFrontier.Foundations.Data.List.EraseDups
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Dedup

/-!
# Theorem Connection Lists, Dependency-Tracing Fixpoint Algorithm, and Proof Independence

Formalizes the theorem connection list (`tcl[k]`), the dependency-tracing fixpoint algorithm,
and the proof-independence criterion from Section 5 of G. Pantelis,
*"RA: A machine based rational agent, Part 1"* (`arXiv:2405.12551`, `paper.md:136-159`):

- One outer pass `traceStep` faithfully matching `paper.md:148-151`
  (`c := b; do i = 1 to len[b]: c := unique[conclst[c tcl[b[i]]]]`) using first-occurrence
  `List.eraseDups` (`CslibFrontier.Foundations.Data.List.EraseDups`).
- Fuel-indexed loop `traceLoop` and dependency tracer `traceDeps` matching `paper.md:146-155`.
- Exact termination and convergence (`traceLoop_fixpoint`), full characterization of output
  membership as transitive dependency reachability (`mem_traceDeps_iff`:
  `y ∈ traceDeps tcl k ↔ Relation.TransGen (Edge tcl) k y`, `paper.md:157`), and equivalence with
  depth-first search (`mem_traceDeps_iff_mem_dfs_visited`).
- Proof independence (`IsIndependent tcl k := k ∉ traceDeps tcl k`, `paper.md:157`), global
  acyclicity, termination, and topological ordering via `Cslib.Foundations.Relation` and
  `CslibFrontier.Algorithms.Lean.DFS.TopologicalSort`.
- Mutual circular dependence (`not_isIndependent_of_mutual_dep`, `paper.md:136`), the
  single-entry update acyclicity criterion (`acyclic_update_iff`, `paper.md:132, 136, 159`),
  and a counterexample showing why right-to-left `List.dedup` oscillates on a 2-cycle whereas
  first-occurrence `List.eraseDups` converges (`rightDedupStep_oscillates_twoCycle`).
-/

public section

namespace Papers.arxiv_2405_12551

open Cslib.Algorithms.Lean.DFS

section TraceAlgorithm

variable {ι : Type*} [DecidableEq ι]

/-- One outer iteration of Pantelis's dependency-tracing algorithm (Section 5, `paper.md:148-151`):
starting from `c := b`, appends `tcl[x]` for each `x ∈ b` while deduplicating in
first-occurrence order (`unique[conclst[c tcl[b[i]]]]`). -/
def traceStep (tcl : ι → List ι) (b : List ι) : List ι :=
  b.foldl (fun c x ↦ (c ++ tcl x).eraseDups) b

/-- Bounded execution of the `do ... if b = c exit; b := c` fixpoint loop
(Section 5, `paper.md:147-154`). -/
def traceLoop (tcl : ι → List ι) : ℕ → List ι → List ι
  | 0, b => b
  | n + 1, b =>
    let c := traceStep tcl b
    if b = c then b else traceLoop tcl n c

/-- Tracing back all dependencies of the proof of IEP `k` over a finite label type `ι`
(Section 5, `paper.md:144-157`). Fuel `Fintype.card ι + 1` is proved sufficient for exact
convergence to the fixpoint `b = c`. -/
def traceDeps [Fintype ι] (tcl : ι → List ι) (k : ι) : List ι :=
  traceLoop tcl (Fintype.card ι + 1) (tcl k)

/-- The proof of IEP `k` is independent when `k` is not an element of its traced dependency
list `traceDeps tcl k` (Section 5, `paper.md:157`). -/
def IsIndependent [Fintype ι] (tcl : ι → List ι) (k : ι) : Prop :=
  k ∉ traceDeps tcl k

instance instDecidableIsIndependent [Fintype ι] (tcl : ι → List ι) (k : ι) :
    Decidable (IsIndependent tcl k) :=
  inferInstanceAs (Decidable (k ∉ traceDeps tcl k))

private theorem mem_foldl_traceStep_iff (tcl : ι → List ι) (l init : List ι) (y : ι) :
    y ∈ l.foldl (fun c x ↦ (c ++ tcl x).eraseDups) init ↔ y ∈ init ∨ ∃ x ∈ l, Edge tcl x y := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, List.mem_eraseDups, List.mem_append, List.mem_cons]
    constructor
    · rintro ((hy | hya) | ⟨x, hxt, hxy⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨a, Or.inl rfl, hya⟩
      · exact Or.inr ⟨x, Or.inr hxt, hxy⟩
    · rintro (hy | ⟨x, rfl | hxt, hxy⟩)
      · exact Or.inl (Or.inl hy)
      · exact Or.inl (Or.inr hxy)
      · exact Or.inr ⟨x, hxt, hxy⟩

/-- Membership after one outer pass `traceStep`: elements already in `b` plus all direct
dependencies of elements in `b`. -/
theorem mem_traceStep_iff (tcl : ι → List ι) (b : List ι) (y : ι) :
    y ∈ traceStep tcl b ↔ y ∈ b ∨ ∃ x ∈ b, Edge tcl x y :=
  mem_foldl_traceStep_iff tcl b b y

private theorem nodup_foldl_traceStep (tcl : ι → List ι) (l init : List ι)
    (h : init.Nodup ∨ l ≠ []) :
    (l.foldl (fun c x ↦ (c ++ tcl x).eraseDups) init).Nodup := by
  induction l generalizing init with
  | nil =>
    rcases h with hnd | hne
    · exact hnd
    · exact absurd rfl hne
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih ((init ++ tcl a).eraseDups) (Or.inl (List.nodup_eraseDups _))

/-- Every output of `traceStep` is duplicate-free. -/
theorem nodup_traceStep (tcl : ι → List ι) (b : List ι) :
    (traceStep tcl b).Nodup := by
  cases b with
  | nil => simp [traceStep]
  | cons a t => exact nodup_foldl_traceStep tcl (a :: t) (a :: t) (Or.inr (List.cons_ne_nil a t))

omit [DecidableEq ι] in
private theorem foldl_eraseDupsBy_prefix (r : ι → ι → Bool) (l acc : List ι) :
    acc <+: l.foldl (fun kept a ↦ if kept.any (r a) then kept else kept ++ [a]) acc := by
  induction l generalizing acc with
  | nil => exact List.prefix_refl acc
  | cons a t ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact ih acc
    · exact (List.prefix_append acc [a]).trans (ih (acc ++ [a]))

private theorem prefix_eraseDups_append {c : List ι} (hc : c.Nodup) (l : List ι) :
    c <+: (c ++ l).eraseDups := by
  change c <+: (c ++ l).eraseDupsBy (fun a b ↦ a == b)
  rw [List.eraseDupsBy_eq_foldl, List.foldl_append]
  have hfold : c.foldl (fun kept a ↦ if kept.any (fun b ↦ a == b) then kept else kept ++ [a]) [] =
      c.eraseDups := (List.eraseDupsBy_eq_foldl c).symm
  rw [hfold, List.eraseDups_eq_self.2 hc]
  exact foldl_eraseDupsBy_prefix (fun a b ↦ a == b) l c

private theorem prefix_foldl_traceStep (tcl : ι → List ι) (l init : List ι)
    (hinit : init.Nodup) :
    init <+: l.foldl (fun c x ↦ (c ++ tcl x).eraseDups) init := by
  induction l generalizing init with
  | nil => exact List.prefix_refl init
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact (prefix_eraseDups_append hinit (tcl a)).trans
      (ih _ (List.nodup_eraseDups _))

/-- On a duplicate-free list `b`, `traceStep` preserves `b` as a prefix. -/
theorem prefix_traceStep_of_nodup (tcl : ι → List ι) {b : List ι} (hb : b.Nodup) :
    b <+: traceStep tcl b :=
  prefix_foldl_traceStep tcl b b hb

/-- A duplicate-free list `b` is a fixpoint of `traceStep` iff it is closed under direct
dependencies `Edge tcl`. -/
theorem traceStep_eq_self_iff (tcl : ι → List ι) {b : List ι} (hb : b.Nodup) :
    traceStep tcl b = b ↔ ∀ x ∈ b, ∀ y, Edge tcl x y → y ∈ b := by
  constructor
  · intro heq x hx y hxy
    rw [← heq, mem_traceStep_iff]
    exact Or.inr ⟨x, hx, hxy⟩
  · intro hclosed
    have hpref : b <+: traceStep tcl b := prefix_traceStep_of_nodup tcl hb
    have hsub : (traceStep tcl b).toFinset ⊆ b.toFinset := by
      intro y hy
      rw [List.mem_toFinset, mem_traceStep_iff] at hy
      rw [List.mem_toFinset]
      rcases hy with hyb | ⟨x, hxb, hxy⟩
      · exact hyb
      · exact hclosed x hxb y hxy
    have hlen : (traceStep tcl b).length ≤ b.length := by
      rw [← List.toFinset_card_of_nodup (nodup_traceStep tcl b), ← List.toFinset_card_of_nodup hb]
      exact Finset.card_le_card hsub
    exact (hpref.eq_of_length (le_antisymm hpref.length_le hlen)).symm

private theorem card_toFinset_lt_traceStep_of_ne (tcl : ι → List ι) {b : List ι}
    (hb : b.Nodup) (hne : b ≠ traceStep tcl b) :
    b.toFinset.card < (traceStep tcl b).toFinset.card := by
  have hpref : b <+: traceStep tcl b := prefix_traceStep_of_nodup tcl hb
  have hle : b.toFinset.card ≤ (traceStep tcl b).toFinset.card :=
    Finset.card_le_card fun x hx ↦
      List.mem_toFinset.2 ((mem_traceStep_iff tcl b x).2 (Or.inl (List.mem_toFinset.1 hx)))
  refine Nat.lt_of_le_of_ne hle fun hcard ↦ hne ?_
  have hlen : b.length = (traceStep tcl b).length := by
    rw [← List.toFinset_card_of_nodup hb, ← List.toFinset_card_of_nodup (nodup_traceStep tcl b)]
    exact hcard
  exact hpref.eq_of_length hlen

private theorem traceLoop_of_fixpoint (tcl : ι → List ι) {b : List ι}
    (hfix : traceStep tcl b = b) (n : ℕ) :
    traceLoop tcl n b = b := by
  induction n with
  | zero => rfl
  | succ n _ => simp [traceLoop, hfix]

private theorem mem_traceLoop_of_mem (tcl : ι → List ι) (n : ℕ) (b : List ι) {x : ι}
    (hx : x ∈ b) : x ∈ traceLoop tcl n b := by
  induction n generalizing b with
  | zero => exact hx
  | succ n ih =>
    simp only [traceLoop]
    split_ifs
    · exact hx
    · exact ih (traceStep tcl b) ((mem_traceStep_iff tcl b x).2 (Or.inl hx))

private theorem mem_traceLoop_le_reflTransGen (tcl : ι → List ι) (n : ℕ) (b : List ι) {y : ι}
    (hy : y ∈ traceLoop tcl n b) :
    ∃ x ∈ b, Relation.ReflTransGen (Edge tcl) x y := by
  induction n generalizing b with
  | zero => exact ⟨y, hy, .refl⟩
  | succ n ih =>
    simp only [traceLoop] at hy
    split_ifs at hy with hbc
    · exact ⟨y, hy, .refl⟩
    · obtain ⟨z, hz, hzy⟩ := ih (traceStep tcl b) hy
      rcases (mem_traceStep_iff tcl b z).1 hz with hzb | ⟨x, hxb, hxz⟩
      · exact ⟨z, hzb, hzy⟩
      · exact ⟨x, hxb, .head hxz hzy⟩

private theorem traceLoop_fixpoint_of_nodup [Fintype ι] (tcl : ι → List ι) :
    ∀ (n : ℕ) (b : List ι), b.Nodup → Fintype.card ι - b.toFinset.card ≤ n →
      traceStep tcl (traceLoop tcl n b) = traceLoop tcl n b ∧
      (traceLoop tcl n b).Nodup ∧
      ∀ m, n ≤ m → traceLoop tcl m b = traceLoop tcl n b := by
  intro n
  induction n with
  | zero =>
    intro b hb hle
    have hcard : Fintype.card ι ≤ b.toFinset.card := Nat.sub_eq_zero_iff_le.1 (Nat.le_zero.1 hle)
    have huniv : b.toFinset = Finset.univ :=
      Finset.eq_univ_of_card b.toFinset (le_antisymm (Finset.card_le_univ _) hcard)
    have hfix : traceStep tcl b = b := (traceStep_eq_self_iff tcl hb).2 fun _ _ y _ ↦ by
      rw [← List.mem_toFinset, huniv]
      exact Finset.mem_univ y
    exact ⟨hfix, hb, fun m _ ↦ traceLoop_of_fixpoint tcl hfix m⟩
  | succ n ih =>
    intro b hb hle
    simp only [traceLoop]
    split_ifs with hbc
    · have hfix : traceStep tcl b = b := hbc.symm
      exact ⟨hfix, hb, fun m _ ↦ traceLoop_of_fixpoint tcl hfix m⟩
    · have hlt : b.toFinset.card < (traceStep tcl b).toFinset.card :=
        card_toFinset_lt_traceStep_of_ne tcl hb hbc
      have hcard_le : (traceStep tcl b).toFinset.card ≤ Fintype.card ι := Finset.card_le_univ _
      have hsub : Fintype.card ι - (traceStep tcl b).toFinset.card ≤ n := by omega
      obtain ⟨hfix, hnd, hstab⟩ := ih (traceStep tcl b) (nodup_traceStep tcl b) hsub
      refine ⟨hfix, hnd, fun m hm ↦ ?_⟩
      cases m with
      | zero => exact absurd hm (Nat.not_succ_le_zero n)
      | succ m =>
        simp only [traceLoop, hbc, ↓reduceIte]
        exact hstab m (Nat.le_of_succ_le_succ hm)

/-- **Termination and Convergence Theorem**: For any initial list `b` (even with duplicates),
`traceLoop tcl n b` converges to a duplicate-free fixpoint `b = c` once
`Fintype.card ι + 1 ≤ n`, and remains unchanged for all larger iteration budgets
(Section 5, `paper.md:144-157`). -/
theorem traceLoop_fixpoint [Fintype ι] (tcl : ι → List ι) (b : List ι)
    {n : ℕ} (hn : Fintype.card ι + 1 ≤ n) :
    traceStep tcl (traceLoop tcl n b) = traceLoop tcl n b ∧
    (traceLoop tcl n b).Nodup ∧
    ∀ m, n ≤ m → traceLoop tcl m b = traceLoop tcl n b := by
  cases n with
  | zero => exact absurd hn (Nat.not_succ_le_zero _)
  | succ n =>
    have hn' : Fintype.card ι ≤ n := Nat.le_of_succ_le_succ hn
    simp only [traceLoop]
    split_ifs with hbc
    · have hfix : traceStep tcl b = b := hbc.symm
      have hnd : b.Nodup := hbc ▸ nodup_traceStep tcl b
      exact ⟨hfix, hnd, fun m _ ↦ traceLoop_of_fixpoint tcl hfix m⟩
    · have hsub : Fintype.card ι - (traceStep tcl b).toFinset.card ≤ n :=
        le_trans (Nat.sub_le _ _) hn'
      obtain ⟨hfix, hnd, hstab⟩ :=
        traceLoop_fixpoint_of_nodup tcl n (traceStep tcl b) (nodup_traceStep tcl b) hsub
      refine ⟨hfix, hnd, fun m hm ↦ ?_⟩
      cases m with
      | zero => exact absurd hm (Nat.not_succ_le_zero n)
      | succ m =>
        simp only [traceLoop, hbc, ↓reduceIte]
        exact hstab m (Nat.le_of_succ_le_succ hm)

/-- The converged output `traceDeps tcl k` is duplicate-free. -/
theorem nodup_traceDeps [Fintype ι] (tcl : ι → List ι) (k : ι) :
    (traceDeps tcl k).Nodup :=
  (traceLoop_fixpoint tcl (tcl k) le_rfl).2.1

/-- The converged output `traceDeps tcl k` is a fixpoint of `traceStep` (`b = c`). -/
theorem traceStep_traceDeps [Fintype ι] (tcl : ι → List ι) (k : ι) :
    traceStep tcl (traceDeps tcl k) = traceDeps tcl k :=
  (traceLoop_fixpoint tcl (tcl k) le_rfl).1

/-- **Main Algorithm Soundness & Completeness Theorem** (Section 5, `paper.md:144-157`):
Upon convergence, `traceDeps tcl k` contains precisely the labels `y` reachable from `k` by one
or more direct theorem-connection-list edges (`Relation.TransGen (Edge tcl) k y`). -/
theorem mem_traceDeps_iff [Fintype ι] (tcl : ι → List ι) (k y : ι) :
    y ∈ traceDeps tcl k ↔ Relation.TransGen (Edge tcl) k y := by
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := mem_traceLoop_le_reflTransGen tcl (Fintype.card ι + 1) (tcl k) hy
    exact Relation.TransGen.head' hx hxy
  · intro h
    induction h with
    | single hky =>
      exact mem_traceLoop_of_mem tcl (Fintype.card ι + 1) (tcl k) hky
    | tail _ hzy ih =>
      have hfix := traceStep_traceDeps tcl k
      rw [← hfix, mem_traceStep_iff]
      exact Or.inr ⟨_, ih, hzy⟩

/-- Equivalence between Pantelis's fixpoint dependency tracer and `CslibFrontier`'s verified
depth-first search `dfs`. -/
theorem mem_traceDeps_iff_mem_dfs_visited [Fintype ι] (tcl : ι → List ι) (k y : ι) :
    y ∈ traceDeps tcl k ↔ y ∈ (dfs tcl (Fintype.card ι) (tcl k)).visited := by
  rw [mem_traceDeps_iff, mem_dfs_visited_iff le_rfl]
  constructor
  · intro h
    cases h with
    | single hky => exact ⟨y, hky, .refl⟩
    | tail hkz hzy =>
      obtain ⟨x, hkx, hxz⟩ := Relation.TransGen.head'_iff.1 hkz
      exact ⟨x, hkx, hxz.tail hzy⟩
  · rintro ⟨x, hkx, hxy⟩
    exact Relation.TransGen.head' hkx hxy

/-! ## Proof independence, acyclicity, termination, and topological order -/

/-- Proof independence of `k` holds iff `k` has no nonempty dependency cycle back to itself
(Section 5, `paper.md:157`). -/
theorem isIndependent_iff_not_transGen [Fintype ι] (tcl : ι → List ι) (k : ι) :
    IsIndependent tcl k ↔ ¬ Relation.TransGen (Edge tcl) k k := by
  simp [IsIndependent, mem_traceDeps_iff]

/-- Every IEP has an independent proof iff the theorem-connection-list dependency relation is
acyclic (`Cslib`'s `Relation.Acyclic`). -/
theorem forall_isIndependent_iff_acyclic [Fintype ι] (tcl : ι → List ι) :
    (∀ k, IsIndependent tcl k) ↔ Relation.Acyclic (Edge tcl) := by
  constructor
  · intro h
    exact ⟨fun k hk ↦ (isIndependent_iff_not_transGen tcl k).1 (h k) hk⟩
  · intro h k
    exact (isIndependent_iff_not_transGen tcl k).2 (h.irrefl k)

omit [DecidableEq ι] in
/-- If a ranking function `rank : ι → ℕ` strictly decreases along every direct dependency edge,
then `Edge tcl` is acyclic. -/
theorem acyclic_of_rank {tcl : ι → List ι} (rank : ι → ℕ)
    (hrank : ∀ u v, Edge tcl u v → rank v < rank u) :
    Relation.Acyclic (Edge tcl) := by
  have htrans : ∀ u v, Relation.TransGen (Edge tcl) u v → rank v < rank u := by
    intro u v h
    induction h with
    | single huv => exact hrank _ _ huv
    | tail _ hvw ih => exact lt_trans (hrank _ _ hvw) ih
  exact ⟨fun x hxx ↦ Nat.lt_irrefl (rank x) (htrans x x hxx)⟩

private theorem transGen_of_chain {α : Type*} {r : α → α → Prop} {f : ℕ → α}
    (hf : ∀ n, r (f n) (f (n + 1))) (i : ℕ) :
    ∀ d, Relation.TransGen r (f i) (f (i + d + 1))
  | 0 => .single (hf i)
  | d + 1 => (transGen_of_chain hf i d).tail (hf (i + d + 1))

/-- On a finite type, acyclicity (`Relation.Acyclic`) is equivalent to termination /
well-foundedness (`Relation.Terminating` from `Cslib`). -/
theorem acyclic_iff_terminating {α : Type*} [Finite α] (r : α → α → Prop) :
    Relation.Acyclic r ↔ Relation.Terminating r := by
  constructor
  · intro hacyc
    rw [Relation.Terminating.iff_isEmpty_chain]
    refine ⟨fun ⟨f, hf⟩ ↦ ?_⟩
    obtain ⟨i, j, hij, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hstep := transGen_of_chain hf i (j - i - 1)
      have hidx : i + (j - i - 1) + 1 = j := by omega
      rw [hidx, ← hfeq] at hstep
      exact hacyc.irrefl (f i) hstep
    · have hstep := transGen_of_chain hf j (i - j - 1)
      have hidx : j + (i - j - 1) + 1 = i := by omega
      rw [hidx, hfeq] at hstep
      exact hacyc.irrefl (f j) hstep
  · exact Relation.Terminating.to_acyclic

/-- Global proof independence is equivalent to termination (`Relation.Terminating`) of
dependency tracing. -/
theorem forall_isIndependent_iff_terminating [Fintype ι] (tcl : ι → List ι) :
    (∀ k, IsIndependent tcl k) ↔ Relation.Terminating (Edge tcl) :=
  (forall_isIndependent_iff_acyclic tcl).trans (acyclic_iff_terminating (Edge tcl))

/-- Global proof independence is equivalent to the existence of a topological ordering of the
IEP dependency graph (`CslibFrontier`'s `IsTopologicalOrder`). -/
theorem forall_isIndependent_iff_exists_topologicalOrder [Fintype ι] (tcl : ι → List ι) :
    (∀ k, IsIndependent tcl k) ↔ ∃ l, IsTopologicalOrder tcl l :=
  (forall_isIndependent_iff_acyclic tcl).trans acyclic_iff_exists_isTopologicalOrder

/-- Global proof independence holds iff `CslibFrontier`'s `topologicalSort` produces a valid
topological order over `Finset.univ.toList`. -/
theorem forall_isIndependent_iff_topologicalSort [Fintype ι] (tcl : ι → List ι) :
    (∀ k, IsIndependent tcl k) ↔ IsTopologicalOrder tcl (topologicalSort tcl Finset.univ.toList) :=
  (forall_isIndependent_iff_acyclic tcl).trans
    (isTopologicalOrder_topologicalSort_iff (fun v ↦ Finset.mem_toList.2 (Finset.mem_univ v))).symm

/-- **Mutual Circular Dependence** (Section 5, `paper.md:136`): if `j` is traced as a dependency
of `k` and `k` is traced as a dependency of `j`, then neither proof is independent and `k, j`
are strongly connected (`StronglyConnected`). -/
theorem not_isIndependent_of_mutual_dep [Fintype ι] {tcl : ι → List ι} {k j : ι}
    (hkj : j ∈ traceDeps tcl k) (hjk : k ∈ traceDeps tcl j) :
    ¬ IsIndependent tcl k ∧ ¬ IsIndependent tcl j ∧ StronglyConnected tcl k j := by
  have h1 : Relation.TransGen (Edge tcl) k j := (mem_traceDeps_iff tcl k j).1 hkj
  have h2 : Relation.TransGen (Edge tcl) j k := (mem_traceDeps_iff tcl j k).1 hjk
  refine ⟨?_, ?_, h1.to_reflTransGen, h2.to_reflTransGen⟩
  · rw [isIndependent_iff_not_transGen]
    exact fun h ↦ h (h1.trans h2)
  · rw [isIndependent_iff_not_transGen]
    exact fun h ↦ h (h2.trans h1)

/-- Distinct strongly connected IEPs cannot have independent proofs. -/
theorem not_isIndependent_of_stronglyConnected_ne [Fintype ι] {tcl : ι → List ι} {k j : ι}
    (hne : k ≠ j) (hsc : StronglyConnected tcl k j) :
    ¬ IsIndependent tcl k ∧ ¬ IsIndependent tcl j := by
  have h1 : Relation.TransGen (Edge tcl) k j :=
    (Relation.reflTransGen_iff_eq_or_transGen.1 hsc.1).resolve_left hne.symm
  have h2 : Relation.TransGen (Edge tcl) j k :=
    (Relation.reflTransGen_iff_eq_or_transGen.1 hsc.2).resolve_left hne
  have hm := not_isIndependent_of_mutual_dep
    ((mem_traceDeps_iff tcl k j).2 h1) ((mem_traceDeps_iff tcl j k).2 h2)
  exact ⟨hm.1, hm.2.1⟩

/-! ## Single-entry proof update acyclicity criterion (Section 5, `paper.md:132, 136, 159`) -/

omit [DecidableEq ι] in
/-- Auxiliary lemma: any path to `k` starting from `a ≠ k` in `r₁` that agrees with `r₂` away
from `k` yields a path to `k` in `r₂` (by taking the first visit to `k`). -/
private theorem transGen_to_target_of_agree_away {r₁ r₂ : ι → ι → Prop} {k : ι}
    (hagree : ∀ u v, u ≠ k → r₁ u v → r₂ u v) {a b : ι}
    (h : Relation.TransGen r₁ a b) :
    b = k → a ≠ k → Relation.TransGen r₂ a k := by
  refine Relation.TransGen.head_induction_on h ?_ ?_
  · intro x hxb hb hx
    subst hb
    exact .single (hagree _ _ hx hxb)
  · intro x y hxy _ ih hb hx
    by_cases hy : y = k
    · subst hy
      exact .single (hagree _ _ hx hxy)
    · exact .head (hagree _ _ hx hxy) (ih hb hy)

/-- **Independence of an Updated Proof**: Replacing `tcl[k]` by `L` yields an independent proof
of `k` iff no `y ∈ L` equals `k` or transitively depends on `k` under the prior `tcl`. -/
theorem isIndependent_update_iff [Fintype ι] (tcl : ι → List ι) (k : ι) (L : List ι) :
    IsIndependent (Function.update tcl k L) k ↔ ∀ y ∈ L, y ≠ k ∧ k ∉ traceDeps tcl y := by
  rw [isIndependent_iff_not_transGen]
  constructor
  · intro hind y hyL
    have hky : Edge (Function.update tcl k L) k y := by
      change y ∈ Function.update tcl k L k
      simpa using hyL
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact hind (.single hky)
    · intro hdep
      have hne : y ≠ k := fun heq ↦ by subst heq; exact hind (.single hky)
      have hyk_old : Relation.TransGen (Edge tcl) y k := (mem_traceDeps_iff tcl y k).1 hdep
      have hyk_new : Relation.TransGen (Edge (Function.update tcl k L)) y k :=
        transGen_to_target_of_agree_away
          (fun u v hu huv ↦ by
            change v ∈ Function.update tcl k L u
            rwa [Function.update_of_ne hu])
          hyk_old rfl hne
      exact hind (.head hky hyk_new)
  · intro hall hcyc
    obtain ⟨y, hky, hyk⟩ := Relation.TransGen.head'_iff.1 hcyc
    have hyL : y ∈ L := by
      change y ∈ Function.update tcl k L k at hky
      simpa using hky
    obtain ⟨hne, hnotdep⟩ := hall y hyL
    have hyk_trans : Relation.TransGen (Edge (Function.update tcl k L)) y k :=
      (Relation.reflTransGen_iff_eq_or_transGen.1 hyk).resolve_left hne.symm
    have hyk_old : Relation.TransGen (Edge tcl) y k :=
      transGen_to_target_of_agree_away
        (fun u v hu huv ↦ by
          change v ∈ Function.update tcl k L u at huv
          rwa [Function.update_of_ne hu] at huv)
        hyk_trans rfl hne
    exact hnotdep ((mem_traceDeps_iff tcl y k).2 hyk_old)

private theorem transGen_of_update_avoiding {tcl : ι → List ι} {k : ι} {L : List ι} {a b : ι}
    (h : Relation.TransGen (Edge (Function.update tcl k L)) a b) :
    Relation.TransGen (Edge tcl) a b ∨
      (Relation.ReflTransGen (Edge (Function.update tcl k L)) a k ∧
       Relation.ReflTransGen (Edge (Function.update tcl k L)) k b) := by
  induction h with
  | @single v hab =>
    by_cases ha : a = k
    · subst ha
      exact Or.inr ⟨.refl, .single hab⟩
    · left
      refine .single ?_
      change v ∈ Function.update tcl k L a at hab
      rwa [Function.update_of_ne ha] at hab
  | @tail v w hab hbc ih =>
    rcases ih with hold | ⟨hak, hkv⟩
    · by_cases hv : v = k
      · subst hv
        exact Or.inr ⟨hab.to_reflTransGen, .single hbc⟩
      · left
        refine hold.tail ?_
        change w ∈ Function.update tcl k L v at hbc
        rwa [Function.update_of_ne hv] at hbc
    · exact Or.inr ⟨hak, hkv.tail hbc⟩

/-- **Single-Entry Update Acyclicity Criterion** (Section 5, `paper.md:132, 136, 159`):
Starting from a globally acyclic connection-list map `tcl`, updating `tcl[k] := L` (whether `k`
was in `ud`, in `ax`, or replacing a proof in `th`) preserves global acyclicity iff the updated
proof of `k` is independent (`k ∉ traceDeps (Function.update tcl k L) k`). -/
theorem acyclic_update_iff [Fintype ι] {tcl : ι → List ι} (hacyc : Relation.Acyclic (Edge tcl))
    (k : ι) (L : List ι) :
    Relation.Acyclic (Edge (Function.update tcl k L)) ↔
      IsIndependent (Function.update tcl k L) k := by
  constructor
  · intro hnew
    exact (forall_isIndependent_iff_acyclic _).2 hnew k
  · intro hind
    refine ⟨fun x hxx ↦ ?_⟩
    rcases transGen_of_update_avoiding hxx with hold | ⟨hxk, hkx⟩
    · exact hacyc.irrefl x hold
    · have hkk : Relation.TransGen (Edge (Function.update tcl k L)) k k := by
        cases hxk with
        | refl => exact hxx
        | tail hxk' hstep =>
          have hxk_t : Relation.TransGen (Edge (Function.update tcl k L)) x k :=
            Relation.TransGen.tail' hxk' hstep
          rcases Relation.reflTransGen_iff_eq_or_transGen.1 hkx with rfl | hkx_t
          · exact hxk_t
          · exact hkx_t.trans hxk_t
      exact (isIndependent_iff_not_transGen _ k).1 hind hkk

/-- Combining `acyclic_update_iff` and `isIndependent_update_iff`: updating `tcl[k] := L` in an
acyclic system keeps the entire system acyclic iff no `y ∈ L` equals `k` or transitively
depends on `k`. -/
theorem acyclic_update_iff_forall [Fintype ι] {tcl : ι → List ι}
    (hacyc : Relation.Acyclic (Edge tcl)) (k : ι) (L : List ι) :
    Relation.Acyclic (Edge (Function.update tcl k L)) ↔
      ∀ y ∈ L, y ≠ k ∧ k ∉ traceDeps tcl y :=
  (acyclic_update_iff hacyc k L).trans (isIndependent_update_iff tcl k L)

/-! ## Necessity of first-occurrence deduplication on cyclic graphs -/

/-- Variant of `traceStep` using right-to-left `List.dedup` (keeping the last occurrence rather
than the first occurrence). -/
def rightDedupStep (tcl : ι → List ι) (b : List ι) : List ι :=
  b.foldl (fun c x ↦ (c ++ tcl x).dedup) b

/-- On the 2-cycle `tcl 0 = [1]`, `tcl 1 = [0]` over `Fin 2`, right-to-left `List.dedup`
oscillates `[1, 0] ↦ [0, 1] ↦ [1, 0]` and never satisfies the `b = c` exit condition, whereas
first-occurrence `traceStep` (`List.eraseDups`) converges immediately at `[1, 0]`. -/
theorem rightDedupStep_oscillates_twoCycle :
    let tcl : Fin 2 → List (Fin 2) := fun i ↦ if i = 0 then [1] else [0]
    rightDedupStep tcl [1, 0] = [0, 1] ∧
    rightDedupStep tcl [0, 1] = [1, 0] ∧
    traceStep tcl [1, 0] = [1, 0] ∧
    traceDeps tcl 0 = [1, 0] := by
  decide

end TraceAlgorithm

end Papers.arxiv_2405_12551
