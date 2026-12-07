module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estevão F. Borel, Aldo Procacci, Rémy
   Sanchis, Roger W. C. Silva, "Anisotropic Ising model in d+s dimensions", arXiv:2404.07079
   (v2), https://arxiv.org/abs/2404.07079v2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07079.ConsistentPaths

/-!
# Greedy Backbone Extraction and Exact Fiber Characterization

Odd-current edge set $\Gamma_\eta$, greedy step selection $\preceq$, deterministic backbone map
$\Omega(\eta) \in C_{xy}(U)$ for currents $\eta$ with $\partial\eta = \{x\} \triangle \{y\}$,
and exact characterization of the fibers $\{\eta : \Omega(\eta) = p\}$.

## Main declarations
- `Papers.arxiv_2404_07079.oddEdges`,
  `Papers.arxiv_2404_07079.greedyStep`,
  `Papers.arxiv_2404_07079.backboneAux`,
  `Papers.arxiv_2404_07079.backbone`,
  `Papers.arxiv_2404_07079.backbone_mem_consistentPaths`,
  `Papers.arxiv_2404_07079.backbone_eq_iff`.

## Source correspondence
In `BPSS-07-04-2024.tex` (`arXiv:2404.07079v2`):
- Section 3: odd-current graph $\Gamma_\eta$, greedy backbone construction
  $\Omega(\eta)$, and parity characterization of $\{\eta : \Omega(\eta) = \omega\}$.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2404_07079

open Combinatorics.Grid Finset ProbabilityTheory SimpleGraph

section GreedyBackbone

/-- Set $\Gamma_\eta$ of undirected edges in $U$ carrying odd current $\eta_b$. -/
noncomputable def oddEdges {d s N : ℕ} (U : Finset (Edge d s N)) (η : Edge d s N → ℕ) :
    Finset (Sym2 (BoxSite d s N)) :=
  (edgePairSet U).filter fun b ↦ Odd (pairCurrent U η b)

/-- Definitional unfolding of `oddEdges`. -/
lemma oddEdges_def {d s N : ℕ} (U : Finset (Edge d s N)) (η : Edge d s N → ℕ) :
    oddEdges U η = (edgePairSet U).filter fun b ↦ Odd (pairCurrent U η b) := rfl

/-- Membership characterization for `oddEdges U η`. -/
@[simp, grind =] lemma mem_oddEdges {d s N : ℕ} {U : Finset (Edge d s N)}
    {η : Edge d s N → ℕ} {b : Sym2 (BoxSite d s N)} :
    b ∈ oddEdges U η ↔ b ∈ edgePairSet U ∧ Odd (pairCurrent U η b) := by
  simp [oddEdges_def]

/-- No element of `oddEdges U η` is a self-loop (`IsDiag`). -/
lemma not_isDiag_of_mem_oddEdges {d s N : ℕ} {U : Finset (Edge d s N)}
    {η : Edge d s N → ℕ} {b : Sym2 (BoxSite d s N)} (hb : b ∈ oddEdges U η) :
    ¬ b.IsDiag := by
  obtain ⟨e, _, rfl⟩ := mem_edgePairSet.mp (mem_oddEdges.mp hb).1
  exact not_isDiag_edgeEnds e

private def edgeSetDegree {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) (v : V) :
    ℕ :=
  (E.filter fun b ↦ v ∈ b).card

private def edgeSetReachable {V : Type*} (E : Finset (Sym2 V)) : V → V → Prop :=
  Relation.ReflTransGen fun u w ↦ s(u, w) ∈ E

private lemma even_sum_filter_odd_of_even_sum {α : Type*} (S : Finset α) (f : α → ℕ)
    (heven : Even (∑ x ∈ S, f x)) : Even (S.filter fun x ↦ Odd (f x)).card := by
  have hmod : (∑ x ∈ S, f x) % 2 = (S.filter fun x ↦ Odd (f x)).card % 2 := by
    rw [Finset.sum_nat_mod, Finset.card_filter, Finset.sum_nat_mod]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : Odd (f x)
    · simp [hx, Nat.odd_iff.mp hx]
    · simp [hx, Nat.even_iff.mp (Nat.not_odd_iff_even.mp hx)]
  rw [Nat.even_iff] at heven ⊢
  omega

private lemma even_sum_edgeSetDegree_component {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (hloopless : ∀ b ∈ E, ¬ b.IsDiag) (x : V) :
    Even (∑ v ∈ Finset.univ.filter (fun v ↦ @decide (edgeSetReachable E x v)
      (Classical.dec _) = true), edgeSetDegree E v) := by
  classical
  let C : Finset V := Finset.univ.filter fun v ↦
    @decide (edgeSetReachable E x v) (Classical.dec _) = true
  have hmemC : ∀ v : V, v ∈ C ↔ edgeSetReachable E x v := fun v ↦ by
    simp [C]
  have hclosed : ∀ v ∈ C, ∀ w : V, s(v, w) ∈ E → w ∈ C := fun v hv w hadj ↦
    (hmemC w).mpr (Relation.ReflTransGen.tail ((hmemC v).mp hv) hadj)
  have hsum : (∑ v ∈ C, edgeSetDegree E v) =
      ∑ b ∈ E, ∑ v ∈ C, (if v ∈ b then 1 else 0) := by
    simp_rw [edgeSetDegree, Finset.card_filter]
    exact Finset.sum_comm
  rw [hsum]
  refine Finset.even_sum (fun b ↦ ∑ v ∈ C, if v ∈ b then 1 else 0) fun b hb ↦ ?_
  have hdiag := hloopless b hb
  induction b using Sym2.ind with
  | _ a c =>
    have hac : a ≠ c := fun h ↦ hdiag (Sym2.mk_isDiag_iff.mpr h)
    by_cases ha : a ∈ C
    · have hc : c ∈ C := hclosed a ha c (by simpa using hb)
      have heq : (∑ v ∈ C, if v ∈ s(a, c) then 1 else 0) = 2 := by
        rw [← Finset.sum_filter]
        have hfilt : (C.filter fun v ↦ v ∈ s(a, c)) = {a, c} := by
          ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨And.right, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
        rw [hfilt, Finset.sum_pair hac]
      rw [heq]; exact even_two
    · have hc : c ∉ C := fun hc' ↦ ha (hclosed c hc' a (by simpa [Sym2.eq_swap] using hb))
      have heq : (∑ v ∈ C, if v ∈ s(a, c) then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hnot : v ∉ s(a, c) := by
          simp only [Sym2.mem_iff]; rintro (rfl | rfl) <;> contradiction
        simp [hnot]
      rw [heq]; exact Even.zero

private lemma odd_edgeSetDegree_oddEdges_iff {d s N : ℕ} (U : Finset (Edge d s N))
    (η : Edge d s N → ℕ) (hsupp : ∀ e ∉ U, η e = 0) (v : BoxSite d s N) :
    Odd (edgeSetDegree (oddEdges U η) v) ↔ Odd (currentDegree Edge.ends η v) := by
  classical
  have hcard : edgeSetDegree (oddEdges U η) v =
      (U.filter fun e : Edge d s N ↦ v ∈ e.ends ∧ Odd (η e)).card := by
    rw [edgeSetDegree]
    refine Finset.card_bij
      (fun b hb ↦ Classical.choose
        (mem_edgePairSet.mp (mem_oddEdges.mp (Finset.mem_filter.mp hb).1).1))
      (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ heq ↦ ?_) (fun e he ↦ ?_)
    · have hb' := Finset.mem_filter.mp hb
      have hspec := Classical.choose_spec (mem_edgePairSet.mp (mem_oddEdges.mp hb'.1).1)
      refine Finset.mem_filter.mpr ⟨hspec.1, hspec.2.symm ▸ hb'.2, ?_⟩
      have hp := (mem_oddEdges.mp hb'.1).2
      rw [← hspec.2, pairCurrent_edgeEnds hspec.1] at hp
      exact hp
    · have hspec₁ := Classical.choose_spec
        (mem_edgePairSet.mp (mem_oddEdges.mp (Finset.mem_filter.mp hb₁).1).1)
      have hspec₂ := Classical.choose_spec
        (mem_edgePairSet.mp (mem_oddEdges.mp (Finset.mem_filter.mp hb₂).1).1)
      rw [← hspec₁.2, ← hspec₂.2, heq]
    · obtain ⟨heU, hv, hodd⟩ := Finset.mem_filter.mp he
      have hbmem : e.ends ∈ (oddEdges U η).filter fun b ↦ v ∈ b := by
        refine Finset.mem_filter.mpr ⟨mem_oddEdges.mpr ⟨mem_edgePairSet.mpr ⟨e, heU, rfl⟩, ?_⟩, hv⟩
        rw [pairCurrent_edgeEnds heU]; exact hodd
      refine ⟨e.ends, hbmem, edgeEnds_injective ?_⟩
      exact (Classical.choose_spec
        (mem_edgePairSet.mp (mem_oddEdges.mp (Finset.mem_filter.mp hbmem).1).1)).2
  have hcur : currentDegree Edge.ends η v =
      ∑ e ∈ U.filter (fun e : Edge d s N ↦ v ∈ e.ends), η e := by
    rw [currentDegree_def, ← Finset.sum_subset (Finset.subset_univ U) fun e _ he ↦ by
      simp [hsupp e he], Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    obtain ⟨e', he'_ends⟩ := e
    induction e' using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := fun hab ↦ by
        subst hab
        exact not_isDiag_edgeEnds ⟨s(a, a), he'_ends⟩ (Sym2.mk_isDiag_iff.mpr rfl)
      simp only [edgeIncidence_mk, Sym2.mem_iff]
      by_cases hva : a = v <;> by_cases hvb : b = v
      · exact (hne (hva.trans hvb.symm)).elim
      · simp [hva, hvb]
      · simp [hva, hvb]
      · have hnot : ¬ (v = a ∨ v = b) := by rintro (rfl | rfl) <;> contradiction
        simp [hva, hvb, hnot]
  rw [hcard, hcur, Nat.odd_iff]
  have hmod : (∑ e ∈ U.filter (fun e : Edge d s N ↦ v ∈ e.ends), η e) % 2 =
      ((U.filter fun e : Edge d s N ↦ v ∈ e.ends).filter fun e ↦ Odd (η e)).card % 2 := by
    rw [Finset.sum_nat_mod, Finset.card_filter, Finset.sum_nat_mod]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hx : Odd (η e)
    · simp [hx, Nat.odd_iff.mp hx]
    · simp [hx, Nat.even_iff.mp (Nat.not_odd_iff_even.mp hx)]
  rw [← Finset.filter_filter, ← hmod, ← Nat.odd_iff]

private lemma odd_edgeSetDegree_erase_iff {V : Type*} [DecidableEq V]
    (E : Finset (Sym2 V)) {a b : V} (hab : a ≠ b) (he : s(a, b) ∈ E) (v : V) :
    Odd (edgeSetDegree (E.erase s(a, b)) v) ↔
      (Odd (edgeSetDegree E v) ↔ ¬ (v = a ∨ v = b)) := by
  have hfilt : (E.erase s(a, b)).filter (fun e ↦ v ∈ e) =
      (E.filter fun e ↦ v ∈ e).erase s(a, b) := by
    ext e; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [edgeSetDegree, edgeSetDegree, hfilt]
  by_cases hv : v = a ∨ v = b
  · have hmem : s(a, b) ∈ E.filter fun e ↦ v ∈ e := by
      refine Finset.mem_filter.mpr ⟨he, ?_⟩
      rcases hv with rfl | rfl <;> simp
    have hcard : ((E.filter fun e ↦ v ∈ e).erase s(a, b)).card + 1 =
        (E.filter fun e ↦ v ∈ e).card := Finset.card_erase_add_one hmem
    simp only [hv, not_true_eq_false, iff_false]
    rw [← hcard, Nat.odd_add_one, not_not]
  · have hnmem : s(a, b) ∉ E.filter fun e ↦ v ∈ e := by
      simp only [Finset.mem_filter, Sym2.mem_iff]; tauto
    rw [Finset.erase_eq_of_notMem hnmem]
    simp [hv]

private lemma pathEdges_append_singleton {d s N : ℕ} :
    ∀ (q : List (BoxSite d s N)) (hq : q ≠ []) (w : BoxSite d s N),
      pathEdges (q ++ [w]) = pathEdges q ++ [s(q.getLast hq, w)]
  | [], hq, _ => (hq rfl).elim
  | [a], _, w => by simp [pathEdges_def]
  | a :: b :: tl, _, w => by
    have ih := pathEdges_append_singleton (b :: tl) (List.cons_ne_nil _ _) w
    simpa [pathEdges_def] using ih

private lemma take_succ_eq_append {α : Type*} :
    ∀ (l : List α) (m : ℕ) (hm : m < l.length), l.take (m + 1) = l.take m ++ [l[m]]
  | [], _, hm => by simp at hm
  | _ :: _, 0, _ => by simp
  | a :: tl, m + 1, hm => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
    exact congrArg (a :: ·) (take_succ_eq_append tl m (Nat.lt_of_succ_lt_succ hm))

private lemma exists_append_singleton {α : Type*} :
    ∀ (l : List α), l ≠ [] → ∃ (q : List α) (w : α), l = q ++ [w]
  | [], hl => (hl rfl).elim
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: tl, _ =>
    let ⟨q, w, h⟩ := exists_append_singleton (b :: tl) (List.cons_ne_nil _ _)
    ⟨a :: q, w, congrArg (a :: ·) h⟩

private lemma nodup_pathEdges_of_step_consistent {d s N : ℕ} {p : List (BoxSite d s N)}
    (hstep : ∀ (k : ℕ) (hk : k + 1 < p.length),
      s(p[k], p[k + 1]) ∉ pathCanceled (p.take (k + 1))) :
    (pathEdges p).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  rintro ⟨i, hi⟩ ⟨k, hk⟩ heq
  simp only at heq
  have hlen : (pathEdges p).length = p.length - 1 := by cases p <;> simp [pathEdges_def]
  have hi' : i + 1 < p.length := by omega
  have hk' : k + 1 < p.length := by omega
  have hget : ∀ (m : ℕ) (hm : m + 1 < p.length) (hm' : m < (pathEdges p).length),
      (pathEdges p)[m]'hm' = s(p[m], p[m + 1]) := by
    intro m hm _; cases p with
    | nil => simp at hm
    | cons _ _ => simp [pathEdges_def]
  rw [hget i hi' hi, hget k hk' hk] at heq
  suffices h : ∀ a b : ℕ, ∀ (ha : a + 1 < p.length) (hb : b + 1 < p.length),
      a < b → s(p[a], p[a + 1]) ≠ s(p[b], p[b + 1]) by
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · exact (h i k hi' hk' hlt heq).elim
    · rfl
    · exact (h k i hk' hi' hgt heq.symm).elim
  intro a b _ hb hab heq'
  apply hstep b hb
  rw [mem_pathCanceled_iff]
  refine ⟨a, by simp [List.length_take]; omega, ?_⟩
  simp only [List.getElem_take]
  rw [← heq']
  exact self_mem_canceledBy p[a] p[a + 1]

private lemma odd_edgeSetDegree_sdiff_pathEdges {d s N : ℕ} (U : Finset (Edge d s N))
    (η : Edge d s N → ℕ) (hsupp : ∀ e ∉ U, η e = 0) {x y : BoxSite d s N}
    (hsrc : subCurrentSources η = symmDiff {x} {y}) :
    ∀ (p : List (BoxSite d s N)) (z : BoxSite d s N),
      p.head? = some x → p.getLast? = some z →
      (∀ i (hi : i + 1 < p.length), p[i] ≠ y) →
      (pathEdges p).Nodup →
      (pathEdges p).toFinset ⊆ oddEdges U η →
      ∀ v : BoxSite d s N,
        Odd (edgeSetDegree (oddEdges U η \ (pathEdges p).toFinset) v) ↔
          v ∈ symmDiff ({z} : Finset (BoxSite d s N)) {y} := by
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ hh; simp at hh
  | append_singleton q w ih =>
    intro z hh hlast hnoty hnodup hsub v
    cases q with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq, List.getLast?_singleton]
        at hh hlast
      subst hh; subst hlast
      simp only [List.nil_append, pathEdges_def, List.tail_cons, List.zipWith_nil_right,
        List.toFinset_nil, Finset.sdiff_empty]
      rw [odd_edgeSetDegree_oddEdges_iff U η hsupp v, ← mem_currentSources_iff,
        ← subCurrentSources_def, hsrc]
    | cons a tl =>
      have hw : w = z := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w [])] at hlast
        exact Option.some.inj hlast
      subst hw
      let q' := a :: tl
      have hq'_len : q'.length = (a :: tl).length := rfl
      have hq_ne : q' ≠ [] := List.cons_ne_nil a tl
      have hq_head : q'.head? = some x := by simpa [q'] using hh
      have hq_last : q'.getLast? = some (q'.getLast hq_ne) := List.getLast?_eq_some_getLast hq_ne
      let u := q'.getLast hq_ne
      have hlt_q : q'.length - 1 < q'.length :=
        Nat.sub_lt (List.length_pos_of_ne_nil hq_ne) Nat.one_pos
      have hu_eq : q'[q'.length - 1]'hlt_q = u := (List.getLast_eq_getElem hq_ne).symm
      have hu_ne_y : u ≠ y := by
        rw [← hu_eq]
        have h1 := hnoty (q'.length - 1)
          (by simp only [List.length_append, List.length_singleton]; rw [← hq'_len]; omega)
        rw [List.getElem_append_left hlt_q] at h1
        exact h1
      have hpe_append : pathEdges (q' ++ [w]) = pathEdges q' ++ [s(u, w)] :=
        pathEdges_append_singleton q' hq_ne w
      have hnodup_q : (pathEdges q').Nodup := by
        rw [hpe_append] at hnodup; exact (List.nodup_append.mp hnodup).1
      have hnotmem_q : s(u, w) ∉ (pathEdges q').toFinset := by
        rw [hpe_append, List.nodup_append] at hnodup
        intro hm
        exact hnodup.2.2 s(u, w) (List.mem_toFinset.mp hm) s(u, w)
          (List.mem_singleton.mpr rfl) rfl
      have hsub_q : (pathEdges q').toFinset ⊆ oddEdges U η := by
        intro b hb; apply hsub; rw [hpe_append]; simp [List.mem_toFinset.mp hb]
      have huw_mem : s(u, w) ∈ oddEdges U η \ (pathEdges q').toFinset := by
        refine Finset.mem_sdiff.mpr ⟨hsub ?_, hnotmem_q⟩
        rw [hpe_append]; simp
      have huw_ne : u ≠ w := fun h ↦
        not_isDiag_of_mem_oddEdges (Finset.mem_sdiff.mp huw_mem).1
          (Sym2.mk_isDiag_iff.mpr h)
      have hsdiff_eq : oddEdges U η \ (pathEdges (q' ++ [w])).toFinset =
          (oddEdges U η \ (pathEdges q').toFinset).erase s(u, w) := by
        rw [hpe_append]
        ext b; simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
          insert_empty_eq, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_erase]
        tauto
      have hnoty_q : ∀ i (hi : i + 1 < q'.length), q'[i] ≠ y := by
        intro i hi
        have h1 := hnoty i
          (by simp only [List.length_append, List.length_singleton]; rw [← hq'_len]; omega)
        rw [List.getElem_append_left (by omega : i < q'.length)] at h1
        exact h1
      rw [hsdiff_eq, odd_edgeSetDegree_erase_iff _ huw_ne huw_mem v,
        ih u hq_head hq_last hnoty_q hnodup_q hsub_q v]
      simp only [Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hvu : v = u <;> by_cases hvw : v = w <;> by_cases hvy : v = y <;> simp_all

private structure GoodBackbonePrefix {d s N : ℕ} (U : Finset (Edge d s N))
    (x y : BoxSite d s N) (η : Edge d s N → ℕ) (p : List (BoxSite d s N)) : Prop where
  head_eq : p.head? = some x
  nonempty : p ≠ []
  not_y_init : ∀ (i : ℕ) (hi : i + 1 < p.length), p[i] ≠ y
  edges_odd : (pathEdges p).toFinset ⊆ oddEdges U η
  consistent : ∀ (k : ℕ) (hk : k + 1 < p.length),
    s(p[k], p[k + 1]) ∉ pathCanceled (p.take (k + 1))
  minimal : ∀ (k : ℕ) (hk : k + 1 < p.length) (u : BoxSite d s N),
    s(p[k], u) ∈ oddEdges U η \ (pathEdges (p.take (k + 1))).toFinset →
    stepOrder p[k] p[k + 1] ≤ stepOrder p[k] u

private lemma goodBackbonePrefix_singleton {d s N : ℕ} (U : Finset (Edge d s N))
    (x y : BoxSite d s N) (η : Edge d s N → ℕ) :
    GoodBackbonePrefix U x y η [x] where
  head_eq := rfl
  nonempty := List.cons_ne_nil x []
  not_y_init := fun _ hi ↦ by simp at hi
  edges_odd := by simp [pathEdges_def]
  consistent := fun _ hk ↦ by simp at hk
  minimal := fun _ hk ↦ by simp at hk

private lemma goodBackbonePrefix_length_le {d s N : ℕ} {U : Finset (Edge d s N)}
    {x y : BoxSite d s N} {η : Edge d s N → ℕ} {p : List (BoxSite d s N)}
    (hp : GoodBackbonePrefix U x y η p) : p.length ≤ U.card + 1 := by
  have hnodup := nodup_pathEdges_of_step_consistent hp.consistent
  have hsub : (pathEdges p).toFinset ⊆ edgePairSet U :=
    hp.edges_odd.trans (Finset.filter_subset _ _)
  have hcard : (pathEdges p).length ≤ U.card := by
    calc (pathEdges p).length = (pathEdges p).toFinset.card :=
          (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ (edgePairSet U).card := Finset.card_le_card hsub
      _ ≤ U.card := Finset.card_image_le
  have hlen : (pathEdges p).length = p.length - 1 := by cases p <;> simp [pathEdges_def]
  omega

private lemma exists_step_of_goodPrefix {d s N : ℕ} {U : Finset (Edge d s N)}
    {x y : BoxSite d s N} {η : Edge d s N → ℕ} (hsupp : ∀ e ∉ U, η e = 0)
    (hsrc : subCurrentSources η = symmDiff {x} {y}) {p : List (BoxSite d s N)}
    (hp : GoodBackbonePrefix U x y η p) (hlast_ne : p.getLast hp.nonempty ≠ y) :
    ∃ w : BoxSite d s N,
      s(p.getLast hp.nonempty, w) ∈ oddEdges U η \ (pathEdges p).toFinset := by
  let z := p.getLast hp.nonempty
  have hmem_sd : z ∈ symmDiff ({z} : Finset (BoxSite d s N)) {y} := by
    simp only [Finset.mem_symmDiff, Finset.mem_singleton]
    exact Or.inl ⟨trivial, hlast_ne⟩
  have hodd_z : Odd (edgeSetDegree (oddEdges U η \ (pathEdges p).toFinset) z) :=
    (odd_edgeSetDegree_sdiff_pathEdges U η hsupp hsrc p z hp.head_eq
      (List.getLast?_eq_some_getLast hp.nonempty) hp.not_y_init
      (nodup_pathEdges_of_step_consistent hp.consistent) hp.edges_odd z).mpr hmem_sd
  have hpos : 0 < ((oddEdges U η \ (pathEdges p).toFinset).filter fun b ↦ z ∈ b).card :=
    Nat.pos_of_ne_zero fun h0 ↦ by simp [edgeSetDegree, h0] at hodd_z
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  obtain ⟨hb_mem, hz_mem⟩ := Finset.mem_filter.mp hb
  induction b using Sym2.ind with
  | _ a c =>
    rcases Sym2.mem_iff.mp hz_mem with rfl | rfl
    · exact ⟨c, hb_mem⟩
    · exact ⟨a, by simpa [Sym2.eq_swap] using hb_mem⟩

/-- Deterministic greedy next vertex from `z` along the minimal remaining odd-current edge. -/
noncomputable def greedyStep {d s N : ℕ} (U : Finset (Edge d s N)) (η : Edge d s N → ℕ)
    (p : List (BoxSite d s N)) (z : BoxSite d s N) : BoxSite d s N := by
  classical
  let S := (Finset.univ.filter fun w : BoxSite d s N ↦
      s(z, w) ∈ oddEdges U η \ (pathEdges p).toFinset).image (stepOrder z)
  exact if hS : S.Nonempty then (stepOrder z).symm (S.min' hS) else z

private lemma greedyStep_spec {d s N : ℕ} {U : Finset (Edge d s N)} {η : Edge d s N → ℕ}
    {p : List (BoxSite d s N)} {z : BoxSite d s N}
    (hex : ∃ w : BoxSite d s N, s(z, w) ∈ oddEdges U η \ (pathEdges p).toFinset) :
    s(z, greedyStep U η p z) ∈ oddEdges U η \ (pathEdges p).toFinset ∧
      ∀ u : BoxSite d s N, s(z, u) ∈ oddEdges U η \ (pathEdges p).toFinset →
        stepOrder z (greedyStep U η p z) ≤ stepOrder z u := by
  classical
  let S := (Finset.univ.filter fun w : BoxSite d s N ↦
      s(z, w) ∈ oddEdges U η \ (pathEdges p).toFinset).image (stepOrder z)
  obtain ⟨w₀, hw₀⟩ := hex
  have hS : S.Nonempty := ⟨stepOrder z w₀, Finset.mem_image.mpr
    ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀⟩, rfl⟩⟩
  have hdef : greedyStep U η p z = (stepOrder z).symm (S.min' hS) := by
    simp only [greedyStep, S, hS, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · obtain ⟨w₁, hw₁, heq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
    have hw1_eq : greedyStep U η p z = w₁ := by
      rw [hdef, ← heq, Equiv.symm_apply_apply]
    rw [hw1_eq]
    exact (Finset.mem_filter.mp hw₁).2
  · intro u hu
    rw [hdef, Equiv.apply_symm_apply]
    exact Finset.min'_le S _ (Finset.mem_image.mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩, rfl⟩)

private lemma goodBackbonePrefix_step_aux {d s N : ℕ} {U : Finset (Edge d s N)}
    {x y : BoxSite d s N} {η : Edge d s N → ℕ} {p : List (BoxSite d s N)}
    (hp : GoodBackbonePrefix U x y η p) {z w : BoxSite d s N}
    (hz : z = p.getLast hp.nonempty) (hz_ne_y : z ≠ y)
    (hw_mem : s(z, w) ∈ oddEdges U η \ (pathEdges p).toFinset)
    (hw_min : ∀ u : BoxSite d s N,
      s(z, u) ∈ oddEdges U η \ (pathEdges p).toFinset → stepOrder z w ≤ stepOrder z u) :
    GoodBackbonePrefix U x y η (p ++ [w]) where
  head_eq := by
    cases p with
    | nil => exact (hp.nonempty rfl).elim
    | cons a tl => simpa using hp.head_eq
  nonempty := List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil w [])
  not_y_init := fun i hi ↦ by
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 1 < p.length
    · rw [List.getElem_append_left (by omega)]
      exact hp.not_y_init i hlt
    · have hi_eq : i = p.length - 1 := by omega
      subst hi_eq
      rw [List.getElem_append_left (Nat.sub_lt (List.length_pos_of_ne_nil hp.nonempty) Nat.one_pos),
        ← List.getLast_eq_getElem hp.nonempty, ← hz]
      exact hz_ne_y
  edges_odd := by
    rw [pathEdges_append_singleton p hp.nonempty w, List.toFinset_append, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq]
    intro b hb
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact hp.edges_odd hb1
    · rw [Finset.mem_singleton] at hb2
      rw [hb2, ← hz]
      exact (Finset.mem_sdiff.mp hw_mem).1
  consistent := fun k hk ↦ by
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hlt : k + 1 < p.length
    · have htake : (p ++ [w]).take (k + 1) = p.take (k + 1) :=
        List.take_append_of_le_length (by omega)
      rw [htake, List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      exact hp.consistent k hlt
    · have hk_eq : k = p.length - 1 := by omega
      subst hk_eq
      have htake : (p ++ [w]).take (p.length - 1 + 1) = p := by
        have h1 : p.length - 1 + 1 = p.length :=
          Nat.sub_add_cancel (List.length_pos_of_ne_nil hp.nonempty)
        rw [h1, List.take_left]
      rw [htake, List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hidx : p.length - 1 + 1 - p.length = 0 := by omega
      simp only [hidx, List.getElem_singleton, ← List.getLast_eq_getElem hp.nonempty, ← hz]
      intro hcanc
      obtain ⟨i, hi, hbi⟩ := (mem_pathCanceled_iff p s(z, w)).mp hcanc
      have hpi_eq : p[i] = z := by
        obtain ⟨u', hu', hu'_le⟩ := mem_canceledBy.mp hbi
        rcases Sym2.eq_iff.mp hu' with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact h1.symm
        · exfalso
          have hz_le : stepOrder p[i] z ≤ stepOrder p[i] p[i + 1] := h1 ▸ hu'_le
          have hmem_z : s(p[i], z) ∈ oddEdges U η \ (pathEdges (p.take (i + 1))).toFinset := by
            have hswap : s(p[i], z) = s(z, w) := by rw [← h2, Sym2.eq_swap]
            refine Finset.mem_sdiff.mpr ⟨hswap ▸ (Finset.mem_sdiff.mp hw_mem).1, fun hm ↦ ?_⟩
            apply (Finset.mem_sdiff.mp hw_mem).2
            rw [← hswap]
            obtain ⟨j, hj, hjeq⟩ :=
              (mem_pathEdges_iff (p.take (i + 1)) _).mp (List.mem_toFinset.mp hm)
            simp only [List.length_take] at hj
            simp only [List.getElem_take] at hjeq
            exact List.mem_toFinset.mpr ((mem_pathEdges_iff p _).mpr ⟨j, by omega, hjeq⟩)
          have hz_eq : z = p[i + 1] :=
            (stepOrder p[i]).injective (le_antisymm hz_le (hp.minimal i hi z hmem_z))
          have heq : s(z, w) = s(p[i], p[i + 1]) := by
            rw [hz_eq, h2, Sym2.eq_swap]
          apply (Finset.mem_sdiff.mp hw_mem).2
          rw [heq]
          exact List.mem_toFinset.mpr ((mem_pathEdges_iff p _).mpr ⟨i, hi, rfl⟩)
      have hbi' : s(z, w) ∈ canceledBy z p[i + 1] := by
        simpa [hpi_eq] using hbi
      have hne_step : s(z, w) ≠ s(z, p[i + 1]) := by
        intro heq
        apply (Finset.mem_sdiff.mp hw_mem).2
        rw [heq, ← hpi_eq]
        exact List.mem_toFinset.mpr ((mem_pathEdges_iff p _).mpr ⟨i, hi, rfl⟩)
      have hlt_ord : stepOrder z w < stepOrder z p[i + 1] :=
        stepOrder_lt_of_mem_canceledBy_ne hbi' hne_step
      have hmem_i : s(p[i], w) ∈ oddEdges U η \ (pathEdges (p.take (i + 1))).toFinset := by
        refine Finset.mem_sdiff.mpr ⟨?_, fun hm ↦ ?_⟩
        · rw [hpi_eq]; exact (Finset.mem_sdiff.mp hw_mem).1
        · apply (Finset.mem_sdiff.mp hw_mem).2
          obtain ⟨j, hj, hjeq⟩ :=
            (mem_pathEdges_iff (p.take (i + 1)) _).mp (List.mem_toFinset.mp hm)
          simp only [List.length_take] at hj
          simp only [List.getElem_take] at hjeq
          rw [← hpi_eq]
          exact List.mem_toFinset.mpr ((mem_pathEdges_iff p _).mpr ⟨j, by omega, hjeq⟩)
      rw [← hpi_eq] at hlt_ord
      exact not_lt_of_ge (hp.minimal i hi w hmem_i) hlt_ord
  minimal := fun k hk u hu ↦ by
    simp only [List.length_append, List.length_singleton] at hk
    by_cases hlt : k + 1 < p.length
    · have htake : (p ++ [w]).take (k + 1) = p.take (k + 1) :=
        List.take_append_of_le_length (by omega)
      rw [htake] at hu
      rw [List.getElem_append_left (by omega)] at hu
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      exact hp.minimal k hlt u hu
    · have hk_eq : k = p.length - 1 := by omega
      subst hk_eq
      have htake : (p ++ [w]).take (p.length - 1 + 1) = p := by
        have h1 : p.length - 1 + 1 = p.length :=
          Nat.sub_add_cancel (List.length_pos_of_ne_nil hp.nonempty)
        rw [h1, List.take_left]
      rw [htake] at hu
      rw [List.getElem_append_left (Nat.sub_lt (List.length_pos_of_ne_nil hp.nonempty) Nat.one_pos)]
        at hu ⊢
      rw [List.getElem_append_right (by omega : p.length ≤ p.length - 1 + 1)]
      have hidx : p.length - 1 + 1 - p.length = 0 := by omega
      simp only [hidx, List.getElem_singleton]
      rw [← List.getLast_eq_getElem hp.nonempty, ← hz] at hu ⊢
      exact hw_min u hu

private lemma goodBackbonePrefix_step {d s N : ℕ} {U : Finset (Edge d s N)}
    {x y : BoxSite d s N} {η : Edge d s N → ℕ} (hsupp : ∀ e ∉ U, η e = 0)
    (hsrc : subCurrentSources η = symmDiff {x} {y}) {p : List (BoxSite d s N)}
    (hp : GoodBackbonePrefix U x y η p) (hlast_ne : p.getLast hp.nonempty ≠ y) :
    GoodBackbonePrefix U x y η (p ++ [greedyStep U η p (p.getLast hp.nonempty)]) := by
  obtain ⟨hw_mem, hw_min⟩ := greedyStep_spec (exists_step_of_goodPrefix hsupp hsrc hp hlast_ne)
  exact goodBackbonePrefix_step_aux hp rfl hlast_ne hw_mem hw_min

/-- Fuel-bounded greedy backbone recursion starting from prefix `p`. -/
noncomputable def backboneAux {d s N : ℕ} (U : Finset (Edge d s N)) (y : BoxSite d s N)
    (η : Edge d s N → ℕ) : ℕ → List (BoxSite d s N) → List (BoxSite d s N)
  | 0, p => p
  | fuel + 1, p =>
    match p.getLast? with
    | none => p
    | some z =>
      if z = y then p
      else backboneAux U y η fuel (p ++ [greedyStep U η p z])

/-- Greedy backbone $\Omega_U(\eta)$ extracting a consistent path from $x$ to $y$ in $U$. -/
noncomputable def backbone {d s N : ℕ} (U : Finset (Edge d s N)) (x y : BoxSite d s N)
    (η : Edge d s N → ℕ) : List (BoxSite d s N) :=
  backboneAux U y η (U.card + 1) [x]

/-- Definitional unfolding of `backbone`. -/
lemma backbone_def {d s N : ℕ} (U : Finset (Edge d s N)) (x y : BoxSite d s N)
    (η : Edge d s N → ℕ) :
    backbone U x y η = backboneAux U y η (U.card + 1) [x] := rfl

private lemma backboneAux_spec {d s N : ℕ} {U : Finset (Edge d s N)}
    {x y : BoxSite d s N} {η : Edge d s N → ℕ} (hsupp : ∀ e ∉ U, η e = 0)
    (hsrc : subCurrentSources η = symmDiff {x} {y}) :
    ∀ (fuel : ℕ) (p : List (BoxSite d s N)), GoodBackbonePrefix U x y η p →
      U.card + 1 ≤ p.length + fuel →
      let q := backboneAux U y η fuel p
      GoodBackbonePrefix U x y η q ∧ q.getLast? = some y := by
  intro fuel
  induction fuel with
  | zero =>
    intro p hp hlen
    have hle := goodBackbonePrefix_length_le hp
    by_cases hlast : p.getLast hp.nonempty = y
    · simp only [backboneAux]
      exact ⟨hp, by rw [List.getLast?_eq_some_getLast hp.nonempty, hlast]⟩
    · exfalso
      have hle' := goodBackbonePrefix_length_le (goodBackbonePrefix_step hsupp hsrc hp hlast)
      simp only [List.length_append, List.length_singleton] at hle'
      omega
  | succ fuel ih =>
    intro p hp _hlen
    simp only [backboneAux]
    rw [List.getLast?_eq_some_getLast hp.nonempty]
    by_cases hlast : p.getLast hp.nonempty = y
    · simp only [hlast, ↓reduceIte]
      exact ⟨hp, by rw [List.getLast?_eq_some_getLast hp.nonempty, hlast]⟩
    · simp only [hlast, ↓reduceIte]
      refine ih _ (goodBackbonePrefix_step hsupp hsrc hp hlast) ?_
      simp only [List.length_append, List.length_singleton]
      omega

/-- Whenever $\partial\eta = \{x\} \triangle \{y\}$ and $\eta$ is supported on $U$, the greedy
backbone $\Omega(\eta)$ belongs to $C_{xy}(U)$. -/
theorem backbone_mem_consistentPaths {d s N : ℕ} {U : Finset (Edge d s N)}
    {x y : BoxSite d s N} {η : Edge d s N → ℕ} (hsupp : ∀ e ∉ U, η e = 0)
    (hsrc : subCurrentSources η = symmDiff {x} {y}) :
    backbone U x y η ∈ consistentPaths U x y := by
  obtain ⟨hq, hlast⟩ := backboneAux_spec hsupp hsrc (U.card + 1) [x]
    (goodBackbonePrefix_singleton U x y η) (by simp)
  rw [mem_consistentPaths]
  refine ⟨hq.head_eq, hlast, hq.not_y_init, fun k hk ↦ ⟨?_, hq.consistent k hk⟩⟩
  exact (mem_oddEdges.mp (hq.edges_odd (List.mem_toFinset.mpr
    ((mem_pathEdges_iff _ _).mpr ⟨k, hk, rfl⟩)))).1

private lemma goodBackbonePrefix_init {d s N : ℕ} {U : Finset (Edge d s N)}
    {x y : BoxSite d s N} {η : Edge d s N → ℕ} {q₀ : List (BoxSite d s N)} {w : BoxSite d s N}
    (hq : GoodBackbonePrefix U x y η (q₀ ++ [w])) (hq₀_ne : q₀ ≠ []) :
    GoodBackbonePrefix U x y η q₀ where
  head_eq := by
    cases q₀ with
    | nil => exact (hq₀_ne rfl).elim
    | cons a tl =>
      have h1 := hq.head_eq
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h1
      simp [h1]
  nonempty := hq₀_ne
  not_y_init := fun i hi ↦ by
    have h1 := hq.not_y_init i (by simp only [List.length_append, List.length_singleton]; omega)
    simpa [List.getElem_append_left (by omega : i < q₀.length)] using h1
  edges_odd := fun b hb ↦ by
    apply hq.edges_odd
    obtain ⟨i, hi, rfl⟩ := (mem_pathEdges_iff q₀ b).mp (List.mem_toFinset.mp hb)
    refine List.mem_toFinset.mpr ((mem_pathEdges_iff (q₀ ++ [w]) _).mpr
      ⟨i, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩)
    simp [List.getElem_append_left (by omega : i < q₀.length),
      List.getElem_append_left (by omega : i + 1 < q₀.length)]
  consistent := fun k hk ↦ by
    have h1 := hq.consistent k (by simp only [List.length_append, List.length_singleton]; omega)
    have htake : (q₀ ++ [w]).take (k + 1) = q₀.take (k + 1) :=
      List.take_append_of_le_length (by omega)
    rw [htake, List.getElem_append_left (by omega : k < q₀.length),
      List.getElem_append_left (by omega : k + 1 < q₀.length)] at h1
    exact h1
  minimal := fun k hk u hu ↦ by
    have h1 := hq.minimal k (by simp only [List.length_append, List.length_singleton]; omega) u ?_
    · simpa [List.getElem_append_left (by omega : k < q₀.length),
        List.getElem_append_left (by omega : k + 1 < q₀.length)] using h1
    · have htake : (q₀ ++ [w]).take (k + 1) = q₀.take (k + 1) :=
        List.take_append_of_le_length (by omega)
      rw [htake, List.getElem_append_left (by omega : k < q₀.length)]
      exact hu

private lemma step_eq_of_consistent_parity {d s N : ℕ} {U : Finset (Edge d s N)}
    {x y : BoxSite d s N} {η : Edge d s N → ℕ} {p : List (BoxSite d s N)}
    (hp : IsConsistentPath U x y p)
    (hodd : ∀ b ∈ pathEdges p, Odd (pairCurrent U η b))
    (heven : ∀ b ∈ pathCanceled p \ (pathEdges p).toFinset, Even (pairCurrent U η b))
    (m : ℕ) (hm : m + 1 < p.length) {w : BoxSite d s N}
    (hw_odd : s(p[m], w) ∈ oddEdges U η)
    (hw_not_take : s(p[m], w) ∉ (pathEdges (p.take (m + 1))).toFinset)
    (hw_min : ∀ u, s(p[m], u) ∈ oddEdges U η \ (pathEdges (p.take (m + 1))).toFinset →
      stepOrder p[m] w ≤ stepOrder p[m] u) :
    w = p[m + 1] := by
  have hp_mem : s(p[m], p[m + 1]) ∈ oddEdges U η \ (pathEdges (p.take (m + 1))).toFinset := by
    refine Finset.mem_sdiff.mpr ⟨mem_oddEdges.mpr ⟨(hp.2.2.2 m hm).1,
      hodd _ ((mem_pathEdges_iff p _).mpr ⟨m, hm, rfl⟩)⟩, fun hm' ↦ ?_⟩
    exact (hp.2.2.2 m hm).2 (mem_pathCanceled_of_mem_pathEdges (List.mem_toFinset.mp hm'))
  have hle1 : stepOrder p[m] w ≤ stepOrder p[m] p[m + 1] := hw_min p[m + 1] hp_mem
  by_contra hw_ne
  have hne_edge : s(p[m], w) ≠ s(p[m], p[m + 1]) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact hw_ne h
    · exact hw_ne (h2.trans h1)
  have hcanc_p : s(p[m], w) ∈ pathCanceled p :=
    (mem_pathCanceled_iff p _).mpr ⟨m, hm, mem_canceledBy.mpr ⟨w, rfl, hle1⟩⟩
  by_cases h_in_p : s(p[m], w) ∈ pathEdges p
  · obtain ⟨j, hj, hjeq⟩ := (mem_pathEdges_iff p _).mp h_in_p
    rcases lt_trichotomy j m with hjlt | rfl | hjgt
    · apply hw_not_take
      rw [List.mem_toFinset, mem_pathEdges_iff]
      refine ⟨j, by simp [List.length_take]; omega, ?_⟩
      simp only [List.getElem_take]; exact hjeq
    · exact hne_edge hjeq
    · apply (hp.2.2.2 j hj).2
      rw [mem_pathCanceled_iff]
      refine ⟨m, by simp [List.length_take]; omega, ?_⟩
      simp only [List.getElem_take, ← hjeq]
      exact mem_canceledBy.mpr ⟨w, rfl, hle1⟩
  · have hev := heven s(p[m], w)
      (Finset.mem_sdiff.mpr ⟨hcanc_p, List.mem_toFinset.not.mpr h_in_p⟩)
    exact Nat.not_odd_iff_even.mpr hev (mem_oddEdges.mp hw_odd).2

private lemma prefix_eq_take_of_good {d s N : ℕ} {U : Finset (Edge d s N)}
    {x y : BoxSite d s N} {η : Edge d s N → ℕ} {p q : List (BoxSite d s N)}
    (hp : IsConsistentPath U x y p)
    (hodd : ∀ b ∈ pathEdges p, Odd (pairCurrent U η b))
    (heven : ∀ b ∈ pathCanceled p \ (pathEdges p).toFinset, Even (pairCurrent U η b))
    (hq : GoodBackbonePrefix U x y η q) (hq_len : q.length ≤ p.length) :
    q = p.take q.length := by
  induction hlen : q.length generalizing q with
  | zero => simp [List.eq_nil_of_length_eq_zero hlen]
  | succ m ih =>
    cases m with
    | zero =>
      cases q with
      | nil => simp at hlen
      | cons a tl =>
        simp only [List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] at hlen
        subst hlen
        have ha : a = x := by simpa using hq.head_eq
        cases p with
        | nil => simp [isConsistentPath_def] at hp
        | cons b ptl =>
          have hb : b = x := by simpa [isConsistentPath_def] using hp.1
          simp [ha, hb]
    | succ m' =>
      obtain ⟨q₀, w, rfl⟩ := exists_append_singleton q hq.nonempty
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      have hlen_le : q₀.length + 1 ≤ p.length := by
        simpa only [List.length_append, List.length_singleton] using hq_len
      have hq₀_ne : q₀ ≠ [] := by intro hnil; subst hnil; simp at hlen
      have hq₀_eq : q₀ = p.take (m' + 1) :=
        ih (goodBackbonePrefix_init hq hq₀_ne) (by omega) hlen
      have hidx_m : m' + 1 < p.length := by omega
      have htake_succ : p.take (m' + 1 + 1) = p.take (m' + 1) ++ [p[m' + 1]] :=
        take_succ_eq_append p (m' + 1) hidx_m
      have hm'_lt_q₀ : m' < q₀.length := by omega
      have hz_eq : q₀[m']'hm'_lt_q₀ = p[m'] := by simp only [hq₀_eq, List.getElem_take]
      have hidx_l : (q₀ ++ [w])[m']'(by simp; omega) = p[m'] := by
        rw [List.getElem_append_left hm'_lt_q₀, hz_eq]
      have hidx_r : (q₀ ++ [w])[m' + 1]'(by simp; omega) = w := by
        rw [List.getElem_append_right (by omega : q₀.length ≤ m' + 1)]
        have h0 : m' + 1 - q₀.length = 0 := by omega
        simp [h0]
      have htake_q : (q₀ ++ [w]).take (m' + 1) = p.take (m' + 1) := by
        rw [List.take_append_of_le_length (by omega), hq₀_eq, List.take_take, Nat.min_self]
      have hw_odd : s(p[m'], w) ∈ oddEdges U η := by
        have hmem := hq.edges_odd (List.mem_toFinset.mpr
          ((mem_pathEdges_iff (q₀ ++ [w]) _).mpr ⟨m', by simp; omega, rfl⟩))
        rwa [hidx_l, hidx_r] at hmem
      have hw_not_take : s(p[m'], w) ∉ (pathEdges (p.take (m' + 1))).toFinset := by
        have h1 := hq.consistent m' (by simp; omega)
        rw [htake_q, hidx_l, hidx_r] at h1
        exact fun hm ↦ h1 (mem_pathCanceled_of_mem_pathEdges (List.mem_toFinset.mp hm))
      have hw_min : ∀ u, s(p[m'], u) ∈ oddEdges U η \ (pathEdges (p.take (m' + 1))).toFinset →
          stepOrder p[m'] w ≤ stepOrder p[m'] u := by
        intro u hu
        have h1 := hq.minimal m' (by simp; omega) u ?_
        · rw [hidx_l, hidx_r] at h1; exact h1
        · rw [htake_q, hidx_l]; exact hu
      have hw_eq : w = p[m' + 1] :=
        step_eq_of_consistent_parity hp hodd heven m' hidx_m hw_odd hw_not_take hw_min
      rw [hq₀_eq, htake_succ, hw_eq]

/-- **Exact characterization of the backbone fibers**: for any consistent path $p \in C_{xy}(U)$
and any current $\eta$ supported on $U$ with $\partial\eta = \{x\} \triangle \{y\}$,
$\Omega(\eta) = p$ if and only if $\eta_b$ is odd for every edge $b$ of $p$ and even for every
edge $b \in p^* \setminus p$. -/
theorem backbone_eq_iff {d s N : ℕ} {U : Finset (Edge d s N)} {x y : BoxSite d s N}
    {p : List (BoxSite d s N)} (hp : p ∈ consistentPaths U x y)
    {η : Edge d s N → ℕ} (hsupp : ∀ e ∉ U, η e = 0)
    (hsrc : subCurrentSources η = symmDiff {x} {y}) :
    backbone U x y η = p ↔
      (∀ b ∈ pathEdges p, Odd (pairCurrent U η b)) ∧
      (∀ b ∈ pathCanceled p \ (pathEdges p).toFinset, Even (pairCurrent U η b)) := by
  rw [mem_consistentPaths] at hp
  rw [backbone_def]
  obtain ⟨hq_good, hq_last⟩ := backboneAux_spec hsupp hsrc (U.card + 1) [x]
    (goodBackbonePrefix_singleton U x y η) (by simp)
  generalize hq_def : backboneAux U y η (U.card + 1) [x] = q at hq_good hq_last ⊢
  refine ⟨?_, ?_⟩
  · rintro rfl
    refine ⟨fun b hb ↦ (mem_oddEdges.mp (hq_good.edges_odd (List.mem_toFinset.mpr hb))).2, ?_⟩
    intro b hb
    obtain ⟨hbc, hbne⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨k, hk, hbk⟩ := (mem_pathCanceled_iff q b).mp hbc
    obtain ⟨w, rfl, hle⟩ := mem_canceledBy.mp hbk
    by_contra hnot_even
    have hodd_b : Odd (pairCurrent U η s(q[k], w)) := Nat.not_even_iff_odd.mp hnot_even
    by_cases hmem_U : s(q[k], w) ∈ edgePairSet U
    · have hne_step : s(q[k], w) ≠ s(q[k], q[k + 1]) := fun heq ↦
        hbne (List.mem_toFinset.mpr ((mem_pathEdges_iff q _).mpr ⟨k, hk, heq⟩))
      have hlt : stepOrder q[k] w < stepOrder q[k] q[k + 1] :=
        stepOrder_lt_of_mem_canceledBy_ne (mem_canceledBy.mpr ⟨w, rfl, hle⟩) hne_step
      have hnot_take : s(q[k], w) ∉ (pathEdges (q.take (k + 1))).toFinset := by
        intro hm
        apply hbne
        rw [List.mem_toFinset, mem_pathEdges_iff] at hm ⊢
        obtain ⟨j, hj, hjeq⟩ := hm
        simp only [List.length_take] at hj
        simp only [List.getElem_take] at hjeq
        exact ⟨j, by omega, hjeq⟩
      have hmin := hq_good.minimal k hk w
        (Finset.mem_sdiff.mpr ⟨mem_oddEdges.mpr ⟨hmem_U, hodd_b⟩, hnot_take⟩)
      exact not_lt_of_ge hmin hlt
    · rw [pairCurrent_eq_zero_of_notMem hmem_U] at hodd_b
      exact Nat.not_odd_zero hodd_b
  · rintro ⟨hodd, heven⟩
    by_cases hle : q.length ≤ p.length
    · have htake := prefix_eq_take_of_good hp hodd heven hq_good hle
      by_cases hlt : q.length < p.length
      · exfalso
        have hidx : q.length - 1 < q.length :=
          Nat.sub_lt (List.length_pos_of_ne_nil hq_good.nonempty) Nat.one_pos
        have hlast_val : q[q.length - 1] = y := by
          rw [← List.getLast_eq_getElem hq_good.nonempty]
          exact Option.some.inj (List.getLast?_eq_some_getLast hq_good.nonempty ▸ hq_last)
        have hp_at : p[q.length - 1] = y := by
          have h1 := congrArg (fun l ↦ l[q.length - 1]?) htake
          simp only [List.getElem?_take, hidx, ↓reduceIte] at h1
          rw [List.getElem?_eq_getElem hidx,
            List.getElem?_eq_getElem (by omega : q.length - 1 < p.length),
            Option.some.injEq] at h1
          exact h1.symm.trans hlast_val
        exact hp.2.2.1 (q.length - 1) (by omega) hp_at
      · have heq_len : q.length = p.length := by omega
        simpa [heq_len, List.take_length] using htake
    · exfalso
      have h_all_eq : ∀ (m : ℕ), m ≤ p.length → p.take m = q.take m := by
        intro m hm
        induction m with
        | zero => simp
        | succ m' ihm =>
          have hm'_lt_p : m' < p.length := by omega
          have hm'_lt_q : m' < q.length := by omega
          rw [take_succ_eq_append p m' hm'_lt_p,
            take_succ_eq_append q m' hm'_lt_q, ihm (by omega)]
          congr 1; congr 1
          cases m' with
          | zero =>
            have hp0 : p[0] = x := by
              cases p with
              | nil => simp at hm'_lt_p
              | cons _ _ => simpa [isConsistentPath_def] using hp.1
            have hq0 : q[0] = x := by
              cases q with
              | nil => simp at hm'_lt_q
              | cons _ _ => simpa using hq_good.head_eq
            exact hp0.trans hq0.symm
          | succ m'' =>
            have htake_prev : p.take (m'' + 1) = q.take (m'' + 1) := ihm (by omega)
            have hidx_prev : p[m''] = q[m''] := by
              have h1 := congrArg (fun l ↦ l[m'']?) htake_prev
              simp only [List.getElem?_take, Nat.lt_succ_self m'', ↓reduceIte] at h1
              rw [List.getElem?_eq_getElem (by omega : m'' < p.length),
                List.getElem?_eq_getElem (by omega : m'' < q.length), Option.some.injEq] at h1
              exact h1
            have hp_mem : s(q[m''], p[m'' + 1]) ∈
                oddEdges U η \ (pathEdges (q.take (m'' + 1))).toFinset := by
              rw [← hidx_prev, ← htake_prev]
              refine Finset.mem_sdiff.mpr ⟨mem_oddEdges.mpr ⟨(hp.2.2.2 m'' hm'_lt_p).1,
                hodd _ ((mem_pathEdges_iff p _).mpr ⟨m'', hm'_lt_p, rfl⟩)⟩, fun hm ↦ ?_⟩
              exact (hp.2.2.2 m'' hm'_lt_p).2
                (mem_pathCanceled_of_mem_pathEdges (List.mem_toFinset.mp hm))
            have hq_odd : s(q[m''], q[m'' + 1]) ∈ oddEdges U η :=
              hq_good.edges_odd (List.mem_toFinset.mpr ((mem_pathEdges_iff q _).mpr
                ⟨m'', hm'_lt_q, rfl⟩))
            have hq_not_take : s(q[m''], q[m'' + 1]) ∉
                (pathEdges (q.take (m'' + 1))).toFinset := by
              intro hm
              exact hq_good.consistent m'' hm'_lt_q
                (mem_pathCanceled_of_mem_pathEdges (List.mem_toFinset.mp hm))
            rw [← hidx_prev] at hq_odd
            rw [← hidx_prev, ← htake_prev] at hq_not_take
            exact (step_eq_of_consistent_parity hp hodd heven m'' hm'_lt_p hq_odd hq_not_take
              (fun u hu ↦ by
                rw [hidx_prev]
                rw [hidx_prev, htake_prev] at hu
                exact hq_good.minimal m'' hm'_lt_q u hu)).symm
      have hp_pos : 0 < p.length := by
        cases p with
        | nil => simp [isConsistentPath_def] at hp
        | cons _ _ => simp
      have hp_last : p[p.length - 1] = y := by
        rw [← List.getLast_eq_getElem (List.ne_nil_of_length_pos hp_pos)]
        exact Option.some.inj (List.getLast?_eq_some_getLast _ ▸ hp.2.1)
      have htake_full := h_all_eq p.length le_rfl
      rw [List.take_length] at htake_full
      have hq_at : q[p.length - 1] = y := by
        have h1 := congrArg (fun l ↦ l[p.length - 1]?) htake_full
        simp only [List.getElem?_take, Nat.sub_lt hp_pos Nat.one_pos, ↓reduceIte] at h1
        rw [List.getElem?_eq_getElem (Nat.sub_lt hp_pos Nat.one_pos),
          List.getElem?_eq_getElem (by omega : p.length - 1 < q.length),
          Option.some.injEq] at h1
        exact h1.symm.trans hp_last
      exact hq_good.not_y_init (p.length - 1) (by omega) hq_at

end GreedyBackbone

end Papers.arxiv_2404_07079
