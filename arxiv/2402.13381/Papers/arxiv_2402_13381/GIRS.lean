module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Govindarajan, Shivkumar
   Chandrasekaran, Patrick Dewilde, "Tree Quasi-separable Matrices: A Simultaneous
   Generalization of Sequentially and Hierarchically Semiseparable Representations",
   arXiv:2402.13381 (staged source: arXiv:2402.13381v1), https://arxiv.org/abs/2402.13381,
   DOI: https://doi.org/10.1137/24m1682348. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13381.Defs

/-!
# Graph-Induced Rank Structure (GIRS) and Border-Cut Factorization of TSS Matrices

This module formalizes the graph-induced rank structure (GIRS) property, the exact border-cut
matrix factorization $\mathrm{T}\{\bar{\mathbb{A}}, \mathbb{A}\} = \Gamma \Phi \Psi$ over
arbitrary semirings, the additive border-dart rank bound, Proposition `prop:TSSisGIRS`, the unit
Hankel rank lower bound for TSS rank profiles, and concrete non-degenerate positive and negative
rational witnesses on `SimpleGraph.pathGraph 2`, under standard Lean axioms.

## Main declarations

- `HasGIRS`, `hasGIRS_def`, `hasGIRS_iff`
- `TSSGenerator.borderGamma`, `TSSGenerator.borderPhi`, `TSSGenerator.borderPsi`,
  `TSSGenerator.hankelBlock_toMatrix_eq_borderCut`
- `TSSGenerator.hankelBlock_rank_le_sum_borderDart`, `IsTSSWithRankProfile.hasGIRS_of_le`,
  `TSSGenerator.hasGIRS_toMatrix`
- `TSSGenerator.unitHankelBlock_rank_le_rankProfile`, `IsTSSWithRankProfile.unitHankelBlock_rank_le`
- `exists_hasGIRS_pathGraph_two`, `exists_not_hasGIRS_pathGraph_two`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.13381v1`):
`\label{sec:GIRStss}`, and the rank lower bound
direction of `\label{thm:universality}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_13381

open Matrix

/-! ## Section 4. Graph-Induced Rank Structure (GIRS) and Border-Cut Factorization -/

section WalkBorderSplit

private lemma filter_darts_cons {V : Type*} {G : SimpleGraph V} (P : G.Dart → Bool)
    (d : G.Dart) {v : V} (q : G.Walk d.snd v) :
    ((SimpleGraph.Walk.cons d.adj q).darts.filter P) =
      if P d then d :: (q.darts.filter P) else q.darts.filter P := by
  have hd : (⟨(d.fst, d.snd), d.adj⟩ : G.Dart) = d := by cases d; rfl
  rw [SimpleGraph.Walk.darts_cons, hd, List.filter_cons]

private lemma exists_first_border_split {V : Type*} {G : SimpleGraph V} {S : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ (d : G.Dart) (p₁ : G.Walk u d.fst) (q : G.Walk d.snd v),
      IsBorderDart G S d ∧ p = p₁.append (.cons d.adj q) ∧ ∀ x ∈ p₁.support, x ∈ S := by
  induction p with
  | nil => exact (hv hu).elim
  | cons hadj r ih =>
    rename_i a b c
    by_cases hb : b ∈ S
    · obtain ⟨d, p₁, q, hd, hr, hp₁⟩ := ih hb hv
      refine ⟨d, .cons hadj p₁, q, hd, by simp [hr], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hu
      · exact hp₁ x hx'
    · refine ⟨⟨(a, b), hadj⟩, .nil, r, ⟨hu, hb⟩, rfl, fun x hx ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      exact hx ▸ hu

private lemma disjoint_uniquePath_of_cons_isPath {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {P : V → Prop} {j s t v : V} (hadj : G.Adj s t) (p₂ : G.Walk t v)
    (hcons : (SimpleGraph.Walk.cons hadj p₂).IsPath)
    (h₁ : ∀ u ∈ (hG.uniquePath j s).support, P u) (ht : ¬ P t) :
    ∀ u ∈ (hG.uniquePath j s).support, u ∉ p₂.support := by
  classical
  intro u hu₁ hu₂
  let p₁ := hG.uniquePath j s
  have hr₁_path : (p₁.dropUntil u hu₁).IsPath := (hG.uniquePath_isPath j s).dropUntil hu₁
  have ht_not : t ∉ (p₁.dropUntil u hu₁).support := fun h ↦
    ht (h₁ t (SimpleGraph.Walk.support_dropUntil_subset_support p₁ hu₁ h))
  have hus : s ≠ u := by rintro rfl; exact (List.nodup_cons.mp hcons.support_nodup).1 hu₂
  let r₂ : G.Walk s u :=
    (SimpleGraph.Walk.cons hadj p₂).takeUntil u (List.mem_cons_of_mem _ hu₂)
  have hr₂_path : r₂.IsPath := hcons.takeUntil _
  have ht_mem : t ∈ r₂.support := by
    have htake : r₂ = SimpleGraph.Walk.cons hadj (p₂.takeUntil u hu₂) :=
      SimpleGraph.Walk.takeUntil_cons hu₂ hus hadj
    rw [htake, SimpleGraph.Walk.support_cons]
    exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
  have heq : r₂ = (p₁.dropUntil u hu₁).reverse :=
    (hG.uniquePath_eq_of_isPath hr₂_path).trans
      (hG.uniquePath_eq_of_isPath hr₁_path.reverse).symm
  rw [heq, SimpleGraph.Walk.support_reverse, List.mem_reverse] at ht_mem
  exact ht_not ht_mem

private lemma border_guard_active_imp_walk_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (A : Finset V)
    {j i : V} {e_a e_b : borderDartFinset G (A : Set V)}
    (h₁ : ∀ u ∈ (hG.uniquePath j e_b.1.fst).support, u ∈ A)
    (h₃ : ∀ u ∈ (hG.uniquePath e_a.1.snd i).support, u ∉ A)
    (h₂ : e_a = e_b ∨
      (e_a ≠ e_b ∧ ((SimpleGraph.Walk.cons e_b.1.adj
        (hG.uniquePath e_b.1.snd e_a.1.fst)).concat e_a.1.adj).IsPath)) :
    let B := borderDartFinset G (A : Set V)
    ((hG.uniquePath j i).darts.filter (· ∈ B)).head? = some e_b.1 ∧
      ((hG.uniquePath j i).darts.filter (· ∈ B)).getLast? = some e_a.1 := by
  intro B
  have heb := isBorderDart_iff.mp (mem_borderDartFinset_iff.mp e_b.2)
  have hea := isBorderDart_iff.mp (mem_borderDartFinset_iff.mp e_a.2)
  let p₁ := hG.uniquePath j e_b.1.fst
  let p₃ := hG.uniquePath e_a.1.snd i
  have hp₁_no : ∀ d ∈ p₁.darts, ¬ decide (d ∈ B) = true := fun d hd hdB ↦
    (mem_borderDartFinset_iff.mp (of_decide_eq_true hdB)).2
      (h₁ d.snd (SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts p₁ hd))
  have hp₃_no : ∀ d ∈ p₃.darts, ¬ decide (d ∈ B) = true := fun d hd hdB ↦
    h₃ d.fst (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts p₃ hd)
      (mem_borderDartFinset_iff.mp (of_decide_eq_true hdB)).1
  rcases h₂ with rfl | ⟨_, hM⟩
  · let W : G.Walk j i := p₁.append (.cons e_a.1.adj p₃)
    have hW_supp : W.support = p₁.support ++ p₃.support := by
      rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
    have hW_path : W.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, hW_supp, List.nodup_append]
      exact ⟨(hG.uniquePath_isPath _ _).support_nodup,
        (hG.uniquePath_isPath _ _).support_nodup,
        fun u hu₁ v hv₃ huv ↦ (h₃ u (huv ▸ hv₃) (h₁ u hu₁)).elim⟩
    have hW_eq : W = hG.uniquePath j i := hG.uniquePath_eq_of_isPath hW_path
    have hfilt : (W.darts.filter (· ∈ B)) = [e_a.1] := by
      rw [SimpleGraph.Walk.darts_append, List.filter_append, filter_darts_cons,
        List.filter_eq_nil_iff.mpr hp₁_no, List.filter_eq_nil_iff.mpr hp₃_no]
      simp
    rw [← hW_eq, hfilt]; exact ⟨rfl, rfl⟩
  · let p₂ := hG.uniquePath e_b.1.snd e_a.1.fst
    have hcons₁ : (SimpleGraph.Walk.cons e_b.1.adj p₂).IsPath := by
      have hM' := hM; rw [SimpleGraph.Walk.concat_eq_append] at hM'; exact hM'.of_append_left
    have hdisj₁₂ : ∀ u ∈ p₁.support, u ∉ p₂.support :=
      disjoint_uniquePath_of_cons_isPath hG e_b.1.adj p₂ hcons₁ h₁ heb.2
    have hcons₂ : (SimpleGraph.Walk.cons e_a.1.adj.symm p₂.reverse).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_reverse, ← List.reverse_concat, List.nodup_reverse]
      have hM_nd : (e_b.1.fst :: (p₂.support ++ [e_a.1.snd])).Nodup := by
        simpa [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat,
          SimpleGraph.Walk.support_cons] using hM
      exact (List.nodup_cons.mp hM_nd).2
    have h₃_rev : ∀ u ∈ (hG.uniquePath i e_a.1.snd).support, u ∉ A := by
      have hrev : hG.uniquePath i e_a.1.snd = p₃.reverse :=
        (hG.uniquePath_eq_of_isPath (hG.uniquePath_isPath _ _).reverse).symm
      intro u hu; rw [hrev, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu
      exact h₃ u hu
    have hdisj₂₃ : ∀ u ∈ p₂.support, u ∉ p₃.support := by
      intro u hu₂ hu₃
      have hrev_disj := disjoint_uniquePath_of_cons_isPath (P := fun x ↦ x ∉ A) hG
        e_a.1.adj.symm p₂.reverse hcons₂ h₃_rev (not_not.mpr hea.1) u
      have hu₃' : u ∈ (hG.uniquePath i e_a.1.snd).support := by
        rw [(hG.uniquePath_eq_of_isPath (hG.uniquePath_isPath e_a.1.snd i).reverse).symm,
          SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact hu₃
      exact hrev_disj hu₃' (by rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse])
    let W : G.Walk j i := (p₁.append (.cons e_b.1.adj p₂)).append (.cons e_a.1.adj p₃)
    have hW_supp : W.support = (p₁.support ++ p₂.support) ++ p₃.support := by
      rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
        SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
    have hW_path : W.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, hW_supp, List.nodup_append]
      refine ⟨List.nodup_append.mpr ⟨(hG.uniquePath_isPath _ _).support_nodup,
        (hG.uniquePath_isPath _ _).support_nodup,
        fun u hu₁ v hv₂ huv ↦ (hdisj₁₂ u hu₁ (huv ▸ hv₂)).elim⟩,
        (hG.uniquePath_isPath _ _).support_nodup, fun u hu₁₂ v hv₃ huv ↦ ?_⟩
      subst huv
      rcases List.mem_append.mp hu₁₂ with hu₁ | hu₂
      · exact (h₃ u hv₃ (h₁ u hu₁)).elim
      · exact (hdisj₂₃ u hu₂ hv₃).elim
    have hW_eq : W = hG.uniquePath j i := hG.uniquePath_eq_of_isPath hW_path
    have hfilt :
        (W.darts.filter (· ∈ B)) = e_b.1 :: ((p₂.darts.filter (· ∈ B)) ++ [e_a.1]) := by
      rw [SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_append,
        List.filter_append, List.filter_append, filter_darts_cons, filter_darts_cons,
        List.filter_eq_nil_iff.mpr hp₁_no, List.filter_eq_nil_iff.mpr hp₃_no]
      simp
    rw [← hW_eq, hfilt]; refine ⟨rfl, ?_⟩; rw [← List.cons_append, List.getLast?_concat]

private lemma exists_first_last_border_split {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (A : Finset V)
    {j i : V} (hj : j ∈ A) (hi : i ∉ A) :
    ∃ e_a e_b : borderDartFinset G (A : Set V),
      (∀ u ∈ (hG.uniquePath j e_b.1.fst).support, u ∈ A) ∧
      (∀ u ∈ (hG.uniquePath e_a.1.snd i).support, u ∉ A) ∧
      ((e_a = e_b ∧
          hG.uniquePath j i =
            (hG.uniquePath j e_b.1.fst).append (.cons e_b.1.adj (hG.uniquePath e_b.1.snd i))) ∨
        (e_a ≠ e_b ∧
          ((SimpleGraph.Walk.cons e_b.1.adj
            (hG.uniquePath e_b.1.snd e_a.1.fst)).concat e_a.1.adj).IsPath ∧
          hG.uniquePath j i =
            ((hG.uniquePath j e_b.1.fst).append
              (.cons e_b.1.adj (hG.uniquePath e_b.1.snd e_a.1.fst))).append
              (.cons e_a.1.adj (hG.uniquePath e_a.1.snd i)))) := by
  classical
  let P := hG.uniquePath j i
  have hP : P.IsPath := hG.uniquePath_isPath j i
  obtain ⟨d₁, p₁, q, hd₁, hP_eq, hp₁A⟩ := exists_first_border_split (S := (A : Set V)) P hj hi
  let e_b : borderDartFinset G (A : Set V) := ⟨d₁, mem_borderDartFinset_iff.mpr hd₁⟩
  have hp₁_eq : p₁ = hG.uniquePath j d₁.fst :=
    hG.uniquePath_eq_of_isPath (hP_eq ▸ hP).of_append_left
  have hq_path : q.IsPath := by
    have happ : ((SimpleGraph.Walk.cons d₁.adj .nil).append q).IsPath :=
      (hP_eq ▸ hP).of_append_right
    exact happ.of_append_right
  by_cases hqA : ∀ u ∈ q.support, u ∉ A
  · have hq_eq : q = hG.uniquePath d₁.snd i := hG.uniquePath_eq_of_isPath hq_path
    refine ⟨e_b, e_b, hp₁_eq ▸ hp₁A, hq_eq ▸ hqA, Or.inl ⟨rfl, ?_⟩⟩
    simpa [e_b, hp₁_eq, hq_eq] using hP_eq
  · push Not at hqA
    obtain ⟨z, hz_q, hzA⟩ := hqA
    have hz_rev : z ∈ q.reverse.support := by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hz_q
    let r_start := q.reverse.takeUntil z hz_rev
    let r_rest := q.reverse.dropUntil z hz_rev
    have hr_spec : r_start.append r_rest = q.reverse := SimpleGraph.Walk.take_spec q.reverse hz_rev
    obtain ⟨d_rev, u₁, u₂, hd_rev, hr_eq, hu₁_notA⟩ :=
      exists_first_border_split (S := (A : Set V)ᶜ) r_start hi
        (fun h ↦ h (Finset.mem_coe.mpr hzA))
    let d₂ := d_rev.symm
    have hd₂ : IsBorderDart G (A : Set V) d₂ := ⟨not_not.mp hd_rev.2, hd_rev.1⟩
    let e_a : borderDartFinset G (A : Set V) := ⟨d₂, mem_borderDartFinset_iff.mpr hd₂⟩
    let p₃ : G.Walk d₂.snd i := u₁.reverse
    let p₂ : G.Walk d₁.snd d₂.fst := r_rest.reverse.append u₂.reverse
    have hq_split : q = p₂.append (.cons d₂.adj p₃) := by
      have hrev := congrArg SimpleGraph.Walk.reverse (hr_eq ▸ hr_spec)
      rw [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_append,
        SimpleGraph.Walk.reverse_append, SimpleGraph.Walk.reverse_cons,
        ← SimpleGraph.Walk.append_assoc, SimpleGraph.Walk.cons_append,
        SimpleGraph.Walk.nil_append, SimpleGraph.Walk.append_assoc] at hrev
      exact hrev.symm
    have hP_full : P = (p₁.append (.cons d₁.adj p₂)).append (.cons d₂.adj p₃) := by
      rw [hP_eq, hq_split, ← SimpleGraph.Walk.cons_append, SimpleGraph.Walk.append_assoc]
    have hp₃_notA : ∀ u ∈ p₃.support, u ∉ A := fun u hu ↦ by
      have hu' : u ∈ u₁.reverse.support := hu
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hu'
      exact hu₁_notA u hu'
    have hp₃_path : p₃.IsPath := by
      have happ : ((SimpleGraph.Walk.cons d₂.adj .nil).append p₃).IsPath :=
        (hP_full ▸ hP).of_append_right
      exact happ.of_append_right
    have hp₂_eq : p₂ = hG.uniquePath d₁.snd d₂.fst :=
      hG.uniquePath_eq_of_isPath (hq_split ▸ hq_path).of_append_left
    have hp₃_eq : p₃ = hG.uniquePath d₂.snd i := hG.uniquePath_eq_of_isPath hp₃_path
    have hne : e_a ≠ e_b := by
      intro heq
      have hd_eq : (⟨(d₂.fst, d₂.snd), d₂.adj⟩ : G.Dart) = ⟨(d₁.fst, d₁.snd), d₁.adj⟩ := by
        have hval : d₂ = d₁ := congrArg Subtype.val heq; subst hval; rfl
      have hnd : P.darts.Nodup := SimpleGraph.Walk.darts_nodup_of_support_nodup hP.support_nodup
      rw [hP_full, SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_append,
        SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_cons, List.append_assoc] at hnd
      have hnd' := (List.nodup_append.mp hnd).2.1
      rw [List.cons_append, List.nodup_cons] at hnd'
      exact hnd'.1 (List.mem_append_right _ (hd_eq ▸ List.mem_cons_self))
    have hM_path : ((SimpleGraph.Walk.cons d₁.adj p₂).concat d₂.adj).IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_concat,
        SimpleGraph.Walk.support_cons]
      have hP_nd : P.support.Nodup := hP.support_nodup
      rw [hP_full, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons,
        SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons] at hP_nd
      have hsub1 : (d₁.fst :: p₂.support).Sublist (p₁.support ++ p₂.support) := by
        rw [← SimpleGraph.Walk.dropLast_support_concat p₁, List.append_assoc]
        exact List.sublist_append_of_sublist_right (List.Sublist.refl _)
      have hsub2 : [d₂.snd].Sublist p₃.support := by
        cases p₃ with
        | nil => exact List.Sublist.refl _
        | cons _ _ => exact List.cons_sublist_cons.mpr (List.nil_sublist _)
      exact hP_nd.sublist (hsub1.append hsub2)
    refine ⟨e_a, e_b, hp₁_eq ▸ hp₁A, hp₃_eq ▸ hp₃_notA, Or.inr ⟨hne, ?_, ?_⟩⟩
    · simpa [e_a, e_b, hp₂_eq] using hM_path
    · simpa [P, e_a, e_b, hp₁_eq, hp₂_eq, hp₃_eq] using hP_full

end WalkBorderSplit

section GIRS

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m n : V → Type*}

/-- **Graph-Induced Rank Structure (GIRS)**: every Hankel block `hankelBlock T A` has rank at most
`c * borderDartCount G A`. -/
def HasGIRS {R : Type*} [CommSemiring R] [∀ j, Fintype (n j)]
    (G : SimpleGraph V) (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (c : ℝ) : Prop :=
  ∀ A : Finset V, ((hankelBlock T A).rank : ℝ) ≤ c * (borderDartCount G (A : Set V) : ℝ)
theorem hasGIRS_def {R : Type*} [CommSemiring R] [∀ j, Fintype (n j)]
    (G : SimpleGraph V) (T : Matrix (Σ i : V, m i) (Σ j : V, n j) R) (c : ℝ) :
    HasGIRS G T c =
      ∀ A : Finset V, ((hankelBlock T A).rank : ℝ) ≤ c * (borderDartCount G (A : Set V) : ℝ) := rfl
@[simp, grind =] theorem hasGIRS_iff {R : Type*} [CommSemiring R] [∀ j, Fintype (n j)]
    {T : Matrix (Σ i : V, m i) (Σ j : V, n j) R} {c : ℝ} :
    HasGIRS G T c ↔
      ∀ A : Finset V, ((hankelBlock T A).rank : ℝ) ≤ c * (borderDartCount G (A : Set V) : ℝ) :=
  Iff.rfl

section BorderCut

variable {R : Type*} [Semiring R] {σ : G.Dart → Type*} [∀ d, Fintype (σ d)]

/-- Output border-cut factor `Γ` mapping last border darts `e_a` of `A` to output blocks in `Aᶜ`. -/
noncomputable def TSSGenerator.borderGamma (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (A : Finset V) :
    Matrix (Σ i : (Aᶜ : Finset V), m i.1) (Σ e : borderDartFinset G (A : Set V), σ e.1) R :=
  of fun p q ↦
    if ∀ u ∈ (hG.uniquePath q.1.1.snd p.1.1).support, u ∉ A then
      S.walkTransfer q.1.1 rfl (hG.uniquePath q.1.1.snd p.1.1) p.2 q.2
    else 0
theorem TSSGenerator.borderGamma_def (S : TSSGenerator G m n σ R) (hG : G.IsTree) (A : Finset V) :
    S.borderGamma hG A = of fun p q ↦
      if ∀ u ∈ (hG.uniquePath q.1.1.snd p.1.1).support, u ∉ A then
        S.walkTransfer q.1.1 rfl (hG.uniquePath q.1.1.snd p.1.1) p.2 q.2
      else 0 := rfl
@[simp, grind =] theorem TSSGenerator.sigmaBlock_borderGamma (S : TSSGenerator G m n σ R)
    (hG : G.IsTree) (A : Finset V) (i : (Aᶜ : Finset V)) (e : borderDartFinset G (A : Set V)) :
    sigmaBlock (S.borderGamma hG A) i e =
      if ∀ u ∈ (hG.uniquePath e.1.snd i.1).support, u ∉ A then
        S.walkTransfer e.1 rfl (hG.uniquePath e.1.snd i.1)
      else 0 := by
  by_cases h : ∀ u ∈ (hG.uniquePath e.1.snd i.1).support, u ∉ A
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    ext r x; exact ite_eq_left_of_eq_true _ _ (eq_true h)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    ext r x; exact ite_eq_right_of_eq_false _ _ (eq_false h)

/-- Middle border-to-border propagator `Φ` between first border darts `e_b` and last border darts
`e_a` of `A`. -/
noncomputable def TSSGenerator.borderPhi [∀ d, DecidableEq (σ d)] (S : TSSGenerator G m n σ R)
    (hG : G.IsTree) (A : Finset V) :
    Matrix (Σ e : borderDartFinset G (A : Set V), σ e.1)
      (Σ e : borderDartFinset G (A : Set V), σ e.1) R :=
  ofSigmaBlocks fun e_a e_b ↦
    if h : e_a = e_b then h ▸ (1 : Matrix (σ e_a.1) (σ e_a.1) R)
    else if ((SimpleGraph.Walk.cons e_b.1.adj
        (hG.uniquePath e_b.1.snd e_a.1.fst)).concat e_a.1.adj).IsPath then
      S.dartPropagator e_b.1 rfl (hG.uniquePath e_b.1.snd e_a.1.fst) e_a.1 rfl
    else 0
theorem TSSGenerator.borderPhi_def [∀ d, DecidableEq (σ d)] (S : TSSGenerator G m n σ R)
    (hG : G.IsTree) (A : Finset V) :
    S.borderPhi hG A = ofSigmaBlocks fun e_a e_b ↦
      if h : e_a = e_b then h ▸ (1 : Matrix (σ e_a.1) (σ e_a.1) R)
      else if ((SimpleGraph.Walk.cons e_b.1.adj
          (hG.uniquePath e_b.1.snd e_a.1.fst)).concat e_a.1.adj).IsPath then
        S.dartPropagator e_b.1 rfl (hG.uniquePath e_b.1.snd e_a.1.fst) e_a.1 rfl
      else 0 := rfl
@[simp, grind =] theorem TSSGenerator.sigmaBlock_borderPhi [∀ d, DecidableEq (σ d)]
    (S : TSSGenerator G m n σ R) (hG : G.IsTree) (A : Finset V)
    (e_a e_b : borderDartFinset G (A : Set V)) :
    sigmaBlock (S.borderPhi hG A) e_a e_b =
      if h : e_a = e_b then h ▸ (1 : Matrix (σ e_a.1) (σ e_a.1) R)
      else if ((SimpleGraph.Walk.cons e_b.1.adj
          (hG.uniquePath e_b.1.snd e_a.1.fst)).concat e_a.1.adj).IsPath then
        S.dartPropagator e_b.1 rfl (hG.uniquePath e_b.1.snd e_a.1.fst) e_a.1 rfl
      else 0 := by rw [borderPhi_def, sigmaBlock_ofSigmaBlocks]

/-- Input border-cut factor `Ψ` mapping input blocks in `A` to first border darts `e_b` of `A`. -/
noncomputable def TSSGenerator.borderPsi (S : TSSGenerator G m n σ R) (hG : G.IsTree)
    (A : Finset V) :
    Matrix (Σ e : borderDartFinset G (A : Set V), σ e.1) (Σ j : A, n j.1) R :=
  of fun p q ↦
    if ∀ u ∈ (hG.uniquePath q.1.1 p.1.1.fst).support, u ∈ A then
      S.walkInput (hG.uniquePath q.1.1 p.1.1.fst) p.1.1 rfl p.2 q.2
    else 0
theorem TSSGenerator.borderPsi_def (S : TSSGenerator G m n σ R) (hG : G.IsTree) (A : Finset V) :
    S.borderPsi hG A = of fun p q ↦
      if ∀ u ∈ (hG.uniquePath q.1.1 p.1.1.fst).support, u ∈ A then
        S.walkInput (hG.uniquePath q.1.1 p.1.1.fst) p.1.1 rfl p.2 q.2
      else 0 := rfl
@[simp, grind =] theorem TSSGenerator.sigmaBlock_borderPsi (S : TSSGenerator G m n σ R)
    (hG : G.IsTree) (A : Finset V) (e : borderDartFinset G (A : Set V)) (j : A) :
    sigmaBlock (S.borderPsi hG A) e j =
      if ∀ u ∈ (hG.uniquePath j.1 e.1.fst).support, u ∈ A then
        S.walkInput (hG.uniquePath j.1 e.1.fst) e.1 rfl
      else 0 := by
  by_cases h : ∀ u ∈ (hG.uniquePath j.1 e.1.fst).support, u ∈ A
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    ext x c; exact ite_eq_left_of_eq_true _ _ (eq_true h)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    ext x c; exact ite_eq_right_of_eq_false _ _ (eq_false h)

private lemma matrix_mul_sum {α β γ ι : Type*} [Fintype β] (s : Finset ι)
    (M : Matrix α β R) (F : ι → Matrix β γ R) :
    M * ∑ x ∈ s, F x = ∑ x ∈ s, M * F x := by
  ext i k; rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_comm

/-- **Border-Cut Factorization**: for any tree `hG : G.IsTree`, TSS generator `S`, and vertex
subset `A : Finset V`, `hankelBlock (S.toMatrix hG) A` factors across the border darts of `A` as
`S.borderGamma hG A * S.borderPhi hG A * S.borderPsi hG A`. -/
theorem TSSGenerator.hankelBlock_toMatrix_eq_borderCut [∀ d, DecidableEq (σ d)]
    (S : TSSGenerator G m n σ R) (hG : G.IsTree) (A : Finset V) :
    hankelBlock (S.toMatrix hG) A =
      S.borderGamma hG A * S.borderPhi hG A * S.borderPsi hG A := by
  rw [Matrix.mul_assoc]
  refine sigmaBlock_ext_iff.mpr fun i j ↦ ?_
  have hi : i.1 ∉ A := Finset.mem_compl.mp i.2; have hj : j.1 ∈ A := j.2
  rw [hankelBlock_def, sigmaBlock_sigmaSubmatrix, sigmaBlock_toMatrix, sigmaBlock_mul]
  simp_rw [sigmaBlock_mul, matrix_mul_sum]
  obtain ⟨e_a, e_b, h₁, h₃, hsplit⟩ := exists_first_last_border_split hG A hj hi
  have h₂_guard : e_a = e_b ∨
      (e_a ≠ e_b ∧ ((SimpleGraph.Walk.cons e_b.1.adj
        (hG.uniquePath e_b.1.snd e_a.1.fst)).concat e_a.1.adj).IsPath) :=
    hsplit.imp (fun h ↦ h.1) (fun h ↦ ⟨h.1, h.2.1⟩)
  have htarget := border_guard_active_imp_walk_eq hG A h₁ h₃ h₂_guard
  have hterm_zero : ∀ ea eb : borderDartFinset G (A : Set V), (ea, eb) ≠ (e_a, e_b) →
      sigmaBlock (S.borderGamma hG A) i ea *
        (sigmaBlock (S.borderPhi hG A) ea eb * sigmaBlock (S.borderPsi hG A) eb j) = 0 := by
    intro ea eb hne
    rw [sigmaBlock_borderGamma, sigmaBlock_borderPhi, sigmaBlock_borderPsi]
    by_cases hg₃ : ∀ u ∈ (hG.uniquePath ea.1.snd i.1).support, u ∉ A
    · by_cases hg₁ : ∀ u ∈ (hG.uniquePath j.1 eb.1.fst).support, u ∈ A
      · by_cases heq : ea = eb
        · have hcand := border_guard_active_imp_walk_eq hG A hg₁ hg₃ (Or.inl heq)
          exact (hne (Prod.ext (Subtype.ext (Option.some.inj (hcand.2.symm.trans htarget.2)))
            (Subtype.ext (Option.some.inj (hcand.1.symm.trans htarget.1))))).elim
        · by_cases hM : ((SimpleGraph.Walk.cons eb.1.adj
              (hG.uniquePath eb.1.snd ea.1.fst)).concat ea.1.adj).IsPath
          · have hcand := border_guard_active_imp_walk_eq hG A hg₁ hg₃ (Or.inr ⟨heq, hM⟩)
            exact (hne (Prod.ext (Subtype.ext (Option.some.inj (hcand.2.symm.trans htarget.2)))
              (Subtype.ext (Option.some.inj (hcand.1.symm.trans htarget.1))))).elim
          · simp only [heq, hM, ↓reduceIte, ↓reduceDIte, Matrix.zero_mul, Matrix.mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hg₁), Matrix.mul_zero, Matrix.mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hg₃), Matrix.zero_mul]
  rw [Fintype.sum_eq_single e_a fun ea hea ↦
    Finset.sum_eq_zero fun eb _ ↦ hterm_zero ea eb (fun h ↦ hea (congrArg Prod.fst h)),
    Fintype.sum_eq_single e_b fun eb heb ↦
      hterm_zero e_a eb (fun h ↦ heb (congrArg Prod.snd h))]
  rw [sigmaBlock_borderGamma, sigmaBlock_borderPhi, sigmaBlock_borderPsi,
    ite_eq_left_of_eq_true _ _ (eq_true h₃), ite_eq_left_of_eq_true _ _ (eq_true h₁)]
  rcases hsplit with ⟨rfl, hP_eq⟩ | ⟨hne, hM, hP_eq⟩
  · rcases e_a with ⟨⟨⟨a₁, a₂⟩, ha⟩, hea_mem⟩
    simp only [↓reduceDIte, Matrix.one_mul]; rw [hP_eq, S.evalWalk_append_cons]
  · simp only [hne, hM, ↓reduceIte, ↓reduceDIte]
    rcases e_a with ⟨⟨⟨a₁, a₂⟩, ha⟩, hea_mem⟩; rcases e_b with ⟨⟨⟨b₁, b₂⟩, hb⟩, heb_mem⟩
    rw [hP_eq, S.evalWalk_append_cons, S.walkInput_append_cons]

end BorderCut

section RankBounds

variable {F : Type*} [Field F] {σ : G.Dart → Type*} [∀ d, Fintype (σ d)] [∀ j, Fintype (n j)]

/-- Every Hankel block of `S.toMatrix hG` has rank bounded by the sum of `S.rankProfile` over the
border darts exiting `A`. -/
theorem TSSGenerator.hankelBlock_rank_le_sum_borderDart (S : TSSGenerator G m n σ F)
    (hG : G.IsTree) (A : Finset V) :
    (hankelBlock (S.toMatrix hG) A).rank ≤
      ∑ d ∈ borderDartFinset G (A : Set V), S.rankProfile d := by
  classical
  rw [S.hankelBlock_toMatrix_eq_borderCut hG A, Matrix.mul_assoc]
  calc (S.borderGamma hG A * (S.borderPhi hG A * S.borderPsi hG A)).rank
      ≤ (S.borderGamma hG A).rank := rank_mul_le_left _ _
    _ ≤ Fintype.card (Σ e : borderDartFinset G (A : Set V), σ e.1) := rank_le_card_width _
    _ = ∑ e : borderDartFinset G (A : Set V), S.rankProfile e.1 := Fintype.card_sigma
    _ = ∑ d ∈ borderDartFinset G (A : Set V), S.rankProfile d :=
      Finset.sum_coe_sort (borderDartFinset G (A : Set V)) S.rankProfile

/-- Any TSS matrix with rank profile bounded pointwise by `c : ℝ` satisfies `HasGIRS G T c`. -/
theorem IsTSSWithRankProfile.hasGIRS_of_le {hG : G.IsTree}
    {T : Matrix (Σ i : V, m i) (Σ j : V, n j) F} {ρ : G.Dart → ℕ} {c : ℝ}
    (hT : IsTSSWithRankProfile G hG T ρ) (hc : ∀ d : G.Dart, (ρ d : ℝ) ≤ c) :
    HasGIRS G T c := by
  obtain ⟨S, rfl⟩ := hT; intro A
  calc ((hankelBlock (S.toMatrix hG) A).rank : ℝ)
      ≤ ∑ d ∈ borderDartFinset G (A : Set V), (S.rankProfile d : ℝ) := by
          exact_mod_cast S.hankelBlock_rank_le_sum_borderDart hG A
    _ ≤ ∑ _d ∈ borderDartFinset G (A : Set V), c :=
          Finset.sum_le_sum fun d _ ↦ by simpa using hc d
    _ = c * (borderDartCount G (A : Set V) : ℝ) := by
          simp [borderDartCount_def, mul_comm]

/-- Every TSS matrix over a finite tree satisfies the GIRS property with constant equal to the
maximum of its rank profile over all darts. -/
theorem TSSGenerator.hasGIRS_toMatrix [DecidableRel G.Adj] (S : TSSGenerator G m n σ F)
    (hG : G.IsTree) :
    HasGIRS G (S.toMatrix hG) (((Finset.univ : Finset G.Dart).sup S.rankProfile : ℕ) : ℝ) :=
  (S.isTSSWithRankProfile_toMatrix hG).hasGIRS_of_le fun d ↦ by
    exact_mod_cast Finset.le_sup (f := S.rankProfile) (Finset.mem_univ d)

/-- Minimality lower bound on TSS rank profiles: for every dart `d`, the rank of
`unitHankelBlock G (S.toMatrix hG) d` is at most `S.rankProfile d`. -/
theorem TSSGenerator.unitHankelBlock_rank_le_rankProfile (S : TSSGenerator G m n σ F)
    (hG : G.IsTree) (d : G.Dart) :
    (unitHankelBlock G (S.toMatrix hG) d).rank ≤ S.rankProfile d := by
  simpa [unitHankelBlock_def, hG] using
    S.hankelBlock_rank_le_sum_borderDart hG (unitHankelFinset G d)

/-- Any TSS representation of `T` with rank profile `ρ` satisfies
`(unitHankelBlock G T d).rank ≤ ρ d` for all `d : G.Dart`. -/
theorem IsTSSWithRankProfile.unitHankelBlock_rank_le {hG : G.IsTree}
    {T : Matrix (Σ i : V, m i) (Σ j : V, n j) F} {ρ : G.Dart → ℕ}
    (hT : IsTSSWithRankProfile G hG T ρ) (d : G.Dart) :
    (unitHankelBlock G T d).rank ≤ ρ d := by
  obtain ⟨S, rfl⟩ := hT; simpa using S.unitHankelBlock_rank_le_rankProfile hG d

end RankBounds

section Witnesses

/-- Positive non-degenerate witness over `ℚ` on `SimpleGraph.pathGraph 2` with `Fin 2` block sizes:
an explicit non-zero TSS matrix with rank-profile `1` satisfying `HasGIRS (pathGraph 2) T 1`. -/
theorem exists_hasGIRS_pathGraph_two :
    ∃ T : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℚ, T ≠ 0 ∧
      IsTSSWithRankProfile (SimpleGraph.pathGraph 2) (SimpleGraph.isTree_pathGraph_add_one 1)
        T (fun _ ↦ 1) ∧ HasGIRS (SimpleGraph.pathGraph 2) T 1 := by
  let hG := SimpleGraph.isTree_pathGraph_add_one 1
  let S : TSSGenerator (SimpleGraph.pathGraph 2) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2)
      (fun _ ↦ Fin 1) ℚ :=
    { diag := fun _ ↦ 1, inp := fun _ ↦ of fun _ c ↦ if c = 0 then 1 else 0,
      trans := fun _ _ _ ↦ 1, out := fun _ ↦ of fun r _ ↦ if r = 0 then 1 else 0 }
  have hT : IsTSSWithRankProfile (SimpleGraph.pathGraph 2) hG (S.toMatrix hG) (fun _ ↦ 1) :=
    ⟨S, rfl⟩
  refine ⟨S.toMatrix hG, fun h0 ↦ ?_, hT, hT.hasGIRS_of_le fun _ ↦ by norm_num⟩
  have h11 : S.toMatrix hG ⟨0, 0⟩ ⟨0, 0⟩ = 0 := by rw [h0]; rfl
  have heval : S.toMatrix hG ⟨0, 0⟩ ⟨0, 0⟩ = 1 := by simp [S, TSSGenerator.toMatrix_apply]
  linarith

/-- Negative non-degenerate witness over `ℚ` on `SimpleGraph.pathGraph 2` with `Fin 2` block sizes:
an off-diagonal full-rank `2 × 2` block violates `HasGIRS (pathGraph 2) T 1`. -/
theorem exists_not_hasGIRS_pathGraph_two :
    ∃ T : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℚ,
      ¬ HasGIRS (SimpleGraph.pathGraph 2) T 1 := by
  let hG := SimpleGraph.isTree_pathGraph_add_one 1
  let d₀ : (SimpleGraph.pathGraph 2).Dart := ⟨(0, 1), SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩
  let A : Finset (Fin 2) := unitHankelFinset (SimpleGraph.pathGraph 2) d₀
  have h0A : (0 : Fin 2) ∈ A := fst_mem_unitHankelFinset (SimpleGraph.pathGraph 2) d₀
  have h1A : (1 : Fin 2) ∉ A := snd_notMem_unitHankelFinset hG d₀
  let T : Matrix (Σ _ : Fin 2, Fin 2) (Σ _ : Fin 2, Fin 2) ℚ :=
    ofSigmaBlocks fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨T, fun hgirs ↦ ?_⟩
  have hbound := hgirs A; rw [borderDartCount_unitHankelFinset hG d₀] at hbound
  let eRow : Fin 2 ≃ Σ i : (Aᶜ : Finset (Fin 2)), Fin 2 :=
    { toFun := fun r ↦ ⟨⟨1, Finset.mem_compl.mpr h1A⟩, r⟩, invFun := fun p ↦ p.2,
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨⟨x, hx⟩, _⟩ ↦ by
        fin_cases x <;> first | rfl | exact (Finset.mem_compl.mp hx h0A).elim }
  let eCol : Fin 2 ≃ Σ j : A, Fin 2 :=
    { toFun := fun c ↦ ⟨⟨0, h0A⟩, c⟩, invFun := fun q ↦ q.2,
      left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨⟨x, hx⟩, _⟩ ↦ by fin_cases x <;> first | rfl | exact (h1A hx).elim }
  have hsub : (hankelBlock T A).submatrix eRow eCol = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    ext r c; simp [T, eRow, eCol, hankelBlock_apply, ofSigmaBlocks_apply]
  have hrank : (hankelBlock T A).rank = 2 := by
    rw [← rank_submatrix (hankelBlock T A) eRow eCol, hsub, rank_one, Fintype.card_fin]
  rw [hrank] at hbound; norm_num at hbound

end Witnesses

end GIRS

end Papers.arxiv_2402_13381
