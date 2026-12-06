module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Rasmus Ibsen-Jensen, David
   Purser, Patrick Totzke, Pierre Vandenhove, "The Power of Counting Steps in Quantitative
   Games", arXiv:2406.17482, https://arxiv.org/abs/2406.17482. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17482.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Open Objectives, Local Step-Counter Domination, Step Encoding, and Uniformization

This module formalizes the results of Section 4 (Appendix B) and Appendix C of Bose et al.
(`arXiv:2406.17482`), together with the equal-length step-encoding lemma (`lem:encodingTheStep`):

- `konig_open_winning` (`lem:konig`, `main.tex:663-674`): König's lemma for open winning
  strategies over finitely branching arenas.
- `stepCounter_locally_not_worse` (`lem:stepCounterCanBeNotWorse`, `main.tex:676-710`):
  existence of a step-counter strategy locally dominating any given strategy with respect to
  `PrefixPreorder O` for a step-monotonic objective `O`.
- `encoding_the_step_memoryless` and `encoding_the_step_finMem` (`lem:encodingTheStep`,
  `main.tex:537`): equal-length arenas eliminate step counters.
- `uniform_memoryless_of_prefixIndependent` (`lem:uniformML`, `main.tex:719-722`,
  [CN06, Lemma 5]): proved unconditionally under standard Lean axioms via well-ordering.
- `uniform_stepCounter_of_prefixIndependent` (`lem:uniform`, `main.tex:726-738`): uniformization
  of step-counter strategies for prefix-independent objectives via `A.prodStepCounter`.

## Main results

- `Papers.arxiv_2406_17482.exists_min_of_finite_total_preorder`
- `Papers.arxiv_2406_17482.konig_open_winning`
- `Papers.arxiv_2406_17482.stepCounter_locally_not_worse`
- `Papers.arxiv_2406_17482.encoding_the_step_memoryless`
- `Papers.arxiv_2406_17482.encoding_the_step_finMem`
- `Papers.arxiv_2406_17482.uniform_memoryless_of_prefixIndependent`
- `Papers.arxiv_2406_17482.uniform_stepCounter_of_prefixIndependent`

## References

- Sougata Bose, Rasmus Ibsen-Jensen, David Purser, Patrick Totzke, Pierre Vandenhove,
  *The Power of Counting Steps in Quantitative Games*, arXiv:2406.17482 (2024).
-/

public section

namespace Papers.arxiv_2406_17482

open Cslib Cslib.ωSequence

/-! ### Finite-Set Minimum under a Total Preorder -/

/-- Any non-empty finite set equipped with a reflexive, transitive relation that is total on the
set admits a minimum element. -/
theorem exists_min_of_finite_total_preorder {α : Type*} {R : α → α → Prop} {S : Set α}
    (hfin : S.Finite) (hne : S.Nonempty)
    (hrefl : ∀ x ∈ S, R x x)
    (htrans : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z)
    (htot : ∀ x ∈ S, ∀ y ∈ S, R x y ∨ R y x) :
    ∃ m ∈ S, ∀ x ∈ S, R m x := by
  classical
  let F : Finset α := hfin.toFinset
  have hF_ne : F.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨x, hfin.mem_toFinset.2 hx⟩
  have hF_mem : ∀ {x : α}, x ∈ F ↔ x ∈ S := fun {_} => hfin.mem_toFinset
  have hmain : ∀ (T : Finset α), T.Nonempty → (∀ x ∈ T, x ∈ S) →
      ∃ m ∈ T, ∀ x ∈ T, R m x := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro hT _
      exact absurd hT Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro _ hsub
      have haS : a ∈ S := hsub a (Finset.mem_insert_self a s)
      by_cases hs_ne : s.Nonempty
      · have hsS : ∀ x ∈ s, x ∈ S := fun x hx => hsub x (Finset.mem_insert_of_mem hx)
        obtain ⟨m, hm, hmin⟩ := ih hs_ne hsS
        have hmS : m ∈ S := hsS m hm
        rcases htot a haS m hmS with ham | hma
        · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hxs
          · exact hrefl x haS
          · exact htrans a haS m hmS x (hsS x hxs) ham (hmin x hxs)
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx => ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hxs
          · exact hma
          · exact hmin x hxs
      · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
        subst hs_ne
        refine ⟨a, Finset.mem_singleton_self a, fun x hx => ?_⟩
        rw [Finset.mem_singleton.1 hx]
        exact hrefl a haS
  obtain ⟨m, hmF, hmin⟩ := hmain F hF_ne (fun _ hx => hF_mem.1 hx)
  exact ⟨m, hF_mem.1 hmF, fun x hx => hmin x (hF_mem.2 hx)⟩

/-! ### Prefix-Independence and Winning Region Invariance -/

/-- Under a prefix-independent objective, every history consistent with a winning strategy ends
in the winning region `W_{A, 1}`. -/
theorem target_mem_winningRegion_of_consistent {V E C : Type*} {A : Arena V E C}
    {O : Set (ωSequence C)} (hpi : IsPrefixIndependent O) {v₀ : V} {σ : Strategy A v₀}
    (hwin : σ.IsWinning O) {h : History A v₀} (hc : σ.HistoryConsistent h) :
    h.target ∈ A.WinningRegion O := by
  rw [Arena.mem_winningRegion_iff]
  refine ⟨σ.shift h, ?_⟩
  rw [Strategy.isWinning_iff]
  intro ρ hρ
  have hcons := σ.playConsistent_prependHistory_of_shift hc hρ
  have hmem := (Strategy.isWinning_iff σ O).1 hwin (Play.prependHistory h ρ) hcons
  rw [Play.col_prependHistory] at hmem
  exact ((isPrefixIndependent_iff O).1 hpi h.cols ρ.col).1 hmem

/-- Under a prefix-independent objective, every outgoing edge from a Player 2 vertex in
`W_{A, 1}` stays in `W_{A, 1}`. -/
theorem toVertex_mem_winningRegion_of_p2 {V E C : Type*} {A : Arena V E C}
    {O : Set (ωSequence C)} (hpi : IsPrefixIndependent O) {v : V}
    (hv : v ∈ A.WinningRegion O) (hp2 : A.owner v = .p2) {e : E} (he : A.fromVertex e = v) :
    A.toVertex e ∈ A.WinningRegion O := by
  rw [Arena.mem_winningRegion_iff] at hv
  rcases hv with ⟨σ, hwin⟩
  let h : History A v := (History.nil A v).snoc e (by simpa using he)
  have hc : σ.HistoryConsistent h := by
    rw [Strategy.historyConsistent_snoc_iff]
    refine ⟨σ.historyConsistent_nil, fun hp1 => ?_⟩
    simp [hp2] at hp1
  simpa [h] using target_mem_winningRegion_of_consistent hpi hwin hc

/-- Under a prefix-independent objective, every Player 1 vertex in `W_{A, 1}` has an outgoing
edge into `W_{A, 1}`. -/
theorem exists_edge_to_winningRegion_of_p1 {V E C : Type*} {A : Arena V E C}
    {O : Set (ωSequence C)} (hpi : IsPrefixIndependent O) {v : V}
    (hv : v ∈ A.WinningRegion O) (hp1 : A.owner v = .p1) :
    ∃ e : E, A.fromVertex e = v ∧ A.toVertex e ∈ A.WinningRegion O := by
  rw [Arena.mem_winningRegion_iff] at hv
  rcases hv with ⟨σ, hwin⟩
  let e := σ.choose (History.nil A v) (by simpa using hp1)
  have he : A.fromVertex e = v := by
    simpa [History.target_nil] using σ.choose_valid (History.nil A v) (by simpa using hp1)
  let h : History A v := (History.nil A v).snoc e (by simpa using he)
  have hc : σ.HistoryConsistent h := by
    rw [Strategy.historyConsistent_snoc_iff]
    exact ⟨σ.historyConsistent_nil, fun _ => rfl⟩
  exact ⟨e, he, by simpa [h] using target_mem_winningRegion_of_consistent hpi hwin hc⟩

/-! ### Lemma `lem:konig` (`main.tex:663-674`) -/

/-- **Lemma `lem:konig`** (`main.tex:663-674`): if `σ` is winning for an open objective `O` from
`v₀` in a finitely branching arena `A`, then there is a uniform step bound `k` after which every
consistent history already satisfies `O`. -/
theorem konig_open_winning {V E C : Type*} {A : Arena V E C} (hfb : A.IsFinitelyBranching)
    {O : Set (ωSequence C)} (hopen : IsOpen O) {v₀ : V} {σ : Strategy A v₀}
    (hwin : σ.IsWinning O) :
    ∃ k : ℕ, ∀ h : History A v₀, σ.HistoryConsistent h → k ≤ h.length →
      AlreadySatisfies O h.cols := by
  classical
  by_contra hcontra
  push Not at hcontra
  let Bad : History A v₀ → Prop := fun h =>
    σ.HistoryConsistent h ∧ ¬ AlreadySatisfies O h.cols
  have hbad_take : ∀ {h : History A v₀}, Bad h → ∀ n : ℕ, Bad (h.take n) := by
    intro h ⟨hcons, hnsat⟩ n
    refine ⟨σ.historyConsistent_take hcons n, fun hsat => hnsat ?_⟩
    have hsplit : (h.take n).cols ++ (h.drop n).cols = h.cols := by
      rw [← History.cols_append]
      congr 1
      exact History.ext (by
        rw [History.edges_append, History.edges_take, History.edges_drop, List.take_append_drop])
    rw [← hsplit]
    exact alreadySatisfies_append hsat (h.drop n).cols
  let InfExt : History A v₀ → Prop := fun h =>
    Bad h ∧ ∀ N : ℕ, ∃ h' : History A v₀, Bad h' ∧ N ≤ h'.length ∧ h'.take h.length = h
  have hnil_inf : InfExt (History.nil A v₀) := by
    have hnil_bad : Bad (History.nil A v₀) := by
      rcases hcontra 0 with ⟨h, hc, _, hnsat⟩
      simpa [History.take_zero] using hbad_take ⟨hc, hnsat⟩ 0
    refine ⟨hnil_bad, fun N => ?_⟩
    rcases hcontra N with ⟨h, hc, hlen, hnsat⟩
    exact ⟨h, ⟨hc, hnsat⟩, hlen, by simpa using History.take_zero h⟩
  have hstep_inf : ∀ h : History A v₀, InfExt h →
      ∃ e : E, ∃ he : A.fromVertex e = h.target, InfExt (h.snoc e he) := by
    intro h ⟨hbad, hinf⟩
    by_contra hno
    push Not at hno
    let extSet : Set E := A.outEdges h.target
    have hfin_ext : extSet.Finite := (Arena.isFinitelyBranching_iff A).1 hfb h.target
    have hbound_e : ∀ e ∈ extSet, ∃ B : ℕ, ∀ h' : History A v₀,
        Bad h' → B ≤ h'.length → h'.take h.length = h →
        ∀ hlt : h.length < h'.edges.length, h'.edges[h.length]'hlt ≠ e := by
      intro e he
      have hhe : A.fromVertex e = h.target := (A.mem_outEdges).1 he
      have hnot := hno e hhe
      by_cases hbad_snoc : Bad (h.snoc e hhe)
      · have hnot_all : ¬ ∀ N : ℕ, ∃ h' : History A v₀,
            Bad h' ∧ N ≤ h'.length ∧ h'.take (h.snoc e hhe).length = h.snoc e hhe :=
          fun hall => hnot ⟨hbad_snoc, hall⟩
        push Not at hnot_all
        rcases hnot_all with ⟨B, hB⟩
        refine ⟨max B (h.length + 1), fun h' h'bad h'len h'tk hlt heq => ?_⟩
        have htk_e : List.take h.length h'.edges = h.edges := by
          simpa [History.edges_take] using congrArg History.edges h'tk
        have htk_succ : h'.take (h.snoc e hhe).length = h.snoc e hhe := by
          refine History.ext ?_
          rw [History.edges_take, History.length_snoc, History.edges_snoc,
            List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, heq, htk_e]
        exact hB h' h'bad (le_trans (le_max_left _ _) h'len) htk_succ
      · refine ⟨h.length + 1, fun h' h'bad h'len h'tk hlt heq => hbad_snoc ?_⟩
        have htk_e : List.take h.length h'.edges = h.edges := by
          simpa [History.edges_take] using congrArg History.edges h'tk
        have htk_succ : h'.take (h.length + 1) = h.snoc e hhe := by
          refine History.ext ?_
          rw [History.edges_take, History.edges_snoc, List.take_add_one,
            List.getElem?_eq_getElem hlt, Option.toList_some, heq, htk_e]
        rw [← htk_succ]
        exact hbad_take h'bad (h.length + 1)
    let boundFn : E → ℕ := fun e =>
      if he : e ∈ extSet then Classical.choose (hbound_e e he) else 0
    let M : ℕ := hfin_ext.toFinset.sup boundFn
    rcases hinf (max M (h.length + 1)) with ⟨h', h'bad, h'len, h'tk⟩
    have hlt : h.length < h'.edges.length := by
      have h1 : h.length + 1 ≤ h'.length := le_trans (le_max_right _ _) h'len
      rw [History.length_eq h'] at h1
      omega
    let e := h'.edges[h.length]'hlt
    have he_mem : e ∈ extSet := by
      have hdrop := A.isValidHistory_drop h'.valid h.length
      have hsub : h'.edges.drop h.length = e :: h'.edges.drop (h.length + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hsub, Arena.isValidHistory_cons_iff] at hdrop
      have htv : A.lastVertex v₀ (List.take h.length h'.edges) = h.target := by
        rw [← History.edges_take h' h.length, ← History.target_eq (h'.take h.length), h'tk]
      rw [htv] at hdrop
      exact (A.mem_outEdges).2 hdrop.1
    have hB_le : boundFn e ≤ M := Finset.le_sup (hfin_ext.mem_toFinset.2 he_mem)
    have hB_spec := Classical.choose_spec (hbound_e e he_mem)
    have hlen_ge : Classical.choose (hbound_e e he_mem) ≤ h'.length := by
      have hbe : boundFn e = Classical.choose (hbound_e e he_mem) := by
        simp only [boundFn, he_mem, ↓reduceDIte]
      exact le_trans (hbe ▸ hB_le) (le_trans (le_max_left _ _) h'len)
    exact hB_spec h' h'bad hlen_ge h'tk hlt rfl
  -- Construct an infinite branch via `Nat.rec`.
  let branch : (n : ℕ) → { h : History A v₀ // InfExt h ∧ h.length = n } :=
    Nat.rec ⟨History.nil A v₀, hnil_inf, History.length_nil⟩ (fun _ prev =>
      let e := Classical.choose (hstep_inf prev.1 prev.2.1)
      let hspec := Classical.choose_spec (hstep_inf prev.1 prev.2.1)
      let he := Classical.choose hspec
      let hinf := Classical.choose_spec hspec
      ⟨prev.1.snoc e he, hinf, by simp [prev.2.2]⟩)
  have hbranch_take : ∀ n : ℕ, (branch (n + 1)).1.take n = (branch n).1 := by
    intro n
    dsimp only [branch]
    rw [History.take_snoc_of_le _ _ _ (by rw [(branch n).2.2])]
    have hlen : (branch n).1.edges.length ≤ n := by
      have := (branch n).2.2
      rw [History.length_eq] at this
      omega
    exact History.ext (by rw [History.edges_take]; exact List.take_of_length_le hlen)
  have hbranch_agree : ∀ {m n : ℕ}, m ≤ n → (branch n).1.take m = (branch m).1 := by
    intro m n hle
    induction hle with
    | refl =>
      have hlen : (branch m).1.edges.length ≤ m := by
        have := (branch m).2.2
        rw [History.length_eq] at this
        omega
      exact History.ext (by rw [History.edges_take]; exact List.take_of_length_le hlen)
    | @step n hle ih =>
      have htk : ((branch (n + 1)).1.take n).take m = (branch (n + 1)).1.take m := by
        rw [History.take_take, Nat.min_eq_left hle]
      rw [← htk, hbranch_take n, ih]
  let edgeAt : ℕ → E := fun n =>
    (branch (n + 1)).1.edges[n]'(by
      have := (branch (n + 1)).2.2
      rw [History.length_eq] at this
      omega)
  have htake_eq : ∀ n : ℕ, (ωSequence.mk edgeAt).take n = (branch n).1.edges := by
    intro n
    apply List.ext_getElem
    · rw [ωSequence.length_take]
      have := (branch n).2.2
      rw [History.length_eq] at this
      exact this.symm
    · intro i hi₁ hi₂
      rw [ωSequence.length_take] at hi₁
      rw [ωSequence.take_get (a := ωSequence.mk edgeAt) (n := n) (m := i) (by simp [hi₁])]
      change edgeAt i = (branch n).1.edges[i]'hi₂
      dsimp only [edgeAt]
      have hag : List.take (i + 1) (branch n).1.edges = (branch (i + 1)).1.edges := by
        simpa [History.edges_take] using congrArg History.edges (hbranch_agree (by omega))
      have hi_tk : i < (List.take (i + 1) (branch n).1.edges).length := by
        rw [hag]
        have := (branch (i + 1)).2.2
        rw [History.length_eq] at this
        omega
      have h1 : (branch (i + 1)).1.edges[i]'(by
          have := (branch (i + 1)).2.2
          rw [History.length_eq] at this
          omega) = (List.take (i + 1) (branch n).1.edges)[i]'hi_tk := by
        simp only [hag]
      rw [h1, List.getElem_take]
  let ρ : Play A v₀ :=
    { edges := ωSequence.mk edgeAt
      valid_zero := by
        have hv : A.IsValidHistory v₀ ((ωSequence.mk edgeAt).take 1) := by
          rw [htake_eq 1]; exact (branch 1).1.valid
        rw [ωSequence.take_one, Arena.isValidHistory_cons_iff] at hv
        exact hv.1
      valid_step := fun n => by
        have hv : A.IsValidHistory v₀ ((ωSequence.mk edgeAt).take (n + 2)) := by
          rw [htake_eq (n + 2)]; exact (branch (n + 2)).1.valid
        have hdrop := A.isValidHistory_drop hv n
        have hsub : ((ωSequence.mk edgeAt).take (n + 2)).drop n = [edgeAt n, edgeAt (n + 1)] := by
          apply List.ext_getElem
          · simp
          · intro i hi₁ hi₂
            simp only [List.length_cons, List.length_nil] at hi₂
            rw [List.getElem_drop,
              ωSequence.take_get (a := ωSequence.mk edgeAt) (n := n + 2) (m := n + i)
                (by simp; omega)]
            match i with
            | 0 => rfl
            | 1 => rfl
        rw [hsub, Arena.isValidHistory_cons_iff, Arena.isValidHistory_cons_iff] at hdrop
        exact hdrop.2.1 }
  have hρ_cons : σ.PlayConsistent ρ := by
    rw [σ.playConsistent_iff_forall_take]
    intro n
    have heq : ρ.take n = (branch n).1 := History.ext (by rw [Play.edges_take]; exact htake_eq n)
    rw [heq]
    exact (branch n).2.1.1.1
  have hρ_in : ρ.col ∈ O := (Strategy.isWinning_iff σ O).1 hwin ρ hρ_cons
  obtain ⟨n, hn⟩ := (ωSequence.isOpen_iff O).1 hopen ρ.col hρ_in
  have hbad_n : ¬ AlreadySatisfies O (branch n).1.cols := (branch n).2.1.1.2
  apply hbad_n
  rw [alreadySatisfies_iff]
  intro u
  have hcols : (branch n).1.cols = ρ.col.take n := by
    have heq : (branch n).1 = ρ.take n :=
      History.ext (by rw [Play.edges_take]; exact (htake_eq n).symm)
    rw [heq, Play.cols_take]
  rw [hcols]
  exact hn u

/-! ### Lemma `lem:stepCounterCanBeNotWorse` (`main.tex:676-710`) -/

/-- **Lemma `lem:stepCounterCanBeNotWorse`** (`main.tex:676-710`): for a step-monotonic objective
`O` over a finitely branching arena `A`, any strategy `σ'` from `v₀` is locally dominated (in the
prefix preorder `⪯_O` at every vertex and step) by a step-counter strategy `σ`. -/
theorem stepCounter_locally_not_worse {V E C : Type*} {A : Arena V E C}
    (hfb : A.IsFinitelyBranching) {O : Set (ωSequence C)} (hmono : IsStepMonotonic O)
    {v₀ : V} (σ' : Strategy A v₀) :
    ∃ σ : StepCounterStrategy A,
      ∀ h : History A v₀, (σ.toStrategy v₀).HistoryConsistent h →
        ∃ h' : History A v₀, σ'.HistoryConsistent h' ∧ h'.length = h.length ∧
          h'.target = h.target ∧ PrefixPreorder O h'.cols h.cols := by
  classical
  let S : V → ℕ → Set (History A v₀) := fun v s =>
    { h' : History A v₀ | σ'.HistoryConsistent h' ∧ h'.length = s ∧ h'.target = v }
  have hS_fin : ∀ v s, (S v s).Finite := fun v s =>
    (History.finite_of_length hfb v₀ s).subset (fun _ hh => hh.2.1)
  have hS_min : ∀ v s, (S v s).Nonempty →
      ∃ h₀ ∈ S v s, ∀ h' ∈ S v s, PrefixPreorder O h₀.cols h'.cols := by
    intro v s hne
    refine exists_min_of_finite_total_preorder (hS_fin v s) hne
      (fun x _ => prefixPreorder_refl O x.cols)
      (fun _ _ _ _ _ _ => prefixPreorder_trans)
      (fun x hx y hy => (isStepMonotonic_iff O).1 hmono x.cols y.cols (by
        rw [History.length_cols, History.length_cols, hx.2.1, hy.2.1]))
  let σ : StepCounterStrategy A :=
    { choose := fun v hp s =>
        if hne : (S v s).Nonempty then
          let h₀ := Classical.choose (hS_min v s hne)
          have hmem : h₀ ∈ S v s := (Classical.choose_spec (hS_min v s hne)).1
          σ'.choose h₀ (by rw [hmem.2.2]; exact hp)
        else
          Classical.choose (A.nonblocking v)
      choose_valid := fun v hp s => by
        split_ifs with hne
        · let h₀ := Classical.choose (hS_min v s hne)
          have hmem : h₀ ∈ S v s := (Classical.choose_spec (hS_min v s hne)).1
          exact (σ'.choose_valid h₀ (by rw [hmem.2.2]; exact hp)).trans hmem.2.2
        · exact Classical.choose_spec (A.nonblocking v) }
  refine ⟨σ, fun h hc => ?_⟩
  induction h using History.recSnoc with
  | hnil =>
    exact ⟨History.nil A v₀, σ'.historyConsistent_nil, rfl, rfl, prefixPreorder_refl O _⟩
  | hsnoc h e he ih =>
    rw [Strategy.historyConsistent_snoc_iff] at hc
    rcases ih hc.1 with ⟨h', hh'cons, hh'len, hh'tgt, hh'pre⟩
    by_cases hp : A.owner h.target = .p1
    · have hne : (S h.target h.length).Nonempty := ⟨h', hh'cons, hh'len, hh'tgt⟩
      let h₀ := Classical.choose (hS_min h.target h.length hne)
      have h₀spec := Classical.choose_spec (hS_min h.target h.length hne)
      have h₀mem : h₀ ∈ S h.target h.length := h₀spec.1
      have h₀min : PrefixPreorder O h₀.cols h'.cols :=
        h₀spec.2 h' ⟨hh'cons, hh'len, hh'tgt⟩
      have he_eq : e = σ'.choose h₀ (by rw [h₀mem.2.2]; exact hp) := by
        have hstep := hc.2 hp
        rw [StepCounterStrategy.toStrategy_choose] at hstep
        simpa [σ, hne] using hstep
      have he₀ : A.fromVertex e = h₀.target := by rw [h₀mem.2.2]; exact he
      refine ⟨h₀.snoc e he₀, ?_, by simp [h₀mem.2.1], by simp, ?_⟩
      · rw [Strategy.historyConsistent_snoc_iff]
        exact ⟨h₀mem.1, fun _ => he_eq⟩
      · rw [History.cols_snoc, History.cols_snoc]
        exact prefixPreorder_append_right (prefixPreorder_trans h₀min hh'pre) [A.col e]
    · have he' : A.fromVertex e = h'.target := by rw [hh'tgt]; exact he
      refine ⟨h'.snoc e he', ?_, by simp [hh'len], by simp, ?_⟩
      · rw [Strategy.historyConsistent_snoc_iff]
        refine ⟨hh'cons, fun hp' => ?_⟩
        rw [hh'tgt] at hp'
        exact absurd hp' hp
      · rw [History.cols_snoc, History.cols_snoc]
        exact prefixPreorder_append_right hh'pre [A.col e]

/-- Direct corollary of `lem:konig` and `lem:stepCounterCanBeNotWorse`: step-counter strategies
suffice for any open, step-monotonic objective over finitely branching arenas. -/
theorem stepCounter_suffices_open_stepMonotonic {V E C : Type*} {A : Arena V E C}
    (hfb : A.IsFinitelyBranching) {O : Set (ωSequence C)} (hopen : IsOpen O)
    (hmono : IsStepMonotonic O) {v₀ : V} (hv₀ : v₀ ∈ A.WinningRegion O) :
    ∃ σ : StepCounterStrategy A, (σ.toStrategy v₀).IsWinning O := by
  rw [Arena.mem_winningRegion_iff] at hv₀
  rcases hv₀ with ⟨σ', hwin'⟩
  obtain ⟨k, hk⟩ := konig_open_winning hfb hopen hwin'
  obtain ⟨σ, hdom⟩ := stepCounter_locally_not_worse hfb hmono σ'
  refine ⟨σ, ?_⟩
  rw [Strategy.isWinning_iff]
  intro ρ hρ
  have hc_k : (σ.toStrategy v₀).HistoryConsistent (ρ.take k) :=
    ((σ.toStrategy v₀).playConsistent_iff_forall_take ρ).1 hρ k
  rcases hdom (ρ.take k) hc_k with ⟨h', hh'cons, hh'len, _, hh'pre⟩
  have hsat' : AlreadySatisfies O h'.cols := hk h' hh'cons (by simp [hh'len])
  have hsat : AlreadySatisfies O (ρ.take k).cols := alreadySatisfies_of_prefixPreorder hsat' hh'pre
  have hsplit : ρ.col = (ρ.take k).cols ++ω ρ.col.drop k := by
    rw [Play.cols_take, ωSequence.append_take_drop]
  rw [hsplit]
  exact (alreadySatisfies_iff O _).1 hsat (ρ.col.drop k)

/-! ### Lemma `lem:encodingTheStep` (`main.tex:537`) -/

/-- **Lemma `lem:encodingTheStep` (pure step-counter case)**: if all histories from `v₀` reaching
the same vertex have the same length (`∀ h, h.length = dist h.target`), then any winning
step-counter strategy from `v₀` yields a winning memoryless strategy from `v₀`. -/
theorem encoding_the_step_memoryless {V E C : Type*} {A : Arena V E C} {v₀ : V}
    (dist : V → ℕ) (hdist : ∀ h : History A v₀, h.length = dist h.target)
    {O : Set (ωSequence C)} {σ : StepCounterStrategy A} (hwin : (σ.toStrategy v₀).IsWinning O) :
    ∃ τ : MemorylessStrategy A, (τ.toStrategy v₀).IsWinning O := by
  let τ : MemorylessStrategy A :=
    { choose := fun v hp => σ.choose v hp (dist v)
      choose_valid := fun v hp => σ.choose_valid v hp (dist v) }
  refine ⟨τ, ?_⟩
  rw [Strategy.isWinning_iff]
  intro ρ hρ
  have hcons : (σ.toStrategy v₀).PlayConsistent ρ := by
    rw [Strategy.playConsistent_iff] at hρ ⊢
    intro n hp
    have h1 := hρ n hp
    rw [MemorylessStrategy.toStrategy_choose] at h1
    rw [StepCounterStrategy.toStrategy_choose]
    have hlen : (ρ.take n).length = dist (ρ.take n).target := hdist (ρ.take n)
    simpa [τ, hlen] using h1
  exact (Strategy.isWinning_iff _ O).1 hwin ρ hcons

/-- **Lemma `lem:encodingTheStep` (step-counter + memory `F` case)**: if all histories from `v₀`
reaching the same vertex have the same length, then any winning step-counter + `F` strategy from
`v₀` yields a winning `F`-memory strategy from `v₀`. -/
theorem encoding_the_step_finMem {V E C F : Type*} {A : Arena V E C} {v₀ : V}
    (dist : V → ℕ) (hdist : ∀ h : History A v₀, h.length = dist h.target)
    {O : Set (ωSequence C)} {σ : StepCounterMemStrategy A F}
    (hwin : (σ.toStrategy v₀).IsWinning O) :
    ∃ τ : MemoryStrategy A F, (τ.toStrategy v₀).IsWinning O := by
  let τ : MemoryStrategy A F :=
    { mem :=
        { init := σ.init
          update := fun f e => σ.memUpdate (dist (A.fromVertex e)) f e }
      choose := fun v hp f => σ.choose v hp (dist v) f
      choose_valid := fun v hp f => σ.choose_valid v hp (dist v) f }
  have heval : ∀ h : History A v₀, τ.mem.eval h = σ.evalMem h := by
    intro h
    induction h using History.recSnoc with
    | hnil =>
      rw [MemoryStructure.eval_nil, StepCounterMemStrategy.evalMem_nil]
    | hsnoc h e he ih =>
      rw [MemoryStructure.eval_snoc, StepCounterMemStrategy.evalMem_snoc, ih]
      change σ.memUpdate (dist (A.fromVertex e)) (σ.evalMem h) e =
        σ.memUpdate h.length (σ.evalMem h) e
      rw [he, ← hdist h]
  refine ⟨τ, ?_⟩
  rw [Strategy.isWinning_iff]
  intro ρ hρ
  have hcons : (σ.toStrategy v₀).PlayConsistent ρ := by
    rw [Strategy.playConsistent_iff] at hρ ⊢
    intro n hp
    have h1 := hρ n hp
    rw [MemoryStrategy.toStrategy_choose] at h1
    rw [StepCounterMemStrategy.toStrategy_choose]
    rw [heval (ρ.take n)] at h1
    have hlen : (ρ.take n).length = dist (ρ.take n).target := hdist (ρ.take n)
    simpa [τ, hlen] using h1
  exact (Strategy.isWinning_iff _ O).1 hwin ρ hcons

/-! ### Lemma `lem:uniformML` (`main.tex:719-722`, [CN06, Lemma 5]) -/

/-- **Lemma `lem:uniformML`** (`main.tex:719-722`, `[CN06, Lemma 5]`): for any prefix-independent
objective `O` and arena `A`, if every vertex in `W_{A, 1}` admits a winning memoryless strategy,
then Player 1 has a *uniformly* winning memoryless strategy in `A`. -/
theorem uniform_memoryless_of_prefixIndependent {V E C : Type*} {A : Arena V E C}
    {O : Set (ωSequence C)} (hpi : IsPrefixIndependent O)
    (hlocal : ∀ v ∈ A.WinningRegion O, ∃ σ : MemorylessStrategy A, (σ.toStrategy v).IsWinning O) :
    ∃ σ : MemorylessStrategy A, σ.IsUniformlyWinning O := by
  classical
  let stratAt : (v : V) → v ∈ A.WinningRegion O → MemorylessStrategy A :=
    fun v hv => Classical.choose (hlocal v hv)
  have hstratAt_win : ∀ (v : V) (hv : v ∈ A.WinningRegion O),
      ((stratAt v hv).toStrategy v).IsWinning O :=
    fun v hv => Classical.choose_spec (hlocal v hv)
  let Reach : V → Set V := fun v =>
    if hv : v ∈ A.WinningRegion O then
      { u : V | ∃ h : History A v,
        ((stratAt v hv).toStrategy v).HistoryConsistent h ∧ h.target = u }
    else ∅
  have hself_reach : ∀ {v : V}, v ∈ A.WinningRegion O → v ∈ Reach v := by
    intro v hv
    simp only [Reach, hv, ↓reduceDIte, Set.mem_ofPred_eq]
    exact ⟨History.nil A v, ((stratAt v hv).toStrategy v).historyConsistent_nil, History.target_nil⟩
  have hreach_sub : ∀ {v u : V}, u ∈ Reach v → v ∈ A.WinningRegion O ∧ u ∈ A.WinningRegion O := by
    intro v u hu
    by_cases hv : v ∈ A.WinningRegion O
    · simp only [Reach, hv, ↓reduceDIte, Set.mem_ofPred_eq] at hu
      rcases hu with ⟨h, hc, rfl⟩
      exact ⟨hv, target_mem_winningRegion_of_consistent hpi (hstratAt_win v hv) hc⟩
    · simp only [Reach, hv, ↓reduceDIte, Set.mem_empty_iff_false] at hu
  have hwf : WellFounded (WellOrderingRel : V → V → Prop) :=
    (inferInstance : IsWellOrder V WellOrderingRel).wf
  have hmin_exists : ∀ u ∈ A.WinningRegion O,
      ∃ w : V, u ∈ Reach w ∧ ∀ w' : V, u ∈ Reach w' → ¬ WellOrderingRel w' w := by
    intro u hu
    let S : Set V := { w : V | u ∈ Reach w }
    have hne : S.Nonempty := ⟨u, hself_reach hu⟩
    exact ⟨hwf.min S hne, hwf.min_mem S hne, fun w' hw' => hwf.not_lt_min S hw'⟩
  let mu : V → V := fun u =>
    if hu : u ∈ A.WinningRegion O then Classical.choose (hmin_exists u hu) else u
  have hmu_reach : ∀ {u : V}, u ∈ A.WinningRegion O → u ∈ Reach (mu u) := by
    intro u hu
    simp only [mu, hu, ↓reduceDIte]
    exact (Classical.choose_spec (hmin_exists u hu)).1
  have hmu_min : ∀ {u w' : V}, u ∈ A.WinningRegion O → u ∈ Reach w' →
      ¬ WellOrderingRel w' (mu u) := by
    intro u w' hu hw'
    simp only [mu, hu, ↓reduceDIte]
    exact (Classical.choose_spec (hmin_exists u hu)).2 w' hw'
  let σ : MemorylessStrategy A :=
    { choose := fun u hp =>
        if hu : u ∈ A.WinningRegion O then
          have hmu_win : mu u ∈ A.WinningRegion O := (hreach_sub (hmu_reach hu)).1
          (stratAt (mu u) hmu_win).choose u hp
        else
          Classical.choose (A.nonblocking u)
      choose_valid := fun u hp => by
        split_ifs with hu
        · exact (stratAt (mu u) (hreach_sub (hmu_reach hu)).1).choose_valid u hp
        · exact Classical.choose_spec (A.nonblocking u) }
  refine ⟨σ, ?_⟩
  rw [MemorylessStrategy.isUniformlyWinning_iff]
  intro v₀ hv₀
  rw [Strategy.isWinning_iff]
  intro ρ hρ
  have hstep_one : ∀ n : ℕ, ρ.vertex n ∈ A.WinningRegion O →
      ρ.vertex (n + 1) ∈ Reach (mu (ρ.vertex n)) := by
    intro n hwn
    have hreach_n : ρ.vertex n ∈ Reach (mu (ρ.vertex n)) := hmu_reach hwn
    have hmu_win : mu (ρ.vertex n) ∈ A.WinningRegion O := (hreach_sub hreach_n).1
    simp only [Reach, hmu_win, ↓reduceDIte, Set.mem_ofPred_eq] at hreach_n ⊢
    rcases hreach_n with ⟨h, hcons, htgt⟩
    let e := ρ.edges n
    have he : A.fromVertex e = h.target := by rw [htgt]; exact ρ.fromVertex_edges n
    refine ⟨h.snoc e he, ?_, by simp [e]⟩
    rw [Strategy.historyConsistent_snoc_iff]
    refine ⟨hcons, fun hp => ?_⟩
    have hp' : A.owner (ρ.vertex n) = .p1 := by rwa [htgt] at hp
    have hρn := (Strategy.playConsistent_iff _ _).1 hρ n hp'
    rw [MemorylessStrategy.toStrategy_choose] at hρn
    have hσ_eq : σ.choose (ρ.take n).target (by simpa [Play.target_take] using hp') =
        (stratAt (mu (ρ.vertex n)) hmu_win).choose (ρ.vertex n) hp' := by
      simp only [σ, Play.target_take, hwn, ↓reduceDIte]
    change ρ.edges n = _
    rw [hρn, hσ_eq, MemorylessStrategy.toStrategy_choose]
    congr 1
    exact htgt.symm
  have hwin_all : ∀ n : ℕ, ρ.vertex n ∈ A.WinningRegion O := by
    intro n
    induction n with
    | zero => rw [Play.vertex_zero]; exact hv₀
    | succ n ih => exact (hreach_sub (hstep_one n ih)).2
  let img : Set V := Set.range (fun n : ℕ => mu (ρ.vertex n))
  have himg_ne : img.Nonempty := ⟨mu (ρ.vertex 0), 0, rfl⟩
  let wStar : V := hwf.min img himg_ne
  have hwStar_mem : wStar ∈ img := hwf.min_mem img himg_ne
  rcases hwStar_mem with ⟨N, hN⟩
  have hstab : ∀ k : ℕ, mu (ρ.vertex (N + k)) = wStar := by
    intro k
    induction k with
    | zero => simpa using hN
    | succ k ih =>
      have hreach_succ : ρ.vertex (N + k + 1) ∈ Reach (mu (ρ.vertex (N + k))) :=
        hstep_one (N + k) (hwin_all (N + k))
      rw [ih] at hreach_succ
      have hnot_lt_right : ¬ WellOrderingRel wStar (mu (ρ.vertex (N + k + 1))) :=
        hmu_min (hwin_all (N + k + 1)) hreach_succ
      have hnot_lt_left : ¬ WellOrderingRel (mu (ρ.vertex (N + k + 1))) wStar :=
        hwf.not_lt_min img ⟨N + k + 1, rfl⟩
      rcases trichotomous_of WellOrderingRel (mu (ρ.vertex (N + k + 1))) wStar with hlt | heq | hgt
      · exact absurd hlt hnot_lt_left
      · exact heq
      · exact absurd hgt hnot_lt_right
  have hreach_N : ρ.vertex N ∈ Reach wStar := by
    rw [← hN]
    exact hmu_reach (hwin_all N)
  have hwStar_win : wStar ∈ A.WinningRegion O := (hreach_sub hreach_N).1
  simp only [Reach, hwStar_win, ↓reduceDIte, Set.mem_ofPred_eq] at hreach_N
  rcases hreach_N with ⟨h₀, hh₀_cons, hh₀_tgt⟩
  let ρ_tail : Play A h₀.target :=
    { edges := (ρ.drop N).edges
      valid_zero := by rw [hh₀_tgt]; exact (ρ.drop N).valid_zero
      valid_step := (ρ.drop N).valid_step }
  have htail_cons :
      (((stratAt wStar hwStar_win).toStrategy wStar).shift h₀).PlayConsistent ρ_tail := by
    rw [Strategy.playConsistent_iff]
    intro k hp
    have hedge : ∀ j : ℕ, ρ_tail.edges j = ρ.edges (N + j) := fun j => by
      change (ρ.drop N).edges j = ρ.edges (N + j)
      rw [Play.edges_drop, ωSequence.get_drop]
    have hv_eq : ρ_tail.vertex k = ρ.vertex (N + k) := by
      cases k with
      | zero => rw [Play.vertex_zero, hh₀_tgt, Nat.add_zero]
      | succ k =>
        rw [Play.vertex_succ, hedge k, ← Play.vertex_succ, Nat.add_assoc]
    have hp' : A.owner (ρ.vertex (N + k)) = .p1 := by rwa [hv_eq] at hp
    have hρk := (Strategy.playConsistent_iff _ _).1 hρ (N + k) hp'
    rw [MemorylessStrategy.toStrategy_choose] at hρk
    have hstrat_congr : ∀ {a b : V} (ha : a ∈ A.WinningRegion O) (hb : b ∈ A.WinningRegion O),
        a = b → stratAt a ha = stratAt b hb := by
      rintro a _ ha hb rfl
      rfl
    have hσ_eq : σ.choose (ρ.take (N + k)).target (by simpa [Play.target_take] using hp') =
        (stratAt wStar hwStar_win).choose (ρ.vertex (N + k)) hp' := by
      have hwk := hwin_all (N + k)
      simp only [σ, Play.target_take, hwk, ↓reduceDIte]
      have hst := hstrat_congr (hreach_sub (hmu_reach hwk)).1 hwStar_win (hstab k)
      rw [hst]
    rw [Strategy.shift_choose, MemorylessStrategy.toStrategy_choose]
    rw [hedge k, hρk, hσ_eq]
    congr 1
    rw [History.target_append, Play.target_take, hv_eq]
  have hfull_cons :=
    ((stratAt wStar hwStar_win).toStrategy wStar).playConsistent_prependHistory_of_shift
      hh₀_cons htail_cons
  have hfull_in : (Play.prependHistory h₀ ρ_tail).col ∈ O :=
    (Strategy.isWinning_iff _ O).1 (hstratAt_win wStar hwStar_win) _ hfull_cons
  rw [Play.col_prependHistory] at hfull_in
  have htail_in : ρ_tail.col ∈ O :=
    ((isPrefixIndependent_iff O).1 hpi h₀.cols ρ_tail.col).1 hfull_in
  have hcol_tail : ρ_tail.col = ρ.col.drop N := by
    ext k
    rw [Play.col_apply, ωSequence.get_drop, Play.col_apply]
    change A.col ((ρ.drop N).edges k) = A.col (ρ.edges (N + k))
    rw [Play.edges_drop, ωSequence.get_drop]
  rw [hcol_tail] at htail_in
  have hsplit : ρ.col = ρ.col.take N ++ω ρ.col.drop N := (ωSequence.append_take_drop N ρ.col).symm
  rw [hsplit]
  exact ((isPrefixIndependent_iff O).1 hpi (ρ.col.take N) (ρ.col.drop N)).2 htail_in

/-! ### Product Arena Bridge and Lemma `lem:uniform` (`main.tex:726-738`) -/

/-- Lift a history in `A` from `v₀` to a history in `A.prodStepCounter` from `(v₀, s₀)`. -/
def liftHistoryStep {V E C : Type*} (A : Arena V E C) {v₀ : V} (s₀ : ℕ) :
    History A v₀ → History A.prodStepCounter (v₀, s₀) :=
  fun h =>
    ⟨h.edges.mapIdx (fun i e => (e, s₀ + i)), by
      rcases h with ⟨es, hval⟩
      induction es generalizing v₀ s₀ with
      | nil => exact A.prodStepCounter.isValidHistory_nil (v₀, s₀)
      | cons e es ih =>
        rw [Arena.isValidHistory_cons_iff] at hval
        simp only [List.mapIdx_cons, Nat.add_zero]
        rw [Arena.isValidHistory_cons_iff]
        refine ⟨by simp [hval.1], ?_⟩
        have hshift : List.mapIdx (fun i e' => (e', s₀ + (i + 1))) es =
            List.mapIdx (fun i e' => (e', (s₀ + 1) + i)) es := by
          apply List.ext_getElem
          · simp
          · intro i hi₁ hi₂
            simp only [List.getElem_mapIdx]
            congr 1
            omega
        rw [Arena.prodStepCounter_toVertex, hshift]
        exact ih (v₀ := A.toVertex e) (s₀ := s₀ + 1) hval.2⟩

/-- Project a history in `A.prodStepCounter` from `(v₀, s₀)` back to `A` from `v₀`. -/
def projHistoryStep {V E C : Type*} (A : Arena V E C) {v₀ : V} {s₀ : ℕ}
    (h : History A.prodStepCounter (v₀, s₀)) : History A v₀ :=
  ⟨h.edges.map Prod.fst, by
    rcases h with ⟨es, hval⟩
    induction es generalizing v₀ s₀ with
    | nil => exact A.isValidHistory_nil v₀
    | cons p es ih =>
      rw [Arena.isValidHistory_cons_iff] at hval
      simp only [List.map_cons]
      rw [Arena.isValidHistory_cons_iff]
      refine ⟨by simpa using congrArg Prod.fst hval.1, ?_⟩
      have h2 := hval.2
      rw [Arena.prodStepCounter_toVertex] at h2
      exact ih (v₀ := A.toVertex p.1) (s₀ := p.2 + 1) h2⟩

theorem projHistoryStep_target {V E C : Type*} (A : Arena V E C) {v₀ : V} {s₀ : ℕ}
    (h : History A.prodStepCounter (v₀, s₀)) :
    (projHistoryStep A h).target = h.target.1 := by
  induction h using History.recSnoc with
  | hnil =>
    rw [History.target_eq, History.target_nil]
    change A.lastVertex v₀ (List.map Prod.fst (History.nil A.prodStepCounter (v₀, s₀)).edges) = v₀
    rw [History.edges_nil, List.map_nil, Arena.lastVertex_nil]
  | hsnoc h p hp _ =>
    rw [History.target_eq, History.target_snoc, Arena.prodStepCounter_toVertex]
    change A.lastVertex v₀ (List.map Prod.fst (h.snoc p hp).edges) = A.toVertex p.1
    rw [History.edges_snoc, List.map_append, List.map_singleton, Arena.lastVertex_append_singleton]

theorem historyStep_target_snd {V E C : Type*} (A : Arena V E C) {v₀ : V} {s₀ : ℕ}
    (h : History A.prodStepCounter (v₀, s₀)) :
    h.target.2 = s₀ + h.length := by
  induction h using History.recSnoc with
  | hnil => simp
  | hsnoc h p hp ih =>
    have hp2 : p.2 = h.target.2 := by
      simpa [Arena.prodStepCounter_fromVertex] using congrArg Prod.snd hp
    simp only [History.target_snoc, Arena.prodStepCounter_toVertex, History.length_snoc, hp2, ih]
    omega

theorem liftHistoryStep_projHistoryStep {V E C : Type*} (A : Arena V E C) {v₀ : V} {s₀ : ℕ}
    (h : History A.prodStepCounter (v₀, s₀)) :
    liftHistoryStep A s₀ (projHistoryStep A h) = h := by
  refine History.ext ?_
  apply List.ext_getElem
  · simp [liftHistoryStep, projHistoryStep]
  · intro i hi₁ hi₂
    simp only [liftHistoryStep, projHistoryStep, List.getElem_mapIdx, List.getElem_map]
    have htake_snd : (h.take i).target.2 = s₀ + i := by
      have h1 := historyStep_target_snd A (h.take i)
      rw [History.length_take, History.length_eq, Nat.min_eq_left (Nat.le_of_lt hi₂)] at h1
      exact h1
    have hdrop := A.prodStepCounter.isValidHistory_drop h.valid i
    have hsub : h.edges.drop i = h.edges[i]'hi₂ :: h.edges.drop (i + 1) :=
      List.drop_eq_getElem_cons hi₂
    rw [hsub, Arena.isValidHistory_cons_iff] at hdrop
    have hfrom : (h.edges[i]'hi₂).2 = (h.take i).target.2 := by
      have h1 := congrArg Prod.snd hdrop.1
      rw [Arena.prodStepCounter_fromVertex] at h1
      rw [History.target_eq, History.edges_take]
      exact h1
    exact Prod.ext rfl (by rw [hfrom, htake_snd])

theorem projHistoryStep_liftHistoryStep {V E C : Type*} (A : Arena V E C) {v₀ : V} (s₀ : ℕ)
    (h : History A v₀) : projHistoryStep A (liftHistoryStep A s₀ h) = h := by
  refine History.ext ?_
  show (projHistoryStep A (liftHistoryStep A s₀ h)).edges = h.edges
  apply List.ext_getElem
  · simp [liftHistoryStep, projHistoryStep]
  · intro i _ _
    simp [liftHistoryStep, projHistoryStep]

/-- Lift a play in `A` from `v₀` to a play in `A.prodStepCounter` from `(v₀, s₀)`. -/
def liftPlayStep {V E C : Type*} (A : Arena V E C) {v₀ : V} (s₀ : ℕ) (ρ : Play A v₀) :
    Play A.prodStepCounter (v₀, s₀) where
  edges := ωSequence.mk (fun n => (ρ.edges n, s₀ + n))
  valid_zero := by
    simp only [Arena.prodStepCounter_fromVertex, ωSequence.get_fun, Nat.add_zero]
    exact Prod.ext ρ.valid_zero rfl
  valid_step n := by
    simp only [Arena.prodStepCounter_fromVertex, Arena.prodStepCounter_toVertex, ωSequence.get_fun]
    exact Prod.ext (ρ.valid_step n) (by omega)

/-- Project a play in `A.prodStepCounter` from `(v₀, s₀)` back to `A` from `v₀`. -/
def projPlayStep {V E C : Type*} (A : Arena V E C) {v₀ : V} {s₀ : ℕ}
    (ρ : Play A.prodStepCounter (v₀, s₀)) : Play A v₀ where
  edges := ρ.edges.map Prod.fst
  valid_zero := by
    simpa [ωSequence.get_map] using congrArg Prod.fst ρ.valid_zero
  valid_step n := by
    simpa [ωSequence.get_map] using congrArg Prod.fst (ρ.valid_step n)

theorem projPlayStep_col {V E C : Type*} (A : Arena V E C) {v₀ : V} {s₀ : ℕ}
    (ρ : Play A.prodStepCounter (v₀, s₀)) : (projPlayStep A ρ).col = ρ.col := by
  ext n
  rw [Play.col_apply, Play.col_apply, Arena.prodStepCounter_col]
  rfl

theorem liftPlayStep_col {V E C : Type*} (A : Arena V E C) {v₀ : V} (s₀ : ℕ) (ρ : Play A v₀) :
    (liftPlayStep A s₀ ρ).col = ρ.col := by
  ext n
  rw [Play.col_apply, Play.col_apply, Arena.prodStepCounter_col]
  rfl

theorem projPlayStep_take {V E C : Type*} (A : Arena V E C) {v₀ : V} {s₀ : ℕ}
    (ρ : Play A.prodStepCounter (v₀, s₀)) (n : ℕ) :
    (projPlayStep A ρ).take n = projHistoryStep A (ρ.take n) := by
  refine History.ext ?_
  show ((projPlayStep A ρ).take n).edges = (projHistoryStep A (ρ.take n)).edges
  rw [Play.edges_take]
  change (ρ.edges.map Prod.fst).take n = List.map Prod.fst (ρ.take n).edges
  rw [Play.edges_take, ωSequence.map_take]

theorem projPlayStep_vertex {V E C : Type*} (A : Arena V E C) {v₀ : V} {s₀ : ℕ}
    (ρ : Play A.prodStepCounter (v₀, s₀)) (n : ℕ) :
    (projPlayStep A ρ).vertex n = (ρ.vertex n).1 := by
  cases n with
  | zero => rw [Play.vertex_zero, Play.vertex_zero]
  | succ n =>
    rw [Play.vertex_succ, Play.vertex_succ, Arena.prodStepCounter_toVertex]
    rfl

theorem liftPlayStep_vertex {V E C : Type*} (A : Arena V E C) {v₀ : V} (s₀ : ℕ)
    (ρ : Play A v₀) (n : ℕ) :
    (liftPlayStep A s₀ ρ).vertex n = (ρ.vertex n, s₀ + n) := by
  cases n with
  | zero =>
    rw [Play.vertex_zero, Play.vertex_zero, Nat.add_zero]
  | succ n =>
    rw [Play.vertex_succ, Play.vertex_succ, Arena.prodStepCounter_toVertex]
    change (A.toVertex (ρ.edges n), (s₀ + n) + 1) = (A.toVertex (ρ.edges n), s₀ + (n + 1))
    exact Prod.ext rfl (by omega)

theorem playStep_vertex_snd {V E C : Type*} (A : Arena V E C) {v₀ : V} {s₀ : ℕ}
    (ρ : Play A.prodStepCounter (v₀, s₀)) (n : ℕ) :
    (ρ.vertex n).2 = s₀ + n := by
  have := historyStep_target_snd A (ρ.take n)
  simpa [Play.target_take, Play.length_take] using this

theorem liftPlayStep_projPlayStep {V E C : Type*} (A : Arena V E C) {v₀ : V} {s₀ : ℕ}
    (ρ : Play A.prodStepCounter (v₀, s₀)) :
    liftPlayStep A s₀ (projPlayStep A ρ) = ρ := by
  refine Play.ext (ωSequence.ext fun n => ?_)
  have hv := playStep_vertex_snd A ρ n
  have hf := congrArg Prod.snd (ρ.fromVertex_edges n)
  rw [Arena.prodStepCounter_fromVertex] at hf
  change ((ρ.edges n).1, s₀ + n) = ρ.edges n
  exact Prod.ext rfl (by rw [hf, hv])

/-- Winning region equivalence between `A` and `A.prodStepCounter`. -/
theorem mem_winningRegion_prodStepCounter_iff {V E C : Type*} (A : Arena V E C)
    (O : Set (ωSequence C)) (v : V) (s : ℕ) :
    (v, s) ∈ A.prodStepCounter.WinningRegion O ↔ v ∈ A.WinningRegion O := by
  rw [Arena.mem_winningRegion_iff, Arena.mem_winningRegion_iff]
  constructor
  · rintro ⟨σ, hwin⟩
    let τ : Strategy A v :=
      { choose := fun h hp =>
          (σ.choose (liftHistoryStep A s h) (by
            have ht : (liftHistoryStep A s h).target.1 = h.target := by
              rw [← projHistoryStep_target, projHistoryStep_liftHistoryStep]
            rw [Arena.prodStepCounter_owner, ht]
            exact hp)).1
        choose_valid := fun h hp => by
          have ht : (liftHistoryStep A s h).target.1 = h.target := by
            rw [← projHistoryStep_target, projHistoryStep_liftHistoryStep]
          have hv := σ.choose_valid (liftHistoryStep A s h) (by
            rw [Arena.prodStepCounter_owner, ht]; exact hp)
          simpa [Arena.prodStepCounter_fromVertex, ht] using congrArg Prod.fst hv }
    refine ⟨τ, ?_⟩
    rw [Strategy.isWinning_iff]
    intro ρ hρ
    have hcons : σ.PlayConsistent (liftPlayStep A s ρ) := by
      rw [Strategy.playConsistent_iff]
      intro n hp
      have hp' : A.owner (ρ.vertex n) = .p1 := by
        rw [liftPlayStep_vertex, Arena.prodStepCounter_owner] at hp
        exact hp
      have hstep := (Strategy.playConsistent_iff _ _).1 hρ n hp'
      have htk : (liftPlayStep A s ρ).take n = liftHistoryStep A s (ρ.take n) := by
        rw [← liftHistoryStep_projHistoryStep A ((liftPlayStep A s ρ).take n),
          ← projPlayStep_take]
        have hproj : projPlayStep A (liftPlayStep A s ρ) = ρ := by
          refine Play.ext ?_
          ext k
          rfl
        rw [hproj]
      have hvalid_snd : (σ.choose ((liftPlayStep A s ρ).take n)
          (by simpa [Play.target_take] using hp)).2 = s + n := by
        have hf := congrArg Prod.snd (σ.choose_valid ((liftPlayStep A s ρ).take n)
          (by simpa [Play.target_take] using hp))
        simpa [Arena.prodStepCounter_fromVertex, Play.target_take, playStep_vertex_snd] using hf
      apply Prod.ext
      · change ρ.edges n = (σ.choose ((liftPlayStep A s ρ).take n) _).1
        rw [hstep]
        dsimp only [τ]
        congr 1
        exact σ.choose_congr htk.symm _ _
      · change s + n = (σ.choose ((liftPlayStep A s ρ).take n) _).2
        exact hvalid_snd.symm
    have hmem := (Strategy.isWinning_iff _ O).1 hwin (liftPlayStep A s ρ) hcons
    rwa [liftPlayStep_col] at hmem
  · rintro ⟨σ, hwin⟩
    let τ : Strategy A.prodStepCounter (v, s) :=
      { choose := fun h hp =>
          (σ.choose (projHistoryStep A h) (by
            rw [projHistoryStep_target]
            simpa [Arena.prodStepCounter_owner] using hp), h.target.2)
        choose_valid := fun h hp => by
          apply Prod.ext
          · have hv := σ.choose_valid (projHistoryStep A h) (by
              rw [projHistoryStep_target]
              simpa [Arena.prodStepCounter_owner] using hp)
            rw [Arena.prodStepCounter_fromVertex]
            exact hv.trans (projHistoryStep_target A h)
          · rw [Arena.prodStepCounter_fromVertex] }
    refine ⟨τ, ?_⟩
    rw [Strategy.isWinning_iff]
    intro ρ hρ
    have hcons : σ.PlayConsistent (projPlayStep A ρ) := by
      rw [Strategy.playConsistent_iff]
      intro n hp
      have hp' : A.prodStepCounter.owner (ρ.vertex n) = .p1 := by
        rw [Arena.prodStepCounter_owner, ← projPlayStep_vertex]
        exact hp
      have hstep := (Strategy.playConsistent_iff _ _).1 hρ n hp'
      have h1 := congrArg Prod.fst hstep
      change (ρ.edges n).1 = σ.choose ((projPlayStep A ρ).take n) _
      rw [h1]
      dsimp only [τ]
      exact σ.choose_congr (projPlayStep_take A ρ n).symm _ _
    have hmem := (Strategy.isWinning_iff _ O).1 hwin (projPlayStep A ρ) hcons
    rwa [projPlayStep_col] at hmem

/-- **Lemma `lem:uniform`** (`main.tex:726-738`): for any prefix-independent objective `O` and
arena `A`, if every vertex in `W_{A, 1}` admits a winning step-counter strategy, then Player 1
has a *uniformly* winning step-counter strategy in `A`. -/
theorem uniform_stepCounter_of_prefixIndependent {V E C : Type*} {A : Arena V E C}
    {O : Set (ωSequence C)} (hpi : IsPrefixIndependent O)
    (hlocal : ∀ v ∈ A.WinningRegion O, ∃ σ : StepCounterStrategy A, (σ.toStrategy v).IsWinning O) :
    ∃ σ : StepCounterStrategy A, σ.IsUniformlyWinning O := by
  have hml_prod : ∀ vs ∈ A.prodStepCounter.WinningRegion O,
      ∃ τ : MemorylessStrategy A.prodStepCounter, (τ.toStrategy vs).IsWinning O := by
    rintro ⟨v, s⟩ hvs
    rw [mem_winningRegion_prodStepCounter_iff] at hvs
    rcases hlocal v hvs with ⟨σ, hwin⟩
    let τ : MemorylessStrategy A.prodStepCounter :=
      { choose := fun ut hp =>
          (σ.choose ut.1 (by simpa [Arena.prodStepCounter_owner] using hp) (ut.2 - s), ut.2)
        choose_valid := fun ut hp => by
          rw [Arena.prodStepCounter_fromVertex]
          exact Prod.ext (σ.choose_valid ut.1
            (by simpa [Arena.prodStepCounter_owner] using hp) (ut.2 - s)) rfl }
    refine ⟨τ, ?_⟩
    rw [Strategy.isWinning_iff]
    intro ρ hρ
    have hcons : (σ.toStrategy v).PlayConsistent (projPlayStep A ρ) := by
      rw [Strategy.playConsistent_iff]
      intro n hp
      have hp' : A.prodStepCounter.owner (ρ.vertex n) = .p1 := by
        rw [Arena.prodStepCounter_owner, ← projPlayStep_vertex]
        exact hp
      have hstep := (Strategy.playConsistent_iff _ _).1 hρ n hp'
      rw [MemorylessStrategy.toStrategy_choose] at hstep
      have h1 := congrArg Prod.fst hstep
      rw [StepCounterStrategy.toStrategy_choose]
      change (ρ.edges n).1 = σ.choose ((projPlayStep A ρ).take n).target _ _
      rw [h1]
      simp only [τ, Play.target_take, Play.length_take, playStep_vertex_snd, projPlayStep_vertex,
        Nat.add_sub_cancel_left]
    have hmem := (Strategy.isWinning_iff _ O).1 hwin (projPlayStep A ρ) hcons
    rwa [projPlayStep_col] at hmem
  obtain ⟨τ, hτ_unif⟩ := uniform_memoryless_of_prefixIndependent hpi hml_prod
  let σ : StepCounterStrategy A :=
    { choose := fun v hp s => (τ.choose (v, s) (by simpa [Arena.prodStepCounter_owner] using hp)).1
      choose_valid := fun v hp s => by
        have hv := τ.choose_valid (v, s) (by simpa [Arena.prodStepCounter_owner] using hp)
        simpa [Arena.prodStepCounter_fromVertex] using congrArg Prod.fst hv }
  refine ⟨σ, ?_⟩
  rw [StepCounterStrategy.isUniformlyWinning_iff]
  intro v hv
  have hv0 : (v, 0) ∈ A.prodStepCounter.WinningRegion O :=
    (mem_winningRegion_prodStepCounter_iff A O v 0).2 hv
  have hwin0 := (MemorylessStrategy.isUniformlyWinning_iff τ O).1 hτ_unif (v, 0) hv0
  rw [Strategy.isWinning_iff]
  intro ρ hρ
  have hcons : (τ.toStrategy (v, 0)).PlayConsistent (liftPlayStep A 0 ρ) := by
    rw [Strategy.playConsistent_iff]
    intro n hp
    have hv_eq : (liftPlayStep A 0 ρ).vertex n = (ρ.vertex n, n) := by
      simpa using liftPlayStep_vertex A 0 ρ n
    have hp' : A.owner (ρ.vertex n) = .p1 := by
      rw [hv_eq, Arena.prodStepCounter_owner] at hp
      exact hp
    have hstep := (Strategy.playConsistent_iff _ _).1 hρ n hp'
    rw [StepCounterStrategy.toStrategy_choose] at hstep
    rw [MemorylessStrategy.toStrategy_choose]
    have hfst : (τ.choose ((liftPlayStep A 0 ρ).take n).target
        (by simpa [Play.target_take] using hp)).1 = ρ.edges n := by
      rw [hstep]
      simp only [σ, Play.target_take, Play.length_take, hv_eq]
    have hsnd : (τ.choose ((liftPlayStep A 0 ρ).take n).target
        (by simpa [Play.target_take] using hp)).2 = n := by
      have hf := congrArg Prod.snd (τ.choose_valid ((liftPlayStep A 0 ρ).take n).target
        (by simpa [Play.target_take] using hp))
      simpa [Arena.prodStepCounter_fromVertex, Play.target_take, hv_eq] using hf
    apply Prod.ext
    · change ρ.edges n = _
      exact hfst.symm
    · change 0 + n = _
      simpa using hsnd.symm
  have hmem := (Strategy.isWinning_iff _ O).1 hwin0 (liftPlayStep A 0 ρ) hcons
  rwa [liftPlayStep_col] at hmem

end Papers.arxiv_2406_17482
