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
import Papers.arxiv_2406_17482.Payoffs
import Papers.arxiv_2406_17482.OpenAndUniform
import Cslib.Foundations.Combinatorics.InfiniteGraphRamsey
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Countable

/-!
# Prefix-Independent `Π₂` Objectives: Step-Counter Sufficiency

This module formalizes Section 5 and Appendix D of Bose et al. (`arXiv:2406.17482`):

- `piTwo_stepCounter_suffices_uniformly` (`thm:Pi2StepCounter`, `main.tex:404-451`): for any
  prefix-independent `Π₂` objective `O = ⋂ m, O_m` whose open constituents `O_m` are
  step-monotonic, step-counter strategies suffice uniformly over finitely branching arenas.
- `stepCounter_suffices_uniformly_mpSupGe` and `stepCounter_suffices_uniformly_tpSupInf`
  (`cor:MPTPsup`, `main.tex:455-457, 744-767`): uniform step-counter sufficiency for `MPsupge`
  and `TPsupinf`.
- `allColoursInfOften_stepCounter_suffices_uniformly`, `allColoursInfOften_finMem_insufficient`,
  and `allColoursInfOften_stepCounter_insufficient_infBranching` (`example:nonQuantObj` and
  `rem:example:nonQuantObj`, `main.tex:461-469, 770-844`): uniform step-counter sufficiency and
  both tightness counterexamples for the all-colours-infinitely-often objective.

## Main results

- `Papers.arxiv_2406_17482.piTwo_stepCounter_suffices_uniformly`
- `Papers.arxiv_2406_17482.stepCounter_suffices_uniformly_mpSupGe`
- `Papers.arxiv_2406_17482.stepCounter_suffices_uniformly_tpSupInf`
- `Papers.arxiv_2406_17482.allColoursInfOften_stepCounter_suffices_uniformly`
- `Papers.arxiv_2406_17482.allColoursInfOften_finMem_insufficient`
- `Papers.arxiv_2406_17482.allColoursInfOften_stepCounter_insufficient_infBranching`

## References

- Sougata Bose, Rasmus Ibsen-Jensen, David Purser, Patrick Totzke, Pierre Vandenhove,
  *The Power of Counting Steps in Quantitative Games*, arXiv:2406.17482 (2024).
-/

public section

namespace Papers.arxiv_2406_17482

open Cslib

/-! ### Private Helpers for Dependent Strategy Families and Agreement -/

private theorem strategy_family_choose_eq {V E C : Type*} {A : Arena V E C}
    {P : V → Prop} (F : (u : V) → P u → Strategy A u)
    {u₁ u₂ : V} (hu : u₁ = u₂) (hP₁ : P u₁) (hP₂ : P u₂)
    {h₁ : History A u₁} {h₂ : History A u₂} (he : h₁.edges = h₂.edges)
    (hp₁ : A.owner h₁.target = .p1) (hp₂ : A.owner h₂.target = .p1) :
    (F u₁ hP₁).choose h₁ hp₁ = (F u₂ hP₂).choose h₂ hp₂ := by
  subst hu
  exact (F u₁ hP₁).choose_congr (History.ext he) hp₁ hp₂

private theorem stepCounter_choose_eq {V E C : Type*} {A : Arena V E C}
    (σ : StepCounterStrategy A) {v₁ v₂ : V} (hv : v₁ = v₂)
    (hp₁ : A.owner v₁ = .p1) (hp₂ : A.owner v₂ = .p1) {s₁ s₂ : ℕ} (hs : s₁ = s₂) :
    σ.choose v₁ hp₁ s₁ = σ.choose v₂ hp₂ s₂ := by
  subst hv; subst hs; rfl

private theorem memory_choose_eq {V E C M : Type*} {A : Arena V E C}
    (σ : MemoryStrategy A M) {v₁ v₂ : V} (hv : v₁ = v₂)
    (hp₁ : A.owner v₁ = .p1) (hp₂ : A.owner v₂ = .p1) {m₁ m₂ : M} (hm : m₁ = m₂) :
    σ.choose v₁ hp₁ m₁ = σ.choose v₂ hp₂ m₂ := by
  subst hv; subst hm; rfl

private theorem play_take_take_eq {V E C : Type*} {A : Arena V E C} {v₀ : V}
    (ρ : Play A v₀) {k n : ℕ} (h : k ≤ n) :
    (ρ.take n).take k = ρ.take k := by
  refine History.ext ?_
  rw [History.edges_take, Play.edges_take, Play.edges_take, ωSequence.take_take,
    Nat.min_eq_right h]

private theorem historyConsistent_of_stepCounter_agree {V E C : Type*} {A : Arena V E C}
    {v₀ : V} {σ₁ σ₂ : StepCounterStrategy A} {k : ℕ}
    (hagree : ∀ v hp s, s < k → σ₁.choose v hp s = σ₂.choose v hp s)
    {h : History A v₀} (hlen : h.length ≤ k)
    (hc : (σ₁.toStrategy v₀).HistoryConsistent h) :
    (σ₂.toStrategy v₀).HistoryConsistent h := by
  rw [Strategy.historyConsistent_iff] at hc ⊢
  intro n hn hp
  have h1 := hc n hn hp
  rw [StepCounterStrategy.toStrategy_choose] at h1 ⊢
  have hlt : (h.take n).length < k := by
    rw [History.length_take]
    rw [History.length_eq] at hlen ⊢
    omega
  rw [h1, hagree _ hp _ hlt]

private theorem stepCounter_locally_not_worse_extending {V E C : Type*} {A : Arena V E C}
    (hfb : A.IsFinitelyBranching) {O : Set (ωSequence C)} (hmono : IsStepMonotonic O)
    {v₀ : V} (σ' : Strategy A v₀) (σ₀ : StepCounterStrategy A) (k₀ : ℕ)
    (hext : ∀ (h : History A v₀) (hp : A.owner h.target = .p1),
      h.length < k₀ → σ'.choose h hp = σ₀.choose h.target hp h.length) :
    ∃ σ : StepCounterStrategy A,
      (∀ v hp s, s < k₀ → σ.choose v hp s = σ₀.choose v hp s) ∧
      (∀ h : History A v₀, (σ.toStrategy v₀).HistoryConsistent h →
        ∃ h' : History A v₀, σ'.HistoryConsistent h' ∧ h'.length = h.length ∧
          h'.target = h.target ∧ PrefixPreorder O h'.cols h.cols) := by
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
        if s < k₀ then σ₀.choose v hp s
        else if hne : (S v s).Nonempty then
          let h₀ := Classical.choose (hS_min v s hne)
          have hmem : h₀ ∈ S v s := (Classical.choose_spec (hS_min v s hne)).1
          σ'.choose h₀ (by rw [hmem.2.2]; exact hp)
        else
          Classical.choose (A.nonblocking v)
      choose_valid := fun v hp s => by
        split_ifs with hlt hne
        · exact σ₀.choose_valid v hp s
        · let h₀ := Classical.choose (hS_min v s hne)
          have hmem : h₀ ∈ S v s := (Classical.choose_spec (hS_min v s hne)).1
          exact (σ'.choose_valid h₀ (by rw [hmem.2.2]; exact hp)).trans hmem.2.2
        · exact Classical.choose_spec (A.nonblocking v) }
  refine ⟨σ, fun v hp s hlt => by simp [σ, hlt], fun h hc => ?_⟩
  induction h using History.recSnoc with
  | hnil =>
    exact ⟨History.nil A v₀, σ'.historyConsistent_nil, rfl, rfl, prefixPreorder_refl O _⟩
  | hsnoc h e he ih =>
    rw [Strategy.historyConsistent_snoc_iff] at hc
    rcases ih hc.1 with ⟨h', hh'cons, hh'len, hh'tgt, hh'pre⟩
    by_cases hp : A.owner h.target = .p1
    · by_cases hlt : h.length < k₀
      · have he_eq : e = σ₀.choose h.target hp h.length := by
          have hstep := hc.2 hp
          rw [StepCounterStrategy.toStrategy_choose] at hstep
          simpa [σ, hlt] using hstep
        have he' : A.fromVertex e = h'.target := by rw [hh'tgt]; exact he
        have hp' : A.owner h'.target = .p1 := by rw [hh'tgt]; exact hp
        have hch' : σ'.choose h' hp' = e := by
          rw [hext h' hp' (by omega), he_eq]
          exact stepCounter_choose_eq σ₀ hh'tgt hp' hp hh'len
        refine ⟨h'.snoc e he', ?_, by simp [hh'len], by simp, ?_⟩
        · rw [Strategy.historyConsistent_snoc_iff]
          exact ⟨hh'cons, fun _ => hch'.symm⟩
        · rw [History.cols_snoc, History.cols_snoc]
          exact prefixPreorder_append_right hh'pre [A.col e]
      · have hne : (S h.target h.length).Nonempty := ⟨h', hh'cons, hh'len, hh'tgt⟩
        let h₀ := Classical.choose (hS_min h.target h.length hne)
        have h₀spec := Classical.choose_spec (hS_min h.target h.length hne)
        have h₀mem : h₀ ∈ S h.target h.length := h₀spec.1
        have h₀min : PrefixPreorder O h₀.cols h'.cols :=
          h₀spec.2 h' ⟨hh'cons, hh'len, hh'tgt⟩
        have he_eq : e = σ'.choose h₀ (by rw [h₀mem.2.2]; exact hp) := by
          have hstep := hc.2 hp
          rw [StepCounterStrategy.toStrategy_choose] at hstep
          simpa [σ, hlt, hne] using hstep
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

/-! ### Theorem `thm:Pi2StepCounter` (`main.tex:404-451`) -/

private structure StepStage {V E C : Type*} (A : Arena V E C)
    (O_seq : ℕ → Set (ωSequence C)) (O : Set (ωSequence C)) (v₀ : V) (m : ℕ) where
  bound : ℕ
  strat : StepCounterStrategy A
  inWin : ∀ h : History A v₀, (strat.toStrategy v₀).HistoryConsistent h →
    h.length ≤ bound → h.target ∈ A.WinningRegion O
  sat : ∀ j < m, ∀ h : History A v₀, (strat.toStrategy v₀).HistoryConsistent h →
    bound ≤ h.length → AlreadySatisfies (O_seq j) h.cols

private theorem piTwo_stepCounter_local {V E C : Type*} {A : Arena V E C}
    (hfb : A.IsFinitelyBranching) {O_seq : ℕ → Set (ωSequence C)} {O : Set (ωSequence C)}
    (hO : O = ⋂ m : ℕ, O_seq m) (hpi : IsPrefixIndependent O)
    (hopen : ∀ m : ℕ, IsOpen (O_seq m)) (hmono : ∀ m : ℕ, IsStepMonotonic (O_seq m))
    {v₀ : V} (hv₀ : v₀ ∈ A.WinningRegion O) :
    ∃ σ : StepCounterStrategy A, (σ.toStrategy v₀).IsWinning O := by
  classical
  let winAt : (u : V) → u ∈ A.WinningRegion O → Strategy A u :=
    fun u hu => Classical.choose ((Arena.mem_winningRegion_iff A O u).1 hu)
  have hwinAt : ∀ u hu, (winAt u hu).IsWinning O :=
    fun u hu => Classical.choose_spec ((Arena.mem_winningRegion_iff A O u).1 hu)
  let baseStrat : StepCounterStrategy A :=
    { choose := fun v _ _ => Classical.choose (A.nonblocking v)
      choose_valid := fun v _ _ => Classical.choose_spec (A.nonblocking v) }
  let stage0 : StepStage A O_seq O v₀ 0 :=
    { bound := 0
      strat := baseStrat
      inWin := fun h _ hlen => by
        rw [History.length_eq] at hlen
        have hnil : h.edges = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        have ht : h.target = v₀ := by simp [History.target_eq, hnil]
        rwa [ht]
      sat := fun j hj => absurd hj (Nat.not_lt_zero j) }
  have hnext : ∀ (m : ℕ) (st : StepStage A O_seq O v₀ m),
      ∃ st' : StepStage A O_seq O v₀ (m + 1),
        st.bound < st'.bound ∧
        ∀ v hp s, s < st.bound → st'.strat.choose v hp s = st.strat.choose v hp s := by
    intro m st
    let σ' : Strategy A v₀ :=
      { choose := fun h hp =>
          if h.length < st.bound then
            st.strat.choose h.target hp h.length
          else if hc : (st.strat.toStrategy v₀).HistoryConsistent (h.take st.bound) then
            have hu : (h.take st.bound).target ∈ A.WinningRegion O :=
              st.inWin (h.take st.bound) hc (by simp)
            (winAt (h.take st.bound).target hu).choose (h.drop st.bound) (by
              rw [History.target_drop]; exact hp)
          else
            Classical.choose (A.nonblocking h.target)
        choose_valid := fun h hp => by
          split_ifs with hlt hc
          · exact st.strat.choose_valid h.target hp h.length
          · have hu : (h.take st.bound).target ∈ A.WinningRegion O :=
              st.inWin (h.take st.bound) hc (by simp)
            exact ((winAt (h.take st.bound).target hu).choose_valid (h.drop st.bound) (by
              rw [History.target_drop]; exact hp)).trans (History.target_drop h st.bound)
          · exact Classical.choose_spec (A.nonblocking h.target) }
    have hσ'_win : σ'.IsWinning O := by
      rw [Strategy.isWinning_iff]
      intro ρ hρ
      have hpre_cons : (st.strat.toStrategy v₀).HistoryConsistent (ρ.take st.bound) := by
        rw [Strategy.historyConsistent_iff]
        intro n hn hp
        have hlt : n < st.bound := by
          have : (ρ.take st.bound).edges.length = st.bound := by simp
          omega
        have htk : (ρ.take st.bound).take n = ρ.take n := play_take_take_eq ρ hlt.le
        have hp' : A.owner (ρ.vertex n) = .p1 := by
          rwa [htk, Play.target_take] at hp
        have hstep := (Strategy.playConsistent_iff σ' ρ).1 hρ n hp'
        rw [StepCounterStrategy.toStrategy_choose]
        have hlen_n : (ρ.take n).length < st.bound := by simpa using hlt
        have hedge : (ρ.take st.bound).edges[n] = ρ.edges n := by
          simp only [Play.edges_take]
          exact ωSequence.take_get (a := ρ.edges) (n := st.bound) (m := n) (by simpa using hn)
        rw [hedge, hstep]
        dsimp only [σ']
        simp only [hlen_n, ↓reduceIte]
        have htgt : (ρ.take n).target = ((ρ.take st.bound).take n).target := by rw [htk]
        have hlen_eq : (ρ.take n).length = ((ρ.take st.bound).take n).length := by rw [htk]
        exact stepCounter_choose_eq st.strat htgt _ hp hlen_eq
      have hu : (ρ.take st.bound).target ∈ A.WinningRegion O :=
        st.inWin (ρ.take st.bound) hpre_cons (by simp)
      have hu_v : ρ.vertex st.bound ∈ A.WinningRegion O := by
        simpa [Play.target_take] using hu
      have hsuf_cons : (winAt (ρ.vertex st.bound) hu_v).PlayConsistent (ρ.drop st.bound) := by
        rw [Strategy.playConsistent_iff]
        intro n hp
        have hp' : A.owner (ρ.vertex (st.bound + n)) = .p1 := by
          simpa [Play.vertex_drop] using hp
        have hstep := (Strategy.playConsistent_iff σ' ρ).1 hρ (st.bound + n) hp'
        have hnotlt : ¬ (ρ.take (st.bound + n)).length < st.bound := by simp
        have htk_eq : (ρ.take (st.bound + n)).take st.bound = ρ.take st.bound :=
          play_take_take_eq ρ (Nat.le_add_right st.bound n)
        have hpre_cons' : (st.strat.toStrategy v₀).HistoryConsistent
            ((ρ.take (st.bound + n)).take st.bound) := by
          rwa [htk_eq]
        have hedge : (ρ.drop st.bound).edges n = ρ.edges (st.bound + n) := by
          simp [Play.edges_drop]
        rw [hedge, hstep]
        dsimp only [σ']
        simp only [hnotlt, ↓reduceIte, hpre_cons', ↓reduceDIte]
        have hu_eq : ((ρ.take (st.bound + n)).take st.bound).target = ρ.vertex st.bound := by
          rw [htk_eq, Play.target_take]
        have hed_eq : ((ρ.take (st.bound + n)).drop st.bound).edges =
            ((ρ.drop st.bound).take n).edges := by
          apply List.ext_getElem
          · simp [History.edges_drop, Play.edges_take]
          · intro i hi₁ hi₂
            simp only [History.edges_drop, Play.edges_take, List.length_drop,
              ωSequence.length_take] at hi₁ hi₂
            simp only [History.edges_drop, Play.edges_take]
            rw [List.getElem_drop,
              ωSequence.take_get (a := ρ.edges) (n := st.bound + n) (m := st.bound + i)
                (by simp; omega),
              ωSequence.take_get (a := (ρ.drop st.bound).edges) (n := n) (m := i)
                (by simp; omega)]
            simp [Play.edges_drop]
        exact strategy_family_choose_eq winAt hu_eq (st.inWin _ hpre_cons' (by simp)) hu_v hed_eq
          _ _
      have hsuf_in : (ρ.drop st.bound).col ∈ O :=
        (Strategy.isWinning_iff _ O).1 (hwinAt _ hu_v) (ρ.drop st.bound) hsuf_cons
      have hsplit : ρ.col = (ρ.take st.bound).cols ++ω (ρ.drop st.bound).col := by
        rw [Play.cols_take, Play.col_drop, ωSequence.append_take_drop]
      rw [hsplit]
      exact (isPrefixIndependent_iff O).1 hpi (ρ.take st.bound).cols (ρ.drop st.bound).col |>.2
        hsuf_in
    have hσ'_win_m : σ'.IsWinning (O_seq m) := by
      rw [Strategy.isWinning_iff]
      intro ρ hρ
      have hmem := (Strategy.isWinning_iff σ' O).1 hσ'_win ρ hρ
      rw [hO, Set.mem_iInter] at hmem
      exact hmem m
    obtain ⟨k', hk'⟩ := konig_open_winning hfb (hopen m) hσ'_win_m
    obtain ⟨τ, hτ_agree, hτ_dom⟩ := stepCounter_locally_not_worse_extending hfb (hmono m) σ'
      st.strat st.bound (fun h hp hlt => by simp [σ', hlt])
    let bound' : ℕ := max k' (st.bound + 1)
    refine ⟨{
      bound := bound'
      strat := τ
      inWin := fun h hc _ => by
        rcases hτ_dom h hc with ⟨h', hh'cons, _, hh'tgt, _⟩
        rw [← hh'tgt]
        exact target_mem_winningRegion_of_consistent hpi hσ'_win hh'cons
      sat := fun j hj h hc hlen => by
        by_cases hjm : j < m
        · have hle : st.bound ≤ h.length := by omega
          have hpre_hc : (τ.toStrategy v₀).HistoryConsistent (h.take st.bound) := by
            rw [Strategy.historyConsistent_iff] at hc ⊢
            intro n hn hp
            have hlt : n < st.bound := by
              rw [History.edges_take, List.length_take] at hn
              omega
            have htk : (h.take st.bound).take n = h.take n := by
              rw [History.take_take, Nat.min_eq_left hlt.le]
            have hn' : n < h.edges.length := by
              rw [History.length_eq] at hle
              omega
            have hp' : A.owner (h.take n).target = .p1 := by rwa [htk] at hp
            have h1 := hc n hn' hp'
            have hedge : (h.take st.bound).edges[n] = h.edges[n] := by
              simp only [History.edges_take, List.getElem_take]
            rw [hedge, h1]
            exact (τ.toStrategy v₀).choose_congr htk.symm hp' hp
          have hpre_st : (st.strat.toStrategy v₀).HistoryConsistent (h.take st.bound) :=
            historyConsistent_of_stepCounter_agree hτ_agree (by simp) hpre_hc
          have hsat_pre : AlreadySatisfies (O_seq j) (h.take st.bound).cols :=
            st.sat j hjm (h.take st.bound) hpre_st (by simp [hle])
          have hcols : h.cols = (h.take st.bound).cols ++ (h.drop st.bound).cols := by
            have h1 : (h.take st.bound).append (h.drop st.bound) = h :=
              History.ext (by simp [History.edges_append, History.edges_take, History.edges_drop])
            simpa [History.cols_append] using (congrArg History.cols h1).symm
          rw [hcols]
          exact alreadySatisfies_append hsat_pre _
        · have hj_eq : j = m := by omega
          subst hj_eq
          rcases hτ_dom h hc with ⟨h', hh'cons, hh'len, _, hh'pre⟩
          have hk'_le : k' ≤ h'.length := by
            have : k' ≤ bound' := le_max_left _ _
            omega
          exact alreadySatisfies_of_prefixPreorder (hk' h' hh'cons hk'_le) hh'pre
    }, ?_, hτ_agree⟩
    exact lt_of_lt_of_le (Nat.lt_succ_self st.bound) (le_max_right _ _)
  let stage : (m : ℕ) → StepStage A O_seq O v₀ m :=
    Nat.rec stage0 (fun m st => Classical.choose (hnext m st))
  have hstage_lt : ∀ m : ℕ, (stage m).bound < (stage (m + 1)).bound :=
    fun m => (Classical.choose_spec (hnext m (stage m))).1
  have hstage_agree_step : ∀ m v hp s, s < (stage m).bound →
      (stage (m + 1)).strat.choose v hp s = (stage m).strat.choose v hp s :=
    fun m => (Classical.choose_spec (hnext m (stage m))).2
  have hstage_mono : ∀ {m n : ℕ}, m ≤ n → (stage m).bound ≤ (stage n).bound := by
    intro m n hle
    induction hle with
    | refl => exact le_rfl
    | @step n hle ih => exact le_trans ih (le_of_lt (hstage_lt n))
  have hstage_agree : ∀ {m n : ℕ}, m ≤ n → ∀ v hp s, s < (stage m).bound →
      (stage n).strat.choose v hp s = (stage m).strat.choose v hp s := by
    intro m n hle
    induction hle with
    | refl => intro _ _ _ _; rfl
    | @step n hle ih =>
      intro v hp s hs
      rw [hstage_agree_step n v hp s (lt_of_lt_of_le hs (hstage_mono hle)), ih v hp s hs]
  have hbound_ge : ∀ m : ℕ, m ≤ (stage m).bound := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have := hstage_lt m
      omega
  let σ_lim : StepCounterStrategy A :=
    { choose := fun v hp s => (stage (s + 1)).strat.choose v hp s
      choose_valid := fun v hp s => (stage (s + 1)).strat.choose_valid v hp s }
  have hlim_agree : ∀ m v hp s, s < (stage m).bound →
      σ_lim.choose v hp s = (stage m).strat.choose v hp s := by
    intro m v hp s hs
    dsimp only [σ_lim]
    by_cases hle : s + 1 ≤ m
    · exact (hstage_agree hle v hp s (lt_of_lt_of_le (Nat.lt_succ_self s) (hbound_ge (s + 1)))).symm
    · exact hstage_agree (by omega) v hp s hs
  refine ⟨σ_lim, ?_⟩
  rw [Strategy.isWinning_iff]
  intro ρ hρ
  rw [hO, Set.mem_iInter]
  intro m
  let k := (stage (m + 1)).bound
  have htk_lim : (σ_lim.toStrategy v₀).HistoryConsistent (ρ.take k) :=
    ((σ_lim.toStrategy v₀).playConsistent_iff_forall_take ρ).1 hρ k
  have htk_st : ((stage (m + 1)).strat.toStrategy v₀).HistoryConsistent (ρ.take k) :=
    historyConsistent_of_stepCounter_agree (hlim_agree (m + 1)) (by simp [k]) htk_lim
  have hsat : AlreadySatisfies (O_seq m) (ρ.take k).cols :=
    (stage (m + 1)).sat m (Nat.lt_succ_self m) (ρ.take k) htk_st (by simp [k])
  have hsplit : ρ.col = (ρ.take k).cols ++ω ρ.col.drop k := by
    rw [Play.cols_take, ωSequence.append_take_drop]
  rw [hsplit]
  exact (alreadySatisfies_iff (O_seq m) _).1 hsat (ρ.col.drop k)

/-- **Theorem `thm:Pi2StepCounter`** (`main.tex:404-451`): for any prefix-independent `Π₂`
objective `O = ⋂ m, O_m` whose open constituents `O_m` are step-monotonic, step-counter strategies
suffice uniformly for `O` over every finitely branching arena. -/
theorem piTwo_stepCounter_suffices_uniformly {V E C : Type*} {A : Arena V E C}
    (hfb : A.IsFinitelyBranching) {O_seq : ℕ → Set (ωSequence C)} {O : Set (ωSequence C)}
    (hO : O = ⋂ m : ℕ, O_seq m) (hpi : IsPrefixIndependent O)
    (hopen : ∀ m : ℕ, IsOpen (O_seq m)) (hmono : ∀ m : ℕ, IsStepMonotonic (O_seq m)) :
    ∃ σ : StepCounterStrategy A, σ.IsUniformlyWinning O :=
  uniform_stepCounter_of_prefixIndependent hpi fun _ hv =>
    piTwo_stepCounter_local hfb hO hpi hopen hmono hv

/-! ### Corollary `cor:MPTPsup` (`main.tex:455-457, 744-767`) -/

/-- **Corollary `cor:MPTPsup` (`MPsupge`)** (`main.tex:455-457, 744-767`): step-counter strategies
suffice uniformly for `MPsupge` over every finitely branching arena. -/
theorem stepCounter_suffices_uniformly_mpSupGe {V E : Type*} {A : Arena V E ℚ}
    (hfb : A.IsFinitelyBranching) :
    ∃ σ : StepCounterStrategy A, σ.IsUniformlyWinning objMPsupGe := by
  let O_seq : ℕ → Set (ωSequence ℚ) := fun k =>
    objMPsupGeOpen ((Nat.unpair k).1 + 1) ((Nat.unpair k).2 + 1)
  have hO : objMPsupGe = ⋂ k : ℕ, O_seq k := by
    ext w
    rw [mem_objMPsupGe_iff, Set.mem_iInter]
    constructor
    · intro h k
      exact h ((Nat.unpair k).1 + 1) (Nat.succ_pos _) ((Nat.unpair k).2 + 1) (Nat.succ_pos _)
    · intro h m hm i hi
      have hk := h (Nat.pair (m - 1) (i - 1))
      dsimp only [O_seq] at hk
      rw [Nat.unpair_pair] at hk
      have hm_eq : m - 1 + 1 = m := by omega
      have hi_eq : i - 1 + 1 = i := by omega
      rwa [hm_eq, hi_eq] at hk
  exact piTwo_stepCounter_suffices_uniformly hfb hO isPrefixIndependent_objMPsupGe
    (fun k => isOpen_objMPsupGeOpen _ _)
    (fun k => isStepMonotonic_objMPsupGeOpen _ (Nat.succ_le_succ (Nat.zero_le _)))

/-- **Corollary `cor:MPTPsup` (`TPsupinf`)** (`main.tex:455-457, 744-767`): step-counter strategies
suffice uniformly for `TPsupinf` over every finitely branching arena. -/
theorem stepCounter_suffices_uniformly_tpSupInf {V E : Type*} {A : Arena V E ℚ}
    (hfb : A.IsFinitelyBranching) :
    ∃ σ : StepCounterStrategy A, σ.IsUniformlyWinning objTPsupInf := by
  let O_seq : ℕ → Set (ωSequence ℚ) := fun k =>
    objTPsupInfOpen ((Nat.unpair k).1 + 1) ((Nat.unpair k).2 + 1)
  have hO : objTPsupInf = ⋂ k : ℕ, O_seq k := by
    ext w
    rw [mem_objTPsupInf_iff, Set.mem_iInter]
    constructor
    · intro h k
      exact h ((Nat.unpair k).1 + 1) (Nat.succ_pos _) ((Nat.unpair k).2 + 1) (Nat.succ_pos _)
    · intro h m hm i hi
      have hk := h (Nat.pair (m - 1) (i - 1))
      dsimp only [O_seq] at hk
      rw [Nat.unpair_pair] at hk
      have hm_eq : m - 1 + 1 = m := by omega
      have hi_eq : i - 1 + 1 = i := by omega
      rwa [hm_eq, hi_eq] at hk
  exact piTwo_stepCounter_suffices_uniformly hfb hO isPrefixIndependent_objTPsupInf
    (fun k => isOpen_objTPsupInfOpen _ _)
    (fun k => isStepMonotonic_objTPsupInfOpen _ _)

/-! ### Example `example:nonQuantObj` and Remark `rem:example:nonQuantObj` (`main.tex:461-469`) -/

private def objSeeColourAfter {C : Type*} (c : C) (i : ℕ) : Set (ωSequence C) :=
  { w | ∃ j : ℕ, i ≤ j ∧ w j = c }

private theorem isOpen_objSeeColourAfter {C : Type*} (c : C) (i : ℕ) :
    IsOpen (objSeeColourAfter c i) := by
  rw [ωSequence.isOpen_iff]
  intro w hw
  rcases hw with ⟨j, hij, hjc⟩
  refine ⟨j + 1, fun u => ⟨j, hij, ?_⟩⟩
  rw [ωSequence.get_append_left (n := j) (x := w.take (j + 1)) (a := u) (by simp),
    ωSequence.take_get (a := w) (n := j + 1) (m := j) (by simp)]
  exact hjc

private theorem isStepMonotonic_objSeeColourAfter {C : Type*} (c : C) (i : ℕ) :
    IsStepMonotonic (objSeeColourAfter c i) := by
  rw [isStepMonotonic_iff]
  intro w₁ w₂ hlen
  have hsat : ∀ w : List C, (∃ j : ℕ, i ≤ j ∧ j < w.length ∧ w[j]? = some c) →
      AlreadySatisfies (objSeeColourAfter c i) w := by
    rintro w ⟨j, hij, hjw, hjc⟩
    rw [alreadySatisfies_iff]
    intro u
    refine ⟨j, hij, ?_⟩
    rw [ωSequence.get_append_left (n := j) (x := w) (a := u) hjw]
    rw [List.getElem?_eq_getElem hjw, Option.some.injEq] at hjc
    exact hjc
  by_cases h2 : ∃ j : ℕ, i ≤ j ∧ j < w₂.length ∧ w₂[j]? = some c
  · left
    rw [prefixPreorder_iff]
    intro u _
    exact (alreadySatisfies_iff _ _).1 (hsat w₂ h2) u
  · by_cases h1 : ∃ j : ℕ, i ≤ j ∧ j < w₁.length ∧ w₁[j]? = some c
    · right
      rw [prefixPreorder_iff]
      intro u _
      exact (alreadySatisfies_iff _ _).1 (hsat w₁ h1) u
    · left
      rw [prefixPreorder_iff]
      intro u hu
      rcases hu with ⟨j, hij, hjc⟩
      by_cases hjlt : j < w₁.length
      · exfalso
        apply h1
        refine ⟨j, hij, hjlt, ?_⟩
        rw [ωSequence.get_append_left (n := j) (x := w₁) (a := u) hjlt] at hjc
        rw [List.getElem?_eq_getElem hjlt, hjc]
      · have hjge : w₁.length ≤ j := Nat.le_of_not_lt hjlt
        rw [ωSequence.get_append_right' (xl := w₁) (xs := u) hjge] at hjc
        refine ⟨j, hij, ?_⟩
        rw [ωSequence.get_append_right' (xl := w₂) (xs := u) (by omega), ← hlen]
        exact hjc

/-- **Example `example:nonQuantObj`** (`main.tex:461-469`): for any countable set of colours `C`,
step-counter strategies suffice uniformly over finitely branching arenas for the objective
requiring that every colour in `C` is seen infinitely often. -/
theorem allColoursInfOften_stepCounter_suffices_uniformly {V E C : Type*} [Countable C]
    {A : Arena V E C} (hfb : A.IsFinitelyBranching) :
    ∃ σ : StepCounterStrategy A, σ.IsUniformlyWinning (objAllColoursInfOften C) := by
  by_cases hne : Nonempty C
  · obtain ⟨f, hf⟩ := exists_surjective_nat C
    let O_seq : ℕ → Set (ωSequence C) := fun k =>
      objSeeColourAfter (f (Nat.unpair k).1) (Nat.unpair k).2
    have hO : objAllColoursInfOften C = ⋂ k : ℕ, O_seq k := by
      ext w
      rw [mem_objAllColoursInfOften_iff, Set.mem_iInter]
      constructor
      · intro h k
        exact h (f (Nat.unpair k).1) (Nat.unpair k).2
      · intro h c i
        obtain ⟨n, rfl⟩ := hf c
        have hk := h (Nat.pair n i)
        dsimp only [O_seq] at hk
        rwa [Nat.unpair_pair] at hk
    have hpi : IsPrefixIndependent (objAllColoursInfOften C) := by
      rw [isPrefixIndependent_iff]
      intro w u
      rw [mem_objAllColoursInfOften_iff, mem_objAllColoursInfOften_iff]
      constructor
      · intro h c i
        rcases h c (w.length + i) with ⟨j, hij, hjc⟩
        refine ⟨j - w.length, by omega, ?_⟩
        rwa [ωSequence.get_append_right' (xl := w) (xs := u) (by omega)] at hjc
      · intro h c i
        rcases h c i with ⟨j, hij, hjc⟩
        refine ⟨w.length + j, by omega, ?_⟩
        rw [ωSequence.get_append_right' (xl := w) (xs := u) (Nat.le_add_right _ _)]
        simpa using hjc
    exact piTwo_stepCounter_suffices_uniformly hfb hO hpi
      (fun k => isOpen_objSeeColourAfter _ _)
      (fun k => isStepMonotonic_objSeeColourAfter _ _)
  · classical
    let σ : StepCounterStrategy A :=
      { choose := fun v _ _ => Classical.choose (A.nonblocking v)
        choose_valid := fun v _ _ => Classical.choose_spec (A.nonblocking v) }
    refine ⟨σ, ?_⟩
    rw [StepCounterStrategy.isUniformlyWinning_iff]
    intro v _
    rw [Strategy.isWinning_iff]
    intro ρ _
    rw [mem_objAllColoursInfOften_iff]
    intro c
    exact (hne ⟨c⟩).elim

/-! #### Tightness Counterexample 1: `fig:tightInfiniteBuchi-a` (`main.tex:774-775, 789-822`) -/

/-- Edges of the finitely branching 1-player arena `fig:tightInfiniteBuchi-a`. -/
inductive TightBuchiAEdge : Type
  | topRight (k : ℕ)
  | drop (k : ℕ)
  | botLeft (k : ℕ)
  | botUp
  deriving DecidableEq

/-- The finitely branching 1-player arena from `fig:tightInfiniteBuchi-a` (`main.tex:789-822`) with
vertices `Bool × ℕ` (`(false, k)` = top row `s_k`, `(true, k)` = bottom row `s'_k`) and colours
`ℕ`. -/
def tightBuchiAArena : Arena (Bool × ℕ) TightBuchiAEdge ℕ where
  owner _ := .p1
  fromVertex
    | .topRight k => (false, k)
    | .drop k => (false, k + 1)
    | .botLeft k => (true, k + 1)
    | .botUp => (true, 0)
  toVertex
    | .topRight k => (false, k + 1)
    | .drop k => (true, k + 1)
    | .botLeft k => (true, k)
    | .botUp => (false, 0)
  col
    | .topRight _ => 0
    | .drop k => k + 1
    | .botLeft _ => 0
    | .botUp => 0
  nonblocking
    | (false, k) => ⟨.topRight k, rfl⟩
    | (true, 0) => ⟨.botUp, rfl⟩
    | (true, k + 1) => ⟨.botLeft k, rfl⟩

/-- `tightBuchiAArena` is finitely branching (out-degree at most 2). -/
theorem tightBuchiAArena_isFinitelyBranching : tightBuchiAArena.IsFinitelyBranching := by
  rw [Arena.isFinitelyBranching_iff]
  rintro ⟨b, k⟩
  cases b with
  | false =>
    cases k with
    | zero =>
      refine (Set.finite_singleton (TightBuchiAEdge.topRight 0)).subset ?_
      intro e he
      rw [Arena.mem_outEdges] at he
      cases e with
      | topRight m =>
        have hm : m = 0 := by simpa [tightBuchiAArena] using he
        subst hm; rfl
      | drop _ | botLeft _ | botUp => simp [tightBuchiAArena] at he
    | succ k =>
      refine ((Set.finite_singleton (TightBuchiAEdge.topRight (k + 1))).union
        (Set.finite_singleton (TightBuchiAEdge.drop k))).subset ?_
      intro e he
      rw [Arena.mem_outEdges] at he
      cases e with
      | topRight m =>
        have hm : m = k + 1 := by simpa [tightBuchiAArena] using he
        subst hm; exact Or.inl rfl
      | drop m =>
        have hm : m = k := by simpa [tightBuchiAArena] using he
        subst hm; exact Or.inr rfl
      | botLeft _ | botUp => simp [tightBuchiAArena] at he
  | true =>
    cases k with
    | zero =>
      refine (Set.finite_singleton TightBuchiAEdge.botUp).subset ?_
      intro e he
      rw [Arena.mem_outEdges] at he
      cases e <;> simp [tightBuchiAArena] at he ⊢
    | succ k =>
      refine (Set.finite_singleton (TightBuchiAEdge.botLeft k)).subset ?_
      intro e he
      rw [Arena.mem_outEdges] at he
      cases e with
      | botLeft m =>
        have hm : m = k := by simpa [tightBuchiAArena] using he
        subst hm; rfl
      | topRight _ | drop _ | botUp => simp [tightBuchiAArena] at he

private theorem onePlayer_memStrategy_periodic {V E C M : Type*} {A : Arena V E C}
    (hone : ∀ v : V, A.owner v = .p1) {v₀ : V} (σ : MemoryStrategy A M)
    {ρ : Play A v₀} (hρ : (σ.toStrategy v₀).PlayConsistent ρ)
    {n₁ n₂ : ℕ} (hvert : ρ.vertex n₁ = ρ.vertex n₂)
    (hmem : σ.mem.eval (ρ.take n₁) = σ.mem.eval (ρ.take n₂)) :
    ∀ t : ℕ, ρ.vertex (n₁ + t) = ρ.vertex (n₂ + t) ∧
      σ.mem.eval (ρ.take (n₁ + t)) = σ.mem.eval (ρ.take (n₂ + t)) ∧
      ρ.edges (n₁ + t) = ρ.edges (n₂ + t) := by
  have hbase : ∀ t : ℕ, ρ.vertex (n₁ + t) = ρ.vertex (n₂ + t) ∧
      σ.mem.eval (ρ.take (n₁ + t)) = σ.mem.eval (ρ.take (n₂ + t)) := by
    intro t
    induction t with
    | zero => exact ⟨hvert, hmem⟩
    | succ t ih =>
      rcases ih with ⟨hv, hm⟩
      have he1 := (Strategy.playConsistent_iff _ _).1 hρ (n₁ + t) (hone _)
      have he2 := (Strategy.playConsistent_iff _ _).1 hρ (n₂ + t) (hone _)
      rw [MemoryStrategy.toStrategy_choose] at he1 he2
      have hv_tk : (ρ.take (n₁ + t)).target = (ρ.take (n₂ + t)).target := by
        simpa [Play.target_take] using hv
      have hedge : ρ.edges (n₁ + t) = ρ.edges (n₂ + t) := by
        rw [he1, he2]
        exact memory_choose_eq σ hv_tk _ _ hm
      have hv' : ρ.vertex (n₁ + (t + 1)) = ρ.vertex (n₂ + (t + 1)) := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, Play.vertex_succ, Play.vertex_succ, hedge]
      have hm' : σ.mem.eval (ρ.take (n₁ + (t + 1))) = σ.mem.eval (ρ.take (n₂ + (t + 1))) := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, Play.take_succ, Play.take_succ,
          MemoryStructure.eval_snoc, MemoryStructure.eval_snoc, hm, hedge]
      exact ⟨hv', hm'⟩
  intro t
  rcases hbase t with ⟨hv, hm⟩
  have he1 := (Strategy.playConsistent_iff _ _).1 hρ (n₁ + t) (hone _)
  have he2 := (Strategy.playConsistent_iff _ _).1 hρ (n₂ + t) (hone _)
  rw [MemoryStrategy.toStrategy_choose] at he1 he2
  have hv_tk : (ρ.take (n₁ + t)).target = (ρ.take (n₂ + t)).target := by
    simpa [Play.target_take] using hv
  refine ⟨hv, hm, ?_⟩
  rw [he1, he2]
  exact memory_choose_eq σ hv_tk _ _ hm

/-- **Remark `rem:example:nonQuantObj` (part 1)** (`main.tex:774-775`, `fig:tightInfiniteBuchi-a`):
in the finitely branching arena `tightBuchiAArena` with countably infinite colour set `ℕ`,
Player 1 wins `objAllColoursInfOften ℕ` from `(false, 0)`, yet no finite-memory strategy wins. -/
theorem allColoursInfOften_finMem_insufficient :
    (false, 0) ∈ tightBuchiAArena.WinningRegion (objAllColoursInfOften ℕ) ∧
    ∀ (M : Type*) [Finite M] (σ : MemoryStrategy tightBuchiAArena M),
      ¬ (σ.toStrategy (false, 0)).IsWinning (objAllColoursInfOften ℕ) := by
  constructor
  · rw [Arena.mem_winningRegion_iff]
    let σ : Strategy tightBuchiAArena (false, 0) :=
      { choose := fun h _ =>
          match h.target with
          | (false, 0) => .topRight 0
          | (false, k + 1) =>
            if k = (Nat.unpair (h.edges.count .botUp)).1 then .drop k else .topRight (k + 1)
          | (true, 0) => .botUp
          | (true, k + 1) => .botLeft k
        choose_valid := fun h _ => by
          cases ht : h.target with
          | mk b k =>
            cases b with
            | false =>
              cases k with
              | zero => rfl
              | succ k =>
                dsimp only
                split_ifs <;> rfl
            | true =>
              cases k with
              | zero => rfl
              | succ k => rfl }
    refine ⟨σ, ?_⟩
    rw [Strategy.isWinning_iff]
    intro ρ hρ
    have hstep_all : ∀ n : ℕ, ρ.edges n = σ.choose (ρ.take n) rfl :=
      fun n => (Strategy.playConsistent_iff σ ρ).1 hρ n rfl
    have hround : ∀ r : ℕ, ∀ n : ℕ,
        ρ.vertex n = (false, 0) → (ρ.take n).edges.count .botUp = r →
        let target := (Nat.unpair r).1
        ρ.vertex (n + 2 * (target + 1) + 2) = (false, 0) ∧
        (ρ.take (n + 2 * (target + 1) + 2)).edges.count .botUp = r + 1 ∧
        ρ.col (n + target + 1) = target + 1 ∧
        ρ.col n = 0 := by
      intro r n hvn hcnt
      dsimp only
      set t := (Nat.unpair r).1
      have htop : ∀ j ≤ t + 1, ρ.vertex (n + j) = (false, j) ∧
          (ρ.take (n + j)).edges.count .botUp = r ∧
          (j = 0 → ρ.col n = 0) := by
        intro j hj
        induction j with
        | zero =>
          refine ⟨by simpa using hvn, by simpa using hcnt, ?_⟩
          intro _
          have he := hstep_all n
          have htgt : (ρ.take n).target = (false, 0) := by simpa [Play.target_take] using hvn
          have hedge : ρ.edges n = .topRight 0 := by
            dsimp only [σ] at he
            rw [htgt] at he
            exact he
          rw [Play.col_apply, hedge]; rfl
        | succ j ih =>
          rcases ih (by omega) with ⟨hvj, hcj, _⟩
          have he := hstep_all (n + j)
          have htgt : (ρ.take (n + j)).target = (false, j) := by
            simpa [Play.target_take] using hvj
          have hedge : ρ.edges (n + j) = .topRight j := by
            dsimp only [σ] at he
            rw [htgt] at he
            cases j with
            | zero => exact he
            | succ j' =>
              have hne : j' ≠ t := by omega
              rw [hcj] at he
              simpa [t, hne] using he
          refine ⟨?_, ?_, fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩
          · rw [← Nat.add_assoc, Play.vertex_succ, hedge]; rfl
          · rw [← Nat.add_assoc, Play.take_succ, History.edges_snoc, List.count_append, hcj,
              hedge]
            simp
      rcases htop (t + 1) le_rfl with ⟨hv_top, hc_top, _⟩
      have hcol0 : ρ.col n = 0 := (htop 0 (Nat.zero_le _)).2.2 rfl
      have hdrop_edge : ρ.edges (n + (t + 1)) = .drop t := by
        have he := hstep_all (n + (t + 1))
        have htgt : (ρ.take (n + (t + 1))).target = (false, t + 1) := by
          simpa [Play.target_take] using hv_top
        dsimp only [σ] at he
        rw [htgt, hc_top] at he
        simpa [t] using he
      have hcol_drop : ρ.col (n + t + 1) = t + 1 := by
        have : n + t + 1 = n + (t + 1) := by omega
        rw [this, Play.col_apply, hdrop_edge]; rfl
      have hv_after_drop : ρ.vertex (n + t + 2) = (true, t + 1) := by
        have : n + t + 2 = n + (t + 1) + 1 := by omega
        rw [this, Play.vertex_succ, hdrop_edge]; rfl
      have hc_after_drop : (ρ.take (n + t + 2)).edges.count .botUp = r := by
        have : n + t + 2 = n + (t + 1) + 1 := by omega
        rw [this, Play.take_succ, History.edges_snoc, List.count_append, hc_top, hdrop_edge]
        simp
      have hbot : ∀ j ≤ t + 1, ρ.vertex (n + t + 2 + j) = (true, t + 1 - j) ∧
          (ρ.take (n + t + 2 + j)).edges.count .botUp = r := by
        intro j hj
        induction j with
        | zero => exact ⟨by simpa using hv_after_drop, by simpa using hc_after_drop⟩
        | succ j ih =>
          rcases ih (by omega) with ⟨hvj, hcj⟩
          have hpos : ∃ m, t + 1 - j = m + 1 := ⟨t - j, by omega⟩
          rcases hpos with ⟨m, hm⟩
          have he := hstep_all (n + t + 2 + j)
          have htgt : (ρ.take (n + t + 2 + j)).target = (true, m + 1) := by
            rw [Play.target_take, hvj, hm]
          have hedge : ρ.edges (n + t + 2 + j) = .botLeft m := by
            dsimp only [σ] at he
            rw [htgt] at he
            exact he
          refine ⟨?_, ?_⟩
          · rw [← Nat.add_assoc, Play.vertex_succ, hedge]
            change (true, m) = (true, t + 1 - (j + 1))
            congr 1; omega
          · rw [← Nat.add_assoc, Play.take_succ, History.edges_snoc, List.count_append, hcj,
              hedge]
            simp
      rcases hbot (t + 1) le_rfl with ⟨hv_b0, hc_b0⟩
      have hup_idx : n + t + 2 + (t + 1) = n + 2 * (t + 1) + 1 := by omega
      have hv_b0' : ρ.vertex (n + 2 * (t + 1) + 1) = (true, 0) := by
        have : t + 1 - (t + 1) = 0 := Nat.sub_self _
        rw [← hup_idx, hv_b0, this]
      have hc_b0' : (ρ.take (n + 2 * (t + 1) + 1)).edges.count .botUp = r := by
        rwa [← hup_idx]
      have hup_edge : ρ.edges (n + 2 * (t + 1) + 1) = .botUp := by
        have he := hstep_all (n + 2 * (t + 1) + 1)
        have htgt : (ρ.take (n + 2 * (t + 1) + 1)).target = (true, 0) := by
          simpa [Play.target_take] using hv_b0'
        dsimp only [σ] at he
        rw [htgt] at he
        exact he
      have hnext_v : ρ.vertex (n + 2 * (t + 1) + 2) = (false, 0) := by
        have : n + 2 * (t + 1) + 2 = (n + 2 * (t + 1) + 1) + 1 := by omega
        rw [this, Play.vertex_succ, hup_edge]; rfl
      have hnext_c : (ρ.take (n + 2 * (t + 1) + 2)).edges.count .botUp = r + 1 := by
        have : n + 2 * (t + 1) + 2 = (n + 2 * (t + 1) + 1) + 1 := by omega
        rw [this, Play.take_succ, History.edges_snoc, List.count_append, hc_b0', hup_edge]
        simp
      exact ⟨hnext_v, hnext_c, hcol_drop, hcol0⟩
    let T : ℕ → ℕ := Nat.rec 0 (fun r tr => tr + 2 * ((Nat.unpair r).1 + 1) + 2)
    have hT_ge : ∀ r : ℕ, r ≤ T r := by
      intro r
      induction r with
      | zero => exact le_rfl
      | succ r ih =>
        change r + 1 ≤ T r + 2 * ((Nat.unpair r).1 + 1) + 2
        omega
    have hT_inv : ∀ r : ℕ, ρ.vertex (T r) = (false, 0) ∧
        (ρ.take (T r)).edges.count .botUp = r := by
      intro r
      induction r with
      | zero =>
        refine ⟨by simp [T], ?_⟩
        simp [T, Play.edges_take]
      | succ r ih =>
        have hr := hround r (T r) ih.1 ih.2
        exact ⟨hr.1, hr.2.1⟩
    rw [mem_objAllColoursInfOften_iff]
    intro c i
    cases c with
    | zero =>
      refine ⟨T i, hT_ge i, ?_⟩
      exact (hround i (T i) (hT_inv i).1 (hT_inv i).2).2.2.2
    | succ c =>
      let r := Nat.pair c i
      have hr_ge : i ≤ r := Nat.right_le_pair c i
      have hTr_ge : i ≤ T r := le_trans hr_ge (hT_ge r)
      have hfst : (Nat.unpair r).1 = c := by simp [r, Nat.unpair_pair]
      have hr := hround r (T r) (hT_inv r).1 (hT_inv r).2
      refine ⟨T r + c + 1, by omega, ?_⟩
      simpa [hfst] using hr.2.2.1
  · intro M _ σ hwin
    obtain ⟨ρ, hρ_cons, _⟩ := (σ.toStrategy (false, 0)).exists_play_extending
      (Strategy.historyConsistent_nil _)
    have hρ_in : ρ.col ∈ objAllColoursInfOften ℕ :=
      (Strategy.isWinning_iff _ _).1 hwin ρ hρ_cons
    rw [mem_objAllColoursInfOften_iff] at hρ_in
    have hinf_zero : { n : ℕ | ρ.vertex n = (false, 0) }.Infinite := by
      by_contra hfin
      rw [Set.not_infinite] at hfin
      obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, ρ.vertex n ≠ (false, 0) := by
        by_cases hne : { n : ℕ | ρ.vertex n = (false, 0) }.Nonempty
        · refine ⟨hfin.toFinset.max' (hfin.toFinset_nonempty.2 hne) + 1, fun n hn h0 => ?_⟩
          have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.2 h0
          have hle := Finset.le_max' _ n hmem
          omega
        · exact ⟨0, fun n _ h0 => hne ⟨n, h0⟩⟩
      have hno_true : ∀ n ≥ N, (ρ.vertex n).1 = false := by
        intro n hn
        by_contra htf
        have htrue : (ρ.vertex n).1 = true := by
          cases h : (ρ.vertex n).1 <;> simp_all
        have hreach : ∀ k : ℕ, ∀ m ≥ N, ρ.vertex m = (true, k) → False := by
          intro k
          induction k with
          | zero =>
            intro m hm hvm
            have hfv : tightBuchiAArena.fromVertex (ρ.edges m) = (true, 0) := by
              rw [ρ.fromVertex_edges, hvm]
            have hed : ρ.edges m = .botUp := by
              cases he : ρ.edges m <;> simp [tightBuchiAArena, he] at hfv
              rfl
            have hv1 : ρ.vertex (m + 1) = (false, 0) := by
              rw [Play.vertex_succ, hed]; rfl
            exact hN (m + 1) (by omega) hv1
          | succ k ih =>
            intro m hm hvm
            have hfv : tightBuchiAArena.fromVertex (ρ.edges m) = (true, k + 1) := by
              rw [ρ.fromVertex_edges, hvm]
            have hed : ρ.edges m = .botLeft k := by
              cases he : ρ.edges m with
              | botLeft j =>
                have hj : j = k := by simpa [tightBuchiAArena, he] using hfv
                subst hj; rfl
              | topRight _ | drop _ | botUp => simp [tightBuchiAArena, he] at hfv
            have hv1 : ρ.vertex (m + 1) = (true, k) := by
              rw [Play.vertex_succ, hed]; rfl
            exact ih (m + 1) (by omega) hv1
        exact hreach (ρ.vertex n).2 n hn (Prod.ext htrue rfl)
      rcases hρ_in 1 N with ⟨j, hNj, hj1⟩
      have hfv1 : (tightBuchiAArena.fromVertex (ρ.edges j)).1 = false := by
        rw [ρ.fromVertex_edges]; exact hno_true j hNj
      have htv1 : (tightBuchiAArena.toVertex (ρ.edges j)).1 = false := by
        have : ρ.vertex (j + 1) = tightBuchiAArena.toVertex (ρ.edges j) := Play.vertex_succ ρ j
        rw [← this]; exact hno_true (j + 1) (by omega)
      cases he : ρ.edges j with
      | topRight k =>
        rw [Play.col_apply, he] at hj1
        simp [tightBuchiAArena] at hj1
      | drop k =>
        simp [he, tightBuchiAArena] at htv1
      | botLeft k =>
        simp [he, tightBuchiAArena] at hfv1
      | botUp =>
        simp [he, tightBuchiAArena] at hfv1
    obtain ⟨m, t, ht_inf, ht_sub, ht_eq⟩ := infinite_pigeonhole_principle
      (fun n => σ.mem.eval (ρ.take n)) hinf_zero
    obtain ⟨n₁, hn₁⟩ := ht_inf.nonempty
    obtain ⟨n₂, hn₂⟩ := (ht_inf.sdiff (Set.finite_singleton n₁)).nonempty
    have hne' : n₂ ≠ n₁ := fun h => hn₂.2 (Set.mem_singleton_iff.2 h)
    have hv1 : ρ.vertex n₁ = (false, 0) := ht_sub hn₁
    have hv2 : ρ.vertex n₂ = (false, 0) := ht_sub hn₂.1
    have hm1 : σ.mem.eval (ρ.take n₁) = m := ht_eq n₁ hn₁
    have hm2 : σ.mem.eval (ρ.take n₂) = m := ht_eq n₂ hn₂.1
    have hex_pair : ∃ a b : ℕ, a < b ∧ ρ.vertex a = ρ.vertex b ∧
        σ.mem.eval (ρ.take a) = σ.mem.eval (ρ.take b) := by
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · exact ⟨n₂, n₁, hlt, hv2.trans hv1.symm, hm2.trans hm1.symm⟩
      · exact ⟨n₁, n₂, hlt, hv1.trans hv2.symm, hm1.trans hm2.symm⟩
    rcases hex_pair with ⟨a, b, hab, hvab, hmab⟩
    have hper := onePlayer_memStrategy_periodic (fun _ => rfl) σ hρ_cons hvab hmab
    have hcol_bdd : ∀ j : ℕ, ∃ k < b, ρ.col j = ρ.col k := by
      intro j
      by_cases hjb : j < b
      · exact ⟨j, hjb, rfl⟩
      · have hja : a ≤ j := by omega
        let p := b - a
        have hp_pos : 0 < p := by omega
        let q := (j - a) / p
        let r := (j - a) % p
        have hr_lt : r < p := Nat.mod_lt _ hp_pos
        have hdecomp : j = a + q * p + r := by
          have hdiv := Nat.div_add_mod (j - a) p
          have : q * p + r = j - a := by simpa [q, r, Nat.mul_comm] using hdiv
          omega
        have hshift : ∀ q' : ℕ, ρ.edges (a + q' * p + r) = ρ.edges (a + r) := by
          intro q'
          induction q' with
          | zero => simp
          | succ q' ih =>
            have hstep_eq : a + (q' + 1) * p + r = b + (q' * p + r) := by
              have : (q' + 1) * p = q' * p + p := Nat.succ_mul q' p
              omega
            rw [hstep_eq, ← (hper (q' * p + r)).2.2, ← Nat.add_assoc, ih]
        refine ⟨a + r, by omega, ?_⟩
        rw [Play.col_apply, Play.col_apply, hdecomp, hshift q]
    let Mmax : ℕ := (Finset.range b).sup ρ.col
    rcases hρ_in (Mmax + 1) 0 with ⟨j, _, hj⟩
    rcases hcol_bdd j with ⟨k, hkb, hk⟩
    have hle : ρ.col k ≤ Mmax := Finset.le_sup (f := ρ.col) (Finset.mem_range.2 hkb)
    omega

/-! #### Tightness Counterexample 2: `fig:tightInfiniteBuchi-b` (`main.tex:777-781, 828-842`) -/

/-- Vertices of the infinitely branching 2-colour arena `fig:tightInfiniteBuchi-b`. -/
inductive TightBuchiBV : Type
  | u
  | v
  | mid (rem : ℕ)
  deriving DecidableEq

/-- Edges of the infinitely branching 2-colour arena `fig:tightInfiniteBuchi-b`. -/
inductive TightBuchiBEdge : Type
  | uTo (k : ℕ)
  | midStep (rem : ℕ)
  | vLoop
  | vBack
  deriving DecidableEq

/-- The infinitely branching arena from `fig:tightInfiniteBuchi-b` (`main.tex:828-842`) with
2 colours (`false` = `c₁`, `true` = `c₂`). From `u`, Player 2 can choose any positive length
path of `c₁`-edges to `v`; at `v`, Player 1 chooses either a `c₂`-self-loop or a `c₁`-edge back
to `u`. -/
def tightBuchiBArena : Arena TightBuchiBV TightBuchiBEdge Bool where
  owner
    | .v => .p1
    | _ => .p2
  fromVertex
    | .uTo _ => .u
    | .midStep r => .mid r
    | .vLoop => .v
    | .vBack => .v
  toVertex
    | .uTo 0 => .v
    | .uTo (k + 1) => .mid k
    | .midStep 0 => .v
    | .midStep (r + 1) => .mid r
    | .vLoop => .v
    | .vBack => .u
  col
    | .vLoop => true
    | _ => false
  nonblocking
    | .u => ⟨.uTo 0, rfl⟩
    | .v => ⟨.vLoop, rfl⟩
    | .mid r => ⟨.midStep r, rfl⟩

/-- **Remark `rem:example:nonQuantObj` (part 2)** (`main.tex:777-781`, `fig:tightInfiniteBuchi-b`):
in the infinitely branching 2-colour arena `tightBuchiBArena`, Player 1 wins
`objAllColoursInfOften Bool` from `.u`, yet no step-counter strategy wins. -/
theorem allColoursInfOften_stepCounter_insufficient_infBranching :
    TightBuchiBV.u ∈ tightBuchiBArena.WinningRegion (objAllColoursInfOften Bool) ∧
    ∀ σ : StepCounterStrategy tightBuchiBArena,
      ¬ (σ.toStrategy .u).IsWinning (objAllColoursInfOften Bool) := by
  have hown_v : ∀ w : TightBuchiBV, tightBuchiBArena.owner w = .p1 → w = .v := by
    intro w hp
    cases w <;> simp [tightBuchiBArena] at hp ⊢
  constructor
  · rw [Arena.mem_winningRegion_iff]
    let σ : Strategy tightBuchiBArena .u :=
      { choose := fun h _ =>
          if h.edges.getLast? = some .vLoop then .vBack else .vLoop
        choose_valid := fun h hp => by
          have hv : h.target = .v := hown_v h.target hp
          rw [hv]
          split_ifs <;> rfl }
    refine ⟨σ, ?_⟩
    rw [Strategy.isWinning_iff]
    intro ρ hρ
    rw [mem_objAllColoursInfOften_iff]
    intro c i
    cases c with
    | false =>
      by_cases hloop : ρ.edges i = .vLoop
      · have hv1 : ρ.vertex (i + 1) = .v := by
          rw [Play.vertex_succ, hloop]; rfl
        have hlast : (ρ.take (i + 1)).edges.getLast? = some .vLoop := by
          rw [Play.edges_take, ωSequence.take_succ', List.getLast?_append_of_ne_nil _ (by simp)]
          simp [hloop]
        have hp1 : tightBuchiBArena.owner (ρ.vertex (i + 1)) = .p1 := by
          rw [hv1]; rfl
        have he1 := (Strategy.playConsistent_iff σ ρ).1 hρ (i + 1) hp1
        have hback : ρ.edges (i + 1) = .vBack := by
          dsimp only [σ] at he1
          rw [hlast] at he1
          simpa using he1
        refine ⟨i + 1, Nat.le_succ i, ?_⟩
        rw [Play.col_apply, hback]; rfl
      · refine ⟨i, le_rfl, ?_⟩
        rw [Play.col_apply]
        cases he : ρ.edges i with
        | vLoop => exact (hloop he).elim
        | uTo _ | midStep _ | vBack => rfl
    | true =>
      have hreach_v_notLoop : ∀ (m : ℕ), ρ.vertex m ≠ .v →
          ∃ j > m, ρ.vertex j = .v ∧ (ρ.take j).edges.getLast? ≠ some .vLoop := by
        intro m hne
        have hmid_to_v : ∀ r n, ρ.vertex n = .mid r →
            ∃ j > n, ρ.vertex j = .v ∧ (ρ.take j).edges.getLast? ≠ some .vLoop := by
          intro r
          induction r with
          | zero =>
            intro n hvn
            have hfv : tightBuchiBArena.fromVertex (ρ.edges n) = .mid 0 := by
              rw [ρ.fromVertex_edges, hvn]
            have hed : ρ.edges n = .midStep 0 := by
              cases he : ρ.edges n with
              | midStep j =>
                have hj : j = 0 := by simpa [tightBuchiBArena, he] using hfv
                subst hj; rfl
              | uTo _ | vLoop | vBack => simp [tightBuchiBArena, he] at hfv
            refine ⟨n + 1, Nat.lt_succ_self n, ?_, ?_⟩
            · rw [Play.vertex_succ, hed]; rfl
            · rw [Play.edges_take, ωSequence.take_succ',
                List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, hed]
              simp
          | succ r ih =>
            intro n hvn
            have hfv : tightBuchiBArena.fromVertex (ρ.edges n) = .mid (r + 1) := by
              rw [ρ.fromVertex_edges, hvn]
            have hed : ρ.edges n = .midStep (r + 1) := by
              cases he : ρ.edges n with
              | midStep j =>
                have hj : j = r + 1 := by simpa [tightBuchiBArena, he] using hfv
                subst hj; rfl
              | uTo _ | vLoop | vBack => simp [tightBuchiBArena, he] at hfv
            have hv1 : ρ.vertex (n + 1) = .mid r := by
              rw [Play.vertex_succ, hed]; rfl
            rcases ih (n + 1) hv1 with ⟨j, hjt, hjv, hjl⟩
            exact ⟨j, by omega, hjv, hjl⟩
        cases hvm : ρ.vertex m with
        | v => exact absurd hvm hne
        | mid r => exact hmid_to_v r m hvm
        | u =>
          have hfv : tightBuchiBArena.fromVertex (ρ.edges m) = .u := by
            rw [ρ.fromVertex_edges, hvm]
          cases he : ρ.edges m with
          | midStep _ | vLoop | vBack => simp [tightBuchiBArena, he] at hfv
          | uTo k =>
            cases k with
            | zero =>
              refine ⟨m + 1, Nat.lt_succ_self m, ?_, ?_⟩
              · rw [Play.vertex_succ, he]; rfl
              · rw [Play.edges_take, ωSequence.take_succ',
                  List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton, he]
                simp
            | succ k =>
              have hv1 : ρ.vertex (m + 1) = .mid k := by
                rw [Play.vertex_succ, he]; rfl
              rcases hmid_to_v k (m + 1) hv1 with ⟨j, hjt, hjv, hjl⟩
              exact ⟨j, by omega, hjv, hjl⟩
      by_cases hvi : ρ.vertex i = .v
      · have hpi : tightBuchiBArena.owner (ρ.vertex i) = .p1 := by rw [hvi]; rfl
        by_cases hlast : (ρ.take i).edges.getLast? = some .vLoop
        · have he := (Strategy.playConsistent_iff σ ρ).1 hρ i hpi
          have hback : ρ.edges i = .vBack := by
            dsimp only [σ] at he; rw [hlast] at he; simpa using he
          have hv1 : ρ.vertex (i + 1) = .u := by rw [Play.vertex_succ, hback]; rfl
          rcases hreach_v_notLoop (i + 1) (by rw [hv1]; decide) with ⟨j, hjt, hjv, hjl⟩
          have hpj : tightBuchiBArena.owner (ρ.vertex j) = .p1 := by rw [hjv]; rfl
          have hej := (Strategy.playConsistent_iff σ ρ).1 hρ j hpj
          have hloop : ρ.edges j = .vLoop := by
            dsimp only [σ] at hej; simp only [hjl, ↓reduceIte] at hej; exact hej
          refine ⟨j, by omega, ?_⟩
          rw [Play.col_apply, hloop]; rfl
        · have he := (Strategy.playConsistent_iff σ ρ).1 hρ i hpi
          have hloop : ρ.edges i = .vLoop := by
            dsimp only [σ] at he; simp only [hlast, ↓reduceIte] at he; exact he
          refine ⟨i, le_rfl, ?_⟩
          rw [Play.col_apply, hloop]; rfl
      · rcases hreach_v_notLoop i hvi with ⟨j, hjt, hjv, hjl⟩
        have hpj : tightBuchiBArena.owner (ρ.vertex j) = .p1 := by rw [hjv]; rfl
        have hej := (Strategy.playConsistent_iff σ ρ).1 hρ j hpj
        have hloop : ρ.edges j = .vLoop := by
          dsimp only [σ] at hej; simp only [hjl, ↓reduceIte] at hej; exact hej
        refine ⟨j, by omega, ?_⟩
        rw [Play.col_apply, hloop]; rfl
  · intro σ hwin
    have hch_cases : ∀ s : ℕ, σ.choose .v rfl s = .vLoop ∨ σ.choose .v rfl s = .vBack := by
      intro s
      have hv := σ.choose_valid .v rfl s
      cases he : σ.choose .v rfl s <;> simp [tightBuchiBArena, he] at hv ⊢
    by_cases hinf : ∀ N : ℕ, ∃ s ≥ N, σ.choose .v rfl s = .vBack
    · classical
      let nextStep : ℕ × TightBuchiBV → ℕ × TightBuchiBV := fun ns =>
        match ns.2 with
        | .u =>
          let s := Classical.choose (hinf (ns.1 + 1))
          (ns.1 + 1, tightBuchiBArena.toVertex (.uTo (s - ns.1 - 1)))
        | .mid r => (ns.1 + 1, tightBuchiBArena.toVertex (.midStep r))
        | .v => (ns.1 + 1, tightBuchiBArena.toVertex (σ.choose .v rfl ns.1))
      let edgeAt : ℕ × TightBuchiBV → TightBuchiBEdge := fun ns =>
        match ns.2 with
        | .u =>
          let s := Classical.choose (hinf (ns.1 + 1))
          .uTo (s - ns.1 - 1)
        | .mid r => .midStep r
        | .v => σ.choose .v rfl ns.1
      let state : ℕ → ℕ × TightBuchiBV := Nat.rec (0, .u) (fun _ st => nextStep st)
      have hstate_fst : ∀ n : ℕ, (state n).1 = n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          change (nextStep (state n)).1 = n + 1
          cases h2 : (state n).2 <;> simp [nextStep, h2, ih]
      have hfrom : ∀ n : ℕ, tightBuchiBArena.fromVertex (edgeAt (state n)) = (state n).2 := by
        intro n
        cases h2 : (state n).2 with
        | u => simp [edgeAt, h2, tightBuchiBArena]
        | mid r => simp [edgeAt, h2, tightBuchiBArena]
        | v =>
          simp only [edgeAt, h2]
          exact σ.choose_valid .v rfl (state n).1
      have hto : ∀ n : ℕ, tightBuchiBArena.toVertex (edgeAt (state n)) = (state (n + 1)).2 := by
        intro n
        change tightBuchiBArena.toVertex (edgeAt (state n)) = (nextStep (state n)).2
        cases h2 : (state n).2 <;> simp [edgeAt, nextStep, h2]
      let ρ : Play tightBuchiBArena .u :=
        { edges := ωSequence.mk (fun n => edgeAt (state n))
          valid_zero := hfrom 0
          valid_step := fun n => (hfrom (n + 1)).trans (hto n).symm }
      have hρ_vert : ∀ n : ℕ, ρ.vertex n = (state n).2 := by
        intro n
        induction n with
        | zero => rw [Play.vertex_zero]; rfl
        | succ n _ => rw [Play.vertex_succ]; exact hto n
      have hρ_cons : (σ.toStrategy .u).PlayConsistent ρ := by
        rw [Strategy.playConsistent_iff]
        intro n hp
        have hv : ρ.vertex n = .v := hown_v (ρ.vertex n) hp
        have hs2 : (state n).2 = .v := (hρ_vert n).symm.trans hv
        rw [StepCounterStrategy.toStrategy_choose]
        change edgeAt (state n) = σ.choose (ρ.take n).target _ (ρ.take n).length
        simp only [edgeAt, hs2, hstate_fst]
        exact stepCounter_choose_eq σ (by rw [Play.target_take, hv]) rfl _ (by simp)
      have hinv : ∀ n : ℕ,
          ((state n).2 = .v → σ.choose .v rfl n = .vBack) ∧
          (∀ r, (state n).2 = .mid r → σ.choose .v rfl (n + r + 1) = .vBack) := by
        intro n
        induction n with
        | zero =>
          constructor
          · intro h; cases h
          · intro _ h; cases h
        | succ n ih =>
          change ((nextStep (state n)).2 = .v → _) ∧ (∀ r, (nextStep (state n)).2 = .mid r → _)
          cases h2 : (state n).2 with
          | u =>
            set s := Classical.choose (hinf ((state n).1 + 1))
            have hs_ge : (state n).1 + 1 ≤ s := (Classical.choose_spec (hinf ((state n).1 + 1))).1
            have hs_bk : σ.choose .v rfl s = .vBack :=
              (Classical.choose_spec (hinf ((state n).1 + 1))).2
            have hs1 : (state n).1 = n := hstate_fst n
            cases hd : s - (state n).1 - 1 with
            | zero =>
              have hs_eq : s = n + 1 := by omega
              simp [nextStep, h2, s, hd, tightBuchiBArena, ← hs_eq, hs_bk]
            | succ r₀ =>
              have hs_eq : n + 1 + r₀ + 1 = s := by omega
              constructor
              · intro h; simp [nextStep, h2, s, hd, tightBuchiBArena] at h
              · intro r hr
                simp only [nextStep, h2, s, hd, tightBuchiBArena, TightBuchiBV.mid.injEq] at hr
                subst hr
                rwa [hs_eq]
          | mid r =>
            cases r with
            | zero =>
              have hbk := ih.2 0 h2
              constructor
              · intro _; simpa using hbk
              · intro r hr; simp [nextStep, h2, tightBuchiBArena] at hr
            | succ r =>
              have hbk := ih.2 (r + 1) h2
              constructor
              · intro h; simp [nextStep, h2, tightBuchiBArena] at h
              · intro r' hr'
                simp only [nextStep, h2, tightBuchiBArena, TightBuchiBV.mid.injEq] at hr'
                subst hr'
                have : n + 1 + r + 1 = n + (r + 1) + 1 := by omega
                rwa [this]
          | v =>
            have hbk : σ.choose .v rfl n = .vBack := ih.1 h2
            have hs1 : (state n).1 = n := hstate_fst n
            have hstep_v : (nextStep (state n)).2 = .u := by
              dsimp only [nextStep]
              rw [h2]
              dsimp only
              rw [hs1, hbk]
              rfl
            constructor
            · intro h; rw [hstep_v] at h; cases h
            · intro r hr; rw [hstep_v] at hr; cases hr
      have hρ_in := (Strategy.isWinning_iff _ _).1 hwin ρ hρ_cons
      rw [mem_objAllColoursInfOften_iff] at hρ_in
      rcases hρ_in true 0 with ⟨j, _, hj⟩
      rw [Play.col_apply] at hj
      change tightBuchiBArena.col (edgeAt (state j)) = true at hj
      cases h2 : (state j).2 with
      | u => simp [edgeAt, h2, tightBuchiBArena] at hj
      | mid r => simp [edgeAt, h2, tightBuchiBArena] at hj
      | v =>
        have hbk : σ.choose .v rfl j = .vBack := (hinv j).1 h2
        have hs1 : (state j).1 = j := hstate_fst j
        have hed_j : edgeAt (state j) = .vBack := by
          dsimp only [edgeAt]
          rw [h2]
          dsimp only
          rw [hs1, hbk]
        rw [hed_j] at hj
        cases hj
    · push Not at hinf
      rcases hinf with ⟨N, hN⟩
      have hN_loop : ∀ s ≥ N, σ.choose .v rfl s = .vLoop := by
        intro s hs
        rcases hch_cases s with h | h
        · exact h
        · exact absurd h (hN s hs)
      let efun : ℕ → TightBuchiBEdge := fun n =>
        match n with
        | 0 => .uTo N
        | n + 1 => if n < N then .midStep (N - 1 - n) else .vLoop
      let ρ : Play tightBuchiBArena .u :=
        { edges := ωSequence.mk efun
          valid_zero := rfl
          valid_step := fun n => by
            cases n with
            | zero =>
              cases N with
              | zero => rfl
              | succ m =>
                change tightBuchiBArena.fromVertex (efun 1) = .mid m
                simp [efun, tightBuchiBArena]
            | succ n =>
              change tightBuchiBArena.fromVertex (efun (n + 2)) =
                tightBuchiBArena.toVertex (efun (n + 1))
              by_cases h1 : n < N
              · by_cases h2 : n + 1 < N
                · have hsub : N - 1 - n = (N - 1 - (n + 1)) + 1 := by omega
                  simp only [efun, h1, h2, ↓reduceIte, tightBuchiBArena]
                  rw [hsub]
                · have hzero : N - 1 - n = 0 := by omega
                  simp only [efun, h1, h2, ↓reduceIte, hzero, tightBuchiBArena]
              · have h2 : ¬ n + 1 < N := by omega
                simp [efun, h1, h2, tightBuchiBArena] }
      have hρ_vert : ∀ n : ℕ, n ≥ N + 1 → ρ.vertex n = .v := by
        intro n hn
        cases n with
        | zero => omega
        | succ n =>
          rw [Play.vertex_succ]
          change tightBuchiBArena.toVertex (efun n) = .v
          cases n with
          | zero =>
            have hN0 : N = 0 := by omega
            subst hN0; rfl
          | succ m =>
            by_cases hm : m < N
            · have hm_eq : N - 1 - m = 0 := by omega
              simp [efun, hm, hm_eq, tightBuchiBArena]
            · simp [efun, hm, tightBuchiBArena]
      have hρ_notv : ∀ n : ℕ, n < N + 1 → ρ.vertex n ≠ .v := by
        intro n hn
        cases n with
        | zero => rw [Play.vertex_zero]; decide
        | succ n =>
          rw [Play.vertex_succ]
          change tightBuchiBArena.toVertex (efun n) ≠ .v
          cases n with
          | zero =>
            cases N with
            | zero => omega
            | succ m => intro h; cases h
          | succ m =>
            have hm : m < N := by omega
            have hpos : ∃ r, N - 1 - m = r + 1 := ⟨N - 2 - m, by omega⟩
            rcases hpos with ⟨r, hr⟩
            simp [efun, hm, hr, tightBuchiBArena]
      have hρ_cons : (σ.toStrategy .u).PlayConsistent ρ := by
        rw [Strategy.playConsistent_iff]
        intro n hp
        have hv : ρ.vertex n = .v := hown_v (ρ.vertex n) hp
        have hge : N + 1 ≤ n := by
          by_contra hlt
          exact hρ_notv n (Nat.lt_of_not_le hlt) hv
        rw [StepCounterStrategy.toStrategy_choose]
        have hedge : ρ.edges n = .vLoop := by
          cases n with
          | zero => omega
          | succ m =>
            have hm : ¬ m < N := by omega
            change efun (m + 1) = .vLoop
            simp [efun, hm]
        have hchoose : σ.choose (ρ.take n).target
            (by simpa [Play.target_take] using hp) (ρ.take n).length = .vLoop := by
          rw [stepCounter_choose_eq σ (by rw [Play.target_take, hv]) _ rfl (Play.length_take ρ n)]
          exact hN_loop n (by omega)
        rw [hedge, hchoose]
      have hρ_in := (Strategy.isWinning_iff _ _).1 hwin ρ hρ_cons
      rw [mem_objAllColoursInfOften_iff] at hρ_in
      rcases hρ_in false (N + 1) with ⟨j, hjN, hj⟩
      rw [Play.col_apply] at hj
      cases j with
      | zero => omega
      | succ m =>
        have hm : ¬ m < N := by omega
        change tightBuchiBArena.col (efun (m + 1)) = false at hj
        simp [efun, hm, tightBuchiBArena] at hj

end Papers.arxiv_2406_17482
