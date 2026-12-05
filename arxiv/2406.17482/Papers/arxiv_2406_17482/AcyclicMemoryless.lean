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
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Basic

/-!
# Memoryless Sufficiency over Acyclic Finitely Branching Arenas

This module establishes that over *acyclic* finitely branching arenas, memoryless (and hence
finite-memory) strategies suffice uniformly for every prefix-independent countable intersection
of open length-independently monotonic objectives, and in particular for `TPsupinf` and
`MPsupge`.

This sharpens the remark in Section 1 (`main.tex:337-338`) regarding `lem:FMnotSufficient`:
while finite-memory strategies do not suffice for `MPsupge` and `TPsupinf` over general finitely
branching arenas (proved in `LowerBounds.lean`), acyclicity eliminates the need for memory for
both objectives (see `## Formalization Notes` in `Papers/arxiv_2406_17482/README.md`).

## Main results

- `Papers.arxiv_2406_17482.piTwo_lengthIndep_memoryless_suffices_acyclic`
- `Papers.arxiv_2406_17482.memoryless_suffices_uniformly_tpSupInf_of_acyclic`
- `Papers.arxiv_2406_17482.memoryless_suffices_uniformly_mpSupGe_of_acyclic`

## References

- Sougata Bose, Rasmus Ibsen-Jensen, David Purser, Patrick Totzke, Pierre Vandenhove,
  *The Power of Counting Steps in Quantitative Games*, arXiv:2406.17482 (2024).
-/

public section

namespace Papers.arxiv_2406_17482

open Cslib

private theorem strategy_family_choose_eq' {V E C : Type*} {A : Arena V E C}
    {P : V → Prop} (F : (u : V) → P u → Strategy A u)
    {u₁ u₂ : V} (hu : u₁ = u₂) (hP₁ : P u₁) (hP₂ : P u₂)
    {h₁ : History A u₁} {h₂ : History A u₂} (he : h₁.edges = h₂.edges)
    (hp₁ : A.owner h₁.target = .p1) (hp₂ : A.owner h₂.target = .p1) :
    (F u₁ hP₁).choose h₁ hp₁ = (F u₂ hP₂).choose h₂ hp₂ := by
  subst hu
  exact (F u₁ hP₁).choose_congr (History.ext he) hp₁ hp₂

private theorem memoryless_choose_eq' {V E C : Type*} {A : Arena V E C}
    (σ : MemorylessStrategy A) {v₁ v₂ : V} (hv : v₁ = v₂)
    (hp₁ : A.owner v₁ = .p1) (hp₂ : A.owner v₂ = .p1) :
    σ.choose v₁ hp₁ = σ.choose v₂ hp₂ := by
  subst hv
  rfl

private theorem play_take_take {V E C : Type*} {A : Arena V E C} {v₀ : V}
    (ρ : Play A v₀) {k n : ℕ} (h : k ≤ n) :
    (ρ.take n).take k = ρ.take k := by
  refine History.ext ?_
  rw [History.edges_take, Play.edges_take, Play.edges_take, ωSequence.take_take,
    Nat.min_eq_right h]

private noncomputable def lastAfter {V E C : Type*} {A : Arena V E C} {v₀ : V}
    (F : Set V) (h : History A v₀) : ℕ := by
  classical
  exact ((Finset.range h.length).filter (fun i => (h.take i).target ∈ F)).sup (· + 1)

private theorem lastAfter_le_length {V E C : Type*} {A : Arena V E C} {v₀ : V}
    (F : Set V) (h : History A v₀) : lastAfter F h ≤ h.length := by
  classical
  unfold lastAfter
  refine Finset.sup_le fun i hi => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hi
  omega

private theorem lastAfter_take_zero {V E C : Type*} {A : Arena V E C} {v₀ : V}
    (F : Set V) (ρ : Play A v₀) : lastAfter F (ρ.take 0) = 0 := by
  classical
  simp [lastAfter]

private theorem lastAfter_take_succ_of_mem {V E C : Type*} {A : Arena V E C} {v₀ : V}
    (F : Set V) (ρ : Play A v₀) (n : ℕ) (hmem : ρ.vertex n ∈ F) :
    lastAfter F (ρ.take (n + 1)) = n + 1 := by
  classical
  apply le_antisymm
  · simpa using lastAfter_le_length F (ρ.take (n + 1))
  · unfold lastAfter
    have hmem_f : n ∈ (Finset.range (ρ.take (n + 1)).length).filter
        (fun i => ((ρ.take (n + 1)).take i).target ∈ F) := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by simp, ?_⟩
      rw [play_take_take ρ (Nat.le_succ n), Play.target_take]
      exact hmem
    exact Finset.le_sup (f := (· + 1)) hmem_f

private theorem lastAfter_take_succ_of_not_mem {V E C : Type*} {A : Arena V E C} {v₀ : V}
    (F : Set V) (ρ : Play A v₀) (n : ℕ) (hnot : ρ.vertex n ∉ F) :
    lastAfter F (ρ.take (n + 1)) = lastAfter F (ρ.take n) := by
  classical
  unfold lastAfter
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Play.length_take]
  constructor
  · rintro ⟨hi, hmem⟩
    have hne : i ≠ n := by
      rintro rfl
      rw [play_take_take ρ (Nat.le_succ i), Play.target_take] at hmem
      exact hnot hmem
    have hlt : i < n := by omega
    refine ⟨hlt, ?_⟩
    rw [play_take_take ρ hlt.le, ← play_take_take ρ (by omega : i ≤ n + 1)]
    exact hmem
  · rintro ⟨hi, hmem⟩
    refine ⟨by omega, ?_⟩
    rw [play_take_take ρ (by omega : i ≤ n + 1), ← play_take_take ρ hi.le]
    exact hmem

private structure AcyclicStage {V E C : Type*} (A : Arena V E C)
    (O_seq : ℕ → Set (ωSequence C)) (O : Set (ωSequence C)) (v₀ : V) (m : ℕ) where
  fixed : Set V
  fixed_finite : fixed.Finite
  strat : MemorylessStrategy A
  preservesWin : ∀ v ∈ fixed, ∀ hp : A.owner v = .p1,
    v ∈ A.WinningRegion O → A.toVertex (strat.choose v hp) ∈ A.WinningRegion O
  winsPrev : ∀ j < m, ∀ τ : MemorylessStrategy A,
    (∀ v ∈ fixed, ∀ hp, τ.choose v hp = strat.choose v hp) →
    (τ.toStrategy v₀).IsWinning (O_seq j)

private theorem piTwo_lengthIndep_memoryless_local {V E C : Type*} {A : Arena V E C}
    (hfb : A.IsFinitelyBranching) (hacyc : A.IsAcyclic)
    {O_seq : ℕ → Set (ωSequence C)} {O : Set (ωSequence C)}
    (hO : O = ⋂ m : ℕ, O_seq m) (hpi : IsPrefixIndependent O)
    (hopen : ∀ m : ℕ, IsOpen (O_seq m)) (hmono : ∀ m : ℕ, IsLengthIndepMonotonic (O_seq m))
    {v₀ : V} (hv₀ : v₀ ∈ A.WinningRegion O) :
    ∃ σ : MemorylessStrategy A, (σ.toStrategy v₀).IsWinning O := by
  classical
  let winAt : (u : V) → u ∈ A.WinningRegion O → Strategy A u :=
    fun u hu => Classical.choose ((Arena.mem_winningRegion_iff A O u).1 hu)
  have hwinAt : ∀ u hu, (winAt u hu).IsWinning O :=
    fun u hu => Classical.choose_spec ((Arena.mem_winningRegion_iff A O u).1 hu)
  let baseStrat : MemorylessStrategy A :=
    { choose := fun v _ => Classical.choose (A.nonblocking v)
      choose_valid := fun v _ => Classical.choose_spec (A.nonblocking v) }
  let stage0 : AcyclicStage A O_seq O v₀ 0 :=
    { fixed := ∅
      fixed_finite := Set.finite_empty
      strat := baseStrat
      preservesWin := fun _ hv => hv.elim
      winsPrev := fun j hj => absurd hj (Nat.not_lt_zero j) }
  have hnext : ∀ (m : ℕ) (st : AcyclicStage A O_seq O v₀ m),
      ∃ st' : AcyclicStage A O_seq O v₀ (m + 1),
        st.fixed ⊆ st'.fixed ∧
        ∀ v ∈ st.fixed, ∀ hp, st'.strat.choose v hp = st.strat.choose v hp := by
    intro m st
    let σ' : Strategy A v₀ :=
      { choose := fun h hp =>
          if h.target ∈ st.fixed then
            st.strat.choose h.target hp
          else
            let k := lastAfter st.fixed h
            if hu : (h.take k).target ∈ A.WinningRegion O then
              (winAt (h.take k).target hu).choose (h.drop k) (by
                rw [History.target_drop]; exact hp)
            else
              Classical.choose (A.nonblocking h.target)
        choose_valid := fun h hp => by
          by_cases hF : h.target ∈ st.fixed
          · simp only [hF, ↓reduceIte]
            exact st.strat.choose_valid h.target hp
          · simp only [hF, ↓reduceIte]
            by_cases hu : (h.take (lastAfter st.fixed h)).target ∈ A.WinningRegion O
            · simp only [hu, ↓reduceDIte]
              exact ((winAt _ hu).choose_valid (h.drop (lastAfter st.fixed h)) (by
                rw [History.target_drop]; exact hp)).trans (History.target_drop h _)
            · simp only [hu, ↓reduceDIte]
              exact Classical.choose_spec (A.nonblocking h.target) }
    have hσ'_win : σ'.IsWinning O := by
      rw [Strategy.isWinning_iff]
      intro ρ hρ
      have hcast_cons : ∀ {u₁ u₂ : V} (_ : u₁ = u₂) (hu₁ : u₁ ∈ A.WinningRegion O)
          (hu₂ : u₂ ∈ A.WinningRegion O) {h₁ : History A u₁} {h₂ : History A u₂},
          h₁.edges = h₂.edges →
          (winAt u₂ hu₂).HistoryConsistent h₂ → (winAt u₁ hu₁).HistoryConsistent h₁ := by
        rintro u₁ u₂ rfl hu₁ hu₂ h₁ h₂ hed hc
        rwa [History.ext hed]
      have hinv : ∀ n : ℕ,
          let k := lastAfter st.fixed (ρ.take n)
          ρ.vertex n ∈ A.WinningRegion O ∧
          ∃ hu : ((ρ.take n).take k).target ∈ A.WinningRegion O,
            (winAt ((ρ.take n).take k).target hu).HistoryConsistent ((ρ.take n).drop k) := by
        intro n
        induction n with
        | zero =>
          dsimp only
          have hk0 : lastAfter st.fixed (ρ.take 0) = 0 := lastAfter_take_zero st.fixed ρ
          have ht0 : ((ρ.take 0).take 0).target = v₀ := by
            rw [play_take_take ρ le_rfl, Play.target_take, Play.vertex_zero]
          have hu0 : ((ρ.take 0).take (lastAfter st.fixed (ρ.take 0))).target ∈
              A.WinningRegion O := by rw [hk0, ht0]; exact hv₀
          refine ⟨by rw [Play.vertex_zero]; exact hv₀, hu0, ?_⟩
          have hnil : ((ρ.take 0).drop (lastAfter st.fixed (ρ.take 0))) =
              History.nil A _ := History.ext (by simp)
          rw [hnil]
          exact Strategy.historyConsistent_nil _
        | succ n ih =>
          dsimp only at ih ⊢
          rcases ih with ⟨hvn, hu, hcons⟩
          by_cases hF : ρ.vertex n ∈ st.fixed
          · have hk1 : lastAfter st.fixed (ρ.take (n + 1)) = n + 1 :=
              lastAfter_take_succ_of_mem st.fixed ρ n hF
            have hv_next : ρ.vertex (n + 1) ∈ A.WinningRegion O := by
              by_cases hp : A.owner (ρ.vertex n) = .p1
              · have hstep := (Strategy.playConsistent_iff σ' ρ).1 hρ n hp
                have hF' : (ρ.take n).target ∈ st.fixed := by simpa [Play.target_take] using hF
                have hed : ρ.edges n = st.strat.choose (ρ.vertex n) hp := by
                  rw [hstep]
                  dsimp only [σ']
                  simp only [hF', ↓reduceIte]
                  exact memoryless_choose_eq' st.strat (Play.target_take ρ n) _ hp
                rw [Play.vertex_succ, hed]
                exact st.preservesWin (ρ.vertex n) hF hp hvn
              · have hp2 : A.owner (ρ.vertex n) = .p2 := by
                  cases ho : A.owner (ρ.vertex n) <;> simp_all
                rw [Play.vertex_succ]
                exact toVertex_mem_winningRegion_of_p2 hpi hvn hp2 (ρ.fromVertex_edges n)
            have ht1 : ((ρ.take (n + 1)).take (lastAfter st.fixed (ρ.take (n + 1)))).target =
                ρ.vertex (n + 1) := by
              rw [hk1, play_take_take ρ le_rfl, Play.target_take]
            have hu1 : ((ρ.take (n + 1)).take (lastAfter st.fixed (ρ.take (n + 1)))).target ∈
                A.WinningRegion O := by rwa [ht1]
            refine ⟨hv_next, hu1, ?_⟩
            have hnil : (ρ.take (n + 1)).drop (lastAfter st.fixed (ρ.take (n + 1))) =
                History.nil A _ := History.ext (by simp [hk1])
            rw [hnil]
            exact Strategy.historyConsistent_nil _
          · have hk1 : lastAfter st.fixed (ρ.take (n + 1)) = lastAfter st.fixed (ρ.take n) :=
              lastAfter_take_succ_of_not_mem st.fixed ρ n hF
            set k := lastAfter st.fixed (ρ.take n)
            have hkle : k ≤ n := by simpa using lastAfter_le_length st.fixed (ρ.take n)
            have htk_eq : (ρ.take (n + 1)).take k = (ρ.take n).take k := by
              rw [play_take_take ρ (by omega), play_take_take ρ hkle]
            have hu_eq : ((ρ.take (n + 1)).take (lastAfter st.fixed (ρ.take (n + 1)))).target =
                ((ρ.take n).take k).target := by
              rw [hk1, htk_eq]
            have hu1 : ((ρ.take (n + 1)).take (lastAfter st.fixed (ρ.take (n + 1)))).target ∈
                A.WinningRegion O := by rw [hu_eq]; exact hu
            have he_valid : A.fromVertex (ρ.edges n) = ((ρ.take n).drop k).target := by
              rw [History.target_drop, Play.target_take, ρ.fromVertex_edges]
            have hsnoc_edges :
                ((ρ.take (n + 1)).drop (lastAfter st.fixed (ρ.take (n + 1)))).edges =
                (((ρ.take n).drop k).snoc (ρ.edges n) he_valid).edges := by
              rw [hk1, History.edges_drop, History.edges_snoc, History.edges_drop, Play.edges_take,
                Play.edges_take, ωSequence.take_succ',
                List.drop_append_of_le_length (by simp [hkle])]
            have hcons1 : (winAt ((ρ.take (n + 1)).take
                (lastAfter st.fixed (ρ.take (n + 1)))).target hu1).HistoryConsistent
                ((ρ.take (n + 1)).drop (lastAfter st.fixed (ρ.take (n + 1)))) := by
              refine hcast_cons hu_eq hu1 hu hsnoc_edges ?_
              rw [Strategy.historyConsistent_snoc_iff]
              refine ⟨hcons, fun hp => ?_⟩
              have hp' : A.owner (ρ.vertex n) = .p1 := by
                rwa [History.target_drop, Play.target_take] at hp
              have hstep := (Strategy.playConsistent_iff σ' ρ).1 hρ n hp'
              have hF' : (ρ.take n).target ∉ st.fixed := by simpa [Play.target_take] using hF
              rw [hstep]
              dsimp only [σ']
              simp only [hF', ↓reduceIte]
              have hu' : ((ρ.take n).take k).target ∈ A.WinningRegion O := hu
              simp only [show lastAfter st.fixed (ρ.take n) = k from rfl, hu', ↓reduceDIte]
              exact (winAt _ hu').choose_congr rfl _ _
            have hv_next : ρ.vertex (n + 1) ∈ A.WinningRegion O := by
              have ht := target_mem_winningRegion_of_consistent hpi (hwinAt _ hu1) hcons1
              simpa [History.target_drop, Play.target_take] using ht
            exact ⟨hv_next, hu1, hcons1⟩
      have hfin_visits : { i : ℕ | ρ.vertex i ∈ st.fixed }.Finite :=
        st.fixed_finite.preimage (Play.vertex_injective_of_acyclic hacyc ρ).injOn
      obtain ⟨K, hK_not, hK_last⟩ : ∃ K : ℕ, (∀ n ≥ K, ρ.vertex n ∉ st.fixed) ∧
          ∀ n ≥ K, lastAfter st.fixed (ρ.take n) = K := by
        by_cases hne : { i : ℕ | ρ.vertex i ∈ st.fixed }.Nonempty
        · let imax := hfin_visits.toFinset.max' (hfin_visits.toFinset_nonempty.2 hne)
          have himax_mem : ρ.vertex imax ∈ st.fixed :=
            hfin_visits.mem_toFinset.1 (Finset.max'_mem _ _)
          have hnot : ∀ n ≥ imax + 1, ρ.vertex n ∉ st.fixed := by
            intro n hn hmem
            have hle := Finset.le_max' _ n (hfin_visits.mem_toFinset.2 hmem)
            omega
          refine ⟨imax + 1, hnot, fun n hn => ?_⟩
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
          induction d with
          | zero =>
            simpa using lastAfter_take_succ_of_mem st.fixed ρ imax himax_mem
          | succ d ih =>
            rw [← Nat.add_assoc, lastAfter_take_succ_of_not_mem st.fixed ρ _
              (hnot _ (by omega)), ih (by omega)]
        · have hnot : ∀ n : ℕ, ρ.vertex n ∉ st.fixed := fun n hm => hne ⟨n, hm⟩
          refine ⟨0, fun n _ => hnot n, fun n _ => ?_⟩
          induction n with
          | zero => exact lastAfter_take_zero st.fixed ρ
          | succ n ih =>
            rw [lastAfter_take_succ_of_not_mem st.fixed ρ n (hnot n), ih (Nat.zero_le _)]
      have huK : ρ.vertex K ∈ A.WinningRegion O := (hinv K).1
      have hdrop_cons : (winAt (ρ.vertex K) huK).PlayConsistent (ρ.drop K) := by
        rw [Strategy.playConsistent_iff]
        intro t hp
        have hstep_n := hinv (K + t + 1)
        dsimp only at hstep_n
        rcases hstep_n with ⟨_, hu_t, hcons_t⟩
        have hk_eq : lastAfter st.fixed (ρ.take (K + t + 1)) = K := hK_last _ (by omega)
        have hstart : ((ρ.take (K + t + 1)).take
            (lastAfter st.fixed (ρ.take (K + t + 1)))).target = ρ.vertex K := by
          rw [hk_eq, play_take_take ρ (by omega), Play.target_take]
        have htk : (((ρ.take (K + t + 1)).drop
            (lastAfter st.fixed (ρ.take (K + t + 1)))).take t).edges =
            ((ρ.drop K).take t).edges := by
          apply List.ext_getElem
          · simp only [History.edges_take, History.edges_drop, Play.edges_take,
              List.length_take, List.length_drop, ωSequence.length_take, hk_eq]
            omega
          · intro i hi₁ hi₂
            simp only [History.edges_take, History.edges_drop, Play.edges_take,
              List.length_take, List.length_drop, ωSequence.length_take, hk_eq] at hi₁ hi₂
            simp only [History.edges_take, History.edges_drop, Play.edges_take, hk_eq]
            rw [List.getElem_take, List.getElem_drop,
              ωSequence.take_get (a := ρ.edges) (n := K + t + 1) (m := K + i) (by simp; omega),
              ωSequence.take_get (a := (ρ.drop K).edges) (n := t) (m := i) (by simp; omega)]
            simp [Play.edges_drop]
        have ht_lt : t < ((ρ.take (K + t + 1)).drop
            (lastAfter st.fixed (ρ.take (K + t + 1)))).edges.length := by
          simp only [History.edges_drop, Play.edges_take, List.length_drop,
            ωSequence.length_take, hk_eq]
          omega
        have hcons_k := (Strategy.historyConsistent_iff _ _).1 hcons_t t ht_lt (by
          have htgt : (((ρ.take (K + t + 1)).drop
              (lastAfter st.fixed (ρ.take (K + t + 1)))).take t).target =
              ((ρ.drop K).take t).target :=
            (History.target_eq _).trans ((congrArg₂ A.lastVertex hstart htk).trans
              (History.target_eq _).symm)
          rw [htgt, Play.target_take]
          exact hp)
        have hedge_eq : ((ρ.take (K + t + 1)).drop
            (lastAfter st.fixed (ρ.take (K + t + 1)))).edges[t]'ht_lt = (ρ.drop K).edges t := by
          simp only [History.edges_drop, Play.edges_take, List.getElem_drop, hk_eq]
          rw [ωSequence.take_get (a := ρ.edges) (n := K + t + 1) (m := K + t) (by simp)]
          simp [Play.edges_drop]
        rw [← hedge_eq, hcons_k]
        exact strategy_family_choose_eq' winAt hstart hu_t huK htk _ _
      have hsuf_in : (ρ.drop K).col ∈ O :=
        (Strategy.isWinning_iff _ O).1 (hwinAt _ huK) (ρ.drop K) hdrop_cons
      have hsplit : ρ.col = (ρ.take K).cols ++ω (ρ.drop K).col := by
        rw [Play.cols_take, Play.col_drop, ωSequence.append_take_drop]
      rw [hsplit]
      exact (isPrefixIndependent_iff O).1 hpi (ρ.take K).cols (ρ.drop K).col |>.2 hsuf_in
    have hσ'_win_m : σ'.IsWinning (O_seq m) := by
      rw [Strategy.isWinning_iff]
      intro ρ hρ
      have hmem := (Strategy.isWinning_iff σ' O).1 hσ'_win ρ hρ
      rw [hO, Set.mem_iInter] at hmem
      exact hmem m
    obtain ⟨k, hk⟩ := konig_open_winning hfb (hopen m) hσ'_win_m
    let S : V → Set (History A v₀) := fun v =>
      { h' : History A v₀ | σ'.HistoryConsistent h' ∧ h'.length ≤ k ∧ h'.target = v }
    have hS_fin : ∀ v, (S v).Finite := fun v =>
      (History.finite_of_length_le hfb v₀ k).subset (fun _ hh => hh.2.1)
    have hS_min : ∀ v, (S v).Nonempty →
        ∃ h₀ ∈ S v, ∀ h' ∈ S v, PrefixPreorder (O_seq m) h₀.cols h'.cols := by
      intro v hne
      refine exists_min_of_finite_total_preorder (hS_fin v) hne
        (fun x _ => prefixPreorder_refl (O_seq m) x.cols)
        (fun _ _ _ _ _ _ => prefixPreorder_trans)
        (fun x _ y _ => (isLengthIndepMonotonic_iff (O_seq m)).1 (hmono m) x.cols y.cols)
    let B : Set V :=
      History.target '' { h' : History A v₀ | σ'.HistoryConsistent h' ∧ h'.length ≤ k }
    have hB_fin : B.Finite :=
      ((History.finite_of_length_le hfb v₀ k).subset
        (show { h' : History A v₀ | σ'.HistoryConsistent h' ∧ h'.length ≤ k } ⊆
          { h' : History A v₀ | h'.length ≤ k } from fun _ hh => hh.2)).image History.target
    have hmem_B_iff : ∀ v, v ∈ B ↔ (S v).Nonempty := by
      intro v
      constructor
      · rintro ⟨h', ⟨hc, hlen⟩, rfl⟩; exact ⟨h', hc, hlen, rfl⟩
      · rintro ⟨h', hc, hlen, rfl⟩; exact ⟨h', ⟨hc, hlen⟩, rfl⟩
    let σ_new : MemorylessStrategy A :=
      { choose := fun v hp =>
          if v ∈ st.fixed then st.strat.choose v hp
          else if hne : (S v).Nonempty then
            let h₀ := Classical.choose (hS_min v hne)
            have hmem : h₀ ∈ S v := (Classical.choose_spec (hS_min v hne)).1
            σ'.choose h₀ (by rw [hmem.2.2]; exact hp)
          else st.strat.choose v hp
        choose_valid := fun v hp => by
          split_ifs with hF hne
          · exact st.strat.choose_valid v hp
          · let h₀ := Classical.choose (hS_min v hne)
            have hmem : h₀ ∈ S v := (Classical.choose_spec (hS_min v hne)).1
            exact (σ'.choose_valid h₀ (by rw [hmem.2.2]; exact hp)).trans hmem.2.2
          · exact st.strat.choose_valid v hp }
    refine ⟨{
      fixed := st.fixed ∪ B
      fixed_finite := st.fixed_finite.union hB_fin
      strat := σ_new
      preservesWin := fun v hv hp hvw => by
        by_cases hF : v ∈ st.fixed
        · simp only [σ_new, hF, ↓reduceIte]
          exact st.preservesWin v hF hp hvw
        · have hvB : v ∈ B := hv.resolve_left hF
          have hne : (S v).Nonempty := (hmem_B_iff v).1 hvB
          simp only [σ_new, hF, ↓reduceIte, hne, ↓reduceDIte]
          let h₀ := Classical.choose (hS_min v hne)
          have hmem : h₀ ∈ S v := (Classical.choose_spec (hS_min v hne)).1
          let e := σ'.choose h₀ (by rw [hmem.2.2]; exact hp)
          have he : A.fromVertex e = h₀.target :=
            σ'.choose_valid h₀ (by rw [hmem.2.2]; exact hp)
          have hcons_snoc : σ'.HistoryConsistent (h₀.snoc e he) := by
            rw [Strategy.historyConsistent_snoc_iff]
            exact ⟨hmem.1, fun _ => rfl⟩
          simpa [History.target_snoc] using
            target_mem_winningRegion_of_consistent hpi hσ'_win hcons_snoc
      winsPrev := fun j hj τ hτ_agree => by
        by_cases hjm : j < m
        · exact st.winsPrev j hjm τ (fun v hv hp => by
            rw [hτ_agree v (Or.inl hv) hp]
            simp [σ_new, hv])
        · obtain rfl : j = m := by omega
          rw [Strategy.isWinning_iff]
          intro ρ hρ
          have hdom : ∀ n : ℕ, AlreadySatisfies (O_seq j) (ρ.take n).cols ∨
              ∃ h' ∈ S (ρ.vertex n), PrefixPreorder (O_seq j) h'.cols (ρ.take n).cols := by
            intro n
            induction n with
            | zero =>
              right
              refine ⟨History.nil A v₀,
                ⟨σ'.historyConsistent_nil, by simp, by rw [History.target_nil, Play.vertex_zero]⟩,
                ?_⟩
              simpa [Play.cols_take] using prefixPreorder_refl (O_seq j) []
            | succ n ih =>
              rcases ih with hsat | ⟨h', hh'S, hh'pre⟩
              · left
                rw [Play.take_succ, History.cols_snoc]
                exact alreadySatisfies_append hsat _
              · by_cases hlen_eq : h'.length = k
                · left
                  have hsat' : AlreadySatisfies (O_seq j) h'.cols :=
                    hk h' hh'S.1 (by omega)
                  have hsat_n : AlreadySatisfies (O_seq j) (ρ.take n).cols :=
                    alreadySatisfies_of_prefixPreorder hsat' hh'pre
                  rw [Play.take_succ, History.cols_snoc]
                  exact alreadySatisfies_append hsat_n _
                · have hlen_lt : h'.length < k := lt_of_le_of_ne hh'S.2.1 hlen_eq
                  have hvB : ρ.vertex n ∈ B := (hmem_B_iff _).2 ⟨h', hh'S⟩
                  by_cases hp : A.owner (ρ.vertex n) = .p1
                  · have hstep := (Strategy.playConsistent_iff _ _).1 hρ n hp
                    rw [MemorylessStrategy.toStrategy_choose] at hstep
                    have hτ_eq : τ.choose (ρ.vertex n) hp = σ_new.choose (ρ.vertex n) hp :=
                      hτ_agree (ρ.vertex n) (Or.inr hvB) hp
                    have hedge : ρ.edges n = σ_new.choose (ρ.vertex n) hp := by
                      rw [hstep, ← hτ_eq]
                      exact memoryless_choose_eq' τ (Play.target_take ρ n) _ hp
                    by_cases hF : ρ.vertex n ∈ st.fixed
                    · have hed_st : ρ.edges n = st.strat.choose (ρ.vertex n) hp := by
                        simpa [σ_new, hF] using hedge
                      have hp' : A.owner h'.target = .p1 := by rw [hh'S.2.2]; exact hp
                      have hσ'_eq : σ'.choose h' hp' = ρ.edges n := by
                        have hF' : h'.target ∈ st.fixed := by rw [hh'S.2.2]; exact hF
                        rw [hed_st]
                        dsimp only [σ']
                        simp only [hF', ↓reduceIte]
                        exact memoryless_choose_eq' st.strat hh'S.2.2 hp' hp
                      have he' : A.fromVertex (ρ.edges n) = h'.target := by
                        rw [hh'S.2.2]; exact ρ.fromVertex_edges n
                      right
                      refine ⟨h'.snoc (ρ.edges n) he', ⟨?_, by simp; omega, by simp⟩, ?_⟩
                      · rw [Strategy.historyConsistent_snoc_iff]
                        exact ⟨hh'S.1, fun _ => hσ'_eq.symm⟩
                      · rw [Play.take_succ, History.cols_snoc, History.cols_snoc]
                        exact prefixPreorder_append_right hh'pre [A.col (ρ.edges n)]
                    · have hne : (S (ρ.vertex n)).Nonempty := ⟨h', hh'S⟩
                      let h₀ := Classical.choose (hS_min (ρ.vertex n) hne)
                      have h₀spec := Classical.choose_spec (hS_min (ρ.vertex n) hne)
                      have h₀mem : h₀ ∈ S (ρ.vertex n) := h₀spec.1
                      have h₀pre : PrefixPreorder (O_seq j) h₀.cols (ρ.take n).cols :=
                        prefixPreorder_trans (h₀spec.2 h' hh'S) hh'pre
                      by_cases h0_eq : h₀.length = k
                      · left
                        have hsat0 : AlreadySatisfies (O_seq j) h₀.cols :=
                          hk h₀ h₀mem.1 (by omega)
                        have hsat_n : AlreadySatisfies (O_seq j) (ρ.take n).cols :=
                          alreadySatisfies_of_prefixPreorder hsat0 h₀pre
                        rw [Play.take_succ, History.cols_snoc]
                        exact alreadySatisfies_append hsat_n _
                      · have h0_lt : h₀.length < k := lt_of_le_of_ne h₀mem.2.1 h0_eq
                        have hed0 : ρ.edges n = σ'.choose h₀ (by rw [h₀mem.2.2]; exact hp) := by
                          simpa [σ_new, hF, hne] using hedge
                        have he0 : A.fromVertex (ρ.edges n) = h₀.target := by
                          rw [h₀mem.2.2]; exact ρ.fromVertex_edges n
                        right
                        refine ⟨h₀.snoc (ρ.edges n) he0, ⟨?_, by simp; omega, by simp⟩, ?_⟩
                        · rw [Strategy.historyConsistent_snoc_iff]
                          exact ⟨h₀mem.1, fun _ => hed0⟩
                        · rw [Play.take_succ, History.cols_snoc, History.cols_snoc]
                          exact prefixPreorder_append_right h₀pre [A.col (ρ.edges n)]
                  · have he' : A.fromVertex (ρ.edges n) = h'.target := by
                      rw [hh'S.2.2]; exact ρ.fromVertex_edges n
                    right
                    refine ⟨h'.snoc (ρ.edges n) he', ⟨?_, by simp; omega, by simp⟩, ?_⟩
                    · rw [Strategy.historyConsistent_snoc_iff]
                      refine ⟨hh'S.1, fun hp' => ?_⟩
                      rw [hh'S.2.2] at hp'
                      exact absurd hp' hp
                    · rw [Play.take_succ, History.cols_snoc, History.cols_snoc]
                      exact prefixPreorder_append_right hh'pre [A.col (ρ.edges n)]
          have hex_exit : ∃ N : ℕ, ρ.vertex N ∉ B := by
            by_contra hall
            push Not at hall
            have hsub : Set.range ρ.vertex ⊆ B := by
              rintro v ⟨n, rfl⟩; exact hall n
            have hinf : (Set.range ρ.vertex).Infinite :=
              Set.infinite_range_of_injective (Play.vertex_injective_of_acyclic hacyc ρ)
            exact hinf (hB_fin.subset hsub)
          rcases hex_exit with ⟨N, hNB⟩
          rcases hdom N with hsat | ⟨h', hh'S, _⟩
          · have hsplit : ρ.col = (ρ.take N).cols ++ω ρ.col.drop N := by
              rw [Play.cols_take, ωSequence.append_take_drop]
            rw [hsplit]
            exact (alreadySatisfies_iff (O_seq j) _).1 hsat (ρ.col.drop N)
          · exact absurd ((hmem_B_iff _).2 ⟨h', hh'S⟩) hNB
    }, Set.subset_union_left, fun v hv hp => by simp [σ_new, hv]⟩
  let stage : (m : ℕ) → AcyclicStage A O_seq O v₀ m :=
    Nat.rec stage0 (fun m st => Classical.choose (hnext m st))
  have hsub_step : ∀ m : ℕ, (stage m).fixed ⊆ (stage (m + 1)).fixed :=
    fun m => (Classical.choose_spec (hnext m (stage m))).1
  have hagree_step : ∀ m v, v ∈ (stage m).fixed → ∀ hp,
      (stage (m + 1)).strat.choose v hp = (stage m).strat.choose v hp :=
    fun m => (Classical.choose_spec (hnext m (stage m))).2
  have hsub_mono : ∀ {m n : ℕ}, m ≤ n → (stage m).fixed ⊆ (stage n).fixed := by
    intro m n hle
    induction hle with
    | refl => exact Set.Subset.rfl
    | @step n hle ih => exact Set.Subset.trans ih (hsub_step n)
  have hagree_mono : ∀ {m n : ℕ}, m ≤ n → ∀ v, v ∈ (stage m).fixed → ∀ hp,
      (stage n).strat.choose v hp = (stage m).strat.choose v hp := by
    intro m n hle
    induction hle with
    | refl => intro _ _ _; rfl
    | @step n hle ih =>
      intro v hv hp
      rw [hagree_step n v (hsub_mono hle hv) hp, ih v hv hp]
  let σ_lim : MemorylessStrategy A :=
    { choose := fun v hp =>
        if h : ∃ m : ℕ, v ∈ (stage m).fixed then
          (stage (Nat.find h)).strat.choose v hp
        else
          Classical.choose (A.nonblocking v)
      choose_valid := fun v hp => by
        split_ifs with h
        · exact (stage (Nat.find h)).strat.choose_valid v hp
        · exact Classical.choose_spec (A.nonblocking v) }
  have hlim_agree : ∀ m v, v ∈ (stage m).fixed → ∀ hp,
      σ_lim.choose v hp = (stage m).strat.choose v hp := by
    intro m v hv hp
    have hex : ∃ k : ℕ, v ∈ (stage k).fixed := ⟨m, hv⟩
    have hle : Nat.find hex ≤ m := Nat.find_min' hex hv
    have hv0 : v ∈ (stage (Nat.find hex)).fixed := Nat.find_spec hex
    simp only [σ_lim, hex, ↓reduceDIte]
    exact (hagree_mono hle v hv0 hp).symm
  refine ⟨σ_lim, ?_⟩
  rw [Strategy.isWinning_iff]
  intro ρ hρ
  rw [hO, Set.mem_iInter]
  intro m
  have hwin_m := (stage (m + 1)).winsPrev m (Nat.lt_succ_self m) σ_lim (hlim_agree (m + 1))
  exact (Strategy.isWinning_iff _ _).1 hwin_m ρ hρ

/-- **Acyclic Memoryless Sufficiency Theorem**: over any *acyclic* finitely branching arena,
memoryless strategies suffice uniformly for every prefix-independent countable intersection of
open length-independently monotonic objectives. -/
theorem piTwo_lengthIndep_memoryless_suffices_acyclic {V E C : Type*} {A : Arena V E C}
    (hfb : A.IsFinitelyBranching) (hacyc : A.IsAcyclic)
    {O_seq : ℕ → Set (ωSequence C)} {O : Set (ωSequence C)}
    (hO : O = ⋂ m : ℕ, O_seq m) (hpi : IsPrefixIndependent O)
    (hopen : ∀ m : ℕ, IsOpen (O_seq m)) (hmono : ∀ m : ℕ, IsLengthIndepMonotonic (O_seq m)) :
    ∃ σ : MemorylessStrategy A, σ.IsUniformlyWinning O :=
  uniform_memoryless_of_prefixIndependent hpi fun _ hv =>
    piTwo_lengthIndep_memoryless_local hfb hacyc hO hpi hopen hmono hv

/-- Over *acyclic* finitely branching arenas, memoryless (hence finite-memory) strategies suffice
uniformly for `TPsupinf`. (See `## Formalization Notes` regarding `main.tex:338`.) -/
theorem memoryless_suffices_uniformly_tpSupInf_of_acyclic {V E : Type*} {A : Arena V E ℚ}
    (hfb : A.IsFinitelyBranching) (hacyc : A.IsAcyclic) :
    ∃ σ : MemorylessStrategy A, σ.IsUniformlyWinning objTPsupInf := by
  let O_seq : ℕ → Set (ωSequence ℚ) := fun k => objTPsupInfOpenOne (k + 1)
  have hO : objTPsupInf = ⋂ k : ℕ, O_seq k := by
    ext w
    rw [mem_objTPsupInf_iff_openOne, Set.mem_iInter]
    constructor
    · intro h k; exact h (k + 1) (Nat.succ_pos k)
    · intro h m hm
      have hk := h (m - 1)
      dsimp only [O_seq] at hk
      rwa [show m - 1 + 1 = m by omega] at hk
  exact piTwo_lengthIndep_memoryless_suffices_acyclic hfb hacyc hO isPrefixIndependent_objTPsupInf
    (fun k => isOpen_objTPsupInfOpenOne _)
    (fun k => isLengthIndepMonotonic_objTPsupInfOpenOne _)

/-- Over *acyclic* finitely branching arenas, memoryless (hence finite-memory) strategies suffice
uniformly for `MPsupge`. (See `## Formalization Notes` regarding `main.tex:338`.) -/
theorem memoryless_suffices_uniformly_mpSupGe_of_acyclic {V E : Type*} {A : Arena V E ℚ}
    (hfb : A.IsFinitelyBranching) (hacyc : A.IsAcyclic) :
    ∃ σ : MemorylessStrategy A, σ.IsUniformlyWinning objMPsupGe := by
  let O_seq : ℕ → Set (ωSequence ℚ) := fun k =>
    objMPsupGeOpenWeighted ((Nat.unpair k).1 + 1) ((Nat.unpair k).2 + 1)
  have hO : objMPsupGe = ⋂ k : ℕ, O_seq k := by
    ext w
    rw [mem_objMPsupGe_iff_openWeighted, Set.mem_iInter]
    constructor
    · intro h k
      exact h ((Nat.unpair k).1 + 1) (Nat.succ_pos _) ((Nat.unpair k).2 + 1) (Nat.succ_pos _)
    · intro h m hm K hK
      have hk := h (Nat.pair (m - 1) (K - 1))
      dsimp only [O_seq] at hk
      rw [Nat.unpair_pair] at hk
      rwa [show m - 1 + 1 = m by omega, show K - 1 + 1 = K by omega] at hk
  exact piTwo_lengthIndep_memoryless_suffices_acyclic hfb hacyc hO isPrefixIndependent_objMPsupGe
    (fun k => isOpen_objMPsupGeOpenWeighted _ _)
    (fun k => isLengthIndepMonotonic_objMPsupGeOpenWeighted _ _)

end Papers.arxiv_2406_17482
