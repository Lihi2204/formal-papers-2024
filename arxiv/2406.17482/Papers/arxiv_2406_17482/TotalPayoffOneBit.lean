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
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Countable

/-!
# Total Payoff (`TPsupge`): Step-Counter + 1-Bit Sufficiency

This module formalizes the positive results of Section 6 and Appendix E of Bose et al.
(`arXiv:2406.17482`):

- `tpSupGe_safe_memoryless` (`lem:TPsafeML`, `main.tex:566-569, 859-883`): over every finitely
  branching arena, there exists a memoryless strategy `σ_safe` that never leaves the extended
  winning region `W' ⊆ V × ℚ` from any `(v₀, r) ∈ W'`.
- `tpSupGe_open_stepCounterBit` (`lem:TPsupgeHard`, repaired with `A.IsFinitelyBranching`,
  `main.tex:582-586, 902-1008`): over every finitely branching arena, for every `v₀` winning
  `TPsupge` and every `m ≥ 1`, there exists a step-counter + 1-bit strategy winning `O_m` from
  `v₀` that never leaves `W'`. (See `LowerBounds.lean` and `README.md` `## Formalization Notes`
  for a counterexample when `A.IsFinitelyBranching` is omitted.)
- `stepCounterBit_suffices_tpSupGe` (`thm:TPsupge`, `main.tex:554-556, 1010-1044`):
  step-counter + 1-bit strategies suffice for `TPsupge` over finitely branching arenas.
- `stepCounterBit_suffices_tpSupGt_int` and `stepCounterBit_suffices_tpSupGt_boundedDenom`
  (Section 6 Remark, `main.tex:608-614`): step-counter + 1-bit strategies also suffice for
  `TPsupg` over finitely branching arenas with integer weights or bounded-denominator rational
  weights.

## Main results

- `Papers.arxiv_2406_17482.tpSupGe_safe_memoryless`
- `Papers.arxiv_2406_17482.tpSupGe_open_stepCounterBit`
- `Papers.arxiv_2406_17482.stepCounterBit_suffices_tpSupGe`
- `Papers.arxiv_2406_17482.stepCounterBit_suffices_tpSupGt_int`
- `Papers.arxiv_2406_17482.stepCounterBit_suffices_tpSupGt_boundedDenom`

## References

- Sougata Bose, Rasmus Ibsen-Jensen, David Purser, Patrick Totzke, Pierre Vandenhove,
  *The Power of Counting Steps in Quantitative Games*, arXiv:2406.17482 (2024).
-/

public section

namespace Papers.arxiv_2406_17482

open Cslib

/-! ### Extended Winning Region `W'` Helpers -/

private theorem tpWord_singleton (q : ℚ) : tpWord [q] = q := by
  simp [tpWord_eq_sum]

private theorem memoryless_choose_eq_tp {V E C : Type*} {A : Arena V E C}
    (σ : MemorylessStrategy A) {v₁ v₂ : V} (hv : v₁ = v₂)
    (hp₁ : A.owner v₁ = .p1) (hp₂ : A.owner v₂ = .p1) :
    σ.choose v₁ hp₁ = σ.choose v₂ hp₂ := by
  subst hv; rfl

private theorem winningRegionTP_mono {V E : Type*} {A : Arena V E ℚ} {v : V} {r₁ r₂ : ℚ}
    (h : (v, r₁) ∈ A.WinningRegionTP) (hle : r₁ ≤ r₂) : (v, r₂) ∈ A.WinningRegionTP := by
  rw [Arena.mem_winningRegionTP_iff] at h ⊢
  rcases h with ⟨σ, hwin⟩
  refine ⟨σ, ?_⟩
  rw [Strategy.isWinning_iff] at hwin ⊢
  intro ρ hρ
  exact objTPsupGeShift_mono hle (hwin ρ hρ)

private theorem winningRegionTP_zero_iff {V E : Type*} {A : Arena V E ℚ} {v : V} :
    (v, 0) ∈ A.WinningRegionTP ↔ v ∈ A.WinningRegion objTPsupGe := by
  rw [Arena.mem_winningRegionTP_iff, Arena.mem_winningRegion_iff]
  have hshift0 : objTPsupGeShift 0 = objTPsupGe := by
    ext w
    rw [mem_objTPsupGeShift, mem_objTPsupGe]
    simp
  rw [hshift0]

private theorem winningRegionTP_of_consistent {V E : Type*} {A : Arena V E ℚ} {v₀ : V} {r : ℚ}
    {σ : Strategy A v₀} (hwin : σ.IsWinning (objTPsupGeShift r))
    {h : History A v₀} (hc : σ.HistoryConsistent h) :
    (h.target, r + tpWord h.cols) ∈ A.WinningRegionTP := by
  rw [Arena.mem_winningRegionTP_iff]
  refine ⟨σ.shift h, ?_⟩
  rw [Strategy.isWinning_iff]
  intro ρ hρ
  have hcons := σ.playConsistent_prependHistory_of_shift hc hρ
  have hmem := (Strategy.isWinning_iff σ _).1 hwin (Play.prependHistory h ρ) hcons
  rw [Play.col_prependHistory, mem_objTPsupGeShift_append_iff] at hmem
  exact hmem

private theorem winningRegionTP_step_of_p2 {V E : Type*} {A : Arena V E ℚ} {v : V} {r : ℚ}
    (hv : (v, r) ∈ A.WinningRegionTP) (hp2 : A.owner v = .p2) {e : E} (he : A.fromVertex e = v) :
    (A.toVertex e, r + A.col e) ∈ A.WinningRegionTP := by
  rw [Arena.mem_winningRegionTP_iff] at hv
  rcases hv with ⟨σ, hwin⟩
  let h1 : History A v := (History.nil A v).snoc e (by simpa using he)
  have hc1 : σ.HistoryConsistent h1 := by
    rw [Strategy.historyConsistent_snoc_iff]
    refine ⟨σ.historyConsistent_nil, fun hp1 => ?_⟩
    rw [History.target_nil] at hp1
    rw [hp1] at hp2
    cases hp2
  have hres := winningRegionTP_of_consistent hwin hc1
  simpa [h1, tpWord_singleton] using hres

private theorem stepCounterBit_choose_eq {V E C : Type*} {A : Arena V E C}
    (σ : StepCounterBitStrategy A) {v₁ v₂ : V} (hv : v₁ = v₂)
    (hp₁ : A.owner v₁ = .p1) (hp₂ : A.owner v₂ = .p1)
    {s₁ s₂ : ℕ} (hs : s₁ = s₂) {b₁ b₂ : Bool} (hb : b₁ = b₂) :
    σ.choose v₁ hp₁ s₁ b₁ = σ.choose v₂ hp₂ s₂ b₂ := by
  subst hv; subst hs; subst hb; rfl

private theorem evalMem_eq_of_memUpdate_agree {V E C F : Type*} {A : Arena V E C} {v₀ : V}
    {σ₁ σ₂ : StepCounterMemStrategy A F} {k : ℕ}
    (hinit : σ₁.init = σ₂.init)
    (hupd : ∀ s < k, ∀ f e, σ₁.memUpdate s f e = σ₂.memUpdate s f e)
    {h : History A v₀} (hlen : h.length ≤ k) :
    σ₁.evalMem h = σ₂.evalMem h := by
  induction h using History.recSnoc with
  | hnil => simpa using hinit
  | hsnoc h e he ih =>
    rw [History.length_snoc] at hlen
    rw [StepCounterMemStrategy.evalMem_snoc, StepCounterMemStrategy.evalMem_snoc,
      ih (by omega), hupd h.length (by omega)]

private theorem historyConsistent_of_stepCounterMem_agree {V E C F : Type*} {A : Arena V E C}
    {v₀ : V} {σ₁ σ₂ : StepCounterMemStrategy A F} {k : ℕ}
    (hinit : σ₁.init = σ₂.init)
    (hupd : ∀ s, s + 1 < k → ∀ f e, σ₁.memUpdate s f e = σ₂.memUpdate s f e)
    (hch : ∀ v hp s f, s < k → σ₁.choose v hp s f = σ₂.choose v hp s f)
    {h : History A v₀} (hlen : h.length ≤ k)
    (hc : (σ₁.toStrategy v₀).HistoryConsistent h) :
    (σ₂.toStrategy v₀).HistoryConsistent h := by
  rw [Strategy.historyConsistent_iff] at hc ⊢
  intro n hn hp
  have h1 := hc n hn hp
  rw [StepCounterMemStrategy.toStrategy_choose] at h1 ⊢
  have hlt : (h.take n).length < k := by
    rw [History.length_take]
    rw [History.length_eq] at hlen ⊢
    omega
  have hmem : σ₁.evalMem (h.take n) = σ₂.evalMem (h.take n) := by
    refine evalMem_eq_of_memUpdate_agree (k := k - 1) hinit (fun s hs => hupd s (by omega)) ?_
    omega
  rw [h1, hmem, hch _ hp _ _ hlt]

private theorem strategy_family_tp_choose_eq {V E : Type*} {A : Arena V E ℚ}
    (F : (vr : V × ℚ) → vr ∈ A.WinningRegionTP → Strategy A vr.1)
    {u₁ u₂ : V} (hu : u₁ = u₂) {r₁ r₂ : ℚ} (hr : r₁ = r₂)
    (hP₁ : (u₁, r₁) ∈ A.WinningRegionTP) (hP₂ : (u₂, r₂) ∈ A.WinningRegionTP)
    {h₁ : History A u₁} {h₂ : History A u₂} (he : h₁.edges = h₂.edges)
    (hp₁ : A.owner h₁.target = .p1) (hp₂ : A.owner h₂.target = .p1) :
    (F (u₁, r₁) hP₁).choose h₁ hp₁ = (F (u₂, r₂) hP₂).choose h₂ hp₂ := by
  subst hu; subst hr
  exact (F (u₁, r₁) hP₁).choose_congr (History.ext he) hp₁ hp₂

private theorem play_take_take_tp {V E C : Type*} {A : Arena V E C} {v₀ : V}
    (ρ : Play A v₀) {k n : ℕ} (h : k ≤ n) :
    (ρ.take n).take k = ρ.take k := by
  refine History.ext ?_
  rw [History.edges_take, Play.edges_take, Play.edges_take, ωSequence.take_take,
    Nat.min_eq_right h]

/-! ### Lemma `lem:TPsafeML` (`main.tex:566-569, 859-883`) -/

/-- **Lemma `lem:TPsafeML`** (`main.tex:566-569, 859-883`): over every finitely branching arena
`A`, there exists a memoryless strategy `σ_safe` such that for every `(v₀, r) ∈ W'`, `σ_safe`
never leaves `W'` from `v₀` with initial accumulated weight `r`. -/
theorem tpSupGe_safe_memoryless {V E : Type*} {A : Arena V E ℚ}
    (hfb : A.IsFinitelyBranching) :
    ∃ σ_safe : MemorylessStrategy A,
      ∀ v₀ : V, ∀ r : ℚ, (v₀, r) ∈ A.WinningRegionTP →
        (σ_safe.toStrategy v₀).NeverLeavesTP r := by
  classical
  have hex_edge : ∀ (v : V), A.owner v = .p1 →
      ∃ e : E, A.fromVertex e = v ∧
        ∀ r : ℚ, (v, r) ∈ A.WinningRegionTP →
          (A.toVertex e, r + A.col e) ∈ A.WinningRegionTP := by
    intro v hp
    let Rv : Set ℚ := { r : ℚ | (v, r) ∈ A.WinningRegionTP }
    by_cases hne : Rv.Nonempty
    · have hne_sub : Nonempty Rv := hne.to_subtype
      obtain ⟨a, ha_surj⟩ := exists_surjective_nat Rv
      let q : ℕ → Rv := Nat.rec (a 0) (fun n prev =>
        if (a (n + 1)).1 ≤ prev.1 then a (n + 1) else prev)
      have hq_le_a : ∀ n : ℕ, (q n).1 ≤ (a n).1 := by
        intro n
        cases n with
        | zero => exact le_rfl
        | succ n =>
          change (if (a (n + 1)).1 ≤ (q n).1 then a (n + 1) else q n).1 ≤ (a (n + 1)).1
          split_ifs with h
          · exact le_rfl
          · exact le_of_not_ge h
      have hq_anti : ∀ {m n : ℕ}, m ≤ n → (q n).1 ≤ (q m).1 := by
        intro m n hle
        induction hle with
        | refl => exact le_rfl
        | @step n hle ih =>
          have hstep : (q (n + 1)).1 ≤ (q n).1 := by
            change (if (a (n + 1)).1 ≤ (q n).1 then a (n + 1) else q n).1 ≤ (q n).1
            split_ifs with h
            · exact h
            · exact le_rfl
          exact le_trans hstep ih
      let stratN : ℕ → Strategy A v := fun n =>
        Classical.choose ((Arena.mem_winningRegionTP_iff A (v, (q n).1)).1 (q n).2)
      have hstratN_win : ∀ n : ℕ, (stratN n).IsWinning (objTPsupGeShift (q n).1) :=
        fun n => Classical.choose_spec ((Arena.mem_winningRegionTP_iff A (v, (q n).1)).1 (q n).2)
      let edgeN : ℕ → A.outEdges v := fun n =>
        ⟨(stratN n).choose (History.nil A v) (by simpa using hp),
          (Arena.mem_outEdges A).2
            (((stratN n).choose_valid (History.nil A v) (by simpa using hp)).trans
              (History.target_nil))⟩
      have : Finite (A.outEdges v) := ((Arena.isFinitelyBranching_iff A).1 hfb v).to_subtype
      obtain ⟨e_safe, T, hT_inf, _, hT_eq⟩ :=
        infinite_pigeonhole_principle edgeN Set.infinite_univ
      refine ⟨e_safe.1, (Arena.mem_outEdges A).1 e_safe.2, fun r hr => ?_⟩
      obtain ⟨N, hN⟩ := ha_surj ⟨r, hr⟩
      have hex_n : ∃ n ∈ T, N ≤ n := by
        by_contra hno
        push Not at hno
        have hsub : T ⊆ (Finset.range N : Set ℕ) := fun n hn => by
          simpa using hno n hn
        exact hT_inf ((Finset.finite_toSet _).subset hsub)
      rcases hex_n with ⟨n, hnT, hNn⟩
      have he_eq : (stratN n).choose (History.nil A v) (by simpa using hp) = e_safe.1 :=
        congrArg Subtype.val (hT_eq n hnT)
      let h1 : History A v := (History.nil A v).snoc e_safe.1 (by
        rw [History.target_nil]; exact (Arena.mem_outEdges A).1 e_safe.2)
      have hc1 : (stratN n).HistoryConsistent h1 := by
        rw [Strategy.historyConsistent_snoc_iff]
        exact ⟨(stratN n).historyConsistent_nil, fun _ => he_eq.symm⟩
      have hwin_q : (A.toVertex e_safe.1, (q n).1 + A.col e_safe.1) ∈ A.WinningRegionTP := by
        simpa [h1, tpWord_singleton] using winningRegionTP_of_consistent (hstratN_win n) hc1
      have hqr : (q n).1 ≤ r := by
        have h1' : (q n).1 ≤ (q N).1 := hq_anti hNn
        have h2' : (q N).1 ≤ (a N).1 := hq_le_a N
        have h3' : (a N).1 = r := congrArg Subtype.val hN
        linarith
      exact winningRegionTP_mono hwin_q (by linarith)
    · refine ⟨Classical.choose (A.nonblocking v), Classical.choose_spec (A.nonblocking v),
        fun r hr => (hne ⟨r, hr⟩).elim⟩
  let σ_safe : MemorylessStrategy A :=
    { choose := fun v hp => Classical.choose (hex_edge v hp)
      choose_valid := fun v hp => (Classical.choose_spec (hex_edge v hp)).1 }
  have hsafe_step : ∀ v hp r, (v, r) ∈ A.WinningRegionTP →
      (A.toVertex (σ_safe.choose v hp), r + A.col (σ_safe.choose v hp)) ∈ A.WinningRegionTP :=
    fun v hp => (Classical.choose_spec (hex_edge v hp)).2
  refine ⟨σ_safe, fun v₀ r hvr => ?_⟩
  rw [Strategy.neverLeavesTP_iff]
  intro h hc
  induction h using History.recSnoc with
  | hnil =>
    simpa [History.target_nil, History.cols_nil, tpWord_nil] using hvr
  | hsnoc h e he ih =>
    rw [Strategy.historyConsistent_snoc_iff] at hc
    have hcur := ih hc.1
    rw [History.target_snoc, History.cols_snoc, tpWord_append, tpWord_singleton, ← add_assoc]
    by_cases hp : A.owner h.target = .p1
    · have hed := hc.2 hp
      rw [MemorylessStrategy.toStrategy_choose] at hed
      rw [hed]
      exact hsafe_step h.target hp _ hcur
    · have hp2 : A.owner h.target = .p2 := by
        cases ho : A.owner h.target <;> simp_all
      exact winningRegionTP_step_of_p2 hcur hp2 he

/-! ### Lemma `lem:TPsupgeHard` (`main.tex:582-586, 902-1008`) -/

private theorem tpSupGe_open_stepCounterBit_extending {V E : Type*} {A : Arena V E ℚ}
    (hfb : A.IsFinitelyBranching) {v₀ : V} (σ' : Strategy A v₀) (hwin' : σ'.IsWinning objTPsupGe)
    (σ₀ : StepCounterBitStrategy A) (k₀ : ℕ)
    (hinit₀ : σ₀.init = false)
    (hreset₀ : 0 < k₀ → ∀ b e, σ₀.memUpdate (k₀ - 1) b e = false)
    (hext : ∀ (h : History A v₀) (hp : A.owner h.target = .p1),
      h.length < k₀ → σ'.choose h hp = (σ₀.toStrategy v₀).choose h hp)
    {m : ℕ} (hm : k₀ + 1 ≤ m) :
    ∃ σ : StepCounterBitStrategy A,
      σ.init = false ∧
      (∀ s < k₀, ∀ b e, σ.memUpdate s b e = σ₀.memUpdate s b e) ∧
      (∀ v hp s b, s < k₀ → σ.choose v hp s b = σ₀.choose v hp s b) ∧
      (σ.toStrategy v₀).IsWinning (objTPsupGeOpen m) ∧
      (σ.toStrategy v₀).NeverLeavesTP 0 := by
  classical
  have hm1 : 1 ≤ m := by omega
  obtain ⟨σ_safe, hsafe⟩ := tpSupGe_safe_memoryless hfb
  have hsafe_one : ∀ v hp r, (v, r) ∈ A.WinningRegionTP →
      (A.toVertex (σ_safe.choose v hp), r + A.col (σ_safe.choose v hp)) ∈ A.WinningRegionTP := by
    intro v hp r hvr
    let h1 : History A v :=
      (History.nil A v).snoc (σ_safe.choose v hp) (by
        rw [History.target_nil]; exact σ_safe.choose_valid v hp)
    have hc1 : (σ_safe.toStrategy v).HistoryConsistent h1 := by
      rw [Strategy.historyConsistent_snoc_iff]
      refine ⟨Strategy.historyConsistent_nil _, fun hp' => ?_⟩
      rw [MemorylessStrategy.toStrategy_choose]
      exact memoryless_choose_eq_tp σ_safe History.target_nil.symm hp hp'
    have hnl := (Strategy.neverLeavesTP_iff _ _).1 (hsafe v r hvr) h1 hc1
    simpa [h1, tpWord_singleton] using hnl
  let S : V → ℕ → Set (History A v₀) := fun v s =>
    { h' : History A v₀ | σ'.HistoryConsistent h' ∧ h'.length = s ∧ h'.target = v }
  have hS_fin : ∀ v s, (S v s).Finite := fun v s =>
    (History.finite_of_length hfb v₀ s).subset (fun _ hh => hh.2.1)
  have hS_min : ∀ v s, (S v s).Nonempty →
      ∃ h₀ ∈ S v s, ∀ h' ∈ S v s, PrefixPreorder (objTPsupGeOpen m) h₀.cols h'.cols := by
    intro v s hne
    refine exists_min_of_finite_total_preorder (hS_fin v s) hne
      (fun x _ => prefixPreorder_refl _ x.cols)
      (fun _ _ _ _ _ _ => prefixPreorder_trans)
      (fun x hx y hy => (isStepMonotonic_iff _).1 (isStepMonotonic_objTPsupGeOpen hm1) x.cols y.cols
        (by rw [History.length_cols, History.length_cols, hx.2.1, hy.2.1]))
  let hMin : (v : V) → (s : ℕ) → (S v s).Nonempty → History A v₀ :=
    fun v s hne => Classical.choose (hS_min v s hne)
  have hMin_eq : ∀ {v₁ v₂ : V} (hv : v₁ = v₂) (s : ℕ)
      (hne₁ : (S v₁ s).Nonempty) (hne₂ : (S v₂ s).Nonempty),
      hMin v₁ s hne₁ = hMin v₂ s hne₂ := by
    rintro v₁ v₂ rfl s hne₁ hne₂; rfl
  have hMin_mem : ∀ v s hne, hMin v s hne ∈ S v s :=
    fun v s hne => (Classical.choose_spec (hS_min v s hne)).1
  have hMin_le : ∀ v s hne, ∀ h' ∈ S v s,
      PrefixPreorder (objTPsupGeOpen m) (hMin v s hne).cols h'.cols :=
    fun v s hne => (Classical.choose_spec (hS_min v s hne)).2
  let σ : StepCounterBitStrategy A :=
    { init := false
      memUpdate := fun s b e =>
        if s < k₀ then σ₀.memUpdate s b e
        else if b then true
        else if hne : (S (A.fromVertex e) s).Nonempty then
          decide (AlreadySatisfies (objTPsupGeOpen m)
            ((hMin (A.fromVertex e) s hne).cols ++ [A.col e]))
        else false
      choose := fun v hp s b =>
        if s < k₀ then σ₀.choose v hp s b
        else if b then σ_safe.choose v hp
        else if hne : (S v s).Nonempty then
          σ'.choose (hMin v s hne) (by rw [(hMin_mem v s hne).2.2]; exact hp)
        else σ_safe.choose v hp
      choose_valid := fun v hp s b => by
        split_ifs with hlt hb hne
        · exact σ₀.choose_valid v hp s b
        · exact σ_safe.choose_valid v hp
        · exact (σ'.choose_valid (hMin v s hne) (by
            rw [(hMin_mem v s hne).2.2]; exact hp)).trans (hMin_mem v s hne).2.2
        · exact σ_safe.choose_valid v hp }
  have hupd_agree : ∀ s < k₀, ∀ b e, σ.memUpdate s b e = σ₀.memUpdate s b e :=
    fun s hs b e => by simp [σ, hs]
  have hch_agree : ∀ v hp s b, s < k₀ → σ.choose v hp s b = σ₀.choose v hp s b :=
    fun v hp s b hs => by simp [σ, hs]
  have hwin'_shift0 : σ'.IsWinning (objTPsupGeShift 0) := by
    have hshift0 : objTPsupGeShift 0 = objTPsupGe := by
      ext w; rw [mem_objTPsupGeShift, mem_objTPsupGe]; simp
    rwa [hshift0]
  have hpre_σ' : ∀ h : History A v₀, (σ.toStrategy v₀).HistoryConsistent h → h.length ≤ k₀ →
      σ'.HistoryConsistent h := by
    intro h hc hlen
    have hc₀ : (σ₀.toStrategy v₀).HistoryConsistent h :=
      historyConsistent_of_stepCounterMem_agree hinit₀.symm
        (fun s hs => hupd_agree s (by omega)) hch_agree hlen hc
    rw [Strategy.historyConsistent_iff] at hc₀ ⊢
    intro n hn hp
    have hlt : (h.take n).length < k₀ := by
      rw [History.length_take]
      rw [History.length_eq] at hlen ⊢
      omega
    rw [hext (h.take n) hp hlt]
    exact hc₀ n hn hp
  have hbit_at_k0 : ∀ h : History A v₀, h.length = k₀ → σ.evalMem h = false := by
    intro h hlen
    cases k₀ with
    | zero =>
      rw [History.length_eq] at hlen
      have hnil : h = History.nil A v₀ :=
        History.ext (by rw [History.edges_nil]; exact List.eq_nil_of_length_eq_zero hlen)
      rw [hnil, StepCounterMemStrategy.evalMem_nil]
    | succ k' =>
      have hne_edges : h.edges ≠ [] := by
        intro he
        rw [History.length_eq, he] at hlen
        simp at hlen
      let init := h.edges.dropLast
      let last := h.edges.getLast hne_edges
      have heq_edges : h.edges = init ++ [last] := (List.dropLast_append_getLast hne_edges).symm
      have hval := (A.isValidHistory_append_singleton_iff v₀ init last).1 (heq_edges ▸ h.valid)
      let hpre : History A v₀ := ⟨init, hval.1⟩
      have hh_eq : h = hpre.snoc last (by rw [History.target_eq]; exact hval.2) :=
        History.ext (by rw [History.edges_snoc]; exact heq_edges)
      have hpre_len : hpre.length = k' := by
        have := congrArg List.length heq_edges
        rw [History.length_eq] at hlen ⊢
        change init.length = k'
        simp only [List.length_append, List.length_singleton] at this
        omega
      rw [hh_eq, StepCounterMemStrategy.evalMem_snoc, hpre_len]
      have hlt : k' < k' + 1 := Nat.lt_succ_self k'
      rw [hupd_agree k' hlt]
      exact hreset₀ (Nat.succ_pos k') _ _
  have hinv : ∀ h : History A v₀, (σ.toStrategy v₀).HistoryConsistent h →
      (h.target, tpWord h.cols) ∈ A.WinningRegionTP ∧
      (k₀ ≤ h.length →
        (σ.evalMem h = false →
          (∃ h' ∈ S h.target h.length, PrefixPreorder (objTPsupGeOpen m) h'.cols h.cols) ∧
          (∀ hne : (S h.target h.length).Nonempty,
            tpWord (hMin h.target h.length hne).cols ≤ tpWord h.cols)) ∧
        (σ.evalMem h = true → AlreadySatisfies (objTPsupGeOpen m) h.cols)) := by
    intro h hc
    induction h using History.recSnoc with
    | hnil =>
      have h0 : (v₀, 0) ∈ A.WinningRegionTP := by
        have := winningRegionTP_of_consistent hwin'_shift0 σ'.historyConsistent_nil
        simpa [History.target_nil, History.cols_nil, tpWord_nil] using this
      refine ⟨by simpa [History.target_nil, History.cols_nil, tpWord_nil] using h0, fun hk0 => ?_⟩
      have hk0_eq : k₀ = 0 := by rw [History.length_nil] at hk0; omega
      have hnil_mem : History.nil A v₀ ∈ S (History.nil A v₀).target (History.nil A v₀).length :=
        ⟨σ'.historyConsistent_nil, rfl, rfl⟩
      constructor
      · intro _
        refine ⟨⟨History.nil A v₀, hnil_mem, prefixPreorder_refl _ _⟩, fun hne => ?_⟩
        have hpre := hMin_le _ _ hne _ hnil_mem
        have hlen_eq : (hMin _ _ hne).cols.length = (History.nil A v₀).cols.length := by
          rw [History.length_cols, History.length_cols, (hMin_mem _ _ hne).2.1]
        rw [prefixPreorder_objTPsupGeOpen_iff hm1 hlen_eq] at hpre
        have hnot_sat : ¬ AlreadySatisfies (objTPsupGeOpen m) (History.nil A v₀).cols :=
          not_alreadySatisfies_objTPsupGeOpen_of_length_lt hm1 (by simp; omega)
        exact (hpre.resolve_left hnot_sat).2
      · intro htr
        rw [StepCounterMemStrategy.evalMem_nil] at htr
        cases htr
    | hsnoc h e he ih =>
      rw [Strategy.historyConsistent_snoc_iff] at hc
      rcases ih hc.1 with ⟨hwin_h, hge_h⟩
      by_cases hlen_lt : h.length + 1 ≤ k₀
      · have hσ'_snoc : σ'.HistoryConsistent (h.snoc e he) :=
          hpre_σ' (h.snoc e he) ((Strategy.historyConsistent_snoc_iff _ _ _ _).2 hc)
            (by simpa [History.length_snoc] using hlen_lt)
        have hwin_snoc : ((h.snoc e he).target, tpWord (h.snoc e he).cols) ∈ A.WinningRegionTP := by
          simpa using winningRegionTP_of_consistent hwin'_shift0 hσ'_snoc
        refine ⟨hwin_snoc, fun hk0_le => ?_⟩
        rw [History.length_snoc] at hk0_le
        have hlen_eq_k0 : (h.snoc e he).length = k₀ := by rw [History.length_snoc]; omega
        have hbit0 : σ.evalMem (h.snoc e he) = false := hbit_at_k0 (h.snoc e he) hlen_eq_k0
        have hmem_S : h.snoc e he ∈ S (h.snoc e he).target (h.snoc e he).length :=
          ⟨hσ'_snoc, rfl, rfl⟩
        constructor
        · intro _
          refine ⟨⟨h.snoc e he, hmem_S, prefixPreorder_refl _ _⟩, fun hne => ?_⟩
          have hpre := hMin_le _ _ hne _ hmem_S
          have hlen_c : (hMin _ _ hne).cols.length = (h.snoc e he).cols.length := by
            rw [History.length_cols, History.length_cols, (hMin_mem _ _ hne).2.1]
          rw [prefixPreorder_objTPsupGeOpen_iff hm1 hlen_c] at hpre
          have hnot_sat : ¬ AlreadySatisfies (objTPsupGeOpen m) (h.snoc e he).cols :=
            not_alreadySatisfies_objTPsupGeOpen_of_length_lt hm1
              (by rw [History.length_cols, hlen_eq_k0]; omega)
          exact (hpre.resolve_left hnot_sat).2
        · intro htr
          rw [hbit0] at htr; cases htr
      · have hk0_le_h : k₀ ≤ h.length := by omega
        have hnotlt : ¬ h.length < k₀ := by omega
        rcases hge_h hk0_le_h with ⟨hbit0_h, hbit1_h⟩
        cases hb : σ.evalMem h with
        | true =>
          have hsat_h : AlreadySatisfies (objTPsupGeOpen m) h.cols := hbit1_h hb
          have hsat_snoc : AlreadySatisfies (objTPsupGeOpen m) (h.snoc e he).cols := by
            rw [History.cols_snoc]
            exact alreadySatisfies_append hsat_h [A.col e]
          have hbit_snoc : σ.evalMem (h.snoc e he) = true := by
            rw [StepCounterMemStrategy.evalMem_snoc, hb]
            simp [σ, hnotlt]
          have hwin_snoc : ((h.snoc e he).target, tpWord (h.snoc e he).cols) ∈
              A.WinningRegionTP := by
            rw [History.target_snoc, History.cols_snoc, tpWord_append, tpWord_singleton]
            by_cases hp : A.owner h.target = .p1
            · have hed := hc.2 hp
              rw [StepCounterMemStrategy.toStrategy_choose, hb] at hed
              have hed' : e = σ_safe.choose h.target hp := by simpa [σ, hnotlt] using hed
              rw [hed']
              exact hsafe_one h.target hp _ hwin_h
            · have hp2 : A.owner h.target = .p2 := by
                cases ho : A.owner h.target <;> simp_all
              exact winningRegionTP_step_of_p2 hwin_h hp2 he
          refine ⟨hwin_snoc, fun _ => ⟨fun hf => (by rw [hbit_snoc] at hf; cases hf),
            fun _ => hsat_snoc⟩⟩
        | false =>
          rcases hbit0_h hb with ⟨⟨h', hh'S, hh'pre⟩, htp_le_all⟩
          have hne_h : (S h.target h.length).Nonempty := ⟨h', hh'S⟩
          let h₀ := hMin h.target h.length hne_h
          have h₀_mem : h₀ ∈ S h.target h.length := hMin_mem h.target h.length hne_h
          have h₀_pre : PrefixPreorder (objTPsupGeOpen m) h₀.cols h.cols :=
            prefixPreorder_trans (hMin_le h.target h.length hne_h h' hh'S) hh'pre
          have h₀_tp : tpWord h₀.cols ≤ tpWord h.cols := htp_le_all hne_h
          have he₀ : A.fromVertex e = h₀.target := by rw [h₀_mem.2.2]; exact he
          have h₀_snoc_cons : σ'.HistoryConsistent (h₀.snoc e he₀) := by
            rw [Strategy.historyConsistent_snoc_iff]
            refine ⟨h₀_mem.1, fun hp₀ => ?_⟩
            have hp : A.owner h.target = .p1 := by rwa [← h₀_mem.2.2]
            have hed := hc.2 hp
            rw [StepCounterMemStrategy.toStrategy_choose, hb] at hed
            have hed' : e = σ'.choose h₀ (by rw [h₀_mem.2.2]; exact hp) := by
              simpa [σ, hnotlt, hne_h, h₀] using hed
            exact hed'
          have h₀_snoc_S : h₀.snoc e he₀ ∈ S (h.snoc e he).target (h.snoc e he).length :=
            ⟨h₀_snoc_cons, by simp [h₀_mem.2.1], by simp⟩
          have hwin_snoc : ((h.snoc e he).target, tpWord (h.snoc e he).cols) ∈
              A.WinningRegionTP := by
            have h0w := winningRegionTP_of_consistent hwin'_shift0 h₀_snoc_cons
            simp only [zero_add, History.target_snoc, History.cols_snoc, tpWord_append,
              tpWord_singleton] at h0w ⊢
            exact winningRegionTP_mono h0w (by linarith)
          have hpre_snoc : PrefixPreorder (objTPsupGeOpen m) (h₀.snoc e he₀).cols
              (h.snoc e he).cols := by
            rw [History.cols_snoc, History.cols_snoc]
            exact prefixPreorder_append_right h₀_pre [A.col e]
          have hbit_eval : σ.evalMem (h.snoc e he) =
              decide (AlreadySatisfies (objTPsupGeOpen m) (h₀.cols ++ [A.col e])) := by
            rw [StepCounterMemStrategy.evalMem_snoc, hb]
            have hne_fe : (S (A.fromVertex e) h.length).Nonempty := by rw [he]; exact hne_h
            have hmin_eq : hMin (A.fromVertex e) h.length hne_fe = h₀ :=
              hMin_eq he h.length hne_fe hne_h
            simp only [σ, hnotlt, ↓reduceIte, Bool.false_eq_true, hne_fe, ↓reduceDIte, hmin_eq]
          refine ⟨hwin_snoc, fun _ => ?_⟩
          constructor
          · intro hbit_f
            have hnot_sat0 : ¬ AlreadySatisfies (objTPsupGeOpen m) (h₀.snoc e he₀).cols := by
              rw [History.cols_snoc]
              rw [hbit_eval, decide_eq_false_iff_not] at hbit_f
              exact hbit_f
            refine ⟨⟨h₀.snoc e he₀, h₀_snoc_S, hpre_snoc⟩, fun hne_snoc => ?_⟩
            have hmin_pre := hMin_le _ _ hne_snoc _ h₀_snoc_S
            have hlen_c : (hMin (h.snoc e he).target (h.snoc e he).length hne_snoc).cols.length =
                (h₀.snoc e he₀).cols.length := by
              rw [History.length_cols, History.length_cols, (hMin_mem _ _ hne_snoc).2.1,
                History.length_snoc, History.length_snoc, h₀_mem.2.1]
            rw [prefixPreorder_objTPsupGeOpen_iff hm1 hlen_c] at hmin_pre
            have htp1 : tpWord (hMin _ _ hne_snoc).cols ≤ tpWord (h₀.snoc e he₀).cols :=
              (hmin_pre.resolve_left hnot_sat0).2
            rw [History.cols_snoc, tpWord_append, tpWord_singleton] at htp1 ⊢
            linarith
          · intro hbit_t
            have hsat0 : AlreadySatisfies (objTPsupGeOpen m) (h₀.snoc e he₀).cols := by
              rw [History.cols_snoc]
              rw [hbit_eval, decide_eq_true_eq] at hbit_t
              exact hbit_t
            exact alreadySatisfies_of_prefixPreorder hsat0 hpre_snoc
  have hwin'_m : σ'.IsWinning (objTPsupGeOpen m) := by
    rw [Strategy.isWinning_iff]
    intro ρ hρ
    have hmem := (Strategy.isWinning_iff σ' objTPsupGe).1 hwin' ρ hρ
    exact (mem_objTPsupGe_iff_open ρ.col).1 hmem m hm1
  obtain ⟨K, hK⟩ := konig_open_winning hfb (isOpen_objTPsupGeOpen m) hwin'_m
  let K' := max K k₀
  have hwin_σ : (σ.toStrategy v₀).IsWinning (objTPsupGeOpen m) := by
    rw [Strategy.isWinning_iff]
    intro ρ hρ
    have hc_K : (σ.toStrategy v₀).HistoryConsistent (ρ.take (K' + 1)) :=
      ((σ.toStrategy v₀).playConsistent_iff_forall_take ρ).1 hρ (K' + 1)
    have hsat_K : AlreadySatisfies (objTPsupGeOpen m) (ρ.take (K' + 1)).cols := by
      have hk0_le : k₀ ≤ (ρ.take (K' + 1)).length := by
        rw [Play.length_take]
        have : k₀ ≤ K' := le_max_right K k₀
        omega
      cases hb : σ.evalMem (ρ.take (K' + 1)) with
      | true =>
        exact ((hinv (ρ.take (K' + 1)) hc_K).2 hk0_le).2 hb
      | false =>
        rcases (((hinv (ρ.take (K' + 1)) hc_K).2 hk0_le).1 hb).1 with
          ⟨h', hh'S, hh'pre⟩
        have hsat' : AlreadySatisfies (objTPsupGeOpen m) h'.cols :=
          hK h' hh'S.1 (by
            have : K ≤ K' := le_max_left K k₀
            rw [hh'S.2.1, Play.length_take]
            omega)
        exact alreadySatisfies_of_prefixPreorder hsat' hh'pre
    have hsplit : ρ.col = (ρ.take (K' + 1)).cols ++ω ρ.col.drop (K' + 1) := by
      rw [Play.cols_take, ωSequence.append_take_drop]
    rw [hsplit]
    exact (alreadySatisfies_iff _ _).1 hsat_K (ρ.col.drop (K' + 1))
  have hnl_σ : (σ.toStrategy v₀).NeverLeavesTP 0 := by
    rw [Strategy.neverLeavesTP_iff]
    intro h hc
    simpa using (hinv h hc).1
  exact ⟨σ, rfl, hupd_agree, hch_agree, hwin_σ, hnl_σ⟩

/-- **Lemma `lem:TPsupgeHard`** (repaired with `hfb : A.IsFinitelyBranching`,
`main.tex:582-586, 902-1008`): over any finitely branching arena `A`, if `v₀` is in the winning
region for `TPsupge`, then for every `m ≥ 1` there exists a step-counter + 1-bit strategy `σ_m`
winning the open sub-objective `O_m = objTPsupGeOpen m` from `v₀` that never leaves `W'`. -/
theorem tpSupGe_open_stepCounterBit {V E : Type*} {A : Arena V E ℚ}
    (hfb : A.IsFinitelyBranching) {v₀ : V} (hv₀ : v₀ ∈ A.WinningRegion objTPsupGe)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ σ : StepCounterBitStrategy A,
      (σ.toStrategy v₀).IsWinning (objTPsupGeOpen m) ∧
      (σ.toStrategy v₀).NeverLeavesTP 0 := by
  classical
  rw [Arena.mem_winningRegion_iff] at hv₀
  rcases hv₀ with ⟨σ', hwin'⟩
  let dummy : StepCounterBitStrategy A :=
    { init := false
      memUpdate := fun _ _ _ => false
      choose := fun v _ _ _ => Classical.choose (A.nonblocking v)
      choose_valid := fun v _ _ _ => Classical.choose_spec (A.nonblocking v) }
  obtain ⟨σ, _, _, _, hwin, hnl⟩ := tpSupGe_open_stepCounterBit_extending hfb σ' hwin' dummy 0
    rfl (fun h => absurd h (Nat.lt_irrefl 0)) (fun _ _ h => absurd h (Nat.not_lt_zero _)) hm
  exact ⟨σ, hwin, hnl⟩

/-! ### Theorem `thm:TPsupge` (`main.tex:554-556, 1010-1044`) -/

private structure BitStage {V E : Type*} (A : Arena V E ℚ) (v₀ : V) (r : ℕ) where
  bound : ℕ
  strat : StepCounterBitStrategy A
  init_false : strat.init = false
  resetBit : 0 < bound → ∀ b e, strat.memUpdate (bound - 1) b e = false
  neverLeaves : ∀ h : History A v₀, (strat.toStrategy v₀).HistoryConsistent h →
    h.length ≤ bound → (h.target, tpWord h.cols) ∈ A.WinningRegionTP
  sat : 0 < r → ∀ h : History A v₀, (strat.toStrategy v₀).HistoryConsistent h →
    bound ≤ h.length → AlreadySatisfies (objTPsupGeOpen r) h.cols

/-- **Theorem `thm:TPsupge`** (`main.tex:554-556, 1010-1044`): step-counter + 1-bit strategies
suffice for `TPsupge` over every finitely branching arena. -/
theorem stepCounterBit_suffices_tpSupGe {V E : Type*} {A : Arena V E ℚ}
    (hfb : A.IsFinitelyBranching) {v₀ : V} (hv₀ : v₀ ∈ A.WinningRegion objTPsupGe) :
    ∃ σ : StepCounterBitStrategy A, (σ.toStrategy v₀).IsWinning objTPsupGe := by
  classical
  let winTP : (vr : V × ℚ) → vr ∈ A.WinningRegionTP → Strategy A vr.1 :=
    fun vr hvr => Classical.choose ((Arena.mem_winningRegionTP_iff A vr).1 hvr)
  have hwinTP : ∀ vr hvr, (winTP vr hvr).IsWinning (objTPsupGeShift vr.2) :=
    fun vr hvr => Classical.choose_spec ((Arena.mem_winningRegionTP_iff A vr).1 hvr)
  let baseStrat : StepCounterBitStrategy A :=
    { init := false
      memUpdate := fun _ _ _ => false
      choose := fun v _ _ _ => Classical.choose (A.nonblocking v)
      choose_valid := fun v _ _ _ => Classical.choose_spec (A.nonblocking v) }
  let stage0 : BitStage A v₀ 0 :=
    { bound := 0
      strat := baseStrat
      init_false := rfl
      resetBit := fun h => absurd h (Nat.lt_irrefl 0)
      neverLeaves := fun h _ hlen => by
        rw [History.length_eq] at hlen
        have hnil : h = History.nil A v₀ :=
          History.ext (by
            rw [History.edges_nil]
            exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))
        rw [hnil, History.target_nil, History.cols_nil, tpWord_nil]
        exact winningRegionTP_zero_iff.2 hv₀
      sat := fun h => absurd h (Nat.lt_irrefl 0) }
  have hnext : ∀ (r : ℕ) (st : BitStage A v₀ r),
      ∃ st' : BitStage A v₀ (r + 1),
        st.bound < st'.bound ∧
        (∀ s < st.bound, ∀ b e, st'.strat.memUpdate s b e = st.strat.memUpdate s b e) ∧
        (∀ v hp s b, s < st.bound → st'.strat.choose v hp s b = st.strat.choose v hp s b) := by
    intro r st
    let σ' : Strategy A v₀ :=
      { choose := fun h hp =>
          if h.length < st.bound then
            (st.strat.toStrategy v₀).choose h hp
          else if hc : (st.strat.toStrategy v₀).HistoryConsistent (h.take st.bound) then
            let pre := h.take st.bound
            have hvr : (pre.target, tpWord pre.cols) ∈ A.WinningRegionTP :=
              st.neverLeaves pre hc (by simp [pre])
            (winTP (pre.target, tpWord pre.cols) hvr).choose (h.drop st.bound) (by
              rw [History.target_drop]; exact hp)
          else
            Classical.choose (A.nonblocking h.target)
        choose_valid := fun h hp => by
          split_ifs with hlt hc
          · exact (st.strat.toStrategy v₀).choose_valid h hp
          · let pre := h.take st.bound
            have hvr : (pre.target, tpWord pre.cols) ∈ A.WinningRegionTP :=
              st.neverLeaves pre hc (by simp [pre])
            exact ((winTP (pre.target, tpWord pre.cols) hvr).choose_valid (h.drop st.bound) (by
              rw [History.target_drop]; exact hp)).trans (History.target_drop h st.bound)
          · exact Classical.choose_spec (A.nonblocking h.target) }
    have hσ'_win : σ'.IsWinning objTPsupGe := by
      rw [Strategy.isWinning_iff]
      intro ρ hρ
      have hpre_cons : (st.strat.toStrategy v₀).HistoryConsistent (ρ.take st.bound) := by
        rw [Strategy.historyConsistent_iff]
        intro n hn hp
        have hlt : n < st.bound := by
          have : (ρ.take st.bound).edges.length = st.bound := by simp
          omega
        have htk : (ρ.take st.bound).take n = ρ.take n := play_take_take_tp ρ hlt.le
        have hp' : A.owner (ρ.vertex n) = .p1 := by rwa [htk, Play.target_take] at hp
        have hstep := (Strategy.playConsistent_iff σ' ρ).1 hρ n hp'
        have hlen_n : (ρ.take n).length < st.bound := by simpa using hlt
        have hedge : (ρ.take st.bound).edges[n] = ρ.edges n := by
          simp only [Play.edges_take]
          exact ωSequence.take_get (a := ρ.edges) (n := st.bound) (m := n) (by simpa using hn)
        rw [hedge, hstep]
        dsimp only [σ']
        simp only [hlen_n, ↓reduceIte]
        exact (st.strat.toStrategy v₀).choose_congr htk.symm _ hp
      have hvr : ((ρ.take st.bound).target, tpWord (ρ.take st.bound).cols) ∈ A.WinningRegionTP :=
        st.neverLeaves (ρ.take st.bound) hpre_cons (by simp)
      have hvr_v : (ρ.vertex st.bound, tpWord (ρ.take st.bound).cols) ∈ A.WinningRegionTP := by
        simpa [Play.target_take] using hvr
      have hsuf_cons : (winTP (ρ.vertex st.bound, tpWord (ρ.take st.bound).cols)
          hvr_v).PlayConsistent (ρ.drop st.bound) := by
        rw [Strategy.playConsistent_iff]
        intro n hp
        have hp' : A.owner (ρ.vertex (st.bound + n)) = .p1 := by
          simpa [Play.vertex_drop] using hp
        have hstep := (Strategy.playConsistent_iff σ' ρ).1 hρ (st.bound + n) hp'
        have hnotlt : ¬ (ρ.take (st.bound + n)).length < st.bound := by simp
        have htk_eq : (ρ.take (st.bound + n)).take st.bound = ρ.take st.bound :=
          play_take_take_tp ρ (Nat.le_add_right st.bound n)
        have hpre_cons' : (st.strat.toStrategy v₀).HistoryConsistent
            ((ρ.take (st.bound + n)).take st.bound) := by rwa [htk_eq]
        have hedge : (ρ.drop st.bound).edges n = ρ.edges (st.bound + n) := by
          simp [Play.edges_drop]
        rw [hedge, hstep]
        dsimp only [σ']
        simp only [hnotlt, ↓reduceIte, hpre_cons', ↓reduceDIte]
        have hu_eq : ((ρ.take (st.bound + n)).take st.bound).target = ρ.vertex st.bound := by
          rw [htk_eq, Play.target_take]
        have hr_eq : tpWord ((ρ.take (st.bound + n)).take st.bound).cols =
            tpWord (ρ.take st.bound).cols := by rw [htk_eq]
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
        exact strategy_family_tp_choose_eq winTP hu_eq hr_eq
          (st.neverLeaves _ hpre_cons' (by simp)) hvr_v hed_eq _ _
      have hsuf_in : (ρ.drop st.bound).col ∈ objTPsupGeShift (tpWord (ρ.take st.bound).cols) :=
        (Strategy.isWinning_iff _ _).1 (hwinTP _ hvr_v) (ρ.drop st.bound) hsuf_cons
      have hsplit : ρ.col = (ρ.take st.bound).cols ++ω (ρ.drop st.bound).col := by
        rw [Play.cols_take, Play.col_drop, ωSequence.append_take_drop]
      have hshift0 : objTPsupGeShift 0 = objTPsupGe := by
        ext w; rw [mem_objTPsupGeShift, mem_objTPsupGe]; simp
      rw [← hshift0, hsplit, mem_objTPsupGeShift_append_iff, zero_add]
      exact hsuf_in
    let m' : ℕ := max (st.bound + 1) (r + 1)
    have hm'_ge_b : st.bound + 1 ≤ m' := le_max_left _ _
    have hm'_ge_r : r + 1 ≤ m' := le_max_right _ _
    obtain ⟨τ, hτ_init, hτ_upd, hτ_ch, hτ_win, hτ_nl⟩ :=
      tpSupGe_open_stepCounterBit_extending hfb σ' hσ'_win st.strat st.bound st.init_false
        st.resetBit (fun h hp hlt => by simp [σ', hlt]) hm'_ge_b
    obtain ⟨k', hk'⟩ := konig_open_winning hfb (isOpen_objTPsupGeOpen m') hτ_win
    let bound' : ℕ := max k' (st.bound + 1)
    have hlt_b : st.bound < bound' :=
      lt_of_lt_of_le (Nat.lt_succ_self st.bound) (le_max_right _ _)
    let τ_reset : StepCounterBitStrategy A :=
      { init := false
        memUpdate := fun s b e => if s = bound' - 1 then false else τ.memUpdate s b e
        choose := τ.choose
        choose_valid := τ.choose_valid }
    have hreset_agree_τ : ∀ s, s + 1 < bound' → ∀ b e,
        τ_reset.memUpdate s b e = τ.memUpdate s b e := by
      intro s hs b e
      have hne : s ≠ bound' - 1 := by omega
      simp [τ_reset, hne]
    have hreset_agree_st_upd : ∀ s < st.bound, ∀ b e,
        τ_reset.memUpdate s b e = st.strat.memUpdate s b e := by
      intro s hs b e
      have hne : s ≠ bound' - 1 := by omega
      simp only [τ_reset, hne, ↓reduceIte]
      exact hτ_upd s hs b e
    refine ⟨{
      bound := bound'
      strat := τ_reset
      init_false := rfl
      resetBit := fun _ b e => by simp [τ_reset]
      neverLeaves := fun h hc hlen => by
        have hc_τ : (τ.toStrategy v₀).HistoryConsistent h :=
          historyConsistent_of_stepCounterMem_agree hτ_init.symm hreset_agree_τ
            (fun _ _ _ _ _ => rfl) hlen hc
        simpa using (Strategy.neverLeavesTP_iff _ _).1 hτ_nl h hc_τ
      sat := fun _ h hc hlen => by
        have hpre_hc : (τ_reset.toStrategy v₀).HistoryConsistent (h.take bound') := by
          rw [Strategy.historyConsistent_iff] at hc ⊢
          intro n hn hp
          have hlt : n < bound' := by
            rw [History.edges_take, List.length_take] at hn
            omega
          have htk : (h.take bound').take n = h.take n := by
            rw [History.take_take, Nat.min_eq_left hlt.le]
          have hn' : n < h.edges.length := by
            rw [History.length_eq] at hlen
            omega
          have hp' : A.owner (h.take n).target = .p1 := by rwa [htk] at hp
          have h1 := hc n hn' hp'
          have hedge : (h.take bound').edges[n] = h.edges[n] := by
            simp only [History.edges_take, List.getElem_take]
          rw [hedge, h1]
          exact (τ_reset.toStrategy v₀).choose_congr htk.symm hp' hp
        have hpre_τ : (τ.toStrategy v₀).HistoryConsistent (h.take bound') :=
          historyConsistent_of_stepCounterMem_agree hτ_init.symm hreset_agree_τ
            (fun _ _ _ _ _ => rfl) (by simp) hpre_hc
        have hsat_m' : AlreadySatisfies (objTPsupGeOpen m') (h.take bound').cols :=
          hk' (h.take bound') hpre_τ (by
            rw [History.length_take, Nat.min_eq_left hlen]
            exact le_max_left _ _)
        have hsat_r : AlreadySatisfies (objTPsupGeOpen (r + 1)) (h.take bound').cols := by
          rw [alreadySatisfies_iff] at hsat_m' ⊢
          intro u
          exact objTPsupGeOpen_antitone (Nat.succ_pos r) hm'_ge_r (hsat_m' u)
        have hcols : h.cols = (h.take bound').cols ++ (h.drop bound').cols := by
          have h1 : (h.take bound').append (h.drop bound') = h :=
            History.ext (by simp [History.edges_append, History.edges_take, History.edges_drop])
          simpa [History.cols_append] using (congrArg History.cols h1).symm
        rw [hcols]
        exact alreadySatisfies_append hsat_r _
    }, hlt_b, hreset_agree_st_upd, hτ_ch⟩
  let stage : (r : ℕ) → BitStage A v₀ r :=
    Nat.rec stage0 (fun r st => Classical.choose (hnext r st))
  have hstage_lt : ∀ r : ℕ, (stage r).bound < (stage (r + 1)).bound :=
    fun r => (Classical.choose_spec (hnext r (stage r))).1
  have hstage_upd_step : ∀ r s, s < (stage r).bound → ∀ b e,
      (stage (r + 1)).strat.memUpdate s b e = (stage r).strat.memUpdate s b e :=
    fun r => (Classical.choose_spec (hnext r (stage r))).2.1
  have hstage_ch_step : ∀ r v hp s b, s < (stage r).bound →
      (stage (r + 1)).strat.choose v hp s b = (stage r).strat.choose v hp s b :=
    fun r => (Classical.choose_spec (hnext r (stage r))).2.2
  have hstage_mono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → (stage r₁).bound ≤ (stage r₂).bound := by
    intro r₁ r₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step r₂ hle ih => exact le_trans ih (le_of_lt (hstage_lt r₂))
  have hstage_upd : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ s, s < (stage r₁).bound → ∀ b e,
      (stage r₂).strat.memUpdate s b e = (stage r₁).strat.memUpdate s b e := by
    intro r₁ r₂ hle
    induction hle with
    | refl => intro _ _ _ _; rfl
    | @step r₂ hle ih =>
      intro s hs b e
      rw [hstage_upd_step r₂ s (lt_of_lt_of_le hs (hstage_mono hle)), ih s hs]
  have hstage_ch : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → ∀ v hp s b, s < (stage r₁).bound →
      (stage r₂).strat.choose v hp s b = (stage r₁).strat.choose v hp s b := by
    intro r₁ r₂ hle
    induction hle with
    | refl => intro _ _ _ _ _; rfl
    | @step r₂ hle ih =>
      intro v hp s b hs
      rw [hstage_ch_step r₂ v hp s b (lt_of_lt_of_le hs (hstage_mono hle)), ih v hp s b hs]
  have hbound_ge : ∀ r : ℕ, r ≤ (stage r).bound := by
    intro r
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      have := hstage_lt r
      omega
  let σ_lim : StepCounterBitStrategy A :=
    { init := false
      memUpdate := fun s b e => (stage (s + 1)).strat.memUpdate s b e
      choose := fun v hp s b => (stage (s + 1)).strat.choose v hp s b
      choose_valid := fun v hp s b => (stage (s + 1)).strat.choose_valid v hp s b }
  have hlim_upd : ∀ r s, s < (stage r).bound → ∀ b e,
      σ_lim.memUpdate s b e = (stage r).strat.memUpdate s b e := by
    intro r s hs b e
    dsimp only [σ_lim]
    by_cases hle : s + 1 ≤ r
    · exact (hstage_upd hle s
        (lt_of_lt_of_le (Nat.lt_succ_self s) (hbound_ge (s + 1))) b e).symm
    · exact hstage_upd (by omega) s hs b e
  have hlim_ch : ∀ r v hp s b, s < (stage r).bound →
      σ_lim.choose v hp s b = (stage r).strat.choose v hp s b := by
    intro r v hp s b hs
    dsimp only [σ_lim]
    by_cases hle : s + 1 ≤ r
    · exact (hstage_ch hle v hp s b
        (lt_of_lt_of_le (Nat.lt_succ_self s) (hbound_ge (s + 1)))).symm
    · exact hstage_ch (by omega) v hp s b hs
  refine ⟨σ_lim, ?_⟩
  rw [Strategy.isWinning_iff]
  intro ρ hρ
  rw [mem_objTPsupGe_iff_open]
  intro m hm
  let k := (stage m).bound
  have htk_lim : (σ_lim.toStrategy v₀).HistoryConsistent (ρ.take k) :=
    ((σ_lim.toStrategy v₀).playConsistent_iff_forall_take ρ).1 hρ k
  have htk_st : ((stage m).strat.toStrategy v₀).HistoryConsistent (ρ.take k) :=
    historyConsistent_of_stepCounterMem_agree (stage m).init_false.symm
      (fun s hs => hlim_upd m s (by omega)) (hlim_ch m) (by simp [k]) htk_lim
  have hsat : AlreadySatisfies (objTPsupGeOpen m) (ρ.take k).cols :=
    (stage m).sat (by omega) (ρ.take k) htk_st (by simp [k])
  have hsplit : ρ.col = (ρ.take k).cols ++ω ρ.col.drop k := by
    rw [Play.cols_take, ωSequence.append_take_drop]
  rw [hsplit]
  exact (alreadySatisfies_iff _ _).1 hsat (ρ.col.drop k)

/-! ### Remark: Integer and Bounded-Denominator Weights for `TPsupg` (`main.tex:608-614`) -/

private def prependMinusOneArena {V E : Type*} (A : Arena V E ℚ) (v₀ : V) :
    Arena (Option V) (Option E) ℚ where
  owner
    | none => .p2
    | some v => A.owner v
  fromVertex
    | none => none
    | some e => some (A.fromVertex e)
  toVertex
    | none => some v₀
    | some e => some (A.toVertex e)
  col
    | none => -1
    | some e => A.col e
  nonblocking
    | none => ⟨none, rfl⟩
    | some v =>
      ⟨some (Classical.choose (A.nonblocking v)),
        congrArg some (Classical.choose_spec (A.nonblocking v))⟩

private theorem isFinitelyBranching_prependMinusOneArena {V E : Type*} {A : Arena V E ℚ}
    (hfb : A.IsFinitelyBranching) (v₀ : V) :
    (prependMinusOneArena A v₀).IsFinitelyBranching := by
  rw [Arena.isFinitelyBranching_iff]
  intro ov
  cases ov with
  | none =>
    refine (Set.finite_singleton (none : Option E)).subset ?_
    intro oe hoe
    rw [Arena.mem_outEdges] at hoe
    cases oe with
    | none => rfl
    | some _ => simp [prependMinusOneArena] at hoe
  | some v =>
    refine (((Arena.isFinitelyBranching_iff A).1 hfb v).image some).subset ?_
    intro oe hoe
    rw [Arena.mem_outEdges] at hoe
    cases oe with
    | none => simp [prependMinusOneArena] at hoe
    | some e =>
      refine ⟨e, ?_, rfl⟩
      rw [Arena.mem_outEdges]
      simpa [prependMinusOneArena] using hoe

/-- **Section 6 Remark (integer weights)** (`main.tex:608-610`): over any finitely branching arena
with integer edge weights, step-counter + 1-bit strategies suffice for `TPsupg`. -/
theorem stepCounterBit_suffices_tpSupGt_int {V E : Type*} {A : Arena V E ℚ}
    (hfb : A.IsFinitelyBranching) (hint : ∀ e : E, ∃ z : ℤ, A.col e = (z : ℚ))
    {v₀ : V} (hv₀ : v₀ ∈ A.WinningRegion objTPsupGt) :
    ∃ σ : StepCounterBitStrategy A, (σ.toStrategy v₀).IsWinning objTPsupGt := by
  classical
  let zcol : E → ℤ := fun e => Classical.choose (hint e)
  have hzcol : ∀ e : E, A.col e = (zcol e : ℚ) := fun e => Classical.choose_spec (hint e)
  have hcol_int : ∀ ρ : Play A v₀, ρ.col = (ρ.edges.map zcol).map (Int.cast : ℤ → ℚ) := by
    intro ρ
    ext n
    simp [Play.col_apply, hzcol]
  let A' := prependMinusOneArena A v₀
  have hfb' : A'.IsFinitelyBranching := isFinitelyBranching_prependMinusOneArena hfb v₀
  have hwin' : (none : Option V) ∈ A'.WinningRegion objTPsupGe := by
    rw [Arena.mem_winningRegion_iff] at hv₀ ⊢
    rcases hv₀ with ⟨σ, hwin⟩
    let projHist : (h : History A' none) → (h.edges ≠ [] → History A v₀) := fun h hne =>
      ⟨h.edges.tail.filterMap id, by
        cases hes : h.edges with
        | nil => exact (hne hes).elim
        | cons oe rest =>
          have hval := h.valid
          rw [hes, Arena.isValidHistory_cons_iff] at hval
          have hoe : oe = none := by
            cases oe with
            | none => rfl
            | some _ => simp [A', prependMinusOneArena] at hval
          subst hoe
          have hrest : A'.IsValidHistory (some v₀) rest := hval.2
          have hgen : ∀ (u : V) (ls : List (Option E)),
              A'.IsValidHistory (some u) ls → A.IsValidHistory u (ls.filterMap id) := by
            intro u ls
            induction ls generalizing u with
            | nil => intro _; exact A.isValidHistory_nil u
            | cons x xs ih =>
              intro hxv
              rw [Arena.isValidHistory_cons_iff] at hxv
              cases x with
              | none => simp [A', prependMinusOneArena] at hxv
              | some e =>
                have hf : A.fromVertex e = u := by simpa [A', prependMinusOneArena] using hxv.1
                simp only [List.filterMap_cons, id_eq]
                rw [Arena.isValidHistory_cons_iff]
                exact ⟨hf, ih (A.toVertex e) hxv.2⟩
          exact hgen v₀ rest hrest⟩
    have hproj_tgt : ∀ (h : History A' none) (hne : h.edges ≠ []),
        some (projHist h hne).target = h.target := by
      intro h hne
      cases hes : h.edges with
      | nil => exact (hne hes).elim
      | cons oe rest =>
        have hval := h.valid
        rw [hes, Arena.isValidHistory_cons_iff] at hval
        have hoe : oe = none := by
          cases oe with
          | none => rfl
          | some _ => simp [A', prependMinusOneArena] at hval
        subst hoe
        have hgen : ∀ (u : V) (ls : List (Option E)),
            A'.IsValidHistory (some u) ls →
            some (A.lastVertex u (ls.filterMap id)) = A'.lastVertex (some u) ls := by
          intro u ls
          induction ls generalizing u with
          | nil => intro _; simp [Arena.lastVertex_nil]
          | cons x xs ih =>
            intro hxv
            rw [Arena.isValidHistory_cons_iff] at hxv
            cases x with
            | none => simp [A', prependMinusOneArena] at hxv
            | some e =>
              rw [Arena.lastVertex_cons]
              simp only [List.filterMap_cons, id_eq]
              rw [Arena.lastVertex_cons]
              exact ih (A.toVertex e) hxv.2
        rw [History.target_eq, History.target_eq, hes, Arena.lastVertex_cons]
        have hto0 : A'.toVertex none = some v₀ := rfl
        rw [hto0]
        dsimp only [projHist]
        rw [hes]
        exact hgen v₀ rest hval.2
    have hown_some : ∀ v : V, A'.owner (some v) = A.owner v := fun _ => rfl
    let σ' : Strategy A' none :=
      { choose := fun h hp =>
          if hne : h.edges ≠ [] then
            some (σ.choose (projHist h hne) (by
              have ht := hproj_tgt h hne
              rw [← ht, hown_some] at hp
              exact hp))
          else none
        choose_valid := fun h hp => by
          have hne : h.edges ≠ [] := by
            intro he
            have ht : h.target = none := by simp [History.target_eq, he]
            rw [ht] at hp
            cases hp
          rw [dite_eq_left (fun hc => (hne hc).elim)]
          have ht := hproj_tgt h hne
          change some (A.fromVertex _) = h.target
          rw [σ.choose_valid, ht] }
    refine ⟨σ', ?_⟩
    rw [Strategy.isWinning_iff]
    intro ρ' hρ'
    have h0 : ρ'.edges 0 = none := by
      have hv := ρ'.valid_zero
      cases he0 : ρ'.edges 0 with
      | none => rfl
      | some _ => simp [A', prependMinusOneArena, he0] at hv
    have hsome_succ : ∀ n : ℕ, ∃ e : E, ρ'.edges (n + 1) = some e := by
      intro n
      induction n with
      | zero =>
        have hv := ρ'.valid_step 0
        rw [h0] at hv
        cases he1 : ρ'.edges 1 with
        | none => simp [A', prependMinusOneArena, he1] at hv
        | some e => exact ⟨e, rfl⟩
      | succ n ih =>
        rcases ih with ⟨e, he⟩
        have hv := ρ'.valid_step (n + 1)
        rw [he] at hv
        cases he2 : ρ'.edges (n + 2) with
        | none => simp [A', prependMinusOneArena, he2] at hv
        | some e' => exact ⟨e', rfl⟩
    let ρ : Play A v₀ :=
      { edges := ωSequence.mk (fun n => Classical.choose (hsome_succ n))
        valid_zero := by
          have hv := ρ'.valid_step 0
          rw [h0, Classical.choose_spec (hsome_succ 0)] at hv
          simpa [A', prependMinusOneArena] using hv
        valid_step := fun n => by
          have hv := ρ'.valid_step (n + 1)
          rw [Classical.choose_spec (hsome_succ n),
            Classical.choose_spec (hsome_succ (n + 1))] at hv
          simpa [A', prependMinusOneArena] using hv }
    have hρ'_edges : ∀ n : ℕ, ρ'.edges (n + 1) = some (ρ.edges n) :=
      fun n => Classical.choose_spec (hsome_succ n)
    have hρ'_vert : ∀ n : ℕ, ρ'.vertex (n + 1) = some (ρ.vertex n) := by
      intro n
      cases n with
      | zero => rw [Play.vertex_succ, Play.vertex_zero, h0]; rfl
      | succ n => rw [Play.vertex_succ, Play.vertex_succ, hρ'_edges n]; rfl
    have hρ_cons : σ.PlayConsistent ρ := by
      rw [Strategy.playConsistent_iff]
      intro n hp
      have hp' : A'.owner (ρ'.vertex (n + 1)) = .p1 := by
        rw [hρ'_vert n]; exact hp
      have hstep := (Strategy.playConsistent_iff σ' ρ').1 hρ' (n + 1) hp'
      have hne : (ρ'.take (n + 1)).edges ≠ [] := by
        intro he
        have := congrArg List.length he
        simp at this
      have hproj_eq : projHist (ρ'.take (n + 1)) hne = ρ.take n := by
        have htl : (ρ'.take (n + 1)).edges.tail =
            (List.range n).map (fun j => some (ρ.edges j)) := by
          apply List.ext_getElem
          · simp
          · intro j hj₁ hj₂
            simp only [List.length_map, List.length_range] at hj₂
            simp only [Play.edges_take, List.getElem_tail]
            rw [ωSequence.take_get (a := ρ'.edges) (n := n + 1) (m := j + 1) (by simp; omega),
              hρ'_edges j, List.getElem_map, List.getElem_range]
        refine History.ext ?_
        change (ρ'.take (n + 1)).edges.tail.filterMap id = (ρ.take n).edges
        rw [htl, List.filterMap_map]
        apply List.ext_getElem
        · simp
        · intro j hj₁ hj₂
          simp only [Play.edges_take, ωSequence.length_take] at hj₂
          simp only [Play.edges_take]
          rw [ωSequence.take_get (a := ρ.edges) (n := n) (m := j) (by simp; omega)]
          simp [Function.comp]
      rw [hρ'_edges n] at hstep
      dsimp only [σ'] at hstep
      rw [dite_eq_left (fun hc => (hne hc).elim)] at hstep
      have hstep' := Option.some.inj hstep
      rw [hstep']
      exact σ.choose_congr hproj_eq _ _
    have hρ_gt : ρ.col ∈ objTPsupGt := (Strategy.isWinning_iff σ _).1 hwin ρ hρ_cons
    rw [hcol_int ρ, mem_objTPsupGt_int_iff, ← hcol_int ρ] at hρ_gt
    have hcol_split : ρ'.col = [(-1 : ℚ)] ++ω ρ.col := by
      ext n
      cases n with
      | zero => rw [Play.col_apply, h0]; rfl
      | succ n =>
        rw [Play.col_apply, hρ'_edges n]
        change A.col (ρ.edges n) = (([(-1 : ℚ)] ++ω ρ.col) (n + 1))
        rw [ωSequence.get_append_right' (xl := [(-1 : ℚ)]) (xs := ρ.col) (by simp)]
        simp [Play.col_apply]
    rw [mem_objTPsupGe, hcol_split, limsupTP_append, tpWord_singleton]
    have hm1 : (((-1 : ℚ) : ℝ) : EReal) = ((-1 : ℝ) : EReal) := by norm_num
    rw [hm1]
    have hle : ((-1 : ℝ) : EReal) + ((1 : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) + limsupTP ρ.col :=
      add_le_add le_rfl (by simpa using hρ_gt)
    have hz : ((-1 : ℝ) : EReal) + ((1 : ℝ) : EReal) = 0 := by
      rw [← EReal.coe_add]
      norm_num
    rwa [hz] at hle
  obtain ⟨τ, hτ_win⟩ := stepCounterBit_suffices_tpSupGe hfb' hwin'
  have hτ_some : ∀ (v : V) (hp : A.owner v = .p1) (s : ℕ) (b : Bool),
      ∃ e : E, τ.choose (some v) hp (s + 1) b = some e ∧ A.fromVertex e = v := by
    intro v hp s b
    have hv := τ.choose_valid (some v) hp (s + 1) b
    cases he : τ.choose (some v) hp (s + 1) b with
    | none => simp [A', prependMinusOneArena, he] at hv
    | some e => exact ⟨e, rfl, by simpa [A', prependMinusOneArena, he] using hv⟩
  let σ : StepCounterBitStrategy A :=
    { init := τ.memUpdate 0 τ.init none
      memUpdate := fun s b e => τ.memUpdate (s + 1) b (some e)
      choose := fun v hp s b => Classical.choose (hτ_some v hp s b)
      choose_valid := fun v hp s b => (Classical.choose_spec (hτ_some v hp s b)).2 }
  refine ⟨σ, ?_⟩
  rw [Strategy.isWinning_iff]
  intro ρ hρ
  let ρ' : Play A' none :=
    { edges := [none] ++ω ρ.edges.map some
      valid_zero := rfl
      valid_step := fun n => by
        cases n with
        | zero =>
          change A'.fromVertex (([none] ++ω ρ.edges.map some) 1) = some v₀
          rw [ωSequence.get_append_right' (xl := [none]) (xs := ρ.edges.map some) (by simp)]
          simp [A', prependMinusOneArena, ρ.valid_zero]
        | succ n =>
          change A'.fromVertex (([none] ++ω ρ.edges.map some) (n + 2)) =
            A'.toVertex (([none] ++ω ρ.edges.map some) (n + 1))
          rw [ωSequence.get_append_right' (xl := [none]) (xs := ρ.edges.map some) (by simp),
            ωSequence.get_append_right' (xl := [none]) (xs := ρ.edges.map some) (by simp)]
          simp [A', prependMinusOneArena, ρ.valid_step n] }
  have hρ'_edges : ∀ n : ℕ, ρ'.edges (n + 1) = some (ρ.edges n) := by
    intro n
    change ([none] ++ω ρ.edges.map some) (n + 1) = some (ρ.edges n)
    rw [ωSequence.get_append_right' (xl := [none]) (xs := ρ.edges.map some) (by simp)]
    simp
  have hρ'_vert : ∀ n : ℕ, ρ'.vertex (n + 1) = some (ρ.vertex n) := by
    intro n
    cases n with
    | zero => rw [Play.vertex_succ, Play.vertex_zero]; rfl
    | succ n => rw [Play.vertex_succ, Play.vertex_succ, hρ'_edges n]; rfl
  have hmem_eq : ∀ n : ℕ, τ.evalMem (ρ'.take (n + 1)) = σ.evalMem (ρ.take n) := by
    intro n
    induction n with
    | zero =>
      rw [Play.take_succ, StepCounterMemStrategy.evalMem_snoc]
      have h0 : ρ'.take 0 = History.nil A' none := History.ext (by simp)
      have h0' : ρ.take 0 = History.nil A v₀ := History.ext (by simp)
      rw [h0, h0', History.length_nil, StepCounterMemStrategy.evalMem_nil,
        StepCounterMemStrategy.evalMem_nil]
      rfl
    | succ n ih =>
      rw [Play.take_succ ρ' (n + 1), StepCounterMemStrategy.evalMem_snoc,
        Play.take_succ ρ n, StepCounterMemStrategy.evalMem_snoc,
        ih, Play.length_take, Play.length_take, hρ'_edges n]
  have hρ'_cons : (τ.toStrategy none).PlayConsistent ρ' := by
    rw [Strategy.playConsistent_iff]
    intro n hp
    cases n with
    | zero =>
      rw [Play.vertex_zero] at hp
      cases hp
    | succ n =>
      have hp_orig : A.owner (ρ.vertex n) = .p1 := by rwa [hρ'_vert n] at hp
      have hstep := (Strategy.playConsistent_iff _ _).1 hρ n hp_orig
      rw [StepCounterMemStrategy.toStrategy_choose] at hstep ⊢
      rw [hρ'_edges n, hstep, hmem_eq n]
      have hp_some : A'.owner (some (ρ.take n).target) = .p1 := by
        change A.owner (ρ.take n).target = .p1
        simpa [Play.target_take] using hp_orig
      have hch_eq : some (σ.choose (ρ.take n).target (by simpa [Play.target_take] using hp_orig)
          (ρ.take n).length (σ.evalMem (ρ.take n))) =
          τ.choose (some (ρ.take n).target) hp_some
            ((ρ.take n).length + 1) (σ.evalMem (ρ.take n)) :=
        (Classical.choose_spec (hτ_some _ _ _ _)).1.symm
      rw [hch_eq]
      exact stepCounterBit_choose_eq τ (by rw [Play.target_take, Play.target_take, hρ'_vert n])
        _ _ (by simp) rfl
  have hρ'_in : ρ'.col ∈ objTPsupGe := (Strategy.isWinning_iff _ _).1 hτ_win ρ' hρ'_cons
  have hcol_split : ρ'.col = [(-1 : ℚ)] ++ω ρ.col := by
    ext n
    cases n with
    | zero => rw [Play.col_apply]; rfl
    | succ n =>
      rw [Play.col_apply, hρ'_edges n]
      change A.col (ρ.edges n) = (([(-1 : ℚ)] ++ω ρ.col) (n + 1))
      rw [ωSequence.get_append_right' (xl := [(-1 : ℚ)]) (xs := ρ.col) (by simp)]
      simp [Play.col_apply]
  rw [mem_objTPsupGe, hcol_split, limsupTP_append, tpWord_singleton] at hρ'_in
  have hm1 : (((-1 : ℚ) : ℝ) : EReal) = ((-1 : ℝ) : EReal) := by norm_num
  rw [hm1] at hρ'_in
  have hge1 : (1 : EReal) ≤ limsupTP ρ.col := by
    have hle : ((1 : ℝ) : EReal) + 0 ≤ ((1 : ℝ) : EReal) + (((-1 : ℝ) : EReal) + limsupTP ρ.col) :=
      add_le_add le_rfl hρ'_in
    have h1 : ((1 : ℝ) : EReal) + 0 = 1 := by simp
    have h2 : ((1 : ℝ) : EReal) + (((-1 : ℝ) : EReal) + limsupTP ρ.col) = limsupTP ρ.col := by
      cases hx : limsupTP ρ.col with
      | bot => simp
      | top => rw [EReal.coe_add_top, EReal.coe_add_top]
      | coe r =>
        rw [← EReal.coe_add, ← EReal.coe_add]
        congr 1
        ring
    rwa [h1, h2] at hle
  rw [hcol_int ρ, mem_objTPsupGt_int_iff, ← hcol_int ρ]
  exact hge1

/-- **Section 6 Remark (bounded-denominator rational weights)** (`main.tex:611`): over any finitely
branching arena whose edge weights have bounded denominator `D > 0`, step-counter + 1-bit
strategies suffice for `TPsupg`. -/
theorem stepCounterBit_suffices_tpSupGt_boundedDenom {V E : Type*} {A : Arena V E ℚ}
    (hfb : A.IsFinitelyBranching) {D : ℕ} (hD : 0 < D)
    (hbd : ∀ e : E, ∃ z : ℤ, (D : ℚ) * A.col e = (z : ℚ))
    {v₀ : V} (hv₀ : v₀ ∈ A.WinningRegion objTPsupGt) :
    ∃ σ : StepCounterBitStrategy A, (σ.toStrategy v₀).IsWinning objTPsupGt := by
  have hD_pos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  let A_sc : Arena V E ℚ :=
    { owner := A.owner
      fromVertex := A.fromVertex
      toVertex := A.toVertex
      col := fun e => (D : ℚ) * A.col e
      nonblocking := A.nonblocking }
  have hfb_sc : A_sc.IsFinitelyBranching := by
    rw [Arena.isFinitelyBranching_iff]
    intro v
    have heq : A_sc.outEdges v = A.outEdges v := by
      ext e; rw [Arena.mem_outEdges, Arena.mem_outEdges]
    rw [heq]
    exact (Arena.isFinitelyBranching_iff A).1 hfb v
  have hval_iff : ∀ (u : V) (es : List E), A_sc.IsValidHistory u es ↔ A.IsValidHistory u es := by
    intro u es
    induction es generalizing u with
    | nil => simp [Arena.isValidHistory_nil]
    | cons e rest ih =>
      rw [Arena.isValidHistory_cons_iff, Arena.isValidHistory_cons_iff]
      exact and_congr_right fun _ => ih (A.toVertex e)
  have hlast_eq : ∀ (u : V) (es : List E), A_sc.lastVertex u es = A.lastVertex u es := by
    intro u es
    cases es using List.reverseRecOn with
    | nil => simp [Arena.lastVertex_nil]
    | append_singleton es e => simp [Arena.lastVertex_append_singleton, A_sc]
  have hv₀_sc : v₀ ∈ A_sc.WinningRegion objTPsupGt := by
    rw [Arena.mem_winningRegion_iff] at hv₀ ⊢
    rcases hv₀ with ⟨σ, hwin⟩
    let toH : History A_sc v₀ → History A v₀ := fun h => ⟨h.edges, (hval_iff v₀ h.edges).1 h.valid⟩
    have htoH_tgt : ∀ h : History A_sc v₀, (toH h).target = h.target := fun h => by
      rw [History.target_eq, History.target_eq]; exact (hlast_eq v₀ h.edges).symm
    let σ_sc : Strategy A_sc v₀ :=
      { choose := fun h hp => σ.choose (toH h) (by rwa [htoH_tgt])
        choose_valid := fun h hp => (σ.choose_valid (toH h) (by rwa [htoH_tgt])).trans
          (htoH_tgt h) }
    refine ⟨σ_sc, ?_⟩
    rw [Strategy.isWinning_iff] at hwin ⊢
    intro ρ hρ
    let ρ₀ : Play A v₀ := ⟨ρ.edges, ρ.valid_zero, ρ.valid_step⟩
    have hρ₀_vert : ∀ n : ℕ, ρ₀.vertex n = ρ.vertex n := by
      intro n
      cases n with
      | zero => rw [Play.vertex_zero, Play.vertex_zero]
      | succ n => rw [Play.vertex_succ, Play.vertex_succ]
    have hρ₀_cons : σ.PlayConsistent ρ₀ := by
      rw [Strategy.playConsistent_iff] at hρ ⊢
      intro n hp
      have hstep := hρ n (by rwa [← hρ₀_vert n])
      change ρ.edges n = _
      rw [hstep]
      exact σ.choose_congr (History.ext (by simp [toH, Play.edges_take, ρ₀])) _ _
    have hcol : ρ.col = ρ₀.col.map ((D : ℚ) * ·) := by
      ext n; rw [Play.col_apply, ωSequence.get_map, Play.col_apply]
    rw [hcol, ← mem_objTPsupGt_scale hD_pos]
    exact hwin ρ₀ hρ₀_cons
  obtain ⟨τ, hwin_sc⟩ := stepCounterBit_suffices_tpSupGt_int hfb_sc hbd hv₀_sc
  let σ : StepCounterBitStrategy A :=
    { init := τ.init
      memUpdate := τ.memUpdate
      choose := τ.choose
      choose_valid := τ.choose_valid }
  refine ⟨σ, ?_⟩
  rw [Strategy.isWinning_iff] at hwin_sc ⊢
  intro ρ hρ
  let ρ_sc : Play A_sc v₀ := ⟨ρ.edges, ρ.valid_zero, ρ.valid_step⟩
  have hρ_vert : ∀ n : ℕ, ρ_sc.vertex n = ρ.vertex n := by
    intro n
    cases n with
    | zero => rw [Play.vertex_zero, Play.vertex_zero]
    | succ n => rw [Play.vertex_succ, Play.vertex_succ]
  have hmem_eq : ∀ n : ℕ, τ.evalMem (ρ_sc.take n) = σ.evalMem (ρ.take n) := by
    intro n
    induction n with
    | zero =>
      have h1 : ρ_sc.take 0 = History.nil A_sc v₀ := History.ext (by simp)
      have h2 : ρ.take 0 = History.nil A v₀ := History.ext (by simp)
      rw [h1, h2, StepCounterMemStrategy.evalMem_nil, StepCounterMemStrategy.evalMem_nil]
    | succ n ih =>
      rw [Play.take_succ, Play.take_succ, StepCounterMemStrategy.evalMem_snoc,
        StepCounterMemStrategy.evalMem_snoc, ih, Play.length_take, Play.length_take]
  have hρ_cons : (τ.toStrategy v₀).PlayConsistent ρ_sc := by
    rw [Strategy.playConsistent_iff] at hρ ⊢
    intro n hp
    have hstep := hρ n (by rwa [← hρ_vert n])
    rw [StepCounterMemStrategy.toStrategy_choose] at hstep ⊢
    change ρ.edges n = _
    rw [hstep, hmem_eq n]
    exact stepCounterBit_choose_eq τ (by rw [Play.target_take, Play.target_take, hρ_vert n])
      _ _ (by simp) rfl
  have hcol : ρ_sc.col = ρ.col.map ((D : ℚ) * ·) := by
    ext n; rw [Play.col_apply, ωSequence.get_map, Play.col_apply]
  rw [mem_objTPsupGt_scale hD_pos, ← hcol]
  exact hwin_sc ρ_sc hρ_cons

end Papers.arxiv_2406_17482
