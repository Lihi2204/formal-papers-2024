module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Schmid, Stephan Felber, Hugo
   Rincon-Galeana, "Topological Characterization of Stabilizing Consensus", arXiv:2411.07106
   (v1), https://arxiv.org/abs/2411.07106. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07106.MessageAdversaries
public import Papers.arxiv_2411_07106.AsyncCrashModel
public import Papers.arxiv_2411_07106.StabilizingChar
public import Papers.arxiv_2411_07106.SeparationAndLimits
public import Papers.arxiv_2411_07106.TerminatingChar
public import Papers.arxiv_2411_07106.Broadcastability
public import Papers.arxiv_2411_07106.LLProperties

/-!
# Counterexamples for Errata in `arXiv:2411.07106v1`

Formalized genuine-carrier counterexamples for mathematical discrepancies identified in
`arXiv:2411.07106v1` (`README.md#formalization-notes`), each constructed on genuine
`SystemModel`, `HOSystem`, `fairLossyAsyncSystem`, `oneMessageLLModel`, `llModel`, `bdllModel`, or
`maHOSystem` carriers satisfying all standing hypotheses of the paper (under standard Lean axioms).
See also `LLProperties.lean` (`BDLL` non-properness and `LL` included boundaries) and
`OneMessageLL.lean` (distance index corrections).
-/

public section

namespace Papers.arxiv_2411_07106

open Filter Function Set TopologicalSpace
open scoped Topology

/-! ## Shared Helpers for Non-Uniform Open Sets and `TwoProc` Executions -/

section SharedHelpers

private lemma mem_of_isOpen_nonunif_of_dist_zero {P C V : Type*} {M : SystemModel P C V}
    {U : Set M.admissible} (hU : @IsOpen M.admissible M.nonunifTopology U)
    {x y : M.admissible} (hx : x ∈ U) (h0 : M.nonunifDist x.1 y.1 = 0) : y ∈ U := by
  rw [SystemModel.nonunifTopology_def] at hU
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_weakMetricTopology_iff.mp hU) x hx
  exact hball (by rw [QuasiUniformity.mem_forwardOpenBall, h0]; exact hr)

private lemma mem_iff_of_isOpen_nonunif_of_dist_zero {P C V : Type*} {M : SystemModel P C V}
    {U : Set M.admissible} (hU : @IsOpen M.admissible M.nonunifTopology U)
    {x y : M.admissible} (h0 : M.nonunifDist x.1 y.1 = 0) : x ∈ U ↔ y ∈ U :=
  ⟨fun hx ↦ mem_of_isOpen_nonunif_of_dist_zero hU hx h0,
   fun hy ↦ mem_of_isOpen_nonunif_of_dist_zero hU hy ((M.nonunifDist_symm y.1 x.1).trans h0)⟩

private lemma nonunifDist_eq_zero_of_localView_eq {P V : Type*}
    {M : SystemModel P (SyncConfig P V) V}
    (hind : ∀ p C₁ C₂, M.indist p C₁ C₂ ↔ C₁.localView p = C₂.localView p)
    (hob : ∀ C, M.ob C = Set.univ) {x y : M.admissible} (p : P)
    (hv : ∀ t, (x.1 t).localView p = (y.1 t).localView p) : M.nonunifDist x.1 y.1 = 0 := by
  have hp : p ∈ M.obExec x.1 ∩ M.obExec y.1 := by simp [SystemModel.mem_obExec_iff, hob]
  exact le_antisymm ((M.nonunifDist_le_viewDist hp).trans_eq ((M.viewDist_eq_zero_iff_obExec p x.1
    y.1).mpr ⟨fun t ↦ (hind p _ _).mpr (hv t), hp.1, hp.2⟩)) (M.nonunifDist_nonneg x.1 y.1)

private lemma exists_nat_mem_of_isOpen_nonunif_sync {P V : Type*}
    {M : SystemModel P (SyncConfig P V) V}
    (hind : ∀ p C₁ C₂, M.indist p C₁ C₂ ↔ C₁.localView p = C₂.localView p)
    (hob : ∀ C, M.ob C = Set.univ) {U : Set M.admissible}
    (hU : @IsOpen M.admissible M.nonunifTopology U) {x : M.admissible} (hx : x ∈ U) :
    ∃ k : ℕ, ∀ (p : P) (y : M.admissible),
      (∀ t ≤ k, (x.1 t).localView p = (y.1 t).localView p) → y ∈ U := by
  rw [SystemModel.nonunifTopology_def, Metric.isOpen_weakMetricTopology_iff] at hU
  obtain ⟨r, hr, hball⟩ := hU x hx
  obtain ⟨k, hk⟩ := exists_inv_two_pow_lt hr
  refine ⟨k, fun p y hv ↦ hball (QuasiUniformity.mem_forwardOpenBall.mpr ?_)⟩
  have hp : p ∈ M.obExec x.1 ∩ M.obExec y.1 := by simp [SystemModel.mem_obExec_iff, hob]
  exact (M.nonunifDist_le_viewDist hp).trans_lt (((M.viewDist_lt_inv_two_pow_iff p x.1 y.1 k).mpr
    fun t ht ↦ ⟨(hind p _ _).mpr (hv t ht), by simp [hob], by simp [hob]⟩).trans hk)

private lemma exists_edge_of_localView_eq {P V : Type*} {I J : P → V}
    {G G' : CommPattern P} {r : ℕ} {a b : P} (hab : a ≠ b)
    (hv : syncLocalView I G (r + 1) b = syncLocalView J G' (r + 1) b) (hG : G r a b) :
    G' r a b := by
  rw [syncLocalView_succ, syncLocalView_succ] at hv
  have hfn := congrFun (SyncLocalView.step.inj hv) a
  simp only [show a = b ∨ G r a b from Or.inr hG, ↓reduceIte] at hfn
  by_cases h2 : a = b ∨ G' r a b
  · exact h2.resolve_left hab
  · simp [h2] at hfn

private lemma isLLGraph_toRight : IsLLGraph LLStep.toRight.toGraph :=
  (isLLGraph_iff _).mpr (Or.inl rfl)
private lemma isLLGraph_both : IsLLGraph LLStep.both.toGraph :=
  (isLLGraph_iff _).mpr (Or.inr (Or.inl rfl))
private lemma isLLGraph_toLeft : IsLLGraph LLStep.toLeft.toGraph :=
  (isLLGraph_iff _).mpr (Or.inr (Or.inr rfl))

private lemma const_llPatterns {s : LLStep} (hs : IsLLGraph s.toGraph) :
    (fun _ : ℕ ↦ s.toGraph) ∈ llPatterns := mem_llPatterns_iff.mpr fun _ ↦ hs

private lemma llStep_cases_of_isLLGraph {g : LLStep} (hg : IsLLGraph g.toGraph) :
    g = .toRight ∨ g = .both ∨ g = .toLeft := by
  cases g with
  | toRight => exact Or.inl rfl | both => exact Or.inr (Or.inl rfl)
  | toLeft => exact Or.inr (Or.inr rfl)
  | silent => rcases (isLLGraph_iff _).mp hg with h | h | h <;>
      [have h1 := congrFun (congrFun h .left) .right;
       have h1 := congrFun (congrFun h .left) .right;
       have h1 := congrFun (congrFun h .right) .left] <;> simp at h1

private lemma ll_admissible_iff {γ : ℕ → SyncConfig TwoProc Bool} :
    γ ∈ (llModel Bool).toSystemModel.admissible ↔
      ∃ I : TwoProc → Bool, ∃ G ∈ llPatterns, γ = syncExec I G := by
  rw [llModel_toSystemModel, maSystemModel_admissible_iff]

private lemma ll_broadcasters_iff {I : TwoProc → Bool} {G : CommPattern TwoProc} {p : TwoProc} :
    p ∈ (llModel Bool).broadcasters (syncExec I G) ↔ ∀ q, ∃ t, p ∈ syncHeard G t q := by
  rw [llModel_def, maHOSystem_broadcasters_iff]

private lemma syncHeard_eq_singleton_of_never {P : Type*} {G : CommPattern P} {p : P}
    (hnever : ∀ t q, q ≠ p → ¬ G t q p) (t : ℕ) : syncHeard G t p = {p} := by
  induction t with
  | zero => simp
  | succ t ih =>
      ext x; simp only [mem_syncHeard_succ_iff, mem_singleton_iff]
      refine ⟨?_, fun hx ↦ ⟨p, Or.inl rfl, by rw [ih, hx]; exact Set.mem_singleton p⟩⟩
      rintro ⟨q, hq, hxq⟩; rcases eq_or_ne q p with rfl | hne
      · rwa [ih, mem_singleton_iff] at hxq
      · exact False.elim (hq.elim hne (hnever t q hne))

private lemma syncHeard_eq_singleton_twoProc {G : CommPattern TwoProc} {p : TwoProc}
    (hnever : ∀ t, ¬ G t p.other p) (t : ℕ) : syncHeard G t p = {p} :=
  syncHeard_eq_singleton_of_never (fun t q hne ↦ by
    rcases TwoProc.eq_or_eq_other p q with rfl | rfl <;> [exact absurd rfl hne; exact hnever t]) t

private lemma syncLocalView_eq_of_never_twoProc {V : Type*} (I J : TwoProc → V)
    (G : CommPattern TwoProc) {p : TwoProc} (hI : I p = J p) (hnever : ∀ t, ¬ G t p.other p)
    (t : ℕ) : syncLocalView I G t p = syncLocalView J G t p :=
  syncLocalView_eq_of_eq_on_syncHeard fun q hq ↦ by
    rw [syncHeard_eq_singleton_twoProc hnever t, mem_singleton_iff] at hq; subst hq; exact hI

private def llPatWith (σ : List LLStep) (tail : LLStep) : CommPattern TwoProc :=
  fun r ↦ if h : r < σ.length then σ[r].toGraph else tail.toGraph

private lemma llPatWith_isLLPattern {σ : List LLStep} (hσ : ∀ g ∈ σ, IsLLGraph g.toGraph)
    {tail : LLStep} (htail : IsLLGraph tail.toGraph) : llPatWith σ tail ∈ llPatterns := by
  rw [mem_llPatterns_iff]; intro t; dsimp only [llPatWith]
  split_ifs with h <;> [exact hσ _ (List.getElem_mem h); exact htail]

private lemma llPatWith_append_self (σ : List LLStep) (tail : LLStep) :
    llPatWith (σ ++ [tail]) tail = llPatWith σ tail := by
  funext r; simp only [llPatWith, List.length_append, List.length_singleton]
  by_cases hr : r < σ.length
  · simp [hr, Nat.lt_succ_of_lt hr, List.getElem_append_left hr]
  · by_cases hlt : r < σ.length + 1
    · rcases show r = σ.length by omega with rfl; simp
    · simp [hr, hlt]

private lemma syncLocalView_step_bridge_twoProc {V : Type*} (I : TwoProc → V)
    (σ : List LLStep) (s₁ s₂ tail : LLStep) (p : TwoProc)
    (hs₁ : ∀ q, q = p ∨ s₁.toGraph q p) (hs₂ : ∀ q, q = p ∨ s₂.toGraph q p)
    (htail : ¬ tail.toGraph p.other p) (t : ℕ) :
    syncLocalView I (llPatWith (σ ++ [s₁]) tail) t p =
      syncLocalView I (llPatWith (σ ++ [s₂]) tail) t p := by
  have hagree : ∀ s < σ.length, ∀ q r,
      llPatWith (σ ++ [s₁]) tail s q r ↔ llPatWith (σ ++ [s₂]) tail s q r := fun s hs q r ↦ by
    simp [llPatWith, Nat.lt_succ_of_lt hs, List.getElem_append_left hs]
  by_cases ht : t ≤ σ.length
  · exact syncLocalView_eq_of_prefix rfl (fun s hs ↦ hagree s (lt_of_lt_of_le hs ht)) p
  · induction t, (by omega : σ.length + 1 ≤ t) using Nat.le_induction with
    | base =>
        simp only [syncLocalView_succ, SyncLocalView.step.injEq]; funext q
        have h1 : q = p ∨ llPatWith (σ ++ [s₁]) tail σ.length q p := by
          simpa [llPatWith] using hs₁ q
        have h2 : q = p ∨ llPatWith (σ ++ [s₂]) tail σ.length q p := by
          simpa [llPatWith] using hs₂ q
        simp only [h1, h2, ↓reduceIte, syncLocalView_eq_of_prefix rfl hagree q]
    | succ t _ ih =>
        simp only [syncLocalView_succ, SyncLocalView.step.injEq]; funext q
        rcases TwoProc.eq_or_eq_other p q with rfl | rfl
        · simp [ih (by omega)]
        · simp [TwoProc.other_ne p, llPatWith, show ¬ t < σ.length + 1 by omega, htail]

end SharedHelpers

/-! ## 1. Counterexample to `lem:Pseudometricproperties` (`paper.tex:879-886`) -/

section Counterexample1

private def asyncCrash1Alive : ℕ → Set (Fin 2) := fun _ ↦ {0}

private lemma isFairLossyCrashSchedule_asyncCrash1 :
    IsFairLossyCrashSchedule (Fin 2) 1 asyncCrash1Alive (fun _ _ _ ↦ True) := by
  refine ⟨fun _ _ _ ↦ Subset.rfl, ⟨{1}, by decide, fun p hp _ ↦ ?_⟩,
    fun _ _ _ _ t ↦ ⟨t, le_rfl, trivial⟩⟩
  rcases p with ⟨_ | _ | i, hi⟩ <;> [rfl; exact False.elim (hp (by simp)); omega]

/-- Counterexample to `lem:Pseudometricproperties` (`paper.tex:879-886`): on the genuine
2-process asynchronous crash-prone IIA system `fairLossyAsyncSystem (Fin 2) Bool 1`, an
admissible execution where process `1` crashes at round `0` satisfies `viewDist 1 γ γ = 1 ≠ 0`.
-/
theorem viewDist_self_ne_zero_fairLossyAsync :
    (fairLossyAsyncSystem (Fin 2) Bool 1 (by decide)).IsIIASystem ∧
    ∃ γ ∈ (fairLossyAsyncSystem (Fin 2) Bool 1 (by decide)).admissible,
      (∀ t, (fairLossyAsyncSystem (Fin 2) Bool 1 (by decide)).ob (γ t) = {0}) ∧
      (fairLossyAsyncSystem (Fin 2) Bool 1 (by decide)).toSystemModel.viewDist 1 γ γ = 1 ∧
      (fairLossyAsyncSystem (Fin 2) Bool 1 (by decide)).toSystemModel.viewDist 1 γ γ ≠ 0 := by
  let M := fairLossyAsyncSystem (Fin 2) Bool 1 (by decide)
  let γ := asyncExec (fun _ : Fin 2 ↦ false) asyncCrash1Alive (fun _ _ _ ↦ True)
  have hadm : γ ∈ M.admissible := (fairLossyAsyncSystem_admissible_iff).mpr
    ⟨fun _ ↦ false, asyncCrash1Alive, fun _ _ _ ↦ True, isFairLossyCrashSchedule_asyncCrash1, rfl⟩
  have hnotob : (1 : Fin 2) ∉ M.toSystemModel.ob (γ 0) := by simp [M, γ, asyncCrash1Alive]
  have heq : M.toSystemModel.viewDist 1 γ γ = 1 :=
    le_antisymm (M.toSystemModel.viewDist_le_one 1 γ γ)
      (by simpa using M.toSystemModel.inv_two_pow_le_viewDist_self_of_not_ob hnotob)
  refine ⟨fairLossyAsyncIsIIASystem (Fin 2) Bool 1 (by decide), γ, hadm,
    fun t ↦ by simp [γ, asyncCrash1Alive], heq, by rw [heq]; exact one_ne_zero⟩

end Counterexample1

/-! ## 2. Counterexample to `thm:char:unif` (`⇐`) & Uniform `cor:consensusseparation` -/

section Counterexample2

/-- Silent delivery pattern for the 2-process asynchronous IIA counterexample. -/
def errata2Deliver : CommPattern TwoProc := fun _ _ _ ↦ False

theorem errata2Deliver_def : errata2Deliver = fun _ _ _ ↦ False := by rfl

/-- Genuine 2-process asynchronous IIA `HOSystem` witnessing the failure of `thm:char:unif` (`⇐`)
and uniform `cor:consensusseparation` (`paper.tex:919-929, 1037-1047`) without locally observable
obedience: every input assignment `I : TwoProc → Bool` is admissible under either permanently-left
or permanently-right silent obedience schedules. -/
noncomputable def errata2System : HOSystem TwoProc (AsyncConfig TwoProc Bool) Bool where
  indist p C₁ C₂ := C₁.localView p = C₂.localView p
  indist_equiv _ := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  ob C := C.obSet
  admissible := {γ | ∃ (I : TwoProc → Bool) (q : TwoProc),
    γ = asyncExec I (fun _ ↦ {q}) errata2Deliver}
  ob_anti := by rintro γ ⟨_, _, rfl⟩ _ _ _; simp
  obExec_nonempty := by
    rintro γ ⟨_, q, rfl⟩; exact ⟨q, mem_iInter.mpr fun _ ↦ by simp⟩
  weakClock p C := viewDepth p (C.localView p)
  weakClock_le := by
    rintro γ ⟨_, _, rfl⟩ p C' t h
    simp [AsyncConfig.localView_def, AsyncConfig.round_eq_of_localView_eq h]
  tendsto_weakClock := by
    rintro γ ⟨_, _, rfl⟩ p _
    exact (Filter.tendsto_id : Filter.Tendsto id atTop atTop).congr fun t ↦
      by simp [AsyncConfig.localView_def]
  fullInfoRecall := by
    rintro γ ⟨_, _, rfl⟩ δ ⟨_, _, rfl⟩ p t s h r hr
    simp only [localView_asyncExec] at h ⊢
    obtain rfl : t = s := by simpa using congrArg (viewDepth p) h
    exact syncLocalView_eq_of_le h (by simpa [AsyncConfig.localView_def] using hr)
  historyRecall := by
    rintro γ ⟨_, _, rfl⟩ δ ⟨_, _, rfl⟩ p t₁ t₂ s ht₁₂ h
    simp only [localView_asyncExec] at h ⊢
    obtain rfl : t₂ = s := by simpa using congrArg (viewDepth p) h
    exact ⟨t₁, ht₁₂, syncLocalView_eq_of_le h ht₁₂⟩
  initVal C p := C.init p
  initVal_eq_of_indist _ _ _ h := AsyncConfig.init_eq_of_localView_eq h
  ho p C := viewHeard p (C.localView p)
  ho_self p C' := by rw [AsyncConfig.localView_def]; simpa using self_mem_syncHeard _ _ p
  ho_indist _ _ _ h := by rw [h]
  ho_mono := by
    rintro γ ⟨_, _, rfl⟩ p _ _ h
    simp only [localView_asyncExec, viewHeard_syncLocalView]
    exact syncHeard_mono errata2Deliver h p
  ho_initVal := by
    rintro γ ⟨_, _, rfl⟩ δ ⟨_, _, rfl⟩ q t x hx _ hind
    simp only [localView_asyncExec, viewHeard_syncLocalView, SystemModel.execInitVal_apply,
      asyncExec_init] at hx hind ⊢
    exact mem_syncHeard_imp_init_eq hx hind

@[simp] theorem errata2System_initVal (C : AsyncConfig TwoProc Bool) (p : TwoProc) :
    errata2System.initVal C p = C.init p := by rfl

@[simp] theorem errata2System_ho (p : TwoProc) (C : AsyncConfig TwoProc Bool) :
    errata2System.ho p C = viewHeard p (C.localView p) := by rfl

@[simp] theorem errata2System_indist_iff {p : TwoProc} {C₁ C₂ : AsyncConfig TwoProc Bool} :
    errata2System.indist p C₁ C₂ ↔ C₁.localView p = C₂.localView p := by rfl

@[simp] theorem errata2System_ob (C : AsyncConfig TwoProc Bool) :
    errata2System.ob C = C.obSet := by rfl

theorem errata2System_admissible_iff {γ : ℕ → AsyncConfig TwoProc Bool} :
    γ ∈ errata2System.admissible ↔
      ∃ (I : TwoProc → Bool) (q : TwoProc), γ = asyncExec I (fun _ ↦ {q}) errata2Deliver := by
  rfl

@[simp] theorem errata2System_execInitVal (I : TwoProc → Bool) (alive : ℕ → Set TwoProc)
    (deliver : CommPattern TwoProc) :
    errata2System.toSystemModel.execInitVal (asyncExec I alive deliver) = I := by
  rw [SystemModel.execInitVal_def]; funext p; simp

/-- `errata2System` satisfies the independent arbitrary input assignment condition (`IsIIASystem`).
-/
theorem errata2System_isIIASystem : errata2System.IsIIASystem := by
  let H := errata2System
  let aliveOf (γ : ℕ → AsyncConfig TwoProc Bool) : ℕ → Set TwoProc := fun t ↦ (γ t).obSet
  refine ⟨fun I ↦ ⟨asyncExec I (fun _ ↦ {.left}) errata2Deliver,
      (HOSystem.mem_admissibleWith_iff H).mpr
        ⟨errata2System_admissible_iff.mpr ⟨I, .left, rfl⟩, by simp [H]⟩⟩, fun I J ↦ ?_⟩
  have hdec : ∀ {A : TwoProc → Bool} (γ : H.admissibleWith A),
      ∃ q : TwoProc, γ.1 = asyncExec A (fun _ ↦ {q}) errata2Deliver := by
    rintro A ⟨γ, hγ⟩
    obtain ⟨hγm, hi⟩ := (HOSystem.mem_admissibleWith_iff H).mp hγ
    obtain ⟨I', q, hγeq⟩ := errata2System_admissible_iff.mp hγm
    have hI : I' = A := by simpa [H, hγeq] using hi
    exact ⟨q, hI ▸ hγeq⟩
  have map_mem : ∀ {A B : TwoProc → Bool} (γ : H.admissibleWith A),
      asyncExec B (aliveOf γ.1) errata2Deliver ∈ H.admissibleWith B := by
    intro A B γ
    obtain ⟨q, hγ⟩ := hdec γ
    have hal : aliveOf γ.1 = fun _ ↦ {q} := by funext t; simp [aliveOf, hγ]
    exact (HOSystem.mem_admissibleWith_iff H).mpr
      ⟨errata2System_admissible_iff.mpr ⟨B, q, by rw [hal]⟩, by simp [H]⟩
  let e : H.admissibleWith I ≃ H.admissibleWith J :=
    { toFun := fun γ ↦ ⟨asyncExec J (aliveOf γ.1) errata2Deliver, map_mem γ⟩
      invFun := fun δ ↦ ⟨asyncExec I (aliveOf δ.1) errata2Deliver, map_mem δ⟩
      left_inv := fun γ ↦ let ⟨q, hγ⟩ := hdec γ; Subtype.ext (by simp [hγ, aliveOf])
      right_inv := fun δ ↦ let ⟨q, hδ⟩ := hdec δ; Subtype.ext (by simp [hδ, aliveOf]) }
  refine ⟨e, fun γ t ↦ ?_, fun γ δ p t ↦ ?_, fun γ p t ↦ ?_, fun γ p t heq ↦ ?_⟩
  · obtain ⟨q, hγ⟩ := hdec γ
    dsimp only [e]; simp [H, hγ, aliveOf]
  · obtain ⟨_, hγ⟩ := hdec γ; obtain ⟨_, hδ⟩ := hdec δ
    dsimp only [e]; simp [H, hγ, hδ]
  · obtain ⟨q, hγ⟩ := hdec γ
    dsimp only [e]; simp [H, hγ]
  · obtain ⟨q, hγ⟩ := hdec γ
    simp only [H, errata2System_indist_iff, e, Equiv.coe_fn_mk, hγ, localView_asyncExec]
    exact syncLocalView_eq_of_eq_on_syncHeard fun x hx ↦ heq x (by
      simp only [errata2System_ho, hγ, localView_asyncExec, viewHeard_syncLocalView]; exact hx)

/-- Counterexample to `thm:char:unif` (`⇐`) and uniform `cor:consensusseparation`
(`paper.tex:919-929, 1037-1047`): `errata2System` satisfies all standing hypotheses (including
`IsIIASystem`) and admits a `unifTopology`-clopen partition preserving `v`-valence (with zero
inter-cell limit points), yet no uniform terminating consensus algorithm exists. -/
theorem errata2_unifClopenPartition_and_not_solvesUnifTerminating :
    errata2System.IsIIASystem ∧
    (∃ part : Bool → Set errata2System.toSystemModel.admissible,
      (∀ v, @IsClopen errata2System.toSystemModel.admissible
        errata2System.toSystemModel.unifTopology (part v)) ∧
      (∀ v w, v ≠ w → Disjoint (part v)
        (@derivedSet errata2System.toSystemModel.admissible
          errata2System.toSystemModel.unifTopology (part w))) ∧
      Pairwise (Disjoint on part) ∧ (⋃ v, part v) = Set.univ ∧
      ∀ v (γ : errata2System.toSystemModel.admissible),
        errata2System.toSystemModel.IsValent v γ.1 → γ ∈ part v) ∧
    ¬ ∃ Δ : TwoProc → AsyncConfig TwoProc Bool → Option Bool,
      errata2System.toSystemModel.SolvesUnifTerminating Δ := by
  let H := errata2System; let M := H.toSystemModel
  let _inst : TopologicalSpace M.admissible := M.unifTopology
  let part : Bool → Set M.admissible := fun v ↦ {γ | ∀ q ∈ M.obExec γ.1, M.execInitVal γ.1 q = v}
  have hdisj : Pairwise (Disjoint on part) := fun _ _ hvw ↦ Set.disjoint_left.mpr fun γ h₁ h₂ ↦
    let ⟨q, hq⟩ := M.nonempty_obExec γ.2; hvw ((h₁ q hq).symm.trans (h₂ q hq))
  have hcov : (⋃ v, part v) = Set.univ := Set.eq_univ_iff_forall.mpr fun γ ↦ by
    obtain ⟨I, q, hγ⟩ := errata2System_admissible_iff.mp γ.2
    refine Set.mem_iUnion.mpr ⟨I q, fun r hr ↦ ?_⟩
    simp only [M, H, M.mem_obExec_iff, hγ, errata2System_ob, asyncExec_obSet,
      Set.mem_singleton_iff] at hr
    rw [hr 0]; simp [M, H, hγ, SystemModel.execInitVal_apply]
  have hsep : ∀ {v w : Bool} {γ δ : M.admissible}, v ≠ w → γ ∈ part v → δ ∈ part w →
      (1 : ℝ) ≤ M.unifDist γ.1 δ.1 := fun {v w γ δ} hvw hγ hδ ↦ (M.le_unifDist_iff).mpr fun p ↦ by
    have hpos : 0 < M.configViewDist p (γ.1 0) (δ.1 0) := by
      rw [M.configViewDist_pos_iff]; rintro ⟨hind, hpγ, hpδ⟩
      obtain ⟨_, q₁, hγeq⟩ := errata2System_admissible_iff.mp γ.2
      obtain ⟨_, q₂, hδeq⟩ := errata2System_admissible_iff.mp δ.2
      have hq₁ob : q₁ ∈ M.obExec γ.1 := (M.mem_obExec_iff).mpr fun _ ↦ by simp [M, H, hγeq]
      have hq₂ob : q₂ ∈ M.obExec δ.1 := (M.mem_obExec_iff).mpr fun _ ↦ by simp [M, H, hδeq]
      have hpq₁ : p = q₁ := by simpa [M, H, hγeq] using hpγ
      have hpq₂ : p = q₂ := by simpa [M, H, hδeq] using hpδ
      have hi₁ := M.execInitVal_apply γ.1 p ▸ (hpq₁ ▸ hγ q₁ hq₁ob)
      have hi₂ := M.execInitVal_apply δ.1 p ▸ (hpq₂ ▸ hδ q₂ hq₂ob)
      exact hvw (hi₁.symm.trans ((M.initVal_eq_of_indist (γ.1 0) (δ.1 0) p hind).trans hi₂))
    rw [SystemModel.viewDist_apply]
    simpa using Metric.inv_two_pow_le_sequenceMinDist_of_pos (t := 0) hpos
  have hopen : ∀ v, @IsOpen M.admissible M.unifTopology (part v) := fun v ↦ by
    rw [SystemModel.unifTopology_def, Metric.isOpen_weakMetricTopology_iff]
    refine fun γ hγ ↦ ⟨1, zero_lt_one, fun δ hδ ↦ ?_⟩
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ δ)
    by_cases hvw : v = w
    · exact hvw ▸ hw
    · exact absurd (lt_of_lt_of_le (QuasiUniformity.mem_forwardOpenBall.mp hδ) (hsep hvw hγ hw))
        (lt_irrefl _)
  have hcl : ∀ v, @IsClopen M.admissible M.unifTopology (part v) := fun v ↦
    ⟨isOpen_compl_iff.mp (by
      have hc : (part v)ᶜ = part (!v) := Set.Subset.antisymm (fun γ hγ ↦
        let ⟨w, hw⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ γ)
        by cases v <;> cases w <;> simp_all) fun γ hnv hv ↦
        Set.disjoint_left.mp (hdisj (by cases v <;> decide : v ≠ !v)) hv hnv
      rw [hc]; exact hopen (!v)), hopen v⟩
  refine ⟨errata2System_isIIASystem, ⟨part, hcl,
    (no_limit_point_iff_isClopen_partition hdisj hcov).mpr hcl, hdisj, hcov,
    fun _ _ hv q _ ↦ hv.execInitVal_eq q⟩, ?_⟩
  rintro ⟨Δ, hΔ⟩
  let α₀ := asyncExec (fun _ ↦ false) (fun _ ↦ {.left}) errata2Deliver
  let α₁ := asyncExec (fun _ ↦ true) (fun _ ↦ {.right}) errata2Deliver
  let γ := asyncExec (fun | .left => false | .right => true) (fun _ ↦ {.right}) errata2Deliver
  have hα₀ : α₀ ∈ M.admissible := errata2System_admissible_iff.mpr ⟨_, .left, rfl⟩
  have hα₁ : α₁ ∈ M.admissible := errata2System_admissible_iff.mpr ⟨_, .right, rfl⟩
  have hγ : γ ∈ M.admissible := errata2System_admissible_iff.mpr ⟨_, .right, rfl⟩
  have hlob : .left ∈ M.obExec α₀ := (M.mem_obExec_iff).mpr fun _ ↦ by simp [M, H, α₀]
  have hrob : .right ∈ M.obExec α₁ := (M.mem_obExec_iff).mpr fun _ ↦ by simp [M, H, α₁]
  obtain ⟨t, v, hvt⟩ := hΔ.termination α₀ hα₀ .left hlob
  obtain rfl : v = false := hΔ.validity α₀ false
    ((M.isValent_iff).mpr ⟨hα₀, fun p ↦ by simp [M, H, α₀, SystemModel.execInitVal_apply]⟩)
    .left hlob t v hvt
  obtain ⟨s, w, hws⟩ := hΔ.termination α₁ hα₁ .right hrob
  obtain rfl : w = true := hΔ.validity α₁ true
    ((M.isValent_iff).mpr ⟨hα₁, fun p ↦ by simp [M, H, α₁, SystemModel.execInitVal_apply]⟩)
    .right hrob s w hws
  have hind_l : M.indist .left (α₀ t) (γ t) := by
    simp only [M, H, errata2System_indist_iff, α₀, γ, localView_asyncExec]
    exact syncLocalView_eq_of_never_twoProc (fun _ ↦ false)
      (fun | .left => false | .right => true) errata2Deliver rfl (fun _ h ↦ h) t
  have hind_r : M.indist .right (α₁ s) (γ s) := by
    simp only [M, H, errata2System_indist_iff, α₁, γ, localView_asyncExec]
    exact syncLocalView_eq_of_never_twoProc (fun _ ↦ true)
      (fun | .left => false | .right => true) errata2Deliver rfl (fun _ h ↦ h) s
  cases hΔ.unifAgreement γ hγ .left .right t s false true
    ((hΔ.isAlg.eq_of_indist hind_l).symm.trans hvt)
    ((hΔ.isAlg.eq_of_indist hind_r).symm.trans hws)

end Counterexample2

/-! ## 3. Counterexample to `thm:Schar:nonunif` (`⇐`) (`paper.tex:1263-1273`) -/

section Counterexample3

/-- Split communication graph partitioning `Fin 4` into `{0, 1}` and `{2, 3}`. -/
def errata3SplitStep (q p : Fin 4) : Prop := (q.val < 2 ∧ p.val < 2) ∨ (2 ≤ q.val ∧ 2 ≤ p.val)

theorem errata3SplitStep_def (q p : Fin 4) :
    errata3SplitStep q p = ((q.val < 2 ∧ p.val < 2) ∨ (2 ≤ q.val ∧ 2 ≤ p.val)) := by rfl

/-- Constant split communication pattern on `Fin 4` with empty kernel. -/
def errata3SplitPattern : CommPattern (Fin 4) := fun _ ↦ errata3SplitStep

theorem errata3SplitPattern_def : errata3SplitPattern = fun _ ↦ errata3SplitStep := by rfl

/-- Pattern running `errata3SplitStep` for `< k` rounds and the complete graph for `≥ k`. -/
def errata3TruncPattern (k : ℕ) : CommPattern (Fin 4) :=
  fun t q p ↦ if t < k then errata3SplitStep q p else True

theorem errata3TruncPattern_def (k : ℕ) :
    errata3TruncPattern k = fun t q p ↦ if t < k then errata3SplitStep q p else True := by rfl

/-- 4-process message adversary `{G_split} ∪ {G_k | k : ℕ}`. -/
def errata3MA : Set (CommPattern (Fin 4)) :=
  {errata3SplitPattern} ∪ Set.range errata3TruncPattern

theorem errata3MA_def :
    errata3MA = {errata3SplitPattern} ∪ Set.range errata3TruncPattern := by rfl

/-- Concrete 4-process IIA `HOSystem` witnessing the failure of `thm:Schar:nonunif` (`⇐`). -/
noncomputable def errata3System : HOSystem (Fin 4) (SyncConfig (Fin 4) Bool) Bool :=
  maHOSystem (Fin 4) Bool errata3MA

theorem errata3System_def : errata3System = maHOSystem (Fin 4) Bool errata3MA := by rfl

private lemma errata3SplitStep_other_false (p : Fin 4) :
    (if p.val < 2 then (2 : Fin 4) else 0) ≠ p ∧
      ¬ errata3SplitStep (if p.val < 2 then 2 else 0) p := by
  fin_cases p <;> simp [errata3SplitStep_def, Fin.ext_iff]

private lemma errata3_adm_iff {γ : ℕ → SyncConfig (Fin 4) Bool} :
    γ ∈ errata3System.toSystemModel.admissible ↔
      ∃ I : Fin 4 → Bool, ∃ G ∈ errata3MA, γ = syncExec I G := by
  rw [errata3System_def, maHOSystem_toSystemModel, maSystemModel_admissible_iff]

private lemma isOpen_singleton_truncPattern (I : Fin 4 → Bool) (k : ℕ)
    (hadm : syncExec I (errata3TruncPattern k) ∈ errata3System.toSystemModel.admissible) :
    @IsOpen errata3System.toSystemModel.admissible errata3System.toSystemModel.nonunifTopology
      ({⟨syncExec I (errata3TruncPattern k), hadm⟩} : Set _) := by
  let M := errata3System.toSystemModel
  rw [SystemModel.nonunifTopology_def, Metric.isOpen_weakMetricTopology_iff]; rintro γ rfl
  have hpow : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ 1 :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega : -((k + 1 : ℕ) : ℤ) ≤ 0)).trans_eq (zpow_zero 2)
  refine ⟨(2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), zpow_pos (by norm_num) _, fun δ hδ ↦ ?_⟩
  obtain ⟨p, _, hpdist⟩ := (M.nonunifDist_lt_iff hpow).mp
    (QuasiUniformity.mem_forwardOpenBall.mp hδ)
  obtain ⟨hind, _, _⟩ := (M.viewDist_lt_inv_two_pow_iff p _ δ.1 (k + 1)).mp hpdist (k + 1) le_rfl
  obtain ⟨J, G', hG', hδeq⟩ := errata3_adm_iff.mp δ.2
  have hview : syncLocalView I (errata3TruncPattern k) (k + 1) p =
      syncLocalView J G' (k + 1) p := by simpa [M, errata3System_def, hδeq] using hind
  obtain ⟨hq₀_ne, hq₀_not⟩ := errata3SplitStep_other_false p
  have hG'_edge : G' k _ p :=
    exists_edge_of_localView_eq hq₀_ne hview (by simp [errata3TruncPattern_def])
  obtain rfl : G' = errata3TruncPattern k := by
    rcases hG' with rfl | ⟨m, rfl⟩
    · exact False.elim (hq₀_not (by simpa [errata3SplitPattern_def] using hG'_edge))
    · have hm_le : m ≤ k := by_contra fun hlt ↦
        hq₀_not (by simpa [errata3TruncPattern_def, not_le.mp hlt] using hG'_edge)
      rcases hm_le.eq_or_lt with rfl | hmk
      · rfl
      · have hG_m := exists_edge_of_localView_eq hq₀_ne
          (syncLocalView_eq_of_le hview (Nat.succ_le_succ hm_le)).symm
          (by simp [errata3TruncPattern_def])
        simp only [errata3TruncPattern_def, hmk, ↓reduceIte] at hG_m
        exact False.elim (hq₀_not hG_m)
  obtain rfl : I = J := funext fun q ↦ mem_syncHeard_imp_init_eq ((mem_syncHeard_succ_iff
    (errata3TruncPattern k) k p q).mpr ⟨q, Or.inr (by simp [errata3TruncPattern_def]),
    self_mem_syncHeard _ k q⟩) hview
  exact Subtype.ext hδeq

/-- Counterexample to `thm:Schar:nonunif` (`⇐`) (`paper.tex:1263-1273`): `errata3System` is a
4-process IIA `HOSystem` whose `nonunifTopology` admits a semi-open partition preserving
`v`-valence, yet stabilizing consensus is unsolvable. -/
theorem errata3_semiOpenPartition_and_not_solvesStabilizing :
    errata3System.IsIIASystem ∧
    (∃ part : Bool → Set errata3System.toSystemModel.admissible,
      (∀ v, @TopologicalSpace.IsSemiOpen errata3System.toSystemModel.admissible
        errata3System.toSystemModel.nonunifTopology (part v)) ∧
      Pairwise (Disjoint on part) ∧ (⋃ v, part v) = Set.univ ∧
      ∀ v (γ : errata3System.toSystemModel.admissible),
        errata3System.toSystemModel.IsValent v γ.1 → γ ∈ part v) ∧
    ¬ ∃ Δ : Fin 4 → SyncConfig (Fin 4) Bool → Bool,
      errata3System.toSystemModel.SolvesStabilizing Δ := by
  let M := errata3System.toSystemModel
  have hIIA : errata3System.IsIIASystem :=
    maIsIIASystem (Fin 4) Bool ⟨errata3SplitPattern, Or.inl rfl⟩
  let part : Bool → Set M.admissible := fun v ↦ {γ | M.execInitVal γ.1 0 = v}
  have hso : ∀ v, @TopologicalSpace.IsSemiOpen M.admissible M.nonunifTopology (part v) :=
    fun v ↦ by
      let _inst : TopologicalSpace M.admissible := M.nonunifTopology
      rw [TopologicalSpace.isSemiOpen_iff]; intro γ hγmem
      obtain ⟨I, G, hG, hγeq⟩ := errata3_adm_iff.mp γ.2
      have hI0 : I 0 = v := by simpa [M, errata3System_def, hγeq, part] using hγmem
      rcases hG with rfl | ⟨k, rfl⟩
      · rw [mem_closure_iff]; intro U hUo hγU
        obtain ⟨k, hk⟩ := exists_nat_mem_of_isOpen_nonunif_sync
          (fun _ _ _ ↦ by simp [M, errata3System_def])
          (fun _ ↦ by simp [M, errata3System_def]) hUo hγU
        have hδadm := errata3_adm_iff.mpr ⟨I, errata3TruncPattern (k + 1), Or.inr ⟨k + 1, rfl⟩, rfl⟩
        exact ⟨⟨_, hδadm⟩, hk 0 ⟨_, hδadm⟩ fun t ht ↦ by
          simp only [hγeq, localView_syncExec]
          exact syncLocalView_eq_of_prefix rfl (fun r hr q p ↦ by
            simp [errata3SplitPattern_def, errata3TruncPattern_def,
              lt_of_lt_of_le hr (Nat.le_trans ht (Nat.le_succ k))]) 0,
          interior_maximal (Set.singleton_subset_iff.mpr (by
            simpa [part, M, errata3System_def] using hI0))
            (isOpen_singleton_truncPattern I (k + 1) hδadm) rfl⟩
      · refine subset_closure (interior_maximal (Set.singleton_subset_iff.mpr hγmem) ?_ rfl)
        rw [show γ = ⟨syncExec I (errata3TruncPattern k), hγeq ▸ γ.2⟩ from Subtype.ext hγeq]
        exact isOpen_singleton_truncPattern I k (hγeq ▸ γ.2)
  refine ⟨hIIA, ⟨part, hso, fun _ _ hvw ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      hvw (h₁.symm.trans h₂), Set.eq_univ_iff_forall.mpr fun γ ↦
      Set.mem_iUnion.mpr ⟨M.execInitVal γ.1 0, rfl⟩, fun _ _ hv ↦ hv.execInitVal_eq 0⟩, ?_⟩
  have hreach_inv : ∀ p k s, causalReachSteps errata3SplitPattern 0 k p s →
      (p.val < 2 → s.val < 2) ∧ (2 ≤ p.val → 2 ≤ s.val) := fun p k s hreach ↦ by
    induction k generalizing s with
    | zero => rw [causalReachSteps_zero] at hreach; subst hreach; exact ⟨id, id⟩
    | succ k ih =>
        obtain ⟨m, hm, hms⟩ := (causalReachSteps_succ _ _ _ _ _).mp hreach
        obtain ⟨h1, h2⟩ := ih m hm
        rcases hms with rfl | hedge
        · exact ⟨h1, h2⟩
        · simp only [errata3SplitPattern_def, errata3SplitStep_def] at hedge
          exact ⟨fun hp ↦ by have := h1 hp; omega, fun hp ↦ by have := h2 hp; omega⟩
  have hbc : errata3System.broadcasters (syncExec (fun _ ↦ false) errata3SplitPattern) = ∅ := by
    ext p; simp only [errata3System_def, maHOSystem_broadcasters_iff, mem_empty_iff_false,
      iff_false, not_forall]
    by_cases hp : p.val < 2
    · exact ⟨2, fun ⟨t, ht⟩ ↦ by
        have := (hreach_inv p t 2 ((mem_syncHeard_iff_causalReachSteps _ _ _ _).mp ht)).1 hp; omega⟩
    · exact ⟨0, fun ⟨t, ht⟩ ↦ by
        have := (hreach_inv p t 0 ((mem_syncHeard_iff_causalReachSteps _ _ _ _).mp ht)).2
          (by omega); omega⟩
  exact errata3System.not_solvesStabilizing_of_exists_broadcasters_empty hIIA
    ⟨_, errata3_adm_iff.mpr ⟨_, errata3SplitPattern, Or.inl rfl, rfl⟩, hbc⟩

end Counterexample3

/-! ## 4. Counterexample to `lem:nonproperreduction` & `§7.2.5` Properness Claims -/

section Counterexample4

private lemma oneMsg_admissible_iff {γ : ℕ → SyncConfig TwoProc Bool} :
    γ ∈ (oneMessageLLModel Bool).toSystemModel.admissible ↔
      ∃ I : TwoProc → Bool, ∃ G ∈ oneMessageLLPatterns, γ = syncExec I G := by
  rw [oneMessageLLModel_toSystemModel, maSystemModel_admissible_iff]

private lemma oneMsg_never_heard {G : CommPattern TwoProc} {t₀ : ℕ} {sender : TwoProc}
    (hsend : G t₀ =
      (match sender with | .left => LLStep.toRight | .right => LLStep.toLeft).toGraph)
    (hrest : ∀ t ≠ t₀, IsSilentGraph (G t)) (t : ℕ) : ¬ G t sender.other sender := by
  by_cases ht : t = t₀
  · subst ht; cases sender <;> simp [hsend]
  · simp [(isSilentGraph_iff (G t)).mp (hrest t ht)]

/-- Global decision characterization for ANY stabilizing consensus algorithm on
`oneMessageLLModel Bool`: the algorithm must stabilize to `I sender`. -/
theorem stabGlobalDecision_eq_init_sender_oneMessageLL
    (Δ : TwoProc → SyncConfig TwoProc Bool → Bool)
    (hΔ : (oneMessageLLModel Bool).toSystemModel.SolvesStabilizing Δ)
    {I : TwoProc → Bool} {G : CommPattern TwoProc} {t₀ : ℕ} {sender : TwoProc}
    (hsend : G t₀ =
      (match sender with | .left => LLStep.toRight | .right => LLStep.toLeft).toGraph)
    (hrest : ∀ t ≠ t₀, IsSilentGraph (G t))
    (hadm : syncExec I G ∈ (oneMessageLLModel Bool).toSystemModel.admissible) :
    (oneMessageLLModel Bool).toSystemModel.stabGlobalDecision Δ hΔ ⟨syncExec I G, hadm⟩ =
      I sender := by
  let M := (oneMessageLLModel Bool).toSystemModel
  have hG_mem := mem_oneMessageLLPatterns_iff.mpr ⟨t₀, by cases sender <;> simp [hsend], hrest⟩
  have hadm_const : syncExec (fun _ ↦ I sender) G ∈ M.admissible :=
    oneMsg_admissible_iff.mpr ⟨fun _ ↦ I sender, G, hG_mem, rfl⟩
  let γ_const : M.admissible := ⟨syncExec (fun _ ↦ I sender) G, hadm_const⟩
  exact (M.stabGlobalDecision_eq_of_forall_indist hΔ (γ := ⟨syncExec I G, hadm⟩) (δ := γ_const)
    (by simp [M]) (by simp [M]) fun t ↦ by
      simp only [M, oneMessageLLModel_toSystemModel, maSystemModel_indist_iff, γ_const,
        localView_syncExec]
      exact syncLocalView_eq_of_never_twoProc I (fun _ ↦ I sender) G rfl
        (oneMsg_never_heard hsend hrest) t).trans
    (M.stabGlobalDecision_eq_of_isValent hΔ
      ((M.isValent_iff).mpr ⟨hadm_const, fun p ↦ by simp [M, γ_const]⟩))

/-- Every decision set of ANY stabilizing consensus algorithm on `oneMessageLLModel Bool` has empty
interior in `nonunifTopology` (`lem:nonproperreduction`, `§7.2.5`). -/
theorem interior_decisionSet_eq_empty_oneMessageLL
    (Δ : TwoProc → SyncConfig TwoProc Bool → Bool)
    (hΔ : (oneMessageLLModel Bool).toSystemModel.SolvesStabilizing Δ) (v : Bool) :
    @interior (oneMessageLLModel Bool).toSystemModel.admissible
      (oneMessageLLModel Bool).toSystemModel.nonunifTopology
      (((oneMessageLLModel Bool).toSystemModel.stabGlobalDecision Δ hΔ) ⁻¹' {v}) = ∅ := by
  let M := (oneMessageLLModel Bool).toSystemModel
  let _inst : TopologicalSpace M.admissible := M.nonunifTopology
  rw [Set.eq_empty_iff_forall_notMem]; intro γ hγint
  obtain ⟨k, hk⟩ := exists_nat_mem_of_isOpen_nonunif_sync
    (fun _ _ _ ↦ by simp) (fun _ ↦ by simp) isOpen_interior hγint
  obtain ⟨I, G, hG, hγeq⟩ := oneMsg_admissible_iff.mp γ.2
  obtain ⟨t₀, hmsg, hrest⟩ := mem_oneMessageLLPatterns_iff.mp hG
  have mk_contra : ∀ (sender : TwoProc), G t₀ =
      (match sender with | .left => LLStep.toRight | .right => LLStep.toLeft).toGraph → False :=
    fun sender hsend ↦ by
    let G' : CommPattern TwoProc := fun t ↦ if t = k + 1 then
      (match sender.other with | .left => LLStep.toRight | .right => LLStep.toLeft).toGraph
      else LLStep.silent.toGraph
    let J : TwoProc → Bool := fun p ↦ if p = sender then I sender else !v
    have hG'rest : ∀ t ≠ k + 1, IsSilentGraph (G' t) := fun t ht ↦
      (isSilentGraph_iff _).mpr (by simp [G', ht])
    have hδadm : syncExec J G' ∈ M.admissible := oneMsg_admissible_iff.mpr
      ⟨J, G', mem_oneMessageLLPatterns_iff.mpr ⟨k + 1, by cases sender <;> simp [G'], hG'rest⟩, rfl⟩
    let δ : M.admissible := ⟨syncExec J G', hδadm⟩
    have hδeq : M.stabGlobalDecision Δ hΔ δ = v := interior_subset (hk sender δ fun t ht ↦ by
      simp only [hγeq, δ, localView_syncExec]
      induction t with
      | zero => simp [J]
      | succ t ih =>
          simp only [syncLocalView_succ, SyncLocalView.step.injEq]; funext q
          rcases TwoProc.eq_or_eq_other sender q with rfl | rfl
          · simp [ih (Nat.le_of_succ_le ht)]
          · simp [TwoProc.other_ne sender, oneMsg_never_heard hsend hrest t, G',
              show t ≠ k + 1 by omega])
    have hv_eq : (!v) = v :=
      (by simp [J, TwoProc.other_ne sender] : J sender.other = (!v)).symm.trans
        ((stabGlobalDecision_eq_init_sender_oneMessageLL Δ hΔ (sender := sender.other)
          (t₀ := k + 1) (by cases sender <;> simp [G']) hG'rest hδadm).symm.trans hδeq)
    cases v <;> simp at hv_eq
  exact hmsg.elim (mk_contra .left) (mk_contra .right)

/-- No admissible execution is an isolated point in `(oneMessageLLModel Bool).toSystemModel`
equipped with `nonunifTopology` (`§7.2.5`, contradicting `paper.tex:2289-2296`). -/
theorem not_isOpen_singleton_oneMessageLL
    (γ : (oneMessageLLModel Bool).toSystemModel.admissible) :
    ¬ @IsOpen (oneMessageLLModel Bool).toSystemModel.admissible
      (oneMessageLLModel Bool).toSystemModel.nonunifTopology ({γ} : Set _) := fun hiso ↦ by
  let M := (oneMessageLLModel Bool).toSystemModel; let _inst := M.nonunifTopology
  let hΔ := oneMsgAlg_solvesStabilizing_oneMessageLL Bool
  have hmem : γ ∈ interior ((M.stabGlobalDecision oneMsgAlg hΔ) ⁻¹'
      {M.stabGlobalDecision oneMsgAlg hΔ γ}) :=
    (interior_maximal (Set.singleton_subset_iff.mpr rfl) hiso) (Set.mem_singleton γ)
  rw [interior_decisionSet_eq_empty_oneMessageLL oneMsgAlg hΔ _] at hmem; exact hmem

/-- Counterexample to `lem:nonproperreduction` (`paper.tex:1443-1462`) and `§7.2.5` properness
claims (`paper.tex:2289-2296`): `oneMessageLLModel Bool` satisfies `IsIIASystem` and admits a
stabilizing consensus algorithm (`oneMsgAlg`), yet NO stabilizing consensus algorithm on it is
proper. -/
theorem not_isProperStabilizing_oneMessageLL :
    (oneMessageLLModel Bool).IsIIASystem ∧
    (oneMessageLLModel Bool).toSystemModel.SolvesStabilizing oneMsgAlg ∧
    ∀ (Δ : TwoProc → SyncConfig TwoProc Bool → Bool)
      (hΔ : (oneMessageLLModel Bool).toSystemModel.SolvesStabilizing Δ),
      ¬ (oneMessageLLModel Bool).toSystemModel.IsProperDecisionSets
          (fun v ↦ ((oneMessageLLModel Bool).toSystemModel.stabGlobalDecision Δ hΔ) ⁻¹' {v}) ∧
        ¬ (oneMessageLLModel Bool).IsProperStabilizing Δ hΔ := by
  let M := (oneMessageLLModel Bool).toSystemModel
  refine ⟨oneMessageLLModel_isIIASystem Bool, oneMsgAlg_solvesStabilizing_oneMessageLL Bool,
    fun Δ hΔ ↦ ?_⟩
  have hnot : ¬ M.IsProperDecisionSets (fun v ↦ (M.stabGlobalDecision Δ hΔ) ⁻¹' {v}) := by
    rw [SystemModel.isProperDecisionSets_def]; intro hprop
    obtain ⟨γ₀, hγ₀⟩ := (oneMessageLLModel_isIIASystem Bool).nonempty_admissibleWith (fun _ ↦ false)
    rcases hprop _ ⟨γ₀, ((HOSystem.mem_admissibleWith_iff _).mp hγ₀).1⟩ rfl with hcl | hiso
    · rw [interior_decisionSet_eq_empty_oneMessageLL Δ hΔ _,
        @closure_empty _ M.nonunifTopology] at hcl; exact hcl
    · exact not_isOpen_singleton_oneMessageLL _ hiso
  exact ⟨hnot, fun h ↦ hnot ((SystemModel.isProperStabilizing_def _ _ _).mp
    ((HOSystem.isProperStabilizing_iff _ _ _).mp h).2)⟩

end Counterexample4

/-! ## 5. General `LL` Cylinder Connectedness, `minMaxAlg` Properness & `lem:broadcastableCCs` -/

section Counterexample5

private lemma isConnected_llCyl
    {M₀ : SystemModel TwoProc (SyncConfig TwoProc Bool) Bool}
    (hind : ∀ p C₁ C₂, M₀.indist p C₁ C₂ ↔ C₁.localView p = C₂.localView p)
    (hob : ∀ C, M₀.ob C = Set.univ) {I : TwoProc → Bool} {σ : List LLStep}
    (hσ : ∀ g ∈ σ, IsLLGraph g.toGraph)
    (hAllAdm : ∀ G ∈ llPatterns, (∀ r (hr : r < σ.length), G r = σ[r].toGraph) →
      syncExec I G ∈ M₀.admissible) :
    @IsConnected M₀.admissible M₀.nonunifTopology
      {γ : M₀.admissible | ∃ G ∈ llPatterns,
        (∀ r (hr : r < σ.length), G r = σ[r].toGraph) ∧ γ.1 = syncExec I G} := by
  classical
  let _inst : TopologicalSpace M₀.admissible := M₀.nonunifTopology
  let C : Set M₀.admissible := {γ | ∃ G ∈ llPatterns,
    (∀ r (hr : r < σ.length), G r = σ[r].toGraph) ∧ γ.1 = syncExec I G}
  let Node := { τ : List LLStep // (∀ g ∈ τ, IsLLGraph g.toGraph) ∧ σ <+: τ }
  let snoc (τ : Node) (g : LLStep) (hg : IsLLGraph g.toGraph) : Node :=
    ⟨τ.1 ++ [g], List.forall_mem_append.mpr ⟨τ.2.1, by simp [hg]⟩,
      τ.2.2.trans (List.prefix_append _ _)⟩
  have hmkC_pref (τ : Node) (tail : LLStep) :
      ∀ r (hr : r < σ.length), llPatWith τ.1 tail r = σ[r].toGraph := fun r hr ↦ by
    simp only [llPatWith, lt_of_lt_of_le hr τ.2.2.length_le, ↓reduceDIte]
    exact congrArg LLStep.toGraph (τ.2.2.getElem hr).symm
  let mkC (τ : Node) (tail : LLStep) (htail : IsLLGraph tail.toGraph) : M₀.admissible :=
    ⟨syncExec I (llPatWith τ.1 tail),
      hAllAdm _ (llPatWith_isLLPattern τ.2.1 htail) (hmkC_pref τ tail)⟩
  have hmkC (τ : Node) (tail : LLStep) (htail : IsLLGraph tail.toGraph) : mkC τ tail htail ∈ C :=
    ⟨_, llPatWith_isLLPattern τ.2.1 htail, hmkC_pref τ tail, rfl⟩
  let σ₀ : Node := ⟨σ, hσ, List.prefix_rfl⟩
  refine ⟨⟨mkC σ₀ .toRight isLLGraph_toRight, hmkC σ₀ .toRight isLLGraph_toRight⟩,
    isPreconnected_iff_subset_of_disjoint.mpr fun U V hUo hVo hCUV hdisj ↦ ?_⟩
  by_contra hnot; rw [not_or] at hnot
  obtain ⟨α, hαC, hαnV⟩ := Set.not_subset.mp hnot.2
  obtain ⟨β, hβC, hβnU⟩ := Set.not_subset.mp hnot.1
  have hmemUV : ∀ {γ}, γ ∈ C → (γ ∈ V ↔ γ ∉ U) := fun {γ} hγC ↦
    ⟨fun hV hU ↦ ((Set.ext_iff.mp hdisj γ).mp ⟨hγC, hU, hV⟩).elim,
      fun hnU ↦ (hCUV hγC).resolve_left hnU⟩
  have hmid : ∀ (τ : Node) s₁ s₂ tail hs₁ hs₂ htail p,
      (∀ q, q = p ∨ s₁.toGraph q p) → (∀ q, q = p ∨ s₂.toGraph q p) → ¬ tail.toGraph p.other p →
      M₀.nonunifDist (mkC (snoc τ s₁ hs₁) tail htail).1
        (mkC (snoc τ s₂ hs₂) tail htail).1 = 0 := fun τ s₁ s₂ tail hs₁ hs₂ htail p h1 h2 ht ↦
    nonunifDist_eq_zero_of_localView_eq hind hob p fun t ↦ by
      simp only [mkC, snoc, localView_syncExec]
      exact syncLocalView_step_bridge_twoProc I τ.1 s₁ s₂ tail p h1 h2 ht t
  let IsSplit : Node → Prop := fun τ ↦
    ¬ (mkC τ .toRight isLLGraph_toRight ∈ U ↔ mkC τ .toLeft isLLGraph_toLeft ∈ U)
  have no_split_chain : ∀ {τ : Node},
      ¬ IsSplit (snoc τ .toRight isLLGraph_toRight) →
      ¬ IsSplit (snoc τ .both isLLGraph_both) → ¬ IsSplit (snoc τ .toLeft isLLGraph_toLeft) →
      (mkC τ .toRight isLLGraph_toRight ∈ U ↔ mkC τ .toLeft isLLGraph_toLeft ∈ U) ∧
      (∀ g hg, mkC (snoc τ g hg) .toRight isLLGraph_toRight ∈ U ↔
        mkC τ .toRight isLLGraph_toRight ∈ U) := fun {τ} hR hB hL ↦ by
    simp only [IsSplit, not_not] at hR hB hL
    have hself (s : LLStep) (hs : IsLLGraph s.toGraph) : mkC (snoc τ s hs) s hs = mkC τ s hs :=
      Subtype.ext (congrArg (syncExec I) (llPatWith_append_self τ.1 s))
    have hBR : mkC (snoc τ .both isLLGraph_both) .toRight isLLGraph_toRight ∈ U ↔
        mkC τ .toRight isLLGraph_toRight ∈ U := by
      rw [hB, ← mem_iff_of_isOpen_nonunif_of_dist_zero hUo (hmid τ .toRight .both .toLeft
        isLLGraph_toRight isLLGraph_both isLLGraph_toLeft .right (fun q ↦ by cases q <;> simp)
        (fun _ ↦ by simp) (by simp)), ← hR, hself .toRight isLLGraph_toRight]
    have hLR : mkC (snoc τ .toLeft isLLGraph_toLeft) .toRight isLLGraph_toRight ∈ U ↔
        mkC τ .toRight isLLGraph_toRight ∈ U := by
      rw [← mem_iff_of_isOpen_nonunif_of_dist_zero hUo (hmid τ .both .toLeft .toRight
        isLLGraph_both isLLGraph_toLeft isLLGraph_toRight .left (fun _ ↦ by simp)
        (fun q ↦ by cases q <;> simp) (by simp))]; exact hBR
    refine ⟨hLR.symm.trans (hL.trans (by rw [hself .toLeft isLLGraph_toLeft])), fun g hg ↦ ?_⟩
    rcases llStep_cases_of_isLLGraph hg with rfl | rfl | rfl <;>
      first | rw [hself .toRight isLLGraph_toRight] | exact hBR | exact hLR
  have approx_open : ∀ {γ : M₀.admissible} {W : Set M₀.admissible},
      IsOpen W → γ ∈ C → γ ∈ W → ∃ τ : Node, mkC τ .toRight isLLGraph_toRight ∈ W := by
    rintro γ W hWo ⟨G, hG, hGpref, hγeq⟩ hγW
    obtain ⟨k, hk⟩ := exists_nat_mem_of_isOpen_nonunif_sync hind hob hWo hγW
    let stepOf (t : ℕ) : LLStep := if G (σ.length + t) .left .right then
      (if G (σ.length + t) .right .left then .both else .toRight) else .toLeft
    have hstep : ∀ t, (stepOf t).toGraph = G (σ.length + t) := fun t ↦ by
      rcases (isLLGraph_iff _).mp ((mem_llPatterns_iff.mp hG) (σ.length + t)) with h | h | h <;>
        simp [stepOf, h]
    let τ : Node := ⟨σ ++ (List.range (k + 1)).map stepOf, List.forall_mem_append.mpr ⟨hσ, by
      simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ t _ rfl; rw [hstep t]; exact (mem_llPatterns_iff.mp hG) _⟩, List.prefix_append _ _⟩
    refine ⟨τ, hk .left _ fun t _ ↦ ?_⟩
    simp only [hγeq, mkC, localView_syncExec]
    refine syncLocalView_eq_of_prefix rfl (fun s hs _ _ ↦ ?_) (.left : TwoProc)
    have hsτ : s < τ.1.length := by simp [τ]; omega
    simp only [llPatWith, hsτ, ↓reduceDIte]
    by_cases hss : s < σ.length
    · simp [τ, List.getElem_append_left hss, hGpref s hss]
    · simp only [τ, List.length_append, List.length_map, List.length_range] at hsτ
      simp [τ, List.getElem_append_right (not_lt.mp hss), hstep,
        Nat.add_sub_cancel' (not_lt.mp hss)]
  obtain ⟨τ_α, hαW⟩ := approx_open hUo hαC ((hCUV hαC).resolve_right hαnV)
  obtain ⟨τ_β, hβW⟩ := approx_open hVo hβC ((hCUV hβC).resolve_left hβnU)
  have hsplit_exists : ∃ τ : Node, IsSplit τ := by_contra fun hnosplit ↦ by
    push Not at hnosplit
    have hpre : ∀ (ρ : List LLStep) (τ : Node), τ.1 = σ ++ ρ →
        (mkC τ .toRight isLLGraph_toRight ∈ U ↔ mkC σ₀ .toRight isLLGraph_toRight ∈ U) := by
      intro ρ; induction ρ using List.reverseRecOn with
      | nil => intro τ hρ; rw [show τ = σ₀ from Subtype.ext (hρ.trans (List.append_nil _))]
      | append_singleton ρ g ih =>
          intro τ hρ
          have hτ' : ∀ x ∈ σ ++ ρ, IsLLGraph x.toGraph := fun x hx ↦
            τ.2.1 x (by rw [hρ]; simp only [List.mem_append] at hx ⊢; tauto)
          have hg : IsLLGraph g.toGraph := τ.2.1 g (hρ ▸ by simp)
          rw [show τ = snoc ⟨σ ++ ρ, hτ', List.prefix_append _ _⟩ g hg from
              Subtype.ext (hρ.trans (List.append_assoc _ _ _).symm),
            (no_split_chain (hnosplit _) (hnosplit _) (hnosplit _)).2 g hg]; exact ih _ rfl
    obtain ⟨ρ_β, hρ_β⟩ := τ_β.2.2; obtain ⟨ρ_α, hρ_α⟩ := τ_α.2.2
    exact (hmemUV (hmkC τ_β .toRight isLLGraph_toRight)).mp hβW
      ((hpre ρ_β τ_β hρ_β.symm).mpr ((hpre ρ_α τ_α hρ_α.symm).mp hαW))
  obtain ⟨τ₀, hsplit₀⟩ := hsplit_exists
  have step_split : ∀ τ : Node, IsSplit τ →
      ∃ g : LLStep, ∃ (hg : IsLLGraph g.toGraph), IsSplit (snoc τ g hg) := fun τ hsp ↦
    if h1 : IsSplit (snoc τ .toRight isLLGraph_toRight) then ⟨.toRight, isLLGraph_toRight, h1⟩
    else if h2 : IsSplit (snoc τ .both isLLGraph_both) then ⟨.both, isLLGraph_both, h2⟩
    else ⟨.toLeft, isLLGraph_toLeft, fun h3 ↦ hsp (no_split_chain h1 h2 (not_not.mpr h3)).1⟩
  let chain : ℕ → { τ : Node // IsSplit τ } := Nat.rec ⟨τ₀, hsplit₀⟩ fun _ c ↦
    let h := step_split c.1 c.2; ⟨snoc c.1 h.choose h.choose_spec.choose, h.choose_spec.choose_spec⟩
  have hchain_len : ∀ n, (chain n).1.1.length = τ₀.1.length + n := fun n ↦ by
    induction n with | zero => rfl | succ n ih =>
      rw [show (chain (n + 1)).1.1 = (chain n).1.1 ++ [(step_split (chain n).1 (chain n).2).choose]
        from rfl]; simp [ih, Nat.add_assoc]
  have hchain_pre : ∀ {m n}, m ≤ n → (chain m).1.1 <+: (chain n).1.1 := fun {m n} hmn ↦ by
    induction n, hmn using Nat.le_induction with
    | base => exact List.prefix_rfl | succ k _ ih => exact ih.trans (List.prefix_append _ _)
  let G_lim : CommPattern TwoProc := fun t ↦
    ((chain (t + 1)).1.1[t]'(by rw [hchain_len (t + 1)]; omega)).toGraph
  have hG_lim_agree : ∀ n t (ht : t < (chain n).1.1.length),
      G_lim t = ((chain n).1.1[t]).toGraph := fun n t ht ↦ by
    have ht1 : t < (chain (t + 1)).1.1.length := by rw [hchain_len (t + 1)]; omega
    rcases le_or_gt (t + 1) n with hle | hlt
    · exact congrArg LLStep.toGraph ((hchain_pre hle).getElem ht1)
    · exact congrArg LLStep.toGraph ((hchain_pre hlt.le).getElem ht).symm
  have hG_lim_ll : G_lim ∈ llPatterns :=
    (mem_llPatterns_iff).mpr fun t ↦ (chain (t + 1)).1.2.1 _ (List.getElem_mem _)
  have hG_lim_pref : ∀ r (hr : r < σ.length), G_lim r = σ[r].toGraph := fun r hr ↦ by
    rw [hG_lim_agree 0 r (lt_of_lt_of_le hr (chain 0).1.2.2.length_le)]
    exact congrArg LLStep.toGraph ((chain 0).1.2.2.getElem hr).symm
  let γ_lim : M₀.admissible := ⟨syncExec I G_lim, hAllAdm G_lim hG_lim_ll hG_lim_pref⟩
  have approx_contra : ∀ {W : Set M₀.admissible}, IsOpen W → γ_lim ∈ W →
      ∃ n, mkC (chain n).1 .toRight isLLGraph_toRight ∈ W ∧
        mkC (chain n).1 .toLeft isLLGraph_toLeft ∈ W := fun {W} hWo hγW ↦ by
    obtain ⟨n, hn⟩ := exists_nat_mem_of_isOpen_nonunif_sync hind hob hWo hγW
    refine ⟨n, ?_, ?_⟩ <;> refine hn .left _ fun t _ ↦ ?_ <;>
    · simp only [γ_lim, mkC, localView_syncExec]
      refine syncLocalView_eq_of_prefix rfl (fun s hs _ _ ↦ ?_) (.left : TwoProc)
      have hsn : s < (chain n).1.1.length := by rw [hchain_len n]; omega
      rw [hG_lim_agree n s hsn]; simp [llPatWith, hsn]
  by_cases hUlim : γ_lim ∈ U
  · obtain ⟨n, hRU, hLU⟩ := approx_contra hUo hUlim; exact (chain n).2 (iff_of_true hRU hLU)
  · obtain ⟨n, hRV, hLV⟩ := approx_contra hVo
      ((hmemUV ⟨G_lim, hG_lim_ll, hG_lim_pref, rfl⟩).mpr hUlim)
    exact (chain n).2 (iff_of_false ((hmemUV (hmkC (chain n).1 .toRight isLLGraph_toRight)).mp hRV)
      ((hmemUV (hmkC (chain n).1 .toLeft isLLGraph_toLeft)).mp hLV))

private lemma isConnected_llFiber
    {M₀ : SystemModel TwoProc (SyncConfig TwoProc Bool) Bool}
    (hind : ∀ p C₁ C₂, M₀.indist p C₁ C₂ ↔ C₁.localView p = C₂.localView p)
    (hob : ∀ C, M₀.ob C = Set.univ) {I : TwoProc → Bool}
    (hAllAdm : ∀ G ∈ llPatterns, syncExec I G ∈ M₀.admissible) :
    @IsConnected M₀.admissible M₀.nonunifTopology
      {γ : M₀.admissible | ∃ G ∈ llPatterns, γ.1 = syncExec I G} := by
  simpa using isConnected_llCyl hind hob (σ := []) (by simp) fun G hG _ ↦ hAllAdm G hG

/-- Exact characterization of the `true`-decision set of `minMaxAlg` on `llModel Bool`. -/
theorem stabGlobalDecision_minMaxAlg_ll_eq_true_iff
    (γ : (llModel Bool).toSystemModel.admissible) :
    (llModel Bool).toSystemModel.stabGlobalDecision minMaxAlg (minMaxAlg_solvesStabilizing_ll Bool)
        γ = true ↔
      ∃ I : TwoProc → Bool, ∃ G ∈ llPatterns, γ.1 = syncExec I G ∧
        ((I .left = true ∧ I .right = true) ∨
         (I .left = false ∧ I .right = true ∧ ∀ t, G t = LLStep.toLeft.toGraph) ∨
         (I .left = true ∧ I .right = false ∧ ∀ t, G t = LLStep.toRight.toGraph)) := by
  obtain ⟨I, G, hG, hγeq⟩ := ll_admissible_iff.mp γ.2
  rw [stabGlobalDecision_minMaxAlg_ll_eq_iff (V := Bool) γ true]
  have hbc : ((llModel Bool).broadcasters γ.1).Nonempty :=
    llModel_nonempty_broadcasters (hγeq ▸ γ.2)
  have hall : ((∃ b ∈ (llModel Bool).broadcasters γ.1,
        (llModel Bool).toSystemModel.execInitVal γ.1 b = true) ∧
      ∀ b ∈ (llModel Bool).broadcasters γ.1,
        true ≤ (llModel Bool).toSystemModel.execInitVal γ.1 b) ↔
      ∀ b ∈ (llModel Bool).broadcasters γ.1, I b = true := by
    refine ⟨fun ⟨_, hle⟩ b hb ↦ ?_, fun h ↦ let ⟨b₀, hb₀⟩ := hbc
      ⟨⟨b₀, hb₀, by simpa [hγeq] using h b₀ hb₀⟩,
        fun b hb ↦ by simpa [hγeq] using (h b hb).ge⟩⟩
    have h1 := hle b hb
    simp only [hγeq, llModel_toSystemModel, maSystemModel_execInitVal] at h1
    cases h2 : I b
    · rw [h2] at h1; exact absurd h1 (by decide)
    · rfl
  have hbc_iff : ∀ (p_f : TwoProc) (step : LLStep),
      (∀ g, IsLLGraph g → ¬ g p_f p_f.other → g = step.toGraph) → ¬ step.toGraph p_f p_f.other →
      (p_f ∉ (llModel Bool).broadcasters (syncExec I G) ↔ ∀ t, G t = step.toGraph) := by
    intro p_f step hstep hno
    rw [ll_broadcasters_iff]
    refine ⟨fun hn t ↦ hstep _ ((mem_llPatterns_iff.mp hG) t) fun hed ↦ hn fun q ↦ ?_,
      fun hall hcon ↦ ?_⟩
    · rcases TwoProc.eq_or_eq_other p_f q with hq | hq
      · exact ⟨0, hq ▸ self_mem_syncHeard G 0 p_f⟩
      · exact ⟨t + 1, (mem_syncHeard_succ_iff G t q p_f).mpr
          ⟨p_f, Or.inr (hq ▸ hed), self_mem_syncHeard G t p_f⟩⟩
    · obtain ⟨t, ht⟩ := hcon p_f.other
      have hnev : ∀ s, ¬ G s p_f.other.other p_f.other := fun s ↦ by
        rw [TwoProc.other_other, hall s]; exact hno
      rw [syncHeard_eq_singleton_twoProc hnev t, Set.mem_singleton_iff] at ht
      exact TwoProc.other_ne p_f ht.symm
  have hL : (.left ∉ (llModel Bool).broadcasters (syncExec I G)) ↔
      ∀ t, G t = LLStep.toLeft.toGraph :=
    hbc_iff .left .toLeft (fun g hg hn ↦ by
      rcases (isLLGraph_iff _).mp hg with h | h | h <;> simp_all) (by simp)
  have hR : (.right ∉ (llModel Bool).broadcasters (syncExec I G)) ↔
      ∀ t, G t = LLStep.toRight.toGraph :=
    hbc_iff .right .toRight (fun g hg hn ↦ by
      rcases (isLLGraph_iff _).mp hg with h | h | h <;> simp_all) (by simp)
  have heval : (∀ b ∈ (llModel Bool).broadcasters γ.1, I b = true) ↔
      ((I .left = true ∧ I .right = true) ∨
       (I .left = false ∧ I .right = true ∧ ∀ t, G t = LLStep.toLeft.toGraph) ∨
       (I .left = true ∧ I .right = false ∧ ∀ t, G t = LLStep.toRight.toGraph)) := by
    rw [hγeq]
    constructor
    · intro h
      cases hl : I .left <;> cases hr : I .right
      · obtain ⟨b, hb⟩ := hbc; rw [hγeq] at hb
        have := h b hb; cases b <;> simp_all
      · exact Or.inr (Or.inl ⟨rfl, rfl, hL.mp fun hb ↦ Bool.false_ne_true (hl ▸ h .left hb)⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, hR.mp fun hb ↦ Bool.false_ne_true (hr ▸ h .right hb)⟩)
      · exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨hl, hr⟩ | ⟨_, hr, hAll⟩ | ⟨hl, _, hAll⟩) b hb
      · cases b <;> [exact hl; exact hr]
      · cases b with | left => exact False.elim (hL.mpr hAll hb) | right => exact hr
      · cases b with | left => exact hl | right => exact False.elim (hR.mpr hAll hb)
  rw [hall, heval]
  refine ⟨fun h ↦ ⟨I, G, hG, hγeq, h⟩, fun ⟨I', G', _, hγeq', hcond⟩ ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := syncExec_injective (hγeq.symm.trans hγeq'); exact hcond

/-- `minMaxAlg` solves proper stabilizing consensus on `llModel Bool` (`§7.2.1`). -/
theorem llModel_minMaxAlg_isProperStabilizing :
    (llModel Bool).IsProperStabilizing minMaxAlg (minMaxAlg_solvesStabilizing_ll Bool) :=
  minMaxAlg_isProperStabilizing_ll

/-- Counterexample to `lem:broadcastableCCs` (`paper.tex:1524-1529`) and `cor:broadcastablePS`
(`paper.tex:1591-1594`): in `llModel Bool` with `minMaxAlg` (which is proper stabilizing), the
connected component of `(false, false), →^ω` inside `Σ_false` contains `(false, false), ←^ω`, is
not broadcastable, and contains no `true`-valent execution. -/
theorem broadcastableCCs_counterexample_llModel :
    ∃ (γ₀ : (llModel Bool).toSystemModel.admissible),
      let hΔ := minMaxAlg_solvesStabilizing_ll Bool
      let decFalse := ((llModel Bool).toSystemModel.stabGlobalDecision minMaxAlg hΔ) ⁻¹' {false}
      let CC := @connectedComponentIn (llModel Bool).toSystemModel.admissible
        (llModel Bool).toSystemModel.nonunifTopology decFalse γ₀
      γ₀.1 = syncExec (fun _ ↦ false) (fun _ ↦ LLStep.toRight.toGraph) ∧
      γ₀ ∈ decFalse ∧
      (∃ γ₁ : (llModel Bool).toSystemModel.admissible,
        γ₁.1 = syncExec (fun _ ↦ false) (fun _ ↦ LLStep.toLeft.toGraph) ∧ γ₁ ∈ CC) ∧
      ¬ (llModel Bool).IsBroadcastable CC ∧
      ¬ ∃ γ ∈ CC, (llModel Bool).toSystemModel.IsValent true γ.1 := by
  let M := (llModel Bool).toSystemModel
  let _inst : TopologicalSpace M.admissible := M.nonunifTopology
  let hΔ := minMaxAlg_solvesStabilizing_ll Bool
  let decFalse := (M.stabGlobalDecision minMaxAlg hΔ) ⁻¹' {false}
  let γ₀ : M.admissible := ⟨syncExec (fun _ ↦ false) (fun _ ↦ LLStep.toRight.toGraph),
    ll_admissible_iff.mpr ⟨_, _, const_llPatterns isLLGraph_toRight, rfl⟩⟩
  let γ₁ : M.admissible := ⟨syncExec (fun _ ↦ false) (fun _ ↦ LLStep.toLeft.toGraph),
    ll_admissible_iff.mpr ⟨_, _, const_llPatterns isLLGraph_toLeft, rfl⟩⟩
  have hF₀_sub : {γ : M.admissible | ∃ G ∈ llPatterns, γ.1 = syncExec (fun _ ↦ false) G} ⊆
      decFalse := fun γ ⟨_, _, hγeq⟩ ↦
    M.stabGlobalDecision_eq_of_isValent hΔ ((M.isValent_iff).mpr ⟨γ.2, fun p ↦ by simp [M, hγeq]⟩)
  have hF₀_CC : {γ : M.admissible | ∃ G ∈ llPatterns, γ.1 = syncExec (fun _ ↦ false) G} ⊆
      connectedComponentIn decFalse γ₀ :=
    (isConnected_llFiber (fun _ _ _ ↦ by simp) (fun _ ↦ by simp) fun G hG ↦
      ll_admissible_iff.mpr ⟨_, G, hG, rfl⟩).isPreconnected.subset_connectedComponentIn
      ⟨_, const_llPatterns isLLGraph_toRight, rfl⟩ hF₀_sub
  refine ⟨γ₀, rfl, hF₀_sub ⟨_, const_llPatterns isLLGraph_toRight, rfl⟩,
    ⟨γ₁, rfl, hF₀_CC ⟨_, const_llPatterns isLLGraph_toLeft, rfl⟩⟩, ?_, ?_⟩
  · rw [HOSystem.isBroadcastable_def]; rintro ⟨b, hb⟩
    rw [HOSystem.isBroadcastableBy_iff_mem_broadcasters] at hb
    cases b <;> [obtain ⟨t, ht⟩ := (ll_broadcasters_iff.mp
        (hb γ₁ (hF₀_CC ⟨_, const_llPatterns isLLGraph_toLeft, rfl⟩))) .right;
      obtain ⟨t, ht⟩ := (ll_broadcasters_iff.mp
        (hb γ₀ (hF₀_CC ⟨_, const_llPatterns isLLGraph_toRight, rfl⟩))) .left] <;>
    · rw [syncHeard_eq_singleton_twoProc (fun _ ↦ by simp) t, mem_singleton_iff] at ht; cases ht
  · rintro ⟨γ, hγCC, hval⟩
    exact Bool.false_ne_true ((connectedComponentIn_subset _ γ₀ hγCC :
      M.stabGlobalDecision minMaxAlg hΔ γ = false).symm.trans
      (M.stabGlobalDecision_eq_of_isValent hΔ hval))

end Counterexample5

/-! ## 6. Counterexample to `lem:broadcastablediameter` (`paper.tex:1560-1564`) -/

section Counterexample6

/-- Broadcast-from-`0` step graph on `Fin 4`. -/
def errata6G1 : CommPattern (Fin 4) := fun _ q p ↦ q = p ∨ q = 0

theorem errata6G1_def : errata6G1 = fun (_ : ℕ) (q p : Fin 4) ↦ q = p ∨ q = 0 := by rfl

/-- Single-edge `0 → 1` step graph on `Fin 4`. -/
def errata6G2 : CommPattern (Fin 4) := fun _ q p ↦ q = p ∨ (q = 0 ∧ p = 1)

theorem errata6G2_def : errata6G2 = fun (_ : ℕ) (q p : Fin 4) ↦ q = p ∨ (q = 0 ∧ p = 1) := by rfl

/-- Silent step graph on `Fin 4`. -/
def errata6G3 : CommPattern (Fin 4) := fun _ q p ↦ q = p

theorem errata6G3_def : errata6G3 = fun (_ : ℕ) (q p : Fin 4) ↦ q = p := by rfl

/-- 4-process message adversary `{G₁, G₂, G₃}`. -/
def errata6MA : Set (CommPattern (Fin 4)) := {errata6G1, errata6G2, errata6G3}

theorem errata6MA_def : errata6MA = {errata6G1, errata6G2, errata6G3} := by rfl

/-- 4-process IIA `HOSystem` for subspace-connectedness failure in `lem:broadcastablediameter`. -/
noncomputable def errata6System : HOSystem (Fin 4) (SyncConfig (Fin 4) Bool) Bool :=
  maHOSystem (Fin 4) Bool errata6MA

theorem errata6System_def : errata6System = maHOSystem (Fin 4) Bool errata6MA := by rfl

private lemma errata6_broadcasters_iff {I : Fin 4 → Bool} {G : CommPattern (Fin 4)} {p : Fin 4} :
    p ∈ errata6System.broadcasters (syncExec I G) ↔ ∀ q, ∃ t, p ∈ syncHeard G t q := by
  rw [errata6System_def, maHOSystem_broadcasters_iff]

/-- Counterexample to `lem:broadcastablediameter` (`paper.tex:1560-1564`): `A = {γ₀, γ₁}` is
broadcastable by `0` and connected in the ambient `nonunifTopology` subspace topology, yet
`execInitVal γ₀ 0 ≠ execInitVal γ₁ 0` and `1 / 2 < execDiameter nonunifDist A`. -/
theorem errata6_broadcastableDiameter_counterexample :
    let I0000 : Fin 4 → Bool := fun _ ↦ false
    let I1111 : Fin 4 → Bool := fun _ ↦ true
    ∃ γ₀ γ₁ : errata6System.toSystemModel.admissible,
      γ₀.1 = syncExec I0000 errata6G1 ∧ γ₁.1 = syncExec I1111 errata6G1 ∧
      errata6System.IsIIASystem ∧
      errata6System.IsBroadcastableBy ({γ₀, γ₁} : Set errata6System.toSystemModel.admissible) 0 ∧
      @IsConnected errata6System.toSystemModel.admissible
        errata6System.toSystemModel.nonunifTopology {γ₀, γ₁} ∧
      errata6System.toSystemModel.execInitVal γ₀.1 0 ≠
        errata6System.toSystemModel.execInitVal γ₁.1 0 ∧
      (1 / 2 : ℝ) < execDiameter
        (fun x y : errata6System.toSystemModel.admissible ↦
          errata6System.toSystemModel.nonunifDist x.1 y.1) {γ₀, γ₁} := by
  let M := errata6System.toSystemModel
  let I0000 : Fin 4 → Bool := fun _ ↦ false
  let I0011 : Fin 4 → Bool := fun p ↦ decide (2 ≤ p.val)
  let I1111 : Fin 4 → Bool := fun _ ↦ true
  have mkAdm : ∀ I {G}, G ∈ errata6MA → syncExec I G ∈ M.admissible := fun I {G} hG ↦ by
    rw [show M = errata6System.toSystemModel from rfl, errata6System_def,
      maHOSystem_toSystemModel, maSystemModel_admissible_iff]
    exact ⟨I, G, hG, rfl⟩
  let γ₀ : M.admissible := ⟨syncExec I0000 errata6G1, mkAdm I0000 (Or.inl rfl)⟩
  let α : M.admissible := ⟨syncExec I0011 errata6G2, mkAdm I0011 (Or.inr (Or.inl rfl))⟩
  let β : M.admissible := ⟨syncExec I1111 errata6G2, mkAdm I1111 (Or.inr (Or.inl rfl))⟩
  let γ₁ : M.admissible := ⟨syncExec I1111 errata6G1, mkAdm I1111 (Or.inl rfl)⟩
  have hind : ∀ p C₁ C₂, M.indist p C₁ C₂ ↔ C₁.localView p = C₂.localView p := fun _ _ _ ↦ by
    simp [M, errata6System_def]
  have hob : ∀ C, M.ob C = Set.univ := fun _ ↦ by simp [M, errata6System_def]
  have h0_α : M.nonunifDist γ₀.1 α.1 = 0 :=
    nonunifDist_eq_zero_of_localView_eq hind hob 1 fun t ↦ by
      have hlt2 : ∀ t (p : Fin 4), p.val < 2 →
          syncLocalView I0000 errata6G1 t p = syncLocalView I0011 errata6G2 t p := fun t ↦ by
        induction t with
        | zero => intro p hp; simp [I0000, I0011, show ¬ 2 ≤ p.val by omega]
        | succ t ih =>
            intro p hp; simp only [syncLocalView_succ, SyncLocalView.step.injEq]; funext q
            have heq : (q = p ∨ errata6G1 t q p) ↔ (q = p ∨ errata6G2 t q p) := by
              simp only [errata6G1_def, errata6G2_def]; rcases p with ⟨_ | _ | _ | _, _⟩ <;> omega
            by_cases h1 : q = p ∨ errata6G1 t q p
            · have hq : q.val < 2 := h1.elim (fun h ↦ h ▸ hp) fun h ↦ by
                simp only [errata6G1_def] at h; rcases h with rfl | h <;> [exact hp; omega]
              simp [h1, heq.mp h1, ih q hq]
            · simp [h1, show ¬ (q = p ∨ errata6G2 t q p) from fun h ↦ h1 (heq.mpr h)]
      simpa [γ₀, α, localView_syncExec] using hlt2 t 1 (by decide)
  have hα_β : M.nonunifDist α.1 β.1 = 0 :=
    nonunifDist_eq_zero_of_localView_eq hind hob 2 fun t ↦ by
      simp only [α, β, localView_syncExec]
      exact syncLocalView_eq_of_eq_on_syncHeard fun q hq ↦ by
        rw [syncHeard_eq_singleton_of_never (fun _ q hne h ↦ by
          simp only [errata6G2_def] at h; rcases h with rfl | ⟨_, h2⟩ <;> simp_all) t,
          mem_singleton_iff] at hq
        subst hq; simp [I0011, I1111]
  have hβ_1 : M.nonunifDist β.1 γ₁.1 = 0 :=
    nonunifDist_eq_zero_of_localView_eq hind hob 0 fun t ↦ by
      simp only [β, γ₁, localView_syncExec]; induction t with
      | zero => simp
      | succ t ih =>
          simp only [syncLocalView_succ, SyncLocalView.step.injEq]; funext q
          by_cases hq : q = 0
          · subst hq; simp [ih]
          · simp [errata6G2_def, errata6G1_def, hq]
  have hconn : @IsConnected M.admissible M.nonunifTopology {γ₀, γ₁} := by
    let _inst : TopologicalSpace M.admissible := M.nonunifTopology
    have hstep : ∀ {W : Set _}, IsOpen W → γ₀ ∈ W → γ₁ ∈ W := fun hWo h0W ↦
      mem_of_isOpen_nonunif_of_dist_zero hWo (mem_of_isOpen_nonunif_of_dist_zero hWo
        (mem_of_isOpen_nonunif_of_dist_zero hWo h0W h0_α) hα_β) hβ_1
    exact ⟨⟨γ₀, Or.inl rfl⟩, isPreconnected_iff_subset_of_disjoint.mpr fun U V hUo hVo hUV _ ↦
      (hUV (Set.mem_insert γ₀ _)).elim (fun h ↦ Or.inl fun _ hx ↦ hx.elim (· ▸ h) (· ▸ hstep hUo h))
        fun h ↦ Or.inr fun _ hx ↦ hx.elim (· ▸ h) (· ▸ hstep hVo h)⟩
  have h1le : (1 : ℝ) ≤ M.nonunifDist γ₀.1 γ₁.1 := (M.le_nonunifDist_iff le_rfl).mpr fun p _ ↦ by
    have hpos : 0 < M.configViewDist p (γ₀.1 0) (γ₁.1 0) := by
      rw [M.configViewDist_pos_iff]; rintro ⟨hind0, _⟩
      have h := M.initVal_eq_of_indist _ _ p hind0
      simp [M, errata6System_def, γ₀, γ₁, I0000, I1111] at h
    rw [SystemModel.viewDist_apply]; simpa using Metric.inv_two_pow_le_sequenceMinDist_of_pos hpos
  refine ⟨γ₀, γ₁, rfl, rfl, maIsIIASystem (Fin 4) Bool ⟨errata6G1, Or.inl rfl⟩, ?_, hconn,
    by simp [errata6System_def, γ₀, γ₁, I0000, I1111],
    (by norm_num : (1 / 2 : ℝ) < 1).trans_le (h1le.trans (le_execDiameter_of_mem (B := 1)
      (fun x _ y _ ↦ M.nonunifDist_le_one x.1 y.1)
      (Set.mem_insert γ₀ _) (Set.mem_insert_of_mem γ₀ rfl)))⟩
  rw [HOSystem.isBroadcastableBy_iff_mem_broadcasters]; rintro γ (rfl | rfl) <;>
  · simp only [γ₀, γ₁]; rw [errata6_broadcasters_iff]
    exact fun q ↦ ⟨1, (mem_syncHeard_succ_iff errata6G1 0 q 0).mpr
      ⟨0, Or.inr (by simp [errata6G1_def]), self_mem_syncHeard _ 0 0⟩⟩

end Counterexample6

/-! ## 7. Counterexample to `§7.2.1` Single-Pair Exclusion Claim (`paper.tex:1984-1986`) -/

section Counterexample7

/-- Left excluded corner execution `(true, false), →^ω` (`§7.2.1`). -/
def llCornerLeft : ℕ → SyncConfig TwoProc Bool :=
  syncExec (fun | .left => true | .right => false) (fun _ ↦ LLStep.toRight.toGraph)

theorem llCornerLeft_def : llCornerLeft =
    syncExec (fun | .left => true | .right => false) (fun _ ↦ LLStep.toRight.toGraph) := by rfl

/-- Right excluded corner execution `(false, true), ←^ω` (`§7.2.1`). -/
def llCornerRight : ℕ → SyncConfig TwoProc Bool :=
  syncExec (fun | .left => false | .right => true) (fun _ ↦ LLStep.toLeft.toGraph)

theorem llCornerRight_def : llCornerRight =
    syncExec (fun | .left => false | .right => true) (fun _ ↦ LLStep.toLeft.toGraph) := by rfl

/-- `SystemModel` obtained by restricting `(llModel Bool).toSystemModel.admissible` to
`admissible \ {llCornerLeft, llCornerRight}`. -/
noncomputable def llRestrictedModel : SystemModel TwoProc (SyncConfig TwoProc Bool) Bool where
  indist := (llModel Bool).toSystemModel.indist
  indist_equiv := (llModel Bool).toSystemModel.indist_equiv
  ob := (llModel Bool).toSystemModel.ob
  admissible := (llModel Bool).toSystemModel.admissible \ {llCornerLeft, llCornerRight}
  ob_anti γ hγ := (llModel Bool).toSystemModel.ob_anti γ hγ.1
  obExec_nonempty γ hγ := (llModel Bool).toSystemModel.obExec_nonempty γ hγ.1
  weakClock := (llModel Bool).toSystemModel.weakClock
  weakClock_le γ hγ := (llModel Bool).toSystemModel.weakClock_le γ hγ.1
  tendsto_weakClock γ hγ := (llModel Bool).toSystemModel.tendsto_weakClock γ hγ.1
  fullInfoRecall γ hγ δ hδ := (llModel Bool).toSystemModel.fullInfoRecall γ hγ.1 δ hδ.1
  historyRecall γ hγ δ hδ := (llModel Bool).toSystemModel.historyRecall γ hγ.1 δ hδ.1
  initVal := (llModel Bool).toSystemModel.initVal
  initVal_eq_of_indist := (llModel Bool).toSystemModel.initVal_eq_of_indist

private lemma llRestricted_adm_iff {γ : ℕ → SyncConfig TwoProc Bool} :
    γ ∈ llRestrictedModel.admissible ↔
      (∃ I : TwoProc → Bool, ∃ G ∈ llPatterns, γ = syncExec I G) ∧
      γ ≠ llCornerLeft ∧ γ ≠ llCornerRight := by
  change (γ ∈ (llModel Bool).toSystemModel.admissible ∧
    γ ∉ ({llCornerLeft, llCornerRight} : Set _)) ↔ _
  rw [ll_admissible_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]

private lemma llRestricted_indist_iff (p : TwoProc) (C₁ C₂ : SyncConfig TwoProc Bool) :
    llRestrictedModel.indist p C₁ C₂ ↔ C₁.localView p = C₂.localView p := by
  simp [llRestrictedModel]

private lemma llRestricted_ob (C : SyncConfig TwoProc Bool) :
    llRestrictedModel.ob C = Set.univ := by simp [llRestrictedModel]

/-- The restricted `LL` admissible execution space `Σ \ {γ_l, γ_r}` remains connected in
`nonunifTopology`. -/
theorem isConnected_llRestrictedModel :
    @IsConnected llRestrictedModel.admissible llRestrictedModel.nonunifTopology Set.univ := by
  classical
  let M := llRestrictedModel; let _inst : TopologicalSpace M.admissible := M.nonunifTopology
  let I00 : TwoProc → Bool := fun _ ↦ false; let I11 : TwoProc → Bool := fun _ ↦ true
  let I01 : TwoProc → Bool := fun | .left => false | .right => true
  let I10 : TwoProc → Bool := fun | .left => true | .right => false
  have hIne : ∀ {f g : TwoProc → Bool} (p : TwoProc), f p ≠ g p → f ≠ g :=
    fun p h e ↦ h (congrFun e p)
  have mkR_adm : ∀ {I G}, G ∈ llPatterns → (I ≠ I10 ∨ ∃ m, G m ≠ LLStep.toRight.toGraph) →
      (I ≠ I01 ∨ ∃ m, G m ≠ LLStep.toLeft.toGraph) → syncExec I G ∈ M.admissible :=
    fun {I G} hG hL hR ↦ llRestricted_adm_iff.mpr ⟨⟨I, G, hG, rfl⟩,
      fun h ↦ let ⟨hI, hGp⟩ := syncExec_injective (h.trans llCornerLeft_def)
        hL.elim (· hI) fun ⟨m, hm⟩ ↦ hm (congrFun hGp m),
      fun h ↦ let ⟨hI, hGp⟩ := syncExec_injective (h.trans llCornerRight_def)
        hR.elim (· hI) fun ⟨m, hm⟩ ↦ hm (congrFun hGp m)⟩
  have hAdm00 : ∀ {G}, G ∈ llPatterns → syncExec I00 G ∈ M.admissible := fun hG ↦
    mkR_adm hG (Or.inl (hIne .left (by decide))) (Or.inl (hIne .right (by decide)))
  have hAdm11 : ∀ {G}, G ∈ llPatterns → syncExec I11 G ∈ M.admissible := fun hG ↦
    mkR_adm hG (Or.inl (hIne .right (by decide))) (Or.inl (hIne .left (by decide)))
  have hI01_10 : I01 ≠ I10 := hIne .left (by decide)
  have htoR_L : LLStep.toRight.toGraph ≠ LLStep.toLeft.toGraph := fun h ↦
    absurd (congrFun (congrFun h .left) .right) (by simp)
  let x₀ : M.admissible := ⟨syncExec I00 (fun _ ↦ LLStep.toRight.toGraph),
    hAdm00 (const_llPatterns isLLGraph_toRight)⟩
  refine ⟨⟨x₀, Set.mem_univ _⟩,
    isPreconnected_iff_subset_of_disjoint.mpr fun U V hUo hVo hUV hd ↦ ?_⟩
  have cover_all : ∀ {W W' : Set M.admissible}, IsOpen W → IsOpen W' →
      (Set.univ ⊆ W ∪ W') → (Set.univ ∩ (W ∩ W') = ∅) → x₀ ∈ W → Set.univ ⊆ W := by
    intro W W' hWo hW'o hcov hdisj hx₀W
    have cyl_all : ∀ {C : Set M.admissible}, IsConnected C → (∃ a ∈ C, a ∈ W) → C ⊆ W :=
      fun {C} hC ⟨a, haC, haW⟩ ↦
        ((isPreconnected_iff_subset_of_disjoint.mp hC.isPreconnected) W W' hWo hW'o
          (fun x _ ↦ hcov (Set.mem_univ x)) (Set.eq_empty_iff_forall_notMem.mpr fun x ⟨_, hx⟩ ↦
            (Set.eq_empty_iff_forall_notMem.mp hdisj x) ⟨Set.mem_univ x, hx⟩)).elim id
          fun hCW' ↦ False.elim ((Set.ext_iff.mp hdisj a).mp ⟨Set.mem_univ a, haW, hCW' haC⟩)
    have hpt_W : ∀ {x y : M.admissible} (p : TwoProc), x ∈ W →
        (∀ t, (x.1 t).localView p = (y.1 t).localView p) → y ∈ W := fun p hx hv ↦
      mem_of_isOpen_nonunif_of_dist_zero hWo hx
        (nonunifDist_eq_zero_of_localView_eq llRestricted_indist_iff llRestricted_ob p hv)
    have hF00 : {γ : M.admissible | ∃ G ∈ llPatterns, γ.1 = syncExec I00 G} ⊆ W :=
      cyl_all (isConnected_llFiber llRestricted_indist_iff llRestricted_ob fun _ ↦ hAdm00)
        ⟨x₀, ⟨_, const_llPatterns isLLGraph_toRight, rfl⟩, hx₀W⟩
    let cyl (I : TwoProc → Bool) (σ : List LLStep) : Set M.admissible :=
      {γ | ∃ G ∈ llPatterns, (∀ r (hr : r < σ.length), G r = σ[r].toGraph) ∧ γ.1 = syncExec I G}
    have chain_sub : ∀ {I : TwoProc → Bool} {a b : LLStep} (p_a p_b : TwoProc),
        IsLLGraph a.toGraph → IsLLGraph b.toGraph → (∀ q, q = p_a ∨ a.toGraph q p_a) →
        (∀ q, q = p_b ∨ b.toGraph q p_b) → ¬ a.toGraph p_b.other p_b →
        ¬ b.toGraph p_a.other p_a → (∀ G ∈ llPatterns, (∃ m, G m ≠ a.toGraph) →
          syncExec I G ∈ M.admissible) → (∃ x ∈ cyl I [b], x ∈ W) → ∀ m,
        cyl I (List.replicate m a ++ [b]) ⊆ W ∧ cyl I (List.replicate m a ++ [.both]) ⊆ W := by
      intro I a b p_a p_b ha hb hpa hpb hnot_a hnot_b hI_adm hBase m
      let rep k (s : LLStep) := List.replicate k a ++ [s]
      have hσ_isLL k {s : LLStep} (hs : IsLLGraph s.toGraph) : ∀ g ∈ rep k s, IsLLGraph g.toGraph :=
        fun g hg ↦ by simp only [rep, List.mem_append, List.mem_replicate,
          List.mem_singleton] at hg; rcases hg with ⟨_, rfl⟩ | rfl <;> assumption
      have hAdm k {s : LLStep} (hs : s.toGraph ≠ a.toGraph) G (hG : G ∈ llPatterns)
          (hp : ∀ r (hr : r < (rep k s).length), G r = (rep k s)[r].toGraph) :
          syncExec I G ∈ M.admissible := hI_adm G hG ⟨k, by
        have h := hp k (by simp [rep]); rw [List.getElem_append_right (by simp)] at h
        simp only [List.length_replicate, Nat.sub_self, List.getElem_singleton] at h; exact h ▸ hs⟩
      have hne_ab : b.toGraph ≠ a.toGraph :=
        fun h ↦ hnot_a (h ▸ (hpb p_b.other).resolve_left (TwoProc.other_ne p_b))
      have hne_both : LLStep.both.toGraph ≠ a.toGraph := fun h ↦ hnot_a (h ▸ by simp)
      have cyl_sub : ∀ k {s : LLStep} (hs : IsLLGraph s.toGraph) (hne : s.toGraph ≠ a.toGraph)
          {x : M.admissible}, x ∈ cyl I (rep k s) → x ∈ W → cyl I (rep k s) ⊆ W :=
        fun k {s} hs hne x hxC hxW ↦ cyl_all (isConnected_llCyl llRestricted_indist_iff
          llRestricted_ob (hσ_isLL k hs) (hAdm k hne)) ⟨x, hxC, hxW⟩
      have mk_rep k (s t : LLStep) (hs : IsLLGraph s.toGraph) (ht : IsLLGraph t.toGraph)
          (hne : s.toGraph ≠ a.toGraph) : ∃ x ∈ cyl I (rep k s),
            x.1 = syncExec I (llPatWith (rep k s) t) :=
        let hp : ∀ r (hr : r < (rep k s).length), llPatWith (rep k s) t r = (rep k s)[r].toGraph :=
          fun r hr ↦ by simp only [llPatWith, hr, ↓reduceDIte]
        ⟨⟨_, hAdm k hne _ (llPatWith_isLLPattern (hσ_isLL k hs) ht) hp⟩,
          ⟨_, llPatWith_isLLPattern (hσ_isLL k hs) ht, hp, rfl⟩, rfl⟩
      have mk_b_both : ∀ k, cyl I (rep k b) ⊆ W → cyl I (rep k .both) ⊆ W := fun k hCkW ↦ by
        obtain ⟨x, hxC, hx⟩ := mk_rep k b a hb ha hne_ab
        obtain ⟨y, hyC, hy⟩ := mk_rep k .both a isLLGraph_both ha hne_both
        exact cyl_sub k isLLGraph_both hne_both hyC (hpt_W p_b (hCkW hxC) fun t ↦ by
          simp only [hx, hy, localView_syncExec]
          exact syncLocalView_step_bridge_twoProc I _ b .both a p_b hpb (fun _ ↦ by simp) hnot_a t)
      induction m with
      | zero => obtain ⟨x, hxC, hxW⟩ := hBase; have h := cyl_sub 0 hb hne_ab hxC hxW
                exact ⟨h, mk_b_both 0 h⟩
      | succ k ih =>
          obtain ⟨x, hxC, hx⟩ := mk_rep k .both b isLLGraph_both hb hne_both
          obtain ⟨y, hyC, hy⟩ := mk_rep (k + 1) b b hb hb hne_ab
          have hRm1W := cyl_sub (k + 1) hb hne_ab hyC (hpt_W p_a (ih.2 hxC) fun t ↦ by
            simp only [hx, hy, localView_syncExec]; rw [llPatWith_append_self, List.replicate_succ']
            exact syncLocalView_step_bridge_twoProc I _ .both a b p_a (fun _ ↦ by simp)
              hpa hnot_b t)
          exact ⟨hRm1W, mk_b_both (k + 1) hRm1W⟩
    let xR0 : M.admissible := ⟨syncExec I01 (fun _ ↦ LLStep.toRight.toGraph),
      mkR_adm (const_llPatterns isLLGraph_toRight) (Or.inl hI01_10) (Or.inr ⟨0, htoR_L⟩)⟩
    let yL0 : M.admissible := ⟨syncExec I10 (fun _ ↦ LLStep.toLeft.toGraph),
      mkR_adm (const_llPatterns isLLGraph_toLeft) (Or.inr ⟨0, htoR_L.symm⟩) (Or.inl hI01_10.symm)⟩
    let yL0_00 : M.admissible := ⟨syncExec I00 (fun _ ↦ LLStep.toLeft.toGraph),
      hAdm00 (const_llPatterns isLLGraph_toLeft)⟩
    have h01_sub := chain_sub .left .right isLLGraph_toLeft isLLGraph_toRight
      (fun q ↦ by cases q <;> simp) (fun q ↦ by cases q <;> simp) (by simp) (by simp)
      (fun G hG ⟨m, hm⟩ ↦ mkR_adm hG (Or.inl hI01_10) (Or.inr ⟨m, hm⟩))
      ⟨xR0, ⟨_, const_llPatterns isLLGraph_toRight,
        fun r hr ↦ by rcases show r = 0 by simpa using hr with rfl; rfl, rfl⟩,
        hpt_W (x := x₀) (y := xR0) .left hx₀W fun t ↦ by
          simp only [x₀, xR0, localView_syncExec]
          exact syncLocalView_eq_of_never_twoProc I00 I01 _ rfl (fun _ ↦ by simp) t⟩
    have h10_sub := chain_sub .right .left isLLGraph_toRight isLLGraph_toLeft
      (fun q ↦ by cases q <;> simp) (fun q ↦ by cases q <;> simp) (by simp) (by simp)
      (fun G hG ⟨m, hm⟩ ↦ mkR_adm hG (Or.inr ⟨m, hm⟩) (Or.inl hI01_10.symm))
      ⟨yL0, ⟨_, const_llPatterns isLLGraph_toLeft,
        fun r hr ↦ by rcases show r = 0 by simpa using hr with rfl; rfl, rfl⟩,
        hpt_W (x := yL0_00) (y := yL0) .right
          (hF00 (a := yL0_00) ⟨_, const_llPatterns isLLGraph_toLeft, rfl⟩) fun t ↦ by
          simp only [yL0, yL0_00, localView_syncExec]
          exact syncLocalView_eq_of_never_twoProc I00 I10 _ rfl (fun _ ↦ by simp) t⟩
    let δ₁ : M.admissible := ⟨syncExec I11 (fun _ ↦ LLStep.toLeft.toGraph),
      hAdm11 (const_llPatterns isLLGraph_toLeft)⟩
    have hδ₁W : δ₁ ∈ W := by_contra fun hnotW ↦ by
      obtain ⟨k, hk⟩ := exists_nat_mem_of_isOpen_nonunif_sync llRestricted_indist_iff
        llRestricted_ob hW'o ((hcov (Set.mem_univ δ₁)).resolve_left hnotW)
      let Gk : CommPattern TwoProc :=
        fun t ↦ if t < k + 1 then LLStep.toLeft.toGraph else LLStep.toRight.toGraph
      have hGk : Gk ∈ llPatterns := mem_llPatterns_iff.mpr fun t ↦ by
        dsimp only [Gk]; split_ifs <;> [exact isLLGraph_toLeft; exact isLLGraph_toRight]
      let δk : M.admissible := ⟨syncExec I01 Gk,
        mkR_adm hGk (Or.inl hI01_10) (Or.inr ⟨k + 1, by simp [Gk, htoR_L]⟩)⟩
      have hδkW : δk ∈ W := (h01_sub (k + 1)).1 ⟨Gk, hGk, fun r hr ↦ by
        simp only [List.length_append, List.length_replicate, List.length_singleton] at hr
        by_cases h : r < k + 1
        · rw [List.getElem_append_left (by simp [h]), List.getElem_replicate]
          dsimp only [Gk]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
        · obtain rfl : r = k + 1 := by omega
          rw [List.getElem_append_right (by simp)]; simp [Gk], rfl⟩
      have hδkW' : δk ∈ W' := hk .right δk fun t _ ↦ by
        simp only [δ₁, δk, localView_syncExec]
        refine (syncLocalView_eq_of_never_twoProc I11 I01 _ rfl (fun _ ↦ by simp) t).trans
          (syncLocalView_eq_of_prefix rfl (fun r _ _ _ ↦ by
            dsimp only [Gk]; rw [ite_eq_left_iff.mpr fun hn ↦ by omega]) TwoProc.right)
      exact (Set.ext_iff.mp hdisj δk).mp ⟨Set.mem_univ δk, hδkW, hδkW'⟩
    have hF11 : {γ : M.admissible | ∃ G ∈ llPatterns, γ.1 = syncExec I11 G} ⊆ W :=
      cyl_all (isConnected_llFiber llRestricted_indist_iff llRestricted_ob fun _ ↦ hAdm11)
        ⟨δ₁, ⟨_, const_llPatterns isLLGraph_toLeft, rfl⟩, hδ₁W⟩
    intro γ _; obtain ⟨⟨I, G, hG, hγeq⟩, hnotL, hnotR⟩ := llRestricted_adm_iff.mp γ.2
    have corner_mem : ∀ {I₀ : TwoProc → Bool} (a b : LLStep), I = I₀ → (∃ m, G m ≠ a.toGraph) →
        (∀ g, IsLLGraph g → g = a.toGraph ∨ g = b.toGraph ∨ g = LLStep.both.toGraph) →
        (∀ m, cyl I₀ (List.replicate m a ++ [b]) ⊆ W ∧
          cyl I₀ (List.replicate m a ++ [.both]) ⊆ W) → γ ∈ W :=
      fun {I₀} a b hI hex hdisj_step hSub ↦ by
        let m := Nat.find hex
        have hGpref : ∀ step : LLStep, G m = step.toGraph →
            ∀ r (hr : r < (List.replicate m a ++ [step]).length),
              G r = (List.replicate m a ++ [step])[r].toGraph := fun step hstep r hr ↦ by
          simp only [List.length_append, List.length_replicate, List.length_singleton] at hr
          by_cases hrm : r < m
          · rw [List.getElem_append_left (by simp [hrm]), List.getElem_replicate]
            exact not_not.mp fun hne ↦ Nat.find_min hex hrm hne
          · obtain rfl : r = m := (by omega)
            rw [List.getElem_append_right (by simp)]; simp [hstep]
        rcases hdisj_step _ ((mem_llPatterns_iff.mp hG) m) with hA | hB | hBoth
        · exact False.elim (Nat.find_spec hex hA)
        · exact (hSub m).1 ⟨G, hG, hGpref b hB, by simp [hγeq, hI]⟩
        · exact (hSub m).2 ⟨G, hG, hGpref .both hBoth, by simp [hγeq, hI]⟩
    cases hl : I .left <;> cases hr : I .right
    · exact hF00 ⟨G, hG, by simp [hγeq, show I = I00 from funext fun p ↦ by cases p <;> assumption]⟩
    · have hI : I = I01 := funext fun p ↦ by cases p <;> assumption
      exact corner_mem .toLeft .toRight hI (by_contra fun hn ↦ by
        push Not at hn; exact hnotR (hγeq.trans (congrArg₂ syncExec hI (funext hn))))
        (fun g hg ↦ by rcases (isLLGraph_iff _).mp hg with h | h | h <;> tauto) h01_sub
    · have hI : I = I10 := funext fun p ↦ by cases p <;> assumption
      exact corner_mem .toRight .toLeft hI (by_contra fun hn ↦ by
        push Not at hn; exact hnotL (hγeq.trans (congrArg₂ syncExec hI (funext hn))))
        (fun g hg ↦ by rcases (isLLGraph_iff _).mp hg with h | h | h <;> tauto) h10_sub
    · exact hF11 ⟨G, hG, by simp [hγeq, show I = I11 from funext fun p ↦ by cases p <;> assumption]⟩
  rcases hUV (Set.mem_univ x₀) with hU | hV
  · exact Or.inl (cover_all hUo hVo hUV hd hU)
  · exact Or.inr (cover_all hVo hUo (fun x hx ↦ (hUV hx).symm) (Set.inter_comm V U ▸ hd) hV)

/-- Counterexample to `§7.2.1` single-pair exclusion claim (`paper.tex:1984-1986`): even after
removing `llCornerLeft` and `llCornerRight` from `(llModel Bool).toSystemModel.admissible`, no
non-uniform or uniform terminating consensus algorithm exists. -/
theorem llRestrictedModel_not_solvesTerminating :
    (¬ ∃ Δ : TwoProc → SyncConfig TwoProc Bool → Option Bool,
      llRestrictedModel.SolvesNonUnifTerminating Δ) ∧
    (¬ ∃ Δ : TwoProc → SyncConfig TwoProc Bool → Option Bool,
      llRestrictedModel.SolvesUnifTerminating Δ) := by
  let M := llRestrictedModel; let _inst : TopologicalSpace M.admissible := M.nonunifTopology
  have _pre : PreconnectedSpace M.admissible := ⟨isConnected_llRestrictedModel.2⟩
  have hnot : ¬ ∃ Δ : TwoProc → SyncConfig TwoProc Bool → Option Bool,
      M.SolvesNonUnifTerminating Δ := fun hex ↦ by
    obtain ⟨part, hcl, hdisj, _, hval⟩ := M.solvesNonUnifTerminating_iff_partition_clopen.mp hex
    have mkV : ∀ v : Bool, ∃ γ : M.admissible, M.IsValent v γ.1 := fun v ↦ by
      have hne : ∀ {I : TwoProc → Bool} {G}, I .left ≠ I .right →
          syncExec (fun _ ↦ v) (fun _ ↦ LLStep.both.toGraph) ≠ syncExec I G := fun hI h ↦
        hI (by have e := (syncExec_injective h).1; rw [← congrFun e .left, ← congrFun e .right])
      have hadm : syncExec (fun _ ↦ v) (fun _ ↦ LLStep.both.toGraph) ∈ M.admissible :=
        llRestricted_adm_iff.mpr ⟨⟨fun _ ↦ v, _, const_llPatterns isLLGraph_both, rfl⟩,
          llCornerLeft_def ▸ hne (by decide), llCornerRight_def ▸ hne (by decide)⟩
      exact ⟨⟨_, hadm⟩, (M.isValent_iff).mpr ⟨hadm, fun p ↦ by
        rw [SystemModel.execInitVal_apply]; dsimp only [M]; simp [llRestrictedModel]⟩⟩
    obtain ⟨γ₀, hγ₀⟩ := mkV false; obtain ⟨γ₁, hγ₁⟩ := mkV true
    exact Set.disjoint_left.mp (hdisj (by decide : false ≠ true))
      ((hcl false).eq_univ ⟨γ₀, hval false γ₀ hγ₀⟩ ▸ Set.mem_univ γ₁) (hval true γ₁ hγ₁)
  exact ⟨hnot, fun ⟨Δ, hU⟩ ↦ hnot ⟨Δ, hU.solvesNonUnifTerminating⟩⟩

end Counterexample7

/-! ## 8. Counterexample to Literal `cor:weakisstrong` (`⇐`) (`paper.tex:1754-1757`) -/

section Cor69Counterexample

/-- Counterexample showing why the literal wording of `cor:weakisstrong` (`⇐`) fails (`|V| ≥ 2`):
both `oneMessageLLModel Bool` (`|V| = 2`) and `bdllModel V` (`[Nontrivial V]`, including `|V| ≥ 3`)
satisfy `IsIIASystem` and solve strong stabilizing consensus (`oneMsgAlg`, `safeMinMaxAlg`), yet
admit NO proper stabilizing consensus algorithm. -/
theorem cor69_literal_converse_fails (V : Type*) [Nontrivial V] :
    ((oneMessageLLModel Bool).IsIIASystem ∧
      (oneMessageLLModel Bool).toSystemModel.SolvesStrongStabilizing oneMsgAlg ∧
      ∀ Δ hΔ, ¬ (oneMessageLLModel Bool).IsProperStabilizing Δ hΔ) ∧
    ((bdllModel V).IsIIASystem ∧
      (∃ Δ, (bdllModel V).toSystemModel.SolvesStrongStabilizing Δ) ∧
      ∀ Δ hΔ, ¬ (bdllModel V).IsProperStabilizing Δ hΔ) := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  exact ⟨⟨oneMessageLLModel_isIIASystem Bool, oneMsgAlg_solvesStrongStabilizing_oneMessageLL Bool,
      fun Δ hΔ ↦ (not_isProperStabilizing_oneMessageLL.2.2 Δ hΔ).2⟩,
    ⟨bdllModel_isIIASystem V,
      ⟨safeMinMaxAlg defaultCutOff,
        safeMinMaxAlg_solvesStrongStabilizing_bdll V (defaultCutOff_isCutOff TwoProc)⟩,
      fun Δ hΔ ↦ not_isProperStabilizing_bdll Δ hΔ⟩⟩

end Cor69Counterexample

end Papers.arxiv_2411_07106
