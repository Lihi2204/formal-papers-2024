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

public import Papers.arxiv_2411_07106.Models
public import Papers.arxiv_2411_07106.Topologies
public import PaperLib.Topology.GeneralizedOpen.AOpen
import Mathlib.Data.Finset.Max

/-!
# Section 7.1 Asynchronous Crash-Prone Model with Fair-Lossy Links

The asynchronous crash-prone `HOSystem` with at most `f < n` crash faults and fair-lossy links
(`fairLossyAsyncSystem`), its IIA property (`fairLossyAsyncIsIIASystem`), and strong stabilizing
consensus via broadcast-min (`asyncMinAlg`) together with its strong decision sets (`§7.1`)
(under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2411_07106

open Filter Set

/-- Configuration of an asynchronous crash-prone system (`§7.1`). -/
structure AsyncConfig (P V : Type*) where
  /-- Global real-time step counter `t`. -/
  round : ℕ
  /-- Initial input assignment. -/
  init : P → V
  /-- Message delivery relation across global steps (`r < round`). -/
  deliver : CommPattern P
  /-- Currently non-crashed (obedient) processes. -/
  obSet : Set P

namespace AsyncConfig

/-- Full-information local view of process `p` in an asynchronous configuration. -/
noncomputable def localView {P V : Type*} (C : AsyncConfig P V) (p : P) : SyncLocalView P V :=
  syncLocalView C.init C.deliver C.round p

theorem localView_def {P V : Type*} (C : AsyncConfig P V) (p : P) :
    C.localView p = syncLocalView C.init C.deliver C.round p := by rfl

theorem round_eq_of_localView_eq {P V : Type*} {C₁ C₂ : AsyncConfig P V} {p : P}
    (h : C₁.localView p = C₂.localView p) : C₁.round = C₂.round := by
  simpa [localView_def] using congrArg (viewDepth p) h

theorem init_eq_of_localView_eq {P V : Type*} {C₁ C₂ : AsyncConfig P V} {p : P}
    (h : C₁.localView p = C₂.localView p) : C₁.init p = C₂.init p := by
  simpa [localView_def] using congrArg (selfInit p) h

end AsyncConfig

/-- Asynchronous execution determined by initial values `I`, obedience schedule `alive`, and
delivery pattern `deliver`. -/
def asyncExec {P V : Type*} (I : P → V) (alive : ℕ → Set P) (deliver : CommPattern P)
    (t : ℕ) : AsyncConfig P V :=
  ⟨t, I, (fun r q p ↦ r < t ∧ deliver r q p), alive t⟩

theorem asyncExec_def {P V : Type*} (I : P → V) (alive : ℕ → Set P) (deliver : CommPattern P)
    (t : ℕ) : asyncExec I alive deliver t = ⟨t, I, (fun r q p ↦ r < t ∧ deliver r q p), alive t⟩ :=
  by rfl

@[simp] theorem asyncExec_round {P V : Type*} (I : P → V) (alive : ℕ → Set P)
    (deliver : CommPattern P) (t : ℕ) : (asyncExec I alive deliver t).round = t := by rfl
@[simp] theorem asyncExec_init {P V : Type*} (I : P → V) (alive : ℕ → Set P)
    (deliver : CommPattern P) (t : ℕ) : (asyncExec I alive deliver t).init = I := by rfl
@[simp] theorem asyncExec_deliver {P V : Type*} (I : P → V) (alive : ℕ → Set P)
    (deliver : CommPattern P) (t : ℕ) :
    (asyncExec I alive deliver t).deliver = fun r q p ↦ r < t ∧ deliver r q p := by rfl
@[simp] theorem asyncExec_obSet {P V : Type*} (I : P → V) (alive : ℕ → Set P)
    (deliver : CommPattern P) (t : ℕ) : (asyncExec I alive deliver t).obSet = alive t := by rfl

@[simp]
theorem localView_asyncExec {P V : Type*} (I : P → V) (alive : ℕ → Set P)
    (deliver : CommPattern P) (t : ℕ) (p : P) :
    (asyncExec I alive deliver t).localView p = syncLocalView I deliver t p := by
  rw [AsyncConfig.localView_def, asyncExec_init, asyncExec_deliver, asyncExec_round]
  exact syncLocalView_eq_of_prefix rfl (fun r hr q p' ↦ by simp [hr]) p

/-- Schedule admissibility for asynchronous crash-prone systems with at most `f` crashes and
fair-lossy point-to-point links (`§7.1`). -/
structure IsFairLossyCrashSchedule (P : Type*) [Fintype P] (f : ℕ) (alive : ℕ → Set P)
    (deliver : CommPattern P) : Prop where
  /-- Crashed processes cannot recover. -/
  alive_anti : Antitone alive
  /-- At most `f` processes ever crash. -/
  crashes_le : ∃ S : Finset P, S.card ≤ f ∧ ∀ p ∉ S, ∀ t, p ∈ alive t
  /-- Fair-lossy links: every obedient process repeatedly delivers messages to every other. -/
  fair_lossy : ∀ p ∈ ⋂ t, alive t, ∀ q ∈ ⋂ t, alive t, ∀ t, ∃ t' ≥ t, deliver t' p q

theorem isFairLossyCrashSchedule_iff (P : Type*) [Fintype P] (f : ℕ) (alive : ℕ → Set P)
    (deliver : CommPattern P) :
    IsFairLossyCrashSchedule P f alive deliver ↔ Antitone alive ∧
      (∃ S : Finset P, S.card ≤ f ∧ ∀ p ∉ S, ∀ t, p ∈ alive t) ∧
      (∀ p ∈ ⋂ t, alive t, ∀ q ∈ ⋂ t, alive t, ∀ t, ∃ t' ≥ t, deliver t' p q) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, c⟩⟩

/-- Concrete `HOSystem` for asynchronous crash-prone systems with `f < n` crashes and fair-lossy
links (`§7.1`). -/
noncomputable def fairLossyAsyncSystem (P V : Type*) [Fintype P] (f : ℕ) (hf : f < Fintype.card P) :
    HOSystem P (AsyncConfig P V) V where
  indist p C₁ C₂ := C₁.localView p = C₂.localView p
  indist_equiv _ := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  ob C := C.obSet
  admissible := { γ | ∃ I : P → V, ∃ alive deliver,
    IsFairLossyCrashSchedule P f alive deliver ∧ γ = asyncExec I alive deliver }
  ob_anti := by rintro γ ⟨I, alive, deliver, hsched, rfl⟩ t₁ t₂ h; exact hsched.alive_anti h
  obExec_nonempty := by
    rintro γ ⟨I, alive, deliver, hsched, rfl⟩
    obtain ⟨S, hScard, hS⟩ := hsched.crashes_le
    have hlt : S.card < Finset.univ.card := lt_of_le_of_lt hScard (by simpa using hf)
    obtain ⟨p, _, hpS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨p, mem_iInter.mpr (hS p hpS)⟩
  weakClock p C := viewDepth p (C.localView p)
  weakClock_le := by
    rintro γ ⟨I, alive, deliver, _, rfl⟩ p C' t h
    simp [AsyncConfig.localView_def, AsyncConfig.round_eq_of_localView_eq h]
  tendsto_weakClock := by
    rintro γ ⟨I, alive, deliver, _, rfl⟩ p _
    exact (Filter.tendsto_id : Filter.Tendsto id atTop atTop).congr fun t ↦
      (by simp [AsyncConfig.localView_def])
  fullInfoRecall := by
    rintro γ ⟨I₁, a₁, d₁, _, rfl⟩ δ ⟨I₂, a₂, d₂, _, rfl⟩ p t s h r hr
    simp only [localView_asyncExec] at h ⊢
    have hts : t = s := by simpa using congrArg (viewDepth p) h
    subst hts
    exact syncLocalView_eq_of_le h (by simpa [AsyncConfig.localView_def] using hr)
  historyRecall := by
    rintro γ ⟨I₁, a₁, d₁, _, rfl⟩ δ ⟨I₂, a₂, d₂, _, rfl⟩ p t₁ t₂ s ht₁₂ h
    simp only [localView_asyncExec] at h ⊢
    have hts : t₂ = s := by simpa using congrArg (viewDepth p) h
    subst hts
    exact ⟨t₁, ht₁₂, syncLocalView_eq_of_le h ht₁₂⟩
  initVal C p := C.init p
  initVal_eq_of_indist _ _ _ h := AsyncConfig.init_eq_of_localView_eq h
  ho p C := viewHeard p (C.localView p)
  ho_self p C' := by
    rw [AsyncConfig.localView_def]; simpa using self_mem_syncHeard C'.deliver C'.round p
  ho_indist _ _ _ h := by rw [h]
  ho_mono := by
    rintro γ ⟨I, alive, deliver, _, rfl⟩ p t₁ t₂ h
    simp only [localView_asyncExec, viewHeard_syncLocalView]; exact syncHeard_mono deliver h p
  ho_initVal := by
    rintro γ ⟨I₁, a₁, d₁, _, rfl⟩ δ ⟨I₂, a₂, d₂, _, rfl⟩ q t x hx _ hind
    simp only [localView_asyncExec, viewHeard_syncLocalView, SystemModel.execInitVal_apply,
      asyncExec_init] at hx hind ⊢
    exact mem_syncHeard_imp_init_eq hx hind

@[simp] theorem fairLossyAsyncSystem_indist_iff {P V : Type*} [Fintype P] {f : ℕ}
    {hf : f < Fintype.card P} {p : P} {C₁ C₂ : AsyncConfig P V} :
    (fairLossyAsyncSystem P V f hf).indist p C₁ C₂ ↔ C₁.localView p = C₂.localView p := by rfl
@[simp] theorem fairLossyAsyncSystem_ob {P V : Type*} [Fintype P] {f : ℕ} {hf : f < Fintype.card P}
    (C : AsyncConfig P V) : (fairLossyAsyncSystem P V f hf).ob C = C.obSet := by rfl
theorem fairLossyAsyncSystem_admissible_iff {P V : Type*} [Fintype P] {f : ℕ}
    {hf : f < Fintype.card P} {γ : ℕ → AsyncConfig P V} :
    γ ∈ (fairLossyAsyncSystem P V f hf).admissible ↔ ∃ I : P → V, ∃ alive deliver,
      IsFairLossyCrashSchedule P f alive deliver ∧ γ = asyncExec I alive deliver := by rfl
@[simp] theorem fairLossyAsyncSystem_ho {P V : Type*} [Fintype P] {f : ℕ} {hf : f < Fintype.card P}
    (p : P) (C : AsyncConfig P V) :
    (fairLossyAsyncSystem P V f hf).ho p C = viewHeard p (C.localView p) := by rfl
@[simp] theorem fairLossyAsyncSystem_execInitVal {P V : Type*} [Fintype P] {f : ℕ}
    {hf : f < Fintype.card P} (I : P → V) (alive : ℕ → Set P) (deliver : CommPattern P) :
    (fairLossyAsyncSystem P V f hf).toSystemModel.execInitVal (asyncExec I alive deliver) = I := by
  rw [SystemModel.execInitVal_def]; rfl

/-- In `fairLossyAsyncSystem`, every obedient process hears the exact same set `bc(γ)`. -/
theorem fairLossyAsyncSystem_hoExec_eq_broadcasters {P V : Type*} [Fintype P] {f : ℕ}
    {hf : f < Fintype.card P} {γ : ℕ → AsyncConfig P V}
    (hγ : γ ∈ (fairLossyAsyncSystem P V f hf).admissible) {p : P}
    (hp : p ∈ (fairLossyAsyncSystem P V f hf).toSystemModel.obExec γ) :
    (fairLossyAsyncSystem P V f hf).hoExec γ p =
      (fairLossyAsyncSystem P V f hf).broadcasters γ := by
  obtain ⟨I, alive, deliver, hsched, rfl⟩ := hγ
  ext x; simp only [HOSystem.mem_hoExec_iff, HOSystem.mem_broadcasters_iff]
  refine ⟨fun ⟨t, ht⟩ q hq ↦ ?_, fun hx ↦ hx p hp⟩
  have hp' : p ∈ ⋂ r, alive r := by simpa [SystemModel.mem_obExec_iff] using hp
  have hq' : q ∈ ⋂ r, alive r := by simpa [SystemModel.mem_obExec_iff] using hq
  obtain ⟨t', htt', hdel⟩ := hsched.fair_lossy p hp' q hq' t
  refine ⟨t' + 1, ?_⟩
  simp only [fairLossyAsyncSystem_ho, localView_asyncExec, viewHeard_syncLocalView] at ht ⊢
  exact (mem_syncHeard_succ_iff deliver t' q x).mpr
    ⟨p, Or.inr hdel, syncHeard_mono deliver htt' p ht⟩

/-- In `fairLossyAsyncSystem`, every admissible execution has at least one broadcaster. -/
theorem fairLossyAsyncSystem_nonempty_broadcasters {P V : Type*} [Fintype P] {f : ℕ}
    {hf : f < Fintype.card P} {γ : ℕ → AsyncConfig P V}
    (hγ : γ ∈ (fairLossyAsyncSystem P V f hf).admissible) :
    ((fairLossyAsyncSystem P V f hf).broadcasters γ).Nonempty := by
  obtain ⟨p, hp⟩ := (fairLossyAsyncSystem P V f hf).toSystemModel.nonempty_obExec hγ
  rw [← fairLossyAsyncSystem_hoExec_eq_broadcasters hγ hp]
  exact ⟨p, (fairLossyAsyncSystem P V f hf).self_mem_hoExec γ p⟩

private def asyncRecoverAlive {P V : Type*} (γ : ℕ → AsyncConfig P V) (t : ℕ) : Set P :=
  (γ t).obSet

private def asyncRecoverDeliver {P V : Type*} (γ : ℕ → AsyncConfig P V) : CommPattern P :=
  fun r q p ↦ (γ (r + 1)).deliver r q p

@[simp]
private theorem asyncRecoverAlive_asyncExec {P V : Type*} (I : P → V) (alive : ℕ → Set P)
    (deliver : CommPattern P) : asyncRecoverAlive (asyncExec I alive deliver) = alive := rfl

@[simp]
private theorem asyncRecoverDeliver_asyncExec {P V : Type*} (I : P → V) (alive : ℕ → Set P)
    (deliver : CommPattern P) : asyncRecoverDeliver (asyncExec I alive deliver) = deliver := by
  funext r q p; simp [asyncRecoverDeliver]

private theorem asyncRecover_asyncExec {P V : Type*} (I : P → V) (alive : ℕ → Set P)
    (deliver : CommPattern P) :
    asyncRecoverAlive (asyncExec I alive deliver) = alive ∧
      asyncRecoverDeliver (asyncExec I alive deliver) = deliver :=
  ⟨rfl, asyncRecoverDeliver_asyncExec I alive deliver⟩

/-- `fairLossyAsyncSystem` satisfies the IIA condition (`def:independentinputassumption`). -/
theorem fairLossyAsyncIsIIASystem (P V : Type*) [Fintype P] (f : ℕ) (hf : f < Fintype.card P) :
    (fairLossyAsyncSystem P V f hf).IsIIASystem := by
  let H := fairLossyAsyncSystem P V f hf
  refine ⟨fun I ↦ ?_, fun I J ↦ ?_⟩
  · refine ⟨asyncExec I (fun _ ↦ Set.univ) (fun _ _ _ ↦ True),
      (HOSystem.mem_admissibleWith_iff H).mpr ⟨⟨I, _, _, ⟨fun _ _ _ ↦ Subset.rfl,
        ⟨∅, Nat.zero_le _, fun _ _ _ ↦ trivial⟩, fun _ _ _ _ t ↦ ⟨t, le_rfl, trivial⟩⟩, rfl⟩,
        by simp [H]⟩⟩
  · have map_mem : ∀ {A B : P → V} (γ : H.admissibleWith A),
        asyncExec B (asyncRecoverAlive γ.1) (asyncRecoverDeliver γ.1) ∈ H.admissibleWith B := by
      rintro A B ⟨γ, hγ⟩
      obtain ⟨⟨I', alive, deliver, hsched, rfl⟩, _⟩ := (HOSystem.mem_admissibleWith_iff H).mp hγ
      exact (HOSystem.mem_admissibleWith_iff H).mpr
        ⟨⟨B, alive, deliver, hsched, by simp⟩, by simp [H]⟩
    let e : H.admissibleWith I ≃ H.admissibleWith J :=
      { toFun := fun γ ↦ ⟨asyncExec J (asyncRecoverAlive γ.1) (asyncRecoverDeliver γ.1), map_mem γ⟩
        invFun := fun δ ↦ ⟨asyncExec I (asyncRecoverAlive δ.1) (asyncRecoverDeliver δ.1), map_mem δ⟩
        left_inv := by
          rintro ⟨γ, hγ⟩
          obtain ⟨⟨I', alive, deliver, _, hγeq⟩, hi⟩ := (HOSystem.mem_admissibleWith_iff H).mp hγ
          have hI : I' = I := by simpa [H, hγeq] using hi
          ext1; simp [hγeq, hI]
        right_inv := by
          rintro ⟨δ, hδ⟩
          obtain ⟨⟨J', alive, deliver, _, hδeq⟩, hi⟩ := (HOSystem.mem_admissibleWith_iff H).mp hδ
          have hJ : J' = J := by simpa [H, hδeq] using hi
          ext1; simp [hδeq, hJ] }
    refine ⟨e, fun γ t ↦ ?_, fun γ δ p t ↦ ?_, fun γ p t ↦ ?_, fun γ p t heq ↦ ?_⟩
    · obtain ⟨⟨I₁, a₁, d₁, _, hγ⟩, _⟩ := (HOSystem.mem_admissibleWith_iff H).mp γ.2
      change (asyncExec J (asyncRecoverAlive γ.1) (asyncRecoverDeliver γ.1) t).obSet =
        (γ.1 t).obSet
      simp [hγ]
    · obtain ⟨⟨I₁, a₁, d₁, _, hγ⟩, hi₁⟩ := (HOSystem.mem_admissibleWith_iff H).mp γ.2
      obtain ⟨⟨I₂, a₂, d₂, _, hδ⟩, hi₂⟩ := (HOSystem.mem_admissibleWith_iff H).mp δ.2
      have hI₁ : I₁ = I := by simpa [H, hγ] using hi₁
      have hI₂ : I₂ = I := by simpa [H, hδ] using hi₂
      change (asyncExec J (asyncRecoverAlive γ.1) (asyncRecoverDeliver γ.1) t).localView p =
          (asyncExec J (asyncRecoverAlive δ.1) (asyncRecoverDeliver δ.1) t).localView p ↔
        (γ.1 t).localView p = (δ.1 t).localView p
      simp [hγ, hδ, hI₁, hI₂, syncLocalView_eq_iff_change_init J I d₁ d₂ t p]
    · obtain ⟨⟨I₁, a₁, d₁, _, hγ⟩, _⟩ := (HOSystem.mem_admissibleWith_iff H).mp γ.2
      change viewHeard p ((asyncExec J (asyncRecoverAlive γ.1)
          (asyncRecoverDeliver γ.1) t).localView p) = viewHeard p ((γ.1 t).localView p)
      simp [hγ]
    · obtain ⟨⟨I₁, a₁, d₁, _, hγ⟩, hi₁⟩ := (HOSystem.mem_admissibleWith_iff H).mp γ.2
      have hI₁ : I₁ = I := by simpa [H, hγ] using hi₁
      change (γ.1 t).localView p =
        (asyncExec J (asyncRecoverAlive γ.1) (asyncRecoverDeliver γ.1) t).localView p
      rw [hγ, hI₁]; simp only [asyncRecoverAlive_asyncExec, asyncRecoverDeliver_asyncExec,
        localView_asyncExec]
      exact syncLocalView_eq_of_eq_on_syncHeard fun q hq ↦ heq q (by rw [hγ]; simpa using hq)

/-- Broadcast-min stabilizing consensus algorithm for asynchronous crash-prone systems (`§7.1`):
in each step, process `p` outputs the minimum initial value heard so far. -/
noncomputable def asyncMinAlg {P V : Type*} [Fintype P] [LinearOrder V] (p : P)
    (C : AsyncConfig P V) : V :=
  viewMinInit (C.init p) (C.localView p)

/-- Definitional unfolding of `asyncMinAlg`. -/
theorem asyncMinAlg_def {P V : Type*} [Fintype P] [LinearOrder V] (p : P) (C : AsyncConfig P V) :
    asyncMinAlg p C = viewMinInit (C.init p) (C.localView p) := by rfl

/-- `asyncMinAlg` depends only on `p`-indistinguishable local views. -/
theorem asyncMinAlg_isStabilizingAlg {P V : Type*} [Fintype P] [LinearOrder V] (f : ℕ)
    (hf : f < Fintype.card P) :
    (fairLossyAsyncSystem P V f hf).toSystemModel.IsStabilizingAlg asyncMinAlg := by
  rw [SystemModel.isStabilizingAlg_iff]
  intro p C₁ C₂ h
  have hind : C₁.localView p = C₂.localView p := h
  have hinit : C₁.init p = C₂.init p := AsyncConfig.init_eq_of_localView_eq hind
  simp [asyncMinAlg_def, hind, hinit]

/-- Broadcast-min solves strong stabilizing consensus in asynchronous crash-prone systems with
`f < n` crashes and fair-lossy links (`§7.1`). -/
theorem asyncMinAlg_solvesStrongStabilizing (P V : Type*) [Fintype P] [LinearOrder V] (f : ℕ)
    (hf : f < Fintype.card P) :
    (fairLossyAsyncSystem P V f hf).toSystemModel.SolvesStrongStabilizing asyncMinAlg := by
  classical
  refine ⟨asyncMinAlg_isStabilizingAlg f hf, ?_⟩
  rintro γ ⟨I, alive, deliver, hsched, rfl⟩
  let H := fairLossyAsyncSystem P V f hf
  have hγ : asyncExec I alive deliver ∈ H.admissible := ⟨I, alive, deliver, hsched, rfl⟩
  have hbc_ne := fairLossyAsyncSystem_nonempty_broadcasters hγ
  let bc := H.broadcasters (asyncExec I alive deliver)
  let bcFin : Finset P := Finset.univ.filter fun x ↦ x ∈ bc
  have hbcFin_ne : bcFin.Nonempty := by
    obtain ⟨b, hb⟩ := hbc_ne; exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  let v : V := (bcFin.image I).min' (hbcFin_ne.image I)
  have hv_wit : ∃ b ∈ bc, I b = v := by
    obtain ⟨b, hb, hbv⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (bcFin.image I) (hbcFin_ne.image I))
    exact ⟨b, (Finset.mem_filter.mp hb).2, hbv⟩
  have hv_le : ∀ b ∈ bc, v ≤ I b := fun b hb ↦
    Finset.min'_le _ _
      (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩, rfl⟩)
  obtain ⟨b₀, hb₀, hb₀v⟩ := hv_wit
  refine ⟨v, ⟨b₀, by rw [fairLossyAsyncSystem_execInitVal]; exact hb₀v⟩, fun p hp ↦ ?_⟩
  have hho_eq : H.hoExec (asyncExec I alive deliver) p = bc :=
    fairLossyAsyncSystem_hoExec_eq_broadcasters hγ hp
  have hb₀_ho : b₀ ∈ H.hoExec (asyncExec I alive deliver) p := hho_eq ▸ hb₀
  obtain ⟨T, hT⟩ := (HOSystem.mem_hoExec_iff H).mp hb₀_ho
  simp only [H, fairLossyAsyncSystem_ho, localView_asyncExec, viewHeard_syncLocalView] at hT
  refine ⟨T, fun t ht ↦ ?_⟩
  simp only [asyncMinAlg_def, asyncExec_init, localView_asyncExec]
  apply le_antisymm
  · rw [← hb₀v]
    exact viewMinInit_syncLocalView_le (I p) I deliver t (syncHeard_mono deliver ht p hT)
  · obtain ⟨s, hs, hseq⟩ := exists_mem_syncHeard_eq_viewMinInit (I p) I deliver t p
    rw [← hseq]
    have hs_bc : s ∈ bc := by
      rw [← hho_eq]
      exact (HOSystem.mem_hoExec_iff H).mpr ⟨t, by simpa [H] using hs⟩
    exact hv_le s hs_bc

/-- Broadcast-min solves weak stabilizing consensus in `fairLossyAsyncSystem` (`§7.1`). -/
theorem asyncMinAlg_solvesStabilizing (P V : Type*) [Fintype P] [LinearOrder V] (f : ℕ)
    (hf : f < Fintype.card P) :
    (fairLossyAsyncSystem P V f hf).toSystemModel.SolvesStabilizing asyncMinAlg :=
  (asyncMinAlg_solvesStrongStabilizing P V f hf).solvesStabilizing

/-- Global decision characterization of `asyncMinAlg` (`§7.1`, `paper.tex:1782-1786`): in
every admissible execution `γ`, `asyncMinAlg` stabilizes to `min_{p ∈ bc(γ)} I_p(γ)`. -/
theorem stabGlobalDecision_asyncMinAlg_eq_iff {P V : Type*} [Fintype P] [LinearOrder V]
    (f : ℕ) (hf : f < Fintype.card P)
    (γ : (fairLossyAsyncSystem P V f hf).toSystemModel.admissible) (v : V) :
    (fairLossyAsyncSystem P V f hf).toSystemModel.stabGlobalDecision asyncMinAlg
        (asyncMinAlg_solvesStabilizing P V f hf) γ = v ↔
      (∃ b ∈ (fairLossyAsyncSystem P V f hf).broadcasters γ.1,
        (fairLossyAsyncSystem P V f hf).toSystemModel.execInitVal γ.1 b = v) ∧
      ∀ b ∈ (fairLossyAsyncSystem P V f hf).broadcasters γ.1,
        v ≤ (fairLossyAsyncSystem P V f hf).toSystemModel.execInitVal γ.1 b := by
  classical
  let H := fairLossyAsyncSystem P V f hf
  obtain ⟨I, alive, deliver, hsched, hγeq⟩ := γ.2
  have hγ : γ.1 ∈ H.admissible := γ.2
  obtain ⟨p₀, hp₀⟩ := H.toSystemModel.nonempty_obExec hγ
  let bc := H.broadcasters γ.1
  have hbc_ne := fairLossyAsyncSystem_nonempty_broadcasters hγ
  let bcFin : Finset P := Finset.univ.filter fun x ↦ x ∈ bc
  have hbcFin_ne : bcFin.Nonempty := by
    obtain ⟨b, hb⟩ := hbc_ne; exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  let m : V := (bcFin.image I).min' (hbcFin_ne.image I)
  have hm_wit : ∃ b ∈ bc, I b = m := by
    obtain ⟨b, hb, hbm⟩ :=
      Finset.mem_image.mp (Finset.min'_mem (bcFin.image I) (hbcFin_ne.image I))
    exact ⟨b, (Finset.mem_filter.mp hb).2, hbm⟩
  have hm_le : ∀ b ∈ bc, m ≤ I b := fun b hb ↦
    Finset.min'_le _ _
      (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩, rfl⟩)
  obtain ⟨b₀, hb₀, hb₀m⟩ := hm_wit
  have hho_eq : H.hoExec γ.1 p₀ = bc := fairLossyAsyncSystem_hoExec_eq_broadcasters hγ hp₀
  have hb₀_ho : b₀ ∈ H.hoExec γ.1 p₀ := hho_eq ▸ hb₀
  obtain ⟨T, hT⟩ := (HOSystem.mem_hoExec_iff H).mp hb₀_ho
  simp only [H, fairLossyAsyncSystem_ho, hγeq, localView_asyncExec,
    viewHeard_syncLocalView] at hT
  have hev : ∃ T₀, ∀ t ≥ T₀, asyncMinAlg p₀ (γ.1 t) = m := by
    refine ⟨T, fun t ht ↦ ?_⟩
    simp only [hγeq, asyncMinAlg_def, asyncExec_init, localView_asyncExec]
    apply le_antisymm
    · rw [← hb₀m]
      exact viewMinInit_syncLocalView_le (I p₀) I deliver t (syncHeard_mono deliver ht p₀ hT)
    · obtain ⟨s, hs, hseq⟩ := exists_mem_syncHeard_eq_viewMinInit (I p₀) I deliver t p₀
      rw [← hseq]
      have hs_bc : s ∈ bc := by
        rw [← hho_eq]
        exact (HOSystem.mem_hoExec_iff H).mpr ⟨t, by simpa [H, hγeq] using hs⟩
      exact hm_le s hs_bc
  have hdec : H.toSystemModel.stabGlobalDecision asyncMinAlg
      (asyncMinAlg_solvesStabilizing P V f hf) γ = m :=
    H.toSystemModel.stabGlobalDecision_eq_of_eventually_eq
      (asyncMinAlg_solvesStabilizing P V f hf) hp₀ hev
  rw [hdec]
  have hI : ∀ b, H.toSystemModel.execInitVal γ.1 b = I b := fun b ↦ by
    rw [hγeq, fairLossyAsyncSystem_execInitVal]
  constructor
  · rintro rfl
    exact ⟨⟨b₀, hb₀, by rw [hI b₀, hb₀m]⟩, fun b hb ↦ by rw [hI b]; exact hm_le b hb⟩
  · rintro ⟨⟨b, hb, hbv⟩, hle⟩
    exact le_antisymm (by rw [← hbv, hI b]; exact hm_le b hb)
      (by rw [← hb₀m, ← hI b₀]; exact hle b₀ hb₀)

/-- Every decision set of `asyncMinAlg` in `fairLossyAsyncSystem` is `nonunifTopology`-semi-open
(`§7.1`, `paper.tex:1788-1823`). -/
theorem isSemiOpen_decisionSet_asyncMinAlg {P V : Type*} [Fintype P] [LinearOrder V]
    (f : ℕ) (hf : f < Fintype.card P) (v : V) :
    @TopologicalSpace.IsSemiOpen (fairLossyAsyncSystem P V f hf).toSystemModel.admissible
      (fairLossyAsyncSystem P V f hf).toSystemModel.nonunifTopology
      (((fairLossyAsyncSystem P V f hf).toSystemModel.stabGlobalDecision asyncMinAlg
        (asyncMinAlg_solvesStabilizing P V f hf)) ⁻¹' {v}) := by
  classical
  let H := fairLossyAsyncSystem P V f hf
  let _inst : TopologicalSpace H.toSystemModel.admissible := H.toSystemModel.nonunifTopology
  let S_v := (H.toSystemModel.stabGlobalDecision asyncMinAlg
    (asyncMinAlg_solvesStabilizing P V f hf)) ⁻¹' {v}
  rw [TopologicalSpace.isSemiOpen_iff]
  intro γ hγmem
  have hγdec : H.toSystemModel.stabGlobalDecision asyncMinAlg
      (asyncMinAlg_solvesStabilizing P V f hf) γ = v := hγmem
  obtain ⟨⟨p₀, hp₀bc, hp₀v⟩, hle⟩ := (stabGlobalDecision_asyncMinAlg_eq_iff f hf γ v).mp hγdec
  obtain ⟨I, alive, deliver, hsched, hγeq⟩ := γ.2
  have hIeq : H.toSystemModel.execInitVal γ.1 = I := by simp [H, hγeq]
  obtain ⟨s₀, hs₀⟩ := H.toSystemModel.nonempty_obExec γ.2
  have hp₀_ho : p₀ ∈ H.hoExec γ.1 s₀ :=
    (HOSystem.mem_broadcasters_iff H).mp hp₀bc s₀ hs₀
  obtain ⟨t₀, ht₀⟩ := (HOSystem.mem_hoExec_iff H).mp hp₀_ho
  rw [mem_closure_iff]
  intro U hUo hγU
  rw [SystemModel.nonunifTopology_def] at hUo
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_weakMetricTopology_iff.mp hUo) γ hγU
  obtain ⟨k, hk⟩ := exists_inv_two_pow_lt hr
  let i := max k t₀
  let alive_i : ℕ → Set P := fun _ ↦ Set.univ
  let deliver_i : CommPattern P := fun r q p ↦ if r < i then deliver r q p else True
  let I_i : P → V := fun q ↦ if q ∈ syncHeard deliver i s₀ then I q else v
  have hsched_i : IsFairLossyCrashSchedule P f alive_i deliver_i :=
    ⟨fun _ _ _ ↦ Subset.rfl, ⟨∅, Nat.zero_le _, fun _ _ _ ↦ Set.mem_univ _⟩,
      fun p _ q _ t ↦ ⟨max t i, le_max_left t i, by
        simp [deliver_i, Nat.not_lt.mpr (le_max_right t i)]⟩⟩
  let δ : H.toSystemModel.admissible :=
    ⟨asyncExec I_i alive_i deliver_i, ⟨I_i, alive_i, deliver_i, hsched_i, rfl⟩⟩
  have hs₀_ob_δ : s₀ ∈ H.toSystemModel.obExec δ.1 := by
    simp [H, SystemModel.mem_obExec_iff, δ, alive_i]
  have hview_eq : ∀ m ≤ i,
      (γ.1 m).localView s₀ = (δ.1 m).localView s₀ := by
    intro m hm
    rw [hγeq]
    simp only [δ, localView_asyncExec]
    have h1 : syncLocalView I deliver m s₀ = syncLocalView I_i deliver m s₀ := by
      refine syncLocalView_eq_of_eq_on_syncHeard fun q hq ↦ ?_
      have hqi : q ∈ syncHeard deliver i s₀ := syncHeard_mono deliver hm s₀ hq
      simp [I_i, hqi]
    have h2 : syncLocalView I_i deliver m s₀ = syncLocalView I_i deliver_i m s₀ := by
      refine syncLocalView_eq_of_prefix rfl (fun r hrm q p ↦ ?_) s₀
      have hri : r < i := lt_of_lt_of_le hrm hm
      simp [deliver_i, hri]
    exact h1.trans h2
  have hdist : H.toSystemModel.nonunifDist γ.1 δ.1 < (2 : ℝ) ^ (-(i : ℤ)) := by
    refine lt_of_le_of_lt (H.toSystemModel.nonunifDist_le_viewDist ⟨hs₀, hs₀_ob_δ⟩) ?_
    refine (H.toSystemModel.viewDist_lt_inv_two_pow_iff s₀ γ.1 δ.1 i).mpr fun m hm ↦ ?_
    exact ⟨hview_eq m hm, H.toSystemModel.obExec_subset_ob _ m hs₀,
      H.toSystemModel.obExec_subset_ob _ m hs₀_ob_δ⟩
  have hpow : (2 : ℝ) ^ (-(i : ℤ)) ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hδU : δ ∈ U :=
    hball (QuasiUniformity.mem_forwardOpenBall.mpr (hdist.trans_le (hpow.trans hk.le)))
  refine ⟨δ, hδU, ?_⟩
  let O_v : Set H.toSystemModel.admissible :=
    {η : H.toSystemModel.admissible |
      (∀ q : P, q ∈ H.broadcasters η.1) ∧
      (∀ q : P, v ≤ H.toSystemModel.execInitVal η.1 q) ∧
      (∃ p₁ : P, H.toSystemModel.execInitVal η.1 p₁ = v)}
  have hO_sub : O_v ⊆ S_v := fun η ⟨hbc_η, hle_η, ⟨p₁, hp₁⟩⟩ ↦
    (stabGlobalDecision_asyncMinAlg_eq_iff f hf η v).mpr ⟨⟨p₁, hbc_η p₁, hp₁⟩, fun q _ ↦ hle_η q⟩
  have hO_open : @IsOpen H.toSystemModel.admissible H.toSystemModel.nonunifTopology O_v := by
    rw [SystemModel.nonunifTopology_def, Metric.isOpen_weakMetricTopology_iff]
    rintro η ⟨hbc_η, hle_η, ⟨p₁, hp₁⟩⟩
    let tpair : P × P → ℕ := fun ⟨w, q⟩ ↦ if hw : w ∈ H.toSystemModel.obExec η.1 then
      Classical.choose ((HOSystem.mem_hoExec_iff H).mp
        ((HOSystem.mem_broadcasters_iff H).mp (hbc_η q) w hw)) else 0
    let T := (Finset.univ : Finset (P × P)).sup tpair
    have hT : ∀ w ∈ H.toSystemModel.obExec η.1, ∀ q : P, q ∈ H.ho w (η.1 T) := by
      intro w hw q
      have hspec := Classical.choose_spec ((HOSystem.mem_hoExec_iff H).mp
        ((HOSystem.mem_broadcasters_iff H).mp (hbc_η q) w hw))
      have hle' : tpair (w, q) ≤ T := Finset.le_sup (Finset.mem_univ (w, q))
      simp only [tpair, hw, ↓reduceDIte] at hle'
      exact H.ho_mono η.1 η.2 w hle' hspec
    have hpowT : (2 : ℝ) ^ (-(T : ℤ)) ≤ 1 :=
      (zpow_le_zpow_right₀ (by norm_num) (by omega : -(T : ℤ) ≤ 0)).trans_eq (zpow_zero 2)
    refine ⟨(2 : ℝ) ^ (-(T : ℤ)), zpow_pos (by norm_num) _, fun ζ hζ ↦ ?_⟩
    rw [QuasiUniformity.mem_forwardOpenBall] at hζ
    obtain ⟨w, ⟨hwη, hwζ⟩, hdist_w⟩ := (H.toSystemModel.nonunifDist_lt_iff hpowT).mp hζ
    obtain ⟨hind_w, _, _⟩ :=
      (H.toSystemModel.viewDist_lt_inv_two_pow_iff w η.1 ζ.1 T).mp hdist_w T le_rfl
    have hI_eq : ∀ q : P,
        H.toSystemModel.execInitVal η.1 q = H.toSystemModel.execInitVal ζ.1 q := fun q ↦
      H.execInitVal_eq_of_mem_ho η.2 ζ.2 (hT w hwη q) hind_w
    refine ⟨fun q ↦ ?_, fun q ↦ hI_eq q ▸ hle_η q, ⟨p₁, hI_eq p₁ ▸ hp₁⟩⟩
    rw [← fairLossyAsyncSystem_hoExec_eq_broadcasters ζ.2 hwζ]
    refine (HOSystem.mem_hoExec_iff H).mpr ⟨T, ?_⟩
    rw [← H.ho_indist w (η.1 T) (ζ.1 T) hind_w]
    exact hT w hwη q
  have hδ_O : δ ∈ O_v := by
    have hall_heard_δ : ∀ u : P, ∀ q : P, q ∈ syncHeard deliver_i (i + 1) u := fun u q ↦
      (mem_syncHeard_succ_iff deliver_i i u q).mpr
        ⟨q, Or.inr (by simp [deliver_i]), self_mem_syncHeard deliver_i i q⟩
    have hp₀_i : p₀ ∈ syncHeard deliver i s₀ := by
      have ht₀' : p₀ ∈ syncHeard deliver t₀ s₀ := by
        simpa [H, hγeq, localView_asyncExec, viewHeard_syncLocalView] using ht₀
      exact syncHeard_mono deliver (le_max_right k t₀) s₀ ht₀'
    refine ⟨fun q ↦ (HOSystem.mem_broadcasters_iff H).mpr fun u _ ↦ ?_, fun q ↦ ?_,
      ⟨p₀, ?_⟩⟩
    · refine (HOSystem.mem_hoExec_iff H).mpr ⟨i + 1, ?_⟩
      dsimp only [H, δ]
      rw [fairLossyAsyncSystem_ho, localView_asyncExec, viewHeard_syncLocalView]
      exact hall_heard_δ u q
    · simp only [H, δ, fairLossyAsyncSystem_execInitVal, I_i]
      split_ifs with hq
      · have hqbc : q ∈ H.broadcasters γ.1 := by
          rw [← fairLossyAsyncSystem_hoExec_eq_broadcasters γ.2 hs₀]
          refine (HOSystem.mem_hoExec_iff H).mpr ⟨i, ?_⟩
          dsimp only [H]
          rw [fairLossyAsyncSystem_ho, hγeq, localView_asyncExec, viewHeard_syncLocalView]
          exact hq
        exact (hle q hqbc).trans_eq (congrFun hIeq q)
      · exact le_rfl
    · simp only [H, δ, fairLossyAsyncSystem_execInitVal, I_i]
      split_ifs
      exact (congrFun hIeq p₀).symm.trans hp₀v
  exact (interior_maximal hO_sub hO_open) hδ_O

/-- Broadcast-min solves stabilizing consensus properly in `fairLossyAsyncSystem` (`§7.1`,
`def:properSC`). -/
theorem asyncMinAlg_isProperDecisionSets {P V : Type*} [Fintype P] [LinearOrder V]
    (f : ℕ) (hf : f < Fintype.card P) :
    ∀ v : V, @TopologicalSpace.IsSemiOpen
      (fairLossyAsyncSystem P V f hf).toSystemModel.admissible
      (fairLossyAsyncSystem P V f hf).toSystemModel.nonunifTopology
      (((fairLossyAsyncSystem P V f hf).toSystemModel.stabGlobalDecision asyncMinAlg
        (asyncMinAlg_solvesStabilizing P V f hf)) ⁻¹' {v}) :=
  isSemiOpen_decisionSet_asyncMinAlg f hf

/-- Strong stabilizing consensus is always solvable in `fairLossyAsyncSystem P V f hf` for any
value type `V` (including `|V| ≥ 3`) by equipping `V` with a well-ordering. -/
theorem fairLossyAsyncSystem_exists_solvesStrongStabilizing (P V : Type*) [Fintype P] (f : ℕ)
    (hf : f < Fintype.card P) :
    ∃ Δ : P → AsyncConfig P V → V,
      (fairLossyAsyncSystem P V f hf).toSystemModel.SolvesStrongStabilizing Δ := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  exact ⟨asyncMinAlg, asyncMinAlg_solvesStrongStabilizing P V f hf⟩

/-- Multi-valued Weak ↔ Strong equivalence (`cor:weakisstrong`, dropping `"Proper"`) for
`fairLossyAsyncSystem` over arbitrary value types `V` (including `|V| ≥ 3`). -/
theorem fairLossyAsyncSystem_exists_solvesStabilizing_iff_exists_solvesStrongStabilizing
    (P V : Type*) [Fintype P] (f : ℕ) (hf : f < Fintype.card P) :
    (∃ Δ : P → AsyncConfig P V → V,
        (fairLossyAsyncSystem P V f hf).toSystemModel.SolvesStabilizing Δ) ↔
      (∃ Δ : P → AsyncConfig P V → V,
        (fairLossyAsyncSystem P V f hf).toSystemModel.SolvesStrongStabilizing Δ) :=
  ⟨fun _ ↦ fairLossyAsyncSystem_exists_solvesStrongStabilizing P V f hf,
    fun ⟨Δ, hΔ⟩ ↦ ⟨Δ, hΔ.solvesStabilizing⟩⟩

end Papers.arxiv_2411_07106
