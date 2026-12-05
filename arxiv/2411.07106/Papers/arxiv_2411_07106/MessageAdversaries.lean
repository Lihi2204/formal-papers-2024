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
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod

/-!
# Section 7.2 Synchronous Message-Adversary Models and Algorithms

Concrete synchronous message-adversary models (`LL`, `♢LL`, `BDLL`, `DLL`, and one-message `LL`)
over two processes (`TwoProc`), together with direct strong stabilizing consensus correctness
proofs for simple MinMax (`§7.2.1`), safe MinMax under bounded rootedness (`§7.2.3`–`§7.2.4`),
and the one-message lossy-link algorithm (`§7.2.5`) (under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2411_07106

open Filter Set

/-! ## Two-Process Lossy-Link Message Adversaries -/

/-- Two-process system `Π = {l, r}` (`§7.2.1`). -/
inductive TwoProc where
  | left
  | right
  deriving DecidableEq, Repr

namespace TwoProc

/-- The other process in `TwoProc`. -/
def other : TwoProc → TwoProc
  | .left => .right
  | .right => .left

@[simp] theorem other_left : TwoProc.left.other = .right := by rfl
@[simp] theorem other_right : TwoProc.right.other = .left := by rfl
@[simp] theorem other_other (p : TwoProc) : p.other.other = p := by cases p <;> rfl
@[simp] theorem other_ne (p : TwoProc) : p.other ≠ p := by cases p <;> decide

/-- Exhaustive two-process case split relative to `p`. -/
theorem eq_or_eq_other (p q : TwoProc) : q = p ∨ q = p.other := by
  cases p <;> cases q <;> simp

instance : Fintype TwoProc where
  elems := {.left, .right}
  complete p := by cases p <;> simp

instance : Nonempty TwoProc := ⟨.left⟩

end TwoProc

/-- Single-round communication graphs on `TwoProc` (`§7.2.1`, `§7.2.4`, `§7.2.5`). -/
inductive LLStep where
  | toRight
  | both
  | toLeft
  | silent
  deriving DecidableEq, Repr

/-- Directed reflexive graph corresponding to an `LLStep`. -/
def LLStep.toGraph : LLStep → TwoProc → TwoProc → Prop
  | .toRight => fun q p ↦ q = p ∨ (q = .left ∧ p = .right)
  | .both => fun _ _ ↦ True
  | .toLeft => fun q p ↦ q = p ∨ (q = .right ∧ p = .left)
  | .silent => fun q p ↦ q = p

/-- Definitional unfolding of `LLStep.toGraph`. -/
theorem LLStep.toGraph_def (s : LLStep) :
    s.toGraph = match s with
      | .toRight => fun q p ↦ q = p ∨ (q = .left ∧ p = .right)
      | .both => fun _ _ ↦ True
      | .toLeft => fun q p ↦ q = p ∨ (q = .right ∧ p = .left)
      | .silent => fun q p ↦ q = p := by cases s <;> rfl

@[simp] theorem LLStep.toRight_iff (q p : TwoProc) :
    LLStep.toRight.toGraph q p ↔ q = p ∨ (q = .left ∧ p = .right) := by
  rw [LLStep.toGraph_def]
@[simp] theorem LLStep.both_iff (q p : TwoProc) : LLStep.both.toGraph q p ↔ True := by
  rw [LLStep.toGraph_def]
@[simp] theorem LLStep.toLeft_iff (q p : TwoProc) :
    LLStep.toLeft.toGraph q p ↔ q = p ∨ (q = .right ∧ p = .left) := by
  rw [LLStep.toGraph_def]
@[simp] theorem LLStep.silent_iff (q p : TwoProc) : LLStep.silent.toGraph q p ↔ q = p := by
  rw [LLStep.toGraph_def]

theorem LLStep.toRight_left_right : LLStep.toRight.toGraph .left .right := by simp
theorem LLStep.not_toRight_right_left : ¬ LLStep.toRight.toGraph .right .left := by simp
theorem LLStep.both_apply (q p : TwoProc) : LLStep.both.toGraph q p := by simp
theorem LLStep.toLeft_right_left : LLStep.toLeft.toGraph .right .left := by simp
theorem LLStep.not_toLeft_left_right : ¬ LLStep.toLeft.toGraph .left .right := by simp

/-- Lossy-link single-round graphs `LL = {→, ↔, ←}`. -/
def IsLLGraph (g : TwoProc → TwoProc → Prop) : Prop :=
  g = LLStep.toRight.toGraph ∨ g = LLStep.both.toGraph ∨ g = LLStep.toLeft.toGraph

theorem isLLGraph_iff (g : TwoProc → TwoProc → Prop) :
    IsLLGraph g ↔
      g = LLStep.toRight.toGraph ∨ g = LLStep.both.toGraph ∨ g = LLStep.toLeft.toGraph := by rfl

/-- Silent single-round graph `—`. -/
def IsSilentGraph (g : TwoProc → TwoProc → Prop) : Prop := g = LLStep.silent.toGraph

theorem isSilentGraph_iff (g : TwoProc → TwoProc → Prop) :
    IsSilentGraph g ↔ g = LLStep.silent.toGraph := by rfl

/-- Lossy-link adversary `LL^ω` (`§7.2.1`). -/
def llPatterns : Set (CommPattern TwoProc) := { G | ∀ t, IsLLGraph (G t) }

@[simp] theorem mem_llPatterns_iff {G : CommPattern TwoProc} :
    G ∈ llPatterns ↔ ∀ t, IsLLGraph (G t) := by rfl

/-- Eventually lossy-link adversary `♢LL = {—}^* LL^ω` (`§7.2.1`). -/
def diamondLLPatterns : Set (CommPattern TwoProc) :=
  { G | ∃ T : ℕ, (∀ t < T, IsSilentGraph (G t)) ∧ ∀ t ≥ T, IsLLGraph (G t) }

@[simp] theorem mem_diamondLLPatterns_iff {G : CommPattern TwoProc} :
    G ∈ diamondLLPatterns ↔
      ∃ T : ℕ, (∀ t < T, IsSilentGraph (G t)) ∧ ∀ t ≥ T, IsLLGraph (G t) := by rfl

/-- Bounded delayed lossy-link adversary `BDLL` (`§7.2.4`). -/
def bdllPatterns : Set (CommPattern TwoProc) :=
  { G | (∀ t, IsLLGraph (G t) ∨ IsSilentGraph (G t)) ∧
      ∃ T : ℕ, ∀ t, ∃ s, t ≤ s ∧ s ≤ t + T ∧ IsLLGraph (G s) }

@[simp] theorem mem_bdllPatterns_iff {G : CommPattern TwoProc} :
    G ∈ bdllPatterns ↔ (∀ t, IsLLGraph (G t) ∨ IsSilentGraph (G t)) ∧
      ∃ T : ℕ, ∀ t, ∃ s, t ≤ s ∧ s ≤ t + T ∧ IsLLGraph (G s) := by rfl

/-- Delayed lossy-link adversary `DLL = ({—}^* LL)^ω` (`§7.2.4`). -/
def dllPatterns : Set (CommPattern TwoProc) :=
  { G | (∀ t, IsLLGraph (G t) ∨ IsSilentGraph (G t)) ∧ ∀ t, ∃ s ≥ t, IsLLGraph (G s) }

@[simp] theorem mem_dllPatterns_iff {G : CommPattern TwoProc} :
    G ∈ dllPatterns ↔
      (∀ t, IsLLGraph (G t) ∨ IsSilentGraph (G t)) ∧ ∀ t, ∃ s ≥ t, IsLLGraph (G s) := by rfl

/-- One-message lossy-link adversary `{—}^* {→, ←} {—}^ω` (`§7.2.5`). -/
def oneMessageLLPatterns : Set (CommPattern TwoProc) :=
  { G | ∃ t₀ : ℕ, (G t₀ = LLStep.toRight.toGraph ∨ G t₀ = LLStep.toLeft.toGraph) ∧
      ∀ t ≠ t₀, IsSilentGraph (G t) }

@[simp] theorem mem_oneMessageLLPatterns_iff {G : CommPattern TwoProc} :
    G ∈ oneMessageLLPatterns ↔
      ∃ t₀ : ℕ, (G t₀ = LLStep.toRight.toGraph ∨ G t₀ = LLStep.toLeft.toGraph) ∧
        ∀ t ≠ t₀, IsSilentGraph (G t) := by rfl

theorem llPatterns_subset_diamondLLPatterns : llPatterns ⊆ diamondLLPatterns :=
  fun _ hG ↦ ⟨0, fun _ ht ↦ absurd ht (Nat.not_lt_zero _), fun t _ ↦ hG t⟩

theorem diamondLLPatterns_subset_bdllPatterns : diamondLLPatterns ⊆ bdllPatterns := by
  rintro G ⟨T, hpre, hsuf⟩
  refine ⟨fun t ↦ ?_, T, fun t ↦ ?_⟩
  · by_cases ht : t < T <;> [exact Or.inr (hpre t ht); exact Or.inl (hsuf t (Nat.le_of_not_lt ht))]
  · by_cases ht : t < T
    · exact ⟨T, ht.le, Nat.le_add_left T t, hsuf T le_rfl⟩
    · exact ⟨t, le_rfl, Nat.le_add_right t T, hsuf t (Nat.le_of_not_lt ht)⟩

theorem bdllPatterns_subset_dllPatterns : bdllPatterns ⊆ dllPatterns :=
  fun _ ⟨hstep, _, hbd⟩ ↦ ⟨hstep, fun t ↦ let ⟨s, hts, _, hs⟩ := hbd t; ⟨s, hts, hs⟩⟩

theorem llPatterns_nonempty : llPatterns.Nonempty :=
  ⟨fun _ ↦ LLStep.toRight.toGraph, fun _ ↦ Or.inl rfl⟩

theorem diamondLLPatterns_nonempty : diamondLLPatterns.Nonempty :=
  llPatterns_nonempty.mono llPatterns_subset_diamondLLPatterns

theorem bdllPatterns_nonempty : bdllPatterns.Nonempty :=
  diamondLLPatterns_nonempty.mono diamondLLPatterns_subset_bdllPatterns

theorem dllPatterns_nonempty : dllPatterns.Nonempty :=
  bdllPatterns_nonempty.mono bdllPatterns_subset_dllPatterns

theorem oneMessageLLPatterns_nonempty : oneMessageLLPatterns.Nonempty :=
  ⟨fun t ↦ if t = 0 then LLStep.toRight.toGraph else LLStep.silent.toGraph,
    0, Or.inl (by simp), fun t ht ↦ by simp [IsSilentGraph, ht]⟩

/-- Concrete `HOSystem` for `LL^ω`. -/
noncomputable def llModel (V : Type*) : HOSystem TwoProc (SyncConfig TwoProc V) V :=
  maHOSystem TwoProc V llPatterns

theorem llModel_def (V : Type*) : llModel V = maHOSystem TwoProc V llPatterns := by rfl

@[simp] theorem llModel_toSystemModel (V : Type*) :
    (llModel V).toSystemModel = maSystemModel TwoProc V llPatterns := by
  rw [llModel_def, maHOSystem_toSystemModel]

/-- Concrete `HOSystem` for `♢LL`. -/
noncomputable def diamondLLModel (V : Type*) : HOSystem TwoProc (SyncConfig TwoProc V) V :=
  maHOSystem TwoProc V diamondLLPatterns

theorem diamondLLModel_def (V : Type*) :
    diamondLLModel V = maHOSystem TwoProc V diamondLLPatterns := by rfl

@[simp] theorem diamondLLModel_toSystemModel (V : Type*) :
    (diamondLLModel V).toSystemModel = maSystemModel TwoProc V diamondLLPatterns := by
  rw [diamondLLModel_def, maHOSystem_toSystemModel]

/-- Concrete `HOSystem` for `BDLL`. -/
noncomputable def bdllModel (V : Type*) : HOSystem TwoProc (SyncConfig TwoProc V) V :=
  maHOSystem TwoProc V bdllPatterns

theorem bdllModel_def (V : Type*) : bdllModel V = maHOSystem TwoProc V bdllPatterns := by rfl

@[simp] theorem bdllModel_toSystemModel (V : Type*) :
    (bdllModel V).toSystemModel = maSystemModel TwoProc V bdllPatterns := by
  rw [bdllModel_def, maHOSystem_toSystemModel]

/-- Concrete `HOSystem` for `DLL`. -/
noncomputable def dllModel (V : Type*) : HOSystem TwoProc (SyncConfig TwoProc V) V :=
  maHOSystem TwoProc V dllPatterns

theorem dllModel_def (V : Type*) : dllModel V = maHOSystem TwoProc V dllPatterns := by rfl

@[simp] theorem dllModel_toSystemModel (V : Type*) :
    (dllModel V).toSystemModel = maSystemModel TwoProc V dllPatterns := by
  rw [dllModel_def, maHOSystem_toSystemModel]

/-- Concrete `HOSystem` for the one-message lossy-link model. -/
noncomputable def oneMessageLLModel (V : Type*) : HOSystem TwoProc (SyncConfig TwoProc V) V :=
  maHOSystem TwoProc V oneMessageLLPatterns

theorem oneMessageLLModel_def (V : Type*) :
    oneMessageLLModel V = maHOSystem TwoProc V oneMessageLLPatterns := by rfl

@[simp] theorem oneMessageLLModel_toSystemModel (V : Type*) :
    (oneMessageLLModel V).toSystemModel = maSystemModel TwoProc V oneMessageLLPatterns := by
  rw [oneMessageLLModel_def, maHOSystem_toSystemModel]

theorem llModel_isIIASystem (V : Type*) : (llModel V).IsIIASystem :=
  maIsIIASystem TwoProc V llPatterns_nonempty

theorem diamondLLModel_isIIASystem (V : Type*) : (diamondLLModel V).IsIIASystem :=
  maIsIIASystem TwoProc V diamondLLPatterns_nonempty

theorem bdllModel_isIIASystem (V : Type*) : (bdllModel V).IsIIASystem :=
  maIsIIASystem TwoProc V bdllPatterns_nonempty

theorem dllModel_isIIASystem (V : Type*) : (dllModel V).IsIIASystem :=
  maIsIIASystem TwoProc V dllPatterns_nonempty

theorem oneMessageLLModel_isIIASystem (V : Type*) : (oneMessageLLModel V).IsIIASystem :=
  maIsIIASystem TwoProc V oneMessageLLPatterns_nonempty

/-! ## Simple MinMax Algorithm (`§7.2.1`) -/

/-- Recursive evaluation of simple MinMax on a `SyncLocalView`. -/
noncomputable def minMaxView {P V : Type*} [Fintype P] [LinearOrder V] (d : V) :
    SyncLocalView P V → V
  | .init v => v
  | .step f => by
      classical
      let S := Finset.univ.filter fun q ↦ (f q).isSome
      exact if h : S.Nonempty then
        (S.image fun q ↦
          match f q with
          | some w => viewMinInit d w
          | none => d).max' (h.image _)
      else d

@[simp]
theorem minMaxView_init {P V : Type*} [Fintype P] [LinearOrder V] (d : V) (v : V) :
    minMaxView (P := P) d (.init v) = v := by rfl

@[simp]
theorem minMaxView_step {P V : Type*} [Fintype P] [LinearOrder V] (d : V)
    (f : P → Option (SyncLocalView P V)) :
    minMaxView d (.step f) = by
      classical
      let S := Finset.univ.filter fun q ↦ (f q).isSome
      exact if h : S.Nonempty then
        (S.image fun q ↦
          match f q with
          | some w => viewMinInit d w
          | none => d).max' (h.image _)
      else d := by rfl

/-- Simple MinMax decision algorithm (`eq:def:MinMax`): at round `t + 1`, take the max over
received round-`t` views of the min initial value heard in that view. -/
noncomputable def minMaxAlg {P V : Type*} [Fintype P] [LinearOrder V]
    (p : P) (C : SyncConfig P V) : V :=
  minMaxView (C.init p) (C.localView p)

theorem minMaxAlg_def {P V : Type*} [Fintype P] [LinearOrder V] (p : P) (C : SyncConfig P V) :
    minMaxAlg p C = minMaxView (C.init p) (C.localView p) := by rfl

/-- `minMaxAlg` depends only on `p`-indistinguishable local views. -/
theorem minMaxAlg_isStabilizingAlg {P V : Type*} [Fintype P] [LinearOrder V] [Nonempty P]
    (MA : Set (CommPattern P)) : (maSystemModel P V MA).IsStabilizingAlg minMaxAlg := by
  rw [SystemModel.isStabilizingAlg_iff]
  intro p C₁ C₂ h
  have hind : C₁.localView p = C₂.localView p := maSystemModel_indist_iff.mp h
  have hinit : C₁.init p = C₂.init p := SyncConfig.init_eq_of_localView_eq hind
  simp [minMaxAlg_def, hind, hinit]

@[simp]
private theorem minMaxAlg_syncExec_zero {P V : Type*} [Fintype P] [LinearOrder V]
    (I : P → V) (G : CommPattern P) (p : P) : minMaxAlg p (syncExec I G 0) = I p := by
  simp [minMaxAlg_def]

private theorem minMaxAlg_syncExec_succ_eq {P V : Type*} [Fintype P] [LinearOrder V]
    (I : P → V) (G : CommPattern P) (t : ℕ) (p : P) :
    ∃ S : Finset P, (∀ q, q ∈ S ↔ q = p ∨ G t q p) ∧ ∃ hS : S.Nonempty,
      minMaxAlg p (syncExec I G (t + 1)) =
        (S.image fun q ↦ viewMinInit (I p) (syncLocalView I G t q)).max' (hS.image _) := by
  classical
  let S : Finset P := Finset.univ.filter fun q ↦ q = p ∨ G t q p
  have hSmem : ∀ q, q ∈ S ↔ q = p ∨ G t q p := fun q ↦ by
    simp [S]
  have hS : S.Nonempty := ⟨p, (hSmem p).mpr (Or.inl rfl)⟩
  refine ⟨S, hSmem, hS, ?_⟩
  rw [minMaxAlg_def, localView_syncExec, syncLocalView_succ, syncExec_init, minMaxView_step]
  dsimp only
  set S' : Finset P := Finset.univ.filter
    fun q ↦ (if q = p ∨ G t q p then some (syncLocalView I G t q) else none).isSome
  have hS' : S'.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, by simp⟩⟩
  rw [dite_eq_left hS']
  have hEq :
      (S'.image fun q ↦
        match (if q = p ∨ G t q p then some (syncLocalView I G t q) else none) with
        | some w => viewMinInit (I p) w
        | none => I p) =
      S.image fun q ↦ viewMinInit (I p) (syncLocalView I G t q) := by
    ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S, S']
    refine exists_congr fun q ↦ ?_
    by_cases hq : q = p ∨ G t q p <;> simp [hq]
  simp only [hEq]

private theorem minMaxAlg_syncExec_succ_le {P V : Type*} [Fintype P] [LinearOrder V]
    (I : P → V) (G : CommPattern P) (t : ℕ) (p : P) {v : V}
    (hv : ∀ q, (q = p ∨ G t q p) → viewMinInit (I p) (syncLocalView I G t q) ≤ v) :
    minMaxAlg p (syncExec I G (t + 1)) ≤ v := by
  obtain ⟨S, hSmem, _, heq⟩ := minMaxAlg_syncExec_succ_eq I G t p
  rw [heq]
  refine Finset.max'_le _ _ _ fun u hu ↦ ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
  exact hv q ((hSmem q).mp hq)

private theorem le_minMaxAlg_syncExec_succ {P V : Type*} [Fintype P] [LinearOrder V]
    (I : P → V) (G : CommPattern P) (t : ℕ) (p q : P) (hq : q = p ∨ G t q p) :
    viewMinInit (I p) (syncLocalView I G t q) ≤ minMaxAlg p (syncExec I G (t + 1)) := by
  classical
  obtain ⟨S, hSmem, _, heq⟩ := minMaxAlg_syncExec_succ_eq I G t p
  rw [heq]
  exact Finset.le_max' _ _ (by
    rw [Finset.mem_image]
    exact ⟨q, (hSmem q).mpr hq, rfl⟩)

private theorem exists_eq_minMaxAlg_syncExec_succ {P V : Type*} [Fintype P] [LinearOrder V]
    (I : P → V) (G : CommPattern P) (t : ℕ) (p : P) :
    ∃ q, (q = p ∨ G t q p) ∧
      minMaxAlg p (syncExec I G (t + 1)) = viewMinInit (I p) (syncLocalView I G t q) := by
  classical
  obtain ⟨S, hSmem, hS, heq⟩ := minMaxAlg_syncExec_succ_eq I G t p
  rw [heq]
  have hmem := Finset.max'_mem _ (hS.image fun q ↦ viewMinInit (I p) (syncLocalView I G t q))
  rw [Finset.mem_image] at hmem
  obtain ⟨q, hq, hval⟩ := hmem
  exact ⟨q, (hSmem q).mp hq, hval.symm⟩

private theorem minMaxAlg_eventually_of_heard_le {V : Type*} [LinearOrder V]
    (I : TwoProc → V) (G : CommPattern TwoProc) {p₀ : TwoProc}
    (hle : I p₀ ≤ I p₀.other) (t₁ : ℕ) (hheard : G t₁ p₀ p₀.other) :
    ∀ p : TwoProc, ∀ t ≥ t₁ + 2, minMaxAlg p (syncExec I G t) = I p₀ := by
  have hmem : ∀ q : TwoProc, ∀ r ≥ t₁ + 1, p₀ ∈ syncHeard G r q := by
    intro q r hr
    refine syncHeard_mono G hr q ?_
    rcases TwoProc.eq_or_eq_other p₀ q with hq | hq
    · rw [hq]; exact self_mem_syncHeard G (t₁ + 1) p₀
    · rw [hq]; exact (mem_syncHeard_succ_iff G t₁ p₀.other p₀).mpr
        ⟨p₀, Or.inr hheard, self_mem_syncHeard G t₁ p₀⟩
  intro p t ht
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ t)
  have hr : t₁ + 1 ≤ r := by omega
  obtain ⟨q, _, hq⟩ := exists_eq_minMaxAlg_syncExec_succ I G r p
  rw [hq]
  apply le_antisymm
  · exact viewMinInit_syncLocalView_le (I p) I G r (hmem q r hr)
  · obtain ⟨s, _, hs⟩ := exists_mem_syncHeard_eq_viewMinInit (I p) I G r q
    rw [← hs]
    rcases TwoProc.eq_or_eq_other p₀ s with rfl | rfl <;> [exact le_rfl; exact hle]

private theorem minMaxAlg_eventually_of_never_heard {V : Type*} [LinearOrder V]
    (I : TwoProc → V) (G : CommPattern TwoProc) {p₀ : TwoProc} (hle : I p₀ ≤ I p₀.other)
    (hnever : ∀ t, ¬ G t p₀ p₀.other) (T₀ : ℕ) (hsend : ∀ t ≥ T₀, G t p₀.other p₀) :
    ∀ p : TwoProc, ∀ t ≥ T₀ + 1, minMaxAlg p (syncExec I G t) = I p₀.other := by
  have honly : ∀ t s, s ∈ syncHeard G t p₀.other → s = p₀.other := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        intro s hs
        obtain ⟨q, hq, hqs⟩ := (mem_syncHeard_succ_iff G t p₀.other s).mp hs
        rcases hq with rfl | hq
        · exact ih s hqs
        · rcases TwoProc.eq_or_eq_other p₀.other q with rfl | hqp
          · exact ih s hqs
          · simp only [TwoProc.other_other] at hqp; rw [hqp] at hq; exact absurd hq (hnever t)
  have hview_other : ∀ p : TwoProc, ∀ r : ℕ,
      viewMinInit (I p) (syncLocalView I G r p₀.other) = I p₀.other := by
    intro p r
    apply le_antisymm
    · exact viewMinInit_syncLocalView_le (I p) I G r (self_mem_syncHeard G r p₀.other)
    · obtain ⟨s, hs, hseq⟩ := exists_mem_syncHeard_eq_viewMinInit (I p) I G r p₀.other
      rw [← hseq, honly r s hs]
  intro p t ht
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ t)
  have hr : T₀ ≤ r := by omega
  apply le_antisymm
  · refine minMaxAlg_syncExec_succ_le I G r p fun q _ ↦ ?_
    obtain ⟨s, _, hs⟩ := exists_mem_syncHeard_eq_viewMinInit (I p) I G r q
    rw [← hs]
    rcases TwoProc.eq_or_eq_other p₀ s with rfl | rfl <;> [exact hle; exact le_rfl]
  · have hreach : p₀.other = p ∨ G r p₀.other p := by
      rcases TwoProc.eq_or_eq_other p₀ p with hp | hp
      · rw [hp]; exact Or.inr (hsend r hr)
      · rw [hp]; exact Or.inl rfl
    calc
      I p₀.other = viewMinInit (I p) (syncLocalView I G r p₀.other) := (hview_other p r).symm
      _ ≤ minMaxAlg p (syncExec I G (r + 1)) :=
          le_minMaxAlg_syncExec_succ I G r p p₀.other hreach

/-- Simple MinMax solves strong stabilizing consensus on `♢LL` (`§7.2.1`). -/
theorem minMaxAlg_solvesStrongStabilizing_diamondLL (V : Type*) [LinearOrder V] :
    (diamondLLModel V).toSystemModel.SolvesStrongStabilizing minMaxAlg := by
  unfold diamondLLModel
  rw [maHOSystem_toSystemModel]
  refine ⟨minMaxAlg_isStabilizingAlg diamondLLPatterns, ?_⟩
  intro γ hγ
  rw [maSystemModel_admissible_iff] at hγ
  obtain ⟨I, G, ⟨T₀, _, hsuf⟩, rfl⟩ := hγ
  have hext : ∀ p₀ : TwoProc, I p₀ ≤ I p₀.other →
      ∃ v : V, (∃ q, (maSystemModel TwoProc V diamondLLPatterns).execInitVal (syncExec I G) q = v) ∧
        ∀ p ∈ (maSystemModel TwoProc V diamondLLPatterns).obExec (syncExec I G),
          ∃ T, ∀ t ≥ T, minMaxAlg p (syncExec I G t) = v := by
    intro p₀ hle
    by_cases hmsg : ∃ t₁, G t₁ p₀ p₀.other
    · obtain ⟨t₁, ht₁⟩ := hmsg
      exact ⟨I p₀, ⟨p₀, by rw [maSystemModel_execInitVal]⟩,
        fun p _ ↦ ⟨t₁ + 2, minMaxAlg_eventually_of_heard_le I G hle t₁ ht₁ p⟩⟩
    · push Not at hmsg
      have hsend : ∀ t ≥ T₀, G t p₀.other p₀ := by
        intro t ht
        rcases hsuf t ht with h | h | h
        · cases p₀
          · exact absurd LLStep.toRight_left_right (by simpa [h] using hmsg t)
          · exact by simp [h]
        · simp [h]
        · cases p₀
          · exact by simp [h]
          · exact absurd LLStep.toLeft_right_left (by simpa [h] using hmsg t)
      exact ⟨I p₀.other, ⟨p₀.other, by rw [maSystemModel_execInitVal]⟩,
        fun p _ ↦ ⟨T₀ + 1, minMaxAlg_eventually_of_never_heard I G hle hmsg T₀ hsend p⟩⟩
  rcases le_total (I .left) (I .right) with hle | hle
  · exact hext .left hle
  · exact hext .right hle

/-- Simple MinMax solves strong stabilizing consensus on `LL^ω` (`§7.2.1`). -/
theorem minMaxAlg_solvesStrongStabilizing_ll (V : Type*) [LinearOrder V] :
    (llModel V).toSystemModel.SolvesStrongStabilizing minMaxAlg := by
  unfold llModel; rw [maHOSystem_toSystemModel]
  have hind : (maSystemModel TwoProc V llPatterns).indist =
      (maSystemModel TwoProc V diamondLLPatterns).indist := by funext p C₁ C₂; simp
  have hob : (maSystemModel TwoProc V llPatterns).ob =
      (maSystemModel TwoProc V diamondLLPatterns).ob := by funext C; simp
  have hinit : (maSystemModel TwoProc V llPatterns).initVal =
      (maSystemModel TwoProc V diamondLLPatterns).initVal := by funext C p; simp
  have hadm : (maSystemModel TwoProc V llPatterns).admissible ⊆
      (maSystemModel TwoProc V diamondLLPatterns).admissible := by
    intro γ hγ
    rw [maSystemModel_admissible_iff] at hγ ⊢
    obtain ⟨I, G, hG, h⟩ := hγ
    exact ⟨I, G, llPatterns_subset_diamondLLPatterns hG, h⟩
  have hD := minMaxAlg_solvesStrongStabilizing_diamondLL V
  unfold diamondLLModel at hD
  rw [maHOSystem_toSystemModel] at hD
  exact hD.mono_admissible hind hob hinit hadm

/-- Simple MinMax solves weak stabilizing consensus on `♢LL` and `LL^ω`. -/
theorem minMaxAlg_solvesStabilizing_diamondLL (V : Type*) [LinearOrder V] :
    (diamondLLModel V).toSystemModel.SolvesStabilizing minMaxAlg :=
  (minMaxAlg_solvesStrongStabilizing_diamondLL V).solvesStabilizing

theorem minMaxAlg_solvesStabilizing_ll (V : Type*) [LinearOrder V] :
    (llModel V).toSystemModel.SolvesStabilizing minMaxAlg :=
  (minMaxAlg_solvesStrongStabilizing_ll V).solvesStabilizing

/-! ## Bounded Rootedness and Safe MinMax (`§7.2.3`–`§7.2.4`) -/

/-- Bounded rootedness of a communication pattern (`§7.2.3`): there is `T` such that from
every round `r`, some root causally reaches all processes by round `r + T`. -/
def IsBoundedRootedPattern {P : Type*} (G : CommPattern P) : Prop :=
  ∃ T : ℕ, ∀ r : ℕ, ∃ root : P, ∀ p : P, causalReachSteps G r T root p

theorem isBoundedRootedPattern_iff {P : Type*} (G : CommPattern P) :
    IsBoundedRootedPattern G ↔ ∃ T : ℕ, ∀ r : ℕ, ∃ root : P, ∀ p : P,
      causalReachSteps G r T root p := by rfl

/-- Bounded rootedness of a message adversary `MA`. -/
def IsBoundedRooted {P : Type*} (MA : Set (CommPattern P)) : Prop :=
  ∀ G ∈ MA, IsBoundedRootedPattern G

theorem isBoundedRooted_iff {P : Type*} (MA : Set (CommPattern P)) :
    IsBoundedRooted MA ↔ ∀ G ∈ MA, IsBoundedRootedPattern G := by rfl

/-- Cut-off function requirement for safe MinMax (`def:MinMaxGeneral`). -/
structure IsCutOff {P : Type*} (θ : P → ℕ → ℕ) : Prop where
  /-- Cut-off grows unboundedly. -/
  tendsto_cutoff : ∀ p, Tendsto (θ p) atTop atTop
  /-- Suffix window width grows unboundedly. -/
  tendsto_window : ∀ p, Tendsto (fun t ↦ t - θ p t) atTop atTop

theorem isCutOff_iff {P : Type*} (θ : P → ℕ → ℕ) :
    IsCutOff θ ↔ (∀ p, Tendsto (θ p) atTop atTop) ∧
      ∀ p, Tendsto (fun t ↦ t - θ p t) atTop atTop :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨a, b⟩ ↦ ⟨a, b⟩⟩

/-- Canonical cut-off function `θ_p(t) = ⌊t / 2⌋`. -/
def defaultCutOff {P : Type*} : P → ℕ → ℕ := fun _ t ↦ t / 2

theorem defaultCutOff_def {P : Type*} : (defaultCutOff : P → ℕ → ℕ) = fun _ t ↦ t / 2 := by rfl

@[simp]
theorem defaultCutOff_apply {P : Type*} (p : P) (t : ℕ) : defaultCutOff p t = t / 2 := by rfl

theorem defaultCutOff_isCutOff (P : Type*) : IsCutOff (defaultCutOff : P → ℕ → ℕ) := by
  refine ⟨fun _ ↦ tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun t ht ↦ ?_⟩,
    fun _ ↦ tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun t ht ↦ ?_⟩⟩ <;>
    · simp only [defaultCutOff_apply]; omega

/-- Safe MinMax decision algorithm (`def:MinMaxGeneral`, `§7.2.3`). -/
noncomputable def safeMinMaxAlg {P V : Type*} [Fintype P] [LinearOrder V]
    (θ : P → ℕ → ℕ) (p : P) (C : SyncConfig P V) : V := by
  classical
  let k := C.round - min (θ p C.round) C.round
  let S := (subViewsAtDepth k p (C.localView p)).toFinset
  exact if h : S.Nonempty then
    (S.image fun qw ↦ viewMinInit (C.init p) qw.2).max' (h.image _)
  else C.init p

theorem safeMinMaxAlg_def {P V : Type*} [Fintype P] [LinearOrder V]
    (θ : P → ℕ → ℕ) (p : P) (C : SyncConfig P V) :
    safeMinMaxAlg θ p C = by
      classical
      let k := C.round - min (θ p C.round) C.round
      let S := (subViewsAtDepth k p (C.localView p)).toFinset
      exact if h : S.Nonempty then
        (S.image fun qw ↦ viewMinInit (C.init p) qw.2).max' (h.image _)
      else C.init p := by rfl

/-- `safeMinMaxAlg` depends only on `p`-indistinguishable local views. -/
theorem safeMinMaxAlg_isStabilizingAlg {P V : Type*} [Fintype P] [LinearOrder V] [Nonempty P]
    (MA : Set (CommPattern P)) (θ : P → ℕ → ℕ) :
    (maSystemModel P V MA).IsStabilizingAlg (safeMinMaxAlg θ) := by
  rw [SystemModel.isStabilizingAlg_iff]
  intro p C₁ C₂ h
  have hind : C₁.localView p = C₂.localView p := maSystemModel_indist_iff.mp h
  have hround : C₁.round = C₂.round := SyncConfig.round_eq_of_localView_eq hind
  have hinit : C₁.init p = C₂.init p := SyncConfig.init_eq_of_localView_eq hind
  simp [safeMinMaxAlg_def, hind, hround, hinit]

/-- Safe MinMax solves strong stabilizing consensus under bounded rootedness (`§7.2.3`). -/
theorem safeMinMaxAlg_solvesStrongStabilizing_of_boundedRooted {P V : Type*} [Fintype P]
    [Nonempty P] [LinearOrder V] {MA : Set (CommPattern P)} (hBR : IsBoundedRooted MA)
    {θ : P → ℕ → ℕ} (hθ : IsCutOff θ) :
    (maSystemModel P V MA).SolvesStrongStabilizing (safeMinMaxAlg θ) := by
  classical
  refine ⟨safeMinMaxAlg_isStabilizingAlg MA θ, ?_⟩
  intro γ hγ
  rw [maSystemModel_admissible_iff] at hγ
  obtain ⟨I, G, hG, rfl⟩ := hγ
  obtain ⟨T, hT⟩ := hBR G hG
  let H := maHOSystem P V MA
  let bc : Set P := H.broadcasters (syncExec I G)
  have hbc_ne : bc.Nonempty := by
    obtain ⟨root, hroot⟩ := hT 0
    exact ⟨root, maHOSystem_broadcasters_iff.mpr fun q ↦
      ⟨T, (mem_syncHeard_iff_causalReachSteps G T root q).mpr (hroot q)⟩⟩
  let bcFin : Finset P := Finset.univ.filter fun x ↦ x ∈ bc
  have hbcFin_ne : bcFin.Nonempty := by
    obtain ⟨b, hb⟩ := hbc_ne; exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  let v : V := (bcFin.image I).min' (hbcFin_ne.image I)
  have hv_wit : ∃ b ∈ bc, I b = v := by
    obtain ⟨b, hb, hbv⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hbcFin_ne.image I))
    exact ⟨b, (Finset.mem_filter.mp hb).2, hbv⟩
  have hv_le : ∀ b ∈ bc, v ≤ I b := fun b hb ↦
    Finset.min'_le _ _
      (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩, rfl⟩)
  let waitFn : P × P → ℕ := fun ⟨b, q⟩ ↦
    if h : b ∈ bc then Classical.choose ((maHOSystem_broadcasters_iff.mp h) q) else 0
  let R : ℕ := ((Finset.univ : Finset (P × P)).image waitFn).max'
    (Finset.univ_nonempty.image _)
  have hR : ∀ b ∈ bc, ∀ q : P, b ∈ syncHeard G R q := by
    intro b hb q
    have hspec : b ∈ syncHeard G (waitFn (b, q)) q := by
      simp only [waitFn, dite_eq_left hb]
      exact Classical.choose_spec ((maHOSystem_broadcasters_iff.mp hb) q)
    exact syncHeard_mono G (Finset.le_max' _ _ (Finset.mem_image.mpr
      ⟨(b, q), Finset.mem_univ _, rfl⟩)) q hspec
  obtain ⟨b₀, hb₀, hb₀v⟩ := hv_wit
  refine ⟨v, ⟨b₀, by simpa [H] using hb₀v⟩, fun p _ ↦ ?_⟩
  obtain ⟨L₁, hL₁⟩ := tendsto_atTop_atTop.mp (hθ.tendsto_cutoff p) R
  obtain ⟨L₂, hL₂⟩ := tendsto_atTop_atTop.mp (hθ.tendsto_window p) (max T 1)
  refine ⟨max L₁ L₂, fun t ht ↦ ?_⟩
  have ht₁ : R ≤ θ p t := hL₁ t (le_trans (le_max_left L₁ L₂) ht)
  have ht₂ : max T 1 ≤ t - θ p t := hL₂ t (le_trans (le_max_right L₁ L₂) ht)
  have hlt : θ p t < t := by omega
  have hTk : T ≤ t - θ p t := le_trans (le_max_left T 1) ht₂
  let t₀ := θ p t
  let k := t - t₀
  have htk : t₀ + k = t := Nat.add_sub_of_le hlt.le
  obtain ⟨root, hroot⟩ := hT t₀
  have hroot_sub_bc : syncHeard G t₀ root ⊆ bc := fun s hs ↦
    maHOSystem_broadcasters_iff.mpr fun q ↦
      ⟨t₀ + T, causalReachSteps_syncHeard_subset G (hroot q) hs⟩
  have hroot_val : viewMinInit (I p) (syncLocalView I G t₀ root) = v := by
    apply le_antisymm
    · rw [← hb₀v]
      exact viewMinInit_syncLocalView_le (I p) I G t₀ (syncHeard_mono G ht₁ root (hR b₀ hb₀ root))
    · obtain ⟨s, hs, hseq⟩ := exists_mem_syncHeard_eq_viewMinInit (I p) I G t₀ root
      rw [← hseq]; exact hv_le s (hroot_sub_bc hs)
  have hroot_mem : (root, syncLocalView I G t₀ root) ∈
      subViewsAtDepth k p (syncLocalView I G t p) := by
    rw [← htk]
    exact (mem_subViewsAtDepth_syncLocalView_iff I G t₀ k p root _).mpr
      ⟨causalReachSteps_mono G hTk (hroot p), rfl⟩
  rw [safeMinMaxAlg_def, syncExec_round, syncExec_init, localView_syncExec]
  dsimp only
  rw [show t - min (θ p t) t = k by simp [k, t₀, min_eq_left hlt.le]]
  set S := (subViewsAtDepth k p (syncLocalView I G t p)).toFinset
  have hS : S.Nonempty := ⟨(root, syncLocalView I G t₀ root), List.mem_toFinset.mpr hroot_mem⟩
  rw [dite_eq_left hS]
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun u hu ↦ ?_
    obtain ⟨qw, hqw, rfl⟩ := Finset.mem_image.mp hu
    have hqw' := List.mem_toFinset.mp hqw
    rw [← htk] at hqw'
    obtain ⟨_, hw⟩ := (mem_subViewsAtDepth_syncLocalView_iff I G t₀ k p qw.1 qw.2).mp hqw'
    rw [hw, ← hb₀v]
    exact viewMinInit_syncLocalView_le (I p) I G t₀ (syncHeard_mono G ht₁ qw.1 (hR b₀ hb₀ qw.1))
  · rw [← hroot_val]
    exact Finset.le_max' (S.image fun qw ↦ viewMinInit (I p) qw.2)
      (viewMinInit (I p) (syncLocalView I G t₀ root))
      (Finset.mem_image.mpr
        ⟨(root, syncLocalView I G t₀ root), List.mem_toFinset.mpr hroot_mem, rfl⟩)

/-- Every `BDLL` pattern is boundedly rooted (`§7.2.4`). -/
theorem bdllPatterns_isBoundedRooted : IsBoundedRooted bdllPatterns := by
  rintro G ⟨_, T, hbd⟩
  refine ⟨T + 1, fun r ↦ ?_⟩
  obtain ⟨s, hrs, hsrT, hsLL⟩ := hbd r
  obtain ⟨d₁, hd₁⟩ := Nat.exists_eq_add_of_le hrs
  obtain ⟨d₂, hd₂⟩ := Nat.exists_eq_add_of_le hsrT
  have hsum : d₁ + 1 + d₂ = T + 1 := by omega
  rcases hsLL with hs | hs | hs
  · refine ⟨.left, fun p ↦ ?_⟩
    rw [← hsum]
    have h2 : causalReachSteps G (r + d₁) 1 .left p := by
      rw [causalReachSteps_succ]
      refine ⟨.left, (causalReachSteps_zero G (r + d₁) .left .left).mpr rfl, ?_⟩
      cases p
      · exact Or.inl rfl
      · exact Or.inr (by rw [Nat.add_zero, ← hd₁, hs]; simp)
    exact causalReachSteps_trans G
      (causalReachSteps_trans G (causalReachSteps_refl G r d₁ .left) h2)
      (causalReachSteps_refl G (r + d₁ + 1) d₂ p)
  · refine ⟨.left, fun p ↦ ?_⟩
    rw [← hsum]
    have h2 : causalReachSteps G (r + d₁) 1 .left p := by
      rw [causalReachSteps_succ]
      refine ⟨.left, (causalReachSteps_zero G (r + d₁) .left .left).mpr rfl, ?_⟩
      exact Or.inr (by rw [Nat.add_zero, ← hd₁, hs]; trivial)
    exact causalReachSteps_trans G
      (causalReachSteps_trans G (causalReachSteps_refl G r d₁ .left) h2)
      (causalReachSteps_refl G (r + d₁ + 1) d₂ p)
  · refine ⟨.right, fun p ↦ ?_⟩
    rw [← hsum]
    have h2 : causalReachSteps G (r + d₁) 1 .right p := by
      rw [causalReachSteps_succ]
      refine ⟨.right, (causalReachSteps_zero G (r + d₁) .right .right).mpr rfl, ?_⟩
      cases p
      · exact Or.inr (by rw [Nat.add_zero, ← hd₁, hs]; simp)
      · exact Or.inl rfl
    exact causalReachSteps_trans G
      (causalReachSteps_trans G (causalReachSteps_refl G r d₁ .right) h2)
      (causalReachSteps_refl G (r + d₁ + 1) d₂ p)

/-- Safe MinMax solves strong stabilizing consensus on `BDLL` (`§7.2.4`). -/
theorem safeMinMaxAlg_solvesStrongStabilizing_bdll (V : Type*) [LinearOrder V]
    {θ : TwoProc → ℕ → ℕ} (hθ : IsCutOff θ) :
    (bdllModel V).toSystemModel.SolvesStrongStabilizing (safeMinMaxAlg θ) := by
  unfold bdllModel; rw [maHOSystem_toSystemModel]
  exact safeMinMaxAlg_solvesStrongStabilizing_of_boundedRooted bdllPatterns_isBoundedRooted hθ

theorem safeMinMaxAlg_solvesStabilizing_bdll (V : Type*) [LinearOrder V]
    {θ : TwoProc → ℕ → ℕ} (hθ : IsCutOff θ) :
    (bdllModel V).toSystemModel.SolvesStabilizing (safeMinMaxAlg θ) :=
  (safeMinMaxAlg_solvesStrongStabilizing_bdll V hθ).solvesStabilizing

/-! ## One-Message Lossy-Link Algorithm (`§7.2.5`) -/

private noncomputable def oneMsgViewAux {V : Type*} (d : V) :
    SyncLocalView TwoProc V → TwoProc → V :=
  @SyncLocalView.rec TwoProc V (fun _ ↦ TwoProc → V) (fun _ ↦ TwoProc → V)
    (fun v _ ↦ v)
    (fun f ih p ↦ match f p with
      | none => d
      | some w => by
          classical
          exact if p.other ∈ viewHeard p w then ih p p
          else match f p.other with
            | some _ => ih p.other p.other
            | none => ih p p)
    (fun _ ↦ d)
    (fun _ res q ↦ res q)

/-- Recursive local output computation for the one-message lossy-link algorithm (`§7.2.5`). -/
noncomputable def oneMsgView {V : Type*} (d : V) (p : TwoProc) (w : SyncLocalView TwoProc V) : V :=
  oneMsgViewAux d w p

@[simp]
theorem oneMsgView_init {V : Type*} (d : V) (p : TwoProc) (v : V) :
    oneMsgView d p (.init v : SyncLocalView TwoProc V) = v := by
  unfold oneMsgView oneMsgViewAux; rfl

@[simp]
theorem oneMsgView_step {V : Type*} (d : V) (p : TwoProc)
    (f : TwoProc → Option (SyncLocalView TwoProc V)) :
    oneMsgView d p (.step f) =
      match f p with
      | none => d
      | some w => by
          classical
          exact if p.other ∈ viewHeard p w then oneMsgView d p w
          else match f p.other with
            | some w' => oneMsgView d p.other w'
            | none => oneMsgView d p w := by
  unfold oneMsgView oneMsgViewAux
  dsimp only
  cases hfp : f p with
  | none => simp
  | some w =>
      dsimp only
      split_ifs
      · simp
      · cases hfpo : f p.other <;> simp

/-- One-message lossy-link algorithm (`§7.2.5`). -/
noncomputable def oneMsgAlg {V : Type*} (p : TwoProc) (C : SyncConfig TwoProc V) : V :=
  oneMsgView (C.init p) p (C.localView p)

theorem oneMsgAlg_def {V : Type*} (p : TwoProc) (C : SyncConfig TwoProc V) :
    oneMsgAlg p C = oneMsgView (C.init p) p (C.localView p) := by rfl

/-- `oneMsgAlg` depends only on `p`-indistinguishable local views. -/
theorem oneMsgAlg_isStabilizingAlg {V : Type*} (MA : Set (CommPattern TwoProc)) :
    (maSystemModel TwoProc V MA).IsStabilizingAlg oneMsgAlg := by
  rw [SystemModel.isStabilizingAlg_iff]
  intro p C₁ C₂ h
  have hind : C₁.localView p = C₂.localView p := maSystemModel_indist_iff.mp h
  have hinit : C₁.init p = C₂.init p := SyncConfig.init_eq_of_localView_eq hind
  simp [oneMsgAlg_def, hind, hinit]

private theorem not_mem_syncHeard_of_never_from {G : CommPattern TwoProc} {p : TwoProc}
    (hnever : ∀ t, ¬ G t p.other p) (t : ℕ) : p.other ∉ syncHeard G t p := by
  induction t with
  | zero => simp [TwoProc.other_ne]
  | succ t ih =>
      simp only [mem_syncHeard_succ_iff, not_exists, not_and]
      intro q hqp hmem
      rcases TwoProc.eq_or_eq_other p q with rfl | rfl
      · exact ih hmem
      · rcases hqp with hqp | hqp <;> [exact TwoProc.other_ne p hqp; exact hnever t hqp]

private theorem not_mem_syncHeard_before {G : CommPattern TwoProc} {sender : TwoProc} {t₀ : ℕ}
    (hnever : ∀ t ≠ t₀, ¬ G t sender sender.other) (t : ℕ) (ht : t ≤ t₀) :
    sender ∉ syncHeard G t sender.other := by
  induction t with
  | zero => simp only [syncHeard_zero, mem_singleton_iff]; exact (TwoProc.other_ne sender).symm
  | succ t ih =>
      simp only [mem_syncHeard_succ_iff, not_exists, not_and]
      intro q hq hmem
      rcases TwoProc.eq_or_eq_other sender.other q with hq' | hq'
      · rw [hq'] at hmem; exact ih (Nat.le_of_succ_le ht) hmem
      · rw [TwoProc.other_other] at hq'
        rw [hq'] at hq
        rcases hq with hq | hq
        · exact TwoProc.other_ne sender hq.symm
        · exact hnever t (by omega) hq

private theorem oneMsgView_eq_init_of_never {V : Type*} (d : V) (I : TwoProc → V)
    (G : CommPattern TwoProc) {p : TwoProc} (hnever : ∀ t, ¬ G t p.other p) (t : ℕ) :
    oneMsgView d p (syncLocalView I G t p) = I p := by
  induction t with
  | zero => simp
  | succ t ih =>
      classical
      have hnot : p.other ∉ syncHeard G t p := not_mem_syncHeard_of_never_from hnever t
      simp [oneMsgView_step, hnot, hnever t, ih]

private theorem oneMsgAlg_stabilizes_of_single_msg {V : Type*} (I : TwoProc → V)
    (G : CommPattern TwoProc) {sender : TwoProc} (t₀ : ℕ)
    (hmsg : G t₀ sender sender.other) (hnever_sender : ∀ t, ¬ G t sender.other sender)
    (hnever_recv : ∀ t ≠ t₀, ¬ G t sender sender.other) :
    ∀ p : TwoProc, ∀ t ≥ t₀ + 1, oneMsgAlg p (syncExec I G t) = I sender := by
  have hrecv_ge : ∀ t ≥ t₀ + 1,
      oneMsgView (I sender.other) sender.other (syncLocalView I G t sender.other) = I sender := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
        classical
        have hnot_heard := not_mem_syncHeard_before hnever_recv t₀ le_rfl
        have hsender_eq := oneMsgView_eq_init_of_never (I sender.other) I G hnever_sender t₀
        simp [syncLocalView_succ, oneMsgView_step, TwoProc.other_other, hnot_heard, hmsg,
          hsender_eq]
    | succ t ht ih =>
        classical
        have hheard : sender ∈ syncHeard G t sender.other := syncHeard_mono G ht sender.other
          ((mem_syncHeard_succ_iff G t₀ sender.other sender).mpr
            ⟨sender, Or.inr hmsg, self_mem_syncHeard G t₀ sender⟩)
        simp [syncLocalView_succ, oneMsgView_step, TwoProc.other_other, hheard, ih]
  intro p t ht
  simp only [oneMsgAlg_def, syncExec_init, localView_syncExec]
  rcases TwoProc.eq_or_eq_other sender p with rfl | rfl
  · exact oneMsgView_eq_init_of_never (I p) I G hnever_sender t
  · exact hrecv_ge t ht

/-- One-message lossy-link algorithm solves strong stabilizing consensus (`§7.2.5`). -/
theorem oneMsgAlg_solvesStrongStabilizing_oneMessageLL (V : Type*) :
    (oneMessageLLModel V).toSystemModel.SolvesStrongStabilizing oneMsgAlg := by
  unfold oneMessageLLModel; rw [maHOSystem_toSystemModel]
  refine ⟨oneMsgAlg_isStabilizingAlg oneMessageLLPatterns, ?_⟩
  intro γ hγ
  rw [maSystemModel_admissible_iff] at hγ
  obtain ⟨I, G, ⟨t₀, hmsg, hrest⟩, rfl⟩ := hγ
  rcases hmsg with hR | hL
  · have hnever_l : ∀ t, ¬ G t TwoProc.left.other .left := fun t ↦ by
      by_cases ht : t = t₀
      · subst ht; simp [hR]
      · simp [(isSilentGraph_iff (G t)).mp (hrest t ht)]
    have hnever_r : ∀ t ≠ t₀, ¬ G t .left TwoProc.left.other := fun t ht ↦ by
      simp [(isSilentGraph_iff (G t)).mp (hrest t ht)]
    exact ⟨I .left, ⟨.left, by rw [maSystemModel_execInitVal]⟩,
      fun p _ ↦ ⟨t₀ + 1, oneMsgAlg_stabilizes_of_single_msg I G t₀ (by simp [hR])
        hnever_l hnever_r p⟩⟩
  · have hnever_r : ∀ t, ¬ G t TwoProc.right.other .right := fun t ↦ by
      by_cases ht : t = t₀
      · subst ht; simp [hL]
      · simp [(isSilentGraph_iff (G t)).mp (hrest t ht)]
    have hnever_l : ∀ t ≠ t₀, ¬ G t .right TwoProc.right.other := fun t ht ↦ by
      simp [(isSilentGraph_iff (G t)).mp (hrest t ht)]
    exact ⟨I .right, ⟨.right, by rw [maSystemModel_execInitVal]⟩,
      fun p _ ↦ ⟨t₀ + 1, oneMsgAlg_stabilizes_of_single_msg I G t₀ (by simp [hL])
        hnever_r hnever_l p⟩⟩

/-- One-message lossy-link algorithm solves weak stabilizing consensus (`§7.2.5`). -/
theorem oneMsgAlg_solvesStabilizing_oneMessageLL (V : Type*) :
    (oneMessageLLModel V).toSystemModel.SolvesStabilizing oneMsgAlg :=
  (oneMsgAlg_solvesStrongStabilizing_oneMessageLL V).solvesStabilizing

end Papers.arxiv_2411_07106
