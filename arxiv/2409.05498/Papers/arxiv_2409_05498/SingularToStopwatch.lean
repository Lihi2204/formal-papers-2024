module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catalin Dima, Mariem Hammami, Youssouf
   Oualhadj, Régine Laleau, "Deciding the synthesis problem for hybrid games through
   bisimulation", arXiv:2409.05498v1, https://arxiv.org/abs/2409.05498v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05498.AlternatingSimulation

import Mathlib.Tactic.FieldSimp

/-!
# Section 3: From Initialized Singular Games to Stopwatch Games

Formalizes Section 3 (`main.tex:362-702`) of Dima, Hammami, Oualhadj, and Laleau
(`arXiv:2409.05498v1`):

- The flow-rescaling transformation `toStopwatch` sending an arbitrary initialized singular game
  `𝒢_S` to an initialized stopwatch game `𝒢_W` (`main.tex:373-419`),
  handling all nonzero rational flows (both positive and negative) via `RatInterval.scaleInv`.
- The bijective configuration correspondence `gamma1Map` / `gamma1InvMap` (`γ₁` and `γ₁⁻¹`,
  `main.tex:425-453`).
- **Lemma (`main.tex:457-460`)**: `gamma1_witnessesSim` (`γ₁` witnesses `T(𝒢_S) ⪯_s T(𝒢_W)`).
- **Lemma (`main.tex:611-614`)**: `gamma1Inv_witnessesSim` (`γ₁⁻¹` witnesses `T(𝒢_W) ⪯_s T(𝒢_S)`).
- Preservation of syntactic edge determinism (`toStopwatch_edgeDeterministic`) and LTS determinism
  (`toStopwatch_lts_deterministic`).
-/

public section

namespace Papers.arxiv_2409_05498

open Cslib

section SingularToStopwatch

variable {L₁ L₂ X Act Obs : Type*}

/-- Flow function `flow_W` of the stopwatch game obtained from `G` (`main.tex:384-390`). -/
@[expose]
public def stopwatchFlow (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (l : L₁ ⊕ L₂) (x : X) : ℚ :=
  if G.flow l x = 0 then 0 else 1

/-- Transformed edge `e_W` in `𝒢_W` corresponding to `e ∈ G.edges` (`main.tex:392-418`). -/
public def stopwatchEdge (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (e : HybridEdge (L₁ ⊕ L₂) X Act) : HybridEdge (L₁ ⊕ L₂) X Act where
  src := e.src
  act := e.act
  guard := fun x ↦ (e.guard x).scaleInv (G.flow e.src x)
  rst := fun x ↦ match e.rst x with
    | none => none
    | some q => if G.flow e.dst x = 0 then some q else some (q / G.flow e.dst x)
  dst := e.dst

/-- Section 3 transformation `𝒢_S ↦ 𝒢_W` producing an initialized stopwatch game
(`main.tex:373-419`). -/
public def toStopwatch (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    InitializedSingularGame L₁ L₂ X Act Obs where
  initLoc := G.initLoc
  lbl := G.lbl
  flow := stopwatchFlow G
  edges := stopwatchEdge G '' G.edges
  edges_finite := G.edges_finite.image _
  initialized := by
    rintro _ ⟨e, he, rfl⟩ x hne
    have hflow_ne : G.flow e.src x ≠ G.flow e.dst x := by
      intro heq
      apply hne
      simp only [stopwatchFlow, stopwatchEdge, heq]
      rfl
    have hrst : e.rst x ≠ none := G.initialized e he x hflow_ne
    cases h : e.rst x with
    | none => exact (hrst h).elim
    | some q =>
      simp only [stopwatchEdge, h]
      split_ifs <;> simp

/-- `toStopwatch G` is an initialized stopwatch game (`main.tex:367-378`). -/
public theorem toStopwatch_isStopwatchGame (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    (toStopwatch G).IsStopwatchGame := by
  rw [InitializedSingularGame.isStopwatchGame_iff]
  intro l x
  change stopwatchFlow G l x = 0 ∨ stopwatchFlow G l x = 1
  simp only [stopwatchFlow]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Rescaled valuation `v*` associated with `(l, v) ∈ Q(𝒢_S)` (`main.tex:425-434`). -/
@[expose]
public noncomputable def gamma1Val (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (l : L₁ ⊕ L₂) (v : X → ℝ) : X → ℝ :=
  fun x ↦ if G.flow l x = 0 then v x else v x / (G.flow l x : ℝ)

/-- Inverse rescaled valuation associated with `(l, v*) ∈ Q(𝒢_W)` (`main.tex:443-452`). -/
@[expose]
public noncomputable def gamma1InvVal (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (l : L₁ ⊕ L₂) (v : X → ℝ) : X → ℝ :=
  fun x ↦ if G.flow l x = 0 then v x else v x * (G.flow l x : ℝ)

/-- Configuration bijection `γ₁ : Q(𝒢_S) → Q(𝒢_W)` (`main.tex:438-439`). -/
@[expose]
public noncomputable def gamma1Map (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (q : Config L₁ L₂ X) : Config L₁ L₂ X :=
  (q.1, gamma1Val G q.1 q.2)

/-- Inverse configuration bijection `γ₁⁻¹ : Q(𝒢_W) → Q(𝒢_S)` (`main.tex:443-452`). -/
@[expose]
public noncomputable def gamma1InvMap (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (q : Config L₁ L₂ X) : Config L₁ L₂ X :=
  (q.1, gamma1InvVal G q.1 q.2)

/-- `γ₁⁻¹` is a left inverse of `γ₁`. -/
@[simp]
public theorem gamma1InvMap_gamma1Map (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (q : Config L₁ L₂ X) :
    gamma1InvMap G (gamma1Map G q) = q := by
  ext
  · rfl
  · rename_i x
    simp only [gamma1InvMap, gamma1Map, gamma1InvVal, gamma1Val]
    by_cases h : G.flow q.1 x = 0
    · simp [h]
    · simp [h]

/-- `γ₁⁻¹` is a right inverse of `γ₁`. -/
@[simp]
public theorem gamma1Map_gamma1InvMap (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (q : Config L₁ L₂ X) :
    gamma1Map G (gamma1InvMap G q) = q := by
  ext
  · rfl
  · rename_i x
    simp only [gamma1InvMap, gamma1Map, gamma1InvVal, gamma1Val]
    by_cases h : G.flow q.1 x = 0
    · simp [h]
    · simp [h]

/-- `γ₁` preserves the initial configuration `q₀ = (l₀, 0)` (`main.tex:463`). -/
public theorem gamma1Map_initConfig (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    gamma1Map G G.initConfig = (toStopwatch G).initConfig := by
  ext
  · rfl
  · rename_i x
    simp only [gamma1Map, gamma1Val, InitializedSingularGame.initConfig_fst,
      InitializedSingularGame.initConfig_snd]
    by_cases h : G.flow (Sum.inl G.initLoc) x = 0
    · simp [h]
    · simp [h]

/-- Graph relation of `γ₁` on `Q(𝒢_S) × Q(𝒢_W)`. -/
public def gamma1Rel (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (p q : Config L₁ L₂ X) : Prop :=
  q = gamma1Map G p

/-- Graph relation of `γ₁⁻¹` on `Q(𝒢_W) × Q(𝒢_S)`. -/
public def gamma1InvRel (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (q p : Config L₁ L₂ X) : Prop :=
  p = gamma1InvMap G q

/-- `flip (gamma1Rel G)` coincides with `gamma1InvRel G`. -/
public theorem flip_gamma1Rel (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    flip (gamma1Rel G) = gamma1InvRel G := by
  funext q p
  exact propext ⟨fun h ↦ by simp [gamma1InvRel, show q = gamma1Map G p from h],
    fun h ↦ by simp [flip, gamma1Rel, show p = gamma1InvMap G q from h]⟩

private lemma delayVal_toStopwatch_eq (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (l : L₁ ⊕ L₂) (v : X → ℝ) (t : NNReal) (x : X) :
    (toStopwatch G).delayVal l (gamma1Val G l v) t x =
      if G.flow l x = 0 then G.delayVal l v t x
      else G.delayVal l v t x / (G.flow l x : ℝ) := by
  rw [InitializedSingularGame.delayVal_apply, InitializedSingularGame.delayVal_apply]
  simp only [toStopwatch, stopwatchFlow, gamma1Val]
  split_ifs with h
  · simp [h]
  · have hcR : (G.flow l x : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h
    push_cast
    field_simp

private lemma guard_toStopwatch_iff (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (e : HybridEdge (L₁ ⊕ L₂) X Act) (v : X → ℝ) (t : NNReal) (x : X) :
    (toStopwatch G).delayVal e.src (gamma1Val G e.src v) t x ∈ ((stopwatchEdge G e).guard x).toSet ↔
      G.delayVal e.src v t x ∈ (e.guard x).toSet := by
  rw [delayVal_toStopwatch_eq]
  simp only [stopwatchEdge]
  split_ifs with h
  · rw [h, RatInterval.scaleInv_zero]
  · exact (e.guard x).div_mem_scaleInv_iff h _

private lemma postVal_toStopwatch_eq (G : InitializedSingularGame L₁ L₂ X Act Obs)
    {e : HybridEdge (L₁ ⊕ L₂) X Act} (he : e ∈ G.edges) (v : X → ℝ) (t : NNReal) :
    resetApply (stopwatchEdge G e).rst ((toStopwatch G).delayVal e.src (gamma1Val G e.src v) t) =
      gamma1Val G e.dst (resetApply e.rst (G.delayVal e.src v t)) := by
  funext x
  cases hrst : e.rst x with
  | none =>
    have hflow : G.flow e.src x = G.flow e.dst x := by
      by_contra hne
      exact G.initialized e he x hne hrst
    have hW : (stopwatchEdge G e).rst x = none := by simp [stopwatchEdge, hrst]
    rw [resetApply_none hW, delayVal_toStopwatch_eq]
    simp only [gamma1Val, resetApply_none hrst, hflow]
  | some q =>
    have hW : (stopwatchEdge G e).rst x =
        if G.flow e.dst x = 0 then some q else some (q / G.flow e.dst x) := by
      simp [stopwatchEdge, hrst]
    simp only [gamma1Val, resetApply_some hrst]
    split_ifs with h0
    · simp only [h0, ↓reduceIte] at hW
      exact resetApply_some hW
    · simp only [h0, ↓reduceIte] at hW
      rw [resetApply_some hW]
      push_cast
      rfl

/-- Exact transition correspondence between `G` and `toStopwatch G` under `γ₁`:
`G.lts.Tr p m p' ↔ (toStopwatch G).lts.Tr (gamma1Map G p) m (gamma1Map G p')`. -/
public theorem toStopwatch_tr_iff (G : InitializedSingularGame L₁ L₂ X Act Obs)
    (p p' : Config L₁ L₂ X) (m : Move Act) :
    G.lts.Tr p m p' ↔ (toStopwatch G).lts.Tr (gamma1Map G p) m (gamma1Map G p') := by
  constructor
  · intro htr
    rcases G.lts_tr_iff.mp htr with ⟨e, he_step⟩
    rcases (G.stepWithEdge_iff).mp he_step with ⟨he, hsrc, hact, hdst, hgrd, hv'⟩
    refine (toStopwatch G).lts_tr_iff.mpr ⟨stopwatchEdge G e, ((toStopwatch G).stepWithEdge_iff).mpr
      ⟨⟨e, he, rfl⟩, hsrc, hact, hdst, ?_, ?_⟩⟩
    · intro x
      change (toStopwatch G).delayVal p.1 (gamma1Val G p.1 p.2) m.2 x ∈
        ((stopwatchEdge G e).guard x).toSet
      rw [← hsrc, guard_toStopwatch_iff]
      simpa [hsrc] using hgrd x
    · change gamma1Val G p'.1 p'.2 =
        resetApply (stopwatchEdge G e).rst
          ((toStopwatch G).delayVal p.1 (gamma1Val G p.1 p.2) m.2)
      rw [← hsrc, ← hdst, hv', ← hsrc, postVal_toStopwatch_eq G he]
  · intro htr
    rcases (toStopwatch G).lts_tr_iff.mp htr with ⟨eW, heW_step⟩
    rcases ((toStopwatch G).stepWithEdge_iff).mp heW_step with
      ⟨⟨e, he, rfl⟩, hsrc, hact, hdst, hgrd, hv'⟩
    change e.src = p.1 at hsrc
    change e.dst = p'.1 at hdst
    refine G.lts_tr_iff.mpr ⟨e, (G.stepWithEdge_iff).mpr ⟨he, hsrc, hact, hdst, ?_, ?_⟩⟩
    · intro x
      have hx := hgrd x
      change (toStopwatch G).delayVal p.1 (gamma1Val G p.1 p.2) m.2 x ∈
        ((stopwatchEdge G e).guard x).toSet at hx
      rw [← hsrc, guard_toStopwatch_iff] at hx
      simpa [hsrc] using hx
    · have hvW : gamma1Val G e.dst p'.2 =
          gamma1Val G e.dst (resetApply e.rst (G.delayVal e.src p.2 m.2)) := by
        have h1 : gamma1Val G p'.1 p'.2 =
            resetApply (stopwatchEdge G e).rst
              ((toStopwatch G).delayVal p.1 (gamma1Val G p.1 p.2) m.2) := hv'
        rw [hdst, h1, ← hsrc, postVal_toStopwatch_eq G he, hdst]
      have hinj : gamma1InvMap G (e.dst, gamma1Val G e.dst p'.2) =
          gamma1InvMap G (e.dst, gamma1Val G e.dst (resetApply e.rst (G.delayVal e.src p.2 m.2))) :=
        congrArg (fun u ↦ gamma1InvMap G (e.dst, u)) hvW
      have hL : gamma1InvMap G (gamma1Map G (e.dst, p'.2)) = (e.dst, p'.2) :=
        gamma1InvMap_gamma1Map G (e.dst, p'.2)
      have hR : gamma1InvMap G (gamma1Map G (e.dst, resetApply e.rst (G.delayVal e.src p.2 m.2))) =
          (e.dst, resetApply e.rst (G.delayVal e.src p.2 m.2)) :=
        gamma1InvMap_gamma1Map G _
      have hpair : (e.dst, p'.2) = (e.dst, resetApply e.rst (G.delayVal e.src p.2 m.2)) := by
        rw [← hL, ← hR]
        exact hinj
      simpa [hsrc] using congrArg Prod.snd hpair

/-- **Lemma (Section 3.2, `main.tex:457-460`)**: `γ₁` witnesses `T(𝒢_S) ⪯_s T(𝒢_W)`. -/
public theorem gamma1_witnessesSim (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    WitnessesSim G (toStopwatch G) (gamma1Rel G) where
  sim := {
    same_player := fun _ _ h ↦ by simp [show _ = gamma1Map G _ from h, gamma1Map]
    lbl_eq := fun _ _ h ↦ by
      simp [show _ = gamma1Map G _ from h, gamma1Map, toStopwatch]
    p1_step := fun p q h _ m p' htr ↦ by
      have hq : q = gamma1Map G p := h
      exact ⟨m, gamma1Map G p', hq ▸ (toStopwatch_tr_iff G p p' m).mp htr, rfl⟩
    p2_step := fun p q h _ m q' htr ↦ by
      have hq : q = gamma1Map G p := h
      rw [hq, ← gamma1Map_gamma1InvMap G q'] at htr
      exact ⟨m, gamma1InvMap G q', (toStopwatch_tr_iff G p (gamma1InvMap G q') m).mpr htr,
        (gamma1Map_gamma1InvMap G q').symm⟩
  }
  init_rel := (gamma1Map_initConfig G).symm

/-- **Lemma (Section 3.2, `main.tex:611-614`)**: `γ₁⁻¹` witnesses `T(𝒢_W) ⪯_s T(𝒢_S)`. -/
public theorem gamma1Inv_witnessesSim (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    WitnessesSim (toStopwatch G) G (gamma1InvRel G) where
  sim := {
    same_player := fun _ _ h ↦ by simp [show _ = gamma1InvMap G _ from h, gamma1InvMap]
    lbl_eq := fun _ _ h ↦ by
      simp [show _ = gamma1InvMap G _ from h, gamma1InvMap, toStopwatch]
    p1_step := fun q p h _ m q' htr ↦ by
      have hp : p = gamma1InvMap G q := h
      have hq : q = gamma1Map G p := by rw [hp, gamma1Map_gamma1InvMap]
      rw [hq, ← gamma1Map_gamma1InvMap G q'] at htr
      exact ⟨m, gamma1InvMap G q', (toStopwatch_tr_iff G p (gamma1InvMap G q') m).mpr htr, rfl⟩
    p2_step := fun q p h _ m p' htr ↦ by
      have hp : p = gamma1InvMap G q := h
      have hq : q = gamma1Map G p := by rw [hp, gamma1Map_gamma1InvMap]
      exact ⟨m, gamma1Map G p', hq ▸ (toStopwatch_tr_iff G p p' m).mp htr,
        (gamma1InvMap_gamma1Map G p').symm⟩
  }
  init_rel := by
    change G.initConfig = gamma1InvMap G (toStopwatch G).initConfig
    rw [← gamma1Map_initConfig G, gamma1InvMap_gamma1Map]

/-- `γ₁` witnesses alternating bisimilarity between `T(𝒢_S)` and `T(𝒢_W)`. -/
public theorem gamma1_witnessesBisim (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    WitnessesBisim G (toStopwatch G) (gamma1Rel G) where
  forward := gamma1_witnessesSim G
  backward := by
    rw [flip_gamma1Rel]
    exact gamma1Inv_witnessesSim G

/-- Every initialized singular game is alternating bisimilar to the stopwatch game
`toStopwatch G`. -/
public theorem singular_bisimilar_stopwatch (G : InitializedSingularGame L₁ L₂ X Act Obs) :
    Bisimilar G (toStopwatch G) :=
  bisimilar_iff.mpr ⟨gamma1Rel G, gamma1_witnessesBisim G⟩

/-- The singular-to-stopwatch transformation preserves syntactic edge determinism. -/
public theorem toStopwatch_edgeDeterministic {G : InitializedSingularGame L₁ L₂ X Act Obs}
    (hdet : G.EdgeDeterministic) :
    (toStopwatch G).EdgeDeterministic := by
  rw [InitializedSingularGame.edgeDeterministic_iff]
  rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hsrc hact ⟨v, hv₁, hv₂⟩
  change e₁.src = e₂.src at hsrc
  change e₁.act = e₂.act at hact
  let v₀ : X → ℝ := gamma1InvVal G e₁.src v
  have hv₀₁ : ∀ x, v₀ x ∈ (e₁.guard x).toSet := by
    intro x
    have hx := hv₁ x
    simp only [stopwatchEdge] at hx
    by_cases h0 : G.flow e₁.src x = 0
    · simpa [v₀, gamma1InvVal, h0] using hx
    · have hcR : (G.flow e₁.src x : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h0
      have hdiv : v₀ x / (G.flow e₁.src x : ℝ) = v x := by
        simp [v₀, gamma1InvVal, h0, mul_div_cancel_right₀ _ hcR]
      exact ((e₁.guard x).div_mem_scaleInv_iff h0 (v₀ x)).mp (hdiv ▸ hx)
  have hv₀₂ : ∀ x, v₀ x ∈ (e₂.guard x).toSet := by
    intro x
    have hx := hv₂ x
    simp only [stopwatchEdge] at hx
    rw [← hsrc] at hx
    by_cases h0 : G.flow e₁.src x = 0
    · simpa [v₀, gamma1InvVal, h0] using hx
    · have hcR : (G.flow e₁.src x : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h0
      have hdiv : v₀ x / (G.flow e₁.src x : ℝ) = v x := by
        simp [v₀, gamma1InvVal, h0, mul_div_cancel_right₀ _ hcR]
      exact ((e₂.guard x).div_mem_scaleInv_iff h0 (v₀ x)).mp (hdiv ▸ hx)
  have ⟨hdst, hrst⟩ := (G.edgeDeterministic_iff.mp hdet) e₁ he₁ e₂ he₂ hsrc hact ⟨v₀, hv₀₁, hv₀₂⟩
  refine ⟨hdst, ?_⟩
  funext x
  simp only [stopwatchEdge, hdst, hrst]

/-- The singular-to-stopwatch transformation preserves LTS determinism. -/
public theorem toStopwatch_lts_deterministic {G : InitializedSingularGame L₁ L₂ X Act Obs}
    (hdet : G.lts.Deterministic) :
    (toStopwatch G).lts.Deterministic := by
  refine ⟨fun q m q₁ q₂ h₁ h₂ ↦ ?_⟩
  rw [← gamma1Map_gamma1InvMap G q, ← gamma1Map_gamma1InvMap G q₁] at h₁
  rw [← gamma1Map_gamma1InvMap G q, ← gamma1Map_gamma1InvMap G q₂] at h₂
  have h₁' := (toStopwatch_tr_iff G (gamma1InvMap G q) (gamma1InvMap G q₁) m).mpr h₁
  have h₂' := (toStopwatch_tr_iff G (gamma1InvMap G q) (gamma1InvMap G q₂) m).mpr h₂
  have heq := hdet.eq_of_tr h₁' h₂'
  have hmap := congrArg (gamma1Map G) heq
  simpa using hmap

end SingularToStopwatch

end Papers.arxiv_2409_05498
