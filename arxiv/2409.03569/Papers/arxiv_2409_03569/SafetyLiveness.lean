module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Chalupa, Thomas A. Henzinger, Nicolas
   Mazzocchi, N. Ege Saraç, "QuAK: Quantitative Automata Kit", arXiv:2409.03569,
   https://arxiv.org/abs/2409.03569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.SafetyLiveness
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.CompleteLattice.Defs
public import Papers.arxiv_2409_03569.DecisionProblems

import Cslib.Foundations.Data.OmegaSequence.Init
import Cslib.Foundations.Data.OmegaSequence.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Quantitative Safety, Liveness, Safety Closure, and `Inf`/`DSum` Properties

This module formalizes the foundational safety and liveness theory from Section 2.2 of
*QuAK: Quantitative Automata Kit* (`arXiv:2409.03569`): lattice-valued quantitative properties,
quantitative safety (`main.tex:436-438`), safety closure (`main.tex:440`), quantitative liveness
(`main.tex:488-493`), safety-liveness decompositions (`main.tex:529-531`), the bridge to
`Cslib.ωLanguage.SafetyLiveness`, a self-contained König's lemma for finite quantitative automata,
and safety and `sup`-closedness of `Inf` and `DSum_λ` automata (`main.tex:374, 443`).

Automaton-level safety-closure and liveness-component constructions are in
`Papers.arxiv_2409_03569.SafetyLivenessConstructions`.

## Main definitions

* `IsSafe`, `safetyClosure`, `IsLive`, `IsSupClosed`, `livenessComponent`: general definitions
  over any complete lattice `D`.
* `BoundedDomain`: the nontrivial complete lattice `[-∞, top] ⊆ EReal` for automaton semantics.
* `QuantAutomaton.toProp`, `QuantAutomaton.realSafetyClosure`.

## Main results

* `isSafe_iff_eq_safetyClosure`, `isLive_iff_lt_safetyClosure`, `isLive_iff_safetyClosure_eq_top`,
  `safetyLiveness_decomposition`, and the `Cslib.ωLanguage` boolean specializations.
* `QuantAutomaton.exists_run_ge_of_forall_finRun`: König's lemma for finite quantitative automata.
* `QuantAutomaton.isSafe_valInf`, `QuantAutomaton.isSafe_valDSum`,
  `QuantAutomaton.isSupClosed_valDSum`, `QuantAutomaton.isSupClosed_of_val_mem_weights`.
-/

public section

namespace Papers.arxiv_2409_03569

open Cslib Filter

/-! ### General quantitative properties on a complete lattice -/

section LatticeProperties

variable {α D : Type*} [CompleteLattice D]

/-- A quantitative property maps infinite words `Σ^ω` to a complete lattice `D` (`main.tex:321`). -/
abbrev QuantProperty (α D : Type*) := ωSequence α → D

/-- A quantitative property `Φ : Σ^ω → D` is *safe* iff every wrong membership query
`¬ (v ≤ Φ w)` has a finite prefix `u ≺ w` with `¬ (v ≤ ⨆ w', Φ (u ++ω w'))`
(Definition at `main.tex:436-438`). -/
def IsSafe (Φ : QuantProperty α D) : Prop :=
  ∀ (w : ωSequence α) (v : D), ¬ (v ≤ Φ w) →
    ∃ n : ℕ, ¬ (v ≤ ⨆ w' : ωSequence α, Φ (w.take n ++ω w'))

/-- The safety closure `SafetyCl(Φ)(w) = ⨅ n, ⨆ w', Φ (w.take n ++ω w')` (`main.tex:440`). -/
def safetyClosure (Φ : QuantProperty α D) (w : ωSequence α) : D :=
  ⨅ n : ℕ, ⨆ w' : ωSequence α, Φ (w.take n ++ω w')

/-- A quantitative property `Φ : Σ^ω → D` is *live* iff whenever `Φ w < ⊤`, there exists `v ∈ D`
with `¬ (v ≤ Φ w)` such that `v ≤ ⨆ w', Φ (w.take n ++ω w')` for every prefix length `n`
(Definition at `main.tex:488-490`). -/
def IsLive (Φ : QuantProperty α D) : Prop :=
  ∀ w : ωSequence α, Φ w < ⊤ →
    ∃ v : D, ¬ (v ≤ Φ w) ∧ ∀ n : ℕ, v ≤ ⨆ w' : ωSequence α, Φ (w.take n ++ω w')

/-- A quantitative property `Φ` is `sup`-closed iff every finite prefix `u` admits a continuation
`w` attaining `⨆ w', Φ (u ++ω w')` (`main.tex:374`). -/
def IsSupClosed (Φ : QuantProperty α D) : Prop :=
  ∀ u : List α, ∃ w : ωSequence α, Φ (u ++ω w) = ⨆ w' : ωSequence α, Φ (u ++ω w')

lemma isSafe_iff {Φ : QuantProperty α D} :
    IsSafe Φ ↔ ∀ (w : ωSequence α) (v : D), ¬ (v ≤ Φ w) →
      ∃ n : ℕ, ¬ (v ≤ ⨆ w' : ωSequence α, Φ (w.take n ++ω w')) := Iff.rfl

lemma isLive_iff {Φ : QuantProperty α D} :
    IsLive Φ ↔ ∀ w : ωSequence α, Φ w < ⊤ →
      ∃ v : D, ¬ (v ≤ Φ w) ∧ ∀ n : ℕ, v ≤ ⨆ w' : ωSequence α, Φ (w.take n ++ω w') := Iff.rfl

lemma isSupClosed_iff {Φ : QuantProperty α D} :
    IsSupClosed Φ ↔ ∀ u : List α, ∃ w : ωSequence α,
      Φ (u ++ω w) = ⨆ w' : ωSequence α, Φ (u ++ω w') := Iff.rfl

lemma safetyClosure_apply (Φ : QuantProperty α D) (w : ωSequence α) :
    safetyClosure Φ w = ⨅ n : ℕ, ⨆ w' : ωSequence α, Φ (w.take n ++ω w') := by
  simp [safetyClosure]

lemma le_safetyClosure (Φ : QuantProperty α D) (w : ωSequence α) :
    Φ w ≤ safetyClosure Φ w := by
  rw [safetyClosure_apply]
  refine le_iInf fun n ↦ ?_
  have hw : w = w.take n ++ω w.drop n := (ωSequence.append_take_drop n w).symm
  conv_lhs => rw [hw]
  exact le_iSup (fun w' ↦ Φ (w.take n ++ω w')) (w.drop n)

lemma safetyClosure_mono {Φ Ψ : QuantProperty α D} (h : ∀ w, Φ w ≤ Ψ w) (w : ωSequence α) :
    safetyClosure Φ w ≤ safetyClosure Ψ w := by
  rw [safetyClosure_apply, safetyClosure_apply]
  exact iInf_mono fun n ↦ iSup_mono fun w' ↦ h _

/-- The safety closure of any property is safe (`main.tex:440`). -/
theorem isSafe_safetyClosure (Φ : QuantProperty α D) : IsSafe (safetyClosure Φ) := by
  rw [isSafe_iff]
  intro w v hnot
  rw [safetyClosure_apply] at hnot
  have hex : ∃ n : ℕ, ¬ (v ≤ ⨆ w' : ωSequence α, Φ (w.take n ++ω w')) := by
    by_contra hall
    push Not at hall
    exact hnot (le_iInf hall)
  obtain ⟨n, hn⟩ := hex
  refine ⟨n, fun hle ↦ hn (hle.trans ?_)⟩
  refine iSup_le fun w' ↦ ?_
  rw [safetyClosure_apply]
  refine (iInf_le _ n).trans ?_
  have htake : (w.take n ++ω w').take n = w.take n := by
    rw [ωSequence.take_append_of_le_length (h := by simp), List.take_of_length_le (by simp)]
  rw [htake]

/-- `safetyClosure Φ` is the least safe property bounding `Φ` from above (`main.tex:440`). -/
theorem safetyClosure_minimal {Φ Ψ : QuantProperty α D} (hΨ : IsSafe Ψ)
    (hle : ∀ w, Φ w ≤ Ψ w) (w : ωSequence α) : safetyClosure Φ w ≤ Ψ w := by
  by_contra hnot
  obtain ⟨n, hn⟩ := (isSafe_iff.mp hΨ) w (safetyClosure Φ w) hnot
  apply hn
  rw [safetyClosure_apply]
  exact (iInf_le _ n).trans (iSup_mono fun w' ↦ hle _)

/-- A quantitative property is safe iff it coincides with its safety closure (`main.tex:440`). -/
theorem isSafe_iff_eq_safetyClosure (Φ : QuantProperty α D) :
    IsSafe Φ ↔ Φ = safetyClosure Φ := by
  constructor
  · intro h
    funext w
    exact le_antisymm (le_safetyClosure Φ w) (safetyClosure_minimal h (fun _ ↦ le_rfl) w)
  · intro h
    rw [h]
    exact isSafe_safetyClosure Φ

/-- A quantitative property is live iff `Φ w < safetyClosure Φ w` whenever `Φ w < ⊤`
(`main.tex:492`, Henzinger–Mazzocchi–Saraç 2023 Thm. 37). -/
theorem isLive_iff_lt_safetyClosure (Φ : QuantProperty α D) :
    IsLive Φ ↔ ∀ w : ωSequence α, Φ w < ⊤ → Φ w < safetyClosure Φ w := by
  rw [isLive_iff]
  constructor
  · intro h w hlt
    obtain ⟨v, hnot, hv⟩ := h w hlt
    have hvle : v ≤ safetyClosure Φ w := by
      rw [safetyClosure_apply]
      exact le_iInf hv
    refine lt_of_le_of_ne (le_safetyClosure Φ w) fun heq ↦ hnot (heq ▸ hvle)
  · intro h w hlt
    have hlt' := h w hlt
    refine ⟨safetyClosure Φ w, fun hle ↦ lt_irrefl _ (lt_of_lt_of_le hlt' hle), fun n ↦ ?_⟩
    rw [safetyClosure_apply]
    exact iInf_le _ n

/-- For a `sup`-closed quantitative property, liveness is equivalent to its safety closure being
identically `⊤` (`main.tex:493`, Boker–Henzinger–Mazzocchi–Saraç 2023 Thm. 5.7). -/
theorem isLive_iff_safetyClosure_eq_top {Φ : QuantProperty α D} (hsup : IsSupClosed Φ) :
    IsLive Φ ↔ ∀ w : ωSequence α, safetyClosure Φ w = ⊤ := by
  rw [isLive_iff_lt_safetyClosure]
  constructor
  · intro hlive w
    by_contra hne
    rw [safetyClosure_apply] at hne
    have hex : ∃ n : ℕ, (⨆ w' : ωSequence α, Φ (w.take n ++ω w')) ≠ ⊤ := by
      by_contra hall
      push Not at hall
      exact hne (by simp [hall])
    obtain ⟨n, hn⟩ := hex
    obtain ⟨w₁, hw₁⟩ := isSupClosed_iff.mp hsup (w.take n)
    let w₂ : ωSequence α := w.take n ++ω w₁
    have hlt : Φ w₂ < ⊤ := lt_of_le_of_ne le_top (hw₁ ▸ hn)
    have hcl_le : safetyClosure Φ w₂ ≤ Φ w₂ := by
      rw [safetyClosure_apply]
      refine (iInf_le _ n).trans ?_
      have htake : w₂.take n = w.take n := by
        simp only [w₂]
        rw [ωSequence.take_append_of_le_length (h := by simp), List.take_of_length_le (by simp)]
      rw [htake, hw₁]
    exact (hlive w₂ hlt).not_ge hcl_le
  · intro htop w hlt
    rw [htop w]
    exact hlt

/-- The canonical liveness component `Ψ` in the safety-liveness decomposition of `Φ`
(`main.tex:530`). -/
noncomputable def livenessComponent (Φ : QuantProperty α D) (w : ωSequence α) : D := by
  classical
  exact if Φ w = safetyClosure Φ w then ⊤ else Φ w

lemma le_livenessComponent (Φ : QuantProperty α D) (w : ωSequence α) :
    Φ w ≤ livenessComponent Φ w := by
  classical
  simp only [livenessComponent]
  split_ifs
  · exact le_top
  · exact le_rfl

/-- `livenessComponent Φ` is live (`main.tex:529-530`). -/
theorem isLive_livenessComponent (Φ : QuantProperty α D) : IsLive (livenessComponent Φ) := by
  classical
  rw [isLive_iff_lt_safetyClosure]
  intro w hlt
  have hne : Φ w ≠ safetyClosure Φ w := by
    intro heq
    simp only [livenessComponent, heq, ↓reduceIte] at hlt
    exact lt_irrefl ⊤ hlt
  have hψ : livenessComponent Φ w = Φ w := by
    simp [livenessComponent, hne]
  rw [hψ]
  exact lt_of_lt_of_le (lt_of_le_of_ne (le_safetyClosure Φ w) hne)
    (safetyClosure_mono (le_livenessComponent Φ) w)

/-- Every quantitative property decomposes as the pointwise meet (minimum) of its safety closure
and a liveness property (`main.tex:529-530`, Henzinger–Mazzocchi–Saraç 2023 Thm. 44). -/
theorem safetyLiveness_decomposition (Φ : QuantProperty α D) :
    IsSafe (safetyClosure Φ) ∧ IsLive (livenessComponent Φ) ∧
      ∀ w : ωSequence α, Φ w = safetyClosure Φ w ⊓ livenessComponent Φ w := by
  classical
  refine ⟨isSafe_safetyClosure Φ, isLive_livenessComponent Φ, fun w ↦ ?_⟩
  simp only [livenessComponent]
  split_ifs with h
  · rw [inf_top_eq, h]
  · exact (inf_eq_right.mpr (le_safetyClosure Φ w)).symm

end LatticeProperties

section BooleanBridge

variable {α : Type*}

/-- Quantitative safety on the boolean lattice `Prop` coincides with `Cslib.ωLanguage.IsSafety`
(`main.tex:430-438`). -/
theorem isSafe_prop_iff_omegaLanguage_isSafety (P : ωLanguage α) :
    IsSafe (D := Prop) (fun w ↦ w ∈ P) ↔ P.IsSafety := by
  rw [isSafe_iff, ωLanguage.isSafety_iff]
  constructor
  · intro h xs hxs
    obtain ⟨n, hn⟩ := h xs True (fun hle ↦ hxs (hle trivial))
    refine ⟨n, fun ys hys ↦ hn fun _ ↦ ?_⟩
    exact le_iSup (fun w' ↦ (xs.take n ++ω w' ∈ P)) ys hys
  · intro h w v hnot
    have hv : v := by
      by_contra hvf
      exact hnot fun hv' ↦ False.elim (hvf hv')
    have hw : w ∉ P := fun hmem ↦ hnot fun _ ↦ hmem
    obtain ⟨n, hn⟩ := h w hw
    refine ⟨n, fun hle ↦ ?_⟩
    have hex : ∃ ys, w.take n ++ω ys ∈ P := by
      simpa using hle hv
    obtain ⟨ys, hys⟩ := hex
    exact hn ys hys

/-- Quantitative liveness on the boolean lattice `Prop` coincides with `Cslib.ωLanguage.IsLiveness`
(`main.tex:484-490`). -/
theorem isLive_prop_iff_omegaLanguage_isLiveness (P : ωLanguage α) :
    IsLive (D := Prop) (fun w ↦ w ∈ P) ↔ P.IsLiveness := by
  rw [isLive_iff, ωLanguage.isLiveness_iff]
  constructor
  · intro h xs n
    by_cases hmem : xs ∈ P
    · exact ⟨xs.drop n, by rwa [ωSequence.append_take_drop]⟩
    · have hlt : (xs ∈ P) < True := by
        rw [lt_iff_le_and_ne]
        exact ⟨fun _ ↦ trivial, fun heq ↦ hmem (heq ▸ trivial)⟩
      obtain ⟨v, hnot, hv⟩ := h xs hlt
      have hv_true : v := by
        by_contra hvf
        exact hnot fun hv' ↦ False.elim (hvf hv')
      simpa using hv n hv_true
  · intro h w hlt
    have hw : w ∉ P := fun hmem ↦ by
      have heq : (w ∈ P) = True := propext ⟨fun _ ↦ trivial, fun _ ↦ hmem⟩
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    refine ⟨True, fun hle ↦ hw (hle trivial), fun n _ ↦ ?_⟩
    obtain ⟨ys, hys⟩ := h w n
    exact le_iSup (fun w' ↦ (w.take n ++ω w' ∈ P)) ys hys

end BooleanBridge

/-! ### Bounded value domain `[-∞, top] ⊆ EReal` for quantitative automata -/

section BoundedDomainSection

/-- The nontrivial complete lattice `[-∞, top] ⊆ EReal` used as the value domain of a quantitative
automaton with top value `top` (`main.tex:318-319, 495`). -/
@[ext]
structure BoundedDomain (top : ℝ) where
  /-- Underlying extended real value. -/
  val : EReal
  /-- Upper bound by `top`. -/
  le_top : val ≤ (top : EReal)

namespace BoundedDomain

variable {top : ℝ}

noncomputable instance : CompleteLattice (BoundedDomain top) where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  lt_iff_le_not_ge a b := lt_iff_le_not_ge (a := a.val) (b := b.val)
  le_antisymm _ _ h1 h2 := BoundedDomain.ext (le_antisymm h1 h2)
  sup a b := ⟨a.val ⊔ b.val, sup_le a.le_top b.le_top⟩
  le_sup_left a b := le_sup_left (a := a.val) (b := b.val)
  le_sup_right a b := le_sup_right (a := a.val) (b := b.val)
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf a b := ⟨a.val ⊓ b.val, inf_le_left.trans a.le_top⟩
  inf_le_left a b := inf_le_left (a := a.val) (b := b.val)
  inf_le_right a b := inf_le_right (a := a.val) (b := b.val)
  le_inf _ _ _ h1 h2 := le_inf h1 h2
  top := ⟨(top : EReal), le_rfl⟩
  le_top a := a.le_top
  bot := ⟨⊥, bot_le⟩
  bot_le a := bot_le (a := a.val)
  sSup s := ⟨sSup (BoundedDomain.val '' s), sSup_le (by rintro _ ⟨a, _, rfl⟩; exact a.le_top)⟩
  isLUB_sSup s := ⟨fun a ha ↦ le_sSup (s := BoundedDomain.val '' s) ⟨a, ha, rfl⟩,
    fun b hb ↦ sSup_le (a := b.val) (by rintro _ ⟨a, ha, rfl⟩; exact hb ha)⟩
  sInf s := ⟨sInf (BoundedDomain.val '' s) ⊓ (top : EReal), inf_le_right⟩
  isGLB_sInf s := ⟨fun a ha ↦
      inf_le_left.trans (sInf_le (s := BoundedDomain.val '' s) ⟨a, ha, rfl⟩),
    fun b hb ↦
      le_inf (le_sInf (a := b.val) (by rintro _ ⟨a, ha, rfl⟩; exact hb ha)) b.le_top⟩

instance : Nontrivial (BoundedDomain top) where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ by
    have hv : (⊥ : EReal) = (top : EReal) := congrArg BoundedDomain.val h
    exact EReal.bot_ne_coe top hv⟩

lemma le_iff {a b : BoundedDomain top} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

/-- Embedding a real `x ≤ top` into `BoundedDomain top`. -/
def ofReal (x : ℝ) (hx : x ≤ top) : BoundedDomain top :=
  ⟨(x : EReal), EReal.coe_le_coe_iff.mpr hx⟩

lemma ofReal_val (x : ℝ) (hx : x ≤ top) : (ofReal x hx).val = (x : EReal) := by
  simp [ofReal]

lemma ofReal_le_ofReal {x y : ℝ} (hx : x ≤ top) (hy : y ≤ top) :
    ofReal x hx ≤ ofReal y hy ↔ x ≤ y := by
  rw [le_iff, ofReal_val, ofReal_val, EReal.coe_le_coe_iff]

lemma top_val : (⊤ : BoundedDomain top).val = (top : EReal) := by
  rfl

lemma sSup_val (s : Set (BoundedDomain top)) :
    (sSup s).val = sSup (BoundedDomain.val '' s) := by
  rfl

lemma sInf_val (s : Set (BoundedDomain top)) :
    (sInf s).val = sInf (BoundedDomain.val '' s) ⊓ (top : EReal) := by
  rfl

lemma iSup_ofReal_val {ι : Type*} [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, f i ≤ top)
    (hbdd : BddAbove (Set.range f)) :
    (⨆ i, ofReal (f i) (hf i)).val = ((⨆ i, f i : ℝ) : EReal) := by
  have hiSup : (⨆ i, ofReal (f i) (hf i)).val =
      sSup (BoundedDomain.val '' Set.range fun i ↦ ofReal (f i) (hf i)) := sSup_val _
  apply le_antisymm
  · rw [hiSup]
    refine sSup_le ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [ofReal_val]
    exact EReal.coe_le_coe_iff.mpr (le_ciSup hbdd i)
  · have hle : ∀ i, (f i : EReal) ≤ (⨆ j, ofReal (f j) (hf j)).val := fun i ↦ by
      rw [hiSup]
      exact le_sSup ⟨ofReal (f i) (hf i), ⟨i, rfl⟩, ofReal_val _ _⟩
    have hbd_top : (⨆ j, ofReal (f j) (hf j)).val ≤ (top : EReal) :=
      (⨆ j, ofReal (f j) (hf j)).le_top
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hnotbot : (⨆ j, ofReal (f j) (hf j)).val ≠ ⊥ := by
      intro hbot
      have := hle i₀
      rw [hbot] at this
      exact (EReal.bot_lt_coe (f i₀)).not_ge this
    have hnot_top : (⨆ j, ofReal (f j) (hf j)).val ≠ ⊤ := by
      intro htop
      rw [htop] at hbd_top
      exact (EReal.coe_lt_top top).not_ge hbd_top
    set r : ℝ := (⨆ j, ofReal (f j) (hf j)).val.toReal
    have hr : (r : EReal) = (⨆ j, ofReal (f j) (hf j)).val :=
      EReal.coe_toReal hnot_top hnotbot
    rw [← hr, EReal.coe_le_coe_iff]
    refine ciSup_le fun i ↦ ?_
    exact EReal.coe_le_coe_iff.mp (hr.symm ▸ hle i)

lemma iInf_ofReal_val {ι : Type*} [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, f i ≤ top)
    (hbdd : BddBelow (Set.range f)) :
    (⨅ i, ofReal (f i) (hf i)).val = ((⨅ i, f i : ℝ) : EReal) := by
  have hiInf : (⨅ i, ofReal (f i) (hf i)).val =
      sInf (BoundedDomain.val '' Set.range fun i ↦ ofReal (f i) (hf i)) ⊓ (top : EReal) :=
    sInf_val _
  apply le_antisymm
  · have hge : ∀ i, (⨅ j, ofReal (f j) (hf j)).val ≤ (f i : EReal) := fun i ↦ by
      rw [hiInf]
      exact inf_le_left.trans (sInf_le ⟨ofReal (f i) (hf i), ⟨i, rfl⟩, ofReal_val _ _⟩)
    obtain ⟨L, hL⟩ := hbdd
    have hLle : (L : EReal) ≤ (⨅ j, ofReal (f j) (hf j)).val := by
      rw [hiInf]
      refine le_inf (le_sInf ?_) ?_
      · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        rw [ofReal_val]
        exact EReal.coe_le_coe_iff.mpr (hL ⟨i, rfl⟩)
      · obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact EReal.coe_le_coe_iff.mpr ((hL ⟨i₀, rfl⟩).trans (hf i₀))
    have hnotbot : (⨅ j, ofReal (f j) (hf j)).val ≠ ⊥ := by
      intro hbot
      rw [hbot] at hLle
      exact (EReal.bot_lt_coe L).not_ge hLle
    have hnot_top : (⨅ j, ofReal (f j) (hf j)).val ≠ ⊤ := by
      intro htop
      have hbd := (⨅ j, ofReal (f j) (hf j)).le_top
      rw [htop] at hbd
      exact (EReal.coe_lt_top top).not_ge hbd
    set r : ℝ := (⨅ j, ofReal (f j) (hf j)).val.toReal
    have hr : (r : EReal) = (⨅ j, ofReal (f j) (hf j)).val :=
      EReal.coe_toReal hnot_top hnotbot
    rw [← hr, EReal.coe_le_coe_iff]
    refine le_ciInf fun i ↦ ?_
    exact EReal.coe_le_coe_iff.mp (hr.symm ▸ hge i)
  · rw [hiInf]
    refine le_inf (le_sInf ?_) ?_
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [ofReal_val]
      exact EReal.coe_le_coe_iff.mpr (ciInf_le hbdd i)
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact EReal.coe_le_coe_iff.mpr ((ciInf_le hbdd i₀).trans (hf i₀))

end BoundedDomain

end BoundedDomainSection

/-! ### Automaton properties, safety closure, and `Inf` / `DSum` safety -/

namespace QuantAutomaton

variable {α Q : Type*}

/-- View a bounded quantitative automaton `A` as a quantitative property taking values in the
nontrivial complete lattice `BoundedDomain (A.topVal val)`. -/
noncomputable def toProp [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) :
    QuantProperty α (BoundedDomain (A.topVal val)) :=
  fun w ↦ BoundedDomain.ofReal (A.eval val w) (A.eval_le_topVal hb w)

lemma toProp_val [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) (w : ωSequence α) :
    (A.toProp hb w).val = (A.eval val w : EReal) := by
  simp [toProp, BoundedDomain.ofReal_val]

/-- Real-valued safety closure `SafetyCl(A)(w) = ⨅ n, ⨆ w', A(w.take n ++ω w')`. -/
noncomputable def realSafetyClosure (A : QuantAutomaton α Q) (val : ValFunc)
    (w : ωSequence α) : ℝ :=
  ⨅ n : ℕ, ⨆ w' : ωSequence α, A.eval val (w.take n ++ω w')

lemma realSafetyClosure_eq (A : QuantAutomaton α Q) (val : ValFunc) (w : ωSequence α) :
    A.realSafetyClosure val w = ⨅ n : ℕ, ⨆ w' : ωSequence α, A.eval val (w.take n ++ω w') := by
  simp [realSafetyClosure]

lemma safetyClosure_toProp_val [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) (w : ωSequence α) :
    (safetyClosure (A.toProp hb) w).val = (A.realSafetyClosure val w : EReal) := by
  have : Nonempty (ωSequence α) := ⟨ωSequence.const (Classical.arbitrary α)⟩
  rw [safetyClosure_apply, realSafetyClosure_eq]
  have hsup_bdd : ∀ n : ℕ,
      BddAbove (Set.range fun w' : ωSequence α ↦ A.eval val (w.take n ++ω w')) :=
    fun n ↦ ⟨A.topVal val, by rintro _ ⟨w', rfl⟩; exact A.eval_le_topVal hb _⟩
  have hsup_le : ∀ n : ℕ, (⨆ w' : ωSequence α, A.eval val (w.take n ++ω w')) ≤ A.topVal val :=
    fun n ↦ ciSup_le fun w' ↦ A.eval_le_topVal hb _
  have hinf_bdd :
      BddBelow (Set.range fun n : ℕ ↦ ⨆ w' : ωSequence α, A.eval val (w.take n ++ω w')) :=
    ⟨A.botVal val, by
      rintro _ ⟨n, rfl⟩
      exact (A.botVal_le_eval hb (w.take n ++ω w.drop n)).trans
        (le_ciSup (hsup_bdd n) (w.drop n))⟩
  have hinner : ∀ n : ℕ,
      (⨆ w' : ωSequence α, A.toProp hb (w.take n ++ω w')) =
        BoundedDomain.ofReal (⨆ w' : ωSequence α, A.eval val (w.take n ++ω w')) (hsup_le n) := by
    intro n
    apply BoundedDomain.ext
    rw [BoundedDomain.ofReal_val]
    exact BoundedDomain.iSup_ofReal_val (fun w' ↦ A.eval val (w.take n ++ω w'))
      (fun w' ↦ A.eval_le_topVal hb _) (hsup_bdd n)
  simp_rw [hinner]
  exact BoundedDomain.iInf_ofReal_val _ hsup_le hinf_bdd

/-- `A.toProp hb` is safe iff `A(w) = realSafetyClosure A val w` for every `w` (`main.tex:440`). -/
theorem isSafe_toProp_iff [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val) :
    IsSafe (A.toProp hb) ↔ ∀ w : ωSequence α, A.eval val w = A.realSafetyClosure val w := by
  rw [isSafe_iff_eq_safetyClosure]
  constructor
  · intro h w
    have hv := congrArg (fun f ↦ (f w).val) h
    rw [A.toProp_val hb w, safetyClosure_toProp_val A hb w] at hv
    exact EReal.coe_eq_coe_iff.mp hv
  · intro h
    funext w
    apply BoundedDomain.ext
    rw [A.toProp_val hb w, safetyClosure_toProp_val A hb w, ← h w]

/-- For any `sup`-closed automaton, liveness is equivalent to its safety closure mapping every word
to `topVal` (`main.tex:493, 495`). -/
theorem isLive_toProp_iff_of_isSupClosed [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val)
    (hsup : IsSupClosed (A.toProp hb)) :
    IsLive (A.toProp hb) ↔ ∀ w : ωSequence α, A.realSafetyClosure val w = A.topVal val := by
  rw [isLive_iff_safetyClosure_eq_top hsup]
  constructor
  · intro h w
    have hv := congrArg BoundedDomain.val (h w)
    rw [safetyClosure_toProp_val A hb w, BoundedDomain.top_val] at hv
    exact EReal.coe_eq_coe_iff.mp hv
  · intro h w
    apply BoundedDomain.ext
    rw [safetyClosure_toProp_val A hb w, BoundedDomain.top_val, h w]

/-- Any automaton whose values lie in `A.weights` (`Inf`, `Sup`, `LimInf`, `LimSup`) is
`sup`-closed (`main.tex:374`). -/
theorem isSupClosed_of_val_mem_weights [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {val : ValFunc} (hb : ValBounded val)
    (hmem : ∀ (w : ωSequence α) (ρ : A.Run w), ∃ x ∈ A.weights, val ρ.weights = (x : ℝ)) :
    IsSupClosed (A.toProp hb) := by
  classical
  rw [isSupClosed_iff]
  intro u
  obtain ⟨a⟩ := ‹Nonempty α›
  let T : Finset ℚ := A.weights.filter fun q ↦ ∃ w : ωSequence α, A.eval val (u ++ω w) = (q : ℝ)
  obtain ⟨_, x₀, hx₀W, _, hx₀eq⟩ :=
    A.eval_attained_of_val_mem_weights val hmem (u ++ω ωSequence.const a)
  have hTne : T.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀W, ωSequence.const a, hx₀eq⟩⟩
  let x : ℚ := T.max' hTne
  have hxT : x ∈ T := Finset.max'_mem T hTne
  obtain ⟨_, w, hweq⟩ := Finset.mem_filter.mp hxT
  refine ⟨w, le_antisymm (le_iSup (fun w' ↦ A.toProp hb (u ++ω w')) w) ?_⟩
  refine iSup_le fun w' ↦ ?_
  obtain ⟨_, y, hyW, _, hyeq⟩ := A.eval_attained_of_val_mem_weights val hmem (u ++ω w')
  rw [BoundedDomain.le_iff, A.toProp_val hb, A.toProp_val hb, hyeq, hweq, EReal.coe_le_coe_iff]
  exact Rat.cast_le.mpr (Finset.le_max' T y (Finset.mem_filter.mpr ⟨hyW, w', hyeq⟩))

/-! ### Self-contained König's lemma for finite quantitative automata -/

/-- If for every `n : ℕ` there exists a finite run of `A` along `w.take n` whose weights are all
`≥ c`, then there exists an infinite run of `A` along `w` whose weights are all `≥ c`. -/
theorem exists_run_ge_of_forall_finRun {A : QuantAutomaton α Q} (w : ωSequence α) (c : ℚ)
    (hfin : ∀ n : ℕ, ∃ (q : Q) (r : FinRun A A.init (w.take n) q), ∀ x ∈ r.weights, c ≤ x) :
    ∃ ρ : A.Run w, ∀ i : ℕ, c ≤ ρ.weights i := by
  classical
  let CanExt (k : ℕ) (q : Q) : Prop :=
    ∀ m : ℕ, ∃ (q' : Q) (r : FinRun A q (w.extract k (k + m)) q'), ∀ x ∈ r.weights, c ≤ x
  have h0 : CanExt 0 A.init := by
    intro m
    obtain ⟨q, r, hr⟩ := hfin m
    have heq : w.take m = w.extract 0 (0 + m) := by simp [ωSequence.extract_eq_take]
    exact ⟨q, r.cast rfl heq rfl, by simpa using hr⟩
  have hstep : ∀ k q, CanExt k q →
      ∃ p : ℚ × Q, p ∈ A.delta q (w k) ∧ c ≤ p.1 ∧ CanExt (k + 1) p.2 := by
    intro k q hkq
    by_contra hnone
    push Not at hnone
    have hfail : ∀ p ∈ A.delta q (w k), c ≤ p.1 →
        ∃ m : ℕ, ∀ (q' : Q) (r : FinRun A p.2 (w.extract (k + 1) (k + 1 + m)) q'),
          ∃ x ∈ r.weights, x < c := by
      intro p hp hc
      have hnot := hnone p hp hc
      simp only [CanExt] at hnot
      push Not at hnot
      exact hnot
    let bound : (ℚ × Q) → ℕ := fun p ↦
      if h : p ∈ A.delta q (w k) ∧ c ≤ p.1 then (hfail p h.1 h.2).choose else 0
    let M : ℕ := (A.delta q (w k)).sup bound
    obtain ⟨q', r, hr⟩ := hkq (M + 1)
    have hcons : w.extract k (k + (M + 1)) = w k :: w.extract (k + 1) (k + 1 + M) := by
      apply List.ext_getElem
      · simp [ωSequence.length_extract]
      · intro i hi₁ hi₂
        have hi_sub : i < k + (M + 1) - k := by rw [ωSequence.length_extract] at hi₁; exact hi₁
        rw [ωSequence.get_extract hi_sub]
        cases i with
        | zero => simp
        | succ j =>
          simp only [List.getElem_cons_succ]
          have hj_sub : j < k + 1 + M - (k + 1) := by
            simp only [List.length_cons, ωSequence.length_extract] at hi₂; omega
          rw [ωSequence.get_extract hj_sub]
          congr 1; omega
    let r' : FinRun A q (w k :: w.extract (k + 1) (k + 1 + M)) q' := r.cast rfl hcons rfl
    cases hr'_def : r' with
    | cons x hx rest =>
      have hcx : c ≤ x := by
        apply hr x
        have : x ∈ r'.weights := by rw [hr'_def]; simp
        simpa [r'] using this
      have hrest_ge : ∀ y ∈ rest.weights, c ≤ y := by
        intro y hy
        apply hr y
        have : y ∈ r'.weights := by rw [hr'_def]; simp [hy]
        simpa [r'] using this
      let m := (hfail (x, _) hx hcx).choose
      have hm_le : m ≤ M := by
        have hle := Finset.le_sup (f := bound) hx
        simpa [bound, hx, hcx, m] using hle
      have hsplit_eq : w.extract (k + 1) (k + 1 + M) =
          w.extract (k + 1) (k + 1 + m) ++ w.extract (k + 1 + m) (k + 1 + M) :=
        (ωSequence.append_extract_extract (by omega) (by omega)).symm
      obtain ⟨q₂, r₁, _, hw⟩ := (rest.cast rfl hsplit_eq rfl).exists_split_append
      obtain ⟨y, hy₁, hylt⟩ := (hfail (x, _) hx hcx).choose_spec q₂ r₁
      have hy_rest : y ∈ rest.weights := by
        have : y ∈ (rest.cast rfl hsplit_eq rfl).weights := by
          rw [hw, List.mem_append]; exact Or.inl hy₁
        simpa using this
      exact not_lt.mpr (hrest_ge y hy_rest) hylt
  let build : (n : ℕ) → { q : Q // CanExt n q } × ℚ :=
    Nat.rec (⟨A.init, h0⟩, c) fun n prev ↦
      let h := hstep n prev.1.1 prev.1.2
      (⟨h.choose.2, h.choose_spec.2.2⟩, h.choose.1)
  refine ⟨⟨fun n ↦ (build n).1.1, fun n ↦ (build (n + 1)).2, rfl, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · exact (hstep i (build i).1.1 (build i).1.2).choose_spec.1
  · exact (hstep i (build i).1.1 (build i).1.2).choose_spec.2.1

/-- Every `Inf` automaton defines a safety property (`main.tex:443`, Boker–Henzinger–Mazzocchi–Saraç
2023 Thm. 4.15). -/
theorem isSafe_valInf [Finite Q] [Finite α] [Nonempty α] (A : QuantAutomaton α Q) :
    IsSafe (A.toProp valBounded_valInf) := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  have : Nonempty (ωSequence α) := ⟨ωSequence.const (Classical.arbitrary α)⟩
  rw [isSafe_toProp_iff]
  intro w
  apply le_antisymm
  · rw [realSafetyClosure_eq]
    refine le_ciInf fun n ↦ ?_
    have hbdd : BddAbove (Set.range fun w' : ωSequence α ↦ A.eval valInf (w.take n ++ω w')) :=
      ⟨A.topVal valInf, by rintro _ ⟨w', rfl⟩; exact A.eval_le_topVal valBounded_valInf _⟩
    have hw : w = w.take n ++ω w.drop n := (ωSequence.append_take_drop n w).symm
    conv_lhs => rw [hw]
    exact le_ciSup hbdd (w.drop n)
  · obtain ⟨_, x, hxW, _, hweq⟩ :=
      A.eval_attained_of_val_mem_weights valInf A.valInf_run_mem_weights w
    by_contra hlt
    push Not at hlt
    have hgt : (x : ℝ) < A.realSafetyClosure valInf w := hweq ▸ hlt
    have hfin : ∀ n : ℕ, ∃ (q : Q) (r : FinRun A A.init (w.take n) q),
        ∀ y ∈ r.weights, x < y := by
      intro n
      have hsup_gt : (x : ℝ) < ⨆ w' : ωSequence α, A.eval valInf (w.take n ++ω w') := by
        rw [realSafetyClosure_eq] at hgt
        have hinf_bdd : BddBelow (Set.range fun m : ℕ ↦
            ⨆ w' : ωSequence α, A.eval valInf (w.take m ++ω w')) :=
          ⟨A.botVal valInf, by
            rintro _ ⟨m, rfl⟩
            have hbdd : BddAbove (Set.range fun w' ↦ A.eval valInf (w.take m ++ω w')) :=
              ⟨A.topVal valInf, by rintro _ ⟨w', rfl⟩; exact A.eval_le_topVal valBounded_valInf _⟩
            exact (A.botVal_le_eval valBounded_valInf (w.take m ++ω w.drop m)).trans
              (le_ciSup hbdd (w.drop m))⟩
        exact lt_of_lt_of_le hgt (ciInf_le hinf_bdd n)
      have hex_w : ∃ w' : ωSequence α, (x : ℝ) < A.eval valInf (w.take n ++ω w') := by
        by_contra hall
        push Not at hall
        exact not_le.mpr hsup_gt (ciSup_le hall)
      obtain ⟨w', hw'⟩ := hex_w
      obtain ⟨ρ, y, _, hρeq, hyeq⟩ :=
        A.eval_attained_of_val_mem_weights valInf A.valInf_run_mem_weights (w.take n ++ω w')
      have hxy : x < y := Rat.cast_lt.mp (hyeq ▸ hw')
      have hge_y : ∀ i, y ≤ ρ.weights i := fun i ↦
        Rat.cast_le.mp ((le_valInf_iff_of_finite_range (A.run_weights_mem ρ) (y : ℝ)).mp
          (by rw [hρeq]) i)
      obtain ⟨r, hr⟩ := ρ.exists_extractFinRun 0 n
      have htake : (w.take n ++ω w').extract 0 (0 + n) = w.take n := by
        rw [Nat.zero_add, ωSequence.extract_eq_take,
          ωSequence.take_append_of_le_length (h := by simp), List.take_of_length_le (by simp)]
      refine ⟨ρ.states (0 + n), r.cast ρ.start htake rfl, fun z hz ↦ ?_⟩
      rw [FinRun.weights_cast, hr, List.mem_ofFn] at hz
      obtain ⟨i, rfl⟩ := hz
      exact lt_of_lt_of_le hxy (hge_y _)
    let S : Finset ℚ := A.weights.filter (x < ·)
    have hSne : S.Nonempty := by
      obtain ⟨_, r, hr⟩ := hfin 1
      have hlen : r.weights.length = 1 := by simp [r.length_weights]
      have hne : r.weights ≠ [] := by intro h; simp [h] at hlen
      obtain ⟨y, ys, hys⟩ := List.exists_cons_of_ne_nil hne
      have hy_gt : x < y := hr y (by rw [hys]; simp)
      have hy_mem : y ∈ A.weights := by
        have hstep := r.step_at (i := 0) (by simp)
        have hget : r.weights[0]'(by rw [r.length_weights]; simp) = y := by simp [hys]
        rw [hget] at hstep
        exact A.mem_weights_of_mem_delta hstep
      exact ⟨y, Finset.mem_filter.mpr ⟨hy_mem, hy_gt⟩⟩
    let c : ℚ := S.min' hSne
    have hc_gt : x < c := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hfin_c : ∀ n : ℕ, ∃ (q : Q) (r : FinRun A A.init (w.take n) q),
        ∀ y ∈ r.weights, c ≤ y := by
      intro n
      obtain ⟨q, r, hr⟩ := hfin n
      refine ⟨q, r, fun y hy ↦ ?_⟩
      have hy_mem : y ∈ A.weights := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
        have hi' : i < (w.take n).length := by rwa [r.length_weights] at hi
        exact A.mem_weights_of_mem_delta (r.step_at hi')
      exact Finset.min'_le S y (Finset.mem_filter.mpr ⟨hy_mem, hr y hy⟩)
    obtain ⟨ρ, hρ⟩ := exists_run_ge_of_forall_finRun w c hfin_c
    have hle_eval : (c : ℝ) ≤ A.eval valInf w :=
      le_trans ((le_valInf_iff_of_finite_range (A.run_weights_mem ρ) (c : ℝ)).mpr
        fun i ↦ Rat.cast_le.mpr (hρ i)) (A.le_eval_of_run valBounded_valInf ρ)
    rw [hweq] at hle_eval
    exact not_lt.mpr (Rat.cast_le.mp hle_eval) hc_gt

/-! ### Discounted-sum (`DSum_λ`) continuity, safety, and `sup`-closedness -/

lemma eval_valDSum_prefix_diff_le [Fintype Q] [Fintype α] [Nonempty α]
    (A : QuantAutomaton α Q) {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1)
    {w₁ w₂ : ωSequence α} (N : ℕ) (hpre : ∀ i < N, w₁ i = w₂ i) :
    |A.eval (valDSum lam) w₁ - A.eval (valDSum lam) w₂| ≤
      ((lam : ℝ) ^ N / (1 - (lam : ℝ))) * ((A.maxWeight : ℝ) - (A.minWeight : ℝ)) := by
  have hb := valBounded_valDSum h0 h1
  have honeside : ∀ (u₁ u₂ : ωSequence α), (∀ i < N, u₁ i = u₂ i) →
      A.eval (valDSum lam) u₁ ≤ A.eval (valDSum lam) u₂ +
        ((lam : ℝ) ^ N / (1 - (lam : ℝ))) * ((A.maxWeight : ℝ) - (A.minWeight : ℝ)) := by
    intro u₁ u₂ hu
    refine A.eval_le_of_forall_run fun ρ₁ ↦ ?_
    obtain ⟨r, hr⟩ := ρ₁.exists_extractFinRun 0 N
    have hex_eq : u₁.extract 0 (0 + N) = u₂.take N := by
      rw [Nat.zero_add, ωSequence.extract_eq_take]
      apply List.ext_getElem
      · simp
      · intro i hi₁ _
        rw [ωSequence.take_get, ωSequence.take_get]
        exact hu i (by simpa using hi₁)
    obtain ⟨ρ_tail⟩ := (A.fromState (ρ₁.states (0 + N))).run_nonempty (u₂.drop N)
    let r' : FinRun A A.init (u₂.take N) (ρ₁.states (0 + N)) := r.cast ρ₁.start hex_eq rfl
    let ρ₂_raw : A.Run (u₂.take N ++ω u₂.drop N) := r'.prependRun ρ_tail
    have hu₂_eq : u₂.take N ++ω u₂.drop N = u₂ := ωSequence.append_take_drop N u₂
    let ρ₂ : A.Run u₂ := hu₂_eq ▸ ρ₂_raw
    have hρ₂_pre : ∀ i < N, ρ₁.weights i = ρ₂.weights i := by
      intro i hi
      have hw_cast : ∀ {w' : ωSequence α} (hw : u₂.take N ++ω u₂.drop N = w')
          (ρ : A.Run (u₂.take N ++ω u₂.drop N)), (hw ▸ ρ).weights i = ρ.weights i := by
        rintro _ rfl _; rfl
      rw [hw_cast hu₂_eq ρ₂_raw]
      rw [FinRun.prependRun_weights_lt r' ρ_tail (by simpa using hi)]
      have hget : r'.weights[i]'(by rw [r'.length_weights]; simpa using hi) =
          (List.ofFn (fun j : Fin N ↦ ρ₁.weights (0 + j)))[i]'(by simp [hi]) := by
        simp only [r', FinRun.weights_cast, hr]
      rw [hget, List.getElem_ofFn, Nat.zero_add]
    have hdiff := valDSum_prefix_diff_le h0 h1 (A.run_seqBounded ρ₁) (A.run_seqBounded ρ₂) N hρ₂_pre
    have hle : valDSum lam ρ₁.weights ≤ valDSum lam ρ₂.weights +
        ((lam : ℝ) ^ N / (1 - (lam : ℝ))) * ((A.maxWeight : ℝ) - (A.minWeight : ℝ)) := by
      linarith [(le_abs_self _).trans hdiff]
    linarith [A.le_eval_of_run hb ρ₂]
  rw [abs_le]
  have h12 := honeside w₁ w₂ hpre
  have h21 := honeside w₂ w₁ (fun i hi ↦ (hpre i hi).symm)
  constructor <;> linarith

/-- Every `DSum_λ` automaton defines a safety property (`main.tex:443`,
Boker–Henzinger–Mazzocchi–Saraç 2023 Thm. 4.15). -/
theorem isSafe_valDSum [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1) :
    IsSafe (A.toProp (valBounded_valDSum h0 h1)) := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  have : Nonempty (ωSequence α) := ⟨ωSequence.const (Classical.arbitrary α)⟩
  have hb := valBounded_valDSum h0 h1
  rw [isSafe_toProp_iff]
  intro w
  apply le_antisymm
  · rw [realSafetyClosure_eq]
    refine le_ciInf fun n ↦ ?_
    have hbdd : BddAbove (Set.range fun w' ↦ A.eval (valDSum lam) (w.take n ++ω w')) :=
      ⟨A.topVal (valDSum lam), by rintro _ ⟨w', rfl⟩; exact A.eval_le_topVal hb _⟩
    have hw : w = w.take n ++ω w.drop n := (ωSequence.append_take_drop n w).symm
    conv_lhs => rw [hw]
    exact le_ciSup hbdd (w.drop n)
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hlam0 : (0 : ℝ) ≤ (lam : ℝ) := Rat.cast_nonneg.mpr h0.le
    have hlam1 : (lam : ℝ) < 1 := by exact_mod_cast h1
    have htend : Tendsto (fun N : ℕ ↦ ((lam : ℝ) ^ N / (1 - (lam : ℝ))) *
        ((A.maxWeight : ℝ) - (A.minWeight : ℝ))) atTop (nhds 0) := by
      have hrew : (fun N : ℕ ↦ ((lam : ℝ) ^ N / (1 - (lam : ℝ))) *
          ((A.maxWeight : ℝ) - (A.minWeight : ℝ))) =
          fun N : ℕ ↦ (lam : ℝ) ^ N *
            (((A.maxWeight : ℝ) - (A.minWeight : ℝ)) / (1 - (lam : ℝ))) := by
        ext N; ring
      rw [hrew]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).mul_const _
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
    have hN0 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      apply mul_nonneg (div_nonneg (pow_nonneg hlam0 N) (by linarith))
      have := Rat.cast_le (K := ℝ).mpr A.minWeight_le_maxWeight; linarith)] at hN0
    rw [realSafetyClosure_eq]
    have hinf_bdd : BddBelow (Set.range fun m : ℕ ↦
        ⨆ w' : ωSequence α, A.eval (valDSum lam) (w.take m ++ω w')) :=
      ⟨A.botVal (valDSum lam), by
        rintro _ ⟨m, rfl⟩
        have hbdd : BddAbove (Set.range fun w' ↦ A.eval (valDSum lam) (w.take m ++ω w')) :=
          ⟨A.topVal (valDSum lam), by rintro _ ⟨w', rfl⟩; exact A.eval_le_topVal hb _⟩
        exact (A.botVal_le_eval hb (w.take m ++ω w.drop m)).trans (le_ciSup hbdd (w.drop m))⟩
    refine (ciInf_le hinf_bdd N).trans (ciSup_le fun w' ↦ ?_)
    have hpre : ∀ i < N, (w.take N ++ω w') i = w i := fun i hi ↦ by
      rw [ωSequence.get_append_left (h := by simpa using hi), ωSequence.take_get]
    have hdiff := A.eval_valDSum_prefix_diff_le h0 h1 N hpre
    linarith [(le_abs_self _).trans hdiff]

/-- Continuity of `A.eval (valDSum lam)` in the cylinder topology on `ωSequence α`. -/
lemma continuous_eval_valDSum [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1) :
    Continuous (A.eval (valDSum lam)) := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite α
  rw [Metric.continuous_iff']
  intro w ε hε
  have hlam0 : (0 : ℝ) ≤ (lam : ℝ) := Rat.cast_nonneg.mpr h0.le
  have hlam1 : (lam : ℝ) < 1 := by exact_mod_cast h1
  have htend : Tendsto (fun N : ℕ ↦ ((lam : ℝ) ^ N / (1 - (lam : ℝ))) *
      ((A.maxWeight : ℝ) - (A.minWeight : ℝ))) atTop (nhds 0) := by
    have hrew : (fun N : ℕ ↦ ((lam : ℝ) ^ N / (1 - (lam : ℝ))) *
        ((A.maxWeight : ℝ) - (A.minWeight : ℝ))) =
        fun N : ℕ ↦ (lam : ℝ) ^ N *
          (((A.maxWeight : ℝ) - (A.minWeight : ℝ)) / (1 - (lam : ℝ))) := by
      ext N; ring
    rw [hrew]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hlam0 hlam1).mul_const _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hN0 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
    apply mul_nonneg (div_nonneg (pow_nonneg hlam0 N) (by linarith))
    have := Rat.cast_le (K := ℝ).mpr A.minWeight_le_maxWeight; linarith)] at hN0
  have hcyl_nhds : w.cylinder N ∈ nhds w :=
    (ωSequence.isOpen_cylinder w N).mem_nhds (by rw [ωSequence.cylinder_def]; intro k _; rfl)
  refine Filter.mem_of_superset hcyl_nhds fun w' hw' ↦ ?_
  rw [ωSequence.cylinder_def] at hw'
  change dist (A.eval (valDSum lam) w') (A.eval (valDSum lam) w) < ε
  rw [Real.dist_eq]
  exact (A.eval_valDSum_prefix_diff_le h0 h1 N hw').trans_lt hN0

/-- Every `DSum_λ` automaton is `sup`-closed (`main.tex:374`, via Cantor-space compactness of
`ωSequence α`). -/
theorem isSupClosed_valDSum [Finite Q] [Finite α] [Nonempty α]
    (A : QuantAutomaton α Q) {lam : ℚ} (h0 : 0 < lam) (h1 : lam < 1) :
    IsSupClosed (A.toProp (valBounded_valDSum h0 h1)) := by
  have hb := valBounded_valDSum h0 h1
  have hcompact : CompactSpace (ωSequence α) := by
    have : Finite (WithDiscreteTopology α) :=
      Finite.of_equiv α
        ⟨WithTopology.toTopology ⊥, WithTopology.ofTopology, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact ωSequence.homeomorph.isClosedEmbedding.compactSpace
  rw [isSupClosed_iff]
  intro u
  have hcont_app : Continuous (fun w' : ωSequence α ↦ u ++ω w') := by
    rw [ωSequence.homeomorph.isInducing.continuous_iff]
    refine continuous_pi fun i ↦ ?_
    change Continuous fun x : ωSequence α ↦ ωSequence.homeomorph (u ++ω x) i
    by_cases hi : i < u.length
    · have hconst : (fun x : ωSequence α ↦ ωSequence.homeomorph (u ++ω x) i) =
          fun _ ↦ WithTopology.toTopology ⊥ (u[i]'hi) := by
        ext x
        simp [ωSequence.homeomorph_apply, ωSequence.get_append_left (h := hi)]
      rw [hconst]
      exact continuous_const
    · push Not at hi
      have hproj : (fun x : ωSequence α ↦ ωSequence.homeomorph (u ++ω x) i) =
          fun x ↦ ωSequence.homeomorph x (i - u.length) := by
        ext x
        simp [ωSequence.homeomorph_apply, ωSequence.get_append_right' hi]
      rw [hproj]
      exact (continuous_apply (i - u.length)).comp ωSequence.homeomorph.continuous
  have hcont : Continuous (fun w' : ωSequence α ↦ A.eval (valDSum lam) (u ++ω w')) :=
    (A.continuous_eval_valDSum h0 h1).comp hcont_app
  obtain ⟨a⟩ := ‹Nonempty α›
  have hne : (Set.univ : Set (ωSequence α)).Nonempty := ⟨ωSequence.const a, Set.mem_univ _⟩
  obtain ⟨w, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne hcont.continuousOn
  refine ⟨w, le_antisymm (le_iSup (fun w' ↦ A.toProp hb (u ++ω w')) w) ?_⟩
  refine iSup_le fun w' ↦ ?_
  rw [BoundedDomain.le_iff, A.toProp_val hb, A.toProp_val hb, EReal.coe_le_coe_iff]
  exact hmax (Set.mem_univ w')

end QuantAutomaton

end Papers.arxiv_2409_03569
