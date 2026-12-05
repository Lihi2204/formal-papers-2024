module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura P. Gamboa Guzman, Kristin Y. Rozier,
   "Stalnaker's Epistemic Logic in Isabelle/HOL", arXiv:2404.14919,
   https://arxiv.org/abs/2404.14919v1, DOI: https://doi.org/10.4204/EPTCS.402.4. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14919.CanonicalUtility
import Mathlib.Data.Set.Countable

/-!
# Soundness, Correspondence, Canonical Confluence, and Completeness of S4.2

This module formalizes under standard Lean axioms the semantics, frame correspondence,
canonical model confluence, downward Löwenheim–Skolem reduction, completeness of $\mathrm{K} + .2$
and $\mathrm{S4.2}$, completeness of Stalnaker's combined knowledge-and-belief system, and the
strict modal hierarchy $\mathrm{S4} \subsetneq \mathrm{S4.2} \subsetneq \mathrm{S5}$ from
Gamboa Guzman and Rozier, *Stalnaker's Epistemic Logic in Isabelle/HOL* (`arXiv:2404.14919`):

- Soundness of axiom schema $.2$ on weakly directed subcarrier Kripke models
  (`satisfies_ax2_of_isWeaklyDirected`, `soundness_ax2_kripkeModel`), soundness of `SystemK2`
  (`SystemK2.sound`, `SystemK2.sound_kripkeModel`), and exact first-order frame correspondence
  between weak directedness and validity of $.2$ (`isWeaklyDirectedFrame_iff_validOnFrame_ax2_var`,
  `isWeaklyDirectedFrame_iff_forall_validOnFrame_ax2`).
- Canonical weak directedness (`ax2_weakly_directed`, `isWeaklyDirectedFrame_canonicalFrame`,
  `isWeaklyDirected_canonicalKripkeModel`) proved via Stalnaker's consistency-of-union argument
  for arbitrary agent and propositional variable types, yielding canonical weakly directed preorders
  for `AxS42` (`isWeaklyDirectedPreorder_canonicalFrame`,
  `isWeaklyDirectedPreorder_canonicalKripkeModel`).
- Countable downward Löwenheim–Skolem submodel construction (`exists_countable_submodel_of_ax2`,
  `exists_countable_kripkeModel_of_ax2`) for countable languages `[Countable I] [Countable Var]`,
  closing a canonical world simultaneously under modal existence witnesses and confluence witnesses.
- Strong completeness, weak completeness, and soundness–completeness equivalences for `SystemK2`
  and `SystemS42` over general `SetRel` frames, countable `SetRel` frames, subcarrier
  `KripkeModel`s, countable `KripkeModel`s, and `ℕ`-agent structures (`ValidS42Nat`,
  `validS42Nat_iff_systemS42`, `validS42_implies_satisfies`), together with completeness for
  Stalnaker's combined knowledge-and-belief system (`validS42Frames_iff_stalnakerDerives`,
  `validCountableS42Frames_iff_stalnakerDerives`).
- Non-vacuity and strict separation $\mathrm{S4} \subsetneq \mathrm{S4.2} \subsetneq
  \mathrm{S5}$ (`systemS4_ssubset_systemS42`, `systemS42_ssubset_systemS5`, `not_systemS42_bot`)
  witnessed by explicit finite preorders (`vFrame3`, `diamondFrame4`, `directedFrame2`).

## Main declarations

- `satisfies_ax2_of_isWeaklyDirected`, `soundness_ax2_kripkeModel`, `SystemK2.sound`,
  `isWeaklyDirectedFrame_iff_validOnFrame_ax2_var`,
  `isWeaklyDirectedFrame_iff_forall_validOnFrame_ax2`.
- `ax2_weakly_directed`, `isWeaklyDirectedFrame_canonicalFrame`,
  `isWeaklyDirected_canonicalKripkeModel`, `isWeaklyDirectedPreorder_canonicalFrame`,
  `isWeaklyDirectedPreorder_canonicalKripkeModel`.
- `exists_countable_submodel_of_ax2`, `exists_countable_kripkeModel_of_ax2`.
- `imply_completeness_systemK2`, `imply_completeness_systemK2_countable`,
  `imply_completeness_systemK2_kripkeModels`, `validWeaklyDirectedFrames_iff_systemK2`.
- `imply_completeness_systemS42`, `completeness_systemS42`,
  `imply_completeness_systemS42_countable`, `completeness_systemS42_countable`,
  `imply_completeness_systemS42_kripkeModels`, `completeness_systemS42_kripkeModels`,
  `validS42Frames_iff_systemS42`, `validCountableS42Frames_iff_systemS42`,
  `validS42KripkeModels_iff_systemS42`, `ValidS42Nat`, `validS42Nat_iff_systemS42`,
  `validS42_implies_satisfies`, `validS42Frames_iff_stalnakerDerives`,
  `validCountableS42Frames_iff_stalnakerDerives`.
- `vFrame3`, `diamondFrame4`, `directedFrame2`, `SystemS4.to_systemS42`, `ax2_in_systemS5`,
  `SystemS42.to_systemS5`, `exists_systemS42_not_systemS4`, `exists_systemS5_not_systemS42`,
  `systemS4_ssubset_systemS42`, `systemS42_ssubset_systemS5`, `not_systemS42_bot`,
  `exists_nontrivial_nonEuclidean_weaklyDirectedPreorder`.

## Source correspondence

- `document.tex` (§1, line 163): `SystemS4.to_systemS42`,
  `SystemS42.to_systemS5`, `systemS4_ssubset_systemS42`, `systemS42_ssubset_systemS5`.
- `document.tex` (§2.1, lines 226–233):
  `validS42Frames_iff_stalnakerDerives`, `validCountableS42Frames_iff_stalnakerDerives`.
- `document.tex` (§3.2 `\label{sec_Ax2}`, lines 473–511;
  `\label{fig:dependency}`):
  `satisfies_ax2_of_isWeaklyDirected`, `soundness_ax2_kripkeModel`, `SystemK2.sound`,
  `isWeaklyDirectedFrame_iff_validOnFrame_ax2_var`,
  `isWeaklyDirectedFrame_iff_forall_validOnFrame_ax2`, `ax2_weakly_directed`,
  `isWeaklyDirectedFrame_canonicalFrame`, `isWeaklyDirected_canonicalKripkeModel`,
  `imply_completeness_systemK2`, `imply_completeness_systemK2_countable`,
  `imply_completeness_systemK2_kripkeModels`, `validWeaklyDirectedFrames_iff_systemK2`.
- `document.tex` (§3.3, lines 515–547; `\label{fig:dependency}`,
  `\SnippetPart{0}{3}{lemma:imply-completeness-S4-2}`, `\SnippetPart{0}{2}{lemma:completenessS42}`,
  `\SnippetPart{0}{0}{theorem:mainS42}`): `imply_completeness_systemS42`, `completeness_systemS42`,
  `imply_completeness_systemS42_countable`, `completeness_systemS42_countable`,
  `imply_completeness_systemS42_kripkeModels`, `completeness_systemS42_kripkeModels`,
  `validS42Frames_iff_systemS42`, `validCountableS42Frames_iff_systemS42`,
  `validS42KripkeModels_iff_systemS42`, `ValidS42Nat`, `validS42Nat_iff_systemS42`,
  `validS42_implies_satisfies`.

## Formalization Notes

None in the material formalized in this module (§1, §2.1, §3.2, and §3.3 of `arXiv:2404.14919`).
Note that canonical weak directedness and completeness over arbitrary-cardinality frames hold here
without the Isabelle formalization's countability assumption on agent labels `I`, while the
countable-model statements explicitly formalize the downward Löwenheim–Skolem submodel reduction
for countable `I` and `Var`.
-/

@[expose] public section

namespace Papers.arxiv_2404_14919

universe u v w

/-! ### 1. Soundness and Exact Frame Correspondence for Axiom `.2` -/

section Axiom2SoundnessAndCorrespondence

variable {I : Type u} {Var : Type v} {W : Type w}

/-- Every instance of convergence axiom $.2$ ($L_i K_i \varphi \to K_i L_i \varphi$) holds at
every active world of a weakly directed subcarrier `KripkeModel`. -/
theorem satisfies_ax2_of_isWeaklyDirected {M : KripkeModel I Var W} (hM : M.IsWeaklyDirected)
    {w : W} (hw : w ∈ M.worlds) (i : I) (φ : Formula I Var) :
    M.Satisfies w ((Formula.dualKnow i (.know i φ)).imp (.know i (.dualKnow i φ))) := by
  intro hL t ⟨ht, hwt⟩
  obtain ⟨r, ⟨hr, hwr⟩, hKr⟩ := KripkeModel.satisfies_dualKnow.mp hL
  obtain ⟨u, hu, hru, htu⟩ := hM i w hw t ht r hr hwr hwt
  exact KripkeModel.satisfies_dualKnow.mpr ⟨u, ⟨hu, htu⟩, hKr u ⟨hu, hru⟩⟩

/-- Soundness of the schema `Ax2` on weakly directed subcarrier `KripkeModel`s. -/
theorem soundness_ax2_kripkeModel {M : KripkeModel I Var W} (hM : M.IsWeaklyDirected)
    {χ : Formula I Var} (hχ : χ ∈ Ax2) {w : W} (hw : w ∈ M.worlds) : M.Satisfies w χ := by
  rcases hχ with ⟨i, φ, rfl⟩
  exact satisfies_ax2_of_isWeaklyDirected hM hw i φ

/-- Soundness of `SystemK2` on all weakly directed multi-agent `SetRel` frames. -/
theorem SystemK2.sound {φ : Formula I Var} (h : SystemK2 φ) {R : I → SetRel W W}
    (hR : IsWeaklyDirectedFrame R) : φ.ValidOnFrame R :=
  h.sound_validOnFrame fun _ hχ ↦ validOnFrame_ax2_of_isWeaklyDirectedFrame hR hχ

/-- Soundness of `SystemK2` on all weakly directed subcarrier `KripkeModel`s. -/
theorem SystemK2.sound_kripkeModel {φ : Formula I Var} (h : SystemK2 φ)
    {M : KripkeModel I Var W} (hM : M.IsWeaklyDirected) {w : W} (hw : w ∈ M.worlds) :
    M.Satisfies w φ := by
  rw [← M.satisfies_toFrame_iff ⟨w, hw⟩ φ]
  exact h.sound (M.isWeaklyDirectedFrame_toFrame_iff.mpr hM) M.toVal ⟨w, hw⟩

/-- Exact first-order frame correspondence for axiom $.2$ at a propositional variable `x`: a
multi-agent frame `R` is weakly directed if and only if every agent's instance of $.2$ on `var x`
is valid on `R`. -/
theorem isWeaklyDirectedFrame_iff_validOnFrame_ax2_var {R : I → SetRel W W} (x : Var) :
    IsWeaklyDirectedFrame R ↔
      ∀ i : I,
        ((Formula.know i (Formula.know i (Formula.var x)).neg).neg.imp
          (.know i (Formula.know i (Formula.var x).neg).neg)).ValidOnFrame R := by
  refine ⟨fun hR i ↦ validOnFrame_ax2_of_isWeaklyDirectedFrame hR ⟨i, .var x, rfl⟩,
    fun h i s r t hsr hst ↦ ?_⟩
  let π : Var → Set W := fun _ ↦ {u | (r, u) ∈ R i}
  have hs := h i π s
  simp only [Formula.satisfies_imp, Formula.satisfies_neg, Formula.satisfies_know,
    Formula.satisfies_var] at hs
  push Not at hs
  obtain ⟨u, htu, hru⟩ := hs ⟨r, hsr, fun _ hru' ↦ hru'⟩ t hst
  exact ⟨u, hru, htu⟩

/-- Schematic frame correspondence for axiom $.2$ when `Var` is nonempty: a multi-agent frame `R`
is weakly directed if and only if `R` validates every formula in `Ax2`. -/
theorem isWeaklyDirectedFrame_iff_forall_validOnFrame_ax2 [Nonempty Var]
    {R : I → SetRel W W} :
    IsWeaklyDirectedFrame R ↔ ∀ χ : Formula I Var, χ ∈ Ax2 → χ.ValidOnFrame R := by
  refine ⟨fun hR _ hχ ↦ validOnFrame_ax2_of_isWeaklyDirectedFrame hR hχ, fun h ↦ ?_⟩
  obtain ⟨x⟩ := ‹Nonempty Var›
  exact (isWeaklyDirectedFrame_iff_validOnFrame_ax2_var x).mpr fun i ↦ h _ ⟨i, .var x, rfl⟩

end Axiom2SoundnessAndCorrespondence

/-! ### 2. Canonical Weak Directedness from Axiom `.2` -/

section CanonicalWeakDirectedness

variable {I : Type u} {Var : Type v}

/-- Canonical weak directedness from `Ax2`: whenever `Ax2 ⊆ A` and `(V, U), (V, W) ∈
canonicalFrame A i`, there exists a maximal `A`-consistent set `X` accessible from both `U` and
`W`, with no countability restriction on `I` or `Var`. -/
theorem ax2_weakly_directed {A : Set (Formula I Var)} (h2 : Ax2 ⊆ A)
    {i : I} {V U W : MCS A}
    (hVU : (V, U) ∈ canonicalFrame A i) (hVW : (V, W) ∈ canonicalFrame A i) :
    ∃ X : MCS A, (U, X) ∈ canonicalFrame A i ∧ (W, X) ∈ canonicalFrame A i := by
  classical
  by_cases hcons : IsConsistent A (known U.1 i ∪ known W.1 i)
  · obtain ⟨Δ, hsub, hΔ⟩ := exists_isMCS_superset hcons
    obtain ⟨hUsub, hWsub⟩ := Set.union_subset_iff.mp hsub
    exact ⟨⟨Δ, hΔ⟩, hUsub, hWsub⟩
  · exfalso
    rw [isConsistent_iff] at hcons
    push Not at hcons
    obtain ⟨ps, hps, hd⟩ := hcons
    let us : List (Formula I Var) := ps.filter (fun ψ ↦ decide (ψ ∈ known U.1 i))
    let ws : List (Formula I Var) := ps.filter (fun ψ ↦ decide (ψ ∈ known W.1 i))
    have hus : ∀ ψ ∈ us, ψ ∈ known U.1 i := fun ψ hψ ↦
      of_decide_eq_true (List.mem_filter.mp hψ).2
    have hws : ∀ ψ ∈ ws, ψ ∈ known W.1 i := fun ψ hψ ↦
      of_decide_eq_true (List.mem_filter.mp hψ).2
    let α : Formula I Var := Formula.conjunct us
    let β : Formula I Var := Formula.conjunct ws
    have hbot : Derives A ((α.and β).imp .bot) := by
      refine .mp hd (.taut fun v g ↦ ?_)
      rw [Formula.propEval_imp_eq_true_iff, Formula.propEval_imp_eq_true_iff,
        Formula.propEval_imply_eq_true_iff]
      dsimp only [α, β]
      simp only [Formula.propEval_and, Formula.propEval_conjunct_eq_true_iff, Bool.and_eq_true]
      intro himp ⟨hα, hβ⟩
      refine himp fun ψ hψ ↦ ?_
      rcases hps ψ hψ with hU | hW
      · exact hα ψ (List.mem_filter.mpr ⟨hψ, decide_eq_true hU⟩)
      · exact hβ ψ (List.mem_filter.mpr ⟨hψ, decide_eq_true hW⟩)
    have hneg_ba : Derives A (β.and α).neg := by
      refine .mp hbot (.taut fun v g ↦ ?_)
      simp only [Formula.propEval_imp, Formula.propEval_neg, Formula.propEval_and,
        Formula.propEval_bot, Bool.or_false]
      cases α.propEval v g <;> cases β.propEval v g <;> rfl
    have hKaU : Formula.know i α ∈ U.1 := by
      have hmap : Formula.conjunct (us.map (Formula.know i)) ∈ U.1 := by
        refine U.2.conjunct_mem fun χ hχ ↦ ?_
        obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hχ
        exact hus ψ hψ
      exact U.2.mp_mem hmap (U.2.mem_of_derives (Derives.conjunct_map_know i us))
    have hKbW : Formula.know i β ∈ W.1 := by
      have hmap : Formula.conjunct (ws.map (Formula.know i)) ∈ W.1 := by
        refine W.2.conjunct_mem fun χ hχ ↦ ?_
        obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hχ
        exact hws ψ hψ
      exact W.2.mp_mem hmap (W.2.mem_of_derives (Derives.conjunct_map_know i ws))
    have hLKaV : Formula.dualKnow i (.know i α) ∈ V.1 := reach_dualK hVU hKaU
    have hLKbV : Formula.dualKnow i (.know i β) ∈ V.1 := reach_dualK hVW hKbW
    have hAx2 : (Formula.dualKnow i (.know i α)).imp (.know i (.dualKnow i α)) ∈ V.1 :=
      V.2.ax_mem (h2 ⟨i, α, rfl⟩)
    have hKLaV : Formula.know i (.dualKnow i α) ∈ V.1 := V.2.mp_mem hLKaV hAx2
    have hconjV : (Formula.know i (.dualKnow i α)).and (.dualKnow i (.know i β)) ∈ V.1 :=
      V.2.and_mem hKLaV hLKbV
    have hLZV : Formula.dualKnow i ((Formula.dualKnow i α).and (.know i β)) ∈ V.1 :=
      V.2.mp_mem hconjV
        (V.2.mem_of_derives (Derives.know_and_dualKnow i (.dualKnow i α) (.know i β)))
    obtain ⟨Z, -, hconjZ⟩ := dual_reach hLZV
    obtain ⟨hLaZ, hKbZ⟩ := Z.2.and_mem_iff.mp hconjZ
    have hLbaZ : Formula.dualKnow i (β.and α) ∈ Z.1 :=
      Z.2.mp_mem (Z.2.and_mem hKbZ hLaZ)
        (Z.2.mem_of_derives (Derives.know_and_dualKnow i β α))
    have hKnegZ : Formula.know i (β.and α).neg ∈ Z.1 :=
      Z.2.mem_of_derives (.nec i hneg_ba)
    exact (Z.2.dualKnow_mem_iff.mp hLbaZ) hKnegZ

/-- Canonical weak directedness of `canonicalFrame A` whenever `Ax2 ⊆ A`. -/
theorem isWeaklyDirectedFrame_canonicalFrame {A : Set (Formula I Var)} (h2 : Ax2 ⊆ A) :
    IsWeaklyDirectedFrame (canonicalFrame A) :=
  fun _ _ _ _ hVU hVW ↦ ax2_weakly_directed h2 hVU hVW

/-- Canonical weak directedness of the subcarrier `KripkeModel` `canonicalKripkeModel A` whenever
`Ax2 ⊆ A`. -/
theorem isWeaklyDirected_canonicalKripkeModel {A : Set (Formula I Var)} (h2 : Ax2 ⊆ A) :
    (canonicalKripkeModel A).IsWeaklyDirected :=
  ((canonicalKripkeModel A).isWeaklyDirectedFrame_toFrame_iff).mp
    (isWeaklyDirectedFrame_canonicalFrame h2)

/-- The canonical `SetRel` frame of `AxS42` is a weakly directed preorder. -/
theorem isWeaklyDirectedPreorder_canonicalFrame :
    IsWeaklyDirectedPreorder (canonicalFrame (AxS42 (I := I) (Var := Var))) :=
  ⟨isReflexiveFrame_canonicalFrame (Set.subset_union_left.trans Set.subset_union_left),
    isTransitiveFrame_canonicalFrame (Set.subset_union_right.trans Set.subset_union_left),
    isWeaklyDirectedFrame_canonicalFrame Set.subset_union_right⟩

/-- The canonical subcarrier `KripkeModel` of `AxS42` is a weakly directed preorder. -/
theorem isWeaklyDirectedPreorder_canonicalKripkeModel :
    (canonicalKripkeModel (AxS42 (I := I) (Var := Var))).IsWeaklyDirectedPreorder :=
  ((canonicalKripkeModel AxS42).isWeaklyDirectedPreorder_toFrame_iff).mp
    isWeaklyDirectedPreorder_canonicalFrame

end CanonicalWeakDirectedness

/-! ### 3. Countable Downward Löwenheim–Skolem Submodel -/

section CountableDownwardSkolem

variable {I : Type u} {Var : Type v}

/-- Downward Löwenheim–Skolem submodel construction for normal modal logics containing `Ax2` over
countable languages: starting from any canonical world `V₀ : MCS A`, closing `{V₀}` countably many
times under modal existence witnesses (`dual_reach`) and confluence witnesses
(`ax2_weakly_directed`) produces an elementary submodel on a countable carrier `W₀ : Type`
preserving weak directedness, reflexivity, transitivity, and truth at `V₀`. -/
theorem exists_countable_submodel_of_ax2 [Countable I] [Countable Var]
    {A : Set (Formula I Var)} (h2 : Ax2 ⊆ A) (V₀ : MCS A) :
    ∃ (W₀ : Type) (_ : Countable W₀) (R₀ : I → SetRel W₀ W₀) (π₀ : Var → Set W₀) (w₀ : W₀),
      IsWeaklyDirectedFrame R₀ ∧
        (AxT ⊆ A → IsReflexiveFrame R₀) ∧
        (Ax4 ⊆ A → IsTransitiveFrame R₀) ∧
        ∀ φ : Formula I Var, φ.Satisfies R₀ π₀ w₀ ↔ φ ∈ V₀.1 := by
  classical
  let modalWit : MCS A → I → Formula I Var → MCS A := fun V i ψ ↦
    if h : Formula.dualKnow i ψ ∈ V.1 then (dual_reach h).choose else V
  let confWit : I → MCS A → MCS A → MCS A → MCS A := fun i V U W ↦
    if h : (V, U) ∈ canonicalFrame A i ∧ (V, W) ∈ canonicalFrame A i then
      (ax2_weakly_directed h2 h.1 h.2).choose
    else V
  have hmodal : ∀ {V : MCS A} {i : I} {ψ : Formula I Var}
      (h : Formula.dualKnow i ψ ∈ V.1),
      (V, modalWit V i ψ) ∈ canonicalFrame A i ∧ ψ ∈ (modalWit V i ψ).1 := by
    intro V i ψ h
    dsimp only [modalWit]
    split_ifs
    exact (dual_reach h).choose_spec
  have hconf : ∀ {i : I} {V U W : MCS A},
      (V, U) ∈ canonicalFrame A i → (V, W) ∈ canonicalFrame A i →
      (U, confWit i V U W) ∈ canonicalFrame A i ∧
        (W, confWit i V U W) ∈ canonicalFrame A i := by
    intro i V U W hVU hVW
    dsimp only [confWit]
    split_ifs with h'
    · exact (ax2_weakly_directed h2 h'.1 h'.2).choose_spec
    · exact False.elim (h' ⟨hVU, hVW⟩)
  let step : Set (MCS A) → Set (MCS A) := fun S ↦
    S ∪
      (fun p : (MCS A × I) × Formula I Var ↦ modalWit p.1.1 p.1.2 p.2) ''
        ((S ×ˢ (Set.univ : Set I)) ×ˢ (Set.univ : Set (Formula I Var))) ∪
      (fun p : (I × MCS A) × (MCS A × MCS A) ↦ confWit p.1.1 p.1.2 p.2.1 p.2.2) ''
        (((Set.univ : Set I) ×ˢ S) ×ˢ (S ×ˢ S))
  let X : ℕ → Set (MCS A) := Nat.rec {V₀} (fun _ S ↦ step S)
  have hX_count : ∀ n : ℕ, (X n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_singleton V₀
    | succ n ih =>
      exact (ih.union (((ih.prod Set.countable_univ).prod Set.countable_univ).image _)).union
        (((Set.countable_univ.prod ih).prod (ih.prod ih)).image _)
  have hX_succ : ∀ n : ℕ, X n ⊆ X (n + 1) := fun n _ hx ↦
    Set.mem_union_left _ (Set.mem_union_left _ hx)
  have hX_mono : ∀ {m n : ℕ}, m ≤ n → X m ⊆ X n := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact ih.trans (hX_succ _)
  let Xω : Set (MCS A) := ⋃ n : ℕ, X n
  have hV₀_mem : V₀ ∈ Xω := Set.mem_iUnion.mpr ⟨0, Set.mem_singleton V₀⟩
  have hXω_modal : ∀ {V : MCS A}, V ∈ Xω → ∀ (i : I) (ψ : Formula I Var),
      modalWit V i ψ ∈ Xω := by
    intro V hV i ψ
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hV
    refine Set.mem_iUnion.mpr ⟨n + 1, Set.mem_union_left _ (Set.mem_union_right _ ?_)⟩
    exact ⟨((V, i), ψ), ⟨⟨hn, Set.mem_univ _⟩, Set.mem_univ _⟩, rfl⟩
  have hXω_conf : ∀ {i : I} {V U W : MCS A}, V ∈ Xω → U ∈ Xω → W ∈ Xω →
      confWit i V U W ∈ Xω := by
    intro i V U W hV hU hW
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp hV
    obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp hU
    obtain ⟨n₃, hn₃⟩ := Set.mem_iUnion.mp hW
    let N := max n₁ (max n₂ n₃)
    have hVN : V ∈ X N := hX_mono (Nat.le_max_left _ _) hn₁
    have hUN : U ∈ X N := hX_mono ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _)) hn₂
    have hWN : W ∈ X N := hX_mono ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _)) hn₃
    refine Set.mem_iUnion.mpr ⟨N + 1, Set.mem_union_right _ ?_⟩
    exact ⟨((i, V), (U, W)), ⟨⟨Set.mem_univ _, hVN⟩, ⟨hUN, hWN⟩⟩, rfl⟩
  have hXω_count : Xω.Countable := Set.countable_iUnion hX_count
  have hSub_count : Countable ↥Xω := hXω_count.to_subtype
  obtain ⟨f, hf⟩ := exists_injective_nat ↥Xω
  let W₀ : Type := Set.range f
  let e : ↥Xω ≃ W₀ :=
    { toFun := fun x ↦ ⟨f x, Set.mem_range_self x⟩
      invFun := fun y ↦ y.2.choose
      left_inv := fun x ↦ hf (Set.mem_range_self x).choose_spec
      right_inv := fun y ↦ Subtype.ext y.2.choose_spec }
  let R₀ : I → SetRel W₀ W₀ :=
    fun i ↦ {p | ((e.symm p.1).1, (e.symm p.2).1) ∈ canonicalFrame A i}
  let π₀ : Var → Set W₀ := fun x ↦ {w | (e.symm w).1 ∈ canonicalVal A x}
  let w₀ : W₀ := e ⟨V₀, hV₀_mem⟩
  have hwd : IsWeaklyDirectedFrame R₀ := by
    intro i s r t hsr hst
    let V := e.symm s
    let U := e.symm r
    let W := e.symm t
    have hZ_mem : confWit i V.1 U.1 W.1 ∈ Xω := hXω_conf V.2 U.2 W.2
    obtain ⟨hUZ, hWZ⟩ := hconf hsr hst
    refine ⟨e ⟨confWit i V.1 U.1 W.1, hZ_mem⟩, ?_, ?_⟩
    · change (U.1, (e.symm (e ⟨confWit i V.1 U.1 W.1, hZ_mem⟩)).1) ∈ canonicalFrame A i
      rw [e.symm_apply_apply]
      exact hUZ
    · change (W.1, (e.symm (e ⟨confWit i V.1 U.1 W.1, hZ_mem⟩)).1) ∈ canonicalFrame A i
      rw [e.symm_apply_apply]
      exact hWZ
  have hrefl : AxT ⊆ A → IsReflexiveFrame R₀ := by
    intro hT
    rw [isReflexiveFrame_iff]
    intro i w
    exact (isReflexiveFrame_iff.mp (isReflexiveFrame_canonicalFrame hT)) i (e.symm w).1
  have htrans : Ax4 ⊆ A → IsTransitiveFrame R₀ := by
    intro h4
    rw [isTransitiveFrame_iff]
    intro i w v u hwv hvu
    exact (isTransitiveFrame_iff.mp (isTransitiveFrame_canonicalFrame h4)) i hwv hvu
  have htruth : ∀ (φ : Formula I Var) (w : W₀), φ.Satisfies R₀ π₀ w ↔ φ ∈ (e.symm w).1.1 := by
    intro φ
    induction φ with
    | bot =>
      intro w
      simp only [Formula.satisfies_bot, false_iff]
      exact (e.symm w).1.2.not_bot_mem
    | var x =>
      intro w
      rfl
    | or φ₁ φ₂ ih₁ ih₂ =>
      intro w
      rw [Formula.satisfies_or, ih₁, ih₂, (e.symm w).1.2.or_mem_iff]
    | and φ₁ φ₂ ih₁ ih₂ =>
      intro w
      rw [Formula.satisfies_and, ih₁, ih₂, (e.symm w).1.2.and_mem_iff]
    | imp φ₁ φ₂ ih₁ ih₂ =>
      intro w
      rw [Formula.satisfies_imp, ih₁, ih₂, (e.symm w).1.2.imp_mem_iff]
    | know i ψ ih =>
      intro w
      simp only [Formula.satisfies_know, ih]
      refine ⟨fun hall ↦ ?_, fun hknow v hwv ↦ hwv hknow⟩
      by_contra hnot
      have hL : Formula.dualKnow i ψ.neg ∈ (e.symm w).1.1 := by
        rw [(e.symm w).1.2.dualKnow_mem_iff]
        intro hnn
        have hknow_ψ : Formula.know i ψ ∈ (e.symm w).1.1 :=
          (e.symm w).1.2.mp_mem hnn
            ((e.symm w).1.2.mem_of_derives (Derives.know_imp i (Derives.dne ψ)))
        exact hnot hknow_ψ
      have hZ_mem : modalWit (e.symm w).1 i ψ.neg ∈ Xω :=
        hXω_modal (e.symm w).2 i ψ.neg
      obtain ⟨hVZ, hneg_mem⟩ := hmodal hL
      let v : W₀ := e ⟨modalWit (e.symm w).1 i ψ.neg, hZ_mem⟩
      have hwv : (w, v) ∈ R₀ i := by
        change ((e.symm w).1, (e.symm v).1) ∈ canonicalFrame A i
        rw [e.symm_apply_apply]
        exact hVZ
      have hψ_mem : ψ ∈ (modalWit (e.symm w).1 i ψ.neg).1 := by
        have hv := hall v hwv
        rw [e.symm_apply_apply] at hv
        exact hv
      exact (modalWit (e.symm w).1 i ψ.neg).2.not_and_neg_mem ψ ⟨hψ_mem, hneg_mem⟩
  refine ⟨W₀, inferInstance, R₀, π₀, w₀, hwd, hrefl, htrans, fun φ ↦ ?_⟩
  have hw₀ := htruth φ w₀
  dsimp only [w₀] at hw₀
  rw [e.symm_apply_apply] at hw₀
  exact hw₀

/-- Subcarrier `KripkeModel` version of the countable downward Löwenheim–Skolem submodel
construction for any normal modal axiom set `A ⊇ Ax2`. -/
theorem exists_countable_kripkeModel_of_ax2 [Countable I] [Countable Var]
    {A : Set (Formula I Var)} (h2 : Ax2 ⊆ A) (V₀ : MCS A) :
    ∃ (W₀ : Type) (_ : Countable W₀) (M₀ : KripkeModel I Var W₀) (w₀ : W₀),
      w₀ ∈ M₀.worlds ∧ M₀.IsWeaklyDirected ∧
        (AxT ⊆ A → M₀.IsReflexive) ∧
        (Ax4 ⊆ A → M₀.IsTransitive) ∧
        ∀ φ : Formula I Var, M₀.Satisfies w₀ φ ↔ φ ∈ V₀.1 := by
  obtain ⟨W₀, _, R₀, π₀, w₀, hwd, hrefl, htrans, htruth⟩ :=
    exists_countable_submodel_of_ax2 h2 V₀
  let M₀ := KripkeModel.ofFrame R₀ π₀
  refine ⟨W₀, inferInstance, M₀, w₀, Set.mem_univ w₀,
    KripkeModel.isWeaklyDirected_ofFrame_iff.mpr hwd,
    fun hT ↦ KripkeModel.isReflexive_ofFrame_iff.mpr (hrefl hT),
    fun h4 ↦ KripkeModel.isTransitive_ofFrame_iff.mpr (htrans h4),
    fun φ ↦ ?_⟩
  rw [KripkeModel.satisfies_ofFrame_iff]
  exact htruth φ

private theorem exists_imply_of_countable_submodel_entails [Countable I] [Countable Var]
    {A Γ : Set (Formula I Var)} (h2 : Ax2 ⊆ A) {φ : Formula I Var}
    (hvalid : ∀ (W : Type) [Countable W] (R : I → SetRel W W) (π : Var → Set W) (w : W),
      IsWeaklyDirectedFrame R →
        (AxT ⊆ A → IsReflexiveFrame R) →
        (Ax4 ⊆ A → IsTransitiveFrame R) →
        (∀ ψ ∈ Γ, ψ.Satisfies R π w) → φ.Satisfies R π w) :
    ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ Derives A (Formula.imply ps φ) := by
  refine exists_imply_of_canonical_entails (A := A) fun V hΓ ↦ ?_
  obtain ⟨W₀, _, R₀, π₀, w₀, hwd, hrefl, htrans, htruth⟩ :=
    exists_countable_submodel_of_ax2 h2 V
  rw [satisfies_canonicalFrame_iff, ← htruth φ]
  refine hvalid W₀ R₀ π₀ w₀ hwd hrefl htrans fun ψ hψ ↦ ?_
  rw [htruth ψ]
  exact (satisfies_canonicalFrame_iff A V ψ).mp (hΓ ψ hψ)

end CountableDownwardSkolem

/-! ### 4. Strong Completeness, Weak Completeness, and Soundness–Completeness of `SystemK2` -/

section SystemK2Completeness

variable {I : Type u} {Var : Type v}

/-- Strong completeness of `SystemK2` over weakly directed `SetRel` frames on universe `max u v`,
for arbitrary agent and propositional variable types `I` and `Var`. -/
theorem imply_completeness_systemK2 {Γ : Set (Formula I Var)} {φ : Formula I Var}
    (hvalid : ∀ (W : Type (max u v)) (R : I → SetRel W W) (π : Var → Set W) (w : W),
      IsWeaklyDirectedFrame R → (∀ ψ ∈ Γ, ψ.Satisfies R π w) → φ.Satisfies R π w) :
    ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ SystemK2 (Formula.imply ps φ) :=
  exists_imply_of_canonical_entails (A := Ax2) fun V hΓ ↦
    hvalid (MCS Ax2) (canonicalFrame Ax2) (canonicalVal Ax2) V
      (isWeaklyDirectedFrame_canonicalFrame Set.Subset.rfl) hΓ

/-- Strong completeness of `SystemK2` over countable weakly directed `SetRel` frames when both
`I` and `Var` are countable. -/
theorem imply_completeness_systemK2_countable [Countable I] [Countable Var]
    {Γ : Set (Formula I Var)} {φ : Formula I Var}
    (hvalid : ∀ (W : Type) [Countable W] (R : I → SetRel W W) (π : Var → Set W) (w : W),
      IsWeaklyDirectedFrame R → (∀ ψ ∈ Γ, ψ.Satisfies R π w) → φ.Satisfies R π w) :
    ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ SystemK2 (Formula.imply ps φ) :=
  exists_imply_of_countable_submodel_entails (A := Ax2) Set.Subset.rfl
    fun W _ R π w hwd _ _ hΓ ↦ hvalid W R π w hwd hΓ

/-- Strong completeness of `SystemK2` over weakly directed subcarrier `KripkeModel`s on
`Set (Formula I Var)`. -/
theorem imply_completeness_systemK2_kripkeModels {Γ : Set (Formula I Var)} {φ : Formula I Var}
    (hvalid : ∀ (M : KripkeModel I Var (Set (Formula I Var))), ∀ w ∈ M.worlds,
      M.IsWeaklyDirected → (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ) :
    ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ SystemK2 (Formula.imply ps φ) := by
  refine exists_imply_of_canonical_entails (A := Ax2) fun V hΓ ↦ ?_
  rw [satisfies_canonicalFrame_iff, ← satisfies_canonicalKripkeModel_iff V.2]
  exact hvalid (canonicalKripkeModel Ax2) V.1 V.2
    (isWeaklyDirected_canonicalKripkeModel Set.Subset.rfl) fun ψ hψ ↦
      (satisfies_canonicalKripkeModel_iff V.2 ψ).mpr
        ((satisfies_canonicalFrame_iff Ax2 V ψ).mp (hΓ ψ hψ))

/-- Weak completeness of `SystemK2` over weakly directed `SetRel` frames. -/
theorem completeness_systemK2 {φ : Formula I Var}
    (hvalid : ∀ (W : Type (max u v)) (R : I → SetRel W W),
      IsWeaklyDirectedFrame R → φ.ValidOnFrame R) :
    SystemK2 φ := by
  obtain ⟨ps, hps, hd⟩ := imply_completeness_systemK2 (Γ := ∅) (φ := φ)
    fun W R π w hwd _ ↦ hvalid W R hwd π w
  cases ps with
  | nil => exact hd
  | cons ψ _ => exact False.elim (hps ψ List.mem_cons_self)

/-- Weak completeness of `SystemK2` over countable weakly directed `SetRel` frames. -/
theorem completeness_systemK2_countable [Countable I] [Countable Var] {φ : Formula I Var}
    (hvalid : ∀ (W : Type) [Countable W] (R : I → SetRel W W),
      IsWeaklyDirectedFrame R → φ.ValidOnFrame R) :
    SystemK2 φ := by
  obtain ⟨ps, hps, hd⟩ := imply_completeness_systemK2_countable (Γ := ∅) (φ := φ)
    fun W _ R π w hwd _ ↦ hvalid W R hwd π w
  cases ps with
  | nil => exact hd
  | cons ψ _ => exact False.elim (hps ψ List.mem_cons_self)

/-- Weak completeness of `SystemK2` over weakly directed subcarrier `KripkeModel`s. -/
theorem completeness_systemK2_kripkeModels {φ : Formula I Var}
    (hvalid : ∀ (M : KripkeModel I Var (Set (Formula I Var))), ∀ w ∈ M.worlds,
      M.IsWeaklyDirected → M.Satisfies w φ) :
    SystemK2 φ := by
  obtain ⟨ps, hps, hd⟩ := imply_completeness_systemK2_kripkeModels (Γ := ∅) (φ := φ)
    fun M w hw hwd _ ↦ hvalid M w hw hwd
  cases ps with
  | nil => exact hd
  | cons ψ _ => exact False.elim (hps ψ List.mem_cons_self)

/-- Soundness and completeness of `SystemK2` with respect to all weakly directed multi-agent
`SetRel` frames. -/
theorem validWeaklyDirectedFrames_iff_systemK2 {φ : Formula I Var} :
    (∀ (W : Type (max u v)) (R : I → SetRel W W),
      IsWeaklyDirectedFrame R → φ.ValidOnFrame R) ↔ SystemK2 φ :=
  ⟨completeness_systemK2, fun h _ _ hR ↦ h.sound hR⟩

/-- Soundness and completeness of `SystemK2` with respect to all countable weakly directed
`SetRel` frames when `I` and `Var` are countable. -/
theorem validCountableWeaklyDirectedFrames_iff_systemK2 [Countable I] [Countable Var]
    {φ : Formula I Var} :
    (∀ (W : Type) [Countable W] (R : I → SetRel W W),
      IsWeaklyDirectedFrame R → φ.ValidOnFrame R) ↔ SystemK2 φ :=
  ⟨completeness_systemK2_countable, fun h _ _ _ hR ↦ h.sound hR⟩

/-- Soundness and completeness of `SystemK2` with respect to weakly directed subcarrier
`KripkeModel`s over `Set (Formula I Var)`. -/
theorem validWeaklyDirectedKripkeModels_iff_systemK2 {φ : Formula I Var} :
    (∀ (M : KripkeModel I Var (Set (Formula I Var))), ∀ w ∈ M.worlds,
      M.IsWeaklyDirected → M.Satisfies w φ) ↔ SystemK2 φ :=
  ⟨completeness_systemK2_kripkeModels, fun h _ _ hw hM ↦ h.sound_kripkeModel hM hw⟩

end SystemK2Completeness

/-! ### 5. Soundness and Completeness of `SystemS42` and Stalnaker's Epistemic Logic -/

section SystemS42Completeness

variable {I : Type u} {Var : Type v} {W : Type w}

/-- Soundness of `SystemS42` on every subcarrier `KripkeModel` based on a weakly directed preorder.
-/
theorem SystemS42.sound_kripkeModel {φ : Formula I Var} (h : SystemS42 φ)
    {M : KripkeModel I Var W} (hM : M.IsWeaklyDirectedPreorder) {w : W}
    (hw : w ∈ M.worlds) : M.Satisfies w φ := by
  rw [← M.satisfies_toFrame_iff ⟨w, hw⟩ φ]
  exact h.sound (M.isWeaklyDirectedPreorder_toFrame_iff.mpr hM) M.toVal ⟨w, hw⟩

/-- Strong completeness of `SystemS42` over weakly directed preorder `SetRel` frames on universe
`max u v`, for arbitrary `I` and `Var`. -/
theorem imply_completeness_systemS42 {Γ : Set (Formula I Var)} {φ : Formula I Var}
    (hvalid : ∀ (W : Type (max u v)) (R : I → SetRel W W) (π : Var → Set W) (w : W),
      IsWeaklyDirectedPreorder R → (∀ ψ ∈ Γ, ψ.Satisfies R π w) → φ.Satisfies R π w) :
    ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ SystemS42 (Formula.imply ps φ) :=
  exists_imply_of_canonical_entails (A := AxS42) fun V hΓ ↦
    hvalid (MCS AxS42) (canonicalFrame AxS42) (canonicalVal AxS42) V
      isWeaklyDirectedPreorder_canonicalFrame hΓ

/-- Weak completeness of `SystemS42` over weakly directed preorder `SetRel` frames. -/
theorem completeness_systemS42 {φ : Formula I Var}
    (hvalid : ∀ (W : Type (max u v)) (R : I → SetRel W W),
      IsWeaklyDirectedPreorder R → φ.ValidOnFrame R) :
    SystemS42 φ := by
  obtain ⟨ps, hps, hd⟩ := imply_completeness_systemS42 (Γ := ∅) (φ := φ)
    fun W R π w hwdp _ ↦ hvalid W R hwdp π w
  cases ps with
  | nil => exact hd
  | cons ψ _ => exact False.elim (hps ψ List.mem_cons_self)

/-- Strong completeness of `SystemS42` over countable weakly directed preorder `SetRel` frames
when `I` and `Var` are countable. -/
theorem imply_completeness_systemS42_countable [Countable I] [Countable Var]
    {Γ : Set (Formula I Var)} {φ : Formula I Var}
    (hvalid : ∀ (W : Type) [Countable W] (R : I → SetRel W W) (π : Var → Set W) (w : W),
      IsWeaklyDirectedPreorder R → (∀ ψ ∈ Γ, ψ.Satisfies R π w) → φ.Satisfies R π w) :
    ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ SystemS42 (Formula.imply ps φ) :=
  exists_imply_of_countable_submodel_entails (A := AxS42) Set.subset_union_right
    fun W _ R π w hwd hrefl htrans hΓ ↦
      hvalid W R π w
        ⟨hrefl (Set.subset_union_left.trans Set.subset_union_left),
          htrans (Set.subset_union_right.trans Set.subset_union_left), hwd⟩
        hΓ

/-- Weak completeness of `SystemS42` over countable weakly directed preorder `SetRel` frames. -/
theorem completeness_systemS42_countable [Countable I] [Countable Var] {φ : Formula I Var}
    (hvalid : ∀ (W : Type) [Countable W] (R : I → SetRel W W),
      IsWeaklyDirectedPreorder R → φ.ValidOnFrame R) :
    SystemS42 φ := by
  obtain ⟨ps, hps, hd⟩ := imply_completeness_systemS42_countable (Γ := ∅) (φ := φ)
    fun W _ R π w hwdp _ ↦ hvalid W R hwdp π w
  cases ps with
  | nil => exact hd
  | cons ψ _ => exact False.elim (hps ψ List.mem_cons_self)

/-- Strong completeness of `SystemS42` over subcarrier `KripkeModel`s on `Set (Formula I Var)`
based on weakly directed preorders. -/
theorem imply_completeness_systemS42_kripkeModels {Γ : Set (Formula I Var)} {φ : Formula I Var}
    (hvalid : ∀ (M : KripkeModel I Var (Set (Formula I Var))), ∀ w ∈ M.worlds,
      M.IsWeaklyDirectedPreorder → (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ) :
    ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ SystemS42 (Formula.imply ps φ) := by
  refine exists_imply_of_canonical_entails (A := AxS42) fun V hΓ ↦ ?_
  rw [satisfies_canonicalFrame_iff, ← satisfies_canonicalKripkeModel_iff V.2]
  exact hvalid (canonicalKripkeModel AxS42) V.1 V.2
    isWeaklyDirectedPreorder_canonicalKripkeModel fun ψ hψ ↦
      (satisfies_canonicalKripkeModel_iff V.2 ψ).mpr
        ((satisfies_canonicalFrame_iff AxS42 V ψ).mp (hΓ ψ hψ))

/-- Weak completeness of `SystemS42` over subcarrier `KripkeModel`s on `Set (Formula I Var)` based
on weakly directed preorders. -/
theorem completeness_systemS42_kripkeModels {φ : Formula I Var}
    (hvalid : ∀ (M : KripkeModel I Var (Set (Formula I Var))), ∀ w ∈ M.worlds,
      M.IsWeaklyDirectedPreorder → M.Satisfies w φ) :
    SystemS42 φ := by
  obtain ⟨ps, hps, hd⟩ := imply_completeness_systemS42_kripkeModels (Γ := ∅) (φ := φ)
    fun M w hw hwdp _ ↦ hvalid M w hw hwdp
  cases ps with
  | nil => exact hd
  | cons ψ _ => exact False.elim (hps ψ List.mem_cons_self)

/-- Strong completeness of `SystemS42` over countable subcarrier `KripkeModel`s `(W : Type)
[Countable W]` based on weakly directed preorders. -/
theorem imply_completeness_systemS42_countable_kripkeModels [Countable I] [Countable Var]
    {Γ : Set (Formula I Var)} {φ : Formula I Var}
    (hvalid : ∀ (W : Type) [Countable W] (M : KripkeModel I Var W), ∀ w ∈ M.worlds,
      M.IsWeaklyDirectedPreorder → (∀ ψ ∈ Γ, M.Satisfies w ψ) → M.Satisfies w φ) :
    ∃ ps : List (Formula I Var), (∀ ψ ∈ ps, ψ ∈ Γ) ∧ SystemS42 (Formula.imply ps φ) := by
  refine imply_completeness_systemS42_countable fun W _ R π w hwdp hΓ ↦ ?_
  rw [← KripkeModel.satisfies_ofFrame_iff]
  refine hvalid W (KripkeModel.ofFrame R π) w (Set.mem_univ w)
    (KripkeModel.isWeaklyDirectedPreorder_ofFrame_iff.mpr hwdp) fun ψ hψ ↦ ?_
  rw [KripkeModel.satisfies_ofFrame_iff]
  exact hΓ ψ hψ

/-- Weak completeness of `SystemS42` over countable subcarrier `KripkeModel`s `(W : Type)
[Countable W]` based on weakly directed preorders. -/
theorem completeness_systemS42_countable_kripkeModels [Countable I] [Countable Var]
    {φ : Formula I Var}
    (hvalid : ∀ (W : Type) [Countable W] (M : KripkeModel I Var W), ∀ w ∈ M.worlds,
      M.IsWeaklyDirectedPreorder → M.Satisfies w φ) :
    SystemS42 φ := by
  obtain ⟨ps, hps, hd⟩ := imply_completeness_systemS42_countable_kripkeModels (Γ := ∅) (φ := φ)
    fun W _ M w hw hwdp _ ↦ hvalid W M w hw hwdp
  cases ps with
  | nil => exact hd
  | cons ψ _ => exact False.elim (hps ψ List.mem_cons_self)

/-- Soundness and completeness of `SystemS42` with respect to all weakly directed preorder
`SetRel` frames on universe `max u v`. -/
theorem validS42Frames_iff_systemS42 {φ : Formula I Var} :
    (∀ (W : Type (max u v)) (R : I → SetRel W W),
      IsWeaklyDirectedPreorder R → φ.ValidOnFrame R) ↔ SystemS42 φ :=
  ⟨completeness_systemS42, fun h _ _ hR ↦ h.sound hR⟩

/-- Soundness and completeness of `SystemS42` with respect to all countable weakly directed
preorder `SetRel` frames when `I` and `Var` are countable. -/
theorem validCountableS42Frames_iff_systemS42 [Countable I] [Countable Var] {φ : Formula I Var} :
    (∀ (W : Type) [Countable W] (R : I → SetRel W W),
      IsWeaklyDirectedPreorder R → φ.ValidOnFrame R) ↔ SystemS42 φ :=
  ⟨completeness_systemS42_countable, fun h _ _ _ hR ↦ h.sound hR⟩

/-- Soundness and completeness of `SystemS42` with respect to subcarrier `KripkeModel`s on
`Set (Formula I Var)` based on weakly directed preorders. -/
theorem validS42KripkeModels_iff_systemS42 {φ : Formula I Var} :
    (∀ (M : KripkeModel I Var (Set (Formula I Var))), ∀ w ∈ M.worlds,
      M.IsWeaklyDirectedPreorder → M.Satisfies w φ) ↔ SystemS42 φ :=
  ⟨completeness_systemS42_kripkeModels, fun h _ _ hw hM ↦ h.sound_kripkeModel hM hw⟩

/-- Validity of an `ℕ`-agent formula across all subcarrier `KripkeModel`s over
`Set (Formula ℕ Var)` based on weakly directed preorders. -/
def ValidS42Nat (φ : Formula ℕ Var) : Prop :=
  ∀ (M : KripkeModel ℕ Var (Set (Formula ℕ Var))), ∀ w ∈ M.worlds,
    M.IsWeaklyDirectedPreorder → M.Satisfies w φ

lemma validS42Nat_def (φ : Formula ℕ Var) :
    ValidS42Nat φ =
      ∀ (M : KripkeModel ℕ Var (Set (Formula ℕ Var))), ∀ w ∈ M.worlds,
        M.IsWeaklyDirectedPreorder → M.Satisfies w φ := rfl

theorem validS42Nat_iff {φ : Formula ℕ Var} :
    ValidS42Nat φ ↔
      ∀ (M : KripkeModel ℕ Var (Set (Formula ℕ Var))), ∀ w ∈ M.worlds,
        M.IsWeaklyDirectedPreorder → M.Satisfies w φ := Iff.rfl

/-- Soundness and completeness of `SystemS42` on `ValidS42Nat`. -/
theorem validS42Nat_iff_systemS42 {φ : Formula ℕ Var} : ValidS42Nat φ ↔ SystemS42 φ :=
  validS42KripkeModels_iff_systemS42

/-- Transfer corollary for `ValidS42Nat`: any `ℕ`-agent formula valid on `ValidS42Nat` holds at
every active world of every weakly directed preorder `KripkeModel` of arbitrary world cardinality
`W : Type w`. -/
theorem validS42_implies_satisfies {M : KripkeModel ℕ Var W} (hM : M.IsWeaklyDirectedPreorder)
    {w : W} (hw : w ∈ M.worlds) {φ : Formula ℕ Var} (hvalid : ValidS42Nat φ) :
    M.Satisfies w φ :=
  (validS42Nat_iff_systemS42.mp hvalid).sound_kripkeModel hM hw

/-- Universe transfer for `SystemS42` frame validity: validity on weakly directed preorders on
universe `max u v` transfers to every weakly directed preorder of arbitrary universe `w`. -/
theorem validS42Frames_implies_validOnFrame {φ : Formula I Var}
    (hvalid : ∀ (W₀ : Type (max u v)) (R₀ : I → SetRel W₀ W₀),
      IsWeaklyDirectedPreorder R₀ → φ.ValidOnFrame R₀)
    {R : I → SetRel W W} (hR : IsWeaklyDirectedPreorder R) : φ.ValidOnFrame R :=
  (validS42Frames_iff_systemS42.mp hvalid).sound hR

/-- Countable-to-arbitrary transfer for `SystemS42` frame validity: when `I` and `Var` are
countable, validity on all countable weakly directed preorders transfers to every weakly directed
preorder of arbitrary cardinality. -/
theorem validCountableS42Frames_implies_validOnFrame [Countable I] [Countable Var]
    {φ : Formula I Var}
    (hvalid : ∀ (W₀ : Type) [Countable W₀] (R₀ : I → SetRel W₀ W₀),
      IsWeaklyDirectedPreorder R₀ → φ.ValidOnFrame R₀)
    {R : I → SetRel W W} (hR : IsWeaklyDirectedPreorder R) : φ.ValidOnFrame R :=
  (validCountableS42Frames_iff_systemS42.mp hvalid).sound hR

/-- Soundness and completeness of Stalnaker's combined knowledge-and-belief logic over all weakly
directed preorder `SetRel` frames on universe `max u v`. -/
theorem validS42Frames_iff_stalnakerDerives {φ : KBFormula I Var} :
    (∀ (W : Type (max u v)) (R : I → SetRel W W),
      IsWeaklyDirectedPreorder R → φ.ValidOnFrame R) ↔ StalnakerDerives φ := by
  have hiff :
      (∀ (W : Type (max u v)) (R : I → SetRel W W),
        IsWeaklyDirectedPreorder R → φ.ValidOnFrame R) ↔
      (∀ (W : Type (max u v)) (R : I → SetRel W W),
        IsWeaklyDirectedPreorder R → φ.toFormula.ValidOnFrame R) := by
    refine forall₃_congr fun _ _ _ ↦ forall₂_congr fun _ _ ↦ ?_
    exact KBFormula.satisfies_toFormula_iff.symm
  rw [hiff, validS42Frames_iff_systemS42, ← stalnakerDerives_iff_systemS42_toFormula]

/-- Soundness and completeness of Stalnaker's combined knowledge-and-belief logic over all
countable weakly directed preorder `SetRel` frames when `I` and `Var` are countable. -/
theorem validCountableS42Frames_iff_stalnakerDerives [Countable I] [Countable Var]
    {φ : KBFormula I Var} :
    (∀ (W : Type) [Countable W] (R : I → SetRel W W),
      IsWeaklyDirectedPreorder R → φ.ValidOnFrame R) ↔ StalnakerDerives φ := by
  have hiff :
      (∀ (W : Type) [Countable W] (R : I → SetRel W W),
        IsWeaklyDirectedPreorder R → φ.ValidOnFrame R) ↔
      (∀ (W : Type) [Countable W] (R : I → SetRel W W),
        IsWeaklyDirectedPreorder R → φ.toFormula.ValidOnFrame R) := by
    refine forall₄_congr fun _ _ _ _ ↦ forall₂_congr fun _ _ ↦ ?_
    exact KBFormula.satisfies_toFormula_iff.symm
  rw [hiff, validCountableS42Frames_iff_systemS42, ← stalnakerDerives_iff_systemS42_toFormula]

/-- Completeness of `StalnakerDerives` over all weakly directed preorder `SetRel` frames. -/
theorem completeness_stalnakerDerives {φ : KBFormula I Var}
    (hvalid : ∀ (W : Type (max u v)) (R : I → SetRel W W),
      IsWeaklyDirectedPreorder R → φ.ValidOnFrame R) :
    StalnakerDerives φ :=
  validS42Frames_iff_stalnakerDerives.mp hvalid

/-- Completeness of `StalnakerDerives` over all countable weakly directed preorder `SetRel` frames
when `I` and `Var` are countable. -/
theorem completeness_stalnakerDerives_countable [Countable I] [Countable Var]
    {φ : KBFormula I Var}
    (hvalid : ∀ (W : Type) [Countable W] (R : I → SetRel W W),
      IsWeaklyDirectedPreorder R → φ.ValidOnFrame R) :
    StalnakerDerives φ :=
  validCountableS42Frames_iff_stalnakerDerives.mp hvalid

end SystemS42Completeness

/-! ### 6. Intended-Domain Non-Vacuity and Strict Hierarchy `S4 ⊊ S4.2 ⊊ S5` -/

section HierarchyAndNonVacuity

variable {I : Type u} {Var : Type v}

/-- Three-world V-frame on `Fin 3` (`{(0,0), (1,1), (2,2), (0,1), (0,2)}`) for every agent:
a reflexive and transitive frame that fails weak directedness. -/
def vFrame3 (I : Type u) : I → SetRel (Fin 3) (Fin 3) :=
  fun _ ↦ {p | p.1 = p.2 ∨ p.1 = 0}

lemma vFrame3_def (I : Type u) :
    vFrame3 I = fun _ ↦ {p : Fin 3 × Fin 3 | p.1 = p.2 ∨ p.1 = 0} := rfl

theorem mem_vFrame3_iff {i : I} {w v : Fin 3} : (w, v) ∈ vFrame3 I i ↔ w = v ∨ w = 0 :=
  Iff.rfl

/-- `vFrame3` is reflexive. -/
theorem isReflexiveFrame_vFrame3 : IsReflexiveFrame (vFrame3 I) := by
  rw [isReflexiveFrame_iff]
  intro _ w
  exact Or.inl rfl

/-- `vFrame3` is transitive. -/
theorem isTransitiveFrame_vFrame3 : IsTransitiveFrame (vFrame3 I) := by
  rw [isTransitiveFrame_iff]
  intro _ w v u hwv hvu
  rw [mem_vFrame3_iff] at hwv
  rcases hwv with rfl | rfl
  · exact hvu
  · exact Or.inr rfl

/-- When `I` is nonempty, `vFrame3 I` is not weakly directed (since `1` and `2` are both accessible
from `0` and have no common successor). -/
theorem not_isWeaklyDirectedFrame_vFrame3 [Nonempty I] :
    ¬ IsWeaklyDirectedFrame (vFrame3 I) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro h
  obtain ⟨u, h1u, h2u⟩ := h i (s := (0 : Fin 3)) (r := 1) (t := 2) (Or.inr rfl) (Or.inr rfl)
  rw [mem_vFrame3_iff] at h1u h2u
  rcases h1u with h1u | h10 <;> rcases h2u with h2u | h20
  · exact absurd (h1u.trans h2u.symm) (by decide)
  · exact absurd h20 (by decide)
  · exact absurd h10 (by decide)
  · exact absurd h10 (by decide)

/-- Four-world diamond preorder on `Fin 4`
(`{(0,0), (1,1), (2,2), (3,3), (0,1), (0,2), (0,3), (1,3), (2,3)}`) for every agent:
a non-Euclidean weakly directed preorder. -/
def diamondFrame4 (I : Type u) : I → SetRel (Fin 4) (Fin 4) :=
  fun _ ↦ {p | p.1 = p.2 ∨ p.1 = 0 ∨ p.2 = 3}

lemma diamondFrame4_def (I : Type u) :
    diamondFrame4 I = fun _ ↦ {p : Fin 4 × Fin 4 | p.1 = p.2 ∨ p.1 = 0 ∨ p.2 = 3} := rfl

theorem mem_diamondFrame4_iff {i : I} {w v : Fin 4} :
    (w, v) ∈ diamondFrame4 I i ↔ w = v ∨ w = 0 ∨ v = 3 := Iff.rfl

/-- `diamondFrame4` is reflexive. -/
theorem isReflexiveFrame_diamondFrame4 : IsReflexiveFrame (diamondFrame4 I) := by
  rw [isReflexiveFrame_iff]
  intro _ w
  exact Or.inl rfl

/-- `diamondFrame4` is transitive. -/
theorem isTransitiveFrame_diamondFrame4 : IsTransitiveFrame (diamondFrame4 I) := by
  rw [isTransitiveFrame_iff]
  intro _ w v u hwv hvu
  rw [mem_diamondFrame4_iff] at hwv hvu
  rcases hwv with rfl | rfl | rfl
  · exact hvu
  · exact Or.inr (Or.inl rfl)
  · rcases hvu with rfl | h30 | rfl
    · exact Or.inr (Or.inr rfl)
    · exact absurd h30 (by decide)
    · exact Or.inr (Or.inr rfl)

/-- `diamondFrame4` is weakly directed (with common upper bound `3`). -/
theorem isWeaklyDirectedFrame_diamondFrame4 : IsWeaklyDirectedFrame (diamondFrame4 I) :=
  fun _ _ _ _ _ _ ↦ ⟨3, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩

/-- `diamondFrame4` is a weakly directed multi-agent preorder. -/
theorem isWeaklyDirectedPreorder_diamondFrame4 :
    IsWeaklyDirectedPreorder (diamondFrame4 I) :=
  ⟨isReflexiveFrame_diamondFrame4, isTransitiveFrame_diamondFrame4,
    isWeaklyDirectedFrame_diamondFrame4⟩

/-- When `I` is nonempty, `diamondFrame4 I` is not Euclidean (since `(0, 1)` and `(0, 2)` lie in
the relation while `(1, 2)` does not). -/
theorem not_isEuclideanFrame_diamondFrame4 [Nonempty I] :
    ¬ IsEuclideanFrame (diamondFrame4 I) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro h
  have h12 := (isEuclideanFrame_iff.mp h) i (s := (0 : Fin 4)) (r := 1) (t := 2)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  rw [mem_diamondFrame4_iff] at h12
  rcases h12 with h12 | h10 | h23
  · exact absurd h12 (by decide)
  · exact absurd h10 (by decide)
  · exact absurd h23 (by decide)

/-- Two-world directed preorder on `Fin 2` (`{(0,0), (1,1), (0,1)}`) for every agent:
a minimal non-Euclidean weakly directed preorder. -/
def directedFrame2 (I : Type u) : I → SetRel (Fin 2) (Fin 2) :=
  fun _ ↦ {p | p.1 = p.2 ∨ p.1 = 0}

lemma directedFrame2_def (I : Type u) :
    directedFrame2 I = fun _ ↦ {p : Fin 2 × Fin 2 | p.1 = p.2 ∨ p.1 = 0} := rfl

theorem mem_directedFrame2_iff {i : I} {w v : Fin 2} :
    (w, v) ∈ directedFrame2 I i ↔ w = v ∨ w = 0 := Iff.rfl

/-- `directedFrame2` is a weakly directed multi-agent preorder. -/
theorem isWeaklyDirectedPreorder_directedFrame2 :
    IsWeaklyDirectedPreorder (directedFrame2 I) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isReflexiveFrame_iff]
    intro _ _
    exact Or.inl rfl
  · rw [isTransitiveFrame_iff]
    intro _ w v u hwv hvu
    rw [mem_directedFrame2_iff] at hwv
    rcases hwv with rfl | rfl
    · exact hvu
    · exact Or.inr rfl
  · intro _ _ r t _ _
    refine ⟨1, ?_, ?_⟩
    · have hr : r = 0 ∨ r = 1 := by omega
      rcases hr with rfl | rfl <;> simp [mem_directedFrame2_iff]
    · have ht : t = 0 ∨ t = 1 := by omega
      rcases ht with rfl | rfl <;> simp [mem_directedFrame2_iff]

/-- When `I` is nonempty, `directedFrame2 I` is not Euclidean (since `(0, 1)` and `(0, 0)` lie in
the relation while `(1, 0)` does not). -/
theorem not_isEuclideanFrame_directedFrame2 [Nonempty I] :
    ¬ IsEuclideanFrame (directedFrame2 I) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro h
  have h10 := (isEuclideanFrame_iff.mp h) i (s := (0 : Fin 2)) (r := 1) (t := 0)
    (Or.inr rfl) (Or.inl rfl)
  rw [mem_directedFrame2_iff] at h10
  rcases h10 with h10 | h10 <;> exact absurd h10 (by decide)

/-- Every theorem of `SystemS4` is a theorem of `SystemS42`. -/
theorem SystemS4.to_systemS42 {φ : Formula I Var} (h : SystemS4 φ) : SystemS42 φ :=
  h.mono Set.subset_union_left

/-- Every instance of convergence axiom $.2$ is derivable in `SystemS5`. -/
theorem ax2_in_systemS5 (i : I) (φ : Formula I Var) :
    SystemS5 ((Formula.know i (Formula.know i φ).neg).neg.imp
      (.know i (Formula.know i φ.neg).neg)) := by
  have hLK_imp_K :
      SystemS5 ((Formula.know i (Formula.know i φ).neg).neg.imp (.know i φ)) :=
    Derives.imp_trans (Derives.contrapos (.ax (.inr ⟨i, φ, rfl⟩))) (Derives.dne (.know i φ))
  have hK_imp_KL :
      SystemS5 ((Formula.know i φ).imp (.know i (Formula.know i φ.neg).neg)) :=
    Derives.know_imp i
      (Derives.imp_trans (Derives.dni φ) (Derives.contrapos (.ax (.inl (.inl ⟨i, φ.neg, rfl⟩)))))
  exact Derives.imp_trans hLK_imp_K hK_imp_KL

/-- Every theorem of `SystemS42` is a theorem of `SystemS5`. -/
theorem SystemS42.to_systemS5 {φ : Formula I Var} (h : SystemS42 φ) : SystemS5 φ := by
  induction h with
  | taut ht => exact .taut ht
  | axK i ψ χ => exact .axK i ψ χ
  | ax ha =>
    rcases ha with hS4 | ⟨i, ψ, rfl⟩
    · exact .ax (.inl hS4)
    · exact ax2_in_systemS5 i ψ
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec i _ ih => exact .nec i ih

/-- When `I` and `Var` are nonempty, `SystemS42` proves an instance of axiom $.2$ that is not
derivable in `SystemS4`. -/
theorem exists_systemS42_not_systemS4 [Nonempty I] [Nonempty Var] :
    ∃ φ : Formula I Var, SystemS42 φ ∧ ¬ SystemS4 φ := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨x⟩ := ‹Nonempty Var›
  let φ : Formula I Var :=
    (Formula.know i (Formula.know i (Formula.var x)).neg).neg.imp
      (.know i (Formula.know i (Formula.var x).neg).neg)
  refine ⟨φ, .ax (.inr ⟨i, Formula.var x, rfl⟩), fun hS4 ↦ ?_⟩
  have hvalid := hS4.sound (isReflexiveFrame_vFrame3 (I := I)) (isTransitiveFrame_vFrame3 (I := I))
  have h0 := hvalid (fun _ ↦ {(1 : Fin 3)}) 0
  simp only [φ, Formula.satisfies_imp, Formula.satisfies_neg, Formula.satisfies_know,
    Formula.satisfies_var, Set.mem_singleton_iff] at h0
  push Not at h0
  have hLK : ∃ v : Fin 3, ((0 : Fin 3), v) ∈ vFrame3 I i ∧
      ∀ u : Fin 3, (v, u) ∈ vFrame3 I i → u = 1 := by
    refine ⟨1, Or.inr rfl, fun u h1u ↦ ?_⟩
    rw [mem_vFrame3_iff] at h1u
    rcases h1u with rfl | h10
    · rfl
    · exact absurd h10 (by decide)
  obtain ⟨u, h2u, hu1⟩ := h0 hLK 2 (Or.inr rfl)
  rw [mem_vFrame3_iff] at h2u
  rcases h2u with rfl | h20
  · exact absurd hu1 (by decide)
  · exact absurd h20 (by decide)

/-- When `I` and `Var` are nonempty, `SystemS5` proves an instance of axiom $5$ that is not
derivable in `SystemS42`. -/
theorem exists_systemS5_not_systemS42 [Nonempty I] [Nonempty Var] :
    ∃ φ : Formula I Var, SystemS5 φ ∧ ¬ SystemS42 φ := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨x⟩ := ‹Nonempty Var›
  let φ : Formula I Var :=
    (Formula.know i (.var x)).neg.imp (.know i (Formula.know i (.var x)).neg)
  refine ⟨φ, .ax (.inr ⟨i, .var x, rfl⟩), fun hS42 ↦ ?_⟩
  have hvalid := hS42.sound (isWeaklyDirectedPreorder_diamondFrame4 (I := I))
  have h0 := hvalid (fun _ ↦ {(1 : Fin 4), (3 : Fin 4)}) 0
  simp only [φ, Formula.satisfies_imp, Formula.satisfies_neg, Formula.satisfies_know,
    Formula.satisfies_var, Set.mem_insert_iff, Set.mem_singleton_iff] at h0
  push Not at h0
  have hnK0 : ∃ v : Fin 4, ((0 : Fin 4), v) ∈ diamondFrame4 I i ∧ v ≠ 1 ∧ v ≠ 3 :=
    ⟨0, Or.inl rfl, by decide, by decide⟩
  obtain ⟨u, h3u, hu⟩ := h0 hnK0 3 (Or.inr (Or.inr rfl))
  rw [mem_diamondFrame4_iff] at h3u
  rcases h3u with rfl | h30 | rfl
  · exact hu.2 rfl
  · exact absurd h30 (by decide)
  · exact hu.2 rfl

/-- Strict inclusion $\mathrm{S4} \subsetneq \mathrm{S4.2}$ whenever `I` and `Var` are nonempty.
-/
theorem systemS4_ssubset_systemS42 [Nonempty I] [Nonempty Var] :
    {φ : Formula I Var | SystemS4 φ} ⊂ {φ : Formula I Var | SystemS42 φ} := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun _ h ↦ h.to_systemS42, fun heq ↦ ?_⟩
  obtain ⟨φ, h42, hn4⟩ := exists_systemS42_not_systemS4 (I := I) (Var := Var)
  exact hn4 (heq ▸ h42 : φ ∈ {φ : Formula I Var | SystemS4 φ})

/-- Strict inclusion $\mathrm{S4.2} \subsetneq \mathrm{S5}$ whenever `I` and `Var` are nonempty.
-/
theorem systemS42_ssubset_systemS5 [Nonempty I] [Nonempty Var] :
    {φ : Formula I Var | SystemS42 φ} ⊂ {φ : Formula I Var | SystemS5 φ} := by
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun _ h ↦ h.to_systemS5, fun heq ↦ ?_⟩
  obtain ⟨φ, h5, hn42⟩ := exists_systemS5_not_systemS42 (I := I) (Var := Var)
  exact hn42 (heq ▸ h5 : φ ∈ {φ : Formula I Var | SystemS42 φ})

/-- Consistency of `SystemS42`: `⊥` is not derivable in `SystemS42` for any `I` and `Var`. -/
theorem not_systemS42_bot : ¬ SystemS42 (I := I) (Var := Var) .bot := by
  intro hbot
  let R : I → SetRel Unit Unit := fun _ ↦ Set.univ
  have hR : IsWeaklyDirectedPreorder R :=
    ⟨by rw [isReflexiveFrame_iff]; exact fun _ _ ↦ Set.mem_univ _,
      by rw [isTransitiveFrame_iff]; exact fun _ _ _ _ _ _ ↦ Set.mem_univ _,
      fun _ _ _ _ _ _ ↦ ⟨(), Set.mem_univ _, Set.mem_univ _⟩⟩
  exact hbot.sound hR (fun _ ↦ ∅) ()

/-- Non-vacuity witness for the intended domain of `SystemS42`: when `I` is nonempty, there
exists a nontrivial countable world type equipped with a non-Euclidean weakly directed multi-agent
preorder (`diamondFrame4`). -/
theorem exists_nontrivial_nonEuclidean_weaklyDirectedPreorder [Nonempty I] :
    ∃ (W : Type) (_ : Nontrivial W) (_ : Countable W) (R : I → SetRel W W),
      IsWeaklyDirectedPreorder R ∧ ¬ IsEuclideanFrame R :=
  ⟨Fin 4, ⟨⟨0, 1, by decide⟩⟩, inferInstance, diamondFrame4 I,
    isWeaklyDirectedPreorder_diamondFrame4, not_isEuclideanFrame_diamondFrame4⟩

/-- Non-vacuity witness separating `S4` frames from `S4.2` frames: when `I` is nonempty, there
exists a nontrivial countable world type equipped with a reflexive and transitive multi-agent frame
that is not weakly directed (`vFrame3`). -/
theorem exists_nontrivial_not_weaklyDirected_preorder [Nonempty I] :
    ∃ (W : Type) (_ : Nontrivial W) (_ : Countable W) (R : I → SetRel W W),
      IsReflexiveFrame R ∧ IsTransitiveFrame R ∧ ¬ IsWeaklyDirectedFrame R :=
  ⟨Fin 3, ⟨⟨0, 1, by decide⟩⟩, inferInstance, vFrame3 I,
    isReflexiveFrame_vFrame3, isTransitiveFrame_vFrame3, not_isWeaklyDirectedFrame_vFrame3⟩

end HierarchyAndNonVacuity

end Papers.arxiv_2404_14919
