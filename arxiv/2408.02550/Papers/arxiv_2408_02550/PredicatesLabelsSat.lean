module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesLabels

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Satisfaction Formula for $\mathrm{Sw}$ and Color Predicates ($\mathrm{Col}$, $\mathrm{Col}'$)

Formalization of `predSw_sat`, `cor_sat`, the label bit-vector set $T_{k+1}$
(`IsValidLabelBitVec`), and the color predicates $\mathrm{Col}$ (`predCol`) and $\mathrm{Col}'$
(`predCol'`) together with their equivalence and soundness from Section 4.3 of Michał Makowski's
paper *On the Complexity of the Conditional
Independence Implication Problem With Bounded Cardinalities* (`arXiv:2408.02550v1`).

## Main declarations

- **Satisfaction formulas (`Section 4.3`)**: `predSw_sat`, `cor_sat`.
- **Valid label bit-vectors & color predicates**: `IsValidLabelBitVec`, `isValidLabelBitVec_def`,
  `predCol`, `predCol_def`, `predCol_sound`, `predCol'`, `predCol'_def`, `predCol'_comp_map`,
  `predCol'_comp_inj`, `predCol'_iff_predCol`, `predCol'_sound`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.3 (`\label{section:labels}`,
  lines 697–766): $\mathrm{sat}$, Lemma `\label{cor:sat}`, $\mathrm{Col}$, $T_k$, and
  equivalence $\mathrm{Col}' \iff \mathrm{Col}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

/-! ### Section 1: Exact Satisfaction Formula for `predSw` and `cor_sat` -/

section PredSwSatSection

private lemma fin_two_cases_sat (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma support_map_of_mem_sat {Ω α : Type*} {p : PMF Ω} (X : Ω → α) {ω : Ω}
    (hω : ω ∈ p.support) : X ω ∈ (p.map X).support :=
  (PMF.mem_support_map_iff X p (X ω)).2 ⟨ω, hω, rfl⟩

private lemma condEntropyBits_congr_func_both {Ω α α' β β' : Type*} [Fintype α]
    [Fintype α'] [Fintype β] [Fintype β'] {p : PMF Ω} {X : Ω → α} {X' : Ω → α'}
    {Y : Ω → β} {Y' : Ω → β'}
    (hX1 : condEntropyBits p X' X = 0) (hX2 : condEntropyBits p X X' = 0)
    (hY1 : condEntropyBits p Y' Y = 0) (hY2 : condEntropyBits p Y Y' = 0) :
    condEntropyBits p X' Y' = condEntropyBits p X Y := by
  rw [condEntropyBits_eq_condMutualInfoBits_self, condMutualInfoBits_congr_func_left hX1 hX2,
    condMutualInfoBits_comm, condMutualInfoBits_congr_func_left hX1 hX2,
    condMutualInfoBits_congr_func_cond hY1 hY2, ← condEntropyBits_eq_condMutualInfoBits_self]

private lemma condEntropyBits_eq_zero_of_support_inj_sat {Ω α α' : Type*} [Fintype α]
    [Fintype α'] {p : PMF Ω} {X : Ω → α} (f : α → α')
    (hf : ∀ x₁ ∈ (p.map X).support, ∀ x₂ ∈ (p.map X).support, f x₁ = f x₂ → x₁ = x₂) :
    condEntropyBits p X (f ∘ X) = 0 := by
  classical
  obtain ⟨ω₀, _⟩ := p.support_nonempty
  let g : α' → α := fun y ↦
    if h : ∃ x ∈ (p.map X).support, f x = y then Classical.choose h else X ω₀
  refine (condEntropyBits_eq_zero_iff_exists_fun p X (f ∘ X)).2 ⟨g, fun ω hω ↦ ?_⟩
  have hm : X ω ∈ (p.map X).support := support_map_of_mem_sat X hω
  have hex : ∃ x ∈ (p.map X).support, f x = f (X ω) := ⟨X ω, hm, rfl⟩
  dsimp only [g, Function.comp_apply]
  rw [dite_eq_left hex]
  have hsp := Classical.choose_spec hex
  exact (hf _ hsp.1 _ hm hsp.2).symm

private lemma maskRV_congr_support_inj {Ω α α' : Type*} [Fintype α] [Fintype α']
    {k : ℕ} {p : PMF Ω} (V : Ω → Fin k → α) (φV : Fin k → α → α') (S : Finset (Fin k))
    (hV_inj : ∀ i : Fin k, ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂) :
    condEntropyBits p (maskRV V S) (maskRV (fun ω i ↦ φV i (V ω i)) S) = 0 ∧
    condEntropyBits p (maskRV (fun ω i ↦ φV i (V ω i)) S) (maskRV V S) = 0 := by
  classical
  refine ⟨?_, (condEntropyBits_eq_zero_iff_exists_fun p _ _).2
    ⟨fun m i ↦ Option.map (φV i) (m i), fun ω _ ↦ by
      ext i; by_cases hi : i ∈ S <;> simp [hi]⟩⟩
  obtain ⟨ω₀, _⟩ := p.support_nonempty
  let invV : Fin k → Option α' → Option α := fun i opt ↦
    opt.bind fun y ↦
      if h : ∃ x ∈ (p.map fun ω ↦ V ω i).support, φV i x = y then
        some (Classical.choose h)
      else some (V ω₀ i)
  refine (condEntropyBits_eq_zero_iff_exists_fun p _ _).2
    ⟨fun m i ↦ if i ∈ S then invV i (m i) else none, fun ω hω ↦ ?_⟩
  funext i
  by_cases hi : i ∈ S
  · simp only [maskRV_apply, hi, ↓reduceIte]
    have hm : V ω i ∈ (p.map fun ω' ↦ V ω' i).support :=
      support_map_of_mem_sat (fun ω' ↦ V ω' i) hω
    have hex : ∃ x ∈ (p.map fun ω' ↦ V ω' i).support, φV i x = φV i (V ω i) := ⟨V ω i, hm, rfl⟩
    dsimp only [invV, Option.bind_some]
    rw [dite_eq_left hex]
    have hsp := Classical.choose_spec hex
    exact congrArg (some : α → Option α) (hV_inj i _ hsp.1 _ hm hsp.2).symm
  · simp [hi]

private lemma predSw_sat_false_determines {Ω : Type*} {k : ℕ} {p : PMF Ω}
    {Wφ Vφ Vbφ : Ω → Fin k → Fin 2} {Fφ : Ω → Fin 2}
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin k,
      Vφ ω i = (1 - Wφ ω i) * Fφ ω ∧ Vbφ ω i = Wφ ω i * Fφ ω)
    (S Sbar : Finset (Fin k))
    {ω₀ ω : Ω} (hω₀ : ω₀ ∈ p.support) (hω : ω ∈ p.support)
    (hsat : satIndicator (Wφ ω₀) S Sbar = false)
    (hV_eq : maskRV Vφ S ω = maskRV Vφ S ω₀)
    (hVb_eq : maskRV Vbφ Sbar ω = maskRV Vbφ Sbar ω₀)
    (hW_eq : Wφ ω = Wφ ω₀) :
    Fφ ω = Fφ ω₀ := by
  have hnot : ¬ ((∀ i ∈ S, Wφ ω₀ i = 1) ∧ (∀ i ∈ Sbar, Wφ ω₀ i = 0)) := fun h ↦ by
    have h' := (satIndicator_eq_true_iff (Wφ ω₀) S Sbar).2 h
    rw [h'] at hsat; cases hsat
  rw [not_and_or] at hnot
  rcases hnot with hS | hSb
  · push Not at hS
    obtain ⟨i, hi, hwi⟩ := hS
    have hw0 : Wφ ω₀ i = 0 := by
      rcases fin_two_cases_sat (Wφ ω₀ i) with hz | ho
      · exact hz
      · exact absurd ho hwi
    have hwi_eq : Wφ ω i = 0 := by rw [hW_eq]; exact hw0
    have hv1 : Vφ ω i = Fφ ω := by rw [(hrel ω hω i).1, hwi_eq]; simp
    have hv2 : Vφ ω₀ i = Fφ ω₀ := by rw [(hrel ω₀ hω₀ i).1, hw0]; simp
    have hveq : Vφ ω i = Vφ ω₀ i := by
      have := congrFun hV_eq i
      simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq] at this
      exact this
    rw [← hv1, hveq, hv2]
  · push Not at hSb
    obtain ⟨i, hi, hwi⟩ := hSb
    have hw1 : Wφ ω₀ i = 1 := by
      rcases fin_two_cases_sat (Wφ ω₀ i) with hz | ho
      · exact absurd hz hwi
      · exact ho
    have hwi_eq : Wφ ω i = 1 := by rw [hW_eq]; exact hw1
    have hvb1 : Vbφ ω i = Fφ ω := by rw [(hrel ω hω i).2, hwi_eq]; simp
    have hvb2 : Vbφ ω₀ i = Fφ ω₀ := by rw [(hrel ω₀ hω₀ i).2, hw1]; simp
    have hvbeq : Vbφ ω i = Vbφ ω₀ i := by
      have := congrFun hVb_eq i
      simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq] at this
      exact this
    rw [← hvb1, hvbeq, hvb2]

private lemma predSw_sat_det {Ω : Type*} {k : ℕ} {p : PMF Ω}
    {Wφ Vφ Vbφ : Ω → Fin k → Fin 2} {Fφ : Ω → Fin 2}
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin k,
      Vφ ω i = (1 - Wφ ω i) * Fφ ω ∧ Vbφ ω i = Wφ ω i * Fφ ω)
    (S Sbar : Finset (Fin k))
    (y : (Fin k → Option (Fin 2)) × (Fin k → Option (Fin 2)) × (Fin k → Fin 2))
    (hy : ¬ (y.1 = maskZero S ∧ y.2.1 = maskZero Sbar ∧ satIndicator y.2.2 S Sbar = true)) :
    let Yφ := fun ω ↦ (maskRV Vφ S ω, maskRV Vbφ Sbar ω, Wφ ω)
    ∃ x₀ : Fin 2,
      p.map (fun ω ↦ (Fφ ω, Yφ ω)) (x₀, y) = p.map Yφ y ∧
      ∀ x, x ≠ x₀ → p.map (fun ω ↦ (Fφ ω, Yφ ω)) (x, y) = 0 := by
  intro Yφ
  by_cases hys : p.map Yφ y = 0
  · have hzero : ∀ x : Fin 2, p.map (fun ω ↦ (Fφ ω, Yφ ω)) (x, y) = 0 := fun x ↦ by
      by_contra hne
      obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
        (((p.map _).mem_support_iff _).2 hne)
      have hyw : p.map Yφ y ≠ 0 :=
        (Prod.mk.inj hωeq).2 ▸ support_map_of_mem_sat Yφ hω
      exact hyw hys
    exact ⟨0, by rw [hzero 0, hys], fun x _ ↦ hzero x⟩
  · obtain ⟨ω₀, hω₀, hy₀⟩ := (PMF.mem_support_map_iff _ p _).1
      (((p.map _).mem_support_iff _).2 hys)
    have hsat_false : satIndicator (Wφ ω₀) S Sbar = false := by
      by_contra hnt
      have hst : satIndicator (Wφ ω₀) S Sbar = true := Bool.eq_true_of_not_eq_false hnt
      have hm1 : maskRV Vφ S ω₀ = maskZero S := funext fun i ↦ by
        by_cases hi : i ∈ S
        · simp only [maskRV_apply, hi, ↓reduceIte, maskZero_def]
          rw [(hrel ω₀ hω₀ i).1, (satIndicator_eq_true_iff _ _ _).1 hst |>.1 i hi]; simp
        · simp [maskZero_def, hi]
      have hm2 : maskRV Vbφ Sbar ω₀ = maskZero Sbar := funext fun i ↦ by
        by_cases hi : i ∈ Sbar
        · simp only [maskRV_apply, hi, ↓reduceIte, maskZero_def]
          rw [(hrel ω₀ hω₀ i).2, (satIndicator_eq_true_iff _ _ _).1 hst |>.2 i hi]; simp
        · simp [maskZero_def, hi]
      exact hy ⟨by rw [← hy₀]; exact hm1, by rw [← hy₀]; exact hm2, by rw [← hy₀]; exact hst⟩
    have hsame : ∀ ω ∈ p.support, Yφ ω = y → Fφ ω = Fφ ω₀ := fun ω hω hyω ↦ by
      have htot := hyω.trans hy₀.symm
      exact predSw_sat_false_determines hrel S Sbar hω₀ hω hsat_false
        (congrArg Prod.fst htot) (congrArg (fun t ↦ t.2.1) htot)
        (congrArg (fun t ↦ t.2.2) htot)
    refine ⟨Fφ ω₀, ?_, fun x hne ↦ ?_⟩
    · rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        by_cases hyω : y = Yφ ω
        · simp [hyω, hsame ω hω hyω.symm]
        · have : (Fφ ω₀, y) ≠ (Fφ ω, Yφ ω) := fun heq ↦ hyω (Prod.mk.inj heq).2
          simp [hyω, this]
    · by_contra hnz
      obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
        (((p.map _).mem_support_iff _).2 hnz)
      exact hne ((Prod.mk.inj hωeq).1.symm.trans (hsame ω hω (Prod.mk.inj hωeq).2))

/-- Exact probability formula for $H(F \mid V_S, \bar{V}_{\bar{S}}, W^k)$ under $\mathrm{Sw}$
(`Section 4.3`, lines 697–722): conditional entropy equals $\mathbf{P}(\mathrm{sat}(W_\phi, S,
\bar{S}) = 1)$. -/
theorem predSw_sat {Ω αW αV αVb αF : Type*} [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {W : Ω → Fin k → αW} {V : Ω → Fin k → αV} {Vb : Ω → Fin k → αVb}
    {F : Ω → αF} {φF : αF → Fin 2} {φW : Fin k → αW → Fin 2}
    {φV : Fin k → αV → Fin 2} {φVb : Fin k → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iW : ∀ i : Fin k, ∀ x₁ ∈ (p.map fun ω ↦ W ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ W ω i).support, φW i x₁ = φW i x₂ → x₁ = x₂)
    (iV : ∀ i : Fin k, ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin k, ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hMI_WF : mutualInfoBits p W F = 0)
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin k,
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (S Sbar : Finset (Fin k)) :
    condEntropyBits p F (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, W ω)) =
      ∑ w ∈ Finset.univ.filter (fun w : Fin k → Fin 2 ↦ satIndicator w S Sbar = true),
        (p.map (fun ω i ↦ φW i (W ω i)) w).toReal := by
  classical
  let Wφ : Ω → Fin k → Fin 2 := fun ω i ↦ φW i (W ω i)
  let Vφ : Ω → Fin k → Fin 2 := fun ω i ↦ φV i (V ω i)
  let Vbφ : Ω → Fin k → Fin 2 := fun ω i ↦ φVb i (Vb ω i)
  let Fφ : Ω → Fin 2 := φF ∘ F
  have iW_tup : ∀ w₁ ∈ (p.map W).support, ∀ w₂ ∈ (p.map W).support,
      (fun i ↦ φW i (w₁ i)) = (fun i ↦ φW i (w₂ i)) → w₁ = w₂ := fun w₁ hw1 w₂ hw2 heq ↦ by
    obtain ⟨ω₁, hω1, rfl⟩ := (PMF.mem_support_map_iff W p w₁).1 hw1
    obtain ⟨ω₂, hω2, rfl⟩ := (PMF.mem_support_map_iff W p w₂).1 hw2
    ext i
    exact iW i _ (support_map_of_mem_sat (fun ω' ↦ W ω' i) hω1)
      _ (support_map_of_mem_sat (fun ω' ↦ W ω' i) hω2) (congrFun heq i)
  have hW_ce1 : condEntropyBits p W Wφ = 0 := condEntropyBits_eq_zero_of_support_inj_sat _ iW_tup
  have hW_ce2 : condEntropyBits p Wφ W = 0 := by
    change condEntropyBits p ((fun w i ↦ φW i (w i)) ∘ W) W = 0
    exact condEntropyBits_comp_self p (fun w i ↦ φW i (w i)) W
  have hF_ce1 : condEntropyBits p F Fφ = 0 := condEntropyBits_eq_zero_of_support_inj_sat _ iF
  have hF_ce2 : condEntropyBits p Fφ F = 0 := condEntropyBits_comp_self p φF F
  have hV_ce := maskRV_congr_support_inj V φV S iV
  have hVb_ce := maskRV_congr_support_inj Vb φVb Sbar iVb
  let Y : Ω → (Fin k → Option αV) × (Fin k → Option αVb) × (Fin k → αW) :=
    fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, W ω)
  let Yφ : Ω → (Fin k → Option (Fin 2)) × (Fin k → Option (Fin 2)) × (Fin k → Fin 2) :=
    fun ω ↦ (maskRV Vφ S ω, maskRV Vbφ Sbar ω, Wφ ω)
  have hY_ce1 : condEntropyBits p Y Yφ = 0 := by
    obtain ⟨g1, hg1⟩ := (condEntropyBits_eq_zero_iff_exists_fun p _ _).1 hV_ce.1
    obtain ⟨g2, hg2⟩ := (condEntropyBits_eq_zero_iff_exists_fun p _ _).1 hVb_ce.1
    obtain ⟨g3, hg3⟩ := (condEntropyBits_eq_zero_iff_exists_fun p W Wφ).1 hW_ce1
    exact (condEntropyBits_eq_zero_iff_exists_fun p Y Yφ).2
      ⟨fun y ↦ (g1 y.1, g2 y.2.1, g3 y.2.2), fun ω hω ↦
        Prod.ext (hg1 ω hω) (Prod.ext (hg2 ω hω) (hg3 ω hω))⟩
  have hY_ce2 : condEntropyBits p Yφ Y = 0 := by
    obtain ⟨g1, hg1⟩ := (condEntropyBits_eq_zero_iff_exists_fun p _ _).1 hV_ce.2
    obtain ⟨g2, hg2⟩ := (condEntropyBits_eq_zero_iff_exists_fun p _ _).1 hVb_ce.2
    obtain ⟨g3, hg3⟩ := (condEntropyBits_eq_zero_iff_exists_fun p Wφ W).1 hW_ce2
    exact (condEntropyBits_eq_zero_iff_exists_fun p Yφ Y).2
      ⟨fun y ↦ (g1 y.1, g2 y.2.1, g3 y.2.2), fun ω hω ↦
        Prod.ext (hg1 ω hω) (Prod.ext (hg2 ω hω) (hg3 ω hω))⟩
  have hcongr : condEntropyBits p F Y = condEntropyBits p Fφ Yφ :=
    condEntropyBits_congr_func_both hF_ce1 hF_ce2 hY_ce1 hY_ce2
  have hmi_WφFφ : mutualInfoBits p Wφ Fφ = 0 := by
    rw [mutualInfoBits_def, condMutualInfoBits_congr_func_left hW_ce2 hW_ce1,
      condMutualInfoBits_comm, condMutualInfoBits_congr_func_left hF_ce2 hF_ce1,
      condMutualInfoBits_comm, ← mutualInfoBits_def]
    exact hMI_WF
  have hWF_prod : ∀ (w : Fin k → Fin 2) (b : Fin 2),
      p.map (fun ω ↦ (Fφ ω, Wφ ω)) (b, w) = (2 : ℝ≥0∞)⁻¹ * p.map Wφ w := fun w b ↦ by
    have hmi := (mutualInfoBits_eq_zero_iff p Wφ Fφ).1 hmi_WφFφ w b
    have hswap : p.map (fun ω ↦ (Fφ ω, Wφ ω)) (b, w) =
        p.map (fun ω ↦ (Wφ ω, Fφ ω)) (w, b) := by
      rw [show (fun ω ↦ (Fφ ω, Wφ ω)) = Prod.swap ∘ (fun ω ↦ (Wφ ω, Fφ ω)) from rfl,
        ← PMF.map_comp, PMF.map_apply, tsum_eq_single (w, b)]
      · simp
      · rintro ⟨w', b'⟩ hne
        have : (b, w) ≠ (b', w') := fun heq ↦ hne (Prod.ext (Prod.mk.inj heq).2.symm
          (Prod.mk.inj heq).1.symm)
        simp [this]
    rw [hswap, hmi, hF_law, PMF.uniformFintype_apply, Fintype.card_fin, mul_comm]; rfl
  let P : (Fin k → Option (Fin 2)) × (Fin k → Option (Fin 2)) × (Fin k → Fin 2) → Prop :=
    fun y ↦ y.1 = maskZero S ∧ y.2.1 = maskZero Sbar ∧ satIndicator y.2.2 S Sbar = true
  have hY_eq : ∀ ω ∈ p.support, satIndicator (Wφ ω) S Sbar = true →
      Yφ ω = (maskZero S, maskZero Sbar, Wφ ω) := fun ω hω hsat ↦ by
    rw [satIndicator_eq_true_iff] at hsat
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) rfl)
    · by_cases hi : i ∈ S
      · dsimp only [Yφ, Vφ]; simp only [maskRV_apply, hi, ↓reduceIte, maskZero_def]
        dsimp only [Wφ] at hsat
        rw [(hrel ω hω i).1, hsat.1 i hi]; simp
      · dsimp only [Yφ, Vφ]; simp [maskZero_def, hi]
    · by_cases hi : i ∈ Sbar
      · dsimp only [Yφ, Vbφ]; simp only [maskRV_apply, hi, ↓reduceIte, maskZero_def]
        dsimp only [Wφ] at hsat
        rw [(hrel ω hω i).2, hsat.2 i hi]; simp
      · dsimp only [Yφ, Vbφ]; simp [maskZero_def, hi]
  have hDet : ∀ y, ¬ P y → ∃ x₀ : Fin 2,
      p.map (fun ω ↦ (Fφ ω, Yφ ω)) (x₀, y) = p.map Yφ y ∧
      ∀ x, x ≠ x₀ → p.map (fun ω ↦ (Fφ ω, Yφ ω)) (x, y) = 0 :=
    predSw_sat_det hrel S Sbar
  have hFair : ∀ y, P y →
      p.map (fun ω ↦ (Fφ ω, Yφ ω)) (0, y) = (2 : ℝ≥0∞)⁻¹ * p.map Yφ y ∧
      p.map (fun ω ↦ (Fφ ω, Yφ ω)) (1, y) = (2 : ℝ≥0∞)⁻¹ * p.map Yφ y := fun y hy ↦ by
    rcases y with ⟨mV, mVb, w⟩
    obtain ⟨rfl, rfl, hsat⟩ := hy
    have hY_eq_w : ∀ b : Fin 2,
        p.map (fun ω ↦ (Fφ ω, Yφ ω)) (b, (maskZero S, maskZero Sbar, w)) =
          p.map (fun ω ↦ (Fφ ω, Wφ ω)) (b, w) := fun b ↦ by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        by_cases hw : (b, w) = (Fφ ω, Wφ ω)
        · obtain ⟨hb, hww⟩ := Prod.mk.inj hw
          have hye := hY_eq ω hω (hww ▸ hsat)
          have hfull : (b, (maskZero S, maskZero Sbar, w)) = (Fφ ω, Yφ ω) :=
            Prod.ext hb (by rw [hye, hww])
          simp [hw, hfull]
        · have hne : (b, (maskZero S, maskZero Sbar, w)) ≠ (Fφ ω, Yφ ω) := fun heq ↦ hw <|
            Prod.ext (Prod.mk.inj heq).1 (congrArg (fun t ↦ t.2.2) (Prod.mk.inj heq).2)
          simp [hw, hne]
    have hY_w : p.map Yφ (maskZero S, maskZero Sbar, w) = p.map Wφ w := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        by_cases hw : w = Wφ ω
        · have hye := hY_eq ω hω (hw ▸ hsat)
          simp [hw, hye]
        · have hne : (maskZero S, maskZero Sbar, w) ≠ Yφ ω :=
            fun heq ↦ hw (congrArg (fun t ↦ t.2.2) heq)
          simp [hw, hne]
    rw [hY_eq_w 0, hY_eq_w 1, hY_w]
    exact ⟨hWF_prod w 0, hWF_prod w 1⟩
  rw [hcongr, condEntropyBits_finTwo_eq_sum p Fφ Yφ P hDet hFair]
  refine Finset.sum_bij (fun y _ ↦ y.2.2) (fun y hy ↦ ?_) (fun a ha b hb heq ↦ ?_)
    (fun w hw ↦ ?_) (fun y hy ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.2.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Prod.ext (ha.1.trans hb.1.symm) (Prod.ext (ha.2.1.trans hb.2.1.symm) heq)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨(maskZero S, maskZero Sbar, w),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl, hw⟩, rfl⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have heq_y : y = (maskZero S, maskZero Sbar, y.2.2) :=
      Prod.ext hy.1 (Prod.ext hy.2.1 rfl)
    have hmap_eq : p.map Yφ y = p.map Wφ y.2.2 := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        by_cases hw : y.2.2 = Wφ ω
        · have hye := hY_eq ω hω (hw ▸ hy.2.2)
          have hyω : y = Yφ ω := heq_y.trans (by rw [hye, hw])
          rw [ite_eq_left hyω, ite_eq_left hw]
        · have hne : y ≠ Yφ ω := fun heq ↦ hw (congrArg (fun t ↦ t.2.2) heq)
          simp [hw, hne]
    rw [hmap_eq]

/-- Singleton specialization (`\label{cor:sat}`, line 725): conditioning on the exact mask matching
a single bit-vector `w : Fin k → Fin 2` yields `P(W_φ = w)`. -/
theorem cor_sat {Ω αW αV αVb αF : Type*} [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {W : Ω → Fin k → αW} {V : Ω → Fin k → αV} {Vb : Ω → Fin k → αVb}
    {F : Ω → αF} {φF : αF → Fin 2} {φW : Fin k → αW → Fin 2}
    {φV : Fin k → αV → Fin 2} {φVb : Fin k → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iW : ∀ i : Fin k, ∀ x₁ ∈ (p.map fun ω ↦ W ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ W ω i).support, φW i x₁ = φW i x₂ → x₁ = x₂)
    (iV : ∀ i : Fin k, ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin k, ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hMI_WF : mutualInfoBits p W F = 0)
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin k,
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (w : Fin k → Fin 2) :
    condEntropyBits p F (fun ω ↦
      (maskRV V (Finset.univ.filter fun i ↦ w i = 1) ω,
       maskRV Vb (Finset.univ.filter fun i ↦ w i = 0) ω, W ω)) =
      (p.map (fun ω i ↦ φW i (W ω i)) w).toReal := by
  let S := Finset.univ.filter fun i : Fin k ↦ w i = 1
  let Sbar := Finset.univ.filter fun i : Fin k ↦ w i = 0
  rw [predSw_sat iF iW iV iVb hF_law hMI_WF hrel S Sbar]
  have hfilt : Finset.univ.filter (fun w' : Fin k → Fin 2 ↦ satIndicator w' S Sbar = true) =
      {w} := by
    ext w'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      satIndicator_eq_true_iff, S, Sbar]
    constructor
    · rintro ⟨h1, h0⟩
      ext i
      rcases fin_two_cases_sat (w i) with hi | hi
      · rw [hi, h0 i hi]
      · rw [hi, h1 i hi]
    · intro heq; subst heq; exact ⟨fun i hi ↦ hi, fun i hi ↦ hi⟩
  rw [hfilt, Finset.sum_singleton]

end PredSwSatSection

/-! ### Section 2: Label Set $T_{k+1}$ and Color Predicates $\mathrm{Col}$ and $\mathrm{Col}'$ -/

section ColorPredicates

/-- Valid label bit-vectors $T_{k+1} \subseteq \{0, 1\}^{k+1}$ (`Section 4.3`, lines 730–735):
exactly one coordinate `j : Fin k` differs from the sign bit `Fin.last k`. -/
def IsValidLabelBitVec {k : ℕ} (w : Fin (k + 1) → Fin 2) : Prop :=
  ∃! j : Fin k, w j.castSucc ≠ w (Fin.last k)

/-- Definitional unfolding of `IsValidLabelBitVec`. -/
lemma isValidLabelBitVec_def {k : ℕ} (w : Fin (k + 1) → Fin 2) :
    IsValidLabelBitVec w = (∃! j : Fin k, w j.castSucc ≠ w (Fin.last k)) := by
  unfold IsValidLabelBitVec; rfl

/-- Decidable instance for `IsValidLabelBitVec`. -/
noncomputable instance instDecidableIsValidLabelBitVec {k : ℕ} :
    DecidablePred (@IsValidLabelBitVec k) :=
  fun _ ↦ Classical.propDecidable _

/-- Exponential-size color predicate $\mathrm{Col}(W^{k+1}, V^{k+1}, \bar{V}^{k+1}, F)$
(`Section 4.3`, lines 738–740): requires `predSw` plus zero conditional entropy of `F` on every
`w ∉ T_{k+1}`. -/
def predCol {Ω β αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p : PMF Ω) (B : Ω → β) (W : Ω → Fin (k + 1) → αW)
    (V : Ω → Fin (k + 1) → αV) (Vb : Ω → Fin (k + 1) → αVb) (F : Ω → αF) : Prop :=
  predSw p B W V Vb F ∧
  ∀ w : Fin (k + 1) → Fin 2, ¬ IsValidLabelBitVec w →
    condEntropyBits p F (fun ω ↦
      (maskRV V (Finset.univ.filter fun i ↦ w i = 1) ω,
       maskRV Vb (Finset.univ.filter fun i ↦ w i = 0) ω, W ω)) = 0

/-- Definitional unfolding of `predCol`. -/
lemma predCol_def {Ω β αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p : PMF Ω) (B : Ω → β) (W : Ω → Fin (k + 1) → αW)
    (V : Ω → Fin (k + 1) → αV) (Vb : Ω → Fin (k + 1) → αVb) (F : Ω → αF) :
    predCol p B W V Vb F =
      (predSw p B W V Vb F ∧
      ∀ w : Fin (k + 1) → Fin 2, ¬ IsValidLabelBitVec w →
        condEntropyBits p F (fun ω ↦
          (maskRV V (Finset.univ.filter fun i ↦ w i = 1) ω,
           maskRV Vb (Finset.univ.filter fun i ↦ w i = 0) ω, W ω)) = 0) := by
  unfold predCol; rfl

/-- Polynomial-size color predicate $\mathrm{Col}'(W^{k+1}, V^{k+1}, \bar{V}^{k+1}, F)$
(`Section 4.3`, lines 760–765): forbids `≥ 2` ones when `w_last = 0`, `≥ 2` zeros when
`w_last = 1`, `1^{k+1}`, and `0^{k+1}`. -/
def predCol' {Ω β αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p : PMF Ω) (B : Ω → β) (W : Ω → Fin (k + 1) → αW)
    (V : Ω → Fin (k + 1) → αV) (Vb : Ω → Fin (k + 1) → αVb) (F : Ω → αF) : Prop :=
  predSw p B W V Vb F ∧
  (∀ i j : Fin k, i < j →
    condEntropyBits p F (fun ω ↦
      (maskRV V {i.castSucc, j.castSucc} ω, maskRV Vb {Fin.last k} ω, W ω)) = 0) ∧
  (∀ i j : Fin k, i < j →
    condEntropyBits p F (fun ω ↦
      (maskRV V {Fin.last k} ω, maskRV Vb {i.castSucc, j.castSucc} ω, W ω)) = 0) ∧
  condEntropyBits p F (fun ω ↦ (maskRV V Finset.univ ω, maskRV Vb ∅ ω, W ω)) = 0 ∧
  condEntropyBits p F (fun ω ↦ (maskRV V ∅ ω, maskRV Vb Finset.univ ω, W ω)) = 0

/-- Definitional unfolding of `predCol'`. -/
lemma predCol'_def {Ω β αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p : PMF Ω) (B : Ω → β) (W : Ω → Fin (k + 1) → αW)
    (V : Ω → Fin (k + 1) → αV) (Vb : Ω → Fin (k + 1) → αVb) (F : Ω → αF) :
    predCol' p B W V Vb F =
      (predSw p B W V Vb F ∧
      (∀ i j : Fin k, i < j →
        condEntropyBits p F (fun ω ↦
          (maskRV V {i.castSucc, j.castSucc} ω, maskRV Vb {Fin.last k} ω, W ω)) = 0) ∧
      (∀ i j : Fin k, i < j →
        condEntropyBits p F (fun ω ↦
          (maskRV V {Fin.last k} ω, maskRV Vb {i.castSucc, j.castSucc} ω, W ω)) = 0) ∧
      condEntropyBits p F (fun ω ↦ (maskRV V Finset.univ ω, maskRV Vb ∅ ω, W ω)) = 0 ∧
      condEntropyBits p F (fun ω ↦ (maskRV V ∅ ω, maskRV Vb Finset.univ ω, W ω)) = 0) := by
  unfold predCol'; rfl

private lemma maskRV_comp {Ω Ω' α : Type*} {k : ℕ} (V : Ω → Fin k → α) (S : Finset (Fin k))
    (π : Ω' → Ω) : maskRV (V ∘ π) S = maskRV V S ∘ π := by
  ext ω' i; simp

private lemma condEntropyBits_mask_comp_map {Ω Ω' αW αV αVb αF : Type*}
    [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (F : Ω → αF) (V : Ω → Fin k → αV) (Vb : Ω → Fin k → αVb) (W : Ω → Fin k → αW)
    (S Sbar : Finset (Fin k)) :
    condEntropyBits p' (F ∘ π)
        (fun ω' ↦ (maskRV (V ∘ π) S ω', maskRV (Vb ∘ π) Sbar ω', (W ∘ π) ω')) = 0 ↔
      condEntropyBits p F (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, W ω)) = 0 := by
  rw [maskRV_comp, maskRV_comp]
  exact condEntropyBits_comp_map_eq_zero hπ F (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, W ω))

/-- Measure-preserving pullback invariance of `predCol'`. -/
theorem predCol'_comp_map {Ω Ω' β αW αV αVb αF : Type*} [Fintype Ω] [Fintype Ω']
    [Fintype β] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω')
    {B : Ω → β} {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV}
    {Vb : Ω → Fin (k + 1) → αVb} {F : Ω → αF} (h : predCol' p B W V Vb F) :
    predCol' p' (B ∘ π) (W ∘ π) (V ∘ π) (Vb ∘ π) (F ∘ π) := by
  rw [predCol'_def] at h ⊢
  rcases h with ⟨hSw, h1, h2, h3, h4⟩
  refine ⟨predSw_comp_map hπ hle hSw,
    fun i j hij ↦ (condEntropyBits_mask_comp_map hπ F V Vb W _ _).2 (h1 i j hij),
    fun i j hij ↦ (condEntropyBits_mask_comp_map hπ F V Vb W _ _).2 (h2 i j hij),
    (condEntropyBits_mask_comp_map hπ F V Vb W _ _).2 h3,
    (condEntropyBits_mask_comp_map hπ F V Vb W _ _).2 h4⟩

/-- Coordinatewise injective post-composition invariance of `predCol'`. -/
theorem predCol'_comp_inj {Ω β β' αW αW' αV αV' αVb αVb' αF αF' : Type*}
    [Fintype Ω] [Fintype β] [Fintype β'] [Fintype αW] [Fintype αW']
    [Fintype αV] [Fintype αV'] [Fintype αVb] [Fintype αVb'] [Fintype αF] [Fintype αF']
    {k : ℕ} {p : PMF Ω} {B : Ω → β} {W : Ω → Fin (k + 1) → αW}
    {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb} {F : Ω → αF}
    (h : predCol' p B W V Vb F)
    {fB : β → β'} {fW : αW → αW'} {fV : αV → αV'} {fVb : αVb → αVb'} {fF : αF → αF'}
    (hfB : Function.Injective fB) (hfW : Function.Injective fW)
    (hfV : Function.Injective fV) (hfVb : Function.Injective fVb)
    (hfF : Function.Injective fF) :
    predCol' p (fB ∘ B) (fun ω i ↦ fW (W ω i)) (fun ω i ↦ fV (V ω i))
      (fun ω i ↦ fVb (Vb ω i)) (fF ∘ F) := by
  rw [predCol'_def] at h ⊢
  rcases h with ⟨hSw, h1, h2, h3, h4⟩
  have hinjMaskV : Function.Injective (fun (m : Fin (k + 1) → Option αV) i ↦
      Option.map fV (m i)) := fun _ _ heq ↦ funext fun i ↦ Option.map_injective hfV (congrFun heq i)
  have hinjMaskVb : Function.Injective (fun (m : Fin (k + 1) → Option αVb) i ↦
      Option.map fVb (m i)) := fun _ _ heq ↦
    funext fun i ↦ Option.map_injective hfVb (congrFun heq i)
  have hinjW : Function.Injective (fun (w : Fin (k + 1) → αW) i ↦ fW (w i)) :=
    fun _ _ heq ↦ funext fun i ↦ hfW (congrFun heq i)
  have htr : ∀ (S Sbar : Finset (Fin (k + 1))),
      condEntropyBits p F (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, W ω)) = 0 →
      condEntropyBits p (fF ∘ F) (fun ω ↦
        (maskRV (fun ω i ↦ fV (V ω i)) S ω,
         maskRV (fun ω i ↦ fVb (Vb ω i)) Sbar ω, fun i ↦ fW (W ω i))) = 0 := fun S Sbar hce ↦ by
    let g := fun t : (Fin (k + 1) → Option αV) × (Fin (k + 1) → Option αVb) ×
        (Fin (k + 1) → αW) ↦
      ((fun i ↦ Option.map fV (t.1 i)), (fun i ↦ Option.map fVb (t.2.1 i)),
       (fun i ↦ fW (t.2.2 i)))
    have hg : Function.Injective g :=
      hinjMaskV.prodMap (hinjMaskVb.prodMap hinjW)
    have hcomp : (fun ω ↦ (maskRV (fun ω i ↦ fV (V ω i)) S ω,
        maskRV (fun ω i ↦ fVb (Vb ω i)) Sbar ω, fun i ↦ fW (W ω i))) =
        g ∘ (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, W ω)) := by
      ext ω : 1
      refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) rfl)
      · by_cases hi : i ∈ S <;> simp [g, hi]
      · by_cases hi : i ∈ Sbar <;> simp [g, hi]
    rw [hcomp, condEntropyBits_comp_inj_right p (fF ∘ F) _ hg,
      condEntropyBits_comp_inj_left p F _ hfF]
    exact hce
  exact ⟨predSw_comp_inj hSw hfB hfW hfV hfVb hfF,
    fun i j hij ↦ htr _ _ (h1 i j hij), fun i j hij ↦ htr _ _ (h2 i j hij),
    htr _ _ h3, htr _ _ h4⟩

private lemma not_isValidLabelBitVec_cases {k : ℕ} (w : Fin (k + 1) → Fin 2)
    (hw : ¬ IsValidLabelBitVec w) :
    (w (Fin.last k) = 0 ∧
      ((∃ i j : Fin k, i < j ∧ w i.castSucc = 1 ∧ w j.castSucc = 1) ∨
       ∀ m : Fin (k + 1), w m = 0)) ∨
    (w (Fin.last k) = 1 ∧
      ((∃ i j : Fin k, i < j ∧ w i.castSucc = 0 ∧ w j.castSucc = 0) ∨
       ∀ m : Fin (k + 1), w m = 1)) := by
  classical
  let diff := Finset.univ.filter fun j : Fin k ↦ w j.castSucc ≠ w (Fin.last k)
  have hnot1 : diff.card ≠ 1 := by
    intro hc
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hc
    refine hw ⟨j, ?_, fun j' hj' ↦ ?_⟩
    · have : j ∈ diff := by rw [hj]; exact Finset.mem_singleton_self j
      exact (Finset.mem_filter.1 this).2
    · have : j' ∈ diff := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj'⟩
      rw [hj, Finset.mem_singleton] at this
      exact this
  rcases fin_two_cases_sat (w (Fin.last k)) with hlast | hlast
  · left
    refine ⟨hlast, ?_⟩
    by_cases hc0 : diff.card = 0
    · right
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hc0
      intro m
      by_cases hm : m.1 < k
      · have hj := hc0 ⟨m.1, hm⟩
        simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and, hlast] at hj
        push Not at hj; exact hj
      · have hml : m = Fin.last k :=
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp m.isLt) (not_lt.mp hm))
        rw [hml, hlast]
    · left
      have hgt : 1 < diff.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hgt
      have ha1 : w a.castSucc = 1 := by
        have := (Finset.mem_filter.1 ha).2; rw [hlast] at this
        generalize hz : w a.castSucc = z at this ⊢; fin_cases z <;> simp_all
      have hb1 : w b.castSucc = 1 := by
        have := (Finset.mem_filter.1 hb).2; rw [hlast] at this
        generalize hz : w b.castSucc = z at this ⊢; fin_cases z <;> simp_all
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨a, b, hlt, ha1, hb1⟩
      · exact ⟨b, a, hlt, hb1, ha1⟩
  · right
    refine ⟨hlast, ?_⟩
    by_cases hc0 : diff.card = 0
    · right
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hc0
      intro m
      by_cases hm : m.1 < k
      · have hj := hc0 ⟨m.1, hm⟩
        simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and, hlast] at hj
        push Not at hj; exact hj
      · have hml : m = Fin.last k :=
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp m.isLt) (not_lt.mp hm))
        rw [hml, hlast]
    · left
      have hgt : 1 < diff.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hgt
      have ha0 : w a.castSucc = 0 := by
        have := (Finset.mem_filter.1 ha).2; rw [hlast] at this
        generalize hz : w a.castSucc = z at this ⊢; fin_cases z <;> simp_all
      have hb0 : w b.castSucc = 0 := by
        have := (Finset.mem_filter.1 hb).2; rw [hlast] at this
        generalize hz : w b.castSucc = z at this ⊢; fin_cases z <;> simp_all
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨a, b, hlt, ha0, hb0⟩
      · exact ⟨b, a, hlt, hb0, ha0⟩

/-- Equivalence $\mathrm{Col}'(W^{k+1}, V^{k+1}, \bar{V}^{k+1}, F) \iff
\mathrm{Col}(W^{k+1}, V^{k+1}, \bar{V}^{k+1}, F)$ (`Section 4.3`, lines 745–766). -/
theorem predCol'_iff_predCol {Ω β αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2)
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV}
    {Vb : Ω → Fin (k + 1) → αVb} {F : Ω → αF} :
    predCol' p B W V Vb F ↔ predCol p B W V Vb F := by
  classical
  constructor
  · intro hcol'
    rw [predCol'_def] at hcol'
    rcases hcol' with ⟨hSw, h1, h2, h3, h4⟩
    obtain ⟨φF, φW, φV, φVb, iF, iW, iV, iVb, hF_law, _, hMI_WF, hrel⟩ :=
      predSw_sound (Nat.succ_pos k) hBc hSw
    have hsat_zero : ∀ S Sbar,
        condEntropyBits p F (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, W ω)) = 0 →
        ∀ w, satIndicator w S Sbar = true →
          (p.map (fun ω i ↦ φW i (W ω i)) w).toReal = 0 := fun S Sbar hce w hw ↦ by
      rw [predSw_sat iF iW iV iVb hF_law hMI_WF hrel S Sbar] at hce
      exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).1
        hce w (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)
    refine ⟨hSw, fun w hw ↦ ?_⟩
    rw [cor_sat iF iW iV iVb hF_law hMI_WF hrel w]
    rcases not_isValidLabelBitVec_cases w hw with
      ⟨hlast, ⟨i, j, hij, hi, hj⟩ | hall⟩ |
      ⟨hlast, ⟨i, j, hij, hi, hj⟩ | hall⟩
    · refine hsat_zero {i.castSucc, j.castSucc} {Fin.last k} (h1 i j hij) w ?_
      rw [satIndicator_eq_true_iff]
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
      · rw [Finset.mem_singleton] at hm; subst hm; exact hlast
    · refine hsat_zero ∅ Finset.univ h4 w ?_
      rw [satIndicator_eq_true_iff]
      exact ⟨fun _ hm ↦ absurd hm (Finset.notMem_empty _), fun m _ ↦ hall m⟩
    · refine hsat_zero {Fin.last k} {i.castSucc, j.castSucc} (h2 i j hij) w ?_
      rw [satIndicator_eq_true_iff]
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · rw [Finset.mem_singleton] at hm; subst hm; exact hlast
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
    · refine hsat_zero Finset.univ ∅ h3 w ?_
      rw [satIndicator_eq_true_iff]
      exact ⟨fun m _ ↦ hall m, fun _ hm ↦ absurd hm (Finset.notMem_empty _)⟩
  · intro hcol
    rw [predCol_def] at hcol
    rcases hcol with ⟨hSw, hbad⟩
    obtain ⟨φF, φW, φV, φVb, iF, iW, iV, iVb, hF_law, _, hMI_WF, hrel⟩ :=
      predSw_sound (Nat.succ_pos k) hBc hSw
    have hw_zero : ∀ w : Fin (k + 1) → Fin 2, ¬ IsValidLabelBitVec w →
        (p.map (fun ω i ↦ φW i (W ω i)) w).toReal = 0 := fun w hw ↦ by
      have h0 := hbad w hw
      rwa [cor_sat iF iW iV iVb hF_law hMI_WF hrel w] at h0
    have hsat_of : ∀ S Sbar : Finset (Fin (k + 1)),
        (∀ w, satIndicator w S Sbar = true → ¬ IsValidLabelBitVec w) →
        condEntropyBits p F (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, W ω)) = 0 :=
      fun S Sbar hbadSat ↦ by
        rw [predSw_sat iF iW iV iVb hF_law hMI_WF hrel S Sbar]
        refine Finset.sum_eq_zero fun w hw ↦ ?_
        exact hw_zero w (hbadSat w (Finset.mem_filter.1 hw).2)
    refine ⟨hSw, fun i j hij ↦ hsat_of _ _ fun w hsat hval ↦ ?_,
      fun i j hij ↦ hsat_of _ _ fun w hsat hval ↦ ?_,
      hsat_of _ _ fun w hsat hval ↦ ?_, hsat_of _ _ fun w hsat hval ↦ ?_⟩
    · rw [satIndicator_eq_true_iff] at hsat
      have h1i : w i.castSucc = 1 := hsat.1 _ (Finset.mem_insert_self _ _)
      have h1j : w j.castSucc = 1 :=
        hsat.1 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h0l : w (Fin.last k) = 0 := hsat.2 _ (Finset.mem_singleton_self _)
      obtain ⟨_, _, huniq⟩ := hval
      have e1 := huniq i (by simp [h1i, h0l])
      have e2 := huniq j (by simp [h1j, h0l])
      exact hij.ne (e1.trans e2.symm)
    · rw [satIndicator_eq_true_iff] at hsat
      have h1l : w (Fin.last k) = 1 := hsat.1 _ (Finset.mem_singleton_self _)
      have h0i : w i.castSucc = 0 := hsat.2 _ (Finset.mem_insert_self _ _)
      have h0j : w j.castSucc = 0 :=
        hsat.2 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      obtain ⟨_, _, huniq⟩ := hval
      have e1 := huniq i (by simp [h0i, h1l])
      have e2 := huniq j (by simp [h0j, h1l])
      exact hij.ne (e1.trans e2.symm)
    · rw [satIndicator_eq_true_iff] at hsat
      obtain ⟨j, hj, _⟩ := hval
      exact hj ((hsat.1 j.castSucc (Finset.mem_univ _)).trans
        (hsat.1 (Fin.last k) (Finset.mem_univ _)).symm)
    · rw [satIndicator_eq_true_iff] at hsat
      obtain ⟨j, hj, _⟩ := hval
      exact hj ((hsat.2 j.castSucc (Finset.mem_univ _)).trans
        (hsat.2 (Fin.last k) (Finset.mem_univ _)).symm)

/-- Soundness of $\mathrm{Col}(W^{k+1}, V^{k+1}, \bar{V}^{k+1}, F)$ (`Section 4.3`, line 743):
every support outcome of `W` encodes a valid label bit-vector in $T_{k+1}$. -/
theorem predCol_sound {Ω β αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2)
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV}
    {Vb : Ω → Fin (k + 1) → αVb} {F : Ω → αF}
    (h : predCol p B W V Vb F) :
    ∃ (φF : αF → Fin 2) (φW : Fin (k + 1) → αW → Fin 2)
      (φV : Fin (k + 1) → αV → Fin 2) (φVb : Fin (k + 1) → αVb → Fin 2),
      (∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂) ∧
      (∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ W ω i).support,
        ∀ x₂ ∈ (p.map fun ω ↦ W ω i).support, φW i x₁ = φW i x₂ → x₁ = x₂) ∧
      (∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
        ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂) ∧
      (∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
        ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂) ∧
      p.map (φF ∘ F) = PMF.uniformFintype (Fin 2) ∧
      (∀ i : Fin (k + 1), p.map (fun ω ↦ φW i (W ω i)) = PMF.uniformFintype (Fin 2)) ∧
      mutualInfoBits p W F = 0 ∧
      (∀ ω ∈ p.support, ∀ i : Fin (k + 1),
        φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
        φVb i (Vb ω i) = φW i (W ω i) * φF (F ω)) ∧
      (∀ ω ∈ p.support, IsValidLabelBitVec fun i ↦ φW i (W ω i)) := by
  rw [predCol_def] at h
  rcases h with ⟨hSw, hbad⟩
  obtain ⟨φF, φW, φV, φVb, iF, iW, iV, iVb, hF_law, hW_law, hMI_WF, hrel⟩ :=
    predSw_sound (Nat.succ_pos k) hBc hSw
  refine ⟨φF, φW, φV, φVb, iF, iW, iV, iVb, hF_law, hW_law, hMI_WF, hrel, fun ω hω ↦ ?_⟩
  by_contra hnv
  have h0 := hbad _ hnv
  rw [cor_sat iF iW iV iVb hF_law hMI_WF hrel _] at h0
  have hnz : p.map (fun ω' i ↦ φW i (W ω' i)) (fun i ↦ φW i (W ω i)) ≠ 0 :=
    support_map_of_mem_sat (fun ω' i ↦ φW i (W ω' i)) hω
  have hpos := ENNReal.toReal_pos hnz ((p.map _).apply_ne_top _)
  linarith

/-- Soundness of $\mathrm{Col}'(W^{k+1}, V^{k+1}, \bar{V}^{k+1}, F)$ via `predCol'_iff_predCol`. -/
theorem predCol'_sound {Ω β αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2)
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV}
    {Vb : Ω → Fin (k + 1) → αVb} {F : Ω → αF}
    (h : predCol' p B W V Vb F) :
    ∃ (φF : αF → Fin 2) (φW : Fin (k + 1) → αW → Fin 2)
      (φV : Fin (k + 1) → αV → Fin 2) (φVb : Fin (k + 1) → αVb → Fin 2),
      (∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂) ∧
      (∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ W ω i).support,
        ∀ x₂ ∈ (p.map fun ω ↦ W ω i).support, φW i x₁ = φW i x₂ → x₁ = x₂) ∧
      (∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
        ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂) ∧
      (∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
        ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂) ∧
      p.map (φF ∘ F) = PMF.uniformFintype (Fin 2) ∧
      (∀ i : Fin (k + 1), p.map (fun ω ↦ φW i (W ω i)) = PMF.uniformFintype (Fin 2)) ∧
      mutualInfoBits p W F = 0 ∧
      (∀ ω ∈ p.support, ∀ i : Fin (k + 1),
        φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
        φVb i (Vb ω i) = φW i (W ω i) * φF (F ω)) ∧
      (∀ ω ∈ p.support, IsValidLabelBitVec fun i ↦ φW i (W ω i)) :=
  predCol_sound hBc ((predCol'_iff_predCol hBc).1 h)

end ColorPredicates

end Papers.arxiv_2408_02550
