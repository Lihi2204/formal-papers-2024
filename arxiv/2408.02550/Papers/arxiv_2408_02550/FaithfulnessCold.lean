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

public import Papers.arxiv_2408_02550.PredicatesTorusLift
public import Papers.arxiv_2408_02550.DisjointCIPoly
public import Papers.arxiv_2408_02550.PredicatesCoupling

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs
import all Papers.arxiv_2408_02550.PredicatesBasic
import all Papers.arxiv_2408_02550.PredicatesEdges
import all Papers.arxiv_2408_02550.PredicatesLabels
import all Papers.arxiv_2408_02550.PredicatesOtori
import all Papers.arxiv_2408_02550.PredicatesTorusDefs

/-!
# Faithfulness Addenda II: Completeness and Equivalences for $\mathrm{Cold}$ (`Section 4.4`)

Formalizes the constructive completeness and full bidirectional equivalences for the edge
constraint lemmas `lemma_cold1_if`/`iff`, `lemma_cold2_if`/`iff`, `lemma_cold3_if`/`iff`
(`Section 4.4`, lines 802–816) and their coupling-model specializations via `satKernel_coupling`.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

private lemma fin_two_cases_addenda (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private structure ColdBasis {Ω β γ αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ} (p : PMF Ω) (B : Ω → β)
    (X : Ω → γ) (W : Ω → Fin (k + 1) → αW) (V : Ω → Fin (k + 1) → αV)
    (Vb : Ω → Fin (k + 1) → αVb) (F : Ω → αF) (φF : αF → Fin 2)
    (φW : Fin (k + 1) → αW → Fin 2) (φV : Fin (k + 1) → αV → Fin 2)
    (φVb : Fin (k + 1) → αVb → Fin 2) (wFun : γ → Fin (k + 1) → Fin 2) : Prop where
  hBc : supportCardRV p B = 2
  hCold : predCold p B X W V Vb F
  iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂
  iV : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
    ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂
  iVb : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
    ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂
  hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2)
  hrel : ∀ ω ∈ p.support, ∀ i : Fin (k + 1),
    φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧ φVb i (Vb ω i) = φW i (W ω i) * φF (F ω)
  hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω)


/-! ### Part 3b: Completeness and Equivalences for `cold1/2/3` (`Section 4.4`, lines 802–816) -/

section ColdCompleteness

private lemma predSatBase_lift_from_U0 {Ω₀ β αE αV αVb αF : Type*} [Fintype Ω₀] [Fintype β]
    [Fintype αE] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ} {p₀ : PMF Ω₀} {B₀ : Ω₀ → β}
    (hB₀ : IsUniformOnSupport p₀ B₀) (hBc₀ : supportCardRV p₀ B₀ = 2) {kU : ℕ} [NeZero kU]
    (rk : UnifRatParams kU) (rk1 : UnifRatParams (kU + 1)) (S Sbar : Finset (Fin k))
    (E₀ : Ω₀ → αE) (V₀ : Ω₀ → Fin k → αV) (Vb₀ : Ω₀ → Fin k → αVb) (F₀ : Ω₀ → αF)
    (U₀ : Ω₀ → Fin kU) (hU₀_law : p₀.map U₀ = PMF.uniformFintype (Fin kU))
    (hMI₀ : mutualInfoBits p₀ U₀ (fun ω ↦ (E₀ ω, maskRV V₀ S ω, maskRV Vb₀ Sbar ω)) = 0)
    (hCE₀ : condEntropyBits p₀ F₀ (fun ω ↦ (maskRV V₀ S ω, maskRV Vb₀ Sbar ω, E₀ ω, U₀ ω)) = 0) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predSatBase (prodPMF p₀ (PMF.uniformFintype Aux)) (B₀ ∘ Prod.fst) kU rk rk1 S Sbar
        (E₀ ∘ Prod.fst) (fun z ↦ V₀ z.1) (fun z ↦ Vb₀ z.1) (F₀ ∘ Prod.fst) := by
  classical
  have hU₀_unif : IsUniformOnSupport p₀ U₀ := by
    rw [isUniformOnSupport_def]; refine ⟨(kU : ℝ≥0∞)⁻¹, fun u _ ↦ ?_⟩
    rw [hU₀_law, PMF.uniformFintype_apply, Fintype.card_fin]
  have hU₀_card : supportCardRV p₀ U₀ = kU := by
    rw [supportCardRV_def]
    have himg : (@Finset.image Ω₀ (Fin kU) (Classical.decEq _) U₀
        (@Finset.filter Ω₀ (fun ω ↦ p₀ ω ≠ 0) (Classical.decPred _) Finset.univ)) =
        Finset.univ := by
      ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨ω, hω, hωu⟩ := (PMF.mem_support_map_iff U₀ p₀ u).1
        (((p₀.map U₀).mem_support_iff u).2 (by rw [hU₀_law, PMF.uniformFintype_apply]; simp))
      exact ⟨ω, (p₀.mem_support_iff ω).1 hω, hωu⟩
    rw [himg]; exact Finset.card_fin kU
  obtain ⟨Aux, hFinA, hNEA, hUK⟩ := predUnifK_lift hB₀ hBc₀ kU rk rk1 hU₀_unif hU₀_card
  have hfst : (prodPMF p₀ (PMF.uniformFintype Aux)).map Prod.fst = p₀ := prodPMF_map_fst p₀ _
  have hle : kU ≤ Fintype.card (Ω₀ × Aux) := by
    have hsurj : Function.Surjective (U₀ ∘ Prod.fst : Ω₀ × Aux → Fin kU) := fun u ↦ by
      have hu : (prodPMF p₀ (PMF.uniformFintype Aux)).map (U₀ ∘ Prod.fst) u ≠ 0 := by
        rw [← PMF.map_comp, hfst, hU₀_law, PMF.uniformFintype_apply]; simp
      obtain ⟨z, _, hz⟩ :=
        (PMF.mem_support_map_iff _ _ u).1 (((PMF.map _ _).mem_support_iff u).2 hu)
      exact ⟨z, hz⟩
    simpa [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj
  let eU : Fin kU → Fin (Fintype.card (Ω₀ × Aux)) := Fin.castLE hle
  have heU : Function.Injective eU := Fin.castLE_injective hle
  have hCard : supportCardRV (prodPMF p₀ (PMF.uniformFintype Aux)) (eU ∘ U₀ ∘ Prod.fst) = kU :=
    (supportCardRV_comp_inj_map _ (U₀ ∘ Prod.fst) heU).trans
      ((supportCardRV_comp_map hfst U₀).trans hU₀_card)
  have hmV : maskRV (fun z : Ω₀ × Aux ↦ V₀ z.1) S = maskRV V₀ S ∘ Prod.fst :=
    funext fun z ↦ funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
  have hmVb : maskRV (fun z : Ω₀ × Aux ↦ Vb₀ z.1) Sbar = maskRV Vb₀ Sbar ∘ Prod.fst :=
    funext fun z ↦ funext fun i ↦ by by_cases hi : i ∈ Sbar <;> simp [hi]
  have hMI : mutualInfoBits (prodPMF p₀ (PMF.uniformFintype Aux)) (eU ∘ U₀ ∘ Prod.fst)
      (fun z ↦ ((E₀ ∘ Prod.fst) z, maskRV (fun z ↦ V₀ z.1) S z,
        maskRV (fun z ↦ Vb₀ z.1) Sbar z)) = 0 := by
    rw [hmV, hmVb, show (fun z : Ω₀ × Aux ↦ ((E₀ ∘ Prod.fst) z, (maskRV V₀ S ∘ Prod.fst) z,
        (maskRV Vb₀ Sbar ∘ Prod.fst) z)) =
        (fun ω ↦ (E₀ ω, maskRV V₀ S ω, maskRV Vb₀ Sbar ω)) ∘ Prod.fst from rfl,
      mutualInfoBits_def, condMutualInfoBits_comp_inj_left _ _ _ _ heU, ← mutualInfoBits_def]
    exact (mutualInfoBits_comp_map_eq_zero hfst U₀ _).2 hMI₀
  have hCE : condEntropyBits (prodPMF p₀ (PMF.uniformFintype Aux)) (F₀ ∘ Prod.fst)
      (fun z ↦ (maskRV (fun z ↦ V₀ z.1) S z, maskRV (fun z ↦ Vb₀ z.1) Sbar z,
        (E₀ ∘ Prod.fst) z, (eU ∘ U₀ ∘ Prod.fst) z)) = 0 := by
    have he4 : Function.Injective (fun t : (Fin k → Option αV) ×
        (Fin k → Option αVb) × αE × Fin kU ↦ (t.1, t.2.1, t.2.2.1, eU t.2.2.2)) :=
      fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2.1 (heU h.2.2.2)))
    rw [hmV, hmVb, show (fun z : Ω₀ × Aux ↦ ((maskRV V₀ S ∘ Prod.fst) z,
        (maskRV Vb₀ Sbar ∘ Prod.fst) z, (E₀ ∘ Prod.fst) z, (eU ∘ U₀ ∘ Prod.fst) z)) =
        (fun t ↦ (t.1, t.2.1, t.2.2.1, eU t.2.2.2)) ∘
          (fun ω ↦ (maskRV V₀ S ω, maskRV Vb₀ Sbar ω, E₀ ω, U₀ ω)) ∘ Prod.fst from rfl,
      condEntropyBits_comp_inj_right _ (F₀ ∘ Prod.fst) _ he4]
    exact (condEntropyBits_comp_map_eq_zero hfst F₀ _).2 hCE₀
  refine ⟨Aux, hFinA, hNEA, eU ∘ U₀ ∘ Prod.fst, hCard.le, ?_, hMI, hCE⟩
  simpa using predUnifK_comp_inj hUK Function.injective_id heU

/-- Coupling-model "if" lift for `predSatBase` directly via `satKernel_coupling`
(`PredicatesCoupling.lean`, line 220). -/
theorem predSatBase_of_satKernel_coupling {T αE : Type} [Fintype T] [Fintype αE] [DecidableEq αE]
    {kU lblLen : ℕ} [NeZero kU] (hTpos : 0 < Fintype.card T) (rk : UnifRatParams kU)
    (rk1 : UnifRatParams (kU + 1)) (S Sbar : Finset (Fin lblLen)) (W : T → Fin lblLen → Fin 2)
    (E : T → αE) (l : ℕ) (rFun : αE → ℕ) (hr_lt : ∀ e, rFun e < kU)
    (hfib : ∀ e : αE, (Finset.univ.filter fun t : T ↦ E t = e).card = 0 ∨
      ((Finset.univ.filter fun t : T ↦ E t = e).card = l ∧
       (Finset.univ.filter fun t : T ↦ E t = e ∧ satIndicator (W t) S Sbar = true).card * kU =
         rFun e * (l + (Finset.univ.filter fun t : T ↦
           E t = e ∧ satIndicator (W t) S Sbar = true).card)))
    (hpos : ∀ t, satIndicator (W t) S Sbar = true → 0 < rFun (E t)) :
    let _ : Nonempty T := Fintype.card_pos_iff.1 hTpos
    let Ω₀ := T × Fin 2
    let p₀ : PMF Ω₀ := PMF.uniformFintype Ω₀
    let κ : Ω₀ → PMF (Fin kU) := satKernel S Sbar W E rFun hr_lt hpos
    let q : PMF (Ω₀ × Fin kU) := p₀.bind fun tf ↦ (κ tf).map fun a ↦ (tf, a)
    let V : Ω₀ × Fin kU → Fin lblLen → Fin 2 := fun z i ↦ (1 - W z.1.1 i) * z.1.2
    let Vb : Ω₀ × Fin kU → Fin lblLen → Fin 2 := fun z i ↦ W z.1.1 i * z.1.2
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predSatBase (prodPMF q (PMF.uniformFintype Aux)) (fun z ↦ z.1.1.2) kU rk rk1 S Sbar
        (fun z ↦ E z.1.1.1) (fun z ↦ V z.1) (fun z ↦ Vb z.1) (fun z ↦ z.1.1.2) := by
  classical
  intro _ Ω₀ p₀ κ q V Vb
  obtain ⟨hU_law, hMI, hCE⟩ := satKernel_coupling hTpos S Sbar W E l rFun hr_lt hfib hpos κ id
    (fun _ ↦ PMF.map_id _)
  have hq_fst : q.map Prod.fst = p₀ := by
    dsimp only [q]; rw [PMF.map_bind]
    have hf : (fun tf : Ω₀ ↦ ((κ tf).map fun a ↦ (tf, a)).map Prod.fst) = PMF.pure := by
      ext tf; rw [PMF.map_comp]; change ((κ tf).map (Function.const _ tf)) _ = _; rw [PMF.map_const]
    rw [hf, PMF.bind_pure]
  have hB_law : q.map (fun z : Ω₀ × Fin kU ↦ z.1.2) = PMF.uniformFintype (Fin 2) := by
    rw [show (fun z : Ω₀ × Fin kU ↦ z.1.2) = Prod.snd ∘ Prod.fst from rfl, ← PMF.map_comp, hq_fst]
    dsimp only [p₀, Ω₀]; rw [← prodPMF_uniformFintype (α := T) (β := Fin 2), prodPMF_map_snd]
  have hB_u : IsUniformOnSupport q (fun z : Ω₀ × Fin kU ↦ z.1.2) := by
    rw [isUniformOnSupport_def]; refine ⟨(2 : ℝ≥0∞)⁻¹, fun b _ ↦ ?_⟩
    rw [hB_law, PMF.uniformFintype_apply, Fintype.card_fin]; norm_num
  have hB_c : supportCardRV q (fun z : Ω₀ × Fin kU ↦ z.1.2) = 2 := by
    rw [supportCardRV_def]
    have himg : (@Finset.image (Ω₀ × Fin kU) (Fin 2) (Classical.decEq _) (fun z ↦ z.1.2)
        (@Finset.filter _ (fun z ↦ q z ≠ 0) (Classical.decPred _) Finset.univ)) = Finset.univ := by
      ext b; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨z, hz, hzb⟩ := (PMF.mem_support_map_iff _ q b).1
        (((q.map _).mem_support_iff b).2 (by rw [hB_law, PMF.uniformFintype_apply]; norm_num))
      exact ⟨z, (q.mem_support_iff z).1 hz, hzb⟩
    rw [himg]; exact Finset.card_fin 2
  have hmV : (fun z : Ω₀ × Fin kU ↦ maskRV (fun tf i ↦ (1 - W tf.1 i) * tf.2) S z.1) =
      maskRV V S := funext fun z ↦ funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi, V]
  have hmVb : (fun z : Ω₀ × Fin kU ↦ maskRV (fun tf i ↦ W tf.1 i * tf.2) Sbar z.1) =
      maskRV Vb Sbar := funext fun z ↦ funext fun i ↦ by by_cases hi : i ∈ Sbar <;> simp [hi, Vb]
  have hMI' : mutualInfoBits q Prod.snd (fun ω ↦ (E ω.1.1, maskRV V S ω, maskRV Vb Sbar ω)) =
      0 := by
    rw [← hmV, ← hmVb]; exact hMI
  have hCE' : condEntropyBits q (fun z ↦ z.1.2)
      (fun ω ↦ (maskRV V S ω, maskRV Vb Sbar ω, E ω.1.1, ω.2)) = 0 := by
    rw [← hmV, ← hmVb]; exact hCE
  exact predSatBase_lift_from_U0 hB_u hB_c rk rk1 S Sbar (fun z ↦ E z.1.1) V Vb
    (fun z ↦ z.1.2) Prod.snd hU_law hMI' hCE'

/-- Coupling-model "if" direction of `\label{lemma:cold1}` (`Section 4.4`, line 803). -/
theorem lemma_cold1_if_coupling {T αE : Type} [Fintype T] [Fintype αE] [DecidableEq αE]
    {lblLen : ℕ} (hTpos : 0 < Fintype.card T) (S Sbar : Finset (Fin lblLen))
    (W : T → Fin lblLen → Fin 2) (E : T → αE)
    (hfib : ∀ e : αE, (Finset.univ.filter fun t : T ↦ E t = e).card = 0 ∨
      ((Finset.univ.filter fun t : T ↦ E t = e).card = 2 ∧
       (Finset.univ.filter fun t : T ↦ E t = e ∧ satIndicator (W t) S Sbar = true).card ≠ 1)) :
    let _ : Nonempty T := Fintype.card_pos_iff.1 hTpos
    let rFun : αE → ℕ := fun e ↦
      if (Finset.univ.filter fun t : T ↦ E t = e ∧ satIndicator (W t) S Sbar = true).card = 0
      then 0 else 1
    let hr_lt : ∀ e, rFun e < 2 := fun e ↦ by dsimp [rFun]; split_ifs <;> omega
    let hpos : ∀ t, satIndicator (W t) S Sbar = true → 0 < rFun (E t) := fun t ht ↦ by
      have hnz : (Finset.univ.filter fun t' : T ↦
          E t' = E t ∧ satIndicator (W t') S Sbar = true).card ≠ 0 :=
        (Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ht⟩⟩).ne'
      dsimp [rFun]; rw [ite_eq_right hnz]; exact Nat.one_pos
    let Ω₀ := T × Fin 2
    let q : PMF (Ω₀ × Fin 2) := (PMF.uniformFintype Ω₀).bind fun tf ↦
      (satKernel S Sbar W E rFun hr_lt hpos tf).map fun a ↦ (tf, a)
    let V : Ω₀ × Fin 2 → Fin lblLen → Fin 2 := fun z i ↦ (1 - W z.1.1 i) * z.1.2
    let Vb : Ω₀ × Fin 2 → Fin lblLen → Fin 2 := fun z i ↦ W z.1.1 i * z.1.2
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predSatNeHalf (prodPMF q (PMF.uniformFintype Aux)) (fun z ↦ z.1.1.2) S Sbar
        (fun z ↦ E z.1.1.1) (fun z ↦ V z.1) (fun z ↦ Vb z.1) (fun z ↦ z.1.1.2) := by
  intro _ rFun hr_lt hpos Ω₀ q V Vb
  refine predSatBase_of_satKernel_coupling hTpos unifRat2 unifRat3 S Sbar W E 2 rFun hr_lt
    (fun e ↦ ?_) hpos
  rcases hfib e with h0 | ⟨hc, hne1⟩
  · exact Or.inl h0
  · right; refine ⟨hc, ?_⟩
    have hle : (Finset.univ.filter fun t : T ↦
        E t = e ∧ satIndicator (W t) S Sbar = true).card ≤ 2 := hc ▸ Finset.card_le_card
      fun t ht ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2.1⟩
    dsimp [rFun]; split_ifs with h0
    · rw [h0]
    · rw [show (Finset.univ.filter fun t : T ↦
        E t = e ∧ satIndicator (W t) S Sbar = true).card = 2 by omega]

/-- Coupling-model "if" direction of `\label{lemma:cold2}` (`Section 4.4`, line 808). -/
theorem lemma_cold2_if_coupling {T αE : Type} [Fintype T] [Fintype αE] [DecidableEq αE]
    {lblLen : ℕ} (hTpos : 0 < Fintype.card T) (S Sbar : Finset (Fin lblLen))
    (W : T → Fin lblLen → Fin 2) (E : T → αE)
    (hfib : ∀ e : αE, (Finset.univ.filter fun t : T ↦ E t = e).card = 0 ∨
      ((Finset.univ.filter fun t : T ↦ E t = e).card = 2 ∧
       (Finset.univ.filter fun t : T ↦ E t = e ∧ satIndicator (W t) S Sbar = true).card ≤ 1)) :
    let _ : Nonempty T := Fintype.card_pos_iff.1 hTpos
    let rFun : αE → ℕ := fun e ↦
      (Finset.univ.filter fun t : T ↦ E t = e ∧ satIndicator (W t) S Sbar = true).card
    let hr_lt : ∀ e, rFun e < 3 := fun e ↦ by
      dsimp [rFun]; rcases hfib e with h0 | ⟨_, hle1⟩
      · have : (Finset.univ.filter fun t : T ↦
            E t = e ∧ satIndicator (W t) S Sbar = true).card = 0 :=
          Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t _ ht ↦
            (Finset.card_eq_zero.1 h0 ▸ Finset.notMem_empty t)
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht.1⟩))
        omega
      · omega
    let hpos : ∀ t, satIndicator (W t) S Sbar = true → 0 < rFun (E t) := fun t ht ↦
      Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ht⟩⟩
    let Ω₀ := T × Fin 2
    let q : PMF (Ω₀ × Fin 3) := (PMF.uniformFintype Ω₀).bind fun tf ↦
      (satKernel S Sbar W E rFun hr_lt hpos tf).map fun a ↦ (tf, a)
    let V : Ω₀ × Fin 3 → Fin lblLen → Fin 2 := fun z i ↦ (1 - W z.1.1 i) * z.1.2
    let Vb : Ω₀ × Fin 3 → Fin lblLen → Fin 2 := fun z i ↦ W z.1.1 i * z.1.2
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predSatLeHalf (prodPMF q (PMF.uniformFintype Aux)) (fun z ↦ z.1.1.2) S Sbar
        (fun z ↦ E z.1.1.1) (fun z ↦ V z.1) (fun z ↦ Vb z.1) (fun z ↦ z.1.1.2) := by
  intro _ rFun hr_lt hpos Ω₀ q V Vb
  refine predSatBase_of_satKernel_coupling hTpos unifRat3 unifRat4 S Sbar W E 2 rFun hr_lt
    (fun e ↦ ?_) hpos
  rcases hfib e with h0 | ⟨hc, _⟩
  · exact Or.inl h0
  · right; refine ⟨hc, ?_⟩; dsimp [rFun]
    interval_cases (Finset.univ.filter fun t : T ↦
      E t = e ∧ satIndicator (W t) S Sbar = true).card <;> decide

/-- Coupling-model "if" direction of `\label{lemma:cold3}` (`Section 4.4`, line 813). -/
theorem lemma_cold3_if_coupling {T αE : Type} [Fintype T] [Fintype αE] [DecidableEq αE]
    {lblLen : ℕ} (hTpos : 0 < Fintype.card T) (S Sbar : Finset (Fin lblLen))
    (W : T → Fin lblLen → Fin 2) (E : T → αE)
    (hfib : ∀ e : αE, (Finset.univ.filter fun t : T ↦ E t = e).card = 0 ∨
      ((Finset.univ.filter fun t : T ↦ E t = e).card = 4 ∧
       (Finset.univ.filter fun t : T ↦ E t = e ∧ satIndicator (W t) S Sbar = true).card ≤ 3)) :
    let _ : Nonempty T := Fintype.card_pos_iff.1 hTpos
    let rFun : αE → ℕ := fun e ↦
      match (Finset.univ.filter fun t : T ↦ E t = e ∧ satIndicator (W t) S Sbar = true).card with
      | 0 => 0 | 1 => 21 | 2 => 35 | _ => 45
    let hr_lt : ∀ e, rFun e < 105 := fun e ↦ by dsimp [rFun]; split <;> omega
    let hpos : ∀ t, satIndicator (W t) S Sbar = true → 0 < rFun (E t) := fun t ht ↦ by
      rcases h : (Finset.univ.filter fun t' : T ↦
          E t' = E t ∧ satIndicator (W t') S Sbar = true).card with _ | n
      · exact absurd (h ▸ Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ht⟩⟩)
          (lt_irrefl 0)
      · dsimp [rFun]; rw [h]
        cases n with
        | zero => simp
        | succ n => cases n <;> simp
    let Ω₀ := T × Fin 2
    let q : PMF (Ω₀ × Fin 105) := (PMF.uniformFintype Ω₀).bind fun tf ↦
      (satKernel S Sbar W E rFun hr_lt hpos tf).map fun a ↦ (tf, a)
    let V : Ω₀ × Fin 105 → Fin lblLen → Fin 2 := fun z i ↦ (1 - W z.1.1 i) * z.1.2
    let Vb : Ω₀ × Fin 105 → Fin lblLen → Fin 2 := fun z i ↦ W z.1.1 i * z.1.2
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predSatLeThreeQuarters (prodPMF q (PMF.uniformFintype Aux)) (fun z ↦ z.1.1.2) S Sbar
        (fun z ↦ E z.1.1.1) (fun z ↦ V z.1) (fun z ↦ Vb z.1) (fun z ↦ z.1.1.2) := by
  intro _ rFun hr_lt hpos Ω₀ q V Vb
  refine predSatBase_of_satKernel_coupling hTpos unifRat105 unifRat106 S Sbar W E 4 rFun hr_lt
    (fun e ↦ ?_) hpos
  rcases hfib e with h0 | ⟨hc, _⟩
  · exact Or.inl h0
  · right; refine ⟨hc, ?_⟩; dsimp [rFun]
    interval_cases (Finset.univ.filter fun t : T ↦
      E t = e ∧ satIndicator (W t) S Sbar = true).card <;> decide

private def uBlock {kU : ℕ} [NeZero kU] (M d x₀ : ℕ) (a : Fin M) : Fin kU :=
  ⟨(x₀ + a.1 / (M / d)) % kU, Nat.mod_lt _ (NeZero.pos kU)⟩

private def coldYφ {Ω αE αV αVb : Type*} {k : ℕ} (E : Ω → αE) (V : Ω → Fin k → αV)
    (Vb : Ω → Fin k → αVb) (φV : Fin k → αV → Fin 2) (φVb : Fin k → αVb → Fin 2)
    (S Sbar : Finset (Fin k)) (ω : Ω) :
    αE × (Fin k → Option (Fin 2)) × (Fin k → Option (Fin 2)) :=
  (E ω, maskRV (fun ω i ↦ φV i (V ω i)) S ω, maskRV (fun ω i ↦ φVb i (Vb ω i)) Sbar ω)

private def coldU0 {Ω γ αE αF : Type*} {k kU M : ℕ} [NeZero kU] (X : Ω → γ) (E : Ω → αE)
    (F : Ω → αF) (φF : αF → Fin 2) (wFun : γ → Fin k → Fin 2) (S Sbar : Finset (Fin k))
    (rFun : αE → ℕ) (z : Ω × Fin M) : Fin kU :=
  if φF (F z.1) = 0 then uBlock M (kU - rFun (E z.1)) (rFun (E z.1)) z.2
  else if satIndicator (wFun (X z.1)) S Sbar = true then uBlock M (rFun (E z.1)) 0 z.2
  else uBlock M kU 0 z.2

private lemma uBlock_lt_div {kU M : ℕ} [NeZero kU] [NeZero M] {d x₀ : ℕ} (hd : 0 < d)
    (hle : x₀ + d ≤ kU) (hdM : d ∣ M) (a : Fin M) :
    (uBlock (kU := kU) M d x₀ a).1 = x₀ + a.1 / (M / d) ∧
      x₀ ≤ (uBlock (kU := kU) M d x₀ a).1 ∧ (uBlock (kU := kU) M d x₀ a).1 < x₀ + d := by
  obtain ⟨q, hMq⟩ := hdM; have hq : M / d = q := by rw [hMq, Nat.mul_div_cancel_left _ hd]
  have hqpos : 0 < q := by
    by_contra h; simp only [Nat.not_lt, Nat.le_zero] at h; subst h; simp [NeZero.ne M] at hMq
  have hdiv : a.1 / (M / d) < d := hq ▸ (Nat.div_lt_iff_lt_mul hqpos).2 (by nlinarith [a.2])
  have heq : (uBlock (kU := kU) M d x₀ a).1 = x₀ + a.1 / (M / d) := by
    dsimp [uBlock]; rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨heq, heq ▸ Nat.le_add_right _ _, heq ▸ Nat.add_lt_add_left hdiv _⟩

private lemma uBlock_filter_card {kU M : ℕ} [NeZero kU] [NeZero M] {d x₀ : ℕ} (hd : 0 < d)
    (hle : x₀ + d ≤ kU) (hdM : d ∣ M) (u : Fin kU) :
    (Finset.univ.filter fun a : Fin M ↦ uBlock (kU := kU) M d x₀ a = u).card =
      if x₀ ≤ u.1 ∧ u.1 < x₀ + d then M / d else 0 := by
  obtain ⟨q, hMq⟩ := hdM; have hq : M / d = q := by rw [hMq, Nat.mul_div_cancel_left _ hd]
  have hqpos : 0 < q := by
    by_contra h; simp only [Nat.not_lt, Nat.le_zero] at h; subst h; simp [NeZero.ne M] at hMq
  split_ifs with hu
  · have hux : u.1 - x₀ < d := by omega
    have hsub : (Finset.univ.filter fun a : Fin M ↦ uBlock (kU := kU) M d x₀ a = u) =
        Finset.univ.image fun r : Fin q ↦ ⟨(u.1 - x₀) * q + r.1, by nlinarith [r.isLt]⟩ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      refine ⟨fun heq ↦ ?_, fun ⟨r, hr⟩ ↦ ?_⟩
      · have hv := (uBlock_lt_div (kU := kU) hd hle ⟨q, hMq⟩ a).1.symm.trans heq
        exact ⟨⟨a.1 % q, Nat.mod_lt _ hqpos⟩, by rw [hq] at hv; rw [show u.1 - x₀ = a.1 / q by
          omega, Nat.div_add_mod']⟩
      · rw [(uBlock_lt_div (kU := kU) hd hle ⟨q, hMq⟩ a).1, hq, ← hr, mul_comm (u.1 - x₀) q,
          Nat.mul_add_div hqpos, Nat.div_eq_of_lt r.isLt]; omega
    rw [hsub, Finset.card_image_of_injective _ fun r₁ r₂ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega), Finset.card_univ,
      Fintype.card_fin, hq]
  · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a _ heq ↦ hu <|
      let ⟨_, h1, h2⟩ := uBlock_lt_div (kU := kU) hd hle ⟨q, hMq⟩ a
      ⟨by rw [← congrArg Fin.val heq]; exact h1, by rw [← congrArg Fin.val heq]; exact h2⟩)

private lemma cold_zeroMask_iff {Ω γ αW αV αVb αF : Type*} {k : ℕ} {p : PMF Ω}
    {X : Ω → γ} {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV}
    {Vb : Ω → Fin (k + 1) → αVb} {F : Ω → αF} {φF : αF → Fin 2}
    {φW : Fin (k + 1) → αW → Fin 2} {φV : Fin (k + 1) → αV → Fin 2}
    {φVb : Fin (k + 1) → αVb → Fin 2}
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin (k + 1),
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧ φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (wFun : γ → Fin (k + 1) → Fin 2)
    (hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω))
    (S Sbar : Finset (Fin (k + 1))) (ω : Ω) (hω : ω ∈ p.support) :
    (maskRV (fun ω i ↦ φV i (V ω i)) S ω = maskZero S ∧
      maskRV (fun ω i ↦ φVb i (Vb ω i)) Sbar ω = maskZero Sbar) ↔
    (φF (F ω) = 0 ∨ (φF (F ω) = 1 ∧ satIndicator (wFun (X ω)) S Sbar = true)) := by
  have hV : maskRV (fun ω i ↦ φV i (V ω i)) S ω = maskZero S ↔
      (φF (F ω) = 0 ∨ ∀ i ∈ S, φW i (W ω i) = 1) := by
    refine ⟨fun hm ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
    · rcases fin_two_cases_addenda (φF (F ω)) with hf0 | hf1
      · exact Or.inl hf0
      · right; intro i hi; have hvi := congrFun hm i
        simp only [maskRV_apply, hi, ↓reduceIte, maskZero_def, Option.some.injEq] at hvi
        rw [(hrel ω hω i).1, hf1, mul_one] at hvi
        rcases fin_two_cases_addenda (φW i (W ω i)) with hw0 | hw1 <;>
          [rw [hw0] at hvi; exact hw1]; cases hvi
    · by_cases hi : i ∈ S
      · simp only [maskRV_apply, hi, ↓reduceIte, maskZero_def, (hrel ω hω i).1]
        rcases h with hf0 | hw1 <;> [rw [hf0, mul_zero]; simp [hw1 i hi]]
      · simp [maskRV_apply, maskZero_def, hi]
  have hVb : maskRV (fun ω i ↦ φVb i (Vb ω i)) Sbar ω = maskZero Sbar ↔
      (φF (F ω) = 0 ∨ ∀ i ∈ Sbar, φW i (W ω i) = 0) := by
    refine ⟨fun hm ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
    · rcases fin_two_cases_addenda (φF (F ω)) with hf0 | hf1
      · exact Or.inl hf0
      · right; intro i hi; have hvi := congrFun hm i
        simp only [maskRV_apply, hi, ↓reduceIte, maskZero_def, Option.some.injEq] at hvi
        rw [(hrel ω hω i).2, hf1, mul_one] at hvi; exact hvi
    · by_cases hi : i ∈ Sbar
      · simp only [maskRV_apply, hi, ↓reduceIte, maskZero_def, (hrel ω hω i).2]
        rcases h with hf0 | hw0 <;> [rw [hf0, mul_zero]; simp [hw0 i hi]]
      · simp [maskRV_apply, maskZero_def, hi]
  rw [hV, hVb, satIndicator_eq_true_iff, ← hW_fun ω hω]
  rcases fin_two_cases_addenda (φF (F ω)) with hf0 | hf1 <;> simp [*]

private lemma cold_uBlock_fiber_sum {Ω γ αE αF : Type*} [Fintype γ] {k : ℕ}
    {p : PMF Ω} {X : Ω → γ} {E : Ω → αE} {F : Ω → αF} {φF : αF → Fin 2}
    (wFun : γ → Fin (k + 1) → Fin 2) {kU M : ℕ} [NeZero kU] [NeZero M]
    (S Sbar : Finset (Fin (k + 1))) (rFun : αE → ℕ)
    (hr_lt : ∀ e ∈ (p.map E).support, rFun e < kU)
    (hpos : ∀ e ∈ (p.map E).support, 0 < satCount p X E wFun S Sbar e → 0 < rFun e) (hkM : kU ∣ M)
    (hrM : ∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≠ 0 → rFun e ∣ M)
    (hsM : ∀ e ∈ (p.map E).support, (kU - rFun e) ∣ M) (ω : Ω) (hω : ω ∈ p.support) (u : Fin kU) :
    (∑ a : Fin M, if u = coldU0 X E F φF wFun S Sbar rFun (ω, a) then (M : ℝ≥0∞)⁻¹ else 0) =
      if φF (F ω) = 0 then
        (if rFun (E ω) ≤ u.1 then ((kU - rFun (E ω) : ℕ) : ℝ≥0∞)⁻¹ else 0)
      else if satIndicator (wFun (X ω)) S Sbar = true then
        (if u.1 < rFun (E ω) then ((rFun (E ω) : ℕ) : ℝ≥0∞)⁻¹ else 0)
      else (kU : ℝ≥0∞)⁻¹ := by
  classical
  have heE : E ω ∈ (p.map E).support := (PMF.mem_support_map_iff E p _).2 ⟨ω, hω, rfl⟩
  have hsum_card : ∀ d x₀, (∑ a : Fin M, if u = uBlock (kU := kU) M d x₀ a then
      (M : ℝ≥0∞)⁻¹ else 0) = ((Finset.univ.filter fun a : Fin M ↦
        uBlock (kU := kU) M d x₀ a = u).card : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ := fun d x₀ ↦ by
    rw [show (fun a : Fin M ↦ if u = uBlock (kU := kU) M d x₀ a then (M : ℝ≥0∞)⁻¹ else 0) =
        fun a : Fin M ↦ if uBlock (kU := kU) M d x₀ a = u then (M : ℝ≥0∞)⁻¹ else 0 from
      funext fun _ ↦ by simp only [eq_comm], ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hM_inv : ∀ {d : ℕ}, 0 < d → d ∣ M →
      ((M / d : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞)⁻¹ = (d : ℝ≥0∞)⁻¹ := fun {d} hd ⟨q, hMq⟩ ↦ by
    rw [hMq, Nat.mul_div_cancel_left _ hd]
    have hq : q ≠ 0 := by rintro rfl; exact absurd hMq (by simp [NeZero.ne M])
    rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 hd.ne'))
      (Or.inl (ENNReal.natCast_ne_top _)), mul_comm (d : ℝ≥0∞)⁻¹ _, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hq) (ENNReal.natCast_ne_top _), one_mul]
  by_cases hf0 : φF (F ω) = 0
  · simp only [coldU0, hf0, ↓reduceIte, hsum_card]
    have hd : 0 < kU - rFun (E ω) := Nat.sub_pos_of_lt (hr_lt _ heE)
    rw [uBlock_filter_card hd (by have := hr_lt _ heE; omega) (hsM _ heE)]
    by_cases hle : rFun (E ω) ≤ u.1
    · simp [hle, u.isLt, Nat.add_sub_of_le (hr_lt _ heE).le, hM_inv hd (hsM _ heE)]
    · simp [hle]
  · by_cases hs : satIndicator (wFun (X ω)) S Sbar = true
    · have hcnt_pos : 0 < satCount p X E wFun S Sbar (E ω) := by
        rw [satCount_eq_card_filter p X E wFun _ _ _ inferInstance]
        exact Finset.card_pos.2 ⟨X ω, Finset.mem_filter.2 ⟨Finset.mem_univ _,
          ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2 ⟨ω, hω, rfl⟩), hs⟩⟩
      have hrpos := hpos _ heE hcnt_pos
      simp only [coldU0, hf0, ↓reduceIte, hs, hsum_card]
      rw [uBlock_filter_card hrpos (by have := hr_lt _ heE; omega) (hrM _ heE hcnt_pos.ne')]
      by_cases hlt : u.1 < rFun (E ω)
      · simp [hlt, hM_inv hrpos (hrM _ heE hcnt_pos.ne')]
      · simp [hlt]
    · have hU0 : ∀ a, coldU0 (kU := kU) X E F φF wFun S Sbar rFun (ω, a) =
          uBlock M kU 0 a := fun a ↦ by dsimp only [coldU0]; rw [ite_eq_right hf0, ite_eq_right hs]
      simp_rw [hU0]; rw [ite_eq_right hf0, ite_eq_right hs, hsum_card,
        uBlock_filter_card (NeZero.pos kU) (by omega) hkM]
      simp [u.isLt, hM_inv (NeZero.pos kU) hkM]

private lemma cold_EX_F_law {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ} {p : PMF Ω}
    {B : Ω → β} {X : Ω → γ} {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV}
    {Vb : Ω → Fin (k + 1) → αVb} {F : Ω → αF} {φF : αF → Fin 2}
    {φW : Fin (k + 1) → αW → Fin 2} {φV : Fin (k + 1) → αV → Fin 2}
    {φVb : Fin (k + 1) → αVb → Fin 2} {wFun : γ → Fin (k + 1) → Fin 2}
    (ctx : ColdBasis p B X W V Vb F φF φW φV φVb wFun) {E : Ω → αE} {l : ℕ}
    (hSplit : SplitsUniformly p X E l) (x : γ) (e : αE) (b : Fin 2) :
    p.map (fun ω ↦ (X ω, E ω, φF (F ω))) (x, e, b) =
      p.map (fun ω ↦ (X ω, E ω)) (x, e) * (2 : ℝ≥0∞)⁻¹ := by
  classical
  have hXF : ∀ x b, p.map (fun ω ↦ (X ω, φF (F ω))) (x, b) = p.map X x * (2 : ℝ≥0∞)⁻¹ :=
    fun x b ↦ by
    have hmi_XF := predCold_mutualInfoBits_X_F ctx.hBc ctx.hCold
    have h1 : condEntropyBits p (φF ∘ F) F = 0 := condEntropyBits_comp_self p φF F
    have h2 : condEntropyBits p F (φF ∘ F) = 0 := by
      refine (condEntropyBits_eq_zero_iff_exists_fun p F (φF ∘ F)).2 ?_
      obtain ⟨ω₀, _⟩ := p.support_nonempty
      refine ⟨fun y ↦ if hy : ∃ a ∈ (p.map F).support, φF a = y then Classical.choose hy else F ω₀,
        fun ω hω ↦ ?_⟩
      have hex : ∃ a ∈ (p.map F).support, φF a = φF (F ω) :=
        ⟨F ω, (PMF.mem_support_map_iff F p _).2 ⟨ω, hω, rfl⟩, rfl⟩
      dsimp only [Function.comp_apply]; rw [dite_eq_left hex]
      exact (ctx.iF _ (Classical.choose_spec hex).1 _
        ((PMF.mem_support_map_iff F p _).2 ⟨ω, hω, rfl⟩) (Classical.choose_spec hex).2).symm
    have hmi : mutualInfoBits p X (φF ∘ F) = 0 := by
      rw [mutualInfoBits_def, condMutualInfoBits_comm,
        condMutualInfoBits_congr_func_left h1 h2 X (fun _ ↦ ()), condMutualInfoBits_comm,
        ← mutualInfoBits_def]; exact hmi_XF
    rw [show (fun ω ↦ (X ω, φF (F ω))) = (fun ω ↦ (X ω, (φF ∘ F) ω)) from rfl,
      (mutualInfoBits_eq_zero_iff p X (φF ∘ F)).1 hmi x b, ctx.hF_law, PMF.uniformFintype_apply,
      Fintype.card_fin, Nat.cast_ofNat]
  rw [splitsUniformly_def] at hSplit
  obtain ⟨gE, hgE⟩ := (condEntropyBits_eq_zero_iff_exists_fun p E X).1 hSplit.2.1
  by_cases hxe : gE x = e
  · have h1 : p.map (fun ω ↦ (X ω, E ω, φF (F ω))) (x, e, b) =
        p.map (fun ω ↦ (X ω, φF (F ω))) (x, b) := by
      rw [PMF.map_apply, PMF.map_apply]; refine tsum_congr fun ω ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        by_cases hxb : (x, b) = (X ω, φF (F ω))
        · obtain ⟨hxω, hbω⟩ := Prod.mk.inj hxb
          simp [hxω, show e = E ω by rw [← hxe, hxω, ← hgE ω hω], hbω]
        · have hne : (x, e, b) ≠ (X ω, E ω, φF (F ω)) := fun h ↦ hxb
            (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)
          simp [hxb, hne]
    have h2 : p.map (fun ω ↦ (X ω, E ω)) (x, e) = p.map X x := by
      rw [PMF.map_apply, PMF.map_apply]; refine tsum_congr fun ω ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        by_cases hxω : x = X ω
        · simp [hxω, show e = E ω by rw [← hxe, hxω, ← hgE ω hω]]
        · have hne : (x, e) ≠ (X ω, E ω) := fun h ↦ hxω (Prod.mk.inj h).1
          simp [hxω, hne]
    rw [h1, h2, hXF x b]
  · have h0 : ∀ ω ∈ p.support, (x, e) ≠ (X ω, E ω) := fun ω hω h ↦
      hxe (by rw [(Prod.mk.inj h).1, ← hgE ω hω, ← (Prod.mk.inj h).2])
    have h1 : p.map (fun ω ↦ (X ω, E ω, φF (F ω))) (x, e, b) = 0 := by
      by_contra hnz; obtain ⟨ω, hω, hωeq⟩ :=
        (PMF.mem_support_map_iff _ p _).1 (((p.map _).mem_support_iff _).2 hnz)
      exact h0 ω hω (Prod.ext (Prod.mk.inj hωeq).1.symm (Prod.mk.inj (Prod.mk.inj hωeq).2).1.symm)
    have h2 : p.map (fun ω ↦ (X ω, E ω)) (x, e) = 0 := by
      by_contra hnz; obtain ⟨ω, hω, hωeq⟩ :=
        (PMF.mem_support_map_iff _ p _).1 (((p.map _).mem_support_iff _).2 hnz)
      exact h0 ω hω hωeq.symm
    rw [h1, h2, zero_mul]

private lemma cold_ymarg_u0 {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ} {p : PMF Ω}
    {B : Ω → β} {X : Ω → γ} {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV}
    {Vb : Ω → Fin (k + 1) → αVb} {F : Ω → αF} {φF : αF → Fin 2}
    {φW : Fin (k + 1) → αW → Fin 2} {φV : Fin (k + 1) → αV → Fin 2}
    {φVb : Fin (k + 1) → αVb → Fin 2} {wFun : γ → Fin (k + 1) → Fin 2}
    (ctx : ColdBasis p B X W V Vb F φF φW φV φVb wFun) {E : Ω → αE} {l : ℕ}
    (hSplit : SplitsUniformly p X E l) {kU M : ℕ} [NeZero kU] [NeZero M]
    (S Sbar : Finset (Fin (k + 1))) (rFun : αE → ℕ)
    (hr_lt : ∀ e ∈ (p.map E).support, rFun e < kU)
    (hpos : ∀ e ∈ (p.map E).support, 0 < satCount p X E wFun S Sbar e → 0 < rFun e)
    (heq_cnt : ∀ e ∈ (p.map E).support,
      satCount p X E wFun S Sbar e * kU = rFun e * (l + satCount p X E wFun S Sbar e))
    (hkM : kU ∣ M) (hrM : ∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≠ 0 → rFun e ∣ M)
    (hsM : ∀ e ∈ (p.map E).support, (kU - rFun e) ∣ M)
    (y : αE × (Fin (k + 1) → Option (Fin 2)) × (Fin (k + 1) → Option (Fin 2))) (u : Fin kU) :
    (prodPMF p (PMF.uniformFintype (Fin M))).map
        (fun z ↦ (coldYφ E V Vb φV φVb S Sbar z.1, coldU0 X E F φF wFun S Sbar rFun z)) (y, u) =
      p.map (coldYφ E V Vb φV φVb S Sbar) y * (kU : ℝ≥0∞)⁻¹ := by
  classical
  rcases y with ⟨e, mV, mVb⟩
  have hEX_F := cold_EX_F_law ctx hSplit
  have hZM := cold_zeroMask_iff ctx.hrel wFun ctx.hW_fun S Sbar
  have hFib := cold_uBlock_fiber_sum (F := F) (φF := φF) wFun S Sbar rFun hr_lt hpos hkM hrM hsM
  have hsum_ω : (prodPMF p (PMF.uniformFintype (Fin M))).map
      (fun z ↦ (coldYφ E V Vb φV φVb S Sbar z.1, coldU0 X E F φF wFun S Sbar rFun z))
      ((e, mV, mVb), u) = ∑ ω : Ω, p ω * (if (e, mV, mVb) = coldYφ E V Vb φV φVb S Sbar ω then
        ∑ a : Fin M, if u = coldU0 X E F φF wFun S Sbar rFun (ω, a) then (M : ℝ≥0∞)⁻¹ else 0
        else 0) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp_rw [prodPMF_apply, PMF.uniformFintype_apply, Fintype.card_fin]
    by_cases hy : (e, mV, mVb) = coldYφ E V Vb φV φVb S Sbar ω
    · simp only [hy, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by
        by_cases hu : u = coldU0 X E F φF wFun S Sbar rFun (ω, a) <;> simp [hu]
    · simp only [hy, ↓reduceIte, mul_zero]
      exact Finset.sum_eq_zero fun a _ ↦ by
        have : ((e, mV, mVb), u) ≠
            (coldYφ E V Vb φV φVb S Sbar ω, coldU0 X E F φF wFun S Sbar rFun (ω, a)) :=
          fun h ↦ hy (Prod.mk.inj h).1
        simp [this]
  rw [hsum_ω]
  by_cases hm : mV = maskZero S ∧ mVb = maskZero Sbar
  · obtain ⟨rfl, rfl⟩ := hm
    by_cases he : e ∈ (p.map E).support
    · have hSp := hSplit; rw [splitsUniformly_def] at hSp
      obtain ⟨hl_pos, _, hE_fib⟩ := hSp; obtain ⟨Se, _, hSe_supp, hSe_mass⟩ := hE_fib e he
      let Ae := Finset.univ.filter fun x : γ ↦
        p.map (fun ω ↦ (X ω, E ω)) (x, e) ≠ 0 ∧ satIndicator (wFun x) S Sbar = true
      have hae : Ae.card = satCount p X E wFun S Sbar e :=
        (satCount_eq_card_filter p X E wFun S Sbar e _).symm
      let f0 : ℝ≥0∞ := ∑ ω : Ω,
        if (e, maskZero S, maskZero Sbar) = coldYφ E V Vb φV φVb S Sbar ω ∧ φF (F ω) = 0
        then p ω else 0
      let f1 : ℝ≥0∞ := ∑ ω : Ω,
        if (e, maskZero S, maskZero Sbar) = coldYφ E V Vb φV φVb S Sbar ω ∧ φF (F ω) = 1
        then p ω else 0
      have hF0 : f0 = p.map E e * (2 : ℝ≥0∞)⁻¹ := by
        have h1 : f0 = p.map (fun ω ↦ (E ω, φF (F ω))) (e, 0) := by
          rw [PMF.map_apply, tsum_fintype]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases hω0 : p ω = 0
          · simp [hω0]
          · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
            by_cases hef : (e, (0 : Fin 2)) = (E ω, φF (F ω))
            · have ⟨heω, hfω⟩ := Prod.mk.inj hef
              have hzm := (hZM ω hω).2 (Or.inl hfω.symm)
              have hy : (e, maskZero S, maskZero Sbar) = coldYφ E V Vb φV φVb S Sbar ω :=
                Prod.ext heω (Prod.ext hzm.1.symm hzm.2.symm)
              simp [hef, hy, hfω.symm]
            · have hne : ¬ ((e, maskZero S, maskZero Sbar) =
                  coldYφ E V Vb φV φVb S Sbar ω ∧ φF (F ω) = 0) :=
                fun ⟨hy, hf⟩ ↦ hef (Prod.ext (Prod.mk.inj hy).1 hf.symm)
              simp [hef, hne]
        rw [h1, ← pmf_map_proj_sum_left_edges p X (fun ω ↦ (E ω, φF (F ω))) (e, 0)]
        simp_rw [hEX_F _ e 0, ← Finset.sum_mul, pmf_map_proj_sum_left_edges p X E e]
      have hF1 : f1 * (l : ℝ≥0∞) = (Ae.card : ℝ≥0∞) * (p.map E e * (2 : ℝ≥0∞)⁻¹) := by
        have h1 : f1 = ∑ x ∈ Ae, p.map (fun ω ↦ (X ω, E ω, φF (F ω))) (x, e, 1) := by
          simp_rw [PMF.map_apply, tsum_fintype]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases hω0 : p ω = 0
          · simp [hω0]
          · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
            by_cases hyf : (e, maskZero S, maskZero Sbar) =
                coldYφ E V Vb φV φVb S Sbar ω ∧ φF (F ω) = 1
            · have heω : E ω = e := (Prod.mk.inj hyf.1).1.symm
              have hsatX : satIndicator (wFun (X ω)) S Sbar = true := by
                have hzm : maskRV (fun ω i ↦ φV i (V ω i)) S ω = maskZero S ∧
                    maskRV (fun ω i ↦ φVb i (Vb ω i)) Sbar ω = maskZero Sbar :=
                  ⟨(Prod.mk.inj (Prod.mk.inj hyf.1).2).1.symm,
                   (Prod.mk.inj (Prod.mk.inj hyf.1).2).2.symm⟩
                rcases (hZM ω hω).1 hzm with hf0 | ⟨_, hs⟩ <;>
                  first | exact absurd (hyf.2.symm.trans hf0) (by decide) | exact hs
              have hX_mem : X ω ∈ Ae := Finset.mem_filter.2 ⟨Finset.mem_univ _,
                ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2
                  ⟨ω, hω, Prod.ext rfl heω⟩), hsatX⟩
              rw [ite_eq_left hyf, Finset.sum_eq_single (X ω)]
              · simp [heω, hyf.2]
              · intro x _ hxne; simp [hxne]
              · intro hm; exact absurd hX_mem hm
            · rw [ite_eq_right hyf]; refine (Finset.sum_eq_zero fun x hxA ↦ ?_).symm
              have hne : (x, e, (1 : Fin 2)) ≠ (X ω, E ω, φF (F ω)) := fun hxeq ↦ by
                have hzm := (hZM ω hω).2 (Or.inr ⟨(Prod.mk.inj (Prod.mk.inj hxeq).2).2.symm,
                  (Prod.mk.inj hxeq).1 ▸ (Finset.mem_filter.1 hxA).2.2⟩)
                exact hyf ⟨Prod.ext (Prod.mk.inj (Prod.mk.inj hxeq).2).1
                  (Prod.ext hzm.1.symm hzm.2.symm), (Prod.mk.inj (Prod.mk.inj hxeq).2).2.symm⟩
              simp [hne]
        rw [h1, Finset.sum_mul]
        calc ∑ x ∈ Ae, p.map (fun ω ↦ (X ω, E ω, φF (F ω))) (x, e, 1) * (l : ℝ≥0∞)
            = ∑ x ∈ Ae, p.map (fun ω ↦ (X ω, E ω)) (x, e) * (l : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ :=
              Finset.sum_congr rfl fun x _ ↦ by rw [hEX_F x e 1]; ring
          _ = ∑ _ ∈ Ae, p.map E e * (2 : ℝ≥0∞)⁻¹ := Finset.sum_congr rfl fun x hx ↦ by
              rw [hSe_mass x ((hSe_supp x).1 (Finset.mem_filter.1 hx).2.1)]
          _ = (Ae.card : ℝ≥0∞) * (p.map E e * (2 : ℝ≥0∞)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      have hY_sum : p.map (coldYφ E V Vb φV φVb S Sbar) (e, maskZero S, maskZero Sbar) =
          f0 + f1 := by
        rw [PMF.map_apply, tsum_fintype, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun ω _ ↦ by
          rcases fin_two_cases_addenda (φF (F ω)) with h | h <;>
            (by_cases hy : (e, maskZero S, maskZero Sbar) = coldYφ E V Vb φV φVb S Sbar ω <;>
              simp [hy, h])
      have hsum_split : (∑ ω : Ω, p ω * (if (e, maskZero S, maskZero Sbar) =
          coldYφ E V Vb φV φVb S Sbar ω then ∑ a : Fin M,
            if u = coldU0 X E F φF wFun S Sbar rFun (ω, a) then (M : ℝ≥0∞)⁻¹ else 0 else 0)) =
          f0 * (if rFun e ≤ u.1 then ((kU - rFun e : ℕ) : ℝ≥0∞)⁻¹ else 0) +
          f1 * (if u.1 < rFun e then ((rFun e : ℕ) : ℝ≥0∞)⁻¹ else 0) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hω0 : p ω = 0
        · simp [hω0]
        · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
          by_cases hy : (e, maskZero S, maskZero Sbar) = coldYφ E V Vb φV φVb S Sbar ω
          · have heω : E ω = e := (Prod.mk.inj hy).1.symm
            rw [ite_eq_left hy, hFib ω hω u, heω]
            rcases fin_two_cases_addenda (φF (F ω)) with hf0 | hf1
            · simp [hf0, hy]
            · have hzm : maskRV (fun ω i ↦ φV i (V ω i)) S ω = maskZero S ∧
                  maskRV (fun ω i ↦ φVb i (Vb ω i)) Sbar ω = maskZero Sbar :=
                ⟨(Prod.mk.inj (Prod.mk.inj hy).2).1.symm, (Prod.mk.inj (Prod.mk.inj hy).2).2.symm⟩
              have hs : satIndicator (wFun (X ω)) S Sbar = true := by
                rcases (hZM ω hω).1 hzm with h0 | ⟨_, hs⟩ <;>
                  first | exact absurd (hf1.symm.trans h0) (by decide) | exact hs
              simp [hf1, hs, hy]
          · simp [hy]
      have heq_cnt_e := heq_cnt e he; rw [← hae] at heq_cnt_e
      have hY_mul : p.map (coldYφ E V Vb φV φVb S Sbar) (e, maskZero S, maskZero Sbar) *
          (l : ℝ≥0∞) = ((l + Ae.card : ℕ) : ℝ≥0∞) * (p.map E e * (2 : ℝ≥0∞)⁻¹) := by
        rw [hY_sum, add_mul, hF0, hF1, Nat.cast_add, add_mul]; ring
      have hsum_p1 : ∑ ω : Ω, p ω = 1 := by simpa [tsum_fintype] using p.tsum_coe
      have hnt : ∀ g : Ω → ℝ≥0∞, (∀ ω, g ω ≤ p ω) → (∑ ω : Ω, g ω) ≠ ⊤ := fun g hg ↦
        ne_top_of_le_ne_top ENNReal.one_ne_top ((Finset.sum_le_sum fun ω _ ↦ hg ω).trans hsum_p1.le)
      have hf1_nt : f1 ≠ ⊤ := hnt _ fun ω ↦ by split_ifs <;> simp
      have hf0_nt : f0 ≠ ⊤ := hnt _ fun ω ↦ by split_ifs <;> simp
      have hY_nt := (p.map (coldYφ E V Vb φV φVb S Sbar)).apply_ne_top
        (e, maskZero S, maskZero Sbar)
      have hk0 : (kU : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne kU)
      have hk_r : (kU : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne kU)
      have hl_r : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hl_pos.ne'
      have h2 := congrArg ENNReal.toReal hY_mul
      simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat] at h2
      have hfin_toReal : ∀ {f : ℝ≥0∞} {d : ℕ}, f ≠ ⊤ → (d : ℝ) ≠ 0 →
          f.toReal * (kU : ℝ) = (d : ℝ) *
            (p.map (coldYφ E V Vb φV φVb S Sbar) (e, maskZero S, maskZero Sbar)).toReal →
          f * (d : ℝ≥0∞)⁻¹ = p.map (coldYφ E V Vb φV φVb S Sbar) (e, maskZero S, maskZero Sbar) *
            (kU : ℝ≥0∞)⁻¹ := fun {f d} hfnt hd_r heq ↦ by
        have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 hd_r)
        refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top hfnt (ENNReal.inv_ne_top.2 hd0))
          (ENNReal.mul_ne_top hY_nt (ENNReal.inv_ne_top.2 hk0))).1 ?_
        simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        field_simp; exact heq
      rw [hsum_split]
      by_cases hu : u.1 < rFun e
      · rw [ite_eq_right (not_le.2 hu), mul_zero, zero_add, ite_eq_left hu]
        have hr_r : (rFun e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (lt_of_le_of_lt (Nat.zero_le _) hu).ne'
        have h1 := congrArg ENNReal.toReal hF1
        simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat] at h1
        have h3 : (Ae.card : ℝ) * (kU : ℝ) = (rFun e : ℝ) * ((l : ℝ) + (Ae.card : ℝ)) := by
          exact_mod_cast heq_cnt_e
        refine hfin_toReal hf1_nt hr_r (mul_right_cancel₀ hl_r ?_)
        calc f1.toReal * (kU : ℝ) * (l : ℝ) = (f1.toReal * (l : ℝ)) * (kU : ℝ) := by ring
          _ = (Ae.card : ℝ) * (kU : ℝ) * (p.map E e).toReal * 2⁻¹ := by rw [h1]; ring
          _ = (rFun e : ℝ) * (((l + Ae.card : ℕ) : ℝ) * ((p.map E e).toReal * 2⁻¹)) := by
              rw [h3]; push_cast; ring
          _ = (rFun e : ℝ) *
              (p.map (coldYφ E V Vb φV φVb S Sbar) (e, maskZero S, maskZero Sbar)).toReal *
              (l : ℝ) := by rw [← h2]; ring
      · have hge : rFun e ≤ u.1 := not_lt.1 hu
        rw [ite_eq_left hge, ite_eq_right hu, mul_zero, add_zero]
        have hd_pos : 0 < kU - rFun e := Nat.sub_pos_of_lt (hr_lt e he)
        have hd_r : ((kU - rFun e : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
        have h1 := congrArg ENNReal.toReal hF0
        simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h1
        have hsub_nat : (kU - rFun e) * (l + Ae.card) = l * kU := by
          have : (kU - rFun e) * (l + Ae.card) + rFun e * (l + Ae.card) = kU * (l + Ae.card) := by
            rw [← add_mul, Nat.sub_add_cancel (hr_lt e he).le]
          nlinarith
        have h3 : ((kU - rFun e : ℕ) : ℝ) * ((l : ℝ) + (Ae.card : ℝ)) = (l : ℝ) * (kU : ℝ) := by
          exact_mod_cast hsub_nat
        refine hfin_toReal hf0_nt hd_r (mul_right_cancel₀ hl_r ?_)
        calc f0.toReal * (kU : ℝ) * (l : ℝ) = ((p.map E e).toReal * 2⁻¹) * ((l : ℝ) * (kU : ℝ)) :=
              by rw [h1]; ring
          _ = ((kU - rFun e : ℕ) : ℝ) * (((l + Ae.card : ℕ) : ℝ) *
              ((p.map E e).toReal * 2⁻¹)) := by rw [← h3]; push_cast; ring
          _ = ((kU - rFun e : ℕ) : ℝ) *
              (p.map (coldYφ E V Vb φV φVb S Sbar) (e, maskZero S, maskZero Sbar)).toReal *
              (l : ℝ) := by rw [← h2]; ring
    · have h0 : ∀ ω, (e, maskZero S, maskZero Sbar) = coldYφ E V Vb φV φVb S Sbar ω → p ω = 0 :=
        fun ω hy ↦ by
          by_contra hω0
          exact he ((PMF.mem_support_map_iff E p _).2
            ⟨ω, (p.mem_support_iff ω).2 hω0, (Prod.mk.inj hy).1.symm⟩)
      rw [Finset.sum_eq_zero fun ω _ ↦ by
          by_cases hy : (e, maskZero S, maskZero Sbar) = coldYφ E V Vb φV φVb S Sbar ω <;>
            simp [hy, h0 ω],
        show p.map (coldYφ E V Vb φV φVb S Sbar) (e, maskZero S, maskZero Sbar) = 0 from by
          rw [PMF.map_apply, tsum_fintype]
          exact Finset.sum_eq_zero fun ω _ ↦ by
            by_cases hy : (e, maskZero S, maskZero Sbar) = coldYφ E V Vb φV φVb S Sbar ω <;>
              simp [hy, h0 ω], zero_mul]
  · have hterm : ∀ ω : Ω, p ω * (if (e, mV, mVb) = coldYφ E V Vb φV φVb S Sbar ω then
        ∑ a : Fin M, if u = coldU0 X E F φF wFun S Sbar rFun (ω, a) then (M : ℝ≥0∞)⁻¹ else 0
        else 0) =
        (if (e, mV, mVb) = coldYφ E V Vb φV φVb S Sbar ω then p ω else 0) * (kU : ℝ≥0∞)⁻¹ :=
      fun ω ↦ by
        by_cases hω0 : p ω = 0
        · simp [hω0]
        · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
          by_cases hy : (e, mV, mVb) = coldYφ E V Vb φV φVb S Sbar ω
          · have hnm : ¬ (maskRV (fun ω i ↦ φV i (V ω i)) S ω = maskZero S ∧
                maskRV (fun ω i ↦ φVb i (Vb ω i)) Sbar ω = maskZero Sbar) := fun ⟨h1, h2⟩ ↦
              hm ⟨(Prod.mk.inj (Prod.mk.inj hy).2).1.trans h1,
                (Prod.mk.inj (Prod.mk.inj hy).2).2.trans h2⟩
            have hnot : ¬ (φF (F ω) = 0 ∨
                (φF (F ω) = 1 ∧ satIndicator (wFun (X ω)) S Sbar = true)) :=
              fun h ↦ hnm ((hZM ω hω).2 h)
            have hf0 : φF (F ω) ≠ 0 := fun h ↦ hnot (Or.inl h)
            have hf1 : φF (F ω) = 1 :=
              (fin_two_cases_addenda (φF (F ω))).resolve_left hf0
            have hs : satIndicator (wFun (X ω)) S Sbar ≠ true := fun h ↦ hnot (Or.inr ⟨hf1, h⟩)
            rw [ite_eq_left hy, hFib ω hω u, ite_eq_right hf0, ite_eq_right hs, ite_eq_left hy]
          · simp [hy]
    simp_rw [hterm, ← Finset.sum_mul, PMF.map_apply, tsum_fintype]; convert rfl

private lemma cold_u0_law {Ω αE αV αVb : Type*} [Finite Ω] [Finite αE] [Finite αV] [Finite αVb]
    {k kU M : ℕ} [NeZero kU] [NeZero M] {p : PMF Ω} {E : Ω → αE}
    {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {φV : Fin (k + 1) → αV → Fin 2} {φVb : Fin (k + 1) → αVb → Fin 2}
    (S Sbar : Finset (Fin (k + 1))) (U₀ : Ω × Fin M → Fin kU)
    (hmarg : ∀ y u, (prodPMF p (PMF.uniformFintype (Fin M))).map
        (fun z ↦ (coldYφ E V Vb φV φVb S Sbar z.1, U₀ z)) (y, u) =
      p.map (coldYφ E V Vb φV φVb S Sbar) y * (kU : ℝ≥0∞)⁻¹) :
    (prodPMF p (PMF.uniformFintype (Fin M))).map U₀ = PMF.uniformFintype (Fin kU) := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω; have : Fintype αE := Fintype.ofFinite αE
  have : Fintype αV := Fintype.ofFinite αV; have : Fintype αVb := Fintype.ofFinite αVb
  ext u
  have hcomp : (prodPMF p (PMF.uniformFintype (Fin M))).map U₀ =
      ((prodPMF p (PMF.uniformFintype (Fin M))).map
        (fun z ↦ (coldYφ E V Vb φV φVb S Sbar z.1, U₀ z))).map Prod.snd := by rw [PMF.map_comp]; rfl
  rw [hcomp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  trans ∑ y, p.map (coldYφ E V Vb φV φVb S Sbar) y * (kU : ℝ≥0∞)⁻¹
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single u]
    · simpa using hmarg y u
    · intro u' _ hu'; simp [hu'.symm]
    · intro hm; exact absurd (Finset.mem_univ u) hm
  · rw [← Finset.sum_mul, show (∑ y, p.map (coldYφ E V Vb φV φVb S Sbar) y) = 1 by
      simpa [tsum_fintype] using (p.map (coldYφ E V Vb φV φVb S Sbar)).tsum_coe,
      one_mul, PMF.uniformFintype_apply, Fintype.card_fin]

private lemma cold_mi_u0 {Ω αE αV αVb : Type*} [Fintype αE] [Fintype αV]
    [Fintype αVb] {k kU M : ℕ} [NeZero kU] [NeZero M] {p : PMF Ω} {E : Ω → αE}
    {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {φV : Fin (k + 1) → αV → Fin 2} {φVb : Fin (k + 1) → αVb → Fin 2}
    (iV : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (S Sbar : Finset (Fin (k + 1))) (U₀ : Ω × Fin M → Fin kU)
    (hmarg : ∀ y u, (prodPMF p (PMF.uniformFintype (Fin M))).map
        (fun z ↦ (coldYφ E V Vb φV φVb S Sbar z.1, U₀ z)) (y, u) =
      p.map (coldYφ E V Vb φV φVb S Sbar) y * (kU : ℝ≥0∞)⁻¹)
    (hU₀_law : (prodPMF p (PMF.uniformFintype (Fin M))).map U₀ = PMF.uniformFintype (Fin kU)) :
    mutualInfoBits (prodPMF p (PMF.uniformFintype (Fin M))) U₀
      (fun z ↦ (E z.1, maskRV (fun z ↦ V z.1) S z, maskRV (fun z ↦ Vb z.1) Sbar z)) = 0 := by
  classical
  let p₀ := prodPMF p (PMF.uniformFintype (Fin M)); let Yφ := coldYφ E V Vb φV φVb S Sbar
  have hMI_Yφ : mutualInfoBits p₀ U₀ (fun z ↦ Yφ z.1) = 0 :=
    (mutualInfoBits_eq_zero_iff _ _ _).2 fun u y ↦ by
      have hswap : p₀.map (fun z ↦ (U₀ z, Yφ z.1)) (u, y) =
          p₀.map (fun z ↦ (Yφ z.1, U₀ z)) (y, u) := by
        rw [PMF.map_apply, PMF.map_apply]; refine tsum_congr fun z ↦ ?_
        by_cases h1 : (u, y) = (U₀ z, Yφ z.1)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; simp
        · have h2 : (y, u) ≠ (Yφ z.1, U₀ z) :=
            fun h ↦ h1 (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          simp [h1, h2]
      have hYm : p₀.map (fun z ↦ Yφ z.1) y = p.map Yφ y := by
        rw [show (fun z : Ω × Fin M ↦ Yφ z.1) = Yφ ∘ Prod.fst from rfl,
          ← PMF.map_comp, prodPMF_map_fst]
      rw [hswap, hmarg y u, hU₀_law, PMF.uniformFintype_apply, Fintype.card_fin, hYm, mul_comm]
  have h1 : condEntropyBits p₀ (fun z ↦ (E z.1, maskRV (fun z ↦ V z.1) S z,
      maskRV (fun z ↦ Vb z.1) Sbar z)) (fun z ↦ Yφ z.1) = 0 := by
    refine (condEntropyBits_eq_zero_iff_exists_fun p₀ _ _).2 ?_
    obtain ⟨ω₀, _⟩ := p.support_nonempty
    refine ⟨fun y ↦ if hy : ∃ ω ∈ p.support, Yφ ω = y then
      let ω' := Classical.choose hy
      (E ω', maskRV V S ω', maskRV Vb Sbar ω') else (E ω₀, maskRV V S ω₀, maskRV Vb Sbar ω₀),
      fun ⟨ω, a⟩ hz ↦ ?_⟩
    have hω : ω ∈ p.support := by
      have hnz := (p₀.mem_support_iff (ω, a)).1 hz; rw [prodPMF_apply] at hnz
      exact (p.mem_support_iff ω).2 fun h0 ↦ hnz (by simp [h0])
    have hex : ∃ ω' ∈ p.support, Yφ ω' = Yφ ω := ⟨ω, hω, rfl⟩
    have hmV : maskRV (fun z : Ω × Fin M ↦ V z.1) S (ω, a) = maskRV V S ω :=
      funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
    have hmVb : maskRV (fun z : Ω × Fin M ↦ Vb z.1) Sbar (ω, a) = maskRV Vb Sbar ω :=
      funext fun i ↦ by by_cases hi : i ∈ Sbar <;> simp [hi]
    dsimp only; rw [hmV, hmVb, dite_eq_left hex]
    obtain ⟨hω', hY'⟩ := Classical.choose_spec hex; dsimp only [Yφ, coldYφ] at hY'
    have hm1 : maskRV V S (Classical.choose hex) = maskRV V S ω := funext fun i ↦ by
      by_cases hi : i ∈ S
      · simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq]
        have := congrFun (Prod.mk.inj (Prod.mk.inj hY').2).1 i
        simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq] at this
        exact iV i _ ((PMF.mem_support_map_iff _ p _).2 ⟨_, hω', rfl⟩)
          _ ((PMF.mem_support_map_iff _ p _).2 ⟨_, hω, rfl⟩) this
      · simp [maskRV_apply, hi]
    have hm2 : maskRV Vb Sbar (Classical.choose hex) = maskRV Vb Sbar ω := funext fun i ↦ by
      by_cases hi : i ∈ Sbar
      · simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq]
        have := congrFun (Prod.mk.inj (Prod.mk.inj hY').2).2 i
        simp only [maskRV_apply, hi, ↓reduceIte, Option.some.injEq] at this
        exact iVb i _ ((PMF.mem_support_map_iff _ p _).2 ⟨_, hω', rfl⟩)
          _ ((PMF.mem_support_map_iff _ p _).2 ⟨_, hω, rfl⟩) this
      · simp [maskRV_apply, hi]
    exact Prod.ext (Prod.mk.inj hY').1.symm (Prod.ext hm1.symm hm2.symm)
  have h2 : condEntropyBits p₀ (fun z ↦ Yφ z.1) (fun z ↦ (E z.1, maskRV (fun z ↦ V z.1) S z,
      maskRV (fun z ↦ Vb z.1) Sbar z)) = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p₀ _ _).2
      ⟨fun t ↦ (t.1, fun i ↦ Option.map (φV i) (t.2.1 i), fun i ↦ Option.map (φVb i) (t.2.2 i)),
        fun ⟨ω, _⟩ _ ↦ Prod.ext rfl (Prod.ext
          (funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi, Yφ, coldYφ])
          (funext fun i ↦ by by_cases hi : i ∈ Sbar <;> simp [hi, Yφ, coldYφ]))⟩
  rw [mutualInfoBits_def, condMutualInfoBits_comm,
    condMutualInfoBits_congr_func_left h1 h2 U₀ (fun _ ↦ ()), condMutualInfoBits_comm,
    ← mutualInfoBits_def]; exact hMI_Yφ

private lemma cold_ce_f0 {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k kU M : ℕ}
    [NeZero kU] [NeZero M] {p : PMF Ω} {B : Ω → β} {X : Ω → γ} {W : Ω → Fin (k + 1) → αW}
    {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb} {F : Ω → αF} {E : Ω → αE}
    {φF : αF → Fin 2} {φW : Fin (k + 1) → αW → Fin 2} {φV : Fin (k + 1) → αV → Fin 2}
    {φVb : Fin (k + 1) → αVb → Fin 2} {wFun : γ → Fin (k + 1) → Fin 2}
    (ctx : ColdBasis p B X W V Vb F φF φW φV φVb wFun) (S Sbar : Finset (Fin (k + 1)))
    (rFun : αE → ℕ) (hr_lt : ∀ e ∈ (p.map E).support, rFun e < kU)
    (hpos : ∀ e ∈ (p.map E).support, 0 < satCount p X E wFun S Sbar e → 0 < rFun e)
    (hrM : ∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≠ 0 → rFun e ∣ M)
    (hsM : ∀ e ∈ (p.map E).support, (kU - rFun e) ∣ M) :
    condEntropyBits (prodPMF p (PMF.uniformFintype (Fin M))) (F ∘ Prod.fst)
      (fun z ↦ (maskRV (fun z ↦ V z.1) S z, maskRV (fun z ↦ Vb z.1) Sbar z, E z.1,
        coldU0 (kU := kU) X E F φF wFun S Sbar rFun z)) = 0 := by
  classical
  obtain ⟨ω₀, _⟩ := p.support_nonempty
  refine (condEntropyBits_eq_zero_iff_exists_fun _ _ _).2
    ⟨fun ⟨mV, mVb, e, u⟩ ↦
      let b : Fin 2 := if (fun i ↦ Option.map (φV i) (mV i)) = maskZero S ∧
          (fun i ↦ Option.map (φVb i) (mVb i)) = maskZero Sbar then
        if u.1 < rFun e then 1 else 0 else 1
      if h : ∃ a ∈ (p.map F).support, φF a = b then Classical.choose h else F ω₀,
      fun ⟨ω, a⟩ hz ↦ ?_⟩
  have hω : ω ∈ p.support := by
    have hnz := ((prodPMF p (PMF.uniformFintype (Fin M))).mem_support_iff (ω, a)).1 hz
    rw [prodPMF_apply] at hnz; exact (p.mem_support_iff ω).2 fun h0 ↦ hnz (by simp [h0])
  have heE : E ω ∈ (p.map E).support := (PMF.mem_support_map_iff E p _).2 ⟨ω, hω, rfl⟩
  have hmV : (fun i ↦ Option.map (φV i) (maskRV V S ω i)) =
      maskRV (fun ω i ↦ φV i (V ω i)) S ω := funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
  have hmVb : (fun i ↦ Option.map (φVb i) (maskRV Vb Sbar ω i)) =
      maskRV (fun ω i ↦ φVb i (Vb ω i)) Sbar ω :=
    funext fun i ↦ by by_cases hi : i ∈ Sbar <;> simp [hi]
  have hZM := cold_zeroMask_iff ctx.hrel wFun ctx.hW_fun S Sbar ω hω
  have hb_eq : (if (fun i ↦ Option.map (φV i) (maskRV V S ω i)) = maskZero S ∧
      (fun i ↦ Option.map (φVb i) (maskRV Vb Sbar ω i)) = maskZero Sbar then
      if (coldU0 (kU := kU) X E F φF wFun S Sbar rFun (ω, a)).1 < rFun (E ω) then (1 : Fin 2)
      else 0 else 1) = φF (F ω) := by
    rw [hmV, hmVb]
    rcases fin_two_cases_addenda (φF (F ω)) with hf0 | hf1
    · rw [ite_eq_left (hZM.2 (Or.inl hf0))]
      have hsub := uBlock_lt_div (kU := kU) (M := M) (x₀ := rFun (E ω))
        (Nat.sub_pos_of_lt (hr_lt _ heE)) (by have := hr_lt _ heE; omega) (hsM _ heE) a
      have hge : ¬ (coldU0 (kU := kU) X E F φF wFun S Sbar rFun (ω, a)).1 < rFun (E ω) := by
        dsimp only [coldU0]; rw [ite_eq_left hf0]; exact Nat.not_lt.2 hsub.2.1
      rw [ite_eq_right hge, hf0]
    · by_cases hs : satIndicator (wFun (X ω)) S Sbar = true
      · rw [ite_eq_left (hZM.2 (Or.inr ⟨hf1, hs⟩))]
        have hcnt_pos : 0 < satCount p X E wFun S Sbar (E ω) := by
          rw [satCount_eq_card_filter p X E wFun _ _ _ inferInstance]
          exact Finset.card_pos.2 ⟨X ω, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2 ⟨ω, hω, rfl⟩), hs⟩⟩
        have hsub := uBlock_lt_div (kU := kU) (M := M) (x₀ := 0) (hpos _ heE hcnt_pos)
          (by have := hr_lt _ heE; omega) (hrM _ heE hcnt_pos.ne') a
        have hlt : (coldU0 (kU := kU) X E F φF wFun S Sbar rFun (ω, a)).1 < rFun (E ω) := by
          dsimp only [coldU0]; rw [ite_eq_right (by rw [hf1]; decide), ite_eq_left hs]
          simpa using hsub.2.2
        rw [ite_eq_left hlt, hf1]
      · have hnm : ¬ (maskRV (fun ω i ↦ φV i (V ω i)) S ω = maskZero S ∧
            maskRV (fun ω i ↦ φVb i (Vb ω i)) Sbar ω = maskZero Sbar) := fun h ↦ by
          rcases hZM.1 h with h0 | ⟨_, hhs⟩ <;>
            first | exact absurd (hf1.symm.trans h0) (by decide) | exact hs hhs
        rw [ite_eq_right hnm, hf1]
  have hmV' : maskRV (fun z : Ω × Fin M ↦ V z.1) S (ω, a) = maskRV V S ω :=
    funext fun i ↦ by by_cases hi : i ∈ S <;> simp [hi]
  have hmVb' : maskRV (fun z : Ω × Fin M ↦ Vb z.1) Sbar (ω, a) = maskRV Vb Sbar ω :=
    funext fun i ↦ by by_cases hi : i ∈ Sbar <;> simp [hi]
  dsimp only; rw [show (if (fun i ↦ Option.map (φV i) (maskRV (fun z ↦ V z.1) S (ω, a) i)) =
      maskZero S ∧ (fun i ↦ Option.map (φVb i) (maskRV (fun z ↦ Vb z.1) Sbar (ω, a) i)) =
      maskZero Sbar then if (coldU0 (kU := kU) X E F φF wFun S Sbar rFun (ω, a)).1 <
      rFun (E ω) then (1 : Fin 2) else 0 else 1) = φF (F ω) by rw [hmV', hmVb']; exact hb_eq]
  have hex : ∃ a ∈ (p.map F).support, φF a = φF (F ω) :=
    ⟨F ω, (PMF.mem_support_map_iff F p _).2 ⟨ω, hω, rfl⟩, rfl⟩
  rw [dite_eq_left hex]
  exact (ctx.iF _ (Classical.choose_spec hex).1 _
    ((PMF.mem_support_map_iff F p _).2 ⟨ω, hω, rfl⟩) (Classical.choose_spec hex).2).symm

private lemma prodPMF_assoc_map {Ω M Aux : Type*} [Finite Ω] [Fintype M] [Fintype Aux]
    [Nonempty M] [Nonempty Aux] (p : PMF Ω) :
    (prodPMF p (PMF.uniformFintype (M × Aux))).map
        (fun z : Ω × (M × Aux) ↦ ((z.1, z.2.1), z.2.2)) =
      prodPMF (prodPMF p (PMF.uniformFintype M)) (PMF.uniformFintype Aux) := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω; ext ⟨⟨ω, a⟩, x⟩
  rw [PMF.map_apply, tsum_eq_single (ω, (a, x))]
  · rw [ite_eq_left rfl, prodPMF_apply, prodPMF_apply, prodPMF_apply,
      PMF.uniformFintype_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
      Fintype.card_prod, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc]
  · intro ⟨ω', a', x'⟩ hne
    have hne' : ((ω, a), x) ≠ ((ω', a'), x') := fun h ↦ hne <| by cases h; rfl
    simp [hne']

private lemma predSatBase_of_splitsUniformly_block {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω]
    [Fintype β] [Fintype γ] [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF]
    {k : ℕ} {p : PMF Ω} {B : Ω → β} (hB : IsUniformOnSupport p B) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} {φF : αF → Fin 2} {φW : Fin (k + 1) → αW → Fin 2}
    {φV : Fin (k + 1) → αV → Fin 2} {φVb : Fin (k + 1) → αVb → Fin 2}
    {wFun : γ → Fin (k + 1) → Fin 2} (ctx : ColdBasis p B X W V Vb F φF φW φV φVb wFun)
    {E : Ω → αE} {l : ℕ} (hSplit : SplitsUniformly p X E l) {kU : ℕ} [NeZero kU]
    (rk : UnifRatParams kU) (rk1 : UnifRatParams (kU + 1)) (S Sbar : Finset (Fin (k + 1)))
    (rFun : αE → ℕ) (hr_lt : ∀ e ∈ (p.map E).support, rFun e < kU)
    (hpos : ∀ e ∈ (p.map E).support, 0 < satCount p X E wFun S Sbar e → 0 < rFun e)
    (heq_cnt : ∀ e ∈ (p.map E).support,
      satCount p X E wFun S Sbar e * kU = rFun e * (l + satCount p X E wFun S Sbar e))
    (M : ℕ) [NeZero M] (hkM : kU ∣ M)
    (hrM : ∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≠ 0 → rFun e ∣ M)
    (hsM : ∀ e ∈ (p.map E).support, (kU - rFun e) ∣ M) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predSatBase (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) kU rk rk1 S Sbar
        (E ∘ Prod.fst) (fun z ↦ V z.1) (fun z ↦ Vb z.1) (F ∘ Prod.fst) := by
  classical
  let U₀ : Ω × Fin M → Fin kU := coldU0 (kU := kU) (M := M) X E F φF wFun S Sbar rFun
  let q₀ : PMF (Ω × Fin M) := prodPMF p (PMF.uniformFintype (Fin M))
  have hfst : q₀.map Prod.fst = p := prodPMF_map_fst p (PMF.uniformFintype (Fin M))
  have hmarg := cold_ymarg_u0 ctx hSplit S Sbar rFun hr_lt hpos heq_cnt hkM hrM hsM
  have hU₀_law := cold_u0_law S Sbar U₀ hmarg
  have hMI_U₀ := cold_mi_u0 ctx.iV ctx.iVb S Sbar U₀ hmarg hU₀_law
  have hCE_F₀ := cold_ce_f0 (kU := kU) (M := M) ctx S Sbar rFun hr_lt hpos hrM hsM
  obtain ⟨Aux, hFinA, hNEA, hSat⟩ := predSatBase_lift_from_U0
    ((isUniformOnSupport_comp_map hfst B).2 hB)
    (by rw [supportCardRV_comp_map hfst B, ctx.hBc]) (kU := kU) rk rk1 S Sbar
    (E ∘ Prod.fst) (fun z ↦ V z.1) (fun z ↦ Vb z.1) (F ∘ Prod.fst) U₀ hU₀_law hMI_U₀ hCE_F₀
  have hle : Fintype.card ((Ω × Fin M) × Aux) ≤ Fintype.card (Ω × (Fin M × Aux)) := by
    simp only [Fintype.card_prod, mul_assoc, le_refl]
  have hres := predSatBase_comp_map (prodPMF_assoc_map (M := Fin M) (Aux := Aux) p) hle hSat
  exact ⟨Fin M × Aux, inferInstance, ⟨(0, Classical.arbitrary Aux)⟩, hres⟩

/-- General "if" direction of Lemma `\label{lemma:cold1}` (`Section 4.4`, line 803). -/
theorem lemma_cold1_if {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ} {p : PMF Ω}
    {B : Ω → β} (hB : IsUniformOnSupport p B) (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B X W V Vb F) {φF : αF → Fin 2}
    {φW : Fin (k + 1) → αW → Fin 2} {φV : Fin (k + 1) → αV → Fin 2}
    {φVb : Fin (k + 1) → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iV : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin (k + 1),
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (wFun : γ → Fin (k + 1) → Fin 2)
    (hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω))
    {E : Ω → αE} (hSplit : SplitsUniformly p X E 2) (S Sbar : Finset (Fin (k + 1)))
    (hCnt : ∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≠ 1) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predSatNeHalf (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) S Sbar
        (E ∘ Prod.fst) (fun z ↦ V z.1) (fun z ↦ Vb z.1) (F ∘ Prod.fst) := by
  classical
  have hle2 : ∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≤ 2 := fun e he ↦ by
    have hSp := hSplit; rw [splitsUniformly_def] at hSp
    obtain ⟨Se, hSe_card, hSe_supp, _⟩ := hSp.2.2 e he; rw [satCount_def, ← hSe_card]
    exact Finset.card_le_card fun x hx ↦
      (hSe_supp x).1 (@Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.1 hx).2.1
  let rFun : αE → ℕ := fun e ↦ if satCount p X E wFun S Sbar e = 0 then 0 else 1
  refine predSatBase_of_splitsUniformly_block hB
    ⟨hBc, hCold, iF, iV, iVb, hF_law, hrel, hW_fun⟩ hSplit unifRat2 unifRat3 S Sbar rFun
    (fun _ _ ↦ by dsimp [rFun]; split_ifs <;> omega)
    (fun _ _ h ↦ by dsimp [rFun]; split_ifs with h0 <;> omega)
    (fun e he ↦ by
      have := hle2 e he; have := hCnt e he; dsimp [rFun]
      split_ifs with h0
      · simp [h0]
      · rw [show satCount p X E wFun S Sbar e = 2 by omega])
    2 ⟨1, rfl⟩
    (fun _ _ h ↦ by
      dsimp [rFun]
      split_ifs with h0
      · exact absurd h0 h
      · decide)
    (fun _ _ ↦ by dsimp [rFun]; split_ifs <;> decide)

/-- General "if" direction of Lemma `\label{lemma:cold2}` (`Section 4.4`, line 808). -/
theorem lemma_cold2_if {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ} {p : PMF Ω}
    {B : Ω → β} (hB : IsUniformOnSupport p B) (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B X W V Vb F) {φF : αF → Fin 2}
    {φW : Fin (k + 1) → αW → Fin 2} {φV : Fin (k + 1) → αV → Fin 2}
    {φVb : Fin (k + 1) → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iV : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin (k + 1),
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (wFun : γ → Fin (k + 1) → Fin 2)
    (hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω))
    {E : Ω → αE} (hSplit : SplitsUniformly p X E 2) (S Sbar : Finset (Fin (k + 1)))
    (hCnt : ∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≤ 1) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predSatLeHalf (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) S Sbar
        (E ∘ Prod.fst) (fun z ↦ V z.1) (fun z ↦ Vb z.1) (F ∘ Prod.fst) :=
  predSatBase_of_splitsUniformly_block hB ⟨hBc, hCold, iF, iV, iVb, hF_law, hrel, hW_fun⟩
    hSplit unifRat3 unifRat4 S Sbar (fun e ↦ satCount p X E wFun S Sbar e)
    (fun e he ↦ Nat.lt_of_le_of_lt (hCnt e he) (by decide)) (fun _ _ h ↦ h)
    (fun e he ↦ by have := hCnt e he; interval_cases satCount p X E wFun S Sbar e <;> decide)
    6 ⟨2, rfl⟩
    (fun e he h ↦ by
      have := hCnt e he
      interval_cases satCount p X E wFun S Sbar e <;> first | exact absurd rfl h | decide)
    (fun e he ↦ by have := hCnt e he; interval_cases satCount p X E wFun S Sbar e <;> decide)

/-- General "if" direction of Lemma `\label{lemma:cold3}` (`Section 4.4`, line 813). -/
theorem lemma_cold3_if {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ} {p : PMF Ω}
    {B : Ω → β} (hB : IsUniformOnSupport p B) (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B X W V Vb F) {φF : αF → Fin 2}
    {φW : Fin (k + 1) → αW → Fin 2} {φV : Fin (k + 1) → αV → Fin 2}
    {φVb : Fin (k + 1) → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iV : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin (k + 1),
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (wFun : γ → Fin (k + 1) → Fin 2)
    (hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω))
    {E : Ω → αE} (hSplit : SplitsUniformly p X E 4) (S Sbar : Finset (Fin (k + 1)))
    (hCnt : ∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≤ 3) :
    ∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predSatLeThreeQuarters (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) S Sbar
        (E ∘ Prod.fst) (fun z ↦ V z.1) (fun z ↦ Vb z.1) (F ∘ Prod.fst) := by
  let rFun : αE → ℕ := fun e ↦
    match satCount p X E wFun S Sbar e with | 0 => 0 | 1 => 21 | 2 => 35 | _ => 45
  refine predSatBase_of_splitsUniformly_block hB ⟨hBc, hCold, iF, iV, iVb, hF_law, hrel, hW_fun⟩
    hSplit unifRat105 unifRat106 S Sbar rFun (fun _ _ ↦ by dsimp [rFun]; split <;> omega)
    (fun _ _ h ↦ by dsimp [rFun]; split <;> omega)
    (fun e he ↦ by
      have := hCnt e he; dsimp [rFun]; interval_cases satCount p X E wFun S Sbar e <;> decide)
    1260 ⟨12, rfl⟩
    (fun e he h ↦ by
      have := hCnt e he; dsimp [rFun]
      interval_cases satCount p X E wFun S Sbar e <;> first | exact absurd rfl h | decide)
    (fun e he ↦ by
      have := hCnt e he; dsimp [rFun]; interval_cases satCount p X E wFun S Sbar e <;> decide)

private lemma satCount_prod_fst {Ω γ αE Aux : Type*} [Fintype γ] [Fintype Aux] [Nonempty Aux]
    {k : ℕ} (p : PMF Ω) (X : Ω → γ) (E : Ω → αE) (wFun : γ → Fin k → Fin 2)
    (S Sbar : Finset (Fin k)) (e : αE) :
    satCount (prodPMF p (PMF.uniformFintype Aux)) (X ∘ Prod.fst) (E ∘ Prod.fst) wFun S Sbar e =
      satCount p X E wFun S Sbar e := by
  have hfst := prodPMF_map_fst p (PMF.uniformFintype Aux)
  have hmap : (prodPMF p (PMF.uniformFintype Aux)).map
      (fun z ↦ ((X ∘ Prod.fst) z, (E ∘ Prod.fst) z)) = p.map (fun ω ↦ (X ω, E ω)) := by
    rw [show (fun z : Ω × Aux ↦ ((X ∘ Prod.fst) z, (E ∘ Prod.fst) z)) =
        (fun ω ↦ (X ω, E ω)) ∘ Prod.fst from rfl, ← PMF.map_comp, hfst]
  simp only [satCount_def]; congr 2; ext x; rw [hmap]

private lemma cold_only_if_prod_fst_count {Ω β γ αE αW αV αVb αF Aux : Type*} [Fintype Ω]
    [Fintype β] [Fintype γ] [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF]
    [Fintype Aux] [Nonempty Aux] {k kU l : ℕ} [NeZero kU] {rk : UnifRatParams kU}
    {rk1 : UnifRatParams (kU + 1)} {p : PMF Ω} {B : Ω → β} {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} {φF : αF → Fin 2} {φW : Fin (k + 1) → αW → Fin 2}
    {φV : Fin (k + 1) → αV → Fin 2} {φVb : Fin (k + 1) → αVb → Fin 2}
    {wFun : γ → Fin (k + 1) → Fin 2} (ctx : ColdBasis p B X W V Vb F φF φW φV φVb wFun)
    {E : Ω → αE} (hSplit : SplitsUniformly p X E l) {S Sbar : Finset (Fin (k + 1))}
    (hSat : predSatBase (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) kU rk rk1 S Sbar
      (E ∘ Prod.fst) (fun z ↦ V z.1) (fun z ↦ Vb z.1) (F ∘ Prod.fst))
    (e : αE) (he : e ∈ (p.map E).support) :
    satCount p X E wFun S Sbar e ≤ l ∧ ∃ r : ℕ, r ≤ kU ∧
      satCount p X E wFun S Sbar e * kU = r * (l + satCount p X E wFun S Sbar e) := by
  classical
  have hfst := prodPMF_map_fst p (PMF.uniformFintype Aux)
  have hsupp : ∀ z ∈ (prodPMF p (PMF.uniformFintype Aux)).support, z.1 ∈ p.support := fun z hz ↦ by
    have hz' : z.1 ∈ ((prodPMF p (PMF.uniformFintype Aux)).map Prod.fst).support :=
      (PMF.mem_support_map_iff Prod.fst _ z.1).2 ⟨z, hz, rfl⟩
    rwa [hfst] at hz'
  have hle : Fintype.card Ω ≤ Fintype.card (Ω × Aux) := by
    simpa [Fintype.card_prod] using Nat.le_mul_of_pos_right (Fintype.card Ω) Fintype.card_pos
  have hmapF : (prodPMF p (PMF.uniformFintype Aux)).map (F ∘ Prod.fst) = p.map F := by
    rw [← PMF.map_comp, hfst]
  have hmapE : (prodPMF p (PMF.uniformFintype Aux)).map (E ∘ Prod.fst) = p.map E := by
    rw [← PMF.map_comp, hfst]
  have hmapV : ∀ i, (prodPMF p (PMF.uniformFintype Aux)).map (fun z ↦ (V ∘ Prod.fst) z i) =
      p.map (fun ω ↦ V ω i) := fun i ↦ by
    rw [show (fun z : Ω × Aux ↦ (V ∘ Prod.fst) z i) = (fun ω ↦ V ω i) ∘ Prod.fst from rfl,
      ← PMF.map_comp, hfst]
  have hmapVb : ∀ i, (prodPMF p (PMF.uniformFintype Aux)).map (fun z ↦ (Vb ∘ Prod.fst) z i) =
      p.map (fun ω ↦ Vb ω i) := fun i ↦ by
    rw [show (fun z : Ω × Aux ↦ (Vb ∘ Prod.fst) z i) = (fun ω ↦ Vb ω i) ∘ Prod.fst from rfl,
      ← PMF.map_comp, hfst]
  have hle_l : satCount p X E wFun S Sbar e ≤ l := by
    have hSp := hSplit; rw [splitsUniformly_def] at hSp
    obtain ⟨Se, hSe_card, hSe_supp, _⟩ := hSp.2.2 e he; rw [satCount_def, ← hSe_card]
    exact Finset.card_le_card fun x hx ↦
      (hSe_supp x).1 (@Finset.mem_filter _ _ (Classical.decPred _) _ _ |>.1 hx).2.1
  obtain ⟨r, hr, hcnt⟩ := lemma_cold_count_eq_with (by rw [supportCardRV_comp_map hfst B, ctx.hBc])
    (predCold_comp_map hfst hle ctx.hCold)
    (fun x₁ hx₁ x₂ hx₂ ↦ ctx.iF x₁ (hmapF ▸ hx₁) x₂ (hmapF ▸ hx₂))
    (fun i x₁ hx₁ x₂ hx₂ ↦ ctx.iV i x₁ (hmapV i ▸ hx₁) x₂ (hmapV i ▸ hx₂))
    (fun i x₁ hx₁ x₂ hx₂ ↦ ctx.iVb i x₁ (hmapVb i ▸ hx₁) x₂ (hmapVb i ▸ hx₂))
    (by rw [show φF ∘ (F ∘ Prod.fst) = (φF ∘ F) ∘ Prod.fst from rfl,
      ← PMF.map_comp, hfst, ctx.hF_law])
    (fun z hz i ↦ ctx.hrel z.1 (hsupp z hz) i) wFun (fun z hz ↦ ctx.hW_fun z.1 (hsupp z hz))
    (splitsUniformly_comp_map hfst hSplit) hSat e (hmapE.symm ▸ he)
  rw [satCount_prod_fst] at hcnt; exact ⟨hle_l, r, hr, hcnt⟩

/-- Full bidirectional equivalence for `\label{lemma:cold1}` (`Section 4.4`, line 803). -/
theorem lemma_cold1_iff {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ} {p : PMF Ω}
    {B : Ω → β} (hB : IsUniformOnSupport p B) (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B X W V Vb F) {φF : αF → Fin 2}
    {φW : Fin (k + 1) → αW → Fin 2} {φV : Fin (k + 1) → αV → Fin 2}
    {φVb : Fin (k + 1) → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iV : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin (k + 1),
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (wFun : γ → Fin (k + 1) → Fin 2)
    (hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω))
    {E : Ω → αE} (hSplit : SplitsUniformly p X E 2) (S Sbar : Finset (Fin (k + 1))) :
    (∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predSatNeHalf (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) S Sbar
        (E ∘ Prod.fst) (fun z ↦ V z.1) (fun z ↦ Vb z.1) (F ∘ Prod.fst)) ↔
    (∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≠ 1) := by
  refine ⟨?_, lemma_cold1_if hB hBc hCold iF iV iVb hF_law hrel wFun hW_fun hSplit S Sbar⟩
  rintro ⟨Aux, _, _, hSat⟩ e he h1
  obtain ⟨_, r, hr, hcnt⟩ := cold_only_if_prod_fst_count
    ⟨hBc, hCold, iF, iV, iVb, hF_law, hrel, hW_fun⟩ hSplit hSat e he
  rw [h1] at hcnt; omega

/-- Full bidirectional equivalence for `\label{lemma:cold2}` (`Section 4.4`, line 808). -/
theorem lemma_cold2_iff {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ} {p : PMF Ω}
    {B : Ω → β} (hB : IsUniformOnSupport p B) (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B X W V Vb F) {φF : αF → Fin 2}
    {φW : Fin (k + 1) → αW → Fin 2} {φV : Fin (k + 1) → αV → Fin 2}
    {φVb : Fin (k + 1) → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iV : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin (k + 1),
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (wFun : γ → Fin (k + 1) → Fin 2)
    (hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω))
    {E : Ω → αE} (hSplit : SplitsUniformly p X E 2) (S Sbar : Finset (Fin (k + 1))) :
    (∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predSatLeHalf (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) S Sbar
        (E ∘ Prod.fst) (fun z ↦ V z.1) (fun z ↦ Vb z.1) (F ∘ Prod.fst)) ↔
    (∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≤ 1) := by
  refine ⟨?_, lemma_cold2_if hB hBc hCold iF iV iVb hF_law hrel wFun hW_fun hSplit S Sbar⟩
  rintro ⟨Aux, _, _, hSat⟩ e he
  obtain ⟨_, r, hr, hcnt⟩ := cold_only_if_prod_fst_count
    ⟨hBc, hCold, iF, iV, iVb, hF_law, hrel, hW_fun⟩ hSplit hSat e he
  by_contra hgt; have h2 : satCount p X E wFun S Sbar e = 2 := by omega
  rw [h2] at hcnt; omega

/-- Full bidirectional equivalence for `\label{lemma:cold3}` (`Section 4.4`, line 813). -/
theorem lemma_cold3_iff {Ω β γ αE αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype γ]
    [Fintype αE] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ} {p : PMF Ω}
    {B : Ω → β} (hB : IsUniformOnSupport p B) (hBc : supportCardRV p B = 2) {X : Ω → γ}
    {W : Ω → Fin (k + 1) → αW} {V : Ω → Fin (k + 1) → αV} {Vb : Ω → Fin (k + 1) → αVb}
    {F : Ω → αF} (hCold : predCold p B X W V Vb F) {φF : αF → Fin 2}
    {φW : Fin (k + 1) → αW → Fin 2} {φV : Fin (k + 1) → αV → Fin 2}
    {φVb : Fin (k + 1) → αVb → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iV : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂)
    (iVb : ∀ i : Fin (k + 1), ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
      ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hrel : ∀ ω ∈ p.support, ∀ i : Fin (k + 1),
      φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
      φVb i (Vb ω i) = φW i (W ω i) * φF (F ω))
    (wFun : γ → Fin (k + 1) → Fin 2)
    (hW_fun : ∀ ω ∈ p.support, (fun i ↦ φW i (W ω i)) = wFun (X ω))
    {E : Ω → αE} (hSplit : SplitsUniformly p X E 4) (S Sbar : Finset (Fin (k + 1))) :
    (∃ (Aux : Type) (_ : Fintype Aux) (_ : Nonempty Aux),
      predSatLeThreeQuarters (prodPMF p (PMF.uniformFintype Aux)) (B ∘ Prod.fst) S Sbar
        (E ∘ Prod.fst) (fun z ↦ V z.1) (fun z ↦ Vb z.1) (F ∘ Prod.fst)) ↔
    (∀ e ∈ (p.map E).support, satCount p X E wFun S Sbar e ≤ 3) := by
  refine ⟨?_, lemma_cold3_if hB hBc hCold iF iV iVb hF_law hrel wFun hW_fun hSplit S Sbar⟩
  rintro ⟨Aux, _, _, hSat⟩ e he
  obtain ⟨_, r, hr, hcnt⟩ := cold_only_if_prod_fst_count
    ⟨hBc, hCold, iF, iV, iVb, hF_law, hrel, hW_fun⟩ hSplit hSat e he
  by_contra hgt; have h4 : satCount p X E wFun S Sbar e = 4 := by omega
  rw [h4] at hcnt; omega

end ColdCompleteness


end Papers.arxiv_2408_02550
