module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Rozplokhas, "LEGO-like Small-Model
   Constructions for Åqvist's Logics", arXiv:2404.18205, https://arxiv.org/abs/2404.18205.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18205.SmallModelsFCMG
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Alternative Semantical Characterizations and Strong Completeness Counterexample

This module formalizes Section 4.1 (Alternative semantical characterizations) and Appendix B
(Strong completeness vs. finite-model characterization) of Dmitry Rozplokhas, *LEGO-like
Small-Model Constructions for Åqvist's Logics* (`arXiv:2404.18205`, `main.tex:1495-1662,1807-1813`).

## Main definitions

* `Papers.arxiv_2404_18205.smallModelBound`: uniform quadratic world-count bound `5 * |φ|²`.
* `Papers.arxiv_2404_18205.cemFormula`: Conditional Excluded Middle `○(y | x) ∨ ○(¬y | x)`.
* `Papers.arxiv_2404_18205.epsFormula`, `gammaDiamond`: infinite S5 premise family `Γ^◇` from
  Appendix B (`main.tex:1810-1812`).

## Main results

* `Papers.arxiv_2404_18205.exists_small_finite_frame_countermodel` &
  `exists_exact_size_countermodel`: every `L`-countermodel in any universe yields a finite-frame
  `L`-countermodel of cardinality `≤ 5 * |φ|²` (and padded to exact size `5 * |φ|²` falsifying
  `φ` at world `0`).
* `Papers.arxiv_2404_18205.isValidIn_iff_universe`: universe-independence of Åqvist validity.
* `Papers.arxiv_2404_18205.alternative_semantics_generator`
  (`lem:alternative_semantics_generator`).
* `Papers.arxiv_2404_18205.finite_model_semantics` (`lem:finite_model_semantics`,
  `tab:finite_model_taxonomy`): theoremhood in `E`, `F`, `F+(CM)`, `G` is characterized by finite
  models with arbitrary, acyclic, transitive, and transitive total preference relations.
* `Papers.arxiv_2404_18205.finite_antisymmetric_semantics_E_F_FCM`,
  `finite_partial_order_semantics_FCM`, `finite_strict_partial_order_semantics_FCM`,
  `cem_valid_of_total_antisymm`, `cem_not_theorem_G`: antisymmetry and partial-order
  characterizations (`main.tex:1656`).
* `Papers.arxiv_2404_18205.gammaDiamond_unsat_finite` & `gammaDiamond_sat_infinite_G`
  (Appendix B, `sec:strong_completeness`): no finite model validates all of `Γ^◇`, whereas an
  infinite **G**-model (hence an `L`-model for all four logics) does.
-/

public section

namespace Papers.arxiv_2404_18205

universe u v w

variable {Var : Type u}

/-! ### Uniform Quadratic Finite-Frame Small Model Theorems -/

/-- Uniform quadratic upper bound `N(φ) = 5 * |φ|²` on the number of worlds of the small
countermodel for all four Åqvist logics. -/
@[expose] def smallModelBound (φ : Formula Var) : ℕ :=
  5 * φ.size ^ 2

theorem smallModelBound_eq (φ : Formula Var) :
    smallModelBound φ = 5 * φ.size ^ 2 := rfl

/-- `smallModelBound φ` is strictly positive for every formula `φ`. -/
theorem smallModelBound_pos (φ : Formula Var) : 0 < smallModelBound φ := by
  have h := Formula.size_pos φ
  simp only [smallModelBound]
  positivity

/-- Transfer a finite nonempty countermodel to `Fin k` with `1 ≤ k ≤ bound`. -/
private theorem transfer_to_fin {W : Type v} [Finite W] {φ : Formula Var} {L : Logic}
    {M : PreferenceModel Var W} (hframe : M.SatisfiesFiniteFrame L) (hnot : ¬M.Validates φ)
    {B : ℕ} (hcard : Nat.card W ≤ B) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ B ∧ ∃ M' : PreferenceModel Var (Fin k),
      M'.SatisfiesFiniteFrame L ∧ ¬M'.Validates φ ∧
      (M.IsAntisymmetric → M'.IsAntisymmetric) := by
  have : Nonempty W := M.nonempty
  let _ : Fintype W := Fintype.ofFinite W
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  have hpos : 0 < Fintype.card W := Fintype.card_pos
  have hcard' : Fintype.card W ≤ B := by rwa [← Nat.card_eq_fintype_card]
  have : Nonempty (Fin (Fintype.card W)) := ⟨⟨0, hpos⟩⟩
  let M' : PreferenceModel Var (Fin (Fintype.card W)) := M.pullback e
  refine ⟨Fintype.card W, hpos, hcard', M',
    PreferenceModel.satisfiesFiniteFrame_pullback e hframe, ?_, ?_⟩
  · intro hv
    exact hnot ((PreferenceModel.validates_pullback_iff M e.surjective φ).mp hv)
  · intro hanti
    rw [PreferenceModel.isAntisymmetric_iff] at hanti ⊢
    intro a b hab hba
    exact e.injective (hanti (e a) (e b)
      ((M.pullback_pref_iff e a b).mp hab) ((M.pullback_pref_iff e b a).mp hba))

/-- **Uniform Small Finite-Frame Countermodel Theorem:**
For every Åqvist logic `L`, every formula `φ`, and every `L`-countermodel `M` in any universe,
there exists a finite-frame `L`-countermodel `M'` on `Fin k` with `1 ≤ k ≤ 5 * |φ|²` (which is
also antisymmetric for `L ∈ {E, F, FCM}`). -/
theorem exists_small_finite_frame_countermodel {W : Type v} {L : Logic}
    {φ : Formula Var} {M : PreferenceModel Var W} (hL : M.SatisfiesLogic L)
    (hnot : ¬M.Validates φ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ smallModelBound φ ∧ ∃ M' : PreferenceModel Var (Fin k),
      M'.SatisfiesFiniteFrame L ∧ ¬M'.Validates φ ∧
      (L ≠ .G → M'.IsAntisymmetric) := by
  classical
  cases L with
  | E =>
    obtain ⟨hne, hcm, hanti, hfin, hcard⟩ := smcE_countermodel hnot
    have : Finite (GenWorld (smcE φ M hnot)) := hfin
    obtain ⟨k, hk1, hkB, M', hf, hn, ha⟩ :=
      transfer_to_fin (L := .E) (M := (smcE φ M hnot).gen M hne)
        ((PreferenceModel.satisfiesFiniteFrame_E _).mpr trivial)
        ((isCountermodel_iff .E φ _).mp hcm).2 hcard
    exact ⟨k, hk1, hkB, M', hf, hn, fun _ => ha hanti⟩
  | F =>
    have hlim : M.IsLimited := (M.satisfiesLogic_F).mp hL
    obtain ⟨hne, hcm, hsa, hanti, hfin, hcard⟩ := smcF_countermodel hlim hnot
    have : Finite (GenWorld (smcF φ M hnot)) := hfin
    let M0 := ((smcF φ M hnot).gen M hne).toIrrefl
    have hacyc : M0.IsAcyclic :=
      PreferenceModel.isAcyclic_toIrrefl_of_antisymm_strictAcyclic hanti hsa
    have hnot0 : ¬M0.Validates φ := by
      rw [PreferenceModel.validates_toIrrefl_iff]
      exact ((isCountermodel_iff .F φ _).mp hcm).2
    have hanti0 : M0.IsAntisymmetric := by
      rw [PreferenceModel.isAntisymmetric_iff] at hanti ⊢
      intro a b hab hba
      exact hanti a b ((PreferenceModel.toIrrefl_pref_iff _).mp hab).2
        ((PreferenceModel.toIrrefl_pref_iff _).mp hba).2
    have hcard' : Nat.card (GenWorld (smcF φ M hnot)) ≤ smallModelBound φ :=
      hcard.trans (by simp only [smallModelBound]; omega)
    obtain ⟨k, hk1, hkB, M', hf, hn, ha⟩ :=
      transfer_to_fin (L := .F) (M := M0)
        ((PreferenceModel.satisfiesFiniteFrame_F _).mpr hacyc) hnot0 hcard'
    exact ⟨k, hk1, hkB, M', hf, hn, fun _ => ha hanti0⟩
  | FCM =>
    obtain ⟨hsmooth, htrans⟩ := (M.satisfiesLogic_FCM).mp hL
    obtain ⟨hne, hcm, htr, hanti, hfin, hcard⟩ := smcFCM_countermodel hsmooth htrans hnot
    have : Finite (GenWorld (smcFCM φ M hnot)) := hfin
    have hcard' : Nat.card (GenWorld (smcFCM φ M hnot)) ≤ smallModelBound φ :=
      hcard.trans (by simp only [smallModelBound]; omega)
    obtain ⟨k, hk1, hkB, M', hf, hn, ha⟩ :=
      transfer_to_fin (L := .FCM) (M := (smcFCM φ M hnot).gen M hne)
        ((PreferenceModel.satisfiesFiniteFrame_FCM _).mpr htr)
        ((isCountermodel_iff .FCM φ _).mp hcm).2 hcard'
    exact ⟨k, hk1, hkB, M', hf, hn, fun _ => ha hanti⟩
  | G =>
    obtain ⟨hsmooth, htrans, htot⟩ := (M.satisfiesLogic_G).mp hL
    obtain ⟨hne, hcm, htr, hto, hfin, hcard⟩ := smcG_countermodel hsmooth htrans htot hnot
    have : Finite (GenWorld (smcG φ htrans htot hnot)) := hfin
    have hcard' : Nat.card (GenWorld (smcG φ htrans htot hnot)) ≤ smallModelBound φ :=
      hcard.trans (by simp only [smallModelBound]; omega)
    obtain ⟨k, hk1, hkB, M', hf, hn, _⟩ :=
      transfer_to_fin (L := .G) (M := (smcG φ htrans htot hnot).gen M hne)
        ((PreferenceModel.satisfiesFiniteFrame_G _).mpr ⟨htr, hto⟩)
        ((isCountermodel_iff .G φ _).mp hcm).2 hcard'
    exact ⟨k, hk1, hkB, M', hf, hn, fun h => absurd rfl h⟩

/-- Padding lemma: any finite-frame countermodel on `Fin k` (`1 ≤ k ≤ N`) can be padded by
pullback along a surjection `Fin N → Fin k` into a finite-frame countermodel on `Fin N` that
falsifies `φ` at world `0`. -/
theorem pad_countermodel_to_fin {L : Logic} {φ : Formula Var} {k N : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N) {M : PreferenceModel Var (Fin k)}
    (hframe : M.SatisfiesFiniteFrame L) (hnot : ¬M.Validates φ) :
    ∃ M' : PreferenceModel Var (Fin N),
      M'.SatisfiesFiniteFrame L ∧ ¬M'.Sat ⟨0, lt_of_lt_of_le hk1 hkN⟩ φ := by
  obtain ⟨w₀, hw₀⟩ := (M.not_validates_iff).mp hnot
  have hNpos : 0 < N := lt_of_lt_of_le hk1 hkN
  have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  let z0 : Fin k := ⟨0, hk1⟩
  -- Map `0 ↦ w₀`, `w₀.val ↦ z0`, other `i < k ↦ i`, and `i ≥ k ↦ w₀`.
  let f : Fin N → Fin k := fun i =>
    if h : i.val < k then
      let j : Fin k := ⟨i.val, h⟩
      if j = z0 then w₀ else if j = w₀ then z0 else j
    else w₀
  have hf_surj : Function.Surjective f := by
    intro y
    by_cases hy0 : y = z0
    · subst hy0
      refine ⟨⟨w₀.val, lt_of_lt_of_le w₀.isLt hkN⟩, ?_⟩
      simp only [f, w₀.isLt, ↓reduceDIte]
      by_cases hw : w₀ = z0
      · simp [hw]
      · simp [hw]
    · by_cases hyw : y = w₀
      · subst hyw
        refine ⟨⟨0, hNpos⟩, ?_⟩
        simp [f, z0]
      · refine ⟨⟨y.val, lt_of_lt_of_le y.isLt hkN⟩, ?_⟩
        simp [f, y.isLt, hy0, hyw]
  have hf0 : f ⟨0, hNpos⟩ = w₀ := by simp [f, z0]
  refine ⟨M.pullback f, PreferenceModel.satisfiesFiniteFrame_pullback f hframe, ?_⟩
  rw [PreferenceModel.sat_pullback_iff M hf_surj φ, hf0]
  exact hw₀

/-- **Exact-Size Finite-Frame Countermodel Theorem:**
Every `L`-countermodel for `φ` yields a finite-frame `L`-countermodel on `Fin (smallModelBound φ)`
falsifying `φ` at world `0` (`main.tex:1665,1821`). -/
theorem exists_exact_size_countermodel {W : Type v} {L : Logic}
    {φ : Formula Var} {M : PreferenceModel Var W} (hL : M.SatisfiesLogic L)
    (hnot : ¬M.Validates φ) :
    ∃ M' : PreferenceModel Var (Fin (smallModelBound φ)),
      M'.SatisfiesFiniteFrame L ∧ ¬M'.Sat ⟨0, smallModelBound_pos φ⟩ φ := by
  obtain ⟨k, hk1, hkB, M₀, hframe, hnot0, _⟩ :=
    exists_small_finite_frame_countermodel hL hnot
  exact pad_countermodel_to_fin hk1 hkB hframe hnot0

/-- **Universe Independence of Theoremhood:**
Theoremhood in any Åqvist logic `L` is independent of the universe level `v` of world types. -/
theorem isValidIn_iff_universe (L : Logic) (φ : Formula Var) :
    IsValidIn.{u, v} L φ ↔ IsValidIn.{u, w} L φ := by
  constructor
  · intro h
    rw [isValidIn_iff]
    intro W' M' hL'
    by_contra hnot'
    obtain ⟨M₀, hframe, hnsat0⟩ := exists_exact_size_countermodel hL' hnot'
    have : Nonempty (ULift.{v} (Fin (smallModelBound φ))) := ⟨ULift.up ⟨0, smallModelBound_pos φ⟩⟩
    have hL₀ : M₀.SatisfiesLogic L := PreferenceModel.satisfiesLogic_of_finite_frame hframe
    have hLiftL : (M₀.pullback (ULift.down : ULift.{v} _ → _)).SatisfiesLogic L :=
      PreferenceModel.satisfiesLogic_pullback ULift.down_surjective hL₀
    have hval := (isValidIn_iff L φ).mp h _ _ hLiftL
    have hsat0 := (PreferenceModel.validates_pullback_iff M₀ ULift.down_surjective φ).mp hval
    exact hnsat0 ((M₀.validates_iff).mp hsat0 ⟨0, smallModelBound_pos φ⟩)
  · intro h
    rw [isValidIn_iff]
    intro W' M' hL'
    by_contra hnot'
    obtain ⟨M₀, hframe, hnsat0⟩ := exists_exact_size_countermodel hL' hnot'
    have : Nonempty (ULift.{w} (Fin (smallModelBound φ))) := ⟨ULift.up ⟨0, smallModelBound_pos φ⟩⟩
    have hL₀ : M₀.SatisfiesLogic L := PreferenceModel.satisfiesLogic_of_finite_frame hframe
    have hLiftL : (M₀.pullback (ULift.down : ULift.{w} _ → _)).SatisfiesLogic L :=
      PreferenceModel.satisfiesLogic_pullback ULift.down_surjective hL₀
    have hval := (isValidIn_iff L φ).mp h _ _ hLiftL
    have hsat0 := (PreferenceModel.validates_pullback_iff M₀ ULift.down_surjective φ).mp hval
    exact hnsat0 ((M₀.validates_iff).mp hsat0 ⟨0, smallModelBound_pos φ⟩)

/-! ### Section 4.1: Alternative Semantical Characterizations -/

/-- **Lemma (`lem:alternative_semantics_generator`, `main.tex:1505-1511`):**
Let `MClass` characterize theoremhood in `L`. If `MClass' ⊆ MClass` and every countermodel
`M ∈ MClass` for `φ` can be transformed into a countermodel `M' ∈ MClass'` for `φ`, then
`MClass'` also characterizes theoremhood in `L`. -/
theorem alternative_semantics_generator {L : Logic}
    (MClass MClass' : ∀ {W : Type v}, PreferenceModel Var W → Prop)
    (hchar : ∀ φ : Formula Var, IsValidIn.{u, v} L φ ↔
      ∀ (W : Type v) (M : PreferenceModel Var W), MClass M → M.Validates φ)
    (hsub : ∀ (W : Type v) (M : PreferenceModel Var W), MClass' M → MClass M)
    (hgen : ∀ (φ : Formula Var) (W : Type v) (M : PreferenceModel Var W),
      MClass M → ¬M.Validates φ →
      ∃ (W' : Type v) (M' : PreferenceModel Var W'), MClass' M' ∧ ¬M'.Validates φ) :
    ∀ φ : Formula Var, IsValidIn.{u, v} L φ ↔
      ∀ (W : Type v) (M : PreferenceModel Var W), MClass' M → M.Validates φ := by
  intro φ
  rw [hchar φ]
  constructor
  · intro h W M hM'
    exact h W M (hsub W M hM')
  · intro h W M hM
    by_contra hnot
    obtain ⟨W', M', hM', hnot'⟩ := hgen φ W M hM hnot
    exact hnot' (h W' M' hM')

/-- **Theorem (`lem:finite_model_semantics`, `main.tex:1567-1573`, `tab:finite_model_taxonomy`):**
Formula `φ` is a theorem of Åqvist logic `L` iff `M ⊨ φ` for all finite preference models `M`
satisfying the frame properties for `L` from Figure 3:
* **E**: finite models;
* **F**: finite models with acyclic `⪰`;
* **F+(CM)**: finite models with transitive `⪰`;
* **G**: finite models with transitive and total `⪰`. -/
theorem finite_model_semantics (L : Logic) (φ : Formula Var) :
    IsValidIn.{u, v} L φ ↔
      ∀ (W : Type v) [Finite W] (M : PreferenceModel Var W),
        M.SatisfiesFiniteFrame L → M.Validates φ := by
  have hgen := alternative_semantics_generator (L := L)
    (MClass := fun M => M.SatisfiesLogic L)
    (MClass' := fun {W} M => Finite W ∧ M.SatisfiesFiniteFrame L)
    (fun ψ => isValidIn_iff L ψ)
    (fun W M ⟨hfin, hframe⟩ => by
      have : Finite W := hfin
      exact PreferenceModel.satisfiesLogic_of_finite_frame hframe)
    (fun ψ W M hL hnot => by
      obtain ⟨M₀, hframe, hnsat0⟩ := exists_exact_size_countermodel hL hnot
      have : Nonempty (ULift.{v} (Fin (smallModelBound ψ))) :=
        ⟨ULift.up ⟨0, smallModelBound_pos ψ⟩⟩
      refine ⟨ULift.{v} (Fin (smallModelBound ψ)),
        M₀.pullback ULift.down, ⟨inferInstance,
          PreferenceModel.satisfiesFiniteFrame_pullback ULift.down hframe⟩, ?_⟩
      intro hval
      have hval0 := (PreferenceModel.validates_pullback_iff M₀ ULift.down_surjective ψ).mp hval
      exact hnsat0 ((M₀.validates_iff).mp hval0 ⟨0, smallModelBound_pos ψ⟩))
    φ
  rw [hgen]
  constructor
  · intro h W hfin M hframe
    exact h W M ⟨hfin, hframe⟩
  · intro h W M ⟨hfin, hframe⟩
    exact h W M hframe

/-- Exact-size `Fin (smallModelBound φ)` characterization of theoremhood for every Åqvist logic,
feeding directly into the propositional encoding and complexity results. -/
theorem isValidIn_iff_exact_size_fin (L : Logic) (φ : Formula Var) :
    IsValidIn.{u, v} L φ ↔
      ∀ M : PreferenceModel Var (Fin (smallModelBound φ)),
        M.SatisfiesFiniteFrame L → M.Sat ⟨0, smallModelBound_pos φ⟩ φ := by
  constructor
  · intro h M hframe
    have h0 := (isValidIn_iff_universe.{u, v, 0} L φ).mp h
    have hL := PreferenceModel.satisfiesLogic_of_finite_frame hframe
    exact ((isValidIn_iff L φ).mp h0 _ M hL |> (M.validates_iff).mp) ⟨0, smallModelBound_pos φ⟩
  · intro h
    rw [isValidIn_iff]
    intro W M hL
    by_contra hnot
    obtain ⟨M', hframe', hnsat0⟩ := exists_exact_size_countermodel hL hnot
    exact hnsat0 (h M' hframe')

/-! ### Antisymmetry Corollaries and Conditional Excluded Middle (`main.tex:1656`) -/

/-- For `L ∈ {E, F, FCM}`, antisymmetry can be added to the finite-model characterization of
`L` (`main.tex:1656`). -/
theorem finite_antisymmetric_semantics_E_F_FCM {L : Logic} (hLG : L ≠ .G)
    (φ : Formula Var) :
    IsValidIn.{u, v} L φ ↔
      ∀ (W : Type v) [Finite W] (M : PreferenceModel Var W),
        M.SatisfiesFiniteFrame L → M.IsAntisymmetric → M.Validates φ := by
  constructor
  · intro h W _ M hframe _
    exact (finite_model_semantics L φ).mp h W M hframe
  · intro h
    rw [isValidIn_iff]
    intro W M hL
    by_contra hnot
    obtain ⟨k, hk1, _, M₀, hframe0, hnot0, hanti0⟩ :=
      exists_small_finite_frame_countermodel hL hnot
    have : Nonempty (ULift.{v} (Fin k)) := ⟨ULift.up ⟨0, hk1⟩⟩
    let M₁ := M₀.pullback (ULift.down : ULift.{v} (Fin k) → Fin k)
    have hanti1 : M₁.IsAntisymmetric := by
      rw [PreferenceModel.isAntisymmetric_iff]
      intro a b hab hba
      exact ULift.down_injective ((M₀.isAntisymmetric_iff).mp (hanti0 hLG) _ _
        ((M₀.pullback_pref_iff ULift.down a b).mp hab)
        ((M₀.pullback_pref_iff ULift.down b a).mp hba))
    have hval1 := h (ULift.{v} (Fin k)) M₁
      (PreferenceModel.satisfiesFiniteFrame_pullback ULift.down hframe0) hanti1
    exact hnot0 ((PreferenceModel.validates_pullback_iff M₀ ULift.down_surjective φ).mp hval1)

/-- **Partial-order characterization of F+(CM) (`main.tex:1656`):**
Theoremhood in **F+(CM)** is characterized by finite preference models whose preference relation
is a non-strict partial order (reflexive, transitive, and antisymmetric). -/
theorem finite_partial_order_semantics_FCM (φ : Formula Var) :
    IsValidIn.{u, v} .FCM φ ↔
      ∀ (W : Type v) [Finite W] (M : PreferenceModel Var W),
        (∀ w, M.pref w w) → M.IsTransitive → M.IsAntisymmetric → M.Validates φ := by
  constructor
  · intro h W _ M _ htr _
    exact (finite_model_semantics .FCM φ).mp h W M ((M.satisfiesFiniteFrame_FCM).mpr htr)
  · intro h
    refine (finite_antisymmetric_semantics_E_F_FCM (by decide : Logic.FCM ≠ .G) φ).mpr ?_
    intro W _ M hframe hanti
    have htr : M.IsTransitive := (M.satisfiesFiniteFrame_FCM).mp hframe
    let M' : PreferenceModel Var W :=
      { pref := fun a b => a = b ∨ M.pref a b
        val := M.val
        nonempty := M.nonempty }
    have hrefl' : ∀ w, M'.pref w w := fun _ => Or.inl rfl
    have htr' : M'.IsTransitive := by
      rw [M'.isTransitive_iff]
      intro a b c hab hbc
      rcases hab with rfl | hab
      · exact hbc
      · rcases hbc with rfl | hbc
        · exact Or.inr hab
        · exact Or.inr ((M.isTransitive_iff).mp htr a b c hab hbc)
    have hanti' : M'.IsAntisymmetric := by
      rw [M'.isAntisymmetric_iff]
      intro a b hab hba
      rcases hab with rfl | hab
      · rfl
      · rcases hba with rfl | hba
        · rfl
        · exact (M.isAntisymmetric_iff).mp hanti a b hab hba
    have hst : ∀ a b : W, M'.strictPref a b ↔ M.strictPref a b := fun a b => by
      rw [M'.strictPref_iff, M.strictPref_iff]
      constructor
      · rintro ⟨rfl | hab, hba⟩
        · exact absurd (Or.inl rfl) hba
        · exact ⟨hab, fun h => hba (Or.inr h)⟩
      · rintro ⟨hab, hba⟩
        refine ⟨Or.inr hab, ?_⟩
        rintro (rfl | h)
        · exact hba hab
        · exact hba h
    have hval' : M'.Validates φ := h W M' hrefl' htr' hanti'
    rw [M.validates_iff_truthSet_eq_univ,
      ← PreferenceModel.truthSet_eq_of_strictPref_eq (M₁ := M') (M₂ := M) rfl hst φ,
      ← M'.validates_iff_truthSet_eq_univ]
    exact hval'

/-- **Strict partial-order characterization of F+(CM) (`main.tex:1656`):**
Theoremhood in **F+(CM)** is equivalently characterized by finite preference models whose
preference relation is a strict partial order (irreflexive, transitive, and antisymmetric). -/
theorem finite_strict_partial_order_semantics_FCM (φ : Formula Var) :
    IsValidIn.{u, v} .FCM φ ↔
      ∀ (W : Type v) [Finite W] (M : PreferenceModel Var W),
        (∀ w, ¬M.pref w w) → M.IsTransitive → M.IsAntisymmetric → M.Validates φ := by
  constructor
  · intro h W _ M _ htr _
    exact (finite_model_semantics .FCM φ).mp h W M ((M.satisfiesFiniteFrame_FCM).mpr htr)
  · intro h
    refine (finite_antisymmetric_semantics_E_F_FCM (by decide : Logic.FCM ≠ .G) φ).mpr ?_
    intro W _ M hframe hanti
    have htr : M.IsTransitive := (M.satisfiesFiniteFrame_FCM).mp hframe
    let M' : PreferenceModel Var W :=
      { pref := fun a b => a ≠ b ∧ M.pref a b
        val := M.val
        nonempty := M.nonempty }
    have hirr' : ∀ w, ¬M'.pref w w := fun _ h => h.1 rfl
    have htr' : M'.IsTransitive := by
      rw [M'.isTransitive_iff]
      intro a b c hab hbc
      refine ⟨?_, (M.isTransitive_iff).mp htr a b c hab.2 hbc.2⟩
      rintro rfl
      exact hab.1 ((M.isAntisymmetric_iff).mp hanti a b hab.2 hbc.2)
    have hanti' : M'.IsAntisymmetric := by
      rw [M'.isAntisymmetric_iff]
      intro a b hab hba
      exact (M.isAntisymmetric_iff).mp hanti a b hab.2 hba.2
    have hst : ∀ a b : W, M'.strictPref a b ↔ M.strictPref a b := fun a b => by
      rw [M'.strictPref_iff, M.strictPref_iff]
      constructor
      · rintro ⟨⟨hne, hab⟩, hba⟩
        exact ⟨hab, fun h => hba ⟨hne.symm, h⟩⟩
      · rintro ⟨hab, hba⟩
        have hne : a ≠ b := fun heq => hba (heq ▸ hab)
        exact ⟨⟨hne, hab⟩, fun h => hba h.2⟩
    have hval' : M'.Validates φ := h W M' hirr' htr' hanti'
    rw [M.validates_iff_truthSet_eq_univ,
      ← PreferenceModel.truthSet_eq_of_strictPref_eq (M₁ := M') (M₂ := M) rfl hst φ,
      ← M'.validates_iff_truthSet_eq_univ]
    exact hval'

/-- Conditional Excluded Middle `○(y | x) ∨ ○(¬y | x)` (`main.tex:1656` footnote). -/
def cemFormula (x y : Var) : Formula Var :=
  Formula.or (.ob (.var y) (.var x)) (.ob (.neg (.var y)) (.var x))

/-- Every preference model with total and antisymmetric `⪰` validates Conditional Excluded Middle
(`main.tex:1656` footnote). -/
theorem cem_valid_of_total_antisymm {W : Type v} {M : PreferenceModel Var W}
    (htot : M.IsTotal) (hanti : M.IsAntisymmetric) (x y : Var) :
    M.Validates (cemFormula x y) := by
  rw [M.validates_iff]
  intro w
  simp only [cemFormula, PreferenceModel.sat_or, PreferenceModel.sat_ob_iff]
  by_cases h : M.maximalSet (M.truthSet (.var x)) ⊆ M.truthSet (.var y)
  · exact Or.inl h
  · right
    rw [Set.not_subset] at h
    obtain ⟨u₀, hu₀_max, hu₀_ny⟩ := h
    intro u hu_max
    have hu_eq : u = u₀ := by
      by_contra hne
      rcases (M.isTotal_iff).mp htot u u₀ with h1 | h2
      · have hst : M.strictPref u u₀ :=
          (M.strictPref_iff).mpr ⟨h1, fun h2 => hne ((M.isAntisymmetric_iff).mp hanti u u₀ h1 h2)⟩
        exact ((M.mem_maximalSet_iff).mp hu₀_max).2 u ((M.mem_maximalSet_iff).mp hu_max).1 hst
      · have hst : M.strictPref u₀ u :=
          (M.strictPref_iff).mpr ⟨h2, fun h1 => hne ((M.isAntisymmetric_iff).mp hanti u u₀ h1 h2)⟩
        exact ((M.mem_maximalSet_iff).mp hu_max).2 u₀ ((M.mem_maximalSet_iff).mp hu₀_max).1 hst
    subst hu_eq
    exact (M.mem_truthSet_iff).mpr ((M.sat_neg u (.var y)).mpr
      fun hy => hu₀_ny ((M.mem_truthSet_iff).mpr hy))

/-- Conditional Excluded Middle is not a theorem of **G**, witnessed by a 2-world clique
(`main.tex:1656` footnote). -/
theorem cem_not_theorem_G {x y : Var} (hxy : x ≠ y) :
    ¬IsValidIn.{u, 0} .G (cemFormula x y) := by
  classical
  let M : PreferenceModel Var (Fin 2) :=
    { pref := fun _ _ => True
      val := fun z => if z = x then Set.univ else if z = y then {0} else ∅
      nonempty := ⟨0⟩ }
  have htr : M.IsTransitive := (M.isTransitive_iff).mpr fun _ _ _ _ _ => trivial
  have hto : M.IsTotal := (M.isTotal_iff).mpr fun _ _ => Or.inl trivial
  have hG : M.SatisfiesLogic .G :=
    (M.satisfiesLogic_G).mpr ⟨PreferenceModel.isSmooth_of_finite_transitive htr, htr, hto⟩
  have hnostrict : ∀ a b : Fin 2, ¬M.strictPref a b := fun a b h =>
    ((M.strictPref_iff).mp h).2 trivial
  intro hthm
  have hval := ((isValidIn_iff .G _).mp hthm (Fin 2) M hG |> (M.validates_iff).mp) 0
  simp only [cemFormula, PreferenceModel.sat_or, PreferenceModel.sat_ob_iff] at hval
  rcases hval with h1 | h2
  · have h1max : (1 : Fin 2) ∈ M.maximalSet (M.truthSet (.var x)) :=
      (M.mem_maximalSet_iff).mpr ⟨(M.mem_truthSet_iff).mpr (by simp [M]), fun u _ => hnostrict u 1⟩
    have hy1 := (M.mem_truthSet_iff).mp (h1 h1max)
    simp [PreferenceModel.sat_var, M, hxy.symm] at hy1
  · have h0max : (0 : Fin 2) ∈ M.maximalSet (M.truthSet (.var x)) :=
      (M.mem_maximalSet_iff).mpr ⟨(M.mem_truthSet_iff).mpr (by simp [M]), fun u _ => hnostrict u 0⟩
    have hny0 := (M.mem_truthSet_iff).mp (h2 h0max)
    simp [PreferenceModel.sat_neg, PreferenceModel.sat_var, M, hxy.symm] at hny0

/-! ### Appendix B: Strong Completeness vs. Finite-Model Characterization (`main.tex:1807-1813`) -/

/-- Helper `⋀_{i < n} ¬x_i` used to define `ε_n` in Appendix B (`main.tex:1811`). -/
def negPrefix : ℕ → Formula ℕ → Formula ℕ
  | 0, acc => acc
  | n + 1, acc => negPrefix n (.and acc (.neg (.var n)))

/-- Formula `ε_n = x_n ∧ ⋀_{i < n} ¬x_i` (`main.tex:1811`). -/
def epsFormula (n : ℕ) : Formula ℕ :=
  negPrefix n (.var n)

/-- The infinite premise set `Γ^◇ = { ◇ε_n | n ∈ ℕ }` (`main.tex:1812`). -/
def gammaDiamond : Set (Formula ℕ) :=
  { ψ | ∃ n : ℕ, ψ = Formula.diamond (epsFormula n) }

private theorem sat_negPrefix_iff {W : Type v} (M : PreferenceModel ℕ W) (w : W)
    (n : ℕ) (acc : Formula ℕ) :
    M.Sat w (negPrefix n acc) ↔ M.Sat w acc ∧ ∀ i < n, ¬M.Sat w (.var i) := by
  induction n generalizing acc with
  | zero =>
    simp [negPrefix]
  | succ n ih =>
    simp only [negPrefix, ih, PreferenceModel.sat_and, PreferenceModel.sat_neg]
    constructor
    · rintro ⟨⟨hacc, hn⟩, hlt⟩
      refine ⟨hacc, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hlt i h
      · exact hn
    · rintro ⟨hacc, hall⟩
      exact ⟨⟨hacc, hall n (Nat.lt_succ_self n)⟩,
        fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

/-- Satisfaction characterization of `ε_n`: `w` satisfies `x_n` and falsifies `x_i` for all
`i < n`. -/
theorem sat_epsFormula_iff {W : Type v} (M : PreferenceModel ℕ W) (w : W) (n : ℕ) :
    M.Sat w (epsFormula n) ↔ M.Sat w (.var n) ∧ ∀ i < n, ¬M.Sat w (.var i) :=
  sat_negPrefix_iff M w n (.var n)

/-- No world can satisfy both `ε_m` and `ε_n` for `m ≠ n` (`main.tex:1812`). -/
theorem epsFormula_disjoint {W : Type v} (M : PreferenceModel ℕ W) (w : W) {m n : ℕ}
    (hmn : m ≠ n) (hm : M.Sat w (epsFormula m)) (hn : M.Sat w (epsFormula n)) : False := by
  rw [sat_epsFormula_iff] at hm hn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact hn.2 m hlt hm.1
  · exact hm.2 n hgt hn.1

/-- **Appendix B (finite unsatisfiability, `main.tex:1812`):**
No finite preference model can simultaneously validate every formula in `Γ^◇`. -/
theorem gammaDiamond_unsat_finite {W : Type v} [Finite W] (M : PreferenceModel ℕ W) :
    ¬(∀ ψ ∈ gammaDiamond, M.Validates ψ) := by
  intro hall
  have hsat : ∀ n : ℕ, ∃ w : W, M.Sat w (epsFormula n) := by
    intro n
    obtain ⟨w₀⟩ := M.nonempty
    have hψ : Formula.diamond (epsFormula n) ∈ gammaDiamond := ⟨n, rfl⟩
    exact (M.sat_diamond_iff w₀ (epsFormula n)).mp ((M.validates_iff).mp (hall _ hψ) w₀)
  let f : ℕ → W := fun n => (hsat n).choose
  have hinj : Function.Injective f := by
    intro m n heq
    by_contra hne
    exact epsFormula_disjoint M (f m) hne (hsat m).choose_spec (heq ▸ (hsat n).choose_spec)
  exact not_injective_infinite_finite f hinj

/-- **Appendix B (infinite satisfiability, `main.tex:1812`):**
There exists a preference model on `ℕ` that belongs to every Åqvist logic `L` (in particular **G**)
and simultaneously validates every formula in `Γ^◇`. -/
theorem gammaDiamond_sat_infinite_G :
    ∃ M : PreferenceModel ℕ ℕ,
      (∀ L : Logic, M.SatisfiesLogic L) ∧ ∀ ψ ∈ gammaDiamond, M.Validates ψ := by
  let M : PreferenceModel ℕ ℕ :=
    { pref := fun _ _ => True
      val := fun n => {n}
      nonempty := ⟨0⟩ }
  have hnostrict : ∀ a b : ℕ, ¬M.strictPref a b := fun a b h => ((M.strictPref_iff).mp h).2 trivial
  have hsmooth : M.IsSmooth := by
    rw [M.isSmooth_iff]
    intro α w hw
    exact ⟨w, (M.mem_maximalSet_iff).mpr ⟨hw, fun u _ => hnostrict u w⟩, Or.inl rfl⟩
  have hlim : M.IsLimited := PreferenceModel.isLimited_of_isSmooth hsmooth
  have htrans : M.IsTransitive := (M.isTransitive_iff).mpr fun _ _ _ _ _ => trivial
  have htot : M.IsTotal := (M.isTotal_iff).mpr fun _ _ => Or.inl trivial
  refine ⟨M, fun L => ?_, ?_⟩
  · cases L with
    | E => exact (M.satisfiesLogic_E).mpr trivial
    | F => exact (M.satisfiesLogic_F).mpr hlim
    | FCM => exact (M.satisfiesLogic_FCM).mpr ⟨hsmooth, htrans⟩
    | G => exact (M.satisfiesLogic_G).mpr ⟨hsmooth, htrans, htot⟩
  · rintro ψ ⟨n, rfl⟩
    rw [M.validates_iff]
    intro w
    rw [M.sat_diamond_iff]
    refine ⟨n, (sat_epsFormula_iff M n n).mpr ⟨?_, fun i hi => ?_⟩⟩
    · simp [PreferenceModel.sat_var, M]
    · simp only [PreferenceModel.sat_var, M, Set.mem_singleton_iff]
      omega

end Papers.arxiv_2404_18205
