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

public import Papers.arxiv_2408_02550.AEIPWitnessLifts

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flip Predicate and Soundness of Characteristic Four-Point Distribution

Formalization of the $\mathrm{Flip}$ AEIP predicate and the soundness direction of Lemma
`\label{lemma:flip1}` from Section 4.3 (`Vertex labels`) of Michał Makowski's paper *On the
Complexity of the Conditional Independence Implication Problem With Bounded Cardinalities*
(`arXiv:2408.02550v1`), together with injective post-composition invariance for `predUnifK` and
`predUnifLeK`.

## Main declarations

- **Injective invariance for fixed-cardinality predicates**: `predUnifK_comp_inj`,
  `predUnifLeK_comp_inj`.
- **Canonical 4-point flip distribution**: `flipElem`, `flipElem_injective`, `flipUnifPMF`,
  `flipUnifPMF_apply`, `flipUnifPMF_ne_zero`, `IsFlipDist`, `isFlipDist_def`,
  `isFlipDist_comp_map`, `isFlipDist_comp_inj`.
- **$\mathrm{Flip}$ predicate & soundness**: `predFlip`, `predFlip_def`, `predFlip_comp_map`,
  `predFlip_comp_inj`, `predFlip_sound`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.3:
  $\mathrm{Flip}(F, G_1, G_2)$ and the "only if" direction of Lemma `\label{lemma:flip1}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

/-! ### Section 1: Injective Invariance for `predUnifK` and `predUnifLeK` -/

section UnifKInj

/-- Post-composition by injective maps preserves `predUnifK`. -/
theorem predUnifK_comp_inj {Ω α α' β β' : Type*} [Fintype Ω] [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] {p : PMF Ω} {B : Ω → β} {k : ℕ}
    {rk : UnifRatParams k} {rk1 : UnifRatParams (k + 1)} {Y : Ω → α}
    (h : predUnifK p B k rk rk1 Y) {fB : β → β'} {fY : α → α'}
    (hfB : Function.Injective fB) (hfY : Function.Injective fY) :
    predUnifK p (fB ∘ B) k rk rk1 (fY ∘ Y) := by
  rw [predUnifK_def] at h ⊢
  rcases h with ⟨U, V₁, V₂, W₁, W₂, hU, hV1, hV2, hW1, hW2, hUB, hY, hPV1, hPW1, hle1,
    hPV2, hPW2, hle2⟩
  refine ⟨U, V₁, V₂, W₁, W₂, hU, hV1, hV2, ?_, ?_,
    predUnifEq_comp_inj hUB Function.injective_id hfB, predUnif_comp_inj hY hfY,
    hPV1, predPow_comp_inj hPW1 hfY Function.injective_id, hle1,
    hPV2, predPow_comp_inj hPW2 hfY Function.injective_id, hle2⟩
  · simpa [supportCardRV_comp_inj_map p Y hfY] using hW1
  · simpa [supportCardRV_comp_inj_map p Y hfY] using hW2

/-- Post-composition by injective maps preserves `predUnifLeK`. -/
theorem predUnifLeK_comp_inj {Ω α α' β β' : Type*} [Fintype Ω] [Fintype α] [Fintype α']
    [Fintype β] [Fintype β'] {p : PMF Ω} {B : Ω → β} {k : ℕ}
    {rk1 : UnifRatParams (k + 1)} {Y : Ω → α}
    (h : predUnifLeK p B k rk1 Y) {fB : β → β'} {fY : α → α'}
    (hfB : Function.Injective fB) (hfY : Function.Injective fY) :
    predUnifLeK p (fB ∘ B) k rk1 (fY ∘ Y) := by
  rw [predUnifLeK_def] at h ⊢
  rcases h with ⟨U, V₂, W₂, hU, hV2, hW2, hUB, hY, hPV2, hPW2, hle2⟩
  refine ⟨U, V₂, W₂, hU, hV2, ?_,
    predUnifEq_comp_inj hUB Function.injective_id hfB, predUnif_comp_inj hY hfY,
    hPV2, predPow_comp_inj hPW2 hfY Function.injective_id, hle2⟩
  simpa [supportCardRV_comp_inj_map p Y hfY] using hW2

end UnifKInj

/-! ### Section 2: Canonical 4-Point Distribution and `IsFlipDist` -/

section FlipDist

/-- Enumeration of the four support elements `{(0,0,0), (0,1,0), (1,0,0), (1,0,1)}` of the
characteristic distribution for `predFlip`. -/
@[expose] def flipElem : Fin 4 → Fin 2 × Fin 2 × Fin 2
  | 0 => (0, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (1, 0, 0)
  | 3 => (1, 0, 1)

/-- Element `0` of `flipElem`. -/
@[simp] lemma flipElem_zero : flipElem 0 = (0, 0, 0) := rfl

/-- Element `1` of `flipElem`. -/
@[simp] lemma flipElem_one : flipElem 1 = (0, 1, 0) := rfl

/-- Element `2` of `flipElem`. -/
@[simp] lemma flipElem_two : flipElem 2 = (1, 0, 0) := rfl

/-- Element `3` of `flipElem`. -/
@[simp] lemma flipElem_three : flipElem 3 = (1, 0, 1) := rfl

/-- Definitional case split for `flipElem`. -/
lemma flipElem_def (i : Fin 4) :
    flipElem i = match i with
      | 0 => (0, 0, 0)
      | 1 => (0, 1, 0)
      | 2 => (1, 0, 0)
      | 3 => (1, 0, 1) := by
  fin_cases i <;> rfl

/-- Injectivity of `flipElem`. -/
theorem flipElem_injective : Function.Injective flipElem := by
  intro a b h
  fin_cases a <;> fin_cases b <;> cases h <;> rfl

/-- The uniform distribution on `{(0,0,0), (0,1,0), (1,0,0), (1,0,1)}`. -/
noncomputable def flipUnifPMF : PMF (Fin 2 × Fin 2 × Fin 2) :=
  (PMF.uniformFintype (Fin 4)).map flipElem

/-- Definitional unfolding of `flipUnifPMF`. -/
lemma flipUnifPMF_def : flipUnifPMF = (PMF.uniformFintype (Fin 4)).map flipElem := by
  unfold flipUnifPMF; rfl

/-- Pointwise evaluation of `flipUnifPMF`. -/
theorem flipUnifPMF_apply (t : Fin 2 × Fin 2 × Fin 2) :
    flipUnifPMF t = if ∃ i : Fin 4, flipElem i = t then (4 : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [flipUnifPMF, PMF.map_apply, tsum_fintype]
  by_cases h : ∃ i : Fin 4, flipElem i = t
  · obtain ⟨i₀, rfl⟩ := h
    rw [Finset.sum_eq_single i₀]
    · rw [ite_eq_left rfl, ite_eq_left ⟨i₀, rfl⟩, PMF.uniformFintype_apply, Fintype.card_fin]
      simp
    · intro j _ hj
      have hne : flipElem i₀ ≠ flipElem j := fun heq ↦ hj (flipElem_injective heq).symm
      rw [ite_eq_right hne]
    · intro hm; exact absurd (Finset.mem_univ i₀) hm
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : t ≠ flipElem j := fun heq ↦ h ⟨j, heq.symm⟩
    rw [ite_eq_right hne]

/-- Explicit casewise evaluation of `flipUnifPMF`. -/
theorem flipUnifPMF_eval (t : Fin 2 × Fin 2 × Fin 2) :
    flipUnifPMF t =
      if t = (0, 0, 0) ∨ t = (0, 1, 0) ∨ t = (1, 0, 0) ∨ t = (1, 0, 1) then
        (4 : ℝ≥0∞)⁻¹
      else 0 := by
  rw [flipUnifPMF_apply]
  have hiff : (∃ i : Fin 4, flipElem i = t) ↔
      t = (0, 0, 0) ∨ t = (0, 1, 0) ∨ t = (1, 0, 0) ∨ t = (1, 0, 1) := by
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  by_cases h : ∃ i : Fin 4, flipElem i = t
  · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]
  · rw [ite_eq_right h, ite_eq_right (fun ht ↦ h (hiff.2 ht))]

/-- Support characterization for `flipUnifPMF`. -/
theorem flipUnifPMF_ne_zero (t : Fin 2 × Fin 2 × Fin 2) :
    flipUnifPMF t ≠ 0 ↔
      t = (0, 0, 0) ∨ t = (0, 1, 0) ∨ t = (1, 0, 0) ∨ t = (1, 0, 1) := by
  rw [flipUnifPMF_eval]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `(F, G₁, G₂)` has the flip distribution up to bijective relabeling on each support (`Lemma
\label{lemma:flip1}`). -/
def IsFlipDist {Ω αF α₁ α₂ : Type*} (p : PMF Ω)
    (F : Ω → αF) (G₁ : Ω → α₁) (G₂ : Ω → α₂) : Prop :=
  ∃ (φF : αF → Fin 2) (φ₁ : α₁ → Fin 2) (φ₂ : α₂ → Fin 2),
    Set.InjOn φF (p.map F).support ∧
    Set.InjOn φ₁ (p.map G₁).support ∧
    Set.InjOn φ₂ (p.map G₂).support ∧
    p.map (fun ω ↦ (φF (F ω), φ₁ (G₁ ω), φ₂ (G₂ ω))) = flipUnifPMF

/-- Definitional unfolding of `IsFlipDist`. -/
lemma isFlipDist_def {Ω αF α₁ α₂ : Type*} (p : PMF Ω)
    (F : Ω → αF) (G₁ : Ω → α₁) (G₂ : Ω → α₂) :
    IsFlipDist p F G₁ G₂ =
      ∃ (φF : αF → Fin 2) (φ₁ : α₁ → Fin 2) (φ₂ : α₂ → Fin 2),
        Set.InjOn φF (p.map F).support ∧
        Set.InjOn φ₁ (p.map G₁).support ∧
        Set.InjOn φ₂ (p.map G₂).support ∧
        p.map (fun ω ↦ (φF (F ω), φ₁ (G₁ ω), φ₂ (G₂ ω))) = flipUnifPMF := by
  unfold IsFlipDist; rfl

/-- Measure-preserving pullback invariance of `IsFlipDist`. -/
theorem isFlipDist_comp_map {Ω Ω' αF α₁ α₂ : Type*} {p : PMF Ω} {p' : PMF Ω'}
    {π : Ω' → Ω} (hπ : p'.map π = p) {F : Ω → αF} {G₁ : Ω → α₁} {G₂ : Ω → α₂}
    (h : IsFlipDist p F G₁ G₂) :
    IsFlipDist p' (F ∘ π) (G₁ ∘ π) (G₂ ∘ π) := by
  rcases h with ⟨φF, φ₁, φ₂, iF, i1, i2, hm⟩
  have hF : p'.map (F ∘ π) = p.map F := by rw [← PMF.map_comp, hπ]
  have h1 : p'.map (G₁ ∘ π) = p.map G₁ := by rw [← PMF.map_comp, hπ]
  have h2 : p'.map (G₂ ∘ π) = p.map G₂ := by rw [← PMF.map_comp, hπ]
  have hT : p'.map (fun ω' ↦ (φF ((F ∘ π) ω'), φ₁ ((G₁ ∘ π) ω'), φ₂ ((G₂ ∘ π) ω'))) =
      p.map (fun ω ↦ (φF (F ω), φ₁ (G₁ ω), φ₂ (G₂ ω))) := by
    rw [show (fun ω' ↦ (φF ((F ∘ π) ω'), φ₁ ((G₁ ∘ π) ω'), φ₂ ((G₂ ∘ π) ω'))) =
        (fun ω ↦ (φF (F ω), φ₁ (G₁ ω), φ₂ (G₂ ω))) ∘ π from rfl, ← PMF.map_comp, hπ]
  exact ⟨φF, φ₁, φ₂, hF ▸ iF, h1 ▸ i1, h2 ▸ i2, hT.trans hm⟩

/-- Injective post-composition invariance of `IsFlipDist`. -/
theorem isFlipDist_comp_inj {Ω αF αF' α₁ α₁' α₂ α₂' : Type*}
    {p : PMF Ω} {F : Ω → αF} {G₁ : Ω → α₁} {G₂ : Ω → α₂} (h : IsFlipDist p F G₁ G₂)
    {fF : αF → αF'} {f₁ : α₁ → α₁'} {f₂ : α₂ → α₂'}
    (hfF : Function.Injective fF) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    IsFlipDist p (fF ∘ F) (f₁ ∘ G₁) (f₂ ∘ G₂) := by
  classical
  rcases h with ⟨φF, φ₁, φ₂, iF, i1, i2, hm⟩
  let ψF : αF' → Fin 2 := fun x' ↦ if hx : ∃ x, fF x = x' then φF (Classical.choose hx) else 0
  let ψ₁ : α₁' → Fin 2 := fun x' ↦ if hx : ∃ x, f₁ x = x' then φ₁ (Classical.choose hx) else 0
  let ψ₂ : α₂' → Fin 2 := fun x' ↦ if hx : ∃ x, f₂ x = x' then φ₂ (Classical.choose hx) else 0
  have hψF : ∀ x, ψF (fF x) = φF x := fun x ↦ by
    have hx : ∃ a, fF a = fF x := ⟨x, rfl⟩
    dsimp only [ψF]; rw [dite_eq_left hx, hfF (Classical.choose_spec hx)]
  have hψ₁ : ∀ x, ψ₁ (f₁ x) = φ₁ x := fun x ↦ by
    have hx : ∃ a, f₁ a = f₁ x := ⟨x, rfl⟩
    dsimp only [ψ₁]; rw [dite_eq_left hx, hf₁ (Classical.choose_spec hx)]
  have hψ₂ : ∀ x, ψ₂ (f₂ x) = φ₂ x := fun x ↦ by
    have hx : ∃ a, f₂ a = f₂ x := ⟨x, rfl⟩
    dsimp only [ψ₂]; rw [dite_eq_left hx, hf₂ (Classical.choose_spec hx)]
  refine ⟨ψF, ψ₁, ψ₂, ?_, ?_, ?_, ?_⟩
  · intro x₁' hx₁' x₂' hx₂' heq
    rw [← PMF.map_comp, PMF.mem_support_map_iff] at hx₁' hx₂'
    obtain ⟨x₁, hx₁, rfl⟩ := hx₁'
    obtain ⟨x₂, hx₂, rfl⟩ := hx₂'
    rw [hψF, hψF] at heq
    exact congrArg fF (iF hx₁ hx₂ heq)
  · intro x₁' hx₁' x₂' hx₂' heq
    rw [← PMF.map_comp, PMF.mem_support_map_iff] at hx₁' hx₂'
    obtain ⟨x₁, hx₁, rfl⟩ := hx₁'
    obtain ⟨x₂, hx₂, rfl⟩ := hx₂'
    rw [hψ₁, hψ₁] at heq
    exact congrArg f₁ (i1 hx₁ hx₂ heq)
  · intro x₁' hx₁' x₂' hx₂' heq
    rw [← PMF.map_comp, PMF.mem_support_map_iff] at hx₁' hx₂'
    obtain ⟨x₁, hx₁, rfl⟩ := hx₁'
    obtain ⟨x₂, hx₂, rfl⟩ := hx₂'
    rw [hψ₂, hψ₂] at heq
    exact congrArg f₂ (i2 hx₁ hx₂ heq)
  · simpa [Function.comp_apply, hψF, hψ₁, hψ₂] using hm

end FlipDist

/-! ### Section 3: `predFlip` and Soundness -/

section PredFlip

/-- The 4-valued asymmetric flip AEIP $\mathrm{Flip}(F, G_1, G_2)$ (`Section 4.3`, lines
636–640), parameterized by the reference Bernoulli(1/2) variable `B`. -/
def predFlip {Ω αB αF α₁ α₂ : Type*} [Fintype Ω] [Fintype αB] [Fintype αF] [Fintype α₁]
    [Fintype α₂] (p : PMF Ω) (B : Ω → αB) (F : Ω → αF) (G₁ : Ω → α₁) (G₂ : Ω → α₂) : Prop :=
  ∃ U Z₁ Z₂ : Ω → Fin (Fintype.card Ω),
    supportCardRV p U ≤ 4 ∧
    supportCardRV p Z₁ ≤ 3 ∧
    supportCardRV p Z₂ ≤ 3 ∧
    predUnifK p B 4 unifRat4 unifRat5 U ∧
    predUnifK p B 2 unifRat2 unifRat3 F ∧
    condEntropyBits p (fun ω ↦ (F ω, G₁ ω, G₂ ω)) U = 0 ∧
    condMutualInfoBits p G₁ G₂ F = 0 ∧
    predUnifK p B 3 unifRat3 unifRat4 Z₁ ∧
    mutualInfoBits p Z₁ G₁ = 0 ∧
    condEntropyBits p U (fun ω ↦ (G₁ ω, Z₁ ω)) = 0 ∧
    predUnifK p B 3 unifRat3 unifRat4 Z₂ ∧
    mutualInfoBits p Z₂ G₂ = 0 ∧
    condEntropyBits p U (fun ω ↦ (G₂ ω, Z₂ ω)) = 0

/-- Definitional unfolding of `predFlip`. -/
lemma predFlip_def {Ω αB αF α₁ α₂ : Type*} [Fintype Ω] [Fintype αB] [Fintype αF] [Fintype α₁]
    [Fintype α₂] (p : PMF Ω) (B : Ω → αB) (F : Ω → αF) (G₁ : Ω → α₁) (G₂ : Ω → α₂) :
    predFlip p B F G₁ G₂ =
      (∃ U Z₁ Z₂ : Ω → Fin (Fintype.card Ω),
        supportCardRV p U ≤ 4 ∧
        supportCardRV p Z₁ ≤ 3 ∧
        supportCardRV p Z₂ ≤ 3 ∧
        predUnifK p B 4 unifRat4 unifRat5 U ∧
        predUnifK p B 2 unifRat2 unifRat3 F ∧
        condEntropyBits p (fun ω ↦ (F ω, G₁ ω, G₂ ω)) U = 0 ∧
        condMutualInfoBits p G₁ G₂ F = 0 ∧
        predUnifK p B 3 unifRat3 unifRat4 Z₁ ∧
        mutualInfoBits p Z₁ G₁ = 0 ∧
        condEntropyBits p U (fun ω ↦ (G₁ ω, Z₁ ω)) = 0 ∧
        predUnifK p B 3 unifRat3 unifRat4 Z₂ ∧
        mutualInfoBits p Z₂ G₂ = 0 ∧
        condEntropyBits p U (fun ω ↦ (G₂ ω, Z₂ ω)) = 0) := by
  unfold predFlip; rfl

/-- Measure-preserving pullback invariance of `predFlip`. -/
theorem predFlip_comp_map {Ω Ω' αB αF α₁ α₂ : Type*} [Fintype Ω] [Fintype Ω']
    [Fintype αB] [Fintype αF] [Fintype α₁] [Fintype α₂]
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω')
    {B : Ω → αB} {F : Ω → αF} {G₁ : Ω → α₁} {G₂ : Ω → α₂}
    (h : predFlip p B F G₁ G₂) :
    predFlip p' (B ∘ π) (F ∘ π) (G₁ ∘ π) (G₂ ∘ π) := by
  rw [predFlip_def] at h ⊢
  rcases h with ⟨U, Z₁, Z₂, cU, cZ1, cZ2, hU, hF, hFG, hcmi, hZ1, hi1, hU1, hZ2, hi2, hU2⟩
  let e := Fin.castLE hle
  have he : Function.Injective e := Fin.castLE_injective hle
  refine ⟨e ∘ U ∘ π, e ∘ Z₁ ∘ π, e ∘ Z₂ ∘ π, ?_, ?_, ?_,
    predUnifK_comp_inj (predUnifK_comp_map hπ hle hU) Function.injective_id he,
    predUnifK_comp_map hπ hle hF, ?_, ?_,
    predUnifK_comp_inj (predUnifK_comp_map hπ hle hZ1) Function.injective_id he, ?_, ?_,
    predUnifK_comp_inj (predUnifK_comp_map hπ hle hZ2) Function.injective_id he, ?_, ?_⟩
  · simpa [supportCardRV_comp_inj_map p' _ he, supportCardRV_comp_map hπ] using cU
  · simpa [supportCardRV_comp_inj_map p' _ he, supportCardRV_comp_map hπ] using cZ1
  · simpa [supportCardRV_comp_inj_map p' _ he, supportCardRV_comp_map hπ] using cZ2
  · rw [show e ∘ U ∘ π = e ∘ (U ∘ π) from rfl, condEntropyBits_comp_inj_right p' _ (U ∘ π) he]
    exact (condEntropyBits_comp_map_eq_zero hπ (fun ω ↦ (F ω, G₁ ω, G₂ ω)) U).2 hFG
  · exact (condMutualInfoBits_comp_map_eq_zero hπ G₁ G₂ F).2 hcmi
  · rw [mutualInfoBits_def, show e ∘ Z₁ ∘ π = e ∘ (Z₁ ∘ π) from rfl,
      condMutualInfoBits_comp_inj_left p' (Z₁ ∘ π) _ _ he, ← mutualInfoBits_def]
    exact (mutualInfoBits_comp_map_eq_zero hπ Z₁ G₁).2 hi1
  · rw [show (fun ω' ↦ ((G₁ ∘ π) ω', (e ∘ Z₁ ∘ π) ω')) =
        (Prod.map id e) ∘ ((fun ω ↦ (G₁ ω, Z₁ ω)) ∘ π) from rfl,
      condEntropyBits_comp_inj_right p' (e ∘ U ∘ π) _ (Function.injective_id.prodMap he),
      show e ∘ U ∘ π = e ∘ (U ∘ π) from rfl, condEntropyBits_comp_inj_left p' (U ∘ π) _ he]
    exact (condEntropyBits_comp_map_eq_zero hπ U (fun ω ↦ (G₁ ω, Z₁ ω))).2 hU1
  · rw [mutualInfoBits_def, show e ∘ Z₂ ∘ π = e ∘ (Z₂ ∘ π) from rfl,
      condMutualInfoBits_comp_inj_left p' (Z₂ ∘ π) _ _ he, ← mutualInfoBits_def]
    exact (mutualInfoBits_comp_map_eq_zero hπ Z₂ G₂).2 hi2
  · rw [show (fun ω' ↦ ((G₂ ∘ π) ω', (e ∘ Z₂ ∘ π) ω')) =
        (Prod.map id e) ∘ ((fun ω ↦ (G₂ ω, Z₂ ω)) ∘ π) from rfl,
      condEntropyBits_comp_inj_right p' (e ∘ U ∘ π) _ (Function.injective_id.prodMap he),
      show e ∘ U ∘ π = e ∘ (U ∘ π) from rfl, condEntropyBits_comp_inj_left p' (U ∘ π) _ he]
    exact (condEntropyBits_comp_map_eq_zero hπ U (fun ω ↦ (G₂ ω, Z₂ ω))).2 hU2

/-- Injective post-composition invariance of `predFlip`. -/
theorem predFlip_comp_inj {Ω αB αB' αF αF' α₁ α₁' α₂ α₂' : Type*} [Fintype Ω]
    [Fintype αB] [Fintype αB'] [Fintype αF] [Fintype αF'] [Fintype α₁] [Fintype α₁']
    [Fintype α₂] [Fintype α₂'] {p : PMF Ω}
    {B : Ω → αB} {F : Ω → αF} {G₁ : Ω → α₁} {G₂ : Ω → α₂}
    (h : predFlip p B F G₁ G₂)
    {fB : αB → αB'} {fF : αF → αF'} {f₁ : α₁ → α₁'} {f₂ : α₂ → α₂'}
    (hfB : Function.Injective fB) (hfF : Function.Injective fF)
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂) :
    predFlip p (fB ∘ B) (fF ∘ F) (f₁ ∘ G₁) (f₂ ∘ G₂) := by
  rw [predFlip_def] at h ⊢
  rcases h with ⟨U, Z₁, Z₂, cU, cZ1, cZ2, hU, hF, hFG, hcmi, hZ1, hi1, hU1, hZ2, hi2, hU2⟩
  refine ⟨U, Z₁, Z₂, cU, cZ1, cZ2,
    predUnifK_comp_inj hU hfB Function.injective_id,
    predUnifK_comp_inj hF hfB hfF, ?_, ?_,
    predUnifK_comp_inj hZ1 hfB Function.injective_id, ?_, ?_,
    predUnifK_comp_inj hZ2 hfB Function.injective_id, ?_, ?_⟩
  · have hinj : Function.Injective (fun t : αF × α₁ × α₂ ↦ (fF t.1, f₁ t.2.1, f₂ t.2.2)) :=
      hfF.prodMap (hf₁.prodMap hf₂)
    exact (condEntropyBits_comp_inj_left p (fun ω ↦ (F ω, G₁ ω, G₂ ω)) U hinj).2 hFG
  · rw [condMutualInfoBits_comp_inj_left p G₁ _ _ hf₁,
      condMutualInfoBits_comp_inj_right p G₁ G₂ _ hf₂,
      condMutualInfoBits_comp_inj_cond p G₁ G₂ F hfF]
    exact hcmi
  · rw [mutualInfoBits_def, condMutualInfoBits_comp_inj_right p Z₁ G₁ _ hf₁, ← mutualInfoBits_def]
    exact hi1
  · exact (condEntropyBits_comp_inj_right p U (fun ω ↦ (G₁ ω, Z₁ ω))
      (hf₁.prodMap Function.injective_id)).2 hU1
  · rw [mutualInfoBits_def, condMutualInfoBits_comp_inj_right p Z₂ G₂ _ hf₂, ← mutualInfoBits_def]
    exact hi2
  · exact (condEntropyBits_comp_inj_right p U (fun ω ↦ (G₂ ω, Z₂ ω))
      (hf₂.prodMap Function.injective_id)).2 hU2

section FlipSoundHelpers

private noncomputable def rvSupp {Ω α : Type*} [Fintype α] (p : PMF Ω) (X : Ω → α) : Finset α :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun x ↦ p.map X x ≠ 0

private lemma mem_rvSupp {Ω α : Type*} [Fintype α] {p : PMF Ω} {X : Ω → α} {x : α} :
    x ∈ rvSupp p X ↔ p.map X x ≠ 0 := by
  classical
  dsimp only [rvSupp]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma mem_rvSupp_support {Ω α : Type*} [Fintype α] {p : PMF Ω} {X : Ω → α} {x : α} :
    x ∈ rvSupp p X ↔ x ∈ (p.map X).support :=
  mem_rvSupp.trans ((p.map X).mem_support_iff x).symm

private noncomputable def rvFilter {α : Type*} (S : Finset α) (q : α → Prop) : Finset α :=
  let _ := Classical.propDecidable
  S.filter q

private lemma mem_rvFilter {α : Type*} {S : Finset α} {q : α → Prop} {x : α} :
    x ∈ rvFilter S q ↔ x ∈ S ∧ q x := by
  classical
  dsimp only [rvFilter]
  exact Finset.mem_filter

private lemma rvSupp_card {Ω α : Type*} [Fintype Ω] [Fintype α]
    (p : PMF Ω) (X : Ω → α) :
    (rvSupp p X).card = supportCardRV p X := by
  classical
  rw [supportCardRV_def]
  congr 1
  ext x
  simp only [mem_rvSupp, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hx ↦ ?_, fun ⟨ω, hω, hx⟩ ↦ ?_⟩
  · obtain ⟨ω, hω, hx⟩ := (PMF.mem_support_map_iff X p x).1 (((p.map X).mem_support_iff x).2 hx)
    exact ⟨ω, (p.mem_support_iff ω).1 hω, hx⟩
  · subst hx
    exact ((p.map X).mem_support_iff (X ω)).1
      ((PMF.mem_support_map_iff X p (X ω)).2 ⟨ω, (p.mem_support_iff ω).2 hω, rfl⟩)

private lemma exists_other_in_finset {α : Type*} (S : Finset α) (h : 1 < S.card) (a : α) :
    ∃ b ∈ S, b ≠ a := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h
  by_cases hxa : x = a
  · exact ⟨y, hy, fun hya ↦ hxy (hxa.trans hya.symm)⟩
  · exact ⟨x, hx, hxa⟩

private lemma pmf_sum_toReal_univ {α : Type*} [Fintype α] (r : PMF α) :
    ∑ x : α, (r x).toReal = 1 := by
  have h1 : ∑ x : α, r x = 1 := by
    have ht := r.tsum_coe
    rwa [tsum_fintype] at ht
  rw [← ENNReal.toReal_sum fun x _ ↦ r.apply_ne_top x, h1, ENNReal.toReal_one]

private lemma pmf_map_fiber_sum {Ω α β : Type*} [Finite Ω] [Fintype α]
    (p : PMF Ω) (U : Ω → α) (Y : Ω → β) (f : α → β)
    (hf : ∀ ω ∈ p.support, Y ω = f (U ω)) (y : β) :
    p.map Y y = ∑ u : α, @ite _ (f u = y) (Classical.propDecidable _) (p.map U u) 0 := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [PMF.map_apply, tsum_fintype]
  have hu_sum : ∀ u : α, p.map U u = ∑ ω : Ω, if u = U ω then p ω else 0 := fun u ↦ by
    rw [PMF.map_apply, tsum_fintype]
  calc
    (∑ ω : Ω, if y = Y ω then p ω else 0)
      = ∑ ω : Ω, ∑ u : α, if f u = y then (if u = U ω then p ω else 0) else 0 := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases hω0 : p ω = 0
          · simp [hω0]
          · have hsupp : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
            by_cases hy : y = Y ω
            · have hfy : f (U ω) = y := (hf ω hsupp).symm.trans hy.symm
              rw [ite_eq_left hy, Finset.sum_eq_single (U ω)]
              · rw [ite_eq_left hfy, ite_eq_left rfl]
              · intro u _ hne
                by_cases hfu : f u = y
                · rw [ite_eq_left hfu, ite_eq_right hne]
                · rw [ite_eq_right hfu]
              · intro hm; exact absurd (Finset.mem_univ (U ω)) hm
            · rw [ite_eq_right hy]
              symm
              refine Finset.sum_eq_zero fun u _ ↦ ?_
              by_cases hfuy : f u = y
              · have hne : u ≠ U ω := fun heq ↦ hy (by rw [hf ω hsupp, ← heq, hfuy])
                rw [ite_eq_left hfuy, ite_eq_right hne]
              · rw [ite_eq_right hfuy]
    _ = ∑ u : α, ∑ ω : Ω, if f u = y then (if u = U ω then p ω else 0) else 0 :=
          Finset.sum_comm
    _ = ∑ u : α, if f u = y then p.map U u else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hfuy : f u = y
          · simp [hfuy, hu_sum]
          · simp [hfuy]

private lemma pmf_map_fiber_filter {Ω α β : Type*} [Finite Ω] [Fintype α]
    (p : PMF Ω) (U : Ω → α) (Y : Ω → β) (f : α → β)
    (hf : ∀ ω ∈ p.support, Y ω = f (U ω)) (y : β) :
    p.map Y y = ∑ u ∈ rvFilter (rvSupp p U) (fun u ↦ f u = y), p.map U u := by
  classical
  rw [pmf_map_fiber_sum p U Y f hf y, show rvFilter (rvSupp p U) (fun u ↦ f u = y) =
    (rvSupp p U).filter (fun u ↦ f u = y) from rfl, ← Finset.sum_filter (p := fun u ↦ f u = y)]
  symm
  refine Finset.sum_subset (fun u hu ↦ Finset.mem_filter.2
    ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2⟩) fun u hu hnu ↦ ?_
  have hfuy : f u = y := (Finset.mem_filter.1 hu).2
  by_contra hnz
  exact hnu (Finset.mem_filter.2 ⟨mem_rvSupp.2 hnz, hfuy⟩)

private lemma flip_coord_dichotomy {Ω αU αZ αG : Type*} [Fintype Ω] [Fintype αU] [Fintype αZ]
    [Fintype αG] [DecidableEq αG] {p : PMF Ω} {U : Ω → αU} {Z : Ω → αZ} {G : Ω → αG}
    (hUu : IsUniformOnSupport p U) (hUc : supportCardRV p U = 4)
    (hZu : IsUniformOnSupport p Z) (hZc : supportCardRV p Z = 3)
    (hGU : condEntropyBits p G U = 0) (hZG : mutualInfoBits p Z G = 0)
    (hUGZ : condEntropyBits p U (fun ω ↦ (G ω, Z ω)) = 0) :
    ((rvSupp p G).card = 4 ∧ ∀ g ∈ rvSupp p G, (p.map G g).toReal = 1 / 4) ∨
    (∃ g₀ g₁ : αG, g₀ ≠ g₁ ∧ rvSupp p G = {g₀, g₁} ∧
      (p.map G g₀).toReal = 3 / 4 ∧ (p.map G g₁).toReal = 1 / 4) := by
  classical
  have hSUc : (rvSupp p U).card = 4 := (rvSupp_card p U).trans hUc
  have hSZc : (rvSupp p Z).card = 3 := (rvSupp_card p Z).trans hZc
  have hU_mass : ∀ u ∈ rvSupp p U, (p.map U u).toReal = 1 / 4 := fun u hu ↦ by
    have := isUniformOnSupport_const_value hUu (mem_rvSupp.1 hu)
    rwa [hUc] at this
  have hZ_mass : ∀ z ∈ rvSupp p Z, (p.map Z z).toReal = 1 / 3 := fun z hz ↦ by
    have := isUniformOnSupport_const_value hZu (mem_rvSupp.1 hz)
    rwa [hZc] at this
  obtain ⟨f, hf⟩ := (condEntropyBits_eq_zero_iff_exists_fun p G U).1 hGU
  obtain ⟨h, hh⟩ := (condEntropyBits_eq_zero_iff_exists_fun p U (fun ω ↦ (G ω, Z ω))).1 hUGZ
  have hind := (mutualInfoBits_eq_zero_iff p Z G).1 hZG
  have hfib_dich :
      ∀ g ∈ rvSupp p G, (p.map G g).toReal = 1 / 4 ∨ (p.map G g).toReal = 3 / 4 := by
    intro g hg
    have hg_nz : p.map G g ≠ 0 := mem_rvSupp.1 hg
    let Ug := (rvSupp p U).filter fun u ↦ f u = g
    have hmap_in : ∀ z ∈ rvSupp p Z, h (g, z) ∈ Ug := fun z hz ↦ by
      have hz_nz : p.map Z z ≠ 0 := mem_rvSupp.1 hz
      have hp : p.map (fun ω ↦ (Z ω, G ω)) (z, g) ≠ 0 := by
        rw [hind z g]; exact mul_ne_zero hz_nz hg_nz
      obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
        (((p.map _).mem_support_iff _).2 hp)
      obtain ⟨hzω, hgω⟩ := Prod.mk.inj hωeq
      have hUω : U ω = h (g, z) := by rw [hh ω hω, hgω, hzω]
      refine Finset.mem_filter.2 ⟨mem_rvSupp.2 ?_, ?_⟩
      · rw [← hUω]
        exact ((p.map U).mem_support_iff _).1 ((PMF.mem_support_map_iff U p _).2 ⟨ω, hω, rfl⟩)
      · rw [← hUω, ← hf ω hω, hgω]
    have hfib_mass : ∀ u ∈ Ug,
        (p.map U u).toReal = (p.map G g).toReal * (1 / 3) *
          (((rvSupp p Z).filter fun z ↦ h (g, z) = u).card : ℝ) := fun u hu ↦ by
      have hfu : f u = g := (Finset.mem_filter.1 hu).2
      have hpU : p.map U u = ∑ z ∈ (rvSupp p Z).filter (fun z ↦ h (g, z) = u),
          p.map (fun ω ↦ (Z ω, G ω)) (z, g) := by
        rw [PMF.map_apply, tsum_fintype]
        have hfib_sum : ∀ z : αZ,
            p.map (fun ω ↦ (Z ω, G ω)) (z, g) =
              ∑ ω : Ω, if (Z ω = z ∧ G ω = g) then p ω else 0 := fun z ↦ by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          by_cases hc : Z ω = z ∧ G ω = g
          · simp [hc]
          · have hne : (z, g) ≠ (Z ω, G ω) := fun heq ↦ hc
              ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2.symm⟩
            simp [hc, hne]
        simp_rw [hfib_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hω0 : p ω = 0
        · simp [hω0]
        · have hsupp : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
          by_cases huω : u = U ω
          · have hgω : G ω = g := by rw [hf ω hsupp, ← huω, hfu]
            have hzSZ : Z ω ∈ rvSupp p Z := mem_rvSupp.2
              (((p.map Z).mem_support_iff _).1 ((PMF.mem_support_map_iff Z p _).2 ⟨ω, hsupp, rfl⟩))
            have hhω : h (g, Z ω) = u := by rw [← hgω, ← hh ω hsupp, huω]
            rw [ite_eq_left huω, Finset.sum_eq_single (Z ω)]
            · simp [hgω]
            · intro z _ hz; simp [hz.symm]
            · intro hmem; exact absurd (Finset.mem_filter.2 ⟨hzSZ, hhω⟩) hmem
          · rw [ite_eq_right huω]
            symm
            refine Finset.sum_eq_zero fun z hz ↦ ?_
            have hne : ¬(Z ω = z ∧ G ω = g) := fun ⟨hzω, hgω⟩ ↦ huω <| by
              rw [hh ω hsupp, hgω, hzω, (Finset.mem_filter.1 hz).2]
            simp [hne]
      rw [hpU, ENNReal.toReal_sum (fun z _ ↦ (p.map _).apply_ne_top _)]
      have hterm : ∀ z ∈ (rvSupp p Z).filter (fun z ↦ h (g, z) = u),
          (p.map (fun ω ↦ (Z ω, G ω)) (z, g)).toReal = (p.map G g).toReal * (1 / 3) :=
        fun z hz ↦ by
          rw [hind z g, ENNReal.toReal_mul, hZ_mass z (Finset.mem_filter.1 hz).1, mul_comm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    have hfib_pos : ∀ u ∈ Ug,
        0 < ((rvSupp p Z).filter fun z ↦ h (g, z) = u).card := fun u hu ↦ by
      have hu_nz : p.map U u ≠ 0 := mem_rvSupp.1 (Finset.mem_filter.1 hu).1
      have hpos : 0 < (p.map U u).toReal := ENNReal.toReal_pos hu_nz ((p.map U).apply_ne_top u)
      rw [hfib_mass u hu] at hpos
      by_contra h0
      have heq0 : ((rvSupp p Z).filter fun z ↦ h (g, z) = u).card = 0 := by omega
      simp [heq0] at hpos
    have hsum_deg : ∑ u ∈ Ug, ((rvSupp p Z).filter fun z ↦ h (g, z) = u).card = 3 := by
      rw [← hSZc, ← Finset.card_eq_sum_card_fiberwise hmap_in]
    have hsz_nonempty : (rvSupp p Z).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨z₀, hz₀⟩ := hsz_nonempty
    let u₀ := h (g, z₀)
    have hu₀ : u₀ ∈ Ug := hmap_in z₀ hz₀
    let d₀ := ((rvSupp p Z).filter fun z ↦ h (g, z) = u₀).card
    have hd₀_pos : 0 < d₀ := hfib_pos u₀ hu₀
    have hd_const : ∀ u ∈ Ug,
        ((rvSupp p Z).filter fun z ↦ h (g, z) = u).card = d₀ := fun u hu ↦ by
      have hm1 := hfib_mass u hu
      have hm0 := hfib_mass u₀ hu₀
      rw [hU_mass u (Finset.mem_filter.1 hu).1] at hm1
      rw [hU_mass u₀ (Finset.mem_filter.1 hu₀).1] at hm0
      have heq_real :
          (((rvSupp p Z).filter fun z ↦ h (g, z) = u).card : ℝ) = (d₀ : ℝ) := by
        have hpos' : (0 : ℝ) < (p.map G g).toReal * (1 / 3) := by
          have := ENNReal.toReal_pos hg_nz ((p.map G).apply_ne_top g)
          positivity
        exact mul_left_cancel₀ hpos'.ne' (hm1.symm.trans hm0)
      exact Nat.cast_injective heq_real
    have hprod3 : Ug.card * d₀ = 3 := by
      rw [← hsum_deg, Finset.sum_congr rfl hd_const, Finset.sum_const, smul_eq_mul]
    have hg_mass_eq : (p.map G g).toReal = (Ug.card : ℝ) / 4 := by
      have hm0 := hfib_mass u₀ hu₀
      rw [hU_mass u₀ (Finset.mem_filter.1 hu₀).1] at hm0
      have hcast3 : (Ug.card : ℝ) * (d₀ : ℝ) = 3 := by exact_mod_cast hprod3
      calc (p.map G g).toReal
          = (p.map G g).toReal * (1 / 3) * (d₀ : ℝ) * (Ug.card : ℝ) := by
            rw [mul_assoc, mul_assoc, mul_comm (d₀ : ℝ) (Ug.card : ℝ), hcast3]; ring
        _ = (1 / 4) * (Ug.card : ℝ) := by rw [← hm0]
        _ = (Ug.card : ℝ) / 4 := by ring
    have hcard_cases : Ug.card = 1 ∨ Ug.card = 3 := by
      have hle : Ug.card ≤ 3 := by
        calc Ug.card = Ug.card * 1 := (Nat.mul_one _).symm
          _ ≤ Ug.card * d₀ := Nat.mul_le_mul_left _ hd₀_pos
          _ = 3 := hprod3
      interval_cases huc : Ug.card
      · omega
      · left; rfl
      · omega
      · right; rfl
    rcases hcard_cases with h1 | h3
    · left; rw [hg_mass_eq, h1]; norm_num
    · right; rw [hg_mass_eq, h3]; norm_num
  have hsum_SG : ∑ g ∈ rvSupp p G, (p.map G g).toReal = 1 := by
    rw [← pmf_sum_toReal_univ (p.map G)]
    refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_
    have h0 : p.map G g = 0 := by
      by_contra hne
      exact hg (mem_rvSupp.2 hne)
    simp [h0]
  by_cases hex3 : ∃ g₀ ∈ rvSupp p G, (p.map G g₀).toReal = 3 / 4
  · right
    obtain ⟨g₀, hg₀, hgm₀⟩ := hex3
    let SG' := (rvSupp p G).erase g₀
    have hsum' : ∑ g ∈ SG', (p.map G g).toReal = 1 / 4 := by
      have hsplit := Finset.add_sum_erase (rvSupp p G) (fun g ↦ (p.map G g).toReal) hg₀
      linarith [hsum_SG, hgm₀, hsplit]
    have hSG'_mem : ∀ g ∈ SG', (p.map G g).toReal = 1 / 4 := fun g hg ↦ by
      rcases hfib_dich g (Finset.mem_of_mem_erase hg) with h14 | h34
      · exact h14
      · have hle : (p.map G g).toReal ≤ ∑ x ∈ SG', (p.map G x).toReal :=
          Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hg
        linarith
    have hcard' : SG'.card = 1 := by
      have hconst : ∑ g ∈ SG', (p.map G g).toReal = (SG'.card : ℝ) * (1 / 4) := by
        rw [Finset.sum_congr rfl hSG'_mem, Finset.sum_const, nsmul_eq_mul]
      have hcR : (SG'.card : ℝ) = 1 := by linarith [hsum', hconst]
      exact Nat.cast_injective (by simpa using hcR : (SG'.card : ℝ) = (1 : ℕ))
    obtain ⟨g₁, hg₁_eq⟩ := Finset.card_eq_one.1 hcard'
    have hg₁ : g₁ ∈ SG' := by rw [hg₁_eq]; exact Finset.mem_singleton_self g₁
    have hne : g₀ ≠ g₁ := (Finset.mem_erase.1 hg₁).1.symm
    have hSG_eq : rvSupp p G = {g₀, g₁} := by
      rw [← Finset.insert_erase hg₀]
      simp [SG', hg₁_eq]
    exact ⟨g₀, g₁, hne, hSG_eq, hgm₀, hSG'_mem g₁ hg₁⟩
  · left
    have hSG_14 : ∀ g ∈ rvSupp p G, (p.map G g).toReal = 1 / 4 := fun g hg ↦
      (hfib_dich g hg).resolve_right fun h34 ↦ hex3 ⟨g, hg, h34⟩
    have hconst : ∑ g ∈ rvSupp p G, (p.map G g).toReal = ((rvSupp p G).card : ℝ) * (1 / 4) := by
      rw [Finset.sum_congr rfl hSG_14, Finset.sum_const, nsmul_eq_mul]
    have hcR : ((rvSupp p G).card : ℝ) = 4 := by linarith [hsum_SG, hconst]
    exact ⟨Nat.cast_injective (by simpa using hcR : ((rvSupp p G).card : ℝ) = (4 : ℕ)), hSG_14⟩

private lemma flip_hinj_of_card4 {Ω αU αG : Type*} [Fintype Ω] [Fintype αU] [Fintype αG]
    {p : PMF Ω} {U : Ω → αU} {G : Ω → αG} {fG : αU → αG}
    (hUc : supportCardRV p U = 4)
    (hfG : ∀ ω ∈ p.support, G ω = fG (U ω))
    (hc4 : (rvSupp p G).card = 4) :
    Set.InjOn fG (rvSupp p U) := by
  classical
  have hSUc : (rvSupp p U).card = 4 := (rvSupp_card p U).trans hUc
  have hsurj : Set.SurjOn fG (rvSupp p U) (rvSupp p G) := fun g hg ↦ by
    have hgnz : p.map G g ≠ 0 := mem_rvSupp.1 hg
    obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff G p g).1
      (((p.map G).mem_support_iff g).2 hgnz)
    refine ⟨U ω, mem_rvSupp.2
      (((p.map U).mem_support_iff _).1 ((PMF.mem_support_map_iff U p _).2 ⟨ω, hω, rfl⟩)), ?_⟩
    rw [← hfG ω hω, hωeq]
  have hmap : ∀ u ∈ rvSupp p U, fG u ∈ rvSupp p G := fun u hu ↦ by
    have hunz : p.map U u ≠ 0 := mem_rvSupp.1 hu
    obtain ⟨ω, hω, rfl⟩ := (PMF.mem_support_map_iff U p u).1
      (((p.map U).mem_support_iff u).2 hunz)
    refine mem_rvSupp.2 ?_
    rw [← hfG ω hω]
    exact ((p.map G).mem_support_iff _).1 ((PMF.mem_support_map_iff G p _).2 ⟨ω, hω, rfl⟩)
  have himg : (rvSupp p U).image fG = rvSupp p G := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 hmap)
    (by
      rw [hc4]
      calc 4 = (rvSupp p G).card := hc4.symm
        _ ≤ ((rvSupp p U).image fG).card := Finset.card_le_card fun g hg ↦ by
            obtain ⟨u, hu, rfl⟩ := hsurj hg
            exact Finset.mem_image_of_mem fG hu)
  exact Finset.injOn_of_card_image_eq (by rw [himg, hc4, hSUc])

private lemma flip_not_card4 {Ω αU αF αA αB' : Type*} [Fintype Ω] [Fintype αU] [Fintype αF]
    [Fintype αA] [Fintype αB'] [DecidableEq αB']
    {p : PMF Ω} {U : Ω → αU} {F : Ω → αF} {GA : Ω → αA} {GB : Ω → αB'}
    {fF : αU → αF} {fA : αU → αA} {fB : αU → αB'}
    (hUc : supportCardRV p U = 4) (hFc : supportCardRV p F = 2)
    (hUmass : ∀ u ∈ rvSupp p U, (p.map U u).toReal = 1 / 4)
    (hUF_card : ∀ f ∈ rvSupp p F, (rvFilter (rvSupp p U) fun u ↦ fF u = f).card = 2)
    (hfF : ∀ ω ∈ p.support, F ω = fF (U ω))
    (hfA : ∀ ω ∈ p.support, GA ω = fA (U ω))
    (hfB : ∀ ω ∈ p.support, GB ω = fB (U ω))
    (htrip : ∀ (ga : αA) (gb : αB') (f : αF),
      (∃ u₁ ∈ rvSupp p U, fF u₁ = f ∧ fA u₁ = ga) →
      (∃ u₂ ∈ rvSupp p U, fF u₂ = f ∧ fB u₂ = gb) →
      ∃ u₃ ∈ rvSupp p U, fF u₃ = f ∧ fA u₃ = ga ∧ fB u₃ = gb)
    (hDA : (rvSupp p GA).card = 4)
    (hDB : (rvSupp p GB).card = 4 ∨
      ∃ gb₀ gb₁ : αB', gb₀ ≠ gb₁ ∧ rvSupp p GB = {gb₀, gb₁} ∧
        (p.map GB gb₀).toReal = 3 / 4 ∧ (p.map GB gb₁).toReal = 1 / 4) : False := by
  classical
  have hSFc : (rvSupp p F).card = 2 := (rvSupp_card p F).trans hFc
  have hinjA : Set.InjOn fA (rvSupp p U) := flip_hinj_of_card4 hUc hfA hDA
  have hex_split : ∃ f ∈ rvSupp p F, ∃ u₁ ∈ rvSupp p U, ∃ u₂ ∈ rvSupp p U,
      u₁ ≠ u₂ ∧ fF u₁ = f ∧ fF u₂ = f ∧ fB u₁ ≠ fB u₂ := by
    rcases hDB with h4B | ⟨gb₀, gb₁, _, _, _, hgb1_mass⟩
    · have hinjB : Set.InjOn fB (rvSupp p U) := flip_hinj_of_card4 hUc hfB h4B
      obtain ⟨f, hf⟩ := Finset.card_pos.1 (by omega : 0 < (rvSupp p F).card)
      obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.1 (by rw [hUF_card f hf]; decide)
      have h1F := mem_rvFilter.1 hu₁
      have h2F := mem_rvFilter.1 hu₂
      exact ⟨f, hf, u₁, h1F.1, u₂, h2F.1, hne, h1F.2, h2F.2,
        fun heq ↦ hne (hinjB h1F.1 h2F.1 heq)⟩
    · have hgb1_nz : p.map GB gb₁ ≠ 0 := by intro h0; simp [h0] at hgb1_mass
      obtain ⟨ω₁, hω₁, hω1eq⟩ := (PMF.mem_support_map_iff GB p gb₁).1
        (((p.map GB).mem_support_iff gb₁).2 hgb1_nz)
      let f := F ω₁
      have hf : f ∈ rvSupp p F := mem_rvSupp.2
        (((p.map F).mem_support_iff _).1 ((PMF.mem_support_map_iff F p _).2 ⟨ω₁, hω₁, rfl⟩))
      let Uf := rvFilter (rvSupp p U) fun u ↦ fF u = f
      have hUfc : Uf.card = 2 := hUF_card f hf
      have hu1_mem : U ω₁ ∈ Uf := mem_rvFilter.2 ⟨mem_rvSupp.2
        (((p.map U).mem_support_iff _).1 ((PMF.mem_support_map_iff U p _).2 ⟨ω₁, hω₁, rfl⟩)),
        (hfF ω₁ hω₁).symm⟩
      obtain ⟨u₂, hu₂_mem, hne⟩ := exists_other_in_finset Uf (by omega : 1 < Uf.card) (U ω₁)
      have h1F := mem_rvFilter.1 hu1_mem
      have h2F := mem_rvFilter.1 hu₂_mem
      refine ⟨f, hf, U ω₁, h1F.1, u₂, h2F.1, hne.symm, h1F.2, h2F.2, fun heq ↦ ?_⟩
      have hU1_B : fB (U ω₁) = gb₁ := by rw [← hfB ω₁ hω₁, hω1eq]
      have hu2_B : fB u₂ = gb₁ := heq.symm.trans hU1_B
      have hsum_le : (p.map U (U ω₁)).toReal + (p.map U u₂).toReal ≤ (p.map GB gb₁).toReal := by
        have hm := pmf_map_fiber_filter p U GB fB hfB gb₁
        have hreal := congrArg ENNReal.toReal hm
        rw [ENNReal.toReal_sum (fun u _ ↦ (p.map U).apply_ne_top u)] at hreal
        have hsub : {U ω₁, u₂} ⊆ rvFilter (rvSupp p U) (fun u ↦ fB u = gb₁) := fun u hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          refine mem_rvFilter.2 ?_
          rcases hu with rfl | rfl
          · exact ⟨h1F.1, hU1_B⟩
          · exact ⟨h2F.1, hu2_B⟩
        have hpair : (p.map U (U ω₁)).toReal + (p.map U u₂).toReal =
            ∑ u ∈ ({U ω₁, u₂} : Finset αU), (p.map U u).toReal := by
          rw [Finset.sum_pair hne.symm]
        rw [hpair, hreal]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
      linarith [hUmass (U ω₁) h1F.1, hUmass u₂ h2F.1, hgb1_mass]
  obtain ⟨f, hf, u₁, hu₁, u₂, hu₂, hne, hf1, hf2, hBne⟩ := hex_split
  obtain ⟨u₃, hu₃, hf3, hA3, hB3⟩ := htrip (fA u₁) (fB u₂) f
    ⟨u₁, hu₁, hf1, rfl⟩ ⟨u₂, hu₂, hf2, rfl⟩
  have hu13 : u₃ = u₁ := hinjA hu₃ hu₁ hA3
  rw [hu13] at hB3
  exact hBne hB3

private lemma flip_uniq_of_quarter {Ω αU αG : Type*} [Finite Ω] [Fintype αU]
    {p : PMF Ω} {U : Ω → αU} {G : Ω → αG} {fG : αU → αG}
    (hUmass : ∀ u ∈ rvSupp p U, (p.map U u).toReal = 1 / 4)
    (hfG : ∀ ω ∈ p.support, G ω = fG (U ω))
    {g₁ : αG} (hg1m : (p.map G g₁).toReal = 1 / 4) :
    ∃! u ∈ rvSupp p U, fG u = g₁ := by
  classical
  let Ug := rvFilter (rvSupp p U) (fun u ↦ fG u = g₁)
  have hsum := pmf_map_fiber_filter p U G fG hfG g₁
  have hreal := congrArg ENNReal.toReal hsum
  rw [hg1m, ENNReal.toReal_sum (fun u _ ↦ (p.map U).apply_ne_top u)] at hreal
  have hterm : ∀ u ∈ Ug, (p.map U u).toReal = 1 / 4 := fun u hu ↦
    hUmass u (mem_rvFilter.1 hu).1
  change 1 / 4 = ∑ u ∈ Ug, (p.map U u).toReal at hreal
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at hreal
  have hcR : (Ug.card : ℝ) = 1 := by linarith [hreal]
  have hcard1 : Ug.card = 1 :=
    Nat.cast_injective (by simpa using hcR : (Ug.card : ℝ) = (1 : ℕ))
  obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.1 hcard1
  refine ⟨u₀, mem_rvFilter.1 (hu₀_eq ▸ Finset.mem_singleton_self u₀), fun u' hu' ↦ ?_⟩
  have hm' : u' ∈ Ug := mem_rvFilter.2 hu'
  rw [hu₀_eq, Finset.mem_singleton] at hm'
  exact hm'

end FlipSoundHelpers

/-- Soundness of $\mathrm{Flip}(F, G_1, G_2)$ (Lemma `\label{lemma:flip1}`, "only if" direction):
if `predFlip p B F G₁ G₂` holds, then `(F, G₁, G₂)` has `flipUnifPMF` up to support relabeling. -/
theorem predFlip_sound {Ω αB αF α₁ α₂ : Type*} [Fintype Ω] [Fintype αB] [Fintype αF]
    [Fintype α₁] [Fintype α₂] {p : PMF Ω} {B : Ω → αB} (hBc : supportCardRV p B = 2)
    {F : Ω → αF} {G₁ : Ω → α₁} {G₂ : Ω → α₂} (h : predFlip p B F G₁ G₂) :
    IsFlipDist p F G₁ G₂ := by
  classical
  rcases h with ⟨U, Z₁, Z₂, _, _, _, hUk, hFk, hFG, hcmi, hZ1k, hi1, hU1, hZ2k, hi2, hU2⟩
  obtain ⟨hUu, hUc⟩ := predUnifK_sound hBc hUk
  obtain ⟨hFu, hFc⟩ := predUnifK_sound hBc hFk
  obtain ⟨hZ1u, hZ1c⟩ := predUnifK_sound hBc hZ1k
  obtain ⟨hZ2u, hZ2c⟩ := predUnifK_sound hBc hZ2k
  obtain ⟨gAll, hgAll⟩ := (condEntropyBits_eq_zero_iff_exists_fun p
    (fun ω ↦ (F ω, G₁ ω, G₂ ω)) U).1 hFG
  let fF : Fin (Fintype.card Ω) → αF := fun u ↦ (gAll u).1
  let f₁ : Fin (Fintype.card Ω) → α₁ := fun u ↦ (gAll u).2.1
  let f₂ : Fin (Fintype.card Ω) → α₂ := fun u ↦ (gAll u).2.2
  have hfF : ∀ ω ∈ p.support, F ω = fF (U ω) := fun ω hω ↦ congrArg Prod.fst (hgAll ω hω)
  have hf₁ : ∀ ω ∈ p.support, G₁ ω = f₁ (U ω) := fun ω hω ↦ congrArg (fun t ↦ t.2.1) (hgAll ω hω)
  have hf₂ : ∀ ω ∈ p.support, G₂ ω = f₂ (U ω) := fun ω hω ↦ congrArg (fun t ↦ t.2.2) (hgAll ω hω)
  have hG1U : condEntropyBits p G₁ U = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p G₁ U).2 ⟨f₁, hf₁⟩
  have hG2U : condEntropyBits p G₂ U = 0 :=
    (condEntropyBits_eq_zero_iff_exists_fun p G₂ U).2 ⟨f₂, hf₂⟩
  have hD1 := flip_coord_dichotomy hUu hUc hZ1u hZ1c hG1U hi1 hU1
  have hD2 := flip_coord_dichotomy hUu hUc hZ2u hZ2c hG2U hi2 hU2
  have hSUc : (rvSupp p U).card = 4 := (rvSupp_card p U).trans hUc
  have hSFc : (rvSupp p F).card = 2 := (rvSupp_card p F).trans hFc
  have hUmass : ∀ u ∈ rvSupp p U, (p.map U u).toReal = 1 / 4 := fun u hu ↦ by
    have := isUniformOnSupport_const_value hUu (mem_rvSupp.1 hu)
    rwa [hUc] at this
  have hFmass : ∀ f ∈ rvSupp p F, (p.map F f).toReal = 1 / 2 := fun f hf ↦ by
    have := isUniformOnSupport_const_value hFu (mem_rvSupp.1 hf)
    rwa [hFc] at this
  have hUF_card : ∀ f ∈ rvSupp p F,
      (rvFilter (rvSupp p U) fun u ↦ fF u = f).card = 2 := fun f hf ↦ by
    let Uf := rvFilter (rvSupp p U) (fun u ↦ fF u = f)
    have hsum := pmf_map_fiber_filter p U F fF hfF f
    have hreal := congrArg ENNReal.toReal hsum
    rw [hFmass f hf, ENNReal.toReal_sum (fun u _ ↦ (p.map U).apply_ne_top u)] at hreal
    have hterm : ∀ u ∈ Uf, (p.map U u).toReal = 1 / 4 := fun u hu ↦
      hUmass u (mem_rvFilter.1 hu).1
    change 1 / 2 = ∑ u ∈ Uf, (p.map U u).toReal at hreal
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at hreal
    have hcR : (Uf.card : ℝ) = 2 := by linarith [hreal]
    exact Nat.cast_injective (by simpa using hcR : (Uf.card : ℝ) = (2 : ℕ))
  have htriple : ∀ (g₁ : α₁) (g₂ : α₂) (f : αF),
      (∃ u₁ ∈ rvSupp p U, fF u₁ = f ∧ f₁ u₁ = g₁) →
      (∃ u₂ ∈ rvSupp p U, fF u₂ = f ∧ f₂ u₂ = g₂) →
      ∃ u₃ ∈ rvSupp p U, fF u₃ = f ∧ f₁ u₃ = g₁ ∧ f₂ u₃ = g₂ := by
    intro g₁ g₂ f ⟨u₁, hu₁, hf1, hg1⟩ ⟨u₂, hu₂, hf2, hg2⟩
    have hu1_nz : p.map U u₁ ≠ 0 := mem_rvSupp.1 hu₁
    have hu2_nz : p.map U u₂ ≠ 0 := mem_rvSupp.1 hu₂
    obtain ⟨ω₁, hω₁, rfl⟩ := (PMF.mem_support_map_iff U p u₁).1
      (((p.map U).mem_support_iff u₁).2 hu1_nz)
    obtain ⟨ω₂, hω₂, rfl⟩ := (PMF.mem_support_map_iff U p u₂).1
      (((p.map U).mem_support_iff u₂).2 hu2_nz)
    have h1F : p.map (fun ω ↦ (G₁ ω, F ω)) (g₁, f) ≠ 0 := by
      rw [← hg1, ← hf1, ← hf₁ ω₁ hω₁, ← hfF ω₁ hω₁]
      exact ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2 ⟨ω₁, hω₁, rfl⟩)
    have h2F : p.map (fun ω ↦ (G₂ ω, F ω)) (g₂, f) ≠ 0 := by
      rw [← hg2, ← hf2, ← hf₂ ω₂ hω₂, ← hfF ω₂ hω₂]
      exact ((p.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ p _).2 ⟨ω₂, hω₂, rfl⟩)
    have hceq := (condMutualInfoBits_eq_zero_iff p G₁ G₂ F).1 hcmi g₁ g₂ f
    have h12F : p.map (fun ω ↦ (G₁ ω, G₂ ω, F ω)) (g₁, g₂, f) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hceq
      exact mul_ne_zero h1F h2F hceq.symm
    obtain ⟨ω₃, hω₃, hω₃eq⟩ := (PMF.mem_support_map_iff _ p _).1
      (((p.map _).mem_support_iff _).2 h12F)
    obtain ⟨hg1', h23⟩ := Prod.mk.inj hω₃eq
    obtain ⟨hg2', hf'⟩ := Prod.mk.inj h23
    refine ⟨U ω₃, mem_rvSupp.2
      (((p.map U).mem_support_iff _).1 ((PMF.mem_support_map_iff U p _).2 ⟨ω₃, hω₃, rfl⟩)),
      ?_, ?_, ?_⟩
    · rw [← hfF ω₃ hω₃, hf']
    · rw [← hf₁ ω₃ hω₃, hg1']
    · rw [← hf₂ ω₃ hω₃, hg2']
  rcases hD1 with ⟨hD1_4, _⟩ | ⟨g₁₀, g₁₁, hg1_ne, hSG1_eq, hg10_m, hg11_m⟩
  · exact absurd (flip_not_card4 hUc hFc hUmass hUF_card hfF hf₁ hf₂ htriple hD1_4
      (hD2.imp (fun h ↦ h.1) (fun h ↦ h))) False.elim
  rcases hD2 with ⟨hD2_4, _⟩ | ⟨g₂₀, g₂₁, hg2_ne, hSG2_eq, hg20_m, hg21_m⟩
  · have htriple' : ∀ (g₂ : α₂) (g₁ : α₁) (f : αF),
        (∃ u₁ ∈ rvSupp p U, fF u₁ = f ∧ f₂ u₁ = g₂) →
        (∃ u₂ ∈ rvSupp p U, fF u₂ = f ∧ f₁ u₂ = g₁) →
        ∃ u₃ ∈ rvSupp p U, fF u₃ = f ∧ f₂ u₃ = g₂ ∧ f₁ u₃ = g₁ := fun g₂ g₁ f ha hb ↦ by
      obtain ⟨u₃, hu₃, hf3, h1, h2⟩ := htriple g₁ g₂ f hb ha
      exact ⟨u₃, hu₃, hf3, h2, h1⟩
    exact absurd (flip_not_card4 hUc hFc hUmass hUF_card hfF hf₂ hf₁ htriple' hD2_4
      (Or.inr ⟨g₁₀, g₁₁, hg1_ne, hSG1_eq, hg10_m, hg11_m⟩)) False.elim
  obtain ⟨u₁, ⟨hu₁_SU, hf1_u1⟩, hu1_uniq⟩ := flip_uniq_of_quarter hUmass hf₁ hg11_m
  obtain ⟨u₂, ⟨hu₂_SU, hf2_u2⟩, hu2_uniq⟩ := flip_uniq_of_quarter hUmass hf₂ hg21_m
  have hmem_SG1 : ∀ u ∈ rvSupp p U, f₁ u = g₁₀ ∨ f₁ u = g₁₁ := fun u hu ↦ by
    obtain ⟨ω, hω, rfl⟩ := (PMF.mem_support_map_iff U p u).1
      (((p.map U).mem_support_iff u).2 (mem_rvSupp.1 hu))
    have hm : G₁ ω ∈ rvSupp p G₁ := mem_rvSupp.2
      (((p.map G₁).mem_support_iff _).1 ((PMF.mem_support_map_iff G₁ p _).2 ⟨ω, hω, rfl⟩))
    rw [hSG1_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rwa [← hf₁ ω hω]
  have hmem_SG2 : ∀ u ∈ rvSupp p U, f₂ u = g₂₀ ∨ f₂ u = g₂₁ := fun u hu ↦ by
    obtain ⟨ω, hω, rfl⟩ := (PMF.mem_support_map_iff U p u).1
      (((p.map U).mem_support_iff u).2 (mem_rvSupp.1 hu))
    have hm : G₂ ω ∈ rvSupp p G₂ := mem_rvSupp.2
      (((p.map G₂).mem_support_iff _).1 ((PMF.mem_support_map_iff G₂ p _).2 ⟨ω, hω, rfl⟩))
    rw [hSG2_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rwa [← hf₂ ω hω]
  have hf1_eq_other : ∀ u ∈ rvSupp p U, u ≠ u₁ → f₁ u = g₁₀ := fun u hu hne ↦
    (hmem_SG1 u hu).resolve_right fun h ↦ hne (hu1_uniq u ⟨hu, h⟩)
  have hf2_eq_other : ∀ u ∈ rvSupp p U, u ≠ u₂ → f₂ u = g₂₀ := fun u hu hne ↦
    (hmem_SG2 u hu).resolve_right fun h ↦ hne (hu2_uniq u ⟨hu, h⟩)
  have hfF_mem : ∀ u ∈ rvSupp p U, fF u ∈ rvSupp p F := fun u hu ↦ by
    obtain ⟨ω, hω, rfl⟩ := (PMF.mem_support_map_iff U p u).1
      (((p.map U).mem_support_iff u).2 (mem_rvSupp.1 hu))
    refine mem_rvSupp.2 ?_
    rw [← hfF ω hω]
    exact ((p.map F).mem_support_iff _).1 ((PMF.mem_support_map_iff F p _).2 ⟨ω, hω, rfl⟩)
  have hFne : fF u₁ ≠ fF u₂ := by
    intro heq
    let fStar := fF u₁
    have hfstar : fStar ∈ rvSupp p F := hfF_mem u₁ hu₁_SU
    let Uf := rvFilter (rvSupp p U) (fun u ↦ fF u = fStar)
    have hUfc : Uf.card = 2 := hUF_card fStar hfstar
    by_cases hequ : u₁ = u₂
    · obtain ⟨u', hu', hne'⟩ := exists_other_in_finset Uf (by omega : 1 < Uf.card) u₁
      have hu'_mem := mem_rvFilter.1 hu'
      have h2u' : f₂ u' = g₂₀ := hf2_eq_other u' hu'_mem.1 (hequ ▸ hne')
      obtain ⟨w, hw, hwF, hw1, hw2⟩ := htriple g₁₁ g₂₀ fStar
        ⟨u₁, hu₁_SU, rfl, hf1_u1⟩ ⟨u', hu'_mem.1, hu'_mem.2, h2u'⟩
      have hw_u1 : w = u₁ := hu1_uniq w ⟨hw, hw1⟩
      rw [hw_u1, hequ, hf2_u2] at hw2
      exact hg2_ne hw2.symm
    · obtain ⟨w, hw, hwF, hw1, hw2⟩ := htriple g₁₁ g₂₁ fStar
        ⟨u₁, hu₁_SU, rfl, hf1_u1⟩ ⟨u₂, hu₂_SU, heq.symm, hf2_u2⟩
      have hw_u1 : w = u₁ := hu1_uniq w ⟨hw, hw1⟩
      have hw_u2 : w = u₂ := hu2_uniq w ⟨hw, hw2⟩
      exact hequ (hw_u1.symm.trans hw_u2)
  let f₀ := fF u₁
  let f₁Star := fF u₂
  have hSF_eq : rvSupp p F = {f₀, f₁Star} := Finset.eq_of_subset_of_card_le
    (fun f hf ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · exact hfF_mem u₁ hu₁_SU
      · exact hfF_mem u₂ hu₂_SU)
    (by rw [Finset.card_pair hFne, hSFc]) |>.symm
  let U0 := rvFilter (rvSupp p U) (fun u ↦ fF u = f₀)
  let U1 := rvFilter (rvSupp p U) (fun u ↦ fF u = f₁Star)
  have hU0c : U0.card = 2 := hUF_card f₀ (hfF_mem u₁ hu₁_SU)
  have hU1c : U1.card = 2 := hUF_card f₁Star (hfF_mem u₂ hu₂_SU)
  obtain ⟨u₀', hu₀'_mem, hu₀'_ne⟩ := exists_other_in_finset U0 (by omega : 1 < U0.card) u₁
  obtain ⟨u₁', hu₁'_mem, hu₁'_ne⟩ := exists_other_in_finset U1 (by omega : 1 < U1.card) u₂
  have hu0' := mem_rvFilter.1 hu₀'_mem
  have hu1' := mem_rvFilter.1 hu₁'_mem
  have hu1_ne_u2 : u₁ ≠ u₂ := fun h ↦ hFne (congrArg fF h)
  have hu0'_ne_u2 : u₀' ≠ u₂ := fun h ↦ hFne (hu0'.2.symm.trans (congrArg fF h))
  have hu1'_ne_u1 : u₁' ≠ u₁ := fun h ↦ hFne ((congrArg fF h).symm.trans hu1'.2)
  let φF : αF → Fin 2 := fun x ↦ if x = f₀ then 0 else 1
  let φ₁ : α₁ → Fin 2 := fun y ↦ if y = g₁₀ then 0 else 1
  let φ₂ : α₂ → Fin 2 := fun z ↦ if z = g₂₀ then 0 else 1
  have hSU_eq : rvSupp p U = {u₀', u₁, u₁', u₂} := by
    have hdisj : ({u₀', u₁, u₁', u₂} : Finset _).card = 4 := by
      have hn01' : u₀' ≠ u₁' :=
        fun h ↦ hFne (hu0'.2.symm.trans (congrArg fF h |>.trans hu1'.2))
      rw [Finset.card_insert_of_notMem (by simp [hu₀'_ne, hn01', hu0'_ne_u2]),
        Finset.card_insert_of_notMem (by simp [hu1'_ne_u1.symm, hu1_ne_u2]),
        Finset.card_pair hu₁'_ne]
    refine (Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) (by rw [hSUc, hdisj])).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hu0'.1
    · exact hu₁_SU
    · exact hu1'.1
    · exact hu₂_SU
  have hmap_val : ∀ u ∈ rvSupp p U,
      (φF (fF u), φ₁ (f₁ u), φ₂ (f₂ u)) =
        if u = u₀' then flipElem 0
        else if u = u₁ then flipElem 1
        else if u = u₁' then flipElem 2
        else flipElem 3 := fun u hu ↦ by
    rw [hSU_eq] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h_eq | h_eq | h_eq | h_eq <;> rw [h_eq]
    · rw [hu0'.2, hf1_eq_other u₀' hu0'.1 hu₀'_ne, hf2_eq_other u₀' hu0'.1 hu0'_ne_u2]
      simp [φF, φ₁, φ₂, flipElem]
    · have hf_val : fF u₁ = f₀ := rfl
      rw [hf_val, hf1_u1, hf2_eq_other u₁ hu₁_SU hu1_ne_u2]
      simp [φF, φ₁, φ₂, flipElem, hu₀'_ne.symm, hg1_ne.symm]
    · have hn0 : u₁' ≠ u₀' :=
        fun h ↦ hFne (hu0'.2.symm.trans (congrArg fF h.symm |>.trans hu1'.2))
      have hF01 : f₁Star ≠ f₀ := hFne.symm
      rw [hu1'.2, hf1_eq_other u₁' hu1'.1 hu1'_ne_u1, hf2_eq_other u₁' hu1'.1 hu₁'_ne]
      simp [φF, φ₁, φ₂, flipElem, hF01, hn0, hu1'_ne_u1]
    · have hf_val : fF u₂ = f₁Star := rfl
      have hF01 : f₁Star ≠ f₀ := hFne.symm
      rw [hf_val, hf1_eq_other u₂ hu₂_SU hu1_ne_u2.symm, hf2_u2]
      simp [φF, φ₁, φ₂, flipElem, hF01, hg2_ne.symm,
        hu0'_ne_u2.symm, hu1_ne_u2.symm, hu₁'_ne.symm]
  let gU : Fin (Fintype.card Ω) → Fin 2 × Fin 2 × Fin 2 := fun u ↦
    (φF (fF u), φ₁ (f₁ u), φ₂ (f₂ u))
  have hgU : ∀ ω ∈ p.support, (φF (F ω), φ₁ (G₁ ω), φ₂ (G₂ ω)) = gU (U ω) := fun ω hω ↦ by
    dsimp only [gU]; rw [hfF ω hω, hf₁ ω hω, hf₂ ω hω]
  refine ⟨φF, φ₁, φ₂, ?_, ?_, ?_, ?_⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx1' : x₁ ∈ rvSupp p F := mem_rvSupp_support.2 hx₁
    have hx2' : x₂ ∈ rvSupp p F := mem_rvSupp_support.2 hx₂
    rw [hSF_eq] at hx1' hx2'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1' hx2'
    rcases hx1' with rfl | rfl <;> rcases hx2' with rfl | rfl
    · rfl
    · exfalso; dsimp only [φF] at heq
      rw [ite_eq_left rfl, ite_eq_right hFne.symm] at heq; cases heq
    · exfalso; dsimp only [φF] at heq
      rw [ite_eq_right hFne.symm, ite_eq_left rfl] at heq; cases heq
    · rfl
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx1' : x₁ ∈ rvSupp p G₁ := mem_rvSupp_support.2 hx₁
    have hx2' : x₂ ∈ rvSupp p G₁ := mem_rvSupp_support.2 hx₂
    rw [hSG1_eq] at hx1' hx2'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1' hx2'
    rcases hx1' with rfl | rfl <;> rcases hx2' with rfl | rfl
    · rfl
    · exfalso; dsimp only [φ₁] at heq
      rw [ite_eq_left rfl, ite_eq_right hg1_ne.symm] at heq; cases heq
    · exfalso; dsimp only [φ₁] at heq
      rw [ite_eq_right hg1_ne.symm, ite_eq_left rfl] at heq; cases heq
    · rfl
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx1' : x₁ ∈ rvSupp p G₂ := mem_rvSupp_support.2 hx₁
    have hx2' : x₂ ∈ rvSupp p G₂ := mem_rvSupp_support.2 hx₂
    rw [hSG2_eq] at hx1' hx2'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1' hx2'
    rcases hx1' with rfl | rfl <;> rcases hx2' with rfl | rfl
    · rfl
    · exfalso; dsimp only [φ₂] at heq
      rw [ite_eq_left rfl, ite_eq_right hg2_ne.symm] at heq; cases heq
    · exfalso; dsimp only [φ₂] at heq
      rw [ite_eq_right hg2_ne.symm, ite_eq_left rfl] at heq; cases heq
    · rfl
  · ext t
    rw [pmf_map_fiber_filter p U _ gU hgU t, flipUnifPMF_apply]
    have hU_enn : ∀ u ∈ rvSupp p U, p.map U u = (4 : ℝ≥0∞)⁻¹ := fun u hu ↦ by
      refine (ENNReal.toReal_eq_toReal_iff' ((p.map U).apply_ne_top u)
        (ENNReal.inv_ne_top.2 (by simp))).1 ?_
      rw [hUmass u hu]; norm_num
    by_cases ht : ∃ i : Fin 4, flipElem i = t
    · rw [ite_eq_left ht]
      obtain ⟨i, rfl⟩ := ht
      have heq_set : rvFilter (rvSupp p U) (fun u ↦ gU u = flipElem i) =
          {match i with | 0 => u₀' | 1 => u₁ | 2 => u₁' | 3 => u₂} := by
        ext u
        rw [mem_rvFilter, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, hgu⟩
          have hmv := hmap_val u hu
          change gU u = _ at hmv
          rw [hgu] at hmv
          rw [hSU_eq] at hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with h_eq | h_eq | h_eq | h_eq <;> rw [h_eq] at hmv ⊢
          · have h0 : flipElem i = flipElem 0 := hmv.trans (ite_eq_left rfl)
            have hi := flipElem_injective h0
            fin_cases i <;> simp at hi ⊢
          · have h0 : flipElem i = flipElem 1 :=
              hmv.trans (by rw [ite_eq_right hu₀'_ne.symm, ite_eq_left rfl])
            have hi := flipElem_injective h0
            fin_cases i <;> simp at hi ⊢
          · have hn0 : u₁' ≠ u₀' :=
              fun h ↦ hFne (hu0'.2.symm.trans (congrArg fF h.symm |>.trans hu1'.2))
            have h0 : flipElem i = flipElem 2 :=
              hmv.trans (by rw [ite_eq_right hn0, ite_eq_right hu1'_ne_u1, ite_eq_left rfl])
            have hi := flipElem_injective h0
            fin_cases i <;> simp at hi ⊢
          · have h0 : flipElem i = flipElem 3 :=
              hmv.trans (by rw [ite_eq_right hu0'_ne_u2.symm, ite_eq_right hu1_ne_u2.symm,
                ite_eq_right hu₁'_ne.symm])
            have hi := flipElem_injective h0
            fin_cases i <;> simp at hi ⊢
        · intro heq; subst heq
          fin_cases i
          · refine ⟨hu0'.1, ?_⟩; exact (hmap_val u₀' hu0'.1).trans (by simp)
          · refine ⟨hu₁_SU, ?_⟩; exact (hmap_val u₁ hu₁_SU).trans (by simp [hu₀'_ne.symm])
          · refine ⟨hu1'.1, ?_⟩
            have hn0 : u₁' ≠ u₀' :=
              fun h ↦ hFne (hu0'.2.symm.trans (congrArg fF h.symm |>.trans hu1'.2))
            exact (hmap_val u₁' hu1'.1).trans (by simp [hn0, hu1'_ne_u1])
          · refine ⟨hu₂_SU, ?_⟩
            exact (hmap_val u₂ hu₂_SU).trans
              (by simp [hu0'_ne_u2.symm, hu1_ne_u2.symm, hu₁'_ne.symm])
      rw [heq_set, Finset.sum_singleton]
      fin_cases i <;> exact hU_enn _
        (by first | exact hu0'.1 | exact hu₁_SU | exact hu1'.1 | exact hu₂_SU)
    · rw [ite_eq_right ht]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      exfalso
      have hfm := mem_rvFilter.1 hu
      have hm := hmap_val u hfm.1
      change gU u = _ at hm
      rw [hfm.2] at hm
      split_ifs at hm <;> exact ht ⟨_, hm.symm⟩

end PredFlip

end Papers.arxiv_2408_02550
