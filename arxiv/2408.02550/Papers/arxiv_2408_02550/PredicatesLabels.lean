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

public import Papers.arxiv_2408_02550.PredicatesFlip

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Switch Predicate ($\mathrm{Sw}$), Masked Projections, and Soundness

Formalization of masked random-variable projections (`maskRV`, `satIndicator`), the fiberwise
binary conditional entropy formula, and the bit-switch predicate $\mathrm{Sw}(W^k, V^k,
\bar{V}^k, F)$ together with its soundness lemma from Section 4.3 of
Michał Makowski's paper *On the Complexity of the Conditional Independence Implication Problem With
Bounded Cardinalities* (`arXiv:2408.02550v1`).

## Main declarations

- **Masked projections & binary entropy calculus**: `maskRV`, `maskRV_def`, `maskRV_apply`,
  `maskZero`, `maskZero_def`, `satIndicator`, `satIndicator_def`,
  `condEntropyBits_finTwo_eq_sum`.
- **Switch predicate (`Section 4.3`)**: `predSw`, `predSw_def`, `predSw_comp_map`,
  `predSw_comp_inj`, `predSw_sound`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.3 (`\label{section:labels}`,
  lines 675–694): $\mathrm{Sw}(W^k, V^k, \bar{V}^k, F)$ and the normal-form lemma
  $V_i = (1 - W_i)F$, $\bar{V}_i = W_i F$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02550

open scoped BigOperators ENNReal NNReal
open InformationTheory

/-! ### Section 1: Masked Coordinate Projections and Fiberwise Binary Conditional Entropy -/

section MaskAndEntropy

/-- Masked coordinate projection $V_S$ of a `k`-tuple of random variables `V : Ω → Fin k → α` on
an index subset `S : Finset (Fin k)`. Coordinates outside `S` map to `none`. -/
def maskRV {Ω α : Type*} {k : ℕ} (V : Ω → Fin k → α) (S : Finset (Fin k)) :
    Ω → Fin k → Option α :=
  fun ω i ↦ if i ∈ S then some (V ω i) else none

/-- Definitional unfolding of `maskRV`. -/
lemma maskRV_def {Ω α : Type*} {k : ℕ} (V : Ω → Fin k → α) (S : Finset (Fin k)) :
    maskRV V S = fun ω i ↦ if i ∈ S then some (V ω i) else none := by
  unfold maskRV; rfl

/-- Pointwise evaluation of `maskRV`. -/
@[simp] lemma maskRV_apply {Ω α : Type*} {k : ℕ} (V : Ω → Fin k → α) (S : Finset (Fin k))
    (ω : Ω) (i : Fin k) :
    maskRV V S ω i = if i ∈ S then some (V ω i) else none := by
  rw [maskRV_def]

/-- All-zero masked pattern $\vec{0}_S$ on subset `S : Finset (Fin k)`. -/
def maskZero {α : Type*} [Zero α] {k : ℕ} (S : Finset (Fin k)) : Fin k → Option α :=
  fun i ↦ if i ∈ S then some 0 else none

/-- Definitional unfolding of `maskZero`. -/
lemma maskZero_def {α : Type*} [Zero α] {k : ℕ} (S : Finset (Fin k)) :
    maskZero (α := α) S = fun i ↦ if i ∈ S then some 0 else none := by
  unfold maskZero; rfl

/-- Boolean indicator $\mathrm{sat}(w, S, \bar{S}) = (\prod_{i \in S} w_i)
(\prod_{i \in \bar{S}} (1 - w_i))$ (`Section 4.3`, lines 703–707). -/
def satIndicator {k : ℕ} (w : Fin k → Fin 2) (S Sbar : Finset (Fin k)) : Bool :=
  decide ((∀ i ∈ S, w i = 1) ∧ (∀ i ∈ Sbar, w i = 0))

/-- Definitional unfolding of `satIndicator`. -/
lemma satIndicator_def {k : ℕ} (w : Fin k → Fin 2) (S Sbar : Finset (Fin k)) :
    satIndicator w S Sbar = decide ((∀ i ∈ S, w i = 1) ∧ (∀ i ∈ Sbar, w i = 0)) := by
  unfold satIndicator; rfl

/-- Characterization of `satIndicator w S Sbar = true`. -/
@[simp] lemma satIndicator_eq_true_iff {k : ℕ} (w : Fin k → Fin 2) (S Sbar : Finset (Fin k)) :
    satIndicator w S Sbar = true ↔ (∀ i ∈ S, w i = 1) ∧ (∀ i ∈ Sbar, w i = 0) := by
  rw [satIndicator_def, decide_eq_true_eq]

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma log_two_pos_lbl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private lemma negMulLog_two_halves (r : ℝ) (hr : 0 ≤ r) :
    Real.negMulLog (r / 2) + Real.negMulLog (r / 2) = Real.negMulLog r + r * Real.log 2 := by
  by_cases hr0 : r = 0
  · subst hr0; simp [Real.negMulLog]
  · have hpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hlog : Real.log (r / 2) = Real.log r - Real.log 2 :=
      Real.log_div hpos.ne' (by norm_num)
    simp only [Real.negMulLog, hlog]
    ring

/-- Fiberwise conditional entropy of a binary variable `F : Ω → Fin 2` given `Y : Ω → β` when
each fiber `Y = y` is either deterministic (`¬ P y`) or fair `Bern(1/2)` (`P y`). -/
theorem condEntropyBits_finTwo_eq_sum {Ω β : Type*} [Fintype β]
    (p : PMF Ω) (F : Ω → Fin 2) (Y : Ω → β) (P : β → Prop) [DecidablePred P]
    (hDet : ∀ y, ¬ P y → ∃ x₀ : Fin 2,
      p.map (fun ω ↦ (F ω, Y ω)) (x₀, y) = p.map Y y ∧
      ∀ x, x ≠ x₀ → p.map (fun ω ↦ (F ω, Y ω)) (x, y) = 0)
    (hFair : ∀ y, P y →
      p.map (fun ω ↦ (F ω, Y ω)) (0, y) = (2 : ℝ≥0∞)⁻¹ * p.map Y y ∧
      p.map (fun ω ↦ (F ω, Y ω)) (1, y) = (2 : ℝ≥0∞)⁻¹ * p.map Y y) :
    condEntropyBits p F Y = ∑ y ∈ Finset.univ.filter P, (p.map Y y).toReal := by
  rw [condEntropyBits_def, entropyBits_def, entropyBits_def, pmfShannonEntropyReal_def,
    pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  have hfib : ∀ y : β,
      (∑ x : Fin 2, Real.negMulLog (p.map (fun ω ↦ (F ω, Y ω)) (x, y)).toReal) -
        Real.negMulLog (p.map Y y).toReal =
      if P y then (p.map Y y).toReal * Real.log 2 else 0 := fun y ↦ by
    by_cases hy : P y
    · rw [ite_eq_left hy, Fin.sum_univ_two]
      obtain ⟨h0, h1⟩ := hFair y hy
      have hr0 : (p.map (fun ω ↦ (F ω, Y ω)) (0, y)).toReal = (p.map Y y).toReal / 2 := by
        rw [h0, ENNReal.toReal_mul, show ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ by simp,
          mul_comm, div_eq_mul_inv]
      have hr1 : (p.map (fun ω ↦ (F ω, Y ω)) (1, y)).toReal = (p.map Y y).toReal / 2 := by
        rw [h1, ENNReal.toReal_mul, show ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ by simp,
          mul_comm, div_eq_mul_inv]
      change Real.negMulLog (p.map (fun ω ↦ (F ω, Y ω)) (0, y)).toReal +
          Real.negMulLog (p.map (fun ω ↦ (F ω, Y ω)) (1, y)).toReal -
          Real.negMulLog (p.map Y y).toReal = _
      rw [hr0, hr1, negMulLog_two_halves _ ENNReal.toReal_nonneg]
      ring
    · rw [ite_eq_right hy]
      obtain ⟨x₀, hx0, hoth⟩ := hDet y hy
      have hsum : (∑ x : Fin 2, Real.negMulLog (p.map (fun ω ↦ (F ω, Y ω)) (x, y)).toReal) =
          Real.negMulLog (p.map Y y).toReal := by
        rw [Finset.sum_eq_single x₀]
        · rw [hx0]
        · intro x _ hne; simp [hoth x hne]
        · intro hmem; exact absurd (Finset.mem_univ x₀) hmem
      linarith
  have hsum : (∑ y : β, ∑ x : Fin 2,
        Real.negMulLog (p.map (fun ω ↦ (F ω, Y ω)) (x, y)).toReal) -
      ∑ y : β, Real.negMulLog (p.map Y y).toReal =
      ∑ y ∈ Finset.univ.filter P, (p.map Y y).toReal * Real.log 2 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hfib]
    rw [Finset.sum_filter]
  rw [← sub_div, Finset.sum_comm, hsum, ← Finset.sum_mul,
    mul_div_cancel_right₀ _ log_two_pos_lbl.ne']

end MaskAndEntropy

/-! ### Section 2: Switch Predicate `predSw` and Soundness (`Section 4.3`) -/

section PredSwSection

/-- The bit-switch predicate $\mathrm{Sw}(W^k, V^k, \bar{V}^k, F)$ (`Section 4.3`, lines 679–681),
parameterized by the Bernoulli(1/2) reference variable `B`. -/
def predSw {Ω β αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p : PMF Ω) (B : Ω → β) (W : Ω → Fin k → αW)
    (V : Ω → Fin k → αV) (Vb : Ω → Fin k → αVb) (F : Ω → αF) : Prop :=
  ∃ G : Ω → Fin (Fintype.card Ω),
    supportCardRV p G ≤ 2 ∧
    mutualInfoBits p W (fun ω ↦ (F ω, G ω)) = 0 ∧
    ∀ i : Fin k,
      predUnifK p B 2 unifRat2 unifRat3 (fun ω ↦ W ω i) ∧
      condEntropyBits p (fun ω ↦ (V ω i, Vb ω i)) (fun ω ↦ (W ω i, F ω)) = 0 ∧
      condMutualInfoBits p (fun ω ↦ V ω i) (fun ω ↦ Vb ω i) (fun ω ↦ W ω i) = 0 ∧
      predFlip p B F G (fun ω ↦ V ω i) ∧
      predFlip p B F G (fun ω ↦ Vb ω i)

/-- Definitional unfolding of `predSw`. -/
lemma predSw_def {Ω β αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    (p : PMF Ω) (B : Ω → β) (W : Ω → Fin k → αW)
    (V : Ω → Fin k → αV) (Vb : Ω → Fin k → αVb) (F : Ω → αF) :
    predSw p B W V Vb F =
      (∃ G : Ω → Fin (Fintype.card Ω),
        supportCardRV p G ≤ 2 ∧
        mutualInfoBits p W (fun ω ↦ (F ω, G ω)) = 0 ∧
        ∀ i : Fin k,
          predUnifK p B 2 unifRat2 unifRat3 (fun ω ↦ W ω i) ∧
          condEntropyBits p (fun ω ↦ (V ω i, Vb ω i)) (fun ω ↦ (W ω i, F ω)) = 0 ∧
          condMutualInfoBits p (fun ω ↦ V ω i) (fun ω ↦ Vb ω i) (fun ω ↦ W ω i) = 0 ∧
          predFlip p B F G (fun ω ↦ V ω i) ∧
          predFlip p B F G (fun ω ↦ Vb ω i)) := by
  unfold predSw; rfl

/-- Measure-preserving pullback invariance of `predSw`. -/
theorem predSw_comp_map {Ω Ω' β αW αV αVb αF : Type*} [Fintype Ω] [Fintype Ω']
    [Fintype β] [Fintype αW] [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ}
    {p : PMF Ω} {p' : PMF Ω'} {π : Ω' → Ω} (hπ : p'.map π = p)
    (hle : Fintype.card Ω ≤ Fintype.card Ω')
    {B : Ω → β} {W : Ω → Fin k → αW} {V : Ω → Fin k → αV} {Vb : Ω → Fin k → αVb}
    {F : Ω → αF} (h : predSw p B W V Vb F) :
    predSw p' (B ∘ π) (W ∘ π) (V ∘ π) (Vb ∘ π) (F ∘ π) := by
  rw [predSw_def] at h ⊢
  rcases h with ⟨G, hGc, hMI, hi⟩
  let e := Fin.castLE hle
  have he : Function.Injective e := Fin.castLE_injective hle
  refine ⟨e ∘ G ∘ π, ?_, ?_, fun i ↦ ?_⟩
  · simpa [supportCardRV_comp_inj_map p' _ he, supportCardRV_comp_map hπ] using hGc
  · rw [mutualInfoBits_def, show (fun ω' ↦ ((F ∘ π) ω', (e ∘ G ∘ π) ω')) =
        (Prod.map id e) ∘ ((fun ω ↦ (F ω, G ω)) ∘ π) from rfl,
      condMutualInfoBits_comp_inj_right p' (W ∘ π) _ _ (Function.injective_id.prodMap he),
      ← mutualInfoBits_def]
    exact (mutualInfoBits_comp_map_eq_zero hπ W (fun ω ↦ (F ω, G ω))).2 hMI
  · obtain ⟨hWi, hce, hcmi, hfl, hflb⟩ := hi i
    refine ⟨predUnifK_comp_map hπ hle hWi, ?_, ?_,
      predFlip_comp_inj (predFlip_comp_map hπ hle hfl)
        Function.injective_id Function.injective_id he Function.injective_id,
      predFlip_comp_inj (predFlip_comp_map hπ hle hflb)
        Function.injective_id Function.injective_id he Function.injective_id⟩
    · exact (condEntropyBits_comp_map_eq_zero hπ
        (fun ω ↦ (V ω i, Vb ω i)) (fun ω ↦ (W ω i, F ω))).2 hce
    · exact (condMutualInfoBits_comp_map_eq_zero hπ
        (fun ω ↦ V ω i) (fun ω ↦ Vb ω i) (fun ω ↦ W ω i)).2 hcmi

/-- Coordinatewise injective post-composition invariance of `predSw`. -/
theorem predSw_comp_inj {Ω β β' αW αW' αV αV' αVb αVb' αF αF' : Type*}
    [Fintype Ω] [Fintype β] [Fintype β'] [Fintype αW] [Fintype αW']
    [Fintype αV] [Fintype αV'] [Fintype αVb] [Fintype αVb'] [Fintype αF] [Fintype αF']
    {k : ℕ} {p : PMF Ω} {B : Ω → β} {W : Ω → Fin k → αW}
    {V : Ω → Fin k → αV} {Vb : Ω → Fin k → αVb} {F : Ω → αF}
    (h : predSw p B W V Vb F)
    {fB : β → β'} {fW : αW → αW'} {fV : αV → αV'} {fVb : αVb → αVb'} {fF : αF → αF'}
    (hfB : Function.Injective fB) (hfW : Function.Injective fW)
    (hfV : Function.Injective fV) (hfVb : Function.Injective fVb)
    (hfF : Function.Injective fF) :
    predSw p (fB ∘ B) (fun ω i ↦ fW (W ω i)) (fun ω i ↦ fV (V ω i))
      (fun ω i ↦ fVb (Vb ω i)) (fF ∘ F) := by
  rw [predSw_def] at h ⊢
  rcases h with ⟨G, hGc, hMI, hi⟩
  refine ⟨G, hGc, ?_, fun i ↦ ?_⟩
  · have hinjW : Function.Injective (fun (w : Fin k → αW) i ↦ fW (w i)) :=
      fun _ _ h ↦ funext fun i ↦ hfW (congrFun h i)
    rw [mutualInfoBits_def,
      show (fun ω i ↦ fW (W ω i)) = (fun w i ↦ fW (w i)) ∘ W from rfl,
      condMutualInfoBits_comp_inj_left p W _ _ hinjW,
      show (fun ω ↦ ((fF ∘ F) ω, G ω)) = Prod.map fF id ∘ fun ω ↦ (F ω, G ω) from rfl,
      condMutualInfoBits_comp_inj_right p W (fun ω ↦ (F ω, G ω)) _
        (hfF.prodMap Function.injective_id), ← mutualInfoBits_def]
    exact hMI
  · obtain ⟨hWi, hce, hcmi, hfl, hflb⟩ := hi i
    refine ⟨predUnifK_comp_inj hWi hfB hfW, ?_, ?_,
      predFlip_comp_inj hfl hfB hfF Function.injective_id hfV,
      predFlip_comp_inj hflb hfB hfF Function.injective_id hfVb⟩
    · rw [show (fun ω ↦ (fV (V ω i), fVb (Vb ω i))) =
          Prod.map fV fVb ∘ fun ω ↦ (V ω i, Vb ω i) from rfl,
        condEntropyBits_comp_inj_left p (fun ω ↦ (V ω i, Vb ω i)) _ (hfV.prodMap hfVb),
        show (fun ω ↦ (fW (W ω i), (fF ∘ F) ω)) =
          Prod.map fW fF ∘ fun ω ↦ (W ω i, F ω) from rfl,
        condEntropyBits_comp_inj_right p (fun ω ↦ (V ω i, Vb ω i))
          (fun ω ↦ (W ω i, F ω)) (hfW.prodMap hfF)]
      exact hce
    · rw [show (fun ω ↦ fV (V ω i)) = fV ∘ fun ω ↦ V ω i from rfl,
        show (fun ω ↦ fVb (Vb ω i)) = fVb ∘ fun ω ↦ Vb ω i from rfl,
        show (fun ω ↦ fW (W ω i)) = fW ∘ fun ω ↦ W ω i from rfl,
        condMutualInfoBits_comp_inj_left p (fun ω ↦ V ω i) _ _ hfV,
        condMutualInfoBits_comp_inj_right p (fun ω ↦ V ω i) (fun ω ↦ Vb ω i) _ hfVb,
        condMutualInfoBits_comp_inj_cond p (fun ω ↦ V ω i) (fun ω ↦ Vb ω i)
          (fun ω ↦ W ω i) hfW]
      exact hcmi

private lemma support_map_of_mem {Ω α : Type*} {p : PMF Ω} (X : Ω → α) {ω : Ω}
    (hω : ω ∈ p.support) : X ω ∈ (p.map X).support :=
  (PMF.mem_support_map_iff X p (X ω)).2 ⟨ω, hω, rfl⟩

private lemma condEntropyBits_eq_zero_of_support_inj {Ω α α' : Type*} [Fintype α]
    [Fintype α'] {p : PMF Ω} {X : Ω → α} (f : α → α')
    (hf : ∀ x₁ ∈ (p.map X).support, ∀ x₂ ∈ (p.map X).support, f x₁ = f x₂ → x₁ = x₂) :
    condEntropyBits p X (f ∘ X) = 0 := by
  classical
  obtain ⟨ω₀, _⟩ := p.support_nonempty
  let g : α' → α := fun y ↦
    if h : ∃ x ∈ (p.map X).support, f x = y then Classical.choose h else X ω₀
  refine (condEntropyBits_eq_zero_iff_exists_fun p X (f ∘ X)).2 ⟨g, fun ω hω ↦ ?_⟩
  have hm : X ω ∈ (p.map X).support := support_map_of_mem X hω
  have hex : ∃ x ∈ (p.map X).support, f x = f (X ω) := ⟨X ω, hm, rfl⟩
  dsimp only [g, Function.comp_apply]
  rw [dite_eq_left hex]
  have hsp := Classical.choose_spec hex
  exact (hf _ hsp.1 _ hm hsp.2).symm

private lemma isFlipDist_fix_φF {Ω αF α₁ α₂ : Type*} {p : PMF Ω} {F : Ω → αF} {G : Ω → α₁}
    {V : Ω → α₂} {φF₀ : αF → Fin 2} (hF₀ : p.map (φF₀ ∘ F) = PMF.uniformFintype (Fin 2))
    (iF₀ : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF₀ x₁ = φF₀ x₂ → x₁ = x₂)
    (hG_two_on_zero : ∃ ω₁ ∈ p.support, ∃ ω₂ ∈ p.support,
      φF₀ (F ω₁) = 0 ∧ φF₀ (F ω₂) = 0 ∧ G ω₁ ≠ G ω₂)
    (h : IsFlipDist p F G V) :
    ∃ (φV : α₂ → Fin 2) (φG : α₁ → Fin 2),
      (∀ x₁ ∈ (p.map G).support, ∀ x₂ ∈ (p.map G).support, φG x₁ = φG x₂ → x₁ = x₂) ∧
      (∀ x₁ ∈ (p.map V).support, ∀ x₂ ∈ (p.map V).support, φV x₁ = φV x₂ → x₁ = x₂) ∧
      p.map (fun ω ↦ (φF₀ (F ω), φG (G ω), φV (V ω))) = flipUnifPMF := by
  rw [isFlipDist_def] at h
  rcases h with ⟨φF, φG, φV, iF, iG, iV, hm⟩
  have hsame : ∀ ω ∈ p.support, φF (F ω) = φF₀ (F ω) := by
    obtain ⟨ω₁, hω₁, ω₂, hω₂, h10, h20, hGne⟩ := hG_two_on_zero
    have hf12 : F ω₁ = F ω₂ := iF₀ _ (support_map_of_mem F hω₁) _ (support_map_of_mem F hω₂)
      (h10.trans h20.symm)
    have hp1 : flipUnifPMF (φF (F ω₁), φG (G ω₁), φV (V ω₁)) ≠ 0 := by
      rw [← hm]; exact support_map_of_mem (fun ω ↦ (φF (F ω), φG (G ω), φV (V ω))) hω₁
    have hp2 : flipUnifPMF (φF (F ω₂), φG (G ω₂), φV (V ω₂)) ≠ 0 := by
      rw [← hm]; exact support_map_of_mem (fun ω ↦ (φF (F ω), φG (G ω), φV (V ω))) hω₂
    rw [flipUnifPMF_ne_zero] at hp1 hp2
    have hGne_phi : φG (G ω₁) ≠ φG (G ω₂) := fun heq ↦
      hGne (iG (support_map_of_mem G hω₁) (support_map_of_mem G hω₂) heq)
    have hF1_zero : φF (F ω₁) = 0 := by
      by_contra hne
      have h1_one : φF (F ω₁) = 1 := by
        rcases fin_two_cases (φF (F ω₁)) with hz | ho
        · exact absurd hz hne
        · exact ho
      have h2_one : φF (F ω₂) = 1 := by rw [← hf12, h1_one]
      have hG1 : φG (G ω₁) = 0 := by
        rcases hp1 with h_ | h_ | h_ | h_
        · exfalso; exact absurd ((congrArg Prod.fst h_).symm.trans h1_one) (by decide)
        · exfalso; exact absurd ((congrArg Prod.fst h_).symm.trans h1_one) (by decide)
        · exact congrArg (fun t ↦ t.2.1) h_
        · exact congrArg (fun t ↦ t.2.1) h_
      have hG2 : φG (G ω₂) = 0 := by
        rcases hp2 with h_ | h_ | h_ | h_
        · exfalso; exact absurd ((congrArg Prod.fst h_).symm.trans h2_one) (by decide)
        · exfalso; exact absurd ((congrArg Prod.fst h_).symm.trans h2_one) (by decide)
        · exact congrArg (fun t ↦ t.2.1) h_
        · exact congrArg (fun t ↦ t.2.1) h_
      exact hGne_phi (hG1.trans hG2.symm)
    obtain ⟨ω₃, hω₃⟩ : ∃ ω₃ ∈ p.support, φF₀ (F ω₃) = 1 := by
      have hp1' : p.map (φF₀ ∘ F) 1 ≠ 0 := by
        rw [hF₀, PMF.uniformFintype_apply]; simp
      obtain ⟨ω', hω', h'⟩ := (PMF.mem_support_map_iff _ p _).1
        (((p.map _).mem_support_iff _).2 hp1')
      exact ⟨ω', hω', h'⟩
    have hF3_ne : F ω₃ ≠ F ω₁ := fun heq ↦ by
      have := hω₃.2; rw [heq, h10] at this; cases this
    have hF3_one : φF (F ω₃) = 1 := by
      have hp : φF (F ω₃) ≠ φF (F ω₁) := fun heq ↦
        hF3_ne (iF (support_map_of_mem F hω₃.1) (support_map_of_mem F hω₁) heq)
      rw [hF1_zero] at hp
      rcases fin_two_cases (φF (F ω₃)) with hz | ho
      · exact absurd hz hp
      · exact ho
    intro ω hω
    by_cases h0 : φF₀ (F ω) = 0
    · have hF_eq : F ω = F ω₁ :=
        iF₀ _ (support_map_of_mem F hω) _ (support_map_of_mem F hω₁) (h0.trans h10.symm)
      exact (congrArg φF hF_eq).trans (hF1_zero.trans h0.symm)
    · have h1 : φF₀ (F ω) = 1 := by
        rcases fin_two_cases (φF₀ (F ω)) with hz | ho
        · exact absurd hz h0
        · exact ho
      have hF_eq : F ω = F ω₃ :=
        iF₀ _ (support_map_of_mem F hω) _ (support_map_of_mem F hω₃.1) (h1.trans hω₃.2.symm)
      exact (congrArg φF hF_eq).trans (hF3_one.trans h1.symm)
  refine ⟨φV, φG, iG, iV, ?_⟩
  rw [← hm]
  ext ⟨a, b, c⟩
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun ω ↦ ?_
  by_cases hω : p ω = 0
  · simp [hω]
  · rw [hsame ω ((p.mem_support_iff ω).2 hω)]

private lemma flipUnif_fst_thd_ne_zero {Ω αF α₁ α₂ : Type*} {p : PMF Ω} {F : Ω → αF}
    {G : Ω → α₁} {V : Ω → α₂} {φF : αF → Fin 2} {φG : α₁ → Fin 2} {φV : α₂ → Fin 2}
    (h : p.map (fun ω ↦ (φF (F ω), φG (G ω), φV (V ω))) = flipUnifPMF) :
    (∀ ω ∈ p.support, φF (F ω) = 0 → φV (V ω) = 0) ∧
    (∃ ω ∈ p.support, φF (F ω) = 1 ∧ φV (V ω) = 0) ∧
    (∃ ω ∈ p.support, φF (F ω) = 1 ∧ φV (V ω) = 1) := by
  refine ⟨fun ω hω h0 ↦ ?_, ?_, ?_⟩
  · have hm : flipUnifPMF (φF (F ω), φG (G ω), φV (V ω)) ≠ 0 := by
      rw [← h]; exact support_map_of_mem (fun ω ↦ (φF (F ω), φG (G ω), φV (V ω))) hω
    rw [flipUnifPMF_ne_zero, h0] at hm
    rcases hm with h_ | h_ | h_ | h_
    · exact congrArg (fun t ↦ t.2.2) h_
    · exact congrArg (fun t ↦ t.2.2) h_
    · cases congrArg Prod.fst h_
    · cases congrArg Prod.fst h_
  · have hm : flipUnifPMF (1, 0, 0) ≠ 0 := by simp [flipUnifPMF_eval]
    rw [← h] at hm
    obtain ⟨ω, hω, heq⟩ := (PMF.mem_support_map_iff _ p _).1
      (((p.map _).mem_support_iff _).2 hm)
    exact ⟨ω, hω, (Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).2⟩
  · have hm : flipUnifPMF (1, 0, 1) ≠ 0 := by simp [flipUnifPMF_eval]
    rw [← h] at hm
    obtain ⟨ω, hω, heq⟩ := (PMF.mem_support_map_iff _ p _).1
      (((p.map _).mem_support_iff _).2 hm)
    exact ⟨ω, hω, (Prod.mk.inj heq).1, (Prod.mk.inj (Prod.mk.inj heq).2).2⟩

private lemma predSw_coord_sound {Ω αW αV αVb αF αG : Type*} [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF]
    {p : PMF Ω} {W : Ω → αW} {V : Ω → αV} {Vb : Ω → αVb} {F : Ω → αF} {G : Ω → αG}
    {φF : αF → Fin 2} {φW0 : αW → Fin 2} {φV : αV → Fin 2} {φVb : αVb → Fin 2}
    {φG φGb : αG → Fin 2}
    (iF : ∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂)
    (iW : ∀ x₁ ∈ (p.map W).support, ∀ x₂ ∈ (p.map W).support, φW0 x₁ = φW0 x₂ → x₁ = x₂)
    (hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2))
    (hW_law : p.map (φW0 ∘ W) = PMF.uniformFintype (Fin 2))
    (hMI_WF : mutualInfoBits p W F = 0)
    (hce : condEntropyBits p (fun ω ↦ (V ω, Vb ω)) (fun ω ↦ (W ω, F ω)) = 0)
    (hcmi : condMutualInfoBits p V Vb W = 0)
    (hmV : p.map (fun ω ↦ (φF (F ω), φG (G ω), φV (V ω))) = flipUnifPMF)
    (hmVb : p.map (fun ω ↦ (φF (F ω), φGb (G ω), φVb (Vb ω))) = flipUnifPMF) :
    ∃ φW : αW → Fin 2,
      (∀ x₁ ∈ (p.map W).support, ∀ x₂ ∈ (p.map W).support, φW x₁ = φW x₂ → x₁ = x₂) ∧
      p.map (φW ∘ W) = PMF.uniformFintype (Fin 2) ∧
      ∀ ω ∈ p.support,
        φV (V ω) = (1 - φW (W ω)) * φF (F ω) ∧ φVb (Vb ω) = φW (W ω) * φF (F ω) := by
  have hWF_ind : ∀ a b : Fin 2,
      p.map (fun ω ↦ (φW0 (W ω), φF (F ω))) (a, b) = (4 : ℝ≥0∞)⁻¹ := by
    have hmi_phi : mutualInfoBits p (φW0 ∘ W) (φF ∘ F) = 0 := by
      have h0 : condEntropyBits p W (φW0 ∘ W) = 0 := condEntropyBits_eq_zero_of_support_inj φW0 iW
      have h1 : condEntropyBits p (φW0 ∘ W) W = 0 := condEntropyBits_comp_self p φW0 W
      have h2 : condEntropyBits p F (φF ∘ F) = 0 := condEntropyBits_eq_zero_of_support_inj φF iF
      have h3 : condEntropyBits p (φF ∘ F) F = 0 := condEntropyBits_comp_self p φF F
      rw [mutualInfoBits_def, condMutualInfoBits_congr_func_left h1 h0, condMutualInfoBits_comm,
        condMutualInfoBits_congr_func_left h3 h2, condMutualInfoBits_comm, ← mutualInfoBits_def]
      exact hMI_WF
    intro a b
    change p.map (fun ω ↦ ((φW0 ∘ W) ω, (φF ∘ F) ω)) (a, b) = (4 : ℝ≥0∞)⁻¹
    rw [(mutualInfoBits_eq_zero_iff p (φW0 ∘ W) (φF ∘ F)).1 hmi_phi a b, hW_law, hF_law,
      PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
      ← ENNReal.mul_inv (by left; simp) (by left; simp)]
    norm_num
  have hex_pair : ∀ a b : Fin 2, ∃ ω ∈ p.support, φW0 (W ω) = a ∧ φF (F ω) = b := fun a b ↦ by
    have hnz : p.map (fun ω ↦ (φW0 (W ω), φF (F ω))) (a, b) ≠ 0 := by
      rw [hWF_ind a b]; simp
    obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
      (((p.map _).mem_support_iff _).2 hnz)
    exact ⟨ω, hω, Prod.mk.inj hωeq⟩
  obtain ⟨ω10, hω10, hω10W, hω10F⟩ := hex_pair 0 1
  obtain ⟨ω11, hω11, hω11W, hω11F⟩ := hex_pair 1 1
  obtain ⟨g, hg⟩ := (condEntropyBits_eq_zero_iff_exists_fun p (fun ω ↦ (V ω, Vb ω))
    (fun ω ↦ (W ω, F ω))).1 hce
  have h1_const : ∀ ω ∈ p.support, φF (F ω) = 1 →
      ((φW0 (W ω) = 0 → V ω = V ω10 ∧ Vb ω = Vb ω10) ∧
       (φW0 (W ω) = 1 → V ω = V ω11 ∧ Vb ω = Vb ω11)) := fun ω hω hF1 ↦ by
    refine ⟨fun hW0 ↦ ?_, fun hW1 ↦ ?_⟩
    · have hWeq : W ω = W ω10 :=
        iW _ (support_map_of_mem W hω) _ (support_map_of_mem W hω10) (hW0.trans hω10W.symm)
      have hFeq : F ω = F ω10 :=
        iF _ (support_map_of_mem F hω) _ (support_map_of_mem F hω10) (hF1.trans hω10F.symm)
      have hpr := hg ω hω; rw [hWeq, hFeq, ← hg ω10 hω10] at hpr
      exact ⟨congrArg Prod.fst hpr, congrArg Prod.snd hpr⟩
    · have hWeq : W ω = W ω11 :=
        iW _ (support_map_of_mem W hω) _ (support_map_of_mem W hω11) (hW1.trans hω11W.symm)
      have hFeq : F ω = F ω11 :=
        iF _ (support_map_of_mem F hω) _ (support_map_of_mem F hω11) (hF1.trans hω11F.symm)
      have hpr := hg ω hω; rw [hWeq, hFeq, ← hg ω11 hω11] at hpr
      exact ⟨congrArg Prod.fst hpr, congrArg Prod.snd hpr⟩
  obtain ⟨hV_zero, ⟨ωv0, hωv0, hωv0F, hωv0V⟩, ⟨ωv1, hωv1, hωv1F, hωv1V⟩⟩ :=
    flipUnif_fst_thd_ne_zero hmV
  obtain ⟨hVb_zero, ⟨ωb0, hωb0, hωb0F, hωb0Vb⟩, ⟨ωb1, hωb1, hωb1F, hωb1Vb⟩⟩ :=
    flipUnif_fst_thd_ne_zero hmVb
  have hV_ne : φV (V ω10) ≠ φV (V ω11) := by
    intro heq
    have hc : ∀ ω ∈ p.support, φF (F ω) = 1 → φV (V ω) = φV (V ω10) := fun ω hω hF1 ↦ by
      rcases fin_two_cases (φW0 (W ω)) with h0 | h1
      · rw [(h1_const ω hω hF1).1 h0 |>.1]
      · rw [(h1_const ω hω hF1).2 h1 |>.1, heq]
    have e0 := (hc ωv0 hωv0 hωv0F).symm.trans hωv0V
    have e1 := (hc ωv1 hωv1 hωv1F).symm.trans hωv1V
    rw [e0] at e1; cases e1
  let φW : αW → Fin 2 := if φV (V ω10) = 1 then φW0 else fun x ↦ 1 - φW0 x
  have iW' : ∀ x₁ ∈ (p.map W).support, ∀ x₂ ∈ (p.map W).support, φW x₁ = φW x₂ → x₁ = x₂ := by
    by_cases h1 : φV (V ω10) = 1
    · simpa [φW, h1] using iW
    · intro x₁ hx1 x₂ hx2 heq
      have hsub : 1 - φW0 x₁ = 1 - φW0 x₂ := by simpa [φW, h1] using heq
      have h0 : φW0 x₁ = φW0 x₂ := by
        rcases fin_two_cases (φW0 x₁) with ha | ha <;> rcases fin_two_cases (φW0 x₂) with hb | hb
        · exact ha.trans hb.symm
        · rw [ha, hb] at hsub; cases hsub
        · rw [ha, hb] at hsub; cases hsub
        · exact ha.trans hb.symm
      exact iW _ hx1 _ hx2 h0
  have hW'_law : p.map (φW ∘ W) = PMF.uniformFintype (Fin 2) := by
    by_cases h1 : φV (V ω10) = 1
    · simpa [φW, h1] using hW_law
    · have hcomp : (φW ∘ W) = (fun b : Fin 2 ↦ 1 - b) ∘ (φW0 ∘ W) := by
        ext ω; simp [φW, h1]
      rw [hcomp, ← PMF.map_comp, hW_law]
      ext b
      rw [PMF.map_apply, tsum_fintype, Fin.sum_univ_two, PMF.uniformFintype_apply, Fintype.card_fin]
      fin_cases b <;> simp [PMF.uniformFintype_apply]
  have hW'_F : ∀ a b : Fin 2,
      p.map (fun ω ↦ (φW (W ω), φF (F ω))) (a, b) = (4 : ℝ≥0∞)⁻¹ := by
    intro a b
    by_cases h1 : φV (V ω10) = 1
    · simpa [φW, h1] using hWF_ind a b
    · have hcomp : (fun ω ↦ (φW (W ω), φF (F ω))) =
          (fun t : Fin 2 × Fin 2 ↦ (1 - t.1, t.2)) ∘ (fun ω ↦ (φW0 (W ω), φF (F ω))) := by
        ext ω <;> simp [φW, h1]
      rw [hcomp, ← PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_two, hWF_ind]
      have h4 : (4 : ℝ≥0∞)⁻¹ + 0 = (4 : ℝ≥0∞)⁻¹ := add_zero _
      fin_cases a <;> fin_cases b <;>
        simp [Prod.mk.injEq, h4]
  have hex_pair' : ∀ a b : Fin 2, ∃ ω ∈ p.support, φW (W ω) = a ∧ φF (F ω) = b := fun a b ↦ by
    have hnz : p.map (fun ω ↦ (φW (W ω), φF (F ω))) (a, b) ≠ 0 := by
      rw [hW'_F a b]; simp
    obtain ⟨ω, hω, hωeq⟩ := (PMF.mem_support_map_iff _ p _).1
      (((p.map _).mem_support_iff _).2 hnz)
    exact ⟨ω, hω, Prod.mk.inj hωeq⟩
  obtain ⟨ω'0, hω'0, hω'0W, hω'0F⟩ := hex_pair' 0 1
  obtain ⟨ω'1, hω'1, hω'1W, hω'1F⟩ := hex_pair' 1 1
  have hV_eq : ∀ ω ∈ p.support, φV (V ω) = (1 - φW (W ω)) * φF (F ω) := by
    have hV_val0 : φV (V ω'0) = 1 := by
      by_cases h1 : φV (V ω10) = 1
      · have hw0 : φW0 (W ω'0) = 0 := by simpa [φW, h1] using hω'0W
        rw [(h1_const ω'0 hω'0 hω'0F).1 hw0 |>.1, h1]
      · have h0' : φV (V ω10) = 0 := by
          rcases fin_two_cases (φV (V ω10)) with hz | ho
          · exact hz
          · exact absurd ho h1
        have hw0 : φW0 (W ω'0) = 1 := by
          have hthis : (1 - φW0 (W ω'0)) = 0 := by simpa [φW, h1] using hω'0W
          rcases fin_two_cases (φW0 (W ω'0)) with hz | ho
          · rw [hz] at hthis; cases hthis
          · exact ho
        rw [(h1_const ω'0 hω'0 hω'0F).2 hw0 |>.1]
        have hne11 : φV (V ω11) ≠ 0 := by rw [← h0']; exact hV_ne.symm
        rcases fin_two_cases (φV (V ω11)) with hz | ho
        · exact absurd hz hne11
        · exact ho
    have hV_val1 : φV (V ω'1) = 0 := by
      by_cases h1 : φV (V ω10) = 1
      · have hw1 : φW0 (W ω'1) = 1 := by simpa [φW, h1] using hω'1W
        rw [(h1_const ω'1 hω'1 hω'1F).2 hw1 |>.1]
        have hne11 : φV (V ω11) ≠ 1 := by rw [← h1]; exact hV_ne.symm
        rcases fin_two_cases (φV (V ω11)) with hz | ho
        · exact hz
        · exact absurd ho hne11
      · have hw1 : φW0 (W ω'1) = 0 := by
          have hthis : (1 - φW0 (W ω'1)) = 1 := by simpa [φW, h1] using hω'1W
          rcases fin_two_cases (φW0 (W ω'1)) with hz | ho
          · exact hz
          · rw [ho] at hthis; cases hthis
        rw [(h1_const ω'1 hω'1 hω'1F).1 hw1 |>.1]
        rcases fin_two_cases (φV (V ω10)) with hz | ho
        · exact hz
        · exact absurd ho h1
    intro ω hω
    rcases fin_two_cases (φF (F ω)) with hF0 | hF1
    · rw [hF0, mul_zero, hV_zero ω hω hF0]
    · rcases fin_two_cases (φW (W ω)) with hW0 | hW1
      · have hWeq : W ω = W ω'0 :=
          iW' _ (support_map_of_mem W hω) _ (support_map_of_mem W hω'0) (hW0.trans hω'0W.symm)
        have hFeq : F ω = F ω'0 :=
          iF _ (support_map_of_mem F hω) _ (support_map_of_mem F hω'0) (hF1.trans hω'0F.symm)
        have hVeq : V ω = V ω'0 := by
          have := hg ω hω; rw [hWeq, hFeq, ← hg ω'0 hω'0] at this; exact congrArg Prod.fst this
        rw [hVeq, hV_val0, hW0, hF1]; rfl
      · have hWeq : W ω = W ω'1 :=
          iW' _ (support_map_of_mem W hω) _ (support_map_of_mem W hω'1) (hW1.trans hω'1W.symm)
        have hFeq : F ω = F ω'1 :=
          iF _ (support_map_of_mem F hω) _ (support_map_of_mem F hω'1) (hF1.trans hω'1F.symm)
        have hVeq : V ω = V ω'1 := by
          have := hg ω hω; rw [hWeq, hFeq, ← hg ω'1 hω'1] at this; exact congrArg Prod.fst this
        rw [hVeq, hV_val1, hW1, hF1]; rfl
  have h1_const' : ∀ ω ∈ p.support, φF (F ω) = 1 →
      ((φW (W ω) = 0 → Vb ω = Vb ω'0) ∧ (φW (W ω) = 1 → Vb ω = Vb ω'1)) := fun ω hω hF1 ↦ by
    refine ⟨fun hW0 ↦ ?_, fun hW1 ↦ ?_⟩
    · have hWeq : W ω = W ω'0 :=
        iW' _ (support_map_of_mem W hω) _ (support_map_of_mem W hω'0) (hW0.trans hω'0W.symm)
      have hFeq : F ω = F ω'0 :=
        iF _ (support_map_of_mem F hω) _ (support_map_of_mem F hω'0) (hF1.trans hω'0F.symm)
      have := hg ω hω; rw [hWeq, hFeq, ← hg ω'0 hω'0] at this; exact congrArg Prod.snd this
    · have hWeq : W ω = W ω'1 :=
        iW' _ (support_map_of_mem W hω) _ (support_map_of_mem W hω'1) (hW1.trans hω'1W.symm)
      have hFeq : F ω = F ω'1 :=
        iF _ (support_map_of_mem F hω) _ (support_map_of_mem F hω'1) (hF1.trans hω'1F.symm)
      have := hg ω hω; rw [hWeq, hFeq, ← hg ω'1 hω'1] at this; exact congrArg Prod.snd this
  have hVb_ne : φVb (Vb ω'0) ≠ φVb (Vb ω'1) := by
    intro heq
    have hc : ∀ ω ∈ p.support, φF (F ω) = 1 → φVb (Vb ω) = φVb (Vb ω'0) := fun ω hω hF1 ↦ by
      rcases fin_two_cases (φW (W ω)) with h0 | h1
      · rw [(h1_const' ω hω hF1).1 h0]
      · rw [(h1_const' ω hω hF1).2 h1, heq]
    have e0 := (hc ωb0 hωb0 hωb0F).symm.trans hωb0Vb
    have e1 := (hc ωb1 hωb1 hωb1F).symm.trans hωb1Vb
    rw [e0] at e1; cases e1
  have hVb_00 : φVb (Vb ω'0) = 0 := by
    by_contra hne
    have hVb0_1 : φVb (Vb ω'0) = 1 := by
      rcases fin_two_cases (φVb (Vb ω'0)) with hz | ho
      · exact absurd hz hne
      · exact ho
    have hcm := (condMutualInfoBits_eq_zero_iff p V Vb W).1 hcmi (V ω'0) (Vb ω'0) (W ω'0)
    have hp_w : p.map W (W ω'0) = (2 : ℝ≥0∞)⁻¹ := by
      have hm1 : p.map (φW ∘ W) (φW (W ω'0)) = p.map W (W ω'0) := by
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_congr fun ω ↦ ?_
        by_cases hω0 : p ω = 0
        · simp [hω0]
        · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
          by_cases he : W ω'0 = W ω
          · simp [he]
          · have hne' : φW (W ω'0) ≠ φW (W ω) := fun hh ↦
              he (iW' _ (support_map_of_mem W hω'0) _ (support_map_of_mem W hω) hh)
            simp [he, hne']
      rw [← hm1, hW'_law, PMF.uniformFintype_apply, Fintype.card_fin]; rfl
    have hchar : ∀ ω ∈ p.support,
        (V ω = V ω'0 ∧ W ω = W ω'0 ↔ φW (W ω) = 0 ∧ φF (F ω) = 1) ∧
        (Vb ω = Vb ω'0 ∧ W ω = W ω'0 ↔ φW (W ω) = 0 ∧ φF (F ω) = 1) := fun ω hω ↦ by
      have hWi : W ω = W ω'0 ↔ φW (W ω) = 0 := by
        rw [← hω'0W]
        exact ⟨congrArg φW, fun hh ↦
          iW' _ (support_map_of_mem W hω) _ (support_map_of_mem W hω'0) hh⟩
      constructor
      · constructor
        · rintro ⟨hv, hw⟩
          have hw0 := hWi.1 hw
          refine ⟨hw0, ?_⟩
          rcases fin_two_cases (φF (F ω)) with hf0 | hf1
          · have hv0 := hV_eq ω hω; rw [hf0, mul_zero] at hv0
            have hv1 := hV_eq ω'0 hω'0; rw [hω'0W, hω'0F] at hv1
            rw [hv] at hv0; rw [hv0] at hv1; cases hv1
          · exact hf1
        · rintro ⟨hw0, hf1⟩
          have hWeq := hWi.2 hw0
          have hFeq := iF _ (support_map_of_mem F hω) _ (support_map_of_mem F hω'0)
            (hf1.trans hω'0F.symm)
          have := hg ω hω; rw [hWeq, hFeq, ← hg ω'0 hω'0] at this
          exact ⟨congrArg Prod.fst this, hWeq⟩
      · constructor
        · rintro ⟨hvb, hw⟩
          have hw0 := hWi.1 hw
          refine ⟨hw0, ?_⟩
          rcases fin_two_cases (φF (F ω)) with hf0 | hf1
          · have hb0 := hVb_zero ω hω hf0
            rw [hvb, hVb0_1] at hb0; cases hb0
          · exact hf1
        · rintro ⟨hw0, hf1⟩
          have hWeq := hWi.2 hw0
          exact ⟨(h1_const' ω hω hf1).1 hw0, hWeq⟩
    have hm_vw : p.map (fun ω ↦ (V ω, W ω)) (V ω'0, W ω'0) = (4 : ℝ≥0∞)⁻¹ := by
      rw [← hW'_F 0 1, PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        by_cases h1 : (V ω'0, W ω'0) = (V ω, W ω)
        · have h2 : (0, 1) = (φW (W ω), φF (F ω)) := by
            obtain ⟨hv, hw⟩ := Prod.mk.inj h1
            have := (hchar ω hω).1.1 ⟨hv.symm, hw.symm⟩
            exact Prod.ext this.1.symm this.2.symm
          simp [h1, h2]
        · have h2 : (0, 1) ≠ (φW (W ω), φF (F ω)) := fun heq ↦ h1 <| by
            obtain ⟨hw, hf⟩ := Prod.mk.inj heq
            have := (hchar ω hω).1.2 ⟨hw.symm, hf.symm⟩
            exact Prod.ext this.1.symm this.2.symm
          simp [h1, h2]
    have hm_vbw : p.map (fun ω ↦ (Vb ω, W ω)) (Vb ω'0, W ω'0) = (4 : ℝ≥0∞)⁻¹ := by
      rw [← hW'_F 0 1, PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        by_cases h1 : (Vb ω'0, W ω'0) = (Vb ω, W ω)
        · have h2 : (0, 1) = (φW (W ω), φF (F ω)) := by
            obtain ⟨hv, hw⟩ := Prod.mk.inj h1
            have := (hchar ω hω).2.1 ⟨hv.symm, hw.symm⟩
            exact Prod.ext this.1.symm this.2.symm
          simp [h1, h2]
        · have h2 : (0, 1) ≠ (φW (W ω), φF (F ω)) := fun heq ↦ h1 <| by
            obtain ⟨hw, hf⟩ := Prod.mk.inj heq
            have := (hchar ω hω).2.2 ⟨hw.symm, hf.symm⟩
            exact Prod.ext this.1.symm this.2.symm
          simp [h1, h2]
    have hm_vvbw : p.map (fun ω ↦ (V ω, Vb ω, W ω)) (V ω'0, Vb ω'0, W ω'0) = (4 : ℝ≥0∞)⁻¹ := by
      rw [← hW'_F 0 1, PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hω0 : p ω = 0
      · simp [hω0]
      · have hω : ω ∈ p.support := (p.mem_support_iff ω).2 hω0
        by_cases h1 : (V ω'0, Vb ω'0, W ω'0) = (V ω, Vb ω, W ω)
        · have h2 : (0, 1) = (φW (W ω), φF (F ω)) := by
            obtain ⟨hv, hrest⟩ := Prod.mk.inj h1
            have := (hchar ω hω).1.1 ⟨hv.symm, (Prod.mk.inj hrest).2.symm⟩
            exact Prod.ext this.1.symm this.2.symm
          simp [h1, h2]
        · have h2 : (0, 1) ≠ (φW (W ω), φF (F ω)) := fun heq ↦ h1 <| by
            obtain ⟨hw, hf⟩ := Prod.mk.inj heq
            have t1 := (hchar ω hω).1.2 ⟨hw.symm, hf.symm⟩
            have t2 := (hchar ω hω).2.2 ⟨hw.symm, hf.symm⟩
            exact Prod.ext t1.1.symm (Prod.ext t2.1.symm t1.2.symm)
          simp [h1, h2]
    rw [hm_vvbw, hp_w, hm_vw, hm_vbw] at hcm
    have hcm_r := congrArg ENNReal.toReal hcm
    simp only [ENNReal.toReal_mul, show ((4 : ℝ≥0∞)⁻¹).toReal = (4 : ℝ)⁻¹ by simp,
      show ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ by simp] at hcm_r
    linarith
  have hVb_val1 : φVb (Vb ω'1) = 1 := by
    rw [hVb_00] at hVb_ne
    rcases fin_two_cases (φVb (Vb ω'1)) with hz | ho
    · exact absurd hz.symm hVb_ne
    · exact ho
  refine ⟨φW, iW', hW'_law, fun ω hω ↦ ⟨hV_eq ω hω, ?_⟩⟩
  rcases fin_two_cases (φF (F ω)) with hF0 | hF1
  · rw [hF0, mul_zero, hVb_zero ω hω hF0]
  · rcases fin_two_cases (φW (W ω)) with hW0 | hW1
    · rw [(h1_const' ω hω hF1).1 hW0, hVb_00, hW0, hF1]; rfl
    · rw [(h1_const' ω hω hF1).2 hW1, hVb_val1, hW1, hF1]; rfl

/-- Soundness of $\mathrm{Sw}(W^k, V^k, \bar{V}^k, F)$ (`Section 4.3`, lines 683–694): for `k > 0`
and `|B| = 2`, there exist support-injective binary encodings `φF, φW, φV, φVb` such that `F` and
each `W_i` are `Unif(2)`, `I(W^k; F) = 0`, and on `p.support`,
`φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω)` and `φVb i (Vb ω i) = φW i (W ω i) * φF (F ω)`. -/
theorem predSw_sound {Ω β αW αV αVb αF : Type*} [Fintype Ω] [Fintype β] [Fintype αW]
    [Fintype αV] [Fintype αVb] [Fintype αF] {k : ℕ} (hk : 0 < k)
    {p : PMF Ω} {B : Ω → β} (hBc : supportCardRV p B = 2)
    {W : Ω → Fin k → αW} {V : Ω → Fin k → αV} {Vb : Ω → Fin k → αVb} {F : Ω → αF}
    (h : predSw p B W V Vb F) :
    ∃ (φF : αF → Fin 2) (φW : Fin k → αW → Fin 2)
      (φV : Fin k → αV → Fin 2) (φVb : Fin k → αVb → Fin 2),
      (∀ x₁ ∈ (p.map F).support, ∀ x₂ ∈ (p.map F).support, φF x₁ = φF x₂ → x₁ = x₂) ∧
      (∀ i : Fin k, ∀ x₁ ∈ (p.map fun ω ↦ W ω i).support,
        ∀ x₂ ∈ (p.map fun ω ↦ W ω i).support, φW i x₁ = φW i x₂ → x₁ = x₂) ∧
      (∀ i : Fin k, ∀ x₁ ∈ (p.map fun ω ↦ V ω i).support,
        ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support, φV i x₁ = φV i x₂ → x₁ = x₂) ∧
      (∀ i : Fin k, ∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support,
        ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support, φVb i x₁ = φVb i x₂ → x₁ = x₂) ∧
      p.map (φF ∘ F) = PMF.uniformFintype (Fin 2) ∧
      (∀ i : Fin k, p.map (fun ω ↦ φW i (W ω i)) = PMF.uniformFintype (Fin 2)) ∧
      mutualInfoBits p W F = 0 ∧
      ∀ ω ∈ p.support, ∀ i : Fin k,
        φV i (V ω i) = (1 - φW i (W ω i)) * φF (F ω) ∧
        φVb i (Vb ω i) = φW i (W ω i) * φF (F ω) := by
  classical
  rcases h with ⟨G, _, hMI_WFG, hi⟩
  have hMI_WF : mutualInfoBits p W F = 0 := by
    have hle := condMutualInfoBits_mono_right p W F G (fun _ ↦ ())
    have h0 := condMutualInfoBits_nonneg p W F (fun _ ↦ ())
    rw [mutualInfoBits_def] at hMI_WFG ⊢
    linarith
  let i₀ : Fin k := ⟨0, hk⟩
  obtain ⟨_, _, _, hfl0, _⟩ := hi i₀
  have hdist0 := predFlip_sound hBc hfl0
  rw [isFlipDist_def] at hdist0
  rcases hdist0 with ⟨φF, φG₀, φV₀, iF, iG₀, iV₀, hm₀⟩
  have hF_law : p.map (φF ∘ F) = PMF.uniformFintype (Fin 2) := by
    have hfst : p.map (φF ∘ F) = flipUnifPMF.map Prod.fst := by
      rw [← hm₀, PMF.map_comp]; rfl
    rw [hfst]
    ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two,
      PMF.uniformFintype_apply, Fintype.card_fin]
    have h44 : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
        ENNReal.mul_inv (by left; simp) (by left; simp), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    fin_cases b <;> simp [flipUnifPMF_eval, Fintype.sum_prod_type, Fin.sum_univ_two, h44]
  have h00_mem : flipUnifPMF (0, 0, 0) ≠ 0 := by simp [flipUnifPMF_eval]
  have h01_mem : flipUnifPMF (0, 1, 0) ≠ 0 := by simp [flipUnifPMF_eval]
  rw [← hm₀] at h00_mem h01_mem
  obtain ⟨ω₀₀, hω₀₀, h00⟩ := (PMF.mem_support_map_iff _ p _).1
    (((p.map _).mem_support_iff _).2 h00_mem)
  obtain ⟨ω₀₁, hω₀₁, h01⟩ := (PMF.mem_support_map_iff _ p _).1
    (((p.map _).mem_support_iff _).2 h01_mem)
  have hG_two : ∃ ω₁ ∈ p.support, ∃ ω₂ ∈ p.support,
      φF (F ω₁) = 0 ∧ φF (F ω₂) = 0 ∧ G ω₁ ≠ G ω₂ := by
    refine ⟨ω₀₀, hω₀₀, ω₀₁, hω₀₁, (Prod.mk.inj h00).1, (Prod.mk.inj h01).1, fun heq ↦ ?_⟩
    have h1 := (Prod.mk.inj (Prod.mk.inj h00).2).1
    have h2 := (Prod.mk.inj (Prod.mk.inj h01).2).1
    rw [heq, h2] at h1; cases h1
  have hper_i : ∀ i : Fin k, ∃ (φWi : αW → Fin 2) (φVi : αV → Fin 2) (φVbi : αVb → Fin 2),
      (∀ x₁ ∈ (p.map fun ω ↦ W ω i).support, ∀ x₂ ∈ (p.map fun ω ↦ W ω i).support,
        φWi x₁ = φWi x₂ → x₁ = x₂) ∧
      (∀ x₁ ∈ (p.map fun ω ↦ V ω i).support, ∀ x₂ ∈ (p.map fun ω ↦ V ω i).support,
        φVi x₁ = φVi x₂ → x₁ = x₂) ∧
      (∀ x₁ ∈ (p.map fun ω ↦ Vb ω i).support, ∀ x₂ ∈ (p.map fun ω ↦ Vb ω i).support,
        φVbi x₁ = φVbi x₂ → x₁ = x₂) ∧
      p.map (fun ω ↦ φWi (W ω i)) = PMF.uniformFintype (Fin 2) ∧
      ∀ ω ∈ p.support,
        φVi (V ω i) = (1 - φWi (W ω i)) * φF (F ω) ∧
        φVbi (Vb ω i) = φWi (W ω i) * φF (F ω) := fun i ↦ by
    obtain ⟨hWi, hce_i, hcmi_i, hfl_i, hflb_i⟩ := hi i
    have hfl_dist := predFlip_sound hBc hfl_i
    have hflb_dist := predFlip_sound hBc hflb_i
    obtain ⟨φVi, φGi, _, iVi, hmV⟩ := isFlipDist_fix_φF hF_law iF hG_two hfl_dist
    obtain ⟨φVbi, φGbi, _, iVbi, hmVb⟩ := isFlipDist_fix_φF hF_law iF hG_two hflb_dist
    obtain ⟨hWu, hWc⟩ := predUnifK_sound hBc hWi
    obtain ⟨φW0, ψW0, hψW0, hW0_law⟩ := exists_uniform_fin_equiv hWu
    let eW : Fin (supportCardRV p fun ω ↦ W ω i) ≃ Fin 2 := (Fin.castOrderIso hWc).toEquiv
    let φW0' : αW → Fin 2 := fun x ↦ eW (φW0 x)
    have iW0 : ∀ x₁ ∈ (p.map fun ω ↦ W ω i).support,
        ∀ x₂ ∈ (p.map fun ω ↦ W ω i).support, φW0' x₁ = φW0' x₂ → x₁ = x₂ :=
      fun x₁ hx1 x₂ hx2 heq ↦ by
        obtain ⟨ω₁, hω1, rfl⟩ := (PMF.mem_support_map_iff _ p _).1 hx1
        obtain ⟨ω₂, hω2, rfl⟩ := (PMF.mem_support_map_iff _ p _).1 hx2
        rw [← hψW0 ω₁ hω1, ← hψW0 ω₂ hω2, eW.injective heq]
    have hW0'_law : p.map (φW0' ∘ fun ω ↦ W ω i) = PMF.uniformFintype (Fin 2) := by
      ext b
      rw [show (φW0' ∘ fun ω ↦ W ω i) = (⇑eW) ∘ (φW0 ∘ fun ω ↦ W ω i) from rfl,
        ← PMF.map_comp, PMF.map_apply, tsum_eq_single (eW.symm b)]
      · rw [ite_eq_left (eW.apply_symm_apply b).symm, hW0_law, hWc,
          PMF.uniformFintype_apply, Fintype.card_fin]
      · intro x hx
        have hne : b ≠ eW x := fun h ↦ hx (eW.symm_apply_eq.2 h).symm
        simp [hne]
    have hmi_WiF : mutualInfoBits p (fun ω ↦ W ω i) F = 0 := by
      have h1 : condEntropyBits p (fun ω ↦ W ω i) W = 0 :=
        (condEntropyBits_eq_zero_iff_exists_fun p _ W).2 ⟨fun w ↦ w i, fun _ _ ↦ rfl⟩
      have h2 : condEntropyBits p (fun ω ↦ (W ω i, W ω)) W = 0 :=
        (condEntropyBits_eq_zero_iff_exists_fun p _ W).2 ⟨fun w ↦ (w i, w), fun _ _ ↦ rfl⟩
      have h3 : condEntropyBits p W (fun ω ↦ (W ω i, W ω)) = 0 :=
        (condEntropyBits_eq_zero_iff_exists_fun p W _).2 ⟨Prod.snd, fun _ _ ↦ rfl⟩
      have hle := condMutualInfoBits_mono_right p F (fun ω ↦ W ω i) W (fun _ ↦ ())
      have h0 := condMutualInfoBits_nonneg p F (fun ω ↦ W ω i) (fun _ ↦ ())
      have heq : condMutualInfoBits p F (fun ω ↦ (W ω i, W ω)) (fun _ ↦ ()) =
          mutualInfoBits p W F := by
        rw [condMutualInfoBits_comm p F, condMutualInfoBits_congr_func_left h2 h3,
          ← mutualInfoBits_def]
      rw [heq, hMI_WF] at hle
      rw [mutualInfoBits_def, condMutualInfoBits_comm]
      linarith
    obtain ⟨φWi, iWi, hWi_law, hrel⟩ := predSw_coord_sound iF iW0
      hF_law hW0'_law hmi_WiF hce_i hcmi_i hmV hmVb
    exact ⟨φWi, φVi, φVbi, iWi, iVi, iVbi, hWi_law, hrel⟩
  choose φW φV φVb iW iV iVb hW_law hrel using hper_i
  exact ⟨φF, φW, φV, φVb, iF, iW, iV, iVb, hF_law, hW_law, hMI_WF, fun ω hω i ↦ hrel i ω hω⟩

end PredSwSection

end Papers.arxiv_2408_02550
